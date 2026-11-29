/-
Copyright 2026 Eonwoo Yoo.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Complex.Basic
import Mathlib

/-!
# Proofs of Tischler's Theorems for Smale's Mean Value Problem

Proves both Tischler (1989) bounds from `FormalConjectures.Wikipedia.MeanValueProblem`:
1. `OMA.solution_real_roots`: all roots of `p(X + z) - p(z)` are real.
2. `OMA.solution_same_norm`: all nonzero roots of `p(X + z) - p(z)` have equal norm.
-/

open Polynomial Matrix Finset
open scoped Matrix ComplexConjugate

namespace MeanValueTischler

/- ### Helper lemmas -/

private lemma derivative_natDegree_and_leadingCoeff {K : Type*} [Field K] [CharZero K]
    {f : Polynomial K} (hmon : f.Monic) {n : ℕ} (hdeg : f.natDegree = n + 1) :
    f.derivative.natDegree = n ∧ f.derivative.leadingCoeff = ((n + 1 : ℕ) : K) := by
  have hcoeff : f.derivative.coeff n = ((n + 1 : ℕ) : K) := by
    rw [coeff_derivative, ← hdeg, coeff_natDegree, hmon.leadingCoeff, one_mul, hdeg]
    push_cast
    rfl
  have hne : f.derivative.coeff n ≠ 0 := by
    rw [hcoeff]
    exact_mod_cast Nat.succ_ne_zero n
  have hle : f.derivative.natDegree ≤ n := by
    calc f.derivative.natDegree ≤ f.natDegree - 1 := natDegree_derivative_le f
      _ = n := by omega
  have hge : n ≤ f.derivative.natDegree := le_natDegree_of_ne_zero hne
  have hnd : f.derivative.natDegree = n := le_antisymm hle hge
  exact ⟨hnd, by rw [leadingCoeff, hnd, hcoeff]⟩

private lemma multiset_map_prod_eq_fin_prod {α R : Type*} [CommMonoid R]
    (s : Multiset α) (f : α → R) {n : ℕ} (hcard : s.card = n) :
    (s.map f).prod = ∏ i : Fin n, f (s.toList.get (i.cast (by rw [Multiset.length_toList, hcard]))) := by
  have hlen : s.toList.length = n := by rw [Multiset.length_toList, hcard]
  have hlist : s.toList.map f = List.ofFn (fun i : Fin s.toList.length => f (s.toList.get i)) := by
    refine List.ext_get (by simp) fun k hk1 hk2 => ?_
    simp
  conv_lhs => rw [← Multiset.coe_toList s, Multiset.map_coe, Multiset.prod_coe, hlist, List.prod_ofFn]
  refine Finset.prod_bij (fun i _ => i.cast hlen)
    (fun _ _ => Finset.mem_univ _)
    (fun i₁ _ i₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
    (fun j _ => ⟨j.cast hlen.symm, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun i _ => by congr 1)

private lemma derivative_prod_linear_eval {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ι → R) (j : ι) (hj : j ∈ s) :
    (∏ i ∈ s, (X - C (a i))).derivative.eval (a j) = ∏ i ∈ s.erase j, (a j - a i) := by
  rw [← Finset.mul_prod_erase s (fun i => X - C (a i)) hj, derivative_mul, derivative_sub,
    derivative_X, derivative_C, sub_zero, one_mul, eval_add, eval_mul, eval_sub, eval_X,
    eval_C, sub_self, zero_mul, add_zero, eval_prod]
  simp

private lemma pow_lt_prod_of_lt {n : ℕ} (hn : 1 ≤ n) (B : ℝ) (hB : 0 ≤ B)
    (a : Fin n → ℝ) (hlt : ∀ j : Fin n, B < a j) :
    B ^ n < ∏ j : Fin n, a j := by
  have ha_pos : ∀ j : Fin n, 0 < a j := fun j => lt_of_le_of_lt hB (hlt j)
  rcases eq_or_lt_of_le hB with rfl | hB_pos
  · rw [zero_pow (by omega)]
    exact Finset.prod_pos fun j _ => ha_pos j
  · let i0 : Fin n := ⟨0, by omega⟩
    have h1 : ∀ j : Fin n, 1 < a j / B := fun j => (one_lt_div hB_pos).mpr (hlt j)
    have hrest : 1 ≤ ∏ j ∈ Finset.univ.erase i0, (a j / B) :=
      Finset.prod_induction (fun j => a j / B) (fun x => 1 ≤ x)
        (fun _ _ hx hy => one_le_mul_of_one_le_of_one_le hx hy) le_rfl (fun j _ => (h1 j).le)
    have hprod_gt : 1 < ∏ j : Fin n, (a j / B) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun j => a j / B) (Finset.mem_univ i0)]
      have h1i0 : 1 < a i0 / B := h1 i0
      nlinarith
    have hprod_div : ∏ j : Fin n, (a j / B) = (∏ j : Fin n, a j) / B ^ n := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hprod_div, one_lt_div (pow_pos hB_pos n)] at hprod_gt
    exact hprod_gt

/- ### Common reduction to a monic polynomial with `q(0) = 0` and `q'(0) ≠ 0` -/

private lemma reduce_to_monic_zero (p : Polynomial ℂ) (hp : 2 ≤ p.natDegree) (z : ℂ)
    (hp' : p.derivative.eval z ≠ 0) :
    let q : Polynomial ℂ := C p.leadingCoeff⁻¹ * (p.comp (X + C z) - C (p.eval z))
    q.Monic ∧ q.natDegree = p.natDegree ∧ q.eval 0 = 0 ∧ q.derivative.eval 0 ≠ 0 ∧
      (∀ w : ℂ, q.eval w = 0 ↔ p.eval (w + z) = p.eval z) ∧
      ((∃ c : ℂ, q.derivative.eval c = 0 ∧
          ‖q.eval c‖ / ‖c‖ ≤ ((q.natDegree : ℝ) - 1) / (q.natDegree : ℝ) * ‖q.derivative.eval 0‖) →
       (∃ c : ℂ, p.derivative.eval c = 0 ∧
          ‖p.eval z - p.eval c‖ / ‖z - c‖ ≤
            ((p.natDegree : ℝ) - 1) / (p.natDegree : ℝ) * ‖p.derivative.eval z‖)) := by
  intro q
  have hp0 : p ≠ 0 := by
    intro h0
    simp [h0] at hp
  have hlc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp0
  have hcomp_deg : (p.comp (X + C z)).natDegree = p.natDegree := by
    rw [natDegree_comp, natDegree_X_add_C, mul_one]
  have hsub_deg : (p.comp (X + C z) - C (p.eval z)).natDegree = p.natDegree := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_C, hcomp_deg]; omega), hcomp_deg]
  have hcomp_lc : (p.comp (X + C z)).leadingCoeff = p.leadingCoeff := by
    rw [leadingCoeff_comp (by rw [natDegree_X_add_C]; omega)]
    simp [leadingCoeff_X_add_C]
  have hsub_lc : (p.comp (X + C z) - C (p.eval z)).leadingCoeff = p.leadingCoeff := by
    rw [leadingCoeff_sub_of_degree_lt]
    · exact hcomp_lc
    · calc (C (p.eval z)).degree ≤ 0 := degree_C_le
        _ < (p.comp (X + C z)).degree := by
          rw [degree_eq_natDegree (by intro h0; rw [h0, natDegree_zero] at hcomp_deg; omega),
            hcomp_deg]
          exact_mod_cast (by omega : 0 < p.natDegree)
  have hq_monic : q.Monic := by
    show (C p.leadingCoeff⁻¹ * (p.comp (X + C z) - C (p.eval z))).leadingCoeff = 1
    rw [leadingCoeff_mul, leadingCoeff_C, hsub_lc, inv_mul_cancel₀ hlc]
  have hq_deg : q.natDegree = p.natDegree := by
    rw [natDegree_C_mul (inv_ne_zero hlc), hsub_deg]
  have hq_eval : ∀ w, q.eval w = p.leadingCoeff⁻¹ * (p.eval (w + z) - p.eval z) := by
    intro w
    simp [q, eval_comp]
  have hq_deriv : q.derivative = C p.leadingCoeff⁻¹ * p.derivative.comp (X + C z) := by
    simp [q, derivative_sub, derivative_comp]
  have hq_deriv_eval : ∀ w, q.derivative.eval w = p.leadingCoeff⁻¹ * p.derivative.eval (w + z) := by
    intro w
    simp [hq_deriv, eval_comp]
  refine ⟨hq_monic, hq_deg, ?_, ?_, ?_, ?_⟩
  · simp [hq_eval]
  · rw [hq_deriv_eval, zero_add]
    exact mul_ne_zero (inv_ne_zero hlc) hp'
  · intro w
    rw [hq_eval, mul_eq_zero]
    simp [inv_ne_zero hlc, sub_eq_zero]
  · rintro ⟨c, hc_deriv, hc_bound⟩
    refine ⟨c + z, ?_, ?_⟩
    · have h0 := hq_deriv_eval c
      rw [hc_deriv] at h0
      exact (mul_eq_zero.mp h0.symm).resolve_left (inv_ne_zero hlc)
    · rw [hq_deg, hq_eval, hq_deriv_eval, zero_add, norm_mul, norm_mul, norm_inv] at hc_bound
      have hpos : (0 : ℝ) < ‖p.leadingCoeff‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hlc)
      have h1 : ‖p.leadingCoeff‖⁻¹ * (‖p.eval z - p.eval (c + z)‖ / ‖z - (c + z)‖) ≤
          ‖p.leadingCoeff‖⁻¹ * (((p.natDegree : ℝ) - 1) / (p.natDegree : ℝ) *
            ‖p.derivative.eval z‖) := by
        have hsub1 : ‖p.eval z - p.eval (c + z)‖ = ‖p.eval (c + z) - p.eval z‖ := norm_sub_rev _ _
        have hsub2 : ‖z - (c + z)‖ = ‖c‖ := by
          have : z - (c + z) = -c := by ring
          rw [this, norm_neg]
        rw [hsub1, hsub2]
        calc ‖p.leadingCoeff‖⁻¹ * (‖p.eval (c + z) - p.eval z‖ / ‖c‖)
            = ‖p.leadingCoeff‖⁻¹ * ‖p.eval (c + z) - p.eval z‖ / ‖c‖ := by ring
          _ ≤ ((p.natDegree : ℝ) - 1) / (p.natDegree : ℝ) *
                (‖p.leadingCoeff‖⁻¹ * ‖p.derivative.eval z‖) := hc_bound
          _ = ‖p.leadingCoeff‖⁻¹ * (((p.natDegree : ℝ) - 1) / (p.natDegree : ℝ) *
                ‖p.derivative.eval z‖) := by ring
      exact le_of_mul_le_mul_left h1 hpos

/- ### Part A: All roots are real -/

private lemma real_roots_monic_nodup (f : Polynomial ℝ) (n : ℕ) (hn : 1 ≤ n)
    (hmon : f.Monic) (hdeg : f.natDegree = n + 1)
    (hf0 : f.eval 0 = 0) (hf'0 : f.derivative.eval 0 ≠ 0)
    (hcard : f.roots.card = n + 1) (hnodup : f.roots.Nodup) :
    ∃ c : ℝ, f.derivative.eval c = 0 ∧
      |f.eval c| / |c| ≤ (((n + 1 : ℕ) : ℝ) - 1) / ((n + 1 : ℕ) : ℝ) * |f.derivative.eval 0| := by
  set d : ℕ := n + 1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  -- Order the `n + 1` distinct real roots of `f` strictly increasingly
  have hfinset_card : f.roots.toFinset.card = n + 1 := by
    rw [Multiset.toFinset_card_of_nodup hnodup, hcard]
  let rEmb : Fin (n + 1) ↪o ℝ := f.roots.toFinset.orderEmbOfFin hfinset_card
  let r : Fin (n + 1) → ℝ := fun i => rEmb i
  have hr_strict : StrictMono r := rEmb.strictMono
  have hr_root : ∀ i : Fin (n + 1), f.eval (r i) = 0 := by
    intro i
    have hmem : r i ∈ f.roots.toFinset := Finset.orderEmbOfFin_mem _ hfinset_card i
    rw [Multiset.mem_toFinset] at hmem
    exact (mem_roots hmon.ne_zero).mp hmem
  have hf_eq_prod : f = ∏ i : Fin (n + 1), (X - C (r i)) := by
    have hsplits : f.Splits := splits_iff_card_roots.mpr (by rw [hcard, hdeg])
    have h1 : f = (f.roots.map fun a => X - C a).prod :=
      hsplits.eq_prod_roots_of_monic hmon
    have h2 : f.roots.toFinset.val = f.roots :=
      (Multiset.toFinset_val f.roots).trans (Multiset.dedup_eq_self.mpr hnodup)
    rw [h1, ← h2]
    change ∏ a ∈ f.roots.toFinset, (X - C a) = ∏ i : Fin (n + 1), (X - C (r i))
    symm
    refine Finset.prod_bij (fun i _ => r i) ?_ ?_ ?_ ?_
    · intro i _
      exact Finset.orderEmbOfFin_mem _ hfinset_card i
    · intro i₁ _ i₂ _ h
      exact hr_strict.injective h
    · intro a ha
      have hrange : Set.range rEmb = (f.roots.toFinset : Set ℝ) :=
        Finset.range_orderEmbOfFin _ hfinset_card
      have : a ∈ Set.range rEmb := by rwa [hrange]
      obtain ⟨i, rfl⟩ := this
      exact ⟨i, Finset.mem_univ i, rfl⟩
    · intro i _
      rfl
  -- By Rolle's theorem, find critical points `c j ∈ (r j.castSucc, r j.succ)`
  have hrolle : ∀ j : Fin n, ∃ y ∈ Set.Ioo (r j.castSucc) (r j.succ), f.derivative.eval y = 0 := by
    intro j
    have hlt : r j.castSucc < r j.succ := hr_strict Fin.castSucc_lt_succ
    have hcont : ContinuousOn (fun x => f.eval x) (Set.Icc (r j.castSucc) (r j.succ)) :=
      f.continuous.continuousOn
    have hderiv : ∀ x ∈ Set.Ioo (r j.castSucc) (r j.succ),
        HasDerivAt (fun x => f.eval x) (f.derivative.eval x) x :=
      fun x _ => f.hasDerivAt x
    have heq : f.eval (r j.castSucc) = f.eval (r j.succ) := by
      rw [hr_root, hr_root]
    exact exists_hasDerivAt_eq_zero hlt hcont heq hderiv
  choose c hc_mem hc_root using hrolle
  have hc_gt : ∀ j : Fin n, r j.castSucc < c j := fun j => (hc_mem j).1
  have hc_lt : ∀ j : Fin n, c j < r j.succ := fun j => (hc_mem j).2
  have hc_strict : StrictMono c := by
    intro j₁ j₂ hlt
    have hle : j₁.succ ≤ j₂.castSucc := Fin.succ_le_castSucc_iff.mpr hlt
    exact ((hc_lt j₁).trans_le (hr_strict.monotone hle)).trans (hc_gt j₂)
  have hc_ne_zero : ∀ j : Fin n, c j ≠ 0 := by
    intro j h0
    have h := hc_root j
    rw [h0] at h
    exact hf'0 h
  -- Factor `f.derivative = C d * ∏ k, (X - C (c k))`
  have hf'_eq : f.derivative = C (d : ℝ) * ∏ k : Fin n, (X - C (c k)) := by
    set g : Polynomial ℝ := C (d : ℝ) * ∏ k : Fin n, (X - C (c k))
    have hprod_monic : (∏ k : Fin n, (X - C (c k))).Monic :=
      monic_prod_of_monic _ _ fun k _ => monic_X_sub_C (c k)
    have hprod_deg : (∏ k : Fin n, (X - C (c k))).natDegree = n := by
      rw [natDegree_prod_of_monic _ _ (fun k _ => monic_X_sub_C (c k))]
      simp
    have hg_deg : g.natDegree = n := by
      rw [natDegree_C_mul hd_ne, hprod_deg]
    have hg_lc : g.leadingCoeff = (d : ℝ) := by
      rw [leadingCoeff_mul, leadingCoeff_C, hprod_monic.leadingCoeff, mul_one]
    obtain ⟨hf'_deg, hf'_lc⟩ := derivative_natDegree_and_leadingCoeff hmon hdeg
    have hdiff_coeff : ∀ m, n ≤ m → (f.derivative - g).coeff m = 0 := by
      intro m hm
      rw [coeff_sub]
      rcases eq_or_lt_of_le hm with rfl | hlt
      · have h1 : f.derivative.coeff n = f.derivative.leadingCoeff := by
          rw [← hf'_deg]; rfl
        have h2 : g.coeff n = g.leadingCoeff := by
          rw [← hg_deg]; rfl
        rw [h1, h2, hf'_lc, hg_lc, sub_self]
      · rw [coeff_eq_zero_of_natDegree_lt (hf'_deg ▸ hlt),
          coeff_eq_zero_of_natDegree_lt (hg_deg ▸ hlt), sub_self]
    have hdiff_deg : (f.derivative - g).natDegree < n := by
      by_cases h0 : f.derivative - g = 0
      · rw [h0, natDegree_zero]; omega
      · by_contra hge
        push Not at hge
        exact leadingCoeff_ne_zero.mpr h0 (hdiff_coeff _ hge)
    have hdiff_zero : f.derivative - g = 0 := by
      refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (f.derivative - g)
        (Finset.univ.image c) ?_ ?_
      · intro a ha
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
        simp only [eval_sub, hc_root j, g, eval_mul, eval_C, eval_prod, eval_X]
        have hprod0 : ∏ k : Fin n, (c j - c k) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _)
        simp [hprod0]
      · rw [Finset.card_image_of_injective _ hc_strict.injective, Finset.card_fin]
        exact hdiff_deg
    exact sub_eq_zero.mp hdiff_zero
  -- Formula for `f''(c j)`
  have hf''_eval : ∀ j : Fin n,
      f.derivative.derivative.eval (c j) = (d : ℝ) * ∏ k ∈ Finset.univ.erase j, (c j - c k) := by
    intro j
    rw [hf'_eq, derivative_C_mul, eval_mul, eval_C,
      derivative_prod_linear_eval Finset.univ c j (Finset.mem_univ j)]
  have hf''_ne : ∀ j : Fin n, f.derivative.derivative.eval (c j) ≠ 0 := by
    intro j
    rw [hf''_eval j]
    refine mul_ne_zero hd_ne (Finset.prod_ne_zero_iff.mpr fun k hk => ?_)
    exact sub_ne_zero.mpr (hc_strict.injective.ne (Finset.ne_of_mem_erase hk).symm)
  -- Sign lemma: `f(c j) * f''(c j) < 0`
  have hsign : ∀ j : Fin n, f.eval (c j) * f.derivative.derivative.eval (c j) < 0 := by
    intro j
    let φ : Fin n → Fin (n + 1) := fun k => if k < j then k.castSucc else k.succ
    have hφ_mem : ∀ k ∈ Finset.univ.erase j,
        φ k ∈ (Finset.univ.erase j.castSucc).erase j.succ := by
      intro k hk
      have hkj : k ≠ j := Finset.ne_of_mem_erase hk
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, φ]
      split_ifs with hlt
      · refine ⟨?_, ?_⟩
        · intro heq
          have hv := congrArg Fin.val heq
          simp only [Fin.val_castSucc, Fin.val_succ] at hv
          have : k.val < j.val := hlt
          omega
        · intro heq
          have hv := congrArg Fin.val heq
          simp only [Fin.val_castSucc] at hv
          have : k.val < j.val := hlt
          omega
      · have hjk : j < k := lt_of_le_of_ne (not_lt.mp hlt) hkj.symm
        have hjk_val : j.val < k.val := hjk
        refine ⟨?_, ?_⟩
        · intro heq
          have hv := congrArg Fin.val heq
          simp only [Fin.val_succ] at hv
          omega
        · intro heq
          have hv := congrArg Fin.val heq
          simp only [Fin.val_succ, Fin.val_castSucc] at hv
          omega
    have hφ_inj : ∀ k₁ ∈ Finset.univ.erase j, ∀ k₂ ∈ Finset.univ.erase j,
        φ k₁ = φ k₂ → k₁ = k₂ := by
      intro k₁ hk₁ k₂ hk₂ heq
      have h1 : k₁ ≠ j := Finset.ne_of_mem_erase hk₁
      have h2 : k₂ ≠ j := Finset.ne_of_mem_erase hk₂
      simp only [φ] at heq
      split_ifs at heq with hlt1 hlt2 hlt2
      · exact Fin.ext (by have hv := congrArg Fin.val heq; simpa using hv)
      · have hjk₂ : j < k₂ := lt_of_le_of_ne (not_lt.mp hlt2) h2.symm
        have hv := congrArg Fin.val heq
        simp only [Fin.val_castSucc, Fin.val_succ] at hv
        have : k₁.val < j.val := hlt1
        have : j.val < k₂.val := hjk₂
        omega
      · have hjk₁ : j < k₁ := lt_of_le_of_ne (not_lt.mp hlt1) h1.symm
        have hv := congrArg Fin.val heq
        simp only [Fin.val_succ, Fin.val_castSucc] at hv
        have : j.val < k₁.val := hjk₁
        have : k₂.val < j.val := hlt2
        omega
      · exact Fin.ext (by have hv := congrArg Fin.val heq; simp at hv; omega)
    have hφ_surj : ∀ i ∈ (Finset.univ.erase j.castSucc).erase j.succ,
        ∃ k, ∃ (_ : k ∈ Finset.univ.erase j), φ k = i := by
      intro i hi
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
      obtain ⟨hi_succ, hi_cast⟩ := hi
      by_cases hlt : i.val < j.val
      · refine ⟨⟨i.val, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
        · intro heq; have := congrArg Fin.val heq; simp at this; omega
        · simp only [φ, Fin.lt_def, hlt, ↓reduceIte]
          exact Fin.ext rfl
      · have hgt : j.val + 1 < i.val := by
          have hne1 : i.val ≠ j.val := fun h => hi_cast (Fin.ext h)
          have hne2 : i.val ≠ j.val + 1 := fun h => hi_succ (Fin.ext h)
          omega
        refine ⟨⟨i.val - 1, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
        · intro heq; have := congrArg Fin.val heq; simp at this; omega
        · have hnotlt : ¬ (⟨i.val - 1, by omega⟩ : Fin n) < j := by
            simp only [Fin.lt_def]; omega
          simp only [φ, hnotlt, ↓reduceIte]
          exact Fin.ext (by simp; omega)
    have hf_eval_split : f.eval (c j) = (c j - r j.castSucc) * (c j - r j.succ) *
        ∏ k ∈ Finset.univ.erase j, (c j - r (φ k)) := by
      rw [hf_eq_prod, eval_prod]
      simp only [eval_sub, eval_X, eval_C]
      have hne_pair : j.succ ≠ j.castSucc := (Fin.castSucc_lt_succ (i := j)).ne'
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j.castSucc),
        ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hne_pair, Finset.mem_univ j.succ⟩),
        ← mul_assoc]
      congr 1
      symm
      exact Finset.prod_bij (fun k _ => φ k) hφ_mem hφ_inj hφ_surj (fun _ _ => rfl)
    rw [hf_eval_split, hf''_eval j]
    have hpair_prod : (∏ k ∈ Finset.univ.erase j, (c j - r (φ k))) *
        (∏ k ∈ Finset.univ.erase j, (c j - c k)) =
        ∏ k ∈ Finset.univ.erase j, ((c j - r (φ k)) * (c j - c k)) :=
      (Finset.prod_mul_distrib).symm
    have hrearr : ((c j - r j.castSucc) * (c j - r j.succ) *
          ∏ k ∈ Finset.univ.erase j, (c j - r (φ k))) *
          ((d : ℝ) * ∏ k ∈ Finset.univ.erase j, (c j - c k)) =
        (d : ℝ) * (c j - r j.castSucc) * (c j - r j.succ) *
          ∏ k ∈ Finset.univ.erase j, ((c j - r (φ k)) * (c j - c k)) := by
      rw [← hpair_prod]; ring
    rw [hrearr]
    have hpos_prod : 0 < ∏ k ∈ Finset.univ.erase j, ((c j - r (φ k)) * (c j - c k)) := by
      refine Finset.prod_pos fun k hk => ?_
      have hkj : k ≠ j := Finset.ne_of_mem_erase hk
      simp only [φ]
      split_ifs with hlt
      · have h1 : r k.castSucc < c j :=
          (hr_strict (Fin.castSucc_lt_castSucc_iff.mpr hlt)).trans (hc_gt j)
        have h2 : c k < c j := hc_strict hlt
        exact mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)
      · have hgt : j < k := lt_of_le_of_ne (not_lt.mp hlt) hkj.symm
        have h1 : c j < r k.succ :=
          (hc_lt j).trans (hr_strict (Fin.succ_lt_succ_iff.mpr hgt))
        have h2 : c j < c k := hc_strict hgt
        exact mul_pos_of_neg_of_neg (sub_neg.mpr h1) (sub_neg.mpr h2)
    have hneg_front : (d : ℝ) * (c j - r j.castSucc) * (c j - r j.succ) < 0 := by
      have h1 : 0 < (d : ℝ) * (c j - r j.castSucc) := mul_pos hd_pos (sub_pos.mpr (hc_gt j))
      have h2 : c j - r j.succ < 0 := sub_neg.mpr (hc_lt j)
      exact mul_neg_of_pos_of_neg h1 h2
    exact mul_neg_of_neg_of_pos hneg_front hpos_prod
  -- Lagrange interpolation at `c : Fin n → ℝ`, evaluated at `0`
  have hlagrange : ∀ P : Polynomial ℝ, (∀ m, n ≤ m → P.coeff m = 0) →
      P.eval 0 = ∑ j : Fin n,
        P.eval (c j) * (f.derivative.eval 0 / (-c j * f.derivative.derivative.eval (c j))) := by
    intro P hP
    let L : Fin n → Polynomial ℝ := fun j =>
      ∏ k ∈ Finset.univ.erase j, (C (c j - c k)⁻¹ * (X - C (c k)))
    have hL_deg : ∀ j : Fin n, (L j).natDegree ≤ n - 1 := by
      intro j
      calc (L j).natDegree ≤ ∑ k ∈ Finset.univ.erase j, (C (c j - c k)⁻¹ * (X - C (c k))).natDegree :=
            natDegree_prod_le _ _
        _ ≤ ∑ _k ∈ Finset.univ.erase j, 1 := by
            refine Finset.sum_le_sum fun k _ => ?_
            exact (natDegree_C_mul_le _ _).trans (by simp)
        _ = n - 1 := by simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
    have hL_eval_self : ∀ j : Fin n, (L j).eval (c j) = 1 := by
      intro j
      simp only [L, eval_prod, eval_mul, eval_C, eval_sub, eval_X]
      refine Finset.prod_eq_one fun k hk => ?_
      exact inv_mul_cancel₀ (sub_ne_zero.mpr (hc_strict.injective.ne (Finset.ne_of_mem_erase hk).symm))
    have hL_eval_ne : ∀ j m : Fin n, m ≠ j → (L j).eval (c m) = 0 := by
      intro j m hmj
      simp only [L, eval_prod, eval_mul, eval_C, eval_sub, eval_X]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hmj, Finset.mem_univ m⟩) (by simp)
    set D : Polynomial ℝ := P - ∑ j : Fin n, C (P.eval (c j)) * L j
    have hD_coeff : ∀ m, n ≤ m → D.coeff m = 0 := by
      intro m hm
      rw [coeff_sub, hP m hm, zero_sub, neg_eq_zero, finsetSum_coeff]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [coeff_C_mul]
      have hlt : (L j).natDegree < m := lt_of_le_of_lt (hL_deg j) (by omega)
      rw [coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
    have hD_deg : D.natDegree < n := by
      by_cases h0 : D = 0
      · rw [h0, natDegree_zero]; omega
      · by_contra hge
        push Not at hge
        exact leadingCoeff_ne_zero.mpr h0 (hD_coeff _ hge)
    have hD_zero : D = 0 := by
      refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' D (Finset.univ.image c) ?_ ?_
      · intro a ha
        obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp ha
        simp only [D, eval_sub, eval_finsetSum, eval_mul, eval_C]
        rw [Finset.sum_eq_single m]
        · rw [hL_eval_self m, mul_one, sub_self]
        · intro j _ hjm
          rw [hL_eval_ne j m hjm.symm, mul_zero]
        · intro h; exact (h (Finset.mem_univ m)).elim
      · rw [Finset.card_image_of_injective _ hc_strict.injective, Finset.card_fin]
        exact hD_deg
    have hP_eval0 : P.eval 0 = ∑ j : Fin n, P.eval (c j) * (L j).eval 0 := by
      have h0 : D.eval 0 = 0 := by rw [hD_zero, eval_zero]
      simp only [D, eval_sub, eval_finsetSum, eval_mul, eval_C] at h0
      exact sub_eq_zero.mp h0
    rw [hP_eval0]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    -- Show `(L j).eval 0 = f'(0) / (-c j * f''(c j))`
    have hLj0 : (L j).eval 0 =
        (∏ k ∈ Finset.univ.erase j, (-c k)) / (∏ k ∈ Finset.univ.erase j, (c j - c k)) := by
      simp only [L, eval_prod, eval_mul, eval_C, eval_sub, eval_X, zero_sub]
      rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, inv_mul_eq_div]
    have hf'0_eq : f.derivative.eval 0 =
        (d : ℝ) * (-c j) * ∏ k ∈ Finset.univ.erase j, (-c k) := by
      rw [hf'_eq, eval_mul, eval_C, eval_prod]
      simp only [eval_sub, eval_X, eval_C, zero_sub]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), mul_assoc]
    have hprod_ne : (∏ k ∈ Finset.univ.erase j, (c j - c k)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k hk =>
        sub_ne_zero.mpr (hc_strict.injective.ne (Finset.ne_of_mem_erase hk).symm)
    rw [hLj0, hf'0_eq, hf''_eval j]
    field_simp [hd_ne, hc_ne_zero j, hprod_ne]
  -- Apply Lagrange interpolation to `P = 1`
  have hsum_weights : (1 : ℝ) = ∑ j : Fin n,
      f.derivative.eval 0 / (-c j * f.derivative.derivative.eval (c j)) := by
    have h1 := hlagrange 1 (fun m hm => by
      rw [coeff_one]; simp [show m ≠ 0 by omega])
    simpa using h1
  have habs_weights : |f.derivative.eval 0|⁻¹ ≤
      ∑ j : Fin n, |(c j * f.derivative.derivative.eval (c j))⁻¹| := by
    have h1 : (f.derivative.eval 0)⁻¹ =
        ∑ j : Fin n, (-c j * f.derivative.derivative.eval (c j))⁻¹ := by
      have hmul : f.derivative.eval 0 *
          (∑ j : Fin n, (-c j * f.derivative.derivative.eval (c j))⁻¹) = 1 := by
        rw [Finset.mul_sum]
        simpa [div_eq_mul_inv] using hsum_weights.symm
      exact (mul_left_cancel₀ hf'0 (hmul.trans (mul_inv_cancel₀ hf'0).symm)).symm
    calc |f.derivative.eval 0|⁻¹ = |(f.derivative.eval 0)⁻¹| := (abs_inv _).symm
      _ = |∑ j : Fin n, (-c j * f.derivative.derivative.eval (c j))⁻¹| := by rw [h1]
      _ ≤ ∑ j : Fin n, |(-c j * f.derivative.derivative.eval (c j))⁻¹| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin n, |(c j * f.derivative.derivative.eval (c j))⁻¹| := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [neg_mul, inv_neg, abs_neg]
  -- Apply Lagrange interpolation to `h = f.divX - C d⁻¹ * f'`
  let h : Polynomial ℝ := f.divX - C (d : ℝ)⁻¹ * f.derivative
  have hh_coeff : ∀ m, n ≤ m → h.coeff m = 0 := by
    intro m hm
    simp only [h, coeff_sub, coeff_divX, coeff_C_mul, coeff_derivative]
    rcases eq_or_lt_of_le hm with rfl | hlt
    · have hnd : (n : ℝ) + 1 = (d : ℝ) := by simp [d]
      rw [hnd, mul_comm (f.coeff (n + 1)), inv_mul_cancel_left₀ hd_ne, sub_self]
    · have hgt : f.natDegree < m + 1 := by omega
      rw [coeff_eq_zero_of_natDegree_lt hgt]
      ring
  have hh_eval0 : h.eval 0 = ((d : ℝ) - 1) / (d : ℝ) * f.derivative.eval 0 := by
    simp only [h, eval_sub, eval_mul, eval_C]
    have hdivX0 : f.divX.eval 0 = f.derivative.eval 0 := by
      rw [← coeff_zero_eq_eval_zero, coeff_divX, ← coeff_zero_eq_eval_zero, coeff_derivative]
      simp
    rw [hdivX0]
    field_simp [hd_ne]
  have hh_eval_c : ∀ j : Fin n, h.eval (c j) = f.eval (c j) / c j := by
    intro j
    simp only [h, eval_sub, eval_mul, eval_C, hc_root j, mul_zero, sub_zero]
    have hmul : c j * f.divX.eval (c j) = f.eval (c j) := by
      have hX : X * f.divX = f := by
        have h0 : f.coeff 0 = 0 := by rwa [coeff_zero_eq_eval_zero]
        have := X_mul_divX_add f
        rw [h0, C_0, add_zero] at this
        exact this
      have := congrArg (eval (c j)) hX
      simpa using this
    exact eq_div_of_mul_eq (hc_ne_zero j) (by linarith)
  have hlag_h := hlagrange h hh_coeff
  rw [hh_eval0] at hlag_h
  have hmain_eq : ((d : ℝ) - 1) / (d : ℝ) =
      ∑ j : Fin n, (|f.eval (c j)| / |c j|) * |(c j * f.derivative.derivative.eval (c j))⁻¹| := by
    have hdiv : ((d : ℝ) - 1) / (d : ℝ) =
        ∑ j : Fin n, (f.eval (c j) / c j) / (-c j * f.derivative.derivative.eval (c j)) := by
      have hmul : ((d : ℝ) - 1) / (d : ℝ) * f.derivative.eval 0 =
          f.derivative.eval 0 *
            ∑ j : Fin n, (f.eval (c j) / c j) / (-c j * f.derivative.derivative.eval (c j)) := by
        rw [hlag_h, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hh_eval_c j]
        ring
      exact mul_right_cancel₀ hf'0 (by linarith)
    rw [hdiv]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hterm_pos : 0 < (f.eval (c j) / c j) / (-c j * f.derivative.derivative.eval (c j)) := by
      have hrew : (f.eval (c j) / c j) / (-c j * f.derivative.derivative.eval (c j)) =
          -(f.eval (c j) * f.derivative.derivative.eval (c j)) /
            (c j ^ 2 * f.derivative.derivative.eval (c j) ^ 2) := by
        field_simp [hc_ne_zero j, hf''_ne j]
      rw [hrew]
      exact div_pos (neg_pos.mpr (hsign j))
        (mul_pos (sq_pos_of_ne_zero (hc_ne_zero j)) (sq_pos_of_ne_zero (hf''_ne j)))
    rw [← abs_of_pos hterm_pos, abs_div, abs_div, div_eq_mul_inv, abs_mul, abs_neg,
      abs_inv, abs_mul]
  -- Conclude by contradiction
  by_contra hcontra
  push Not at hcontra
  have hstrict : ∑ j : Fin n,
      ((((d : ℝ) - 1) / (d : ℝ) * |f.derivative.eval 0|) *
        |(c j * f.derivative.derivative.eval (c j))⁻¹|) <
      ∑ j : Fin n,
      ((|f.eval (c j)| / |c j|) * |(c j * f.derivative.derivative.eval (c j))⁻¹|) := by
    refine Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) fun j _ => ?_
    have hw_pos : 0 < |(c j * f.derivative.derivative.eval (c j))⁻¹| :=
      abs_pos.mpr (inv_ne_zero (mul_ne_zero (hc_ne_zero j) (hf''_ne j)))
    exact mul_lt_mul_of_pos_right (hcontra (c j) (hc_root j)) hw_pos
  rw [← hmain_eq, ← Finset.mul_sum] at hstrict
  have hbound_nonneg : 0 ≤ ((d : ℝ) - 1) / (d : ℝ) * |f.derivative.eval 0| := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
    exact mul_nonneg (div_nonneg (by linarith) hd_pos.le) (abs_nonneg _)
  have hge : ((d : ℝ) - 1) / (d : ℝ) ≤
      (((d : ℝ) - 1) / (d : ℝ) * |f.derivative.eval 0|) *
        ∑ j : Fin n, |(c j * f.derivative.derivative.eval (c j))⁻¹| := by
    calc ((d : ℝ) - 1) / (d : ℝ)
        = (((d : ℝ) - 1) / (d : ℝ) * |f.derivative.eval 0|) * |f.derivative.eval 0|⁻¹ := by
          have : |f.derivative.eval 0| ≠ 0 := abs_ne_zero.mpr hf'0
          field_simp [this]
      _ ≤ (((d : ℝ) - 1) / (d : ℝ) * |f.derivative.eval 0|) *
            ∑ j : Fin n, |(c j * f.derivative.derivative.eval (c j))⁻¹| :=
          mul_le_mul_of_nonneg_left habs_weights hbound_nonneg
  linarith

private lemma real_roots_monic (f : Polynomial ℝ) (hmon : f.Monic) (hd : 2 ≤ f.natDegree)
    (hf0 : f.eval 0 = 0) (hf'0 : f.derivative.eval 0 ≠ 0) (hcard : f.roots.card = f.natDegree) :
    ∃ c : ℝ, f.derivative.eval c = 0 ∧
      |f.eval c| / |c| ≤ ((f.natDegree : ℝ) - 1) / (f.natDegree : ℝ) * |f.derivative.eval 0| := by
  by_cases hnodup : f.roots.Nodup
  · obtain ⟨n, hn_eq⟩ : ∃ n, f.natDegree = n + 1 := ⟨f.natDegree - 1, by omega⟩
    have hn : 1 ≤ n := by omega
    rw [hn_eq] at hcard ⊢
    exact real_roots_monic_nodup f n hn hmon hn_eq hf0 hf'0 hcard hnodup
  · -- `f` has a repeated root `r`, which satisfies `f(r) = 0` and `f'(r) = 0`
    rw [Multiset.nodup_iff_count_le_one] at hnodup
    push Not at hnodup
    obtain ⟨r, hr⟩ := hnodup
    have hmult : 2 ≤ f.rootMultiplicity r := by
      rw [← count_roots]
      omega
    have hdvd : (X - C r) ^ 2 ∣ f := (pow_dvd_pow _ hmult).trans (pow_rootMultiplicity_dvd f r)
    obtain ⟨g, rfl⟩ := hdvd
    refine ⟨r, ?_, ?_⟩
    · simp [derivative_mul, pow_two]
    · simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_self, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_mul, abs_zero, zero_div]
      have h1 : (1 : ℝ) ≤ ((X - C r) ^ 2 * g).natDegree := by exact_mod_cast (by omega : 1 ≤ _)
      have h2 : (0 : ℝ) ≤ ((X - C r) ^ 2 * g).natDegree := by positivity
      exact mul_nonneg (div_nonneg (by linarith) h2) (abs_nonneg _)

/- ### Part B: All nonzero roots have the same norm -/

private lemma vandermonde_det_sq_le (n : ℕ) (hn : 1 ≤ n) (u : Fin n → ℂ)
    (hu : ∀ i, ‖u i‖ = 1) :
    ‖(Matrix.vandermonde u).det‖ ^ 2 ≤ (n : ℝ) ^ n := by
  let V : Matrix (Fin n) (Fin n) ℂ := Matrix.vandermonde u
  let H : Matrix (Fin n) (Fin n) ℂ := V * Vᴴ
  have hH : H.IsHermitian := Matrix.isHermitian_mul_conjTranspose_self V
  have heig_nonneg : ∀ i : Fin n, 0 ≤ hH.eigenvalues i :=
    Matrix.eigenvalues_self_mul_conjTranspose_nonneg V
  have hdet_eq : ‖V.det‖ ^ 2 = ∏ i : Fin n, hH.eigenvalues i := by
    have h1 : H.det = ((‖V.det‖ ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.det_mul, Matrix.det_conjTranspose, RCLike.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
    have h2 : H.det = ((∏ i : Fin n, hH.eigenvalues i : ℝ) : ℂ) := by
      rw [hH.det_eq_prod_eigenvalues]
      push_cast
      rfl
    exact Complex.ofReal_injective (h1.symm.trans h2)
  have htrace_eq : ∑ i : Fin n, hH.eigenvalues i = (n : ℝ) * (n : ℝ) := by
    have h1 : H.trace = (((n : ℝ) * (n : ℝ) : ℝ) : ℂ) := by
      simp only [H, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        V, Matrix.vandermonde_apply, RCLike.star_def]
      have hterm : ∀ i j : Fin n, u i ^ j.val * starRingEnd ℂ (u i) ^ j.val = 1 := by
        intro i j
        rw [← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu i]
        norm_num
      simp only [map_pow, hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, Complex.ofReal_mul, Complex.ofReal_natCast]
    have h2 : H.trace = ((∑ i : Fin n, hH.eigenvalues i : ℝ) : ℂ) := by
      rw [hH.trace_eq_sum_eigenvalues]
      push_cast
      rfl
    exact Complex.ofReal_injective (h2.symm.trans h1)
  rw [hdet_eq]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hamgm := Real.geom_mean_le_arith_mean (Finset.univ : Finset (Fin n))
    (fun _ => (1 : ℝ)) hH.eigenvalues
    (fun _ _ => zero_le_one)
    (by simp [hn_pos])
    (fun i _ => heig_nonneg i)
  simp only [Real.rpow_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, one_mul, htrace_eq] at hamgm
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => heig_nonneg i) _)
    hamgm n
  have hcancel : ((∏ i : Fin n, hH.eigenvalues i) ^ (n : ℝ)⁻¹) ^ n =
      ∏ i : Fin n, hH.eigenvalues i := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Finset.prod_nonneg fun i _ => heig_nonneg i),
      inv_mul_cancel₀ hn_pos.ne', Real.rpow_one]
  rw [hcancel, mul_div_cancel_right₀ _ hn_pos.ne'] at hpow
  exact hpow

private lemma prod_erase_eq_sq_prod_Ioi {n : ℕ} (f : Fin n → Fin n → ℝ)
    (hsym : ∀ i j, f i j = f j i) :
    (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, f i j) =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f i j) ^ 2 := by
  have hsplit : ∀ i : Fin n, Finset.univ.erase i = Finset.Iio i ∪ Finset.Ioi i := by
    intro i
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_Iio,
      Finset.mem_Ioi]
    exact ne_iff_lt_or_gt
  have hdisj : ∀ i : Fin n, Disjoint (Finset.Iio i) (Finset.Ioi i) := by
    intro i
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_Iio, Finset.mem_Ioi] at hj1 hj2
    exact lt_asymm hj1 hj2
  have h1 : (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, f i j) =
      (∏ i : Fin n, ∏ j ∈ Finset.Iio i, f i j) * (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f i j) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hsplit i, Finset.prod_union (hdisj i)]
  have h2 : (∏ i : Fin n, ∏ j ∈ Finset.Iio i, f i j) =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f i j := by
    rw [Finset.prod_sigma', Finset.prod_sigma']
    refine Finset.prod_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, Finset.mem_Ioi, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ heq
      cases p₁; cases p₂
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      rcases heq with ⟨rfl, rfl⟩
      rfl
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hq
      exact ⟨⟨q.2, q.1⟩, by simpa using hq, rfl⟩
    · intro p _
      exact hsym p.1 p.2
  rw [h1, h2, sq]

private lemma same_norm_monic (q : Polynomial ℂ) (hmon : q.Monic) (hd : 2 ≤ q.natDegree)
    (hq0 : q.eval 0 = 0) (hq'0 : q.derivative.eval 0 ≠ 0)
    (hnorm : ∀ x y : ℂ, q.eval x = 0 → q.eval y = 0 → x ≠ 0 → y ≠ 0 → ‖x‖ = ‖y‖) :
    ∃ c : ℂ, q.derivative.eval c = 0 ∧
      ‖q.eval c‖ / ‖c‖ ≤ ((q.natDegree : ℝ) - 1) / (q.natDegree : ℝ) * ‖q.derivative.eval 0‖ := by
  obtain ⟨n, hdeg⟩ : ∃ n, q.natDegree = n + 1 := ⟨q.natDegree - 1, by omega⟩
  have hn : 1 ≤ n := by omega
  set d : ℕ := n + 1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  -- Write `q = X * g` with `g = q.divX`
  let g : Polynomial ℂ := q.divX
  have hq_eq : X * g = q := by
    have h0 : q.coeff 0 = 0 := by rwa [coeff_zero_eq_eval_zero]
    have := X_mul_divX_add q
    rw [h0, C_0, add_zero] at this
    exact this
  have hg_monic : g.Monic := by
    have h1 : (X * g).leadingCoeff = 1 := by rw [hq_eq]; exact hmon.leadingCoeff
    rw [leadingCoeff_mul, leadingCoeff_X, one_mul] at h1
    exact h1
  have hg_deg : g.natDegree = n := by
    have h1 : (X * g).natDegree = g.natDegree + 1 := by
      rw [natDegree_X_mul hg_monic.ne_zero]
    rw [hq_eq, hdeg] at h1
    omega
  have hq'_eq_sum : q.derivative = g + X * g.derivative := by
    rw [← hq_eq, derivative_mul, derivative_X, one_mul]
  have hq'0_eq_g0 : q.derivative.eval 0 = g.eval 0 := by
    rw [hq'_eq_sum]; simp
  have hg0_ne : g.eval 0 ≠ 0 := by rwa [← hq'0_eq_g0]
  -- Extract the `n` roots `r : Fin n → ℂ` of `g` (with multiplicity)
  have hg_splits : g.Splits := IsAlgClosed.splits g
  have hg_roots_card : g.roots.card = n := by
    rw [splits_iff_card_roots.mp hg_splits, hg_deg]
  let r : Fin n → ℂ := fun i =>
    g.roots.toList.get (i.cast (by rw [Multiset.length_toList, hg_roots_card]))
  have hg_eq_prod : g = ∏ i : Fin n, (X - C (r i)) := by
    rw [hg_splits.eq_prod_roots_of_monic hg_monic]
    exact multiset_map_prod_eq_fin_prod g.roots (fun a => X - C a) hg_roots_card
  have hr_g_root : ∀ i : Fin n, g.eval (r i) = 0 := by
    intro i
    rw [hg_eq_prod, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hr_q_root : ∀ i : Fin n, q.eval (r i) = 0 := by
    intro i
    rw [← hq_eq, eval_mul, hr_g_root i, mul_zero]
  have hr_ne_zero : ∀ i : Fin n, r i ≠ 0 := by
    intro i h0
    have := hr_g_root i
    rw [h0] at this
    exact hg0_ne this
  let i0 : Fin n := ⟨0, by omega⟩
  set R : ℝ := ‖r i0‖
  have hR_pos : 0 < R := norm_pos_iff.mpr (hr_ne_zero i0)
  have hr_norm : ∀ i : Fin n, ‖r i‖ = R := fun i =>
    hnorm (r i) (r i0) (hr_q_root i) (hr_q_root i0) (hr_ne_zero i) (hr_ne_zero i0)
  have hq'0_norm : ‖q.derivative.eval 0‖ = R ^ n := by
    rw [hq'0_eq_g0, hg_eq_prod, eval_prod, norm_prod]
    simp only [eval_sub, eval_X, eval_C, zero_sub, norm_neg, hr_norm, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  -- Extract the `n` roots `c : Fin n → ℂ` of `q.derivative` (with multiplicity)
  obtain ⟨hq'_deg, hq'_lc⟩ := derivative_natDegree_and_leadingCoeff hmon hdeg
  have hq'_splits : q.derivative.Splits := IsAlgClosed.splits q.derivative
  have hq'_roots_card : q.derivative.roots.card = n := by
    rw [splits_iff_card_roots.mp hq'_splits, hq'_deg]
  let c : Fin n → ℂ := fun j =>
    q.derivative.roots.toList.get (j.cast (by rw [Multiset.length_toList, hq'_roots_card]))
  have hq'_eq_prod : q.derivative = C (d : ℂ) * ∏ j : Fin n, (X - C (c j)) := by
    conv_lhs => rw [hq'_splits.eq_prod_roots, hq'_lc]
    congr 1
    exact multiset_map_prod_eq_fin_prod q.derivative.roots (fun a => X - C a) hq'_roots_card
  have hc_root : ∀ j : Fin n, q.derivative.eval (c j) = 0 := by
    intro j
    rw [hq'_eq_prod, eval_mul, eval_prod]
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp), mul_zero]
  have hc_ne_zero : ∀ j : Fin n, c j ≠ 0 := by
    intro j h0
    have h := hc_root j
    rw [h0] at h
    exact hq'0 h
  -- Resultant product identity in norms
  have hprod_eval : ∏ j : Fin n, (‖q.eval (c j)‖ / ‖c j‖) =
      (d : ℝ)⁻¹ ^ n * R ^ n *
        ∏ i : Fin n, ∏ k ∈ Finset.univ.erase i, ‖r i - r k‖ := by
    have h1 : ∀ j : Fin n, ‖q.eval (c j)‖ / ‖c j‖ = ‖g.eval (c j)‖ := by
      intro j
      rw [← hq_eq, eval_mul, eval_X, norm_mul,
        mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr (hc_ne_zero j))]
    simp_rw [h1]
    have h2 : ∏ j : Fin n, ‖g.eval (c j)‖ = ∏ i : Fin n, ∏ j : Fin n, ‖r i - c j‖ := by
      calc ∏ j : Fin n, ‖g.eval (c j)‖
          = ∏ j : Fin n, ∏ i : Fin n, ‖c j - r i‖ := by
            refine Finset.prod_congr rfl fun j _ => ?_
            rw [hg_eq_prod, eval_prod, norm_prod]
            simp
        _ = ∏ i : Fin n, ∏ j : Fin n, ‖c j - r i‖ := Finset.prod_comm
        _ = ∏ i : Fin n, ∏ j : Fin n, ‖r i - c j‖ := by
            refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => norm_sub_rev _ _
    have h3 : ∀ i : Fin n, ∏ j : Fin n, ‖r i - c j‖ =
        (d : ℝ)⁻¹ * ‖q.derivative.eval (r i)‖ := by
      intro i
      have hq'r : ‖q.derivative.eval (r i)‖ = (d : ℝ) * ∏ j : Fin n, ‖r i - c j‖ := by
        rw [hq'_eq_prod, eval_mul, eval_C, eval_prod, norm_mul, norm_prod]
        simp
      rw [hq'r, inv_mul_cancel_left₀ hd_ne]
    have h4 : ∀ i : Fin n, ‖q.derivative.eval (r i)‖ =
        R * ∏ k ∈ Finset.univ.erase i, ‖r i - r k‖ := by
      intro i
      rw [hq'_eq_sum, eval_add, hr_g_root i, zero_add, eval_mul, eval_X, hg_eq_prod,
        derivative_prod_linear_eval Finset.univ r i (Finset.mem_univ i),
        norm_mul, hr_norm i, norm_prod]
    rw [h2]
    simp_rw [h3, h4]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_assoc]
  -- Rescale `u i = R⁻¹ * r i` onto the unit circle
  let u : Fin n → ℂ := fun i => (R : ℂ)⁻¹ * r i
  have hu : ∀ i : Fin n, ‖u i‖ = 1 := by
    intro i
    simp [u, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR_pos.le,
      hr_norm i, inv_mul_cancel₀ hR_pos.ne']
  have hdiff_scale : ∏ i : Fin n, ∏ k ∈ Finset.univ.erase i, ‖r i - r k‖ =
      R ^ (n * (n - 1)) * ∏ i : Fin n, ∏ k ∈ Finset.univ.erase i, ‖u i - u k‖ := by
    have hpt : ∀ i k : Fin n, ‖r i - r k‖ = R * ‖u i - u k‖ := by
      intro i k
      have heq : r i - r k = (R : ℂ) * (u i - u k) := by
        simp only [u, ← mul_sub, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hR_pos.ne')]
      rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
    have hinner : ∀ i : Fin n, ∏ k ∈ Finset.univ.erase i, ‖r i - r k‖ =
        R ^ (n - 1) * ∏ k ∈ Finset.univ.erase i, ‖u i - u k‖ := by
      intro i
      simp_rw [hpt]
      rw [Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    simp_rw [hinner]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← pow_mul, mul_comm (n - 1) n]
  have hvand : ∏ i : Fin n, ∏ k ∈ Finset.univ.erase i, ‖u i - u k‖ =
      ‖(Matrix.vandermonde u).det‖ ^ 2 := by
    rw [prod_erase_eq_sq_prod_Ioi (fun i k => ‖u i - u k‖) (fun i k => norm_sub_rev _ _)]
    rw [Matrix.det_vandermonde, norm_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [norm_prod]
    exact Finset.prod_congr rfl fun j _ => norm_sub_rev _ _
  have hprod_le : ∏ j : Fin n, (‖q.eval (c j)‖ / ‖c j‖) ≤
      (((d : ℝ) - 1) / (d : ℝ) * ‖q.derivative.eval 0‖) ^ n := by
    rw [hprod_eval, hdiff_scale, hvand, hq'0_norm]
    have hR_pow : R ^ n * R ^ (n * (n - 1)) = (R ^ n) ^ n := by
      rw [← pow_add, ← pow_mul]
      congr 1
      have : n + n * (n - 1) = n * (1 + (n - 1)) := by ring
      rw [this, show 1 + (n - 1) = n by omega]
    have hdm1 : (d : ℝ) - 1 = (n : ℝ) := by simp [d]
    rw [hdm1, mul_pow, div_pow]
    calc (d : ℝ)⁻¹ ^ n * R ^ n * (R ^ (n * (n - 1)) * ‖(Matrix.vandermonde u).det‖ ^ 2)
        = (d : ℝ)⁻¹ ^ n * (R ^ n * R ^ (n * (n - 1))) * ‖(Matrix.vandermonde u).det‖ ^ 2 := by ring
      _ = (d : ℝ)⁻¹ ^ n * (R ^ n) ^ n * ‖(Matrix.vandermonde u).det‖ ^ 2 := by rw [hR_pow]
      _ ≤ (d : ℝ)⁻¹ ^ n * (R ^ n) ^ n * (n : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left (vandermonde_det_sq_le n hn u hu) (by positivity)
      _ = (n : ℝ) ^ n / (d : ℝ) ^ n * (R ^ n) ^ n := by
          rw [inv_pow, div_eq_mul_inv]; ring
  -- Conclude that some critical point `c j` satisfies the bound
  by_contra hcontra
  push Not at hcontra
  have hbound_nonneg : 0 ≤ ((d : ℝ) - 1) / (d : ℝ) * ‖q.derivative.eval 0‖ := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
    exact mul_nonneg (div_nonneg (by linarith) hd_pos.le) (norm_nonneg _)
  have hstrict : (((d : ℝ) - 1) / (d : ℝ) * ‖q.derivative.eval 0‖) ^ n <
      ∏ j : Fin n, (‖q.eval (c j)‖ / ‖c j‖) :=
    pow_lt_prod_of_lt hn _ hbound_nonneg (fun j => ‖q.eval (c j)‖ / ‖c j‖) fun j => by
      have := hcontra (c j) (hc_root j)
      rwa [hdeg] at this
  linarith

end MeanValueTischler

namespace MeanValueTischler

public theorem mean_value_problem_of_real_roots_proof (p : Polynomial ℂ) (hp : 2 ≤ p.natDegree) (z : ℂ)
    (h : ∀ x : ℂ, p.eval x = p.eval z → x.im = z.im) (K : ℝ) :
    ∃ c : ℂ, p.derivative.eval c = 0 ∧
      ‖p.eval z - p.eval c‖ / ‖z - c‖ ≤ (p.natDegree - 1)/ p.natDegree * ‖p.derivative.eval z‖ := by
  revert p hp z h K
  intro p hp z h _K
  by_cases hp' : p.derivative.eval z = 0
  · refine ⟨z, hp', ?_⟩
    simp [hp']
  · obtain ⟨hq_monic, hq_deg, hq0, hq'0, hq_roots_iff, hlift⟩ :=
      reduce_to_monic_zero p hp z hp'
    set q : Polynomial ℂ := C p.leadingCoeff⁻¹ * (p.comp (X + C z) - C (p.eval z))
    apply hlift
    -- Every root of `q` is real
    have hq_im : ∀ w : ℂ, q.eval w = 0 → w.im = 0 := by
      intro w hw
      have h1 : p.eval (w + z) = p.eval z := (hq_roots_iff w).mp hw
      have h2 : (w + z).im = z.im := h (w + z) h1
      simp only [Complex.add_im] at h2
      linarith
    have hq_splits : q.Splits := IsAlgClosed.splits q
    let rs : Multiset ℝ := q.roots.map Complex.re
    let f : Polynomial ℝ := (rs.map fun r => X - C r).prod
    have hf_map : f.map (algebraMap ℝ ℂ) = q := by
      have hq_prod : q = (q.roots.map fun a => X - C a).prod :=
        hq_splits.eq_prod_roots_of_monic hq_monic
      rw [hq_prod]
      simp only [f, rs, Polynomial.map_multiset_prod, Multiset.map_map, Function.comp_def,
        Polynomial.map_sub, map_X, map_C]
      congr 1
      refine Multiset.map_congr rfl fun a ha => ?_
      have ha_im : a.im = 0 := hq_im a ((mem_roots hq_monic.ne_zero).mp ha)
      have ha_eq : (a.re : ℂ) = a := Complex.ext rfl (by simp [ha_im])
      simpa using ha_eq
    have hmap_eval : ∀ (g : Polynomial ℝ) (x : ℝ),
        (g.map (algebraMap ℝ ℂ)).eval (x : ℂ) = Complex.ofReal (g.eval x) := by
      intro g x
      rw [eval_map, ← aeval_def]
      exact aeval_algebraMap_apply_eq_algebraMap_eval x g
    have hf_monic : f.Monic :=
      monic_multiset_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
    have hf_deg : f.natDegree = q.natDegree := by
      rw [← hf_map, natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
    have hf_roots_card : f.roots.card = f.natDegree := by
      rw [hf_deg, ← splits_iff_card_roots.mp hq_splits]
      change ((rs.map fun r => X - C r).prod).roots.card = q.roots.card
      rw [roots_multiset_prod_X_sub_C]
      simp [rs]
    have hf0 : f.eval 0 = 0 := by
      have h0 : Complex.ofReal (f.eval 0) = 0 := by
        rw [← hmap_eval f 0, hf_map]
        exact hq0
      exact Complex.ofReal_eq_zero.mp h0
    have hf'0 : f.derivative.eval 0 ≠ 0 := by
      intro h0
      apply hq'0
      rw [← hf_map, derivative_map]
      simpa [h0] using hmap_eval f.derivative 0
    obtain ⟨c, hc_deriv, hc_bound⟩ :=
      real_roots_monic f hf_monic (by omega) hf0 hf'0 hf_roots_card
    refine ⟨(c : ℂ), ?_, ?_⟩
    · rw [← hf_map, derivative_map]
      simpa [hc_deriv] using hmap_eval f.derivative c
    · have hfe : q.eval (c : ℂ) = Complex.ofReal (f.eval c) := by
        rw [← hf_map]; exact hmap_eval f c
      have hfd : q.derivative.eval 0 = Complex.ofReal (f.derivative.eval 0) := by
        rw [← hf_map, derivative_map]; simpa using hmap_eval f.derivative 0
      rw [hfe, hfd, ← hf_deg]
      simpa [Complex.norm_real, Real.norm_eq_abs] using hc_bound

public theorem mean_value_problem_of_roots_same_norm_proof (p : Polynomial ℂ) (hp : 2 ≤ p.natDegree) (z : ℂ)
    (h : ∀ x y : ℂ, p.eval x = p.eval z → p.eval y = p.eval z → x ≠ z → y ≠ z →
      ‖x - z‖ = ‖y - z‖) (K : ℝ) :
    ∃ c : ℂ, p.derivative.eval c = 0 ∧
      ‖p.eval z - p.eval c‖ / ‖z - c‖ ≤ (p.natDegree - 1)/ p.natDegree * ‖p.derivative.eval z‖ := by
  revert p hp z h K
  intro p hp z h _K
  by_cases hp' : p.derivative.eval z = 0
  · refine ⟨z, hp', ?_⟩
    simp [hp']
  · obtain ⟨hq_monic, hq_deg, hq0, hq'0, hq_roots_iff, hlift⟩ :=
      reduce_to_monic_zero p hp z hp'
    set q : Polynomial ℂ := C p.leadingCoeff⁻¹ * (p.comp (X + C z) - C (p.eval z))
    apply hlift
    refine same_norm_monic q hq_monic (by omega) hq0 hq'0 ?_
    intro x y hx hy hx0 hy0
    have h1 := h (x + z) (y + z) ((hq_roots_iff x).mp hx) ((hq_roots_iff y).mp hy)
      (by intro heq; apply hx0; linear_combination heq)
      (by intro heq; apply hy0; linear_combination heq)
    simpa using h1

end MeanValueTischler
