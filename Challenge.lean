/-
Copyright 2025 The Formal Conjectures Authors.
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

@[expose] public section

namespace MeanValueProblem

/--
Tischler's theorem (1989) for polynomials with real roots: let $z$ be a complex number such that
the normalised polynomial $p(X + z) - p(z)$ has only real roots, i.e. every $x$ with $p(x) = p(z)$
satisfies $\operatorname{Im} x = \operatorname{Im} z$. Then there is a critical point $c$ of $p$
such that $|p(z)-p(c)|/|z-c| \le (d-1)/d \cdot |p'(z)|$.
-/
lemma mean_value_problem_of_real_roots (p : Polynomial ℂ) (hp : 2 ≤ p.natDegree) (z : ℂ)
    (h : ∀ x : ℂ, p.eval x = p.eval z → x.im = z.im) (K : ℝ) :
    ∃ c : ℂ, p.derivative.eval c = 0 ∧
      ‖p.eval z - p.eval c‖ / ‖z - c‖ ≤ (p.natDegree - 1)/ p.natDegree * ‖p.derivative.eval z‖ := by
  sorry

/--
Tischler's theorem (1989) for polynomials with equal-norm roots: let $z$ be a complex number such
that all nonzero roots of the normalised polynomial $p(X + z) - p(z)$ have the same norm, i.e. all
$x \ne z$ with $p(x) = p(z)$ have the same distance to $z$. Then there is a critical point $c$ of
$p$ such that $|p(z) - p(c)|/|z-c| \le (d-1)/d \cdot |p'(z)|$.
-/
lemma mean_value_problem_of_roots_same_norm (p : Polynomial ℂ) (hp : 2 ≤ p.natDegree) (z : ℂ)
    (h : ∀ x y : ℂ, p.eval x = p.eval z → p.eval y = p.eval z → x ≠ z → y ≠ z →
      ‖x - z‖ = ‖y - z‖) (K : ℝ) :
    ∃ c : ℂ, p.derivative.eval c = 0 ∧
      ‖p.eval z - p.eval c‖ / ‖z - c‖ ≤ (p.natDegree - 1)/ p.natDegree * ‖p.derivative.eval z‖ := by
  sorry

end MeanValueProblem
