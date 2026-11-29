# Tischler's Theorems for Smale's Mean Value Problem in Lean 4

A standalone, sorry-free Lean 4 / Mathlib (`v4.35.0-rc2`) formalization of Tischler's (1989) two sharp $(d-1)/d$ cases of Smale's mean value problem, matching [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/MeanValueProblem.lean) verbatim:

1. **Real roots** (`MeanValueProblem.mean_value_problem_of_real_roots`): If all roots of $p(X + z) - p(z)$ are real, then some critical point $c$ of $p$ satisfies $|p(z) - p(c)| / |z - c| \le \frac{d-1}{d} |p'(z)|$.
2. **Equal-norm roots** (`MeanValueProblem.mean_value_problem_of_roots_same_norm`): If all nonzero roots of $p(X + z) - p(z)$ have equal modulus, the same $(d-1)/d$ bound holds.

## Verification

```bash
lake build
lake env leanchecker Solution
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

## License

Apache-2.0. See [LICENSE](LICENSE).
