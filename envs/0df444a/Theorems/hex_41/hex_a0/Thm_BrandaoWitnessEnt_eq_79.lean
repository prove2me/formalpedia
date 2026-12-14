-- Prove2me | Theorems.hex_41.hex_a0.Thm_BrandaoWitnessEnt_eq_79
-- name    : BrandaoWitnessEnt.eq_79
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T08:48:03.913328+00:00
-- url     : https://prove2.me/theorems/41a0e614-7d0f-5638-96d2-2408fa568e81
-- title:
--   Eq. (79) (corrected: false for $d\ge3$; the item states where it holds and the counterexamples)
-- statement:
--   For Schmidt coefficients $c_1\ge\dots\ge c_d\ge0$ with $\sum_ic_i^2=1$ and the natural logarithm, consider the printed inequality
--   $$\frac{\log d-1}{d}\Big[\Big(\sum_ic_i\Big)-1\Big]\le-\sum_ic_i^2\log c_i^2 .$$
--   * It holds for every $d\le2$.
--   * For every $d\ge3$ there are coefficients for which it fails.
--
--   The same two statements hold for the squared reading $\frac{\log d-1}{d}\big[(\sum_ic_i)^2-1\big]\le-\sum_ic_i^2\log c_i^2$, the form that the bound (80) needs, since $R_G(\psi)=(\sum_ic_i)^2-1$ (Eq. (76)).
--
--   So the printed inequality (79), in either form, is false for $d\ge3$.
--
--   Differences from the source:
--   - correction: inequality (79) for all d and all Schmidt coefficients → holds for d ≤ 2; for every d ≥ 3 a counterexample exists; reason: counterexample d = 3, c = (√(1 − ε²), ε, 0), ε = 10⁻³: the printed left side ≈ 0.0329·ε ≈ 3.3·10⁻⁵ exceeds the right side ≈ ε²(1 + 2 ln(1/ε)) ≈ 1.5·10⁻⁵. Near product states the left side is linear in ε and the right side is O(ε² log(1/ε)); with log₂ it fails too (d = 3, ε = 0.01: 0.0019 > 0.0015). For d ≤ 2 the coefficient (log d − 1)/d is ≤ 0 and Σc_i ≥ 1, so the left side is ≤ 0. No source-backed repair exists
--   - reading: [(Σ_i c_i) − 1] as printed → both the printed form and the squared form [(Σ_i c_i)² − 1], each refuted for d ≥ 3 and proved for d ≤ 2; reason: the derivation of (80) from (79) with R_G(ψ) = (Σc_i)² − 1 (Eq. (76)) needs the square, so the square may be a dropped exponent; both readings fail in the same way (the squared left side ≈ 0.0329·2ε ≈ 6.6·10⁻⁵ at the same instance)
--   - reading: log (base not stated) → natural logarithm; reason: the failure for d ≥ 3 holds in either base
-- source:
--   Brandão, Quantifying Entanglement with Witness Operators, arXiv:quant-ph/0503152v10, Eq. (79), p. 13

import Mathlib

open Matrix
open scoped ComplexOrder Kronecker

namespace BrandaoWitnessEnt

/-- **Eq. (79)** (p. 13), corrected: false as printed for `d ≥ 3`; the item states where it holds
and the counterexamples. For Schmidt coefficients `c₁ ≥ … ≥ c_d ≥ 0` with `Σ_i c_i² = 1` and the
natural logarithm:
(i)-(ii) the printed inequality `((log d − 1)/d)[(Σ_i c_i) − 1] ≤ −Σ_i c_i² log c_i²` holds for
every `d ≤ 2`, and for every `d ≥ 3` there are coefficients violating it;
(iii)-(iv) the same holds for the squared reading `((log d − 1)/d)[(Σ_i c_i)² − 1]`
(with `R_G(ψ) = (Σ_i c_i)² − 1`, Eq. (76), the form the bound (80) needs). -/
theorem eq_79 :
    (∀ d : ℕ, d ≤ 2 → ∀ c : Fin d → ℝ, Antitone c → (∀ i, 0 ≤ c i) → ∑ i, c i ^ 2 = 1 →
      (Real.log d - 1) / d * ((∑ i, c i) - 1) ≤ ∑ i, Real.negMulLog (c i ^ 2)) ∧
    (∀ d : ℕ, 3 ≤ d → ∃ c : Fin d → ℝ, Antitone c ∧ (∀ i, 0 ≤ c i) ∧ ∑ i, c i ^ 2 = 1 ∧
      ∑ i, Real.negMulLog (c i ^ 2) < (Real.log d - 1) / d * ((∑ i, c i) - 1)) ∧
    (∀ d : ℕ, d ≤ 2 → ∀ c : Fin d → ℝ, Antitone c → (∀ i, 0 ≤ c i) → ∑ i, c i ^ 2 = 1 →
      (Real.log d - 1) / d * ((∑ i, c i) ^ 2 - 1) ≤ ∑ i, Real.negMulLog (c i ^ 2)) ∧
    (∀ d : ℕ, 3 ≤ d → ∃ c : Fin d → ℝ, Antitone c ∧ (∀ i, 0 ≤ c i) ∧ ∑ i, c i ^ 2 = 1 ∧
      ∑ i, Real.negMulLog (c i ^ 2) < (Real.log d - 1) / d * ((∑ i, c i) ^ 2 - 1)) := by sorry

end BrandaoWitnessEnt
