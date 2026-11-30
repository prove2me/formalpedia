-- Prove2me | Theorems.hex_0c.hex_b9.Thm_IncoherentPurity_Adaptive_chi_square_lower_tail
-- name    : IncoherentPurity.Adaptive.chi_square_lower_tail
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T15:55:25.54444+00:00
-- url     : https://prove2.me/theorems/0cb985d3-a704-42ce-88c6-3f1a36e19160
-- title:
--   Lower tail of a chi-square variable
-- statement:
--   **Lower tail of a chi-square variable.**
--
--   Let $m\ge0$ be an integer, let $v>0$, and let $\theta\sim N(0,vI_m)$ be a centered Gaussian vector in $\mathbb R^m$ with independent coordinates of variance $v$. Then
--   $$\Pr\Bigl(|\theta|^2\le\frac{mv}2\Bigr)\le e^{-m/16}.$$
--
--   This lower-tail bound for $|\theta|^2/v\sim\chi^2_m$ shows that the hard instance in Chen–Huang–Li–Liu's lower bound for mixedness testing is, with high probability, far from the maximally mixed state in Hilbert–Schmidt distance.
-- source:
--   Chen, Huang, Li, Liu, arXiv:2204.07155v2, Lemma 6.2 (p.14), Appendix C (Hilbert-Schmidt norm of the hard instance); Laurent-Massart 2000, Lemma 1 (chi-square lower tail)

import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexOrder Matrix.Norms.Frobenius
set_option autoImplicit false
noncomputable section

namespace IncoherentPurity.Adaptive

/-- Lower tail of a chi-square variable (Chernoff / Laurent–Massart), used for the
Hilbert–Schmidt separation of the hard instance (CLHL22 Lemma 6.2, `‖M‖²_F ≥ d²/2` w.p.
`1 - exp(-Ω(d²))`, Appendix C): `P(|θ|² ≤ m v / 2) ≤ exp(-m/16)` for `θ ~ N(0, v I_m)`. -/
theorem chi_square_lower_tail (m : ℕ) (v : ℝ) (hv : 0 < v) :
  gaussianPrior m v {θ | normSq θ ≤ (m : ℝ) * v / 2} ≤ ENNReal.ofReal (Real.exp (-(m : ℝ) / 16)) := by
  sorry

end IncoherentPurity.Adaptive
