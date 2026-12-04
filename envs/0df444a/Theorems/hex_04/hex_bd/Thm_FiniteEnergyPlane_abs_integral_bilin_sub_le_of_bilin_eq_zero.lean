-- Prove2me | Theorems.hex_04.hex_bd.Thm_FiniteEnergyPlane_abs_integral_bilin_sub_le_of_bilin_eq_zero
-- name    : FiniteEnergyPlane.abs_integral_bilin_sub_le_of_bilin_eq_zero
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T11:58:36.360922+00:00
-- url     : https://prove2.me/theorems/04bd63f7-b2c2-5a2f-a704-2cadf5da3be2
-- title:
--   Bound for the boundary term of an open curve whose endpoint difference pairs to zero
-- statement:
--   Let $F$ be a real Banach space, $\sigma$ a continuous bilinear form on $F$, $q\in F$, $a\le b$, and let $\gamma:[a,b]\to F$ be continuous, differentiable on $(a,b)$ with derivative $\gamma'$, where $\gamma'$ extends continuously to $[a,b]$. If
--   $$\sigma\big(\gamma(a)-q,\ \gamma(b)-\gamma(a)\big)=0$$
--   (for instance if $\gamma(a)=\gamma(b)$), then
--   $$\Big|\int_a^b\sigma\big(\gamma(t)-q,\gamma'(t)\big)\,dt\Big|\;\le\;\|\sigma\|\,(b-a)\int_a^b\|\gamma'(t)\|^2\,dt .$$
--
--   Role: controls the boundary term $\int\sigma(u-q,\partial_\theta u)$ of a constant 2-form along an arc whose endpoints lie on an isotropic boundary condition, by the energy on that arc.
--
--   **Formalization Note** $\|\sigma\|$ is the operator norm of `σ : F →L[ℝ] F →L[ℝ] ℝ`; the integrals are interval integrals `∫ t in a..b`. Differentiability is `HasDerivAt γ (γ' t) t` for `t ∈ Ioo a b`, and continuity of `γ`, `γ'` is on `Icc a b`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, proof of Theorem 32 (auxiliary statement)

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace FiniteEnergyPlane

open MeasureTheory Set
open scoped Interval

/-- Bound for the boundary term of an open curve. Let `σ` be a continuous bilinear form on a Banach
space `F`, `q ∈ F`, and let `γ` be continuous on `[a, b]` with derivative `γ'` on `(a, b)`, where
`γ'` is continuous on `[a, b]`. If `σ(γ a - q, γ b - γ a) = 0` (for instance `γ a = γ b`), then
`|∫_a^b σ(γ - q, γ')| ≤ ‖σ‖ (b - a) ∫_a^b ‖γ'‖²`. -/
theorem abs_integral_bilin_sub_le_of_bilin_eq_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (σ : F →L[ℝ] F →L[ℝ] ℝ) {γ γ' : ℝ → F} {a b : ℝ}
    (hab : a ≤ b) (hγc : ContinuousOn γ (Icc a b)) (hγ : ∀ t ∈ Ioo a b, HasDerivAt γ (γ' t) t)
    (hγ' : ContinuousOn γ' (Icc a b)) (q : F) (h0 : σ (γ a - q) (γ b - γ a) = 0) :
    |∫ t in a..b, σ (γ t - q) (γ' t)| ≤ ‖σ‖ * (b - a) * ∫ t in a..b, ‖γ' t‖ ^ 2 := by
  sorry

end FiniteEnergyPlane
