-- Prove2me | Theorems.hex_03.hex_2a.Thm_FiniteEnergyPlane_eLpNorm_comp_inv_conj_le
-- name    : FiniteEnergyPlane.eLpNorm_comp_inv_conj_le
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-27T17:09:45.186433+00:00
-- url     : https://prove2.me/theorems/032a95f9-65f2-4a10-869c-e065fc0894e5
-- title:
--   L^p bound for composition with the inversion in the unit circle on an annulus
-- statement:
--   Let $\sigma(z)=1/\bar z$ be the inversion in the unit circle, let $A=\{1<|z|<2\}$, and let $1\le p<\infty$. Every function $g:\mathbb{C}\to F$ with values in a normed group satisfies
--   $$\|g\circ\sigma\|_{L^p(A)}\le 16\,\|g\|_{L^p(B_1(0))}.$$
--   No measurability of $g$ is assumed. The $L^p$ (semi)norms are defined through lower Lebesgue integrals and may be infinite.
--
--   This lets norms of maps defined on the exterior of the unit disk through $\sigma$ be estimated by norms on the disk.
--
--   **Formalization Note** `eLpNorm` with exponent `ENNReal.ofReal p`, Lebesgue measure restricted to `{z | 1 < ‖z‖ ∧ ‖z‖ < 2}` and to `ball 0 1`. $\sigma$ is `fun z => (starRingEnd ℂ z)⁻¹`.
-- source:
--   Standard (change of variables)

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Complex.Basic

namespace FiniteEnergyPlane

open MeasureTheory Metric
open scoped ENNReal

/-- Composition with `z ↦ (conj z)⁻¹` maps `L^p(ball 0 1)` boundedly into `L^p` of the annulus
`1 < ‖z‖ < 2`: `‖g ∘ σ‖_{L^p(1<|z|<2)} ≤ 16 ‖g‖_{L^p(|z|<1)}` for every `g` and `1 ≤ p < ∞`. -/
theorem eLpNorm_comp_inv_conj_le {F : Type*} [NormedAddCommGroup F] (g : ℂ → F) (p : ℝ)
    (hp : 1 ≤ p) :
    eLpNorm (fun z => g (starRingEnd ℂ z)⁻¹) (ENNReal.ofReal p)
        (volume.restrict {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < 2}) ≤
      16 * eLpNorm g (ENNReal.ofReal p) (volume.restrict (ball 0 1)) := by
  sorry

end FiniteEnergyPlane
