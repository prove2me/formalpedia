-- Prove2me | Theorems.hex_38.hex_91.Thm_FiniteEnergyPlane_setLIntegral_ball_comp_mul_of_norm_eq_one
-- name    : FiniteEnergyPlane.setLIntegral_ball_comp_mul_of_norm_eq_one
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-29T23:12:14.051268+00:00
-- url     : https://prove2.me/theorems/389156f7-d29b-59c7-8ae2-560e2c64ee89
-- title:
--   Rotation invariance of the Lebesgue integral over a centred disk in C
-- statement:
--   Let $c\in\mathbb{C}$ with $|c|=1$, let $r\in\mathbb{R}$ and let $F:\mathbb{C}\to[0,\infty]$ be any function. Then
--   $$\int_{\{|z|<r\}} F(cz)\,dz=\int_{\{|z|<r\}} F(z)\,dz,$$
--   where $dz$ is Lebesgue measure on $\mathbb{C}$ and the integrals are lower Lebesgue integrals.
--
--   Role: lets $L^p$ norms on the unit disk be compared before and after a rotation $z\mapsto e^{i\alpha}z$.
--
--   **Formalization Note** The integrals are `lintegral` over `volume.restrict (ball 0 r)`; no measurability of `F` is assumed.
-- source:
--   Standard (invariance of Lebesgue measure under rotations); used in H. Hofer, Invent. Math. 114 (1993), regularity up to the boundary of holomorphic disks

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Complex.Isometry

namespace FiniteEnergyPlane

open MeasureTheory Metric
open scoped ENNReal

/-- For `c ∈ ℂ` with `|c| = 1`, every radius `r` and every `F : ℂ → [0, ∞]`,
`∫_{|z|<r} F(c z) dz = ∫_{|z|<r} F(z) dz` (Lebesgue measure on `ℂ`). -/
theorem setLIntegral_ball_comp_mul_of_norm_eq_one (c : ℂ) (hc : ‖c‖ = 1) (r : ℝ)
    (F : ℂ → ℝ≥0∞) :
    ∫⁻ z in ball (0 : ℂ) r, F (c * z) = ∫⁻ z in ball (0 : ℂ) r, F z := by
  sorry

end FiniteEnergyPlane
