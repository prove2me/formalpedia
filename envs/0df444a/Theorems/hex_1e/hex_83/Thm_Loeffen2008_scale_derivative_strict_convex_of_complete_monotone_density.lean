-- Prove2me | Theorems.hex_1e.hex_83.Thm_Loeffen2008_scale_derivative_strict_convex_of_complete_monotone_density
-- name    : Loeffen2008.scale_derivative_strict_convex_of_complete_monotone_density
-- status  : Open
-- author  : @WillR
-- created : 2026-11-29T20:37:10.69171+00:00
-- url     : https://prove2.me/theorems/1e836a41-eb33-525e-930a-13e61a004483
-- title:
--   Loeffen (2008) Theorem 3, analytic core: strict convexity of the scale derivative
-- statement:
--   Under Avram standing assumptions, a completely monotone density of negative jump magnitudes implies smoothness and strict convexity of the q-scale derivative. The density is written in signed jump coordinates.
-- source:
--   Loeffen, Annals of Applied Probability 18(5), 1669-1680 (2008), Theorem 3, reprint pp. 7-8, arXiv:0811.1862.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem Loeffen2008.scale_derivative_strict_convex_of_complete_monotone_density
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (μ : ℝ → ℝ) (hμ : ContDiffOn ℝ ⊤ μ (Ioi 0))
    (hcm : ∀ (n : ℕ) (x : ℝ), 0 < x →
      0 ≤ (-1 : ℝ)^n * iteratedDerivWithin n μ (Ioi 0) x)
    (hdensity : X.ν = volume.withDensity
      (fun z : ℝ => if z < 0 then ENNReal.ofReal (μ (-z)) else 0)) :
    ContDiffOn ℝ ⊤ W (Ioi 0) ∧
      StrictConvexOn ℝ (Ioi 0) (deriv W) := by sorry
