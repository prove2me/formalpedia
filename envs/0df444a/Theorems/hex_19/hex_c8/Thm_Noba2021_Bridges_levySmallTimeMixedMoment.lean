-- Prove2me | Theorems.hex_19.hex_c8.Thm_Noba2021_Bridges_levySmallTimeMixedMoment
-- name    : Noba2021.Bridges.levySmallTimeMixedMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:38:03.057568+00:00
-- url     : https://prove2.me/theorems/19c89523-181b-5327-a637-5d387148ebdd
-- title:
--   Linear bound for small-time mixed moments
-- statement:
--   Compare the real characteristic deficit with the Gaussian, jump and imaginary terms for time at most one.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_51.hex_e1.Thm_Noba2021_Bridges_levyMeasureSigmaFinite
import Theorems.hex_0d.hex_eb.Thm_Noba2021_Bridges_unitMomentImpliesLargeJumpMoment
import Theorems.hex_fd.hex_88.Thm_Noba2021_Bridges_temporalCharacteristicComponents
import Theorems.hex_6b.hex_bb.Thm_Noba2021_Bridges_cosineMixedKernelLower
import Theorems.hex_3c.hex_ef.Thm_Noba2021_Bridges_cosineLevyQuantitativeUpper
import Theorems.hex_62.hex_2a.Thm_Noba2021_Bridges_cosineCharacteristicKernel
import Theorems.hex_ba.hex_e8.Thm_Noba2021_Bridges_characteristicRealExponentBounds
import Theorems.hex_61.hex_1d.Thm_Noba2021_Bridges_compensatedSineIntegralBound
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.levySmallTimeMixedMoment {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hM : Base M) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ t : ℝ≥0, t ≤ 1 →
      (∫⁻ ω, ENNReal.ofReal (min ((M.X t ω)^2) |M.X t ω|) ∂P) ≤ (t:ℝ≥0∞)*C := by sorry
