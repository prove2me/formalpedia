-- Prove2me | Theorems.hex_0d.hex_eb.Thm_Noba2021_Bridges_unitMomentImpliesLargeJumpMoment
-- name    : Noba2021.Bridges.unitMomentImpliesLargeJumpMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T14:00:50.890256+00:00
-- url     : https://prove2.me/theorems/0debf6b0-4d23-5596-bda5-78e60dcfc6f4
-- title:
--   Unit increment first moment implies finite large-jump moment
-- statement:
--   For the actual benchmark Lévy model, compare the nonnegative cosine kernel for the terminal law and Lévy measure using the real characteristic exponent.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Theorems.hex_51.hex_e1.Thm_Noba2021_Bridges_levyMeasureSigmaFinite
import Theorems.hex_b0.hex_6b.Thm_Noba2021_Bridges_cosineTonelliImpliesLargeMoment
import Theorems.hex_7a.hex_0c.Thm_Noba2021_Bridges_cosineTonelliFiniteMeasureMoment
import Theorems.hex_62.hex_2a.Thm_Noba2021_Bridges_cosineCharacteristicKernel
import Theorems.hex_3c.hex_59.Thm_Noba2021_Bridges_realPartLevyExponent
import Theorems.hex_ba.hex_e8.Thm_Noba2021_Bridges_characteristicRealExponentBounds
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.unitMomentImpliesLargeJumpMoment {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (hX : Integrable (M.X 1) P) :
    (∫⁻ z in {z : ℝ | 1 ≤ |z|}, ENNReal.ofReal |z| ∂M.ν) < ⊤ := by sorry
