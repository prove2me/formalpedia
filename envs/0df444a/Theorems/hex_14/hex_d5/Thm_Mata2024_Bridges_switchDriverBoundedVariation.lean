-- Prove2me | Theorems.hex_14.hex_d5.Thm_Mata2024_Bridges_switchDriverBoundedVariation
-- name    : Mata2024.Bridges.switchDriverBoundedVariation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:49:27.690664+00:00
-- url     : https://prove2.me/theorems/14d51743-716f-57ff-bf5d-708864edf603
-- title:
--   A bounded-variation regime has bounded-variation driver legs
-- statement:
--   Transport the measurable dyadic variation functional through the prescribed matching driver law.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Mata2024.Bridges.switchDriverBoundedVariation {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E]
    [MeasurableSpace E] (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i j : E) (n : ℕ) (hBV : BV (S.single j)) :
    ∀ᵐ ω ∂S.Pmap i, LocallyBoundedVariationOn (S.driver (n,j) ω) univ := by sorry
