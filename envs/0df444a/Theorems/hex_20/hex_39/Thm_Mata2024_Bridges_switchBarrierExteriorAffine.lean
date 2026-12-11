-- Prove2me | Theorems.hex_20.hex_39.Thm_Mata2024_Bridges_switchBarrierExteriorAffine
-- name    : Mata2024.Bridges.switchBarrierExteriorAffine
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:03:15.462727+00:00
-- url     : https://prove2.me/theorems/20393acc-b024-5830-aa30-daa3bd23fa93
-- title:
--   The modulated barrier value is affine above the current barrier
-- statement:
--   The time-zero extra dividend reconciles the two initial reserves. Pathwise uniqueness identifies the shifted policy and its value.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.switchBarrierExteriorAffine {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β)
    (b : E → ℝ) (hb : Barriers S b) (i : E) (y : ℝ) (hy : b i ≤ y)
    (x : ℝ) (hyx : y ≤ x) :
    Vb S β b x i = Vb S β b y i+(x-y) := by sorry
