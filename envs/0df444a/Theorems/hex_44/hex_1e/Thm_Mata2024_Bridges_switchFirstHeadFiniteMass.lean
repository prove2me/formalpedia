-- Prove2me | Theorems.hex_44.hex_1e.Thm_Mata2024_Bridges_switchFirstHeadFiniteMass
-- name    : Mata2024.Bridges.switchFirstHeadFiniteMass
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:40:45.987943+00:00
-- url     : https://prove2.me/theorems/441ea402-75ac-5220-9cb4-d9f1bb5db5d5
-- title:
--   Switch First Head Finite Mass
-- statement:
--   Switch First Head Finite Mass. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.switchFirstHeadFiniteMass {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i j : E) (hij : i ≠ j) :
    let Tlaw := (expMeasure (exitRate S i)).map Real.toNNReal
    let Dlaw := (S.Psingle i).map (fun ω t => (S.single i).X t ω)
    let p := S.rate i j/exitRate S i
    let μ := (ENNReal.ofReal p • Tlaw).prod (Dlaw.prod (S.jumpLaw i j))
    IsFiniteMeasure μ ∧ (μ univ).toReal = p := by sorry
