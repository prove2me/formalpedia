-- Prove2me | Theorems.hex_3f.hex_d7.Thm_Mata2024_Bridges_switchOptimalAffineLipschitz
-- name    : Mata2024.Bridges.switchOptimalAffineLipschitz
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:48:25.62321+00:00
-- url     : https://prove2.me/theorems/3fd7ae95-a6e3-5355-8f2d-9a8723d9bfd6
-- title:
--   Switch Optimal Affine Lipschitz
-- statement:
--   Switch Optimal Affine Lipschitz. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.switchOptimalAffineLipschitz {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β) (i : E) :
    let f (z : ℝ) := affineExtend β (V S β) z i
    LipschitzWith β.toNNReal f ∧ ∀ z, |f z| ≤ |V S β 0 i|+β*|z| := by sorry
