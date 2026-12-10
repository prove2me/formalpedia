-- Prove2me | Theorems.hex_3b.hex_19.Thm_Mata2024_Bridges_equalMeshDrawdownStrictReversal
-- name    : Mata2024.Bridges.equalMeshDrawdownStrictReversal
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:22:18.94803+00:00
-- url     : https://prove2.me/theorems/3b197fdc-3114-5cb7-8cf0-fddeccf851ba
-- title:
--   Equal Mesh Drawdown Strict Reversal
-- statement:
--   Equal Mesh Drawdown Strict Reversal. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Noba2021
open scoped ENNReal NNReal Topology ProbabilityTheory
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem Mata2024.Bridges.equalMeshDrawdownStrictReversal {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (n : ℕ) (δ : ℝ≥0) (a : ℝ) :
    P {ω | ∃ k : Fin (n+1), M.X ((n:ℝ≥0)*δ) ω-M.X ((k.val:ℝ≥0)*δ) ω < a} =
      P {ω | ∃ k : Fin (n+1), M.X ((k.val:ℝ≥0)*δ) ω < a} := by sorry
