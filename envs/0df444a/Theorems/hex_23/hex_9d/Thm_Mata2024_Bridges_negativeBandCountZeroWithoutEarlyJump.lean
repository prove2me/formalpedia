-- Prove2me | Theorems.hex_23.hex_9d.Thm_Mata2024_Bridges_negativeBandCountZeroWithoutEarlyJump
-- name    : Mata2024.Bridges.negativeBandCountZeroWithoutEarlyJump
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:15:37.633825+00:00
-- url     : https://prove2.me/theorems/239dd77b-cff7-5bc7-9bd9-5a6325ecf36c
-- title:
--   Negative Band Count Zero Without Early Jump
-- statement:
--   Negative Band Count Zero Without Early Jump. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_d3.hex_0d.Def_Kyprianou_Ch04_PathJumpAndItoIntegral
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Kyprianou.Ch04
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.negativeBandCountZeroWithoutEarlyJump (X : ℝ≥0→ℝ) (hX : IsCadlag X) (T U : ℝ≥0) (hUT : U<T) (a : ℝ) (ha : a<0)
    (h : ¬∃ t : ℝ≥0, 0<t ∧ t<T ∧ ∃ l : ℝ,
      Tendsto X (𝓝[<] t) (𝓝 l) ∧ X t<l) :
    pathJumpMeasure (fun t (_ : Unit) => X t) (fun t (_ : Unit) => leftLim X t) ()
      (Ioc (0:ℝ) (U:ℝ) ×ˢ Iic a) = 0 := by sorry
