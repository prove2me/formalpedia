-- Prove2me | Theorems.hex_2f.hex_13.Thm_UnitaryProducts_PaperProof_Spin_step_phase_quadratic
-- name    : UnitaryProducts.PaperProof.Spin.step_phase_quadratic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:48:48.407165+00:00
-- url     : https://prove2.me/theorems/2f132b5d-c593-5173-a123-7a4d2a4b0542
-- title:
--   Spin: step phase quadratic
-- statement:
--   The step phase has zero first variation and therefore a quadratic
--   remainder. Its constants are fixed before the runtime is introduced.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/SpinUniform.lean#L67-L78
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/SpinUniform.lean#L67-L78

module
public import Definitions.hex_35.hex_68.Def_UnitaryProducts_PaperProof_SpinRemainders
public import Definitions.hex_2f.hex_d3.Def_UnitaryProducts_PaperProof_SpinUniform
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set Filter Asymptotics Complex Matrix
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Paper
open UnitaryProducts UnitaryProducts.PaperProof UnitaryProducts.PaperProof.Spin
attribute [local instance] matrixCStarAlgebra

theorem UnitaryProducts.PaperProof.Spin.step_phase_quadratic {ω : ℝ} (hω : 0 < ω) (hω2 : ω < 2 * π) :
    (fun ε : ℝ ↦ stepPhase ω ε - ω / 2) =O[𝓝 (0 : ℝ)] (fun ε : ℝ ↦ ε ^ 2) := by sorry
