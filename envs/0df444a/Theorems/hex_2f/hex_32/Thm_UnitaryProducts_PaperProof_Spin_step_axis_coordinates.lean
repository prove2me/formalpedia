-- Prove2me | Theorems.hex_2f.hex_32.Thm_UnitaryProducts_PaperProof_Spin_step_axis_coordinates
-- name    : UnitaryProducts.PaperProof.Spin.step_axis_coordinates
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:49:01.256089+00:00
-- url     : https://prove2.me/theorems/2f320a34-77f5-52e8-a0d5-4d6274add2fe
-- title:
--   Spin: step axis coordinates
-- statement:
--   The direction chosen by the arctangent is exactly the normalized bracket
--   in the closed step formula, whenever the step angle has positive cosine.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/SpinUniform.lean#L105-L118
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/SpinUniform.lean#L105-L118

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

theorem UnitaryProducts.PaperProof.Spin.step_axis_coordinates {ω ε : ℝ} (hs : 0 < Real.sin (ω / 2))
    (hc : 0 < Real.cos ε) :
    Real.cos (stepAngle ω ε) = Real.sin (ω / 2) * Real.cos ε /
      Real.sqrt ((Real.sin (ω / 2) * Real.cos ε) ^ 2 + Real.sin ε ^ 2) ∧
    Real.sin (stepAngle ω ε) = Real.sin ε /
      Real.sqrt ((Real.sin (ω / 2) * Real.cos ε) ^ 2 + Real.sin ε ^ 2) := by sorry
