-- Prove2me | Theorems.hex_3d.hex_34.Thm_UnitaryProducts_PaperProof_Spin_resonant_axis_distance
-- name    : UnitaryProducts.PaperProof.Spin.resonant_axis_distance
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:49:24.086418+00:00
-- url     : https://prove2.me/theorems/3d342230-d8fc-5785-b9ff-f3f9cd63dea6
-- title:
--   Spin: resonant axis distance
-- statement:
--   At an odd resonance the common phase is a unit scalar, leaving exactly
--   the distance of the two real axes.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/SpinUniform.lean#L342-L354
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/SpinUniform.lean#L342-L354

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

theorem UnitaryProducts.PaperProof.Spin.resonant_axis_distance (α β ω : ℝ) {T : ℕ} (m : ℕ)
    (hodd : (T : ℝ) * ω = (2 * m + 1) * π) :
    ‖evol (angleAxis α) ((T : ℝ) * (ω / 2)) -
      evol (angleAxis β) ((T : ℝ) * (ω / 2))‖ = ‖angleAxis α - angleAxis β‖ := by sorry
