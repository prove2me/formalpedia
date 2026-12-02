-- Prove2me | Theorems.hex_1d.hex_9f.Thm_UnitaryProducts_PaperProof_Spin_involution_distance
-- name    : UnitaryProducts.PaperProof.Spin.involution_distance
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:47:15.319166+00:00
-- url     : https://prove2.me/theorems/1d9f0842-a1de-50d8-85fa-c2e9bfae8b76
-- title:
--   Spin: involution distance
-- statement:
--   The distance between two rotations about one involutive axis.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L493-L507
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L493-L507

module
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Real Set Matrix Filter MeasureTheory Asymptotics
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof UnitaryProducts.PaperProof.Spin
attribute [local instance] matrixCStarAlgebra

theorem UnitaryProducts.PaperProof.Spin.involution_distance {d : ℕ} [NeZero d]
    {N : Matrix (Fin d) (Fin d) ℂ} (hN : N.IsHermitian) (hNN : N * N = 1)
    (a b : ℝ) : ‖evol N a - evol N b‖ = 2 * |Real.sin ((a - b) / 2)| := by sorry
