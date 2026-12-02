-- Prove2me | Theorems.hex_45.hex_4a.Thm_UnitaryProducts_PaperProof_Spin_xz_square_norm
-- name    : UnitaryProducts.PaperProof.Spin.xz_square_norm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:47:47.834192+00:00
-- url     : https://prove2.me/theorems/454a29e8-2a03-5f6a-b792-7316a6e2810e
-- title:
--   Spin: xz square norm
-- statement:
--   The square of the Hermitian Pauli combination is its squared norm times
--   the identity, as used below the norm display in Example 5.2.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L946-L948
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L946-L948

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

theorem UnitaryProducts.PaperProof.Spin.xz_square_norm (a b : ℝ) :
    xz a b * xz a b = ‖xz a b‖ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by sorry
