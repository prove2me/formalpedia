-- Prove2me | Theorems.hex_36.hex_17.Thm_UnitaryProducts_PaperProof_Spin_xz_imaginary_norm
-- name    : UnitaryProducts.PaperProof.Spin.xz_imaginary_norm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:47:49.511242+00:00
-- url     : https://prove2.me/theorems/3617b603-fdc5-5c6e-a3e4-e20d24da0157
-- title:
--   Spin: xz imaginary norm
-- statement:
--   The norm display for a real Pauli combination plus an imaginary scalar.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L966-L972
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L966-L972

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

theorem UnitaryProducts.PaperProof.Spin.xz_imaginary_norm (a b s : ℝ) :
    ‖xz a b + (I * s) • 1‖ = Real.sqrt (‖xz a b‖ ^ 2 + s ^ 2) := by sorry
