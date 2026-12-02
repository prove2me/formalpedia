-- Prove2me | Theorems.hex_07.hex_15.Thm_UnitaryProducts_PaperProof_Spin_hermitian_imaginary_square
-- name    : UnitaryProducts.PaperProof.Spin.hermitian_imaginary_square
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:47:48.7158+00:00
-- url     : https://prove2.me/theorems/0715b3a4-76ce-5da1-80fe-d2c0ca78a94b
-- title:
--   Spin: hermitian imaginary square
-- statement:
--   Adding an imaginary scalar to a Hermitian matrix cancels the mixed terms
--   in its adjoint square.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L952-L963
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L952-L963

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

theorem UnitaryProducts.PaperProof.Spin.hermitian_imaginary_square {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.IsHermitian) (s : ℝ) :
    star (A + (I * s) • 1) * (A + (I * s) • 1) = A * A + (s ^ 2 : ℝ) • 1 := by sorry
