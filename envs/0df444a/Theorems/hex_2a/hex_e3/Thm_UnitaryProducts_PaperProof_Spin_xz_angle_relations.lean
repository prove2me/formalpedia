-- Prove2me | Theorems.hex_2a.hex_e3.Thm_UnitaryProducts_PaperProof_Spin_xz_angle_relations
-- name    : UnitaryProducts.PaperProof.Spin.xz_angle_relations
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:38:00.651427+00:00
-- url     : https://prove2.me/theorems/2ae36793-d3aa-5229-a03c-8cdcabad9a70
-- title:
--   Spin: xz angle relations
-- statement:
--   Real Pauli axes parametrized by their angle are Hermitian involutions.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L913-L917
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L913-L917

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

theorem UnitaryProducts.PaperProof.Spin.xz_angle_relations (α : ℝ) :
    (xz (Real.cos α) (-Real.sin α)).IsHermitian ∧
    xz (Real.cos α) (-Real.sin α) * xz (Real.cos α) (-Real.sin α) = 1 := by sorry
