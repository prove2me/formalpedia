-- Prove2me | Theorems.hex_18.hex_43.Thm_UnitaryProducts_PaperProof_Spin_norm_axis
-- name    : UnitaryProducts.PaperProof.Spin.norm_axis
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:37:53.826147+00:00
-- url     : https://prove2.me/theorems/1843bfc4-be9e-576b-9665-799afef3e8e6
-- title:
--   Spin: norm axis
-- statement:
--   Every equatorial Pauli axis has operator norm one.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L793-L796
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L793-L796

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

theorem UnitaryProducts.PaperProof.Spin.norm_axis (φ : ℝ) : ‖axis φ‖ = 1 := by sorry
