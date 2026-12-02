-- Prove2me | Theorems.hex_0b.hex_e1.Thm_UnitaryProducts_PaperProof_Spin_full_turn_product
-- name    : UnitaryProducts.PaperProof.Spin.full_turn_product
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:39:01.521258+00:00
-- url     : https://prove2.me/theorems/0be1a88e-bef4-5cdc-8364-27444d0b76b7
-- title:
--   Spin: full turn product
-- statement:
--   The rounded full-turn product is the scalar sign times twice the frame rotation.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L525-L541
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L525-L541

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

theorem UnitaryProducts.PaperProof.Spin.full_turn_product (θ : ℝ) {T : ℕ} (hT : 0 < T) :
    evol (family (2 * π) θ 1) (1 / 2) * (unitProduct (family (2 * π) θ) T).1 *
      evol (family (2 * π) θ 0) (-(1 / 2)) =
      ((-1 : ℂ) ^ T) • evol Z θ := by sorry
