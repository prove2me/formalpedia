-- Prove2me | Theorems.hex_14.hex_e4.Thm_UnitaryProducts_PaperProof_Spin_phase_distance
-- name    : UnitaryProducts.PaperProof.Spin.phase_distance
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:47:22.773382+00:00
-- url     : https://prove2.me/theorems/14e45d7a-75ec-5158-879d-eb7f327c18f3
-- title:
--   Spin: phase distance
-- statement:
--   The distance between two scalar unitary phases.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L601-L612
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L601-L612

module
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Theorems.hex_f8.hex_c0.Thm_UnitaryProducts_PaperProof_phase_distance

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Real Set Matrix Filter MeasureTheory Asymptotics
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof UnitaryProducts.PaperProof.Spin
attribute [local instance] matrixCStarAlgebra

theorem UnitaryProducts.PaperProof.Spin.phase_distance (r t : ℝ) :
    ‖Complex.exp (I * (r : ℂ)) - Complex.exp (I * (t : ℂ))‖ =
      2 * |Real.sin ((r - t) / 2)| := by sorry
