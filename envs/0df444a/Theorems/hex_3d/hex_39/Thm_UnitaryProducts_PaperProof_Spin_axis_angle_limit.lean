-- Prove2me | Theorems.hex_3d.hex_39.Thm_UnitaryProducts_PaperProof_Spin_axis_angle_limit
-- name    : UnitaryProducts.PaperProof.Spin.axis_angle_limit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:50:05.501982+00:00
-- url     : https://prove2.me/theorems/3d391043-1da9-4ee8-b2c9-2e2de3408666
-- title:
--   Spin: axis angle limit
-- statement:
--   The axis-angle displacement appearing in the proof of Example 5.2(i).
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L867-L898
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L867-L898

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

theorem UnitaryProducts.PaperProof.Spin.axis_angle_limit (θ : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) *
      (θ / (2 * n) - Real.arctan (θ / (π * n)))) atTop
      (𝓝 ((π - 2) * θ / (2 * π))) := by sorry
