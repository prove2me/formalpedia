-- Prove2me | Theorems.hex_3e.hex_84.Thm_UnitaryProducts_PaperProof_Spin_family_derivative
-- name    : UnitaryProducts.PaperProof.Spin.family_derivative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:38:29.938188+00:00
-- url     : https://prove2.me/theorems/3e84f524-bf29-5142-833b-d9e5628264a1
-- title:
--   Spin: family derivative
-- statement:
--   Differentiating a precessing field rotates its axis by π/2.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L799-L808
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L799-L808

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

theorem UnitaryProducts.PaperProof.Spin.family_derivative (ω θ s : ℝ) :
    HasDerivAt (family ω θ) ((ω * θ / 2 : ℝ) • axis (θ * s + π / 2)) s := by sorry
