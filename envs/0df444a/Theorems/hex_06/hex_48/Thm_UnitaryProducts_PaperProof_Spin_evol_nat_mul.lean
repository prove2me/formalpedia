-- Prove2me | Theorems.hex_06.hex_48.Thm_UnitaryProducts_PaperProof_Spin_evol_nat_mul
-- name    : UnitaryProducts.PaperProof.Spin.evol_nat_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:37:58.449293+00:00
-- url     : https://prove2.me/theorems/0648ce8c-612d-5225-bf35-a186bc74c103
-- title:
--   Spin: evol nat mul
-- statement:
--   Repeated frozen evolution adds its times, the special case of
--   `NormedSpace.exp_nsmul` used for the spin products.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L517-L522
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L517-L522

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

theorem UnitaryProducts.PaperProof.Spin.evol_nat_mul {d : ℕ} (N : Matrix (Fin d) (Fin d) ℂ) (a : ℝ) (T : ℕ) :
    evol N ((T : ℝ) * a) = (evol N a) ^ T := by sorry
