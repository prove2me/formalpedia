-- Prove2me | Theorems.hex_43.hex_c6.Thm_UnitaryProducts_PaperProof_Spin_rounded_product_closed
-- name    : UnitaryProducts.PaperProof.Spin.rounded_product_closed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:38:21.210085+00:00
-- url     : https://prove2.me/theorems/43c6226c-8683-5de1-b83e-5d4bb49c6e5b
-- title:
--   Spin: rounded product closed
-- statement:
--   The half-step phases symmetrize the factor in the rotating frame,
--   giving the second closed form of the opening computation of Example 5.2.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L324-L357
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L324-L357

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

theorem UnitaryProducts.PaperProof.Spin.rounded_product_closed (ω θ : ℝ) {T : ℕ} (hT : 0 < T) :
    evol (family ω θ 1) (1 / 2) * (unitProduct (family ω θ) T).1 *
      evol (family ω θ 0) (-(1 / 2)) =
        evol Z (θ / 2) * step ω (θ / (2 * T)) ^ T := by sorry
