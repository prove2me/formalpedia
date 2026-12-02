-- Prove2me | Theorems.hex_2e.hex_d3.Thm_UnitaryProducts_PaperProof_Spin_full_turn_error_limit
-- name    : UnitaryProducts.PaperProof.Spin.full_turn_error_limit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:39:07.355773+00:00
-- url     : https://prove2.me/theorems/2ed3685a-4a46-5197-a271-dfd762847483
-- title:
--   Spin: full turn error limit
-- statement:
--   The full-turn endpoint distance of Example 5.2(ii), for the actual
--   rounded product and the continuous closed form.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L688-L717
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L688-L717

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

theorem UnitaryProducts.PaperProof.Spin.full_turn_error_limit (θ : ℝ) :
    Tendsto (fun T : ℕ ↦
      ‖evol (family (2 * π) θ 1) (1 / 2) * (unitProduct (family (2 * π) θ) T).1 *
        evol (family (2 * π) θ 0) (-(1 / 2)) -
        evol Z (θ / 2) * evol (((2 * π * T : ℝ) • X) - θ • Z) (1 / 2)‖)
      atTop (𝓝 (2 * |Real.sin (θ / 4)|)) := by sorry
