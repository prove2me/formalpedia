-- Prove2me | Theorems.hex_42.hex_6e.Thm_UnitaryProducts_PaperProof_Spin_odd_error_limit
-- name    : UnitaryProducts.PaperProof.Spin.odd_error_limit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:39:31.955379+00:00
-- url     : https://prove2.me/theorems/426e6055-b41e-512f-bccc-d97b4f5a7c7b
-- title:
--   Spin: odd error limit
-- statement:
--   The odd-step limit composes the geometric norm display and the separate
--   limits of its axis and phase terms.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L1214-L1243
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L1214-L1243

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

theorem UnitaryProducts.PaperProof.Spin.odd_error_limit (θ : ℝ) :
    Tendsto (fun k : ℕ ↦ ((2 * k + 1 : ℕ) : ℝ) * ‖frameError π θ (2 * k + 1)‖)
      atTop (𝓝 (Real.sqrt ((θ ^ 2 / (4 * π)) ^ 2 + (θ / 2 - θ / π) ^ 2))) := by sorry
