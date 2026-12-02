-- Prove2me | Theorems.hex_42.hex_9f.Thm_UnitaryProducts_PaperProof_Spin_error_norm_frame
-- name    : UnitaryProducts.PaperProof.Spin.error_norm_frame
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:47:30.629166+00:00
-- url     : https://prove2.me/theorems/429f7a89-9e69-5f25-b8b4-e9d5ec439e1d
-- title:
--   Spin: error norm frame
-- statement:
--   Removing the common rotating frame preserves the actual comparison error.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L725-L732
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L725-L732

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

theorem UnitaryProducts.PaperProof.Spin.error_norm_frame (ω θ : ℝ) {T : ℕ} (hT : 0 < T) :
    ‖evol (family ω θ 1) (1 / 2) * (unitProduct (family ω θ) T).1 *
      evol (family ω θ 0) (-(1 / 2)) -
      evol Z (θ / 2) * evol ((ω * T) • X - θ • Z) (1 / 2)‖ =
      ‖frameError ω θ T‖ := by sorry
