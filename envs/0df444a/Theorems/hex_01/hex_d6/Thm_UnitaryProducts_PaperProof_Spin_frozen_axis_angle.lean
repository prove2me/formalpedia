-- Prove2me | Theorems.hex_01.hex_d6.Thm_UnitaryProducts_PaperProof_Spin_frozen_axis_angle
-- name    : UnitaryProducts.PaperProof.Spin.frozen_axis_angle
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:39:20.729804+00:00
-- url     : https://prove2.me/theorems/01d600d8-df63-522c-b096-fe7f9f1cc5bf
-- title:
--   Spin: frozen axis angle
-- statement:
--   The continuous frame factor rotates about the normalized arctangent axis.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L920-L934
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L920-L934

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

theorem UnitaryProducts.PaperProof.Spin.frozen_axis_angle {a : ℝ} (ha : 0 < a) (θ : ℝ) :
    evol (a • X - θ • Z) (1 / 2) =
      evol (xz (Real.cos (Real.arctan (θ / a))) (-Real.sin (Real.arctan (θ / a))))
        (Real.sqrt (a ^ 2 + θ ^ 2) / 2) := by sorry
