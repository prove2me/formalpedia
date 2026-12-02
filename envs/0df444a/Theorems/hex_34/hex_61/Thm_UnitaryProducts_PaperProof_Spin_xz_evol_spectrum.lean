-- Prove2me | Theorems.hex_34.hex_61.Thm_UnitaryProducts_PaperProof_Spin_xz_evol_spectrum
-- name    : UnitaryProducts.PaperProof.Spin.xz_evol_spectrum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:47:07.680923+00:00
-- url     : https://prove2.me/theorems/3461d7b0-0910-5e45-8d37-fc12d0ae9222
-- title:
--   Spin: xz evol spectrum
-- statement:
--   The frozen frame exponential has exactly the two scalar phases used in
--   the proof of Example 5.2(ii), with `ρ=√(a²+b²)/2`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L472-L477
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L472-L477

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

theorem UnitaryProducts.PaperProof.Spin.xz_evol_spectrum (a b : ℝ) :
    spectrum ℂ (evol (xz a b) (1 / 2)) =
      {Complex.exp (-I * ((Real.sqrt (a ^ 2 + b ^ 2) / 2 : ℝ) : ℂ)),
        Complex.exp (I * ((Real.sqrt (a ^ 2 + b ^ 2) / 2 : ℝ) : ℂ))} := by sorry
