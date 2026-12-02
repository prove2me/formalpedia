-- Prove2me | Theorems.hex_1e.hex_e8.Thm_UnitaryProducts_PaperProof_Spin_full_turn_frozen_spectrum
-- name    : UnitaryProducts.PaperProof.Spin.full_turn_frozen_spectrum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:47:14.625847+00:00
-- url     : https://prove2.me/theorems/1ee83c9b-c2d8-5edf-a314-3477af22161e
-- title:
--   Spin: full turn frozen spectrum
-- statement:
--   The exact `e^{∓iρ′}` eigenvalue assertion in the full-turn proof,
--   where `ρ′=√(4π²T²+θ²)/2`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L481-L489
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L481-L489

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

theorem UnitaryProducts.PaperProof.Spin.full_turn_frozen_spectrum (θ : ℝ) (T : ℕ) :
    spectrum ℂ (evol (((2 * π * T : ℝ) • X) - θ • Z) (1 / 2)) =
      {Complex.exp (-I * ((Real.sqrt (4 * π ^ 2 * (T : ℝ) ^ 2 + θ ^ 2) / 2 : ℝ) : ℂ)),
        Complex.exp (I * ((Real.sqrt (4 * π ^ 2 * (T : ℝ) ^ 2 + θ ^ 2) / 2 : ℝ) : ℂ))} := by sorry
