-- Prove2me | Theorems.hex_22.hex_bd.Thm_UnitaryProducts_PaperProof_Spin_precessing_spin_pi_optimal
-- name    : UnitaryProducts.PaperProof.Spin.precessing_spin_pi_optimal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:27:03.395356+00:00
-- url     : https://prove2.me/theorems/22bd055b-bc93-53ba-8c86-49557d77bb52
-- title:
--   Spin: precessing spin pi optimal
-- statement:
--   The odd-runtime limit in Example 5.2(i) forces the endpoint coefficient
--   at width pi. The other terms, after multiplication by the runtime, are
--   quadratic in the angular speed and cannot reduce this linear coefficient.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L1350-L1383
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PrecessingSpin.lean#L1350-L1383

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

theorem UnitaryProducts.PaperProof.Spin.precessing_spin_pi_optimal {c K : ℝ}
    (hcomparison : ∀ (T : ℕ), 0 < T → ∀ θ : ℝ,
      (T : ℝ) * ‖frameError π θ T‖ ≤
        c * (‖familySlope π θ 0‖ + ‖familySlope π θ 1‖) + K * θ ^ 2) :
    1 / (2 * π) - 1 / π ^ 2 ≤ c := by sorry
