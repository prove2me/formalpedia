-- Prove2me | Theorems.hex_48.hex_56.Thm_key_lower
-- name    : key_lower
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:38:08.670342+00:00
-- url     : https://prove2.me/theorems/4856aa85-46b6-57d9-9a1b-58099f03010a
-- title:
--   key lower: key lower
-- statement:
--   **Key inequality** for the lower bound.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8974-L9046
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8974-L9046

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {a : ℂ → ℝ} {A : ℝ}

theorem key_lower (hw : WeightOK a A) {ψ : ℂ → ℝ} (hψ : ψ ∈ testFunctions (ball (0 : ℂ) 1)) :
    massW (fun η => a η ^ 2) ψ = ENNReal.ofReal (‖weightLp hw hψ‖ ^ 2) ∧
    dirichletEnergy ψ = ENNReal.ofReal (∫ x in ball (0 : ℂ) 1, ‖fderiv ℝ ψ x‖ ^ 2) ∧
    ‖weightLp hw hψ‖ ^ 4 ≤ ⟪greenOp hw.meas hw.bound (weightLp hw hψ), weightLp hw hψ⟫_ℝ *
      ∫ x in ball (0 : ℂ) 1, ‖fderiv ℝ ψ x‖ ^ 2 ∧
    (ψ ≠ 0 → 0 < ‖weightLp hw hψ‖) := by sorry
