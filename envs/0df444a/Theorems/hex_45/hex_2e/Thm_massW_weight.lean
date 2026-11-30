-- Prove2me | Theorems.hex_45.hex_2e.Thm_massW_weight
-- name    : massW_weight
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:37:59.700244+00:00
-- url     : https://prove2.me/theorems/452e0c40-4fdb-533d-8294-a581240ebb3b
-- title:
--   mass W weight: mass W weight
-- statement:
--   The mass W weight construction uses the mass W weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8935-L8945
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8935-L8945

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

theorem massW_weight (hw : WeightOK a A) {ψ : ℂ → ℝ} (hψ : ψ ∈ testFunctions (ball (0 : ℂ) 1)) :
    massW (fun η => a η ^ 2) ψ = ENNReal.ofReal (‖weightLp hw hψ‖ ^ 2) := by sorry
