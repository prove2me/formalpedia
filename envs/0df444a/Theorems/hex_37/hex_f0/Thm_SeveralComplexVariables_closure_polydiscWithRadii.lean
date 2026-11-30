-- Prove2me | Theorems.hex_37.hex_f0.Thm_SeveralComplexVariables_closure_polydiscWithRadii
-- name    : SeveralComplexVariables.closure_polydiscWithRadii
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:12:00.632861+00:00
-- url     : https://prove2.me/theorems/37f01dd3-e95e-4b36-941a-cfa131600134
-- title:
--   Several Complex Variables: closure polydisc With Radii
-- statement:
--   The closure of a positive-radius polydisc is the corresponding closed polydisc.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Polydisc.lean#L64-L68
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Polydisc.lean#L64-L68

module
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.TorusIntegral
public import Definitions.hex_a0.hex_e4.Def_SeveralComplexVariables_Polydisc
set_option autoImplicit true
@[expose] public section
public section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical ENNReal NNReal Real Topology
open SeveralComplexVariables
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem SeveralComplexVariables.closure_polydiscWithRadii {ι : Type*} (c : ι → ℂ) {r : ι → ℝ}
    (hr : ∀ i, 0 < r i) :
    closure (polydiscWithRadii c r) = closedPolydiscWithRadii c r := by sorry
