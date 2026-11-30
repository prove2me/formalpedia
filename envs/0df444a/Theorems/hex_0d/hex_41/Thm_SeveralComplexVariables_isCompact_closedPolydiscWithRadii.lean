-- Prove2me | Theorems.hex_0d.hex_41.Thm_SeveralComplexVariables_isCompact_closedPolydiscWithRadii
-- name    : SeveralComplexVariables.isCompact_closedPolydiscWithRadii
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:11:57.425393+00:00
-- url     : https://prove2.me/theorems/0d41b5b3-f1c0-5c6b-8b7e-aaf2dd5a371d
-- title:
--   Several Complex Variables: is Compact closed Polydisc With Radii
-- statement:
--   A closed polydisc is compact, by the product compactness theorem.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Polydisc.lean#L59-L61
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Polydisc.lean#L59-L61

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

theorem SeveralComplexVariables.isCompact_closedPolydiscWithRadii {ι : Type*} (c : ι → ℂ) (r : ι → ℝ) :
    IsCompact (closedPolydiscWithRadii c r) := by sorry
