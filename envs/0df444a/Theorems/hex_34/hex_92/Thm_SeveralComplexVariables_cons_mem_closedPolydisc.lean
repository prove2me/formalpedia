-- Prove2me | Theorems.hex_34.hex_92.Thm_SeveralComplexVariables_cons_mem_closedPolydisc
-- name    : SeveralComplexVariables.cons_mem_closedPolydisc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:12:14.785978+00:00
-- url     : https://prove2.me/theorems/34925453-8562-4654-88c1-7dad0e4995d0
-- title:
--   Several Complex Variables: cons mem closed Polydisc
-- statement:
--   Adjoining a point in the first coordinate ball to a point in the tail polydisc produces a
--   point in the full polydisc.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Polydisc.lean#L153-L161
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/Polydisc.lean#L153-L161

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

theorem SeveralComplexVariables.cons_mem_closedPolydisc {n : ℕ} {c : Fin (n + 1) → ℂ} {R : ℝ} {x : ℂ}
    {y : Fin n → ℂ} (hx : x ∈ closedBall (c 0) R)
    (hy : y ∈ closedPolydisc (c ∘ Fin.succ) R) :
    Fin.cons x y ∈ closedPolydisc c R := by sorry
