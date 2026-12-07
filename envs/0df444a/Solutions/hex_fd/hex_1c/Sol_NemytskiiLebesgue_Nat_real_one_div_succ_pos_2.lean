-- Prove2me | solution 2 for NemytskiiLebesgue.Nat.real_one_div_succ_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:15:15.803591+00:00
-- url     : https://prove2.me/submissions/873f5c56-fc17-49d9-8b5a-204f00adc522

module
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Cases
public import Mathlib.Tactic.Have
public import Definitions.hex_c1.hex_4a.Def_LeanPool_NemytskiiLebesgue_Basic
set_option autoImplicit true
@[expose] public section
public section
open NemytskiiLebesgue
open scoped NemytskiiLebesgue
open MeasureTheory
open scoped ENNReal
theorem solution (n : ℕ) : (1 : ℝ) / (n + 1) > 0 := by 
  first | positivity | (intros; positivity) | simp | simp_all | omega | linarith
