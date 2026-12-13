-- Prove2me | solution 1 for MindUploadingTheory.identical_inputs_opposite_response_risks
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-13T06:08:10.818584+00:00
-- url     : https://prove2.me/submissions/9a37e3ca-df3c-4a79-87cc-e71e4336bfea

import Definitions.hex_c8.hex_45.Def_MUT_JointEnvironmentShift
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

open MindUploadingTheory
open scoped BigOperators

private theorem point_law' {A : Type} [Fintype A] [DecidableEq A] (a : A) :
    IsFiniteLaw (fun z => if z = a then 1 else 0) := by
  refine ⟨fun z => ?_, ?_⟩
  · change 0 ≤ (if z = a then (1 : ℝ) else 0)
    split <;> norm_num
  · simp

private theorem point_expect' {A : Type} [Fintype A] [DecidableEq A] (a : A) (f : A → ℝ) :
    (∑ z, (if z = a then 1 else 0) * f z) = f a := by
  simp [ite_mul]

theorem solution :
    let p : Bool × Bool → ℝ := fun z =>
      if z = (false,false) then 1 else 0
    let q : Bool × Bool → ℝ := fun z =>
      if z = (false,true) then 1 else 0
    IsFiniteLaw p ∧ IsFiniteLaw q ∧
    (∀ x, (∑ y, p (x,y)) = ∑ y, q (x,y)) ∧
    (∑ z, p z * (if z.2 then (1 : ℝ) else 0)) = 0 ∧
    (∑ z, q z * (if z.2 then (1 : ℝ) else 0)) = 1 := by
  dsimp only
  refine ⟨point_law' (false,false), point_law' (false,true), ?_, ?_, ?_⟩
  · intro x
    cases x <;> simp
  · exact point_expect' (false,false) (fun z => if z.2 then 1 else 0)
  · exact point_expect' (false,true) (fun z => if z.2 then 1 else 0)
