-- Prove2me | solution 1 for LawsOfForm.q_calculus_quaternion_group
-- status  : ACCEPTED   (prove)
-- author  : @FiniteUniverse
-- created : 2026-12-07T05:58:00.831434+00:00
-- url     : https://prove2.me/submissions/5bce331f-f257-464e-99f9-19eeaee11553

import Definitions.hex_cb.hex_66.Def_LawsOfForm_QCalculus

set_option autoImplicit false

open LawsOfForm

theorem solution :
    qOpI ∘ qOpI = qOpMark ∧ qOpJ ∘ qOpJ = qOpMark ∧ qOpK ∘ qOpK = qOpMark ∧
    qOpK ∘ qOpJ ∘ qOpI = qOpMark ∧ qOpMark ∘ qOpMark = id ∧
    (∀ x y : QuaternionGroup 2, qRep (x * y) = qRep x ∘ qRep y) ∧
    Function.Injective qRep ∧
    qRep (.a 1) = qOpI ∧ qRep (.xa 0) = qOpJ ∧ qRep (.a 2) = qOpMark ∧ qRep 1 = id := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide +kernel, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro x y h
  revert h
  revert x y
  decide +kernel

#print axioms solution
