-- Prove2me | solution 1 for EigenvalueLocalizationRootGeometry.prod1_eq_except_lt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T03:06:27.843943+00:00
-- url     : https://prove2.me/submissions/4f3bb085-d047-48d0-a333-ab2bde7efb7c

import Definitions.hex_33.hex_af.Def_EigenvalueLocalizationRootGeometry_8A08AW

open EigenvalueLocalizationRootGeometry
theorem solution (x : Nat → Int) (idx : Nat) :
    ∀ m : Nat, m < idx → prod1 x m = prodExcept x idx m := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro h
    have h1 : m + 1 ≠ idx := by omega
    simp [prod1, prodExcept, ih (by omega), h1]
