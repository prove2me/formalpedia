-- Prove2me | solution 1 for ChiralCurvatureRectification.hPoly_zero_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T10:01:28.084579+00:00
-- url     : https://prove2.me/submissions/6218c8e3-4dad-4798-abe0-4367844e4878

import Definitions.hex_ef.hex_57.Def_ChiralCurvatureRectification_8BF9FQ

open ChiralCurvatureRectification

theorem solution : ∀ n : Nat, hPoly 0 (n + 1) = 0 := by
  have h (n : Nat) : hPoly 0 (n + 1) = 0 ∧ hPoly 0 (n + 2) = 0 := by
    induction n with
    | zero => simp [hPoly]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      change hPoly 0 ((n + 1) + 2) = 0
      rw [hPoly, ih.1, Int.mul_zero, Int.zero_mul, Int.zero_add]
  exact fun n => (h n).1
