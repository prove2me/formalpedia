-- Prove2me | solution 1 for ChiralCurvatureRectification.mittag_leffler_odd_parity_all_k
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T10:04:00.541212+00:00
-- url     : https://prove2.me/submissions/c23511d6-68f7-4b0f-ac95-03697119d6ae

import Definitions.hex_ef.hex_57.Def_ChiralCurvatureRectification_8BF9FQ
import Mathlib.Tactic.Ring

open ChiralCurvatureRectification

private theorem p2mParity_rec (l : Int) (m : Nat) :
    hPoly l (m + 2) = l * hPoly l (m+1) + ((m+1 : Int) * (m : Int)) * hPoly l m := rfl

private theorem p2mParity_step (lam : Int) (m : Nat)
    (he : hPoly (-lam) m = hPoly lam m)
    (ho : hPoly (-lam) (m + 1) = -hPoly lam (m + 1)) :
    hPoly (-lam) (m + 2) = hPoly lam (m + 2) ∧
    hPoly (-lam) ((m + 2) + 1) = -hPoly lam ((m + 2) + 1) := by
  have hnext : hPoly (-lam) (m + 2) = hPoly lam (m + 2) := by
    rw [p2mParity_rec (-lam) m, p2mParity_rec lam m, he, ho]
    ring
  refine ⟨hnext, ?_⟩
  change hPoly (-lam) ((m + 1) + 2) = -hPoly lam ((m + 1) + 2)
  rw [p2mParity_rec (-lam) (m+1), p2mParity_rec lam (m+1), hnext, ho]
  ring

theorem solution (lam : Int) :
    ∀ k : Nat, hPoly (-lam) (2 * k) = hPoly lam (2 * k) ∧
               hPoly (-lam) (2 * k + 1) = -hPoly lam (2 * k + 1) := by
  intro k
  induction k with
  | zero => simp [hPoly]
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by omega]
    exact p2mParity_step lam (2 * k) ih.1 ih.2
