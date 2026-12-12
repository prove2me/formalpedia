-- Prove2me | solution 1 for ChiralCurvatureRectification.mittag_leffler_bridge_all_n
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T10:03:47.425722+00:00
-- url     : https://prove2.me/submissions/95ed7ef6-d173-4069-86ce-863b22473ad3

import Definitions.hex_ef.hex_57.Def_ChiralCurvatureRectification_8BF9FQ
import Mathlib.Tactic.Ring

open ChiralCurvatureRectification

private theorem p2mHrec (l : Int) (n : Nat) :
    hPoly l (n+2) =
      l * hPoly l (n+1) + ((n+1 : Int) * (n : Int)) * hPoly l n := rfl

private theorem p2mQrec (l : Int) (n : Nat) :
    qPoly l (n+2) =
      (l-1) * qPoly l (n+1) + ((n+1 : Int) * (n+1 : Int)) * qPoly l n := rfl

theorem solution (lam : Int) :
    ∀ n : Nat, hPoly lam (n + 1) = qPoly lam (n + 1) + (n + 1 : Int) * qPoly lam n := by
  let P (n : Nat) := hPoly lam (n + 1) = qPoly lam (n + 1) + (n + 1 : Int) * qPoly lam n
  have h (n : Nat) : P n ∧ P (n+1) := by
    induction n with
    | zero =>
      constructor <;> simp [P,hPoly,qPoly] <;> ring
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      change hPoly lam ((n+1)+2) = qPoly lam ((n+1)+2) + ((n+1 : Nat) + 1 + 1 : Int) * qPoly lam ((n+1)+1)
      have h1 : hPoly lam (n+1) = qPoly lam (n+1) + ((n: Int)+1) * qPoly lam n := ih.1
      have h2 : hPoly lam ((n+1)+1) = qPoly lam ((n+1)+1) + (((n+1:Nat):Int)+1) * qPoly lam (n+1) := ih.2
      rw [p2mHrec lam (n+1), h2, h1, p2mQrec lam (n+1), p2mQrec lam n]
      simp only [Nat.cast_add, Nat.cast_one]
      ring
  exact fun n => (h n).1
