-- Prove2me | solution 1 for ChiralCurvatureRectification.mittag_leffler_tridiagonal_charpoly_all_r
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T10:28:49.115525+00:00
-- url     : https://prove2.me/submissions/fc2265ba-397b-4770-a386-b183d4389ebd

import Mathlib
import Definitions.hex_ef.hex_57.Def_ChiralCurvatureRectification_8BF9FQ

open ChiralCurvatureRectification ChiralCurvatureRectification.ZOmega ZOmega

theorem qh_aux (l : Int) : ∀ n : Nat,
    qPoly l (n+1) = hPoly l (n+1) - ((n:Int)+1) * qPoly l n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [qPoly, hPoly]
    | 1 => simp [qPoly, hPoly]; ring
    | m+2 =>
      have i1 := ih (m+1) (by omega)
      have i0 := ih m (by omega)
      have r3 : qPoly l (m+2+1) = (l-1) * qPoly l (m+2) + (((m+2:Nat):Int)*((m+2:Nat):Int)) * qPoly l (m+1) := by
        simp only [qPoly]; push_cast; ring
      have r2 : qPoly l (m+2) = (l-1) * qPoly l (m+1) + (((m+1:Nat):Int)*((m+1:Nat):Int)) * qPoly l m := by
        simp only [qPoly]; push_cast; ring
      have h3 : hPoly l (m+2+1) = l * hPoly l (m+2) + (((m+2:Nat):Int)*((m+1:Nat):Int)) * hPoly l (m+1) := by
        simp only [hPoly]; push_cast; ring
      push_cast at i1 i0 r3 r2 h3 ⊢
      rw [r3, h3]
      have e2 : hPoly l (m+2) = qPoly l (m+2) + ((m:Int)+2) * qPoly l (m+1) := by
        have := i1; push_cast at this; linarith
      have e1 : hPoly l (m+1) = qPoly l (m+1) + ((m:Int)+1) * qPoly l m := by linarith
      rw [e2, e1]
      have : qPoly l (m+2) = (l-1) * qPoly l (m+1) + ((m:Int)+1)*((m:Int)+1) * qPoly l m := by
        rw [r2]
      rw [this]; ring

theorem solution (lam : Int) (r : Nat) :
    charPolyB lam r = hPoly lam (r + 1) := by
  cases r with
  | zero => simp [charPolyB, hPoly]
  | succ k =>
    have a := qh_aux lam (k+1)
    have r2 : qPoly lam (k+2) = (lam-1) * qPoly lam (k+1) + ((k:Int)+1)*((k:Int)+1) * qPoly lam k := by
      simp only [qPoly]
    simp only [charPolyB]
    push_cast at a
    have : hPoly lam (k+1+1) = qPoly lam (k+2) + ((k:Int)+2) * qPoly lam (k+1) := by linarith
    rw [this, r2]; ring
