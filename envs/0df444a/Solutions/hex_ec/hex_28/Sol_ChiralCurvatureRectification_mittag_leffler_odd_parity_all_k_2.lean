-- Prove2me | solution 2 for ChiralCurvatureRectification.mittag_leffler_odd_parity_all_k
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:35:03.88278+00:00
-- url     : https://prove2.me/submissions/cd5d987d-51c7-40bc-baa2-805117a831be

import Definitions.hex_ef.hex_57.Def_ChiralCurvatureRectification_8BF9FQ

open ChiralCurvatureRectification ChiralCurvatureRectification.ZOmega ZOmega

theorem solution (lam : Int) :
    ∀ k : Nat, hPoly (-lam) (2 * k) = hPoly lam (2 * k) ∧
               hPoly (-lam) (2 * k + 1) = -hPoly lam (2 * k + 1) := by
  intro k
  induction k with
  | zero =>
    simp [hPoly]
  | succ m ih =>
    have hev := ih.1
    have hod := ih.2
    have h2 : hPoly (-lam) (2 * m + 2) = hPoly lam (2 * m + 2) := by
      change (-lam) * hPoly (-lam) (2 * m + 1) +
        ((2 * m + 1 : Int) * (2 * m : Int)) * hPoly (-lam) (2 * m) =
        lam * hPoly lam (2 * m + 1) + ((2 * m + 1 : Int) * (2 * m : Int)) * hPoly lam (2 * m)
      rw [hod, hev]
      grind
    have h3 : hPoly (-lam) (2 * m + 3) = -hPoly lam (2 * m + 3) := by
      change (-lam) * hPoly (-lam) (2 * m + 2) +
        ((2 * m + 2 : Int) * (2 * m + 1 : Int)) * hPoly (-lam) (2 * m + 1) =
        -(lam * hPoly lam (2 * m + 2) + ((2 * m + 2 : Int) * (2 * m + 1 : Int)) * hPoly lam (2 * m + 1))
      rw [h2, hod]
      grind
    exact ⟨by simpa [Nat.mul_add] using h2, by simpa [Nat.mul_add] using h3⟩
