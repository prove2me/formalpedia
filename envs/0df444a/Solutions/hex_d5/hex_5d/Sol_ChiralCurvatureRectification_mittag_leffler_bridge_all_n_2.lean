-- Prove2me | solution 2 for ChiralCurvatureRectification.mittag_leffler_bridge_all_n
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:34:35.72148+00:00
-- url     : https://prove2.me/submissions/17d35202-0c90-4483-b0bf-1a270ed1e6ce

import Definitions.hex_ef.hex_57.Def_ChiralCurvatureRectification_8BF9FQ

open ChiralCurvatureRectification ChiralCurvatureRectification.ZOmega ZOmega

theorem solution (lam : Int) :
    ∀ n : Nat, hPoly lam (n + 1) = qPoly lam (n + 1) + (n + 1 : Int) * qPoly lam n := by
  intro n
  -- Strong 2-step induction via conjunction `(P n ∧ P (n + 1))`
  suffices ∀ k : Nat,
      hPoly lam (k + 1) = qPoly lam (k + 1) + (k + 1 : Int) * qPoly lam k ∧
      hPoly lam (k + 2) = qPoly lam (k + 2) + (k + 2 : Int) * qPoly lam (k + 1) by
    exact (this n).1
  intro k
  induction k with
  | zero =>
    constructor
    · simp only [hPoly, qPoly]; grind
    · simp only [hPoly, qPoly]; grind
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    have h1 := ih.1
    have h2 := ih.2
    -- Unfold hPoly lam (m + 3) and qPoly lam (m + 3), qPoly lam (m + 2)
    change lam * hPoly lam (m + 2) + ((m + 2 : Int) * (m + 1 : Int)) * hPoly lam (m + 1) =
      ((lam - 1) * qPoly lam (m + 2) + ((m + 2 : Int) * (m + 2 : Int)) * qPoly lam (m + 1)) +
      (m + 3 : Int) * qPoly lam (m + 2)
    rw [h2, h1]
    have hq2 : qPoly lam (m + 2) =
        (lam - 1) * qPoly lam (m + 1) + ((m + 1 : Int) * (m + 1 : Int)) * qPoly lam m := rfl
    rw [hq2]
    grind
