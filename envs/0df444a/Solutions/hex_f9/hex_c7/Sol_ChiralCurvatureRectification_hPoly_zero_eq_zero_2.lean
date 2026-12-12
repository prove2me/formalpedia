-- Prove2me | solution 2 for ChiralCurvatureRectification.hPoly_zero_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:35:15.162371+00:00
-- url     : https://prove2.me/submissions/18573800-fa72-4caf-b848-ac9ea4eac30b

import Definitions.hex_ef.hex_57.Def_ChiralCurvatureRectification_8BF9FQ

open ChiralCurvatureRectification ChiralCurvatureRectification.ZOmega ZOmega

theorem solution : ∀ n : Nat, hPoly 0 (n + 1) = 0 := by
  intro n
  suffices ∀ k : Nat, hPoly 0 (k + 1) = 0 ∧ hPoly 0 (k + 2) = 0 from (this n).1
  intro k
  induction k with
  | zero =>
    constructor
    · rfl
    · simp [hPoly]
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    change 0 * hPoly 0 (m + 2) + ((m + 2 : Int) * (m + 1 : Int)) * hPoly 0 (m + 1) = 0
    rw [ih.1]
    grind
