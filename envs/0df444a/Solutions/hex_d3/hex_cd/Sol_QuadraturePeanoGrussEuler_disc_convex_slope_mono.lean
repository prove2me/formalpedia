-- Prove2me | solution 1 for QuadraturePeanoGrussEuler.disc_convex_slope_mono
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:23:36.022468+00:00
-- url     : https://prove2.me/submissions/18c22514-2b0d-41df-bb10-9e245b744d81

import Definitions.hex_68.hex_b1.Def_QuadraturePeanoGrussEuler_9Z99G8

open QuadraturePeanoGrussEuler

theorem solution (f : Nat → Int)
    (hconv : ∀ k : Nat, 0 ≤ f (k + 2) - 2 * f (k + 1) + f k) :
    ∀ a b : Nat, a ≤ b → f (a + 1) - f a ≤ f (b + 1) - f b := by
  intro a b hab
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; exact Int.le_refl _
  | succ r ih =>
    by_cases heq : a = r + 1
    · subst heq; exact Int.le_refl _
    · have h1 := ih (by omega)
      have h2 := hconv r
      have hr2 : r + 1 + 1 = r + 2 := rfl
      rw [hr2]
      omega
