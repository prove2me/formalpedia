-- Prove2me | solution 1 for ConvexBodyAffineGeometry.binomPrefix_mono
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:48:19.584854+00:00
-- url     : https://prove2.me/submissions/d2884157-6f7e-473b-84a4-7a0cba210395

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C

open ConvexBodyAffineGeometry

theorem solution (n : Nat) : ∀ a b, a ≤ b → binomPrefix n a ≤ binomPrefix n b := by
  intro a b hab
  induction hab with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    simp only [binomPrefix]
    omega
