-- Prove2me | solution 1 for CreativeOwnership.corollary_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:09:38.650024+00:00
-- url     : https://prove2.me/submissions/81bead68-b6e1-492e-b81a-41a0b77d8029

import Mathlib
import Definitions.hex_3d.hex_0e.Def_CreativeOwnership_Core_Generator

open CreativeOwnership

theorem solution {d : ℕ} :
    IsConvexValued (gConv (Creation d)) ∧
      ∀ g : Generator (Creation d), IsConvexValued g →
        ∀ C : Set (Creation d), gConv (Creation d) C ⊆ g C := by
  refine ⟨fun C => convex_convexHull ℝ C, fun g hg C => ?_⟩
  exact convexHull_min (g.le_closure C) (hg C)
