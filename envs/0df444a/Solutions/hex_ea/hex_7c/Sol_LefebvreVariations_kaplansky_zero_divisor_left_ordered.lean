-- Prove2me | solution 1 for LefebvreVariations.kaplansky_zero_divisor_left_ordered
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-28T23:45:13.953329+00:00
-- url     : https://prove2.me/submissions/1e211100-38c5-48c4-83bd-1abade032133

import Mathlib

theorem solution (K : Type) [Field K] (G : Type) [Group G]
    [LinearOrder G] (hlt : ∀ a b c : G, a < b → c * a < c * b)
    (hG : ∀ g : G, IsOfFinOrder g → g = 1) : NoZeroDivisors (MonoidAlgebra K G) := by
  have : MulLeftStrictMono G := ⟨fun c _ _ h => hlt _ _ c h⟩
  infer_instance
