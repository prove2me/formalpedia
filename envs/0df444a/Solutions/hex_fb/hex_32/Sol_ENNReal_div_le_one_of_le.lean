-- Prove2me | solution 1 for ENNReal.div_le_one_of_le
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-28T12:53:30.782654+00:00
-- url     : https://prove2.me/submissions/32889d87-59ea-4faa-ae6b-54b411a5441b

import Mathlib

open ENNReal

set_option autoImplicit false

theorem solution {x y : ℝ≥0∞} (h : x ≤ y) : x / y ≤ 1 := by
  rcases eq_or_ne y 0 with rfl | hy0
  · have hx : x = 0 := le_antisymm h zero_le
    subst hx
    simp
  · rcases eq_or_ne y ⊤ with rfl | hyT
    · simp
    · simpa [ENNReal.div_self hy0 hyT] using ENNReal.div_le_div_right h y
