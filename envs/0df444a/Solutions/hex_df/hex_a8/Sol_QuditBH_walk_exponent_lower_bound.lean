-- Prove2me | solution 1 for QuditBH.walk_exponent_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T15:03:44.862331+00:00
-- url     : https://prove2.me/submissions/240c3214-3386-49b8-9e73-72a5add5cd47

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH
theorem solution (d : Nat) (hd : 2 <= d) :
    d * d + 4 * d <= 4 * walkM d * (walkK d + 2) := by
  obtain ⟨t, ht | ht⟩ : ∃ t, d = 2 * t ∨ d = 2 * t + 1 := ⟨d / 2, by omega⟩
  · subst ht
    by_cases h2 : t = 1
    · subst h2; decide
    · have hm : walkM (2 * t) = t + 1 := by unfold walkM; split <;> omega
      have hk : walkK (2 * t) + 2 = t + 1 := by unfold walkK; rw [hm]; omega
      rw [hk, hm]
      grind
  · subst ht
    have hm : walkM (2 * t + 1) = t + 1 := by unfold walkM; split <;> omega
    have hk : walkK (2 * t + 1) + 2 = t + 2 := by unfold walkK; rw [hm]; omega
    rw [hk, hm]
    grind
