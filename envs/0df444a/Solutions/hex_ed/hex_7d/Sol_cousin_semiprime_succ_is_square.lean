-- Prove2me | solution 1 for cousin_semiprime_succ_is_square
-- status  : ACCEPTED   (prove)
-- author  : @mwm
-- created : 2026-11-27T16:17:57.048974+00:00
-- url     : https://prove2.me/submissions/1ea1721e-3ea6-4365-add3-881e358956d2

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting

theorem solution (n : ℕ) (h : IsCousinSemiprime n) :
    ∃ k, n + 4 = k ^ 2 := by
  obtain ⟨p, hp, hq, rfl⟩ := h
  exact ⟨p + 2, by ring⟩
