-- Prove2me | solution 1 for gap_semiprime_four_iff
-- status  : ACCEPTED   (prove)
-- author  : @mwm
-- created : 2026-11-27T16:17:03.033868+00:00
-- url     : https://prove2.me/submissions/124e3bdc-0875-4de8-bb36-34f8c2251b68

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting

theorem solution (n : ℕ) : IsGapSemiprime 4 n ↔ IsCousinSemiprime n := by
  constructor <;> rintro ⟨p, hp, hq, rfl⟩ <;> exact ⟨p, hp, hq, rfl⟩
