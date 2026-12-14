-- Prove2me | solution 2 for gap_semiprime_four_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:43:14.049063+00:00
-- url     : https://prove2.me/submissions/75378766-3a10-4aad-a087-e1fbbcacc153

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting
set_option maxHeartbeats 120000
theorem solution (n : ℕ) : IsGapSemiprime 4 n ↔ IsCousinSemiprime n := by
  try intros
  first | exact Iff.rfl | tauto | simp | simp_all | (constructor <;> intro h <;> simp_all)
