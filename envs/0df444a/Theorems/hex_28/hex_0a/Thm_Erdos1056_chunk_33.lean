-- Prove2me | Theorems.hex_28.hex_0a.Thm_Erdos1056_chunk_33
-- name    : Erdos1056.chunk_33
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:13:51.030878+00:00
-- url     : https://prove2.me/theorems/280ac6c7-659b-58cf-b1c1-da5734b126e5
-- title:
--   Product of the integers in [24811245, 25859821) mod 34614961
-- statement:
--   $$\prod_{24811245 \le x < 25859821} x \equiv 31884544 \pmod{34614961}.$$
--
--   _Role:_ piece 34 of 43 of the computation behind the $k = 15$ witness for Erdős Problem 1056; the pieces cover $[1, 34394462)$ and never cross an interval boundary.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/tree/main/prove2me/erdos1056

import Definitions.hex_5f.hex_9a.Def_Erdos1056

open Finset

theorem Erdos1056.chunk_33 : (∏ x ∈ Ico 24811245 25859821, x) % 34614961 = 31884544 := by sorry
