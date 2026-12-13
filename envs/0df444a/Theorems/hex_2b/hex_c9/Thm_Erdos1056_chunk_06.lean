-- Prove2me | Theorems.hex_2b.hex_c9.Thm_Erdos1056_chunk_06
-- name    : Erdos1056.chunk_06
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:13:25.837846+00:00
-- url     : https://prove2.me/theorems/2bc9eae7-7aec-560a-9e1b-f46c2e0e721e
-- title:
--   Product of the integers in [3439000, 3614661) mod 34614961
-- statement:
--   $$\prod_{3439000 \le x < 3614661} x \equiv 1 \pmod{34614961}.$$
--
--   _Role:_ piece 7 of 43 of the computation behind the $k = 15$ witness for Erdős Problem 1056; the pieces cover $[1, 34394462)$ and never cross an interval boundary.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/tree/main/prove2me/erdos1056

import Definitions.hex_5f.hex_9a.Def_Erdos1056

open Finset

theorem Erdos1056.chunk_06 : (∏ x ∈ Ico 3439000 3614661, x) % 34614961 = 1 := by sorry
