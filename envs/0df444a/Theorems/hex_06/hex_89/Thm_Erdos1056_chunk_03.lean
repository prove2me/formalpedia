-- Prove2me | Theorems.hex_06.hex_89.Thm_Erdos1056_chunk_03
-- name    : Erdos1056.chunk_03
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:13:25.761354+00:00
-- url     : https://prove2.me/theorems/068908f3-c4f3-5d2d-a7ed-673b23e6bf18
-- title:
--   Product of the integers in [1119645, 2168221) mod 34614961
-- statement:
--   $$\prod_{1119645 \le x < 2168221} x \equiv 810147 \pmod{34614961}.$$
--
--   _Role:_ piece 4 of 43 of the computation behind the $k = 15$ witness for Erdős Problem 1056; the pieces cover $[1, 34394462)$ and never cross an interval boundary.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/tree/main/prove2me/erdos1056

import Definitions.hex_5f.hex_9a.Def_Erdos1056

open Finset

theorem Erdos1056.chunk_03 : (∏ x ∈ Ico 1119645 2168221, x) % 34614961 = 810147 := by sorry
