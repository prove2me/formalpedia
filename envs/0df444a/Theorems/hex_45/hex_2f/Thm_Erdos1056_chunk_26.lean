-- Prove2me | Theorems.hex_45.hex_2f.Thm_Erdos1056_chunk_26
-- name    : Erdos1056.chunk_26
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:13:45.143608+00:00
-- url     : https://prove2.me/theorems/452f2871-da77-51a4-be6d-11e184d9d3fb
-- title:
--   Product of the integers in [19833387, 19897412) mod 34614961
-- statement:
--   $$\prod_{19833387 \le x < 19897412} x \equiv 29063857 \pmod{34614961}.$$
--
--   _Role:_ piece 27 of 43 of the computation behind the $k = 15$ witness for Erdős Problem 1056; the pieces cover $[1, 34394462)$ and never cross an interval boundary.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/tree/main/prove2me/erdos1056

import Definitions.hex_5f.hex_9a.Def_Erdos1056

open Finset

theorem Erdos1056.chunk_26 : (∏ x ∈ Ico 19833387 19897412, x) % 34614961 = 29063857 := by sorry
