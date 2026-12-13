-- Prove2me | Theorems.hex_2c.hex_22.Thm_Erdos1056_chunk_11
-- name    : Erdos1056.chunk_11
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:13:33.131858+00:00
-- url     : https://prove2.me/theorems/2c2265a6-4cf5-5404-bba0-bdb276b04024
-- title:
--   Product of the integers in [6815680, 7864256) mod 34614961
-- statement:
--   $$\prod_{6815680 \le x < 7864256} x \equiv 33551451 \pmod{34614961}.$$
--
--   _Role:_ piece 12 of 43 of the computation behind the $k = 15$ witness for Erdős Problem 1056; the pieces cover $[1, 34394462)$ and never cross an interval boundary.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/tree/main/prove2me/erdos1056

import Definitions.hex_5f.hex_9a.Def_Erdos1056

open Finset

theorem Erdos1056.chunk_11 : (∏ x ∈ Ico 6815680 7864256, x) % 34614961 = 33551451 := by sorry
