-- Prove2me | Theorems.hex_1b.hex_6e.Thm_Erdos1056_chunk_02
-- name    : Erdos1056.chunk_02
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:13:25.752677+00:00
-- url     : https://prove2.me/theorems/1b6e104f-813e-55ee-83f0-f60472746f7f
-- title:
--   Product of the integers in [291445, 1119645) mod 34614961
-- statement:
--   $$\prod_{291445 \le x < 1119645} x \equiv 1 \pmod{34614961}.$$
--
--   _Role:_ piece 3 of 43 of the computation behind the $k = 15$ witness for Erdős Problem 1056; the pieces cover $[1, 34394462)$ and never cross an interval boundary.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/tree/main/prove2me/erdos1056

import Definitions.hex_5f.hex_9a.Def_Erdos1056

open Finset

theorem Erdos1056.chunk_02 : (∏ x ∈ Ico 291445 1119645, x) % 34614961 = 1 := by sorry
