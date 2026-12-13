-- Prove2me | Theorems.hex_37.hex_ab.Thm_Erdos1056_chunk_09
-- name    : Erdos1056.chunk_09
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:13:28.168633+00:00
-- url     : https://prove2.me/theorems/37ab703d-ea82-5a84-b331-d21f2a06f4c1
-- title:
--   Product of the integers in [5497426, 5767104) mod 34614961
-- statement:
--   $$\prod_{5497426 \le x < 5767104} x \equiv 30809504 \pmod{34614961}.$$
--
--   _Role:_ piece 10 of 43 of the computation behind the $k = 15$ witness for Erdős Problem 1056; the pieces cover $[1, 34394462)$ and never cross an interval boundary.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/tree/main/prove2me/erdos1056

import Definitions.hex_5f.hex_9a.Def_Erdos1056

open Finset

theorem Erdos1056.chunk_09 : (∏ x ∈ Ico 5497426 5767104, x) % 34614961 = 30809504 := by sorry
