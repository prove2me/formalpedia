-- Prove2me | Theorems.hex_00.hex_68.Thm_Erdos1056_chunk_23
-- name    : Erdos1056.chunk_23
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:13:39.804502+00:00
-- url     : https://prove2.me/theorems/006865ee-5cbb-5fde-b319-a688203b7017
-- title:
--   Product of the integers in [16995096, 18043672) mod 34614961
-- statement:
--   $$\prod_{16995096 \le x < 18043672} x \equiv 20449558 \pmod{34614961}.$$
--
--   _Role:_ piece 24 of 43 of the computation behind the $k = 15$ witness for Erdős Problem 1056; the pieces cover $[1, 34394462)$ and never cross an interval boundary.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/tree/main/prove2me/erdos1056

import Definitions.hex_5f.hex_9a.Def_Erdos1056

open Finset

theorem Erdos1056.chunk_23 : (∏ x ∈ Ico 16995096 18043672, x) % 34614961 = 20449558 := by sorry
