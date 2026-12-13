-- Prove2me | Theorems.hex_19.hex_a8.Thm_Erdos1056_chunk_30
-- name    : Erdos1056.chunk_30
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:13:45.513285+00:00
-- url     : https://prove2.me/theorems/19a8ec3c-ab7d-5051-b06b-329446cbefa2
-- title:
--   Product of the integers in [22066704, 23115280) mod 34614961
-- statement:
--   $$\prod_{22066704 \le x < 23115280} x \equiv 17579511 \pmod{34614961}.$$
--
--   _Role:_ piece 31 of 43 of the computation behind the $k = 15$ witness for Erdős Problem 1056; the pieces cover $[1, 34394462)$ and never cross an interval boundary.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/tree/main/prove2me/erdos1056

import Definitions.hex_5f.hex_9a.Def_Erdos1056

open Finset

theorem Erdos1056.chunk_30 : (∏ x ∈ Ico 22066704 23115280, x) % 34614961 = 17579511 := by sorry
