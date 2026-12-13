-- Prove2me | Theorems.hex_0b.hex_fb.Thm_Erdos1056_chunk_21
-- name    : Erdos1056.chunk_21
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:13:39.230913+00:00
-- url     : https://prove2.me/theorems/0bfb7f91-ac8c-59ac-9d0c-c1e8a2773a7d
-- title:
--   Product of the integers in [14897944, 15946520) mod 34614961
-- statement:
--   $$\prod_{14897944 \le x < 15946520} x \equiv 15030795 \pmod{34614961}.$$
--
--   _Role:_ piece 22 of 43 of the computation behind the $k = 15$ witness for Erdős Problem 1056; the pieces cover $[1, 34394462)$ and never cross an interval boundary.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/tree/main/prove2me/erdos1056

import Definitions.hex_5f.hex_9a.Def_Erdos1056

open Finset

theorem Erdos1056.chunk_21 : (∏ x ∈ Ico 14897944 15946520, x) % 34614961 = 15030795 := by sorry
