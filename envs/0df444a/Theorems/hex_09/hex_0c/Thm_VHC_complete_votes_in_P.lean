-- Prove2me | Theorems.hex_09.hex_0c.Thm_VHC_complete_votes_in_P
-- name    : VHC.complete_votes_in_P
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T02:03:40.686223+00:00
-- url     : https://prove2.me/theorems/090c28b2-4426-50d2-b7a7-bc3d6736f760
-- title:
--   Checking that every ballot is a complete ranking is in P
-- statement:
--   A deterministic polynomial-time Cook machine checks every ballot against the candidate set. Each ballot must list every distinct candidate exactly once and must exclude all outside names. The candidate list itself may repeat names. Malformed raw election words are rejected.
-- source:
--   The CompleteVotes condition in the mission definitions for VHC.YoungControl.add and VHC.YoungControl.del.

import Definitions.hex_dc.hex_7d.Def_VHC_Elections
open CookPvsNP VHC

namespace VHC
theorem complete_votes_in_P : langOf (fun x : List ℕ × List (List ℕ) => CompleteVotes x.1.toFinset x.2) ∈ CookPvsNP.P Sym := by sorry
end VHC
