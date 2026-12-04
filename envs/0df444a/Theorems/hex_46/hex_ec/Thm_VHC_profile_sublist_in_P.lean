-- Prove2me | Theorems.hex_46.hex_ec.Thm_VHC_profile_sublist_in_P
-- name    : VHC.profile_sublist_in_P
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T01:42:07.93695+00:00
-- url     : https://prove2.me/theorems/46ecef00-f39f-5b8b-867f-d2023fd24c30
-- title:
--   The voter-profile subsequence language is in P
-- statement:
--   There is a deterministic polynomial-time Cook machine deciding whether one list of ballots is an ordered subsequence of another, with both profiles encoded as raw unary election words. Duplicate ballots are counted in order. Malformed encodings are rejected.
-- source:
--   The profile-subsequence requirements of VHC.YoungControl.check in the Very hard electoral control problems mission.

import Definitions.hex_dc.hex_7d.Def_VHC_Elections
open CookPvsNP VHC

namespace VHC
theorem profile_sublist_in_P : langOf (fun x : List (List ℕ) × List (List ℕ) => x.1.Sublist x.2) ∈ CookPvsNP.P Sym := by sorry
end VHC
