-- Prove2me | solution 1 for WindmillFriendsSNFCore.t05_q_subtop_identities
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T06:40:23.621322+00:00
-- url     : https://prove2.me/submissions/d40088f9-f2e7-4209-b6af-10e2b1029f48

import Definitions.hex_1d.hex_5a.Def_WindmillFriendsSNFCore_89KT44

open WindmillFriendsSNFCore

theorem solution :
    (2 - 1) * (2 * 2 - 1) = 3 ∧
    (3 - 1) * (2 * 3 - 1) = 10 ∧
    (4 - 1) * (2 * 4 - 1) = 21 ∧
    (5 - 1) * (2 * 5 - 1) = 36 := by decide
