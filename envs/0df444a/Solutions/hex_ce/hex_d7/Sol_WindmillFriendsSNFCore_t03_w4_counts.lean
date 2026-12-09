-- Prove2me | solution 1 for WindmillFriendsSNFCore.t03_w4_counts
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T06:39:50.587741+00:00
-- url     : https://prove2.me/submissions/af803106-50ba-4a93-9aa8-d73b4515b398

import Definitions.hex_1d.hex_5a.Def_WindmillFriendsSNFCore_89KT44

open WindmillFriendsSNFCore

theorem solution :
    windOrder 4 4 = 17 ∧ 4 * 4 * 3 = 48 ∧ 4 * 4 * 5 = 80 ∧
    windOrder 4 5 = 21 ∧ 4 * 5 * 4 = 80 ∧ 4 * 5 * 6 = 120 := by decide
