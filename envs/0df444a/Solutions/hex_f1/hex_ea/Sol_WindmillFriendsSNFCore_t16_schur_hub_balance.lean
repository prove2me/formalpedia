-- Prove2me | solution 1 for WindmillFriendsSNFCore.t16_schur_hub_balance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T06:43:04.883132+00:00
-- url     : https://prove2.me/submissions/836c53e5-2773-48d7-8bce-1157490065f2

import Definitions.hex_1d.hex_5a.Def_WindmillFriendsSNFCore_89KT44

open WindmillFriendsSNFCore

theorem solution (m : Nat) : 2 * m - (m + 1) + 1 = m ∨ m = 0 := by omega
