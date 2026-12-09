-- Prove2me | solution 1 for WindmillFriendsSNFCore.t13_w_sum_det_check
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T06:42:20.375295+00:00
-- url     : https://prove2.me/submissions/3fdb2566-59f5-450d-8ba6-7dd92cbe5f13

import Definitions.hex_1d.hex_5a.Def_WindmillFriendsSNFCore_89KT44

open WindmillFriendsSNFCore

theorem solution (t : Nat) : (t + 1) + (t - 1) = 2 * t ∨ t = 0 := by omega
