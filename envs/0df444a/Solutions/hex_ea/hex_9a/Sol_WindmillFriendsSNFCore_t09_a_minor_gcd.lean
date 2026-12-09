-- Prove2me | solution 1 for WindmillFriendsSNFCore.t09_a_minor_gcd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T06:41:19.529095+00:00
-- url     : https://prove2.me/submissions/2b28402f-b9e8-4036-a91a-d9debec8a3ea

import Definitions.hex_1d.hex_5a.Def_WindmillFriendsSNFCore_89KT44

open WindmillFriendsSNFCore

theorem solution (m : Nat) (hm : m >= 2) :
    (2 * m - 1) - 2 * (m - 1) = 1 := by omega
