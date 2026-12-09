-- Prove2me | solution 1 for SimplicialHodgeSNFCore.cross_k2_core_det
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:13:00.314843+00:00
-- url     : https://prove2.me/submissions/edc31478-836f-4555-8e90-61d34d189a2d

import Definitions.hex_ee.hex_3a.Def_SimplicialHodgeSNFCore_8ETSNE

open SimplicialHodgeSNFCore

theorem solution (s : Nat) :
    4 * (s * (2 * s + 6)) - 3 * (s * (2 * s + 6)) = s * (2 * s + 6) := by
  omega
