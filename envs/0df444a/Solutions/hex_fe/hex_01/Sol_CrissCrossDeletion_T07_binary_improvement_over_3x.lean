-- Prove2me | solution 1 for CrissCrossDeletion.T07_binary_improvement_over_3x
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:30:16.817887+00:00
-- url     : https://prove2.me/submissions/06c1e18b-261f-4aea-bb05-0cc087734973

import Definitions.hex_db.hex_9e.Def_CrissCrossDeletionCert_82PBTJ

open CrissCrossDeletion

theorem solution (L : Nat) (hL : 4 ≤ L) :
    3 * (L * L + 3) < 4 * (L * L) := by
  have hsq : 16 ≤ L * L := Nat.mul_le_mul hL hL
  omega
