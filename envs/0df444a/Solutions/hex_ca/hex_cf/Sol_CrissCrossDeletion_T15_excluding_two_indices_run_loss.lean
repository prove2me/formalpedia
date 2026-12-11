-- Prove2me | solution 1 for CrissCrossDeletion.T15_excluding_two_indices_run_loss
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:32:09.449251+00:00
-- url     : https://prove2.me/submissions/9a73ae1e-6883-477f-b319-e022afe73fa6

import Definitions.hex_db.hex_9e.Def_CrissCrossDeletionCert_82PBTJ

open CrissCrossDeletion

theorem solution (r s : Nat) (hBound : r - 2 ≤ s - 1) (hs : 1 ≤ s) :
    r ≤ s + 1 := by
  omega
