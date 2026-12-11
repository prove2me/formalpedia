-- Prove2me | solution 1 for CrissCrossDeletion.T13_parity_completion_last_row_zero_mod_q
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:31:35.863095+00:00
-- url     : https://prove2.me/submissions/2f96c010-f3f2-4b70-9f7f-6086da5154c2

import Definitions.hex_db.hex_9e.Def_CrissCrossDeletionCert_82PBTJ

open CrissCrossDeletion

theorem solution (q sumFirstRows lastRowSum : Nat) (_hq : 2 ≤ q)
    (hTotalCols : (sumFirstRows + lastRowSum) % q = 0)
    (hFirstRows : sumFirstRows % q = 0) :
    lastRowSum % q = 0 := by
  have hmod : (sumFirstRows + lastRowSum) % q = (sumFirstRows % q + lastRowSum % q) % q :=
    Nat.add_mod sumFirstRows lastRowSum q
  rw [hTotalCols, hFirstRows, Nat.zero_add, Nat.mod_mod] at hmod
  exact hmod.symm
