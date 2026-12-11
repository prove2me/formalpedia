-- Prove2me | solution 1 for MitoCristaeConfinementCert.powInt_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:39:16.185912+00:00
-- url     : https://prove2.me/submissions/60099ba7-627b-4931-81c6-590f5ec7f721

import Definitions.hex_9b.hex_7b.Def_MitoCristaeConfinementCert_9VMSN2

open MitoCristaeConfinementCert

theorem solution (D : Int) (hD : 0 <= D) : ∀ n, 0 <= powInt D n
  | 0 => by simp [powInt]
  | n + 1 => Int.mul_nonneg hD (solution D hD n)
