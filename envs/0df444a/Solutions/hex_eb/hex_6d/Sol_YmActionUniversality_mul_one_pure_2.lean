-- Prove2me | solution 2 for YmActionUniversality.mul_one_pure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:51:03.841427+00:00
-- url     : https://prove2.me/submissions/150f2efa-e062-471d-8fc0-3a78c6ba885b

import Definitions.hex_4d.hex_a2.Def_ActionUniversalityCerts_9JHSCH
import Theorems.hex_25.hex_5b.Thm_YmActionUniversality_mul_comm_pure
import Theorems.hex_56.hex_5b.Thm_YmActionUniversality_one_mul_pure

open YmActionUniversality

theorem solution (a : Nat) : a * 1 = a := by
  rw [mul_comm_pure, one_mul_pure]
