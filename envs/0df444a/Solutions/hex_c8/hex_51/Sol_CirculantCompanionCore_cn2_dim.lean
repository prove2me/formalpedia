-- Prove2me | solution 1 for CirculantCompanionCore.cn2_dim
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:38:39.813146+00:00
-- url     : https://prove2.me/submissions/7cb06949-f876-4912-acb2-b724a3031df4

import Definitions.hex_15.hex_ef.Def_CirculantCompanionSNFCore_8K59M6

open CirculantCompanionCore

theorem solution (n : Nat) (h : 4 ≤ n) :
    (n - 4) + 4 = n := by
  omega
