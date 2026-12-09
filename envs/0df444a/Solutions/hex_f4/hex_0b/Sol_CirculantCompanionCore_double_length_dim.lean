-- Prove2me | solution 1 for CirculantCompanionCore.double_length_dim
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:38:22.996114+00:00
-- url     : https://prove2.me/submissions/bfaa62e1-87dd-402c-bf8c-824895aed8d9

import Definitions.hex_15.hex_ef.Def_CirculantCompanionSNFCore_8K59M6

open CirculantCompanionCore

theorem solution (n : Nat) :
    n + n = 2 * n := by
  omega
