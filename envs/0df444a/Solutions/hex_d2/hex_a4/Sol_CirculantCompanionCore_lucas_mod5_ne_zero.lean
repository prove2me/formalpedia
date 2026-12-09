-- Prove2me | solution 1 for CirculantCompanionCore.lucas_mod5_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:40:10.307571+00:00
-- url     : https://prove2.me/submissions/dfb461bd-dedc-477a-a7b6-9a7f743d5723

import Definitions.hex_15.hex_ef.Def_CirculantCompanionSNFCore_8K59M6
import Theorems.hex_21.hex_a0.Thm_CirculantCompanionCore_lucas_not_dvd_5_pair

open CirculantCompanionCore

theorem solution (n : Nat) :
    lucas n % 5 ≠ 0 :=
  (lucas_not_dvd_5_pair n).1
