-- Prove2me | solution 1 for OV80.pow_v2_dvd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:18:00.597848+00:00
-- url     : https://prove2.me/submissions/c7f5b18b-1498-4909-b3cc-2e555bb81ead

import Definitions.hex_fa.hex_ea.Def_OV80_HypercubePST_9ZB9EM
import Theorems.hex_43.hex_0b.Thm_OV80_pow_v2Aux_dvd

open OV80

theorem solution (n : Nat) (hn : n > 0) : (2 ^ v2 n) ∣ n :=
  pow_v2Aux_dvd n n hn
