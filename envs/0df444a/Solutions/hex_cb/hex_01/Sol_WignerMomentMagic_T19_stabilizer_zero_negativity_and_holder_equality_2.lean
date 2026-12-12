-- Prove2me | solution 2 for WignerMomentMagic.T19_stabilizer_zero_negativity_and_holder_equality
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:45:44.485303+00:00
-- url     : https://prove2.me/submissions/bba096c3-d6d7-4345-920a-d48e75b9d5c2

import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V

open WignerMomentMagic

theorem solution :
    sumRaw stab_d3 = 3 ∧
    sumNeg stab_d3 = 0 ∧
    sumPow 2 stab_d3 * sumPow 2 stab_d3 = sumPow 1 stab_d3 * sumPow 3 stab_d3 ∧
    sumPow 4 stab_d3 * sumPow 4 stab_d3 = sumPow 2 stab_d3 * sumPow 6 stab_d3 := by
  decide
