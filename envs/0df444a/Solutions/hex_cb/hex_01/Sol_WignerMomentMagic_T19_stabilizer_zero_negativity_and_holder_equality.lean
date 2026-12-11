-- Prove2me | solution 1 for WignerMomentMagic.T19_stabilizer_zero_negativity_and_holder_equality
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-12-11T17:17:31.505691+00:00
-- url     : https://prove2.me/submissions/af79708c-0781-48cb-a13c-6930c24f8f33

import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V
import Mathlib.Tactic

open WignerMomentMagic


theorem solution :
    sumRaw stab_d3 = 3 ∧
    sumNeg stab_d3 = 0 ∧
    sumPow 2 stab_d3 * sumPow 2 stab_d3 = sumPow 1 stab_d3 * sumPow 3 stab_d3 ∧
    sumPow 4 stab_d3 * sumPow 4 stab_d3 = sumPow 2 stab_d3 * sumPow 6 stab_d3 := by decide
