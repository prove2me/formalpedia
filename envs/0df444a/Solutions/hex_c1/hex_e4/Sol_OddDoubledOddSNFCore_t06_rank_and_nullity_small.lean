-- Prove2me | solution 1 for OddDoubledOddSNFCore.t06_rank_and_nullity_small
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:20:44.739437+00:00
-- url     : https://prove2.me/submissions/b86e89dc-6edd-431b-bf1a-af94f09d63a3

import Definitions.hex_ad.hex_16.Def_OddDoubledOddSNFCore_8KM9CJ

open OddDoubledOddSNFCore

theorem solution :
    (rankD2O 3 = 6 ∧ nullD2O 3 = 14) ∧
    (rankD2O 4 = 8 ∧ nullD2O 4 = 62) ∧
    (rankD2O 5 = 10 ∧ nullD2O 5 = 242) ∧
    (rankD2O 6 = 12 ∧ nullD2O 6 = 912) := by decide
