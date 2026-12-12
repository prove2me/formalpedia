-- Prove2me | solution 1 for WalshScramble.walsh_exact_inclusion_exclusion_witness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:42:35.743605+00:00
-- url     : https://prove2.me/submissions/186ebcbe-102c-43f1-96f9-d86957232219

import Definitions.hex_20.hex_23.Def_WalshScrambleCore_9YJ8AT

open WalshScramble

theorem solution :
    (2 * binom 4 2 - binom 2 1 * binom 2 1 = 8) ∧
    (3 * binom 8 4 - 3 * (binom 4 2 * binom 4 2) + 18 = 120) ∧
    (120 < 2 ^ 7) ∧
    (4 * binom 16 8 - 6 * (binom 8 4 * binom 8 4) + 4 * 1810 - 648 = 28672) ∧
    (28672 * 8 = 7 * 2 ^ 15) ∧
    (5 * 601080390 + 10 * 44916498 + 3140062 =
     10 * 165636900 + 5 * 11979400 + 1741440992) ∧
    (1741440992 + 32 * 79797697 = 2 ^ 32) ∧
    (1741440992 < 2 ^ 31) := by
  decide
