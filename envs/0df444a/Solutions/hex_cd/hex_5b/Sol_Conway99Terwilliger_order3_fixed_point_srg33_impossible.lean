-- Prove2me | solution 1 for Conway99Terwilliger.order3_fixed_point_srg33_impossible
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:24:12.133958+00:00
-- url     : https://prove2.me/submissions/c4ea93e0-b9f3-4271-ac62-730e827365c2

import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger

theorem solution :
    (1 + 2 * 1 * 1 : Nat) = 3 ∧
    (1 + 2 * 4 * 4 : Nat) = 33 ∧
    (88 : Nat) % 5 ≠ 0 := by decide
