-- Prove2me | solution 1 for Conway99Terwilliger.srg99_c4_partition
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:21:31.035928+00:00
-- url     : https://prove2.me/submissions/a20bc252-cfda-4c72-85e0-534441bd0a54

import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger

theorem solution :
    (99 * 84 / 2 : Nat) = 4158 ∧ 4158 / 2 = 2079 ∧
    (84 + 84 + 840 + 1071 : Nat) = 2079 ∧ 693 * 12 / 4 = 2079 := by decide
