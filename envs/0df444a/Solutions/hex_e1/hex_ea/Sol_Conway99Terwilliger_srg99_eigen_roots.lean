-- Prove2me | solution 1 for Conway99Terwilliger.srg99_eigen_roots
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:17:09.206951+00:00
-- url     : https://prove2.me/submissions/31a33842-25bc-4e86-a9c9-38d2472f3117

import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger

theorem solution :
    (3 : Int) * 3 + 3 - 12 = 0 ∧ (-4 : Int) * (-4) + (-4) - 12 = 0 := by decide
