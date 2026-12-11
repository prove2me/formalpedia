-- Prove2me | solution 1 for Conway99Terwilliger.srg99_trace_second_moment
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:17:59.116558+00:00
-- url     : https://prove2.me/submissions/b137a9c0-d930-4f45-8270-c22f7098c2ff

import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger

theorem solution :
    (14 : Int)^2 + 3^2 * 54 + (-4)^2 * 44 = 99 * 14 := by decide
