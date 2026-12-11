-- Prove2me | solution 1 for Conway99Terwilliger.srg99_edge_balance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:16:57.917219+00:00
-- url     : https://prove2.me/submissions/2a1ecfb3-71c0-4a8d-87c5-e2793dad7faa

import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger

theorem solution :
    14 * (14 - 1 - 1) = 2 * (99 - 14 - 1) := by decide
