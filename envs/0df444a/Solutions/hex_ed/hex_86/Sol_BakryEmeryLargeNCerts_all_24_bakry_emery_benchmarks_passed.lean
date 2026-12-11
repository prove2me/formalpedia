-- Prove2me | solution 1 for BakryEmeryLargeNCerts.all_24_bakry_emery_benchmarks_passed
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:39:42.003391+00:00
-- url     : https://prove2.me/submissions/d9373628-722d-42a6-93f6-bab7caa8451b

import Definitions.hex_75.hex_a4.Def_BakryEmeryLargeNCerts_9KGS9Y

open BakryEmeryLargeNCerts

theorem solution :
    ((table1Rows.length + table2Rows.length == 24) &&
     checkAllList checkBERow table1Rows &&
     checkAllList checkExact2DRow table2Rows) = true := rfl
