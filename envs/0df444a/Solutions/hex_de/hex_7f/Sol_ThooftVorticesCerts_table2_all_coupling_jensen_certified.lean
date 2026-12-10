-- Prove2me | solution 1 for ThooftVorticesCerts.table2_all_coupling_jensen_certified
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T04:41:48.66149+00:00
-- url     : https://prove2.me/submissions/5cc418f0-9b45-43b4-b2b4-a6ec029e532c

import Definitions.hex_6a.hex_92.Def_ThooftVorticesCerts_9H78SM

open ThooftVorticesCerts

theorem solution :
    (table2Rows.length == 10 && checkAllList checkJensenRow table2Rows) = true := by decide +kernel
