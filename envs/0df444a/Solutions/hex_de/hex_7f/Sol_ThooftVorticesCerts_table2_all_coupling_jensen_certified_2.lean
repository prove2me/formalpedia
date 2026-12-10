-- Prove2me | solution 2 for ThooftVorticesCerts.table2_all_coupling_jensen_certified
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:42:10.893713+00:00
-- url     : https://prove2.me/submissions/0822f762-e4cd-49c7-9752-785a220c28f9

import Definitions.hex_6a.hex_92.Def_ThooftVorticesCerts_9H78SM

open ThooftVorticesCerts

theorem solution :
    (table2Rows.length == 10 && checkAllList checkJensenRow table2Rows) = true := rfl
