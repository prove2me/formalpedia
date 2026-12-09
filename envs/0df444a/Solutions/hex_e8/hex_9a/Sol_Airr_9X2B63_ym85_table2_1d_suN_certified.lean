-- Prove2me | solution 1 for Airr_9X2B63.ym85_table2_1d_suN_certified
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T09:41:07.374865+00:00
-- url     : https://prove2.me/submissions/1b9c1a3d-b8e5-4ba4-9928-3265a3275384

import Definitions.hex_b1.hex_dc.Def_ScreeningMassCerts_9X2B63

open Airr_9X2B63

theorem solution : table2Rows.all checkT2 = true := rfl
