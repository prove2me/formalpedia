-- Prove2me | solution 1 for BifundProductQcdCerts.all_22_rows_certified
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T14:41:02.905491+00:00
-- url     : https://prove2.me/submissions/b6ac0173-2779-4c9f-b2ec-65039f91708d

import Definitions.hex_d1.hex_75.Def_BifundProductQcdCerts_8DWRZP

open BifundProductQcdCerts

theorem solution : checkTable1 && checkTable2 && checkTable3 = true := rfl
