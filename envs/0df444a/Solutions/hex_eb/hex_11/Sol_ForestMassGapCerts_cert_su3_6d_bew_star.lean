-- Prove2me | solution 1 for ForestMassGapCerts.cert_su3_6d_bew_star
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:53:49.423268+00:00
-- url     : https://prove2.me/submissions/c1cf31e3-0e51-4b52-8847-f9737cf82920

import Definitions.hex_5d.hex_eb.Def_ForestMassGapCerts_9NGAYK

open ForestMassGapCerts

theorem solution :
    checkBEW 6 9 50 1529 1000 247 400 131 2500 true 0 = true := by decide
