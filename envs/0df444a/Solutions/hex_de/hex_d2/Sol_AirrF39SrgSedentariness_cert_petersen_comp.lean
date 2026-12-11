-- Prove2me | solution 1 for AirrF39SrgSedentariness.cert_petersen_comp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T08:30:39.843981+00:00
-- url     : https://prove2.me/submissions/cc85e0cd-6dfc-4083-87dd-6a2fa10410af

import Definitions.hex_37.hex_29.Def_SrgSedentarinessCore_82691G

open AirrF39SrgSedentariness

theorem solution : isSedentaryIntegralSrgNat 10 6 4 5 1 2 = true := by decide
