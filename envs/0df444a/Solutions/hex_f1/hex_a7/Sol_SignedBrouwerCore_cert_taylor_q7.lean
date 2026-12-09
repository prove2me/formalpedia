-- Prove2me | solution 1 for SignedBrouwerCore.cert_taylor_q7
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T04:40:22.607918+00:00
-- url     : https://prove2.me/submissions/f361d689-1b06-485e-90f7-24695d3bd34f

import Definitions.hex_c2.hex_ce.Def_SignedBrouwerExactExponentCore_95ABR7

open SignedBrouwerCore

theorem solution  : taylorCheck 7  344  43  301  903 = true := rfl
