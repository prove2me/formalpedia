-- Prove2me | solution 1 for SignedBrouwerCore.cert_taylor_q9
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T04:40:39.191352+00:00
-- url     : https://prove2.me/submissions/72699bd6-83a6-4981-acb8-ee30e1f26c09

import Definitions.hex_c2.hex_ce.Def_SignedBrouwerExactExponentCore_95ABR7

open SignedBrouwerCore

theorem solution  : taylorCheck 9  730  73  657 2628 = true := rfl
