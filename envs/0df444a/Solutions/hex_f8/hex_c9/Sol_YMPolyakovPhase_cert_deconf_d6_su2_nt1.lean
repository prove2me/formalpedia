-- Prove2me | solution 1 for YMPolyakovPhase.cert_deconf_d6_su2_nt1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:09:06.174781+00:00
-- url     : https://prove2.me/submissions/4bb9bc53-58c0-44ac-9421-df20ed96be67

import Definitions.hex_0e.hex_4e.Def_PolyakovPhaseCerts_8RE990

open YMPolyakovPhase

theorem solution : deconfCertValid 5 721237 1 32876 5058 = true := by decide
