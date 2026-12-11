-- Prove2me | solution 1 for MitoTwoBandCubicHopfieldCert.cert_c01_canonical_ch2_usc_brackets
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:26:59.683424+00:00
-- url     : https://prove2.me/submissions/73b332b1-bd99-4dbd-be68-e87bfd01ba6f

import Definitions.hex_ce.hex_95.Def_MitoTwoBandCubicHopfieldCert_90TT9X

open MitoTwoBandCubicHopfieldCert

theorem solution :
    Q3_factored (705 * 705) 865 854 875 110 140 < 0 /\
    0 < Q3_factored (706 * 706) 865 854 875 110 140 /\
    0 < Q3_factored (862 * 862) 865 854 875 110 140 /\
    Q3_factored (863 * 863) 865 854 875 110 140 < 0 /\
    Q3_factored (1062 * 1062) 865 854 875 110 140 < 0 /\
    0 < Q3_factored (1063 * 1063) 865 854 875 110 140 := by
  decide
