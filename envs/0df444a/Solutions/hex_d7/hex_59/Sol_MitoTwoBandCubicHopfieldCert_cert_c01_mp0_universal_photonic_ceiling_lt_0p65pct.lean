-- Prove2me | solution 1 for MitoTwoBandCubicHopfieldCert.cert_c01_mp0_universal_photonic_ceiling_lt_0p65pct
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:27:45.168009+00:00
-- url     : https://prove2.me/submissions/9d6ba5b8-770e-4df3-920f-1a90ed68b740

import Definitions.hex_ce.hex_95.Def_MitoTwoBandCubicHopfieldCert_90TT9X

open MitoTwoBandCubicHopfieldCert

theorem solution :
    let A1 : Int := 4 * 865 * 854 * (110 * 110)
    let A2 : Int := 4 * 865 * 875 * (140 * 140)
    let D2 : Int := 875 * 875 - 854 * 854
    A1 < A2 /\
    10000 * (D2 * D2) < 65 * (D2 * D2 + 4 * A1 + A2) := by
  decide
