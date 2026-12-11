-- Prove2me | solution 1 for MitoTwoBandCubicHopfieldCert.dark_manifold_dimension_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:26:14.866478+00:00
-- url     : https://prove2.me/submissions/15318c3d-3824-4e1a-bab8-08b0dc9d9da6

import Definitions.hex_ce.hex_95.Def_MitoTwoBandCubicHopfieldCert_90TT9X

open MitoTwoBandCubicHopfieldCert

theorem solution (N1 N2 : Nat) (h1 : 1 <= N1) (h2 : 1 <= N2) :
    (N1 - 1) + (N2 - 1) = N1 + N2 - 2 /\
    (N1 = 1000000 -> N2 = 1000000 -> (N1 - 1) + (N2 - 1) = 1999998) := by
  exact ⟨by omega, fun h1e h2e => by omega⟩
