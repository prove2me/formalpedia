-- Prove2me | solution 1 for YM247.z4_site_rp_24_orbits_and_parity
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T15:21:31.237195+00:00
-- url     : https://prove2.me/submissions/deca95c0-e644-4154-ad12-6c97bc8630dd

import Definitions.hex_1e.hex_08.Def_Core_8FR9F1

set_option maxRecDepth 200000
open YM247
theorem solution (m j p0 : Nat) :
    let L := 4 * m
    let halfL := 2 * m
    24 * (L * L * halfL * halfL) = 6 * (L * L * L * L) ∧
    (p0 + 2 * j + 1 + halfL) % 2 = (p0 + 1) % 2 := by
  intro L halfL
  exact ⟨by grind, by omega⟩
