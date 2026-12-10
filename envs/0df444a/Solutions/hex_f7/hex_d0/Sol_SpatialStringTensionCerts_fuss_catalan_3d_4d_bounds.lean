-- Prove2me | solution 1 for SpatialStringTensionCerts.fuss_catalan_3d_4d_bounds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:06:10.149369+00:00
-- url     : https://prove2.me/submissions/e1668771-c2f8-4500-9d4b-dcdd5e7b0fed

import Definitions.hex_32.hex_c8.Def_SpatialStringTensionCerts_9E8SKH

open SpatialStringTensionCerts

theorem solution :
    (9 ^ 9) * 10 < 231 * (8 ^ 8) ∧
    (8 * (9 ^ 3)) * 100 < 143 * (8 ^ 4) ∧
    (15 ^ 15) * 100 < 3941 * (14 ^ 14) ∧
    (12 * (15 ^ 5)) * 100 < 122 * (14 ^ 6) := by
  decide +kernel
