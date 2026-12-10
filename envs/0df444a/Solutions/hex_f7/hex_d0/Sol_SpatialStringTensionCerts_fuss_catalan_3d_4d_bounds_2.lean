-- Prove2me | solution 2 for SpatialStringTensionCerts.fuss_catalan_3d_4d_bounds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:06:21.271483+00:00
-- url     : https://prove2.me/submissions/c8858a77-424f-4bc6-a47c-3e795659b374

import Definitions.hex_32.hex_c8.Def_SpatialStringTensionCerts_9E8SKH

open SpatialStringTensionCerts

theorem solution :
    (9 ^ 9) * 10 < 231 * (8 ^ 8) ∧
    (8 * (9 ^ 3)) * 100 < 143 * (8 ^ 4) ∧
    (15 ^ 15) * 100 < 3941 * (14 ^ 14) ∧
    (12 * (15 ^ 5)) * 100 < 122 * (14 ^ 6) := by
  decide
