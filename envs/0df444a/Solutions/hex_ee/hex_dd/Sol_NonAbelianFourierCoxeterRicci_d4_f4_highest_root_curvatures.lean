-- Prove2me | solution 1 for NonAbelianFourierCoxeterRicci.d4_f4_highest_root_curvatures
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:58:23.84046+00:00
-- url     : https://prove2.me/submissions/83329ad1-436e-437b-9112-59438e316889

import Definitions.hex_d6.hex_b3.Def_NonAbelianFourierCoxeterRicci_8W0991

open NonAbelianFourierCoxeterRicci

theorem solution :
    (3 + 4 * planeNum 3 2 = 11) ∧
    (3 * 4 + 4 * 4 * planeNum 3 2 + 3 * 3 * planeNum 4 2 = 20 * 4) ∧
    (32 + 18 = 50) := by
  decide
