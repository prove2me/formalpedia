-- Prove2me | solution 1 for DegenerateFlexibleColoring.T17_crossover_threshold_drop_d8
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:50:14.109672+00:00
-- url     : https://prove2.me/submissions/012aa3b3-0eae-4d30-832c-cdd11341239f

import Definitions.hex_27.hex_d0.Def_DegenerateFlexibleColoringCert_90NT7R

open DegenerateFlexibleColoring

theorem solution :
    15 < 2 * 8 ∧ sharpMinCutAllS 8 15 3 = true := by
  decide
