-- Prove2me | solution 1 for QDeformedDiscreteRicci.bil_excess_row_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:09:07.629832+00:00
-- url     : https://prove2.me/submissions/25aa6f66-bda7-4c1a-9ce1-bf88949f5a69

import Theorems.hex_e4.hex_9f.Thm_QDeformedDiscreteRicci_int_mul_pos

open QDeformedDiscreteRicci

theorem solution (D E : Int) (hD : 4 ≤ D) (hE : 4 ≤ E) :
    0 < (D - 1) * (E + 1) := by
  exact int_mul_pos (by omega) (by omega)
