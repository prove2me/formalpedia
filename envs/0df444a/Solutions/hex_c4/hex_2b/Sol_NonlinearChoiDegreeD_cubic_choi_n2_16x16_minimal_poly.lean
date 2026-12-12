-- Prove2me | solution 1 for NonlinearChoiDegreeD.cubic_choi_n2_16x16_minimal_poly
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:19:00.08111+00:00
-- url     : https://prove2.me/submissions/bf165229-3895-4701-b70d-3cb19294d98c

import Definitions.hex_64.hex_cb.Def_NonlinearChoiDegreeD_88JV9H

open NonlinearChoiDegreeD

theorem solution :
    let P1 := mat16Mul cubicC3N2 (mat16Shift cubicC3N2 (-8))
    let P2 := mat16Mul (mat16Shift cubicC3N2 1) (mat16Shift cubicC3N2 3)
    ∀ r c : Fin 16, mat16Mul P1 P2 r c = 0 := by
  decide
