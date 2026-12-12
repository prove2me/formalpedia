-- Prove2me | solution 1 for DegenerateFlexibleColoring.T12_universal_Gd_color_deficit_arithmetic
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:49:11.658102+00:00
-- url     : https://prove2.me/submissions/98503597-3a52-4bbf-89d9-e6f856ff0ef1

import Definitions.hex_27.hex_d0.Def_DegenerateFlexibleColoringCert_90NT7R

open DegenerateFlexibleColoring

theorem solution (d : Nat) (hd : 2 ≤ d) :
    (d + 1) - 2 < d ∧
    (d + 1) - 2 = d - 1 ∧
    (d - 1) + 1 = d ∧
    (d + 1) - d = 1 ∧
    d < d + 1 := by
  omega
