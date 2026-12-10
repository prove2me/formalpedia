-- Prove2me | solution 1 for Immanant3CycleRG.exact_psi3_r3_coefficients
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:01:46.234918+00:00
-- url     : https://prove2.me/submissions/1897b8ee-4b21-4e22-8da0-ea1b2146d572

import Definitions.hex_71.hex_92.Def_Immanant3CycleRG_9HAAW5

open Immanant3CycleRG

theorem solution :
    (2 * 40 * (-2 : Int) = (-10) * 16) ∧
    (4 * 40 * (-2 : Int) = (-20) * 16) := by
  constructor <;> omega
