-- Prove2me | solution 2 for Immanant3CycleRG.exact_psi3_r3_coefficients
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:03:03.232285+00:00
-- url     : https://prove2.me/submissions/8fa035a7-9c83-4d09-830c-f3e34d640f8d

import Definitions.hex_71.hex_92.Def_Immanant3CycleRG_9HAAW5

open Immanant3CycleRG

theorem solution :
    (2 * 40 * (-2 : Int) = (-10) * 16) ∧
    (4 * 40 * (-2 : Int) = (-20) * 16) := by
  decide
