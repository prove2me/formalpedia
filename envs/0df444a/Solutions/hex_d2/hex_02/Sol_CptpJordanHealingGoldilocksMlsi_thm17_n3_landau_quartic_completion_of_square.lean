-- Prove2me | solution 1 for CptpJordanHealingGoldilocksMlsi.thm17_n3_landau_quartic_completion_of_square
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:04:14.109801+00:00
-- url     : https://prove2.me/submissions/de423654-95ff-4b19-801b-d5e710247fb1

import Definitions.hex_64.hex_e3.Def_CptpJordanHealingGoldilocksMlsi_9P1ADE

open CptpJordanHealingGoldilocksMlsi

theorem solution (e q a b : Int) :
    4 * e * (a * a * e - a * b * e + a * b * q - 2 * b * b * e + 2 * b * b * q)
      = (2 * a * e + b * (q - e)) * (2 * a * e + b * (q - e))
        - b * b * (e - q) * (9 * e - q) := by
  grind
