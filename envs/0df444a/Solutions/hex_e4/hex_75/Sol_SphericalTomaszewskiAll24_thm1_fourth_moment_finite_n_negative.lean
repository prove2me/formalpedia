-- Prove2me | solution 1 for SphericalTomaszewskiAll24.thm1_fourth_moment_finite_n_negative
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:49:43.565786+00:00
-- url     : https://prove2.me/submissions/b7eb93e1-79e8-4269-81ca-89877ce59adf

import Definitions.hex_cc.hex_d6.Def_SphericalTomaszewskiAll24_8BN9RJ

open SphericalTomaszewskiAll24

theorem solution (d : Int) :
    48 * d - 48 * (d + 2) = -96 := by
  omega
