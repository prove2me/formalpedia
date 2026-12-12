-- Prove2me | solution 2 for ChiralCurvatureRectification.poly_hfac
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:36:45.763455+00:00
-- url     : https://prove2.me/submissions/e06bc55e-d56a-4859-b2af-6cb0c593924c

import Definitions.hex_ef.hex_57.Def_ChiralCurvatureRectification_8BF9FQ

open ChiralCurvatureRectification ChiralCurvatureRectification.ZOmega ZOmega

theorem solution (N D : Int) :
    2 * (N + D) ^ 3 - 27 * N ^ 2 * D =
    (D - 2 * N) * (-N * N + 10 * N * D + 2 * D * D) := by grind
