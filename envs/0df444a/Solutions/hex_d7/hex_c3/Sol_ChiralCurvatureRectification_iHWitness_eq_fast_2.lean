-- Prove2me | solution 2 for ChiralCurvatureRectification.iHWitness_eq_fast
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:37:47.515234+00:00
-- url     : https://prove2.me/submissions/c1972c43-2222-43bb-a777-624770f9e544

import Definitions.hex_ef.hex_57.Def_ChiralCurvatureRectification_8BF9FQ

open ChiralCurvatureRectification ChiralCurvatureRectification.ZOmega ZOmega

theorem solution : iHWitness = iHWitnessFast := by
  funext i j
  revert i j
  decide
