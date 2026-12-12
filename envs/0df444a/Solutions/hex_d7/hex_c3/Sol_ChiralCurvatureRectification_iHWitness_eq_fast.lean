-- Prove2me | solution 1 for ChiralCurvatureRectification.iHWitness_eq_fast
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T10:19:52.966395+00:00
-- url     : https://prove2.me/submissions/6609efb2-002f-4ca4-8c8e-4c5ea7bf7a83

import Mathlib
import Definitions.hex_ef.hex_57.Def_ChiralCurvatureRectification_8BF9FQ

open ChiralCurvatureRectification ChiralCurvatureRectification.ZOmega ZOmega
theorem solution : iHWitness = iHWitnessFast := by
  funext i j
  revert i j
  decide
