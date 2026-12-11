-- Prove2me | solution 1 for MimoFirCalibration.qEq_refl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T20:55:37.473155+00:00
-- url     : https://prove2.me/submissions/16924cec-06d0-4bc2-8bec-2b5daf22669a

import Definitions.hex_8e.hex_49.Def_MimoFirCalibration_82XVWG

open MimoFirCalibration

theorem solution (a : Q) : qEq a a := by
  unfold qEq
  rfl
