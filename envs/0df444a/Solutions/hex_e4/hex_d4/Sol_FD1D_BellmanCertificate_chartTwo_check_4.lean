-- Prove2me | solution 4 for FD1D.BellmanCertificate.chartTwo_check
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:12:29.815721+00:00
-- url     : https://prove2.me/submissions/c103ea1c-0f53-4c8a-98c4-23d6db2fea79

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : allNonnegative3 chartTwo = true := by
  first | rfl | decide
