-- Prove2me | solution 3 for FD1D.BellmanCertificate.chartPlus_check
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:12:30.249103+00:00
-- url     : https://prove2.me/submissions/b4b8a883-e5e2-4553-86f0-885c47c71e2f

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
theorem solution : allNonnegative3 chartPlus = true := by
  first | rfl | decide
