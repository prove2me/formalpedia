-- Prove2me | solution 2 for FD1D.BellmanCertificate.chartPlus_check
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T00:46:51.777543+00:00
-- url     : https://prove2.me/submissions/f9586304-70f6-4da5-b878-10622b995216

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem solution : allNonnegative3 chartPlus = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
