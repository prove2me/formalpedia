-- Prove2me | solution 2 for FD1D.BellmanCertificate.chartTwo_check
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:49.059325+00:00
-- url     : https://prove2.me/submissions/0d0b8036-675e-480e-9527-05a4fef522e5

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem solution : allNonnegative3 chartTwo = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
