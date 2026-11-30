-- Prove2me | solution 1 for FD1D.BellmanCertificate.chartPlus_check
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:00:02.147781+00:00
-- url     : https://prove2.me/submissions/3ad4c60d-f05f-45b2-9349-028295825f85

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate

set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace FD1D.BellmanCertificate
theorem _root_.solution : allNonnegative3 chartPlus = true := by
  decide +kernel
end FD1D.BellmanCertificate
