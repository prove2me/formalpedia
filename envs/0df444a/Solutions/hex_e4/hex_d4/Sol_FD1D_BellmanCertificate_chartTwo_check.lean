-- Prove2me | solution 1 for FD1D.BellmanCertificate.chartTwo_check
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:00:31.624104+00:00
-- url     : https://prove2.me/submissions/602c841b-deb0-4f70-9ede-a2d74c1f07f0

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate

set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace FD1D.BellmanCertificate
theorem _root_.solution : allNonnegative3 chartTwo = true := by
  decide +kernel
end FD1D.BellmanCertificate
