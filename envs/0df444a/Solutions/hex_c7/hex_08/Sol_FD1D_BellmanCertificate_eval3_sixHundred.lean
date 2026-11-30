-- Prove2me | solution 1 for FD1D.BellmanCertificate.eval3_sixHundred
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:20:01.034569+00:00
-- url     : https://prove2.me/submissions/8a399a64-5bab-4a8f-a7a7-9663d8efe231

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate

set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate
namespace FD1D.BellmanCertificate
theorem _root_.solution (u v z : ℝ) :
    eval3 (600 : Poly3) u v z = 600 := by
  change
    eval3 (DPoly.const (DPoly.const (DPoly.const (600 : ℤ)))) u v z = 600
  norm_num [eval3, eval2, eval1, DPoly.eval, DPoly.const,
    DPoly.evalCoeffs]
end FD1D.BellmanCertificate
