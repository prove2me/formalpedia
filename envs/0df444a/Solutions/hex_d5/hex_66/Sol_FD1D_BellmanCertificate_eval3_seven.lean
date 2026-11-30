-- Prove2me | solution 1 for FD1D.BellmanCertificate.eval3_seven
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:14:32.616472+00:00
-- url     : https://prove2.me/submissions/8249a95e-539b-4657-a9ef-d397e7ff115d

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate

set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate
namespace FD1D.BellmanCertificate
theorem _root_.solution (u v z : ℝ) :
    eval3 (7 : Poly3) u v z = 7 := by
  change
    eval3 (DPoly.const (DPoly.const (DPoly.const (7 : ℤ)))) u v z = 7
  norm_num [eval3, eval2, eval1, DPoly.eval, DPoly.const,
    DPoly.evalCoeffs]
end FD1D.BellmanCertificate
