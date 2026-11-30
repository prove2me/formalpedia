-- Prove2me | solution 1 for FD1D.BellmanCertificate.eval3_four
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:14:07.244875+00:00
-- url     : https://prove2.me/submissions/a9adb752-9451-4513-87bb-b0738bcaa170

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate

set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate
namespace FD1D.BellmanCertificate
theorem _root_.solution (u v z : ℝ) :
    eval3 (4 : Poly3) u v z = 4 := by
  change
    eval3 (DPoly.const (DPoly.const (DPoly.const (4 : ℤ)))) u v z = 4
  norm_num [eval3, eval2, eval1, DPoly.eval, DPoly.const,
    DPoly.evalCoeffs]
end FD1D.BellmanCertificate
