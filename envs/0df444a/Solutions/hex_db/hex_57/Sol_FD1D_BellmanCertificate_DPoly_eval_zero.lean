-- Prove2me | solution 1 for FD1D.BellmanCertificate.DPoly.eval_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:49:22.095001+00:00
-- url     : https://prove2.me/submissions/09bdbdb4-19e6-46bb-b67f-70052241374e

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate

set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate
open FD1D.BellmanCertificate.DPoly
namespace FD1D.BellmanCertificate.DPoly
theorem _root_.solution [Zero R] [CommRing S]
    (f : R → S) (x : S) :
    eval f x (0 : DPoly R) = 0 := rfl
end FD1D.BellmanCertificate.DPoly
