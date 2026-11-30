-- Prove2me | solution 1 for FD1D.BellmanCertificate.DPoly.evalCoeffs_cons
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:45:19.954427+00:00
-- url     : https://prove2.me/submissions/29fd0903-103c-43c7-b8a9-4f1073365f1b

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate

set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate
open FD1D.BellmanCertificate.DPoly
namespace FD1D.BellmanCertificate.DPoly
theorem _root_.solution [Zero S] [Add S] [Mul S]
    (f : R → S) (x : S) (a : R) (p : List R) :
    evalCoeffs f x (a :: p) = f a + x * evalCoeffs f x p := rfl
end FD1D.BellmanCertificate.DPoly
