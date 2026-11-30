-- Prove2me | solution 1 for FD1D.BellmanCertificate.DPoly.coeffs_ofNat
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:45:03.280138+00:00
-- url     : https://prove2.me/submissions/26ae9176-c9a9-4bf3-93f0-7aca39714697

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate

set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate
open FD1D.BellmanCertificate.DPoly
namespace FD1D.BellmanCertificate.DPoly
theorem _root_.solution (n : ℕ) [OfNat R (n + 2)] :
    (OfNat.ofNat (n + 2) : DPoly R).coeffs =
      [OfNat.ofNat (n + 2)] := rfl
end FD1D.BellmanCertificate.DPoly
