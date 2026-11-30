-- Prove2me | Theorems.hex_19.hex_4e.Thm_FD1D_BellmanCertificate_DPoly_evalCoeffs_add
-- name    : FD1D.BellmanCertificate.DPoly.evalCoeffs_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:47:26.704878+00:00
-- url     : https://prove2.me/theorems/194ed96e-f9ab-5778-be5e-51b2b498faa1
-- title:
--   DPoly: eval Coeffs add
-- statement:
--   The DPoly construction uses the eval Coeffs add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L89-L104
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L89-L104

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate
open FD1D.BellmanCertificate.DPoly

theorem FD1D.BellmanCertificate.DPoly.evalCoeffs_add [Zero R] [Add R] [CommRing S]
    (f : R → S) (hf0 : f 0 = 0)
    (hfadd : ∀ a b, f (a + b) = f a + f b)
    (x : S) (p q : List R) :
    evalCoeffs f x (addCoeffs p q) =
      evalCoeffs f x p + evalCoeffs f x q := by sorry
