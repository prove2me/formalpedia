-- Prove2me | Theorems.hex_23.hex_db.Thm_FD1D_BellmanCertificate_DPoly_eval_neg
-- name    : FD1D.BellmanCertificate.DPoly.eval_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:40:26.935459+00:00
-- url     : https://prove2.me/theorems/23db0f43-7615-4e5e-be72-74ad5f4b301a
-- title:
--   DPoly: eval neg
-- statement:
--   The DPoly construction uses the eval neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L159-L163
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L159-L163

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate
open FD1D.BellmanCertificate.DPoly

theorem FD1D.BellmanCertificate.DPoly.eval_neg [Neg R] [CommRing S]
    (f : R → S) (hfneg : ∀ a, f (-a) = -f a)
    (x : S) (p : DPoly R) :
    eval f x (neg p) = -eval f x p := by sorry
