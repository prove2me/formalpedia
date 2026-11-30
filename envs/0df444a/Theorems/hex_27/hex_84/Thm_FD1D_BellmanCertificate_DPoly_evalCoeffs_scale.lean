-- Prove2me | Theorems.hex_27.hex_84.Thm_FD1D_BellmanCertificate_DPoly_evalCoeffs_scale
-- name    : FD1D.BellmanCertificate.DPoly.evalCoeffs_scale
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:57:39.9894+00:00
-- url     : https://prove2.me/theorems/27844bce-0da5-46df-97b8-d56dedb80db8
-- title:
--   DPoly: eval Coeffs scale
-- statement:
--   The DPoly construction uses the eval Coeffs scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L116-L126
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L116-L126

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate
open FD1D.BellmanCertificate.DPoly

theorem FD1D.BellmanCertificate.DPoly.evalCoeffs_scale [Mul R] [CommRing S]
    (f : R → S)
    (hfmul : ∀ a b, f (a * b) = f a * f b)
    (x : S) (a : R) (p : List R) :
    evalCoeffs f x (p.map (a * ·)) =
      f a * evalCoeffs f x p := by sorry
