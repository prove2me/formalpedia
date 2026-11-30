-- Prove2me | Theorems.hex_2e.hex_01.Thm_FD1D_BellmanCertificate_eval3_neg
-- name    : FD1D.BellmanCertificate.eval3_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:06:55.576911+00:00
-- url     : https://prove2.me/theorems/2e01d663-8b94-5cef-a45a-0b8c7e719442
-- title:
--   Bellman Certificate: eval3 neg
-- statement:
--   The Bellman Certificate construction uses the eval3 neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L282-L286
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L282-L286

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate

theorem FD1D.BellmanCertificate.eval3_neg (p : Poly3) (u v z : ℝ) :
    eval3 (-p) u v z = -eval3 p u v z := by sorry
