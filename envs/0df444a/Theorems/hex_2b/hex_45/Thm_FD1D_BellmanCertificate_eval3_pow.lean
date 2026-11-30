-- Prove2me | Theorems.hex_2b.hex_45.Thm_FD1D_BellmanCertificate_eval3_pow
-- name    : FD1D.BellmanCertificate.eval3_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:07:43.796289+00:00
-- url     : https://prove2.me/theorems/2b45cdec-2d2e-4a4f-978c-f06e875a45a7
-- title:
--   Bellman Certificate: eval3 pow
-- statement:
--   The Bellman Certificate construction uses the eval3 pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L297-L305
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L297-L305

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate

theorem FD1D.BellmanCertificate.eval3_pow (p : Poly3) (u v z : ℝ) (n : ℕ) :
    eval3 (p ^ n) u v z = eval3 p u v z ^ n := by sorry
