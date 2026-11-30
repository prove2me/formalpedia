-- Prove2me | Theorems.hex_3c.hex_1d.Thm_FD1D_BellmanCertificate_eval1_zero
-- name    : FD1D.BellmanCertificate.eval1_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:45:04.154416+00:00
-- url     : https://prove2.me/theorems/3c1d7520-a0e6-4efa-8377-8c27040e2345
-- title:
--   Bellman Certificate: eval1 zero
-- statement:
--   The Bellman Certificate construction uses the eval1 zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L202-L202
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L202-L202

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate

theorem FD1D.BellmanCertificate.eval1_zero (z : ℝ) : eval1 0 z = 0 := by sorry

attribute [defeq] FD1D.BellmanCertificate.eval1_zero
