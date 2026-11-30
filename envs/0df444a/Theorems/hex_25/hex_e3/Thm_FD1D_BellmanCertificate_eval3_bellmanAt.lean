-- Prove2me | Theorems.hex_25.hex_e3.Thm_FD1D_BellmanCertificate_eval3_bellmanAt
-- name    : FD1D.BellmanCertificate.eval3_bellmanAt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:40:40.34149+00:00
-- url     : https://prove2.me/theorems/25e3dba8-1498-4491-8b3f-235a5f219a89
-- title:
--   Bellman Certificate: eval3 bellman At
-- statement:
--   The Bellman Certificate construction uses the eval3 bellman At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L468-L472
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L468-L472

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate

theorem FD1D.BellmanCertificate.eval3_bellmanAt (s r v : Poly3) (u₀ v₀ z₀ : ℝ) :
    eval3 (bellmanAt s r v) u₀ v₀ z₀ =
      bellmanRealAt (eval3 s u₀ v₀ z₀)
        (eval3 r u₀ v₀ z₀) (eval3 v u₀ v₀ z₀) := by sorry
