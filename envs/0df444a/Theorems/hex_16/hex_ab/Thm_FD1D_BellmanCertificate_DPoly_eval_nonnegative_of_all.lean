-- Prove2me | Theorems.hex_16.hex_ab.Thm_FD1D_BellmanCertificate_DPoly_eval_nonnegative_of_all
-- name    : FD1D.BellmanCertificate.DPoly.eval_nonnegative_of_all
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:40:53.810302+00:00
-- url     : https://prove2.me/theorems/16abef0f-b6fa-4d11-9b19-3fe49fea41a6
-- title:
--   DPoly: eval nonnegative of all
-- statement:
--   The DPoly construction uses the eval nonnegative of all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L522-L537
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L522-L537

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate

theorem FD1D.BellmanCertificate.DPoly.eval_nonnegative_of_all
    {R : Type} (good : R → Bool) (f : R → ℝ)
    (hgood : ∀ a, good a = true → 0 ≤ f a)
    {x : ℝ} (hx : 0 ≤ x) (p : DPoly R)
    (hp : p.coeffs.all good = true) :
    0 ≤ DPoly.eval f x p := by sorry
