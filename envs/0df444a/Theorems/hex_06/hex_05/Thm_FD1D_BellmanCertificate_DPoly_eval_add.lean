-- Prove2me | Theorems.hex_06.hex_05.Thm_FD1D_BellmanCertificate_DPoly_eval_add
-- name    : FD1D.BellmanCertificate.DPoly.eval_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:39:22.905883+00:00
-- url     : https://prove2.me/theorems/06058f64-09be-4289-a9eb-5971ab52b4a3
-- title:
--   DPoly: eval add
-- statement:
--   The DPoly construction uses the eval add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L152-L157
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L152-L157

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate
open FD1D.BellmanCertificate.DPoly

theorem FD1D.BellmanCertificate.DPoly.eval_add [Zero R] [Add R] [CommRing S]
    (f : R → S) (hf0 : f 0 = 0)
    (hfadd : ∀ a b, f (a + b) = f a + f b)
    (x : S) (p q : DPoly R) :
    eval f x (add p q) = eval f x p + eval f x q := by sorry
