-- Prove2me | Theorems.hex_20.hex_c4.Thm_QECCertificates_wtRec_eq_zero_iff
-- name    : QECCertificates.wtRec_eq_zero_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T11:49:50.059134+00:00
-- url     : https://prove2.me/theorems/20c453b3-8600-48d5-819b-c3765dc827fd
-- title:
--   QECCertificates: wt Rec eq zero iff
-- statement:
--   The QECCertificates construction uses the wt Rec eq zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/QECCertificates/GF2/WeightEnum.lean#L147-L167
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/QECCertificates/GF2/WeightEnum.lean#L147-L167

module
public import Definitions.hex_15.hex_05.Def_LeanPool_QECCertificates_GF2_Basic
public import Definitions.hex_aa.hex_6e.Def_LeanPool_QECCertificates_GF2_WeightEnum
set_option autoImplicit true
@[expose] public section
public section
open QECCertificates
open scoped BigOperators
variable {n : ℕ}

theorem QECCertificates.wtRec_eq_zero_iff (v : Vec n) : wtRec n v = 0 ↔ v = 0 := by sorry
