-- Prove2me | Theorems.hex_39.hex_dc.Thm_HatAffineFullTheorem_no_extends_of_affineRealizes
-- name    : HatAffineFullTheorem.no_extends_of_affineRealizes
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-25T09:13:34.099884+00:00
-- url     : https://prove2.me/theorems/39dc4798-9f5c-5b55-b620-df7b4538cf3c
-- title:
--   Hat Affine Full Theorem: no extends of affine Realizes
-- statement:
--   The Hat Affine Full Theorem construction uses the no extends of affine Realizes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/insammael/one-sided-affine-hat-guessing/blob/991721669233b41666e6f56b1471e58eb63d719e/HatAffineFullTheorem/GeneralNoGo.lean#L60-L86
-- source:
--   https://github.com/insammael/one-sided-affine-hat-guessing/blob/991721669233b41666e6f56b1471e58eb63d719e/HatAffineFullTheorem/GeneralNoGo.lean#L60-L86

import Definitions.hex_84.hex_08.Def_HatAffineFullTheorem_LeadingClassification
import Definitions.hex_0c.hex_c2.Def_HatAffineOffsets_TypeI
import Definitions.hex_87.hex_c8.Def_HatAffineOffsets_TypeII
import Definitions.hex_94.hex_4e.Def_HatAffineFullTheorem_GeneralNoGo
set_option autoImplicit true
open scoped BigOperators
open HatAffineFullTheorem
universe u
attribute [local instance] HatAffineFullTheorem._p2m_local_instance_f43eda1e4a_11

theorem HatAffineFullTheorem.no_extends_of_affineRealizes
    {K : Type u} [Field K] [Fintype K] {m : Nat}
    (hm : 1 ≤ m) (hq : 4 ≤ Fintype.card K)
    (A : Fin (Fintype.card K - 1) → Fin m → K)
    (b : Fin (Fintype.card K - 1) → K)
    (F :
      (Fin m → K) →
      Fin (Fintype.card K - 1) → K)
    (hrealize : HatAffineConstantRows.AffineRealizes A b F) :
    ¬ HatAffineGeneral.Extends F := by sorry
