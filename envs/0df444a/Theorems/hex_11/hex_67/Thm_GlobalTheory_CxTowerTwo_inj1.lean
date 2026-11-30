-- Prove2me | Theorems.hex_11.hex_67.Thm_GlobalTheory_CxTowerTwo_inj1
-- name    : GlobalTheory.CxTowerTwo.inj1
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:41:17.202797+00:00
-- url     : https://prove2.me/theorems/1167f1c6-b31d-5c74-b87d-2c510c858739
-- title:
--   Cx Tower Two: inj1
-- statement:
--   The Cx Tower Two construction uses the inj1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveRestrictionFourTermComplexOfExhaustion.lean#L44-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveRestrictionFourTermComplexOfExhaustion.lean#L44-L48

import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_1b.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TowerComplexLiftAndExtensionLemmasStatement
import Definitions.hex_61.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveRestrictionFourTermComplexOfExhaustion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory GlobalTheory.CxCoh
open GlobalTheory GlobalTheory.CxTowerTwo
universe u u'
variable {C₁ : Type u} [Category.{0} C₁] {C₂ : Type u'} [Category.{0} C₂]
variable {K : Cx C₁} {K' : Cx C₂} (m : CxMap K K')

theorem GlobalTheory.CxTowerTwo.inj1 (h : Function.Injective m.h1) (x : K.T1) (hx : x ∈ K.Z1) (w : K'.M0.c0)
    (hw : m.p1 x = K'.D0 w) : ∃ v, K.D0 v = x := by sorry
