-- Prove2me | Theorems.hex_16.hex_39.Thm_GlobalTheory_CxTowerTwo_h2_mk_eq_zero_iff_exists_d1
-- name    : GlobalTheory.CxTowerTwo.h2_mk_eq_zero_iff_exists_d1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:25:50.785587+00:00
-- url     : https://prove2.me/theorems/16395e7b-f71f-5ace-a55c-ceb473dd9050
-- title:
--   Cx Tower Two: h2 mk eq zero iff exists d1
-- statement:
--   The Cx Tower Two construction uses the h2 mk eq zero iff exists d1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveRestrictionFourTermComplexOfExhaustion.lean#L41-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveRestrictionFourTermComplexOfExhaustion.lean#L41-L42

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

theorem GlobalTheory.CxTowerTwo.h2_mk_eq_zero_iff_exists_d1 {K : Cx C₁} (c : K.Z2) : (QuotientAddGroup.mk c : K.H2) = 0 ↔ ∃ w, K.D1 w = c := by sorry
