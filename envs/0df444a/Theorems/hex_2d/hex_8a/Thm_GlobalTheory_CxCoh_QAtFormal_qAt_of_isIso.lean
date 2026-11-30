-- Prove2me | Theorems.hex_2d.hex_8a.Thm_GlobalTheory_CxCoh_QAtFormal_qAt_of_isIso
-- name    : GlobalTheory.CxCoh.QAtFormal.qAt_of_isIso
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:40:15.123007+00:00
-- url     : https://prove2.me/theorems/2d8a30dd-0814-54a8-868e-98c836c23772
-- title:
--   QAt Formal: q At of is Iso
-- statement:
--   The QAt Formal construction uses the q At of is Iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FourTermComplexQuasiIsoAtFormalProperties.lean#L78-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FourTermComplexQuasiIsoAtFormalProperties.lean#L78-L79

import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_53.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourTermComplexQuasiIsoAtFormalProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory GlobalTheory.CxCoh
open GlobalTheory GlobalTheory.CxCoh GlobalTheory.CxCoh.QAtFormal
universe u
variable {C : Type u} [Category.{0} C] (K : Cx C)

theorem GlobalTheory.CxCoh.QAtFormal.qAt_of_isIso {T T' : C} (a : T ⟶ T') [IsIso a] : K.QAt a := by sorry
