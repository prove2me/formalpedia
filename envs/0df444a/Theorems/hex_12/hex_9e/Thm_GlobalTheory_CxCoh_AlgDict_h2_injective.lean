-- Prove2me | Theorems.hex_12.hex_9e.Thm_GlobalTheory_CxCoh_AlgDict_h2_injective
-- name    : GlobalTheory.CxCoh.AlgDict.h2_injective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:42:14.954835+00:00
-- url     : https://prove2.me/theorems/129eef74-118f-5943-92b2-f92c07e81a36
-- title:
--   Alg Dict: h2 injective
-- statement:
--   The Alg Dict construction uses the h2 injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgebraCoefficientsRestrictionBijective.lean#L74-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgebraCoefficientsRestrictionBijective.lean#L74-L89

import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_70.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraCoefficientsRestrictionBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory.CxCoh GlobalTheory.CatCoh
set_option autoImplicit false
open GlobalTheory GlobalTheory.CxCoh GlobalTheory.CxCoh.AlgDict
universe u
variable {R : Type} [CommRing R] {C : Type u} [Category.{0} C] (F : C ⥤ CommAlgCat.{0} R)
variable {C' : Type u} [Category.{0} C'] (G : C' ⥤ C)

theorem GlobalTheory.CxCoh.AlgDict.h2_injective (hi : Function.Injective (CoefMap.restrict F G).pull2) :
    Function.Injective ((Cx.single (Coef.ofAlg F)).resMap G).h2 := by sorry
