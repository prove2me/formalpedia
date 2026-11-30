-- Prove2me | Theorems.hex_33.hex_f2.Thm_GlobalTheory_CxCoh_AlgDict_singleComplex_mem_cocyclesTwo_iff_algebraFunctor
-- name    : GlobalTheory.CxCoh.AlgDict.singleComplex_mem_cocyclesTwo_iff_algebraFunctor
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:27:11.747326+00:00
-- url     : https://prove2.me/theorems/33f27038-3903-4cd4-89a1-e3c08379a92f
-- title:
--   Alg Dict: single Complex mem cocycles Two iff algebra Functor
-- statement:
--   The Alg Dict construction uses the single Complex mem cocycles Two iff algebra Functor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgebraCoefficientsRestrictionBijective.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgebraCoefficientsRestrictionBijective.lean#L27-L31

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

theorem GlobalTheory.CxCoh.AlgDict.singleComplex_mem_cocyclesTwo_iff_algebraFunctor (c : (Cx.single (Coef.ofAlg F)).T2) :
    c ∈ (Cx.single (Coef.ofAlg F)).Z2 ↔ c.1 ∈ Z2 F := by sorry
