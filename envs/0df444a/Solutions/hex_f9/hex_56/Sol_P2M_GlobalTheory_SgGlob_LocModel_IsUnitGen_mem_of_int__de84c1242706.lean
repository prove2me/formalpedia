-- Prove2me | solution 1 for P2M_GlobalTheory_SgGlob_LocModel_IsUnitGen_mem_of_int__de84c1242706
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:15:12.109705+00:00
-- url     : https://prove2.me/submissions/8a1c45f1-ee32-437a-9b15-ca85ae603fb3

import Mathlib
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Definitions.hex_26.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIrreducible
import Definitions.hex_03.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NegOneNormFromCmFieldFiniteAdeles
import Definitions.hex_e8.hex_21.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsHaarSplit
import Theorems.hex_b6.hex_1a.Thm_GlobalTheory_SgGlob_LocModel_mem_of_int
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel IsDedekindDomain NumberField Formalism.MainNotions.S.Loc MeasureTheory
open GlobalTheory GlobalTheory.SgGlob GlobalTheory.SgGlob.LocModel
variable {K B : Type} [Field K] [ValuativeRel K] [CommRing B] [Algebra K B]
open GlobalTheory.SgGlob.LocModel.IsUnitGen
variable {cj : B ≃ₐ[K] B} {θ : B} {t n : K} (h : IsUnitGen cj θ t n)
include h
namespace GlobalTheory.SgGlob.LocModel.IsUnitGen
theorem _root_.solution {a : K} (ha : IsIntegral 𝒪[K] (algebraMap K B a)) : a ∈ 𝒪[K] :=
  mem_of_int ((isIntegral_algebraMap_iff h.inj).1 ha)
end GlobalTheory.SgGlob.LocModel.IsUnitGen
