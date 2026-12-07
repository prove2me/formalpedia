-- Prove2me | Theorems.hex_41.hex_9c.Thm_P2M_GlobalTheory_DepthZeroSer_serFix_of_locS__b2498fd2be7c
-- name    : P2M_GlobalTheory_DepthZeroSer_serFix_of_locS__b2498fd2be7c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:25:05.617215+00:00
-- url     : https://prove2.me/theorems/419cd3aa-e3fb-5e36-9430-096201c2a60d
-- title:
--   P2 M Global Theory Depth Zero Ser ser Fix of loc S  b2498fd2be7c: P2 M Global Theory Depth Zero Ser ser Fix of loc S  b2498fd2be7c
-- statement:
--   The P2 M Global Theory Depth Zero Ser ser Fix of loc S  b2498fd2be7c construction uses the P2 M Global Theory Depth Zero Ser ser Fix of loc S  b2498fd2be7c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DepthZeroIdentityFiniteTypeOfTypePrimeComponent.lean#L138-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DepthZeroIdentityFiniteTypeOfTypePrimeComponent.lean#L138-L147

import Definitions.hex_a0.hex_52.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SerFixOne
import Definitions.hex_59.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasLabelOfIsCuspOf
import Definitions.hex_9a.hex_61.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroInertia_36e5d1c092e6294f
import Definitions.hex_73.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsComp
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_87.hex_b5.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_TypesDefs
import Definitions.hex_81.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryFiniteAdelesSplitPlaceDecompositionStatement
import Definitions.hex_26.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CmSplitPlaceEqOfPrimeEqStatement
import Definitions.hex_2a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ValuationLtOneIffNormLtOnePadicCmCompletionStatement
import Definitions.hex_59.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsPadicLiftMulPrincipalCongruenceOfReductionStatement
import Definitions.hex_01.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PrincipalCongruenceMapCompletionSubOneValuedLtStatement
import Definitions.hex_47.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIndependentSubfamilySameISupStatement
import Definitions.hex_e0.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteTypeEqISupSplitTrivialTranslatesLocalStatement
import Definitions.hex_92.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitTrivialTranslateLocalComponentDisjointOrLeStatement
import Definitions.hex_3e.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DepthZeroIdentityFiniteTypeOfTypePrimeComponent
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.TypeRec GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.SerSys Formalism.MainNotions.ArithmeticCylinders
attribute [local instance] GlobalTheory.TypeRec.factG GlobalTheory.LabPin.instCM
noncomputable section
open GlobalTheory.LabPin
open GlobalTheory GlobalTheory.DepthZeroSer
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

theorem P2M_GlobalTheory_DepthZeroSer_serFix_of_locS__b2498fd2be7c {L : Type} [Field L] [NumberField L] [IsCMField L] {n g : ℕ} [Fact g.Prime]
    (π : NG.FinTyp L n) (s : SplitPlace L) {w : HeightOneSpectrum (𝓞 L)} (h : s.w = w)
    (τ : GlobalTheory.SmGL.IrrRep (GL (Fin n) (w.adicCompletion L)))
    (j : ℚ_[g] ≃+* w.adicCompletion L) (hj : Continuous j) (a : MonoidAlgebra ℂ (GL (Fin n) (ZMod g)))
    (hloc : GlobalTheory.HeightCounting.IsLocS π.S s (h ▸ τ))
    (ha : ∀ y ∈ GlobalTheory.GLp.fixK1 (τ.ρ.comp (Matrix.GeneralLinearGroup.map j.toRingHom)),
      GlobalTheory.GLp.actK (τ.ρ.comp (Matrix.GeneralLinearGroup.map j.toRingHom)) a y = y) :
    SerFix π s a := by sorry

alias «GlobalTheory».«DepthZeroSer».«serFix_of_locS'» := P2M_GlobalTheory_DepthZeroSer_serFix_of_locS__b2498fd2be7c
