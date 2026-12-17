-- Prove2me | Theorems.hex_27.hex_7e.Thm_GlobalTheory_SiegExtend_exists_lev
-- name    : GlobalTheory.SiegExtend.exists_lev
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:14:59.119734+00:00
-- url     : https://prove2.me/theorems/277e10b9-6207-550f-8292-e44ffe4aa240
-- title:
--   Sieg Extend: exists lev
-- statement:
--   The Sieg Extend construction uses the exists lev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPrincipalSiegelObjectExtensionAbelianLocus.lean#L152-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPrincipalSiegelObjectExtensionAbelianLocus.lean#L152-L178

import Mathlib
import Definitions.hex_40.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMumfordFamOfSubsingleton
import Definitions.hex_5e.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsThetaCompact
import Definitions.hex_f5.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPullbackIdCompCancel
import Definitions.hex_aa.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelAmpleOfGenericFibreNormalLocalDomainStatement
import Definitions.hex_1e.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NondegeneratePairingOfGenericFibreStatement
import Definitions.hex_90.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelBasisEveryGeometricPointLocalRingStatement
import Definitions.hex_8f.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutatorPairingDeterminedAtGenericPointStatement
import Definitions.hex_12.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsGrpPullbackOfCommute
import Definitions.hex_33.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RegularLocalRingNormalDomain
import Definitions.hex_5a.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDescendsFromGenericFibre
import Definitions.hex_10.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabelExtends
import Definitions.hex_62.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilIsDiagRoot
import Definitions.hex_2a.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmEndomorphismPlaceIntegral
import Definitions.hex_0e.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolarisedExtensionFinite
import Definitions.hex_c1.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelObjectPullbackExistsAndPrincipal
import Definitions.hex_b1.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsQProjOverOfIsIso
import Definitions.hex_c3.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsRegularLocalRingOfFlatOfMapEqMaximalIdeal
import Definitions.hex_e4.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianTorsionFiniteAndMulNSurjective
import Definitions.hex_01.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSpecialisationWithThetaPoint
import Definitions.hex_42.hex_c5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrystallinePull2SumCup_58eb8b9f79a66057
import Definitions.hex_e1.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionTranslatesCoverSemiAbelian
import Definitions.hex_ad.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrincipalSiegelObjectExtensionAbelianLocus
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_c2.hex_28.Thm_GlobalTheory_IntegralGt_exists_lev
import Theorems.hex_0f.hex_e3.Thm_P2M_ReciprocityTheory_AnForm_M_FinHolAtlas_HoloOn_add__d08c6f9f8521
import Theorems.hex_78.hex_d4.Thm_P2M_ReciprocityTheory_AnForm_M_FinHolAtlas_SmoothOn_add__cc2e4aa96313
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.Poinc
open ReciprocityTheory.AnForm.R
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.SiegExtend
open GlobalTheory.CechPic
variable {O K : Type} [CommRing O] [IsDomain O] [Field K] [Algebra O K] [IsFractionRing O K]
variable {A : Over (Sp O)} [GrpObj A] {A' : Over (Sp K)} [GrpObj A'] {ψ : A'.left ⟶ A.left}

theorem GlobalTheory.SiegExtend.exists_lev [IsIntegrallyClosed O] (hA : IsAbelianScheme A) (h : IsGrpPullback A' A (spMap (algebraMap O K)) ψ)
    {g n : ℕ} (hn : n ≠ 0) (lev' : (Fin g ⊕ Fin g → ℤ) → (𝟙_ (Over (Sp K)) ⟶ A'))
    (add' : ∀ a b, lev' (a + b) = lev' a * lev' b) (tors' : ∀ a, lev' a ^ n = 1) :
    ∃ lev : (Fin g ⊕ Fin g → ℤ) → (𝟙_ (Over (Sp O)) ⟶ A), (∀ a b, lev (a + b) = lev a * lev b) ∧
      (∀ a, lev a ^ n = 1) ∧ ∀ a, (lev' a).left ≫ ψ = spMap (algebraMap O K) ≫ (lev a).left := by sorry
