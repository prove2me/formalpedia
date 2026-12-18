-- Prove2me | Theorems.hex_16.hex_39.Thm_GlobalTheory_TChart_AbPol_isPPol_of_field
-- name    : GlobalTheory.TChart.AbPol.isPPol_of_field
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T17:45:51.614437+00:00
-- url     : https://prove2.me/theorems/16391bb1-c38e-5c31-a809-20cb2a0c4adc
-- title:
--   Ab Pol: is PPol of field
-- statement:
--   The Ab Pol construction uses the is PPol of field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NondegOfFieldExtension.lean#L129-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NondegOfFieldExtension.lean#L129-L165

import Mathlib
import Definitions.hex_ea.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalRigidOfSurjective
import Definitions.hex_7c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinSt5OfMinSt4
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_5a.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_XMemNonZeroDivisors
import Definitions.hex_bf.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RefinePolarisedMonomialPeriodsMonomialData
import Definitions.hex_03.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelAmpleOfGenericFibreNormalLocalDomain
import Definitions.hex_66.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NondegeneratePairingOfGenericFibre
import Definitions.hex_93.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProperRestrictOfSubsetAbLocus
import Definitions.hex_95.hex_06.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SmoothOfRelativeDimensionOfCharZero
import Definitions.hex_56.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsSquareUnique
import Definitions.hex_c1.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelObjectPullbackExistsAndPrincipal
import Definitions.hex_fe.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RelAmpleOfAmpleGeometricFibresAbelianScheme
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_dd.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_SiegelPullbackTransfer_AdelicGL2ExtOfLocalComponents
import Definitions.hex_53.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NondegOfFieldExtension
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_10.hex_45.Thm_GlobalTheory_AbDual_IsCorrForm_pull
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_bf.hex_ce.Thm_GlobalTheory_SectionCount_PolyHom_sq
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_72.hex_96.Thm_GlobalTheory_ThetaModelGroup_IsLevel_sq
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.Poinc GlobalTheory.SiegJoin GlobalTheory.TChart
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TChart GlobalTheory.TChart.AbPol

theorem GlobalTheory.TChart.AbPol.isPPol_of_field (O K' : Type) [CommRing O] [IsDomain O] [IsNoetherianRing O] [IsIntegrallyClosed O] [Field K']
    (j : O →+* K') (hj : Function.Injective j) (A : Over (Sp O)) [GrpObj A] [IsCommMonObj A] (hA : IsAbelianScheme A)
    (A' : Over (Sp K')) [GrpObj A'] {φ : A'.left ⟶ A.left} {φ₂ : (A' ⊗ A').left ⟶ (A ⊗ A).left}
    (h : IsGrpPullback A' A (spMap j) φ) (sq : IsSquare φ φ₂) {P : LB (A ⊗ A).left} {P' : LB (A' ⊗ A').left}
    (hP : IsBiRig A P) (hP' : P'.IsLB) (e : LBIso P' (P.pull φ₂))
    (ha : RelAmple A' (P'.pull (lift (𝟙 A') (𝟙 A')).left))
    (hn : ∀ (T : Over (Sp K')) (x : T ⟶ A'),
      (∃ t : (P'.pull (lift (snd A' T ≫ x) (fst A' T)).left).Gen, t.IsGen) → x = 1) : IsPPol A P := by sorry
