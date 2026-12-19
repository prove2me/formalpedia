-- Prove2me | solution 1 for UpperTheory.V.Th.Db.cc_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T16:07:30.806389+00:00
-- url     : https://prove2.me/submissions/e88a4e2c-8ded-4f76-a47a-75d5b4630f03

import Definitions.hex_9d.hex_44.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_EveryPointSatisfiesFrameCondition
import Definitions.hex_22.hex_da.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TheoremsMuLinked_MatrixIrreducibility_IrrOfMatIrr
import Theorems.hex_b5.hex_91.Thm_DensInertW_conj_conj
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_6b.hex_2e.Thm_Formalism_FourierDecayAlt_P_S6x6_conj_conj
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_e0.hex_50.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_CU_conj_conj
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_d4.hex_ce.Thm_Formalism_L2_Pj_conj_conj
import Theorems.hex_1c.hex_d6.Thm_Formalism_L2_SG_Pf_OrthogonalProjections_FP_injective
import Theorems.hex_f2.hex_35.Thm_Formalism_MainNotions_ExistsIdealDenominator_conj_conj
import Theorems.hex_bb.hex_ed.Thm_Formalism_MainNotions_Gaps_LevGap_conj_conj
import Theorems.hex_2e.hex_c4.Thm_Formalism_MainNotions_LatticeVariant_conj_conj
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext
import Theorems.hex_f9.hex_03.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_KAV_conj_conj
import Theorems.hex_ba.hex_b7.Thm_Formalism_MainNotions_UnusedSlot33_CMIdealEquivalence_conj_conj
import Theorems.hex_c4.hex_9d.Thm_Formalism_MainNotions_UnusedSlot33_HK_conj_conj
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_a2.hex_a7.Thm_GlobalTheory_EllipticCM_IsAnalyticIso_ext
import Theorems.hex_8e.hex_b8.Thm_GlobalTheory_FixedPrimeNorm_conj_conj
import Theorems.hex_8f.hex_e2.Thm_GlobalTheory_FlagTan_KSIso_injective
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_8a.hex_34.Thm_GlobalTheory_GalChar_conj_conj
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_8a.hex_97.Thm_GlobalTheory_HomDual_conj_conj
import Theorems.hex_65.hex_45.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TameGeneratorWindow_TameDistinct_injective
import Theorems.hex_90.hex_8b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnitaryHeckeCharacterIdele_conj_conj
import Theorems.hex_08.hex_38.Thm_GlobalTheory_InertSign_conj_conj
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_3a.hex_90.Thm_GlobalTheory_LowTypeDetermined_conj_conj
import Theorems.hex_dc.hex_2c.Thm_GlobalTheory_Mem_Chr_AntiExist_conj_conj
import Theorems.hex_57.hex_9c.Thm_GlobalTheory_Mem_DetClass_conj_conj
import Theorems.hex_13.hex_f1.Thm_GlobalTheory_Mem_EtaExt_conj_conj
import Theorems.hex_e3.hex_f5.Thm_GlobalTheory_Mem_InfGroup_conj_conj
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_c2.hex_eb.Thm_GlobalTheory_NormSum_VacMove_conj_conj
import Theorems.hex_ab.hex_b5.Thm_GlobalTheory_QNorm_IsQuad_conj_conj
import Theorems.hex_1f.hex_71.Thm_GlobalTheory_SeriesTie_Faithful_injective
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_ec.hex_18.Thm_GlobalTheory_ToricFactor_conj_conj
import Theorems.hex_84.hex_10.Thm_GlobalTheory_TraceDualFamily_conj_conj
import Theorems.hex_de.hex_0d.Thm_GlobalTheory_TwistChoice_conj_conj
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_a4.hex_17.Thm_PI_CMT_conj_conj
import Theorems.hex_88.hex_4b.Thm_PI_LocMassTypW_SD_ext
import Theorems.hex_94.hex_d6.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_SD_ext
import Theorems.hex_f3.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_TraceIntegralBasis_conj_conj
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp IsLocalRing UpperTheory.V UpperTheory.V.HV UpperTheory.V.Base
open scoped Matrix
attribute [-instance] UpperTheory.V.Pr.IsCD.toIsDomain UpperTheory.V.Pr.IsCD.toIsDiscreteValuationRing
open UpperTheory UpperTheory.V UpperTheory.V.Th UpperTheory.V.Th.Db
namespace UpperTheory.V.Th.Db
theorem _root_.solution {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] {σ : G F Ω}
    (h : ∃ j : Ω →+* ℂ, ∀ x, j (σ x) = starRingEnd ℂ (j x)) : σ * σ = 1 := by
  obtain ⟨j, hj⟩ := h
  ext x
  apply j.injective
  show j (σ (σ x)) = j x
  rw [hj, hj, Complex.conj_conj]
end UpperTheory.V.Th.Db
