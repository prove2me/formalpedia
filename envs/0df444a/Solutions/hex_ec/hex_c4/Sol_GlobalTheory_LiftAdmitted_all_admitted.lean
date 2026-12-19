-- Prove2me | solution 1 for GlobalTheory.LiftAdmitted.all_admitted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T08:06:41.107153+00:00
-- url     : https://prove2.me/submissions/d00618bc-9f91-482d-8e03-28b03155c589

import Mathlib
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_2c.hex_aa.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_LocalInputFourteenOfLocal
import Definitions.hex_8e.hex_8f.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExtensionInvariantClause
import Definitions.hex_3b.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeLaterClausesHoldStatement
import Definitions.hex_f5.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaOperatorSemisimpleOfConclusionsStatement
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictionCorestrictionH1fStatement
import Definitions.hex_11.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JumpsExactAdm
import Definitions.hex_ef.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HerrPartAEveryRecord
import Definitions.hex_8d.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SmulCocycle
import Definitions.hex_1b.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineInequalityDcrisFiniteConcreteRings
import Definitions.hex_83.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftingTheoremWachModuleLemmaHypothesesAdmitted
import Theorems.hex_fc.hex_69.Thm_Bridge_TateSpanAlt_main
import Theorems.hex_9f.hex_0b.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_main
import Theorems.hex_6c.hex_75.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_main
import Theorems.hex_00.hex_47.Thm_Formalism_KernelCokernelLengths_KernelCokernelEqualityLemmas_main
import Theorems.hex_b8.hex_9b.Thm_Formalism_KernelCokernelLengths_KernelCokernelLemmas_main
import Theorems.hex_d5.hex_eb.Thm_Formalism_KernelCokernelLengths_LengthSplittingLemmas_main
import Theorems.hex_4a.hex_c5.Thm_Formalism_LIFT_CocyclePolynomialSubmodules_main
import Theorems.hex_23.hex_ab.Thm_Formalism_MainNotions_N_class_map_naturality_of_herr
import Theorems.hex_eb.hex_10.Thm_Formalism_MainNotions_UnusedSlot35_extension_clause
import Theorems.hex_56.hex_a2.Thm_Formalism_MainNotions_UnusedSlot35_extension_invariant_clause
import Theorems.hex_c2.hex_07.Thm_Formalism_TruncatedSeriesCounting_TruncatedSeriesCountingBounds_ClusterCuts_main
import Theorems.hex_62.hex_d7.Thm_GlobalTheory_ArtinSchreierWitt_main
import Theorems.hex_b9.hex_9b.Thm_GlobalTheory_Cyc_FontW_main
import Theorems.hex_c2.hex_80.Thm_GlobalTheory_Cyc_IoMap_main
import Theorems.hex_3b.hex_8c.Thm_GlobalTheory_Cyc_TraceTilt_main
import Theorems.hex_60.hex_68.Thm_GlobalTheory_Cyc_UnitGen_main
import Theorems.hex_11.hex_1a.Thm_GlobalTheory_DiscEval_main
import Theorems.hex_ee.hex_b9.Thm_GlobalTheory_ExpansionsOdd_main
import Theorems.hex_bf.hex_f5.Thm_GlobalTheory_HWL_Cmp_PerMap_main
import Theorems.hex_8f.hex_c3.Thm_GlobalTheory_HWL_IoComm_main
import Theorems.hex_6f.hex_90.Thm_GlobalTheory_HWL_IoLayer_main
import Theorems.hex_33.hex_c0.Thm_GlobalTheory_HWL_TensorWitt_main
import Theorems.hex_da.hex_84.Thm_GlobalTheory_HerrExtUnit_main
import Theorems.hex_ec.hex_be.Thm_GlobalTheory_HerrFull_herr_part_a_every_record
import Theorems.hex_90.hex_51.Thm_GlobalTheory_HlCoc_main
import Theorems.hex_ff.hex_f6.Thm_GlobalTheory_IsolatedTheoremThree_main
import Theorems.hex_d0.hex_63.Thm_GlobalTheory_LevelClauseOdd_main
import Theorems.hex_03.hex_2c.Thm_GlobalTheory_MemLoc_SecUniq_main
import Theorems.hex_03.hex_88.Thm_GlobalTheory_NL_CocycleInj_main
import Theorems.hex_22.hex_db.Thm_GlobalTheory_NL_DenomStep_main
import Theorems.hex_d1.hex_78.Thm_GlobalTheory_NL_ExtClassKs_main
import Theorems.hex_59.hex_25.Thm_GlobalTheory_NL_FrobDenom_main
import Theorems.hex_cd.hex_cf.Thm_GlobalTheory_NL_FrobeniusMatrixUniqueness_main
import Theorems.hex_7b.hex_2b.Thm_GlobalTheory_NL_IntComplex_main
import Theorems.hex_dd.hex_bc.Thm_GlobalTheory_NL_InvX_main
import Theorems.hex_b7.hex_40.Thm_GlobalTheory_NL_IoXQ_main
import Theorems.hex_dd.hex_81.Thm_GlobalTheory_NL_NygaardExtension_main
import Theorems.hex_f9.hex_df.Thm_GlobalTheory_NL_PhiFlat_main
import Theorems.hex_5d.hex_bc.Thm_GlobalTheory_NL_PhiSpanKer_main
import Theorems.hex_37.hex_e3.Thm_GlobalTheory_NL_PoleCrys_main
import Theorems.hex_cb.hex_73.Thm_GlobalTheory_NL_SandJumps_main
import Theorems.hex_d9.hex_05.Thm_GlobalTheory_NL_TransitionThirdCase_main
import Theorems.hex_c5.hex_f3.Thm_GlobalTheory_NL_XNTransfer_main
import Theorems.hex_bf.hex_3d.Thm_GlobalTheory_NormPowSubOne_main
import Theorems.hex_b7.hex_88.Thm_GlobalTheory_PadicComplexHost_main
import Theorems.hex_d4.hex_d2.Thm_GlobalTheory_Per_AinfComplete_main
import Theorems.hex_73.hex_53.Thm_GlobalTheory_Per_FontaineBound_fontaineLe_of_tied
import Theorems.hex_7b.hex_ed.Thm_GlobalTheory_PermutationExistence_main
import Theorems.hex_b5.hex_84.Thm_GlobalTheory_PowerScalarMembership_main
import Theorems.hex_f1.hex_b5.Thm_GlobalTheory_ProofStatement_main
import Theorems.hex_75.hex_f6.Thm_GlobalTheory_SimpStatement_main
import Theorems.hex_6d.hex_df.Thm_GlobalTheory_SpanQuotientTensor_main
import Theorems.hex_0c.hex_90.Thm_GlobalTheory_T_gamma_operator_semisimple_of_conclusions
import Theorems.hex_3e.hex_5c.Thm_GlobalTheory_T_restriction_corestriction_H1f
import Theorems.hex_69.hex_68.Thm_GlobalTheory_T_wachLattice_laterClauses_hold
import Theorems.hex_1e.hex_da.Thm_GlobalTheory_UltrametricPowerBound_main
import Theorems.hex_e6.hex_ac.Thm_GlobalTheory_WeakClosed_SmallW_main
import Theorems.hex_d9.hex_56.Thm_GlobalTheory_WeakClosed_TiltUnif_main
import Theorems.hex_6a.hex_22.Thm_GlobalTheory_WittTensorFixed_main
import Theorems.hex_f7.hex_8d.Thm_GlobalTheory_jumps_exact_adm
import Theorems.hex_50.hex_8c.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_main
import Theorems.hex_67.hex_26.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory GlobalTheory.LiftAdmitted
namespace GlobalTheory.LiftAdmitted
theorem _root_.solution : ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F),
    LiftingTheory.admitted D HW F Cm ∧ CrystallineLiftingBounds.admitted D HW F Cm := by
  intro D HW F Cm
  have hN : Formalism.MainNotions.DeltaInvariantLattices.DeltaInvariantNormBound D HW F Cm := GlobalTheory.T.wachLattice_laterClauses_hold D HW F Cm
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, c2, a, b, c, d, l3, -⟩ := hN
  have hU : HerrComplexNaturality.HerrExtensionUpToUnit D HW F := GlobalTheory.HerrExtUnit.main D HW F
  have h17 : LiftingTheory.adm17 D HW F := Formalism.MainNotions.UnusedSlot35.extension_clause D HW F ⟨p1, p8, hU⟩
  have h18 : LiftingTheory.adm18 D HW F := Formalism.MainNotions.UnusedSlot35.extension_invariant_clause D HW F ⟨p1, p8, p9, a, hU⟩
  have h19 : LiftingTheory.adm19 D HW F := GlobalTheory.T.gamma_operator_semisimple_of_conclusions D HW F Cm (GlobalTheory.T.wachLattice_laterClauses_hold D HW F Cm)
  have h20 : LiftingTheory.adm20 D HW F := GlobalTheory.T.restriction_corestriction_H1f D HW F
  have h21 : LiftingTheory.adm21 D HW F := class_map_naturality_of_herr D HW F (GlobalTheory.HerrFull.herr_part_a_every_record D HW F)
  have h22 : LiftingTheory.adm22 D HW F := fun l _ K LL =>
    (GlobalTheory.Per.FontaineBound.fontaineLe_of_tied l (D.loc l) (D.locA l) (D.locT l) K LL).1
  have h23 := GlobalTheory.jumps_exact_adm D HW F
  have hA : LiftingTheory.admitted D HW F Cm :=
    ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, c2, a, b, c, d, l3, h17, h18, h19, h20, h21, h22, h23.2⟩
  refine ⟨hA, ?_⟩
  exact ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, c2, a, b, c, d, l3, h17, h18, h19, h20, h21, h22, h23.1⟩
end GlobalTheory.LiftAdmitted
