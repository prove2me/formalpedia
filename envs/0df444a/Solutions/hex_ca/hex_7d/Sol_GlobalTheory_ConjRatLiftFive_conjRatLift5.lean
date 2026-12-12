-- Prove2me | solution 1 for GlobalTheory.ConjRatLiftFive.conjRatLift5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T08:51:10.03138+00:00
-- url     : https://prove2.me/submissions/dfcaaaf1-c922-464c-b3d8-4e54ebd9ba94

import Mathlib
import Definitions.hex_c5.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalDegreeUpperC
import Definitions.hex_02.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GalLiftOfOneMap
import Definitions.hex_bb.hex_07.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JEvExistsAndJEvBar
import Definitions.hex_9e.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EvInjOfIsModelsOfTie
import Definitions.hex_09.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefMapNormEquivariantBasisOfFive
import Definitions.hex_95.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIoConjOfFive
import Definitions.hex_c1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateCharactersEmbeddingsOfCharacterisationStatement
import Definitions.hex_e6.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateLiftOfCharacterisationClausesStatement
import Definitions.hex_60.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateLiftUniqueAndBaseDatumStatement
import Definitions.hex_a6.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralShiftPhaseConjReadingsFiveClausesStatement
import Definitions.hex_2b.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugatesOfRationalThetaLiftFromCharacterisatio
import Theorems.hex_3e.hex_88.Thm_GlobalTheory_ConjRatLiftFive_base_lift5
import Theorems.hex_58.hex_ff.Thm_GlobalTheory_ConjRatLiftFive_conjAt_base5
import Theorems.hex_29.hex_b7.Thm_GlobalTheory_ConjRatLiftFive_conjugateRationalLift_at_nonBaseEmbedding
import Theorems.hex_5f.hex_a6.Thm_Formalism_IndefR_FWT_FWTie_evaluates
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_cd.hex_7f.Thm_Formalism_ThetaLiftIndependence_DefiniteClassRepresentatives_exists_reps
import Theorems.hex_36.hex_7a.Thm_GlobalTheory_AdTh_SplitClass_exists_reps
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_b6.hex_07.Thm_GlobalTheory_ConjReading_jEvExists_and_jEvBar
import Theorems.hex_9a.hex_b3.Thm_GlobalTheory_CuspValues_jEvExists_and_jEvBar
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_10.hex_ef.Thm_GlobalTheory_EvalAtUnitVectorFinal_evInj_of_isModels_of_tie
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_3b.hex_12.Thm_GlobalTheory_GalLift_Assembly_exists_reps
import Theorems.hex_09.hex_17.Thm_GlobalTheory_GalLift_labels_overK
import Theorems.hex_64.hex_85.Thm_GlobalTheory_GalLift_overK_iff_good_ofFive
import Theorems.hex_45.hex_8b.Thm_GlobalTheory_GalOne_inj_of_indep
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_42.hex_23.Thm_GlobalTheory_InertDoubleCoset_exists_reps
import Theorems.hex_8a.hex_9c.Thm_GlobalTheory_Ker_VacBase_exists_reps
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_15.hex_62.Thm_GlobalTheory_PhaseRationalDegenerate_IsRat_act
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_f5.hex_22.Thm_GlobalTheory_SW_HeckeId_exists_reps
import Theorems.hex_f3.hex_3f.Thm_GlobalTheory_SW_RecSum_exists_reps
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_d9.hex_4a.Thm_GlobalTheory_SplitPlace_exists_reps
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_94.hex_57.Thm_GlobalTheory_T_centralShift_phase_conjReadings_fiveClauses
import Theorems.hex_c8.hex_bf.Thm_GlobalTheory_ThFr_IsSamePt_symm
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d5.hex_d6.Thm_GlobalTheory_UnRep_ClassFin_exists_reps
import Theorems.hex_0a.hex_b8.Thm_P2M_GlobalTheory_SW_Nbr_Int__symm_b5c59deb8a7e
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR
open Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff SABMap)
open GlobalTheory.SW hiding Level
open scoped TensorProduct InnerProductSpace ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OneMapRef GlobalTheory.WeilParts GlobalTheory.IndefiniteRowSideFullHecke.WeilGramSignature GlobalTheory.GalLift GlobalTheory.GalOne GlobalTheory.GalLift.Assembly
open GlobalTheory GlobalTheory.ConjRatLiftFive
namespace GlobalTheory.ConjRatLiftFive
theorem _root_.solution : GlobalTheory.LowRow.ConjRatLift5 := by
  intro D G _ _ Pl0 T0 A T _ R F κw v₀ O ph hR _ fw hb _ hLU hP i hO
  have hJ' := GlobalTheory.ConjReading.jEvExists_and_jEvBar T R κw v₀ O hR.lev hR.models fw hP
  have hI : EvInj T R v₀ := GlobalTheory.EvalAtUnitVectorFinal.evInj_of_isModels_of_tie T R κw v₀ hR.models fw
  have hE : fw.Evaluates := fw.evaluates hJ'.1
  have hinj : Function.Injective ((R.FW i).j (sg0 D A)) := GlobalTheory.GalOne.inj_of_indep _ (hLU i (sg0 D A)).1
  refine ⟨fun x => ?_, fun gramR c0R c0L hT σ hσ => ?_, fun σ hσ => ⟨(GlobalTheory.GalLift.labels_overK σ).2 hσ, ?_⟩⟩
  · obtain ⟨h, hh⟩ := exists_reps (hP i)
    obtain ⟨act, z, ze, -, -, -, hx⟩ := base_lift5 hR fw i hE hI O ph (hP i) hO h hh
    obtain ⟨n, a, f, -, hy⟩ := hx x
    exact ⟨_, hy, fun y hy' => hinj (Eq.trans hy' (Eq.symm hy))⟩
  · by_cases hs : σ = sg0 D A
    · subst hs
      exact conjAt_base5 hR fw hI i hT hO.2.1.2.2.2.2.1
    · exact conjugateRationalLift_at_nonBaseEmbedding hR fw i hE hI hinj O ph (hP i) hO hT hσ hs
  · exact (GlobalTheory.T.centralShift_phase_conjReadings_fiveClauses).2.2 T R F κw v₀ hR fw i hJ'.1 hJ'.2 hb σ fun hg =>
      hσ ((GlobalTheory.GalLift.overK_iff_good_ofFive T R F κw v₀ hR fw i σ).2 hg)
end GlobalTheory.ConjRatLiftFive
