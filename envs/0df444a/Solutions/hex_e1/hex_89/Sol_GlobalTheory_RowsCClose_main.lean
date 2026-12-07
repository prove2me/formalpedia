-- Prove2me | solution 1 for GlobalTheory.RowsCClose.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:02:47.22469+00:00
-- url     : https://prove2.me/submissions/5f931e8e-a2fa-4b0e-8c04-1d049a99ab14

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_aa.hex_46.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodIdempotentFixesOfOnlySeriesOfLabelActs
import Definitions.hex_bb.hex_53.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TameGeneratorResidual
import Definitions.hex_d8.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DownMemRecOfTies
import Definitions.hex_3e.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GoodPartRecursion
import Definitions.hex_b8.hex_88.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LpCharEtaBack
import Definitions.hex_d8.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ImportsBisAlt
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NotMemPlacesOverOfNe
import Definitions.hex_4b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParUpRecOfTies
import Definitions.hex_ee.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CuspidalStrongMultiplicityOneOfAnalytic
import Definitions.hex_28.hex_94.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormEqOneOfCompact
import Definitions.hex_10.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GoodLabelsRankPartParameterCuspidal
import Definitions.hex_2c.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ImportsBisBis
import Definitions.hex_70.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ImportsBisTer
import Definitions.hex_94.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TypeOrthogonalityOfFormStatement
import Definitions.hex_9f.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalPointThetaExhaustionStatement
import Definitions.hex_39.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PointOfPrvConditionsStatement
import Definitions.hex_4c.hex_17.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RowsCOfLocalLifts
import Theorems.hex_6c.hex_75.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_main
import Theorems.hex_76.hex_ae.Thm_Formalism_BranchingDeterminantCap_OrthogonalSumAlt_main
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_36.hex_1c.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_main
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt
import Theorems.hex_b3.hex_0e.Thm_GlobalTheory_AdmIface_main
import Theorems.hex_6a.hex_31.Thm_GlobalTheory_DoubleCosetIndicatorSum_main
import Theorems.hex_c6.hex_e1.Thm_GlobalTheory_DownMemRoad_downMem
import Theorems.hex_91.hex_96.Thm_GlobalTheory_DownMemRoad_main
import Theorems.hex_77.hex_dc.Thm_GlobalTheory_EtaJoin_TypeSum_main
import Theorems.hex_4b.hex_bf.Thm_GlobalTheory_GoodCuspPoint_main
import Theorems.hex_bb.hex_cd.Thm_GlobalTheory_GoodDepthZero_main
import Theorems.hex_43.hex_2e.Thm_GlobalTheory_IntegerShiftSingle_main
import Theorems.hex_02.hex_8f.Thm_GlobalTheory_IntegralMultiples_main
import Theorems.hex_a7.hex_06.Thm_GlobalTheory_IterationConvergence_main
import Theorems.hex_ea.hex_5e.Thm_GlobalTheory_LatticeBoundedAction_main
import Theorems.hex_39.hex_5f.Thm_GlobalTheory_LiftPoint_main
import Theorems.hex_80.hex_ee.Thm_GlobalTheory_LocCongrRoad_main
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_cf.hex_f9.Thm_GlobalTheory_LocalNormBound_main
import Theorems.hex_a9.hex_f1.Thm_GlobalTheory_LocalNormNegOne_main
import Theorems.hex_18.hex_aa.Thm_GlobalTheory_MatrixEntryBound_main
import Theorems.hex_5f.hex_fd.Thm_GlobalTheory_MiscellaneousLemmas_main
import Theorems.hex_a5.hex_3a.Thm_GlobalTheory_NRows_Inputs_Conclusion1
import Theorems.hex_74.hex_ea.Thm_GlobalTheory_NRows_Inputs_adm1
import Theorems.hex_bc.hex_22.Thm_GlobalTheory_NRows_Inputs_bc
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main
import Theorems.hex_e3.hex_c1.Thm_GlobalTheory_NatMulMem_main
import Theorems.hex_dc.hex_b0.Thm_GlobalTheory_OrbitGrowth_main
import Theorems.hex_ed.hex_7f.Thm_GlobalTheory_ParUpRoad_main
import Theorems.hex_c0.hex_02.Thm_GlobalTheory_ParamRep_jointCond_rho
import Theorems.hex_84.hex_8c.Thm_GlobalTheory_PartOrthPin_main
import Theorems.hex_4f.hex_d7.Thm_GlobalTheory_PolynomialCoeffEq_main
import Theorems.hex_6e.hex_fc.Thm_GlobalTheory_PowerTwoNormLowerBound_main
import Theorems.hex_c3.hex_b5.Thm_GlobalTheory_ProductLeftMaps_main
import Theorems.hex_5b.hex_93.Thm_GlobalTheory_Proof_GoodComponentRecursion_goodPartRec_of_ties
import Theorems.hex_30.hex_f0.Thm_GlobalTheory_PtLocalEig_main
import Theorems.hex_1e.hex_4b.Thm_GlobalTheory_PtLocalPin_main
import Theorems.hex_a0.hex_be.Thm_GlobalTheory_PtOfLocSplit_main
import Theorems.hex_8a.hex_d7.Thm_GlobalTheory_RootsOfUnityInjectiveInertiaEigenvalues_main
import Theorems.hex_58.hex_94.Thm_GlobalTheory_RowLaws_main
import Theorems.hex_1d.hex_f9.Thm_GlobalTheory_RowPointLoc_main
import Theorems.hex_49.hex_4d.Thm_GlobalTheory_RowRepOcc_rowRepAtG_of_rowPoint
import Theorems.hex_2b.hex_ca.Thm_GlobalTheory_RowTie_downMemRec_of_ties
import Theorems.hex_99.hex_87.Thm_GlobalTheory_RowTie_parUpRec_of_ties
import Theorems.hex_69.hex_cb.Thm_GlobalTheory_RowTie_tameGenerator_residual
import Theorems.hex_c4.hex_0f.Thm_GlobalTheory_RowWildTame_main
import Theorems.hex_24.hex_34.Thm_GlobalTheory_SmoothForms_SecondKind_main
import Theorems.hex_6d.hex_df.Thm_GlobalTheory_SpanQuotientTensor_main
import Theorems.hex_3d.hex_ff.Thm_GlobalTheory_SplitAdelic_main
import Theorems.hex_b1.hex_ef.Thm_GlobalTheory_T_local_point_theta_exhaustion
import Theorems.hex_10.hex_4e.Thm_GlobalTheory_T_rowPoint_of_conditions
import Theorems.hex_5b.hex_e2.Thm_GlobalTheory_T_type_orthogonality_of_form
import Theorems.hex_6b.hex_08.Thm_GlobalTheory_TameRel_main
import Theorems.hex_93.hex_30.Thm_GlobalTheory_TieLabAt_main
import Theorems.hex_b1.hex_96.Thm_GlobalTheory_UnRep_StdInhab_main
import Theorems.hex_0f.hex_53.Thm_GlobalTheory_XiOver_main
import Theorems.hex_50.hex_8c.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_main
import Theorems.hex_55.hex_a3.Thm_P2M_GlobalTheory_ExistsNatMulIsIntegral__main_38cfb947c5e1
import Theorems.hex_41.hex_5e.Thm_PI_IntAdCpctOpenWork_main
import Theorems.hex_67.hex_26.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_main
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.RowsCClose
namespace GlobalTheory.RowsCClose
theorem _root_.solution : ∀ (hL : GlobalTheory.Published.LocalLanglandsGL) (D : D7) (P : Pin hL D), Join P → GlobalTheory.NRows.RowsA D →
    GlobalTheory.NRows.RowsB D → Formalism.MainNotions.SumRepresentations.adm1 D → Formalism.MainNotions.SumRepresentations.adm8 D → Formalism.MainNotions.SumRepresentations.Conclusion1 D →
    (∀ i, PairLift D.nd D.naut i ∧ SplitBC D.nd D.naut i ∧ RepOfLoc D.nd D.naut i) → GlobalTheory.NRows.RowsC D := by
  intro hL D P J hA hB a1 a8 p1 hi
  obtain ⟨p41, _, p42⟩ := p1
  obtain ⟨tl, lt, io, rb⟩ := GlobalTheory.TieLabAt.main hL D P
  have iface := GlobalTheory.AdmIface.main D
  have bc : ∀ i, BCEx D.nd D.naut i := iface.1 a1
  have lift : ∀ i, GlobalTheory.ThetaExh.LiftParam D.nd D.naut i := iface.2.2.1 p42
  have isot : Rows.IsotInternal D.what₂ := iface.2.2.2.2.2.mp a8
  have rho : GlobalDatumResidualRepCondition D :=
    GlobalTheory.ParamRep.jointCond_rho D hA.tie0 hA.a2 hB.a4 hA.a5 p41 (GlobalTheory.GoodCuspPoint.main D tl)
      (GlobalTheory.XiOver.main D P.cf P.C P.tp P.chr P.val hA.tie0 hA.a2 hA.a5)
  have rp : RowRepAtG D :=
    GlobalTheory.RowRepOcc.rowRepAtG_of_rowPoint D hA.tie0 hA.a2 hA.a5 p42 rho hA.gsp (GlobalTheory.T.rowPoint_of_conditions hL D P p42 p41)
  exact
    { c4b := GlobalTheory.RowTie.tameGenerator_residual D rb io lt rp
      rho := rho
      dz := GlobalTheory.GoodDepthZero.main D hA.tie0 hB.a4 p41 hA.gsp
      parUp := GlobalTheory.RowTie.parUpRec_of_ties D P.T hB.thetaOne (fun i => (hi i).1) bc (fun i => (hi i).2.1)
        (fun i => (hi i).2.2)
      downMem := GlobalTheory.RowTie.downMemRec_of_ties D P.T hB.thetaOne isot
        (fun i => GlobalTheory.PartOrthPin.main hL D P i ⟨J.rowM i⟩) (fun i => GlobalTheory.T.type_orthogonality_of_form hL D P i (J.form i))
        (fun i => (hi i).1) bc (fun i => (hi i).2.1)
      goodPart := GlobalTheory.Proof.GoodComponentRecursion.goodPartRec_of_ties D P.T hB.thetaOne lift (fun i => GlobalTheory.T.local_point_theta_exhaustion hL D P i) bc
        (fun i => (hi i).2.1) }
end GlobalTheory.RowsCClose
