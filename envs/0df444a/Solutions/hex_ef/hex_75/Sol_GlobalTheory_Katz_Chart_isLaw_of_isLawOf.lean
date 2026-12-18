-- Prove2me | solution 1 for GlobalTheory.Katz.Chart.isLaw_of_isLawOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T03:23:52.243235+00:00
-- url     : https://prove2.me/submissions/439e02fb-5a36-462c-b21e-2454a940ef0a

import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_08.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectedPDivGroupChartCoboundaryTwoCoordStatement
import Definitions.hex_5d.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectedChartEvalSquareVariablesSwapConstantStatement
import Definitions.hex_bc.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerSeriesEvalAtNilpotentXEqCoordinateStatement
import Definitions.hex_5a.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfEvalCubeLevelsStatement
import Definitions.hex_89.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectedPDivGroupFormalLawCoordinatesStatement
import Definitions.hex_35.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionsEqSeriesInChartStatement
import Definitions.hex_6f.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartSquareCoordinatesPresentLevelsStatement
import Definitions.hex_bb.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilpotentEvalCommutesSubstAndAlgebraMapStatement
import Definitions.hex_70.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCommFormalGroupLawOfIsLawOf
import Theorems.hex_09.hex_0a.Thm_GlobalTheory_Katz_Chart_firstFactor_comul
import Theorems.hex_01.hex_d0.Thm_P2M_GlobalTheory_Katz_Chart_firstFactor_ev__18779b9ea861
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_35.hex_93.Thm_GlobalTheory_AbDual_IsPerfect_swap
import Theorems.hex_89.hex_1a.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_swap
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_eb.hex_6f.Thm_GlobalTheory_IsSymplecticBasisOfType_swap
import Theorems.hex_9f.hex_b1.Thm_GlobalTheory_IsSymplecticBasis_swap
import Theorems.hex_90.hex_96.Thm_GlobalTheory_IsSymplecticFamily_swap
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_d6.hex_33.Thm_GlobalTheory_ShFam_Pad_GenId_Bdd_symm
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_ec.hex_d2.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_trans
import Theorems.hex_b3.hex_85.Thm_GlobalTheory_SqZero_IsAway_swap
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ee.hex_68.Thm_GlobalTheory_T_chart_square_coordinates_present_levels
import Theorems.hex_35.hex_1e.Thm_GlobalTheory_T_connectedChart_evalSquare_variables_swap_constant
import Theorems.hex_db.hex_db.Thm_GlobalTheory_T_connectedPDivGroupChart_coboundaryTwo_coord
import Theorems.hex_d7.hex_2b.Thm_GlobalTheory_T_connectedPDivGroup_formalLaw_coordinates
import Theorems.hex_8c.hex_8a.Thm_GlobalTheory_T_eq_zero_of_eval_cube_levels
import Theorems.hex_70.hex_37.Thm_GlobalTheory_T_functions_eq_series_in_chart
import Theorems.hex_9d.hex_cb.Thm_GlobalTheory_T_powerSeriesEvalAtNilpotent_X_eq_coordinate
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
open GlobalTheory
namespace GlobalTheory
namespace Katz.Chart
theorem _root_.solution : ∀ (p : ℕ) (k : Type) [CommRing k] (d : ℕ) (G : PDivGroup p k)
    (c : Chart G d), ∀ (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) k), c.IsLawOf μ → IsLaw μ := by
  intro p k _ d G c μ hμ
  have hcomp : ∀ (n : ℕ) (i : Fin d), pullbackTwo (G.res n) (Coalgebra.comul (R := k) (c.x (n + 1) i))
      = Coalgebra.comul (R := k) (c.x n i) := fun n i => by
    rw [pullTwo_comul, c.res]
  refine ⟨((GlobalTheory.T.connectedPDivGroup_formalLaw_coordinates p k d G c).2 μ hμ).1, ?_, ?_, ?_⟩
  · funext i
    obtain ⟨f, -, huniq⟩ := (GlobalTheory.T.functions_eq_series_in_chart p k d G c).2.2 (fun n => c.x n i) (fun n => c.res n i)
    have hX : ∀ n, c.ev n (X i) = c.x n i := fun n => GlobalTheory.T.powerSeriesEvalAtNilpotent_X_eq_coordinate _ _ _ _ _ i
    have hA : ∀ n, c.ev n (op μ (fun i => (X i : MvPowerSeries (Fin d) k)) (fun _ => 0) i) =
        c.x n i := fun n => by
      rw [op, ← firstFactor_ev₂, hμ, firstFactor_comul]
    exact (huniq _ hA).trans (huniq _ hX).symm
  · intro i
    obtain ⟨s, -, huniq⟩ := (GlobalTheory.T.chart_square_coordinates_present_levels p k d G c).2 (fun n => Coalgebra.comul (R := k) (c.x n i))
      (fun n => hcomp n i)
    have h1 : ∀ n, c.ev₂ n (Katz.swap (μ i)) = Coalgebra.comul (R := k) (c.x n i) := fun n => by
      rw [((GlobalTheory.T.connectedChart_evalSquare_variables_swap_constant p k d G c) n).2.2.1, hμ, Coalgebra.comm_comul]
    exact (huniq _ h1).trans (huniq _ (fun n => hμ n i)).symm
  · funext i
    have hinj := (GlobalTheory.T.eq_zero_of_eval_cube_levels p k d G c).2
      (op μ (op μ x1 x2) x3 i - op μ x1 (op μ x2 x3) i) (fun n h => by
        rw [map_sub, ((GlobalTheory.T.connectedPDivGroupChart_coboundaryTwo_coord p k d G c μ hμ n h).2 i), sub_self])
    exact sub_eq_zero.1 hinj
end Katz.Chart
end GlobalTheory
