-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.volumeTheoremX_of_inputs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T04:27:03.507674+00:00
-- url     : https://prove2.me/submissions/bcc3a49c-a5ac-471c-911f-13c55ed34dec

import Mathlib
import Definitions.hex_04.hex_2e.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpPair
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_69.hex_e3.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeLatticeFlagBound
import Definitions.hex_c4.hex_d4.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_TrivFlagOnHodge
import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_bd.hex_8f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PadicIntegersHenselianFiniteResidue
import Definitions.hex_cd.hex_b2.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeComparisonCompatibility
import Definitions.hex_84.hex_e1.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpSt
import Definitions.hex_30.hex_8a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_NumberField
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_30.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CmHostRankBounds
import Definitions.hex_eb.hex_66.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LinkedTowerPowerSumStatement
import Definitions.hex_b5.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PropFTopHoldsStatement
import Definitions.hex_8e.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AgreementPositiveStatement
import Definitions.hex_19.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AntisymmetryStatement
import Definitions.hex_63.hex_14.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CoefficientsStatement
import Definitions.hex_47.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagHeightStatement
import Definitions.hex_85.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_NefPolarizationStatement
import Definitions.hex_88.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ProportionalStatement
import Definitions.hex_df.hex_db.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_GoodTowerRealConditionsStatement
import Definitions.hex_d9.hex_31.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_GoodTowerI5Statement
import Definitions.hex_d3.hex_07.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_GoodTowerGlobalConditionsStatement
import Definitions.hex_4a.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_GoodTowerM1NefStatement
import Definitions.hex_32.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_GoodTowerM2Statement
import Definitions.hex_e8.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_GoodTowerGlobalExtraStatement
import Definitions.hex_fe.hex_54.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_GoodTowerRealI6Statement
import Definitions.hex_b8.hex_50.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_GoodTowerRealExtraStatement
import Definitions.hex_76.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_GoodTowerRealAgreementStatement
import Definitions.hex_9e.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_GoodTowerIntersectionExtraStatement
import Definitions.hex_ce.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RealTowerA1Statement
import Definitions.hex_14.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RealTowerConvI2Statement
import Definitions.hex_9b.hex_62.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RealTowerI1Statement
import Definitions.hex_fa.hex_03.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FullIntersectionTowerI8IdentityStatement
import Definitions.hex_bb.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RealTowerNefGeneralStatement
import Definitions.hex_0e.hex_da.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RealTowerProportionalStatement
import Definitions.hex_d1.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RootModelNefFibresStatement
import Definitions.hex_b8.hex_05.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_SlopeLowerBaseSettingsStatement
import Definitions.hex_81.hex_36.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TowerWeilInputsCombinedStatement
import Definitions.hex_74.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BaseSettingOfGoodTowerStatement
import Definitions.hex_2a.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TestPolynomialShiftTotalStatement
import Definitions.hex_8e.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_VolumeTheoremOfInputs
import Theorems.hex_37.hex_e6.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_slopeLower_mono_top
import Theorems.hex_fa.hex_47.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hX
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_81.hex_4b.Thm_GlobalTheory_AbLaw_SecOnR_flat
import Theorems.hex_71.hex_f6.Thm_GlobalTheory_AbLaw_SecOn_flat
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos
import Theorems.hex_cb.hex_de.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_IsGrNorm_pos
import Theorems.hex_75.hex_cc.Thm_GlobalTheory_CompanionTheory_Ar_Top_HostNumbers_host_numbers
import Theorems.hex_df.hex_47.Thm_GlobalTheory_CompanionTheory_Relay_good_tower_intersection_extra
import Theorems.hex_e1.hex_f8.Thm_GlobalTheory_CompanionTheory_Relay_good_tower_real_I6
import Theorems.hex_1c.hex_4a.Thm_GlobalTheory_CompanionTheory_Relay_good_tower_real_agreement
import Theorems.hex_65.hex_a4.Thm_GlobalTheory_CompanionTheory_Relay_good_tower_real_extra
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_d8.hex_5a.Thm_GlobalTheory_LiftsToSymplectic_levi
import Theorems.hex_bc.hex_5b.Thm_GlobalTheory_PPAS_IsHodge_flat
import Theorems.hex_3a.hex_45.Thm_GlobalTheory_Retract_flat
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_cf.hex_87.Thm_GlobalTheory_Serre_IsTensor_flat
import Theorems.hex_0f.hex_a8.Thm_GlobalTheory_T_PropFTop_holds
import Theorems.hex_9f.hex_63.Thm_GlobalTheory_T_agreement_positive
import Theorems.hex_73.hex_0f.Thm_GlobalTheory_T_base_setting_of_good_tower
import Theorems.hex_08.hex_48.Thm_GlobalTheory_T_flag_height
import Theorems.hex_cc.hex_c7.Thm_GlobalTheory_T_full_intersection_tower_I8_identity
import Theorems.hex_89.hex_37.Thm_GlobalTheory_T_good_tower_I5
import Theorems.hex_29.hex_ec.Thm_GlobalTheory_T_good_tower_M1_nef
import Theorems.hex_a6.hex_c2.Thm_GlobalTheory_T_good_tower_M2
import Theorems.hex_07.hex_27.Thm_GlobalTheory_T_good_tower_global_conditions
import Theorems.hex_43.hex_f2.Thm_GlobalTheory_T_good_tower_intersection_extra
import Theorems.hex_73.hex_e0.Thm_GlobalTheory_T_good_tower_propA_of_global_extra
import Theorems.hex_27.hex_d7.Thm_GlobalTheory_T_good_tower_real_I6
import Theorems.hex_65.hex_71.Thm_GlobalTheory_T_good_tower_real_agreement
import Theorems.hex_fe.hex_6a.Thm_GlobalTheory_T_good_tower_real_conditions
import Theorems.hex_c1.hex_60.Thm_GlobalTheory_T_good_tower_real_extra
import Theorems.hex_fe.hex_a3.Thm_GlobalTheory_T_linked_tower_power_sum
import Theorems.hex_82.hex_76.Thm_GlobalTheory_T_nef_polarization
import Theorems.hex_ba.hex_17.Thm_GlobalTheory_T_real_tower_A1
import Theorems.hex_6f.hex_74.Thm_GlobalTheory_T_real_tower_I1
import Theorems.hex_9d.hex_6e.Thm_GlobalTheory_T_real_tower_conv_I2
import Theorems.hex_f4.hex_af.Thm_GlobalTheory_T_real_tower_nef_general
import Theorems.hex_0f.hex_6b.Thm_GlobalTheory_T_real_tower_proportional
import Theorems.hex_19.hex_9d.Thm_GlobalTheory_T_root_model_nef_fibres
import Theorems.hex_4b.hex_03.Thm_GlobalTheory_T_slope_lower_base_settings
import Theorems.hex_1d.hex_1c.Thm_GlobalTheory_T_tower_weil_inputs_combined
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_65.hex_09.Thm_P2M_GlobalTheory_T_coefficients__2c21d5eb89b1
import Theorems.hex_2b.hex_3a.Thm_P2M_GlobalTheory_T_proportional__8a4d88a719ca
import Theorems.hex_d5.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BoundedInjection_pos_fc12197aac5f
import Theorems.hex_35.hex_64.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DegreePositive_pos_40860eca4d99
import Theorems.hex_c3.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ShortFamily_pos_e61eb3c36058
import Theorems.hex_56.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_ProjDegreePositive_pos_6be530f4ed5d
import Theorems.hex_ab.hex_c3.Thm_PositivityTheory_HtPt_Htat_Hens_etaleColimit_flat
import Theorems.hex_0a.hex_c1.Thm_ReciprocityTheory_AnForm_A_PlurisubharmonicExtension_bad
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.AnForm (levi)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
namespace GlobalTheory.CompanionTheory.Ar.Cusp
theorem _root_.solution : Top.Given → PtsIntegrableStatement → Out.WeilSt → (∃ Ch Cu : ℝ, NineGeoU Ch Cu) →
    HodgeLatticeFlagBound → TrivFlagOnHodge → Fl.FlatDegree → TwistAut → Cmp.CmpPair → Cmp.CmpSt → Top.VolumeTheoremX := by
  intro hG hPts hW hNineE hM3 hTF hFD hTw hCP hCS
  obtain ⟨Ch, Cu, hNine⟩ := hNineE
  obtain ⟨-, -, -, -, -, -, -, -, -, hIn, hHS, -, hNF, hAP⟩ := id hG
  obtain ⟨hZ1, hZ2, -⟩ := hHS
  obtain ⟨hZh, -, -, -, hGr⟩ := hNF
  have hAg := GlobalTheory.T.agreement_positive
  refine ⟨2 * max (Ch + Cu / 2) 0 + 3 * 4 + 5, by positivity, ?_⟩
  intro E _ _ _ _ H D Xo l c Y _ T o II hGl hX hII hq hpq hbad
  obtain ⟨hrd, hne, -⟩ := GlobalTheory.CompanionTheory.Ar.Top.HostNumbers.host_numbers E H
  haveI := hne
  have hp : 1 ≤ D.p := by omega
  have hqp : D.q ≤ D.p := by omega
  have hUnif := GlobalTheory.T.good_tower_real_agreement hG E H D Xo l c Y T o II hGl hX hII hp hq
  have hProp : T.Proportional := GlobalTheory.T.real_tower_proportional GlobalTheory.T.proportional' hIn II hII _ _ T _ hUnif
  have hCI := GlobalTheory.T.real_tower_conv_I2 hAg hIn II hII _ _ T (Top.realOf o.toTowerOrigin)
  have hI1 := GlobalTheory.T.real_tower_I1 GlobalTheory.T.coefficients' hAg hIn II hII _ _ T _
    (GlobalTheory.T.good_tower_real_I6 hG E H D Xo l c Y T o II hGl hX hII hp hq)
  have hPos : (Top.realOf o.toTowerOrigin).Pos := fun a => (o.Fx a).pos
  have hA1 := GlobalTheory.T.real_tower_A1 hIn II hII _ _ T _ o.smooth o.flat hPos
  have hM1 := GlobalTheory.T.good_tower_M1_nef hG E H D Xo l c Y T o II hGl hII hp hq
  have hM2 := GlobalTheory.T.good_tower_M2 hG E H D Xo l c Y T o II hGl hII hp hq
  have hAN : T.ANef := fun B a => GlobalTheory.T.root_model_nef_fibres _ _ (T.M B a) fun k => by
    obtain ⟨h1, h0⟩ := (o.Or B a).A_deg
    by_cases hk : k = (o.Or B a).k₀
    · rw [hk, h1]; norm_num
    · rw [h0 k hk]
  have hI56 := GlobalTheory.T.good_tower_I5 hG E H D Xo l c Y T o II hGl hX hII hp hq
  have hI7 : T.I7 := fun B a =>
    ⟨(GlobalTheory.T.real_tower_nef_general GlobalTheory.T.nef_polarization hIn II hII _ _ T _ o.smooth o.flat B a).1,
      (GlobalTheory.T.real_tower_nef_general GlobalTheory.T.nef_polarization hIn II hII _ _ T _ o.smooth o.flat B a).2,
      GlobalTheory.T.good_tower_real_conditions hG E H D Xo l c Y T o II hGl hX hII hp hq B a⟩
  have hI8 := GlobalTheory.T.full_intersection_tower_I8_identity hCS hG hW E H D Xo l c Y T o II hX hII hp hq
  obtain ⟨φ, hfs, hLk⟩ := GlobalTheory.T.good_tower_global_conditions hCS hAg hM3 hTF hG E H D Xo l c Y T o II hGl hX hII hp hq
  have hP6 := GlobalTheory.T.linked_tower_power_sum _ _ T II hII.1 hProp φ hLk
  have hPA := GlobalTheory.T.good_tower_propA_of_global_extra hAg hTw hCP hG E H D Xo l c Y T o II hGl hX hII hp hq
  have hbadP : ∀ p ∈ T.bad, p.Prime := fun p hp' => ((o.bad_iff p).1 hp').1
  have hPF := GlobalTheory.T.PropFTop_holds hPts hIn.2.2.1.2 hIn.2.1.2.1 _ _ T II _ (hostRd E) (hostLval H) hII.1 hCI.1 hProp hP6
    (by linarith) hbadP (GlobalTheory.T.good_tower_real_extra hFD hG E H D Xo l c Y T o II hGl hX hII hp hq)
  have hVol := GlobalTheory.T.good_tower_intersection_extra hCS hG E H D Xo l c Y T o II hGl hX hII hq hpq
  have hj3 : 3 * (D.p + D.q - T.j) + 1 ≤ D.p + D.q := by rw [o.j_eq]; omega
  have hSL0 := GlobalTheory.T.slope_lower_base_settings hZh II hII.1 _ _ T Ch Cu (hostRd E) (hostLval H) hProp hj3
    fun B _ hB _ a => GlobalTheory.T.base_setting_of_good_tower Ch Cu hNine hW hAg GlobalTheory.T.proportional' hCS hG hPts E H D Xo l c Y T o II hGl hX hII
      hp hq hqp hbad B hB a
  have hSL := slopeLower_mono_top T II (le_max_left (Ch + Cu / 2) 0) (by linarith) hProp hSL0
  have hch := GlobalTheory.T.tower_weil_inputs_combined GlobalTheory.T.flag_height hIn hZ1 hZ2 hAP hGr II hII _ _ T _ (max (Ch + Cu / 2) 0) 4 (hostRd E)
    (hostLval H) (le_max_right _ _) (by norm_num) (by linarith) hfs hProp hI1 hCI.2 hA1 hM1 hM2 hAN hI56.1 hI56.2
    hI7 hI8 hP6 hPA hPF hVol hSL
  exact ⟨hProp, hVol, hch.1, hch.2.1, hch.2.2.1, hch.2.2.2⟩
end GlobalTheory.CompanionTheory.Ar.Cusp
