-- Prove2me | solution 1 for Formalism.L2.SG.Pf.WuDec.locReprod_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T15:38:13.603308+00:00
-- url     : https://prove2.me/submissions/a615ed26-48bc-440e-97cc-35d3c1ef6559

import Mathlib
import Definitions.hex_c0.hex_40.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ConcreteSettingExists
import Definitions.hex_b7.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WuDecayPf
import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_93.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_GgExistsAddCharNeOne
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_9e.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_TensInt
import Definitions.hex_74.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHDef
import Definitions.hex_cc.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LocWSOf
import Definitions.hex_3c.hex_6c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_QuotRaw
import Definitions.hex_c0.hex_08.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LintegralFinProd
import Definitions.hex_ea.hex_21.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WuDecayAll
import Theorems.hex_7a.hex_14.Thm_Formalism_L2_SG_Pf_WuDec_norm_Wu
import Theorems.hex_1f.hex_5b.Thm_Formalism_L2_SG_Pf_WuDec_exists_Wu_ne
import Theorems.hex_b9.hex_e9.Thm_Formalism_L2_SG_Pf_WuDec_inner_tens_update2
import Theorems.hex_a3.hex_3d.Thm_Formalism_L2_SG_Pf_WuDec_continuous_Gl
import Theorems.hex_2f.hex_05.Thm_Formalism_L2_SG_Pf_WuDec_integrand_eq
import Theorems.hex_5c.hex_b5.Thm_Formalism_L2_SG_Pf_WuDec_lint_prod_lt
import Theorems.hex_1c.hex_fe.Thm_Formalism_L2_SG_Pf_WuDec_lint_ne_zero
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_6c.hex_ba.Thm_Formalism_L2_SG_Pf_WuDec_integrable_and_integral_pi_apply
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.S.ptEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_cast
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_last
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.WuDecay
open scoped InnerProductSpace ENNReal NNReal
open Matrix
set_option linter.unusedVariables false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.WuDec
open Formalism.L2.SG.SplitPrimeNormLemmas Formalism.L2.SG.WuDecayPf
variable {D : D7} (X : HidaSetting D)
open Classical
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.Pf.WuDec
theorem _root_.solution (v : InfinitePlace X.B.I.F) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ xv : Formalism.REAL.UJ (X.B.I.ε v),
      Integrable (fun g => Pv X v g • X.Wloc u v (xv * g)) (Formalism.REAL.muG (X.B.I.ε v)) ∧
      ∫ g, Pv X v g • X.Wloc u v (xv * g) ∂(Formalism.REAL.muG (X.B.I.ε v)) = c • X.Wloc u v xv := by
  obtain ⟨x0, hx0⟩ := exists_Wu_ne X u
  have hne : ∀ w, X.Wloc u w (x0 w) ≠ 0 := by
    have : ∏ w, ‖X.Wloc u w (x0 w)‖ ≠ 0 := by rw [← norm_Wu]; exact norm_ne_zero_iff.2 hx0
    exact fun w => norm_ne_zero_iff.1 ((Finset.prod_ne_zero_iff.1 this) w (Finset.mem_univ w))

  set I : ∀ w, ℝ≥0∞ := fun w => ∫⁻ t, ‖Gl X u x0 w t‖ₑ ∂(Formalism.REAL.muG (X.B.I.ε w)) with hIdef
  have hI0 : ∀ w, I w ≠ 0 := lint_ne_zero X u hx0
  have hIt : ∀ w, I w ≠ ⊤ := by
    intro w htop
    have h := lint_prod_lt X u x0
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w)] at h
    have : I w * ∏ w' ∈ Finset.univ.erase w, I w' = ⊤ := by
      rw [htop]; exact ENNReal.top_mul (Finset.prod_ne_zero_iff.2 fun w' _ => hI0 w')
    exact (lt_irrefl _ (this ▸ h))
  have hint0 : ∀ w, Integrable (Gl X u x0 w) (Formalism.REAL.muG (X.B.I.ε w)) := fun w =>
    ⟨(continuous_Gl X u x0 w).aestronglyMeasurable, lt_top_iff_ne_top.2 (hIt w)⟩

  have hintv : ∀ xv : Formalism.REAL.UJ (X.B.I.ε v),
      Integrable (Gl X u (Function.update x0 v xv) v) (Formalism.REAL.muG (X.B.I.ε v)) := by
    intro xv
    refine ⟨(continuous_Gl X u _ v).aestronglyMeasurable, lt_top_iff_ne_top.2 fun htop => ?_⟩
    have h := lint_prod_lt X u (Function.update x0 v xv)
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v)] at h
    have hrest : ∏ w ∈ Finset.univ.erase v, ∫⁻ t, ‖Gl X u (Function.update x0 v xv) w t‖ₑ
        ∂(Formalism.REAL.muG (X.B.I.ε w)) = ∏ w ∈ Finset.univ.erase v, I w := by
      refine Finset.prod_congr rfl fun w hw => ?_
      simp only [hIdef, Gl, Function.update_of_ne (Finset.ne_of_mem_erase hw)]
    rw [hrest] at h
    have : (∫⁻ t, ‖Gl X u (Function.update x0 v xv) v t‖ₑ ∂(Formalism.REAL.muG (X.B.I.ε v))) *
        ∏ w ∈ Finset.univ.erase v, I w = ⊤ := by
      rw [htop]; exact ENNReal.top_mul (Finset.prod_ne_zero_iff.2 fun w' _ => hI0 w')
    exact (lt_irrefl _ (this ▸ h))
  have hGv : ∀ xv : Formalism.REAL.UJ (X.B.I.ε v), Gl X u (Function.update x0 v xv) v =
      fun g => Pv X v g • X.Wloc u v (xv * g) := by
    intro xv; funext g; simp [Gl]

  set L0 : ∀ w, X.Vloc u w := fun w => ∫ t, Gl X u x0 w t ∂(Formalism.REAL.muG (X.B.I.ε w)) with hL0
  set W0 : ∀ w, X.Vloc u w := fun w => X.Wloc u w (x0 w) with hW0
  have key : ∀ xv : Formalism.REAL.UJ (X.B.I.ε v),
      X.tensU u (Function.update L0 v (∫ g, Pv X v g • X.Wloc u v (xv * g) ∂(Formalism.REAL.muG (X.B.I.ε v)))) =
        X.tensU u (Function.update W0 v (X.Wloc u v xv)) := by
    intro xv
    set xx := Function.update x0 v xv
    have hG : ∀ w, Integrable (Gl X u xx w) (Formalism.REAL.muG (X.B.I.ε w)) := by
      intro w
      by_cases hw : w = v
      · subst hw; exact hintv xv
      · have : Gl X u xx w = Gl X u x0 w := by funext t; simp [Gl, xx, Function.update_of_ne hw]
        rw [this]; exact hint0 w
    have hT := integrable_and_integral_pi_apply (InfinitePlace X.B.I.F) (fun w => Formalism.REAL.UJ (X.B.I.ε w))
      (fun w => Formalism.REAL.muG (X.B.I.ε w)) (X.Vloc u) (X.Vpi u) (X.tensU u) (X.tensU_inner u) (X.tensU_span u)
      (Gl X u xx) hG
    have hglob : ∫ y, X.ph y • X.Wu u (xx * y) ∂(Formalism.L2.SG.ProjRows.muInf X.B.I) = X.Wu u xx :=
      ((X.Wu_spec u).2.1 xx).2
    have hfun : (fun y : X.B.I.Ginf => X.ph y • X.Wu u (xx * y)) = fun y => X.tensU u (fun w => Gl X u xx w (y w)) := by
      funext y; exact integrand_eq X u xx y
    rw [hfun, hT.2, X.Wu_tens] at hglob
    have e1 : (fun w => ∫ t, Gl X u xx w t ∂(Formalism.REAL.muG (X.B.I.ε w))) =
        Function.update L0 v (∫ g, Pv X v g • X.Wloc u v (xv * g) ∂(Formalism.REAL.muG (X.B.I.ε v))) := by
      funext w
      by_cases hw : w = v
      · subst hw; simp only [Function.update_self]; rw [hGv]
      · simp only [Function.update_of_ne hw, hL0]
        congr 1; funext t; simp [Gl, xx, Function.update_of_ne hw]
    have e2 : (fun w => X.Wloc u w (xx w)) = Function.update W0 v (X.Wloc u v xv) := by
      funext w
      by_cases hw : w = v
      · subst hw; simp [xx]
      · simp [xx, hW0, Function.update_of_ne hw]
    rw [e1, e2] at hglob
    exact hglob

  set A : ℂ := ∏ w ∈ Finset.univ.erase v, ⟪W0 w, L0 w⟫_ℂ with hA
  set Bc : ℂ := ∏ w ∈ Finset.univ.erase v, ⟪W0 w, W0 w⟫_ℂ with hBc
  have hBc0 : Bc ≠ 0 := Finset.prod_ne_zero_iff.2 fun w _ => inner_self_ne_zero.2 (hne w)
  have hlin : ∀ xv : Formalism.REAL.UJ (X.B.I.ε v),
      A • (∫ g, Pv X v g • X.Wloc u v (xv * g) ∂(Formalism.REAL.muG (X.B.I.ε v))) = Bc • X.Wloc u v xv := by
    intro xv
    refine ext_inner_left ℂ fun ξ => ?_
    have h1 := congrArg (fun t => ⟪X.tensU u (Function.update W0 v ξ), t⟫_ℂ) (key xv)
    simp only [inner_tens_update2 (X.tensU_inner u)] at h1
    rw [inner_smul_right, inner_smul_right]
    rw [hA, hBc]
    linear_combination h1
  have hA0 : A ≠ 0 := by
    intro h0
    have := hlin (x0 v)
    rw [h0, zero_smul] at this
    exact hne v ((smul_eq_zero.1 this.symm).resolve_left hBc0)
  refine ⟨Bc / A, div_ne_zero hBc0 hA0, fun xv => ⟨by rw [← hGv]; exact hintv xv, ?_⟩⟩
  have h3 := hlin xv
  calc ∫ g, Pv X v g • X.Wloc u v (xv * g) ∂(Formalism.REAL.muG (X.B.I.ε v))
      = A⁻¹ • (A • ∫ g, Pv X v g • X.Wloc u v (xv * g) ∂(Formalism.REAL.muG (X.B.I.ε v))) := by
        rw [smul_smul, inv_mul_cancel₀ hA0, one_smul]
    _ = (Bc / A) • X.Wloc u v xv := by rw [h3, smul_smul, div_eq_inv_mul]
end Formalism.L2.SG.Pf.WuDec
