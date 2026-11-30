-- Prove2me | solution 1 for GlobalTheory.LiftPole.simplePole_of_hecke
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:46:06.075134+00:00
-- url     : https://prove2.me/submissions/74a1ad76-e3ff-47c4-9568-149dca86b647

import Mathlib
import Definitions.hex_6d.hex_f5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SimplePoleTwistedLift
import Definitions.hex_64.hex_7b.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HeckeLPartialContinuationHolds
import Definitions.hex_b4.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyEqOfIsZetaCont
import Theorems.hex_8d.hex_54.Thm_GlobalTheory_LiftPole_isOpen_re_gt
import Theorems.hex_8a.hex_cb.Thm_GlobalTheory_LiftPole_hasSimplePole_of
import Theorems.hex_ff.hex_0d.Thm_GlobalTheory_LiftPole_isZetaCont_of_entire
import Theorems.hex_79.hex_dc.Thm_GlobalTheory_LiftPole_eventuallyEq_of_isZetaCont
import Theorems.hex_3a.hex_0e.Thm_GlobalTheory_LiftPole_analyticAt_zetaOff
import Theorems.hex_59.hex_41.Thm_GlobalTheory_LiftPole_bounded_segFam
import Theorems.hex_48.hex_6f.Thm_GlobalTheory_LiftPole_Bounded_mono
import Theorems.hex_0c.hex_da.Thm_GlobalTheory_LiftPole_one_lt_re_shift
import Theorems.hex_cd.hex_49.Thm_GlobalTheory_LiftPole_eulerProd_segFam
import Theorems.hex_37.hex_be.Thm_GlobalTheory_LiftPole_finite_above
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_ca.hex_5e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SimplePoleTwistedLift_twist_liftFam
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_2a.hex_25.Thm_GlobalTheory_LFun_Bounded_converges
import Theorems.hex_cd.hex_67.Thm_GlobalTheory_LFun_Bounded_differentiableOn
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_0b.hex_ce.Thm_GlobalTheory_LFun_converges_zeta
import Theorems.hex_f0.hex_ac.Thm_GlobalTheory_LFun_eulerProd_add
import Theorems.hex_e5.hex_45.Thm_GlobalTheory_LFun_eulerProd_congr
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_cc.hex_b4.Thm_GlobalTheory_Mem_PosDirichlet_mul
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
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
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LFun.val_inv
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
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
open GlobalTheory GlobalTheory.LiftPole
open scoped Topology
open NumberField IsDedekindDomain Filter GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.SimplePoleTwistedLift
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.LiftPole
theorem _root_.solution (hH : GlobalTheory.Published.HeckeLPartialContinuation) : SimplePole := by
  intro F E _ _ _ _ _ S r t c P m x hyp
  obtain ⟨hS, hrt, hw⟩ := hyp
  have hm1 : ∀ w ∉ above E S, ‖((m⁻¹ w : ℂˣ) : ℂ)‖ = 1 := fun w hw' => by
    simp [(hw w hw').2.2.1]
  have hbc : Bounded (above E S) (twist c m⁻¹) r (((r : ℝ) - 1) / 2) :=
    Bounded.twist (fun w hw' => ⟨(hw w hw').1.le, (hw w hw').2.1⟩) hm1
  have hrt' : (r : ℝ) + 5 ≤ t := by exact_mod_cast hrt
  have hbs : Bounded (above E S) (segFam 1 t) t (((t : ℝ) - 1) / 2) := bounded_segFam t
  have hbc' : Bounded (above E S) (twist c m⁻¹) r (((t : ℝ) - 1) / 2) := Bounded.mono hbc (by linarith)
  have hbsum := hbc'.add hbs
  have htw : ∀ w ∉ above E S, twist P x⁻¹ w = (twist c m⁻¹ + segFam 1 t : Fam E) w := fun w hw' => by
    rw [← congrFun (twist_liftFam c m x t) w]
    simp only [twist, (hw w hw').2.2.2.2]
  have hA : ∀ s : ℂ, ((t : ℝ) + 1) / 2 < s.re →
      Converges (above E S) (twist P x⁻¹) s ∧
      (∀ i < t, Converges (above E S) (fun _ => {1}) (s + ((t : ℂ) - 1) / 2 - i)) ∧
      LSTw S P x s = rhs S c m t (zetaOff (above E S)) s := by
    intro s hs
    have hs' : ((t : ℝ) - 1) / 2 + 1 < s.re := by linarith
    have hcs : Converges (above E S) (twist c m⁻¹ + segFam 1 t) s := hbsum.converges hs'
    refine ⟨hcs.congr fun w hw' => (htw w hw').symm, fun i hi => converges_zeta _ (one_lt_re_shift hi hs), ?_⟩
    have hc1 : Converges (above E S) (twist c m⁻¹) s := hbc'.converges hs'
    have hc2 : Converges (above E S) (segFam 1 t) s := hbs.converges hs'
    show eulerProd (above E S) (twist P x⁻¹) s = eulerProd (above E S) (twist c m⁻¹) s *
      ∏ i ∈ Finset.range t, zetaOff (above E S) (s + ((t : ℂ) - 1) / 2 - i)
    rw [eulerProd_congr htw, eulerProd_add hc1 hc2, eulerProd_segFam hs]
  have hr : ((r : ℝ) - 1) / 2 + 1 = ((r : ℝ) + 1) / 2 := by ring
  have hB : (∀ s : ℂ, ((r : ℝ) + 1) / 2 < s.re → Converges (above E S) (twist c m⁻¹) s ∧ LSTw S c m s ≠ 0) ∧
      DifferentiableOn ℂ (LSTw S c m) {s | ((r : ℝ) + 1) / 2 < s.re} := by
    refine ⟨fun s hs => ?_, ?_⟩
    · have h1 : Converges (above E S) (twist c m⁻¹) s := hbc.converges (by rw [hr]; exact hs)
      exact ⟨h1, h1.ne_zero⟩
    · have h1 := hbc.differentiableOn
      rw [hr] at h1
      exact h1
  obtain ⟨Z0, hZ0d, hZ0eq, hZ0ne⟩ := (hH E (above E S) (finite_above hS)).2
  refine ⟨hA, hB, ⟨_, isZetaCont_of_entire hZ0d hZ0eq⟩, fun Z hZ => ?_⟩
  have hZeq : ∀ u : ℂ, 1 < u.re → Z u = zetaOff (above E S) u := hZ.2
  have hs₀re : ((1 + (t : ℂ)) / 2).re = (1 + (t : ℝ)) / 2 := by
    rw [show (1 + (t : ℂ)) / 2 = (((1 + (t : ℝ)) / 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  refine ⟨fun s hs => ?_, by rw [hs₀re]; linarith, fun s hs => ?_, ?_⟩
  · have hU : {s : ℂ | ((r : ℝ) + 1) / 2 < s.re} ∈ 𝓝 s := (isOpen_re_gt _).mem_nhds hs
    have h1 : MeromorphicAt (LSTw S c m) s := (hB.2.analyticAt hU).meromorphicAt
    have h2 : MeromorphicAt (fun s => ∏ i ∈ Finset.range t, Z (s + ((t : ℂ) - 1) / 2 - i)) s := by
      refine MeromorphicAt.fun_prod fun i _ => ?_
      have hg : AnalyticAt ℂ (fun u : ℂ => u + ((t : ℂ) - 1) / 2 - i) s := by fun_prop
      exact (hZ.1 _ trivial).comp_analyticAt hg
    exact h1.mul h2
  · rw [(hA s hs).2.2]
    show LSTw S c m s * ∏ i ∈ Finset.range t, Z (s + ((t : ℂ) - 1) / 2 - i) =
      LSTw S c m s * ∏ i ∈ Finset.range t, zetaOff (above E S) (s + ((t : ℂ) - 1) / 2 - i)
    congr 1
    exact Finset.prod_congr rfl fun i hi => hZeq _ (one_lt_re_shift (Finset.mem_range.mp hi) hs)
  · have hcast : ((t - 1 : ℕ) : ℂ) = (t : ℂ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
    have hid : ∀ u : ℂ, u + ((t : ℂ) - 1) / 2 - ((t - 1 : ℕ) : ℂ) - 1 = u - (1 + (t : ℂ)) / 2 := by
      intro u
      rw [hcast]
      ring
    have hsh0 : (1 + (t : ℂ)) / 2 + ((t : ℂ) - 1) / 2 - ((t - 1 : ℕ) : ℂ) = 1 := by
      rw [hcast]
      ring
    have hre0 : ∀ i : ℕ, ((1 + (t : ℂ)) / 2 + ((t : ℂ) - 1) / 2 - i).re = (t : ℝ) - i := by
      intro i
      rw [show (1 + (t : ℂ)) / 2 + ((t : ℂ) - 1) / 2 - i = (((t : ℝ) - i : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_re]
    have hlt : ∀ i ∈ Finset.range t \ {t - 1}, 1 < ((1 + (t : ℂ)) / 2 + ((t : ℂ) - 1) / 2 - i).re := by
      intro i hi
      rw [hre0]
      simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton] at hi
      obtain ⟨hi1, hi2⟩ := hi
      have h2 : (i : ℝ) + 2 ≤ t := by exact_mod_cast (by omega : i + 2 ≤ t)
      linarith
    have hmem : t - 1 ∈ Finset.range t := Finset.mem_range.mpr (by omega)
    have hE1 : ∀ᶠ s in 𝓝 ((1 + (t : ℂ)) / 2), ∀ i ∈ Finset.range t \ {t - 1},
        Z (s + ((t : ℂ) - 1) / 2 - i) = zetaOff (above E S) (s + ((t : ℂ) - 1) / 2 - i) := by
      rw [Filter.eventually_all_finset]
      intro i hi
      have hc : Continuous (fun u : ℂ => u + ((t : ℂ) - 1) / 2 - i) := by fun_prop
      filter_upwards [(hc.tendsto _).eventually ((isOpen_re_gt 1).mem_nhds (hlt i hi))] with u hu
      exact hZeq _ hu
    have hZZ0 := eventuallyEq_of_isZetaCont hZ (isZetaCont_of_entire hZ0d hZ0eq) 1
    have hc' : Continuous (fun u : ℂ => u + ((t : ℂ) - 1) / 2 - ((t - 1 : ℕ) : ℂ)) := by fun_prop
    have htend : Tendsto (fun u : ℂ => u + ((t : ℂ) - 1) / 2 - ((t - 1 : ℕ) : ℂ))
        (𝓝[≠] ((1 + (t : ℂ)) / 2)) (𝓝[≠] 1) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h1 := hc'.tendsto ((1 + (t : ℂ)) / 2)
        rw [hsh0] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with u hu
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hu ⊢
        intro heq
        apply hu
        have h1 := hid u
        rw [heq, sub_self] at h1
        exact sub_eq_zero.mp h1.symm
    have hE2 := htend.eventually hZZ0
    have hU : {s : ℂ | ((r : ℝ) + 1) / 2 < s.re} ∈ 𝓝 ((1 + (t : ℂ)) / 2) :=
      (isOpen_re_gt _).mem_nhds (by simp only [Set.mem_ofPred_eq]; rw [hs₀re]; linarith)
    have hA0 : AnalyticAt ℂ (LSTw S c m) ((1 + (t : ℂ)) / 2) := hB.2.analyticAt hU
    have hQ : AnalyticAt ℂ (fun s => ∏ i ∈ Finset.range t \ {t - 1},
        zetaOff (above E S) (s + ((t : ℂ) - 1) / 2 - i)) ((1 + (t : ℂ)) / 2) := by
      refine Finset.analyticAt_fun_prod _ fun i hi => ?_
      have hg : AnalyticAt ℂ (fun u : ℂ => u + ((t : ℂ) - 1) / 2 - i) ((1 + (t : ℂ)) / 2) := by fun_prop
      exact AnalyticAt.comp (f := fun u : ℂ => u + ((t : ℂ) - 1) / 2 - i)
        (analyticAt_zetaOff (K := E) (T := above E S) (hlt i hi)) hg
    have hZt : AnalyticAt ℂ (fun s => Z0 (s + ((t : ℂ) - 1) / 2 - ((t - 1 : ℕ) : ℂ))) ((1 + (t : ℂ)) / 2) := by
      have hg : AnalyticAt ℂ (fun u : ℂ => u + ((t : ℂ) - 1) / 2 - ((t - 1 : ℕ) : ℂ)) ((1 + (t : ℂ)) / 2) := by
        fun_prop
      exact (hZ0d.analyticAt _).comp hg
    have hGan : AnalyticAt ℂ (fun s => LSTw S c m s *
        (∏ i ∈ Finset.range t \ {t - 1}, zetaOff (above E S) (s + ((t : ℂ) - 1) / 2 - i)) *
        Z0 (s + ((t : ℂ) - 1) / 2 - ((t - 1 : ℕ) : ℂ))) ((1 + (t : ℂ)) / 2) :=
      (hA0.fun_mul hQ).fun_mul hZt
    refine hasSimplePole_of (Λ := rhs S c m t Z) (s₀ := (1 + (t : ℂ)) / 2) hGan ?_ ?_
    · refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
      · exact (hB.1 _ (by rw [hs₀re]; linarith)).2
      · exact Finset.prod_ne_zero_iff.mpr fun i hi => (converges_zeta _ (hlt i hi)).ne_zero
      · rw [hsh0]
        exact hZ0ne 1 (by simp)
    · filter_upwards [nhdsWithin_le_nhds hE1, hE2] with s hs1 hs2
      unfold rhs
      rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem hmem, hs2, Finset.prod_congr rfl hs1, hid s]
      ring
end GlobalTheory.LiftPole
