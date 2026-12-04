-- Prove2me | solution 1 for GlobalTheory.MomSetup.periodSetup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:00:01.524885+00:00
-- url     : https://prove2.me/submissions/e970cc82-cef4-4f23-ab45-932cd33df9dc

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Definitions.hex_84.hex_5d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfTrace
import Definitions.hex_23.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PThIndep
import Definitions.hex_8b.hex_a2.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PSelfDual
import Definitions.hex_f3.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SpanRangeEmb4EqTop
import Definitions.hex_3d.hex_99.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CmBaseFieldIntegersAndCurveIdealFacts
import Definitions.hex_f8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsAnalyticSetupPeriodLatticePair
import Theorems.hex_81.hex_7c.Thm_GlobalTheory_MomSetup_hf_coord
import Theorems.hex_68.hex_f7.Thm_GlobalTheory_MomSetup_mem_setup
import Theorems.hex_26.hex_49.Thm_GlobalTheory_MomSetup_coord_mem_setup
import Theorems.hex_05.hex_d2.Thm_GlobalTheory_MomSetup_embV_zero
import Theorems.hex_8e.hex_21.Thm_GlobalTheory_MomSetup_embV_natsmul
import Theorems.hex_58.hex_76.Thm_GlobalTheory_MomSetup_embV_comb
import Theorems.hex_f1.hex_d4.Thm_GlobalTheory_MomSetup_embV_injective
import Theorems.hex_a9.hex_9e.Thm_GlobalTheory_MomSetup_La_rep
import Theorems.hex_e4.hex_26.Thm_GlobalTheory_MomSetup_sqrt_ne
import Theorems.hex_65.hex_b9.Thm_GlobalTheory_MomSetup_setup_ok
import Theorems.hex_f1.hex_ac.Thm_Formalism_ELL_CubeTwoAlt_main
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_5f.hex_6e.Thm_Formalism_ELL_Lemma2Aux_main
import Theorems.hex_2f.hex_4d.Thm_Formalism_FG_CoefficientBoundsFormalGroupWitt_main
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_01.hex_32.Thm_Formalism_FG_FunctionalEquationHom_main
import Theorems.hex_57.hex_87.Thm_Formalism_FG_HeightVAux_main
import Theorems.hex_75.hex_6d.Thm_Formalism_FG_InjVAux_main
import Theorems.hex_d2.hex_e0.Thm_Formalism_FG_InvIntVAux_main
import Theorems.hex_fa.hex_ff.Thm_Formalism_FG_KeyVAux_main
import Theorems.hex_95.hex_11.Thm_Formalism_FG_ShiftFEAux_main
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c6.hex_92.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FL_Hf_embV
import Theorems.hex_85.hex_ea.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_Hf_smul
import Theorems.hex_00.hex_60.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SD_coord
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_2e.hex_09.Thm_Formalism_L2_Th1_F_Cm1_coord
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_be.hex_bf.Thm_Formalism_LT_FrobP_main
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b5.hex_48.Thm_GlobalTheory_FourthRootStd_delta_ne_zero
import Theorems.hex_5b.hex_c5.Thm_GlobalTheory_MomDict_main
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.MomN
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.MomSetup
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
namespace GlobalTheory.MomSetup
theorem _root_.solution : ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (B : Base D cc δ), IsCurveIdeal D cc → IsDiscriminantTwelfthRootOfIdealLattice D cc δ → ∀ (N N' : ℕ) (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)) (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)), admitted D N N' L L' → ∃ (g : ℕ) (S : JMB.Setup g) (e : VC D N N' ≃L[ℂ] (Fin g → ℂ)), S.d = D.host.d ∧ S.Ok ∧ (∀ x, e x ∈ S.La ↔ x ∈ La D B.tor L L') ∧ (∀ x y, JMB.hf S.Hm (e x) (e y) = Hf D B.tor x y) ∧ (∀ x y : Matrix (Fin N') (Fin N) D.host.E, JMB.beta S.d S.Hm (e (δ • embV D B.tor x)) (e (δ • embV D B.tor y)) = D.host.φ₀ ((hYY D x y : D.host.K) : D.host.E) / (Ideal.absNorm cc : ℂ)) ∧ (∀ x ∈ La D B.tor L L', ∃ (n : ℕ) (A : Matrix (Fin N') (Fin N) D.host.E), 0 < n ∧ x = δ • embV D B.tor A ∧ (n : D.host.E) • A ∈ YYl D L L') ∧ ∀ (q r : ℕ) (b : Fin r → Matrix (Fin N') (Fin N) D.host.E), Nat.Coprime (Ideal.absNorm cc) q → NNBasis D B.tor δ q L L' b → JMB.Setup.NNBasis S q fun i => e (δ • embV D B.tor (b i)) := by
  intro D cc δ B hcc hδ N N' L L' hA
  have h0 : δ ≠ 0 := GlobalTheory.FourthRootStd.delta_ne_zero B
  obtain ⟨-, -, hOK, -, harea⟩ := GlobalTheory.MomDict.main D
  have hN : (Ideal.absNorm cc : ℂ) ≠ 0 := by
    have : Ideal.absNorm cc ≠ 0 := by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact hcc.1
    exact_mod_cast this
  haveI : Nonempty D.what₂.Tau := ⟨D.eTau.symm 1⟩
  refine ⟨gDim D N N', setup D cc δ N N' L L', coord D N N', rfl, setup_ok B hcc hδ hA,
    fun x => coord_mem_setup x, fun x y => hf_coord _ x y, ?_, ?_, ?_⟩
  ·
    intro x y
    show ((Real.sqrt (D.host.d : ℝ) / 2 : ℝ) : ℂ) * JMB.hf (((area (tor0 D cc δ).abelian₂ : ℂ))⁻¹ • 1) _ _ = _
    rw [hf_coord, IO.Hf_smul, FL.Hf_embV D (tor0 D cc δ) (fun _ _ => rfl)]
    show _ * (_ * _ * (_ / ((area (lamOf D cc δ) : ℝ) : ℂ))) = _
    rw [(harea cc δ hcc.1).1, Complex.mul_conj]
    have hs := sqrt_ne (D := D)
    have hδ2 : (Complex.normSq δ : ℂ) ≠ 0 := by exact_mod_cast (Complex.normSq_pos.mpr h0).ne'
    push_cast
    field_simp
  ·
    intro x hx
    obtain ⟨A, hA', rfl⟩ := La_rep hx
    exact ⟨1, A, one_pos, rfl, by simpa using hA'⟩
  ·
    intro q r b _ hb
    obtain ⟨⟨hli, -, hspanb⟩, hbL⟩ := hb
    refine ⟨fun i => (coord_mem_setup _).2 (hbL i), ?_, ?_⟩
    · intro y hy
      obtain ⟨A, hA', hAe⟩ := La_rep ((mem_setup y).1 hy)
      obtain ⟨s, hs, c, hc⟩ := hspanb A hA'
      refine ⟨s, hs, fun i => D.host.φ₀ (((c i : 𝓞 D.host.K) : D.host.K) : D.host.E),
        fun i => (hOK _).2 ⟨c i, rfl⟩, ?_⟩
      have e1 : y = coord D N N' (δ • embV D (tor0 D cc δ) A) := by
        rw [← hAe, ContinuousLinearEquiv.apply_symm_apply]
      have e2 : (s : ℂ) • (δ • embV D (tor0 D cc δ) A) = δ • embV D (tor0 D cc δ) ((s : D.host.E) • A) := by
        rw [embV_natsmul, smul_comm]
      rw [e1, ← map_smul, e2, hc, embV_comb, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul]
    · intro c hc hsum i
      choose k hk using fun i => (hOK (c i)).1 (hc i)
      have e1 : ∑ i, c i • coord D N N' (δ • embV D (tor0 D cc δ) (b i))
          = coord D N N' (δ • embV D (tor0 D cc δ) (∑ i, (((k i : 𝓞 D.host.K) : D.host.K) : D.host.E) • b i)) := by
        rw [embV_comb, map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [hk]; exact ((coord D N N').map_smul _ _).symm
      have hsum' : coord D N N' (δ • embV D (tor0 D cc δ) (∑ i, (((k i : 𝓞 D.host.K) : D.host.K) : D.host.E) • b i)) = 0 := by
        rw [← e1]; exact hsum
      rw [map_eq_zero_iff _ (coord D N N').injective, smul_eq_zero] at hsum'
      have hM : (∑ i, (((k i : 𝓞 D.host.K) : D.host.K) : D.host.E) • b i) = 0 := by
        rcases hsum' with h | h
        · exact absurd h h0
        · exact embV_injective (cc := cc) (δ := δ) (by rw [h, embV_zero])
      have hK : ∑ i, ((k i : 𝓞 D.host.K) : D.host.K) • b i = 0 := by
        rw [← hM]
        exact Finset.sum_congr rfl fun i _ => (algebraMap_smul D.host.E _ (b i)).symm
      have := Fintype.linearIndependent_iff.1 hli _ hK i
      rw [hk i, this]
      simp
end GlobalTheory.MomSetup
