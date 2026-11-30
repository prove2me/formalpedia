-- Prove2me | solution 1 for PositivityTheory.RgBcC.VC.vcOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:50:23.797029+00:00
-- url     : https://prove2.me/submissions/3c23c8fb-a96d-4886-837e-64a5b5df7afb

import Definitions.hex_19.hex_97.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GelfandFlags_UnitaryMemGLs
import Definitions.hex_74.hex_7a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GelfandFlags_KerComm
import Definitions.hex_ce.hex_d7.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GelfandFlags_KerNId
import Definitions.hex_07.hex_a8.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GelfandFlags_SecondCountableG
import Definitions.hex_3e.hex_42.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GelfandFlags_TrZero
import Definitions.hex_65.hex_b1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GelfandFlags_GelFlag
import Definitions.hex_ab.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousOnOfIteratedFDerivZero
import Definitions.hex_58.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFunctionCompact
import Definitions.hex_ad.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsWaveTranslateSub
import Definitions.hex_54.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IteratedDerivTwoClm
import Definitions.hex_b9.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjMemNilSet
import Definitions.hex_94.hex_29.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GelfandFlags_GelFlagOf
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_56.Thm_GlobalTheory_CompanionTheory_LgBound_lgCpt
import Theorems.hex_ab.hex_da.Thm_GlobalTheory_CompanionTheory_ParamInt_intSmooth
import Theorems.hex_77.hex_48.Thm_GlobalTheory_CompanionTheory_WaveField_waveA
import Theorems.hex_d1.hex_69.Thm_GlobalTheory_CompanionTheory_WaveInv_waveN
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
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
import Theorems.hex_3b.hex_c7.Thm_P2M_PositivityTheory_RgBcC_VC_kerNId_of__15365d148d26
import Theorems.hex_5b.hex_b2.Thm_PositivityTheory_RgBcC_VC_KN_integrable_N
import Theorems.hex_70.hex_85.Thm_PositivityTheory_RgBcC_VC_KN_key
import Theorems.hex_bb.hex_b3.Thm_PositivityTheory_RgBcC_VC_kerComm_of
import Theorems.hex_2d.hex_3c.Thm_PositivityTheory_RgBcC_VC_mem_GLs
import Theorems.hex_dc.hex_e8.Thm_PositivityTheory_RgBcC_VC_nAvg_of
import Theorems.hex_81.hex_8b.Thm_PositivityTheory_RgBcC_VC_one_mem_GLs
import Theorems.hex_76.hex_89.Thm_PositivityTheory_RgBcC_VC_trT_apply
import Theorems.hex_49.hex_ba.Thm_PositivityTheory_RgBcC_VC_trZero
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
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
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.VC
namespace PositivityTheory.RgBcC.VC
theorem _root_.solution : PositivityTheory.RgBcC.VCOf := by
  intro hWE hWS hMA hGC hGF hFF hNU hKZ
  have hKC : KerComm := kerComm_of GlobalTheory.CompanionTheory.WaveInv.waveN GlobalTheory.CompanionTheory.WaveField.waveA
  have hKN : KerNId := kerNId_of' GlobalTheory.CompanionTheory.LgBound.lgCpt
  have hNA : NAvg := nAvg_of GlobalTheory.CompanionTheory.ParamInt.intSmooth GlobalTheory.CompanionTheory.LgBound.lgCpt hNU
  intro n lam E Fr ε ι S Γ T hCx _ _ μ _ k val τ hMult d W₁ W₂ hW hW1 hd2 hd1 N hN ν _
  letI : NormedAddCommGroup (RgTw.Mat n) := Matrix.normedAddCommGroup
  letI : NormedSpace ℝ (RgTw.Mat n) := Matrix.normedSpace
  obtain ⟨H, hHs, hHh, hHtr, hHk, hHq, hHd⟩ := hFF n W₁ W₂ hW hW1
  obtain ⟨m, c, w, g, ks, hks, hk, -⟩ := hMult
  have hcl : IsClosed (N : Set (RgTw.G n)) := by
    rw [hN]
    have hc : ∀ v : Fin n → ℂ, Continuous (fun u : RgTw.G n => ((u : RgTw.Mat n) - 1).mulVec v) := fun v =>
      (Units.continuous_val.sub continuous_const).matrix_mulVec continuous_const
    have e : nilSet W₁ W₂ = (⋂ v, (fun u : RgTw.G n => ((u : RgTw.Mat n) - 1).mulVec v) ⁻¹' (W₂ : Set (Fin n → ℂ))) ∩
        (⋂ v ∈ W₂, (fun u : RgTw.G n => ((u : RgTw.Mat n) - 1).mulVec v) ⁻¹' (W₁ : Set (Fin n → ℂ))) ∩
        (⋂ v ∈ W₁, (fun u : RgTw.G n => ((u : RgTw.Mat n) - 1).mulVec v) ⁻¹' {0}) := by
      ext u
      simp only [nilSet, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage,
        SetLike.mem_coe, Set.mem_singleton_iff, and_assoc]
    rw [e]
    refine ((isClosed_iInter fun v => W₂.closed_of_finiteDimensional.preimage (hc v)).inter
      (isClosed_biInter fun v _ => W₁.closed_of_finiteDimensional.preimage (hc v))).inter
      (isClosed_biInter fun v _ => isClosed_singleton.preimage (hc v))
  let A : RgTw.Mat n → E.V →L[ℂ] E.V := fun x => ε (H x)
  have hA : IsField E A := by
    refine ⟨(LinearMap.toContinuousLinearMap ε).contDiff.comp_contDiffOn hHs, ?_⟩
    intro x hx k0
    have hkG : ((k0 : Matrix (Fin n) (Fin n) ℂ) : RgTw.Mat n) ∈ GLs n := by
      have hu := Matrix.det_of_mem_unitary k0.2
      exact right_ne_zero_of_mul_eq_one hu.1
    have h := hCx.frε _ hkG (H x) (hHh x hx)
    rw [hCx.onK] at h
    show ε (H (x * k0)) = E.ρ k0⁻¹ * ε (H x) * E.ρ k0
    rw [hHk x hx k0, mul_assoc (E.ρ k0⁻¹), h, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  have hQ : QInv W₁ W₂ A := by
    intro q hq h1 h2 x hx
    simp only [A, hHq q hq h1 h2 x hx]
  have hdG : (d : RgTw.Mat n) ∈ GLs n := mem_GLs d
  have hAd : A d = -A 1 := by
    simp only [A, hHd _ hdG hd2 hd1, map_neg]
  have hone : ∀ i, MeasureTheory.Integrable (fun u : N => trT T (ks i ((u : RgTw.G n) * (d : RgTw.Mat n)))) ν ∧
      ∫ u : N, trT T (ks i ((u : RgTw.G n) * (d : RgTw.Mat n))) ∂ν = 0 := by
    intro i
    obtain ⟨hb, hker⟩ := hks i
    obtain ⟨hsm, ⟨R, hR⟩, hbi, -⟩ := hker
    have hI : MeasureTheory.Integrable (fun u : N => ks i ((u : RgTw.G n) * (d : RgTw.Mat n))) ν :=
      KN.integrable_N GlobalTheory.CompanionTheory.LgBound.lgCpt hcl ν (ks i) hsm.continuousOn R hR _ hdG
    refine ⟨(trT T).integrable_comp hI, ?_⟩
    rw [ContinuousLinearMap.integral_comp_comm _ hI]
    have hcomm := hKC hWE hWS hGC hGF GlobalTheory.CompanionTheory.ParamInt.intSmooth n μ E (w i) (g i) τ (ks i) hb (hks i).2
      W₁ W₂ hW A hA hQ
    have key := hKN hNU hKZ hNA n μ E (ks i) hsm ⟨R, hR⟩ hbi W₁ W₂ hW N hN ν A hA hQ hcomm _ hdG
    rw [hAd] at key
    have h1G : (1 : RgTw.Mat n) ∈ GLs n := one_mem_GLs
    rw [trT_apply]
    refine trZero E.V _ T (ε (H 1)) (ι (H 1)) ((H 1 * H 1).trace) hHtr
      (hCx.car _ _ (hHh 1 h1G) (hHh 1 h1G)) ?_ (hCx.Tε _)
    have : ∀ B : E.V →L[ℂ] E.V, B * -ε (H 1) = -(B * ε (H 1)) := fun B => by rw [mul_neg]
    rw [this] at key
    exact key.symm
  have hsum : ∀ u : N, phiOf E T k ((u : RgTw.G n) * d) =
      ∑ i, c i * trT T (ks i ((u : RgTw.G n) * (d : RgTw.Mat n))) := by
    intro u
    have hm : (((u : RgTw.G n) * d : RgTw.G n) : RgTw.Mat n) ∈ GLs n := mem_GLs _
    rw [phiOf, ← trT_apply, hk _ hm, map_sum]
    simp only [map_smul, smul_eq_mul, Units.val_mul]
  simp only [hsum]
  rw [MeasureTheory.integral_finset_sum _ (fun i _ => (hone i).1.const_mul (c i))]
  simp [MeasureTheory.integral_const_mul, (hone _).2]
end PositivityTheory.RgBcC.VC
