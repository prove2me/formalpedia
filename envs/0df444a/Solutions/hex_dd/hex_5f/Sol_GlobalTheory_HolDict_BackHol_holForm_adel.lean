-- Prove2me | solution 1 for GlobalTheory.HolDict.BackHol.holForm_adel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:40:56.792574+00:00
-- url     : https://prove2.me/submissions/3bf9d681-11b8-4266-bf66-fb1a06c1e9a9

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_48.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegativeFrameDomainProductOpenPreconnectedStable
import Definitions.hex_79.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchimedeanLiftUnitaryGroupProduct
import Definitions.hex_6c.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscreteSeriesModelUnitaryIrreducibleOrthonormalStatement
import Definitions.hex_5c.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDomainFramesEqGramFramesUnitaryStatement
import Definitions.hex_6d.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicAdelicFormOfBoundedSection
import Theorems.hex_c2.hex_9b.Thm_GlobalTheory_HolDict_BackHol_archM_mul
import Theorems.hex_7c.hex_d2.Thm_GlobalTheory_HolDict_BackHol_continuous_of_holAd
import Theorems.hex_26.hex_88.Thm_GlobalTheory_HolDict_BackHol_holSec_of_isSec
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_3b.hex_6f.Thm_Formalism_L2_Pj_adel_muPin
import Theorems.hex_8c.hex_2f.Thm_Formalism_L2_Pj_pnorm_eq_of_unit
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_89.hex_1a.Thm_GlobalTheory_HolDict_frDoms_open_preconnected_stable
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_9f.hex_f1.Thm_GlobalTheory_PointAtPlace_archM_mul
import Theorems.hex_d1.hex_5b.Thm_GlobalTheory_RealLift_exists_real_lift
import Theorems.hex_e7.hex_ab.Thm_GlobalTheory_T_discreteSeriesModel_unitary_irreducible_orthonormal
import Theorems.hex_ce.hex_af.Thm_GlobalTheory_T_flagDomain_frames_eq_gramFrames_unitary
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
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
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
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu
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
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.BackHol
variable {D : D7}
namespace GlobalTheory.HolDict.BackHol
theorem _root_.solution : ∀ (D : D7) (θ : InfFam D) (V : HSp D) (S : D.what₂.Tau → SPar) (M : DSModel V S) (w : D.what₂.Tau → Fin V.rank → ℤ) (r : ℕ) (hr : V.rank = r) (Comp : Type) (X : Comp → ReciprocityTheory.ChartRestriction.G.FD.Data D.host.E r) (la : ∀ k, ReciprocityTheory.ChartRestriction.G.FD.Wt (X k).Ψ r) (dict : GA D V → Σ k, ReciprocityTheory.ChartRestriction.G.FD.Frame (X k).Ψ r) (mu : GA D V → ℂ) (c : Comp → ℂ) (Kf : Subgroup (GA D V)), HolShape M → GoodDict θ M w hr X la dict mu c Kf → ∀ P : FDSec X, (∀ k, (X k).IsBddSec (la k) (P k)) → HolForm θ M w (Kf : Set (GA D V)) (fun _ => 1) (adel V dict (muPin V dict mu c) P) := by
  classical
  intro D θ V S M w r hr Comp X la dict mu c Kf hM G P hP
  have hfd := GlobalTheory.T.flagDomain_frames_eq_gramFrames_unitary D θ V S M w r hr Comp X la dict mu c Kf hM G
  subst hr
  obtain ⟨th, -, hl, hk, -, hdom, -⟩ := G.unif
  obtain ⟨hmul, hnorm, hrat, hunit⟩ := G.muUnit
  have hsec : ∀ k, (X k).IsSec (la k) (P k) := fun k => (hP k).1
  have hinv : ∀ k, ∀ γ ∈ (X k).Γ, ∀ x ∈ (X k).dom, P k (ReciprocityTheory.ChartRestriction.G.FD.lact γ x) = P k x := by
    intro k γ hγ x hx
    rw [(hsec k).2.2 γ hγ x hx, G.chi k γ hγ, one_mul]
  have hlev : ∀ k ∈ Kf, ∀ g, adel V dict (muPin V dict mu c) P (g * k) = adel V dict (muPin V dict mu c) P g := by
    intro k hk' g
    obtain ⟨γ', hγ', he⟩ := hk k hk' g
    rw [adel_muPin, adel_muPin, he, hmul, G.muK k hk', mul_one]
    exact congrArg _ (hinv _ γ' hγ' _ (hdom g))
  have hhol : HolAd θ M w (adel V dict (muPin V dict mu c) P) := by
    obtain ⟨L, -, -, -, hUG, -⟩ := GlobalTheory.RealLift.exists_real_lift D θ V G.inf
    have horth : ∀ τ, OrthFr (gramAt D V τ) (nNeg (M.ε τ)) (x0Mat M τ) := fun τ =>
      ((GlobalTheory.T.discreteSeriesModel_unitary_irreducible_orthonormal D V S M τ).2.2.2 hM).1
    obtain ⟨-, -, hst, hx0⟩ := GlobalTheory.HolDict.frDoms_open_preconnected_stable V.rank D.what₂.Tau (gramAt D V) (fun τ => nNeg (M.ε τ)) (x0Mat M) horth
    have hst' : ∀ u ∈ UG (gramAt D V), ∀ x ∈ frDoms (gramAt D V) (fun τ => nNeg (M.ε τ)),
        (fun τ => (u τ * Matrix.of (x τ) : Mt V.rank)) ∈ frDoms (gramAt D V) (fun τ => nNeg (M.ε τ)) := by
      intro u hu x hx
      have := hst u hu (fun _ => 1) (fun _ => ⟨by simp, fun a c hac => Matrix.one_apply_ne hac.ne'⟩) _ hx
      simp only [Matrix.mul_one] at this
      exact this
    obtain ⟨m, hmu, hw⟩ := G.wt
    intro h
    obtain ⟨γ, -, -, hγ⟩ := G.base.2.2 h
    obtain ⟨e, he, hed, -⟩ := hfd (dict h).1
    have hA : ∀ x ∈ frDoms (gramAt D V) (fun τ => nNeg (M.ε τ)),
        trFr e (fun ρ => archM V (θ ρ) (γ * h)) x ∈ (X (dict h).1).dom := by
      intro x hx
      rw [hed]
      have h1 := hst' _ (hUG (γ * h)) x hx
      have h2 : (fun ρ a b => trFr e (fun ρ => archM V (θ ρ) (γ * h)) x (e ρ) (Fin.cast rfl a) (Fin.cast rfl b)) =
          fun τ => (archM V (θ τ) (γ * h) * Matrix.of (x τ) : Mt V.rank) := by
        funext ρ a b
        simp only [trFr, Equiv.symm_apply_apply, Fin.cast_eq_self]
      rw [h2]
      exact h1
    have hs := holSec_of_isSec (X (dict h).1) (la _) (P _) (hsec _) e (gramAt D V) (fun τ => nNeg (M.ε τ))
      (fun ρ => archM V (θ ρ) (γ * h)) hA m w (fun ρ a => hw _ ρ (e ρ) (he ρ) a)
      (c (dict h).1 * mu h * (∏ ρ, (x0Mat M ρ).det ^ m ρ)⁻¹)
    refine ⟨_, ⟨_, hs, fun _ _ => rfl⟩, fun u hu => ?_⟩
    obtain ⟨γ', hγ', x, hx, hxe⟩ := hγ u hu
    have hxe' : x = trFr e (fun ρ => archM V (θ ρ) (γ * h))
        (fun ρ => (archM V (θ ρ) u * x0Mat M ρ : Mt V.rank)) := by
      funext τ
      have h1 := hxe (e.symm τ) τ (by rw [← he, Equiv.apply_symm_apply])
      rw [archM_mul, Matrix.mul_assoc] at h1
      funext a b
      exact congrFun (congrFun h1 a) b
    have hxd : x ∈ (X (dict h).1).dom := by
      rw [hxe']
      exact hA _ (hst' _ (hUG u) _ hx0)
    have hne : (∏ ρ, (x0Mat M ρ).det ^ m ρ) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun ρ _ => zpow_ne_zero _ (hx0 ρ).1
    have e3 : (∏ ρ, (Matrix.of (archM V (θ ρ) u * x0Mat M ρ : Mt V.rank)).det ^ m ρ) =
        mu u * ∏ ρ, (x0Mat M ρ).det ^ m ρ := by
      rw [hmu u hu, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun ρ _ => ?_
      rw [← mul_zpow, ← Matrix.det_mul]
      rfl
    rw [adel_muPin, hx, hmul]
    show c (dict h).1 * (mu h * mu u) * P (dict h).1 (ReciprocityTheory.ChartRestriction.G.FD.lact γ' x) =
      c (dict h).1 * mu h * (∏ ρ, (x0Mat M ρ).det ^ m ρ)⁻¹ *
        (∏ ρ, (Matrix.of (archM V (θ ρ) u * x0Mat M ρ : Mt V.rank)).det ^ m ρ) *
        P (dict h).1 (trFr e (fun ρ => archM V (θ ρ) (γ * h))
          (fun ρ => (archM V (θ ρ) u * x0Mat M ρ : Mt V.rank)))
    rw [hinv _ γ' hγ' x hxd, ← hxe', e3]
    field_simp
  obtain ⟨U, hU, hUK⟩ := G.levOpen
  have hlU : ∀ k ∈ U, k ∈ GfC V → ∀ g,
      adel V dict (muPin V dict mu c) P (g * k) = adel V dict (muPin V dict mu c) P g :=
    fun k h1 h2 => hlev k (hUK k h1 h2)
  refine ⟨⟨fun γ hγ g => ?_, ⟨U, hU, hlU⟩, continuous_of_holAd G.inf hM hhol U hU hlU⟩, ?_,
    fun k hk' g => by rw [hlev k hk' g, one_mul], hhol⟩
  · obtain ⟨γ', hγ', he⟩ := hl γ hγ g
    rw [adel_muPin, adel_muPin, he, hmul, hrat γ hγ, one_mul]
    exact congrArg _ (hinv _ γ' hγ' _ (hdom g))
  · haveI := G.fin
    choose B hB using fun k => (hP k).2
    obtain ⟨B₀, hB₀⟩ := (Set.finite_range B).bddAbove
    obtain ⟨C, hC⟩ := G.cBdd
    refine ⟨C * B₀, fun g => ?_⟩
    rw [adel_muPin, norm_mul, norm_mul, hnorm, mul_one,
      ← pnorm_eq_of_unit (X (dict g).1) (la (dict g).1) (P (dict g).1) (dict g).2 (hunit g)]
    have h0 : 0 ≤ (X (dict g).1).pnorm (la (dict g).1) (P (dict g).1) (dict g).2 := by
      rw [pnorm_eq_of_unit _ _ _ _ (hunit g)]
      exact norm_nonneg _
    exact mul_le_mul (hC _) ((hB _ _ (hdom g)).trans (hB₀ ⟨_, rfl⟩)) h0 ((norm_nonneg _).trans (hC (dict g).1))
end GlobalTheory.HolDict.BackHol
