-- Prove2me | solution 1 for Formalism.L2.Ker.liftIndep_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:28:31.83107+00:00
-- url     : https://prove2.me/submissions/33926c6a-36ec-43a7-ae50-0fd000f73742

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_d2.hex_0e.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapE
import Definitions.hex_d6.hex_4f.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_AdeleIntA
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Theorems.hex_27.hex_b0.Thm_Formalism_L2_Ker_lf_class
import Theorems.hex_2e.hex_fd.Thm_Formalism_L2_Ker_lf_gcd
import Theorems.hex_a6.hex_68.Thm_Formalism_L2_Ker_lf_halfB
import Theorems.hex_04.hex_22.Thm_Formalism_L2_Ker_lf_mulLat
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_7c.hex_f1.Thm_Formalism_L2_Ker_mem_twO
import Theorems.hex_7e.hex_e7.Thm_Formalism_L2_Ker_nat_smul_mem
import Theorems.hex_8d.hex_03.Thm_Formalism_L2_Ker_repsOf_spec
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open NumberField IsDedekindDomain MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
variable {X : Fields} (A : Amb X) (a b : ℕ) (Sall : Finset (HeightOneSpectrum (𝓞 X.E)))
namespace Formalism.L2.Ker
theorem _root_.solution (h : A.HeisHyp a b Sall) : A.LiftIndep a b Sall := by
  obtain ⟨-, -, -, hAA, hall⟩ := h
  intro N N' c x s hN hN' hc hs z
  obtain ⟨hθ, hlev⟩ := hall N N' hN hN'
  have hs₀ : A.IsLift Sall N N' c x (A.liftW Sall N N' c x) := Classical.epsilon_spec (p := A.IsLift Sall N N' c x) ⟨s, hs⟩
  set s₀ := A.liftW Sall N N' c x with hs₀def
  obtain ⟨⟨c₁, hc₁, h1⟩, h1x⟩ := hs
  obtain ⟨⟨c₂, hc₂, h2⟩, h2x⟩ := hs₀
  have hm : s₀ - s ∈ mulLat c (homAt Sall N N') := by
    have e : s₀ - s = (s₀ - x) - (s - x) := by abel
    rw [e]; exact Submodule.sub_mem _ h2x h1x
  have hmQ := lf_mulLat Sall A.AA N N' hN.1.fg hAA c hc hm
  have hc₁E : (c₁ : X.E) ≠ 0 := Nat.cast_ne_zero.2 hc₁.ne'
  have hc₂E : (c₂ : X.E) ≠ 0 := Nat.cast_ne_zero.2 hc₂.ne'
  have hP1 : ∀ Q ∈ Sall, (c₁ : X.E) • s ∈ localization₂ Q.asIdeal (perO A.AA N N') := by
    intro Q hQ
    have := (mem_twO _ _ _ _).1 h1 Q
    have e1 : expS Sall Q = 1 := by unfold expS; rw [if_pos hQ]
    simpa only [e1, zpow_neg_one, inv_inv] using this
  have hP2 : ∀ Q ∈ Sall, (c₂ : X.E) • s₀ ∈ localization₂ Q.asIdeal (perO A.AA N N') := by
    intro Q hQ
    have := (mem_twO _ _ _ _).1 h2 Q
    have e1 : expS Sall Q = 1 := by unfold expS; rw [if_pos hQ]
    simpa only [e1, zpow_neg_one, inv_inv] using this
  have hg1 : s ∈ halfAO Sall (perO A.AA N N') (Nat.gcd c₁ c₂) := by
    refine lf_gcd Sall _ c₁ c₂ hc₁ h1 fun Q hQ => ?_
    have e : (c₂ : X.E) • s = (c₂ : X.E) • s₀ - (c₂ : X.E) • (s₀ - s) := by rw [← smul_sub]; congr 1; abel
    rw [e]; exact Submodule.sub_mem _ (hP2 Q hQ) (nat_smul_mem _ c₂ (hmQ Q hQ).2)
  have hg2 : s₀ ∈ halfAO Sall (perO A.AA N N') (Nat.gcd c₁ c₂) := by
    rw [Nat.gcd_comm]
    refine lf_gcd Sall _ c₂ c₁ hc₂ h2 fun Q hQ => ?_
    have e : (c₁ : X.E) • s₀ = (c₁ : X.E) • s + (c₁ : X.E) • (s₀ - s) := by rw [← smul_add]; congr 1; abel
    rw [e]; exact Submodule.add_mem _ (hP1 Q hQ) (nat_smul_mem _ c₁ (hmQ Q hQ).2)
  have hgpos : 0 < Nat.gcd c₁ c₂ := Nat.gcd_pos_of_pos_left _ hc₁
  have hmA : s₀ - s ∈ halfAO Sall (perO A.AA N N') (Nat.gcd c₁ c₂) := Submodule.sub_mem _ hg2 hg1
  have hmB : s₀ - s ∈ halfBO Sall (perO A.AA N N') c := lf_halfB Sall _ _ c hgpos hmA fun Q hQ => (hmQ Q hQ).1
  obtain ⟨hSc, hr1, hr2, -⟩ := hlev c hc
  obtain ⟨hSg, -, -, -⟩ := hlev _ hgpos
  have e0 : embH (X.embC A.σ₀) A.δ s₀ = embH (X.embC A.σ₀) A.δ s + embH (X.embC A.σ₀) A.δ (s₀ - s) := by
    rw [← map_add]; congr 1; abel
  unfold Amb.thInd
  rw [← hs₀def, e0]
  congr 1
  exact lf_class _ hSc.1 _ (AC (X.embC A.σ₀) A.δ A.AA Sall N N' (Nat.gcd c₁ c₂)) _ _ _ hSg.2.1 hSc.2.2.1 _ _
    (repsOf_spec _ _ hr1) (repsOf_spec _ _ hr2) _ _ hθ ⟨s, hg1, rfl⟩ ⟨s₀ - s, hmA, rfl⟩ ⟨s₀ - s, hmB, rfl⟩ z
end Formalism.L2.Ker
