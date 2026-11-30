-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Mplus_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:47:17.417065+00:00
-- url     : https://prove2.me/submissions/041c0391-90b0-49fd-90a7-2e23b471833c

import Mathlib
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Theorems.hex_5d.hex_c8.Thm_Formalism_L2_SG_Pf_smul_O
import Theorems.hex_68.hex_a2.Thm_Formalism_L2_SG_Pf_isotropicSpan_orthogonal_anisotropicVector
import Theorems.hex_a7.hex_1f.Thm_Formalism_L2_SG_Pf_X_le_orth_sat
import Theorems.hex_90.hex_c2.Thm_Formalism_L2_SG_Pf_frameAct_split
import Theorems.hex_54.hex_59.Thm_Formalism_L2_SG_Pf_sum_e_mem_X
import Theorems.hex_0a.hex_28.Thm_Formalism_L2_SG_Pf_mem_gSmul
import Theorems.hex_97.hex_7b.Thm_P2M_Formalism_L2_SG_Pf_le_locP__117d4f548bbf
import Theorems.hex_3e.hex_41.Thm_P2M_Formalism_L2_SG_Pf_locP_le_locP__84d047930c3e
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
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
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.Saturated
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
namespace Formalism.L2.SG.Pf
theorem _root_.solution (g : ℕ) (Λ : Submodule (𝓞 E) S.V) (F : LFlag S r T) (F' : LFlag S r T') (hL : IsLift Λ F)
    (hF : IsFixedConv Λ g F) (P : HeightOneSpectrum (𝓞 E)) (hg : (g : 𝓞 E) ∈ P.asIdeal)
    (ξ₁ ξ₂ : Matrix (Fin (r + 1)) (Fin (r + 1)) (𝓞 E)) (h₁ : AdmWit Λ g F F' ξ₁) (h₂ : AdmWit Λ g F F' ξ₂) :
    (haveI := P.isPrime; Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (Mplus Λ g F F' ξ₁) ≤
      Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (Mplus Λ g F F' ξ₂)) := by
  have := P.isPrime
  apply locP_le_locP'
  rw [Mplus, Submodule.span_le]
  rintro v ((hv | hv) | ⟨b, rfl⟩)
  · exact le_locP' _ _ (Submodule.subset_span (Or.inl (Or.inl hv)))
  · exact le_locP' _ _ (Submodule.subset_span (Or.inl (Or.inr hv)))
  · by_cases hg0 : (g : E) = 0
    · simp only [hg0, inv_zero, zero_smul, SetLike.mem_coe]
      exact Submodule.zero_mem _
    have hgE : (((g : 𝓞 E)) : E) = (g : E) := by simp
    obtain ⟨s₁, hs₁, hw₁⟩ := h₁.2.2 b P hg
    obtain ⟨s₂, hs₂, hw₂⟩ := h₂.2.2 b P hg
    set d := frameAct (frame F) ξ₂ b - frameAct (frame F) ξ₁ b with hd_def
    have hsplit : (g : E)⁻¹ • (frame F' b - frameAct (frame F) ξ₁ b) =
        (g : E)⁻¹ • (frame F' b - frameAct (frame F) ξ₂ b) + (g : E)⁻¹ • d := by
      rw [← smul_add, hd_def]; congr 1; abel
    show (g : E)⁻¹ • (frame F' b - frameAct (frame F) ξ₁ b) ∈ Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (Mplus Λ g F F' ξ₂)
    rw [hsplit]
    refine Submodule.add_mem _ (le_locP' _ _ (Submodule.subset_span (Or.inr ⟨b, rfl⟩))) ?_
    have hd : (s₂ * s₁) • d ∈ Ideal.span {(g : 𝓞 E)} • Λ := by
      have : (s₂ * s₁) • d = s₂ • (s₁ • (frame F' b - frameAct (frame F) ξ₁ b)) -
          s₁ • (s₂ • (frame F' b - frameAct (frame F) ξ₂ b)) := by
        simp only [hd_def, smul_sub, smul_smul, mul_comm s₁ s₂]; abel
      rw [this]
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hw₁) (Submodule.smul_mem _ _ hw₂)
    obtain ⟨l, hl, hgl⟩ := (mem_gSmul g Λ _).1 hd
    have hgl' : ((s₂ * s₁ : 𝓞 E) : E) • d = (g : E) • l := by rw [← smul_O, ← hgl, smul_O, hgE]
    have hl' : (s₂ * s₁) • ((g : E)⁻¹ • d) = l := by
      rw [smul_O, smul_smul, mul_comm, ← smul_smul, hgl', smul_smul, inv_mul_cancel₀ hg0, one_smul]
    refine ⟨s₂ * s₁, P.asIdeal.primeCompl.mul_mem hs₂ hs₁, ?_⟩
    rw [hl']

    set k : E := ((s₂ * s₁ : 𝓞 E) : E) * (g : E)⁻¹
    have hlk : l = k • d := by rw [← hl', smul_O, smul_smul]
    set c₀ : E := k * (((ξ₂ (Fin.last r) b : 𝓞 E) : E) - ((ξ₁ (Fin.last r) b : 𝓞 E) : E))
    set x₀ : S.V := k • ((∑ i : Fin r, ((ξ₂ (Fin.castSucc i) b : 𝓞 E) : E) • F.fl.e i) -
      (∑ i : Fin r, ((ξ₁ (Fin.castSucc i) b : 𝓞 E) : E) • F.fl.e i))
    have hx₀X : x₀ ∈ Xsp F := Submodule.smul_mem _ _ (Submodule.sub_mem _ (sum_e_mem_X F _) (sum_e_mem_X F _))
    have hlx : l = x₀ + c₀ • F.fl.z := by
      rw [hlk, hd_def, frameAct_split, frameAct_split]
      simp only [x₀, c₀]
      module
    have hzo : F.fl.z ∈ orth S (Xsp F) := isotropicSpan_orthogonal_anisotropicVector F
    have hc₀ : c₀ • F.fl.z ∈ Lsub Λ F := by
      refine ⟨?_, Submodule.smul_mem _ _ hzo⟩
      have : c₀ • F.fl.z = l + (-x₀) := by rw [hlx]; abel
      rw [this]
      refine Submodule.add_mem_sup ⟨hl, ?_⟩ (Submodule.neg_mem _ hx₀X)
      rw [hlx]
      exact Submodule.add_mem _ (X_le_orth_sat F hx₀X) (Submodule.smul_mem _ _ hzo)
    obtain ⟨o, ho⟩ := hF.2 c₀ hc₀
    have hx₀Λ : x₀ ∈ Λ := by
      have : x₀ = l - o • F.fl.z := by rw [smul_O, ho, hlx]; abel
      rw [this]
      exact Λ.sub_mem hl (Λ.smul_mem o hL.1)
    rw [hlx, ← ho, ← smul_O]
    refine Submodule.add_mem _ (Submodule.subset_span (Or.inl (Or.inl ⟨hx₀Λ, hx₀X⟩))) ?_
    refine Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl (Or.inr ?_)))
    rw [Set.mem_singleton_iff, hL.2]
end Formalism.L2.SG.Pf
