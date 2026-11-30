-- Prove2me | solution 1 for Formalism.MainNotions.BridgeCSchur.schur_selfAdjoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T08:33:11.372189+00:00
-- url     : https://prove2.me/submissions/38bafb52-bd6e-46b7-b74a-8465b96f7fc7

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCSchur
open Formalism.MainNotions.S
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
namespace Formalism.MainNotions.BridgeCSchur
theorem _root_.solution (𝒰 : Set (H →L[ℂ] H))
    (hirr : ∀ S : Submodule ℂ H, IsClosed (S : Set H) → (∀ U ∈ 𝒰, ∀ v ∈ S, U v ∈ S) → S = ⊥ ∨ S = ⊤)
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hcomm : ∀ U ∈ 𝒰, Commute A U) : ∃ c : ℝ, A = (c : ℂ) • (1 : H →L[ℂ] H) := by
  rcases subsingleton_or_nontrivial H with hH | hH
  · exact ⟨0, by
      ext x
      exact Subsingleton.elim _ _⟩
  haveI : Nontrivial (H →L[ℂ] H) := by
    obtain ⟨e, he⟩ := exists_ne (0 : H)
    exact ⟨⟨0, 1, fun h0 => he (by simpa using (congrArg (fun T : H →L[ℂ] H => T e) h0).symm)⟩⟩
  have hcom : ∀ (φ : ℝ → ℝ), ∀ U ∈ 𝒰, Commute (cfc φ A) U := by
    intro φ U hU
    first
    | exact (hcomm U hU).cfc_real φ
    | exact Commute.cfc_real (hcomm U hU) φ
    | exact (hcomm U hU).cfc (by rw [hA.star_eq]; exact hcomm U hU) φ
  have hne0 : ∀ (φ : ℝ → ℝ) (u : ℝ), Continuous φ → u ∈ spectrum ℝ A → φ u ≠ 0 → cfc φ A ≠ 0 := by
    intro φ u hφ hu hφu h0
    have hmem : φ u ∈ spectrum ℝ (cfc φ A) := by
      first
      | (rw [cfc_map_spectrum φ A hA hφ.continuousOn]; exact ⟨u, hu, rfl⟩)
      | (rw [cfc_map_spectrum φ A]; exact ⟨u, hu, rfl⟩)
    rw [h0, spectrum.zero_eq, Set.mem_singleton_iff] at hmem
    exact hφu hmem
  have hsub : (spectrum ℝ A).Subsingleton := by
    intro s hs t ht
    by_contra hst
    have hδ : 0 < |s - t| / 2 := by
      have : 0 < |s - t| := abs_pos.2 (sub_ne_zero.2 hst)
      linarith
    have key : ∀ f g : ℝ → ℝ, Continuous f → Continuous g → (∀ x, f x * g x = 0) →
        f s ≠ 0 → g t ≠ 0 → False := by
      intro f g hf hg hfg hfs hgt
      have hF0 : cfc f A ≠ 0 := hne0 f s hf hs hfs
      have hG0 : cfc g A ≠ 0 := hne0 g t hg ht hgt
      have hz : (fun x => f x * g x) = fun _ => (0 : ℝ) := funext hfg
      have hFG : cfc f A * cfc g A = 0 := by
        first
        | rw [← cfc_mul f g A hf.continuousOn hg.continuousOn, hz, cfc_const (0 : ℝ) A hA, map_zero]
        | rw [← cfc_mul f g A, hz, cfc_const (0 : ℝ) A hA, map_zero]
      let K : Submodule ℂ H := LinearMap.ker ((cfc f A : H →L[ℂ] H) : H →ₗ[ℂ] H)
      have hKc : IsClosed (K : Set H) := (cfc f A).isClosed_ker
      have hKi : ∀ U ∈ 𝒰, ∀ v ∈ K, U v ∈ K := by
        intro U hU v hv
        have hv' : cfc f A v = 0 := LinearMap.mem_ker.1 hv
        apply LinearMap.mem_ker.2
        show cfc f A (U v) = 0
        have hc := congrArg (fun T : H →L[ℂ] H => T v) (hcom f U hU).eq
        simp only [ContinuousLinearMap.mul_apply] at hc
        rw [hc, hv', map_zero]
      rcases hirr K hKc hKi with hbot | htop
      · apply hG0
        ext y
        have hy : cfc g A y ∈ K := by
          apply LinearMap.mem_ker.2
          show cfc f A (cfc g A y) = 0
          rw [← ContinuousLinearMap.mul_apply, hFG, ContinuousLinearMap.zero_apply]
        rw [hbot, Submodule.mem_bot] at hy
        rw [hy, ContinuousLinearMap.zero_apply]
      · apply hF0
        ext y
        have hy : y ∈ K := by
          rw [htop]
          exact Submodule.mem_top
        rw [ContinuousLinearMap.zero_apply]
        exact LinearMap.mem_ker.1 hy
    have hfc : Continuous fun x : ℝ => max 0 (|s - t| / 2 - |x - s|) := by
      first
      | fun_prop
      | exact continuous_const.max (continuous_const.sub (continuous_id.sub continuous_const).abs)
    have hgc : Continuous fun x : ℝ => max 0 (|s - t| / 2 - |x - t|) := by
      first
      | fun_prop
      | exact continuous_const.max (continuous_const.sub (continuous_id.sub continuous_const).abs)
    refine key _ _ hfc hgc (fun x => ?_) ?_ ?_
    · have hst' : |s - t| ≤ |x - s| + |x - t| := by
        have h3 := abs_sub_le s x t
        rw [abs_sub_comm s x] at h3
        exact h3
      by_cases h1 : |s - t| / 2 ≤ |x - s|
      · rw [max_eq_left (show |s - t| / 2 - |x - s| ≤ 0 by linarith), zero_mul]
      · push_neg at h1
        rw [max_eq_left (show |s - t| / 2 - |x - t| ≤ 0 by linarith), mul_zero]
    · show max 0 (|s - t| / 2 - |s - s|) ≠ 0
      rw [sub_self, abs_zero, sub_zero, max_eq_right hδ.le]
      exact hδ.ne'
    · show max 0 (|s - t| / 2 - |t - t|) ≠ 0
      rw [sub_self, abs_zero, sub_zero, max_eq_right hδ.le]
      exact hδ.ne'
  have hne : (spectrum ℝ A).Nonempty := by
    first
    | exact CFC.spectrum_nonempty ℝ A hA
    | exact CFC.spectrum_nonempty ℝ A
  obtain ⟨c, hc⟩ := hne
  refine ⟨c, ?_⟩
  have h1 : cfc (fun x : ℝ => x) A = cfc (fun _ : ℝ => c) A :=
    cfc_congr (fun x hx => hsub hx hc)
  rw [cfc_id' ℝ A hA, cfc_const c A hA, Algebra.algebraMap_eq_smul_one] at h1
  rw [h1]
  first
  | exact (Complex.coe_smul c (1 : H →L[ℂ] H)).symm
  | exact RCLike.real_smul_eq_coe_smul (K := ℂ) c (1 : H →L[ℂ] H)
  | simp
end Formalism.MainNotions.BridgeCSchur
