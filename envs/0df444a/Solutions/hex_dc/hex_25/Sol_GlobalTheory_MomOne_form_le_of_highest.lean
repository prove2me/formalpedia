-- Prove2me | solution 1 for GlobalTheory.MomOne.form_le_of_highest
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:09:06.452135+00:00
-- url     : https://prove2.me/submissions/99000619-ac9e-4b1a-ad96-d6be28683532

import Mathlib
import Definitions.hex_d6.hex_7b.Def_Formalism_PeriodIntegrals_IsLowUnitH
import Definitions.hex_43.hex_20.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LowerSmoothStability_ExistsFinStableOfMemSSup
import Definitions.hex_3d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CayleyExistsAndAny
import Definitions.hex_19.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralLeOfHighest
import Theorems.hex_15.hex_c9.Thm_GlobalTheory_MomOne_proj_comm
import Theorems.hex_9e.hex_d5.Thm_GlobalTheory_MomOne_isWtOn_smul
import Theorems.hex_31.hex_a6.Thm_GlobalTheory_MomOne_norm_normalise
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_81.hex_70.Thm_GlobalTheory_CayleyChoice_Kset_sub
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
open Matrix MeasureTheory
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.MomOne
open PI.UpqRep
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {τ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace GlobalTheory.MomOne
theorem _root_.solution (hτ : IsURepOn (UJset ε) τ) (Λ : Fin n → ℝ) (V : Submodule ℂ H) [FiniteDimensional ℂ V]
    (hVs : IsKStableOn ε τ V) (hV : V ≤ sSup {S | IsKTypeOf ε τ Λ S}) (N : H → ℝ)
    (hpar : ∀ x ∈ V, ∀ y ∈ V, N (x + y) + N (x - y) = 2 * N x + 2 * N y)
    (hsm : ∀ (a : ℂ), ∀ x ∈ V, N (a • x) = ‖a‖ ^ 2 * N x) (hcont : Continuous fun v : V => N v)
    (hinv : ∀ g ∈ Kset ε, ∀ x ∈ V, N (τ g x) = N x) (C : ℝ)
    (hw : ∀ S : Submodule ℂ H, S ≤ V → IsKStableOn ε τ S →
      (∀ (μ : Fin n → ℝ) (v : H), v ∈ S → v ≠ 0 → IsWtOn (Kset ε) τ μ v → CDom ε μ Λ) →
      ∀ v ∈ S, ‖v‖ = 1 → IsWtOn (Kset ε) τ Λ v → N v ≤ C) :
    ∀ w ∈ V, ‖w‖ = 1 → N w ≤ C := by
  intro w hwV hw1
  obtain ⟨v0, hv0, hmax⟩ := (isCompact_sphere (0 : V) 1).exists_isMaxOn
    ⟨⟨w, hwV⟩, by simpa using hw1⟩ hcont.continuousOn
  have hv1 : ‖(v0 : H)‖ = 1 := by simpa using hv0
  set c := N v0 with hc
  have hunit : ∀ x ∈ V, ‖x‖ = 1 → N x ≤ c := fun x hx h1 =>
    hmax (a := ⟨x, hx⟩) (by simpa using h1)
  have hN0 : N 0 = 0 := by simpa using hsm 0 0 V.zero_mem
  have hle : ∀ x ∈ V, N x ≤ c * ‖x‖ ^ 2 := by
    intro x hx
    by_cases h0 : x = 0
    · simp [h0, hN0]
    · have h1 := hunit _ (V.smul_mem _ hx) (norm_normalise h0)
      rw [hsm _ x hx, Complex.norm_real, norm_inv, norm_norm, inv_pow] at h1
      have hp : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.2 h0) 2
      rwa [inv_mul_le_iff₀ hp, mul_comm] at h1
  let M : Submodule ℂ H :=
    { carrier := {x | x ∈ V ∧ N x = c * ‖x‖ ^ 2}
      zero_mem' := ⟨V.zero_mem, by simp [hN0]⟩
      add_mem' := by
        rintro x y ⟨hx, ex⟩ ⟨hy, ey⟩
        refine ⟨V.add_mem hx hy, le_antisymm (hle _ (V.add_mem hx hy)) ?_⟩
        have h1 := hpar x hx y hy
        have h2 := hle _ (V.sub_mem hx hy)
        have h3 := parallelogram_law_with_norm ℂ x y
        have h4 : c * ‖x + y‖ ^ 2 + c * ‖x - y‖ ^ 2 = 2 * (c * ‖x‖ ^ 2) + 2 * (c * ‖y‖ ^ 2) := by
          simp only [sq] at h3 ⊢
          linear_combination c * h3
        linarith
      smul_mem' := by
        rintro a x ⟨hx, ex⟩
        refine ⟨V.smul_mem a hx, ?_⟩
        rw [hsm a x hx, ex, norm_smul]; ring }
  have hMV : M ≤ V := fun x hx => hx.1
  haveI : FiniteDimensional ℂ M := Submodule.finiteDimensional_of_le hMV
  have hMs : IsKStableOn ε τ M := by
    rintro g hg x ⟨hx, ex⟩
    exact ⟨hVs g hg x hx, by rw [hinv g hg x hx, ex, hτ.2.1 g (GlobalTheory.CayleyChoice.Kset_sub hg)]⟩
  set P : H →ₗ[ℂ] H := (M.starProjection : H →ₗ[ℂ] H) with hP
  have hPc : ∀ g ∈ Kset ε, ∀ x, P (τ g x) = τ g (P x) := fun g hg x => proj_comm hτ M hMs hg x
  have hPM : ∀ x, P x ∈ M := fun x => M.starProjection_apply_mem x
  have hker : ∀ S : Submodule ℂ H, IsKStableOn ε τ S → IsKStableOn ε τ (S ⊓ LinearMap.ker P) := by
    rintro S hS g hg x ⟨hx, hx0⟩
    refine ⟨hS g hg x hx, ?_⟩
    have hx0' : P x = 0 := hx0
    show P (τ g x) = 0
    rw [hPc g hg, hx0', map_zero]
  have hex : ∃ S, IsKTypeOf ε τ Λ S ∧ S ⊓ LinearMap.ker P = ⊥ := by
    by_contra hne
    push Not at hne
    have h1 : sSup {S | IsKTypeOf ε τ Λ S} ≤ LinearMap.ker P := by
      refine sSup_le fun S hS => ?_
      have := (hS.2.2.1 _ inf_le_left (hker S hS.2.1)).resolve_left (hne S hS)
      rw [← this]; exact inf_le_right
    have h2 : P v0 = 0 := h1 (hV v0.2)
    have h3 : P v0 = v0 := Submodule.starProjection_eq_self_iff.2 ⟨v0.2, by rw [hv1]; simp [hc]⟩
    rw [h3] at h2
    rw [h2] at hv1
    simp at hv1
  obtain ⟨S, ⟨-, hSs, -, ⟨v, hvS, hv0', hvw⟩, hcd⟩, hinj⟩ := hex
  have hz : ∀ x ∈ S, P x = 0 → x = 0 := fun x hx h0 => by
    have : x ∈ S ⊓ LinearMap.ker P := ⟨hx, h0⟩
    rwa [hinj, Submodule.mem_bot] at this
  have hPv : P v ≠ 0 := fun h0 => hv0' (hz v hvS h0)
  have hmapM : S.map P ≤ M := by
    rintro _ ⟨x, -, rfl⟩; exact hPM x
  have hu : ((‖P v‖⁻¹ : ℝ) : ℂ) • P v ∈ S.map P := Submodule.smul_mem _ _ ⟨v, hvS, rfl⟩
  have key := hw (S.map P) (hmapM.trans hMV) ?_ ?_ _ hu (norm_normalise hPv) (isWtOn_smul ?_ _)
  · have e := (hmapM hu).2
    rw [norm_normalise hPv, one_pow, mul_one] at e
    rw [e] at key
    exact (hunit w hwV hw1).trans key
  · rintro g hg _ ⟨x, hx, rfl⟩
    exact ⟨τ g x, hSs g hg x hx, hPc g hg x⟩
  · rintro μ _ ⟨x, hx, rfl⟩ h0 hwt
    refine hcd μ x hx (by rintro rfl; simp at h0) fun θ hθ => ?_
    rw [← sub_eq_zero]
    refine hz _ (S.sub_mem (hSs _ hθ x hx) (S.smul_mem _ hx)) ?_
    rw [map_sub, map_smul, hPc _ hθ, hwt θ hθ, sub_self]
  · intro θ hθ
    rw [← hPc _ hθ, hvw θ hθ, map_smul]
end GlobalTheory.MomOne
