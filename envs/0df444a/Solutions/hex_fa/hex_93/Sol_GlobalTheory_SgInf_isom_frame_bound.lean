-- Prove2me | solution 1 for GlobalTheory.SgInf.isom_frame_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:13:13.63237+00:00
-- url     : https://prove2.me/submissions/f9144ba4-0b90-4724-b831-70cfd8643d2c

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_01.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RegularPosCompl
import Definitions.hex_29.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelRegionNormBound
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_4f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsometryOpNormBoundedByTwoFrames
import Theorems.hex_a3.hex_dd.Thm_GlobalTheory_SgInf_IsomBound_core
import Theorems.hex_0d.hex_72.Thm_GlobalTheory_SgInf_continuousOn_isomConst
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_ad.Thm_Formalism_QuantumDeterminants_hpkFacts
import Theorems.hex_a3.hex_d0.Thm_GlobalTheory_SgInf_FrameBound_eucl_eq
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_SgInf_FrameBound_eucl_nonneg
import Theorems.hex_9d.hex_a2.Thm_GlobalTheory_SgInf_regular_pos_compl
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
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.SgInf
open IsomBound FrameBound
variable {k r : ℕ}
namespace GlobalTheory.SgInf
theorem _root_.solution : ∀ (k r : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ) (C : Set (Mat k r)), inWb k r z → inWb k r z' → 0 < Tz k r z → 0 < Tz k r z' → IsCompact C → (∀ γ ∈ C, γ ∈ GG k r ∧ Gf k r z z' γ ≠ 0) → ∃ C0 : ℝ, ∀ γ ∈ C, ∀ s ∈ GG k r, ∀ B : ℝ, 1 ≤ B → (∀ i, eucl (s *ᵥ gramVec k r z z' γ i) ≤ B) → opn s ≤ C0 * B ^ 2 := by
  intro k r z z' C hz hz' hT hT' hC hreg
  have hR := fun γ (hγ : γ ∈ C) =>
    regular_pos_compl k r z z' γ hz hz' hT hT' (hreg γ hγ).1 (hreg γ hγ).2
  obtain ⟨C0, hC0⟩ := hC.exists_bound_of_continuousOn
    (continuousOn_isomConst z z' C fun γ hγ => (hR γ hγ).2.2.1)
  refine ⟨C0, fun γ hγ s hs B hB1 hB => ?_⟩
  obtain ⟨hH1, hH2, -⟩ := hpkFacts k r
  set N := ∑ i, ∑ j, ‖(gramM k r z z' γ)⁻¹ i j‖ with hN
  set M := ∑ i, eucl (gramVec k r z z' γ i) with hM
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun i _ => eucl_nonneg _
  have hMi : ∀ i, eucl (gramVec k r z z' γ i) ≤ M := fun i =>
    Finset.single_le_sum (f := fun i => eucl (gramVec k r z z' γ i)) (fun _ _ => eucl_nonneg _)
      (Finset.mem_univ i)
  have hTi : gram (Hpk k r) (gramVec k r z z' γ) * (gramM k r z z' γ)⁻¹ = 1 := by
    have e : gram (Hpk k r) (gramVec k r z z' γ) = gramM k r z z' γ := rfl
    rw [e]; exact mul_nonsing_inv _ (hR γ hγ).2.2.1
  have hpos : ∀ y, (∀ i, herm (Hpk k r) y (gramVec k r z z' γ i) = 0) →
      0 ≤ (herm (Hpk k r) y y).re := fun y hy => by
    by_cases h0 : y = 0
    · subst h0; simp [herm]
    · exact ((hR γ hγ).2.2.2 y h0 hy).le
  have key := fun u => core hH1 hH2 (gramVec k r z z' γ) (gramM k r z z' γ)⁻¹ hTi hpos M hM0 hMi s hs
    B hB1 hB u
  have eK : isomConst z z' γ = N * M + (1 + N) * (1 + N * M ^ 2) := rfl
  have hK0 : 0 ≤ isomConst z z' γ := by
    rw [eK]
    exact add_nonneg (mul_nonneg hN0 hM0) (mul_nonneg (add_nonneg zero_le_one hN0)
      (add_nonneg zero_le_one (mul_nonneg hN0 (sq_nonneg _))))
  have hK : isomConst z z' γ ≤ C0 := (le_abs_self _).trans (Real.norm_eq_abs _ ▸ hC0 γ hγ)
  have hB0 : 0 ≤ B ^ 2 := sq_nonneg _
  have hopn : opn s ≤ isomConst z z' γ * B ^ 2 := by
    unfold opn
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hK0 hB0) fun x => ?_
    have h := key (WithLp.ofLp x)
    have e1 : eucl (s *ᵥ WithLp.ofLp x) = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) s x‖ := by rw [eucl_eq]; rfl
    have e2 : eucl (WithLp.ofLp x) = ‖x‖ := by rw [eucl_eq]
    rw [e1, e2] at h
    rw [eK]
    exact h
  exact hopn.trans (mul_le_mul_of_nonneg_right hK hB0)
end GlobalTheory.SgInf
