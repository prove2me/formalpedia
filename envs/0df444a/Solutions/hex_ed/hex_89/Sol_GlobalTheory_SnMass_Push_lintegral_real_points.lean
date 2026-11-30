-- Prove2me | solution 1 for GlobalTheory.SnMass.Push.lintegral_real_points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:19:43.646246+00:00
-- url     : https://prove2.me/submissions/567a3ca7-fce8-43ab-b6b8-7673d851ab40

import Mathlib
import Definitions.hex_7b.hex_88.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NCoords
import Definitions.hex_a9.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralFintypeProd
import Theorems.hex_9f.hex_04.Thm_GlobalTheory_SnMass_Push_lintegral_comp_prod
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
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass
open scoped TensorProduct ENNReal nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.Push
namespace GlobalTheory.SnMass.Push
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (k r : ℕ) (J : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) E) (A : InfinitePlace E → Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (μw : InfinitePlace E → Measure (Mt k r)) (θ : InfinitePlace E → (Ainf F ⊗[F] E →+* ℂ)) (α : Measure (HA (Ainf F) σ J)), IsCMExt F E σ → IsHermND σ J → IsModelAt J A → (∀ w, SigmaFinite (μw w)) → (∀ w, Formalism.MainNotions.StandardLattice.IsInfEmb w.embedding (θ w)) → (∀ B : InfinitePlace E → Set (Mt k r), (∀ w, MeasurableSet (B w)) → MeasurableSet {h : HA (Ainf F) σ J | ∀ w, ∃ b ∈ B w, Matrix.of b * A w = A w * (((HA.mat (Ainf F) σ J h : GL (Fin (2 * r + k + 1)) (Ainf F ⊗[F] E)) : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) (Ainf F ⊗[F] E))).map (θ w)} → α {h | ∀ w, ∃ b ∈ B w, Matrix.of b * A w = A w * (((HA.mat (Ainf F) σ J h : GL (Fin (2 * r + k + 1)) (Ainf F ⊗[F] E)) : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) (Ainf F ⊗[F] E))).map (θ w)} = ∏ w, μw w (B w)) → (∀ w, IsUnit (A w).det) ∧ ∀ Ψ : InfinitePlace E → Mt k r → ℝ≥0∞, (∀ w, Measurable (Ψ w)) → Measurable (fun h : HA (Ainf F) σ J => ∏ w, Ψ w (Matrix.of.symm (A w * (((HA.mat (Ainf F) σ J h : GL (Fin (2 * r + k + 1)) (Ainf F ⊗[F] E)) : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) (Ainf F ⊗[F] E))).map (θ w) * (A w)⁻¹))) ∧ ∫⁻ h, ∏ w, Ψ w (Matrix.of.symm (A w * (((HA.mat (Ainf F) σ J h : GL (Fin (2 * r + k + 1)) (Ainf F ⊗[F] E)) : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) (Ainf F ⊗[F] E))).map (θ w) * (A w)⁻¹)) ∂α = ∏ w, ∫⁻ g, Ψ w g ∂(μw w) := by
  intro F E _ _ _ _ _ σ k r J A μw θ α hcm hJ hA hμ hθ hα
  have hdet : ∀ w, IsUnit (A w).det := by
    intro w
    have h1 := congrArg Matrix.det (hA w)
    have h2 : (J.map w.embedding).det ≠ 0 := by
      have := (w.embedding : E →+* ℂ).map_det J
      rw [RingHom.mapMatrix_apply] at this
      rw [← this]
      exact (map_ne_zero _).2 hJ.2
    rw [← h1, Matrix.det_mul] at h2
    exact isUnit_iff_ne_zero.2 (right_ne_zero_of_mul h2)
  refine ⟨hdet, fun Ψ hΨ => ?_⟩
  haveI : IsModuleTopology (Ainf F) (Ainf F ⊗[F] E) := ⟨rfl⟩
  haveI : BorelSpace (HA (Ainf F) σ J) := ⟨rfl⟩
  have hc : ∀ w, Continuous (θ w) := fun w =>
    IsModuleTopology.continuous_of_ringHom (R := Ainf F) (θ w) (hθ w).2
  let m : HA (Ainf F) σ J → Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) (Ainf F ⊗[F] E) :=
    fun h => (HA.mat (Ainf F) σ J h : GL (Fin (2 * r + k + 1)) (Ainf F ⊗[F] E))
  have hmc : Continuous m := Units.continuous_val.comp continuous_subtype_val
  let ρ : HA (Ainf F) σ J → InfinitePlace E → Mt k r := fun h w =>
    Matrix.of.symm (A w * (m h).map (θ w) * (A w)⁻¹)
  have hρc : Continuous ρ := continuous_pi fun w =>
    ((continuous_const.matrix_mul (hmc.matrix_map (hc w))).matrix_mul continuous_const :
      Continuous fun h => A w * (m h).map (θ w) * (A w)⁻¹)
  have hρ : Measurable ρ := hρc.measurable
  refine lintegral_comp_prod α ρ hρ (fun B hB => ?_) Ψ hΨ
  have hs : {h : HA (Ainf F) σ J | ∀ w, ∃ b ∈ B w, Matrix.of b * A w = A w * (m h).map (θ w)} =
      ρ ⁻¹' Set.pi Set.univ B := by
    ext h
    simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_univ_pi]
    refine forall_congr' fun w => ⟨?_, fun hw => ⟨_, hw, ?_⟩⟩
    · rintro ⟨b, hb, e⟩
      have : ρ h w = b := by
        simp only [ρ]
        rw [← e, Matrix.mul_nonsing_inv_cancel_right _ _ (hdet w), Equiv.symm_apply_apply]
      rwa [this]
    · simp only [ρ]
      rw [Equiv.apply_symm_apply, Matrix.nonsing_inv_mul_cancel_right _ _ (hdet w)]
  rw [← hs]
  refine hα B hB ?_
  rw [hs]
  exact hρ (MeasurableSet.univ_pi hB)
end GlobalTheory.SnMass.Push
