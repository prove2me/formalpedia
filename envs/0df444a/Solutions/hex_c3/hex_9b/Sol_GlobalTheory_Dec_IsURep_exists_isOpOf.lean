-- Prove2me | solution 1 for GlobalTheory.Dec.IsURep.exists_isOpOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:25:48.605057+00:00
-- url     : https://prove2.me/submissions/be0483b2-66c4-4b90-9576-5c760b092015

import Mathlib
import Definitions.hex_43.hex_20.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PosPartUnitaryMul
import Definitions.hex_5b.hex_55.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_HermitianFormUnitaryOneOne
import Theorems.hex_c9.hex_3b.Thm_GlobalTheory_Dec_IsURep_integrable_coef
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.Dec
namespace GlobalTheory.Dec
namespace IsURep
theorem _root_.solution {G H : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [OpensMeasurableSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {π : G → (H →L[ℂ] H)} (hπ : IsURep π) {μ : Measure G} {φ : G → ℂ} (hφ : Integrable φ μ) :
    ∃ T : H →L[ℂ] H, IsOpOf μ π φ T ∧ ‖T‖ ≤ ∫ g, ‖φ g‖ ∂μ := by
  have hI : ∀ x y, Integrable (fun g => φ g * ⟪x, π g y⟫_ℂ) μ := hπ.integrable_coef hφ
  have hC : 0 ≤ ∫ g, ‖φ g‖ ∂μ := integral_nonneg fun _ => norm_nonneg _
  have hbound : ∀ x y, ‖∫ g, φ g * ⟪x, π g y⟫_ℂ ∂μ‖ ≤ (∫ g, ‖φ g‖ ∂μ) * ‖x‖ * ‖y‖ := by
    intro x y
    calc ‖∫ g, φ g * ⟪x, π g y⟫_ℂ ∂μ‖ ≤ ∫ g, ‖φ g * ⟪x, π g y⟫_ℂ‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ g, ‖φ g‖ * (‖x‖ * ‖y‖) ∂μ := by
          refine integral_mono (hI x y).norm (hφ.norm.mul_const _) fun g => ?_
          simp only [norm_mul]
          gcongr
          calc ‖⟪x, π g y⟫_ℂ‖ ≤ ‖x‖ * ‖π g y‖ := norm_inner_le_norm _ _
            _ = ‖x‖ * ‖y‖ := by rw [hπ.2.2.1]
      _ = (∫ g, ‖φ g‖ ∂μ) * ‖x‖ * ‖y‖ := by rw [integral_mul_const]; ring
  let B0 : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ := LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun x y => ∫ g, φ g * ⟪x, π g y⟫_ℂ ∂μ)
    (fun x x' y => by
      simp only [inner_add_left, mul_add]
      exact integral_add (hI x y) (hI x' y))
    (fun c x y => by
      simp only [inner_smul_left, smul_eq_mul]
      rw [← integral_const_mul]
      congr 1
      funext g
      ring)
    (fun x y y' => by
      simp only [map_add, inner_add_right, mul_add]
      exact integral_add (hI x y) (hI x y'))
    (fun c x y => by
      simp only [map_smul, inner_smul_right, smul_eq_mul, RingHom.id_apply]
      rw [← integral_const_mul]
      congr 1
      funext g
      ring)
  let B : H →L⋆[ℂ] H →L[ℂ] ℂ := B0.mkContinuous₂ (∫ g, ‖φ g‖ ∂μ) fun x y => hbound x y
  let T : H →L[ℂ] H := ContinuousLinearMap.adjoint (InnerProductSpace.continuousLinearMapOfBilin B)
  have hT : ∀ x y, ⟪x, T y⟫_ℂ = ∫ g, φ g * ⟪x, π g y⟫_ℂ ∂μ := by
    intro x y
    simp only [T, ContinuousLinearMap.adjoint_inner_right,
      InnerProductSpace.continuousLinearMapOfBilin_apply]
    rfl
  refine ⟨T, ⟨hφ, hT⟩, ContinuousLinearMap.opNorm_le_bound _ hC fun y => ?_⟩
  have key : ‖T y‖ * ‖T y‖ ≤ (∫ g, ‖φ g‖ ∂μ) * ‖T y‖ * ‖y‖ := by
    calc ‖T y‖ * ‖T y‖ = RCLike.re ⟪T y, T y⟫_ℂ := (inner_self_eq_norm_mul_norm (T y)).symm
      _ ≤ ‖⟪T y, T y⟫_ℂ‖ := RCLike.re_le_norm _
      _ ≤ _ := by rw [hT]; exact hbound _ _
  rcases (norm_nonneg (T y)).eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · nlinarith
end IsURep
end GlobalTheory.Dec
