-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FuncCalc.abs_calc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:55:06.30482+00:00
-- url     : https://prove2.me/submissions/3e780106-b2a3-4d5c-8fb7-eed2d9be8e03

import Mathlib
import Definitions.hex_e5.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_Friedrichs
import Definitions.hex_8b.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsoluteFourierCoefficients
import Theorems.hex_28.hex_89.Thm_GlobalTheory_CompanionTheory_FuncCalc_circ_inv
import Theorems.hex_87.hex_06.Thm_GlobalTheory_CompanionTheory_FuncCalc_spec_circle
import Theorems.hex_79.hex_be.Thm_GlobalTheory_CompanionTheory_FuncCalc_lift_cont
import Theorems.hex_e2.hex_ad.Thm_GlobalTheory_CompanionTheory_FuncCalc_lift_norm_le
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
open scoped ZeroAtInfty InnerProductSpace ComplexConjugate
open Complex Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FuncCalc
variable {A : Type*} [CStarAlgebra A]
namespace GlobalTheory.CompanionTheory.FuncCalc
theorem _root_.solution (Z : A) (hn : IsStarNormal Z) (hsp : Z - star Z = (-2 * I) • (star Z * Z)) :
    ∃ Φ : C₀(ℝ, ℂ) →L[ℂ] A, (∀ g h, Φ (g * h) = Φ g * Φ h) ∧ (∀ g, Φ (star g) = star (Φ g)) ∧
      (∀ g, ‖Φ g‖ ≤ ‖g‖) ∧
      (∀ g : C₀(ℝ, ℂ), (∀ y, g y = ((1 + y ^ 2)⁻¹ : ℝ)) → Φ g = star Z * Z) ∧
      (∀ g h : C₀(ℝ, ℂ), (∀ y, h y = y * g y) → Z * (Φ h + I • Φ g) = Φ g) ∧
      (∀ S : A, Commute Z S → Commute (star Z) S → ∀ g, Commute (Φ g) S) := by
  have hK := spec_circle Z hn hsp
  have hc : ∀ g, ContinuousOn (lift g) (spectrum ℂ Z) := lift_cont _ hK
  have hcj : ContinuousOn (fun z : ℂ => conj z) (spectrum ℂ Z) := Complex.continuous_conj.continuousOn
  have hb : ∀ g, ‖cfc (lift g) Z‖ ≤ ‖g‖ := fun g =>
    norm_cfc_le (norm_nonneg g) fun z _ => lift_norm_le g z
  let L : C₀(ℝ, ℂ) →ₗ[ℂ] A :=
    { toFun := fun g => cfc (lift g) Z
      map_add' := fun g h => by
        rw [← cfc_add Z (lift g) (lift h) (hc g) (hc h)]
        congr 1
        funext z
        by_cases hz : z = 0 <;> simp [lift, hz]
      map_smul' := fun c g => by
        rw [RingHom.id_apply, ← cfc_smul c (lift g) Z (hc g)]
        congr 1
        funext z
        by_cases hz : z = 0 <;> simp [lift, hz] }
  have hL : ∀ g, L g = cfc (lift g) Z := fun g => rfl
  refine ⟨L.mkContinuous 1 (fun g => by rw [hL, one_mul]; exact hb g), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g h
    simp only [LinearMap.mkContinuous_apply, hL]
    rw [← cfc_mul (lift g) (lift h) Z (hc g) (hc h)]
    congr 1
    funext z
    by_cases hz : z = 0 <;> simp [lift, hz]
  · intro g
    simp only [LinearMap.mkContinuous_apply, hL]
    rw [← cfc_star (lift g) Z]
    congr 1
    funext z
    by_cases hz : z = 0 <;> simp [lift, hz]
  · intro g
    exact hb g
  · intro g hg
    simp only [LinearMap.mkContinuous_apply, hL]
    have h1 : cfc (fun z : ℂ => conj z * z) Z = star Z * Z := by
      rw [cfc_mul (fun z : ℂ => conj z) (fun z : ℂ => z) Z hcj continuousOn_id,
        show cfc (fun z : ℂ => conj z) Z = star Z from cfc_star_id (R := ℂ) Z, cfc_id' ℂ Z]
    rw [← h1]
    refine cfc_congr fun z hz => ?_
    by_cases h0 : z = 0
    · simp [lift, h0]
    · have h3 := circ_inv h0 (hK z hz)
      have hc0 : conj z ≠ 0 := (map_ne_zero _).2 h0
      have h4 : conj z⁻¹ = (yOf z : ℂ) - I := by
        rw [h3]
        simp [sub_eq_add_neg]
      have h5 : ((1 + (yOf z) ^ 2 : ℝ) : ℂ) = z⁻¹ * conj z⁻¹ := by
        rw [h4, h3]
        push_cast
        ring_nf
        simp
        ring
      simp only [lift, h0, if_false, hg]
      rw [Complex.ofReal_inv, h5, map_inv₀]
      field_simp
  · intro g h hh
    simp only [LinearMap.mkContinuous_apply, hL]
    have h1 : Z * (cfc (lift h) Z + I • cfc (lift g) Z) =
        cfc (fun z : ℂ => z * (lift h z + I • lift g z)) Z := by
      rw [cfc_mul (fun z : ℂ => z) (fun z : ℂ => lift h z + I • lift g z) Z continuousOn_id
        ((hc h).add ((hc g).const_smul I)), cfc_id' ℂ Z,
        cfc_add Z (lift h) (fun z : ℂ => I • lift g z) (hc h) ((hc g).const_smul I),
        cfc_smul I (lift g) Z (hc g)]
    rw [h1]
    refine cfc_congr fun z hz => ?_
    by_cases h0 : z = 0
    · simp [lift, h0]
    · have h3 := circ_inv h0 (hK z hz)
      simp only [lift, h0, if_false, hh, smul_eq_mul]
      have h4 : z * ((yOf z : ℂ) + I) = 1 := by
        rw [← h3]
        exact mul_inv_cancel₀ h0
      linear_combination (g (yOf z)) * h4
  · intro S h1 h2 g
    simp only [LinearMap.mkContinuous_apply, hL]
    exact Commute.cfc (𝕜 := ℂ) h1 h2 _
end GlobalTheory.CompanionTheory.FuncCalc
