-- Prove2me | solution 1 for GlobalTheory.SUVol.LieMeas.abs_det_re_trace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:02:46.901051+00:00
-- url     : https://prove2.me/submissions/3d84a3ca-f07b-4e39-a21c-27e50becd04a

import Mathlib
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_50.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentHaarRealSUOfMap
import Definitions.hex_ec.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannianVolumeLieBasis
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e0.hex_40.Thm_GlobalTheory_T_unitary_lie_algebra_spanned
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
open GlobalTheory GlobalTheory.SUVol GlobalTheory.SUVol.LieMeas
open MeasureTheory Matrix
open scoped ENNReal
namespace GlobalTheory.SUVol.LieMeas
theorem _root_.solution {r : ℕ} (D : Matrix (Fin r) (Fin r) ℂ) (hD : D * D = 1)
    (hDc : D.map (starRingEnd ℂ) = D)
    (Y : Fin (r ^ 2 - 1) → Matrix (Fin r) (Fin r) ℂ) (hli : LinearIndependent ℝ Y)
    (hY : ∀ i, (Y i)ᵀ * D + D * (Y i).map (starRingEnd ℂ) = 0 ∧ (Y i).trace = 0) :
    |(Matrix.of fun i j => (trace (Y i * (Y j)ᴴ)).re).det| =
      ‖(Matrix.of fun i j => trace (Y i * Y j)).det‖ := by
  have hdet : D.det ≠ 0 := by
    intro h; have := congrArg Matrix.det hD; simp [h] at this
  have hH : ∀ i, (Y i)ᴴ = -(D * Y i * D) := by
    intro i
    have h1 : (Y i)ᵀ = -(D * (Y i).map (starRingEnd ℂ) * D) := by
      rw [← neg_mul, ← eq_neg_of_add_eq_zero_left (hY i).1, Matrix.mul_assoc, hD, Matrix.mul_one]
    have h2 : (Y i)ᴴ = ((Y i)ᵀ).map (starRingEnd ℂ) := rfl
    rw [h2, h1, Matrix.map_neg _ (map_neg _), Matrix.map_mul, Matrix.map_mul, hDc]
    congr 3
    ext a b; simp
  have hspan : ∀ j, (Y j)ᴴ ∈ Submodule.span ℝ (Set.range Y) := by
    intro j
    refine GlobalTheory.T.unitary_lie_algebra_spanned D hdet Y hli hY _ ?_ (by rw [trace_conjTranspose, (hY j).2, star_zero])
    have e1 : ((Y j)ᴴ)ᵀ = (Y j).map (starRingEnd ℂ) := rfl
    have e2 : ((Y j)ᴴ).map (starRingEnd ℂ) = (Y j)ᵀ := by ext a b; simp
    have := congrArg (fun M => D * M * D) (hY j).1
    simp only [mul_add, add_mul, mul_zero, zero_mul, ← Matrix.mul_assoc, hD, Matrix.one_mul] at this
    rw [Matrix.mul_assoc _ D D, hD, Matrix.mul_one] at this
    rw [e1, e2, add_comm, this]
  choose θ hθ using fun j => (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hspan j)
  have hsq : Matrix.of θ * Matrix.of θ = 1 := by
    ext j k
    have h1 : Y j = ∑ k, (Matrix.of θ * Matrix.of θ) j k • Y k := by
      conv_lhs => rw [← conjTranspose_conjTranspose (Y j), ← hθ j, conjTranspose_sum]
      simp only [conjTranspose_smul, star_trivial, ← hθ, Finset.smul_sum, smul_smul, Matrix.mul_apply,
        Finset.sum_smul, Matrix.of_apply]
      exact Finset.sum_comm
    have h2 : ∑ k, ((Matrix.of θ * Matrix.of θ) j k - (1 : Matrix _ _ ℝ) j k) • Y k = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, ← h1]
      simp [Matrix.one_apply]
    exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hli _ h2 k)
  have hreal : ∀ i j, ((trace (Y i * Y j)).re : ℂ) = trace (Y i * Y j) := by
    intro i j
    refine Complex.conj_eq_iff_re.1 ?_
    change star _ = _
    rw [← trace_conjTranspose, conjTranspose_mul, hH, hH, neg_mul_neg]
    calc _ = trace (D * (Y j * (D * D) * Y i * D)) := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [trace_mul_comm, hD, Matrix.mul_one, Matrix.mul_assoc, hD, Matrix.mul_one, trace_mul_comm]
  have hB : (Matrix.of fun i j => trace (Y i * Y j)) =
      (Matrix.of fun i j => (trace (Y i * Y j)).re).map Complex.ofRealHom := by
    ext i j; exact (hreal i j).symm
  have hM : (Matrix.of fun i j => (trace (Y i * (Y j)ᴴ)).re) =
      (Matrix.of fun i j => (trace (Y i * Y j)).re) * (Matrix.of θ)ᵀ := by
    ext i j
    rw [Matrix.of_apply, ← hθ j]
    simp [Matrix.mul_apply, Finset.mul_sum, trace_sum, mul_comm]
  have habs : |(Matrix.of θ).det| = 1 := by
    have h2 : |(Matrix.of θ).det| * |(Matrix.of θ).det| = 1 := by rw [← abs_mul, ← det_mul, hsq, det_one, abs_one]
    rcases mul_self_eq_one_iff.mp h2 with h | h
    · exact h
    · have := abs_nonneg (Matrix.of θ).det; linarith
  rw [hM, det_mul, det_transpose, abs_mul, habs, mul_one, hB, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  simp
end GlobalTheory.SUVol.LieMeas
