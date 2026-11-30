-- Prove2me | solution 1 for GlobalTheory.SchurOrth.schur_orthogonality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:14:18.376814+00:00
-- url     : https://prove2.me/submissions/438d8060-f517-4d73-b5c2-9f1690a4bf14

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_77.hex_16.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HilbertSchurUnitaryIrreducibleScalarStatement
import Definitions.hex_61.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SchurOrthogonalityIndefiniteUnitaryGroup
import Theorems.hex_c6.hex_3d.Thm_GlobalTheory_SchurOrth_exists_coefMap
import Theorems.hex_94.hex_5c.Thm_GlobalTheory_SchurOrth_inner_rep
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_36.hex_85.Thm_GlobalTheory_T_hilbert_schur_unitary_irreducible_scalar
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
open Formalism.MainNotions.S Matrix MeasureTheory
open scoped InnerProductSpace
open GlobalTheory
open GlobalTheory.SchurOrth
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {G : Type} [Group G] [MeasurableSpace G] {μ : Measure G}
namespace GlobalTheory.SchurOrth
theorem _root_.solution [Nontrivial H] [TopologicalSpace G] [MeasurableMul G] [MeasurableInv G]
    [μ.IsOpenPosMeasure] [μ.IsMulRightInvariant] [μ.IsInvInvariant]
    (π : G →* (H →L[ℂ] H)) (hπ : ∀ g v, ‖π g v‖ = ‖v‖) (hc : ∀ v, Continuous fun g => π g v)
    (hirr : ∀ S : Submodule ℂ H, IsClosed (S : Set H) → (∀ g, ∀ v ∈ S, π g v ∈ S) → S = ⊥ ∨ S = ⊤)
    (h : ∀ v w : H, MemLp (fun g => ⟪w, π g v⟫_ℂ) 2 μ) :
    ∃ d : ℝ, 0 < d ∧ ∀ v w v' w' : H,
      Integrable (fun g => ⟪w, π g v⟫_ℂ * star ⟪w', π g v'⟫_ℂ) μ ∧
      ∫ g, ⟪w, π g v⟫_ℂ * star ⟪w', π g v'⟫_ℂ ∂μ = ⟪v', v⟫_ℂ * ⟪w, w'⟫_ℂ / (d : ℂ) := by
  choose T hT using fun w => exists_coefMap (μ := μ) π w (fun v => h v w)
  let I : H → H → H → H → ℂ := fun v w v' w' => ∫ g, ⟪w, π g v⟫_ℂ * star ⟪w', π g v'⟫_ℂ ∂μ
  have hae : ∀ v w v' w', (fun g => ⟪(T w' v' : G → ℂ) g, (T w v : G → ℂ) g⟫_ℂ) =ᵐ[μ]
      fun g => ⟪w, π g v⟫_ℂ * star ⟪w', π g v'⟫_ℂ := by
    intro v w v' w'
    filter_upwards [hT w v, hT w' v'] with g h1 h2
    rw [h1, h2, RCLike.inner_apply]
    rfl
  have hint : ∀ v w v' w', Integrable (fun g => ⟪w, π g v⟫_ℂ * star ⟪w', π g v'⟫_ℂ) μ :=
    fun v w v' w' => (L2.integrable_inner (𝕜 := ℂ) (T w' v') (T w v)).congr (hae v w v' w')
  have hI : ∀ v w v' w',
      ⟪v', ((ContinuousLinearMap.adjoint (T w')).comp (T w)) v⟫_ℂ = I v w v' w' := by
    intro v w v' w'
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, L2.inner_def]
    exact integral_congr_ae (hae v w v' w')
  have hsc : ∀ w w', ∃ c : ℂ, ∀ v v', I v w v' w' = c * ⟪v', v⟫_ℂ := by
    intro w w'
    obtain ⟨c, hc⟩ := GlobalTheory.T.hilbert_schur_unitary_irreducible_scalar H G π hπ hirr
      ((ContinuousLinearMap.adjoint (T w')).comp (T w)) (by
        intro g
        ext v
        refine ext_inner_left ℂ fun v' => ?_
        rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, inner_rep π hπ, hI, hI]
        simp only [I]
        rw [← integral_mul_right_eq_self _ g]
        congr 1
        ext x
        rw [← ContinuousLinearMap.mul_apply (π (x * g)) (π g⁻¹), ← map_mul, mul_inv_cancel_right,
          map_mul, ContinuousLinearMap.mul_apply])
    refine ⟨c, fun v v' => ?_⟩
    rw [← hI, hc]
    simp [inner_smul_right]
  choose c hcI using hsc
  have hsym : ∀ v w v' w', I v w v' w' = I w' v' w v := by
    intro v w v' w'
    simp only [I]
    rw [← integral_inv_eq_self]
    congr 1
    ext x
    rw [inner_rep π hπ x⁻¹, inner_rep π hπ x⁻¹, inv_inv, mul_comm]
    simp [inner_conj_symm]
  obtain ⟨u, hu⟩ : ∃ u : H, ‖u‖ = 1 := exists_norm_eq H zero_le_one
  have huu : ⟪u, u⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu]; simp
  have hpt : ∀ g, ⟪u, π g u⟫_ℂ * star ⟪u, π g u⟫_ℂ = ((‖⟪u, π g u⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    intro g
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hpos : 0 < ∫ g, ‖⟪u, π g u⟫_ℂ‖ ^ 2 ∂μ := by
    refine integral_pos_of_integrable_nonneg_nonzero (x := 1) ?_ ?_ (fun g => by positivity) ?_
    · exact ((continuous_const.inner (hc u)).norm).pow 2
    · exact (h u u).integrable_norm_pow (by norm_num)
    · simp [hu]
  have hcu : c u u = ((∫ g, ‖⟪u, π g u⟫_ℂ‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    have := hcI u u u u
    rw [huu, mul_one] at this
    rw [← this, ← integral_complex_ofReal]
    simp only [I, hpt]
  refine ⟨(∫ g, ‖⟪u, π g u⟫_ℂ‖ ^ 2 ∂μ)⁻¹, inv_pos.2 hpos, fun v w v' w' => ⟨hint v w v' w', ?_⟩⟩
  have h1 : c w w' = c u u * ⟪w, w'⟫_ℂ := by
    rw [← hcI, ← hsym, hcI, huu, mul_one]
  change I v w v' w' = _
  rw [hcI, h1, hcu, Complex.ofReal_inv, div_inv_eq_mul]
  ring
end GlobalTheory.SchurOrth
