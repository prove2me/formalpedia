-- Prove2me | solution 1 for Formalism.MainNotions.BridgeCPX.compactProj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:01:16.250604+00:00
-- url     : https://prove2.me/submissions/fb9444bb-8edf-497b-b46a-da199d41b6b2

import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_7b.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_RightDerivativeZeroOutsideSupport
import Definitions.hex_40.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_DecayHypothesisOfLargeConstants
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_df.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCPX
import Theorems.hex_45.hex_89.Thm_Formalism_MainNotions_BridgeCPX_cpTheta_mem
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_59.hex_11.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_mul
import Theorems.hex_32.hex_e8.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_pow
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open MeasureTheory Matrix Filter Topology
open scoped InnerProductSpace ContDiff Convolution
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCPX
open Formalism.MainNotions.S Formalism.REAL
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [MeasurableSpace K]
  [BorelSpace K] (μ : Measure K) [μ.IsHaarMeasure] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (ρ : K → H →L[ℂ] H)
variable {ρ}
namespace Formalism.MainNotions.BridgeCPX
theorem _root_.solution : CompactProj := by
  intro K _ _ _ _ _ _ _ μ _ H _ _ _ ρ h1 hm hi hc S hfd hst
  classical
  set d := Module.finrank ℂ S with hd
  let b : OrthonormalBasis (Fin d) ℂ S := stdOrthonormalBasis ℂ S
  let ι := Fin d × Fin d

  let m : ι → K → ℂ := fun q a => ⟪(b q.1 : H), ρ a (b q.2)⟫_ℂ
  have hmc : ∀ q, Continuous (m q) := fun q => continuous_const.inner (hc _)
  let ee : (ι → ℂ) → K → ℂ := fun c a => ∑ q, c q * star (m q a)
  have hec : ∀ c, Continuous (ee c) := fun c =>
    continuous_finsetSum _ fun q _ => continuous_const.mul (continuous_star.comp (hmc q))
  have hI1 : ∀ c q', Integrable (fun a => ee c a * m q' a) μ := fun c q' => cp_int μ ((hec c).mul (hmc q'))
  let Λ : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) :=
    { toFun := fun c q' => ∫ a, ee c a * m q' a ∂μ
      map_add' := fun c c' => by
        funext q'
        show ∫ a, ee (c + c') a * m q' a ∂μ = ∫ a, ee c a * m q' a ∂μ + ∫ a, ee c' a * m q' a ∂μ
        rw [← integral_add (hI1 c q') (hI1 c' q')]
        congr 1; funext a
        simp only [ee, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun t c => by
        funext q'
        show ∫ a, ee (t • c) a * m q' a ∂μ = t • ∫ a, ee c a * m q' a ∂μ
        rw [← integral_smul]
        congr 1; funext a
        simp only [ee, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ => by ring }
  let δ : ι → ℂ := fun q => if q.1 = q.2 then 1 else 0
  have hδ : δ ∈ LinearMap.range Λ := by
    by_contra hne
    obtain ⟨φ, hφ, hker⟩ := Submodule.exists_le_ker_of_notMem hne
    let y : ι → ℂ := fun q => φ (fun j => if q = j then 1 else 0)
    have hφe : ∀ X : ι → ℂ, φ X = ∑ q, X q * y q := fun X => by
      rw [LinearMap.pi_apply_eq_sum_univ φ X]
      simp [y]
    let f : K → ℂ := fun a => ∑ q, m q a * y q
    have hfc : Continuous f := continuous_finsetSum _ fun q _ => (hmc q).mul continuous_const
    have h0 : ∫ a, star (f a) * f a ∂μ = 0 := by
      have h2 : φ (Λ (fun q => star (y q))) = 0 := hker ⟨_, rfl⟩
      rw [hφe] at h2
      rw [← h2]
      have h3 : ∀ q' : ι, Λ (fun q => star (y q)) q' * y q' = ∫ a, star (f a) * (m q' a * y q') ∂μ := by
        intro q'
        show (∫ a, ee (fun q => star (y q)) a * m q' a ∂μ) * y q' = _
        rw [← integral_mul_const]
        congr 1; funext a
        have : ee (fun q => star (y q)) a = star (f a) := by
          simp only [ee, f, star_sum, star_mul']
          refine Finset.sum_congr rfl fun q _ => by ring
        rw [this]; ring
      simp_rw [h3]
      have hI2 : ∀ q' : ι, Integrable (fun a => star (f a) * (m q' a * y q')) μ := fun q' =>
        cp_int μ ((continuous_star.comp hfc).mul ((hmc q').mul continuous_const))
      rw [← integral_finsetSum _ fun q' _ => hI2 q']
      congr 1; funext a
      rw [← Finset.mul_sum]
    have h4 : ∀ a, f a = 0 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨a0, ha0⟩ := hcon
      have hpos : 0 < ∫ a, ‖f a‖ ^ 2 ∂μ := by
        apply Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := a0)
        · exact hfc.norm.pow 2
        · exact HasCompactSupport.of_compactSpace _
        · intro a; positivity
        · positivity
      have h5 : (∫ a, star (f a) * f a ∂μ) = ((∫ a, ‖f a‖ ^ 2 ∂μ : ℝ) : ℂ) := by
        rw [← integral_complex_ofReal]
        congr 1; funext a
        rw [Complex.star_def, Complex.conj_mul']
        push_cast; rfl
      rw [h5] at h0
      have : (∫ a, ‖f a‖ ^ 2 ∂μ) = 0 := by exact_mod_cast h0
      linarith
    apply hφ
    rw [hφe]
    have h6 := h4 1
    have h7 : ∀ q : ι, m q 1 = δ q := by
      intro q
      show ⟪(b q.1 : H), ρ 1 (b q.2)⟫_ℂ = _
      rw [h1]
      have := orthonormal_iff_ite.1 b.orthonormal q.1 q.2
      simpa [δ] using this
    simp only [f, h7] at h6
    exact h6
  obtain ⟨c, hc'⟩ := hδ
  have hIv : ∀ v : H, Integrable (fun a => ee c a • ρ a v) μ := fun v => cp_int μ ((hec c).smul (hc v))
  refine ⟨ee c, hec c, ?_, ?_⟩
  ·
    have hb : ∀ l : Fin d, ∫ a, ee c a • ρ a (b l : H) ∂μ = (b l : H) := by
      intro l
      have e1 : ∀ a, ρ a (b l : H) = ∑ p, m (p, l) a • (b p : H) := by
        intro a
        have h2 := b.sum_repr' ⟨ρ a (b l : H), hst a _ (b l).2⟩
        have h3 := congrArg (fun s : S => (s : H)) h2
        simp only [Submodule.coe_sum, Submodule.coe_smul] at h3
        rw [← h3]
        rfl
      have e2 : ∀ a, ee c a • ρ a (b l : H) = ∑ p, (ee c a * m (p, l) a) • (b p : H) := by
        intro a
        rw [e1 a, Finset.smul_sum]
        refine Finset.sum_congr rfl fun p _ => by rw [smul_smul]
      simp_rw [e2]
      rw [integral_finsetSum _ fun p _ => (hI1 c (p, l)).smul_const _]
      have e3 : ∀ p, ∫ a, (ee c a * m (p, l) a) • (b p : H) ∂μ = δ (p, l) • (b p : H) := by
        intro p
        rw [integral_smul_const]
        congr 1
        exact congrFun hc' (p, l)
      simp_rw [e3]
      simp [δ]
    intro x hx
    have h2 := b.sum_repr' ⟨x, hx⟩
    have h3 := congrArg (fun s : S => (s : H)) h2
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h3
    set t : Fin d → ℂ := fun l => ⟪b l, (⟨x, hx⟩ : S)⟫_ℂ with ht
    have e4 : ∀ a, ee c a • ρ a x = ∑ l, t l • (ee c a • ρ a (b l : H)) := by
      intro a
      conv_lhs => rw [← h3]
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ => by rw [map_smul, smul_comm]
    simp_rw [e4]
    have hI3 : ∀ l : Fin d, Integrable (fun a => t l • ee c a • ρ a (b l : H)) μ := fun l => (hIv _).smul (t l)
    rw [integral_finsetSum _ fun l _ => hI3 l]
    simp_rw [integral_smul, hb]
    exact h3
  · intro v
    have e5 : ∫ a, ee c a • ρ a v ∂μ = ∑ q : ι, c q • cpTheta μ hc S (b q.2 : H) v (b q.1) := by
      have e6 : ∀ a, ee c a • ρ a v = ∑ q : ι, c q • (⟪ρ a (b q.2 : H), (b q.1 : H)⟫_ℂ • ρ a v) := by
        intro a
        simp only [ee, Finset.sum_smul]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [smul_smul]
        congr 2
        show star ⟪(b q.1 : H), ρ a (b q.2)⟫_ℂ = _
        rw [Complex.star_def, inner_conj_symm]
      simp_rw [e6]
      have hI4 : ∀ q : ι, Integrable (fun a => c q • (⟪ρ a (b q.2 : H), (b q.1 : H)⟫_ℂ • ρ a v)) μ :=
        fun q => (integrable_coefficient_smul μ hc _ v _).smul (c q)
      rw [integral_finsetSum _ fun q _ => hI4 q]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [integral_smul]
      rfl
    rw [e5]
    exact Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (cpTheta_mem μ hm hi hc S _ v _)
end Formalism.MainNotions.BridgeCPX
