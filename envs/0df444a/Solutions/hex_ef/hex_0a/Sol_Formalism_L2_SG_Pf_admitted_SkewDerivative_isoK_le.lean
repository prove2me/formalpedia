-- Prove2me | solution 1 for Formalism.L2.SG.Pf.admitted.SkewDerivative.isoK_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:43:23.368139+00:00
-- url     : https://prove2.me/submissions/f3a0a6ad-ef6e-40b9-addc-7dd0b26fb288

import Definitions.hex_48.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_CompactDerivativesBounded
import Definitions.hex_60.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_SmoothGeneratorAverages_OneParamHasDerivAt
import Theorems.hex_3a.hex_fb.Thm_Formalism_L2_SG_Pf_admitted_SkewDerivative_oneParam_hasDerivAt
import Theorems.hex_9c.hex_d1.Thm_Formalism_L2_SG_Pf_admitted_SkewDerivative_clm_der
import Theorems.hex_46.hex_39.Thm_Formalism_L2_SG_Pf_admitted_SkewDerivative_apply_der
import Theorems.hex_6c.hex_57.Thm_Formalism_L2_SG_Pf_admitted_SkewDerivative_gen_inK
import Theorems.hex_bd.hex_19.Thm_Formalism_L2_SG_Pf_admitted_SkewDerivative_exp_mem_Kset
import Theorems.hex_6b.hex_70.Thm_Formalism_L2_SG_Pf_admitted_SkewDerivative_U_zero
import Theorems.hex_14.hex_31.Thm_Formalism_L2_SG_Pf_admitted_SkewDerivative_U_add
import Theorems.hex_a9.hex_1f.Thm_Formalism_L2_SG_Pf_admitted_SkewDerivative_U_cont
import Theorems.hex_32.hex_1c.Thm_Formalism_L2_SG_Pf_admitted_SkewDerivative_skew_of_der
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_e0.hex_a7.Thm_Formalism_REAL_group_exponential_facts
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
open scoped InnerProductSpace
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.admitted Formalism.L2.SG.Pf.admitted.SkewDerivative
open Formalism.MainNotions.S Formalism.REAL Formalism.MainNotions.BridgeCPX
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (hσ : IsURepOn (UJset ε) σ)
  (p : Fin n × Fin n) (hp : ε p.1 = ε p.2)
include hσ hp
namespace Formalism.L2.SG.Pf.admitted.SkewDerivative
theorem _root_.solution (S : Submodule ℂ H) (hfd : FiniteDimensional ℂ S) (hst : IsKStableOn ε σ S) :
    ∃ Λ : Finset ℝ, isoK ε σ S ≤ ⨆ μ ∈ Λ, Ev σ (gen ε p) μ := by
  haveI := hfd
  have hKmem : ∀ t : ℝ, NormedSpace.exp ((t : ℂ) • gen ε p) ∈ Formalism.REAL.Kset ε := exp_mem_Kset p hp
  let φ : ℝ → (S →L[ℂ] S) := fun t =>
    LinearMap.toContinuousLinearMap
      (((σ (NormedSpace.exp ((t : ℂ) • gen ε p)) : H →ₗ[ℂ] H).restrict
        (p := S) (q := S) (fun v hv => hst _ (hKmem t) v hv)))
  have hφ : ∀ (t : ℝ) (v : S), ((φ t v : S) : H) = σ (NormedSpace.exp ((t : ℂ) • gen ε p)) v :=
    fun t v => rfl
  have h0 : φ 0 = 1 := ContinuousLinearMap.ext fun v => Subtype.ext (by
    rw [hφ]
    exact U_zero σ hσ p hp v)
  have hadd : ∀ s t, φ (s + t) = φ s * φ t := fun s t =>
    ContinuousLinearMap.ext fun v => Subtype.ext (by
      rw [hφ]
      exact U_add σ hσ p hp s t v)
  have hcont : Continuous φ := by
    rw [continuous_clm_apply]
    intro v
    exact (U_cont σ hσ p hp (v : H)).subtype_mk _
  obtain ⟨A, hA⟩ := oneParam_hasDerivAt φ h0 hadd hcont
  have hder : ∀ v : S, HasDerivAt (fun t : ℝ => σ (NormedSpace.exp ((t : ℂ) • gen ε p)) (v : H))
      ((A v : S) : H) 0 := fun v => clm_der S.subtypeL (apply_der hA v)
  have hskew : ∀ v w : S, ⟪(v : H), ((A w : S) : H)⟫_ℂ + ⟪((A v : S) : H), (w : H)⟫_ℂ = 0 :=
    fun v w => skew_of_der σ hσ p hp (hder v) (hder w)
  let B : S →ₗ[ℂ] S := (((-Complex.I) • A : S →L[ℂ] S) : S →ₗ[ℂ] S)
  have hB : B.IsSymmetric := by
    intro x y
    show ⟪((-Complex.I) • A x : S), y⟫_ℂ = ⟪x, ((-Complex.I) • A y : S)⟫_ℂ
    rw [inner_smul_left, inner_smul_right, Submodule.coe_inner, Submodule.coe_inner]
    rw [show ⟪(x : H), ((A y : S) : H)⟫_ℂ = -⟪((A x : S) : H), (y : H)⟫_ℂ from
      eq_neg_of_add_eq_zero_left (hskew x y)]
    rw [map_neg, Complex.conj_I]
    ring
  have hbA : ∀ i, (A (hB.eigenvectorBasis rfl i) : S) =
      (((hB.eigenvalues rfl i : ℝ) : ℂ) * Complex.I) • hB.eigenvectorBasis rfl i := by
    intro i
    have h1 := hB.apply_eigenvectorBasis rfl i
    have h2 : (A (hB.eigenvectorBasis rfl i) : S) = Complex.I • B (hB.eigenvectorBasis rfl i) := by
      show _ = Complex.I • ((-Complex.I) • A (hB.eigenvectorBasis rfl i))
      rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
    rw [h2, h1, smul_smul, mul_comm]
    rfl
  have hmemΛ : ∀ i, Ev σ (gen ε p) (hB.eigenvalues rfl i) ≤
      ⨆ μ ∈ Finset.univ.image (hB.eigenvalues rfl), Ev σ (gen ε p) μ := fun i =>
    le_biSup (fun μ => Ev σ (gen ε p) μ) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hG : Formalism.REAL.inG ε (gen ε p) := (gen_inK p hp).1
  have hexpK : ∀ t : ℝ, Formalism.REAL.toMK (Formalism.REAL.expK ε (gen ε p) t) =
      NormedSpace.exp ((t : ℂ) • gen ε p) := by
    intro t
    show Formalism.REAL.toM ((Formalism.REAL.expK ε (gen ε p) t : Formalism.REAL.KG ε) : Formalism.REAL.UJ ε) = _
    rw [((Formalism.REAL.group_exponential_facts n ε (gen ε p) hG).2.2.2 (gen_inK p hp)).1 t,
      Formalism.REAL.toM_expG ε (gen ε p) t hG]
  refine ⟨Finset.univ.image (hB.eigenvalues rfl), ?_⟩
  show sSup _ ≤ _
  refine sSup_le ?_
  rintro S' ⟨Θ, hΘ, rfl⟩
  have hΘEv : ∀ i, Θ (hB.eigenvectorBasis rfl i) ∈ Ev σ (gen ε p) (hB.eigenvalues rfl i) := by
    intro i
    have horb : (fun t : ℝ => σ (NormedSpace.exp ((t : ℂ) • gen ε p)) (Θ (hB.eigenvectorBasis rfl i))) =
        fun t => (LinearMap.toContinuousLinearMap Θ) (φ t (hB.eigenvectorBasis rfl i)) := by
      funext t
      have h3 := hΘ (Formalism.REAL.expK ε (gen ε p) t) (hB.eigenvectorBasis rfl i) (φ t (hB.eigenvectorBasis rfl i))
        (by
          show _ = σ (Formalism.REAL.toMK (Formalism.REAL.expK ε (gen ε p) t)) _
          rw [hexpK t]
          rfl)
      simp only [hexpK t] at h3
      show _ = Θ (φ t (hB.eigenvectorBasis rfl i))
      rw [h3]
    show HasDerivAt _ _ 0
    rw [horb]
    have h4 := clm_der (LinearMap.toContinuousLinearMap Θ) (apply_der hA (hB.eigenvectorBasis rfl i))
    rw [hbA i, map_smul] at h4
    exact h4
  rintro _ ⟨v, rfl⟩
  rw [← (hB.eigenvectorBasis rfl).sum_repr v, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (hmemΛ i (hΘEv i))
end Formalism.L2.SG.Pf.admitted.SkewDerivative
