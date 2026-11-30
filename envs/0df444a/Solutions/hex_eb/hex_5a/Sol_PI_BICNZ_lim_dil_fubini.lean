-- Prove2me | solution 1 for PI.BICNZ.lim_dil_fubini
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:42:40.814814+00:00
-- url     : https://prove2.me/submissions/be9d8fdb-59eb-4c1c-835d-77328b4750d0

import Definitions.hex_97.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanCoefficientNonzero_Development
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_90.hex_5f.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_BesselUnitaryEquivHolds
import Definitions.hex_32.hex_80.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DilationUnipotentWeylMeasure
import Definitions.hex_0a.hex_86.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanCoefficientNonzero_MeasurableTripleProduct
import Theorems.hex_07.hex_5b.Thm_PI_BICNZ_lim_dil_mp
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_7b.hex_29.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_prod
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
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
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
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
open MeasureTheory Set
open scoped InnerProductSpace ENNReal
noncomputable section
open PI PI.BICNZ
open Formalism.FourierDecayAlt.B Formalism.QuantumDeterminants Formalism.MainNotions.S.Pv.BetaCut
variable {k r : ℕ}
namespace PI.BICNZ
theorem _root_.solution (μW μN : Measure (Mt k r)) [SigmaFinite μW] [SigmaFinite μN]
    (hJ : ∀ t : ℝ, 0 < t → μN.map (conjM (aDil k r t)) = ENNReal.ofReal ((t ^ kap k r)⁻¹) • μN)
    (χ : ℝ → ℝ) (hχc : Continuous χ) (hχs : HasCompactSupport χ) (hχ0 : ∀ t : ℝ, t ≤ 0 → χ t = 0)
    (hχ1 : ∫ t, χ t = 1) (Nn : Set (Mt k r)) (hN : ∀ᵐ n ∂μN, n ∈ Nn)
    (Λ : Mt k r → ℝ) (hΛ : ∀ t : ℝ, 0 < t → ∀ n ∈ Nn, Λ (conjM (aDil k r t) n) = t * Λ n)
    (B : Mt k r × Mt k r → ℂ)
    (hB : Integrable (fun x => B x * Complex.exp (Complex.I * (Λ x.2 : ℂ))) (μW.prod μN)) :
    ∫ x, (∫ t : ℝ, ((χ t * t ^ kap k r : ℝ) : ℂ) * B (x.1, conjM (aDil k r t) x.2) *
        Complex.exp (Complex.I * ((Λ x.2 * t : ℝ) : ℂ))) ∂(μW.prod μN) =
      ∫ x, B x * Complex.exp (Complex.I * (Λ x.2 : ℂ)) ∂(μW.prod μN) := by
  set μ := μW.prod μN with hμ
  set ρ : Measure ℝ := volume.restrict (Ioi (0 : ℝ)) with hρ
  set E : Mt k r × Mt k r → ℂ := fun x => B x * Complex.exp (Complex.I * (Λ x.2 : ℂ)) with hE
  set K : ℝ × (Mt k r × Mt k r) → ℂ := fun p => ((χ p.1 : ℝ) : ℂ) * E p.2 with hK
  set G : ℝ × (Mt k r × Mt k r) → ℂ := fun p => ((χ p.1 * p.1 ^ kap k r : ℝ) : ℂ) *
    B (p.2.1, conjM (aDil k r p.1) p.2.2) * Complex.exp (Complex.I * ((Λ p.2.2 * p.1 : ℝ) : ℂ)) with hG
  set w : ℝ → NNReal := fun t => (t ^ kap k r).toNNReal with hw
  have hwm : Measurable w := measurable_real_toNNReal.comp (measurable_id.pow_const _)
  have hχi : Integrable (fun t => ((χ t : ℝ) : ℂ)) ρ :=
    ((hχc.integrable_of_hasCompactSupport hχs).ofReal).integrableOn
  have hKi : Integrable K (ρ.prod μ) := hχi.mul_prod hB
  have hMP := lim_dil_mp μW μN hJ
  have hKD : Integrable (K ∘ limDil) ((ρ.withDensity (fun t => ENNReal.ofReal (t ^ kap k r))).prod μ) :=
    (hMP.integrable_comp hKi.aestronglyMeasurable).2 hKi
  have hKDint : ∫ p, (K ∘ limDil) p ∂((ρ.withDensity (fun t => ENNReal.ofReal (t ^ kap k r))).prod μ) =
      ∫ p, K p ∂(ρ.prod μ) := by
    have := integral_map hMP.measurable.aemeasurable (hMP.map_eq.symm ▸ hKi.aestronglyMeasurable)
    rw [hMP.map_eq] at this
    exact this.symm
  have hdens : (ρ.withDensity (fun t => ENNReal.ofReal (t ^ kap k r))).prod μ =
      (ρ.prod μ).withDensity (fun p => ((w p.1 : NNReal) : ℝ≥0∞)) :=
    prod_withDensity_left (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _))
  have hwm' : Measurable (fun p : ℝ × (Mt k r × Mt k r) => w p.1) := hwm.comp measurable_fst
  rw [hdens] at hKD hKDint
  rw [integrable_withDensity_iff_integrable_smul hwm'] at hKD
  rw [integral_withDensity_eq_integral_smul hwm'] at hKDint

  have hae : ∀ᵐ p ∂(ρ.prod μ), w p.1 • (K ∘ limDil) p = G p := by
    have a1 : ∀ᵐ p ∂(ρ.prod μ), p.1 ∈ Ioi (0 : ℝ) :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
    have a2 : ∀ᵐ p ∂(ρ.prod μ), p.2.2 ∈ Nn :=
      (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd).ae hN
    filter_upwards [a1, a2] with p hp1 hp2
    have hp1' : (0 : ℝ) < p.1 := hp1
    have hl := hΛ p.1 hp1' p.2.2 hp2
    have hw1 : ((w p.1 : NNReal) : ℝ) = p.1 ^ kap k r := Real.coe_toNNReal _ (by positivity)
    simp only [hG, hK, hE, Function.comp, limDil, hl]
    rw [NNReal.smul_def, hw1, Complex.real_smul]
    push_cast
    ring_nf
  have hGi : Integrable G (ρ.prod μ) := hKD.congr hae
  have hGint : ∫ p, G p ∂(ρ.prod μ) = ∫ x, E x ∂μ := by
    rw [← integral_congr_ae hae, hKDint, hK, integral_prod_mul (fun t => ((χ t : ℝ) : ℂ)) E, integral_complex_ofReal]
    have : ∫ t in Ioi (0 : ℝ), χ t = 1 := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ)) (fun t ht => hχ0 t (not_lt.mp ht))]
      exact hχ1
    rw [this]; simp

  have hR : ρ.prod μ = (volume.prod μ).restrict (Ioi (0 : ℝ) ×ˢ univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hz : ∀ p : ℝ × (Mt k r × Mt k r), p ∉ Ioi (0 : ℝ) ×ˢ (univ : Set (Mt k r × Mt k r)) → G p = 0 := by
    intro p hp
    have : p.1 ≤ 0 := by
      by_contra hc
      exact hp ⟨not_le.mp hc, mem_univ _⟩
    simp [hG, hχ0 p.1 this]
  have hGv : Integrable G (volume.prod μ) := by
    refine (integrableOn_iff_integrable_of_support_subset ?_).1 (hR ▸ hGi)
    intro p hp
    by_contra hc
    exact hp (hz p hc)
  have hGvint : ∫ p, G p ∂(volume.prod μ) = ∫ p, G p ∂(ρ.prod μ) := by
    rw [hR, setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  have hF : Integrable (fun z : (Mt k r × Mt k r) × ℝ => G z.swap) (μ.prod volume) := hGv.swap
  calc ∫ x, (∫ t : ℝ, ((χ t * t ^ kap k r : ℝ) : ℂ) * B (x.1, conjM (aDil k r t) x.2) *
        Complex.exp (Complex.I * ((Λ x.2 * t : ℝ) : ℂ))) ∂μ
      = ∫ z, G z.swap ∂(μ.prod volume) := (integral_prod (fun z => G z.swap) hF).symm
    _ = ∫ p, G p ∂(volume.prod μ) := integral_prod_swap G
    _ = ∫ x, E x ∂μ := by rw [hGvint, hGint]
end PI.BICNZ
