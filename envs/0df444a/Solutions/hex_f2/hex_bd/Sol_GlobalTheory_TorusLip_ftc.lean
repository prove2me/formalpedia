-- Prove2me | solution 1 for GlobalTheory.TorusLip.ftc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:49:07.494803+00:00
-- url     : https://prove2.me/submissions/7eece0ab-678a-4d2f-a1e3-c9eca61e6feb

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_f2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPosOfIsUnit
import Definitions.hex_fe.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalBasis
import Definitions.hex_19.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryRepMatrixCoefficientBoundStatement
import Definitions.hex_f9.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarSubgroupBiInvariantStatement
import Definitions.hex_b7.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentRadicalVolumeGrowthStatement
import Definitions.hex_4b.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneParameterConjugationBound
import Theorems.hex_2e.hex_d4.Thm_GlobalTheory_TorusLip_hasDerivAt_coef
import Theorems.hex_2e.hex_5e.Thm_GlobalTheory_TorusLip_integrable_coef
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c9.hex_3b.Thm_GlobalTheory_Dec_IsURep_integrable_coef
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace ComplexOrder ContDiff
open GlobalTheory GlobalTheory.TorusLip
variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H]
variable [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
namespace GlobalTheory.TorusLip
theorem _root_.solution {ρ : G → (H →L[ℂ] H)} (hρ : IsURep ρ) {δ : G → ℝ} (hδ : Continuous δ) (hinv : ∀ g, δ g⁻¹ = δ g)
    (hsub : ∀ g g', δ (g * g') ≤ δ g + δ g') {c : ℝ} (hc : 0 ≤ c) {ν : Measure G} [SFinite ν]
    (hν : Integrable (fun m => Real.exp (-(c * δ m))) ν) {b : ℝ → G} (hbc : Continuous b) (hb0 : b 0 = 1)
    (hb : ∀ s t, b (s + t) = b s * b t) {v w u : H} (hd : HasDerivAt (fun s => ρ (b s) w) u 0)
    (hw : ∃ C : ℝ, ∀ g, ‖⟪v, ρ g w⟫_ℂ‖ ≤ C * Real.exp (-(c * δ g)))
    (hu : ∃ C : ℝ, ∀ g, ‖⟪v, ρ g u⟫_ℂ‖ ≤ C * Real.exp (-(c * δ g))) (g : G) (s : ℝ) :
    (∫ m, ⟪v, ρ (m * (g * b s)) w⟫_ℂ ∂ν) - ∫ m, ⟪v, ρ (m * g) w⟫_ℂ ∂ν =
      ∫ t in (0:ℝ)..s, ∫ m, ⟪v, ρ (m * (g * b t)) u⟫_ℂ ∂ν := by
  have hcontF' : Continuous fun p : G × ℝ => ⟪v, ρ (p.1 * (g * b p.2)) u⟫_ℂ :=
    continuous_const.inner ((hρ.2.2.2 u).comp
      (continuous_fst.mul (continuous_const.mul (hbc.comp continuous_snd))))
  have hpt : ∀ m : G, ⟪v, ρ (m * (g * b s)) w⟫_ℂ - ⟪v, ρ (m * g) w⟫_ℂ =
      ∫ t in (0:ℝ)..s, ⟪v, ρ (m * (g * b t)) u⟫_ℂ := by
    intro m
    have hder : ∀ t ∈ Set.uIcc (0:ℝ) s, HasDerivAt (fun r => ⟪v, ρ (m * (g * b r)) w⟫_ℂ)
        ⟪v, ρ (m * (g * b t)) u⟫_ℂ t := by
      intro t _
      have := hasDerivAt_coef hρ hb hd v (m * g) t
      simpa only [mul_assoc] using this
    have hint : IntervalIntegrable (fun t => ⟪v, ρ (m * (g * b t)) u⟫_ℂ) MeasureTheory.volume 0 s :=
      (hcontF'.comp (Continuous.prodMk continuous_const continuous_id)).intervalIntegrable 0 s
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint, hb0, mul_one]
  obtain ⟨K, hK⟩ := (isCompact_uIcc (a := (0:ℝ)) (b := s)).exists_bound_of_continuousOn
    ((hδ.comp hbc).continuousOn)
  obtain ⟨C, hC⟩ := hu
  have hCn : 0 ≤ C := by
    by_contra h
    have h1 := hC 1
    have h2 : C * Real.exp (-(c * δ 1)) < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge h) (Real.exp_pos _)
    linarith [norm_nonneg (⟪v, ρ 1 u⟫_ℂ)]
  have hbd : ∀ t ∈ Set.uIcc (0:ℝ) s, ∀ m, ‖⟪v, ρ (m * (g * b t)) u⟫_ℂ‖ ≤
      C * Real.exp (c * (δ g + K)) * Real.exp (-(c * δ m)) := by
    intro t ht m
    have h1 : δ m ≤ δ (m * (g * b t)) + δ g + δ (b t) := by
      have a1 := hsub (m * (g * b t)) (g * b t)⁻¹
      have a2 := hsub g (b t)
      rw [mul_inv_cancel_right, hinv] at a1
      linarith
    have h2 : δ (b t) ≤ K := le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using hK t ht)
    have h3 := mul_le_mul_of_nonneg_left h1 hc
    have h4 := mul_le_mul_of_nonneg_left h2 hc
    calc ‖⟪v, ρ (m * (g * b t)) u⟫_ℂ‖ ≤ C * Real.exp (-(c * δ (m * (g * b t)))) := hC _
      _ ≤ C * Real.exp (c * (δ g + K) + -(c * δ m)) := by
        apply mul_le_mul_of_nonneg_left _ hCn
        apply Real.exp_le_exp.mpr
        nlinarith
      _ = C * Real.exp (c * (δ g + K)) * Real.exp (-(c * δ m)) := by rw [Real.exp_add]; ring
  haveI : IsFiniteMeasure (MeasureTheory.volume.restrict (Set.uIoc (0:ℝ) s)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hprod : Integrable (Function.uncurry fun t m => ⟪v, ρ (m * (g * b t)) u⟫_ℂ)
      ((MeasureTheory.volume.restrict (Set.uIoc (0:ℝ) s)).prod ν) := by
    have hmaj : Integrable (fun p : ℝ × G => (1:ℝ) * (C * Real.exp (c * (δ g + K)) * Real.exp (-(c * δ p.2))))
        ((MeasureTheory.volume.restrict (Set.uIoc (0:ℝ) s)).prod ν) :=
      (integrable_const (1:ℝ)).mul_prod (hν.const_mul _)
    refine hmaj.mono' (hcontF'.comp continuous_swap).aestronglyMeasurable ?_
    filter_upwards [(Measure.quasiMeasurePreserving_fst).ae (ae_restrict_mem measurableSet_uIoc)] with p hp
    have := hbd p.1 (Set.uIoc_subset_uIcc hp) p.2
    rw [one_mul]; exact this
  have hi1 : Integrable (fun m => ⟪v, ρ (m * (g * b s)) w⟫_ℂ) ν :=
    integrable_coef hρ hinv hsub hc hν hw (g * b s)
  have hi0 : Integrable (fun m => ⟪v, ρ (m * g) w⟫_ℂ) ν := integrable_coef hρ hinv hsub hc hν hw g
  rw [← integral_sub hi1 hi0]
  simp_rw [hpt]
  exact (MeasureTheory.intervalIntegral_integral_swap hprod).symm
end GlobalTheory.TorusLip
