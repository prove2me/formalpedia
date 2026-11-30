-- Prove2me | solution 1 for GlobalTheory.RealPlaceCompare.exists_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:49:42.22285+00:00
-- url     : https://prove2.me/submissions/bdd3ea50-2f86-44f2-b22d-befe0c4ed123

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_de.hex_43.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ActionCoordinates
import Definitions.hex_59.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PerpendicularEmbedding
import Definitions.hex_aa.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqIsMulRightInvariant
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
import Definitions.hex_1a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonemptyCompactDualHaar
import Definitions.hex_de.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LintegralComplexEqLintegralSqrtMulExpStatement
import Definitions.hex_62.hex_87.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFibreFamilyEqAtContinuityPointStatement
import Definitions.hex_1b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsBorelSectionUnitaryOrbitQuadricStatement
import Definitions.hex_3c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FourierInversionHaarSymmFormStatement
import Definitions.hex_82.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MeasurePreservingGlue
import Theorems.hex_b3.hex_f9.Thm_GlobalTheory_RealPlaceCompare_continuous_qf
import Theorems.hex_23.hex_3e.Thm_GlobalTheory_RealPlaceCompare_rho_nonneg
import Theorems.hex_fb.hex_c9.Thm_GlobalTheory_RealPlaceCompare_measurable_rho
import Theorems.hex_8d.hex_ba.Thm_GlobalTheory_RealPlaceCompare_continuousOn_rho
import Theorems.hex_f6.hex_85.Thm_GlobalTheory_RealPlaceCompare_continuous_glue
import Theorems.hex_9c.hex_78.Thm_GlobalTheory_RealPlaceCompare_measurePreserving_glue
import Theorems.hex_53.hex_fd.Thm_GlobalTheory_RealPlaceCompare_glue_self
import Theorems.hex_f1.hex_0d.Thm_GlobalTheory_RealPlaceCompare_norm_le_glue
import Theorems.hex_a9.hex_73.Thm_GlobalTheory_RealPlaceCompare_qf_glue
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_f0.hex_d4.Thm_GlobalTheory_T_lintegral_complex_eq_polar_sqrt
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
noncomputable section
open GlobalTheory GlobalTheory.RealPlaceCompare
open MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke
open scoped ENNReal
variable {P Q P' Q' : ℕ}
namespace GlobalTheory.RealPlaceCompare
theorem _root_.solution (j : Fin P ⊕ Fin Q) : ∃ fib : ℝ → Measure (PerpendicularEmbedding.Sp P Q),
    (∀ t, fib t (PerpendicularEmbedding.qf ⁻¹' {t} ∩ {x | x ≠ 0})ᶜ = 0) ∧
    (∀ φ : PerpendicularEmbedding.Sp P Q → ℝ≥0∞, Measurable φ → Measurable (fun t => ∫⁻ x, φ x ∂(fib t)) ∧
      ∫⁻ x, ENNReal.ofReal (rho j x) * φ x = ∫⁻ t, ∫⁻ x, φ x ∂(fib t)) ∧
    (∀ φ : PerpendicularEmbedding.Sp P Q → ℝ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ {x | x ≠ 0} →
      (∀ t, Integrable φ (fib t)) ∧ Continuous (fun t => ∫ x, φ x ∂(fib t))) := by
  obtain ⟨ε, hε, hq⟩ := qf_glue j
  let c : ({i // i ≠ j} → ℂ) → ℝ := fun y => PerpendicularEmbedding.qf (glue j (0, y))
  have hc : Continuous c := continuous_qf.comp ((continuous_glue j).comp (by fun_prop))
  let ang : Measure ℝ := (2⁻¹ : ℝ≥0∞) • volume.restrict (Set.Ioo (-Real.pi) Real.pi)
  haveI : IsFiniteMeasure ang := ⟨by
    simp only [ang, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)⟩
  let m : Measure (({i // i ≠ j} → ℂ) × ℝ) := volume.prod ang
  let pt : ℝ × (({i // i ≠ j} → ℂ) × ℝ) → PerpendicularEmbedding.Sp P Q := fun a =>
    glue j ((Real.sqrt (ε * (a.1 - c a.2.1)) : ℂ) * Complex.exp ((a.2.2 : ℂ) * Complex.I), a.2.1)
  have hpt : Continuous pt := (continuous_glue j).comp (by fun_prop)
  have hpt' : ∀ t, Continuous fun p => pt (t, p) := fun t => hpt.comp (by fun_prop)
  have hd : Measurable fun x : PerpendicularEmbedding.Sp P Q => (rho j x).toNNReal :=
    (measurable_rho j).real_toNNReal
  have hd' : Measurable fun x : PerpendicularEmbedding.Sp P Q => ENNReal.ofReal (rho j x) :=
    (measurable_rho j).ennreal_ofReal
  have hl : ∀ (t : ℝ) (φ : PerpendicularEmbedding.Sp P Q → ℝ≥0∞), Measurable φ →
      ∫⁻ x, φ x ∂((m.map fun p => pt (t, p)).withDensity fun x => ENNReal.ofReal (rho j x)) =
        ∫⁻ p, ENNReal.ofReal (rho j (pt (t, p))) * φ (pt (t, p)) ∂m := fun t φ hφ => by
    rw [lintegral_withDensity_eq_lintegral_mul _ hd' hφ,
      lintegral_map (hd'.mul hφ) (hpt' t).measurable]
    rfl
  refine ⟨fun t => (m.map fun p => pt (t, p)).withDensity fun x => ENNReal.ofReal (rho j x),
    fun t => ?_, fun φ hφ => ?_, fun φ hφ hs ht => ?_⟩
  · have hS : MeasurableSet (PerpendicularEmbedding.qf ⁻¹' {t} ∩ {x : PerpendicularEmbedding.Sp P Q | x ≠ 0})ᶜ :=
      ((continuous_qf.measurable (measurableSet_singleton t)).inter isOpen_ne.measurableSet).compl
    rw [← lintegral_indicator_one hS, hl t _ (measurable_one.indicator hS)]
    refine (lintegral_congr fun p => ?_).trans lintegral_zero
    by_cases h : ε * (t - c p.1) ≤ 0
    · have : rho j (pt (t, p)) = 0 := by
        simp [rho, pt, glue_self, Real.sqrt_eq_zero_of_nonpos h]
      simp [this]
    · have h := lt_of_not_ge h
      have hn : Complex.normSq ((Real.sqrt (ε * (t - c p.1)) : ℂ) *
          Complex.exp ((p.2 : ℂ) * Complex.I)) = ε * (t - c p.1) := by
        rw [map_mul, Complex.normSq_ofReal, Real.mul_self_sqrt h.le, Complex.normSq_eq_norm_sq,
          Complex.norm_exp_ofReal_mul_I]; simp
      rw [Set.indicator_of_notMem, mul_zero]
      refine Set.notMem_compl_iff.2 ⟨?_, fun h0 => ?_⟩
      · change PerpendicularEmbedding.qf (glue j _) = t
        rw [hq, hn]
        rcases hε with rfl | rfl <;> simp [c]
      · have h1 := congrFun h0 j
        simp only [pt, glue_self, Pi.zero_apply] at h1
        rw [h1, map_zero] at hn
        exact h.ne hn
  · simp only [hl _ φ hφ]
    have hG : Measurable fun x => ENNReal.ofReal (rho j x) * φ x := hd'.mul hφ
    have hJ := hG.comp hpt.measurable
    refine ⟨hJ.lintegral_prod_right', ?_⟩
    rw [← (measurePreserving_glue j).lintegral_comp hG,
      lintegral_prod_symm' (fun a => ENNReal.ofReal (rho j (glue j a)) * φ (glue j a))
        (hG.comp (continuous_glue j).measurable)]
    have e1 : ∀ t, ∫⁻ p, ENNReal.ofReal (rho j (pt (t, p))) * φ (pt (t, p)) ∂m =
        ∫⁻ y, ∫⁻ θ, ENNReal.ofReal (rho j (pt (t, y, θ))) * φ (pt (t, y, θ)) ∂ang := fun t =>
      lintegral_prod _ (hG.comp (hpt' t).measurable).aemeasurable
    simp only [e1]
    symm
    rw [lintegral_lintegral_swap]
    · refine lintegral_congr fun y => Eq.symm ?_
      rw [GlobalTheory.T.lintegral_complex_eq_polar_sqrt ε (c y) hε
        (fun z => ENNReal.ofReal (rho j (glue j (z, y))) * φ (glue j (z, y)))
        (hG.comp ((continuous_glue j).measurable.comp measurable_prodMk_right))
        (by simp [rho, glue_self])]
      refine lintegral_congr fun t => ?_
      rw [lintegral_const_mul' _ _ (by simp), lintegral_smul_measure]
      rfl
    · refine Measurable.aemeasurable ?_
      refine Measurable.lintegral_prod_right' (f := fun a : (ℝ × ({i // i ≠ j} → ℂ)) × ℝ =>
        ENNReal.ofReal (rho j (pt (a.1.1, a.1.2, a.2))) * φ (pt (a.1.1, a.1.2, a.2))) ?_
      exact hJ.comp (by fun_prop)
  · let ψ : PerpendicularEmbedding.Sp P Q → ℝ := fun x => rho j x * φ x
    have hψ : Continuous ψ :=
      ((continuousOn_rho j).mul hφ.continuousOn).continuous_of_tsupport_subset isOpen_ne
        (tsupport_mul_subset_right.trans ht)
    have hψs : HasCompactSupport ψ := hs.mul_left
    have e : (fun x => (rho j x).toNNReal • φ x) = ψ := by
      funext x; simp [ψ, NNReal.smul_def, rho_nonneg]
    obtain ⟨C, hC⟩ := hψ.bounded_above_of_compact_support hψs
    obtain ⟨R, hR⟩ := hψs.isCompact.isBounded.subset_closedBall 0
    let b : ({i // i ≠ j} → ℂ) × ℝ → ℝ :=
      (Metric.closedBall 0 R ×ˢ Set.univ).indicator fun _ => C
    have hb : Integrable b m := by
      refine (integrable_indicator_iff
        (Metric.isClosed_closedBall.measurableSet.prod MeasurableSet.univ)).2
        (integrableOn_const ?_ (by simp))
      rw [Measure.prod_prod]
      exact ENNReal.mul_ne_top measure_closedBall_lt_top.ne (measure_ne_top _ _)
    have hle : ∀ t p, ‖ψ (pt (t, p))‖ ≤ b p := fun t p => by
      by_cases h : p ∈ Metric.closedBall (0 : {i // i ≠ j} → ℂ) R ×ˢ (Set.univ : Set ℝ)
      · simp only [b, Set.indicator_of_mem h]; exact hC _
      · simp only [b, Set.indicator_of_notMem h]
        rw [image_eq_zero_of_notMem_tsupport (f := ψ), norm_zero]
        intro h1
        exact h ⟨mem_closedBall_zero_iff.2 ((norm_le_glue j (_, p.1)).trans
          (mem_closedBall_zero_iff.1 (hR h1))), trivial⟩
    have hm : ∀ t, AEStronglyMeasurable (fun p => ψ (pt (t, p))) m := fun t =>
      (hψ.comp (hpt' t)).aestronglyMeasurable
    constructor
    · intro t
      refine (integrable_withDensity_iff_integrable_smul hd).2 ?_
      rw [e, integrable_map_measure hψ.aestronglyMeasurable (hpt' t).aemeasurable]
      exact hb.mono' (hm t) (ae_of_all _ (hle t))
    · have e2 : ∀ t, ∫ x, φ x ∂((m.map fun p => pt (t, p)).withDensity
          fun x => ENNReal.ofReal (rho j x)) = ∫ p, ψ (pt (t, p)) ∂m := fun t => by
        refine (integral_withDensity_eq_integral_smul hd φ).trans ?_
        rw [e, integral_map (hpt' t).aemeasurable hψ.aestronglyMeasurable]
      simp only [e2]
      exact continuous_of_dominated hm (fun t => ae_of_all _ (hle t)) hb
        (ae_of_all _ fun p => hψ.comp (hpt.comp (by fun_prop)))
end GlobalTheory.RealPlaceCompare
