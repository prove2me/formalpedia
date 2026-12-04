-- Prove2me | solution 1 for Kyprianou.Ch07.iidRealWalkFourierOccupationCriterionV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T18:37:56.176246+00:00
-- url     : https://prove2.me/submissions/4ecb019e-934e-40dd-8fee-8c09ce9b2705

import Theorems.hex_13.hex_25.Thm_Kyprianou_Ch07_realWalkCharacteristicQuadraticLowerBoundV1
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Measure.Prod
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_50.hex_4c.Def_Kyprianou_Ch07_TransienceAndRecurrence
import Mathlib.Analysis.SpecificLimits.Basic
import Theorems.hex_92.hex_f4.Thm_Kyprianou_Ch07_finiteDiscreteGreenBoundsAbelWindowV1
import Theorems.hex_b2.hex_5b.Thm_Kyprianou_Ch07_recurrentDiscreteGreenForcesTranslatedPotentialGrowthV1
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option linter.style.haveILetI false

theorem solution
    (M : Measure ℝ) [IsProbabilityMeasure M] :
    (∃ a : ℝ, 0 < a ∧
      (∑' n : ℕ, (Measure.pi (fun _ : Fin (n + 1) => M))
        {z | |∑ i, z i| < a}) < ⊤) ↔
    ∃ ε : ℝ, 0 < ε ∧
      (∀ θ : ℝ, θ ∈ Ioo (-ε) ε → θ ≠ 0 → charFun M θ ≠ 1) ∧
      IntegrableOn (fun θ : ℝ => ((1 - charFun M θ)⁻¹).re) (Ioo (-ε) ε) volume := by
  have quadraticGapControlsCompensatedAbelResolventV1 (z : ℂ) (c θ y r : ℝ)
      (hc : 0 < c) (hr : 1/2 ≤ r) (hr1 : r ≤ 1) (hgap : c*θ^2 ≤ 1-z.re) :
      |(1-Real.cos (θ*y))*((1-(r:ℂ)*z)⁻¹).re| ≤ y^2/c := by
    have hsafe : 0 ≤ 1-Real.cos (θ*y) := sub_nonneg.mpr (Real.cos_le_one _)
    by_cases hθ : θ = 0
    · subst θ; simp [div_nonneg (sq_nonneg _) hc.le]
    have hsq : 0 < θ^2 := sq_pos_of_ne_zero hθ
    have hden : (c*θ^2)/2 ≤ (1-(r:ℂ)*z).re := by
      simp only [Complex.sub_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      have h1 := mul_le_mul_of_nonneg_left hgap (show 0 ≤ r by linarith)
      have h2 := mul_le_mul_of_nonneg_right hr (mul_nonneg hc.le hsq.le)
      linarith
    have hd : (c*θ^2)/2 ≤ ‖1-(r:ℂ)*z‖ := hden.trans (Complex.re_le_norm _)
    have hdpos : 0 < c*θ^2/2 := by positivity
    have hbound : |((1-(r:ℂ)*z)⁻¹).re| ≤ (c*θ^2/2)⁻¹ := by
      calc
        _ ≤ ‖(1-(r:ℂ)*z)⁻¹‖ := Complex.abs_re_le_norm _
        _ = _ := norm_inv _
        _ ≤ _ := inv_anti₀ hdpos hd
    have hcos : 1-Real.cos (θ*y) ≤ (θ*y)^2/2 := by linarith [Real.one_sub_sq_div_two_le_cos (x := θ*y)]
    rw [abs_mul,abs_of_nonneg hsafe]
    calc
      _ ≤ ((θ*y)^2/2)*(c*θ^2/2)⁻¹ := mul_le_mul hcos hbound (abs_nonneg _) (by positivity)
      _ = _ := by field_simp [hc.ne',hθ] <;> ring

  have realWalkCompensatedAbelLimitV1 (M : Measure ℝ) [IsProbabilityMeasure M]
      (ε c : ℝ) (hc : 0 < c) (hgap : ∀ θ, |θ| < ε → c*θ^2 ≤ 1-(charFun M θ).re)
      (δ y : ℝ) (hδε : δ ≤ ε) (r : ℕ → ℝ)
      (hr : ∀ n, 1/2 ≤ r n ∧ r n ≤ 1) (hrt : Tendsto r atTop (𝓝 1)) :
      Tendsto (fun n => ∫ θ in Ioo (-δ) δ,
        (1-Real.cos (θ*y))*((1-(r n:ℂ)*charFun M θ)⁻¹).re)
        atTop (𝓝 (∫ θ in Ioo (-δ) δ, (1-Real.cos (θ*y))*((1-charFun M θ)⁻¹).re)) := by
    let S := Ioo (-δ) δ
    let μ := (volume : Measure ℝ).restrict S
    have hS : ∀ᵐ θ ∂μ, θ ∈ S := ae_restrict_mem measurableSet_Ioo
    have hz : ∀ᵐ θ ∂μ, θ ≠ 0 := ae_restrict_of_ae (ae_iff.mpr (by simp))
    have hm : Measurable (fun θ : ℝ => 1-Real.cos (θ*y)) :=
      measurable_const.sub (Real.continuous_cos.measurable.comp (measurable_id.mul_const y))
    apply tendsto_integral_of_dominated_convergence (fun _ => y^2/c)
    · intro n
      exact (hm.mul (Complex.continuous_re.measurable.comp
        ((measurable_const.sub (measurable_const.mul measurable_charFun)).inv))).aestronglyMeasurable
    · exact integrableOn_const (by simp [S,Real.volume_Ioo])
    · intro n
      filter_upwards [hS] with θ hθ
      exact quadraticGapControlsCompensatedAbelResolventV1 _ _ _ _ _ hc (hr n).1 (hr n).2
        (hgap _ ((abs_lt.mpr hθ).trans_le hδε))
    · filter_upwards [hS,hz] with θ hθ h0
      have hg := hgap _ ((abs_lt.mpr hθ).trans_le hδε)
      have hden : (1:ℂ)-charFun M θ ≠ 0 := by
        intro he
        have he' := congrArg Complex.re he
        simp only [Complex.sub_re,Complex.one_re,Complex.zero_re] at he'
        have hp : 0 < c*θ^2 := mul_pos hc (sq_pos_of_ne_zero h0)
        linarith
      have hp : Tendsto (fun n => (1:ℂ)-(r n:ℂ)*charFun M θ) atTop (𝓝 (1-charFun M θ)) := by
        simpa using (tendsto_const_nhds (x := (1:ℂ))).sub
          ((Complex.continuous_ofReal.continuousAt.tendsto.comp hrt).mul_const (charFun M θ))
      exact tendsto_const_nhds.mul (Complex.continuous_re.continuousAt.tendsto.comp (hp.inv₀ hden))
  have realWalkReciprocalIntegrableOfBoundedAbelV1
      (M : Measure ℝ) [IsProbabilityMeasure M] (ε : ℝ) (r : ℕ → ℝ)
      (hrt : Tendsto r atTop (𝓝 1))
      (hnz : ∀ θ ∈ Ioo (-ε) ε, θ ≠ 0 → charFun M θ ≠ 1)
      (C : ENNReal) (hC : C < ⊤)
      (hb : ∀ n, (∫⁻ θ in Ioo (-ε) ε, ENNReal.ofReal (((1-(r n:ℂ)*charFun M θ)⁻¹).re)) ≤ C) :
      IntegrableOn (fun θ => ((1-charFun M θ)⁻¹).re) (Ioo (-ε) ε) volume := by
    let μ := (volume : Measure ℝ).restrict (Ioo (-ε) ε)
    let R := fun θ : ℝ => ((1-charFun M θ)⁻¹).re
    let F := fun n (θ : ℝ) => ENNReal.ofReal (((1-(r n:ℂ)*charFun M θ)⁻¹).re)
    have hm : Measurable R :=
      Complex.continuous_re.measurable.comp ((measurable_const.sub measurable_charFun).inv)
    have hfm (n : ℕ) : Measurable (F n) := ENNReal.measurable_ofReal.comp
      (Complex.continuous_re.measurable.comp ((measurable_const.sub
        (measurable_const.mul measurable_charFun)).inv))
    have hp (θ : ℝ) : 0 ≤ R θ := by
      dsimp [R]; rw [Complex.inv_re]; apply div_nonneg _ (Complex.normSq_nonneg _)
      rw [Complex.sub_re,Complex.one_re]
      exact sub_nonneg.mpr ((Complex.re_le_norm _).trans (norm_charFun_le_one _))
    have hz : ∀ᵐ θ ∂μ, θ ≠ 0 := ae_restrict_of_ae (ae_iff.mpr (by simp))
    have hθ : ∀ᵐ θ ∂μ, θ ∈ Ioo (-ε) ε := ae_restrict_mem measurableSet_Ioo
    have hconv : ∀ᵐ θ ∂μ, Tendsto (fun n => F n θ) atTop (𝓝 (ENNReal.ofReal (R θ))) := by
      filter_upwards [hz,hθ] with θ h0 hi
      have hn : (1:ℂ)-charFun M θ ≠ 0 := sub_ne_zero.mpr (Ne.symm (hnz θ hi h0))
      have hL : Tendsto (fun n => (1:ℂ)-(r n:ℂ)*charFun M θ) atTop (𝓝 (1-charFun M θ)) := by
        simpa using (tendsto_const_nhds (x := (1:ℂ))).sub
          ((Complex.continuous_ofReal.continuousAt.tendsto.comp hrt).mul_const (charFun M θ))
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (Complex.continuous_re.continuousAt.tendsto.comp (hL.inv₀ hn))
    refine ⟨hm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (Eventually.of_forall hp)).mpr ?_⟩
    apply lt_of_le_of_lt _ hC
    change (∫⁻ θ, ENNReal.ofReal (R θ) ∂μ) ≤ C
    calc
      _ = (∫⁻ θ, liminf (fun n => F n θ) atTop ∂μ) := lintegral_congr_ae
        (hconv.mono (fun _ h => h.liminf_eq.symm))
      _ ≤ liminf (fun n => ∫⁻ θ, F n θ ∂μ) atTop := lintegral_liminf_le hfm
      _ ≤ liminf (fun _ : ℕ => C) atTop := liminf_le_liminf (Eventually.of_forall hb)
      _ = _ := by simp
  have iidZeroWalkEveryGreenMassTopV1 (a : ℝ) (ha : 0 < a) :
      (∑' n : ℕ, (Measure.pi (fun _ : Fin (n+1) => Measure.dirac (0:ℝ)))
        {z | |∑ i, z i| < a}) = ⊤ := by
    have he (n : ℕ) : (Measure.pi (fun _ : Fin (n+1) => Measure.dirac (0:ℝ)))
        {z | |∑ i, z i| < a} = 1 := by
      let μ := (Measure.pi (fun _ : Fin (n+1) => Measure.dirac (0:ℝ)))
      have hx (i : Fin (n+1)) : ∀ᵐ z ∂μ, z i = 0 := by
        have hp := measurePreserving_eval (fun _ : Fin (n+1) => Measure.dirac (0:ℝ)) i
        have hh : ∀ᵐ x ∂Measure.dirac (0:ℝ), x = 0 := by simp
        rw [← hp.map_eq] at hh
        exact (ae_map_iff hp.measurable.aemeasurable
          (show MeasurableSet {x : ℝ | x = 0} from measurableSet_singleton 0)).mp hh
      have hz : ∀ᵐ z ∂μ, ∀ i, z i = 0 := ae_all_iff.mpr hx
      have hA : {z : Fin (n+1) → ℝ | |∑ i, z i| < a} =ᵐ[μ] Set.univ := by
        filter_upwards [hz] with z hz
        change (|∑ i, z i| < a) = (z ∈ Set.univ)
        simp [hz,ha]
      exact (measure_congr hA).trans measure_univ
    simp_rw [he]
    exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
  classical
  by_cases h0 : M = Measure.dirac 0
  · subst M
    constructor
    · rintro ⟨a,ha,hf⟩
      rw [iidZeroWalkEveryGreenMassTopV1 a ha] at hf
      exact (lt_irrefl _ hf).elim
    · rintro ⟨δ,hδ,hn,_⟩
      have hh := hn (δ/2) ⟨by linarith,by linarith⟩ (by linarith)
      exact (hh (by simp [charFun_dirac])).elim
  obtain ⟨η,c,hη,hc,hgap⟩ := Kyprianou.Ch07.realWalkCharacteristicQuadraticLowerBoundV1 M h0
  have hNZ (δ : ℝ) (hd : δ ≤ η) (θ : ℝ) (hθ : θ ∈ Ioo (-δ) δ) (h0 : θ ≠ 0) :
      charFun M θ ≠ 1 := by
    have h := hgap θ ((abs_lt.mpr hθ).trans_le hd)
    intro hh
    rw [hh,Complex.one_re,sub_self] at h
    exact (not_le_of_gt (mul_pos hc (sq_pos_of_ne_zero h0))) h
  let r := fun n : ℕ => 1-1/((n:ℝ)+2)
  have hr (n : ℕ) : 1/2 ≤ r n ∧ r n < 1 := by
    have hp : 0 < (n:ℝ)+2 := by positivity
    have hle : 1/((n:ℝ)+2) ≤ 1/2 := (div_le_div_iff₀ hp (by norm_num)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n])
    have hpos : 0 < 1/((n:ℝ)+2) := by positivity
    dsimp [r]; constructor <;> linarith
  have hrt : Tendsto r atTop (𝓝 1) := by
    have hg := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 1)
    convert (tendsto_const_nhds (x := (1:ℝ))).sub hg using 1
    · funext n; dsimp [r]; push_cast; ring
    · simp
  constructor
  · intro hf
    obtain ⟨δ,hδ,hδη,C,hC,hb⟩ := Kyprianou.Ch07.finiteDiscreteGreenBoundsAbelWindowV1 M hf η hη
    exact ⟨δ,hδ,hNZ _ hδη,realWalkReciprocalIntegrableOfBoundedAbelV1 M δ r hrt (hNZ _ hδη)
      C hC (fun n => hb _ (hr n).1 (hr n).2)⟩
  · rintro ⟨ε,hε,_,hI⟩
    by_contra hf
    let δ := min ε η
    have hδ : 0 < δ := lt_min hε hη
    have hδη : δ ≤ η := min_le_right _ _
    have hδε : δ ≤ ε := min_le_left _ _
    have hJ : IntegrableOn (fun θ => ((1-charFun M θ)⁻¹).re) (Ioo (-δ) δ) volume :=
      hI.mono_set (Ioo_subset_Ioo (neg_le_neg hδε) hδε)
    let R := fun θ : ℝ => ((1-charFun M θ)⁻¹).re
    have hpos (θ : ℝ) : 0 ≤ R θ := by
      dsimp [R]; rw [Complex.inv_re]; apply div_nonneg _ (Complex.normSq_nonneg _)
      rw [Complex.sub_re,Complex.one_re]
      exact sub_nonneg.mpr ((Complex.re_le_norm _).trans (norm_charFun_le_one _))
    let B := ∫ θ in Ioo (-δ) δ, 2*R θ
    obtain ⟨y,hy⟩ := Kyprianou.Ch07.recurrentDiscreteGreenForcesTranslatedPotentialGrowthV1 M h0 hf δ hδ
      (hNZ _ hδη) r hr hrt (B+1)
    have hL := realWalkCompensatedAbelLimitV1 M η c hc hgap δ y hδη r (fun n => ⟨(hr n).1,(hr n).2.le⟩) hrt
    have hlo := le_of_tendsto_of_tendsto tendsto_const_nhds hL (hy.mono fun _ h => h.le)
    have hub : (∫ θ in Ioo (-δ) δ, (1-Real.cos (θ*y))*R θ) ≤ B := by
      apply integral_mono_of_nonneg _ (hJ.const_mul 2)
      · exact Eventually.of_forall fun θ => mul_le_mul_of_nonneg_right (show 1 - Real.cos (θ*y) ≤ 2 by linarith [Real.neg_one_le_cos (θ*y)]) (hpos _)
      · exact Eventually.of_forall fun θ => mul_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (hpos _)
    change B+1 ≤ ∫ θ in Ioo (-δ) δ, (1-Real.cos (θ*y))*R θ at hlo
    linarith
