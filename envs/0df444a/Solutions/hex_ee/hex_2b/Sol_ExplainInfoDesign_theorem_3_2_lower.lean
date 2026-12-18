-- Prove2me | solution 1 for ExplainInfoDesign.theorem_3_2_lower
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:47:19.152742+00:00
-- url     : https://prove2.me/submissions/7d44e198-169a-4d4c-a584-271234c28059

import Mathlib
import Theorems.hex_47.hex_5c.Thm_ExplainInfoDesign_pooling_improvement
import Theorems.hex_72.hex_ee.Thm_ExplainInfoDesign_pooling_to_bipooling_1d
import Theorems.hex_82.hex_4b.Thm_ExplainInfoDesign_bipooling_unif_two_thirds
open MeasureTheory Set ExplainInfoDesign

namespace GLHelp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E] [BorelSpace E]

lemma sig_le_one {K : ℕ} (π : Scheme E K) (s : Fin K) (θ : E) : π.sig s θ ≤ 1 := by
  have h := π.sum_sig θ
  rw [← h]
  exact Finset.single_le_sum (f := fun i => π.sig i θ) (fun i _ => π.sig_nonneg i θ)
    (Finset.mem_univ s)

lemma sig_integrable {K : ℕ} (F : Measure E) [IsFiniteMeasure F] (π : Scheme E K) (s : Fin K) :
    Integrable (π.sig s) F := by
  refine (integrable_const (1 : ℝ)).mono' (π.measurable_sig s).aestronglyMeasurable
    (ae_of_all _ fun θ => ?_)
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [π.sig_nonneg s θ], sig_le_one π s θ⟩

lemma sigProb_nonneg {K : ℕ} (F : Measure E) (π : Scheme E K) (s : Fin K) :
    0 ≤ sigProb F π s := integral_nonneg (π.sig_nonneg s)

lemma sum_sigProb {K : ℕ} (F : Measure E) [IsProbabilityMeasure F] (π : Scheme E K) :
    ∑ s, sigProb F π s = 1 := by
  unfold sigProb
  rw [← integral_finsetSum _ (fun s _ => sig_integrable F π s)]
  simp [π.sum_sig]

lemma postMean_mem [FiniteDimensional ℝ E] {K : ℕ} (Θ : Set E) (hΘc : Convex ℝ Θ) (hΘk : IsCompact Θ)
    (F : Measure E) [IsFiniteMeasure F] (hF : F Θᶜ = 0) (π : Scheme E K) (s : Fin K)
    (hp : 0 < sigProb F π s) : postMean F π s ∈ Θ := by
  set f : E → NNReal := fun θ => Real.toNNReal (π.sig s θ) with hf
  have hfm : Measurable f := (π.measurable_sig s).real_toNNReal
  set μ : Measure E := F.withDensity (fun θ => (f θ : ENNReal)) with hμ
  have hμfin : IsFiniteMeasure μ := by
    refine isFiniteMeasure_withDensity_ofReal ?_
    exact (sig_integrable F π s).hasFiniteIntegral
  have hint : ∫ θ, θ ∂μ = ∫ θ, π.sig s θ • θ ∂F := by
    rw [hμ, integral_withDensity_eq_integral_smul hfm]
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    simp only [hf, NNReal.smul_def, Real.coe_toNNReal _ (π.sig_nonneg s θ)]
  have hmass : (μ univ).toReal = sigProb F π s := by
    rw [hμ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    unfold sigProb
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (π.sig_nonneg s))
      (π.measurable_sig s).aestronglyMeasurable]
    congr 1
  have hμ0 : μ ≠ 0 := by
    intro h0
    rw [h0] at hmass
    simp at hmass
    linarith
  have hae : ∀ᵐ θ ∂μ, θ ∈ Θ := by
    rw [hμ, ae_withDensity_iff (by fun_prop)]
    have : ∀ᵐ θ ∂F, θ ∈ Θ := by
      rw [ae_iff]; exact hF
    filter_upwards [this] with θ h _ using h
  have hbdd : ∃ C, ∀ θ ∈ Θ, ‖θ‖ ≤ C := hΘk.isBounded.exists_norm_le
  obtain ⟨C, hC⟩ := hbdd
  have hiμ : Integrable (fun θ : E => θ) μ := by
    refine Integrable.of_bound (C := C) aestronglyMeasurable_id ?_
    filter_upwards [hae] with θ h using hC θ h
  haveI : NeZero μ := ⟨hμ0⟩
  have := Convex.average_mem hΘc hΘk.isClosed hae hiμ
  rw [average_eq, hint, measureReal_def, hmass] at this
  exact this

lemma expUtil_mem_Icc [FiniteDimensional ℝ E] {K : ℕ} (Θ : Set E) (hΘc : Convex ℝ Θ) (hΘk : IsCompact Θ)
    (F : Measure E) (hP : IsPrior Θ F) (u : E → ℝ) (hu : ∀ x ∈ Θ, u x ∈ Icc (0 : ℝ) 1)
    (π : Scheme E K) : expUtil F u π ∈ Icc (0 : ℝ) 1 := by
  haveI := hP.isProbability
  have hterm : ∀ s, 0 ≤ sigProb F π s * u (postMean F π s) ∧
      sigProb F π s * u (postMean F π s) ≤ sigProb F π s := by
    intro s
    rcases (sigProb_nonneg F π s).eq_or_lt with h | h
    · rw [← h]; simp
    · have hm := hu _ (postMean_mem Θ hΘc hΘk F hP.null_compl π s h)
      exact ⟨mul_nonneg h.le hm.1, by nlinarith [hm.2]⟩
  constructor
  · exact Finset.sum_nonneg fun s _ => (hterm s).1
  · calc expUtil F u π ≤ ∑ s, sigProb F π s := Finset.sum_le_sum fun s _ => (hterm s).2
      _ = 1 := sum_sigProb F π

def constScheme (K : ℕ) (hK : 1 ≤ K) : Scheme E K where
  sig s _ := if s = ⟨0, hK⟩ then 1 else 0
  measurable_sig s := measurable_const
  sig_nonneg s θ := by split_ifs <;> norm_num
  sum_sig θ := by simp

/-- Utility comparison used after `pooling_improvement`. -/
lemma expUtil_le_of_improve {K : ℕ} (F : Measure E) (u : E → ℝ) (π π' : Scheme E K)
    (hmean : ∀ s, 0 < sigProb F π' s → postMean F π' s = postMean F π s)
    (hw : ∑ s, u (postMean F π s) * sigProb F π s ≤ ∑ s, u (postMean F π s) * sigProb F π' s) :
    expUtil F u π ≤ expUtil F u π' := by
  unfold expUtil
  calc ∑ s, sigProb F π s * u (postMean F π s) = ∑ s, u (postMean F π s) * sigProb F π s := by
        simp [mul_comm]
    _ ≤ ∑ s, u (postMean F π s) * sigProb F π' s := hw
    _ = ∑ s, sigProb F π' s * u (postMean F π' s) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rcases (sigProb_nonneg F π' s).eq_or_lt with h | h
        · rw [← h]; simp
        · rw [hmean s h, mul_comm]

end GLHelp

lemma unifUnit_continuous : IsContinuousPrior stateInterval unifUnit := by
  refine ⟨⟨⟨?_⟩, ?_⟩, ?_, ?_⟩
  · simp [unifUnit, Measure.restrict_apply_univ, Real.volume_Icc]
  · simp [unifUnit, stateInterval, Measure.restrict_apply' measurableSet_Icc]
  · exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  · intro U hU hne
    obtain ⟨x, hxU, hxI⟩ := hne
    have hcl : x ∈ closure (Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]; exact hxI
    have hne2 : (U ∩ Ioo (0 : ℝ) 1).Nonempty := (mem_closure_iff.1 hcl) U hU hxU
    have hpos : 0 < volume (U ∩ Ioo (0 : ℝ) 1) := (hU.inter isOpen_Ioo).measure_pos _ hne2
    unfold unifUnit
    rw [Measure.restrict_apply hU.measurableSet]
    exact lt_of_lt_of_le hpos (measure_mono (inter_subset_inter_right _ Ioo_subset_Icc_self))

open GLHelp in
theorem solution (u : ℝ → ℝ) (hu : IsUtility stateInterval u) (K K' : ℕ) (hK : 2 ≤ K)
    (hK' : 3 * K ≤ 2 * K') : (2 / 3 : ℝ) * OPT unifUnit u K ≤ OPTpart unifUnit u K' := by
  have hF := unifUnit_continuous
  haveI := hF.1.isProbability
  have hcc : Convex ℝ stateInterval := convex_Icc _ _
  have hck : IsCompact stateInterval := isCompact_Icc
  haveI : Nonempty (Scheme ℝ K) := ⟨constScheme K (by omega)⟩
  have hbdd : BddAbove (range fun p : {π : Scheme ℝ K' // IsIntervalPartitional K' π} =>
      expUtil unifUnit u p.1) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨p, rfl⟩
    exact (expUtil_mem_Icc stateInterval hcc hck unifUnit hF.1 u hu.mem_Icc p.1).2
  suffices h : OPT unifUnit u K ≤ (3 / 2 : ℝ) * OPTpart unifUnit u K' by linarith
  unfold OPT
  refine ciSup_le fun π => ?_
  obtain ⟨π', hpool, hmean, hw⟩ := pooling_improvement stateInterval hcc hck unifUnit
    hF.1.null_compl hF.2.1 π (fun s => u (postMean unifUnit π s))
  rw [Module.finrank_self] at hpool
  have h1 : expUtil unifUnit u π ≤ expUtil unifUnit u π' :=
    expUtil_le_of_improve unifUnit u π π' hmean hw
  obtain ⟨n, b, part, hbp⟩ := pooling_to_bipooling_1d unifUnit hF π' hpool
  obtain ⟨πA, hAp, h2⟩ := bipooling_unif_two_thirds u hu π' b part hbp K' hK'
  have h3 : expUtil unifUnit u πA ≤ OPTpart unifUnit u K' :=
    le_ciSup (f := fun p : {π : Scheme ℝ K' // IsIntervalPartitional K' π} =>
      expUtil unifUnit u p.1) hbdd ⟨πA, hAp⟩
  linarith
