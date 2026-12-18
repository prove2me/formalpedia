-- Prove2me | solution 1 for ExplainInfoDesign.theorem_4_1_lower
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:43:56.244797+00:00
-- url     : https://prove2.me/submissions/18d2c38e-17cc-4609-9ea5-c24a15cb70a8

import Mathlib
import Theorems.hex_47.hex_5c.Thm_ExplainInfoDesign_pooling_improvement
import Theorems.hex_b5.hex_e3.Thm_ExplainInfoDesign_conversion_4_1_1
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

open GLHelp in
theorem solution (m : ℕ) (hm : 1 ≤ m) (K : ℕ) (hK : 1 ≤ K) (F : Measure (Fin m → ℝ))
    (u : (Fin m → ℝ) → ℝ) (hF : IsContinuousPrior (cube m) F) (hu : IsUtility (cube m) u) :
    OPT F u K ≤ ((m : ℝ) + 1) * OPTconvex (cube m) F u K := by
  haveI := hF.1.isProbability
  have hcc : Convex ℝ (cube m) := convex_Icc _ _
  have hck : IsCompact (cube m) := isCompact_Icc
  haveI : Nonempty (Scheme (Fin m → ℝ) K) := ⟨constScheme K hK⟩
  unfold OPT
  refine ciSup_le fun π => ?_
  obtain ⟨π', hpool, hmean, hw⟩ := pooling_improvement (cube m) hcc hck F hF.1.null_compl hF.2.1 π
    (fun s => u (postMean F π s))
  have hfr : Module.finrank ℝ (Fin m → ℝ) = m := Module.finrank_fin_fun ℝ
  rw [hfr] at hpool
  have h1 : expUtil F u π ≤ expUtil F u π' := expUtil_le_of_improve F u π π' hmean hw
  obtain ⟨πc, hπc, h2⟩ := conversion_4_1_1 m hm F hF u hu K π' hpool
  have hbdd : BddAbove (range fun p : {π : Scheme (Fin m → ℝ) K // IsConvexPartitional (cube m) π} =>
      expUtil F u p.1) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨p, rfl⟩
    exact (expUtil_mem_Icc (cube m) hcc hck F hF.1 u hu.mem_Icc p.1).2
  have h3 : expUtil F u πc ≤ OPTconvex (cube m) F u K :=
    le_ciSup (f := fun p : {π : Scheme (Fin m → ℝ) K // IsConvexPartitional (cube m) π} =>
      expUtil F u p.1) hbdd ⟨πc, hπc⟩
  have hm0 : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
  calc expUtil F u π ≤ expUtil F u π' := h1
    _ ≤ ((m : ℝ) + 1) * expUtil F u πc := h2
    _ ≤ ((m : ℝ) + 1) * OPTconvex (cube m) F u K := mul_le_mul_of_nonneg_left h3 hm0
