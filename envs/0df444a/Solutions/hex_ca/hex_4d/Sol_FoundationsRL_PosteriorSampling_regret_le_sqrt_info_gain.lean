-- Prove2me | solution 1 for FoundationsRL.PosteriorSampling.regret_le_sqrt_info_gain
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:29:04.108029+00:00
-- url     : https://prove2.me/submissions/bc3d005d-57f8-43b4-bafa-e70095dae5a0

import Theorems.hex_00.hex_26.Thm_FoundationsRL_PosteriorSampling_bayesRegret_eq_sum_round
import Theorems.hex_c9.hex_ef.Thm_FoundationsRL_PosteriorSampling_round_regret_eq_posterior_means
import Theorems.hex_dd.hex_c3.Thm_FoundationsRL_PosteriorSampling_decoupling_posterior_means
import Theorems.hex_5f.hex_57.Thm_FoundationsRL_PosteriorSampling_sq_mean_gap_le_info_gain
import Theorems.hex_68.hex_1b.Thm_FoundationsRL_PosteriorSampling_sum_infoGain_le_log
import Theorems.hex_d8.hex_14.Thm_FoundationsRL_PosteriorSampling_posterior_support

open MeasureTheory ProbabilityTheory BanditAlgorithm InformationTheory FoundationsRL.PosteriorSampling
open scoped ENNReal

namespace JRegret

lemma abs_integral_le_one {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsZeroOrProbabilityMeasure ν] (f : X → ℝ) (hf : ∀ᵐ x ∂ν, |f x| ≤ 1) :
    |∫ x, f x ∂ν| ≤ 1 := by
  have h := norm_integral_le_of_norm_le_const (μ := ν) (C := 1) (f := f) hf
  have h2 : ν.real Set.univ ≤ 1 := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := ν) (s := Set.univ))
  simpa using h.trans (by simpa using h2)

lemma hint_of {A : ℕ} (μ : Measure (BanditModel A)) [IsProbabilityMeasure μ]
    (hμ : RewardsInUnitInterval μ) (a : Fin A) : Integrable (fun M => meanReward M a) μ := by
  refine Integrable.of_bound (measurable_meanReward a).aestronglyMeasurable 1 ?_
  filter_upwards [hμ] with M hM
  have := (M.2 a).1
  have hae : ∀ᵐ r ∂(M.1 a), r ∈ Set.Icc (0 : ℝ) 1 :=
    (mem_ae_iff_prob_eq_one measurableSet_Icc).2 (hM a)
  have := abs_integral_le_one (M.1 a) (fun r => r) (by
    filter_upwards [hae] with r hr
    rw [abs_le]; constructor <;> linarith [hr.1, hr.2])
  simpa [meanReward, Real.norm_eq_abs] using this

variable {A : ℕ} [NeZero A] (μ : Measure (BanditModel A)) [IsProbabilityMeasure μ]
  (sel : OptimalSelection A) (π : BanditPolicy A)

noncomputable def Q (t : ℕ) (h : BanditHistory A t) : ℝ :=
  ∑ a, ∑ a', (π.select t h {a}).toReal * (π.select t h {a'}).toReal *
    (postMeanGiven μ sel π t h a' a - postMean μ sel π t h a) ^ 2

lemma Q_nonneg (t : ℕ) (h : BanditHistory A t) : 0 ≤ Q μ sel π t h :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

lemma measurable_postMean (t : ℕ) (a : Fin A) :
    Measurable fun h => postMean μ sel π t h a :=
  (StronglyMeasurable.integral_kernel (κ := posterior μ sel π t)
    (f := fun z : Fin A × (Fin A → ℝ) => z.2 a)
    ((measurable_pi_apply a).comp measurable_snd).stronglyMeasurable).measurable

lemma measurable_postMeanGiven (t : ℕ) (a' a : Fin A) :
    Measurable fun h => postMeanGiven μ sel π t h a' a := by
  have hS : MeasurableSet {z : Fin A × (Fin A → ℝ) | z.1 = a'} :=
    measurable_fst (measurableSet_singleton a')
  have heq : ∀ h, postMeanGiven μ sel π t h a' a =
      ((posterior μ sel π t h {z | z.1 = a'})⁻¹).toReal *
        ∫ z, {z : Fin A × (Fin A → ℝ) | z.1 = a'}.indicator (fun z => z.2 a) z
          ∂posterior μ sel π t h := by
    intro h
    unfold postMeanGiven
    rw [ProbabilityTheory.cond, integral_smul_measure, integral_indicator hS, smul_eq_mul]
  simp_rw [heq]
  refine (Measurable.ennreal_toReal ?_).mul ?_
  · exact (Kernel.measurable_coe _ hS).inv
  · exact (StronglyMeasurable.integral_kernel (κ := posterior μ sel π t)
      (((measurable_pi_apply a).comp measurable_snd).indicator hS).stronglyMeasurable).measurable

lemma measurable_Q (t : ℕ) : Measurable (Q μ sel π t) := by
  have hK : ∀ a, Measurable fun h => (π.select t h {a}).toReal := fun a =>
    (Kernel.measurable_coe _ (measurableSet_singleton a)).ennreal_toReal
  unfold Q
  refine Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun a' _ => ?_
  exact ((hK a).mul (hK a')).mul
    (((measurable_postMeanGiven μ sel π t a' a).sub (measurable_postMean μ sel π t a)).pow_const 2)

lemma Q_le (hμ : RewardsInUnitInterval μ) (t : ℕ) :
    ∀ᵐ h ∂histLaw μ π t, Q μ sel π t h ≤ (A : ℝ) * A * 4 := by
  have hS : MeasurableSet {z : Fin A × (Fin A → ℝ) | ∀ a, z.2 a ∈ Set.Icc (0 : ℝ) 1} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun a =>
      ((measurable_pi_apply a).comp measurable_snd) measurableSet_Icc
  filter_upwards [posterior_support μ sel hμ π t] with h hh
  have hae : ∀ᵐ z ∂posterior μ sel π t h, ∀ a, z.2 a ∈ Set.Icc (0 : ℝ) 1 :=
    (mem_ae_iff_prob_eq_one hS).2 hh
  have habs : ∀ a, ∀ᵐ z ∂posterior μ sel π t h, |z.2 a| ≤ 1 := fun a => by
    filter_upwards [hae] with z hz
    rw [abs_le]; constructor <;> linarith [(hz a).1, (hz a).2]
  have hpm : ∀ a, |postMean μ sel π t h a| ≤ 1 := fun a =>
    abs_integral_le_one _ _ (habs a)
  have hpmg : ∀ a' a, |postMeanGiven μ sel π t h a' a| ≤ 1 := fun a' a =>
    abs_integral_le_one _ _ (cond_absolutelyContinuous.ae_le (habs a))
  have hK : ∀ a, (π.select t h {a}).toReal ≤ 1 := fun a =>
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := π.select t h) (s := {a}))
  unfold Q
  have : ∀ a a', (π.select t h {a}).toReal * (π.select t h {a'}).toReal *
      (postMeanGiven μ sel π t h a' a - postMean μ sel π t h a) ^ 2 ≤ 4 := by
    intro a a'
    have e1 := abs_le.mp (hpmg a' a)
    have e2 := abs_le.mp (hpm a)
    have hsq : (postMeanGiven μ sel π t h a' a - postMean μ sel π t h a) ^ 2 ≤ 4 := by
      nlinarith [e1.1, e1.2, e2.1, e2.2]
    have hk : (π.select t h {a}).toReal * (π.select t h {a'}).toReal ≤ 1 :=
      mul_le_one₀ (hK a) ENNReal.toReal_nonneg (hK a')
    calc _ ≤ 1 * 4 := mul_le_mul hk hsq (sq_nonneg _) zero_le_one
      _ = 4 := one_mul 4
  calc _ ≤ ∑ _a : Fin A, ∑ _a' : Fin A, (4 : ℝ) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun a' _ => this a a'
    _ = (A : ℝ) * A * 4 := by simp; ring

lemma round_bound (hμ : RewardsInUnitInterval μ) (T : ℕ) (hπ : IsPosteriorSampling μ sel π T)
    (t : ℕ) (ht : t < T) (hfin : expectedInfoGain μ sel π t ≠ ⊤) :
    ∫ h, (∫ z, (z.2.2.2 z.2.2.1 - z.2.2.2 z.1) ∂roundLaw μ sel π t h) ∂histLaw μ π t ≤
      Real.sqrt (A * (expectedInfoGain μ sel π t).toReal) := by
  set q := Q μ sel π t with hq
  have hqm : Measurable q := measurable_Q μ sel π t
  have hqb := Q_le μ sel π hμ t
  set g : BanditHistory A t → ℝ := fun h => Real.sqrt (A * q h) with hg
  have hgm : Measurable g := (measurable_const.mul hqm).sqrt
  have hgb : ∀ᵐ h ∂histLaw μ π t, ‖g h‖ ≤ Real.sqrt (A * (A * A * 4)) := by
    filter_upwards [hqb] with h hh
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))
  have hgi : Integrable g (histLaw μ π t) :=
    Integrable.of_bound hgm.aestronglyMeasurable _ hgb
  have hqi : Integrable q (histLaw μ π t) := by
    refine Integrable.of_bound hqm.aestronglyMeasurable ((A : ℝ) * A * 4) ?_
    filter_upwards [hqb] with h hh
    rw [Real.norm_eq_abs, abs_of_nonneg (Q_nonneg μ sel π t h)]; exact hh
  have hint := hint_of μ hμ
  have hFg : ∀ᵐ h ∂histLaw μ π t,
      (∫ z, (z.2.2.2 z.2.2.1 - z.2.2.2 z.1) ∂roundLaw μ sel π t h) ≤ g h := by
    filter_upwards [round_regret_eq_posterior_means μ sel hint π T hπ t ht] with h hh
    rw [hh]
    exact decoupling_posterior_means μ sel π t h
  have h1 : ∫ h, (∫ z, (z.2.2.2 z.2.2.1 - z.2.2.2 z.1) ∂roundLaw μ sel π t h) ∂histLaw μ π t ≤
      ∫ h, g h ∂histLaw μ π t := by
    by_cases hF : Integrable (fun h => ∫ z, (z.2.2.2 z.2.2.1 - z.2.2.2 z.1) ∂roundLaw μ sel π t h)
      (histLaw μ π t)
    · exact integral_mono_ae hF hgi hFg
    · rw [integral_undef hF]
      exact integral_nonneg fun _ => Real.sqrt_nonneg _
  have h2 : ∫ h, g h ∂histLaw μ π t ≤ Real.sqrt (A * ∫ h, q h ∂histLaw μ π t) := by
    have hmem : MemLp g 2 (histLaw μ π t) :=
      MemLp.of_bound hgm.aestronglyMeasurable _ hgb
    have hv := variance_nonneg g (histLaw μ π t)
    rw [variance_eq_sub hmem] at hv
    have hsq : ∀ h, (g ^ 2) h = A * q h := fun h => by
      simp only [Pi.pow_apply, hg]
      exact Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Q_nonneg μ sel π t h))
    have hI : ∫ h, (g ^ 2) h ∂histLaw μ π t = A * ∫ h, q h ∂histLaw μ π t := by
      simp_rw [hsq]; exact integral_const_mul _ _
    rw [hI] at hv
    exact (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))
  have h3 : ∫ h, q h ∂histLaw μ π t ≤ (expectedInfoGain μ sel π t).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (Q_nonneg μ sel π t))
      hqm.aestronglyMeasurable]
    apply ENNReal.toReal_mono hfin
    unfold expectedInfoGain
    apply lintegral_mono_ae
    filter_upwards [sq_mean_gap_le_info_gain μ sel hμ π T hπ t ht] with h hh
    exact hh.1.trans hh.2.le
  exact h1.trans (h2.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))))

end JRegret

open JRegret in
theorem solution {A : ℕ} [NeZero A]
    (μ : Measure (BanditModel A)) [IsProbabilityMeasure μ] (sel : OptimalSelection A)
    (hμ : RewardsInUnitInterval μ) (π : BanditPolicy A) (T : ℕ)
    (hπ : IsPosteriorSampling μ sel π T) :
    bayesRegret μ sel π T ≤
      Real.sqrt ((A : ℝ) * T *
        (∑ t ∈ Finset.range T, expectedInfoGain μ sel π t).toReal) := by
  have hint := hint_of μ hμ
  rw [bayesRegret_eq_sum_round μ sel hint π T]
  obtain ⟨hfin, -, -⟩ := sum_infoGain_le_log μ sel π T
  have hfin_t : ∀ t ∈ Finset.range T, expectedInfoGain μ sel π t ≠ ⊤ := fun t ht =>
    ne_top_of_le_ne_top hfin (Finset.single_le_sum (fun _ _ => zero_le) ht)
  rw [ENNReal.toReal_sum hfin_t]
  set x : ℕ → ℝ := fun t => (expectedInfoGain μ sel π t).toReal with hx
  calc _ ≤ ∑ t : Fin T, Real.sqrt (A * x t) :=
        Finset.sum_le_sum fun t _ => round_bound μ sel π hμ T hπ t t.2
          (hfin_t t (Finset.mem_range.2 t.2))
    _ = ∑ t ∈ Finset.range T, Real.sqrt 1 * Real.sqrt (A * x t) := by
        rw [Fin.sum_univ_eq_sum_range (fun t => Real.sqrt (A * x t))]; simp
    _ ≤ Real.sqrt (∑ t ∈ Finset.range T, (1 : ℝ)) *
          Real.sqrt (∑ t ∈ Finset.range T, (A : ℝ) * x t) :=
        Real.sum_sqrt_mul_sqrt_le _ (fun _ => zero_le_one)
          (fun _ => mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg)
    _ = Real.sqrt ((A : ℝ) * T * ∑ t ∈ Finset.range T, x t) := by
        rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => zero_le_one), ← Finset.mul_sum]
        congr 1; simp; ring
