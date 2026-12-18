-- Prove2me | solution 1 for InterferenceDecision.fpp_limit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:31:32.529114+00:00
-- url     : https://prove2.me/submissions/2a01a0ba-f8c7-44ff-bb1d-c212f5908a88

import Mathlib
import Definitions.hex_f1.hex_b6.Def_InterferenceDecision_Basic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal BoundedContinuousFunction

section
open Set
namespace CONVp
open InterferenceDecision

noncomputable abbrev γ : Measure ℝ := gaussianReal 0 1

lemma γ_nsc : NullSingletonClass γ := nullSingletonClass_gaussianReal one_ne_zero

lemma γ_cont : Continuous (cdf γ) := by
  have := γ_nsc
  rw [continuous_iff_continuousAt]; intro x
  have hm : Monotone (cdf γ) := monotone_cdf γ
  rw [hm.continuousAt_iff_leftLim_eq_rightLim]
  have hl : Function.leftLim (cdf γ) x = cdf γ x := by
    have h1 := (cdf γ).measure_singleton x
    rw [measure_cdf, measure_singleton] at h1
    have h2 := hm.leftLim_le (le_refl x)
    have h3 : cdf γ x - Function.leftLim (cdf γ) x ≤ 0 := ENNReal.ofReal_eq_zero.1 h1.symm
    linarith
  have hr : Function.rightLim (cdf γ) x = cdf γ x := by
    apply rightLim_eq_of_tendsto
    exact ((cdf γ).right_continuous x).mono Ioi_subset_Ici_self
  rw [hl, hr]

lemma γ_Ici (x : ℝ) : γ.real (Ici x) = 1 - cdf γ x := by
  have := γ_nsc
  rw [cdf_eq_real, ← measureReal_congr (Ioi_ae_eq_Ici (μ := γ) (a := x)), ← compl_Iic,
    measureReal_compl measurableSet_Iic, probReal_univ]

lemma γ_strictMono : StrictMono (cdf γ) := by
  intro x y hxy
  rw [cdf_eq_real, cdf_eq_real, ← Iic_union_Ioc_eq_Iic hxy.le,
    measureReal_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc]
  have : 0 < γ.real (Ioc x y) := by
    rw [measureReal_def]
    refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
    intro h0
    have := gaussianReal_absolutelyContinuous' 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0) h0
    rw [Real.volume_Ioc] at this
    have : y - x ≤ 0 := ENNReal.ofReal_eq_zero.1 this
    linarith
  linarith

lemma γ_symm (S : Set ℝ) (hS : MeasurableSet S) : γ.real ((fun x => -x) ⁻¹' S) = γ.real S := by
  have h := gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
  rw [neg_zero] at h
  rw [measureReal_def, measureReal_def, ← Measure.map_apply (by fun_prop) hS]
  show ((gaussianReal 0 1).map (fun x => -x) S).toReal = _
  rw [h]

lemma γ_cdf0 : cdf γ 0 = 1 / 2 := by
  have h1 := γ_symm (Iic 0) measurableSet_Iic
  have h2 : (fun x : ℝ => -x) ⁻¹' Iic 0 = Ici 0 := by ext x; simp
  rw [h2, γ_Ici, ← cdf_eq_real] at h1
  linarith

lemma quantile_spec (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    γ.real (Ici (stdNormalUpperQuantile q)) = q := by
  have hex : ∃! x : ℝ, (gaussianReal 0 1).real (Ici x) = q := by
    have hmem : 1 - q ∈ range (cdf γ) := by
      refine mem_range_of_exists_le_of_exists_ge γ_cont ?_ ?_
      · obtain ⟨a, ha⟩ := ((tendsto_cdf_atBot (μ := γ)).eventually
          (gt_mem_nhds (by linarith : (0:ℝ) < 1 - q))).exists
        exact ⟨a, ha.le⟩
      · obtain ⟨a, ha⟩ := ((tendsto_cdf_atTop (μ := γ)).eventually
          (lt_mem_nhds (by linarith : 1 - q < (1:ℝ)))).exists
        exact ⟨a, ha.le⟩
    obtain ⟨x, hx⟩ := hmem
    refine ⟨x, ?_, fun y hy => ?_⟩
    · show γ.real (Ici x) = q
      rw [γ_Ici, hx]; ring
    · have : cdf γ y = cdf γ x := by
        have := γ_Ici y; rw [hx]; change γ.real (Ici y) = q at hy; linarith
      exact γ_strictMono.injective this
  unfold stdNormalUpperQuantile
  rw [dif_pos hex]
  exact hex.exists.choose_spec

lemma quantile_pos (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 2) : 0 < stdNormalUpperQuantile q := by
  have h := quantile_spec q hq0 (by linarith)
  rw [γ_Ici] at h
  by_contra hc
  push Not at hc
  have := γ_strictMono.monotone hc
  rw [γ_cdf0] at this
  linarith

lemma two_sided (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    γ.real {x | stdNormalUpperQuantile q < |x|} = 2 * q := by
  have := γ_nsc
  set c := stdNormalUpperQuantile q with hcdef
  have hc := quantile_pos q hq0 hq1
  have hspec := quantile_spec q hq0 (by linarith)
  have hset : {x : ℝ | c < |x|} = Iio (-c) ∪ Ioi c := by
    ext x; simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]; rw [lt_abs]
    constructor
    · rintro (h | h)
      · right; linarith
      · left; linarith
    · rintro (h | h)
      · right; linarith
      · left; linarith
  have hdisj : Disjoint (Iio (-c)) (Ioi c) := by
    rw [Set.disjoint_left]; intro x h1 h2; simp only [mem_Iio, mem_Ioi] at h1 h2; linarith
  have hIoi : γ.real (Ioi c) = q := by
    rw [measureReal_congr (Ioi_ae_eq_Ici (μ := γ) (a := c))]; exact hspec
  have hIio : γ.real (Iio (-c)) = q := by
    have h1 := γ_symm (Iio (-c)) measurableSet_Iio
    have h2 : (fun x : ℝ => -x) ⁻¹' Iio (-c) = Ioi c := by ext x; simp
    rw [h2, hIoi] at h1; exact h1.symm
  rw [hset, measureReal_union hdisj measurableSet_Ioi, hIio, hIoi]; ring

end CONVp

end

section
open Finset
namespace CONVp
open InterferenceDecision

/-- empirical law of a finite weighted statistic -/
noncomputable def emp {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (f : Ω → ℝ) : Measure ℝ :=
  ∑ ω, ENNReal.ofReal (w ω) • Measure.dirac (f ω)

lemma emp_univ {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (f : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω)
    (hw1 : ∑ ω, w ω = 1) : emp w f Set.univ = 1 := by
  simp only [emp, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ => hw0 ω), hw1, ENNReal.ofReal_one]

lemma emp_isProb {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (f : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω)
    (hw1 : ∑ ω, w ω = 1) : IsProbabilityMeasure (emp w f) := ⟨emp_univ w f hw0 hw1⟩

lemma emp_integral {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (f : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (h : ℝ → E) :
    ∫ x, h x ∂(emp w f) = ∑ ω, w ω • h (f ω) := by
  unfold emp
  rw [integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun ω _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw0 ω)]
  · intro ω _
    refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    exact integrable_dirac (by simp)

lemma emp_charFun {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (f : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω) (t : ℝ) :
    charFun (emp w f) t = ∑ ω, (w ω : ℂ) * Complex.exp (((t * f ω : ℝ) : ℂ) * Complex.I) := by
  rw [charFun_apply_real, emp_integral w f hw0]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Complex.real_smul]; push_cast; ring_nf

/-- a probability measure as an element of `ProbabilityMeasure ℝ` -/
noncomputable def muP (μ : Measure ℝ) [IsProbabilityMeasure μ] : ProbabilityMeasure ℝ :=
  ⟨μ, inferInstance⟩

/-- the empirical probability measures -/
noncomputable def empP {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)] (w : ∀ N, Ω N → ℝ) (f : ∀ N, Ω N → ℝ)
    (hw0 : ∀ N ω, 0 ≤ w N ω) (hw1 : ∀ N, ∑ ω, w N ω = 1) (N : ℕ) : ProbabilityMeasure ℝ :=
  ⟨emp (w N) (f N), emp_isProb _ _ (hw0 N) (hw1 N)⟩

lemma convInLaw_iff {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)] (w : ∀ N, Ω N → ℝ) (f : ∀ N, Ω N → ℝ)
    (hw0 : ∀ N ω, 0 ≤ w N ω) (hw1 : ∀ N, ∑ ω, w N ω = 1) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ConvInLaw w f μ ↔ Tendsto (empP w f hw0 hw1) atTop (𝓝 (muP μ)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  unfold ConvInLaw
  refine forall_congr' fun h => ?_
  have : ∀ N, ∫ x, h x ∂((empP w f hw0 hw1 N : ProbabilityMeasure ℝ) : Measure ℝ) =
      ∑ ω, w N ω * h (f N ω) := by
    intro N
    show ∫ x, h x ∂(emp (w N) (f N)) = _
    rw [emp_integral _ _ (hw0 N)]; simp [smul_eq_mul]
  simp_rw [this]
  rfl

lemma convInLaw_iff_charFun {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)] (w : ∀ N, Ω N → ℝ)
    (f : ∀ N, Ω N → ℝ) (hw0 : ∀ N ω, 0 ≤ w N ω) (hw1 : ∀ N, ∑ ω, w N ω = 1)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ConvInLaw w f μ ↔ ∀ t : ℝ, Tendsto (fun N => ∑ ω, (w N ω : ℂ) *
      Complex.exp (((t * f N ω : ℝ) : ℂ) * Complex.I)) atTop (𝓝 (charFun μ t)) := by
  rw [convInLaw_iff w f hw0 hw1 μ, ProbabilityMeasure.tendsto_iff_tendsto_charFun]
  refine forall_congr' fun t => ?_
  have : ∀ N, charFun ((empP w f hw0 hw1 N : ProbabilityMeasure ℝ) : Measure ℝ) t =
      ∑ ω, (w N ω : ℂ) * Complex.exp (((t * f N ω : ℝ) : ℂ) * Complex.I) := fun N =>
    emp_charFun _ _ (hw0 N) t
  simp_rw [this]
  rfl


lemma probOf_nonneg {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω) (E : Ω → Prop) :
    0 ≤ probOf w E := by
  classical
  unfold probOf
  exact Finset.sum_nonneg fun ω _ => by split_ifs <;> simp [hw0 ω]

lemma probOf_le_add {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω) (E A B : Ω → Prop)
    (h : ∀ ω, E ω → A ω ∨ B ω) : probOf w E ≤ probOf w A + probOf w B := by
  classical
  unfold probOf
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  have := hw0 ω
  by_cases hE : E ω
  · rcases h ω hE with hA | hB
    · by_cases hB : B ω <;> simp [hE, hA, hB] <;> linarith
    · by_cases hA : A ω <;> simp [hE, hA, hB] <;> linarith
  · by_cases hA : A ω <;> by_cases hB : B ω <;> simp [hE, hA, hB] <;> linarith


lemma norm_cexp_sub_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
  have : Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I) =
      Complex.exp ((b : ℂ) * Complex.I) * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; push_cast; ring
  rw [this, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact (Real.norm_exp_I_mul_ofReal_sub_one_le).trans (by simp)

lemma norm_cexp_sub_le_two (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]; norm_num

lemma tendsto_of_close {A B : ℕ → ℂ} {L : ℂ} (hA : Tendsto A atTop (𝓝 L))
    (h : ∀ ε > 0, ∀ᶠ N in atTop, ‖B N - A N‖ < ε) : Tendsto B atTop (𝓝 L) := by
  have h0 : Tendsto (fun N => B N - A N) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [h ε hε] with N hN; simpa [dist_eq_norm] using hN
  simpa using hA.add h0

lemma probOf_eq_sum {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (E : Ω → Prop) [DecidablePred E] :
    probOf w E = ∑ ω, if E ω then w ω else 0 := by
  unfold probOf; congr 1; funext ω; by_cases h : E ω <;> simp [h]

lemma term_bound (w : ℝ) (hw : 0 ≤ w) (a b : ℝ) (B : ℝ) (P : Prop) [Decidable P]
    (hB : 0 ≤ B) (h : ¬ P → |a - b| ≤ B) :
    ‖(w : ℂ) * Complex.exp ((a : ℂ) * Complex.I) - (w : ℂ) * Complex.exp ((b : ℂ) * Complex.I)‖ ≤
      (if P then 2 * w else 0) + w * B := by
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw]
  by_cases hP : P
  · simp only [hP, if_true]
    nlinarith [norm_cexp_sub_le_two a b, mul_nonneg hw hB]
  · simp only [hP, if_false, zero_add]
    exact mul_le_mul_of_nonneg_left ((norm_cexp_sub_le a b).trans (h hP)) hw

lemma sum_exp_diff_le {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω)
    (hw1 : ∑ ω, w ω = 1) (U V : Ω → ℝ) (t η : ℝ) (hη : 0 ≤ η) :
    ‖∑ ω, (w ω : ℂ) * Complex.exp (((t * V ω : ℝ) : ℂ) * Complex.I) -
      ∑ ω, (w ω : ℂ) * Complex.exp (((t * U ω : ℝ) : ℂ) * Complex.I)‖ ≤
      2 * probOf w (fun ω => η < |V ω - U ω|) + |t| * η := by
  classical
  rw [probOf_eq_sum, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ ω, ‖(w ω : ℂ) * Complex.exp (((t * V ω : ℝ) : ℂ) * Complex.I) -
        (w ω : ℂ) * Complex.exp (((t * U ω : ℝ) : ℂ) * Complex.I)‖ := norm_sum_le _ _
    _ ≤ ∑ ω, ((if η < |V ω - U ω| then 2 * w ω else 0) + w ω * (|t| * η)) := by
        refine Finset.sum_le_sum fun ω _ => term_bound _ (hw0 ω) _ _ _ _
          (mul_nonneg (abs_nonneg t) hη) fun hP => ?_
        rw [← mul_sub, abs_mul]
        exact mul_le_mul_of_nonneg_left (not_lt.1 hP) (abs_nonneg t)
    _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun ω _ => ?_
        split_ifs <;> simp

end CONVp

end

section
open Set
namespace CONVp
open InterferenceDecision

lemma emp_real {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (f : Ω → ℝ) (hw0 : ∀ ω, 0 ≤ w ω) (S : Set ℝ)
    (hS : MeasurableSet S) [DecidablePred (· ∈ S)] :
    (emp w f S).toReal = ∑ ω, if f ω ∈ S then w ω else 0 := by
  unfold emp
  rw [Measure.coe_finsetSum, Finset.sum_apply, ENNReal.toReal_sum (fun ω _ => by
    rw [Measure.smul_apply, Measure.dirac_apply' _ hS, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by
      by_cases h : f ω ∈ S <;> simp [h]))]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Measure.smul_apply, Measure.dirac_apply' _ hS, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (hw0 ω)]
  by_cases h : f ω ∈ S <;> simp [h]

end CONVp
end

open InterferenceDecision

theorem solution {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)] (w : ∀ N, Ω N → ℝ) (T : ∀ N, Ω N → ℝ)
    (hw0 : ∀ N ω, 0 ≤ w N ω) (hw1 : ∀ N, ∑ ω, w N ω = 1)
    (hT : ConvInLaw w T (gaussianReal 0 1)) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun N => probOf (w N) (fun ω => stdNormalUpperQuantile (α / 2) < |T N ω|))
      atTop (𝓝 α) := by
  classical
  have hnsc := CONVp.γ_nsc
  set c := stdNormalUpperQuantile (α / 2) with hcdef
  set E : Set ℝ := {x | c < |x|} with hEdef
  have hEo : IsOpen E := isOpen_lt continuous_const continuous_abs
  have hfr : (gaussianReal 0 1) (frontier E) = 0 := by
    refine measure_mono_null ((frontier_lt_subset_eq continuous_const continuous_abs).trans
      (fun x (hx : c = |x|) => ?_)) (measure_union_null (measure_singleton c) (measure_singleton (-c)))
    rcases abs_choice x with h | h
    · left; simp only [Set.mem_singleton_iff]; linarith
    · right; simp only [Set.mem_singleton_iff]; linarith
  have hT' := (CONVp.convInLaw_iff w T hw0 hw1 (gaussianReal 0 1)).1 hT
  have key := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto hT' (E := E)
    (by
      refine ENNReal.coe_eq_zero.1 ?_
      rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
      exact hfr)
  have key2 := NNReal.tendsto_coe.2 key
  have hlim : (((CONVp.muP (gaussianReal 0 1)) E : ℝ≥0) : ℝ) = α := by
    rw [← ENNReal.coe_toReal, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    have := CONVp.two_sided (α / 2) (by linarith) (by linarith)
    rw [measureReal_def] at this
    change ((gaussianReal 0 1) E).toReal = α
    rw [this]; ring
  rw [hlim] at key2
  refine key2.congr fun N => ?_
  rw [← ENNReal.coe_toReal, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  change (CONVp.emp (w N) (T N) E).toReal = _
  rw [CONVp.emp_real _ _ (hw0 N) E hEo.measurableSet, CONVp.probOf_eq_sum]
  rfl
