-- Prove2me | solution 1 for RobustTrust.rr_optimal
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:42:57.365908+00:00
-- url     : https://prove2.me/submissions/52ccd273-13bc-4e1a-a5e2-75582c0bad1e

import Mathlib
import Definitions.hex_1d.hex_08.Def_RobustTrust_Rationalizable
open MeasureTheory ProbabilityTheory Set

open RobustTrust

open scoped ProbabilityTheory

variable {Ω : Type} [Fintype Ω]

private theorem coord (w : Ω) (s : Belief Ω) : |s.1 w| ≤ 1 := by
  rw [abs_of_nonneg (s.2.1 w), ← s.2.2]
  exact Finset.single_le_sum (f := s.1) (fun j _ => s.2.1 j) (Finset.mem_univ _)

private theorem coordMeas (w : Ω) : Measurable (fun s : Belief Ω => s.1 w) :=
  ((continuous_apply w).comp continuous_subtype_val).measurable

private theorem bInt {X : Type} [MeasurableSpace X] {f : X → ℝ} (hf : Measurable f)
    {C : ℝ} (hc : ∀ x, |f x| ≤ C) (μ : Measure X) [IsFiniteMeasure μ] : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall fun x => by simpa using hc x)

private theorem weighted {X : Type} [MeasurableSpace X] {f : X → ℝ} (hf : Measurable f)
    (hn : ∀ x, 0 ≤ f x) (μ : Measure X) (g : X → ℝ) :
    ∫ x, g x ∂μ.withDensity (fun x => ENNReal.ofReal (f x)) = ∫ x, f x * g x ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp [ENNReal.toReal_ofReal, hn]

private theorem finiteLaw (τ : Measure (Belief Ω)) [IsProbabilityMeasure τ]
    (a : ℝ) (β : ReportStrat Ω) : IsFiniteMeasure (msgLaw τ a β) := by
  haveI : IsMarkovKernel β.1 := β.2
  haveI := Measure.smul_finite τ (ENNReal.ofReal_ne_top (r := a))
  haveI := Measure.smul_finite (β.1 ∘ₘ τ) (ENNReal.ofReal_ne_top (r := 1-a))
  change IsFiniteMeasure (ENNReal.ofReal a • τ + ENNReal.ofReal (1-a) • (β.1 ∘ₘ τ))
  infer_instance

private theorem posteriorTest (τ : Measure (Belief Ω)) [IsProbabilityMeasure τ]
    (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (β : ReportStrat Ω) (p : Belief Ω → Belief Ω)
    (hp : IsPosterior τ a β p) (w : Ω) (g : Belief Ω → ℝ) (hg : Measurable g)
    {C : ℝ} (hb : ∀ x, |g x| ≤ C) :
    (∫ m, (p m).1 w * g m ∂(msgLaw τ a β)) = a * (∫ s, s.1 w * g s ∂τ) +
      (1-a) * (∫ s, s.1 w * (∫ m, g m ∂(β.1 s)) ∂τ) := by
  haveI : IsMarkovKernel β.1 := β.2
  let q := msgLaw τ a β
  haveI : IsFiniteMeasure q := finiteLaw τ a β
  let ν := τ.withDensity (fun s => ENNReal.ofReal (s.1 w))
  let ρ := q.withDensity (fun m => ENNReal.ofReal ((p m).1 w))
  haveI : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal (bInt (coordMeas w) (coord w) τ).2
  haveI : IsFiniteMeasure ρ := isFiniteMeasure_withDensity_ofReal
    (bInt ((coordMeas w).comp hp.1) (fun m => coord w (p m)) q).2
  haveI := Measure.smul_finite ν (ENNReal.ofReal_ne_top (r := a))
  haveI := Measure.smul_finite (β.1 ∘ₘ ν) (ENNReal.ofReal_ne_top (r := 1-a))
  let M := ENNReal.ofReal a • ν + ENNReal.ofReal (1-a) • (β.1 ∘ₘ ν)
  haveI : IsFiniteMeasure M := by unfold M; infer_instance
  have hi (f : Belief Ω → ℝ) (hf : Measurable f) {c : ℝ} (hc : ∀ x, |f x| ≤ c) :
      (∫ m, f m ∂M) = a * (∫ s, s.1 w * f s ∂τ) +
      (1-a) * (∫ s, s.1 w * (∫ m, f m ∂(β.1 s)) ∂τ) := by
    have he : (∫ m, f m ∂(β.1 ∘ₘ ν)) = (∫ s, ∫ m, f m ∂(β.1 s) ∂ν) :=
      Kernel.integral_comp (η := β.1) (κ := Kernel.const Unit ν) (a := ()) (f := f)
        (bInt hf hc (β.1 ∘ₘ ν))
    unfold M
    rw [integral_add_measure (bInt hf hc _) (bInt hf hc _), integral_smul_measure,
      integral_smul_measure, ENNReal.toReal_ofReal ha.1, ENNReal.toReal_ofReal (sub_nonneg.mpr ha.2),
      he, smul_eq_mul, smul_eq_mul]
    unfold ν
    rw [weighted (coordMeas w) (fun s => s.2.1 w), weighted (coordMeas w) (fun s => s.2.1 w)]
  have hρ (f : Belief Ω → ℝ) : (∫ m, f m ∂ρ) = (∫ m, (p m).1 w * f m ∂q) :=
    weighted ((coordMeas w).comp hp.1) (fun m => (p m).2.1 w) q f
  have eq : ρ = M := by
    ext S hS
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top ρ S) (measure_ne_top M S)).mp
    change ρ.real S = M.real S
    rw [← integral_indicator_one hS, ← integral_indicator_one hS, hρ,
      hi (S.indicator (1 : Belief Ω → ℝ)) (measurable_const.indicator hS)
        (c := 1) (by intro x; simp [indicator]; split <;> norm_num)]
    have hsplit (u : Belief Ω → ℝ) (s : Belief Ω) : u s * S.indicator (1 : Belief Ω → ℝ) s =
        S.indicator u s := by simp [indicator]
    simp_rw [hsplit (fun m => (p m).1 w), hsplit (fun s => s.1 w), integral_indicator_one hS]
    rw [integral_indicator hS, integral_indicator hS]
    exact hp.2 w S hS
  rw [← hi g hg hb, ← eq]
  exact (hρ g).symm

private theorem probBound {T : Type} [MeasurableSpace T] (μ : Measure T)
    [IsProbabilityMeasure μ] (f : T → ℝ) {C : ℝ} (h : ∀ t, |f t| ≤ C) :
    |∫ t, f t ∂μ| ≤ C := by
  have h' : ∀ᵐ t ∂μ, ‖f t‖ ≤ C := Filter.Eventually.of_forall fun t => by simpa using h t
  simpa using norm_integral_le_of_norm_le_const h'

private theorem profileBound (D : DecisionProblem Ω) (hD : D.IsAdmissible) :
    ∃ C : ℝ, ∀ (σ : AgentStrat D) (w : Ω) (m : Belief Ω), |stratProfile D σ m w| ≤ C := by
  let F (ω : Ω) := ∫ θ, ⨆ a, |D.u a ω θ| ∂(D.f ω)
  obtain ⟨C, hc⟩ := (Set.finite_range F).bddAbove
  refine ⟨C, fun σ w m => ?_⟩
  let p := privAt D σ m
  haveI : IsMarkovKernel p.1 := p.2
  change |payoffProfile D p w| ≤ C
  apply le_trans _ (hc (Set.mem_range_self w))
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (hD.2.2.2.2 w)
  apply Filter.Eventually.of_forall
  intro θ
  rw [Real.norm_eq_abs]
  apply probBound
  intro a
  exact le_ciSup (isCompact_range (hD.2.2.2.1 w θ).abs).bddAbove a

private theorem profileMeas (D : DecisionProblem Ω) (hD : D.IsAdmissible) (σ : AgentStrat D) (w : Ω) :
    Measurable (fun m => stratProfile D σ m w) := by
  haveI : IsMarkovKernel σ.1 := σ.2
  haveI : IsProbabilityMeasure (D.f w) := hD.2.1 w
  have hf : Measurable (fun z : (Belief Ω × D.Θ) × D.A => D.u z.2 w z.1.2) :=
    (hD.2.2.1 w).comp (measurable_snd.prodMk measurable_fst.snd)
  have hh := hf.stronglyMeasurable.integral_kernel_prod_right' (κ := σ.1)
  exact (hh.integral_prod_right' (ν := D.f w)).measurable

private theorem prodBound {x y C : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ C) : |x*y| ≤ C := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans hy

private theorem posteriorPay (D : DecisionProblem Ω) (hD : D.IsAdmissible)
    (τ : Measure (Belief Ω)) [IsProbabilityMeasure τ] (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1)
    (β : ReportStrat Ω) (p : Belief Ω → Belief Ω) (hp : IsPosterior τ a β p)
    (σ : AgentStrat D) :
    payoffV D τ a β σ = ∫ m, dot (p m).1 (stratProfile D σ m) ∂(msgLaw τ a β) := by
  haveI : IsMarkovKernel β.1 := β.2
  haveI := finiteLaw τ a β
  obtain ⟨C, hc⟩ := profileBound D hD
  let v (w) (m) := stratProfile D σ m w
  have hm (w) : Measurable (v w) := profileMeas D hD σ w
  have hi (w) : Integrable (fun m => (p m).1 w * v w m) (msgLaw τ a β) :=
    bInt (((coordMeas w).comp hp.1).mul (hm w))
      (fun m => prodBound (coord w (p m)) (hc σ w m)) _
  have ht (w) : Integrable (fun m => m.1 w * v w m) τ :=
    bInt ((coordMeas w).mul (hm w)) (fun m => prodBound (coord w m) (hc σ w m)) _
  have hb (s : Belief Ω) (w) : Integrable (fun m => s.1 w * v w m) (β.1 s) :=
    (bInt (hm w) (hc σ w) (β.1 s)).const_mul _
  have hb' (w) : Integrable (fun s => s.1 w * (∫ m, v w m ∂(β.1 s))) τ :=
    bInt ((coordMeas w).mul ((hm w).stronglyMeasurable.integral_kernel (κ := β.1)).measurable)
      (fun s => prodBound (coord w s) (probBound _ _ (hc σ w))) _
  have he (s : Belief Ω) : (∫ m, dot s.1 (stratProfile D σ m) ∂(β.1 s)) =
      ∑ w, s.1 w * (∫ m, v w m ∂(β.1 s)) := by
    unfold dot
    rw [integral_finsetSum _ (fun w _ => hb s w)]
    simp only [integral_const_mul]
  unfold payoffV
  simp_rw [he]
  unfold dot
  rw [integral_finsetSum _ (fun w _ => ht w), integral_finsetSum _ (fun w _ => hb' w),
    integral_finsetSum _ (fun w _ => hi w), Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun w _ => (posteriorTest τ a ha β p hp w (v w) (hm w) (hc σ w)).symm

theorem solution {Ω : Type} [Fintype Ω] (D : DecisionProblem Ω) (hD : D.IsAdmissible) (μ₀ : Belief Ω) (τ : Measure (Belief Ω))
    (hτ : IsAdviserInfo μ₀ τ) (α : ℝ) (hα : α ∈ Icc (0 : ℝ) 1) (σs : AgentStrat D) (βs : ReportStrat Ω)
    (p : Belief Ω → Belief Ω)
    (hβM : ∀ s ∈ adviserSupport τ, βs.1 s (adviserSupport τ)ᶜ = 0)
    (hadv : IsAdversarial D τ α σs βs) (hp : IsPosterior τ α βs p)
    (hbo : ∀ᵐ m ∂(msgLaw τ α βs), m ∈ adviserSupport τ → IsBayesOptimal D (p m) (privAt D σs m)) :
    IsOptimal D τ α σs ∧ ∀ (σ : AgentStrat D) (β : ReportStrat Ω),
      payoffV D τ α βs σ ≤ payoffV D τ α βs σs ∧ payoffV D τ α βs σs ≤ payoffV D τ α β σs := by
  haveI := hτ.1
  haveI : IsMarkovKernel βs.1 := βs.2
  haveI := finiteLaw τ α βs
  haveI : Nonempty (ReportStrat Ω) := ⟨βs⟩
  have hs : ∀ᵐ m ∂(msgLaw τ α βs), m ∈ adviserSupport τ := by
    have ht : ∀ᵐ s ∂τ, s ∈ adviserSupport τ := Measure.support_mem_ae
    apply ae_add_measure_iff.mpr
    refine ⟨Measure.ae_smul_measure ht _, Measure.ae_smul_measure ?_ _⟩
    apply Measure.ae_comp_of_ae_ae (κ := βs.1) (μ := τ)
    · exact Measure.isClosed_support.measurableSet
    · filter_upwards [ht] with s hs using hβM s hs
  obtain ⟨C, hc⟩ := profileBound D hD
  have hd (σ : AgentStrat D) (s m : Belief Ω) : |dot s.1 (stratProfile D σ m)| ≤ C := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ w, s.1 w * C := by
        apply Finset.sum_le_sum
        intro w _
        rw [abs_mul, abs_of_nonneg (s.2.1 w)]
        exact mul_le_mul_of_nonneg_left (hc σ w m) (s.2.1 w)
      _ = C := by rw [← Finset.sum_mul, s.2.2, one_mul]
  have hi (σ) : Integrable (fun m => dot (p m).1 (stratProfile D σ m)) (msgLaw τ α βs) := by
    apply bInt _ (fun m => hd σ (p m) m)
    exact Finset.measurable_fun_sum _ (fun w _ =>
      ((coordMeas w).comp hp.1).mul (profileMeas D hD σ w))
  have saddle (σ) : payoffV D τ α βs σ ≤ payoffV D τ α βs σs := by
    rw [posteriorPay D hD τ α hα βs p hp, posteriorPay D hD τ α hα βs p hp]
    apply integral_mono_ae (hi σ) (hi σs)
    filter_upwards [hs, hbo] with m hm h using h hm (privAt D σ m)
  refine ⟨?_, fun σ β => ⟨saddle σ, hadv β⟩⟩
  intro σ
  refine le_trans ?_ (show payoffV D τ α βs σs ≤ worstCase D τ α σs from le_ciInf hadv)
  refine le_trans ?_ (saddle σ)
  unfold worstCase
  apply ciInf_le
  refine ⟨-C, ?_⟩
  rintro _ ⟨β, rfl⟩
  haveI : IsMarkovKernel β.1 := β.2
  have ha := (abs_le.mp (probBound τ _ (fun s => hd σ s s))).1
  have hb := (abs_le.mp (probBound τ _ (fun s => probBound (β.1 s) _ (hd σ s)))).1
  unfold payoffV
  linarith only [mul_le_mul_of_nonneg_left ha hα.1, mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hα.2)]
