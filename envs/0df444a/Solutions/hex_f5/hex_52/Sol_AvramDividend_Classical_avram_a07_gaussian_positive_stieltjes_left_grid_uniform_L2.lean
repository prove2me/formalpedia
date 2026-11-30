-- Prove2me | solution 1 for AvramDividend.Classical.avram_a07_gaussian_positive_stieltjes_left_grid_uniform_L2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T09:11:34.396972+00:00
-- url     : https://prove2.me/submissions/764bc984-209c-4cc4-80f9-9ca04d9959da

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Theorems.hex_d1.hex_d4.Thm_AvramDividend_Classical_avram_wave3_04_postPaymentReserve_stronglyAdapted_rightCont
import Theorems.hex_ab.hex_5f.Thm_AvramDividend_Classical_avram_wave5_03a_actual_rightCont_stopped_gaussian_bounded_weighted_true_increment_MemLp_two
import Theorems.hex_78.hex_e1.Thm_AvramDividend_Classical_avram_wave7_05_original_gaussian_finite_predictable_grid_exact_L2_isometry
import Theorems.hex_ee.hex_48.Thm_AvramDividend_Classical_avram_wave6_03_original_rightCont_gaussian_deterministic_increment_condExp_variance
import Theorems.hex_3c.hex_76.Thm_AvramDividend_Classical_avram_wave6_03_original_rightCont_stopped_gaussian_exact_variance
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy

open MeasureTheory Set
open scoped NNReal ENNReal
open AvramDividend.Classical
open Filter
open scoped Topology

open ProbabilityTheory

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (hν : X.ν = 0)
    (q : ℝ) (v : ℝ → ℝ) (a b l u : ℝ) (hal : a < l) (hub : u < b)
    (hv : ContDiffOn ℝ 2 v (Ioo a b))
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (ρ : Ω → ℝ≥0) (T : ℝ≥0)
    (hStop : IsStoppingTime 𝓕.rightCont (fun ω => (ρ ω : WithTop ℝ≥0)))
    (hBound : ∀ ω, ρ ω ≤ T)
    (hInitial : ∀ ω, x - rightLimit D 0 ω ∈ Icc l u)
    (hActive : ∀ ω t, 0 < t → t < ρ ω →
      riskProcess X x D t ω ∈ Icc l u ∧
      (riskProcess X x D t ω - (rightLimit D t ω - D t ω)) ∈ Icc l u)
    (hTerminal : ∀ᵐ ω ∂P, 0 < ρ ω → riskProcess X x D (ρ ω) ω ∈ Icc l u) :
  let pre : ℝ≥0 → Ω → ℝ := riskProcess X x D
  let jump : ℝ≥0 → Ω → ℝ := fun t ω => rightLimit D t ω - D t ω
  let post : ℝ≥0 → Ω → ℝ := fun t ω => pre t ω - jump t ω
  let toll : Ω → ℝ → ℝ := fun ω s =>
    if jump s.toNNReal ω = 0 then deriv v (pre s.toNNReal ω)
    else (v (pre s.toNNReal ω) - v (post s.toNNReal ω)) / jump s.toNNReal ω
  let paid : Ω → ℝ → ℝ := fun ω s => Real.exp (-(q * s)) * toll ω s
  let finish : Ω → ℝ := fun ω =>
    if ρ ω = 0 then post (ρ ω) ω else pre (ρ ω) ω
  let driftTerm : Ω → ℝ → ℝ := fun ω s =>
    Real.exp (-(q * s)) * (X.generator v (pre s.toNNReal ω) - q * v (pre s.toNNReal ω))
  let clamp : ℝ → ℝ := fun y => max l (min u y)
  let R : ℝ≥0 → Ω → ℝ := fun t ω => X.X t ω - (t : ℝ) * X.c
  let step : ℕ → ℝ≥0 := fun j => T / ((j + 1 : ℕ) : ℝ≥0)
  let left : ℕ → ℕ → ℝ≥0 := fun j i => (i : ℝ≥0) * step j
  let weight : ℕ → ℕ → Ω → ℝ := fun j i ω =>
    if ρ ω ≤ left j i then 0 else
      Real.exp (-(q * (left j i : ℝ))) * deriv v (clamp (post (left j i) ω))
  let S : ℕ → Ω → ℝ := fun j ω => ∑ i ∈ Finset.range (j + 1),
    weight j i ω * (R (left j i + step j) ω - R (left j i) ω)
  let residual : Ω → ℝ := fun ω =>
    (Real.exp (-(q * (ρ ω : ℝ))) * v (finish ω) +
      (∫ s in Ioo (0 : ℝ) (ρ ω : ℝ), paid ω s ∂(dividendMeasure D ω))) -
        v (post 0 ω) - (∫ s in Ico (0 : ℝ) (ρ ω : ℝ), driftTerm ω s)
  ∃ K : ℝ, 0 ≤ K ∧ ∀ j, MemLp (S j) 2 P ∧
    Integrable (fun ω => (S j ω)^2) P ∧ (∫ ω, (S j ω)^2 ∂P) ≤ K := by 
  classical
  intro pre jump post toll paid finish driftTerm clamp R step left weight S residual
  letI : IsProbabilityMeasure P := X.isProbability
  obtain ⟨ω₀, hω₀⟩ := nonempty_of_measure_ne_zero
    (μ := P) (s := Set.univ) (by simp)
  have hlu : l ≤ u := (hInitial ω₀).1.trans (hInitial ω₀).2
  have hband : Icc l u ⊆ Ioo a b :=
    fun y hy => ⟨hal.trans_le hy.1, hy.2.trans_lt hub⟩
  have hclamp (y : ℝ) : clamp y ∈ Icc l u :=
    ⟨le_max_left _ _, max_le hlu (min_le_left _ _)⟩
  have hc₁ := hv.continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num)
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc₁.mono hband)
  let B := Real.exp (|q| * (T : ℝ)) * max K 0
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hv₁ : Continuous (fun y : ℝ => deriv v (clamp y)) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    exact (hc₁.continuousAt (isOpen_Ioo.mem_nhds (hband (hclamp y)))).comp
      ((continuous_const.max (continuous_const.min continuous_id)).continuousAt)
  have hpost (t : ℝ≥0) : Measurable[𝓕.rightCont t] (post t) := by
    convert (avram_wave3_04_postPaymentReserve_stronglyAdapted_rightCont X x D hD t).measurable using 1
    funext ω
    dsimp [post, pre, jump, riskProcess]
    ring
  have hAdapt (j i : ℕ) : Measurable[𝓕.rightCont (left j i)] (weight j i) := by
    have hmask : MeasurableSet[𝓕.rightCont (left j i)]
        {ω | ρ ω ≤ left j i} := by
      convert hStop (left j i) using 1
      ext ω
      exact (WithTop.coe_le_coe (α := ℝ≥0)).symm
    exact Measurable.ite hmask measurable_const
      (measurable_const.mul (hv₁.measurable.comp (hpost _)))
  have hWeight (j i : ℕ) (ω : Ω) : |weight j i ω| ≤ B := by
    by_cases hh : ρ ω ≤ left j i
    · simpa [weight, hh] using hB
    · have ht : (left j i : ℝ) ≤ (T : ℝ) :=
        NNReal.coe_le_coe.mpr ((lt_of_not_ge hh).le.trans (hBound ω))
      have he : Real.exp (-(q * (left j i : ℝ))) ≤ Real.exp (|q| * (T : ℝ)) := by
        apply Real.exp_le_exp.mpr
        calc
          -(q * (left j i : ℝ)) = (-q) * (left j i : ℝ) := by ring
          _ ≤ |q| * (left j i : ℝ) := mul_le_mul_of_nonneg_right
            (neg_le_abs q) (NNReal.coe_nonneg _)
          _ ≤ _ := mul_le_mul_of_nonneg_left ht (abs_nonneg _)
      have hder : |deriv v (clamp (post (left j i) ω))| ≤ max K 0 :=
        (by simpa [Real.norm_eq_abs] using hK _ (hclamp (post (left j i) ω)) :
          |deriv v (clamp (post (left j i) ω))| ≤ K).trans (le_max_left _ _)
      rw [show weight j i ω = Real.exp (-(q * (left j i : ℝ))) *
        deriv v (clamp (post (left j i) ω)) by simp [weight, hh]]
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul he hder (abs_nonneg _) (Real.exp_pos _).le
  refine ⟨B ^ 2 * (T : ℝ) * X.σ ^ 2, by positivity, ?_⟩
  intro j
  let s : ℕ → ℝ≥0 := left j
  let t : ℕ → ℝ≥0 := fun i => s i + step j
  have hst (i : ℕ) : s i ≤ t i := le_add_right (le_refl _)
  have hdiff (i : ℕ) : t i - s i = step j := by simp [t]
  have hnext (i : ℕ) : t i = s (i+1) := by
    dsimp [t, s, left]
    push_cast
    ring
  have hmono : Monotone s := by
    intro i k hik
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hik) (show 0 ≤ step j from zero_le)
  have hSep (i : ℕ) (_ : i ∈ Finset.range (j+1)) (k : ℕ) (_ : k ∈ Finset.range (j+1))
      (hik : i ≠ k) : t i ≤ s k ∨ t k ≤ s i := by
    rcases lt_or_gt_of_ne hik with h | h
    · exact Or.inl ((hnext i).le.trans (hmono (Nat.succ_le_of_lt h)))
    · exact Or.inr ((hnext k).le.trans (hmono (Nat.succ_le_of_lt h)))
  have hStopConst (i : ℕ) :
      IsStoppingTime 𝓕.rightCont (fun _ : Ω => (s i : WithTop ℝ≥0)) := by
    intro r
    by_cases h : s i ≤ r <;> simp [h]
  have hStrong (i : ℕ) : StronglyMeasurable (weight j i) :=
    ((hAdapt j i).mono (𝓕.rightCont.le _) le_rfl).stronglyMeasurable
  let Z : ℕ → Ω → ℝ := fun i ω =>
    X.X (t i) ω - X.X (s i) ω - ((t i - s i) : ℝ) * X.c
  let F : ℕ → Ω → ℝ := fun i ω => weight j i ω * Z i ω
  have hLp (i : ℕ) : MemLp (F i) 2 P := by
    have hh := avram_wave5_03a_actual_rightCont_stopped_gaussian_bounded_weighted_true_increment_MemLp_two
      X hν (fun _ : Ω => s i) (hStopConst i) (s i) (fun _ => le_rfl)
      (step j) (weight j i) (hStrong i) B hB (hWeight j i)
    simpa [F, Z, hdiff, t] using hh
  have hIso := avram_wave7_05_original_gaussian_finite_predictable_grid_exact_L2_isometry
    X hν (Finset.range (j+1)) s t (weight j)
    (fun i _ => hst i) hSep (fun i _ => hAdapt j i)
    (fun i _ k _ hik => (hAdapt j i).mono (𝓕.rightCont.mono ((hst i).trans hik)) le_rfl)
    (fun i _ => hLp i)
  have hS : S j = fun ω => ∑ i ∈ Finset.range (j+1), F i ω := by
    funext ω
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [S, F, Z, R, t, s]
    ring
  have hcell (i : ℕ) : (∫ ω, (F i ω)^2 ∂P) ≤
      B ^ 2 * ((step j : ℝ) * X.σ ^ 2) := by
    have hZ : Integrable (fun ω => Z i ω ^ 2) P :=
      (avram_wave6_03_original_rightCont_gaussian_deterministic_increment_condExp_variance
        X hν (s i) (t i) (hst i)).1
    have hVar := avram_wave6_03_original_rightCont_stopped_gaussian_exact_variance
      X hν (fun _ : Ω => s i) (hStopConst i) (s i) (fun _ => le_rfl) (step j)
    have heq : (∫ ω, Z i ω ^ 2 ∂P) = (step j : ℝ) * X.σ ^ 2 := by
      simpa [Z, hdiff, t] using hVar
    calc
      _ ≤ ∫ ω, B ^ 2 * (Z i ω)^2 ∂P :=
        integral_mono (hLp i).integrable_sq (hZ.const_mul _) (fun ω => by
          have hw := hWeight j i ω
          have hw2 : (weight j i ω)^2 ≤ B^2 := by
            have hprod := mul_nonneg (sub_nonneg.mpr (abs_le.mp hw).2)
              (show 0 ≤ B + weight j i ω by linarith [(abs_le.mp hw).1])
            nlinarith
          dsimp [F]
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right hw2 (sq_nonneg _))
      _ = _ := by rw [integral_const_mul, heq]
  rw [hS]
  refine ⟨hIso.1, hIso.2.1, ?_⟩
  rw [hIso.2.2]
  calc
    _ ≤ ∑ i ∈ Finset.range (j+1), B^2 * ((step j : ℝ)*X.σ^2) :=
      Finset.sum_le_sum (fun i _ => hcell i)
    _ = B^2 * (T : ℝ) * X.σ^2 := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hn : (j : ℝ) + 1 ≠ 0 := by positivity
      simp only [step, NNReal.coe_div, NNReal.coe_natCast, Nat.cast_add, Nat.cast_one]
      norm_num [NNReal.coe_natCast] at *
      field_simp [hn]
      <;> ring
