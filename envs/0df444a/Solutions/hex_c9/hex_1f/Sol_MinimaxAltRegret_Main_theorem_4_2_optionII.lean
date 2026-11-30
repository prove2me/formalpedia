-- Prove2me | solution 1 for MinimaxAltRegret.Main.theorem_4_2_optionII
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:22:17.506238+00:00
-- url     : https://prove2.me/submissions/862a7f03-677d-41f3-932a-1e4c73cba2d6

import Theorems.hex_24.hex_27.Thm_MinimaxAltRegret_Main_sampledRun_expectation
import Theorems.hex_93.hex_7e.Thm_MinimaxAltRegret_Main_continuous_density_regret_bound
import Theorems.hex_0a.hex_e1.Thm_MinimaxAltRegret_Main_continuous_eq20_bounds

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace MinimaxAltRegret.Main.DOpt

theorem sum_rewrite {d : ℕ} (T : ℕ) (F : ℕ → Point d → ℝ) (xs : ℕ → Point d) (u : Point d) :
    ∑ t ∈ Finset.range T, (F t (xs t) + F t (xs (t+1)) - 2 * F t u) =
      ∑ t ∈ Finset.range (T+1), (continuousPrevious T F t (xs t) + continuousPadded T F t (xs t))
        - 2 * ∑ t ∈ Finset.range T, F t u := by
  have hpad : ∀ t ∈ Finset.range T, continuousPadded T F t = F t := by
    intro t ht; simp [continuousPadded, Finset.mem_range.mp ht]
  rw [Finset.sum_add_distrib, Finset.sum_range_succ' (fun t => continuousPrevious T F t (xs t)),
    Finset.sum_range_succ (fun t => continuousPadded T F t (xs t))]
  simp only [continuousPrevious, continuousPadded, lt_irrefl, if_false, Pi.zero_apply, add_zero]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  have := Finset.mem_range.mp ht
  simp [this]
  ring

end MinimaxAltRegret.Main.DOpt

open MinimaxAltRegret.Main MinimaxAltRegret.Main.DOpt in
theorem solution :
  ∀ (d T : ℕ), 0 < d → 0 < T → ∀ X : Set (Point d), convexBody X →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (f : ℕ → Ω → Point d → ℝ) (x : ℕ → Ω → X),
      SampledRun μ X T f x →
      Integrable (fun ω => alternatingRegret X T (fun s => f s ω)
        (fun s => (x s ω).val)) μ ∧
      continuousUpperBounds d T (∫ ω, alternatingRegret X T (fun s => f s ω)
        (fun s => (x s ω).val) ∂μ) := by
  intro d T hd hT X hX Ω _ μ _ f x run
  obtain ⟨y0, hy0⟩ := hX.2.2
  have hy0X : y0 ∈ X := interior_subset hy0
  have hXne : X.Nonempty := ⟨y0, hy0X⟩
  set R : Ω → ℝ := fun ω => alternatingRegret X T (fun s => f s ω) (fun s => (x s ω).val)
    with hRdef
  let H : ℕ → Ω → Point d → ℝ := fun t ω y =>
    continuousPrevious T (fun s => f s ω) t y + continuousPadded T (fun s => f s ω) t y
  have hpadm : ∀ t ≤ T, ∀ y,
      Measurable[run.before t] (fun ω => continuousPadded T (fun s => f s ω) t y) := by
    intro t ht y
    by_cases h : t < T
    · simp only [continuousPadded, h, if_true]
      exact (measurable_pi_apply y).comp (run.committed t h)
    · simp only [continuousPadded, h, if_false, Pi.zero_apply]; exact measurable_const
  have hHmeas : ∀ t ≤ T, ∀ y, Measurable[run.before t] (fun ω => H t ω y) := by
    intro t ht y
    refine Measurable.add ?_ (hpadm t ht y)
    cases t with
    | zero => simp only [continuousPrevious, Pi.zero_apply]; exact measurable_const
    | succ k =>
      have hk : k < T := by omega
      simp only [continuousPrevious, continuousPadded, hk, if_true]
      exact (measurable_pi_apply y).comp (run.past_losses (k+1) ht k (by omega))
  have hpadc : ∀ t ω, ContinuousOn (continuousPadded T (fun s => f s ω) t) (interior X) := by
    intro t ω
    by_cases h : t < T
    · simpa [continuousPadded, h] using ((run.losses ω) t h).1.continuousOn_interior
    · simp only [continuousPadded, h, if_false]; exact continuousOn_const
  have hHcont : ∀ t ω, ContinuousOn (H t ω) (interior X) := by
    intro t ω
    refine ContinuousOn.add ?_ (hpadc t ω)
    cases t with
    | zero => simp only [continuousPrevious]; exact continuousOn_const
    | succ k => exact hpadc k ω
  have hpadb : ∀ t ω, ∀ y ∈ X, |continuousPadded T (fun s => f s ω) t y| ≤ 1 := by
    intro t ω y hy
    by_cases h : t < T
    · simpa [continuousPadded, h, abs_le] using ((run.losses ω) t h).2 y hy
    · simp [continuousPadded, h]
  have hHbd : ∀ t ω, ∀ y ∈ X, |H t ω y| ≤ 2 := by
    intro t ω y hy
    have h2 : |continuousPrevious T (fun s => f s ω) t y| ≤ 1 := by
      cases t with
      | zero => simp [continuousPrevious]
      | succ k => exact hpadb k ω y hy
    calc |H t ω y| ≤ _ := abs_add_le _ _
      _ ≤ 2 := by linarith [hpadb t ω y hy]
  have key : ∀ t ∈ Finset.range (T+1), _ := fun t ht =>
    sampledRun_expectation hd hT hX run t (by simp at ht; omega) (H t)
      (hHmeas t (by simp at ht; omega)) (hHcont t) 2 (hHbd t)
  set A : Ω → ℝ := fun ω => ∑ t ∈ Finset.range (T+1), H t ω (x t ω).val with hAdef
  set D : Ω → ℝ := fun ω => ∑ t ∈ Finset.range (T+1),
    ∫ y, continuousDensity X T (fun s => f s ω) t y * H t ω y ∂bodyMeasure X with hDdef
  have hA : Integrable A μ := integrable_finsetSum _ (fun t ht => (key t ht).1)
  have hD : Integrable D μ := integrable_finsetSum _ (fun t ht => (key t ht).2.1)
  have hAD : ∫ ω, A ω ∂μ = ∫ ω, D ω ∂μ := by
    rw [hAdef, hDdef, integral_finsetSum _ (fun t ht => (key t ht).1),
      integral_finsetSum _ (fun t ht => (key t ht).2.1)]
    exact Finset.sum_congr rfl (fun t ht => (key t ht).2.2)
  -- pathwise bounds
  have hterm : ∀ ω u, u ∈ X → ∀ t ∈ Finset.range T,
      -4 ≤ f t ω (x t ω).val + f t ω (x (t+1) ω).val - 2 * f t ω u ∧
      f t ω (x t ω).val + f t ω (x (t+1) ω).val - 2 * f t ω u ≤ 4 := by
    intro ω u hu t ht
    have htT := Finset.mem_range.mp ht
    have h1 := ((run.losses ω) t htT).2 _ (x t ω).2
    have h2 := ((run.losses ω) t htT).2 _ (x (t+1) ω).2
    have h3 := ((run.losses ω) t htT).2 u hu
    simp only [Set.mem_Icc] at h1 h2 h3
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  have hbdd : ∀ ω, BddAbove ((fun u => ∑ t ∈ Finset.range T, (f t ω (x t ω).val +
      f t ω (x (t+1) ω).val - 2 * f t ω u)) '' X) := by
    intro ω
    refine ⟨4 * T, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    calc _ ≤ ∑ t ∈ Finset.range T, (4:ℝ) := Finset.sum_le_sum fun t ht => (hterm ω u hu t ht).2
      _ = 4 * T := by simp [mul_comm]
  have hupper : ∀ ω, R ω ≤ 4 * T := by
    intro ω
    refine csSup_le (hXne.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    calc _ ≤ ∑ t ∈ Finset.range T, (4:ℝ) := Finset.sum_le_sum fun t ht => (hterm ω u hu t ht).2
      _ = 4 * T := by simp [mul_comm]
  have hlower : ∀ ω, -(4 * T) ≤ R ω := by
    intro ω
    refine le_trans ?_ (le_csSup (hbdd ω) ⟨y0, hy0X, rfl⟩)
    calc -(4 * (T:ℝ)) = ∑ t ∈ Finset.range T, (-4:ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun t ht => (hterm ω y0 hy0X t ht).1
  have hpath : ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ ω,
      R ω ≤ A ω - D ω + (4*(T:ℝ)*δ + 10*(d:ℝ)*Real.log (1/δ)) := by
    intro δ hδ hδ1 ω
    refine csSup_le (hXne.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    have hb := continuous_density_regret_bound d T hd hT X hX (fun s => f s ω) (run.losses ω)
      u hu δ hδ hδ1
    have hrw := sum_rewrite T (fun s => f s ω) (fun s => (x s ω).val) u
    beta_reduce
    rw [hrw]
    simp only [hAdef, hDdef, H]
    linarith
  have hRint : Integrable R μ := by
    refine Integrable.of_bound run.regret_measurable (4 * T) (Filter.Eventually.of_forall ?_)
    intro ω
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨hlower ω, hupper ω⟩
  refine ⟨hRint, continuous_eq20_bounds d T hd hT _ ?_ ?_⟩
  · calc ∫ ω, R ω ∂μ ≤ ∫ _ω, (4 * (T:ℝ)) ∂μ := integral_mono hRint (integrable_const _) hupper
      _ = 4 * T := by simp
  · intro δ hδ hδ1
    calc ∫ ω, R ω ∂μ ≤ ∫ ω, (A ω - D ω + (4*(T:ℝ)*δ + 10*(d:ℝ)*Real.log (1/δ))) ∂μ :=
          integral_mono hRint ((hA.sub hD).add (integrable_const _)) (hpath δ hδ hδ1)
      _ = 4*(T:ℝ)*δ + 10*(d:ℝ)*Real.log (1/δ) := by
          have hAD' : Integrable (fun ω => A ω - D ω) μ := hA.sub hD
          rw [integral_add hAD' (integrable_const _), integral_sub hA hD, hAD]
          simp
