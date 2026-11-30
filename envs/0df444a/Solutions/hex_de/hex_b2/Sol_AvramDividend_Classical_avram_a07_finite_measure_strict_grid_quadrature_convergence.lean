-- Prove2me | solution 1 for AvramDividend.Classical.avram_a07_finite_measure_strict_grid_quadrature_convergence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T10:19:57.488135+00:00
-- url     : https://prove2.me/submissions/b35182da-897e-4aeb-b6f7-3d3ba6eee813

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter
open scoped Topology

/-- Every point strictly after the start and no later than the final
grid time is contained in exactly one nonempty right-closed cell. -/
private theorem grid_cell (g : ℕ → ℝ) (hg : Monotone g)
    (N : ℕ) (t : ℝ) (hstart : g 0 < t) (hend : t ≤ g N) :
    ∃ i ∈ Finset.range N, t ∈ Ioc (g i) (g (i+1)) ∧
      ∀ j ∈ Finset.range N, t ∈ Ioc (g j) (g (j+1)) → j = i := by
  have hex : ∀ n, t ≤ g n → ∃ i, i < n ∧ g i < t ∧ t ≤ g (i+1) := by
    intro n
    induction n with
    | zero =>
      intro h
      exact (not_le_of_gt hstart h).elim
    | succ n ih =>
      intro h
      by_cases hn : t ≤ g n
      · obtain ⟨i, hi, hl, hr⟩ := ih hn
        exact ⟨i, hi.trans (Nat.lt_succ_self n), hl, hr⟩
      · exact ⟨n, Nat.lt_succ_self n, lt_of_not_ge hn, h⟩
  obtain ⟨i, hi, hl, hr⟩ := hex N hend
  refine ⟨i, Finset.mem_range.mpr hi, ⟨hl, hr⟩, ?_⟩
  intro j hj hjt
  rcases lt_trichotomy j i with h | h | h
  · exact (not_lt_of_ge (hjt.2.trans (hg (Nat.succ_le_of_lt h))) hl).elim
  · exact h
  · exact (not_lt_of_ge (hr.trans (hg (Nat.succ_le_of_lt h))) hjt.1).elim

/-- Bounded cell coefficients converging along the unique cell of each
interior time yield convergence of their finite-measure quadrature sums.
The measure is restricted to the strict stopped interval, excluding both
endpoint atoms. This applies to both Lebesgue and dividend measures. -/
theorem solution (μ : Measure ℝ) (ρ : ℝ)
    (hFinite : μ (Ioo 0 ρ) < ⊤)
    (g : ℕ → ℕ → ℝ)
    (hg : ∀ m, Monotone (g m))
    (hstart : ∀ m, g m 0 = 0)
    (hend : ∀ m, g m (m+1) = ρ)
    (c : ℕ → ℕ → ℝ) (f : ℝ → ℝ)
    (B : ℝ) (hBound : ∀ᶠ m in atTop,
      ∀ i ∈ Finset.range (m+1), |c m i| ≤ B)
    (hLocal : ∀ t ∈ Ioo 0 ρ, ∀ i : ℕ → ℕ,
      (∀ m, i m ∈ Finset.range (m+1) ∧
        t ∈ Ioc (g m (i m)) (g m (i m+1))) →
      Tendsto (fun m => c m (i m)) atTop (𝓝 (f t))) :
    Tendsto (fun m => ∑ i ∈ Finset.range (m+1),
      c m i * (μ (Ioc (g m i) (g m (i+1)) ∩ Ioo 0 ρ)).toReal)
      atTop (𝓝 (∫ t in Ioo 0 ρ, f t ∂μ)) := by
  classical
  let ν := μ.restrict (Ioo 0 ρ)
  letI : IsFiniteMeasure ν := ⟨by
    simpa [ν, Measure.restrict_apply_univ] using hFinite⟩
  let F : ℕ → ℝ → ℝ := fun m t =>
    ∑ i ∈ Finset.range (m+1),
      (Ioc (g m i) (g m (i+1))).indicator (fun _ => c m i) t
  have hcell (m : ℕ) (t : ℝ) (ht : t ∈ Ioo 0 ρ) :=
    grid_cell (g m) (hg m) (m+1) t
      (by simpa [hstart m] using ht.1)
      (by simpa [hend m] using ht.2.le)
  have hEval (m : ℕ) (t : ℝ) (i : ℕ)
      (hi : i ∈ Finset.range (m+1))
      (hit : t ∈ Ioc (g m i) (g m (i+1)))
      (hu : ∀ j ∈ Finset.range (m+1), t ∈ Ioc (g m j) (g m (j+1)) → j = i) :
      F m t = c m i := by
    dsimp [F]
    rw [Finset.sum_eq_single_of_mem i hi]
    · simp [Set.indicator_of_mem hit]
    · intro j hj hji
      exact Set.indicator_of_notMem (fun htj => hji (hu j hj htj)) _
  have hInt (m i : ℕ) : Integrable
      ((Ioc (g m i) (g m (i+1))).indicator (fun _ => c m i)) ν :=
    (integrable_const (c m i)).indicator measurableSet_Ioc
  have hMeas (m : ℕ) : AEStronglyMeasurable (F m) ν :=
    (integrable_finsetSum _ (fun i _ => hInt m i)).aestronglyMeasurable
  have hAE : ∀ᵐ t ∂ν, t ∈ Ioo 0 ρ := ae_restrict_mem measurableSet_Ioo
  have hDom : ∀ᶠ m in atTop, ∀ᵐ t ∂ν, ‖F m t‖ ≤ B := by
    filter_upwards [hBound] with m hm
    filter_upwards [hAE] with t ht
    obtain ⟨i, hi, hit, hu⟩ := hcell m t ht
    rw [hEval m t i hi hit hu, Real.norm_eq_abs]
    exact hm i hi
  have hLim : ∀ᵐ t ∂ν, Tendsto (fun m => F m t) atTop (𝓝 (f t)) := by
    filter_upwards [hAE] with t ht
    choose i hi hit hu using fun m => hcell m t ht
    exact (hLocal t ht i (fun m => ⟨hi m, hit m⟩)).congr
      (fun m => (hEval m t (i m) (hi m) (hit m) (hu m)).symm)
  have hConv := tendsto_integral_filter_of_dominated_convergence
    (μ := ν) (F := F) (f := f) (fun _ => B)
    (Eventually.of_forall hMeas) hDom (integrable_const B) hLim
  have heq (m : ℕ) : (∫ t, F m t ∂ν) =
      ∑ i ∈ Finset.range (m+1),
        c m i * (μ (Ioc (g m i) (g m (i+1)) ∩ Ioo 0 ρ)).toReal := by
    dsimp [F]
    rw [integral_finsetSum _ (fun i _ => hInt m i)]
    apply Finset.sum_congr rfl
    intro i hi
    rw [integral_indicator measurableSet_Ioc, integral_const,
      measureReal_restrict_apply_univ]
    simp [ν, measureReal_restrict_apply measurableSet_Ioc, measureReal_def, mul_comm]
  exact hConv.congr heq
