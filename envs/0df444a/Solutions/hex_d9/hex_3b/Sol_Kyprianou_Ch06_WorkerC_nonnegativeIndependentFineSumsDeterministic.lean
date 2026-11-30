-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.nonnegativeIndependentFineSumsDeterministic
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T16:36:35.84949+00:00
-- url     : https://prove2.me/submissions/33b80e2f-6af7-4880-a272-8536e28c0029

import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators
set_option autoImplicit false

/-- A square-integrable nonnegative total admitting independent
nonnegative fine partitions with vanishing quadratic sums is deterministic. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : Ω → ℝ)
    (D : (n : ℕ) → Fin (n+1) → Ω → ℝ)
    (hZ : MemLp Z 2 P)
    (hm : ∀ n i, AEMeasurable (D n i) P)
    (hn : ∀ᵐ w ∂P, ∀ n i, 0 ≤ D n i w)
    (hs : ∀ᵐ w ∂P, ∀ n, ∑ i, D n i w = Z w)
    (hi : ∀ n, iIndepFun (D n) P)
    (hq : ∀ᵐ w ∂P, Tendsto (fun n => ∑ i, (D n i w)^2) atTop (𝓝 0)) :
    ∀ᵐ w ∂P, Z w = ∫ v, Z v ∂P := by
  classical
  have hD (n : ℕ) (i : Fin (n+1)) : MemLp (D n i) 2 P := by
    apply hZ.mono' (hm n i).aestronglyMeasurable
    filter_upwards [hn,hs] with w hw hsum
    rw [Real.norm_eq_abs,abs_of_nonneg (hw n i),← hsum n]
    exact Finset.single_le_sum (fun j _ => hw n j) (Finset.mem_univ i)
  let Q : ℕ → Ω → ℝ := fun n w => ∑ i, (D n i w)^2
  have hQ (n : ℕ) : AEStronglyMeasurable (Q n) P := by
    apply Finset.aestronglyMeasurable_fun_sum
    intro i _
    exact ((hm n i).pow_const 2).aestronglyMeasurable
  have hbound (n : ℕ) : ∀ᵐ w ∂P, ‖Q n w‖ ≤ (Z w)^2 := by
    filter_upwards [hn,hs] with w hw hsum
    change ‖∑ i, (D n i w)^2‖ ≤ (Z w)^2
    rw [Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _),← hsum n]
    exact Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => hw n i)
  have hlim : Tendsto (fun n => ∫ w, Q n w ∂P) atTop (𝓝 0) := by
    simpa only [integral_zero] using
      (tendsto_integral_of_dominated_convergence (f := fun _ : Ω => (0 : ℝ))
        (fun w => Z w ^ 2) hQ hZ.integrable_sq hbound hq)
  have hvar (n : ℕ) : variance Z P ≤ ∫ w, Q n w ∂P := by
    have he : Z =ᵐ[P] (∑ i, D n i) := by
      filter_upwards [hs] with w hw
      simpa only [Finset.sum_apply] using (hw n).symm
    rw [variance_congr he,IndepFun.variance_sum (fun i _ => hD n i)
      (fun i _ j _ hij => (hi n).indepFun hij)]
    change (∑ i, variance (D n i) P) ≤ ∫ w, ∑ i, (D n i w)^2 ∂P
    rw [integral_finsetSum Finset.univ (fun i _ => (hD n i).integrable_sq)]
    exact Finset.sum_le_sum (fun i _ => variance_le_expectation_sq (hm n i).aestronglyMeasurable)
  exact ae_eq_integral_of_variance_eq_zero hZ
    (le_antisymm (ge_of_tendsto hlim (Eventually.of_forall hvar)) (variance_nonneg Z P))
