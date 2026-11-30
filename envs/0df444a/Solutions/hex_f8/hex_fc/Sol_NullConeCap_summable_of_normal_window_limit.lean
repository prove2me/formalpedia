-- Prove2me | solution 1 for NullConeCap.summable_of_normal_window_limit
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T23:12:06.553476+00:00
-- url     : https://prove2.me/submissions/ce3684af-80d0-4501-8265-ec65f41a53c4

import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.Order.Field

open Filter
open scoped Topology

/-- For cofinal finite cuts, convergence to normalized window probabilities
forces summability of the nonnegative cut weights. -/
theorem solution {ι κ : Type*} [DecidableEq ι] {f : Filter κ} [f.NeBot]
    (cuts : κ → Finset ι) (exhausts : Tendsto cuts f atTop)
    (weight : ι → ℝ) (nonnegative : 0 ≤ weight) (limit : Finset ι → ℝ)
    (converges : ∀ window, Tendsto
      (fun a => (∑ i ∈ cuts a ∩ window, weight i) / (∑ i ∈ cuts a, weight i))
      f (𝓝 (limit window))) (normal : Tendsto limit atTop (𝓝 1)) :
    Summable weight := by
  by_contra divergent
  have mass_diverges : Tendsto (fun a => ∑ i ∈ cuts a, weight i) f atTop := by
    refine tendsto_atTop.2 fun bound => ?_
    have unbounded : ¬ ∀ s : Finset ι, ∑ i ∈ s, weight i ≤ bound :=
      fun bounded => divergent (summable_of_sum_le nonnegative bounded)
    obtain ⟨s, hs⟩ := not_forall.mp unbounded
    filter_upwards [exhausts.eventually (eventually_ge_atTop s)] with a ha
    exact (lt_of_not_ge hs).le.trans
      (Finset.sum_le_sum_of_subset_of_nonneg ha fun i _ _ => nonnegative i)
  have vanishes (window : Finset ι) : limit window = 0 := by
    have ratio : Tendsto
        (fun a => (∑ i ∈ window, weight i) * (∑ i ∈ cuts a, weight i)⁻¹) f (𝓝 0) := by
      simpa only [mul_zero, Function.comp_def] using
        tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp mass_diverges)
    refine tendsto_nhds_unique (converges window) (ratio.congr' ?_)
    filter_upwards [exhausts.eventually (eventually_ge_atTop window)] with a ha
    rw [Finset.inter_eq_right.mpr ha, div_eq_mul_inv]
  have zero_limit : Tendsto limit atTop (𝓝 0) := by
    rw [show limit = fun _ => 0 from funext vanishes]
    exact tendsto_const_nhds
  exact one_ne_zero (tendsto_nhds_unique normal zero_limit)
