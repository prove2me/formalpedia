-- Prove2me | solution 1 for NullConeReplica.exact_replica_limit_of_growing_rank
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T09:18:51.083711+00:00
-- url     : https://prove2.me/submissions/f274c8dc-edde-4ff9-9764-2356d8de5b1c

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter
open scoped Topology

namespace NullConeReplica
open MeasureTheory Filter
open scoped Topology
noncomputable section

def purity (one two : ℝ) : ℝ := two / one ^ 2
/-- Finite-cut eigenvalues of a compression of the Gaussian cap lie in
[m,1], even when the cutoff and the area do not commute. -/
theorem finite_moment_bounds {ι : Type*} (P : Finset ι) (w : ι → ℝ) {m : ℝ}
    (hm : 0 ≤ m) (bounds : ∀ i ∈ P, m ≤ w i ∧ w i ≤ 1) :
    m * (∑ i ∈ P, w i) ≤ ∑ i ∈ P, (w i) ^ 2 ∧
      (∑ i ∈ P, (w i) ^ 2) ≤ ∑ i ∈ P, w i := by
  rw [Finset.mul_sum]
  constructor
  · exact Finset.sum_le_sum fun i hi => by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (bounds i hi).1 (hm.trans (bounds i hi).1)
  · exact Finset.sum_le_sum fun i hi => by
      simpa [sq] using mul_le_mul_of_nonneg_left (bounds i hi).2 (hm.trans (bounds i hi).1)

theorem exact_purity_bounds {Z T m : ℝ} (hZ : 0 < Z) (lo : m*Z ≤ T) (hi : T ≤ Z) :
    m / Z ≤ purity Z T ∧ purity Z T ≤ 1 / Z := by
  unfold purity
  constructor
  · exact (div_le_div_iff₀ hZ (sq_pos_of_pos hZ)).2 (by
      nlinarith only [mul_le_mul_of_nonneg_right lo hZ.le])
  · exact (div_le_div_iff₀ (sq_pos_of_pos hZ) hZ).2 (by
      nlinarith only [mul_le_mul_of_nonneg_right hi hZ.le])
theorem checked_exact_replica_limit_of_growing_rank {κ ι : Type*} {F : Filter κ}
    (P : κ → Finset ι) (w : κ → ι → ℝ) {m : ℝ} (hm : 0 < m)
    (bounds : ∀ k, ∀ i ∈ P k, m ≤ w k i ∧ w k i ≤ 1)
    (grows : Tendsto (fun k => ((P k).card : ℝ)) F atTop) :
    Tendsto (fun k => ∑ i ∈ P k, w k i) F atTop ∧
    Tendsto (fun k => purity (∑ i ∈ P k, w k i) (∑ i ∈ P k, (w k i)^2)) F (𝓝 0) := by
  have lower (k : κ) : ((P k).card : ℝ)*m ≤ ∑ i ∈ P k, w k i := by
    simpa using Finset.sum_le_sum (fun i hi => (bounds k i hi).1)
  have mass := tendsto_atTop_mono lower (grows.atTop_mul_const hm)
  refine ⟨mass, ?_⟩
  have inverse : Tendsto (fun k => 1/(∑ i ∈ P k, w k i)) F (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp mass
  apply squeeze_zero' _ _ inverse
  · exact Filter.Eventually.of_forall fun k => div_nonneg
      (Finset.sum_nonneg fun i _ => sq_nonneg (w k i)) (sq_nonneg _)
  · filter_upwards [mass.eventually (eventually_gt_atTop (0 : ℝ))] with k hk
    have moments := finite_moment_bounds (P k) (w k) hm.le (bounds k)
    exact (exact_purity_bounds hk moments.1 moments.2).2
end
end NullConeReplica

theorem solution {κ ι : Type*} {F : Filter κ}
    (P : κ → Finset ι) (w : κ → ι → ℝ) {m : ℝ} (hm : 0 < m)
    (bounds : ∀ k, ∀ i ∈ P k, m ≤ w k i ∧ w k i ≤ 1)
    (grows : Tendsto (fun k => ((P k).card : ℝ)) F atTop) :
    Tendsto (fun k => ∑ i ∈ P k, w k i) F atTop ∧
    Tendsto (fun k => (∑ i ∈ P k, (w k i)^2) / (∑ i ∈ P k, w k i)^2) F (𝓝 0) := by
  exact NullConeReplica.checked_exact_replica_limit_of_growing_rank P w hm bounds grows
