-- Prove2me | solution 1 for NullConeReplica.uniform_mass_iff_exact_purity
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T09:00:16.725029+00:00
-- url     : https://prove2.me/submissions/ec47154f-3422-4c95-b8ec-893b794a755c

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

theorem exact_purity_bounds {Z T m : ℝ} (hZ : 0 < Z) (lo : m*Z ≤ T) (hi : T ≤ Z) :
    m / Z ≤ purity Z T ∧ purity Z T ≤ 1 / Z := by
  unfold purity
  constructor
  · exact (div_le_div_iff₀ hZ (sq_pos_of_pos hZ)).2 (by
      nlinarith only [mul_le_mul_of_nonneg_right lo hZ.le])
  · exact (div_le_div_iff₀ (sq_pos_of_pos hZ) hZ).2 (by
      nlinarith only [mul_le_mul_of_nonneg_right hi hZ.le])

/-- On the exact finite compressions, eventual boundedness of unnormalized
mass is equivalent to a positive lower bound on exact purity. -/
theorem checked_uniform_mass_iff_exact_purity {κ : Type*} {F : Filter κ}
    (Z T : κ → ℝ) {m : ℝ} (hm : 0 < m)
    (exactMoments : ∀ᶠ k in F, 0 < Z k ∧ m * Z k ≤ T k ∧ T k ≤ Z k) :
    (∃ B : ℝ, 0 < B ∧ ∀ᶠ k in F, Z k ≤ B) ↔
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in F, c ≤ purity (Z k) (T k) := by
  constructor
  · rintro ⟨B, hB, upper⟩
    refine ⟨m / B, div_pos hm hB, ?_⟩
    filter_upwards [upper, exactMoments] with k hk hx
    exact (div_le_div_of_nonneg_left hm.le hx.1 hk).trans
      (exact_purity_bounds hx.1 hx.2.1 hx.2.2).1
  · rintro ⟨c, hc, lower⟩
    refine ⟨1/c, by positivity, ?_⟩
    filter_upwards [lower, exactMoments] with k hk hx
    have h := hk.trans (exact_purity_bounds hx.1 hx.2.1 hx.2.2).2
    exact (le_div_iff₀ hc).2 (by simpa [mul_comm] using (le_div_iff₀ hx.1).1 h)

end
end NullConeReplica

theorem solution  {κ : Type*} {F : Filter κ}
    (Z T : κ → ℝ) {m : ℝ} (hm : 0 < m)
    (exactMoments : ∀ᶠ k in F, 0 < Z k ∧ m * Z k ≤ T k ∧ T k ≤ Z k) :
    (∃ B : ℝ, 0 < B ∧ ∀ᶠ k in F, Z k ≤ B) ↔
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in F, c ≤ (T k) / (Z k)^2 := by
  exact NullConeReplica.checked_uniform_mass_iff_exact_purity Z T hm exactMoments
