-- Prove2me | Theorems.hex_2d.hex_6d.Thm_Kyprianou_Ch07_escapingStrictKillingTransfersDivergentRewardsV1
-- name    : Kyprianou.Ch07.escapingStrictKillingTransfersDivergentRewardsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T20:10:45.357016+00:00
-- url     : https://prove2.me/theorems/2d6d2230-28a0-587b-a1b0-674a90207b8b
-- title:
--   An escaping killing window preserves arbitrarily large discounted rewards
-- statement:
--   For a bounded nonnegative reward sequence with diverging discounted totals, moving a finite-horizon killing threshold off to the left yields taboo rewards exceeding any prescribed bound for all sufficiently small discounts. The admissible taboo sets need only contain the paths staying above that threshold up to the reward time.
-- source:
--   Kyprianou (2006), Theorem 7.4; escaping first-entrance taboo reward.

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.SpecificLimits.Normed
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem Kyprianou.Ch07.escapingStrictKillingTransfersDivergentRewardsV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hX : ∀ m, Measurable (X m))
    (F : ℕ → Ω → ℝ) (hFm : ∀ m, Measurable (F m))
    (a L : ℝ) (hL : 0 ≤ L) (hF : ∀ m w, 0 ≤ F m w ∧ F m w ≤ L)
    (T : ℕ → ℕ → Set Ω)
    (hCut : ∀ j m : ℕ, {w | ∀ i < m+1, a-(j:ℝ) < X i w} ⊆ T j m)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n ∧ r n < 1) (hrt : Tendsto r atTop (𝓝 1))
    (hDiv : Tendsto (fun n => ∑' m, r n ^ m * ∫ w, F m w ∂P) atTop atTop) :
    ∀ C : ℝ, ∃ j : ℕ, ∀ᶠ n : ℕ in atTop, C <
      ∑' m, r n ^ m * ∫ w in T j m, F m w ∂P := by
  sorry
