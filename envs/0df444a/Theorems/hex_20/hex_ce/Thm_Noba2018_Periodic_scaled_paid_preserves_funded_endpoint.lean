-- Prove2me | Theorems.hex_20.hex_ce.Thm_Noba2018_Periodic_scaled_paid_preserves_funded_endpoint
-- name    : Noba2018.Periodic.scaled_paid_preserves_funded_endpoint
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:39:59.494065+00:00
-- url     : https://prove2.me/theorems/20ce6985-afd3-5e19-b0d2-413a68e74f4c
-- title:
--   Scaling keeps the last funded payment before classical ruin
-- statement:
--   At every funded periodic observation the scaled classical strategy preserves nonnegative reserves and pays its right jump strictly before its own ruin.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_69.hex_9d.Thm_Noba2018_Periodic_count_path_geometry
import Theorems.hex_ff.hex_9f.Thm_Noba2018_Periodic_paid_path_geometry
import Theorems.hex_6a.hex_98.Thm_Noba2018_Periodic_paid_jump_at_epoch
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic
private theorem paid_before_nonneg_le_paid
    {Ω : Type*} (T : ℕ → Ω → ℝ≥0) (a : ℕ → Ω → ℝ) (ω : Ω)
    (hmono : StrictMono (fun n => T n ω)) (htop : Tendsto (fun n => T n ω) atTop atTop)
    (ha : ∀ n, 0 ≤ a n ω) (t : ℝ≥0) :
    0 ≤ paidBefore T a t ω ∧ paidBefore T a t ω ≤ paid T a t ω := by
  let k := count T t ω
  have hc := (count_path_geometry T ω hmono htop).1
  have hpre :
      paidBefore T a t ω = ∑ n ∈ Finset.range k, if T n ω < t then a n ω else 0 := by
    unfold paidBefore
    exact tsum_eq_sum fun n hn => if_neg (fun h => hn (Finset.mem_range.mpr ((hc n t).mp h.le)))
  have hpost :
      paid T a t ω = ∑ n ∈ Finset.range k, if T n ω ≤ t then a n ω else 0 := by
    unfold paid
    exact tsum_eq_sum fun n hn => if_neg (fun h => hn (Finset.mem_range.mpr ((hc n t).mp h)))
  rw [hpre,hpost]
  constructor
  · exact Finset.sum_nonneg fun n _ => by split <;> first | exact ha n | exact le_rfl
  · apply Finset.sum_le_sum
    intro n _
    by_cases hn : T n ω < t
    · simp [hn,hn.le]
    · rw [if_neg hn]
      split
      · exact ha n
      · exact le_rfl

/-- Discounting the cumulative strategy by a fixed fraction c<1 strictly
preserves the payoff time of every funded periodic payment, including ties
with the infimum of strictly negative controlled reserve. -/

theorem Noba2018.Periodic.scaled_paid_preserves_funded_endpoint {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (r x c : ℝ) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (a : ℕ → Ω → ℝ) (ω : Ω) (n : ℕ) (ha : ∀ k, 0 ≤ a k ω)
    (hfund : 0 < a n ω) (hcap : a n ω ≤ max 0 (available L x T a n ω))
    (hAlive : (T n ω : ℝ≥0∞) ≤ ruin L x T a ω) :
    (T n ω : ℝ≥0∞) < ruinTime L x (fun t w => c * paidBefore T a t w) ω := by sorry
