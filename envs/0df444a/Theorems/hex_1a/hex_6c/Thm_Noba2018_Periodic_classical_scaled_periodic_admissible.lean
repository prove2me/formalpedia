-- Prove2me | Theorems.hex_1a.hex_6c.Thm_Noba2018_Periodic_classical_scaled_periodic_admissible
-- name    : Noba2018.Periodic.classical_scaled_periodic_admissible
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:40:44.788594+00:00
-- url     : https://prove2.me/theorems/1a6cbf7b-f32a-52b7-ae55-9cbdad552ace
-- title:
--   Scaled periodic cash is classically admissible
-- statement:
--   Complete the filtration to patch the exceptional set, then use the adapted nondecreasing left-continuous cash process and its funded right-jump cap.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_69.hex_9d.Thm_Noba2018_Periodic_count_path_geometry
import Theorems.hex_ff.hex_9f.Thm_Noba2018_Periodic_paid_path_geometry
import Theorems.hex_6a.hex_98.Thm_Noba2018_Periodic_paid_jump_at_epoch
import Theorems.hex_41.hex_98.Thm_Noba2018_Periodic_rightLimit_scaled_paid_before
import Mathlib.Topology.Order.LeftRightLim
import Theorems.hex_4a.hex_78.Thm_AvramDividend_Classical_avram_wave3_04_stronglyAdapted_leftLim_of_exists_leftLimits
import Theorems.hex_ed.hex_80.Thm_AvramDividend_Classical_avram_wave3_04_leftLim_leftContinuous_of_exists_leftLimits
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

private theorem paid_general_left_limit {Ω : Type*} (T : ℕ → Ω → ℝ≥0)
    (a : ℕ → Ω → ℝ) (ω : Ω) (hmono : StrictMono (fun n => T n ω))
    (htop : Tendsto (fun n => T n ω) atTop atTop) (t : ℝ≥0) :
    Tendsto (fun s => paid T a s ω) (𝓝[<] t) (𝓝 (paidBefore T a t ω)) := by
  let k := count T t ω
  have hc := (count_path_geometry T ω hmono htop).1
  have hsum (s : ℝ≥0) (hst : s ≤ t) :
      paid T a s ω = ∑ n ∈ Finset.range k, if T n ω ≤ s then a n ω else 0 := by
    unfold paid
    exact tsum_eq_sum fun n hn => if_neg (fun h => hn (Finset.mem_range.mpr ((hc n t).mp (h.trans hst))))
  have hpre :
      paidBefore T a t ω = ∑ n ∈ Finset.range k, if T n ω < t then a n ω else 0 := by
    unfold paidBefore
    exact tsum_eq_sum fun n hn => if_neg (fun h => hn (Finset.mem_range.mpr ((hc n t).mp h.le)))
  have ht (n : ℕ) :
      Tendsto (fun s => if T n ω ≤ s then a n ω else 0) (𝓝[<] t)
        (𝓝 (if T n ω < t then a n ω else 0)) := by
    by_cases h : T n ω < t
    · rw [if_pos h]
      apply (tendsto_congr' ?_).2 tendsto_const_nhds
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with s hs
      exact if_pos (show T n ω ≤ s from hs.le)
    · rw [if_neg h]
      apply (tendsto_congr' ?_).2 tendsto_const_nhds
      filter_upwards [self_mem_nhdsWithin (a := t) (s := Iio t)] with s hs
      exact if_neg (not_le_of_gt (hs.trans_le (le_of_not_gt h)))
  rw [hpre]
  apply (tendsto_congr' ?_).2 (tendsto_finset_sum _ (fun n _ => ht n))
  filter_upwards [self_mem_nhdsWithin (a := t) (s := Iio t)] with s hs
  exact hsum s hs.le

private theorem paid_before_eq_left_limit
    {Ω : Type*} (T : ℕ → Ω → ℝ≥0) (a : ℕ → Ω → ℝ) (ω : Ω)
    (hzero : 0 < T 0 ω) (hmono : StrictMono (fun n => T n ω))
    (htop : Tendsto (fun n => T n ω) atTop atTop) (t : ℝ≥0) :
    paidBefore T a t ω = Function.leftLim (fun s => paid T a s ω) t := by
  by_cases ht : 0 < t
  · letI : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
    exact (leftLim_eq_of_tendsto (paid_general_left_limit T a ω hmono htop t)).symm
  · have h : t = 0 := le_antisymm (le_of_not_gt ht) zero_le
    subst t
    rw [leftLim_eq_of_isBot (show IsBot (0 : ℝ≥0) from isBot_bot)]
    have hp (n : ℕ) : 0 < T n ω := hzero.trans_le (hmono.monotone (Nat.zero_le n))
    simp only [paidBefore,paid,not_lt_zero,if_false,if_neg (not_le_of_gt (hp _)),tsum_zero]

/-- Scaled, left-continuous analogue of an actual periodic policy. The common
null-set patch is fixed at time zero and does not change any good sample path. -/

theorem Noba2018.Periodic.classical_scaled_periodic_admissible {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (r x c : ℝ) (hx : 0 ≤ x) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (a : ℕ → Ω → ℝ) (ha : IsPolicy L x T a) (hPaid : Adapted 𝓕 (paid T a)) :
    ∃ D : ℝ≥0 → Ω → ℝ, IsAdmissible L x D ∧ (∀ᵐ ω ∂P, ∀ t,
      D t ω = c*paidBefore T a t ω ∧ rightLimit D t ω = c*paid T a t ω) := by sorry
