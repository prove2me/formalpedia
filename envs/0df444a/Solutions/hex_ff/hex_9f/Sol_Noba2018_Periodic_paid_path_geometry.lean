-- Prove2me | solution 1 for Noba2018.Periodic.paid_path_geometry
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:04:02.782767+00:00
-- url     : https://prove2.me/submissions/831aa475-2b95-463d-8491-0826282e4a50

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic

/-- Local path facts for the actual observation-indexed finite sum. Right limits
include a payment at the current observation; left limits exclude it. -/
theorem solution {Ω : Type*} (T : ℕ → Ω → ℝ≥0)
    (a : ℕ → Ω → ℝ) (ω : Ω)
    (hfirst : 0 < T 0 ω) (hmono : StrictMono (fun n => T n ω))
    (htop : Tendsto (fun n => T n ω) atTop atTop) :
    (∀ t, ContinuousWithinAt (fun s => paid T a s ω) (Ici t) t) ∧
    (∀ n, Tendsto (fun s => paid T a s ω) (𝓝[<] (T n ω))
      (𝓝 (paidBefore T a (T n ω) ω))) ∧
    ((∀ n, 0 ≤ a n ω) → Monotone (fun s => paid T a s ω)) := by
  have hex (t : ℝ≥0) : ∃ k, t < T k ω := by
    obtain ⟨k,hk⟩ := ((tendsto_atTop.1 htop (t+1)).exists)
    exact ⟨k, (lt_add_of_pos_right _ zero_lt_one).trans_le hk⟩
  have hpre (t : ℝ≥0) (n : ℕ) : T n ω ≤ t ↔ n < Nat.find (hex t) := by
    constructor
    · intro hn
      exact lt_of_not_ge (fun h => (not_le_of_gt
        ((Nat.find_spec (hex t)).trans_le (hmono.monotone h))) hn)
    · intro hn
      exact le_of_not_gt (Nat.find_min (hex t) hn)
  refine ⟨?_,?_,?_⟩
  · intro t
    let k := Nat.find (hex t)
    have hk : t < T k ω := Nat.find_spec (hex t)
    have heq : (fun s => paid T a s ω) =ᶠ[𝓝[Ici t] t] fun _ => paid T a t ω := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hk)] with s hst hsk
      unfold paid
      apply tsum_congr
      intro n
      by_cases hn : n < k
      · have hb := (hpre t n).2 hn
        rw [if_pos (hb.trans hst), if_pos hb]
      · have hnot : ¬T n ω ≤ s :=
          not_le_of_gt (hsk.trans_le (hmono.monotone (le_of_not_gt hn)))
        rw [if_neg hnot, if_neg (mt (hpre t n).1 hn)]
    exact (tendsto_congr' heq).2 tendsto_const_nhds
  · intro n
    have hexlo : ∃ l : ℝ≥0, l < T n ω ∧ ∀ j < n, T j ω ≤ l := by
      cases n with
      | zero => exact ⟨0,hfirst,fun j hj => False.elim (Nat.not_lt_zero j hj)⟩
      | succ n => exact ⟨T n ω,hmono n.lt_succ_self,
          fun j hj => hmono.monotone (Nat.le_of_lt_succ hj)⟩
    obtain ⟨l,hl,hlo⟩ := hexlo
    have heq : (fun s => paid T a s ω) =ᶠ[𝓝[<] (T n ω)]
        fun _ => paidBefore T a (T n ω) ω := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hl)] with s hs hsl
      unfold paid paidBefore
      apply tsum_congr
      intro j
      by_cases hj : j < n
      · rw [if_pos ((hlo j hj).trans hsl.le), if_pos (hmono hj)]
      · have hnot : T n ω ≤ T j ω := hmono.monotone (le_of_not_gt hj)
        rw [if_neg (not_le_of_gt (hs.trans_le hnot)), if_neg (not_lt_of_ge hnot)]
    exact (tendsto_congr' heq).2 tendsto_const_nhds
  · intro hnon s t hst
    let k := Nat.find (hex t)
    have hsum (u : ℝ≥0) (hut : u ≤ t) :
        paid T a u ω = ∑ n ∈ Finset.range k, if T n ω ≤ u then a n ω else 0 := by
      unfold paid
      refine tsum_eq_sum fun n hn => ?_
      apply if_neg
      intro hu
      exact hn (Finset.mem_range.mpr ((hpre t n).1 (hu.trans hut)))
    change paid T a s ω ≤ paid T a t ω
    rw [hsum s hst, hsum t le_rfl]
    apply Finset.sum_le_sum
    intro n _
    by_cases hn : T n ω ≤ s
    · rw [if_pos hn, if_pos (hn.trans hst)]
    · rw [if_neg hn]
      split
      · exact hnon n
      · exact le_rfl


