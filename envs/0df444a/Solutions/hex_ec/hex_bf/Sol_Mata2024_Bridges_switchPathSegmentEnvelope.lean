-- Prove2me | solution 1 for Mata2024.Bridges.switchPathSegmentEnvelope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:49:07.994529+00:00
-- url     : https://prove2.me/submissions/bae1e311-6a9d-4f39-9b09-3df209da06a9

import Theorems.hex_ab.hex_3b.Thm_Mata2024_Bridges_switchEpochBracket
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S) (i : E) :
    ∀ᵐ ω ∂S.Pmap i, ∀ b : ℕ → ℝ, (∀ n, 0 ≤ b n) →
      (∀ n t, t ≤ S.hold n ω → |S.driver (n,S.state n ω) ω t| ≤ b n) →
      (∀ n, |S.driver (n,S.state n ω) ω (S.hold n ω)|+
        |S.mark (n,S.state n ω,S.state (n+1) ω) ω| ≤ b n) →
      ∀ t u, u ≤ t → |S.X u ω| ≤ ∑ n ∈ Finset.range (segmentIndex S t ω+1), b n := by
  classical
  filter_upwards [Mata2024.Bridges.switchEpochBracket S hS i,hS.2.2.2.2.2.2.1 i] with ω hEpoch hPath
  intro b hb hDriver hMark
  let ep (n : ℕ) := epoch S n ω
  let N (t : ℝ≥0) := segmentIndex S t ω
  have hMon : Monotone N := by
    intro s t hst
    have Hs := (hEpoch.2.2.2.2 s (N s)).mp rfl
    have Ht := (hEpoch.2.2.2.2 t (N t)).mp rfl
    by_contra! h
    exact Ht.2.not_ge ((hEpoch.1.monotone (Nat.succ_le_iff.mpr h)).trans (Hs.1.trans hst))
  have hs (t : ℝ≥0) : |S.X t ω| ≤ ∑ n ∈ Finset.range (N t+1), b n := by
    rw [(hPath.2.2.2 t).2]
    let n := N t
    have ht := (hEpoch.2.2.2.2 t n).mp rfl
    have ht' : t-ep n ≤ S.hold n ω := by
      have hh : ep (n+1) = ep n + S.hold n ω := Finset.sum_range_succ _ _
      apply (tsub_le_iff_right).mpr
      rw [add_comm,← hh]
      exact ht.2.le
    have hm (k : ℕ) : |S.driver (k,S.state k ω) ω (S.hold k ω) +
        S.mark (k,S.state k ω,S.state (k+1) ω) ω| ≤ b k :=
      (abs_add_le _ _).trans (hMark k)
    calc
      _ ≤ |(∑ k ∈ Finset.range n,(S.driver (k,S.state k ω) ω (S.hold k ω) +
             S.mark (k,S.state k ω,S.state (k+1) ω) ω))| +
          |S.driver (n,S.state n ω) ω (t-ep n)| := abs_add_le _ _
      _ ≤ (∑ k ∈ Finset.range n, b k)+b n := by
        apply add_le_add _ (hDriver n (t-ep n) ht')
        have H := norm_sum_le (Finset.range n) (fun k =>
          S.driver (k,S.state k ω) ω (S.hold k ω)+S.mark (k,S.state k ω,S.state (k+1) ω) ω)
        simpa only [Real.norm_eq_abs] using H.trans (Finset.sum_le_sum (fun k hk => by
          simpa only [Real.norm_eq_abs] using hm k))
      _ = _ := (Finset.sum_range_succ b n).symm
  intro t u hut
  refine (hs u).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ (hMon hut)))
    (fun n _ _ => hb n)
