-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.m4RecoveredGridClockLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:58:20.306994+00:00
-- url     : https://prove2.me/submissions/07c16998-4ac9-4b0d-9014-ee367c337bfd

import Theorems.hex_37.hex_1c.Thm_Renaud2019_Parisian_Bridges_m4GreedyGridClockLimit
import Theorems.hex_91.hex_c6.Thm_Renaud2019_Parisian_Bridges_m4FiniteGridClockTruncationLimit
import Theorems.hex_8c.hex_9d.Thm_Renaud2019_Parisian_Bridges_m4ShiftedPaidLevelInverse
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic

open Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- After recovery, the finitely truncated greedy dyadic payment times
converge in absolute calendar time to the genuine policy's times. -/
theorem solution (A R : ℝ≥0 → ℝ) (s : ℝ≥0) (hA : Monotone A) (hA0 : 0 ≤ A 0)
    (hR : ∀ t, ContinuousWithinAt R (Ici t) t)
    (hZero : ∀ t < s, A t = 0)
    (hFinance : ∀ t y, 0 ≤ y → y < A t → ∃ u ≤ t, y < A u ∧ y < R u)
    (N : ℕ → ℕ)
    (hCover : ∀ b : ℝ≥0∞, b < ⊤ → ∀ᶠ n in atTop, ∀ k : ℕ,
      (((k:ℝ≥0)/(2:ℝ≥0)^n:ℝ≥0):ℝ≥0∞) < b → k < N n)
    (y : ℝ) (hy : 0 ≤ y) :
    let g (n k : ℕ) : ℝ≥0 := (k:ℝ≥0)/(2:ℝ≥0)^n
    let B (n : ℕ) : ℕ → ℝ := Nat.rec (max 0 (min (A s) (R s)))
      (fun k a => max a (min (A (s+g n (k+1))) (R (s+g n (k+1)))))
    Tendsto (fun n => ⨅ (k : ℕ) (_ : k < N n ∧ y < B n k), ((s+g n k:ℝ≥0):ℝ≥0∞))
      atTop (𝓝 (⨅ (t : ℝ≥0) (_ : y < A t), (t:ℝ≥0∞))) := by
  dsimp only
  let g (n k : ℕ) : ℝ≥0 := (k:ℝ≥0)/(2:ℝ≥0)^n
  let B (n : ℕ) : ℕ → ℝ := Nat.rec (max 0 (min (A s) (R s)))
    (fun k a => max a (min (A (s+g n (k+1))) (R (s+g n (k+1)))))
  let A' (t : ℝ≥0) := A (s+t)
  let R' (t : ℝ≥0) := R (s+t)
  let T' : ℝ≥0∞ := ⨅ (t : ℝ≥0) (_ : y < A' t), (t:ℝ≥0∞)
  have hA' : Monotone A' := fun a b hab => hA (add_le_add_right hab _)
  have h0 : 0 ≤ A' 0 := by simpa [A'] using hA0.trans (hA (show 0 ≤ s from zero_le))
  have hR' (t : ℝ≥0) : ContinuousWithinAt R' (Ici t) t := by
    have hc : Continuous (fun u : ℝ≥0 => s+u) := continuous_const.add continuous_id
    exact (hR (s+t)).comp (f := fun u : ℝ≥0 => s+u) hc.continuousWithinAt
      (fun u hu => add_le_add_right (show t ≤ u from hu) _)
  have hFin' (t : ℝ≥0) (z : ℝ) (hz : 0 ≤ z) (h : z < A' t) :
      ∃ u ≤ t, z < A' u ∧ z < R' u := by
    obtain ⟨v,hv,hvA,hvR⟩ := hFinance (s+t) z hz h
    have hsv : s ≤ v := le_of_not_gt fun hbad => hz.not_gt ((hZero v hbad) ▸ hvA)
    have hEq : s+(v-s) = v := add_tsub_cancel_of_le hsv
    exact ⟨v-s,(tsub_le_iff_right.mpr (by simpa only [add_comm t s] using hv)), by simpa only [A',hEq] using hvA, by simpa only [R',hEq] using hvR⟩
  have hC : Tendsto (fun n => ⨅ (k : ℕ) (_ : y < B n k), (g n k:ℝ≥0∞)) atTop (𝓝 T') := by
    have H := (Renaud2019.Parisian.Bridges.m4GreedyGridClockLimit A' R' hA' h0 hR' hFin').2 y hy
    simpa only [A',R',add_zero] using H
  have hLim := Renaud2019.Parisian.Bridges.m4FiniteGridClockTruncationLimit
    (fun n k => (g n k:ℝ≥0∞)) (fun n k => y < B n k) N T' hC hCover
  have hq := (tendsto_const_nhds (x := (s:ℝ≥0∞))).add hLim
  have ht : (⨅ (t : ℝ≥0) (_ : y < A t), (t:ℝ≥0∞)) = (s:ℝ≥0∞)+T' :=
    Renaud2019.Parisian.Bridges.m4ShiftedPaidLevelInverse A s y
      (fun t ht => by rw [hZero t ht]; exact hy)
  change Tendsto (fun n => ⨅ (k : ℕ) (_ : k < N n ∧ y < B n k), ((s+g n k:ℝ≥0):ℝ≥0∞))
    atTop (𝓝 (⨅ (t : ℝ≥0) (_ : y < A t), (t:ℝ≥0∞)))
  rw [ht]
  simpa only [ENNReal.add_iInf,←ENNReal.coe_add] using hq
