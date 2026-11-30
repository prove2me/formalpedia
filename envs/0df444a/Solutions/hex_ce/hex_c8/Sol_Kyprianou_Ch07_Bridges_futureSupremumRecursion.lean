-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.futureSupremumRecursion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:34:17.030597+00:00
-- url     : https://prove2.me/submissions/7243f305-227e-417f-8de4-948a5f66376a

import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Order.Filter.IsBounded
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology BigOperators
set_option autoImplicit false

theorem solution (s : Nat → Real) (hs : BddAbove (range s)) :
    let M (n : Nat) := (⨆ k : Nat, ENNReal.ofReal (s (n+k)-s n)).toReal
    ∀ n : Nat, 0≤M n ∧ M n=max 0 (s (n+1)-s n+M (n+1)) := by
  dsimp only
  let V (n : Nat) := ⨆ k : Nat, ENNReal.ofReal (s (n+k)-s n)
  let M (n : Nat) := (V n).toReal
  obtain ⟨B,hB⟩ := hs
  have hFin (n : Nat) : V n ≠ ⊤ := by
    apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    apply iSup_le
    intro k
    exact ENNReal.ofReal_le_ofReal (sub_le_sub_right (hB (mem_range_self (n+k))) _)
  have hNN (n : Nat) : 0≤M n := ENNReal.toReal_nonneg
  have hUpper (n k : Nat) : s (n+k)-s n≤M n := by
    by_cases h : 0≤s (n+k)-s n
    · have hh := ENNReal.toReal_mono (hFin n) (le_iSup
        (fun k : Nat => ENNReal.ofReal (s (n+k)-s n)) k)
      rwa [ENNReal.toReal_ofReal h] at hh
    · exact (le_of_not_ge h).trans (hNN n)
  have hLeast (n : Nat) (b : Real) (hb : 0≤b)
      (h : ∀ k : Nat,s (n+k)-s n≤b) : M n≤b := by
    have hh : V n≤ENNReal.ofReal b := iSup_le fun k => ENNReal.ofReal_le_ofReal (h k)
    have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
    rwa [ENNReal.toReal_ofReal hb] at h'
  intro n
  refine ⟨hNN n,le_antisymm (hLeast n _ (le_max_left _ _) ?_) ?_⟩
  · intro k
    cases k with
    | zero => simp
    | succ k =>
      have h := hUpper (n+1) k
      have he : n+(k+1)=n+1+k := by omega
      rw [he]
      exact (by linarith : s (n+1+k)-s n≤s (n+1)-s n+M (n+1)).trans
        (le_max_right _ _)
  · apply max_le (hNN n)
    have h0 := hUpper n 1
    have h1 : 0≤M n-(s (n+1)-s n) := by linarith
    have h2 := hLeast (n+1) (M n-(s (n+1)-s n)) h1 (fun k => by
      have h := hUpper n (k+1)
      rw [show n+(k+1)=n+1+k by omega] at h
      linarith)
    linarith
