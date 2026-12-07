-- Prove2me | solution 1 for Kyprianou.Ch10.ProgenyClock.positive_time_in_one_regular_grid_cell
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-07T15:12:10.603338+00:00
-- url     : https://prove2.me/submissions/dc6e0853-7205-43b7-b096-f56e838f4999

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
open Kyprianou.Ch10

theorem solution
    (n b : ℕ) (τ : Time) (hτ : 0 < τ) (hb : τ ≤ b) :
    ∃ k : Fin (b * (n+1)), (k : ℕ) * (1 / (n+1 : Time)) < τ ∧
      τ ≤ (k : ℕ) * (1 / (n+1 : Time)) + (1 / (n+1 : Time)) := by
  set x : Time := τ * (n + 1) with hx
  have hn : (0 : Time) < n + 1 := by positivity
  have hxpos : 0 < x := mul_pos hτ hn
  have hm1 : 1 ≤ ⌈x⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    intro h; rw [Nat.ceil_eq_zero] at h; exact absurd h (not_le.mpr hxpos))
  have hxle : x ≤ ((b * (n + 1) : ℕ) : Time) := by
    rw [hx]; push_cast; exact mul_le_mul_of_nonneg_right hb (le_of_lt hn)
  have hmle : ⌈x⌉₊ ≤ b * (n + 1) := Nat.ceil_le.mpr hxle
  refine ⟨⟨⌈x⌉₊ - 1, by omega⟩, ?_, ?_⟩
  · simp only
    rw [← div_eq_mul_one_div, div_lt_iff₀ hn]
    have h1 := Nat.ceil_lt_add_one (le_of_lt hxpos)
    have : ((⌈x⌉₊ - 1 : ℕ) : Time) + 1 = (⌈x⌉₊ : Time) := by
      norm_cast; exact Nat.sub_add_cancel hm1
    have h2 : ((⌈x⌉₊ - 1 : ℕ) : Time) < x := by
      rw [← this] at h1; exact (add_lt_add_iff_right 1).mp h1
    exact h2
  · simp only
    rw [← div_eq_mul_one_div, ← add_div, le_div_iff₀ hn]
    have : ((⌈x⌉₊ - 1 : ℕ) : Time) + 1 = (⌈x⌉₊ : Time) := by
      norm_cast; exact Nat.sub_add_cancel hm1
    rw [this]; exact Nat.le_ceil x
