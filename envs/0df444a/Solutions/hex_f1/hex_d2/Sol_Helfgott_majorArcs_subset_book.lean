-- Prove2me | solution 1 for Helfgott.majorArcs_subset_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-07T16:17:45.70948+00:00
-- url     : https://prove2.me/submissions/154ee0ee-2ec7-47ee-bd23-0e2ed306efb9

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
open MeasureTheory Set Finset
open scoped BigOperators
open Helfgott

open MeasureTheory Set Finset
open scoped BigOperators
open Helfgott

theorem solution {δ₀ δ₀' x : ℝ} {r r' : ℕ} (hδ₀ : 0 ≤ δ₀) (hδ : δ₀ ≤ δ₀')
    (hrr' : (r : ℝ) ≤ (r' : ℝ)) (hx : 0 < x) :
    majorArcs δ₀ r x ⊆ majorArcs δ₀' r' x := by
  intro α h
  simp only [majorArcs, Set.mem_setOf_eq] at h ⊢
  obtain ⟨q, a, hq, ha, hc, hodd | heven⟩ := h
  · obtain ⟨ho, hqr, hlt⟩ := hodd
    refine ⟨q, a, hq, ha, hc, Or.inl ⟨ho, le_trans hqr (by exact_mod_cast hrr'), ?_⟩⟩
    have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hnum : δ₀ * (r : ℝ) ≤ δ₀' * (r' : ℝ) :=
      mul_le_mul hδ hrr' (by positivity) (by linarith)
    have hden : (0 : ℝ) ≤ 2 * (q : ℝ) * x := by positivity
    have hlen : δ₀ * (r : ℝ) / (2 * (q : ℝ) * x) ≤ δ₀' * (r' : ℝ) / (2 * (q : ℝ) * x) :=
      div_le_div_of_nonneg_right hnum hden
    exact lt_of_lt_of_le hlt hlen
  · obtain ⟨he, hqr, hlt⟩ := heven
    refine ⟨q, a, hq, ha, hc, Or.inr ⟨he, ?_, ?_⟩⟩
    · have h2 : 2 * r ≤ 2 * r' := by
        have : r ≤ r' := by exact_mod_cast hrr'
        omega
      exact le_trans hqr h2
    · have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
      have hnum : δ₀ * (r : ℝ) ≤ δ₀' * (r' : ℝ) :=
        mul_le_mul hδ hrr' (by positivity) (by linarith)
      have hden : (0 : ℝ) ≤ (q : ℝ) * x := by positivity
      have hlen : δ₀ * (r : ℝ) / ((q : ℝ) * x) ≤ δ₀' * (r' : ℝ) / ((q : ℝ) * x) :=
        div_le_div_of_nonneg_right hnum hden
      exact lt_of_lt_of_le hlt hlen
