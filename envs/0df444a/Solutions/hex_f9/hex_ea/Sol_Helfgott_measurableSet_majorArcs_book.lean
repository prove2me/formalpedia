-- Prove2me | solution 1 for Helfgott.measurableSet_majorArcs_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-07T16:26:27.97932+00:00
-- url     : https://prove2.me/submissions/f478fecc-995b-4325-bd23-423f3cb3afca

import Mathlib
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
import Definitions.hex_ef.hex_bb.Def_Helfgott_WeightedCounting
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
open MeasureTheory Set Finset
open scoped BigOperators
open Helfgott
open Helfgott

theorem solution (δ : ℝ) (r : ℕ) (x : ℝ) : MeasurableSet (majorArcs δ r x) := by
  have hball : ∀ (y : AddCircle (1 : ℝ)) (c : ℝ),
      MeasurableSet {α : AddCircle (1 : ℝ) | dist α y < c} := by
    intro y c
    have heq : {α : AddCircle (1 : ℝ) | dist α y < c} = Metric.ball y c := rfl
    rw [heq]
    exact Metric.isOpen_ball.measurableSet
  have hset : majorArcs δ r x =
      ⋃ (q : ℕ) (a : ℕ),
        ({α : AddCircle (1 : ℝ) | 0 < q ∧ a < q ∧ Nat.Coprime a q ∧ Odd q ∧ q ≤ r ∧
            dist α ((a : ℝ) / (q : ℝ) : AddCircle (1 : ℝ)) < δ * (r : ℝ) / (2 * (q : ℝ) * x)} ∪
         {α : AddCircle (1 : ℝ) | 0 < q ∧ a < q ∧ Nat.Coprime a q ∧ Even q ∧ q ≤ 2 * r ∧
            dist α ((a : ℝ) / (q : ℝ) : AddCircle (1 : ℝ)) < δ * (r : ℝ) / ((q : ℝ) * x)}) := by
    ext α
    simp only [majorArcs, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨q, a, h1, h2, h3, hor⟩
      rcases hor with ⟨ho, hr, hlt⟩ | ⟨he, hr, hlt⟩
      · exact ⟨q, a, Or.inl ⟨h1, h2, h3, ho, hr, hlt⟩⟩
      · exact ⟨q, a, Or.inr ⟨h1, h2, h3, he, hr, hlt⟩⟩
    · rintro ⟨q, a, hmem⟩
      rcases hmem with ⟨h1, h2, h3, ho, hr, hlt⟩ | ⟨h1, h2, h3, he, hr, hlt⟩
      · exact ⟨q, a, h1, h2, h3, Or.inl ⟨ho, hr, hlt⟩⟩
      · exact ⟨q, a, h1, h2, h3, Or.inr ⟨he, hr, hlt⟩⟩
  rw [hset]
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun a => ?_
  refine MeasurableSet.union ?_ ?_
  · by_cases hP : (0 < q ∧ a < q ∧ Nat.Coprime a q ∧ Odd q ∧ q ≤ r)
    · have heq : {α : AddCircle (1 : ℝ) |
          0 < q ∧ a < q ∧ Nat.Coprime a q ∧ Odd q ∧ q ≤ r ∧
          dist α ((a : ℝ) / (q : ℝ) : AddCircle (1 : ℝ)) <
            δ * (r : ℝ) / (2 * (q : ℝ) * x)} =
          {α : AddCircle (1 : ℝ) | dist α ((a : ℝ) / (q : ℝ) : AddCircle (1 : ℝ)) <
            δ * (r : ℝ) / (2 * (q : ℝ) * x)} := by
        ext α
        simp only [hP, true_and, Set.mem_setOf_eq]
        tauto
      rw [heq]
      exact hball _ _
    · have heq : {α : AddCircle (1 : ℝ) |
          0 < q ∧ a < q ∧ Nat.Coprime a q ∧ Odd q ∧ q ≤ r ∧
          dist α ((a : ℝ) / (q : ℝ) : AddCircle (1 : ℝ)) <
            δ * (r : ℝ) / (2 * (q : ℝ) * x)} = ∅ := by
        ext α
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false]
        tauto
      rw [heq]
      exact MeasurableSet.empty
  · by_cases hP : (0 < q ∧ a < q ∧ Nat.Coprime a q ∧ Even q ∧ q ≤ 2 * r)
    · have heq : {α : AddCircle (1 : ℝ) |
          0 < q ∧ a < q ∧ Nat.Coprime a q ∧ Even q ∧ q ≤ 2 * r ∧
          dist α ((a : ℝ) / (q : ℝ) : AddCircle (1 : ℝ)) <
            δ * (r : ℝ) / ((q : ℝ) * x)} =
          {α : AddCircle (1 : ℝ) | dist α ((a : ℝ) / (q : ℝ) : AddCircle (1 : ℝ)) <
            δ * (r : ℝ) / ((q : ℝ) * x)} := by
        ext α
        simp only [hP, true_and, Set.mem_setOf_eq]
        tauto
      rw [heq]
      exact hball _ _
    · have heq : {α : AddCircle (1 : ℝ) |
          0 < q ∧ a < q ∧ Nat.Coprime a q ∧ Even q ∧ q ≤ 2 * r ∧
          dist α ((a : ℝ) / (q : ℝ) : AddCircle (1 : ℝ)) <
            δ * (r : ℝ) / ((q : ℝ) * x)} = ∅ := by
        ext α
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false]
        tauto
      rw [heq]
      exact MeasurableSet.empty
