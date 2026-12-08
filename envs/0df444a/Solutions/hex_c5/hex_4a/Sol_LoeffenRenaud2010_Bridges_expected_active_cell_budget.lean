-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.expected_active_cell_budget
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T15:13:22.432593+00:00
-- url     : https://prove2.me/submissions/ed52999d-e388-4f43-9c5b-3f667e14246f

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

open MeasureTheory
open scoped BigOperators
set_option autoImplicit false

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : ℕ) (k : Ω → ℕ) (hk : ∀ w, k w ≤ N)
    (cash terminal : Ω → ℝ) (cell : ℕ → Ω → ℝ)
    (v : ℝ) (err : ℕ → ℝ)
    (hC : Integrable cash P) (hT : Integrable terminal P)
    (hI : ∀ i < N, Integrable (fun w => if i < k w then cell i w else 0) P)
    (hE : ∀ i < N, (∫ w, if i < k w then cell i w else 0 ∂P) ≤ err i)
    (hPath : ∀ᵐ w ∂P, cash w+terminal w ≤
      v+∑ i ∈ Finset.range (k w), cell i w) :
    (∫ w, cash w ∂P)+(∫ w, terminal w ∂P) ≤ v+∑ i ∈ Finset.range N, err i := by
  have hpt : ∀ w, ∑ i ∈ Finset.range (k w), cell i w =
      ∑ i ∈ Finset.range N, (if i < k w then cell i w else 0) := by
    intro w
    rw [← Finset.sum_filter]
    congr 1
    ext i; simp only [Finset.mem_filter, Finset.mem_range]; have := hk w; omega
  have hS : Integrable (fun w => ∑ i ∈ Finset.range N, (if i < k w then cell i w else 0)) P :=
    integrable_finsetSum _ fun i hi => hI i (Finset.mem_range.1 hi)
  rw [← integral_add hC hT]
  calc ∫ w, cash w + terminal w ∂P
        ≤ ∫ w, v + ∑ i ∈ Finset.range N, (if i < k w then cell i w else 0) ∂P := by
        apply integral_mono_ae (hC.add hT) ((integrable_const v).add hS)
        filter_upwards [hPath] with w hw
        simp only [Pi.add_apply]; rw [← hpt w]; exact hw
    _ = v + ∑ i ∈ Finset.range N, ∫ w, (if i < k w then cell i w else 0) ∂P := by
        rw [integral_add (integrable_const v) hS,
          integral_finset_sum _ fun i hi => hI i (Finset.mem_range.1 hi)]
        simp
    _ ≤ v + ∑ i ∈ Finset.range N, err i := by
        gcongr with i hi
        exact hE i (Finset.mem_range.1 hi)

