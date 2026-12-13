-- Prove2me | Theorems.hex_13.hex_09.Thm_RefractedLevy2010_Bridges_poissonGridUnionBound
-- name    : RefractedLevy2010.Bridges.poissonGridUnionBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:10:18.46205+00:00
-- url     : https://prove2.me/theorems/130993a1-db21-53a8-b3d0-b053bfbba9fa
-- title:
--   Exponential bound on the maximum of the cell counts
-- statement:
--   Apply exponential Markov to each cell and the finite union bound to all cells.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open Set Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.poissonGridUnionBound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (C : ℕ → Ω → ℝ) (hC : ∀ i, Measurable (C i))
    (M : ℝ) (hM : 0 ≤ M)
    (hExp : ∀ i, Integrable (fun ω => Real.exp (C i ω)) P ∧ (∫ ω, Real.exp (C i ω) ∂P) ≤ M)
    (m : ℕ) (a : ℝ) :
    P {ω | ∃ i < m, a ≤ C i ω} ≤ ENNReal.ofReal ((m:ℝ)*M*Real.exp (-a))  := by sorry
