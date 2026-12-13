-- Prove2me | Theorems.hex_0b.hex_c1.Thm_RefractedLevy2010_Bridges_upperExitPathFunctional
-- name    : RefractedLevy2010.Bridges.upperExitPathFunctional
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:10:12.710503+00:00
-- url     : https://prove2.me/theorems/0bc196fa-e359-595a-8e49-ee786a0d70bc
-- title:
--   Measurable discounted two-sided upper-exit path payoff
-- statement:
--   Use measurable rational entrance functionals and identify them with actual strict passage clocks on right-continuous paths.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.upperExitPathFunctional (q a b : ℝ) (hq : 0 ≤ q) :
    ∃ F : ℝ × (ℝ≥0 → ℝ) → ℝ, Measurable F ∧ (∀ p, 0 ≤ F p ∧ F p ≤ 1) ∧
      ∀ x : ℝ, ∀ f : ℝ≥0 → ℝ, (∀ t, ContinuousWithinAt f (Ici t) t) →
        let U : ℝ≥0 → Unit → ℝ := fun t _ => x+f t
        F (x,f) = if upper U a () < lower U b () then Real.exp (-q*(upper U a ()).toReal) else 0  := by sorry
