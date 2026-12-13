-- Prove2me | Theorems.hex_13.hex_e8.Thm_RefractedLevy2010_Bridges_rationalSolutionExtension
-- name    : RefractedLevy2010.Bridges.rationalSolutionExtension
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T11:32:00.423907+00:00
-- url     : https://prove2.me/theorems/13e8d4fb-f465-5a47-8e16-7401f48f90ad
-- title:
--   Extend rational initial-state refraction solutions to every real reserve
-- statement:
--   Take the increasing supremum over rational starting reserves below the given value. The strict threshold rate passes to the limit from below by dominated convergence.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open MeasureTheory Set Filter
open scoped Topology
noncomputable section

theorem RefractedLevy2010.Bridges.rationalSolutionExtension (F : ℝ → ℝ) (V : ℚ → ℝ → ℝ) (hVm : ∀ r, Measurable (V r))
    (δ b : ℝ) (hδ : 0 ≤ δ)
    (heq : ∀ r : ℚ, ∀ t ≥ 0, V r t = (r : ℝ) + F t -
      δ * ∫ s in (0 : ℝ)..t, if b < V r s then (1 : ℝ) else 0)
    (hMon : ∀ t ≥ 0, Monotone (fun r : ℚ => V r t)) :
    ∀ x : ℝ, let U : ℝ → ℝ := fun t =>
        if 0 ≤ t then sSup {z | ∃ r : ℚ, (r : ℝ) < x ∧ V r t = z} else 0
      Measurable U ∧
        (∀ t ≥ 0, U t = x + F t - δ * ∫ s in (0 : ℝ)..t, if b < U s then (1 : ℝ) else 0)  := by sorry
