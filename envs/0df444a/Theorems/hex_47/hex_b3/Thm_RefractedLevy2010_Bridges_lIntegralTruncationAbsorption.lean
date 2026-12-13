-- Prove2me | Theorems.hex_47.hex_b3.Thm_RefractedLevy2010_Bridges_lIntegralTruncationAbsorption
-- name    : RefractedLevy2010.Bridges.lIntegralTruncationAbsorption
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:05:29.330216+00:00
-- url     : https://prove2.me/theorems/47b3e4da-d3de-5834-b0ad-32256c2df4eb
-- title:
--   Uniform finite bound by compact absorption of truncated nonnegative integrals
-- statement:
--   Uniform finite bound by compact absorption of truncated nonnegative integrals.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section

theorem RefractedLevy2010.Bridges.lIntegralTruncationAbsorption (g : ℝ → ℝ≥0∞) (b : ℝ) (α β C : ℝ≥0∞)
    (ha : α≠⊤) (hab : β<α) (hC : C≠⊤)
    (hFin : ∀ t≥b,(∫⁻ z in Ioc b t,g z)<⊤)
    (h : ∀ t≥b,α*(∫⁻ z in Ioc b t,g z) ≤ C+β*(∫⁻ z in Ioc b t,g z)) :
    (∫⁻ z in Ioi b,g z)<⊤  := by sorry
