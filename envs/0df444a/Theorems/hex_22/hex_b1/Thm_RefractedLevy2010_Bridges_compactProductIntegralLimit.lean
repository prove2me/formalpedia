-- Prove2me | Theorems.hex_22.hex_b1.Thm_RefractedLevy2010_Bridges_compactProductIntegralLimit
-- name    : RefractedLevy2010.Bridges.compactProductIntegralLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:52:57.286527+00:00
-- url     : https://prove2.me/theorems/22b18534-d571-51bf-be60-5e83220d2967
-- title:
--   Bounded product convergence on a compact interval
-- statement:
--   Apply dominated convergence in the finite interval restriction after multiplying the pointwise limits.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open MeasureTheory Set Filter
open scoped Topology
noncomputable section

theorem RefractedLevy2010.Bridges.compactProductIntegralLimit (F G : ℕ → ℝ → ℝ) (f g : ℝ → ℝ) (a b C D : ℝ)
    (hab : a ≤ b) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hFm : ∀ n, Measurable (F n)) (hGm : ∀ n, Measurable (G n))
    (hF : ∀ z ∈ Icc a b, Tendsto (fun n => F n z) atTop (𝓝 (f z)))
    (hG : ∀ z ∈ Icc a b, Tendsto (fun n => G n z) atTop (𝓝 (g z)))
    (hFbound : ∀ᶠ n in atTop, ∀ z ∈ Icc a b, ‖F n z‖ ≤ C)
    (hGbound : ∀ᶠ n in atTop, ∀ z ∈ Icc a b, ‖G n z‖ ≤ D) :
    Tendsto (fun n => ∫ z in a..b,F n z*G n z) atTop (𝓝 (∫ z in a..b,f z*g z))  := by sorry
