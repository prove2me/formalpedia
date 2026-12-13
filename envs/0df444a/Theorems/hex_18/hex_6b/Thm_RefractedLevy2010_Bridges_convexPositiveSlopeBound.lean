-- Prove2me | Theorems.hex_18.hex_6b.Thm_RefractedLevy2010_Bridges_convexPositiveSlopeBound
-- name    : RefractedLevy2010.Bridges.convexPositiveSlopeBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:52:20.662291+00:00
-- url     : https://prove2.me/theorems/186b7652-78a1-54d0-8f40-0e46a037b91a
-- title:
--   Right derivative bounds a positive secant of a convex function
-- statement:
--   Use monotonicity of secants and the right derivative limit.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open Set Filter
open scoped Topology

theorem RefractedLevy2010.Bridges.convexPositiveSlopeBound (ψ : ℝ → ℝ) (m : ℝ) (hZero : ψ 0 = 0)
    (hc : ConvexOn ℝ (Ici 0) ψ) (hm : HasDerivWithinAt ψ m (Ici 0) 0) :
    Tendsto (fun s : ℝ => ψ s/s) (𝓝[>] 0) (𝓝 m) ∧
      ∀ t ≥ 0, m*t ≤ ψ t  := by sorry
