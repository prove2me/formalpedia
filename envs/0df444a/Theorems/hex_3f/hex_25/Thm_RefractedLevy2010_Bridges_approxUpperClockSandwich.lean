-- Prove2me | Theorems.hex_3f.hex_25.Thm_RefractedLevy2010_Bridges_approxUpperClockSandwich
-- name    : RefractedLevy2010.Bridges.approxUpperClockSandwich
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:22:39.099114+00:00
-- url     : https://prove2.me/theorems/3f254e3f-f496-522a-982b-3c39dac2476c
-- title:
--   Uniformly close paths sandwich truncated upper clocks
-- statement:
--   Every strict hit of the perturbed path implies a strict hit of the limiting path at the lower nearby level; reverse the comparison for the upper nearby level.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open Set RefractedLevy2010
open scoped NNReal ENNReal
noncomputable section

theorem RefractedLevy2010.Bridges.approxUpperClockSandwich {Ω : Type*} (U V : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (K : ℝ≥0) (a ε : ℝ) (h : ∀ t ≤ K, |V t ω-U t ω| ≤ ε) :
    min (upper U (a-ε) ω) (K : ℝ≥0∞) ≤ min (upper V a ω) (K : ℝ≥0∞) ∧
    min (upper V a ω) (K : ℝ≥0∞) ≤ min (upper U (a+ε) ω) (K : ℝ≥0∞)  := by sorry
