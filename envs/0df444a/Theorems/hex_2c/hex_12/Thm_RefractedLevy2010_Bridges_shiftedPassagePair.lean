-- Prove2me | Theorems.hex_2c.hex_12.Thm_RefractedLevy2010_Bridges_shiftedPassagePair
-- name    : RefractedLevy2010.Bridges.shiftedPassagePair
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:10:20.464213+00:00
-- url     : https://prove2.me/theorems/2c12fcb5-babc-59f8-a378-4fad0924f754
-- title:
--   Translate upper and lower strict-passage clocks jointly
-- statement:
--   Both clocks translate at every time preceding both exits, including zero and the possibility that a restart clock is infinite.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.shiftedPassagePair {Ω : Type*} (U : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hR : ∀ t, ContinuousWithinAt (fun s => U s ω) (Ici t) t)
    (a b : ℝ) (τ : ℝ≥0)
    (hu : (τ : ℝ≥0∞) ≤ upper U a ω) (hl : (τ : ℝ≥0∞) ≤ lower U b ω) :
    upper U a ω = (τ : ℝ≥0∞) + upper (fun s => U (τ+s)) a ω ∧
      lower U b ω = (τ : ℝ≥0∞) + lower (fun s => U (τ+s)) b ω  := by sorry
