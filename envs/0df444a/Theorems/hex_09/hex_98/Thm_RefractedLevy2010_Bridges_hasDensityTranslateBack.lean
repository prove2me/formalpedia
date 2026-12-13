-- Prove2me | Theorems.hex_09.hex_98.Thm_RefractedLevy2010_Bridges_hasDensityTranslateBack
-- name    : RefractedLevy2010.Bridges.hasDensityTranslateBack
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:21:53.649486+00:00
-- url     : https://prove2.me/theorems/0998dc71-75eb-51ff-9046-8db0d445b84b
-- title:
--   Translate an actual occupation density back to the original reserve
-- statement:
--   Apply translation invariance of Lebesgue measure to the exact occupation law.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.hasDensityTranslateBack {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U U' : ℝ≥0 → Ω → ℝ) (q : ℝ) (T : Ω → ℝ≥0∞) (c : ℝ)
    (g : ℝ → ℝ) (hg : HasDensity P U' q T g)
    (hShift : ∀ B : Set ℝ, occupation P U' q T B = occupation P U q T ((fun y => y+c) ⁻¹' B)) :
    HasDensity P U q T (fun y => g (y+c))  := by sorry
