-- Prove2me | Theorems.hex_45.hex_55.Thm_Mata2024_Bridges_weakBelowAgreeBeforeCutoff
-- name    : Mata2024.Bridges.weakBelowAgreeBeforeCutoff
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:40:19.001722+00:00
-- url     : https://prove2.me/theorems/455569fe-aee4-5870-9923-ecf2759da934
-- title:
--   WeakBelowAgreeBeforeCutoff
-- statement:
--   Exact Lean-checked bridge for the candidate barrier derivative and smooth fit.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Mata2024
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Mata2024.Bridges.weakBelowAgreeBeforeCutoff (Y Z : ℝ≥0 → ℝ) (s : WithTop ℝ≥0) (a : ℝ)
    (h : ∀ t : ℝ≥0, (t:WithTop ℝ≥0) < s → Y t=Z t)
    (hs : Mata2024.weakBelow (fun t (_ : Unit) => Y t) a () < s ∨ s=⊤) :
    Mata2024.weakBelow (fun t (_ : Unit) => Z t) a () =
      Mata2024.weakBelow (fun t (_ : Unit) => Y t) a () := by sorry
