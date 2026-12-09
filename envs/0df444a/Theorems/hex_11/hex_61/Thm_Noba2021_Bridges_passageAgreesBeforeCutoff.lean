-- Prove2me | Theorems.hex_11.hex_61.Thm_Noba2021_Bridges_passageAgreesBeforeCutoff
-- name    : Noba2021.Bridges.passageAgreesBeforeCutoff
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:25:10.249396+00:00
-- url     : https://prove2.me/theorems/11617c23-08df-5615-a2d7-bbfd60aa2874
-- title:
--   Strict passage agrees before a later cutoff
-- statement:
--   If two paths agree up to the cutoff and a strict passage happens earlier, their passage times agree.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.passageAgreesBeforeCutoff (Y Z : ℝ≥0 → ℝ) (a : ℝ) (s : WithTop ℝ≥0)
    (h : ∀ t : ℝ≥0, (t:WithTop ℝ≥0) < s → Y t = Z t)
    (hD : firstAbove (fun t (_ : Unit) => Y t) a () < s ∨ s = ⊤) :
    firstAbove (fun t (_ : Unit) => Z t) a () =
      firstAbove (fun t (_ : Unit) => Y t) a () := by sorry
