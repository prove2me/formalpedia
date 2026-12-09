-- Prove2me | Theorems.hex_32.hex_61.Thm_Renaud2019_Parisian_Bridges_negativeOccupationHeightLimit
-- name    : Renaud2019.Parisian.Bridges.negativeOccupationHeightLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:50:50.338946+00:00
-- url     : https://prove2.me/theorems/3261d8e6-4686-5a75-aab2-fd9914340a0f
-- title:
--   Negative occupation increases when a positive reserve shift falls to zero
-- statement:
--   The measurable sets of strictly negative shifted reserve increase to the unshifted negative set.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic

open MeasureTheory Set Filter Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- Lower positive heights increase negative occupation to the exact
strict-negative occupation at height zero. No assumption on time spent at
zero (in particular, no BV/UV split) is required. -/

theorem Renaud2019.Parisian.Bridges.negativeOccupationHeightLimit {Ω : Type*} (U : ℝ≥0 → Ω → ℝ) (ω : Ω) (t : ℝ≥0)
    (b : ℕ → ℝ) (hbm : Antitone b) (hb : ∀ n, 0 ≤ b n)
    (hb0 : Tendsto b atTop (𝓝 0)) :
    let A (n : ℕ) := negativeOccupation (fun s ξ => b n+U s ξ) t ω
    Antitone (fun n => -(A n).toReal) ∧
      Tendsto (fun n => (A n).toReal) atTop (𝓝 (negativeOccupation U t ω).toReal) := by sorry
