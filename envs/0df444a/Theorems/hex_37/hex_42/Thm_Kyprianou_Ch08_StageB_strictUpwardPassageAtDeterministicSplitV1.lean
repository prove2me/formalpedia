-- Prove2me | Theorems.hex_37.hex_42.Thm_Kyprianou_Ch08_StageB_strictUpwardPassageAtDeterministicSplitV1
-- name    : Kyprianou.Ch08.StageB.strictUpwardPassageAtDeterministicSplitV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T11:43:08.494703+00:00
-- url     : https://prove2.me/theorems/37427fce-85d5-51c2-9901-3c254ea38857
-- title:
--   Splitting a strict crossing at an observation time
-- statement:
--   A path can exceed a level at a positive time precisely when it crosses by the observation time or the shifted future path crosses the remaining gap. A crossing by the observation time bounds the strict passage clock by that time.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A

open Set Kyprianou.Ch08
open scoped NNReal

/-- Putting the observation time itself on the early side avoids needing any
assumption about the boundary value when the infimum is not attained. -/

theorem Kyprianou.Ch08.StageB.strictUpwardPassageAtDeterministicSplitV1 {Ω : Type} (X : ℝ≥0 → Ω → ℝ) (ω : Ω) (a : ℝ) (t : ℝ≥0) :
    let early := ∃ u : ℝ≥0, 0 < u ∧ u ≤ t ∧ a < X u ω
    let shifted := fun (u : ℝ≥0) (z : Ω) => X (t + u) z - X t z
    (early → tauPlus X a ω ≤ (t : WithTop ℝ≥0)) ∧
      (tauPlus X a ω ≠ ⊤ ↔ early ∨ tauPlus shifted (a - X t ω) ω ≠ ⊤) := by sorry
