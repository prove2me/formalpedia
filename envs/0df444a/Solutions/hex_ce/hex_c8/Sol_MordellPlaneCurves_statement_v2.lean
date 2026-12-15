-- Prove2me | solution 1 for MordellPlaneCurves.statement_v2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T03:55:44.935275+00:00
-- url     : https://prove2.me/submissions/01221b01-b5b4-4db4-8fe0-f047c9299a5c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_9e.hex_5a.Def_MordellPlaneCurves_Statement_v2
import Theorems.hex_b8.hex_a2.Thm_EffectiveMordell_statement

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false

open NumberField Module

theorem solution : MordellPlaneCurves.Statement := by
  unfold MordellPlaneCurves.Statement
  unfold MordellPlaneCurves.ExplicitBounds.CurveHeights.mordell_height_max_le
  intro δ K _ _ i G η hδ hG hη x y h
  have hplane := (EffectiveMordell.statement).1
  have h0 := hplane (Module.finrank ℚ K) δ K i G η rfl hδ hG hη ![x, y] (by simpa using h) 0
  have h1 := hplane (Module.finrank ℚ K) δ K i G η rfl hδ hG hη ![x, y] (by simpa using h) 1
  have hx : Common.AbcStatement.absoluteLogHeight (![x, y] 0) =
      Common.AbcStatement.absoluteLogHeight x := by simp
  have hy : Common.AbcStatement.absoluteLogHeight (![x, y] 1) =
      Common.AbcStatement.absoluteLogHeight y := by simp
  rw [hx] at h0
  rw [hy] at h1
  exact max_le h0 h1
