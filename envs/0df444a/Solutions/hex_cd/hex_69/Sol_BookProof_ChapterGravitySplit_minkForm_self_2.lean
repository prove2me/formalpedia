-- Prove2me | solution 2 for BookProof.ChapterGravitySplit.minkForm_self
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:56:21.746761+00:00
-- url     : https://prove2.me/submissions/19461e2a-1213-406e-8e96-f28d6c76d508

-- Generated from ChapterGravitySplit.lean — theorem BookProof.ChapterGravitySplit.minkForm_self
import Definitions.hex_8c.hex_c4.Def_ChapterGravityTimeProj
import Mathlib
import Definitions.hex_fc.hex_45.Def_ChapterGravitySplit
import Definitions.hex_2d.hex_94.Def_ChapterGravityProjector
open BookProof.ChapterGravityProjector
open BookProof.ChapterGravitySplit



open Matrix
open scoped BigOperators
open BookProof.ChapterGravityProjector
open BookProof.ChapterGravityTimeProj
theorem solution (x : Fin 4 → ℝ) : minkForm x x = minkSq x := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | (ext; simp) | simp | ring | omega
