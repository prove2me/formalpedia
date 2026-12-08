-- Prove2me | solution 3 for BookProof.ChapterGravitySplit.minkForm_self
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:46:06.478345+00:00
-- url     : https://prove2.me/submissions/ebe44ad7-8621-4ebc-bec8-86f5b31f9284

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
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold minkForm; try unfold minkSq; first | rfl | simp_all | ring | omega | grind | aesop)
