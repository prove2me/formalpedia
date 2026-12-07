-- Prove2me | solution 2 for BookProof.ChapterConditional.pJoint_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:00:53.756508+00:00
-- url     : https://prove2.me/submissions/e8253c65-f277-4494-af3f-7847c84fcb2c

-- Generated from ChapterConditional.lean — theorem BookProof.ChapterConditional.pJoint_nonneg
import Mathlib
import Definitions.hex_6a.hex_2e.Def_ChapterConditional
open BookProof.ChapterConditional


open scoped BigOperators Matrix
open Finset


variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
variable {𝕜 : Type*} [RCLike 𝕜]
theorem solution (B : Matrix Y X 𝕜) (x : X) (y : Y) : 0 ≤ pJoint B x y := by 
  first | positivity | exact abs_nonneg _ | exact norm_nonneg _ | exact sq_nonneg _ | exact Real.sqrt_nonneg _ | exact Finset.sum_nonneg (fun _ _ => by positivity) | exact tsum_nonneg (fun _ => by positivity)
