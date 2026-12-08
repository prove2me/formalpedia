-- Prove2me | solution 3 for BookProof.ChapterEulerGenericDensity.density_symm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:22:50.741396+00:00
-- url     : https://prove2.me/submissions/e91694bd-cdaf-4e02-939a-93a6a27abe8c

-- Generated from ChapterEulerGenericDensity.lean — theorem BookProof.ChapterEulerGenericDensity.density_symm
import Mathlib
import Definitions.hex_9a.hex_df.Def_ChapterEulerGenericDensity
open BookProof.ChapterEulerGenericDensity


open scoped Matrix
open Matrix


variable {d : ℕ}
theorem solution (θ : ℝ) (l w : Fin d → ℝ) :
    (Matrix.vecMulVec (eulerVec θ l w) (eulerVec θ l w))ᵀ
      = Matrix.vecMulVec (eulerVec θ l w) (eulerVec θ l w) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Matrix.vecMulVec; try unfold eulerVec; first | rfl | omega | ring | norm_num | simp_all | grind)
