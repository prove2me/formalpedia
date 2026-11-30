-- Prove2me | Theorems.hex_1e.hex_bb.Thm_BookProof_NonnegSemigroup_expNeg_add
-- name    : BookProof.NonnegSemigroup.expNeg_add
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-25T14:35:41.902643+00:00
-- url     : https://prove2.me/theorems/1ebb6435-4cfb-4120-b6ef-9930d38eac5b
-- title:
--   `BookProof.NonnegSemigroup.expNeg_add` (A : F →L[ℂ] F) (s t : ℝ) : expNeg A (s + t) = expNeg A s * expNeg A t
-- statement:
--   Prove the following Lean 4 theorem from `ChapterNonnegSemigroup`.
--
--   `BookProof.NonnegSemigroup.expNeg_add` (A : F →L[ℂ] F) (s t : ℝ) : expNeg A (s + t) = expNeg A s * expNeg A t
--
--   Formalization note: Lean 4 identifier `BookProof.NonnegSemigroup.expNeg_add`.

-- Generated from ChapterNonnegSemigroup.lean — theorem BookProof.NonnegSemigroup.expNeg_add
import Definitions.hex_3c.hex_8f.Def_ChapterClosureUniqueness
import Definitions.hex_65.hex_91.Def_ChapterPositiveSquareRootUnique
import Definitions.hex_3e.hex_94.Def_ChapterNonnegResolvent
import Definitions.hex_30.hex_c1.Def_ChapterNonnegUnitaryGroup
import Mathlib
import Definitions.hex_09.hex_a6.Def_ChapterNonnegSemigroup



open BookProof.ClosureUniqueness
open Filter Topology NormedSpace
open scoped InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem BookProof.NonnegSemigroup.expNeg_add (A : F →L[ℂ] F) (s t : ℝ) :
    expNeg A (s + t) = expNeg A s * expNeg A t := by sorry
