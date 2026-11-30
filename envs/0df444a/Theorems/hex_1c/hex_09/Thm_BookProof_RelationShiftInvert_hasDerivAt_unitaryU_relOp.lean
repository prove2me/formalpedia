-- Prove2me | Theorems.hex_1c.hex_09.Thm_BookProof_RelationShiftInvert_hasDerivAt_unitaryU_relOp
-- name    : BookProof.RelationShiftInvert.hasDerivAt_unitaryU_relOp
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-04T22:57:06.462848+00:00
-- url     : https://prove2.me/theorems/1c09c616-28dd-4c74-9e02-99e6d12258df
-- title:
--   `BookProof.RelationShiftInvert.hasDerivAt_unitaryU_relOp` (hT : IsNonnegSelfAdjoint T) (hsv : ∀ w : F, ((0 : F), w) ∈ T → w = 0) (x : relDomain T) (t : ℝ) : HasDerivAt (fun s : ℝ =
-- statement:
--   Prove the following Lean 4 theorem from `ChapterRelationShiftInvert`.
--
--   `BookProof.RelationShiftInvert.hasDerivAt_unitaryU_relOp` (hT : IsNonnegSelfAdjoint T) (hsv : ∀ w : F, ((0 : F), w) ∈ T → w = 0) (x : relDomain T) (t : ℝ) : HasDerivAt (fun s : ℝ => unitaryU hT hsv s (x : F)) ((-Complex.I) • unitaryU hT hsv t (relOp hsv x)) t
--
--   Formalization note: Lean 4 identifier `BookProof.RelationShiftInvert.hasDerivAt_unitaryU_relOp`.

-- Generated from ChapterRelationShiftInvert.lean — theorem BookProof.RelationShiftInvert.hasDerivAt_unitaryU_relOp
import Definitions.hex_65.hex_91.Def_ChapterPositiveSquareRootUnique
import Definitions.hex_97.hex_c0.Def_ChapterNonnegSquareRoot
import Definitions.hex_3e.hex_94.Def_ChapterNonnegResolvent
import Definitions.hex_30.hex_c1.Def_ChapterNonnegUnitaryGroup
import Definitions.hex_ac.hex_ad.Def_ChapterComplexShiftCore
import Mathlib
import Definitions.hex_0b.hex_24.Def_ChapterRelationShiftInvert



open BookProof.PositiveSquareRoot
open BookProof.HashimotoShiftInvert
open BookProof.NonnegUnitaryGroup

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable {T T₁ T₂ : Submodule ℂ (F × F)}

theorem BookProof.RelationShiftInvert.hasDerivAt_unitaryU_relOp (hT : IsNonnegSelfAdjoint T)
    (hsv : ∀ w : F, ((0 : F), w) ∈ T → w = 0) (x : relDomain T) (t : ℝ) :
    HasDerivAt (fun s : ℝ => unitaryU hT hsv s (x : F))
      ((-Complex.I) • unitaryU hT hsv t (relOp hsv x)) t := by sorry
