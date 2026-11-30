-- Prove2me | solution 1 for BookProof.NonnegSemigroup.approxS_add
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-25T15:08:29.18327+00:00
-- url     : https://prove2.me/submissions/90f47aac-0fda-4cf1-a87b-0f255891c248

-- Generated from ChapterNonnegSemigroup.lean — solution of BookProof.NonnegSemigroup.approxS_add
import Mathlib
import Definitions.hex_09.hex_a6.Def_ChapterNonnegSemigroup
import Theorems.hex_1e.hex_bb.Thm_BookProof_NonnegSemigroup_expNeg_add
import Definitions.hex_3c.hex_8f.Def_ChapterClosureUniqueness
import Definitions.hex_65.hex_91.Def_ChapterPositiveSquareRootUnique
import Definitions.hex_3e.hex_94.Def_ChapterNonnegResolvent
import Definitions.hex_30.hex_c1.Def_ChapterNonnegUnitaryGroup
open BookProof.NonnegSemigroup




open BookProof.ClosureUniqueness BookProof.PositiveSquareRoot BookProof.NonnegResolvent
open BookProof.NonnegUnitaryGroup
open Filter Topology NormedSpace
open scoped InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable {T : Submodule ℂ (F × F)}

set_option maxHeartbeats 1000000 in
theorem solution (hT : IsNonnegSelfAdjoint T) (n : ℕ) (s t : ℝ) :
    approxS hT n (s + t) = approxS hT n s * approxS hT n t := expNeg_add _ s t
