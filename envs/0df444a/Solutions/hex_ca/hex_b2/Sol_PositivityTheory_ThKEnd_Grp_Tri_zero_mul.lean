-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Grp.Tri.zero_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:32:44.672024+00:00
-- url     : https://prove2.me/submissions/72d5e3c4-cb41-427b-9de2-ab3c66193b15

import Mathlib
import Definitions.hex_62.hex_08.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryRationalPointsCountableDiscreteFundDomain
import Definitions.hex_13.hex_09.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_KerCocompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Grp
open MeasureTheory Matrix
open scoped Pointwise ENNReal
variable {A R n : Type} [CommRing A] [Invertible (2 : A)] [CommRing R] [Algebra A R] [Fintype n] [DecidableEq n]
  {c : R →ₐ[A] R} {J e f : Matrix n n R}
namespace PositivityTheory.ThKEnd.Grp
namespace Tri
theorem _root_.solution {x y : Matrix n n R} (hx : x * f = 0) (hy : Tri e f y) : x * y = 0 := by
  rw [← hy.h3, ← Matrix.mul_assoc, hx, Matrix.zero_mul]
end Tri
end PositivityTheory.ThKEnd.Grp
