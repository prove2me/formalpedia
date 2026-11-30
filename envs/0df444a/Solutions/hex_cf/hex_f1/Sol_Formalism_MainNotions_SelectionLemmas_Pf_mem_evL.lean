-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.mem_evL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:26:21.195376+00:00
-- url     : https://prove2.me/submissions/b27ef2b5-788d-4846-8861-e8b1bfab364c

import Definitions.hex_6b.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_ThresholdPowerBoundOfCounts
import Definitions.hex_59.hex_06.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_OldestLetterInSegment

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {n' r : ℕ} [NeZero n'] [NeZero r]
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution (F : Frames n' r) (j x z : ℤ) : z ∈ evL F j x ↔ z ∈ F.letters j ∧ Even z ∧ z < x := by
  classical
  unfold evL
  rw [Finset.mem_sort, Finset.mem_filter]
end Formalism.MainNotions.SelectionLemmas.Pf
