-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.expFact_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:27:54.480258+00:00
-- url     : https://prove2.me/submissions/d8c4b69c-3787-4500-968f-e2d0f640da4a

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
variable {K : Type*} [Field K] {σ : Type*}
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution (m : σ →₀ ℕ) : expFact m ≠ 0 := by
  unfold expFact
  exact Finset.prod_ne_zero_iff.2 fun k _ => Nat.factorial_ne_zero _
end Formalism.MainNotions.G.Joints
