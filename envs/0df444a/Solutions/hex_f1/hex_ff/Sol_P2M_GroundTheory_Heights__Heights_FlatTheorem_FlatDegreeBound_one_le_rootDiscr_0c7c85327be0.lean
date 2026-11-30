-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlatTheorem_FlatDegreeBound_one_le_rootDiscr_0c7c85327be0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:22:59.192133+00:00
-- url     : https://prove2.me/submissions/6457cc83-e50c-45e4-9e4b-259601036437

import Mathlib
import Definitions.hex_34.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_FlatDegree_Statements
import Definitions.hex_42.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PFlatDegreeBoundX

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlatTheorem
open NumberField
namespace GroundTheory.Heights₂.Heights.FlatTheorem
namespace FlatDegreeBound
theorem _root_.solution (K : Type) [Field K] [NumberField K] :
    1 ≤ rootDiscr K := by
  rw [rootDiscr_def]
  have h : (1 : ℝ) ≤ ((|discr K| : ℤ) : ℝ) := by
    exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  exact Real.one_le_rpow h (by positivity)
end FlatDegreeBound
end GroundTheory.Heights₂.Heights.FlatTheorem
