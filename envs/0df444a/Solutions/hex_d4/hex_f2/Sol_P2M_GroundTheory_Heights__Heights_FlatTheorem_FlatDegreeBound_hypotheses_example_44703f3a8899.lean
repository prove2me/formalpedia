-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlatTheorem_FlatDegreeBound_hypotheses_example_44703f3a8899
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T20:14:32.342152+00:00
-- url     : https://prove2.me/submissions/95b36b9c-3155-4828-8319-b1d97714565c

import Mathlib
import Definitions.hex_34.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_FlatDegree_Statements

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlatTheorem
open Matrix NumberField
namespace GroundTheory.Heights₂.Heights.FlatTheorem
namespace FlatDegreeBound
theorem _root_.solution :
    let c : ℝ := -((((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) / 2 * 1 +
        ((1 : ℕ) : ℝ) * (2 * Real.log (rootDiscr ℚ) -
          Real.log (rootDiscr (CyclotomicField 4 ℚ))))
    c = -((((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) / 2 * 1 +
        ((1 : ℕ) : ℝ) * (2 * Real.log (rootDiscr ℚ) -
          Real.log (rootDiscr (CyclotomicField 4 ℚ)))) := rfl
end FlatDegreeBound
end GroundTheory.Heights₂.Heights.FlatTheorem
