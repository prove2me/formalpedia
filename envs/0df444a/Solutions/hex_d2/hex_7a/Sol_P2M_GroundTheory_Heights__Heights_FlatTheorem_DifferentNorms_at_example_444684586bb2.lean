-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlatTheorem_DifferentNorms_at_example_444684586bb2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:26:14.300116+00:00
-- url     : https://prove2.me/submissions/7889c4c6-e1e0-4980-87a8-7b736557238e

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
namespace DifferentNorms
theorem _root_.solution (h : DifferentNorms.Statement) :
    (Ideal.absNorm (differentIdeal (𝓞 ℚ) (𝓞 (CyclotomicField 4 ℚ))) : ℝ) ^
        ((Module.finrank ℚ (CyclotomicField 4 ℚ) : ℝ)⁻¹) =
      rootDiscr (CyclotomicField 4 ℚ) / rootDiscr ℚ :=
  (h ℚ (CyclotomicField 4 ℚ)).1
end DifferentNorms
end GroundTheory.Heights₂.Heights.FlatTheorem
