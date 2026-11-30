-- Prove2me | solution 1 for Formalism.MainNotions.G.ExtremalProjector.restKill
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:15:51.530867+00:00
-- url     : https://prove2.me/submissions/66ae1d08-ee8e-4de4-a036-6d87858572b9

import Definitions.hex_3c.hex_bb.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_ProjectorCoeffSuccIndex
import Definitions.hex_34.hex_71.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_CommPow
import Definitions.hex_04.hex_da.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_ProjectorFactorMemWeightSpace
import Theorems.hex_4e.hex_09.Thm_Formalism_MainNotions_G_ExtremalProjector_raising_projector_factor_commute
import Theorems.hex_f4.hex_21.Thm_Formalism_MainNotions_G_ExtremalProjector_restNil


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ExtremalProjector
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory
namespace Formalism.MainNotions.G.ExtremalProjector
theorem _root_.solution : RestKill := by
  intro K V _ _ _ _ _ n E hE a b hab ν s hs T hT x hx
  have hnil := restNil K V n E hE a b hab T hT
  rw [raising_projector_factor_commute hE hab ν s T hnil x hx]
  have h0 : ((s : K) - ((ν a : K) - (ν b : K)) - 1) = 0 := by
    have h1 : ((s : ℤ) : K) = ((ν a - ν b + 1 : ℤ) : K) := by rw [hs]
    push_cast at h1
    rw [h1]
    ring
  rw [h0, zero_div, zero_smul]
end Formalism.MainNotions.G.ExtremalProjector
