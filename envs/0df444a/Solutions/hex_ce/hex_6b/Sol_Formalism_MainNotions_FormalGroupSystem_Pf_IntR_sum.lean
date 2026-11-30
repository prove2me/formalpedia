-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.IntR_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:22:06.746464+00:00
-- url     : https://prove2.me/submissions/12701bd9-6ae1-46d5-ad5a-2aad758e096c

import Definitions.hex_a3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_AllPlacesOfRestrictions
import Definitions.hex_0d.hex_cb.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_OmegaOfTraceDuality
import Definitions.hex_0e.hex_88.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_IntRPsubst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
open Formalism.InvariantFactorPaths.G7 (lgF lamF)
variable {K : Type} [Field K] {R : Subring K}
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution {ι α : Type} (s : Finset α) (f : α → MvPowerSeries ι K) (h : ∀ a ∈ s, IntR R (f a)) :
    IntR R (∑ a ∈ s, f a) := by
  intro n
  rw [map_sum]
  exact R.sum_mem fun a ha => h a ha n
end Formalism.MainNotions.FormalGroupSystem.Pf
