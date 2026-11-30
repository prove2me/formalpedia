-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.highest_vector_integrality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:47:45.287354+00:00
-- url     : https://prove2.me/submissions/2ba2c8c3-2bb6-4ff7-974f-9eb02a4f5965

import Definitions.hex_29.hex_7e.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_LoweringSpanLowerDividedPowerMem
import Definitions.hex_6e.hex_39.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_LoweringSpanHighestComponentIntegral
import Theorems.hex_74.hex_1c.Thm_Formalism_MainNotions_G_GLWeightTheory_highest_vector_mem_nabla
import Theorems.hex_f4.hex_af.Thm_Formalism_MainNotions_G_GLWeightTheory_dvr_fraction_field_char_zero_prime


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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution : HighestWeightVectorIntegrality := by
  intro p n' O _ _ _ S hG n _ lam V _ _ _ _ E v hI
  haveI := dvr_fraction_field_char_zero_prime S hG.prime
  exact highest_vector_mem_nabla hI.1 hI.2.2.1
end Formalism.MainNotions.G.GLWeightTheory
