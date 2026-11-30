-- Prove2me | solution 1 for GlobalTheory.MeanTop.Inhab.shifts_proper
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:50:38.403448+00:00
-- url     : https://prove2.me/submissions/383ae3ab-96fa-4d29-9da5-79ba09b4c242

import Mathlib
import Definitions.hex_0d.hex_31.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_SlopeBoundOfConditionsWithErrorForFrames
import Definitions.hex_33.hex_a2.Def_Formalism_SharpRestriction_Divisibility_WeightThresholdDefs
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_8c.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLimDeg
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_31.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DividedWeightUnique

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.L2.Indef.Tree NumberField
noncomputable section
open GlobalTheory GlobalTheory.MeanTop GlobalTheory.MeanTop.Inhab
open Filter Topology
namespace GlobalTheory.MeanTop.Inhab
theorem _root_.solution : shifts.Proper := fun p hp => by
  obtain rfl : p = 2 := Finset.mem_singleton.mp hp
  exact ⟨Nat.prime_two, zero_le_one⟩
end GlobalTheory.MeanTop.Inhab
