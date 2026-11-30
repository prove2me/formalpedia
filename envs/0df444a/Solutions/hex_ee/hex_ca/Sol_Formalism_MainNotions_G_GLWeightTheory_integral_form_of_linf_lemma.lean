-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.integral_form_of_linf_lemma
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:58:29.376656+00:00
-- url     : https://prove2.me/submissions/f8044fb0-b0a1-480c-bdd2-f0bf1485d87b

import Definitions.hex_6e.hex_39.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_LoweringSpanHighestComponentIntegral
import Definitions.hex_1f.hex_7a.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_InvariantDenominatorLinftyBound
import Definitions.hex_00.hex_0e.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_LinfAdjointLeEllWtHighest
import Theorems.hex_e3.hex_16.Thm_Formalism_MainNotions_G_GLWeightTheory_restA_of_linf_integrality
import Theorems.hex_e9.hex_fb.Thm_Formalism_MainNotions_G_GLWeightTheory_highest_vector_integrality
import Theorems.hex_6c.hex_9e.Thm_Formalism_MainNotions_G_GLWeightTheory_highest_weight_lattice_of_first_part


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
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h2 : adm2 D) (h : InvariantDenominatorLinftyBound) : NablaDeltaComparisonField D :=
  highest_weight_lattice_of_first_part D (restA_of_linf_integrality D h2 h highest_vector_integrality)
end Formalism.MainNotions.G.GLWeightTheory
