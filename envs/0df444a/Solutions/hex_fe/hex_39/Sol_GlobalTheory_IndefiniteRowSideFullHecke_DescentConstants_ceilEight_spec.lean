-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.DescentConstants.ceilEight_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:07:36.358669+00:00
-- url     : https://prove2.me/submissions/62e15790-a844-4114-a076-6b2e9fb381e6

import Mathlib
import Definitions.hex_5b.hex_a3.Def_Formalism_SharpRestriction_Divisibility_PlaceRankTwoOne
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_80.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_TableDegreeElevenProduct
import Definitions.hex_5a.hex_7c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_DescentConstants

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.DescentConstants
open Formalism.BasicNotions Formalism.MainNotions Finset
namespace GlobalTheory.IndefiniteRowSideFullHecke.DescentConstants
theorem _root_.solution (n : ℕ) : 8 ∣ ceilEight n ∧ n ≤ ceilEight n ∧ ∀ a, 8 ∣ a → n ≤ a → ceilEight n ≤ a := by
  unfold ceilEight
  refine ⟨⟨_, rfl⟩, by omega, fun a ha h => by omega⟩
end GlobalTheory.IndefiniteRowSideFullHecke.DescentConstants
