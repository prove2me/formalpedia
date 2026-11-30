-- Prove2me | solution 1 for GlobalTheory.T.embeddingsMatchInfinitePlaces_autInstance
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:44:02.591137+00:00
-- url     : https://prove2.me/submissions/741a3824-636f-4060-999f-a1dc159572b9

import Mathlib
import Definitions.hex_ed.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EmbeddingsMatchInfinitePlacesAutInstance
import Definitions.hex_ec.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowersMulZero
import Definitions.hex_c4.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EmbeddingsMatchInfinitePlacesAutInstanceStatement
import Theorems.hex_b2.hex_84.Thm_GlobalTheory_RadCov_Place_placeMatch


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.RadCov
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (I : AutInst) (xf : I.Gf), PlaceMatch I.φ I.P (frm I (1, xf)) := by
  first | exact @GlobalTheory.RadCov.Place.placeMatch | exact GlobalTheory.RadCov.Place.placeMatch | (intros; apply GlobalTheory.RadCov.Place.placeMatch <;> assumption)
end _root_.GlobalTheory.T
