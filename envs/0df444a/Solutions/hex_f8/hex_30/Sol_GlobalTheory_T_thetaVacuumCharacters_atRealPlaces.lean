-- Prove2me | solution 1 for GlobalTheory.T.thetaVacuumCharacters_atRealPlaces
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:08:52.090413+00:00
-- url     : https://prove2.me/submissions/0420f415-f48a-420a-99b1-40612a9c52c6

import Mathlib
import Definitions.hex_b7.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaVacuumCharactersAtRealPlaces
import Definitions.hex_6b.hex_2d.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RaisingLoweringOperators
import Definitions.hex_fa.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaVacuumCharactersAtRealPlacesStatement
import Theorems.hex_dc.hex_89.Thm_GlobalTheory_vacChar_of_record


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ D : D7, GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators.VacChar D := by
  first | exact @GlobalTheory.vacChar_of_record | exact GlobalTheory.vacChar_of_record | (intros; apply GlobalTheory.vacChar_of_record <;> assumption)
end _root_.GlobalTheory.T
