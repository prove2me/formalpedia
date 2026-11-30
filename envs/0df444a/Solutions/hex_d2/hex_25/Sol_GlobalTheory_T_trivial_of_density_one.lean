-- Prove2me | solution 1 for GlobalTheory.T.trivial_of_density_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:31:15.142614+00:00
-- url     : https://prove2.me/submissions/1d671028-198b-424a-ae9b-1f29311b428e

import Mathlib
import Definitions.hex_69.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivialOfDensityOne
import Mathlib
import Definitions.hex_a0.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_TrivialOfDensityOne
import Definitions.hex_6a.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivialOfDensityOneStatement
import Theorems.hex_ef.hex_6e.Thm_GlobalTheory_DensityOneTriv_trivialOfDensityOne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.IndefiniteRowSideFullHecke.TrivialOfDensityOneCharacters.TrivialOfDensityOne := by
  first | exact @GlobalTheory.DensityOneTriv.trivialOfDensityOne | exact GlobalTheory.DensityOneTriv.trivialOfDensityOne | (intros; apply GlobalTheory.DensityOneTriv.trivialOfDensityOne <;> assumption)
end _root_.GlobalTheory.T
