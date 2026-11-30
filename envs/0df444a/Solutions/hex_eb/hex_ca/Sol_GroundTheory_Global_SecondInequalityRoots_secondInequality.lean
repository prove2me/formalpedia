-- Prove2me | solution 1 for GroundTheory.Global.SecondInequalityRoots.secondInequality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:35:57.292002+00:00
-- url     : https://prove2.me/submissions/31281989-0b6c-4ead-a848-481037b97d20

import Mathlib
import Definitions.hex_1d.hex_a8.Def_GroundTheory_GlobalFields_SecondInequality_PrimeDegree
import Definitions.hex_ff.hex_f9.Def_GroundTheory_GlobalFields_SecondInequality_Reduction
import Theorems.hex_08.hex_41.Thm_GroundTheory_Global_SecondInequalityRoots_index_le_of_finrank_eq
import Theorems.hex_5a.hex_ba.Thm_GroundTheory_Global_enatCard_quotient_le_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField Module IntermediateField
universe u
namespace GroundTheory.Global
namespace SecondInequalityRoots
theorem _root_.solution (hR : SecondInequalityRoots.{u}) :
    SecondInequality.{u} := by
  intro K L _ _ _ _ _ _ _
  exact (enatCard_quotient_le_iff _ _).2 (hR.index_le_of_finrank_eq _ K L rfl)
end SecondInequalityRoots
end GroundTheory.Global
