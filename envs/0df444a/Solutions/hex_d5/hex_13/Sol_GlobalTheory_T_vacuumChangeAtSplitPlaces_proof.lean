-- Prove2me | solution 1 for GlobalTheory.T.vacuumChangeAtSplitPlaces_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T00:14:18.044267+00:00
-- url     : https://prove2.me/submissions/744786b0-35a9-44d5-b856-8ae388857dd3

import Mathlib
import Definitions.hex_7b.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_VacuumChangeAtSplitPlacesProof
import Definitions.hex_55.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SmallPair
import Definitions.hex_0a.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_VacuumChangeAtSplitPlacesProofStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_7f.hex_4c.Thm_GlobalTheory_FinPl_RebaseProof_rebaseAll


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
theorem _root_.solution : ∀ D : D7, GlobalTheory.FinPl.RebaseAll D := by
  first | exact @GlobalTheory.FinPl.RebaseProof.rebaseAll | exact GlobalTheory.FinPl.RebaseProof.rebaseAll | (intros; apply GlobalTheory.FinPl.RebaseProof.rebaseAll <;> assumption)
end _root_.GlobalTheory.T
