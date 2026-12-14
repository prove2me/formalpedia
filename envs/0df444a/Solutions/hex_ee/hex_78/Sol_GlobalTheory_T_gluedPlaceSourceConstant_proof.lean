-- Prove2me | solution 1 for GlobalTheory.T.gluedPlaceSourceConstant_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-14T05:33:30.119681+00:00
-- url     : https://prove2.me/submissions/8ce954d4-4274-4252-b5b6-a5db88bd29a9

import Mathlib
import Definitions.hex_80.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GluedPlaceSourceConstantProof
import Definitions.hex_76.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ValueDoubleUnif
import Definitions.hex_28.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GluedPlaceSourceConstantProofStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_98.hex_00.Thm_GlobalTheory_FinPl_sourceExact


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
theorem _root_.solution : ∀ D : D7, GlobalTheory.FinPl.SourceExact D := by
  first | exact @GlobalTheory.FinPl.sourceExact | exact GlobalTheory.FinPl.sourceExact | (intros; apply GlobalTheory.FinPl.sourceExact <;> assumption)
end _root_.GlobalTheory.T
