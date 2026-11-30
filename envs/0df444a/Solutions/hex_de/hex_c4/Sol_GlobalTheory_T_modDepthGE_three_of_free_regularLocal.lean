-- Prove2me | solution 1 for GlobalTheory.T.modDepthGE_three_of_free_regularLocal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:37:57.621183+00:00
-- url     : https://prove2.me/submissions/7f0d4f53-f56e-4e85-b1a2-ebe0c62b399a

import Mathlib
import Definitions.hex_d0.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModDepthGEThreeOfFreeRegularLocal
import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
import Definitions.hex_c2.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModDepthGEThreeOfFreeRegularLocalStatement
import Theorems.hex_07.hex_d8.Thm_GlobalTheory_modDepthGE_three_of_free_of_isRegularLocalRing


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsRegularLocalRing R], 3 ≤ ringKrullDim R → ∀ (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Free R M] [Nontrivial M], ReciprocityTheory.CA.ModDepthGE R M 3 := by
  first | exact @GlobalTheory.modDepthGE_three_of_free_of_isRegularLocalRing | exact GlobalTheory.modDepthGE_three_of_free_of_isRegularLocalRing | (intros; apply GlobalTheory.modDepthGE_three_of_free_of_isRegularLocalRing <;> assumption)
end _root_.GlobalTheory.T
