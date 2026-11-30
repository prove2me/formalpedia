-- Prove2me | solution 1 for GlobalTheory.T.forget_positive_h2_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:31:29.956133+00:00
-- url     : https://prove2.me/submissions/8a6fc41e-3357-4c5c-bdf1-e3bbe870792b

import Mathlib
import Definitions.hex_86.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ForgetPositiveH2Bijective
import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_2d.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ForgetPositiveH2BijectiveStatement
import Theorems.hex_34.hex_e6.Thm_GlobalTheory_CxCoh_fnMap_h2_bijective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory.CxCoh
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (C : Type 1) [Category.{0} C] (K : Cx C), K.M1.Ac1 → K.M1.Ac2 → K.M2.Ac0 → K.M2.Ac1 → K.M3.Ac0 → Function.Bijective K.fnMap.h2 := by
  first | exact @GlobalTheory.CxCoh.fnMap_h2_bijective | exact GlobalTheory.CxCoh.fnMap_h2_bijective | (intros; apply GlobalTheory.CxCoh.fnMap_h2_bijective <;> assumption)
end _root_.GlobalTheory.T
