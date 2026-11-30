-- Prove2me | solution 1 for GlobalTheory.T.jump_range_positive_sign_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:35:32.151615+00:00
-- url     : https://prove2.me/submissions/03412cd5-b904-4054-94bb-0c11d651f1c9

import Mathlib
import Definitions.hex_07.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JumpRangePositiveSignPlace
import Definitions.hex_ce.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_StepJumpDirect
import Definitions.hex_74.hex_07.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JumpRangePositiveSignPlaceStatement
import Theorems.hex_cb.hex_b4.Thm_GlobalTheory_Pass_stepJumpDirect_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : StepJumpDirect := by
  first | exact @GlobalTheory.Pass.stepJumpDirect_holds | exact GlobalTheory.Pass.stepJumpDirect_holds | (intros; apply GlobalTheory.Pass.stepJumpDirect_holds <;> assumption)
end _root_.GlobalTheory.T
