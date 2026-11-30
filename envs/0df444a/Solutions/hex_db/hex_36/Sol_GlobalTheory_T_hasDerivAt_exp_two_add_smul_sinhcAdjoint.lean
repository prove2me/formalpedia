-- Prove2me | solution 1 for GlobalTheory.T.hasDerivAt_exp_two_add_smul_sinhcAdjoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:29:01.863795+00:00
-- url     : https://prove2.me/submissions/cb383b35-bc49-42fc-9626-f056cf4d795a

import Mathlib
import Definitions.hex_c1.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasDerivAtExpTwoAddSmulSinhcAdjoint
import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_cb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousExptPY
import Definitions.hex_26.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasDerivAtExpTwoAddSmulSinhcAdjointStatement
import Theorems.hex_ae.hex_1f.Thm_GlobalTheory_PolarU_hasDerivAt_exp_two_add_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU Matrix MeasureTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p q : ℕ) (Y V : Mat p q) (a b : Ix p q), HasDerivAt (fun t : ℝ => NormedSpace.exp (Y + Y + t • V) a b) ((NormedSpace.exp Y * sAd Y V * NormedSpace.exp Y) a b) 0 := by
  first | exact @GlobalTheory.PolarU.hasDerivAt_exp_two_add_smul | exact GlobalTheory.PolarU.hasDerivAt_exp_two_add_smul | (intros; apply GlobalTheory.PolarU.hasDerivAt_exp_two_add_smul <;> assumption)
end _root_.GlobalTheory.T
