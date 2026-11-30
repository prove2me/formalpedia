-- Prove2me | solution 1 for GlobalTheory.T.vertical_h2_surjective_universes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:11:29.713161+00:00
-- url     : https://prove2.me/submissions/d32ee303-9bd5-419c-a6b8-3f780b8b36cc

import Mathlib
import Definitions.hex_f2.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalH2SurjectiveUniverses
import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_00.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalH2SurjectiveUniversesStatement
import Theorems.hex_7c.hex_be.Thm_GlobalTheory_CxCoh_VertSurjTwo_inst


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
theorem _root_.solution : VertHas.{1,1} (fun m ↦ Function.Surjective m.h2) ∧ VertHas.{1,0} (fun m ↦ Function.Surjective m.h2) ∧ VertHas.{0,0} (fun m ↦ Function.Surjective m.h2) := by
  first | exact @GlobalTheory.CxCoh.VertSurjTwo.inst | exact GlobalTheory.CxCoh.VertSurjTwo.inst | (intros; apply GlobalTheory.CxCoh.VertSurjTwo.inst <;> assumption)
end _root_.GlobalTheory.T
