-- Prove2me | solution 1 for GlobalTheory.T.vertical_h2_injective_three_universe_pairs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:11:51.763462+00:00
-- url     : https://prove2.me/submissions/d11e6bb1-8590-4efa-b7a8-d955fdef1e38

import Mathlib
import Definitions.hex_eb.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalH2InjectiveAllUniverses
import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_ac.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalH2InjectiveAllUniversesStatement
import Theorems.hex_4f.hex_9d.Thm_GlobalTheory_CxCoh_vertical_h2_injective_universes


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
theorem _root_.solution : VertHas.{1,1} (fun m ↦ Function.Injective m.h2) ∧ VertHas.{1,0} (fun m ↦ Function.Injective m.h2) ∧ VertHas.{0,0} (fun m ↦ Function.Injective m.h2) := by
  first | exact @GlobalTheory.CxCoh.vertical_h2_injective_universes | exact GlobalTheory.CxCoh.vertical_h2_injective_universes | (intros; apply GlobalTheory.CxCoh.vertical_h2_injective_universes <;> assumption)
end _root_.GlobalTheory.T
