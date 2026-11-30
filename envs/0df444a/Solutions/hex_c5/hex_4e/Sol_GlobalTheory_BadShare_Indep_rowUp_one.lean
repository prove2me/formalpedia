-- Prove2me | solution 1 for GlobalTheory.BadShare.Indep.rowUp_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:55:03.546809+00:00
-- url     : https://prove2.me/submissions/b5d6398a-ff3e-4555-8770-332cc1a387ee

import Mathlib
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
import Definitions.hex_bb.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WhittakerTranslatesCornerLinearIndependent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Classical GlobalTheory.BadShare
open GlobalTheory GlobalTheory.BadShare GlobalTheory.BadShare.Indep
variable {g : ℕ} [Fact g.Prime] {N : ℕ}
namespace GlobalTheory.BadShare.Indep
theorem _root_.solution (k : ℕ) : RowUp k (1 : GG g N) := by
  intro a _
  refine ⟨by simp, fun b hb => ?_⟩
  simp [Matrix.one_apply, hb.ne']
end GlobalTheory.BadShare.Indep
