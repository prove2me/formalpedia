-- Prove2me | solution 1 for GlobalTheory.LogCris.Thick.pdPow_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:45:33.456649+00:00
-- url     : https://prove2.me/submissions/4996972d-9978-4251-aab7-ed7c3f5dbb4c

import Mathlib
import Definitions.hex_b3.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OfNatTrans
import Definitions.hex_a2.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsDPMorphismBot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory DividedPowers
open GlobalTheory GlobalTheory.LogCris
attribute [instance] Base.ring
attribute [instance] LogFun.fin
variable {b : Base} (L : b.Fun)
attribute [instance] Thick.ring
open GlobalTheory.LogCris.Thick
variable {L}
namespace GlobalTheory.LogCris.Thick
theorem _root_.solution (T : Thick L) {r r' : ℕ} (h : r ≤ r') : T.pdPow r' ≤ T.pdPow r :=
  Ideal.span_mono fun _ ⟨l, hl, hr, hz⟩ => ⟨l, hl, h.trans hr, hz⟩
end GlobalTheory.LogCris.Thick
