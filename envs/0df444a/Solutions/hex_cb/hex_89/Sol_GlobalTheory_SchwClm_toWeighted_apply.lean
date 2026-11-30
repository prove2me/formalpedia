-- Prove2me | solution 1 for GlobalTheory.SchwClm.toWeighted_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:39:19.559081+00:00
-- url     : https://prove2.me/submissions/9e6124b9-009e-4588-9f20-53eaf9af67aa

import Mathlib
import Definitions.hex_61.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousIteratedFDerivApply
import Definitions.hex_ad.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzIntegralEqOfDerivs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.SchwClm
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace GlobalTheory.SchwClm
theorem _root_.solution (s : Finset (ℕ × ℕ)) (f : SchwartzMap V ℂ) (i : s) :
    toWeighted s f i = weightedDeriv i.1.1 i.1.2 f := rfl
end GlobalTheory.SchwClm
