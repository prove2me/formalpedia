-- Prove2me | solution 2 for GlobalTheory.SchwClm.toWeighted_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:40:31.294995+00:00
-- url     : https://prove2.me/submissions/e27315ad-6fe5-4d2d-b9ef-acf456d393aa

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
theorem solution (s : Finset (ℕ × ℕ)) (f : SchwartzMap V ℂ) (i : s) :
    toWeighted s f i = weightedDeriv i.1.1 i.1.2 f := by 
  rfl
