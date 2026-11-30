-- Prove2me | solution 1 for GlobalTheory.SchwClm.seminorm_le_norm_weightedDeriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:39:18.359585+00:00
-- url     : https://prove2.me/submissions/11b8b378-14ca-4866-95de-697a0746a6f2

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
theorem _root_.solution (k n : ℕ) (f : SchwartzMap V ℂ) :
    SchwartzMap.seminorm ℂ k n f ≤ ‖weightedDeriv k n f‖ :=
  SchwartzMap.seminorm_le_bound ℂ k n f (norm_nonneg _) fun x => by
    have h := (weightedDeriv k n f).norm_coe_le_norm x
    rw [weightedDeriv_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h
    exact h
end GlobalTheory.SchwClm
