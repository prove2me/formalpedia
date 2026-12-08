-- Prove2me | solution 3 for GlobalTheory.SchwClm.toWeighted_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:40:45.635606+00:00
-- url     : https://prove2.me/submissions/91610c65-0b03-4b8c-8cbe-ef1d9d935aca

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
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold toWeighted; try unfold weightedDeriv; first | rfl | simp_all | ring | omega | grind | aesop)
