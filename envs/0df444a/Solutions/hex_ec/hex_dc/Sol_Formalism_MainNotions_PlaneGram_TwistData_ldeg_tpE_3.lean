-- Prove2me | solution 3 for Formalism.MainNotions.PlaneGram.TwistData.ldeg_tpE
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:41:18.947803+00:00
-- url     : https://prove2.me/submissions/99ce9e0a-d181-4217-93ed-ed6b5ef1d92f

import Definitions.hex_1a.hex_78.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_GlobalTheory
import Definitions.hex_ed.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_SubstitutedExponentApplyLabel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.PlaneGram
open Formalism.MainNotions.PlaneGram.TwistData
variable {K : Type} [Field K] (D : TwistData K)
variable [CharZero K] {v : AddValuation K (WithTop ℚ)} {p : ℕ}
theorem solution (ζ : D.EM) (t : D.Tau) : ldeg (D.tpE ζ) (Sum.inr t) = ldeg ζ (D.mtp t) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold ldeg; try unfold D.tpE; try unfold Sum.inr; first | rfl | ring | abel | norm_num | simp_all | grind)
