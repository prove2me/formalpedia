-- Prove2me | solution 1 for PositivityTheory.HtPt.Kftwo.Biq.conj_i
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:23:01.468573+00:00
-- url     : https://prove2.me/submissions/794cd940-e6f3-4a7e-8cca-b5501339b379

import Mathlib
import Definitions.hex_26.hex_e0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_KftwoHostA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Kftwo
open PositivityTheory.HtPt.Kftwo.Biq
variable {F : Type} [Field F] [CharZero F] {m : ℕ} (B : Biq F m)
namespace PositivityTheory.HtPt.Kftwo.Biq
theorem _root_.solution (φ : F →+* ℂ) : starRingEnd ℂ (φ B.i) = -φ B.i := by
  have h := congrArg φ B.i_sq
  simp only [map_mul, map_neg, map_one] at h
  have : (φ B.i - Complex.I) * (φ B.i + Complex.I) = 0 := by linear_combination h - Complex.I_mul_I
  rcases mul_eq_zero.1 this with h | h
  · rw [sub_eq_zero.1 h, Complex.conj_I]
  · rw [eq_neg_of_add_eq_zero_left h, map_neg, Complex.conj_I]
end PositivityTheory.HtPt.Kftwo.Biq
