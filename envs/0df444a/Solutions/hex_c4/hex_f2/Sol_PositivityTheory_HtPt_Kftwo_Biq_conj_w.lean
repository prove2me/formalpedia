-- Prove2me | solution 1 for PositivityTheory.HtPt.Kftwo.Biq.conj_w
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T23:42:21.954968+00:00
-- url     : https://prove2.me/submissions/65d803c4-e5a8-4d76-b550-45570a81fb8f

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
theorem _root_.solution (hm : 0 < m) (φ : F →+* ℂ) : starRingEnd ℂ (φ B.w) = 1 - φ B.w := by
  have h := congrArg φ B.w_sq
  simp only [map_mul, map_sub, map_natCast] at h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp at h1 h2
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hv : (φ B.w).im ≠ 0 := fun h0 => by
    rw [h0] at h1
    nlinarith [sq_nonneg ((φ B.w).re - 1 / 2)]
  have : (φ B.w).im * (2 * (φ B.w).re - 1) = 0 := by linear_combination h2
  have hu := (mul_eq_zero.1 this).resolve_left hv
  apply Complex.ext <;> simp
  linarith
end PositivityTheory.HtPt.Kftwo.Biq
