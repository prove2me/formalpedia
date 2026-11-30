-- Prove2me | solution 1 for ColomboGeneralK2.Odd.FanMinorWindow.raw_right_entry_eq_seamSliding
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:30:54.354309+00:00
-- url     : https://prove2.me/submissions/586d235e-1b1b-4d3b-890a-b255417d8603

import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis
import Definitions.hex_4f.hex_eb.Def_ColomboGeneralK2_OddTwoFanSmallSeam
import Theorems.hex_b5.hex_d0.Thm_ColomboGeneralK2_Odd_FanMinorWindow_seamKnot_slide
import Theorems.hex_b5.hex_ce.Thm_ColomboGeneralK2_Odd_FanMinorWindow_fanCols_right_eq
import Theorems.hex_e6.hex_51.Thm_ColomboGeneralK2_Odd_FanMinorWindow_fanRows_val
import Theorems.hex_40.hex_c7.Thm_ColomboGeneralK2_Odd_FanMinorWindow_firstLeft_val
import Theorems.hex_5a.hex_36.Thm_ColomboGeneralK2_Odd_FanMinorWindow_lastRight_val
import Theorems.hex_0b.hex_cc.Thm_ColomboGeneralK2_Odd_FanMinorWindow_q_eq
import Theorems.hex_98.hex_27.Thm_ColomboGeneralK2_Odd_FanMinorWindow_right_diagonal_supported_iff
import Theorems.hex_5f.hex_bd.Thm_ColomboGeneralK2_Odd_TwoFanData_mergeOpenIndex_val
import Theorems.hex_24.hex_c0.Thm_ColomboGeneralK2_Odd_TwoFanData_openKnot_beta
import Theorems.hex_26.hex_e0.Thm_ColomboGeneralK2_Odd_TwoFanData_openKnot_mergeOpenIndex
import Theorems.hex_68.hex_42.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_gapSlot
import Theorems.hex_f5.hex_98.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_succAbove
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.fanRows_val
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.firstLeft_val
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.lastRight_val
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.q_eq
attribute [local simp] ColomboGeneralK2.Odd.TwoFanData.mergeOpenIndex_val
attribute [local simp] ColomboGeneralK2.Odd.TwoFanData.openKnot_mergeOpenIndex
attribute [local simp] ColomboGeneralK2.Odd.insertGapOrderEmb_apply_gapSlot
attribute [local simp] ColomboGeneralK2.Odd.insertGapOrderEmb_apply_succAbove


attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.seamKnot_slide

set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.FanMinorWindow
variable {m : Nat} {D : TwoFanData m}
namespace ColomboGeneralK2.Odd.FanMinorWindow
theorem _root_.solution (W : FanMinorWindow D)
    (hq : W.q ≤ m - 1)
    (hsupp : DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      W.fanRows W.fanCols) (v : Fin W.q) (t : Fin W.b) :
    twoFanCoefficientMatrix D (W.fanRows v) (W.fanCols (Fin.natAdd W.ell t)) =
      (-1 : ℝ) ^ (m - 2) * W.seamSliding v
        (D.u ⟨W.c + (t : Nat), by
          have := W.cb_le
          have := t.isLt
          omega⟩) := by
  rw [W.fanCols_right_eq t, twoFanCoefficientMatrix_right_apply]
  let j : Fin m := ⟨W.c + (t : Nat), by
    have := W.cb_le
    have := t.isLt
    omega⟩
  change D.rightCoefficient (W.fanRows v) j =
    (-1 : ℝ) ^ (m - 2) * W.seamSliding v (D.u j)
  unfold TwoFanData.rightCoefficient
  by_cases hmask : m - 1 + (D.beta j : Nat) ≤ (W.fanRows v : Nat)
  · rw [if_pos hmask]
    unfold seamSliding
    simp_rw [show ∀ h : Fin (m - 2),
      D.openKnot (D.slideIndex (W.fanRows v) h) - D.u j =
        -(D.u j - D.openKnot (D.slideIndex (W.fanRows v) h)) by
          intro h
          ring]
    rw [Finset.prod_neg]
    simp only [Finset.card_univ, Fintype.card_fin]
  · rw [if_neg hmask]
    symm
    rw [mul_eq_zero]
    right
    unfold seamSliding
    have hdiag := (W.right_diagonal_supported_iff t).mp
      (hsupp (Fin.natAdd W.ell t))
    have hv := v.isLt
    have ht := t.isLt
    have hm := D.hm
    have hq' : W.ell + W.b ≤ m - 1 := by simpa [q] using hq
    have hmask' : W.rho + (v : Nat) < m - 1 + (D.beta j : Nat) := by
      change (W.fanRows v : Nat) < m - 1 + (D.beta j : Nat)
      exact Nat.lt_of_not_ge hmask
    have hstart : W.rho + (v : Nat) + 1 ≤
        m - 1 + (D.beta j : Nat) := by omega
    have hend : m - 1 + (D.beta j : Nat) <
        W.rho + (v : Nat) + 1 + (m - 2) := by
      change m - 1 + (D.beta j : Nat) ≤ W.rho + W.ell + (t : Nat) at hdiag
      change (v : Nat) < W.ell + W.b at hv
      omega
    let hroot : Fin (m - 2) :=
      ⟨m - 1 + (D.beta j : Nat) - (W.rho + (v : Nat) + 1), by omega⟩
    apply Finset.prod_eq_zero (Finset.mem_univ hroot)
    apply sub_eq_zero.mpr
    rw [← D.openKnot_beta j]
    congr 1
    apply Fin.ext
    dsimp only [TwoFanData.slideIndex, TwoFanData.mergeOpenIndex, hroot]
    change m - 1 + (D.beta j : Nat) = W.rho + (v : Nat) +
      (m - 1 + (D.beta j : Nat) - (W.rho + (v : Nat) + 1)) + 1
    omega
end ColomboGeneralK2.Odd.FanMinorWindow
