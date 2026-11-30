-- Prove2me | solution 1 for ColomboGeneralK2.Odd.FanMinorWindow.fanMinor_desnanotJacobi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:29:07.851568+00:00
-- url     : https://prove2.me/submissions/2aeaa899-ed34-4511-83e4-aa2bfef88477

import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.Topology.Instances.Matrix
import Definitions.hex_88.hex_7a.Def_ColomboGeneralK2_OddTwoFanWindowDJ
import Theorems.hex_41.hex_04.Thm_ColomboGeneralK2_Odd_OddDesnanotJacobi_desnanot_jacobi_border_real
import Theorems.hex_cb.hex_ca.Thm_ColomboGeneralK2_Odd_FanMinorWindow_tl_params
import Theorems.hex_25.hex_69.Thm_ColomboGeneralK2_Odd_FanMinorWindow_br_params
import Theorems.hex_4c.hex_e0.Thm_ColomboGeneralK2_Odd_FanMinorWindow_tr_params
import Theorems.hex_c8.hex_4c.Thm_ColomboGeneralK2_Odd_FanMinorWindow_bl_params
import Theorems.hex_0c.hex_d3.Thm_ColomboGeneralK2_Odd_FanMinorWindow_mid_params
import Theorems.hex_42.hex_05.Thm_ColomboGeneralK2_OddPlucker_frontPerm_succ
import Theorems.hex_74.hex_ea.Thm_ColomboGeneralK2_OddPlucker_frontPerm_zero
import Theorems.hex_cb.hex_ff.Thm_ColomboGeneralK2_OddPlucker_pairRowFrameIndex_equiv
import Theorems.hex_3a.hex_6e.Thm_ColomboGeneralK2_OddPlucker_qBigJOneP_addTwo
import Theorems.hex_c9.hex_be.Thm_ColomboGeneralK2_OddPlucker_qBigJOneP_one
import Theorems.hex_18.hex_ae.Thm_ColomboGeneralK2_OddPlucker_qBigJOneP_zero
import Theorems.hex_78.hex_16.Thm_ColomboGeneralK2_OddPlucker_qRow_addTwo
import Theorems.hex_bb.hex_b7.Thm_ColomboGeneralK2_OddPlucker_qRow_one
import Theorems.hex_89.hex_57.Thm_ColomboGeneralK2_OddPlucker_qRow_zero
import Theorems.hex_08.hex_06.Thm_ColomboGeneralK2_OddPlucker_sign_qLastSmall
import Theorems.hex_bc.hex_a3.Thm_ColomboGeneralK2_OddPlucker_singleRowFrameIndex_equiv
import Theorems.hex_e6.hex_51.Thm_ColomboGeneralK2_Odd_FanMinorWindow_fanRows_val
import Theorems.hex_40.hex_c7.Thm_ColomboGeneralK2_Odd_FanMinorWindow_firstLeft_val
import Theorems.hex_5a.hex_36.Thm_ColomboGeneralK2_Odd_FanMinorWindow_lastRight_val
import Theorems.hex_0b.hex_cc.Thm_ColomboGeneralK2_Odd_FanMinorWindow_q_eq
import Theorems.hex_68.hex_42.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_gapSlot
import Theorems.hex_f5.hex_98.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_succAbove
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.fanRows_val
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.firstLeft_val
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.lastRight_val
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.q_eq
attribute [local simp] ColomboGeneralK2.Odd.insertGapOrderEmb_apply_gapSlot
attribute [local simp] ColomboGeneralK2.Odd.insertGapOrderEmb_apply_succAbove
attribute [local simp] ColomboGeneralK2.OddPlucker.frontPerm_succ
attribute [local simp] ColomboGeneralK2.OddPlucker.frontPerm_zero
attribute [local simp] ColomboGeneralK2.OddPlucker.qBigJOneP_addTwo
attribute [local simp] ColomboGeneralK2.OddPlucker.qBigJOneP_one
attribute [local simp] ColomboGeneralK2.OddPlucker.qBigJOneP_zero
attribute [local simp] ColomboGeneralK2.OddPlucker.qRow_addTwo
attribute [local simp] ColomboGeneralK2.OddPlucker.qRow_one
attribute [local simp] ColomboGeneralK2.OddPlucker.qRow_zero


attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.tl_params
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.br_params
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.tr_params
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.bl_params
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.mid_params
section
namespace ColomboGeneralK2.Odd
noncomputable section
open Matrix Polynomial
open ColomboGeneralK2.OddDesnanotJacobi
open ColomboGeneralK2.OddPlucker
namespace OddDesnanotJacobi
private theorem lastSingleFrameIndex_equiv (n : Nat) (i : Fin (n + 1)) :
    lastSingleFrameIndex n ((singleSumEquiv n).symm i) =
      bottomEmb n (qLastSmall n i) := by
  rcases h : (singleSumEquiv n).symm i with x | x
  · have hi : i = singleSumEquiv n (Sum.inl x) := by rw [← h]; simp
    subst i
    fin_cases x
    have harg : singleSumEquiv n (Sum.inl ⟨0, by omega⟩) = (0 : Fin (n + 1)) := by
      apply Fin.ext
      simp [singleSumEquiv]
    rw [harg]
    change Fin.last (n + 1) = Fin.succ (frontPerm (Fin.last n) 0)
    rw [frontPerm_zero]
    rfl
  · have hi : i = singleSumEquiv n (Sum.inr x) := by rw [← h]; simp
    subst i
    have harg : singleSumEquiv n (Sum.inr x) = x.succ := by
      apply Fin.ext
      simp [singleSumEquiv]
    rw [harg]
    change middleEmb n x = Fin.succ (frontPerm (Fin.last n) x.succ)
    rw [frontPerm_succ]
    rw [Fin.succAbove_of_castSucc_lt]
    · rfl
    · exact Fin.castSucc_lt_last x
private theorem desnanot_jacobi_fin_real {n : Nat}
    (X : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) :
    X.det * (X.submatrix (middleEmb n) (middleEmb n)).det =
      (X.submatrix (topEmb n) (topEmb n)).det *
          (X.submatrix (bottomEmb n) (bottomEmb n)).det -
        (X.submatrix (topEmb n) (bottomEmb n)).det *
          (X.submatrix (bottomEmb n) (topEmb n)).det := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    X.submatrix (rowSpecial n) (rowSpecial n)
  let B : Matrix (Fin 2) (Fin n) ℝ :=
    X.submatrix (rowSpecial n) (middleEmb n)
  let C : Matrix (Fin n) (Fin 2) ℝ :=
    X.submatrix (middleEmb n) (rowSpecial n)
  let D : Matrix (Fin n) (Fin n) ℝ :=
    X.submatrix (middleEmb n) (middleEmb n)
  have hmain := desnanot_jacobi_border_real A B C D
  have hframe : Matrix.fromBlocks A B C D =
      X.submatrix (pairRowFrameIndex n) (pairRowFrameIndex n) := by
    ext u v
    rcases u with u | u <;> rcases v with v | v
    · fin_cases u <;> fin_cases v <;>
        simp [Matrix.fromBlocks, Matrix.submatrix_apply, A, pairRowFrameIndex, rowSpecial]
    · fin_cases u <;>
        simp [Matrix.fromBlocks, Matrix.submatrix_apply, B, pairRowFrameIndex, rowSpecial]
    · fin_cases v <;>
        simp [Matrix.fromBlocks, Matrix.submatrix_apply, C, pairRowFrameIndex, rowSpecial]
    · simp [Matrix.fromBlocks, Matrix.submatrix_apply, D, pairRowFrameIndex]
  have hfullMatrix :
      (Matrix.fromBlocks A B C D).submatrix
          (pairSumEquiv n).symm (pairSumEquiv n).symm =
        X.submatrix (qRow n) (qRow n) := by
    rw [hframe]
    ext i j
    simp only [Matrix.submatrix_apply]
    rw [pairRowFrameIndex_equiv, pairRowFrameIndex_equiv]
  have hfullDet : (Matrix.fromBlocks A B C D).det = X.det := by
    rw [← Matrix.det_submatrix_equiv_self (pairSumEquiv n).symm,
      hfullMatrix, Matrix.det_submatrix_equiv_self]
  have h00frame : border (A 0 0) (B 0) (fun i ↦ C i 0) D =
      X.submatrix (singleRowFrameIndex n) (singleRowFrameIndex n) := by
    ext u v
    rcases u with u | u <;> rcases v with v | v
    · fin_cases u
      fin_cases v
      simp [Matrix.fromBlocks, Matrix.submatrix_apply, A, border, singleRowFrameIndex, rowSpecial]
    · fin_cases u
      simp [Matrix.fromBlocks, Matrix.submatrix_apply, B, border, singleRowFrameIndex, rowSpecial]
    · fin_cases v
      simp [Matrix.fromBlocks, Matrix.submatrix_apply, C, border, singleRowFrameIndex, rowSpecial]
    · simp [Matrix.fromBlocks, Matrix.submatrix_apply, D, border, singleRowFrameIndex]
  have h11frame : border (A 1 1) (B 1) (fun i ↦ C i 1) D =
      X.submatrix (lastSingleFrameIndex n) (lastSingleFrameIndex n) := by
    ext u v
    rcases u with u | u <;> rcases v with v | v
    · fin_cases u
      fin_cases v
      simp [Matrix.fromBlocks, Matrix.submatrix_apply, A, border, lastSingleFrameIndex, rowSpecial]
    · fin_cases u
      simp [Matrix.fromBlocks, Matrix.submatrix_apply, B, border, lastSingleFrameIndex, rowSpecial]
    · fin_cases v
      simp [Matrix.fromBlocks, Matrix.submatrix_apply, C, border, lastSingleFrameIndex, rowSpecial]
    · simp [Matrix.fromBlocks, Matrix.submatrix_apply, D, border, lastSingleFrameIndex]
  have h01frame : border (A 0 1) (B 0) (fun i ↦ C i 1) D =
      X.submatrix (singleRowFrameIndex n) (lastSingleFrameIndex n) := by
    ext u v
    rcases u with u | u <;> rcases v with v | v
    · fin_cases u
      fin_cases v
      simp [Matrix.fromBlocks, Matrix.submatrix_apply, A, border, singleRowFrameIndex, lastSingleFrameIndex, rowSpecial]
    · fin_cases u
      simp [Matrix.fromBlocks, Matrix.submatrix_apply, B, border, singleRowFrameIndex, lastSingleFrameIndex, rowSpecial]
    · fin_cases v
      simp [Matrix.fromBlocks, Matrix.submatrix_apply, C, border, singleRowFrameIndex, lastSingleFrameIndex, rowSpecial]
    · simp [Matrix.fromBlocks, Matrix.submatrix_apply, D, border, singleRowFrameIndex, lastSingleFrameIndex]
  have h10frame : border (A 1 0) (B 1) (fun i ↦ C i 0) D =
      X.submatrix (lastSingleFrameIndex n) (singleRowFrameIndex n) := by
    ext u v
    rcases u with u | u <;> rcases v with v | v
    · fin_cases u
      fin_cases v
      simp [Matrix.fromBlocks, Matrix.submatrix_apply, A, border, singleRowFrameIndex, lastSingleFrameIndex, rowSpecial]
    · fin_cases u
      simp [Matrix.fromBlocks, Matrix.submatrix_apply, B, border, singleRowFrameIndex, lastSingleFrameIndex, rowSpecial]
    · fin_cases v
      simp [Matrix.fromBlocks, Matrix.submatrix_apply, C, border, singleRowFrameIndex, lastSingleFrameIndex, rowSpecial]
    · simp [Matrix.fromBlocks, Matrix.submatrix_apply, D, border, singleRowFrameIndex, lastSingleFrameIndex]
  have h00Matrix :
      (border (A 0 0) (B 0) (fun i ↦ C i 0) D).submatrix
          (singleSumEquiv n).symm (singleSumEquiv n).symm =
        X.submatrix (topEmb n) (topEmb n) := by
    rw [h00frame]
    ext i j
    simp only [Matrix.submatrix_apply]
    rw [singleRowFrameIndex_equiv, singleRowFrameIndex_equiv]
  have h11Matrix :
      (border (A 1 1) (B 1) (fun i ↦ C i 1) D).submatrix
          (singleSumEquiv n).symm (singleSumEquiv n).symm =
        (X.submatrix (bottomEmb n) (bottomEmb n)).submatrix
          (qLastSmall n) (qLastSmall n) := by
    rw [h11frame]
    ext i j
    simp only [Matrix.submatrix_apply]
    rw [lastSingleFrameIndex_equiv, lastSingleFrameIndex_equiv]
  have h01Matrix :
      (border (A 0 1) (B 0) (fun i ↦ C i 1) D).submatrix
          (singleSumEquiv n).symm (singleSumEquiv n).symm =
        (X.submatrix (topEmb n) (bottomEmb n)).submatrix id (qLastSmall n) := by
    rw [h01frame]
    ext i j
    simp only [Matrix.submatrix_apply, id_eq]
    rw [singleRowFrameIndex_equiv, lastSingleFrameIndex_equiv]
  have h10Matrix :
      (border (A 1 0) (B 1) (fun i ↦ C i 0) D).submatrix
          (singleSumEquiv n).symm (singleSumEquiv n).symm =
        (X.submatrix (bottomEmb n) (topEmb n)).submatrix (qLastSmall n) id := by
    rw [h10frame]
    ext i j
    simp only [Matrix.submatrix_apply, id_eq]
    rw [lastSingleFrameIndex_equiv, singleRowFrameIndex_equiv]
  have h00Det : (border (A 0 0) (B 0) (fun i ↦ C i 0) D).det =
      (X.submatrix (topEmb n) (topEmb n)).det := by
    rw [← Matrix.det_submatrix_equiv_self (singleSumEquiv n).symm, h00Matrix]
  have h11Det : (border (A 1 1) (B 1) (fun i ↦ C i 1) D).det =
      (X.submatrix (bottomEmb n) (bottomEmb n)).det := by
    rw [← Matrix.det_submatrix_equiv_self (singleSumEquiv n).symm,
      h11Matrix, Matrix.det_submatrix_equiv_self]
  have h01DetRaw : (border (A 0 1) (B 0) (fun i ↦ C i 1) D).det =
      ((qLastSmall n).sign : ℝ) *
        (X.submatrix (topEmb n) (bottomEmb n)).det := by
    rw [← Matrix.det_submatrix_equiv_self (singleSumEquiv n).symm,
      h01Matrix, Matrix.det_permute']
  have h10DetRaw : (border (A 1 0) (B 1) (fun i ↦ C i 0) D).det =
      ((qLastSmall n).sign : ℝ) *
        (X.submatrix (bottomEmb n) (topEmb n)).det := by
    rw [← Matrix.det_submatrix_equiv_self (singleSumEquiv n).symm,
      h10Matrix, Matrix.det_permute]
  let s : ℝ := (-1 : ℝ) ^ n
  have hs : s * s = 1 := by
    dsimp [s]
    rw [← mul_pow]
    norm_num
  have h01Det : (border (A 0 1) (B 0) (fun i ↦ C i 1) D).det =
      s * (X.submatrix (topEmb n) (bottomEmb n)).det := by
    simpa [s, sign_qLastSmall] using h01DetRaw
  have h10Det : (border (A 1 0) (B 1) (fun i ↦ C i 0) D).det =
      s * (X.submatrix (bottomEmb n) (topEmb n)).det := by
    simpa [s, sign_qLastSmall] using h10DetRaw
  rw [hfullDet, h00Det, h11Det, h01Det, h10Det] at hmain
  dsimp only [D] at hmain
  calc
    X.det * (X.submatrix (middleEmb n) (middleEmb n)).det =
        (X.submatrix (topEmb n) (topEmb n)).det *
            (X.submatrix (bottomEmb n) (bottomEmb n)).det -
          (s * (X.submatrix (topEmb n) (bottomEmb n)).det) *
            (s * (X.submatrix (bottomEmb n) (topEmb n)).det) := hmain
    _ = (X.submatrix (topEmb n) (topEmb n)).det *
            (X.submatrix (bottomEmb n) (bottomEmb n)).det -
          (X.submatrix (topEmb n) (bottomEmb n)).det *
            (X.submatrix (bottomEmb n) (topEmb n)).det := by
      rw [show
        (s * (X.submatrix (topEmb n) (bottomEmb n)).det) *
            (s * (X.submatrix (bottomEmb n) (topEmb n)).det) =
          (s * s) *
            ((X.submatrix (topEmb n) (bottomEmb n)).det *
              (X.submatrix (bottomEmb n) (topEmb n)).det) by ring, hs, one_mul]
end OddDesnanotJacobi
namespace FanMinorWindow
variable {m : Nat} {D : TwoFanData m}
end FanMinorWindow
end
end ColomboGeneralK2.Odd
end

set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open Matrix Polynomial
open ColomboGeneralK2.OddDesnanotJacobi
open ColomboGeneralK2.OddPlucker
open ColomboGeneralK2.Odd.FanMinorWindow
variable {m : Nat} {D : TwoFanData m}
namespace ColomboGeneralK2.Odd.FanMinorWindow
theorem _root_.solution (W : FanMinorWindow D)
    (hell : 0 < W.ell) (hb : 0 < W.b) :
    W.fanMinor * (W.mid hell hb).fanMinor =
      (W.tl hb).fanMinor * (W.br hell).fanMinor -
        (W.tr hell).fanMinor * (W.bl hb).fanMinor := by
  let n : Nat := (W.mid hell hb).q
  have hfull : n + 2 = W.q := by
    dsimp [n, q, mid]
    omega
  have htl : n + 1 = (W.tl hb).q := by
    dsimp [n, q, mid, tl]
    omega
  have hbr : n + 1 = (W.br hell).q := by
    dsimp [n, q, mid, br]
    omega
  have htr : n + 1 = (W.tr hell).q := by
    dsimp [n, q, mid, tr]
    omega
  have hbl : n + 1 = (W.bl hb).q := by
    dsimp [n, q, mid, bl]
    omega
  let eFull : Fin (n + 2) ≃ Fin W.q := finCongr hfull
  let eTL : Fin (n + 1) ≃ Fin (W.tl hb).q := finCongr htl
  let eBR : Fin (n + 1) ≃ Fin (W.br hell).q := finCongr hbr
  let eTR : Fin (n + 1) ≃ Fin (W.tr hell).q := finCongr htr
  let eBL : Fin (n + 1) ≃ Fin (W.bl hb).q := finCongr hbl
  have eFull_val (i : Fin (n + 2)) : (eFull i : Nat) = (i : Nat) := by
    exact finCongr_apply_coe hfull i
  have eTL_val (i : Fin (n + 1)) : (eTL i : Nat) = (i : Nat) := by
    exact finCongr_apply_coe htl i
  have eBR_val (i : Fin (n + 1)) : (eBR i : Nat) = (i : Nat) := by
    exact finCongr_apply_coe hbr i
  have eTR_val (i : Fin (n + 1)) : (eTR i : Nat) = (i : Nat) := by
    exact finCongr_apply_coe htr i
  have eBL_val (i : Fin (n + 1)) : (eBL i : Nat) = (i : Nat) := by
    exact finCongr_apply_coe hbl i
  let M := twoFanCoefficientMatrix D
  let X : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
    (M.submatrix W.fanRows W.fanCols).submatrix eFull eFull
  have htopRowsTL (i : Fin (n + 1)) :
      W.fanRows (eFull (topEmb n i)) =
        (W.tl hb).fanRows (eTL i) := by
    apply Fin.ext
    change W.rho + (eFull (topEmb n i) : Nat) =
      (W.tl hb).rho + (eTL i : Nat)
    rw [eFull_val, eTL_val]
    rfl
  have htopRowsTR (i : Fin (n + 1)) :
      W.fanRows (eFull (topEmb n i)) =
        (W.tr hell).fanRows (eTR i) := by
    apply Fin.ext
    change W.rho + (eFull (topEmb n i) : Nat) =
      (W.tr hell).rho + (eTR i : Nat)
    rw [eFull_val, eTR_val]
    rfl
  have hbottomRowsBR (i : Fin (n + 1)) :
      W.fanRows (eFull (OddDesnanotJacobi.bottomEmb n i)) =
        (W.br hell).fanRows (eBR i) := by
    apply Fin.ext
    change W.rho + (eFull (OddDesnanotJacobi.bottomEmb n i) : Nat) =
      (W.br hell).rho + (eBR i : Nat)
    rw [eFull_val, eBR_val]
    change W.rho + ((i : Nat) + 1) = W.rho + 1 + (i : Nat)
    omega
  have hbottomRowsBL (i : Fin (n + 1)) :
      W.fanRows (eFull (OddDesnanotJacobi.bottomEmb n i)) =
        (W.bl hb).fanRows (eBL i) := by
    apply Fin.ext
    change W.rho + (eFull (OddDesnanotJacobi.bottomEmb n i) : Nat) =
      (W.bl hb).rho + (eBL i : Nat)
    rw [eFull_val, eBL_val]
    change W.rho + ((i : Nat) + 1) = W.rho + 1 + (i : Nat)
    omega
  have hmiddleRows (i : Fin n) :
      W.fanRows (eFull (middleEmb n i)) =
        (W.mid hell hb).fanRows i := by
    apply Fin.ext
    change W.rho + (eFull (middleEmb n i) : Nat) =
      (W.mid hell hb).rho + (i : Nat)
    rw [eFull_val]
    change W.rho + ((i : Nat) + 1) = W.rho + 1 + (i : Nat)
    omega
  have htopColsTL (j : Fin (n + 1)) :
      W.fanCols (eFull (topEmb n j)) =
        (W.tl hb).fanCols (eTL j) := by
    apply Fin.ext
    change (fanColValue W (eFull (topEmb n j)) : Nat) =
      (fanColValue (W.tl hb) (eTL j) : Nat)
    have hFullVal : (eFull (topEmb n j) : Nat) = (j : Nat) := by
      rw [eFull_val]
      rfl
    have hSmallVal : (eTL j : Nat) = (j : Nat) := eTL_val j
    by_cases hj : (j : Nat) < W.ell
    · have hjFull : (eFull (topEmb n j) : Nat) < W.ell := by simpa [hFullVal]
      have hjSmall : (eTL j : Nat) < (W.tl hb).ell := by simpa [tl, hSmallVal]
      simp only [fanColValue, dif_pos hjFull, dif_pos hjSmall, Fin.val_mk]
      rw [hFullVal, hSmallVal]
      rfl
    · have hjFull : ¬ (eFull (topEmb n j) : Nat) < W.ell := by
        rw [hFullVal]
        omega
      have hjSmall : ¬ (eTL j : Nat) < (W.tl hb).ell := by
        rw [hSmallVal]
        change ¬ (j : Nat) < W.ell
        exact hj
      simp only [fanColValue, dif_neg hjFull, dif_neg hjSmall, Fin.val_mk]
      rw [hFullVal, hSmallVal]
      rfl
  have htopColsBL (j : Fin (n + 1)) :
      W.fanCols (eFull (topEmb n j)) =
        (W.bl hb).fanCols (eBL j) := by
    apply Fin.ext
    change (fanColValue W (eFull (topEmb n j)) : Nat) =
      (fanColValue (W.bl hb) (eBL j) : Nat)
    have hFullVal : (eFull (topEmb n j) : Nat) = (j : Nat) := by
      rw [eFull_val]
      rfl
    have hSmallVal : (eBL j : Nat) = (j : Nat) := eBL_val j
    by_cases hj : (j : Nat) < W.ell
    · have hjFull : (eFull (topEmb n j) : Nat) < W.ell := by simpa [hFullVal]
      have hjSmall : (eBL j : Nat) < (W.bl hb).ell := by simpa [bl, hSmallVal]
      simp only [fanColValue, dif_pos hjFull, dif_pos hjSmall, Fin.val_mk]
      rw [hFullVal, hSmallVal]
      rfl
    · have hjFull : ¬ (eFull (topEmb n j) : Nat) < W.ell := by
        rw [hFullVal]
        omega
      have hjSmall : ¬ (eBL j : Nat) < (W.bl hb).ell := by
        rw [hSmallVal]
        change ¬ (j : Nat) < W.ell
        exact hj
      simp only [fanColValue, dif_neg hjFull, dif_neg hjSmall, Fin.val_mk]
      rw [hFullVal, hSmallVal]
      rfl
  have hbottomColsBR (j : Fin (n + 1)) :
      W.fanCols (eFull (OddDesnanotJacobi.bottomEmb n j)) =
        (W.br hell).fanCols (eBR j) := by
    apply Fin.ext
    change (fanColValue W (eFull (OddDesnanotJacobi.bottomEmb n j)) : Nat) =
      (fanColValue (W.br hell) (eBR j) : Nat)
    have hFullVal : (eFull (OddDesnanotJacobi.bottomEmb n j) : Nat) =
        (j : Nat) + 1 := by
      rw [eFull_val]
      rfl
    have hSmallVal : (eBR j : Nat) = (j : Nat) := eBR_val j
    by_cases hj : (j : Nat) < W.ell - 1
    · have hjFull : (eFull (OddDesnanotJacobi.bottomEmb n j) : Nat) < W.ell := by
        rw [hFullVal]
        omega
      have hjSmall : (eBR j : Nat) < (W.br hell).ell := by
        rw [hSmallVal]
        change (j : Nat) < W.ell - 1
        exact hj
      simp only [fanColValue, dif_pos hjFull, dif_pos hjSmall, Fin.val_mk]
      rw [hFullVal, hSmallVal]
      change m - W.ell + ((j : Nat) + 1) =
        m - (W.ell - 1) + (j : Nat)
      have := W.ell_le
      omega
    · have hjFull : ¬ (eFull (OddDesnanotJacobi.bottomEmb n j) : Nat) < W.ell := by
        rw [hFullVal]
        omega
      have hjSmall : ¬ (eBR j : Nat) < (W.br hell).ell := by
        rw [hSmallVal]
        change ¬ (j : Nat) < W.ell - 1
        exact hj
      simp only [fanColValue, dif_neg hjFull, dif_neg hjSmall, Fin.val_mk]
      rw [hFullVal, hSmallVal]
      change m + W.c + ((j : Nat) + 1 - W.ell) =
        m + W.c + ((j : Nat) - (W.ell - 1))
      omega
  have hbottomColsTR (j : Fin (n + 1)) :
      W.fanCols (eFull (OddDesnanotJacobi.bottomEmb n j)) =
        (W.tr hell).fanCols (eTR j) := by
    apply Fin.ext
    change (fanColValue W (eFull (OddDesnanotJacobi.bottomEmb n j)) : Nat) =
      (fanColValue (W.tr hell) (eTR j) : Nat)
    have hFullVal : (eFull (OddDesnanotJacobi.bottomEmb n j) : Nat) =
        (j : Nat) + 1 := by
      rw [eFull_val]
      rfl
    have hSmallVal : (eTR j : Nat) = (j : Nat) := eTR_val j
    by_cases hj : (j : Nat) < W.ell - 1
    · have hjFull : (eFull (OddDesnanotJacobi.bottomEmb n j) : Nat) < W.ell := by
        rw [hFullVal]
        omega
      have hjSmall : (eTR j : Nat) < (W.tr hell).ell := by
        rw [hSmallVal]
        change (j : Nat) < W.ell - 1
        exact hj
      simp only [fanColValue, dif_pos hjFull, dif_pos hjSmall, Fin.val_mk]
      rw [hFullVal, hSmallVal]
      change m - W.ell + ((j : Nat) + 1) =
        m - (W.ell - 1) + (j : Nat)
      have := W.ell_le
      omega
    · have hjFull : ¬ (eFull (OddDesnanotJacobi.bottomEmb n j) : Nat) < W.ell := by
        rw [hFullVal]
        omega
      have hjSmall : ¬ (eTR j : Nat) < (W.tr hell).ell := by
        rw [hSmallVal]
        change ¬ (j : Nat) < W.ell - 1
        exact hj
      simp only [fanColValue, dif_neg hjFull, dif_neg hjSmall, Fin.val_mk]
      rw [hFullVal, hSmallVal]
      change m + W.c + ((j : Nat) + 1 - W.ell) =
        m + W.c + ((j : Nat) - (W.ell - 1))
      omega
  have hmiddleCols (j : Fin n) :
      W.fanCols (eFull (middleEmb n j)) =
        (W.mid hell hb).fanCols j := by
    apply Fin.ext
    change (fanColValue W (eFull (middleEmb n j)) : Nat) =
      (fanColValue (W.mid hell hb) j : Nat)
    have hFullVal : (eFull (middleEmb n j) : Nat) = (j : Nat) + 1 := by
      rw [eFull_val]
      rfl
    by_cases hj : (j : Nat) < W.ell - 1
    · have hjFull : (eFull (middleEmb n j) : Nat) < W.ell := by
        rw [hFullVal]
        omega
      have hjSmall : (j : Nat) < (W.mid hell hb).ell := by
        change (j : Nat) < W.ell - 1
        exact hj
      simp only [fanColValue, dif_pos hjFull, dif_pos hjSmall, Fin.val_mk]
      rw [hFullVal]
      change m - W.ell + ((j : Nat) + 1) =
        m - (W.ell - 1) + (j : Nat)
      have := W.ell_le
      omega
    · have hjFull : ¬ (eFull (middleEmb n j) : Nat) < W.ell := by
        rw [hFullVal]
        omega
      have hjSmall : ¬ (j : Nat) < (W.mid hell hb).ell := by
        change ¬ (j : Nat) < W.ell - 1
        exact hj
      simp only [fanColValue, dif_neg hjFull, dif_neg hjSmall, Fin.val_mk]
      rw [hFullVal]
      change m + W.c + ((j : Nat) + 1 - W.ell) =
        m + W.c + ((j : Nat) - (W.ell - 1))
      omega
  have hXdet : X.det = W.fanMinor := by
    dsimp only [X, M, fanMinor]
    rw [Matrix.det_submatrix_equiv_self]
    rfl
  have hmidMatrix :
      X.submatrix (middleEmb n) (middleEmb n) =
        M.submatrix (W.mid hell hb).fanRows (W.mid hell hb).fanCols := by
    ext i j
    simp only [X, Matrix.submatrix_apply]
    rw [hmiddleRows, hmiddleCols]
  have htlMatrix :
      X.submatrix (topEmb n) (topEmb n) =
        (M.submatrix (W.tl hb).fanRows (W.tl hb).fanCols).submatrix eTL eTL := by
    ext i j
    simp only [X, Matrix.submatrix_apply]
    rw [htopRowsTL, htopColsTL]
  have hbrMatrix :
      X.submatrix (OddDesnanotJacobi.bottomEmb n)
          (OddDesnanotJacobi.bottomEmb n) =
        (M.submatrix (W.br hell).fanRows (W.br hell).fanCols).submatrix eBR eBR := by
    ext i j
    simp only [X, Matrix.submatrix_apply]
    rw [hbottomRowsBR, hbottomColsBR]
  have htrMatrix :
      X.submatrix (topEmb n)
          (OddDesnanotJacobi.bottomEmb n) =
        (M.submatrix (W.tr hell).fanRows (W.tr hell).fanCols).submatrix eTR eTR := by
    ext i j
    simp only [X, Matrix.submatrix_apply]
    rw [htopRowsTR, hbottomColsTR]
  have hblMatrix :
      X.submatrix (OddDesnanotJacobi.bottomEmb n)
          (topEmb n) =
        (M.submatrix (W.bl hb).fanRows (W.bl hb).fanCols).submatrix eBL eBL := by
    ext i j
    simp only [X, Matrix.submatrix_apply]
    rw [hbottomRowsBL, htopColsBL]
  have hmidDet : (X.submatrix (middleEmb n) (middleEmb n)).det =
      (W.mid hell hb).fanMinor := by
    rw [hmidMatrix]
    rfl
  have htlDet :
      (X.submatrix (topEmb n)
        (topEmb n)).det = (W.tl hb).fanMinor := by
    rw [htlMatrix, Matrix.det_submatrix_equiv_self]
    rfl
  have hbrDet :
      (X.submatrix (OddDesnanotJacobi.bottomEmb n)
        (OddDesnanotJacobi.bottomEmb n)).det = (W.br hell).fanMinor := by
    rw [hbrMatrix, Matrix.det_submatrix_equiv_self]
    rfl
  have htrDet :
      (X.submatrix (topEmb n)
        (OddDesnanotJacobi.bottomEmb n)).det = (W.tr hell).fanMinor := by
    rw [htrMatrix, Matrix.det_submatrix_equiv_self]
    rfl
  have hblDet :
      (X.submatrix (OddDesnanotJacobi.bottomEmb n)
        (topEmb n)).det = (W.bl hb).fanMinor := by
    rw [hblMatrix, Matrix.det_submatrix_equiv_self]
    rfl
  simpa [hXdet, hmidDet, htlDet, hbrDet, htrDet, hblDet] using
    (OddDesnanotJacobi.desnanot_jacobi_fin_real X)
end ColomboGeneralK2.Odd.FanMinorWindow
