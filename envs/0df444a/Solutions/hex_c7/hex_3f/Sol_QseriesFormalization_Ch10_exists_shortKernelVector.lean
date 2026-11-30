-- Prove2me | solution 1 for QseriesFormalization.Ch10.exists_shortKernelVector
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:09:38.258595+00:00
-- url     : https://prove2.me/submissions/682ee7cd-bbf5-4465-9b1c-557ac495343b

import Definitions.hex_e5.hex_48.Def_QseriesFormalization_Ch10_SplitPrime
import Definitions.hex_14.hex_a7.Def_QseriesFormalization_Ch10_PhiIntBridge
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic
import Definitions.hex_85.hex_cb.Def_QseriesFormalization_Ch10_SplitPrimeExistence
import Theorems.hex_5b.hex_20.Thm_QseriesFormalization_Ch10_PhiInt_add_a
import Theorems.hex_6d.hex_c9.Thm_QseriesFormalization_Ch10_PhiInt_add_b
import Theorems.hex_7c.hex_8e.Thm_QseriesFormalization_Ch10_PhiInt_mk_a
import Theorems.hex_8e.hex_c9.Thm_QseriesFormalization_Ch10_PhiInt_mk_b
import Theorems.hex_63.hex_1f.Thm_QseriesFormalization_Ch10_PhiInt_mul_a
import Theorems.hex_06.hex_ed.Thm_QseriesFormalization_Ch10_PhiInt_mul_b
import Theorems.hex_e5.hex_39.Thm_QseriesFormalization_Ch10_PhiInt_neg_a
import Theorems.hex_e7.hex_ca.Thm_QseriesFormalization_Ch10_PhiInt_neg_b
import Theorems.hex_5f.hex_ea.Thm_QseriesFormalization_Ch10_PhiInt_one_a
import Theorems.hex_e8.hex_18.Thm_QseriesFormalization_Ch10_PhiInt_one_b
import Theorems.hex_d1.hex_d2.Thm_QseriesFormalization_Ch10_PhiInt_sub_a
import Theorems.hex_c0.hex_d1.Thm_QseriesFormalization_Ch10_PhiInt_sub_b
import Theorems.hex_43.hex_17.Thm_QseriesFormalization_Ch10_PhiInt_zero_a
import Theorems.hex_df.hex_74.Thm_QseriesFormalization_Ch10_PhiInt_zero_b
import Theorems.hex_ef.hex_3c.Thm_QseriesFormalization_Ch10_negOnePowInt_even
import Theorems.hex_7b.hex_82.Thm_QseriesFormalization_Ch10_negOnePowInt_odd
import Theorems.hex_fe.hex_bd.Thm_QseriesFormalization_Ch10_reflectedSectorCert_delta
attribute [local simp] QseriesFormalization.Ch10.PhiInt.add_a
attribute [local simp] QseriesFormalization.Ch10.PhiInt.add_b
attribute [local simp] QseriesFormalization.Ch10.PhiInt.mk_a
attribute [local simp] QseriesFormalization.Ch10.PhiInt.mk_b
attribute [local simp] QseriesFormalization.Ch10.PhiInt.mul_a
attribute [local simp] QseriesFormalization.Ch10.PhiInt.mul_b
attribute [local simp] QseriesFormalization.Ch10.PhiInt.neg_a
attribute [local simp] QseriesFormalization.Ch10.PhiInt.neg_b
attribute [local simp] QseriesFormalization.Ch10.PhiInt.one_a
attribute [local simp] QseriesFormalization.Ch10.PhiInt.one_b
attribute [local simp] QseriesFormalization.Ch10.PhiInt.sub_a
attribute [local simp] QseriesFormalization.Ch10.PhiInt.sub_b
attribute [local simp] QseriesFormalization.Ch10.PhiInt.zero_a
attribute [local simp] QseriesFormalization.Ch10.PhiInt.zero_b
attribute [local simp] QseriesFormalization.Ch10.negOnePowInt_even
attribute [local simp] QseriesFormalization.Ch10.negOnePowInt_odd
attribute [local simp] QseriesFormalization.Ch10.reflectedSectorCert_delta



set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution (p : Nat) (t : ZMod p) (hp : 0 < p) :
    Nonempty (ShortKernelVector p t) := by
  letI : NeZero p := ⟨Nat.ne_of_gt hp⟩
  let m := Nat.sqrt p
  let f : Fin (m + 1) × Fin (m + 1) → ZMod p := fun q =>
    (2 : ZMod p) * (q.1.val : ZMod p) +
      (1 - t) * (q.2.val : ZMod p)
  have hcard :
      Fintype.card (ZMod p) <
        Fintype.card (Fin (m + 1) × Fin (m + 1)) := by
    simp only [ZMod.card, Fintype.card_prod, Fintype.card_fin]
    simpa [m, Nat.pow_two] using Nat.lt_succ_sqrt p
  rcases Fintype.exists_ne_map_eq_of_card_lt f hcard with
    ⟨u, v, huv, hf⟩
  let x : Int := (u.1.val : Int) - (v.1.val : Int)
  let y : Int := (u.2.val : Int) - (v.2.val : Int)
  have hnonzero : x ≠ 0 ∨ y ≠ 0 := by
    by_contra h
    push Not at h
    apply huv
    apply Prod.ext
    · apply Fin.ext
      dsimp [x] at h
      omega
    · apply Fin.ext
      dsimp [y] at h
      omega
  have hux : (u.1.val : Int) ≤ (m : Int) := by
    exact_mod_cast Nat.le_of_lt_succ u.1.isLt
  have hvx : (v.1.val : Int) ≤ (m : Int) := by
    exact_mod_cast Nat.le_of_lt_succ v.1.isLt
  have huy : (u.2.val : Int) ≤ (m : Int) := by
    exact_mod_cast Nat.le_of_lt_succ u.2.isLt
  have hvy : (v.2.val : Int) ≤ (m : Int) := by
    exact_mod_cast Nat.le_of_lt_succ v.2.isLt
  have hx : |x| ≤ (m : Int) := by
    dsimp [x]
    rw [abs_le]
    constructor <;> omega
  have hy : |y| ≤ (m : Int) := by
    dsimp [y]
    rw [abs_le]
    constructor <;> omega
  have hkernel :
      (2 : ZMod p) * (x : ZMod p) +
        (1 - t) * (y : ZMod p) = 0 := by
    dsimp [x, y]
    push_cast
    dsimp [f] at hf
    linear_combination hf
  exact ⟨{
    x := x
    y := y
    nonzero := hnonzero
    abs_x_le := by simpa [m] using hx
    abs_y_le := by simpa [m] using hy
    kernel := hkernel
  }⟩
end QseriesFormalization.Ch10
