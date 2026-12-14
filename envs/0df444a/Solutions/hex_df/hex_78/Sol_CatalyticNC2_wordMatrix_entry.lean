-- Prove2me | solution 1 for CatalyticNC2.wordMatrix_entry
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T09:44:38.854605+00:00
-- url     : https://prove2.me/submissions/d82b7921-4114-4657-9ea1-3b3816c82441

import Mathlib
import Definitions.hex_13.hex_1d.Def_CatalyticNC2_Circuit
import Definitions.hex_f4.hex_44.Def_CatalyticNC2_Rounds
import Definitions.hex_81.hex_5f.Def_CatalyticNC2_Slab
import Definitions.hex_8b.hex_ee.Def_CatalyticNC2_Intervals
import Definitions.hex_a8.hex_85.Def_CatalyticNC2_Tables
import Definitions.hex_f8.hex_6c.Def_CatalyticNC2_Schedule
import Definitions.hex_ac.hex_72.Def_CatalyticNC2_Translator
import Definitions.hex_11.hex_83.Def_CatalyticNC2_SlabRecursion
import Definitions.hex_ca.hex_02.Def_CatalyticNC2_Algorithm
import Definitions.hex_55.hex_a5.Def_CatalyticNC2_Layout
import Definitions.hex_08.hex_eb.Def_CatalyticNC2_StepNum
open CatalyticNC2

namespace CatalyticNC2.Sol_wordMatrix_entry_pos

/-- The number whose binary digits are the bits of `φ`, least significant first. -/
def bitsNum {b : ℕ} (φ : Fin b → Bool) : ℕ := ∑ k : Fin b, if φ k then 2 ^ k.val else 0

theorem bitsNum_succ {b : ℕ} (φ : Fin (b + 1) → Bool) :
    bitsNum φ = bitsNum (fun k : Fin b => φ k.castSucc) +
      (if φ (Fin.last b) then 2 ^ b else 0) := by
  simp [bitsNum, Fin.sum_univ_castSucc]

theorem testBit_add_bit (x n : ℕ) (c : Bool) (hx : x < 2 ^ n) (j : ℕ) :
    (x + (if c then 2 ^ n else 0)).testBit j =
      if j < n then x.testBit j else (decide (j = n) && c) := by
  cases c
  · simp only [Bool.false_eq_true, if_false, Nat.add_zero, Bool.and_false]
    split_ifs with hj
    · rfl
    · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega)))
  · rw [if_pos rfl, Nat.add_comm]
    rcases lt_trichotomy j n with hj | rfl | hj
    · rw [Nat.testBit_two_pow_add_gt hj, if_pos hj]
    · rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hx]; simp
    · rw [if_neg (by omega)]
      have : (2 : ℕ) ^ (n + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
      rw [Nat.testBit_lt_two_pow (by rw [pow_succ] at this; omega)]
      simp; omega

theorem testBit_bitsNum : ∀ {b : ℕ} (φ : Fin b → Bool) (j : ℕ),
    (bitsNum φ).testBit j = if h : j < b then φ ⟨j, h⟩ else false
  | 0, φ, j => by simp [bitsNum]
  | b + 1, φ, j => by
    have ih := testBit_bitsNum (fun k : Fin b => φ k.castSucc)
    have hlt : bitsNum (fun k : Fin b => φ k.castSucc) < 2 ^ b := by
      apply Nat.lt_pow_two_of_testBit
      intro i hi
      rw [ih, dif_neg (by omega)]
    rw [bitsNum_succ, testBit_add_bit _ _ _ hlt]
    by_cases hj : j < b
    · rw [if_pos hj, dif_pos (by omega), ih, dif_pos hj]; rfl
    · rw [if_neg hj]
      by_cases hj' : j = b
      · subst hj'; simp; rfl
      · rw [dif_neg (by omega)]; simp [hj']

theorem bitsNum_inj {b : ℕ} : Function.Injective (bitsNum (b := b)) := by
  intro φ ψ h
  funext k
  have := congrArg (fun m => m.testBit k.val) h
  simpa [testBit_bitsNum] using this

theorem stateNum_eq (b : ℕ) (q : Fin (2 ^ b)) :
    stateNum b q = bitsNum ((stateEquiv b).symm q) := rfl

theorem ds_even (k : ℕ) : (Nat.digits 2 (2 * k)).sum = (Nat.digits 2 k).sum := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [Nat.digits_def' (b := 2) (n := 2 * k) (by norm_num) (by omega),
      show 2 * k % 2 = 0 by omega, show 2 * k / 2 = k by omega]
    simp

theorem ds_odd (k : ℕ) : (Nat.digits 2 (2 * k + 1)).sum = (Nat.digits 2 k).sum + 1 := by
  rw [Nat.digits_def' (b := 2) (n := 2 * k + 1) (by norm_num) (by omega),
    show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega]
  simp [add_comm]

theorem pv_odd (k : ℕ) : padicValNat 2 (2 * k + 1) = 0 :=
  padicValNat.eq_zero_of_not_dvd (by omega)

theorem pv_even (k : ℕ) : padicValNat 2 (2 * k + 1 + 1) = padicValNat 2 (k + 1) + 1 := by
  rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, padicValNat.mul (by norm_num) (by omega),
    padicValNat.self (by norm_num)]
  ring

/-- A number below `2 ^ b` has at most `b` binary ones. -/
theorem ds_le : ∀ b i, i < 2 ^ b → (Nat.digits 2 i).sum ≤ b
  | 0, i, h => by
    have : i = 0 := by simpa using h
    subst this; simp
  | b + 1, i, h => by
    rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
    · rw [ds_even]
      have := ds_le b k (by rw [pow_succ] at h; omega)
      omega
    · rw [ds_odd]
      have := ds_le b k (by rw [pow_succ] at h; omega)
      omega

/-- The trailing ones of `i` are among its ones. -/
theorem pv_le_ds (i : ℕ) : padicValNat 2 (i + 1) ≤ (Nat.digits 2 i).sum := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
    · rw [pv_odd]; omega
    · rw [pv_even, ds_odd]
      have := ih k (by omega)
      omega

/-- The position written by leaf `i` exists in a state of `b ≥ 1` bits. -/
theorem pos_lt (b i : ℕ) (hb : 1 ≤ b) (hi : i < 2 ^ b) :
    (Nat.digits 2 i).sum - padicValNat 2 (i + 1) < b := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
  · rw [ds_even]
    have := ds_le c k (by rw [pow_succ] at hi; omega)
    omega
  · rw [pv_even, ds_odd]
    have := ds_le c k (by rw [pow_succ] at hi; omega)
    omega

/-- `combineUp` pops the top `t` entries of a stack that stores the bits of `u`,
computing `popsNum`. -/
theorem combineUp_pops (op : ℕ → ℕ → Bool → Bool → Bool) (i h u : ℕ) (bit : Bool) :
    ∀ (t r : ℕ) (S : List Bool), t ≤ S.length →
      (∀ k < t, S[k]? = some (u.testBit (h - (r + k + 1)))) →
      combineUp op i t r (popsNum op i h u r bit) S =
        popsNum op i h u (r + t) bit :: S.drop t
  | 0, r, S, _, _ => by simp [combineUp]
  | t + 1, r, [], hl, _ => by simp at hl
  | t + 1, r, l :: rest, hl, hS => by
    have h0 := hS 0 (by omega)
    simp only [List.getElem?_cons_zero, Option.some.injEq, Nat.add_zero] at h0
    have ih := combineUp_pops op i h u bit t (r + 1) rest (by simpa using hl) (fun k hk => by
      have := hS (k + 1) (by omega)
      rw [List.getElem?_cons_succ] at this
      rw [this, show r + (k + 1) + 1 = r + 1 + k + 1 by omega])
    rw [combineUp, h0, show r + (t + 1) = r + 1 + t by omega, List.drop_succ_cons, ← ih]
    rfl

/-- The stack step on the live stack of a state. -/
theorem stackStep_unpad (op : ℕ → ℕ → Bool → Bool → Bool) (b i : ℕ) (hi : i < 2 ^ b)
    (bit : Bool) (φ : Fin b → Bool) :
    stackStep op i bit (unpadStack i φ) =
      popsNum op i (Nat.digits 2 i).sum (bitsNum φ) (padicValNat 2 (i + 1)) bit ::
        ((List.ofFn φ).take ((Nat.digits 2 i).sum - padicValNat 2 (i + 1))).reverse := by
  have hh := ds_le b i hi
  have ht := pv_le_ds i
  have hlen : (unpadStack i φ).length = (Nat.digits 2 i).sum := by
    simp [unpadStack]; omega
  have := combineUp_pops op i (Nat.digits 2 i).sum (bitsNum φ) bit (padicValNat 2 (i + 1)) 0
    (unpadStack i φ) (by omega) (fun k hk => by
      rw [Nat.zero_add, testBit_bitsNum, dif_pos (by omega)]
      unfold unpadStack
      rw [List.getElem?_reverse (by simp; omega)]
      simp only [List.length_take, List.length_ofFn]
      rw [min_eq_left hh, show (Nat.digits 2 i).sum - 1 - k = (Nat.digits 2 i).sum - (k + 1) by omega,
        List.getElem?_take_of_lt (by omega), List.getElem?_ofFn, dif_pos (by omega)])
  rw [Nat.zero_add] at this
  unfold stackStep
  rw [show popsNum op i (Nat.digits 2 i).sum (bitsNum φ) 0 bit = bit from rfl] at this
  rw [this]
  congr 1
  unfold unpadStack
  rw [List.drop_reverse]
  simp only [List.length_take, List.length_ofFn]
  rw [min_eq_left hh, List.take_take, min_eq_left (by omega)]

/-- The transition on states is `stepNum` on state numbers. -/
theorem core (op : ℕ → ℕ → Bool → Bool → Bool) (b i : ℕ) (hb : 1 ≤ b) (hi : i < 2 ^ b)
    (bit : Bool) (φ : Fin b → Bool) :
    bitsNum (slabTransition op b i bit φ) = stepNum op i bit (bitsNum φ) := by
  have hn := pos_lt b i hb hi
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_bitsNum, stepNum, testBit_add_bit _ _ _ (Nat.mod_lt _ (by positivity)),
    Nat.testBit_mod_two_pow]
  unfold slabTransition padStack
  simp only [stackStep_unpad op b i hi]
  generalize popsNum op i (Nat.digits 2 i).sum (bitsNum φ) (padicValNat 2 (i + 1)) bit = w
  generalize (Nat.digits 2 i).sum - padicValNat 2 (i + 1) = n at hn ⊢
  rw [List.reverse_cons, List.reverse_reverse]
  rcases lt_trichotomy j n with hj | rfl | hj
  · have hjb : j < b := by omega
    rw [dif_pos hjb, if_pos hj, testBit_bitsNum, dif_pos hjb]
    simp [hj, hjb, List.getD_eq_getElem?_getD, List.getElem?_append]
  · rw [dif_pos hn, if_neg (lt_irrefl _)]
    simp [List.getD_eq_getElem?_getD, Nat.min_eq_left hn.le]
  · rw [if_neg (by omega)]
    obtain ⟨d, rfl⟩ : ∃ d, j = n + d + 1 := ⟨j - n - 1, by omega⟩
    simp [List.getD_eq_getElem?_getD, Nat.min_eq_left hn.le]
    omega

end CatalyticNC2.Sol_wordMatrix_entry_pos

open CatalyticNC2.Sol_wordMatrix_entry_pos in
theorem solution (C : Circuit) (x : List Bool) (b v : ℕ) (hb : 1 ≤ b)
    (h : Fin C.length → ZMod 2) (i : Fin (2 ^ (b + 1) - 1)) (q q' : Fin (2 ^ b)) :
    wordMatrix C x b v h i q q' =
      if i.val < 2 ^ b then
        (if stepNum (slabOp C x b v) i.val (vecBit h (slabGate C b v i.val)) (stateNum b q) =
          stateNum b q' then 1 else 0)
      else (if q = q' then 1 else 0) := by
  unfold wordMatrix
  by_cases hi : i.val < 2 ^ b
  · rw [if_pos hi, if_pos hi, Matrix.reindex_apply, Matrix.submatrix_apply]
    unfold slabMatrix
    refine if_congr ?_ rfl rfl
    rw [stateNum_eq, stateNum_eq, ← core _ b i.val hb hi]
    exact ⟨fun h' => congrArg bitsNum h', fun h' => bitsNum_inj h'⟩
  · rw [if_neg hi, if_neg hi, Matrix.one_apply]
