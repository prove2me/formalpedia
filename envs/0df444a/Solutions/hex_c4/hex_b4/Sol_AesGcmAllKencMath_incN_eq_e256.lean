-- Prove2me | solution 1 for AesGcmAllKencMath.incN_eq_e256
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:47:08.844051+00:00
-- url     : https://prove2.me/submissions/e04bf86b-6f87-42b9-a8f3-7423f0509993

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec

section
-- module Solutions.AesGcmKencD256.AllKenc_KdecCtr
/-! # Mathematics of the unroll8 decrypt kernels, independent of the machine code

* counter mode over whole blocks, block by block (`gctr_blocks`);
* the code's 32-bit counter (`rev32`, add to lane 3, `rev32`) is `incN` (`ctr_bytes`);
* GHASH over concatenated byte strings (`ghashFrom_append`);
* the aggregated GHASH of any number of blocks with one sum of products by `H^n … H^1`
  (`G_agg`), which the kernels use with 1 to 8 blocks. -/

namespace AesGcmAllKencMath

open AesGcmDebian Sp80038D Fips197

/-! ## Chunks -/

/-! ## Counter mode, block by block -/

/-! ## The code's counter -/

theorem inc32_eq (X : BitVec 128) :
    inc32 X = X.extractLsb' 32 96 ++ (X.extractLsb' 0 32 + 1#32) := by
  have e : (X + 1#128).extractLsb' 0 32 = X.extractLsb' 0 32 + 1#32 := by
    rw [← BitVec.setWidth_eq_extractLsb' (by omega), ← BitVec.setWidth_eq_extractLsb' (by omega),
      BitVec.setWidth_add _ _ (by omega)]
    rfl
  rw [← e]
  unfold inc32
  rw [show (X + 1 : BitVec 128) = X + 1#128 from rfl]
  generalize X + 1#128 = Y
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_not]
  interval_cases i <;> simp

theorem incN_eq_e256_oai (n : Nat) (X : BitVec 128) :
    incN n X = X.extractLsb' 32 96 ++ (X.extractLsb' 0 32 + BitVec.ofNat 32 n) := by
  induction n generalizing X with
  | zero =>
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    show X.getLsbD i = (X.extractLsb' 32 96 ++ (X.extractLsb' 0 32 + 0#32)).getLsbD i
    rw [BitVec.add_zero, BitVec.getLsbD_append]
    by_cases h : i < 32
    · simp [h]
    · simp only [h, BitVec.getLsbD_extractLsb', decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [show 32 + (i - 32) = i by omega, decide_eq_true (by omega : i - 32 < 96), Bool.true_and]
  | succ n ih =>
    show incN n (inc32 X) = _
    rw [ih, inc32_eq]
    have h1 : (X.extractLsb' 32 96 ++ (X.extractLsb' 0 32 + 1#32)).extractLsb' 32 96 =
        X.extractLsb' 32 96 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have : ¬ 32 + i < 32 := by omega
      rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, if_neg (by simpa using this),
        show 32 + i - 32 = i by omega, BitVec.getLsbD_extractLsb']
      simp [hi]
    have h2 : (X.extractLsb' 32 96 ++ (X.extractLsb' 0 32 + 1#32)).extractLsb' 0 32 =
        X.extractLsb' 0 32 + 1#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_extractLsb', Nat.zero_add, BitVec.getLsbD_append, if_pos (by simpa using hi)]
      simp [hi]
    rw [h1, h2, BitVec.add_assoc]
    congr 2
    apply BitVec.eq_of_toNat_eq
    simp [Nat.add_comm]

/-! ## GHASH over byte strings -/

/-! ## Aggregated GHASH -/

end AesGcmAllKencMath
end

theorem solution : type_of% @AesGcmAllKencMath.incN_eq_e256_oai := @AesGcmAllKencMath.incN_eq_e256_oai
