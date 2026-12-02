-- Prove2me | solution 1 for AesGcmPlain.aes_gctr_pg
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T09:03:52.963347+00:00
-- url     : https://prove2.me/submissions/5025fb21-1370-4ace-b4f3-b3e0d0fd2e17

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_16.hex_24.Def_PlnG000

section
-- module Solutions.AesGcmDebianAllPlainF.Kdec.Base.Ctr
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # Mathematics of the unroll8 decrypt kernels, independent of the machine code

* counter mode over whole blocks, block by block (`gctr_blocks`);
* the code's 32-bit counter (`rev32`, add to lane 3, `rev32`) is `incN` (`ctr_bytes`);
* GHASH over concatenated byte strings (`ghashFrom_append`);
* the aggregated GHASH of any number of blocks with one sum of products by `H^n … H^1`
  (`G_agg`), which the kernels use with 1 to 8 blocks. -/

namespace AesGcmKdec

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Sp80038D Fips197 AesGcmGh

/-! ## Chunks -/

/-! ## Counter mode, block by block -/

theorem incN_zero (c : BitVec 128) : incN 0 c = c := by rw [incN]

theorem incN_succ' (k : Nat) (c : BitVec 128) : incN (k + 1) c = inc32 (incN k c) := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih => exact ih (inc32 c)

theorem gctr_fold (E : BitVec 128 → List (BitVec 8)) (c : BitVec 128) (L : List (List (BitVec 8))) :
    ∀ (k : Nat) (acc : List (BitVec 8)),
    (L.foldl (fun (acc : List (BitVec 8) × BitVec 128) Xi =>
      (acc.1 ++ xorBytes Xi (E acc.2), inc32 acc.2)) (acc, incN k c)).1 =
    acc ++ ((L.zipIdx k).flatMap fun p => xorBytes p.1 (E (incN p.2 c))) := by
  induction L with
  | nil => intro k acc; simp
  | cons a L ih =>
    intro k acc
    simp only [List.foldl_cons, ← incN_succ', List.zipIdx_cons, List.flatMap_cons]
    rw [ih (k + 1), List.append_assoc]

/-- `GCTR` block by block. -/
theorem gctr_eq_flatMap (key x : List (BitVec 8)) (icb : BitVec 128) :
    gctr key icb x =
      (chunks16 x).zipIdx.flatMap fun p => xorBytes p.1 (encrypt key (bytesOfBlock (incN p.2 icb))) := by
  have h := gctr_fold (fun b => encrypt key (bytesOfBlock b)) icb (chunks16 x) 0 []
  rw [incN_zero, List.nil_append] at h
  exact h

theorem gctr_block (key x : List (BitVec 8)) (icb : BitVec 128) (hx : x.length = 16) :
    gctr key icb x = xorBytes x (encrypt key (bytesOfBlock icb)) := by
  have h : chunks16 x = [x] := by
    unfold chunks16
    rw [show (x.length + 15) / 16 = 1 by omega]
    simp [List.take_of_length_le (Nat.le_of_eq hx)]
  rw [gctr_eq_flatMap, h]
  simp [incN]

/-! ## The code's counter -/

theorem ex_hi (a : BitVec 32) (b c d : BitVec 32) :
    (a ++ b ++ c ++ d).extractLsb' 96 32 = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h1 : ¬ 96 + i < 32 := by omega
  have h2 : ¬ 96 + i - 32 < 32 := by omega
  have h3 : ¬ 96 + i - 32 - 32 < 32 := by omega
  have e : 96 + i - 32 - 32 - 32 = i := by omega
  rw [BitVec.getLsbD_extractLsb']
  simp only [BitVec.getLsbD_append, h1, h2, h3, ↓reduceIte, e, hi, decide_true, Bool.true_and]

theorem rev32q_addTop_rev32q (i : BitVec 32) (v : BitVec 128) :
    rev32q (addTop i (rev32q v)) =
      bswap32 (bswap32 (v.extractLsb' 96 32) + i) ++ v.extractLsb' 0 96 := by
  have h1 : (rev32q v).extractLsb' 96 32 = bswap32 (v.extractLsb' 96 32) := ex_hi _ _ _ _
  have h2 : (rev32q v).extractLsb' 0 96 =
      bswap32 (v.extractLsb' 64 32) ++ bswap32 (v.extractLsb' 32 32) ++ bswap32 (v.extractLsb' 0 32) := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [rev32q, bswap32, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    interval_cases j <;> simp
  unfold addTop
  rw [h1, h2]
  generalize bswap32 (v.extractLsb' 96 32) + i = t
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [rev32q, bswap32, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases j <;> simp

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

theorem incN_eq (n : Nat) (X : BitVec 128) :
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

/-- The block (SP 800-38D) held by the 16 bytes of the register value `v` is `v` with its bytes
reversed. -/
theorem blockOfBytes_leBytes (v : BitVec 128) :
    blockOfBytes (leBytes 16 v) =
      v.extractLsb' 0 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 24 8 ++
      v.extractLsb' 32 8 ++ v.extractLsb' 40 8 ++ v.extractLsb' 48 8 ++ v.extractLsb' 56 8 ++
      v.extractLsb' 64 8 ++ v.extractLsb' 72 8 ++ v.extractLsb' 80 8 ++ v.extractLsb' 88 8 ++
      v.extractLsb' 96 8 ++ v.extractLsb' 104 8 ++ v.extractLsb' 112 8 ++ v.extractLsb' 120 8 := by
  have h : leBytes 16 v = [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8,
      v.extractLsb' 24 8, v.extractLsb' 32 8, v.extractLsb' 40 8, v.extractLsb' 48 8,
      v.extractLsb' 56 8, v.extractLsb' 64 8, v.extractLsb' 72 8, v.extractLsb' 80 8,
      v.extractLsb' 88 8, v.extractLsb' 96 8, v.extractLsb' 104 8, v.extractLsb' 112 8,
      v.extractLsb' 120 8] := rfl
  rw [h]
  generalize v.extractLsb' 0 8 = a0, v.extractLsb' 8 8 = a1, v.extractLsb' 16 8 = a2,
    v.extractLsb' 24 8 = a3, v.extractLsb' 32 8 = a4, v.extractLsb' 40 8 = a5,
    v.extractLsb' 48 8 = a6, v.extractLsb' 56 8 = a7, v.extractLsb' 64 8 = a8,
    v.extractLsb' 72 8 = a9, v.extractLsb' 80 8 = a10, v.extractLsb' 88 8 = a11,
    v.extractLsb' 96 8 = a12, v.extractLsb' 104 8 = a13, v.extractLsb' 112 8 = a14,
    v.extractLsb' 120 8 = a15
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [blockOfBytes, List.foldl_cons, List.foldl_nil, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  interval_cases i <;> simp

/-- **The code's counter.** Byte-reversing the lanes of the counter block `v`, adding `i` to the top
lane and byte-reversing again gives the bytes of `inc_32` applied `i` times. -/
theorem ctr_bytes (i : Nat) (v : BitVec 128) :
    leBytes 16 (rev32q (addTop (BitVec.ofNat 32 i) (rev32q v))) =
      bytesOfBlock (incN i (blockOfBytes (leBytes 16 v))) := by
  rw [rev32q_addTop_rev32q, incN_eq]
  have h1 : (blockOfBytes (leBytes 16 v)).extractLsb' 0 32 = bswap32 (v.extractLsb' 96 32) := by
    rw [blockOfBytes_leBytes]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [bswap32, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    interval_cases j <;> simp
  have h2 : bytesOfBlock ((blockOfBytes (leBytes 16 v)).extractLsb' 32 96 ++
        (bswap32 (v.extractLsb' 96 32) + BitVec.ofNat 32 i)) =
      leBytes 16 (bswap32 (bswap32 (v.extractLsb' 96 32) + BitVec.ofNat 32 i) ++
        v.extractLsb' 0 96) := by
    rw [blockOfBytes_leBytes]
    generalize bswap32 (v.extractLsb' 96 32) + BitVec.ofNat 32 i = t
    unfold bytesOfBlock leBytes
    apply List.map_congr_left
    intro k hk
    have hk : k < 16 := List.mem_range.mp hk
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [bswap32, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    interval_cases k <;> interval_cases j <;> simp
  rw [h1, h2]

/-! ## GHASH over byte strings -/

/-! ## Aggregated GHASH -/

end AesGcmKdec
end

section
-- module Solutions.AesGcmDebianAllPlainF.Kdec.Base.Aes
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # The AES bridge: `AESE`/`AESMC` against FIPS 197 (ported from our AES-GCM pilot), and the
decrypt kernels' per-block output

`evalAesOp` unrolls under `simp` into an OR of shifted bytes; `byte_ofNat_shift` extracts one
byte from such a chain. The semantics' tables (`aesSBoxTable`, `gfMul`) agree with FIPS 197's
`SBOX`/`XTIMES` on all 256 bytes (`decide +kernel`). -/

set_option autoImplicit false

namespace AesGcmKdec

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Fips197

theorem sbox_table : ∀ y < 256,
    BitVec.ofNat 8 (aesSBoxTable[y]!).toNat = sbox (BitVec.ofNat 8 y) := by decide +kernel

theorem gfMul2_table : ∀ y < 256,
    BitVec.ofNat 8 (gfMul 2 (UInt8.ofNat y)).toNat = xtimes (BitVec.ofNat 8 y) := by decide +kernel

theorem gfMul3_table : ∀ y < 256,
    BitVec.ofNat 8 (gfMul 3 (UInt8.ofNat y)).toNat = xtimes (BitVec.ofNat 8 y) ^^^ BitVec.ofNat 8 y := by
  decide +kernel

theorem extract_or {w : Nat} (a b : BitVec w) (s n : Nat) :
    (a ||| b).extractLsb' s n = a.extractLsb' s n ||| b.extractLsb' s n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

theorem extract_xor {w : Nat} (a b : BitVec w) (s n : Nat) :
    (a ^^^ b).extractLsb' s n = a.extractLsb' s n ^^^ b.extractLsb' s n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

theorem testBit_ge8 {x : Nat} (hx : x < 256) {k : Nat} (hk : 8 ≤ k) : x.testBit k = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (by
    calc 256 = 2 ^ 8 := rfl
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk))

/-- One byte out of a shifted small value. -/
theorem byte_ofNat_shift (x : Nat) (hx : x < 256) (s j : Nat) (hs : s % 8 = 0) (hs2 : s < 128)
    (hj : j < 16) :
    (BitVec.ofNat 128 x <<< s).extractLsb' (8 * j) 8 = if s = 8 * j then BitVec.ofNat 8 x else 0#8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, hi,
    decide_true, Bool.true_and]
  by_cases h : s = 8 * j
  · subst h
    rw [if_pos rfl, BitVec.getLsbD_ofNat]
    simp [show 8 * j + i < 128 by omega, show i < 128 by omega, hi]
  · rw [if_neg h]
    simp only [BitVec.getLsbD_zero]
    by_cases h2 : 8 * j + i < s
    · simp [h2]
    · have : 8 ≤ 8 * j + i - s := by omega
      simp [h2, testBit_ge8 hx this]

theorem ofNat_byte {w : Nat} (v : BitVec w) (s : Nat) :
    BitVec.ofNat 8 ((v.toNat >>> s) % 256) = v.extractLsb' s 8 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

theorem ofNat_byte_xor {w : Nat} (a b : BitVec w) (s : Nat) :
    BitVec.ofNat 8 (((a.toNat ^^^ b.toNat) >>> s) % 256) = (a ^^^ b).extractLsb' s 8 := by
  rw [← ofNat_byte]; simp


theorem byteP_ofNat_shift (x : Nat) (hx : x < 256) (s p : Nat) (hs : s % 8 = 0) (hs2 : s < 128)
    (hp : p % 8 = 0) (hp2 : p < 128) :
    (BitVec.ofNat 128 x <<< s).extractLsb' p 8 = if s = p then BitVec.ofNat 8 x else 0#8 := by
  have := byte_ofNat_shift x hx s (p / 8) hs hs2 (by omega)
  rwa [show 8 * (p / 8) = p by omega] at this

theorem byteP_ofNat (x : Nat) (hx : x < 256) (p : Nat) (hp : p % 8 = 0) (hp2 : p < 128) :
    (BitVec.ofNat 128 x).extractLsb' p 8 = if 0 = p then BitVec.ofNat 8 x else 0#8 := by
  have := byteP_ofNat_shift x hx 0 p (by decide) (by decide) hp hp2
  simpa using this

theorem u8_lt (u : UInt8) : u.toNat < 256 := u.toNat_lt

theorem mod256_lt (x : Nat) : x % 256 < 256 := Nat.mod_lt _ (by decide)

theorem ofNat_byte_xor0 {w : Nat} (a b : BitVec w) :
    BitVec.ofNat 8 ((a.toNat ^^^ b.toNat) % 256) = (a ^^^ b).extractLsb' 0 8 := by
  have := ofNat_byte_xor a b 0
  simpa using this

set_option maxHeartbeats 4000000 in
theorem aese_byte (d n : BitVec 128) : ∀ j, j < 16 →
    (evalAesOp .AESE d n).extractLsb' (8 * j) 8 = sbox ((d ^^^ n).extractLsb' (8 * aesePerm j) 8) := by
  simp [evalAesOp, List.range']
  intro j hj
  interval_cases j <;>
  · simp (disch := first | decide | apply u8_lt | apply mod256_lt) only [extract_or, byteP_ofNat_shift,
      byteP_ofNat]
    simp only [Nat.reduceMul, Nat.reduceEqDiff, if_true, if_false, BitVec.or_zero, BitVec.zero_or,
      aesePerm, List.getD_cons_zero, List.getD_cons_succ, ite_true, ite_false, OfNat.ofNat_ne_zero,
      Nat.zero_add]
    simp (disch := apply mod256_lt) only [sbox_table, ofNat_byte_xor, ofNat_byte_xor0]


theorem xor_shl {w : Nat} (a b : BitVec w) (s : Nat) : (a ^^^ b) <<< s = (a <<< s) ^^^ (b <<< s) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]; cases decide (i < s) <;> simp

theorem ofNat_byte0 {w : Nat} (v : BitVec w) : BitVec.ofNat 8 (v.toNat % 256) = v.extractLsb' 0 8 := by
  have := ofNat_byte v 0
  simpa using this

set_option maxHeartbeats 4000000 in
theorem aesmc_byte (d n : BitVec 128) : ∀ j, j < 16 →
    (evalAesOp .AESMC d n).extractLsb' (8 * j) 8 = mcByte n j := by
  simp [evalAesOp, List.range']
  intro j hj
  interval_cases j <;>
  · simp (disch := first | decide | apply u8_lt | apply mod256_lt) only [extract_or, extract_xor, xor_shl,
      byteP_ofNat_shift, byteP_ofNat]
    simp only [Nat.reduceMul, Nat.reduceEqDiff, if_true, if_false, BitVec.or_zero, BitVec.zero_or,
      BitVec.xor_zero, BitVec.zero_xor, ite_true, ite_false, OfNat.ofNat_ne_zero, Nat.zero_add]
    simp (disch := apply mod256_lt) only [gfMul2_table, gfMul3_table, ofNat_byte, ofNat_byte0]
    simp [mcByte]


/-! ## On byte lists -/

theorem L16_xor (a b : BitVec 128) : L16 (a ^^^ b) = xorBytes (L16 a) (L16 b) := by
  apply List.ext_getElem (by simp [leBytes, xorBytes])
  intro j h1 h2
  simp [leBytes, xorBytes, extract_xor]

theorem L16_aese (d n : BitVec 128) :
    L16 (evalAesOp .AESE d n) = shiftRows (subBytes (xorBytes (L16 d) (L16 n))) := by
  apply List.ext_getElem (by simp [leBytes, shiftRows])
  intro j h1 h2
  simp only [L16, leBytes, List.length_map, List.length_range] at h1
  simp only [L16, leBytes, List.getElem_map, List.getElem_range, shiftRows]
  rw [aese_byte d n j h1]
  interval_cases j <;> simp [aesePerm, subBytes, xorBytes, extract_xor]

theorem L16_aesmc (d n : BitVec 128) : L16 (evalAesOp .AESMC d n) = mixColumns (L16 n) := by
  apply List.ext_getElem (by simp [leBytes, mixColumns])
  intro j h1 h2
  simp only [L16, leBytes, List.length_map, List.length_range] at h1
  simp only [L16, leBytes, List.getElem_map, List.getElem_range, mixColumns]
  rw [aesmc_byte d n j h1]
  interval_cases j <;> simp [mcByte] <;> ac_rfl

/-- One full AES round on the register: `AESMC (AESE s k)`. -/
theorem L16_round (s k : BitVec 128) :
    L16 (evalAesOp .AESMC (evalAesOp .AESE s k) (evalAesOp .AESE s k)) =
      mixColumns (shiftRows (subBytes (xorBytes (L16 s) (L16 k)))) := by
  rw [L16_aesmc, L16_aese]


/-! ## The cipher -/

theorem cipher_eq (inp ek : List (BitVec 8)) (nr : Nat) (hnr : 1 ≤ nr) (K : Nat → BitVec 128)
    (p : BitVec 128) (hp : L16 p = inp) (hK : ∀ j, j ≤ nr → L16 (K j) = (ek.drop (16 * j)).take 16) :
    L16 (evalAesOp .AESE (wst K p (nr - 1)) (K (nr - 1)) ^^^ K nr) = cipher inp nr ek := by
  have inv : ∀ j, j ≤ nr - 1 →
      (List.range j).foldl (fun s j => xorBytes (mixColumns (shiftRows (subBytes s)))
        ((ek.drop (16 * (j + 1))).take 16)) (xorBytes inp ((ek.drop (16 * 0)).take 16)) =
      xorBytes (L16 (wst K p j)) (L16 (K j)) := by
    intro j
    induction j with
    | zero => intro; simp only [List.range_zero, List.foldl_nil, wst]; rw [hp, hK 0 (by omega)]
    | succ j ih =>
      intro hj
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega), wst,
        L16_round, hK (j + 1) (by omega)]
  unfold cipher
  simp only
  rw [inv (nr - 1) le_rfl, L16_xor, L16_aese, hK nr le_rfl]

/-- **One block of the kernels' counter mode.** With round keys `K j` holding the key schedule of
`key` and `p` holding the counter block, the register value `ct ⊕ AESE (…) ⊕ K nr` (the final
`EOR3`) holds the bytes of the input block `ct` XORed with `CIPH_K` of the counter block. -/
theorem block_out (key : List (BitVec 8)) (K : Nat → BitVec 128) (p ct : BitVec 128)
    (hnr : 1 ≤ rounds key.length)
    (hK : ∀ j, j ≤ rounds key.length → L16 (K j) = ((expandedKey key).drop (16 * j)).take 16) :
    L16 (ct ^^^ evalAesOp .AESE (wst K p (rounds key.length - 1)) (K (rounds key.length - 1)) ^^^
        K (rounds key.length)) = xorBytes (L16 ct) (encrypt key (L16 p)) := by
  rw [BitVec.xor_assoc, L16_xor, cipher_eq (L16 p) (expandedKey key) (rounds key.length) hnr K p rfl hK]
  rfl

/-! ## Lengths and block-boundary splits (the loop invariant on the output buffer) -/

end AesGcmKdec
end

section
-- module Solutions.AesGcmDebianAllPlainF.PMath
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # Mathematics of the plain (`aes-gcm-armv8_64`) kernels, independent of the machine code

The plain kernels build each counter block in general registers: `x10` holds bytes 0–7 of `ivec`,
the low word of `x11` bytes 8–11, and `w12` the byte-reversed 32-bit counter, so the block is
`fmov d, x10; fmov v.d[1], x9` with `x9 = (rev w12) << 32 | w11` (`ctrW`).  The output halves are
XORed with the last round key held in `x13`/`x14` and stored with `stp`.  At the end
`str w9, [x16, #12]` writes the next counter word back to `ivec`. -/

set_option autoImplicit false

namespace AesGcmPlain

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 AesGcmAllFw AesGcmGh Sp80038D Fips197

theorem ctrW_eq (c0 : BitVec 128) (j : Nat) :
    ctrW c0 j = AesGcmKdec.rev32q (AesGcmKdec.addTop (BitVec.ofNat 32 j) (AesGcmKdec.rev32q c0)) := by
  rw [AesGcmKdec.rev32q_addTop_rev32q, ctrW]
  generalize AesGcmKdec.bswap32 (AesGcmKdec.bswap32 (c0.extractLsb' 96 32) + BitVec.ofNat 32 j) = t
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h1 : i < 64
  · simp [h1, show i < 96 by omega, hi]
  · by_cases h2 : i - 64 < 32
    · simp [h1, h2, show i < 96 by omega, show 64 + (i - 64) = i by omega]
    · simp [h1, h2, show ¬ i < 96 by omega, show i - 64 - 32 = i - 96 by omega]

/-- **The plain kernels' counter.** The block `ctrW c0 j` holds the bytes of `inc_32` applied `j`
times to the initial counter block. -/
theorem ctrW_bytes (c0 : BitVec 128) (j : Nat) :
    leBytes 16 (ctrW c0 j) = bytesOfBlock (incN j (blockOfBytes (leBytes 16 c0))) := by
  rw [ctrW_eq, AesGcmKdec.ctr_bytes]

/-! ## The counter written back to `ivec` -/

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainF.PAes
/-! # The plain kernels' AES terms against FIPS 197 and SP 800-38D

`aesPre nr K p` (the state before the last round key, which the kernels XOR in from `x13`/`x14`)
with round keys `K` holding the key schedule gives `encrypt`; on the counter block `ctrW c0 j` it
gives block `j` of `GCTR`. -/

set_option autoImplicit false

namespace AesGcmPlain

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 AesGcmAllFw AesGcmGh Sp80038D Fips197

theorem wstP_eq (K : Nat → BitVec 128) (p : BitVec 128) : ∀ j, wstP K p j = AesGcmKdec.wst K p j
  | 0 => rfl
  | j + 1 => by rw [wstP, AesGcmKdec.wst, wstP_eq K p j]; rfl

/-! ## Byte order of the GHASH blocks -/

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainF.EBlock
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # An output block of the plain encrypt kernels is a block of `GCTR`

The kernels compute `p ⊕ K nr ⊕ aesPre nr K c` (the plaintext XORed with the last round key in
general registers, then with the AES state before the last round key). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmPlain

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 AesGcmAllFw AesGcmGh Sp80038D Fips197

/-- One output block: the input bytes XORed with `CIPH_K` of the counter bytes. -/
theorem aes_block (key : List (BitVec 8)) (hnr : 1 ≤ rounds key.length) (K : Nat → BitVec 128)
    (hK : KeysOkN (rounds key.length) key K) (p c : BitVec 128) :
    leBytes 16 (p ^^^ K (rounds key.length) ^^^ aesPre (rounds key.length) K c) =
      xorBytes (leBytes 16 p) (encrypt key (leBytes 16 c)) := by
  have h := AesGcmKdec.block_out key K c p hnr hK
  rw [← h, aesPre, wstP_eq]
  congr 1
  ac_rfl

/-- Output block `j` of the message. -/
theorem aes_gctr_pg_oai (key : List (BitVec 8)) (hnr : 1 ≤ rounds key.length) (K : Nat → BitVec 128)
    (hK : KeysOkN (rounds key.length) key K) (p c0 : BitVec 128) (j : Nat) :
    leBytes 16 (p ^^^ K (rounds key.length) ^^^ aesPre (rounds key.length) K (ctrW c0 j)) =
      gctr key (incN j (blockOfBytes (leBytes 16 c0))) (leBytes 16 p) := by
  rw [aes_block key hnr K hK, ctrW_bytes,
    AesGcmKdec.gctr_block key (leBytes 16 p) _ (by simp [leBytes])]

end AesGcmPlain
end

theorem solution : type_of% @AesGcmPlain.aes_gctr_pg_oai := @AesGcmPlain.aes_gctr_pg_oai
