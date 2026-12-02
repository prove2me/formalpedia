-- Prove2me | solution 1 for AesGcmDebianAll.Bs.layerA_pf_bs
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T08:35:06.85314+00:00
-- url     : https://prove2.me/submissions/5688ce4c-0dde-47d5-a1be-5fdd45751b19

import Mathlib.Tactic.IntervalCases
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_78.hex_c0.Def_BsD000
import Definitions.hex_3f.hex_94.Def_BsD001
import Theorems.hex_64.hex_d9.Thm_AesGcmDebianAll_Bs_checkA_ok_bs

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MathBits
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same _root_.Arm64.Heap.union_empty_left _root_.Arm64.Heap.union_empty_right
/-! # Bit-level behaviour of the vector operations of `Defs.lean` -/

set_option autoImplicit false

namespace AesGcmDebianAll.Bs

open AesGcmDebian AesGcmDebian.Fips197

/-! ## `vtbl` -/

theorem vtbl_eq (t idx : BitVec 128) : vtbl t idx =
    (List.range' 0 16).foldl (fun acc i => acc ||| (tblByte t idx i <<< (i * 8))) 0#128 := by
  unfold vtbl
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  rfl

theorem ff_bit (t : Nat) : (0xff#128).getLsbD t = decide (t < 8) := by
  rw [BitVec.getLsbD_ofNat]
  by_cases h : t < 8
  · interval_cases t <;> decide
  · have : (255 : Nat).testBit t = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 255 < 2 ^ 8)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [this, h]

theorem tblByte_high (t idx : BitVec 128) (i s : Nat) (hs : 8 ≤ s) :
    (tblByte t idx i).getLsbD s = false := by
  unfold tblByte
  split
  · simp [BitVec.getLsbD_and, ff_bit]; intro; omega
  · simp

theorem foldl_or_bit (f : Nat → BitVec 128) (hf : ∀ i s, 8 ≤ s → (f i).getLsbD s = false)
    (n q s : Nat) (hs : s < 8) (hq : 8 * q + s < 128) :
    ((List.range' 0 n).foldl (fun acc i => acc ||| (f i <<< (i * 8))) 0#128).getLsbD (8 * q + s)
      = (decide (q < n) && (f q).getLsbD s) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range'_concat, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, BitVec.getLsbD_or, ih, BitVec.getLsbD_shiftLeft]
    by_cases hqn : q = n
    · subst hqn
      have h1 : 8 * q + s - q * 8 = s := by omega
      simp [h1, hq]
      omega
    · by_cases hlt : q < n
      · have : 8 * q + s < n * 8 := by omega
        simp [hlt, this, show q < n + 1 by omega]
      · have h2 : 8 ≤ 8 * q + s - n * 8 := by omega
        simp [hlt, hf _ _ h2, show ¬ q < n + 1 by omega]

theorem idxByte_toNat (idx : BitVec 128) (q : Nat) :
    ((idx >>> (q * 8)) &&& 0xff#128).toNat = (idx.extractLsb' (8 * q) 8).toNat := by
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.extractLsb'_toNat]
  have : (0xff#128).toNat = 2 ^ 8 - 1 := by decide
  rw [this, Nat.and_two_pow_sub_one_eq_mod, Nat.mul_comm]

theorem getLsbD_vtbl (t idx : BitVec 128) (q s : Nat) (hq : q < 16) (hs : s < 8) :
    (vtbl t idx).getLsbD (8 * q + s) =
      (decide ((idx.extractLsb' (8 * q) 8).toNat < 16) &&
        t.getLsbD (8 * (idx.extractLsb' (8 * q) 8).toNat + s)) := by
  rw [vtbl_eq, foldl_or_bit _ (fun i s h => tblByte_high t idx i s h) 16 q s hs (by omega)]
  simp only [hq, decide_true, Bool.true_and]
  unfold tblByte
  rw [idxByte_toNat]
  split
  · rename_i h
    simp only [BitVec.getLsbD_and, ff_bit, hs, decide_true, Bool.and_true,
      BitVec.getLsbD_ushiftRight, Nat.mod_eq_of_lt h]
    simp only [h, decide_true, Bool.true_and]
    exact congrArg _ (by omega)
  · rename_i h; simp only [BitVec.getLsbD_zero, h, decide_false, Bool.false_and]

/-! ## `vext`, `vushr`, `vshl`, `rep8` -/

theorem getLsbD_vext (n m : BitVec 128) (k i : Nat) (hi : i < 128) :
    (vext n m k).getLsbD i =
      if i + 8 * k < 128 then n.getLsbD (i + 8 * k) else m.getLsbD (i + 8 * k - 128) := by
  unfold vext
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  have : k * 8 + i = i + 8 * k := by omega
  rw [this]

theorem getLsbD_vushr (x : BitVec 128) (k i : Nat) (hi : i < 128) :
    (vushr x k).getLsbD i = (decide (i % 64 + k < 64) && x.getLsbD (i + k)) := by
  unfold vushr
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb']
  by_cases h : i < 64
  · have hm : i % 64 = i := Nat.mod_eq_of_lt h
    by_cases h2 : i + k < 64
    · have e1 : k + i = i + k := by omega
      simp [h, hm, h2, e1]
    · have h3 : ¬ k + i < 64 := by omega
      simp [h, hm, h2, h3]
  · have hm : i % 64 = i - 64 := by omega
    by_cases h2 : i - 64 + k < 64
    · have e1 : 64 + (k + (i - 64)) = i + k := by omega
      have h3 : k + (i - 64) < 64 := by omega
      simp [h, hm, h2, h3, e1]
    · have h3 : ¬ k + (i - 64) < 64 := by omega
      simp [h, hm, h2, h3]

theorem getLsbD_vshl (x : BitVec 128) (k i : Nat) (hi : i < 128) :
    (vshl x k).getLsbD i = (decide (k ≤ i % 64) && x.getLsbD (i - k)) := by
  unfold vshl
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb']
  split
  · rename_i h
    rw [Nat.mod_eq_of_lt h]
    by_cases h2 : k ≤ i
    · simp [h, h2, show ¬ i < k by omega, show i - k < 64 by omega]
    · simp [h2, show i < k by omega]
  · rename_i h
    have h1 : i % 64 = i - 64 := by omega
    rw [h1]
    by_cases h2 : k ≤ i - 64
    · simp [h2, show ¬ i - 64 < k by omega, show i - 64 < 64 by omega,
        show i - 64 - k < 64 by omega]
      congr 1; omega
    · simp [h2, show i - 64 < k by omega]

theorem getLsbD_rep8 (b : BitVec 8) (i : Nat) (hi : i < 128) :
    (rep8 b).getLsbD i = b.getLsbD (i % 8) := by
  unfold rep8
  simp only [BitVec.getLsbD_append]
  split_ifs <;> exact congrArg _ (by omega)

/-! ## `vOfBytes`, `rv32`, `vcmtst`, `leBytes` -/

theorem getLsbD_vOfBytes (l : List (BitVec 8)) (q s : Nat) (hs : s < 8) (hq : 8 * q + s < 128) :
    (vOfBytes l).getLsbD (8 * q + s) = (l.getD q 0).getLsbD s := by
  induction l generalizing q with
  | nil => simp [vOfBytes]
  | cons b l ih =>
    simp only [vOfBytes, List.foldr_cons] at ih ⊢
    rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    cases q with
    | zero => simp [hs, show s < 128 by omega]
    | succ q =>
      have h1 : 8 * (q + 1) + s - 8 = 8 * q + s := by omega
      rw [h1, ih q (by omega)]
      simp [show ¬ 8 * (q + 1) + s < 8 by omega, hq,
        BitVec.getLsbD_of_ge b (8 * (q + 1) + s) (by omega)]

theorem getLsbD_rv32 (v : BitVec 128) (q s : Nat) (hq : q < 16) (hs : s < 8) :
    (rv32 v).getLsbD (8 * q + s) = v.getLsbD (8 * rvq q + s) := by
  unfold rv32
  rw [getLsbD_vOfBytes _ _ _ hs (by omega)]
  rw [List.getD_eq_getElem?_getD]
  simp [hq, BitVec.getLsbD_extractLsb', hs, rvq]

theorem rvq_rvq (q : Nat) (hq : q < 16) : rvq (rvq q) = q := by
  interval_cases q <;> rfl

theorem rvq_lt (q : Nat) (hq : q < 16) : rvq q < 16 := by
  unfold rvq; omega

/-- Byte value from its bits. -/
theorem byte_toNat (y : BitVec 8) : y.toNat =
    (y.getLsbD 0).toNat + 2 * (y.getLsbD 1).toNat + 4 * (y.getLsbD 2).toNat +
    8 * (y.getLsbD 3).toNat + 16 * (y.getLsbD 4).toNat + 32 * (y.getLsbD 5).toNat +
    64 * (y.getLsbD 6).toNat + 128 * (y.getLsbD 7).toNat := by
  revert y; decide

/-! ## Byte lists -/

theorem getD_xorBytes (a b : List (BitVec 8)) (i : Nat) (ha : i < a.length) (hb : i < b.length) :
    (xorBytes a b).getD i 0 = a.getD i 0 ^^^ b.getD i 0 := by
  unfold xorBytes
  simp [List.getD_eq_getElem?_getD, ha, hb]

theorem getD_shiftRows (s : List (BitVec 8)) (i : Nat) (hi : i < 16) :
    (shiftRows s).getD i 0 = s.getD (srIdx i) 0 := by
  unfold shiftRows
  simp [List.getD_eq_getElem?_getD, hi, srIdx]

theorem srIdx_lt (i : Nat) : srIdx i < 16 := by unfold srIdx; omega

end AesGcmDebianAll.Bs
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MathLin
attribute [-instance] _root_.AesGcmDebianAll.Bs.E8.instDecidableEqVOp
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same _root_.Arm64.Heap.union_empty_left _root_.Arm64.Heap.union_empty_right
/-! # A symbolic GF(2)-linear evaluator for the vector segments

Each register bit is tracked as an optional linear form: a `Nat` whose set bits name the
variables XORed together (variable `128 n + i` is bit `i` of the input register `n`, variable
`4096 + 128 j + i` is bit `i` of the environment entry `j`, variable `CI` is the constant `1`).
`none` means "unknown".  `symRun` is computed by the kernel; `symRun_sound` relates it to
`runOps`. -/

set_option autoImplicit false

namespace AesGcmDebianAll.Bs

open AesGcmDebian AesGcmDebian.Fips197

theorem evalF_xor (σ : Nat → Bool) (N a b : Nat) :
    evalF σ N (a ^^^ b) = (evalF σ N a ^^ evalF σ N b) := by
  induction N with
  | zero => simp [evalF]
  | succ N ih =>
    simp only [evalF, ih, Nat.testBit_xor]
    cases evalF σ N a <;> cases evalF σ N b <;> cases a.testBit N <;> cases b.testBit N <;>
      cases σ N <;> rfl

theorem evalF_zero (σ : Nat → Bool) (N : Nat) : evalF σ N 0 = false := by
  induction N with
  | zero => rfl
  | succ N ih => simp [evalF, ih]

theorem evalF_pow (σ : Nat → Bool) (N v : Nat) : evalF σ N (2 ^ v) = (decide (v < N) && σ v) := by
  induction N with
  | zero => simp [evalF]
  | succ N ih =>
    simp only [evalF, ih, Nat.testBit_two_pow]
    by_cases h : v = N
    · subst h; simp
    · have : ¬ N = v := fun e => h e.symm
      by_cases h2 : v < N
      · simp [h2, h, show v < N + 1 by omega]
      · simp [h2, h, show ¬ v < N + 1 by omega]

theorem ev_CF (V0 : VF) (env : Nat → BitVec 128) : ev V0 env CF = true := by
  unfold CF
  simp [ev, evalF_pow, sig, CI, NV]

theorem ev_var (V0 : VF) (env : Nat → BitVec 128) (n i : Nat) (hn : n < 32) (hi : i < 128) :
    ev V0 env (2 ^ (128 * n + i)) = (V0 n).getLsbD i := by
  simp only [ev, evalF_pow, sig, NV, CI]
  have h1 : 128 * n + i < 8192 := by omega
  have h2 : ¬ 128 * n + i = 8000 := by omega
  have h3 : 128 * n + i < 4096 := by omega
  have h4 : (128 * n + i) / 128 = n := by omega
  have h5 : (128 * n + i) % 128 = i := by omega
  simp [h1, h2, h3, h4, h5]

theorem ev_env (V0 : VF) (env : Nat → BitVec 128) (j i : Nat) (hj : j < 8) (hi : i < 128) :
    ev V0 env (2 ^ (4096 + 128 * j + i)) = (env j).getLsbD i := by
  simp only [ev, evalF_pow, sig, NV, CI]
  have h1 : 4096 + 128 * j + i < 8192 := by omega
  have h2 : ¬ 4096 + 128 * j + i = 8000 := by omega
  have h3 : ¬ 4096 + 128 * j + i < 4096 := by omega
  have h4 : (4096 + 128 * j + i - 4096) / 128 = j := by omega
  have h5 : (4096 + 128 * j + i) % 128 = i := by omega
  simp [h1, h2, h3, h4, h5]

/-! ## The symbolic operations -/

theorem getD_mkR (f : Nat → Option Nat) (i : Nat) :
    (mkR f).getD i none = if i < 128 then f i else none := by
  unfold mkR
  rw [List.getD_eq_getElem?_getD]
  split
  · rename_i h; simp [h]
  · rename_i h; simp [h]

/-! ## Soundness -/

theorem gt_set (S : SSt) (d : Nat) (r : SReg) (n i : Nat) (f : Nat)
    (h : gt (S.set d r) n i = some f) :
    (n = d ∧ r.getD i none = some f) ∨ (n ≠ d ∧ gt S n i = some f) := by
  unfold gt at h ⊢
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set] at h
  by_cases hnd : n = d
  · subst hnd
    left
    refine ⟨rfl, ?_⟩
    rw [List.getD_eq_getElem?_getD]
    by_cases hl : n < S.length
    · simpa [hl] using h
    · simp [hl] at h
  · right
    refine ⟨hnd, ?_⟩
    simp only [List.getD_eq_getElem?_getD]
    simpa [Ne.symm hnd] using h

theorem sound_set (V0 : VF) (env : Nat → BitVec 128) (S : SSt) (V : VF) (hS : Sound V0 env S V)
    (d : Nat) (g : Nat → Option Nat) (x : BitVec 128)
    (hg : ∀ i f, i < 128 → g i = some f → x.getLsbD i = ev V0 env f) :
    Sound V0 env (S.set d (mkR g)) (upd V d x) := by
  intro n i f h
  rcases gt_set S d _ n i f h with ⟨rfl, h2⟩ | ⟨hnd, h2⟩
  · rw [getD_mkR] at h2
    split at h2
    · rename_i hi
      refine ⟨hi, ?_⟩
      simp only [upd, if_true]
      exact hg i f hi h2
    · simp at h2
  · obtain ⟨hi, h3⟩ := hS n i f h2
    refine ⟨hi, ?_⟩
    simp only [upd, hnd, if_false]
    exact h3

theorem oxor_sound (V0 : VF) (env : Nat → BitVec 128) (a b : Option Nat) (x y : Bool) (f : Nat)
    (ha : ∀ g, a = some g → x = ev V0 env g) (hb : ∀ g, b = some g → y = ev V0 env g)
    (h : oxor a b = some f) : (x ^^ y) = ev V0 env f := by
  cases a with
  | none => simp [oxor] at h
  | some a =>
    cases b with
    | none => simp [oxor] at h
    | some b =>
      simp only [oxor, Option.some.injEq] at h
      subst h
      rw [ha a rfl, hb b rfl]
      simp only [ev, evalF_xor]

theorem oand_sound (V0 : VF) (env : Nat → BitVec 128) (a b : Option Nat) (x y : Bool) (f : Nat)
    (ha : ∀ g, a = some g → x = ev V0 env g) (hb : ∀ g, b = some g → y = ev V0 env g)
    (h : oand a b = some f) : (x && y) = ev V0 env f := by
  cases a with
  | none => simp [oand] at h
  | some a =>
    cases b with
    | none => simp [oand] at h
    | some b =>
      have hx := ha a rfl
      have hy := hb b rfl
      simp only [oand] at h
      split_ifs at h with h0 h1 h2
      · simp only [Option.some.injEq] at h
        rw [← h]
        rcases h0 with h0 | h0
        · rw [hx, h0]; simp [ev, evalF_zero]
        · rw [hy, h0]; simp [ev, evalF_zero]
      · simp only [Option.some.injEq] at h
        rw [← h, hx, hy, h1, ev_CF]; simp
      · simp only [Option.some.injEq] at h
        rw [← h, hx, hy, h2, ev_CF]; simp

theorem cbool_sound (V0 : VF) (env : Nat → BitVec 128) (a : Option Nat) (x : Bool) (c : Bool)
    (ha : ∀ g, a = some g → x = ev V0 env g) (h : cbool a = some c) : x = c := by
  cases a with
  | none => simp [cbool] at h
  | some a =>
    have hx := ha a rfl
    simp only [cbool] at h
    split_ifs at h with h0 h1
    · simp only [Option.some.injEq] at h
      rw [← h, hx, h0]; simp [ev, evalF_zero]
    · simp only [Option.some.injEq] at h
      rw [← h, hx, h1, ev_CF]

theorem decodeIx_sound (V0 : VF) (env : Nat → BitVec 128) (S : SSt) (V : VF) (hS : Sound V0 env S V)
    (m q ix : Nat) (h : decodeIx (S.getD m []) q = some ix) :
    ((V m).extractLsb' (8 * q) 8).toNat = ix := by
  have hb : ∀ t c, cbool ((S.getD m []).getD (8 * q + t) none) = some c →
      (V m).getLsbD (8 * q + t) = c := by
    intro t c hc
    refine cbool_sound V0 env _ _ c ?_ hc
    intro g hg
    exact (hS m (8 * q + t) g hg).2
  rw [byte_toNat]
  simp only [BitVec.getLsbD_extractLsb', Nat.reduceLT, decide_true, Bool.true_and, Nat.add_zero]
  simp only [decodeIx, Option.bind_eq_bind] at h
  rcases e0 : cbool ((S.getD m []).getD (8 * q) none) with _ | b0 <;> rw [e0] at h
  · simp at h
  rcases e1 : cbool ((S.getD m []).getD (8 * q + 1) none) with _ | b1 <;> simp only [e1,
    Option.bind_some, Option.bind_none, reduceCtorEq] at h
  rcases e2 : cbool ((S.getD m []).getD (8 * q + 2) none) with _ | b2 <;> simp only [e2,
    Option.bind_some, Option.bind_none, reduceCtorEq] at h
  rcases e3 : cbool ((S.getD m []).getD (8 * q + 3) none) with _ | b3 <;> simp only [e3,
    Option.bind_some, Option.bind_none, reduceCtorEq] at h
  rcases e4 : cbool ((S.getD m []).getD (8 * q + 4) none) with _ | b4 <;> simp only [e4,
    Option.bind_some, Option.bind_none, reduceCtorEq] at h
  rcases e5 : cbool ((S.getD m []).getD (8 * q + 5) none) with _ | b5 <;> simp only [e5,
    Option.bind_some, Option.bind_none, reduceCtorEq] at h
  rcases e6 : cbool ((S.getD m []).getD (8 * q + 6) none) with _ | b6 <;> simp only [e6,
    Option.bind_some, Option.bind_none, reduceCtorEq] at h
  rcases e7 : cbool ((S.getD m []).getD (8 * q + 7) none) with _ | b7 <;> simp only [e7,
    Option.bind_some, Option.bind_none, reduceCtorEq] at h
  simp only [Option.bind_some, pure, Option.some.injEq] at h
  have := hb 0 b0 (by simpa using e0)
  rw [Nat.add_zero] at this
  rw [this, hb 1 b1 e1, hb 2 b2 e2, hb 3 b3 e3, hb 4 b4 e4, hb 5 b5 e5, hb 6 b6 e6, hb 7 b7 e7, ← h]

theorem symOp_sound (V0 : VF) (env : Nat → BitVec 128) (S : SSt) (V : VF) (hS : Sound V0 env S V)
    (op : VOp) : Sound V0 env (symOp S op) (op.run env V) := by
  have hget : ∀ n i, ∀ g, gt S n i = some g → (V n).getLsbD i = ev V0 env g :=
    fun n i g h => (hS n i g h).2
  cases op with
  | eor d n m =>
    refine sound_set V0 env S V hS d _ _ ?_
    intro i f _ h
    rw [BitVec.getLsbD_xor]
    exact oxor_sound V0 env _ _ _ _ f (hget n i) (hget m i) h
  | and_ d n m =>
    refine sound_set V0 env S V hS d _ _ ?_
    intro i f _ h
    rw [BitVec.getLsbD_and]
    exact oand_sound V0 env _ _ _ _ f (hget n i) (hget m i) h
  | orr d n m =>
    refine sound_set V0 env S V hS d _ _ ?_
    intro i f _ h; simp at h
  | bsl d n m =>
    refine sound_set V0 env S V hS d _ _ ?_
    intro i f _ h; simp at h
  | tbl d n m =>
    refine sound_set V0 env S V hS d _ _ ?_
    intro i f hi h
    have e : i = 8 * (i / 8) + i % 8 := by omega
    rw [e, getLsbD_vtbl _ _ _ _ (by omega) (by omega)]
    split at h
    · rename_i ix hix
      rw [decodeIx_sound V0 env S V hS m _ ix hix]
      split at h
      · rename_i hlt
        simp only [hlt, decide_true, Bool.true_and]
        exact hget n _ f h
      · rename_i hlt
        simp only [Option.some.injEq] at h
        subst h
        simp [hlt, ev, evalF_zero]
    · simp at h
  | ext d n m k =>
    refine sound_set V0 env S V hS d _ _ ?_
    intro i f hi h
    rw [getLsbD_vext _ _ _ _ hi]
    split at h
    · rename_i h1; rw [if_pos h1]; exact hget n _ f h
    · rename_i h1; rw [if_neg h1]; exact hget m _ f h
  | ushr d n k =>
    refine sound_set V0 env S V hS d _ _ ?_
    intro i f hi h
    rw [getLsbD_vushr _ _ _ hi]
    split at h
    · rename_i h1; simp only [h1, decide_true, Bool.true_and]; exact hget n _ f h
    · rename_i h1
      simp only [Option.some.injEq] at h; subst h
      simp [h1, ev, evalF_zero]
  | shl d n k =>
    refine sound_set V0 env S V hS d _ _ ?_
    intro i f hi h
    rw [getLsbD_vshl _ _ _ hi]
    split at h
    · rename_i h1; simp only [h1, decide_true, Bool.true_and]; exact hget n _ f h
    · rename_i h1
      simp only [Option.some.injEq] at h; subst h
      simp [h1, ev, evalF_zero]
  | movi d b =>
    refine sound_set V0 env S V hS d _ _ ?_
    intro i f hi h
    rw [getLsbD_rep8 _ _ hi]
    simp only [Option.some.injEq] at h
    subst h
    split
    · rename_i h1; rw [h1, ev_CF]
    · rename_i h1; simp [h1, ev, evalF_zero]
  | ld d j =>
    refine sound_set V0 env S V hS d _ _ ?_
    intro i f hi h
    split at h
    · rename_i hj
      simp only [Option.some.injEq] at h; subst h
      rw [ev_env V0 env j i hj hi]
    · simp at h

theorem symRun_sound (V0 : VF) (env : Nat → BitVec 128) (ops : List VOp) (S : SSt) (V : VF)
    (hS : Sound V0 env S V) : Sound V0 env (symRun ops S) (runOps env ops V) := by
  induction ops generalizing S V with
  | nil => exact hS
  | cons op ops ih =>
    exact ih _ _ (symOp_sound V0 env S V hS op)

/-! ## Initial states -/

theorem sound_init (V0 : VF) (env : Nat → BitVec 128) (g : Nat → SReg)
    (hg : ∀ n i f, n < 32 → (g n).getD i none = some f → i < 128 ∧ (V0 n).getLsbD i = ev V0 env f) :
    Sound V0 env ((List.range 32).map g) V0 := by
  intro n i f h
  unfold gt at h
  by_cases hn : n < 32
  · have e : ((List.range 32).map g).getD n [] = g n := by
      rw [List.getD_eq_getElem?_getD]; simp [hn]
    rw [e] at h
    exact hg n i f hn h
  · have e : ((List.range 32).map g).getD n [] = [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl
    rw [e] at h; simp at h

theorem varR_ok (V0 : VF) (env : Nat → BitVec 128) (n i f : Nat) (hn : n < 32)
    (h : (varR n).getD i none = some f) : i < 128 ∧ (V0 n).getLsbD i = ev V0 env f := by
  unfold varR at h; rw [getD_mkR] at h
  split at h
  · rename_i hi; simp only [Option.some.injEq] at h; subst h
    exact ⟨hi, (ev_var V0 env n i hn hi).symm⟩
  · simp at h

theorem constR_ok (V0 : VF) (env : Nat → BitVec 128) (n i f : Nat) (c : BitVec 128) (hc : V0 n = c)
    (h : (constR c).getD i none = some f) : i < 128 ∧ (V0 n).getLsbD i = ev V0 env f := by
  unfold constR at h; rw [getD_mkR] at h
  split at h
  · rename_i hi; simp only [Option.some.injEq] at h; subst h
    refine ⟨hi, ?_⟩
    rw [hc]
    split
    · rename_i h1; rw [h1, ev_CF]
    · rename_i h1; simp [h1, ev, evalF_zero]
  · simp at h

theorem noneR_ok (i : Nat) (f : Nat) (h : noneR.getD i none = some f) : False := by
  unfold noneR at h; rw [getD_mkR] at h; split at h <;> simp at h

/-- Reading a result off a computed check. -/
theorem sound_get (V0 : VF) (env : Nat → BitVec 128) (S : SSt) (V : VF) (hS : Sound V0 env S V)
    (n i f : Nat) (h : gt S n i = some f) : (V n).getLsbD i = ev V0 env f := (hS n i f h).2

end AesGcmDebianAll.Bs
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MathGlue
/-! # Small facts used to read the symbolic checks back -/

set_option autoImplicit false

namespace AesGcmDebianAll.Bs

open AesGcmDebian AesGcmDebian.Fips197

theorem stdRegs_getD (j : Nat) (hj : j < 8) : stdRegs.getD j 0 = j := by
  interval_cases j <;> rfl

theorem qmap_lt (p : Nat) (hp : p < 16) : qmap p < 16 := by
  interval_cases p <;> decide

theorem ev_xor (V0 : VF) (env : Nat → BitVec 128) (a b : Nat) :
    ev V0 env (a ^^^ b) = (ev V0 env a ^^ ev V0 env b) := by
  simp only [ev, evalF_xor]

theorem all2_get (a b : Nat) (P : Nat → Nat → Prop) [∀ j i, Decidable (P j i)]
    (h : ((List.range a).all fun j => (List.range b).all fun i => decide (P j i)) = true) :
    ∀ j, j < a → ∀ i, i < b → P j i := by
  intro j hj i hi
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h j hj i hi

theorem bit_rv32_vOfBytes (l : List (BitVec 8)) (q j : Nat) (hq : q < 16) (hj : j < 8) :
    (rv32 (vOfBytes l)).getLsbD (8 * rvq q + j) = (l.getD q 0).getLsbD j := by
  rw [getLsbD_rv32 _ _ _ (rvq_lt q hq) hj, rvq_rvq q hq, getLsbD_vOfBytes _ _ _ hj (by omega)]

end AesGcmDebianAll.Bs
end

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MathA
/-! # `layerA_pf`: round-0 key, `TBL` with M0SR, bit-slice -/

set_option autoImplicit false

namespace AesGcmDebianAll.Bs

open AesGcmDebian AesGcmDebian.Fips197

theorem layerA_pf_bs_oai (V : VF) (b : Nat → List (BitVec 8)) (k0 : List (BitVec 8))
    (hb : ∀ r, r < 8 → (b r).length = 16) (hk : k0.length = 16)
    (hV : ∀ r, r < 8 → V r = rv32 (vOfBytes (b r))) (h8 : V 8 = rv32 (vOfBytes k0))
    (h9 : V 9 = cM0SR) (env : Nat → BitVec 128) :
    Rep qmap stdRegs (runOps env segA V) (fun r => shiftRows (xorBytes (b r) k0)) := by
  have hS : Sound V env initA V := by
    apply sound_init
    intro n i f hn h
    by_cases h1 : n < 9
    · simp only [h1, if_true] at h
      exact varR_ok V env n i f hn h
    · by_cases h2 : n = 9
      · simp only [h2, if_true] at h
        subst h2
        exact constR_ok V env 9 i f cM0SR h9 h
      · simp only [h1, h2, if_false] at h
        exact (noneR_ok i f h).elim
  have hS' := symRun_sound V env segA initA V hS
  have hc := all2_get 8 128 (fun j i => gt (symRun segA initA) j i = some (EA j i)) checkA_ok_bs
  intro j hj p hp r hr
  rw [stdRegs_getD j hj]
  have hg := hc j hj (8 * p + r) (by omega)
  rw [sound_get V env _ _ hS' _ _ _ hg]
  have e1 : (8 * p + r) / 8 = p := by omega
  have e2 : (8 * p + r) % 8 = r := by omega
  simp only [EA, e1, e2, ev_xor]
  have hq := srIdx_lt (qmap p)
  have hpos : 8 * rvq (srIdx (qmap p)) + j < 128 := by have := rvq_lt _ hq; omega
  rw [ev_var V env r _ (by omega) hpos, ev_var V env 8 _ (by omega) hpos, hV r hr, h8,
    bit_rv32_vOfBytes _ _ _ hq hj, bit_rv32_vOfBytes _ _ _ hq hj,
    getD_shiftRows _ _ (qmap_lt p hp), getD_xorBytes _ _ _ (by rw [hb r hr]; exact hq)
      (by rw [hk]; exact hq), BitVec.getLsbD_xor]

end AesGcmDebianAll.Bs
end

theorem solution : type_of% @AesGcmDebianAll.Bs.layerA_pf_bs_oai := @AesGcmDebianAll.Bs.layerA_pf_bs_oai
