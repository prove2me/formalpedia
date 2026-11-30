-- Prove2me | solution 1 for AesGcmKdw.run_mid
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-29T18:57:05.811061+00:00
-- url     : https://prove2.me/submissions/b29237f7-9e11-4914-a1c2-c79c41d36c24

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_9c.hex_3c.Def_KdwB000
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Theorems.hex_b8.hex_9b.Thm_AesGcmFw_Reach_done
import Theorems.hex_2c.hex_60.Thm_AesGcmFw_add_add_ofNat
import Theorems.hex_11.hex_c3.Thm_AesGcmKdw_aes10_gctr
import Theorems.hex_2a.hex_17.Thm_AesGcmKdw_front_run
import Theorems.hex_b0.hex_95.Thm_AesGcmKdw_loop_run
import Theorems.hex_cf.hex_6d.Thm_AesGcmKdw_seg_ghash
import Theorems.hex_f6.hex_05.Thm_AesGcmKdw_tail_run_nl

section
-- module Solutions.AesGcmDebianKdec.Fw.MkS
/-! # Abstract machine states

Every state inside a block proof is `mkS s0 pc r sp ps m v`: the state `s0` with the program
counter, the general registers, the stack pointer, the flags, the memory and the vector registers
replaced. The instruction evaluators map such states to such states, and these lemmas let `simp`
compute the result without unfolding `State`. -/

set_option autoImplicit false

namespace AesGcmFw


open Arm64

theorem mkS_self (s : State) : mkS s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs = s := rfl

/-- Register reads of the entry state, as `mkS` sees them. -/
theorem readGpr_eq (s : State) (i : BitVec 5) (h : i ≠ 31#5) :
    s.readReg64 (.gpr i) = s.regs.regs i := by
  simp [State.readReg64, RegFile.read, h]

end AesGcmFw
end

section
-- module Solutions.AesGcmDebianKdec.Fw.Exec
/-! # Execution by backward chaining, and the loop rules

`Reach p s Q`: from `s` the program `p` reaches a state satisfying `Q`. `Reach.mk` runs one fetched
instruction on an abstract state `mkS …`; `Reach.mkC` also keeps track of the loaded code.
`Reach.loop` and `Reach.loop_from` are induction on the number of iterations left. -/

set_option autoImplicit false

namespace AesGcmFw

open Arm64 Arm64.Obj

theorem Steps.trans' {p : Program} {a b c : State} (h1 : Steps p a b) (h2 : Steps p b c) :
    Steps p a c := by
  induction h1 with
  | refl => exact h2
  | step h _ ih => exact Steps.step h (ih h2)

theorem Reach.steps {p : Program} {s s' : State} {Q : State → Prop} (h1 : Steps p s s')
    (h : Reach p s' Q) : Reach p s Q := by
  obtain ⟨sf, hst, hq⟩ := h
  exact ⟨sf, Steps.trans' h1 hst, hq⟩

theorem Reach.mono {p : Program} {s : State} {Q Q' : State → Prop} (h : Reach p s Q)
    (hq : ∀ s, Q s → Q' s) : Reach p s Q' := by
  obtain ⟨sf, hst, h⟩ := h; exact ⟨sf, hst, hq _ h⟩

theorem Reach.trans {p : Program} {s : State} {M Q : State → Prop} (h : Reach p s M)
    (hq : ∀ s, M s → Reach p s Q) : Reach p s Q := by
  obtain ⟨sf, hst, h⟩ := h; exact Reach.steps hst (hq _ h)

/-- Code loaded before stays loaded after any run. -/
theorem codeLoaded_steps {p : Program} {s s' : State} (h : Steps p s s') (hL : p.CodeLoaded s.mem) :
    p.CodeLoaded s'.mem := Arm64Facts.steps_codeLoaded_v2 h hL

theorem pc_add (b : BitVec 64) (k j : Nat) :
    b + BitVec.ofNat 64 k + BitVec.ofNat 64 j = b + BitVec.ofNat 64 (k + j) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-! ## Loops -/

end AesGcmFw
end

section
-- module Solutions.AesGcmDebianKdec.Fw.Program
/-! # The placed program: environment, hooks, and instruction fetch through code slices

`P pl ex` is `opensslDebianAesGcmLib.program pl ex`. No hook has its entry point inside the text
block (`hook_none_in`); at an external function's address the hook is that function's
(`hook_extern`).

Instructions are fetched **through a code slice**, so that the 66,656-byte code list is traversed
once per function and never evaluated again:

```
theorem sl_foo : Slice 0x2a0 [0xd503245f#32, 0xb940f043#32, …] := by
  unfold Slice; decide +kernel
theorem f_2a4 (hP : …Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x2a4) = some (…) :=
  fetch_slice hP hCL sl_foo 1 0x2a4 (by rfl) (by decide) (by decide +kernel) (by rfl)
```
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmFw

open Arm64 Arm64.Obj AesGcmDebian

theorem lib_text : opensslDebianAesGcmLib.text = opensslDebianAesGcmText := by
  unfold opensslDebianAesGcmLib; rfl

theorem text_code : opensslDebianAesGcmText.code = opensslDebianAesGcmPlacedCode := by
  unfold opensslDebianAesGcmText; rfl

theorem code_length : opensslDebianAesGcmPlacedCode.length = 66656 := by decide +kernel

theorem text_length : opensslDebianAesGcmLib.text.code.length = 66656 := by
  rw [lib_text, text_code, code_length]

theorem text_align : opensslDebianAesGcmText.align = 32 := by unfold opensslDebianAesGcmText; rfl

theorem patched_length_gen (blk : CodeBlock) (pl : Placement) :
    (blk.patched pl).length = 4 * (blk.code.length / 4) := by
  unfold CodeBlock.patched
  rw [List.length_flatMap]
  have : ∀ n, (List.map (fun j => (bytesOfWordLE (blk.patchedWord pl (4 * j))).length)
      (List.range n)).sum = 4 * n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      simp [bytesOfWordLE, bytesLE]; omega
  exact this _

theorem patched_length (pl : Placement) :
    (opensslDebianAesGcmLib.text.patched pl).length = 66656 := by
  rw [patched_length_gen, text_length]

theorem prog_code (pl : Placement) (ex : String → Option (State → State)) :
    (P pl ex).code = opensslDebianAesGcmLib.text.patched pl := by
  rw [P, PlacedLib.program]

theorem prog_base (pl : Placement) (ex : String → Option (State → State)) :
    (P pl ex).base = pl.base := by
  rw [P, PlacedLib.program]

/-! ## The environment -/

theorem textPlaceable {pl : Placement} (hP : opensslDebianAesGcmLib.Placeable pl) :
    opensslDebianAesGcmText.Placeable pl := lib_text ▸ hP.text

theorem base_mod4 {pl : Placement} (hP : opensslDebianAesGcmLib.Placeable pl) :
    pl.base.toNat % 4 = 0 := by
  have := (textPlaceable hP).base_aligned
  rw [text_align] at this; omega

theorem base_nowrap {pl : Placement} (hP : opensslDebianAesGcmLib.Placeable pl) :
    pl.base.toNat + 66656 ≤ 2 ^ 64 := by
  have := (textPlaceable hP).no_wrap
  rwa [text_code, code_length] at this

/-! ## Hooks -/

theorem stub_far {pl : Placement} (hP : opensslDebianAesGcmLib.Placeable pl) (e : String)
    (he : e ∈ opensslDebianAesGcmText.externs) : 66656 ≤ (pl.ρ e - pl.base).toNat := by
  have := ((textPlaceable hP).externs_ok e he).2
  rwa [text_code, code_length] at this

theorem prog_externAt (pl : Placement) (ex : String → Option (State → State)) (a : BitVec 64) :
    (P pl ex).externAt? a =
      ((opensslDebianAesGcmText.externs.map fun e' => (e', (pl.ρ e' - pl.base).toNat)).findSome?
        (fun (n, o) => if o == (a - pl.base).toNat then ex n else none)).or
      (opensslDebianAesGcmText.symbols.findSome?
        (fun (n, o) => if o == (a - pl.base).toNat then (none : Option (State → State)) else none)) := by
  simp only [Program.externAt?, Program.hookAtOff?, P, PlacedLib.program, lib_text]

theorem findSome_none {α β : Type} (L : List α) (f : α → Option β) (h : ∀ x ∈ L, f x = none) :
    L.findSome? f = none := by
  rw [List.findSome?_eq_none_iff]; exact h

/-- No hook has its entry point inside the text block. -/
theorem hook_none_in {pl : Placement} (hP : opensslDebianAesGcmLib.Placeable pl)
    (ex : String → Option (State → State)) {off : Nat} (hoff : off < 66656) :
    (P pl ex).externAt? (pl.base + BitVec.ofNat 64 off) = none := by
  have e : (pl.base + BitVec.ofNat 64 off - pl.base).toNat = off := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega
  rw [prog_externAt, e]
  rw [findSome_none, findSome_none]
  · rfl
  · intro x _; exact ite_self _
  · intro x hx
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp hx
    have := stub_far hP e' he'
    have hne : ((pl.ρ e' - pl.base).toNat == off) = false := by
      simp only [beq_eq_false_iff_ne]; omega
    simp only [hne, Bool.false_eq_true, ite_false]

/-! ## Fetch -/

theorem length_bytesOfWordLE (w : BitVec 32) : (bytesOfWordLE w).length = 4 := by
  simp [bytesOfWordLE, bytesLE]

theorem drop_take_flatMap_bytesOfWordLE {α : Type} (g : α → BitVec 32) :
    ∀ (L : List α) (j : Nat) (hj : j < L.length),
      ((L.flatMap fun a => bytesOfWordLE (g a)).drop (4 * j)).take 4 =
        bytesOfWordLE (g (L[j]'hj))
  | [], _, hj => by simp at hj
  | a :: L, 0, _ => by
    simp only [List.flatMap_cons, Nat.mul_zero, List.drop_zero, List.getElem_cons_zero]
    rw [List.take_append_of_le_length (by simp [length_bytesOfWordLE])]
    exact List.take_of_length_le (by simp [length_bytesOfWordLE])
  | a :: L, j + 1, hj => by
    simp only [List.flatMap_cons, List.getElem_cons_succ]
    rw [show 4 * (j + 1) = (bytesOfWordLE (g a)).length + 4 * j by
          simp [length_bytesOfWordLE]; omega,
      ← List.drop_drop, List.drop_left]
    exact drop_take_flatMap_bytesOfWordLE g L j (by simp at hj; omega)

theorem take4_drop_patched {blk : CodeBlock} {pl : Placement} {off : Nat}
    (hal : off % 4 = 0) (hlen : off + 4 ≤ blk.code.length) :
    ((blk.patched pl).drop off).take 4 = bytesOfWordLE (blk.patchedWord pl off) := by
  have hj : off / 4 < (List.range (blk.code.length / 4)).length := by
    simp only [List.length_range]; omega
  have h := drop_take_flatMap_bytesOfWordLE (fun j => blk.patchedWord pl (4 * j))
    (List.range (blk.code.length / 4)) (off / 4) hj
  rw [List.getElem_range, show 4 * (off / 4) = off by omega] at h
  exact h

theorem codeLoaded_cell {p : Program} {m : Memory} (h : p.CodeLoaded m) (i : Nat)
    (hi : i < p.code.length) :
    m.read8 (p.base + BitVec.ofNat 64 i) = p.code[i] ∧
    m.perm (p.base + BitVec.ofNat 64 i) = some Perm.rx := by
  unfold Program.CodeLoaded at h
  exact ⟨(h.2.2 i hi).1, (h.2.2 i hi).2.1⟩

/-- Byte `k < 4` of the word at aligned offset `off` of the placed code. -/
theorem read8_code {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) {off k : Nat}
    (hal : off % 4 = 0) (hlen : off + 4 ≤ 66656) (hk : k < 4) :
    m.read8 (pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) =
      (opensslDebianAesGcmLib.text.patchedWord pl off).extractLsb' (8 * k) 8 ∧
    m.perm (pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) = some Perm.rx := by
  have hl : (P pl ex).code.length = 66656 := by rw [prog_code]; exact patched_length pl
  have h := codeLoaded_cell hCL (off + k) (by omega)
  have ha : pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k =
      (P pl ex).base + BitVec.ofNat 64 (off + k) := by
    rw [prog_base, pc_add]
  rw [ha]
  refine ⟨?_, h.2⟩
  rw [h.1]
  have ht := take4_drop_patched (blk := opensslDebianAesGcmLib.text) (pl := pl) hal
    (by rw [text_length]; exact hlen)
  have e1 : (P pl ex).code[off + k]'(by omega) =
      (((opensslDebianAesGcmLib.text.patched pl).drop off).take 4)[k]'(by
        simp [List.length_take, List.length_drop, patched_length]; omega) := by
    simp only [List.getElem_take, List.getElem_drop, prog_code]
  rw [e1]
  simp only [ht, bytesOfWordLE, bytesLE, List.getElem_map, List.getElem_range]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]
  have : 8 * k + i < 32 := by omega
  simp [hi, this]; omega

/-- Fetch at an aligned offset of the block: decode of the relocated word. -/
theorem fetch_word {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmLib.Placeable pl)
    (hCL : (P pl ex).CodeLoaded m) {off : Nat} (hal : off % 4 = 0) (hlen : off + 4 ≤ 66656) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      decode (opensslDebianAesGcmText.patchedWord pl off) := by
  rw [← lib_text]
  have hb4 := base_mod4 hP
  have hnw := base_nowrap hP
  have hpc : (pl.base + BitVec.ofNat 64 off).toNat % 4 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have h1 : off % 2 ^ 64 = off := Nat.mod_eq_of_lt (by omega)
    have h2 : (pl.base.toNat + off) % 2 ^ 64 = pl.base.toNat + off := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2]; omega
  have r0 := read8_code hCL hal hlen (k := 0) (by omega)
  have r1 := read8_code hCL hal hlen (k := 1) (by omega)
  have r2 := read8_code hCL hal hlen (k := 2) (by omega)
  have r3 := read8_code hCL hal hlen (k := 3) (by omega)
  simp only [Program.fetchMem, hook_none_in hP ex (show off < 66656 by omega), Option.isSome_none,
    Bool.false_eq_true, if_false, hpc, ne_eq, not_true_eq_false]
  generalize ha : pl.base + BitVec.ofNat 64 off = a at *
  simp only [Nat.mul_zero, Nat.mul_one, Nat.reduceMul] at r0 r1 r2 r3
  have hx : m.canExec a 4 = true := by
    simp only [Memory.canExec, Memory.allPerm, BitVec.add_assoc, BitVec.reduceAdd]
    simp only [BitVec.add_zero] at r0
    simp [r0.2, r1.2, r2.2, r3.2, Perm.rx]
  simp only [hx, Bool.not_true, Bool.false_eq_true, if_false]
  congr 1
  simp only [Memory.read32]
  rw [r0.1, r1.1, r2.1, r3.1]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

theorem patchedWord_plain (pl : Placement) {off : Nat}
    (h : opensslDebianAesGcmText.relocAt? off = none) :
    opensslDebianAesGcmText.patchedWord pl off = opensslDebianAesGcmText.wordAt off := by
  simp [CodeBlock.patchedWord, h]

/-! ## Code slices -/

theorem wordOfBytesLE_flatMap (W : List (BitVec 32)) (i : Nat) (hi : i < W.length)
    (code : List (BitVec 8)) (F : Nat)
    (h : (code.drop F).take (4 * W.length) = W.flatMap bytesOfWordLE) :
    wordOfBytesLE code (F + 4 * i) = W[i] := by
  have h4 := drop_take_flatMap_bytesOfWordLE (fun w => w) W i hi
  rw [← h] at h4
  have hbyte : ∀ k, k < 4 → code.getD (F + 4 * i + k) 0#8 = (W[i]).extractLsb' (8 * k) 8 := by
    intro k hk
    have := congrArg (fun l : List (BitVec 8) => l[k]?) h4
    simp only [List.getElem?_take, List.getElem?_drop, if_pos hk,
      if_pos (show 4 * i + k < 4 * W.length by omega)] at this
    rw [List.getD_eq_getElem?_getD, Nat.add_assoc, this]
    have e : (bytesOfWordLE W[i])[k]? = some ((W[i]).extractLsb' (8 * k) 8) := by
      rw [List.getElem?_eq_getElem (by rw [length_bytesOfWordLE]; exact hk)]
      simp only [bytesOfWordLE, bytesLE, List.getElem_map, List.getElem_range, Option.some.injEq]
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]
      have : 8 * k + j < 32 := by omega
      simp [hj, this]; omega
    rw [e]; rfl
  have b0 := hbyte 0 (by omega)
  have b1 := hbyte 1 (by omega)
  have b2 := hbyte 2 (by omega)
  have b3 := hbyte 3 (by omega)
  rw [Nat.add_zero] at b0
  unfold wordOfBytesLE
  rw [b0, b1, b2, b3]
  generalize W[i] = w
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  interval_cases j <;> simp

theorem wordAt_of_slice {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (i : Nat)
    (hi : i < W.length) : opensslDebianAesGcmText.wordAt (F + 4 * i) = W[i] := by
  unfold CodeBlock.wordAt
  rw [text_code]
  exact wordOfBytesLE_flatMap W i hi _ F S

/-- Fetch of the unrelocated instruction `i` of a slice, at offset `off = F + 4 i`. -/
theorem fetch_slice {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m)
    {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (i off : Nat) {w : BitVec 32} {ins : Instr}
    (hw : W[i]? = some w) (hoff : off = F + 4 * i ∧ off % 4 = 0 ∧ off + 4 ≤ 66656)
    (hr : opensslDebianAesGcmText.relocAt? off = none) (hd : decode w = some ins) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some ins := by
  obtain ⟨hi, hw'⟩ := List.getElem?_eq_some_iff.mp hw
  rw [fetch_word hP hCL hoff.2.1 hoff.2.2, patchedWord_plain pl hr, hoff.1,
    wordAt_of_slice S i hi, hw', hd]

/-- No relocation lies in `[F, F + len)`: then `relocAt?` is `none` there. -/
theorem relocAt_none_of_range {F len off : Nat}
    (h : (opensslDebianAesGcmText.relocs.all fun r => decide (r.off < F ∨ F + len ≤ r.off)) = true)
    (h1 : F ≤ off) (h2 : off < F + len) : opensslDebianAesGcmText.relocAt? off = none := by
  unfold CodeBlock.relocAt?
  rw [List.find?_eq_none]
  intro r hr
  have := of_decide_eq_true (List.all_eq_true.mp h r hr)
  simp only [beq_iff_eq]; omega

/-! ## Function addresses -/

end AesGcmFw
end

section
-- module Solutions.AesGcmDebianKdec.Fw.Int
/-! # One lemma per integer instruction shape, on abstract states `mkS` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmFw

open Arm64 Arm64.Obj

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_cmp_reg (n k : BitVec 5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp (AddWithCarry64 (r n) (~~~(r k)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64, hn, hk]

end exec

/-! ## Flags of `cmp` -/

end AesGcmFw
end

section
-- module Solutions.AesGcmDebianKdec.Fw.Vec
/-! # One lemma per vector instruction shape, on abstract states `mkS`

Vector results are stated through `lo`, `hi` (the 64-bit halves), `pm` (the 64 × 64 carry-less
product) and `rev64`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmFw

open Arm64 Arm64.Obj

theorem lo_append (a b : BitVec 64) : lo (a ++ b) = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [lo, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi']

theorem hi_append (a b : BitVec 64) : hi (a ++ b) = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [hi, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi']

theorem trunc64_eq_lo (v : BitVec 128) : v.truncate 64 = lo v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [lo, hi]

theorem ext8_eq (vm vn : BitVec 128) : ((vm ++ vn) >>> (8 * 8)).truncate 128 = lo vm ++ hi vn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, lo, hi, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

end AesGcmFw
end

section
-- module Solutions.AesGcmDebianKdec.Run
/-! # A block executor

`eff i s` is the effect of the instruction `i` when its memory accesses are permitted (`Ok i s`).
`chain` runs a list of instructions by evaluation. -/

set_option autoImplicit false

namespace AesGcmKdw

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian

/-! ## `Good` per instruction shape -/

theorem good_pure {i : Instr}
    (h : ∀ (svc : State → State) (s : State),
      execInstWithSvc svc i s = eff i s ∧ (eff i s).status = s.status ∧ (eff i s).pc = s.pc + 4#64) :
    Good i := fun svc s _ => h svc s

theorem good_nil : ∀ i ∈ ([] : List Instr), Good i := fun _ h => absurd h (List.not_mem_nil)

theorem good_cons {a : Instr} {l : List Instr} (h : Good a) (t : ∀ i ∈ l, Good i) :
    ∀ i ∈ a :: l, Good i := List.forall_mem_cons.mpr ⟨h, t⟩

theorem good_ldr (sz : SimdMemSize) (vt : BitVec 5) (addr : AddrMode) : Good (.ldrSimd sz vt addr) := by
  intro svc s ⟨h1, h2⟩
  refine ⟨?_, ?_, ?_⟩
  · simp [execInstWithSvc, eff, h1, h2, wbk] <;> rfl
  · show (wbk s _).status = _; simp
  · show (wbk s _).pc + 4#64 = _; simp

theorem good_str (sz : SimdMemSize) (vt : BitVec 5) (addr : AddrMode) : Good (.strSimd sz vt addr) := by
  intro svc s ⟨h1, h2⟩
  refine ⟨?_, ?_, ?_⟩
  · simp [execInstWithSvc, eff, h1, h2, wbk] <;> rfl
  · show (wbk (s.setMem _) _).status = _; rw [wbk_status]; rfl
  · show (wbk (s.setMem _) _).pc + 4#64 = _; rw [wbk_pc]; rfl

theorem good_ldp (sz : SimdMemSize) (a b : BitVec 5) (addr : AddrMode) : Good (.ldpSimd sz a b addr) := by
  intro svc s ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩
  · cases sz <;> simp only [stepBytes, SimdMemSize.bytes] at h2 h3 <;>
      simp [execInstWithSvc, eff, stepBytes, SimdMemSize.bytes, h1, h2, h3, wbk] <;> rfl
  · show (wbk s _).status = _; simp
  · show (wbk s _).pc + 4#64 = _; simp

theorem good_stp (sz : SimdMemSize) (a b : BitVec 5) (addr : AddrMode) : Good (.stpSimd sz a b addr) := by
  intro svc s ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩
  · cases sz <;> simp only [stepBytes, SimdMemSize.bytes] at h2 h3 <;>
      simp [execInstWithSvc, eff, stepBytes, SimdMemSize.bytes, h1, h2, h3, wbk] <;> rfl
  · show (wbk (s.setMem _) _).status = _; rw [wbk_status]; rfl
  · show (wbk (s.setMem _) _).pc + 4#64 = _; rw [wbk_pc]; rfl

theorem simdLoadRegs_status_pc (sz : SimdMemSize) (m : Memory) :
    ∀ (n : Nat) (vt : BitVec 5) (ea : BitVec 64) (s : State),
      (simdLoadRegs sz m n vt ea s).status = s.status ∧ (simdLoadRegs sz m n vt ea s).pc = s.pc
  | 0, _, _, _ => ⟨rfl, rfl⟩
  | n + 1, vt, ea, s => by
    rw [simdLoadRegs]
    have := simdLoadRegs_status_pc sz m n (vt + 1#5) (ea + BitVec.ofNat 64 sz.bytes)
      (s.writeVReg128 vt (m.readSimdSized sz ea))
    exact this

theorem writeReg64_status (s : State) (r : Reg) (x : BitVec 64) : (s.writeReg64 r x).status = s.status := by
  have := wbk_status s (some (r, x)); exact this
theorem writeReg64_pc (s : State) (r : Reg) (x : BitVec 64) : (s.writeReg64 r x).pc = s.pc := by
  have := wbk_pc s (some (r, x)); exact this

theorem good_multi (l q : Bool) (size : BitVec 2) (n : Nat) (rn : Reg) (post : Bool) (rm vt : BitVec 5) :
    Good (.simdLdSt1Multi l q size n rn post rm vt) := by
  intro svc s ⟨h1, h2⟩
  refine ⟨?_, ?_, ?_⟩
  · cases l <;> simp only [Bool.false_eq_true, if_false, if_true] at h2 <;>
      simp [execInstWithSvc, eff, h1, h2]
  · have hp := simdLoadRegs_status_pc (SimdMemSize.ofQ q) s.mem n vt (s.readReg64 rn) s
    cases l <;> cases post <;>
      simp only [eff, Bool.false_eq_true, if_false, if_true, State.advancePC, writeReg64_status, hp.1] <;> rfl
  · have hp := simdLoadRegs_status_pc (SimdMemSize.ofQ q) s.mem n vt (s.readReg64 rn) s
    cases l <;> cases post <;>
      simp only [eff, Bool.false_eq_true, if_false, if_true, State.advancePC, writeReg64_pc, hp.2] <;> rfl

/-- A block: the words `W` at offset `F` of the text decode to `is`, and none is relocated. -/
theorem fetch_block {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmLib.Placeable pl) {F : Nat} {W : List (BitVec 32)} (S : Slice F W)
    {is : List Instr} (hd : W.map decode = is.map some) (hF : F % 4 = 0)
    (hlen : F + 4 * W.length ≤ 66656)
    (hrel : (opensslDebianAesGcmText.relocs.all fun r =>
      decide (r.off < F ∨ F + 4 * W.length ≤ r.off)) = true) :
    ∀ (m : Memory) (k : Nat) (h : k < is.length), (P pl ex).CodeLoaded m →
      (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 F + BitVec.ofNat 64 (4 * k)) = some is[k] := by
  intro m k hk hCL
  have hl : W.length = is.length := by simpa using congrArg List.length hd
  have hkW : k < W.length := by omega
  have hdk : decode W[k] = some is[k] := by
    have := congrArg (fun l => l[k]?) hd
    simpa [List.getElem?_map, hkW, hk] using this
  have hb : F + 4 * k + 4 ≤ 66656 := by omega
  have h1 : F ≤ F + 4 * k := by omega
  have h2 : F + 4 * k < F + 4 * W.length := by omega
  have hn : opensslDebianAesGcmText.relocAt? (F + 4 * k) = none :=
    relocAt_none_of_range (len := 4 * W.length) hrel h1 h2
  rw [pc_add]
  exact fetch_slice hP hCL S k (F + 4 * k) (List.getElem?_eq_getElem hkW) ⟨rfl, by omega, hb⟩ hn hdk


/-! ## Permissions survive stores -/

theorem Mono.refl (m : Memory) : Mono m m := fun _ _ => ⟨id, id⟩

theorem Mono.trans {a b c : Memory} (h : Mono a b) (h' : Mono b c) : Mono a c :=
  fun x n => ⟨fun r => (h' x n).1 ((h x n).1 r), fun w => (h' x n).2 ((h x n).2 w)⟩

/-! ## Blocks with base registers

A block's memory accesses are addressed from base registers (or `sp`) that change only by the
post-increments of the accesses themselves. `Sim` collects the accesses relative to the entry
state. -/

theorem Sim.nil (B : List (BitVec 5)) (d : BitVec 5 → Nat) : Sim B [] d d [] := ⟨rfl, rfl⟩

theorem Sim.cons {B : List (BitVec 5)} {i : Instr} {is : List Instr} {d d1 d' : BitVec 5 → Nat}
    {a1 a2 : List Acc} (h : One B i d d1 a1) (t : Sim B is d1 d' a2) :
    Sim B (i :: is) d d' (a1 ++ a2) := ⟨d1, a1, a2, h, t, rfl⟩

theorem sim_chain {B : List (BitVec 5)} {Q : State → Prop} {s0 : State} :
    ∀ (is : List Instr) (d d' : BitVec 5 → Nat) (acc : List Acc) (s : State),
      Sim B is d d' acc → (∀ a ∈ acc, Perm0 s0 a) → Rel B s0 d s →
      (Rel B s0 d' (runI is s) → Q (runI is s)) → chain Q is s
  | [], d, d', acc, s, h, _, hr, hq => by
    obtain ⟨rfl, -⟩ := h; exact hq hr
  | i :: is, d, d', acc, s, h, hp, hr, hq => by
    obtain ⟨d1, a1, a2, h1, h2, rfl⟩ := h
    obtain ⟨hok, hr1⟩ := h1 s0 s hr (fun a ha => hp a (List.mem_append_left _ ha))
    exact ⟨hok, sim_chain is d1 d' a2 (eff i s) h2 (fun a ha => hp a (List.mem_append_right _ ha))
      hr1 hq⟩

/-- A pure instruction keeps memory, `sp` and the base registers. -/
theorem one_pure {B : List (BitVec 5)} {i : Instr} {d : BitVec 5 → Nat}
    (hok : ∀ s : State, Ok i s)
    (h : ∀ s : State, (eff i s).sp = s.sp ∧ (eff i s).mem = s.mem)
    (hr : ∀ s : State, ∀ n ∈ B, (eff i s).regs.regs n = s.regs.regs n) : One B i d d [] := by
  intro s0 s r _
  refine ⟨hok s, ⟨fun n hn => by rw [hr s n hn]; exact r.regs n hn, ?_, ?_, ?_⟩⟩
  · rw [(h s).1]; exact r.sp
  · have := r.al; unfold State.spAligned at this ⊢; rw [(h s).1]; exact this
  · rw [(h s).2]; exact r.mono

theorem addr_off {B : List (BitVec 5)} {s0 s : State} {d : BitVec 5 → Nat} (r : Rel B s0 d s)
    {n : BitVec 5} (hn : n ∈ B) (hn31 : n ≠ 31#5) (off : BitVec 64) :
    s.readReg64 (.gpr n) + off = baseVal s0 (some n) + BitVec.ofNat 64 (d n + off.toNat) := by
  rw [AesGcmFw.readGpr_eq s n hn31, r.regs n hn, BitVec.add_assoc, BitVec.ofNat_add,
    BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rfl

/-- Changing only vector registers, `pc` and memory (monotonically). -/
theorem rel_of {B : List (BitVec 5)} {s0 s s' : State} {d : BitVec 5 → Nat} (r : Rel B s0 d s)
    (hr : s'.regs = s.regs) (hs : s'.sp = s.sp) (hm : Mono s.mem s'.mem) : Rel B s0 d s' := by
  refine ⟨fun n hn => by rw [hr]; exact r.regs n hn, hs.trans r.sp, ?_, r.mono.trans hm⟩
  have := r.al; unfold State.spAligned at this ⊢; rw [hs]; exact this

theorem perm_rd {s0 s : State} {B : List (BitVec 5)} {d : BitVec 5 → Nat} (r : Rel B s0 d s)
    {a : BitVec 64} {b : Option (BitVec 5)} {o len : Nat} (h : Perm0 s0 ⟨b, o, len, false⟩)
    (e : a = baseVal s0 b + BitVec.ofNat 64 o) : s.mem.canRead a len = true := by
  subst e; exact (r.mono _ _).1 h

theorem one_ldr_off {B : List (BitVec 5)} {d : BitVec 5 → Nat} (vt n : BitVec 5) (off : BitVec 64)
    (hn : n ∈ B) (h31 : n ≠ 31#5) :
    One B (.ldrSimd .Q128 vt (.Offset (.gpr n) off)) d d [⟨some n, d n + off.toNat, 16, false⟩] := by
  intro s0 s r hp
  refine ⟨⟨rfl, perm_rd r (hp _ (List.mem_singleton_self _)) (addr_off r hn h31 off)⟩, ?_⟩
  exact rel_of r rfl rfl (Mono.refl _)

theorem one_ldrd_off {B : List (BitVec 5)} {d : BitVec 5 → Nat} (vt n : BitVec 5) (off : BitVec 64)
    (hn : n ∈ B) (h31 : n ≠ 31#5) :
    One B (.ldrSimd .D64 vt (.Offset (.gpr n) off)) d d [⟨some n, d n + off.toNat, 8, false⟩] := by
  intro s0 s r hp
  refine ⟨⟨rfl, perm_rd r (hp _ (List.mem_singleton_self _)) (addr_off r hn h31 off)⟩, ?_⟩
  exact rel_of r rfl rfl (Mono.refl _)

theorem one_ldp_off {B : List (BitVec 5)} {d : BitVec 5 → Nat} (a b n : BitVec 5) (off : BitVec 64)
    (hn : n ∈ B) (h31 : n ≠ 31#5) :
    One B (.ldpSimd .Q128 a b (.Offset (.gpr n) off)) d d
      [⟨some n, d n + off.toNat, 16, false⟩, ⟨some n, d n + off.toNat + 16, 16, false⟩] := by
  intro s0 s r hp
  refine ⟨⟨rfl, perm_rd r (hp _ (List.mem_cons_self ..)) (addr_off r hn h31 off),
    perm_rd r (hp _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))) ?_⟩, ?_⟩
  · show s.readReg64 (.gpr n) + off + 16#64 = _
    rw [addr_off r hn h31 off, BitVec.add_assoc, BitVec.ofNat_add (d n + off.toNat) 16]
  · exact rel_of r rfl rfl (Mono.refl _)

theorem Rd.perm {s : State} {b : Option (BitVec 5)} {o len n : Nat} (h : Rd s.mem (baseVal s b) n)
    (hl : o + len ≤ n) : Perm0 s ⟨b, o, len, false⟩ := h o len hl

theorem rel_self (B : List (BitVec 5)) (s : State) (h : s.spAligned = true) :
    Rel B s (fun _ => 0) s :=
  ⟨fun _ _ => by simp, rfl, h, Mono.refl _⟩

theorem RdT.perm {s : State} {b : Option (BitVec 5)} {o len : Nat} (h : RdT s.mem (baseVal s b))
    (h1 : 32 ≤ o) (h2 : o + len ≤ 224) : Perm0 s ⟨b, o, len, false⟩ := h o len h1 h2

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianKdec.SimApp
/-! `Sim` over an appended instruction list, so the generated chain proofs can be built block by
block (a right-nested term per instruction is slow for LeanInfo). -/

set_option autoImplicit false

namespace AesGcmKdw

open Arm64

theorem Sim.append {B : List (BitVec 5)} : ∀ {a b : List Instr} {d d' d'' : BitVec 5 → Nat}
    {acc1 acc2 : List Acc}, Sim B a d d' acc1 → Sim B b d' d'' acc2 →
    Sim B (a ++ b) d d'' (acc1 ++ acc2)
  | [], _, _, _, _, _, _, ⟨e1, e2⟩, h => by subst e1; subst e2; exact h
  | _ :: _, _, _, _, _, _, _, ⟨d1, a1, a2, h1, t, e⟩, h => by
    subst e
    rw [List.cons_append, List.append_assoc]
    exact ⟨d1, a1, a2 ++ _, h1, Sim.append t h, rfl⟩

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianKdec.Ops
/-! # Named vector operations, definitionally what the semantics computes

The register results of a straight-line segment are written with these, so that the chunk lemmas
hold by `rfl`.  The `*_eq` lemmas turn them into `lo`/`hi`/`pm` form. -/

set_option autoImplicit false

namespace AesGcmKdw

open Arm64 AesGcmFw

theorem pmull_eq (a b : BitVec 128) : pmull a b = pm (lo a) (lo b) := by
  simp only [pmull, evalPmull, trunc64_eq_lo, pm]; rfl
theorem pmull2_eq (a b : BitVec 128) : pmull2 a b = pm (hi a) (hi b) := by
  simp only [pmull2, evalPmull, pm, hi]; rfl
theorem ext8_lohi (n m : BitVec 128) : ext8 n m = lo m ++ hi n := ext8_eq m n
theorem trn_acc (a b : BitVec 128) (s t : Nat) (hs : s = 0 ∨ s = 64) (ht : t = 0 ∨ t = 64) :
    (0#128 ||| (((a >>> s) &&& ((1#128 <<< 64) - 1#128)) <<< 0)) |||
      (((b >>> t) &&& ((1#128 <<< 64) - 1#128)) <<< 64) = b.extractLsb' t 64 ++ a.extractLsb' s 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  rw [show ((1#128 <<< 64) - 1#128) = BitVec.ofNat 128 (2 ^ 64 - 1) by decide]
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat,
    Nat.testBit_two_pow_sub_one, BitVec.getLsbD_zero]
  by_cases h : i < 64
  · simp [h, hi']
  · simp [h, hi', show i - 64 < 64 by omega, show i - 64 < 128 by omega]
theorem trn0_eq (n m : BitVec 128) : trn 0 n m = lo m ++ lo n := by
  have h := trn_acc n m 0 0 (.inl rfl) (.inl rfl)
  simpa [trn, getSimdLane, lo, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size] using h
theorem trn1_eq (n m : BitVec 128) : trn 1 n m = hi m ++ hi n := by
  have h := trn_acc n m 64 64 (.inr rfl) (.inr rfl)
  simpa [trn, getSimdLane, hi, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size] using h

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianKdec.Sym
/-! # A symbolic executor for straight-line segments

`run` interprets a list of instructions on expressions (`E`, `A`, `M`) for the registers and the
memory; `sound` says the expressions denote what `runI` computes from the entry state.  Equations
`(run is init).map … = some …` are closed, so `decide +kernel` checks them without any
unification of machine states. -/

set_option autoImplicit false

namespace AesGcmKdw

open Arm64 AesGcmFw

theorem agree_init (s : State) : Agree s s init :=
  ⟨fun _ => by simp [init, E.den], fun _ => by simp [init, A.den], by simp [init, M.den], rfl⟩

theorem agree_setV {s0 s s' : State} {σ : SSt} (h : Agree s0 s σ) (d : BitVec 5) (e : E)
    (x : BitVec 128) (hx : x = e.den s0) (hv : s'.vregs.regs = upd s.vregs.regs d x)
    (hr : s'.regs = s.regs) (hm : s'.mem = s.mem) (hf : s'.pstate = s.pstate) :
    Agree s0 s' (σ.setV d e) := by
  refine ⟨fun j => ?_, fun n => by rw [hr]; exact h.x n, hm.trans h.m, hf.trans h.f⟩
  rw [hv]
  show upd s.vregs.regs d x j = (upd σ.v d e j).den s0
  unfold upd
  split
  · exact hx
  · exact h.v j

theorem agree_setX {s0 s s' : State} {σ : SSt} (h : Agree s0 s σ) (d : BitVec 5) (a : A)
    (x : BitVec 64) (hx : x = a.den s0) (hr : s'.regs.regs = upd s.regs.regs d x)
    (hv : s'.vregs = s.vregs) (hm : s'.mem = s.mem) (hf : s'.pstate = s.pstate) :
    Agree s0 s' (σ.setX d a) := by
  refine ⟨fun j => by rw [hv]; exact h.v j, fun n => ?_, hm.trans h.m, hf.trans h.f⟩
  rw [hr]
  show upd s.regs.regs d x n = (upd σ.x d a n).den s0
  unfold upd
  split
  · exact hx
  · exact h.x n

theorem agree_same {s0 s s' : State} {σ : SSt} (h : Agree s0 s σ) (hv : s'.vregs = s.vregs)
    (hr : s'.regs = s.regs) (hm : s'.mem = s.mem) (hf : s'.pstate = s.pstate) : Agree s0 s' σ :=
  ⟨fun j => by rw [hv]; exact h.v j, fun n => by rw [hr]; exact h.x n, hm.trans h.m, hf.trans h.f⟩

theorem agree_write {s0 s : State} {σ : SSt} (h : Agree s0 s σ) (d : BitVec 5) (e : E)
    (x : BitVec 128) (hx : x = e.den s0) : Agree s0 (s.writeVReg128 d x) (σ.setV d e) :=
  agree_setV h d e x hx rfl rfl rfl rfl

theorem writeGpr (s : State) (n : BitVec 5) (hn : n ≠ 31#5) (x : BitVec 64) :
    s.writeReg64 (.gpr n) x = { s with regs := ⟨upd s.regs.regs n x⟩ } := by
  have := AesGcmFw.mkS_writeGpr s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs n x
  rw [AesGcmFw.mkS_self, if_neg hn] at this
  exact this

theorem agree_writeX {s0 s : State} {σ : SSt} (h : Agree s0 s σ) (n : BitVec 5) (hn : n ≠ 31#5)
    (a : A) (x : BitVec 64) (hx : x = a.den s0) :
    Agree s0 (s.writeReg64 (.gpr n) x) (σ.setX n a) := by
  rw [writeGpr s n hn]; exact agree_setX h n a x hx rfl rfl rfl rfl

theorem sound1 {i : Instr} {s0 s : State} {σ σ' : SSt} (hs : sstep i σ = some σ')
    (h : Agree s0 s σ) : Agree s0 (eff i s) σ' := by
  have hx : ∀ n, n ≠ 31#5 → s.readReg64 (.gpr n) = (σ.x n).den s0 := fun n hn => by
    rw [AesGcmFw.readGpr_eq s n hn]; exact h.x n
  unfold sstep at hs
  split at hs
  all_goals (try split at hs)
  all_goals (first | (cases hs; done) | skip)
  all_goals (simp only [Option.some.injEq] at hs; subst hs)
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · rename_i d n hdn
    subst hdn
    refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · rename_i t n off hn
    refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl
    simp only [E.den, A.den, ← h.m, ← h.x]
    show (s.writeVReg128 t (s.mem.readSimdSized .Q128 (s.readReg64 (.gpr n) + off))).vregs = _
    rw [AesGcmFw.readGpr_eq s n hn]; rfl
  · rename_i t n off hn
    refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl
    simp only [E.den, A.den, ← h.m, ← h.x]
    show (s.writeVReg128 t (s.mem.readSimdSized .D64 (s.readReg64 (.gpr n) + off))).vregs = _
    rw [AesGcmFw.readGpr_eq s n hn]
  · rename_i a c n off hn
    refine agree_same (agree_write (agree_write h a _ _ rfl) c _ _ rfl) ?_ rfl rfl rfl
    simp only [E.den, A.den, ← h.m, ← h.x]
    show ((s.writeVReg128 a (s.mem.readSimdSized .Q128 (s.readReg64 (.gpr n) + off))).writeVReg128 c
      (s.mem.readSimdSized .Q128 (s.readReg64 (.gpr n) + off + 16#64))).vregs = _
    rw [AesGcmFw.readGpr_eq s n hn]; rfl
  · rename_i a c n off hn
    have h1 := agree_writeX h n hn (.add (σ.x n) off) (s.readReg64 (.gpr n) + off)
      (by rw [hx n hn]; rfl)
    refine agree_same (agree_write (agree_write h1 a (.q σ.m (σ.x n)) (s.mem.read128 (s.readReg64 (.gpr n)))
      (by rw [hx n hn]; simp only [E.den, ← h.m])) c (.q σ.m (.add (σ.x n) 16#64))
      (s.mem.read128 (s.readReg64 (.gpr n) + 16#64))
      (by rw [hx n hn]; simp only [E.den, A.den, ← h.m])) ?_ ?_ ?_ ?_ <;> rfl
  · rename_i a c n off hn
    have h0 : Agree s0 (s.setMem ((s.mem.write128 (s.readReg64 (.gpr n)) (s.vregs.regs a)).write128
        (s.readReg64 (.gpr n) + 16#64) (s.vregs.regs c)))
        { σ with m := .w128 (.w128 σ.m (σ.x n) (σ.v a)) (.add (σ.x n) 16#64) (σ.v c) } := by
      refine ⟨h.v, h.x, ?_, h.f⟩
      show _ = M.den s0 _
      simp only [M.den, A.den, ← h.m, ← h.v, ← hx n hn]; rfl
    have h1 := agree_writeX h0 n hn (.add (σ.x n) off) (s.readReg64 (.gpr n) + off)
      (by rw [hx n hn]; rfl)
    refine agree_same h1 ?_ ?_ ?_ ?_ <;> rfl
  · rename_i n k hnk
    have hn : n ≠ 31#5 := fun e => hnk (Or.inl e)
    have hk : k ≠ 31#5 := fun e => hnk (Or.inr e)
    have e : eff (.addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr k) .LSL 0) s =
        execInstWithSvc id (.addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr k) .LSL 0)
          (mkS s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs) := by
      rw [AesGcmFw.mkS_self]; rfl
    rw [e, AesGcmFw.ex_cmp_reg n k hn hk]
    refine ⟨h.v, h.x, h.m, ?_⟩
    show _ = (AddWithCarry64 ((σ.x n).den s0) (~~~((σ.x k).den s0)) true).2
    rw [← h.x, ← h.x]; rfl

theorem run_sound {s0 : State} : ∀ (is : List Instr) (s : State) (σ σ' : SSt),
    run is σ = some σ' → Agree s0 s σ → Agree s0 (runI is s) σ'
  | [], s, σ, σ', hr, h => by cases hr; exact h
  | i :: is, s, σ, σ', hr, h => by
    obtain ⟨σ1, h1, h2⟩ := Option.bind_eq_some_iff.mp hr
    exact run_sound is (eff i s) σ1 σ' h2 (sound1 h1 h)

theorem run_agree {is : List Instr} {σ : SSt} (hr : run is init = some σ) (s : State) :
    Agree s (runI is s) σ := run_sound is s init σ hr (agree_init s)

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianKdec.BodyRegs
/-! Generated by `gen/body.py`: the registers and memory after the segment `Body`
(function offsets 0x390 to 0x7f4) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw.BodySeg
open Arm64 Arm64.Obj AesGcmFw AesGcmKdw

theorem sym_ok : (run iBody init).isSome = true := by decide +kernel

theorem agree (s : State) : Agree s (runI iBody s) sym := by
  refine run_agree ?_ s
  have h := sym_ok
  unfold sym
  cases e : run iBody init with
  | none => rw [e] at h; cases h
  | some a => rfl

theorem sym_v19 : sym.v 19#5 = (.xor3 (.xor3 (.xor3 (.xor3 (.xor (.pmull (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)))) (.pmull (.rev64 (.v 9#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000b0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000b0#64))))) (.pmull (.rev64 (.v 10#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)))) (.pmull (.rev64 (.v 11#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000080#64)) (.q .init (.add (.reg 3#5) 0x0000000000000080#64))))) (.pmull (.rev64 (.v 12#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000070#64)) (.q .init (.add (.reg 3#5) 0x0000000000000070#64)))) (.pmull (.rev64 (.v 13#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000050#64)) (.q .init (.add (.reg 3#5) 0x0000000000000050#64))))) (.pmull (.rev64 (.v 14#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000040#64)) (.q .init (.add (.reg 3#5) 0x0000000000000040#64)))) (.pmull (.rev64 (.v 15#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000020#64)) (.q .init (.add (.reg 3#5) 0x0000000000000020#64))))) (.pmull (.xor3 (.xor3 (.xor3 (.xor3 (.xor3 (.xor (.pmull2 (.xor (.trn 1 (.rev64 (.v 9#5)) (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5)))) (.trn 0 (.rev64 (.v 9#5)) (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))))) (.q .init (.add (.reg 3#5) 0x00000000000000c0#64))) (.pmull (.xor (.trn 1 (.rev64 (.v 9#5)) (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5)))) (.trn 0 (.rev64 (.v 9#5)) (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))))) (.q .init (.add (.reg 3#5) 0x00000000000000c0#64)))) (.pmull (.xor (.trn 1 (.rev64 (.v 11#5)) (.rev64 (.v 10#5))) (.trn 0 (.rev64 (.v 11#5)) (.rev64 (.v 10#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000090#64))) (.pmull2 (.xor (.trn 1 (.rev64 (.v 11#5)) (.rev64 (.v 10#5))) (.trn 0 (.rev64 (.v 11#5)) (.rev64 (.v 10#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000090#64)))) (.pmull (.xor (.trn 1 (.rev64 (.v 13#5)) (.rev64 (.v 12#5))) (.trn 0 (.rev64 (.v 13#5)) (.rev64 (.v 12#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000060#64))) (.pmull2 (.xor (.trn 1 (.rev64 (.v 13#5)) (.rev64 (.v 12#5))) (.trn 0 (.rev64 (.v 13#5)) (.rev64 (.v 12#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000060#64)))) (.pmull (.xor (.trn 1 (.rev64 (.v 15#5)) (.rev64 (.v 14#5))) (.trn 0 (.rev64 (.v 15#5)) (.rev64 (.v 14#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000030#64))) (.pmull2 (.xor (.trn 1 (.rev64 (.v 15#5)) (.rev64 (.v 14#5))) (.trn 0 (.rev64 (.v 15#5)) (.rev64 (.v 14#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000030#64)))) (.xor3 (.xor3 (.xor3 (.xor (.pmull2 (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)))) (.pmull2 (.rev64 (.v 9#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000b0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000b0#64))))) (.pmull2 (.rev64 (.v 10#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)))) (.pmull2 (.rev64 (.v 11#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000080#64)) (.q .init (.add (.reg 3#5) 0x0000000000000080#64))))) (.pmull2 (.rev64 (.v 12#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000070#64)) (.q .init (.add (.reg 3#5) 0x0000000000000070#64)))) (.pmull2 (.rev64 (.v 13#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000050#64)) (.q .init (.add (.reg 3#5) 0x0000000000000050#64))))) (.pmull2 (.rev64 (.v 14#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000040#64)) (.q .init (.add (.reg 3#5) 0x0000000000000040#64)))) (.pmull2 (.rev64 (.v 15#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000020#64)) (.q .init (.add (.reg 3#5) 0x0000000000000020#64))))) (.xor3 (.xor3 (.xor3 (.xor (.pmull (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)))) (.pmull (.rev64 (.v 9#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000b0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000b0#64))))) (.pmull (.rev64 (.v 10#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)))) (.pmull (.rev64 (.v 11#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000080#64)) (.q .init (.add (.reg 3#5) 0x0000000000000080#64))))) (.pmull (.rev64 (.v 12#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000070#64)) (.q .init (.add (.reg 3#5) 0x0000000000000070#64)))) (.pmull (.rev64 (.v 13#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000050#64)) (.q .init (.add (.reg 3#5) 0x0000000000000050#64))))) (.pmull (.rev64 (.v 14#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000040#64)) (.q .init (.add (.reg 3#5) 0x0000000000000040#64)))) (.pmull (.rev64 (.v 15#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000020#64)) (.q .init (.add (.reg 3#5) 0x0000000000000020#64)))))) (.pmull (.xor3 (.xor3 (.xor3 (.xor (.pmull2 (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)))) (.pmull2 (.rev64 (.v 9#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000b0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000b0#64))))) (.pmull2 (.rev64 (.v 10#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)))) (.pmull2 (.rev64 (.v 11#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000080#64)) (.q .init (.add (.reg 3#5) 0x0000000000000080#64))))) (.pmull2 (.rev64 (.v 12#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000070#64)) (.q .init (.add (.reg 3#5) 0x0000000000000070#64)))) (.pmull2 (.rev64 (.v 13#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000050#64)) (.q .init (.add (.reg 3#5) 0x0000000000000050#64))))) (.pmull2 (.rev64 (.v 14#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000040#64)) (.q .init (.add (.reg 3#5) 0x0000000000000040#64)))) (.pmull2 (.rev64 (.v 15#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000020#64)) (.q .init (.add (.reg 3#5) 0x0000000000000020#64))))) (.d .init (.add (.reg 10#5) 0x0000000000000000#64))) (.ext8 (.xor3 (.xor3 (.xor3 (.xor (.pmull2 (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)))) (.pmull2 (.rev64 (.v 9#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000b0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000b0#64))))) (.pmull2 (.rev64 (.v 10#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)))) (.pmull2 (.rev64 (.v 11#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000080#64)) (.q .init (.add (.reg 3#5) 0x0000000000000080#64))))) (.pmull2 (.rev64 (.v 12#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000070#64)) (.q .init (.add (.reg 3#5) 0x0000000000000070#64)))) (.pmull2 (.rev64 (.v 13#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000050#64)) (.q .init (.add (.reg 3#5) 0x0000000000000050#64))))) (.pmull2 (.rev64 (.v 14#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000040#64)) (.q .init (.add (.reg 3#5) 0x0000000000000040#64)))) (.pmull2 (.rev64 (.v 15#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000020#64)) (.q .init (.add (.reg 3#5) 0x0000000000000020#64))))) (.xor3 (.xor3 (.xor3 (.xor (.pmull2 (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)))) (.pmull2 (.rev64 (.v 9#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000b0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000b0#64))))) (.pmull2 (.rev64 (.v 10#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)))) (.pmull2 (.rev64 (.v 11#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000080#64)) (.q .init (.add (.reg 3#5) 0x0000000000000080#64))))) (.pmull2 (.rev64 (.v 12#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000070#64)) (.q .init (.add (.reg 3#5) 0x0000000000000070#64)))) (.pmull2 (.rev64 (.v 13#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000050#64)) (.q .init (.add (.reg 3#5) 0x0000000000000050#64))))) (.pmull2 (.rev64 (.v 14#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000040#64)) (.q .init (.add (.reg 3#5) 0x0000000000000040#64)))) (.pmull2 (.rev64 (.v 15#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000020#64)) (.q .init (.add (.reg 3#5) 0x0000000000000020#64))))))) (.d .init (.add (.reg 10#5) 0x0000000000000000#64))) (.ext8 (.xor3 (.xor3 (.xor3 (.xor3 (.xor3 (.xor (.pmull2 (.xor (.trn 1 (.rev64 (.v 9#5)) (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5)))) (.trn 0 (.rev64 (.v 9#5)) (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))))) (.q .init (.add (.reg 3#5) 0x00000000000000c0#64))) (.pmull (.xor (.trn 1 (.rev64 (.v 9#5)) (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5)))) (.trn 0 (.rev64 (.v 9#5)) (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))))) (.q .init (.add (.reg 3#5) 0x00000000000000c0#64)))) (.pmull (.xor (.trn 1 (.rev64 (.v 11#5)) (.rev64 (.v 10#5))) (.trn 0 (.rev64 (.v 11#5)) (.rev64 (.v 10#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000090#64))) (.pmull2 (.xor (.trn 1 (.rev64 (.v 11#5)) (.rev64 (.v 10#5))) (.trn 0 (.rev64 (.v 11#5)) (.rev64 (.v 10#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000090#64)))) (.pmull (.xor (.trn 1 (.rev64 (.v 13#5)) (.rev64 (.v 12#5))) (.trn 0 (.rev64 (.v 13#5)) (.rev64 (.v 12#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000060#64))) (.pmull2 (.xor (.trn 1 (.rev64 (.v 13#5)) (.rev64 (.v 12#5))) (.trn 0 (.rev64 (.v 13#5)) (.rev64 (.v 12#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000060#64)))) (.pmull (.xor (.trn 1 (.rev64 (.v 15#5)) (.rev64 (.v 14#5))) (.trn 0 (.rev64 (.v 15#5)) (.rev64 (.v 14#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000030#64))) (.pmull2 (.xor (.trn 1 (.rev64 (.v 15#5)) (.rev64 (.v 14#5))) (.trn 0 (.rev64 (.v 15#5)) (.rev64 (.v 14#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000030#64)))) (.xor3 (.xor3 (.xor3 (.xor (.pmull2 (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)))) (.pmull2 (.rev64 (.v 9#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000b0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000b0#64))))) (.pmull2 (.rev64 (.v 10#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)))) (.pmull2 (.rev64 (.v 11#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000080#64)) (.q .init (.add (.reg 3#5) 0x0000000000000080#64))))) (.pmull2 (.rev64 (.v 12#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000070#64)) (.q .init (.add (.reg 3#5) 0x0000000000000070#64)))) (.pmull2 (.rev64 (.v 13#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000050#64)) (.q .init (.add (.reg 3#5) 0x0000000000000050#64))))) (.pmull2 (.rev64 (.v 14#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000040#64)) (.q .init (.add (.reg 3#5) 0x0000000000000040#64)))) (.pmull2 (.rev64 (.v 15#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000020#64)) (.q .init (.add (.reg 3#5) 0x0000000000000020#64))))) (.xor3 (.xor3 (.xor3 (.xor (.pmull (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)))) (.pmull (.rev64 (.v 9#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000b0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000b0#64))))) (.pmull (.rev64 (.v 10#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)))) (.pmull (.rev64 (.v 11#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000080#64)) (.q .init (.add (.reg 3#5) 0x0000000000000080#64))))) (.pmull (.rev64 (.v 12#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000070#64)) (.q .init (.add (.reg 3#5) 0x0000000000000070#64)))) (.pmull (.rev64 (.v 13#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000050#64)) (.q .init (.add (.reg 3#5) 0x0000000000000050#64))))) (.pmull (.rev64 (.v 14#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000040#64)) (.q .init (.add (.reg 3#5) 0x0000000000000040#64)))) (.pmull (.rev64 (.v 15#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000020#64)) (.q .init (.add (.reg 3#5) 0x0000000000000020#64)))))) (.pmull (.xor3 (.xor3 (.xor3 (.xor (.pmull2 (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)))) (.pmull2 (.rev64 (.v 9#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000b0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000b0#64))))) (.pmull2 (.rev64 (.v 10#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)))) (.pmull2 (.rev64 (.v 11#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000080#64)) (.q .init (.add (.reg 3#5) 0x0000000000000080#64))))) (.pmull2 (.rev64 (.v 12#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000070#64)) (.q .init (.add (.reg 3#5) 0x0000000000000070#64)))) (.pmull2 (.rev64 (.v 13#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000050#64)) (.q .init (.add (.reg 3#5) 0x0000000000000050#64))))) (.pmull2 (.rev64 (.v 14#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000040#64)) (.q .init (.add (.reg 3#5) 0x0000000000000040#64)))) (.pmull2 (.rev64 (.v 15#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000020#64)) (.q .init (.add (.reg 3#5) 0x0000000000000020#64))))) (.d .init (.add (.reg 10#5) 0x0000000000000000#64))) (.ext8 (.xor3 (.xor3 (.xor3 (.xor (.pmull2 (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)))) (.pmull2 (.rev64 (.v 9#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000b0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000b0#64))))) (.pmull2 (.rev64 (.v 10#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)))) (.pmull2 (.rev64 (.v 11#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000080#64)) (.q .init (.add (.reg 3#5) 0x0000000000000080#64))))) (.pmull2 (.rev64 (.v 12#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000070#64)) (.q .init (.add (.reg 3#5) 0x0000000000000070#64)))) (.pmull2 (.rev64 (.v 13#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000050#64)) (.q .init (.add (.reg 3#5) 0x0000000000000050#64))))) (.pmull2 (.rev64 (.v 14#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000040#64)) (.q .init (.add (.reg 3#5) 0x0000000000000040#64)))) (.pmull2 (.rev64 (.v 15#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000020#64)) (.q .init (.add (.reg 3#5) 0x0000000000000020#64))))) (.xor3 (.xor3 (.xor3 (.xor (.pmull2 (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)))) (.pmull2 (.rev64 (.v 9#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000b0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000b0#64))))) (.pmull2 (.rev64 (.v 10#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)))) (.pmull2 (.rev64 (.v 11#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000080#64)) (.q .init (.add (.reg 3#5) 0x0000000000000080#64))))) (.pmull2 (.rev64 (.v 12#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000070#64)) (.q .init (.add (.reg 3#5) 0x0000000000000070#64)))) (.pmull2 (.rev64 (.v 13#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000050#64)) (.q .init (.add (.reg 3#5) 0x0000000000000050#64))))) (.pmull2 (.rev64 (.v 14#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000040#64)) (.q .init (.add (.reg 3#5) 0x0000000000000040#64)))) (.pmull2 (.rev64 (.v 15#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000020#64)) (.q .init (.add (.reg 3#5) 0x0000000000000020#64))))))) (.xor3 (.xor3 (.xor3 (.xor3 (.xor3 (.xor (.pmull2 (.xor (.trn 1 (.rev64 (.v 9#5)) (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5)))) (.trn 0 (.rev64 (.v 9#5)) (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))))) (.q .init (.add (.reg 3#5) 0x00000000000000c0#64))) (.pmull (.xor (.trn 1 (.rev64 (.v 9#5)) (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5)))) (.trn 0 (.rev64 (.v 9#5)) (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))))) (.q .init (.add (.reg 3#5) 0x00000000000000c0#64)))) (.pmull (.xor (.trn 1 (.rev64 (.v 11#5)) (.rev64 (.v 10#5))) (.trn 0 (.rev64 (.v 11#5)) (.rev64 (.v 10#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000090#64))) (.pmull2 (.xor (.trn 1 (.rev64 (.v 11#5)) (.rev64 (.v 10#5))) (.trn 0 (.rev64 (.v 11#5)) (.rev64 (.v 10#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000090#64)))) (.pmull (.xor (.trn 1 (.rev64 (.v 13#5)) (.rev64 (.v 12#5))) (.trn 0 (.rev64 (.v 13#5)) (.rev64 (.v 12#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000060#64))) (.pmull2 (.xor (.trn 1 (.rev64 (.v 13#5)) (.rev64 (.v 12#5))) (.trn 0 (.rev64 (.v 13#5)) (.rev64 (.v 12#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000060#64)))) (.pmull (.xor (.trn 1 (.rev64 (.v 15#5)) (.rev64 (.v 14#5))) (.trn 0 (.rev64 (.v 15#5)) (.rev64 (.v 14#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000030#64))) (.pmull2 (.xor (.trn 1 (.rev64 (.v 15#5)) (.rev64 (.v 14#5))) (.trn 0 (.rev64 (.v 15#5)) (.rev64 (.v 14#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000030#64)))) (.xor3 (.xor3 (.xor3 (.xor (.pmull2 (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)))) (.pmull2 (.rev64 (.v 9#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000b0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000b0#64))))) (.pmull2 (.rev64 (.v 10#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)))) (.pmull2 (.rev64 (.v 11#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000080#64)) (.q .init (.add (.reg 3#5) 0x0000000000000080#64))))) (.pmull2 (.rev64 (.v 12#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000070#64)) (.q .init (.add (.reg 3#5) 0x0000000000000070#64)))) (.pmull2 (.rev64 (.v 13#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000050#64)) (.q .init (.add (.reg 3#5) 0x0000000000000050#64))))) (.pmull2 (.rev64 (.v 14#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000040#64)) (.q .init (.add (.reg 3#5) 0x0000000000000040#64)))) (.pmull2 (.rev64 (.v 15#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000020#64)) (.q .init (.add (.reg 3#5) 0x0000000000000020#64))))) (.xor3 (.xor3 (.xor3 (.xor (.pmull (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)))) (.pmull (.rev64 (.v 9#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000b0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000b0#64))))) (.pmull (.rev64 (.v 10#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)))) (.pmull (.rev64 (.v 11#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000080#64)) (.q .init (.add (.reg 3#5) 0x0000000000000080#64))))) (.pmull (.rev64 (.v 12#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000070#64)) (.q .init (.add (.reg 3#5) 0x0000000000000070#64)))) (.pmull (.rev64 (.v 13#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000050#64)) (.q .init (.add (.reg 3#5) 0x0000000000000050#64))))) (.pmull (.rev64 (.v 14#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000040#64)) (.q .init (.add (.reg 3#5) 0x0000000000000040#64)))) (.pmull (.rev64 (.v 15#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000020#64)) (.q .init (.add (.reg 3#5) 0x0000000000000020#64)))))) (.pmull (.xor3 (.xor3 (.xor3 (.xor (.pmull2 (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)))) (.pmull2 (.rev64 (.v 9#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000b0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000b0#64))))) (.pmull2 (.rev64 (.v 10#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)))) (.pmull2 (.rev64 (.v 11#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000080#64)) (.q .init (.add (.reg 3#5) 0x0000000000000080#64))))) (.pmull2 (.rev64 (.v 12#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000070#64)) (.q .init (.add (.reg 3#5) 0x0000000000000070#64)))) (.pmull2 (.rev64 (.v 13#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000050#64)) (.q .init (.add (.reg 3#5) 0x0000000000000050#64))))) (.pmull2 (.rev64 (.v 14#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000040#64)) (.q .init (.add (.reg 3#5) 0x0000000000000040#64)))) (.pmull2 (.rev64 (.v 15#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000020#64)) (.q .init (.add (.reg 3#5) 0x0000000000000020#64))))) (.d .init (.add (.reg 10#5) 0x0000000000000000#64))) (.ext8 (.xor3 (.xor3 (.xor3 (.xor (.pmull2 (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)))) (.pmull2 (.rev64 (.v 9#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000b0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000b0#64))))) (.pmull2 (.rev64 (.v 10#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)))) (.pmull2 (.rev64 (.v 11#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000080#64)) (.q .init (.add (.reg 3#5) 0x0000000000000080#64))))) (.pmull2 (.rev64 (.v 12#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000070#64)) (.q .init (.add (.reg 3#5) 0x0000000000000070#64)))) (.pmull2 (.rev64 (.v 13#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000050#64)) (.q .init (.add (.reg 3#5) 0x0000000000000050#64))))) (.pmull2 (.rev64 (.v 14#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000040#64)) (.q .init (.add (.reg 3#5) 0x0000000000000040#64)))) (.pmull2 (.rev64 (.v 15#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000020#64)) (.q .init (.add (.reg 3#5) 0x0000000000000020#64))))) (.xor3 (.xor3 (.xor3 (.xor (.pmull2 (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)))) (.pmull2 (.rev64 (.v 9#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000b0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000b0#64))))) (.pmull2 (.rev64 (.v 10#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)))) (.pmull2 (.rev64 (.v 11#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000080#64)) (.q .init (.add (.reg 3#5) 0x0000000000000080#64))))) (.pmull2 (.rev64 (.v 12#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000070#64)) (.q .init (.add (.reg 3#5) 0x0000000000000070#64)))) (.pmull2 (.rev64 (.v 13#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000050#64)) (.q .init (.add (.reg 3#5) 0x0000000000000050#64))))) (.pmull2 (.rev64 (.v 14#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000040#64)) (.q .init (.add (.reg 3#5) 0x0000000000000040#64)))) (.pmull2 (.rev64 (.v 15#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000020#64)) (.q .init (.add (.reg 3#5) 0x0000000000000020#64))))))))) := by decide +kernel
theorem out_v19 (s : State) : (runI iBody s).vregs.regs 19#5 =
    ((((((pmull ((AesGcmFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)))) ^^^ (pmull (AesGcmFw.rev64 (s.vregs.regs 9#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64))))) ^^^ (pmull (AesGcmFw.rev64 (s.vregs.regs 10#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)))) ^^^ (pmull (AesGcmFw.rev64 (s.vregs.regs 11#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64))))) ^^^ (pmull (AesGcmFw.rev64 (s.vregs.regs 12#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)))) ^^^ (pmull (AesGcmFw.rev64 (s.vregs.regs 13#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64))))) ^^^ (pmull (AesGcmFw.rev64 (s.vregs.regs 14#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)))) ^^^ (pmull (AesGcmFw.rev64 (s.vregs.regs 15#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64))))) ^^^ (pmull (((((((pmull2 ((trn 1 (AesGcmFw.rev64 (s.vregs.regs 9#5)) ((AesGcmFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5)))) ^^^ (trn 0 (AesGcmFw.rev64 (s.vregs.regs 9#5)) ((AesGcmFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000c0#64))) ^^^ (pmull ((trn 1 (AesGcmFw.rev64 (s.vregs.regs 9#5)) ((AesGcmFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5)))) ^^^ (trn 0 (AesGcmFw.rev64 (s.vregs.regs 9#5)) ((AesGcmFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000c0#64)))) ^^^ (pmull ((trn 1 (AesGcmFw.rev64 (s.vregs.regs 11#5)) (AesGcmFw.rev64 (s.vregs.regs 10#5))) ^^^ (trn 0 (AesGcmFw.rev64 (s.vregs.regs 11#5)) (AesGcmFw.rev64 (s.vregs.regs 10#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000090#64))) ^^^ (pmull2 ((trn 1 (AesGcmFw.rev64 (s.vregs.regs 11#5)) (AesGcmFw.rev64 (s.vregs.regs 10#5))) ^^^ (trn 0 (AesGcmFw.rev64 (s.vregs.regs 11#5)) (AesGcmFw.rev64 (s.vregs.regs 10#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000090#64)))) ^^^ (pmull ((trn 1 (AesGcmFw.rev64 (s.vregs.regs 13#5)) (AesGcmFw.rev64 (s.vregs.regs 12#5))) ^^^ (trn 0 (AesGcmFw.rev64 (s.vregs.regs 13#5)) (AesGcmFw.rev64 (s.vregs.regs 12#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000060#64))) ^^^ (pmull2 ((trn 1 (AesGcmFw.rev64 (s.vregs.regs 13#5)) (AesGcmFw.rev64 (s.vregs.regs 12#5))) ^^^ (trn 0 (AesGcmFw.rev64 (s.vregs.regs 13#5)) (AesGcmFw.rev64 (s.vregs.regs 12#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000060#64)))) ^^^ (pmull ((trn 1 (AesGcmFw.rev64 (s.vregs.regs 15#5)) (AesGcmFw.rev64 (s.vregs.regs 14#5))) ^^^ (trn 0 (AesGcmFw.rev64 (s.vregs.regs 15#5)) (AesGcmFw.rev64 (s.vregs.regs 14#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000030#64))) ^^^ (pmull2 ((trn 1 (AesGcmFw.rev64 (s.vregs.regs 15#5)) (AesGcmFw.rev64 (s.vregs.regs 14#5))) ^^^ (trn 0 (AesGcmFw.rev64 (s.vregs.regs 15#5)) (AesGcmFw.rev64 (s.vregs.regs 14#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000030#64)))) ^^^ (((((pmull2 ((AesGcmFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 9#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 10#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 11#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 12#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 13#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 14#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 15#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64))))) ^^^ (((((pmull ((AesGcmFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)))) ^^^ (pmull (AesGcmFw.rev64 (s.vregs.regs 9#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64))))) ^^^ (pmull (AesGcmFw.rev64 (s.vregs.regs 10#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)))) ^^^ (pmull (AesGcmFw.rev64 (s.vregs.regs 11#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64))))) ^^^ (pmull (AesGcmFw.rev64 (s.vregs.regs 12#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)))) ^^^ (pmull (AesGcmFw.rev64 (s.vregs.regs 13#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64))))) ^^^ (pmull (AesGcmFw.rev64 (s.vregs.regs 14#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)))) ^^^ (pmull (AesGcmFw.rev64 (s.vregs.regs 15#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)))))) ^^^ (pmull (((((pmull2 ((AesGcmFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 9#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 10#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 11#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 12#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 13#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 14#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 15#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64))))) (Memory.readSimdSized s.mem .D64 ((s.regs.regs 10#5) + 0x0000000000000000#64))) ^^^ (ext8 (((((pmull2 ((AesGcmFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 9#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 10#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 11#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 12#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 13#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 14#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 15#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64))))) (((((pmull2 ((AesGcmFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 9#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 10#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 11#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 12#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 13#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 14#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 15#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64))))))) (Memory.readSimdSized s.mem .D64 ((s.regs.regs 10#5) + 0x0000000000000000#64))) ^^^ (ext8 (((((((pmull2 ((trn 1 (AesGcmFw.rev64 (s.vregs.regs 9#5)) ((AesGcmFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5)))) ^^^ (trn 0 (AesGcmFw.rev64 (s.vregs.regs 9#5)) ((AesGcmFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000c0#64))) ^^^ (pmull ((trn 1 (AesGcmFw.rev64 (s.vregs.regs 9#5)) ((AesGcmFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5)))) ^^^ (trn 0 (AesGcmFw.rev64 (s.vregs.regs 9#5)) ((AesGcmFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000c0#64)))) ^^^ (pmull ((trn 1 (AesGcmFw.rev64 (s.vregs.regs 11#5)) (AesGcmFw.rev64 (s.vregs.regs 10#5))) ^^^ (trn 0 (AesGcmFw.rev64 (s.vregs.regs 11#5)) (AesGcmFw.rev64 (s.vregs.regs 10#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000090#64))) ^^^ (pmull2 ((trn 1 (AesGcmFw.rev64 (s.vregs.regs 11#5)) (AesGcmFw.rev64 (s.vregs.regs 10#5))) ^^^ (trn 0 (AesGcmFw.rev64 (s.vregs.regs 11#5)) (AesGcmFw.rev64 (s.vregs.regs 10#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000090#64)))) ^^^ (pmull ((trn 1 (AesGcmFw.rev64 (s.vregs.regs 13#5)) (AesGcmFw.rev64 (s.vregs.regs 12#5))) ^^^ (trn 0 (AesGcmFw.rev64 (s.vregs.regs 13#5)) (AesGcmFw.rev64 (s.vregs.regs 12#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000060#64))) ^^^ (pmull2 ((trn 1 (AesGcmFw.rev64 (s.vregs.regs 13#5)) (AesGcmFw.rev64 (s.vregs.regs 12#5))) ^^^ (trn 0 (AesGcmFw.rev64 (s.vregs.regs 13#5)) (AesGcmFw.rev64 (s.vregs.regs 12#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000060#64)))) ^^^ (pmull ((trn 1 (AesGcmFw.rev64 (s.vregs.regs 15#5)) (AesGcmFw.rev64 (s.vregs.regs 14#5))) ^^^ (trn 0 (AesGcmFw.rev64 (s.vregs.regs 15#5)) (AesGcmFw.rev64 (s.vregs.regs 14#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000030#64))) ^^^ (pmull2 ((trn 1 (AesGcmFw.rev64 (s.vregs.regs 15#5)) (AesGcmFw.rev64 (s.vregs.regs 14#5))) ^^^ (trn 0 (AesGcmFw.rev64 (s.vregs.regs 15#5)) (AesGcmFw.rev64 (s.vregs.regs 14#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000030#64)))) ^^^ (((((pmull2 ((AesGcmFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 9#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 10#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 11#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 12#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 13#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 14#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 15#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64))))) ^^^ (((((pmull ((AesGcmFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)))) ^^^ (pmull (AesGcmFw.rev64 (s.vregs.regs 9#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64))))) ^^^ (pmull (AesGcmFw.rev64 (s.vregs.regs 10#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)))) ^^^ (pmull (AesGcmFw.rev64 (s.vregs.regs 11#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64))))) ^^^ (pmull (AesGcmFw.rev64 (s.vregs.regs 12#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)))) ^^^ (pmull (AesGcmFw.rev64 (s.vregs.regs 13#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64))))) ^^^ (pmull (AesGcmFw.rev64 (s.vregs.regs 14#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)))) ^^^ (pmull (AesGcmFw.rev64 (s.vregs.regs 15#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)))))) ^^^ (pmull (((((pmull2 ((AesGcmFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 9#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 10#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 11#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 12#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 13#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 14#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 15#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64))))) (Memory.readSimdSized s.mem .D64 ((s.regs.regs 10#5) + 0x0000000000000000#64))) ^^^ (ext8 (((((pmull2 ((AesGcmFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 9#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 10#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 11#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 12#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 13#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 14#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 15#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64))))) (((((pmull2 ((AesGcmFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 9#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 10#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 11#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 12#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 13#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 14#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 15#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64))))))) (((((((pmull2 ((trn 1 (AesGcmFw.rev64 (s.vregs.regs 9#5)) ((AesGcmFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5)))) ^^^ (trn 0 (AesGcmFw.rev64 (s.vregs.regs 9#5)) ((AesGcmFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000c0#64))) ^^^ (pmull ((trn 1 (AesGcmFw.rev64 (s.vregs.regs 9#5)) ((AesGcmFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5)))) ^^^ (trn 0 (AesGcmFw.rev64 (s.vregs.regs 9#5)) ((AesGcmFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000c0#64)))) ^^^ (pmull ((trn 1 (AesGcmFw.rev64 (s.vregs.regs 11#5)) (AesGcmFw.rev64 (s.vregs.regs 10#5))) ^^^ (trn 0 (AesGcmFw.rev64 (s.vregs.regs 11#5)) (AesGcmFw.rev64 (s.vregs.regs 10#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000090#64))) ^^^ (pmull2 ((trn 1 (AesGcmFw.rev64 (s.vregs.regs 11#5)) (AesGcmFw.rev64 (s.vregs.regs 10#5))) ^^^ (trn 0 (AesGcmFw.rev64 (s.vregs.regs 11#5)) (AesGcmFw.rev64 (s.vregs.regs 10#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000090#64)))) ^^^ (pmull ((trn 1 (AesGcmFw.rev64 (s.vregs.regs 13#5)) (AesGcmFw.rev64 (s.vregs.regs 12#5))) ^^^ (trn 0 (AesGcmFw.rev64 (s.vregs.regs 13#5)) (AesGcmFw.rev64 (s.vregs.regs 12#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000060#64))) ^^^ (pmull2 ((trn 1 (AesGcmFw.rev64 (s.vregs.regs 13#5)) (AesGcmFw.rev64 (s.vregs.regs 12#5))) ^^^ (trn 0 (AesGcmFw.rev64 (s.vregs.regs 13#5)) (AesGcmFw.rev64 (s.vregs.regs 12#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000060#64)))) ^^^ (pmull ((trn 1 (AesGcmFw.rev64 (s.vregs.regs 15#5)) (AesGcmFw.rev64 (s.vregs.regs 14#5))) ^^^ (trn 0 (AesGcmFw.rev64 (s.vregs.regs 15#5)) (AesGcmFw.rev64 (s.vregs.regs 14#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000030#64))) ^^^ (pmull2 ((trn 1 (AesGcmFw.rev64 (s.vregs.regs 15#5)) (AesGcmFw.rev64 (s.vregs.regs 14#5))) ^^^ (trn 0 (AesGcmFw.rev64 (s.vregs.regs 15#5)) (AesGcmFw.rev64 (s.vregs.regs 14#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000030#64)))) ^^^ (((((pmull2 ((AesGcmFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 9#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 10#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 11#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 12#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 13#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 14#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 15#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64))))) ^^^ (((((pmull ((AesGcmFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)))) ^^^ (pmull (AesGcmFw.rev64 (s.vregs.regs 9#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64))))) ^^^ (pmull (AesGcmFw.rev64 (s.vregs.regs 10#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)))) ^^^ (pmull (AesGcmFw.rev64 (s.vregs.regs 11#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64))))) ^^^ (pmull (AesGcmFw.rev64 (s.vregs.regs 12#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)))) ^^^ (pmull (AesGcmFw.rev64 (s.vregs.regs 13#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64))))) ^^^ (pmull (AesGcmFw.rev64 (s.vregs.regs 14#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)))) ^^^ (pmull (AesGcmFw.rev64 (s.vregs.regs 15#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)))))) ^^^ (pmull (((((pmull2 ((AesGcmFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 9#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 10#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 11#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 12#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 13#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 14#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 15#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64))))) (Memory.readSimdSized s.mem .D64 ((s.regs.regs 10#5) + 0x0000000000000000#64))) ^^^ (ext8 (((((pmull2 ((AesGcmFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 9#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 10#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 11#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 12#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 13#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 14#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 15#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64))))) (((((pmull2 ((AesGcmFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 9#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 10#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 11#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 12#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 13#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 14#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 15#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64))))))))) := by
  rw [(agree s).v, sym_v19]; simp only [E.den, A.den, M.den, rnd]

end AesGcmKdw.BodySeg
end

section
-- module Solutions.AesGcmDebianKdec.BodyMath
/-! # The main loop body of the 128-bit decrypt kernel in mathematical form

Counter mode on eight blocks, and one aggregated GHASH step over the eight blocks that were in
`v8`–`v15` on entry (the previous iteration's input ciphertext), with accumulator `v19`.
`wst`, `swap64`, `red8`, `accL`, `accH` follow `AesGcmKdec.{Aes,Agg}` (`accM` takes the middle
table half directly). -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw

open Arm64 AesGcmFw

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

/-! ## GHASH -/

theorem lo_x (a b : BitVec 128) : lo (a ^^^ b) = lo a ^^^ lo b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'; simp [lo, hi']
theorem hi_x (a b : BitVec 128) : hi (a ^^^ b) = hi a ^^^ hi b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'; simp [hi, hi']
theorem app_x (a b c d : BitVec 64) : (a ++ b) ^^^ (c ++ d) = ((a ^^^ c) ++ (b ^^^ d) : BitVec 128) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_append]; split <;> rfl

theorem accL_eq (s : State) : accL (pows s) = kL s := by
  simp only [kL, x0, pows, powOff, blk', blk, List.zipIdx_cons, List.zipIdx_nil, List.map_cons,
    List.map_nil, accL, Nat.reduceAdd, Nat.reduceEqDiff, if_true, if_false, BitVec.reduceOfNat,
    BitVec.xor_zero]
  simp only [swap64, pmull2_eq, ext8_lohi, lo_x, hi_x, lo_append, hi_append, app_x]
  ac_rfl

theorem accH_eq (s : State) : accH (pows s) = kH s := by
  simp only [kH, x0, pows, powOff, blk', blk, List.zipIdx_cons, List.zipIdx_nil, List.map_cons,
    List.map_nil, accH, Nat.reduceAdd, Nat.reduceEqDiff, if_true, if_false, BitVec.reduceOfNat,
    BitVec.xor_zero]
  simp only [swap64, pmull_eq, ext8_lohi, lo_x, hi_x, lo_append, hi_append, app_x]
  ac_rfl

theorem accM_eq (s : State) : accM (mids s) = kM s := by
  simp only [kM, x0, mids, blk', blk, accM, Nat.reduceAdd, Nat.reduceEqDiff, if_true, if_false,
    BitVec.reduceOfNat, BitVec.xor_zero]
  simp only [swap64, pmull_eq, pmull2_eq, ext8_lohi, trn0_eq, trn1_eq, lo_x, hi_x, lo_append,
    hi_append, app_x]
  ac_rfl

open BodySeg in
theorem body_ghash (s : State) :
    (runI iBody s).vregs.regs 19#5 =
      red8 (redc s) (accL (pows s)) (accH (pows s)) (accM (mids s)) := by
  rw [out_v19, accL_eq, accH_eq, accM_eq]
  simp only [red8, redc, swap64, ← pmull_eq, ← ext8_lohi]
  simp only [kL, kH, kM, x0, tab, BitVec.reduceOfNat, BitVec.add_assoc, BitVec.reduceAdd,
    BitVec.add_zero]
  try ac_rfl

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianKdec.Fw.Mem
/-! # Loads and stores inside owned or read-only byte lists; stack regions

* `memRegion_split`, `memRegion_merge`: stack frames.
* `Readable m a bs`: the bytes of `bs` at `a` are readable and hold `bs` (from `a ↦ₛ bs` or
  `a ↦ᵣ bs`), with `read128_of`, `read64_of`, `read32_of`, `canRead_slice`.
* `sat_write128`, `sat_write64'`: a store inside owned bytes. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmFw

open Arm64 Arm64.Obj
open AesGcmDebian (leBytes)

/-! ## Reading -/

/-- Byte `j` of a `read64` is the memory byte at `a + j`. -/
theorem read64_byte (m : Memory) (a : BitVec 64) (j : Nat) (hj : j < 8) :
    (m.read64 a).extractLsb' (8 * j) 8 = m.read8 (a + BitVec.ofNat 64 j) := by
  simp only [Memory.read64]
  rw [show a + 0#64 = a + BitVec.ofNat 64 0 by rfl]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb']
  interval_cases j <;> interval_cases i <;> simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_append] <;> simp

/-- Byte `j` of a `read128` is the memory byte at `a + j`. -/
theorem read128_byte (m : Memory) (a : BitVec 64) (j : Nat) (hj : j < 16) :
    (m.read128 a).extractLsb' (8 * j) 8 = m.read8 (a + BitVec.ofNat 64 j) := by
  simp only [Memory.read128]
  by_cases h : j < 8
  · have : (m.read64 (a + 8#64) ++ m.read64 a).extractLsb' (8 * j) 8 =
        (m.read64 a).extractLsb' (8 * j) 8 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      simp [show 8 * j + i < 64 by omega]
    rw [this, read64_byte m a j h]
  · have : (m.read64 (a + 8#64) ++ m.read64 a).extractLsb' (8 * j) 8 =
        (m.read64 (a + 8#64)).extractLsb' (8 * (j - 8)) 8 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      rw [show 8 * j + i - 64 = 8 * (j - 8) + i by omega]
      simp [show ¬ 8 * j + i < 64 by omega]
    rw [this, read64_byte m (a + 8#64) (j - 8) (by omega),
      show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat,
      show 8 + (j - 8) = j by omega]

/-! ## Writing -/

end AesGcmFw
end

section
-- module Solutions.AesGcmDebianKdec.TailChain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw
open Arm64 Arm64.Obj AesGcmFw AesGcmDebian

theorem sTail : Slice 37848 wTail := by unfold Slice wTail; decide +kernel
theorem dTail : wTail.map decode = iTail.map some := by decide +kernel
theorem gTail : ∀ i ∈ iTail, Good i := by
  unfold iTail
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_ldr _ _ _
    | exact good_str _ _ _
    | exact good_ldp _ _ _ _
    | exact good_stp _ _ _ _
    | exact good_multi _ _ _ _ _ _ _ _
theorem eTail : iTail = ((Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0b#5 0x0b#5) :: (Arm64.Instr.simdExt true 0x13#5 0x8#4 0x13#5 0x13#5) :: (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x08#5 0x08#5) :: (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0a#5 0x0a#5) :: (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x05#5) :: (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1a#5 0x1b#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000000#64)) :: (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x17#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000b0#64)) :: (Arm64.Instr.simdExt true 0x17#5 0x8#4 0x17#5 0x17#5) :: (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x19#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000d0#64)) :: (Arm64.Instr.simdExt true 0x19#5 0x8#4 0x19#5 0x19#5) :: (Arm64.Instr.simdThreeSame true true 0x0#2 0x13#5 0x03#5 0x08#5 0x08#5) :: (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x09#5) :: (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) :: (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x14#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000080#64)) :: (Arm64.Instr.simdExt true 0x14#5 0x8#4 0x14#5 0x14#5) :: (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x16#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000a0#64)) :: (Arm64.Instr.simdExt true 0x16#5 0x8#4 0x16#5 0x16#5) :: (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0d#5 0x0d#5) :: (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0c#5 0x0c#5) :: (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0e#5 0x0e#5) :: (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x15#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000090#64)) :: (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x18#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000c0#64)) :: (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x06#5) :: (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) :: (Arm64.Instr.simdPmull true true 0x17#5 0x09#5 0x10#5) :: []) ++ (((Arm64.Instr.simdPmull false true 0x19#5 0x08#5 0x13#5) :: (Arm64.Instr.simdPmull true true 0x19#5 0x08#5 0x11#5) :: (Arm64.Instr.simdPermute true 0x3#2 0x08#5 0x2#3 0x09#5 0x12#5) :: (Arm64.Instr.simdPermute true 0x3#2 0x08#5 0x6#3 0x09#5 0x08#5) :: (Arm64.Instr.simdPmull true true 0x16#5 0x0a#5 0x1d#5) :: (Arm64.Instr.simdPmull false true 0x17#5 0x09#5 0x17#5) :: (Arm64.Instr.simdPmull true true 0x14#5 0x0b#5 0x09#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) :: (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x11#5 0x11#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) :: (Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x08#5 0x08#5) :: (Arm64.Instr.simdPmull false true 0x16#5 0x0a#5 0x16#5) :: (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x07#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) :: (Arm64.Instr.cryptoSha3FourReg false 0x1d#5 0x09#5 0x11#5 0x11#5) :: (Arm64.Instr.simdPermute true 0x3#2 0x0a#5 0x2#3 0x0b#5 0x1d#5) :: (Arm64.Instr.simdPermute true 0x3#2 0x0a#5 0x6#3 0x0b#5 0x0a#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) :: []) ++ (((Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) :: (Arm64.Instr.simdPmull true true 0x18#5 0x08#5 0x12#5) :: (Arm64.Instr.simdPmull false true 0x18#5 0x08#5 0x18#5) :: (Arm64.Instr.simdPmull false true 0x14#5 0x0b#5 0x14#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) :: (Arm64.Instr.simdThreeSame true true 0x0#2 0x17#5 0x03#5 0x13#5 0x13#5) :: (Arm64.Instr.simdThreeSame true true 0x0#2 0x1d#5 0x03#5 0x0a#5 0x0a#5) :: (Arm64.Instr.simdThreeSame true true 0x0#2 0x18#5 0x03#5 0x12#5 0x12#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) :: (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1c#5 0x1a#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000020#64)) :: (Arm64.Instr.cryptoSha3FourReg false 0x16#5 0x14#5 0x13#5 0x13#5) :: (Arm64.Instr.simdPmull true true 0x15#5 0x0a#5 0x1d#5) :: (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x17#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000050#64)) :: (Arm64.Instr.simdExt true 0x17#5 0x8#4 0x17#5 0x17#5) :: (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x19#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000070#64)) :: []) ++ (((Arm64.Instr.simdExt true 0x19#5 0x8#4 0x19#5 0x19#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) :: (Arm64.Instr.simdPmull false true 0x15#5 0x0a#5 0x15#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) :: (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x14#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000020#64)) :: (Arm64.Instr.simdExt true 0x14#5 0x8#4 0x14#5 0x14#5) :: (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x16#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000040#64)) :: (Arm64.Instr.simdExt true 0x16#5 0x8#4 0x16#5 0x16#5) :: (Arm64.Instr.cryptoSha3FourReg false 0x15#5 0x1d#5 0x12#5 0x12#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) :: (Arm64.Instr.simdPermute true 0x3#2 0x0c#5 0x2#3 0x0d#5 0x10#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) :: []) ++ (((Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) :: (Arm64.Instr.simdPmull true true 0x19#5 0x0c#5 0x08#5) :: (Arm64.Instr.simdPmull false true 0x19#5 0x0c#5 0x19#5) :: (Arm64.Instr.simdPermute true 0x3#2 0x0c#5 0x6#3 0x0d#5 0x0c#5) :: (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1b#5 0x1c#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000040#64)) :: (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x0f#5 0x0f#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) :: (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x15#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000030#64)) :: (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x18#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000060#64)) :: (Arm64.Instr.simdPmull true true 0x17#5 0x0d#5 0x0a#5) :: (Arm64.Instr.simdPmull false true 0x17#5 0x0d#5 0x17#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) :: (Arm64.Instr.simdPermute true 0x3#2 0x0e#5 0x2#3 0x0f#5 0x0d#5) :: (Arm64.Instr.simdPmull true true 0x16#5 0x0e#5 0x0b#5) :: (Arm64.Instr.simdPmull false true 0x16#5 0x0e#5 0x16#5) :: []) ++ (((Arm64.Instr.simdPermute true 0x3#2 0x0e#5 0x6#3 0x0f#5 0x0e#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) :: (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x0c#5 0x0c#5) :: (Arm64.Instr.cryptoSha3FourReg false 0x08#5 0x0a#5 0x11#5 0x11#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) :: (Arm64.Instr.simdThreeSame true true 0x0#2 0x0d#5 0x03#5 0x0e#5 0x0e#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) :: (Arm64.Instr.simdPmull true true 0x18#5 0x0c#5 0x10#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) :: []) ++ (((Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) :: (Arm64.Instr.simdPmull false true 0x18#5 0x0c#5 0x18#5) :: (Arm64.Instr.simdPmull true true 0x14#5 0x0f#5 0x0c#5) :: (Arm64.Instr.simdPmull true true 0x15#5 0x0e#5 0x0d#5) :: (Arm64.Instr.simdPmull false true 0x15#5 0x0e#5 0x15#5) :: (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1a#5 0x1b#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000060#64)) :: (Arm64.Instr.cryptoSha3FourReg false 0x18#5 0x10#5 0x12#5 0x12#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) :: (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.D64) 0x10#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x0a#5) 0x0000000000000000#64)) :: (Arm64.Instr.simdPmull false true 0x14#5 0x0f#5 0x14#5) :: (Arm64.Instr.cryptoSha3FourReg false 0x19#5 0x17#5 0x13#5 0x13#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) :: []) ++ (((Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) :: (Arm64.Instr.cryptoSha3FourReg false 0x15#5 0x0d#5 0x12#5 0x12#5) :: (Arm64.Instr.cryptoSha3FourReg false 0x16#5 0x14#5 0x13#5 0x13#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) :: (Arm64.Instr.cryptoSha3FourReg false 0x0b#5 0x0c#5 0x11#5 0x11#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) :: []) ++ (((Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) :: (Arm64.Instr.cryptoSha3FourReg false 0x11#5 0x13#5 0x12#5 0x12#5) :: (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1c#5 0x1a#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000080#64)) :: (Arm64.Instr.simdPmull false true 0x10#5 0x11#5 0x1d#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) :: (Arm64.Instr.simdExt true 0x11#5 0x8#4 0x11#5 0x15#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) :: (Arm64.Instr.cryptoSha3FourReg false 0x1d#5 0x15#5 0x12#5 0x12#5) :: (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x1b#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x00000000000000a0#64)) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5) :: []) ++ (((Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5) :: (Arm64.Instr.simdPmull false true 0x10#5 0x12#5 0x11#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5) :: (Arm64.Instr.simdExt true 0x12#5 0x8#4 0x12#5 0x15#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5) :: (Arm64.Instr.cryptoSha3FourReg false 0x11#5 0x15#5 0x13#5 0x13#5) :: (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5) :: (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5) :: [])))))))))) := rfl

theorem chainTail (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hH : RdT s.mem (baseVal s (some 3#5)))
    (hK : Rd s.mem (baseVal s (some 8#5)) 176)
    (hM : Rd s.mem (baseVal s (some 10#5)) 8)
    (h : ∀ d : BitVec 5 → Nat, Rel [3#5, 8#5, 10#5] s d (runI iTail s) → d 3#5 = 0 → d 8#5 = 0 → d 10#5 = 0 → Q (runI iTail s)) :
    chain Q iTail s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [3#5, 8#5, 10#5] iTail (fun _ => 0) d acc ∧ (d 3#5 = 0 ∧ d 8#5 = 0 ∧ d 10#5 = 0) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      rw [eTail]
      exact
      (Sim.append ((Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_ldp_off 0x1a#5 0x1b#5 0x08#5 0x0000000000000000#64 (by decide) (by decide)) <|
      (Sim.cons (one_ldr_off 0x17#5 0x03#5 0x00000000000000b0#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_ldr_off 0x19#5 0x03#5 0x00000000000000d0#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_ldr_off 0x14#5 0x03#5 0x0000000000000080#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_ldr_off 0x16#5 0x03#5 0x00000000000000a0#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_ldr_off 0x15#5 0x03#5 0x0000000000000090#64 (by decide) (by decide)) <|
      (Sim.cons (one_ldr_off 0x18#5 0x03#5 0x00000000000000c0#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      Sim.nil _ _))))))))))))))))))))))))))
      (Sim.append ((Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      Sim.nil _ _))))))))))))))))))))))))))
      (Sim.append ((Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_ldp_off 0x1c#5 0x1a#5 0x08#5 0x0000000000000020#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_ldr_off 0x17#5 0x03#5 0x0000000000000050#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_ldr_off 0x19#5 0x03#5 0x0000000000000070#64 (by decide) (by decide)) <|
      Sim.nil _ _))))))))))))))))))))))))))
      (Sim.append ((Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_ldr_off 0x14#5 0x03#5 0x0000000000000020#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_ldr_off 0x16#5 0x03#5 0x0000000000000040#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      Sim.nil _ _))))))))))))))))))))))))))
      (Sim.append ((Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_ldp_off 0x1b#5 0x1c#5 0x08#5 0x0000000000000040#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_ldr_off 0x15#5 0x03#5 0x0000000000000030#64 (by decide) (by decide)) <|
      (Sim.cons (one_ldr_off 0x18#5 0x03#5 0x0000000000000060#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      Sim.nil _ _))))))))))))))))))))))))))
      (Sim.append ((Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      Sim.nil _ _))))))))))))))))))))))))))
      (Sim.append ((Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_ldp_off 0x1a#5 0x1b#5 0x08#5 0x0000000000000060#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_ldrd_off 0x10#5 0x0a#5 0x0000000000000000#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      Sim.nil _ _))))))))))))))))))))))))))
      (Sim.append ((Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      Sim.nil _ _))))))))))))))))))))))))))
      (Sim.append ((Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_ldp_off 0x1c#5 0x1a#5 0x08#5 0x0000000000000080#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_ldr_off 0x1b#5 0x08#5 0x00000000000000a0#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      Sim.nil _ _))))))))))))))))))))))))))
      ((Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      Sim.nil _ _)))))))))))))))))))))))))))))))))))), ?val, ?perm⟩
    case val => exact ⟨rfl, rfl, rfl⟩
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | exact hH.perm (by decide) (by decide) | exact hK.perm (by decide) | exact hM.perm (by decide)
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r hd.1 hd.2.1 hd.2.2)

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianKdec.TailRegs
/-! Generated by `gen/body.py`: the registers and memory after the segment `Tail`
(function offsets 0x7f8 to 0xbe0) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw.TailSeg
open Arm64 Arm64.Obj AesGcmFw AesGcmKdw

theorem sym_ok : (run iTail init).isSome = true := by decide +kernel

theorem agree (s : State) : Agree s (runI iTail s) sym := by
  refine run_agree ?_ s
  have h := sym_ok
  unfold sym
  cases e : run iTail init with
  | none => rw [e] at h; cases h
  | some a => rfl

theorem sym_v0 : sym.v 0#5 = (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000080#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000080#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000060#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000060#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000040#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000040#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000020#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000020#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000000#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000000#64)) (.v 0#5)))))))))))))))))))) := by decide +kernel
theorem out_v0 (s : State) : (runI iTail s).vregs.regs 0#5 =
    (aese (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000080#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000080#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000060#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000060#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000040#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000040#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000020#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000020#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000000#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000000#64)) (s.vregs.regs 0#5))))))))))) := by
  rw [(agree s).v, sym_v0]; simp only [E.den, A.den, M.den, rnd]

theorem sym_v1 : sym.v 1#5 = (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000080#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000080#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000060#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000060#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000040#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000040#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000020#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000020#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000000#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000000#64)) (.v 1#5)))))))))))))))))))) := by decide +kernel
theorem out_v1 (s : State) : (runI iTail s).vregs.regs 1#5 =
    (aese (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000080#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000080#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000060#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000060#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000040#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000040#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000020#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000020#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000000#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000000#64)) (s.vregs.regs 1#5))))))))))) := by
  rw [(agree s).v, sym_v1]; simp only [E.den, A.den, M.den, rnd]

theorem sym_v2 : sym.v 2#5 = (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000080#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000080#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000060#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000060#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000040#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000040#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000020#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000020#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000000#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000000#64)) (.v 2#5)))))))))))))))))))) := by decide +kernel
theorem out_v2 (s : State) : (runI iTail s).vregs.regs 2#5 =
    (aese (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000080#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000080#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000060#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000060#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000040#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000040#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000020#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000020#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000000#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000000#64)) (s.vregs.regs 2#5))))))))))) := by
  rw [(agree s).v, sym_v2]; simp only [E.den, A.den, M.den, rnd]

theorem sym_v3 : sym.v 3#5 = (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000080#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000080#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000060#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000060#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000040#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000040#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000020#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000020#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000000#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000000#64)) (.v 3#5)))))))))))))))))))) := by decide +kernel
theorem out_v3 (s : State) : (runI iTail s).vregs.regs 3#5 =
    (aese (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000080#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000080#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000060#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000060#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000040#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000040#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000020#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000020#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000000#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000000#64)) (s.vregs.regs 3#5))))))))))) := by
  rw [(agree s).v, sym_v3]; simp only [E.den, A.den, M.den, rnd]

theorem sym_v4 : sym.v 4#5 = (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000080#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000080#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000060#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000060#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000040#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000040#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000020#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000020#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000000#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000000#64)) (.v 4#5)))))))))))))))))))) := by decide +kernel
theorem out_v4 (s : State) : (runI iTail s).vregs.regs 4#5 =
    (aese (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000080#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000080#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000060#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000060#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000040#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000040#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000020#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000020#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000000#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000000#64)) (s.vregs.regs 4#5))))))))))) := by
  rw [(agree s).v, sym_v4]; simp only [E.den, A.den, M.den, rnd]

theorem sym_v5 : sym.v 5#5 = (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000080#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000080#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000060#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000060#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000040#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000040#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000020#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000020#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000000#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000000#64)) (.rev32 (.v 30#5))))))))))))))))))))) := by decide +kernel
theorem out_v5 (s : State) : (runI iTail s).vregs.regs 5#5 =
    (aese (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000080#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000080#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000060#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000060#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000040#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000040#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000020#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000020#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000000#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000000#64)) (rev32s (s.vregs.regs 30#5)))))))))))) := by
  rw [(agree s).v, sym_v5]; simp only [E.den, A.den, M.den, rnd]

theorem sym_v6 : sym.v 6#5 = (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000080#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000080#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000060#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000060#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000040#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000040#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000020#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000020#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000000#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000000#64)) (.rev32 (.add4s (.v 30#5) (.v 31#5)))))))))))))))))))))) := by decide +kernel
theorem out_v6 (s : State) : (runI iTail s).vregs.regs 6#5 =
    (aese (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000080#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000080#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000060#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000060#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000040#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000040#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000020#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000020#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000000#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000000#64)) (rev32s (add4s (s.vregs.regs 30#5) (s.vregs.regs 31#5))))))))))))) := by
  rw [(agree s).v, sym_v6]; simp only [E.den, A.den, M.den, rnd]

theorem sym_v7 : sym.v 7#5 = (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000080#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000080#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000060#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000060#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000040#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000040#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000020#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000020#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000000#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000000#64)) (.rev32 (.add4s (.add4s (.v 30#5) (.v 31#5)) (.v 31#5)))))))))))))))))))))) := by decide +kernel
theorem out_v7 (s : State) : (runI iTail s).vregs.regs 7#5 =
    (aese (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000080#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000080#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000060#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000060#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000040#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000040#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000020#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000020#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000000#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000000#64)) (rev32s (add4s (add4s (s.vregs.regs 30#5) (s.vregs.regs 31#5)) (s.vregs.regs 31#5))))))))))))) := by
  rw [(agree s).v, sym_v7]; simp only [E.den, A.den, M.den, rnd]

theorem sym_v19 : sym.v 19#5 = (.xor3 (.xor3 (.xor3 (.xor3 (.xor (.pmull (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)))) (.pmull (.rev64 (.v 9#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000b0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000b0#64))))) (.pmull (.rev64 (.v 10#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)))) (.pmull (.rev64 (.v 11#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000080#64)) (.q .init (.add (.reg 3#5) 0x0000000000000080#64))))) (.pmull (.rev64 (.v 12#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000070#64)) (.q .init (.add (.reg 3#5) 0x0000000000000070#64)))) (.pmull (.rev64 (.v 13#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000050#64)) (.q .init (.add (.reg 3#5) 0x0000000000000050#64))))) (.pmull (.rev64 (.v 14#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000040#64)) (.q .init (.add (.reg 3#5) 0x0000000000000040#64)))) (.pmull (.rev64 (.v 15#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000020#64)) (.q .init (.add (.reg 3#5) 0x0000000000000020#64))))) (.pmull (.xor3 (.xor3 (.xor3 (.xor3 (.xor3 (.xor (.pmull2 (.xor (.trn 1 (.rev64 (.v 9#5)) (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5)))) (.trn 0 (.rev64 (.v 9#5)) (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))))) (.q .init (.add (.reg 3#5) 0x00000000000000c0#64))) (.pmull (.xor (.trn 1 (.rev64 (.v 9#5)) (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5)))) (.trn 0 (.rev64 (.v 9#5)) (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))))) (.q .init (.add (.reg 3#5) 0x00000000000000c0#64)))) (.pmull (.xor (.trn 1 (.rev64 (.v 11#5)) (.rev64 (.v 10#5))) (.trn 0 (.rev64 (.v 11#5)) (.rev64 (.v 10#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000090#64))) (.pmull2 (.xor (.trn 1 (.rev64 (.v 11#5)) (.rev64 (.v 10#5))) (.trn 0 (.rev64 (.v 11#5)) (.rev64 (.v 10#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000090#64)))) (.pmull (.xor (.trn 1 (.rev64 (.v 13#5)) (.rev64 (.v 12#5))) (.trn 0 (.rev64 (.v 13#5)) (.rev64 (.v 12#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000060#64))) (.pmull2 (.xor (.trn 1 (.rev64 (.v 13#5)) (.rev64 (.v 12#5))) (.trn 0 (.rev64 (.v 13#5)) (.rev64 (.v 12#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000060#64)))) (.pmull (.xor (.trn 1 (.rev64 (.v 15#5)) (.rev64 (.v 14#5))) (.trn 0 (.rev64 (.v 15#5)) (.rev64 (.v 14#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000030#64))) (.pmull2 (.xor (.trn 1 (.rev64 (.v 15#5)) (.rev64 (.v 14#5))) (.trn 0 (.rev64 (.v 15#5)) (.rev64 (.v 14#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000030#64)))) (.xor3 (.xor3 (.xor3 (.xor (.pmull2 (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)))) (.pmull2 (.rev64 (.v 9#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000b0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000b0#64))))) (.pmull2 (.rev64 (.v 10#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)))) (.pmull2 (.rev64 (.v 11#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000080#64)) (.q .init (.add (.reg 3#5) 0x0000000000000080#64))))) (.pmull2 (.rev64 (.v 12#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000070#64)) (.q .init (.add (.reg 3#5) 0x0000000000000070#64)))) (.pmull2 (.rev64 (.v 13#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000050#64)) (.q .init (.add (.reg 3#5) 0x0000000000000050#64))))) (.pmull2 (.rev64 (.v 14#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000040#64)) (.q .init (.add (.reg 3#5) 0x0000000000000040#64)))) (.pmull2 (.rev64 (.v 15#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000020#64)) (.q .init (.add (.reg 3#5) 0x0000000000000020#64))))) (.xor3 (.xor3 (.xor3 (.xor (.pmull (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)))) (.pmull (.rev64 (.v 9#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000b0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000b0#64))))) (.pmull (.rev64 (.v 10#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)))) (.pmull (.rev64 (.v 11#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000080#64)) (.q .init (.add (.reg 3#5) 0x0000000000000080#64))))) (.pmull (.rev64 (.v 12#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000070#64)) (.q .init (.add (.reg 3#5) 0x0000000000000070#64)))) (.pmull (.rev64 (.v 13#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000050#64)) (.q .init (.add (.reg 3#5) 0x0000000000000050#64))))) (.pmull (.rev64 (.v 14#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000040#64)) (.q .init (.add (.reg 3#5) 0x0000000000000040#64)))) (.pmull (.rev64 (.v 15#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000020#64)) (.q .init (.add (.reg 3#5) 0x0000000000000020#64)))))) (.pmull (.xor3 (.xor3 (.xor3 (.xor (.pmull2 (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)))) (.pmull2 (.rev64 (.v 9#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000b0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000b0#64))))) (.pmull2 (.rev64 (.v 10#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)))) (.pmull2 (.rev64 (.v 11#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000080#64)) (.q .init (.add (.reg 3#5) 0x0000000000000080#64))))) (.pmull2 (.rev64 (.v 12#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000070#64)) (.q .init (.add (.reg 3#5) 0x0000000000000070#64)))) (.pmull2 (.rev64 (.v 13#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000050#64)) (.q .init (.add (.reg 3#5) 0x0000000000000050#64))))) (.pmull2 (.rev64 (.v 14#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000040#64)) (.q .init (.add (.reg 3#5) 0x0000000000000040#64)))) (.pmull2 (.rev64 (.v 15#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000020#64)) (.q .init (.add (.reg 3#5) 0x0000000000000020#64))))) (.d .init (.add (.reg 10#5) 0x0000000000000000#64))) (.ext8 (.xor3 (.xor3 (.xor3 (.xor (.pmull2 (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)))) (.pmull2 (.rev64 (.v 9#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000b0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000b0#64))))) (.pmull2 (.rev64 (.v 10#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)))) (.pmull2 (.rev64 (.v 11#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000080#64)) (.q .init (.add (.reg 3#5) 0x0000000000000080#64))))) (.pmull2 (.rev64 (.v 12#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000070#64)) (.q .init (.add (.reg 3#5) 0x0000000000000070#64)))) (.pmull2 (.rev64 (.v 13#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000050#64)) (.q .init (.add (.reg 3#5) 0x0000000000000050#64))))) (.pmull2 (.rev64 (.v 14#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000040#64)) (.q .init (.add (.reg 3#5) 0x0000000000000040#64)))) (.pmull2 (.rev64 (.v 15#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000020#64)) (.q .init (.add (.reg 3#5) 0x0000000000000020#64))))) (.xor3 (.xor3 (.xor3 (.xor (.pmull2 (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)))) (.pmull2 (.rev64 (.v 9#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000b0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000b0#64))))) (.pmull2 (.rev64 (.v 10#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)))) (.pmull2 (.rev64 (.v 11#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000080#64)) (.q .init (.add (.reg 3#5) 0x0000000000000080#64))))) (.pmull2 (.rev64 (.v 12#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000070#64)) (.q .init (.add (.reg 3#5) 0x0000000000000070#64)))) (.pmull2 (.rev64 (.v 13#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000050#64)) (.q .init (.add (.reg 3#5) 0x0000000000000050#64))))) (.pmull2 (.rev64 (.v 14#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000040#64)) (.q .init (.add (.reg 3#5) 0x0000000000000040#64)))) (.pmull2 (.rev64 (.v 15#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000020#64)) (.q .init (.add (.reg 3#5) 0x0000000000000020#64))))))) (.d .init (.add (.reg 10#5) 0x0000000000000000#64))) (.ext8 (.xor3 (.xor3 (.xor3 (.xor3 (.xor3 (.xor (.pmull2 (.xor (.trn 1 (.rev64 (.v 9#5)) (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5)))) (.trn 0 (.rev64 (.v 9#5)) (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))))) (.q .init (.add (.reg 3#5) 0x00000000000000c0#64))) (.pmull (.xor (.trn 1 (.rev64 (.v 9#5)) (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5)))) (.trn 0 (.rev64 (.v 9#5)) (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))))) (.q .init (.add (.reg 3#5) 0x00000000000000c0#64)))) (.pmull (.xor (.trn 1 (.rev64 (.v 11#5)) (.rev64 (.v 10#5))) (.trn 0 (.rev64 (.v 11#5)) (.rev64 (.v 10#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000090#64))) (.pmull2 (.xor (.trn 1 (.rev64 (.v 11#5)) (.rev64 (.v 10#5))) (.trn 0 (.rev64 (.v 11#5)) (.rev64 (.v 10#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000090#64)))) (.pmull (.xor (.trn 1 (.rev64 (.v 13#5)) (.rev64 (.v 12#5))) (.trn 0 (.rev64 (.v 13#5)) (.rev64 (.v 12#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000060#64))) (.pmull2 (.xor (.trn 1 (.rev64 (.v 13#5)) (.rev64 (.v 12#5))) (.trn 0 (.rev64 (.v 13#5)) (.rev64 (.v 12#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000060#64)))) (.pmull (.xor (.trn 1 (.rev64 (.v 15#5)) (.rev64 (.v 14#5))) (.trn 0 (.rev64 (.v 15#5)) (.rev64 (.v 14#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000030#64))) (.pmull2 (.xor (.trn 1 (.rev64 (.v 15#5)) (.rev64 (.v 14#5))) (.trn 0 (.rev64 (.v 15#5)) (.rev64 (.v 14#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000030#64)))) (.xor3 (.xor3 (.xor3 (.xor (.pmull2 (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)))) (.pmull2 (.rev64 (.v 9#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000b0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000b0#64))))) (.pmull2 (.rev64 (.v 10#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)))) (.pmull2 (.rev64 (.v 11#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000080#64)) (.q .init (.add (.reg 3#5) 0x0000000000000080#64))))) (.pmull2 (.rev64 (.v 12#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000070#64)) (.q .init (.add (.reg 3#5) 0x0000000000000070#64)))) (.pmull2 (.rev64 (.v 13#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000050#64)) (.q .init (.add (.reg 3#5) 0x0000000000000050#64))))) (.pmull2 (.rev64 (.v 14#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000040#64)) (.q .init (.add (.reg 3#5) 0x0000000000000040#64)))) (.pmull2 (.rev64 (.v 15#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000020#64)) (.q .init (.add (.reg 3#5) 0x0000000000000020#64))))) (.xor3 (.xor3 (.xor3 (.xor (.pmull (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)))) (.pmull (.rev64 (.v 9#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000b0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000b0#64))))) (.pmull (.rev64 (.v 10#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)))) (.pmull (.rev64 (.v 11#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000080#64)) (.q .init (.add (.reg 3#5) 0x0000000000000080#64))))) (.pmull (.rev64 (.v 12#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000070#64)) (.q .init (.add (.reg 3#5) 0x0000000000000070#64)))) (.pmull (.rev64 (.v 13#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000050#64)) (.q .init (.add (.reg 3#5) 0x0000000000000050#64))))) (.pmull (.rev64 (.v 14#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000040#64)) (.q .init (.add (.reg 3#5) 0x0000000000000040#64)))) (.pmull (.rev64 (.v 15#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000020#64)) (.q .init (.add (.reg 3#5) 0x0000000000000020#64)))))) (.pmull (.xor3 (.xor3 (.xor3 (.xor (.pmull2 (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)))) (.pmull2 (.rev64 (.v 9#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000b0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000b0#64))))) (.pmull2 (.rev64 (.v 10#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)))) (.pmull2 (.rev64 (.v 11#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000080#64)) (.q .init (.add (.reg 3#5) 0x0000000000000080#64))))) (.pmull2 (.rev64 (.v 12#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000070#64)) (.q .init (.add (.reg 3#5) 0x0000000000000070#64)))) (.pmull2 (.rev64 (.v 13#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000050#64)) (.q .init (.add (.reg 3#5) 0x0000000000000050#64))))) (.pmull2 (.rev64 (.v 14#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000040#64)) (.q .init (.add (.reg 3#5) 0x0000000000000040#64)))) (.pmull2 (.rev64 (.v 15#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000020#64)) (.q .init (.add (.reg 3#5) 0x0000000000000020#64))))) (.d .init (.add (.reg 10#5) 0x0000000000000000#64))) (.ext8 (.xor3 (.xor3 (.xor3 (.xor (.pmull2 (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)))) (.pmull2 (.rev64 (.v 9#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000b0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000b0#64))))) (.pmull2 (.rev64 (.v 10#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)))) (.pmull2 (.rev64 (.v 11#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000080#64)) (.q .init (.add (.reg 3#5) 0x0000000000000080#64))))) (.pmull2 (.rev64 (.v 12#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000070#64)) (.q .init (.add (.reg 3#5) 0x0000000000000070#64)))) (.pmull2 (.rev64 (.v 13#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000050#64)) (.q .init (.add (.reg 3#5) 0x0000000000000050#64))))) (.pmull2 (.rev64 (.v 14#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000040#64)) (.q .init (.add (.reg 3#5) 0x0000000000000040#64)))) (.pmull2 (.rev64 (.v 15#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000020#64)) (.q .init (.add (.reg 3#5) 0x0000000000000020#64))))) (.xor3 (.xor3 (.xor3 (.xor (.pmull2 (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)))) (.pmull2 (.rev64 (.v 9#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000b0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000b0#64))))) (.pmull2 (.rev64 (.v 10#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)))) (.pmull2 (.rev64 (.v 11#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000080#64)) (.q .init (.add (.reg 3#5) 0x0000000000000080#64))))) (.pmull2 (.rev64 (.v 12#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000070#64)) (.q .init (.add (.reg 3#5) 0x0000000000000070#64)))) (.pmull2 (.rev64 (.v 13#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000050#64)) (.q .init (.add (.reg 3#5) 0x0000000000000050#64))))) (.pmull2 (.rev64 (.v 14#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000040#64)) (.q .init (.add (.reg 3#5) 0x0000000000000040#64)))) (.pmull2 (.rev64 (.v 15#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000020#64)) (.q .init (.add (.reg 3#5) 0x0000000000000020#64))))))) (.xor3 (.xor3 (.xor3 (.xor3 (.xor3 (.xor (.pmull2 (.xor (.trn 1 (.rev64 (.v 9#5)) (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5)))) (.trn 0 (.rev64 (.v 9#5)) (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))))) (.q .init (.add (.reg 3#5) 0x00000000000000c0#64))) (.pmull (.xor (.trn 1 (.rev64 (.v 9#5)) (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5)))) (.trn 0 (.rev64 (.v 9#5)) (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))))) (.q .init (.add (.reg 3#5) 0x00000000000000c0#64)))) (.pmull (.xor (.trn 1 (.rev64 (.v 11#5)) (.rev64 (.v 10#5))) (.trn 0 (.rev64 (.v 11#5)) (.rev64 (.v 10#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000090#64))) (.pmull2 (.xor (.trn 1 (.rev64 (.v 11#5)) (.rev64 (.v 10#5))) (.trn 0 (.rev64 (.v 11#5)) (.rev64 (.v 10#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000090#64)))) (.pmull (.xor (.trn 1 (.rev64 (.v 13#5)) (.rev64 (.v 12#5))) (.trn 0 (.rev64 (.v 13#5)) (.rev64 (.v 12#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000060#64))) (.pmull2 (.xor (.trn 1 (.rev64 (.v 13#5)) (.rev64 (.v 12#5))) (.trn 0 (.rev64 (.v 13#5)) (.rev64 (.v 12#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000060#64)))) (.pmull (.xor (.trn 1 (.rev64 (.v 15#5)) (.rev64 (.v 14#5))) (.trn 0 (.rev64 (.v 15#5)) (.rev64 (.v 14#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000030#64))) (.pmull2 (.xor (.trn 1 (.rev64 (.v 15#5)) (.rev64 (.v 14#5))) (.trn 0 (.rev64 (.v 15#5)) (.rev64 (.v 14#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000030#64)))) (.xor3 (.xor3 (.xor3 (.xor (.pmull2 (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)))) (.pmull2 (.rev64 (.v 9#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000b0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000b0#64))))) (.pmull2 (.rev64 (.v 10#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)))) (.pmull2 (.rev64 (.v 11#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000080#64)) (.q .init (.add (.reg 3#5) 0x0000000000000080#64))))) (.pmull2 (.rev64 (.v 12#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000070#64)) (.q .init (.add (.reg 3#5) 0x0000000000000070#64)))) (.pmull2 (.rev64 (.v 13#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000050#64)) (.q .init (.add (.reg 3#5) 0x0000000000000050#64))))) (.pmull2 (.rev64 (.v 14#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000040#64)) (.q .init (.add (.reg 3#5) 0x0000000000000040#64)))) (.pmull2 (.rev64 (.v 15#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000020#64)) (.q .init (.add (.reg 3#5) 0x0000000000000020#64))))) (.xor3 (.xor3 (.xor3 (.xor (.pmull (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)))) (.pmull (.rev64 (.v 9#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000b0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000b0#64))))) (.pmull (.rev64 (.v 10#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)))) (.pmull (.rev64 (.v 11#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000080#64)) (.q .init (.add (.reg 3#5) 0x0000000000000080#64))))) (.pmull (.rev64 (.v 12#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000070#64)) (.q .init (.add (.reg 3#5) 0x0000000000000070#64)))) (.pmull (.rev64 (.v 13#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000050#64)) (.q .init (.add (.reg 3#5) 0x0000000000000050#64))))) (.pmull (.rev64 (.v 14#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000040#64)) (.q .init (.add (.reg 3#5) 0x0000000000000040#64)))) (.pmull (.rev64 (.v 15#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000020#64)) (.q .init (.add (.reg 3#5) 0x0000000000000020#64)))))) (.pmull (.xor3 (.xor3 (.xor3 (.xor (.pmull2 (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)))) (.pmull2 (.rev64 (.v 9#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000b0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000b0#64))))) (.pmull2 (.rev64 (.v 10#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)))) (.pmull2 (.rev64 (.v 11#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000080#64)) (.q .init (.add (.reg 3#5) 0x0000000000000080#64))))) (.pmull2 (.rev64 (.v 12#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000070#64)) (.q .init (.add (.reg 3#5) 0x0000000000000070#64)))) (.pmull2 (.rev64 (.v 13#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000050#64)) (.q .init (.add (.reg 3#5) 0x0000000000000050#64))))) (.pmull2 (.rev64 (.v 14#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000040#64)) (.q .init (.add (.reg 3#5) 0x0000000000000040#64)))) (.pmull2 (.rev64 (.v 15#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000020#64)) (.q .init (.add (.reg 3#5) 0x0000000000000020#64))))) (.d .init (.add (.reg 10#5) 0x0000000000000000#64))) (.ext8 (.xor3 (.xor3 (.xor3 (.xor (.pmull2 (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)))) (.pmull2 (.rev64 (.v 9#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000b0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000b0#64))))) (.pmull2 (.rev64 (.v 10#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)))) (.pmull2 (.rev64 (.v 11#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000080#64)) (.q .init (.add (.reg 3#5) 0x0000000000000080#64))))) (.pmull2 (.rev64 (.v 12#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000070#64)) (.q .init (.add (.reg 3#5) 0x0000000000000070#64)))) (.pmull2 (.rev64 (.v 13#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000050#64)) (.q .init (.add (.reg 3#5) 0x0000000000000050#64))))) (.pmull2 (.rev64 (.v 14#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000040#64)) (.q .init (.add (.reg 3#5) 0x0000000000000040#64)))) (.pmull2 (.rev64 (.v 15#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000020#64)) (.q .init (.add (.reg 3#5) 0x0000000000000020#64))))) (.xor3 (.xor3 (.xor3 (.xor (.pmull2 (.xor (.rev64 (.v 8#5)) (.ext8 (.v 19#5) (.v 19#5))) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000d0#64)))) (.pmull2 (.rev64 (.v 9#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000b0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000b0#64))))) (.pmull2 (.rev64 (.v 10#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)))) (.pmull2 (.rev64 (.v 11#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000080#64)) (.q .init (.add (.reg 3#5) 0x0000000000000080#64))))) (.pmull2 (.rev64 (.v 12#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000070#64)) (.q .init (.add (.reg 3#5) 0x0000000000000070#64)))) (.pmull2 (.rev64 (.v 13#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000050#64)) (.q .init (.add (.reg 3#5) 0x0000000000000050#64))))) (.pmull2 (.rev64 (.v 14#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000040#64)) (.q .init (.add (.reg 3#5) 0x0000000000000040#64)))) (.pmull2 (.rev64 (.v 15#5)) (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000020#64)) (.q .init (.add (.reg 3#5) 0x0000000000000020#64))))))))) := by decide +kernel
theorem out_v19 (s : State) : (runI iTail s).vregs.regs 19#5 =
    ((((((pmull ((AesGcmFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)))) ^^^ (pmull (AesGcmFw.rev64 (s.vregs.regs 9#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64))))) ^^^ (pmull (AesGcmFw.rev64 (s.vregs.regs 10#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)))) ^^^ (pmull (AesGcmFw.rev64 (s.vregs.regs 11#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64))))) ^^^ (pmull (AesGcmFw.rev64 (s.vregs.regs 12#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)))) ^^^ (pmull (AesGcmFw.rev64 (s.vregs.regs 13#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64))))) ^^^ (pmull (AesGcmFw.rev64 (s.vregs.regs 14#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)))) ^^^ (pmull (AesGcmFw.rev64 (s.vregs.regs 15#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64))))) ^^^ (pmull (((((((pmull2 ((trn 1 (AesGcmFw.rev64 (s.vregs.regs 9#5)) ((AesGcmFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5)))) ^^^ (trn 0 (AesGcmFw.rev64 (s.vregs.regs 9#5)) ((AesGcmFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000c0#64))) ^^^ (pmull ((trn 1 (AesGcmFw.rev64 (s.vregs.regs 9#5)) ((AesGcmFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5)))) ^^^ (trn 0 (AesGcmFw.rev64 (s.vregs.regs 9#5)) ((AesGcmFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000c0#64)))) ^^^ (pmull ((trn 1 (AesGcmFw.rev64 (s.vregs.regs 11#5)) (AesGcmFw.rev64 (s.vregs.regs 10#5))) ^^^ (trn 0 (AesGcmFw.rev64 (s.vregs.regs 11#5)) (AesGcmFw.rev64 (s.vregs.regs 10#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000090#64))) ^^^ (pmull2 ((trn 1 (AesGcmFw.rev64 (s.vregs.regs 11#5)) (AesGcmFw.rev64 (s.vregs.regs 10#5))) ^^^ (trn 0 (AesGcmFw.rev64 (s.vregs.regs 11#5)) (AesGcmFw.rev64 (s.vregs.regs 10#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000090#64)))) ^^^ (pmull ((trn 1 (AesGcmFw.rev64 (s.vregs.regs 13#5)) (AesGcmFw.rev64 (s.vregs.regs 12#5))) ^^^ (trn 0 (AesGcmFw.rev64 (s.vregs.regs 13#5)) (AesGcmFw.rev64 (s.vregs.regs 12#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000060#64))) ^^^ (pmull2 ((trn 1 (AesGcmFw.rev64 (s.vregs.regs 13#5)) (AesGcmFw.rev64 (s.vregs.regs 12#5))) ^^^ (trn 0 (AesGcmFw.rev64 (s.vregs.regs 13#5)) (AesGcmFw.rev64 (s.vregs.regs 12#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000060#64)))) ^^^ (pmull ((trn 1 (AesGcmFw.rev64 (s.vregs.regs 15#5)) (AesGcmFw.rev64 (s.vregs.regs 14#5))) ^^^ (trn 0 (AesGcmFw.rev64 (s.vregs.regs 15#5)) (AesGcmFw.rev64 (s.vregs.regs 14#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000030#64))) ^^^ (pmull2 ((trn 1 (AesGcmFw.rev64 (s.vregs.regs 15#5)) (AesGcmFw.rev64 (s.vregs.regs 14#5))) ^^^ (trn 0 (AesGcmFw.rev64 (s.vregs.regs 15#5)) (AesGcmFw.rev64 (s.vregs.regs 14#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000030#64)))) ^^^ (((((pmull2 ((AesGcmFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 9#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 10#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 11#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 12#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 13#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 14#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 15#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64))))) ^^^ (((((pmull ((AesGcmFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)))) ^^^ (pmull (AesGcmFw.rev64 (s.vregs.regs 9#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64))))) ^^^ (pmull (AesGcmFw.rev64 (s.vregs.regs 10#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)))) ^^^ (pmull (AesGcmFw.rev64 (s.vregs.regs 11#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64))))) ^^^ (pmull (AesGcmFw.rev64 (s.vregs.regs 12#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)))) ^^^ (pmull (AesGcmFw.rev64 (s.vregs.regs 13#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64))))) ^^^ (pmull (AesGcmFw.rev64 (s.vregs.regs 14#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)))) ^^^ (pmull (AesGcmFw.rev64 (s.vregs.regs 15#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)))))) ^^^ (pmull (((((pmull2 ((AesGcmFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 9#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 10#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 11#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 12#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 13#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 14#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 15#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64))))) (Memory.readSimdSized s.mem .D64 ((s.regs.regs 10#5) + 0x0000000000000000#64))) ^^^ (ext8 (((((pmull2 ((AesGcmFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 9#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 10#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 11#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 12#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 13#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 14#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 15#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64))))) (((((pmull2 ((AesGcmFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 9#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 10#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 11#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 12#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 13#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 14#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 15#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64))))))) (Memory.readSimdSized s.mem .D64 ((s.regs.regs 10#5) + 0x0000000000000000#64))) ^^^ (ext8 (((((((pmull2 ((trn 1 (AesGcmFw.rev64 (s.vregs.regs 9#5)) ((AesGcmFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5)))) ^^^ (trn 0 (AesGcmFw.rev64 (s.vregs.regs 9#5)) ((AesGcmFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000c0#64))) ^^^ (pmull ((trn 1 (AesGcmFw.rev64 (s.vregs.regs 9#5)) ((AesGcmFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5)))) ^^^ (trn 0 (AesGcmFw.rev64 (s.vregs.regs 9#5)) ((AesGcmFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000c0#64)))) ^^^ (pmull ((trn 1 (AesGcmFw.rev64 (s.vregs.regs 11#5)) (AesGcmFw.rev64 (s.vregs.regs 10#5))) ^^^ (trn 0 (AesGcmFw.rev64 (s.vregs.regs 11#5)) (AesGcmFw.rev64 (s.vregs.regs 10#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000090#64))) ^^^ (pmull2 ((trn 1 (AesGcmFw.rev64 (s.vregs.regs 11#5)) (AesGcmFw.rev64 (s.vregs.regs 10#5))) ^^^ (trn 0 (AesGcmFw.rev64 (s.vregs.regs 11#5)) (AesGcmFw.rev64 (s.vregs.regs 10#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000090#64)))) ^^^ (pmull ((trn 1 (AesGcmFw.rev64 (s.vregs.regs 13#5)) (AesGcmFw.rev64 (s.vregs.regs 12#5))) ^^^ (trn 0 (AesGcmFw.rev64 (s.vregs.regs 13#5)) (AesGcmFw.rev64 (s.vregs.regs 12#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000060#64))) ^^^ (pmull2 ((trn 1 (AesGcmFw.rev64 (s.vregs.regs 13#5)) (AesGcmFw.rev64 (s.vregs.regs 12#5))) ^^^ (trn 0 (AesGcmFw.rev64 (s.vregs.regs 13#5)) (AesGcmFw.rev64 (s.vregs.regs 12#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000060#64)))) ^^^ (pmull ((trn 1 (AesGcmFw.rev64 (s.vregs.regs 15#5)) (AesGcmFw.rev64 (s.vregs.regs 14#5))) ^^^ (trn 0 (AesGcmFw.rev64 (s.vregs.regs 15#5)) (AesGcmFw.rev64 (s.vregs.regs 14#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000030#64))) ^^^ (pmull2 ((trn 1 (AesGcmFw.rev64 (s.vregs.regs 15#5)) (AesGcmFw.rev64 (s.vregs.regs 14#5))) ^^^ (trn 0 (AesGcmFw.rev64 (s.vregs.regs 15#5)) (AesGcmFw.rev64 (s.vregs.regs 14#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000030#64)))) ^^^ (((((pmull2 ((AesGcmFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 9#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 10#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 11#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 12#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 13#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 14#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 15#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64))))) ^^^ (((((pmull ((AesGcmFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)))) ^^^ (pmull (AesGcmFw.rev64 (s.vregs.regs 9#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64))))) ^^^ (pmull (AesGcmFw.rev64 (s.vregs.regs 10#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)))) ^^^ (pmull (AesGcmFw.rev64 (s.vregs.regs 11#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64))))) ^^^ (pmull (AesGcmFw.rev64 (s.vregs.regs 12#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)))) ^^^ (pmull (AesGcmFw.rev64 (s.vregs.regs 13#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64))))) ^^^ (pmull (AesGcmFw.rev64 (s.vregs.regs 14#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)))) ^^^ (pmull (AesGcmFw.rev64 (s.vregs.regs 15#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)))))) ^^^ (pmull (((((pmull2 ((AesGcmFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 9#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 10#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 11#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 12#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 13#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 14#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 15#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64))))) (Memory.readSimdSized s.mem .D64 ((s.regs.regs 10#5) + 0x0000000000000000#64))) ^^^ (ext8 (((((pmull2 ((AesGcmFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 9#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 10#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 11#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 12#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 13#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 14#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 15#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64))))) (((((pmull2 ((AesGcmFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 9#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 10#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 11#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 12#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 13#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 14#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 15#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64))))))) (((((((pmull2 ((trn 1 (AesGcmFw.rev64 (s.vregs.regs 9#5)) ((AesGcmFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5)))) ^^^ (trn 0 (AesGcmFw.rev64 (s.vregs.regs 9#5)) ((AesGcmFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000c0#64))) ^^^ (pmull ((trn 1 (AesGcmFw.rev64 (s.vregs.regs 9#5)) ((AesGcmFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5)))) ^^^ (trn 0 (AesGcmFw.rev64 (s.vregs.regs 9#5)) ((AesGcmFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000c0#64)))) ^^^ (pmull ((trn 1 (AesGcmFw.rev64 (s.vregs.regs 11#5)) (AesGcmFw.rev64 (s.vregs.regs 10#5))) ^^^ (trn 0 (AesGcmFw.rev64 (s.vregs.regs 11#5)) (AesGcmFw.rev64 (s.vregs.regs 10#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000090#64))) ^^^ (pmull2 ((trn 1 (AesGcmFw.rev64 (s.vregs.regs 11#5)) (AesGcmFw.rev64 (s.vregs.regs 10#5))) ^^^ (trn 0 (AesGcmFw.rev64 (s.vregs.regs 11#5)) (AesGcmFw.rev64 (s.vregs.regs 10#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000090#64)))) ^^^ (pmull ((trn 1 (AesGcmFw.rev64 (s.vregs.regs 13#5)) (AesGcmFw.rev64 (s.vregs.regs 12#5))) ^^^ (trn 0 (AesGcmFw.rev64 (s.vregs.regs 13#5)) (AesGcmFw.rev64 (s.vregs.regs 12#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000060#64))) ^^^ (pmull2 ((trn 1 (AesGcmFw.rev64 (s.vregs.regs 13#5)) (AesGcmFw.rev64 (s.vregs.regs 12#5))) ^^^ (trn 0 (AesGcmFw.rev64 (s.vregs.regs 13#5)) (AesGcmFw.rev64 (s.vregs.regs 12#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000060#64)))) ^^^ (pmull ((trn 1 (AesGcmFw.rev64 (s.vregs.regs 15#5)) (AesGcmFw.rev64 (s.vregs.regs 14#5))) ^^^ (trn 0 (AesGcmFw.rev64 (s.vregs.regs 15#5)) (AesGcmFw.rev64 (s.vregs.regs 14#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000030#64))) ^^^ (pmull2 ((trn 1 (AesGcmFw.rev64 (s.vregs.regs 15#5)) (AesGcmFw.rev64 (s.vregs.regs 14#5))) ^^^ (trn 0 (AesGcmFw.rev64 (s.vregs.regs 15#5)) (AesGcmFw.rev64 (s.vregs.regs 14#5)))) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000030#64)))) ^^^ (((((pmull2 ((AesGcmFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 9#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 10#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 11#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 12#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 13#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 14#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 15#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64))))) ^^^ (((((pmull ((AesGcmFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)))) ^^^ (pmull (AesGcmFw.rev64 (s.vregs.regs 9#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64))))) ^^^ (pmull (AesGcmFw.rev64 (s.vregs.regs 10#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)))) ^^^ (pmull (AesGcmFw.rev64 (s.vregs.regs 11#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64))))) ^^^ (pmull (AesGcmFw.rev64 (s.vregs.regs 12#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)))) ^^^ (pmull (AesGcmFw.rev64 (s.vregs.regs 13#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64))))) ^^^ (pmull (AesGcmFw.rev64 (s.vregs.regs 14#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)))) ^^^ (pmull (AesGcmFw.rev64 (s.vregs.regs 15#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)))))) ^^^ (pmull (((((pmull2 ((AesGcmFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 9#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 10#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 11#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 12#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 13#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 14#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 15#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64))))) (Memory.readSimdSized s.mem .D64 ((s.regs.regs 10#5) + 0x0000000000000000#64))) ^^^ (ext8 (((((pmull2 ((AesGcmFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 9#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 10#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 11#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 12#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 13#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 14#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 15#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64))))) (((((pmull2 ((AesGcmFw.rev64 (s.vregs.regs 8#5)) ^^^ (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5))) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000d0#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 9#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000b0#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 10#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 11#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 12#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000070#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 13#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000050#64))))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 14#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000040#64)))) ^^^ (pmull2 (AesGcmFw.rev64 (s.vregs.regs 15#5)) (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000020#64))))))))) := by
  rw [(agree s).v, sym_v19]; simp only [E.den, A.den, M.den, rnd]

theorem sym_v27 : sym.v 27#5 = (.q .init (.add (.reg 8#5) 0x00000000000000a0#64)) := by decide +kernel
theorem out_v27 (s : State) : (runI iTail s).vregs.regs 27#5 =
    (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x00000000000000a0#64)) := by
  rw [(agree s).v, sym_v27]; simp only [E.den, A.den, M.den, rnd]

theorem sym_v30 : sym.v 30#5 = (.add4s (.add4s (.add4s (.v 30#5) (.v 31#5)) (.v 31#5)) (.v 31#5)) := by decide +kernel
theorem out_v30 (s : State) : (runI iTail s).vregs.regs 30#5 =
    (add4s (add4s (add4s (s.vregs.regs 30#5) (s.vregs.regs 31#5)) (s.vregs.regs 31#5)) (s.vregs.regs 31#5)) := by
  rw [(agree s).v, sym_v30]; simp only [E.den, A.den, M.den, rnd]

theorem sym_v31 : sym.v 31#5 = (.v 31#5) := by decide +kernel
theorem out_v31 (s : State) : (runI iTail s).vregs.regs 31#5 =
    (s.vregs.regs 31#5) := by
  rw [(agree s).v, sym_v31]; simp only [E.den, A.den, M.den, rnd]

theorem sym_m : sym.m = .init := by decide +kernel
theorem out_mem (s : State) : (runI iTail s).mem =
    s.mem := by
  rw [(agree s).m, sym_m]; simp only [E.den, A.den, M.den, rnd]

end AesGcmKdw.TailSeg
end

section
-- module Solutions.AesGcmDebianKdec.TailMath
/-! # The segment `+0x7f8 … +0xbe0` in mathematical form

The same GHASH step as the loop body, and eight counter blocks taken up to the last `AESE`
(the final `EOR3` with the input and round key 10 comes after the segment). -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw

open Arm64 AesGcmFw

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

theorem tail_ghash (s : State) :
    (runI iTail s).vregs.regs 19#5 =
      red8 (redc s) (accL (pows s)) (accH (pows s)) (accM (mids s)) := by
  rw [TailSeg.out_v19, ← body_ghash, BodySeg.out_v19]

open TailSeg in
theorem tail_aes (s : State) :
    let s' := runI iTail s
    s'.vregs.regs 0#5 = aese (rk s 9) (wst (rk s) (cb s 0) 9) ∧
    s'.vregs.regs 1#5 = aese (rk s 9) (wst (rk s) (cb s 1) 9) ∧
    s'.vregs.regs 2#5 = aese (rk s 9) (wst (rk s) (cb s 2) 9) ∧
    s'.vregs.regs 3#5 = aese (rk s 9) (wst (rk s) (cb s 3) 9) ∧
    s'.vregs.regs 4#5 = aese (rk s 9) (wst (rk s) (cb s 4) 9) ∧
    s'.vregs.regs 5#5 = aese (rk s 9) (wst (rk s) (cb s 5) 9) ∧
    s'.vregs.regs 6#5 = aese (rk s 9) (wst (rk s) (cb s 6) 9) ∧
    s'.vregs.regs 7#5 = aese (rk s 9) (wst (rk s) (cb s 7) 9) ∧
    s'.vregs.regs 30#5 = ctrN s 3 := by
  intro s'
  simp only [s', out_v0, out_v1, out_v2, out_v3, out_v4, out_v5, out_v6, out_v7, out_v30]
  simp (config := { decide := true }) only [cb, ctr, ctrN, rk, wst, if_true, if_false,
    BitVec.add_assoc, BitVec.reduceAdd, BitVec.reduceOfNat, Nat.reduceMul, Nat.reduceSub,
    BitVec.add_zero, and_self]

theorem tail_mem (s : State) : (runI iTail s).mem = s.mem := by
  rw [TailSeg.out_mem]

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianKdec.LoopMath
/-! # The segments' math against FIPS 197 and SP 800-38D

`rev32s`/`add4s`/`ctrN` are the counter `inc_32`; `aes10` is `encrypt`; `red8`/`accL`/`accH`/`accM`
over the table `htable H` are GHASH. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw

open Arm64 AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197

attribute [local irreducible] Arm64.Memory.read128 Arm64.polyMul

/-! ## Byte order -/

/-! ## The counter -/

theorem add4s_oneTop (v : BitVec 128) : add4s v oneTop = AesGcmKdec.addTop 1#32 v := by
  have h : ∀ a b : BitVec 128, add4s a b =
      (a.extractLsb' 96 32 + b.extractLsb' 96 32) ++ (a.extractLsb' 64 32 + b.extractLsb' 64 32) ++
      (a.extractLsb' 32 32 + b.extractLsb' 32 32) ++ (a.extractLsb' 0 32 + b.extractLsb' 0 32) := by
    intro a b
    have r : add4s a b = 0#128 |||
        ((((a >>> (0 * 32) &&& ((1#128 <<< 32) - 1#128)) + (b >>> (0 * 32) &&& ((1#128 <<< 32) - 1#128))) &&& ((1#128 <<< 32) - 1#128)) <<< (0 * 32)) |||
        ((((a >>> (1 * 32) &&& ((1#128 <<< 32) - 1#128)) + (b >>> (1 * 32) &&& ((1#128 <<< 32) - 1#128))) &&& ((1#128 <<< 32) - 1#128)) <<< (1 * 32)) |||
        ((((a >>> (2 * 32) &&& ((1#128 <<< 32) - 1#128)) + (b >>> (2 * 32) &&& ((1#128 <<< 32) - 1#128))) &&& ((1#128 <<< 32) - 1#128)) <<< (2 * 32)) |||
        ((((a >>> (3 * 32) &&& ((1#128 <<< 32) - 1#128)) + (b >>> (3 * 32) &&& ((1#128 <<< 32) - 1#128))) &&& ((1#128 <<< 32) - 1#128)) <<< (3 * 32)) := by
      simp [add4s, zipSimdLanes, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
        List.range']
    have lane : ∀ (x : BitVec 128) (s : Nat),
        ((x >>> s) &&& 4294967295#128) = (x.extractLsb' s 32).setWidth 128 := by
      intro x s
      rw [show 4294967295#128 = BitVec.ofNat 128 (2 ^ 32 - 1) by decide]
      apply BitVec.eq_of_getLsbD_eq; intro i hi'
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat,
        Nat.testBit_two_pow_sub_one, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
      by_cases h : i < 32 <;> simp [h, hi', -BitVec.getLsbD_eq_getElem]
    have add : ∀ x y : BitVec 32,
        (x.setWidth 128 + y.setWidth 128) &&& 4294967295#128 = (x + y).setWidth 128 := by
      intro x y
      rw [show 4294967295#128 = BitVec.ofNat 128 (2 ^ 32 - 1) by decide]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, BitVec.toNat_ofNat,
        show (2 ^ 32 - 1) % 2 ^ 128 = 2 ^ 32 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
      have := x.isLt; have := y.isLt
      simp only [BitVec.toNat_add, BitVec.toNat_setWidth]
      omega
    rw [r]
    simp only [show (1#128 <<< 32) - 1#128 = 4294967295#128 by decide, Nat.zero_mul, Nat.one_mul,
      Nat.reduceMul, lane, add]
    generalize a.extractLsb' 0 32 + b.extractLsb' 0 32 = w0
    generalize a.extractLsb' 32 32 + b.extractLsb' 32 32 = w1
    generalize a.extractLsb' 64 32 + b.extractLsb' 64 32 = w2
    generalize a.extractLsb' 96 32 + b.extractLsb' 96 32 = w3
    apply BitVec.eq_of_getLsbD_eq; intro i hi'
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_append, BitVec.getLsbD_zero]
    interval_cases i <;> simp [-BitVec.getLsbD_eq_getElem]
  rw [h]
  have e : oneTop.extractLsb' 96 32 = 1#32 ∧ oneTop.extractLsb' 64 32 = 0#32 ∧
      oneTop.extractLsb' 32 32 = 0#32 ∧ oneTop.extractLsb' 0 32 = 0#32 := by decide
  rw [e.1, e.2.1, e.2.2.1, e.2.2.2]
  simp only [BitVec.add_zero, AesGcmKdec.addTop]
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.getLsbD_append]
  interval_cases i <;> simp

theorem addTop_addTop (a b : BitVec 32) (w : BitVec 128) :
    AesGcmKdec.addTop b (AesGcmKdec.addTop a w) = AesGcmKdec.addTop (a + b) w := by
  have h1 : (AesGcmKdec.addTop a w).extractLsb' 96 32 = w.extractLsb' 96 32 + a := by
    unfold AesGcmKdec.addTop
    apply BitVec.eq_of_getLsbD_eq; intro i hi'
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi', show ¬ 96 + i < 96 by omega]
  have h2 : (AesGcmKdec.addTop a w).extractLsb' 0 96 = w.extractLsb' 0 96 := by
    unfold AesGcmKdec.addTop
    apply BitVec.eq_of_getLsbD_eq; intro i hi'
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi']
  show (_ ++ _) = _
  rw [h1, h2, BitVec.add_assoc]; rfl

theorem add4s_rawCtr (c0 : BitVec 128) (j : Nat) :
    add4s (rawCtr c0 j) oneTop = rawCtr c0 (j + 1) := by
  rw [add4s_oneTop, rawCtr, addTop_addTop, rawCtr, BitVec.ofNat_add]

theorem ctrN_raw (s : State) (c0 : BitVec 128) (k : Nat) (h30 : s.vregs.regs 30#5 = rawCtr c0 k)
    (h31 : s.vregs.regs 31#5 = oneTop) : ∀ n, ctrN s n = rawCtr c0 (k + n)
  | 0 => h30
  | n + 1 => by
    show add4s (ctrN s n) (s.vregs.regs 31#5) = _
    rw [ctrN_raw s c0 k h30 h31 n, h31, add4s_rawCtr, Nat.add_assoc]

/-! ## The cipher -/

/-! ## The table -/

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianKdec.LoopMem
/-! # Memory facts for the loop: 128-bit stores, reads of unchanged cells, the table layout -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197

/-! ## Stores -/

theorem read8_cells {m m' : Memory} {a : BitVec 64} (h : m'.cells a = m.cells a) :
    m'.read8 a = m.read8 a := by simp only [Memory.read8, h]

/-! ## Reads -/

theorem ext_bytes16 (v w : BitVec 128)
    (h : ∀ j, j < 16 → v.extractLsb' (8 * j) 8 = w.extractLsb' (8 * j) 8) : v = w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  have := congrArg (fun b => b.getLsbD (i % 8)) (h (i / 8) (by omega))
  simpa [BitVec.getLsbD_extractLsb', show i % 8 < 8 by omega, Nat.div_add_mod,
    -BitVec.getLsbD_eq_getElem] using this

theorem read128_congr {m m' : Memory} {a : BitVec 64}
    (h : ∀ j, j < 16 → m'.cells (a + BitVec.ofNat 64 j) = m.cells (a + BitVec.ofNat 64 j)) :
    m'.read128 a = m.read128 a :=
  ext_bytes16 _ _ fun j hj => by
    rw [read128_byte _ _ _ hj, read128_byte _ _ _ hj, read8_cells (h j hj)]

theorem read64_congr {m m' : Memory} {a : BitVec 64}
    (h : ∀ j, j < 8 → m'.cells (a + BitVec.ofNat 64 j) = m.cells (a + BitVec.ofNat 64 j)) :
    m'.read64 a = m.read64 a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  have e : ∀ n : Memory, (n.read64 a).getLsbD i =
      (n.read8 (a + BitVec.ofNat 64 (i / 8))).getLsbD (i % 8) := by
    intro n
    rw [← read64_byte n a (i / 8) (by omega)]
    simp [BitVec.getLsbD_extractLsb', show i % 8 < 8 by omega, Nat.div_add_mod,
      -BitVec.getLsbD_eq_getElem]
  rw [e, e, read8_cells (h (i / 8) (by omega))]

/-! ## The table and the key from their bytes -/

/-! ## Block lists -/

/-! ## The loop branch -/

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianKdec.Loop
/-! # The main loop of the 128-bit decrypt kernel and the segment after it

`body_step` (one iteration, `+0x390 … +0x7f4`), `loop_run` (from `+0x390` to `+0x7f8`),
`after_loop` (`+0x7f8 … +0xbe0`), `loop_to_tail`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

/-- `reach_chain`, also keeping the status, the code and the final `pc`. -/
theorem reach_seg {p : Program} {Q : State → Prop} :
    ∀ (is : List Instr) (s : State), (∀ i ∈ is, Good i) → s.status = .Running →
      p.CodeLoaded s.mem →
      (∀ (m : Memory) (k : Nat) (h : k < is.length), p.CodeLoaded m →
        p.fetchMem m (s.pc + BitVec.ofNat 64 (4 * k)) = some is[k]) →
      chain (fun s' => s'.status = .Running → p.CodeLoaded s'.mem →
        s'.pc = s.pc + BitVec.ofNat 64 (4 * is.length) → Reach p s' Q) is s → Reach p s Q
  | [], s, _, hrun, hCL, _, hc => hc hrun hCL (by simp)
  | i :: is, s, hg, hrun, hCL, hf, hc => by
    obtain ⟨hok, hc⟩ := hc
    obtain ⟨he, hst, hpc⟩ := hg i (List.mem_cons_self ..) (evalSvc p.svc) s hok
    have h0 : p.fetchMem s.mem s.pc = some i := by
      have := hf s.mem 0 (by simp) hCL
      simpa using this
    have hstep : Step p s (eff i s) := he ▸ Step.exec hrun h0
    have hCL' : p.CodeLoaded (eff i s).mem :=
      codeLoaded_steps (Steps.step hstep (Steps.refl _)) hCL
    have adv : ∀ k : Nat, s.pc + 4#64 + BitVec.ofNat 64 (4 * k) =
        s.pc + BitVec.ofNat 64 (4 * (k + 1)) := by
      intro k
      rw [BitVec.add_assoc, show 4 * (k + 1) = 4 + 4 * k by omega, BitVec.ofNat_add]
    refine Reach.steps (Steps.step hstep (Steps.refl _)) ?_
    refine reach_seg is (eff i s) (fun j hj => hg j (List.mem_cons_of_mem _ hj))
      (by rw [hst]; exact hrun) hCL' (fun m k hk hm => ?_) ?_
    · have := hf m (k + 1) (by simpa using hk) hm
      rw [hpc, adv]
      simpa using this
    · rw [hpc, adv]
      exact hc

theorem tail_x (s : State) (r : BitVec 5) : (runI iTail s).regs.regs r = s.regs.regs r := by
  have h : ∀ r : BitVec 5, decide (TailSeg.sym.x r = .reg r) = true := by decide +kernel
  rw [(TailSeg.agree s).x, of_decide_eq_true (h r)]
  simp only [A.den]

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

theorem disj_cells {m : Memory} {k : Nat} (M : MemAt g m0 m k) (hk : k ≤ g.N) {a : BitVec 64}
    {i : Nat} (h : g.Disj a i) : m.cells (a + BitVec.ofNat 64 i) = m0.cells (a + BitVec.ofNat 64 i) :=
  M.frame _ fun j hj => h j (by omega)

theorem disj_read128 {m : Memory} {k : Nat} (M : MemAt g m0 m k) (hk : k ≤ g.N) {a : BitVec 64}
    {o : Nat} (h : ∀ t, t < 16 → g.Disj a (o + t)) :
    m.read128 (a + BitVec.ofNat 64 o) = m0.read128 (a + BitVec.ofNat 64 o) :=
  read128_congr fun t ht => by
    rw [add_add_ofNat]; exact disj_cells M hk (h t ht)

/-- Table, round keys and reduction constant, read in the current state. -/
theorem env_reads (L : Layout g m0) {s : State} {off k : Nat} (I : At pl ex g m0 off k s)
    (hk : k ≤ g.N) :
    TabOk g.H (tab s) ∧ redc s = AesGcmGh.c64 ∧ KeysOk g.key (rk s) := by
  have e3 : s.regs.regs 3#5 = g.xiP := (I.xother _ (by decide) (by decide)).trans I.x3
  have e8 : s.regs.regs 8#5 = g.keyP := (I.xother _ (by decide) (by decide)).trans I.x8
  have e10 : s.regs.regs 10#5 = g.cP := (I.xother _ (by decide) (by decide)).trans I.x10
  refine ⟨?_, ?_, ?_⟩
  · have e : ∀ o, 32 ≤ o → o + 16 ≤ 224 →
        tab s o = m0.read128 (g.xiP + BitVec.ofNat 64 o) := by
      intro o h1 h2
      show s.mem.read128 _ = _
      rw [e3]
      exact disj_read128 I.mem hk fun t ht => L.tabD _ (by omega) (by omega)
    have T := L.tab
    constructor
    · rw [e 32 (by decide) (by decide)]; exact T.p1
    · rw [e 48 (by decide) (by decide)]; exact T.k12
    · rw [e 64 (by decide) (by decide)]; exact T.p2
    · rw [e 80 (by decide) (by decide)]; exact T.p3
    · rw [e 96 (by decide) (by decide)]; exact T.k34
    · rw [e 112 (by decide) (by decide)]; exact T.p4
    · rw [e 128 (by decide) (by decide)]; exact T.p5
    · rw [e 144 (by decide) (by decide)]; exact T.k56
    · rw [e 160 (by decide) (by decide)]; exact T.p6
    · rw [e 176 (by decide) (by decide)]; exact T.p7
    · rw [e 192 (by decide) (by decide)]; exact T.k78
    · rw [e 208 (by decide) (by decide)]; exact T.p8
  · have h : s.mem.read64 g.cP = m0.read64 g.cP :=
      read64_congr fun t ht => disj_cells I.mem hk (L.cD t ht)
    show lo ((s.mem.read64 (s.regs.regs 10#5)).zeroExtend 128) = _
    rw [e10, h, L.cVal]
    decide
  · intro j hj
    have : rk s j = m0.read128 (g.keyP + BitVec.ofNat 64 (16 * j)) := by
      show s.mem.read128 _ = _
      rw [e8]
      exact disj_read128 I.mem hk fun t ht => L.keyD _ (by omega)
    rw [this]; exact L.keys j hj

/-- The counters of the eight blocks of a segment. -/
theorem cb_eq {s : State} {off k : Nat} (I : At pl ex g m0 off k s) (i : Nat) (hi' : i < 8) :
    cb s i = ctrBlk g.c0 (k + i) := by
  unfold cb
  split
  · rename_i h; exact I.ctr i h
  · rw [AesGcmKdw.ctr, ctrN_raw s g.c0 (k + 5) I.v30 I.v31, ctrBlk,
      show k + 5 + (i - 5) = k + i by omega]

/-- **The segment after the loop** (`+0x7f8 … +0xbe0`). -/
theorem after_loop (hP : opensslDebianAesGcmLib.Placeable pl) (L : Layout g m0) {s : State}
    {k : Nat} (I : At pl ex g m0 2040 k s) (hk : k ≤ g.N) :
    Reach (P pl ex) s (AtTail pl ex g m0 k) := by
  have e3 : s.regs.regs 3#5 = g.xiP := (I.xother _ (by decide) (by decide)).trans I.x3
  have e8 : s.regs.regs 8#5 = g.keyP := (I.xother _ (by decide) (by decide)).trans I.x8
  have e10 : s.regs.regs 10#5 = g.cP := (I.xother _ (by decide) (by decide)).trans I.x10
  refine reach_seg iTail s gTail I.run I.code (fun m j h hm => ?_) ?_
  · rw [I.pc]
    exact fetch_block hP sTail dTail (by decide) (by decide +kernel) (by decide +kernel) m j h hm
  refine chainTail s _ I.al ?_ ?_ ?_ ?_
  · show RdT s.mem (s.regs.regs 3#5)
    intro a len h1 h2
    rw [e3]; exact (I.mem.mono _ _).1 (L.tabR a len h1 h2)
  · show Rd s.mem (s.regs.regs 8#5) 176
    intro a len h1
    rw [e8]; exact (I.mem.mono _ _).1 (L.keyR a len h1)
  · show Rd s.mem (s.regs.regs 10#5) 8
    intro a len h1
    rw [e10]; exact (I.mem.mono _ _).1 (L.cR a len h1)
  intro d R _ _ _ hrun hCL hpc
  obtain ⟨T, c, K⟩ := env_reads L I hk
  have ha := tail_aes s
  have hm := tail_mem s
  have hg := tail_ghash s
  have hx := tail_x s
  have h31 := TailSeg.out_v31 s
  have hv : (runI iTail s).vregs = (runI iTail s).vregs := rfl
  simp only at ha
  generalize hs' : runI iTail s = s' at R hrun hCL hpc ha hm hg hx h31 ⊢
  have hlen : iTail.length = 250 := by decide +kernel
  refine Reach.done
    { pc := by rw [hpc, I.pc, hlen, add_add_ofNat]
      run := hrun, code := hCL, al := R.al, sp := by rw [R.sp]; exact I.sp
      x0 := by rw [hx]; exact I.x0
      x2 := by rw [hx]; exact I.x2
      xother := fun r h0 h2 => by rw [hx]; exact I.xother r h0 h2
      v19 := by rw [hg]; exact seg_ghash L I hk
      keystream := ?_
      v30 := by
        rw [ha.2.2.2.2.2.2.2.2, ctrN_raw s g.c0 (k + 5) I.v30 I.v31]
      v31 := by rw [h31]; exact I.v31
      mem := by rw [hm]; exact I.mem
      prev := ⟨s, I, by rw [hs']⟩ }
  intro j hj p hjN
  have h : s'.vregs.regs (BitVec.ofNat 5 j) = aese (rk s 9) (wst (rk s) (cb s j) 9) := by
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    · exact ha.1
    · exact ha.2.1
    · exact ha.2.2.1
    · exact ha.2.2.2.1
    · exact ha.2.2.2.2.1
    · exact ha.2.2.2.2.2.1
    · exact ha.2.2.2.2.2.2.1
    · exact ha.2.2.2.2.2.2.2.1
  have k10 : m0.read128 (g.keyP + BitVec.ofNat 64 160) = rk s 10 := by
    show _ = s.mem.read128 _
    rw [e8]
    exact (disj_read128 I.mem hk fun t ht => L.keyD _ (by omega)).symm
  rw [h, k10, show aese (rk s 9) (wst (rk s) (cb s j) 9) ^^^ rk s 10 = aes10 (rk s) (cb s j) from rfl,
    cb_eq I j hj, aes10_gctr g.key L.keyLen (rk s) K, L.c0_iv]

/-- From the loop entry at `+0x390` to the tail at `+0xbe0`. -/
theorem loop_to_tail (hP : opensslDebianAesGcmLib.Placeable pl) (L : Layout g m0) {s : State}
    {k : Nat} (I : At pl ex g m0 912 k s) (h8 : 8 ∣ k) (hk : k < 8 * g.B) :
    Reach (P pl ex) s (AtTail pl ex g m0 (8 * g.B)) :=
  Reach.trans (loop_run hP L I h8 hk) fun _ I' =>
    after_loop hP L I' (by unfold LG.B at hk ⊢; omega)

end

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianKdec.GlueTail
/-! # From `AtTail` (after the loop) to `TailIn` (the tail's entry invariant) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmKdw

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

theorem tailIn_of_atTail (L : Layout g m0) {k : Nat} {s : State} (A : AtTail pl ex g m0 k s)
    (hk : k ≤ g.N) : TailIn pl ex g m0 k s := by
  obtain ⟨e, I, hv⟩ := A.prev
  have e8 : e.regs.regs 8#5 = g.keyP := (I.xother _ (by decide) (by decide)).trans I.x8
  have v27 : s.vregs.regs 27#5 = m0.read128 (g.keyP + BitVec.ofNat 64 160) := by
    rw [hv, TailSeg.out_v27 e, e8]
    exact disj_read128 I.mem hk fun t ht => L.keyD _ (by omega)
  exact
    { pc := A.pc, run := A.run, code := A.code, al := A.al, sp := A.sp, x0 := A.x0, x2 := A.x2
      xother := A.xother, v19 := A.v19, keystream := A.keystream, v27 := v27, v30 := A.v30
      v31 := A.v31, mem := A.mem }

end

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianKdec.GlueRun
/-! # From `+0x2c` (after the prologue) to the epilogue `+0xf28`, on `N ≥ 1` blocks -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmKdw

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian

section
variable {pl : Placement} {ex : String → Option (State → State)} {m0 : Memory}

theorem run_mid_oai (hP : opensslDebianAesGcmLib.Placeable pl) (g : LG) (L : Layout g m0)
    {ivP : BitVec 64} (M : MEnv g m0 ivP)
    (hNL : ∀ j, j < 16 * g.N → m0.isLazyFree (g.out + BitVec.ofNat 64 j) = false)
    (hxi : Readable m0 g.xiP g.xi) (hxiL : g.xi.length = 16) (s : State)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 (fnOff + 44)) (hrun : s.status = .Running)
    (hCL : (P pl ex).CodeLoaded s.mem) (hal : s.spAligned = true) (hmem : s.mem = m0)
    (hsp : s.sp = g.sp0) (hcP : g.cP = g.sp0 + 64#64)
    (h0 : s.regs.regs 0#5 = g.inp) (h1 : s.regs.regs 1#5 = BitVec.ofNat 64 (128 * g.N))
    (h2 : s.regs.regs 2#5 = g.out) (h3 : s.regs.regs 3#5 = g.xiP)
    (h8 : s.regs.regs 8#5 = g.keyP) (h9 : s.regs.regs 9#5 = BitVec.ofNat 64 (16 * g.N))
    (h16 : s.regs.regs 16#5 = ivP) :
    Reach (P pl ex) s (fun u => ∃ r0 : BitVec 5 → BitVec 64,
      AtEnd pl ex { g with r0 := r0 } m0 ivP s.regs.regs u) := by
  have hN := M.N1
  refine Reach.trans (front_run hP L hN M.c0 M.ivR M.xiR hxi hxiL s hpc hrun hCL hal hmem hsp hcP
    h0 h1 h2 h3 h8 h9 h16) fun u hu => ?_
  obtain ⟨r0, E, hc⟩ := hu
  have L' : Layout { g with r0 := r0 } m0 := by
    obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19⟩ := L; exact ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19⟩
  have M' : MEnv { g with r0 := r0 } m0 ivP := by
    obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9⟩ := M; exact ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9⟩
  have fin : ∀ (k : Nat) (v : State), TailIn pl ex { g with r0 := r0 } m0 k v → k < g.N →
      g.N ≤ k + 8 → Reach (P pl ex) v (fun u => ∃ r0 : BitVec 5 → BitVec 64,
        AtEnd pl ex { g with r0 := r0 } m0 ivP s.regs.regs u) := fun k v I hk1 hk2 =>
    Reach.mono (tail_run_nl hP L' M' E I hk1 hk2 hNL) fun w hw => ⟨r0, hw⟩
  have hB : 8 * g.B + 1 ≤ g.N := by unfold LG.B; omega
  have hB2 : g.N ≤ 8 * g.B + 8 := by unfold LG.B; omega
  rcases hc with ⟨hN8, I⟩ | ⟨h9N, ⟨h2B, I⟩ | ⟨h1B, I⟩⟩
  · exact fin 0 u I (by omega) (by omega)
  · refine Reach.trans (loop_to_tail hP L' I (by decide) (by show 8 < 8 * g.B; omega))
      fun v A => ?_
    exact fin _ v (tailIn_of_atTail L' A (by show 8 * g.B ≤ g.N; omega))
      (by show 8 * g.B < g.N; omega) (by show g.N ≤ 8 * g.B + 8; omega)
  · refine Reach.trans (after_loop hP L' I (by show 8 ≤ g.N; omega)) fun v A => ?_
    exact fin 8 v (tailIn_of_atTail L' A (by show 8 ≤ g.N; omega)) (by omega)
      (by omega)

end

end AesGcmKdw
end

theorem solution : type_of% @AesGcmKdw.run_mid_oai := @AesGcmKdw.run_mid_oai
