-- Prove2me | solution 1 for AesGcmPlain.E256.loop_step_pg
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T09:00:13.22843+00:00
-- url     : https://prove2.me/submissions/73fc8d42-22d6-4dae-8efa-15e84357ca94

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.List.Induction
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_16.hex_24.Def_PlnG000
import Theorems.hex_b7.hex_93.Thm_AesGcmDebian_montReduce_clmul_twist_eq_mul
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Theorems.hex_57.hex_b3.Thm_AesGcmAllFw_Reach_done_pg
import Theorems.hex_8d.hex_cf.Thm_AesGcmAllFw_add_add_ofNat_pg
import Theorems.hex_52.hex_e2.Thm_AesGcmAllFw_canRead_slice_pg
import Theorems.hex_7d.hex_fe.Thm_AesGcmPlain_E256_out_block_pg
import Theorems.hex_2d.hex_0c.Thm_AesGcmPlain_E256_spAligned_of_sp_pg
import Theorems.hex_7d.hex_c0.Thm_AesGcmPlain_acc_step_pg
import Theorems.hex_ca.hex_2d.Thm_AesGcmPlain_ext8_self_pg
import Theorems.hex_e5.hex_ba.Thm_AesGcmPlain_memAt_wb_pg

section
-- module Solutions.AesGcmDebianAllPlainF.Fw.Pieces
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # Byte-slice ownership: reads, writes, splits

Plain-Lean replacements for the parts of DeepMind's ProofLib (google-deepmind/code-verification
@ 8c8d371f, Apache-2.0, `ProofLib/SepLogic/Bytes.lean`) that the x25519 ladder proofs use:
`a ↦ₛ bs` owns `bs` at `a`; a store to an owned byte updates the list; `pointsTo64` and `memRegion`
are byte slices. -/

set_option autoImplicit false

namespace Arm64

/-! ## Memory facts about `write8` -/

namespace Memory

theorem perm_write8' (m : Memory) (x y : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).perm y = m.perm y := by
  by_cases h : y = x
  · subst h; simp only [write8, perm, rawPerm, if_true]
    cases hc : m.cells y with
    | none => rfl
    | some c => obtain ⟨p, b⟩ := c; cases p <;> rfl
  · simp [write8, perm, h]

theorem isLazyFree_write8_same' (m : Memory) (x : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).isLazyFree x = false := by
  simp only [write8, isLazyFree, rawPerm, if_true]
  cases hc : m.cells x with
  | none => rfl
  | some c => obtain ⟨p, b⟩ := c; cases p <;> rfl

theorem isLazyFree_write8_ne' (m : Memory) {x y : BitVec 64} (v : BitVec 8) (h : y ≠ x) :
    (m.write8 x v).isLazyFree y = m.isLazyFree y := by
  simp [write8, isLazyFree, h]

end Memory

/-! ## Byte slices as heaps -/

/-! ## Satisfaction-level reads and writes -/

/-! ## Splitting byte slices -/

end Arm64
end

section
-- module Solutions.AesGcmDebianAllPlainF.Fw.MkS
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # Abstract machine states

Every state inside a block proof is `mkS s0 pc r sp ps m v`: the state `s0` with the program
counter, the general registers, the stack pointer, the flags, the memory and the vector registers
replaced. The instruction evaluators map such states to such states, and these lemmas let `simp`
compute the result without unfolding `State`. -/

set_option autoImplicit false

namespace AesGcmAllFw


open Arm64

theorem upd_ne {α : Type} (r : BitVec 5 → α) {i j : BitVec 5} (v : α) (h : j ≠ i) :
    upd r i v j = r j := by
  simp [upd, h]

theorem mkS_self (s : State) : mkS s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs = s := rfl

/-- Register reads of the entry state, as `mkS` sees them. -/
theorem readGpr_eq (s : State) (i : BitVec 5) (h : i ≠ 31#5) :
    s.readReg64 (.gpr i) = s.regs.regs i := by
  simp [State.readReg64, RegFile.read, h]

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllPlainF.Fw.Exec
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # Execution by backward chaining, and the loop rules

`Reach cpu p s Q`: from `s` the program `p` reaches a state satisfying `Q` on `cpu`. `Reach.mk` runs one fetched
instruction on an abstract state `mkS …`; `Reach.mkC` also keeps track of the loaded code.
`Reach.loop` and `Reach.loop_from` are induction on the number of iterations left. -/

set_option autoImplicit false

namespace AesGcmAllFw

open Arm64 Arm64.Obj

/-! ## The CPU and the gate of an instruction

`Reach cpu p s Q`: from `s` the program `p` reaches a state satisfying `Q` by a v2 run
(`Arm64.V2.Steps Arm64.V2.isa cpu`). Every
instruction executed through `Reach.mk` carries a `Gate`: the CPU has every capability bit
`V2.baseReqs` demands and the instruction is not the `MIDR_EL1` read; then the v2 step is the v1
step. The gate of a concrete instruction is discharged by `decide +kernel` against the list of bits
`CpuHas bits cpu` the proof assumes (once per proof, not per instruction). -/

theorem fetchMem_of_v1' {prog : Program} {m : Memory} {pc : BitVec 64} {i : Instr}
    (h : prog.fetchMem m pc = some i) : V2.fetchMem V2.isa prog m pc = some (.base i) := by
  unfold Program.fetchMem at h
  unfold V2.fetchMem V2.decode
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · simp at h
      · rename_i h1 h2 h3
        simp [h1, h2, h3, h]

theorem v2_step_of_gate {cpu : V2.Cpu} {p : Program} {s : State} {i : Instr}
    (hrun : s.status = .Running) (hf : p.fetchMem s.mem s.pc = some i) (hg : Gate cpu i) :
    V2.Step V2.isa cpu p s (p.evalInst i s) := by
  have hx : V2.execDecoded cpu p (V2.Decoded.base (E := V2.isa) i) s = p.evalInst i s := by
    have hall : cpu.hasAll (V2.Decoded.base (E := V2.isa) i).reqs = true := hg.1
    simp only [V2.execDecoded, hall, if_true, V2.execBase]
    split
    · rename_i sysreg rt
      split
      · rename_i hm
        subst hm
        exact absurd rfl (hg.2 rt)
      · rfl
    · rfl
  rw [← hx]
  exact V2.Step.exec hrun (fetchMem_of_v1' hf)

theorem Reach.exec {cpu : V2.Cpu} {p : Program} {s : State} {Q : State → Prop} {i : Instr}
    (hrun : s.status = .Running) (hf : p.fetchMem s.mem s.pc = some i) (hg : Gate cpu i)
    (h : Reach cpu p (execInstWithSvc (evalSvc p.svc) i s) Q) : Reach cpu p s Q := by
  obtain ⟨sf, hst2, hq⟩ := h
  exact ⟨sf, V2.Steps.step (v2_step_of_gate hrun hf hg) hst2, hq⟩

/-- One instruction on an abstract state: fetch `i`, compute `execInstWithSvc` (rewrite it with
the `ex_*` lemmas). The gate is discharged from the proof's `CpuHas` hypothesis (or, for an
instruction that needs no capability, from `cpuHas_nil`). -/
theorem Reach.mk {cpu : V2.Cpu} {p : Program} {s0 : State} {pc : BitVec 64}
    {r : BitVec 5 → BitVec 64}
    {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    {Q : State → Prop} {i : Instr} (hrun : s0.status = .Running)
    (hf : p.fetchMem m pc = some i)
    (h : Reach cpu p (execInstWithSvc (evalSvc p.svc) i (mkS s0 pc r sp ps m v)) Q)
    (hg : Gate cpu i := by
      first
        | exact Gate.of_has ‹CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu p (mkS s0 pc r sp ps m v) Q :=
  Reach.exec hrun hf hg h

/-- Code loaded before stays loaded after any run. -/
theorem codeLoaded_steps {p : Program} {s s' : State} (h : Steps p s s') (hL : p.CodeLoaded s.mem) :
    p.CodeLoaded s'.mem := Arm64Facts.steps_codeLoaded_v2 h hL

theorem pc_add (b : BitVec 64) (k j : Nat) :
    b + BitVec.ofNat 64 k + BitVec.ofNat 64 j = b + BitVec.ofNat 64 (k + j) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-! ## Loops -/

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllPlainF.Fw.Program
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # The placed program: environment, hooks, and instruction fetch through code slices

`P pl ex` is `opensslDebianAesGcmAllLib.program pl ex`. No hook has its entry point inside the text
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

namespace AesGcmAllFw

open Arm64 Arm64.Obj AesGcmDebianAll

theorem lib_text : opensslDebianAesGcmAllLib.text = opensslDebianAesGcmAllText := by
  unfold opensslDebianAesGcmAllLib; rfl

theorem text_code : opensslDebianAesGcmAllText.code = opensslDebianAesGcmAllPlacedCode := by
  unfold opensslDebianAesGcmAllText; rfl

theorem code_length : opensslDebianAesGcmAllPlacedCode.length = 79792 := by decide +kernel

theorem text_length : opensslDebianAesGcmAllLib.text.code.length = 79792 := by
  rw [lib_text, text_code, code_length]

theorem text_align : opensslDebianAesGcmAllText.align = 32 := by unfold opensslDebianAesGcmAllText; rfl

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
    (opensslDebianAesGcmAllLib.text.patched pl).length = 79792 := by
  rw [patched_length_gen, text_length]

theorem prog_code (pl : Placement) (ex : String → Option (State → State)) :
    (P pl ex).code = opensslDebianAesGcmAllLib.text.patched pl := by
  rw [P, PlacedLib.program]

theorem prog_base (pl : Placement) (ex : String → Option (State → State)) :
    (P pl ex).base = pl.base := by
  rw [P, PlacedLib.program]

/-! ## The environment -/

theorem textPlaceable {pl : Placement} (hP : opensslDebianAesGcmAllLib.Placeable pl) :
    opensslDebianAesGcmAllText.Placeable pl := lib_text ▸ hP.text

theorem base_mod4 {pl : Placement} (hP : opensslDebianAesGcmAllLib.Placeable pl) :
    pl.base.toNat % 4 = 0 := by
  have := (textPlaceable hP).base_aligned
  rw [text_align] at this; omega

theorem base_nowrap {pl : Placement} (hP : opensslDebianAesGcmAllLib.Placeable pl) :
    pl.base.toNat + 79792 ≤ 2 ^ 64 := by
  have := (textPlaceable hP).no_wrap
  rwa [text_code, code_length] at this

/-! ## Hooks -/

theorem stub_far {pl : Placement} (hP : opensslDebianAesGcmAllLib.Placeable pl) (e : String)
    (he : e ∈ opensslDebianAesGcmAllText.externs) : 79792 ≤ (pl.ρ e - pl.base).toNat := by
  have := ((textPlaceable hP).externs_ok e he).2
  rwa [text_code, code_length] at this

theorem prog_externAt (pl : Placement) (ex : String → Option (State → State)) (a : BitVec 64) :
    (P pl ex).externAt? a =
      ((opensslDebianAesGcmAllText.externs.map fun e' => (e', (pl.ρ e' - pl.base).toNat)).findSome?
        (fun (n, o) => if o == (a - pl.base).toNat then ex n else none)).or
      (opensslDebianAesGcmAllText.symbols.findSome?
        (fun (n, o) => if o == (a - pl.base).toNat then (none : Option (State → State)) else none)) := by
  simp only [Program.externAt?, Program.hookAtOff?, P, PlacedLib.program, lib_text]

theorem findSome_none {α β : Type} (L : List α) (f : α → Option β) (h : ∀ x ∈ L, f x = none) :
    L.findSome? f = none := by
  rw [List.findSome?_eq_none_iff]; exact h

/-- No hook has its entry point inside the text block. -/
theorem hook_none_in {pl : Placement} (hP : opensslDebianAesGcmAllLib.Placeable pl)
    (ex : String → Option (State → State)) {off : Nat} (hoff : off < 79792) :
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
    (hal : off % 4 = 0) (hlen : off + 4 ≤ 79792) (hk : k < 4) :
    m.read8 (pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) =
      (opensslDebianAesGcmAllLib.text.patchedWord pl off).extractLsb' (8 * k) 8 ∧
    m.perm (pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) = some Perm.rx := by
  have hl : (P pl ex).code.length = 79792 := by rw [prog_code]; exact patched_length pl
  have h := codeLoaded_cell hCL (off + k) (by omega)
  have ha : pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k =
      (P pl ex).base + BitVec.ofNat 64 (off + k) := by
    rw [prog_base, pc_add]
  rw [ha]
  refine ⟨?_, h.2⟩
  rw [h.1]
  have ht := take4_drop_patched (blk := opensslDebianAesGcmAllLib.text) (pl := pl) hal
    (by rw [text_length]; exact hlen)
  have e1 : (P pl ex).code[off + k]'(by omega) =
      (((opensslDebianAesGcmAllLib.text.patched pl).drop off).take 4)[k]'(by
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
    (hP : opensslDebianAesGcmAllLib.Placeable pl)
    (hCL : (P pl ex).CodeLoaded m) {off : Nat} (hal : off % 4 = 0) (hlen : off + 4 ≤ 79792) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      decode (opensslDebianAesGcmAllText.patchedWord pl off) := by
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
  simp only [Program.fetchMem, hook_none_in hP ex (show off < 79792 by omega), Option.isSome_none,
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
    (h : opensslDebianAesGcmAllText.relocAt? off = none) :
    opensslDebianAesGcmAllText.patchedWord pl off = opensslDebianAesGcmAllText.wordAt off := by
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
    (hi : i < W.length) : opensslDebianAesGcmAllText.wordAt (F + 4 * i) = W[i] := by
  unfold CodeBlock.wordAt
  rw [text_code]
  exact wordOfBytesLE_flatMap W i hi _ F S

/-- Fetch of the unrelocated instruction `i` of a slice, at offset `off = F + 4 i`. -/
theorem fetch_slice {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m)
    {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (i off : Nat) {w : BitVec 32} {ins : Instr}
    (hw : W[i]? = some w) (hoff : off = F + 4 * i ∧ off % 4 = 0 ∧ off + 4 ≤ 79792)
    (hr : opensslDebianAesGcmAllText.relocAt? off = none) (hd : decode w = some ins) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some ins := by
  obtain ⟨hi, hw'⟩ := List.getElem?_eq_some_iff.mp hw
  rw [fetch_word hP hCL hoff.2.1 hoff.2.2, patchedWord_plain pl hr, hoff.1,
    wordAt_of_slice S i hi, hw', hd]

/-- No relocation lies in `[F, F + len)`: then `relocAt?` is `none` there. -/
theorem relocAt_none_of_range {F len off : Nat}
    (h : (opensslDebianAesGcmAllText.relocs.all fun r => decide (r.off < F ∨ F + len ≤ r.off)) = true)
    (h1 : F ≤ off) (h2 : off < F + len) : opensslDebianAesGcmAllText.relocAt? off = none := by
  unfold CodeBlock.relocAt?
  rw [List.find?_eq_none]
  intro r hr
  have := of_decide_eq_true (List.all_eq_true.mp h r hr)
  simp only [beq_iff_eq]; omega

/-! ## Function addresses -/

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllPlainF.Fw.Int
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # One lemma per integer instruction shape, on abstract states `mkS` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllFw

open Arm64 Arm64.Obj

theorem awc_false_fst (x y : BitVec 64) : (AddWithCarry64 x y false).1 = x + y := by
  apply BitVec.eq_of_toNat_eq
  simp [AddWithCarry64, BitVec.toNat_setWidth]
  omega

theorem awc_sub (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).1 = x - y := by
  simp only [AddWithCarry64, if_true]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have hx := x.isLt; have hy := y.isLt
  omega

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_mov (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W64 .ORR (.gpr d) .xzr (.gpr n) .LSL 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n)) sp ps m v := by
  simp [execInstWithSvc, execLogicalShift, evalLogical, State.readReg, State.writeReg, shiftVal,
    shift64, hd, hn]

theorem ex_add_gpr_sp (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .ADD (.gpr d) .sp imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (sp + imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_false_fst, hd]

theorem ex_add_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n + imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_false_fst, hd, hn]

theorem ex_sub_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUB (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n - imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_sub, hd, hn]

theorem ex_cmp_imm (n : BitVec 5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUBS .xzr (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp (AddWithCarry64 (r n) (~~~(imm.zeroExtend 64)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, hn]

theorem ex_and_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (mask : BitVec 64) :
    execInstWithSvc svc (.logicalImm .W64 .AND (.gpr d) (.gpr n) mask) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n &&& mask)) sp ps m v := by
  simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, hd, hn]

theorem ex_add_shift (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    (sh : ShiftType) (amt : Nat) :
    execInstWithSvc svc (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr k) sh amt)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n + shift64 (r k) sh amt)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, awc_false_fst, hd, hn,
    hk]

theorem ex_bitfield (op : BitfieldOp) (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5)
    (immr imms : Nat) :
    execInstWithSvc svc (.bitfield .W64 op (.gpr d) (.gpr n) immr imms) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (evalBitfield .W64 op (r d) (r n) immr imms)) sp ps m v := by
  simp [execInstWithSvc, State.readReg, State.writeReg, hd, hn]

theorem ex_bcond (c : CondCode) (off : BitVec 64) :
    execInstWithSvc svc (.bCond c off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if ConditionHolds c ps then pc + off else pc + 4#64) r sp ps m v := by
  by_cases h : ConditionHolds c ps <;> simp [execInstWithSvc, h]

theorem ex_sub_shift0 (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .SUB (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n - r k)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64, awc_sub,
    hd, hn, hk]

theorem ex_add_shift0 (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n + r k)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64,
    awc_false_fst, hd, hn, hk]

theorem ex_cmp_reg (n k : BitVec 5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp (AddWithCarry64 (r n) (~~~(r k)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64, hn, hk]

theorem ex_csel (c : CondCode) (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5)
    (hk : k ≠ 31#5) :
    execInstWithSvc svc (.condSelect .W64 .CSEL (.gpr d) (.gpr n) (.gpr k) c)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (if ConditionHolds c ps = true then r n else r k)) sp ps m v := by
  by_cases h : ConditionHolds c ps = true <;>
    simp [execInstWithSvc, State.readReg, State.writeReg, hd, hn, hk, h]

end exec

/-! ## Flags of `cmp` -/

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllPlainF.Fw.Vec
attribute [-simp] _root_.AesGcmPlain.shlS_vregs _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # One lemma per vector instruction shape, on abstract states `mkS`

Vector results are stated through `lo`, `hi` (the 64-bit halves), `pm` (the 64 × 64 carry-less
product) and `rev64`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllFw

open Arm64 Arm64.Obj

theorem lo_append (a b : BitVec 64) : lo (a ++ b) = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [lo, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi']

theorem hi_append (a b : BitVec 64) : hi (a ++ b) = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [hi, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi']

theorem hi_lo_self (y : BitVec 128) : hi y ++ lo y = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [lo, hi, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h : i < 64
  · simp [h]
  · simp [h, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega]

theorem trunc64_eq_lo (v : BitVec 128) : v.truncate 64 = lo v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [lo, hi]

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllPlainF.Run
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # A block executor

`eff i s` is the effect of the instruction `i` when its memory accesses are permitted (`Ok i s`).
`chain` runs a list of instructions by evaluation. -/

set_option autoImplicit false

namespace AesGcmPlain

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

theorem gate_of_ok {cpu : V2.Cpu} (hcpu : CpuHas kbits cpu) {is : List Instr}
    (h : gateOk is = true) : ∀ i ∈ is, Gate cpu i := by
  intro i hi
  simp only [gateOk, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h i hi
  refine Gate.of_has hcpu (fun b hb => ?_) (fun rt hrt => ?_)
  · simpa using h1 b hb
  · subst hrt; simp [noMidr] at h2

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

theorem good_ldpx (a b : Reg) (addr : AddrMode) : Good (.ldp .W64 false a b addr) := by
  intro svc s ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩
  · simp [execInstWithSvc, eff, h1, h2, h3, wbk, Memory.readSized, State.writeReg] <;> rfl
  · simp only [eff, State.advancePC, writeReg64_status, wbk_status]
  · simp only [eff, State.advancePC, writeReg64_pc, wbk_pc]

theorem good_stpx (a b : Reg) (addr : AddrMode) : Good (.stp .W64 a b addr) := by
  intro svc s ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩
  · simp [execInstWithSvc, eff, h1, h2, h3, wbk, Memory.writeSized] <;> rfl
  · show (wbk (s.setMem _) _).status = _; rw [wbk_status]; rfl
  · show (wbk (s.setMem _) _).pc + 4#64 = _; rw [wbk_pc]; rfl

theorem good_strw (t : Reg) (addr : AddrMode) : Good (.str .W32 t addr) := by
  intro svc s ⟨h1, h2⟩
  refine ⟨?_, ?_, ?_⟩
  · simp [execInstWithSvc, eff, h1, h2, wbk] <;> rfl
  · show (wbk (s.setMem _) _).status = _; rw [wbk_status]; rfl
  · show (wbk (s.setMem _) _).pc + 4#64 = _; rw [wbk_pc]; rfl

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
    (hP : opensslDebianAesGcmAllLib.Placeable pl) {F : Nat} {W : List (BitVec 32)} (S : Slice F W)
    {is : List Instr} (hd : W.map decode = is.map some) (hF : F % 4 = 0)
    (hlen : F + 4 * W.length ≤ 79792)
    (hrel : (opensslDebianAesGcmAllText.relocs.all fun r =>
      decide (r.off < F ∨ F + 4 * W.length ≤ r.off)) = true) :
    ∀ (m : Memory) (k : Nat) (h : k < is.length), (P pl ex).CodeLoaded m →
      (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 F + BitVec.ofNat 64 (4 * k)) = some is[k] := by
  intro m k hk hCL
  have hl : W.length = is.length := by simpa using congrArg List.length hd
  have hkW : k < W.length := by omega
  have hdk : decode W[k] = some is[k] := by
    have := congrArg (fun l => l[k]?) hd
    simpa [List.getElem?_map, hkW, hk] using this
  have hb : F + 4 * k + 4 ≤ 79792 := by omega
  have h1 : F ≤ F + 4 * k := by omega
  have h2 : F + 4 * k < F + 4 * W.length := by omega
  have hn : opensslDebianAesGcmAllText.relocAt? (F + 4 * k) = none :=
    relocAt_none_of_range (len := 4 * W.length) hrel h1 h2
  rw [pc_add]
  exact fetch_slice hP hCL S k (F + 4 * k) (List.getElem?_eq_getElem hkW) ⟨rfl, by omega, hb⟩ hn hdk


/-! ## Permissions survive stores -/

theorem Mono.refl (m : Memory) : Mono m m := fun _ _ => ⟨id, id⟩

theorem Mono.trans {a b c : Memory} (h : Mono a b) (h' : Mono b c) : Mono a c :=
  fun x n => ⟨fun r => (h' x n).1 ((h x n).1 r), fun w => (h' x n).2 ((h x n).2 w)⟩

theorem mono_write8 (m : Memory) (x : BitVec 64) (v : BitVec 8) : Mono m (m.write8 x v) := by
  have hp : ∀ (f : Option Perm → Bool) (n : Nat) (a : BitVec 64),
      (m.write8 x v).allPerm f a n = m.allPerm f a n := by
    intro f n
    induction n with
    | zero => intro a; rfl
    | succ n ih => intro a; simp only [Memory.allPerm, Memory.perm_write8', ih]
  have hz : ∀ (n : Nat) (a : BitVec 64), m.allNoLazyFree a n = true →
      (m.write8 x v).allNoLazyFree a n = true := by
    intro n
    induction n with
    | zero => intro a _; rfl
    | succ n ih =>
      intro a h
      simp only [Memory.allNoLazyFree, Bool.and_eq_true] at h ⊢
      refine ⟨?_, ih _ h.2⟩
      by_cases hx : a = x
      · subst hx; rw [Memory.isLazyFree_write8_same']; rfl
      · rw [Memory.isLazyFree_write8_ne' _ _ hx]; exact h.1
  intro a n
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp only [Memory.canRead, Bool.and_eq_true] at h ⊢
    exact ⟨by rw [hp]; exact h.1, hz _ _ h.2⟩
  · simpa only [Memory.canWrite, hp] using h

theorem mono_write64 (m : Memory) (x : BitVec 64) (v : BitVec 64) : Mono m (m.write64 x v) := by
  unfold Memory.write64
  repeat' first
    | exact Mono.refl _
    | refine Mono.trans ?_ (mono_write8 _ _ _)

theorem mono_write128 (m : Memory) (x : BitVec 64) (v : BitVec 128) : Mono m (m.write128 x v) :=
  Mono.trans (mono_write64 m x _) (mono_write64 _ _ _)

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
  rw [AesGcmAllFw.readGpr_eq s n hn31, r.regs n hn, BitVec.add_assoc, BitVec.ofNat_add,
    BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rfl

theorem readGpr_base {B : List (BitVec 5)} {s0 s : State} {d : BitVec 5 → Nat} (r : Rel B s0 d s)
    {n : BitVec 5} (hn : n ∈ B) (hn31 : n ≠ 31#5) :
    s.readReg64 (.gpr n) = baseVal s0 (some n) + BitVec.ofNat 64 (d n) := by
  rw [AesGcmAllFw.readGpr_eq s n hn31, r.regs n hn]; rfl

/-- Writing a base register `n` with its old value plus `inc`. -/
theorem rel_write {B : List (BitVec 5)} {s0 s : State} {d : BitVec 5 → Nat} (r : Rel B s0 d s)
    {n : BitVec 5} (hn : n ∈ B) (hn31 : n ≠ 31#5) (inc : BitVec 64) :
    Rel B s0 (upd d n (d n + inc.toNat)) (s.writeReg64 (.gpr n) (s.readReg64 (.gpr n) + inc)) := by
  have e : s.writeReg64 (.gpr n) (s.readReg64 (.gpr n) + inc) =
      { s with regs := ⟨upd s.regs.regs n (s.readReg64 (.gpr n) + inc)⟩ } := by
    have := AesGcmAllFw.mkS_writeGpr s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs n
      (s.readReg64 (.gpr n) + inc)
    rw [AesGcmAllFw.mkS_self, if_neg hn31] at this
    exact this
  rw [e]
  refine ⟨fun k hk => ?_, r.sp, r.al, r.mono⟩
  show upd s.regs.regs n _ k = s0.regs.regs k + BitVec.ofNat 64 (upd d n _ k)
  by_cases h : k = n
  · subst h
    simp only [upd_same]
    rw [AesGcmAllFw.readGpr_eq s k hn31, r.regs k hk, BitVec.add_assoc, BitVec.ofNat_add,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [upd_ne _ _ h, upd_ne _ _ h]; exact r.regs k hk

/-- Changing only vector registers, `pc` and memory (monotonically). -/
theorem rel_of {B : List (BitVec 5)} {s0 s s' : State} {d : BitVec 5 → Nat} (r : Rel B s0 d s)
    (hr : s'.regs = s.regs) (hs : s'.sp = s.sp) (hm : Mono s.mem s'.mem) : Rel B s0 d s' := by
  refine ⟨fun n hn => by rw [hr]; exact r.regs n hn, hs.trans r.sp, ?_, r.mono.trans hm⟩
  have := r.al; unfold State.spAligned at this ⊢; rw [hs]; exact this

theorem perm_rd {s0 s : State} {B : List (BitVec 5)} {d : BitVec 5 → Nat} (r : Rel B s0 d s)
    {a : BitVec 64} {b : Option (BitVec 5)} {o len : Nat} (h : Perm0 s0 ⟨b, o, len, false⟩)
    (e : a = baseVal s0 b + BitVec.ofNat 64 o) : s.mem.canRead a len = true := by
  subst e; exact (r.mono _ _).1 h

theorem perm_wr {s0 s : State} {B : List (BitVec 5)} {d : BitVec 5 → Nat} (r : Rel B s0 d s)
    {a : BitVec 64} {b : Option (BitVec 5)} {o len : Nat} (h : Perm0 s0 ⟨b, o, len, true⟩)
    (e : a = baseVal s0 b + BitVec.ofNat 64 o) : s.mem.canWrite a len = true := by
  subst e; exact (r.mono _ _).2 h

theorem one_st1_post {B : List (BitVec 5)} {d : BitVec 5 → Nat} (sz : BitVec 2) (vt n : BitVec 5)
    (hn : n ∈ B) (h31 : n ≠ 31#5) :
    One B (.simdLdSt1Multi false true sz 1 (.gpr n) true 31#5 vt) d (upd d n (d n + (16#64).toNat))
      [⟨some n, d n, 16, true⟩] := by
  intro s0 s r hp
  refine ⟨⟨rfl, perm_wr r (hp _ (List.mem_singleton_self _)) (readGpr_base r hn h31)⟩, ?_⟩
  have r1 : Rel B s0 d (s.setMem (s.mem.write128 (s.readReg64 (.gpr n)) (s.readVReg128 vt))) :=
    rel_of r rfl rfl (mono_write128 _ _ _)
  exact rel_of (rel_write r1 hn h31 16#64) rfl rfl (Mono.refl _)

theorem Rd.perm {s : State} {b : Option (BitVec 5)} {o len n : Nat} (h : Rd s.mem (baseVal s b) n)
    (hl : o + len ≤ n) : Perm0 s ⟨b, o, len, false⟩ := h o len hl

theorem Wr.perm {s : State} {b : Option (BitVec 5)} {o len n : Nat} (h : Wr s.mem (baseVal s b) n)
    (hl : o + len ≤ n) : Perm0 s ⟨b, o, len, true⟩ := h o len hl

theorem rel_self (B : List (BitVec 5)) (s : State) (h : s.spAligned = true) :
    Rel B s (fun _ => 0) s :=
  ⟨fun _ _ => by simp, rfl, h, Mono.refl _⟩

/-! ## The plain kernels' extra shapes -/

/-- Writing a general register outside `B`. -/
theorem rel_wgpr {B : List (BitVec 5)} {s0 s : State} {d : BitVec 5 → Nat} (r : Rel B s0 d s)
    {a : BitVec 5} (ha : a ∉ B) (x : BitVec 64) : Rel B s0 d (s.writeReg64 (.gpr a) x) := by
  refine ⟨fun n hn => ?_, r.sp, r.al, r.mono⟩
  have hne : n ≠ a := fun e => ha (e ▸ hn)
  by_cases h : a = 31#5
  · subst h; simp only [State.writeReg64, beq_self_eq_true, if_true]; exact r.regs n hn
  · simp only [State.writeReg64, beq_iff_eq, h, if_false, RegFile.write, hne]
    exact r.regs n hn

theorem one_ldpx_off {B : List (BitVec 5)} {d : BitVec 5 → Nat} (a b n : BitVec 5) (off : BitVec 64)
    (hn : n ∈ B) (h31 : n ≠ 31#5) (ha : a ∉ B) (hb : b ∉ B) :
    One B (.ldp .W64 false (.gpr a) (.gpr b) (.Offset (.gpr n) off)) d d
      [⟨some n, d n + off.toNat, 8, false⟩, ⟨some n, d n + off.toNat + 8, 8, false⟩] := by
  intro s0 s r hp
  refine ⟨⟨rfl, perm_rd r (hp _ (List.mem_cons_self ..)) (addr_off r hn h31 off),
    perm_rd r (hp _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))) ?_⟩, ?_⟩
  · show s.readReg64 (.gpr n) + off + 8#64 = _
    rw [addr_off r hn h31 off, BitVec.add_assoc, BitVec.ofNat_add (d n + off.toNat) 8]
  · exact rel_of (rel_wgpr (rel_wgpr r ha _) hb _) rfl rfl (Mono.refl _)

/-- `add xn, xn, #imm` on a base register: like a post-increment. -/
theorem one_addimm_base {B : List (BitVec 5)} {d : BitVec 5 → Nat} (n : BitVec 5) (imm : BitVec 12)
    (hn : n ∈ B) (h31 : n ≠ 31#5) :
    One B (.addSubImm .W64 .ADD (.gpr n) (.gpr n) imm false) d
      (upd d n (d n + (imm.zeroExtend 64).toNat)) [] := by
  intro s0 s r _
  refine ⟨trivial, ?_⟩
  have e : eff (.addSubImm .W64 .ADD (.gpr n) (.gpr n) imm false) s =
      (s.writeReg64 (.gpr n) (s.readReg64 (.gpr n) + imm.zeroExtend 64)).advancePC := by
    rw [show eff (.addSubImm .W64 .ADD (.gpr n) (.gpr n) imm false) s =
      execInstWithSvc id (.addSubImm .W64 .ADD (.gpr n) (.gpr n) imm false) s from rfl]
    rw [← AesGcmAllFw.mkS_self s, AesGcmAllFw.ex_add_imm n n h31 h31 imm]
    rw [AesGcmAllFw.mkS_writeGpr, if_neg h31, AesGcmAllFw.mkS_readGpr, if_neg h31]
    rfl
  rw [e]
  exact rel_of (rel_write r hn h31 _) rfl rfl (Mono.refl _)

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainF.Run2
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # Running segments up to a continuation, and the branches -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmPlain

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

/-- `reach_chain`, handing the continuation the status, `pc` and the loaded code. -/
theorem reach_chain' {cpu : V2.Cpu} {p : Program} {Q : State → Prop} :
    ∀ (is : List Instr) (s : State), (∀ i ∈ is, Good i) → (∀ i ∈ is, Gate cpu i) →
      s.status = .Running →
      p.CodeLoaded s.mem →
      (∀ (m : Memory) (k : Nat) (h : k < is.length), p.CodeLoaded m →
        p.fetchMem m (s.pc + BitVec.ofNat 64 (4 * k)) = some is[k]) →
      chain (fun s' => s'.status = .Running → s'.pc = s.pc + BitVec.ofNat 64 (4 * is.length) →
        p.CodeLoaded s'.mem → Reach cpu p s' Q) is s → Reach cpu p s Q
  | [], s, _, _, hrun, hCL, _, hc => hc hrun (by simp) hCL
  | i :: is, s, hg, hgt, hrun, hCL, hf, hc => by
    obtain ⟨hok, hc⟩ := hc
    obtain ⟨he, hst, hpc⟩ := hg i (List.mem_cons_self ..) (evalSvc p.svc) s hok
    have h0 : p.fetchMem s.mem s.pc = some i := by
      have := hf s.mem 0 (by simp) hCL
      simpa using this
    have hstep : Step p s (eff i s) := he ▸ Step.exec hrun h0
    have hCL' : p.CodeLoaded (eff i s).mem :=
      codeLoaded_steps (Steps.step hstep (Steps.refl _)) hCL
    refine Reach.exec hrun h0 (hgt i (List.mem_cons_self ..)) ?_
    rw [he]
    have e : ∀ k, s.pc + 4#64 + BitVec.ofNat 64 (4 * k) = s.pc + BitVec.ofNat 64 (4 * (k + 1)) := by
      intro k
      rw [BitVec.add_assoc, show 4 * (k + 1) = 4 + 4 * k by omega, BitVec.ofNat_add]
    refine reach_chain' is (eff i s) (fun j hj => hg j (List.mem_cons_of_mem _ hj))
      (fun j hj => hgt j (List.mem_cons_of_mem _ hj))
      (by rw [hst]; exact hrun) hCL' (fun m k hk hm => ?_) ?_
    · have := hf m (k + 1) (by simpa using hk) hm
      rw [hpc, e]
      simpa using this
    · rw [hpc, e]
      exact hc

/-- Run the block at offset `F` and continue. -/
theorem reach_block' {cpu : V2.Cpu} (hcpu : CpuHas kbits cpu) {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) {F : Nat} {W : List (BitVec 32)} (S : Slice F W)
    {is : List Instr} (hd : W.map decode = is.map some) (hg : ∀ i ∈ is, Good i) (hF : F % 4 = 0)
    (hlen : F + 4 * W.length ≤ 79792)
    (hrel : (opensslDebianAesGcmAllText.relocs.all fun r =>
      decide (r.off < F ∨ F + 4 * W.length ≤ r.off)) = true)
    {s : State} {Q : State → Prop} (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 F)
    (hc : chain (fun s' => s'.status = .Running →
      s'.pc = pl.base + BitVec.ofNat 64 (F + 4 * is.length) →
      (P pl ex).CodeLoaded s'.mem → Reach cpu (P pl ex) s' Q) is s)
    (hgk : gateOk is = true := by decide +kernel) : Reach cpu (P pl ex) s Q := by
  refine reach_chain' is s hg (gate_of_ok hcpu hgk) hrun hCL
    (fun m k h hm => hpc ▸ fetch_block hP S hd hF hlen hrel m k h hm) ?_
  have e : s.pc + BitVec.ofNat 64 (4 * is.length) =
      pl.base + BitVec.ofNat 64 (F + 4 * is.length) := by rw [hpc, pc_add]
  rw [e]
  exact hc

/-- One instruction fetched from the text at offset `F`. -/
theorem fetch1 {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) {F : Nat} {w : BitVec 32} (S : Slice F [w])
    {i : Instr} (hd : decode w = some i) (hF : F % 4 = 0) (hlen : F + 4 ≤ 79792)
    (hrel : (opensslDebianAesGcmAllText.relocs.all fun r =>
      decide (r.off < F ∨ F + 4 ≤ r.off)) = true) {m : Memory} (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 F) = some i := by
  have := fetch_block (ex := ex) hP S (is := [i]) (by simp [hd]) hF hlen hrel m 0 (by simp) hCL
  simpa using this

/-- A conditional branch. -/
theorem reach_bcond {cpu : V2.Cpu} {p : Program} {s : State} {Q : State → Prop} {c : CondCode} {off : BitVec 64}
    (hrun : s.status = .Running) (f : p.fetchMem s.mem s.pc = some (.bCond c off))
    (k : Reach cpu p { s with pc := if ConditionHolds c s.pstate then s.pc + off else s.pc + 4#64 } Q) :
    Reach cpu p s Q := by
  rw [← mkS_self s]
  refine Reach.mk hrun f ?_
  rw [ex_bcond]
  exact k

/-! ## The signed conditions after `cmp a, b` -/

theorem cond_ge (a b : BitVec 64) :
    ConditionHolds .GE (AddWithCarry64 a (~~~b) true).2 = decide (b.toInt ≤ a.toInt) := by
  have h : (AddWithCarry64 a (~~~b) true).2.n = (a - b).msb := by
    show (AddWithCarry64 a (~~~b) true).1.msb = _
    rw [awc_sub]
  have hv : (AddWithCarry64 a (~~~b) true).2.v =
      ((1#65 + ((~~~b).signExtend 65 + a.signExtend 65)).msb != (a - b).msb) := by
    show (_ != (AddWithCarry64 a (~~~b) true).1.msb) = _
    rw [awc_sub]; rfl
  have hs : (1#65 + ((~~~b).signExtend 65 + a.signExtend 65)) =
      a.signExtend 65 - b.signExtend 65 := by
    rw [BitVec.signExtend_not (by omega : 0 < 64), BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
    ac_rfl
  have hw : (a.signExtend 65 - b.signExtend 65).toInt = a.toInt - b.toInt := by
    have ha := BitVec.le_toInt a; have ha' := BitVec.toInt_lt (x := a)
    have hb := BitVec.le_toInt b; have hb' := BitVec.toInt_lt (x := b)
    rw [BitVec.toInt_sub, BitVec.toInt_signExtend_of_le (by omega),
      BitVec.toInt_signExtend_of_le (by omega)]
    apply Int.bmod_eq_of_le <;> omega
  show ((AddWithCarry64 a (~~~b) true).2.n == (AddWithCarry64 a (~~~b) true).2.v) = _
  rw [h, hv, hs]
  have m65 : (a.signExtend 65 - b.signExtend 65).msb = decide (a.toInt - b.toInt < 0) := by
    rw [BitVec.msb_eq_toInt, hw]
  have m64 : (a - b).msb = decide ((a - b).toInt < 0) := BitVec.msb_eq_toInt
  rw [m65, m64, BitVec.toInt_sub]
  have ha := BitVec.le_toInt a; have ha' := BitVec.toInt_lt (x := a)
  have hb := BitVec.le_toInt b; have hb' := BitVec.toInt_lt (x := b)
  have key : (decide ((a.toInt - b.toInt).bmod (2 ^ 64) < 0) ==
      (decide (a.toInt - b.toInt < 0) != decide ((a.toInt - b.toInt).bmod (2 ^ 64) < 0))) =
      !(decide (a.toInt - b.toInt < 0)) := by
    cases decide ((a.toInt - b.toInt).bmod (2 ^ 64) < 0) <;>
      cases decide (a.toInt - b.toInt < 0) <;> rfl
  rw [key, ← decide_not, decide_eq_decide]
  omega

theorem cond_lt (a b : BitVec 64) :
    ConditionHolds .LT (AddWithCarry64 a (~~~b) true).2 = decide (a.toInt < b.toInt) := by
  have e : ∀ ps : PState, ConditionHolds .LT ps = !(ConditionHolds .GE ps) := fun _ => rfl
  rw [e, cond_ge, ← decide_not, decide_eq_decide]
  omega

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainF.E256.Branches
/-! Generated by `proofs/plain_tools/branches.py`: the branches of `aes_gcm_enc_256_kernel`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmPlain.E256
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll AesGcmPlain

theorem sl_6cc : Slice 27804 [1426056747#32] := by unfold Slice; decide +kernel
theorem br_6cc {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 27804)
    (a b : BitVec 64) (hf : s.pstate = (AddWithCarry64 a (~~~b) true).2)
    (k : Reach cpu (P pl ex)
      { s with pc := pl.base + BitVec.ofNat 64 (if a.toInt < b.toInt then 26976 else 27808) } Q) :
    Reach cpu (P pl ex) s Q := by
  have f := fetch1 (ex := ex) hP sl_6cc (i := .bCond (Arm64.CondCode.LT) 0xfffffffffffffcc4#64) (by decide +kernel)
    (by omega) (by omega) (by decide +kernel) hCL
  rw [← hpc] at f
  refine reach_bcond hrun f ?_
  have e : (if ConditionHolds .LT s.pstate then s.pc + 0xfffffffffffffcc4#64 else s.pc + 4#64) =
      pl.base + BitVec.ofNat 64 (if a.toInt < b.toInt then 26976 else 27808) := by
    rw [hf, cond_lt, hpc]
    by_cases h : a.toInt < b.toInt
    · simp only [h, decide_true, if_true]
      rw [BitVec.add_assoc, show BitVec.ofNat 64 27804 + 0xfffffffffffffcc4#64 = BitVec.ofNat 64 26976 by decide]
    · simp only [h, decide_false, if_false, Bool.false_eq_true]
      rw [show (4#64) = BitVec.ofNat 64 4 from rfl, pc_add]
  rw [e]
  exact k

end AesGcmPlain.E256
end

section
-- module Solutions.AesGcmDebianAllPlainF.E256.E256L1Chain
/-! Generated by `proofs/plain_tools/gen.py`: segment `E256L1`, function
offsets 0x390 to 0x57c of `aes_gcm_enc_256_kernel` (text offset 26976). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace AesGcmPlain
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

theorem sE256L1 : Slice 26976 wE256L1 := by unfold Slice wE256L1; decide +kernel
theorem dE256L1 : wE256L1.map decode = iE256L1.map some := by decide +kernel
theorem gE256L1 : ∀ i ∈ iE256L1, Good i := by
  unfold iE256L1
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_ldr _ _ _
    | exact good_str _ _ _
    | exact good_ldp _ _ _ _
    | exact good_stp _ _ _ _
    | exact good_multi _ _ _ _ _ _ _ _
    | exact good_ldpx _ _ _
    | exact good_stpx _ _ _
    | exact good_strw _ _
theorem chainE256L1 (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 64)
    (h : ∀ d : BitVec 5 → Nat, Rel [0#5] s d (runI iE256L1 s) → d 0#5 = 0 → Q (runI iE256L1 s)) :
    chain Q iE256L1 s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [0#5] iE256L1 (fun _ => 0) d acc ∧ (d 0#5 = 0) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iE256L1
      exact
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_ldpx_off 0x17#5 0x18#5 0x00#5 0x0000000000000030#64 (by decide) (by decide) (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_ldpx_off 0x15#5 0x16#5 0x00#5 0x0000000000000020#64 (by decide) (by decide) (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_ldpx_off 0x13#5 0x14#5 0x00#5 0x0000000000000010#64 (by decide) (by decide) (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_ldpx_off 0x06#5 0x07#5 0x00#5 0x0000000000000000#64 (by decide) (by decide) (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      Sim.nil _ _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))), ?val, ?perm⟩
    case val => exact rfl
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | exact hI.perm (by decide)
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r hd)

theorem reachE256L1 {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 26976) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 64)
    (h : (runI iE256L1 s).status = .Running →
      (runI iE256L1 s).pc = pl.base + BitVec.ofNat 64 27468 →
      (P pl ex).CodeLoaded (runI iE256L1 s).mem → (runI iE256L1 s).sp = s.sp →
      Mono s.mem (runI iE256L1 s).mem → Reach cpu (P pl ex) (runI iE256L1 s) Q)
    (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  refine reach_block' hcpu hP sE256L1 dE256L1 gE256L1 (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainE256L1 s _ hal hI (fun _ r _ => fun a b c => h a b c r.sp r.mono)

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainF.Ops
/-! # Named vector operations, definitionally what the semantics computes

The register results of a straight-line segment are written with these, so that the chunk lemmas
hold by `rfl`.  The `*_eq` lemmas turn them into `lo`/`hi`/`pm` form. -/

set_option autoImplicit false

namespace AesGcmPlain

open Arm64 AesGcmAllFw

theorem pmull_eq (a b : BitVec 128) : pmull a b = pm (lo a) (lo b) := by
  simp only [pmull, evalPmull, trunc64_eq_lo, pm]; rfl
theorem pmull2_eq (a b : BitVec 128) : pmull2 a b = pm (hi a) (hi b) := by
  simp only [pmull2, evalPmull, pm, hi]; rfl

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainF.Sym
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # The symbolic executor, extended with the integer and lane instructions of the prologue,
the tail and the end of the unroll8 kernels (a copy of `Sym.lean` in namespace `AesGcmPlain.T`). -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 100000

namespace AesGcmPlain

namespace T

open Arm64 AesGcmAllFw

theorem agree_init (s : State) : Agree s s init :=
  ⟨fun _ => by simp [init, E.den], fun _ => by simp [init, A.den], by simp [init, M.den], rfl, rfl⟩

theorem agree_setV {s0 s s' : State} {σ : SSt} (h : Agree s0 s σ) (d : BitVec 5) (e : E)
    (x : BitVec 128) (hx : x = e.den s0) (hv : s'.vregs.regs = upd s.vregs.regs d x)
    (hr : s'.regs = s.regs) (hm : s'.mem = s.mem) (hf : s'.pstate = s.pstate) (hs : s'.sp = s.sp) :
    Agree s0 s' (σ.setV d e) := by
  refine ⟨fun j => ?_, fun n => by rw [hr]; exact h.x n, hm.trans h.m, hf.trans h.f, hs.trans h.sp⟩
  rw [hv]
  show upd s.vregs.regs d x j = (upd σ.v d e j).den s0
  unfold upd
  split
  · exact hx
  · exact h.v j

theorem agree_setX {s0 s s' : State} {σ : SSt} (h : Agree s0 s σ) (d : BitVec 5) (a : A)
    (x : BitVec 64) (hx : x = a.den s0) (hr : s'.regs.regs = upd s.regs.regs d x)
    (hv : s'.vregs = s.vregs) (hm : s'.mem = s.mem) (hf : s'.pstate = s.pstate) (hs : s'.sp = s.sp) :
    Agree s0 s' (σ.setX d a) := by
  refine ⟨fun j => by rw [hv]; exact h.v j, fun n => ?_, hm.trans h.m, hf.trans h.f, hs.trans h.sp⟩
  rw [hr]
  show upd s.regs.regs d x n = (upd σ.x d a n).den s0
  unfold upd
  split
  · exact hx
  · exact h.x n

theorem agree_same {s0 s s' : State} {σ : SSt} (h : Agree s0 s σ) (hv : s'.vregs = s.vregs)
    (hr : s'.regs = s.regs) (hm : s'.mem = s.mem) (hf : s'.pstate = s.pstate) (hs : s'.sp = s.sp) :
    Agree s0 s' σ :=
  ⟨fun j => by rw [hv]; exact h.v j, fun n => by rw [hr]; exact h.x n, hm.trans h.m, hf.trans h.f,
    hs.trans h.sp⟩

theorem agree_write {s0 s : State} {σ : SSt} (h : Agree s0 s σ) (d : BitVec 5) (e : E)
    (x : BitVec 128) (hx : x = e.den s0) : Agree s0 (s.writeVReg128 d x) (σ.setV d e) :=
  agree_setV h d e x hx rfl rfl rfl rfl rfl

theorem writeGpr (s : State) (n : BitVec 5) (hn : n ≠ 31#5) (x : BitVec 64) :
    s.writeReg64 (.gpr n) x = { s with regs := ⟨upd s.regs.regs n x⟩ } := by
  have := AesGcmAllFw.mkS_writeGpr s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs n x
  rw [AesGcmAllFw.mkS_self, if_neg hn] at this
  exact this

theorem agree_writeX {s0 s : State} {σ : SSt} (h : Agree s0 s σ) (n : BitVec 5) (hn : n ≠ 31#5)
    (a : A) (x : BitVec 64) (hx : x = a.den s0) :
    Agree s0 (s.writeReg64 (.gpr n) x) (σ.setX n a) := by
  rw [writeGpr s n hn]; exact agree_setX h n a x hx rfl rfl rfl rfl rfl

/-- An integer instruction that writes one register and moves `pc`. -/
theorem agree_int {s0 s s' : State} {σ : SSt} (h : Agree s0 s σ) (n : BitVec 5) (hn : n ≠ 31#5)
    (a : A) (x : BitVec 64) (hx : x = a.den s0)
    (e : s' = (s.writeReg64 (.gpr n) x).advancePC) : Agree s0 s' (σ.setX n a) := by
  subst e
  exact agree_same (agree_writeX h n hn a x hx) rfl rfl rfl rfl rfl

theorem eff_int (i : Instr) (s : State) (hi : isMem i = false) : eff i s = execInstWithSvc id i s := by
  cases i <;> first | rfl | (simp [isMem] at hi)

theorem eff_mk (i : Instr) (s : State) (hi : isMem i = false) :
    eff i s = execInstWithSvc id i (mkS s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs) := by
  rw [AesGcmAllFw.mkS_self, eff_int i s hi]

theorem mk_int (s : State) (n : BitVec 5) (hn : n ≠ 31#5) (x : BitVec 64) :
    mkS s (s.pc + 4#64) (upd s.regs.regs n x) s.sp s.pstate s.mem s.vregs.regs =
      (s.writeReg64 (.gpr n) x).advancePC := by
  rw [writeGpr s n hn]; rfl

theorem sound1A {i : Instr} {s0 s : State} {σ σ' : SSt} (hs : sstepA i σ = some σ')
    (h : Agree s0 s σ) : Agree s0 (eff i s) σ' := by
  have hx : ∀ n, n ≠ 31#5 → s.readReg64 (.gpr n) = (σ.x n).den s0 := fun n hn => by
    rw [AesGcmAllFw.readGpr_eq s n hn]; exact h.x n
  unfold sstepA at hs
  split at hs
  all_goals (try split at hs)
  all_goals (try split at hs)
  all_goals (first | (cases hs; done) | skip)
  all_goals (simp only [Option.some.injEq] at hs; subst hs)
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · rename_i d n hdn
    subst hdn
    refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, ← h.v]; rfl
  · rename_i n d hn
    have hxn := hx n hn
    have e : eff (.simdInsDup true false 24#5 3#4 n d) s = (s.writeVReg128 d
        (setLane (s.vregs.regs d) 1 (((s.readReg64 (.gpr n)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))).advancePC := by
      simp only [eff]
      simp [execInstWithSvc, State.readVReg128, setLane, Reg.fromZRBits, hn]
      try rfl
    rw [e]
    refine agree_same (agree_write h d _ _ ?_) rfl rfl rfl rfl rfl
    simp only [E.den, ← h.v, ← hxn]
  · rename_i n d hn
    have hxn := hx n hn
    have e : eff (.simdInsDup true false 8#5 3#4 n d) s = (s.writeVReg128 d
        (setLane (s.vregs.regs d) 0 (((s.readReg64 (.gpr n)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))).advancePC := by
      simp only [eff]
      simp [execInstWithSvc, State.readVReg128, setLane, Reg.fromZRBits, hn]
      try rfl
    rw [e]
    refine agree_same (agree_write h d _ _ ?_) rfl rfl rfl rfl rfl
    simp only [E.den, ← h.v, ← hxn]
  · rename_i n d
    have e : eff (.simdInsDup true true 8#5 8#4 n d) s = (s.writeVReg128 d
        (setLane (s.vregs.regs d) 0 (getSimdLane (s.vregs.regs n) 64 1))).advancePC := by
      simp only [eff]
      simp [execInstWithSvc, State.readVReg128, setLane]
      try rfl
    rw [e]
    refine agree_same (agree_write h d _ _ ?_) rfl rfl rfl rfl rfl
    simp only [E.den, ← h.v]
  · rename_i n d
    have e : eff (.simdInsDup true true 24#5 0#4 n d) s = (s.writeVReg128 d
        (setLane (s.vregs.regs d) 1 (getSimdLane (s.vregs.regs n) 64 0))).advancePC := by
      simp only [eff]
      simp [execInstWithSvc, State.readVReg128, setLane]
      try rfl
    rw [e]
    refine agree_same (agree_write h d _ _ ?_) rfl rfl rfl rfl rfl
    simp only [E.den, ← h.v]
  · rename_i t n off hn
    refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, A.den, ← h.m, ← h.x]
    show (s.writeVReg128 t (s.mem.readSimdSized .Q128 (s.readReg64 (.gpr n) + off))).vregs = _
    rw [AesGcmAllFw.readGpr_eq s n hn]; rfl
  · rename_i t n off hn
    refine agree_same (agree_write h _ _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, A.den, ← h.m, ← h.x]
    show (s.writeVReg128 t (s.mem.readSimdSized .D64 (s.readReg64 (.gpr n) + off))).vregs = _
    rw [AesGcmAllFw.readGpr_eq s n hn]
  · rename_i t n off hn
    have h1 := agree_writeX h n hn (.add (σ.x n) off) (s.readReg64 (.gpr n) + off)
      (by rw [hx n hn]; rfl)
    refine agree_same (agree_write h1 t (.q σ.m (σ.x n)) (s.mem.read128 (s.readReg64 (.gpr n)))
      (by rw [hx n hn]; simp only [E.den, ← h.m])) ?_ ?_ ?_ ?_ ?_ <;> rfl
  · rename_i t n off hn
    refine ⟨h.v, h.x, ?_, h.f, h.sp⟩
    show _ = M.den s0 _
    simp only [M.den, A.den, ← h.m, ← h.v, ← hx n hn]; rfl
  · rename_i a c n off hn
    refine agree_same (agree_write (agree_write h a _ _ rfl) c _ _ rfl) ?_ rfl rfl rfl rfl
    simp only [E.den, A.den, ← h.m, ← h.x]
    show ((s.writeVReg128 a (s.mem.readSimdSized .Q128 (s.readReg64 (.gpr n) + off))).writeVReg128 c
      (s.mem.readSimdSized .Q128 (s.readReg64 (.gpr n) + off + 16#64))).vregs = _
    rw [AesGcmAllFw.readGpr_eq s n hn]; rfl
  · rename_i a c n off hn
    have h1 := agree_writeX h n hn (.add (σ.x n) off) (s.readReg64 (.gpr n) + off)
      (by rw [hx n hn]; rfl)
    refine agree_same (agree_write (agree_write h1 a (.q σ.m (σ.x n)) (s.mem.read128 (s.readReg64 (.gpr n)))
      (by rw [hx n hn]; simp only [E.den, ← h.m])) c (.q σ.m (.add (σ.x n) 16#64))
      (s.mem.read128 (s.readReg64 (.gpr n) + 16#64))
      (by rw [hx n hn]; simp only [E.den, A.den, ← h.m])) ?_ ?_ ?_ ?_ ?_ <;> rfl
  · rename_i a c n off hn
    have h0 : Agree s0 (s.setMem ((s.mem.write128 (s.readReg64 (.gpr n)) (s.vregs.regs a)).write128
        (s.readReg64 (.gpr n) + 16#64) (s.vregs.regs c)))
        { σ with m := .w128 (.w128 σ.m (σ.x n) (σ.v a)) (.add (σ.x n) 16#64) (σ.v c) } := by
      refine ⟨h.v, h.x, ?_, h.f, h.sp⟩
      show _ = M.den s0 _
      simp only [M.den, A.den, ← h.m, ← h.v, ← hx n hn]; rfl
    have h1 := agree_writeX h0 n hn (.add (σ.x n) off) (s.readReg64 (.gpr n) + off)
      (by rw [hx n hn]; rfl)
    refine agree_same h1 ?_ ?_ ?_ ?_ ?_ <;> rfl
  · rename_i _ n _ t hn
    refine agree_same (agree_write h t (.q σ.m (σ.x n)) (s.mem.read128 (s.readReg64 (.gpr n)))
      (by rw [hx n hn]; simp only [E.den, ← h.m])) ?_ ?_ ?_ ?_ ?_ <;> rfl
  · rename_i _ n _ t hn
    refine ⟨h.v, h.x, ?_, h.f, h.sp⟩
    show _ = M.den s0 _
    simp only [M.den, ← h.m, ← h.v, ← hx n hn]; rfl
  · rename_i _ n t hn
    have h0 : Agree s0 (s.setMem (s.mem.write128 (s.readReg64 (.gpr n)) (s.vregs.regs t)))
        { σ with m := .w128 σ.m (σ.x n) (σ.v t) } := by
      refine ⟨h.v, h.x, ?_, h.f, h.sp⟩
      show _ = M.den s0 _
      simp only [M.den, ← h.m, ← h.v, ← hx n hn]; rfl
    have h1 := agree_writeX h0 n hn (.add (σ.x n) 16#64) (s.readReg64 (.gpr n) + 16#64)
      (by rw [hx n hn]; rfl)
    refine agree_same h1 ?_ ?_ ?_ ?_ ?_ <;> rfl
  · rename_i n k hnk
    have hn : n ≠ 31#5 := fun e => hnk (Or.inl e)
    have hk : k ≠ 31#5 := fun e => hnk (Or.inr e)
    rw [eff_mk _ _ rfl, AesGcmAllFw.ex_cmp_reg n k hn hk]
    refine ⟨h.v, h.x, h.m, ?_, h.sp⟩
    show _ = (AddWithCarry64 ((σ.x n).den s0) (~~~((σ.x k).den s0)) true).2
    rw [← h.x, ← h.x]; rfl
  · rename_i d n k hg
    simp only [not_or] at hg
    obtain ⟨hd, hn, hk⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n + s.regs.regs k) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, AesGcmAllFw.ex_add_shift0 d n k hd hn hk]; exact mk_int s d hd _
  · rename_i d n k hg
    simp only [not_or] at hg
    obtain ⟨hd, hn, hk⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n + (s.regs.regs k >>> 3)) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, AesGcmAllFw.ex_add_shift d n k hd hn hk]; exact mk_int s d hd _

theorem sound1B {i : Instr} {s0 s : State} {σ σ' : SSt} (hs : sstepB i σ = some σ')
    (h : Agree s0 s σ) : Agree s0 (eff i s) σ' := by
  have hx : ∀ n, n ≠ 31#5 → s.readReg64 (.gpr n) = (σ.x n).den s0 := fun n hn => by
    rw [AesGcmAllFw.readGpr_eq s n hn]; exact h.x n
  unfold sstepB at hs
  split at hs
  all_goals (try split at hs)
  all_goals (try split at hs)
  all_goals (first | (cases hs; done) | skip)
  all_goals (simp only [Option.some.injEq] at hs; subst hs)
  · rename_i d n k hg
    simp only [not_or] at hg
    obtain ⟨hd, hn, hk⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n - s.regs.regs k) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, AesGcmAllFw.ex_sub_shift0 d n k hd hn hk]; exact mk_int s d hd _
  · rename_i d k hg
    simp only [not_or] at hg
    obtain ⟨hd, hk⟩ := hg
    refine agree_int h d hd _ (0#64 - s.regs.regs k) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64,
      AesGcmAllFw.awc_sub, hd, hk]
  · rename_i n imm hn
    rw [eff_mk _ _ rfl, AesGcmAllFw.ex_cmp_imm n hn]
    refine ⟨h.v, h.x, h.m, ?_, h.sp⟩
    show _ = (AddWithCarry64 ((σ.x n).den s0) (~~~(imm.zeroExtend 64)) true).2
    rw [← h.x]; rfl
  · rename_i d n imm hg
    simp only [not_or] at hg
    obtain ⟨hd, hn⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n - imm.zeroExtend 64) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, AesGcmAllFw.ex_sub_imm d n hd hn]; exact mk_int s d hd _
  · rename_i d imm hd
    refine agree_int h d hd _ (s.sp + imm.zeroExtend 64) (by simp only [A.den, h.sp]) ?_
    rw [eff_mk _ _ rfl, AesGcmAllFw.ex_add_gpr_sp d hd]; exact mk_int s d hd _
  · rename_i d n mask hg
    simp only [not_or] at hg
    obtain ⟨hd, hn⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n &&& mask) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, AesGcmAllFw.ex_and_imm d n hd hn]; exact mk_int s d hd _
  · rename_i d k hg
    simp only [not_or] at hg
    obtain ⟨hd, hk⟩ := hg
    refine agree_int h d hd _ (s.regs.regs k) (by simp only [← h.x]) ?_
    rw [eff_mk _ _ rfl, AesGcmAllFw.ex_mov d k hd hk]; exact mk_int s d hd _
  · rename_i d hd
    refine agree_int h d hd _ (~~~(0#64)) (by simp only [A.den]) ?_
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    simp [execInstWithSvc, execLogicalShift, evalLogical, State.readReg, State.writeReg, shiftVal,
      shift64, hd]
  · rename_i d imm k hd
    refine agree_int h d hd _ ((imm.zeroExtend 64) <<< k) (by simp only [A.den]) ?_
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    simp [execInstWithSvc, execMoveWide, State.writeReg, hd]
  · rename_i d n k hg
    simp only [not_or] at hg
    obtain ⟨hd, hn, hk⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n >>> ((s.regs.regs k).toNat % 64))
      (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    simp [execInstWithSvc, execDataProc2, State.readReg, State.writeReg, shift64, hd, hn, hk]
  · rename_i d n k c hg _o a b heq
    simp only [not_or] at hg
    obtain ⟨hd, hn, hk⟩ := hg
    have hf : s.pstate = (AddWithCarry64 (a.den s0) (~~~(b.den s0)) true).2 := by
      rw [h.f, heq]; rfl
    refine agree_int h d hd _ (if ConditionHolds c s.pstate = true then s.regs.regs n else s.regs.regs k)
      ?_ ?_
    · simp only [A.den, csel64, ← h.x, ← hf]
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    exact AesGcmAllFw.ex_csel c d n k hd hn hk
  · rename_i d n c hg _o a b heq
    simp only [not_or] at hg
    obtain ⟨hd, hn⟩ := hg
    have hf : s.pstate = (AddWithCarry64 (a.den s0) (~~~(b.den s0)) true).2 := by
      rw [h.f, heq]; rfl
    refine agree_int h d hd _ (if ConditionHolds c s.pstate = true then s.regs.regs n else 0#64)
      ?_ ?_
    · simp only [A.den, csel64, ← h.x, ← hf]
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    by_cases hc : ConditionHolds c s.pstate = true <;>
      simp [execInstWithSvc, State.readReg, State.writeReg, hd, hn, hc]
  · rename_i d n k hg
    simp only [not_or] at hg
    obtain ⟨hd, hn, hk⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n ^^^ s.regs.regs k) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, shiftVal, shift64, hd, hn, hk]
  · rename_i d n k hg
    simp only [not_or] at hg
    obtain ⟨hd, hn, hk⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n &&& s.regs.regs k) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, shiftVal, shift64, hd, hn, hk]
  · rename_i d n k hg
    simp only [not_or] at hg
    obtain ⟨hd, hn, hk⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n &&& ~~~(s.regs.regs k)) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, shiftVal, shift64, hd, hn, hk]
  · rename_i d n k a hg
    simp only [not_or, Nat.not_le] at hg
    obtain ⟨hd, hn, hk, ha⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n ||| (s.regs.regs k <<< a)) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, shiftVal, shift64, hd, hn, hk,
      Nat.mod_eq_of_lt ha]
  · rename_i d n k hg
    simp only [not_or, not_not] at hg
    obtain ⟨hd, hn, hk⟩ := hg
    subst hk
    refine agree_int h d hd _ (zw (s.regs.regs k)) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, State.readReg32,
      shiftVal, shift32, hd, hn, zw]
  · rename_i d n hg
    simp only [not_or] at hg
    obtain ⟨hd, hn⟩ := hg
    refine agree_int h d hd _ (revW (s.regs.regs n)) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    simp [execInstWithSvc, State.readReg, State.writeReg, State.readReg32, hd, hn, revW, zw]
  · rename_i d n imm hg
    simp only [not_or] at hg
    obtain ⟨hd, hn⟩ := hg
    refine agree_int h d hd _ (addW (s.regs.regs n) imm) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, State.readReg32, hd, hn, addW, zw]
  · rename_i d n imm hg
    simp only [not_or] at hg
    obtain ⟨hd, hn⟩ := hg
    refine agree_int h d hd _ (subW (s.regs.regs n) imm) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, ← mk_int s d hd]
    simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, State.readReg32, hd, hn, subW, zw]
  · rename_i d n imm hg
    simp only [not_or] at hg
    obtain ⟨hd, hn⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n + imm.zeroExtend 64) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, AesGcmAllFw.ex_add_imm d n hd hn]; exact mk_int s d hd _
  · rename_i d n r hg
    simp only [not_or, Nat.not_le] at hg
    obtain ⟨hd, hn, hr⟩ := hg
    refine agree_int h d hd _ (s.regs.regs n >>> r) (by simp only [A.den, ← h.x]) ?_
    rw [eff_mk _ _ rfl, AesGcmAllFw.ex_bitfield .UBFM d n hd hn r 63, ← mk_int s d hd]
    simp +decide [evalBitfield, Nat.mod_eq_of_lt hr]
  · rename_i n d hn
    have e : eff (.fmovGprVec true 1#2 0#2 7#3 n d) s =
        (s.writeVReg128 d ((s.readReg64 (.gpr n)).zeroExtend 128)).advancePC := by
      simp [eff, execInstWithSvc, State.writeVReg64, Reg.fromZRBits, hn]
    rw [e]
    refine agree_same (agree_write h d _ _ ?_) rfl rfl rfl rfl rfl
    simp only [E.den, A.den, ← hx n hn]
  · rename_i n d hn
    have e : eff (.fmovGprVec true 2#2 1#2 7#3 n d) s =
        (s.writeVReg128 d (s.readReg64 (.gpr n) ++ (s.vregs.regs d).truncate 64)).advancePC := by
      simp [eff, execInstWithSvc, State.readVReg128, VRegFile.read, Reg.fromZRBits, hn]
    rw [e]
    refine agree_same (agree_write h d _ _ ?_) rfl rfl rfl rfl rfl
    simp only [E.den, A.den, ← hx n hn, ← h.v]
  · rename_i n d
    have e : eff (.simdDupScalar 24#5 n d) s =
        (s.writeVReg128 d (evalSimdDupScalar 24#5 (s.vregs.regs n))).advancePC := by
      simp [eff, execInstWithSvc, State.readVReg128, VRegFile.read]
    rw [e]
    refine agree_same (agree_write h d _ _ ?_) rfl rfl rfl rfl rfl
    simp only [E.den, ← h.v]
  · rename_i d
    have e : eff (.simdImmShift false false 0#4 6#3 28#5 2#5 d) s = (s.writeVReg128 d c2c2).advancePC := by
      simp [eff, execInstWithSvc, c2c2]
    rw [e]
    exact agree_same (agree_write h d _ _ rfl) rfl rfl rfl rfl rfl
  · rename_i n d hd
    have e : eff (.simdInsDup true false 8#5 7#4 n d) s =
        (s.writeReg64 (.gpr d) ((getSimdLane (s.vregs.regs n) 64 0).truncate 64)).advancePC := by
      simp [eff, execInstWithSvc, State.readVReg128, VRegFile.read, State.writeReg, Reg.fromZRBits, hd]
    rw [e]
    exact agree_same (agree_writeX h d hd _ _ (by simp only [A.den, ← h.v])) rfl rfl rfl rfl rfl
  · rename_i n d hd
    have e : eff (.simdInsDup true false 24#5 7#4 n d) s =
        (s.writeReg64 (.gpr d) ((getSimdLane (s.vregs.regs n) 64 1).truncate 64)).advancePC := by
      simp [eff, execInstWithSvc, State.readVReg128, VRegFile.read, State.writeReg, Reg.fromZRBits, hd]
    rw [e]
    exact agree_same (agree_writeX h d hd _ _ (by simp only [A.den, ← h.v])) rfl rfl rfl rfl rfl
  · rename_i a b n off hg
    simp only [not_or] at hg
    obtain ⟨hn, ha, hb⟩ := hg
    have e : eff (.ldp .W64 false (.gpr a) (.gpr b) (.Offset (.gpr n) off)) s =
        ((s.writeReg64 (.gpr a) (s.mem.read64 (s.readReg64 (.gpr n) + off))).writeReg64 (.gpr b)
          (s.mem.read64 (s.readReg64 (.gpr n) + off + 8#64))).advancePC := rfl
    rw [e]
    refine agree_same (agree_writeX (agree_writeX h a ha _ _ ?_) b hb _ _ ?_) rfl rfl rfl rfl rfl
    · simp only [A.den, M.den, ← h.m, ← hx n hn]
    · simp only [A.den, M.den, ← h.m, ← hx n hn]
  · rename_i a b n off hg
    simp only [not_or] at hg
    obtain ⟨hn, ha, hb⟩ := hg
    have e : eff (.ldp .W64 false (.gpr a) (.gpr b) (.PostIndex (.gpr n) off)) s =
        (((s.writeReg64 (.gpr n) (s.readReg64 (.gpr n) + off)).writeReg64 (.gpr a)
          (s.mem.read64 (s.readReg64 (.gpr n)))).writeReg64 (.gpr b)
          (s.mem.read64 (s.readReg64 (.gpr n) + 8#64))).advancePC := rfl
    rw [e]
    refine agree_same (agree_writeX (agree_writeX (agree_writeX h n hn _ _ ?_) a ha _ _ ?_) b hb _ _ ?_)
      rfl rfl rfl rfl rfl
    · simp only [A.den, ← hx n hn]
    · simp only [A.den, M.den, ← h.m, ← hx n hn]
    · simp only [A.den, M.den, ← h.m, ← hx n hn]
  · rename_i a b n off hg
    simp only [not_or] at hg
    obtain ⟨hn, ha, hb⟩ := hg
    refine ⟨h.v, h.x, ?_, h.f, h.sp⟩
    show _ = M.den s0 _
    simp only [M.den, A.den, ← h.m, ← hx n hn, ← hx a ha, ← hx b hb]; rfl
  · rename_i a b n off hg
    simp only [not_or] at hg
    obtain ⟨hn, ha, hb⟩ := hg
    have h0 : Agree s0 (s.setMem ((s.mem.write64 (s.readReg64 (.gpr n)) (s.readReg64 (.gpr a))).write64
        (s.readReg64 (.gpr n) + 8#64) (s.readReg64 (.gpr b))))
        { σ with m := .w64 (.w64 σ.m (σ.x n) (σ.x a)) (.add (σ.x n) 8#64) (σ.x b) } := by
      refine ⟨h.v, h.x, ?_, h.f, h.sp⟩
      show _ = M.den s0 _
      simp only [M.den, A.den, ← h.m, ← hx n hn, ← hx a ha, ← hx b hb]; rfl
    have h1 := agree_writeX h0 n hn (.add (σ.x n) off) (s.readReg64 (.gpr n) + off)
      (by rw [hx n hn]; rfl)
    refine agree_same h1 ?_ ?_ ?_ ?_ ?_ <;> rfl
  · rename_i t n off hg
    simp only [not_or] at hg
    obtain ⟨hn, ht⟩ := hg
    refine ⟨h.v, h.x, ?_, h.f, h.sp⟩
    show _ = M.den s0 _
    simp only [M.den, A.den, ← h.m, ← hx n hn, ← hx t ht]; rfl
  · rename_i _ n t hn
    have h1 := agree_writeX h n hn (.add (σ.x n) 16#64) (s.readReg64 (.gpr n) + 16#64)
      (by rw [hx n hn]; rfl)
    refine agree_same (agree_write h1 t (.q σ.m (σ.x n)) (s.mem.read128 (s.readReg64 (.gpr n)))
      (by rw [hx n hn]; simp only [E.den, ← h.m])) ?_ ?_ ?_ ?_ ?_ <;> rfl
  · rename_i _ n t hn
    have h1 := agree_writeX h n hn (.add (σ.x n) 32#64) (s.readReg64 (.gpr n) + 32#64)
      (by rw [hx n hn]; rfl)
    refine agree_same (agree_write (agree_write h1 t (.q σ.m (σ.x n)) (s.mem.read128 (s.readReg64 (.gpr n)))
      (by rw [hx n hn]; simp only [E.den, ← h.m])) (t + 1#5) (.q σ.m (.add (σ.x n) 16#64))
      (s.mem.read128 (s.readReg64 (.gpr n) + 16#64))
      (by rw [hx n hn]; simp only [E.den, A.den, ← h.m])) ?_ ?_ ?_ ?_ ?_ <;> rfl

theorem sound1 {i : Instr} {s0 s : State} {σ σ' : SSt} (hs : sstep i σ = some σ')
    (h : Agree s0 s σ) : Agree s0 (eff i s) σ' := by
  unfold sstep at hs
  cases hA : sstepA i σ with
  | some r => simp only [hA, Option.some.injEq] at hs; subst hs; exact sound1A hA h
  | none =>
    simp only [hA] at hs
    exact sound1B hs h

theorem run_sound {s0 : State} : ∀ (is : List Instr) (s : State) (σ σ' : SSt),
    run is σ = some σ' → Agree s0 s σ → Agree s0 (runI is s) σ'
  | [], s, σ, σ', hr, h => by cases hr; exact h
  | i :: is, s, σ, σ', hr, h => by
    obtain ⟨σ1, h1, h2⟩ := Option.bind_eq_some_iff.mp hr
    exact run_sound is (eff i s) σ1 σ' h2 (sound1 h1 h)

theorem run_agree {is : List Instr} {σ : SSt} (hr : run is init = some σ) (s : State) :
    Agree s (runI is s) σ := run_sound is s init σ hr (agree_init s)

end T
end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainF.E256.E256L1Regs
/-! Generated by `proofs/plain_tools/gen.py`: the registers and memory after the segment `E256L1`
(function offsets 0x390 to 0x57c of `aes_gcm_enc_256_kernel`) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmPlain.E256L1Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmPlain AesGcmPlain.T

theorem sym_ok : (T.run iE256L1 T.init).isSome = true := by decide +kernel

theorem agree (s : State) : T.Agree s (runI iE256L1 s) sym := by
  refine T.run_agree ?_ s
  have h := sym_ok
  unfold sym
  cases e : T.run iE256L1 T.init with
  | none => rw [e] at h; cases h
  | some a => rfl

theorem sym_v0 : sym.v 0#5 = (.mc (.aese (.v 28#5) (.mc (.aese (.v 27#5) (.mc (.aese (.v 26#5) (.mc (.aese (.v 25#5) (.mc (.aese (.v 24#5) (.mc (.aese (.v 23#5) (.mc (.aese (.v 22#5) (.mc (.aese (.v 21#5) (.mc (.aese (.v 20#5) (.mc (.aese (.v 19#5) (.mc (.aese (.v 18#5) (.v 0#5))))))))))))))))))))))) := by decide +kernel
theorem out_v0 (s : State) : (runI iE256L1 s).vregs.regs 0#5 =
    (rnd (s.vregs.regs 28#5) (rnd (s.vregs.regs 27#5) (rnd (s.vregs.regs 26#5) (rnd (s.vregs.regs 25#5) (rnd (s.vregs.regs 24#5) (rnd (s.vregs.regs 23#5) (rnd (s.vregs.regs 22#5) (rnd (s.vregs.regs 21#5) (rnd (s.vregs.regs 20#5) (rnd (s.vregs.regs 19#5) (rnd (s.vregs.regs 18#5) (s.vregs.regs 0#5)))))))))))) := by
  rw [(agree s).v, sym_v0]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v1 : sym.v 1#5 = (.mc (.aese (.v 27#5) (.mc (.aese (.v 26#5) (.mc (.aese (.v 25#5) (.mc (.aese (.v 24#5) (.mc (.aese (.v 23#5) (.mc (.aese (.v 22#5) (.mc (.aese (.v 21#5) (.mc (.aese (.v 20#5) (.mc (.aese (.v 19#5) (.mc (.aese (.v 18#5) (.v 1#5))))))))))))))))))))) := by decide +kernel
theorem out_v1 (s : State) : (runI iE256L1 s).vregs.regs 1#5 =
    (rnd (s.vregs.regs 27#5) (rnd (s.vregs.regs 26#5) (rnd (s.vregs.regs 25#5) (rnd (s.vregs.regs 24#5) (rnd (s.vregs.regs 23#5) (rnd (s.vregs.regs 22#5) (rnd (s.vregs.regs 21#5) (rnd (s.vregs.regs 20#5) (rnd (s.vregs.regs 19#5) (rnd (s.vregs.regs 18#5) (s.vregs.regs 1#5))))))))))) := by
  rw [(agree s).v, sym_v1]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v2 : sym.v 2#5 = (.mc (.aese (.v 26#5) (.mc (.aese (.v 25#5) (.mc (.aese (.v 24#5) (.mc (.aese (.v 23#5) (.mc (.aese (.v 22#5) (.mc (.aese (.v 21#5) (.mc (.aese (.v 20#5) (.mc (.aese (.v 19#5) (.mc (.aese (.v 18#5) (.v 2#5))))))))))))))))))) := by decide +kernel
theorem out_v2 (s : State) : (runI iE256L1 s).vregs.regs 2#5 =
    (rnd (s.vregs.regs 26#5) (rnd (s.vregs.regs 25#5) (rnd (s.vregs.regs 24#5) (rnd (s.vregs.regs 23#5) (rnd (s.vregs.regs 22#5) (rnd (s.vregs.regs 21#5) (rnd (s.vregs.regs 20#5) (rnd (s.vregs.regs 19#5) (rnd (s.vregs.regs 18#5) (s.vregs.regs 2#5)))))))))) := by
  rw [(agree s).v, sym_v2]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v3 : sym.v 3#5 = (.mc (.aese (.v 25#5) (.mc (.aese (.v 24#5) (.mc (.aese (.v 23#5) (.mc (.aese (.v 22#5) (.mc (.aese (.v 21#5) (.mc (.aese (.v 20#5) (.mc (.aese (.v 19#5) (.mc (.aese (.v 18#5) (.fmovHi (.reg 9#5) (.fmovD (.reg 10#5))))))))))))))))))) := by decide +kernel
theorem out_v3 (s : State) : (runI iE256L1 s).vregs.regs 3#5 =
    (rnd (s.vregs.regs 25#5) (rnd (s.vregs.regs 24#5) (rnd (s.vregs.regs 23#5) (rnd (s.vregs.regs 22#5) (rnd (s.vregs.regs 21#5) (rnd (s.vregs.regs 20#5) (rnd (s.vregs.regs 19#5) (rnd (s.vregs.regs 18#5) ((s.regs.regs 9#5) ++ ((((s.regs.regs 10#5)).zeroExtend 128)).truncate 64))))))))) := by
  rw [(agree s).v, sym_v3]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v4 : sym.v 4#5 = (.pmull (.xor8 (.dupHi (.rev64 (.v 7#5))) (.rev64 (.v 7#5))) (.v 16#5)) := by decide +kernel
theorem out_v4 (s : State) : (runI iE256L1 s).vregs.regs 4#5 =
    (pmull (xor8 (evalSimdDupScalar 24#5 (AesGcmAllFw.rev64 (s.vregs.regs 7#5))) (AesGcmAllFw.rev64 (s.vregs.regs 7#5))) (s.vregs.regs 16#5)) := by
  rw [(agree s).v, sym_v4]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v5 : sym.v 5#5 = (.fmovD (.xor (.ld .init (.add (.reg 0#5) 0x0000000000000010#64)) (.reg 13#5))) := by decide +kernel
theorem out_v5 (s : State) : (runI iE256L1 s).vregs.regs 5#5 =
    ((((Memory.read64 s.mem ((s.regs.regs 0#5) + 0x0000000000000010#64)) ^^^ (s.regs.regs 13#5))).zeroExtend 128) := by
  rw [(agree s).v, sym_v5]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v6 : sym.v 6#5 = (.pmull (.rev64 (.v 7#5)) (.v 12#5)) := by decide +kernel
theorem out_v6 (s : State) : (runI iE256L1 s).vregs.regs 6#5 =
    (pmull (AesGcmAllFw.rev64 (s.vregs.regs 7#5)) (s.vregs.regs 12#5)) := by
  rw [(agree s).v, sym_v6]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v7 : sym.v 7#5 = (.rev64 (.v 7#5)) := by decide +kernel
theorem out_v7 (s : State) : (runI iE256L1 s).vregs.regs 7#5 =
    (AesGcmAllFw.rev64 (s.vregs.regs 7#5)) := by
  rw [(agree s).v, sym_v7]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v8 : sym.v 8#5 = (.lit c2c2) := by decide +kernel
theorem out_v8 (s : State) : (runI iE256L1 s).vregs.regs 8#5 =
    (c2c2) := by
  rw [(agree s).v, sym_v8]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v9 : sym.v 9#5 = (.xor (.xor (.xor (.pmull2 (.xor (.rev64 (.v 4#5)) (.ext8 (.v 11#5) (.v 11#5))) (.v 15#5)) (.pmull2 (.rev64 (.v 5#5)) (.v 14#5))) (.pmull2 (.rev64 (.v 6#5)) (.v 13#5))) (.pmull2 (.rev64 (.v 7#5)) (.v 12#5))) := by decide +kernel
theorem out_v9 (s : State) : (runI iE256L1 s).vregs.regs 9#5 =
    ((((pmull2 ((AesGcmAllFw.rev64 (s.vregs.regs 4#5)) ^^^ (ext8 (s.vregs.regs 11#5) (s.vregs.regs 11#5))) (s.vregs.regs 15#5)) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 5#5)) (s.vregs.regs 14#5))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 6#5)) (s.vregs.regs 13#5))) ^^^ (pmull2 (AesGcmAllFw.rev64 (s.vregs.regs 7#5)) (s.vregs.regs 12#5))) := by
  rw [(agree s).v, sym_v9]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v10 : sym.v 10#5 = (.xor (.xor (.pmull (.xor8 (.dupHi (.xor (.rev64 (.v 4#5)) (.ext8 (.v 11#5) (.v 11#5)))) (.xor (.rev64 (.v 4#5)) (.ext8 (.v 11#5) (.v 11#5)))) (.dupHi (.v 17#5))) (.pmull (.xor8 (.dupHi (.rev64 (.v 5#5))) (.rev64 (.v 5#5))) (.v 17#5))) (.pmull2 (.insE 1 0 (.xor8 (.dupHi (.rev64 (.v 6#5))) (.rev64 (.v 6#5))) (.xor8 (.dupHi (.rev64 (.v 6#5))) (.rev64 (.v 6#5)))) (.v 16#5))) := by decide +kernel
theorem out_v10 (s : State) : (runI iE256L1 s).vregs.regs 10#5 =
    (((pmull (xor8 (evalSimdDupScalar 24#5 ((AesGcmAllFw.rev64 (s.vregs.regs 4#5)) ^^^ (ext8 (s.vregs.regs 11#5) (s.vregs.regs 11#5)))) ((AesGcmAllFw.rev64 (s.vregs.regs 4#5)) ^^^ (ext8 (s.vregs.regs 11#5) (s.vregs.regs 11#5)))) (evalSimdDupScalar 24#5 (s.vregs.regs 17#5))) ^^^ (pmull (xor8 (evalSimdDupScalar 24#5 (AesGcmAllFw.rev64 (s.vregs.regs 5#5))) (AesGcmAllFw.rev64 (s.vregs.regs 5#5))) (s.vregs.regs 17#5))) ^^^ (pmull2 (setLane (xor8 (evalSimdDupScalar 24#5 (AesGcmAllFw.rev64 (s.vregs.regs 6#5))) (AesGcmAllFw.rev64 (s.vregs.regs 6#5))) 1 (getSimdLane (xor8 (evalSimdDupScalar 24#5 (AesGcmAllFw.rev64 (s.vregs.regs 6#5))) (AesGcmAllFw.rev64 (s.vregs.regs 6#5))) 64 0)) (s.vregs.regs 16#5))) := by
  rw [(agree s).v, sym_v10]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v11 : sym.v 11#5 = (.xor (.xor (.pmull (.xor (.rev64 (.v 4#5)) (.ext8 (.v 11#5) (.v 11#5))) (.v 15#5)) (.pmull (.rev64 (.v 5#5)) (.v 14#5))) (.pmull (.rev64 (.v 6#5)) (.v 13#5))) := by decide +kernel
theorem out_v11 (s : State) : (runI iE256L1 s).vregs.regs 11#5 =
    (((pmull ((AesGcmAllFw.rev64 (s.vregs.regs 4#5)) ^^^ (ext8 (s.vregs.regs 11#5) (s.vregs.regs 11#5))) (s.vregs.regs 15#5)) ^^^ (pmull (AesGcmAllFw.rev64 (s.vregs.regs 5#5)) (s.vregs.regs 14#5))) ^^^ (pmull (AesGcmAllFw.rev64 (s.vregs.regs 6#5)) (s.vregs.regs 13#5))) := by
  rw [(agree s).v, sym_v11]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v12 : sym.v 12#5 = (.v 12#5) := by decide +kernel
theorem out_v12 (s : State) : (runI iE256L1 s).vregs.regs 12#5 =
    (s.vregs.regs 12#5) := by
  rw [(agree s).v, sym_v12]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v13 : sym.v 13#5 = (.v 13#5) := by decide +kernel
theorem out_v13 (s : State) : (runI iE256L1 s).vregs.regs 13#5 =
    (s.vregs.regs 13#5) := by
  rw [(agree s).v, sym_v13]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v14 : sym.v 14#5 = (.v 14#5) := by decide +kernel
theorem out_v14 (s : State) : (runI iE256L1 s).vregs.regs 14#5 =
    (s.vregs.regs 14#5) := by
  rw [(agree s).v, sym_v14]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v15 : sym.v 15#5 = (.v 15#5) := by decide +kernel
theorem out_v15 (s : State) : (runI iE256L1 s).vregs.regs 15#5 =
    (s.vregs.regs 15#5) := by
  rw [(agree s).v, sym_v15]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v16 : sym.v 16#5 = (.v 16#5) := by decide +kernel
theorem out_v16 (s : State) : (runI iE256L1 s).vregs.regs 16#5 =
    (s.vregs.regs 16#5) := by
  rw [(agree s).v, sym_v16]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v17 : sym.v 17#5 = (.v 17#5) := by decide +kernel
theorem out_v17 (s : State) : (runI iE256L1 s).vregs.regs 17#5 =
    (s.vregs.regs 17#5) := by
  rw [(agree s).v, sym_v17]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v18 : sym.v 18#5 = (.v 18#5) := by decide +kernel
theorem out_v18 (s : State) : (runI iE256L1 s).vregs.regs 18#5 =
    (s.vregs.regs 18#5) := by
  rw [(agree s).v, sym_v18]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v19 : sym.v 19#5 = (.v 19#5) := by decide +kernel
theorem out_v19 (s : State) : (runI iE256L1 s).vregs.regs 19#5 =
    (s.vregs.regs 19#5) := by
  rw [(agree s).v, sym_v19]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v20 : sym.v 20#5 = (.v 20#5) := by decide +kernel
theorem out_v20 (s : State) : (runI iE256L1 s).vregs.regs 20#5 =
    (s.vregs.regs 20#5) := by
  rw [(agree s).v, sym_v20]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v21 : sym.v 21#5 = (.v 21#5) := by decide +kernel
theorem out_v21 (s : State) : (runI iE256L1 s).vregs.regs 21#5 =
    (s.vregs.regs 21#5) := by
  rw [(agree s).v, sym_v21]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v22 : sym.v 22#5 = (.v 22#5) := by decide +kernel
theorem out_v22 (s : State) : (runI iE256L1 s).vregs.regs 22#5 =
    (s.vregs.regs 22#5) := by
  rw [(agree s).v, sym_v22]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v23 : sym.v 23#5 = (.v 23#5) := by decide +kernel
theorem out_v23 (s : State) : (runI iE256L1 s).vregs.regs 23#5 =
    (s.vregs.regs 23#5) := by
  rw [(agree s).v, sym_v23]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v24 : sym.v 24#5 = (.v 24#5) := by decide +kernel
theorem out_v24 (s : State) : (runI iE256L1 s).vregs.regs 24#5 =
    (s.vregs.regs 24#5) := by
  rw [(agree s).v, sym_v24]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v25 : sym.v 25#5 = (.v 25#5) := by decide +kernel
theorem out_v25 (s : State) : (runI iE256L1 s).vregs.regs 25#5 =
    (s.vregs.regs 25#5) := by
  rw [(agree s).v, sym_v25]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v26 : sym.v 26#5 = (.v 26#5) := by decide +kernel
theorem out_v26 (s : State) : (runI iE256L1 s).vregs.regs 26#5 =
    (s.vregs.regs 26#5) := by
  rw [(agree s).v, sym_v26]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v27 : sym.v 27#5 = (.v 27#5) := by decide +kernel
theorem out_v27 (s : State) : (runI iE256L1 s).vregs.regs 27#5 =
    (s.vregs.regs 27#5) := by
  rw [(agree s).v, sym_v27]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v28 : sym.v 28#5 = (.v 28#5) := by decide +kernel
theorem out_v28 (s : State) : (runI iE256L1 s).vregs.regs 28#5 =
    (s.vregs.regs 28#5) := by
  rw [(agree s).v, sym_v28]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v29 : sym.v 29#5 = (.v 29#5) := by decide +kernel
theorem out_v29 (s : State) : (runI iE256L1 s).vregs.regs 29#5 =
    (s.vregs.regs 29#5) := by
  rw [(agree s).v, sym_v29]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v30 : sym.v 30#5 = (.v 30#5) := by decide +kernel
theorem out_v30 (s : State) : (runI iE256L1 s).vregs.regs 30#5 =
    (s.vregs.regs 30#5) := by
  rw [(agree s).v, sym_v30]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v31 : sym.v 31#5 = (.v 31#5) := by decide +kernel
theorem out_v31 (s : State) : (runI iE256L1 s).vregs.regs 31#5 =
    (s.vregs.regs 31#5) := by
  rw [(agree s).v, sym_v31]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x0 : sym.x 0#5 = (.reg 0#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x0 (s : State) : (runI iE256L1 s).regs.regs 0#5 =
    (s.regs.regs 0#5) := by
  rw [(agree s).x, sym_x0]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x2 : sym.x 2#5 = (.reg 2#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x2 (s : State) : (runI iE256L1 s).regs.regs 2#5 =
    (s.regs.regs 2#5) := by
  rw [(agree s).x, sym_x2]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x5 : sym.x 5#5 = (.reg 5#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x5 (s : State) : (runI iE256L1 s).regs.regs 5#5 =
    (s.regs.regs 5#5) := by
  rw [(agree s).x, sym_x5]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x6 : sym.x 6#5 = (.ld .init (.add (.reg 0#5) 0x0000000000000000#64)) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x6 (s : State) : (runI iE256L1 s).regs.regs 6#5 =
    (Memory.read64 s.mem ((s.regs.regs 0#5) + 0x0000000000000000#64)) := by
  rw [(agree s).x, sym_x6]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x7 : sym.x 7#5 = (.ld .init (.add (.add (.reg 0#5) 0x0000000000000000#64) 8#64)) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x7 (s : State) : (runI iE256L1 s).regs.regs 7#5 =
    (Memory.read64 s.mem (((s.regs.regs 0#5) + 0x0000000000000000#64) + 8#64)) := by
  rw [(agree s).x, sym_x7]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x9 : sym.x 9#5 = (.reg 9#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x9 (s : State) : (runI iE256L1 s).regs.regs 9#5 =
    (s.regs.regs 9#5) := by
  rw [(agree s).x, sym_x9]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x10 : sym.x 10#5 = (.reg 10#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x10 (s : State) : (runI iE256L1 s).regs.regs 10#5 =
    (s.regs.regs 10#5) := by
  rw [(agree s).x, sym_x10]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x11 : sym.x 11#5 = (.reg 11#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x11 (s : State) : (runI iE256L1 s).regs.regs 11#5 =
    (s.regs.regs 11#5) := by
  rw [(agree s).x, sym_x11]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x12 : sym.x 12#5 = (.reg 12#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x12 (s : State) : (runI iE256L1 s).regs.regs 12#5 =
    (s.regs.regs 12#5) := by
  rw [(agree s).x, sym_x12]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x13 : sym.x 13#5 = (.reg 13#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x13 (s : State) : (runI iE256L1 s).regs.regs 13#5 =
    (s.regs.regs 13#5) := by
  rw [(agree s).x, sym_x13]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x14 : sym.x 14#5 = (.reg 14#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x14 (s : State) : (runI iE256L1 s).regs.regs 14#5 =
    (s.regs.regs 14#5) := by
  rw [(agree s).x, sym_x14]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x19 : sym.x 19#5 = (.xor (.ld .init (.add (.reg 0#5) 0x0000000000000010#64)) (.reg 13#5)) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x19 (s : State) : (runI iE256L1 s).regs.regs 19#5 =
    ((Memory.read64 s.mem ((s.regs.regs 0#5) + 0x0000000000000010#64)) ^^^ (s.regs.regs 13#5)) := by
  rw [(agree s).x, sym_x19]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x20 : sym.x 20#5 = (.ld .init (.add (.add (.reg 0#5) 0x0000000000000010#64) 8#64)) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x20 (s : State) : (runI iE256L1 s).regs.regs 20#5 =
    (Memory.read64 s.mem (((s.regs.regs 0#5) + 0x0000000000000010#64) + 8#64)) := by
  rw [(agree s).x, sym_x20]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x21 : sym.x 21#5 = (.xor (.ld .init (.add (.reg 0#5) 0x0000000000000020#64)) (.reg 13#5)) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x21 (s : State) : (runI iE256L1 s).regs.regs 21#5 =
    ((Memory.read64 s.mem ((s.regs.regs 0#5) + 0x0000000000000020#64)) ^^^ (s.regs.regs 13#5)) := by
  rw [(agree s).x, sym_x21]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x22 : sym.x 22#5 = (.xor (.ld .init (.add (.add (.reg 0#5) 0x0000000000000020#64) 8#64)) (.reg 14#5)) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x22 (s : State) : (runI iE256L1 s).regs.regs 22#5 =
    ((Memory.read64 s.mem (((s.regs.regs 0#5) + 0x0000000000000020#64) + 8#64)) ^^^ (s.regs.regs 14#5)) := by
  rw [(agree s).x, sym_x22]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x23 : sym.x 23#5 = (.xor (.ld .init (.add (.reg 0#5) 0x0000000000000030#64)) (.reg 13#5)) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x23 (s : State) : (runI iE256L1 s).regs.regs 23#5 =
    ((Memory.read64 s.mem ((s.regs.regs 0#5) + 0x0000000000000030#64)) ^^^ (s.regs.regs 13#5)) := by
  rw [(agree s).x, sym_x23]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x24 : sym.x 24#5 = (.ld .init (.add (.add (.reg 0#5) 0x0000000000000030#64) 8#64)) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x24 (s : State) : (runI iE256L1 s).regs.regs 24#5 =
    (Memory.read64 s.mem (((s.regs.regs 0#5) + 0x0000000000000030#64) + 8#64)) := by
  rw [(agree s).x, sym_x24]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

/-- The general registers the segment writes are among `[6#5, 7#5, 19#5, 20#5, 21#5, 22#5, 23#5, 24#5]`. -/
theorem x_keep (s : State) (r : BitVec 5) (h : r ∉ ([6#5, 7#5, 19#5, 20#5, 21#5, 22#5, 23#5, 24#5] : List (BitVec 5))) :
    (runI iE256L1 s).regs.regs r = s.regs.regs r := by
  have h' : ∀ r : BitVec 5, r ∉ ([6#5, 7#5, 19#5, 20#5, 21#5, 22#5, 23#5, 24#5] : List (BitVec 5)) → decide (sym.x r = .reg r) = true := by
    decide +kernel
  rw [(agree s).x, of_decide_eq_true (h' r h)]; simp only [T.A.den]
/-- The vector registers the segment writes are among `[0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5]`. -/
theorem v_keep (s : State) (r : BitVec 5) (h : r ∉ ([0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5] : List (BitVec 5))) :
    (runI iE256L1 s).vregs.regs r = s.vregs.regs r := by
  have h' : ∀ r : BitVec 5, r ∉ ([0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 8#5, 9#5, 10#5, 11#5] : List (BitVec 5)) → decide (sym.v r = .v r) = true := by
    decide +kernel
  rw [(agree s).v, of_decide_eq_true (h' r h)]; simp only [T.E.den]

theorem sym_m : sym.m = .init := by decide +kernel
theorem out_mem (s : State) : (runI iE256L1 s).mem =
    s.mem := by
  rw [(agree s).m, sym_m]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

end AesGcmPlain.E256L1Seg
end

section
-- module Solutions.AesGcmDebianAllPlainF.E256.E256L2Chain
/-! Generated by `proofs/plain_tools/gen.py`: segment `E256L2`, function
offsets 0x580 to 0x6cc of `aes_gcm_enc_256_kernel` (text offset 27472). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace AesGcmPlain
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

theorem sE256L2 : Slice 27472 wE256L2 := by unfold Slice wE256L2; decide +kernel
theorem dE256L2 : wE256L2.map decode = iE256L2.map some := by decide +kernel
theorem gE256L2 : ∀ i ∈ iE256L2, Good i := by
  unfold iE256L2
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_ldr _ _ _
    | exact good_str _ _ _
    | exact good_ldp _ _ _ _
    | exact good_stp _ _ _ _
    | exact good_multi _ _ _ _ _ _ _ _
    | exact good_ldpx _ _ _
    | exact good_stpx _ _ _
    | exact good_strw _ _
theorem chainE256L2 (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hO : Wr s.mem (baseVal s (some 2#5)) 64)
    (h : ∀ d : BitVec 5 → Nat, Rel [0#5, 2#5] s d (runI iE256L2 s) → d 0#5 = 64 → d 2#5 = 64 → Q (runI iE256L2 s)) :
    chain Q iE256L2 s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [0#5, 2#5] iE256L2 (fun _ => 0) d acc ∧ (d 0#5 = 64 ∧ d 2#5 = 64) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iE256L2
      exact
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_addimm_base 0x00#5 0x040#12 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_st1_post 0x0#2 0x04#5 0x02#5 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_st1_post 0x0#2 0x05#5 0x02#5 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_st1_post 0x0#2 0x06#5 0x02#5 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_st1_post 0x0#2 0x07#5 0x02#5 (by decide) (by decide)) <|
      Sim.nil _ _)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))), ?val, ?perm⟩
    case val => exact ⟨rfl, rfl⟩
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | exact hO.perm (by decide)
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r hd.1 hd.2)

theorem reachE256L2 {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 27472) (hal : s.spAligned = true)
    (hO : Wr s.mem (baseVal s (some 2#5)) 64)
    (h : (runI iE256L2 s).status = .Running →
      (runI iE256L2 s).pc = pl.base + BitVec.ofNat 64 27804 →
      (P pl ex).CodeLoaded (runI iE256L2 s).mem → (runI iE256L2 s).sp = s.sp →
      Mono s.mem (runI iE256L2 s).mem → Reach cpu (P pl ex) (runI iE256L2 s) Q)
    (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  refine reach_block' hcpu hP sE256L2 dE256L2 gE256L2 (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainE256L2 s _ hal hO (fun _ r _ _ => fun a b c => h a b c r.sp r.mono)

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainF.E256.E256L2Regs
/-! Generated by `proofs/plain_tools/gen.py`: the registers and memory after the segment `E256L2`
(function offsets 0x580 to 0x6cc of `aes_gcm_enc_256_kernel`) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmPlain.E256L2Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmPlain AesGcmPlain.T

theorem sym_ok : (T.run iE256L2 T.init).isSome = true := by decide +kernel

theorem agree (s : State) : T.Agree s (runI iE256L2 s) sym := by
  refine T.run_agree ?_ s
  have h := sym_ok
  unfold sym
  cases e : T.run iE256L2 T.init with
  | none => rw [e] at h; cases h
  | some a => rfl

theorem sym_v0 : sym.v 0#5 = (.fmovHi (.orl (.reg 11#5) (.revw (.addw (.reg 12#5) 0x001#12)) 32) (.fmovD (.reg 10#5))) := by decide +kernel
theorem out_v0 (s : State) : (runI iE256L2 s).vregs.regs 0#5 =
    (((s.regs.regs 11#5) ||| ((revW (addW (s.regs.regs 12#5) 0x001#12)) <<< 32)) ++ ((((s.regs.regs 10#5)).zeroExtend 128)).truncate 64) := by
  rw [(agree s).v, sym_v0]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v1 : sym.v 1#5 = (.fmovHi (.orl (.reg 11#5) (.revw (.addw (.addw (.reg 12#5) 0x001#12) 0x001#12)) 32) (.fmovD (.reg 10#5))) := by decide +kernel
theorem out_v1 (s : State) : (runI iE256L2 s).vregs.regs 1#5 =
    (((s.regs.regs 11#5) ||| ((revW (addW (addW (s.regs.regs 12#5) 0x001#12) 0x001#12)) <<< 32)) ++ ((((s.regs.regs 10#5)).zeroExtend 128)).truncate 64) := by
  rw [(agree s).v, sym_v1]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v2 : sym.v 2#5 = (.fmovHi (.orl (.reg 11#5) (.revw (.addw (.addw (.addw (.reg 12#5) 0x001#12) 0x001#12) 0x001#12)) 32) (.fmovD (.reg 10#5))) := by decide +kernel
theorem out_v2 (s : State) : (runI iE256L2 s).vregs.regs 2#5 =
    (((s.regs.regs 11#5) ||| ((revW (addW (addW (addW (s.regs.regs 12#5) 0x001#12) 0x001#12) 0x001#12)) <<< 32)) ++ ((((s.regs.regs 10#5)).zeroExtend 128)).truncate 64) := by
  rw [(agree s).v, sym_v2]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v4 : sym.v 4#5 = (.xor (.fmovHi (.xor (.reg 7#5) (.reg 14#5)) (.fmovD (.xor (.reg 6#5) (.reg 13#5)))) (.aese (.v 31#5) (.mc (.aese (.v 30#5) (.mc (.aese (.v 29#5) (.v 0#5))))))) := by decide +kernel
theorem out_v4 (s : State) : (runI iE256L2 s).vregs.regs 4#5 =
    ((((s.regs.regs 7#5) ^^^ (s.regs.regs 14#5)) ++ (((((s.regs.regs 6#5) ^^^ (s.regs.regs 13#5))).zeroExtend 128)).truncate 64) ^^^ (aese (s.vregs.regs 31#5) (rnd (s.vregs.regs 30#5) (rnd (s.vregs.regs 29#5) (s.vregs.regs 0#5))))) := by
  rw [(agree s).v, sym_v4]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v5 : sym.v 5#5 = (.xor (.fmovHi (.xor (.reg 20#5) (.reg 14#5)) (.v 5#5)) (.aese (.v 31#5) (.mc (.aese (.v 30#5) (.mc (.aese (.v 29#5) (.mc (.aese (.v 28#5) (.v 1#5))))))))) := by decide +kernel
theorem out_v5 (s : State) : (runI iE256L2 s).vregs.regs 5#5 =
    ((((s.regs.regs 20#5) ^^^ (s.regs.regs 14#5)) ++ ((s.vregs.regs 5#5)).truncate 64) ^^^ (aese (s.vregs.regs 31#5) (rnd (s.vregs.regs 30#5) (rnd (s.vregs.regs 29#5) (rnd (s.vregs.regs 28#5) (s.vregs.regs 1#5)))))) := by
  rw [(agree s).v, sym_v5]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v6 : sym.v 6#5 = (.xor (.fmovHi (.reg 22#5) (.fmovD (.reg 21#5))) (.aese (.v 31#5) (.mc (.aese (.v 30#5) (.mc (.aese (.v 29#5) (.mc (.aese (.v 28#5) (.mc (.aese (.v 27#5) (.v 2#5))))))))))) := by decide +kernel
theorem out_v6 (s : State) : (runI iE256L2 s).vregs.regs 6#5 =
    (((s.regs.regs 22#5) ++ ((((s.regs.regs 21#5)).zeroExtend 128)).truncate 64) ^^^ (aese (s.vregs.regs 31#5) (rnd (s.vregs.regs 30#5) (rnd (s.vregs.regs 29#5) (rnd (s.vregs.regs 28#5) (rnd (s.vregs.regs 27#5) (s.vregs.regs 2#5))))))) := by
  rw [(agree s).v, sym_v6]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v7 : sym.v 7#5 = (.xor (.fmovHi (.xor (.reg 24#5) (.reg 14#5)) (.fmovD (.reg 23#5))) (.aese (.v 31#5) (.mc (.aese (.v 30#5) (.mc (.aese (.v 29#5) (.mc (.aese (.v 28#5) (.mc (.aese (.v 27#5) (.mc (.aese (.v 26#5) (.v 3#5))))))))))))) := by decide +kernel
theorem out_v7 (s : State) : (runI iE256L2 s).vregs.regs 7#5 =
    ((((s.regs.regs 24#5) ^^^ (s.regs.regs 14#5)) ++ ((((s.regs.regs 23#5)).zeroExtend 128)).truncate 64) ^^^ (aese (s.vregs.regs 31#5) (rnd (s.vregs.regs 30#5) (rnd (s.vregs.regs 29#5) (rnd (s.vregs.regs 28#5) (rnd (s.vregs.regs 27#5) (rnd (s.vregs.regs 26#5) (s.vregs.regs 3#5)))))))) := by
  rw [(agree s).v, sym_v7]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v11 : sym.v 11#5 = (.xor (.xor (.xor (.v 11#5) (.v 6#5)) (.pmull (.xor (.xor (.xor (.v 10#5) (.v 4#5)) (.xor (.xor (.v 11#5) (.v 6#5)) (.v 9#5))) (.xor (.ext8 (.v 9#5) (.v 9#5)) (.pmull (.v 9#5) (.v 8#5)))) (.v 8#5))) (.ext8 (.xor (.xor (.xor (.v 10#5) (.v 4#5)) (.xor (.xor (.v 11#5) (.v 6#5)) (.v 9#5))) (.xor (.ext8 (.v 9#5) (.v 9#5)) (.pmull (.v 9#5) (.v 8#5)))) (.xor (.xor (.xor (.v 10#5) (.v 4#5)) (.xor (.xor (.v 11#5) (.v 6#5)) (.v 9#5))) (.xor (.ext8 (.v 9#5) (.v 9#5)) (.pmull (.v 9#5) (.v 8#5)))))) := by decide +kernel
theorem out_v11 (s : State) : (runI iE256L2 s).vregs.regs 11#5 =
    ((((s.vregs.regs 11#5) ^^^ (s.vregs.regs 6#5)) ^^^ (pmull ((((s.vregs.regs 10#5) ^^^ (s.vregs.regs 4#5)) ^^^ (((s.vregs.regs 11#5) ^^^ (s.vregs.regs 6#5)) ^^^ (s.vregs.regs 9#5))) ^^^ ((ext8 (s.vregs.regs 9#5) (s.vregs.regs 9#5)) ^^^ (pmull (s.vregs.regs 9#5) (s.vregs.regs 8#5)))) (s.vregs.regs 8#5))) ^^^ (ext8 ((((s.vregs.regs 10#5) ^^^ (s.vregs.regs 4#5)) ^^^ (((s.vregs.regs 11#5) ^^^ (s.vregs.regs 6#5)) ^^^ (s.vregs.regs 9#5))) ^^^ ((ext8 (s.vregs.regs 9#5) (s.vregs.regs 9#5)) ^^^ (pmull (s.vregs.regs 9#5) (s.vregs.regs 8#5)))) ((((s.vregs.regs 10#5) ^^^ (s.vregs.regs 4#5)) ^^^ (((s.vregs.regs 11#5) ^^^ (s.vregs.regs 6#5)) ^^^ (s.vregs.regs 9#5))) ^^^ ((ext8 (s.vregs.regs 9#5) (s.vregs.regs 9#5)) ^^^ (pmull (s.vregs.regs 9#5) (s.vregs.regs 8#5)))))) := by
  rw [(agree s).v, sym_v11]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x0 : sym.x 0#5 = (.add (.reg 0#5) ((0x040#12).zeroExtend 64)) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x0 (s : State) : (runI iE256L2 s).regs.regs 0#5 =
    ((s.regs.regs 0#5) + ((0x040#12).zeroExtend 64)) := by
  rw [(agree s).x, sym_x0]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x2 : sym.x 2#5 = (.add (.add (.add (.add (.reg 2#5) 16#64) 16#64) 16#64) 16#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x2 (s : State) : (runI iE256L2 s).regs.regs 2#5 =
    (((((s.regs.regs 2#5) + 16#64) + 16#64) + 16#64) + 16#64) := by
  rw [(agree s).x, sym_x2]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x9 : sym.x 9#5 = (.orl (.reg 11#5) (.revw (.addw (.addw (.addw (.addw (.reg 12#5) 0x001#12) 0x001#12) 0x001#12) 0x001#12)) 32) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x9 (s : State) : (runI iE256L2 s).regs.regs 9#5 =
    ((s.regs.regs 11#5) ||| ((revW (addW (addW (addW (addW (s.regs.regs 12#5) 0x001#12) 0x001#12) 0x001#12) 0x001#12)) <<< 32)) := by
  rw [(agree s).x, sym_x9]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x12 : sym.x 12#5 = (.addw (.addw (.addw (.addw (.reg 12#5) 0x001#12) 0x001#12) 0x001#12) 0x001#12) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x12 (s : State) : (runI iE256L2 s).regs.regs 12#5 =
    (addW (addW (addW (addW (s.regs.regs 12#5) 0x001#12) 0x001#12) 0x001#12) 0x001#12) := by
  rw [(agree s).x, sym_x12]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

/-- The general registers the segment writes are among `[0#5, 2#5, 6#5, 7#5, 9#5, 12#5, 20#5, 24#5]`. -/
theorem x_keep (s : State) (r : BitVec 5) (h : r ∉ ([0#5, 2#5, 6#5, 7#5, 9#5, 12#5, 20#5, 24#5] : List (BitVec 5))) :
    (runI iE256L2 s).regs.regs r = s.regs.regs r := by
  have h' : ∀ r : BitVec 5, r ∉ ([0#5, 2#5, 6#5, 7#5, 9#5, 12#5, 20#5, 24#5] : List (BitVec 5)) → decide (sym.x r = .reg r) = true := by
    decide +kernel
  rw [(agree s).x, of_decide_eq_true (h' r h)]; simp only [T.A.den]
/-- The vector registers the segment writes are among `[0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 9#5, 10#5, 11#5]`. -/
theorem v_keep (s : State) (r : BitVec 5) (h : r ∉ ([0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 9#5, 10#5, 11#5] : List (BitVec 5))) :
    (runI iE256L2 s).vregs.regs r = s.vregs.regs r := by
  have h' : ∀ r : BitVec 5, r ∉ ([0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 9#5, 10#5, 11#5] : List (BitVec 5)) → decide (sym.v r = .v r) = true := by
    decide +kernel
  rw [(agree s).v, of_decide_eq_true (h' r h)]; simp only [T.E.den]

theorem sym_m : sym.m = (.w128 (.w128 (.w128 (.w128 .init (.reg 2#5) (.xor (.fmovHi (.xor (.reg 7#5) (.reg 14#5)) (.fmovD (.xor (.reg 6#5) (.reg 13#5)))) (.aese (.v 31#5) (.mc (.aese (.v 30#5) (.mc (.aese (.v 29#5) (.v 0#5)))))))) (.add (.reg 2#5) 16#64) (.xor (.fmovHi (.xor (.reg 20#5) (.reg 14#5)) (.v 5#5)) (.aese (.v 31#5) (.mc (.aese (.v 30#5) (.mc (.aese (.v 29#5) (.mc (.aese (.v 28#5) (.v 1#5)))))))))) (.add (.add (.reg 2#5) 16#64) 16#64) (.xor (.fmovHi (.reg 22#5) (.fmovD (.reg 21#5))) (.aese (.v 31#5) (.mc (.aese (.v 30#5) (.mc (.aese (.v 29#5) (.mc (.aese (.v 28#5) (.mc (.aese (.v 27#5) (.v 2#5)))))))))))) (.add (.add (.add (.reg 2#5) 16#64) 16#64) 16#64) (.xor (.fmovHi (.xor (.reg 24#5) (.reg 14#5)) (.fmovD (.reg 23#5))) (.aese (.v 31#5) (.mc (.aese (.v 30#5) (.mc (.aese (.v 29#5) (.mc (.aese (.v 28#5) (.mc (.aese (.v 27#5) (.mc (.aese (.v 26#5) (.v 3#5)))))))))))))) := by decide +kernel
theorem out_mem (s : State) : (runI iE256L2 s).mem =
    (Memory.write128 (Memory.write128 (Memory.write128 (Memory.write128 s.mem (s.regs.regs 2#5) ((((s.regs.regs 7#5) ^^^ (s.regs.regs 14#5)) ++ (((((s.regs.regs 6#5) ^^^ (s.regs.regs 13#5))).zeroExtend 128)).truncate 64) ^^^ (aese (s.vregs.regs 31#5) (rnd (s.vregs.regs 30#5) (rnd (s.vregs.regs 29#5) (s.vregs.regs 0#5)))))) ((s.regs.regs 2#5) + 16#64) ((((s.regs.regs 20#5) ^^^ (s.regs.regs 14#5)) ++ ((s.vregs.regs 5#5)).truncate 64) ^^^ (aese (s.vregs.regs 31#5) (rnd (s.vregs.regs 30#5) (rnd (s.vregs.regs 29#5) (rnd (s.vregs.regs 28#5) (s.vregs.regs 1#5))))))) (((s.regs.regs 2#5) + 16#64) + 16#64) (((s.regs.regs 22#5) ++ ((((s.regs.regs 21#5)).zeroExtend 128)).truncate 64) ^^^ (aese (s.vregs.regs 31#5) (rnd (s.vregs.regs 30#5) (rnd (s.vregs.regs 29#5) (rnd (s.vregs.regs 28#5) (rnd (s.vregs.regs 27#5) (s.vregs.regs 2#5)))))))) ((((s.regs.regs 2#5) + 16#64) + 16#64) + 16#64) ((((s.regs.regs 24#5) ^^^ (s.regs.regs 14#5)) ++ ((((s.regs.regs 23#5)).zeroExtend 128)).truncate 64) ^^^ (aese (s.vregs.regs 31#5) (rnd (s.vregs.regs 30#5) (rnd (s.vregs.regs 29#5) (rnd (s.vregs.regs 28#5) (rnd (s.vregs.regs 27#5) (rnd (s.vregs.regs 26#5) (s.vregs.regs 3#5))))))))) := by
  rw [(agree s).m, sym_m]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_f : sym.f.map (fun p => decide (p.1 = (.add (.reg 0#5) ((0x040#12).zeroExtend 64)) ∧ p.2 = (.reg 5#5))) = some true := by
  decide +kernel
theorem sym_f' : sym.f = some ((.add (.reg 0#5) ((0x040#12).zeroExtend 64)), (.reg 5#5)) := by
  have h := sym_f
  cases e : sym.f with
  | none => rw [e] at h; cases h
  | some p =>
    rw [e] at h
    simp only [Option.map_some, Option.some.injEq, decide_eq_true_eq] at h
    obtain ⟨p1, p2⟩ := p
    simp only at h
    rw [h.1, h.2]
theorem out_flags (s : State) : (runI iE256L2 s).pstate =
    (AddWithCarry64 ((s.regs.regs 0#5) + ((0x040#12).zeroExtend 64)) (~~~(s.regs.regs 5#5)) true).2 := by
  rw [(agree s).f, sym_f']; simp only [T.flagsDen, T.A.den]

end AesGcmPlain.E256L2Seg
end

section
-- module Solutions.AesGcmDebianAllPlainF.Ghash.Field
attribute [-simp] _root_.AesGcmPlain.shlS_vregs _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # GHASH math for Debian OpenSSL `ghashv8-armx` (field facts ported from our AES-GCM pilot) -/

namespace AesGcmGh

open AesGcmDebian AesGcmAllFw
open Polynomial


theorem polyOf_succ (f : ℕ → Bool) (n : ℕ) :
    polyOf f (n + 1) = polyOf f n + if f n then X ^ n else 0 := by
  simp [polyOf, Finset.sum_range_succ]

theorem coeff_polyOf (f : ℕ → Bool) (n j : ℕ) :
    (polyOf f n).coeff j = if j < n ∧ f j then 1 else 0 := by
  simp only [polyOf, finsetSum_coeff]
  have e : ∀ x, (if f x = true then (X ^ x : (ZMod 2)[X]).coeff j else 0) =
      if j = x then (if f j then 1 else 0) else 0 := by
    intro x; by_cases h : j = x <;> simp [h, coeff_X_pow]
  simp only [apply_ite (fun p : (ZMod 2)[X] => p.coeff j), coeff_zero, e, Finset.sum_ite_eq,
    Finset.mem_range]
  by_cases h : j < n <;> simp [h]

theorem coeff_poly {n : ℕ} (v : BitVec n) (j : ℕ) : (poly v).coeff j = if v.getLsbD j then 1 else 0 := by
  rw [poly, coeff_polyOf]
  by_cases h : j < n
  · simp [h]
  · simp [h, BitVec.getLsbD_of_ge v j (by omega)]

theorem poly_xor {n : ℕ} (a b : BitVec n) : poly (a ^^^ b) = poly a + poly b := by
  ext j; simp only [coeff_poly, coeff_add, BitVec.getLsbD_xor]
  cases a.getLsbD j <;> cases b.getLsbD j <;> decide

theorem poly_zero {n : ℕ} : poly (0#n) = 0 := by
  ext j; simp [coeff_poly]

theorem poly_shift (b : BitVec 64) (i : ℕ) (hi : i < 65) :
    poly ((b.zeroExtend 128) <<< i) = X ^ i * poly b := by
  ext j
  rw [coeff_X_pow_mul', coeff_poly]
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  by_cases h1 : i ≤ j
  · rw [if_pos h1, coeff_poly]
    by_cases h2 : j < 128
    · have : ¬ j < i := by omega
      have h3 : j - i < 128 := by omega
      simp [h2, this, h3]
    · have : b.getLsbD (j - i) = false := BitVec.getLsbD_of_ge b _ (by omega)
      simp [h2, this]
  · have : j < i := by omega
    simp [h1, this]

theorem poly_polyMul (a b : BitVec 64) : poly (Arm64.polyMul 64 a b) = poly a * poly b := by
  have key : ∀ k, k ≤ 64 → poly ((List.range k).foldl (fun res i =>
      if a.getLsbD i then res ^^^ ((b.zeroExtend 128) <<< i) else res) 0#128) =
      polyOf a.getLsbD k * poly b := by
    intro k
    induction k with
    | zero => intro; simp [polyOf, poly_zero]
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, polyOf_succ]
      split
      · rename_i h; rw [poly_xor, ih (by omega), poly_shift b k (by omega)]; ring
      · rename_i h; rw [ih (by omega)]; ring
  exact key 64 le_rfl

theorem two_eq_zero' : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero

theorem coeff_phi (v : BitVec 128) (j : ℕ) : (phi v).coeff j = if v.getMsbD j then 1 else 0 := by
  rw [phi, coeff_polyOf]
  by_cases h : j < 128
  · simp [h]
  · have : v.getMsbD j = false := by simp [BitVec.getMsbD_eq_getLsbD]; omega
    simp [h, this]

theorem phi_xor (a b : BitVec 128) : phi (a ^^^ b) = phi a + phi b := by
  ext j; simp only [coeff_phi, coeff_add, BitVec.getMsbD_xor]
  cases a.getMsbD j <;> cases b.getMsbD j <;> decide

theorem phi_zero : phi 0#128 = 0 := by ext j; simp [coeff_phi]

theorem Pgcm_eq : Pgcm = X ^ 128 + X ^ 7 + X ^ 2 + X + 1 := by unfold Pgcm; rfl

theorem phi_shr (v : BitVec 128) :
    phi (v >>> 1) + (if v.getLsbD 0 then X ^ 128 else 0) = X * phi v := by
  ext j
  rcases j with _ | j
  · have e0 : (if v.getLsbD 0 = true then (X ^ 128 : (ZMod 2)[X]) else 0).coeff 0 = 0 := by
      split <;> simp [coeff_X_pow]
    rw [coeff_add, e0]
    simp [coeff_phi, BitVec.getMsbD_ushiftRight]
  · rw [coeff_add, coeff_X_mul, coeff_phi, coeff_phi]
    simp only [BitVec.getMsbD_ushiftRight]
    by_cases h : j + 1 = 128
    · have hj : j = 127 := by omega
      subst hj
      have : v.getMsbD 127 = v.getLsbD 0 := by simp [BitVec.getMsbD_eq_getLsbD]
      rw [this]; cases hv : v.getLsbD 0 <;> simp [coeff_X_pow]
    · have e : (if v.getLsbD 0 = true then (X ^ 128 : (ZMod 2)[X]) else 0).coeff (j + 1) = 0 := by
        split <;> simp [coeff_X_pow, h]
      rw [e, add_zero]
      by_cases h2 : j + 1 < 128
      · simp [h2]
      · have : v.getMsbD j = false := by simp [BitVec.getMsbD_eq_getLsbD]; omega
        simp [this]

theorem Rc_bits : ∀ j < 128, Rc.getMsbD j = (j == 0 || j == 1 || j == 2 || j == 7) := by decide

theorem phi_R : phi Rc = 1 + X + X ^ 2 + X ^ 7 := by
  ext j
  rw [coeff_phi]
  simp only [coeff_add, coeff_one, coeff_X, coeff_X_pow]
  by_cases h : j < 128
  · rw [Rc_bits j h]
    by_cases h0 : j = 0
    · subst h0; decide
    by_cases h1 : j = 1
    · subst h1; decide
    by_cases h2 : j = 2
    · subst h2; decide
    by_cases h7 : j = 7
    · subst h7; decide
    simp [h0, h1, h2, h7, Ne.symm h1]
  · have : Rc.getMsbD j = false := by simp [BitVec.getMsbD_eq_getLsbD]; omega
    have h' : j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 2 ∧ j ≠ 7 ∧ 1 ≠ j := by omega
    rw [this]; simp [h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1, h'.2.2.2.2]

theorem Rc_eq : Rc = Sp80038D.R := rfl

theorem phi_vstep (v : BitVec 128) : phi (vstep v) = X * phi v + if v.getLsbD 0 then Pgcm else 0 := by
  have h := phi_shr v
  unfold vstep
  cases hv : v.getLsbD 0
  · simp only [hv] at h ⊢; simpa using h
  · simp only [hv, if_true] at h ⊢
    rw [phi_xor, phi_R, Pgcm_eq]
    generalize phi (v >>> 1) = a at h ⊢
    generalize phi v = b at h ⊢
    linear_combination h + (-X ^ 128) * two_eq_zero'

theorem ι_P : ι Pgcm = 0 := AdjoinRoot.mk_self

theorem ι_vstep (v : BitVec 128) : ι (phi (vstep v)) = ι X * ι (phi v) := by
  rw [phi_vstep]; split <;> simp [ι_P]

theorem gmul_inv (A Y : BitVec 128) : ∀ k, k ≤ 128 →
    ι (phi ((List.range k).foldl (fun (zv : BitVec 128 × BitVec 128) i =>
      let (z, v) := zv
      (if A.getMsbD i then z ^^^ v else z,
       if v.getLsbD 0 then (v >>> 1) ^^^ Sp80038D.R else v >>> 1)) (0, Y)).1) =
      ι (polyOf A.getMsbD k) * ι (phi Y) ∧
    ι (phi ((List.range k).foldl (fun (zv : BitVec 128 × BitVec 128) i =>
      let (z, v) := zv
      (if A.getMsbD i then z ^^^ v else z,
       if v.getLsbD 0 then (v >>> 1) ^^^ Sp80038D.R else v >>> 1)) (0, Y)).2) =
      ι X ^ k * ι (phi Y) := by
  intro k
  induction k with
  | zero => intro; simp [polyOf, phi_zero]
  | succ k ih =>
    intro hk
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize List.foldl _ _ (List.range k) = r at ih1 ih2 ⊢
    obtain ⟨z, v⟩ := r
    simp only at ih1 ih2 ⊢
    constructor
    · rw [polyOf_succ]
      split
      · rw [phi_xor, map_add, ih1, ih2, map_add, map_pow]; ring
      · rw [ih1, add_zero]
    · have := ι_vstep v
      unfold vstep at this; rw [← Rc_eq, this, ih2]; ring

theorem ι_mul (A Y : BitVec 128) :
    ι (phi (Sp80038D.mul A Y)) = ι (phi A) * ι (phi Y) :=
  (gmul_inv A Y 128 le_rfl).1

/-! ## twist -/


/-! ## injectivity -/

theorem natDegree_phi (v : BitVec 128) : (phi v).natDegree ≤ 127 := by
  rw [natDegree_le_iff_coeff_eq_zero]; intro j hj
  rw [coeff_phi]
  have : v.getMsbD j = false := by simp [BitVec.getMsbD_eq_getLsbD]; omega
  simp [this]

theorem natDegree_Pgcm : Pgcm.natDegree = 128 := by
  rw [Pgcm_eq]; compute_degree!

theorem phi_inj {a b : BitVec 128} (h : phi a = phi b) : a = b := by
  apply BitVec.eq_of_getMsbD_eq; intro j hj
  have := congrArg (fun p => p.coeff j) h
  simp only [coeff_phi] at this
  cases ha : a.getMsbD j <;> cases hb : b.getMsbD j <;> simp_all

set_option maxRecDepth 20000 in
theorem eq_of_ι_phi {a b : BitVec 128} (h : ι (phi a) = ι (phi b)) : a = b := by
  apply phi_inj
  rw [AdjoinRoot.mk_eq_mk] at h
  have h128 : Pgcm.natDegree = 128 := natDegree_Pgcm
  have h1 : (phi a - phi b).natDegree ≤ max (phi a).natDegree (phi b).natDegree := natDegree_sub_le _ _
  have h2 := natDegree_phi a
  have h3 := natDegree_phi b
  have hlt : (phi a - phi b).natDegree < Pgcm.natDegree := by omega
  have h0 := Polynomial.eq_zero_of_dvd_of_natDegree_lt h hlt
  exact sub_eq_zero.mp h0


/-! ## The code side -/


theorem lo_xor (a b : BitVec 128) : lo (a ^^^ b) = lo a ^^^ lo b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [lo, hi]
theorem hi_xor (a b : BitVec 128) : hi (a ^^^ b) = hi a ^^^ hi b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp [AesGcmAllFw.hi, hi']

theorem poly_split (v : BitVec 128) : poly v = poly (lo v) + X ^ 64 * poly (hi v) := by
  ext j
  rw [coeff_add, coeff_X_pow_mul', coeff_poly, coeff_poly, coeff_poly]
  simp only [lo, hi, BitVec.getLsbD_extractLsb']
  by_cases h1 : j < 64
  · have : ¬ 64 ≤ j := by omega
    simp [h1, this]
  · have h64 : 64 ≤ j := by omega
    by_cases h3 : j < 128
    · have : j - 64 < 64 := by omega
      have e : 64 + (j - 64) = j := by omega
      simp [h1, h64, this, e]
    · have : ¬ j - 64 < 64 := by omega
      simp [h1, h64, this, BitVec.getLsbD_of_ge v j (by omega)]


end AesGcmGh
end

section
-- module Solutions.AesGcmDebianAllPlainF.Ghash.Math
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # The code's Karatsuba products and reduction, in terms of `clmul`, `montReduce` and `•` -/

namespace AesGcmGh

open AesGcmDebian Polynomial AesGcmAllFw

theorem poly_inj {n : ℕ} {a b : BitVec n} (h : poly a = poly b) : a = b := by
  apply BitVec.eq_of_getLsbD_eq; intro j _
  have := congrArg (fun p => p.coeff j) h
  simp only [coeff_poly] at this
  cases ha : a.getLsbD j <;> cases hb : b.getLsbD j <;> simp_all

/-! ## `polyMul` -/

theorem pm_xor_left (a b c : BitVec 64) : pm (a ^^^ b) c = pm a c ^^^ pm b c := by
  apply poly_inj; simp only [pm, poly_polyMul, poly_xor, add_mul]

/-! ## `montReduce` is linear -/

theorem extract_xor {w : ℕ} (a b : BitVec w) (s n : ℕ) :
    (a ^^^ b).extractLsb' s n = a.extractLsb' s n ^^^ b.extractLsb' s n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi]

theorem append_xor_append {n m : ℕ} (a b : BitVec n) (c d : BitVec m) :
    (a ^^^ b) ++ (c ^^^ d) = (a ++ c) ^^^ (b ++ d) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_xor]
  split <;> rfl

theorem montReduce_xor (P Q : BitVec 256) : montReduce (P ^^^ Q) = montReduce P ^^^ montReduce Q := by
  have p : ∀ a b c, Arm64.polyMul 64 (a ^^^ b) c = Arm64.polyMul 64 a c ^^^ Arm64.polyMul 64 b c :=
    pm_xor_left
  simp only [montReduce, extract_xor, append_xor_append, p]
  ac_rfl

/-! ## The Karatsuba form of a 256-bit product -/

theorem app_congr {n m : ℕ} {a a' : BitVec n} {b b' : BitVec m} (h : a = a') (h' : b = b') :
    a ++ b = a' ++ b' := by rw [h, h']

theorem K_xor (a b c a' b' c' : BitVec 128) :
    K (a ^^^ a') (b ^^^ b') (c ^^^ c') = K a b c ^^^ K a' b' c' := by
  unfold K
  rw [← append_xor_append, ← append_xor_append, ← append_xor_append]
  simp only [lo_xor, hi_xor]
  refine app_congr (app_congr ?_ ?_) (app_congr ?_ ?_) <;> ac_rfl

theorem poly_split256 (a b c d : BitVec 64) :
    poly ((a ++ b) ++ (c ++ d)) =
      poly d + X ^ 64 * poly c + X ^ 128 * poly b + X ^ 192 * poly a := by
  have key : ∀ (n m : ℕ) (u : BitVec n) (v : BitVec m), poly (u ++ v) = poly v + X ^ m * poly u := by
    intro n m u v
    ext j
    rw [coeff_add, coeff_X_pow_mul', coeff_poly, coeff_poly]
    simp only [BitVec.getLsbD_append]
    by_cases h : j < m
    · have : ¬ m ≤ j := by omega
      simp [h, this]
    · have h' : m ≤ j := by omega
      simp [h, h', coeff_poly, BitVec.getLsbD_of_ge v j (by omega)]
  rw [key, key, key]
  ring

theorem poly_shiftL (b : BitVec 128) (i : ℕ) (hi : i < 128) :
    poly ((b.zeroExtend 256) <<< i) = X ^ i * poly b := by
  ext j
  rw [coeff_X_pow_mul', coeff_poly]
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  by_cases h1 : i ≤ j
  · rw [if_pos h1, coeff_poly]
    by_cases h2 : j < 256
    · have : ¬ j < i := by omega
      have h3 : j - i < 256 := by omega
      simp [h2, this, h3]
    · have : b.getLsbD (j - i) = false := BitVec.getLsbD_of_ge b _ (by omega)
      simp [h2, this]
  · have : j < i := by omega
    simp [h1, this]

theorem poly_clmul (a b : BitVec 128) : poly (clmul a b) = poly a * poly b := by
  have key : ∀ k, k ≤ 128 → poly ((List.range k).foldl (fun acc i =>
      if a.getLsbD i then acc ^^^ (b.zeroExtend 256 <<< i) else acc) (0 : BitVec 256)) =
      polyOf a.getLsbD k * poly b := by
    intro k
    induction k with
    | zero => intro; rw [List.range_zero, List.foldl_nil, show (0 : BitVec 256) = 0#256 from rfl,
                poly_zero]; simp [polyOf]
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, polyOf_succ]
      split
      · rename_i h; rw [poly_xor, ih (by omega), poly_shiftL b k (by omega)]; ring
      · rename_i h; rw [ih (by omega)]; ring
  exact key 128 le_rfl

theorem clmul_comm (a b : BitVec 128) : clmul a b = clmul b a := by
  apply poly_inj; rw [poly_clmul, poly_clmul, mul_comm]

/-- Karatsuba: the three 64-bit products of `t` and `x` make up `clmul x t`. -/
theorem K_kara (x t : BitVec 128) (a b : BitVec 64) (ha : a = lo t ^^^ hi t) (hb : b = lo x ^^^ hi x) :
    K (pm (lo t) (lo x)) (pm (hi t) (hi x)) (pm a b) = clmul x t := by
  apply poly_inj
  subst ha hb
  rw [poly_clmul, K, poly_split256, poly_split x, poly_split t]
  have h1 := congrArg poly (rfl : pm (lo t) (lo x) = pm (lo t) (lo x))
  have eA : poly (pm (lo t) (lo x)) = poly (lo t) * poly (lo x) := poly_polyMul _ _
  have eB : poly (pm (hi t) (hi x)) = poly (hi t) * poly (hi x) := poly_polyMul _ _
  have eM : poly (pm (lo t ^^^ hi t) (lo x ^^^ hi x)) =
      (poly (lo t) + poly (hi t)) * (poly (lo x) + poly (hi x)) := by
    rw [pm, poly_polyMul, poly_xor, poly_xor]
  generalize pm (lo t) (lo x) = A at *
  generalize pm (hi t) (hi x) = B at *
  generalize pm (lo t ^^^ hi t) (lo x ^^^ hi x) = M at *
  rw [poly_split A] at eA
  rw [poly_split B] at eB
  rw [poly_split M] at eM
  simp only [poly_xor, lo_xor, hi_xor]
  generalize poly (lo A) = a0 at *
  generalize poly (hi A) = a1 at *
  generalize poly (lo B) = b0 at *
  generalize poly (hi B) = b1 at *
  generalize poly (lo M) = m0 at *
  generalize poly (hi M) = m1 at *
  generalize poly (lo x) = x0 at *
  generalize poly (hi x) = x1 at *
  generalize poly (lo t) = t0 at *
  generalize poly (hi t) = t1 at *
  linear_combination (norm := skip) eA * (1 + X ^ 64) + eB * (X ^ 128 + X ^ 64) + eM * X ^ 64
  ring_nf
  simp only [two_eq_zero', mul_zero, neg_zero, sub_zero, add_zero, zero_add, zero_sub]

/-! ## The field -/

theorem gm_comm (a b : BitVec 128) : Sp80038D.mul a b = Sp80038D.mul b a :=
  eq_of_ι_phi (by rw [ι_mul, ι_mul, mul_comm])

theorem gm_assoc (a b c : BitVec 128) :
    Sp80038D.mul (Sp80038D.mul a b) c = Sp80038D.mul a (Sp80038D.mul b c) :=
  eq_of_ι_phi (by rw [ι_mul, ι_mul, ι_mul, ι_mul, mul_assoc])

theorem gm_xor_left (a b c : BitVec 128) :
    Sp80038D.mul (a ^^^ b) c = Sp80038D.mul a c ^^^ Sp80038D.mul b c :=
  eq_of_ι_phi (by rw [phi_xor, map_add, ι_mul, ι_mul, ι_mul, phi_xor, map_add, add_mul])

theorem hpow_succ (H : BitVec 128) (k : ℕ) (hk : 1 ≤ k) :
    hpow H (k + 1) = Sp80038D.mul (hpow H k) H := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  rfl

/-! ## Products against the twisted table -/

/-- One block against a twisted power. -/
theorem mont_pow (x H : BitVec 128) :
    montReduce (clmul x (twist H)) = Sp80038D.mul x H :=
  AesGcmDebian.montReduce_clmul_twist_eq_mul x H

/-! ## GHASH -/

end AesGcmGh
end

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

/-! ## The code's counter -/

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

/-! ## GHASH over byte strings -/

/-! ## Aggregated GHASH -/

theorem G_agg (H Y a : BitVec 128) (cs : List (BitVec 128)) :
    G H Y (a :: cs) = aggSum H ((Y ^^^ a) :: cs) := by
  induction cs generalizing Y a with
  | nil => simp [G, aggSum, hpow]
  | cons b cs ih =>
    have e : G H Y (a :: b :: cs) = G H (Sp80038D.mul (Y ^^^ a) H) (b :: cs) := rfl
    rw [e, ih]
    simp only [aggSum, List.length_cons]
    rw [gm_xor_left, show hpow H (cs.length + 1 + 1) = Sp80038D.mul H (hpow H (cs.length + 1)) by
      rw [gm_comm]; exact hpow_succ H (cs.length + 1) (by omega), ← gm_assoc, BitVec.xor_assoc]

end AesGcmKdec
end

section
-- module Solutions.AesGcmDebianAllPlainF.Kdec.Base.Agg
/-! # The eight-block GHASH of the unroll8 kernels

The kernels hold a block in a vector register with the halves swapped relative to `blockOfBytes`;
their three accumulators are, in terms of the blocks `x_j` and twisted powers `t_j`, `L = ⊕ lo x_j ⊗ lo t_j`
(register `v17`), `H = ⊕ hi x_j ⊗ hi t_j` (`v19`) and `M = ⊕ (kara x_j) ⊗ (kara t_j)` (`v18`).
`red8` is the reduction at `+0xad8 … +0xbbc` of the 128-bit kernel (and its copies). -/

namespace AesGcmKdec

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open AesGcmAllFw AesGcmGh Sp80038D

theorem red8_eq (L H M : BitVec 128) : red8 L H M = montReduce (K L H M) := by
  have hz : ∀ i : Nat, (K L H M).extractLsb' (64 * i) 64 = (K L H M).extractLsb' (64 * i) 64 := fun _ => rfl
  generalize hN : M ^^^ L ^^^ H = N
  have e4 : ∀ a b c d : BitVec 64,
      ((a ++ b) ++ (c ++ d)).extractLsb' 0 64 = d ∧ ((a ++ b) ++ (c ++ d)).extractLsb' 64 64 = c ∧
      ((a ++ b) ++ (c ++ d)).extractLsb' 128 64 = b ∧ ((a ++ b) ++ (c ++ d)).extractLsb' 192 64 = a := by
    intro a b c d
    refine ⟨?_, ?_, ?_, ?_⟩ <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
      rw [BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and] <;>
      simp only [BitVec.getLsbD_append]
    · rw [if_pos (by omega), if_pos (by omega), Nat.zero_add]
    · rw [if_pos (by omega), if_neg (by omega), show 64 + i - 64 = i by omega]
    · rw [if_neg (by omega), if_pos (by omega), show 128 + i - (64 + 64) = i by omega]
    · rw [if_neg (by omega), if_neg (by omega), show 192 + i - (64 + 64) - 64 = i by omega]
  have zz := e4 (hi H) (lo H ^^^ hi N) (hi L ^^^ lo N) (lo L)
  have hKdef : K L H M = (hi H ++ (lo H ^^^ hi N)) ++ ((hi L ^^^ lo N) ++ lo L) := by
    unfold K; rw [hN]
  rw [← hKdef] at zz
  obtain ⟨z0, z1, z2, z3⟩ := zz
  unfold red8 montReduce
  simp only [Nat.mul_zero, Nat.mul_one, show 64 * 2 = 128 from rfl, show 64 * 3 = 192 from rfl,
    z0, z1, z2, z3, hN]
  show _ = _
  set P := pm (lo L) c64 with hP
  have hP' : Arm64.polyMul 64 (lo L) 0xc200000000000000#64 = P := rfl
  simp only [hP']
  have hT : N ^^^ P ^^^ swap64 L =
      ((lo L ++ (hi L ^^^ lo N)) ^^^ P) ^^^ (hi N ++ 0#64) := by
    unfold swap64
    rw [← hi_lo_self P]
    conv_lhs => rw [← hi_lo_self N]
    have e2 : ∀ a b c d e f : BitVec 64,
        (a ++ b) ^^^ (c ++ d) ^^^ (e ++ f) = (a ^^^ c ^^^ e) ++ (b ^^^ d ^^^ f) := by
      intro a b c d e f
      rw [append_xor_append (a ^^^ c), append_xor_append a]
    refine (e2 _ _ _ _ _ _).trans (Eq.trans ?_ (e2 _ _ _ _ _ _).symm)
    refine app_congr ?_ ?_
    · ac_rfl
    · rw [BitVec.xor_zero]; ac_rfl
  rw [hT]
  generalize (lo L ++ (hi L ^^^ lo N)) ^^^ P = T
  have hlo : lo (T ^^^ (hi N ++ 0#64)) = lo T := by
    rw [lo_xor, lo_append, BitVec.xor_zero]
  have hsw : swap64 (T ^^^ (hi N ++ 0#64)) = swap64 T ^^^ (0#64 ++ hi N) := by
    unfold swap64
    rw [hlo, hi_xor, hi_append, ← append_xor_append, BitVec.xor_zero]
  rw [hlo, hsw]
  have hH : H ^^^ (0#64 ++ hi N) = hi H ++ (lo H ^^^ hi N) := by
    conv_lhs => rw [← hi_lo_self H]
    rw [← append_xor_append, BitVec.xor_zero]
  show H ^^^ pm (lo T) c64 ^^^ (swap64 T ^^^ (0#64 ++ hi N)) =
    pm (lo T) c64 ^^^ swap64 T ^^^ (hi H ++ (lo H ^^^ hi N))
  rw [← hH]
  ac_rfl

theorem montReduce_acc (H : BitVec 128) (cs : List (BitVec 128)) :
    montReduce (K (accL H cs) (accH H cs) (accM H cs)) = aggSum H cs := by
  induction cs with
  | nil =>
    simp only [accL, accH, accM, aggSum]
    have hK : K (0 : BitVec 128) 0 0 = 0#256 := by
      have h := K_xor (0 : BitVec 128) 0 0 0 0 0
      rw [BitVec.xor_self, BitVec.xor_self] at h
      exact h
    rw [hK]
    have h := montReduce_xor 0#256 0#256
    rw [BitVec.xor_self, BitVec.xor_self] at h
    exact h
  | cons c cs ih =>
    simp only [accL, accH, accM, aggSum]
    refine (congrArg montReduce (K_xor _ _ _ _ _ _)).trans ((montReduce_xor _ _).trans ?_)
    refine congrArg₂ (· ^^^ ·) ?_ ih
    have h := K_kara (twist (hpow H (cs.length + 1))) c
      (lo c ^^^ hi c)
      (lo (twist (hpow H (cs.length + 1))) ^^^ hi (twist (hpow H (cs.length + 1)))) rfl rfl
    exact (congrArg montReduce h).trans
      ((congrArg montReduce (clmul_comm _ _)).trans (mont_pow c (hpow H (cs.length + 1))))

/-- **The kernels' aggregated GHASH.** Reducing the accumulators of the blocks `(Y ⊕ c) :: cs` (with
the powers `H^n … H^1`) gives GHASH continued from `Y` over `c :: cs`. -/
theorem red8_ghash (H Y c : BitVec 128) (cs : List (BitVec 128)) :
    red8 (accL H ((Y ^^^ c) :: cs)) (accH H ((Y ^^^ c) :: cs)) (accM H ((Y ^^^ c) :: cs)) =
      G H Y (c :: cs) := by
  rw [red8_eq, montReduce_acc, G_agg]

end AesGcmKdec
end

section
-- module Solutions.AesGcmDebianAllPlainF.Lanes
attribute [-simp] _root_.AesGcmPlain.shlS_vregs _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # Lane algebra of the plain kernels' GHASH (after `AesGcmDebianAllKdec/TRunLem.lean`)

The 64-bit halves of `pmull`/`pmull2` operands, `ext #8`, `dup d, v.d[1]`, `ins`, `eor .8b`,
and the reduction constant `0xc2 << 56` produced by `movi v8.8b, #0xc2; shl d8, d8, #56`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace AesGcmPlain

open Arm64 AesGcmAllFw AesGcmKdec

theorem lo_x (a b : BitVec 128) : lo (a ^^^ b) = lo a ^^^ lo b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'; simp [lo, hi']
theorem hi_x (a b : BitVec 128) : hi (a ^^^ b) = hi a ^^^ hi b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'; simp [hi, hi']
theorem app_x (a b c d : BitVec 64) : (a ++ b) ^^^ (c ++ d) = ((a ^^^ c) ++ (b ^^^ d) : BitVec 128) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_append]; split <;> rfl

theorem lo_swap (v : BitVec 128) : lo (swap64 v) = hi v := by
  unfold swap64; rw [lo_append]
theorem hi_swap (v : BitVec 128) : hi (swap64 v) = lo v := by
  unfold swap64; rw [hi_append]

theorem cst1 (i : Nat) : (18446744073709551615#128).getLsbD i = decide (i < 64) := by
  by_cases h : i < 128
  · interval_cases i <;> rfl
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)]; simp; omega
theorem cst2 (i : Nat) :
    (340282366920938463444927863358058659840#128).getLsbD i = decide (64 ≤ i ∧ i < 128) := by
  by_cases h : i < 128
  · interval_cases i <;> rfl
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)]; simp; omega

theorem lo_setLane0 (d e : BitVec 128) : lo (setLane d 0 e) = lo e := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp [lo, setLane, hi', show i < 128 by omega, cst1, cst2, -BitVec.getLsbD_eq_getElem]
theorem hi_setLane1 (d e : BitVec 128) : hi (setLane d 1 e) = lo e := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp [lo, hi, setLane, hi', show 64 + i < 128 by omega, cst1, cst2, -BitVec.getLsbD_eq_getElem]
theorem lo_setLane1 (d e : BitVec 128) : lo (setLane d 1 e) = lo d := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp [lo, setLane, hi', show i < 128 by omega, cst1, cst2, -BitVec.getLsbD_eq_getElem]
theorem lo_lane1 (v : BitVec 128) : lo (getSimdLane v 64 1) = hi v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp [lo, hi, getSimdLane, hi', show i < 128 by omega, show 64 + i < 128 by omega, cst1, cst2,
    -BitVec.getLsbD_eq_getElem]
theorem lo_lane0 (v : BitVec 128) : lo (getSimdLane v 64 0) = lo v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp [lo, getSimdLane, hi', show i < 128 by omega, cst1, cst2, -BitVec.getLsbD_eq_getElem]
theorem lo_xor8 (a b : BitVec 128) : lo (xor8 a b) = lo a ^^^ lo b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp [lo, xor8, hi', show i < 128 by omega, -BitVec.getLsbD_eq_getElem]
theorem hi_xor8 (a b : BitVec 128) : hi (xor8 a b) = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp [hi, xor8, hi', -BitVec.getLsbD_eq_getElem]

/-- `dup d, v.d[1]`. -/
theorem dupHi_eq (v : BitVec 128) : evalSimdDupScalar 24#5 v = getSimdLane v 64 1 := by
  simp [evalSimdDupScalar]
theorem lo_dupHi (v : BitVec 128) : lo (evalSimdDupScalar 24#5 v) = hi v := by
  rw [dupHi_eq, lo_lane1]
theorem hi_lane1 (v : BitVec 128) : hi (getSimdLane v 64 1) = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp [hi, getSimdLane, hi', show 64 + i < 128 by omega, cst1, cst2, -BitVec.getLsbD_eq_getElem]
theorem hi_dupHi (v : BitVec 128) : hi (evalSimdDupScalar 24#5 v) = 0#64 := by
  rw [dupHi_eq, hi_lane1]

/-- The reduction constant: `movi v8.8b, #0xc2` then `shl d8, d8, #56`. -/
theorem shl_c2c2 : lo ((0#64 ++ (lo c2c2 <<< 56)) : BitVec 128) = AesGcmGh.c64 := by
  rw [lo_append]; decide

theorem c2c2_shl : lo c2c2 <<< 56 = AesGcmGh.c64 := by decide
theorem lo_zero128 : lo (0 : BitVec 128) = 0#64 := by decide
theorem hi_zero128 : hi (0 : BitVec 128) = 0#64 := by decide

theorem eq_of_lo_hi {x y : BitVec 128} (h1 : lo x = lo y) (h2 : hi x = hi y) : x = y := by
  rw [← hi_lo_self x, ← hi_lo_self y, h1, h2]

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainF.EGen
attribute [-simp] _root_.AesGcmPlain.shlS_vregs _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # Definitions shared by the three plain encrypt kernels

The block a ciphertext register holds (`blkOf`), the hash-key registers `v12 … v17` (`HRegs`, the
same in all three kernels), the AES state before the last round key (`aesPre`), and the inputs
named by register (`rkv`, `pin`, `kx`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmPlain

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 AesGcmAllFw AesGcmGh Sp80038D AesGcmKdec

theorem rev64_swap (v : BitVec 128) : AesGcmAllFw.rev64 v = swap64 (blkOf v) := by
  unfold blkOf swap64; rw [lo_append, hi_append, hi_lo_self]

theorem tz (x : BitVec 64) : (x.zeroExtend 128).truncate 64 = x := by
  rw [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
    BitVec.setWidth_setWidth_of_le _ (by omega), BitVec.setWidth_eq]

theorem read128_split (m : Memory) (a : BitVec 64) : m.read128 a = m.read64 (a + 8#64) ++ m.read64 a := by
  unfold Memory.read128; rfl

theorem revD_eq (d : BitVec 64) : AesGcmAllFw.revD d = byteRev64 d := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp [AesGcmAllFw.revD, List.range', -BitVec.getLsbD_eq_getElem]
  simp only [byteRev64, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp [-BitVec.getLsbD_eq_getElem]

/-- The block a register holds is the GCM block of its bytes. -/
theorem blkOf_bytes (v : BitVec 128) : blkOf v = blockOfBytes (leBytes 16 v) := by
  rw [blkOf, AesGcmKdec.blockOfBytes_leBytes]
  unfold swap64 AesGcmAllFw.rev64
  rw [lo_append, hi_append, revD_eq, revD_eq]
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [byteRev64, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
    BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth]
  interval_cases i <;> simp [-BitVec.getLsbD_eq_getElem]

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainF.V2Step
attribute [-simp] _root_.AesGcmPlain.shlS_vregs
/-! # Stepping the v2 extension word `shl d8, d8, #56` (0x5f785508) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllFw

open Arm64 Arm64.Obj AesGcmDebianAll

/-- Fetch at an aligned offset of the block, v2: decode of the relocated word by the v2 decoder. -/
theorem fetch_word_v2 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl)
    (hCL : (P pl ex).CodeLoaded m) {off : Nat} (hal : off % 4 = 0) (hlen : off + 4 ≤ 79792) :
    V2.fetchMem V2.isa (P pl ex) m (pl.base + BitVec.ofNat 64 off) =
      V2.decode V2.isa (opensslDebianAesGcmAllText.patchedWord pl off) := by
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
  simp only [V2.fetchMem, hook_none_in hP ex (show off < 79792 by omega), Option.isSome_none,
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

/-- v2 fetch of the unrelocated word `i` of a slice (the extension's instruction `d`). -/
theorem fetch_slice_v2 {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m)
    {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (i off : Nat) {w : BitVec 32} {d : V2.Decoded V2.isa}
    (hw : W[i]? = some w) (hoff : off = F + 4 * i ∧ off % 4 = 0 ∧ off + 4 ≤ 79792)
    (hr : opensslDebianAesGcmAllText.relocAt? off = none) (hd : V2.decode V2.isa w = some d) :
    V2.fetchMem V2.isa (P pl ex) m (pl.base + BitVec.ofNat 64 off) = some d := by
  obtain ⟨hi, hw'⟩ := List.getElem?_eq_some_iff.mp hw
  rw [fetch_word_v2 hP hCL hoff.2.1 hoff.2.2, patchedWord_plain pl hr, hoff.1,
    wordAt_of_slice S i hi, hw', hd]

end AesGcmAllFw

namespace AesGcmPort

open Arm64 Arm64.Obj AesGcmDebian
open AesGcmAllFw (P lo hi)

theorem decode_shl : V2.decode V2.isa 0x5f785508#32 = some (.ext shlI) := by
  rfl

theorem reqs_shl : V2.isa.reqs shlI = [V2.Hwcap.FP, V2.Hwcap.ASIMD] := by
  rfl

theorem lowBits_shl (v : BitVec 128) :
    V2.SimdScalar.lowBits 64 (V2.SimdScalar.lowBits 64 v <<< 56) = 0#64 ++ (lo v <<< 56) := by
  have hm : (1#128 <<< 64 - 1#128) = 0xffffffffffffffff#128 := by decide +kernel
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [V2.SimdScalar.lowBits, hm, lo, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

theorem exec_shl (s : State) : V2.isa.exec shlI s =
    ((s.writeVReg128 8#5 (0#64 ++ (lo (s.readVReg128 8#5) <<< 56))).orFpsr 0#32).advancePC := by
  have h : V2.SimdScalar.execShiftImm false 0xf#4 0#3 0xa#5 8#5 8#5 s =
      V2.SimdScalar.finish s 8#5 (V2.SimdScalar.lowBits 64
        (V2.SimdScalar.lowBits 64 (s.readVReg128 8#5) <<< 56)) 0#32 := rfl
  show V2.SimdScalar.execShiftImm false 0xf#4 0#3 0xa#5 8#5 8#5 s = _
  rw [h, lowBits_shl]
  rfl

/-- One step of `shl d8, d8, #56` on a CPU with FP and Advanced SIMD. -/
theorem r_shl_d8 {cpu : Arm64.V2.Cpu} {pl : Placement} {ex : String → Option (State → State)} {Q : State → Prop}
    {s0 : State} {pc : BitVec 64} {m : Memory} {ps : PState} {rf : RegFile} {vf : VRegFile}
    (hrun : s0.status = .Running)
    (hf : V2.fetchMem V2.isa (P pl ex) m pc = some (.ext shlI))
    (hcpu : AesGcmAllFw.CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD] cpu)
    (h : Reach cpu pl ex Q (mkS s0 (pc + 4#64) m ps rf (vf.write 8#5 (0#64 ++ (lo (vf.read 8#5) <<< 56))))) :
    Reach cpu pl ex Q (mkS s0 pc m ps rf vf) := by
  obtain ⟨sf, h1, h2⟩ := h
  have hg : cpu.hasAll (V2.isa.reqs shlI) = true := by
    rw [reqs_shl]
    simp only [V2.Cpu.hasAll, List.all_eq_true]
    intro b hb
    exact hcpu b hb
  have hs := V2.Step.exec (E := V2.isa) (cpu := cpu) (prog := P pl ex) (s := mkS s0 pc m ps rf vf)
    (d := .ext shlI) (by simpa using hrun) (by simpa using hf)
  have e : V2.execDecoded cpu (P pl ex) (V2.Decoded.ext (E := V2.isa) shlI) (mkS s0 pc m ps rf vf) =
      mkS s0 (pc + 4#64) m ps rf (vf.write 8#5 (0#64 ++ (lo (vf.read 8#5) <<< 56))) := by
    have hg' : cpu.hasAll (V2.Decoded.ext (E := V2.isa) shlI).reqs = true := hg
    simp only [V2.execDecoded, hg', if_true]
    rw [exec_shl]
    simp only [State.readVReg128, State.writeVReg128, State.orFpsr, State.advancePC, mkS]
    rw [BitVec.or_zero]
  rw [e] at hs
  exact ⟨sf, V2.Steps.step hs h1, h2⟩

end AesGcmPort
end

section
-- module Solutions.AesGcmDebianAllPlainF.Shl
/-! # The one v2 word of the plain kernels, `shl d8, d8, #56`, as a step of a run -/

set_option autoImplicit false

namespace AesGcmPlain

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

theorem reach_shl {cpu : V2.Cpu} (hcpu : CpuHas kbits cpu) {pl : Placement}
    {ex : String → Option (State → State)} (hP : opensslDebianAesGcmAllLib.Placeable pl) {F : Nat}
    (S : Slice F [0x5f785508#32]) (hF : F % 4 = 0) (hlen : F + 4 ≤ 79792)
    (hr : opensslDebianAesGcmAllText.relocAt? F = none) {s : State} {Q : State → Prop}
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 F)
    (h : Reach cpu (P pl ex) (shlS s (pl.base + BitVec.ofNat 64 (F + 4))) Q) :
    Reach cpu (P pl ex) s Q := by
  have hf : V2.fetchMem V2.isa (P pl ex) s.mem s.pc = some (.ext AesGcmPort.shlI) := by
    rw [hpc]
    exact fetch_slice_v2 hP hCL S 0 F rfl ⟨by simp, hF, hlen⟩ hr AesGcmPort.decode_shl
  have hc : CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD] cpu := fun b hb => hcpu b (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
    rcases hb with rfl | rfl <;> simp)
  have e : AesGcmPort.mkS s s.pc s.mem s.pstate s.regs s.vregs = s := rfl
  rw [← e]
  refine AesGcmPort.r_shl_d8 hrun hf hc ?_
  have e2 : AesGcmPort.mkS s (s.pc + 4#64) s.mem s.pstate s.regs
      (s.vregs.write 8#5 (0#64 ++ (lo (s.vregs.read 8#5) <<< 56))) =
      shlS s (pl.base + BitVec.ofNat 64 (F + 4)) := by
    rw [hpc, pc_add]; rfl
  rw [e2]; exact h

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainF.E256.LoopGh
/-! # The GHASH of one iteration of the enc-128 loop (`+0x300 … +0x5bc`, through `shl` at `+0x434`)

The four ciphertext blocks of the previous batch (`v4`–`v7`) are hashed into the accumulator `v11`
with the powers `H^4 … H^1` held (swapped) in `v15 … v12` and their Karatsuba halves in `v16`,
`v17`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.E256

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 AesGcmAllFw AesGcmGh Sp80038D AesGcmKdec AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

open E256L1Seg E256L2Seg in
theorem loop_ghash (H : BitVec 128) (s : State) (pc : BitVec 64) (hH : HRegs H s.vregs.regs) :
    (runI iE256L2 (shlS (runI iE256L1 s) pc)).vregs.regs 11#5 =
      G H (s.vregs.regs 11#5) [blkOf (s.vregs.regs 4#5), blkOf (s.vregs.regs 5#5),
        blkOf (s.vregs.regs 6#5), blkOf (s.vregs.regs 7#5)] := by
  rw [← red8_ghash]
  simp only [E256L2Seg.out_v11, shlS_vregs, shlS_regs, shlS_mem]
  simp (config := { decide := true }) only [if_true, if_false, E256L1Seg.out_v8,
    E256L1Seg.out_v9, E256L1Seg.out_v10, E256L1Seg.out_v11, E256L1Seg.out_v4, E256L1Seg.out_v5,
    E256L1Seg.out_v6, E256L1Seg.out_v7, E256L1Seg.out_v12, E256L1Seg.out_v13, E256L1Seg.out_v14,
    E256L1Seg.out_v15, E256L1Seg.out_v16, E256L1Seg.out_v17, E256L1Seg.out_v28, E256L1Seg.out_v29,
    E256L1Seg.out_v30, E256L1Seg.out_v31]
  rw [hH.h1, hH.h2, hH.h3, hH.h4, hH.m12, hH.m34]
  apply eq_of_lo_hi <;>
  simp only [rev64_swap, red8, accL, accH, accM, List.length_cons, List.length_nil,
    Nat.reduceAdd, pmull_eq, pmull2_eq, ext8_self_pg, lo_x, hi_x, lo_swap, hi_swap,
    lo_xor8, hi_xor8, lo_dupHi, hi_dupHi, lo_setLane0, lo_setLane1, hi_setLane1, lo_lane0,
    lo_lane1, lo_append, hi_append, shl_c2c2, c2c2_shl, lo_zero128, hi_zero128, BitVec.xor_zero,
    BitVec.zero_xor] <;>
  (ac_nf; try ac_nf)

end AesGcmPlain.E256
end

section
-- module Solutions.AesGcmDebianAllPlainF.E256.LoopMath
/-! # One iteration of the enc-128 loop in mathematical form (counter mode part)

`aesPre K p`: the AES state of `p` before the last round key, `aese (K 9) (wst K p 9)`; the kernel
XORs the last round key `K 14` into the plaintext held in `x13`/`x14`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.E256

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 AesGcmAllFw AesGcmGh Sp80038D AesGcmKdec AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

/-- The output blocks of one iteration. -/
theorem loop_ct (s : State) (pc : BitVec 64) :
    let s' := runI iE256L2 (shlS (runI iE256L1 s) pc)
    s'.vregs.regs 4#5 = pin s 0 ^^^ kx s ^^^ aesPre 14 (rkv s) (s.vregs.regs 0#5) ∧
    s'.vregs.regs 5#5 = pin s 1 ^^^ kx s ^^^ aesPre 14 (rkv s) (s.vregs.regs 1#5) ∧
    s'.vregs.regs 6#5 = pin s 2 ^^^ kx s ^^^ aesPre 14 (rkv s) (s.vregs.regs 2#5) ∧
    s'.vregs.regs 7#5 = pin s 3 ^^^ kx s ^^^
      aesPre 14 (rkv s) (s.regs.regs 9#5 ++ s.regs.regs 10#5) := by
  intro s'
  simp only [s', E256L2Seg.out_v4, E256L2Seg.out_v5, E256L2Seg.out_v6, E256L2Seg.out_v7,
    shlS_vregs, shlS_regs, shlS_mem]
  simp (config := { decide := true }) only [if_true, if_false,
    E256L1Seg.out_v0, E256L1Seg.out_v1, E256L1Seg.out_v2, E256L1Seg.out_v3, E256L1Seg.out_v5,
    E256L1Seg.out_v18, E256L1Seg.out_v19, E256L1Seg.out_v20, E256L1Seg.out_v21, E256L1Seg.out_v22,
    E256L1Seg.out_v23, E256L1Seg.out_v24, E256L1Seg.out_v25, E256L1Seg.out_v26, E256L1Seg.out_v27, E256L1Seg.out_v28, E256L1Seg.out_v29, E256L1Seg.out_v30, E256L1Seg.out_v31,
    E256L1Seg.out_x6, E256L1Seg.out_x7, E256L1Seg.out_x19, E256L1Seg.out_x20, E256L1Seg.out_x21,
    E256L1Seg.out_x22, E256L1Seg.out_x23, E256L1Seg.out_x24, E256L1Seg.out_x13, E256L1Seg.out_x14,
    E256L1Seg.out_x9, E256L1Seg.out_x10, E256L1Seg.out_x0, E256L1Seg.out_mem]
  simp only [pin, kx, aesPre, wstP, rkv, read128_split, tz, app_x, BitVec.add_assoc,
    BitVec.reduceAdd, BitVec.reduceOfNat, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub,
    BitVec.add_zero, BitVec.xor_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (try ac_rfl) <;> (ac_nf; try ac_nf)

end AesGcmPlain.E256
end

section
-- module Solutions.AesGcmDebianAllPlainF.PBase
/-! # Generic memory, table and key facts for the plain kernels (from Kdec `LoopMem`/`LoopMath`) -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197

/-! ## Stores -/

/-! ## Reads -/

/-! ## The table and the key from their bytes -/

/-! ## Block lists -/

/-! ## The loop branch -/

theorem toInt_off (a : BitVec 64) (t : Nat) (h : a.toInt + t < 2 ^ 63) :
    (a + BitVec.ofNat 64 t).toInt = a.toInt + t := by
  have := @BitVec.le_toInt 64 a
  have ht : (t : Int) < 2 ^ 64 := by omega
  have e : (BitVec.ofNat 64 t).toInt = (t : Int).bmod (2 ^ 64) := by
    rw [← BitVec.ofInt_natCast, BitVec.toInt_ofInt]
  rw [BitVec.toInt_add, e, Int.add_bmod_bmod, Int.bmod_eq_of_le (by omega) (by omega)]

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainF.PCtrW
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # The plain kernels' counter registers, in the generated terms' shape

The generated segment terms build counter block `j` as
`(zw h ||| (revW c <<< 32)) ++ (l.zeroExtend 128).truncate 64`, where `h = read64 (iv + 8)`,
`l = read64 iv` and `c` is `revW (h >>> 32)` advanced by `addW · 0x001#12` (`subW` in the tail).
`cnt h j` is that counter word after `j` increments; `blk_ctrW` identifies the block with
`ctrW (h ++ l) j` (`PMath`), and `wb_word` gives the word stored by `str w9, [x16, #12]`. -/

set_option autoImplicit false

namespace AesGcmPlain

open AesGcmKdec (bswap32)

theorem addW_one (x : BitVec 64) : addW x 0x001#12 = (x.truncate 32 + 1#32).zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  simp [addW, zw, Arm64.AddWithCarry32, BitVec.toNat_add]
  omega

theorem revW_eq (x : BitVec 64) : revW x = (bswap32 (x.truncate 32)).zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [revW, zw, Arm64.rev32_64, bswap32, BitVec.getLsbD_setWidth, BitVec.getLsbD_append,
    BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  by_cases h32 : i < 32
  · simp only [h32, decide_true, Bool.true_and]
    interval_cases i <;> simp
  · simp only [h32, decide_false, Bool.false_and]
    split_ifs <;>
      (simp only [Bool.false_eq, Bool.and_eq_false_iff, decide_eq_false_iff_not]
       first | exact Or.inl (by omega) | exact Or.inr (Or.inl (by omega)))

theorem cnt_succ (h : BitVec 64) (j : Nat) : addW (cnt h j) 0x001#12 = cnt h (j + 1) := by
  rw [addW_one, cnt, cnt]
  congr 1
  rw [BitVec.truncate_eq_setWidth, BitVec.setWidth_setWidth_of_le _ (by omega), BitVec.setWidth_eq,
    BitVec.ofNat_add, BitVec.add_assoc]

theorem revW_cnt (h : BitVec 64) (j : Nat) :
    revW (cnt h j) = (bswap32 (bswap32 (h.extractLsb' 32 32) + BitVec.ofNat 32 j)).zeroExtend 64 := by
  rw [revW_eq, cnt, BitVec.truncate_eq_setWidth, BitVec.setWidth_setWidth_of_le _ (by omega),
    BitVec.setWidth_eq]

/-- **Counter block `j`** as the generated terms build it from `h = read64 (iv + 8)` and
`l = read64 iv`. -/
theorem blk_ctrW (h l : BitVec 64) (j : Nat) :
    (zw h ||| (revW (cnt h j) <<< 32)) ++ (l.zeroExtend 128).truncate 64 = ctrW (h ++ l) j := by
  have e1 : (h ++ l).extractLsb' 96 32 = h.extractLsb' 32 32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi, show ¬ 96 + i < 64 by omega, show 96 + i - 64 = 32 + i by omega]
  rw [revW_cnt, ctrW, e1]
  generalize bswap32 (bswap32 (h.extractLsb' 32 32) + BitVec.ofNat 32 j) = t
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [zw, BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb', BitVec.truncate_eq_setWidth]
  by_cases h1 : i < 64
  · simp [h1, hi]
  · by_cases h2 : i - 64 < 32
    · simp [h1, h2, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega]
    · simp [h1, h2, show i - 64 < 64 by omega, show i - 64 - 32 = i - 96 by omega, show i - 96 < 64 by omega]

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainF.E256.Inv
/-! # Invariants of the enc-128 kernel (`aes_gcm_enc_256_kernel`, text offset 26064)

After the head the general registers are `g.r0` except the scratch registers `scr`; `REnv` says
what `g.r0` holds. `VEnv` is the vector part fixed from the head on: hash-key registers
`v12 … v17` and round keys `0 … 9` in `v18 … v27`.

* `At off k`: at the loop head (`+0x300`, text 26976) or the last batch (`+0x5c0`, text 27808),
  `k ≥ 4` blocks written, the last four (`k-4 … k-1`) in `v4 … v7` and not yet hashed, the
  counter blocks `k, k+1, k+2` in `v0 … v2` and the word of block `k+3` in `x9`/`x12`.
* `TailIn k`: at the tail (`+0x7c0`, text 28448), `k` blocks written and hashed, the AES states
  of the counter blocks `k … k+3` (before the last round key) in `v0 … v3`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.E256

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D AesGcmKdec AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

/-! ## The loop iteration's remaining outputs -/

theorem notin_mid {r : BitVec 5} (h1 : 12 ≤ r.toNat) (h2 : r.toNat < 32) (l : List (BitVec 5))
    (hl : ∀ x ∈ l, x.toNat < 12 ∨ 32 ≤ x.toNat) : r ∉ l :=
  fun hm => (hl r hm).elim (by omega) (by omega)

open E256L1Seg E256L2Seg in
theorem loop_rest (s : State) (pc : BitVec 64) (h l : BitVec 64) (j : Nat)
    (h11 : s.regs.regs 11#5 = zw h) (h10 : s.regs.regs 10#5 = l)
    (h12 : s.regs.regs 12#5 = cnt h (j + 3)) :
    let s' := runI iE256L2 (shlS (runI iE256L1 s) pc)
    s'.vregs.regs 0#5 = ctrW (h ++ l) (j + 4) ∧ s'.vregs.regs 1#5 = ctrW (h ++ l) (j + 5) ∧
    s'.vregs.regs 2#5 = ctrW (h ++ l) (j + 6) ∧
    s'.regs.regs 12#5 = cnt h (j + 7) ∧
    s'.regs.regs 9#5 = zw h ||| (revW (cnt h (j + 7)) <<< 32) ∧
    s'.regs.regs 0#5 = s.regs.regs 0#5 + 64#64 ∧
    s'.regs.regs 2#5 = s.regs.regs 2#5 + 64#64 ∧
    s'.pstate = (AddWithCarry64 (s.regs.regs 0#5 + 64#64) (~~~(s.regs.regs 5#5)) true).2 ∧
    s'.mem = writeBlocks s.mem (s.regs.regs 2#5) (fun i => s'.vregs.regs (BitVec.ofNat 5 (4 + i))) 4 ∧
    s'.sp = s.sp ∧
    (∀ r, r ∉ scr → s'.regs.regs r = s.regs.regs r) ∧
    (∀ r : BitVec 5, 12 ≤ r.toNat → r.toNat < 32 → s'.vregs.regs r = s.vregs.regs r) := by
  intro s'
  have e : ∀ i, ctrW (h ++ l) i = (zw h ||| (revW (cnt h i) <<< 32)) ++ (l.zeroExtend 128).truncate 64 :=
    fun i => (blk_ctrW h l i).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e]; simp only [s', E256L2Seg.out_v0, shlS_regs, E256L1Seg.out_x9, E256L1Seg.out_x10,
      E256L1Seg.out_x11, E256L1Seg.out_x12, h11,
      h10, h12, cnt_succ]
  · rw [e]; simp only [s', E256L2Seg.out_v1, shlS_regs, E256L1Seg.out_x11, E256L1Seg.out_x12,
      E256L1Seg.out_x10, h11, h10, h12, cnt_succ]
  · rw [e]; simp only [s', E256L2Seg.out_v2, shlS_regs, E256L1Seg.out_x11, E256L1Seg.out_x12,
      E256L1Seg.out_x10, h11, h10, h12, cnt_succ]
  · simp only [s', E256L2Seg.out_x12, shlS_regs, E256L1Seg.out_x12, h12, cnt_succ]
  · simp only [s', E256L2Seg.out_x9, shlS_regs, E256L1Seg.out_x11, E256L1Seg.out_x12, h11, h12,
      cnt_succ]
  · simp only [s', E256L2Seg.out_x0, shlS_regs, E256L1Seg.out_x0]; rfl
  · simp only [s', E256L2Seg.out_x2, shlS_regs, E256L1Seg.out_x2, BitVec.add_assoc,
      BitVec.reduceAdd]
  · simp only [s', E256L2Seg.out_flags, shlS_regs, E256L1Seg.out_x0, E256L1Seg.out_x5]; rfl
  · simp only [s', E256L2Seg.out_mem, E256L2Seg.out_v4, E256L2Seg.out_v5, E256L2Seg.out_v6,
      E256L2Seg.out_v7, shlS_regs, shlS_mem, E256L1Seg.out_mem, E256L1Seg.out_x2, writeBlocks,
      BitVec.add_assoc, BitVec.reduceAdd, BitVec.reduceOfNat, Nat.reduceMul, Nat.reduceAdd,
      BitVec.add_zero]
  · simp only [s', (E256L2Seg.agree _).sp, shlS_sp, (E256L1Seg.agree _).sp]
  · intro r hr
    have hr' : ∀ x ∈ [0#5, 2#5, 6#5, 7#5, 9#5, 12#5, 19#5, 20#5, 21#5, 22#5, 23#5, 24#5], r ≠ x :=
      fun x hx e => hr (e ▸ hx)
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hr'
    obtain ⟨a0, a2, a6, a7, a9, a12, a19, a20, a21, a22, a23, a24⟩ := hr'
    simp only [s']
    rw [E256L2Seg.x_keep _ r (by simp [a0, a2, a6, a7, a9, a12, a19, a20, a21, a22, a23, a24]), shlS_regs,
      E256L1Seg.x_keep _ r (by simp [a0, a2, a6, a7, a9, a12, a19, a20, a21, a22, a23, a24])]
  · intro r h1 h2
    have h8 : r ≠ 8#5 := fun e => by subst e; simp at h1
    simp only [s']
    rw [E256L2Seg.v_keep _ r (notin_mid h1 h2 _ (by decide)), shlS_vregs, if_neg h8,
      E256L1Seg.v_keep _ r (notin_mid h1 h2 _ (by decide))]

end AesGcmPlain.E256
end

section
-- module Solutions.AesGcmDebianAllPlainF.E256.Loop
/-! # The main loop of the enc-128 kernel (`+0x300 … +0x5bc`)

`loop_step`: one iteration (four blocks encrypted and written, the previous four hashed), the back
branch included; `loop_run`: from the loop head to the last batch `+0x5c0` with `4 B` blocks
written. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.E256

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmKdec AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}
  {R : BitVec 5 → BitVec 64}

theorem shlS_al (s : State) (pc : BitVec 64) : (shlS s pc).spAligned = s.spAligned := rfl

theorem sl_shl434 : Slice 27468 [0x5f785508#32] := by unfold Slice; decide +kernel
theorem rel_shl434 : opensslDebianAesGcmAllText.relocAt? 27468 = none := by decide +kernel

/-- The registers of `g.r0` read in a state that keeps them. -/
theorem xo_of {s : State} (h : ∀ r, r ∉ scr → s.regs.regs r = g.r0 r) (r : BitVec 5)
    (hr : r ∉ scr := by decide) : s.regs.regs r = g.r0 r := h r hr

/-- **One iteration of the main loop**, back branch included. -/
theorem loop_step_pg_oai {cpu : V2.Cpu} (hP : opensslDebianAesGcmAllLib.Placeable pl) (L : Layout g m0)
    (E : REnv g m0 R) {s : State} {k : Nat} (I : At pl ex g m0 26976 k s) (hk : k + 4 ≤ 4 * nB g)
    (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s
      (At pl ex g m0 (if k + 4 < 4 * nB g then 26976 else 27808) (k + 4)) := by
  have hb := L.bound
  have hk4 := I.k4
  have hBN : 4 * nB g + 1 ≤ g.N := by unfold nB at hk ⊢; omega
  have hkN : k + 4 ≤ g.N := by omega
  have e0 : s.regs.regs 0#5 = g.inp + BitVec.ofNat 64 (16 * k) := I.x0
  have e2 : s.regs.regs 2#5 = g.out + BitVec.ofNat 64 (16 * k) := I.x2
  have e5 : s.regs.regs 5#5 = g.inp + BitVec.ofNat 64 (64 * nB g) := (xo_of I.xo 5#5).trans E.r5
  have e10 : s.regs.regs 10#5 = lo g.c0 := (xo_of I.xo 10#5).trans E.r10
  have e11 : s.regs.regs 11#5 = zw (hi g.c0) := (xo_of I.xo 11#5).trans E.r11
  have ek : kx s = rk g m0 14 := by
    unfold kx; rw [xo_of I.xo 13#5, xo_of I.xo 14#5]; exact E.r1314
  have hrk : ∀ i, i < 14 → rkv s i = rk g m0 i := fun i hi => I.venv.k i hi
  -- L1
  refine reachE256L1 hP s _ I.run I.code I.pc I.al ?_ fun hrun1 hpc1 hCL1 hsp1 hmono1 => ?_
  · show Rd s.mem (s.regs.regs 0#5) 64
    intro a len hl
    rw [e0, add_add_ofNat_pg]
    exact (I.mem.mono _ _).1 (canRead_slice_pg L.inR _ _ (by rw [L.xLen]; omega))
  -- shl
  refine reach_shl hcpu hP sl_shl434 (by decide) (by decide) rel_shl434 hrun1 hCL1 hpc1 ?_
  -- L2
  have m1 : (runI iE256L1 s).mem = s.mem := E256L1Seg.out_mem s
  refine reachE256L2 hP _ _ (by rw [shlS_status]; exact hrun1) (by rw [shlS_mem]; exact hCL1)
    (shlS_pc _ _) (by rw [shlS_al, spAligned_of_sp_pg hsp1]; exact I.al) ?_
    fun hrun2 hpc2 hCL2 hsp2 hmono2 => ?_
  · rw [baseVal.eq_1, shlS_mem, shlS_regs, m1, E256L1Seg.out_x2]
    intro a len hl
    rw [e2, add_add_ofNat_pg]
    exact (I.mem.mono _ _).2 (L.outW _ _ (by omega))
  -- the results of the iteration
  have hct := loop_ct s (pl.base + BitVec.ofNat 64 (27468 + 4))
  have hr := loop_rest s (pl.base + BitVec.ofNat 64 (27468 + 4)) (hi g.c0) (lo g.c0) k e11 e10 I.x12
  have hg := loop_ghash g.H s (pl.base + BitVec.ofNat 64 (27468 + 4)) I.venv.h
  simp only at hct hr
  generalize hs' : runI iE256L2 (shlS (runI iE256L1 s) (pl.base + BitVec.ofNat 64 (27468 + 4))) = s'
    at hrun2 hpc2 hCL2 hsp2 hmono2 hct hr hg ⊢
  obtain ⟨r0, r1, r2, r12, r9, rx0, rx2, rf, rm, rsp, rxo, rvo⟩ := hr
  have hc0 : hi g.c0 ++ lo g.c0 = g.c0 := hi_lo_self g.c0
  rw [hc0] at r0 r1 r2
  -- output blocks
  have blk : ∀ i, i < 4 → leBytes 16 (s'.vregs.regs (BitVec.ofNat 5 (4 + i))) =
      (g.y.drop (16 * (k + i))).take 16 := by
    have c3 : s.regs.regs 9#5 ++ s.regs.regs 10#5 = ctrW g.c0 (k + 3) := by
      have := blk_ctrW (hi g.c0) (lo g.c0) (k + 3)
      rw [tz, hc0] at this
      rw [I.x9, e10, this]
    have pin_eq : ∀ i, pin s i = s.mem.read128 (g.inp + BitVec.ofNat 64 (16 * (k + i))) := by
      intro i; unfold pin; rw [e0, add_add_ofNat_pg, Nat.mul_add]
    intro i hi'
    have hcb : ∀ c, s'.vregs.regs (BitVec.ofNat 5 (4 + i)) = pin s i ^^^ kx s ^^^ aesPre 14 (rkv s) c →
        c = ctrW g.c0 (k + i) → leBytes 16 (s'.vregs.regs (BitVec.ofNat 5 (4 + i))) =
          (g.y.drop (16 * (k + i))).take 16 := fun c h hc => by
      rw [h, pin_eq, ek, hc]
      exact out_block_pg L E I.mem (k + i) (by omega) (by omega) (rkv s) hrk
    obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    · exact hcb _ hct.1 (I.ctr 0 (by decide))
    · exact hcb _ hct.2.1 (I.ctr 1 (by decide))
    · exact hcb _ hct.2.2.1 (I.ctr 2 (by decide))
    · exact hcb _ hct.2.2.2 c3
  have mem' : MemAt g m0 s'.mem (k + 4) :=
    memAt_wb_pg L I.mem hkN _ (by rw [rm, e2]) blk
  -- the back branch
  have hpc' : s'.pc = pl.base + BitVec.ofNat 64 27804 := hpc2
  refine br_6cc hP s' _ hrun2 hCL2 hpc' _ _ rf ?_
  have a : s.regs.regs 0#5 + 64#64 = g.inp + BitVec.ofNat 64 (16 * (k + 4)) := by
    rw [e0, show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, add_add_ofNat_pg, Nat.mul_add]
  have hcond : ((s.regs.regs 0#5 + 64#64).toInt < (s.regs.regs 5#5).toInt) = (k + 4 < 4 * nB g) := by
    have hs := L.hsigned
    rw [a, e5, toInt_off _ _ (by omega), toInt_off _ _ (by omega)]
    apply propext; omega
  refine Reach.done_pg ?_
  refine
    { pc := ?_, run := hrun2, code := hCL2, al := ?_, sp := ?_, x0 := ?_, x2 := ?_, xo := ?_,
      x12 := ?_, x9 := ?_, venv := ?_, ctr := ?_, ct := ?_, v11 := ?_, k4 := by omega,
      kB := hk, kd := Nat.dvd_add I.kd (dvd_refl 4), mem := mem' }
  · show pl.base + BitVec.ofNat 64 (if _ then 26976 else 27808) = _
    simp only [hcond]
  · refine (spAligned_of_sp_pg (s := s) ?_).trans I.al
    show s'.sp = s.sp; rw [hsp2, shlS_sp, hsp1]
  · show s'.sp = g.sp0
    rw [rsp]; exact I.sp
  · show s'.regs.regs 0#5 = _
    rw [rx0, a]
  · show s'.regs.regs 2#5 = _
    rw [rx2, e2, show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, add_add_ofNat_pg, Nat.mul_add]
  · intro r hr'
    show s'.regs.regs r = _
    rw [rxo r hr']; exact I.xo r hr'
  · show s'.regs.regs 12#5 = _
    rw [r12]
  · show s'.regs.regs 9#5 = _
    rw [r9]
  · show VEnv g m0 s'.vregs.regs
    have V := I.venv
    have ev : ∀ j : Nat, 12 ≤ j → j < 32 → s'.vregs.regs (BitVec.ofNat 5 j) =
        s.vregs.regs (BitVec.ofNat 5 j) := fun j h1 h2 =>
      rvo _ (by rw [BitVec.toNat_ofNat]; omega) (by rw [BitVec.toNat_ofNat]; omega)
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun j hj => ?_⟩
    · rw [ev 12 (by decide) (by decide)]; exact V.h.h1
    · rw [ev 13 (by decide) (by decide)]; exact V.h.h2
    · rw [ev 14 (by decide) (by decide)]; exact V.h.h3
    · rw [ev 15 (by decide) (by decide)]; exact V.h.h4
    · rw [ev 16 (by decide) (by decide)]; exact V.h.m12
    · rw [ev 17 (by decide) (by decide)]; exact V.h.m34
    · rw [ev (18 + j) (by omega) (by omega)]; exact V.k j hj
  · intro j hj
    show s'.vregs.regs _ = _
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    · rw [r0]
    · rw [r1]
    · rw [r2]
  · intro j hj
    show leBytes 16 (s'.vregs.regs _) = _
    rw [blk j hj, show k + 4 - 4 + j = k + j by omega]
  · show s'.vregs.regs 11#5 = _
    rw [hg, I.v11, blkOf_bytes, blkOf_bytes, blkOf_bytes, blkOf_bytes]
    have := acc_step_pg L true (k - 4) 4 (by omega)
      (fun i => blockOfBytes (leBytes 16 (s.vregs.regs (BitVec.ofNat 5 (4 + i)))))
      (fun i hi' => by
        rw [I.ct i hi']; simp only [LG.hx, if_true])
    rw [show k + 4 - 4 = k - 4 + 4 by omega, ← this]
    rfl

end

end AesGcmPlain.E256
end

theorem solution : type_of% @AesGcmPlain.E256.loop_step_pg_oai := @AesGcmPlain.E256.loop_step_pg_oai
