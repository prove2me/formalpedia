-- Prove2me | solution 1 for AesGcmKdw.front_run_dd
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T04:13:35.600166+00:00
-- url     : https://prove2.me/submissions/ce1cc0ab-8e30-484f-85c6-20fea0484104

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
import Definitions.hex_ac.hex_4e.Def_KdwD000
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Theorems.hex_46.hex_4f.Thm_AesGcmAllFw_Reach_done_dd
import Theorems.hex_02.hex_8f.Thm_AesGcmAllFw_add_add_ofNat_dd
import Theorems.hex_19.hex_4a.Thm_AesGcmAllFw_canRead_slice_dd
import Theorems.hex_07.hex_3d.Thm_AesGcmKdw_aes10_gctr_dd
import Theorems.hex_81.hex_53.Thm_AesGcmKdw_at_of_load_dd
import Theorems.hex_ff.hex_27.Thm_AesGcmKdw_reachHead_dd

section
-- module Solutions.AesGcmDebianAllKdecC.Fw.Pieces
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
-- module Solutions.AesGcmDebianAllKdecC.Fw.MkS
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
-- module Solutions.AesGcmDebianAllKdecC.Fw.Int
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
-- module Solutions.AesGcmDebianAllKdecC.Fw.Vec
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

theorem ext8_eq (vm vn : BitVec 128) : ((vm ++ vn) >>> (8 * 8)).truncate 128 = lo vm ++ hi vn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, lo, hi, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllKdecC.Ghash.Math
/-! # The code's Karatsuba products and reduction, in terms of `clmul`, `montReduce` and `•` -/

namespace AesGcmGh

open AesGcmDebian Polynomial AesGcmAllFw

/-! ## `polyMul` -/

/-! ## `montReduce` is linear -/

/-! ## The Karatsuba form of a 256-bit product -/

/-! ## The field -/

/-! ## Products against the twisted table -/

/-! ## GHASH -/

theorem G_nil (H Y : BitVec 128) : G H Y [] = Y := rfl

end AesGcmGh
end

section
-- module Solutions.AesGcmDebianAllKdecC.Base.Ctr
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

theorem rev32q_rev32q (v : BitVec 128) : rev32q (rev32q v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [rev32q, bswap32, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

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

end AesGcmKdec
end

section
-- module Solutions.AesGcmDebianAllKdecC.Fw.Exec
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
-- module Solutions.AesGcmDebianAllKdecC.Fw.Program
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
-- module Solutions.AesGcmDebianAllKdecC.Run
/-! # A block executor

`eff i s` is the effect of the instruction `i` when its memory accesses are permitted (`Ok i s`).
`chain` runs a list of instructions by evaluation. -/

set_option autoImplicit false

namespace AesGcmKdw

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw

theorem gate_of_ok {cpu : V2.Cpu} (hcpu : CpuHas kdBits cpu) {is : List Instr}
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

theorem one_ldp_post {B : List (BitVec 5)} {d : BitVec 5 → Nat} (a b n : BitVec 5) (off : BitVec 64)
    (hn : n ∈ B) (h31 : n ≠ 31#5) :
    One B (.ldpSimd .Q128 a b (.PostIndex (.gpr n) off)) d (upd d n (d n + off.toNat))
      [⟨some n, d n, 16, false⟩, ⟨some n, d n + 16, 16, false⟩] := by
  intro s0 s r hp
  refine ⟨⟨rfl, perm_rd r (hp _ (List.mem_cons_self ..)) (readGpr_base r hn h31),
    perm_rd r (hp _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))) ?_⟩, ?_⟩
  · show s.readReg64 (.gpr n) + 16#64 = _
    rw [readGpr_base r hn h31, BitVec.add_assoc, BitVec.ofNat_add (d n) 16]
  · exact rel_of (rel_write r hn h31 off) rfl rfl (Mono.refl _)

theorem one_stp_post {B : List (BitVec 5)} {d : BitVec 5 → Nat} (a b n : BitVec 5) (off : BitVec 64)
    (hn : n ∈ B) (h31 : n ≠ 31#5) :
    One B (.stpSimd .Q128 a b (.PostIndex (.gpr n) off)) d (upd d n (d n + off.toNat))
      [⟨some n, d n, 16, true⟩, ⟨some n, d n + 16, 16, true⟩] := by
  intro s0 s r hp
  refine ⟨⟨rfl, perm_wr r (hp _ (List.mem_cons_self ..)) (readGpr_base r hn h31),
    perm_wr r (hp _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))) ?_⟩, ?_⟩
  · show s.readReg64 (.gpr n) + 16#64 = _
    rw [readGpr_base r hn h31, BitVec.add_assoc, BitVec.ofNat_add (d n) 16]
  · have r1 : Rel B s0 d (s.setMem ((s.mem.write128 (s.readReg64 (.gpr n)) (s.readVReg128 a)).write128
        (s.readReg64 (.gpr n) + 16#64) (s.readVReg128 b))) :=
      rel_of r rfl rfl (Mono.trans (mono_write128 _ _ _) (mono_write128 _ _ _))
    exact rel_of (rel_write r1 hn h31 off) rfl rfl (Mono.refl _)

theorem Rd.perm {s : State} {b : Option (BitVec 5)} {o len n : Nat} (h : Rd s.mem (baseVal s b) n)
    (hl : o + len ≤ n) : Perm0 s ⟨b, o, len, false⟩ := h o len hl

theorem Wr.perm {s : State} {b : Option (BitVec 5)} {o len n : Nat} (h : Wr s.mem (baseVal s b) n)
    (hl : o + len ≤ n) : Perm0 s ⟨b, o, len, true⟩ := h o len hl

theorem rel_self (B : List (BitVec 5)) (s : State) (h : s.spAligned = true) :
    Rel B s (fun _ => 0) s :=
  ⟨fun _ _ => by simp, rfl, h, Mono.refl _⟩

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianAllKdecC.Run2
/-! # Running segments up to a continuation, and the branches -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmKdw

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw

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
theorem reach_block' {cpu : V2.Cpu} (hcpu : CpuHas kdBits cpu) {pl : Placement} {ex : String → Option (State → State)}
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
    (k : Reach cpu p { s with pc := if ConditionHolds c s.pstate then s.pc + off else s.pc + 4#64 } Q)
    (hcpu : CpuHas kdBits cpu := by assumption) :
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

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianAllKdecC.Branches
/-! Generated by `gen/branches.py`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmKdw
open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw

theorem sl_31c : Slice 36604 [1409304106#32] := by unfold Slice; decide +kernel
theorem br_31c {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 36604)
    (a b : BitVec 64) (hf : s.pstate = (AddWithCarry64 a (~~~b) true).2)
    (k : Reach cpu (P pl ex)
      { s with pc := pl.base + BitVec.ofNat 64 (if b.toInt ≤ a.toInt then 38848 else 36608) } Q)
    (hcpu : CpuHas kdBits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  have f := fetch1 (ex := ex) hP sl_31c (i := .bCond (Arm64.CondCode.GE) 0x00000000000008c4#64) (by decide +kernel) (by omega)
    (by omega) (by decide +kernel) hCL
  rw [← hpc] at f
  refine reach_bcond hrun f ?_
  have e : (if ConditionHolds .GE s.pstate then s.pc + 0x00000000000008c4#64 else s.pc + 4#64) =
      pl.base + BitVec.ofNat 64 (if b.toInt ≤ a.toInt then 38848 else 36608) := by
    rw [hf, cond_ge, hpc]
    by_cases h : b.toInt ≤ a.toInt
    · simp only [h, decide_true, if_true]
      have e : pl.base + BitVec.ofNat 64 36604 + 0x00000000000008c4#64 = pl.base + BitVec.ofNat 64 38848 := by
        rw [BitVec.add_assoc, show BitVec.ofNat 64 36604 + 0x00000000000008c4#64 = BitVec.ofNat 64 38848 by decide]
      exact e
    · simp only [h, decide_false, if_false, Bool.false_eq_true]
      rw [show (4#64) = BitVec.ofNat 64 4 from rfl, pc_add]
  rw [e]
  exact k

theorem sl_38c : Slice 36716 [1409295210#32] := by unfold Slice; decide +kernel
theorem br_38c {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 36716)
    (a b : BitVec 64) (hf : s.pstate = (AddWithCarry64 a (~~~b) true).2)
    (k : Reach cpu (P pl ex)
      { s with pc := pl.base + BitVec.ofNat 64 (if b.toInt ≤ a.toInt then 37848 else 36720) } Q)
    (hcpu : CpuHas kdBits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  have f := fetch1 (ex := ex) hP sl_38c (i := .bCond (Arm64.CondCode.GE) 0x000000000000046c#64) (by decide +kernel) (by omega)
    (by omega) (by decide +kernel) hCL
  rw [← hpc] at f
  refine reach_bcond hrun f ?_
  have e : (if ConditionHolds .GE s.pstate then s.pc + 0x000000000000046c#64 else s.pc + 4#64) =
      pl.base + BitVec.ofNat 64 (if b.toInt ≤ a.toInt then 37848 else 36720) := by
    rw [hf, cond_ge, hpc]
    by_cases h : b.toInt ≤ a.toInt
    · simp only [h, decide_true, if_true]
      have e : pl.base + BitVec.ofNat 64 36716 + 0x000000000000046c#64 = pl.base + BitVec.ofNat 64 37848 := by
        rw [BitVec.add_assoc, show BitVec.ofNat 64 36716 + 0x000000000000046c#64 = BitVec.ofNat 64 37848 by decide]
      exact e
    · simp only [h, decide_false, if_false, Bool.false_eq_true]
      rw [show (4#64) = BitVec.ofNat 64 4 from rfl, pc_add]
  rw [e]
  exact k

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianAllKdecC.SimApp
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
-- module Solutions.AesGcmDebianAllKdecC.Ops
/-! # Named vector operations, definitionally what the semantics computes

The register results of a straight-line segment are written with these, so that the chunk lemmas
hold by `rfl`.  The `*_eq` lemmas turn them into `lo`/`hi`/`pm` form. -/

set_option autoImplicit false

namespace AesGcmKdw

open Arm64 AesGcmAllFw

theorem ext8_lohi (n m : BitVec 128) : ext8 n m = lo m ++ hi n := ext8_eq m n

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianAllKdecC.Sym2
/-! # The symbolic executor, extended with the integer and lane instructions of the prologue,
the tail and the end of the unroll8 kernels (a copy of `Sym.lean` in namespace `AesGcmKdw.T`). -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 100000

namespace AesGcmKdw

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

theorem sound1 {i : Instr} {s0 s : State} {σ σ' : SSt} (hs : sstep i σ = some σ')
    (h : Agree s0 s σ) : Agree s0 (eff i s) σ' := by
  have hx : ∀ n, n ≠ 31#5 → s.readReg64 (.gpr n) = (σ.x n).den s0 := fun n hn => by
    rw [AesGcmAllFw.readGpr_eq s n hn]; exact h.x n
  unfold sstep at hs
  split at hs
  all_goals (try split at hs)
  all_goals (try split at hs)
  all_goals (first | (cases hs; done) | skip)
  all_goals (simp only [Option.some.injEq] at hs; subst hs)
  -- BULLETS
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

theorem run_sound {s0 : State} : ∀ (is : List Instr) (s : State) (σ σ' : SSt),
    run is σ = some σ' → Agree s0 s σ → Agree s0 (runI is s) σ'
  | [], s, σ, σ', hr, h => by cases hr; exact h
  | i :: is, s, σ, σ', hr, h => by
    obtain ⟨σ1, h1, h2⟩ := Option.bind_eq_some_iff.mp hr
    exact run_sound is (eff i s) σ1 σ' h2 (sound1 h1 h)

theorem run_agree {is : List Instr} {σ : SSt} (hr : run is init = some σ) (s : State) :
    Agree s (runI is s) σ := run_sound is s init σ hr (agree_init s)

end T
end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianAllKdecC.HeadRegs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Head`
(function offsets 0x2c to 0x31c) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw.HeadSeg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw AesGcmKdw.T

theorem sym_ok : (T.run iHead T.init).isSome = true := by decide +kernel

theorem agree (s : State) : T.Agree s (runI iHead s) sym := by
  refine T.run_agree ?_ s
  have h := sym_ok
  unfold sym
  cases e : T.run iHead T.init with
  | none => rw [e] at h; cases h
  | some a => rfl

theorem sym_v0 : sym.v 0#5 = (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000080#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000080#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000060#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000060#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000040#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000040#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000020#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000020#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000000#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000000#64)) (.q .init (.reg 16#5))))))))))))))))))))) := by decide +kernel
theorem out_v0 (s : State) : (runI iHead s).vregs.regs 0#5 =
    (aese (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000080#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000080#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000060#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000060#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000040#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000040#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000020#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000020#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000000#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000000#64)) (Memory.read128 s.mem (s.regs.regs 16#5)))))))))))) := by
  rw [(agree s).v, sym_v0]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v1 : sym.v 1#5 = (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000080#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000080#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000060#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000060#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000040#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000040#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000020#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000020#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000000#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000000#64)) (.rev32 (.add4s (.rev32 (.q .init (.reg 16#5))) (.insX 1 (.lit (((0x0001#16).zeroExtend 64) <<< 32)) .zero)))))))))))))))))))))) := by decide +kernel
theorem out_v1 (s : State) : (runI iHead s).vregs.regs 1#5 =
    (aese (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000080#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000080#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000060#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000060#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000040#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000040#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000020#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000020#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000000#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000000#64)) (rev32s (add4s (rev32s (Memory.read128 s.mem (s.regs.regs 16#5))) (setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))))))))))))) := by
  rw [(agree s).v, sym_v1]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v2 : sym.v 2#5 = (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000080#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000080#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000060#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000060#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000040#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000040#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000020#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000020#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000000#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000000#64)) (.rev32 (.add4s (.add4s (.rev32 (.q .init (.reg 16#5))) (.insX 1 (.lit (((0x0001#16).zeroExtend 64) <<< 32)) .zero)) (.insX 1 (.lit (((0x0001#16).zeroExtend 64) <<< 32)) .zero)))))))))))))))))))))) := by decide +kernel
theorem out_v2 (s : State) : (runI iHead s).vregs.regs 2#5 =
    (aese (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000080#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000080#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000060#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000060#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000040#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000040#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000020#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000020#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000000#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000000#64)) (rev32s (add4s (add4s (rev32s (Memory.read128 s.mem (s.regs.regs 16#5))) (setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))) (setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))))))))))))) := by
  rw [(agree s).v, sym_v2]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v3 : sym.v 3#5 = (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000080#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000080#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000060#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000060#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000040#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000040#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000020#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000020#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000000#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000000#64)) (.rev32 (.add4s (.add4s (.add4s (.rev32 (.q .init (.reg 16#5))) (.insX 1 (.lit (((0x0001#16).zeroExtend 64) <<< 32)) .zero)) (.insX 1 (.lit (((0x0001#16).zeroExtend 64) <<< 32)) .zero)) (.insX 1 (.lit (((0x0001#16).zeroExtend 64) <<< 32)) .zero)))))))))))))))))))))) := by decide +kernel
theorem out_v3 (s : State) : (runI iHead s).vregs.regs 3#5 =
    (aese (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000080#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000080#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000060#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000060#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000040#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000040#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000020#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000020#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000000#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000000#64)) (rev32s (add4s (add4s (add4s (rev32s (Memory.read128 s.mem (s.regs.regs 16#5))) (setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))) (setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))) (setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))))))))))))) := by
  rw [(agree s).v, sym_v3]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v4 : sym.v 4#5 = (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000080#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000080#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000060#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000060#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000040#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000040#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000020#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000020#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000000#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000000#64)) (.rev32 (.add4s (.add4s (.add4s (.add4s (.rev32 (.q .init (.reg 16#5))) (.insX 1 (.lit (((0x0001#16).zeroExtend 64) <<< 32)) .zero)) (.insX 1 (.lit (((0x0001#16).zeroExtend 64) <<< 32)) .zero)) (.insX 1 (.lit (((0x0001#16).zeroExtend 64) <<< 32)) .zero)) (.insX 1 (.lit (((0x0001#16).zeroExtend 64) <<< 32)) .zero)))))))))))))))))))))) := by decide +kernel
theorem out_v4 (s : State) : (runI iHead s).vregs.regs 4#5 =
    (aese (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000080#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000080#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000060#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000060#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000040#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000040#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000020#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000020#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000000#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000000#64)) (rev32s (add4s (add4s (add4s (add4s (rev32s (Memory.read128 s.mem (s.regs.regs 16#5))) (setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))) (setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))) (setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))) (setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))))))))))))) := by
  rw [(agree s).v, sym_v4]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v5 : sym.v 5#5 = (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000080#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000080#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000060#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000060#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000040#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000040#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000020#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000020#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000000#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000000#64)) (.rev32 (.add4s (.add4s (.add4s (.add4s (.add4s (.rev32 (.q .init (.reg 16#5))) (.insX 1 (.lit (((0x0001#16).zeroExtend 64) <<< 32)) .zero)) (.insX 1 (.lit (((0x0001#16).zeroExtend 64) <<< 32)) .zero)) (.insX 1 (.lit (((0x0001#16).zeroExtend 64) <<< 32)) .zero)) (.insX 1 (.lit (((0x0001#16).zeroExtend 64) <<< 32)) .zero)) (.insX 1 (.lit (((0x0001#16).zeroExtend 64) <<< 32)) .zero)))))))))))))))))))))) := by decide +kernel
theorem out_v5 (s : State) : (runI iHead s).vregs.regs 5#5 =
    (aese (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000080#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000080#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000060#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000060#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000040#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000040#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000020#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000020#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000000#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000000#64)) (rev32s (add4s (add4s (add4s (add4s (add4s (rev32s (Memory.read128 s.mem (s.regs.regs 16#5))) (setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))) (setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))) (setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))) (setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))) (setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))))))))))))) := by
  rw [(agree s).v, sym_v5]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v6 : sym.v 6#5 = (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000080#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000080#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000060#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000060#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000040#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000040#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000020#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000020#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000000#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000000#64)) (.rev32 (.add4s (.add4s (.add4s (.add4s (.add4s (.add4s (.rev32 (.q .init (.reg 16#5))) (.insX 1 (.lit (((0x0001#16).zeroExtend 64) <<< 32)) .zero)) (.insX 1 (.lit (((0x0001#16).zeroExtend 64) <<< 32)) .zero)) (.insX 1 (.lit (((0x0001#16).zeroExtend 64) <<< 32)) .zero)) (.insX 1 (.lit (((0x0001#16).zeroExtend 64) <<< 32)) .zero)) (.insX 1 (.lit (((0x0001#16).zeroExtend 64) <<< 32)) .zero)) (.insX 1 (.lit (((0x0001#16).zeroExtend 64) <<< 32)) .zero)))))))))))))))))))))) := by decide +kernel
theorem out_v6 (s : State) : (runI iHead s).vregs.regs 6#5 =
    (aese (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000080#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000080#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000060#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000060#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000040#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000040#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000020#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000020#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000000#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000000#64)) (rev32s (add4s (add4s (add4s (add4s (add4s (add4s (rev32s (Memory.read128 s.mem (s.regs.regs 16#5))) (setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))) (setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))) (setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))) (setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))) (setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))) (setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))))))))))))) := by
  rw [(agree s).v, sym_v6]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v7 : sym.v 7#5 = (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000080#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000080#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000060#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000060#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000040#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000040#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000020#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000020#64)) (.mc (.aese (.q .init (.add (.add (.reg 8#5) 0x0000000000000000#64) 16#64)) (.mc (.aese (.q .init (.add (.reg 8#5) 0x0000000000000000#64)) (.rev32 (.add4s (.add4s (.add4s (.add4s (.add4s (.add4s (.add4s (.rev32 (.q .init (.reg 16#5))) (.insX 1 (.lit (((0x0001#16).zeroExtend 64) <<< 32)) .zero)) (.insX 1 (.lit (((0x0001#16).zeroExtend 64) <<< 32)) .zero)) (.insX 1 (.lit (((0x0001#16).zeroExtend 64) <<< 32)) .zero)) (.insX 1 (.lit (((0x0001#16).zeroExtend 64) <<< 32)) .zero)) (.insX 1 (.lit (((0x0001#16).zeroExtend 64) <<< 32)) .zero)) (.insX 1 (.lit (((0x0001#16).zeroExtend 64) <<< 32)) .zero)) (.insX 1 (.lit (((0x0001#16).zeroExtend 64) <<< 32)) .zero)))))))))))))))))))))) := by decide +kernel
theorem out_v7 (s : State) : (runI iHead s).vregs.regs 7#5 =
    (aese (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000080#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000080#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000060#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000060#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000040#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000040#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000020#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000020#64)) (rnd (Memory.read128 s.mem (((s.regs.regs 8#5) + 0x0000000000000000#64) + 16#64)) (rnd (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x0000000000000000#64)) (rev32s (add4s (add4s (add4s (add4s (add4s (add4s (add4s (rev32s (Memory.read128 s.mem (s.regs.regs 16#5))) (setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))) (setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))) (setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))) (setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))) (setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))) (setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))) (setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))))))))))))))) := by
  rw [(agree s).v, sym_v7]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v19 : sym.v 19#5 = (.rev64 (.ext8 (.q .init (.reg 3#5)) (.q .init (.reg 3#5)))) := by decide +kernel
theorem out_v19 (s : State) : (runI iHead s).vregs.regs 19#5 =
    (AesGcmAllFw.rev64 (ext8 (Memory.read128 s.mem (s.regs.regs 3#5)) (Memory.read128 s.mem (s.regs.regs 3#5)))) := by
  rw [(agree s).v, sym_v19]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v27 : sym.v 27#5 = (.q .init (.add (.reg 8#5) 0x00000000000000a0#64)) := by decide +kernel
theorem out_v27 (s : State) : (runI iHead s).vregs.regs 27#5 =
    (Memory.read128 s.mem ((s.regs.regs 8#5) + 0x00000000000000a0#64)) := by
  rw [(agree s).v, sym_v27]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v30 : sym.v 30#5 = (.add4s (.add4s (.add4s (.add4s (.add4s (.add4s (.add4s (.add4s (.rev32 (.q .init (.reg 16#5))) (.insX 1 (.lit (((0x0001#16).zeroExtend 64) <<< 32)) .zero)) (.insX 1 (.lit (((0x0001#16).zeroExtend 64) <<< 32)) .zero)) (.insX 1 (.lit (((0x0001#16).zeroExtend 64) <<< 32)) .zero)) (.insX 1 (.lit (((0x0001#16).zeroExtend 64) <<< 32)) .zero)) (.insX 1 (.lit (((0x0001#16).zeroExtend 64) <<< 32)) .zero)) (.insX 1 (.lit (((0x0001#16).zeroExtend 64) <<< 32)) .zero)) (.insX 1 (.lit (((0x0001#16).zeroExtend 64) <<< 32)) .zero)) (.insX 1 (.lit (((0x0001#16).zeroExtend 64) <<< 32)) .zero)) := by decide +kernel
theorem out_v30 (s : State) : (runI iHead s).vregs.regs 30#5 =
    (add4s (add4s (add4s (add4s (add4s (add4s (add4s (add4s (rev32s (Memory.read128 s.mem (s.regs.regs 16#5))) (setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))) (setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))) (setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))) (setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))) (setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))) (setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))) (setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))) (setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128)))) := by
  rw [(agree s).v, sym_v30]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v31 : sym.v 31#5 = (.insX 1 (.lit (((0x0001#16).zeroExtend 64) <<< 32)) .zero) := by decide +kernel
theorem out_v31 (s : State) : (runI iHead s).vregs.regs 31#5 =
    (setLane (0#128) 1 ((((((0x0001#16).zeroExtend 64) <<< 32)).zeroExtend 128) &&& ((1#128 <<< 64) - 1#128))) := by
  rw [(agree s).v, sym_v31]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x0 : sym.x 0#5 = (.reg 0#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x0 (s : State) : (runI iHead s).regs.regs 0#5 =
    (s.regs.regs 0#5) := by
  rw [(agree s).x, sym_x0]; simp only [T.A.den]

theorem sym_x1 : sym.x 1#5 = (.reg 1#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x1 (s : State) : (runI iHead s).regs.regs 1#5 =
    (s.regs.regs 1#5) := by
  rw [(agree s).x, sym_x1]; simp only [T.A.den]

theorem sym_x2 : sym.x 2#5 = (.reg 2#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x2 (s : State) : (runI iHead s).regs.regs 2#5 =
    (s.regs.regs 2#5) := by
  rw [(agree s).x, sym_x2]; simp only [T.A.den]

theorem sym_x3 : sym.x 3#5 = (.reg 3#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x3 (s : State) : (runI iHead s).regs.regs 3#5 =
    (s.regs.regs 3#5) := by
  rw [(agree s).x, sym_x3]; simp only [T.A.den]

theorem sym_x4 : sym.x 4#5 = (.addr (.reg 0#5) (.lsr (.reg 1#5) 3)) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x4 (s : State) : (runI iHead s).regs.regs 4#5 =
    ((s.regs.regs 0#5) + ((s.regs.regs 1#5) >>> 3)) := by
  rw [(agree s).x, sym_x4]; simp only [T.A.den]

theorem sym_x5 : sym.x 5#5 = (.addr (.and (.sub (.reg 9#5) (.lit ((0x001#12).zeroExtend 64))) (.lit (0xffffffffffffff80#64))) (.reg 0#5)) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x5 (s : State) : (runI iHead s).regs.regs 5#5 =
    ((((s.regs.regs 9#5) - ((0x001#12).zeroExtend 64)) &&& (0xffffffffffffff80#64)) + (s.regs.regs 0#5)) := by
  rw [(agree s).x, sym_x5]; simp only [T.A.den]

theorem sym_x8 : sym.x 8#5 = (.reg 8#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x8 (s : State) : (runI iHead s).regs.regs 8#5 =
    (s.regs.regs 8#5) := by
  rw [(agree s).x, sym_x8]; simp only [T.A.den]

theorem sym_x9 : sym.x 9#5 = (.reg 9#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x9 (s : State) : (runI iHead s).regs.regs 9#5 =
    (s.regs.regs 9#5) := by
  rw [(agree s).x, sym_x9]; simp only [T.A.den]

theorem sym_x10 : sym.x 10#5 = (.add .sp ((0x040#12).zeroExtend 64)) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x10 (s : State) : (runI iHead s).regs.regs 10#5 =
    (s.sp + ((0x040#12).zeroExtend 64)) := by
  rw [(agree s).x, sym_x10]; simp only [T.A.den]

theorem sym_x16 : sym.x 16#5 = (.reg 16#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x16 (s : State) : (runI iHead s).regs.regs 16#5 =
    (s.regs.regs 16#5) := by
  rw [(agree s).x, sym_x16]; simp only [T.A.den]

theorem sym_m : sym.m = .init := by decide +kernel
theorem out_mem (s : State) : (runI iHead s).mem =
    s.mem := by
  rw [(agree s).m, sym_m]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_f : sym.f.map (fun p => decide (p.1 = (.reg 0#5) ∧ p.2 = (.addr (.and (.sub (.reg 9#5) (.lit ((0x001#12).zeroExtend 64))) (.lit (0xffffffffffffff80#64))) (.reg 0#5)))) = some true := by
  decide +kernel
theorem sym_f' : sym.f = some ((.reg 0#5), (.addr (.and (.sub (.reg 9#5) (.lit ((0x001#12).zeroExtend 64))) (.lit (0xffffffffffffff80#64))) (.reg 0#5))) := by
  have h := sym_f
  cases e : sym.f with
  | none => rw [e] at h; cases h
  | some p =>
    rw [e] at h
    simp only [Option.map_some, Option.some.injEq, decide_eq_true_eq] at h
    obtain ⟨p1, p2⟩ := p
    simp only at h
    rw [h.1, h.2]
theorem out_flags (s : State) : (runI iHead s).pstate =
    (AddWithCarry64 (s.regs.regs 0#5) (~~~((((s.regs.regs 9#5) - ((0x001#12).zeroExtend 64)) &&& (0xffffffffffffff80#64)) + (s.regs.regs 0#5))) true).2 := by
  rw [(agree s).f, sym_f']; simp only [T.flagsDen, T.A.den]

end AesGcmKdw.HeadSeg
end

section
-- module Solutions.AesGcmDebianAllKdecC.Fw.Mem
/-! # Loads and stores inside owned or read-only byte lists; stack regions

* `memRegion_split`, `memRegion_merge`: stack frames.
* `Readable m a bs`: the bytes of `bs` at `a` are readable and hold `bs` (from `a ↦ₛ bs` or
  `a ↦ᵣ bs`), with `read128_of`, `read64_of`, `read32_of`, `canRead_slice`.
* `sat_write128`, `sat_write64'`: a store inside owned bytes. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllFw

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
      show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat_dd,
      show 8 + (j - 8) = j by omega]

/-- A `read128` inside readable bytes, byte by byte. -/
theorem read128_of {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 16 ≤ bs.length) (j : Nat) (hj : j < 16) :
    (m.read128 (a + BitVec.ofNat 64 off)).extractLsb' (8 * j) 8 = bs[off + j]'(by omega) := by
  rw [read128_byte _ _ _ hj, add_add_ofNat_dd]
  exact (h (off + j) (by omega)).1

/-! ## Writing -/

theorem leBytes_getElem {w : Nat} (n : Nat) (v : BitVec w) (j : Nat)
    (hj : j < (leBytes n v).length) : (leBytes n v)[j] = v.extractLsb' (8 * j) 8 := by
  simp [leBytes]

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllKdecC.LoopMath
/-! # The segments' math against FIPS 197 and SP 800-38D

`rev32s`/`add4s`/`ctrN` are the counter `inc_32`; `aes10` is `encrypt`; `red8`/`accL`/`accH`/`accM`
over the table `htable H` are GHASH. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 AesGcmAllFw AesGcmGh Sp80038D Fips197

attribute [local irreducible] Arm64.Memory.read128 Arm64.polyMul

/-! ## Byte order -/

theorem revD_eq (d : BitVec 64) : AesGcmAllFw.revD d = byteRev64 d := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp [AesGcmAllFw.revD, List.range', -BitVec.getLsbD_eq_getElem]
  simp only [byteRev64, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp [-BitVec.getLsbD_eq_getElem]

/-- The register `swap64 (rev64 v)` is the GCM block of the bytes of `v`. -/
theorem swap_rev64 (v : BitVec 128) :
    swap64 (AesGcmAllFw.rev64 v) = blockOfBytes (leBytes 16 v) := by
  rw [AesGcmKdec.blockOfBytes_leBytes]
  unfold swap64 AesGcmAllFw.rev64
  rw [lo_append, hi_append, revD_eq, revD_eq]
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [byteRev64, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
    BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth]
  interval_cases i <;> simp [-BitVec.getLsbD_eq_getElem]

/-! ## The counter -/

theorem lane_rev (w : BitVec 32) :
    ((w &&& 255#32) <<< 24 ||| (w >>> 8 &&& 255#32) <<< 16 ||| (w >>> 16 &&& 255#32) <<< 8 |||
      w >>> 24 &&& 255#32) = AesGcmKdec.bswap32 w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [AesGcmKdec.bswap32, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp [-BitVec.getLsbD_eq_getElem]

theorem rev32s_eq (v : BitVec 128) : rev32s v = AesGcmKdec.rev32q v := by
  simp [rev32s, List.range']
  simp only [lane_rev]
  rfl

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

/-! ## The cipher -/

/-! ## The table -/

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianAllKdecC.LoopMem
/-! # Memory facts for the loop: 128-bit stores, reads of unchanged cells, the table layout -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197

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

/-- A 128-bit read of bytes known to be `(bs.drop off).take 16`. -/
theorem leBytes_read128 {m m' : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 16 ≤ bs.length)
    (hc : ∀ j, j < 16 → m'.cells (a + BitVec.ofNat 64 (off + j)) = m.cells (a + BitVec.ofNat 64 (off + j))) :
    leBytes 16 (m'.read128 (a + BitVec.ofNat 64 off)) = (bs.drop off).take 16 := by
  rw [read128_congr (m := m) (fun j hj => by rw [add_add_ofNat_dd]; exact hc j hj)]
  apply List.ext_getElem
  · simp [leBytes]; omega
  · intro j h1 h2
    have hj : j < 16 := by simpa [leBytes] using h1
    rw [leBytes_getElem, read128_of h off hn j hj]
    simp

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

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianAllKdecC.Wok
/-! # Stores keep the anonymous bit and never set `lazyFree`

`WOk m0 m`: every byte has the same `isAnon` bit in `m` as in `m0`, and a byte lazy-free in `m` was
lazy-free in `m0`.  Every store (`write8` and the wider ones built from it) preserves this, so it
holds between the entry memory and any memory reached by stores only. -/

set_option autoImplicit false

namespace AesGcmKdw

open Arm64 Arm64.Obj AesGcmAllFw

theorem WOk.refl (m : Memory) : WOk m m := ⟨fun _ => rfl, fun _ h => h⟩

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianAllKdecC.FrontHead
/-! # The head `+0x2c … +0x31c` of the dec-128 kernel in mathematical form (q500, `Front`)

Blocks `0 … 7` up to the last `AESE` (counters `ivec + j`), `v19` the byte-reversed `Xi`, the counter
`v30`, the increment `v31`, the round key 10 in `v27`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

open HeadSeg in
theorem head_aes (s : State) :
    let s' := runI iHead s
    s'.vregs.regs 0#5 = aese (rk s 9) (wst (rk s) (hcb s 0) 9) ∧
    s'.vregs.regs 1#5 = aese (rk s 9) (wst (rk s) (hcb s 1) 9) ∧
    s'.vregs.regs 2#5 = aese (rk s 9) (wst (rk s) (hcb s 2) 9) ∧
    s'.vregs.regs 3#5 = aese (rk s 9) (wst (rk s) (hcb s 3) 9) ∧
    s'.vregs.regs 4#5 = aese (rk s 9) (wst (rk s) (hcb s 4) 9) ∧
    s'.vregs.regs 5#5 = aese (rk s 9) (wst (rk s) (hcb s 5) 9) ∧
    s'.vregs.regs 6#5 = aese (rk s 9) (wst (rk s) (hcb s 6) 9) ∧
    s'.vregs.regs 7#5 = aese (rk s 9) (wst (rk s) (hcb s 7) 9) := by
  intro s'
  simp only [s', out_v0, out_v1, out_v2, out_v3, out_v4, out_v5, out_v6, out_v7]
  simp (config := { decide := true }) only [hcb, hctrN, hone, rk, wst, if_true, if_false,
    BitVec.add_assoc, BitVec.reduceAdd, BitVec.reduceOfNat, Nat.reduceMul, Nat.reduceSub,
    BitVec.add_zero, and_self]

open HeadSeg in
theorem head_misc (s : State) :
    let s' := runI iHead s
    s'.vregs.regs 30#5 = hctrN s 8 ∧ s'.vregs.regs 31#5 = hone ∧
    s'.vregs.regs 27#5 = rk s 10 ∧
    s'.vregs.regs 19#5 = AesGcmAllFw.rev64 (ext8 (s.mem.read128 (s.regs.regs 3#5))
      (s.mem.read128 (s.regs.regs 3#5))) ∧ s'.mem = s.mem := by
  intro s'
  simp only [s', out_v30, out_v31, out_v27, out_v19, out_mem]
  simp (config := { decide := true }) only [hctrN, hone, rk, BitVec.add_assoc, BitVec.reduceAdd,
    BitVec.reduceOfNat, Nat.reduceMul, and_self]

/-! ## The head's values as counters, keystream and `Xi` -/

theorem hone_eq : hone = oneTop := by
  unfold hone oneTop setLane
  decide

theorem addTop_zero (w : BitVec 128) : AesGcmKdec.addTop 0#32 w = w := by
  unfold AesGcmKdec.addTop
  rw [BitVec.add_zero]
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h : i < 96
  · simp [h]
  · simp [h, hi', show 96 + (i - 96) = i by omega]
    intro _; omega

theorem rawCtr_zero (c0 : BitVec 128) : rawCtr c0 0 = rev32s c0 := by
  rw [rawCtr, rev32s_eq, show BitVec.ofNat 32 0 = 0#32 from rfl, addTop_zero]

theorem hctrN_raw (s : State) (c0 : BitVec 128) (h : s.mem.read128 (s.regs.regs 16#5) = c0) :
    ∀ n, hctrN s n = rawCtr c0 n
  | 0 => by rw [hctrN, h, rawCtr_zero]
  | n + 1 => by rw [hctrN, hctrN_raw s c0 h n, hone_eq, add4s_rawCtr]

theorem hcb_eq (s : State) (c0 : BitVec 128) (h : s.mem.read128 (s.regs.regs 16#5) = c0) (j : Nat) :
    hcb s j = ctrBlk c0 j := by
  unfold hcb
  split
  · rename_i hj
    subst hj
    rw [h, ctrBlk, rawCtr_zero, rev32s_eq, rev32s_eq, AesGcmKdec.rev32q_rev32q]
  · rw [hctrN_raw s c0 h, ctrBlk]

theorem trunc_lo (v : BitVec 128) : v.truncate 64 = lo v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp [lo, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hi']

theorem rev64_lohi (v : BitVec 128) : AesGcmAllFw.rev64 v = revD (hi v) ++ revD (lo v) := by
  unfold AesGcmAllFw.rev64; rw [trunc_lo]; rfl

theorem rev64_ext8 (q : BitVec 128) :
    AesGcmAllFw.rev64 (ext8 q q) = blockOfBytes (leBytes 16 q) := by
  rw [← swap_rev64, ext8_lohi, rev64_lohi, rev64_lohi, swap64, lo_append, hi_append, lo_append,
    hi_append]

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianAllKdecC.LoadChain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmKdw
open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw

theorem sLoad : Slice 36608 wLoad := by unfold Slice wLoad; decide +kernel
theorem dLoad : wLoad.map decode = iLoad.map some := by decide +kernel
theorem gLoad : ∀ i ∈ iLoad, Good i := by
  unfold iLoad
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_ldr _ _ _
    | exact good_str _ _ _
    | exact good_ldp _ _ _ _
    | exact good_stp _ _ _ _
    | exact good_multi _ _ _ _ _ _ _ _
theorem eLoad : iLoad = ((Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x08#5 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000020#64)) :: (Arm64.Instr.cryptoSha3FourReg false 0x00#5 0x1b#5 0x08#5 0x00#5) :: (Arm64.Instr.cryptoSha3FourReg false 0x01#5 0x1b#5 0x09#5 0x01#5) :: (Arm64.Instr.stpSimd (Arm64.SimdMemSize.Q128) 0x00#5 0x01#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000020#64)) :: (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x00#5) :: (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) :: (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x0a#5 0x0b#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000020#64)) :: (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x0c#5 0x0d#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000020#64)) :: (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x01#5) :: (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) :: (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x0e#5 0x0f#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000020#64)) :: (Arm64.Instr.cryptoSha3FourReg false 0x03#5 0x1b#5 0x0b#5 0x03#5) :: (Arm64.Instr.cryptoSha3FourReg false 0x02#5 0x1b#5 0x0a#5 0x02#5) :: (Arm64.Instr.stpSimd (Arm64.SimdMemSize.Q128) 0x02#5 0x03#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000020#64)) :: (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x02#5) :: (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) :: (Arm64.Instr.cryptoSha3FourReg false 0x06#5 0x1b#5 0x0e#5 0x06#5) :: (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x03#5) :: (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) :: (Arm64.Instr.cryptoSha3FourReg false 0x04#5 0x1b#5 0x0c#5 0x04#5) :: (Arm64.Instr.cryptoSha3FourReg false 0x05#5 0x1b#5 0x0d#5 0x05#5) :: (Arm64.Instr.stpSimd (Arm64.SimdMemSize.Q128) 0x04#5 0x05#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000020#64)) :: (Arm64.Instr.cryptoSha3FourReg false 0x07#5 0x1b#5 0x0f#5 0x07#5) :: (Arm64.Instr.stpSimd (Arm64.SimdMemSize.Q128) 0x06#5 0x07#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x02#5) 0x0000000000000020#64)) :: (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x04#5) :: []) ++ (((Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0) :: (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5) :: [])) := rfl

theorem chainLoad (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 128)
    (hO : Wr s.mem (baseVal s (some 2#5)) 128)
    (h : ∀ d : BitVec 5 → Nat, Rel [0#5, 2#5] s d (runI iLoad s) → d 0#5 = 128 → d 2#5 = 128 → Q (runI iLoad s)) :
    chain Q iLoad s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [0#5, 2#5] iLoad (fun _ => 0) d acc ∧ (d 0#5 = 128 ∧ d 2#5 = 128) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      rw [eLoad]
      exact
      (Sim.append ((Sim.cons (one_ldp_post 0x08#5 0x09#5 0x00#5 0x0000000000000020#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_stp_post 0x00#5 0x01#5 0x02#5 0x0000000000000020#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_ldp_post 0x0a#5 0x0b#5 0x00#5 0x0000000000000020#64 (by decide) (by decide)) <|
      (Sim.cons (one_ldp_post 0x0c#5 0x0d#5 0x00#5 0x0000000000000020#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_ldp_post 0x0e#5 0x0f#5 0x00#5 0x0000000000000020#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_stp_post 0x02#5 0x03#5 0x02#5 0x0000000000000020#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_stp_post 0x04#5 0x05#5 0x02#5 0x0000000000000020#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_stp_post 0x06#5 0x07#5 0x02#5 0x0000000000000020#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      Sim.nil _ _))))))))))))))))))))))))))
      ((Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      Sim.nil _ _))))), ?val, ?perm⟩
    case val => exact ⟨rfl, rfl⟩
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | exact hI.perm (by decide) | exact hO.perm (by decide)
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r hd.1 hd.2)

theorem reachLoad {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 36608) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 128)
    (hO : Wr s.mem (baseVal s (some 2#5)) 128)
    (h : (runI iLoad s).status = .Running →
      (runI iLoad s).pc = pl.base + BitVec.ofNat 64 36716 →
      (P pl ex).CodeLoaded (runI iLoad s).mem → (runI iLoad s).sp = s.sp →
      Mono s.mem (runI iLoad s).mem → Reach cpu (P pl ex) (runI iLoad s) Q)
    (hcpu : CpuHas kdBits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  refine reach_block' hcpu hP sLoad dLoad gLoad (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainLoad s _ hal hI hO (fun _ r _ _ => fun a b c => h a b c r.sp r.mono)

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianAllKdecC.LoadRegs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Load`
(function offsets 0x320 to 0x38c) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw.LoadSeg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmKdw AesGcmKdw.T

theorem sym_ok : (T.run iLoad T.init).isSome = true := by decide +kernel

theorem agree (s : State) : T.Agree s (runI iLoad s) sym := by
  refine T.run_agree ?_ s
  have h := sym_ok
  unfold sym
  cases e : T.run iLoad T.init with
  | none => rw [e] at h; cases h
  | some a => rfl

theorem sym_x0 : sym.x 0#5 = (.add (.add (.add (.add (.reg 0#5) 0x0000000000000020#64) 0x0000000000000020#64) 0x0000000000000020#64) 0x0000000000000020#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x0 (s : State) : (runI iLoad s).regs.regs 0#5 =
    (((((s.regs.regs 0#5) + 0x0000000000000020#64) + 0x0000000000000020#64) + 0x0000000000000020#64) + 0x0000000000000020#64) := by
  rw [(agree s).x, sym_x0]; simp only [T.A.den]

theorem sym_x2 : sym.x 2#5 = (.add (.add (.add (.add (.reg 2#5) 0x0000000000000020#64) 0x0000000000000020#64) 0x0000000000000020#64) 0x0000000000000020#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x2 (s : State) : (runI iLoad s).regs.regs 2#5 =
    (((((s.regs.regs 2#5) + 0x0000000000000020#64) + 0x0000000000000020#64) + 0x0000000000000020#64) + 0x0000000000000020#64) := by
  rw [(agree s).x, sym_x2]; simp only [T.A.den]

theorem sym_f : sym.f.map (fun p => decide (p.1 = (.add (.add (.add (.add (.reg 0#5) 0x0000000000000020#64) 0x0000000000000020#64) 0x0000000000000020#64) 0x0000000000000020#64) ∧ p.2 = (.reg 5#5))) = some true := by
  decide +kernel
theorem sym_f' : sym.f = some ((.add (.add (.add (.add (.reg 0#5) 0x0000000000000020#64) 0x0000000000000020#64) 0x0000000000000020#64) 0x0000000000000020#64), (.reg 5#5)) := by
  have h := sym_f
  cases e : sym.f with
  | none => rw [e] at h; cases h
  | some p =>
    rw [e] at h
    simp only [Option.map_some, Option.some.injEq, decide_eq_true_eq] at h
    obtain ⟨p1, p2⟩ := p
    simp only at h
    rw [h.1, h.2]
theorem out_flags (s : State) : (runI iLoad s).pstate =
    (AddWithCarry64 (((((s.regs.regs 0#5) + 0x0000000000000020#64) + 0x0000000000000020#64) + 0x0000000000000020#64) + 0x0000000000000020#64) (~~~(s.regs.regs 5#5)) true).2 := by
  rw [(agree s).f, sym_f']; simp only [T.flagsDen, T.A.den]

end AesGcmKdw.LoadSeg
end

section
-- module Solutions.AesGcmDebianAllKdecC.FrontLoad
/-! # The load segment `+0x320 … +0x38c` of the dec-128 kernel in mathematical form (q500)

The first eight input blocks loaded into `v8`–`v15` and the eight output blocks written; blocks
`2 … 7` are loaded after the first two stores, so the facts take as hypothesis `hR` that those
reads see the entry memory (`W2` is the memory after the first two stores). -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

open LoadSeg in
theorem load_ptrs (s : State) :
    let s' := runI iLoad s
    s'.regs.regs 0#5 = s.regs.regs 0#5 + 128#64 ∧ s'.regs.regs 2#5 = s.regs.regs 2#5 + 128#64 ∧
    s'.pstate = (AddWithCarry64 (s.regs.regs 0#5 + 128#64) (~~~(s.regs.regs 5#5)) true).2 := by
  intro s'
  simp only [s', out_x0, out_x2, out_flags, BitVec.add_assoc, BitVec.reduceAdd, and_self]

theorem head_x (s : State) (r : BitVec 5) (h4 : r ≠ 4#5) (h5 : r ≠ 5#5) (h10 : r ≠ 10#5)
    (h15 : r ≠ 15#5) : (runI iHead s).regs.regs r = s.regs.regs r := by
  have h : ∀ r : BitVec 5, r ≠ 4#5 → r ≠ 5#5 → r ≠ 10#5 → r ≠ 15#5 →
      decide (HeadSeg.sym.x r = .reg r) = true := by
    decide +kernel
  rw [(HeadSeg.agree s).x, of_decide_eq_true (h r h4 h5 h10 h15)]
  simp only [T.A.den]

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianAllKdecC.Front
/-! # The front of the dec-128 kernel: `+0x2c` to the loop, the prepretail or the tail (q500)

`Head` (`+0x2c … +0x31c`), the branch at `+0x31c` (to the tail `+0xbe0` when `N ≤ 8`), `Load`
(`+0x320 … +0x38c`) and the branch at `+0x38c` (to the prepretail `+0x7f8` when `B = 1`).
`FrontH` collects what the head establishes; `tailIn_of` and `at_of_load` build the targets. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

theorem fr_mask128 (x : BitVec 64) : x &&& 0xffffffffffffff80#64 = (x >>> 7) <<< 7 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  interval_cases i <;> simp

theorem fr_end_ptr (N : Nat) (h1 : 1 ≤ N) (h2 : 16 * N ≤ 2 ^ 36) :
    (BitVec.ofNat 64 (16 * N) - ((0x001#12).zeroExtend 64)) &&& 0xffffffffffffff80#64 =
      BitVec.ofNat 64 (128 * ((N - 1) / 8)) := by
  have e : BitVec.ofNat 64 (16 * N) - ((0x001#12).zeroExtend 64) =
      BitVec.ofNat 64 (16 * N - 1) := by
    rw [show ((0x001#12).zeroExtend 64) = BitVec.ofNat 64 1 by decide]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [e, fr_mask128]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  omega

theorem fr_shr3 (N : Nat) (h : 16 * N ≤ 2 ^ 36) :
    BitVec.ofNat 64 (128 * N) >>> 3 = BitVec.ofNat 64 (16 * N) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

theorem memAt0 : MemAt g m0 m0 0 :=
  ⟨fun _ _ => rfl, Mono.refl _, fun _ => rfl, fun j hj => by simp at hj, WOk.refl _⟩

theorem ks_gctr (L : Layout g m0) {u : State} (H : FrontH g m0 u) (j : Nat) (hj : j < 8)
    (p : BitVec 128) :
    leBytes 16 (p ^^^ (u.vregs.regs (BitVec.ofNat 5 j) ^^^ kf g m0 10)) =
      gctr g.key (incN j (blockOfBytes g.ivb)) (leBytes 16 p) := by
  rw [H.ks j hj, show aese (kf g m0 9) (wst (kf g m0) (ctrBlk g.c0 j) 9) ^^^ kf g m0 10 =
    aes10 (kf g m0) (ctrBlk g.c0 j) from rfl, aes10_gctr_dd g.key L.keyLen (kf g m0) L.keys, L.c0_iv]

theorem al_of_sp {t u : State} (h : t.sp = u.sp) (hu : u.spAligned = true) :
    t.spAligned = true := by
  simp only [State.spAligned, h] at hu ⊢; exact hu

/-- The tail entry `+0xbe0` with no block done, right after the head. -/
theorem tailIn_of (L : Layout g m0) {u t : State} (H : FrontH g m0 u)
    (hpc : t.pc = pl.base + BitVec.ofNat 64 (fnOff + 3040)) (hrun : t.status = .Running)
    (hcode : (P pl ex).CodeLoaded t.mem) (hr : t.regs = u.regs) (hv : t.vregs = u.vregs)
    (hm : t.mem = u.mem) (hsp : t.sp = u.sp) : TailIn pl ex g m0 0 t where
  pc := hpc
  run := hrun
  code := hcode
  al := al_of_sp hsp H.al
  sp := hsp.trans H.sp
  x0 := by rw [hr, H.x0]; simp
  x2 := by rw [hr, H.x2]; simp
  xother := fun r _ _ => by rw [hr]; exact H.xr r
  v19 := by rw [hv]; exact H.v19
  keystream := fun j hj p _ => by rw [hv, Nat.zero_add]; exact ks_gctr L H j hj p
  v27 := by rw [hv]; exact H.v27
  v30 := by rw [hv]; exact H.v30
  v31 := by rw [hv]; exact H.v31
  mem := by rw [hm, H.mem]; exact memAt0

theorem layout_r0 (L : Layout g m0) (r : BitVec 5 → BitVec 64) : Layout { g with r0 := r } m0 :=
  ⟨L.keyLen, L.sched, L.xLen, L.bound, L.hsigned, L.c0_iv, L.inR, L.outW, L.outR, L.sep, L.keyR,
    L.keys, L.keyD, L.tabR, L.tab, L.tabD, L.cR, L.cVal, L.cD⟩

theorem FrontH.move {u t : State} (H : FrontH g m0 u) (hr : t.regs = u.regs)
    (hv : t.vregs = u.vregs) (hm : t.mem = u.mem) (hsp : t.sp = u.sp) : FrontH g m0 t where
  x0 := by rw [hr]; exact H.x0
  x2 := by rw [hr]; exact H.x2
  xr := fun r => by rw [hr]; exact H.xr r
  r3 := H.r3
  r5 := H.r5
  r8 := H.r8
  r10 := H.r10
  mem := hm.trans H.mem
  sp := hsp.trans H.sp
  al := al_of_sp hsp H.al
  ks := fun j hj => by rw [hv]; exact H.ks j hj
  v27 := by rw [hv]; exact H.v27
  v30 := by rw [hv]; exact H.v30
  v31 := by rw [hv]; exact H.v31
  v19 := by rw [hv]; exact H.v19

theorem acc_zero (g : LG) : g.acc 0 = blockOfBytes g.xi := by
  unfold LG.acc
  simp [chunks16, G_nil]

/-- **Front** `+0x2c` to the loop, the prepretail, or the tail.  `g.r0` is existential (the
registers at the loop); `g.sp0` is the `sp` after the prologue. -/
theorem front_run_dd_oai {cpu : V2.Cpu} (hP : opensslDebianAesGcmAllLib.Placeable pl) (L : Layout g m0) {ivP : BitVec 64}
    (hN : 1 ≤ g.N) (hc0 : g.c0 = m0.read128 ivP) (hivR : Rd m0 ivP 16) (hxiR : Rd m0 g.xiP 16)
    (hxi : Readable m0 g.xiP g.xi) (hxiL : g.xi.length = 16) (s : State)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 (fnOff + 44)) (hrun : s.status = .Running)
    (hCL : (P pl ex).CodeLoaded s.mem) (hal : s.spAligned = true) (hmem : s.mem = m0)
    (hsp : s.sp = g.sp0) (hcP : g.cP = g.sp0 + 64#64)
    (h0 : s.regs.regs 0#5 = g.inp) (h1 : s.regs.regs 1#5 = BitVec.ofNat 64 (128 * g.N))
    (h2 : s.regs.regs 2#5 = g.out) (h3 : s.regs.regs 3#5 = g.xiP)
    (h8 : s.regs.regs 8#5 = g.keyP) (h9 : s.regs.regs 9#5 = BitVec.ofNat 64 (16 * g.N))
    (h16 : s.regs.regs 16#5 = ivP)
    (hcpu : CpuHas kdBits cpu := by assumption) :
    Reach cpu (P pl ex) s (fun t => ∃ r0 : BitVec 5 → BitVec 64,
      REnv { g with r0 := r0 } ivP s.regs.regs ∧
      ((g.N ≤ 8 ∧ TailIn pl ex { g with r0 := r0 } m0 0 t) ∨
       (9 ≤ g.N ∧ ((2 ≤ g.B ∧ At pl ex { g with r0 := r0 } m0 912 8 t) ∨
         (g.B = 1 ∧ At pl ex { g with r0 := r0 } m0 2040 8 t))))) := by
  have hb := L.bound
  have hxl := L.xLen
  have hsg := L.hsigned
  refine reachHead_dd hP s _ hrun hCL (by rw [hpc]; rfl) hal ?_ ?_ ?_ ?_
  · show Rd s.mem (s.regs.regs 16#5) 16
    rw [hmem, h16]; exact hivR
  · show Rd s.mem (s.regs.regs 8#5) 176
    rw [hmem, h8]; exact L.keyR
  · show Rd s.mem (s.regs.regs 3#5) 16
    rw [hmem, h3]; exact hxiR
  intro hrun1 hpc1 hCL1 hsp1 _
  have A := head_aes s
  have Mi := head_misc s
  simp only at A Mi
  have x0' := HeadSeg.out_x0 s
  have x1' := HeadSeg.out_x1 s
  have x2' := HeadSeg.out_x2 s
  have x3' := HeadSeg.out_x3 s
  have x4' := HeadSeg.out_x4 s
  have x5' := HeadSeg.out_x5 s
  have x8' := HeadSeg.out_x8 s
  have x9' := HeadSeg.out_x9 s
  have x10' := HeadSeg.out_x10 s
  have x16' := HeadSeg.out_x16 s
  have hx := head_x s
  have hf := HeadSeg.out_flags s
  have hc0' : s.mem.read128 (s.regs.regs 16#5) = g.c0 := by rw [hmem, h16, hc0]
  have hK : rk s = kf g m0 := by
    funext j; simp only [rk, kf, hmem, h8]
  generalize hsH : runI iHead s = sH at A Mi x0' x1' x2' x3' x4' x5' x8' x9' x10' x16' hx hf hrun1 hpc1 hCL1 hsp1 ⊢
  have e5 : sH.regs.regs 5#5 = g.inp + BitVec.ofNat 64 (128 * g.B) := by
    rw [x5', h9, h0, fr_end_ptr g.N hN hb, BitVec.add_comm]; rfl
  have H : FrontH { g with r0 := sH.regs.regs } m0 sH :=
    { x0 := x0'.trans h0, x2 := x2'.trans h2, xr := fun _ => rfl, r3 := x3'.trans h3, r5 := e5
      r8 := x8'.trans h8
      r10 := by
        show sH.regs.regs 10#5 = g.cP
        rw [x10', hsp, hcP]; rfl
      mem := Mi.2.2.2.2.trans hmem
      sp := hsp1.trans hsp
      al := al_of_sp hsp1 hal
      ks := fun j hj => by
        show _ = aese (kf g m0 9) (wst (kf g m0) (ctrBlk g.c0 j) 9)
        rw [← hK, ← hcb_eq s g.c0 hc0' j]
        obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
          j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
        · exact A.1
        · exact A.2.1
        · exact A.2.2.1
        · exact A.2.2.2.1
        · exact A.2.2.2.2.1
        · exact A.2.2.2.2.2.1
        · exact A.2.2.2.2.2.2.1
        · exact A.2.2.2.2.2.2.2
      v27 := by rw [Mi.2.2.1, hK]; rfl
      v30 := by rw [Mi.1, hctrN_raw s g.c0 hc0']
      v31 := by rw [Mi.2.1, hone_eq]
      v19 := by
        show _ = g.acc 0
        have hq : leBytes 16 (m0.read128 g.xiP) = g.xi := by
          have := leBytes_read128 (m' := m0) hxi 0 (by omega) (fun _ _ => rfl)
          rw [show g.xiP + BitVec.ofNat 64 0 = g.xiP from BitVec.add_zero _, List.drop_zero,
            List.take_of_length_le (by omega)] at this
          exact this
        rw [Mi.2.2.2.1, hmem, h3, rev64_ext8, hq, acc_zero] }
  have L' : Layout { g with r0 := sH.regs.regs } m0 := layout_r0 L _
  have E : REnv { g with r0 := sH.regs.regs } ivP s.regs.regs :=
    { r1 := x1'.trans h1, r3 := x3'.trans h3
      r4 := by
        show sH.regs.regs 4#5 = g.inp + BitVec.ofNat 64 (16 * g.N)
        rw [x4', h0, h1, fr_shr3 g.N hb]
      r5 := e5, r8 := x8'.trans h8, r9 := x9'.trans h9, r10 := H.r10, r16 := x16'.trans h16
      hi := fun r hr => hx r (fun e => by rw [e] at hr; exact absurd hr (by decide))
        (fun e => by rw [e] at hr; exact absurd hr (by decide))
        (fun e => by rw [e] at hr; exact absurd hr (by decide))
        (fun e => by rw [e] at hr; exact absurd hr (by decide)) }
  have hB : 128 * g.B + 16 ≤ 16 * g.N := by unfold LG.B; omega
  have hf' : sH.pstate = (AddWithCarry64 g.inp (~~~(g.inp + BitVec.ofNat 64 (128 * g.B))) true).2 := by
    rw [hf, ← e5, x5', h0]
  have ib : (g.inp + BitVec.ofNat 64 (128 * g.B)).toInt = g.inp.toInt + (128 * g.B : Nat) :=
    toInt_off _ _ (by omega)
  refine br_31c hP sH _ hrun1 hCL1 hpc1 g.inp (g.inp + BitVec.ofNat 64 (128 * g.B)) hf' ?_
  rw [ib]
  by_cases hN8 : g.N ≤ 8
  · have hB0 : g.B = 0 := by unfold LG.B; omega
    rw [if_pos (by rw [hB0]; simp)]
    refine Reach.done_dd ⟨sH.regs.regs, E, Or.inl ⟨hN8, tailIn_of L' H rfl hrun1 hCL1 rfl rfl rfl rfl⟩⟩
  · have hB1 : 1 ≤ g.B := by unfold LG.B; omega
    rw [if_neg (by omega)]
    have H1 : FrontH { g with r0 := sH.regs.regs } m0
        { sH with pc := pl.base + BitVec.ofNat 64 36608 } := H.move rfl rfl rfl rfl
    refine reachLoad hP _ _ hrun1 hCL1 rfl (al_of_sp rfl H.al) ?_ ?_ ?_
    · show Rd sH.mem (sH.regs.regs 0#5) 128
      rw [H.mem, H.x0]
      intro a len hl
      exact canRead_slice_dd L.inR a len (by omega)
    · show Wr sH.mem (sH.regs.regs 2#5) 128
      rw [H.mem, H.x2]
      intro a len hl
      exact L.outW a len (by omega)
    generalize { sH with pc := pl.base + BitVec.ofNat 64 36608 } = s1 at H1 ⊢
    intro hrun2 hpc2 hCL2 hsp2 _
    have hp := load_ptrs s1
    simp only at hp
    have hf2 : (runI iLoad s1).pstate = (AddWithCarry64 (g.inp + BitVec.ofNat 64 128)
        (~~~(g.inp + BitVec.ofNat 64 (128 * g.B))) true).2 := by
      rw [hp.2.2, H1.x0, H1.xr 5#5, H1.r5]; rfl
    have ia : (g.inp + BitVec.ofNat 64 128).toInt = g.inp.toInt + (128 : Nat) :=
      toInt_off _ _ (by omega)
    refine br_38c hP (runI iLoad s1) _ hrun2 hCL2 hpc2 _ _ hf2 ?_
    rw [ia, ib]
    by_cases hB2 : g.B = 1
    · rw [if_pos (by omega)]
      exact Reach.done_dd ⟨sH.regs.regs, E, Or.inr ⟨by omega, Or.inr ⟨hB2,
        at_of_load_dd L' (show 9 ≤ g.N by omega) 2040 H1 rfl hrun2 hCL2 rfl rfl rfl hsp2⟩⟩⟩
    · rw [if_neg (by omega)]
      exact Reach.done_dd ⟨sH.regs.regs, E, Or.inr ⟨by omega, Or.inl ⟨by omega,
        at_of_load_dd L' (show 9 ≤ g.N by omega) 912 H1 rfl hrun2 hCL2 rfl rfl rfl hsp2⟩⟩⟩

end

end AesGcmKdw
end

theorem solution : type_of% @AesGcmKdw.front_run_dd_oai := @AesGcmKdw.front_run_dd_oai
