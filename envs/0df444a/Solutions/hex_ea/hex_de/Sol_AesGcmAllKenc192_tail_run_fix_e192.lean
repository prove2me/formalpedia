-- Prove2me | solution 1 for AesGcmAllKenc192.tail_run_fix_e192
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:26:20.592853+00:00
-- url     : https://prove2.me/submissions/123bc3ef-0e4a-4caa-95fc-c8f0cf449ad0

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
import Definitions.hex_02.hex_ee.Def_Kd192B000
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Theorems.hex_8e.hex_ac.Thm_AesGcmAllKenc192_from_cc3_e192
import Theorems.hex_3f.hex_c8.Thm_AesGcmAllKenc192_run_s7_e192
import Theorems.hex_a3.hex_7b.Thm_AesGcmAllKenc192_y_block_e192

section
-- module Solutions.AesGcmKencD192.AllFw_Pieces
/-! # Byte-slice ownership: reads, writes, splits

Plain-Lean replacements for the parts of DeepMind's ProofLib (google-deepmind/code-verification
@ 8c8d371f, Apache-2.0, `ProofLib/SepLogic/Bytes.lean`) that the x25519 ladder proofs use:
`a ↦ₛ bs` owns `bs` at `a`; a store to an owned byte updates the list; `pointsTo64` and `memRegion`
are byte slices. -/

set_option autoImplicit false

namespace Arm64

/-! ## Memory facts about `write8` -/

namespace Memory

theorem read8_write8_same' (m : Memory) (x : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).read8 x = v := by
  simp [write8, read8]

theorem read8_write8_ne' (m : Memory) {x y : BitVec 64} (v : BitVec 8) (h : y ≠ x) :
    (m.write8 x v).read8 y = m.read8 y := by
  simp [write8, read8, h]

theorem perm_write8' (m : Memory) (x y : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).perm y = m.perm y := by
  by_cases h : y = x
  · subst h; simp only [write8, perm, rawPerm, if_true]
    cases hc : m.cells y with
    | none => rfl
    | some c => obtain ⟨p, b⟩ := c; cases p <;> rfl
  · simp [write8, perm, h]

theorem isAnon_write8' (m : Memory) (x y : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).isAnon y = m.isAnon y := by
  by_cases h : y = x
  · subst h; simp only [write8, isAnon, rawPerm, if_true]
    cases hc : m.cells y with
    | none => rfl
    | some c => obtain ⟨p, b⟩ := c; cases p <;> rfl
  · simp [write8, isAnon, h]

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
-- module Solutions.AesGcmKencD192.AllFw_Mem64
/-! # 64-bit cells and byte reads: values and permissions from ownership -/

set_option autoImplicit false

namespace Arm64

theorem canRead_of {m : Memory} : ∀ {x : BitVec 64} {n : Nat},
    (∀ i < n, (m.perm (x + BitVec.ofNat 64 i)).r = true ∧
      m.isLazyFree (x + BitVec.ofNat 64 i) = false) → m.canRead x n = true
  | _, 0, _ => rfl
  | x, n + 1, h => by
    have h0 := h 0 (by omega)
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at h0
    have ih := canRead_of (x := x + 1#64) (n := n) (fun i hi => by
      have := h (i + 1) (by omega)
      rwa [show x + BitVec.ofNat 64 (i + 1) = x + 1#64 + BitVec.ofNat 64 i by
        rw [BitVec.add_assoc]; congr 1; bv_omega] at this)
    simp only [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree] at ih ⊢
    simp only [Bool.and_eq_true] at ih
    simp [h0.1, h0.2, ih.1, ih.2]

end Arm64
end

section
-- module Solutions.AesGcmKencD192.AllFw_MkS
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
-- module Solutions.AesGcmKencD192.AllFw_Exec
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

theorem V2steps_trans' {cpu : V2.Cpu} {p : Program} {a b c : State}
    (h1 : V2.Steps V2.isa cpu p a b) (h2 : V2.Steps V2.isa cpu p b c) : V2.Steps V2.isa cpu p a c := by
  induction h1 with
  | refl => exact h2
  | step h _ ih => exact V2.Steps.step h (ih h2)

theorem Reach.done {cpu : V2.Cpu} {p : Program} {s : State} {Q : State → Prop} (h : Q s) :
    Reach cpu p s Q :=
  ⟨s, V2.Steps.refl s, h⟩

theorem Reach.exec {cpu : V2.Cpu} {p : Program} {s : State} {Q : State → Prop} {i : Instr}
    (hrun : s.status = .Running) (hf : p.fetchMem s.mem s.pc = some i) (hg : Gate cpu i)
    (h : Reach cpu p (execInstWithSvc (evalSvc p.svc) i s) Q) : Reach cpu p s Q := by
  obtain ⟨sf, hst2, hq⟩ := h
  exact ⟨sf, V2.Steps.step (v2_step_of_gate hrun hf hg) hst2, hq⟩

theorem Reach.steps {cpu : V2.Cpu} {p : Program} {s s' : State} {Q : State → Prop}
    (h2 : V2.Steps V2.isa cpu p s s')
    (h : Reach cpu p s' Q) : Reach cpu p s Q := by
  obtain ⟨sf, hst2, hq⟩ := h
  exact ⟨sf, V2steps_trans' h2 hst2, hq⟩

theorem Reach.trans {cpu : V2.Cpu} {p : Program} {s : State} {M Q : State → Prop}
    (h : Reach cpu p s M) (hq : ∀ s, M s → Reach cpu p s Q) : Reach cpu p s Q := by
  obtain ⟨sf, hst2, h⟩ := h; exact Reach.steps hst2 (hq _ h)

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
-- module Solutions.AesGcmKencD192.AllFw_Int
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

theorem res_eq (x y : BitVec 64) : ((AddWithCarry64 x (~~~y) true).2.z) = decide (x = y) := by
  simp only [AddWithCarry64, if_true]
  have hx := x.isLt; have hy := y.isLt
  by_cases h : x = y
  · subst h; simp; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_not]; omega
  · simp only [h, decide_false, beq_eq_false_iff_ne]
    intro e; apply h; apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat e
    simp [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_not] at this
    omega

end AesGcmAllFw
end

section
-- module Solutions.AesGcmKencD192.AllFw_Mem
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

theorem add_add_ofNat (a : BitVec 64) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem canRead_slice {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off n : Nat) (hn : off + n ≤ bs.length) : m.canRead (a + BitVec.ofNat 64 off) n = true := by
  refine canRead_of fun i hi => ?_
  rw [add_add_ofNat]
  exact (h (off + i) (by omega)).2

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

/-- A `read128` inside readable bytes, byte by byte. -/
theorem read128_of {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 16 ≤ bs.length) (j : Nat) (hj : j < 16) :
    (m.read128 (a + BitVec.ofNat 64 off)).extractLsb' (8 * j) 8 = bs[off + j]'(by omega) := by
  rw [read128_byte _ _ _ hj, add_add_ofNat]
  exact (h (off + j) (by omega)).1

/-! ## Writing -/

theorem leBytes_getElem {w : Nat} (n : Nat) (v : BitVec w) (j : Nat)
    (hj : j < (leBytes n v).length) : (leBytes n v)[j] = v.extractLsb' (8 * j) 8 := by
  simp [leBytes]

end AesGcmAllFw
end

section
-- module Solutions.AesGcmKencD192.AllFw_Program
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
-- module Solutions.AesGcmKencD192.AllFw_Vec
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

theorem ext8_eq (vm vn : BitVec 128) : ((vm ++ vn) >>> (8 * 8)).truncate 128 = lo vm ++ hi vn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, lo, hi, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

end AesGcmAllFw
end

section
-- module Solutions.AesGcmKencD192.AllKenc192_Run
/-! # A block executor

`eff i s` is the effect of the instruction `i` when its memory accesses are permitted (`Ok i s`).
`chain` runs a list of instructions by evaluation. -/

set_option autoImplicit false

namespace AesGcmAllKenc192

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

theorem one_ldr_off {B : List (BitVec 5)} {d : BitVec 5 → Nat} (vt n : BitVec 5) (off : BitVec 64)
    (hn : n ∈ B) (h31 : n ≠ 31#5) :
    One B (.ldrSimd .Q128 vt (.Offset (.gpr n) off)) d d [⟨some n, d n + off.toNat, 16, false⟩] := by
  intro s0 s r hp
  refine ⟨⟨rfl, perm_rd r (hp _ (List.mem_singleton_self _)) (addr_off r hn h31 off)⟩, ?_⟩
  exact rel_of r rfl rfl (Mono.refl _)

theorem one_ldr_post {B : List (BitVec 5)} {d : BitVec 5 → Nat} (vt n : BitVec 5) (off : BitVec 64)
    (hn : n ∈ B) (h31 : n ≠ 31#5) :
    One B (.ldrSimd .Q128 vt (.PostIndex (.gpr n) off)) d (upd d n (d n + off.toNat))
      [⟨some n, d n, 16, false⟩] := by
  intro s0 s r hp
  refine ⟨⟨rfl, perm_rd r (hp _ (List.mem_singleton_self _)) (readGpr_base r hn h31)⟩, ?_⟩
  exact rel_of (rel_write r hn h31 off) rfl rfl (Mono.refl _)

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

end AesGcmAllKenc192
end

section
-- module Solutions.AesGcmKencD192.AllKenc192_Ops
/-! # Named vector operations, definitionally what the semantics computes

The register results of a straight-line segment are written with these, so that the chunk lemmas
hold by `rfl`.  The `*_eq` lemmas turn them into `lo`/`hi`/`pm` form. -/

set_option autoImplicit false

namespace AesGcmAllKenc192

open Arm64 AesGcmAllFw

theorem pmull_eq (a b : BitVec 128) : pmull a b = pm (lo a) (lo b) := by
  simp only [pmull, evalPmull, trunc64_eq_lo, pm]; rfl
theorem pmull2_eq (a b : BitVec 128) : pmull2 a b = pm (hi a) (hi b) := by
  simp only [pmull2, evalPmull, pm, hi]; rfl
theorem ext8_lohi (n m : BitVec 128) : ext8 n m = lo m ++ hi n := ext8_eq m n

end AesGcmAllKenc192
end

section
-- module Solutions.AesGcmKencD192.AllKenc192_BodyMath
/-! # The main loop body of the 192-bit encrypt kernel in mathematical form

Counter mode on eight blocks, and one aggregated GHASH step over the eight blocks that were in
`v8`–`v15` on entry (the previous iteration's ciphertext), with accumulator `v19`.
`wst`, `swap64`, `red8`, `accL`, `accH` follow `AesGcmAllKencMath.{Aes,Agg}` (`accM` takes the middle
table half directly). -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmAllKenc192

open Arm64 AesGcmAllFw

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

/-! ## GHASH -/

theorem lo_x (a b : BitVec 128) : lo (a ^^^ b) = lo a ^^^ lo b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'; simp [lo, hi']
theorem hi_x (a b : BitVec 128) : hi (a ^^^ b) = hi a ^^^ hi b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'; simp [hi, hi']
theorem app_x (a b c d : BitVec 64) : (a ++ b) ^^^ (c ++ d) = ((a ^^^ c) ++ (b ^^^ d) : BitVec 128) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_append]; split <;> rfl

end AesGcmAllKenc192
end

section
-- module Solutions.AesGcmKencD192.AllKenc192_Run2
/-! # Running segments up to a continuation, and the branches -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllKenc192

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

theorem cond_gt (a b : BitVec 64) :
    ConditionHolds .GT (AddWithCarry64 a (~~~b) true).2 = decide (b.toInt < a.toInt) := by
  have e : ∀ ps : PState, ConditionHolds .GT ps = (!ps.z && ConditionHolds .GE ps) := fun _ => rfl
  rw [e, cond_ge, res_eq]
  by_cases h : a = b
  · subst h; simp
  · have : a.toInt ≠ b.toInt := fun e => h (BitVec.toInt_inj.mp e)
    simp only [h, decide_false, Bool.not_false, Bool.true_and, decide_eq_decide]
    omega

/-- Signed and natural order agree below `2^63`. -/
theorem toInt_small (a : BitVec 64) (h : a.toNat < 2 ^ 63) : a.toInt = a.toNat := by
  rw [BitVec.toInt_eq_toNat_cond, if_pos (by omega)]

end AesGcmAllKenc192
end

section
-- module Solutions.AesGcmKencD192.AllKenc192_Branches
/-! Generated by `gen/branches.py`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllKenc192
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

theorem sl_c14 : Slice 43216 [1409287660#32] := by unfold Slice; decide +kernel
theorem br_c14 {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 43216)
    (a b : BitVec 64) (hf : s.pstate = (AddWithCarry64 a (~~~b) true).2)
    (k : Reach cpu (P pl ex)
      { s with pc := pl.base + BitVec.ofNat 64 (if b.toInt < a.toInt then 43404 else 43220) } Q)  (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  have f := fetch1 (ex := ex) hP sl_c14 (i := .bCond (Arm64.CondCode.GT) 0x00000000000000bc#64) (by decide +kernel) (by omega)
    (by omega) (by decide +kernel) hCL
  rw [← hpc] at f
  refine reach_bcond hrun f ?_
  have e : (if ConditionHolds .GT s.pstate then s.pc + 0x00000000000000bc#64 else s.pc + 4#64) =
      pl.base + BitVec.ofNat 64 (if b.toInt < a.toInt then 43404 else 43220) := by
    rw [hf, cond_gt, hpc]
    by_cases h : b.toInt < a.toInt
    · simp only [h, decide_true, if_true]
      have e : pl.base + BitVec.ofNat 64 43216 + 0x00000000000000bc#64 = pl.base + BitVec.ofNat 64 43404 := by
        rw [BitVec.add_assoc, show BitVec.ofNat 64 43216 + 0x00000000000000bc#64 = BitVec.ofNat 64 43404 by decide]
      exact e
    · simp only [h, decide_false, if_false, Bool.false_eq_true]
      rw [show (4#64) = BitVec.ofNat 64 4 from rfl, pc_add]
  rw [e]
  exact k

theorem sl_c44 : Slice 43264 [1409287660#32] := by unfold Slice; decide +kernel
theorem br_c44 {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 43264)
    (a b : BitVec 64) (hf : s.pstate = (AddWithCarry64 a (~~~b) true).2)
    (k : Reach cpu (P pl ex)
      { s with pc := pl.base + BitVec.ofNat 64 (if b.toInt < a.toInt then 43452 else 43268) } Q)  (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  have f := fetch1 (ex := ex) hP sl_c44 (i := .bCond (Arm64.CondCode.GT) 0x00000000000000bc#64) (by decide +kernel) (by omega)
    (by omega) (by decide +kernel) hCL
  rw [← hpc] at f
  refine reach_bcond hrun f ?_
  have e : (if ConditionHolds .GT s.pstate then s.pc + 0x00000000000000bc#64 else s.pc + 4#64) =
      pl.base + BitVec.ofNat 64 (if b.toInt < a.toInt then 43452 else 43268) := by
    rw [hf, cond_gt, hpc]
    by_cases h : b.toInt < a.toInt
    · simp only [h, decide_true, if_true]
      have e : pl.base + BitVec.ofNat 64 43264 + 0x00000000000000bc#64 = pl.base + BitVec.ofNat 64 43452 := by
        rw [BitVec.add_assoc, show BitVec.ofNat 64 43264 + 0x00000000000000bc#64 = BitVec.ofNat 64 43452 by decide]
      exact e
    · simp only [h, decide_false, if_false, Bool.false_eq_true]
      rw [show (4#64) = BitVec.ofNat 64 4 from rfl, pc_add]
  rw [e]
  exact k

theorem sl_c64 : Slice 43296 [1409287852#32] := by unfold Slice; decide +kernel
theorem br_c64 {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 43296)
    (a b : BitVec 64) (hf : s.pstate = (AddWithCarry64 a (~~~b) true).2)
    (k : Reach cpu (P pl ex)
      { s with pc := pl.base + BitVec.ofNat 64 (if b.toInt < a.toInt then 43508 else 43300) } Q)  (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  have f := fetch1 (ex := ex) hP sl_c64 (i := .bCond (Arm64.CondCode.GT) 0x00000000000000d4#64) (by decide +kernel) (by omega)
    (by omega) (by decide +kernel) hCL
  rw [← hpc] at f
  refine reach_bcond hrun f ?_
  have e : (if ConditionHolds .GT s.pstate then s.pc + 0x00000000000000d4#64 else s.pc + 4#64) =
      pl.base + BitVec.ofNat 64 (if b.toInt < a.toInt then 43508 else 43300) := by
    rw [hf, cond_gt, hpc]
    by_cases h : b.toInt < a.toInt
    · simp only [h, decide_true, if_true]
      have e : pl.base + BitVec.ofNat 64 43296 + 0x00000000000000d4#64 = pl.base + BitVec.ofNat 64 43508 := by
        rw [BitVec.add_assoc, show BitVec.ofNat 64 43296 + 0x00000000000000d4#64 = BitVec.ofNat 64 43508 by decide]
      exact e
    · simp only [h, decide_false, if_false, Bool.false_eq_true]
      rw [show (4#64) = BitVec.ofNat 64 4 from rfl, pc_add]
  rw [e]
  exact k

end AesGcmAllKenc192
end

section
-- module Solutions.AesGcmKencD192.AllKenc192_Casc1Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmAllKenc192
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

theorem sCasc1 : Slice 43220 wCasc1 := by unfold Slice wCasc1; decide +kernel
theorem dCasc1 : wCasc1.map decode = iCasc1.map some := by decide +kernel
theorem gCasc1 : ∀ i ∈ iCasc1, Good i := by
  unfold iCasc1
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_ldr _ _ _
    | exact good_str _ _ _
    | exact good_ldp _ _ _ _
    | exact good_stp _ _ _ _
    | exact good_multi _ _ _ _ _ _ _ _

end AesGcmAllKenc192
end

section
-- module Solutions.AesGcmKencD192.AllKenc192_Sym2
/-! # The symbolic executor, extended with the integer and lane instructions of the prologue,
the tail and the end of the unroll8 kernels (a copy of `Sym.lean` in namespace `AesGcmAllKenc192.T`). -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 100000

namespace AesGcmAllKenc192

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
end AesGcmAllKenc192
end

section
-- module Solutions.AesGcmKencD192.AllKenc192_Casc1Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Casc1`
(function offsets 0xda4 to 0xdd0) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmAllKenc192.Casc1Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmAllKenc192 AesGcmAllKenc192.T

theorem sym_ok : (T.run iCasc1 T.init).isSome = true := by decide +kernel

theorem agree (s : State) : T.Agree s (runI iCasc1 s) sym := by
  refine T.run_agree ?_ s
  have h := sym_ok
  unfold sym
  cases e : T.run iCasc1 T.init with
  | none => rw [e] at h; cases h
  | some a => rfl

theorem sym_v1 : sym.v 1#5 = (.v 1#5) := by decide +kernel
theorem out_v1 (s : State) : (runI iCasc1 s).vregs.regs 1#5 =
    (s.vregs.regs 1#5) := by
  rw [(agree s).v, sym_v1]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v2 : sym.v 2#5 = (.or (.v 1#5) (.v 1#5)) := by decide +kernel
theorem out_v2 (s : State) : (runI iCasc1 s).vregs.regs 2#5 =
    ((s.vregs.regs 1#5) ||| (s.vregs.regs 1#5)) := by
  rw [(agree s).v, sym_v2]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v3 : sym.v 3#5 = (.or (.v 2#5) (.v 2#5)) := by decide +kernel
theorem out_v3 (s : State) : (runI iCasc1 s).vregs.regs 3#5 =
    ((s.vregs.regs 2#5) ||| (s.vregs.regs 2#5)) := by
  rw [(agree s).v, sym_v3]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v4 : sym.v 4#5 = (.or (.v 3#5) (.v 3#5)) := by decide +kernel
theorem out_v4 (s : State) : (runI iCasc1 s).vregs.regs 4#5 =
    ((s.vregs.regs 3#5) ||| (s.vregs.regs 3#5)) := by
  rw [(agree s).v, sym_v4]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v5 : sym.v 5#5 = (.or (.v 4#5) (.v 4#5)) := by decide +kernel
theorem out_v5 (s : State) : (runI iCasc1 s).vregs.regs 5#5 =
    ((s.vregs.regs 4#5) ||| (s.vregs.regs 4#5)) := by
  rw [(agree s).v, sym_v5]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v6 : sym.v 6#5 = (.or (.v 5#5) (.v 5#5)) := by decide +kernel
theorem out_v6 (s : State) : (runI iCasc1 s).vregs.regs 6#5 =
    ((s.vregs.regs 5#5) ||| (s.vregs.regs 5#5)) := by
  rw [(agree s).v, sym_v6]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v7 : sym.v 7#5 = (.or (.v 6#5) (.v 6#5)) := by decide +kernel
theorem out_v7 (s : State) : (runI iCasc1 s).vregs.regs 7#5 =
    ((s.vregs.regs 6#5) ||| (s.vregs.regs 6#5)) := by
  rw [(agree s).v, sym_v7]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v9 : sym.v 9#5 = (.v 9#5) := by decide +kernel
theorem out_v9 (s : State) : (runI iCasc1 s).vregs.regs 9#5 =
    (s.vregs.regs 9#5) := by
  rw [(agree s).v, sym_v9]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v16 : sym.v 16#5 = (.v 16#5) := by decide +kernel
theorem out_v16 (s : State) : (runI iCasc1 s).vregs.regs 16#5 =
    (s.vregs.regs 16#5) := by
  rw [(agree s).v, sym_v16]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v17 : sym.v 17#5 = .zero := by decide +kernel
theorem out_v17 (s : State) : (runI iCasc1 s).vregs.regs 17#5 =
    (0#128) := by
  rw [(agree s).v, sym_v17]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v18 : sym.v 18#5 = .zero := by decide +kernel
theorem out_v18 (s : State) : (runI iCasc1 s).vregs.regs 18#5 =
    (0#128) := by
  rw [(agree s).v, sym_v18]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v19 : sym.v 19#5 = .zero := by decide +kernel
theorem out_v19 (s : State) : (runI iCasc1 s).vregs.regs 19#5 =
    (0#128) := by
  rw [(agree s).v, sym_v19]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v20 : sym.v 20#5 = (.v 20#5) := by decide +kernel
theorem out_v20 (s : State) : (runI iCasc1 s).vregs.regs 20#5 =
    (s.vregs.regs 20#5) := by
  rw [(agree s).v, sym_v20]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v21 : sym.v 21#5 = (.v 21#5) := by decide +kernel
theorem out_v21 (s : State) : (runI iCasc1 s).vregs.regs 21#5 =
    (s.vregs.regs 21#5) := by
  rw [(agree s).v, sym_v21]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v22 : sym.v 22#5 = (.v 22#5) := by decide +kernel
theorem out_v22 (s : State) : (runI iCasc1 s).vregs.regs 22#5 =
    (s.vregs.regs 22#5) := by
  rw [(agree s).v, sym_v22]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v23 : sym.v 23#5 = (.v 23#5) := by decide +kernel
theorem out_v23 (s : State) : (runI iCasc1 s).vregs.regs 23#5 =
    (s.vregs.regs 23#5) := by
  rw [(agree s).v, sym_v23]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v24 : sym.v 24#5 = (.v 24#5) := by decide +kernel
theorem out_v24 (s : State) : (runI iCasc1 s).vregs.regs 24#5 =
    (s.vregs.regs 24#5) := by
  rw [(agree s).v, sym_v24]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v25 : sym.v 25#5 = (.v 25#5) := by decide +kernel
theorem out_v25 (s : State) : (runI iCasc1 s).vregs.regs 25#5 =
    (s.vregs.regs 25#5) := by
  rw [(agree s).v, sym_v25]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v29 : sym.v 29#5 = (.v 29#5) := by decide +kernel
theorem out_v29 (s : State) : (runI iCasc1 s).vregs.regs 29#5 =
    (s.vregs.regs 29#5) := by
  rw [(agree s).v, sym_v29]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v30 : sym.v 30#5 = (.sub4s (.v 30#5) (.v 31#5)) := by decide +kernel
theorem out_v30 (s : State) : (runI iCasc1 s).vregs.regs 30#5 =
    (sub4s (s.vregs.regs 30#5) (s.vregs.regs 31#5)) := by
  rw [(agree s).v, sym_v30]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v31 : sym.v 31#5 = (.v 31#5) := by decide +kernel
theorem out_v31 (s : State) : (runI iCasc1 s).vregs.regs 31#5 =
    (s.vregs.regs 31#5) := by
  rw [(agree s).v, sym_v31]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x0 : sym.x 0#5 = (.reg 0#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x0 (s : State) : (runI iCasc1 s).regs.regs 0#5 =
    (s.regs.regs 0#5) := by
  rw [(agree s).x, sym_x0]; simp only [T.A.den]

theorem sym_x2 : sym.x 2#5 = (.reg 2#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x2 (s : State) : (runI iCasc1 s).regs.regs 2#5 =
    (s.regs.regs 2#5) := by
  rw [(agree s).x, sym_x2]; simp only [T.A.den]

theorem sym_x5 : sym.x 5#5 = (.reg 5#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x5 (s : State) : (runI iCasc1 s).regs.regs 5#5 =
    (s.regs.regs 5#5) := by
  rw [(agree s).x, sym_x5]; simp only [T.A.den]

theorem sym_m : sym.m = .init := by decide +kernel
theorem out_mem (s : State) : (runI iCasc1 s).mem =
    s.mem := by
  rw [(agree s).m, sym_m]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_f : sym.f.map (fun p => decide (p.1 = (.reg 5#5) ∧ p.2 = (.lit ((0x060#12).zeroExtend 64)))) = some true := by
  decide +kernel
theorem sym_f' : sym.f = some ((.reg 5#5), (.lit ((0x060#12).zeroExtend 64))) := by
  have h := sym_f
  cases e : sym.f with
  | none => rw [e] at h; cases h
  | some p =>
    rw [e] at h
    simp only [Option.map_some, Option.some.injEq, decide_eq_true_eq] at h
    obtain ⟨p1, p2⟩ := p
    simp only at h
    rw [h.1, h.2]
theorem out_flags (s : State) : (runI iCasc1 s).pstate =
    (AddWithCarry64 (s.regs.regs 5#5) (~~~((0x060#12).zeroExtend 64)) true).2 := by
  rw [(agree s).f, sym_f']; simp only [T.flagsDen, T.A.den]

end AesGcmAllKenc192.Casc1Seg
end

section
-- module Solutions.AesGcmKencD192.AllKenc192_Casc2Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmAllKenc192
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

theorem sCasc2 : Slice 43268 wCasc2 := by unfold Slice wCasc2; decide +kernel
theorem dCasc2 : wCasc2.map decode = iCasc2.map some := by decide +kernel
theorem gCasc2 : ∀ i ∈ iCasc2, Good i := by
  unfold iCasc2
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_ldr _ _ _
    | exact good_str _ _ _
    | exact good_ldp _ _ _ _
    | exact good_stp _ _ _ _
    | exact good_multi _ _ _ _ _ _ _ _

end AesGcmAllKenc192
end

section
-- module Solutions.AesGcmKencD192.AllKenc192_Casc2Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Casc2`
(function offsets 0xdd4 to 0xdf0) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmAllKenc192.Casc2Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmAllKenc192 AesGcmAllKenc192.T

theorem sym_ok : (T.run iCasc2 T.init).isSome = true := by decide +kernel

theorem agree (s : State) : T.Agree s (runI iCasc2 s) sym := by
  refine T.run_agree ?_ s
  have h := sym_ok
  unfold sym
  cases e : T.run iCasc2 T.init with
  | none => rw [e] at h; cases h
  | some a => rfl

theorem sym_v1 : sym.v 1#5 = (.v 1#5) := by decide +kernel
theorem out_v1 (s : State) : (runI iCasc2 s).vregs.regs 1#5 =
    (s.vregs.regs 1#5) := by
  rw [(agree s).v, sym_v1]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v3 : sym.v 3#5 = (.or (.v 1#5) (.v 1#5)) := by decide +kernel
theorem out_v3 (s : State) : (runI iCasc2 s).vregs.regs 3#5 =
    ((s.vregs.regs 1#5) ||| (s.vregs.regs 1#5)) := by
  rw [(agree s).v, sym_v3]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v4 : sym.v 4#5 = (.or (.v 3#5) (.v 3#5)) := by decide +kernel
theorem out_v4 (s : State) : (runI iCasc2 s).vregs.regs 4#5 =
    ((s.vregs.regs 3#5) ||| (s.vregs.regs 3#5)) := by
  rw [(agree s).v, sym_v4]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v5 : sym.v 5#5 = (.or (.v 4#5) (.v 4#5)) := by decide +kernel
theorem out_v5 (s : State) : (runI iCasc2 s).vregs.regs 5#5 =
    ((s.vregs.regs 4#5) ||| (s.vregs.regs 4#5)) := by
  rw [(agree s).v, sym_v5]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v6 : sym.v 6#5 = (.or (.v 5#5) (.v 5#5)) := by decide +kernel
theorem out_v6 (s : State) : (runI iCasc2 s).vregs.regs 6#5 =
    ((s.vregs.regs 5#5) ||| (s.vregs.regs 5#5)) := by
  rw [(agree s).v, sym_v6]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v7 : sym.v 7#5 = (.or (.v 6#5) (.v 6#5)) := by decide +kernel
theorem out_v7 (s : State) : (runI iCasc2 s).vregs.regs 7#5 =
    ((s.vregs.regs 6#5) ||| (s.vregs.regs 6#5)) := by
  rw [(agree s).v, sym_v7]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v9 : sym.v 9#5 = (.v 9#5) := by decide +kernel
theorem out_v9 (s : State) : (runI iCasc2 s).vregs.regs 9#5 =
    (s.vregs.regs 9#5) := by
  rw [(agree s).v, sym_v9]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v16 : sym.v 16#5 = (.v 16#5) := by decide +kernel
theorem out_v16 (s : State) : (runI iCasc2 s).vregs.regs 16#5 =
    (s.vregs.regs 16#5) := by
  rw [(agree s).v, sym_v16]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v17 : sym.v 17#5 = (.v 17#5) := by decide +kernel
theorem out_v17 (s : State) : (runI iCasc2 s).vregs.regs 17#5 =
    (s.vregs.regs 17#5) := by
  rw [(agree s).v, sym_v17]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v18 : sym.v 18#5 = (.v 18#5) := by decide +kernel
theorem out_v18 (s : State) : (runI iCasc2 s).vregs.regs 18#5 =
    (s.vregs.regs 18#5) := by
  rw [(agree s).v, sym_v18]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v19 : sym.v 19#5 = (.v 19#5) := by decide +kernel
theorem out_v19 (s : State) : (runI iCasc2 s).vregs.regs 19#5 =
    (s.vregs.regs 19#5) := by
  rw [(agree s).v, sym_v19]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v20 : sym.v 20#5 = (.v 20#5) := by decide +kernel
theorem out_v20 (s : State) : (runI iCasc2 s).vregs.regs 20#5 =
    (s.vregs.regs 20#5) := by
  rw [(agree s).v, sym_v20]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v21 : sym.v 21#5 = (.v 21#5) := by decide +kernel
theorem out_v21 (s : State) : (runI iCasc2 s).vregs.regs 21#5 =
    (s.vregs.regs 21#5) := by
  rw [(agree s).v, sym_v21]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v22 : sym.v 22#5 = (.v 22#5) := by decide +kernel
theorem out_v22 (s : State) : (runI iCasc2 s).vregs.regs 22#5 =
    (s.vregs.regs 22#5) := by
  rw [(agree s).v, sym_v22]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v23 : sym.v 23#5 = (.v 23#5) := by decide +kernel
theorem out_v23 (s : State) : (runI iCasc2 s).vregs.regs 23#5 =
    (s.vregs.regs 23#5) := by
  rw [(agree s).v, sym_v23]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v24 : sym.v 24#5 = (.v 24#5) := by decide +kernel
theorem out_v24 (s : State) : (runI iCasc2 s).vregs.regs 24#5 =
    (s.vregs.regs 24#5) := by
  rw [(agree s).v, sym_v24]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v25 : sym.v 25#5 = (.v 25#5) := by decide +kernel
theorem out_v25 (s : State) : (runI iCasc2 s).vregs.regs 25#5 =
    (s.vregs.regs 25#5) := by
  rw [(agree s).v, sym_v25]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v29 : sym.v 29#5 = (.v 29#5) := by decide +kernel
theorem out_v29 (s : State) : (runI iCasc2 s).vregs.regs 29#5 =
    (s.vregs.regs 29#5) := by
  rw [(agree s).v, sym_v29]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v30 : sym.v 30#5 = (.sub4s (.v 30#5) (.v 31#5)) := by decide +kernel
theorem out_v30 (s : State) : (runI iCasc2 s).vregs.regs 30#5 =
    (sub4s (s.vregs.regs 30#5) (s.vregs.regs 31#5)) := by
  rw [(agree s).v, sym_v30]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v31 : sym.v 31#5 = (.v 31#5) := by decide +kernel
theorem out_v31 (s : State) : (runI iCasc2 s).vregs.regs 31#5 =
    (s.vregs.regs 31#5) := by
  rw [(agree s).v, sym_v31]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x0 : sym.x 0#5 = (.reg 0#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x0 (s : State) : (runI iCasc2 s).regs.regs 0#5 =
    (s.regs.regs 0#5) := by
  rw [(agree s).x, sym_x0]; simp only [T.A.den]

theorem sym_x2 : sym.x 2#5 = (.reg 2#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x2 (s : State) : (runI iCasc2 s).regs.regs 2#5 =
    (s.regs.regs 2#5) := by
  rw [(agree s).x, sym_x2]; simp only [T.A.den]

theorem sym_x5 : sym.x 5#5 = (.reg 5#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x5 (s : State) : (runI iCasc2 s).regs.regs 5#5 =
    (s.regs.regs 5#5) := by
  rw [(agree s).x, sym_x5]; simp only [T.A.den]

theorem sym_m : sym.m = .init := by decide +kernel
theorem out_mem (s : State) : (runI iCasc2 s).mem =
    s.mem := by
  rw [(agree s).m, sym_m]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_f : sym.f.map (fun p => decide (p.1 = (.reg 5#5) ∧ p.2 = (.lit ((0x050#12).zeroExtend 64)))) = some true := by
  decide +kernel
theorem sym_f' : sym.f = some ((.reg 5#5), (.lit ((0x050#12).zeroExtend 64))) := by
  have h := sym_f
  cases e : sym.f with
  | none => rw [e] at h; cases h
  | some p =>
    rw [e] at h
    simp only [Option.map_some, Option.some.injEq, decide_eq_true_eq] at h
    obtain ⟨p1, p2⟩ := p
    simp only at h
    rw [h.1, h.2]
theorem out_flags (s : State) : (runI iCasc2 s).pstate =
    (AddWithCarry64 (s.regs.regs 5#5) (~~~((0x050#12).zeroExtend 64)) true).2 := by
  rw [(agree s).f, sym_f']; simp only [T.flagsDen, T.A.den]

end AesGcmAllKenc192.Casc2Seg
end

section
-- module Solutions.AesGcmKencD192.AllKenc192_LoopChain
/-! # `chainBody` / `chainTail` with the table readable only at `[x3 + 32, x3 + 224)`

The contract owns `Xi` (16 bytes) and the table from `Xi + 32`; the 16 bytes between are not
owned, and neither segment reads them. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmAllKenc192

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

theorem RdT.perm {s : State} {b : Option (BitVec 5)} {o len : Nat} (h : RdT s.mem (baseVal s b))
    (h1 : 32 ≤ o) (h2 : o + len ≤ 224) : Perm0 s ⟨b, o, len, false⟩ := h o len h1 h2


end AesGcmAllKenc192
end

section
-- module Solutions.AesGcmKencD192.AllKenc_KdecCtr
/-! # Mathematics of the unroll8 decrypt kernels, independent of the machine code

* counter mode over whole blocks, block by block (`gctr_blocks`);
* the code's 32-bit counter (`rev32`, add to lane 3, `rev32`) is `incN` (`ctr_bytes`);
* GHASH over concatenated byte strings (`ghashFrom_append`);
* the aggregated GHASH of any number of blocks with one sum of products by `H^n … H^1`
  (`G_agg`), which the kernels use with 1 to 8 blocks. -/

namespace AesGcmAllKencMath

open AesGcmDebian Sp80038D Fips197 AesGcmGh

/-! ## Chunks -/

theorem chunks16_length (x : List (BitVec 8)) (n : Nat) (hx : x.length = 16 * n) :
    (chunks16 x).length = n := by
  simp [chunks16, hx]; omega

theorem chunks16_append (a b : List (BitVec 8)) (n : Nat) (ha : a.length = 16 * n) :
    chunks16 (a ++ b) = chunks16 a ++ chunks16 b := by
  unfold chunks16
  have h1 : ((a ++ b).length + 15) / 16 = n + (b.length + 15) / 16 := by
    simp [ha]; omega
  have h2 : (a.length + 15) / 16 = n := by omega
  rw [h1, h2, List.range_add, List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro i hi
    have hi : i < n := List.mem_range.mp hi
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length]
    simp [ha]; omega
  · apply List.map_congr_left
    intro i _
    simp only [Function.comp]
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
    congr 2
    omega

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

theorem incN_add (a b : Nat) (c : BitVec 128) : incN (a + b) c = incN b (incN a c) := by
  induction a generalizing c with
  | zero => simp [incN]
  | succ a ih => rw [Nat.succ_add]; exact ih (inc32 c)

theorem ctrFlat_append (E : BitVec 128 → List (BitVec 8)) (icb : BitVec 128)
    (A B : List (List (BitVec 8))) :
    ((A ++ B).zipIdx.flatMap fun p => xorBytes p.1 (E (incN p.2 icb))) =
      (A.zipIdx.flatMap fun p => xorBytes p.1 (E (incN p.2 icb))) ++
      (B.zipIdx.flatMap fun p => xorBytes p.1 (E (incN p.2 (incN A.length icb)))) := by
  rw [List.zipIdx_append, List.flatMap_append, Nat.zero_add]
  congr 1
  rw [List.zipIdx_eq_map_add (l := B) (i := A.length), List.flatMap_map]
  congr 1
  funext p
  simp only [Prod.map, id_eq, incN_add]

/-- `GCTR` splits at a block boundary, the second part starting at the advanced counter. -/
theorem gctr_append (key a b : List (BitVec 8)) (icb : BitVec 128) (n : Nat) (ha : a.length = 16 * n) :
    gctr key icb (a ++ b) = gctr key icb a ++ gctr key (incN n icb) b := by
  have h := ctrFlat_append (fun c => encrypt key (bytesOfBlock c)) icb (chunks16 a) (chunks16 b)
  rw [chunks16_length a n ha, ← chunks16_append a b n ha] at h
  exact (gctr_eq_flatMap key (a ++ b) icb).trans (h.trans (by
    exact congrArg₂ (· ++ ·) (gctr_eq_flatMap key a icb).symm
      (gctr_eq_flatMap key b (incN n icb)).symm))

theorem gctr_block (key x : List (BitVec 8)) (icb : BitVec 128) (hx : x.length = 16) :
    gctr key icb x = xorBytes x (encrypt key (bytesOfBlock icb)) := by
  have h : chunks16 x = [x] := by
    unfold chunks16
    rw [show (x.length + 15) / 16 = 1 by omega]
    simp [List.take_of_length_le (Nat.le_of_eq hx)]
  rw [gctr_eq_flatMap, h]
  simp [incN]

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

end AesGcmAllKencMath
end

section
-- module Solutions.AesGcmKencD192.AllKenc_KdecAes
/-! # The AES bridge: `AESE`/`AESMC` against FIPS 197 (ported from our AES-GCM pilot), and the
decrypt kernels' per-block output

`evalAesOp` unrolls under `simp` into an OR of shifted bytes; `byte_ofNat_shift` extracts one
byte from such a chain. The semantics' tables (`aesSBoxTable`, `gfMul`) agree with FIPS 197's
`SBOX`/`XTIMES` on all 256 bytes (`decide +kernel`). -/

set_option autoImplicit false

namespace AesGcmAllKencMath

open Arm64 AesGcmDebian Fips197


/-! ## On byte lists -/


/-! ## The cipher -/

/-! ## Lengths and block-boundary splits (the loop invariant on the output buffer) -/

theorem encrypt_length {key ks : List (BitVec 8)} (h : KeySchedOk key ks) (p : List (BitVec 8)) :
    (encrypt key p).length = 16 := by
  obtain ⟨hk, hl, ht, _⟩ := h
  have hr : rounds key.length ≤ 14 := by rcases hk with h | h | h <;> simp [rounds, h]
  have he : (expandedKey key).length = 16 * (rounds key.length + 1) := by
    rw [← ht, List.length_take, hl]; omega
  unfold encrypt cipher
  simp only [xorBytes, List.length_zipWith, List.length_take, List.length_drop, he]
  have : ∀ l : List (BitVec 8), (shiftRows l).length = 16 := fun l => by simp [shiftRows]
  rw [this]; omega

theorem gctr_length {key ks : List (BitVec 8)} (h : KeySchedOk key ks) (x : List (BitVec 8)) :
    ∀ (n : Nat) (c : BitVec 128), x.length = 16 * n → (Sp80038D.gctr key c x).length = x.length := by
  intro n
  induction n generalizing x with
  | zero =>
    intro c hx
    have : x = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; rfl
  | succ n ih =>
    intro c hx
    have h1 : (x.take 16).length = 16 := by rw [List.length_take]; omega
    have h2 : (x.drop 16).length = 16 * n := by rw [List.length_drop]; omega
    conv_lhs => rw [← List.take_append_drop 16 x]
    rw [gctr_append key (x.take 16) (x.drop 16) c 1 (by omega), List.length_append,
      gctr_block key (x.take 16) c h1, ih (x.drop 16) _ h2, xorBytes, List.length_zipWith,
      encrypt_length h, h1, h2]
    omega

end AesGcmAllKencMath
end

section
-- module Solutions.AesGcmKencD192.AllKenc192_LoopMath
/-! # The segments' math against FIPS 197 and SP 800-38D

`rev32s`/`add4s`/`ctrN` are the counter `inc_32`; `aes12` is `encrypt`; `red8`/`accL`/`accH`/`accM`
over the table `htable H` are GHASH. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmAllKenc192

open Arm64 AesGcmAllFw AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197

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
  rw [AesGcmAllKencMath.blockOfBytes_leBytes]
  unfold swap64 AesGcmAllFw.rev64
  rw [lo_append, hi_append, revD_eq, revD_eq]
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [byteRev64, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
    BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth]
  interval_cases i <;> simp [-BitVec.getLsbD_eq_getElem]

/-! ## The counter -/

theorem addTop_addTop (a b : BitVec 32) (w : BitVec 128) :
    AesGcmAllKencMath.addTop b (AesGcmAllKencMath.addTop a w) = AesGcmAllKencMath.addTop (a + b) w := by
  have h1 : (AesGcmAllKencMath.addTop a w).extractLsb' 96 32 = w.extractLsb' 96 32 + a := by
    unfold AesGcmAllKencMath.addTop
    apply BitVec.eq_of_getLsbD_eq; intro i hi'
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi', show ¬ 96 + i < 96 by omega]
  have h2 : (AesGcmAllKencMath.addTop a w).extractLsb' 0 96 = w.extractLsb' 0 96 := by
    unfold AesGcmAllKencMath.addTop
    apply BitVec.eq_of_getLsbD_eq; intro i hi'
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi']
  show (_ ++ _) = _
  rw [h1, h2, BitVec.add_assoc]; rfl

/-! ## The cipher -/

/-! ## The table -/

theorem kara_eq (t : BitVec 128) : kara t = lo t ^^^ hi t := by
  rw [BitVec.xor_comm]; rfl

end AesGcmAllKenc192
end

section
-- module Solutions.AesGcmKencD192.AllKenc192_LoopMem
/-! # Memory facts for the loop: 128-bit stores, reads of unchanged cells, the table layout -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmAllKenc192

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197

/-! ## Stores -/

theorem w128_cells (m : Memory) (a b : BitVec 64) (v : BitVec 128)
    (h : ∀ j, j < 16 → b ≠ a + BitVec.ofNat 64 j) : (m.write128 a v).cells b = m.cells b := by
  have h0 : b ≠ a := by simpa using h 0 (by omega)
  have h1 : b ≠ a + 1#64 := h 1 (by omega)
  have h2 : b ≠ a + 2#64 := h 2 (by omega)
  have h3 : b ≠ a + 3#64 := h 3 (by omega)
  have h4 : b ≠ a + 4#64 := h 4 (by omega)
  have h5 : b ≠ a + 5#64 := h 5 (by omega)
  have h6 : b ≠ a + 6#64 := h 6 (by omega)
  have h7 : b ≠ a + 7#64 := h 7 (by omega)
  have h8 : b ≠ a + 8#64 := h 8 (by omega)
  have h9 : b ≠ a + 9#64 := h 9 (by omega)
  have h10 : b ≠ a + 10#64 := h 10 (by omega)
  have h11 : b ≠ a + 11#64 := h 11 (by omega)
  have h12 : b ≠ a + 12#64 := h 12 (by omega)
  have h13 : b ≠ a + 13#64 := h 13 (by omega)
  have h14 : b ≠ a + 14#64 := h 14 (by omega)
  have h15 : b ≠ a + 15#64 := h 15 (by omega)
  simp only [Memory.write128, Memory.write64, Memory.write8, BitVec.add_assoc, BitVec.reduceAdd,
    BitVec.add_zero, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, if_false]

theorem w128_perm (m : Memory) (a b : BitVec 64) (v : BitVec 128) :
    (m.write128 a v).perm b = m.perm b := by
  simp only [Memory.write128, Memory.write64, Memory.perm_write8']

theorem w128_in (m : Memory) (a : BitVec 64) (v : BitVec 128) (j : Nat) (hj : j < 16) :
    (m.write128 a v).read8 (a + BitVec.ofNat 64 j) = v.extractLsb' (8 * j) 8 ∧
    (m.write128 a v).isLazyFree (a + BitVec.ofNat 64 j) = false := by
  constructor <;>
  · interval_cases j <;>
    simp (disch := (rw [Ne, BitVec.add_right_inj]; decide)) only [Memory.write128, Memory.write64,
      BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat, Memory.read8_write8_ne',
      Memory.read8_write8_same', Memory.isLazyFree_write8_ne', Memory.isLazyFree_write8_same'] <;>
    (try (apply BitVec.eq_of_getLsbD_eq; intro i hi'; simp [hi', -BitVec.getLsbD_eq_getElem,
      show i < 64 by omega, show 8 + i < 64 by omega, show 16 + i < 64 by omega,
      show 24 + i < 64 by omega, show 32 + i < 64 by omega, show 40 + i < 64 by omega,
      show 48 + i < 64 by omega, show 56 + i < 64 by omega, ← Nat.add_assoc]))

theorem off_ne (a : BitVec 64) {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : x ≠ y) :
    a + BitVec.ofNat 64 x ≠ a + BitVec.ofNat 64 y := by
  intro e
  have := congrArg BitVec.toNat (BitVec.add_right_inj a |>.mp e)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
  exact h this

theorem wb_cells (m : Memory) (a b : BitVec 64) (f : Nat → BitVec 128) :
    ∀ n, (∀ j, j < 16 * n → b ≠ a + BitVec.ofNat 64 j) →
      (writeBlocks m a f n).cells b = m.cells b
  | 0, _ => rfl
  | n + 1, h => by
    show (Memory.write128 _ _ _).cells b = _
    rw [w128_cells, wb_cells m a b f n (fun j hj => h j (by omega))]
    intro j hj
    rw [add_add_ofNat]; exact h _ (by omega)

theorem wb_perm (m : Memory) (a b : BitVec 64) (f : Nat → BitVec 128) :
    ∀ n, (writeBlocks m a f n).perm b = m.perm b
  | 0 => rfl
  | n + 1 => by
    show (Memory.write128 _ _ _).perm b = _
    rw [w128_perm, wb_perm m a b f n]

theorem wb_mono (m : Memory) (a : BitVec 64) (f : Nat → BitVec 128) :
    ∀ n, Mono m (writeBlocks m a f n)
  | 0 => Mono.refl m
  | n + 1 => Mono.trans (wb_mono m a f n) (mono_write128 _ _ _)

theorem read8_cells {m m' : Memory} {a : BitVec 64} (h : m'.cells a = m.cells a) :
    m'.read8 a = m.read8 a := by simp only [Memory.read8, h]

theorem lazy_cells {m m' : Memory} {a : BitVec 64} (h : m'.cells a = m.cells a) :
    m'.isLazyFree a = m.isLazyFree a := by simp only [Memory.isLazyFree, h]

theorem wb_in (m : Memory) (a : BitVec 64) (f : Nat → BitVec 128) :
    ∀ n, 16 * n ≤ 2 ^ 64 → ∀ i j, i < n → j < 16 →
      (writeBlocks m a f n).read8 (a + BitVec.ofNat 64 (16 * i + j)) = (f i).extractLsb' (8 * j) 8 ∧
      (writeBlocks m a f n).isLazyFree (a + BitVec.ofNat 64 (16 * i + j)) = false
  | 0, _, _, _, hi', _ => by omega
  | n + 1, hn, i, j, hi', hj => by
    show (Memory.write128 _ _ _).read8 _ = _ ∧ (Memory.write128 _ _ _).isLazyFree _ = false
    by_cases h : i = n
    · subst h
      have := w128_in (writeBlocks m a f i) (a + BitVec.ofNat 64 (16 * i)) (f i) j hj
      rwa [add_add_ofNat] at this
    · have c : (Memory.write128 (writeBlocks m a f n) (a + BitVec.ofNat 64 (16 * n)) (f n)).cells
          (a + BitVec.ofNat 64 (16 * i + j)) =
          (writeBlocks m a f n).cells (a + BitVec.ofNat 64 (16 * i + j)) := by
        refine w128_cells _ _ _ _ fun t ht => ?_
        rw [add_add_ofNat]
        exact off_ne a (by omega) (by omega) (by omega)
      rw [read8_cells c, lazy_cells c]
      exact wb_in m a f n (by omega) i j (by omega) hj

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
  rw [read128_congr (m := m) (fun j hj => by rw [add_add_ofNat]; exact hc j hj)]
  apply List.ext_getElem
  · simp [leBytes]; omega
  · intro j h1 h2
    have hj : j < 16 := by simpa [leBytes] using h1
    rw [leBytes_getElem, read128_of h off hn j hj]
    simp

/-! ## The table and the key from their bytes -/

/-! ## Block lists -/

/-! ## The loop branch -/

end AesGcmAllKenc192
end

section
-- module Solutions.AesGcmKencD192.AllKenc192_Wok
/-! # Stores keep the anonymous bit and never set `lazyFree`

`WOk m0 m`: every byte has the same `isAnon` bit in `m` as in `m0`, and a byte lazy-free in `m` was
lazy-free in `m0`.  Every store (`write8` and the wider ones built from it) preserves this, so it
holds between the entry memory and any memory reached by stores only. -/

set_option autoImplicit false

namespace AesGcmAllKenc192

open Arm64 Arm64.Obj AesGcmAllFw

theorem WOk.refl (m : Memory) : WOk m m := ⟨fun _ => rfl, fun _ h => h⟩

theorem WOk.trans {a b c : Memory} (h : WOk a b) (k : WOk b c) : WOk a c :=
  ⟨fun x => (k.anon x).trans (h.anon x), fun x y => h.lazy x (k.lazy x y)⟩

theorem wok_write8 (m : Memory) (x : BitVec 64) (v : BitVec 8) : WOk m (m.write8 x v) := by
  refine ⟨fun a => Memory.isAnon_write8' m x a v, fun a h => ?_⟩
  by_cases e : a = x
  · subst e; rw [Memory.isLazyFree_write8_same'] at h; cases h
  · rwa [Memory.isLazyFree_write8_ne' _ _ e] at h

theorem wok_write64 (m : Memory) (x : BitVec 64) (v : BitVec 64) : WOk m (m.write64 x v) := by
  unfold Memory.write64
  dsimp only
  exact ((((((((wok_write8 _ _ _).trans (wok_write8 _ _ _)).trans (wok_write8 _ _ _)).trans
    (wok_write8 _ _ _)).trans (wok_write8 _ _ _)).trans (wok_write8 _ _ _)).trans
    (wok_write8 _ _ _)).trans (wok_write8 _ _ _))

theorem wok_write128 (m : Memory) (x : BitVec 64) (v : BitVec 128) : WOk m (m.write128 x v) := by
  unfold Memory.write128
  dsimp only
  exact (wok_write64 _ _ _).trans (wok_write64 _ _ _)

theorem wok_writeBlocks (m : Memory) (a : BitVec 64) (f : Nat → BitVec 128) :
    ∀ n, WOk m (writeBlocks m a f n)
  | 0 => WOk.refl m
  | n + 1 => (wok_writeBlocks m a f n).trans (wok_write128 _ _ _)

end AesGcmAllKenc192
end

section
-- module Solutions.AesGcmKencD192.AllKenc192_LoopInv
/-! # The invariant of the main loop of the 192-bit encrypt kernel

`Layout g m0`: what is known of the memory `m0` the invariant refers to (any memory from which only
output bytes below the current block differ). `At pl g off k s`: at function offset `off`, with `k`
blocks encrypted and written, the last eight of them still in `v8`–`v15` and not yet hashed.

`hsigned` (the input does not cross the signed boundary `2^63`) is NOT implied by the published
contract `kernelSpec`; the code compares pointers with signed `b.ge`/`b.lt`. -/

set_option autoImplicit false

namespace AesGcmAllKenc192

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197

theorem y_length {g : LG} {m0 : Memory} (L : Layout g m0) : g.y.length = 16 * g.N := by
  rw [LG.y, AesGcmAllKencMath.gctr_length L.sched g.x g.N _ L.xLen, L.xLen]

end AesGcmAllKenc192
end

section
-- module Solutions.AesGcmKencD192.AllKenc192_Loop
/-! # The main loop of the 192-bit encrypt kernel and the segment after it

`body_step` (one iteration, `+0x390 … +0x7f4`), `loop_run` (from `+0x390` to `+0x7f8`),
`after_loop` (`+0x7f8 … +0xbe0`), `loop_to_tail`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmAllKenc192

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

/-- The input blocks from `k` on are still those of the message. -/
theorem in_block (L : Layout g m0) {m : Memory} {k : Nat} (M : MemAt g m0 m k) (j : Nat)
    (hk : k ≤ j) (hj : j < g.N) :
    leBytes 16 (m.read128 (g.inp + BitVec.ofNat 64 (16 * j))) = (g.x.drop (16 * j)).take 16 := by
  have hb := L.bound
  refine leBytes_read128 L.inR (16 * j) (by rw [L.xLen]; omega) fun t ht => ?_
  refine M.frame _ fun i hi' e => ?_
  have := L.sep (16 * j + t) i (by omega) (by omega) e
  omega

theorem disj_cells {m : Memory} {k : Nat} (M : MemAt g m0 m k) (hk : k ≤ g.N) {a : BitVec 64}
    {i : Nat} (h : g.Disj a i) : m.cells (a + BitVec.ofNat 64 i) = m0.cells (a + BitVec.ofNat 64 i) :=
  M.frame _ fun j hj => h j (by omega)

theorem disj_read128 {m : Memory} {k : Nat} (M : MemAt g m0 m k) (hk : k ≤ g.N) {a : BitVec 64}
    {o : Nat} (h : ∀ t, t < 16 → g.Disj a (o + t)) :
    m.read128 (a + BitVec.ofNat 64 o) = m0.read128 (a + BitVec.ofNat 64 o) :=
  read128_congr fun t ht => by
    rw [add_add_ofNat]; exact disj_cells M hk (h t ht)

end

end AesGcmAllKenc192
end

section
-- module Solutions.AesGcmKencD192.AllKenc192_Stage1Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmAllKenc192
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

theorem sStage1 : Slice 43404 wStage1 := by unfold Slice wStage1; decide +kernel
theorem dStage1 : wStage1.map decode = iStage1.map some := by decide +kernel
theorem gStage1 : ∀ i ∈ iStage1, Good i := by
  unfold iStage1
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_ldr _ _ _
    | exact good_str _ _ _
    | exact good_ldp _ _ _ _
    | exact good_stp _ _ _ _
    | exact good_multi _ _ _ _ _ _ _ _

end AesGcmAllKenc192
end

section
-- module Solutions.AesGcmKencD192.AllKenc192_Stage1Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Stage1`
(function offsets 0xe5c to 0xe8c) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmAllKenc192.Stage1Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmAllKenc192 AesGcmAllKenc192.T

theorem sym_ok : (T.run iStage1 T.init).isSome = true := by decide +kernel

theorem agree (s : State) : T.Agree s (runI iStage1 s) sym := by
  refine T.run_agree ?_ s
  have h := sym_ok
  unfold sym
  cases e : T.run iStage1 T.init with
  | none => rw [e] at h; cases h
  | some a => rfl

theorem sym_v2 : sym.v 2#5 = (.v 2#5) := by decide +kernel
theorem out_v2 (s : State) : (runI iStage1 s).vregs.regs 2#5 =
    (s.vregs.regs 2#5) := by
  rw [(agree s).v, sym_v2]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v3 : sym.v 3#5 = (.v 3#5) := by decide +kernel
theorem out_v3 (s : State) : (runI iStage1 s).vregs.regs 3#5 =
    (s.vregs.regs 3#5) := by
  rw [(agree s).v, sym_v3]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v4 : sym.v 4#5 = (.v 4#5) := by decide +kernel
theorem out_v4 (s : State) : (runI iStage1 s).vregs.regs 4#5 =
    (s.vregs.regs 4#5) := by
  rw [(agree s).v, sym_v4]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v5 : sym.v 5#5 = (.v 5#5) := by decide +kernel
theorem out_v5 (s : State) : (runI iStage1 s).vregs.regs 5#5 =
    (s.vregs.regs 5#5) := by
  rw [(agree s).v, sym_v5]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v6 : sym.v 6#5 = (.v 6#5) := by decide +kernel
theorem out_v6 (s : State) : (runI iStage1 s).vregs.regs 6#5 =
    (s.vregs.regs 6#5) := by
  rw [(agree s).v, sym_v6]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v7 : sym.v 7#5 = (.v 7#5) := by decide +kernel
theorem out_v7 (s : State) : (runI iStage1 s).vregs.regs 7#5 =
    (s.vregs.regs 7#5) := by
  rw [(agree s).v, sym_v7]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v9 : sym.v 9#5 = (.xor3 (.q (.w128 .init (.reg 2#5) (.v 9#5)) (.reg 0#5)) (.v 1#5) (.v 29#5)) := by decide +kernel
theorem out_v9 (s : State) : (runI iStage1 s).vregs.regs 9#5 =
    ((Memory.read128 (Memory.write128 s.mem (s.regs.regs 2#5) (s.vregs.regs 9#5)) (s.regs.regs 0#5)) ^^^ (s.vregs.regs 1#5) ^^^ (s.vregs.regs 29#5)) := by
  rw [(agree s).v, sym_v9]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v16 : sym.v 16#5 = .zero := by decide +kernel
theorem out_v16 (s : State) : (runI iStage1 s).vregs.regs 16#5 =
    (0#128) := by
  rw [(agree s).v, sym_v16]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v17 : sym.v 17#5 = (.pmull2 (.xor (.rev64 (.v 9#5)) (.v 16#5)) (.v 25#5)) := by decide +kernel
theorem out_v17 (s : State) : (runI iStage1 s).vregs.regs 17#5 =
    (pmull2 ((AesGcmAllFw.rev64 (s.vregs.regs 9#5)) ^^^ (s.vregs.regs 16#5)) (s.vregs.regs 25#5)) := by
  rw [(agree s).v, sym_v17]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v18 : sym.v 18#5 = (.pmull (.xor8 (.insE 0 1 (.xor (.rev64 (.v 9#5)) (.v 16#5)) (.v 27#5)) (.xor (.rev64 (.v 9#5)) (.v 16#5))) (.insE 0 1 (.v 24#5) (.v 18#5))) := by decide +kernel
theorem out_v18 (s : State) : (runI iStage1 s).vregs.regs 18#5 =
    (pmull (xor8 (setLane (s.vregs.regs 27#5) 0 (getSimdLane ((AesGcmAllFw.rev64 (s.vregs.regs 9#5)) ^^^ (s.vregs.regs 16#5)) 64 1)) ((AesGcmAllFw.rev64 (s.vregs.regs 9#5)) ^^^ (s.vregs.regs 16#5))) (setLane (s.vregs.regs 18#5) 0 (getSimdLane (s.vregs.regs 24#5) 64 1))) := by
  rw [(agree s).v, sym_v18]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v19 : sym.v 19#5 = (.pmull (.xor (.rev64 (.v 9#5)) (.v 16#5)) (.v 25#5)) := by decide +kernel
theorem out_v19 (s : State) : (runI iStage1 s).vregs.regs 19#5 =
    (pmull ((AesGcmAllFw.rev64 (s.vregs.regs 9#5)) ^^^ (s.vregs.regs 16#5)) (s.vregs.regs 25#5)) := by
  rw [(agree s).v, sym_v19]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v20 : sym.v 20#5 = (.v 20#5) := by decide +kernel
theorem out_v20 (s : State) : (runI iStage1 s).vregs.regs 20#5 =
    (s.vregs.regs 20#5) := by
  rw [(agree s).v, sym_v20]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v21 : sym.v 21#5 = (.v 21#5) := by decide +kernel
theorem out_v21 (s : State) : (runI iStage1 s).vregs.regs 21#5 =
    (s.vregs.regs 21#5) := by
  rw [(agree s).v, sym_v21]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v22 : sym.v 22#5 = (.v 22#5) := by decide +kernel
theorem out_v22 (s : State) : (runI iStage1 s).vregs.regs 22#5 =
    (s.vregs.regs 22#5) := by
  rw [(agree s).v, sym_v22]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v23 : sym.v 23#5 = (.v 23#5) := by decide +kernel
theorem out_v23 (s : State) : (runI iStage1 s).vregs.regs 23#5 =
    (s.vregs.regs 23#5) := by
  rw [(agree s).v, sym_v23]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v24 : sym.v 24#5 = (.v 24#5) := by decide +kernel
theorem out_v24 (s : State) : (runI iStage1 s).vregs.regs 24#5 =
    (s.vregs.regs 24#5) := by
  rw [(agree s).v, sym_v24]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v25 : sym.v 25#5 = (.v 25#5) := by decide +kernel
theorem out_v25 (s : State) : (runI iStage1 s).vregs.regs 25#5 =
    (s.vregs.regs 25#5) := by
  rw [(agree s).v, sym_v25]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v29 : sym.v 29#5 = (.v 29#5) := by decide +kernel
theorem out_v29 (s : State) : (runI iStage1 s).vregs.regs 29#5 =
    (s.vregs.regs 29#5) := by
  rw [(agree s).v, sym_v29]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v30 : sym.v 30#5 = (.v 30#5) := by decide +kernel
theorem out_v30 (s : State) : (runI iStage1 s).vregs.regs 30#5 =
    (s.vregs.regs 30#5) := by
  rw [(agree s).v, sym_v30]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x0 : sym.x 0#5 = (.add (.reg 0#5) 0x0000000000000010#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x0 (s : State) : (runI iStage1 s).regs.regs 0#5 =
    ((s.regs.regs 0#5) + 0x0000000000000010#64) := by
  rw [(agree s).x, sym_x0]; simp only [T.A.den]

theorem sym_x2 : sym.x 2#5 = (.add (.reg 2#5) 16#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x2 (s : State) : (runI iStage1 s).regs.regs 2#5 =
    ((s.regs.regs 2#5) + 16#64) := by
  rw [(agree s).x, sym_x2]; simp only [T.A.den]

theorem sym_m : sym.m = (.w128 .init (.reg 2#5) (.v 9#5)) := by decide +kernel
theorem out_mem (s : State) : (runI iStage1 s).mem =
    (Memory.write128 s.mem (s.regs.regs 2#5) (s.vregs.regs 9#5)) := by
  rw [(agree s).m, sym_m]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

end AesGcmAllKenc192.Stage1Seg
end

section
-- module Solutions.AesGcmKencD192.AllKenc192_Stage2Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmAllKenc192
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

theorem sStage2 : Slice 43452 wStage2 := by unfold Slice wStage2; decide +kernel
theorem dStage2 : wStage2.map decode = iStage2.map some := by decide +kernel
theorem gStage2 : ∀ i ∈ iStage2, Good i := by
  unfold iStage2
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_ldr _ _ _
    | exact good_str _ _ _
    | exact good_ldp _ _ _ _
    | exact good_stp _ _ _ _
    | exact good_multi _ _ _ _ _ _ _ _

end AesGcmAllKenc192
end

section
-- module Solutions.AesGcmKencD192.AllKenc192_Stage2Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Stage2`
(function offsets 0xe8c to 0xec4) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmAllKenc192.Stage2Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmAllKenc192 AesGcmAllKenc192.T

theorem sym_ok : (T.run iStage2 T.init).isSome = true := by decide +kernel

theorem agree (s : State) : T.Agree s (runI iStage2 s) sym := by
  refine T.run_agree ?_ s
  have h := sym_ok
  unfold sym
  cases e : T.run iStage2 T.init with
  | none => rw [e] at h; cases h
  | some a => rfl

theorem sym_v3 : sym.v 3#5 = (.v 3#5) := by decide +kernel
theorem out_v3 (s : State) : (runI iStage2 s).vregs.regs 3#5 =
    (s.vregs.regs 3#5) := by
  rw [(agree s).v, sym_v3]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v4 : sym.v 4#5 = (.v 4#5) := by decide +kernel
theorem out_v4 (s : State) : (runI iStage2 s).vregs.regs 4#5 =
    (s.vregs.regs 4#5) := by
  rw [(agree s).v, sym_v4]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v5 : sym.v 5#5 = (.v 5#5) := by decide +kernel
theorem out_v5 (s : State) : (runI iStage2 s).vregs.regs 5#5 =
    (s.vregs.regs 5#5) := by
  rw [(agree s).v, sym_v5]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v6 : sym.v 6#5 = (.v 6#5) := by decide +kernel
theorem out_v6 (s : State) : (runI iStage2 s).vregs.regs 6#5 =
    (s.vregs.regs 6#5) := by
  rw [(agree s).v, sym_v6]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v7 : sym.v 7#5 = (.v 7#5) := by decide +kernel
theorem out_v7 (s : State) : (runI iStage2 s).vregs.regs 7#5 =
    (s.vregs.regs 7#5) := by
  rw [(agree s).v, sym_v7]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v9 : sym.v 9#5 = (.xor3 (.q (.w128 .init (.reg 2#5) (.v 9#5)) (.reg 0#5)) (.v 2#5) (.v 29#5)) := by decide +kernel
theorem out_v9 (s : State) : (runI iStage2 s).vregs.regs 9#5 =
    ((Memory.read128 (Memory.write128 s.mem (s.regs.regs 2#5) (s.vregs.regs 9#5)) (s.regs.regs 0#5)) ^^^ (s.vregs.regs 2#5) ^^^ (s.vregs.regs 29#5)) := by
  rw [(agree s).v, sym_v9]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v16 : sym.v 16#5 = .zero := by decide +kernel
theorem out_v16 (s : State) : (runI iStage2 s).vregs.regs 16#5 =
    (0#128) := by
  rw [(agree s).v, sym_v16]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v17 : sym.v 17#5 = (.xor (.v 17#5) (.pmull2 (.xor (.rev64 (.v 9#5)) (.v 16#5)) (.v 23#5))) := by decide +kernel
theorem out_v17 (s : State) : (runI iStage2 s).vregs.regs 17#5 =
    ((s.vregs.regs 17#5) ^^^ (pmull2 ((AesGcmAllFw.rev64 (s.vregs.regs 9#5)) ^^^ (s.vregs.regs 16#5)) (s.vregs.regs 23#5))) := by
  rw [(agree s).v, sym_v17]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v18 : sym.v 18#5 = (.xor (.v 18#5) (.pmull (.xor8 (.insE 0 1 (.xor (.rev64 (.v 9#5)) (.v 16#5)) (.v 27#5)) (.xor (.rev64 (.v 9#5)) (.v 16#5))) (.v 24#5))) := by decide +kernel
theorem out_v18 (s : State) : (runI iStage2 s).vregs.regs 18#5 =
    ((s.vregs.regs 18#5) ^^^ (pmull (xor8 (setLane (s.vregs.regs 27#5) 0 (getSimdLane ((AesGcmAllFw.rev64 (s.vregs.regs 9#5)) ^^^ (s.vregs.regs 16#5)) 64 1)) ((AesGcmAllFw.rev64 (s.vregs.regs 9#5)) ^^^ (s.vregs.regs 16#5))) (s.vregs.regs 24#5))) := by
  rw [(agree s).v, sym_v18]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v19 : sym.v 19#5 = (.xor (.v 19#5) (.pmull (.xor (.rev64 (.v 9#5)) (.v 16#5)) (.v 23#5))) := by decide +kernel
theorem out_v19 (s : State) : (runI iStage2 s).vregs.regs 19#5 =
    ((s.vregs.regs 19#5) ^^^ (pmull ((AesGcmAllFw.rev64 (s.vregs.regs 9#5)) ^^^ (s.vregs.regs 16#5)) (s.vregs.regs 23#5))) := by
  rw [(agree s).v, sym_v19]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v20 : sym.v 20#5 = (.v 20#5) := by decide +kernel
theorem out_v20 (s : State) : (runI iStage2 s).vregs.regs 20#5 =
    (s.vregs.regs 20#5) := by
  rw [(agree s).v, sym_v20]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v21 : sym.v 21#5 = (.v 21#5) := by decide +kernel
theorem out_v21 (s : State) : (runI iStage2 s).vregs.regs 21#5 =
    (s.vregs.regs 21#5) := by
  rw [(agree s).v, sym_v21]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v22 : sym.v 22#5 = (.v 22#5) := by decide +kernel
theorem out_v22 (s : State) : (runI iStage2 s).vregs.regs 22#5 =
    (s.vregs.regs 22#5) := by
  rw [(agree s).v, sym_v22]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v23 : sym.v 23#5 = (.v 23#5) := by decide +kernel
theorem out_v23 (s : State) : (runI iStage2 s).vregs.regs 23#5 =
    (s.vregs.regs 23#5) := by
  rw [(agree s).v, sym_v23]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v24 : sym.v 24#5 = (.v 24#5) := by decide +kernel
theorem out_v24 (s : State) : (runI iStage2 s).vregs.regs 24#5 =
    (s.vregs.regs 24#5) := by
  rw [(agree s).v, sym_v24]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v25 : sym.v 25#5 = (.v 25#5) := by decide +kernel
theorem out_v25 (s : State) : (runI iStage2 s).vregs.regs 25#5 =
    (s.vregs.regs 25#5) := by
  rw [(agree s).v, sym_v25]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v29 : sym.v 29#5 = (.v 29#5) := by decide +kernel
theorem out_v29 (s : State) : (runI iStage2 s).vregs.regs 29#5 =
    (s.vregs.regs 29#5) := by
  rw [(agree s).v, sym_v29]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v30 : sym.v 30#5 = (.v 30#5) := by decide +kernel
theorem out_v30 (s : State) : (runI iStage2 s).vregs.regs 30#5 =
    (s.vregs.regs 30#5) := by
  rw [(agree s).v, sym_v30]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x0 : sym.x 0#5 = (.add (.reg 0#5) 0x0000000000000010#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x0 (s : State) : (runI iStage2 s).regs.regs 0#5 =
    ((s.regs.regs 0#5) + 0x0000000000000010#64) := by
  rw [(agree s).x, sym_x0]; simp only [T.A.den]

theorem sym_x2 : sym.x 2#5 = (.add (.reg 2#5) 16#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x2 (s : State) : (runI iStage2 s).regs.regs 2#5 =
    ((s.regs.regs 2#5) + 16#64) := by
  rw [(agree s).x, sym_x2]; simp only [T.A.den]

theorem sym_m : sym.m = (.w128 .init (.reg 2#5) (.v 9#5)) := by decide +kernel
theorem out_mem (s : State) : (runI iStage2 s).mem =
    (Memory.write128 s.mem (s.regs.regs 2#5) (s.vregs.regs 9#5)) := by
  rw [(agree s).m, sym_m]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

end AesGcmAllKenc192.Stage2Seg
end

section
-- module Solutions.AesGcmKencD192.AllKenc192_Stage3Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmAllKenc192
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

theorem sStage3 : Slice 43508 wStage3 := by unfold Slice wStage3; decide +kernel
theorem dStage3 : wStage3.map decode = iStage3.map some := by decide +kernel
theorem gStage3 : ∀ i ∈ iStage3, Good i := by
  unfold iStage3
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_ldr _ _ _
    | exact good_str _ _ _
    | exact good_ldp _ _ _ _
    | exact good_stp _ _ _ _
    | exact good_multi _ _ _ _ _ _ _ _

end AesGcmAllKenc192
end

section
-- module Solutions.AesGcmKencD192.AllKenc192_Stage3Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Stage3`
(function offsets 0xec4 to 0xf00) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmAllKenc192.Stage3Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmAllKenc192 AesGcmAllKenc192.T

theorem sym_ok : (T.run iStage3 T.init).isSome = true := by decide +kernel

theorem agree (s : State) : T.Agree s (runI iStage3 s) sym := by
  refine T.run_agree ?_ s
  have h := sym_ok
  unfold sym
  cases e : T.run iStage3 T.init with
  | none => rw [e] at h; cases h
  | some a => rfl

theorem sym_v4 : sym.v 4#5 = (.v 4#5) := by decide +kernel
theorem out_v4 (s : State) : (runI iStage3 s).vregs.regs 4#5 =
    (s.vregs.regs 4#5) := by
  rw [(agree s).v, sym_v4]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v5 : sym.v 5#5 = (.v 5#5) := by decide +kernel
theorem out_v5 (s : State) : (runI iStage3 s).vregs.regs 5#5 =
    (s.vregs.regs 5#5) := by
  rw [(agree s).v, sym_v5]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v6 : sym.v 6#5 = (.v 6#5) := by decide +kernel
theorem out_v6 (s : State) : (runI iStage3 s).vregs.regs 6#5 =
    (s.vregs.regs 6#5) := by
  rw [(agree s).v, sym_v6]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v7 : sym.v 7#5 = (.v 7#5) := by decide +kernel
theorem out_v7 (s : State) : (runI iStage3 s).vregs.regs 7#5 =
    (s.vregs.regs 7#5) := by
  rw [(agree s).v, sym_v7]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v9 : sym.v 9#5 = (.xor3 (.q (.w128 .init (.reg 2#5) (.v 9#5)) (.reg 0#5)) (.v 3#5) (.v 29#5)) := by decide +kernel
theorem out_v9 (s : State) : (runI iStage3 s).vregs.regs 9#5 =
    ((Memory.read128 (Memory.write128 s.mem (s.regs.regs 2#5) (s.vregs.regs 9#5)) (s.regs.regs 0#5)) ^^^ (s.vregs.regs 3#5) ^^^ (s.vregs.regs 29#5)) := by
  rw [(agree s).v, sym_v9]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v16 : sym.v 16#5 = .zero := by decide +kernel
theorem out_v16 (s : State) : (runI iStage3 s).vregs.regs 16#5 =
    (0#128) := by
  rw [(agree s).v, sym_v16]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v17 : sym.v 17#5 = (.xor (.v 17#5) (.pmull2 (.xor (.rev64 (.v 9#5)) (.v 16#5)) (.v 22#5))) := by decide +kernel
theorem out_v17 (s : State) : (runI iStage3 s).vregs.regs 17#5 =
    ((s.vregs.regs 17#5) ^^^ (pmull2 ((AesGcmAllFw.rev64 (s.vregs.regs 9#5)) ^^^ (s.vregs.regs 16#5)) (s.vregs.regs 22#5))) := by
  rw [(agree s).v, sym_v17]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v18 : sym.v 18#5 = (.xor (.v 18#5) (.pmull2 (.insE 1 0 (.xor8 (.insE 0 1 (.xor (.rev64 (.v 9#5)) (.v 16#5)) (.v 27#5)) (.xor (.rev64 (.v 9#5)) (.v 16#5))) (.xor8 (.insE 0 1 (.xor (.rev64 (.v 9#5)) (.v 16#5)) (.v 27#5)) (.xor (.rev64 (.v 9#5)) (.v 16#5)))) (.v 21#5))) := by decide +kernel
theorem out_v18 (s : State) : (runI iStage3 s).vregs.regs 18#5 =
    ((s.vregs.regs 18#5) ^^^ (pmull2 (setLane (xor8 (setLane (s.vregs.regs 27#5) 0 (getSimdLane ((AesGcmAllFw.rev64 (s.vregs.regs 9#5)) ^^^ (s.vregs.regs 16#5)) 64 1)) ((AesGcmAllFw.rev64 (s.vregs.regs 9#5)) ^^^ (s.vregs.regs 16#5))) 1 (getSimdLane (xor8 (setLane (s.vregs.regs 27#5) 0 (getSimdLane ((AesGcmAllFw.rev64 (s.vregs.regs 9#5)) ^^^ (s.vregs.regs 16#5)) 64 1)) ((AesGcmAllFw.rev64 (s.vregs.regs 9#5)) ^^^ (s.vregs.regs 16#5))) 64 0)) (s.vregs.regs 21#5))) := by
  rw [(agree s).v, sym_v18]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v19 : sym.v 19#5 = (.xor (.v 19#5) (.pmull (.xor (.rev64 (.v 9#5)) (.v 16#5)) (.v 22#5))) := by decide +kernel
theorem out_v19 (s : State) : (runI iStage3 s).vregs.regs 19#5 =
    ((s.vregs.regs 19#5) ^^^ (pmull ((AesGcmAllFw.rev64 (s.vregs.regs 9#5)) ^^^ (s.vregs.regs 16#5)) (s.vregs.regs 22#5))) := by
  rw [(agree s).v, sym_v19]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v20 : sym.v 20#5 = (.v 20#5) := by decide +kernel
theorem out_v20 (s : State) : (runI iStage3 s).vregs.regs 20#5 =
    (s.vregs.regs 20#5) := by
  rw [(agree s).v, sym_v20]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v21 : sym.v 21#5 = (.v 21#5) := by decide +kernel
theorem out_v21 (s : State) : (runI iStage3 s).vregs.regs 21#5 =
    (s.vregs.regs 21#5) := by
  rw [(agree s).v, sym_v21]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v22 : sym.v 22#5 = (.v 22#5) := by decide +kernel
theorem out_v22 (s : State) : (runI iStage3 s).vregs.regs 22#5 =
    (s.vregs.regs 22#5) := by
  rw [(agree s).v, sym_v22]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v23 : sym.v 23#5 = (.v 23#5) := by decide +kernel
theorem out_v23 (s : State) : (runI iStage3 s).vregs.regs 23#5 =
    (s.vregs.regs 23#5) := by
  rw [(agree s).v, sym_v23]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v24 : sym.v 24#5 = (.v 24#5) := by decide +kernel
theorem out_v24 (s : State) : (runI iStage3 s).vregs.regs 24#5 =
    (s.vregs.regs 24#5) := by
  rw [(agree s).v, sym_v24]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v25 : sym.v 25#5 = (.v 25#5) := by decide +kernel
theorem out_v25 (s : State) : (runI iStage3 s).vregs.regs 25#5 =
    (s.vregs.regs 25#5) := by
  rw [(agree s).v, sym_v25]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v29 : sym.v 29#5 = (.v 29#5) := by decide +kernel
theorem out_v29 (s : State) : (runI iStage3 s).vregs.regs 29#5 =
    (s.vregs.regs 29#5) := by
  rw [(agree s).v, sym_v29]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v30 : sym.v 30#5 = (.v 30#5) := by decide +kernel
theorem out_v30 (s : State) : (runI iStage3 s).vregs.regs 30#5 =
    (s.vregs.regs 30#5) := by
  rw [(agree s).v, sym_v30]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x0 : sym.x 0#5 = (.add (.reg 0#5) 0x0000000000000010#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x0 (s : State) : (runI iStage3 s).regs.regs 0#5 =
    ((s.regs.regs 0#5) + 0x0000000000000010#64) := by
  rw [(agree s).x, sym_x0]; simp only [T.A.den]

theorem sym_x2 : sym.x 2#5 = (.add (.reg 2#5) 16#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x2 (s : State) : (runI iStage3 s).regs.regs 2#5 =
    ((s.regs.regs 2#5) + 16#64) := by
  rw [(agree s).x, sym_x2]; simp only [T.A.den]

theorem sym_m : sym.m = (.w128 .init (.reg 2#5) (.v 9#5)) := by decide +kernel
theorem out_mem (s : State) : (runI iStage3 s).mem =
    (Memory.write128 s.mem (s.regs.regs 2#5) (s.vregs.regs 9#5)) := by
  rw [(agree s).m, sym_m]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

end AesGcmAllKenc192.Stage3Seg
end

section
-- module Solutions.AesGcmKencD192.AllKenc192_Stage4Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmAllKenc192
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

theorem sStage4 : Slice 43568 wStage4 := by unfold Slice wStage4; decide +kernel
theorem dStage4 : wStage4.map decode = iStage4.map some := by decide +kernel
theorem gStage4 : ∀ i ∈ iStage4, Good i := by
  unfold iStage4
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_ldr _ _ _
    | exact good_str _ _ _
    | exact good_ldp _ _ _ _
    | exact good_stp _ _ _ _
    | exact good_multi _ _ _ _ _ _ _ _

end AesGcmAllKenc192
end

section
-- module Solutions.AesGcmKencD192.AllKenc192_Stage4Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Stage4`
(function offsets 0xf00 to 0xf38) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmAllKenc192.Stage4Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmAllKenc192 AesGcmAllKenc192.T

theorem sym_ok : (T.run iStage4 T.init).isSome = true := by decide +kernel

theorem agree (s : State) : T.Agree s (runI iStage4 s) sym := by
  refine T.run_agree ?_ s
  have h := sym_ok
  unfold sym
  cases e : T.run iStage4 T.init with
  | none => rw [e] at h; cases h
  | some a => rfl

theorem sym_v5 : sym.v 5#5 = (.v 5#5) := by decide +kernel
theorem out_v5 (s : State) : (runI iStage4 s).vregs.regs 5#5 =
    (s.vregs.regs 5#5) := by
  rw [(agree s).v, sym_v5]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v6 : sym.v 6#5 = (.v 6#5) := by decide +kernel
theorem out_v6 (s : State) : (runI iStage4 s).vregs.regs 6#5 =
    (s.vregs.regs 6#5) := by
  rw [(agree s).v, sym_v6]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v7 : sym.v 7#5 = (.v 7#5) := by decide +kernel
theorem out_v7 (s : State) : (runI iStage4 s).vregs.regs 7#5 =
    (s.vregs.regs 7#5) := by
  rw [(agree s).v, sym_v7]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v9 : sym.v 9#5 = (.xor3 (.q (.w128 .init (.reg 2#5) (.v 9#5)) (.reg 0#5)) (.v 4#5) (.v 29#5)) := by decide +kernel
theorem out_v9 (s : State) : (runI iStage4 s).vregs.regs 9#5 =
    ((Memory.read128 (Memory.write128 s.mem (s.regs.regs 2#5) (s.vregs.regs 9#5)) (s.regs.regs 0#5)) ^^^ (s.vregs.regs 4#5) ^^^ (s.vregs.regs 29#5)) := by
  rw [(agree s).v, sym_v9]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v16 : sym.v 16#5 = .zero := by decide +kernel
theorem out_v16 (s : State) : (runI iStage4 s).vregs.regs 16#5 =
    (0#128) := by
  rw [(agree s).v, sym_v16]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v17 : sym.v 17#5 = (.xor (.v 17#5) (.pmull2 (.xor (.rev64 (.v 9#5)) (.v 16#5)) (.v 20#5))) := by decide +kernel
theorem out_v17 (s : State) : (runI iStage4 s).vregs.regs 17#5 =
    ((s.vregs.regs 17#5) ^^^ (pmull2 ((AesGcmAllFw.rev64 (s.vregs.regs 9#5)) ^^^ (s.vregs.regs 16#5)) (s.vregs.regs 20#5))) := by
  rw [(agree s).v, sym_v17]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v18 : sym.v 18#5 = (.xor (.v 18#5) (.pmull (.xor8 (.insE 0 1 (.xor (.rev64 (.v 9#5)) (.v 16#5)) (.v 27#5)) (.xor (.rev64 (.v 9#5)) (.v 16#5))) (.v 21#5))) := by decide +kernel
theorem out_v18 (s : State) : (runI iStage4 s).vregs.regs 18#5 =
    ((s.vregs.regs 18#5) ^^^ (pmull (xor8 (setLane (s.vregs.regs 27#5) 0 (getSimdLane ((AesGcmAllFw.rev64 (s.vregs.regs 9#5)) ^^^ (s.vregs.regs 16#5)) 64 1)) ((AesGcmAllFw.rev64 (s.vregs.regs 9#5)) ^^^ (s.vregs.regs 16#5))) (s.vregs.regs 21#5))) := by
  rw [(agree s).v, sym_v18]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v19 : sym.v 19#5 = (.xor (.v 19#5) (.pmull (.xor (.rev64 (.v 9#5)) (.v 16#5)) (.v 20#5))) := by decide +kernel
theorem out_v19 (s : State) : (runI iStage4 s).vregs.regs 19#5 =
    ((s.vregs.regs 19#5) ^^^ (pmull ((AesGcmAllFw.rev64 (s.vregs.regs 9#5)) ^^^ (s.vregs.regs 16#5)) (s.vregs.regs 20#5))) := by
  rw [(agree s).v, sym_v19]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v29 : sym.v 29#5 = (.v 29#5) := by decide +kernel
theorem out_v29 (s : State) : (runI iStage4 s).vregs.regs 29#5 =
    (s.vregs.regs 29#5) := by
  rw [(agree s).v, sym_v29]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v30 : sym.v 30#5 = (.v 30#5) := by decide +kernel
theorem out_v30 (s : State) : (runI iStage4 s).vregs.regs 30#5 =
    (s.vregs.regs 30#5) := by
  rw [(agree s).v, sym_v30]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x0 : sym.x 0#5 = (.add (.reg 0#5) 0x0000000000000010#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x0 (s : State) : (runI iStage4 s).regs.regs 0#5 =
    ((s.regs.regs 0#5) + 0x0000000000000010#64) := by
  rw [(agree s).x, sym_x0]; simp only [T.A.den]

theorem sym_x2 : sym.x 2#5 = (.add (.reg 2#5) 16#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x2 (s : State) : (runI iStage4 s).regs.regs 2#5 =
    ((s.regs.regs 2#5) + 16#64) := by
  rw [(agree s).x, sym_x2]; simp only [T.A.den]

theorem sym_m : sym.m = (.w128 .init (.reg 2#5) (.v 9#5)) := by decide +kernel
theorem out_mem (s : State) : (runI iStage4 s).mem =
    (Memory.write128 s.mem (s.regs.regs 2#5) (s.vregs.regs 9#5)) := by
  rw [(agree s).m, sym_m]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

end AesGcmAllKenc192.Stage4Seg
end

section
-- module Solutions.AesGcmKencD192.AllKenc192_Stage5Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmAllKenc192
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

theorem sStage5 : Slice 43624 wStage5 := by unfold Slice wStage5; decide +kernel
theorem dStage5 : wStage5.map decode = iStage5.map some := by decide +kernel
theorem gStage5 : ∀ i ∈ iStage5, Good i := by
  unfold iStage5
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_ldr _ _ _
    | exact good_str _ _ _
    | exact good_ldp _ _ _ _
    | exact good_stp _ _ _ _
    | exact good_multi _ _ _ _ _ _ _ _

end AesGcmAllKenc192
end

section
-- module Solutions.AesGcmKencD192.AllKenc192_Stage5Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Stage5`
(function offsets 0xf38 to 0xf80) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmAllKenc192.Stage5Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmAllKenc192 AesGcmAllKenc192.T

theorem sym_ok : (T.run iStage5 T.init).isSome = true := by decide +kernel

theorem agree (s : State) : T.Agree s (runI iStage5 s) sym := by
  refine T.run_agree ?_ s
  have h := sym_ok
  unfold sym
  cases e : T.run iStage5 T.init with
  | none => rw [e] at h; cases h
  | some a => rfl

theorem sym_v6 : sym.v 6#5 = (.v 6#5) := by decide +kernel
theorem out_v6 (s : State) : (runI iStage5 s).vregs.regs 6#5 =
    (s.vregs.regs 6#5) := by
  rw [(agree s).v, sym_v6]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v7 : sym.v 7#5 = (.v 7#5) := by decide +kernel
theorem out_v7 (s : State) : (runI iStage5 s).vregs.regs 7#5 =
    (s.vregs.regs 7#5) := by
  rw [(agree s).v, sym_v7]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v9 : sym.v 9#5 = (.xor3 (.q (.w128 .init (.reg 2#5) (.v 9#5)) (.reg 0#5)) (.v 5#5) (.v 29#5)) := by decide +kernel
theorem out_v9 (s : State) : (runI iStage5 s).vregs.regs 9#5 =
    ((Memory.read128 (Memory.write128 s.mem (s.regs.regs 2#5) (s.vregs.regs 9#5)) (s.regs.regs 0#5)) ^^^ (s.vregs.regs 5#5) ^^^ (s.vregs.regs 29#5)) := by
  rw [(agree s).v, sym_v9]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v16 : sym.v 16#5 = .zero := by decide +kernel
theorem out_v16 (s : State) : (runI iStage5 s).vregs.regs 16#5 =
    (0#128) := by
  rw [(agree s).v, sym_v16]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v17 : sym.v 17#5 = (.xor (.v 17#5) (.pmull2 (.xor (.rev64 (.v 9#5)) (.v 16#5)) (.ext8 (.q (.w128 .init (.reg 2#5) (.v 9#5)) (.add (.reg 3#5) 0x0000000000000070#64)) (.q (.w128 .init (.reg 2#5) (.v 9#5)) (.add (.reg 3#5) 0x0000000000000070#64))))) := by decide +kernel
theorem out_v17 (s : State) : (runI iStage5 s).vregs.regs 17#5 =
    ((s.vregs.regs 17#5) ^^^ (pmull2 ((AesGcmAllFw.rev64 (s.vregs.regs 9#5)) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 (Memory.write128 s.mem (s.regs.regs 2#5) (s.vregs.regs 9#5)) ((s.regs.regs 3#5) + 0x0000000000000070#64)) (Memory.read128 (Memory.write128 s.mem (s.regs.regs 2#5) (s.vregs.regs 9#5)) ((s.regs.regs 3#5) + 0x0000000000000070#64))))) := by
  rw [(agree s).v, sym_v17]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v18 : sym.v 18#5 = (.xor (.v 18#5) (.pmull2 (.insE 1 0 (.xor8 (.insE 0 1 (.xor (.rev64 (.v 9#5)) (.v 16#5)) (.v 27#5)) (.xor (.rev64 (.v 9#5)) (.v 16#5))) (.xor8 (.insE 0 1 (.xor (.rev64 (.v 9#5)) (.v 16#5)) (.v 27#5)) (.xor (.rev64 (.v 9#5)) (.v 16#5)))) (.q .init (.add (.reg 3#5) 0x0000000000000060#64)))) := by decide +kernel
theorem out_v18 (s : State) : (runI iStage5 s).vregs.regs 18#5 =
    ((s.vregs.regs 18#5) ^^^ (pmull2 (setLane (xor8 (setLane (s.vregs.regs 27#5) 0 (getSimdLane ((AesGcmAllFw.rev64 (s.vregs.regs 9#5)) ^^^ (s.vregs.regs 16#5)) 64 1)) ((AesGcmAllFw.rev64 (s.vregs.regs 9#5)) ^^^ (s.vregs.regs 16#5))) 1 (getSimdLane (xor8 (setLane (s.vregs.regs 27#5) 0 (getSimdLane ((AesGcmAllFw.rev64 (s.vregs.regs 9#5)) ^^^ (s.vregs.regs 16#5)) 64 1)) ((AesGcmAllFw.rev64 (s.vregs.regs 9#5)) ^^^ (s.vregs.regs 16#5))) 64 0)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000060#64)))) := by
  rw [(agree s).v, sym_v18]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v19 : sym.v 19#5 = (.xor (.v 19#5) (.pmull (.xor (.rev64 (.v 9#5)) (.v 16#5)) (.ext8 (.q (.w128 .init (.reg 2#5) (.v 9#5)) (.add (.reg 3#5) 0x0000000000000070#64)) (.q (.w128 .init (.reg 2#5) (.v 9#5)) (.add (.reg 3#5) 0x0000000000000070#64))))) := by decide +kernel
theorem out_v19 (s : State) : (runI iStage5 s).vregs.regs 19#5 =
    ((s.vregs.regs 19#5) ^^^ (pmull ((AesGcmAllFw.rev64 (s.vregs.regs 9#5)) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 (Memory.write128 s.mem (s.regs.regs 2#5) (s.vregs.regs 9#5)) ((s.regs.regs 3#5) + 0x0000000000000070#64)) (Memory.read128 (Memory.write128 s.mem (s.regs.regs 2#5) (s.vregs.regs 9#5)) ((s.regs.regs 3#5) + 0x0000000000000070#64))))) := by
  rw [(agree s).v, sym_v19]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v24 : sym.v 24#5 = (.q .init (.add (.reg 3#5) 0x0000000000000060#64)) := by decide +kernel
theorem out_v24 (s : State) : (runI iStage5 s).vregs.regs 24#5 =
    (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000060#64)) := by
  rw [(agree s).v, sym_v24]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v29 : sym.v 29#5 = (.v 29#5) := by decide +kernel
theorem out_v29 (s : State) : (runI iStage5 s).vregs.regs 29#5 =
    (s.vregs.regs 29#5) := by
  rw [(agree s).v, sym_v29]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v30 : sym.v 30#5 = (.v 30#5) := by decide +kernel
theorem out_v30 (s : State) : (runI iStage5 s).vregs.regs 30#5 =
    (s.vregs.regs 30#5) := by
  rw [(agree s).v, sym_v30]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x0 : sym.x 0#5 = (.add (.reg 0#5) 0x0000000000000010#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x0 (s : State) : (runI iStage5 s).regs.regs 0#5 =
    ((s.regs.regs 0#5) + 0x0000000000000010#64) := by
  rw [(agree s).x, sym_x0]; simp only [T.A.den]

theorem sym_x2 : sym.x 2#5 = (.add (.reg 2#5) 16#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x2 (s : State) : (runI iStage5 s).regs.regs 2#5 =
    ((s.regs.regs 2#5) + 16#64) := by
  rw [(agree s).x, sym_x2]; simp only [T.A.den]

theorem sym_m : sym.m = (.w128 .init (.reg 2#5) (.v 9#5)) := by decide +kernel
theorem out_mem (s : State) : (runI iStage5 s).mem =
    (Memory.write128 s.mem (s.regs.regs 2#5) (s.vregs.regs 9#5)) := by
  rw [(agree s).m, sym_m]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

end AesGcmAllKenc192.Stage5Seg
end

section
-- module Solutions.AesGcmKencD192.AllKenc192_Stage6Chain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmAllKenc192
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

theorem sStage6 : Slice 43696 wStage6 := by unfold Slice wStage6; decide +kernel
theorem dStage6 : wStage6.map decode = iStage6.map some := by decide +kernel
theorem gStage6 : ∀ i ∈ iStage6, Good i := by
  unfold iStage6
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_ldr _ _ _
    | exact good_str _ _ _
    | exact good_ldp _ _ _ _
    | exact good_stp _ _ _ _
    | exact good_multi _ _ _ _ _ _ _ _

end AesGcmAllKenc192
end

section
-- module Solutions.AesGcmKencD192.AllKenc192_Stage6Regs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `Stage6`
(function offsets 0xf80 to 0xfc0) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmAllKenc192.Stage6Seg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmAllKenc192 AesGcmAllKenc192.T

theorem sym_ok : (T.run iStage6 T.init).isSome = true := by decide +kernel

theorem agree (s : State) : T.Agree s (runI iStage6 s) sym := by
  refine T.run_agree ?_ s
  have h := sym_ok
  unfold sym
  cases e : T.run iStage6 T.init with
  | none => rw [e] at h; cases h
  | some a => rfl

theorem sym_v7 : sym.v 7#5 = (.v 7#5) := by decide +kernel
theorem out_v7 (s : State) : (runI iStage6 s).vregs.regs 7#5 =
    (s.vregs.regs 7#5) := by
  rw [(agree s).v, sym_v7]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v9 : sym.v 9#5 = (.xor3 (.q (.w128 .init (.reg 2#5) (.v 9#5)) (.reg 0#5)) (.v 6#5) (.v 29#5)) := by decide +kernel
theorem out_v9 (s : State) : (runI iStage6 s).vregs.regs 9#5 =
    ((Memory.read128 (Memory.write128 s.mem (s.regs.regs 2#5) (s.vregs.regs 9#5)) (s.regs.regs 0#5)) ^^^ (s.vregs.regs 6#5) ^^^ (s.vregs.regs 29#5)) := by
  rw [(agree s).v, sym_v9]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v16 : sym.v 16#5 = .zero := by decide +kernel
theorem out_v16 (s : State) : (runI iStage6 s).vregs.regs 16#5 =
    (0#128) := by
  rw [(agree s).v, sym_v16]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v17 : sym.v 17#5 = (.xor (.v 17#5) (.pmull2 (.xor (.rev64 (.v 9#5)) (.v 16#5)) (.ext8 (.q (.w128 .init (.reg 2#5) (.v 9#5)) (.add (.reg 3#5) 0x0000000000000050#64)) (.q (.w128 .init (.reg 2#5) (.v 9#5)) (.add (.reg 3#5) 0x0000000000000050#64))))) := by decide +kernel
theorem out_v17 (s : State) : (runI iStage6 s).vregs.regs 17#5 =
    ((s.vregs.regs 17#5) ^^^ (pmull2 ((AesGcmAllFw.rev64 (s.vregs.regs 9#5)) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 (Memory.write128 s.mem (s.regs.regs 2#5) (s.vregs.regs 9#5)) ((s.regs.regs 3#5) + 0x0000000000000050#64)) (Memory.read128 (Memory.write128 s.mem (s.regs.regs 2#5) (s.vregs.regs 9#5)) ((s.regs.regs 3#5) + 0x0000000000000050#64))))) := by
  rw [(agree s).v, sym_v17]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v18 : sym.v 18#5 = (.xor (.v 18#5) (.pmull (.xor8 (.insE 0 1 (.xor (.rev64 (.v 9#5)) (.v 16#5)) (.v 27#5)) (.xor (.rev64 (.v 9#5)) (.v 16#5))) (.v 24#5))) := by decide +kernel
theorem out_v18 (s : State) : (runI iStage6 s).vregs.regs 18#5 =
    ((s.vregs.regs 18#5) ^^^ (pmull (xor8 (setLane (s.vregs.regs 27#5) 0 (getSimdLane ((AesGcmAllFw.rev64 (s.vregs.regs 9#5)) ^^^ (s.vregs.regs 16#5)) 64 1)) ((AesGcmAllFw.rev64 (s.vregs.regs 9#5)) ^^^ (s.vregs.regs 16#5))) (s.vregs.regs 24#5))) := by
  rw [(agree s).v, sym_v18]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v19 : sym.v 19#5 = (.xor (.v 19#5) (.pmull (.xor (.rev64 (.v 9#5)) (.v 16#5)) (.ext8 (.q (.w128 .init (.reg 2#5) (.v 9#5)) (.add (.reg 3#5) 0x0000000000000050#64)) (.q (.w128 .init (.reg 2#5) (.v 9#5)) (.add (.reg 3#5) 0x0000000000000050#64))))) := by decide +kernel
theorem out_v19 (s : State) : (runI iStage6 s).vregs.regs 19#5 =
    ((s.vregs.regs 19#5) ^^^ (pmull ((AesGcmAllFw.rev64 (s.vregs.regs 9#5)) ^^^ (s.vregs.regs 16#5)) (ext8 (Memory.read128 (Memory.write128 s.mem (s.regs.regs 2#5) (s.vregs.regs 9#5)) ((s.regs.regs 3#5) + 0x0000000000000050#64)) (Memory.read128 (Memory.write128 s.mem (s.regs.regs 2#5) (s.vregs.regs 9#5)) ((s.regs.regs 3#5) + 0x0000000000000050#64))))) := by
  rw [(agree s).v, sym_v19]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v29 : sym.v 29#5 = (.v 29#5) := by decide +kernel
theorem out_v29 (s : State) : (runI iStage6 s).vregs.regs 29#5 =
    (s.vregs.regs 29#5) := by
  rw [(agree s).v, sym_v29]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v30 : sym.v 30#5 = (.v 30#5) := by decide +kernel
theorem out_v30 (s : State) : (runI iStage6 s).vregs.regs 30#5 =
    (s.vregs.regs 30#5) := by
  rw [(agree s).v, sym_v30]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x0 : sym.x 0#5 = (.add (.reg 0#5) 0x0000000000000010#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x0 (s : State) : (runI iStage6 s).regs.regs 0#5 =
    ((s.regs.regs 0#5) + 0x0000000000000010#64) := by
  rw [(agree s).x, sym_x0]; simp only [T.A.den]

theorem sym_x2 : sym.x 2#5 = (.add (.reg 2#5) 16#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x2 (s : State) : (runI iStage6 s).regs.regs 2#5 =
    ((s.regs.regs 2#5) + 16#64) := by
  rw [(agree s).x, sym_x2]; simp only [T.A.den]

theorem sym_m : sym.m = (.w128 .init (.reg 2#5) (.v 9#5)) := by decide +kernel
theorem out_mem (s : State) : (runI iStage6 s).mem =
    (Memory.write128 s.mem (s.regs.regs 2#5) (s.vregs.regs 9#5)) := by
  rw [(agree s).m, sym_m]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

end AesGcmAllKenc192.Stage6Seg
end

section
-- module Solutions.AesGcmKencD192.AllKenc192_TStartChain
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

namespace AesGcmAllKenc192
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

theorem sTStart : Slice 43164 wTStart := by unfold Slice wTStart; decide +kernel
theorem dTStart : wTStart.map decode = iTStart.map some := by decide +kernel
theorem gTStart : ∀ i ∈ iTStart, Good i := by
  unfold iTStart
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_ldr _ _ _
    | exact good_str _ _ _
    | exact good_ldp _ _ _ _
    | exact good_stp _ _ _ _
    | exact good_multi _ _ _ _ _ _ _ _

end AesGcmAllKenc192
end

section
-- module Solutions.AesGcmKencD192.AllKenc192_TStartRegs
/-! Generated by `gen/tail.py`: the registers and memory after the segment `TStart`
(function offsets 0xd6c to 0xda0) in terms of the entry state `s`: `out_v<j>`,
`out_x<n>` (every register, changed or not), `out_mem`, `out_flags`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmAllKenc192.TStartSeg
open Arm64 Arm64.Obj AesGcmAllFw AesGcmAllKenc192 AesGcmAllKenc192.T

theorem sym_ok : (T.run iTStart T.init).isSome = true := by decide +kernel

theorem agree (s : State) : T.Agree s (runI iTStart s) sym := by
  refine T.run_agree ?_ s
  have h := sym_ok
  unfold sym
  cases e : T.run iTStart T.init with
  | none => rw [e] at h; cases h
  | some a => rfl

theorem sym_v1 : sym.v 1#5 = (.v 1#5) := by decide +kernel
theorem out_v1 (s : State) : (runI iTStart s).vregs.regs 1#5 =
    (s.vregs.regs 1#5) := by
  rw [(agree s).v, sym_v1]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v2 : sym.v 2#5 = (.v 2#5) := by decide +kernel
theorem out_v2 (s : State) : (runI iTStart s).vregs.regs 2#5 =
    (s.vregs.regs 2#5) := by
  rw [(agree s).v, sym_v2]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v3 : sym.v 3#5 = (.v 3#5) := by decide +kernel
theorem out_v3 (s : State) : (runI iTStart s).vregs.regs 3#5 =
    (s.vregs.regs 3#5) := by
  rw [(agree s).v, sym_v3]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v4 : sym.v 4#5 = (.v 4#5) := by decide +kernel
theorem out_v4 (s : State) : (runI iTStart s).vregs.regs 4#5 =
    (s.vregs.regs 4#5) := by
  rw [(agree s).v, sym_v4]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v5 : sym.v 5#5 = (.v 5#5) := by decide +kernel
theorem out_v5 (s : State) : (runI iTStart s).vregs.regs 5#5 =
    (s.vregs.regs 5#5) := by
  rw [(agree s).v, sym_v5]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v6 : sym.v 6#5 = (.v 6#5) := by decide +kernel
theorem out_v6 (s : State) : (runI iTStart s).vregs.regs 6#5 =
    (s.vregs.regs 6#5) := by
  rw [(agree s).v, sym_v6]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v7 : sym.v 7#5 = (.v 7#5) := by decide +kernel
theorem out_v7 (s : State) : (runI iTStart s).vregs.regs 7#5 =
    (s.vregs.regs 7#5) := by
  rw [(agree s).v, sym_v7]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v9 : sym.v 9#5 = (.xor3 (.q .init (.reg 0#5)) (.v 0#5) (.or (.v 26#5) (.v 26#5))) := by decide +kernel
theorem out_v9 (s : State) : (runI iTStart s).vregs.regs 9#5 =
    ((Memory.read128 s.mem (s.regs.regs 0#5)) ^^^ (s.vregs.regs 0#5) ^^^ ((s.vregs.regs 26#5) ||| (s.vregs.regs 26#5))) := by
  rw [(agree s).v, sym_v9]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v16 : sym.v 16#5 = (.ext8 (.v 19#5) (.v 19#5)) := by decide +kernel
theorem out_v16 (s : State) : (runI iTStart s).vregs.regs 16#5 =
    (ext8 (s.vregs.regs 19#5) (s.vregs.regs 19#5)) := by
  rw [(agree s).v, sym_v16]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v20 : sym.v 20#5 = (.ext8 (.q .init (.add (.reg 3#5) 0x0000000000000080#64)) (.q .init (.add (.reg 3#5) 0x0000000000000080#64))) := by decide +kernel
theorem out_v20 (s : State) : (runI iTStart s).vregs.regs 20#5 =
    (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x0000000000000080#64))) := by
  rw [(agree s).v, sym_v20]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v21 : sym.v 21#5 = (.q .init (.add (.add (.reg 3#5) 0x0000000000000080#64) 16#64)) := by decide +kernel
theorem out_v21 (s : State) : (runI iTStart s).vregs.regs 21#5 =
    (Memory.read128 s.mem (((s.regs.regs 3#5) + 0x0000000000000080#64) + 16#64)) := by
  rw [(agree s).v, sym_v21]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v22 : sym.v 22#5 = (.ext8 (.q .init (.add (.reg 3#5) 0x00000000000000a0#64)) (.q .init (.add (.reg 3#5) 0x00000000000000a0#64))) := by decide +kernel
theorem out_v22 (s : State) : (runI iTStart s).vregs.regs 22#5 =
    (ext8 (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64)) (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000a0#64))) := by
  rw [(agree s).v, sym_v22]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v23 : sym.v 23#5 = (.ext8 (.q .init (.add (.add (.reg 3#5) 0x00000000000000a0#64) 16#64)) (.q .init (.add (.add (.reg 3#5) 0x00000000000000a0#64) 16#64))) := by decide +kernel
theorem out_v23 (s : State) : (runI iTStart s).vregs.regs 23#5 =
    (ext8 (Memory.read128 s.mem (((s.regs.regs 3#5) + 0x00000000000000a0#64) + 16#64)) (Memory.read128 s.mem (((s.regs.regs 3#5) + 0x00000000000000a0#64) + 16#64))) := by
  rw [(agree s).v, sym_v23]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v24 : sym.v 24#5 = (.q .init (.add (.reg 3#5) 0x00000000000000c0#64)) := by decide +kernel
theorem out_v24 (s : State) : (runI iTStart s).vregs.regs 24#5 =
    (Memory.read128 s.mem ((s.regs.regs 3#5) + 0x00000000000000c0#64)) := by
  rw [(agree s).v, sym_v24]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v25 : sym.v 25#5 = (.ext8 (.q .init (.add (.add (.reg 3#5) 0x00000000000000c0#64) 16#64)) (.q .init (.add (.add (.reg 3#5) 0x00000000000000c0#64) 16#64))) := by decide +kernel
theorem out_v25 (s : State) : (runI iTStart s).vregs.regs 25#5 =
    (ext8 (Memory.read128 s.mem (((s.regs.regs 3#5) + 0x00000000000000c0#64) + 16#64)) (Memory.read128 s.mem (((s.regs.regs 3#5) + 0x00000000000000c0#64) + 16#64))) := by
  rw [(agree s).v, sym_v25]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v29 : sym.v 29#5 = (.or (.v 26#5) (.v 26#5)) := by decide +kernel
theorem out_v29 (s : State) : (runI iTStart s).vregs.regs 29#5 =
    ((s.vregs.regs 26#5) ||| (s.vregs.regs 26#5)) := by
  rw [(agree s).v, sym_v29]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v30 : sym.v 30#5 = (.v 30#5) := by decide +kernel
theorem out_v30 (s : State) : (runI iTStart s).vregs.regs 30#5 =
    (s.vregs.regs 30#5) := by
  rw [(agree s).v, sym_v30]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_v31 : sym.v 31#5 = (.v 31#5) := by decide +kernel
theorem out_v31 (s : State) : (runI iTStart s).vregs.regs 31#5 =
    (s.vregs.regs 31#5) := by
  rw [(agree s).v, sym_v31]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_x0 : sym.x 0#5 = (.add (.reg 0#5) 0x0000000000000010#64) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x0 (s : State) : (runI iTStart s).regs.regs 0#5 =
    ((s.regs.regs 0#5) + 0x0000000000000010#64) := by
  rw [(agree s).x, sym_x0]; simp only [T.A.den]

theorem sym_x2 : sym.x 2#5 = (.reg 2#5) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x2 (s : State) : (runI iTStart s).regs.regs 2#5 =
    (s.regs.regs 2#5) := by
  rw [(agree s).x, sym_x2]; simp only [T.A.den]

theorem sym_x5 : sym.x 5#5 = (.sub (.reg 4#5) (.reg 0#5)) := by
  have h : ∀ a b : T.A, decide (a = b) = true → a = b := fun _ _ => of_decide_eq_true
  exact h _ _ (by decide +kernel)
theorem out_x5 (s : State) : (runI iTStart s).regs.regs 5#5 =
    ((s.regs.regs 4#5) - (s.regs.regs 0#5)) := by
  rw [(agree s).x, sym_x5]; simp only [T.A.den]

theorem sym_m : sym.m = .init := by decide +kernel
theorem out_mem (s : State) : (runI iTStart s).mem =
    s.mem := by
  rw [(agree s).m, sym_m]; simp only [T.E.den, T.A.den, T.M.den, rnd]
  try rfl

theorem sym_f : sym.f.map (fun p => decide (p.1 = (.sub (.reg 4#5) (.reg 0#5)) ∧ p.2 = (.lit ((0x070#12).zeroExtend 64)))) = some true := by
  decide +kernel
theorem sym_f' : sym.f = some ((.sub (.reg 4#5) (.reg 0#5)), (.lit ((0x070#12).zeroExtend 64))) := by
  have h := sym_f
  cases e : sym.f with
  | none => rw [e] at h; cases h
  | some p =>
    rw [e] at h
    simp only [Option.map_some, Option.some.injEq, decide_eq_true_eq] at h
    obtain ⟨p1, p2⟩ := p
    simp only at h
    rw [h.1, h.2]
theorem out_flags (s : State) : (runI iTStart s).pstate =
    (AddWithCarry64 ((s.regs.regs 4#5) - (s.regs.regs 0#5)) (~~~((0x070#12).zeroExtend 64)) true).2 := by
  rw [(agree s).f, sym_f']; simp only [T.flagsDen, T.A.den]

end AesGcmAllKenc192.TStartSeg
end

section
-- module Solutions.AesGcmKencD192.AllKenc192_TlChainA
/-! Generated by `gen_tl/chains.py`: `chain<Seg>T`/`reach<Seg>T`, the tail segments'
chain theorems with the table readable only at `[x3 + 32, x3 + 224)` (`RdT`). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace AesGcmAllKenc192
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

theorem chainTStartT (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 16)
    (hH : RdT s.mem (baseVal s (some 3#5)))
    (h : ∀ d : BitVec 5 → Nat, Rel [0#5, 3#5] s d (runI iTStart s) → d 0#5 = 16 → d 3#5 = 0 → Q (runI iTStart s)) :
    chain Q iTStart s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [0#5, 3#5] iTStart (fun _ => 0) d acc ∧ (d 0#5 = 16 ∧ d 3#5 = 0) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iTStart
      exact
      (Sim.cons (one_ldp_off 0x14#5 0x15#5 0x03#5 0x0000000000000080#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_ldr_post 0x08#5 0x00#5 0x0000000000000010#64 (by decide) (by decide)) <|
      (Sim.cons (one_ldp_off 0x18#5 0x19#5 0x03#5 0x00000000000000c0#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_ldp_off 0x16#5 0x17#5 0x03#5 0x00000000000000a0#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      Sim.nil _ _)))))))))))))), ?val, ?perm⟩
    case val => exact ⟨rfl, rfl⟩
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | exact hI.perm (by decide) | exact hH.perm (by decide) (by decide)
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r hd.1 hd.2)

theorem reachTStartT {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 43164) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 16)
    (hH : RdT s.mem (baseVal s (some 3#5)))
    (h : (runI iTStart s).status = .Running →
      (runI iTStart s).pc = pl.base + BitVec.ofNat 64 43216 →
      (P pl ex).CodeLoaded (runI iTStart s).mem → (runI iTStart s).sp = s.sp →
      Mono s.mem (runI iTStart s).mem → (runI iTStart s).spAligned = true → Reach cpu (P pl ex) (runI iTStart s) Q)  (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  refine reach_block' hcpu hP sTStart dTStart gTStart (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainTStartT s _ hal hI hH (fun _ r _ _ => fun a b c => h a b c r.sp r.mono r.al)

theorem chainCasc1T (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hH : RdT s.mem (baseVal s (some 3#5)))
    (h : ∀ d : BitVec 5 → Nat, Rel [3#5] s d (runI iCasc1 s) → d 3#5 = 0 → Q (runI iCasc1 s)) :
    chain Q iCasc1 s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [3#5] iCasc1 (fun _ => 0) d acc ∧ (d 3#5 = 0) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iCasc1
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
      Sim.nil _ _)))))))))))), ?val, ?perm⟩
    case val => exact rfl
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | exact hH.perm (by decide) (by decide)
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r hd)

theorem reachCasc1T {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 43220) (hal : s.spAligned = true)
    (hH : RdT s.mem (baseVal s (some 3#5)))
    (h : (runI iCasc1 s).status = .Running →
      (runI iCasc1 s).pc = pl.base + BitVec.ofNat 64 43264 →
      (P pl ex).CodeLoaded (runI iCasc1 s).mem → (runI iCasc1 s).sp = s.sp →
      Mono s.mem (runI iCasc1 s).mem → (runI iCasc1 s).spAligned = true → Reach cpu (P pl ex) (runI iCasc1 s) Q)  (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  refine reach_block' hcpu hP sCasc1 dCasc1 gCasc1 (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainCasc1T s _ hal hH (fun _ r _ => fun a b c => h a b c r.sp r.mono r.al)

theorem chainCasc2T (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hH : RdT s.mem (baseVal s (some 3#5)))
    (h : ∀ d : BitVec 5 → Nat, Rel [3#5] s d (runI iCasc2 s) → d 3#5 = 0 → Q (runI iCasc2 s)) :
    chain Q iCasc2 s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [3#5] iCasc2 (fun _ => 0) d acc ∧ (d 3#5 = 0) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iCasc2
      exact
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      Sim.nil _ _)))))))), ?val, ?perm⟩
    case val => exact rfl
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | exact hH.perm (by decide) (by decide)
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r hd)

theorem reachCasc2T {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 43268) (hal : s.spAligned = true)
    (hH : RdT s.mem (baseVal s (some 3#5)))
    (h : (runI iCasc2 s).status = .Running →
      (runI iCasc2 s).pc = pl.base + BitVec.ofNat 64 43296 →
      (P pl ex).CodeLoaded (runI iCasc2 s).mem → (runI iCasc2 s).sp = s.sp →
      Mono s.mem (runI iCasc2 s).mem → (runI iCasc2 s).spAligned = true → Reach cpu (P pl ex) (runI iCasc2 s) Q)  (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  refine reach_block' hcpu hP sCasc2 dCasc2 gCasc2 (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainCasc2T s _ hal hH (fun _ r _ => fun a b c => h a b c r.sp r.mono r.al)

end AesGcmAllKenc192
end

section
-- module Solutions.AesGcmKencD192.AllKenc192_TlChainB
/-! Generated by `gen_tl/chains.py`: `chain<Seg>T`/`reach<Seg>T`, the tail segments'
chain theorems with the table readable only at `[x3 + 32, x3 + 224)` (`RdT`). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace AesGcmAllKenc192
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll

theorem chainStage1T (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 16)
    (hO : Wr s.mem (baseVal s (some 2#5)) 16)
    (hH : RdT s.mem (baseVal s (some 3#5)))
    (h : ∀ d : BitVec 5 → Nat, Rel [0#5, 2#5, 3#5] s d (runI iStage1 s) → d 0#5 = 16 → d 2#5 = 16 → d 3#5 = 0 → Q (runI iStage1 s)) :
    chain Q iStage1 s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [0#5, 2#5, 3#5] iStage1 (fun _ => 0) d acc ∧ (d 0#5 = 16 ∧ d 2#5 = 16 ∧ d 3#5 = 0) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iStage1
      exact
      (Sim.cons (one_st1_post 0x0#2 0x09#5 0x02#5 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_ldr_post 0x09#5 0x00#5 0x0000000000000010#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      Sim.nil _ _))))))))))))), ?val, ?perm⟩
    case val => exact ⟨rfl, rfl, rfl⟩
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | exact hI.perm (by decide) | exact hO.perm (by decide) | exact hH.perm (by decide) (by decide)
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r hd.1 hd.2.1 hd.2.2)

theorem reachStage1T {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 43404) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 16)
    (hO : Wr s.mem (baseVal s (some 2#5)) 16)
    (hH : RdT s.mem (baseVal s (some 3#5)))
    (h : (runI iStage1 s).status = .Running →
      (runI iStage1 s).pc = pl.base + BitVec.ofNat 64 43452 →
      (P pl ex).CodeLoaded (runI iStage1 s).mem → (runI iStage1 s).sp = s.sp →
      Mono s.mem (runI iStage1 s).mem → (runI iStage1 s).spAligned = true → Reach cpu (P pl ex) (runI iStage1 s) Q)  (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  refine reach_block' hcpu hP sStage1 dStage1 gStage1 (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainStage1T s _ hal hI hO hH (fun _ r _ _ _ => fun a b c => h a b c r.sp r.mono r.al)

theorem chainStage2T (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 16)
    (hO : Wr s.mem (baseVal s (some 2#5)) 16)
    (hH : RdT s.mem (baseVal s (some 3#5)))
    (h : ∀ d : BitVec 5 → Nat, Rel [0#5, 2#5, 3#5] s d (runI iStage2 s) → d 0#5 = 16 → d 2#5 = 16 → d 3#5 = 0 → Q (runI iStage2 s)) :
    chain Q iStage2 s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [0#5, 2#5, 3#5] iStage2 (fun _ => 0) d acc ∧ (d 0#5 = 16 ∧ d 2#5 = 16 ∧ d 3#5 = 0) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iStage2
      exact
      (Sim.cons (one_st1_post 0x0#2 0x09#5 0x02#5 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_ldr_post 0x09#5 0x00#5 0x0000000000000010#64 (by decide) (by decide)) <|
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
      Sim.nil _ _))))))))))))))), ?val, ?perm⟩
    case val => exact ⟨rfl, rfl, rfl⟩
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | exact hI.perm (by decide) | exact hO.perm (by decide) | exact hH.perm (by decide) (by decide)
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r hd.1 hd.2.1 hd.2.2)

theorem reachStage2T {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 43452) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 16)
    (hO : Wr s.mem (baseVal s (some 2#5)) 16)
    (hH : RdT s.mem (baseVal s (some 3#5)))
    (h : (runI iStage2 s).status = .Running →
      (runI iStage2 s).pc = pl.base + BitVec.ofNat 64 43508 →
      (P pl ex).CodeLoaded (runI iStage2 s).mem → (runI iStage2 s).sp = s.sp →
      Mono s.mem (runI iStage2 s).mem → (runI iStage2 s).spAligned = true → Reach cpu (P pl ex) (runI iStage2 s) Q)  (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  refine reach_block' hcpu hP sStage2 dStage2 gStage2 (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainStage2T s _ hal hI hO hH (fun _ r _ _ _ => fun a b c => h a b c r.sp r.mono r.al)

theorem chainStage3T (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 16)
    (hO : Wr s.mem (baseVal s (some 2#5)) 16)
    (hH : RdT s.mem (baseVal s (some 3#5)))
    (h : ∀ d : BitVec 5 → Nat, Rel [0#5, 2#5, 3#5] s d (runI iStage3 s) → d 0#5 = 16 → d 2#5 = 16 → d 3#5 = 0 → Q (runI iStage3 s)) :
    chain Q iStage3 s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [0#5, 2#5, 3#5] iStage3 (fun _ => 0) d acc ∧ (d 0#5 = 16 ∧ d 2#5 = 16 ∧ d 3#5 = 0) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iStage3
      exact
      (Sim.cons (one_st1_post 0x0#2 0x09#5 0x02#5 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_ldr_post 0x09#5 0x00#5 0x0000000000000010#64 (by decide) (by decide)) <|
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
      Sim.nil _ _)))))))))))))))), ?val, ?perm⟩
    case val => exact ⟨rfl, rfl, rfl⟩
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | exact hI.perm (by decide) | exact hO.perm (by decide) | exact hH.perm (by decide) (by decide)
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r hd.1 hd.2.1 hd.2.2)

theorem reachStage3T {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 43508) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 16)
    (hO : Wr s.mem (baseVal s (some 2#5)) 16)
    (hH : RdT s.mem (baseVal s (some 3#5)))
    (h : (runI iStage3 s).status = .Running →
      (runI iStage3 s).pc = pl.base + BitVec.ofNat 64 43568 →
      (P pl ex).CodeLoaded (runI iStage3 s).mem → (runI iStage3 s).sp = s.sp →
      Mono s.mem (runI iStage3 s).mem → (runI iStage3 s).spAligned = true → Reach cpu (P pl ex) (runI iStage3 s) Q)  (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  refine reach_block' hcpu hP sStage3 dStage3 gStage3 (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainStage3T s _ hal hI hO hH (fun _ r _ _ _ => fun a b c => h a b c r.sp r.mono r.al)

theorem chainStage4T (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 16)
    (hO : Wr s.mem (baseVal s (some 2#5)) 16)
    (hH : RdT s.mem (baseVal s (some 3#5)))
    (h : ∀ d : BitVec 5 → Nat, Rel [0#5, 2#5, 3#5] s d (runI iStage4 s) → d 0#5 = 16 → d 2#5 = 16 → d 3#5 = 0 → Q (runI iStage4 s)) :
    chain Q iStage4 s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [0#5, 2#5, 3#5] iStage4 (fun _ => 0) d acc ∧ (d 0#5 = 16 ∧ d 2#5 = 16 ∧ d 3#5 = 0) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iStage4
      exact
      (Sim.cons (one_st1_post 0x0#2 0x09#5 0x02#5 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_ldr_post 0x09#5 0x00#5 0x0000000000000010#64 (by decide) (by decide)) <|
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
      Sim.nil _ _))))))))))))))), ?val, ?perm⟩
    case val => exact ⟨rfl, rfl, rfl⟩
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | exact hI.perm (by decide) | exact hO.perm (by decide) | exact hH.perm (by decide) (by decide)
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r hd.1 hd.2.1 hd.2.2)

theorem reachStage4T {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 43568) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 16)
    (hO : Wr s.mem (baseVal s (some 2#5)) 16)
    (hH : RdT s.mem (baseVal s (some 3#5)))
    (h : (runI iStage4 s).status = .Running →
      (runI iStage4 s).pc = pl.base + BitVec.ofNat 64 43624 →
      (P pl ex).CodeLoaded (runI iStage4 s).mem → (runI iStage4 s).sp = s.sp →
      Mono s.mem (runI iStage4 s).mem → (runI iStage4 s).spAligned = true → Reach cpu (P pl ex) (runI iStage4 s) Q)  (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  refine reach_block' hcpu hP sStage4 dStage4 gStage4 (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainStage4T s _ hal hI hO hH (fun _ r _ _ _ => fun a b c => h a b c r.sp r.mono r.al)

theorem chainStage5T (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 16)
    (hO : Wr s.mem (baseVal s (some 2#5)) 16)
    (hH : RdT s.mem (baseVal s (some 3#5)))
    (h : ∀ d : BitVec 5 → Nat, Rel [0#5, 2#5, 3#5] s d (runI iStage5 s) → d 0#5 = 16 → d 2#5 = 16 → d 3#5 = 0 → Q (runI iStage5 s)) :
    chain Q iStage5 s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [0#5, 2#5, 3#5] iStage5 (fun _ => 0) d acc ∧ (d 0#5 = 16 ∧ d 2#5 = 16 ∧ d 3#5 = 0) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iStage5
      exact
      (Sim.cons (one_ldr_off 0x18#5 0x03#5 0x0000000000000060#64 (by decide) (by decide)) <|
      (Sim.cons (one_st1_post 0x0#2 0x09#5 0x02#5 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_ldr_post 0x09#5 0x00#5 0x0000000000000010#64 (by decide) (by decide)) <|
      (Sim.cons (one_ldr_off 0x19#5 0x03#5 0x0000000000000070#64 (by decide) (by decide)) <|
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
      Sim.nil _ _))))))))))))))))))), ?val, ?perm⟩
    case val => exact ⟨rfl, rfl, rfl⟩
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | exact hI.perm (by decide) | exact hO.perm (by decide) | exact hH.perm (by decide) (by decide)
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r hd.1 hd.2.1 hd.2.2)

theorem reachStage5T {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 43624) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 16)
    (hO : Wr s.mem (baseVal s (some 2#5)) 16)
    (hH : RdT s.mem (baseVal s (some 3#5)))
    (h : (runI iStage5 s).status = .Running →
      (runI iStage5 s).pc = pl.base + BitVec.ofNat 64 43696 →
      (P pl ex).CodeLoaded (runI iStage5 s).mem → (runI iStage5 s).sp = s.sp →
      Mono s.mem (runI iStage5 s).mem → (runI iStage5 s).spAligned = true → Reach cpu (P pl ex) (runI iStage5 s) Q)  (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  refine reach_block' hcpu hP sStage5 dStage5 gStage5 (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainStage5T s _ hal hI hO hH (fun _ r _ _ _ => fun a b c => h a b c r.sp r.mono r.al)

theorem chainStage6T (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 16)
    (hO : Wr s.mem (baseVal s (some 2#5)) 16)
    (hH : RdT s.mem (baseVal s (some 3#5)))
    (h : ∀ d : BitVec 5 → Nat, Rel [0#5, 2#5, 3#5] s d (runI iStage6 s) → d 0#5 = 16 → d 2#5 = 16 → d 3#5 = 0 → Q (runI iStage6 s)) :
    chain Q iStage6 s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [0#5, 2#5, 3#5] iStage6 (fun _ => 0) d acc ∧ (d 0#5 = 16 ∧ d 2#5 = 16 ∧ d 3#5 = 0) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iStage6
      exact
      (Sim.cons (one_st1_post 0x0#2 0x09#5 0x02#5 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_ldr_off 0x17#5 0x03#5 0x0000000000000050#64 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩)⟩))) <|
      (Sim.cons (one_ldr_post 0x09#5 0x00#5 0x0000000000000010#64 (by decide) (by decide)) <|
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
      Sim.nil _ _))))))))))))))))), ?val, ?perm⟩
    case val => exact ⟨rfl, rfl, rfl⟩
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | exact hI.perm (by decide) | exact hO.perm (by decide) | exact hH.perm (by decide) (by decide)
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r hd.1 hd.2.1 hd.2.2)

theorem reachStage6T {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 43696) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 0#5)) 16)
    (hO : Wr s.mem (baseVal s (some 2#5)) 16)
    (hH : RdT s.mem (baseVal s (some 3#5)))
    (h : (runI iStage6 s).status = .Running →
      (runI iStage6 s).pc = pl.base + BitVec.ofNat 64 43760 →
      (P pl ex).CodeLoaded (runI iStage6 s).mem → (runI iStage6 s).sp = s.sp →
      Mono s.mem (runI iStage6 s).mem → (runI iStage6 s).spAligned = true → Reach cpu (P pl ex) (runI iStage6 s) Q)  (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  refine reach_block' hcpu hP sStage6 dStage6 gStage6 (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainStage6T s _ hal hI hO hH (fun _ r _ _ _ => fun a b c => h a b c r.sp r.mono r.al)

end AesGcmAllKenc192
end

section
-- module Solutions.AesGcmKencD192.AllKenc192_TlMath
/-! # Math for the tail `+0xbe0 … +0xf24` of the 192-bit encrypt kernel

Lane lemmas for the Karatsuba products of the tail stages, the counter decrement `sub4s`, the
partial GHASH sums over the tail blocks (`sL`, `sH`, `sM`) and their reduction, GHASH over `r`
output blocks, and memory facts for single 128-bit stores. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmAllKenc192

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197

/-! ## Lanes -/

theorem lo_setLane0 (d e : BitVec 128) : lo (setLane d 0 e) = lo e := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  have : ((1#128 <<< 64) - 1#128) = BitVec.ofNat 128 (2 ^ 64 - 1) := by decide
  simp only [lo, setLane, this, Nat.zero_mul, BitVec.shiftLeft_zero, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat,
    Nat.testBit_two_pow_sub_one]
  simp [hi', show i < 128 by omega]

theorem hi_setLane1 (d e : BitVec 128) : hi (setLane d 1 e) = lo e := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  have : ((1#128 <<< 64) - 1#128) = BitVec.ofNat 128 (2 ^ 64 - 1) := by decide
  simp only [hi, lo, setLane, this, Nat.one_mul, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat,
    Nat.testBit_two_pow_sub_one, BitVec.getLsbD_shiftLeft]
  simp [hi', show 64 + i < 128 by omega]
  all_goals (intros; omega)

theorem lo_lane1 (x : BitVec 128) : lo (getSimdLane x 64 1) = hi x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  have : ((1#128 <<< 64) - 1#128) = BitVec.ofNat 128 (2 ^ 64 - 1) := by decide
  simp only [lo, hi, getSimdLane, this, Nat.one_mul, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_and, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one,
    BitVec.getLsbD_ushiftRight]
  simp [hi', show i < 128 by omega]

theorem lo_lane0 (x : BitVec 128) : lo (getSimdLane x 64 0) = lo x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  have : ((1#128 <<< 64) - 1#128) = BitVec.ofNat 128 (2 ^ 64 - 1) := by decide
  simp only [lo, getSimdLane, this, Nat.zero_mul, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_and, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one,
    BitVec.getLsbD_ushiftRight]
  simp [hi', show i < 128 by omega]

theorem lo_xor8 (a b : BitVec 128) : lo (xor8 a b) = lo a ^^^ lo b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp [lo, xor8, hi', show i < 128 by omega]

theorem lo_swap (x : BitVec 128) : lo (swap64 x) = hi x := lo_append _ _
theorem hi_swap (x : BitVec 128) : hi (swap64 x) = lo x := hi_append _ _

theorem swap_xor (a b : BitVec 128) : swap64 (a ^^^ b) = swap64 a ^^^ swap64 b := by
  unfold swap64; rw [lo_x, hi_x, app_x]

theorem swap_swap (a : BitVec 128) : swap64 (swap64 a) = a := by
  unfold swap64; rw [lo_append, hi_append, hi_lo_self]

theorem ext8_self (a : BitVec 128) : ext8 a a = swap64 a := ext8_lohi a a

/-! ## The products of a tail stage, `x = rev64 v9 ^ t0`, `c = swap64 x` -/

theorem tl_L (x T : BitVec 128) : pmull2 x (ext8 T T) = pm (lo (swap64 x)) (lo T) := by
  rw [pmull2_eq, ext8_self, lo_swap, hi_swap]
theorem tl_H (x T : BitVec 128) : pmull x (ext8 T T) = pm (hi (swap64 x)) (hi T) := by
  rw [pmull_eq, ext8_self, lo_swap, hi_swap]

theorem lo_midX (w x : BitVec 128) :
    lo (xor8 (setLane w 0 (getSimdLane x 64 1)) x) = lo (swap64 x) ^^^ hi (swap64 x) := by
  rw [lo_xor8, lo_setLane0, lo_lane1, lo_swap, hi_swap]

theorem tl_Mlo (w x K : BitVec 128) :
    pmull (xor8 (setLane w 0 (getSimdLane x 64 1)) x) K =
      pm (lo (swap64 x) ^^^ hi (swap64 x)) (lo K) := by
  rw [pmull_eq, lo_midX]

theorem tl_Mhi1 (w x w' K : BitVec 128) :
    pmull (xor8 (setLane w 0 (getSimdLane x 64 1)) x) (setLane w' 0 (getSimdLane K 64 1)) =
      pm (lo (swap64 x) ^^^ hi (swap64 x)) (hi K) := by
  rw [pmull_eq, lo_midX, lo_setLane0, lo_lane1]

theorem tl_Mhi (w x K : BitVec 128) :
    pmull2 (setLane (xor8 (setLane w 0 (getSimdLane x 64 1)) x) 1
      (getSimdLane (xor8 (setLane w 0 (getSimdLane x 64 1)) x) 64 0)) K =
      pm (lo (swap64 x) ^^^ hi (swap64 x)) (hi K) := by
  rw [pmull2_eq, hi_setLane1, lo_lane0, lo_midX]

theorem lo_kk (a b : BitVec 128) : lo (kara a ++ kara b) = lo b ^^^ hi b := by
  rw [lo_append, kara_eq]
theorem hi_kk (a b : BitVec 128) : hi (kara a ++ kara b) = lo a ^^^ hi a := by
  rw [hi_append, kara_eq]

/-! ## The counter decrement of the cascade -/

theorem sub4s_lanes (a b : BitVec 128) : sub4s a b =
    (a.extractLsb' 96 32 - b.extractLsb' 96 32) ++ (a.extractLsb' 64 32 - b.extractLsb' 64 32) ++
    (a.extractLsb' 32 32 - b.extractLsb' 32 32) ++ (a.extractLsb' 0 32 - b.extractLsb' 0 32) := by
  have r : sub4s a b = 0#128 |||
      ((((a >>> (0 * 32) &&& ((1#128 <<< 32) - 1#128)) - (b >>> (0 * 32) &&& ((1#128 <<< 32) - 1#128))) &&& ((1#128 <<< 32) - 1#128)) <<< (0 * 32)) |||
      ((((a >>> (1 * 32) &&& ((1#128 <<< 32) - 1#128)) - (b >>> (1 * 32) &&& ((1#128 <<< 32) - 1#128))) &&& ((1#128 <<< 32) - 1#128)) <<< (1 * 32)) |||
      ((((a >>> (2 * 32) &&& ((1#128 <<< 32) - 1#128)) - (b >>> (2 * 32) &&& ((1#128 <<< 32) - 1#128))) &&& ((1#128 <<< 32) - 1#128)) <<< (2 * 32)) |||
      ((((a >>> (3 * 32) &&& ((1#128 <<< 32) - 1#128)) - (b >>> (3 * 32) &&& ((1#128 <<< 32) - 1#128))) &&& ((1#128 <<< 32) - 1#128)) <<< (3 * 32)) := by
    simp [sub4s, zipSimdLanes, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
      List.range']
  have lane : ∀ (x : BitVec 128) (s : Nat),
      ((x >>> s) &&& 4294967295#128) = (x.extractLsb' s 32).setWidth 128 := by
    intro x s
    rw [show 4294967295#128 = BitVec.ofNat 128 (2 ^ 32 - 1) by decide]
    apply BitVec.eq_of_getLsbD_eq; intro i hi'
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat,
      Nat.testBit_two_pow_sub_one, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
    by_cases h : i < 32 <;> simp [h, hi', -BitVec.getLsbD_eq_getElem]
  have sub : ∀ x y : BitVec 32,
      (x.setWidth 128 - y.setWidth 128) &&& 4294967295#128 = (x - y).setWidth 128 := by
    intro x y
    rw [show 4294967295#128 = BitVec.ofNat 128 (2 ^ 32 - 1) by decide]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat,
      show (2 ^ 32 - 1) % 2 ^ 128 = 2 ^ 32 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    have := x.isLt; have := y.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_setWidth]
    omega
  rw [r]
  simp only [show (1#128 <<< 32) - 1#128 = 4294967295#128 by decide, Nat.zero_mul, Nat.one_mul,
    Nat.reduceMul, lane, sub]
  generalize a.extractLsb' 0 32 - b.extractLsb' 0 32 = w0
  generalize a.extractLsb' 32 32 - b.extractLsb' 32 32 = w1
  generalize a.extractLsb' 64 32 - b.extractLsb' 64 32 = w2
  generalize a.extractLsb' 96 32 - b.extractLsb' 96 32 = w3
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_append, BitVec.getLsbD_zero]
  interval_cases i <;> simp [-BitVec.getLsbD_eq_getElem]

theorem sub4s_oneTop (v : BitVec 128) : sub4s v oneTop = AesGcmAllKencMath.addTop (-1#32) v := by
  rw [sub4s_lanes]
  have e : oneTop.extractLsb' 96 32 = 1#32 ∧ oneTop.extractLsb' 64 32 = 0#32 ∧
      oneTop.extractLsb' 32 32 = 0#32 ∧ oneTop.extractLsb' 0 32 = 0#32 := by decide
  rw [e.1, e.2.1, e.2.2.1, e.2.2.2]
  simp only [BitVec.sub_zero, AesGcmAllKencMath.addTop, BitVec.sub_eq_add_neg]
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.getLsbD_append]
  interval_cases i <;> simp

theorem sub4s_rawCtr (c0 : BitVec 128) (j : Nat) :
    sub4s (rawCtr c0 (j + 1)) oneTop = rawCtr c0 j := by
  rw [sub4s_oneTop, rawCtr, addTop_addTop, rawCtr, BitVec.ofNat_add, BitVec.add_assoc,
    show BitVec.ofNat 32 1 + -1#32 = 0#32 by decide, BitVec.add_zero]

/-! ## Partial GHASH sums over the tail blocks

Tail block `q` (of `r`) is multiplied by `H^(r-q)`; `sL`, `sH`, `sM` are the three Karatsuba
accumulators after the first `q` blocks (registers `v17`, `v19`, `v18`). -/

theorem zx0 (x : BitVec 128) : 0 ^^^ x = x := BitVec.zero_xor
theorem swap_zero' : swap64 (0 : BitVec 128) = 0 := by decide

/-- The block entering a stage: `rev64 v9 ^ t0`, halves swapped. -/
theorem stage_c (v9 v16 Y : BitVec 128) (q : Nat)
    (h16 : v16 = if q = 0 then ext8 Y Y else 0) :
    swap64 (AesGcmAllFw.rev64 v9 ^^^ v16) =
      tblk Y (fun _ => blockOfBytes (leBytes 16 v9)) q := by
  rw [swap_xor, swap_rev64, h16, tblk, BitVec.xor_comm]
  by_cases h : q = 0
  · rw [if_pos h, if_pos h, ext8_self, swap_swap]
  · rw [if_neg h, if_neg h, swap_zero']

/-! ## Memory -/

section
variable {g : LG} {m0 : Memory}

/-- Writing output block `j` extends `MemAt` by one block. -/
theorem memAt_write1 (L : Layout g m0) {m : Memory} {j : Nat} (M : MemAt g m0 m j)
    (hj : j < g.N) (v : BitVec 128) (hv : leBytes 16 v = (g.y.drop (16 * j)).take 16) :
    MemAt g m0 (m.write128 (g.out + BitVec.ofNat 64 (16 * j)) v) (j + 1) := by
  have hb := L.bound
  have hw : m.write128 (g.out + BitVec.ofNat 64 (16 * j)) v =
      writeBlocks m (g.out + BitVec.ofNat 64 (16 * j)) (fun _ => v) 1 := by
    simp [writeBlocks]
  rw [hw]
  have keep : ∀ x, (∀ t, t < 16 → x ≠ g.out + BitVec.ofNat 64 (16 * j + t)) →
      (writeBlocks m (g.out + BitVec.ofNat 64 (16 * j)) (fun _ => v) 1).cells x = m.cells x := by
    intro x hx
    exact wb_cells _ _ _ _ 1 fun t ht => by rw [add_add_ofNat]; exact hx t ht
  have perm' : ∀ x, (writeBlocks m (g.out + BitVec.ofNat 64 (16 * j)) (fun _ => v) 1).perm x = m0.perm x := by
    intro x; rw [wb_perm]; exact M.perm x
  refine ⟨fun x hx => ?_, Mono.trans M.mono (wb_mono _ _ _ 1), perm', fun i hi => ?_,
    M.wok.trans (wok_writeBlocks _ _ _ 1)⟩
  · rw [keep x fun t ht => hx _ (by omega)]
    exact M.frame x fun i hi => hx i (by omega)
  · have hy := y_length L
    have hil : i < 16 * (j + 1) := by rw [List.length_take] at hi; omega
    have hr : ((writeBlocks m (g.out + BitVec.ofNat 64 (16 * j)) (fun _ => v) 1).perm (g.out + BitVec.ofNat 64 i)).r = true := by
      rw [perm']; exact L.outR i (by omega)
    rw [List.getElem_take]
    by_cases h : i < 16 * j
    · have c : (writeBlocks m (g.out + BitVec.ofNat 64 (16 * j)) (fun _ => v) 1).cells (g.out + BitVec.ofNat 64 i) =
          m.cells (g.out + BitVec.ofNat 64 i) :=
        keep _ fun t ht => off_ne _ (by omega) (by omega) (by omega)
      have old := M.written i (by rw [List.length_take]; omega)
      rw [List.getElem_take] at old
      exact ⟨(read8_cells c).trans old.1, hr, (lazy_cells c).trans old.2.2⟩
    · obtain ⟨t, ht, rfl⟩ : ∃ t, t < 16 ∧ i = 16 * j + t :=
        ⟨i - 16 * j, by omega, by omega⟩
      have w := wb_in m (g.out + BitVec.ofNat 64 (16 * j)) (fun _ => v) 1 (by omega) 0 t (by omega) ht
      rw [show 16 * 0 + t = t by omega, add_add_ofNat] at w
      refine ⟨?_, hr, w.2⟩
      rw [w.1]
      have := congrArg (fun l => l[t]?) hv
      simp only [leBytes, List.getElem?_map, List.getElem?_range ht, Option.map_some,
        List.getElem?_take_of_lt ht, List.getElem?_drop] at this
      rw [List.getElem?_eq_getElem (by omega)] at this
      exact Option.some.inj this

end

end AesGcmAllKenc192
end

section
-- module Solutions.AesGcmKencD192.AllKenc192_TlXregs
/-! Generated by `gen_tl/xregs.py`: general registers kept by the tail segments. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmAllKenc192
open Arm64 AesGcmAllFw

theorem TStart_x (s : State) (r : BitVec 5) (h0 : r ≠ 0#5) (h2 : r ≠ 2#5) (h5 : r ≠ 5#5) :
    (runI iTStart s).regs.regs r = s.regs.regs r := by
  have h : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 2#5 → r ≠ 5#5 → decide (TStartSeg.sym.x r = .reg r) = true := by
    decide +kernel
  rw [(TStartSeg.agree s).x, of_decide_eq_true (h r h0 h2 h5)]
  simp only [T.A.den]

theorem Casc1_x (s : State) (r : BitVec 5) (h0 : r ≠ 0#5) (h2 : r ≠ 2#5) (h5 : r ≠ 5#5) :
    (runI iCasc1 s).regs.regs r = s.regs.regs r := by
  have h : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 2#5 → r ≠ 5#5 → decide (Casc1Seg.sym.x r = .reg r) = true := by
    decide +kernel
  rw [(Casc1Seg.agree s).x, of_decide_eq_true (h r h0 h2 h5)]
  simp only [T.A.den]

theorem Casc2_x (s : State) (r : BitVec 5) (h0 : r ≠ 0#5) (h2 : r ≠ 2#5) (h5 : r ≠ 5#5) :
    (runI iCasc2 s).regs.regs r = s.regs.regs r := by
  have h : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 2#5 → r ≠ 5#5 → decide (Casc2Seg.sym.x r = .reg r) = true := by
    decide +kernel
  rw [(Casc2Seg.agree s).x, of_decide_eq_true (h r h0 h2 h5)]
  simp only [T.A.den]

theorem Stage1_x (s : State) (r : BitVec 5) (h0 : r ≠ 0#5) (h2 : r ≠ 2#5) (h5 : r ≠ 5#5) :
    (runI iStage1 s).regs.regs r = s.regs.regs r := by
  have h : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 2#5 → r ≠ 5#5 → decide (Stage1Seg.sym.x r = .reg r) = true := by
    decide +kernel
  rw [(Stage1Seg.agree s).x, of_decide_eq_true (h r h0 h2 h5)]
  simp only [T.A.den]

theorem Stage2_x (s : State) (r : BitVec 5) (h0 : r ≠ 0#5) (h2 : r ≠ 2#5) (h5 : r ≠ 5#5) :
    (runI iStage2 s).regs.regs r = s.regs.regs r := by
  have h : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 2#5 → r ≠ 5#5 → decide (Stage2Seg.sym.x r = .reg r) = true := by
    decide +kernel
  rw [(Stage2Seg.agree s).x, of_decide_eq_true (h r h0 h2 h5)]
  simp only [T.A.den]

theorem Stage3_x (s : State) (r : BitVec 5) (h0 : r ≠ 0#5) (h2 : r ≠ 2#5) (h5 : r ≠ 5#5) :
    (runI iStage3 s).regs.regs r = s.regs.regs r := by
  have h : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 2#5 → r ≠ 5#5 → decide (Stage3Seg.sym.x r = .reg r) = true := by
    decide +kernel
  rw [(Stage3Seg.agree s).x, of_decide_eq_true (h r h0 h2 h5)]
  simp only [T.A.den]

theorem Stage4_x (s : State) (r : BitVec 5) (h0 : r ≠ 0#5) (h2 : r ≠ 2#5) (h5 : r ≠ 5#5) :
    (runI iStage4 s).regs.regs r = s.regs.regs r := by
  have h : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 2#5 → r ≠ 5#5 → decide (Stage4Seg.sym.x r = .reg r) = true := by
    decide +kernel
  rw [(Stage4Seg.agree s).x, of_decide_eq_true (h r h0 h2 h5)]
  simp only [T.A.den]

theorem Stage5_x (s : State) (r : BitVec 5) (h0 : r ≠ 0#5) (h2 : r ≠ 2#5) (h5 : r ≠ 5#5) :
    (runI iStage5 s).regs.regs r = s.regs.regs r := by
  have h : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 2#5 → r ≠ 5#5 → decide (Stage5Seg.sym.x r = .reg r) = true := by
    decide +kernel
  rw [(Stage5Seg.agree s).x, of_decide_eq_true (h r h0 h2 h5)]
  simp only [T.A.den]

theorem Stage6_x (s : State) (r : BitVec 5) (h0 : r ≠ 0#5) (h2 : r ≠ 2#5) (h5 : r ≠ 5#5) :
    (runI iStage6 s).regs.regs r = s.regs.regs r := by
  have h : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 2#5 → r ≠ 5#5 → decide (Stage6Seg.sym.x r = .reg r) = true := by
    decide +kernel
  rw [(Stage6Seg.agree s).x, of_decide_eq_true (h r h0 h2 h5)]
  simp only [T.A.den]

end AesGcmAllKenc192
end

section
-- module Solutions.AesGcmKencD192.AllKenc192_TlInv
/-! # Invariants of the tail

With `k` blocks done on entry and `r = N - k` tail blocks:
* `CC k c s` — after `TStart` and `Casc1 … Casc(c-1)` (`1 ≤ c ≤ 8`), so `r ≤ 9 - c`: the first tail
  block is computed (`v9`), the counter registers are shifted down by `c - 1`, `v30` counts back.
* `SI k q i s` — at the entry of `Stage i` (`i ≤ 7`) or of `Fin` (`i = 8`), `q = i + r - 9` tail
  blocks stored and hashed into the Karatsuba sums `v17`/`v18`/`v19`, block `k + q` pending in `v9`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmAllKenc192

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

theorem TB.x3 {s : State} {ivP : BitVec 64} {R : BitVec 5 → BitVec 64} (B : TB pl ex g m0 s)
    (E : REnv g ivP R) : s.regs.regs 3#5 = g.xiP :=
  (B.xo _ (by decide) (by decide) (by decide)).trans E.r3

/-- **The cascade reaches a stage**: when `r = 9 - c`, the state after `Casc(c-1)` is the entry
of `Stage c`. -/
theorem si_of_cc {k c : Nat} {s : State} (C : CC pl ex g m0 k c s) (hr : g.N - k = 9 - c)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 (stPc c)) : SI pl ex g m0 k 0 c s where
  B := C.B
  pc := hpc
  hq := by have := C.hc; omega
  hi := C.hc
  hk := C.hk
  hr := by have := C.hc; omega
  x0 := C.x0
  x2 := C.x2
  v9 := C.v9
  v16 := by rw [if_pos rfl]; exact C.v16
  acc := fun h => by
    obtain ⟨a, b, c⟩ := C.acc h
    exact ⟨a, b, c⟩
  ks := fun j h1 h2 => by have := C.ks j h1 h2; simpa using this
  v30 := by rw [C.v30]; congr 1; have := C.hc; omega
  hA := fun h => C.hA (by omega)
  hB := fun h => C.hB (by omega)
  hC := C.hC
  mem := C.mem

/-- A table entry read in a memory that differs from `m0` only in output bytes. -/
theorem tab_read (L : Layout g m0) {m : Memory} {j : Nat} (M : MemAt g m0 m j) (hj : j ≤ g.N)
    (o : Nat) (h1 : 32 ≤ o) (h2 : o + 16 ≤ 224) :
    m.read128 (g.xiP + BitVec.ofNat 64 o) = Tm g m0 o :=
  disj_read128 M hj fun t ht => L.tabD _ (by omega) (by omega)

/-- **The accumulator update of a stage** (power `n` of `H`). -/
theorem stage_acc (H : BitVec 128) (r q n : Nat) (c : Nat → BitVec 128) (x T : BitVec 128)
    (km : BitVec 64) (hc : swap64 x = c q) (hn : r - q = n) (hT : T = twist (hpow H n))
    (hk : km = lo (twist (hpow H n)) ^^^ hi (twist (hpow H n))) (L0 M0 H0 : BitVec 128)
    (hL : L0 = sL H r c q) (hM : M0 = sM H r c q) (hH : H0 = sH H r c q) :
    L0 ^^^ pmull2 x (ext8 T T) = sL H r c (q + 1) ∧
    H0 ^^^ pmull x (ext8 T T) = sH H r c (q + 1) ∧
    M0 ^^^ pm (lo (swap64 x) ^^^ hi (swap64 x)) km = sM H r c (q + 1) := by
  rw [tl_L, tl_H, hc, hT, hk, hL, hM, hH, sL, sH, sM, hn]
  exact ⟨rfl, rfl, rfl⟩

/-- The pending output block of a stage: input block `j` with the keystream of block `j`. -/
theorem stage_out (L : Layout g m0) {m : Memory} {j : Nat} (M : MemAt g m0 m j) (hj : j < g.N)
    (v w : BitVec 128) (hv : KS g m0 v j) (hw : w = K12 g m0) :
    leBytes 16 (m.read128 (g.inp + BitVec.ofNat 64 (16 * j)) ^^^ v ^^^ w) = yb g j := by
  rw [BitVec.xor_assoc, hw, hv _ hj, in_block L M j le_rfl hj, yb, y_block_e192 L j hj]

/-- The block a stage hashes. -/
theorem si_c {k q i : Nat} {s : State} (I : SI pl ex g m0 k q i s) :
    swap64 (AesGcmAllFw.rev64 (s.vregs.regs 9#5) ^^^ s.vregs.regs 16#5) = tb g k q := by
  rw [stage_c _ _ (g.acc k) q I.v16, I.v9]
  rfl

theorem off16 (a : BitVec 64) (n : Nat) :
    a + BitVec.ofNat 64 (16 * n) + 0x0000000000000010#64 = a + BitVec.ofNat 64 (16 * (n + 1)) := by
  rw [show (0x0000000000000010#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_add_ofNat]
  congr 2

theorem off16' (a : BitVec 64) (n : Nat) :
    a + BitVec.ofNat 64 (16 * n) + 16#64 = a + BitVec.ofNat 64 (16 * (n + 1)) := off16 a n

/-- `CC` does not depend on `pc`. -/
theorem CC.setpc {k c : Nat} {s : State} (C : CC pl ex g m0 k c s) (x : BitVec 64) :
    CC pl ex g m0 k c { s with pc := x } :=
  { B := { run := C.B.run, code := C.B.code, al := C.B.al, sp := C.B.sp, xo := C.B.xo, v29 := C.B.v29 }
    hc := C.hc, hk := C.hk, x0 := C.x0, x2 := C.x2, x5 := C.x5, v9 := C.v9, v16 := C.v16,
    acc := C.acc, ks := C.ks, ks1 := C.ks1, v30 := C.v30, v31 := C.v31, hA := fun h =>
      { v20 := (C.hA h).v20, v21 := (C.hA h).v21, v22 := (C.hA h).v22, v23 := (C.hA h).v23,
        v24 := (C.hA h).v24, v25 := (C.hA h).v25 }
    hB := C.hB, hC := C.hC, mem := C.mem }

theorem toInt_ofNat_small (n : Nat) (h : n < 2 ^ 62) : (BitVec.ofNat 64 n).toInt = n := by
  have : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat]; omega
  rw [toInt_small _ (by omega), this]

theorem sub_off (a : BitVec 64) (x y : Nat) (hy : y ≤ x) (hx : x < 2 ^ 64) :
    (a + BitVec.ofNat 64 x) - (a + BitVec.ofNat 64 y) = BitVec.ofNat 64 (x - y) := by
  apply BitVec.eq_of_toNat_eq
  have := a.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

end

end AesGcmAllKenc192
end

section
-- module Solutions.AesGcmKencD192.AllKenc192_TlCasc
/-! Generated by `gen_tl/casc.py`: the cascade `Casc1 … Casc7` (`CC c → CC (c+1)`). -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace AesGcmAllKenc192

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

/-- **Casc1**: shift the counter registers, count `v30` back. -/
theorem casc1_step {cpu : V2.Cpu} (hP : opensslDebianAesGcmAllLib.Placeable pl) (Ly : Layout g m0) {ivP : BitVec 64}
    {R : BitVec 5 → BitVec 64} (E : REnv g ivP R) {k : Nat} {s : State} (C : CC pl ex g m0 k 1 s)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 43220)  (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s (fun t => CC pl ex g m0 k 2 t ∧ t.pc = pl.base + BitVec.ofNat 64 43264 ∧
      t.pstate = (AddWithCarry64 (BitVec.ofNat 64 (16 * (g.N - k))) (~~~((0x060#12).zeroExtend 64)) true).2) := by
  have hk := C.hk
  have e3 := C.B.x3 E
  refine reachCasc1T hP s _ C.B.run C.B.code hpc C.B.al ?_ ?_
  · show RdT s.mem (s.regs.regs 3#5)
    intro a len h1 h2
    rw [e3]; exact (C.mem.mono _ _).1 (Ly.tabR a len h1 h2)
  intro hrun hpc' hCL hsp hmono hal
  refine Reach.done ⟨⟨⟨hrun, hCL, hal, by rw [hsp]; exact C.B.sp, fun r h0 h2 h5 => by
      rw [Casc1_x s r h0 h2 h5]; exact C.B.xo r h0 h2 h5, by rw [Casc1Seg.out_v29]; exact C.B.v29⟩,
    by omega, hk, by rw [Casc1Seg.out_x0]; exact C.x0, by rw [Casc1Seg.out_x2]; exact C.x2,
    by rw [Casc1Seg.out_x5]; exact C.x5, by rw [Casc1Seg.out_v9]; exact C.v9,
    by rw [Casc1Seg.out_v16]; exact C.v16, ?_, ?_, by rw [Casc1Seg.out_v1]; exact C.ks1, ?_,
    by rw [Casc1Seg.out_v31]; exact C.v31, ?_, ?_, ?_, by rw [Casc1Seg.out_mem]; exact C.mem⟩, hpc', ?_⟩
  · intro _; exact ⟨Casc1Seg.out_v17 s, Casc1Seg.out_v18 s, Casc1Seg.out_v19 s⟩
  · intro j h1 h2
    obtain rfl | rfl | rfl | rfl | rfl | rfl : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    · rw [Casc1Seg.out_v2, BitVec.or_self]; exact C.ks1
    · rw [Casc1Seg.out_v3, BitVec.or_self]; exact C.ks 2 (by decide) (by decide)
    · rw [Casc1Seg.out_v4, BitVec.or_self]; exact C.ks 3 (by decide) (by decide)
    · rw [Casc1Seg.out_v5, BitVec.or_self]; exact C.ks 4 (by decide) (by decide)
    · rw [Casc1Seg.out_v6, BitVec.or_self]; exact C.ks 5 (by decide) (by decide)
    · rw [Casc1Seg.out_v7, BitVec.or_self]; exact C.ks 6 (by decide) (by decide)
  · rw [Casc1Seg.out_v30, C.v30, C.v31, show k + 9 - 1 = (k + 9 - 2) + 1 by omega, sub4s_rawCtr]
  · intro _
    have hA := C.hA (by decide)
    exact ⟨by rw [Casc1Seg.out_v20]; exact hA.v20, by rw [Casc1Seg.out_v21]; exact hA.v21,
      by rw [Casc1Seg.out_v22]; exact hA.v22, by rw [Casc1Seg.out_v23]; exact hA.v23,
      by rw [Casc1Seg.out_v24]; exact hA.v24, by rw [Casc1Seg.out_v25]; exact hA.v25⟩
  · intro h; omega
  · intro h; omega
  · rw [Casc1Seg.out_flags, C.x5]

/-- **Casc2**: shift the counter registers, count `v30` back. -/
theorem casc2_step {cpu : V2.Cpu} (hP : opensslDebianAesGcmAllLib.Placeable pl) (Ly : Layout g m0) {ivP : BitVec 64}
    {R : BitVec 5 → BitVec 64} (E : REnv g ivP R) {k : Nat} {s : State} (C : CC pl ex g m0 k 2 s)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 43268)  (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s (fun t => CC pl ex g m0 k 3 t ∧ t.pc = pl.base + BitVec.ofNat 64 43296 ∧
      t.pstate = (AddWithCarry64 (BitVec.ofNat 64 (16 * (g.N - k))) (~~~((0x050#12).zeroExtend 64)) true).2) := by
  have hk := C.hk
  have e3 := C.B.x3 E
  refine reachCasc2T hP s _ C.B.run C.B.code hpc C.B.al ?_ ?_
  · show RdT s.mem (s.regs.regs 3#5)
    intro a len h1 h2
    rw [e3]; exact (C.mem.mono _ _).1 (Ly.tabR a len h1 h2)
  intro hrun hpc' hCL hsp hmono hal
  refine Reach.done ⟨⟨⟨hrun, hCL, hal, by rw [hsp]; exact C.B.sp, fun r h0 h2 h5 => by
      rw [Casc2_x s r h0 h2 h5]; exact C.B.xo r h0 h2 h5, by rw [Casc2Seg.out_v29]; exact C.B.v29⟩,
    by omega, hk, by rw [Casc2Seg.out_x0]; exact C.x0, by rw [Casc2Seg.out_x2]; exact C.x2,
    by rw [Casc2Seg.out_x5]; exact C.x5, by rw [Casc2Seg.out_v9]; exact C.v9,
    by rw [Casc2Seg.out_v16]; exact C.v16, ?_, ?_, by rw [Casc2Seg.out_v1]; exact C.ks1, ?_,
    by rw [Casc2Seg.out_v31]; exact C.v31, ?_, ?_, ?_, by rw [Casc2Seg.out_mem]; exact C.mem⟩, hpc', ?_⟩
  · intro _
    obtain ⟨a1, a2, a3⟩ := C.acc (by decide)
    exact ⟨by rw [Casc2Seg.out_v17]; exact a1, by rw [Casc2Seg.out_v18]; exact a2, by rw [Casc2Seg.out_v19]; exact a3⟩
  · intro j h1 h2
    obtain rfl | rfl | rfl | rfl | rfl : j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    · rw [Casc2Seg.out_v3, BitVec.or_self]; exact C.ks1
    · rw [Casc2Seg.out_v4, BitVec.or_self]; exact C.ks 3 (by decide) (by decide)
    · rw [Casc2Seg.out_v5, BitVec.or_self]; exact C.ks 4 (by decide) (by decide)
    · rw [Casc2Seg.out_v6, BitVec.or_self]; exact C.ks 5 (by decide) (by decide)
    · rw [Casc2Seg.out_v7, BitVec.or_self]; exact C.ks 6 (by decide) (by decide)
  · rw [Casc2Seg.out_v30, C.v30, C.v31, show k + 9 - 2 = (k + 9 - 3) + 1 by omega, sub4s_rawCtr]
  · intro _
    have hA := C.hA (by decide)
    exact ⟨by rw [Casc2Seg.out_v20]; exact hA.v20, by rw [Casc2Seg.out_v21]; exact hA.v21,
      by rw [Casc2Seg.out_v22]; exact hA.v22, by rw [Casc2Seg.out_v23]; exact hA.v23,
      by rw [Casc2Seg.out_v24]; exact hA.v24, by rw [Casc2Seg.out_v25]; exact hA.v25⟩
  · intro h; omega
  · intro h; omega
  · rw [Casc2Seg.out_flags, C.x5]

end

end AesGcmAllKenc192
end

section
-- module Solutions.AesGcmKencD192.AllKenc192_TlStA
/-! Generated by `gen_tl/stages.py`: the tail stages `SI k q i → SI k (q+1) (i+1)`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace AesGcmAllKenc192

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

/-- **Stage 1** (`more_than_7`): stores tail block `q`, hashes it with `H^8`, computes
the next output block from `v1`. -/
theorem stage1_step {cpu : V2.Cpu} (hP : opensslDebianAesGcmAllLib.Placeable pl) (L : Layout g m0) {ivP : BitVec 64}
    {R : BitVec 5 → BitVec 64} (E : REnv g ivP R) {k q : Nat} {s : State}
    (I : SI pl ex g m0 k q 1 s)  (hcpu : CpuHas kbits cpu := by assumption) : Reach cpu (P pl ex) s (SI pl ex g m0 k (q + 1) 2) := by
  have hq := I.hq
  have hk := I.hk
  have hr := I.hr
  have hb := L.bound
  have e0 := I.x0
  have e2 := I.x2
  have e3 := I.B.x3 E
  refine reachStage1T hP s _ I.B.run I.B.code I.pc I.B.al ?_ ?_ ?_ ?_
  · show Rd s.mem (s.regs.regs 0#5) 16
    intro a len hl
    rw [e0, add_add_ofNat]
    exact (I.mem.mono _ _).1 (canRead_slice L.inR _ _ (by rw [L.xLen]; omega))
  · show Wr s.mem (s.regs.regs 2#5) 16
    intro a len hl
    rw [e2, add_add_ofNat]
    exact (I.mem.mono _ _).2 (L.outW _ _ (by omega))
  · show RdT s.mem (s.regs.regs 3#5)
    intro a len h1 h2
    rw [e3]; exact (I.mem.mono _ _).1 (L.tabR a len h1 h2)
  intro hrun hpc hCL hsp hmono hal
  have M' := memAt_write1 L I.mem (by omega) _ I.v9
  have hm := Stage1Seg.out_mem s
  rw [e2] at hm
  have hA := I.hA (by decide)
  have hT : Tm g m0 208 = twist (hpow g.H 8) := L.tab.p8
  have hKt := L.tab.k78
  refine Reach.done ⟨⟨hrun, hCL, hal, by rw [hsp]; exact I.B.sp, fun r h0 h2 h5 => by
      rw [Stage1_x s r h0 h2 h5]; exact I.B.xo r h0 h2 h5, by rw [Stage1Seg.out_v29]; exact I.B.v29⟩,
    hpc, by omega, by omega, hk, I.hr, ?_, ?_, ?_, ?_, ?_, ?_, by rw [Stage1Seg.out_v30]; exact I.v30, ?_, ?_, ?_,
    by rw [hm]; exact M'⟩
  · rw [Stage1Seg.out_x0, e0, off16]
    exact congrArg (fun n => g.inp + BitVec.ofNat 64 (16 * n)) (by omega)
  · rw [Stage1Seg.out_x2, e2, off16']
    exact congrArg (fun n => g.out + BitVec.ofNat 64 (16 * n)) (by omega)
  · rw [Stage1Seg.out_v9, e2, e0]
    have := I.ks 1 le_rfl (by decide)
    rw [Nat.sub_self, Nat.add_zero] at this
    exact stage_out L M' (by omega) _ _ this I.B.v29
  · rw [Stage1Seg.out_v16, if_neg (by omega)]; rfl
  · intro _
    have hc := si_c I
    have hn : g.N - k - q = 8 := by omega
    have hLMH : (0 : BitVec 128) = sL g.H (g.N - k) (tb g k) q ∧ (0 : BitVec 128) = sM g.H (g.N - k) (tb g k) q ∧ (0 : BitVec 128) = sH g.H (g.N - k) (tb g k) q := by
      obtain rfl : q = 0 := by omega
      exact ⟨rfl, rfl, rfl⟩
    have hk' : hi (Tm g m0 192) = lo (twist (hpow g.H 8)) ^^^ hi (twist (hpow g.H 8)) := by rw [show Tm g m0 192 = _ from hKt, hi_kk]
    obtain ⟨a1, a2, a3⟩ := stage_acc g.H (g.N - k) q 8 (tb g k)
      (AesGcmAllFw.rev64 (s.vregs.regs 9#5) ^^^ s.vregs.regs 16#5) (Tm g m0 208)
      (hi (Tm g m0 192)) hc hn hT hk' 0 0 0 hLMH.1 hLMH.2.1 hLMH.2.2
    refine ⟨?_, ?_, ?_⟩
    · rw [Stage1Seg.out_v17, hA.v25]; exact (zx0 _).symm.trans a1
    · rw [Stage1Seg.out_v18, hA.v24, tl_Mhi1]; exact (zx0 _).symm.trans a3
    · rw [Stage1Seg.out_v19, hA.v25]; exact (zx0 _).symm.trans a2
  · intro j h1 h2
    have e : k + (q + 1) + 1 + (j - 2) = k + q + 1 + (j - 1) := by omega
    rw [e]
    have hj := I.ks j (by omega) h2
    obtain rfl | rfl | rfl | rfl | rfl | rfl : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    · rw [Stage1Seg.out_v2]; exact hj
    · rw [Stage1Seg.out_v3]; exact hj
    · rw [Stage1Seg.out_v4]; exact hj
    · rw [Stage1Seg.out_v5]; exact hj
    · rw [Stage1Seg.out_v6]; exact hj
    · rw [Stage1Seg.out_v7]; exact hj
  · intro _
    exact ⟨by rw [Stage1Seg.out_v20]; exact hA.v20, by rw [Stage1Seg.out_v21]; exact hA.v21,
      by rw [Stage1Seg.out_v22]; exact hA.v22, by rw [Stage1Seg.out_v23]; exact hA.v23,
      by rw [Stage1Seg.out_v24]; exact hA.v24, by rw [Stage1Seg.out_v25]; exact hA.v25⟩
  · intro h; omega
  · intro h; omega

/-- **Stage 2** (`more_than_6`): stores tail block `q`, hashes it with `H^7`, computes
the next output block from `v2`. -/
theorem stage2_step {cpu : V2.Cpu} (hP : opensslDebianAesGcmAllLib.Placeable pl) (L : Layout g m0) {ivP : BitVec 64}
    {R : BitVec 5 → BitVec 64} (E : REnv g ivP R) {k q : Nat} {s : State}
    (I : SI pl ex g m0 k q 2 s)  (hcpu : CpuHas kbits cpu := by assumption) : Reach cpu (P pl ex) s (SI pl ex g m0 k (q + 1) 3) := by
  have hq := I.hq
  have hk := I.hk
  have hr := I.hr
  have hb := L.bound
  have e0 := I.x0
  have e2 := I.x2
  have e3 := I.B.x3 E
  refine reachStage2T hP s _ I.B.run I.B.code I.pc I.B.al ?_ ?_ ?_ ?_
  · show Rd s.mem (s.regs.regs 0#5) 16
    intro a len hl
    rw [e0, add_add_ofNat]
    exact (I.mem.mono _ _).1 (canRead_slice L.inR _ _ (by rw [L.xLen]; omega))
  · show Wr s.mem (s.regs.regs 2#5) 16
    intro a len hl
    rw [e2, add_add_ofNat]
    exact (I.mem.mono _ _).2 (L.outW _ _ (by omega))
  · show RdT s.mem (s.regs.regs 3#5)
    intro a len h1 h2
    rw [e3]; exact (I.mem.mono _ _).1 (L.tabR a len h1 h2)
  intro hrun hpc hCL hsp hmono hal
  have M' := memAt_write1 L I.mem (by omega) _ I.v9
  have hm := Stage2Seg.out_mem s
  rw [e2] at hm
  have hA := I.hA (by decide)
  have hT : Tm g m0 176 = twist (hpow g.H 7) := L.tab.p7
  have hKt := L.tab.k78
  refine Reach.done ⟨⟨hrun, hCL, hal, by rw [hsp]; exact I.B.sp, fun r h0 h2 h5 => by
      rw [Stage2_x s r h0 h2 h5]; exact I.B.xo r h0 h2 h5, by rw [Stage2Seg.out_v29]; exact I.B.v29⟩,
    hpc, by omega, by omega, hk, I.hr, ?_, ?_, ?_, ?_, ?_, ?_, by rw [Stage2Seg.out_v30]; exact I.v30, ?_, ?_, ?_,
    by rw [hm]; exact M'⟩
  · rw [Stage2Seg.out_x0, e0, off16]
    exact congrArg (fun n => g.inp + BitVec.ofNat 64 (16 * n)) (by omega)
  · rw [Stage2Seg.out_x2, e2, off16']
    exact congrArg (fun n => g.out + BitVec.ofNat 64 (16 * n)) (by omega)
  · rw [Stage2Seg.out_v9, e2, e0]
    have := I.ks 2 le_rfl (by decide)
    rw [Nat.sub_self, Nat.add_zero] at this
    exact stage_out L M' (by omega) _ _ this I.B.v29
  · rw [Stage2Seg.out_v16, if_neg (by omega)]; rfl
  · intro _
    have hc := si_c I
    have hn : g.N - k - q = 7 := by omega
    have hLMH := I.acc (by decide)
    have hk' : lo (Tm g m0 192) = lo (twist (hpow g.H 7)) ^^^ hi (twist (hpow g.H 7)) := by rw [show Tm g m0 192 = _ from hKt, lo_kk]
    obtain ⟨a1, a2, a3⟩ := stage_acc g.H (g.N - k) q 7 (tb g k)
      (AesGcmAllFw.rev64 (s.vregs.regs 9#5) ^^^ s.vregs.regs 16#5) (Tm g m0 176)
      (lo (Tm g m0 192)) hc hn hT hk' (s.vregs.regs 17#5) (s.vregs.regs 18#5) (s.vregs.regs 19#5) hLMH.1 hLMH.2.1 hLMH.2.2
    refine ⟨?_, ?_, ?_⟩
    · rw [Stage2Seg.out_v17, hA.v23]; exact a1
    · rw [Stage2Seg.out_v18, hA.v24, tl_Mlo]; exact a3
    · rw [Stage2Seg.out_v19, hA.v23]; exact a2
  · intro j h1 h2
    have e : k + (q + 1) + 1 + (j - 3) = k + q + 1 + (j - 2) := by omega
    rw [e]
    have hj := I.ks j (by omega) h2
    obtain rfl | rfl | rfl | rfl | rfl : j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    · rw [Stage2Seg.out_v3]; exact hj
    · rw [Stage2Seg.out_v4]; exact hj
    · rw [Stage2Seg.out_v5]; exact hj
    · rw [Stage2Seg.out_v6]; exact hj
    · rw [Stage2Seg.out_v7]; exact hj
  · intro _
    exact ⟨by rw [Stage2Seg.out_v20]; exact hA.v20, by rw [Stage2Seg.out_v21]; exact hA.v21,
      by rw [Stage2Seg.out_v22]; exact hA.v22, by rw [Stage2Seg.out_v23]; exact hA.v23,
      by rw [Stage2Seg.out_v24]; exact hA.v24, by rw [Stage2Seg.out_v25]; exact hA.v25⟩
  · intro h; omega
  · intro h; omega

/-- **Stage 3** (`more_than_5`): stores tail block `q`, hashes it with `H^6`, computes
the next output block from `v3`. -/
theorem stage3_step {cpu : V2.Cpu} (hP : opensslDebianAesGcmAllLib.Placeable pl) (L : Layout g m0) {ivP : BitVec 64}
    {R : BitVec 5 → BitVec 64} (E : REnv g ivP R) {k q : Nat} {s : State}
    (I : SI pl ex g m0 k q 3 s)  (hcpu : CpuHas kbits cpu := by assumption) : Reach cpu (P pl ex) s (SI pl ex g m0 k (q + 1) 4) := by
  have hq := I.hq
  have hk := I.hk
  have hr := I.hr
  have hb := L.bound
  have e0 := I.x0
  have e2 := I.x2
  have e3 := I.B.x3 E
  refine reachStage3T hP s _ I.B.run I.B.code I.pc I.B.al ?_ ?_ ?_ ?_
  · show Rd s.mem (s.regs.regs 0#5) 16
    intro a len hl
    rw [e0, add_add_ofNat]
    exact (I.mem.mono _ _).1 (canRead_slice L.inR _ _ (by rw [L.xLen]; omega))
  · show Wr s.mem (s.regs.regs 2#5) 16
    intro a len hl
    rw [e2, add_add_ofNat]
    exact (I.mem.mono _ _).2 (L.outW _ _ (by omega))
  · show RdT s.mem (s.regs.regs 3#5)
    intro a len h1 h2
    rw [e3]; exact (I.mem.mono _ _).1 (L.tabR a len h1 h2)
  intro hrun hpc hCL hsp hmono hal
  have M' := memAt_write1 L I.mem (by omega) _ I.v9
  have hm := Stage3Seg.out_mem s
  rw [e2] at hm
  have hA := I.hA (by decide)
  have hT : Tm g m0 160 = twist (hpow g.H 6) := L.tab.p6
  have hKt := L.tab.k56
  refine Reach.done ⟨⟨hrun, hCL, hal, by rw [hsp]; exact I.B.sp, fun r h0 h2 h5 => by
      rw [Stage3_x s r h0 h2 h5]; exact I.B.xo r h0 h2 h5, by rw [Stage3Seg.out_v29]; exact I.B.v29⟩,
    hpc, by omega, by omega, hk, I.hr, ?_, ?_, ?_, ?_, ?_, ?_, by rw [Stage3Seg.out_v30]; exact I.v30, ?_, ?_, ?_,
    by rw [hm]; exact M'⟩
  · rw [Stage3Seg.out_x0, e0, off16]
    exact congrArg (fun n => g.inp + BitVec.ofNat 64 (16 * n)) (by omega)
  · rw [Stage3Seg.out_x2, e2, off16']
    exact congrArg (fun n => g.out + BitVec.ofNat 64 (16 * n)) (by omega)
  · rw [Stage3Seg.out_v9, e2, e0]
    have := I.ks 3 le_rfl (by decide)
    rw [Nat.sub_self, Nat.add_zero] at this
    exact stage_out L M' (by omega) _ _ this I.B.v29
  · rw [Stage3Seg.out_v16, if_neg (by omega)]; rfl
  · intro _
    have hc := si_c I
    have hn : g.N - k - q = 6 := by omega
    have hLMH := I.acc (by decide)
    have hk' : hi (Tm g m0 144) = lo (twist (hpow g.H 6)) ^^^ hi (twist (hpow g.H 6)) := by rw [show Tm g m0 144 = _ from hKt, hi_kk]
    obtain ⟨a1, a2, a3⟩ := stage_acc g.H (g.N - k) q 6 (tb g k)
      (AesGcmAllFw.rev64 (s.vregs.regs 9#5) ^^^ s.vregs.regs 16#5) (Tm g m0 160)
      (hi (Tm g m0 144)) hc hn hT hk' (s.vregs.regs 17#5) (s.vregs.regs 18#5) (s.vregs.regs 19#5) hLMH.1 hLMH.2.1 hLMH.2.2
    refine ⟨?_, ?_, ?_⟩
    · rw [Stage3Seg.out_v17, hA.v22]; exact a1
    · rw [Stage3Seg.out_v18, hA.v21, tl_Mhi]; exact a3
    · rw [Stage3Seg.out_v19, hA.v22]; exact a2
  · intro j h1 h2
    have e : k + (q + 1) + 1 + (j - 4) = k + q + 1 + (j - 3) := by omega
    rw [e]
    have hj := I.ks j (by omega) h2
    obtain rfl | rfl | rfl | rfl : j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    · rw [Stage3Seg.out_v4]; exact hj
    · rw [Stage3Seg.out_v5]; exact hj
    · rw [Stage3Seg.out_v6]; exact hj
    · rw [Stage3Seg.out_v7]; exact hj
  · intro _
    exact ⟨by rw [Stage3Seg.out_v20]; exact hA.v20, by rw [Stage3Seg.out_v21]; exact hA.v21,
      by rw [Stage3Seg.out_v22]; exact hA.v22, by rw [Stage3Seg.out_v23]; exact hA.v23,
      by rw [Stage3Seg.out_v24]; exact hA.v24, by rw [Stage3Seg.out_v25]; exact hA.v25⟩
  · intro h; omega
  · intro h; omega

/-- **Stage 4** (`more_than_4`): stores tail block `q`, hashes it with `H^5`, computes
the next output block from `v4`. -/
theorem stage4_step {cpu : V2.Cpu} (hP : opensslDebianAesGcmAllLib.Placeable pl) (L : Layout g m0) {ivP : BitVec 64}
    {R : BitVec 5 → BitVec 64} (E : REnv g ivP R) {k q : Nat} {s : State}
    (I : SI pl ex g m0 k q 4 s)  (hcpu : CpuHas kbits cpu := by assumption) : Reach cpu (P pl ex) s (SI pl ex g m0 k (q + 1) 5) := by
  have hq := I.hq
  have hk := I.hk
  have hr := I.hr
  have hb := L.bound
  have e0 := I.x0
  have e2 := I.x2
  have e3 := I.B.x3 E
  refine reachStage4T hP s _ I.B.run I.B.code I.pc I.B.al ?_ ?_ ?_ ?_
  · show Rd s.mem (s.regs.regs 0#5) 16
    intro a len hl
    rw [e0, add_add_ofNat]
    exact (I.mem.mono _ _).1 (canRead_slice L.inR _ _ (by rw [L.xLen]; omega))
  · show Wr s.mem (s.regs.regs 2#5) 16
    intro a len hl
    rw [e2, add_add_ofNat]
    exact (I.mem.mono _ _).2 (L.outW _ _ (by omega))
  · show RdT s.mem (s.regs.regs 3#5)
    intro a len h1 h2
    rw [e3]; exact (I.mem.mono _ _).1 (L.tabR a len h1 h2)
  intro hrun hpc hCL hsp hmono hal
  have M' := memAt_write1 L I.mem (by omega) _ I.v9
  have hm := Stage4Seg.out_mem s
  rw [e2] at hm
  have hA := I.hA (by decide)
  have hT : Tm g m0 128 = twist (hpow g.H 5) := L.tab.p5
  have hKt := L.tab.k56
  refine Reach.done ⟨⟨hrun, hCL, hal, by rw [hsp]; exact I.B.sp, fun r h0 h2 h5 => by
      rw [Stage4_x s r h0 h2 h5]; exact I.B.xo r h0 h2 h5, by rw [Stage4Seg.out_v29]; exact I.B.v29⟩,
    hpc, by omega, by omega, hk, I.hr, ?_, ?_, ?_, ?_, ?_, ?_, by rw [Stage4Seg.out_v30]; exact I.v30, ?_, ?_, ?_,
    by rw [hm]; exact M'⟩
  · rw [Stage4Seg.out_x0, e0, off16]
    exact congrArg (fun n => g.inp + BitVec.ofNat 64 (16 * n)) (by omega)
  · rw [Stage4Seg.out_x2, e2, off16']
    exact congrArg (fun n => g.out + BitVec.ofNat 64 (16 * n)) (by omega)
  · rw [Stage4Seg.out_v9, e2, e0]
    have := I.ks 4 le_rfl (by decide)
    rw [Nat.sub_self, Nat.add_zero] at this
    exact stage_out L M' (by omega) _ _ this I.B.v29
  · rw [Stage4Seg.out_v16, if_neg (by omega)]; rfl
  · intro _
    have hc := si_c I
    have hn : g.N - k - q = 5 := by omega
    have hLMH := I.acc (by decide)
    have hk' : lo (Tm g m0 144) = lo (twist (hpow g.H 5)) ^^^ hi (twist (hpow g.H 5)) := by rw [show Tm g m0 144 = _ from hKt, lo_kk]
    obtain ⟨a1, a2, a3⟩ := stage_acc g.H (g.N - k) q 5 (tb g k)
      (AesGcmAllFw.rev64 (s.vregs.regs 9#5) ^^^ s.vregs.regs 16#5) (Tm g m0 128)
      (lo (Tm g m0 144)) hc hn hT hk' (s.vregs.regs 17#5) (s.vregs.regs 18#5) (s.vregs.regs 19#5) hLMH.1 hLMH.2.1 hLMH.2.2
    refine ⟨?_, ?_, ?_⟩
    · rw [Stage4Seg.out_v17, hA.v20]; exact a1
    · rw [Stage4Seg.out_v18, hA.v21, tl_Mlo]; exact a3
    · rw [Stage4Seg.out_v19, hA.v20]; exact a2
  · intro j h1 h2
    have e : k + (q + 1) + 1 + (j - 5) = k + q + 1 + (j - 4) := by omega
    rw [e]
    have hj := I.ks j (by omega) h2
    obtain rfl | rfl | rfl : j = 5 ∨ j = 6 ∨ j = 7 := by omega
    · rw [Stage4Seg.out_v5]; exact hj
    · rw [Stage4Seg.out_v6]; exact hj
    · rw [Stage4Seg.out_v7]; exact hj
  · intro h; omega
  · intro h; omega
  · intro h; omega

end

end AesGcmAllKenc192
end

section
-- module Solutions.AesGcmKencD192.AllKenc192_TlStB
/-! Generated by `gen_tl/stages.py`: the tail stages `SI k q i → SI k (q+1) (i+1)`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace AesGcmAllKenc192

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

/-- **Stage 5** (`more_than_3`): stores tail block `q`, hashes it with `H^4`, computes
the next output block from `v5`. -/
theorem stage5_step {cpu : V2.Cpu} (hP : opensslDebianAesGcmAllLib.Placeable pl) (L : Layout g m0) {ivP : BitVec 64}
    {R : BitVec 5 → BitVec 64} (E : REnv g ivP R) {k q : Nat} {s : State}
    (I : SI pl ex g m0 k q 5 s)  (hcpu : CpuHas kbits cpu := by assumption) : Reach cpu (P pl ex) s (SI pl ex g m0 k (q + 1) 6) := by
  have hq := I.hq
  have hk := I.hk
  have hr := I.hr
  have hb := L.bound
  have e0 := I.x0
  have e2 := I.x2
  have e3 := I.B.x3 E
  refine reachStage5T hP s _ I.B.run I.B.code I.pc I.B.al ?_ ?_ ?_ ?_
  · show Rd s.mem (s.regs.regs 0#5) 16
    intro a len hl
    rw [e0, add_add_ofNat]
    exact (I.mem.mono _ _).1 (canRead_slice L.inR _ _ (by rw [L.xLen]; omega))
  · show Wr s.mem (s.regs.regs 2#5) 16
    intro a len hl
    rw [e2, add_add_ofNat]
    exact (I.mem.mono _ _).2 (L.outW _ _ (by omega))
  · show RdT s.mem (s.regs.regs 3#5)
    intro a len h1 h2
    rw [e3]; exact (I.mem.mono _ _).1 (L.tabR a len h1 h2)
  intro hrun hpc hCL hsp hmono hal
  have M' := memAt_write1 L I.mem (by omega) _ I.v9
  have hm := Stage5Seg.out_mem s
  rw [e2] at hm
  have hT : Tm g m0 112 = twist (hpow g.H 4) := L.tab.p4
  have hKt := L.tab.k34
  refine Reach.done ⟨⟨hrun, hCL, hal, by rw [hsp]; exact I.B.sp, fun r h0 h2 h5 => by
      rw [Stage5_x s r h0 h2 h5]; exact I.B.xo r h0 h2 h5, by rw [Stage5Seg.out_v29]; exact I.B.v29⟩,
    hpc, by omega, by omega, hk, I.hr, ?_, ?_, ?_, ?_, ?_, ?_, by rw [Stage5Seg.out_v30]; exact I.v30, ?_, ?_, ?_,
    by rw [hm]; exact M'⟩
  · rw [Stage5Seg.out_x0, e0, off16]
    exact congrArg (fun n => g.inp + BitVec.ofNat 64 (16 * n)) (by omega)
  · rw [Stage5Seg.out_x2, e2, off16']
    exact congrArg (fun n => g.out + BitVec.ofNat 64 (16 * n)) (by omega)
  · rw [Stage5Seg.out_v9, e2, e0]
    have := I.ks 5 le_rfl (by decide)
    rw [Nat.sub_self, Nat.add_zero] at this
    exact stage_out L M' (by omega) _ _ this I.B.v29
  · rw [Stage5Seg.out_v16, if_neg (by omega)]; rfl
  · intro _
    have hc := si_c I
    have hn : g.N - k - q = 4 := by omega
    have hLMH := I.acc (by decide)
    have hk' : hi (Tm g m0 96) = lo (twist (hpow g.H 4)) ^^^ hi (twist (hpow g.H 4)) := by rw [show Tm g m0 96 = _ from hKt, hi_kk]
    obtain ⟨a1, a2, a3⟩ := stage_acc g.H (g.N - k) q 4 (tb g k)
      (AesGcmAllFw.rev64 (s.vregs.regs 9#5) ^^^ s.vregs.regs 16#5) (Tm g m0 112)
      (hi (Tm g m0 96)) hc hn hT hk' (s.vregs.regs 17#5) (s.vregs.regs 18#5) (s.vregs.regs 19#5) hLMH.1 hLMH.2.1 hLMH.2.2
    refine ⟨?_, ?_, ?_⟩
    · rw [Stage5Seg.out_v17, e2, e3, tab_read L M' (by omega) 112 (by omega) (by omega)]; exact a1
    · rw [Stage5Seg.out_v18, e3, tab_read L I.mem (by omega) 96 (by omega) (by omega), tl_Mhi]; exact a3
    · rw [Stage5Seg.out_v19, e2, e3, tab_read L M' (by omega) 112 (by omega) (by omega)]; exact a2
  · intro j h1 h2
    have e : k + (q + 1) + 1 + (j - 6) = k + q + 1 + (j - 5) := by omega
    rw [e]
    have hj := I.ks j (by omega) h2
    obtain rfl | rfl : j = 6 ∨ j = 7 := by omega
    · rw [Stage5Seg.out_v6]; exact hj
    · rw [Stage5Seg.out_v7]; exact hj
  · intro h; omega
  · intro _; rw [Stage5Seg.out_v24, e3, tab_read L I.mem (by omega) 96 (by omega) (by omega)]
  · intro h; omega

/-- **Stage 6** (`more_than_2`): stores tail block `q`, hashes it with `H^3`, computes
the next output block from `v6`. -/
theorem stage6_step {cpu : V2.Cpu} (hP : opensslDebianAesGcmAllLib.Placeable pl) (L : Layout g m0) {ivP : BitVec 64}
    {R : BitVec 5 → BitVec 64} (E : REnv g ivP R) {k q : Nat} {s : State}
    (I : SI pl ex g m0 k q 6 s)  (hcpu : CpuHas kbits cpu := by assumption) : Reach cpu (P pl ex) s (SI pl ex g m0 k (q + 1) 7) := by
  have hq := I.hq
  have hk := I.hk
  have hr := I.hr
  have hb := L.bound
  have e0 := I.x0
  have e2 := I.x2
  have e3 := I.B.x3 E
  refine reachStage6T hP s _ I.B.run I.B.code I.pc I.B.al ?_ ?_ ?_ ?_
  · show Rd s.mem (s.regs.regs 0#5) 16
    intro a len hl
    rw [e0, add_add_ofNat]
    exact (I.mem.mono _ _).1 (canRead_slice L.inR _ _ (by rw [L.xLen]; omega))
  · show Wr s.mem (s.regs.regs 2#5) 16
    intro a len hl
    rw [e2, add_add_ofNat]
    exact (I.mem.mono _ _).2 (L.outW _ _ (by omega))
  · show RdT s.mem (s.regs.regs 3#5)
    intro a len h1 h2
    rw [e3]; exact (I.mem.mono _ _).1 (L.tabR a len h1 h2)
  intro hrun hpc hCL hsp hmono hal
  have M' := memAt_write1 L I.mem (by omega) _ I.v9
  have hm := Stage6Seg.out_mem s
  rw [e2] at hm
  have hT : Tm g m0 80 = twist (hpow g.H 3) := L.tab.p3
  have hKt := L.tab.k34
  refine Reach.done ⟨⟨hrun, hCL, hal, by rw [hsp]; exact I.B.sp, fun r h0 h2 h5 => by
      rw [Stage6_x s r h0 h2 h5]; exact I.B.xo r h0 h2 h5, by rw [Stage6Seg.out_v29]; exact I.B.v29⟩,
    hpc, by omega, by omega, hk, I.hr, ?_, ?_, ?_, ?_, ?_, ?_, by rw [Stage6Seg.out_v30]; exact I.v30, ?_, ?_, ?_,
    by rw [hm]; exact M'⟩
  · rw [Stage6Seg.out_x0, e0, off16]
    exact congrArg (fun n => g.inp + BitVec.ofNat 64 (16 * n)) (by omega)
  · rw [Stage6Seg.out_x2, e2, off16']
    exact congrArg (fun n => g.out + BitVec.ofNat 64 (16 * n)) (by omega)
  · rw [Stage6Seg.out_v9, e2, e0]
    have := I.ks 6 le_rfl (by decide)
    rw [Nat.sub_self, Nat.add_zero] at this
    exact stage_out L M' (by omega) _ _ this I.B.v29
  · rw [Stage6Seg.out_v16, if_neg (by omega)]; rfl
  · intro _
    have hc := si_c I
    have hn : g.N - k - q = 3 := by omega
    have hLMH := I.acc (by decide)
    have hk' : lo (Tm g m0 96) = lo (twist (hpow g.H 3)) ^^^ hi (twist (hpow g.H 3)) := by rw [show Tm g m0 96 = _ from hKt, lo_kk]
    obtain ⟨a1, a2, a3⟩ := stage_acc g.H (g.N - k) q 3 (tb g k)
      (AesGcmAllFw.rev64 (s.vregs.regs 9#5) ^^^ s.vregs.regs 16#5) (Tm g m0 80)
      (lo (Tm g m0 96)) hc hn hT hk' (s.vregs.regs 17#5) (s.vregs.regs 18#5) (s.vregs.regs 19#5) hLMH.1 hLMH.2.1 hLMH.2.2
    refine ⟨?_, ?_, ?_⟩
    · rw [Stage6Seg.out_v17, e2, e3, tab_read L M' (by omega) 80 (by omega) (by omega)]; exact a1
    · rw [Stage6Seg.out_v18, I.hB rfl, tl_Mlo]; exact a3
    · rw [Stage6Seg.out_v19, e2, e3, tab_read L M' (by omega) 80 (by omega) (by omega)]; exact a2
  · intro j h1 h2
    have e : k + (q + 1) + 1 + (j - 7) = k + q + 1 + (j - 6) := by omega
    rw [e]
    have hj := I.ks j (by omega) h2
    obtain rfl : j = 7 := by omega
    · rw [Stage6Seg.out_v7]; exact hj
  · intro h; omega
  · intro h; omega
  · intro h; omega

end

end AesGcmAllKenc192
end

section
-- module Solutions.AesGcmKencD192.AllKenc192_TlRun
/-! # The tail `+0xbe0 … +0xf24` of the 192-bit encrypt kernel (`tail_run`)

Generated by `gen_tl/run.py`. Path for `r = N - k` tail blocks: `TStart`; `Casc1 … Casc(8-r)`
(each followed by its branch); `Stage(9-r) … Stage7`; `Fin`.

**Port note (192).** Theorem and offset names are those of the 128-bit proof (`+0xbe0` here is
the 192-bit tail start `+0xd6c`, and so on). In this kernel `Fin` loads `H` (`Xi + 32`) before any
store and the reduction constant after the output store but before the counter store, so the
hypotheses `hivT`, `hivC` of `tail_run_fix` are not used (kept for the shape of the 128-bit
statement); `houtR` is still needed (`ld1 {v26}, [x2]` reads the last output block). -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace AesGcmAllKenc192

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

/-- **TStart** (`+0xbe0 … +0xc14`). -/
theorem tstart_step {cpu : V2.Cpu} (hP : opensslDebianAesGcmAllLib.Placeable pl) (Ly : Layout g m0) {ivP : BitVec 64}
    {R : BitVec 5 → BitVec 64} (E : REnv g ivP R) {k : Nat} {s : State}
    (I : TailIn pl ex g m0 k s) (hk : k < g.N)  (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s (fun t => CC pl ex g m0 k 1 t ∧ t.pc = pl.base + BitVec.ofNat 64 43216 ∧
      t.pstate = (AddWithCarry64 (BitVec.ofNat 64 (16 * (g.N - k))) (~~~((0x070#12).zeroExtend 64)) true).2) := by
  have hb := Ly.bound
  have e0 := I.x0
  have e3 : s.regs.regs 3#5 = g.xiP := (I.xother _ (by decide) (by decide)).trans E.r3
  have e4 : s.regs.regs 4#5 = g.inp + BitVec.ofNat 64 (16 * g.N) :=
    (I.xother _ (by decide) (by decide)).trans E.r4
  have e5 : s.regs.regs 4#5 - s.regs.regs 0#5 = BitVec.ofNat 64 (16 * (g.N - k)) := by
    rw [e4, e0, sub_off _ _ _ (by omega) (by omega), Nat.mul_sub]
  have tr : ∀ o d : Nat, 32 ≤ o → o + d + 16 ≤ 224 →
      s.mem.read128 (g.xiP + BitVec.ofNat 64 o + BitVec.ofNat 64 d) = Tm g m0 (o + d) := by
    intro o d h1 h2
    rw [add_add_ofNat]; exact tab_read Ly I.mem (by omega) _ (by omega) h2
  have tr0 : ∀ o : Nat, 32 ≤ o → o + 16 ≤ 224 →
      s.mem.read128 (g.xiP + BitVec.ofNat 64 o) = Tm g m0 o := fun o h1 h2 =>
    tab_read Ly I.mem (by omega) _ h1 h2
  have ks : ∀ j, j < 8 → KS g m0 (s.vregs.regs (BitVec.ofNat 5 j)) (k + j) := fun j hj p hp =>
    I.keystream j hj p hp
  refine reachTStartT hP s _ I.run I.code (by rw [I.pc]; rfl) I.al ?_ ?_ ?_
  · show Rd s.mem (s.regs.regs 0#5) 16
    intro a len hl
    rw [e0, add_add_ofNat]
    exact (I.mem.mono _ _).1 (canRead_slice Ly.inR _ _ (by rw [Ly.xLen]; omega))
  · show RdT s.mem (s.regs.regs 3#5)
    intro a len h1 h2
    rw [e3]; exact (I.mem.mono _ _).1 (Ly.tabR a len h1 h2)
  intro hrun hpc hCL hsp hmono hal
  have k0 := ks 0 (by decide)
  rw [Nat.add_zero] at k0
  refine Reach.done ⟨⟨⟨hrun, hCL, hal, by rw [hsp]; exact I.sp, fun r h0 h2 h5 => by
      rw [TStart_x s r h0 h2 h5]; exact I.xother r h0 h2,
      by rw [TStartSeg.out_v29, BitVec.or_self]; exact I.v26⟩,
    by omega, hk, by rw [TStartSeg.out_x0, e0, off16], by rw [TStartSeg.out_x2]; exact I.x2,
    by rw [TStartSeg.out_x5, e5], ?_, by rw [TStartSeg.out_v16, I.v19], fun h => by omega, ?_,
    by rw [TStartSeg.out_v1]; exact ks 1 (by decide), by rw [TStartSeg.out_v30, I.v30]; rfl,
    by rw [TStartSeg.out_v31]; exact I.v31, ?_, fun h => by omega, fun h => by omega,
    by rw [TStartSeg.out_mem]; exact I.mem⟩, hpc, by rw [TStartSeg.out_flags, e5]⟩
  · rw [TStartSeg.out_v9, BitVec.or_self, e0]
    exact stage_out Ly I.mem hk _ _ k0 I.v26
  · intro j h1 h2
    have e : k + 1 + (j - 1) = k + j := by omega
    rw [e]
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    · rw [TStartSeg.out_v1]; exact ks 1 (by decide)
    · rw [TStartSeg.out_v2]; exact ks 2 (by decide)
    · rw [TStartSeg.out_v3]; exact ks 3 (by decide)
    · rw [TStartSeg.out_v4]; exact ks 4 (by decide)
    · rw [TStartSeg.out_v5]; exact ks 5 (by decide)
    · rw [TStartSeg.out_v6]; exact ks 6 (by decide)
    · rw [TStartSeg.out_v7]; exact ks 7 (by decide)
  · intro _
    exact ⟨by rw [TStartSeg.out_v20, e3, tr0 128 (by omega) (by omega)],
      by rw [TStartSeg.out_v21, e3]; exact tr 128 16 (by omega) (by omega),
      by rw [TStartSeg.out_v22, e3, tr0 160 (by omega) (by omega)],
      by rw [TStartSeg.out_v23, e3, tr 160 16 (by omega) (by omega)],
      by rw [TStartSeg.out_v24, e3]; exact tr0 192 (by omega) (by omega),
      by rw [TStartSeg.out_v25, e3, tr 192 16 (by omega) (by omega)]⟩

theorem run_s6 {cpu : V2.Cpu} (hP : opensslDebianAesGcmAllLib.Placeable pl) (L : Layout g m0) {ivP : BitVec 64}
    {R : BitVec 5 → BitVec 64} (M : MEnv g m0 ivP) (E : REnv g ivP R)
    (hivT : ∀ i j, 32 ≤ i → i < 48 → j < 16 → g.xiP + BitVec.ofNat 64 i ≠ ivP + BitVec.ofNat 64 j)
    (hivC : ∀ i j, i < 8 → j < 16 → g.cP + BitVec.ofNat 64 i ≠ ivP + BitVec.ofNat 64 j)
    (houtR : Rd m0 g.out (16 * g.N))
    {k q : Nat} {s : State} (I : SI pl ex g m0 k q 6 s)  (hcpu : CpuHas kbits cpu := by assumption) : Reach cpu (P pl ex) s (AtEnd pl ex g m0 ivP R) :=
  Reach.trans (stage6_step hP L E I) fun _ I' => run_s7_e192 hP L M E hivT hivC houtR I'

theorem run_s5 {cpu : V2.Cpu} (hP : opensslDebianAesGcmAllLib.Placeable pl) (L : Layout g m0) {ivP : BitVec 64}
    {R : BitVec 5 → BitVec 64} (M : MEnv g m0 ivP) (E : REnv g ivP R)
    (hivT : ∀ i j, 32 ≤ i → i < 48 → j < 16 → g.xiP + BitVec.ofNat 64 i ≠ ivP + BitVec.ofNat 64 j)
    (hivC : ∀ i j, i < 8 → j < 16 → g.cP + BitVec.ofNat 64 i ≠ ivP + BitVec.ofNat 64 j)
    (houtR : Rd m0 g.out (16 * g.N))
    {k q : Nat} {s : State} (I : SI pl ex g m0 k q 5 s)  (hcpu : CpuHas kbits cpu := by assumption) : Reach cpu (P pl ex) s (AtEnd pl ex g m0 ivP R) :=
  Reach.trans (stage5_step hP L E I) fun _ I' => run_s6 hP L M E hivT hivC houtR I'

theorem run_s4 {cpu : V2.Cpu} (hP : opensslDebianAesGcmAllLib.Placeable pl) (L : Layout g m0) {ivP : BitVec 64}
    {R : BitVec 5 → BitVec 64} (M : MEnv g m0 ivP) (E : REnv g ivP R)
    (hivT : ∀ i j, 32 ≤ i → i < 48 → j < 16 → g.xiP + BitVec.ofNat 64 i ≠ ivP + BitVec.ofNat 64 j)
    (hivC : ∀ i j, i < 8 → j < 16 → g.cP + BitVec.ofNat 64 i ≠ ivP + BitVec.ofNat 64 j)
    (houtR : Rd m0 g.out (16 * g.N))
    {k q : Nat} {s : State} (I : SI pl ex g m0 k q 4 s)  (hcpu : CpuHas kbits cpu := by assumption) : Reach cpu (P pl ex) s (AtEnd pl ex g m0 ivP R) :=
  Reach.trans (stage4_step hP L E I) fun _ I' => run_s5 hP L M E hivT hivC houtR I'

theorem run_s3 {cpu : V2.Cpu} (hP : opensslDebianAesGcmAllLib.Placeable pl) (L : Layout g m0) {ivP : BitVec 64}
    {R : BitVec 5 → BitVec 64} (M : MEnv g m0 ivP) (E : REnv g ivP R)
    (hivT : ∀ i j, 32 ≤ i → i < 48 → j < 16 → g.xiP + BitVec.ofNat 64 i ≠ ivP + BitVec.ofNat 64 j)
    (hivC : ∀ i j, i < 8 → j < 16 → g.cP + BitVec.ofNat 64 i ≠ ivP + BitVec.ofNat 64 j)
    (houtR : Rd m0 g.out (16 * g.N))
    {k q : Nat} {s : State} (I : SI pl ex g m0 k q 3 s)  (hcpu : CpuHas kbits cpu := by assumption) : Reach cpu (P pl ex) s (AtEnd pl ex g m0 ivP R) :=
  Reach.trans (stage3_step hP L E I) fun _ I' => run_s4 hP L M E hivT hivC houtR I'

theorem run_s2 {cpu : V2.Cpu} (hP : opensslDebianAesGcmAllLib.Placeable pl) (L : Layout g m0) {ivP : BitVec 64}
    {R : BitVec 5 → BitVec 64} (M : MEnv g m0 ivP) (E : REnv g ivP R)
    (hivT : ∀ i j, 32 ≤ i → i < 48 → j < 16 → g.xiP + BitVec.ofNat 64 i ≠ ivP + BitVec.ofNat 64 j)
    (hivC : ∀ i j, i < 8 → j < 16 → g.cP + BitVec.ofNat 64 i ≠ ivP + BitVec.ofNat 64 j)
    (houtR : Rd m0 g.out (16 * g.N))
    {k q : Nat} {s : State} (I : SI pl ex g m0 k q 2 s)  (hcpu : CpuHas kbits cpu := by assumption) : Reach cpu (P pl ex) s (AtEnd pl ex g m0 ivP R) :=
  Reach.trans (stage2_step hP L E I) fun _ I' => run_s3 hP L M E hivT hivC houtR I'

theorem run_s1 {cpu : V2.Cpu} (hP : opensslDebianAesGcmAllLib.Placeable pl) (L : Layout g m0) {ivP : BitVec 64}
    {R : BitVec 5 → BitVec 64} (M : MEnv g m0 ivP) (E : REnv g ivP R)
    (hivT : ∀ i j, 32 ≤ i → i < 48 → j < 16 → g.xiP + BitVec.ofNat 64 i ≠ ivP + BitVec.ofNat 64 j)
    (hivC : ∀ i j, i < 8 → j < 16 → g.cP + BitVec.ofNat 64 i ≠ ivP + BitVec.ofNat 64 j)
    (houtR : Rd m0 g.out (16 * g.N))
    {k q : Nat} {s : State} (I : SI pl ex g m0 k q 1 s)  (hcpu : CpuHas kbits cpu := by assumption) : Reach cpu (P pl ex) s (AtEnd pl ex g m0 ivP R) :=
  Reach.trans (stage1_step hP L E I) fun _ I' => run_s2 hP L M E hivT hivC houtR I'

theorem from_cc2 {cpu : V2.Cpu} (hP : opensslDebianAesGcmAllLib.Placeable pl) (L : Layout g m0) {ivP : BitVec 64}
    {R : BitVec 5 → BitVec 64} (M : MEnv g m0 ivP) (E : REnv g ivP R)
    (hivT : ∀ i j, 32 ≤ i → i < 48 → j < 16 → g.xiP + BitVec.ofNat 64 i ≠ ivP + BitVec.ofNat 64 j)
    (hivC : ∀ i j, i < 8 → j < 16 → g.cP + BitVec.ofNat 64 i ≠ ivP + BitVec.ofNat 64 j)
    (houtR : Rd m0 g.out (16 * g.N))
    {k : Nat} {s : State} (C : CC pl ex g m0 k 2 s) (hpc : s.pc = pl.base + BitVec.ofNat 64 43268)
    (hr : g.N - k ≤ 6)  (hcpu : CpuHas kbits cpu := by assumption) : Reach cpu (P pl ex) s (AtEnd pl ex g m0 ivP R) := by
  refine Reach.trans (casc2_step hP L E C hpc) fun t h => ?_
  obtain ⟨C', hpc', hf⟩ := h
  refine br_c64 hP t _ C'.B.run C'.B.code hpc' _ _ hf ?_
  have hk := C.hk
  have hb := L.bound
  have e1 : (((0x050#12).zeroExtend 64 : BitVec 64)).toInt = 80 := by decide
  rw [e1, toInt_ofNat_small _ (by omega)]
  split
  · rename_i h
    exact run_s3 hP L M E hivT hivC houtR (si_of_cc (C'.setpc _) (by omega) rfl)
  · rename_i h
    exact from_cc3_e192 hP L M E hivT hivC houtR (C'.setpc _) rfl (by omega)

theorem from_cc1 {cpu : V2.Cpu} (hP : opensslDebianAesGcmAllLib.Placeable pl) (L : Layout g m0) {ivP : BitVec 64}
    {R : BitVec 5 → BitVec 64} (M : MEnv g m0 ivP) (E : REnv g ivP R)
    (hivT : ∀ i j, 32 ≤ i → i < 48 → j < 16 → g.xiP + BitVec.ofNat 64 i ≠ ivP + BitVec.ofNat 64 j)
    (hivC : ∀ i j, i < 8 → j < 16 → g.cP + BitVec.ofNat 64 i ≠ ivP + BitVec.ofNat 64 j)
    (houtR : Rd m0 g.out (16 * g.N))
    {k : Nat} {s : State} (C : CC pl ex g m0 k 1 s) (hpc : s.pc = pl.base + BitVec.ofNat 64 43220)
    (hr : g.N - k ≤ 7)  (hcpu : CpuHas kbits cpu := by assumption) : Reach cpu (P pl ex) s (AtEnd pl ex g m0 ivP R) := by
  refine Reach.trans (casc1_step hP L E C hpc) fun t h => ?_
  obtain ⟨C', hpc', hf⟩ := h
  refine br_c44 hP t _ C'.B.run C'.B.code hpc' _ _ hf ?_
  have hk := C.hk
  have hb := L.bound
  have e1 : (((0x060#12).zeroExtend 64 : BitVec 64)).toInt = 96 := by decide
  rw [e1, toInt_ofNat_small _ (by omega)]
  split
  · rename_i h
    exact run_s2 hP L M E hivT hivC houtR (si_of_cc (C'.setpc _) (by omega) rfl)
  · rename_i h
    exact from_cc2 hP L M E hivT hivC houtR (C'.setpc _) rfl (by omega)

/-- **The tail**, under the three facts missing from the interface (see the module doc). -/
theorem tail_run_fix_e192_oai {cpu : V2.Cpu} (hP : opensslDebianAesGcmAllLib.Placeable pl) (L : Layout g m0) {ivP : BitVec 64}
    {R : BitVec 5 → BitVec 64} (M : MEnv g m0 ivP) (E : REnv g ivP R)
    (hivT : ∀ i j, 32 ≤ i → i < 48 → j < 16 → g.xiP + BitVec.ofNat 64 i ≠ ivP + BitVec.ofNat 64 j)
    (hivC : ∀ i j, i < 8 → j < 16 → g.cP + BitVec.ofNat 64 i ≠ ivP + BitVec.ofNat 64 j)
    (houtR : Rd m0 g.out (16 * g.N))
    {s : State} {k : Nat} (I : TailIn pl ex g m0 k s) (hk1 : k < g.N) (hk2 : g.N ≤ k + 8)  (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s (AtEnd pl ex g m0 ivP R) := by
  refine Reach.trans (tstart_step hP L E I hk1) fun t h => ?_
  obtain ⟨C', hpc', hf⟩ := h
  refine br_c14 hP t _ C'.B.run C'.B.code hpc' _ _ hf ?_
  have hb := L.bound
  have e1 : (((0x070#12).zeroExtend 64 : BitVec 64)).toInt = 112 := by decide
  rw [e1, toInt_ofNat_small _ (by omega)]
  split
  · rename_i h
    exact run_s1 hP L M E hivT hivC houtR (si_of_cc (C'.setpc _) (by omega) rfl)
  · rename_i h
    exact from_cc1 hP L M E hivT hivC houtR (C'.setpc _) rfl (by omega)

end

end AesGcmAllKenc192
end

theorem solution : type_of% @AesGcmAllKenc192.tail_run_fix_e192_oai := @AesGcmAllKenc192.tail_run_fix_e192_oai
