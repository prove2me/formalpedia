-- Prove2me | solution 1 for Poly1305BoringsslV2.initOk_rep
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T11:18:47.335868+00:00
-- url     : https://prove2.me/submissions/0919fd28-8deb-498b-8aa7-b063ae494754

import Mathlib.Tactic.IntervalCases
import Definitions.hex_2d.hex_a3.Def_Poly1305BoringsslV2_Spec
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Definitions.hex_bc.hex_7f.Def_Poly1305Boringssl_Rfc8439
import Definitions.hex_2c.hex_65.Def_Poly1305BoringsslV2_Rep

section
/-! # Instruction fetch for the placed `boringsslPoly1305` text block -/

namespace Poly1305Boringssl.ProofV2

set_option maxRecDepth 100000

open Arm64 Arm64.Obj

/-- The placed program the goal talks about. -/
def prog (pl : Placement) : Program := Poly1305BoringsslV2.boringsslPoly1305Lib.program pl (fun _ => none) (fun _ => none)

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

set_option maxRecDepth 100000 in
theorem code_length : Poly1305BoringsslV2.boringsslPoly1305PlacedCode.length = 1144 := by rfl

theorem patched_length (pl : Placement) : (Poly1305BoringsslV2.boringsslPoly1305Text.patched pl).length = 1144 := by
  unfold CodeBlock.patched
  rw [List.length_flatMap]
  simp only [length_bytesOfWordLE]
  show (List.map (fun _ => 4) (List.range (Poly1305BoringsslV2.boringsslPoly1305PlacedCode.length / 4))).sum = 1144
  rw [code_length]; rfl

theorem hook_none (pl : Placement) (pc : BitVec 64) : (prog pl).externAt? pc = none := by
  simp [prog, Program.externAt?, Program.hookAtOff?, PlacedLib.program, Poly1305BoringsslV2.boringsslPoly1305Lib, Poly1305BoringsslV2.boringsslPoly1305Text]

/-- Byte `k < 4` of the word at aligned offset `off` of the placed code. -/
theorem read8_code {pl : Placement} {m : Memory} (hCL : (prog pl).CodeLoaded m) {off k : Nat}
    (hal : off % 4 = 0) (hlen : off + 4 ≤ 1144) (hk : k < 4) :
    m.read8 (pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) =
      (Poly1305BoringsslV2.boringsslPoly1305Text.patchedWord pl off).extractLsb' (8 * k) 8 ∧
    m.perm (pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) = some Perm.rx := by
  have hl : (prog pl).code.length = 1144 := patched_length pl
  have h := codeLoaded_cell hCL (off + k) (by omega)
  have ha : pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k =
      (prog pl).base + BitVec.ofNat 64 (off + k) := by
    show _ = pl.base + _
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  rw [ha]
  refine ⟨?_, h.2⟩
  rw [h.1]
  have ht := take4_drop_patched (blk := Poly1305BoringsslV2.boringsslPoly1305Text) (pl := pl) hal
    (by rw [show Poly1305BoringsslV2.boringsslPoly1305Text.code = Poly1305BoringsslV2.boringsslPoly1305PlacedCode from rfl, code_length]; exact hlen)
  have e1 : (prog pl).code[off + k]'(by omega) =
      (((Poly1305BoringsslV2.boringsslPoly1305Text.patched pl).drop off).take 4)[k]'(by
        simp [List.length_take, List.length_drop, patched_length]; omega) := by
    simp only [List.getElem_take, List.getElem_drop]; rfl
  rw [e1]
  simp only [ht, bytesOfWordLE, bytesLE, List.getElem_map, List.getElem_range]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]
  have : 8 * k + i < 32 := by omega
  simp [hi, this]; omega

theorem fetch_word {pl : Placement} {m : Memory} (hP : Poly1305BoringsslV2.boringsslPoly1305Lib.Placeable pl)
    (hCL : (prog pl).CodeLoaded m) {off : Nat} (hal : off % 4 = 0) (hlen : off + 4 ≤ 1144) :
    (prog pl).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      decode (Poly1305BoringsslV2.boringsslPoly1305Text.patchedWord pl off) := by
  have hb4 : pl.base.toNat % 4 = 0 := by
    have := hP.text.base_aligned; simpa [Poly1305BoringsslV2.boringsslPoly1305Lib, Poly1305BoringsslV2.boringsslPoly1305Text] using this
  have hnw : pl.base.toNat + 1144 ≤ 2 ^ 64 := by
    have := hP.text.no_wrap
    have hl : Poly1305BoringsslV2.boringsslPoly1305Text.code.length = 1144 := code_length
    rw [show Poly1305BoringsslV2.boringsslPoly1305Lib.text = Poly1305BoringsslV2.boringsslPoly1305Text from rfl, hl] at this
    exact this
  have hpc : (pl.base + BitVec.ofNat 64 off).toNat % 4 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have h1 : off % 2 ^ 64 = off := Nat.mod_eq_of_lt (by omega)
    have h2 : (pl.base.toNat + off) % 2 ^ 64 = pl.base.toNat + off := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2]; omega
  have r0 := read8_code hCL hal hlen (k := 0) (by omega)
  have r1 := read8_code hCL hal hlen (k := 1) (by omega)
  have r2 := read8_code hCL hal hlen (k := 2) (by omega)
  have r3 := read8_code hCL hal hlen (k := 3) (by omega)
  simp only [Program.fetchMem, hook_none, Option.isSome_none, Bool.false_eq_true, if_false, hpc,
    ne_eq, not_true_eq_false]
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

end Poly1305Boringssl.ProofV2
end

section
/-! # Abstract machine states and single-step plumbing

Every state reached by `poly1305_update` is `mkS s0 pc sp m ps r`: the entry state `s0` with
`pc`, `sp`, memory `m`, flags `ps` and the registers `x1..x18` (given by `r k` for `1 ≤ k ≤ 18`)
replaced. `x0`, `x19..x30` and everything else stay those of `s0`. -/

namespace Poly1305Boringssl.ProofV2

open Arm64 Arm64.Obj

/-- Register `k ∈ [1, 18]` is a scratch register of the abstraction. -/
def Ok (i : BitVec 5) : Prop := 1 ≤ i.toNat ∧ i.toNat ≤ 18

instance (i : BitVec 5) : Decidable (Ok i) := inferInstanceAs (Decidable (_ ∧ _))

/-- Update of the scratch register function. -/
def upd (r : Nat → BitVec 64) (k : Nat) (v : BitVec 64) : Nat → BitVec 64 :=
  fun j => if j = k then v else r j

@[simp] theorem upd_same (r : Nat → BitVec 64) (k : Nat) (v : BitVec 64) : upd r k v k = v := by
  simp [upd]

def mkRegs (rf : RegFile) (r : Nat → BitVec 64) : RegFile :=
  ⟨fun i => if 1 ≤ i.toNat ∧ i.toNat ≤ 18 then r i.toNat else rf.regs i⟩

/-- The abstract state. -/
def mkS (s0 : State) (pc sp : BitVec 64) (m : Memory) (ps : PState) (r : Nat → BitVec 64) : State :=
  { s0 with regs := mkRegs s0.regs r, pc := pc, sp := sp, mem := m, pstate := ps }

section lemmas
variable (s0 : State) (pc sp : BitVec 64) (m : Memory) (ps : PState) (r : Nat → BitVec 64)

@[simp] theorem mkS_mem : (mkS s0 pc sp m ps r).mem = m := rfl
@[simp] theorem mkS_pc : (mkS s0 pc sp m ps r).pc = pc := rfl
@[simp] theorem mkS_sp : (mkS s0 pc sp m ps r).sp = sp := rfl
@[simp] theorem mkS_status : (mkS s0 pc sp m ps r).status = s0.status := rfl
@[simp] theorem mkS_pstate : (mkS s0 pc sp m ps r).pstate = ps := rfl
@[simp] theorem mkS_vregs : (mkS s0 pc sp m ps r).vregs = s0.vregs := rfl

theorem rd_gpr (i : BitVec 5) (h : Ok i) : (mkS s0 pc sp m ps r).readReg64 (.gpr i) = r i.toNat := by
  have h31 : (i == 31#5) = false := by
    have : i ≠ 31#5 := by intro e; subst e; simp [Ok] at h
    simpa using this
  simp only [State.readReg64, h31, mkS, RegFile.read, mkRegs]
  simp [Ok] at h; simp [h]

theorem rd_hi (i : BitVec 5) (h : 18 < i.toNat) :
    (mkS s0 pc sp m ps r).readReg64 (.gpr i) = s0.readReg64 (.gpr i) := by
  simp only [State.readReg64, mkS, RegFile.read, mkRegs]
  have : ¬ (1 ≤ i.toNat ∧ i.toNat ≤ 18) := by omega
  simp [this]

theorem rd_x0 : (mkS s0 pc sp m ps r).readReg64 (.gpr 0#5) = s0.readReg64 (.gpr 0#5) := rfl
@[simp] theorem rd_xzr : (mkS s0 pc sp m ps r).readReg64 .xzr = 0#64 := rfl
@[simp] theorem rd_sp : (mkS s0 pc sp m ps r).readReg64 .sp = sp := rfl

theorem wr_gpr (i : BitVec 5) (h : Ok i) (v : BitVec 64) :
    (mkS s0 pc sp m ps r).writeReg64 (.gpr i) v = mkS s0 pc sp m ps (upd r i.toNat v) := by
  have h31 : (i == 31#5) = false := by
    have : i ≠ 31#5 := by intro e; subst e; simp [Ok] at h
    simpa using this
  simp only [mkS, State.writeReg64, h31, mkRegs, RegFile.write]
  simp only [Bool.false_eq_true, if_false]
  congr 2; funext j
  by_cases hj : j = i
  · subst hj; simp [Ok] at h; simp [h, upd]
  · have : j.toNat ≠ i.toNat := fun e => hj (BitVec.eq_of_toNat_eq e)
    simp [hj, upd, this]

@[simp] theorem wr_xzr (v : BitVec 64) : (mkS s0 pc sp m ps r).writeReg64 .xzr v = mkS s0 pc sp m ps r := rfl
@[simp] theorem wr_sp (v : BitVec 64) : (mkS s0 pc sp m ps r).writeReg64 .sp v = mkS s0 pc v m ps r := rfl
@[simp] theorem mkS_advancePC : (mkS s0 pc sp m ps r).advancePC = mkS s0 (pc + 4#64) sp m ps r := rfl
@[simp] theorem mkS_setPC (q : BitVec 64) : (mkS s0 pc sp m ps r).setPC q = mkS s0 q sp m ps r := rfl
@[simp] theorem mkS_setPState (q : PState) : (mkS s0 pc sp m ps r).setPState q = mkS s0 pc sp m q r := rfl
@[simp] theorem mkS_setMem (q : Memory) : (mkS s0 pc sp m ps r).setMem q = mkS s0 pc sp q ps r := rfl

end lemmas

/-! ## Steps utilities -/

theorem step_mkS {pl : Placement} {s0 : State} {pc sp : BitVec 64} {m : Memory} {ps : PState}
    {r : Nat → BitVec 64} {inst : Instr} (hrun : s0.status = .Running)
    (hf : (prog pl).fetchMem m pc = some inst) {s' : State}
    (he : execInstWithSvc (evalSvc Syscall.standard) inst (mkS s0 pc sp m ps r) = s') :
    Step (prog pl) (mkS s0 pc sp m ps r) s' := by
  have := Step.exec (prog := prog pl) (s := mkS s0 pc sp m ps r) hrun hf
  rw [Program.evalInst] at this
  rwa [show (prog pl).svc = Syscall.standard from rfl, he] at this

end Poly1305Boringssl.ProofV2
end

section
/-! # Memory: byte writes, the written region, and the memory invariant `MemOk`

The routine writes only the accumulator bytes `[x0 + 36, x0 + 56)` and its stack frame
`[sp0 - 16, sp0)` (the region `W`). `MemOk s0 m`: every cell outside `W` is that of `s0.mem`, and
every byte of `W` is mapped read-write (not lazy-free, anonymity unchanged), as in `s0.mem`. -/

namespace Poly1305Boringssl.ProofV2

open Arm64 Arm64.Obj

section write8
variable (m : Memory) (a b : BitVec 64) (v : BitVec 8)

theorem read8_write8 : (m.write8 a v).read8 b = if b = a then v else m.read8 b := by
  by_cases h : b = a <;> simp [Memory.write8, Memory.read8, h]

theorem cells_write8_ne (h : b ≠ a) : (m.write8 a v).cells b = m.cells b := by
  simp [Memory.write8, h]

theorem perm_write8 : (m.write8 a v).perm b = m.perm b := by
  by_cases h : b = a
  · subst h
    rcases hc : m.cells b with _ | ⟨_ | p, x⟩ <;>
      simp [Memory.write8, Memory.perm, Memory.rawPerm, hc, Perm.rwx]
  · simp [Memory.perm, cells_write8_ne m a b v h]

theorem lazy_write8 : (m.write8 a v).isLazyFree b = if b = a then false else m.isLazyFree b := by
  by_cases h : b = a
  · subst h
    rcases hc : m.cells b with _ | ⟨_ | p, x⟩ <;>
      simp [Memory.write8, Memory.isLazyFree, Memory.rawPerm, hc, Perm.rwx]
  · simp [Memory.isLazyFree, cells_write8_ne m a b v h, h]

theorem anon_write8 : (m.write8 a v).isAnon b = m.isAnon b := by
  by_cases h : b = a
  · subst h
    rcases hc : m.cells b with _ | ⟨_ | p, x⟩ <;>
      simp [Memory.write8, Memory.isAnon, Memory.rawPerm, hc, Perm.rwx]
  · simp [Memory.isAnon, cells_write8_ne m a b v h]

end write8

/-- The state address `x0` of the entry state. -/
abbrev X0 (s0 : State) : BitVec 64 := s0.readReg64 (.gpr 0#5)

/-! ## Permission checks over ranges -/

theorem allPerm_of {m : Memory} {p : Option Perm → Bool} :
    ∀ (n : Nat) (a : BitVec 64), (∀ k < n, p (m.perm (a + BitVec.ofNat 64 k)) = true) →
      m.allPerm p a n = true
  | 0, _, _ => rfl
  | n + 1, a, h => by
    simp only [Memory.allPerm, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by omega), allPerm_of n _ fun k hk => ?_⟩
    have := h (k + 1) (by omega)
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 k] at *

theorem allNoLazy_of {m : Memory} :
    ∀ (n : Nat) (a : BitVec 64), (∀ k < n, m.isLazyFree (a + BitVec.ofNat 64 k) = false) →
      m.allNoLazyFree a n = true
  | 0, _, _ => rfl
  | n + 1, a, h => by
    simp only [Memory.allNoLazyFree, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (by omega), allNoLazy_of n _ fun k hk => ?_⟩
    have := h (k + 1) (by omega)
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 k] at *

/-! ## Code stays loaded -/

theorem codeLoaded_of {p : Program} {m0 m : Memory} (h : p.CodeLoaded m0)
    (hc : ∀ a, m0.perm a = some Perm.rx → m.cells a = m0.cells a) : p.CodeLoaded m := by
  unfold Program.CodeLoaded at h ⊢
  refine ⟨h.1, h.2.1, fun i hi => ?_⟩
  obtain ⟨e1, e2, e3⟩ := h.2.2 i hi
  have hcl := hc _ e2
  simp only [Memory.read8, Memory.perm, Memory.isLazyFree, hcl] at e1 e2 e3 ⊢
  exact ⟨e1, e2, e3⟩

end Poly1305Boringssl.ProofV2
end

section
/-! # The instruction at each address of `poly1305_update` (block offsets 0x16c..0x340)

Generated from `decode (wordAt off)`; each lemma is `rfl` after `fetch_word` and
`patchedWord_plain` (no relocation lies inside the block). -/

namespace Poly1305Boringssl.ProofV2

open Arm64 Arm64.Obj

set_option maxRecDepth 100000

theorem patchedWord_plain (pl : Placement) {off : Nat}
    (h : Poly1305BoringsslV2.boringsslPoly1305Text.relocAt? off = none) :
    Poly1305BoringsslV2.boringsslPoly1305Text.patchedWord pl off = Poly1305BoringsslV2.boringsslPoly1305Text.wordAt off := by
  simp [CodeBlock.patchedWord, h]

section
variable {pl : Placement} {s0 : State} {m : Memory}

end

end Poly1305Boringssl.ProofV2
end

section
/-! # One reachability lemma per instruction shape

`Reach pl Q s`: from `s` the placed program reaches a state satisfying `Q`. Each `r_*` lemma
reduces `Reach` at an abstract state to `Reach` at its successor. Register indices are generic
(`Ok` side conditions are discharged by `decide`). -/

namespace Poly1305Boringssl.ProofV2

open Arm64 Arm64.Obj

def Reach (pl : Placement) (Q : State → Prop) (s : State) : Prop :=
  ∃ sf, Steps (prog pl) s sf ∧ Q sf

theorem reach_step {pl : Placement} {Q : State → Prop} {s s' : State} (h : Step (prog pl) s s')
    (h' : Reach pl Q s') : Reach pl Q s := by
  obtain ⟨sf, h1, h2⟩ := h'
  exact ⟨sf, Steps.step h h1, h2⟩

theorem reach_done {pl : Placement} {Q : State → Prop} {s : State} (h : Q s) : Reach pl Q s :=
  ⟨s, Steps.refl _, h⟩

theorem pc_add (b : BitVec 64) (x y : Nat) :
    b + BitVec.ofNat 64 x + BitVec.ofNat 64 y = b + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

section
variable (svc : State → State) (s : State)
theorem ex_addSubShift (w : RegWidth) (op : AddSubOp) (rd rn rm : Reg) (sh : ShiftType) (a : Nat) :
    execInstWithSvc svc (.addSubShift w op rd rn rm sh a) s = execAddSubShift w op rd rn rm sh a s := rfl
theorem ex_logicalImm (w : RegWidth) (op : LogicalOp) (rd rn : Reg) (mask : BitVec 64) :
    execInstWithSvc svc (.logicalImm w op rd rn mask) s = execLogicalImm w op rd rn mask s := rfl
theorem ex_bitfield (w : RegWidth) (op : BitfieldOp) (rd rn : Reg) (a b : Nat) :
    execInstWithSvc svc (.bitfield w op rd rn a b) s = execBitfield w op rd rn a b s := rfl
theorem ex_str (sz : MemWidth) (rt : Reg) (a : AddrMode) :
    execInstWithSvc svc (.str sz rt a) s = execStr sz rt a s := rfl
theorem ex_ldp (w : RegWidth) (sg : Bool) (r1 r2 : Reg) (a : AddrMode) :
    execInstWithSvc svc (.ldp w sg r1 r2 a) s = execLdp w sg r1 r2 a s := rfl
theorem ex_stp (w : RegWidth) (r1 r2 : Reg) (a : AddrMode) :
    execInstWithSvc svc (.stp w r1 r2 a) s = execStp w r1 r2 a s := rfl
end

theorem mkS_upd_congr {s0 : State} {pc sp : BitVec 64} {m : Memory} {ps : PState}
    {r : Nat → BitVec 64} {k : Nat} {v v' : BitVec 64} (h : v.toNat = v'.toNat) :
    mkS s0 pc sp m ps (upd r k v) = mkS s0 pc sp m ps (upd r k v') := by
  rw [BitVec.eq_of_toNat_eq h]

variable {pl : Placement} {Q : State → Prop} {s0 : State} {pc sp : BitVec 64} {m : Memory}
  {ps : PState} {r : Nat → BitVec 64}

/-! ## Arithmetic and logic -/

/-- `and wd, wn, #0x3ffffff`. -/
theorem r_andMask {d n : BitVec 5} (hrun : s0.status = .Running)
    (hf : (prog pl).fetchMem m pc = some (.logicalImm .W32 .AND (.gpr d) (.gpr n) 0x03ffffff03ffffff#64))
    (hd : Ok d := by decide) (hn : Ok n := by decide)
    (h : Reach pl Q (mkS s0 (pc + 4#64) sp m ps
      (upd r d.toNat (BitVec.ofNat 64 ((r n.toNat).toNat % 2 ^ 26))))) :
    Reach pl Q (mkS s0 pc sp m ps r) := by
  refine reach_step (step_mkS hrun hf ?_) h
  rw [ex_logicalImm]
  simp [State.readReg, rd_gpr _ _ _ _ _ _ _ hn, evalLogical, State.writeReg,
    State.readReg32, wr_gpr _ _ _ _ _ _ _ hd]
  refine mkS_upd_congr ?_
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
  have hl := (r n.toNat).isLt
  rw [show (67108863 : Nat) % 2 ^ 64 = 2 ^ 26 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- `add wd, wn, wm, <shift>` (32-bit): the shifted operand value is `f (wm)`. -/
theorem r_add32 {d n k : BitVec 5} {sh : ShiftType} {a : Nat} (hrun : s0.status = .Running)
    (hf : (prog pl).fetchMem m pc = some (.addSubShift .W32 .ADD (.gpr d) (.gpr n) (.gpr k) sh a))
    (hd : Ok d := by decide) (hn : Ok n := by decide) (hk : Ok k := by decide)
    (h : Reach pl Q (mkS s0 (pc + 4#64) sp m ps
      (upd r d.toNat (BitVec.ofNat 64 (((r n.toNat).toNat % 2 ^ 32 +
        (shift32 ((r k.toNat).setWidth 32) sh a).toNat) % 2 ^ 32))))) :
    Reach pl Q (mkS s0 pc sp m ps r) := by
  refine reach_step (step_mkS hrun hf ?_) h
  rw [ex_addSubShift]
  simp only [execAddSubShift, State.readReg, rd_gpr _ _ _ _ _ _ _ hn, rd_gpr _ _ _ _ _ _ _ hk,
    evalAddSub, State.writeReg, State.readReg32, shiftVal]
  simp only [wr_gpr _ _ _ _ _ _ _ hd, mkS_advancePC, Bool.false_eq_true, if_false]
  congr 2
  apply BitVec.eq_of_toNat_eq
  simp [AddWithCarry32, BitVec.toNat_setWidth, BitVec.toNat_add]
  omega

/-! ## Branches -/

end Poly1305Boringssl.ProofV2
end

section
/-! # Reachability lemmas for the loads and stores of `poly1305_update` -/

namespace Poly1305Boringssl.ProofV2

open Arm64 Arm64.Obj

variable {pl : Placement} {Q : State → Prop} {s0 : State} {pc sp : BitVec 64} {m : Memory}
  {ps : PState} {r : Nat → BitVec 64}

theorem setWidth_read32 (x : BitVec 32) :
    ((x.setWidth 64).setWidth 32).setWidth 64 = (x.setWidth 64 : BitVec 64) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]

/-- `ldp wt1, wt2, [xb, #off]`. -/
theorem r_ldp32 {t1 t2 b : BitVec 5} {off a : BitVec 64} (hrun : s0.status = .Running)
    (hf : (prog pl).fetchMem m pc = some (.ldp .W32 false (.gpr t1) (.gpr t2) (.Offset (.gpr b) off)))
    (ha : (mkS s0 pc sp m ps r).readReg64 (.gpr b) + off = a)
    (hr1 : m.canRead a 4 = true) (hr2 : m.canRead (a + 4#64) 4 = true)
    (h1 : Ok t1 := by decide) (h2 : Ok t2 := by decide)
    (h : Reach pl Q (mkS s0 (pc + 4#64) sp m ps
      (upd (upd r t1.toNat ((m.read32 a).setWidth 64)) t2.toNat ((m.read32 (a + 4#64)).setWidth 64)))) :
    Reach pl Q (mkS s0 pc sp m ps r) := by
  refine reach_step (step_mkS hrun hf ?_) h
  rw [ex_ldp]
  simp only [execLdp, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, Bool.not_true,
    Bool.false_eq_true, if_false, evalAddrMode, mkS_mem, ha, hr1, hr2, Bool.and_self, Bool.not_true,
    MemWidth.bytes, Memory.readSized, State.writeReg, wr_gpr _ _ _ _ _ _ _ h1,
    wr_gpr _ _ _ _ _ _ _ h2, mkS_advancePC, setWidth_read32]

/-- `stp wt1, wt2, [xb, #off]`. -/
theorem r_stp32 {t1 t2 b : BitVec 5} {off a : BitVec 64} (hrun : s0.status = .Running)
    (hf : (prog pl).fetchMem m pc = some (.stp .W32 (.gpr t1) (.gpr t2) (.Offset (.gpr b) off)))
    (ha : (mkS s0 pc sp m ps r).readReg64 (.gpr b) + off = a)
    (hw1 : m.canWrite a 4 = true) (hw2 : m.canWrite (a + 4#64) 4 = true)
    (h1 : Ok t1 := by decide) (h2 : Ok t2 := by decide)
    (h : Reach pl Q (mkS s0 (pc + 4#64) sp
      ((m.write32 a ((r t1.toNat).setWidth 32)).write32 (a + 4#64) ((r t2.toNat).setWidth 32)) ps r)) :
    Reach pl Q (mkS s0 pc sp m ps r) := by
  refine reach_step (step_mkS hrun hf ?_) h
  rw [ex_stp]
  simp only [execStp, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, Bool.not_true,
    Bool.false_eq_true, if_false, evalAddrMode, mkS_mem, ha, hw1, hw2, Bool.and_self,
    MemWidth.bytes, Memory.writeSized, rd_gpr _ _ _ _ _ _ _ h1, rd_gpr _ _ _ _ _ _ _ h2,
    mkS_setMem, mkS_advancePC]

end Poly1305Boringssl.ProofV2
end

section
/-! # Addresses of the state words, region membership, word reads over writes -/

namespace Poly1305Boringssl.ProofV2

open Arm64 Arm64.Obj

theorem add_ofNat_inj (a : BitVec 64) {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    a + BitVec.ofNat 64 x = a + BitVec.ofNat 64 y ↔ x = y := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp [BitVec.toNat_add] at this; omega
  · rintro rfl; rfl

theorem inRegion_off (a : BitVec 64) (c n x : Nat) (h1 : c ≤ x) (h2 : x < c + n) (hx : x < 2 ^ 64) :
    InRegion (a + BitVec.ofNat 64 c) n (a + BitVec.ofNat 64 x) := by
  unfold InRegion
  have : a + BitVec.ofNat 64 x - (a + BitVec.ofNat 64 c) = BitVec.ofNat 64 (x - c) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_sub, BitVec.toNat_add]
    omega
  rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega

/-! ## Words over writes -/

theorem write32_eq (m : Memory) (a : BitVec 64) (v : BitVec 32) :
    m.write32 a v = ((((m.write8 (a + BitVec.ofNat 64 0) (v.extractLsb' 0 8)).write8
      (a + BitVec.ofNat 64 1) (v.extractLsb' 8 8)).write8 (a + BitVec.ofNat 64 2) (v.extractLsb' 16 8)).write8
      (a + BitVec.ofNat 64 3) (v.extractLsb' 24 8)) := rfl

theorem read32_eq (m : Memory) (a : BitVec 64) :
    m.read32 a = m.read8 (a + BitVec.ofNat 64 3) ++ m.read8 (a + BitVec.ofNat 64 2) ++
      m.read8 (a + BitVec.ofNat 64 1) ++ m.read8 (a + BitVec.ofNat 64 0) := rfl

theorem concat_bytes32 (v : BitVec 32) :
    v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

end Poly1305Boringssl.ProofV2
end

section
/-! # Bytes, words and RFC 8439's block loop

`read32` as a sum of bytes, `leBytesToNum` as a positional sum, and the recursion of `accumulate`. -/

namespace Poly1305Boringssl.ProofV2

open Arm64 Arm64.Obj

theorem append_toNat {n k : Nat} (x : BitVec n) (y : BitVec k) :
    (x ++ y).toNat = 2 ^ k * x.toNat + y.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]
  rw [Nat.mul_comm]

/-- A word as a sum of its little-endian bytes. -/
theorem read32_toNat (m : Memory) (a : BitVec 64) :
    (m.read32 a).toNat = (m.read8 (a + BitVec.ofNat 64 0)).toNat +
      256 * (m.read8 (a + BitVec.ofNat 64 1)).toNat + 65536 * (m.read8 (a + BitVec.ofNat 64 2)).toNat +
      16777216 * (m.read8 (a + BitVec.ofNat 64 3)).toNat := by
  rw [read32_eq]
  simp only [append_toNat]
  omega

/-! ## RFC 8439's loop -/

end Poly1305Boringssl.ProofV2
end

section
/-! # Loads and stores of the state words, with their memory side conditions discharged -/

namespace Poly1305Boringssl.ProofV2

open Arm64 Arm64.Obj

variable {pl : Placement} {Q : State → Prop} {s0 : State} {pc sp : BitVec 64} {m : Memory}
  {ps : PState} {r : Nat → BitVec 64}

/-- Normalizing `pc` after a step. -/
theorem nx {pl : Placement} {Q : State → Prop} {s0 : State} {sp : BitVec 64} {m : Memory}
    {ps : PState} {r : Nat → BitVec 64} (b : BitVec 64) (x y : Nat) (hxy : x + 4 = y := by decide)
    (h : Reach pl Q (mkS s0 (b + BitVec.ofNat 64 y) sp m ps r)) :
    Reach pl Q (mkS s0 (b + BitVec.ofNat 64 x + 4#64) sp m ps r) := by
  rw [pc_add, hxy]; exact h

theorem toNat_eq_of {v : BitVec 64} {E : Nat} (h : v = BitVec.ofNat 64 E) : v.toNat = E % 2 ^ 64 := by
  subst h; simp

/-- Name the value just written to a register (keeps terms linear in size). -/
theorem reach_gen {pl : Placement} {Q : State → Prop} {s0 : State} {pc sp : BitVec 64} {m : Memory}
    {ps : PState} {r : Nat → BitVec 64} {k : Nat} {v : BitVec 64}
    (h : ∀ w, w = v → Reach pl Q (mkS s0 pc sp m ps (upd r k w))) :
    Reach pl Q (mkS s0 pc sp m ps (upd r k v)) := h v rfl

end Poly1305Boringssl.ProofV2
end

section
/-! # The arithmetic core, independent of the machine

`a0..a4`: the limbs of `h + block` (26-bit radix, unreduced); `r0..r4`, `s_i = 5 r_i`: the key.
The code computes the five column sums `dd_i`, carries them (`tt_i`), and folds the top carry
back times 5 (`oh_i` are the new limbs). -/

namespace Poly1305Boringssl.ProofV2

section
variable (a0 a1 a2 a3 a4 r0 r1 r2 r3 r4 s1 s2 s3 s4 : Nat)

end

end Poly1305Boringssl.ProofV2
end

section
/-! # The multiply-and-reduce segment (block offsets 0x6c..0x12c)

Entered with the unreduced limbs `a_i` of `h + block` in `x8..x12`; leaves the new limbs in
`x8..x12` and stored in the state, with the flags of `cmp x2, #15`. Both the full-block path and
the partial-block path jump here. -/

namespace Poly1305Boringssl.ProofV2

open Arm64 Arm64.Obj

end Poly1305Boringssl.ProofV2
end

section
/-! # The full-block body (block offsets 0x18..0x68) and the loop step

Loads a 16-byte block from `x1`, splits it into 26-bit limbs (plus `2^24` for the appended
`0x01` byte), adds them to the accumulator limbs in `x8..x12`, then runs `mulSeg`. -/

namespace Poly1305Boringssl.ProofV2

open Arm64 Arm64.Obj

end Poly1305Boringssl.ProofV2
end

section
/-! # The partial final block (block offsets 0x134..0x1c8)

Copies the `n < 16` remaining message bytes to the stack frame, appends `0x01`, zero-fills to 16
bytes, splits the buffer into limbs and jumps back into `mulSeg`. -/

namespace Poly1305Boringssl.ProofV2

open Arm64 Arm64.Obj

section
variable {pl : Placement} {Q : State → Prop} {s0 : State}

end

end Poly1305Boringssl.ProofV2
end

section
/-! # Control flow of `poly1305_update`: epilogue, tail dispatch, block loop, entry -/

namespace Poly1305Boringssl.ProofV2

open Arm64 Arm64.Obj

section
variable {pl : Placement} {s0 : State} {T : Nat}

end

section
variable {pl : Placement} {s0 : State} {T : Nat}

end

section
variable {pl : Placement} {s0 : State} {T : Nat}

end

section
variable {pl : Placement} {s0 : State} {T : Nat}

end

/-- The entry registers as a scratch-register function. -/
def r0 (s0 : State) : Nat → BitVec 64 := fun k => s0.regs.regs (BitVec.ofNat 5 k)

theorem mkS_self (s0 : State) : mkS s0 s0.pc s0.sp s0.mem s0.pstate (r0 s0) = s0 := by
  have hr : mkRegs s0.regs (r0 s0) = s0.regs := by
    cases hs : s0.regs with
    | mk f =>
      simp only [mkRegs, r0, hs]
      congr 1; funext i
      split <;> simp
  simp only [mkS, hr]

theorem r0_eq (s0 : State) (k : Nat) (h : k < 31 := by decide) :
    r0 s0 k = s0.readReg64 (.gpr (BitVec.ofNat 5 k)) := by
  simp only [r0, State.readReg64, RegFile.read]
  have : (BitVec.ofNat 5 k == 31#5) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]; intro e
    have := congrArg BitVec.toNat e; simp at this; omega
  simp [this]

theorem reach_of_eq {pl : Placement} {Q : State → Prop} {s s' : State} (e : s' = s)
    (h : Reach pl Q s') : Reach pl Q s := e ▸ h

section
variable {pl : Placement} {s0 : State}

end

end Poly1305Boringssl.ProofV2
end

section
/-! # Separation-logic glue: heap cells of the precondition, and `modHeap` for the postcondition

`modHeap h m` is `h` with every read-write byte replaced by the byte of memory `m`. If `h` matched
the entry memory and `m` differs only on read-write bytes of `h` (the region `W`), then
`modHeap h m` matches `m`, and it satisfies the postcondition's assertions. -/

namespace Poly1305Boringssl.ProofV2

open Arm64 Arm64.Obj

def modCell (m : Memory) (a : BitVec 64) : Option HeapCell → Option HeapCell
  | some (.rw _) => some (.rw (m.read8 a))
  | c => c

def modHeap (h : Heap) (m : Memory) : Heap :=
  { h with phys := fun a => modCell m a (h.phys a) }

theorem modCell_none (m : Memory) (a : BitVec 64) : modCell m a none = none := rfl

theorem modHeap_union (h1 h2 : Heap) (m : Memory) :
    modHeap (h1.union h2) m = (modHeap h1 m).union (modHeap h2 m) := by
  apply Heap.ext
  · funext a
    simp only [modHeap, Heap.union]
    rcases h1.phys a with _ | c <;> simp [modCell_none]
    rcases c <;> simp [modCell]
  all_goals rfl

theorem modHeap_disjoint {h1 h2 : Heap} (hd : h1.Disjoint h2) (m : Memory) :
    (modHeap h1 m).Disjoint (modHeap h2 m) := by
  refine ⟨fun a => ?_, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2⟩
  rcases hd.1 a with e | e | ⟨b, e1, e2⟩
  · exact Or.inl (by simp [modHeap, e, modCell_none])
  · exact Or.inr (Or.inl (by simp [modHeap, e, modCell_none]))
  · exact Or.inr (Or.inr ⟨b, by simp [modHeap, e1, modCell], by simp [modHeap, e2, modCell]⟩)

theorem modHeap_empty (m : Memory) : modHeap Heap.empty m = Heap.empty := by
  apply Heap.ext <;> rfl

theorem empty_union (h : Heap) : Heap.empty.union h = h := by
  apply Heap.ext
  · funext a; simp [Heap.union, Heap.empty]
  · funext g k; simp [Heap.union, Heap.empty]
  · funext g k; simp [Heap.union, Heap.empty]
  · funext a; simp [Heap.union, Heap.empty]

/-! ## Cells -/

theorem cell_union_left {h1 h2 : Heap} {a : BitVec 64} {c : HeapCell} (h : h1.phys a = some c) :
    (h1.union h2).phys a = some c := by
  simp [Heap.union, h]

theorem cell_union_right_rw {h1 h2 : Heap} (hd : h1.Disjoint h2) {a : BitVec 64} {b : BitVec 8}
    (h : h2.phys a = some (.rw b)) : (h1.union h2).phys a = some (.rw b) := by
  rcases hd.1 a with h0 | h0 | ⟨b', e1, e2⟩
  · simp [Heap.union, h0, h]
  · rw [h] at h0; cases h0
  · rw [h] at e2; cases e2

theorem cell_union_right_ro {h1 h2 : Heap} (hd : h1.Disjoint h2) {a : BitVec 64} {b : BitVec 8}
    (h : h2.phys a = some (.ro b)) : (h1.union h2).phys a = some (.ro b) := by
  rcases hd.1 a with h0 | h0 | ⟨b', e1, e2⟩
  · simp [Heap.union, h0, h]
  · rw [h] at h0; cases h0
  · rw [h] at e2; cases e2; simp [Heap.union, e1]

theorem bytes_rw : ∀ (bs : List (BitVec 8)) (a : BitVec 64) (h : Heap),
    (pointsToBytes a bs).holds h → ∀ i (hi : i < bs.length),
      h.phys (a + BitVec.ofNat 64 i) = some (.rw bs[i])
  | [], _, _, _, i, hi => by simp at hi
  | b :: bs, a, h, hs, i, hi => by
    obtain ⟨h1, h2, hd, rfl, p1, p2⟩ := hs
    cases i with
    | zero =>
      simp only [pointsTo8] at p1; subst p1
      exact cell_union_left (by simp [Heap.singleton])
    | succ i =>
      have := bytes_rw bs (a + 1#64) h2 p2 i (by simp at hi; omega)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm] at this
      exact cell_union_right_rw hd (by simpa using this)

theorem bytes_ro : ∀ (bs : List (BitVec 8)) (a : BitVec 64) (h : Heap),
    (pointsToBytesRO a bs).holds h → ∀ i (hi : i < bs.length),
      h.phys (a + BitVec.ofNat 64 i) = some (.ro bs[i])
  | [], _, _, _, i, hi => by simp at hi
  | b :: bs, a, h, hs, i, hi => by
    obtain ⟨h1, h2, hd, rfl, p1, p2⟩ := hs
    cases i with
    | zero =>
      simp only [pointsTo8RO] at p1; subst p1
      exact cell_union_left (by simp [Heap.singletonRO])
    | succ i =>
      have := bytes_ro bs (a + 1#64) h2 p2 i (by simp at hi; omega)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm] at this
      exact cell_union_right_ro hd (by simpa using this)

/-- Read-only bytes have no read-write cells: `modHeap` leaves them alone. -/
theorem modHeap_ro : ∀ (bs : List (BitVec 8)) (a : BitVec 64) (h : Heap) (m : Memory),
    (pointsToBytesRO a bs).holds h → modHeap h m = h
  | [], _, h, m, hs => by
    simp only [pointsToBytesRO, emp] at hs; subst hs; exact modHeap_empty m
  | b :: bs, a, h, m, hs => by
    obtain ⟨h1, h2, hd, rfl, p1, p2⟩ := hs
    rw [modHeap_union, modHeap_ro bs _ h2 m p2]
    simp only [pointsTo8RO] at p1; subst p1
    congr 1
    apply Heap.ext
    · funext x; simp only [modHeap, Heap.singletonRO]; split <;> rfl
    all_goals rfl

/-- `modHeap` of owned bytes: owned bytes holding what `m` holds there. -/
theorem modHeap_bytes : ∀ (bs : List (BitVec 8)) (a : BitVec 64) (h : Heap) (m : Memory),
    (pointsToBytes a bs).holds h →
      (pointsToBytes a ((List.range bs.length).map fun j => m.read8 (a + BitVec.ofNat 64 j))).holds
        (modHeap h m)
  | [], _, h, m, hs => by
    simp only [pointsToBytes, emp] at hs; subst hs
    simp only [List.length_nil, List.range_zero, List.map_nil, modHeap_empty]; rfl
  | b :: bs, a, h, m, hs => by
    obtain ⟨h1, h2, hd, rfl, p1, p2⟩ := hs
    rw [modHeap_union]
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    refine ⟨_, _, modHeap_disjoint hd m, rfl, ?_, ?_⟩
    · simp only [pointsTo8] at p1 ⊢; subst p1
      apply Heap.ext
      · funext x; simp only [modHeap, Heap.singleton]
        split <;> rename_i e
        · subst e; simp [modCell]
        · rfl
      all_goals rfl
    · have := modHeap_bytes bs (a + 1#64) h2 m p2
      convert this using 3
      funext j
      simp only [Function.comp]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm]

end Poly1305Boringssl.ProofV2
end

section
/-! # `poly1305_update` meets its contract: `Poly1305Boringssl.ProofV2.goal` -/

namespace Poly1305Boringssl.ProofV2

open Arm64 Arm64.Obj

/-! ## Byte lists and words -/

theorem u32At_eq (L : List (BitVec 8)) (off : Nat) (h : off + 4 ≤ L.length) :
    u32At L off = L[off].toNat + 256 * L[off + 1].toNat + 65536 * L[off + 2].toNat +
      16777216 * L[off + 3].toNat := by
  unfold u32At
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
    List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
  simp only [List.take_succ_cons, List.take_zero, leBytesToNum, List.foldr_cons, List.foldr_nil,
    Nat.add_assoc, Nat.reduceAdd]
  omega

theorem u32At_take (L : List (BitVec 8)) (n off : Nat) (h : off + 4 ≤ n) :
    u32At (L.take n) off = u32At L off := by
  unfold u32At
  rw [List.drop_take, List.take_take, show min 4 (n - off) = 4 by omega]

/-- A word of memory whose bytes are those of `L` at `off`. -/
theorem word_eq {m : Memory} {A : BitVec 64} {L : List (BitVec 8)} {off : Nat} (hl : off + 4 ≤ L.length)
    (h : ∀ k (hk : k < 4), m.read8 (A + BitVec.ofNat 64 (off + k)) = L[off + k]'(by omega)) :
    (m.read32 (A + BitVec.ofNat 64 off)).toNat = u32At L off := by
  rw [read32_toNat, u32At_eq L off hl]
  simp only [pc_add]
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]
  rfl

theorem inRegion_eq {b a : BitVec 64} {n : Nat} (h : InRegion b n a) :
    a = b + BitVec.ofNat 64 (a - b).toNat ∧ (a - b).toNat < n := by
  refine ⟨?_, h⟩
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

theorem inRegion_add (b : BitVec 64) (n j : Nat) (hj : j < n) (hn : n < 2 ^ 64) :
    InRegion b n (b + BitVec.ofNat 64 j) := by
  have := inRegion_off b 0 n j (by omega) (by omega) (by omega)
  simpa using this

end Poly1305Boringssl.ProofV2

namespace Poly1305BoringsslV2

end Poly1305BoringsslV2

end

section
/-! # `CRYPTO_poly1305_init`: memory invariant over a written region `W`, writes, fetch

`MemOkW W m0 m`: every cell outside `W` is that of `m0`; every byte of `W` is mapped read-write
(not lazy, anonymity unchanged), as in `m0`. For init, `W` is the 96-byte aligned struct. -/

namespace Poly1305BoringsslV2.GoalInit

open Arm64 Arm64.Obj Poly1305Boringssl Poly1305Boringssl.ProofV2

set_option maxRecDepth 100000

def MemOkW (W : BitVec 64 → Prop) (m0 m : Memory) : Prop :=
  (∀ a, ¬ W a → m.cells a = m0.cells a) ∧
  (∀ a, W a → m.perm a = some Perm.rw ∧ m.isLazyFree a = false ∧
    m.isAnon a = m0.isAnon a ∧ m0.perm a = some Perm.rw)

section
variable {W : BitVec 64 → Prop} {m0 m : Memory}

theorem memOkW_write8 (hm : MemOkW W m0 m) {a : BitVec 64} (ha : W a) (v : BitVec 8) :
    MemOkW W m0 (m.write8 a v) := by
  refine ⟨fun b hb => ?_, fun b hb => ?_⟩
  · have : b ≠ a := fun e => hb (e ▸ ha)
    rw [cells_write8_ne _ _ _ _ this]; exact hm.1 b hb
  · obtain ⟨h1, h2, h3, h4⟩ := hm.2 b hb
    refine ⟨by rw [perm_write8]; exact h1, ?_, by rw [anon_write8]; exact h3, h4⟩
    rw [lazy_write8]; split <;> simp_all

theorem read8_notW (hm : MemOkW W m0 m) {a : BitVec 64} (ha : ¬ W a) : m.read8 a = m0.read8 a := by
  simp [Memory.read8, hm.1 a ha]

theorem perm_notW (hm : MemOkW W m0 m) {a : BitVec 64} (ha : ¬ W a) : m.perm a = m0.perm a := by
  simp [Memory.perm, hm.1 a ha]

theorem lazy_notW (hm : MemOkW W m0 m) {a : BitVec 64} (ha : ¬ W a) :
    m.isLazyFree a = m0.isLazyFree a := by
  simp [Memory.isLazyFree, hm.1 a ha]

theorem canWrite_W (hm : MemOkW W m0 m) {a : BitVec 64} {n : Nat}
    (h : ∀ k < n, W (a + BitVec.ofNat 64 k)) : m.canWrite a n = true :=
  allPerm_of n a fun k hk => by rw [(hm.2 _ (h k hk)).1]; rfl

theorem canRead_notWW (hm : MemOkW W m0 m) {a : BitVec 64} {n : Nat}
    (h : ∀ k < n, ¬ W (a + BitVec.ofNat 64 k) ∧ (m0.perm (a + BitVec.ofNat 64 k)).r = true ∧
      m0.isLazyFree (a + BitVec.ofNat 64 k) = false) : m.canRead a n = true := by
  simp only [Memory.canRead, Bool.and_eq_true]
  exact ⟨allPerm_of n a fun k hk => by rw [perm_notW hm (h k hk).1]; exact (h k hk).2.1,
    allNoLazy_of n a fun k hk => by rw [lazy_notW hm (h k hk).1]; exact (h k hk).2.2⟩

theorem memOkW_codeLoaded {p : Program} (hc : p.CodeLoaded m0) (hm : MemOkW W m0 m) :
    p.CodeLoaded m :=
  codeLoaded_of hc fun a ha => hm.1 a fun hw => by
    have := (hm.2 a hw).2.2.2; rw [ha] at this; cases this

theorem memOkW_refl (h : ∀ a, W a → m0.perm a = some Perm.rw ∧ m0.isLazyFree a = false) :
    MemOkW W m0 m0 :=
  ⟨fun _ _ => rfl, fun a w => ⟨(h a w).1, (h a w).2, rfl, (h a w).1⟩⟩

end

/-! ## The struct region and writes into it -/

/-- The written region: the 96 bytes of the aligned struct at `B`. -/
def WI (B : BitVec 64) (a : BitVec 64) : Prop := InRegion B 96 a

theorem WI_off (B : BitVec 64) (x : Nat) (h : x < 96) : WI B (B + BitVec.ofNat 64 x) :=
  inRegion_add B 96 x h (by decide)

theorem write64_eq (m : Memory) (a : BitVec 64) (v : BitVec 64) :
    m.write64 a v = (((((((m.write8 (a + BitVec.ofNat 64 0) (v.extractLsb' 0 8)).write8
      (a + BitVec.ofNat 64 1) (v.extractLsb' 8 8)).write8 (a + BitVec.ofNat 64 2) (v.extractLsb' 16 8)).write8
      (a + BitVec.ofNat 64 3) (v.extractLsb' 24 8)).write8 (a + BitVec.ofNat 64 4) (v.extractLsb' 32 8)).write8
      (a + BitVec.ofNat 64 5) (v.extractLsb' 40 8)).write8 (a + BitVec.ofNat 64 6) (v.extractLsb' 48 8)).write8
      (a + BitVec.ofNat 64 7) (v.extractLsb' 56 8) := rfl

theorem write128_eq (m : Memory) (a : BitVec 64) (v : BitVec 128) :
    m.write128 a v = (m.write64 a (v.extractLsb' 0 64)).write64 (a + BitVec.ofNat 64 8) (v.extractLsb' 64 64) := rfl

section
variable {B : BitVec 64} {m0 m : Memory}

theorem memOk_write32 (hm : MemOkW (WI B) m0 m) (c : Nat) (hc : c + 4 ≤ 96) (v : BitVec 32) :
    MemOkW (WI B) m0 (m.write32 (B + BitVec.ofNat 64 c) v) := by
  rw [write32_eq]
  refine memOkW_write8 (memOkW_write8 (memOkW_write8 (memOkW_write8 hm ?_ _) ?_ _) ?_ _) ?_ _ <;>
    (rw [pc_add]; exact WI_off B _ (by omega))

theorem memOk_write64 (hm : MemOkW (WI B) m0 m) (c : Nat) (hc : c + 8 ≤ 96) (v : BitVec 64) :
    MemOkW (WI B) m0 (m.write64 (B + BitVec.ofNat 64 c) v) := by
  rw [write64_eq]
  refine memOkW_write8 (memOkW_write8 (memOkW_write8 (memOkW_write8 (memOkW_write8 (memOkW_write8
    (memOkW_write8 (memOkW_write8 hm ?_ _) ?_ _) ?_ _) ?_ _) ?_ _) ?_ _) ?_ _) ?_ _ <;>
    (rw [pc_add]; exact WI_off B _ (by omega))

theorem memOk_write128 (hm : MemOkW (WI B) m0 m) (c : Nat) (hc : c + 16 ≤ 96) (v : BitVec 128) :
    MemOkW (WI B) m0 (m.write128 (B + BitVec.ofNat 64 c) v) := by
  rw [write128_eq, pc_add]
  exact memOk_write64 (memOk_write64 hm c (by omega) _) (c + 8) (by omega) _

theorem canWrite_WI (hm : MemOkW (WI B) m0 m) (c n : Nat) (hc : c + n ≤ 96) :
    m.canWrite (B + BitVec.ofNat 64 c) n = true :=
  canWrite_W hm fun k hk => by rw [pc_add]; exact WI_off B _ (by omega)

end

/-! ## Bytes read over writes, at offsets from a common base -/

theorem read8_write8_off (m : Memory) (A : BitVec 64) (c j : Nat) (v : BitVec 8)
    (hc : c < 2 ^ 64) (hj : j < 2 ^ 64) :
    (m.write8 (A + BitVec.ofNat 64 c) v).read8 (A + BitVec.ofNat 64 j) =
      if j = c then v else m.read8 (A + BitVec.ofNat 64 j) := by
  rw [read8_write8]
  by_cases h : j = c
  · subst h; simp
  · rw [if_neg (by rw [add_ofNat_inj A hj hc]; exact h), if_neg h]

theorem read8_write32_off (m : Memory) (A : BitVec 64) (c j : Nat) (v : BitVec 32)
    (hc : c + 4 < 2 ^ 64) (hj : j < 2 ^ 64) :
    (m.write32 (A + BitVec.ofNat 64 c) v).read8 (A + BitVec.ofNat 64 j) =
      if c ≤ j ∧ j < c + 4 then v.extractLsb' (8 * (j - c)) 8 else m.read8 (A + BitVec.ofNat 64 j) := by
  rw [write32_eq]
  simp only [pc_add]
  rw [read8_write8_off _ _ _ _ _ (by omega) hj, read8_write8_off _ _ _ _ _ (by omega) hj,
    read8_write8_off _ _ _ _ _ (by omega) hj, read8_write8_off _ _ _ _ _ (by omega) hj]
  by_cases h0 : j = c + 3
  · subst h0; simp
  by_cases h1 : j = c + 2
  · subst h1; simp
  by_cases h2 : j = c + 1
  · subst h2; simp
  by_cases h3 : j = c + 0
  · subst h3; simp
  rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg (by omega)]

theorem read8_write64_off (m : Memory) (A : BitVec 64) (c j : Nat) (v : BitVec 64)
    (hc : c + 8 < 2 ^ 64) (hj : j < 2 ^ 64) :
    (m.write64 (A + BitVec.ofNat 64 c) v).read8 (A + BitVec.ofNat 64 j) =
      if c ≤ j ∧ j < c + 8 then v.extractLsb' (8 * (j - c)) 8 else m.read8 (A + BitVec.ofNat 64 j) := by
  rw [write64_eq]
  simp only [pc_add]
  rw [read8_write8_off _ _ _ _ _ (by omega) hj, read8_write8_off _ _ _ _ _ (by omega) hj,
    read8_write8_off _ _ _ _ _ (by omega) hj, read8_write8_off _ _ _ _ _ (by omega) hj,
    read8_write8_off _ _ _ _ _ (by omega) hj, read8_write8_off _ _ _ _ _ (by omega) hj,
    read8_write8_off _ _ _ _ _ (by omega) hj, read8_write8_off _ _ _ _ _ (by omega) hj]
  by_cases h7 : j = c + 7
  · subst h7; simp
  by_cases h6 : j = c + 6
  · subst h6; simp
  by_cases h5 : j = c + 5
  · subst h5; simp
  by_cases h4 : j = c + 4
  · subst h4; simp
  by_cases h0 : j = c + 3
  · subst h0; simp
  by_cases h1 : j = c + 2
  · subst h1; simp
  by_cases h2 : j = c + 1
  · subst h2; simp
  by_cases h3 : j = c + 0
  · subst h3; simp
  rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7,
    if_neg (by omega)]

theorem extract_extract (v : BitVec 128) (i : Nat) (hi : i < 8) (o : Nat) (ho : o = 0 ∨ o = 64) :
    (v.extractLsb' o 64).extractLsb' (8 * i) 8 = v.extractLsb' (o + 8 * i) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_extractLsb']
  have : 8 * i + k < 64 := by omega
  simp [this, hk, Nat.add_assoc]

theorem read8_write128_off (m : Memory) (A : BitVec 64) (c j : Nat) (v : BitVec 128)
    (hc : c + 16 < 2 ^ 64) (hj : j < 2 ^ 64) :
    (m.write128 (A + BitVec.ofNat 64 c) v).read8 (A + BitVec.ofNat 64 j) =
      if c ≤ j ∧ j < c + 16 then v.extractLsb' (8 * (j - c)) 8 else m.read8 (A + BitVec.ofNat 64 j) := by
  rw [write128_eq, pc_add, read8_write64_off _ _ _ _ _ (by omega) hj,
    read8_write64_off _ _ _ _ _ (by omega) hj]
  by_cases h1 : c + 8 ≤ j ∧ j < c + 8 + 8
  · rw [if_pos h1, if_pos (by omega), extract_extract _ _ (by omega) _ (by omega)]
    congr 1; omega
  · rw [if_neg h1]
    by_cases h2 : c ≤ j ∧ j < c + 8
    · rw [if_pos h2, if_pos (by omega), extract_extract _ _ (by omega) _ (by omega)]
      congr 1; omega
    · rw [if_neg h2, if_neg (by omega)]

/-- Bytes of a 128-bit read. -/
theorem read128_byte (m : Memory) (a : BitVec 64) (i : Nat) (hi : i < 16) :
    (m.read128 a).extractLsb' (8 * i) 8 = m.read8 (a + BitVec.ofNat 64 i) := by
  have e : ∀ k : Nat, k < 8 → a + 8#64 + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (8 + k) := by
    intro k _; rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, pc_add]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [Memory.read128, Memory.read64, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  interval_cases i <;> interval_cases k <;> simp [e, BitVec.getLsbD_append]

end Poly1305BoringsslV2.GoalInit
end

section
/-! # `CRYPTO_poly1305_init`: the instruction at each offset (0..0x74), and step lemmas for its
instruction shapes not covered by M1's `Steps`/`StepsMem` -/

namespace Poly1305BoringsslV2.GoalInit

open Arm64 Arm64.Obj Poly1305Boringssl Poly1305Boringssl.ProofV2

set_option maxRecDepth 100000

section
variable {pl : Placement} {m : Memory} (hP : Poly1305BoringsslV2.boringsslPoly1305Lib.Placeable pl)
  (hCL : (prog pl).CodeLoaded m)
include hP hCL

theorem g_0 : (prog pl).fetchMem m (pl.base + 0#64) = some (Arm64.Instr.ldp (Arm64.RegWidth.W32) false (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x09#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x01#5) 0x0000000000000000#64)) := by
  rw [fetch_word hP hCL (by decide) (by decide), patchedWord_plain pl (by rfl)]; rfl

theorem g_4 : (prog pl).fetchMem m (pl.base + 4#64) = some (Arm64.Instr.ldp (Arm64.RegWidth.W32) false (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x01#5) 0x0000000000000008#64)) := by
  rw [fetch_word hP hCL (by decide) (by decide), patchedWord_plain pl (by rfl)]; rfl

theorem g_8 : (prog pl).fetchMem m (pl.base + 8#64) = some (Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x00#5) (Arm64.ShiftType.LSL) 0) := by
  rw [fetch_word hP hCL (by decide) (by decide), patchedWord_plain pl (by rfl)]; rfl

theorem g_c : (prog pl).fetchMem m (pl.base + 12#64) = some (Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x08#5) 26) := by
  rw [fetch_word hP hCL (by decide) (by decide), patchedWord_plain pl (by rfl)]; rfl

theorem g_10 : (prog pl).fetchMem m (pl.base + 16#64) = some (Arm64.Instr.logicalImm (Arm64.RegWidth.W64) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) 0x000000000000003f#64) := by
  rw [fetch_word hP hCL (by decide) (by decide), patchedWord_plain pl (by rfl)]; rfl

theorem g_14 : (prog pl).fetchMem m (pl.base + 20#64) = some (Arm64.Instr.logicalImm (Arm64.RegWidth.W32) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) 0x03ffffff03ffffff#64) := by
  rw [fetch_word hP hCL (by decide) (by decide), patchedWord_plain pl (by rfl)]; rfl

theorem g_18 : (prog pl).fetchMem m (pl.base + 24#64) = some (Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x09#5) 20) := by
  rw [fetch_word hP hCL (by decide) (by decide), patchedWord_plain pl (by rfl)]; rfl

theorem g_1c : (prog pl).fetchMem m (pl.base + 28#64) = some (Arm64.Instr.extr (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0b#5) 14) := by
  rw [fetch_word hP hCL (by decide) (by decide), patchedWord_plain pl (by rfl)]; rfl

theorem g_20 : (prog pl).fetchMem m (pl.base + 32#64) = some (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.ShiftType.LSL) 0) := by
  rw [fetch_word hP hCL (by decide) (by decide), patchedWord_plain pl (by rfl)]; rfl

theorem g_24 : (prog pl).fetchMem m (pl.base + 36#64) = some (Arm64.Instr.logicalImm (Arm64.RegWidth.W32) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0d#5) 0x03ffffff03ffffff#64) := by
  rw [fetch_word hP hCL (by decide) (by decide), patchedWord_plain pl (by rfl)]; rfl

theorem g_28 : (prog pl).fetchMem m (pl.base + 40#64) = some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x0a#5) 0x0000000000000028#64)) := by
  rw [fetch_word hP hCL (by decide) (by decide), patchedWord_plain pl (by rfl)]; rfl

theorem g_2c : (prog pl).fetchMem m (pl.base + 44#64) = some (Arm64.Instr.logicalImm (Arm64.RegWidth.W32) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0d#5) 0xffffff03ffffff03#64) := by
  rw [fetch_word hP hCL (by decide) (by decide), patchedWord_plain pl (by rfl)]; rfl

theorem g_30 : (prog pl).fetchMem m (pl.base + 48#64) = some (Arm64.Instr.logicalImm (Arm64.RegWidth.W32) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) 0x03ffffff03ffffff#64) := by
  rw [fetch_word hP hCL (by decide) (by decide), patchedWord_plain pl (by rfl)]; rfl

theorem g_34 : (prog pl).fetchMem m (pl.base + 52#64) = some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x0a#5) 0x0000000000000048#64)) := by
  rw [fetch_word hP hCL (by decide) (by decide), patchedWord_plain pl (by rfl)]; rfl

theorem g_38 : (prog pl).fetchMem m (pl.base + 56#64) = some (Arm64.Instr.stp (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x0a#5) 0x0000000000000000#64)) := by
  rw [fetch_word hP hCL (by decide) (by decide), patchedWord_plain pl (by rfl)]; rfl

theorem g_3c : (prog pl).fetchMem m (pl.base + 60#64) = some (Arm64.Instr.logicalImm (Arm64.RegWidth.W32) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x0b#5) 0x03ffffff03ffffff#64) := by
  rw [fetch_word hP hCL (by decide) (by decide), patchedWord_plain pl (by rfl)]; rfl

theorem g_40 : (prog pl).fetchMem m (pl.base + 64#64) = some (Arm64.Instr.logicalImm (Arm64.RegWidth.W32) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) 0xffffc0ffffffc0ff#64) := by
  rw [fetch_word hP hCL (by decide) (by decide), patchedWord_plain pl (by rfl)]; rfl

theorem g_44 : (prog pl).fetchMem m (pl.base + 68#64) = some (Arm64.Instr.logicalImm (Arm64.RegWidth.W32) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) 0xfff03ffffff03fff#64) := by
  rw [fetch_word hP hCL (by decide) (by decide), patchedWord_plain pl (by rfl)]; rfl

theorem g_48 : (prog pl).fetchMem m (pl.base + 72#64) = some (Arm64.Instr.bitfield (Arm64.RegWidth.W32) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0c#5) 8 27) := by
  rw [fetch_word hP hCL (by decide) (by decide), patchedWord_plain pl (by rfl)]; rfl

theorem g_4c : (prog pl).fetchMem m (pl.base + 76#64) = some (Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 2) := by
  rw [fetch_word hP hCL (by decide) (by decide), patchedWord_plain pl (by rfl)]; rfl

theorem g_50 : (prog pl).fetchMem m (pl.base + 80#64) = some (Arm64.Instr.stp (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x08#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x0a#5) 0x0000000000000008#64)) := by
  rw [fetch_word hP hCL (by decide) (by decide), patchedWord_plain pl (by rfl)]; rfl

theorem g_54 : (prog pl).fetchMem m (pl.base + 84#64) = some (Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 2) := by
  rw [fetch_word hP hCL (by decide) (by decide), patchedWord_plain pl (by rfl)]; rfl

theorem g_58 : (prog pl).fetchMem m (pl.base + 88#64) = some (Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) (Arm64.ShiftType.LSL) 2) := by
  rw [fetch_word hP hCL (by decide) (by decide), patchedWord_plain pl (by rfl)]; rfl

theorem g_5c : (prog pl).fetchMem m (pl.base + 92#64) = some (Arm64.Instr.stp (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x0a#5) 0x0000000000000010#64)) := by
  rw [fetch_word hP hCL (by decide) (by decide), patchedWord_plain pl (by rfl)]; rfl

theorem g_60 : (prog pl).fetchMem m (pl.base + 96#64) = some (Arm64.Instr.stp (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x08#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x0a#5) 0x0000000000000018#64)) := by
  rw [fetch_word hP hCL (by decide) (by decide), patchedWord_plain pl (by rfl)]; rfl

theorem g_64 : (prog pl).fetchMem m (pl.base + 100#64) = some (Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.ShiftType.LSL) 2) := by
  rw [fetch_word hP hCL (by decide) (by decide), patchedWord_plain pl (by rfl)]; rfl

theorem g_68 : (prog pl).fetchMem m (pl.base + 104#64) = some (Arm64.Instr.stp (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x0a#5) 0x0000000000000020#64)) := by
  rw [fetch_word hP hCL (by decide) (by decide), patchedWord_plain pl (by rfl)]; rfl

theorem g_6c : (prog pl).fetchMem m (pl.base + 108#64) = some (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x00#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x01#5) 0x0000000000000010#64)) := by
  rw [fetch_word hP hCL (by decide) (by decide), patchedWord_plain pl (by rfl)]; rfl

theorem g_70 : (prog pl).fetchMem m (pl.base + 112#64) = some (Arm64.Instr.strSimd (Arm64.SimdMemSize.Q128) 0x00#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x0a#5) 0x0000000000000050#64)) := by
  rw [fetch_word hP hCL (by decide) (by decide), patchedWord_plain pl (by rfl)]; rfl

theorem g_74 : (prog pl).fetchMem m (pl.base + 116#64) = some (Arm64.Instr.ret (Arm64.Reg.gpr 0x1e#5)) := by
  rw [fetch_word hP hCL (by decide) (by decide), patchedWord_plain pl (by rfl)]; rfl
end

variable {pl : Placement} {Q : State → Prop} {s0 : State} {pc sp : BitVec 64} {m : Memory}
  {ps : PState} {r : Nat → BitVec 64}

/-- `neg wd, w0`. -/
theorem r_neg32x0 {d : BitVec 5} (hrun : s0.status = .Running)
    (hf : (prog pl).fetchMem m pc = some (.addSubShift .W32 .SUB (.gpr d) .xzr (.gpr 0#5) .LSL 0))
    (hd : Ok d := by decide)
    (h : Reach pl Q (mkS s0 (pc + 4#64) sp m ps
      (upd r d.toNat (BitVec.ofNat 64 ((2 ^ 32 - (X0 s0).toNat % 2 ^ 32) % 2 ^ 32))))) :
    Reach pl Q (mkS s0 pc sp m ps r) := by
  refine reach_step (step_mkS hrun hf ?_) h
  rw [ex_addSubShift]
  simp only [execAddSubShift, State.readReg, rd_x0, rd_xzr, evalAddSub, State.writeReg,
    State.readReg32, shiftVal]
  simp only [wr_gpr _ _ _ _ _ _ _ hd, mkS_advancePC, Bool.false_eq_true, if_false]
  congr 2
  apply BitVec.eq_of_toNat_eq
  simp [AddWithCarry32, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_not, shift32, X0]
  omega

/-- `and xd, xn, #0x3f`. -/
theorem r_and3f {d n : BitVec 5} (hrun : s0.status = .Running)
    (hf : (prog pl).fetchMem m pc = some (.logicalImm .W64 .AND (.gpr d) (.gpr n) 0x000000000000003f#64))
    (hd : Ok d := by decide) (hn : Ok n := by decide)
    (h : Reach pl Q (mkS s0 (pc + 4#64) sp m ps (upd r d.toNat (BitVec.ofNat 64 ((r n.toNat).toNat % 64))))) :
    Reach pl Q (mkS s0 pc sp m ps r) := by
  refine reach_step (step_mkS hrun hf ?_) h
  rw [ex_logicalImm]
  simp [State.readReg, rd_gpr _ _ _ _ _ _ _ hn, evalLogical, State.writeReg, wr_gpr _ _ _ _ _ _ _ hd]
  refine mkS_upd_congr ?_
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show (63 : Nat) % 2 ^ 64 = 2 ^ 6 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  have := (r n.toNat).isLt
  omega

/-- `add xd, x0, xk`. -/
theorem r_addX0 {d k : BitVec 5} (hrun : s0.status = .Running)
    (hf : (prog pl).fetchMem m pc = some (.addSubShift .W64 .ADD (.gpr d) (.gpr 0#5) (.gpr k) .LSL 0))
    (hd : Ok d := by decide) (hk : Ok k := by decide)
    (h : Reach pl Q (mkS s0 (pc + 4#64) sp m ps (upd r d.toNat (X0 s0 + r k.toNat)))) :
    Reach pl Q (mkS s0 pc sp m ps r) := by
  refine reach_step (step_mkS hrun hf ?_) h
  rw [ex_addSubShift]
  simp only [execAddSubShift, State.readReg, rd_x0, rd_gpr _ _ _ _ _ _ _ hk, evalAddSub,
    State.writeReg, shiftVal, shift64]
  simp only [wr_gpr _ _ _ _ _ _ _ hd, mkS_advancePC, Bool.false_eq_true, if_false]
  congr 2
  apply BitVec.eq_of_toNat_eq
  simp [AddWithCarry64, BitVec.toNat_add, X0]
  omega

/-- `extr wd, wn, wk, #lsb`. -/
theorem r_extr32 {d n k : BitVec 5} {lsb : Nat} (hrun : s0.status = .Running)
    (hf : (prog pl).fetchMem m pc = some (.extr .W32 (.gpr d) (.gpr n) (.gpr k) lsb))
    (hl : 0 < lsb ∧ lsb < 32 := by decide)
    (hd : Ok d := by decide) (hn : Ok n := by decide) (hk : Ok k := by decide)
    (h : Reach pl Q (mkS s0 (pc + 4#64) sp m ps (upd r d.toNat
      (BitVec.ofNat 64 (((r k.toNat).toNat % 2 ^ 32 / 2 ^ lsb +
        (r n.toNat).toNat % 2 ^ 32 * 2 ^ (32 - lsb)) % 2 ^ 32))))) :
    Reach pl Q (mkS s0 pc sp m ps r) := by
  refine reach_step (step_mkS hrun hf ?_) h
  simp only [execInstWithSvc, State.readReg32, rd_gpr _ _ _ _ _ _ _ hn, rd_gpr _ _ _ _ _ _ _ hk,
    State.writeReg, wr_gpr _ _ _ _ _ _ _ hd, mkS_advancePC]
  refine mkS_upd_congr ?_
  have e : lsb % 32 = lsb := Nat.mod_eq_of_lt hl.2
  simp only [e, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_append,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  -- (hi * 2^32 ||| lo) = hi * 2^32 + lo
  have hlo := Nat.mod_lt (r k.toNat).toNat (show 0 < 2 ^ 32 by decide)
  have hhi := Nat.mod_lt (r n.toNat).toNat (show 0 < 2 ^ 32 by decide)
  generalize (r k.toNat).toNat % 2 ^ 32 = lo at *
  generalize (r n.toNat).toNat % 2 ^ 32 = hi at *
  have hor : hi * 2 ^ 32 ||| lo = hi * 2 ^ 32 + lo := by
    rw [← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hlo, Nat.shiftLeft_eq]
  rw [hor]
  have hp : 2 ^ 32 = 2 ^ lsb * 2 ^ (32 - lsb) := by rw [← Nat.pow_add]; congr 1; omega
  have h1 : (hi * 2 ^ 32 + lo) / 2 ^ lsb = hi * 2 ^ (32 - lsb) + lo / 2 ^ lsb := by
    rw [hp, ← Nat.mul_assoc, Nat.mul_comm hi, Nat.mul_assoc, Nat.add_comm, Nat.add_mul_div_left _ _ (by positivity)]
    omega
  rw [h1]
  omega

/-- `and wd, wn, #mask` (32-bit, any mask). -/
theorem r_andImm32 {d n : BitVec 5} {mask : BitVec 64} (hrun : s0.status = .Running)
    (hf : (prog pl).fetchMem m pc = some (.logicalImm .W32 .AND (.gpr d) (.gpr n) mask))
    (hd : Ok d := by decide) (hn : Ok n := by decide)
    (h : Reach pl Q (mkS s0 (pc + 4#64) sp m ps
      (upd r d.toNat (BitVec.ofNat 64 ((r n.toNat).toNat % 2 ^ 32 &&& mask.toNat % 2 ^ 32))))) :
    Reach pl Q (mkS s0 pc sp m ps r) := by
  refine reach_step (step_mkS hrun hf ?_) h
  rw [ex_logicalImm]
  simp [State.readReg, rd_gpr _ _ _ _ _ _ _ hn, evalLogical, State.writeReg,
    State.readReg32, wr_gpr _ _ _ _ _ _ _ hd]
  refine mkS_upd_congr ?_
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]

/-- `ubfx wd, wn, #8, #20`. -/
theorem r_ubfx32 {d n : BitVec 5} (hrun : s0.status = .Running)
    (hf : (prog pl).fetchMem m pc = some (.bitfield .W32 .UBFM (.gpr d) (.gpr n) 8 27))
    (hd : Ok d := by decide) (hn : Ok n := by decide)
    (h : Reach pl Q (mkS s0 (pc + 4#64) sp m ps
      (upd r d.toNat (BitVec.ofNat 64 ((r n.toNat).toNat % 2 ^ 32 / 2 ^ 8 % 2 ^ 20))))) :
    Reach pl Q (mkS s0 pc sp m ps r) := by
  refine reach_step (step_mkS hrun hf ?_) h
  rw [ex_bitfield]
  simp only [execBitfield, State.readReg, State.readReg32, rd_gpr _ _ _ _ _ _ _ hn, evalBitfield,
    State.writeReg]
  simp only [wr_gpr _ _ _ _ _ _ _ hd, mkS_advancePC]
  have c1 : ((BitfieldOp.UBFM == BitfieldOp.UBFM && 27 % 32 + 1 == 32) = true) = False := by decide
  have c2 : ((BitfieldOp.UBFM == BitfieldOp.SBFM && 27 % 32 + 1 == 32) = true) = False := by decide
  have c3 : ((BitfieldOp.UBFM == BitfieldOp.UBFM && decide (8 % 32 > 27 % 32) && 27 % 32 + 1 == 8 % 32) =
    true) = False := by decide
  simp only [c1, c2, c3, if_false, show 27 % 32 ≥ 8 % 32 from by decide, if_true]
  refine mkS_upd_congr ?_
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd]
  rw [show (Nat.shiftLeft 1 20 - 1) % 2 ^ 64 = 2 ^ 20 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  have := (r n.toNat).isLt
  omega

/-! ## Stores -/

/-- `stp xzr, xzr, [xb, #off]`. -/
theorem r_stp64z {b : BitVec 5} {off a : BitVec 64} (hrun : s0.status = .Running)
    (hf : (prog pl).fetchMem m pc = some (.stp .W64 .xzr .xzr (.Offset (.gpr b) off)))
    (ha : (mkS s0 pc sp m ps r).readReg64 (.gpr b) + off = a)
    (hw1 : m.canWrite a 8 = true) (hw2 : m.canWrite (a + 8#64) 8 = true)
    (h : Reach pl Q (mkS s0 (pc + 4#64) sp ((m.write64 a 0#64).write64 (a + 8#64) 0#64) ps r)) :
    Reach pl Q (mkS s0 pc sp m ps r) := by
  refine reach_step (step_mkS hrun hf ?_) h
  rw [ex_stp]
  simp only [execStp, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, Bool.not_true,
    Bool.false_eq_true, if_false, evalAddrMode, mkS_mem, ha, hw1, hw2, Bool.and_self,
    MemWidth.bytes, Memory.writeSized, rd_xzr, mkS_setMem, mkS_advancePC]

/-- `str xzr, [xb, #off]`. -/
theorem r_str64z {b : BitVec 5} {off a : BitVec 64} (hrun : s0.status = .Running)
    (hf : (prog pl).fetchMem m pc = some (.str .X64 .xzr (.Offset (.gpr b) off)))
    (ha : (mkS s0 pc sp m ps r).readReg64 (.gpr b) + off = a)
    (hw : m.canWrite a 8 = true)
    (h : Reach pl Q (mkS s0 (pc + 4#64) sp (m.write64 a 0#64) ps r)) :
    Reach pl Q (mkS s0 pc sp m ps r) := by
  refine reach_step (step_mkS hrun hf ?_) h
  rw [ex_str]
  simp only [execStr, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, Bool.not_true,
    Bool.false_eq_true, if_false, evalAddrMode, mkS_mem, ha, hw,
    MemWidth.bytes, Memory.writeSized, rd_xzr, mkS_setMem, mkS_advancePC]

/-- `stp wt, wzr, [xb, #off]`. -/
theorem r_stp32z {t b : BitVec 5} {off a : BitVec 64} (hrun : s0.status = .Running)
    (hf : (prog pl).fetchMem m pc = some (.stp .W32 (.gpr t) .xzr (.Offset (.gpr b) off)))
    (ha : (mkS s0 pc sp m ps r).readReg64 (.gpr b) + off = a)
    (hw1 : m.canWrite a 4 = true) (hw2 : m.canWrite (a + 4#64) 4 = true)
    (ht : Ok t := by decide)
    (h : Reach pl Q (mkS s0 (pc + 4#64) sp
      ((m.write32 a ((r t.toNat).setWidth 32)).write32 (a + 4#64) 0#32) ps r)) :
    Reach pl Q (mkS s0 pc sp m ps r) := by
  refine reach_step (step_mkS hrun hf ?_) h
  rw [ex_stp]
  simp only [execStp, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, Bool.not_true,
    Bool.false_eq_true, if_false, evalAddrMode, mkS_mem, ha, hw1, hw2, Bool.and_self,
    MemWidth.bytes, Memory.writeSized, rd_gpr _ _ _ _ _ _ _ ht, rd_xzr, mkS_setMem, mkS_advancePC]
  rfl

/-! ## The same with the struct invariant: base `x10 = B`, offsets as numbers -/

/-- Everything the init steps need about memory `m`. -/
def GoodI (pl : Placement) (s0 : State) (B : BitVec 64) (m : Memory) : Prop :=
  Poly1305BoringsslV2.boringsslPoly1305Lib.Placeable pl ∧ (prog pl).CodeLoaded s0.mem ∧
    MemOkW (WI B) s0.mem m

theorem GoodI.cl {B : BitVec 64} (hg : GoodI pl s0 B m) : (prog pl).CodeLoaded m :=
  memOkW_codeLoaded hg.2.1 hg.2.2

theorem rd10 {B : BitVec 64} (hB : r 10 = B) (c : Nat) :
    (mkS s0 pc sp m ps r).readReg64 (.gpr 0x0a#5) + BitVec.ofNat 64 c = B + BitVec.ofNat 64 c := by
  rw [rd_gpr _ _ _ _ _ _ _ (by decide)]; rw [← hB]; rfl

theorem w_stp32 {t1 t2 : BitVec 5} {B : BitVec 64} (c : Nat) (hrun : s0.status = .Running)
    (hg : GoodI pl s0 B m)
    (hf : (prog pl).fetchMem m pc =
      some (.stp .W32 (.gpr t1) (.gpr t2) (.Offset (.gpr 0x0a#5) (BitVec.ofNat 64 c))))
    (hB : r 10 = B) (hc : c + 8 ≤ 96 := by decide) (h1 : Ok t1 := by decide) (h2 : Ok t2 := by decide)
    (h : GoodI pl s0 B ((m.write32 (B + BitVec.ofNat 64 c) ((r t1.toNat).setWidth 32)).write32
          (B + BitVec.ofNat 64 (c + 4)) ((r t2.toNat).setWidth 32)) →
      Reach pl Q (mkS s0 (pc + 4#64) sp
        ((m.write32 (B + BitVec.ofNat 64 c) ((r t1.toNat).setWidth 32)).write32
          (B + BitVec.ofNat 64 (c + 4)) ((r t2.toNat).setWidth 32)) ps r)) :
    Reach pl Q (mkS s0 pc sp m ps r) := by
  refine r_stp32 (a := B + BitVec.ofNat 64 c) hrun hf (rd10 hB c) (canWrite_WI hg.2.2 c 4 (by omega))
    (by rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, pc_add];
        exact canWrite_WI hg.2.2 (c + 4) 4 (by omega)) h1 h2 (h := ?_)
  rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, pc_add]
  exact h ⟨hg.1, hg.2.1, memOk_write32 (memOk_write32 hg.2.2 c (by omega) _) (c + 4) (by omega) _⟩

theorem w_stp32z {t : BitVec 5} {B : BitVec 64} (c : Nat) (hrun : s0.status = .Running)
    (hg : GoodI pl s0 B m)
    (hf : (prog pl).fetchMem m pc =
      some (.stp .W32 (.gpr t) .xzr (.Offset (.gpr 0x0a#5) (BitVec.ofNat 64 c))))
    (hB : r 10 = B) (hc : c + 8 ≤ 96 := by decide) (ht : Ok t := by decide)
    (h : GoodI pl s0 B ((m.write32 (B + BitVec.ofNat 64 c) ((r t.toNat).setWidth 32)).write32
          (B + BitVec.ofNat 64 (c + 4)) 0#32) →
      Reach pl Q (mkS s0 (pc + 4#64) sp
        ((m.write32 (B + BitVec.ofNat 64 c) ((r t.toNat).setWidth 32)).write32
          (B + BitVec.ofNat 64 (c + 4)) 0#32) ps r)) :
    Reach pl Q (mkS s0 pc sp m ps r) := by
  refine r_stp32z (a := B + BitVec.ofNat 64 c) hrun hf (rd10 hB c) (canWrite_WI hg.2.2 c 4 (by omega))
    (by rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, pc_add];
        exact canWrite_WI hg.2.2 (c + 4) 4 (by omega)) ht (h := ?_)
  rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, pc_add]
  exact h ⟨hg.1, hg.2.1, memOk_write32 (memOk_write32 hg.2.2 c (by omega) _) (c + 4) (by omega) _⟩

theorem w_stp64z {B : BitVec 64} (c : Nat) (hrun : s0.status = .Running)
    (hg : GoodI pl s0 B m)
    (hf : (prog pl).fetchMem m pc =
      some (.stp .W64 .xzr .xzr (.Offset (.gpr 0x0a#5) (BitVec.ofNat 64 c))))
    (hB : r 10 = B) (hc : c + 16 ≤ 96 := by decide)
    (h : GoodI pl s0 B ((m.write64 (B + BitVec.ofNat 64 c) 0#64).write64
          (B + BitVec.ofNat 64 (c + 8)) 0#64) →
      Reach pl Q (mkS s0 (pc + 4#64) sp
        ((m.write64 (B + BitVec.ofNat 64 c) 0#64).write64 (B + BitVec.ofNat 64 (c + 8)) 0#64) ps r)) :
    Reach pl Q (mkS s0 pc sp m ps r) := by
  refine r_stp64z (a := B + BitVec.ofNat 64 c) hrun hf (rd10 hB c) (canWrite_WI hg.2.2 c 8 (by omega))
    (by rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, pc_add];
        exact canWrite_WI hg.2.2 (c + 8) 8 (by omega)) (h := ?_)
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, pc_add]
  exact h ⟨hg.1, hg.2.1, memOk_write64 (memOk_write64 hg.2.2 c (by omega) _) (c + 8) (by omega) _⟩

theorem w_str64z {B : BitVec 64} (c : Nat) (hrun : s0.status = .Running)
    (hg : GoodI pl s0 B m)
    (hf : (prog pl).fetchMem m pc = some (.str .X64 .xzr (.Offset (.gpr 0x0a#5) (BitVec.ofNat 64 c))))
    (hB : r 10 = B) (hc : c + 8 ≤ 96 := by decide)
    (h : GoodI pl s0 B (m.write64 (B + BitVec.ofNat 64 c) 0#64) →
      Reach pl Q (mkS s0 (pc + 4#64) sp (m.write64 (B + BitVec.ofNat 64 c) 0#64) ps r)) :
    Reach pl Q (mkS s0 pc sp m ps r) :=
  r_str64z (a := B + BitVec.ofNat 64 c) hrun hf (rd10 hB c) (canWrite_WI hg.2.2 c 8 (by omega))
    (h := h ⟨hg.1, hg.2.1, memOk_write64 hg.2.2 c (by omega) _⟩)

end Poly1305BoringsslV2.GoalInit
end

section
/-! # `CRYPTO_poly1305_init`: the last three instructions (`ldr q0`, `str q0`, `ret`), outside `mkS`
(they touch the SIMD register `v0`), and words read over the struct writes -/

namespace Poly1305BoringsslV2.GoalInit

open Arm64 Arm64.Obj Poly1305Boringssl Poly1305Boringssl.ProofV2

theorem step_gen {pl : Placement} {s s' : State} {inst : Instr} (hrun : s.status = .Running)
    (hf : (prog pl).fetchMem s.mem s.pc = some inst)
    (he : execInstWithSvc (evalSvc Syscall.standard) inst s = s') : Step (prog pl) s s' := by
  have := Step.exec (prog := prog pl) (s := s) hrun hf
  rw [Program.evalInst] at this
  rwa [show (prog pl).svc = Syscall.standard from rfl, he] at this

theorem reach_mono {pl : Placement} {P Q : State → Prop} {s : State} (h : Reach pl P s)
    (hPQ : ∀ sf, P sf → Q sf) : Reach pl Q s := by
  obtain ⟨sf, h1, h2⟩ := h
  exact ⟨sf, h1, hPQ sf h2⟩

/-- The state with `v0` replaced. -/
def mkV (s0 : State) (pc sp : BitVec 64) (m : Memory) (ps : PState) (r : Nat → BitVec 64)
    (V : BitVec 128) : State :=
  { mkS s0 pc sp m ps r with vregs := s0.vregs.write 0#5 V }

theorem tail {pl : Placement} {s0 : State} {B K : BitVec 64} {m : Memory} {ps : PState}
    {r : Nat → BitVec 64} (hrun : s0.status = .Running)
    (hP : Poly1305BoringsslV2.boringsslPoly1305Lib.Placeable pl) (hcl : (prog pl).CodeLoaded m)
    (h1 : r 1 = K) (h10 : r 10 = B)
    (hr : m.canRead (K + 16#64) 16 = true) (hw : m.canWrite (B + 80#64) 16 = true)
    (hcl' : (prog pl).CodeLoaded (m.write128 (B + 80#64) (m.read128 (K + 16#64)))) :
    Reach pl (fun sf => Returned s0 sf ∧ CallingConventionPreserved s0 sf ∧
        sf.mem = m.write128 (B + 80#64) (m.read128 (K + 16#64)))
      (mkS s0 (pl.base + 108#64) s0.sp m ps r) := by
  have e1 : execInstWithSvc (evalSvc Syscall.standard)
      (.ldrSimd .Q128 0#5 (.Offset (.gpr 1#5) 16#64)) (mkS s0 (pl.base + 108#64) s0.sp m ps r) =
      mkV s0 (pl.base + 112#64) s0.sp m ps r (m.read128 (K + 16#64)) := by
    simp only [execInstWithSvc, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned,
      Bool.not_true, Bool.false_eq_true, if_false, evalAddrMode, mkS_mem,
      rd_gpr _ _ _ _ _ _ _ (show Ok 1#5 by decide), h1, hr, SimdMemSize.bytes,
      Memory.readSimdSized]
    simp only [show (1#5 : BitVec 5).toNat = 1 from rfl, h1, hr, Bool.not_true, Bool.false_eq_true, if_false]
    simp only [State.advancePC, State.writeVReg128, mkV, mkS]
    congr 1; rw [BitVec.add_assoc]; rfl
  have e2 : execInstWithSvc (evalSvc Syscall.standard)
      (.strSimd .Q128 0#5 (.Offset (.gpr 0x0a#5) 80#64))
      (mkV s0 (pl.base + 112#64) s0.sp m ps r (m.read128 (K + 16#64))) =
      mkV s0 (pl.base + 116#64) s0.sp (m.write128 (B + 80#64) (m.read128 (K + 16#64))) ps r
        (m.read128 (K + 16#64)) := by
    have r10 : (mkV s0 (pl.base + 112#64) s0.sp m ps r (m.read128 (K + 16#64))).readReg64 (.gpr 0x0a#5) = B := by
      rw [← h10]; rfl
    simp only [execInstWithSvc, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned,
      Bool.not_true, Bool.false_eq_true, if_false, evalAddrMode, r10, SimdMemSize.bytes,
      Memory.writeSimdSized]
    simp only [show (mkV s0 (pl.base + 112#64) s0.sp m ps r (m.read128 (K + 16#64))).mem = m from rfl, hw,
      Bool.not_true, Bool.false_eq_true, if_false]
    simp only [State.advancePC, State.setMem, State.readVReg128, mkV, mkS, VRegFile.read, VRegFile.write,
      if_true]
    congr 1; rw [BitVec.add_assoc]; rfl
  have e3 : execInstWithSvc (evalSvc Syscall.standard) (.ret (.gpr 0x1e#5))
      (mkV s0 (pl.base + 116#64) s0.sp (m.write128 (B + 80#64) (m.read128 (K + 16#64))) ps r
        (m.read128 (K + 16#64))) =
      mkV s0 (s0.readReg64 (.gpr 0x1e#5)) s0.sp (m.write128 (B + 80#64) (m.read128 (K + 16#64))) ps r
        (m.read128 (K + 16#64)) := by
    simp only [execInstWithSvc]
    have : (mkV s0 (pl.base + 116#64) s0.sp (m.write128 (B + 80#64) (m.read128 (K + 16#64))) ps r
        (m.read128 (K + 16#64))).readReg64 (.gpr 0x1e#5) = s0.readReg64 (.gpr 0x1e#5) :=
      rd_hi s0 (pl.base + 116#64) s0.sp (m.write128 (B + 80#64) (m.read128 (K + 16#64))) ps r 0x1e#5 (by decide)
    rw [this]; rfl
  refine reach_step (step_gen hrun (g_6c hP hcl) e1) ?_
  refine reach_step (step_gen hrun (g_70 hP hcl) e2) ?_
  refine reach_step (step_gen hrun (g_74 hP hcl') e3) ?_
  refine reach_done ⟨⟨rfl, rfl, hrun⟩, ⟨rfl, ?_⟩, rfl⟩
  simp [CalleeSavedPreserved, State.readReg64, mkV, mkS, mkRegs, RegFile.read, VRegFile.calleeSaved,
    VRegFile.read, VRegFile.write]

/-! ## Words and bytes over the struct writes -/

theorem read32_bytes {m m' : Memory} {A : BitVec 64} {y : Nat}
    (h : ∀ k < 4, m.read8 (A + BitVec.ofNat 64 (y + k)) = m'.read8 (A + BitVec.ofNat 64 (y + k))) :
    m.read32 (A + BitVec.ofNat 64 y) = m'.read32 (A + BitVec.ofNat 64 y) := by
  rw [read32_eq, read32_eq]; simp only [pc_add]
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]

theorem read32_w32 (m : Memory) (A : BitVec 64) (c y : Nat) (v : BitVec 32) (hc : c + 4 < 2 ^ 64)
    (hy : y + 4 < 2 ^ 64) (hd : c = y ∨ c + 4 ≤ y ∨ y + 4 ≤ c) :
    (m.write32 (A + BitVec.ofNat 64 c) v).read32 (A + BitVec.ofNat 64 y) =
      if c = y then v else m.read32 (A + BitVec.ofNat 64 y) := by
  split_ifs with h
  · subst h
    rw [read32_eq]; simp only [pc_add]
    rw [read8_write32_off _ _ _ _ _ hc (by omega), read8_write32_off _ _ _ _ _ hc (by omega),
      read8_write32_off _ _ _ _ _ hc (by omega), read8_write32_off _ _ _ _ _ hc (by omega)]
    simp only [Nat.le_add_right, Nat.add_lt_add_iff_left, Nat.reduceLT, and_self, if_true,
      Nat.add_sub_cancel_left, Nat.mul_zero, Nat.mul_one, Nat.reduceMul]
    exact concat_bytes32 v
  · exact read32_bytes fun k hk => by
      rw [read8_write32_off _ _ _ _ _ hc (by omega), if_neg (by omega)]

theorem read32_w64_ne (m : Memory) (A : BitVec 64) (c y : Nat) (v : BitVec 64) (hc : c + 8 < 2 ^ 64)
    (hy : y + 4 < 2 ^ 64) (hd : c + 8 ≤ y ∨ y + 4 ≤ c) :
    (m.write64 (A + BitVec.ofNat 64 c) v).read32 (A + BitVec.ofNat 64 y) = m.read32 (A + BitVec.ofNat 64 y) :=
  read32_bytes fun k hk => by rw [read8_write64_off _ _ _ _ _ hc (by omega), if_neg (by omega)]

theorem read32_w128_ne (m : Memory) (A : BitVec 64) (c y : Nat) (v : BitVec 128) (hc : c + 16 < 2 ^ 64)
    (hy : y + 4 < 2 ^ 64) (hd : c + 16 ≤ y ∨ y + 4 ≤ c) :
    (m.write128 (A + BitVec.ofNat 64 c) v).read32 (A + BitVec.ofNat 64 y) = m.read32 (A + BitVec.ofNat 64 y) :=
  read32_bytes fun k hk => by rw [read8_write128_off _ _ _ _ _ hc (by omega), if_neg (by omega)]

theorem extract_zero (n s w : Nat) : (0#n).extractLsb' s w = 0#w := by
  apply BitVec.eq_of_toNat_eq; simp

end Poly1305BoringsslV2.GoalInit
end

section
/-! # `CRYPTO_poly1305_init`: the five masked radix-`2^26` limbs are the clamped `r` -/

namespace Poly1305BoringsslV2.GoalInit

open Poly1305Boringssl

theorem and_split (n a b c d : Nat) (ha : a < 2 ^ n) (hc : c < 2 ^ n) :
    (2 ^ n * b + a) &&& (2 ^ n * d + c) = 2 ^ n * (b &&& d) + (a &&& c) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ hc,
    Nat.testBit_two_pow_mul_add _ (Nat.and_lt_two_pow a hc)]
  split <;> simp [Nat.testBit_and]

theorem split_at (n x : Nat) : x = 2 ^ n * (x / 2 ^ n) + x % 2 ^ n := (Nat.div_add_mod x (2 ^ n)).symm

theorem and_low (x k : Nat) : x &&& (2 ^ k - 1) = x % 2 ^ k := Nat.and_two_pow_sub_one_eq_mod x k

/-- `k &&& 0x0ffffffc` for a 32-bit `k`. -/
theorem and_fffffc (k : Nat) : k &&& 0x0ffffffc = 4 * (k / 4 % 2 ^ 26) := by
  have e := and_split 2 (k % 2 ^ 2) (k / 2 ^ 2) 0 (2 ^ 26 - 1) (Nat.mod_lt _ (by norm_num)) (by norm_num)
  rw [← split_at 2 k, and_low, Nat.and_zero] at e
  rw [show (0x0ffffffc : Nat) = 2 ^ 2 * (2 ^ 26 - 1) + 0 by norm_num, e]
  norm_num

theorem clamp_eq (k0 k1 k2 k3 : Nat) (h0 : k0 < 2 ^ 32) (h1 : k1 < 2 ^ 32) (h2 : k2 < 2 ^ 32) :
    clamp (k0 + 2 ^ 32 * k1 + 2 ^ 64 * k2 + 2 ^ 96 * k3) =
      k0 % 2 ^ 28 + 2 ^ 32 * (4 * (k1 / 4 % 2 ^ 26)) + 2 ^ 64 * (4 * (k2 / 4 % 2 ^ 26)) +
        2 ^ 96 * (4 * (k3 / 4 % 2 ^ 26)) := by
  unfold clamp
  have e : k0 + 2 ^ 32 * k1 + 2 ^ 64 * k2 + 2 ^ 96 * k3 =
      2 ^ 32 * (2 ^ 32 * (2 ^ 32 * k3 + k2) + k1) + k0 := by ring
  rw [e, show (0x0ffffffc0ffffffc0ffffffc0fffffff : Nat) =
      2 ^ 32 * (2 ^ 32 * (2 ^ 32 * 0x0ffffffc + 0x0ffffffc) + 0x0ffffffc) + (2 ^ 28 - 1) by norm_num,
    and_split 32 _ _ _ _ h0 (by norm_num), and_split 32 _ _ _ _ h1 (by norm_num),
    and_split 32 _ _ _ _ h2 (by norm_num), and_low, and_fffffc, and_fffffc, and_fffffc]
  ring

/-- `x &&& 0xffffff03` for `x < 2^26`. -/
theorem and_m1 (x : Nat) (hx : x < 2 ^ 26) : x &&& 0xffffff03 = x % 4 + 2 ^ 8 * (x / 2 ^ 8) := by
  have e := and_split 8 (x % 2 ^ 8) (x / 2 ^ 8) (2 ^ 2 - 1) (2 ^ 24 - 1) (Nat.mod_lt _ (by norm_num)) (by norm_num)
  rw [← split_at 8 x, and_low, and_low] at e
  rw [show (0xffffff03 : Nat) = 2 ^ 8 * (2 ^ 24 - 1) + (2 ^ 2 - 1) by norm_num, e]
  omega

/-- `x &&& 0xffffc0ff` for `x < 2^26`. -/
theorem and_m2 (x : Nat) (hx : x < 2 ^ 26) : x &&& 0xffffc0ff = x % 2 ^ 8 + 2 ^ 14 * (x / 2 ^ 14) := by
  have e1 := and_split 6 (x / 2 ^ 8 % 2 ^ 6) (x / 2 ^ 8 / 2 ^ 6) 0 (2 ^ 18 - 1) (Nat.mod_lt _ (by norm_num)) (by norm_num)
  rw [← split_at 6 (x / 2 ^ 8), and_low, Nat.and_zero] at e1
  have e := and_split 8 (x % 2 ^ 8) (x / 2 ^ 8) (2 ^ 8 - 1) (2 ^ 6 * (2 ^ 18 - 1) + 0) (Nat.mod_lt _ (by norm_num)) (by norm_num)
  rw [← split_at 8 x, and_low, e1] at e
  rw [show (0xffffc0ff : Nat) = 2 ^ 8 * (2 ^ 6 * (2 ^ 18 - 1) + 0) + (2 ^ 8 - 1) by norm_num, e]
  omega

/-- `x &&& 0xfff03fff` for `x < 2^26`. -/
theorem and_m3 (x : Nat) (hx : x < 2 ^ 26) : x &&& 0xfff03fff = x % 2 ^ 14 + 2 ^ 20 * (x / 2 ^ 20) := by
  have e1 := and_split 6 (x / 2 ^ 14 % 2 ^ 6) (x / 2 ^ 14 / 2 ^ 6) 0 (2 ^ 12 - 1) (Nat.mod_lt _ (by norm_num)) (by norm_num)
  rw [← split_at 6 (x / 2 ^ 14), and_low, Nat.and_zero] at e1
  have e := and_split 14 (x % 2 ^ 14) (x / 2 ^ 14) (2 ^ 14 - 1) (2 ^ 6 * (2 ^ 12 - 1) + 0) (Nat.mod_lt _ (by norm_num)) (by norm_num)
  rw [← split_at 14 x, and_low, e1] at e
  rw [show (0xfff03fff : Nat) = 2 ^ 14 * (2 ^ 6 * (2 ^ 12 - 1) + 0) + (2 ^ 14 - 1) by norm_num, e]
  omega

/-- The limbs `init` computes from the key words `k0..k3`. -/
def iR0 (k0 : Nat) : Nat := k0 % 2 ^ 26
def iR1 (k0 k1 : Nat) : Nat := ((k0 / 2 ^ 26 + k1 * 2 ^ 6) % 2 ^ 26) &&& 0xffffff03
def iR2 (k1 k2 : Nat) : Nat := ((k1 / 2 ^ 20 + k2 * 2 ^ 12) % 2 ^ 26) &&& 0xffffc0ff
def iR3 (k2 k3 : Nat) : Nat := ((k2 / 2 ^ 14 + k3 * 2 ^ 18) % 2 ^ 26) &&& 0xfff03fff
def iR4 (k3 : Nat) : Nat := k3 / 2 ^ 8 % 2 ^ 20

theorem divmod_ex (k n : Nat) (hn : 0 < n) : ∃ q r, r < n ∧ k = r + n * q :=
  ⟨k / n, k % n, Nat.mod_lt _ hn, (Nat.mod_add_div k n).symm⟩

theorem chunk3 (k : Nat) (hk : k < 2 ^ 32) : ∃ A B C, A < 2 ^ 26 ∧ B < 4 ∧ C < 16 ∧
    k = A + 2 ^ 26 * B + 2 ^ 28 * C := by
  obtain ⟨q1, r1, h1, rfl⟩ := divmod_ex k (2 ^ 26) (by norm_num)
  obtain ⟨q2, r2, h2, rfl⟩ := divmod_ex q1 4 (by norm_num)
  exact ⟨r1, r2, q2, h1, h2, by omega, by ring⟩

theorem chunk4 (k a b c : Nat) (hk : k < 2 ^ 32) (habc : 2 ^ a * 2 ^ b * 2 ^ c = 2 ^ 28) :
    ∃ x y z w, x < 2 ^ a ∧ y < 2 ^ b ∧ z < 2 ^ c ∧ w < 16 ∧
      k = x + 2 ^ a * y + 2 ^ a * 2 ^ b * z + 2 ^ 28 * w := by
  obtain ⟨q1, r1, h1, rfl⟩ := divmod_ex k (2 ^ a) (by positivity)
  obtain ⟨q2, r2, h2, rfl⟩ := divmod_ex q1 (2 ^ b) (by positivity)
  obtain ⟨q3, r3, h3, rfl⟩ := divmod_ex q2 (2 ^ c) (by positivity)
  refine ⟨r1, r2, r3, q3, h1, h2, h3, ?_, by rw [← habc]; ring⟩
  have e : r1 + 2 ^ a * (r2 + 2 ^ b * (r3 + 2 ^ c * q3)) =
      r1 + 2 ^ a * r2 + 2 ^ a * 2 ^ b * r3 + 2 ^ 28 * q3 := by rw [← habc]; ring
  rw [e] at hk
  have : 2 ^ 28 * q3 < 2 ^ 28 * 16 := by omega
  exact Nat.lt_of_mul_lt_mul_left this

theorem chunk4a (k : Nat) (hk : k < 2 ^ 32) : ∃ D E G H, D < 4 ∧ E < 2 ^ 18 ∧ G < 2 ^ 8 ∧ H < 16 ∧
    k = D + 4 * E + 2 ^ 20 * G + 2 ^ 28 * H := chunk4 k 2 18 8 hk (by norm_num)

theorem chunk4b (k : Nat) (hk : k < 2 ^ 32) : ∃ I J L M, I < 4 ∧ J < 2 ^ 12 ∧ L < 2 ^ 14 ∧ M < 16 ∧
    k = I + 4 * J + 2 ^ 14 * L + 2 ^ 28 * M := chunk4 k 2 12 14 hk (by norm_num)

theorem chunk4c (k : Nat) (hk : k < 2 ^ 32) : ∃ N P U T, N < 4 ∧ P < 2 ^ 6 ∧ U < 2 ^ 20 ∧ T < 16 ∧
    k = N + 4 * P + 2 ^ 8 * U + 2 ^ 28 * T := chunk4 k 2 6 20 hk (by norm_num)

set_option maxHeartbeats 4000000 in
theorem init_limbs (k0 k1 k2 k3 : Nat) (h0 : k0 < 2 ^ 32) (h1 : k1 < 2 ^ 32) (h2 : k2 < 2 ^ 32)
    (h3 : k3 < 2 ^ 32) :
    iR0 k0 ≤ 0x3ffffff ∧ iR1 k0 k1 ≤ 0x3ffff03 ∧ iR2 k1 k2 ≤ 0x3ffc0ff ∧ iR3 k2 k3 ≤ 0x3f03fff ∧
      iR4 k3 ≤ 0x00fffff ∧
      iR0 k0 + 2 ^ 26 * iR1 k0 k1 + 2 ^ 52 * iR2 k1 k2 + 2 ^ 78 * iR3 k2 k3 + 2 ^ 104 * iR4 k3 =
        clamp (k0 + 2 ^ 32 * k1 + 2 ^ 64 * k2 + 2 ^ 96 * k3) := by
  rw [clamp_eq k0 k1 k2 k3 h0 h1 h2]
  simp only [iR0, iR1, iR2, iR3, iR4]
  rw [and_m1 _ (Nat.mod_lt _ (by norm_num)), and_m2 _ (Nat.mod_lt _ (by norm_num)),
    and_m3 _ (Nat.mod_lt _ (by norm_num))]
  obtain ⟨A, B, C, hA, hB, hC, rfl⟩ := chunk3 k0 h0
  obtain ⟨D, E, G, H, hD, hE, hG, hH, rfl⟩ := chunk4a k1 h1
  obtain ⟨I, J, L, M, hI, hJ, hL, hM, rfl⟩ := chunk4b k2 h2
  obtain ⟨N, P, U, T, hN, hP, hU, hT, rfl⟩ := chunk4c k3 h3
  -- the 26-bit windows the code extracts
  have x1 : ((A + 2 ^ 26 * B + 2 ^ 28 * C) / 2 ^ 26 + (D + 4 * E + 2 ^ 20 * G + 2 ^ 28 * H) * 2 ^ 6) % 2 ^ 26 =
      B + 4 * C + 2 ^ 6 * D + 2 ^ 8 * E := by
    rw [show (A + 2 ^ 26 * B + 2 ^ 28 * C) / 2 ^ 26 = B + 4 * C by omega]
    rw [show B + 4 * C + (D + 4 * E + 2 ^ 20 * G + 2 ^ 28 * H) * 2 ^ 6 =
      (B + 4 * C + 2 ^ 6 * D + 2 ^ 8 * E) + 2 ^ 26 * (G + 2 ^ 8 * H) by ring]
    omega
  have x2 : ((D + 4 * E + 2 ^ 20 * G + 2 ^ 28 * H) / 2 ^ 20 + (I + 4 * J + 2 ^ 14 * L + 2 ^ 28 * M) * 2 ^ 12) % 2 ^ 26 =
      G + 2 ^ 8 * H + 2 ^ 12 * I + 2 ^ 14 * J := by
    rw [show (D + 4 * E + 2 ^ 20 * G + 2 ^ 28 * H) / 2 ^ 20 = G + 2 ^ 8 * H by omega]
    rw [show G + 2 ^ 8 * H + (I + 4 * J + 2 ^ 14 * L + 2 ^ 28 * M) * 2 ^ 12 =
      (G + 2 ^ 8 * H + 2 ^ 12 * I + 2 ^ 14 * J) + 2 ^ 26 * (L + 2 ^ 14 * M) by ring]
    omega
  have x3 : ((I + 4 * J + 2 ^ 14 * L + 2 ^ 28 * M) / 2 ^ 14 + (N + 4 * P + 2 ^ 8 * U + 2 ^ 28 * T) * 2 ^ 18) % 2 ^ 26 =
      L + 2 ^ 14 * M + 2 ^ 18 * N + 2 ^ 20 * P := by
    rw [show (I + 4 * J + 2 ^ 14 * L + 2 ^ 28 * M) / 2 ^ 14 = L + 2 ^ 14 * M by omega]
    rw [show L + 2 ^ 14 * M + (N + 4 * P + 2 ^ 8 * U + 2 ^ 28 * T) * 2 ^ 18 =
      (L + 2 ^ 14 * M + 2 ^ 18 * N + 2 ^ 20 * P) + 2 ^ 26 * (U + 2 ^ 20 * T) by ring]
    omega
  rw [x1, x2, x3]
  clear x1 x2 x3
  have c1 : (B + 4 * C + 2 ^ 6 * D + 2 ^ 8 * E) % 4 + 2 ^ 8 * ((B + 4 * C + 2 ^ 6 * D + 2 ^ 8 * E) / 2 ^ 8) =
      B + 2 ^ 8 * E := by omega
  have c2 : (G + 2 ^ 8 * H + 2 ^ 12 * I + 2 ^ 14 * J) % 2 ^ 8 +
      2 ^ 14 * ((G + 2 ^ 8 * H + 2 ^ 12 * I + 2 ^ 14 * J) / 2 ^ 14) = G + 2 ^ 14 * J := by omega
  have c3 : (L + 2 ^ 14 * M + 2 ^ 18 * N + 2 ^ 20 * P) % 2 ^ 14 +
      2 ^ 20 * ((L + 2 ^ 14 * M + 2 ^ 18 * N + 2 ^ 20 * P) / 2 ^ 20) = L + 2 ^ 20 * P := by omega
  have c0 : (A + 2 ^ 26 * B + 2 ^ 28 * C) % 2 ^ 26 = A := by omega
  have c4 : (N + 4 * P + 2 ^ 8 * U + 2 ^ 28 * T) / 2 ^ 8 % 2 ^ 20 = U := by omega
  have d0 : (A + 2 ^ 26 * B + 2 ^ 28 * C) % 2 ^ 28 = A + 2 ^ 26 * B := by omega
  have d1 : (D + 4 * E + 2 ^ 20 * G + 2 ^ 28 * H) / 4 % 2 ^ 26 = E + 2 ^ 18 * G := by omega
  have d2 : (I + 4 * J + 2 ^ 14 * L + 2 ^ 28 * M) / 4 % 2 ^ 26 = J + 2 ^ 12 * L := by omega
  have d3 : (N + 4 * P + 2 ^ 8 * U + 2 ^ 28 * T) / 4 % 2 ^ 26 = P + 2 ^ 6 * U := by omega
  rw [c0, c1, c2, c3, c4, d0, d1, d2, d3]
  refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
  ring

end Poly1305BoringsslV2.GoalInit
end

section
/-! # `CRYPTO_poly1305_init`: the straight-line run from the entry to `ret` -/

namespace Poly1305BoringsslV2.GoalInit

open Arm64 Arm64.Obj Poly1305Boringssl Poly1305Boringssl.ProofV2

/-- The aligned struct address computed by the code: `x0 + ((-w0) & 0x3f)`. -/
def Bof (s0 : State) : BitVec 64 :=
  X0 s0 + BitVec.ofNat 64 ((2 ^ 32 - (X0 s0).toNat % 2 ^ 32) % 2 ^ 32 % 64)

/-- The key address `x1`. -/
abbrev Kof (s0 : State) : BitVec 64 := s0.readReg64 (.gpr 1#5)

/-- The key bytes are readable and outside the written struct. -/
def KeyR (s0 : State) : Prop :=
  ∀ i < 32, ¬ WI (Bof s0) (Kof s0 + BitVec.ofNat 64 i) ∧
    (s0.mem.perm (Kof s0 + BitVec.ofNat 64 i)).r = true ∧ s0.mem.isLazyFree (Kof s0 + BitVec.ofNat 64 i) = false

theorem key_canRead {s0 : State} {m : Memory} (hk : KeyR s0) (hm : MemOkW (WI (Bof s0)) s0.mem m)
    (c n : Nat) (h : c + n ≤ 32) : m.canRead (Kof s0 + BitVec.ofNat 64 c) n = true :=
  canRead_notWW hm fun k hk' => by rw [pc_add]; exact hk (c + k) (by omega)

theorem key_read32 {s0 : State} {m : Memory} (hk : KeyR s0) (hm : MemOkW (WI (Bof s0)) s0.mem m)
    (c : Nat) (h : c + 4 ≤ 32) :
    m.read32 (Kof s0 + BitVec.ofNat 64 c) = s0.mem.read32 (Kof s0 + BitVec.ofNat 64 c) := by
  rw [read32_eq, read32_eq]
  simp only [pc_add]
  rw [read8_notW hm (hk _ (by omega)).1, read8_notW hm (hk _ (by omega)).1,
    read8_notW hm (hk _ (by omega)).1, read8_notW hm (hk _ (by omega)).1]

/-- The key word at byte offset `c`. -/
abbrev Kw (s0 : State) (c : Nat) : Nat := (s0.mem.read32 (Kof s0 + BitVec.ofNat 64 c)).toNat

theorem r_ldpKey {pl : Placement} {Q : State → Prop} {s0 : State} {pc sp : BitVec 64} {m : Memory}
    {ps : PState} {r : Nat → BitVec 64} {t1 t2 : BitVec 5} {c : Nat} (hrun : s0.status = .Running)
    (hk : KeyR s0) (hm : MemOkW (WI (Bof s0)) s0.mem m)
    (hf : (prog pl).fetchMem m pc =
      some (.ldp .W32 false (.gpr t1) (.gpr t2) (.Offset (.gpr 1#5) (BitVec.ofNat 64 c))))
    (hx : r 1 = Kof s0) (hc : c + 8 ≤ 32 := by decide)
    (h1 : Ok t1 := by decide) (h2 : Ok t2 := by decide)
    (h : Reach pl Q (mkS s0 (pc + 4#64) sp m ps
      (upd (upd r t1.toNat ((s0.mem.read32 (Kof s0 + BitVec.ofNat 64 c)).setWidth 64)) t2.toNat
        ((s0.mem.read32 (Kof s0 + BitVec.ofNat 64 (c + 4))).setWidth 64)))) :
    Reach pl Q (mkS s0 pc sp m ps r) := by
  refine r_ldp32 (a := Kof s0 + BitVec.ofNat 64 c) hrun hf
    (by rw [rd_gpr _ _ _ _ _ _ _ (by decide)]; exact congrArg (· + _) hx)
    (key_canRead hk hm c 4 (by omega)) (by rw [pc_add]; exact key_canRead hk hm (c + 4) 4 (by omega))
    h1 h2 (h := ?_)
  rw [key_read32 hk hm c (by omega), pc_add, key_read32 hk hm (c + 4) (by omega)]
  exact h

/-- What the run leaves: returned, registers preserved, only the struct written, and the struct's
`r`, `s`, `h`, `buf_used` and key fields. -/
def InitPost (s0 sf : State) : Prop :=
  Returned s0 sf ∧ CallingConventionPreserved s0 sf ∧ MemOkW (WI (Bof s0)) s0.mem sf.mem ∧
  (∀ i < 16, sf.mem.read8 (Bof s0 + BitVec.ofNat 64 (80 + i)) =
    s0.mem.read8 (Kof s0 + BitVec.ofNat 64 (16 + i))) ∧
  (∀ j, 36 ≤ j → j < 56 → sf.mem.read8 (Bof s0 + BitVec.ofNat 64 j) = 0#8) ∧
  (∀ j, 72 ≤ j → j < 80 → sf.mem.read8 (Bof s0 + BitVec.ofNat 64 j) = 0#8) ∧
  (sf.mem.read32 (Bof s0 + BitVec.ofNat 64 0)).toNat = iR0 (Kw s0 0) ∧
  (sf.mem.read32 (Bof s0 + BitVec.ofNat 64 4)).toNat = iR1 (Kw s0 0) (Kw s0 4) ∧
  (sf.mem.read32 (Bof s0 + BitVec.ofNat 64 8)).toNat = iR2 (Kw s0 4) (Kw s0 8) ∧
  (sf.mem.read32 (Bof s0 + BitVec.ofNat 64 12)).toNat = iR3 (Kw s0 8) (Kw s0 12) ∧
  (sf.mem.read32 (Bof s0 + BitVec.ofNat 64 16)).toNat = iR4 (Kw s0 12) ∧
  (sf.mem.read32 (Bof s0 + BitVec.ofNat 64 20)).toNat = 5 * iR1 (Kw s0 0) (Kw s0 4) ∧
  (sf.mem.read32 (Bof s0 + BitVec.ofNat 64 24)).toNat = 5 * iR2 (Kw s0 4) (Kw s0 8) ∧
  (sf.mem.read32 (Bof s0 + BitVec.ofNat 64 28)).toNat = 5 * iR3 (Kw s0 8) (Kw s0 12) ∧
  (sf.mem.read32 (Bof s0 + BitVec.ofNat 64 32)).toNat = 5 * iR4 (Kw s0 12)

theorem s5 (v : BitVec 64) (a : Nat) (h : v.toNat % 2 ^ 32 = a) (ha : a < 2 ^ 26) :
    (BitVec.setWidth 32 (BitVec.ofNat 64 ((v.toNat % 4294967296 +
      (shift32 (BitVec.setWidth 32 v) ShiftType.LSL 2).toNat) % 4294967296))).toNat = 5 * a := by
  simp only [shift32, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.reduceMod]
  have h' : v.toNat % 4294967296 = a := h
  rw [h', show a * 2 ^ 2 % 2 ^ 32 = a * 4 by rw [Nat.mod_eq_of_lt (by omega)]; rfl,
    Nat.mod_eq_of_lt (show a + a * 4 < 4294967296 by omega)]
  omega

theorem w32_of (v : BitVec 64) (a : Nat) (h : v.toNat % 2 ^ 32 = a) : (BitVec.setWidth 32 v).toNat = a := by
  rw [BitVec.toNat_setWidth]; exact h

theorem and_lt32 (x M : Nat) (h : x < 2 ^ 32) : x &&& M < 2 ^ 32 := Nat.and_lt_two_pow M h |>.trans_le' (by
  rw [Nat.and_comm])

set_option maxHeartbeats 4000000 in
theorem run {pl : Placement} {s0 : State}
    (hrun : s0.status = .Running) (hpc : s0.pc = pl.base + 0#64)
    (hP : Poly1305BoringsslV2.boringsslPoly1305Lib.Placeable pl) (hCL : (prog pl).CodeLoaded s0.mem)
    (hW : ∀ a, WI (Bof s0) a → s0.mem.perm a = some Perm.rw ∧ s0.mem.isLazyFree a = false)
    (hk : KeyR s0) : Reach pl (InitPost s0) s0 := by
  have h1 : r0 s0 1 = Kof s0 := r0_eq s0 1
  refine reach_of_eq (show mkS s0 (pl.base + 0#64) s0.sp s0.mem s0.pstate (r0 s0) = s0 by
    rw [← hpc]; exact mkS_self s0) ?_
  have hg : GoodI pl s0 (Bof s0) s0.mem := ⟨hP, hCL, memOkW_refl hW⟩
  refine r_ldpKey hrun hk hg.2.2 (g_0 hP hCL) h1 (h := ?_)
  refine nx pl.base 0 4 (h := ?_)
  refine r_ldpKey hrun hk hg.2.2 (g_4 hP hCL) (by simp only [upd]; exact h1) (h := ?_)
  refine nx pl.base 4 8 (h := ?_)
  refine r_neg32x0 hrun (g_8 hP hCL) (h := ?_)
  refine nx pl.base 8 12 (h := ?_)
  refine reach_gen fun v08 e08 => ?_
  refine r_extr32 hrun (g_c hP hCL) (h := ?_)
  refine nx pl.base 12 16 (h := ?_)
  refine reach_gen fun v0c e0c => ?_
  refine r_and3f hrun (g_10 hP hCL) (h := ?_)
  refine nx pl.base 16 20 (h := ?_)
  refine reach_gen fun v10 e10 => ?_
  refine r_andMask hrun (g_14 hP hCL) (h := ?_)
  refine nx pl.base 20 24 (h := ?_)
  refine reach_gen fun v14 e14 => ?_
  refine r_extr32 hrun (g_18 hP hCL) (h := ?_)
  refine nx pl.base 24 28 (h := ?_)
  refine reach_gen fun v18 e18 => ?_
  refine r_extr32 hrun (g_1c hP hCL) (h := ?_)
  refine nx pl.base 28 32 (h := ?_)
  refine reach_gen fun v1c e1c => ?_
  refine r_addX0 hrun (g_20 hP hCL) (h := ?_)
  refine nx pl.base 32 36 (h := ?_)
  refine reach_gen fun v20 e20 => ?_
  have hB : v20 = Bof s0 := by
    rw [e20]; simp only [upd]; simp only [Bof]
    congr 1
    rw [e10]; simp only [upd]; rw [e08]
    apply BitVec.eq_of_toNat_eq
    simp
  refine r_andMask hrun (g_24 hP hCL) (h := ?_)
  refine nx pl.base 36 40 (h := ?_)
  refine reach_gen fun v24 e24 => ?_
  refine w_stp64z 40 hrun hg (g_28 hP hCL) (by simp only [upd]; exact hB) (h := fun hg => ?_)
  refine nx pl.base 40 44 (h := ?_)
  refine r_andImm32 hrun (g_2c hP hg.cl) (h := ?_)
  refine nx pl.base 44 48 (h := ?_)
  refine reach_gen fun v2c e2c => ?_
  refine r_andMask hrun (g_30 hP hg.cl) (h := ?_)
  refine nx pl.base 48 52 (h := ?_)
  refine reach_gen fun v30 e30 => ?_
  refine w_str64z 72 hrun hg (g_34 hP hg.cl) (by simp only [upd]; exact hB) (h := fun hg => ?_)
  refine nx pl.base 52 56 (h := ?_)
  refine w_stp32 0 hrun hg (g_38 hP hg.cl) (by simp only [upd]; exact hB) (h := fun hg => ?_)
  refine nx pl.base 56 60 (h := ?_)
  refine r_andMask hrun (g_3c hP hg.cl) (h := ?_)
  refine nx pl.base 60 64 (h := ?_)
  refine reach_gen fun v3c e3c => ?_
  refine r_andImm32 hrun (g_40 hP hg.cl) (h := ?_)
  refine nx pl.base 64 68 (h := ?_)
  refine reach_gen fun v40 e40 => ?_
  refine r_andImm32 hrun (g_44 hP hg.cl) (h := ?_)
  refine nx pl.base 68 72 (h := ?_)
  refine reach_gen fun v44 e44 => ?_
  refine r_ubfx32 hrun (g_48 hP hg.cl) (h := ?_)
  refine nx pl.base 72 76 (h := ?_)
  refine reach_gen fun v48 e48 => ?_
  refine r_add32 hrun (g_4c hP hg.cl) (h := ?_)
  refine nx pl.base 76 80 (h := ?_)
  refine reach_gen fun v4c e4c => ?_
  refine w_stp32 8 hrun hg (g_50 hP hg.cl) (by simp only [upd]; exact hB) (h := fun hg => ?_)
  refine nx pl.base 80 84 (h := ?_)
  refine r_add32 hrun (g_54 hP hg.cl) (h := ?_)
  refine nx pl.base 84 88 (h := ?_)
  refine reach_gen fun v54 e54 => ?_
  refine r_add32 hrun (g_58 hP hg.cl) (h := ?_)
  refine nx pl.base 88 92 (h := ?_)
  refine reach_gen fun v58 e58 => ?_
  refine w_stp32 16 hrun hg (g_5c hP hg.cl) (by simp only [upd]; exact hB) (h := fun hg => ?_)
  refine nx pl.base 92 96 (h := ?_)
  refine w_stp32 24 hrun hg (g_60 hP hg.cl) (by simp only [upd]; exact hB) (h := fun hg => ?_)
  refine nx pl.base 96 100 (h := ?_)
  refine r_add32 hrun (g_64 hP hg.cl) (h := ?_)
  refine nx pl.base 100 104 (h := ?_)
  refine reach_gen fun v64 e64 => ?_
  refine w_stp32z 32 hrun hg (g_68 hP hg.cl) (by simp only [upd]; exact hB) (h := fun hg => ?_)
  refine nx pl.base 104 108 (h := ?_)
  refine reach_mono (tail hrun hP hg.cl (by simp only [upd]; exact h1) (by simp only [upd]; exact hB)
      (key_canRead hk hg.2.2 16 16 (by omega)) (canWrite_WI hg.2.2 80 16 (by omega))
      (memOkW_codeLoaded hCL (memOk_write128 hg.2.2 80 (by omega) _))) ?_
  rintro sf ⟨hRet, hCC, hmem⟩
  have hmo : MemOkW (WI (Bof s0)) s0.mem sf.mem := by
    rw [hmem]; exact memOk_write128 hg.2.2 80 (by omega) _
  refine ⟨hRet, hCC, hmo, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [hmem, read8_write128_off _ _ _ _ _ (by norm_num) (by omega), if_pos (by omega),
      show 80 + i - 80 = i by omega, read128_byte _ _ i hi,
      show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, pc_add, read8_notW hg.2.2 (hk _ (by omega)).1]
  · intro j h1 h2
    rw [hmem, read8_write128_off _ _ _ _ _ (by norm_num) (by omega), if_neg (by omega)]
    rcases (by omega : (36 ≤ j ∧ j < 40) ∨ (40 ≤ j ∧ j < 48) ∨ (48 ≤ j ∧ j < 56)) with h | h | h
    · simp (disch := omega) only [read8_write32_off, read8_write64_off, if_pos, if_neg, extract_zero]
    · simp (disch := omega) only [read8_write32_off, read8_write64_off, if_pos, if_neg, extract_zero]
    · simp (disch := omega) only [read8_write32_off, read8_write64_off, if_pos, if_neg, extract_zero]
  · intro j h1 h2
    rw [hmem, read8_write128_off _ _ _ _ _ (by norm_num) (by omega), if_neg (by omega)]
    simp (disch := omega) only [read8_write32_off, read8_write64_off, if_pos, if_neg, extract_zero]
  rw [hmem]
  simp (disch := omega) only [read32_w128_ne, read32_w32, read32_w64_ne, if_pos, if_neg]
  simp only [upd, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceEqDiff, reduceIte, upd_same,
    Nat.reduceAdd, Nat.reduceSub, Kw] at *
  have sw : ∀ x : BitVec 32, (BitVec.setWidth 64 x).toNat = x.toNat := fun x => by
    have := x.isLt; simp [BitVec.toNat_setWidth]; omega
  simp only [sw] at e0c e14 e18 e1c e48
  have K0l := (s0.mem.read32 (Kof s0 + 0#64)).isLt
  have K1l := (s0.mem.read32 (Kof s0 + 4#64)).isLt
  have K2l := (s0.mem.read32 (Kof s0 + 8#64)).isLt
  have K3l := (s0.mem.read32 (Kof s0 + 12#64)).isLt
  generalize (s0.mem.read32 (Kof s0 + 0#64)).toNat = K0 at *
  generalize (s0.mem.read32 (Kof s0 + 4#64)).toNat = K1 at *
  generalize (s0.mem.read32 (Kof s0 + 8#64)).toNat = K2 at *
  generalize (s0.mem.read32 (Kof s0 + 12#64)).toNat = K3 at *
  obtain ⟨b0, b1, b2, b3, b4, -⟩ := init_limbs K0 K1 K2 K3 K0l K1l K2l K3l
  have f0c := toNat_eq_of e0c
  have f14 := toNat_eq_of e14
  have f18 := toNat_eq_of e18
  have f1c := toNat_eq_of e1c
  have f24 := toNat_eq_of e24
  have f2c := toNat_eq_of e2c
  have f30 := toNat_eq_of e30
  have f3c := toNat_eq_of e3c
  have f40 := toNat_eq_of e40
  have f44 := toNat_eq_of e44
  have f48 := toNat_eq_of e48
  have g14 : v14.toNat % 2 ^ 32 = iR0 K0 := by simp only [iR0]; omega
  have g24 : v24.toNat % 4294967296 = (K0 / 2 ^ 26 + K1 * 2 ^ 6) % 2 ^ 26 := by omega
  have g30 : v30.toNat % 4294967296 = (K1 / 2 ^ 20 + K2 * 2 ^ 12) % 2 ^ 26 := by omega
  have g3c : v3c.toNat % 4294967296 = (K2 / 2 ^ 14 + K3 * 2 ^ 18) % 2 ^ 26 := by omega
  have g2c : v2c.toNat % 4294967296 = iR1 K0 K1 := by
    have := and_lt32 (v24.toNat % 4294967296) 4294967043 (by omega)
    rw [f2c, iR1, ← g24]; omega
  have g40 : v40.toNat % 4294967296 = iR2 K1 K2 := by
    have := and_lt32 (v30.toNat % 4294967296) 4294951167 (by omega)
    rw [f40, iR2, ← g30]; omega
  have g44 : v44.toNat % 4294967296 = iR3 K2 K3 := by
    have := and_lt32 (v3c.toNat % 4294967296) 4293935103 (by omega)
    rw [f44, iR3, ← g3c]; omega
  have g48 : v48.toNat % 2 ^ 32 = iR4 K3 := by simp only [iR4]; omega
  refine ⟨w32_of _ _ g14, w32_of _ _ g2c, w32_of _ _ g40, w32_of _ _ g44, w32_of _ _ g48, ?_, ?_, ?_, ?_⟩
  · rw [e4c]; exact s5 _ _ g2c (by omega)
  · rw [e54]; exact s5 _ _ g40 (by omega)
  · rw [e58]; exact s5 _ _ g44 (by omega)
  · rw [e64]; exact s5 _ _ g48 (by omega)

end Poly1305BoringsslV2.GoalInit
end

section
/-! # `CRYPTO_poly1305_init` meets `initSpec Rep`: separation-logic glue and the representation -/

namespace Poly1305BoringsslV2.GoalInit

open Arm64 Arm64.Obj Poly1305Boringssl Poly1305Boringssl.ProofV2

/-! ## `modHeap` over a general written region -/

theorem modHeap_matchesW {W : BitVec 64 → Prop} {m0 m : Memory} {h : Heap} (hm : h.Matches m0)
    (hok : MemOkW W m0 m) (hW : ∀ a, W a → ∃ b, h.phys a = some (.rw b)) :
    (modHeap h m).Matches m := by
  have perm_eq : ∀ a, m.perm a = m0.perm a := by
    intro a
    by_cases w : W a
    · rw [(hok.2 a w).1, (hok.2 a w).2.2.2]
    · exact perm_notW hok w
  have anon_eq : ∀ a, m.isAnon a = m0.isAnon a := by
    intro a
    by_cases w : W a
    · exact (hok.2 a w).2.2.1
    · simp [Memory.isAnon, hok.1 a w]
  refine ⟨fun a c hc => ?_, hm.2.1, fun a ha => ?_⟩
  · have hca := hm.1 a
    simp only [modHeap] at hc
    by_cases w : W a
    · obtain ⟨b, hb⟩ := hW a w
      rw [hb] at hc; simp only [modCell] at hc; cases hc
      exact ⟨rfl, (hok.2 a w).1, (hok.2 a w).2.1⟩
    · have hcell := hok.1 a w
      have r8 : m.read8 a = m0.read8 a := by simp [Memory.read8, hcell]
      have pm : m.perm a = m0.perm a := by simp [Memory.perm, hcell]
      have lz : m.isLazyFree a = m0.isLazyFree a := by simp [Memory.isLazyFree, hcell]
      rcases e : h.phys a with _ | c'
      · rw [e] at hc; cases hc
      · rw [e] at hc
        have := hca c' e
        rcases c' with b | b | b | _ | _ <;> simp only [modCell] at hc <;> cases hc <;>
          simp only [r8, pm, lz] at this ⊢ <;> first | exact this | exact ⟨trivial, this.2⟩
  · have := hm.2.2 a ha
    rw [perm_eq, anon_eq]; exact this

theorem modHeap_frameW {W : BitVec 64 → Prop} {m0 mF : Memory} {h1 h2 : Heap} (hd : h1.Disjoint h2)
    (hm : (h1.union h2).Matches m0) (hok : MemOkW W m0 mF)
    (wdom : ∀ a, W a → ∃ b, h1.phys a = some (.rw b)) : modHeap h2 mF = h2 := by
  apply Heap.ext
  · funext a
    simp only [modHeap]
    rcases e : h2.phys a with _ | ⟨b | b | b | _ | _⟩ <;> try rfl
    have h1a : h1.phys a = none := by
      rcases hd.1 a with z | z | ⟨c, z1, z2⟩
      · exact z
      · rw [e] at z; cases z
      · rw [e] at z2; cases z2
    have nw : ¬ W a := fun w => by
      obtain ⟨c, hc⟩ := wdom a w; rw [h1a] at hc; cases hc
    have := hm.1 a _ (cell_union_right_rw hd e)
    simp only [modCell, read8_notW hok nw, this.1]
  all_goals rfl

theorem empty_disjoint (h : Heap) : Heap.empty.Disjoint h := by
  refine ⟨fun _ => Or.inl rfl, fun _ _ => Or.inl rfl, fun _ _ => Or.inl rfl, ?_, fun _ => Or.inl rfl⟩
  intro _ _ _ _ e
  rcases e with ⟨e, _⟩ | ⟨_, e⟩ <;> cases e

/-! ## Byte lists -/

theorem leBytesToNum_cons (b : BitVec 8) (L : List (BitVec 8)) :
    leBytesToNum (b :: L) = b.toNat + 256 * leBytesToNum L := rfl

theorem leBytesToNum_append (a b : List (BitVec 8)) :
    leBytesToNum (a ++ b) = leBytesToNum a + 256 ^ a.length * leBytesToNum b := by
  induction a with
  | nil => simp [leBytesToNum]
  | cons x a ih =>
    rw [List.cons_append, leBytesToNum_cons, leBytesToNum_cons, ih, List.length_cons, Nat.pow_succ]
    ring

theorem leBytesToNum_take16 (L : List (BitVec 8)) (h : 16 ≤ L.length) :
    leBytesToNum (L.take 16) = u32At L 0 + 2 ^ 32 * u32At L 4 + 2 ^ 64 * u32At L 8 + 2 ^ 96 * u32At L 12 := by
  rw [show (16 : Nat) = 4 + (4 + (4 + 4)) from rfl, List.take_add, List.take_add, List.take_add]
  simp only [List.drop_drop, Nat.reduceAdd]
  rw [leBytesToNum_append, leBytesToNum_append, leBytesToNum_append]
  simp only [u32At, List.drop_zero, List.length_take, List.length_drop]
  rw [show min 4 L.length = 4 by omega, show min 4 (L.length - 4) = 4 by omega,
    show min 4 (L.length - 8) = 4 by omega]
  ring

theorem leBytesToNum_zero : ∀ (L : List (BitVec 8)), (∀ i (hi : i < L.length), L[i] = 0#8) →
    leBytesToNum L = 0
  | [], _ => rfl
  | b :: L, h => by
    have h0 : b = 0#8 := h 0 (by simp)
    rw [leBytesToNum_cons, leBytesToNum_zero L fun i hi => h (i + 1) (by simp; omega), h0]
    rfl

/-! ## The representation predicate after the run -/

theorem bof_eq (s0 : State) : Bof s0 = X0 s0 + BitVec.ofNat 64 ((64 - (X0 s0).toNat % 64) % 64) := by
  unfold Bof
  rw [show (2 ^ 32 - (X0 s0).toNat % 2 ^ 32) % 2 ^ 32 % 64 = (64 - (X0 s0).toNat % 64) % 64 by omega]

set_option maxHeartbeats 1000000 in
theorem rep_post {s0 sf : State} {st key : List (BitVec 8)} (hl : st.length = 512) (hkl : key.length = 32)
    (hP : InitPost s0 sf)
    (hkey : ∀ i (hi : i < 32), s0.mem.read8 (Kof s0 + BitVec.ofNat 64 i) = key[i]'(by omega)) :
    ((List.range st.length).map fun j => sf.mem.read8 (X0 s0 + BitVec.ofNat 64 j)).length = 512 ∧
    Rep (X0 s0) ((List.range st.length).map fun j => sf.mem.read8 (X0 s0 + BitVec.ofNat 64 j)) key [] := by
  obtain ⟨-, -, -, hK, hZ1, hZ2, w0, w4, w8, w12, w16, w20, w24, w28, w32⟩ := hP
  generalize hst' : (List.range st.length).map (fun j => sf.mem.read8 (X0 s0 + BitVec.ofNat 64 j)) = st'
  have hl' : st'.length = 512 := by rw [← hst']; simp [hl]
  have hget : ∀ j (hj : j < st'.length), st'[j] = sf.mem.read8 (X0 s0 + BitVec.ofNat 64 j) := by
    intro j hj; subst hst'; simp
  refine ⟨hl', ?_⟩
  obtain ⟨off, hoff⟩ : ∃ off, off = (64 - (X0 s0).toNat % 64) % 64 := ⟨_, rfl⟩
  have hoff63 : off < 64 := by omega
  have hB : Bof s0 = X0 s0 + BitVec.ofNat 64 off := by rw [bof_eq, hoff]
  have Slen : (st'.drop off).length = 512 - off := by simp [hl']
  have Sget : ∀ k (hk : k < (st'.drop off).length),
      (st'.drop off)[k] = sf.mem.read8 (Bof s0 + BitVec.ofNat 64 k) := by
    intro k hk
    rw [List.getElem_drop, hget _ (by omega), hB, pc_add]
  have Sw : ∀ c, c + 4 ≤ 96 → u32At (st'.drop off) c = (sf.mem.read32 (Bof s0 + BitVec.ofNat 64 c)).toNat :=
    fun c hc => (word_eq (by omega) fun k hk => (Sget (c + k) (by omega)).symm).symm
  have Sz : ∀ c, 36 ≤ c → c + 4 ≤ 56 → u32At (st'.drop off) c = 0 := by
    intro c h1 h2
    rw [u32At_eq _ c (by omega), Sget c (by omega), Sget (c + 1) (by omega), Sget (c + 2) (by omega),
      Sget (c + 3) (by omega), hZ1 c h1 (by omega), hZ1 (c + 1) (by omega) (by omega),
      hZ1 (c + 2) (by omega) (by omega), hZ1 (c + 3) (by omega) (by omega)]
    rfl
  have kw : ∀ c, c + 4 ≤ 32 → Kw s0 c = u32At key c := fun c hc =>
    word_eq (by omega) fun k hk => hkey (c + k) (by omega)
  obtain ⟨b0, b1, b2, b3, b4, hval⟩ := init_limbs (Kw s0 0) (Kw s0 4) (Kw s0 8) (Kw s0 12)
    (BitVec.isLt _) (BitVec.isLt _) (BitVec.isLt _) (BitVec.isLt _)
  have T : ∀ c, c + 4 ≤ 56 → u32At ((st'.drop off).take 56) c = u32At (st'.drop off) c :=
    fun c hc => u32At_take _ 56 c hc
  have hR : ∀ i, i ≤ 4 → rLimb (st'.drop off) i = (sf.mem.read32 (Bof s0 + BitVec.ofNat 64 (4 * i))).toNat :=
    fun i hi => Sw (4 * i) (by omega)
  unfold Rep; dsimp only
  rw [← hoff]
  refine ⟨hl', hkl, ⟨by simp [Slen]; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [rLimb, T 0 (by omega)]; rw [Sw 0 (by omega), w0]; exact b0
  · simp only [rLimb, T 4 (by omega)]; rw [Sw 4 (by omega), w4]; exact b1
  · simp only [rLimb, T 8 (by omega)]; rw [Sw 8 (by omega), w8]; exact b2
  · simp only [rLimb, T 12 (by omega)]; rw [Sw 12 (by omega), w12]; exact b3
  · simp only [rLimb, T 16 (by omega)]; rw [Sw 16 (by omega), w16]; exact b4
  · intro i h1 h2
    simp only [rLimb, sLimb]
    rw [T _ (by omega), T _ (by omega), Sw _ (by omega), Sw _ (by omega)]
    interval_cases i
    · rw [w20, w4]
    · rw [w24, w8]
    · rw [w28, w12]
    · rw [w32, w16]
  · simp only [hLimb, T 36 (by omega), Sz 36 (by omega) (by omega)]; norm_num
  · intro i h1 h2
    simp only [hLimb]; rw [T _ (by omega), Sz _ (by omega) (by omega)]; norm_num
  · simp only [limbVal]
    rw [hR 0 (by omega), hR 1 (by omega), hR 2 (by omega), hR 3 (by omega), hR 4 (by omega)]
    simp only [Nat.mul_zero, Nat.mul_one, Nat.reduceMul]
    rw [w0, w4, w8, w12, w16, hval, leBytesToNum_take16 key (by omega), kw 0 (by omega),
      kw 4 (by omega), kw 8 (by omega), kw 12 (by omega)]
  · rw [leBytesToNum_zero]
    · rfl
    · intro i hi
      simp only [List.length_take, List.length_drop] at hi
      rw [List.getElem_take, List.getElem_drop, Sget _ (by omega), hZ2 _ (by omega) (by omega)]
  · simp
  · apply List.ext_getElem
    · simp [hkl]; omega
    · intro i h1 h2
      simp only [List.length_drop, hkl] at h2
      simp only [List.getElem_take, List.getElem_drop]
      rw [hget _ (by omega), ← hkey (16 + i) (by omega), ← hK i (by omega), hB, pc_add]
  · simp only [limbVal, hLimb]
    rw [Sz 36 (by omega) (by omega), Sz 40 (by omega) (by omega), Sz 44 (by omega) (by omega),
      Sz 48 (by omega) (by omega), Sz 52 (by omega) (by omega)]
    simp [accumulate]

/-! ## The contract -/

theorem fnAddr_init (pl : Placement) :
    Poly1305BoringsslV2.boringsslPoly1305Lib.fnAddr pl "CRYPTO_poly1305_init" = pl.base + 0#64 := rfl

set_option maxHeartbeats 1000000 in
theorem goal : Poly1305BoringsslV2.initOk Poly1305BoringsslV2.Rep := by
  refine ⟨by decide, ?_⟩
  intro pl hP x R s0 hpc hrun hpre hal hCL
  obtain ⟨st, key⟩ := x
  change (prog pl).CodeLoaded s0.mem at hCL
  obtain ⟨H, hH, hm⟩ := hpre
  obtain ⟨h1, h2, hd12, rfl, hpre1, hR⟩ := hH
  obtain ⟨g1, g23, dg, rfl, ⟨rfl, hφ⟩, hrest⟩ := hpre1
  obtain ⟨q1, q3, d2, rfl, hq1, hq3⟩ := hrest
  obtain ⟨hl, hkl⟩ := hφ
  have cS : ∀ j (hj : j < 512), (Heap.empty.union (q1.union q3)).phys (X0 s0 + BitVec.ofNat 64 j) =
      some (.rw (st[j]'(by omega))) :=
    fun j hj => cell_union_right_rw dg (cell_union_left (bytes_rw st _ q1 hq1 j (by omega)))
  have cK3 : ∀ i (hi : i < 32), q3.phys (Kof s0 + BitVec.ofNat 64 i) = some (.ro (key[i]'(by omega))) :=
    fun i hi => bytes_ro key _ q3 hq3 i (by omega)
  have cK : ∀ i (hi : i < 32), ((Heap.empty.union (q1.union q3)).union h2).phys (Kof s0 + BitVec.ofNat 64 i) =
      some (.ro (key[i]'(by omega))) :=
    fun i hi => cell_union_left (cell_union_right_ro dg (cell_union_right_ro d2 (cK3 i hi)))
  have Wq1 : ∀ a, WI (Bof s0) a → ∃ j, j < 512 ∧ a = X0 s0 + BitVec.ofNat 64 j := by
    intro a w
    obtain ⟨e, ht⟩ := inRegion_eq w
    refine ⟨(64 - (X0 s0).toNat % 64) % 64 + (a - Bof s0).toNat, by omega, ?_⟩
    rw [← pc_add, ← bof_eq]; exact e
  have wdom : ∀ a, WI (Bof s0) a → ∃ b, (Heap.empty.union (q1.union q3)).phys a = some (.rw b) := by
    intro a w
    obtain ⟨j, hj, rfl⟩ := Wq1 a w
    exact ⟨_, cS j hj⟩
  have hW : ∀ a, WI (Bof s0) a → s0.mem.perm a = some Perm.rw ∧ s0.mem.isLazyFree a = false := by
    intro a w
    obtain ⟨b, hb⟩ := wdom a w
    have := hm.1 a _ (cell_union_left hb)
    exact ⟨this.2.1, this.2.2⟩
  have hk : KeyR s0 := by
    intro i hi
    have hmK := hm.1 _ _ (cK i hi)
    refine ⟨fun w => ?_, hmK.2.1, hmK.2.2⟩
    obtain ⟨j, hj, e⟩ := Wq1 _ w
    have c1 := bytes_rw st _ q1 hq1 j (by omega)
    rw [← e] at c1
    rcases d2.1 (Kof s0 + BitVec.ofNat 64 i) with z | z | ⟨b, z1, z2⟩
    · rw [c1] at z; cases z
    · rw [cK3 i hi] at z; cases z
    · rw [c1] at z1; cases z1
  obtain ⟨sf, hsteps, hpost⟩ := run hrun (hpc.trans (fnAddr_init pl)) hP hCL hW hk
  refine ⟨sf, hsteps, Or.inl ⟨hpost.1, hpost.2.1, ?_⟩⟩
  have hok := hpost.2.2.1
  have hpure := rep_post hl hkl hpost (fun i hi => (hm.1 _ _ (cK i hi)).1)
  have h2eq := modHeap_frameW hd12 hm hok wdom
  have D := modHeap_disjoint hd12 sf.mem
  have D2 := modHeap_disjoint d2 sf.mem
  rw [modHeap_ro key _ q3 sf.mem hq3] at D2
  rw [h2eq, modHeap_union, modHeap_empty, empty_union, modHeap_union, modHeap_ro key _ q3 sf.mem hq3] at D
  refine ⟨modHeap ((Heap.empty.union (q1.union q3)).union h2) sf.mem, ?_,
    modHeap_matchesW hm hok fun a w => by
      obtain ⟨b, hb⟩ := wdom a w; exact ⟨b, cell_union_left hb⟩⟩
  rw [modHeap_union, h2eq, modHeap_union, modHeap_empty, empty_union, modHeap_union,
    modHeap_ro key _ q3 sf.mem hq3]
  refine ⟨_, h2, D, rfl, ?_, hR⟩
  refine ⟨modHeap q1 sf.mem, q3, D2, rfl, ?_, hq3⟩
  exact ⟨_, Heap.empty, modHeap q1 sf.mem, empty_disjoint _, (empty_union _).symm, ⟨rfl, hpure⟩,
    modHeap_bytes st _ q1 sf.mem hq1⟩

end Poly1305BoringsslV2.GoalInit

namespace Poly1305BoringsslV2

theorem chk_initOk_rep : initOk Rep := GoalInit.goal

end Poly1305BoringsslV2

end

theorem solution : Poly1305BoringsslV2.initOk Poly1305BoringsslV2.Rep :=
  Poly1305BoringsslV2.chk_initOk_rep
