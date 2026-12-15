-- Prove2me | solution 1 for Q812NF.nz6_all_q837l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T13:34:52.764623+00:00
-- url     : https://prove2.me/submissions/992de0da-e8f2-4b2f-8556-668827d52188

import Std.Tactic.BVDecide
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4
import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2
import Definitions.hex_80.hex_40.Def_Q837L000
import Theorems.hex_fb.hex_88.Thm_Arm64Ct_treach_call
import Theorems.hex_8b.hex_63.Thm_Arm64Ct_treach_done
import Theorems.hex_56.hex_57.Thm_Arm64Ct_treach_step
import Theorems.hex_87.hex_c1.Thm_Q772_Wrote_isRw_q837l
import Theorems.hex_7b.hex_70.Thm_Q772_Wrote_mono_q837l
import Theorems.hex_27.hex_4b.Thm_Q772_Wrote_trans_q837l
import Theorems.hex_de.hex_6f.Thm_Q772_Wrote_w64_q837l
import Theorems.hex_ae.hex_24.Thm_Q772_code_write64_q837l
import Theorems.hex_e6.hex_23.Thm_Q772_isRw_congr_q837l
import Theorems.hex_44.hex_b0.Thm_Q772_read64_congr_q837l
import Theorems.hex_a2.hex_b7.Thm_Q772_rwN_write64_q837l
import Theorems.hex_b0.hex_86.Thm_Q812CF4_sSt_q837l
import Theorems.hex_92.hex_e0.Thm_Q812Fr2_add_ofNat_add_q837l
import Theorems.hex_cb.hex_2f.Thm_Q812Fr2_len_leBytes32_q837l
import Theorems.hex_58.hex_95.Thm_Q812Fr2_len_leBytes64_q837l
import Theorems.hex_34.hex_e9.Thm_Q812Fr2_toNat_add_ofNat_q837l
import Theorems.hex_cd.hex_b8.Thm_Q812L2_stJ_q837l
import Theorems.hex_4e.hex_52.Thm_Q812L2_stR_q837l
import Theorems.hex_67.hex_a1.Thm_Q812L2_x_addi_q837l

section
-- module Solutions.Q837L.Q772.Common
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
/-!
# q771: determinism, runs, instruction fetch (copied from q770)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

/-! ## Instruction fetch from `ImageLoaded` -/

theorem len_fileBytes (o n : Nat) : (fileBytes o n).length = n := by
  simp [fileBytes]

theorem getD_fileBytes (o n i : Nat) (h : i < n) :
    (fileBytes o n).getD i 0#8 = scriptElfAt (o + i) := by
  unfold fileBytes
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
  rfl

theorem code_of_loaded {s : State} (h : ImageLoaded s) : Code s.mem := by
  intro i hi
  have hr : (scriptImg.segments[1]'(by decide +kernel)) ∈ scriptImg.segments := List.getElem_mem _
  have hb : (scriptImg.segments[1]'(by decide +kernel)).bytes = fileBytes 0 0xe000 := rfl
  have := h.1 _ hr rfl i (by rw [hb, len_fileBytes]; exact hi)
  refine ⟨this.1, ?_⟩
  rw [hb, getD_fileBytes _ _ _ hi, Nat.zero_add] at this
  exact this.2.2

end Q772
end

section
-- module Solutions.Q837L.Q772.Mem
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
/-!
# q771: reads over writes, and what writes keep
-/

open Arm64 ChachaPolyCt

namespace Q772

theorem toNat_add_of (x : BitVec 64) (i : Nat) (h : x.toNat + i < 2 ^ 64) :
    (x + BitVec.ofNat 64 i).toNat = x.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega),
    Nat.mod_eq_of_lt h]

/-! ## `frame` and `bound` -/


theorem perm_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).perm x = m.perm x := by
  unfold Mem.perm Mem.write8
  by_cases h : x = a
  · subst h
    simp only [if_true]
    rcases m.cells x with _ | ⟨_ | ⟨p, w⟩, c⟩ <;> rfl
  · simp only [if_neg h]

theorem read8_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).read8 x = if x = a then v else m.read8 x := by
  unfold Mem.read8 Mem.write8
  by_cases h : x = a <;> simp [h]

/-- The permissions, VM metadata and bytes `x` of a write elsewhere. -/
theorem vmMeta_write8_ne (m : Memory) (a x : BitVec 64) (v : BitVec 8) (h : x ≠ a) :
    (m.write8 a v).vmMeta x = m.vmMeta x := by
  unfold Mem.vmMeta Mem.write8
  simp only [if_neg h]

theorem allPerm_rw (m : Memory) (p : Option Perm → Bool) (hp : p (some Perm.rw) = true) :
    ∀ n (a : BitVec 64), RwN m a n → m.allPerm p a n = true := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro a h
    unfold Mem.allPerm
    have h0 : IsRw m a := by simpa using h 0 (by omega)
    rw [h0.1, hp, ih]
    · rfl
    intro i hi
    have := h (i + 1) (by omega)
    rwa [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
      ← BitVec.ofNat_add, Nat.add_comm 1 i]

theorem allMeta_rw (m : Memory) :
    ∀ n (a : BitVec 64), RwN m a n → m.allMetaReadable a n = true := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro a h
    unfold Mem.allMetaReadable
    have h0 : IsRw m a := by simpa using h 0 (by omega)
    rw [h0.2, ih]
    · rfl
    intro i hi
    have := h (i + 1) (by omega)
    rwa [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
      ← BitVec.ofNat_add, Nat.add_comm 1 i]

theorem canRead_rw {m : Memory} {a : BitVec 64} {n : Nat} (h : RwN m a n) :
    m.canRead a n = true := by
  unfold Mem.canRead
  rw [allPerm_rw m _ (by decide) n a h, allMeta_rw m n a h]
  rfl

theorem canWrite_rw {m : Memory} {a : BitVec 64} {n : Nat} (h : RwN m a n) :
    m.canWrite a n = true := by
  unfold Mem.canWrite
  exact allPerm_rw m _ (by decide) n a h



theorem ne_of_off {x a : BitVec 64} {n i : Nat} (h : Off x a n) (hi : i < n) (hn : n ≤ 2 ^ 64) :
    x ≠ a + BitVec.ofNat 64 i := by
  intro e
  unfold Off at h
  rw [e, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)] at h
  omega

theorem read8_write64_off (m : Memory) (a x : BitVec 64) (v : BitVec 64) (h : Off x a 8) :
    (m.write64 a v).read8 x = m.read8 x := by
  unfold Mem.write64
  simp only [read8_write8]
  rw [if_neg (ne_of_off h (i := 7) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 6) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 5) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 4) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 3) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 2) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 1) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 0) (by omega) (by omega))]

theorem bytes64 (v : BitVec 64) :
    v.extractLsb' 56 8 ++ v.extractLsb' 48 8 ++ v.extractLsb' 40 8 ++ v.extractLsb' 32 8 ++ v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h1 : i < 8
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  by_cases h2 : i < 16
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  by_cases h3 : i < 24
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  by_cases h4 : i < 32
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  by_cases h5 : i < 40
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  by_cases h6 : i < 48
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  by_cases h7 : i < 56
  · simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
    congr 1; omega
  simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
  congr 1; omega

theorem read64_write64_same (m : Memory) (a v : BitVec 64) : (m.write64 a v).read64 a = v := by
  unfold Mem.read64 Mem.write64
  simp (config := { decide := true }) only [read8_write8, BitVec.add_right_inj, if_true, if_false]
  exact bytes64 v

theorem read64_write64_apart (m : Memory) (a x v : BitVec 64) (h : Apart x 8 a 8) :
    (m.write64 a v).read64 x = m.read64 x :=
  read64_congr_q837l (P := fun y => Off y a 8) (fun y hy => read8_write64_off m a y v hy) x h

end Q772
end

section
-- module Solutions.Q837L.Q772.Exec
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
/-!
# q771: lockstep symbolic execution of two runs

`Reach k s₀ S Q`: the two states `S false`, `S true` run, with the same effect trace `tr` (free of
`.varTime`), to states satisfying `Q`, passing through no stop state of the calls entered at `s₀`.
Both relational and functional clauses of a `CtRun` follow (`ctTraceEquiv_of_clean`).
-/

open Arm64 ChachaPolyCt

namespace Q772

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

theorem clean_nil : Clean [] := fun _ h => (List.not_mem_nil h).elim

theorem clean_read (a : BitVec 64) (n : Nat) : Clean [.memRead a n] := by
  intro e h; simp at h; subst h; rfl

theorem clean_read2 (a b : BitVec 64) (n m : Nat) : Clean [.memRead a n, .memRead b m] := by
  intro e h; simp at h; rcases h with rfl | rfl <;> rfl

theorem clean_write2 (a b : BitVec 64) (n m : Nat) : Clean [.memWrite a n, .memWrite b m] := by
  intro e h; simp at h; rcases h with rfl | rfl <;> rfl

/-! ## Register-only and control-flow instructions -/

theorem exec_adrp (s : State) (d : BitVec 5) (off pcv v : BitVec 64) (hd : (d == 31#5) = false)
    (hpc : s.pc = pcv) (h : (pcv &&& 0xfffffffffffff000#64) + off = v) :
    execInstPure (.adr true (.gpr d) off) s
      = { s with regs := s.regs.write d v, pc := s.pc + 4#64 } := by
  subst hpc; subst h
  simp only [execInstPure, CpuState.writeReg64, CpuState.advancePC, hd, if_true,
    Bool.false_eq_true, if_false]

/-! ## Loads and stores -/

theorem exec_ldr (s : State) (w : Width) (sz : MemWidth) (d : BitVec 5) (addr : AddrMode)
    (ea v : BitVec 64) (hd : (d == 31#5) = false) (hal : checkAddrSPAligned s addr = true)
    (hea : evalAddrMode s addr = (ea, none)) (hr : s.mem.canRead ea sz.bytes = true)
    (hv : ldVal w (s.mem.readSized sz false ea) = v) :
    execInstPure (.ldr w sz false (.gpr d) addr) s
      = { s with regs := s.regs.write d v, pc := s.pc + 4#64 } := by
  subst hv
  simp only [execInstPure, execLdr, hal, hea, hr, Bool.not_true, Bool.false_eq_true, if_false]
  cases w <;> simp [ldVal, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd]

theorem eff_ldr (s s' : State) (w : Width) (sz : MemWidth) (rt : Reg) (addr : AddrMode)
    (ea : BitVec 64) (hdit : s.dit = true) (hal : checkAddrSPAligned s addr = true)
    (hea : (evalAddrMode s addr).1 = ea) (hr : s.mem.canRead ea sz.bytes = true) :
    instEffects s s' (.ldr w sz false rt addr) = [.memRead ea sz.bytes] := by
  simp only [instEffects, hdit, isDitCovered, Bool.and_true, if_true, instEffectsBase, hal, hea,
    hr, Bool.not_true, Bool.false_eq_true, if_false]

end Q772
end

section
-- module Solutions.Q837L.Q772.Wrote
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
open Arm64 ChachaPolyCt

namespace Q772

theorem Wrote.refl (A : BitVec 64 → Prop) (m : Memory) : Wrote A m m :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

theorem Wrote.rwN {A : BitVec 64 → Prop} {m m' : Memory} (h : Wrote A m m') {x : BitVec 64}
    {n : Nat} (hx : RwN m x n) : RwN m' x n := fun i hi => h.isRw_q837l (hx i hi)

theorem vmMeta_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) (h : IsRw m a) :
    (m.write8 a v).vmMeta x = m.vmMeta x := by
  by_cases e : x = a
  · subst e
    obtain ⟨hp, hr⟩ := h
    unfold Mem.perm at hp
    unfold Mem.metaReadable at hr
    unfold Mem.vmMeta Mem.write8
    simp only [if_true]
    rcases hc : m.cells x with _ | ⟨_ | ⟨p, w⟩, b⟩ <;> rw [hc] at hp hr <;> simp at hp
    simp only [Option.some.injEq]
    have : w.lazyFree = false := by
      simp only [VmMeta.readable, Bool.not_eq_true'] at hr
      exact hr
    show { w with lazyFree := false } = w
    rw [← this]
  · exact vmMeta_write8_ne m a x v e

theorem Wrote.w8 {A : BitVec 64 → Prop} {m : Memory} {a : BitVec 64} (v : BitVec 8) (ha : A a)
    (h : IsRw m a) : Wrote A m (m.write8 a v) :=
  ⟨fun x => perm_write8 m a x v, fun x => vmMeta_write8 m a x v h, fun x hx => by
    rw [read8_write8, if_neg]
    intro e; exact hx (e ▸ ha)⟩

theorem Wrote.next {A : BitVec 64 → Prop} {m m' : Memory} {a : BitVec 64} {n i : Nat}
    (w : Wrote A m m') (ha : InSet A a n) (h : RwN m a n) (hi : i < n) (v : BitVec 8) :
    Wrote A m (m'.write8 (a + BitVec.ofNat 64 i) v) :=
  w.trans_q837l (Wrote.w8 v (ha i hi) (w.isRw_q837l (h i hi)))

theorem Wrote.w32 {A : BitVec 64 → Prop} {m : Memory} {a : BitVec 64} (v : BitVec 32)
    (ha : InSet A a 4) (h : RwN m a 4) : Wrote A m (m.write32 a v) := by
  unfold Mem.write32
  exact ((((Wrote.refl A m).next ha h (i := 0) (by omega) _).next ha h (i := 1) (by omega) _).next
    ha h (i := 2) (by omega) _).next ha h (i := 3) (by omega) _


end Q772
end

section
-- module Solutions.Q837L.Q812.Wrap2
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
/-!
# q812 level 1: `malloc`, `free` and `realloc(NULL, n)` as tail calls

`malloc` and `free` are one `b` to `__libc_malloc_impl` / `__libc_free`; `realloc(NULL, n)` runs
ten instructions of `__libc_realloc` (saving and restoring `x29 x30 x21 x22` on the stack) and
branches to `__libc_malloc_impl` with `x0 = n`. Each contract follows from the callee's contract
(`minv_mallocImplOk_v2`, `minv_libcFreeOk_v2`) applied to the state at the tail branch's target.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q812W2

/-! ## A tail call in lockstep -/

/-! ## Steps before the tail branch -/

/-! ## Return sites -/

/-! ## A state with only its program counter changed -/

/-! ## `malloc` -/

/-! ## `free` -/

/-! ## `realloc(NULL, n)`: the ten instructions before the tail branch -/

theorem addWC_add (x y : BitVec 64) : (AddWithCarry64 x y false).1 = x + y := by
  show ((0#65 + (y.zeroExtend 65 + x.zeroExtend 65)).truncate 64) = x + y
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  have := y.isLt
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_ofNat]
  omega

theorem e_nil (u u' : State) (i : Instr) (hd : u.dit = true) (hcov : isDitCovered i = true)
    (hb : instEffectsBase u u' i = []) : instEffects u u' i = [] := by
  unfold instEffects; rw [hd, hcov]; exact hb

theorem x_ldp (u : State) (d1 d2 : BitVec 5) (off : BitVec 64) (hal : u.spAligned = true)
    (hr1 : Q772.RwN u.mem (u.sp + off) 8) (hr2 : Q772.RwN u.mem (u.sp + off + 8#64) 8)
    (h1 : (d1 == 31#5) = false) (h2 : (d2 == 31#5) = false) :
    execInstPure (.ldp .W64 false (.gpr d1) (.gpr d2) (.Offset .sp off)) u
      = { u with regs := ((u.regs.write d1 (u.mem.read64 (u.sp + off))).write d2
          (u.mem.read64 (u.sp + off + 8#64))), pc := u.pc + 4#64 } := by
  have e : evalAddrMode u (.Offset .sp off) = (u.sp + off, none) := by
    simp only [evalAddrMode, CpuState.readReg64]
  simp only [execInstPure, execLdp, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    hal, e, MemWidth.bytes, Q772.canRead_rw hr1,
    Q772.canRead_rw hr2, Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self,
    Mem.readSized, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, h1, h2]

theorem e_ldp (u u' : State) (d1 d2 : BitVec 5) (off : BitVec 64) (hd : u.dit = true)
    (hal : u.spAligned = true)
    (hr1 : Q772.RwN u.mem (u.sp + off) 8) (hr2 : Q772.RwN u.mem (u.sp + off + 8#64) 8) :
    instEffects u u' (.ldp .W64 false (.gpr d1) (.gpr d2) (.Offset .sp off))
      = [.memRead (u.sp + off) 8, .memRead (u.sp + off + 8#64) 8] := by
  have e : (evalAddrMode u (.Offset .sp off)).1 = u.sp + off := by
    simp only [evalAddrMode, CpuState.readReg64]
  simp only [instEffects, hd, isDitCovered, if_true, instEffectsBase,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    hal, e, pairMemWidth, MemWidth.bytes, Q772.canRead_rw hr1, Q772.canRead_rw hr2,
    Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

theorem x_ldpPost (u : State) (off : BitVec 64) (hal : u.spAligned = true)
    (hr1 : Q772.RwN u.mem u.sp 8) (hr2 : Q772.RwN u.mem (u.sp + 8#64) 8) :
    execInstPure (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp off)) u
      = { u with regs := ((u.regs.write 29 (u.mem.read64 u.sp)).write 30
          (u.mem.read64 (u.sp + 8#64))), sp := u.sp + off, pc := u.pc + 4#64 } := by
  have e : evalAddrMode u (.PostIndex .sp off) = (u.sp, some (.sp, u.sp + off)) := by
    simp only [evalAddrMode, CpuState.readReg64]
  simp only [execInstPure, execLdp, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    hal, e, MemWidth.bytes, Q772.canRead_rw hr1,
    Q772.canRead_rw hr2, Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self,
    Mem.readSized, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]
  rfl

theorem e_ldpPost (u u' : State) (off : BitVec 64) (hd : u.dit = true)
    (hal : u.spAligned = true)
    (hr1 : Q772.RwN u.mem u.sp 8) (hr2 : Q772.RwN u.mem (u.sp + 8#64) 8) :
    instEffects u u' (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp off))
      = [.memRead u.sp 8, .memRead (u.sp + 8#64) 8] := by
  have e : (evalAddrMode u (.PostIndex .sp off)).1 = u.sp := by
    simp only [evalAddrMode, CpuState.readReg64]
  simp only [instEffects, hd, isDitCovered, if_true, instEffectsBase,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    hal, e, pairMemWidth, MemWidth.bytes, Q772.canRead_rw hr1, Q772.canRead_rw hr2,
    Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

/-! ## The states of the prefix -/

theorem al16 (x : BitVec 64) (h : x.toNat % 16 = 0) : (x &&& 15#64) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  show x.toNat &&& (2 ^ 4 - 1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact h

theorem spAl (u : State) (h : u.sp.toNat % 16 = 0) : u.spAligned = true := by
  unfold CpuState.spAligned
  rw [show (0b1111#64 : BitVec 64) = 15#64 from rfl, al16 _ h]
  rfl

/-! ## What the stack writes keep -/

theorem mr_of {m m' : Memory} {x : BitVec 64} (hp : m'.perm x = m.perm x)
    (hv : m'.vmMeta x = m.vmMeta x) (hx : m.metaReadable x = true) : m'.metaReadable x = true := by
  unfold Mem.metaReadable at hx ⊢
  unfold Mem.perm at hp
  unfold Mem.vmMeta at hv
  rcases h1 : m.cells x with _ | ⟨_ | ⟨p, v⟩, b⟩ <;>
    rcases h2 : m'.cells x with _ | ⟨_ | ⟨p', v'⟩, b'⟩ <;>
    rw [h1] at hx hp hv <;> rw [h2] at hp hv <;> simp at hp hv ⊢
  simp only [] at hx
  rw [hv]; exact hx

/-! ## `realloc(NULL, n)` -/

end Q812W2
end

section
-- module Solutions.Q837L.Q812.Calloc1
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
/-!
# q812 `calloc`: stepping tools

One instruction of `calloc` (`0x100b238`–`0x100b318`), of the `malloc` stub, or of the leaf
`__malloc_allzerop` (`0x100cbb4`–`0x100cd20`), the same in both runs, inside a `calloc` call
entered at `s` (whose return addresses lie below `0x100b238`).

`RV E u X v dom ps`: the state `u` of the leaf `__malloc_allzerop` entered at `E`: at `X`, with
the registers of `dom` holding `v`, the flags `ps` (when known), and memory, stack pointer and
the registers above `x18` as at `E`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q812C

/-! ## One step inside `calloc` -/

/-! ## Register files -/

theorem rd_wr (rf : RegFile) (i j : BitVec 5) (v : BitVec 64) :
    (rf.write i v).read j = if j = i then v else rf.read j := rfl

/-! ## The leaf's states -/

end Q812C

namespace Q812C

/-! ## Flags of a subtraction -/

theorem fsub64_z (x y : BitVec 64) : (fsub64 x y).z = decide (x = y) := by
  unfold fsub64 AddWithCarry64
  simp only
  by_cases h : x = y
  · subst h; simp
    bv_omega
  · simp [h]
    bv_omega

theorem fsub64_c (x y : BitVec 64) : (fsub64 x y).c = decide (y.toNat ≤ x.toNat) := by
  unfold fsub64 AddWithCarry64
  simp only [BitVec.msb_eq_decide]
  simp
  bv_omega

theorem se33 (x : BitVec 64) (hx : x.toNat < 2^31) :
    (BitVec.signExtend 33 (BitVec.setWidth 32 x)).toNat = x.toNat := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false]
  · simp; omega
  · rw [BitVec.msb_eq_decide]; simp; omega

theorem fsub32_ge (x y : BitVec 64) (hx : x.toNat < 2^31) (hy : y.toNat < 2^31) :
    ((fsub32 x y).n == (fsub32 x y).v) = decide (y.toNat ≤ x.toNat) := by
  unfold fsub32 AddWithCarry32
  simp only [BitVec.msb_eq_decide]
  simp [se33 x hx, se33 y hy]
  by_cases h : y.toNat ≤ x.toNat
  · have h1 : (1 + (4294967295 - y.toNat % 4294967296 + x.toNat % 4294967296)) % 4294967296
        < 2147483648 := by omega
    have h2 : (1 + (8589934591 - y.toNat + x.toNat)) % 8589934592 < 4294967296 := by omega
    simp [h, Nat.not_le.mpr h1, Nat.not_le.mpr h2]
  · have h1 : 2147483648 ≤ (1 + (4294967295 - y.toNat % 4294967296 + x.toNat % 4294967296))
        % 4294967296 := by omega
    have h2 : 4294967296 ≤ (1 + (8589934591 - y.toNat + x.toNat)) % 8589934592 := by omega
    simp [h, h1, h2]

theorem fsub32_z (x y : BitVec 64) (hx : x.toNat < 2^31) (hy : y.toNat < 2^31) :
    (fsub32 x y).z = decide (x.toNat = y.toNat) := by
  unfold fsub32 AddWithCarry32
  simp
  by_cases h : x.toNat = y.toNat
  · simp [h]; bv_omega
  · simp [h]; bv_omega

theorem fsub32_c (x y : BitVec 64) (hx : x.toNat < 2^32) (hy : y.toNat < 2^32) :
    (fsub32 x y).c = decide (y.toNat ≤ x.toNat) := by
  unfold fsub32 AddWithCarry32
  simp only [BitVec.msb_eq_decide]
  simp
  omega


theorem c_gt32 (x y : BitVec 64) (hx : x.toNat < 2^31) (hy : y.toNat < 2^31) :
    ConditionHolds .GT (fsub32 x y) = decide (y.toNat < x.toNat) := by
  simp only [ConditionHolds, fsub32_ge x y hx hy, fsub32_z x y hx hy]
  by_cases h : x.toNat = y.toNat
  · simp [h]
  · by_cases h' : y.toNat ≤ x.toNat
    · simp [h, h']; omega
    · simp [h, h']; omega

theorem c_ge32 (x y : BitVec 64) (hx : x.toNat < 2^31) (hy : y.toNat < 2^31) :
    ConditionHolds .GE (fsub32 x y) = decide (y.toNat ≤ x.toNat) := by
  simp only [ConditionHolds, fsub32_ge x y hx hy]

theorem c_lt32 (x y : BitVec 64) (hx : x.toNat < 2^31) (hy : y.toNat < 2^31) :
    ConditionHolds .LT (fsub32 x y) = decide (x.toNat < y.toNat) := by
  have := fsub32_ge x y hx hy
  simp only [ConditionHolds]
  revert this
  cases (fsub32 x y).n <;> cases (fsub32 x y).v <;> simp <;> omega

theorem c_hi32 (x y : BitVec 64) (hx : x.toNat < 2^31) (hy : y.toNat < 2^31) :
    ConditionHolds .HI (fsub32 x y) = decide (y.toNat < x.toNat) := by
  simp only [ConditionHolds, fsub32_c x y (by omega) (by omega), fsub32_z x y hx hy]
  by_cases h : x.toNat = y.toNat
  · simp [h]
  · by_cases h' : y.toNat ≤ x.toNat
    · simp [h, h']; omega
    · simp [h, h']; omega

theorem c_ne64 (x y : BitVec 64) : ConditionHolds .NE (fsub64 x y) = decide (x ≠ y) := by
  simp only [ConditionHolds, fsub64_z]; simp

theorem c_cc64 (x y : BitVec 64) :
    ConditionHolds .CC (fsub64 x y) = decide (x.toNat < y.toNat) := by
  simp only [ConditionHolds, fsub64_c]
  by_cases h : y.toNat ≤ x.toNat <;> simp [h] <;> omega

theorem c_eq_log (r : BitVec 64) : ConditionHolds .EQ (flog r) = decide (r = 0#64) := by
  simp only [ConditionHolds, flog]
  by_cases h : r = 0#64
  · subst h; rfl
  · simp [h]

end Q812C
end

section
-- module Solutions.Q837L.Q812.Calloc2
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
/-!
# q812 `calloc`: the leaf `__malloc_allzerop` (`0x100cbb4`–`0x100cd20`)

On a block `P` whose in-band header and group `meta` are as `mallocng` lays them out, the leaf
returns `1` exactly when the block's group is individually mapped (size class 63) or a trimmed
single-slot group, and `0` otherwise, reading only the header, the `meta`, the `meta_area` check
word, the secret and the size-class table.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q812C

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized


theorem v1 (hb : BitVec 8) : BitVec.setWidth 64 hb &&& 31#64 = BitVec.ofNat 64 (hb.toNat % 32) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_and]
  have := hb.isLt
  rw [show (31 : Nat) = 2^5 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem v2 (W : BitVec 16) :
    BitVec.setWidth 64 (BitVec.setWidth 32 W <<< 4) = BitVec.ofNat 64 (16 * W.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have := W.isLt
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

theorem v3 (W : BitVec 16) :
    (AddWithCarry64 (18446744073709551600#64)
      (~~~BitVec.signExtend 64 (BitVec.ofNat 32 (16 * W.toNat))) true).fst
      = 18446744073709551600#64 - BitVec.ofNat 64 (16 * W.toNat) := by
  have := W.isLt
  rw [BitVec.signExtend_eq_setWidth_of_msb_false]
  · unfold AddWithCarry64
    simp
    bv_omega
  · rw [BitVec.msb_eq_decide]; simp; omega

theorem lsb_shr (AV : BitVec 32) (i : Nat) (hi : i < 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 AV >>> i))).getLsbD 0
      = AV.getLsbD i := by
  simp [BitVec.getLsbD_setWidth]
  omega

theorem v_sc (F16 : BitVec 16) :
    BitVec.setWidth 64 F16 >>> 6 &&& 63#64 = BitVec.ofNat 64 (F16.toNat / 64 % 64) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [show (63 : Nat) = 2^6 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  have := F16.isLt
  omega

theorem and_page (n : Nat) (hn : n < 2^64) : n &&& 18446744073709547520 = n / 4096 * 4096 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, show (18446744073709547520 : Nat) = (2^52 - 1) * 2^12 by rfl,
    show (4096 : Nat) = 2^12 by rfl, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow,
    Nat.testBit_two_pow_sub_one, Nat.testBit_div_two_pow]
  by_cases h : 12 ≤ i
  · simp only [h, decide_true, Bool.true_and, show i - 12 + 12 = i by omega]
    by_cases h2 : i - 12 < 52
    · simp [h2]
    · have : n.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [h2, this]
  · simp [h]
theorem toNat_page (F : BitVec 64) : (F &&& 0xfffffffffffff000#64).toNat = F.toNat / 4096 * 4096 := by
  rw [BitVec.toNat_and]; exact and_page _ F.isLt

theorem awc_m1 (x : BitVec 64) : (AddWithCarry64 x 18446744073709551614#64 true).fst = x - 1#64 := by
  unfold AddWithCarry64; simp; bv_omega
theorem awc32_add (x y : BitVec 32) : (AddWithCarry32 x y false).1 = x + y := by
  unfold AddWithCarry32; simp; bv_omega
theorem se32 (n : Nat) (h : n < 2^31) : BitVec.signExtend 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false]
  · apply BitVec.eq_of_toNat_eq; simp; omega
  · rw [BitVec.msb_eq_decide]; simp; omega
theorem ofNat_sub1 (n : Nat) (h1 : 1 ≤ n) (h2 : n < 2^64) :
    BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 (n - 1) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
theorem se16 (W : BitVec 16) : BitVec.signExtend 64 (BitVec.setWidth 32 W) = BitVec.setWidth 64 W := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false]
  · apply BitVec.eq_of_toNat_eq; simp
  · rw [BitVec.msb_eq_decide]; simp; have := W.isLt; omega

end Q812C
end

section
-- module Solutions.Q837L.Q812.Frame2
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
open ChachaPolyCt Arm64 Mng

set_option linter.unusedVariables false

namespace Q812Fr2

/-! ## Generic list and arithmetic facts -/

theorem mul_succ_le {k i S : Nat} (h : k < i) : k * S + S ≤ i * S := by
  have := Nat.mul_le_mul_right S (show k + 1 ≤ i by omega)
  rw [Nat.succ_mul] at this; exact this

theorem slot_sep_nat {S k k' o r o' r' y : Nat} (h1 : 16 * o + r + 4 ≤ S)
    (h2 : 16 * o' + r' + 4 ≤ S) (hy1 : 16 + k * S + 16 * o ≤ y) (hy2 : y < 16 + k * S + 16 * o + r)
    (hy3 : 16 + k' * S + 16 * o' ≤ y) (hy4 : y < 16 + k' * S + 16 * o' + r') : k = k' := by
  rcases Nat.lt_trichotomy k k' with h | h | h
  · have := mul_succ_le (S := S) h; omega
  · exact h
  · have := mul_succ_le (S := S) h; omega

theorem slot_region_nat {S i k o r y : Nat} (h : 16 * o + r + 4 ≤ S) (hy1 : 12 + i * S ≤ y)
    (hy2 : y < 12 + i * S + S) (hk : k ≠ i) :
    ¬ (16 + k * S + 16 * o ≤ y ∧ y < 16 + k * S + 16 * o + r) := by
  rcases Nat.lt_or_gt_of_ne hk with h' | h'
  · have := mul_succ_le (S := S) h'; omega
  · have := mul_succ_le (S := S) h'; omega

/-! ## Geometry of groups -/

theorem si_wf {st : MallocngState} (hsi : StateInv st) : ∀ g ∈ st.groups, GroupWf st g := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hsi
  exact h

theorem si_parent {st : MallocngState} (hsi : StateInv st) :
    ∀ g ∈ st.groups, ∀ pid pidx, g.parentSlot = some (pid, pidx) →
    ∃ pg ∈ st.groups, pg.groupId = pid ∧
      ∃ (h : pidx < pg.slots.length) (preq off : Nat),
        pg.slots[pidx]'h = .nestedGroup g.groupId preq off := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hsi
  exact h

theorem si_metaAreas {st : MallocngState} (hsi : StateInv st) :
    ∀ ma ∈ st.metaAreas, ma.base ≠ 0#64 ∧ ma.base.toNat % 4096 = 0 ∧
      PURE_MMAP_MIN_ADDR ≤ ma.base.toNat ∧ ma.base.toNat + 4096 ≤ PURE_USER_VA_LIMIT ∧
      ma.carvedSlots ≤ META_AREA_NSLOTS := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hsi
  exact h

theorem si_freeMeta {st : MallocngState} (hsi : StateInv st) :
    ∀ m ∈ st.freeMetaRing, m ≠ 0#64 ∧ ∃ ma ∈ st.metaAreas, ∃ k < ma.carvedSlots,
      m = ma.base + BitVec.ofNat 64 (24 + 40 * k) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hsi
  exact h

theorem sizeClassUnits_pos : ∀ sc, sc < 48 → 1 ≤ sizeClassUnits sc := by decide

theorem gfacts {st : MallocngState} {g : GroupDesc} (hwf : GroupWf st g) : GFacts g := by
  obtain ⟨_, _, _, _, _, _, _, _, h9, h10, _, h12, h13, _, _, _, h17, _, _, _, _, _, _, h24⟩ := hwf
  refine ⟨?_, h17, ?_, ?_, ?_, ?_⟩
  · unfold GroupDesc.stride groupStride
    rcases h9 with h9 | h9
    · simp only [h9, if_true]
      split
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
        have := hc.2; omega
      · have := sizeClassUnits_pos _ h9
        unfold sizeClassStride UNIT; omega
    · have := (h10 h9).2.1
      simp only [h9, MMAP_SC]; simp
      omega
  · unfold fpLen; split
    · rename_i hp; have := (h12 hp).2.2.2.1; omega
    · rename_i hp; exact (h13 (by omega)).2.1
  · intro hp; unfold fpLen; simp only [hp, if_true]; exact (h12 hp).2.2.2.1
  · unfold fpLen; split
    · rename_i hp; have := (h12 hp).2.2.2.2; unfold PURE_USER_VA_LIMIT at this; omega
    · rename_i hp; have := (h13 (by omega)).2.2; unfold PURE_USER_VA_LIMIT at this; omega
  · intro k hk o r hs
    have := h24 k hk
    revert this hs
    cases g.slots[k] with
    | free _ => intro hs _; simp [slotInt] at hs
    | userAlloc aid req off =>
      intro hs h; simp only [slotInt, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs; exact h.2.2.2.1
    | nestedGroup cid preq off =>
      intro hs h; simp only [slotInt, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs; exact h.2.2.2.1


theorem wf_slot {st : MallocngState} {g : GroupDesc} (hwf : GroupWf st g) :
    ∀ (idx : Nat) (hidx : idx < g.slots.length),
    let bitSet := ((g.availMask ||| g.freedMask).getLsbD idx) || decide (g.activeIdx < idx)
    match g.slots[idx]'hidx with
    | .free _ => bitSet = true
    | .userAlloc aid req off =>
        bitSet = false ∧
        aid < st.nextAllocId ∧
        off ≤ 255 ∧
        16 * off + req + 4 ≤ g.stride ∧
        (MMAP_THRESHOLD ≤ req → g.sc = MMAP_SC) ∧
        (g.sc = MMAP_SC → (g.mapPages * 4096) - (16 + 16 * off + req + 4) < 4096)
    | .nestedGroup cgid preq off =>
        bitSet = false ∧
        g.sc < 48 ∧
        off ≤ 255 ∧
        16 * off + preq + 4 ≤ g.stride ∧
        ∃ cg ∈ st.groups,
          cg.groupId = cgid ∧
          cg.sc < g.sc ∧
          cg.mapPages = 0 ∧
          cg.parentSlot = some (g.groupId, idx) ∧
          cg.nestingDepth = g.nestingDepth + 1 ∧
          cg.groupAddr = g.slotAddr idx + BitVec.ofNat 64 (16 * off) ∧
          preq = cg.nestedBytes := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h24⟩ := hwf
  exact h24

theorem isChild_of_slot {st : MallocngState} (hsi : StateInv st) {p : GroupDesc}
    (hp : p ∈ st.groups) {idx : Nat} (hidx : idx < p.slots.length) {cid preq off : Nat}
    (hs : p.slots[idx] = .nestedGroup cid preq off) : ∃ c, IsChild st p c ∧ c.groupId = cid := by
  have h := wf_slot (si_wf hsi p hp) idx hidx
  simp only [hs] at h
  obtain ⟨_, _, _, hb, cg, hcg, hid, _, hmp, _, hdep, haddr, hpreq⟩ := h
  subst hpreq; subst hid
  exact ⟨cg, ⟨hp, hcg, hmp, hdep, idx, hidx, off, hs, hb, haddr⟩, rfl⟩

theorem parent_of {st : MallocngState} (hsi : StateInv st) {g : GroupDesc} (hg : g ∈ st.groups)
    (h0 : g.mapPages = 0) : ∃ p, IsChild st p g := by
  have hwf := si_wf hsi g hg
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h11, _⟩ := hwf
  cases hps : g.parentSlot with
  | none => have := h11.1 hps; omega
  | some ps =>
    obtain ⟨pid, pidx⟩ := ps
    obtain ⟨pg, hpg, _, hidx, preq, off, hs⟩ := si_parent hsi g hg pid pidx hps
    obtain ⟨c, hc, hcid⟩ := isChild_of_slot hsi hpg hidx hs
    have : c = g := nodup_map_inj (si_ids hsi) hc.2.1 hg hcid
    subst this; exact ⟨pg, hc⟩

theorem slotAddr_toNat {st : MallocngState} (hsi : StateInv st) {g : GroupDesc}
    (hg : g ∈ st.groups) {k : Nat} (hk : k < g.slots.length) (o : Nat) (ho : 16 * o + 4 ≤ g.stride) :
    (g.slotAddr k + BitVec.ofNat 64 (16 * o)).toNat = g.groupAddr.toNat + (16 + k * g.stride + 16 * o) := by
  have F := gfacts (si_wf hsi g hg)
  have := mul_succ_le (S := g.stride) (show k < g.lastIdx + 1 by have := F.len; omega)
  have := F.fp; have := F.bound
  unfold GroupDesc.slotAddr
  rw [add_ofNat_add_q837l, toNat_add_ofNat_q837l]
  omega

theorem slotInt_fp {st : MallocngState} (hsi : StateInv st) {g : GroupDesc} (hg : g ∈ st.groups)
    {k : Nat} (hk : k < g.slots.length) {o r : Nat} (hor : 16 * o + r + 4 ≤ g.stride)
    {a : BitVec 64} : InSlotInt g k o r a → InFp g a := by
  have F := gfacts (si_wf hsi g hg)
  have := mul_succ_le (S := g.stride) (show k < g.lastIdx + 1 by have := F.len; omega)
  have := F.fp
  unfold InSlotInt InFp InRange; omega

theorem child_geom {st : MallocngState} (hsi : StateInv st) {p c : GroupDesc} (hc : IsChild st p c) :
    ∃ idx, ∃ hidx : idx < p.slots.length, ∃ off,
      p.slots[idx] = .nestedGroup c.groupId c.nestedBytes off ∧
      16 * off + c.nestedBytes + 4 ≤ p.stride ∧
      ∀ a, InFp c a ↔ InSlotInt p idx off c.nestedBytes a := by
  obtain ⟨hp, _, hmp, _, idx, hidx, off, hs, hb, haddr⟩ := hc
  refine ⟨idx, hidx, off, hs, hb, fun a => ?_⟩
  have h1 := slotAddr_toNat hsi hp hidx off (by omega)
  rw [← haddr] at h1
  have : fpLen c = c.nestedBytes := by unfold fpLen; simp [hmp]
  unfold InFp InSlotInt InRange; rw [this, h1]

theorem fp_child {st : MallocngState} (hsi : StateInv st) {p c : GroupDesc} (hc : IsChild st p c)
    {a : BitVec 64} (ha : InFp c a) : InFp p a := by
  obtain ⟨idx, hidx, off, _, hb, hiff⟩ := child_geom hsi hc
  exact slotInt_fp hsi hc.1 hidx hb ((hiff a).1 ha)

theorem anc_fp {st : MallocngState} (hsi : StateInv st) {c h : GroupDesc} (hch : Anc st c h)
    {a : BitVec 64} (ha : InFp h a) : InFp c a := by
  induction hch with
  | child hc => exact fp_child hsi hc ha
  | step hc _ ih => exact fp_child hsi hc (ih ha)

theorem anc_trans {st : MallocngState} {p c h : GroupDesc} (hpc : Anc st p c) (hch : IsChild st c h) :
    Anc st p h := by
  induction hpc with
  | child hc => exact .step hc (.child hch)
  | step hc _ ih => exact .step hc (ih hch)

theorem slot_sep {st : MallocngState} (hsi : StateInv st) {g : GroupDesc} (hg : g ∈ st.groups)
    {k k' o r o' r' : Nat} (hk : k < g.slots.length) (hk' : k' < g.slots.length)
    (h1 : 16 * o + r + 4 ≤ g.stride) (h2 : 16 * o' + r' + 4 ≤ g.stride) {a : BitVec 64}
    (ha : InSlotInt g k o r a) (ha' : InSlotInt g k' o' r' a) : k = k' := by
  unfold InSlotInt at ha ha'
  exact slot_sep_nat (y := a.toNat - g.groupAddr.toNat) h1 h2 (by omega) (by omega) (by omega)
    (by omega)

theorem children_eq {st : MallocngState} (hsi : StateInv st) {p c₁ c₂ : GroupDesc}
    (h₁ : IsChild st p c₁) (h₂ : IsChild st p c₂) {a : BitVec 64} (ha₁ : InFp c₁ a)
    (ha₂ : InFp c₂ a) : c₁ = c₂ := by
  obtain ⟨i₁, hi₁, o₁, hs₁, hb₁, hiff₁⟩ := child_geom hsi h₁
  obtain ⟨i₂, hi₂, o₂, hs₂, hb₂, hiff₂⟩ := child_geom hsi h₂
  have := slot_sep hsi h₁.1 hi₁ hi₂ hb₁ hb₂ ((hiff₁ a).1 ha₁) ((hiff₂ a).1 ha₂)
  subst this
  rw [hs₁] at hs₂
  injection hs₂ with hid
  exact nodup_map_inj (si_ids hsi) h₁.2.1 h₂.2.1 hid

theorem anc_dec {st : MallocngState} {p h : GroupDesc} (hph : Anc st p h) :
    ∃ c, IsChild st p c ∧ (c = h ∨ Anc st c h) := by
  cases hph with
  | child hc => exact ⟨_, hc, .inl rfl⟩
  | step hc hch => exact ⟨_, hc, .inr hch⟩

theorem fp_top_eq {g : GroupDesc} (hp : 0 < g.mapPages) {a : BitVec 64} :
    InFp g a ↔ InRange g.groupAddr (g.mapPages * 4096) a := by
  unfold InFp fpLen; simp [hp]

theorem tri_step {st : MallocngState} (hsi : StateInv st) {a : BitVec 64} {g h : GroupDesc}
    (IH : ∀ g' h', g' ∈ st.groups → h' ∈ st.groups →
      g'.nestingDepth + h'.nestingDepth < g.nestingDepth + h.nestingDepth →
      InFp g' a → InFp h' a → g' = h' ∨ Anc st g' h' ∨ Anc st h' g')
    (hg : g ∈ st.groups) (hh : h ∈ st.groups) (h0 : h.mapPages = 0) (hga : InFp g a)
    (hha : InFp h a) : g = h ∨ Anc st g h ∨ Anc st h g := by
  obtain ⟨p, hp⟩ := parent_of hsi hh h0
  have hpa : InFp p a := fp_child hsi hp hha
  by_cases hgp : g = p
  · subst hgp; exact .inr (.inl (.child hp))
  rcases IH g p hg hp.1 (by have := hp.2.2.2.1; omega) hga hpa with h1 | h1 | h1
  · exact absurd h1 hgp
  · exact .inr (.inl (anc_trans h1 hp))
  · obtain ⟨c, hc, hcg⟩ := anc_dec h1
    have hca : InFp c a := by
      rcases hcg with rfl | hcg
      · exact hga
      · exact anc_fp hsi hcg hga
    have : c = h := children_eq hsi hc hp hca hha
    subst this
    rcases hcg with rfl | hcg
    · exact .inl rfl
    · exact .inr (.inr hcg)

theorem tri {st : MallocngState} {env : HeapEnv} {rs : List (BitVec 64 × Nat)} (hsi : StateInv st)
    (hsep : MSep env st rs) {a : BitVec 64} :
    ∀ n, ∀ g h, g ∈ st.groups → h ∈ st.groups → g.nestingDepth + h.nestingDepth < n →
      InFp g a → InFp h a → g = h ∨ Anc st g h ∨ Anc st h g := by
  intro n
  induction n with
  | zero => intro g h _ _ hlt; omega
  | succ n ih =>
    intro g h hg hh hlt hga hha
    have IH : ∀ g' h', g' ∈ st.groups → h' ∈ st.groups →
        g'.nestingDepth + h'.nestingDepth < g.nestingDepth + h.nestingDepth →
        InFp g' a → InFp h' a → g' = h' ∨ Anc st g' h' ∨ Anc st h' g' :=
      fun g' h' hg' hh' hl => ih g' h' hg' hh' (by omega)
    by_cases h0 : h.mapPages = 0
    · exact tri_step hsi IH hg hh h0 hga hha
    by_cases g0 : g.mapPages = 0
    · have IH' : ∀ g' h', g' ∈ st.groups → h' ∈ st.groups →
          g'.nestingDepth + h'.nestingDepth < h.nestingDepth + g.nestingDepth →
          InFp g' a → InFp h' a → g' = h' ∨ Anc st g' h' ∨ Anc st h' g' :=
        fun g' h' hg' hh' hl => IH g' h' hg' hh' (by omega)
      rcases tri_step hsi IH' hh hg g0 hha hga with h1 | h1 | h1
      · exact .inl h1.symm
      · exact .inr (.inr h1)
      · exact .inr (.inl h1)
    · left
      refine Classical.byContradiction fun hne => ?_
      have hid : g.groupId ≠ h.groupId := fun e => hne (nodup_map_inj (si_ids hsi) hg hh e)
      exact hsep.2.1 g hg h hh (by omega) (by omega) hid a ((fp_top_eq (by omega)).1 hga)
        ((fp_top_eq (by omega)).1 hha)

theorem fp_top {st : MallocngState} (hsi : StateInv st) {a : BitVec 64} :
    ∀ n, ∀ g ∈ st.groups, g.nestingDepth < n → InFp g a → InTopGroup st a := by
  intro n
  induction n with
  | zero => intro g _ h; omega
  | succ n ih =>
    intro g hg hlt ha
    by_cases h0 : g.mapPages = 0
    · obtain ⟨p, hp⟩ := parent_of hsi hg h0
      exact ih p hp.1 (by have := hp.2.2.2.1; omega) (fp_child hsi hp ha)
    · exact ⟨g, hg, by omega, (fp_top_eq (by omega)).1 ha⟩


/-! ## User blocks -/

theorem mem_userBlocks {st : MallocngState} {e : BitVec 64 × Nat} (he : e ∈ userBlocks st) :
    ∃ h ∈ st.groups, ∃ j, ∃ hj : j < h.slots.length, ∃ aid req off,
      h.slots[j] = .userAlloc aid req off ∧ e = (h.slotAddr j + BitVec.ofNat 64 (16 * off), req) := by
  unfold userBlocks at he
  rw [List.mem_flatMap] at he
  obtain ⟨h, hh, he⟩ := he
  rw [List.mem_filterMap] at he
  obtain ⟨⟨sl, j⟩, hx, hfx⟩ := he
  rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff] at hx
  obtain ⟨hj, hsl⟩ := hx
  cases sl with
  | free _ => simp at hfx
  | nestedGroup _ _ _ => simp at hfx
  | userAlloc aid req off =>
    simp only [Option.some.injEq] at hfx
    exact ⟨h, hh, j, hj, aid, req, off, hsl, hfx.symm⟩

theorem live_slot {st : MallocngState} {L : Live} (hsi : StateInv st) (habs : MAbs st L)
    {a : BitVec 64} (ha : InLive L a) :
    ∃ h ∈ st.groups, ∃ j, ∃ hj : j < h.slots.length, ∃ aid req off,
      h.slots[j] = .userAlloc aid req off ∧ 16 * off + req + 4 ≤ h.stride ∧
      InSlotInt h j off req a := by
  obtain ⟨e, he, hr⟩ := ha
  obtain ⟨h, hh, j, hj, aid, req, off, hs, rfl⟩ := mem_userBlocks ((List.Perm.mem_iff habs).1 he)
  have F := gfacts (si_wf hsi h hh)
  have hb := F.slot j hj off req (by rw [hs]; rfl)
  refine ⟨h, hh, j, hj, aid, req, off, hs, hb, ?_⟩
  have := slotAddr_toNat hsi hh hj off (by omega)
  unfold InRange at hr; unfold InSlotInt; simp only at hr; omega

theorem live_top {st : MallocngState} {L : Live} (hsi : StateInv st) (habs : MAbs st L)
    {a : BitVec 64} (ha : InLive L a) : InTopGroup st a := by
  obtain ⟨h, hh, j, hj, _, _, _, _, hb, hin⟩ := live_slot hsi habs ha
  exact fp_top hsi _ h hh (Nat.lt_succ_self _) (slotInt_fp hsi hh hj hb hin)

theorem meta_noLive {st : MallocngState} {env : HeapEnv} {rs : List (BitVec 64 × Nat)} {L : Live}
    (hsi : StateInv st) (hsep : MSep env st rs) (habs : MAbs st L) {a : BitVec 64}
    (ha : InMetaArea st a) : ¬ InLive L a := by
  intro hl
  have ht := live_top hsi habs hl
  have h3 := hsep.2.2.1 a ht
  rcases hsep.2.2.2.2.2.1 a ha with h | h
  · exact h3.1 h
  · exact h3.2 h

theorem frame_noLive {st : MallocngState} {env : HeapEnv} {rs : List (BitVec 64 × Nat)} {L : Live}
    (hsi : StateInv st) (hsep : MSep env st rs) (habs : MAbs st L) {g : GroupDesc}
    (hg : g ∈ st.groups) {y : Nat} (hy : y < fpLen g) (hn : NIX g y) :
    ¬ InLive L (g.groupAddr + BitVec.ofNat 64 y) ∧ InTopGroup st (g.groupAddr + BitVec.ofNat 64 y) := by
  have F := gfacts (si_wf hsi g hg)
  have hyN : (g.groupAddr + BitVec.ofNat 64 y).toNat = g.groupAddr.toNat + y :=
    toNat_add_ofNat_q837l _ _ (by have := F.bound; omega)
  have hfp : InFp g (g.groupAddr + BitVec.ofNat 64 y) := by
    unfold InFp InRange; rw [hyN]; omega
  refine ⟨fun hl => ?_, fp_top hsi _ g hg (Nat.lt_succ_self _) hfp⟩
  obtain ⟨h, hh, j, hj, aid, req, off, hs, hb, hin⟩ := live_slot hsi habs hl
  have hfh := slotInt_fp hsi hh hj hb hin
  rcases tri hsi hsep _ g h hg hh (Nat.lt_succ_self _) hfp hfh with e | e | e
  · subst e
    refine hn j hj off req (by rw [hs]; rfl) ?_
    unfold InSlotInt at hin; rw [hyN] at hin; omega
  · obtain ⟨c, hc, hch⟩ := anc_dec e
    have hca : InFp c (g.groupAddr + BitVec.ofNat 64 y) := by
      rcases hch with rfl | hch
      · exact hfh
      · exact anc_fp hsi hch hfh
    obtain ⟨k, hk, o, hsk, hbk, hiff⟩ := child_geom hsi hc
    have := (hiff _).1 hca
    refine hn k hk o c.nestedBytes (by rw [hsk]; rfl) ?_
    unfold InSlotInt at this; rw [hyN] at this; omega
  · obtain ⟨c, hc, hcg⟩ := anc_dec e
    have hca : InFp c (g.groupAddr + BitVec.ofNat 64 y) := by
      rcases hcg with rfl | hcg
      · exact hfp
      · exact anc_fp hsi hcg hfp
    obtain ⟨k, hk, o, hsk, hbk, hiff⟩ := child_geom hsi hc
    have hkj := slot_sep hsi hh hk hj hbk hb ((hiff _).1 hca) hin
    subst hkj
    rw [hs] at hsk; cases hsk


/-! ## Memory transfer -/

theorem metaReadable_eq {m m' : Memory} {a : BitVec 64} (h : m'.vmMeta a = m.vmMeta a) :
    m'.metaReadable a = m.metaReadable a := by
  unfold Mem.vmMeta at h; unfold Mem.metaReadable
  rcases hc : m.cells a with _ | ⟨_ | ⟨p, v⟩, b⟩ <;>
    rcases hc' : m'.cells a with _ | ⟨_ | ⟨p', v'⟩, b'⟩ <;> simp_all

theorem isRw_tr {m m' : Memory} (hp : PV m m') {a : BitVec 64} (h : IsRw m a) : IsRw m' a := by
  unfold IsRw at *; rw [(hp a).1, metaReadable_eq (hp a).2]; exact h

theorem rwAt_tr {m m' : Memory} (hp : PV m m') {a : BitVec 64} {n : Nat} (h : RwAt m a n) :
    RwAt m' a n := fun i hi => isRw_tr hp (h i hi)

theorem bytesAt_tr {m m' : Memory} (hp : PV m m') {P : BitVec 64 → Prop}
    (hP : ∀ a, P a → m'.read8 a = m.read8 a) {a : BitVec 64} {bs : List (BitVec 8)}
    (h : ∀ i < bs.length, P (a + BitVec.ofNat 64 i)) (hb : BytesAt m a bs) : BytesAt m' a bs := by
  intro i hi
  obtain ⟨h1, h2⟩ := hb i hi
  exact ⟨isRw_tr hp h1, by rw [hP _ (h i hi)]; exact h2⟩

theorem bytesAt_off {m m' : Memory} (hp : PV m m') (G : BitVec 64) {Q : Nat → Prop}
    (hQ : ∀ y, Q y → m'.read8 (G + BitVec.ofNat 64 y) = m.read8 (G + BitVec.ofNat 64 y))
    (x : Nat) {bs : List (BitVec 8)} (h : ∀ i < bs.length, Q (x + i))
    (hb : BytesAt m (G + BitVec.ofNat 64 x) bs) : BytesAt m' (G + BitVec.ofNat 64 x) bs :=
  bytesAt_tr hp (P := fun a => ∃ y, Q y ∧ a = G + BitVec.ofNat 64 y)
    (fun a ⟨y, hy, e⟩ => e ▸ hQ y hy) (fun i hi => ⟨x + i, h i hi, add_ofNat_add_q837l _ _ _⟩) hb

theorem bytesAt_off0 {m m' : Memory} (hp : PV m m') (G : BitVec 64) {Q : Nat → Prop}
    (hQ : ∀ y, Q y → m'.read8 (G + BitVec.ofNat 64 y) = m.read8 (G + BitVec.ofNat 64 y))
    {bs : List (BitVec 8)} (h : ∀ i < bs.length, Q i)
    (hb : BytesAt m G bs) : BytesAt m' G bs :=
  bytesAt_tr hp (P := fun a => ∃ y, Q y ∧ a = G + BitVec.ofNat 64 y)
    (fun a ⟨y, hy, e⟩ => e ▸ hQ y hy) (fun i hi => ⟨i, h i hi, rfl⟩) hb

theorem readLe_congr {m m' : Memory} :
    ∀ n (a : BitVec 64), (∀ j < n, m'.read8 (a + BitVec.ofNat 64 j) = m.read8 (a + BitVec.ofNat 64 j)) →
      readLe m' a n = readLe m a n
  | 0, _, _ => rfl
  | n + 1, a, h => by
    unfold readLe
    have h0 := h 0 (by omega)
    simp only [BitVec.add_zero] at h0
    have e : ∀ j, a + 1#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (j + 1) := fun j => by bv_omega
    have hr : readLe m' (a + 1#64) n = readLe m (a + 1#64) n := by
      apply readLe_congr n (a + 1#64)
      intro j hj
      have := h (j + 1) (by omega)
      rw [e, this]
    rw [h0, hr]

theorem len_leBytes16 (v : BitVec 16) : (leBytes16 v).length = 2 := rfl

/-! ## Groups in memory -/

theorem SR_nix {g : GroupDesc} (F : GFacts g) {idx : Nat} (hidx : idx < g.slots.length) {y : Nat}
    (h : SR g idx (g.slots[idx]) y) : y < fpLen g ∧ NIX g y := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_⟩
  · have := mul_succ_le (S := g.stride) (show idx < g.lastIdx + 1 by have := F.len; omega)
    have := F.fp; omega
  · intro k hk o r hs
    by_cases hki : k = idx
    · subst hki; exact h3 o r hs
    · exact slot_region_nat (F.slot k hk o r hs) h1 h2 hki

theorem nix_lt12 {g : GroupDesc} {y : Nat} (hy : y < 12) : NIX g y := by
  intro k hk o r _ h; omega

theorem nix_end {g : GroupDesc} (F : GFacts g) : NIX g (12 + (g.lastIdx + 1) * g.stride) := by
  intro k hk o r hs h
  have := F.slot k hk o r hs
  have := mul_succ_le (S := g.stride) (show k < g.lastIdx + 1 by have := F.len; omega)
  omega

theorem sa_sub4 (g : GroupDesc) (idx : Nat) :
    g.slotAddr idx - 4#64 = g.groupAddr + BitVec.ofNat 64 (12 + idx * g.stride) := by
  unfold GroupDesc.slotAddr; bv_omega

theorem sa_off_sub4 (g : GroupDesc) (idx o : Nat) :
    g.slotAddr idx + BitVec.ofNat 64 (16 * o) - 4#64 =
      g.groupAddr + BitVec.ofNat 64 (12 + idx * g.stride + 16 * o) := by
  unfold GroupDesc.slotAddr; bv_omega

theorem sa_off (g : GroupDesc) (idx x : Nat) :
    g.slotAddr idx + BitVec.ofNat 64 x = g.groupAddr + BitVec.ofNat 64 (16 + idx * g.stride + x) := by
  unfold GroupDesc.slotAddr; rw [add_ofNat_add_q837l]

theorem se_sub5 (g : GroupDesc) (idx : Nat) :
    g.slotEndAddr idx - 5#64 = g.groupAddr + BitVec.ofNat 64 (7 + idx * g.stride + g.stride) := by
  unfold GroupDesc.slotEndAddr; rw [Nat.succ_mul]; bv_omega

theorem prefix_tr {m m' : Memory} (hp : PV m m') {g : GroupDesc} {idx o : Nat}
    (ho : 16 * o + 4 ≤ g.stride) {hdr : List (BitVec 8)} (hlen : hdr.length = 4)
    (hb : ∀ y, 12 + idx * g.stride ≤ y → y < 16 + idx * g.stride + 16 * o →
      m'.read8 (g.groupAddr + BitVec.ofNat 64 y) = m.read8 (g.groupAddr + BitVec.ofNat 64 y))
    (h : SlotPrefixRep m (g.slotAddr idx) o hdr) : SlotPrefixRep m' (g.slotAddr idx) o hdr := by
  have hb' : ∀ y, (12 + idx * g.stride ≤ y ∧ y < 16 + idx * g.stride + 16 * o) →
      m'.read8 (g.groupAddr + BitVec.ofNat 64 y) = m.read8 (g.groupAddr + BitVec.ofNat 64 y) :=
    fun y hy => hb y hy.1 hy.2
  unfold SlotPrefixRep at *
  split
  · rename_i h0
    rw [if_pos h0, sa_sub4] at h; rw [sa_sub4]
    exact bytesAt_off hp _ hb' _ (fun i hi => by rw [hlen] at hi; omega) h
  · rename_i h0
    rw [if_neg h0, sa_sub4, sa_off_sub4] at h; rw [sa_sub4, sa_off_sub4]
    exact ⟨bytesAt_off hp _ hb' _ (fun i hi => by simp [len_leBytes16] at hi; omega) h.1,
      bytesAt_off hp _ hb' _ (fun i hi => by rw [hlen] at hi; omega) h.2⟩

theorem suffix_tr {m m' : Memory} (hp : PV m m') {g : GroupDesc} {idx o r : Nat}
    (hor : 16 * o + r + 4 ≤ g.stride)
    (hb : ∀ y, 16 + idx * g.stride + (16 * o + r) ≤ y → y < 12 + idx * g.stride + g.stride →
      m'.read8 (g.groupAddr + BitVec.ofNat 64 y) = m.read8 (g.groupAddr + BitVec.ofNat 64 y))
    (h : SlotSuffixRep m (g.slotAddr idx + BitVec.ofNat 64 (16 * o + r)) (g.slotEndAddr idx)
      ((g.stride - 4) - (16 * o + r))) :
    SlotSuffixRep m' (g.slotAddr idx + BitVec.ofNat 64 (16 * o + r)) (g.slotEndAddr idx)
      ((g.stride - 4) - (16 * o + r)) := by
  have hb' : ∀ y, (16 + idx * g.stride + (16 * o + r) ≤ y ∧ y < 12 + idx * g.stride + g.stride) →
      m'.read8 (g.groupAddr + BitVec.ofNat 64 y) = m.read8 (g.groupAddr + BitVec.ofNat 64 y) :=
    fun y hy => hb y hy.1 hy.2
  unfold SlotSuffixRep at *
  rw [sa_off, se_sub5] at *
  split
  · trivial
  · rename_i h0; rw [if_neg h0] at h
    split
    · rename_i h1; rw [if_pos h1] at h
      exact bytesAt_off hp _ hb' _ (fun i hi => by simp at hi; omega) h
    · rename_i h1; rw [if_neg h1] at h
      split
      · rename_i h2; rw [if_pos h2] at h
        exact bytesAt_off hp _ hb' _ (fun i hi => by simp [len_leBytes32_q837l] at hi; omega) h
      · rename_i h2; rw [if_neg h2] at h
        exact ⟨bytesAt_off hp _ hb' _ (fun i hi => by simp at hi; omega) h.1,
          bytesAt_off hp _ hb' _ (fun i hi => by simp [len_leBytes32_q837l] at hi; omega) h.2⟩


theorem slotRep_tr {m m' : Memory} (hp : PV m m') {g : GroupDesc} (F : GFacts g) {idx : Nat}
    (hidx : idx < g.slots.length)
    (hb : ∀ y, SR g idx (g.slots[idx]) y →
      m'.read8 (g.groupAddr + BitVec.ofNat 64 y) = m.read8 (g.groupAddr + BitVec.ofNat 64 y))
    (h : SlotRep m g (g.slots[idx]) idx) : SlotRep m' g (g.slots[idx]) idx := by
  have hbnd := F.slot idx hidx
  have hS := F.stride
  generalize g.slots[idx] = sl at hb h hbnd ⊢
  cases sl with
  | free hdr =>
    cases hdr with
    | none =>
      dsimp only [SlotRep] at h ⊢; rw [sa_sub4] at *
      exact bytesAt_off hp _ hb _ (fun i hi => ⟨by omega, by simp at hi; omega,
        fun o r hs => by simp [slotInt] at hs⟩) h
    | some p =>
      obtain ⟨b3, off16⟩ := p
      dsimp only [SlotRep] at h ⊢; rw [sa_sub4] at *
      exact bytesAt_off hp _ hb _ (fun i hi => ⟨by omega, by simp [len_leBytes16] at hi; omega,
        fun o r hs => by simp [slotInt] at hs⟩) h
  | userAlloc aid req off =>
    have hor := hbnd off req rfl
    dsimp only [SlotRep] at h ⊢
    refine ⟨prefix_tr hp (by omega) (by simp [ibHeaderBytes, len_leBytes16])
      (fun y h1 h2 => hb y ⟨h1, by omega, fun o r hs hc => ?_⟩) h.1,
      suffix_tr hp hor (fun y h1 h2 => hb y ⟨by omega, h2, fun o r hs hc => ?_⟩) h.2⟩
    · simp only [slotInt, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs; omega
    · simp only [slotInt, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs; omega
  | nestedGroup cid preq off =>
    have hor := hbnd off preq rfl
    dsimp only [SlotRep] at h ⊢
    refine ⟨prefix_tr hp (by omega) (by simp [len_leBytes16])
      (fun y h1 h2 => hb y ⟨h1, by omega, fun o r hs hc => ?_⟩) h.1,
      suffix_tr hp hor (fun y h1 h2 => hb y ⟨by omega, h2, fun o r hs hc => ?_⟩) h.2⟩
    · simp only [slotInt, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs; omega
    · simp only [slotInt, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs; omega

theorem groupRep_tr {m m' : Memory} (hp : PV m m') {g : GroupDesc} (F : GFacts g)
    (hb : ∀ y, y < fpLen g → NIX g y →
      m'.read8 (g.groupAddr + BitVec.ofNat 64 y) = m.read8 (g.groupAddr + BitVec.ofNat 64 y))
    (hm : ∀ y, y < 40 →
      m'.read8 (g.metaAddr + BitVec.ofNat 64 y) = m.read8 (g.metaAddr + BitVec.ofNat 64 y))
    (h : GroupRep m g) : GroupRep m' g := by
  dsimp only [GroupRep] at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  have hb' : ∀ y, (y < fpLen g ∧ NIX g y) →
      m'.read8 (g.groupAddr + BitVec.ofNat 64 y) = m.read8 (g.groupAddr + BitVec.ofNat 64 y) :=
    fun y hy => hb y hy.1 hy.2
  have hfp := F.fp
  have hS := F.stride
  refine ⟨bytesAt_off0 hp _ hm (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) h1,
    bytesAt_off hp _ hm 8 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) h2,
    bytesAt_off hp _ hm 16 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) h3,
    bytesAt_off hp _ hm 24 (fun i hi => by rw [len_leBytes32_q837l] at hi; omega) h4,
    bytesAt_off hp _ hm 28 (fun i hi => by rw [len_leBytes32_q837l] at hi; omega) h5,
    bytesAt_off hp _ hm 32 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) h6,
    bytesAt_off0 hp _ hb' (fun i hi => by
      rw [len_leBytes64_q837l] at hi; exact ⟨by omega, nix_lt12 (by omega)⟩) h7,
    isRw_tr hp h8, ?_, rwAt_tr hp h10, ?_, ?_, ?_⟩
  · rw [hb 8 (by omega) (nix_lt12 (by omega))]; exact h9
  · intro idx hidx
    exact slotRep_tr hp F hidx (fun y hy => hb y (SR_nix F hidx hy).1 (SR_nix F hidx hy).2)
      (h11 idx hidx)
  · intro hpos
    obtain ⟨e1, e2⟩ := h12 hpos
    refine ⟨bytesAt_off hp _ hb' _ (fun i hi => ?_) e1, rwAt_tr hp e2⟩
    simp at hi; subst hi; simp only [Nat.add_zero]
    exact ⟨by have := F.top hpos; omega, nix_end F⟩
  · intro h0 hlt
    refine bytesAt_off hp _ hb' _ (fun i hi => ?_) (h13 h0 hlt)
    simp at hi; subst hi; simp only [Nat.add_zero]
    have : fpLen g = g.nestedBytes := by unfold fpLen; simp [h0]
    exact ⟨by omega, nix_end F⟩


/-! ## The context and `meta` areas -/

theorem inMeta_of {st : MallocngState} (hsi : StateInv st) {ma : MetaAreaDesc}
    (hma : ma ∈ st.metaAreas) {y : Nat} (hy : y < 4096) :
    InMetaArea st (ma.base + BitVec.ofNat 64 y) := by
  refine ⟨ma, hma, ?_⟩
  have := (si_metaAreas hsi ma hma).2.2.2.1
  unfold PURE_USER_VA_LIMIT at this
  unfold InRange; rw [toNat_add_ofNat_q837l _ _ (by omega)]; omega

/-! ## The `auxv` clauses -/


/-! ## Static bytes -/

theorem heapStatic_image {a : BitVec 64} (h : HeapStatic a) : InImage a := by
  simp only [HeapStatic, InImage, InRange, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr] at *
  bv_omega

theorem libc_image {a : BitVec 64} (h : InRange libcAddr 0x68 a) : InImage a := by
  simp only [InImage, InRange, libcAddr] at *
  bv_omega

theorem libc_in (j : Nat) (x : Nat) (h : x + j < 0x68) :
    InRange libcAddr 0x68 (libcAddr + BitVec.ofNat 64 x + BitVec.ofNat 64 j) := by
  simp only [InRange, libcAddr]; bv_omega

end Q812Fr2
end

section
-- module Solutions.Q837L.Q812.Calloc3
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
/-!
# q812 `calloc`: the inputs of `__malloc_allzerop` from the representation

For a user block `P` of a group `g` of the pure state `st` that `MRep` lays out in memory, the
bytes the leaf reads are the slot header, the group's `meta` pointer, the `meta` fields, the
`meta_area` check word and the context's secret (`AZ`), and the leaf returns `1` only for a group of
size class 63 or a trimmed single-slot group.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000

namespace Q812C

/-! ## Little-endian words from bytes -/

theorem or8 (a x : Nat) : a * 2 ^ 8 ||| x % 2 ^ 8 = a * 2 ^ 8 + x % 2 ^ 8 := by
  rw [Nat.mul_comm, Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by decide))]

theorem le16 (v : BitVec 16) : v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_append, BitVec.extractLsb'_toNat, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, or8]
  have := v.isLt
  omega

theorem le32 (v : BitVec 32) :
    v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_append, BitVec.extractLsb'_toNat, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, or8]
  have := v.isLt
  omega

theorem le64 (v : BitVec 64) :
    v.extractLsb' 56 8 ++ v.extractLsb' 48 8 ++ v.extractLsb' 40 8 ++ v.extractLsb' 32 8 ++
      v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_append, BitVec.extractLsb'_toNat, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, or8]
  have := v.isLt
  omega

theorem bytesAt_drop {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : BytesAt m a bs)
    (j : Nat) : BytesAt m (a + BitVec.ofNat 64 j) (bs.drop j) := by
  intro i hi
  rw [add_ofNat_add_q837l]
  simp only [List.length_drop] at hi
  have := h (j + i) (by omega)
  rw [List.getElem_drop]; exact this

theorem rwN_of {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : BytesAt m a bs)
    (n : Nat) (hn : n ≤ bs.length) : Q772.RwN m a n := fun i hi => (h i (by omega)).1

theorem u64_read {m : Memory} {a v : BitVec 64} (h : U64At m a v) :
    m.read64 a = v ∧ m.canRead a 8 = true := by
  refine ⟨?_, Q772.canRead_rw (rwN_of h 8 (Nat.le_refl _))⟩
  unfold Mem.read64
  rw [(h 0 (by simp [leBytes64, leBytes32, leBytes16])).2, (h 1 (by simp [leBytes64, leBytes32, leBytes16])).2, (h 2 (by simp [leBytes64, leBytes32, leBytes16])).2, (h 3 (by simp [leBytes64, leBytes32, leBytes16])).2,
    (h 4 (by simp [leBytes64, leBytes32, leBytes16])).2, (h 5 (by simp [leBytes64, leBytes32, leBytes16])).2, (h 6 (by simp [leBytes64, leBytes32, leBytes16])).2, (h 7 (by simp [leBytes64, leBytes32, leBytes16])).2]
  exact le64 v

theorem u32_read {m : Memory} {a : BitVec 64} {v : BitVec 32} (h : U32At m a v) :
    m.read32 a = v ∧ m.canRead a 4 = true := by
  refine ⟨?_, Q772.canRead_rw (rwN_of h 4 (Nat.le_refl _))⟩
  unfold Mem.read32
  rw [(h 0 (by simp [leBytes64, leBytes32, leBytes16])).2, (h 1 (by simp [leBytes64, leBytes32, leBytes16])).2, (h 2 (by simp [leBytes64, leBytes32, leBytes16])).2, (h 3 (by simp [leBytes64, leBytes32, leBytes16])).2]
  exact le32 v

theorem u16_read {m : Memory} {a : BitVec 64} {v : BitVec 16} (h : BytesAt m a (leBytes16 v)) :
    m.read16 a = v ∧ m.canRead a 2 = true := by
  refine ⟨?_, Q772.canRead_rw (rwN_of h 2 (Nat.le_refl _))⟩
  unfold Mem.read16
  rw [(h 0 (by simp [leBytes64, leBytes32, leBytes16])).2, (h 1 (by simp [leBytes64, leBytes32, leBytes16])).2]
  exact le16 v

theorem u8_read {m : Memory} {a : BitVec 64} {v : BitVec 8} {bs : List (BitVec 8)}
    (h : BytesAt m a (v :: bs)) : m.read8 a = v ∧ m.canRead a 1 = true := by
  refine ⟨?_, Q772.canRead_rw (rwN_of h 1 (by simp))⟩
  have := (h 0 (by simp)).2
  rw [show a + BitVec.ofNat 64 0 = a by simp] at this
  exact this

/-- The low 16 bits and the low byte of a word at `a`. -/
theorem u64_low {m : Memory} {a v : BitVec 64} (h : U64At m a v) :
    m.read16 a = v.extractLsb' 8 8 ++ v.extractLsb' 0 8 ∧ m.canRead a 2 = true ∧
    m.read8 a = v.extractLsb' 0 8 ∧ m.canRead a 1 = true := by
  refine ⟨?_, Q772.canRead_rw (rwN_of h 2 (by simp [leBytes64])), ?_,
    Q772.canRead_rw (rwN_of h 1 (by simp [leBytes64]))⟩
  · unfold Mem.read16
    rw [(h 0 (by simp [leBytes64, leBytes32, leBytes16])).2, (h 1 (by simp [leBytes64, leBytes32, leBytes16])).2]; rfl
  · have := (h 0 (by simp [leBytes64, leBytes32, leBytes16])).2
    rw [show a + BitVec.ofNat 64 0 = a by simp] at this
    exact this

/-! ## The flags word of a `meta` -/

theorem toNat_pack (li : Nat) (sc : Nat) (mp : Nat) (hmp : mp < 2 ^ 52) :
    (packMetaFlags li true sc mp).toNat = li % 32 + 32 + sc % 64 * 64 + mp * 4096 := by
  unfold packMetaFlags
  simp only [if_true, BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq]
  have h1 : li % 32 % 2 ^ 64 = li % 32 := Nat.mod_eq_of_lt (by omega)
  have h2 : (32 : Nat) % 2 ^ 64 = 32 := rfl
  have h3 : sc % 64 % 2 ^ 64 * 2 ^ 6 % 2 ^ 64 = sc % 64 * 64 := by
    rw [Nat.mod_eq_of_lt (a := sc % 64) (by omega)]; rw [Nat.mod_eq_of_lt (by omega)]
  have h4 : mp % 2 ^ 64 * 2 ^ 12 % 2 ^ 64 = mp * 4096 := by
    rw [Nat.mod_eq_of_lt (a := mp) (by omega)]; rw [Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2, h3, h4]
  have e1 : li % 32 ||| 32 = li % 32 + 32 := by
    rw [show (32 : Nat) = 2 ^ 5 by rfl, Nat.or_two_pow_eq_add_of_lt (by omega)]
  have e2 : li % 32 + 32 ||| sc % 64 * 64 = li % 32 + 32 + sc % 64 * 64 := by
    rw [Nat.or_comm, show sc % 64 * 64 = 2 ^ 6 * (sc % 64) by rw [Nat.mul_comm],
      ← Nat.two_pow_add_eq_or_of_lt (by omega)]; omega
  have e3 : li % 32 + 32 + sc % 64 * 64 ||| mp * 4096 = li % 32 + 32 + sc % 64 * 64 + mp * 4096 := by
    rw [Nat.or_comm, show mp * 4096 = 2 ^ 12 * mp by rw [Nat.mul_comm],
      ← Nat.two_pow_add_eq_or_of_lt (by omega)]; omega
  rw [e1, e2, e3]

/-! ## Read-only data: the size-class table -/

theorem canRead_of {m : Memory} : ∀ (n : Nat) (a : BitVec 64),
    (∀ i, i < n → IsReadable m (a + BitVec.ofNat 64 i)) → m.canRead a n = true := by
  have key : ∀ (n : Nat) (a : BitVec 64), (∀ i, i < n → IsReadable m (a + BitVec.ofNat 64 i)) →
      m.allPerm (·.r) a n = true ∧ m.allMetaReadable a n = true := by
    intro n
    induction n with
    | zero => intro a _; exact ⟨rfl, rfl⟩
    | succ n ih =>
      intro a h
      have h0 : IsReadable m a := by simpa using h 0 (by omega)
      have ih' := ih (a + 1#64) (fun i hi => by
        have := h (i + 1) (by omega)
        rwa [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
          ← BitVec.ofNat_add, Nat.add_comm 1 i])
      obtain ⟨⟨p, hp, hr⟩, hm⟩ := h0
      refine ⟨?_, ?_⟩
      · unfold Mem.allPerm
        rw [hp, ih'.1]
        simp only [Bool.and_true]
        exact hr
      · unfold Mem.allMetaReadable
        rw [hm, ih'.2]
        rfl
  intro n a h
  unfold Mem.canRead
  rw [(key n a h).1, (key n a h).2]
  rfl

theorem roData_of_loaded {s : State} (h : ImageLoaded s) : RoData s.mem := by
  intro i hi
  have hr : (scriptImg.segments[0]'(by decide +kernel)) ∈ scriptImg.segments := List.getElem_mem _
  have hb : (scriptImg.segments[0]'(by decide +kernel)).bytes = fileBytes 0 0x1000 := rfl
  have := h.1 _ hr rfl i (by rw [hb, Q772.len_fileBytes]; exact hi)
  rw [hb, Q772.getD_fileBytes _ _ _ hi, Nat.zero_add] at this
  exact ⟨⟨_, this.1, rfl⟩, this.2.1, this.2.2⟩

theorem sc_table : ∀ sc, sc < 48 →
    scriptElfAt (0x4d9 + 2 * sc) ++ scriptElfAt (0x4d8 + 2 * sc) =
      BitVec.ofNat 16 (sizeClassUnits sc) := by
  decide +kernel

theorem table_read {m : Memory} (h : RoData m) {sc : Nat} (hsc : sc < 48) :
    m.read16 (0x10004d8#64 + BitVec.ofNat 64 (2 * sc)) = BitVec.ofNat 16 (sizeClassUnits sc) ∧
    m.canRead (0x10004d8#64 + BitVec.ofNat 64 (2 * sc)) 2 = true := by
  have e0 : 0x10004d8#64 + BitVec.ofNat 64 (2 * sc) + 0#64 =
      0x1000000#64 + BitVec.ofNat 64 (0x4d8 + 2 * sc) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  have e1 : 0x10004d8#64 + BitVec.ofNat 64 (2 * sc) + 1#64 =
      0x1000000#64 + BitVec.ofNat 64 (0x4d9 + 2 * sc) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
  refine ⟨?_, canRead_of 2 _ (fun i hi => ?_)⟩
  · unfold Mem.read16
    rw [e0, e1, (h _ (by omega)).2.2, (h _ (by omega)).2.2]
    exact sc_table sc hsc
  · have e : 0x10004d8#64 + BitVec.ofNat 64 (2 * sc) + BitVec.ofNat 64 i =
        0x1000000#64 + BitVec.ofNat 64 (0x4d8 + 2 * sc + i) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
    rw [e]
    exact ⟨(h _ (by omega)).1, (h _ (by omega)).2.1⟩

theorem units_le : ∀ sc, sc < 48 → 1 ≤ sizeClassUnits sc ∧ sizeClassUnits sc ≤ 8191 := by
  decide

theorem units_big : ∀ sc, sc < 48 → 28 ≤ sc → 292 ≤ sizeClassUnits sc := by
  decide

theorem units_27 : sizeClassUnits 27 = 255 := by decide

/-! ## Facts of a group -/

theorem si_trim {st : MallocngState} (hsi : StateInv st) :
    ∀ g ∈ st.groups, g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages →
      (28 ≤ g.sc ∨ (g.sc = 27 ∧ g.mapPages = 1)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h28⟩ := hsi
  exact h28.2.2.1

theorem si_ma {st : MallocngState} (hsi : StateInv st) :
    ∀ ma ∈ st.metaAreas, ma.base ≠ 0#64 ∧ ma.base.toNat % 4096 = 0 ∧
      PURE_MMAP_MIN_ADDR ≤ ma.base.toNat ∧ ma.base.toNat + 4096 ≤ PURE_USER_VA_LIMIT ∧
      ma.carvedSlots ≤ META_AREA_NSLOTS := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h18, _⟩ := hsi
  exact h18

theorem stride_mod (g : GroupDesc) : g.stride % 16 = 0 := by
  unfold GroupDesc.stride groupStride sizeClassStride UNIT
  split
  · split
    · omega
    · omega
  · omega

theorem a_fc (P : BitVec 64) : P + 0xfffffffffffffffc#64 = P - 4#64 := by bv_omega
theorem a_fd (P : BitVec 64) : P + 0xfffffffffffffffd#64 = P - 4#64 + BitVec.ofNat 64 1 := by bv_omega
theorem a_fe (P : BitVec 64) : P + 0xfffffffffffffffe#64 = P - 4#64 + BitVec.ofNat 64 2 := by bv_omega

/-! ## The leaf's numeric hypotheses and its result -/

theorem f16_toNat (F : BitVec 64) : (F.extractLsb' 8 8 ++ F.extractLsb' 0 8).toNat = F.toNat % 65536 := by
  simp only [BitVec.toNat_append, BitVec.extractLsb'_toNat, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, or8]
  omega

/-! ## The leaf's reads in two memories that agree on them -/

/-! ## The leaf's reads are the allocator's or the image's -/

end Q812C
end

section
-- module Solutions.Q837L.Q812.ReallocQa
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
/-!
# q812 `realloc` in place: the pure state after `set_size` (`Q812Rq`)

One `userAlloc` slot of one group gets a new request size (`rqS`): every invariant of the pure
state that `MInv_v2` asks for (`StateInv`, `MExtraInv`, `NoEmptyTrimmed`, `MSep`) carries over when
the new size still fits the slot, and the user blocks change in that one entry (`MAbs`).
-/

open ChachaPolyCt Arm64 Mng Q812Fr2

set_option linter.unusedVariables false

namespace Q812Rq

theorem rqG_ne {gid idx : Nat} {sl : SlotStatus} {x : GroupDesc} (h : x.groupId ≠ gid) :
    rqG gid idx sl x = x := by
  cases x; simp_all [rqG]

theorem rqG_get (gid idx : Nat) (sl : SlotStatus) (x : GroupDesc) (j : Nat)
    (hj : j < (rqG gid idx sl x).slots.length) :
    (rqG gid idx sl x).slots[j] =
      if x.groupId = gid ∧ idx = j then sl else x.slots[j]'(by rw [rqG_len] at hj; exact hj) := by
  by_cases hx : x.groupId = gid
  · simp only [rqG, hx, if_true, List.getElem_set, true_and]
  · simp only [rqG, hx, if_false, false_and]

theorem find_rq (st : MallocngState) (gid idx : Nat) (sl : SlotStatus) (i : Nat) :
    fmeta (rqS st gid idx sl) i = fmeta st i := by
  unfold fmeta
  show (match (st.groups.map (rqG gid idx sl)).find? (fun x => x.groupId == i) with
      | some x => x.metaAddr
      | none => 0#64) = _
  rw [List.find?_map]
  have : ((fun x : GroupDesc => x.groupId == i) ∘ rqG gid idx sl) = (fun x => x.groupId == i) := rfl
  rw [this]
  cases st.groups.find? (fun x => x.groupId == i) <;> rfl

/-! ## `StateInv` -/

theorem sc_of {st : MallocngState} {g : GroupDesc} (hwf : GroupWf st g) (idx : Nat)
    (hidx : idx < g.slots.length) :
    SC st g idx (((g.availMask ||| g.freedMask).getLsbD idx) || decide (g.activeIdx < idx))
      (g.slots[idx]'hidx) := by
  have := wf_slot hwf idx hidx
  unfold SC
  split <;> rename_i h <;> rw [h] at this <;> exact this

theorem flatMap_map_congr {α β : Type} (f : α → α) (φ : α → List β) :
    ∀ (l : List α), (∀ x ∈ l, φ (f x) = φ x) → (l.map f).flatMap φ = l.flatMap φ
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.map_cons, List.flatMap_cons]
    rw [h x (by simp), flatMap_map_congr f φ l (fun y hy => h y (by simp [hy]))]

/-! ## `MExtraInv`, `NoEmptyTrimmed`, `MSep`, accounting -/

/-! ## The user blocks -/

theorem ub_eq (st : MallocngState) : userBlocks st = st.groups.flatMap UB := rfl

theorem zipIdx_set {α : Type} (l : List α) (i k : Nat) (a : α) :
    (l.set i a).zipIdx k = (l.zipIdx k).set i (a, k + i) := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.getElem_zipIdx, List.getElem_set]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

end Q812Rq
end

section
-- module Solutions.Q837L.Q812.CoreFree4
/-!
# q812 `__libc_free` (Brief M): the vacated, re-handed-out and fast-path states

For a `userAlloc` slot `idx` of a group `g` of `st` (`VS`):

* `sV st g idx hdr`: the slot's header already a free slot's (`.free (some hdr)`), masks unchanged
  (`nontrivial_free`'s argument);
* `withUserSlot (sV …)` is `sU st g idx (.userAlloc st.nextAllocId r0 off) g.freedMask (N + 1)`, the
  slot under a fresh id: `StateInv`, `MExtraInv`, `NoEmptyTrimmed` (`Vacated`);
* `sF st g idx hdr`: the fast path's state, the slot free and its `freed_mask` bit set, when the
  group had a `freed_mask` bit and does not become all free (`StateInv`, `MExtraInv`,
  `NoEmptyTrimmed`, `MSep`).
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812CF

section
variable {st : MallocngState} {g : GroupDesc} {idx aid r0 off : Nat}

/-! ## User ids -/

theorem uid_lt {x : GroupDesc} (hx : x ∈ st.groups) (hsi : StateInv st) {a : Nat}
    (ha : a ∈ userAllocIds x) : a < st.nextAllocId := by
  unfold userAllocIds at ha
  obtain ⟨sl, hsl, he⟩ := List.mem_filterMap.1 ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hsl
  have h := wf_slot (si_wf hsi x hx) j hj
  rcases hsl : x.slots[j] with _ | ⟨a', r, o⟩ | _
  · rw [hsl] at he; cases he
  · rw [hsl] at he h; simp only [Option.some.injEq] at he; subst he; exact h.2.1
  · rw [hsl] at he; cases he

/-! ## The two replacements -/

end

end Q812CF
end

section
-- module Solutions.Q837L.Q812.ReallocQb
/-!
# q812 `realloc` in place: the slot's region and `set_size`'s bytes (`Q812Rq`)

The bytes of slot `idx` of a group `g` (`InReg`, offsets `[12 + idx S, 12 + (idx + 1) S)`) lie in a
top group's mapping, off every other group's bookkeeping bytes and off every live block but the
slot's own one. `set_size` writes only such bytes (`ssW_y`); the reads of its memory (`ssMem`).
-/

open ChachaPolyCt Arm64 Mng Q812Fr2

set_option linter.unusedVariables false

namespace Q812Rq

/-! ## `set_size`'s memory -/

/-! ## The new slot in memory -/

section
variable {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {L : Live}
  {g : GroupDesc} {idx aid r0 off : Nat}


theorem metaIn {st : MallocngState} (hsi : StateInv st) {x : GroupDesc} (hx : x ∈ st.groups) {y : Nat}
    (hy : y < 40) : InMetaArea st (x.metaAddr + BitVec.ofNat 64 y) := by
  obtain ⟨_, _, ⟨ma, hma, k, hk, hmeq⟩, _⟩ := si_wf hsi x hx
  have hc := (si_metaAreas hsi ma hma).2.2.2.2
  unfold META_AREA_NSLOTS at hc
  rw [hmeq, add_ofNat_add_q837l]
  exact inMeta_of hsi hma (by omega)

end

end Q812Rq
end

section
-- module Solutions.Q837L.Q812.Extra3
/-!
# q812: generic facts about `MInv_v3` and `MExtra3`

Transfers between `MInv_v3`/`MInvZ_v3` and `MInv_v2`/`MInvZ_v2`, and preservation of `MExtra3`
under memory changes that keep permissions and VM metadata, and under pure-state changes that keep
every group's mapping (`groupAddr`, `mapPages`) and the `meta` bookkeeping.
-/

open ChachaPolyCt Arm64 Mng

namespace Q812X3

/-! ## Unpacking and packing -/

/-! ## `isAnon` is a function of `vmMeta` -/

theorem isAnon_eq (m : Memory) (a : BitVec 64) :
    m.isAnon a = match m.vmMeta a with
      | some v => v.anon
      | none => false := by
  unfold Mem.isAnon Mem.vmMeta
  rcases m.cells a with _ | ⟨_ | ⟨p, v⟩, x⟩ <;> rfl

theorem isAnon_congr {m m' : Memory} {a : BitVec 64} (h : m'.vmMeta a = m.vmMeta a) :
    m'.isAnon a = m.isAnon a := by
  rw [isAnon_eq, isAnon_eq, h]

/-! ## `MExtra3` under memory changes -/

/-! ## `MExtra3` under pure-state changes -/

end Q812X3
end

section
-- module Solutions.Q837L.Q812.CoreFree6
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
/-!
# q812 `__libc_free` (Brief M): the user blocks after the free, and `MInv_v3` for a replaced group

* `mabs_free`: with slot `idx` freed, the user blocks are `L.eraseIdx i` (up to order);
* `MV`: `MInv_v3`'s body for given witnesses; `mv_sU`: it carries over to the replaced pure state
  `sU st g idx ns fm N` (`UH`, the group not becoming empty) and a memory with the same permissions
  and VM metadata and the image's bytes, with `MRep` and `MAbs` given and budgets that only grow.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812CF

theorem filterMap_set_split0 {α β : Type} (φ : α → Option β) {u : β} {y : α} :
    ∀ (M : List α) (i : Nat) (hi : i < M.length), φ (M[i]) = some u → φ y = none →
      ∃ A B, M.filterMap φ = A ++ u :: B ∧ (M.set i y).filterMap φ = A ++ B
  | [], _, hi, _, _ => by simp at hi
  | x :: l, 0, hi, h, hy => by
    simp only [List.getElem_cons_zero] at h
    exact ⟨[], l.filterMap φ, by simp [h], by simp [hy]⟩
  | x :: l, i + 1, hi, h, hy => by
    simp only [List.getElem_cons_succ] at h
    obtain ⟨A, B, h1, h2⟩ := filterMap_set_split0 φ l i (by simp at hi; omega) h hy
    cases hx : φ x with
    | none => exact ⟨A, B, by simp [hx, h1], by simp [hx, h2]⟩
    | some w => exact ⟨w :: A, B, by simp [hx, h1], by simp [hx, h2]⟩

theorem ub_split0 {st : MallocngState} {g : GroupDesc} {idx aid r0 off : Nat}
    (V : VS st g idx aid r0 off) (h : Option (BitVec 8 × BitVec 16)) :
    ∃ A B, userBlocks st = A ++ (g.slotAddr idx + BitVec.ofNat 64 (16 * off), r0) :: B ∧
      userBlocks (rqS st g.groupId idx (.free h)) = A ++ B := by
  obtain ⟨G1, G2, hG⟩ := List.append_of_mem V.hg
  have hn := si_ids V.hsi
  rw [hG, List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hn
  obtain ⟨-, ⟨hn2, -⟩, hn3⟩ := hn
  have k1 : ∀ x ∈ G1, UB (rqG g.groupId idx (.free h) x) = UB x := by
    intro x hx
    have : x.groupId ≠ g.groupId :=
      hn3 _ (List.mem_map_of_mem hx) _ (List.mem_cons_self)
    rw [rqG_ne this]
  have k2 : ∀ x ∈ G2, UB (rqG g.groupId idx (.free h) x) = UB x := by
    intro x hx
    have : x.groupId ≠ g.groupId := fun e => hn2 (e ▸ List.mem_map_of_mem hx)
    rw [rqG_ne this]
  have hz : idx < (g.slots.zipIdx).length := by simp [V.hidx]
  have hzi : (g.slots.zipIdx)[idx] = (g.slots[idx]'V.hidx, idx) := by
    simp [List.getElem_zipIdx]
  obtain ⟨A, B, h1, h2⟩ := filterMap_set_split0
    (fun x : SlotStatus × Nat =>
      match x.1 with
      | .userAlloc _ req off => some (g.slotAddr x.2 + BitVec.ofNat 64 (16 * off), req)
      | _ => none) (y := (.free h, idx)) (g.slots.zipIdx) idx hz
    (by rw [hzi, V.hs]) rfl
  have hg' : UB (rqG g.groupId idx (.free h) g) =
      ((g.slots.zipIdx).set idx (.free h, idx)).filterMap
        (fun x : SlotStatus × Nat =>
          match x.1 with
          | .userAlloc _ req off => some (g.slotAddr x.2 + BitVec.ofNat 64 (16 * off), req)
          | _ => none) := by
    rw [← show (g.slots.set idx (.free h)).zipIdx =
        (g.slots.zipIdx).set idx (.free h, idx) by rw [zipIdx_set]; simp]
    unfold UB; simp only [rqG, if_true]; rfl
  have h1' : UB g = A ++ (g.slotAddr idx + BitVec.ofNat 64 (16 * off), r0) :: B := h1
  have h2' : UB (rqG g.groupId idx (.free h) g) = A ++ B := hg'.trans h2
  refine ⟨G1.flatMap UB ++ A, B ++ G2.flatMap UB, ?_, ?_⟩
  · rw [ub_eq, hG, List.flatMap_append, List.flatMap_cons, h1']; simp
  · rw [ub_eq]
    show List.flatMap UB (st.groups.map _) = _
    rw [hG, List.map_append, List.map_cons, List.flatMap_append, List.flatMap_cons,
      flatMap_map_congr _ _ _ k1, flatMap_map_congr _ _ _ k2, h2']
    simp

theorem flatMap_map_eq {α β : Type} (f f' : α → α) (φ : α → List β) :
    ∀ (l : List α), (∀ x ∈ l, φ (f x) = φ (f' x)) → (l.map f).flatMap φ = (l.map f').flatMap φ
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.map_cons, List.flatMap_cons]
    rw [h x (by simp), flatMap_map_eq f f' φ l (fun y hy => h y (by simp [hy]))]

/-- The user blocks of a replaced group's state are those of `rqS`. -/
theorem ub_sU {st : MallocngState} {g : GroupDesc} {idx : Nat} {ns : SlotStatus} {fm : BitVec 32}
    {N : Nat} (hsi : StateInv st) (hg : g ∈ st.groups) :
    userBlocks (sU st g idx ns fm N) = userBlocks (rqS st g.groupId idx ns) := by
  rw [ub_eq, ub_eq]
  refine flatMap_map_eq _ _ UB st.groups (fun x hx => ?_)
  by_cases e : x.groupId = g.groupId
  · have := nodup_map_inj (si_ids hsi) hx hg e
    subst this
    rw [uG_eq rfl]
    simp only [rqG, if_true]
    rfl
  · rw [uG_ne e, rqG_ne e]

theorem image_l3 : InImage (libcAddr + 3#64) := by
  have := libc_image (libc_in 0 3 (by omega))
  simpa using this

end Q812CF
end

section
-- module Solutions.Q837L.Q812.CoreFree7
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
/-!
# q812 `__libc_free` (Brief M): the fast path's `freed_mask` store

* `VS.notEmpty`: when `self + (avail | freed) ≠ (2 << last) - 1` (the code's test), the group does
  not become all free;
* `mrepF`: `MRep` of `sU st g idx ns fm N` in the memory with `fm` stored at `meta + 28`, from `MRep`
  of the same state with `g`'s old `freed_mask`.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812CF

/-! ## Geometry of `meta` slots (copies of `Realloc3Y7`'s) -/

theorem pg_eq {B B' : BitVec 64} {c c' : Nat} (hB : B.toNat % 4096 = 0) (hB' : B'.toNat % 4096 = 0)
    (hT : B.toNat + 4096 ≤ 2 ^ 48) (hT' : B'.toNat + 4096 ≤ 2 ^ 48) (hc : c < 4096) (hc' : c' < 4096)
    (h : B + BitVec.ofNat 64 c = B' + BitVec.ofNat 64 c') : c = c' := by
  have := congrArg BitVec.toNat h
  rw [Q772.toNat_add_of _ _ (by omega), Q772.toNat_add_of _ _ (by omega)] at this
  omega

theorem metaForm {st : MallocngState} (hsi : StateInv st) {x : GroupDesc} (hx : x ∈ st.groups) :
    ∃ B : BitVec 64, ∃ k, B.toNat % 4096 = 0 ∧ B.toNat + 4096 ≤ 2 ^ 48 ∧ k ≤ 100 ∧
      x.metaAddr = B + BitVec.ofNat 64 (24 + 40 * k) := by
  obtain ⟨_, _, ⟨ma, hma, k, hk, hmeq⟩, _⟩ := si_wf hsi x hx
  have hc := si_metaAreas hsi ma hma
  unfold META_AREA_NSLOTS PURE_USER_VA_LIMIT at hc
  exact ⟨ma.base, k, hc.2.1, hc.2.2.2.1, by omega, hmeq⟩

theorem freeForm {st : MallocngState} (hsi : StateInv st) {x : BitVec 64} (hx : x ∈ st.freeMetaRing) :
    ∃ B : BitVec 64, ∃ k, B.toNat % 4096 = 0 ∧ B.toNat + 4096 ≤ 2 ^ 48 ∧ k ≤ 100 ∧
      x = B + BitVec.ofNat 64 (24 + 40 * k) := by
  obtain ⟨_, ma, hma, k, hk, rfl⟩ := si_freeMeta hsi x hx
  have hc := si_metaAreas hsi ma hma
  unfold META_AREA_NSLOTS PURE_USER_VA_LIMIT at hc
  exact ⟨ma.base, k, hc.2.1, hc.2.2.2.1, by omega, rfl⟩

theorem slot_eq {B B' : BitVec 64} {k k' y y' : Nat} (hB : B.toNat % 4096 = 0)
    (hB' : B'.toNat % 4096 = 0) (hT : B.toNat + 4096 ≤ 2 ^ 48) (hT' : B'.toNat + 4096 ≤ 2 ^ 48)
    (hk : k ≤ 100) (hk' : k' ≤ 100) (hy : y < 40) (hy' : y' < 40)
    (h : B + BitVec.ofNat 64 (24 + 40 * k) + BitVec.ofNat 64 y =
      B' + BitVec.ofNat 64 (24 + 40 * k') + BitVec.ofNat 64 y') :
    y = y' ∧ B + BitVec.ofNat 64 (24 + 40 * k) = B' + BitVec.ofNat 64 (24 + 40 * k') := by
  have h0 := h
  rw [add_ofNat_add_q837l, add_ofNat_add_q837l] at h
  have e := pg_eq hB hB' hT hT' (by omega) (by omega) h
  have hk : k = k' := by omega
  subst hk
  have hy : y = y' := by omega
  subst hy
  refine ⟨rfl, ?_⟩
  have := congrArg (fun a => a - BitVec.ofNat 64 y) h0
  simpa only [BitVec.add_sub_cancel] using this

/-! ## The store -/

section
variable {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {g : GroupDesc}
  {idx : Nat} {ns : SlotStatus} {fm : BitVec 32} {N : Nat}

theorem gfacts_gU {g : GroupDesc} (F : GFacts g) {ns : SlotStatus} (hns : slotInt ns = none)
    {idx : Nat} (fm : BitVec 32) : GFacts (gU g idx ns fm) := by
  refine ⟨F.stride, by simp [gU, F.len], F.fp, F.top, F.bound, fun k hk o r hs => ?_⟩
  have hk' : k < g.slots.length := by simpa [gU] using hk
  by_cases e : k = idx
  · subst e
    have : (gU g k ns fm).slots[k] = ns := by simp [gU]
    rw [this, hns] at hs; cases hs
  · have : (gU g idx ns fm).slots[k] = g.slots[k] := by simp [gU, List.getElem_set, Ne.symm e]
    rw [this] at hs
    exact F.slot k hk' o r hs

end

end Q812CF
end

section
-- module Solutions.Q837L.Q812.Realloc3S
/-!
# q812 `realloc` over `MInv_v3`: tools for the `mremap` path

One instruction below the realloc frame (`cst2`, for the `mremap` wrapper, `__syscall_ret` and
`__errno_location`, whose pcs lie below `0x100b238`: these steps run with the stack pointer below
the call's entry stack pointer); the outcomes of a MAYMOVE `mremap` of a plain anonymous
read-write mapping (`mremap_out`); and the observables of `Mem.remapRw`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q812R3S

open Q812C (TR)

/-! ## One step with the stack pointer below the entry's -/

theorem nns2 {t u : State} {pcv : BitVec 64} (hrun : u.status = .Running) (hpc : u.pc = pcv)
    (hsp : u.sp.toNat < t.sp.toNat) (hm : ¬ InMain pcv) : ¬ Arm64Ct.NStop InMain t u := by
  rintro ((⟨-, -, h1⟩ | ⟨c, h1⟩ | ⟨c, h1⟩) | h | h)
  · rw [h1] at hsp; omega
  · rw [hrun] at h1; cases h1
  · rw [hrun] at h1; cases h1
  · omega
  · rw [hpc] at h; exact hm h

/-- One instruction, the same in both runs, with the next states given, the stack pointer strictly
below the entry's. -/
theorem cst2 {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    (pcv : BitVec 64) (o : Nat) (i : Instr) (eff : List Effect) (T : Bool → State)
    (hdec : decode (Q772.word o) = some i) (hg : Q772.Good S) (hpc : ∀ b, (S b).pc = pcv)
    (hsp : ∀ b, (S b).sp.toNat < (s b).sp.toNat)
    (hx : ∀ b, execInstPure i (S b) = T b)
    (he : ∀ b, instEffects (S b) (T b) i = eff) (hc : Arm64Ct.Clean eff)
    (h : TR k s T Q)
    (ha : pcv = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain pcv := by unfold InMain; decide)
    (hi : i ≠ .system false 0#16 := by decide) :
    TR k s S Q :=
  Arm64Ct.treach_step (base := 0x1001000#64) (code := scriptElfAt) (len := 0xe000)
    (by decide) (by decide) pcv o i eff (fun b _ => T b) hdec ha ho h4 hi hg hpc
    (fun b => nns2 (hg b).2.1 (hpc b) (hsp b) hpv) hx he hc h

/-! ## `mremap` -/


/-! ## `remapRw`'s observables -/

/-! ## Instructions of the wrapper, `__syscall_ret` and `__errno_location` -/


/-! ## Memory helpers -/


/-! ## More instruction forms -/

end Q812R3S
end

section
-- module Solutions.Q837L.Q812.Realloc3W
/-!
# q812 `realloc` over `MInv_v3`: the `mremap` wrapper (`0x100d214`)

The wrapper `__mremap` (`__vm_wait` skipped: `MREMAP_FIXED` is not set), its `svc` (the kernel
`k`, `KernelOk`), `__syscall_ret` (`0x100b1fc`) with `__errno_location` (`0x100b0f0`) on an error
return, back to `0x100d104` in both runs: the run's registers `x19`–`x30` and stack pointer
restored, `x0` the result (`-1` after an error, the new base after a move), memory the kernel's
with the 0x90 stack bytes below the entry's stack pointer and, after an error, `errno` written.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q812R3S

open Q812C (TR rd_wr)

/-! ## `__syscall_ret`'s and the wrapper's epilogue (`0x100b214`–`0x100d254`) -/

/-! ## The wrapper's prologue (`0x100d214`–`0x100d240`) -/

/-! ## After the `svc`: `__syscall_ret` (`0x100d248`–`0x100b210`, then `0x100b214` or the
`errno` path) -/

theorem apartE (x a d : BitVec 64) (hd : x - a = d) (h1 : 8 ≤ d.toNat) (h2 : d.toNat + 8 ≤ 2 ^ 64) :
    Q772.Apart x 8 a 8 := by
  intro i hi
  unfold Q772.Off
  have : x + BitVec.ofNat 64 i - a = d + BitVec.ofNat 64 i := by rw [← hd]; bv_omega
  rw [this, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)]
  omega

end Q812R3S
end

section
-- module Solutions.Q837L.Q812.L2Step
/-!
# q812 level 2: lockstep stepping inside the allocator's helper functions (Brief K, item 3)

`SV E u X SP m v ps O`: a run state `u` inside an internal call, at pc `X`, stack pointer `SP`,
memory `m`, every general register `j` holding `v j`, flags `ps` (when known), operating-system
state `O`, and the other fields as at the base state `E`. One step lemma per instruction shape
(`stR` register write, `stF` flags, `stJ` jump, `stStp`/`stStpPre`/`stStr` stores, `stLdp`/
`stLdpPost`/`stLdrSp`/`stLdr` loads, `stMrs`), each the same instruction in both runs, below the
entry stack pointer of the enclosing call (`TR k s`), so never a stop.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812L2

open Q812C (TR rd_wr upd)

theorem SV.good {E u : State} {X SP : BitVec 64} {m : Memory} {v : BitVec 5 → BitVec 64}
    {ps : Option PState} {O : LinuxOsState} (h : SV E u X SP m v ps O) :
    Q772.Code u.mem ∧ u.status = .Running ∧ u.dit = true :=
  ⟨by rw [h.mem]; exact h.code, h.status, h.dit⟩

theorem SV.weak {E u : State} {X SP : BitVec 64} {m : Memory} {v : BitVec 5 → BitVec 64}
    {ps : Option PState} {O : LinuxOsState} (h : SV E u X SP m v ps O) : SV E u X SP m v none O :=
  ⟨h.pc, h.sp, h.mem, h.regs, fun _ hp => (by cases hp), h.vregs, h.status, h.dit, h.tp, h.fpsr,
    h.excl, h.os, h.code⟩

/-! ## The generic step -/

/-- One instruction, the same in both runs, below the enclosing call's entry stack pointer. -/
theorem gst {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}
    (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (o : Nat) (i : Instr) (eff : List Effect) (T : Bool → State)
    (hdec : decode (Q772.word o) = some i)
    (hx : ∀ b, execInstPure i (S b) = T b)
    (he : ∀ b, instEffects (S b) (T b) i = eff) (hc : Arm64Ct.Clean eff)
    (h : TR k s T Q)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide)
    (hi : i ≠ .system false 0#16 := by decide) :
    TR k s S Q :=
  Q812R3S.cst2 X o i eff T hdec (fun b => (hS b).good) (fun b => (hS b).pc)
    (fun b => by rw [(hS b).sp]; exact hlt b) hx he hc h ha ho h4 hpv hi

/-! ## Step shapes -/

/-- A compare: flags `p b`, next pc `Y`, no effects. -/
theorem stF {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}
    (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (o : Nat) (i : Instr) (Y : BitVec 64) (p : Bool → PState)
    (hdec : decode (Q772.word o) = some i)
    (hx : ∀ b, execInstPure i (S b) = { S b with pstate := p b, pc := Y })
    (h : ∀ T : Bool → State,
      (∀ b, SV (E b) (T b) Y SP (m b) (v b) (some (p b)) (O b)) → TR k s T Q)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide)
    (hi : i ≠ .system false 0#16 := by decide)
    (hcov : isDitCovered i = true := by rfl)
    (hbase : ∀ u u' : State, instEffectsBase u u' i = [] := by intros; rfl) :
    TR k s S Q := by
  refine gst hS hlt o i [] _ hdec hx (fun b => Q812W2.e_nil _ _ _ (hS b).dit hcov (hbase _ _))
    Q772.clean_nil (h _ (fun b => ?_)) ha ho h4 hpv hi
  have H := hS b
  exact ⟨rfl, H.sp, H.mem, H.regs, fun q hq => (by cases hq; rfl), H.vregs, H.status, H.dit, H.tp,
    H.fpsr, H.excl, H.os, H.code⟩

/-- A store: new memory `m' b`, next pc `Y`, effects `eff`. -/
theorem stM {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}
    (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (o : Nat) (i : Instr) (Y SP' : BitVec 64) (m' : Bool → Memory) (eff : List Effect)
    (hdec : decode (Q772.word o) = some i)
    (hx : ∀ b, execInstPure i (S b) = { S b with mem := m' b, sp := SP', pc := Y })
    (he : ∀ b, instEffects (S b) (execInstPure i (S b)) i = eff) (hc : Arm64Ct.Clean eff)
    (hcode : ∀ b, Q772.Code (m' b))
    (h : ∀ T : Bool → State,
      (∀ b, SV (E b) (T b) Y SP' (m' b) (v b) (ps b) (O b)) → TR k s T Q)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide)
    (hi : i ≠ .system false 0#16 := by decide) :
    TR k s S Q := by
  refine gst hS hlt o i eff _ hdec (fun b => rfl) he hc (h _ (fun b => ?_)) ha ho h4 hpv hi
  have H := hS b
  rw [hx b]
  exact ⟨rfl, rfl, rfl, H.regs, H.fl, H.vregs, H.status, H.dit, H.tp, H.fpsr, H.excl, H.os,
    hcode b⟩

/-- A load or a pair load: registers `R b` (as the function `v'`), stack pointer `SP'`, next pc
`Y`, effects `eff`. -/
theorem stL {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}
    (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (o : Nat) (i : Instr) (Y SP' : BitVec 64) (R : Bool → RegFile)
    (v' : Bool → BitVec 5 → BitVec 64) (eff : List Effect)
    (hdec : decode (Q772.word o) = some i)
    (hx : ∀ b, execInstPure i (S b) = { S b with regs := R b, sp := SP', pc := Y })
    (hR : ∀ b j, (R b).read j = v' b j)
    (he : ∀ b, instEffects (S b) (execInstPure i (S b)) i = eff) (hc : Arm64Ct.Clean eff)
    (h : ∀ T : Bool → State,
      (∀ b, SV (E b) (T b) Y SP' (m b) (v' b) (ps b) (O b)) → TR k s T Q)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide)
    (hi : i ≠ .system false 0#16 := by decide) :
    TR k s S Q := by
  refine gst hS hlt o i eff _ hdec (fun b => rfl) he hc (h _ (fun b => ?_)) ha ho h4 hpv hi
  have H := hS b
  rw [hx b]
  exact ⟨rfl, rfl, H.mem, hR b, H.fl, H.vregs, H.status, H.dit, H.tp, H.fpsr, H.excl, H.os,
    H.code⟩

/-! ## Instruction semantics -/

theorem x_nop (u : State) : execInstPure .nop u = { u with pc := u.pc + 4#64 } := by
  simp [execInstPure, CpuState.advancePC]

theorem x_adr (u : State) (d : BitVec 5) (off : BitVec 64) (hd : (d == 31#5) = false) :
    execInstPure (.adr false (.gpr d) off) u
      = { u with regs := u.regs.write d (u.pc + off), pc := u.pc + 4#64 } := by
  simp only [execInstPure, CpuState.writeReg64, CpuState.advancePC, hd, Bool.false_eq_true,
    if_false]

theorem x_adrp (u : State) (d : BitVec 5) (off : BitVec 64) (hd : (d == 31#5) = false) :
    execInstPure (.adr true (.gpr d) off) u
      = { u with regs := u.regs.write d ((u.pc &&& 0xfffffffffffff000#64) + off), pc := u.pc + 4#64 } :=
  Q772.exec_adrp u d off u.pc _ hd rfl rfl

theorem x_bl (u : State) (off : BitVec 64) :
    execInstPure (.bl off) u = { u with regs := u.regs.write 30 (u.pc + 4#64), pc := u.pc + off } := by
  simp [execInstPure, CpuState.writeReg64, CpuState.setPC]

theorem x_ret (u : State) :
    execInstPure (.ret (.gpr 30#5)) u = { u with pc := u.regs.read 30 } := by
  simp [execInstPure, CpuState.readReg64, CpuState.setPC]

/-! ## Stores and loads at the stack pointer -/

section mem

variable {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}

theorem sv_spAl (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b)) (hal : SP.toNat % 16 = 0)
    (b : Bool) : (S b).spAligned = true := Q812W2.spAl _ (by rw [(hS b).sp]; exact hal)

theorem sv_rwN (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b)) {a : BitVec 64} {n : Nat}
    (h : ∀ b, Q772.RwN (m b) a n) (b : Bool) : Q772.RwN (S b).mem a n := by
  rw [(hS b).mem]; exact h b

/-- `ldp xd1, xd2, [sp, #off]` -/
theorem stLdp (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (hal : SP.toNat % 16 = 0)
    (o : Nat) (d1 d2 : BitVec 5) (off X' : BitVec 64)
    (hdec : decode (Q772.word o) = some (.ldp .W64 false (.gpr d1) (.gpr d2) (.Offset .sp off)))
    (hr1 : ∀ b, Q772.RwN (m b) (SP + off) 8) (hr2 : ∀ b, Q772.RwN (m b) (SP + off + 8#64) 8)
    (h : ∀ T : Bool → State, (∀ b, SV (E b) (T b) X' SP (m b)
      (upd (upd (v b) d1 ((m b).read64 (SP + off))) d2 ((m b).read64 (SP + off + 8#64)))
      (ps b) (O b)) → TR k s T Q)
    (hd1 : (d1 == 31#5) = false := by decide) (hd2 : (d2 == 31#5) = false := by decide)
    (hX' : X + 4#64 = X' := by decide)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) : TR k s S Q := by
  have hal' := sv_spAl hS hal
  have q1 : ∀ b, Q772.RwN (S b).mem ((S b).sp + off) 8 := fun b => by
    rw [(hS b).sp]; exact sv_rwN hS hr1 b
  have q2 : ∀ b, Q772.RwN (S b).mem ((S b).sp + off + 8#64) 8 := fun b => by
    rw [(hS b).sp]; exact sv_rwN hS hr2 b
  refine stL hS hlt o _ X' SP
    (fun b => ((S b).regs.write d1 ((S b).mem.read64 (SP + off))).write d2 ((S b).mem.read64 (SP + off + 8#64)))
    _ [.memRead (SP + off) 8, .memRead (SP + off + 8#64) 8]
    hdec (fun b => ?_) (fun b j => ?_) (fun b => ?_) (Q772.clean_read2 _ _ _ _) h ha ho h4 hpv
    (fun e => by cases e)
  · rw [Q812W2.x_ldp _ _ _ _ (hal' b) (q1 b) (q2 b) hd1 hd2, (hS b).sp, (hS b).pc, hX']
  · show (((S b).regs.write d1 _).write d2 _).read j = _
    rw [rd_wr, rd_wr, (hS b).mem]; unfold upd
    split
    · rfl
    · split
      · rfl
      · exact (hS b).regs j
  · rw [Q812W2.e_ldp _ _ _ _ _ (hS b).dit (hal' b) (q1 b) (q2 b), (hS b).sp]

/-- `ldp x29, x30, [sp], #off` -/
theorem stLdpPost (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (hal : SP.toNat % 16 = 0)
    (o : Nat) (off X' : BitVec 64)
    (hdec : decode (Q772.word o) = some (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp off)))
    (hr1 : ∀ b, Q772.RwN (m b) SP 8) (hr2 : ∀ b, Q772.RwN (m b) (SP + 8#64) 8)
    (h : ∀ T : Bool → State, (∀ b, SV (E b) (T b) X' (SP + off) (m b)
      (upd (upd (v b) 29 ((m b).read64 SP)) 30 ((m b).read64 (SP + 8#64)))
      (ps b) (O b)) → TR k s T Q)
    (hX' : X + 4#64 = X' := by decide)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) : TR k s S Q := by
  have hal' := sv_spAl hS hal
  have q1 : ∀ b, Q772.RwN (S b).mem (S b).sp 8 := fun b => by
    rw [(hS b).sp]; exact sv_rwN hS hr1 b
  have q2 : ∀ b, Q772.RwN (S b).mem ((S b).sp + 8#64) 8 := fun b => by
    rw [(hS b).sp]; exact sv_rwN hS hr2 b
  refine stL hS hlt o _ X' (SP + off)
    (fun b => ((S b).regs.write 29 ((S b).mem.read64 SP)).write 30 ((S b).mem.read64 (SP + 8#64)))
    _ [.memRead SP 8, .memRead (SP + 8#64) 8]
    hdec (fun b => ?_) (fun b j => ?_) (fun b => ?_) (Q772.clean_read2 _ _ _ _) h ha ho h4 hpv
    (fun e => by cases e)
  · rw [Q812W2.x_ldpPost _ _ (hal' b) (q1 b) (q2 b), (hS b).sp, (hS b).pc, hX']
  · show (((S b).regs.write 29 _).write 30 _).read j = _
    rw [rd_wr, rd_wr, (hS b).mem]; unfold upd
    split
    · rfl
    · split
      · rfl
      · exact (hS b).regs j
  · rw [Q812W2.e_ldpPost _ _ _ (hS b).dit (hal' b) (q1 b) (q2 b), (hS b).sp]

end mem

/-! ## Casting a view -/

/-! ## Stack windows -/

theorem win_set {B x : BitVec 64} {n o : Nat} (hx : x.toNat = B.toNat - n + o) (ho : o + 8 ≤ n)
    (hn : n ≤ B.toNat) : Q772.InSet (Win B n) x 8 := by
  intro i hi
  unfold Win
  have : (x + BitVec.ofNat 64 i).toNat = x.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := B.isLt
    rw [Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega)]; omega
  omega

theorem win_rw {B x : BitVec 64} {n o : Nat} {m : Memory} (hW : ∀ a, Win B n a → IsRw m a)
    (hx : x.toNat = B.toNat - n + o) (ho : o + 8 ≤ n) (hn : n ≤ B.toNat) : Q772.RwN m x 8 :=
  fun i hi => hW _ (win_set hx ho hn i hi)

theorem toNat_addc (x : BitVec 64) (o : Nat) (h : x.toNat + o < 2 ^ 64) :
    (x + BitVec.ofNat 64 o).toNat = x.toNat + o := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show o < 2 ^ 64 by omega)]; exact Nat.mod_eq_of_lt h

theorem toNat_subc (x : BitVec 64) (n : Nat) (hn : n ≤ x.toNat) (hn' : 0 < n) (hn2 : n < 2 ^ 64) :
    (x + BitVec.ofNat 64 (2 ^ 64 - n)).toNat = x.toNat - n := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show 2 ^ 64 - n < 2 ^ 64 by omega)]
  have := x.isLt
  omega

end Q812L2
end

section
-- module Solutions.Q837L.Q812.CoreFreeV4_1
/-!
# q812 `__libc_free` (Brief M): stepping tools

`gst0`: one instruction at the entry stack pointer (before the prologue, and the final `ret`), not
a stop since its pc is not the return address. `stSvc2`, `svK2`, `vmwaitRun2`, `munmapRun2`: the
`L2Kern`/`L2Sub`/`L2Wrap` runs with the stack pointer strictly below the entry's in place of a
bound on the return address (free's caller `realloc` returns to `0x100cfb0`), and the `vmlock`
word off the stack window in place of a bound on the stack pointer.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CF4


open Q812C (TR rd_wr upd)
open Q812L2

theorem nns0 {t u : State} {pcv : BitVec 64} (hrun : u.status = .Running) (hpc : u.pc = pcv)
    (hra : pcv ≠ t.regs.read 30) (hsp : u.sp.toNat ≤ t.sp.toNat) (hm : ¬ InMain pcv) :
    ¬ Arm64Ct.NStop InMain t u := by
  rintro ((⟨-, h1, -⟩ | ⟨c, h1⟩ | ⟨c, h1⟩) | h | h)
  · rw [hpc] at h1; exact hra h1
  · rw [hrun] at h1; cases h1
  · rw [hrun] at h1; cases h1
  · omega
  · rw [hpc] at h; exact hm h

/-- One instruction at a stack pointer at most the entry's, its pc not the return address. -/
theorem gst0 {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}
    (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hle : ∀ b, SP.toNat ≤ (s b).sp.toNat) (hra : ∀ b, X ≠ (s b).regs.read 30)
    (o : Nat) (i : Instr) (eff : List Effect) (T : Bool → State)
    (hdec : decode (Q772.word o) = some i)
    (hx : ∀ b, execInstPure i (S b) = T b)
    (he : ∀ b, instEffects (S b) (T b) i = eff) (hc : Arm64Ct.Clean eff)
    (h : TR k s T Q)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide)
    (hi : i ≠ .system false 0#16 := by decide) :
    TR k s S Q :=
  Arm64Ct.treach_step (base := 0x1001000#64) (code := scriptElfAt) (len := 0xe000)
    (by decide) (by decide) X o i eff (fun b _ => T b) hdec ha ho h4 hi (fun b => (hS b).good)
    (fun b => (hS b).pc)
    (fun b => nns0 (hS b).good.2.1 (hS b).pc (hra b) (by rw [(hS b).sp]; exact hle b) hpv) hx he hc h


end Q812CF4
end

section
-- module Solutions.Q837L.Q812.CoreFreeV4_2
/-!
# q812 `__libc_free` (Brief M): the inlined `get_meta` and `get_nominal_size`

From `0x100b7f8` (after the prologue, `x0 = p`) through the in-band header, the group `meta`, its
`mem` back pointer, `last_idx`, the `avail_mask`/`freed_mask` checks, the `meta_area` check word,
the size-class checks and the nominal-size checks (`0x100b934`–`0x100b9cc`, `0x100bad4`–
`0x100bb18`), reading what `Q812Re.DF` describes, to `0x100b9d0` with `x19 = meta`,
`x20 = idx`, `x9 = last_idx`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CF4


open Q812C (TR rd_wr upd AZ fsub64 fsub32 flog)
open Q812L2
open Q812Re (gBase)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

section
variable {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}

/-- A load of `sz` bytes at `ea` into `d`. -/
theorem sLd (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (o : Nat) (w : Width) (sz : MemWidth) (d : BitVec 5)
    (addr : AddrMode) (ea : BitVec 64) (x : Bool → BitVec 64)
    (hdec : decode (Q772.word o) = some (.ldr w sz false (.gpr d) addr))
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hr : ∀ b, (m b).canRead ea sz.bytes = true)
    (hv : ∀ b, Q772.ldVal w ((m b).readSized sz false ea) = x b)
    (h : ∀ T : Bool → State,
      (∀ b, SV (E b) (T b) (X + 4#64) SP (m b) (upd (v b) d (x b)) (ps b) (O b)) → TR k s T Q)
    (hal : ∀ u : State, checkAddrSPAligned u addr = true := by intro; rfl)
    (hd : (d == 31#5) = false := by decide)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) :
    TR k s S Q := by
  have hrS : ∀ b, (S b).mem.canRead ea sz.bytes = true := fun b => by rw [(hS b).mem]; exact hr b
  refine stL hS hlt o _ (X + 4#64) SP (fun b => (S b).regs.write d (x b))
    (fun b => upd (v b) d (x b)) [.memRead ea sz.bytes] hdec (fun b => ?_) (fun b j => ?_)
    (fun b => ?_) (Q772.clean_read _ _) h ha ho h4 hpv (by simp)
  · rw [Q772.exec_ldr (S b) w sz d addr ea (x b) hd (hal _) (hea b) (hrS b)
      (by rw [(hS b).mem]; exact hv b), (hS b).pc, ← (hS b).sp]
  · show ((S b).regs.write d (x b)).read j = _
    rw [rd_wr, (hS b).regs]; rfl
  · exact Q772.eff_ldr _ _ w sz _ addr ea (hS b).dit (hal _) (by rw [hea b]) (hrS b)

/-- A conditional branch on known flags `p`. -/
theorem sBc {p : PState} (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (some p) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (o : Nat) (cond : CondCode) (off Y : BitVec 64)
    (hdec : decode (Q772.word o) = some (.bCond cond off))
    (hY : (if ConditionHolds cond p = true then X + off else X + 4#64) = Y)
    (h : ∀ T : Bool → State, (∀ b, SV (E b) (T b) Y SP (m b) (v b) (some p) (O b)) → TR k s T Q)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) :
    TR k s S Q := by
  refine stJ_q837l hS hlt o (.bCond cond off) Y hdec (fun b => ?_) h ha ho h4 hpv (by simp)
  have hf := (hS b).fl p rfl
  have hpc := (hS b).pc
  rw [← hY]
  cases hc : ConditionHolds cond p
  · simp only [execInstPure, CpuState.advancePC, hf, hc, hpc]; rfl
  · simp only [execInstPure, CpuState.setPC, hf, hc, hpc]; rfl

end

end Q812CF4
end

section
-- module Solutions.Q837L.Q812.CoreFreeV4_16
/-!
# q812 `__libc_free` (Brief M): the fast path from `0x100ba50` to the return
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CF4

open Q812CF

open Q812C (TR rd_wr upd)
open Q812L2

section
variable {env : HeapEnv} {p : HeapArgs} {s : Bool → State} {e : BitVec 64 × Nat}
  {st : MallocngState} {rs : List (BitVec 64 × Nat)} {g : GroupDesc} {idx aid off : Nat}

theorem bchoose {α : Sort _} {P : Bool → α → Prop} (h : ∀ b, ∃ x, P b x) :
    ∃ f : Bool → α, ∀ b, P b (f b) :=
  ⟨fun b => Classical.choose (h b), fun b => Classical.choose_spec (h b)⟩

end

end Q812CF4
end

section
-- module Solutions.Q837L.Q812.CoreFreeV4_28
/-!
# q812 `__libc_free` (Brief M): the slow path

`slowK'`: from `0x100ba70`, `__lock`'s check and the call to `nontrivial_free` (`runA70`,
`callNF`), the `__unlock` and the `munmap` of the mapping it returns (`afterNF`), the epilogue
(`epiRun`) and the stop (`finalS`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CF4

open Q812CF

open Q812C (TR rd_wr upd)
open Q812L2

theorem errno_wi2 {a : BitVec 64} (h : InErrno a) : InWritableImage a := by
  unfold InErrno InRange at h; unfold InWritableImage InRange
  have e : errnoAddr.toNat = 0x10110ac := rfl
  rw [e] at h; right
  have : (0x1010e78#64 : BitVec 64).toNat = 0x1010e78 := rfl
  rw [this]; omega

end Q812CF4
end

section
-- module Solutions.Q837L.Q812.CoreImplR
/-!
# q812 `__libc_malloc_impl` (Brief N): the slotted path's post

From the claimed state (`MBody` of `claimSlot st gPos idx`, after the inline claim or
`alloc_slot`), the commit `cmS` of the slot as `req` bytes at offset `off`, with `enframe`'s
writes: `MInvZ_v3` for `L ++ [(p, req)]` with the request's costs taken from the credits, and
`FreshBlock` for `p`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option linter.unusedVariables false

namespace Q812CI

theorem isLazy_eq (m : Memory) (a : BitVec 64) :
    m.isLazyFree a = match m.vmMeta a with
      | some v => v.lazyFree
      | none => false := by
  unfold Mem.isLazyFree Mem.vmMeta
  rcases m.cells a with _ | ⟨_ | ⟨p, v⟩, x⟩ <;> rfl

theorem isLazy_congr {m m' : Memory} {a : BitVec 64} (h : m'.vmMeta a = m.vmMeta a) :
    m'.isLazyFree a = m.isLazyFree a := by
  rw [isLazy_eq, isLazy_eq, h]

/-- `AvailNotLazy` depends on memory only through the VM metadata, and on the pure state only
through the uncarved `meta_area` pages. -/
theorem anl_vm {s s' : State} {st st' : MallocngState} (hv : ∀ a, s'.mem.vmMeta a = s.mem.vmMeta a)
    (h1 : st'.availMetaAreas = st.availMetaAreas) (h2 : st'.availMetaAreaBrk = st.availMetaAreaBrk)
    (h : AvailNotLazy s st) : AvailNotLazy s' st' := by
  intro i hi
  rw [h1] at hi; rw [h2, isLazy_congr (hv _)]; exact h i hi

end Q812CI
end

section
-- module Solutions.Q837L.Q812.NtFree_P1
/-!
# q812 `nontrivial_free` (Brief S): the vacated state, pure facts

* `si_lower`: `StateInv` survives lowering `nextAllocId` to a bound of every allocation id;
* `VD`: the facts `Vacated st gPos idx` names (the group `g`, the slot's header `h3`, the state
  `W` with the slot handed out again under the fresh id `st.nextAllocId`);
* `stF st g fm`: `st` with `g`'s `freed_mask` set to `fm`, its invariants when the slot's bit is set
  in `fm` and the group stays on its active ring (the freed-bit path).
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

/-! ## List helpers -/

theorem flatMap_disj {α β : Type} {f : α → List β} :
    ∀ {l : List α}, (l.flatMap f).Nodup → ∀ {x y : α}, x ∈ l → y ∈ l → x ≠ y → ∀ {b : β},
      b ∈ f x → b ∈ f y → False
  | [], _, _, _, hx, _, _, _, _, _ => by cases hx
  | z :: l, h, x, y, hx, hy, hxy, b, h1, h2 => by
    rw [List.flatMap_cons, List.nodup_append] at h
    obtain ⟨hz, hl, hd⟩ := h
    rcases List.mem_cons.1 hx with rfl | hx' <;> rcases List.mem_cons.1 hy with rfl | hy'
    · exact hxy rfl
    · exact hd b h1 b (List.mem_flatMap.2 ⟨y, hy', h2⟩) rfl
    · exact hd b h2 b (List.mem_flatMap.2 ⟨x, hx', h1⟩) rfl
    · exact flatMap_disj hl hx' hy' hxy h1 h2

theorem set_self' {α : Type} {l : List α} {i : Nat} (hi : i < l.length) {a : α} (h : l[i] = a) :
    l.set i a = l := by
  subst h; exact List.set_getElem_self hi

/-! ## Lowering `nextAllocId` -/

theorem si_lower {X : MallocngState} (h : StateInv X) {N : Nat}
    (ha : ∀ y ∈ X.groups, ∀ a ∈ userAllocIds y, a < N) :
    StateInv { X with nextAllocId := N } := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20, c21, c22, c23, c24, c25, c26, c27, c28⟩ := h
  refine ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20, c21, c22, c23, fun y hy => ?_, c25, c26, c27, c28⟩
  have hwf := c24 y hy
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19,
    d20, d21, d22, d23, d24⟩ := hwf
  refine ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19,
    d20, d21, d22, d23, fun j hj => ?_⟩
  show SC _ _ j _ _
  have hs := sc_of (c24 y hy) j hj
  unfold SC at hs ⊢
  split at hs
  · exact hs
  · rename_i aid req off heq
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hs
    refine ⟨a1, ha y hy aid ?_, a3, a4, a5, a6⟩
    unfold userAllocIds
    exact List.mem_filterMap.2 ⟨_, List.getElem_mem hj, by rw [heq]⟩
  · exact hs

/-! ## The vacated state -/

section
variable {st : MallocngState} {gPos idx : Nat} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

theorem VD.w (V : VD st gPos idx g h3 req off) :
    withUserSlot st gPos idx req off =
      { st with nextAllocId := st.nextAllocId + 1,
                groups := st.groups.set gPos (gw g idx st.nextAllocId req off) } := by
  unfold withUserSlot; rw [V.hg]; rfl

theorem VD.gget (V : VD st gPos idx g h3 req off) : st.groups[gPos]'V.gpos = g :=
  (List.getElem?_eq_some_iff.1 V.hg).2

theorem VD.mem (V : VD st gPos idx g h3 req off) : g ∈ st.groups :=
  List.mem_of_getElem? V.hg

theorem VD.sget (V : VD st gPos idx g h3 req off) : g.slots[idx]'V.hidx = .free (some h3) :=
  (List.getElem?_eq_some_iff.1 V.hs).2

theorem VD.wgroups (V : VD st gPos idx g h3 req off) :
    (withUserSlot st gPos idx req off).groups = st.groups.set gPos V.gW := by
  rw [V.w]

theorem VD.wmem (V : VD st gPos idx g h3 req off) : V.gW ∈ (withUserSlot st gPos idx req off).groups := by
  rw [V.wgroups]; exact List.mem_set V.gpos _

theorem VD.wNext (V : VD st gPos idx g h3 req off) :
    (withUserSlot st gPos idx req off).nextAllocId = st.nextAllocId + 1 := by
  rw [V.w]

theorem VD.wslot (V : VD st gPos idx g h3 req off) :
    V.gW.slots[idx]'(by simp [gw, V.hidx]) = .userAlloc st.nextAllocId req off := by
  simp [gw]

/-- `W` and its group `gW` as `CoreFree4`'s `VS`. -/
theorem VD.vs (V : VD st gPos idx g h3 req off) :
    VS (withUserSlot st gPos idx req off) V.gW idx st.nextAllocId req off :=
  ⟨V.hsi, V.wmem, by simp [gw, V.hidx], by simp [gw]⟩

theorem VD.ids (V : VD st gPos idx g h3 req off) : (st.groups.map GroupDesc.groupId).Nodup := by
  have h := si_ids V.hsi
  rw [V.wgroups, List.map_set] at h
  have e : (st.groups.map GroupDesc.groupId).set gPos V.gW.groupId = st.groups.map GroupDesc.groupId :=
    set_self' (by simpa using V.gpos) (by rw [List.getElem_map, V.gget]; rfl)
  rwa [e] at h

theorem VD.eq (V : VD st gPos idx g h3 req off) {x : GroupDesc} (hx : x ∈ st.groups)
    (h : x.groupId = g.groupId) : x = g :=
  nodup_map_inj V.ids hx V.mem h

/-- Replacing the group with `g`'s id: `W`'s groups and `st`'s give the same list. -/
theorem map_set_uG {l : List GroupDesc} {i : Nat} (hi : i < l.length) {a b : GroupDesc} {gid : Nat}
    (ha : a.groupId = gid) (hl : (l[i]'hi).groupId = gid) :
    (l.set i a).map (uG gid b) = l.map (uG gid b) := by
  rw [List.map_set, uG_eq ha]
  exact set_self' (by simpa using hi) (by rw [List.getElem_map, uG_eq hl])

/-! ## `st` with `g`'s `freed_mask` replaced -/

theorem gU_gW (V : VD st gPos idx g h3 req off) (fm : BitVec 32) :
    gU V.gW idx (.free (some h3)) fm = gF g fm := by
  have e : (g.slots.set idx (SlotStatus.userAlloc st.nextAllocId req off)).set idx
      (.free (some h3)) = g.slots := by
    rw [List.set_set, ← V.sget]; exact List.set_getElem_self _
  simp only [gU, gw, gF, e]

/-- The freed-bit state is `CoreFree3`'s replacement of `W`. -/
theorem VD.stF_eq (V : VD st gPos idx g h3 req off) (fm : BitVec 32) :
    stF st g fm = sU (withUserSlot st gPos idx req off) V.gW idx (.free (some h3)) fm
      st.nextAllocId := by
  unfold sU stF
  rw [V.w]
  show ({ st with groups := st.groups.map _ } : MallocngState) =
    { st with groups := (st.groups.set gPos V.gW).map (uG V.gW.groupId (gU V.gW idx (.free (some h3)) fm)) }
  rw [gU_gW V fm, map_set_uG V.gpos rfl (by rw [V.gget]; rfl)]
  rfl

theorem VD.stF_self (V : VD st gPos idx g h3 req off) : stF st g g.freedMask = st := by
  unfold stF
  have : st.groups.map (uG g.groupId (gF g g.freedMask)) = st.groups := by
    conv => rhs; rw [← List.map_id st.groups]
    refine List.map_congr_left (fun x hx => ?_)
    by_cases h : x.groupId = g.groupId
    · rw [uG_eq h, V.eq hx h]; rfl
    · rw [uG_ne h]; rfl
  rw [this]

end

/-! ## The freed-bit state's invariants -/

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_M1
/-!
# q812 `nontrivial_free` (Brief S): the entry run, `0x100b320`–`0x100b36c`

`stp x29, x30, [sp, #-0x20]!; mov w2, #2; mov x29, sp; stp x19, x20, [sp, #0x10]; mov x19, x0;
mov w0, #1; lsl w1, w0, w1` (`self`), the `meta` flags byte, `freed_mask`, `avail_mask`, the flags
halfword, `mask = freed | avail`, `all = (2 << last) - 1`, `sc`, and `cmp self + mask, all`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812NF

open Q812C (TR rd_wr upd fsub32)
open Q812L2
attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem win_rwN32 {B : BitVec 64} {m : Memory} (hB : 0x20 ≤ B.toNat)
    (hW : ∀ a, Win B 0x20 a → IsRw m a) (o : Nat) (ho : o + 8 ≤ 0x20) :
    Q772.RwN m (B + 0xffffffffffffffe0#64 + BitVec.ofNat 64 o) 8 := by
  have e : (B + 0xffffffffffffffe0#64).toNat = B.toNat - 0x20 :=
    toNat_subc B 0x20 hB (by decide) (by decide)
  exact win_rw hW (o := o) (by rw [toNat_addc _ o (by rw [e]; have := B.isLt; omega), e]) ho hB

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_X
open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q812NF

open Q812C (TR rd_wr upd)
open Q812L2

section
variable {k : State → State} {s : Bool → State} {Q : (Bool → State) → Prop}
    {E0 : Bool → State} {SP A : BitVec 64} {m : Bool → Memory} {O : Bool → LinuxOsState}
    {v0 : Bool → BitVec 5 → BitVec 64} {X1 : BitVec 32} {FM : BitVec 32}


attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd

/-- `0x100b7b0`–`0x100b7b8`: the restores and the return to `Y`. -/
theorem epiN {S : Bool → State} {E : Bool → State} {B SP Y : BitVec 64} {u : Bool → BitVec 5 → BitVec 64}
    (hS : ∀ b, SV (E b) (S b) 0x100b7b0#64 B (m b) (u b) none (O b))
    (hB : B + 0x20#64 = SP) (hlt : ∀ b, B.toNat < (s b).sp.toNat) (hsp : ∀ b, (s b).sp = SP)
    (hal : B.toNat % 16 = 0) (hra : ∀ b, 0x100b7b8#64 ≠ (s b).regs.read 30)
    (hr : ∀ b o, o + 8 ≤ 0x20 → Q772.RwN (m b) (B + BitVec.ofNat 64 o) 8)
    (hY : ∀ b, (m b).read64 (B + 8#64) = Y)
    (H : ∀ T : Bool → State, (∀ b, SV (E b) (T b) Y SP (m b)
      (upd (upd (upd (upd (u b) 19#5 ((m b).read64 (B + 0x10#64))) 20#5
        ((m b).read64 (B + 0x10#64 + 8#64))) 29#5 ((m b).read64 B)) 30#5 Y) none (O b)) → TR k s T Q) :
    TR k s S Q := by
  have e18 : B + 0x10#64 + 8#64 = B + BitVec.ofNat 64 0x18 := by bv_omega
  refine stLdp hS hlt hal 0xa7b0 19 20 0x10#64 0x100b7b4#64 rfl (fun b => hr b 0x10 (by omega))
    (fun b => by rw [e18]; exact hr b 0x18 (by omega)) (fun T hT' => ?_)
  refine stLdpPost hT' hlt hal 0xa7b4 0x20#64 0x100b7b8#64 rfl (fun b => by simpa using hr b 0 (by omega))
    (fun b => hr b 8 (by omega)) (fun T hT => ?_)
  clear hT'
  rw [hB] at hT
  have hle : ∀ b, SP.toNat ≤ (s b).sp.toNat := fun b => by rw [hsp b]; exact Nat.le_refl _
  refine Q812CF4.gst0 hT hle hra 0xa7b8 (.ret (.gpr 30#5)) [] (fun b => { T b with pc := Y }) rfl
    (fun b => by rw [x_ret, (hT b).regs]; simp [upd, hY b])
    (fun b => Q812W2.e_nil _ _ _ (hT b).dit rfl rfl) Q772.clean_nil (H _ (fun b => ?_))
  have h := hT b
  refine ⟨rfl, h.sp, h.mem, fun j => ?_, fun _ hp => (by cases hp), h.vregs, h.status, h.dit, h.tp,
    h.fpsr, h.excl, h.os, h.code⟩
  show (T b).regs.read j = _
  rw [h.regs j]
  unfold upd
  by_cases hj : j = 30#5 <;> simp [hj, hY b]

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_M2
/-!
# q812 `nontrivial_free` (Brief S): the contract's pre- and postcondition, the entry context, the stop

* `NPre`, `NPost`: the published contract's pre- and postcondition (`ml2_nontrivialFreeOk_v2`);
* `QN`: the stop condition `ctCallOut_of_treach` asks;
* `NC`: what both runs have at the entry;
* `finalN`: `QN` at a return whose memory differs from the entry's only in bytes of the call's
  footprint, read-write, neither frozen nor in the GOT.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812NF

open Q812C (TR rd_wr upd)
open Q812L2

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

theorem NC.sec (c : NC env p s) (b : Bool) : MSecPre env p (s b) := (c.pre b).2.2.2.1

theorem NC.sp (c : NC env p s) (b : Bool) : (s b).sp = (s false).sp := by
  cases b
  · rfl
  · exact c.low.2.2.2.2.2.2.2.1.symm

theorem NC.x30 (c : NC env p s) (b : Bool) : (s b).regs.read 30 = (s false).regs.read 30 := by
  cases b
  · rfl
  · exact (c.low.1 30 (c.sec false).2.1).symm

theorem NC.ra_ne (c : NC env p s) (b : Bool) (X : BitVec 64) (h1 : X ≠ 0x100ba94#64)
    (h2 : X ≠ 0x100b724#64) : X ≠ (s b).regs.read 30 := by
  intro e
  have := c.ra b
  rw [← e] at this
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at this
  rcases this with h | h
  · exact h1 h
  · exact h2 h

theorem heapStatic_not_frozen {a : BitVec 64} (h : HeapStatic a) : ¬ FrozenStatic a := by
  intro hf
  simp only [HeapStatic, InRange, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr] at h
  simp only [FrozenStatic, InGot, InRange, libcAddr, InVmlock, vmlockAddr, InThreadDesc,
    threadDescAddr, gotAddr, gotLen] at hf
  have e1 : (0x1011218#64 : BitVec 64).toNat = 0x1011218 := rfl
  have e2 : (0x1011000#64 : BitVec 64).toNat = 0x1011000 := rfl
  have e3 : (0x1011004#64 : BitVec 64).toNat = 0x1011004 := rfl
  rcases h with h | h | h <;> rcases hf with f | f | f | ⟨f, -⟩ <;> simp_all <;> omega

theorem heapStatic_not_got {a : BitVec 64} (h : HeapStatic a) : ¬ InGot a := fun hg =>
  heapStatic_not_frozen h (Or.inl hg)

/-- The image stays loaded when every byte written is read-write and off the GOT. -/
theorem imageLoaded_ofG {A : BitVec 64 → Prop} {s s' : State} (h : ImageLoaded s)
    (w : Q772.Wrote A s.mem s'.mem) (hA : ∀ x, A x → IsRw s.mem x ∧ ¬ InGot x) :
    ImageLoaded s' := by
  refine ⟨fun r hr hfr i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨a, b, c⟩ := h.1 r hr hfr i hi
    refine ⟨(w.perm _).trans a, Q812W2.mr_of (w.perm _) (w.vm _) b, (w.rd _ ?_).trans c⟩
    intro ha
    have hp := (hA _ ha).1.1
    rw [a] at hp
    have e : r.perm = Perm.rw := (Option.some.inj hp)
    rw [e] at hfr
    exact absurd hfr (by decide)
  · obtain ⟨a, b, c⟩ := h.2 i hi
    refine ⟨(w.perm _).trans a, Q812W2.mr_of (w.perm _) (w.vm _) b, (w.rd _ fun ha => ?_).trans c⟩
    refine (hA _ ha).2 ?_
    have hi' : i < 0x68 := hi
    unfold InGot
    rw [Q772.toNat_add_of gotAddr i (by show 0x100fe10 + i < 2 ^ 64; omega)]
    exact ⟨Nat.le_add_right _ _, by show 0x100fe10 + i < 0x100fe10 + 0x68; omega⟩

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_T1
/-!
# q812 `nontrivial_free` (Brief S): carrying `MBody` to a new pure state

`RT st st'`: every group of `st'` has a group of `st` with the same id, mapping length and address,
and `st'` has `st`'s `meta_area` pages, break and reservation count. Then `st'`'s regions lie in
`st`'s (`RT.reg`) and `MSep` carries over (`RT.msep`). `mbody_tr`: `MBody` of `st` at `s` gives
`MBody` of `st'` at `s'` from `MRep s' st'`, the same user blocks, the counts, the `meta` slots in
flight, and memory whose permissions, VM metadata and image bytes (outside the allocator's static
data) are unchanged.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812NF

section
variable {st st' : MallocngState}

theorem gKey_eq {x y : GroupDesc} (h : gKey x = gKey y) :
    x.groupId = y.groupId ∧ x.mapPages = y.mapPages ∧ x.groupAddr = y.groupAddr := by
  unfold gKey at h
  simp only [Prod.mk.injEq] at h
  exact h

theorem RT.top (R : RT st st') {a : BitVec 64} (h : InTopGroup st' a) : InTopGroup st a := by
  obtain ⟨y, hy, h1, h2⟩ := h
  obtain ⟨x, hx, e⟩ := R.sub y hy
  obtain ⟨-, e2, e3⟩ := gKey_eq e
  exact ⟨x, hx, by rw [e2]; exact h1, by rw [e2, e3]; exact h2⟩

theorem RT.meta (R : RT st st') {a : BitVec 64} : InMetaArea st' a ↔ InMetaArea st a := by
  unfold InMetaArea; rw [R.ma]

theorem RT.brk (R : RT st st') {a : BitVec 64} : InBrkArea st' a ↔ InBrkArea st a := by
  unfold InBrkArea; rw [R.bs, R.bc]

theorem RT.reg (R : RT st st') {rs : List (BitVec 64 × Nat)} {a : BitVec 64}
    (h : InMRegion st' rs a) : InMRegion st rs a := by
  rcases h with h | h | h | h
  · exact Or.inl (R.top h)
  · exact Or.inr (Or.inl (R.meta.1 h))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (R.brk.1 h)))

theorem RT.msep (R : RT st st') {env : HeapEnv} {rs : List (BitVec 64 × Nat)}
    (h : MSep env st rs) : MSep env st' rs := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨fun a ha => h1 a (R.reg ha), fun y1 hy1 y2 hy2 p1 p2 hid a r1 => ?_,
    fun a ha => ?_, h4, fun a ha => ?_, fun a ha => ?_, by rw [R.sh]; exact h7, h8⟩
  · obtain ⟨x1, hx1, e1⟩ := R.sub y1 hy1
    obtain ⟨x2, hx2, e2⟩ := R.sub y2 hy2
    obtain ⟨i1, m1, a1⟩ := gKey_eq e1
    obtain ⟨i2, m2, a2⟩ := gKey_eq e2
    rw [← m1, ← a1] at r1; rw [← m2, ← a2]
    exact h2 x1 hx1 x2 hx2 (by rw [m1]; exact p1) (by rw [m2]; exact p2)
      (by rw [i1, i2]; exact hid) a r1
  · obtain ⟨n1, n2⟩ := h3 a (R.top ha)
    exact ⟨n1, fun hb => n2 (R.brk.1 hb)⟩
  · exact fun hb => h5 a ha (R.brk.1 hb)
  · rcases h6 a (R.meta.1 ha) with h | h
    · exact Or.inl h
    · exact Or.inr (R.brk.2 h)

theorem libc_not_hs {a : BitVec 64} (h : InRange libcAddr 0x68 a) : ¬ HeapStatic a := by
  intro hs
  simp only [HeapStatic, InRange, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr, libcAddr] at h hs
  rcases hs with hs | hs | hs <;> bv_omega

theorem l3_not_hs : ¬ HeapStatic (libcAddr + 3#64) := by
  have := libc_not_hs (libc_in 0 3 (by omega))
  simpa using this

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_W1
/-!
# q812 `nontrivial_free` (Brief S): the entry's facts through `W`

`Vacated` gives `W = withUserSlot st gPos idx req off`, which meets `StateInv`. The vacated state
is `CoreFree3`'s replacement of `W` (`VD.pst`); `W`'s regions are `st`'s (`VD.rtW`, `VD.rtW'`), so
`MSep` carries to `W`; `W`'s user blocks are the live blocks and the vacated slot's (`VD.mabsW`).
The `freed_mask` bytes (`FW`) lie in the footprint, off the live blocks and the `meta` slots in
flight.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812NF

open Q812C (TR rd_wr upd)
open Q812L2

section
variable {st : MallocngState} {gPos idx : Nat} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

/-- The vacated state as a replacement of `W`. -/
theorem VD.pst (V : VD st gPos idx g h3 req off) :
    st = sU (withUserSlot st gPos idx req off) V.gW idx (.free (some h3)) V.gW.freedMask
      st.nextAllocId :=
  V.stF_self.symm.trans (V.stF_eq g.freedMask)

/-- `W`'s regions are `st`'s. -/
theorem VD.rtW (V : VD st gPos idx g h3 req off) : RT st (withUserSlot st gPos idx req off) := by
  refine ⟨fun y hy => ?_, by rw [V.w], by rw [V.w], by rw [V.w], by rw [V.w]⟩
  rw [V.wgroups] at hy
  rcases List.mem_or_eq_of_mem_set hy with h | h
  · exact ⟨y, h, rfl⟩
  · exact ⟨g, V.mem, by rw [h]; rfl⟩

theorem VD.rtW' (V : VD st gPos idx g h3 req off) : RT (withUserSlot st gPos idx req off) st := by
  refine ⟨fun y hy => ?_, by rw [V.w], by rw [V.w], by rw [V.w], by rw [V.w]⟩
  by_cases e : y.groupId = g.groupId
  · rw [V.eq hy e]; exact ⟨V.gW, V.wmem, rfl⟩
  · refine ⟨y, ?_, rfl⟩
    rw [V.wgroups]
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hy
    have hne : i ≠ gPos := by
      rintro rfl; exact e (by rw [V.gget])
    have : (st.groups.set gPos V.gW)[i]'(by simpa using hi) = st.groups[i] := by
      rw [List.getElem_set_ne (Ne.symm hne)]
    rw [← this]; exact List.getElem_mem _

/-- `W`'s user blocks: the live blocks and the vacated slot's. -/
theorem VD.mabsW (V : VD st gPos idx g h3 req off) {L : Live} (habs : MAbs st L) :
    MAbs (withUserSlot st gPos idx req off)
      (L ++ [(V.gW.slotAddr idx + BitVec.ofNat 64 (16 * off), req)]) := by
  obtain ⟨A, B, h1, h2⟩ := ub_split0 V.vs (some h3)
  have e : userBlocks st = A ++ B := by
    rw [← h2, ← ub_sU V.hsi V.wmem (fm := V.gW.freedMask) (N := st.nextAllocId), ← V.pst]
  unfold MAbs at *
  rw [h1]
  rw [e] at habs
  refine (habs.append_right _).trans ?_
  rw [List.append_assoc]
  exact List.Perm.append_left A (List.perm_append_singleton _ _)

/-- A `meta` slot of a carved `meta_area` page is not in flight if no group or free `meta` has it
... : the bytes of a group's `meta` are off the `meta` slots in flight. -/
theorem meta_noFlight {X : MallocngState} (hsi : StateInv X) {x : GroupDesc} (hx : x ∈ X.groups)
    {fl : List (BitVec 64)} (hfl : ∀ m ∈ fl, (∃ ma ∈ X.metaAreas, ∃ k < ma.carvedSlots,
      m = ma.base + BitVec.ofNat 64 (24 + 40 * k)) ∧ m ∉ X.groups.map GroupDesc.metaAddr)
    {y : Nat} (hy : y < 40) : ¬ InFlight fl (x.metaAddr + BitVec.ofNat 64 y) := by
  rintro ⟨m, hm, h1, h2⟩
  obtain ⟨⟨ma, hma, k, hk, rfl⟩, hn⟩ := hfl m hm
  have hc := si_metaAreas hsi ma hma
  unfold META_AREA_NSLOTS PURE_USER_VA_LIMIT at hc
  obtain ⟨B', k', hB', hT', hk', hM'⟩ := metaForm hsi hx
  have hmN : (ma.base + BitVec.ofNat 64 (24 + 40 * k)).toNat = ma.base.toNat + (24 + 40 * k) :=
    toNat_add_ofNat_q837l _ _ (by omega)
  have hxN : (x.metaAddr + BitVec.ofNat 64 y).toNat = B'.toNat + (24 + 40 * k') + y := by
    rw [hM', add_ofNat_add_q837l, toNat_add_ofNat_q837l _ _ (by omega)]; omega
  rw [hmN, hxN] at h1 h2
  have e : x.metaAddr + BitVec.ofNat 64 y =
      ma.base + BitVec.ofNat 64 (24 + 40 * k) + BitVec.ofNat 64 (B'.toNat + (24 + 40 * k') + y -
        (ma.base.toNat + (24 + 40 * k))) := by
    apply BitVec.eq_of_toNat_eq
    rw [hxN, toNat_add_ofNat_q837l (ma.base + BitVec.ofNat 64 (24 + 40 * k)) _ (by rw [hmN]; omega), hmN]
    omega
  rw [hM'] at e
  have := (slot_eq hB' hc.2.1 hT' hc.2.2.2.1 hk' (by omega) hy (by omega) e).2
  rw [← hM'] at this
  exact hn (this ▸ List.mem_map_of_mem hx)

end

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {g : GroupDesc}
  {h3 : BitVec 8 × BitVec 16} {req off : Nat}

theorem NC.mb (c : NC env p s) (b : Bool) : MBody env p.L p.st p.rs p.fl (s b) := (c.pre b).2.2.1
theorem NC.anl (c : NC env p s) (b : Bool) : AvailNotLazy (s b) p.st := (c.pre b).2.1

theorem NC.regs (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool) :
    (s b).regs.read 0 = g.metaAddr ∧ (s b).regs.read 1 = BitVec.ofNat 64 p.idx ∧
      StackOk p.stackLo (ntFreeStack g.sc) (s b) := by
  obtain ⟨g', hg', h0, h1, hs⟩ := (c.pre b).2.2.2.2.2.2
  rw [V.hg] at hg'
  cases hg'
  exact ⟨h0, h1, hs⟩

/-- `MSep` for `W`. -/
theorem NC.msepW (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) :
    MSep env (withUserSlot p.st p.gPos p.idx req off) p.rs :=
  V.rtW.msep (c.mb false).2.1

theorem NC.liveW (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) {a : BitVec 64}
    (ha : InMetaArea p.st a) : ¬ InLive p.L a := by
  intro hl
  refine meta_noLive V.hsi (c.msepW V) (V.mabsW (c.mb false).2.2.1) (V.rtW.meta.2 ha) ?_
  obtain ⟨e, he, hr⟩ := hl
  exact ⟨e, List.mem_append_left _ he, hr⟩

/-- The bytes of `g`'s `meta`: in the footprint, off `others` and the image. -/
theorem NC.metaFp (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) {y : Nat} (hy : y < 40) :
    (InMRegion p.st p.rs (g.metaAddr + BitVec.ofNat 64 y) ∧ ¬ InLive p.L (g.metaAddr + BitVec.ofNat 64 y) ∧
      ¬ InFlight p.fl (g.metaAddr + BitVec.ofNat 64 y)) ∧
    ¬ env.others (g.metaAddr + BitVec.ofNat 64 y) ∧ ¬ InImage (g.metaAddr + BitVec.ofNat 64 y) := by
  have hm : InMetaArea p.st (g.metaAddr + BitVec.ofNat 64 y) :=
    V.rtW'.meta.2 (metaIn V.hsi V.wmem hy)
  have hsep := (c.mb false).2.1.1 _ (Or.inr (Or.inl hm))
  have hfl := (c.mb false).2.2.2.2.2.2.2.2.2.2.1
  refine ⟨⟨Or.inr (Or.inl hm), c.liveW V hm, ?_⟩, hsep.2.2.1, hsep.2.2.2⟩
  refine meta_noFlight V.hsi V.wmem (fl := p.fl) (fun m hm' => ?_) hy
  obtain ⟨h1, -, h2⟩ := hfl.2 m hm'
  refine ⟨by rw [← V.rtW'.ma]; exact h1, fun hin => h2 ?_⟩
  rw [V.wgroups, List.map_set] at hin
  rcases List.mem_or_eq_of_mem_set hin with h | h
  · exact h
  · rw [h]; exact (List.mem_map_of_mem V.mem : g.metaAddr ∈ _)

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_F1b
/-!
# q812 `nontrivial_free` (Brief S): the frame and the `meta` reads at the entry

* `nM_rd`, `nM_wrote`, `nM_ML`: the prologue's frame (`nM`) read back, written only in the 32 bytes
  below the entry `sp`, and the same in both runs outside a set holding the frame;
* `frozen_image`: the frozen statics lie in the image;
* `zF_dec`: `last_idx` and `sizeclass` decoded from the flags byte and halfword;
* `NC.win`, `NC.meta`: the stack window's facts, and `g`'s `meta` words read through the frame.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812NF

open Q812C (TR rd_wr upd)
open Q812L2
open Q812CF4 (ML)

/-! ## The frame -/

theorem nM_rd (u : State) (B : BitVec 64) :
    (nM u B).read64 B = u.regs.read 29 ∧ (nM u B).read64 (B + 8#64) = u.regs.read 30 ∧
    (nM u B).read64 (B + 0x10#64) = u.regs.read 19 ∧
    (nM u B).read64 (B + 0x10#64 + 8#64) = u.regs.read 20 := by
  unfold nM
  refine ⟨?_, ?_, ?_, Q772.read64_write64_same _ _ _⟩
  · rw [Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xffffffffffffffe8#64 (by bv_omega)
      (by decide) (by decide)),
      Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xfffffffffffffff0#64 (by bv_omega)
      (by decide) (by decide)),
      Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xfffffffffffffff8#64 (by bv_omega)
      (by decide) (by decide)), Q772.read64_write64_same]
  · rw [Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xfffffffffffffff0#64 (by bv_omega)
      (by decide) (by decide)),
      Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xfffffffffffffff8#64 (by bv_omega)
      (by decide) (by decide)), Q772.read64_write64_same]
  · rw [Q772.read64_write64_apart _ _ _ _ (Q812R3S.apartE _ _ 0xfffffffffffffff8#64 (by bv_omega)
      (by decide) (by decide)), Q772.read64_write64_same]

theorem win32_set {SP : BitVec 64} (h32 : 0x20 ≤ SP.toNat) (o : Nat) (ho : o + 8 ≤ 0x20) :
    Q772.InSet (Win SP 0x20) (SP + 0xffffffffffffffe0#64 + BitVec.ofNat 64 o) 8 := by
  have e : (SP + 0xffffffffffffffe0#64).toNat = SP.toNat - 0x20 :=
    toNat_subc SP 0x20 h32 (by decide) (by decide)
  exact win_set (by rw [toNat_addc _ o (by rw [e]; have := SP.isLt; omega), e]) ho h32

/-- The prologue only writes its frame. -/
theorem nM_wrote {u : State} {SP : BitVec 64} (h32 : 0x20 ≤ SP.toNat)
    (hW : ∀ a, Win SP 0x20 a → IsRw u.mem a) :
    Q772.Wrote (Win SP 0x20) u.mem (nM u (SP + 0xffffffffffffffe0#64)) := by
  have r := fun o ho => win_rwN32 (m := u.mem) h32 hW o ho
  have st := fun o ho => win32_set h32 o ho
  have w1 := Q772.Wrote.w64_q837l (u.regs.read 29) (by simpa using st 0 (by omega))
    (by simpa using r 0 (by omega))
  have w2 := w1.trans_q837l (Q772.Wrote.w64_q837l (u.regs.read 30) (st 8 (by omega)) (w1.rwN (r 8 (by omega))))
  have w3 := w2.trans_q837l (Q772.Wrote.w64_q837l (u.regs.read 19) (st 0x10 (by omega))
    (w2.rwN (r 0x10 (by omega))))
  have e18 : SP + 0xffffffffffffffe0#64 + 0x10#64 + 8#64 =
      SP + 0xffffffffffffffe0#64 + BitVec.ofNat 64 0x18 := by bv_omega
  have w4 := w3.trans_q837l (Q772.Wrote.w64_q837l (a := SP + 0xffffffffffffffe0#64 + 0x10#64 + 8#64)
    (u.regs.read 20) (by rw [e18]; exact st 0x18 (by omega))
    (by rw [e18]; exact w3.rwN (r 0x18 (by omega))))
  exact w4

/-! ## The image -/

theorem frozen_image {a : BitVec 64} (h : FrozenStatic a) : InImage a := by
  simp only [FrozenStatic, InGot, InRange, libcAddr, InVmlock, vmlockAddr, InThreadDesc,
    threadDescAddr, gotAddr, gotLen] at h
  simp only [InImage, InRange]
  have e1 : (0x1000000#64 : BitVec 64).toNat = 0x1000000 := rfl
  rw [e1]
  rcases h with h | h | h | ⟨h, -⟩ <;> simp_all <;> omega

/-! ## The flags -/

/-! ## The entry's stack window and `meta` reads -/

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {g : GroupDesc}
  {h3 : BitVec 8 × BitVec 16} {req off : Nat}

/-- The 32 bytes below the entry `sp`. -/
theorem NC.win (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) :
    0x20 ≤ (s false).sp.toNat ∧ ∀ b a, Win (s false).sp 0x20 a →
      stackBelow p.stackLo (s b).sp a ∧ IsRw (s b).mem a ∧ ¬ InImage a ∧ env.others a := by
  have hk0 := (c.regs V false).2.2
  refine ⟨by have := hk0.1; unfold ntFreeStack at this; omega, fun b a ha => ?_⟩
  have hk := (c.regs V b).2.2
  have hb : stackBelow p.stackLo (s b).sp a := by
    have := hk.1; unfold ntFreeStack at this
    unfold Win at ha; unfold stackBelow; rw [c.sp b] at this ⊢; omega
  exact ⟨hb, (hk.2.2 a hb).1, (hk.2.2 a hb).2, (c.sec b).2.2 a hb⟩

theorem bytesAt_wr {A : BitVec 64 → Prop} {m m' : Memory} (w : Q772.Wrote A m m') {a : BitVec 64}
    {bs : List (BitVec 8)} (h : ∀ i < bs.length, ¬ A (a + BitVec.ofNat 64 i)) (hb : BytesAt m a bs) :
    BytesAt m' a bs := fun i hi =>
  ⟨w.isRw_q837l (hb i hi).1, by rw [w.rd _ (h i hi)]; exact (hb i hi).2⟩

/-- `g`'s `meta` bytes are off the stack window. -/
theorem NC.metaWin (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) {y : Nat} (hy : y < 40) :
    ¬ Win (s false).sp 0x20 (g.metaAddr + BitVec.ofNat 64 y) := fun hw =>
  (c.metaFp V hy).2.1 ((c.win V).2 false _ hw).2.2.2

theorem NC.metaWin' (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (o : Nat)
    {n : Nat} (hn : o + n ≤ 40) : ∀ i < n, ¬ Win (s false).sp 0x20 (g.metaAddr + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  intro i hi
  rw [add_ofNat_add_q837l]
  exact c.metaWin V (by omega)

/-- `g`'s `meta` words through the prologue's frame. -/
theorem NC.meta (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool) :
    U64At (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) (g.metaAddr + 32#64) (Q812C.zF g) ∧
    U32At (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) (g.metaAddr + 24#64) g.availMask ∧
    U32At (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) (g.metaAddr + 28#64) g.freedMask := by
  have hw := c.win V
  have W := nM_wrote (u := s b) hw.1 (fun a ha => ((hw.2 b a ha).2.1))
  have hgr := (c.mb b).1.2.2.2.1 g V.mem
  refine ⟨bytesAt_wr W (fun i hi => c.metaWin' V 32 (n := 8) (by omega) i (by simpa [leBytes64] using hi))
      hgr.2.2.2.2.2.1,
    bytesAt_wr W (fun i hi => c.metaWin' V 24 (n := 4) (by omega) i (by simpa [leBytes32] using hi))
      hgr.2.2.2.1,
    bytesAt_wr W (fun i hi => c.metaWin' V 28 (n := 4) (by omega) i (by simpa [leBytes32] using hi))
      hgr.2.2.2.2.1⟩

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_A1
/-!
# q812 `nontrivial_free` (Brief S): the `a_or` tail, `0x100b794` to the return

`aorTail`: from `0x100b794` (`x19 = meta`, `w1 = self`, the prologue's frame in place) through
`add x2, x19, #0x1c`, the `a_or` loop (`freed_mask |= self`), `mov x0, #0; mov x1, #0`, the
epilogue and `ret`, to the contract's stop `QN`, given the postcondition's pure and
representation clauses for any state whose memory is the final one.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812NF

open Q812C (TR rd_wr upd)
open Q812L2
open Q812CF4 (ML)

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {k : State → State}

theorem NC.hlt (c : NC env p s) (h32 : 0x20 ≤ (s false).sp.toNat) (b : Bool) :
    ((s false).sp + 0xffffffffffffffe0#64).toNat < (s b).sp.toNat := by
  rw [c.sp b, show (0xffffffffffffffe0#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 0x20) from rfl,
    toNat_subc _ 0x20 h32 (by decide) (by decide)]; omega

theorem B_add (SP : BitVec 64) : SP + 0xffffffffffffffe0#64 + 0x20#64 = SP := by bv_omega

theorem B_al {SP : BitVec 64} (h32 : 0x20 ≤ SP.toNat) (hal : SP.toNat % 16 = 0) :
    (SP + 0xffffffffffffffe0#64).toNat % 16 = 0 := by
  rw [show (0xffffffffffffffe0#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 0x20) from rfl,
    toNat_subc SP 0x20 h32 (by decide) (by decide)]; omega

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_A2
/-!
# q812 `nontrivial_free` (Brief S): the entry with the contract's values, and the freed-bit post

* `NC.entry`: `entryN` with `x0 = g.meta`, `w1 = idx` and `g`'s flags and masks read through the
  prologue's frame;
* `fF`, `stF_eq'`: the freed-bit state as `stM` (every group with `g`'s id gets the new mask);
* `postA`: the postcondition's pure and representation clauses for the freed-bit state at a return
  whose memory is the prologue's frame with the new `freed_mask` stored.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812NF

open Q812C (TR rd_wr upd fsub32)
open Q812L2
open Q812CF4 (ML)

/-! ## Small facts -/

theorem rd_w32_congr {m₁ m₂ : Memory} {a : BitVec 64} (h : m₁.read8 a = m₂.read8 a)
    (X : BitVec 64) (v : BitVec 32) : (m₁.write32 X v).read8 a = (m₂.write32 X v).read8 a := by
  unfold Mem.write32
  simp only [Q772.read8_write8]
  repeat' split
  all_goals first | rfl | exact h

/-! ## The freed-bit state as `stM` -/

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {k : State → State} {g : GroupDesc}
  {h3 : BitVec 8 × BitVec 16} {req off : Nat}

/-! ## The entry -/

/-! ## The frame's facts -/

theorem NC.frw (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool) :
    Q772.Wrote (Win (s false).sp 0x20) (s b).mem (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) :=
  nM_wrote (c.win V).1 (fun a ha => ((c.win V).2 b a ha).2.1)

/-- The bytes of the frame window: in the footprint, read-write, neither frozen nor in the GOT. -/
theorem NC.winA (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool) {a : BitVec 64}
    (ha : Win (s false).sp 0x20 a) :
    MFp p.L p.st p.rs p.fl p.stackLo (s b) a ∧ IsRw (s b).mem a ∧ ¬ FrozenStatic a ∧ ¬ InGot a := by
  obtain ⟨h1, h2, h3', -⟩ := (c.win V).2 b a ha
  exact ⟨Or.inr (Or.inr (Or.inr (Or.inl h1))), h2, fun hf => h3' (frozen_image hf),
    fun hg => h3' (frozen_image (Or.inl hg))⟩

/-! ## The freed-bit post -/

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_Q1
/-!
# q812 `nontrivial_free` (Brief S): a full group gets a free slot (`mask = 0`)

* `aorA`: from `0x100b794` with the prologue's frame as memory, the `a_or` tail to `QN` with the
  new state `stF p.st g (freed ||| self)`, given that state's invariants;
* `qRun`: `0x100b370`–`0x100b75c` when `mask = 0` and `sc < 48`: `cbnz w3` falls through,
  `cmp w0, #47; b.le`, `x3 = active[sc]`, `cmp x3, x19; b.eq` (to the `a_or` tail when the group
  heads its ring, else on to `queue` at `0x100b760`);
* `caseQH`: the case where the group heads its active ring.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812NF

open Q812C (TR rd_wr upd fsub32 fsub64)
open Q812L2
open Q812CF4 (ML)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem ctx_hs (j : Nat) (hj : j < 0x3a0) : HeapStatic (mallocCtxAddr + BitVec.ofNat 64 j) := by
  left
  simp only [InRange, mallocCtxAddr]
  have e : (0x1011218#64 + BitVec.ofNat 64 j).toNat = 0x1011218 + j :=
    toNat_add_ofNat_q837l _ _ (by simp; omega)
  rw [e]
  exact ⟨by simp, by simp; omega⟩

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {k : State → State} {g : GroupDesc}
  {h3 : BitVec 8 × BitVec 16} {req off : Nat}

theorem NC.ctxW (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool) (j : Nat)
    (hj : j < 0x3a0) : ¬ Win (s false).sp 0x20 (mallocCtxAddr + BitVec.ofNat 64 j) := fun hw =>
  ((c.win V).2 b _ hw).2.2.1 (heapStatic_image (ctx_hs j hj))

/-- A context word read through the prologue's frame. -/
theorem NC.ctx64 (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool) {j : Nat}
    (hj : j + 8 ≤ 0x3a0) {v : BitVec 64} (h : U64At (s b).mem (mallocCtxAddr + BitVec.ofNat 64 j) v) :
    U64At (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) (mallocCtxAddr + BitVec.ofNat 64 j) v :=
  bytesAt_wr (c.frw V b) (fun i hi => by
    rw [add_ofNat_add_q837l]; exact c.ctxW V b _ (by simp [leBytes64] at hi; omega)) h

theorem ctx_act {m : Memory} {st : MallocngState} (h : CtxRep m st) (sc : Nat) (hsc : sc < 48) :
    U64At m (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * sc)) (activeHeadMeta st sc) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h12, _⟩ := h
  exact h12 sc hsc

end


/-! ## The group heads its ring -/

theorem si_metas' {st : MallocngState} (hsi : StateInv st) :
    (st.groups.map GroupDesc.metaAddr).Nodup := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hsi
  exact h

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_E1
/-!
# q812 `nontrivial_free` (Brief S): `queue`, the ring with one group appended (lists)

`ringPrev`/`ringNext` of `A ++ [a]` against those of `A`.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

theorem getD_app_left {α : Type} (A : List α) (a d : α) {i : Nat} (hi : i < A.length) :
    (A ++ [a]).getD i d = A.getD i d := by
  simp [List.getD, List.getElem?_append_left hi]

theorem getD_app_right {α : Type} (A : List α) (a d : α) : (A ++ [a]).getD A.length d = a := by
  simp [List.getD]

theorem app_ne_empty {α : Type} (A : List α) (a : α) : (A ++ [a]).isEmpty = false := by
  cases A <;> rfl

theorem isEmpty_ne {α : Type} {A : List α} (h : 0 < A.length) : A.isEmpty = false := by
  cases A with
  | nil => simp at h
  | cons _ _ => rfl

/-- The new head's predecessor: the appended address. -/
theorem ringPrev_app0 (A : List (BitVec 64)) (a : BitVec 64) : ringPrev (A ++ [a]) 0 = a := by
  unfold ringPrev
  rw [app_ne_empty]
  simp only [Bool.false_eq_true, if_false, List.length_append, List.length_singleton]
  rw [show 0 + (A.length + 1) - 1 = A.length by omega, Nat.mod_eq_of_lt (by omega),
    getD_app_right]

theorem ringPrev_app (A : List (BitVec 64)) (a : BitVec 64) {i : Nat} (h1 : 1 ≤ i)
    (h2 : i < A.length) : ringPrev (A ++ [a]) i = ringPrev A i := by
  unfold ringPrev
  rw [app_ne_empty, isEmpty_ne (by omega)]
  simp only [Bool.false_eq_true, if_false, List.length_append, List.length_singleton]
  rw [show i + (A.length + 1) - 1 = (i - 1) + (A.length + 1) by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega), getD_app_left _ _ _ (by omega),
    show i + A.length - 1 = (i - 1) + A.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem ringPrev_appN (A : List (BitVec 64)) (a : BitVec 64) :
    ringPrev (A ++ [a]) A.length = A.getLast?.getD a := by
  unfold ringPrev
  rw [app_ne_empty]
  simp only [Bool.false_eq_true, if_false, List.length_append, List.length_singleton]
  rcases Nat.eq_zero_or_pos A.length with h | h
  · rw [List.length_eq_zero_iff.1 h]; simp [List.getD]
  · rw [show A.length + (A.length + 1) - 1 = (A.length - 1) + (A.length + 1) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), getD_app_left _ _ _ (by omega),
      List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    simp [List.getD, List.getElem?_eq_getElem (show A.length - 1 < A.length by omega)]

theorem ringNext_app (A : List (BitVec 64)) (a : BitVec 64) {i : Nat} (h2 : i + 1 < A.length) :
    ringNext (A ++ [a]) i = ringNext A i := by
  unfold ringNext
  rw [app_ne_empty, isEmpty_ne (by omega)]
  simp only [Bool.false_eq_true, if_false, List.length_append, List.length_singleton]
  rw [Nat.mod_eq_of_lt (by omega), getD_app_left _ _ _ h2, Nat.mod_eq_of_lt h2]

theorem ringNext_appL (A : List (BitVec 64)) (a : BitVec 64) (h : 0 < A.length) :
    ringNext (A ++ [a]) (A.length - 1) = a := by
  unfold ringNext
  rw [app_ne_empty]
  simp only [Bool.false_eq_true, if_false, List.length_append, List.length_singleton]
  rw [show A.length - 1 + 1 = A.length by omega, Nat.mod_eq_of_lt (by omega), getD_app_right]

theorem ringNext_appN (A : List (BitVec 64)) (a : BitVec 64) :
    ringNext (A ++ [a]) A.length = A.head?.getD a := by
  unfold ringNext
  rw [app_ne_empty]
  simp only [Bool.false_eq_true, if_false, List.length_append, List.length_singleton]
  rw [Nat.mod_self]
  cases A <;> simp [List.getD]

/-! ## `sU` with ring links and active rings replaced (after `CoreFree3`'s `UH`) -/

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_E2
/-!
# q812 `nontrivial_free` (Brief S): `queue`, the state's invariants

`eP st g`, `eN st g`, `eAr st g`: the ring links and active rings after `queue` appends `g` to the
ring of its class (`R ++ [g]`, `R = st.activeRings[g.sc]`): `g` gets the old tail and head as
neighbours, the head's `prev` and the tail's `next` become `g` (both, for a one-group ring); an
empty ring becomes `[g]` with `g` its own neighbour. `UQ.siE`: `StateInv` of the new state.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

theorem fmeta_mem {st : MallocngState} (hids : (st.groups.map GroupDesc.groupId).Nodup)
    {x : GroupDesc} (hx : x ∈ st.groups) : fmeta st x.groupId = x.metaAddr := by
  unfold fmeta
  cases hf : st.groups.find? (fun z => z.groupId == x.groupId) with
  | none =>
    have := List.find?_eq_none.1 hf x hx
    simp at this
  | some z =>
    have hz := List.mem_of_find?_eq_some hf
    have e := List.find?_some hf
    simp only [beq_iff_eq] at e
    show z.metaAddr = x.metaAddr
    rw [nodup_map_inj hids hz hx e]

theorem nodup_idx {α : Type} {l : List α} (h : l.Nodup) {i j : Nat} (hi : i < l.length)
    (hj : j < l.length) (e : l[i] = l[j]) : i = j := by
  have hp := List.pairwise_iff_getElem.1 h
  rcases Nat.lt_trichotomy i j with c | c | c
  · exact absurd e (hp i j hi hj c)
  · exact c
  · exact absurd e.symm (hp j i hj hi c)

section
variable {st : MallocngState} {g : GroupDesc} {idx : Nat} {ns : SlotStatus} {fm : BitVec 32}
  {N : Nat} {P Nx : GroupDesc → BitVec 64} {ar : List (List Nat)}

theorem si_ring {X : MallocngState} (hsi : StateInv X) (sc : Nat) (hsc : sc < X.activeRings.length) :
    RingOk X sc (X.activeRings[sc]'hsc) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hsi
  exact h sc hsc

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_E3
/-!
# q812 `nontrivial_free` (Brief S): `queue`, the vacated state

The group of a `Vacated` state with no bit in a mask, not its ring's head, is off its ring;
`queue` appends it and `a_or` sets its slot's `freed_mask` bit. `VD.invQ`: the new state
`stQ` (on `st`'s groups: `stM` of `lk (eP W gW) (eN W gW) ∘ fF g.groupId fm`) meets `StateInv`,
`MExtraInv` and `NoEmptyTrimmed`.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

/-- `fmeta` depends only on the ids and `meta` addresses. -/
theorem find_pr (i : Nat) : ∀ (l1 l2 : List GroupDesc),
    l1.map (fun x => (x.groupId, x.metaAddr)) = l2.map (fun x => (x.groupId, x.metaAddr)) →
    (match l1.find? (fun x => x.groupId == i) with
      | some x => x.metaAddr
      | none => 0#64) =
    (match l2.find? (fun x => x.groupId == i) with
      | some x => x.metaAddr
      | none => 0#64)
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: l1, b :: l2, h => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rw [List.find?_cons, List.find?_cons, h1]
    cases (b.groupId == i)
    · exact find_pr i l1 l2 h3
    · exact h2

section
variable {st : MallocngState} {gPos idx : Nat} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

theorem VD.fmetaW (V : VD st gPos idx g h3 req off) (i : Nat) :
    fmeta (withUserSlot st gPos idx req off) i = fmeta st i := by
  unfold fmeta
  refine find_pr i _ _ ?_
  rw [V.wgroups, List.map_set]
  exact set_self' (by simpa using V.gpos) (by rw [List.getElem_map, V.gget]; rfl)

/-- `activeHeadMeta` by `fmeta`. -/
theorem ahm_eq (X : MallocngState) (sc : Nat) :
    activeHeadMeta X sc = ((X.activeRings.getD sc []).head?.map (fmeta X)).getD 0#64 := by
  unfold activeHeadMeta
  cases (X.activeRings.getD sc []).head? with
  | none => rfl
  | some i => rfl

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_E4
/-!
# q812 `nontrivial_free` (Brief S): `MRep` after stores to ring links, masks and active heads

`LW st a`: `a` is a byte of the `prev`, `next` or `freed_mask` word of a group's `meta`;
`ActW a`: `a` is a byte of an active-ring head word of `__malloc_context`. `mrepL`: when memory
changes only at such bytes, and holds there the new links, masks and heads, `MRep` passes to
`stM st f ar` for any `f` that changes only those three fields.
(After `CoreFree7.mrepF`, which does this for one `freed_mask` word.)
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

theorem act_img {a : BitVec 64} (h : ActW a) : InImage a := by
  obtain ⟨j, hj, rfl⟩ := h
  exact heapStatic_image (ctx_hs _ (by omega))

theorem ctx_notAct (o : Nat) (ho : o < 0x50 ∨ (0x1d0 ≤ o ∧ o < 0x3a0)) :
    ¬ ActW (mallocCtxAddr + BitVec.ofNat 64 o) := by
  rintro ⟨j, hj, he⟩
  have := congrArg BitVec.toNat he
  rw [toNat_add_ofNat_q837l _ _ (by simp [mallocCtxAddr]; omega),
    toNat_add_ofNat_q837l _ _ (by simp [mallocCtxAddr]; omega)] at this
  omega

theorem lock_notAct (i : Nat) (hi : i < 4) : ¬ ActW (mallocLockAddr + BitVec.ofNat 64 i) := by
  rintro ⟨j, hj, he⟩
  have := congrArg BitVec.toNat he
  rw [toNat_add_ofNat_q837l _ _ (by simp [mallocLockAddr]; omega),
    toNat_add_ofNat_q837l _ _ (by simp [mallocCtxAddr]; omega)] at this
  simp [mallocLockAddr, mallocCtxAddr] at this
  omega

theorem repl_notAct (i : Nat) (hi : i < 4) : ¬ ActW (mallocReplacedAddr + BitVec.ofNat 64 i) := by
  rintro ⟨j, hj, he⟩
  have := congrArg BitVec.toNat he
  rw [toNat_add_ofNat_q837l _ _ (by simp [mallocReplacedAddr]; omega),
    toNat_add_ofNat_q837l _ _ (by simp [mallocCtxAddr]; omega)] at this
  simp [mallocReplacedAddr, mallocCtxAddr] at this
  omega

theorem lock_hs (i : Nat) (hi : i < 4) : HeapStatic (mallocLockAddr + BitVec.ofNat 64 i) := by
  right; left
  simp only [InRange, mallocLockAddr]
  rw [toNat_add_ofNat_q837l _ _ (by simp; omega)]
  simp; omega

theorem repl_hs (i : Nat) (hi : i < 4) : HeapStatic (mallocReplacedAddr + BitVec.ofNat 64 i) := by
  right; right
  simp only [InRange, mallocReplacedAddr]
  rw [toNat_add_ofNat_q837l _ _ (by simp; omega)]
  simp; omega

section
variable {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)}

theorem meta_reg (hsi : StateInv st) {x : GroupDesc} (hx : x ∈ st.groups) {y : Nat} (hy : y < 40) :
    InMRegion st rs (x.metaAddr + BitVec.ofNat 64 y) :=
  Or.inr (Or.inl (metaIn hsi hx hy))

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_E5
/-!
# q812 `nontrivial_free` (Brief S): `queue`, helpers for the run

* `x_cbz64T`, `sStpG` (a pair store through a register; after `AllocMetaV3_G`);
* `mDisj`, `bw64`, `bw32`: words of distinct `meta`s (or distinct offsets of one) are apart, so a
  store to one keeps the bytes of the other;
* `VD.ringQ`: the head and tail of a non-empty ring; `VD.ahm0`: the head word is zero iff the ring
  is empty;
* `NC.metaFpX`: any group's `meta` bytes lie in the call's footprint.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812NF

open Q812C (TR rd_wr upd)
open Q812L2

theorem x_cbz64T (u : State) (r : BitVec 5) (off : BitVec 64) (hr : (r == 31#5) = false)
    (h : u.regs.read r = 0#64) :
    execInstPure (.cbz .W64 false (.gpr r) off) u = { u with pc := u.pc + off } := by
  simp [execInstPure, CpuState.readReg, CpuState.readReg64, hr, h, CpuState.setPC]

theorem x_stpG (u : State) (rt1 rt2 : Reg) (addr : AddrMode) (ea : BitVec 64)
    (hal : checkAddrSPAligned u addr = true) (hea : evalAddrMode u addr = (ea, none))
    (hw1 : Q772.RwN u.mem ea 8) (hw2 : Q772.RwN u.mem (ea + 8#64) 8) :
    execInstPure (.stp .W64 rt1 rt2 addr) u =
      { u with
        mem := (u.mem.write64 ea (u.readReg64 rt1)).write64 (ea + 8#64) (u.readReg64 rt2)
        pc := u.pc + 4#64 } := by
  simp only [execInstPure, execStp, hal, hea, MemWidth.bytes, Q772.canWrite_rw hw1,
    Q772.canWrite_rw hw2, Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self,
    Mem.writeSized, CpuState.setMem, CpuState.advancePC]

theorem e_stpG (u u' : State) (rt1 rt2 : Reg) (addr : AddrMode) (ea : BitVec 64)
    (hd : u.dit = true) (hal : checkAddrSPAligned u addr = true) (hea : (evalAddrMode u addr).1 = ea)
    (hw1 : Q772.RwN u.mem ea 8) (hw2 : Q772.RwN u.mem (ea + 8#64) 8) :
    instEffects u u' (.stp .W64 rt1 rt2 addr) = [.memWrite ea 8, .memWrite (ea + 8#64) 8] := by
  simp only [instEffects, hd, isDitCovered, if_true, instEffectsBase, hal, hea, pairMemWidth,
    MemWidth.bytes, Q772.canWrite_rw hw1, Q772.canWrite_rw hw2, Bool.not_true,
    Bool.false_eq_true, if_false, Bool.and_self]

section
variable {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}

/-- `stp rt1, rt2, [addr]` of `x1 b`, `x2 b` at `ea`. -/
theorem sStpG (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (o : Nat) (rt1 rt2 : Reg)
    (addr : AddrMode) (ea : BitVec 64) (x1 x2 : Bool → BitVec 64)
    (hdec : decode (Q772.word o) = some (.stp .W64 rt1 rt2 addr))
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hw1 : ∀ b, Q772.RwN (m b) ea 8) (hw2 : ∀ b, Q772.RwN (m b) (ea + 8#64) 8)
    (hv1 : ∀ b, (S b).readReg64 rt1 = x1 b) (hv2 : ∀ b, (S b).readReg64 rt2 = x2 b)
    (h : ∀ T : Bool → State,
      (∀ b, SV (E b) (T b) (X + 4#64) SP (((m b).write64 ea (x1 b)).write64 (ea + 8#64) (x2 b))
        (v b) (ps b) (O b)) → TR k s T Q)
    (hal : ∀ u : State, checkAddrSPAligned u addr = true := by intro; rfl)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) :
    TR k s S Q := by
  have r1 : ∀ b, Q772.RwN (S b).mem ea 8 := fun b => by rw [(hS b).mem]; exact hw1 b
  have r2 : ∀ b, Q772.RwN (S b).mem (ea + 8#64) 8 := fun b => by rw [(hS b).mem]; exact hw2 b
  refine Q812L2.stM hS hlt o _ (X + 4#64) SP
    (fun b => ((m b).write64 ea (x1 b)).write64 (ea + 8#64) (x2 b))
    [.memWrite ea 8, .memWrite (ea + 8#64) 8] hdec (fun b => ?_) (fun b => ?_)
    (Q772.clean_write2 _ _ _ _) (fun b => ?_) h ha ho h4 hpv (fun e => by cases e)
  · rw [x_stpG (S b) rt1 rt2 addr ea (hal _) (hea b) (r1 b) (r2 b), hv1 b, hv2 b, (hS b).mem,
      (hS b).pc, ← (hS b).sp]
  · exact e_stpG _ _ rt1 rt2 addr ea (hS b).dit (hal _) (by rw [hea b]) (r1 b) (r2 b)
  · exact Q772.code_write64_q837l _ (Q772.code_write64_q837l _ (hS b).code (hw1 b))
      (Q772.rwN_write64_q837l _ _ (hw2 b))

end

theorem rd_w64_congr {m₁ m₂ : Memory} {a : BitVec 64} (h : m₁.read8 a = m₂.read8 a)
    (X : BitVec 64) (v : BitVec 64) : (m₁.write64 X v).read8 a = (m₂.write64 X v).read8 a := by
  unfold Mem.write64
  simp only [Q772.read8_write8]
  repeat' split
  all_goals first | rfl | exact h

/-! ## `meta` words -/

/-! ## The ring of the vacated group -/

section
variable {st : MallocngState} {gPos idx : Nat} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

theorem VD.memSt (V : VD st gPos idx g h3 req off) {x : GroupDesc}
    (hx : x ∈ (withUserSlot st gPos idx req off).groups) (h : x.groupId ≠ g.groupId) :
    x ∈ st.groups := by
  rw [V.wgroups] at hx
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hx
  by_cases e : i = gPos
  · subst e; simp at he; exact absurd (he ▸ rfl) h
  · rw [List.getElem_set_ne (Ne.symm e)] at he
    rw [← he]; exact List.getElem_mem _

theorem VD.memW (V : VD st gPos idx g h3 req off) {x : GroupDesc} (hx : x ∈ st.groups)
    (h : x.groupId ≠ g.groupId) : x ∈ (withUserSlot st gPos idx req off).groups := by
  rw [V.wgroups]
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hx
  by_cases e : i = gPos
  · subst e; rw [V.gget] at he; exact absurd (he ▸ rfl) h
  · have hi' : i < (st.groups.set gPos V.gW).length := by simpa using hi
    have : (st.groups.set gPos V.gW)[i] = x := by rw [List.getElem_set_ne (Ne.symm e)]; exact he
    rw [← this]; exact List.getElem_mem _

/-- Every group of `st` has a group of `W` at the same `meta`, `group` and footprint. -/
theorem VD.geo (V : VD st gPos idx g h3 req off) {x : GroupDesc} (hx : x ∈ st.groups) :
    ∃ x' ∈ (withUserSlot st gPos idx req off).groups, x'.metaAddr = x.metaAddr ∧
      x'.groupAddr = x.groupAddr ∧ fpLen x' = fpLen x := by
  by_cases h : x.groupId = g.groupId
  · rw [V.eq hx h]; exact ⟨V.gW, V.wmem, rfl, rfl, rfl⟩
  · exact ⟨x, V.memW hx h, rfl, rfl, rfl⟩

end

/-! ## Footprint of any group's `meta` -/

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {g : GroupDesc}
  {h3 : BitVec 8 × BitVec 16} {req off : Nat}

theorem NC.metaFpX (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) {x : GroupDesc}
    (hx : x ∈ (withUserSlot p.st p.gPos p.idx req off).groups) {y : Nat} (hy : y < 40) :
    (InMRegion p.st p.rs (x.metaAddr + BitVec.ofNat 64 y) ∧ ¬ InLive p.L (x.metaAddr + BitVec.ofNat 64 y) ∧
      ¬ InFlight p.fl (x.metaAddr + BitVec.ofNat 64 y)) ∧
    ¬ env.others (x.metaAddr + BitVec.ofNat 64 y) ∧ ¬ InImage (x.metaAddr + BitVec.ofNat 64 y) := by
  have hm : InMetaArea p.st (x.metaAddr + BitVec.ofNat 64 y) :=
    V.rtW'.meta.2 (metaIn V.hsi hx hy)
  have hsep := (c.mb false).2.1.1 _ (Or.inr (Or.inl hm))
  have hfl := (c.mb false).2.2.2.2.2.2.2.2.2.2.1
  refine ⟨⟨Or.inr (Or.inl hm), c.liveW V hm, ?_⟩, hsep.2.2.1, hsep.2.2.2⟩
  refine meta_noFlight V.hsi hx (fl := p.fl) (fun m hm' => ?_) hy
  obtain ⟨h1, -, h2⟩ := hfl.2 m hm'
  refine ⟨by rw [← V.rtW'.ma]; exact h1, fun hin => h2 ?_⟩
  rw [V.wgroups, List.map_set] at hin
  rcases List.mem_or_eq_of_mem_set hin with h | h
  · exact h
  · rw [h]; exact (List.mem_map_of_mem V.mem : g.metaAddr ∈ _)

/-- A `meta` byte is off the stack window. -/
theorem NC.metaWinX (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) {x : GroupDesc}
    (hx : x ∈ (withUserSlot p.st p.gPos p.idx req off).groups) {y : Nat} (hy : y < 40) :
    ¬ Win (s false).sp 0x20 (x.metaAddr + BitVec.ofNat 64 y) := fun hw =>
  (c.metaFpX V hx hy).2.1 ((c.win V).2 false _ hw).2.2.2

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_E6
/-!
# q812 `nontrivial_free` (Brief S): `queue`, the stores

`chN m M H T`: the four stores of `queue` into a non-empty ring with head `meta` `H` and tail
`meta` `T` (`g->next = H; g->prev = T; T->next = g; H->prev = g`); `chE m M a`: the three stores
into an empty ring (`g->prev = g->next = g; active[sc] = g`, the head word at `a`). The words each
store leaves, and the words they keep.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

theorem u64w {m : Memory} {a v : BitVec 64} (h : Q772.RwN m a 8) : U64At (m.write64 a v) a v := by
  have W := Q772.Wrote.w64_q837l (A := fun _ => True) v (fun _ _ => trivial) h
  intro i hi
  have hi8 : i < 8 := by simpa [leBytes64] using hi
  refine ⟨W.isRw_q837l (h i hi8), ?_⟩
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  unfold Mem.write64
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [Q772.read8_write8, BitVec.add_right_inj, if_true,
      if_false] <;> rfl

/-! ## The empty ring -/

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_E7
/-!
# q812 `nontrivial_free` (Brief S): `queue`, entry facts

The vacated group's links are zero (it is off its ring); every group of `W` has its link and
`freed_mask` words in the entry memory and through the prologue's frame; the queued state's
active heads (`ahmQ`); the group maps `fQ` field by field.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812C (TR rd_wr upd)
open Q812L2

theorem u32w {m : Memory} {a : BitVec 64} (v : BitVec 32) (h : Q772.RwN m a 4) :
    U32At (m.write32 a v) a v := by
  intro i hi
  have hi4 : i < 4 := by simpa [leBytes32] using hi
  refine ⟨(Q772.Wrote.w32 (A := fun _ => True) v (fun _ _ => trivial) h).isRw_q837l (h i hi4), ?_⟩
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  unfold Mem.write32
  rcases this with rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [Q772.read8_write8, BitVec.add_right_inj, if_true,
      if_false] <;> rfl

section
variable {st : MallocngState} {gPos idx : Nat} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

theorem VD.idW (V : VD st gPos idx g h3 req off) {x : GroupDesc}
    (hx : x ∈ (withUserSlot st gPos idx req off).groups) (h : x.groupId = g.groupId) : x = V.gW :=
  nodup_map_inj (si_ids V.hsi) hx V.wmem h

theorem VD.gfX (V : VD st gPos idx g h3 req off) {x : GroupDesc} (hx : x ∈ st.groups) : GFacts x := by
  by_cases h : x.groupId = g.groupId
  · rw [V.eq hx h]
    have := gfacts_gU (gfacts (si_wf V.hsi _ V.wmem)) (ns := .free (some h3)) rfl (idx := idx)
      g.freedMask
    rw [gU_gW V] at this
    exact this
  · exact gfacts (si_wf V.hsi _ (V.memW hx h))

/-- `metaAddr` determines the group of `W`. -/
theorem VD.metaInj (V : VD st gPos idx g h3 req off) {x y : GroupDesc}
    (hx : x ∈ (withUserSlot st gPos idx req off).groups) (hy : y ∈ (withUserSlot st gPos idx req off).groups)
    (h : x.metaAddr = y.metaAddr) : x = y :=
  nodup_map_inj (si_metas' V.hsi) hx hy h

end

/-! ## Entry memory -/

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {g : GroupDesc}
  {h3 : BitVec 8 × BitVec 16} {req off : Nat}

/-- A `meta` word of a group of `W` through the prologue's frame. -/
theorem NC.nmX (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool) {x : GroupDesc}
    (hx : x ∈ (withUserSlot p.st p.gPos p.idx req off).groups) {o n : Nat} (ho : o + n ≤ 40)
    {bs : List (BitVec 8)} (hl : bs.length = n)
    (h : BytesAt (s b).mem (x.metaAddr + BitVec.ofNat 64 o) bs) :
    BytesAt (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) (x.metaAddr + BitVec.ofNat 64 o) bs :=
  bytesAt_wr (c.frw V b) (fun i hi => by rw [add_ofNat_add_q837l]; exact c.metaWinX V hx (by omega)) h

/-- Every group of `W` has a group of `st` with the same `meta` words in memory. -/
theorem NC.grW (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool) {x : GroupDesc}
    (hx : x ∈ (withUserSlot p.st p.gPos p.idx req off).groups) :
    ∃ y ∈ p.st.groups, y.metaAddr = x.metaAddr ∧ y.prevMeta = x.prevMeta ∧ y.nextMeta = x.nextMeta ∧
      y.freedMask = x.freedMask ∧ GroupRep (s b).mem y := by
  by_cases h : x.groupId = g.groupId
  · rw [V.idW hx h]; exact ⟨g, V.mem, rfl, rfl, rfl, rfl, (c.mb b).1.2.2.2.1 g V.mem⟩
  · exact ⟨x, V.memSt hx h, rfl, rfl, rfl, rfl, (c.mb b).1.2.2.2.1 x (V.memSt hx h)⟩

theorem NC.lkS (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool) {x : GroupDesc}
    (hx : x ∈ (withUserSlot p.st p.gPos p.idx req off).groups) :
    U64At (s b).mem (x.metaAddr + 0#64) x.prevMeta ∧ U64At (s b).mem (x.metaAddr + 8#64) x.nextMeta ∧
      U32At (s b).mem (x.metaAddr + 28#64) x.freedMask := by
  obtain ⟨y, hy, e1, e2, e3, e4, hr⟩ := c.grW V b hx
  refine ⟨?_, ?_, ?_⟩
  · rw [BitVec.add_zero, ← e1, ← e2]; exact hr.1
  · rw [← e1, ← e3]; exact hr.2.1
  · rw [← e1, ← e4]; exact hr.2.2.2.2.1

theorem NC.lkN (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool) {x : GroupDesc}
    (hx : x ∈ (withUserSlot p.st p.gPos p.idx req off).groups) :
    U64At (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) (x.metaAddr + 0#64) x.prevMeta ∧
      U64At (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) (x.metaAddr + 8#64) x.nextMeta ∧
      U32At (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) (x.metaAddr + 28#64) x.freedMask := by
  have h := c.lkS V b hx
  exact ⟨c.nmX V b hx (o := 0) (by omega) (len_leBytes64_q837l _) h.1,
    c.nmX V b hx (o := 8) (by omega) (len_leBytes64_q837l _) h.2.1,
    c.nmX V b hx (o := 28) (by omega) (len_leBytes32_q837l _) h.2.2⟩

theorem NC.lrwN (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool) :
    LRw (withUserSlot p.st p.gPos p.idx req off) (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) :=
  fun x hx =>
  have h := c.lkN V b hx
  ⟨Q812C.rwN_of h.1 8 (by simp [leBytes64]), Q812C.rwN_of h.2.1 8 (by simp [leBytes64]),
    Q812C.rwN_of h.2.2 4 (by simp [leBytes32])⟩

/-- An active-head word in the entry memory and through the frame. -/
theorem NC.actS (c : NC env p s) (b : Bool) {sc : Nat} (hsc : sc < 48) :
    U64At (s b).mem (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * sc)) (activeHeadMeta p.st sc) :=
  ctx_act (c.mb b).1.1 sc hsc

/-- The bytes `queue` may change: in the footprint, read-write, neither frozen nor in the GOT. -/
theorem NC.lwA (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool) {a : BitVec 64}
    (ha : LW (withUserSlot p.st p.gPos p.idx req off) a ∨ ActW a) :
    MFp p.L p.st p.rs p.fl p.stackLo (s b) a ∧ IsRw (s b).mem a ∧ ¬ FrozenStatic a ∧ ¬ InGot a := by
  rcases ha with ⟨x, hx, y, hy, rfl⟩ | ⟨j, hj, rfl⟩
  · have hy40 : y < 40 := by omega
    obtain ⟨h1, -, h3'⟩ := c.metaFpX V hx hy40
    have hrw : IsRw (s b).mem (x.metaAddr + BitVec.ofNat 64 y) := by
      have h := c.lkS V b hx
      rcases hy with hy | hy
      · by_cases h8 : y < 8
        · have := (h.1 y (by simp [leBytes64]; omega)).1
          rw [add_ofNat_add_q837l, Nat.zero_add] at this; exact this
        · have := (h.2.1 (y - 8) (by simp [leBytes64]; omega)).1
          rw [add_ofNat_add_q837l, show 8 + (y - 8) = y by omega] at this; exact this
      · have := (h.2.2 (y - 28) (by simp [leBytes32]; omega)).1
        rw [add_ofNat_add_q837l, show 28 + (y - 28) = y by omega] at this; exact this
    exact ⟨Or.inl h1, hrw, fun hf => h3' (frozen_image hf), fun hg => h3' (frozen_image (Or.inl hg))⟩
  · have hs := ctx_hs (0x50 + j) (by omega)
    have hrw : IsRw (s b).mem (mallocCtxAddr + BitVec.ofNat 64 (0x50 + j)) := by
      have := ((c.actS b (sc := j / 8) (by omega)) (j % 8) (by simp [leBytes64]; omega)).1
      rw [add_ofNat_add_q837l, show 0x50 + 8 * (j / 8) + j % 8 = 0x50 + j by omega] at this
      exact this
    exact ⟨Or.inr (Or.inl hs), hrw, heapStatic_not_frozen hs, heapStatic_not_got hs⟩

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_E10
/-!
# q812 `nontrivial_free` (Brief S): `queue`, the run

`0x100b778`–`0x100b7c4` (`queue`'s stores into a non-empty ring, `qTailN`, or into an empty
ring, `qTailE`) and then `a_or` to the return, by `aorTail` with `postQ`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812C (TR rd_wr upd)
open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {k : State → State} {g : GroupDesc}
  {h3 : BitVec 8 × BitVec 16} {req off : Nat}

theorem NC.winNot (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool) {a : BitVec 64}
    (hw : Win (s false).sp 0x20 a) : ¬ (LW (withUserSlot p.st p.gPos p.idx req off) a ∨ ActW a) := by
  rintro (⟨x, hx, y, hy, rfl⟩ | ⟨j, hj, rfl⟩)
  · exact c.metaWinX V hx (by omega) hw
  · exact c.ctxW V b _ (by omega) hw

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_E11
/-!
# q812 `nontrivial_free` (Brief S): `queue` into a non-empty ring, and case QN

`qTailN`: `0x100b778`–`0x100b790` (`g->next = H; g->prev = H->prev; T->next = g; H->prev = g`)
and `a_or`. `caseQN`: the group was full (`mask = 0`) and is not its ring's head: `queue`
appends it to its ring and `a_or` sets the freed bit. `hqn`: Brief S's `HQN`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812C (TR rd_wr upd)
open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem x_cbz64F (u : State) (r : BitVec 5) (off : BitVec 64) (hr : (r == 31#5) = false)
    (h : u.regs.read r ≠ 0#64) :
    execInstPure (.cbz .W64 false (.gpr r) off) u = { u with pc := u.pc + 4#64 } := by
  simp [execInstPure, CpuState.readReg, CpuState.readReg64, hr, h, CpuState.advancePC]

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_K3
/-!
# q812 `nontrivial_free` (Brief S): the kept group, `0x100b404` to `a_or`

`kTail`: `g->next == g`, `is_bouncing(sc)` (`sc - 7 ≤ 31`, `bounces[sc-7] ≥ 100`), the usage test
(`9·cnt ≤ usage ∧ cnt < 20` fails), then `mask ≠ 0` straight to `a_or`, or `mask = 0` with the group
heading its ring (`VD.ahmK`) and `a_or`. `caseK`: the kept case from the entry, ending in `stF` with
the invariants of `VD.invK`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812C (TR rd_wr upd fsub32 fsub64 flog)
open Q812L2

theorem k_x_b (u : State) (off : BitVec 64) : execInstPure (.b off) u = { u with pc := u.pc + off } := by
  simp [execInstPure, CpuState.setPC]

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_K7
/-!
# q812 `nontrivial_free` (Brief S): `free_group` with its own mapping, `0x100b4f4`–`0x100b538`

`seqRun`: `maplen != 0` (the `b.eq` to the nested case at `0x100b4fc` not taken), `step_seq` without
the wrap (`seq != 255`: `seq += 1`), `record_seq(sc)` (`unmap_seq[sc-7] = seq` when `sc - 7 < 32`),
on any memory with the flags word, the `seq` byte and the record byte; the memory after it is
`mSeq m q sc`. `stRF`: a step writing a register and the flags.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812C (TR rd_wr upd fsub32 fsub64 flog)
open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-- A register write `d := x b` with flags `p b`, no effects, next pc `Y`. -/
theorem stRF {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}
    (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (o : Nat) (i : Instr) (Y : BitVec 64) (d : BitVec 5) (x : Bool → BitVec 64) (p : Bool → PState)
    (hdec : decode (Q772.word o) = some i)
    (hx : ∀ b, execInstPure i (S b) =
      { S b with regs := (S b).regs.write d (x b), pstate := p b, pc := Y })
    (h : ∀ T : Bool → State,
      (∀ b, SV (E b) (T b) Y SP (m b) (upd (v b) d (x b)) (some (p b)) (O b)) → TR k s T Q)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide)
    (hi : i ≠ .system false 0#16 := by decide)
    (hcov : isDitCovered i = true := by rfl)
    (hbase : ∀ u u' : State, instEffectsBase u u' i = [] := by intros; rfl) :
    TR k s S Q := by
  refine gst hS hlt o i [] _ hdec hx (fun b => Q812W2.e_nil _ _ _ (hS b).dit hcov (hbase _ _))
    Q772.clean_nil (h _ (fun b => ?_)) ha ho h4 hpv hi
  have H := hS b
  exact ⟨rfl, H.sp, H.mem, fun j => by
    show ((S b).regs.write d (x b)).read j = _
    rw [rd_wr]; unfold upd; split
    · rfl
    · exact H.regs j, fun q hq => (by cases hq; rfl), H.vregs, H.status, H.dit, H.tp, H.fpsr, H.excl,
    H.os, H.code⟩

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_K8
/-!
# q812 `nontrivial_free` (Brief S): `free_group` with its own mapping, `0x100b538`–`0x100b7b0`

`metaRun`: the mapinfo (`x0 = g->mem`, `x1 = maplen·4096`) and `free_meta(g)`: the meta zeroed
(`mZ`, then `+0x20`), then `queue(&ctx.free_meta_head, m)`: an empty free ring (`m->prev = m->next = m`,
head `= m`) or a non-empty one (head `H`, its `prev` `P`: `m->next = H`, `m->prev = P`, `P->next = m`,
`H->prev = m`). The memory at the epilogue is `fqM m M H P H'`, generic in the memory before.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812C (TR rd_wr upd fsub32 fsub64 flog)
open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem rwN_mZ' {m : Memory} {M x : BitVec 64} {n : Nat} (h : Q772.RwN m x n) : Q772.RwN (mZ' m M) x n := by
  unfold mZ' mZ
  exact Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _
    (Q772.rwN_write64_q837l _ _ h))))

theorem rwN_mQ4 {m : Memory} {M H x : BitVec 64} {n : Nat} (h : Q772.RwN m x n) :
    Q772.RwN (mQ4 m M H) x n := by
  unfold mQ4; exact Q772.rwN_write64_q837l _ _ (rwN_mZ' h)

theorem rwN_mQ6 {m : Memory} {M H P x : BitVec 64} {n : Nat} (h : Q772.RwN m x n) :
    Q772.RwN (mQ6 m M H P) x n := by
  unfold mQ6; exact Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (rwN_mQ4 h))

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R1
/-!
# q812 `nontrivial_free` (Brief S): the model of `free_group` for a group on no ring

`stE X i M`: `X` with group `i` erased and its meta `M` pushed on the free-meta ring (what
`free_group` does to the model for a group that is on no active ring: `next = 0` or `sc > 47`).
`siE`: `StateInv` of `stE` when group `i` has meta `M`, no parent slot, no nested children and is
on no active ring.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

section
variable {α β : Type} {l : List α} {i : Nat} {y : α}

theorem split_at (hy : l[i]? = some y) :
    l = l.take i ++ y :: l.drop (i + 1) ∧ l.eraseIdx i = l.take i ++ l.drop (i + 1) := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hy
  refine ⟨?_, List.eraseIdx_eq_take_drop_succ l i⟩
  rw [List.getElem_cons_drop hi, List.take_append_drop]

theorem flatMap_erase_sub (f : α → List β) (hy : l[i]? = some y) :
    ((l.eraseIdx i).flatMap f).Sublist (l.flatMap f) := by
  obtain ⟨h1, h2⟩ := split_at hy
  rw [h2]
  conv => rhs; rw [h1]
  rw [List.flatMap_append, List.flatMap_append, List.flatMap_cons]
  exact List.Sublist.append (List.Sublist.refl _) (List.sublist_append_right _ _)

theorem map_erase_nodup (f : α → β) (hy : l[i]? = some y) (hn : (l.map f).Nodup) :
    ((l.eraseIdx i).map f).Nodup :=
  List.Nodup.sublist (List.Sublist.map f (List.eraseIdx_sublist l i)) hn

theorem not_mem_erase_map (f : α → β) (hy : l[i]? = some y) (hn : (l.map f).Nodup) :
    f y ∉ (l.eraseIdx i).map f := by
  obtain ⟨h1, h2⟩ := split_at hy
  rw [h1] at hn
  rw [h2]
  rw [List.map_append, List.map_cons] at hn
  rw [List.map_append]
  intro hm
  rcases List.mem_append.1 hm with hA | hB
  · exact (List.nodup_append.1 hn).2.2 _ hA _ List.mem_cons_self rfl
  · exact (List.nodup_cons.1 (List.nodup_append.1 hn).2.1).1 hB

theorem mem_erase_iff' (f : α → β) (hy : l[i]? = some y) (hn : (l.map f).Nodup) {g : α} :
    g ∈ l.eraseIdx i ↔ g ≠ y ∧ g ∈ l := by
  constructor
  · intro hg
    refine ⟨?_, (List.eraseIdx_sublist l i).subset hg⟩
    rintro rfl
    exact not_mem_erase_map f hy hn (List.mem_map_of_mem hg)
  · rintro ⟨hne, hg⟩
    obtain ⟨h1, h2⟩ := split_at hy
    rw [h2]
    rw [h1] at hg
    rcases List.mem_append.1 hg with hA | hB
    · exact List.mem_append.2 (Or.inl hA)
    · rcases List.mem_cons.1 hB with h | h
      · exact absurd h hne
      · exact List.mem_append.2 (Or.inr h)

theorem find_erase {p : α → Bool} (hy : l[i]? = some y) (hp : p y = false) :
    (l.eraseIdx i).find? p = l.find? p := by
  obtain ⟨h1, h2⟩ := split_at hy
  rw [h2]
  conv => rhs; rw [h1]
  rw [List.find?_append, List.find?_append, List.find?_cons, hp]

end

section
variable {X : MallocngState} {i : Nat} {y : GroupDesc} {M : BitVec 64}

/-- `GroupWf` of a surviving group after erasing `y` (no group has `y` as parent; `y` has no
parent, so no `nestedGroup` slot names `y`). -/
theorem wf_E (hsi : StateInv X) (hy : X.groups[i]? = some y) (hps : y.parentSlot = none) (M : BitVec 64)
    {g : GroupDesc} (hg : g ∈ X.groups) : GroupWf (stE X i M) g := by
  have hn := si_metas' hsi
  have hwf := si_wf hsi g hg
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19,
    d20, d21, d22, d23, d24⟩ := hwf
  refine ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19,
    d20, d21, d22, fun h1 h2 g2 hg2 => d23 h1 h2 g2 ((List.eraseIdx_sublist _ _).subset hg2),
    fun j hj => ?_⟩
  show SC _ _ j _ _
  have hs := sc_of (si_wf hsi g hg) j hj
  unfold SC at hs ⊢
  split at hs
  · exact hs
  · exact hs
  · obtain ⟨a1, a2, a3, a4, cg, hcg, c1, c2, c3, c4, c5, c6, c7⟩ := hs
    refine ⟨a1, a2, a3, a4, cg, (mem_erase_iff' GroupDesc.metaAddr hy hn).2 ⟨?_, hcg⟩,
      c1, c2, c3, c4, c5, c6, c7⟩
    rintro rfl
    rw [hps] at c4
    cases c4

/-- `StateInv` of `stE`: group `i` (meta `M`, no parent, no nested slot, on no ring) erased and its
meta pushed on the free-meta ring. -/
theorem siE (hsi : StateInv X) (hy : X.groups[i]? = some y) (hM : y.metaAddr = M)
    (hps : y.parentSlot = none)
    (hns : ∀ j (h : j < y.slots.length) c pr o, y.slots[j]'h ≠ .nestedGroup c pr o)
    (hr : ∀ sc (h : sc < X.activeRings.length), y.groupId ∉ X.activeRings[sc]'h) :
    StateInv (stE X i M) := by
  have hn := si_metas' hsi
  have hids := si_ids hsi
  have hmem := fun {g : GroupDesc} => mem_erase_iff' GroupDesc.metaAddr hy hn (g := g)
  have hyl : y ∈ X.groups := List.mem_of_getElem? hy
  have hwy := si_wf hsi y hyl
  have hsi' := hsi
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20, c21, c22, c23, c24, c25, c26, c27, c28⟩ := hsi'
  have hsub : ∀ {g}, g ∈ (stE X i M).groups → g ∈ X.groups := fun hg => (hmem.1 hg).2
  refine ⟨c1, c2, c3, c4, c5, c6, fun h0 => ?_, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := (c7 h0).2.2.2.2.2.1
    rw [this] at hyl; cases hyl
  · -- c19
    show (X.freeMetaRing ++ [M]).Nodup
    refine List.nodup_append.2 ⟨c19, List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
    intro a ha b hb hab
    rw [List.mem_singleton] at hb
    subst hb; subst hab
    exact c23 _ ha (hM ▸ List.mem_map_of_mem hyl)
  · -- c20
    intro m hm
    rcases List.mem_append.1 hm with h | h
    · exact c20 m h
    · rw [List.mem_singleton] at h
      subst h
      rw [← hM]
      exact ⟨hwy.2.1, hwy.2.2.1⟩
  · exact map_erase_nodup _ hy hids
  · exact map_erase_nodup _ hy hn
  · -- c23
    intro m hm
    rcases List.mem_append.1 hm with h | h
    · intro h'
      exact c23 m h ((List.Sublist.map _ (List.eraseIdx_sublist _ _)).subset h')
    · rw [List.mem_singleton] at h
      subst h
      rw [← hM]
      exact not_mem_erase_map _ hy hn
  · intro g hg
    exact wf_E hsi hy hps M (hsub hg)
  · -- c25
    intro g hg pid pidx hp
    obtain ⟨pg, hpg, h1, h2, preq, off, h3⟩ := c25 g (hsub hg) pid pidx hp
    refine ⟨pg, hmem.2 ⟨?_, hpg⟩, h1, h2, preq, off, h3⟩
    rintro rfl
    exact hns pidx h2 _ _ _ h3
  · -- c26
    intro sc hsc
    obtain ⟨r1, r2, r3, r4⟩ := c26 sc hsc
    have hyr : y.groupId ∉ X.activeRings[sc]'hsc := hr sc hsc
    refine ⟨r1, fun gid hgid => ?_, fun gid hgid g hg => r3 gid hgid g (hsub hg), ?_⟩
    · obtain ⟨g, hg, e1, e2⟩ := r2 gid hgid
      refine ⟨g, hmem.2 ⟨?_, hg⟩, e1, e2⟩
      rintro rfl
      exact hyr (e1 ▸ hgid)
    · intro j hj g hg hgj
      have e := r4 j hj g (hsub hg) hgj
      have hmap : (X.activeRings[sc]'hsc).map (fun gid =>
            match (stE X i M).groups.find? (fun x => x.groupId == gid) with
            | some x => x.metaAddr
            | none => 0#64) =
          (X.activeRings[sc]'hsc).map (fun gid =>
            match X.groups.find? (fun x => x.groupId == gid) with
            | some x => x.metaAddr
            | none => 0#64) := by
        rw [List.map_inj_left]
        intro gid hgid
        have hne : (y.groupId == gid) = false := by
          rw [beq_eq_false_iff_ne]
          rintro rfl
          exact hyr hgid
        show (match (X.groups.eraseIdx i).find? (fun x => x.groupId == gid) with
            | some x => x.metaAddr
            | none => 0#64) = _
        rw [find_erase (p := fun x => x.groupId == gid) hy hne]
      exact hmap ▸ e
  · -- c27
    refine ⟨List.Nodup.sublist (flatMap_erase_sub _ hy) c27.1, fun g hg h => c27.2 g (hsub hg) h⟩
  · obtain ⟨e1, e2, e3, e4⟩ := c28
    exact ⟨e1, fun g hg => e2 g (hsub hg), fun g hg => e3 g (hsub hg), fun g hg => e4 g (hsub hg)⟩

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R2
/-!
# q812 `nontrivial_free` (Brief S): the post state of `free_group` for a group on no ring

* `all_bits`: `self + mask = all` gives every other slot's bit in `mask`;
* `VD.nsW`: so the emptied group has no `nestedGroup` slot;
* `si_fields`: `StateInv` survives changing `usageByClass`, `seq`, `unmapSeq` (lengths kept);
* `postE`: the vacated state with the group erased, its meta pushed on the free-meta ring,
  `nextAllocId` back to the vacated state's, and new usage/seq/unmap_seq;
* `VD.siPost`, `VD.mxPost`, `VD.netPost`: its `StateInv`, `MExtraInv`, `NoEmptyTrimmed` for a
  group with its own mapping that is on no active ring.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

theorem all_ones32 : ∀ L, L < 32 → (2#32 <<< L - 1#32).toNat = 2 ^ (L + 1) - 1 := by decide

/-- `self + mask = all` with `self`'s bit clear in `mask`: every other bit up to `L` is in
`mask`. -/
theorem all_bits {X : BitVec 32} {idx L j : Nat} (hL : L < 32) (hi : X.getLsbD idx = false)
    (hf : 1#32 <<< idx + X = (2#32 <<< L) - 1#32) (hj : j ≤ L) (hji : j ≠ idx) :
    X.getLsbD j = true := by
  have hand : 1#32 <<< idx &&& X = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft]
    by_cases e : k = idx
    · subst e; rw [hi]; simp
    · have : (1#32).getLsbD (k - idx) = false ∨ k < idx := by
        by_cases h : k < idx
        · exact Or.inr h
        · left; rw [BitVec.getLsbD_one]; simp; omega
      rcases this with h | h
      · rw [h]; simp
      · simp [h]
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ hand] at hf
  have h1 := congrArg (fun z : BitVec 32 => z.toNat.testBit j) hf
  simp only [all_ones32 L hL, Nat.testBit_two_pow_sub_one, BitVec.testBit_toNat,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one] at h1
  have hjL : j < L + 1 := by omega
  simp only [hjL, decide_true] at h1
  by_cases hlt : j < idx
  · simpa [hlt] using h1
  · have : j - idx ≠ 0 := by omega
    simpa [hlt, this] using h1

section
variable {st : MallocngState} {gPos idx : Nat} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

/-- The emptied group has no nested group in a slot. -/
theorem VD.nsW (V : VD st gPos idx g h3 req off)
    (hfull : 1#32 <<< idx + (g.availMask ||| g.freedMask) = (2#32 <<< g.lastIdx) - 1#32) :
    ∀ j (h : j < V.gW.slots.length) c pr o, V.gW.slots[j]'h ≠ .nestedGroup c pr o := by
  have hwf := si_wf V.hsi _ V.wmem
  have hli : g.lastIdx < 32 := hwf.2.2.2.2.2.1
  have hlen : V.gW.slots.length = g.lastIdx + 1 := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hi : idx < V.gW.slots.length := by simp [gw, V.hidx]
  have hbi : (g.availMask ||| g.freedMask).getLsbD idx = false := by
    have hs := sc_of hwf idx hi
    unfold SC at hs
    rw [V.wslot] at hs
    have := hs.1
    simp only [Bool.or_eq_false_iff] at this
    exact this.1
  intro j hj c pr o hn
  have hs := sc_of hwf j hj
  unfold SC at hs
  rw [hn] at hs
  have hb := hs.1
  simp only [Bool.or_eq_false_iff] at hb
  have hji : j ≠ idx := by
    rintro rfl
    rw [V.wslot] at hn; cases hn
  have := all_bits hli hbi hfull (by omega) hji
  have hb1 : (g.availMask ||| g.freedMask).getLsbD j = false := hb.1
  rw [hb1] at this; cases this

end

/-- `StateInv` survives new `usageByClass`, `seq` and `unmapSeq` of the same lengths. -/
theorem si_fields {X : MallocngState} (h : StateInv X) {u : List (BitVec 64)} {q : BitVec 8}
    {us : List (BitVec 8)} (hu : u.length = 48) (hus : us.length = 32) :
    StateInv { X with usageByClass := u, seq := q, unmapSeq := us } := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20, c21, c22, c23, c24, c25, c26, c27, c28⟩ := h
  exact ⟨c1, c2, hu, hus, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20, c21, c22, c23, c24, c25, c26, c27, c28⟩

section
variable {st : MallocngState} {gPos idx : Nat} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

theorem VD.wget (V : VD st gPos idx g h3 req off) :
    (withUserSlot st gPos idx req off).groups[gPos]? = some V.gW := by
  rw [V.wgroups, List.getElem?_set_self V.gpos]

/-- The allocation ids of the survivors are below the vacated state's `nextAllocId`. -/
theorem VD.aidsE (V : VD st gPos idx g h3 req off) (M : BitVec 64) :
    ∀ y ∈ (stE (withUserSlot st gPos idx req off) gPos M).groups,
      ∀ a ∈ userAllocIds y, a < st.nextAllocId := by
  have hnd : ((withUserSlot st gPos idx req off).groups.flatMap userAllocIds).Nodup :=
    (V.hsi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).1
  intro y hy a ha
  obtain ⟨hne, hyW⟩ := (mem_erase_iff' GroupDesc.metaAddr V.wget (si_metas' V.hsi)).1 hy
  have h1 : a < st.nextAllocId + 1 := by rw [← V.wNext]; exact uid_lt hyW V.hsi ha
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h1) with h2 | h2
  · exact h2
  · exfalso
    subst h2
    have hm1 : st.nextAllocId ∈ userAllocIds V.gW := by
      unfold userAllocIds
      exact List.mem_filterMap.2 ⟨V.gW.slots[idx]'(by simp [gw, V.hidx]), List.getElem_mem _,
        by rw [V.wslot]⟩
    exact flatMap_disj hnd hyW V.wmem hne ha hm1

/-- An off-ring group is on no ring at all. -/
theorem off_all {X : MallocngState} (hsi : StateInv X) {y : GroupDesc} (hy : y ∈ X.groups)
    (hoff : y.sc ≥ 48 ∨ ∀ (hsc : y.sc < X.activeRings.length), y.groupId ∉ X.activeRings[y.sc]'hsc) :
    ∀ sc (h : sc < X.activeRings.length), y.groupId ∉ X.activeRings[sc]'h := by
  intro sc h hm
  obtain ⟨-, r2, -⟩ := hsi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 sc h
  obtain ⟨y', hy', e1, e2⟩ := r2 _ hm
  have e := nodup_map_inj (si_ids hsi) hy' hy e1
  subst e
  have h6 : X.activeRings.length = 48 := hsi.2.2.2.2.2.1
  rcases hoff with h48 | hoff
  · omega
  · subst e2; exact hoff h hm

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R3
/-!
# q812 `nontrivial_free` (Brief S): `FreedMap` of the post state, and `next = 0` means off-ring

* `VD.ePost`: the post state's groups are the vacated state's with group `gPos` erased;
* `VD.fmE`: `FreedMap` of `postE` (the mapping `[groupAddr, +mapPages·4096)` returned), from the
  separation clause of the returned range;
* `ring_next_ne0`: a group on its active ring has `next ≠ 0`; `VD.offB`: so `next = 0` puts the
  emptied group on no ring (`VD.siPost`'s hypothesis).
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

/-- A group on its active ring has a non-zero `next`. -/
theorem ring_next_ne0 {X : MallocngState} (hsi : StateInv X) {y : GroupDesc} (hy : y ∈ X.groups)
    (hsc : y.sc < X.activeRings.length) (hon : y.groupId ∈ X.activeRings[y.sc]'hsc) :
    y.nextMeta ≠ 0#64 := by
  obtain ⟨-, r2, -, r4⟩ := hsi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 y.sc hsc
  obtain ⟨i, hi, hiy⟩ := List.getElem_of_mem hon
  have e := (r4 i hi y hy hiy.symm).2
  rw [e]
  unfold ringNext
  generalize hR : X.activeRings[y.sc]'hsc = R at hi hiy r2
  have hne : ∀ f : Nat → BitVec 64, (R.map f).isEmpty = false := by
    intro f
    cases R with
    | nil => simp at hi
    | cons _ _ => rfl
  rw [hne]
  simp only [Bool.false_eq_true, if_false]
  have hlen : 0 < R.length := by omega
  have hk : (i + 1) % R.length < R.length := Nat.mod_lt _ hlen
  rw [← List.getElem_eq_getD (h := by simpa using hk) 0#64, List.getElem_map]
  simp only [List.length_map]
  have hm : R[(i + 1) % R.length] ∈ R := List.getElem_mem _
  obtain ⟨g', hg', e1, -⟩ := r2 _ hm
  cases hf : X.groups.find? (fun x => x.groupId == R[(i + 1) % R.length]) with
  | none =>
    exfalso
    have := List.find?_eq_none.1 hf g' hg'
    simp [e1] at this
  | some x =>
    exact (si_wf hsi x (List.mem_of_find?_eq_some hf)).2.1

section
variable {st : MallocngState} {gPos idx : Nat} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

/-- `next = 0`: the emptied group is on no active ring. -/
theorem VD.offB (V : VD st gPos idx g h3 req off) (hnx : g.nextMeta = 0#64) :
    V.gW.sc ≥ 48 ∨ ∀ (hsc : V.gW.sc < (withUserSlot st gPos idx req off).activeRings.length),
      V.gW.groupId ∉ (withUserSlot st gPos idx req off).activeRings[V.gW.sc]'hsc :=
  Or.inr fun hsc hon => ring_next_ne0 V.hsi V.wmem hsc hon hnx

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R4
/-!
# q812 `nontrivial_free` (Brief S): the pure clauses of `MBody` and `FreedMap` for `postE`

* `VD.postEq`: `postE` as `st` with group `gPos` erased, meta pushed, new usage/seq/unmap_seq;
* `VD.emptyG`: the emptied group holds nothing in the vacated state;
* `VD.absPost`, `VD.sepPost`, `VD.startPost`, `VD.airPost`, `VD.cntPost`, `VD.flightPost`: the
  memory-free clauses of `MBody` for `postE` from those of the vacated state;
* `VD.rangePost`: `FreedMap`'s separation clause for the returned mapping.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

section
variable {st : MallocngState} {gPos idx : Nat} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat} {M : BitVec 64} {u : List (BitVec 64)} {q : BitVec 8} {us : List (BitVec 8)}

/-- Every slot of the emptied group is free in the vacated state. -/
theorem VD.emptyG (V : VD st gPos idx g h3 req off)
    (hfull : 1#32 <<< idx + (g.availMask ||| g.freedMask) = (2#32 <<< g.lastIdx) - 1#32) :
    GroupEmpty g := by
  have hwf := si_wf V.hsi _ V.wmem
  have hli : g.lastIdx < 32 := hwf.2.2.2.2.2.1
  have hlen : V.gW.slots.length = g.lastIdx + 1 := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hi : idx < V.gW.slots.length := by simp [gw, V.hidx]
  have hbi : (g.availMask ||| g.freedMask).getLsbD idx = false := by
    have hs := sc_of hwf idx hi
    unfold SC at hs
    rw [V.wslot] at hs
    have := hs.1
    simp only [Bool.or_eq_false_iff] at this
    exact this.1
  intro sl hsl
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hsl
  by_cases hji : j = idx
  · subst hji; exact ⟨_, V.sget⟩
  · have hj' : j < V.gW.slots.length := by simpa [gw] using hj
    have e : V.gW.slots[j]'hj' = g.slots[j] := by
      simp [gw, List.getElem_set_ne (Ne.symm hji)]
    have hbj := all_bits hli hbi hfull (by omega) hji
    have hs := sc_of hwf j hj'
    unfold SC at hs
    have hbj' : (V.gW.availMask ||| V.gW.freedMask).getLsbD j = true := hbj
    rw [hbj'] at hs
    rw [e] at hs
    revert hs
    cases g.slots[j] with
    | free h => intro _; exact ⟨h, rfl⟩
    | userAlloc _ _ _ => intro hs; simp at hs
    | nestedGroup _ _ _ => intro hs; simp at hs

theorem blocks_nil {β : Type} {x : GroupDesc} (he : GroupEmpty x) {f : SlotStatus × Nat → Option β}
    (hf : ∀ h n, f (.free h, n) = none) : (x.slots.zipIdx).filterMap f = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro y hy
  obtain ⟨h, e⟩ := he _ (List.fst_mem_of_mem_zipIdx hy)
  obtain ⟨y1, y2⟩ := y
  simp only at e
  subst e
  exact hf h y2

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R6
/-!
# q812 `nontrivial_free` (Brief S): `MRep` of the post state for a group on no ring

The bytes `free_group` writes for a group on no ring (`EW`): the group's 40-byte `meta`, the
`prev`/`next` words of the free `meta`s, and the context words `free_meta_head` (0x10),
`usage_by_class` and `unmap_seq` (0x1d0–0x370) and `seq` (0x390). `mrepE`: `MRep` of `postE` in a
memory that differs from the entry memory only there, given the new context words and the new
free ring's links.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

theorem ms_eq {m1 m2 : BitVec 64} (h1 : MS m1) (h2 : MS m2) {y y' : Nat} (hy : y < 40) (hy' : y' < 40)
    (h : m1 + BitVec.ofNat 64 y = m2 + BitVec.ofNat 64 y') : m1 = m2 := by
  obtain ⟨B, k, hB, hT, hk, rfl⟩ := h1
  obtain ⟨B', k', hB', hT', hk', rfl⟩ := h2
  exact (slot_eq hB hB' hT hT' hk hk' hy hy' h).2

theorem ms_hdr {m : BitVec 64} (h : MS m) {B : BitVec 64} (hB : B.toNat % 4096 = 0)
    (hT : B.toNat + 4096 ≤ 2 ^ 48) {y y' : Nat} (hy : y < 24) (hy' : y' < 40) :
    B + BitVec.ofNat 64 y ≠ m + BitVec.ofNat 64 y' := by
  obtain ⟨B', k, hB', hT', hk, rfl⟩ := h
  intro he
  rw [add_ofNat_add_q837l] at he
  have := pg_eq hB hB' hT hT' (by omega) (by omega) he
  omega

theorem lock_notCW (i : Nat) (hi : i < 4) : ¬ CW (mallocLockAddr + BitVec.ofNat 64 i) := by
  rintro ⟨j, hj, he⟩
  have := congrArg BitVec.toNat he
  rw [toNat_add_ofNat_q837l _ _ (by simp [mallocLockAddr]; omega),
    toNat_add_ofNat_q837l _ _ (by simp [mallocCtxAddr]; omega)] at this
  simp [mallocLockAddr, mallocCtxAddr] at this
  omega

theorem repl_notCW (i : Nat) (hi : i < 4) : ¬ CW (mallocReplacedAddr + BitVec.ofNat 64 i) := by
  rintro ⟨j, hj, he⟩
  have := congrArg BitVec.toNat he
  rw [toNat_add_ofNat_q837l _ _ (by simp [mallocReplacedAddr]; omega),
    toNat_add_ofNat_q837l _ _ (by simp [mallocCtxAddr]; omega)] at this
  simp [mallocReplacedAddr, mallocCtxAddr] at this
  omega

theorem cw_img {a : BitVec 64} (h : CW a) : InImage a := by
  obtain ⟨j, hj, rfl⟩ := h
  exact heapStatic_image (ctx_hs _ (by omega))

section
variable {env : HeapEnv} {X : MallocngState} {rs : List (BitVec 64 × Nat)} {M : BitVec 64}

theorem hw_meta (hsi : StateInv X) (hM : ∃ x ∈ X.groups, x.metaAddr = M) {a : BitVec 64}
    (h : HW X M a) : InMetaArea X a := by
  rcases h with ⟨y, hy, rfl⟩ | ⟨f, hf, y, hy, rfl⟩
  · obtain ⟨x, hx, rfl⟩ := hM; exact metaIn hsi hx hy
  · obtain ⟨_, ma, hma, k, hk, rfl⟩ := si_freeMeta hsi f hf
    have hk' := (si_metaAreas hsi ma hma).2.2.2.2
    unfold META_AREA_NSLOTS at hk'
    rw [add_ofNat_add_q837l]; exact inMeta_of hsi hma (by omega)

theorem hw_img (hsi : StateInv X) (hsep : MSep env X rs) (hM : ∃ x ∈ X.groups, x.metaAddr = M)
    {a : BitVec 64} (h : HW X M a) : ¬ InImage a :=
  (hsep.1 a (Or.inr (Or.inl (hw_meta hsi hM h)))).2.2.2

theorem ew_reg (hsi : StateInv X) (hsep : MSep env X rs) {a : BitVec 64} (h : InMRegion X rs a)
    (hn : ¬ HW X M a) : ¬ EW X M a :=
  fun h' => h'.elim hn (fun hc => (hsep.1 a h).2.2.2 (cw_img hc))

/-- Another group's `meta` bytes are not written. -/
theorem ew_meta (hsi : StateInv X) (hsep : MSep env X rs) {x : GroupDesc} (hx : x ∈ X.groups)
    (hne : x.metaAddr ≠ M) (hMs : MS M) {y : Nat} (hy : y < 40) :
    ¬ EW X M (x.metaAddr + BitVec.ofNat 64 y) := by
  refine ew_reg hsi hsep (meta_reg hsi hx hy) ?_
  rintro (⟨y', hy', he⟩ | ⟨f, hf, y', hy', he⟩)
  · exact hne (ms_eq (metaForm hsi hx) hMs hy hy' he)
  · have e := ms_eq (metaForm hsi hx) (freeForm hsi hf) hy (by omega) he
    have c23 : ∀ m ∈ X.freeMetaRing, m ∉ X.groups.map GroupDesc.metaAddr := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hsi
      exact h
    exact c23 _ hf (by rw [← e]; exact List.mem_map_of_mem hx)

/-- `meta_area` header bytes are not written. -/
theorem ew_hdr (hsi : StateInv X) (hsep : MSep env X rs) (hMs : MS M) {ma : MetaAreaDesc}
    (hma : ma ∈ X.metaAreas) {y : Nat} (hy : y < 24) :
    ¬ EW X M (ma.base + BitVec.ofNat 64 y) := by
  have hc' := si_metaAreas hsi ma hma
  unfold PURE_USER_VA_LIMIT at hc'
  refine ew_reg hsi hsep (Or.inr (Or.inl (inMeta_of hsi hma (by omega)))) ?_
  rintro (⟨y', hy', he⟩ | ⟨f, hf, y', hy', he⟩)
  · exact ms_hdr hMs hc'.2.1 hc'.2.2.2.1 hy hy' he
  · exact ms_hdr (freeForm hsi hf) hc'.2.1 hc'.2.2.2.1 hy (by omega) he

end

section
variable {st : MallocngState} {gPos idx : Nat} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat} {u : List (BitVec 64)} {q : BitVec 8} {us : List (BitVec 8)}

/-- Active heads are unchanged when the erased group is on no ring. -/
theorem VD.ahmE (V : VD st gPos idx g h3 req off)
    (hr : ∀ sc, g.groupId ∉ st.activeRings.getD sc []) {F : List (BitVec 64)} (sc : Nat) :
    activeHeadMeta { st with groups := st.groups.eraseIdx gPos, freeMetaRing := F, usageByClass := u, seq := q, unmapSeq := us } sc =
      activeHeadMeta st sc := by
  unfold activeHeadMeta
  dsimp only
  cases hh : (st.activeRings.getD sc []).head? with
  | none => rfl
  | some gid =>
    have hm : gid ∈ st.activeRings.getD sc [] := List.mem_of_mem_head? (by rw [hh]; rfl)
    have hne : (fun x : GroupDesc => x.groupId == gid) g = false := by
      simp only [beq_eq_false_iff_ne]
      rintro rfl; exact hr sc hm
    dsimp only
    rw [find_erase V.hg hne]

theorem VD.offR (V : VD st gPos idx g h3 req off)
    (hoff : V.gW.sc ≥ 48 ∨
      ∀ (hsc : V.gW.sc < (withUserSlot st gPos idx req off).activeRings.length),
        V.gW.groupId ∉ (withUserSlot st gPos idx req off).activeRings[V.gW.sc]'hsc) :
    ∀ sc, g.groupId ∉ st.activeRings.getD sc [] := by
  intro sc hm
  have hall := off_all V.hsi V.wmem hoff
  have e : (withUserSlot st gPos idx req off).activeRings = st.activeRings := by rw [V.w]
  by_cases h : sc < st.activeRings.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h] at hm
    exact hall sc (by rw [e]; exact h) (by simp only [e]; exact hm)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hm
    simp at hm

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R7
/-!
# q812 `nontrivial_free` (Brief S): the bytes `free_group` writes are the call's to write

`NC.ewA`: every byte of `EW` (the group's `meta`, the free `meta`s' links, the context words) is in
the call's footprint `MFp`, read-write at entry, neither frozen nor in the GOT. `NC.ewWin`: none is
in the stack frame window.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

open Q812L2

theorem ms_toNat {m : BitVec 64} (h : MS m) : m.toNat + 40 ≤ 2 ^ 48 := by
  obtain ⟨B, k, hB, hT, hk, rfl⟩ := h
  rw [toNat_add_ofNat_q837l _ _ (by omega)]; omega

theorem ms_inRange {x0 m : BitVec 64} (hx : MS x0) (hm : MS m) {y : Nat} (hy : y < 40)
    (h : InRange m 40 (x0 + BitVec.ofNat 64 y)) : x0 = m := by
  have t0 := ms_toNat hx
  have t1 := ms_toNat hm
  have hxy : (x0 + BitVec.ofNat 64 y).toNat = x0.toNat + y := toNat_add_ofNat_q837l _ _ (by omega)
  unfold InRange at h
  rw [hxy] at h
  have e : x0 + BitVec.ofNat 64 y = m + BitVec.ofNat 64 (x0.toNat + y - m.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [hxy, toNat_add_ofNat_q837l _ _ (by omega)]; omega
  exact ms_eq hx hm hy (by omega) e

theorem ms_noFlight {x0 : BitVec 64} (hx : MS x0) {fl : List (BitVec 64)}
    (hfl : ∀ m ∈ fl, MS m ∧ m ≠ x0) {y : Nat} (hy : y < 40) :
    ¬ InFlight fl (x0 + BitVec.ofNat 64 y) := by
  rintro ⟨m, hm, hr⟩
  obtain ⟨h1, h2⟩ := hfl m hm
  exact h2 (ms_inRange hx h1 hy hr).symm

theorem ms_carved {X : MallocngState} (hsi : StateInv X) {ma : MetaAreaDesc} (hma : ma ∈ X.metaAreas)
    {k : Nat} (hk : k < ma.carvedSlots) : MS (ma.base + BitVec.ofNat 64 (24 + 40 * k)) := by
  have hc := si_metaAreas hsi ma hma
  unfold META_AREA_NSLOTS PURE_USER_VA_LIMIT at hc
  exact ⟨ma.base, k, hc.2.1, hc.2.2.2.1, by omega, rfl⟩

/-- A byte of a carved `meta` slot is read-write (its page is). -/
theorem carved_rw {X : MallocngState} (hsi : StateInv X) {m : Memory}
    (hrep : ∀ ma ∈ X.metaAreas, MetaAreaRep m X.secret ma) {ma : MetaAreaDesc} (hma : ma ∈ X.metaAreas)
    {k : Nat} (hk : k < ma.carvedSlots) {y : Nat} (hy : y < 40) :
    IsRw m (ma.base + BitVec.ofNat 64 (24 + 40 * k) + BitVec.ofNat 64 y) := by
  have hc := si_metaAreas hsi ma hma
  unfold META_AREA_NSLOTS at hc
  rw [add_ofNat_add_q837l]
  exact (hrep ma hma).1 _ (by omega)

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {g : GroupDesc}
  {h3 : BitVec 8 × BitVec 16} {req off : Nat}

/-- The bytes `free_group` writes: footprint, read-write, not frozen, not GOT. -/
theorem NC.ewA (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool) {a : BitVec 64}
    (ha : EW (withUserSlot p.st p.gPos p.idx req off) g.metaAddr a) :
    MFp p.L p.st p.rs p.fl p.stackLo (s b) a ∧ IsRw (s b).mem a ∧ ¬ FrozenStatic a ∧ ¬ InGot a := by
  have hsi := V.hsi
  have hrep := (c.mb b).1
  have eMA : (withUserSlot p.st p.gPos p.idx req off).metaAreas = p.st.metaAreas := by rw [V.w]
  have eFR : (withUserSlot p.st p.gPos p.idx req off).freeMetaRing = p.st.freeMetaRing := by rw [V.w]
  have eSec : (withUserSlot p.st p.gPos p.idx req off).secret = p.st.secret := by rw [V.w]
  have hrepW : ∀ ma ∈ (withUserSlot p.st p.gPos p.idx req off).metaAreas,
      MetaAreaRep (s b).mem (withUserSlot p.st p.gPos p.idx req off).secret ma := by
    rw [eMA, eSec]; exact hrep.2.1
  rcases ha with (⟨y, hy, rfl⟩ | ⟨f, hf, y, hy, rfl⟩) | ⟨j, hj, rfl⟩
  · obtain ⟨h1, -, h3'⟩ := c.metaFp V hy
    obtain ⟨-, -, ⟨ma, hma, k, hk, hM⟩, -⟩ := si_wf hsi _ V.wmem
    have hrw : IsRw (s b).mem (g.metaAddr + BitVec.ofNat 64 y) := by
      have e : g.metaAddr = ma.base + BitVec.ofNat 64 (24 + 40 * k) := hM
      rw [e]; exact carved_rw hsi hrepW hma hk hy
    exact ⟨Or.inl h1, hrw, fun hf => h3' (frozen_image hf), fun hg => h3' (frozen_image (Or.inl hg))⟩
  · obtain ⟨-, ma, hma, k, hk, hfe⟩ := si_freeMeta hsi f hf
    have hc := si_metaAreas hsi ma hma
    unfold META_AREA_NSLOTS at hc
    have hmsf : MS f := by rw [hfe]; exact ms_carved hsi hma hk
    have hmW : InMetaArea (withUserSlot p.st p.gPos p.idx req off) (f + BitVec.ofNat 64 y) := by
      rw [hfe, add_ofNat_add_q837l]; exact inMeta_of hsi hma (by omega)
    have hm : InMetaArea p.st (f + BitVec.ofNat 64 y) := V.rtW'.meta.2 hmW
    have hfl := (c.mb b).2.2.2.2.2.2.2.2.2.2.1
    have hnf : ¬ InFlight p.fl (f + BitVec.ofNat 64 y) := by
      refine ms_noFlight hmsf (fun m hm' => ?_) (by omega)
      obtain ⟨⟨ma', hma', k', hk', rfl⟩, h2, -⟩ := hfl.2 m hm'
      refine ⟨ms_carved hsi (by rw [eMA]; exact hma') hk', fun e => h2 ?_⟩
      rw [e, ← eFR]; exact hf
    have himg := ((c.mb b).2.1.1 _ (Or.inr (Or.inl hm))).2.2.2
    have hrw : IsRw (s b).mem (f + BitVec.ofNat 64 y) := by
      rw [hfe]; exact carved_rw hsi hrepW hma hk (by omega)
    exact ⟨Or.inl ⟨Or.inr (Or.inl hm), c.liveW V hm, hnf⟩, hrw, fun hf' => himg (frozen_image hf'),
      fun hg => himg (frozen_image (Or.inl hg))⟩
  · have hs := ctx_hs j (by omega)
    have hctx := hrep.1
    dsimp only [CtxRep] at hctx
    obtain ⟨-, -, -, c4, -, -, -, -, -, -, -, -, c13, c14, -, c16, -⟩ := hctx
    have hrw : IsRw (s b).mem (mallocCtxAddr + BitVec.ofNat 64 j) := by
      rcases hj with hj | hj | hj
      · have := (c4 (j - 0x10) (by simp [leBytes64]; omega)).1
        rw [show (0x10#64 : BitVec 64) = BitVec.ofNat 64 0x10 from rfl, add_ofNat_add_q837l,
          show 0x10 + (j - 0x10) = j by omega] at this
        exact this
      · by_cases hu : j < 0x350
        · have := (c13 ((j - 0x1d0) / 8) (by omega) ((j - 0x1d0) % 8) (by simp [leBytes64]; omega)).1
          rw [add_ofNat_add_q837l, show 0x1d0 + 8 * ((j - 0x1d0) / 8) + (j - 0x1d0) % 8 = j by omega] at this
          exact this
        · have := (c14 (j - 0x350) (by omega) 0 (by simp)).1
          rw [add_ofNat_add_q837l, show 0x350 + (j - 0x350) + 0 = j by omega] at this
          exact this
      · subst hj
        have := (c16 0 (by simp)).1
        rw [show (0x390#64 : BitVec 64) = BitVec.ofNat 64 0x390 from rfl, add_ofNat_add_q837l] at this
        exact this
    exact ⟨Or.inr (Or.inl hs), hrw, heapStatic_not_frozen hs, heapStatic_not_got hs⟩

/-- No byte `free_group` writes is in the stack frame window. -/
theorem NC.ewWin (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool) {a : BitVec 64}
    (ha : EW (withUserSlot p.st p.gPos p.idx req off) g.metaAddr a) :
    ¬ Win (s false).sp 0x20 a := by
  intro hw
  have hni := ((c.win V).2 b a hw).2.2
  rcases ha with h | h
  · have hsep := c.msepW V
    have hM : ∃ x ∈ (withUserSlot p.st p.gPos p.idx req off).groups, x.metaAddr = g.metaAddr :=
      ⟨V.gW, V.wmem, rfl⟩
    have hreg : InMRegion (withUserSlot p.st p.gPos p.idx req off) p.rs a :=
      Or.inr (Or.inl (hw_meta V.hsi hM h))
    exact (hsep.1 a hreg).2.2.1 hni.2
  · exact hni.1 (cw_img h)

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R9
/-!
# q812 `nontrivial_free` (Brief S): the context words after `free_group`'s stores

`seqN`, `usN`, `usL`: the new `seq` byte and `unmap_seq` bytes. `mSq_wroteS`: `mSq` writes only
`unmap_seq`/`seq` bytes (`SQ`); `fqM_wroteH`: `fqM` writes only the `meta`, the free `meta`s'
links and `free_meta_head` (`HQ`). `mSq_seq`, `mSq_us`: the bytes `mSq` leaves. `gE_usage`,
`gE_seq`, `gE_us`, `gE_head`: the context words of `gE m0 …`.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

open Q812CI (zz )

theorem ctx_inj {j j' : Nat} (hj : j < 0x3a0) (hj' : j' < 0x3a0)
    (h : mallocCtxAddr + BitVec.ofNat 64 j = mallocCtxAddr + BitVec.ofNat 64 j') : j = j' := by
  have := congrArg BitVec.toNat h
  rw [toNat_add_ofNat_q837l _ _ (by simp [mallocCtxAddr]; omega),
    toNat_add_ofNat_q837l _ _ (by simp [mallocCtxAddr]; omega)] at this
  omega

theorem wstep {A : BitVec 64 → Prop} {m0 m : Memory} (W : Q772.Wrote A m0 m) {a : BitVec 64}
    (hin : Q772.InSet A a 8) (hr : Q772.RwN m0 a 8) (v : BitVec 64) :
    Q772.Wrote A m0 (m.write64 a v) :=
  W.trans_q837l (Q772.Wrote.w64_q837l v hin (W.rwN hr))

section
variable {X : MallocngState} {M : BitVec 64}

theorem hq_M {y : Nat} (hy : y < 40) : HQ X M (M + BitVec.ofNat 64 y) := Or.inl (Or.inl ⟨y, hy, rfl⟩)

/-- `fqM` writes only `HQ`. -/
theorem fqM_wroteH {m : Memory} {H P H' : BitVec 64}
    (hrM : ∀ y, y < 40 → IsRw m (M + BitVec.ofNat 64 y))
    (hrF : ∀ f ∈ X.freeMetaRing, ∀ y, y < 16 → IsRw m (f + BitVec.ofNat 64 y))
    (hrC : ∀ j, (0x10 ≤ j ∧ j < 0x18) → IsRw m (mallocCtxAddr + BitVec.ofNat 64 j))
    (hP : H ≠ 0#64 → P ∈ X.freeMetaRing ∧ H' ∈ X.freeMetaRing) :
    Q772.Wrote (HQ X M) m (fqM m M H P H') := by
  have inM : ∀ o, o + 8 ≤ 40 → Q772.InSet (HQ X M) (M + BitVec.ofNat 64 o) 8 :=
    fun o ho i hi => by rw [add_ofNat_add_q837l]; exact hq_M (by omega)
  have rM : ∀ o, o + 8 ≤ 40 → Q772.RwN m (M + BitVec.ofNat 64 o) 8 :=
    fun o ho i hi => by rw [add_ofNat_add_q837l]; exact hrM _ (by omega)
  have inM0 : Q772.InSet (HQ X M) M 8 := fun i hi => hq_M (by omega)
  have rM0 : Q772.RwN m M 8 := fun i hi => hrM i (by omega)
  have e24 : M + 0x10#64 + 8#64 = M + BitVec.ofNat 64 24 := by
    rw [show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
      show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_ofNat_add_q837l]
  have WZ : Q772.Wrote (HQ X M) m (mZ' m M) := by
    have W1 := wstep (Q772.Wrote.refl _ m) inM0 rM0 0#64
    have W2 := wstep W1 (inM 8 (by omega)) (rM 8 (by omega)) 0#64
    have W3 := wstep W2 (inM 16 (by omega)) (rM 16 (by omega)) 0#64
    have W4 := wstep W3 (inM 24 (by omega)) (rM 24 (by omega)) 0#64
    have W5 := wstep W4 (inM 32 (by omega)) (rM 32 (by omega)) 0#64
    unfold mZ' mZ
    rw [e24]
    exact W5
  unfold fqM
  split
  · unfold mQE
    have Wa := wstep WZ inM0 rM0 M
    have Wb := wstep Wa (inM 8 (by omega)) (rM 8 (by omega)) M
    exact wstep Wb (a := mallocCtxAddr + BitVec.ofNat 64 0x10)
      (fun i hi => by rw [add_ofNat_add_q837l]; exact Or.inr ⟨_, by omega, rfl⟩)
      (fun i hi => by rw [add_ofNat_add_q837l]; exact hrC _ (by omega)) M
  · rename_i hH
    obtain ⟨hPm, hH'm⟩ := hP hH
    unfold mQN mQ6 mQ4
    have Wa := wstep WZ (inM 8 (by omega)) (rM 8 (by omega)) H
    have Wb := wstep Wa inM0 rM0 P
    have Wc := wstep Wb (a := P + BitVec.ofNat 64 8)
      (fun i hi => by rw [add_ofNat_add_q837l]; exact Or.inl (Or.inr ⟨P, hPm, _, by omega, rfl⟩))
      (fun i hi => by rw [add_ofNat_add_q837l]; exact hrF P hPm _ (by omega)) M
    exact wstep Wc (a := H') (fun i hi => Or.inl (Or.inr ⟨H', hH'm, i, by omega, rfl⟩))
      (fun i hi => hrF H' hH'm i (by omega)) M

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R10
/-!
# q812 `nontrivial_free` (Brief S): the context words `gE` leaves

`mSq_seq`, `mSq_us`: the `seq` and `unmap_seq` bytes after `mSq`. `fqM_wroteN`: on a non-empty
free ring `fqM` leaves `free_meta_head` alone. `gE_usage`, `gE_seq`, `gE_us`, `gE_head`: the
context words of `gE m0 …` (`usage_by_class` with entry `sc` replaced, `seqN`, `usN`, and the head
of the free ring with `M` appended).
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

open Q812CI (zz )

theorem c390 : mallocCtxAddr + 0x390#64 = mallocCtxAddr + BitVec.ofNat 64 0x390 := rfl

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R11
/-!
# q812 `nontrivial_free` (Brief S): the context words of `gE m0 …`

`gE_usage`, `gE_seq`, `gE_us`, `gE_head`: `usage_by_class` with entry `sc` replaced by `V`, the
`seq` byte `seqN q`, the `unmap_seq` bytes `usN`, and `free_meta_head` = the head of the free ring
with `M` appended, from the entry words and read-write facts.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

theorem ctx_off (o i : Nat) : mallocCtxAddr + BitVec.ofNat 64 o + BitVec.ofNat 64 i =
    mallocCtxAddr + BitVec.ofNat 64 (o + i) := add_ofNat_add_q837l _ _ _

theorem nUS {sc o : Nat} (hsc : sc < 48) (ho : o < 0x3a0) (hn : o < 0x1d0 + 8 * sc ∨ 0x1d0 + 8 * sc + 8 ≤ o) :
    ¬ US sc (mallocCtxAddr + BitVec.ofNat 64 o) := by
  rintro ⟨i, hi, he⟩
  rw [usageA, ctx_off] at he
  have := ctx_inj ho (by omega) he
  omega

theorem nHW {X : MallocngState} {M : BitVec 64} (hHW : ∀ a, HW X M a → ¬ InImage a) {o : Nat}
    (ho : o < 0x3a0) : ¬ HW X M (mallocCtxAddr + BitVec.ofNat 64 o) :=
  fun h => hHW _ h (heapStatic_image (ctx_hs o ho))

/-- Bytes at context offsets outside a written set stay. -/
theorem ctx_keep {A : BitVec 64 → Prop} {m m' : Memory} (W : Q772.Wrote A m m') {o : Nat}
    {bs : List (BitVec 8)} (hn : ∀ i < bs.length, ¬ A (mallocCtxAddr + BitVec.ofNat 64 (o + i)))
    (h : BytesAt m (mallocCtxAddr + BitVec.ofNat 64 o) bs) : BytesAt m' (mallocCtxAddr + BitVec.ofNat 64 o) bs :=
  bytesAt_wr W (fun i hi => by rw [ctx_off]; exact hn i hi) h

/-- `fqM` on a non-empty free ring writes only `HW`. -/
theorem fqM_wroteN {X : MallocngState} {M : BitVec 64} {m : Memory} {H P H' : BitVec 64}
    (hrM : ∀ y, y < 40 → IsRw m (M + BitVec.ofNat 64 y))
    (hrF : ∀ f ∈ X.freeMetaRing, ∀ y, y < 16 → IsRw m (f + BitVec.ofNat 64 y))
    (hH : H ≠ 0#64) (hPm : P ∈ X.freeMetaRing) (hH'm : H' ∈ X.freeMetaRing) :
    Q772.Wrote (HW X M) m (fqM m M H P H') := by
  have inM : ∀ o, o + 8 ≤ 40 → Q772.InSet (HW X M) (M + BitVec.ofNat 64 o) 8 :=
    fun o ho i hi => by rw [add_ofNat_add_q837l]; exact Or.inl ⟨_, by omega, rfl⟩
  have rM : ∀ o, o + 8 ≤ 40 → Q772.RwN m (M + BitVec.ofNat 64 o) 8 :=
    fun o ho i hi => by rw [add_ofNat_add_q837l]; exact hrM _ (by omega)
  have inM0 : Q772.InSet (HW X M) M 8 := fun i hi => Or.inl ⟨i, by omega, rfl⟩
  have rM0 : Q772.RwN m M 8 := fun i hi => hrM i (by omega)
  have e24 : M + 0x10#64 + 8#64 = M + BitVec.ofNat 64 24 := by
    rw [show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
      show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_ofNat_add_q837l]
  have WZ : Q772.Wrote (HW X M) m (mZ' m M) := by
    have W1 := wstep (Q772.Wrote.refl _ m) inM0 rM0 0#64
    have W2 := wstep W1 (inM 8 (by omega)) (rM 8 (by omega)) 0#64
    have W3 := wstep W2 (inM 16 (by omega)) (rM 16 (by omega)) 0#64
    have W4 := wstep W3 (inM 24 (by omega)) (rM 24 (by omega)) 0#64
    have W5 := wstep W4 (inM 32 (by omega)) (rM 32 (by omega)) 0#64
    unfold mZ' mZ
    rw [e24]
    exact W5
  unfold fqM
  rw [if_neg hH]
  unfold mQN mQ6 mQ4
  have Wa := wstep WZ (inM 8 (by omega)) (rM 8 (by omega)) H
  have Wb := wstep Wa inM0 rM0 P
  have Wc := wstep Wb (a := P + BitVec.ofNat 64 8)
    (fun i hi => by rw [add_ofNat_add_q837l]; exact Or.inr ⟨P, hPm, _, by omega, rfl⟩)
    (fun i hi => by rw [add_ofNat_add_q837l]; exact hrF P hPm _ (by omega)) M
  exact wstep Wc (a := H') (fun i hi => Or.inr ⟨H', hH'm, i, by omega, rfl⟩)
    (fun i hi => hrF H' hH'm i (by omega)) M

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R12
/-!
# q812 `nontrivial_free` (Brief S): the context words of `gE m0 …` (values)
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

theorem mQE0_wrote {X : MallocngState} {M : BitVec 64} {m : Memory}
    (hrM : ∀ y, y < 40 → IsRw m (M + BitVec.ofNat 64 y)) :
    Q772.Wrote (HW X M) m (((mZ' m M).write64 M M).write64 (M + 8#64) M) := by
  have inM : ∀ o, o + 8 ≤ 40 → Q772.InSet (HW X M) (M + BitVec.ofNat 64 o) 8 :=
    fun o ho i hi => by rw [add_ofNat_add_q837l]; exact Or.inl ⟨_, by omega, rfl⟩
  have rM : ∀ o, o + 8 ≤ 40 → Q772.RwN m (M + BitVec.ofNat 64 o) 8 :=
    fun o ho i hi => by rw [add_ofNat_add_q837l]; exact hrM _ (by omega)
  have inM0 : Q772.InSet (HW X M) M 8 := fun i hi => Or.inl ⟨i, by omega, rfl⟩
  have rM0 : Q772.RwN m M 8 := fun i hi => hrM i (by omega)
  have e24 : M + 0x10#64 + 8#64 = M + BitVec.ofNat 64 24 := by
    rw [show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
      show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_ofNat_add_q837l]
  have WZ : Q772.Wrote (HW X M) m (mZ' m M) := by
    have W1 := wstep (Q772.Wrote.refl _ m) inM0 rM0 0#64
    have W2 := wstep W1 (inM 8 (by omega)) (rM 8 (by omega)) 0#64
    have W3 := wstep W2 (inM 16 (by omega)) (rM 16 (by omega)) 0#64
    have W4 := wstep W3 (inM 24 (by omega)) (rM 24 (by omega)) 0#64
    have W5 := wstep W4 (inM 32 (by omega)) (rM 32 (by omega)) 0#64
    unfold mZ' mZ
    rw [e24]
    exact W5
  have Wa := wstep WZ inM0 rM0 M
  exact wstep Wa (inM 8 (by omega)) (rM 8 (by omega)) M

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R13
/-!
# q812 `nontrivial_free` (Brief S): word preservation lemmas for the free ring

`slot_word_ne`: words of distinct `meta` slots (or disjoint offsets of one slot) are apart.
`keepW`: a `meta` word survives a store to another `meta` word. `keepI`: a heap word survives
stores to image bytes. `keepZ`: a `meta` word of another slot survives `mZ'`.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

theorem slot_word_ne {a b : BitVec 64} (ha : MS a) (hb : MS b) {o1 o2 : Nat} (h1 : o1 + 8 ≤ 40)
    (h2 : o2 + 8 ≤ 40) (hd : a ≠ b ∨ o1 + 8 ≤ o2 ∨ o2 + 8 ≤ o1) {i j : Nat} (hi : i < 8) (hj : j < 8) :
    a + BitVec.ofNat 64 (o1 + i) ≠ b + BitVec.ofNat 64 (o2 + j) := by
  intro he
  rcases hd with hd | hd
  · exact hd (ms_eq ha hb (by omega) (by omega) he)
  · obtain ⟨B, k, hB, hT, hk, rfl⟩ := ha
    obtain ⟨B', k', hB', hT', hk', rfl⟩ := hb
    have := (slot_eq hB hB' hT hT' hk hk' (by omega) (by omega) he).1
    omega

theorem off0 (x : BitVec 64) : ∀ i, x + BitVec.ofNat 64 i = x + BitVec.ofNat 64 (0 + i) := by simp

theorem off8 (x : BitVec 64) : ∀ i, x + 8#64 + BitVec.ofNat 64 i = x + BitVec.ofNat 64 (8 + i) :=
  fun i => add_ofNat_add_q837l _ _ _

/-- A `meta` word survives a store to another `meta` word. -/
theorem keepW {m : Memory} {x c a b : BitVec 64} (ha : MS a) (hb : MS b) {o1 o2 : Nat}
    (h1 : o1 + 8 ≤ 40) (h2 : o2 + 8 ≤ 40) (hd : a ≠ b ∨ o1 + 8 ≤ o2 ∨ o2 + 8 ≤ o1)
    (hx : ∀ i, x + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (o1 + i))
    (hc : ∀ j, c + BitVec.ofNat 64 j = b + BitVec.ofNat 64 (o2 + j))
    (hrw : Q772.RwN m c 8) (v : BitVec 64) {w : BitVec 64} (h : U64At m x w) :
    U64At (m.write64 c v) x w :=
  bytesAt_wr (Q772.Wrote.w64_q837l (A := fun z => ∃ j < 8, z = c + BitVec.ofNat 64 j) v
    (fun j hj => ⟨j, hj, rfl⟩) hrw)
    (fun i hi ⟨j, hj, he⟩ => slot_word_ne ha hb h1 h2 hd (i := i) (j := j)
      (by simp [leBytes64] at hi; omega) hj (by rw [← hx, ← hc]; exact he)) h

/-- A heap word survives stores to image bytes. -/
theorem keepI {A : BitVec 64 → Prop} {m m' : Memory} (W : Q772.Wrote A m m') (hA : ∀ a, A a → InImage a)
    {x w : BitVec 64} (hni : ∀ i, i < 8 → ¬ InImage (x + BitVec.ofNat 64 i)) (h : U64At m x w) :
    U64At m' x w :=
  bytesAt_wr W (fun i hi ha => hni i (by simp [leBytes64] at hi; omega) (hA _ ha)) h

/-- An image word survives stores to heap bytes. -/
theorem keepH {A : BitVec 64 → Prop} {m m' : Memory} (W : Q772.Wrote A m m') (hA : ∀ a, A a → ¬ InImage a)
    {x w : BitVec 64} (hi : ∀ i, i < 8 → InImage (x + BitVec.ofNat 64 i)) (h : U64At m x w) :
    U64At m' x w :=
  bytesAt_wr W (fun i hi' ha => hA _ ha (hi i (by simp [leBytes64] at hi'; omega))) h

theorem mZ'_wroteM {m : Memory} {M : BitVec 64} (hrM : ∀ y, y < 40 → IsRw m (M + BitVec.ofNat 64 y)) :
    Q772.Wrote (MB M) m (mZ' m M) := by
  have inM : ∀ o, o + 8 ≤ 40 → Q772.InSet (MB M) (M + BitVec.ofNat 64 o) 8 :=
    fun o ho i hi => by rw [add_ofNat_add_q837l]; exact ⟨_, by omega, rfl⟩
  have rM : ∀ o, o + 8 ≤ 40 → Q772.RwN m (M + BitVec.ofNat 64 o) 8 :=
    fun o ho i hi => by rw [add_ofNat_add_q837l]; exact hrM _ (by omega)
  have inM0 : Q772.InSet (MB M) M 8 := fun i hi => ⟨i, by omega, rfl⟩
  have rM0 : Q772.RwN m M 8 := fun i hi => hrM i (by omega)
  have e24 : M + 0x10#64 + 8#64 = M + BitVec.ofNat 64 24 := by
    rw [show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
      show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_ofNat_add_q837l]
  have W1 := wstep (Q772.Wrote.refl _ m) inM0 rM0 0#64
  have W2 := wstep W1 (inM 8 (by omega)) (rM 8 (by omega)) 0#64
  have W3 := wstep W2 (inM 16 (by omega)) (rM 16 (by omega)) 0#64
  have W4 := wstep W3 (inM 24 (by omega)) (rM 24 (by omega)) 0#64
  have W5 := wstep W4 (inM 32 (by omega)) (rM 32 (by omega)) 0#64
  unfold mZ' mZ
  rw [e24]
  exact W5

/-- A word of another `meta` slot survives `mZ'`. -/
theorem keepZ {m : Memory} {M a x : BitVec 64} (hM : MS M) (ha : MS a) (hne : a ≠ M) {o1 : Nat}
    (h1 : o1 + 8 ≤ 40) (hx : ∀ i, x + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (o1 + i))
    (hrM : ∀ y, y < 40 → IsRw m (M + BitVec.ofNat 64 y)) {w : BitVec 64} (h : U64At m x w) :
    U64At (mZ' m M) x w :=
  bytesAt_wr (mZ'_wroteM hrM) (fun i hi ⟨y, hy, he⟩ => by
    rw [hx] at he
    exact hne (ms_eq ha hM (by simp [leBytes64] at hi; omega) hy he)) h

theorem ringPrev_zero' {F : List (BitVec 64)} (hF : F ≠ []) (d : BitVec 64) :
    ringPrev F 0 = F.getLast?.getD d := by
  unfold ringPrev
  have hl : 0 < F.length := List.length_pos_iff.2 hF
  rw [isEmpty_ne hl]
  simp only [Bool.false_eq_true, if_false]
  rw [show 0 + F.length - 1 = F.length - 1 by omega, Nat.mod_eq_of_lt (by omega),
    List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
  simp [List.getD, List.getElem?_eq_getElem (show F.length - 1 < F.length by omega)]

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R14
/-!
# q812 `nontrivial_free` (Brief S): the free ring after `free_meta`

`fqM_free`: after `fqM m M H P H'` on a memory `m` holding the free ring `F` (with `H` its head,
`P` its tail, `H' = H`), every `meta` of `F ++ [M]` has the links of the ring with `M` appended.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

theorem tW {m m' : Memory} (W : Q772.Wrote (fun _ => True) m m') {c : BitVec 64} (hr : Q772.RwN m c 8)
    (v : BitVec 64) : Q772.Wrote (fun _ => True) m (m'.write64 c v) :=
  wstep W (fun _ _ => trivial) hr v

theorem fqM_free {F : List (BitVec 64)} {M : BitVec 64} {m : Memory} {H P H' : BitVec 64}
    (Q : FQ F M m H P H') (ctxW : ∀ j, j < 8 → InImage (mallocCtxAddr + 0x10#64 + BitVec.ofNat 64 j))
    (hni : ∀ a, (∃ y < 40, a = M + BitVec.ofNat 64 y) ∨ (∃ f ∈ F, ∃ y < 16, a = f + BitVec.ofNat 64 y) →
      ¬ InImage a)
    (hrC : Q772.RwN m (mallocCtxAddr + 0x10#64) 8) :
    ∀ i (h : i < (F ++ [M]).length),
      FreeMetaRep (fqM m M H P H') (F ++ [M]) i ((F ++ [M])[i]'h) := by
  have rwM : ∀ o, o + 8 ≤ 40 → Q772.RwN m (M + BitVec.ofNat 64 o) 8 :=
    fun o ho i hi => by rw [add_ofNat_add_q837l]; exact Q.rM _ (by omega)
  have rwM0 : Q772.RwN m M 8 := fun i hi => Q.rM i (by omega)
  have rwM8 : Q772.RwN m (M + 8#64) 8 := rwM 8 (by omega)
  have rwF0 : ∀ f ∈ F, Q772.RwN m f 8 := fun f hf i hi => Q.rF f hf i (by omega)
  have rwF8 : ∀ f ∈ F, Q772.RwN m (f + 8#64) 8 :=
    fun f hf i hi => by rw [off8]; exact Q.rF f hf _ (by omega)
  have WZ : Q772.Wrote (fun _ => True) m (mZ' m M) := (mZ'_wroteM Q.rM).mono_q837l (fun _ _ => trivial)
  intro i hi
  rw [List.length_append, List.length_singleton] at hi
  unfold fqM
  by_cases h0 : H = 0#64
  · -- empty free ring
    have hnil : F = [] := by
      cases hf : F with
      | nil => rfl
      | cons f l =>
        exfalso
        have := Q.hH; rw [hf] at this; simp at this
        exact Q.nz f (by rw [hf]; exact List.mem_cons_self) (by rw [← this, h0])
    subst hnil
    simp at hi; subst hi
    rw [if_pos h0]
    unfold mQE
    have W1 := tW WZ rwM0 M
    have W2 := tW W1 rwM8 M
    have hC : Q772.Wrote (fun z => ∃ j < 8, z = mallocCtxAddr + 0x10#64 + BitVec.ofNat 64 j)
        (((mZ' m M).write64 M M).write64 (M + 8#64) M)
        ((((mZ' m M).write64 M M).write64 (M + 8#64) M).write64 (mallocCtxAddr + 0x10#64) M) :=
      Q772.Wrote.w64_q837l M (fun j hj => ⟨j, hj, rfl⟩) (W2.rwN hrC)
    have hCi : ∀ a, (∃ j < 8, a = mallocCtxAddr + 0x10#64 + BitVec.ofNat 64 j) → InImage a := by
      rintro a ⟨j, hj, rfl⟩; exact ctxW j hj
    refine ⟨?_, ?_⟩
    · show U64At _ (([] : List (BitVec 64)) ++ [M])[0] (ringPrev ([] ++ [M]) 0)
      rw [ringPrev_app0]
      simp only [List.nil_append, List.getElem_singleton]
      refine keepI hC hCi (fun j hj => hni _ (Or.inl ⟨j, by omega, rfl⟩)) ?_
      refine keepW Q.mms Q.mms (o1 := 0) (o2 := 8) (by omega) (by omega) (Or.inr (Or.inl (by omega)))
        (off0 M) (off8 M) (W1.rwN rwM8) M ?_
      exact u64w (WZ.rwN rwM0)
    · show U64At _ ((([] : List (BitVec 64)) ++ [M])[0] + 8#64) (ringNext ([] ++ [M]) 0)
      have e := ringNext_appN ([] : List (BitVec 64)) M
      simp only [List.length_nil, List.head?_nil, Option.getD_none] at e
      rw [e]
      simp only [List.nil_append, List.getElem_singleton]
      refine keepI hC hCi (fun j hj => hni _ (Or.inl ⟨8 + j, by omega, (off8 M j)⟩)) ?_
      exact u64w (W1.rwN rwM8)
  · -- non-empty free ring
    rw [if_neg h0]
    have hne : F ≠ [] := by intro hn; rw [hn] at Q; exact h0 Q.hH
    have hn : 0 < F.length := List.length_pos_iff.2 hne
    have hF0 : F[0] = H := by
      rw [Q.hH]; cases F with
      | nil => exact absurd rfl hne
      | cons f l => rfl
    have hFl : F[F.length - 1] = P := by
      rw [Q.hP hne, ringPrev_zero' hne 0#64, List.getLast?_eq_getElem?,
        List.getElem?_eq_getElem (by omega)]
      rfl
    have hHm : H ∈ F := by rw [← hF0]; exact List.getElem_mem _
    have hPm : P ∈ F := by rw [← hFl]; exact List.getElem_mem _
    have hH'm : H' ∈ F := by rw [Q.hH']; exact hHm
    have hMH : M ≠ H := fun e => Q.mF (e ▸ hHm)
    have hMP : M ≠ P := fun e => Q.mF (e ▸ hPm)
    have hMH' : M ≠ H' := fun e => Q.mF (e ▸ hH'm)
    unfold mQN mQ6 mQ4
    have W1 := tW WZ rwM8 H
    have W2 := tW W1 rwM0 P
    have W3 := tW W2 (rwF8 P hPm) M
    have msH' := Q.fms H' hH'm
    have msP := Q.fms P hPm
    by_cases hiN : i = F.length
    · -- the new meta M
      subst hiN
      have eM : (F ++ [M])[F.length] = M := by simp
      refine ⟨?_, ?_⟩
      · rw [eM, ringPrev_appN, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
        simp only [Option.getD_some]
        rw [hFl]
        refine keepW Q.mms msH' (o1 := 0) (o2 := 0) (by omega) (by omega) (Or.inl hMH')
          (off0 M) (off0 H') (W3.rwN (rwF0 H' hH'm)) M ?_
        refine keepW Q.mms msP (o1 := 0) (o2 := 8) (by omega) (by omega) (Or.inl hMP)
          (off0 M) (off8 P) (W2.rwN (rwF8 P hPm)) M ?_
        exact u64w (W1.rwN rwM0)
      · rw [eM, ringNext_appN]
        have : F.head?.getD M = H := by
          cases F with
          | nil => exact absurd rfl hne
          | cons f l => simpa using hF0
        rw [this]
        refine keepW Q.mms msH' (o1 := 8) (o2 := 0) (by omega) (by omega) (Or.inl hMH')
          (off8 M) (off0 H') (W3.rwN (rwF0 H' hH'm)) M ?_
        refine keepW Q.mms msP (o1 := 8) (o2 := 8) (by omega) (by omega) (Or.inl hMP)
          (off8 M) (off8 P) (W2.rwN (rwF8 P hPm)) M ?_
        refine keepW Q.mms Q.mms (o1 := 8) (o2 := 0) (by omega) (by omega) (Or.inr (Or.inr (by omega)))
          (off8 M) (off0 M) (W1.rwN rwM0) P ?_
        exact u64w (WZ.rwN rwM8)
    · -- an old free meta
      have hi' : i < F.length := by omega
      have eF : (F ++ [M])[i] = F[i] := List.getElem_append_left hi'
      rw [eF]
      have hfm : F[i] ∈ F := List.getElem_mem _
      have msf := Q.fms _ hfm
      have hfM : F[i] ≠ M := fun e => Q.mF (e ▸ hfm)
      obtain ⟨o1, o2⟩ := Q.hold i hi'
      have rwZ : ∀ y, y < 40 → IsRw m (M + BitVec.ofNat 64 y) := Q.rM
      refine ⟨?_, ?_⟩
      · by_cases hi0 : i = 0
        · subst hi0
          rw [ringPrev_app0]
          have e : F[0] = H' := by rw [Q.hH']; exact hF0
          rw [e]
          exact u64w (W3.rwN (rwF0 H' hH'm))
        · rw [ringPrev_app _ _ (by omega) hi']
          have hfH' : F[i] ≠ H' := by
            rw [Q.hH', ← hF0]; intro e; exact hi0 (nodup_idx Q.nd hi' hn e)
          refine keepW msf msH' (o1 := 0) (o2 := 0) (by omega) (by omega) (Or.inl hfH')
            (off0 _) (off0 H') (W3.rwN (rwF0 H' hH'm)) M ?_
          refine keepW msf msP (o1 := 0) (o2 := 8) (by omega) (by omega) (Or.inr (Or.inl (by omega)))
            (off0 _) (off8 P) (W2.rwN (rwF8 P hPm)) M ?_
          refine keepW msf Q.mms (o1 := 0) (o2 := 0) (by omega) (by omega) (Or.inl hfM)
            (off0 _) (off0 M) (W1.rwN rwM0) P ?_
          refine keepW msf Q.mms (o1 := 0) (o2 := 8) (by omega) (by omega) (Or.inl hfM)
            (off0 _) (off8 M) (WZ.rwN rwM8) H ?_
          exact keepZ Q.mms msf hfM (o1 := 0) (by omega) (off0 _) rwZ o1
      · by_cases hiL : i = F.length - 1
        · subst hiL
          rw [ringNext_appL _ _ hn]
          rw [hFl]
          refine keepW msP msH' (o1 := 8) (o2 := 0) (by omega) (by omega) (Or.inr (Or.inr (by omega)))
            (off8 P) (off0 H') (W3.rwN (rwF0 H' hH'm)) M ?_
          exact u64w (W2.rwN (rwF8 P hPm))
        · rw [ringNext_app _ _ (by omega)]
          have hfP : F[i] ≠ P := by
            rw [← hFl]; intro e; exact hiL (nodup_idx Q.nd hi' (by omega) e)
          refine keepW msf msH' (o1 := 8) (o2 := 0) (by omega) (by omega) (Or.inr (Or.inr (by omega)))
            (off8 _) (off0 H') (W3.rwN (rwF0 H' hH'm)) M ?_
          refine keepW msf msP (o1 := 8) (o2 := 8) (by omega) (by omega) (Or.inl hfP)
            (off8 _) (off8 P) (W2.rwN (rwF8 P hPm)) M ?_
          refine keepW msf Q.mms (o1 := 8) (o2 := 0) (by omega) (by omega) (Or.inl hfM)
            (off8 _) (off0 M) (W1.rwN rwM0) P ?_
          refine keepW msf Q.mms (o1 := 8) (o2 := 8) (by omega) (by omega) (Or.inl hfM)
            (off8 _) (off8 M) (WZ.rwN rwM8) H ?_
          exact keepZ Q.mms msf hfM (o1 := 8) (by omega) (off8 _) rwZ o2

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R16
/-!
# q812 `nontrivial_free` (Brief S): the post clauses for a group on no ring

`NC.evW`: the entry facts `EV` on any memory the frame stores led to. `NC.postOB`: TailH.hPost's
conjunction for the store chain `gE` over the prologue's frame (`next = 0` / `sc > 47`, given
the usage value `Vv`), with the post state `postE` (group erased, meta appended to the free ring,
usage entry replaced, seq / unmap_seq advanced).
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

open Q812L2

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

theorem si_fnd {st : MallocngState} (hsi : StateInv st) : st.freeMetaRing.Nodup := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hsi
  exact h

theorem si_fnm {st : MallocngState} (hsi : StateInv st) :
    ∀ m ∈ st.freeMetaRing, m ∉ st.groups.map GroupDesc.metaAddr := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hsi
  exact h

theorem head_last_mem {F : List (BitVec 64)} (h : F.headD 0#64 ≠ 0#64) :
    ringPrev F 0 ∈ F ∧ F.headD 0#64 ∈ F := by
  cases F with
  | nil => exact absurd rfl h
  | cons f l =>
    refine ⟨?_, List.mem_cons_self⟩
    rw [ringPrev_zero' (List.cons_ne_nil f l) 0#64, List.getLast?_eq_getLast (List.cons_ne_nil f l)]
    exact List.getLast_mem _

theorem VD.eF (V : VD p.st p.gPos p.idx g h3 req off) :
    (withUserSlot p.st p.gPos p.idx req off).freeMetaRing = p.st.freeMetaRing := by rw [V.w]

theorem NC.evW (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool) {m0 : Memory}
    (hW : Q772.Wrote (Win (s false).sp 0x20) (s b).mem m0) (hsc : g.sc < 48) :
    EV (withUserSlot p.st p.gPos p.idx req off) g.metaAddr m0 g.sc (p.st.freeMetaRing.headD 0#64)
      (ringPrev p.st.freeMetaRing 0) (p.st.freeMetaRing.headD 0#64) where
  hsc := hsc
  rC := fun j hj => hW.isRw_q837l (c.ewA V b (Or.inr ⟨j, hj, rfl⟩)).2.1
  rM := fun y hy => hW.isRw_q837l (c.ewA V b (Or.inl (Or.inl ⟨y, hy, rfl⟩))).2.1
  rF := fun f hf y hy => hW.isRw_q837l (c.ewA V b (Or.inl (Or.inr ⟨f, hf, y, hy, rfl⟩))).2.1
  hP := fun h => by rw [V.eF]; exact head_last_mem h
  hHW := fun a ha => hw_img V.hsi (c.msepW V) ⟨V.gW, V.wmem, rfl⟩ ha

/-- The facts on the free ring `gE_free` needs, from `StateInv`. -/
theorem VD.fq (V : VD p.st p.gPos p.idx g h3 req off) :
    (∀ f ∈ (withUserSlot p.st p.gPos p.idx req off).freeMetaRing, MS f) ∧ MS g.metaAddr ∧
    g.metaAddr ∉ (withUserSlot p.st p.gPos p.idx req off).freeMetaRing ∧
    (withUserSlot p.st p.gPos p.idx req off).freeMetaRing.Nodup ∧
    (∀ f ∈ (withUserSlot p.st p.gPos p.idx req off).freeMetaRing, f ≠ 0#64) := by
  refine ⟨fun f hf => freeForm V.hsi hf, by have := metaForm V.hsi V.wmem; exact this,
    fun hm => si_fnm V.hsi _ hm (List.mem_map.2 ⟨V.gW, V.wmem, rfl⟩), si_fnd V.hsi,
    fun f hf => (si_freeMeta V.hsi f hf).1⟩

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R19
/-!
# q812 `nontrivial_free` (Brief S): TailH's read fields before `free_meta` (group on no ring)

On `m b = (nM (s b) B).write64 (usage[sc]) Vv` and `mSq (m b) q sc`: the flags word, the seq byte,
the unmap_seq bytes, the group pointer and the read-write `meta` words.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

open Q812L2

theorem e24M (M : BitVec 64) : M + 0x10#64 + 8#64 = M + BitVec.ofNat 64 24 := by
  rw [show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
    show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_ofNat_add_q837l]

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R20
/-!
# q812 `nontrivial_free` (Brief S): TailH's read fields in `free_meta` (group on no ring)

`free_meta_head`, the old head's `prev` (the tail), `m->next` after the stores, and the
read-write words, on `mSq (m b) q sc` and the `queue` stages after it.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

open Q812L2

theorem mZ_wroteM {m : Memory} {M : BitVec 64} (hrM : ∀ y, y < 40 → IsRw m (M + BitVec.ofNat 64 y)) :
    Q772.Wrote (MB M) m (mZ m M) := by
  have inM : ∀ o, o + 8 ≤ 40 → Q772.InSet (MB M) (M + BitVec.ofNat 64 o) 8 :=
    fun o ho i hi => by rw [add_ofNat_add_q837l]; exact ⟨_, by omega, rfl⟩
  have rM : ∀ o, o + 8 ≤ 40 → Q772.RwN m (M + BitVec.ofNat 64 o) 8 :=
    fun o ho i hi => by rw [add_ofNat_add_q837l]; exact hrM _ (by omega)
  have inM0 : Q772.InSet (MB M) M 8 := fun i hi => ⟨i, by omega, rfl⟩
  have rM0 : Q772.RwN m M 8 := fun i hi => hrM i (by omega)
  have W1 := wstep (Q772.Wrote.refl _ m) inM0 rM0 0#64
  have W2 := wstep W1 (inM 8 (by omega)) (rM 8 (by omega)) 0#64
  have W3 := wstep W2 (inM 16 (by omega)) (rM 16 (by omega)) 0#64
  have W4 := wstep W3 (inM 24 (by omega)) (rM 24 (by omega)) 0#64
  unfold mZ
  rw [e24M]
  exact W4

theorem getElem0_headD {F : List (BitVec 64)} (h : 0 < F.length) : F[0] = F.headD 0#64 := by
  cases F with
  | nil => simp at h
  | cons f l => rfl

theorem headD_ne_nil {F : List (BitVec 64)} (h : F.headD 0#64 ≠ 0#64) : 0 < F.length := by
  cases F with
  | nil => exact absurd rfl h
  | cons f l => simp

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R27
/-!
# q812 `nontrivial_free` (Brief S): the model for `next = m` (the group alone on its ring)

`ring_one`: a group whose `next` is its own meta is alone on its ring. `stD X i M sc`: `stE` with
ring `sc` emptied. `siD`: its `StateInv`.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

theorem ring_one {X : MallocngState} (hsi : StateInv X) {y : GroupDesc} (hy : y ∈ X.groups)
    (h48 : y.sc < 48) (hnm : y.nextMeta = y.metaAddr) :
    ∃ hsc : y.sc < X.activeRings.length, X.activeRings[y.sc]'hsc = [y.groupId] := by
  have h6 : X.activeRings.length = 48 := hsi.2.2.2.2.2.1
  have hsc : y.sc < X.activeRings.length := by omega
  refine ⟨hsc, ?_⟩
  have hon : y.groupId ∈ X.activeRings[y.sc]'hsc := by
    refine Classical.byContradiction (fun hoff => ?_)
    have h0 := (hsi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 y hy
      (Or.inr (fun _ => hoff))).2.1
    have hm0 := (si_wf hsi y hy).2.1
    exact hm0 (by rw [← hnm]; exact h0)
  obtain ⟨d1, d2, d3, d4⟩ := si_ring hsi y.sc hsc
  generalize hR : X.activeRings[y.sc]'hsc = R at hon d1 d2 d3 d4 ⊢
  obtain ⟨i, hi, hiy⟩ := List.getElem_of_mem hon
  have e := (d4 i hi y hy hiy.symm).2
  rw [hnm] at e
  by_cases hn : R.length = 1
  · match R, hn, hi, hiy with
    | [a], _, hi, hiy =>
      have : i = 0 := by simp at hi; omega
      subst this
      simp at hiy; rw [hiy]
  · exfalso
    have hj : (i + 1) % R.length < R.length := Nat.mod_lt _ (by omega)
    have hji : (i + 1) % R.length ≠ i := by
      intro h
      rcases Nat.lt_or_ge (i + 1) R.length with h' | h'
      · rw [Nat.mod_eq_of_lt h'] at h; omega
      · have e1 : i + 1 = R.length := by omega
        rw [e1, Nat.mod_self] at h; omega
    unfold ringNext at e
    rw [isEmpty_ne (by simp; omega)] at e
    simp only [Bool.false_eq_true, if_false, List.length_map] at e
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj] at e
    simp only [Option.map_some, Option.getD_some] at e
    obtain ⟨z, hz, ez1, ez2⟩ := d2 _ (List.getElem_mem hj)
    rw [← ez1, fmeta_mem (si_ids hsi) hz] at e
    have hyz := nodup_map_inj (si_metas' hsi) hy hz e
    have e2 : R[i] = R[(i + 1) % R.length] := by rw [hiy, ← ez1, hyz]
    exact hji (nodup_idx d1 hi hj e2).symm

section
variable {X : MallocngState} {i : Nat} {y : GroupDesc} {M : BitVec 64}

theorem siD (hsi : StateInv X) (hy : X.groups[i]? = some y) (hM : y.metaAddr = M)
    (hps : y.parentSlot = none)
    (hns : ∀ j (h : j < y.slots.length) c pr o, y.slots[j]'h ≠ .nestedGroup c pr o)
    {sc : Nat} (hR : ∀ h : sc < X.activeRings.length, X.activeRings[sc]'h = [y.groupId])
    (hr : ∀ sc' (h : sc' < X.activeRings.length), sc' ≠ sc → y.groupId ∉ X.activeRings[sc']'h) :
    StateInv (stD X i M sc) := by
  have hn := si_metas' hsi
  have hids := si_ids hsi
  have hmem := fun {g : GroupDesc} => mem_erase_iff' GroupDesc.metaAddr hy hn (g := g)
  have hyl : y ∈ X.groups := List.mem_of_getElem? hy
  have hwy := si_wf hsi y hyl
  have hsi' := hsi
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20, c21, c22, c23, c24, c25, c26, c27, c28⟩ := hsi'
  have hsub : ∀ {g}, g ∈ (stD X i M sc).groups → g ∈ X.groups := fun hg => (hmem.1 hg).2
  have hgne : ∀ {g}, g ∈ (stD X i M sc).groups → g.groupId ≠ y.groupId := fun hg e =>
    (hmem.1 hg).1 (nodup_map_inj hids (hsub hg) hyl e)
  have hlen : (X.activeRings.set sc []).length = X.activeRings.length := List.length_set
  refine ⟨c1, c2, c3, c4, c5, by show (X.activeRings.set sc []).length = 48; rw [hlen]; exact c6,
    fun h0 => ?_, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := (c7 h0).2.2.2.2.2.1
    rw [this] at hyl; cases hyl
  · show (X.freeMetaRing ++ [M]).Nodup
    refine List.nodup_append.2 ⟨c19, List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
    intro a ha b hb hab
    rw [List.mem_singleton] at hb
    subst hb; subst hab
    exact c23 _ ha (hM ▸ List.mem_map_of_mem hyl)
  · intro m hm
    rcases List.mem_append.1 hm with h | h
    · exact c20 m h
    · rw [List.mem_singleton] at h
      subst h
      rw [← hM]
      exact ⟨hwy.2.1, hwy.2.2.1⟩
  · exact map_erase_nodup _ hy hids
  · exact map_erase_nodup _ hy hn
  · intro m hm
    rcases List.mem_append.1 hm with h | h
    · intro h'
      exact c23 m h ((List.Sublist.map _ (List.eraseIdx_sublist _ _)).subset h')
    · rw [List.mem_singleton] at h
      subst h
      rw [← hM]
      exact not_mem_erase_map _ hy hn
  · intro g hg
    exact wf_E hsi hy hps M (hsub hg)
  · intro g hg pid pidx hp
    obtain ⟨pg, hpg, h1, h2, preq, off, h3⟩ := c25 g (hsub hg) pid pidx hp
    refine ⟨pg, hmem.2 ⟨?_, hpg⟩, h1, h2, preq, off, h3⟩
    rintro rfl
    exact hns pidx h2 _ _ _ h3
  · intro sc' hsc'
    have hsc'' : sc' < X.activeRings.length := by
      have : sc' < (X.activeRings.set sc []).length := hsc'
      rwa [hlen] at this
    show RingOk (stD X i M sc) sc' ((X.activeRings.set sc [])[sc']'(by rw [hlen]; exact hsc''))
    by_cases e : sc' = sc
    · subst e
      rw [List.getElem_set_self]
      exact ⟨List.nodup_nil, fun _ h => by simp at h, fun _ h => by simp at h, fun j hj => by simp at hj⟩
    · rw [List.getElem_set_ne (Ne.symm e)]
      obtain ⟨r1, r2, r3, r4⟩ := si_ring hsi sc' hsc''
      have hyr : y.groupId ∉ X.activeRings[sc']'hsc'' := hr sc' hsc'' e
      refine ⟨r1, fun gid hgid => ?_, fun gid hgid g hg => r3 gid hgid g (hsub hg), ?_⟩
      · obtain ⟨g, hg, e1, e2⟩ := r2 gid hgid
        refine ⟨g, hmem.2 ⟨?_, hg⟩, e1, e2⟩
        rintro rfl
        exact hyr (e1 ▸ hgid)
      · intro j hj g hg hgj
        have e' := r4 j hj g (hsub hg) hgj
        have hmap : (X.activeRings[sc']'hsc'').map (fmeta (stD X i M sc)) =
            (X.activeRings[sc']'hsc'').map (fmeta X) := by
          rw [List.map_inj_left]
          intro gid hgid
          have hne : (y.groupId == gid) = false := by
            rw [beq_eq_false_iff_ne]
            rintro rfl
            exact hyr hgid
          unfold fmeta
          rw [show (stD X i M sc).groups = X.groups.eraseIdx i from rfl,
            find_erase (p := fun x => x.groupId == gid) hy hne]
        rw [hmap]; exact e'
  · refine ⟨List.Nodup.sublist (flatMap_erase_sub _ hy) c27.1, fun g hg h => c27.2 g (hsub hg) ?_⟩
    rcases h with h | h
    · exact Or.inl h
    · refine Or.inr (fun hsc => ?_)
      by_cases e : g.sc = sc
      · have := hR (e ▸ hsc)
        intro hm
        have hm' : g.groupId ∈ X.activeRings[sc]'(e ▸ hsc) := by
          have : X.activeRings[g.sc]'hsc = X.activeRings[sc]'(e ▸ hsc) := by simp [e]
          rw [← this]; exact hm
        rw [this] at hm'
        exact hgne hg (List.mem_singleton.1 hm')
      · have := h (by show g.sc < (X.activeRings.set sc []).length; rw [hlen]; exact hsc)
        have e3 : (stD X i M sc).activeRings[g.sc]'(by show g.sc < (X.activeRings.set sc []).length; rw [hlen]; exact hsc) =
            X.activeRings[g.sc]'hsc := List.getElem_set_ne (Ne.symm e) _
        rwa [e3] at this
  · obtain ⟨e1, e2, e3, e4⟩ := c28
    exact ⟨e1, fun g hg => e2 g (hsub hg), fun g hg => e3 g (hsub hg), fun g hg => e4 g (hsub hg)⟩

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R28
/-!
# q812 `nontrivial_free` (Brief S): the post state for `next = m`

`postD`: `postE` with ring `sc` emptied. `VD.siPostD`: its StateInv. `VD.mrepD`: its MRep from the
written set `EW ∨ ActW` and the new context words (active heads given).
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

section
variable {st : MallocngState} {gPos idx : Nat} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat} {u : List (BitVec 64)} {q : BitVec 8} {us : List (BitVec 8)} {M : BitVec 64}

theorem VD.postDEq (V : VD st gPos idx g h3 req off) (sc : Nat) :
    postD st gPos idx req off M u q us sc =
      { st with groups := st.groups.eraseIdx gPos, freeMetaRing := st.freeMetaRing ++ [M],
                usageByClass := u, seq := q, unmapSeq := us, activeRings := st.activeRings.set sc [] } := by
  unfold postD stD stE
  rw [V.w]
  simp only [List.eraseIdx_set_eq]

/-- The emptied group alone on its ring. -/
theorem VD.one (V : VD st gPos idx g h3 req off) (h48 : g.sc < 48) (hnm : g.nextMeta = g.metaAddr) :
    ∃ hsc : g.sc < (withUserSlot st gPos idx req off).activeRings.length,
      (withUserSlot st gPos idx req off).activeRings[g.sc]'hsc = [g.groupId] :=
  by have := ring_one (y := V.gW) V.hsi V.wmem h48 hnm; exact this

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R30
/-!
# q812 `nontrivial_free` (Brief S): TailH's read fields on any base memory; the `mJD` stores

`tR1G`, `tR2G`: the read fields of TailH for `(m0.write64 usage Vv)` and its `mSq`, from `EV` at
`m0` and the words at `m0`. `JW`, `mJD_wrote`: `mJD` writes `active[sc]` and the first 16 bytes of
the meta.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

/-! ## `mJD` -/

theorem mJD_wrote {m : Memory} {M : BitVec 64} {sc : Nat} (hA : Q772.RwN m (activeA sc) 8)
    (h0 : Q772.RwN m M 8) (h8 : Q772.RwN m (M + 8#64) 8) : Q772.Wrote (JW sc M) m (mJD m M sc) := by
  have W1 := wstep (Q772.Wrote.refl (JW sc M) m) (fun j hj => Or.inl ⟨j, hj, rfl⟩) hA 0#64
  have W2 := wstep W1 (fun j hj => Or.inr ⟨j, by omega, rfl⟩) h0 0#64
  exact wstep W2 (fun j hj => Or.inr ⟨8 + j, by omega, off8 M j⟩) h8 0#64

theorem ms_off {M : BitVec 64} (hM : MS M) {y y' : Nat} (hy : y < 40) (hy' : y' < 40)
    (h : M + BitVec.ofNat 64 y = M + BitVec.ofNat 64 y') : y = y' := by
  obtain ⟨B, k, hB, hT, hk, rfl⟩ := hM
  have := congrArg BitVec.toNat h
  rw [add_ofNat_add_q837l, add_ofNat_add_q837l, toNat_add_ofNat_q837l _ _ (by omega), toNat_add_ofNat_q837l _ _ (by omega)] at this
  omega

/-- A heap byte (not image) of the meta at offset ≥ 16, or of another meta slot, is not in `JW`. -/
theorem jw_heap {sc : Nat} (hsc : sc < 48) {M a : BitVec 64} (hMs : MS M) (ha : MS a) {o : Nat}
    (ho : o < 40) (hd : a ≠ M ∨ 16 ≤ o) (hni : ¬ InImage (a + BitVec.ofNat 64 o)) :
    ¬ JW sc M (a + BitVec.ofNat 64 o) := by
  rintro (⟨j, hj, he⟩ | ⟨y, hy, he⟩)
  · exact hni (by rw [he, activeA, ctx_off]; exact heapStatic_image (ctx_hs _ (by omega)))
  · rcases hd with hd | hd
    · exact hd (ms_eq ha hMs ho (by omega) he)
    · have e := ms_eq ha hMs ho (by omega) he
      subst e
      have := ms_off hMs ho (by omega) he
      omega

/-- A context byte off `active[sc]` is not in `JW` (the meta is off the image). -/
theorem jw_ctx {sc : Nat} {M : BitVec 64} (hMni : ∀ y, y < 40 → ¬ InImage (M + BitVec.ofNat 64 y))
    {o : Nat} (ho : o < 0x3a0) (hn : o < 0x50 + 8 * sc ∨ 0x50 + 8 * sc + 8 ≤ o) (hsc : sc < 48) :
    ¬ JW sc M (mallocCtxAddr + BitVec.ofNat 64 o) := by
  rintro (⟨j, hj, he⟩ | ⟨y, hy, he⟩)
  · rw [activeA, ctx_off] at he
    have := ctx_inj ho (by omega) he
    omega
  · exact hMni y (by omega) (by rw [← he]; exact heapStatic_image (ctx_hs o ho))

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R31
/-!
# q812 `nontrivial_free` (Brief S): `next = m` — active heads, the entry facts after `mJD`, `JDH`
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

open Q812L2

section
variable {st : MallocngState} {gPos idx : Nat} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat} {u : List (BitVec 64)} {q : BitVec 8} {us : List (BitVec 8)} {M : BitVec 64}

theorem VD.ahmD0 (V : VD st gPos idx g h3 req off) (sc : Nat) :
    activeHeadMeta (postD st gPos idx req off M u q us sc) sc = 0#64 := by
  rw [V.postDEq]
  unfold activeHeadMeta
  dsimp only
  have e : (st.activeRings.set sc []).getD sc [] = [] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_set]
    by_cases h : sc < st.activeRings.length <;> simp [h]
  rw [e]; rfl

theorem VD.ahmD (V : VD st gPos idx g h3 req off) (h48 : g.sc < 48) (hnm : g.nextMeta = g.metaAddr)
    {sc' : Nat} (hne : sc' ≠ g.sc) :
    activeHeadMeta (postD st gPos idx req off M u q us g.sc) sc' = activeHeadMeta st sc' := by
  rw [V.postDEq]
  have hr : g.groupId ∉ st.activeRings.getD sc' [] := by
    intro hm
    have e : (withUserSlot st gPos idx req off).activeRings = st.activeRings := by rw [V.w]
    by_cases h : sc' < st.activeRings.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h] at hm
      have h' : sc' < (withUserSlot st gPos idx req off).activeRings.length := by rw [e]; exact h
      obtain ⟨-, r2, -⟩ := si_ring V.hsi sc' h'
      have hm' : g.groupId ∈ (withUserSlot st gPos idx req off).activeRings[sc']'h' := by
        simp only [e]; exact hm
      obtain ⟨z, hz, e1, e2⟩ := r2 _ hm'
      have := nodup_map_inj (si_ids V.hsi) hz V.wmem e1
      subst this
      exact hne e2.symm
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hm
      simp at hm
  unfold activeHeadMeta
  dsimp only
  have es : (st.activeRings.set g.sc []).getD sc' [] = st.activeRings.getD sc' [] := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne)]
  rw [es]
  cases hh : (st.activeRings.getD sc' []).head? with
  | none => rfl
  | some gid =>
    have hm : gid ∈ st.activeRings.getD sc' [] := List.mem_of_mem_head? (by rw [hh]; rfl)
    have hne' : (fun x : GroupDesc => x.groupId == gid) g = false := by
      simp only [beq_eq_false_iff_ne]
      rintro rfl; exact hr hm
    dsimp only
    rw [find_erase V.hg hne']

end

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

/-- The meta bytes are off the image. -/
theorem NC.mni (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) :
    ∀ y, y < 40 → ¬ InImage (g.metaAddr + BitVec.ofNat 64 y) :=
  fun y hy => (c.metaFp V hy).2.2

/-- `mJD` on a memory the frame stores led to: its written set and the entry facts after it. -/
theorem NC.evD (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool) {m0 : Memory}
    (hW : Q772.Wrote (Win (s false).sp 0x20) (s b).mem m0) (hsc : g.sc < 48) :
    Q772.RwN m0 (activeA g.sc) 8 ∧
    Q772.Wrote (JW g.sc g.metaAddr) m0 (mJD m0 g.metaAddr g.sc) ∧
    EV (withUserSlot p.st p.gPos p.idx req off) g.metaAddr (mJD m0 g.metaAddr g.sc) g.sc
      (p.st.freeMetaRing.headD 0#64) (ringPrev p.st.freeMetaRing 0) (p.st.freeMetaRing.headD 0#64) := by
  have E0 := c.evW V b hW hsc
  have hA : Q772.RwN m0 (activeA g.sc) 8 := fun i hi => hW.isRw_q837l (by
    have := (c.actS b hsc) i (by simp [leBytes64]; omega)
    exact this.1)
  have WJ := mJD_wrote hA (fun i hi => E0.rM i (by omega)) (fun i hi => by rw [off8]; exact E0.rM _ (by omega))
  exact ⟨hA, WJ, ⟨hsc, fun j hj => WJ.isRw_q837l (E0.rC j hj), fun y hy => WJ.isRw_q837l (E0.rM y hy),
    fun f hf y hy => WJ.isRw_q837l (E0.rF f hf y hy), E0.hP, E0.hHW⟩⟩

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R32
/-!
# q812 `nontrivial_free` (Brief S): `NC.postOD`, TailH.hPost for `next = m`
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

open Q812L2

theorem mJD_congr {m₁ m₂ : Memory} {a : BitVec 64} (h : m₁.read8 a = m₂.read8 a) (M : BitVec 64) (sc : Nat) :
    (mJD m₁ M sc).read8 a = (mJD m₂ M sc).read8 a := by
  unfold mJD; exact rd_w64_congr (rd_w64_congr (rd_w64_congr h _ _) _ _) _ _

theorem act_img' {sc : Nat} (hsc : sc < 48) : ∀ i, i < 8 → InImage (activeA sc + BitVec.ofNat 64 i) :=
  fun i hi => by rw [activeA, ctx_off]; exact heapStatic_image (ctx_hs _ (by omega))

theorem jd_act0 {m : Memory} {M : BitVec 64} {sc : Nat} (hsc : sc < 48) (hA : Q772.RwN m (activeA sc) 8)
    (h0 : Q772.RwN m M 8) (h8 : Q772.RwN m (M + 8#64) 8)
    (hMni : ∀ y, y < 40 → ¬ InImage (M + BitVec.ofNat 64 y)) :
    U64At (mJD m M sc) (activeA sc) 0#64 := by
  have W1 : Q772.Wrote (fun _ => True) m (m.write64 (activeA sc) 0#64) :=
    Q772.Wrote.w64_q837l 0#64 (fun _ _ => trivial) hA
  have h1 : U64At (m.write64 (activeA sc) 0#64) (activeA sc) 0#64 := u64w hA
  have W2 : Q772.Wrote (MB M) (m.write64 (activeA sc) 0#64) ((m.write64 (activeA sc) 0#64).write64 M 0#64) :=
    Q772.Wrote.w64_q837l 0#64 (fun j hj => ⟨j, by omega, rfl⟩) (W1.rwN h0)
  have h2 := keepH W2 (fun a ⟨y, hy, he⟩ => he ▸ hMni y hy) (act_img' hsc) h1
  have W3 : Q772.Wrote (MB M) ((m.write64 (activeA sc) 0#64).write64 M 0#64)
      (((m.write64 (activeA sc) 0#64).write64 M 0#64).write64 (M + 8#64) 0#64) :=
    Q772.Wrote.w64_q837l 0#64 (fun j hj => ⟨8 + j, by omega, off8 M j⟩) ((W1.trans_q837l (W2.mono_q837l (fun _ _ => trivial))).rwN h8)
  have h3 := keepH W3 (fun a ⟨y, hy, he⟩ => he ▸ hMni y hy) (act_img' hsc) h2
  unfold mJD; exact h3

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

theorem jw_sub {X : MallocngState} {M : BitVec 64} {sc : Nat} (hsc : sc < 48) {a : BitVec 64}
    (h : JW sc M a) : EW X M a ∨ ActW a := by
  rcases h with ⟨j, hj, he⟩ | ⟨y, hy, he⟩
  · exact Or.inr ⟨8 * sc + j, by omega, by rw [he, activeA, ctx_off, Nat.add_assoc]⟩
  · exact Or.inl (Or.inl (Or.inl ⟨y, by omega, he⟩))

/-- Words at `m0` survive `mJD`: free metas' words, ctx words off `active[sc]`. -/
theorem NC.jdF (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (hsc : g.sc < 48) {m0 : Memory}
    (WJ : Q772.Wrote (JW g.sc g.metaAddr) m0 (mJD m0 g.metaAddr g.sc))
    {f : BitVec 64} (hf : f ∈ (withUserSlot p.st p.gPos p.idx req off).freeMetaRing) {o : Nat} (ho : o + 8 ≤ 16)
    {w : BitVec 64} (h : U64At m0 (f + BitVec.ofNat 64 o) w) :
    U64At (mJD m0 g.metaAddr g.sc) (f + BitVec.ofNat 64 o) w := by
  obtain ⟨Fms, Mms, MF, -, -⟩ := V.fq
  refine bytesAt_wr WJ (fun i hi => ?_) h
  have hi' : i < 8 := by simp [leBytes64] at hi; omega
  rw [add_ofNat_add_q837l]
  exact jw_heap hsc Mms (Fms f hf) (by omega) (Or.inl (fun e => MF (e ▸ hf)))
    (hw_img V.hsi (c.msepW V) ⟨V.gW, V.wmem, rfl⟩ (Or.inr ⟨f, hf, o + i, by omega, rfl⟩))

theorem NC.jdC (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (hsc : g.sc < 48) {m0 : Memory}
    (WJ : Q772.Wrote (JW g.sc g.metaAddr) m0 (mJD m0 g.metaAddr g.sc))
    {o : Nat} {bs : List (BitVec 8)} (ho : o + bs.length ≤ 0x3a0)
    (hn : o + bs.length ≤ 0x50 + 8 * g.sc ∨ 0x50 + 8 * g.sc + 8 ≤ o)
    (h : BytesAt m0 (mallocCtxAddr + BitVec.ofNat 64 o) bs) :
    BytesAt (mJD m0 g.metaAddr g.sc) (mallocCtxAddr + BitVec.ofNat 64 o) bs :=
  ctx_keep WJ (fun i hi => jw_ctx (c.mni V) (by omega) (by omega) hsc) h

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R33
/-!
# q812 `nontrivial_free` (Brief S): `JDH`, `NC.tailOD` and the obligation `OD` (`next = m`)
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

open Q812L2

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

/-- The words `mJD` and the tail read, on the frame memory after `mJD`. -/
theorem NC.jdWords (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (hsc : g.sc < 48) (b : Bool) :
    let m0 := mJD (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr g.sc
    U64At m0 (g.metaAddr + 32#64) (Q812C.zF g) ∧
    BytesAt m0 (mallocCtxAddr + 0x390#64) [p.st.seq] ∧
    U64At m0 (g.metaAddr + 16#64) g.groupAddr ∧
    U64At m0 (mallocCtxAddr + BitVec.ofNat 64 0x10) (p.st.freeMetaRing.headD 0#64) ∧
    (p.st.freeMetaRing.headD 0#64 ≠ 0#64 →
      U64At m0 (p.st.freeMetaRing.headD 0#64) (ringPrev p.st.freeMetaRing 0)) ∧
    U64At m0 (usageA g.sc) (p.st.usageByClass.getD g.sc 0#64) := by
  intro m0
  have WF := c.frw V b
  obtain ⟨hAF, WJF, EF⟩ := c.evD V b WF hsc
  obtain ⟨Fms, Mms, MF, Fnd, Fnz⟩ := V.fq
  have hrep := (c.mb b).1
  have hM : ∀ o, 16 ≤ o → o + 8 ≤ 40 → ∀ {w}, U64At (nM (s b) ((s false).sp + 0xffffffffffffffe0#64))
      (g.metaAddr + BitVec.ofNat 64 o) w → U64At m0 (g.metaAddr + BitVec.ofNat 64 o) w :=
    fun o h1 h2 w h => bytesAt_wr WJF (fun i hi => by
      have hi' : i < 8 := by simp [leBytes64] at hi; omega
      rw [add_ofNat_add_q837l]
      exact jw_heap hsc Mms Mms (by omega) (Or.inr (by omega)) (c.mni V _ (by omega))) h
  have hz := hM 32 (by omega) (by omega) (c.meta V b).1
  have hseq0 : BytesAt (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) (mallocCtxAddr + 0x390#64)
      [p.st.seq] :=
    bytesAt_wr WF (fun i hi => by
      simp at hi; subst hi; rw [BitVec.add_zero]
      exact c.ewWin V b (Or.inr ⟨0x390, Or.inr (Or.inr rfl), rfl⟩)) hrep.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hseq : BytesAt m0 (mallocCtxAddr + 0x390#64) [p.st.seq] := by
    rw [c390] at hseq0 ⊢
    exact c.jdC V hsc WJF (by simp) (by simp; omega) hseq0
  have hgr := hrep.2.2.2.1 g V.mem
  have hg0 : U64At (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) (g.metaAddr + 16#64) g.groupAddr :=
    bytesAt_wr WF (fun i hi => c.metaWin' V 16 (n := 8) (by omega) i (by simpa [leBytes64] using hi))
      hgr.2.2.1
  have hg := hM 16 (by omega) (by omega) hg0
  have e10 : mallocCtxAddr + 0x10#64 = mallocCtxAddr + BitVec.ofNat 64 0x10 := rfl
  have hh0 : U64At m0 (mallocCtxAddr + BitVec.ofNat 64 0x10) (p.st.freeMetaRing.headD 0#64) := by
    have := hrep.1.2.2.2.1
    rw [e10] at this
    exact c.jdC V hsc WJF (by simp [leBytes64]) (by simp [leBytes64]; omega)
      (c.ctx64 V b (by omega) this)
  have hw0 : p.st.freeMetaRing.headD 0#64 ≠ 0#64 →
      U64At m0 (p.st.freeMetaRing.headD 0#64) (ringPrev p.st.freeMetaRing 0) := by
    intro hH
    have hl := headD_ne_nil hH
    have hw := (hrep.2.2.1 0 hl).1
    rw [getElem0_headD hl] at hw
    have hHX : p.st.freeMetaRing.headD 0#64 ∈ (withUserSlot p.st p.gPos p.idx req off).freeMetaRing := by
      rw [V.eF]; exact (head_last_mem hH).2
    have hw1 : U64At (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) (p.st.freeMetaRing.headD 0#64)
        (ringPrev p.st.freeMetaRing 0) :=
      bytesAt_wr WF (fun i hi => c.ewWin V b (Or.inl (Or.inr ⟨_, hHX, i, by simp [leBytes64] at hi; omega, rfl⟩))) hw
    have := c.jdF V hsc WJF hHX (o := 0) (by omega) (by rw [BitVec.add_zero]; exact hw1)
    rwa [BitVec.add_zero] at this
  have hU : U64At m0 (usageA g.sc) (p.st.usageByClass.getD g.sc 0#64) :=
    c.jdC V hsc WJF (by simp [leBytes64]; omega) (by simp [leBytes64]; omega)
      (c.ctx64 V b (by omega) (hrep.1.2.2.2.2.2.2.2.2.2.2.2.2.1 g.sc hsc))
  exact ⟨hz, hseq, hg, hh0, hw0, hU⟩

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R35
/-!
# q812 `nontrivial_free` (Brief S): rings with one member erased

`ringNext_erase`, `ringPrev_erase`: the neighbours in `A.eraseIdx i` of the entry at position `j`
(position `oj` in `A`): those of `A`, except that the entry before `i` now points to `i`'s next
and the entry after `i` to `i`'s prev.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false

namespace Q812NF

theorem getD_eraseIdx {α : Type} (l : List α) (i k : Nat) (d : α) :
    (l.eraseIdx i).getD k d = if k < i then l.getD k d else l.getD (k + 1) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eraseIdx]
  split <;> rfl

theorem mod_cases {x m : Nat} (hx : x ≤ m) (hm : 0 < m) :
    (x < m ∧ x % m = x) ∨ (x = m ∧ x % m = 0) := by
  by_cases h : x < m
  · exact Or.inl ⟨h, Nat.mod_eq_of_lt h⟩
  · have e : x = m := by omega
    exact Or.inr ⟨e, by rw [e, Nat.mod_self]⟩

theorem pred_cases {i n : Nat} (hi : i < n) :
    (i = 0 ∧ (i + n - 1) % n = n - 1) ∨ (0 < i ∧ (i + n - 1) % n = i - 1) := by
  by_cases h : i = 0
  · subst h; exact Or.inl ⟨rfl, by rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]⟩
  · refine Or.inr ⟨by omega, ?_⟩
    rw [show i + n - 1 = (i - 1) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem ringNext_erase {A : List (BitVec 64)} {i j : Nat} (hn : 2 ≤ A.length) (hi : i < A.length)
    (hj : j < A.length - 1) :
    ringNext (A.eraseIdx i) j =
      if (if j < i then j else j + 1) = (i + A.length - 1) % A.length then ringNext A i
      else ringNext A (if j < i then j else j + 1) := by
  have hl : (A.eraseIdx i).length = A.length - 1 := by rw [List.length_eraseIdx, if_pos hi]
  unfold ringNext
  rw [isEmpty_ne (by omega), isEmpty_ne (by omega), hl]
  simp only [Bool.false_eq_true, if_false]
  rw [getD_eraseIdx]
  generalize A.length = n at *
  rcases pred_cases hi with ⟨h3, e3⟩ | ⟨h3, e3⟩ <;> rw [e3] <;>
  rcases mod_cases (x := j + 1) (m := n - 1) (by omega) (by omega) with ⟨h1, e1⟩ | ⟨h1, e1⟩ <;>
    rw [e1] <;>
  rcases mod_cases (x := i + 1) (m := n) (by omega) (by omega) with ⟨h2, e2⟩ | ⟨h2, e2⟩ <;> rw [e2] <;>
  by_cases h4 : j < i <;> simp only [h4, if_true, if_false]
  all_goals
    try rw [Nat.mod_eq_of_lt (show j + 1 < n by omega)]
  all_goals
    try (rcases mod_cases (x := j + 1 + 1) (m := n) (by omega) (by omega) with ⟨h5, e5⟩ | ⟨h5, e5⟩ <;>
      rw [e5])
  all_goals (repeat' split)
  all_goals first | rfl | omega | exact congrArg (fun k => A.getD k 0#64) (by omega)

theorem ringPrev_erase {A : List (BitVec 64)} {i j : Nat} (hn : 2 ≤ A.length) (hi : i < A.length)
    (hj : j < A.length - 1) :
    ringPrev (A.eraseIdx i) j =
      if (if j < i then j else j + 1) = (i + 1) % A.length then ringPrev A i
      else ringPrev A (if j < i then j else j + 1) := by
  have hl : (A.eraseIdx i).length = A.length - 1 := by rw [List.length_eraseIdx, if_pos hi]
  unfold ringPrev
  rw [isEmpty_ne (by omega), isEmpty_ne (by omega), hl]
  simp only [Bool.false_eq_true, if_false]
  rw [getD_eraseIdx]
  generalize A.length = n at *
  rcases pred_cases hi with ⟨h3, e3⟩ | ⟨h3, e3⟩ <;> rw [e3] <;>
  rcases pred_cases (i := j) (n := n - 1) (by omega) with ⟨h1, e1⟩ | ⟨h1, e1⟩ <;> rw [e1] <;>
  rcases mod_cases (x := i + 1) (m := n) (by omega) (by omega) with ⟨h2, e2⟩ | ⟨h2, e2⟩ <;> rw [e2] <;>
  by_cases h4 : j < i <;> simp only [h4, if_true, if_false]
  all_goals
    try (rcases pred_cases (i := j + 1) (n := n) (by omega) with ⟨h5, e5⟩ | ⟨h5, e5⟩ <;> rw [e5])
  all_goals
    try (rcases pred_cases (i := j) (n := n) (by omega) with ⟨h5, e5⟩ | ⟨h5, e5⟩ <;> rw [e5])
  all_goals (repeat' split)
  all_goals first | rfl | omega | exact congrArg (fun k => A.getD k 0#64) (by omega)

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R36
/-!
# q812 `nontrivial_free` (Brief S): the survivors after an unlink from a ring with other groups

`fixC Pv N hd x`: the group with meta `N` gets `prev := Pv`, the one with meta `Pv` gets
`next := N`, and (when the freed group headed its ring, `hd`) the group with meta `N` is
activated (`avail := act &&& freed`, `freed &&&= ~act`). `act_*`: the activation's mask facts.
`wf_upd`: `GroupWf` of a group with new links and masks, given the mask facts.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

theorem nact32 : ∀ ai, ai < 32 → 0#32 - 2#32 <<< ai = ~~~(actM ai) := by decide

theorem actM_bit {ai : Nat} (h : ai < 32) (j : Nat) : (actM ai).getLsbD j = decide (j < ai + 1) := by
  rw [← BitVec.testBit_toNat, show actM ai = 2#32 <<< ai - 1#32 from rfl, all_ones32 ai h,
    Nat.testBit_two_pow_sub_one]

section
variable {ai : Nat} {F : BitVec 32}

theorem act_and (h : ai < 32) : (actM ai &&& F) &&& (F &&& (0#32 - 2#32 <<< ai)) = 0#32 := by
  rw [nact32 ai h]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero]
  cases (actM ai).getLsbD j <;> cases F.getLsbD j <;> simp [hj]

theorem act_or (h : ai < 32) : (actM ai &&& F) ||| (F &&& (0#32 - 2#32 <<< ai)) = F := by
  rw [nact32 ai h]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not]
  cases (actM ai).getLsbD j <;> cases F.getLsbD j <;> simp [hj]

theorem act_lt (h : ai < 32) : (actM ai &&& F).toNat < 2 ^ (ai + 1) := by
  rw [BitVec.toNat_and]
  have := Nat.and_le_left (n := (actM ai).toNat) (m := F.toNat)
  have e : (actM ai).toNat = 2 ^ (ai + 1) - 1 := all_ones32 ai h
  have : 0 < 2 ^ (ai + 1) := Nat.two_pow_pos _
  omega

theorem act_le : (F &&& (0#32 - 2#32 <<< ai)).toNat ≤ F.toNat := by
  rw [BitVec.toNat_and]; exact Nat.and_le_left

theorem act_hi (h : ai < 32) {j : Nat} (hj : ai < j) :
    (F &&& (0#32 - 2#32 <<< ai)).getLsbD j = F.getLsbD j := by
  rw [nact32 ai h, BitVec.getLsbD_and, BitVec.getLsbD_not, actM_bit h]
  by_cases h32 : j < 32
  · simp [h32, show ¬ j < ai + 1 by omega]
  · simp [BitVec.getLsbD_of_ge F j (by omega)]

theorem act_nz (h : ai < 32) (hn : (actM ai &&& F) ≠ 0#32 ∨ (F &&& (0#32 - 2#32 <<< ai)) ≠ 0#32) :
    F ≠ 0#32 := by
  rintro rfl
  simp at hn

end

/-- `GroupWf` of `x` with new links and masks. -/
theorem wf_upd {X Y : MallocngState} {x : GroupDesc} (hwf : GroupWf X x) {p n : BitVec 64}
    {a f : BitVec 32} (hng : Y.nextGroupId = X.nextGroupId) (hma : Y.metaAreas = X.metaAreas)
    (hna : Y.nextAllocId = X.nextAllocId)
    (hor : (a ||| f) = (x.availMask ||| x.freedMask)) (hand : a &&& f = 0#32)
    (ha : a.toNat < 2 ^ (x.activeIdx + 1)) (hf : f.toNat < 2 ^ (x.lastIdx + 1))
    (hfb : ∀ j, x.activeIdx < j → j ≤ x.lastIdx → f.getLsbD j = true)
    (hnz : a ≠ 0#32 ∨ f ≠ 0#32 → x.availMask ≠ 0#32 ∨ x.freedMask ≠ 0#32)
    (hback : ∀ g2 ∈ Y.groups, ∃ z ∈ X.groups, z.groupId = g2.groupId ∧ z.sc = g2.sc ∧
      z.activeIdx = g2.activeIdx ∧ z.lastIdx = g2.lastIdx)
    (hfwd : ∀ cg ∈ X.groups, cg.mapPages = 0 → ∃ cg' ∈ Y.groups, cg'.groupId = cg.groupId ∧
      cg'.sc = cg.sc ∧ cg'.mapPages = cg.mapPages ∧ cg'.parentSlot = cg.parentSlot ∧
      cg'.nestingDepth = cg.nestingDepth ∧ cg'.groupAddr = cg.groupAddr ∧
      cg'.nestedBytes = cg.nestedBytes) :
    GroupWf Y { x with prevMeta := p, nextMeta := n, availMask := a, freedMask := f } := by
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19,
    d20, d21, d22, d23, d24⟩ := hwf
  have hwf : GroupWf X x := ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16,
    d17, d18, d19, d20, d21, d22, d23, d24⟩
  refine ⟨by rw [hng]; exact d1, d2, by rw [hma]; exact d3, d4, d5, d6, d7, d8, d9, d10, d11, d12,
    d13, fun h1 h2 => d14 h1 (hnz h2), d15, d16, d17, hand, ha,
    Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (n := 2) (by omega)
      (show x.activeIdx + 1 ≤ x.lastIdx + 1 by omega)), hf, hfb, ?_, ?_⟩
  · intro h1 h2 g2 hg2 h3 h4
    obtain ⟨z, hz, e1, e2, e3, e4⟩ := hback g2 hg2
    rw [← e1]
    exact d23 h1 h2 z hz (by rw [e2]; exact h3) (by rw [e3, e4]; exact h4)
  · intro j hj
    show SC Y { x with prevMeta := p, nextMeta := n, availMask := a, freedMask := f } j
      (((a ||| f).getLsbD j) || decide (x.activeIdx < j)) (x.slots[j]'hj)
    rw [hor]
    have hs := sc_of hwf j hj
    unfold SC at hs ⊢
    split at hs
    · exact hs
    · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hs
      exact ⟨a1, by rw [hna]; exact a2, a3, a4, a5, a6⟩
    · obtain ⟨a1, a2, a3, a4, cg, hcg, c1, c2, c3, c4, c5, c6, c7⟩ := hs
      obtain ⟨cg', hcg', e1, e2, e3, e4, e5, e6, e7⟩ := hfwd cg hcg c3
      exact ⟨a1, a2, a3, a4, cg', hcg', by rw [e1]; exact c1, by rw [e2]; exact c2,
        by rw [e3]; exact c3, by rw [e4]; exact c4, by rw [e5]; exact c5, by rw [e6]; exact c6,
        by rw [e7]; exact c7⟩

theorem fixC_eq (Pv N : BitVec 64) (hd : Bool) (x : GroupDesc) :
    fixC Pv N hd x = { x with prevMeta := (fixC Pv N hd x).prevMeta, nextMeta := (fixC Pv N hd x).nextMeta, availMask := (fixC Pv N hd x).availMask, freedMask := (fixC Pv N hd x).freedMask } := rfl

/-- `GroupWf` of a survivor after `fixC`; the activated group had `avail = 0`. -/
theorem wf_fixC {X Y : MallocngState} {x : GroupDesc} (hwf : GroupWf X x) (Pv N : BitVec 64)
    (hd : Bool) (hng : Y.nextGroupId = X.nextGroupId) (hma : Y.metaAreas = X.metaAreas)
    (hna : Y.nextAllocId = X.nextAllocId)
    (h0 : hd = true → x.metaAddr = N → x.availMask = 0#32)
    (hback : ∀ g2 ∈ Y.groups, ∃ z ∈ X.groups, z.groupId = g2.groupId ∧ z.sc = g2.sc ∧
      z.activeIdx = g2.activeIdx ∧ z.lastIdx = g2.lastIdx)
    (hfwd : ∀ cg ∈ X.groups, cg.mapPages = 0 → ∃ cg' ∈ Y.groups, cg'.groupId = cg.groupId ∧
      cg'.sc = cg.sc ∧ cg'.mapPages = cg.mapPages ∧ cg'.parentSlot = cg.parentSlot ∧
      cg'.nestingDepth = cg.nestingDepth ∧ cg'.groupAddr = cg.groupAddr ∧
      cg'.nestedBytes = cg.nestedBytes) :
    GroupWf Y (fixC Pv N hd x) := by
  rw [fixC_eq]
  have hli : x.lastIdx < 32 := hwf.2.2.2.2.2.1
  have hai : x.activeIdx ≤ x.lastIdx := hwf.2.2.2.2.2.2.1
  have hand0 := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have ha0 := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hf0 := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hfb0 := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  by_cases hc : hd = true ∧ x.metaAddr = N
  · have hav := h0 hc.1 hc.2
    have ea : (fixC Pv N hd x).availMask = actM x.activeIdx &&& x.freedMask := if_pos hc
    have ef : (fixC Pv N hd x).freedMask = x.freedMask &&& (0#32 - 2#32 <<< x.activeIdx) := if_pos hc
    rw [ea, ef]
    refine wf_upd hwf hng hma hna ?_ (act_and (by omega)) (act_lt (by omega))
      (Nat.lt_of_le_of_lt act_le hf0) (fun j h1 h2 => by rw [act_hi (by omega) h1]; exact hfb0 j h1 h2)
      (fun h => Or.inr (act_nz (by omega) h)) hback hfwd
    rw [act_or (by omega), hav, BitVec.zero_or]
  · have ea : (fixC Pv N hd x).availMask = x.availMask := if_neg hc
    have ef : (fixC Pv N hd x).freedMask = x.freedMask := if_neg hc
    rw [ea, ef]
    exact wf_upd hwf hng hma hna rfl hand0 ha0 hf0 hfb0 id hback hfwd

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R37
/-!
# q812 `nontrivial_free` (Brief S): the model for `next ∉ {0, m}`

`CI X i y ri`: group `y` (position `i`) is entry `ri` of its ring, which has another member.
`stC X i M y ri`: `y` erased, the survivors relinked/activated by `fixC`, `y` erased from its
ring, `M` pushed on the free-meta ring. Basic facts: membership, ids, metas, `fmeta`.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

section
variable {X : MallocngState} {i : Nat} {y : GroupDesc} {ri : Nat} {M : BitVec 64}

theorem CI.R_eq (C : CI X i y ri) : cR X y = X.activeRings[y.sc]'C.hsc := by
  simp [cR, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem C.hsc]

theorem CI.ring (C : CI X i y ri) : RingOk X y.sc (cR X y) := by
  rw [C.R_eq]; exact si_ring C.hsi y.sc C.hsc

theorem CI.yl (C : CI X i y ri) : y ∈ X.groups := List.mem_of_getElem? C.hy

/-- Groups of the ring by entry. -/
theorem CI.grp (C : CI X i y ri) {gid : Nat} (h : gid ∈ cR X y) :
    ∃ g ∈ X.groups, g.groupId = gid ∧ g.sc = y.sc := C.ring.2.1 gid h

theorem CI.A_get (C : CI X i y ri) {k : Nat} (hk : k < (cR X y).length) {g : GroupDesc}
    (hg : g ∈ X.groups) (e : g.groupId = (cR X y)[k]) :
    (cA X y)[k]'(by rw [C.A_len]; exact hk) = g.metaAddr := by
  simp only [cA, List.getElem_map]
  rw [← e]; exact fmeta_mem (si_ids C.hsi) hg

theorem CI.A_nodup (C : CI X i y ri) : (cA X y).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_map]
  refine C.ring.1.imp_of_mem (fun {a b} ha hb hne e => hne ?_)
  obtain ⟨g, hg, e1, -⟩ := C.grp ha
  obtain ⟨g', hg', e1', -⟩ := C.grp hb
  rw [← e1, ← e1', fmeta_mem (si_ids C.hsi) hg, fmeta_mem (si_ids C.hsi) hg'] at e
  rw [← e1, ← e1', nodup_map_inj (si_metas' C.hsi) hg hg' e]

theorem mem_stC {g : GroupDesc} (C : CI X i y ri) :
    g ∈ (stC X i M y ri).groups ↔ ∃ z ∈ X.groups, z ≠ y ∧ fixC (cPv X y ri) (cN X y ri) (decide (ri = 0)) z = g := by
  have hmem := fun {g : GroupDesc} => mem_erase_iff' GroupDesc.metaAddr C.hy (si_metas' C.hsi) (g := g)
  show g ∈ (X.groups.eraseIdx i).map _ ↔ _
  rw [List.mem_map]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, (hmem.1 hz).2, (hmem.1 hz).1, rfl⟩
  · rintro ⟨z, hz, hne, rfl⟩
    exact ⟨z, hmem.2 ⟨hne, hz⟩, rfl⟩

theorem stC_map {β : Type} (f : GroupDesc → β)
    (hf : ∀ x, f (fixC (cPv X y ri) (cN X y ri) (decide (ri = 0)) x) = f x) :
    (stC X i M y ri).groups.map f = (X.groups.eraseIdx i).map f := by
  show ((X.groups.eraseIdx i).map _).map f = _
  rw [List.map_map]
  exact List.map_congr_left (fun x _ => hf x)

theorem fmeta_stC (C : CI X i y ri) {gid : Nat} (hne : gid ≠ y.groupId) :
    fmeta (stC X i M y ri) gid = fmeta X gid := by
  unfold fmeta
  rw [show (stC X i M y ri).groups = (X.groups.eraseIdx i).map
      (fixC (cPv X y ri) (cN X y ri) (decide (ri = 0))) from rfl, List.find?_map]
  have : ((fun x : GroupDesc => x.groupId == gid) ∘ fixC (cPv X y ri) (cN X y ri) (decide (ri = 0))) =
      (fun x => x.groupId == gid) := rfl
  rw [this]
  have hp : (y.groupId == gid) = false := by
    rw [beq_eq_false_iff_ne]; exact fun h => hne h.symm
  rw [find_erase (p := fun x => x.groupId == gid) C.hy hp]
  cases X.groups.find? (fun x => x.groupId == gid) <;> rfl

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R38
/-!
# q812 `nontrivial_free` (Brief S): the ring of the freed group after the unlink

`CI.ringSelf`: `RingOk` of `stC` for ring `y.sc` with `y`'s entry erased: the survivors keep their
links except the neighbours (`ringNext_erase`/`ringPrev_erase` match `fixC`), and the non-heads
keep `avail = 0`, `freed ≠ 0` (the activated group is the new head).
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

theorem map_eraseIdx' {α β : Type} (f : α → β) (l : List α) (i : Nat) :
    (l.eraseIdx i).map f = (l.map f).eraseIdx i := by
  rw [List.eraseIdx_eq_take_drop_succ, List.eraseIdx_eq_take_drop_succ, List.map_append,
    List.map_take, List.map_drop]

theorem eidx_get {α : Type} {l : List α} {i j : Nat} (hi : i < l.length)
    (hj : j < (l.eraseIdx i).length) :
    (l.eraseIdx i)[j] = l[if j < i then j else j + 1]'(by
      rw [List.length_eraseIdx, if_pos hi] at hj; split <;> omega) := by
  rw [List.getElem_eraseIdx]
  by_cases h : j < i <;> simp [h]

theorem eidx_get' {α : Type} {l : List α} {i j : Nat} (hi : i < l.length)
    (hj : j < (l.eraseIdx i).length) :
    ∃ o, ∃ ho : o < l.length, (l.eraseIdx i)[j] = l[o] ∧ o = if j < i then j else j + 1 :=
  ⟨_, _, eidx_get hi hj, rfl⟩

theorem ringNext_get {A : List (BitVec 64)} (hn : 0 < A.length) (k : Nat) :
    ringNext A k = A[(k + 1) % A.length]'(Nat.mod_lt _ hn) := by
  unfold ringNext
  rw [isEmpty_ne hn]
  simp only [Bool.false_eq_true, if_false]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (Nat.mod_lt _ hn)]

theorem ringPrev_get {A : List (BitVec 64)} (hn : 0 < A.length) (k : Nat) :
    ringPrev A k = A[(k + A.length - 1) % A.length]'(Nat.mod_lt _ hn) := by
  unfold ringPrev
  rw [isEmpty_ne hn]
  simp only [Bool.false_eq_true, if_false]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (Nat.mod_lt _ hn)]

section
variable {X : MallocngState} {i : Nat} {y : GroupDesc} {ri : Nat} {M : BitVec 64}

/-- A group's meta is ring entry `p` iff the group is entry `p`. -/
theorem CI.meta_iff (C : CI X i y ri) {z : GroupDesc} (hz : z ∈ X.groups) {o : Nat}
    (ho : o < (cR X y).length) (e : z.groupId = (cR X y)[o]) {p : Nat} (hp : p < (cR X y).length) :
    z.metaAddr = (cA X y)[p]'(by rw [C.A_len]; exact hp) ↔ o = p := by
  rw [← C.A_get ho hz e]
  constructor
  · intro h; exact nodup_idx C.A_nodup _ _ h
  · rintro rfl; rfl

theorem CI.entry_ne (C : CI X i y ri) {o : Nat} (ho : o < (cR X y).length) (hne : o ≠ ri) :
    (cR X y)[o] ≠ y.groupId := by
  rw [← C.hR]; intro h; exact hne (nodup_idx C.ring.1 ho C.hri h)

theorem CI.fm_erase (C : CI X i y ri) :
    ((cR X y).eraseIdx ri).map (fmeta (stC X i M y ri)) = (cA X y).eraseIdx ri := by
  rw [List.map_congr_left (g := fmeta X) (fun gid hgid => ?_)]
  · exact map_eraseIdx' _ _ _
  · obtain ⟨o, ho, hne, rfl⟩ := List.mem_eraseIdx_iff_getElem.1 hgid
    exact fmeta_stC C (C.entry_ne ho hne)

theorem CI.ringSelf (C : CI X i y ri) :
    RingOk (stC X i M y ri) y.sc ((cR X y).eraseIdx ri) := by
  have hn := C.h2
  have hri := C.hri
  have hl : ((cR X y).eraseIdx ri).length = (cR X y).length - 1 := by
    rw [List.length_eraseIdx, if_pos hri]
  have hA0 : 0 < (cA X y).length := by rw [C.A_len]; omega
  refine ⟨C.ring.1.eraseIdx ri, fun gid hgid => ?_, fun gid hgid g hg hgg => ?_, fun j hj g hg hgj => ?_⟩
  · obtain ⟨o, ho, hne, rfl⟩ := List.mem_eraseIdx_iff_getElem.1 hgid
    obtain ⟨z, hz, e1, e2⟩ := C.grp (List.getElem_mem ho)
    refine ⟨fixC (cPv X y ri) (cN X y ri) (decide (ri = 0)) z, (mem_stC C).2 ⟨z, hz, ?_, rfl⟩, e1, e2⟩
    rintro rfl
    exact C.entry_ne ho hne e1.symm
  · obtain ⟨z, hz, hzy, rfl⟩ := (mem_stC C).1 hg
    obtain ⟨j, hj, hjg⟩ := List.getElem_of_mem hgid
    rw [List.getElem_drop] at hjg
    have hj' : 1 + j < ((cR X y).eraseIdx ri).length := by
      have := List.length_drop (l := (cR X y).eraseIdx ri) (i := 1); omega
    obtain ⟨o, ho, eo, hO⟩ := eidx_get' hri hj'
    rw [eo] at hjg
    have ho1 : 1 ≤ o := by rw [hO]; split <;> omega
    have hzg : z.groupId = (cR X y)[o] := hgg.trans hjg.symm
    have hin : gid ∈ (cR X y).drop 1 := by
      rw [← hjg]
      have : (cR X y)[o] = ((cR X y).drop 1)[o - 1]'(by rw [List.length_drop]; omega) := by
        rw [List.getElem_drop]; congr 1; omega
      rw [this]; exact List.getElem_mem _
    obtain ⟨a0, f0⟩ := C.ring.2.2.1 gid hin z hz (by rw [hzg, hjg])
    show (if decide (ri = 0) = true ∧ z.metaAddr = cN X y ri then _ else z.availMask) = 0#32 ∧
      (if decide (ri = 0) = true ∧ z.metaAddr = cN X y ri then _ else z.freedMask) ≠ 0#32
    have hc : ¬ (decide (ri = 0) = true ∧ z.metaAddr = cN X y ri) := by
      rintro ⟨h1, h2⟩
      have h0 : ri = 0 := of_decide_eq_true h1
      rw [show cN X y ri = ringNext (cA X y) ri from rfl, ringNext_get hA0] at h2
      simp only [C.A_len] at h2
      have := (C.meta_iff hz ho hzg (Nat.mod_lt _ (by omega))).1 h2
      rw [h0, Nat.mod_eq_of_lt (by omega)] at this
      rw [h0] at hO
      have : ¬ (1 + j < 0) := by omega
      simp only [this, if_false] at hO
      omega
    rw [if_neg hc, if_neg hc]
    exact ⟨a0, f0⟩
  · obtain ⟨z, hz, hzy, rfl⟩ := (mem_stC C).1 hg
    have hj' : j < (cR X y).length - 1 := hl ▸ hj
    rw [C.fm_erase, ringPrev_erase (by rw [C.A_len]; omega) (by rw [C.A_len]; exact hri)
      (by rw [C.A_len]; exact hj'),
      ringNext_erase (by rw [C.A_len]; omega) (by rw [C.A_len]; exact hri) (by rw [C.A_len]; exact hj')]
    obtain ⟨o, ho, eo, hO⟩ := eidx_get' hri hj
    rw [eo] at hgj
    simp only [C.A_len]
    rw [← hO]
    have hzg : z.groupId = (cR X y)[o] := hgj
    obtain ⟨l1, l2⟩ := C.ring.2.2.2 o ho z hz hzg
    have hN : cN X y ri = (cA X y)[(ri + 1) % (cR X y).length]'(by rw [C.A_len]; exact Nat.mod_lt _ (by omega)) := by
      show ringNext (cA X y) ri = _
      rw [ringNext_get hA0]; simp only [C.A_len]
    have hP : cPv X y ri = (cA X y)[(ri + (cR X y).length - 1) % (cR X y).length]'(by
        rw [C.A_len]; exact Nat.mod_lt _ (by omega)) := by
      show ringPrev (cA X y) ri = _
      rw [ringPrev_get hA0]; simp only [C.A_len]
    constructor
    · show (if z.metaAddr = cN X y ri then cPv X y ri else z.prevMeta) = _
      by_cases h : o = (ri + 1) % (cR X y).length
      · rw [if_pos h, if_pos (by rw [hN]; exact (C.meta_iff hz ho hzg (Nat.mod_lt _ (by omega))).2 h)]
      · rw [if_neg h, if_neg (by rw [hN]; exact fun e => h ((C.meta_iff hz ho hzg (Nat.mod_lt _ (by omega))).1 e))]
        exact l1
    · show (if z.metaAddr = cPv X y ri then cN X y ri else z.nextMeta) = _
      by_cases h : o = (ri + (cR X y).length - 1) % (cR X y).length
      · rw [if_pos h, if_pos (by rw [hP]; exact (C.meta_iff hz ho hzg (Nat.mod_lt _ (by omega))).2 h)]
      · rw [if_neg h, if_neg (by rw [hP]; exact fun e => h ((C.meta_iff hz ho hzg (Nat.mod_lt _ (by omega))).1 e))]
        exact l2

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R39
/-!
# q812 `nontrivial_free` (Brief S): the other rings after the unlink

`CI.np`: a group whose meta is `cN` or `cPv` is on `y`'s ring. `fixC_id`: `fixC` leaves the
others alone. `CI.ringOther`: `RingOk` of `stC` for every other ring.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

theorem fixC_id {Pv N : BitVec 64} {hd : Bool} {z : GroupDesc} (hN : z.metaAddr ≠ N) (hP : z.metaAddr ≠ Pv) :
    fixC Pv N hd z = z := by
  unfold fixC
  rw [if_neg hN, if_neg hP, if_neg (fun h => hN h.2), if_neg (fun h => hN h.2)]

section
variable {X : MallocngState} {i : Nat} {y : GroupDesc} {ri : Nat} {M : BitVec 64}

theorem CI.np (C : CI X i y ri) {z : GroupDesc} (hz : z ∈ X.groups)
    (h : z.metaAddr = cN X y ri ∨ z.metaAddr = cPv X y ri) : z.groupId ∈ cR X y ∧ z.sc = y.sc := by
  have hn := C.h2
  have hA0 : 0 < (cA X y).length := by rw [C.A_len]; omega
  have key : ∀ p (hp : p < (cR X y).length), z.metaAddr = (cA X y)[p]'(by rw [C.A_len]; exact hp) →
      z.groupId ∈ cR X y ∧ z.sc = y.sc := by
    intro p hp e
    obtain ⟨g, hg, e1, e2⟩ := C.grp (List.getElem_mem hp)
    rw [C.A_get hp hg e1] at e
    have := nodup_map_inj (si_metas' C.hsi) hz hg e
    subst this
    exact ⟨e1 ▸ List.getElem_mem hp, e2⟩
  rcases h with h | h
  · rw [show cN X y ri = ringNext (cA X y) ri from rfl, ringNext_get hA0] at h
    simp only [C.A_len] at h
    exact key _ (Nat.mod_lt _ (by omega)) h
  · rw [show cPv X y ri = ringPrev (cA X y) ri from rfl, ringPrev_get hA0] at h
    simp only [C.A_len] at h
    exact key _ (Nat.mod_lt _ (by omega)) h

/-- `fixC` leaves groups off `y`'s ring alone. -/
theorem CI.fix_off (C : CI X i y ri) {z : GroupDesc} (hz : z ∈ X.groups)
    (h : z.groupId ∉ cR X y ∨ z.sc ≠ y.sc) :
    fixC (cPv X y ri) (cN X y ri) (decide (ri = 0)) z = z := by
  refine fixC_id (fun e => ?_) (fun e => ?_)
  · have := C.np hz (Or.inl e)
    rcases h with h | h
    · exact h this.1
    · exact h this.2
  · have := C.np hz (Or.inr e)
    rcases h with h | h
    · exact h this.1
    · exact h this.2

theorem CI.ring_ne (C : CI X i y ri) {sc : Nat} (hsc : sc < X.activeRings.length) (hne : sc ≠ y.sc) :
    (stC X i M y ri).activeRings[sc]'(by rw [C.stC_len]; exact hsc) = X.activeRings[sc]'hsc :=
  List.getElem_set_ne (Ne.symm hne) _

theorem CI.ring_eq (C : CI X i y ri) :
    (stC X i M y ri).activeRings[y.sc]'(by rw [C.stC_len]; exact C.hsc) = (cR X y).eraseIdx ri :=
  List.getElem_set_self _

/-- Groups on another ring. -/
theorem CI.ringOther (C : CI X i y ri) {sc : Nat} (hsc : sc < X.activeRings.length) (hne : sc ≠ y.sc) :
    RingOk (stC X i M y ri) sc (X.activeRings[sc]'hsc) := by
  obtain ⟨r1, r2, r3, r4⟩ := si_ring C.hsi sc hsc
  have hids := si_ids C.hsi
  have hsc' : ∀ {z : GroupDesc}, z ∈ X.groups → z.groupId ∈ X.activeRings[sc]'hsc → z.sc = sc := by
    intro z hz hgid
    obtain ⟨g, hg, e1, e2⟩ := r2 _ hgid
    rw [nodup_map_inj hids hz hg e1.symm]; exact e2
  have hzy : ∀ {z : GroupDesc}, z ∈ X.groups → z.groupId ∈ X.activeRings[sc]'hsc → z ≠ y := by
    rintro z hz hgid rfl
    exact hne (hsc' hz hgid).symm
  refine ⟨r1, fun gid hgid => ?_, fun gid hgid g hg hgg => ?_, fun j hj g hg hgj => ?_⟩
  · obtain ⟨g, hg, e1, e2⟩ := r2 gid hgid
    have hgy := hzy hg (e1 ▸ hgid)
    refine ⟨g, (mem_stC C).2 ⟨g, hg, hgy, C.fix_off hg (Or.inr (by rw [e2]; exact hne))⟩, e1, e2⟩
  · obtain ⟨z, hz, -, rfl⟩ := (mem_stC C).1 hg
    have hin : z.groupId ∈ X.activeRings[sc]'hsc := by
      rw [show z.groupId = gid from hgg]; exact List.mem_of_mem_drop hgid
    rw [C.fix_off hz (Or.inr (by rw [hsc' hz hin]; exact hne))]
    exact r3 gid hgid z hz hgg
  · obtain ⟨z, hz, -, rfl⟩ := (mem_stC C).1 hg
    have hin : z.groupId ∈ X.activeRings[sc]'hsc := by
      rw [show z.groupId = _ from hgj]; exact List.getElem_mem hj
    rw [C.fix_off hz (Or.inr (by rw [hsc' hz hin]; exact hne))]
    have hmap : (X.activeRings[sc]'hsc).map (fmeta (stC X i M y ri)) =
        (X.activeRings[sc]'hsc).map (fmeta X) := by
      refine List.map_congr_left (fun gid hgid => fmeta_stC C (fun e => ?_))
      obtain ⟨g, hg, e1, e2⟩ := r2 gid hgid
      have : g = y := nodup_map_inj hids hg C.yl (e1.trans e)
      rw [this] at e2
      exact hne e2.symm
    rw [hmap]
    exact r4 j hj z hz hgj

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R40
/-!
# q812 `nontrivial_free` (Brief S): `StateInv` of the model for `next ∉ {0, m}`

`siC`: `StateInv (stC X i M y ri)` for `CI X i y ri` with `M = y.metaAddr`.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

section
variable {X : MallocngState} {i : Nat} {y : GroupDesc} {ri : Nat} {M : BitVec 64}

/-- The activated group (the new head, entry 1 when `y` heads its ring) had `avail = 0`. -/
theorem CI.h0 (C : CI X i y ri) {z : GroupDesc} (hz : z ∈ X.groups) :
    decide (ri = 0) = true → z.metaAddr = cN X y ri → z.availMask = 0#32 := by
  intro h1 e
  have h0 : ri = 0 := of_decide_eq_true h1
  have hn := C.h2
  have hA0 : 0 < (cA X y).length := by rw [C.A_len]; omega
  rw [show cN X y ri = ringNext (cA X y) ri from rfl, ringNext_get hA0] at e
  simp only [C.A_len, h0, Nat.zero_add, Nat.mod_eq_of_lt (show 1 < (cR X y).length by omega)] at e
  obtain ⟨g, hg, e1, e2⟩ := C.grp (List.getElem_mem (show 1 < (cR X y).length by omega))
  rw [C.A_get (show 1 < (cR X y).length by omega) hg e1] at e
  have := nodup_map_inj (si_metas' C.hsi) hz hg e
  subst this
  have hin : z.groupId ∈ (cR X y).drop 1 := by
    rw [e1]
    have : (cR X y)[1]'(by omega) = ((cR X y).drop 1)[0]'(by rw [List.length_drop]; omega) := by
      rw [List.getElem_drop]
    rw [this]; exact List.getElem_mem _
  exact (C.ring.2.2.1 _ hin z hz rfl).1

theorem CI.si (C : CI X i y ri) (hym : 0 < y.mapPages) (hM : y.metaAddr = M) : StateInv (stC X i M y ri) := by
  have hn := si_metas' C.hsi
  have hids := si_ids C.hsi
  have hy := C.hy
  have hyl := C.yl
  have hwy := si_wf C.hsi y hyl
  have hsi' := C.hsi
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20, c21, c22, c23, c24, c25, c26, c27, c28⟩ := hsi'
  have hmeta : (stC X i M y ri).groups.map GroupDesc.metaAddr = (X.groups.eraseIdx i).map GroupDesc.metaAddr :=
    stC_map _ (fun _ => rfl)
  have hgid : (stC X i M y ri).groups.map GroupDesc.groupId = (X.groups.eraseIdx i).map GroupDesc.groupId :=
    stC_map _ (fun _ => rfl)
  have hfix : ∀ {cg : GroupDesc}, cg ∈ X.groups → cg ≠ y →
      fixC (cPv X y ri) (cN X y ri) (decide (ri = 0)) cg ∈ (stC X i M y ri).groups :=
    fun hcg hne => (mem_stC C).2 ⟨_, hcg, hne, rfl⟩
  refine ⟨c1, c2, c3, c4, c5, by rw [C.stC_len]; exact c6, fun h0 => ?_, c8, c9, c10, c11, c12, c13,
    c14, c15, c16, c17, c18, ?_, ?_, by rw [hgid]; exact map_erase_nodup _ hy hids,
    by rw [hmeta]; exact map_erase_nodup _ hy hn, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := (c7 h0).2.2.2.2.2.1
    rw [this] at hyl; cases hyl
  · show (X.freeMetaRing ++ [M]).Nodup
    refine List.nodup_append.2 ⟨c19, List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
    intro a ha b hb hab
    rw [List.mem_singleton] at hb
    subst hb; subst hab
    exact c23 _ ha (hM ▸ List.mem_map_of_mem hyl)
  · intro m hm
    rcases List.mem_append.1 hm with h | h
    · exact c20 m h
    · rw [List.mem_singleton] at h
      subst h
      rw [← hM]
      exact ⟨hwy.2.1, hwy.2.2.1⟩
  · intro m hm
    rw [hmeta]
    rcases List.mem_append.1 hm with h | h
    · intro h'
      exact c23 m h ((List.Sublist.map _ (List.eraseIdx_sublist _ _)).subset h')
    · rw [List.mem_singleton] at h
      subst h
      rw [← hM]
      exact not_mem_erase_map _ hy hn
  · intro g hg
    obtain ⟨z, hz, hzy, rfl⟩ := (mem_stC C).1 hg
    refine wf_fixC (si_wf C.hsi z hz) _ _ _ rfl rfl rfl (C.h0 hz) (fun g2 hg2 => ?_) (fun cg hcg hmp => ?_)
    · obtain ⟨z2, hz2, -, rfl⟩ := (mem_stC C).1 hg2
      exact ⟨z2, hz2, rfl, rfl, rfl, rfl⟩
    · refine ⟨_, hfix hcg ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rintro rfl
      omega
  · intro g hg pid pidx hp
    obtain ⟨z, hz, hzy, rfl⟩ := (mem_stC C).1 hg
    obtain ⟨pg, hpg, h1, h2, preq, off, h3⟩ := c25 z hz pid pidx hp
    refine ⟨_, hfix hpg ?_, h1, h2, preq, off, h3⟩
    rintro rfl
    exact C.hns pidx h2 _ _ _ h3
  · intro sc hsc
    have hsc' : sc < X.activeRings.length := by rw [← C.stC_len (M := M)]; exact hsc
    show RingOk (stC X i M y ri) sc ((stC X i M y ri).activeRings[sc]'hsc)
    by_cases e : sc = y.sc
    · subst e
      rw [C.ring_eq]
      exact C.ringSelf
    · rw [C.ring_ne hsc' e]
      exact C.ringOther hsc' e
  · refine ⟨?_, fun g hg h => ?_⟩
    · have e : (stC X i M y ri).groups.flatMap userAllocIds = (X.groups.eraseIdx i).flatMap userAllocIds := by
        show ((X.groups.eraseIdx i).map _).flatMap userAllocIds = _
        rw [List.flatMap_map]
        rfl
      rw [e]
      exact List.Nodup.sublist (flatMap_erase_sub _ hy) c27.1
    · obtain ⟨z, hz, hzy, rfl⟩ := (mem_stC C).1 hg
      have hoff : z.sc ≥ 48 ∨ ∀ (hsc : z.sc < X.activeRings.length), z.groupId ∉ X.activeRings[z.sc]'hsc := by
        rcases h with h | h
        · exact Or.inl h
        · refine Or.inr (fun hsc hin => ?_)
          have hsc2 : z.sc < (stC X i M y ri).activeRings.length := by rw [C.stC_len]; exact hsc
          have hh : z.groupId ∉ (stC X i M y ri).activeRings[z.sc]'hsc2 := h hsc2
          by_cases e : z.sc = y.sc
          · have e2 : (stC X i M y ri).activeRings[z.sc]'hsc2 = (cR X y).eraseIdx ri := by
              have := C.ring_eq (M := M)
              simp only [e]; exact this
            rw [e2] at hh
            have hin' : z.groupId ∈ cR X y := by
              rw [C.R_eq]
              have : X.activeRings[z.sc]'hsc = X.activeRings[y.sc]'C.hsc := by simp only [e]
              rw [← this]; exact hin
            obtain ⟨o, ho, eo⟩ := List.getElem_of_mem hin'
            refine hh (List.mem_eraseIdx_iff_getElem.2 ⟨o, ho, fun h' => hzy ?_, eo⟩)
            subst h'
            exact nodup_map_inj hids hz C.yl (eo.symm.trans C.hR)
          · exact hh (by rw [C.ring_ne hsc e]; exact hin)
      have hnr : z.groupId ∉ cR X y ∨ z.sc ≠ y.sc := by
        rcases hoff with h1 | h1
        · exact Or.inr (fun e => by have := C.h48; omega)
        · refine Or.inl (fun hin => ?_)
          by_cases e : z.sc = y.sc
          · have hsc : z.sc < X.activeRings.length := by rw [e]; exact C.hsc
            apply h1 hsc
            have : X.activeRings[z.sc]'hsc = X.activeRings[y.sc]'C.hsc := by simp only [e]
            rw [this, ← C.R_eq]; exact hin
          · obtain ⟨g, hg, e1, e2⟩ := C.grp hin
            have := nodup_map_inj hids hz hg e1.symm
            subst this
            exact e e2
      rw [C.fix_off hz hnr]
      exact c27.2 z hz hoff
  · obtain ⟨e1, e2, e3, e4⟩ := c28
    refine ⟨e1, fun g hg => ?_, fun g hg => ?_, fun g hg => ?_⟩ <;>
    · obtain ⟨z, hz, -, rfl⟩ := (mem_stC C).1 hg
      first
        | exact e2 z hz
        | exact e3 z hz
        | exact e4 z hz

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R44
/-!
# q812 `nontrivial_free` (Brief S): `MRep` after stores to ring links, both masks and active heads

As `NtFree_E4` (`LW`, `mrepL`), with the `avail_mask` word too (`LW2`, `LkOnly2`, `mrepL2`): the
activation in `free_group`'s dequeue (`activate_group`) stores `avail_mask` and `freed_mask`.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

section
variable {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)}

theorem lw2_meta (hsi : StateInv st) {a : BitVec 64} (h : LW2 st a) : InMetaArea st a := by
  obtain ⟨x, hx, y, hy, rfl⟩ := h
  exact metaIn hsi hx (by omega)

theorem lw2_img (hsi : StateInv st) (hsep : MSep env st rs) {a : BitVec 64} (h : LW2 st a) :
    ¬ InImage a :=
  (hsep.1 a (Or.inr (Or.inl (lw2_meta hsi h)))).2.2.2

/-- Not a changed byte: neither in the image nor a link byte. -/
theorem notA2_img (hsi : StateInv st) (hsep : MSep env st rs) {a : BitVec 64} (h : InImage a)
    (hn : ¬ ActW a) : ¬ (LW2 st a ∨ ActW a) := fun h' =>
  h'.elim (fun hl => lw2_img hsi hsep hl h) hn

theorem notA2_reg (hsi : StateInv st) (hsep : MSep env st rs) {a : BitVec 64}
    (h : InMRegion st rs a) (hl : ¬ LW2 st a) : ¬ (LW2 st a ∨ ActW a) := fun h' =>
  h'.elim hl (fun ha => (hsep.1 a h).2.2.2 (act_img ha))

theorem lw2_other (hsi : StateInv st) {x : GroupDesc} (hx : x ∈ st.groups) {y : Nat} (hy : y < 40)
    (hy' : (16 ≤ y ∧ y < 24) ∨ 32 ≤ y) : ¬ LW2 st (x.metaAddr + BitVec.ofNat 64 y) := by
  rintro ⟨z, hz, y', hy'', he⟩
  obtain ⟨B, k, hB, hT, hk, hM⟩ := metaForm hsi hx
  obtain ⟨B', k', hB', hT', hk', hM'⟩ := metaForm hsi hz
  rw [hM, hM'] at he
  have e := (slot_eq hB hB' hT hT' hk hk' hy (by omega) he).1
  omega

theorem lw2_free (hsi : StateInv st) {x : BitVec 64} (hx : x ∈ st.freeMetaRing) {y : Nat}
    (hy : y < 16) : ¬ LW2 st (x + BitVec.ofNat 64 y) := by
  rintro ⟨z, hz, y', hy'', he⟩
  obtain ⟨B, k, hB, hT, hk, rfl⟩ := freeForm hsi hx
  obtain ⟨B', k', hB', hT', hk', hM⟩ := metaForm hsi hz
  rw [hM] at he
  have e := (slot_eq hB hB' hT hT' hk hk' (by omega) (by omega) he).2
  rw [← hM] at e
  have c23 : ∀ m ∈ st.freeMetaRing, m ∉ st.groups.map GroupDesc.metaAddr := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hsi
    exact h
  exact c23 _ hx (by rw [e]; exact List.mem_map_of_mem hz)

theorem lw2_hdr (hsi : StateInv st) {ma : MetaAreaDesc} (hma : ma ∈ st.metaAreas) {y : Nat}
    (hy : y < 24) : ¬ LW2 st (ma.base + BitVec.ofNat 64 y) := by
  rintro ⟨z, hz, y', hy'', he⟩
  obtain ⟨B, k, hB, hT, hk, hM⟩ := metaForm hsi hz
  have hc' := si_metaAreas hsi ma hma
  unfold PURE_USER_VA_LIMIT at hc'
  rw [hM, add_ofNat_add_q837l] at he
  have := pg_eq hc'.2.1 hB hc'.2.2.2.1 hT (by omega) (by omega) he
  omega

theorem lw2_fp (hsi : StateInv st) (hsep : MSep env st rs) {x : GroupDesc} (hx : x ∈ st.groups)
    {a : BitVec 64} (hfp : InFp x a) : ¬ (LW2 st a ∨ ActW a) := by
  have htop := fp_top hsi _ x hx (Nat.lt_succ_self _) hfp
  refine notA2_reg hsi hsep (Or.inl htop) (fun h => ?_)
  have h3 := hsep.2.2.1 _ htop
  rcases hsep.2.2.2.2.2.1 _ (lw2_meta hsi h) with h' | h'
  · exact h3.1 h'
  · exact h3.2 h'

theorem lw2_fpY (hsi : StateInv st) (hsep : MSep env st rs) {x : GroupDesc} (hx : x ∈ st.groups)
    {y : Nat} (hy : y < fpLen x) : ¬ (LW2 st (x.groupAddr + BitVec.ofNat 64 y) ∨
      ActW (x.groupAddr + BitVec.ofNat 64 y)) := by
  have Fx := gfacts (si_wf hsi x hx)
  refine lw2_fp hsi hsep hx ?_
  have := Fx.bound
  unfold InFp InRange; rw [toNat_add_ofNat_q837l _ _ (by omega)]; omega

/-- `MRep` after stores to ring links, `freed_mask` words and active heads. -/
theorem mrepL2 {X : MallocngState} (hsi : StateInv X) (hsep : MSep env X rs)
    (hma : X.metaAreas = st.metaAreas) (hfr : X.freeMetaRing = st.freeMetaRing)
    (hgeo : ∀ x ∈ st.groups, ∃ x' ∈ X.groups, x'.metaAddr = x.metaAddr ∧
      x'.groupAddr = x.groupAddr ∧ fpLen x' = fpLen x)
    (hF : ∀ x ∈ st.groups, GFacts x) {f : GroupDesc → GroupDesc}
    {ar : List (List Nat)}
    (hf : ∀ x ∈ st.groups, f x = LkOnly2 f x)
    {s1 s2 : State} (h1 : MRep s1 st)
    (W : Q772.Wrote (fun a => LW2 X a ∨ ActW a) s1.mem s2.mem)
    (hv : ∀ x ∈ st.groups, U64At s2.mem x.metaAddr (f x).prevMeta ∧
      U64At s2.mem (x.metaAddr + 8#64) (f x).nextMeta ∧
      U32At s2.mem (x.metaAddr + 24#64) (f x).availMask ∧
      U32At s2.mem (x.metaAddr + 28#64) (f x).freedMask)
    (hact : ∀ sc, sc < 48 →
      U64At s2.mem (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * sc)) (activeHeadMeta (stM st f ar) sc))
    (hb : s2.os.brk = s1.os.brk) (hbs : s2.os.brkStart = s1.os.brkStart) :
    MRep s2 (stM st f ar) := by
  have hp : PV s1.mem s2.mem := fun a => ⟨W.perm a, W.vm a⟩
  obtain ⟨hctx, hmas, hfree, hgroups, hav, hb1, hb2⟩ := h1
  have hC : ∀ o, (o < 0x50 ∨ (0x1d0 ≤ o ∧ o < 0x3a0)) →
      s2.mem.read8 (mallocCtxAddr + BitVec.ofNat 64 o) = s1.mem.read8 (mallocCtxAddr + BitVec.ofNat 64 o) :=
    fun o ho => W.rd _ (notA2_img hsi hsep (heapStatic_image (ctx_hs o (by omega))) (ctx_notAct o ho))
  refine ⟨?_, fun ma hma' => ?_, fun i hi => ?_, fun y hy => ?_, fun i hi => by rw [(hp _).1]; exact hav i hi,
    by rw [hb]; exact hb1, by rw [hbs]; exact hb2⟩
  · dsimp only [CtxRep] at hctx ⊢
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
      c20⟩ := hctx
    have L8 : ∀ i, i < (leBytes64 0#64).length → i < 8 := fun i hi => by
      rw [len_leBytes64_q837l] at hi; exact hi
    refine ⟨bytesAt_off0 hp _ hC (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) c1,
      bytesAt_off hp _ hC 0x08 (fun i hi => by rw [len_leBytes32_q837l] at hi; omega) c2,
      bytesAt_off hp _ hC 0x0c (fun i hi => by rw [len_leBytes32_q837l] at hi; omega) c3,
      bytesAt_off hp _ hC 0x10 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) c4,
      bytesAt_off hp _ hC 0x18 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) c5,
      bytesAt_off hp _ hC 0x20 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) c6,
      bytesAt_off hp _ hC 0x28 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) c7,
      bytesAt_off hp _ hC 0x30 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) c8,
      bytesAt_off hp _ hC 0x38 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) c9,
      bytesAt_off hp _ hC 0x40 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) c10,
      bytesAt_off hp _ hC 0x48 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) c11,
      hact,
      fun sc hsc => bytesAt_off hp _ hC _ (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) (c13 sc hsc),
      fun i hi => bytesAt_off hp _ hC _ (fun j hj => by simp at hj; omega) (c14 i hi),
      fun i hi => bytesAt_off hp _ hC _ (fun j hj => by simp at hj; omega) (c15 i hi),
      bytesAt_off hp _ hC 0x390 (fun j hj => by simp at hj; omega) c16,
      bytesAt_off hp _ hC 0x391 (fun j hj => by simp at hj; omega) c17,
      bytesAt_off hp _ hC 0x398 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) c18,
      bytesAt_off0 hp mallocLockAddr (Q := fun i => i < 4)
        (fun i hi => W.rd _ (notA2_img hsi hsep (heapStatic_image (lock_hs i hi)) (lock_notAct i hi)))
        (fun i hi => by rw [len_leBytes32_q837l] at hi; exact hi) c19,
      bytesAt_off0 hp mallocReplacedAddr (Q := fun i => i < 4)
        (fun i hi => W.rd _ (notA2_img hsi hsep (heapStatic_image (repl_hs i hi)) (repl_notAct i hi)))
        (fun i hi => by rw [len_leBytes32_q837l] at hi; exact hi) c20⟩
  · obtain ⟨m1, m2, m3, m4⟩ := hmas ma hma'
    have hma2 : ma ∈ X.metaAreas := by rw [hma]; exact hma'
    have hQ : ∀ y, y < 24 →
        s2.mem.read8 (ma.base + BitVec.ofNat 64 y) = s1.mem.read8 (ma.base + BitVec.ofNat 64 y) :=
      fun y hy => W.rd _ (notA2_reg hsi hsep (Or.inr (Or.inl (inMeta_of hsi hma2 (by omega))))
        (lw2_hdr hsi hma2 hy))
    exact ⟨rwAt_tr hp m1, bytesAt_off0 hp _ hQ (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) m2,
      fun hn => bytesAt_off hp _ hQ 8 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) (m3 hn),
      bytesAt_off hp _ hQ 16 (fun i hi => by rw [len_leBytes32_q837l] at hi; omega) m4⟩
  · have hx : st.freeMetaRing[i] ∈ X.freeMetaRing := by rw [hfr]; exact List.getElem_mem hi
    obtain ⟨f1, f2⟩ := hfree i hi
    have hreg : ∀ y, y < 16 → InMRegion X rs (st.freeMetaRing[i] + BitVec.ofNat 64 y) := by
      intro y hy
      obtain ⟨_, ma, hma, k, hk, he⟩ := si_freeMeta hsi _ hx
      have hk' := (si_metaAreas hsi ma hma).2.2.2.2
      unfold META_AREA_NSLOTS at hk'
      rw [he, add_ofNat_add_q837l]
      exact Or.inr (Or.inl (inMeta_of hsi hma (by omega)))
    have hQ : ∀ y, y < 16 → s2.mem.read8 (st.freeMetaRing[i] + BitVec.ofNat 64 y) =
        s1.mem.read8 (st.freeMetaRing[i] + BitVec.ofNat 64 y) :=
      fun y hy => W.rd _ (notA2_reg hsi hsep (hreg y hy) (lw2_free hsi hx hy))
    refine ⟨bytesAt_off0 hp _ hQ (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) f1, ?_⟩
    have f2' : BytesAt s1.mem (st.freeMetaRing[i] + BitVec.ofNat 64 8)
        (leBytes64 (ringNext st.freeMetaRing i)) := f2
    exact bytesAt_off hp _ hQ 8 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) f2'
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    have Fx := hF x hx
    have hg0 := hgroups x hx
    obtain ⟨v1, v2, v4, v3⟩ := hv x hx
    obtain ⟨x', hx', e1, e2, e3⟩ := hgeo x hx
    rw [hf x hx]
    unfold LkOnly2
    have hbF : ∀ y, y < fpLen x → s2.mem.read8 (x.groupAddr + BitVec.ofNat 64 y) =
        s1.mem.read8 (x.groupAddr + BitVec.ofNat 64 y) :=
      fun y hy => W.rd _ (by rw [← e2]; exact lw2_fpY hsi hsep hx' (by rw [e3]; exact hy))
    have hmF : ∀ y, (y < 40 ∧ ((16 ≤ y ∧ y < 24) ∨ 32 ≤ y)) →
        s2.mem.read8 (x.metaAddr + BitVec.ofNat 64 y) = s1.mem.read8 (x.metaAddr + BitVec.ofNat 64 y) :=
      fun y hy => W.rd _ (by
        rw [← e1]; exact notA2_reg hsi hsep (meta_reg hsi hx' hy.1) (lw2_other hsi hx' hy.1 hy.2))
    have hfp := Fx.fp
    have hS := Fx.stride
    dsimp only [GroupRep] at hg0 ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hg0
    refine ⟨v1, v2,
      bytesAt_off hp _ hmF 16 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) h3,
      v4, v3,
      bytesAt_off hp _ hmF 32 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) h6,
      bytesAt_off0 hp _ (Q := fun y => y < fpLen x) hbF (fun i hi => by
        rw [len_leBytes64_q837l] at hi; omega) h7,
      isRw_tr hp h8, by
        show s2.mem.read8 (x.groupAddr + 8#64) &&& 31#8 = BitVec.ofNat 8 (x.activeIdx % 32)
        rw [hbF 8 (by omega)]; exact h9, rwAt_tr hp h10, fun j hj => ?_, ?_, ?_⟩
    · exact slotRep_tr hp Fx hj (fun y hy => hbF y (by
        obtain ⟨y1, y2, -⟩ := hy
        have y2' : y < 12 + j * x.stride + x.stride := y2
        have := mul_succ_le (S := x.stride) (show j < x.lastIdx + 1 by have := Fx.len; omega)
        omega)) (h11 j hj)
    · intro hpos
      obtain ⟨e1, e2⟩ := h12 hpos
      refine ⟨bytesAt_off hp _ (Q := fun y => y < fpLen x) hbF _ (fun i hi => ?_) e1, rwAt_tr hp e2⟩
      simp at hi; subst hi
      have := Fx.top hpos
      show 12 + (x.lastIdx + 1) * x.stride + 0 < fpLen x
      omega
    · intro h0 hlt
      refine bytesAt_off hp _ (Q := fun y => y < fpLen x) hbF _ (fun i hi => ?_) (h13 h0 hlt)
      simp at hi; subst hi
      have : fpLen x = x.nestedBytes := by unfold fpLen; simp [show x.mapPages = 0 from h0]
      have hlt' : 12 + (x.lastIdx + 1) * x.stride < x.nestedBytes := hlt
      show 12 + (x.lastIdx + 1) * x.stride + 0 < fpLen x
      omega

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R46
/-!
# q812 `nontrivial_free` (Brief S): the stores of `mJC` (dequeue from a ring with other groups)

`CJ sc M Pv N hd`: the bytes `mJC` writes (`Pv->next`, `N->prev`, `active[sc]` and `N`'s masks
when `hd`, `M`'s links). `mJC_wrote`. `md`: equal meta-slot addresses have equal slot and offset.
`cj_meta`/`cj_ctx`: bytes `mJC` leaves alone.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

theorem wstep32 {A : BitVec 64 → Prop} {m0 m : Memory} (W : Q772.Wrote A m0 m) {a : BitVec 64}
    (hin : Q772.InSet A a 4) (hr : Q772.RwN m0 a 4) (v : BitVec 32) :
    Q772.Wrote A m0 (m.write32 a v) :=
  W.trans_q837l (Q772.Wrote.w32 v hin (W.rwN hr))

theorem e18 (N : BitVec 64) : N + 0x18#64 = N + BitVec.ofNat 64 24 := rfl
theorem e1c (N : BitVec 64) : N + 0x1c#64 = N + BitVec.ofNat 64 28 := rfl

theorem mJC_wrote {m : Memory} {M Pv N AH : BitVec 64} {sc : Nat} (FR : BitVec 32) (ai : Nat)
    (hP8 : Q772.RwN m (Pv + 8#64) 8) (hN : Q772.RwN m N 8) (hA : M = AH → Q772.RwN m (activeA sc) 8)
    (h0 : Q772.RwN m M 8) (h8 : Q772.RwN m (M + 8#64) 8)
    (hN18 : M = AH → Q772.RwN m (N + 0x18#64) 4) (hN1c : M = AH → Q772.RwN m (N + 0x1c#64) 4) :
    Q772.Wrote (CJ sc M Pv N (decide (M = AH))) m (mJC m M Pv N AH sc FR ai) := by
  have W1 := wstep (Q772.Wrote.refl (CJ sc M Pv N (decide (M = AH))) m)
    (fun j hj => Or.inr (Or.inr (Or.inl ⟨8 + j, by omega, by omega, off8 Pv j⟩))) hP8 N
  have W2 := wstep W1 (fun j hj => Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, rfl⟩)))) hN Pv
  have W3 : Q772.Wrote (CJ sc M Pv N (decide (M = AH))) m
      (if M = AH then (mD1 m Pv N).write64 (activeA sc) N else mD1 m Pv N) := by
    by_cases h : M = AH
    · rw [if_pos h]
      exact wstep W2 (fun j hj => Or.inl ⟨decide_eq_true h, j, hj, rfl⟩) (hA h) N
    · rw [if_neg h]; exact W2
  have W4 := wstep W3 (fun j hj => Or.inr (Or.inl ⟨j, by omega, rfl⟩)) h0 0#64
  have W5 := wstep W4 (fun j hj => Or.inr (Or.inl ⟨8 + j, by omega, off8 M j⟩)) h8 0#64
  unfold mJC
  by_cases h : M = AH
  · rw [if_pos h]
    unfold mAct mDq
    rw [if_pos h] at W5
    rw [if_pos h]
    have W6 := wstep32 W5 (fun j hj => Or.inr (Or.inr (Or.inr (Or.inr ⟨decide_eq_true h, 28 + j,
      by omega, by omega, by rw [e1c, add_ofNat_add_q837l]⟩)))) (hN1c h) (FR &&& (0#32 - 2#32 <<< ai))
    exact wstep32 W6 (fun j hj => Or.inr (Or.inr (Or.inr (Or.inr ⟨decide_eq_true h, 24 + j,
      by omega, by omega, by rw [e18, add_ofNat_add_q837l]⟩)))) (hN18 h) (actM ai &&& FR)
  · rw [if_neg h]; unfold mDq; rw [if_neg h]; rw [if_neg h] at W5; exact W5

theorem md {a b : BitVec 64} (ha : MS a) (hb : MS b) {o1 o2 : Nat} (h1 : o1 < 40) (h2 : o2 < 40)
    (h : a + BitVec.ofNat 64 o1 = b + BitVec.ofNat 64 o2) : a = b ∧ o1 = o2 := by
  have e := ms_eq ha hb h1 h2 h
  subst e
  exact ⟨rfl, ms_off ha h1 h2 h⟩

/-- A meta-slot byte `mJC` leaves alone. -/
theorem cj_meta {sc : Nat} (hsc : sc < 48) {M Pv N S : BitVec 64} {hd : Bool} (hM : MS M) (hPv : MS Pv)
    (hN : MS N) (hS : MS S) {o : Nat} (ho : o < 40) (hni : ¬ InImage (S + BitVec.ofNat 64 o))
    (c1 : S ≠ M ∨ 16 ≤ o) (c2 : S ≠ Pv ∨ o < 8 ∨ 16 ≤ o) (c3 : S ≠ N ∨ 8 ≤ o)
    (c4 : hd = true → S ≠ N ∨ o < 24 ∨ 32 ≤ o) :
    ¬ CJ sc M Pv N hd (S + BitVec.ofNat 64 o) := by
  rintro (⟨h1, j, hj, he⟩ | ⟨y, hy, he⟩ | ⟨y, hy1, hy2, he⟩ | ⟨y, hy, he⟩ | ⟨h1, y, hy1, hy2, he⟩)
  · exact hni (by rw [he, activeA, ctx_off]; exact heapStatic_image (ctx_hs _ (by omega)))
  · obtain ⟨e1, e2⟩ := md hS hM ho (by omega) he
    rcases c1 with c | c
    · exact c e1
    · omega
  · obtain ⟨e1, e2⟩ := md hS hPv ho (by omega) he
    rcases c2 with c | c | c
    · exact c e1
    · omega
    · omega
  · obtain ⟨e1, e2⟩ := md hS hN ho (by omega) he
    rcases c3 with c | c
    · exact c e1
    · omega
  · obtain ⟨e1, e2⟩ := md hS hN ho (by omega) he
    rcases c4 h1 with c | c | c
    · exact c e1
    · omega
    · omega

/-- A context byte off `active[sc]` is not in `CJ`. -/
theorem cj_ctx {sc : Nat} {M Pv N : BitVec 64} {hd : Bool}
    (hni : ∀ S, (S = M ∨ S = Pv ∨ S = N) → ∀ y, y < 40 → ¬ InImage (S + BitVec.ofNat 64 y))
    {o : Nat} (ho : o < 0x3a0) (hn : o < 0x50 + 8 * sc ∨ 0x50 + 8 * sc + 8 ≤ o) (hsc : sc < 48) :
    ¬ CJ sc M Pv N hd (mallocCtxAddr + BitVec.ofNat 64 o) := by
  have himg := heapStatic_image (ctx_hs o ho)
  rintro (⟨-, j, hj, he⟩ | ⟨y, hy, he⟩ | ⟨y, hy1, hy2, he⟩ | ⟨y, hy, he⟩ | ⟨-, y, hy1, hy2, he⟩)
  · rw [activeA, ctx_off] at he
    have := ctx_inj ho (by omega) he
    omega
  · exact hni M (Or.inl rfl) y (by omega) (he ▸ himg)
  · exact hni Pv (Or.inr (Or.inl rfl)) y (by omega) (he ▸ himg)
  · exact hni N (Or.inr (Or.inr rfl)) y (by omega) (he ▸ himg)
  · exact hni N (Or.inr (Or.inr rfl)) y (by omega) (he ▸ himg)

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R47
/-!
# q812 `nontrivial_free` (Brief S): the words `mJC` leaves

`JCR m M Pv N AH sc`: the entry facts for `mJC` (meta slots, distinctness, read-write words, the
metas off the image). `JCR.wN`, `wP`, `wM0`, `wM8`, `wAv`, `wFr`, `wA`: the words it stores, as read
at the end. `JCR.wrote`, `JCR.keep`: the written set and the bytes it leaves.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

theorem kw64 {m : Memory} {c a : BitVec 64} {bs : List (BitVec 8)} (hrw : Q772.RwN m c 8) (v : BitVec 64)
    (hd : ∀ i < bs.length, ∀ j < 8, a + BitVec.ofNat 64 i ≠ c + BitVec.ofNat 64 j)
    (h : BytesAt m a bs) : BytesAt (m.write64 c v) a bs :=
  bytesAt_wr (Q772.Wrote.w64_q837l (A := fun z => ∃ j < 8, z = c + BitVec.ofNat 64 j) v
    (fun j hj => ⟨j, hj, rfl⟩) hrw) (fun i hi ⟨j, hj, he⟩ => hd i hi j hj he) h

theorem kw32 {m : Memory} {c a : BitVec 64} {bs : List (BitVec 8)} (hrw : Q772.RwN m c 4) (v : BitVec 32)
    (hd : ∀ i < bs.length, ∀ j < 4, a + BitVec.ofNat 64 i ≠ c + BitVec.ofNat 64 j)
    (h : BytesAt m a bs) : BytesAt (m.write32 c v) a bs :=
  bytesAt_wr (Q772.Wrote.w32 (A := fun z => ∃ j < 4, z = c + BitVec.ofNat 64 j) v
    (fun j hj => ⟨j, hj, rfl⟩) hrw) (fun i hi ⟨j, hj, he⟩ => hd i hi j hj he) h

theorem mne {S T : BitVec 64} (hS : MS S) (hT : MS T) {o1 o2 : Nat} (h1 : o1 < 40) (h2 : o2 < 40)
    (h : S ≠ T ∨ o1 ≠ o2) : S + BitVec.ofNat 64 o1 ≠ T + BitVec.ofNat 64 o2 := fun e => by
  obtain ⟨a, b⟩ := md hS hT h1 h2 e
  rcases h with h | h
  · exact h a
  · exact h b

section
variable {m : Memory} {M Pv N AH : BitVec 64} {sc : Nat}

theorem JCR.wrote (J : JCR m M Pv N AH sc) (FR : BitVec 32) (ai : Nat) :
    Q772.Wrote (CJ sc M Pv N (decide (M = AH))) m (mJC m M Pv N AH sc FR ai) :=
  mJC_wrote FR ai J.rP8 J.rN J.rA J.r0 J.r8 J.r18 J.r1c

theorem img_ne {S : BitVec 64} (hni : ∀ y, y < 40 → ¬ InImage (S + BitVec.ofNat 64 y)) {o : Nat} (ho : o < 40)
    {c : BitVec 64} (hc : ∀ j, j < 8 → InImage (c + BitVec.ofNat 64 j)) {j : Nat} (hj : j < 8) :
    S + BitVec.ofNat 64 o ≠ c + BitVec.ofNat 64 j := fun e => hni o ho (e ▸ hc j hj)

theorem e8 (S : BitVec 64) (j : Nat) : S + 8#64 + BitVec.ofNat 64 j = S + BitVec.ofNat 64 (8 + j) := off8 S j
theorem e18' (S : BitVec 64) (j : Nat) : S + 0x18#64 + BitVec.ofNat 64 j = S + BitVec.ofNat 64 (24 + j) := by
  rw [e18, add_ofNat_add_q837l]
theorem e1c' (S : BitVec 64) (j : Nat) : S + 0x1c#64 + BitVec.ofNat 64 j = S + BitVec.ofNat 64 (28 + j) := by
  rw [e1c, add_ofNat_add_q837l]

theorem len8 {i : Nat} {v : BitVec 64} (hi : i < (leBytes64 v).length) : i < 8 := by
  simp [leBytes64] at hi; omega

/-- The tail of `mJC` after the stores to `M`: `mAct` when `M = AH`. -/
theorem JCR.tailAct (J : JCR m M Pv N AH sc) {m5 : Memory} (W5 : Q772.Wrote (fun _ => True) m m5)
    (FR : BitVec 32) (ai : Nat) {S : BitVec 64} (hS : MS S) {o : Nat} {w : BitVec 64} (ho : o + 8 ≤ 40)
    (hd : S ≠ N ∨ o + 8 ≤ 24) (h : U64At m5 (S + BitVec.ofNat 64 o) w) (hMA : M = AH) :
    U64At (mAct m5 N FR ai) (S + BitVec.ofNat 64 o) w := by
  unfold mAct
  have h1 := kw32 (W5.rwN (J.r1c hMA)) (FR &&& (0#32 - 2#32 <<< ai)) (fun i hi j hj => by
    rw [add_ofNat_add_q837l, e1c']
    exact mne hS J.hN (by have := len8 hi; omega) (by omega) (by
      rcases hd with hd | hd
      · exact Or.inl hd
      · exact Or.inr (by have := len8 hi; omega))) h
  have W6 := W5.trans_q837l (Q772.Wrote.w32 (A := fun _ => True) (FR &&& (0#32 - 2#32 <<< ai)) (fun _ _ => trivial)
    (W5.rwN (J.r1c hMA)))
  exact kw32 (W6.rwN (J.r18 hMA)) (actM ai &&& FR) (fun i hi j hj => by
    rw [add_ofNat_add_q837l, e18']
    exact mne hS J.hN (by have := len8 hi; omega) (by omega) (by
      rcases hd with hd | hd
      · exact Or.inl hd
      · exact Or.inr (by have := len8 hi; omega))) h1

/-- A word of a meta slot after the two stores to `M`, from the memory before them. -/
theorem JCR.keepM (J : JCR m M Pv N AH sc) {m3 : Memory} (W3 : Q772.Wrote (fun _ => True) m m3)
    {S : BitVec 64} (hS : MS S) {o : Nat} {w : BitVec 64} (ho : o + 8 ≤ 40) (hd : S ≠ M ∨ 16 ≤ o)
    (h : U64At m3 (S + BitVec.ofNat 64 o) w) :
    U64At ((m3.write64 M 0#64).write64 (M + 8#64) 0#64) (S + BitVec.ofNat 64 o) w := by
  have h1 := kw64 (W3.rwN J.r0) 0#64 (fun i hi j hj => by
    rw [add_ofNat_add_q837l]
    have := mne hS J.hM (o1 := o + i) (o2 := 0 + j) (by have := len8 hi; omega) (by omega) (by
      rcases hd with hd | hd
      · exact Or.inl hd
      · exact Or.inr (by omega))
    simpa using this) h
  have W4 := W3.trans_q837l (Q772.Wrote.w64_q837l (A := fun _ => True) 0#64 (fun _ _ => trivial) (W3.rwN J.r0))
  exact kw64 (W4.rwN J.r8) 0#64 (fun i hi j hj => by
    rw [add_ofNat_add_q837l, e8]
    exact mne hS J.hM (by have := len8 hi; omega) (by omega) (by
      rcases hd with hd | hd
      · exact Or.inl hd
      · exact Or.inr (by omega))) h1

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R48
/-!
# q812 `nontrivial_free` (Brief S): the words `mJC` stores, read at the end

`JCR.fin`: a meta word after the unlink survives the rest of `mJC` (off `M`'s links and, when
`M = AH`, off `N`'s masks). `JCR.wN` (`N->prev = Pv`), `wP` (`Pv->next = N`), `wM0`/`wM8` (`M`'s
links zero), `wAv`/`wFr` (`N`'s masks after the activation), `wA` (`active[sc] = N`), `keep`.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

section
variable {m : Memory} {M Pv N AH : BitVec 64} {sc : Nat}

theorem JCR.W2 (J : JCR m M Pv N AH sc) : Q772.Wrote (fun _ => True) m (mD1 m Pv N) := by
  have W1 := Q772.Wrote.w64_q837l (A := fun _ => True) N (fun _ _ => trivial) J.rP8
  exact W1.trans_q837l (Q772.Wrote.w64_q837l (A := fun _ => True) Pv (fun _ _ => trivial) (W1.rwN J.rN))

theorem JCR.W3 (J : JCR m M Pv N AH sc) :
    Q772.Wrote (fun _ => True) m (if M = AH then (mD1 m Pv N).write64 (activeA sc) N else mD1 m Pv N) := by
  by_cases h : M = AH
  · rw [if_pos h]
    exact J.W2.trans_q837l (Q772.Wrote.w64_q837l (A := fun _ => True) N (fun _ _ => trivial) (J.W2.rwN (J.rA h)))
  · rw [if_neg h]; exact J.W2

theorem JCR.W5 (J : JCR m M Pv N AH sc) : Q772.Wrote (fun _ => True) m (mDq m M Pv N AH sc) := by
  have W4 := J.W3.trans_q837l (Q772.Wrote.w64_q837l (A := fun _ => True) 0#64 (fun _ _ => trivial) (J.W3.rwN J.r0))
  exact W4.trans_q837l (Q772.Wrote.w64_q837l (A := fun _ => True) 0#64 (fun _ _ => trivial) (W4.rwN J.r8))

/-- A meta word after the unlink survives the rest of `mJC`. -/
theorem JCR.fin (J : JCR m M Pv N AH sc) (FR : BitVec 32) (ai : Nat) {S : BitVec 64} (hS : MS S) {o : Nat}
    {w : BitVec 64} (ho : o + 8 ≤ 40) (hdM : S ≠ M ∨ 16 ≤ o) (hdN : M = AH → S ≠ N ∨ o + 8 ≤ 24)
    (hSni : ∀ y, y < 40 → ¬ InImage (S + BitVec.ofNat 64 y))
    (h : U64At (mD1 m Pv N) (S + BitVec.ofNat 64 o) w) :
    U64At (mJC m M Pv N AH sc FR ai) (S + BitVec.ofNat 64 o) w := by
  have h3 : U64At (if M = AH then (mD1 m Pv N).write64 (activeA sc) N else mD1 m Pv N)
      (S + BitVec.ofNat 64 o) w := by
    by_cases hA : M = AH
    · rw [if_pos hA]
      exact kw64 (J.W2.rwN (J.rA hA)) N (fun i hi j hj => by
        rw [add_ofNat_add_q837l]
        exact img_ne hSni (by have := len8 hi; omega) (act_img' J.hsc) hj) h
    · rw [if_neg hA]; exact h
  have h5 := J.keepM J.W3 hS ho hdM h3
  have e5 : ((if M = AH then (mD1 m Pv N).write64 (activeA sc) N else mD1 m Pv N).write64 M 0#64).write64
      (M + 8#64) 0#64 = mDq m M Pv N AH sc := rfl
  rw [e5] at h5
  unfold mJC
  by_cases hA : M = AH
  · rw [if_pos hA]
    exact J.tailAct J.W5 FR ai hS ho (hdN hA) h5 hA
  · rw [if_neg hA]; exact h5

theorem a0 (S : BitVec 64) : S = S + BitVec.ofNat 64 0 := by simp

theorem JCR.wN (J : JCR m M Pv N AH sc) (FR : BitVec 32) (ai : Nat) :
    U64At (mJC m M Pv N AH sc FR ai) N Pv := by
  have h : U64At (mD1 m Pv N) (N + BitVec.ofNat 64 0) Pv := by
    rw [← a0]; unfold mD1
    exact u64w ((Q772.Wrote.w64_q837l (A := fun _ => True) N (fun _ _ => trivial) J.rP8).rwN J.rN)
  have := J.fin FR ai J.hN (by omega) (Or.inl (Ne.symm J.hMN)) (fun _ => Or.inr (by omega))
    (J.ni N (Or.inr (Or.inr rfl))) h
  rwa [← a0] at this

theorem JCR.wP (J : JCR m M Pv N AH sc) (FR : BitVec 32) (ai : Nat) :
    U64At (mJC m M Pv N AH sc FR ai) (Pv + 8#64) N := by
  have h : U64At (mD1 m Pv N) (Pv + BitVec.ofNat 64 8) N := by
    have h1 : U64At (m.write64 (Pv + 8#64) N) (Pv + BitVec.ofNat 64 8) N := u64w J.rP8
    unfold mD1
    exact kw64 ((Q772.Wrote.w64_q837l (A := fun _ => True) N (fun _ _ => trivial) J.rP8).rwN J.rN) Pv
      (fun i hi j hj => by
        rw [add_ofNat_add_q837l]
        have := mne J.hPv J.hN (o1 := 8 + i) (o2 := 0 + j) (by have := len8 hi; omega) (by omega)
          (by by_cases e : Pv = N
              · exact Or.inr (by omega)
              · exact Or.inl e)
        simpa using this) h1
  have := J.fin FR ai J.hPv (by omega) (Or.inl (Ne.symm J.hMP)) (fun _ => by
      by_cases e : Pv = N
      · exact Or.inr (by omega)
      · exact Or.inl e)
    (J.ni Pv (Or.inr (Or.inl rfl))) h
  exact this

theorem JCR.wM (J : JCR m M Pv N AH sc) (FR : BitVec 32) (ai : Nat) :
    U64At (mJC m M Pv N AH sc FR ai) M 0#64 ∧ U64At (mJC m M Pv N AH sc FR ai) (M + 8#64) 0#64 := by
  have W4 := J.W3.trans_q837l (Q772.Wrote.w64_q837l (A := fun _ => True) 0#64 (fun _ _ => trivial) (J.W3.rwN J.r0))
  have h0 : U64At (mDq m M Pv N AH sc) (M + BitVec.ofNat 64 0) 0#64 := by
    rw [← a0]
    have h1 : U64At ((if M = AH then (mD1 m Pv N).write64 (activeA sc) N else mD1 m Pv N).write64 M 0#64)
        M 0#64 := u64w (J.W3.rwN J.r0)
    unfold mDq
    exact kw64 (W4.rwN J.r8) 0#64 (fun i hi j hj => by
      rw [e8]
      have := mne J.hM J.hM (o1 := 0 + i) (o2 := 8 + j) (by have := len8 hi; omega) (by omega)
        (Or.inr (by have := len8 hi; omega))
      simpa using this) h1
  have h8 : U64At (mDq m M Pv N AH sc) (M + BitVec.ofNat 64 8) 0#64 := u64w (W4.rwN J.r8)
  unfold mJC
  by_cases hA : M = AH
  · rw [if_pos hA]
    have r0 := J.tailAct J.W5 FR ai J.hM (by omega) (Or.inl J.hMN) h0 hA
    have r8 := J.tailAct J.W5 FR ai J.hM (by omega) (Or.inl J.hMN) h8 hA
    rw [← a0] at r0
    exact ⟨r0, r8⟩
  · rw [if_neg hA]
    rw [← a0] at h0
    exact ⟨h0, h8⟩

theorem JCR.wMask (J : JCR m M Pv N AH sc) (FR : BitVec 32) (ai : Nat) (hA : M = AH) :
    U32At (mJC m M Pv N AH sc FR ai) (N + 0x18#64) (actM ai &&& FR) ∧
    U32At (mJC m M Pv N AH sc FR ai) (N + 0x1c#64) (FR &&& (0#32 - 2#32 <<< ai)) := by
  unfold mJC mAct
  rw [if_pos hA]
  have W6 := J.W5.trans_q837l (Q772.Wrote.w32 (A := fun _ => True) (FR &&& (0#32 - 2#32 <<< ai))
    (fun _ _ => trivial) (J.W5.rwN (J.r1c hA)))
  refine ⟨u32w _ (W6.rwN (J.r18 hA)), ?_⟩
  have h1 : U32At ((mDq m M Pv N AH sc).write32 (N + 0x1c#64) (FR &&& (0#32 - 2#32 <<< ai))) (N + 0x1c#64)
      (FR &&& (0#32 - 2#32 <<< ai)) := u32w _ (J.W5.rwN (J.r1c hA))
  exact kw32 (W6.rwN (J.r18 hA)) (actM ai &&& FR) (fun i hi j hj => by
    have hi4 : i < 4 := by simp [leBytes32] at hi; omega
    rw [e1c', e18']
    exact mne J.hN J.hN (by omega) (by omega) (Or.inr (by omega))) h1

theorem JCR.wA (J : JCR m M Pv N AH sc) (FR : BitVec 32) (ai : Nat) (hA : M = AH) :
    U64At (mJC m M Pv N AH sc FR ai) (activeA sc) N := by
  have hni : ∀ S, (S = M ∨ S = Pv ∨ S = N) → ∀ y, y < 40 → ∀ j, j < 8 →
      activeA sc + BitVec.ofNat 64 j ≠ S + BitVec.ofNat 64 y :=
    fun S hS y hy j hj e => J.ni S hS y hy (e ▸ act_img' J.hsc j hj)
  have h3 : U64At (if M = AH then (mD1 m Pv N).write64 (activeA sc) N else mD1 m Pv N) (activeA sc) N := by
    rw [if_pos hA]; exact u64w (J.W2.rwN (J.rA hA))
  have W4 := J.W3.trans_q837l (Q772.Wrote.w64_q837l (A := fun _ => True) 0#64 (fun _ _ => trivial) (J.W3.rwN J.r0))
  have h4 := kw64 (J.W3.rwN J.r0) 0#64 (fun i hi j hj => by
    have := hni M (Or.inl rfl) (0 + j) (by omega) i (len8 hi)
    simpa using this) h3
  have h5 := kw64 (W4.rwN J.r8) 0#64 (fun i hi j hj => by
    rw [e8]; exact hni M (Or.inl rfl) _ (by omega) i (len8 hi)) h4
  have e5 : ((if M = AH then (mD1 m Pv N).write64 (activeA sc) N else mD1 m Pv N).write64 M 0#64).write64
      (M + 8#64) 0#64 = mDq m M Pv N AH sc := rfl
  rw [e5] at h5
  unfold mJC mAct
  rw [if_pos hA]
  have W6 := J.W5.trans_q837l (Q772.Wrote.w32 (A := fun _ => True) (FR &&& (0#32 - 2#32 <<< ai))
    (fun _ _ => trivial) (J.W5.rwN (J.r1c hA)))
  have h6 := kw32 (J.W5.rwN (J.r1c hA)) (FR &&& (0#32 - 2#32 <<< ai)) (fun i hi j hj => by
    rw [e1c']; exact hni N (Or.inr (Or.inr rfl)) _ (by omega) i (len8 hi)) h5
  exact kw32 (W6.rwN (J.r18 hA)) (actM ai &&& FR) (fun i hi j hj => by
    rw [e18']; exact hni N (Or.inr (Or.inr rfl)) _ (by omega) i (len8 hi)) h6

theorem JCR.keep (J : JCR m M Pv N AH sc) (FR : BitVec 32) (ai : Nat) {a : BitVec 64} {bs : List (BitVec 8)}
    (hn : ∀ i, i < bs.length → ¬ CJ sc M Pv N (decide (M = AH)) (a + BitVec.ofNat 64 i))
    (h : BytesAt m a bs) : BytesAt (mJC m M Pv N AH sc FR ai) a bs :=
  bytesAt_wr (J.wrote FR ai) hn h

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R49
/-!
# q812 `nontrivial_free` (Brief S): active heads after the unlink

`CI.hd_iff`: `y` heads its ring (`M = AH`) iff `ri = 0`. `fmeta_stM`. `hdv`: the active head words
after the dequeue (`N` for `y`'s class when `y` was the head, else unchanged). `CI.ahmY`: any
state with `y`'s ring entry erased and the other metas found as in `X` has those heads.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

section
variable {X : MallocngState} {i : Nat} {y : GroupDesc} {ri : Nat}

theorem CI.ahm_self (C : CI X i y ri) :
    activeHeadMeta X y.sc = (cA X y)[0]'(by rw [C.A_len]; have := C.h2; omega) := by
  rw [ahm_eq]
  have h0 : 0 < (cR X y).length := by have := C.h2; omega
  have hh : (X.activeRings.getD y.sc []).head? = some ((cR X y)[0]'h0) := by
    show (cR X y).head? = _
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0]
  rw [hh]
  simp [cA]

theorem CI.hd_iff (C : CI X i y ri) : y.metaAddr = activeHeadMeta X y.sc ↔ ri = 0 := by
  rw [C.ahm_self]
  have h0 : 0 < (cR X y).length := by have := C.h2; omega
  exact C.meta_iff C.yl C.hri C.hR.symm h0

theorem fmeta_stM {st : MallocngState} {f : GroupDesc → GroupDesc} {ar : List (List Nat)}
    (h1 : ∀ x, (f x).groupId = x.groupId) (h2 : ∀ x, (f x).metaAddr = x.metaAddr) (gid : Nat) :
    fmeta (stM st f ar) gid = fmeta st gid := by
  unfold fmeta
  show (match (st.groups.map f).find? (fun x => x.groupId == gid) with
      | some x => x.metaAddr
      | none => 0#64) = _
  rw [List.find?_map]
  have : ((fun x : GroupDesc => x.groupId == gid) ∘ f) = (fun x => x.groupId == gid) := by
    funext x; show ((f x).groupId == gid) = _; rw [h1]
  rw [this]
  cases st.groups.find? (fun x => x.groupId == gid) with
  | none => rfl
  | some x => exact h2 x

theorem CI.ahmY (C : CI X i y ri) {Y : MallocngState}
    (har : Y.activeRings = X.activeRings.set y.sc ((cR X y).eraseIdx ri))
    (hfm : ∀ gid, gid ≠ y.groupId → fmeta Y gid = fmeta X gid) (sc : Nat) :
    activeHeadMeta Y sc = hdv X y ri sc := by
  have hn := C.h2
  have hri := C.hri
  unfold hdv
  rw [ahm_eq, ahm_eq, har]
  by_cases e : sc = y.sc
  · subst e
    have eg : (X.activeRings.set y.sc ((cR X y).eraseIdx ri)).getD y.sc [] = (cR X y).eraseIdx ri := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_self C.hsc]; rfl
    rw [eg]
    by_cases h0 : ri = 0
    · subst h0
      rw [if_pos ⟨rfl, rfl⟩]
      have hh : ((cR X y).eraseIdx 0).head? = some ((cR X y)[1]'(by omega)) := by
        rw [List.head?_eq_getElem?, List.getElem?_eraseIdx]
        simp [List.getElem?_eq_getElem (show 1 < (cR X y).length by omega)]
      rw [hh]
      simp only [Option.map_some, Option.getD_some]
      rw [hfm _ (C.entry_ne (by omega) (by omega))]
      have hA0 : 0 < (cA X y).length := by rw [C.A_len]; omega
      show _ = ringNext (cA X y) 0
      rw [ringNext_get hA0]
      have e1 : 1 % (cA X y).length = 1 := by rw [C.A_len]; exact Nat.mod_eq_of_lt (by omega)
      simp only [Nat.zero_add, e1]
      simp only [cA, List.getElem_map]
    · rw [if_neg (fun h => h0 h.2)]
      have hh : ((cR X y).eraseIdx ri).head? = some ((cR X y)[0]'(by omega)) := by
        rw [List.head?_eq_getElem?, List.getElem?_eraseIdx]
        simp [show 0 < ri by omega, List.getElem?_eq_getElem (show 0 < (cR X y).length by omega)]
      have hh' : (X.activeRings.getD y.sc []).head? = some ((cR X y)[0]'(by omega)) := by
        show (cR X y).head? = _
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (show 0 < (cR X y).length by omega)]
      rw [hh, hh']
      simp only [Option.map_some, Option.getD_some]
      exact hfm _ (C.entry_ne (by omega) (fun h => h0 h.symm))
  · rw [if_neg (fun h => e h.1)]
    have eg : (X.activeRings.set y.sc ((cR X y).eraseIdx ri)).getD sc [] = X.activeRings.getD sc [] := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e)]
    rw [eg]
    cases hh : (X.activeRings.getD sc []).head? with
    | none => rfl
    | some gid =>
      simp only [Option.map_some, Option.getD_some]
      refine hfm gid (fun hg => ?_)
      have hm : gid ∈ X.activeRings.getD sc [] := List.mem_of_mem_head? (by rw [hh]; rfl)
      by_cases hs : sc < X.activeRings.length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs] at hm
        obtain ⟨-, r2, -⟩ := si_ring C.hsi sc hs
        obtain ⟨z, hz, e1, e2⟩ := r2 _ hm
        have := nodup_map_inj (si_ids C.hsi) hz C.yl (e1.trans hg)
        subst this
        exact e e2.symm
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at hm
        simp at hm

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R50
/-!
# q812 `nontrivial_free` (Brief S): `MRep` after the dequeue stores (`mJC`)

`VD.mrepMid`: from `MRep s1 st`, `MRep` of `{s1 with mem := mJC …}` for `stZ` (survivors
`fixC`ed, the freed group's links zero, its ring entry erased), by `mrepL2`: the links, masks and
active heads `mJC` stores (`JCR.wN/wP/wM/wMask/wA`), every other word kept (`cj_meta`).
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

theorem cj_ctx2 {sc : Nat} {M Pv N : BitVec 64} {hd : Bool}
    (hni : ∀ S, (S = M ∨ S = Pv ∨ S = N) → ∀ y, y < 40 → ¬ InImage (S + BitVec.ofNat 64 y))
    {o : Nat} (ho : o < 0x3a0) (hn : hd = true → o < 0x50 + 8 * sc ∨ 0x50 + 8 * sc + 8 ≤ o) (hsc : sc < 48) :
    ¬ CJ sc M Pv N hd (mallocCtxAddr + BitVec.ofNat 64 o) := by
  have himg := heapStatic_image (ctx_hs o ho)
  rintro (⟨h1, j, hj, he⟩ | ⟨y, hy, he⟩ | ⟨y, hy1, hy2, he⟩ | ⟨y, hy, he⟩ | ⟨-, y, hy1, hy2, he⟩)
  · rw [activeA, ctx_off] at he
    have := ctx_inj ho (by omega) he
    have := hn h1
    omega
  · exact hni M (Or.inl rfl) y (by omega) (he ▸ himg)
  · exact hni Pv (Or.inr (Or.inl rfl)) y (by omega) (he ▸ himg)
  · exact hni N (Or.inr (Or.inr rfl)) y (by omega) (he ▸ himg)
  · exact hni N (Or.inr (Or.inr rfl)) y (by omega) (he ▸ himg)

theorem fZ_lk (X : MallocngState) (y : GroupDesc) (ri : Nat) (x : GroupDesc) :
    fZ X y ri x = LkOnly2 (fZ X y ri) x := by
  unfold LkOnly2 fZ; split <;> rfl

theorem fZ_gid (X : MallocngState) (y : GroupDesc) (ri : Nat) (x : GroupDesc) :
    (fZ X y ri x).groupId = x.groupId := by unfold fZ; split <;> rfl

theorem fZ_meta (X : MallocngState) (y : GroupDesc) (ri : Nat) (x : GroupDesc) :
    (fZ X y ri x).metaAddr = x.metaAddr := by unfold fZ; split <;> rfl

theorem keepJ {m : Memory} {M Pv N AH : BitVec 64} {sc : Nat} (J : JCR m M Pv N AH sc) (FR : BitVec 32)
    (ai : Nat) {S : BitVec 64} (hS : MS S) (hSni : ∀ y, y < 40 → ¬ InImage (S + BitVec.ofNat 64 y)) {o : Nat}
    {bs : List (BitVec 8)} (ho : o + bs.length ≤ 40)
    (c : ∀ k, o ≤ k → k < o + bs.length → (S ≠ M ∨ 16 ≤ k) ∧ (S ≠ Pv ∨ k < 8 ∨ 16 ≤ k) ∧ (S ≠ N ∨ 8 ≤ k) ∧
      (decide (M = AH) = true → S ≠ N ∨ k < 24 ∨ 32 ≤ k))
    (h : BytesAt m (S + BitVec.ofNat 64 o) bs) : BytesAt (mJC m M Pv N AH sc FR ai) (S + BitVec.ofNat 64 o) bs :=
  J.keep FR ai (fun i hi => by
    rw [add_ofNat_add_q837l]
    obtain ⟨c1, c2, c3, c4⟩ := c (o + i) (by omega) (by omega)
    exact cj_meta J.hsc J.hM J.hPv J.hN hS (by omega) (hSni _ (by omega)) c1 c2 c3 c4) h

theorem and1f (A : BitVec 8) {k : Nat} (hk : k < 32) (h : A &&& 0x1f#8 = BitVec.ofNat 8 (k % 32)) :
    A.toNat % 32 = k := by
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_and] at this
  have e : (0x1f#8 : BitVec 8).toNat = 2 ^ 5 - 1 := rfl
  rw [e, Nat.and_two_pow_sub_one_eq_mod] at this
  simp at this
  omega

section
variable {st : MallocngState} {gPos idx : Nat} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat} {ri : Nat}

theorem VD.mrepMid (V : VD st gPos idx g h3 req off)
    (C : CI (withUserSlot st gPos idx req off) gPos V.gW ri) {env : HeapEnv} {rs : List (BitVec 64 × Nat)}
    (hsep : MSep env (withUserSlot st gPos idx req off) rs) {s1 : State} (h1 : MRep s1 st)
    (J : JCR s1.mem g.metaAddr (cPv (withUserSlot st gPos idx req off) V.gW ri)
      (cN (withUserSlot st gPos idx req off) V.gW ri) (activeHeadMeta st g.sc) g.sc)
    (hPvG : ∃ x ∈ (withUserSlot st gPos idx req off).groups, x.metaAddr = cPv (withUserSlot st gPos idx req off) V.gW ri)
    (hNG : ∃ x ∈ (withUserSlot st gPos idx req off).groups, x.metaAddr = cN (withUserSlot st gPos idx req off) V.gW ri)
    {FR : BitVec 32} {ai : Nat}
    (hFR : g.metaAddr = activeHeadMeta st g.sc → ∀ x ∈ st.groups,
      x.metaAddr = cN (withUserSlot st gPos idx req off) V.gW ri → x.freedMask = FR ∧ x.activeIdx = ai) :
    MRep { s1 with mem := mJC s1.mem g.metaAddr (cPv (withUserSlot st gPos idx req off) V.gW ri) (cN (withUserSlot st gPos idx req off) V.gW ri) (activeHeadMeta st g.sc) g.sc FR ai } (stZ st (withUserSlot st gPos idx req off) V.gW ri) := by
  have hsi := V.hsi
  have hidsW := si_ids hsi
  have hmetW := si_metas' hsi
  have hAHW : activeHeadMeta (withUserSlot st gPos idx req off) g.sc = activeHeadMeta st g.sc := by
    rw [ahm_eq, ahm_eq]
    have e : (withUserSlot st gPos idx req off).activeRings = st.activeRings := by rw [V.w]
    rw [e]
    congr 1
    exact Option.map_congr (fun gid _ => V.fmetaW gid)
  have hhd : g.metaAddr = activeHeadMeta st g.sc ↔ ri = 0 := by
    rw [← hAHW]; have := C.hd_iff; exact this
  have mniW : ∀ x ∈ (withUserSlot st gPos idx req off).groups, ∀ y, y < 40 →
      ¬ InImage (x.metaAddr + BitVec.ofNat 64 y) :=
    fun x hx y hy => (hsep.1 _ (meta_reg hsi hx hy)).2.2.2
  have Wc := (J.wrote FR ai).mono_q837l (fun a (h : CJ _ _ _ _ _ a) => (by
    rcases h with ⟨-, j, hj, he⟩ | ⟨y, hy, he⟩ | ⟨y, hy1, hy2, he⟩ | ⟨y, hy, he⟩ | ⟨-, y, hy1, hy2, he⟩
    · exact Or.inr ⟨8 * g.sc + j, by have := J.hsc; omega, by rw [he, activeA, ctx_off, Nat.add_assoc]⟩
    · exact Or.inl ⟨V.gW, V.wmem, y, Or.inl hy, he⟩
    · obtain ⟨x, hx, ex⟩ := hPvG
      exact Or.inl ⟨x, hx, y, Or.inl hy2, by rw [ex]; exact he⟩
    · obtain ⟨x, hx, ex⟩ := hNG
      exact Or.inl ⟨x, hx, y, Or.inl (by omega), by rw [ex]; exact he⟩
    · obtain ⟨x, hx, ex⟩ := hNG
      exact Or.inl ⟨x, hx, y, Or.inr ⟨hy1, hy2⟩, by rw [ex]; exact he⟩ :
    LW2 (withUserSlot st gPos idx req off) a ∨ ActW a))
  refine mrepL2 hsi hsep (by rw [V.w]) (by rw [V.w]) (fun x hx => V.geo hx) (fun x hx => V.gfX hx)
    (fun x _ => fZ_lk _ _ _ x) h1 Wc (fun x hx => ?_) (fun sc hsc => ?_) rfl rfl
  · -- the words of `fZ x`
    obtain ⟨x', hx', ex1, -, -⟩ := V.geo hx
    have hxS : MS x.metaAddr := by have := metaForm hsi hx'; rw [ex1] at this; exact this
    have hxni : ∀ y, y < 40 → ¬ InImage (x.metaAddr + BitVec.ofNat 64 y) := by
      intro y hy; rw [← ex1]; exact mniW x' hx' y hy
    have hg := h1.2.2.2.1 x hx
    dsimp only [GroupRep] at hg
    obtain ⟨g1, g2, -, g4, g5, -⟩ := hg
    have g1' : U64At s1.mem (x.metaAddr + BitVec.ofNat 64 0) x.prevMeta := by rw [← a0]; exact g1
    by_cases hxg : x.groupId = V.gW.groupId
    · have exg : x = g := V.eq hx hxg
      subst exg
      have ef : fZ (withUserSlot st gPos idx req off) V.gW ri x = { x with prevMeta := 0#64, nextMeta := 0#64 } := by
        unfold fZ; rw [if_pos hxg]
      rw [ef]
      have hc : ∀ k, 24 ≤ k → k < 32 → (x.metaAddr ≠ x.metaAddr ∨ 16 ≤ k) ∧
          (x.metaAddr ≠ cPv (withUserSlot st gPos idx req off) V.gW ri ∨ k < 8 ∨ 16 ≤ k) ∧
          (x.metaAddr ≠ cN (withUserSlot st gPos idx req off) V.gW ri ∨ 8 ≤ k) ∧
          (decide (x.metaAddr = activeHeadMeta st x.sc) = true →
            x.metaAddr ≠ cN (withUserSlot st gPos idx req off) V.gW ri ∨ k < 24 ∨ 32 ≤ k) :=
        fun k h1 h2 => ⟨Or.inr (by omega), Or.inl J.hMP, Or.inl J.hMN, fun _ => Or.inl J.hMN⟩
      exact ⟨(J.wM FR ai).1, (J.wM FR ai).2,
        keepJ J FR ai hxS hxni (o := 24) (by simp [leBytes32]) (fun k h1 h2 => hc k h1 (by simp [leBytes32] at h2; omega)) g4,
        keepJ J FR ai hxS hxni (o := 28) (by simp [leBytes32]) (fun k h1 h2 => hc k (by omega) (by simp [leBytes32] at h2; omega)) g5⟩
    · have ef : fZ (withUserSlot st gPos idx req off) V.gW ri x =
          fixC (cPv (withUserSlot st gPos idx req off) V.gW ri) (cN (withUserSlot st gPos idx req off) V.gW ri)
            (decide (ri = 0)) x := by
        unfold fZ; rw [if_neg hxg]
      rw [ef]
      have hxW : x ∈ (withUserSlot st gPos idx req off).groups := V.memW hx hxg
      have hxM : x.metaAddr ≠ g.metaAddr := by
        intro e
        exact hxg (by rw [nodup_map_inj hmetW hxW V.wmem e])
      refine ⟨?_, ?_, ?_, ?_⟩
      · show U64At _ x.metaAddr (if x.metaAddr = cN (withUserSlot st gPos idx req off) V.gW ri then
          cPv (withUserSlot st gPos idx req off) V.gW ri else x.prevMeta)
        by_cases hN : x.metaAddr = cN (withUserSlot st gPos idx req off) V.gW ri
        · rw [if_pos hN, hN]; exact J.wN FR ai
        · rw [if_neg hN]
          have := keepJ J FR ai hxS hxni (o := 0) (by simp [leBytes64])
            (fun k h1 h2 => by
              simp [leBytes64] at h2
              exact ⟨Or.inl hxM, Or.inr (Or.inl (by omega)), Or.inl hN, fun _ => Or.inl hN⟩) g1'
          rwa [← a0] at this
      · show U64At _ (x.metaAddr + 8#64) (if x.metaAddr = cPv (withUserSlot st gPos idx req off) V.gW ri then
          cN (withUserSlot st gPos idx req off) V.gW ri else x.nextMeta)
        by_cases hP : x.metaAddr = cPv (withUserSlot st gPos idx req off) V.gW ri
        · rw [if_pos hP, hP]; exact J.wP FR ai
        · rw [if_neg hP]
          exact keepJ J FR ai hxS hxni (o := 8) (by simp [leBytes64])
            (fun k h1 h2 => by
              simp [leBytes64] at h2
              exact ⟨Or.inl hxM, Or.inl hP, Or.inr (by omega), fun _ => Or.inr (Or.inl (by omega))⟩) g2
      · show U32At _ (x.metaAddr + 24#64) (if decide (ri = 0) = true ∧
          x.metaAddr = cN (withUserSlot st gPos idx req off) V.gW ri then actM x.activeIdx &&& x.freedMask
          else x.availMask)
        by_cases hc : decide (ri = 0) = true ∧ x.metaAddr = cN (withUserSlot st gPos idx req off) V.gW ri
        · rw [if_pos hc]
          have hA : g.metaAddr = activeHeadMeta st g.sc := hhd.2 (of_decide_eq_true hc.1)
          obtain ⟨e1, e2⟩ := hFR hA x hx hc.2
          rw [e1, e2, hc.2]
          exact (J.wMask FR ai hA).1
        · rw [if_neg hc]
          exact keepJ J FR ai hxS hxni (o := 24) (by simp [leBytes32])
            (fun k h1 h2 => by
              simp [leBytes32] at h2
              refine ⟨Or.inl hxM, Or.inr (Or.inr (by omega)), Or.inr (by omega), fun hd => ?_⟩
              have hA : ri = 0 := hhd.1 (of_decide_eq_true hd)
              exact Or.inl (fun e => hc ⟨decide_eq_true hA, e⟩)) g4
      · show U32At _ (x.metaAddr + 28#64) (if decide (ri = 0) = true ∧
          x.metaAddr = cN (withUserSlot st gPos idx req off) V.gW ri then
          x.freedMask &&& (0#32 - 2#32 <<< x.activeIdx) else x.freedMask)
        by_cases hc : decide (ri = 0) = true ∧ x.metaAddr = cN (withUserSlot st gPos idx req off) V.gW ri
        · rw [if_pos hc]
          have hA : g.metaAddr = activeHeadMeta st g.sc := hhd.2 (of_decide_eq_true hc.1)
          obtain ⟨e1, e2⟩ := hFR hA x hx hc.2
          rw [e1, e2, hc.2]
          exact (J.wMask FR ai hA).2
        · rw [if_neg hc]
          exact keepJ J FR ai hxS hxni (o := 28) (by simp [leBytes32])
            (fun k h1 h2 => by
              simp [leBytes32] at h2
              refine ⟨Or.inl hxM, Or.inr (Or.inr (by omega)), Or.inr (by omega), fun hd => ?_⟩
              have hA : ri = 0 := hhd.1 (of_decide_eq_true hd)
              exact Or.inl (fun e => hc ⟨decide_eq_true hA, e⟩)) g5
  · -- the active heads
    have hY := C.ahmY (Y := stZ st (withUserSlot st gPos idx req off) V.gW ri) rfl
      (fun gid _ => by
        rw [stZ, fmeta_stM (fZ_gid _ _ _) (fZ_meta _ _ _), V.fmetaW]) sc
    show U64At (mJC s1.mem g.metaAddr (cPv (withUserSlot st gPos idx req off) V.gW ri) (cN (withUserSlot st gPos idx req off) V.gW ri) (activeHeadMeta st g.sc) g.sc FR ai) _ (activeHeadMeta (stZ st (withUserSlot st gPos idx req off) V.gW ri) sc)
    rw [hY]
    unfold hdv
    have hact0 := ctx_act h1.1 sc hsc
    by_cases hs : sc = V.gW.sc ∧ ri = 0
    · rw [if_pos hs]
      have hA : g.metaAddr = activeHeadMeta st g.sc := hhd.2 hs.2
      have := J.wA FR ai hA
      have e : sc = g.sc := hs.1
      subst e
      exact this
    · rw [if_neg hs]
      have hAW : activeHeadMeta (withUserSlot st gPos idx req off) sc = activeHeadMeta st sc := by
        rw [ahm_eq, ahm_eq]
        have e : (withUserSlot st gPos idx req off).activeRings = st.activeRings := by rw [V.w]
        rw [e]
        congr 1
        exact Option.map_congr (fun gid _ => V.fmetaW gid)
      rw [hAW]
      refine J.keep FR ai (fun i hi => ?_) hact0
      have hi8 := len8 hi
      rw [ctx_off]
      refine cj_ctx2 J.ni (by omega) (fun hd => ?_) J.hsc
      have hA : ri = 0 := hhd.1 (of_decide_eq_true hd)
      have : sc ≠ g.sc := fun e => hs ⟨e, hA⟩
      omega

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R51
/-!
# q812 `nontrivial_free` (Brief S): the entry facts for `mJC` on the frame's memories

`CI.pvG`, `CI.nG`: the neighbours' groups (other than `y`). `NC.metaRw`: the first 32 bytes of a
group's meta are read-write. `NC.lw2A`: the bytes `LW2 ∨ ActW` may be written. `NC.jcr`: `JCR` on
any memory the frame stores led to. `NC.evC`: `EV` after `mJC`.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

open Q812L2

section
variable {X : MallocngState} {i : Nat} {y : GroupDesc} {ri : Nat}

theorem CI.nbr (C : CI X i y ri) {p : Nat} (hp : p < (cR X y).length) (hne : p ≠ ri) :
    ∃ x ∈ X.groups, x.metaAddr = (cA X y)[p]'(by rw [C.A_len]; exact hp) ∧ x ≠ y ∧
      y.metaAddr ≠ (cA X y)[p]'(by rw [C.A_len]; exact hp) := by
  obtain ⟨x, hx, e1, -⟩ := C.grp (List.getElem_mem hp)
  refine ⟨x, hx, (C.A_get hp hx e1).symm, fun h => hne ?_, fun h => hne ?_⟩
  · subst h
    exact nodup_idx C.ring.1 hp C.hri (e1.symm.trans C.hR.symm)
  · exact ((C.meta_iff C.yl C.hri C.hR.symm hp).1 h).symm

theorem CI.pvG (C : CI X i y ri) :
    ∃ x ∈ X.groups, x.metaAddr = cPv X y ri ∧ x ≠ y ∧ y.metaAddr ≠ cPv X y ri := by
  have hn := C.h2
  have hri := C.hri
  have hA0 : 0 < (cA X y).length := by rw [C.A_len]; omega
  have hp : (ri + (cR X y).length - 1) % (cR X y).length < (cR X y).length := Nat.mod_lt _ (by omega)
  have hne : (ri + (cR X y).length - 1) % (cR X y).length ≠ ri := by
    rcases pred_cases hri with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2] <;> omega
  obtain ⟨x, hx, e, h1, h2⟩ := C.nbr hp hne
  have eP : cPv X y ri = (cA X y)[(ri + (cR X y).length - 1) % (cR X y).length]'(by rw [C.A_len]; exact hp) := by
    show ringPrev (cA X y) ri = _
    rw [ringPrev_get hA0]; simp only [C.A_len]
  rw [eP]
  exact ⟨x, hx, e, h1, h2⟩

theorem CI.nG (C : CI X i y ri) :
    ∃ x ∈ X.groups, x.metaAddr = cN X y ri ∧ x ≠ y ∧ y.metaAddr ≠ cN X y ri := by
  have hn := C.h2
  have hri := C.hri
  have hA0 : 0 < (cA X y).length := by rw [C.A_len]; omega
  have hp : (ri + 1) % (cR X y).length < (cR X y).length := Nat.mod_lt _ (by omega)
  have hne : (ri + 1) % (cR X y).length ≠ ri := by
    rcases mod_cases (x := ri + 1) (m := (cR X y).length) (by omega) (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rw [h2] <;> omega
  obtain ⟨x, hx, e, h1, h2⟩ := C.nbr hp hne
  have eN : cN X y ri = (cA X y)[(ri + 1) % (cR X y).length]'(by rw [C.A_len]; exact hp) := by
    show ringNext (cA X y) ri = _
    rw [ringNext_get hA0]; simp only [C.A_len]
  rw [eN]
  exact ⟨x, hx, e, h1, h2⟩

end

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

/-- A group of the vacated state has a group of `p.st` with the same meta. -/
theorem VD.stOf (V : VD p.st p.gPos p.idx g h3 req off) {x : GroupDesc}
    (hx : x ∈ (withUserSlot p.st p.gPos p.idx req off).groups) :
    ∃ x0 ∈ p.st.groups, x0.metaAddr = x.metaAddr := by
  by_cases h : x.groupId = g.groupId
  · have := nodup_map_inj (si_ids V.hsi) hx V.wmem h
    subst this
    exact ⟨g, V.mem, rfl⟩
  · exact ⟨x, V.memSt hx h, rfl⟩

/-- The first 32 bytes of a group's meta are read-write. -/
theorem NC.metaRw (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool) {x : GroupDesc}
    (hx : x ∈ (withUserSlot p.st p.gPos p.idx req off).groups) {y : Nat} (hy : y < 32) :
    IsRw (s b).mem (x.metaAddr + BitVec.ofNat 64 y) := by
  obtain ⟨x0, hx0, e⟩ := V.stOf hx
  rw [← e]
  have hg := (c.mb b).1.2.2.2.1 x0 hx0
  dsimp only [GroupRep] at hg
  obtain ⟨g1, g2, g3, g4, g5, -⟩ := hg
  by_cases h8 : y < 8
  · have := (g1 y (by simp [leBytes64]; omega)).1; exact this
  · by_cases h16 : y < 16
    · have := (g2 (y - 8) (by simp [leBytes64]; omega)).1
      rw [add_ofNat_add_q837l, show 8 + (y - 8) = y by omega] at this; exact this
    · by_cases h24 : y < 24
      · have := (g3 (y - 16) (by simp [leBytes64]; omega)).1
        rw [add_ofNat_add_q837l, show 16 + (y - 16) = y by omega] at this; exact this
      · by_cases h28 : y < 28
        · have := (g4 (y - 24) (by simp [leBytes32]; omega)).1
          rw [add_ofNat_add_q837l, show 24 + (y - 24) = y by omega] at this; exact this
        · have := (g5 (y - 28) (by simp [leBytes32]; omega)).1
          rw [add_ofNat_add_q837l, show 28 + (y - 28) = y by omega] at this; exact this

/-- The bytes `LW2 ∨ ActW` may be written. -/
theorem NC.lw2A (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool) {a : BitVec 64}
    (ha : LW2 (withUserSlot p.st p.gPos p.idx req off) a ∨ ActW a) :
    MFp p.L p.st p.rs p.fl p.stackLo (s b) a ∧ IsRw (s b).mem a ∧ ¬ FrozenStatic a ∧ ¬ InGot a := by
  rcases ha with ⟨x, hx, y, hy, rfl⟩ | h
  · have hy40 : y < 40 := by omega
    obtain ⟨h1, -, h3'⟩ := c.metaFpX V hx hy40
    exact ⟨Or.inl h1, c.metaRw V b hx (by omega), fun hf => h3' (frozen_image hf),
      fun hg => h3' (frozen_image (Or.inl hg))⟩
  · exact c.lwA V b (Or.inr h)

theorem rwN_meta {m : Memory} {S : BitVec 64} (h : ∀ y, y < 32 → IsRw m (S + BitVec.ofNat 64 y)) {o n : Nat}
    (ho : o + n ≤ 32) : Q772.RwN m (S + BitVec.ofNat 64 o) n :=
  fun i hi => by rw [add_ofNat_add_q837l]; exact h _ (by omega)

/-- `JCR` on any memory the frame stores led to. -/
theorem NC.jcr (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) {ri : Nat}
    (C : CI (withUserSlot p.st p.gPos p.idx req off) p.gPos V.gW ri) (b : Bool) {m0 : Memory}
    (hW : Q772.Wrote (Win (s false).sp 0x20) (s b).mem m0) :
    JCR m0 g.metaAddr (cPv (withUserSlot p.st p.gPos p.idx req off) V.gW ri)
      (cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (activeHeadMeta p.st g.sc) g.sc := by
  have hsi := V.hsi
  obtain ⟨xP, hxP, eP, -, hMP⟩ := C.pvG
  obtain ⟨xN, hxN, eN, -, hMN⟩ := C.nG
  have hrw : ∀ x ∈ (withUserSlot p.st p.gPos p.idx req off).groups, ∀ y, y < 32 →
      IsRw m0 (x.metaAddr + BitVec.ofNat 64 y) :=
    fun x hx y hy => hW.isRw_q837l (c.metaRw V b hx hy)
  have hsc : g.sc < 48 := C.h48
  refine ⟨?_, ?_, ?_, hMP, hMN, hsc, ?_, ?_, ?_, ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, ?_⟩
  · have := metaForm hsi V.wmem; exact this
  · rw [← eP]; exact metaForm hsi hxP
  · rw [← eN]; exact metaForm hsi hxN
  · rw [← eP]; exact rwN_meta (hrw xP hxP) (o := 8) (by omega)
  · rw [← eN, a0 xN.metaAddr]; exact rwN_meta (hrw xN hxN) (o := 0) (by omega)
  · rw [a0 g.metaAddr]; exact rwN_meta (hrw V.gW V.wmem) (o := 0) (by omega)
  · exact rwN_meta (hrw V.gW V.wmem) (o := 8) (by omega)
  · exact fun i hi => hW.isRw_q837l ((c.actS b hsc) i (by simp [leBytes64]; omega)).1
  · rw [← eN]; exact rwN_meta (hrw xN hxN) (o := 24) (by omega)
  · rw [← eN]; exact rwN_meta (hrw xN hxN) (o := 28) (by omega)
  · rintro S (rfl | rfl | rfl) y hy
    · exact (c.metaFpX V V.wmem hy).2.2
    · rw [← eP]; exact (c.metaFpX V hxP hy).2.2
    · rw [← eN]; exact (c.metaFpX V hxN hy).2.2

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R52
/-!
# q812 `nontrivial_free` (Brief S): `NC.postOC`, TailH.hPost for `next ∉ {0, m}`

The model `postC` (with `usage[sc] := Vv`, `seqN`, `usL`) after `gE (mJC …)`: MRep in two steps
(`VD.mrepMid` for `mJC`, `VD.mrepC` for `gE`), `postCp` for the other clauses, the frame on top.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

open Q812L2

theorem mJC_congr {m₁ m₂ : Memory} {a : BitVec 64} (h : m₁.read8 a = m₂.read8 a) (M Pv N AH : BitVec 64)
    (sc : Nat) (FR : BitVec 32) (ai : Nat) :
    (mJC m₁ M Pv N AH sc FR ai).read8 a = (mJC m₂ M Pv N AH sc FR ai).read8 a := by
  have h2 : (mD1 m₁ Pv N).read8 a = (mD1 m₂ Pv N).read8 a := by
    unfold mD1; exact rd_w64_congr (rd_w64_congr h _ _) _ _
  have h3 : (mDq m₁ M Pv N AH sc).read8 a = (mDq m₂ M Pv N AH sc).read8 a := by
    unfold mDq
    refine rd_w64_congr (rd_w64_congr ?_ _ _) _ _
    split
    · exact rd_w64_congr h2 _ _
    · exact h2
  unfold mJC
  split
  · unfold mAct; exact rd_w32_congr (rd_w32_congr h3 _ _) _ _
  · exact h3

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R53
/-!
# q812 `nontrivial_free` (Brief S): the activated group's header byte is public

`top_notMeta`: a top-group byte is in no `meta_area`. `NC.hdrPub`: the byte at `x.groupAddr + 8` of a
group of `W` is in a top group, off the image, and not secret after the call (neither live, nor
`others`, nor stack). `NC.hdrEq`: it reads the same in both runs' frame memories. `NC.hdrCJ`: `mJC`
does not write it.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

open Q812L2

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

theorem NC.hdrPub (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) {x : GroupDesc}
    (hx : x ∈ (withUserSlot p.st p.gPos p.idx req off).groups) :
    InTopGroup (withUserSlot p.st p.gPos p.idx req off) (x.groupAddr + 8#64) ∧
      ¬ InImage (x.groupAddr + 8#64) ∧ ¬ (nSecOut p (s false)).mem (x.groupAddr + 8#64) := by
  have F := gfacts (si_wf V.hsi x hx)
  have hy : 8 < fpLen x := by have := F.fp; omega
  have hn : NIX x 8 := fun k hk o r _ h => by omega
  have hsep := c.msepW V
  obtain ⟨hnl, htop⟩ := frame_noLive V.hsi hsep (V.mabsW (c.mb false).2.2.1) hx hy hn
  have hR := hsep.1 _ (Or.inl htop)
  have hno : ¬ env.others (x.groupAddr + BitVec.ofNat 64 8) := hR.2.2.1
  refine ⟨htop, hR.2.2.2, ?_⟩
  rintro (hs | hb)
  · rcases (c.sec false).1 _ hs with hl | ho
    · obtain ⟨e, he, hr⟩ := hl
      exact hnl ⟨e, List.mem_append_left _ he, hr⟩
    · exact hno ho
  · exact hno ((c.sec false).2.2 _ hb)

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R54
/-!
# q812 `nontrivial_free` (Brief S): `JCH` for `next ∉ {0, m}`

`DQ`: the bytes `mDq` writes (`mJC` without the activation's mask stores). `JCR.wDq`, `JCR.wAq`
(`active[sc] = N` after the dequeue), `kmm`/`kimg` (a store to a meta word or an image word keeps
another's bytes), `VD.ahmW`. `NC.jch`: every `JCH` field on the frame memories.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

open Q812L2

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

/-- The activated group is a group of `st` other than `g`. -/
theorem NC.nSt (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) {ri : Nat}
    (C : CI (withUserSlot p.st p.gPos p.idx req off) p.gPos V.gW ri) {xN : GroupDesc}
    (hxN : xN ∈ (withUserSlot p.st p.gPos p.idx req off).groups)
    (eN : xN.metaAddr = cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri) :
    xN ∈ p.st.groups ∧ xN.groupId ≠ g.groupId := by
  have hMN : g.metaAddr ≠ cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri := (c.jcr V C false
    (Q772.Wrote.refl _ _)).hMN
  have hne : xN.groupId ≠ g.groupId := fun h => by
    have := V.idW hxN h
    subst this
    exact hMN eN
  exact ⟨V.memSt hxN hne, hne⟩

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_R55
/-!
# q812 `nontrivial_free` (Brief S): `NC.tailOC` and the obligation `OC` (`next ∉ {0, m}`)

`NC.jcWords`: the words the tail reads, on the frame memory after `mJC`. `NC.hFRc`: the activated
group's masks and active index as `postOC` needs them. `NC.tailOC`: `TailH`. `oc_all`: `OC k`.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

open Q812L2

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

/-- The words the tail reads, on the frame memory after `mJC`. -/
theorem NC.jcWords (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) {ri : Nat}
    (C : CI (withUserSlot p.st p.gPos p.idx req off) p.gPos V.gW ri) (FR : BitVec 32) (ai : Nat) (b : Bool) :
    let m0 := mJC (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr
      (cPv (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri)
      (activeHeadMeta p.st g.sc) g.sc FR ai
    U64At m0 (g.metaAddr + 32#64) (Q812C.zF g) ∧
    BytesAt m0 (mallocCtxAddr + 0x390#64) [p.st.seq] ∧
    U64At m0 (g.metaAddr + 16#64) g.groupAddr ∧
    U64At m0 (mallocCtxAddr + BitVec.ofNat 64 0x10) (p.st.freeMetaRing.headD 0#64) ∧
    (p.st.freeMetaRing.headD 0#64 ≠ 0#64 →
      U64At m0 (p.st.freeMetaRing.headD 0#64) (ringPrev p.st.freeMetaRing 0)) := by
  intro m0
  have hsc : g.sc < 48 := C.h48
  have WF := c.frw V b
  have J := c.jcr V C b WF
  obtain ⟨xP, hxP, eP, -, -⟩ := C.pvG
  obtain ⟨xN, hxN, eN, -, -⟩ := C.nG
  obtain ⟨Fms, Mms, MF, Fnd, Fnz⟩ := V.fq
  have hrep := (c.mb b).1
  have kC : ∀ {o : Nat} {bs : List (BitVec 8)}, o + bs.length ≤ 0x3a0 →
      (o + bs.length ≤ 0x50 + 8 * g.sc ∨ 0x50 + 8 * g.sc + 8 ≤ o) →
      BytesAt (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) (mallocCtxAddr + BitVec.ofNat 64 o) bs →
      BytesAt m0 (mallocCtxAddr + BitVec.ofNat 64 o) bs :=
    fun ho hn h => J.keep FR ai (fun i hi => by
      rw [ctx_off]; exact cj_ctx J.ni (by omega) (by omega) hsc) h
  have hz : U64At m0 (g.metaAddr + 32#64) (Q812C.zF g) :=
    keepJ J _ _ J.hM (J.ni _ (Or.inl rfl)) (o := 32) (by simp [leBytes64])
      (fun k h1 h2 => ⟨Or.inr (by omega), Or.inr (Or.inr (by omega)), Or.inr (by omega),
        fun _ => Or.inr (Or.inr (by simp [leBytes64] at h2; omega))⟩) (c.meta V b).1
  have hseq0 : BytesAt (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) (mallocCtxAddr + 0x390#64)
      [p.st.seq] :=
    bytesAt_wr WF (fun i hi => by
      simp at hi; subst hi; rw [BitVec.add_zero]
      exact c.ewWin V b (Or.inr ⟨0x390, Or.inr (Or.inr rfl), rfl⟩)) hrep.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hseq : BytesAt m0 (mallocCtxAddr + 0x390#64) [p.st.seq] := by
    rw [c390] at hseq0 ⊢
    exact kC (by simp) (by simp; omega) hseq0
  have hgr := hrep.2.2.2.1 g V.mem
  have hg0 : U64At (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) (g.metaAddr + 16#64) g.groupAddr :=
    bytesAt_wr WF (fun i hi => c.metaWin' V 16 (n := 8) (by omega) i (by simpa [leBytes64] using hi))
      hgr.2.2.1
  have hg : U64At m0 (g.metaAddr + 16#64) g.groupAddr :=
    keepJ J _ _ J.hM (J.ni _ (Or.inl rfl)) (o := 16) (by simp [leBytes64])
      (fun k h1 h2 => ⟨Or.inr (by omega), Or.inr (Or.inr (by omega)), Or.inl J.hMN,
        fun _ => Or.inl J.hMN⟩) hg0
  have e10 : mallocCtxAddr + 0x10#64 = mallocCtxAddr + BitVec.ofNat 64 0x10 := rfl
  have hh0 : U64At m0 (mallocCtxAddr + BitVec.ofNat 64 0x10) (p.st.freeMetaRing.headD 0#64) := by
    have := hrep.1.2.2.2.1
    rw [e10] at this
    exact kC (by simp [leBytes64]) (by simp [leBytes64]; omega) (c.ctx64 V b (by omega) this)
  have hw0 : p.st.freeMetaRing.headD 0#64 ≠ 0#64 →
      U64At m0 (p.st.freeMetaRing.headD 0#64) (ringPrev p.st.freeMetaRing 0) := by
    intro hH
    have hl := headD_ne_nil hH
    have hw := (hrep.2.2.1 0 hl).1
    rw [getElem0_headD hl] at hw
    have hHX : p.st.freeMetaRing.headD 0#64 ∈ (withUserSlot p.st p.gPos p.idx req off).freeMetaRing := by
      rw [V.eF]; exact (head_last_mem hH).2
    have hw1 : U64At (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) (p.st.freeMetaRing.headD 0#64)
        (ringPrev p.st.freeMetaRing 0) :=
      bytesAt_wr WF (fun i hi => c.ewWin V b (Or.inl (Or.inr ⟨_, hHX, i, by simp [leBytes64] at hi; omega, rfl⟩))) hw
    have hfn := si_fnm V.hsi _ hHX
    have hfM : p.st.freeMetaRing.headD 0#64 ≠ g.metaAddr := fun e' => hfn (List.mem_map.2 ⟨V.gW, V.wmem, e'.symm⟩)
    have hfP : p.st.freeMetaRing.headD 0#64 ≠ cPv (withUserSlot p.st p.gPos p.idx req off) V.gW ri :=
      fun e' => hfn (List.mem_map.2 ⟨xP, hxP, eP.trans e'.symm⟩)
    have hfN : p.st.freeMetaRing.headD 0#64 ≠ cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri :=
      fun e' => hfn (List.mem_map.2 ⟨xN, hxN, eN.trans e'.symm⟩)
    refine J.keep FR ai (fun k hk => ?_) hw1
    have hk' : k < 8 := by simp [leBytes64] at hk; omega
    have e0 : p.st.freeMetaRing.headD 0#64 + BitVec.ofNat 64 k =
        p.st.freeMetaRing.headD 0#64 + BitVec.ofNat 64 (0 + k) := by simp
    rw [e0]
    exact cj_meta hsc J.hM J.hPv J.hN (Fms _ hHX) (by omega)
      (hw_img V.hsi (c.msepW V) ⟨V.gW, V.wmem, rfl⟩ (Or.inr ⟨_, hHX, 0 + k, by omega, rfl⟩))
      (Or.inl hfM) (Or.inl hfP) (Or.inl hfN) (fun _ => Or.inl hfN)
  exact ⟨hz, hseq, hg, hh0, hw0⟩

/-- The activated group's masks and active index, for `postOC`. -/
theorem NC.hFRc (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) {ri : Nat}
    (C : CI (withUserSlot p.st p.gPos p.idx req off) p.gPos V.gW ri) {xN : GroupDesc}
    (hxN : xN ∈ (withUserSlot p.st p.gPos p.idx req off).groups)
    (eN : xN.metaAddr = cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri) :
    ∀ x ∈ p.st.groups, x.metaAddr = cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri →
      x.freedMask = xN.freedMask ∧
      x.activeIdx = ((nM (s false) ((s false).sp + 0xffffffffffffffe0#64)).read8 (xN.groupAddr + 8#64)).toNat % 32 := by
  intro x hx ex
  have hMN : g.metaAddr ≠ cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri :=
    (c.jcr V C false (Q772.Wrote.refl _ _)).hMN
  have hne : x.groupId ≠ g.groupId := fun h => by
    have := V.eq hx h
    subst this
    exact hMN ex
  have hxW := V.memW hx hne
  have := V.metaInj hxW hxN (ex.trans eN.symm)
  subst this
  refine ⟨rfl, ?_⟩
  obtain ⟨hxS, -⟩ := c.nSt V C hxN eN
  have hno : ¬ env.others (x.groupAddr + 8#64) :=
    ((c.msepW V).1 _ (Or.inl (c.hdrPub V hxN).1)).2.2.1
  have e : (nM (s false) ((s false).sp + 0xffffffffffffffe0#64)).read8 (x.groupAddr + 8#64) =
      (s false).mem.read8 (x.groupAddr + 8#64) :=
    (c.frw V false).rd _ (fun hw => hno ((c.win V).2 false _ hw).2.2.2)
  rw [e]
  have hgr := (c.mb false).1.2.2.2.1 x hxS
  have hwf := si_wf V.hsi x hxN
  have hli : x.lastIdx < 32 := hwf.2.2.2.2.2.1
  have hai : x.activeIdx ≤ x.lastIdx := hwf.2.2.2.2.2.2.1
  exact (and1f _ (by omega) hgr.2.2.2.2.2.2.2.2.1).symm

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_N1
/-!
# q812 `nontrivial_free` (Brief S): the nested case, a stand-in for the freed child

The models of `free_group` (`stE`, `stD`, `stC`, with `siE`, `siD`, `CI.si`) need the freed group to
have no parent. For a nested group `y` (in slot `pidx` of its parent `pid`) we apply them to `fkS X …`:
`X` with `y` replaced by a stand-in `fakeG y A f` (its own mapping, two slots, slot 0 a user block of
size 0, the same id, meta, class, links) and the parent's slot `pidx` turned into a user block of size
0 (`rqG`). The models erase `y` anyway; this file proves `GroupWf` of the stand-in.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Q812NF

theorem scs_le : ∀ sc, sc < 48 → sizeClassStride sc ≤ 131056 := by decide

theorem scs_ge : ∀ sc, sc < 48 → 16 ≤ sizeClassStride sc := by decide

theorem fake_stride (y : GroupDesc) (A : Nat) (f : BitVec 32) (h48 : y.sc < 48) :
    (fakeG y A f).stride = sizeClassStride y.sc := by
  simp [fakeG, GroupDesc.stride, groupStride, h48]

theorem fake_ids (y : GroupDesc) (A : Nat) (f : BitVec 32) :
    userAllocIds (fakeG y A f) = if f = 0#32 then [A, A + 1] else [A] := by
  unfold userAllocIds fakeG
  by_cases hf : f = 0#32 <;> simp [hf]

/-- `GroupWf` of the stand-in in any state with `y`'s `nextGroupId` and `meta_area`s, the ids `A`,
`A + 1` below `nextAllocId`. -/
theorem fake_wf {X Y : MallocngState} {y : GroupDesc} (hwf : GroupWf X y) (h48 : y.sc < 48)
    {A : Nat} {f : BitVec 32} (hf : f = 0#32 ∨ f = 2#32) (hng : Y.nextGroupId = X.nextGroupId)
    (hma : Y.metaAreas = X.metaAreas) (hA : A + 1 < Y.nextAllocId) :
    GroupWf Y (fakeG y A f) := by
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19,
    d20, d21, d22, d23, d24⟩ := hwf
  have hs := fake_stride y A f h48
  have hle := scs_le _ h48
  have hge := scs_ge _ h48
  have hf4 : f.toNat < 4 := by rcases hf with rfl | rfl <;> decide
  refine ⟨by rw [hng]; exact d1, d2, by rw [hma]; exact d3, by simp [fakeG], by simp [fakeG],
    by simp [fakeG], by simp [fakeG], d8, Or.inl h48, fun h => absurd h (by simp [fakeG, MMAP_SC]; omega), by simp [fakeG],
    fun _ => ?_, fun h => by simp [fakeG] at h, fun _ _ => ?_, Or.inl ?_, ?_, by simp [fakeG],
    by simp [fakeG], by simp [fakeG], by simp [fakeG], by simp [fakeG]; omega,
    fun j h1 h2 => by simp [fakeG] at h1 h2; omega, fun _ h => by simp [fakeG] at h, ?_⟩
  · refine ⟨rfl, by simp [fakeG, PURE_MMAP_MIN_ADDR], by simp [fakeG], ?_, by
      simp [fakeG, PURE_USER_VA_LIMIT]⟩
    rw [hs]; simp [fakeG]; omega
  · rw [hs]; exact Nat.le_refl _
  · rw [hs]; simp [fakeG]; omega
  · show ((fakeG y A f).sc < 48 → _) ∧ _
    simpa [fakeG] using d16
  · intro j hj
    have hl : (fakeG y A f).slots.length = 2 := by simp [fakeG]
    have hj2 : j < 2 := by rw [← hl]; exact hj
    have hlt : 4 ≤ (fakeG y A f).stride := by rw [hs]; omega
    have hsc63 : (fakeG y A f).sc ≠ MMAP_SC := by simp [fakeG, MMAP_SC]; omega
    rcases Nat.lt_or_ge j 1 with h0 | h1
    · have : j = 0 := by omega
      subst this
      have hb : ((0#32 ||| f).getLsbD 0 || decide (1 < 0)) = false := by
        rcases hf with rfl | rfl <;> decide
      simp only [fakeG, List.getElem_cons_zero]
      refine ⟨hb, by omega, by omega, by simpa [fakeG] using hlt, fun h => by
        simp [MMAP_THRESHOLD] at h, fun h => absurd h (by simpa [fakeG] using hsc63)⟩
    · have : j = 1 := by omega
      subst this
      rcases hf with rfl | rfl
      · simp only [fakeG, List.getElem_cons_succ, List.getElem_cons_zero, if_pos rfl]
        refine ⟨by decide, by omega, by omega, by simpa [fakeG] using hlt, fun h => by
          simp [MMAP_THRESHOLD] at h, fun h => absurd h (by simpa [fakeG] using hsc63)⟩
      · simp only [fakeG, List.getElem_cons_succ, List.getElem_cons_zero,
          if_neg (show (2#32 : BitVec 32) ≠ 0#32 by decide)]
        decide

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_N2
/-!
# q812 `nontrivial_free` (Brief S): the nested case, `StateInv` of the stand-in state

`fkS X y A f pid pidx PA N`: `X` with the nested group `y` replaced by `fakeG y A f` and slot `pidx` of
its parent `pid` turned into the user block `PA` of size 0 (`rqG`), `nextAllocId := N`.
`FK.si`: `StateInv` of it, from `StateInv X` (`FK`), fresh ids `PA < A`, `A + 1 < N` (every other id
below `PA`), and `f` matching `y`'s place on its ring (`0` off the ring, `≠ 0` past its head).
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Q812NF

/-! ## Lists -/

theorem nodup_flatMap_of {α β : Type} (f : α → List β) :
    ∀ (l : List α), (∀ x ∈ l, (f x).Nodup) →
      l.Pairwise (fun a b => ∀ z, z ∈ f a → z ∉ f b) → (l.flatMap f).Nodup
  | [], _, _ => List.nodup_nil
  | x :: l, h1, h2 => by
    rw [List.flatMap_cons, List.nodup_append]
    rw [List.pairwise_cons] at h2
    refine ⟨h1 x (by simp), nodup_flatMap_of f l (fun y hy => h1 y (by simp [hy])) h2.2,
      fun a ha b hb e => ?_⟩
    subst e
    obtain ⟨y, hy, hay⟩ := List.mem_flatMap.1 hb
    exact h2.1 y hy a ha hay

theorem flatMap_nodup_parts {α β : Type} (f : α → List β) :
    ∀ (l : List α), (l.flatMap f).Nodup →
      (∀ x ∈ l, (f x).Nodup) ∧ l.Pairwise (fun a b => ∀ z, z ∈ f a → z ∉ f b)
  | [], _ => ⟨fun _ h => by simp at h, List.Pairwise.nil⟩
  | x :: l, h => by
    rw [List.flatMap_cons, List.nodup_append] at h
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨i1, i2⟩ := flatMap_nodup_parts f l h2
    refine ⟨fun y hy => ?_, List.pairwise_cons.2 ⟨fun y hy z hz hzy => ?_, i2⟩⟩
    · rcases List.mem_cons.1 hy with rfl | hy
      · exact h1
      · exact i1 y hy
    · exact h3 z hz z (List.mem_flatMap.2 ⟨y, hy, hzy⟩) rfl

theorem nodup_filterMap_set {α β : Type} (φ : α → Option β) :
    ∀ (l : List α) (i : Nat) (a : α) (v : β) (hi : i < l.length), (l.filterMap φ).Nodup →
      φ (l[i]) = none → φ a = some v → v ∉ l.filterMap φ → ((l.set i a).filterMap φ).Nodup
  | [], _, _, _, hi, _, _, _, _ => by simp at hi
  | x :: l, 0, a, v, hi, h, hx, ha, hv => by
    simp only [List.set_cons_zero, List.filterMap_cons, ha]
    simp only [List.getElem_cons_zero] at hx
    simp only [List.filterMap_cons, hx] at h hv ⊢
    exact List.nodup_cons.2 ⟨hv, h⟩
  | x :: l, i + 1, a, v, hi, h, hx, ha, hv => by
    simp only [List.set_cons_succ, List.filterMap_cons]
    simp only [List.getElem_cons_succ] at hx
    cases hφ : φ x with
    | none =>
      simp only [List.filterMap_cons, hφ] at h hv
      exact nodup_filterMap_set φ l i a v (by simp at hi; omega) h hx ha hv
    | some w =>
      simp only [List.filterMap_cons, hφ] at h hv
      rw [List.nodup_cons] at h ⊢
      refine ⟨fun hw => ?_, nodup_filterMap_set φ l i a v (by simp at hi; omega) h.2 hx ha
        (fun h' => hv (List.mem_cons_of_mem _ h'))⟩
      obtain ⟨y, hy, hyw⟩ := List.mem_filterMap.1 hw
      rcases List.mem_or_eq_of_mem_set hy with hy | rfl
      · exact h.1 (List.mem_filterMap.2 ⟨y, hy, hyw⟩)
      · rw [ha] at hyw
        cases hyw
        exact hv (List.mem_cons_self ..)

theorem mem_filterMap_set {α β : Type} {φ : α → Option β} {l : List α} {i : Nat} {a : α} {z : β}
    (h : z ∈ (l.set i a).filterMap φ) : z ∈ l.filterMap φ ∨ φ a = some z := by
  obtain ⟨y, hy, hyz⟩ := List.mem_filterMap.1 h
  rcases List.mem_or_eq_of_mem_set hy with hy | rfl
  · exact Or.inl (List.mem_filterMap.2 ⟨y, hy, hyz⟩)
  · exact Or.inr hyz

theorem find_congr' {α : Type} {p q : α → Bool} :
    ∀ (l : List α), (∀ x ∈ l, p x = q x) → l.find? p = l.find? q
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.find?_cons, h x (by simp)]
    rw [find_congr' l (fun y hy => h y (by simp [hy]))]

/-! ## The stand-in state -/

section
variable {X : MallocngState} {y pg : GroupDesc} {pidx preq poff : Nat} {A : Nat} {f : BitVec 32}
  {PA N : Nat}

theorem FK.eqy (K : FK X y pg pidx preq poff) {x : GroupDesc} (hx : x ∈ X.groups)
    (h : x.groupId = y.groupId) : x = y := nodup_map_inj (si_ids K.hsi) hx K.hy h

theorem FK.eqp (K : FK X y pg pidx preq poff) {x : GroupDesc} (hx : x ∈ X.groups)
    (h : x.groupId = pg.groupId) : x = pg := nodup_map_inj (si_ids K.hsi) hx K.hpg h

theorem FK.pne (K : FK X y pg pidx preq poff) : pg.groupId ≠ y.groupId := by
  intro e
  have := K.eqy K.hpg e
  subst this
  exact K.hns pidx K.hpi _ _ _ K.hpsl

theorem fk_y (A : Nat) (f : BitVec 32) (pid pidx PA : Nat) :
    fkG y A f pid pidx PA y = fakeG y A f := by simp [fkG]

theorem fk_ne {x : GroupDesc} (h : x.groupId ≠ y.groupId) (A : Nat) (f : BitVec 32) (pid pidx PA : Nat) :
    fkG y A f pid pidx PA x = rqG pid pidx (.userAlloc PA 0 0) x := by simp [fkG, h]

/-- Fields every group keeps. -/
theorem FK.keep (K : FK X y pg pidx preq poff) {x : GroupDesc} (hx : x ∈ X.groups) (pid : Nat) :
    let z := fkG y A f pid pidx PA x
    z.groupId = x.groupId ∧ z.metaAddr = x.metaAddr ∧ z.sc = x.sc ∧ z.prevMeta = x.prevMeta ∧
      z.nextMeta = x.nextMeta ∧ z.nestingDepth = x.nestingDepth := by
  by_cases h : x.groupId = y.groupId
  · have := K.eqy hx h
    subst this
    simp [fkG, fakeG]
  · simp [fk_ne h, rqG]

theorem FK.ids (K : FK X y pg pidx preq poff) (pid : Nat) :
    (X.groups.map (fkG y A f pid pidx PA)).map GroupDesc.groupId = X.groups.map GroupDesc.groupId := by
  rw [List.map_map]; exact List.map_congr_left (fun x hx => (K.keep (A := A) (f := f) (PA := PA) hx pid).1)

theorem FK.metas (K : FK X y pg pidx preq poff) (pid : Nat) :
    (X.groups.map (fkG y A f pid pidx PA)).map GroupDesc.metaAddr = X.groups.map GroupDesc.metaAddr := by
  rw [List.map_map]
  exact List.map_congr_left (fun x hx => (K.keep (A := A) (f := f) (PA := PA) hx pid).2.1)

theorem FK.fme (K : FK X y pg pidx preq poff) (pid i : Nat) :
    fmeta (fkS X y A f pid pidx PA N) i = fmeta X i := by
  unfold fmeta
  show (match (X.groups.map (fkG y A f pid pidx PA)).find? (fun x => x.groupId == i) with
      | some x => x.metaAddr
      | none => 0#64) = _
  rw [List.find?_map]
  have : ((fun x : GroupDesc => x.groupId == i) ∘ fkG y A f pid pidx PA) =
      (fun x => (fkG y A f pid pidx PA x).groupId == i) := rfl
  rw [this]
  have hc : X.groups.find? (fun x => (fkG y A f pid pidx PA x).groupId == i) =
      X.groups.find? (fun x => x.groupId == i) := by
    refine find_congr' _ (fun x hx => ?_)
    rw [(K.keep (A := A) (f := f) (PA := PA) hx pid).1]
  rw [hc]
  cases hf : X.groups.find? (fun x => x.groupId == i) with
  | none => rfl
  | some x =>
    have hx := List.mem_of_find?_eq_some hf
    exact (K.keep (A := A) (f := f) (PA := PA) hx pid).2.1

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_N3
/-!
# q812 `nontrivial_free` (Brief S): the nested case, `StateInv` of the stand-in state

`FK.wfx`: `GroupWf` of every group but the stand-in; `FK.si`: `StateInv (fkS X y A f pid pidx PA N)`.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Q812NF

section
variable {X : MallocngState} {y pg : GroupDesc} {pidx preq poff : Nat} {A : Nat} {f : BitVec 32}
  {PA N : Nat}

theorem FK.wfx (K : FK X y pg pidx preq poff) (hPN : PA < N) (hXN : X.nextAllocId ≤ N)
    {x : GroupDesc} (hx : x ∈ X.groups) (hxy : x.groupId ≠ y.groupId) :
    GroupWf (fkS X y A f pg.groupId pidx PA N) (rqG pg.groupId pidx (.userAlloc PA 0 0) x) := by
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19,
    d20, d21, d22, d23, d24⟩ := si_wf K.hsi x hx
  refine ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16,
    by rw [rqG_len]; exact d17, d18, d19, d20, d21, d22, ?_, ?_⟩
  · intro h1 h2 g2 hg2 h3 h4
    obtain ⟨x2, hx2, rfl⟩ := List.mem_map.1 hg2
    by_cases h2y : x2.groupId = y.groupId
    · have := K.eqy hx2 h2y
      subst this
      rw [fk_y] at h4
      simp [fakeG] at h4
    · rw [fk_ne h2y] at h3 h4 ⊢
      exact d23 h1 h2 x2 hx2 h3 h4
  · intro j hj
    show SC _ _ j _ _
    rw [rqG_get]
    by_cases hc : x.groupId = pg.groupId ∧ pidx = j
    · rw [if_pos hc]
      obtain ⟨h1, rfl⟩ := hc
      have := K.eqp hx h1
      subst this
      have h0 := sc_of (si_wf K.hsi _ K.hpg) _ K.hpi
      rw [K.hpsl] at h0
      obtain ⟨a1, a2, a3, a4, -⟩ := h0
      refine ⟨a1, hPN, by omega, ?_, fun h => by unfold MMAP_THRESHOLD at h; omega,
        fun h => by simp only [rqG] at h; unfold MMAP_SC at h; omega⟩
      show 16 * 0 + 0 + 4 ≤ x.stride
      omega
    · rw [if_neg hc]
      have h0 := sc_of (si_wf K.hsi x hx) j (by rw [rqG_len] at hj; exact hj)
      unfold SC at h0 ⊢
      generalize x.slots[j]'(by rw [rqG_len] at hj; exact hj) = sl at h0 ⊢
      cases sl with
      | free _ => exact h0
      | userAlloc aid r o =>
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h0
        exact ⟨a1, Nat.lt_of_lt_of_le a2 hXN, a3, a4, a5, a6⟩
      | nestedGroup cid pr o =>
        obtain ⟨a1, a2, a3, a4, cg, hcg, e1, e2, e3, e4, e5, e6, e7⟩ := h0
        have hcy : cg.groupId ≠ y.groupId := by
          intro e
          have := K.eqy hcg e
          subst this
          rw [K.hps] at e4
          simp only [Option.some.injEq, Prod.mk.injEq] at e4
          exact hc ⟨e4.1.symm, e4.2⟩
        refine ⟨a1, a2, a3, a4, fkG y A f pg.groupId pidx PA cg, List.mem_map_of_mem hcg, ?_⟩
        rw [fk_ne hcy]
        exact ⟨e1, e2, e3, e4, e5, e6, e7⟩

theorem FK.memIds (K : FK X y pg pidx preq poff) {x : GroupDesc} (hx : x ∈ X.groups) {z : Nat}
    (hz : z ∈ userAllocIds (fkG y A f pg.groupId pidx PA x)) :
    (x.groupId = y.groupId ∧ A ≤ z) ∨
      (x.groupId ≠ y.groupId ∧ (z ∈ userAllocIds x ∨ (x.groupId = pg.groupId ∧ z = PA))) := by
  by_cases hxy : x.groupId = y.groupId
  · have := K.eqy hx hxy
    subst this
    rw [fk_y, fake_ids] at hz
    left
    refine ⟨rfl, ?_⟩
    split at hz <;> simp at hz <;> omega
  · right
    refine ⟨hxy, ?_⟩
    rw [fk_ne hxy] at hz
    by_cases hp : x.groupId = pg.groupId
    · unfold userAllocIds at hz
      simp only [rqG, hp, if_true] at hz
      rcases mem_filterMap_set hz with h | h
      · exact Or.inl h
      · simp at h; exact Or.inr ⟨hp, h.symm⟩
    · unfold userAllocIds at hz
      simp only [rqG, hp, if_false] at hz
      exact Or.inl hz

theorem FK.si (K : FK X y pg pidx preq poff) (hf : f = 0#32 ∨ f = 2#32)
    (hPA : PA < A) (hAN : A + 1 < N) (hXN : X.nextAllocId ≤ N)
    (hids : ∀ x ∈ X.groups, x.groupId ≠ y.groupId → ∀ a ∈ userAllocIds x, a < PA)
    (hon : (∀ (hsc : y.sc < X.activeRings.length), y.groupId ∉ X.activeRings[y.sc]'hsc) → f = 0#32)
    (hnh : ∀ sc (hsc : sc < X.activeRings.length), y.groupId ∈ (X.activeRings[sc]'hsc).drop 1 →
      f ≠ 0#32) :
    StateInv (fkS X y A f pg.groupId pidx PA N) := by
  have hsi := K.hsi
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20, c21, c22, c23, c24, c25, c26, c27, c28⟩ := hsi
  have hid := K.ids (A := A) (f := f) (PA := PA) pg.groupId
  have hma := K.metas (A := A) (f := f) (PA := PA) pg.groupId
  refine ⟨c1, c2, c3, c4, c5, c6, ?_, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    obtain ⟨d1, d2, d3, d4, d5, d6, d7⟩ := c7 h0
    exact ⟨d1, d2, d3, d4, d5, by show X.groups.map _ = []; rw [d6]; rfl, d7⟩
  · show ((X.groups.map (fkG y A f pg.groupId pidx PA)).map GroupDesc.groupId).Nodup
    rw [hid]; exact c21
  · show ((X.groups.map (fkG y A f pg.groupId pidx PA)).map GroupDesc.metaAddr).Nodup
    rw [hma]; exact c22
  · intro m hm
    show m ∉ (X.groups.map (fkG y A f pg.groupId pidx PA)).map GroupDesc.metaAddr
    rw [hma]; exact c23 m hm
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
    by_cases hxy : x.groupId = y.groupId
    · have := K.eqy hx hxy
      subst this
      rw [fk_y]
      exact fake_wf (si_wf K.hsi _ K.hy) K.h48 hf rfl rfl hAN
    · rw [fk_ne hxy]
      exact K.wfx (by omega) hXN hx hxy
  · intro z hz pid' pidx' hps'
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
    by_cases hxy : x.groupId = y.groupId
    · have := K.eqy hx hxy
      subst this
      rw [fk_y] at hps'
      simp [fakeG] at hps'
    · rw [fk_ne hxy] at hps' ⊢
      obtain ⟨pg2, hpg2, hpid, hpi2, preq2, poff2, hpsl2⟩ := c25 x hx pid' pidx' hps'
      have hp2y : pg2.groupId ≠ y.groupId := fun e => by
        have := K.eqy hpg2 e
        subst this
        exact K.hns _ hpi2 _ _ _ hpsl2
      refine ⟨_, List.mem_map_of_mem hpg2, ?_, ?_, preq2, poff2, ?_⟩
      · rw [fk_ne hp2y]; exact hpid
      · rw [fk_ne hp2y, rqG_len]; exact hpi2
      · have e1 := fk_ne hp2y A f pg.groupId pidx PA
        have hl : pidx' < (rqG pg.groupId pidx (.userAlloc PA 0 0) pg2).slots.length := by
          rw [rqG_len]; exact hpi2
        have e2 : (fkG y A f pg.groupId pidx PA pg2).slots[pidx']'(by rw [e1]; exact hl) =
            (rqG pg.groupId pidx (.userAlloc PA 0 0) pg2).slots[pidx']'hl := by
          congr 1 <;> rw [e1]
        rw [e2, rqG_get]
        by_cases hc : pg2.groupId = pg.groupId ∧ pidx = pidx'
        · obtain ⟨h1, rfl⟩ := hc
          have := K.eqp hpg2 h1
          subst this
          rw [K.hpsl] at hpsl2
          simp only [SlotStatus.nestedGroup.injEq] at hpsl2
          exact absurd hpsl2.1.symm hxy
        · rw [if_neg hc]; exact hpsl2
  · intro sc hsc
    obtain ⟨d1, d2, d3, d4⟩ := c26 sc hsc
    refine ⟨d1, fun gid hgid => ?_, fun gid hgid z hz hzg => ?_, fun i hi z hz hzi => ?_⟩
    · obtain ⟨x, hx, e1, e2⟩ := d2 gid hgid
      have hk := K.keep (A := A) (f := f) (PA := PA) hx pg.groupId
      exact ⟨_, List.mem_map_of_mem hx, hk.1.trans e1, hk.2.2.1.trans e2⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
      have hk := K.keep (A := A) (f := f) (PA := PA) hx pg.groupId
      rw [hk.1] at hzg
      by_cases hxy : x.groupId = y.groupId
      · have := K.eqy hx hxy
        subst this
        rw [fk_y]
        exact ⟨rfl, hnh sc hsc (hzg ▸ hgid)⟩
      · rw [fk_ne hxy]
        exact d3 gid hgid x hx hzg
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
      have hk := K.keep (A := A) (f := f) (PA := PA) hx pg.groupId
      rw [hk.1] at hzi
      have := d4 i hi x hx hzi
      have hl : ((X.activeRings[sc]'hsc).map (fmeta (fkS X y A f pg.groupId pidx PA N))) =
          ((X.activeRings[sc]'hsc).map (fmeta X)) :=
        List.map_congr_left (fun i _ => K.fme pg.groupId i)
      show (fkG y A f pg.groupId pidx PA x).prevMeta =
          ringPrev ((X.activeRings[sc]'hsc).map (fmeta (fkS X y A f pg.groupId pidx PA N))) i ∧
        (fkG y A f pg.groupId pidx PA x).nextMeta =
          ringNext ((X.activeRings[sc]'hsc).map (fmeta (fkS X y A f pg.groupId pidx PA N))) i
      rw [hl, hk.2.2.2.1, hk.2.2.2.2.1]
      exact this
  · obtain ⟨e1, e2⟩ := c27
    refine ⟨?_, fun z hz h => ?_⟩
    · show ((X.groups.map (fkG y A f pg.groupId pidx PA)).flatMap userAllocIds).Nodup
      rw [List.flatMap_map]
      obtain ⟨n1, n2⟩ := flatMap_nodup_parts _ _ e1
      have hidp : X.groups.Pairwise (fun a b => a.groupId ≠ b.groupId) :=
        List.pairwise_map.1 (show List.Pairwise (fun a b => a ≠ b) (X.groups.map GroupDesc.groupId) from c21)
      refine nodup_flatMap_of _ _ (fun x hx => ?_) ((n2.and hidp).imp_of_mem
        (fun {a b} ha hb ⟨hd, hne⟩ z hza hzb => ?_))
      · show (userAllocIds (fkG y A f pg.groupId pidx PA x)).Nodup
        by_cases hxy : x.groupId = y.groupId
        · have := K.eqy hx hxy
          subst this
          rw [fk_y, fake_ids]
          split
          · simp
          · simp
        · rw [fk_ne hxy]
          by_cases hp : x.groupId = pg.groupId
          · have := K.eqp hx hp
            subst this
            unfold userAllocIds
            simp only [rqG, if_true]
            refine nodup_filterMap_set _ _ _ _ PA K.hpi (n1 _ hx) (by rw [K.hpsl]) rfl
              (fun h => ?_)
            have := hids _ hx hxy PA h
            omega
          · unfold userAllocIds
            simp only [rqG, hp, if_false]
            exact n1 x hx
      · rcases K.memIds ha hza with ⟨ay, az⟩ | ⟨ay, az⟩ <;>
          rcases K.memIds hb hzb with ⟨by', bz⟩ | ⟨by', bz⟩
        · exact hne (ay.trans by'.symm)
        · rcases bz with bz | ⟨-, rfl⟩
          · have := hids b hb by' z bz; omega
          · omega
        · rcases az with az | ⟨-, rfl⟩
          · have := hids a ha ay z az; omega
          · omega
        · rcases az with az | ⟨ap, rfl⟩ <;> rcases bz with bz | ⟨bp, bz⟩
          · exact hd z az bz
          · subst bz; have := hids a ha ay _ az; omega
          · have := hids b hb by' _ bz; omega
          · exact hne (ap.trans bp.symm)
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
      have hk := K.keep (A := A) (f := f) (PA := PA) hx pg.groupId
      have h' : x.sc ≥ 48 ∨ ∀ (hsc : x.sc < X.activeRings.length), x.groupId ∉ X.activeRings[x.sc]'hsc := by
        rw [← hk.2.2.1, ← hk.1]; exact h
      obtain ⟨q1, q2, q3⟩ := e2 x hx h'
      by_cases hxy : x.groupId = y.groupId
      · have := K.eqy hx hxy
        subst this
        rw [fk_y]
        have hf0 : f = 0#32 := hon (fun hsc => by
          rcases h' with h' | h'
          · have := K.h48; omega
          · exact h' hsc)
        refine ⟨q1, q2, fun _ => ⟨rfl, hf0⟩⟩
      · rw [fk_ne hxy]
        exact ⟨q1, q2, q3⟩
  · obtain ⟨d1, d2, d3, d4⟩ := c28
    refine ⟨d1, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩ <;>
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz <;>
      by_cases hxy : x.groupId = y.groupId
    · have := K.eqy hx hxy; subst this; rw [fk_y]; intro _; rfl
    · rw [fk_ne hxy]; exact d2 x hx
    · have := K.eqy hx hxy; subst this; rw [fk_y]; intro _ h; simp [fakeG] at h
    · rw [fk_ne hxy]; exact d3 x hx
    · have := K.eqy hx hxy; subst this; rw [fk_y]; intro h48
      rw [fake_stride _ _ _ K.h48]; have := scs_le _ K.h48; omega
    · rw [fk_ne hxy]; exact d4 x hx

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_N4
/-!
# q812 `nontrivial_free` (Brief S): the nested case, the inner call's vacated state

`innerSt Z F n u pid pidx hd`: a model state `Z` (the child erased, the parent's slot a user block
`n` of size 0) with the free ring `F` (the child's meta not pushed: it is in flight), `nextAllocId = n`,
usage `u`, and the parent's slot `pidx` free with header `hd` (as the memory has it). `wuZ`: the same
with the slot handed out (`withUserSlot`'s state). `vac_inner`: `Vacated (innerSt …) pPos pidx` from
`StateInv Z` and `MExtraInv`/`NoEmptyTrimmed` of a state whose groups `Z`'s map to.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Q812NF

/-- Dropping the last free `meta`. -/
theorem si_drop {S : MallocngState} (h : StateInv S) {F : List (BitVec 64)} {M : BitVec 64}
    (hF : S.freeMetaRing = F ++ [M]) : StateInv { S with freeMetaRing := F } := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20, c21, c22, c23, c24, c25, c26, c27, c28⟩ := h
  rw [hF] at c19 c20 c23
  refine ⟨c1, c2, c3, c4, c5, c6, fun h0 => ?_, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17,
    c18, (List.nodup_append.1 c19).1, fun m hm => c20 m (List.mem_append_left _ hm), c21, c22,
    fun m hm => c23 m (List.mem_append_left _ hm), c24, c25, c26, c27, c28⟩
  have := (c7 h0).1
  rw [hF] at this
  simp at this

theorem wu_eq {Z : MallocngState} {F : List (BitVec 64)} {n : Nat} {u : List (BitVec 64)}
    {pid pidx pPos : Nat} {hd : BitVec 8 × BitVec 16} {pz : GroupDesc}
    (hids : (Z.groups.map GroupDesc.groupId).Nodup) (hp : Z.groups[pPos]? = some pz)
    (hpid : pz.groupId = pid) (hpi : pidx < pz.slots.length)
    (hsl : pz.slots[pidx] = .userAlloc n 0 0) :
    withUserSlot (innerSt Z F n u pid pidx hd) pPos pidx 0 0 = wuZ Z F n u := by
  obtain ⟨hpl, hpe⟩ := List.getElem?_eq_some_iff.1 hp
  have hg : (innerSt Z F n u pid pidx hd).groups[pPos]? =
      some (rqG pid pidx (.free (some hd)) pz) := by
    show (Z.groups.map _)[pPos]? = _
    rw [List.getElem?_map, hp]; rfl
  unfold withUserSlot
  rw [hg]
  simp only [innerSt, wuZ]
  congr 1
  apply List.ext_getElem (by simp)
  intro j h1 h2
  rw [List.getElem_set]
  split
  · rename_i hj
    subst hj
    rw [hpe.symm]
    have : pz = Z.groups[pPos] := hpe.symm
    subst this
    simp only [rqG, hpid, if_true, List.set_set]
    rw [← hsl, List.set_getElem_self]
    rw [← hpid]
  · rw [List.getElem_map]
    refine rqG_ne (fun e => ?_)
    rename_i hj
    have := nodup_idx hids (i := j) (j := pPos) (by simpa using h2) (by simpa using hpl)
      (by simp only [List.getElem_map]; rw [e, hpe, hpid])
    exact hj this.symm

theorem si_inner {Z : MallocngState} (h : StateInv Z) {F : List (BitVec 64)} {M : BitVec 64}
    (hF : Z.freeMetaRing = F ++ [M]) {n : Nat}
    (ha : ∀ z ∈ Z.groups, ∀ a ∈ userAllocIds z, a < n + 1) {u : List (BitVec 64)}
    (hu : u.length = 48) : StateInv (wuZ Z F n u) := by
  have h1 := si_drop h hF
  have h2 := si_lower h1 (N := n + 1) ha
  have h3 := si_fields h2 (u := u) (q := Z.seq) (us := Z.unmapSeq) hu h.2.2.2.1
  exact h3

theorem mx_inner {Z X : MallocngState} (hmx : MExtraInv X) (hnet : NoEmptyTrimmed X) (hR : GRel Z X)
    (F : List (BitVec 64)) (n : Nat) (u : List (BitVec 64)) :
    MExtraInv (wuZ Z F n u) ∧ NoEmptyTrimmed (wuZ Z F n u) := by
  obtain ⟨m1, m2, m3⟩ := hmx
  refine ⟨⟨fun z hz he => ?_, fun z1 hz1 z2 hz2 he1 he2 hsc => ?_, fun z hz hsc => ?_⟩,
    fun z hz ht he => ?_⟩
  · obtain ⟨x, hx, e1, e2, e3, e4, e5⟩ := hR z hz
    rw [e2, e3]; exact m1 x hx (e5 he)
  · obtain ⟨x1, hx1, a1, a2, -, -, a5⟩ := hR z1 hz1
    obtain ⟨x2, hx2, b1, b2, -, -, b5⟩ := hR z2 hz2
    rw [a1, b1]; exact m2 x1 hx1 x2 hx2 (a5 he1) (b5 he2) (by rw [← a2, ← b2]; exact hsc)
  · obtain ⟨x, hx, e1, e2, e3, e4, e5⟩ := hR z hz
    rw [e3]; exact m3 x hx (by rw [← e2]; exact hsc)
  · obtain ⟨x, hx, e1, e2, e3, e4, e5⟩ := hR z hz
    refine hnet x hx ?_ (e5 he)
    obtain ⟨t1, t2, t3, t4⟩ := ht
    exact ⟨e2 ▸ t1, e4 ▸ t2, e3 ▸ t3, by rw [← e3, ← e2]; exact t4⟩

/-- The inner call's `Vacated`. -/
theorem vac_inner {Z X : MallocngState} (h : StateInv Z) {F : List (BitVec 64)} {M : BitVec 64}
    (hF : Z.freeMetaRing = F ++ [M]) {n : Nat}
    (ha : ∀ z ∈ Z.groups, ∀ a ∈ userAllocIds z, a < n + 1) {u : List (BitVec 64)}
    (hu : u.length = 48) (hmx : MExtraInv X) (hnet : NoEmptyTrimmed X) (hR : GRel Z X)
    {pid pidx pPos : Nat} {hd : BitVec 8 × BitVec 16} {pz : GroupDesc}
    (hp : Z.groups[pPos]? = some pz) (hpid : pz.groupId = pid) (hpi : pidx < pz.slots.length)
    (hsl : pz.slots[pidx] = .userAlloc n 0 0) :
    Vacated (innerSt Z F n u pid pidx hd) pPos pidx := by
  have hg : (innerSt Z F n u pid pidx hd).groups[pPos]? =
      some (rqG pid pidx (.free (some hd)) pz) := by
    show (Z.groups.map _)[pPos]? = _
    rw [List.getElem?_map, hp]; rfl
  refine ⟨_, hg, ⟨hd, ?_⟩, 0, 0, ?_⟩
  · simp only [rqG, hpid, if_true]
    rw [List.getElem?_set_self hpi]
  · rw [wu_eq (si_ids h) hp hpid hpi hsl]
    exact ⟨si_inner h hF ha hu, mx_inner hmx hnet hR F n u⟩

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_N5
/-!
# q812 `nontrivial_free` (Brief S): the nested case, `Vacated` of the inner call's state, per path

`VD.fk`: a nested emptied group (`mapPages = 0`) gives `FK` (its parent `pg`, slot `pidx`).
`xS V pg pidx f`: the stand-in state on `W = withUserSlot st gPos idx req off` with ids
`PA = st.nextAllocId`, `A = PA + 1`, `N = PA + 3`. Generic over the survivor map `hm`
(`id` for `stE`/`stD`, `fixC …` for `stC`): `FK.erase` (survivors are `rqG` images of `W`'s other
groups), `FK.grel`, `FK.aids`, `FK.ppos`, then `FK.vac`: `Vacated (innerSt Z …) pPos pidx` for any model
`Z` whose groups are the survivors mapped by `hm` and whose free ring is `W`'s with the child's meta
pushed. `VD.siE'`, `VD.siD'`, `VD.siC'`: `StateInv` of the three models on the stand-in state.
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Q812NF

theorem ring_sc {X : MallocngState} (hsi : StateInv X) {y : GroupDesc} (hy : y ∈ X.groups) {sc : Nat}
    (hsc : sc < X.activeRings.length) (h : y.groupId ∈ X.activeRings[sc]'hsc) : y.sc = sc := by
  obtain ⟨_, r2, _, _⟩ := si_ring hsi sc hsc
  obtain ⟨x, hx, e1, e2⟩ := r2 _ h
  rw [← nodup_map_inj (si_ids hsi) hx hy e1]; exact e2

section
variable {X : MallocngState} {y pg : GroupDesc} {pidx preq poff : Nat} {A : Nat} {f : BitVec 32}
  {PA N gPos : Nat}

theorem FK.getG (K : FK X y pg pidx preq poff) (hyp : X.groups[gPos]? = some y) :
    (fkS X y A f pg.groupId pidx PA N).groups[gPos]? = some (fakeG y A f) := by
  show (X.groups.map _)[gPos]? = _
  rw [List.getElem?_map, hyp]; simp [fk_y]

theorem FK.erase (K : FK X y pg pidx preq poff) (hyp : X.groups[gPos]? = some y) {z : GroupDesc}
    (hz : z ∈ (fkS X y A f pg.groupId pidx PA N).groups.eraseIdx gPos) :
    ∃ x ∈ X.groups, x.groupId ≠ y.groupId ∧ z = rqG pg.groupId pidx (.userAlloc PA 0 0) x := by
  have hn : ((fkS X y A f pg.groupId pidx PA N).groups.map GroupDesc.metaAddr).Nodup := by
    show ((X.groups.map _).map _).Nodup
    rw [K.metas]; exact si_metas' K.hsi
  obtain ⟨hne, hz'⟩ := (mem_erase_iff' GroupDesc.metaAddr (K.getG hyp) hn).1 hz
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz'
  by_cases hxy : x.groupId = y.groupId
  · have := K.eqy hx hxy
    subst this
    exact absurd (fk_y A f _ _ _) hne
  · exact ⟨x, hx, hxy, fk_ne hxy A f _ _ _⟩

theorem smap_id : SMap (fun z => z) := fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem smap_fixC (Pv Nn : BitVec 64) (hd : Bool) : SMap (fixC Pv Nn hd) :=
  fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem FK.grel (K : FK X y pg pidx preq poff) (hyp : X.groups[gPos]? = some y)
    {hm : GroupDesc → GroupDesc} (hh : SMap hm) {Z : MallocngState}
    (hZ : Z.groups = ((fkS X y A f pg.groupId pidx PA N).groups.eraseIdx gPos).map hm) : GRel Z X := by
  intro z hz
  rw [hZ] at hz
  obtain ⟨z0, hz0, rfl⟩ := List.mem_map.1 hz
  obtain ⟨x, hx, hxy, rfl⟩ := K.erase hyp hz0
  obtain ⟨e1, e2, e3, e4, e5⟩ := hh (rqG pg.groupId pidx (.userAlloc PA 0 0) x)
  refine ⟨x, hx, e1, e2, e3, e4, fun he => ?_⟩
  by_cases hp : x.groupId = pg.groupId
  · have hxp := K.eqp hx hp
    exfalso
    have hl : pidx < (hm (rqG pg.groupId pidx (.userAlloc PA 0 0) x)).slots.length := by
      rw [e5, rqG_len, hxp]; exact K.hpi
    obtain ⟨h, e⟩ := he _ (List.getElem_mem hl)
    have : (hm (rqG pg.groupId pidx (.userAlloc PA 0 0) x)).slots[pidx]'hl = .userAlloc PA 0 0 := by
      have h2 : (hm (rqG pg.groupId pidx (.userAlloc PA 0 0) x)).slots[pidx]? =
          some (.userAlloc PA 0 0) := by
        rw [e5]; simp only [rqG, hp, if_true]
        rw [List.getElem?_set_self (by rw [hxp]; exact K.hpi)]
      rw [List.getElem?_eq_getElem hl] at h2; exact Option.some.inj h2
    rw [this] at e
    cases e
  · intro sl hsl
    exact he sl (by rw [e5, rqG_ne hp]; exact hsl)

theorem FK.aids (K : FK X y pg pidx preq poff) (hyp : X.groups[gPos]? = some y)
    {hm : GroupDesc → GroupDesc} (hh : SMap hm) {Z : MallocngState}
    (hZ : Z.groups = ((fkS X y A f pg.groupId pidx PA N).groups.eraseIdx gPos).map hm)
    (hids : ∀ x ∈ X.groups, x.groupId ≠ y.groupId → ∀ a ∈ userAllocIds x, a < PA) :
    ∀ z ∈ Z.groups, ∀ a ∈ userAllocIds z, a < PA + 1 := by
  intro z hz a ha
  rw [hZ] at hz
  obtain ⟨z0, hz0, rfl⟩ := List.mem_map.1 hz
  obtain ⟨x, hx, hxy, rfl⟩ := K.erase hyp hz0
  have e5 := (hh (rqG pg.groupId pidx (.userAlloc PA 0 0) x)).2.2.2.2
  have ha' : a ∈ userAllocIds (fkG y A f pg.groupId pidx PA x) := by
    rw [fk_ne hxy]; unfold userAllocIds at ha ⊢; rw [e5] at ha; exact ha
  rcases K.memIds hx ha' with ⟨h, -⟩ | ⟨-, h | ⟨-, rfl⟩⟩
  · exact absurd h hxy
  · have := hids x hx hxy a h; omega
  · omega

theorem FK.ppos (K : FK X y pg pidx preq poff) (hyp : X.groups[gPos]? = some y)
    {hm : GroupDesc → GroupDesc} (hh : SMap hm) {Z : MallocngState}
    (hZ : Z.groups = ((fkS X y A f pg.groupId pidx PA N).groups.eraseIdx gPos).map hm) :
    ∃ pPos : Nat, Z.groups[pPos]? = some (hm (rqG pg.groupId pidx (.userAlloc PA 0 0) pg)) := by
  have hn : ((fkS X y A f pg.groupId pidx PA N).groups.map GroupDesc.metaAddr).Nodup := by
    show ((X.groups.map _).map _).Nodup
    rw [K.metas]; exact si_metas' K.hsi
  have hm1 : rqG pg.groupId pidx (.userAlloc PA 0 0) pg ∈
      (fkS X y A f pg.groupId pidx PA N).groups.eraseIdx gPos := by
    refine (mem_erase_iff' GroupDesc.metaAddr (K.getG hyp) hn).2 ⟨fun e => ?_, ?_⟩
    · have := congrArg GroupDesc.groupId e
      exact K.pne this
    · show _ ∈ X.groups.map _
      rw [← fk_ne K.pne A f _ _ _]; exact List.mem_map_of_mem K.hpg
  have : hm (rqG pg.groupId pidx (.userAlloc PA 0 0) pg) ∈ Z.groups := by
    rw [hZ]; exact List.mem_map_of_mem hm1
  exact List.mem_iff_getElem?.1 this

/-- `Vacated` of the inner state for any model `Z` on the stand-in state. -/
theorem FK.vac (K : FK X y pg pidx preq poff) (hyp : X.groups[gPos]? = some y)
    {hm : GroupDesc → GroupDesc} (hh : SMap hm) {Z : MallocngState} (hsZ : StateInv Z)
    (hZ : Z.groups = ((fkS X y A f pg.groupId pidx PA N).groups.eraseIdx gPos).map hm)
    {M : BitVec 64} (hF : Z.freeMetaRing = X.freeMetaRing ++ [M])
    (hids : ∀ x ∈ X.groups, x.groupId ≠ y.groupId → ∀ a ∈ userAllocIds x, a < PA)
    (hmx : MExtraInv X) (hnet : NoEmptyTrimmed X) {u : List (BitVec 64)} (hu : u.length = 48)
    (hd : BitVec 8 × BitVec 16) :
    ∃ pPos : Nat, Z.groups[pPos]? = some (hm (rqG pg.groupId pidx (.userAlloc PA 0 0) pg)) ∧
      Vacated (innerSt Z X.freeMetaRing PA u pg.groupId pidx hd) pPos pidx := by
  obtain ⟨pPos, hp⟩ := K.ppos hyp hh hZ
  have e := hh (rqG pg.groupId pidx (.userAlloc PA 0 0) pg)
  have hpi : pidx < (hm (rqG pg.groupId pidx (.userAlloc PA 0 0) pg)).slots.length := by
    rw [e.2.2.2.2, rqG_len]; exact K.hpi
  refine ⟨pPos, hp, vac_inner hsZ hF (K.aids hyp hh hZ hids) hu hmx hnet (K.grel hyp hh hZ) hp
    (by rw [e.1]; rfl) hpi ?_⟩
  have h2 : (hm (rqG pg.groupId pidx (.userAlloc PA 0 0) pg)).slots[pidx]? =
      some (.userAlloc PA 0 0) := by
    rw [e.2.2.2.2]; simp only [rqG, if_true]
    rw [List.getElem?_set_self K.hpi]
  rw [List.getElem?_eq_getElem hpi] at h2; exact Option.some.inj h2

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_N6
/-!
# q812 `nontrivial_free` (Brief S): the nested case, `Vacated` of the inner state for each path

On `W = withUserSlot st gPos idx req off` with the emptied nested group `gW` (`VD`, `mapPages = 0`):
`VD.fk` (its parent `pg` and slot `pidx`), `nxS V pg pidx f` (the stand-in state), and for the three
dequeue paths the model `Z` and `Vacated (innerSt Z W.freeMetaRing st.nextAllocId u pg.groupId pidx hd)`:
`VD.vacE` (`next = 0`: `stE`), `VD.vacD` (`next = m`: `stD`), `VD.vacC` (`next ∉ {0, m}`: `stC`).
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Q812NF

theorem fake_ns (y : GroupDesc) (A : Nat) (f : BitVec 32) :
    ∀ j (h : j < (fakeG y A f).slots.length) c pr o, (fakeG y A f).slots[j]'h ≠ .nestedGroup c pr o := by
  intro j h c pr o
  have h2 : j < 2 := by simpa [fakeG] using h
  rcases Nat.lt_or_ge j 1 with h0 | h1
  · have : j = 0 := by omega
    subst this
    simp [fakeG]
  · have : j = 1 := by omega
    subst this
    by_cases hf : f = 0#32 <;> simp [fakeG, hf]

section
variable {st : MallocngState} {gPos idx : Nat} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

theorem VD.fk (V : VD st gPos idx g h3 req off) (h48 : g.sc < 48) (hmp : g.mapPages = 0)
    (hfull : 1#32 <<< idx + (g.availMask ||| g.freedMask) = (2#32 <<< g.lastIdx) - 1#32) :
    ∃ pg pidx preq poff, FK (withUserSlot st gPos idx req off) V.gW pg pidx preq poff := by
  have hwf := si_wf V.hsi _ V.wmem
  have h11 := hwf.2.2.2.2.2.2.2.2.2.2.1
  cases hps : V.gW.parentSlot with
  | none =>
    have := h11.1 hps
    simp [gw] at this
    omega
  | some ps =>
    obtain ⟨pid, pidx⟩ := ps
    obtain ⟨pg, hpg, hpid, hpi, preq, poff, hpsl⟩ := si_parent V.hsi _ V.wmem pid pidx hps
    exact ⟨pg, pidx, preq, poff, ⟨V.hsi, V.wmem, hpg, h48, by rw [hps, hpid], hpi, hpsl, V.nsW hfull⟩⟩

theorem VD.idsW (V : VD st gPos idx g h3 req off) :
    ∀ x ∈ (withUserSlot st gPos idx req off).groups, x.groupId ≠ V.gW.groupId →
      ∀ a ∈ userAllocIds x, a < st.nextAllocId := by
  intro x hx hne a ha
  refine V.aidsE 0#64 x ?_ a ha
  exact (mem_erase_iff' GroupDesc.metaAddr V.wget (si_metas' V.hsi)).2
    ⟨fun e => hne (by rw [e]), hx⟩

theorem VD.xsi (V : VD st gPos idx g h3 req off) {pg : GroupDesc} {pidx preq poff : Nat}
    (K : FK (withUserSlot st gPos idx req off) V.gW pg pidx preq poff) {f : BitVec 32}
    (hf : f = 0#32 ∨ f = 2#32)
    (hon : (∀ (hsc : V.gW.sc < (withUserSlot st gPos idx req off).activeRings.length),
      V.gW.groupId ∉ (withUserSlot st gPos idx req off).activeRings[V.gW.sc]'hsc) → f = 0#32)
    (hnh : ∀ sc (hsc : sc < (withUserSlot st gPos idx req off).activeRings.length),
      V.gW.groupId ∈ ((withUserSlot st gPos idx req off).activeRings[sc]'hsc).drop 1 → f ≠ 0#32) :
    StateInv (nxS V pg pidx f) :=
  K.si hf (by omega) (by omega) (by rw [V.wNext]; omega) V.idsW hon hnh

/-- `next = 0`: the child is on no ring. -/
theorem VD.vacE (V : VD st gPos idx g h3 req off) {pg : GroupDesc} {pidx preq poff : Nat}
    (K : FK (withUserSlot st gPos idx req off) V.gW pg pidx preq poff) (hnx : g.nextMeta = 0#64)
    {u : List (BitVec 64)} (hu : u.length = 48) (hd : BitVec 8 × BitVec 16) :
    ∃ pPos : Nat, (stE (nxS V pg pidx 0#32) gPos g.metaAddr).groups[pPos]? =
        some (rqG pg.groupId pidx (.userAlloc st.nextAllocId 0 0) pg) ∧
      Vacated (innerSt (stE (nxS V pg pidx 0#32) gPos g.metaAddr)
        (withUserSlot st gPos idx req off).freeMetaRing st.nextAllocId u pg.groupId pidx hd) pPos pidx := by
  have hoff := V.offB hnx
  have hnr : ∀ sc (hsc : sc < (withUserSlot st gPos idx req off).activeRings.length),
      V.gW.groupId ∉ (withUserSlot st gPos idx req off).activeRings[sc]'hsc := by
    intro sc hsc hm
    have := ring_sc V.hsi V.wmem hsc hm
    subst this
    rcases hoff with h | h
    · have := K.h48; omega
    · exact h hsc hm
  have hsi := V.xsi K (Or.inl rfl) (fun _ => rfl) (fun sc hsc hm => absurd (List.mem_of_mem_drop hm) (hnr sc hsc))
  have hZ := siE hsi (K.getG V.wget) (M := g.metaAddr) rfl rfl (fake_ns _ _ _)
    (fun sc hsc => hnr sc hsc)
  exact K.vac (A := st.nextAllocId + 1) (f := 0#32) (N := st.nextAllocId + 3) V.wget smap_id hZ
    (by simp [stE]) rfl V.idsW V.hmx V.hnet hu hd

/-- `next = m`: the child alone on its ring. -/
theorem VD.vacD (V : VD st gPos idx g h3 req off) {pg : GroupDesc} {pidx preq poff : Nat}
    (K : FK (withUserSlot st gPos idx req off) V.gW pg pidx preq poff) (hnm : g.nextMeta = g.metaAddr)
    {u : List (BitVec 64)} (hu : u.length = 48) (hd : BitVec 8 × BitVec 16) :
    ∃ pPos : Nat, (stD (nxS V pg pidx 2#32) gPos g.metaAddr g.sc).groups[pPos]? =
        some (rqG pg.groupId pidx (.userAlloc st.nextAllocId 0 0) pg) ∧
      Vacated (innerSt (stD (nxS V pg pidx 2#32) gPos g.metaAddr g.sc)
        (withUserSlot st gPos idx req off).freeMetaRing st.nextAllocId u pg.groupId pidx hd) pPos pidx := by
  obtain ⟨hsc, hR⟩ := V.one K.h48 hnm
  have hsi := V.xsi K (Or.inr rfl) (fun h => absurd (h hsc) (by
      intro hn; apply hn
      show g.groupId ∈ (withUserSlot st gPos idx req off).activeRings[g.sc]'hsc
      rw [hR]; simp))
    (fun _ _ _ => by decide)
  have hZ := siD hsi (K.getG V.wget) (M := g.metaAddr) rfl rfl (fake_ns _ _ _) (sc := g.sc)
    (fun _ => hR) (fun sc' hsc' hne hm => hne (ring_sc V.hsi V.wmem hsc' hm).symm)
  exact K.vac (A := st.nextAllocId + 1) (f := 2#32) (N := st.nextAllocId + 3) V.wget smap_id hZ
    (by simp [stD, stE]) rfl V.idsW V.hmx V.hnet hu hd

/-- `next ∉ {0, m}`: the child on a ring with others. -/
theorem VD.vacC (V : VD st gPos idx g h3 req off) {pg : GroupDesc} {pidx preq poff : Nat}
    (K : FK (withUserSlot st gPos idx req off) V.gW pg pidx preq poff) {ri : Nat}
    (C : CI (withUserSlot st gPos idx req off) gPos V.gW ri)
    {u : List (BitVec 64)} (hu : u.length = 48) (hd : BitVec 8 × BitVec 16) :
    ∃ pPos : Nat, (stC (nxS V pg pidx 2#32) gPos g.metaAddr (fakeG V.gW (st.nextAllocId + 1) 2#32) ri).groups[pPos]? =
        some (fixC (cPv (nxS V pg pidx 2#32) (fakeG V.gW (st.nextAllocId + 1) 2#32) ri)
          (cN (nxS V pg pidx 2#32) (fakeG V.gW (st.nextAllocId + 1) 2#32) ri) (decide (ri = 0))
          (rqG pg.groupId pidx (.userAlloc st.nextAllocId 0 0) pg)) ∧
      Vacated (innerSt (stC (nxS V pg pidx 2#32) gPos g.metaAddr (fakeG V.gW (st.nextAllocId + 1) 2#32) ri)
        (withUserSlot st gPos idx req off).freeMetaRing st.nextAllocId u pg.groupId pidx hd) pPos pidx := by
  have hon : V.gW.groupId ∈ (withUserSlot st gPos idx req off).activeRings[V.gW.sc]'C.hsc := by
    rw [← C.R_eq, ← C.hR]; exact List.getElem_mem _
  have hsi := V.xsi K (Or.inr rfl) (fun h => absurd hon (h C.hsc)) (fun _ _ _ => by decide)
  have C' : CI (nxS V pg pidx 2#32) gPos (fakeG V.gW (st.nextAllocId + 1) 2#32) ri :=
    ⟨hsi, K.getG V.wget, fake_ns _ _ _, C.h48, C.hri, C.hR, C.h2⟩
  have hZ := C'.si (M := g.metaAddr) (by simp [fakeG]) rfl
  exact K.vac (A := st.nextAllocId + 1) (f := 2#32) (N := st.nextAllocId + 3) V.wget
    (smap_fixC _ _ _) hZ rfl rfl V.idsW V.hmx V.hnet hu hd

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_N7
/-!
# q812 `nontrivial_free` (Brief S): the nested branch's `free_meta`, `0x100b544`–`0x100b7b0`

`metaRun2`: `metaRun` from `0x100b544` (after the nested call's `b`): `x0`, `x1` (the inner call's
mapinfo) kept, `x20 = 0x1011000` from the `adrp` at `0x100b6b4`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812C (TR rd_wr upd fsub32 fsub64 flog)
open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

section
variable {s : Bool → State} {k : State → State} {Q : (Bool → State) → Prop}
  {E : Bool → State} {SP : BitVec 64} {O : Bool → LinuxOsState}

/-- `0x100b544`–`0x100b7b0`: `free_meta` with `x0`, `x1` kept (the nested branch's join). -/
theorem metaRun2 {M H P H' : BitVec 64} {S : Bool → State} {m : Bool → Memory}
    {v : Bool → BitVec 5 → BitVec 64} {ps : Bool → Option PState}
    (hS : ∀ b, SV (E b) (S b) 0x100b544#64 SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (v19 : ∀ b, v b 19#5 = M) (v20 : ∀ b, v b 20#5 = 0x1011000#64)
    (r0 : ∀ b, Q772.RwN (m b) M 8) (r8 : ∀ b, Q772.RwN (m b) (M + 8#64) 8)
    (r16 : ∀ b, Q772.RwN (m b) (M + 0x10#64) 8) (r24 : ∀ b, Q772.RwN (m b) (M + 0x10#64 + 8#64) 8)
    (r32 : ∀ b, Q772.RwN (m b) (M + 0x20#64) 8)
    (hH : ∀ b, (mZ (m b) M).read64 (mallocCtxAddr + 0x10#64) = H ∧
      (mZ (m b) M).canRead (mallocCtxAddr + 0x10#64) 8 = true)
    (rH : H = 0#64 → ∀ b, Q772.RwN (m b) (mallocCtxAddr + 0x10#64) 8)
    (hP : H ≠ 0#64 → ∀ b, (mQ4 (m b) M H).read64 H = P ∧ (mQ4 (m b) M H).canRead H 8 = true)
    (rP : H ≠ 0#64 → ∀ b, Q772.RwN (m b) (P + 8#64) 8)
    (hH' : H ≠ 0#64 → ∀ b, (mQ6 (m b) M H P).read64 (M + 8#64) = H' ∧
      (mQ6 (m b) M H P).canRead (M + 8#64) 8 = true)
    (rH' : H ≠ 0#64 → ∀ b, Q772.RwN (m b) H' 8)
    (Hk : ∀ T : Bool → State, (∀ b, ∃ w : BitVec 5 → BitVec 64,
      SV (E b) (T b) 0x100b7b0#64 SP (fqM (m b) M H P H') w none (O b) ∧
      w 0#5 = v b 0#5 ∧ w 1#5 = v b 1#5 ∧ w 19#5 = M ∧ w 20#5 = 0x1011218#64 ∧
      ∀ j : BitVec 5, 21 ≤ j.toNat → w j = v b j) → TR k s T Q) :
    TR k s S Q := by
  have fin : ∀ (T' : Bool → State) (w : Bool → BitVec 5 → BitVec 64),
      (∀ b, SV (E b) (T' b) 0x100b7b0#64 SP (fqM (m b) M H P H') (w b) none (O b)) →
      (∀ b j, j ≠ 2#5 → j ≠ 20#5 → w b j = v b j) →
      (∀ b, w b 20#5 = 0x1011218#64) → TR k s T' Q := by
    intro T' w hT' hw h20
    refine Hk T' (fun b => ⟨w b, hT' b, hw b 0#5 (by decide) (by decide), hw b 1#5 (by decide) (by decide),
      (hw b 19#5 (by decide) (by decide)).trans (v19 b), h20 b, fun j h21 => ?_⟩)
    have : ∀ c : BitVec 5, c.toNat < 21 → j ≠ c := by rintro c hc rfl; omega
    exact hw b j (this _ (by decide)) (this _ (by decide))
  refine stR_q837l hS hlt 0xa544 (.addSubImm .W64 .ADD (.gpr 20#5) (.gpr 20#5) 0x218#12 false) 0x100b548#64 20#5
    (fun _ => 0x1011218#64) rfl
    (fun b => by rw [x_addi_q837l _ _ _ _ rfl rfl, (hS b).regs, (hS b).pc]; simp [upd, v20 b]) (fun T4 hT4 => ?_)
  -- stp xzr, xzr, [x19]; stp xzr, xzr, [x19, #0x10]
  refine sStpG hT4 hlt 0xa548 .xzr .xzr (.Offset (.gpr 19#5) 0#64) M (fun _ => 0#64) (fun _ => 0#64) rfl
    (fun b => by simp [(hT4 b).regs, v19]) (fun b => r0 b) (fun b => r8 b)
    (fun b => by simp) (fun b => by simp) (fun T5 hT5 => ?_)
  refine sStpG hT5 hlt 0xa54c .xzr .xzr (.Offset (.gpr 19#5) 0x10#64) (M + 0x10#64) (fun _ => 0#64)
    (fun _ => 0#64) rfl (fun b => by simp [(hT5 b).regs, v19])
    (fun b => Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (r16 b)))
    (fun b => Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (r24 b)))
    (fun b => by simp) (fun b => by simp) (fun T6 hT6 => ?_)
  -- ldr x2, [x20, #0x10] (the free ring's head)
  refine Q812CF4.sLd hT6 hlt 0xa550 .W64 .X64 2#5 (.Offset (.gpr 20#5) 0x10#64) (mallocCtxAddr + 0x10#64)
    (fun _ => H) rfl (fun b => by simp [(hT6 b).regs, mallocCtxAddr]) (fun b => (hH b).2)
    (fun b => by simp; exact (hH b).1) (fun T7 hT7 => ?_)
  -- str xzr, [x19, #0x20]
  have r32' : ∀ b, Q772.RwN (mZ (m b) M) (M + 0x20#64) 8 := fun b => by
    unfold mZ
    exact Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (r32 b))))
  refine Q812CF4.sSt_q837l hT7 hlt 0xa554 .X64 .xzr (.Offset (.gpr 19#5) 0x20#64) (M + 0x20#64) (fun _ => 0#64) rfl
    (fun b => by simp [(hT7 b).regs, v19]) (fun b => r32' b) (fun b => by simp)
    (fun b => Q772.code_write64_q837l _ (hT7 b).code (r32' b)) (fun T8 hT8 => ?_)
  have hT8' : ∀ b, SV (E b) (T8 b) (0x100b554#64 + 4#64) SP (mZ' (m b) M)
      (upd (upd (v b) 20#5 0x1011218#64)
        2#5 H) (ps b) (O b) := hT8
  by_cases hH0 : H = 0#64
  · refine stJ_q837l hT8' hlt 0xa558 (.cbz .W64 false (.gpr 2#5) 0x1e0#64) 0x100b738#64 rfl
      (fun b => by
        rw [x_cbz64T _ 2#5 _ rfl (by rw [(hT8' b).regs]; simp [upd, hH0]), (hT8' b).pc]; rfl)
      (fun T9 hT9 => ?_)
    have rM : ∀ b, Q772.RwN (mZ' (m b) M) M 8 := fun b => rwN_mZ' (r0 b)
    have rM8 : ∀ b, Q772.RwN (mZ' (m b) M) (M + 8#64) 8 := fun b => rwN_mZ' (r8 b)
    refine sStpG hT9 hlt 0xa738 (.gpr 19#5) (.gpr 19#5) (.Offset (.gpr 19#5) 0#64) M (fun _ => M)
      (fun _ => M) rfl (fun b => by simp [(hT9 b).regs, upd, v19]) (fun b => rM b) (fun b => rM8 b)
      (fun b => by simp [(hT9 b).regs, upd, v19]) (fun b => by simp [(hT9 b).regs, upd, v19])
      (fun T10 hT10 => ?_)
    have rC : ∀ b, Q772.RwN (((mZ' (m b) M).write64 M M).write64 (M + 8#64) M) (mallocCtxAddr + 0x10#64) 8 :=
      fun b => Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (rwN_mZ' (rH hH0 b)))
    refine Q812CF4.sSt_q837l hT10 hlt 0xa73c .X64 (.gpr 19#5) (.Offset (.gpr 20#5) 0x10#64) (mallocCtxAddr + 0x10#64)
      (fun _ => M) rfl (fun b => by simp [(hT10 b).regs, upd, mallocCtxAddr]) (fun b => rC b)
      (fun b => by simp [(hT10 b).regs, upd, v19])
      (fun b => Q772.code_write64_q837l _ (hT10 b).code (rC b)) (fun T11 hT11 => ?_)
    refine stJ_q837l hT11 hlt 0xa740 (.b 0x70#64) 0x100b7b0#64 rfl
      (fun b => by rw [k_x_b, (hT11 b).pc]; rfl) (fun T12 hT12 => ?_)
    have em : ∀ b, fqM (m b) M H P H' = mQE (m b) M := fun b => by unfold fqM; rw [if_pos hH0]
    exact fin T12 _ (fun b => by rw [em b]; exact (hT12 b).weak)
      (fun b j a2 a20 => by simp [upd, a2, a20]) (fun b => by simp [upd])
  · refine stJ_q837l hT8' hlt 0xa558 (.cbz .W64 false (.gpr 2#5) 0x1e0#64) 0x100b55c#64 rfl
      (fun b => by
        rw [x_cbz64F _ 2#5 _ rfl (by rw [(hT8' b).regs]; simpa [upd] using hH0), (hT8' b).pc]; rfl)
      (fun T9 hT9 => ?_)
    -- str x2, [x19, #8]
    have rA : ∀ b, Q772.RwN (mZ' (m b) M) (M + 8#64) 8 := fun b => rwN_mZ' (r8 b)
    refine Q812CF4.sSt_q837l hT9 hlt 0xa55c .X64 (.gpr 2#5) (.Offset (.gpr 19#5) 8#64) (M + 8#64)
      (fun _ => H) rfl (fun b => by simp [(hT9 b).regs, upd, v19]) (fun b => rA b)
      (fun b => by simp [(hT9 b).regs, upd])
      (fun b => Q772.code_write64_q837l _ (hT9 b).code (rA b)) (fun T10 hT10 => ?_)
    have hT10' : ∀ b, SV (E b) (T10 b) (0x100b55c#64 + 4#64) SP (mQ4 (m b) M H)
        (upd (upd (v b) 20#5 0x1011218#64)
          2#5 H) (ps b) (O b) := hT10
    -- ldr x2, [x2]
    refine Q812CF4.sLd hT10' hlt 0xa560 .W64 .X64 2#5 (.Offset (.gpr 2#5) 0#64) H (fun _ => P) rfl
      (fun b => by simp [(hT10' b).regs, upd]) (fun b => (hP hH0 b).2)
      (fun b => by simp [(hP hH0 b).1]) (fun T11 hT11 => ?_)
    -- str x2, [x19]
    have rB : ∀ b, Q772.RwN (mQ4 (m b) M H) M 8 := fun b => rwN_mQ4 (r0 b)
    refine Q812CF4.sSt_q837l hT11 hlt 0xa564 .X64 (.gpr 2#5) (.Offset (.gpr 19#5) 0#64) M
      (fun _ => P) rfl (fun b => by simp [(hT11 b).regs, upd, v19]) (fun b => rB b)
      (fun b => by simp [(hT11 b).regs, upd])
      (fun b => Q772.code_write64_q837l _ (hT11 b).code (rB b)) (fun T12 hT12 => ?_)
    -- str x19, [x2, #8]
    have rC : ∀ b, Q772.RwN ((mQ4 (m b) M H).write64 M P) (P + 8#64) 8 := fun b =>
      Q772.rwN_write64_q837l _ _ (rwN_mQ4 (rP hH0 b))
    refine Q812CF4.sSt_q837l hT12 hlt 0xa568 .X64 (.gpr 19#5) (.Offset (.gpr 2#5) 8#64) (P + 8#64)
      (fun _ => M) rfl (fun b => by simp [(hT12 b).regs, upd]) (fun b => rC b)
      (fun b => by simp [(hT12 b).regs, upd, v19])
      (fun b => Q772.code_write64_q837l _ (hT12 b).code (rC b)) (fun T13 hT13 => ?_)
    have hT13' : ∀ b, SV (E b) (T13 b) (0x100b568#64 + 4#64) SP (mQ6 (m b) M H P)
        (upd (upd (upd (v b) 20#5 0x1011218#64) 2#5 H) 2#5 P) (ps b) (O b) := hT13
    -- ldr x2, [x19, #8]
    refine Q812CF4.sLd hT13' hlt 0xa56c .W64 .X64 2#5 (.Offset (.gpr 19#5) 8#64) (M + 8#64) (fun _ => H') rfl
      (fun b => by simp [(hT13' b).regs, upd, v19]) (fun b => (hH' hH0 b).2)
      (fun b => by simp [(hH' hH0 b).1]) (fun T14 hT14 => ?_)
    -- str x19, [x2]
    have rD : ∀ b, Q772.RwN (mQ6 (m b) M H P) H' 8 := fun b => rwN_mQ6 (rH' hH0 b)
    refine Q812CF4.sSt_q837l hT14 hlt 0xa570 .X64 (.gpr 19#5) (.Offset (.gpr 2#5) 0#64) H'
      (fun _ => M) rfl (fun b => by simp [(hT14 b).regs, upd]) (fun b => rD b)
      (fun b => by simp [(hT14 b).regs, upd, v19])
      (fun b => Q772.code_write64_q837l _ (hT14 b).code (rD b)) (fun T15 hT15 => ?_)
    refine stJ_q837l hT15 hlt 0xa574 (.b 0x23c#64) 0x100b7b0#64 rfl
      (fun b => by rw [k_x_b, (hT15 b).pc]; rfl) (fun T16 hT16 => ?_)
    have em : ∀ b, fqM (m b) M H P H' = mQN (m b) M H P H' := fun b => by unfold fqM; rw [if_neg hH0]
    exact fin T16 _ (fun b => by rw [em b]; exact (hT16 b).weak)
      (fun b j a2 a20 => by simp [upd, a2, a20]) (fun b => by simp [upd])

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_N8
/-!
# q812 `nontrivial_free` (Brief S): the nested branch's `get_meta`, `0x100b624`–`0x100b720`

`nzRun`: from `0x100b624` (`x19` the child's meta `M0`, whose `mem` is `P`), the inlined
`get_meta(P)` on the parent (`AZ` reads, `NN` arithmetic: every check passes), `*(P) = 0`
(`str xzr, [x3]`) and `bl nontrivial_free`: at `0x100b320` with `x0` the parent's meta,
`x1` the slot, `x20 = 0x1011000`, `x30 = 0x100b724`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812C (TR rd_wr upd fsub32 fsub64 flog AZ)
open Q812L2
open Q812Re (gBase)
open Q812CF4 (sLd sBc)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem madd32' (i : Nat) (U : BitVec 16) (hi : i < 32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 i * BitVec.setWidth 32 U) = BitVec.ofNat 64 (i * U.toNat) := by
  have hu := U.isLt
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul]
  have := Nat.mul_le_mul (Nat.le_of_lt hi) (Nat.le_of_lt hu)
  generalize i * U.toNat = t at *
  omega

theorem add32' (U : BitVec 16) (c : Nat) (hc : c < 2 ^ 21) :
    BitVec.setWidth 64 (AddWithCarry32 (BitVec.setWidth 32 U) (BitVec.ofNat 32 c) false).fst =
      BitVec.ofNat 64 (U.toNat + c) := by
  have hu := U.isLt
  rw [Q812C.awc32_add]
  apply BitVec.eq_of_toNat_eq
  simp
  omega

section
variable {s : Bool → State} {k : State → State} {Q : (Bool → State) → Prop}
  {E : Bool → State} {SP : BitVec 64} {O : Bool → LinuxOsState}

/-- `0x100b71c`–`0x100b720`: `*(P) = 0`, `bl`. -/
theorem nzCall {S : Bool → State} {v : Bool → BitVec 5 → BitVec 64} {ps : Bool → Option PState}
    {m : Bool → Memory} {P M : BitVec 64} {hb : BitVec 8} {v0 : Bool → BitVec 5 → BitVec 64}
    (hS : ∀ b, SV (E b) (S b) 0x100b71c#64 SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (rP : ∀ b, Q772.RwN (m b) P 8)
    (h0 : ∀ b, v b 0#5 = M) (h1 : ∀ b, v b 1#5 = BitVec.ofNat 64 (hb.toNat % 32))
    (h3 : ∀ b, v b 3#5 = P) (h20 : ∀ b, v b 20#5 = 0x1011000#64)
    (hv : ∀ b (j : BitVec 5), j.toNat ≠ 0 → j.toNat ≠ 1 → j.toNat ≠ 2 → j.toNat ≠ 3 → j.toNat ≠ 4 →
        j.toNat ≠ 5 → j.toNat ≠ 20 → v b j = v0 b j)
    (H : NzOut k s E SP m O Q P M hb v0) : TR k s S Q := by
  refine Q812CF4.sSt_q837l hS hlt 0xa71c .X64 .xzr (.Offset (.gpr 3#5) 0#64) P (fun _ => 0#64) rfl
    (fun b => by simp [(hS b).regs, h3]) (fun b => rP b) (fun b => by simp)
    (fun b => Q772.code_write64_q837l _ (hS b).code (rP b)) (fun T hT => ?_)
  refine stR_q837l hT hlt 0xa720 (.bl 0xfffffffffffffc00#64) 0x100b320#64 30 (fun _ => 0x100b724#64) rfl
    (fun b => by rw [x_bl, (hT b).pc]; rfl) (fun T2 hT2 => ?_)
  refine H T2 (fun b => ⟨_, (hT2 b).weak, ?_, ?_, ?_, ?_, fun j a0 a1 a2 a3 a4 a5 a20 a30 => ?_⟩)
  · simp [upd, h0]
  · simp [upd, h1]
  · simp [upd, h20]
  · simp [upd]
  · simp only [upd]
    rw [if_neg (show ¬ j = 30 from fun e => a30 (by rw [e]; rfl))]
    exact hv b j a0 a1 a2 a3 a4 a5 a20

/-- `0x100b624`–`0x100b718`, then `nzCall`. -/
theorem nzRun {S : Bool → State} {v : Bool → BitVec 5 → BitVec 64} {ps : Bool → Option PState}
    {m : Bool → Memory} {M0 P M F K : BitVec 64} {hb : BitVec 8} {W F16 : BitVec 16} {F8 : BitVec 8}
    {AV FM : BitVec 32} {U : BitVec 16}
    (hS : ∀ b, SV (E b) (S b) 0x100b624#64 SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (h19 : ∀ b, v b 19#5 = M0)
    (hP0 : ∀ b, (m b).read64 (M0 + 0x10#64) = P ∧ (m b).canRead (M0 + 0x10#64) 8 = true)
    (hA : ∀ b, AZ (m b) P M F K hb W F16 F8 AV FM U)
    (ht : ∀ b, (m b).read16 (0x10004d8#64 + BitVec.ofNat 64 (2 * (F16.toNat / 64 % 64))) = U ∧
        (m b).canRead (0x10004d8#64 + BitVec.ofNat 64 (2 * (F16.toNat / 64 % 64))) 2 = true)
    (hN : NN P hb W F16 F8 AV FM F U)
    (rP : ∀ b, Q772.RwN (m b) P 8)
    (H : NzOut k s E SP m O Q P M hb v) : TR k s S Q := by
  have hi32 : hb.toNat % 32 < 32 := Nat.mod_lt _ (by decide)
  have hWl := W.isLt
  have hUl := U.isLt
  have c1 := hN.c1
  have c2 := hN.c2
  -- ldr x3, [x19, #16]
  refine sLd hS hlt 0xa624 .W64 .X64 3 (.Offset (.gpr 19#5) 0x10#64) (M0 + 0x10#64) (fun _ => P) rfl
    (fun b => by simp [(hS b).regs, h19]) (fun b => (hP0 b).2) (fun b => by simp [(hP0 b).1])
    (fun T hT => ?_)
  -- ands x2, x3, #0xf; b.eq
  refine stRF hT hlt 0xa628 (.logicalImm .W64 .ANDS (.gpr 2#5) (.gpr 3#5) 0xf#64) 0x100b62c#64 2#5
    (fun _ => 0#64) (fun _ => flog 0#64) rfl
    (fun b => by simp [(hT b).regs, (hT b).pc, flog, hN.p16]) (fun T hT => ?_)
  refine sBc hT hlt 0xa62c .EQ 0xc#64 0x100b638#64 rfl
    (by rw [Q812C.c_eq_log, decide_eq_true rfl]; rfl) (fun T hT => ?_)
  -- the in-band header
  refine sLd hT hlt 0xa638 .W32 .B8 0 (.UnscaledOffset (.gpr 3#5) 0xfffffffffffffffc#64)
    (P + 0xfffffffffffffffc#64) (fun _ => 0#64) rfl (fun b => by simp [(hT b).regs])
    (fun b => (hA b).c4) (fun b => by simp [(hA b).r4]) (fun T hT => ?_)
  refine sLd hT hlt 0xa63c .W32 .B8 1 (.UnscaledOffset (.gpr 3#5) 0xfffffffffffffffd#64)
    (P + 0xfffffffffffffffd#64) (fun _ => BitVec.setWidth 64 hb) rfl (fun b => by simp [(hT b).regs])
    (fun b => (hA b).c3) (fun b => by simp [(hA b).r3]) (fun T hT => ?_)
  refine sLd hT hlt 0xa640 .W32 .H16 4 (.UnscaledOffset (.gpr 3#5) 0xfffffffffffffffe#64)
    (P + 0xfffffffffffffffe#64) (fun _ => BitVec.setWidth 64 W) rfl (fun b => by simp [(hT b).regs])
    (fun b => (hA b).c2) (fun b => by simp [(hA b).r2]) (fun T hT => ?_)
  refine stR_q837l hT hlt 0xa644 (.logicalImm .W32 .AND (.gpr 1#5) (.gpr 1#5) 0x0000001f0000001f#64)
    0x100b648#64 1 (fun _ => BitVec.ofNat 64 (hb.toNat % 32)) rfl
    (fun b => by simp [(hT b).regs, (hT b).pc]; rw [Q812C.v1]) (fun T hT => ?_)
  refine stJ_q837l hT hlt 0xa648 (.cbz .W32 false (.gpr 0#5) 0x20#64) 0x100b668#64 rfl
    (fun b => by simp [(hT b).regs, (hT b).pc]) (fun T hT => ?_)
  -- the group base and its meta
  refine stR_q837l hT hlt 0xa668 (.bitfield .W32 .UBFM (.gpr 2#5) (.gpr 4#5) 28 27) 0x100b66c#64 2
    (fun _ => BitVec.ofNat 64 (16 * W.toNat)) rfl
    (fun b => by simp (config := {decide := true}) [(hT b).regs, (hT b).pc]; rw [Q812C.v2])
    (fun T hT => ?_)
  refine stR_q837l hT hlt 0xa66c (.moveWide .W64 .MOVN (.gpr 0#5) 0xf#16 0) 0x100b670#64 0
    (fun _ => 0xfffffffffffffff0#64) rfl (fun b => by simp [(hT b).regs, (hT b).pc])
    (fun T hT => ?_)
  refine stR_q837l hT hlt 0xa670 (.addSubExt .W64 .SUB (.gpr 0#5) (.gpr 0#5) (.gpr 2#5) .SXTW 0)
    0x100b674#64 0 (fun _ => 0xfffffffffffffff0#64 - BitVec.ofNat 64 (16 * W.toNat)) rfl
    (fun b => by simp [(hT b).regs, (hT b).pc]; rw [Q812C.v3]) (fun T hT => ?_)
  refine stR_q837l hT hlt 0xa674 (.addSubShift .W64 .ADD (.gpr 5#5) (.gpr 3#5) (.gpr 0#5) .LSL 0)
    0x100b678#64 5 (fun _ => gBase P W) rfl
    (fun b => by simp [(hT b).regs, (hT b).pc, Q812W2.addWC_add, gBase]) (fun T hT => ?_)
  refine sLd hT hlt 0xa678 .W64 .X64 0 (.RegOffset (.gpr 3#5) (.gpr 0#5) .UXTX 0)
    (P + (0xfffffffffffffff0#64 - BitVec.ofNat 64 (16 * W.toNat))) (fun _ => M) rfl
    (fun b => by simp [(hT b).regs]) (fun b => (hA b).cG) (fun b => by simp [(hA b).rG])
    (fun T hT => ?_)
  refine sLd hT hlt 0xa67c .W64 .X64 2 (.Offset (.gpr 0#5) 0x10#64) (M + 0x10#64)
    (fun _ => gBase P W) rfl (fun b => by simp [(hT b).regs]) (fun b => (hA b).cM16)
    (fun b => by simp [(hA b).rM16, gBase]) (fun T hT => ?_)
  refine Q812L2.stF hT hlt 0xa680 (.addSubShift .W64 .SUBS .xzr (.gpr 5#5) (.gpr 2#5) .LSL 0) 0x100b684#64
    (fun _ => fsub64 (gBase P W) (gBase P W)) rfl
    (fun b => by simp [(hT b).regs, (hT b).pc, fsub64]) (fun T hT => ?_)
  refine sBc hT hlt 0xa684 .NE 0xfffffffffffffcf8#64 0x100b688#64 rfl
    (by rw [Q812C.c_ne64, decide_eq_false (by simp)]; rfl) (fun T hT => ?_)
  -- `idx ≤ last_idx`
  refine sLd hT hlt 0xa688 .W32 .B8 2 (.Offset (.gpr 0#5) 0x20#64) (M + 0x20#64)
    (fun _ => BitVec.setWidth 64 F8) rfl (fun b => by simp [(hT b).regs]) (fun b => (hA b).cF8)
    (fun b => by simp [(hA b).rF8]) (fun T hT => ?_)
  refine stR_q837l hT hlt 0xa68c (.logicalImm .W32 .AND (.gpr 2#5) (.gpr 2#5) 0x0000001f0000001f#64)
    0x100b690#64 2 (fun _ => BitVec.ofNat 64 (F8.toNat % 32)) rfl
    (fun b => by simp [(hT b).regs, (hT b).pc]; rw [Q812C.v1]) (fun T hT => ?_)
  refine Q812L2.stF hT hlt 0xa690 (.addSubShift .W32 .SUBS .xzr (.gpr 1#5) (.gpr 2#5) .LSL 0) 0x100b694#64
    (fun _ => fsub32 (BitVec.ofNat 64 (hb.toNat % 32)) (BitVec.ofNat 64 (F8.toNat % 32))) rfl
    (fun b => by simp [(hT b).regs, (hT b).pc, fsub32]) (fun T hT => ?_)
  have bi : (BitVec.ofNat 64 (hb.toNat % 32)).toNat < 2 ^ 31 := by simp; omega
  have bl : (BitVec.ofNat 64 (F8.toNat % 32)).toNat < 2 ^ 31 := by simp; omega
  have hli := hN.li
  refine sBc hT hlt 0xa694 .GT 0xfffffffffffffce8#64 0x100b698#64 rfl
    (by rw [Q812C.c_gt32 _ _ bi bl, decide_eq_false (by simp; omega)]; rfl) (fun T hT => ?_)
  -- the masks
  have hav := hN.av
  have hfm := hN.fm
  refine sLd hT hlt 0xa698 .W32 .W32 2 (.Offset (.gpr 0#5) 0x18#64) (M + 0x18#64)
    (fun _ => BitVec.setWidth 64 AV) rfl (fun b => by simp [(hT b).regs]) (fun b => (hA b).cAV)
    (fun b => by simp [(hA b).rAV]) (fun T hT => ?_)
  refine stR_q837l hT hlt 0xa69c (.dataProc2 .W32 .LSRV (.gpr 2#5) (.gpr 2#5) (.gpr 1#5)) 0x100b6a0#64 2
    (fun _ => BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 AV >>> (hb.toNat % 32))))
    rfl (fun b => by simp [(hT b).regs, (hT b).pc]) (fun T hT => ?_)
  refine stJ_q837l hT hlt 0xa6a0 (.tbz .W32 true (.gpr 2#5) 0 0xfffffffffffffcdc#64) 0x100b6a4#64 rfl
    (fun b => by simp [(hT b).regs, (hT b).pc, Q812C.lsb_shr _ _ hi32, hav]) (fun T hT => ?_)
  refine sLd hT hlt 0xa6a4 .W32 .W32 2 (.Offset (.gpr 0#5) 0x1c#64) (M + 0x1c#64)
    (fun _ => BitVec.setWidth 64 FM) rfl (fun b => by simp [(hT b).regs]) (fun b => (hA b).cFM)
    (fun b => by simp [(hA b).rFM]) (fun T hT => ?_)
  refine stR_q837l hT hlt 0xa6a8 (.dataProc2 .W32 .LSRV (.gpr 2#5) (.gpr 2#5) (.gpr 1#5)) 0x100b6ac#64 2
    (fun _ => BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 FM >>> (hb.toNat % 32))))
    rfl (fun b => by simp [(hT b).regs, (hT b).pc]) (fun T hT => ?_)
  refine stJ_q837l hT hlt 0xa6ac (.tbz .W32 true (.gpr 2#5) 0 0xfffffffffffffcd0#64) 0x100b6b0#64 rfl
    (fun b => by simp [(hT b).regs, (hT b).pc, Q812C.lsb_shr _ _ hi32, hfm]) (fun T hT => ?_)
  -- the `meta_area` check
  refine stR_q837l hT hlt 0xa6b0 (.logicalImm .W64 .AND (.gpr 2#5) (.gpr 0#5) 0xfffffffffffff000#64)
    0x100b6b4#64 2 (fun _ => M &&& 0xfffffffffffff000#64) rfl
    (fun b => by simp [(hT b).regs, (hT b).pc]) (fun T hT => ?_)
  refine stR_q837l hT hlt 0xa6b4 (.adr true (.gpr 20#5) 0x6000#64) 0x100b6b8#64 20
    (fun _ => 0x1011000#64) rfl (fun b => by rw [x_adrp _ _ _ rfl, (hT b).pc]; rfl) (fun T hT => ?_)
  refine sLd hT hlt 0xa6b8 .W64 .X64 5 (.Offset (.gpr 20#5) 0x218#64) (0x1011000#64 + 0x218#64)
    (fun _ => K) rfl (fun b => by simp [(hT b).regs]) (fun b => (hA b).cK1)
    (fun b => by simp only [Q772.ldVal, Mem.readSized]; exact (hA b).rK1) (fun T hT => ?_)
  refine sLd hT hlt 0xa6bc .W64 .X64 2 (.Offset (.gpr 2#5) 0#64) ((M &&& 0xfffffffffffff000#64) + 0#64)
    (fun _ => K) rfl (fun b => by simp [(hT b).regs]) (fun b => (hA b).cK2)
    (fun b => by simp only [Q772.ldVal, Mem.readSized]; exact (hA b).rK2) (fun T hT => ?_)
  refine Q812L2.stF hT hlt 0xa6c0 (.addSubShift .W64 .SUBS .xzr (.gpr 2#5) (.gpr 5#5) .LSL 0) 0x100b6c4#64
    (fun _ => fsub64 K K) rfl (fun b => by simp [(hT b).regs, (hT b).pc, fsub64]) (fun T hT => ?_)
  refine sBc hT hlt 0xa6c4 .NE 0xfffffffffffffcb8#64 0x100b6c8#64 rfl
    (by rw [Q812C.c_ne64, decide_eq_false (by simp)]; rfl) (fun T hT => ?_)
  -- the class
  refine sLd hT hlt 0xa6c8 .W32 .H16 2 (.Offset (.gpr 0#5) 0x20#64) (M + 0x20#64)
    (fun _ => BitVec.setWidth 64 F16) rfl (fun b => by simp [(hT b).regs]) (fun b => (hA b).cF16)
    (fun b => by simp [(hA b).rF16]) (fun T hT => ?_)
  refine stR_q837l hT hlt 0xa6cc (.bitfield .W64 .UBFM (.gpr 5#5) (.gpr 2#5) 6 11) 0x100b6d0#64 5
    (fun _ => BitVec.ofNat 64 (F16.toNat / 64 % 64)) rfl
    (fun b => by simp (config := {decide := true}) [(hT b).regs, (hT b).pc]; rw [Q812C.v_sc])
    (fun T hT => ?_)
  refine Q812L2.stF hT hlt 0xa6d0 (.addSubImm .W32 .SUBS .xzr (.gpr 5#5) 0x2f#12 false) 0x100b6d4#64
    (fun _ => fsub32 (BitVec.ofNat 64 (F16.toNat / 64 % 64)) 47#64) rfl
    (fun b => by simp [(hT b).regs, (hT b).pc, fsub32]) (fun T hT => ?_)
  have bsc : (BitVec.ofNat 64 (F16.toNat / 64 % 64)).toNat < 2 ^ 31 := by simp; omega
  have b47 : (47#64 : BitVec 64).toNat < 2 ^ 31 := by decide
  have hsc := hN.sc
  refine sBc hT hlt 0xa6d4 .HI 0x54#64 0x100b6d8#64 rfl
    (by rw [Q812C.c_hi32 _ _ bsc b47, decide_eq_false (by simp; omega)]; rfl) (fun T hT => ?_)
  refine stJ_q837l hT hlt 0xa6d8 .nop 0x100b6dc#64 rfl (fun b => by rw [x_nop, (hT b).pc]; rfl)
    (fun T hT => ?_)
  refine stR_q837l hT hlt 0xa6dc (.adr false (.gpr 2#5) 0xffffffffffff4dfc#64) 0x100b6e0#64 2
    (fun _ => 0x10004d8#64) rfl (fun b => by rw [x_adr _ _ _ rfl, (hT b).pc]; rfl) (fun T hT => ?_)
  have hsc31 : F16.toNat / 64 % 64 < 2 ^ 31 := by omega
  refine sLd hT hlt 0xa6e0 .W32 .H16 2 (.RegOffset (.gpr 2#5) (.gpr 5#5) .SXTW 1)
    (0x10004d8#64 + BitVec.ofNat 64 (2 * (F16.toNat / 64 % 64))) (fun _ => BitVec.setWidth 64 U) rfl
    (fun b => by
      simp [(hT b).regs]; rw [Q812C.se32 _ hsc31]; apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega) (fun b => (ht b).2)
    (fun b => by simp [(ht b).1]) (fun T hT => ?_)
  -- the offset bounds
  have eU : BitVec.setWidth 64 U = BitVec.setWidth 64 (BitVec.ofNat 16 U.toNat) := by simp
  refine stR_q837l hT hlt 0xa6e4 (.dataProc3 .W32 .MADD (.gpr 5#5) (.gpr 1#5) (.gpr 2#5) .xzr) 0x100b6e8#64 5
    (fun _ => BitVec.ofNat 64 ((hb.toNat % 32) * U.toNat)) rfl
    (fun b => by
      simp [(hT b).regs, (hT b).pc]; rw [madd32' _ _ hi32]) (fun T hT => ?_)
  have bW : (BitVec.setWidth 64 W).toNat < 2 ^ 31 := by simp; omega
  have bIU : (BitVec.ofNat 64 ((hb.toNat % 32) * U.toNat)).toNat < 2 ^ 31 := by
    have := Nat.mul_le_mul (Nat.le_of_lt hi32) (Nat.le_of_lt hUl)
    simp; rw [Nat.mod_eq_of_lt (by omega)]; omega
  refine Q812L2.stF hT hlt 0xa6e8 (.addSubShift .W32 .SUBS .xzr (.gpr 4#5) (.gpr 5#5) .LSL 0) 0x100b6ec#64
    (fun _ => fsub32 (BitVec.setWidth 64 W) (BitVec.ofNat 64 ((hb.toNat % 32) * U.toNat))) rfl
    (fun b => by simp [(hT b).regs, (hT b).pc, fsub32]) (fun T hT => ?_)
  have hIU : (hb.toNat % 32) * U.toNat < 2 ^ 21 := by
    have := Nat.mul_le_mul (Nat.le_of_lt hi32) (Nat.le_of_lt hUl); omega
  refine sBc hT hlt 0xa6ec .LT 0xfffffffffffffc90#64 0x100b6f0#64 rfl
    (by rw [Q812C.c_lt32 _ _ bW bIU, decide_eq_false (by
          simp; rw [Nat.mod_eq_of_lt (by omega)]; omega)]; rfl) (fun T hT => ?_)
  refine stR_q837l hT hlt 0xa6f0 (.addSubShift .W32 .ADD (.gpr 2#5) (.gpr 2#5) (.gpr 5#5) .LSL 0)
    0x100b6f4#64 2 (fun _ => BitVec.ofNat 64 (U.toNat + (hb.toNat % 32) * U.toNat)) rfl
    (fun b => by
      simp [(hT b).regs, (hT b).pc]; rw [add32' _ _ hIU]) (fun T hT => ?_)
  have bU2 : (BitVec.ofNat 64 (U.toNat + (hb.toNat % 32) * U.toNat)).toNat < 2 ^ 31 := by
    simp; rw [Nat.mod_eq_of_lt (by omega)]; omega
  refine Q812L2.stF hT hlt 0xa6f4 (.addSubShift .W32 .SUBS .xzr (.gpr 4#5) (.gpr 2#5) .LSL 0) 0x100b6f8#64
    (fun _ => fsub32 (BitVec.setWidth 64 W) (BitVec.ofNat 64 (U.toNat + (hb.toNat % 32) * U.toNat))) rfl
    (fun b => by simp [(hT b).regs, (hT b).pc, fsub32]) (fun T hT => ?_)
  refine sBc hT hlt 0xa6f8 .GE 0xfffffffffffffc84#64 0x100b6fc#64 rfl
    (by rw [Q812C.c_ge32 _ _ bW bU2, decide_eq_false (by
          simp; rw [Nat.mod_eq_of_lt (by omega)]; omega)]; rfl) (fun T hT => ?_)
  -- the mapping length
  refine sLd hT hlt 0xa6fc .W64 .X64 2 (.Offset (.gpr 0#5) 0x20#64) (M + 0x20#64) (fun _ => F) rfl
    (fun b => by simp [(hT b).regs]) (fun b => (hA b).cF) (fun b => by simp [(hA b).rF])
    (fun T hT => ?_)
  refine Q812L2.stF hT hlt 0xa700 (.logicalImm .W64 .ANDS .xzr (.gpr 2#5) 0xfffffffffffff000#64) 0x100b704#64
    (fun _ => flog (F &&& 0xfffffffffffff000#64)) rfl
    (fun b => by simp [(hT b).regs, (hT b).pc, flog]) (fun T hT => ?_)
  have hpg := Q812C.toNat_page F
  -- the registers at `0x100b71c`
  have fin : ∀ (T' : Bool → State) (w : Bool → BitVec 5 → BitVec 64),
      (∀ b, SV (E b) (T' b) 0x100b71c#64 SP (m b) (w b) none (O b)) →
      (∀ b, w b 0#5 = M) → (∀ b, w b 1#5 = BitVec.ofNat 64 (hb.toNat % 32)) → (∀ b, w b 3#5 = P) →
      (∀ b, w b 20#5 = 0x1011000#64) →
      (∀ b (j : BitVec 5), j.toNat ≠ 0 → j.toNat ≠ 1 → j.toNat ≠ 2 → j.toNat ≠ 3 → j.toNat ≠ 4 →
        j.toNat ≠ 5 → j.toNat ≠ 20 → w b j = v b j) → TR k s T' Q :=
    fun T' w hT' a0 a1 a3 a20 hv => nzCall hT' hlt rP a0 a1 a3 a20 hv H
  have hne : ∀ (j : BitVec 5), j.toNat ≠ 0 → j.toNat ≠ 1 → j.toNat ≠ 2 → j.toNat ≠ 3 → j.toNat ≠ 4 →
      j.toNat ≠ 5 → j.toNat ≠ 20 →
      ¬ j = 0 ∧ ¬ j = 1 ∧ ¬ j = 2 ∧ ¬ j = 3 ∧ ¬ j = 4 ∧ ¬ j = 5 ∧ ¬ j = 20 := by
    intro j a0 a1 a2 a3 a4 a5 a20
    exact ⟨fun e => a0 (by rw [e]; rfl), fun e => a1 (by rw [e]; rfl), fun e => a2 (by rw [e]; rfl),
      fun e => a3 (by rw [e]; rfl), fun e => a4 (by rw [e]; rfl), fun e => a5 (by rw [e]; rfl),
      fun e => a20 (by rw [e]; rfl)⟩
  by_cases hm0 : F.toNat / 4096 = 0
  · refine sBc hT hlt 0xa704 .EQ 0x18#64 0x100b71c#64 rfl
      (by rw [Q812C.c_eq_log, decide_eq_true (by apply BitVec.eq_of_toNat_eq; rw [hpg]; simp [hm0])]; rfl)
      (fun T hT => ?_)
    refine fin T _ (fun b => (hT b).weak) (fun b => by simp [upd]) (fun b => by simp [upd])
      (fun b => by simp [upd]) (fun b => by simp [upd]) (fun b j a0 a1 a2 a3 a4 a5 a20 => ?_)
    obtain ⟨n0, n1, n2, n3, n4, n5, n20⟩ := hne j a0 a1 a2 a3 a4 a5 a20
    simp only [upd, n0, n1, n2, n3, n4, n5, n20, if_false]
    exact if_neg n2
  · refine sBc hT hlt 0xa704 .EQ 0x18#64 0x100b708#64 rfl
      (by
        rw [Q812C.c_eq_log, decide_eq_false (by intro h0; rw [h0] at hpg; simp at hpg; omega)]; rfl)
      (fun T hT => ?_)
    have hW1 := hN.mp hm0
    have hFl := F.isLt
    refine stR_q837l hT hlt 0xa708 (.logicalImm .W64 .AND (.gpr 2#5) (.gpr 2#5) 0xfffffffffffff000#64)
      0x100b70c#64 2 (fun _ => F &&& 0xfffffffffffff000#64) rfl
      (fun b => by simp [(hT b).regs, (hT b).pc]) (fun T hT => ?_)
    refine stR_q837l hT hlt 0xa70c (.bitfield .W64 .UBFM (.gpr 2#5) (.gpr 2#5) 4 63) 0x100b710#64 2
      (fun _ => BitVec.ofNat 64 (F.toNat / 4096 * 256)) rfl
      (fun b => by
        simp (config := {decide := true}) [(hT b).regs, (hT b).pc]; congr 1
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Q812C.and_page _ F.isLt]
        omega) (fun T hT => ?_)
    refine stR_q837l hT hlt 0xa710 (.addSubImm .W64 .SUB (.gpr 2#5) (.gpr 2#5) 0x001#12 false) 0x100b714#64 2
      (fun _ => BitVec.ofNat 64 (F.toNat / 4096 * 256 - 1)) rfl
      (fun b => by
        simp [(hT b).regs, (hT b).pc, Q812C.awc_m1]
        rw [Q812C.ofNat_sub1 _ (by omega) (by omega)]) (fun T hT => ?_)
    refine Q812L2.stF hT hlt 0xa714 (.addSubExt .W64 .SUBS .xzr (.gpr 2#5) (.gpr 4#5) .SXTW 0) 0x100b718#64
      (fun _ => fsub64 (BitVec.ofNat 64 (F.toNat / 4096 * 256 - 1)) (BitVec.setWidth 64 W)) rfl
      (fun b => by simp [(hT b).regs, (hT b).pc, fsub64, Q812C.se16]) (fun T hT => ?_)
    refine sBc hT hlt 0xa718 .CC 0xfffffffffffffc64#64 0x100b71c#64 rfl
      (by
        rw [Q812C.c_cc64, decide_eq_false (by
          simp; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)]; rfl)
      (fun T hT => ?_)
    refine fin T _ (fun b => (hT b).weak) (fun b => by simp [upd]) (fun b => by simp [upd])
      (fun b => by simp [upd]) (fun b => by simp [upd]) (fun b j a0 a1 a2 a3 a4 a5 a20 => ?_)
    obtain ⟨n0, n1, n2, n3, n4, n5, n20⟩ := hne j a0 a1 a2 a3 a4 a5 a20
    simp only [upd, n0, n1, n2, n3, n4, n5, n20, if_false]
    exact if_neg n2

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_N9
/-!
# q812 `nontrivial_free` (Brief S): the nested call at `0x100b720`

`nzInner`: at `0x100b320` after `bl` (`x0` the parent's meta, `x1` the slot, `x30 = 0x100b724`, the
memory `mC` written from the entry's only where `A` allows, the same in both runs off the caller's
secrets and the frame), the induction hypothesis `CN k env (48 - g.sc)` applied to `qN p s₀ Z pPos
pidx M` (the vacated state `Z`, the child's meta `M` in flight), given the inner precondition's
state clauses (`Vacated`, `AvailNotLazy`, `MBody`) and that the parent's class is above `g`'s.
The secrets of the call: every register but `x0`, `x1`, `x30` (and `x31` unless the caller's), the
flags, the caller's secret bytes and the frame.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812C (TR rd_wr upd)
open Q812L2
open Q812CF4 (ML)

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {k : State → State} {g : GroupDesc}
  {h3 : BitVec 8 × BitVec 16} {req off : Nat} {Q : (Bool → State) → Prop}

theorem nzInner (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (h48 : g.sc < 48)
    (IH : CN k env (48 - g.sc))
    {E T : Bool → State} {u : Bool → BitVec 5 → BitVec 64} {mC : Bool → Memory}
    {A : Bool → BitVec 64 → Prop} {X0 : BitVec 64} {pidx pPos : Nat} {Z : MallocngState}
    {pz : GroupDesc}
    (hE : ∀ b, (E b).vregs = (s b).vregs ∧ (E b).tpidrEl0 = (s b).tpidrEl0 ∧ (E b).fpsr = (s b).fpsr)
    (hEx : (E false).exclFails = (E true).exclFails)
    (hT : ∀ b, SV (E b) (T b) 0x100b320#64 ((s false).sp + 0xffffffffffffffe0#64) (mC b) (u b) none
      (s b).os)
    (h0 : ∀ b, u b 0#5 = X0) (h1 : ∀ b, u b 1#5 = BitVec.ofNat 64 pidx)
    (h30 : ∀ b, u b 30#5 = 0x100b724#64) (h31 : ∀ b, u b 31#5 = (s b).regs.read 31)
    (hW : ∀ b, Q772.Wrote (A b) (s b).mem (mC b))
    (hA : ∀ b a, A b a → IsRw (s b).mem a ∧ ¬ FrozenStatic a ∧ ¬ InGot a)
    (hML : ∀ a, ¬ p.sec.mem a → ¬ Win (s false).sp 0x20 a → (mC false).read8 a = (mC true).read8 a)
    (hZ : Z.groups[pPos]? = some pz) (hX0 : pz.metaAddr = X0) (hsc : g.sc < pz.sc)
    (hvac : Vacated Z pPos pidx) (hanl : ∀ b, AvailNotLazy (T b) Z)
    (hmb : ∀ b, MBody env p.L Z p.rs (p.fl ++ [g.metaAddr]) (T b))
    (H : ∀ (w : MOut) (U : Bool → State), (∀ b, Arm64Ct.CallStop (T b) (U b)) →
      (∀ b, ImageLoaded (U b)) →
      Arm64Ct.LowEq (nSecOut (qN p (s false) Z pPos pidx g.metaAddr) (T false)) (U false) (U true) →
      (∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit ∧
        NPost env (qN p (s false) Z pPos pidx g.metaAddr) w (T b) (U b)) →
      TR k s U Q) :
    TR k s T Q := by
  have hw := c.win V
  have h32 := hw.1
  have hBn : ((s false).sp + 0xffffffffffffffe0#64).toNat = (s false).sp.toNat - 0x20 :=
    toNat_subc _ 0x20 h32 (by decide) (by decide)
  have W : ∀ b, Q772.Wrote (A b) (s b).mem (T b).mem := fun b => by rw [(hT b).mem]; exact hW b
  have r30 : ∀ b, (T b).regs.read 30 = 0x100b724#64 := fun b => ((hT b).regs 30).trans (h30 b)
  have hstk := fun b => (c.regs V b).2.2
  refine Arm64Ct.treach_call IH (qN p (s false) Z pPos pidx g.metaAddr)
    (fun b => (hT b).pc) (fun b => (hT b).status)
    (fun b => imageLoaded_ofG (c.ld b) (W b) (fun x hx => ⟨(hA b x hx).1, (hA b x hx).2.2⟩))
    (fun b => ?_) (fun b => ?_) ?_ (fun b => ?_) H
  · -- not stopped at the entry
    rintro (⟨-, h, -⟩ | ⟨c', h⟩ | ⟨c', h⟩)
    · rw [(hT b).pc, r30 b] at h
      exact absurd h (by decide)
    · rw [(hT b).status] at h; cases h
    · rw [(hT b).status] at h; cases h
  · refine ⟨⟨by rw [(hT b).tp, (hE b).2.1]; exact (c.eok b).1, fun a ha => (W b).isRw_q837l ((c.eok b).2.1 a ha),
      fun a ha => ?_⟩, (hT b).dit, by rw [(hT b).sp, hBn]; have := c.al false; omega,
      by rw [r30 b]; simp, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩⟩
    · rw [(W b).rd a (fun h => (hA b a h).2.1 (Or.inr (Or.inr (Or.inl ha))))]; exact (c.eok b).2.2 a ha
    · exact hvac
    · exact hanl b
    · exact hmb b
    · refine ⟨fun a ha => ?_, by simp [qN, secQ], fun a ha => ?_⟩
      · rcases ha with h | h
        · exact (c.sec b).1 a h
        · exact Or.inr ((hw.2 b a h).2.2.2)
      · refine (c.sec b).2.2 a ?_
        unfold stackBelow at *; rw [(hT b).sp, hBn] at ha; rw [c.sp b]
        simp only [qN] at ha; omega
    · simp [qN, secQ]
    · simp [qN, secQ]
    · refine ⟨pz, hZ, by rw [(hT b).regs]; exact (h0 b).trans hX0.symm, by rw [(hT b).regs]; exact h1 b, ?_, ?_,
        fun a ha => ?_⟩
      · show p.stackLo.toNat + (32 + 32 * (48 - pz.sc)) ≤ (T b).sp.toNat
        rw [(hT b).sp, hBn]; have := (hstk false).1; unfold ntFreeStack at this; omega
      · rw [(hT b).sp, hBn]; have := (hstk false).2.1; omega
      · have hb : stackBelow p.stackLo (s b).sp a := by
          unfold stackBelow at *; rw [(hT b).sp, hBn] at ha; rw [c.sp b]; simp only [qN] at ha; omega
        have := (hstk b).2.2 a hb
        exact ⟨(W b).isRw_q837l this.1, this.2⟩
    · intro g' hg'
      change Z.groups[pPos]? = some g' at hg'
      rw [hZ] at hg'
      cases hg'
      omega
  · -- the two runs agree on the public part
    obtain ⟨lr, lvl, lvh, lf, lp, lv, lm, lsp, lpc, ltp, lfp, ldit, lex, lst, los⟩ := c.low
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun h => absurd trivial h,
      fun a => ?_, fun a => ?_, fun a ha => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [(hT false).regs, (hT true).regs]
      simp only [qN, secQ, not_and, Decidable.not_not] at hi
      by_cases e0 : i = 0#5
      · subst e0; rw [h0, h0]
      by_cases e1 : i = 1#5
      · subst e1; rw [h1, h1]
      by_cases e30 : i = 30#5
      · subst e30; rw [h30, h30]
      obtain ⟨rfl, h'⟩ := Classical.not_imp.1 (hi e0 e1 e30)
      rw [h31, h31]; exact lr 31 h'
    · rw [(hT false).vregs, (hT true).vregs, (hE false).1, (hE true).1]; exact lvl i hi
    · rw [(hT false).vregs, (hT true).vregs, (hE false).1, (hE true).1]; exact lvh i hi
    · rw [(W false).perm, (W true).perm]; exact lp a
    · rw [(W false).vm, (W true).vm]; exact lv a
    · rw [(hT false).mem, (hT true).mem]
      simp only [qN, secQ, not_or] at ha
      exact hML a ha.1 ha.2
    · rw [(hT false).sp, (hT true).sp]
    · rw [(hT false).pc, (hT true).pc]
    · rw [(hT false).tp, (hT true).tp, (hE false).2.1, (hE true).2.1]; exact ltp
    · rw [(hT false).fpsr, (hT true).fpsr, (hE false).2.2, (hE true).2.2]; exact lfp
    · rw [(hT false).dit, (hT true).dit]
    · rw [(hT false).excl, (hT true).excl]; exact hEx
    · rw [(hT false).status, (hT true).status]
    · rw [(hT false).os, (hT true).os]; exact los
  · -- no state of the nested run stops the outer one
    intro v hv' hr
    rw [(hT b).sp]
    rcases hv' with ((⟨-, -, h1⟩ | ⟨c', h1⟩ | ⟨c', h1⟩) | h | h)
    · right; rw [h1, c.sp b, hBn]; omega
    · rw [hr] at h1; cases h1
    · rw [hr] at h1; cases h1
    · right; rw [hBn]; rw [c.sp b] at h; omega
    · left; exact h

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_N10
/-!
# q812 `nontrivial_free` (Brief S): after the nested call, `0x100b724` to `QN`

`nzTail`: from the nested call's stop `U` (its `CallStop`, `ImageLoaded`, `LowEq` and `NPost` for
the parameter `q`: the caller's secrets and the frame, the vacated state `q.st` whose regions lie in
the caller's, `p.fl ++ [M]` in flight), `b 0x100b544`, `free_meta(g)` (`metaRun2`), the epilogue and
`ret` reach the contract's stop `QN`, given the reads and writable words of `metaRun2` on `U`'s
memory, the frame words and the post clauses on the final memory `fqM (U b).mem M H P H'`.
The outer `MCallPost` is composed: entry to the call (`Wrote AT`), the nested call (its `MFp` lies
in the caller's), the tail (`Wrote AU`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812C (TR rd_wr upd)
open Q812L2
open Q812CF4 (ML)

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {k : State → State} {g : GroupDesc}
  {h3 : BitVec 8 × BitVec 16} {req off : Nat}

theorem nzTail (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off)
    {E T U : Bool → State} {u : Bool → BitVec 5 → BitVec 64} {mC : Bool → Memory}
    {AT AU : Bool → BitVec 64 → Prop} {q : MArgs} {w1 : MOut} {M H P H' : BitVec 64} (w : MOut)
    (hE : ∀ b, (E b).vregs = (s b).vregs ∧ (E b).tpidrEl0 = (s b).tpidrEl0 ∧ (E b).fpsr = (s b).fpsr)
    (hT : ∀ b, SV (E b) (T b) 0x100b320#64 ((s false).sp + 0xffffffffffffffe0#64) (mC b) (u b) none
      (s b).os)
    (u19 : ∀ b, u b 19#5 = M) (u20 : ∀ b, u b 20#5 = 0x1011000#64)
    (u30 : ∀ b, u b 30#5 = 0x100b724#64)
    (hv : ∀ b (j : BitVec 5), 21 ≤ j.toNat → j ≠ 29#5 → j ≠ 30#5 → u b j = (s b).regs.read j)
    (hWT : ∀ b, Q772.Wrote (AT b) (s b).mem (mC b))
    (hAT : ∀ b a, AT b a → MFp p.L p.st p.rs p.fl p.stackLo (s b) a ∧ IsRw (s b).mem a ∧
      ¬ FrozenStatic a ∧ ¬ InGot a)
    (hq : q.sec = secQ p (s false)) (hqL : q.L = p.L) (hqrs : q.rs = p.rs)
    (hqfl : q.fl = p.fl ++ [M]) (hqlo : q.stackLo = p.stackLo)
    (hreg : ∀ a, InMRegion q.st p.rs a → InMRegion p.st p.rs a)
    (hld : ∀ b, ImageLoaded (U b))
    (hlow : Arm64Ct.LowEq (nSecOut q (T false)) (U false) (U true))
    (hpost : ∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit ∧ NPost env q w1 (T b) (U b))
    (r0 : ∀ b, Q772.RwN (U b).mem M 8) (r8 : ∀ b, Q772.RwN (U b).mem (M + 8#64) 8)
    (r16 : ∀ b, Q772.RwN (U b).mem (M + 0x10#64) 8)
    (r24 : ∀ b, Q772.RwN (U b).mem (M + 0x10#64 + 8#64) 8)
    (r32 : ∀ b, Q772.RwN (U b).mem (M + 0x20#64) 8)
    (hH : ∀ b, (mZ (U b).mem M).read64 (mallocCtxAddr + 0x10#64) = H ∧
      (mZ (U b).mem M).canRead (mallocCtxAddr + 0x10#64) 8 = true)
    (rH : H = 0#64 → ∀ b, Q772.RwN (U b).mem (mallocCtxAddr + 0x10#64) 8)
    (hP : H ≠ 0#64 → ∀ b, (mQ4 (U b).mem M H).read64 H = P ∧ (mQ4 (U b).mem M H).canRead H 8 = true)
    (rP : H ≠ 0#64 → ∀ b, Q772.RwN (U b).mem (P + 8#64) 8)
    (hH' : H ≠ 0#64 → ∀ b, (mQ6 (U b).mem M H P).read64 (M + 8#64) = H' ∧
      (mQ6 (U b).mem M H P).canRead (M + 8#64) 8 = true)
    (rH' : H ≠ 0#64 → ∀ b, Q772.RwN (U b).mem H' 8)
    (hfr : ∀ b o, o + 8 ≤ 0x20 → Q772.RwN (fqM (U b).mem M H P H')
      ((s false).sp + 0xffffffffffffffe0#64 + BitVec.ofNat 64 o) 8)
    (hf0 : ∀ b, (fqM (U b).mem M H P H').read64 ((s false).sp + 0xffffffffffffffe0#64) = (s b).regs.read 29)
    (hf8 : ∀ b, (fqM (U b).mem M H P H').read64 ((s false).sp + 0xffffffffffffffe0#64 + 8#64) =
      (s b).regs.read 30)
    (hf16 : ∀ b, (fqM (U b).mem M H P H').read64 ((s false).sp + 0xffffffffffffffe0#64 + 0x10#64) =
      (s b).regs.read 19)
    (hf24 : ∀ b, (fqM (U b).mem M H P H').read64 ((s false).sp + 0xffffffffffffffe0#64 + 0x10#64 + 8#64) =
      (s b).regs.read 20)
    (hWU : ∀ b, Q772.Wrote (AU b) (U b).mem (fqM (U b).mem M H P H'))
    (hAU : ∀ b a, AU b a → MFp p.L p.st p.rs p.fl p.stackLo (s b) a ∧ IsRw (U b).mem a ∧
      ¬ FrozenStatic a ∧ ¬ InGot a)
    (hMLU : ∀ a, (U false).mem.read8 a = (U true).mem.read8 a →
      (fqM (U false).mem M H P H').read8 a = (fqM (U true).mem M H P H').read8 a)
    (hrs : w.rs = p.rs)
    (hPost : ∀ b (v : State), v.mem = fqM (U b).mem M H P H' → v.os = (U b).os →
      v.tpidrEl0 = (U b).tpidrEl0 →
      StateInv w.st ∧ AvailNotLazy v w.st ∧ MExtraInv w.st ∧ NoEmptyTrimmed w.st ∧
      MBody env p.L w.st p.rs p.fl v ∧
      FreedMap env p.L p.st w.st p.rs ((U b).regs.read 0) ((U b).regs.read 1)) :
    TR k s U (QN env p s) := by
  have hw := c.win V
  have h32 := hw.1
  have hlt := c.hlt h32
  have hBn : ((s false).sp + 0xffffffffffffffe0#64).toNat = (s false).sp.toNat - 0x20 :=
    toNat_subc _ 0x20 h32 (by decide) (by decide)
  have hstk := fun b => (c.regs V b).2.2
  have AB : ∀ b, AbiReturn (T b) (U b) := fun b => (hpost b).2.2.1.1
  have WT : ∀ b, Q772.Wrote (AT b) (s b).mem (T b).mem := fun b => by rw [(hT b).mem]; exact hWT b
  -- the state after the call
  have hU0 : ∀ b, SV (U b) (U b) 0x100b724#64 ((s false).sp + 0xffffffffffffffe0#64) (U b).mem
      (fun j => (U b).regs.read j) none (U b).os := fun b =>
    ⟨(AB b).2.1.trans (((hT b).regs 30).trans (u30 b)), (AB b).2.2.1.trans (hT b).sp, rfl, fun _ => rfl,
      fun _ h => (by cases h), rfl, (AB b).1, (hpost b).2.1.trans (hT b).dit, rfl, rfl, rfl, rfl,
      Q772.code_of_loaded (hld b)⟩
  have uR : ∀ b (j : BitVec 5), 19 ≤ j.toNat → j.toNat ≤ 29 → (U b).regs.read j = u b j := fun b j h1 h2 =>
    ((AB b).2.2.2.1 j h1 h2).trans ((hT b).regs j)
  refine stJ_q837l hU0 hlt 0xa724 (.b 0xfffffffffffffe20#64) 0x100b544#64 rfl
    (fun b => by rw [k_x_b, (hU0 b).pc]; rfl) (fun T1 hT1 => ?_)
  refine metaRun2 (M := M) (H := H) (P := P) (H' := H') hT1 hlt
    (fun b => (uR b 19#5 (by decide) (by decide)).trans (u19 b))
    (fun b => (uR b 20#5 (by decide) (by decide)).trans (u20 b))
    r0 r8 r16 r24 r32 hH rH hP rP hH' rH' (fun T2 hT2 => ?_)
  obtain ⟨w2, hT2⟩ := Q812CF4.bchoose hT2
  have hY : ∀ b, (fqM (U b).mem M H P H').read64 ((s false).sp + 0xffffffffffffffe0#64 + 8#64) =
      (s false).regs.read 30 := fun b => by rw [hf8 b, c.x30 b]
  refine epiN (Y := (s false).regs.read 30) (fun b => (hT2 b).1) (B_add _) hlt (fun b => c.sp b)
    (B_al h32 (by have := c.al false; exact this)) (fun b => c.ra_ne b _ (by decide) (by decide))
    hfr hY (fun T4 hT4 => ?_)
  -- the final state
  have WU : ∀ b, Q772.Wrote (AU b) (U b).mem (T4 b).mem := fun b => by rw [(hT4 b).mem]; exact hWU b
  have r4 : ∀ b (j : BitVec 5), (T4 b).regs.read j = upd (upd (upd (upd (w2 b) 19#5
      ((fqM (U b).mem M H P H').read64 ((s false).sp + 0xffffffffffffffe0#64 + 0x10#64))) 20#5
      ((fqM (U b).mem M H P H').read64 ((s false).sp + 0xffffffffffffffe0#64 + 0x10#64 + 8#64))) 29#5
      ((fqM (U b).mem M H P H').read64 ((s false).sp + 0xffffffffffffffe0#64))) 30#5
      ((s false).regs.read 30) j := fun b j => (hT4 b).regs j
  -- the registers at the end: x0/x1 the nested call's, x19-x30 the entry's
  have e0 : ∀ b, (T4 b).regs.read 0#5 = (U b).regs.read 0#5 := fun b => by
    rw [r4]; simp only [upd]; simp; exact (hT2 b).2.1
  have e1 : ∀ b, (T4 b).regs.read 1#5 = (U b).regs.read 1#5 := fun b => by
    rw [r4]; simp only [upd]; simp; exact (hT2 b).2.2.1
  have e19 : ∀ b (j : BitVec 5), 19 ≤ j.toNat → j.toNat ≤ 30 → (T4 b).regs.read j = (s b).regs.read j := by
    intro b j h1 h2
    rw [r4]
    by_cases j30 : j = 30#5
    · subst j30; simp [upd]; exact (c.x30 b).symm
    by_cases j29 : j = 29#5
    · subst j29; simp [upd, hf0]
    by_cases j20 : j = 20#5
    · subst j20; simp [upd, hf24]
    by_cases j19 : j = 19#5
    · subst j19; simp [upd, hf16]
    have h21 : 21 ≤ j.toNat := by
      rcases Nat.lt_or_ge j.toNat 21 with h | h
      · exfalso
        rcases (show j.toNat = 19 ∨ j.toNat = 20 by omega) with e | e
        · exact j19 (BitVec.eq_of_toNat_eq (by simpa using e))
        · exact j20 (BitVec.eq_of_toNat_eq (by simpa using e))
      · exact h
    simp only [upd, j30, j29, j20, j19, if_false]
    rw [(hT2 b).2.2.2.2.2 j h21]
    exact (uR b j (by omega) (by
      rcases Nat.lt_or_ge j.toNat 30 with h | h
      · omega
      · exfalso; exact j30 (BitVec.eq_of_toNat_eq (by have := j.isLt; simp; omega)))).trans
      (hv b j h21 j29 j30)
  have e31 : ∀ b, (T4 b).regs.read 31#5 = (U b).regs.read 31#5 := fun b => by
    rw [r4]; simp only [upd]; simp; exact (hT2 b).2.2.2.2.2 31#5 (by decide)
  -- the caller's footprint holds the nested call's
  have fpIn : ∀ b a, MFp q.L q.st q.rs q.fl q.stackLo (T b) a → MFp p.L p.st p.rs p.fl p.stackLo (s b) a := by
    intro b a h
    rw [hqL, hqrs, hqfl, hqlo] at h
    rcases h with ⟨h1, h2, h3'⟩ | h | ⟨h1, h2⟩ | h | h
    · exact Or.inl ⟨hreg a h1, h2, fun ⟨x, hx, hr⟩ => h3' ⟨x, List.mem_append_left _ hx, hr⟩⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨by rw [← (WT b).perm]; exact h1, h2⟩))
    · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
      unfold stackBelow at *; rw [(hT b).sp, hBn] at h; rw [c.sp b]; omega
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  have hld4 : ∀ b, ImageLoaded (T4 b) := fun b =>
    imageLoaded_ofG (hld b) (WU b) (fun x hx => ⟨(hAU b x hx).2.1, (hAU b x hx).2.2.2⟩)
  -- inner secrets lie in the caller's
  have secIn : ∀ a, ¬ (nSecOut p (s false)).mem a → ¬ (nSecOut q (T false)).mem a := by
    intro a ha hq'
    simp only [nSecOut, mSecOut, Arm64Ct.Secrets.afterCall, hq, secQ, hqlo] at hq' ha
    apply ha
    rcases hq' with (h | h) | h
    · exact Or.inl h
    · right
      have := (hstk false).1; unfold ntFreeStack at this
      unfold Win at h; unfold stackBelow; omega
    · right
      unfold stackBelow at *; rw [(hT false).sp, hBn] at h; omega
  have hQ : QN env p s T4 := by
    obtain ⟨lr, lvl, lvh, lf, lp, lv, lm, lsp, lpc, ltp, lfp, ldit, lex, lst, los⟩ := hlow
    obtain ⟨cr, -, -, -, -, -, -, -, -, ctp, -, -, -, -, -⟩ := c.low
    refine ⟨fun b => Or.inl ⟨(hT4 b).status, (hT4 b).pc.trans (c.x30 b).symm, (hT4 b).sp.trans (c.sp b).symm⟩,
      hld4 false, hld4 true, w, ?_, fun b => ?_⟩
    · refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => absurd trivial hi, fun h => absurd trivial h,
        fun a => ?_, fun a => ?_, fun a ha => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [nSecOut, mSecOut, Arm64Ct.Secrets.afterCall, not_or, not_and, Decidable.not_not] at hi
        by_cases h19 : 19 ≤ i.toNat ∧ i.toNat ≤ 30
        · rw [e19 false i h19.1 h19.2, e19 true i h19.1 h19.2]; exact cr i hi.1
        by_cases h31 : i = 31#5
        · subst h31; rw [e31, e31]
          refine lr 31#5 ?_
          simp only [nSecOut, mSecOut, Arm64Ct.Secrets.afterCall, hq, secQ]
          simp; exact hi.1
        have h18 : i.toNat ≤ 18 := by
          have := i.isLt
          rcases Nat.lt_or_ge i.toNat 19 with h | h
          · omega
          · exfalso
            rcases Nat.lt_or_ge i.toNat 31 with h' | h'
            · exact h19 ⟨h, by omega⟩
            · exact h31 (BitVec.eq_of_toNat_eq (by simp; omega))
        have h2 := hi.2 h18
        by_cases h0 : i = 0#5
        · subst h0; rw [e0, e0]
          refine lr 0#5 ?_
          simp [nSecOut, mSecOut, Arm64Ct.Secrets.afterCall, hq, secQ]
        · have := h2 h0; subst this; rw [e1, e1]
          refine lr 1#5 ?_
          simp [nSecOut, mSecOut, Arm64Ct.Secrets.afterCall, hq, secQ]
      · rw [(hT4 false).vregs, (hT4 true).vregs]
        refine lvl i ?_
        simp only [nSecOut, mSecOut, Arm64Ct.Secrets.afterCall, hq, secQ, not_or] at hi ⊢
        exact hi
      · rw [(WU false).perm, (WU true).perm]; exact lp a
      · rw [(WU false).vm, (WU true).vm]; exact lv a
      · rw [(hT4 false).mem, (hT4 true).mem]; exact hMLU a (lm a (secIn a ha))
      · rw [(hT4 false).sp, (hT4 true).sp]
      · rw [(hT4 false).pc, (hT4 true).pc]
      · rw [(hT4 false).tp, (hT4 true).tp]; exact ltp
      · rw [(hT4 false).fpsr, (hT4 true).fpsr]; exact lfp
      · rw [(hT4 false).dit, (hT4 true).dit]
      · rw [(hT4 false).excl, (hT4 true).excl]; exact lex
      · rw [(hT4 false).status, (hT4 true).status]
      · rw [(hT4 false).os, (hT4 true).os]; exact los
    · have h := hT4 b
      obtain ⟨ek1, ek2, ek3⟩ := (hpost b).1
      obtain ⟨⟨ab, mf, pk, o1, o2, o3, o4, o5, o6, o7⟩, pall, pphys, pbrk, -, -⟩ := (hpost b).2.2
      have tpU : (U b).tpidrEl0 = (s b).tpidrEl0 := by rw [ek1, (hT b).tp, (hE b).2.1]
      have osT : (T b).os = (s b).os := (hT b).os
      obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hPost b (T4 b) h.mem h.os (by rw [h.tp])
      refine ⟨⟨by rw [h.tp, tpU], fun a ha => ⟨?_, ?_⟩, fun a ha => ?_⟩, by rw [h.dit, c.dit b], ?_⟩
      · rw [(WU b).perm, (ek2 a ha).1, (WT b).perm]
      · rw [(WU b).vm, (ek2 a ha).2, (WT b).vm]
      · rw [(WU b).rd a (fun hA' => (hAU b a hA').2.2.1 ha), ek3 a ha,
          (WT b).rd a (fun hA' => (hAT b a hA').2.2.1 ha)]
      refine ⟨⟨⟨h.status, h.pc.trans (c.x30 b).symm, h.sp.trans (c.sp b).symm,
          fun i h1 h2 => e19 b i h1 (by omega), fun i h1 h2 => ?_⟩, fun a ha => ?_, fun a ha => ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun a => ?_, ?_, ?_, hrs, p1, p2, p3, p4, p5,
          ?_⟩
      · rw [h.vregs, ab.2.2.2.2 i h1 h2, (hT b).vregs, (hE b).1]
      · have nU : ¬ AU b a := fun hA' => ha (hAU b a hA').1
        have nT : ¬ AT b a := fun hA' => ha (hAT b a hA').1
        obtain ⟨m1, m2, m3⟩ := mf a (fun hI => ha (fpIn b a hI))
        exact ⟨by rw [(WU b).perm, m1, (WT b).perm], by rw [(WU b).vm, m2, (WT b).vm],
          by rw [(WU b).rd a nU, m3, (WT b).rd a nT]⟩
      · obtain ⟨k1, k2⟩ := pk a ha
        exact ⟨by rw [(WU b).perm, k1, (WT b).perm], by rw [(WU b).vm, k2, (WT b).vm]⟩
      · rw [h.os, o1, osT]
      · rw [h.os, o2, osT]
      · rw [h.os, o3, osT]
      · rw [h.os, o4, osT]
      · rw [h.os, o5, osT]
      · rw [h.os, o6, osT]
      · rw [h.os, o7, osT]
      · exact ⟨by rw [(WU b).perm, (pall a).1, (WT b).perm], by rw [(WU b).vm, (pall a).2, (WT b).vm]⟩
      · show (T4 b).os.physMemAvail = (s b).os.physMemAvail
        rw [h.os]; exact pphys.trans (by show (T b).os.physMemAvail = _; rw [osT])
      · rw [h.os, pbrk, osT]
      · show FreedMap env p.L p.st w.st p.rs ((T4 b).regs.read 0#5) ((T4 b).regs.read 1#5)
        rw [e0, e1]; exact p6
  exact Arm64Ct.treach_done (fun b => Or.inl (hQ.1 b)) hQ

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_N11
/-!
# q812 `nontrivial_free` (Brief S): pushing an in-flight `meta` on the free ring

After the nested call, `free_meta(g)` queues `g`'s `meta` `M` (in flight during the call) on the free
ring. `flight_form`: a carved slot is `MS` and lies in a `meta_area` page. `si_push`: `StateInv`
survives appending such an `M` (on neither the ring nor a group). `mrep_push`: `MRep` of the state
with `M` appended, from `MRep` before, the stores `HQ` (`M`'s 40 bytes, the ring's links, the ring
head), the new head word and the ring's links.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812NF

section
variable {X : MallocngState} {M : BitVec 64} {env : HeapEnv} {rs : List (BitVec 64 × Nat)}

/-- A carved `meta` slot: `MS`, its 40 bytes in a `meta_area` page. -/
theorem flight_form (hsi : StateInv X)
    (h : ∃ ma ∈ X.metaAreas, ∃ k < ma.carvedSlots, M = ma.base + BitVec.ofNat 64 (24 + 40 * k)) :
    MS M ∧ (∀ y, y < 40 → InMetaArea X (M + BitVec.ofNat 64 y)) ∧ M ≠ 0#64 := by
  obtain ⟨ma, hma, k, hk, rfl⟩ := h
  have hc := si_metaAreas hsi ma hma
  unfold META_AREA_NSLOTS PURE_USER_VA_LIMIT PURE_MMAP_MIN_ADDR at hc
  refine ⟨⟨ma.base, k, hc.2.1, hc.2.2.2.1, by omega, rfl⟩, fun y hy => ?_, fun h0 => ?_⟩
  · rw [add_ofNat_add_q837l]; exact inMeta_of hsi hma (by omega)
  · have := congrArg BitVec.toNat h0
    rw [toNat_add_ofNat_q837l _ _ (by omega)] at this
    simp at this

/-- `StateInv` with a carved slot appended to the free ring. -/
theorem si_push (hsi : StateInv X)
    (hM : ∃ ma ∈ X.metaAreas, ∃ k < ma.carvedSlots, M = ma.base + BitVec.ofNat 64 (24 + 40 * k))
    (hMF : M ∉ X.freeMetaRing) (hMg : M ∉ X.groups.map GroupDesc.metaAddr) :
    StateInv { X with freeMetaRing := X.freeMetaRing ++ [M] } := by
  have hM0 := (flight_form hsi hM).2.2
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20, c21, c22, c23, c24, c25, c26, c27, c28⟩ := hsi
  refine ⟨c1, c2, c3, c4, c5, c6, fun h0 => ?_, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18,
    ?_, ?_, c21, c22, ?_, c24, c25, c26, c27, c28⟩
  · obtain ⟨ma, hma, -⟩ := hM
    have := (c7 h0).2.2.2.2.1
    rw [this] at hma; cases hma
  · exact List.nodup_append.2 ⟨c19, by simp, fun a ha b hb e => by
      simp at hb; subst hb; subst e; exact hMF ha⟩
  · intro m hm
    rcases List.mem_append.1 hm with hm | hm
    · exact c20 m hm
    · simp at hm; subst hm; exact ⟨hM0, hM⟩
  · intro m hm
    rcases List.mem_append.1 hm with hm | hm
    · exact c23 m hm
    · simp at hm; subst hm; exact hMg

theorem hw_meta' (hsi : StateInv X) (hMa : ∀ y, y < 40 → InMetaArea X (M + BitVec.ofNat 64 y))
    {a : BitVec 64} (h : HW X M a) : InMetaArea X a := by
  rcases h with ⟨y, hy, rfl⟩ | ⟨f, hf, y, hy, rfl⟩
  · exact hMa y hy
  · obtain ⟨_, ma, hma, k, hk, rfl⟩ := si_freeMeta hsi f hf
    have hk' := (si_metaAreas hsi ma hma).2.2.2.2
    unfold META_AREA_NSLOTS at hk'
    rw [add_ofNat_add_q837l]; exact inMeta_of hsi hma (by omega)

theorem ew_img' (hsi : StateInv X) (hsep : MSep env X rs)
    (hMa : ∀ y, y < 40 → InMetaArea X (M + BitVec.ofNat 64 y))
    {a : BitVec 64} (h : InImage a) (hn : ¬ CW a) : ¬ EW X M a :=
  fun h' => h'.elim (fun hh => (hsep.1 a (Or.inr (Or.inl (hw_meta' hsi hMa hh)))).2.2.2 h) hn

theorem ew_fp' (hsi : StateInv X) (hsep : MSep env X rs)
    (hMa : ∀ y, y < 40 → InMetaArea X (M + BitVec.ofNat 64 y))
    {x : GroupDesc} (hx : x ∈ X.groups) {y : Nat} (hy : y < fpLen x) :
    ¬ EW X M (x.groupAddr + BitVec.ofNat 64 y) := by
  have Fx := gfacts (si_wf hsi x hx)
  have hfp : InFp x (x.groupAddr + BitVec.ofNat 64 y) := by
    have := Fx.bound
    unfold InFp InRange; rw [toNat_add_ofNat_q837l _ _ (by omega)]; omega
  have htop := fp_top hsi _ x hx (Nat.lt_succ_self _) hfp
  refine ew_reg hsi hsep (Or.inl htop) (fun h => ?_)
  have h3 := hsep.2.2.1 _ htop
  rcases hsep.2.2.2.2.2.1 _ (hw_meta' hsi hMa h) with h' | h'
  · exact h3.1 h'
  · exact h3.2 h'

theorem hq_ew {a : BitVec 64} (h : HQ X M a) : EW X M a := by
  rcases h with h | ⟨j, hj, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨j, Or.inl hj, rfl⟩

/-- `MRep` after `free_meta` of an in-flight `meta`. -/
theorem mrep_push (hsi : StateInv X) (hsep : MSep env X rs)
    (hM : ∃ ma ∈ X.metaAreas, ∃ k < ma.carvedSlots, M = ma.base + BitVec.ofNat 64 (24 + 40 * k))
    (hMg : M ∉ X.groups.map GroupDesc.metaAddr)
    {s1 s2 : State} (h1 : MRep s1 X) (W : Q772.Wrote (HQ X M) s1.mem s2.mem)
    (hhead : U64At s2.mem (mallocCtxAddr + 0x10#64) ((X.freeMetaRing ++ [M]).headD 0#64))
    (hfree : ∀ i (h : i < (X.freeMetaRing ++ [M]).length),
      FreeMetaRep s2.mem (X.freeMetaRing ++ [M]) i ((X.freeMetaRing ++ [M])[i]'h))
    (hb : s2.os.brk = s1.os.brk) (hbs : s2.os.brkStart = s1.os.brkStart) :
    MRep s2 { X with freeMetaRing := X.freeMetaRing ++ [M] } := by
  obtain ⟨hMs, hMa, -⟩ := flight_form hsi hM
  have hp : PV s1.mem s2.mem := fun a => ⟨W.perm a, W.vm a⟩
  have WE : Q772.Wrote (EW X M) s1.mem s2.mem := W.mono_q837l (fun a h => hq_ew h)
  obtain ⟨hctx, hmas, hfree0, hgroups, hav, hb1, hb2⟩ := h1
  have hC : ∀ o, (o < 0x3a0 ∧ ¬ (0x10 ≤ o ∧ o < 0x18)) →
      s2.mem.read8 (mallocCtxAddr + BitVec.ofNat 64 o) =
        s1.mem.read8 (mallocCtxAddr + BitVec.ofNat 64 o) := by
    intro o ho
    refine W.rd _ (fun h => ?_)
    rcases h with h | ⟨j, hj, he⟩
    · exact (hsep.1 _ (Or.inr (Or.inl (hw_meta' hsi hMa h)))).2.2.2
        (heapStatic_image (ctx_hs o ho.1))
    · have := ctx_inj ho.1 (by omega) he
      exact ho.2 (by omega)
  refine ⟨?_, fun ma hma' => ?_, hfree, fun y hy => ?_, fun i hi => by rw [(hp _).1]; exact hav i hi,
    by rw [hb]; exact hb1, by rw [hbs]; exact hb2⟩
  · dsimp only [CtxRep] at hctx ⊢
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
      c20⟩ := hctx
    refine ⟨bytesAt_off0 hp _ hC (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) c1,
      bytesAt_off hp _ hC 0x08 (fun i hi => by rw [len_leBytes32_q837l] at hi; omega) c2,
      bytesAt_off hp _ hC 0x0c (fun i hi => by rw [len_leBytes32_q837l] at hi; omega) c3,
      hhead,
      bytesAt_off hp _ hC 0x18 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) c5,
      bytesAt_off hp _ hC 0x20 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) c6,
      bytesAt_off hp _ hC 0x28 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) c7,
      bytesAt_off hp _ hC 0x30 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) c8,
      bytesAt_off hp _ hC 0x38 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) c9,
      bytesAt_off hp _ hC 0x40 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) c10,
      bytesAt_off hp _ hC 0x48 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) c11,
      fun sc hsc => bytesAt_off hp _ hC _ (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) (c12 sc hsc),
      fun sc hsc => bytesAt_off hp _ hC _ (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) (c13 sc hsc),
      fun i hi => bytesAt_off hp _ hC _ (fun j hj => by simp at hj; omega) (c14 i hi),
      fun i hi => bytesAt_off hp _ hC _ (fun j hj => by simp at hj; omega) (c15 i hi),
      bytesAt_off hp _ hC 0x390 (fun j hj => by simp at hj; omega) c16,
      bytesAt_off hp _ hC 0x391 (fun j hj => by simp at hj; omega) c17,
      bytesAt_off hp _ hC 0x398 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) c18,
      bytesAt_off0 hp mallocLockAddr (Q := fun i => i < 4)
        (fun i hi => WE.rd _ (ew_img' hsi hsep hMa (heapStatic_image (lock_hs i hi)) (lock_notCW i hi)))
        (fun i hi => by rw [len_leBytes32_q837l] at hi; exact hi) c19,
      bytesAt_off0 hp mallocReplacedAddr (Q := fun i => i < 4)
        (fun i hi => WE.rd _ (ew_img' hsi hsep hMa (heapStatic_image (repl_hs i hi)) (repl_notCW i hi)))
        (fun i hi => by rw [len_leBytes32_q837l] at hi; exact hi) c20⟩
  · obtain ⟨m1, m2, m3, m4⟩ := hmas ma hma'
    have hQ : ∀ y, y < 24 →
        s2.mem.read8 (ma.base + BitVec.ofNat 64 y) = s1.mem.read8 (ma.base + BitVec.ofNat 64 y) :=
      fun y hy => WE.rd _ (ew_hdr hsi hsep hMs hma' hy)
    exact ⟨rwAt_tr hp m1, bytesAt_off0 hp _ hQ (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) m2,
      fun hn => bytesAt_off hp _ hQ 8 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) (m3 hn),
      bytesAt_off hp _ hQ 16 (fun i hi => by rw [len_leBytes32_q837l] at hi; omega) m4⟩
  · have hmne : y.metaAddr ≠ M := fun e => hMg (e ▸ List.mem_map_of_mem hy)
    exact groupRep_tr hp (gfacts (si_wf hsi y hy))
      (fun z hz _ => WE.rd _ (ew_fp' hsi hsep hMa hy hz))
      (fun z hz => WE.rd _ (ew_meta hsi hsep hy hmne hMs hz)) (hgroups y hy)

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_N12
/-!
# q812 `nontrivial_free` (Brief S): `free_meta` of the in-flight `meta` after the nested call

`PQ X M m`: the facts `free_meta(M)` needs on the memory `m` at the nested call's return, for the
pure state `X` the call returned (its free ring represented and read-write, `M` a carved slot off
the ring, the written heap bytes off the image). `PQ.of`: from `StateInv X` and `MBody … (fl ++ [M])`.
Then, with `H` the ring's head and `P` its tail: the reads of `metaRun2` (`PQ.reads`), the written
set (`PQ.wrote`), the new ring (`PQ.free`) and head word (`PQ.head`) after `fqM m M H P H`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812L2

section
variable {X : MallocngState} {M : BitVec 64} {m : Memory}

theorem fl_last {fl : List (BitVec 64)} (h : FlightOk X (fl ++ [M])) :
    (∃ ma ∈ X.metaAreas, ∃ k < ma.carvedSlots, M = ma.base + BitVec.ofNat 64 (24 + 40 * k)) ∧
    M ∉ X.freeMetaRing ∧ M ∉ X.groups.map GroupDesc.metaAddr :=
  h.2 M (List.mem_append_right _ (List.mem_singleton_self _))

theorem meta_rw' (h : ∀ ma ∈ X.metaAreas, MetaAreaRep m X.secret ma) {a : BitVec 64}
    (ha : InMetaArea X a) : IsRw m a := by
  obtain ⟨ma, hma, hr⟩ := ha
  have := (h ma hma).1 (a.toNat - ma.base.toNat) (by unfold InRange at hr; omega)
  have e : ma.base + BitVec.ofNat 64 (a.toNat - ma.base.toNat) = a := by
    apply BitVec.eq_of_toNat_eq
    unfold InRange at hr
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := a.isLt
    rw [Nat.mod_eq_of_lt (show a.toNat - ma.base.toNat < 2 ^ 64 by omega)]
    rw [show ma.base.toNat + (a.toNat - ma.base.toNat) = a.toNat by omega]
    exact Nat.mod_eq_of_lt a.isLt
  rwa [e] at this

theorem ctx_head_rw {v : BitVec 64} (h : U64At m (mallocCtxAddr + 0x10#64) v) {j : Nat}
    (hj : 0x10 ≤ j ∧ j < 0x18) : IsRw m (mallocCtxAddr + BitVec.ofNat 64 j) := by
  have := (h (j - 0x10) (by simp [leBytes64]; omega)).1
  rw [show (0x10#64 : BitVec 64) = BitVec.ofNat 64 0x10 from rfl, add_ofNat_add_q837l,
    show 0x10 + (j - 0x10) = j by omega] at this
  exact this

theorem free_inMeta (hsi : StateInv X) {f : BitVec 64} (hf : f ∈ X.freeMetaRing) {y : Nat}
    (hy : y < 40) : InMetaArea X (f + BitVec.ofNat 64 y) := by
  obtain ⟨_, ma, hma, k, hk, rfl⟩ := si_freeMeta hsi f hf
  have hk' := (si_metaAreas hsi ma hma).2.2.2.2
  unfold META_AREA_NSLOTS at hk'
  rw [add_ofNat_add_q837l]; exact inMeta_of hsi hma (by omega)

theorem PQ.of (hsi : StateInv X) {env : HeapEnv} {L : Live} {rs : List (BitVec 64 × Nat)}
    {fl : List (BitVec 64)} {s : State} (hb : MBody env L X rs (fl ++ [M]) s) : PQ X M s.mem := by
  obtain ⟨hrep, hsep, -, -, -, -, -, -, -, -, hfl, -, -⟩ := hb
  obtain ⟨hMc, hMF, hMg⟩ := fl_last hfl
  obtain ⟨hMs, hMa, -⟩ := flight_form hsi hMc
  exact ⟨fun f hf => freeForm hsi hf, hMs, hMF, si_fnd hsi, fun f hf => (si_freeMeta hsi f hf).1,
    hrep.2.2.1, hrep.1.2.2.2.1, fun y hy => meta_rw' hrep.2.1 (hMa y hy),
    fun f hf y hy => meta_rw' hrep.2.1 (free_inMeta hsi hf (by omega)),
    fun j hj => ctx_head_rw hrep.1.2.2.2.1 hj,
    fun a h => (hsep.1 a (Or.inr (Or.inl (hw_meta' hsi hMa h)))).2.2.2⟩

theorem PQ.hP (Q : PQ X M m) :
    X.freeMetaRing.headD 0#64 ≠ 0#64 → ringPrev X.freeMetaRing 0 ∈ X.freeMetaRing ∧
      X.freeMetaRing.headD 0#64 ∈ X.freeMetaRing := fun hH => head_last_mem hH

/-- The reads and read-write words of `metaRun2`. -/
theorem PQ.reads (Q : PQ X M m) :
    let H := X.freeMetaRing.headD 0#64
    let P := ringPrev X.freeMetaRing 0
    ((mZ m M).read64 (mallocCtxAddr + 0x10#64) = H ∧
      (mZ m M).canRead (mallocCtxAddr + 0x10#64) 8 = true) ∧
    (H = 0#64 → Q772.RwN m (mallocCtxAddr + 0x10#64) 8) ∧
    (H ≠ 0#64 → (mQ4 m M H).read64 H = P ∧ (mQ4 m M H).canRead H 8 = true) ∧
    (H ≠ 0#64 → Q772.RwN m (P + 8#64) 8) ∧
    (H ≠ 0#64 → (mQ6 m M H P).read64 (M + 8#64) = H ∧
      (mQ6 m M H P).canRead (M + 8#64) 8 = true) ∧
    (H ≠ 0#64 → Q772.RwN m H 8) := by
  intro H P
  have e10 : mallocCtxAddr + 0x10#64 = mallocCtxAddr + BitVec.ofNat 64 0x10 := rfl
  have hh0 : U64At m (mallocCtxAddr + BitVec.ofNat 64 0x10) H := by rw [← e10]; exact Q.head
  have hh3 : U64At (mZ m M) (mallocCtxAddr + BitVec.ofNat 64 0x10) H :=
    keepH (mZ_wroteM Q.rM) (fun a ⟨y, hy, he⟩ => Q.hHW a (Or.inl ⟨y, hy, he⟩))
      (fun i hi => by rw [ctx_off]; exact heapStatic_image (ctx_hs _ (by omega))) hh0
  refine ⟨by rw [e10]; exact Q812C.u64_read hh3, fun _ i hi => by
      rw [e10, ctx_off]; exact Q.rC _ (by omega), ?_⟩
  have WZ : Q772.Wrote (fun _ => True) m (mZ' m M) := (mZ'_wroteM Q.rM).mono_q837l (fun _ _ => trivial)
  have rwM0 : Q772.RwN m M 8 := fun i hi => Q.rM i (by omega)
  have rwM8 : Q772.RwN m (M + 8#64) 8 := fun i hi => by rw [off8]; exact Q.rM _ (by omega)
  have hF := Q.hP
  have rwP8 : H ≠ 0#64 → Q772.RwN m (P + 8#64) 8 := fun hH i hi => by
    rw [off8]; exact Q.rF P (hF hH).1 _ (by omega)
  refine ⟨fun hH => ?_, rwP8, fun hH => ?_, fun hH i hi => Q.rF H (hF hH).2 i (by omega)⟩
  · have hl := headD_ne_nil hH
    have hw0 := (Q.hold 0 hl).1
    rw [getElem0_headD hl] at hw0
    have hHX := (hF hH).2
    have hHM : H ≠ M := fun e => Q.mF (e ▸ hHX)
    have hw3 := keepZ Q.mms (Q.fms H hHX) hHM (o1 := 0) (by omega) (off0 H) Q.rM hw0
    exact Q812C.u64_read (keepW (Q.fms H hHX) Q.mms (o1 := 0) (o2 := 8) (by omega) (by omega)
      (Or.inl hHM) (off0 H) (off8 _) (WZ.rwN rwM8) H hw3)
  · have hPX := (hF hH).1
    have hMP : M ≠ P := fun e => Q.mF (e ▸ hPX)
    have W1 := tW WZ rwM8 H
    have W2 := tW W1 rwM0 P
    have h1 : U64At (mQ4 m M H) (M + 8#64) H := u64w (WZ.rwN rwM8)
    have h2 := keepW Q.mms Q.mms (o1 := 8) (o2 := 0) (by omega) (by omega) (Or.inr (Or.inr (by omega)))
      (off8 _) (off0 _) (W1.rwN rwM0) P h1
    exact Q812C.u64_read (keepW Q.mms (Q.fms P hPX) (o1 := 8) (o2 := 8) (by omega) (by omega)
      (Or.inl hMP) (off8 _) (off8 P) (W2.rwN (rwP8 hH)) M h2)

theorem PQ.wrote (Q : PQ X M m) :
    Q772.Wrote (HQ X M) m (fqM m M (X.freeMetaRing.headD 0#64) (ringPrev X.freeMetaRing 0)
      (X.freeMetaRing.headD 0#64)) :=
  fqM_wroteH Q.rM Q.rF Q.rC Q.hP

theorem PQ.free (Q : PQ X M m) :
    ∀ i (h : i < (X.freeMetaRing ++ [M]).length),
      FreeMetaRep (fqM m M (X.freeMetaRing.headD 0#64) (ringPrev X.freeMetaRing 0)
        (X.freeMetaRing.headD 0#64)) (X.freeMetaRing ++ [M]) i ((X.freeMetaRing ++ [M])[i]'h) := by
  have FQ' : FQ X.freeMetaRing M m (X.freeMetaRing.headD 0#64) (ringPrev X.freeMetaRing 0)
      (X.freeMetaRing.headD 0#64) :=
    { fms := Q.fms, mms := Q.mms, mF := Q.mF, nd := Q.nd, nz := Q.nz, hold := Q.hold, hH := rfl,
      hP := fun _ => rfl, hH' := rfl, rM := Q.rM, rF := Q.rF }
  exact fqM_free FQ' (fun j hj => heapStatic_image (by
      rw [show (0x10#64 : BitVec 64) = BitVec.ofNat 64 0x10 from rfl, ctx_off]; exact ctx_hs _ (by omega)))
    (fun a ha => Q.hHW a ha)
    (fun j hj => by rw [show (0x10#64 : BitVec 64) = BitVec.ofNat 64 0x10 from rfl, ctx_off]
                    exact Q.rC _ (by omega))

theorem PQ.headW (Q : PQ X M m) {H P H' : BitVec 64} (hH : H = X.freeMetaRing.headD 0#64)
    (hP : H ≠ 0#64 → P ∈ X.freeMetaRing ∧ H' ∈ X.freeMetaRing) :
    U64At (fqM m M H P H') (mallocCtxAddr + 0x10#64) ((X.freeMetaRing ++ [M]).headD 0#64) := by
  have e10 : mallocCtxAddr + 0x10#64 = mallocCtxAddr + BitVec.ofNat 64 0x10 := rfl
  by_cases h0 : H = 0#64
  · have hnil : X.freeMetaRing = [] := by
      cases hf : X.freeMetaRing with
      | nil => rfl
      | cons f l =>
        exfalso; rw [hf] at hH; simp at hH
        exact Q.nz f (by rw [hf]; exact List.mem_cons_self) (by rw [← hH, h0])
    rw [hnil]
    have WY := mQE0_wrote (X := X) Q.rM
    unfold fqM
    rw [if_pos h0]
    unfold mQE
    exact u64w (fun i hi => WY.isRw_q837l (by rw [e10, ctx_off]; exact Q.rC _ (by omega)))
  · obtain ⟨hPm, hH'm⟩ := hP h0
    have hne : X.freeMetaRing ≠ [] := by
      intro hn; rw [hn] at hH; exact h0 hH
    have ehd : (X.freeMetaRing ++ [M]).headD 0#64 = X.freeMetaRing.headD 0#64 := by
      cases hf : X.freeMetaRing with
      | nil => exact absurd hf hne
      | cons f l => rfl
    rw [ehd, e10]
    have h2 := Q.head
    rw [e10] at h2
    have WN := fqM_wroteN (X := X) (M := M) (m := m) Q.rM Q.rF h0 hPm hH'm
    exact ctx_keep WN (fun i hi => nHW Q.hHW (by simp [leBytes64] at hi; omega)) h2

theorem PQ.headWord (Q : PQ X M m) :
    U64At (fqM m M (X.freeMetaRing.headD 0#64) (ringPrev X.freeMetaRing 0) (X.freeMetaRing.headD 0#64))
      (mallocCtxAddr + 0x10#64) ((X.freeMetaRing ++ [M]).headD 0#64) :=
  Q.headW rfl Q.hP

/-- Both runs' `fqM` agree where the memories do. -/
theorem fqM_congr {m₁ m₂ : Memory} {a : BitVec 64} (h : m₁.read8 a = m₂.read8 a) (M H P H' : BitVec 64) :
    (fqM m₁ M H P H').read8 a = (fqM m₂ M H P H').read8 a := by
  unfold fqM mQE mQN mQ6 mQ4 mZ' mZ
  split
  · exact rd_w64_congr (rd_w64_congr (rd_w64_congr (rd_w64_congr (rd_w64_congr (rd_w64_congr
      (rd_w64_congr (rd_w64_congr h _ _) _ _) _ _) _ _) _ _) _ _) _ _) _ _
  · exact rd_w64_congr (rd_w64_congr (rd_w64_congr (rd_w64_congr (rd_w64_congr (rd_w64_congr
      (rd_w64_congr (rd_w64_congr (rd_w64_congr h _ _) _ _) _ _) _ _) _ _) _ _) _ _) _ _) _ _

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_N13
/-!
# q812 `nontrivial_free` (Brief S): the state after `free_meta` of the in-flight `meta`

`pushS X M`: `X` with `M` appended to the free ring. `post_push`: from the nested call's post
clauses for `X` at `u` with `M` in flight (`StateInv`, `AvailNotLazy`, `MExtraInv`, `NoEmptyTrimmed`,
`MBody … (fl ++ [M])`), the same clauses for `pushS X M` at any `v` whose memory is `fqM` of `u`'s
(`fl` in flight). `freed_push`: the outer `FreedMap` (from the caller's state `st`) from the inner
one (from the inner state `Zi`), given that `Zi`'s regions and groups are `st`'s (`RT`, both ways)
with the same physical memory, `initDone` and `nextAllocId`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812L2

/-- `mbody_tr` with a new list of `meta`s in flight. -/
theorem mbody_tr' {st st' : MallocngState} {env : HeapEnv} {L : Live} {rs : List (BitVec 64 × Nat)}
    {fl fl' : List (BitVec 64)}
    {s s' : State} (h : MBody env L st rs fl s) (R : RT st st') (hrep : MRep s' st')
    (hub : userBlocks st' = userBlocks st)
    (hav1 : st'.availMetaAreas = st.availMetaAreas) (hav2 : st'.availMetaAreaBrk = st.availMetaAreaBrk)
    (hinit : st'.initDone ≠ 0)
    (hcnt : 101 * st'.metaAreas.length =
      st'.groups.length + st'.freeMetaRing.length + st'.availMetaCount + fl'.length)
    (hfl : FlightOk st' fl')
    (hpv : ∀ a, s'.mem.perm a = s.mem.perm a ∧ s'.mem.vmMeta a = s.mem.vmMeta a)
    (himg : ∀ a, InImage a → ¬ HeapStatic a → s'.mem.read8 a = s.mem.read8 a) :
    MBody env L st' rs fl' s' := by
  obtain ⟨-, hsep, habs, hlive, -, x1, x2, x3, x4, -, -, l3, l48⟩ := h
  refine ⟨hrep, R.msep hsep, by unfold MAbs; rw [hub]; exact habs, ⟨hlive.1, fun f hf => ?_⟩,
    fun h0 => absurd h0 hinit, fun y hy hm i hi => ?_, fun a ha => ?_, ?_, fun a ha => ?_, hcnt, hfl,
    ?_, ?_⟩
  · refine ⟨(hlive.2 f hf).1, fun a ha => ?_⟩
    obtain ⟨y1, y2, y3⟩ := (hlive.2 f hf).2 a ha
    exact ⟨Q772.isRw_congr_q837l (hpv a) y1, y2, y3⟩
  · obtain ⟨x, hx, e⟩ := R.sub y hy
    obtain ⟨-, m1, a1⟩ := gKey_eq e
    rw [Q812X3.isAnon_congr (hpv _).2, ← a1]
    exact x1 x hx (by rw [m1]; exact hm) i (by rw [m1]; exact hi)
  · rw [(hpv a).1]; exact x2 a ha
  · intro h0; rw [hav1] at h0; obtain ⟨r, h1, h2, h3⟩ := x3 h0
    exact ⟨r, h1, by rw [hav2]; exact h2, by rw [hav1, hav2]; exact h3⟩
  · rw [(hpv a).1]
    exact x4 a (ha.imp_right (fun hb => R.brk.1 hb))
  · rw [himg _ image_l3 l3_not_hs]; exact l3
  · rw [readLe_congr 8 _ (fun j hj => himg _ (libc_image (libc_in j 48 (by omega)))
      (libc_not_hs (libc_in j 48 (by omega))))]
    exact l48

theorem rt_push (X : MallocngState) (M : BitVec 64) : RT X (pushS X M) :=
  ⟨fun y hy => ⟨y, hy, rfl⟩, rfl, rfl, rfl, rfl⟩

theorem flight_pop {X : MallocngState} {M : BitVec 64} {fl : List (BitVec 64)}
    (h : FlightOk X (fl ++ [M])) : FlightOk (pushS X M) fl := by
  obtain ⟨hnd, hm⟩ := h
  obtain ⟨n1, -, n3⟩ := List.nodup_append.1 hnd
  refine ⟨n1, fun m hm' => ?_⟩
  obtain ⟨c1, c2, c3⟩ := hm m (List.mem_append_left _ hm')
  refine ⟨c1, fun hr => ?_, c3⟩
  rcases List.mem_append.1 hr with hr | hr
  · exact c2 hr
  · simp at hr; exact n3 m hm' M (List.mem_singleton_self _) hr

theorem si_init {X : MallocngState} (hsi : StateInv X) {ma : MetaAreaDesc} (hma : ma ∈ X.metaAreas) :
    X.initDone ≠ 0 := by
  intro h0
  have := (hsi.2.2.2.2.2.2.1 h0).2.2.2.2.1
  rw [this] at hma; cases hma

section
variable {env : HeapEnv} {L : Live} {rs : List (BitVec 64 × Nat)} {fl : List (BitVec 64)}
  {X : MallocngState} {M : BitVec 64}

/-- The post clauses after `free_meta(M)`. -/
theorem post_push {u v : State} (hsi : StateInv X) (hanl : AvailNotLazy u X) (hmx : MExtraInv X)
    (hnet : NoEmptyTrimmed X) (hb : MBody env L X rs (fl ++ [M]) u)
    (hv : v.mem = fqM u.mem M (X.freeMetaRing.headD 0#64) (ringPrev X.freeMetaRing 0)
      (X.freeMetaRing.headD 0#64))
    (hos : v.os = u.os) :
    StateInv (pushS X M) ∧ AvailNotLazy v (pushS X M) ∧ MExtraInv (pushS X M) ∧
      NoEmptyTrimmed (pushS X M) ∧ MBody env L (pushS X M) rs fl v := by
  have Q := PQ.of hsi hb
  have hfl := hb.2.2.2.2.2.2.2.2.2.2.1
  have hcnt := hb.2.2.2.2.2.2.2.2.2.1
  have hsep := hb.2.1
  obtain ⟨hMc, hMF, hMg⟩ := fl_last hfl
  have W : Q772.Wrote (HQ X M) u.mem v.mem := by rw [hv]; exact Q.wrote
  obtain ⟨ma, hma, -⟩ := id hMc
  refine ⟨si_push hsi hMc hMF hMg, Q812CI.anl_vm (fun a => W.vm a) rfl rfl hanl, hmx, hnet, ?_⟩
  have hrep : MRep v (pushS X M) :=
    mrep_push hsi hsep hMc hMg hb.1 W (by rw [hv]; exact Q.headWord)
      (by rw [hv]; exact Q.free) (by rw [hos]) (by rw [hos])
  refine mbody_tr' hb (rt_push X M) hrep rfl rfl rfl (show X.initDone ≠ 0 from si_init hsi hma) ?_ (flight_pop hfl)
    (fun a => ⟨W.perm a, W.vm a⟩) (fun a ha hs => W.rd a (fun h => ?_))
  · simp only [pushS, List.length_append, List.length_singleton] at hcnt ⊢
    omega
  · rcases h with h | ⟨j, hj, rfl⟩
    · exact Q.hHW a h ha
    · exact hs (ctx_hs j (by omega))

end

section
variable {env : HeapEnv} {L : Live} {rs : List (BitVec 64 × Nat)} {st Zi W1 : MallocngState}
  {M base len : BitVec 64}

/-- The outer `FreedMap` from the inner one. -/
theorem freed_push (R : RT st Zi) (hR : ∀ a, InMRegion st rs a → InMRegion Zi rs a)
    (hph : mPhys st = mPhys Zi) (hini : Zi.initDone = st.initDone)
    (hnid : Zi.nextAllocId = st.nextAllocId)
    (h : FreedMap env L Zi W1 rs base len) : FreedMap env L st (pushS W1 M) rs base len := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := h
  refine ⟨hph.trans f1, f2.trans R.ma, f3.trans hini, f4.trans hnid, f5.trans R.sh,
    fun a ha => f6 a (hR a ha), ?_⟩
  rcases f7 with h | ⟨z, hz, h1, h2, h3, h4, h5⟩
  · exact Or.inl h
  · obtain ⟨x, hx, e⟩ := R.sub z hz
    obtain ⟨i1, m1, a1⟩ := gKey_eq e
    exact Or.inr ⟨x, hx, by rw [m1]; exact h1, by rw [a1]; exact h2, by rw [m1]; exact h3,
      by rw [i1]; exact h4, h5⟩

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_N14
/-!
# q812 `nontrivial_free` (Brief S): the continuation after the nested call

`nzAfter`: the continuation `nzInner` asks for, from the state at the call (`T`, as `nzTail` has
it, the frame words at `mC`) and the relation of the inner state `Zi` to the caller's (`RT` both
ways, the same physical memory, `initDone` and `nextAllocId`). With `X` the state the nested call
returns, `free_meta` pushes `g`'s `meta` with `H` the ring's head, `P` its tail, `H' = H`; the
caller returns with `pushS X g.metaAddr`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812C (TR rd_wr upd)
open Q812L2
open Q812CF4 (ML)

theorem errno_img {a : BitVec 64} (h : InErrno a) : InImage a := by
  have h' := Q812CF4.errno_wi2 h
  unfold InWritableImage InRange at h'; unfold InImage InRange
  have e2 : (0x1000000#64 : BitVec 64).toNat = 0x1000000 := rfl
  have e3 : (0x100fe10#64 : BitVec 64).toNat = 0x100fe10 := rfl
  have e4 : (0x1010e78#64 : BitVec 64).toNat = 0x1010e78 := rfl
  rw [e3, e4] at h'; rw [e2]; omega

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {k : State → State} {g : GroupDesc}
  {h3 : BitVec 8 × BitVec 16} {req off : Nat}

theorem nzAfter (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off)
    {E T : Bool → State} {u : Bool → BitVec 5 → BitVec 64} {mC : Bool → Memory}
    {AT : Bool → BitVec 64 → Prop} {Zi : MallocngState} {pPos pidx : Nat}
    (hE : ∀ b, (E b).vregs = (s b).vregs ∧ (E b).tpidrEl0 = (s b).tpidrEl0 ∧ (E b).fpsr = (s b).fpsr)
    (hT : ∀ b, SV (E b) (T b) 0x100b320#64 ((s false).sp + 0xffffffffffffffe0#64) (mC b) (u b) none
      (s b).os)
    (u19 : ∀ b, u b 19#5 = g.metaAddr) (u20 : ∀ b, u b 20#5 = 0x1011000#64)
    (u30 : ∀ b, u b 30#5 = 0x100b724#64)
    (hv : ∀ b (j : BitVec 5), 21 ≤ j.toNat → j ≠ 29#5 → j ≠ 30#5 → u b j = (s b).regs.read j)
    (hWT : ∀ b, Q772.Wrote (AT b) (s b).mem (mC b))
    (hAT : ∀ b a, AT b a → MFp p.L p.st p.rs p.fl p.stackLo (s b) a ∧ IsRw (s b).mem a ∧
      ¬ FrozenStatic a ∧ ¬ InGot a)
    (hRT : RT p.st Zi) (hR : ∀ a, InMRegion p.st p.rs a → InMRegion Zi p.rs a)
    (hph : mPhys p.st = mPhys Zi) (hini : Zi.initDone = p.st.initDone)
    (hnid : Zi.nextAllocId = p.st.nextAllocId)
    (hfrm : ∀ b, (mC b).read64 ((s false).sp + 0xffffffffffffffe0#64) = (s b).regs.read 29 ∧
      (mC b).read64 ((s false).sp + 0xffffffffffffffe0#64 + 8#64) = (s b).regs.read 30 ∧
      (mC b).read64 ((s false).sp + 0xffffffffffffffe0#64 + 0x10#64) = (s b).regs.read 19 ∧
      (mC b).read64 ((s false).sp + 0xffffffffffffffe0#64 + 0x10#64 + 8#64) = (s b).regs.read 20) :
    ∀ (w : MOut) (U : Bool → State), (∀ b, Arm64Ct.CallStop (T b) (U b)) →
      (∀ b, ImageLoaded (U b)) →
      Arm64Ct.LowEq (nSecOut (qN p (s false) Zi pPos pidx g.metaAddr) (T false)) (U false) (U true) →
      (∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit ∧
        NPost env (qN p (s false) Zi pPos pidx g.metaAddr) w (T b) (U b)) →
      TR k s U (QN env p s) := by
  intro w1 U hcs hld hlow hpost
  have hw := c.win V
  have h32 := hw.1
  have hBn : ((s false).sp + 0xffffffffffffffe0#64).toNat = (s false).sp.toNat - 0x20 :=
    toNat_subc _ 0x20 h32 (by decide) (by decide)
  have WT : ∀ b, Q772.Wrote (AT b) (s b).mem (T b).mem := fun b => by rw [(hT b).mem]; exact hWT b
  -- the inner post clauses
  have NP := fun b => (hpost b).2.2
  have hsiX : StateInv w1.st := (NP false).2.2.2.2.2.1
  have hmbX : ∀ b, MBody env p.L w1.st p.rs (p.fl ++ [g.metaAddr]) (U b) := fun b =>
    (NP b).2.2.2.2.2.2.2.2.2.1
  have Q : ∀ b, PQ w1.st g.metaAddr (U b).mem := fun b => PQ.of hsiX (hmbX b)
  have hmaX : w1.st.metaAreas = p.st.metaAreas := (NP false).2.2.2.2.2.2.2.2.2.2.2.1.trans hRT.ma
  have hflX := (hmbX false).2.2.2.2.2.2.2.2.2.2.1
  have hMSp := (c.mb false).2.1
  have eMA : (withUserSlot p.st p.gPos p.idx req off).metaAreas = p.st.metaAreas := by rw [V.w]
  -- the frame survives the nested call and `free_meta`
  have frOut : ∀ b a, Win (s false).sp 0x20 a →
      ¬ MFp (qN p (s false) Zi pPos pidx g.metaAddr).L (qN p (s false) Zi pPos pidx g.metaAddr).st
        (qN p (s false) Zi pPos pidx g.metaAddr).rs (qN p (s false) Zi pPos pidx g.metaAddr).fl
        (qN p (s false) Zi pPos pidx g.metaAddr).stackLo (T b) a := by
    intro b a ha hm
    obtain ⟨w1', w2', w3', w4'⟩ := hw.2 b a ha
    rcases hm with ⟨h1, -, -⟩ | h | ⟨h1, -⟩ | h | h
    · exact (hMSp.1 a (hRT.reg h1)).2.2.1 w4'
    · exact w3' (heapStatic_image h)
    · have := w2'.1; rw [(WT b).perm] at h1; rw [h1] at this; cases this
    · unfold stackBelow Win at *; rw [(hT b).sp, hBn] at h; omega
    · exact w3' (errno_img h)
  have hqNo : ∀ a, Win (s false).sp 0x20 a → ¬ HQ w1.st g.metaAddr a := by
    intro a ha h
    obtain ⟨-, -, w3', w4'⟩ := hw.2 false a ha
    rcases h with h | ⟨j, hj, rfl⟩
    · have hMa := (flight_form hsiX (fl_last hflX).1).2.1
      exact (((hmbX false).2.1).1 a (Or.inr (Or.inl (hw_meta' hsiX hMa h)))).2.2.1 w4'
    · exact w3' (heapStatic_image (ctx_hs j (by omega)))
  have frK : ∀ b a, Win (s false).sp 0x20 a →
      (fqM (U b).mem g.metaAddr (w1.st.freeMetaRing.headD 0#64) (ringPrev w1.st.freeMetaRing 0)
        (w1.st.freeMetaRing.headD 0#64)).read8 a = (mC b).read8 a ∧
      IsRw (fqM (U b).mem g.metaAddr (w1.st.freeMetaRing.headD 0#64) (ringPrev w1.st.freeMetaRing 0)
        (w1.st.freeMetaRing.headD 0#64)) a := by
    intro b a ha
    obtain ⟨m1, m2, m3⟩ := (NP b).1.2.1 a (frOut b a ha)
    have WQ := (Q b).wrote
    refine ⟨by rw [WQ.rd a (hqNo a ha), m3, (hT b).mem], WQ.isRw_q837l (Q772.isRw_congr_q837l ⟨m1, m2⟩ ?_)⟩
    exact (WT b).isRw_q837l (hw.2 b a ha).2.1
  -- `nzTail`
  refine nzTail c V (E := E) (T := T) (U := U) (u := u) (mC := mC) (AT := AT)
    (AU := fun _ => HQ w1.st g.metaAddr) (q := qN p (s false) Zi pPos pidx g.metaAddr) (w1 := w1)
    (M := g.metaAddr) (H := w1.st.freeMetaRing.headD 0#64) (P := ringPrev w1.st.freeMetaRing 0)
    (H' := w1.st.freeMetaRing.headD 0#64)
    ⟨pushS w1.st g.metaAddr, w1.rs, w1.gPos, w1.idx⟩ hE hT u19 u20 u30 hv hWT hAT rfl rfl rfl rfl rfl
    (fun a h => hRT.reg h) hld hlow hpost
    (fun b i hi => (Q b).rM i (by omega))
    (fun b i hi => by rw [off8]; exact (Q b).rM _ (by omega))
    (fun b i hi => by
      rw [show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_ofNat_add_q837l]
      exact (Q b).rM _ (by omega))
    (fun b i hi => by
      rw [show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
        show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_ofNat_add_q837l, add_ofNat_add_q837l]
      exact (Q b).rM _ (by omega))
    (fun b i hi => by
      rw [show (0x20#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, add_ofNat_add_q837l]
      exact (Q b).rM _ (by omega))
    (fun b => (Q b).reads.1) (fun h b => (Q b).reads.2.1 h) (fun h b => (Q b).reads.2.2.1 h)
    (fun h b => (Q b).reads.2.2.2.1 h) (fun h b => (Q b).reads.2.2.2.2.1 h)
    (fun h b => (Q b).reads.2.2.2.2.2 h)
    (fun b o ho i hi => (frK b _ (win32_set h32 o ho i hi)).2)
    (fun b => by
      rw [Q772.read64_congr_q837l (fun a ha => (frK b a ha).1) _ (fun i hi => by
        have := win32_set h32 0 (by omega) i hi; rwa [BitVec.add_zero] at this)]
      exact (hfrm b).1)
    (fun b => by
      rw [Q772.read64_congr_q837l (fun a ha => (frK b a ha).1) _ (fun i hi => win32_set h32 8 (by omega) i hi)]
      exact (hfrm b).2.1)
    (fun b => by
      rw [Q772.read64_congr_q837l (fun a ha => (frK b a ha).1) _ (fun i hi => win32_set h32 16 (by omega) i hi)]
      exact (hfrm b).2.2.1)
    (fun b => by
      rw [Q772.read64_congr_q837l (fun a ha => (frK b a ha).1) _ (fun i hi => by
        have := win32_set h32 24 (by omega) i hi; rwa [← add_ofNat_add_q837l _ 16 8] at this)]
      exact (hfrm b).2.2.2)
    (fun b => (Q b).wrote) (fun b a ha => ?_) (fun a h => fqM_congr h _ _ _ _)
    (NP false).2.2.2.2.1 (fun b v hvm hos htp => ?_)
  · -- the bytes `free_meta` writes
    rcases ha with (⟨y, hy, rfl⟩ | ⟨f, hf, y, hy, rfl⟩) | ⟨j, hj, rfl⟩
    · obtain ⟨a1, -, a3, a4⟩ := c.ewA V b (Or.inl (Or.inl ⟨y, hy, rfl⟩))
      exact ⟨a1, (Q b).rM y hy, a3, a4⟩
    · have hmX := free_inMeta hsiX hf (y := y) (by omega)
      have hm : InMetaArea p.st (f + BitVec.ofNat 64 y) := by
        unfold InMetaArea at hmX ⊢; rw [← hmaX]; exact hmX
      have hmsf : MS f := (Q b).fms f hf
      have hfl := (c.mb b).2.2.2.2.2.2.2.2.2.2.1
      have hnf : ¬ InFlight p.fl (f + BitVec.ofNat 64 y) := by
        refine ms_noFlight hmsf (fun m hm' => ?_) (by omega)
        obtain ⟨⟨ma', hma', k', hk', rfl⟩, -, -⟩ := hfl.2 m hm'
        refine ⟨ms_carved V.hsi (by rw [eMA]; exact hma') hk', fun e => ?_⟩
        have := (hflX.2 _ (List.mem_append_left _ hm')).2.1
        rw [e] at this; exact this hf
      have himg := (hMSp.1 _ (Or.inr (Or.inl hm))).2.2.2
      exact ⟨Or.inl ⟨Or.inr (Or.inl hm), c.liveW V hm, hnf⟩, (Q b).rF f hf y hy,
        fun hf' => himg (frozen_image hf'), fun hg => himg (frozen_image (Or.inl hg))⟩
    · obtain ⟨a1, -, a3, a4⟩ := c.ewA V b (Or.inr ⟨j, Or.inl hj, rfl⟩)
      exact ⟨a1, (Q b).rC j hj, a3, a4⟩
  · -- the post clauses
    obtain ⟨-, -, -, -, -, x1, x2, x3, x4, x5, x6⟩ := NP b
    obtain ⟨p1, p2, p3, p4, p5⟩ := post_push (env := env) (L := p.L) (rs := p.rs) (fl := p.fl)
      (M := g.metaAddr) x1 x2 x3 x4 x5 hvm hos
    exact ⟨p1, p2, p3, p4, p5, freed_push hRT hR hph hini hnid x6⟩

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_N15
/-!
# q812 `nontrivial_free` (Brief S): the inner state against the caller's

`ZR st Zi gPos g`: `Zi`'s groups are `st`'s less the one at `gPos` (`g`, with no mapping of its
own) up to the fields the regions use (`gKey`), with `st`'s `meta_area` pages, break, reservation
count, `initDone` and `nextAllocId`. Then `nzAfter`'s relation facts: `RT st Zi`, `st`'s regions
in `Zi`'s and the same physical memory. `VD.zr`: `ZR` for every inner state built on the stand-in
state (any survivor map keeping `gKey`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

/-! ## Lists -/

theorem map_congr_idx {α β γ : Type} (φ : α → β) (f : β → γ) (h : α → γ) :
    ∀ (l : List α), (∀ j (hj : j < l.length), f (φ l[j]) = h l[j]) → (l.map φ).map f = l.map h
  | [], _ => rfl
  | x :: l, H => by
    simp only [List.map_cons]
    have h0 := H 0 (by simp)
    simp only [List.getElem_cons_zero] at h0
    rw [h0, map_congr_idx φ f h l (fun j hj => H (j + 1) (by simp; omega))]

theorem map_eraseIdx_congr {α β γ : Type} (φ : α → β) (f : β → γ) (h : α → γ) :
    ∀ (l : List α) (i : Nat), (∀ j (hj : j < l.length), j ≠ i → f (φ l[j]) = h l[j]) →
      ((l.map φ).eraseIdx i).map f = (l.map h).eraseIdx i
  | [], _, _ => rfl
  | x :: l, 0, H => by
    simp only [List.map_cons, List.eraseIdx_cons_zero]
    exact map_congr_idx φ f h l (fun j hj => H (j + 1) (by simp; omega) (by omega))
  | x :: l, i + 1, H => by
    simp only [List.map_cons, List.eraseIdx_cons_succ]
    have h0 := H 0 (by simp) (by omega)
    simp only [List.getElem_cons_zero] at h0
    rw [h0, map_eraseIdx_congr φ f h l i (fun j hj hne =>
      H (j + 1) (by simp; omega) (by omega))]

theorem map_eraseIdxN {α β : Type} (f : α → β) : ∀ (l : List α) (i : Nat),
    (l.eraseIdx i).map f = (l.map f).eraseIdx i
  | [], _ => rfl
  | x :: l, 0 => rfl
  | x :: l, i + 1 => by
    simp only [List.map_cons, List.eraseIdx_cons_succ]
    rw [map_eraseIdxN f l i]

theorem nodup_idxN {α : Type} : ∀ (l : List α), l.Nodup → ∀ i j (hi : i < l.length) (hj : j < l.length),
    l[i] = l[j] → i = j
  | [], _, _, _, hi, _, _ => by simp at hi
  | x :: l, h, 0, 0, _, _, _ => rfl
  | x :: l, h, 0, j + 1, hi, hj, e => by
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at e
    exact absurd (e ▸ List.getElem_mem _) (List.nodup_cons.1 h).1
  | x :: l, h, i + 1, 0, hi, hj, e => by
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at e
    exact absurd (e ▸ List.getElem_mem _) (List.nodup_cons.1 h).1
  | x :: l, h, i + 1, j + 1, hi, hj, e => by
    simp only [List.getElem_cons_succ] at e
    have := nodup_idxN l (List.nodup_cons.1 h).2 i j (by simp at hi; omega) (by simp at hj; omega) e
    omega

theorem eraseIdx_set_same {α : Type} : ∀ (l : List α) (i : Nat) (v : α),
    (l.set i v).eraseIdx i = l.eraseIdx i
  | [], _, _ => rfl
  | x :: l, 0, v => rfl
  | x :: l, i + 1, v => by
    simp only [List.set_cons_succ, List.eraseIdx_cons_succ]
    rw [eraseIdx_set_same l i v]

theorem sum_eraseIdx_zero : ∀ (l : List Nat) (i : Nat), l.getD i 0 = 0 → (l.eraseIdx i).sum = l.sum
  | [], _, _ => rfl
  | x :: l, 0, h => by simp at h; simp [h]
  | x :: l, i + 1, h => by
    simp only [List.eraseIdx_cons_succ, List.sum_cons]
    rw [sum_eraseIdx_zero l i (by simpa using h)]

theorem mem_eraseIdx_of_ne {α : Type} : ∀ (l : List α) (i : Nat) (a : α), a ∈ l →
    (∀ (hi : i < l.length), l[i] ≠ a) → a ∈ l.eraseIdx i
  | [], _, _, h, _ => by simp at h
  | x :: l, 0, a, h, H => by
    simp only [List.eraseIdx_cons_zero]
    rcases List.mem_cons.1 h with rfl | h
    · exact absurd rfl (H (by simp))
    · exact h
  | x :: l, i + 1, a, h, H => by
    simp only [List.eraseIdx_cons_succ]
    rcases List.mem_cons.1 h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_eraseIdx_of_ne l i a h (fun hi => H (by simp; omega)))

/-! ## The relation -/

section
variable {st Zi : MallocngState} {gPos : Nat} {g : GroupDesc}

theorem ZR.rt (Z : ZR st Zi gPos g) : RT st Zi := by
  refine ⟨fun y hy => ?_, Z.ma, Z.bs, Z.bc, Z.sh⟩
  have h1 : gKey y ∈ (st.groups.map gKey).eraseIdx gPos := by
    rw [← Z.keys]; exact List.mem_map_of_mem hy
  obtain ⟨x, hx, e⟩ := List.mem_map.1 ((List.eraseIdx_sublist _ _).subset h1)
  exact ⟨x, hx, e⟩

theorem ZR.top (Z : ZR st Zi gPos g) {a : BitVec 64} (h : InTopGroup st a) : InTopGroup Zi a := by
  obtain ⟨x, hx, h1, h2⟩ := h
  have hin : gKey x ∈ (st.groups.map gKey).eraseIdx gPos := by
    refine mem_eraseIdx_of_ne _ _ _ (List.mem_map_of_mem hx) (fun hi e => ?_)
    obtain ⟨hl, hge⟩ := List.getElem?_eq_some_iff.1 Z.hg
    rw [List.getElem_map, hge] at e
    have := (gKey_eq e).2.1
    rw [Z.mp] at this; omega
  rw [← Z.keys] at hin
  obtain ⟨z, hz, e⟩ := List.mem_map.1 hin
  obtain ⟨-, m1, a1⟩ := gKey_eq e
  exact ⟨z, hz, by rw [m1]; exact h1, by rw [m1, a1]; exact h2⟩

theorem ZR.reg (Z : ZR st Zi gPos g) {rs : List (BitVec 64 × Nat)} {a : BitVec 64}
    (h : InMRegion st rs a) : InMRegion Zi rs a := by
  have R := Z.rt
  rcases h with h | h | h | h
  · exact Or.inl (Z.top h)
  · exact Or.inr (Or.inl (R.meta.2 h))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (R.brk.2 h)))

theorem ZR.phys (Z : ZR st Zi gPos g) : mPhys st = mPhys Zi := by
  unfold mPhys
  rw [Z.ma]
  have e1 : Zi.groups.map GroupDesc.physBytes = (Zi.groups.map gKey).map (fun k => k.2.1 * 4096) := by
    rw [List.map_map]; rfl
  have e2 : st.groups.map GroupDesc.physBytes = (st.groups.map gKey).map (fun k => k.2.1 * 4096) := by
    rw [List.map_map]; rfl
  rw [e1, e2, Z.keys, map_eraseIdxN, sum_eraseIdx_zero]
  rw [List.getD_eq_getElem?_getD]
  simp [Z.hg, gKey, Z.mp]

end

/-! ## The inner states -/

theorem keys_map {hm : GroupDesc → GroupDesc} (h : ∀ z, gKey (hm z) = gKey z) (l : List GroupDesc) :
    (l.map hm).map gKey = l.map gKey := by
  rw [List.map_map]; exact List.map_congr_left (fun z _ => h z)

section
variable {st : MallocngState} {gPos idx : Nat} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

/-- The stand-in's groups less the child, against the caller's. -/
theorem VD.fkKeys (V : VD st gPos idx g h3 req off) (A : Nat) (f : BitVec 32) (pid pidx PA : Nat) :
    (((withUserSlot st gPos idx req off).groups.map (fkG V.gW A f pid pidx PA)).eraseIdx gPos).map gKey =
      (st.groups.map gKey).eraseIdx gPos := by
  have H : ∀ j (hj : j < (withUserSlot st gPos idx req off).groups.length), j ≠ gPos →
      gKey (fkG V.gW A f pid pidx PA ((withUserSlot st gPos idx req off).groups[j])) =
        gKey ((withUserSlot st gPos idx req off).groups[j]) := by
    intro j hj hne
    have hne' : ((withUserSlot st gPos idx req off).groups[j]'hj).groupId ≠ V.gW.groupId := by
      intro e
      have hn := si_ids V.hsi
      have hget := List.getElem?_eq_some_iff.1 V.wget
      have hj' : j < ((withUserSlot st gPos idx req off).groups.map GroupDesc.groupId).length := by
        simpa using hj
      have hp' : gPos < ((withUserSlot st gPos idx req off).groups.map GroupDesc.groupId).length := by
        simpa using hget.1
      have := nodup_idxN _ hn j gPos hj' hp' (by
        simp only [List.getElem_map]; rw [e, hget.2])
      exact hne this
    rw [fk_ne hne']
    rfl
  rw [map_eraseIdx_congr _ gKey gKey _ gPos H, V.wgroups, List.map_set, eraseIdx_set_same]

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_N16
/-!
# q812 `nontrivial_free` (Brief S): `ZR` for the three inner states

The inner state of each dequeue path (`stE`: on no ring, `stD`: alone on its ring, `stC`: on a ring
with others, all on the stand-in state `nxS`, then `innerSt`) is the caller's state less the child.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

section
variable {st : MallocngState} {gPos idx : Nat} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

theorem VD.zrE (V : VD st gPos idx g h3 req off) (hmp : g.mapPages = 0) (pg : GroupDesc) (pidx : Nat)
    (f : BitVec 32) (M : BitVec 64) (F : List (BitVec 64)) (u : List (BitVec 64))
    (hd : BitVec 8 × BitVec 16) :
    ZR st (innerSt (stE (nxS V pg pidx f) gPos M) F st.nextAllocId u pg.groupId pidx hd) gPos g := by
  refine ⟨V.hg, hmp, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · show ((((withUserSlot st gPos idx req off).groups.map
      (fkG V.gW (st.nextAllocId + 1) f pg.groupId pidx st.nextAllocId)).eraseIdx gPos).map
      (rqG pg.groupId pidx (.free (some hd)))).map gKey = _
    rw [keys_map (hm := rqG pg.groupId pidx (.free (some hd))) (fun _ => rfl)]; exact V.fkKeys _ _ _ _ _
  · show (withUserSlot st gPos idx req off).metaAreas = st.metaAreas; rw [V.w]
  · show (withUserSlot st gPos idx req off).brkStart = st.brkStart; rw [V.w]
  · show (withUserSlot st gPos idx req off).brkCur = st.brkCur; rw [V.w]
  · show (withUserSlot st gPos idx req off).metaAllocShift = st.metaAllocShift; rw [V.w]
  · show (withUserSlot st gPos idx req off).initDone = st.initDone; rw [V.w]

theorem VD.zrD (V : VD st gPos idx g h3 req off) (hmp : g.mapPages = 0) (pg : GroupDesc) (pidx : Nat)
    (f : BitVec 32) (M : BitVec 64) (sc : Nat) (F : List (BitVec 64)) (u : List (BitVec 64))
    (hd : BitVec 8 × BitVec 16) :
    ZR st (innerSt (stD (nxS V pg pidx f) gPos M sc) F st.nextAllocId u pg.groupId pidx hd) gPos g := by
  have Z := V.zrE hmp pg pidx f M F u hd
  exact ⟨Z.hg, Z.mp, Z.keys, Z.ma, Z.bs, Z.bc, Z.sh, Z.ini, Z.nid⟩

theorem VD.zrC (V : VD st gPos idx g h3 req off) (hmp : g.mapPages = 0) (pg : GroupDesc) (pidx : Nat)
    (f : BitVec 32) (M : BitVec 64) (y : GroupDesc) (ri : Nat) (F : List (BitVec 64))
    (u : List (BitVec 64)) (hd : BitVec 8 × BitVec 16) :
    ZR st (innerSt (stC (nxS V pg pidx f) gPos M y ri) F st.nextAllocId u pg.groupId pidx hd) gPos g := by
  refine ⟨V.hg, hmp, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · show (((((withUserSlot st gPos idx req off).groups.map
      (fkG V.gW (st.nextAllocId + 1) f pg.groupId pidx st.nextAllocId)).eraseIdx gPos).map
      (fixC (cPv (nxS V pg pidx f) y ri) (cN (nxS V pg pidx f) y ri) (decide (ri = 0)))).map
      (rqG pg.groupId pidx (.free (some hd)))).map gKey = _
    rw [keys_map (hm := rqG pg.groupId pidx (.free (some hd))) (fun _ => rfl),
      keys_map (hm := fixC (cPv (nxS V pg pidx f) y ri) (cN (nxS V pg pidx f) y ri) (decide (ri = 0)))
        (fun _ => rfl)]
    exact V.fkKeys _ _ _ _ _
  · show (withUserSlot st gPos idx req off).metaAreas = st.metaAreas; rw [V.w]
  · show (withUserSlot st gPos idx req off).brkStart = st.brkStart; rw [V.w]
  · show (withUserSlot st gPos idx req off).brkCur = st.brkCur; rw [V.w]
  · show (withUserSlot st gPos idx req off).metaAllocShift = st.metaAllocShift; rw [V.w]
  · show (withUserSlot st gPos idx req off).initDone = st.initDone; rw [V.w]

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_N17
/-!
# q812 `nontrivial_free` (Brief S): the inner states' groups

The groups of the inner state of each dequeue path are the caller's less the child, with the
parent's slot `pidx` free (header `hd`), and for `stC` the ring neighbours' links fixed:
`VD.ziE`, `VD.ziD` (`(st.groups.eraseIdx gPos).map (rqG pid pidx (.free (some hd)))`), `VD.ziC`
(`fixC` then `rqG`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

theorem rqG_rqG (gid i : Nat) (s1 s2 : SlotStatus) (x : GroupDesc) :
    rqG gid i s2 (rqG gid i s1 x) = rqG gid i s2 x := by
  unfold rqG
  by_cases h : x.groupId = gid
  · simp [h, List.set_set]
  · simp [h]

theorem rqG_fixC (gid i : Nat) (s : SlotStatus) (Pv N : BitVec 64) (hd : Bool) (x : GroupDesc) :
    rqG gid i s (fixC Pv N hd x) = fixC Pv N hd (rqG gid i s x) := by
  unfold rqG fixC
  rfl

theorem map_set_eraseIdx {α β : Type} (f : α → β) (l : List α) (i : Nat) (v : α) :
    ((l.set i v).map f).eraseIdx i = (l.eraseIdx i).map f := by
  rw [List.map_set, eraseIdx_set_same, map_eraseIdxN]

section
variable {st : MallocngState} {gPos idx : Nat} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

theorem VD.fkErase (V : VD st gPos idx g h3 req off) (A : Nat) (f : BitVec 32) (pid pidx PA : Nat) :
    ((withUserSlot st gPos idx req off).groups.map (fkG V.gW A f pid pidx PA)).eraseIdx gPos =
      (st.groups.eraseIdx gPos).map (rqG pid pidx (.userAlloc PA 0 0)) := by
  have H : ∀ j (hj : j < (withUserSlot st gPos idx req off).groups.length), j ≠ gPos →
      id (fkG V.gW A f pid pidx PA ((withUserSlot st gPos idx req off).groups[j])) =
        rqG pid pidx (.userAlloc PA 0 0) ((withUserSlot st gPos idx req off).groups[j]) := by
    intro j hj hne
    have hne' : ((withUserSlot st gPos idx req off).groups[j]'hj).groupId ≠ V.gW.groupId := by
      intro e
      have hn := si_ids V.hsi
      have hget := List.getElem?_eq_some_iff.1 V.wget
      have hj' : j < ((withUserSlot st gPos idx req off).groups.map GroupDesc.groupId).length := by
        simpa using hj
      have hp' : gPos < ((withUserSlot st gPos idx req off).groups.map GroupDesc.groupId).length := by
        simpa using hget.1
      have := nodup_idxN _ hn j gPos hj' hp' (by
        simp only [List.getElem_map]; rw [e, hget.2])
      exact hne this
    rw [fk_ne hne']
    rfl
  have := map_eraseIdx_congr _ id _ _ gPos H
  rw [List.map_id] at this
  rw [this, V.wgroups, map_set_eraseIdx]

/-- The inner state's groups, `next = 0` and `next = m`. -/
theorem VD.ziE (V : VD st gPos idx g h3 req off) (pg : GroupDesc) (pidx : Nat)
    (f : BitVec 32) (M : BitVec 64) (F : List (BitVec 64)) (u : List (BitVec 64))
    (hd : BitVec 8 × BitVec 16) :
    (innerSt (stE (nxS V pg pidx f) gPos M) F st.nextAllocId u pg.groupId pidx hd).groups =
      (st.groups.eraseIdx gPos).map (rqG pg.groupId pidx (.free (some hd))) := by
  show (((withUserSlot st gPos idx req off).groups.map
      (fkG V.gW (st.nextAllocId + 1) f pg.groupId pidx st.nextAllocId)).eraseIdx gPos).map
      (rqG pg.groupId pidx (.free (some hd))) = _
  rw [V.fkErase, List.map_map]
  exact List.map_congr_left (fun x _ => rqG_rqG _ _ _ _ x)

theorem VD.ziD (V : VD st gPos idx g h3 req off) (pg : GroupDesc) (pidx : Nat)
    (f : BitVec 32) (M : BitVec 64) (sc : Nat) (F : List (BitVec 64)) (u : List (BitVec 64))
    (hd : BitVec 8 × BitVec 16) :
    (innerSt (stD (nxS V pg pidx f) gPos M sc) F st.nextAllocId u pg.groupId pidx hd).groups =
      (st.groups.eraseIdx gPos).map (rqG pg.groupId pidx (.free (some hd))) :=
  V.ziE pg pidx f M F u hd

theorem VD.ziC (V : VD st gPos idx g h3 req off) (pg : GroupDesc) (pidx : Nat)
    (f : BitVec 32) (M : BitVec 64) (y : GroupDesc) (ri : Nat) (F : List (BitVec 64))
    (u : List (BitVec 64)) (hd : BitVec 8 × BitVec 16) :
    (innerSt (stC (nxS V pg pidx f) gPos M y ri) F st.nextAllocId u pg.groupId pidx hd).groups =
      (st.groups.eraseIdx gPos).map (fun x => rqG pg.groupId pidx (.free (some hd))
        (fixC (cPv (nxS V pg pidx f) y ri) (cN (nxS V pg pidx f) y ri) (decide (ri = 0)) x)) := by
  show ((((withUserSlot st gPos idx req off).groups.map
      (fkG V.gW (st.nextAllocId + 1) f pg.groupId pidx st.nextAllocId)).eraseIdx gPos).map
      (fixC (cPv (nxS V pg pidx f) y ri) (cN (nxS V pg pidx f) y ri) (decide (ri = 0)))).map
      (rqG pg.groupId pidx (.free (some hd))) = _
  rw [V.fkErase, List.map_map, List.map_map]
  refine List.map_congr_left (fun x _ => ?_)
  simp only [Function.comp]
  rw [← rqG_fixC, rqG_rqG, rqG_fixC]

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_N18
/-!
# q812 `nontrivial_free` (Brief S): `MBody` of the inner state from its `MRep`

`VD.mbodyZi`: for an inner state `Zi` related to the caller's (`ZR`), whose groups are the caller's
less the child mapped by `φ` keeping `meta` addresses, with the caller's free ring, uncarved counts
and user blocks, `MBody` with the child's `meta` in flight follows from `MRep` at the new state
`t` (whose memory keeps permissions, VM metadata and the image bytes outside the allocator's static
data). `VD.blocksZi`: the user blocks are the caller's when `φ` changes only the parent's slot
`pidx` from a nested group to a free slot.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

section
variable {st : MallocngState} {gPos idx : Nat} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

theorem VD.metasW (V : VD st gPos idx g h3 req off) :
    (withUserSlot st gPos idx req off).groups.map GroupDesc.metaAddr = st.groups.map GroupDesc.metaAddr := by
  rw [V.wgroups, List.map_set]
  obtain ⟨hl, hge⟩ := List.getElem?_eq_some_iff.1 V.hg
  have : V.gW.metaAddr = (st.groups.map GroupDesc.metaAddr)[gPos]'(by simpa using hl) := by
    simp [hge, gw]
  rw [this, List.set_getElem_self]

theorem VD.metasSt (V : VD st gPos idx g h3 req off) : (st.groups.map GroupDesc.metaAddr).Nodup := by
  rw [← V.metasW]; exact si_metas' V.hsi

theorem VD.notMetaErase (V : VD st gPos idx g h3 req off) {z : GroupDesc}
    (hz : z ∈ st.groups.eraseIdx gPos) : z.metaAddr ≠ g.metaAddr := by
  intro e
  obtain ⟨hne, hz'⟩ := (mem_erase_iff' GroupDesc.metaAddr V.hg V.metasSt).1 hz
  exact hne (nodup_map_inj V.metasSt hz' V.mem e)

theorem VD.mbodyZi (V : VD st gPos idx g h3 req off) {Zi : MallocngState} (Z : ZR st Zi gPos g)
    {φ : GroupDesc → GroupDesc} (hφ : ∀ x, (φ x).metaAddr = x.metaAddr)
    (hG : Zi.groups = (st.groups.eraseIdx gPos).map φ)
    (hF : Zi.freeMetaRing = st.freeMetaRing) (hAC : Zi.availMetaCount = st.availMetaCount)
    (hA1 : Zi.availMetaAreas = st.availMetaAreas) (hA2 : Zi.availMetaAreaBrk = st.availMetaAreaBrk)
    (hub : userBlocks Zi = userBlocks st)
    {env : HeapEnv} {L : Live} {rs : List (BitVec 64 × Nat)} {fl : List (BitVec 64)} {s t : State}
    (hb : MBody env L st rs fl s) (hrep : MRep t Zi)
    (hpv : ∀ a, t.mem.perm a = s.mem.perm a ∧ t.mem.vmMeta a = s.mem.vmMeta a)
    (himg : ∀ a, InImage a → ¬ HeapStatic a → t.mem.read8 a = s.mem.read8 a) :
    MBody env L Zi rs (fl ++ [g.metaAddr]) t := by
  have hcnt := hb.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hfnd, hfl⟩ := hb.2.2.2.2.2.2.2.2.2.2.1
  have eMA : (withUserSlot st gPos idx req off).metaAreas = st.metaAreas := by rw [V.w]
  have eFR : (withUserSlot st gPos idx req off).freeMetaRing = st.freeMetaRing := by rw [V.w]
  have hmZ : ∀ m, m ∈ Zi.groups.map GroupDesc.metaAddr → m ∈ st.groups.map GroupDesc.metaAddr ∧
      m ≠ g.metaAddr := by
    intro m hm
    rw [hG, List.map_map] at hm
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hm
    simp only [Function.comp, hφ]
    exact ⟨List.mem_map_of_mem ((List.eraseIdx_sublist _ _).subset hz), V.notMetaErase hz⟩
  have hMfl : g.metaAddr ∉ fl := fun h => (hfl _ h).2.2 (List.mem_map_of_mem V.mem)
  refine mbody_tr' hb Z.rt hrep hub hA1 hA2 ?_ ?_ ⟨?_, fun m hm => ?_⟩ hpv himg
  · rw [Z.ini]
    intro h0
    have := (V.hsi.2.2.2.2.2.2.1 (by rw [V.w]; exact h0)).2.2.2.2.2.1
    have hm := V.wmem
    rw [this] at hm; cases hm
  · rw [Z.ma, hF, hAC, hG, List.length_map, List.length_eraseIdx_of_lt V.gpos, List.length_append,
      List.length_singleton]
    have := V.gpos
    omega
  · exact List.nodup_append.2 ⟨hfnd, by simp,
      fun a ha b hb e => by simp at hb; subst hb; subst e; exact hMfl ha⟩
  · rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨a1, a2, a3⟩ := hfl m hm
      exact ⟨by rw [Z.ma]; exact a1, by rw [hF]; exact a2, fun h => a3 (hmZ m h).1⟩
    · simp at hm; subst hm
      obtain ⟨_, _, ⟨ma, hma, k, hk, hM⟩, _⟩ := si_wf V.hsi _ V.wmem
      refine ⟨⟨ma, by rw [Z.ma, ← eMA]; exact hma, k, hk, hM⟩, fun h => ?_, fun h => (hmZ _ h).2 rfl⟩
      rw [hF, ← eFR] at h
      exact si_fnm V.hsi _ h (List.mem_map.2 ⟨V.gW, V.wmem, rfl⟩)

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_N19
/-!
# q812 `nontrivial_free` (Brief S): the inner state's user blocks

`ub x`: the user blocks of group `x`. Turning the parent's nested slot into a free slot and fixing
ring links keeps them (`ub_rq`, `ub_fixC`); the child holds none (`GroupEmpty`). `VD.blocksZi`: the
inner state's user blocks are the caller's.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

theorem userBlocks_ub (st : MallocngState) : userBlocks st = st.groups.flatMap ub := rfl

theorem filterMap_zipIdx_set {α β : Type} (f : α × Nat → Option β) :
    ∀ (l : List α) (i n : Nat) (a : α), f (a, n + i) = none →
      (∀ h : i < l.length, f (l[i], n + i) = none) →
      ((l.set i a).zipIdx n).filterMap f = (l.zipIdx n).filterMap f
  | [], _, _, _, _, _ => rfl
  | x :: l, 0, n, a, ha, hx => by
    have hx' := hx (by simp)
    simp only [List.set_cons_zero, List.zipIdx_cons, List.filterMap_cons]
    simp only [Nat.add_zero] at ha hx'
    simp only [List.getElem_cons_zero] at hx'
    rw [ha, hx']
  | x :: l, i + 1, n, a, ha, hx => by
    simp only [List.set_cons_succ, List.zipIdx_cons, List.filterMap_cons]
    rw [filterMap_zipIdx_set f l i (n + 1) a (by rw [show n + 1 + i = n + (i + 1) by omega]; exact ha)
      (fun h => by
        have := hx (by simp; omega)
        simp only [List.getElem_cons_succ] at this
        rw [show n + 1 + i = n + (i + 1) by omega]; exact this)]

theorem ub_rq {x : GroupDesc} {gid i : Nat} {hd : BitVec 8 × BitVec 16}
    (h : x.groupId = gid → ∀ hi : i < x.slots.length, ∃ c pr o, x.slots[i] = .nestedGroup c pr o) :
    ub (rqG gid i (.free (some hd)) x) = ub x := by
  by_cases e : x.groupId = gid
  · have hs : (rqG gid i (.free (some hd)) x).slots = x.slots.set i (.free (some hd)) := by
      simp [rqG, e]
    unfold ub
    rw [show (rqG gid i (.free (some hd)) x).slotAddr = x.slotAddr from rfl, hs]
    refine filterMap_zipIdx_set _ x.slots i 0 _ rfl (fun hi => ?_)
    obtain ⟨c, pr, o, hc⟩ := h e hi
    simp only [hc]
  · rw [rqG_ne e]

theorem flatMap_congr' {α β : Type} {f h : α → List β} :
    ∀ (l : List α), (∀ x ∈ l, f x = h x) → l.flatMap f = l.flatMap h
  | [], _ => rfl
  | x :: l, H => by
    rw [List.flatMap_cons, List.flatMap_cons, H x (by simp),
      flatMap_congr' l (fun y hy => H y (by simp [hy]))]

section
variable {st : MallocngState} {gPos idx : Nat} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

theorem VD.blocksZi (V : VD st gPos idx g h3 req off)
    (hfull : 1#32 <<< idx + (g.availMask ||| g.freedMask) = (2#32 <<< g.lastIdx) - 1#32)
    {Zi : MallocngState} {φ : GroupDesc → GroupDesc}
    (hG : Zi.groups = (st.groups.eraseIdx gPos).map φ)
    (hφ : ∀ x ∈ st.groups.eraseIdx gPos, ub (φ x) = ub x) :
    userBlocks Zi = userBlocks st := by
  rw [userBlocks_ub, userBlocks_ub, hG, List.flatMap_map]
  rw [flatMap_congr' _ hφ]
  obtain ⟨h1, h2⟩ := split_at V.hg
  rw [h2]
  conv => rhs; rw [h1]
  rw [List.flatMap_append, List.flatMap_append, List.flatMap_cons]
  have : ub g = [] := blocks_nil (V.emptyG hfull) (fun _ _ => rfl)
  rw [this, List.nil_append]

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_N20
/-!
# q812 `nontrivial_free` (Brief S): the parent's slot and the child's header word

`hdOf x i o`: the 4-byte in-band header of slot `i` of `x` holding a nested group at offset `o`
(as a free slot's header: `free (some hdOf)` names the same bytes). `groupRep_rqFree`: a group's
representation with that slot turned free. `nix_apart`: a byte of a group's footprint outside its
slots' interiors (`NIX`) is off the footprint of every other group with no nested slot (the child
being freed), so the store to the child's header word keeps every other group's representation.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

theorem rqG_self (x : GroupDesc) (i : Nat) (sl : SlotStatus) :
    rqG x.groupId i sl x = { x with slots := x.slots.set i sl } := by
  simp [rqG]

theorem groupRep_rqFree {m : Memory} {x : GroupDesc} {i c pr o : Nat} (hi : i < x.slots.length)
    (hs : x.slots[i] = .nestedGroup c pr o) (h : GroupRep m x) :
    GroupRep m (rqG x.groupId i (.free (some (hdOf x i o))) x) := by
  rw [rqG_self]
  dsimp only [GroupRep] at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, fun j hj => ?_, h12, h13⟩
  have hj' : j < x.slots.length := by simpa using hj
  by_cases hji : j = i
  · subst hji
    have hr := h11 j hj'
    rw [hs] at hr
    simp only [List.getElem_set_self]
    unfold SlotRep at hr ⊢
    have hp := hr.1
    unfold SlotPrefixRep at hp
    unfold hdOf
    by_cases ho : o = 0
    · subst ho
      simp only [if_true] at hp ⊢
      exact hp
    · simp only [ho, if_false] at hp ⊢
      exact hp.1
  · simp only [List.getElem_set_ne (Ne.symm hji)]
    exact h11 j hj'

section
variable {st : MallocngState} {env : HeapEnv} {rs : List (BitVec 64 × Nat)}

theorem nix_apart (hsi : StateInv st) (hsep : MSep env st rs) {x g : GroupDesc} (hx : x ∈ st.groups)
    (hg : g ∈ st.groups) (hne : x ≠ g)
    (hns : ∀ j (h : j < g.slots.length) c pr o, g.slots[j]'h ≠ .nestedGroup c pr o)
    {y : Nat} (hy : y < fpLen x) (hn : NIX x y) : ¬ InFp g (x.groupAddr + BitVec.ofNat 64 y) := by
  intro hfg
  have F := gfacts (si_wf hsi x hx)
  have hyN : (x.groupAddr + BitVec.ofNat 64 y).toNat = x.groupAddr.toNat + y :=
    toNat_add_ofNat_q837l _ _ (by have := F.bound; omega)
  have hfx : InFp x (x.groupAddr + BitVec.ofNat 64 y) := by
    unfold InFp InRange; rw [hyN]; omega
  rcases tri hsi hsep _ x g hx hg (Nat.lt_succ_self _) hfx hfg with e | e | e
  · exact hne e
  · obtain ⟨c, hc, hch⟩ := anc_dec e
    have hca : InFp c (x.groupAddr + BitVec.ofNat 64 y) := by
      rcases hch with rfl | hch
      · exact hfg
      · exact anc_fp hsi hch hfg
    obtain ⟨k, hk, o, hsk, hbk, hiff⟩ := child_geom hsi hc
    have := (hiff _).1 hca
    refine hn k hk o c.nestedBytes (by rw [hsk]; rfl) ?_
    unfold InSlotInt at this; rw [hyN] at this; omega
  · obtain ⟨c, hc, -⟩ := anc_dec e
    obtain ⟨_, _, _, _, idx, hidx, off, hs, _⟩ := hc
    exact hns idx hidx _ _ _ hs

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_N21
/-!
# q812 `nontrivial_free` (Brief S): `MRep` of a state with new groups, usage and rings

`mrep_Y`: `MRep` of `{ st with usageByClass := u, groups := G, activeRings := R }` at `s2` from
`MRep s1 st`, memory whose permissions and VM metadata are `s1`'s and whose context bytes (outside
the active heads and usage words), lock words, `meta_area` headers and free ring links are `s1`'s,
the new active heads and usage words, and every new group represented. `VD.ziEqE`: the inner state
of the `next = 0` path is such a state.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

theorem mrep_Y {st : MallocngState} {u : List (BitVec 64)} {G : List GroupDesc}
    {R : List (List Nat)} {s1 s2 : State} (h1 : MRep s1 st) (hp : PV s1.mem s2.mem)
    (hC : ∀ o, o < 0x3a0 → ¬ (0x50 ≤ o ∧ o < 0x350) →
      s2.mem.read8 (mallocCtxAddr + BitVec.ofNat 64 o) = s1.mem.read8 (mallocCtxAddr + BitVec.ofNat 64 o))
    (hL : ∀ i, i < 4 → s2.mem.read8 (mallocLockAddr + BitVec.ofNat 64 i) =
      s1.mem.read8 (mallocLockAddr + BitVec.ofNat 64 i))
    (hR : ∀ i, i < 4 → s2.mem.read8 (mallocReplacedAddr + BitVec.ofNat 64 i) =
      s1.mem.read8 (mallocReplacedAddr + BitVec.ofNat 64 i))
    (hMA : ∀ ma ∈ st.metaAreas, ∀ y, y < 24 →
      s2.mem.read8 (ma.base + BitVec.ofNat 64 y) = s1.mem.read8 (ma.base + BitVec.ofNat 64 y))
    (hFR : ∀ f ∈ st.freeMetaRing, ∀ y, y < 16 →
      s2.mem.read8 (f + BitVec.ofNat 64 y) = s1.mem.read8 (f + BitVec.ofNat 64 y))
    (hact : ∀ sc, sc < 48 → U64At s2.mem (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * sc))
      (activeHeadMeta { st with usageByClass := u, groups := G, activeRings := R } sc))
    (husage : ∀ sc, sc < 48 → U64At s2.mem (mallocCtxAddr + BitVec.ofNat 64 (0x1d0 + 8 * sc)) (u.getD sc 0#64))
    (hG : ∀ z ∈ G, GroupRep s2.mem z)
    (hb : s2.os.brk = s1.os.brk) (hbs : s2.os.brkStart = s1.os.brkStart) :
    MRep s2 { st with usageByClass := u, groups := G, activeRings := R } := by
  obtain ⟨hctx, hmas, hfree0, -, hav, hb1, hb2⟩ := h1
  have hC' : ∀ o, (o < 0x3a0 ∧ ¬ (0x50 ≤ o ∧ o < 0x350)) →
      s2.mem.read8 (mallocCtxAddr + BitVec.ofNat 64 o) = s1.mem.read8 (mallocCtxAddr + BitVec.ofNat 64 o) :=
    fun o ho => hC o ho.1 ho.2
  refine ⟨?_, fun ma hma => ?_, fun i hi => ?_, hG, fun i hi => by rw [(hp _).1]; exact hav i hi,
    by rw [hb]; exact hb1, by rw [hbs]; exact hb2⟩
  · dsimp only [CtxRep] at hctx ⊢
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
      c20⟩ := hctx
    have e10 : mallocCtxAddr + 0x10#64 = mallocCtxAddr + BitVec.ofNat 64 0x10 := rfl
    refine ⟨bytesAt_off0 hp _ hC' (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) c1,
      bytesAt_off hp _ hC' 0x08 (fun i hi => by rw [len_leBytes32_q837l] at hi; omega) c2,
      bytesAt_off hp _ hC' 0x0c (fun i hi => by rw [len_leBytes32_q837l] at hi; omega) c3,
      bytesAt_off hp _ hC' 0x10 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) c4,
      bytesAt_off hp _ hC' 0x18 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) c5,
      bytesAt_off hp _ hC' 0x20 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) c6,
      bytesAt_off hp _ hC' 0x28 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) c7,
      bytesAt_off hp _ hC' 0x30 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) c8,
      bytesAt_off hp _ hC' 0x38 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) c9,
      bytesAt_off hp _ hC' 0x40 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) c10,
      bytesAt_off hp _ hC' 0x48 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) c11,
      hact, husage,
      fun i hi => bytesAt_off hp _ hC' _ (fun j hj => by simp at hj; omega) (c14 i hi),
      fun i hi => bytesAt_off hp _ hC' _ (fun j hj => by simp at hj; omega) (c15 i hi),
      bytesAt_off hp _ hC' 0x390 (fun j hj => by simp at hj; omega) c16,
      bytesAt_off hp _ hC' 0x391 (fun j hj => by simp at hj; omega) c17,
      bytesAt_off hp _ hC' 0x398 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) c18,
      bytesAt_off0 hp mallocLockAddr (Q := fun i => i < 4) hL
        (fun i hi => by rw [len_leBytes32_q837l] at hi; exact hi) c19,
      bytesAt_off0 hp mallocReplacedAddr (Q := fun i => i < 4) hR
        (fun i hi => by rw [len_leBytes32_q837l] at hi; exact hi) c20⟩
  · obtain ⟨m1, m2, m3, m4⟩ := hmas ma hma
    have hQ : ∀ y, y < 24 →
        s2.mem.read8 (ma.base + BitVec.ofNat 64 y) = s1.mem.read8 (ma.base + BitVec.ofNat 64 y) :=
      hMA ma hma
    exact ⟨rwAt_tr hp m1, bytesAt_off0 hp _ hQ (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) m2,
      fun hn => bytesAt_off hp _ hQ 8 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) (m3 hn),
      bytesAt_off hp _ hQ 16 (fun i hi => by rw [len_leBytes32_q837l] at hi; omega) m4⟩
  · obtain ⟨f1, f2⟩ := hfree0 i hi
    have hm : st.freeMetaRing[i] ∈ st.freeMetaRing := List.getElem_mem _
    have hQ := hFR _ hm
    refine ⟨bytesAt_off0 hp _ hQ (fun j hj => by rw [len_leBytes64_q837l] at hj; omega) f1, ?_⟩
    have e8 : st.freeMetaRing[i] + 8#64 = st.freeMetaRing[i] + BitVec.ofNat 64 8 := rfl
    rw [e8] at f2 ⊢
    exact bytesAt_off hp _ hQ 8 (fun j hj => by rw [len_leBytes64_q837l] at hj; omega) f2

section
variable {st : MallocngState} {gPos idx : Nat} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

theorem VD.ziEqE (V : VD st gPos idx g h3 req off) (pg : GroupDesc) (pidx : Nat)
    (f : BitVec 32) (M : BitVec 64) (u : List (BitVec 64)) (hd : BitVec 8 × BitVec 16) :
    innerSt (stE (nxS V pg pidx f) gPos M) st.freeMetaRing st.nextAllocId u pg.groupId pidx hd =
      { st with usageByClass := u, groups := (st.groups.eraseIdx gPos).map (rqG pg.groupId pidx (.free (some hd))), activeRings := st.activeRings } := by
  rw [← V.ziE pg pidx f M st.freeMetaRing u hd]
  simp only [innerSt, stE, fkS, nxS]
  rw [V.w]

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_N22
/-!
# q812 `nontrivial_free` (Brief S): the inner state's groups in memory

`NzW X P a`: a byte the nested branch's stores may hit without touching a group's representation:
off the group mappings and `meta_area` pages of `X`, or the child's header word at `P`.
`VD.grpKeep`: a group other than the child keeps its representation through such stores.
`VD.grpZi`: every group of the inner state (the parent with its slot freed) is represented.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

theorem regApart {X : MallocngState} {env : HeapEnv} {rs : List (BitVec 64 × Nat)}
    (hsep : MSep env X rs) {a : BitVec 64} (h1 : InTopGroup X a) (h2 : InMetaArea X a) : False := by
  have := hsep.2.2.1 a h1
  rcases hsep.2.2.2.2.2.1 a h2 with h | h
  · exact this.1 h
  · exact this.2 h

section
variable {st : MallocngState} {gPos idx : Nat} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

/-- The child's header word lies in its footprint and so in a group mapping. -/
theorem VD.pFp (V : VD st gPos idx g h3 req off) {j : Nat} (hj : j < 8) :
    InFp V.gW (g.groupAddr + BitVec.ofNat 64 j) ∧
      InTopGroup (withUserSlot st gPos idx req off) (g.groupAddr + BitVec.ofNat 64 j) := by
  have F := gfacts (si_wf V.hsi _ V.wmem)
  have hb := F.bound
  have hf := F.fp
  have hS := F.stride
  have e : V.gW.groupAddr = g.groupAddr := rfl
  have h : InFp V.gW (g.groupAddr + BitVec.ofNat 64 j) := by
    unfold InFp InRange
    rw [← e, toNat_add_ofNat_q837l _ _ (by omega)]
    constructor
    · omega
    · have : 16 ≤ (V.gW.lastIdx + 1) * V.gW.stride := by
        have := Nat.mul_le_mul_left (V.gW.lastIdx + 1) hS; omega
      omega
  exact ⟨h, fp_top V.hsi _ V.gW V.wmem (Nat.lt_succ_self _) h⟩

theorem VD.grpKeep (V : VD st gPos idx g h3 req off)
    (hfull : 1#32 <<< idx + (g.availMask ||| g.freedMask) = (2#32 <<< g.lastIdx) - 1#32)
    {env : HeapEnv} {rs : List (BitVec 64 × Nat)} (hsep : MSep env (withUserSlot st gPos idx req off) rs)
    {m1 m2 : Memory} (hp : PV m1 m2) {A : BitVec 64 → Prop} (hW : Q772.Wrote A m1 m2)
    (hA : ∀ a, A a → NzW (withUserSlot st gPos idx req off) g.groupAddr a)
    {x : GroupDesc} (hx : x ∈ st.groups) (hxg : x.groupId ≠ g.groupId) (h : GroupRep m1 x) :
    GroupRep m2 x := by
  have hxW := V.memW hx hxg
  have F := gfacts (si_wf V.hsi x hxW)
  have hxne : x ≠ V.gW := fun e => hxg (by rw [e]; rfl)
  refine groupRep_tr hp F (fun y hy hn => hW.rd _ (fun hA' => ?_)) (fun y hy => hW.rd _ (fun hA' => ?_)) h
  · have hfp : InFp x (x.groupAddr + BitVec.ofNat 64 y) := by
      unfold InFp InRange; rw [toNat_add_ofNat_q837l _ _ (by have := F.bound; omega)]; omega
    have htop := fp_top V.hsi _ x hxW (Nat.lt_succ_self _) hfp
    rcases hA _ hA' with ⟨h1, -⟩ | ⟨j, hj, e⟩
    · exact h1 htop
    · refine nix_apart V.hsi hsep hxW V.wmem hxne (V.nsW hfull) hy hn ?_
      rw [e]; exact (V.pFp hj).1
  · have hm := metaIn V.hsi hxW hy
    rcases hA _ hA' with ⟨-, h2⟩ | ⟨j, hj, e⟩
    · exact h2 hm
    · rw [e] at hm; exact regApart hsep (V.pFp hj).2 hm

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_N23
/-!
# q812 `nontrivial_free` (Brief S): the nested `get_meta`'s reads from the representation

`azN_of`: for the child group at `P = x.slotAddr idx + 16 * off` held in slot `idx` (a
`nestedGroup` slot) of group `x`, the bytes the inlined `get_meta(P)` reads (`AZ`): the slot
header `[0, idx % 32 | 0xc0, idx * (stride / 16) + off]`, the parent's `meta` pointer, the parent's
`meta` fields, the `meta_area` check word and the context secret — from the parent's `GroupRep`,
its `meta_area`'s `MetaAreaRep` and the context's secret word.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812C (AZ u64_read u64_low u32_read u8_read u16_read bytesAt_drop a_fc a_fd a_fe toNat_pack
  toNat_page si_ma stride_mod)

theorem hbN_mod (idx : Nat) : (hbN idx).toNat % 32 = idx % 32 := by
  unfold hbN
  simp only [BitVec.toNat_or, BitVec.toNat_ofNat]
  have h : idx % 32 % 2 ^ 8 = idx % 32 := Nat.mod_eq_of_lt (by omega)
  rw [h, show (192 : Nat) % 2 ^ 8 = 2 ^ 5 * 6 from rfl, Nat.or_comm,
    ← Nat.two_pow_add_eq_or_of_lt (show idx % 32 < 2 ^ 5 by omega)]
  omega

theorem azN_of {m : Memory} {X : MallocngState} (hsi : StateInv X) {x : GroupDesc} (hx : x ∈ X.groups)
    (hG : GroupRep m x) (hMA : ∀ ma ∈ X.metaAreas, MetaAreaRep m X.secret ma)
    (hK : U64At m mallocCtxAddr X.secret)
    {idx : Nat} (hidx : idx < x.slots.length) {c preq off : Nat}
    (hs : x.slots[idx] = .nestedGroup c preq off) :
    AZ m (x.slotAddr idx + BitVec.ofNat 64 (16 * off)) x.metaAddr
      (packMetaFlags x.lastIdx x.freeable x.sc x.mapPages) X.secret (hbN idx)
      (BitVec.ofNat 16 (idx * (x.stride / 16) + off))
      ((packMetaFlags x.lastIdx x.freeable x.sc x.mapPages).extractLsb' 8 8 ++
        (packMetaFlags x.lastIdx x.freeable x.sc x.mapPages).extractLsb' 0 8)
      ((packMetaFlags x.lastIdx x.freeable x.sc x.mapPages).extractLsb' 0 8)
      x.availMask x.freedMask (BitVec.ofNat 16 (sizeClassUnits x.sc)) ∧
    (x.slotAddr idx + BitVec.ofNat 64 (16 * off)).toNat = x.groupAddr.toNat + (16 + idx * x.stride + 16 * off) ∧
    (packMetaFlags x.lastIdx x.freeable x.sc x.mapPages).toNat =
      x.lastIdx % 32 + 32 + x.sc % 64 * 64 + x.mapPages * 4096 := by
  have hwf := si_wf hsi x hx
  have F := gfacts hwf
  have hsl := wf_slot hwf idx hidx
  rw [hs] at hsl
  obtain ⟨_, _, ⟨ma, hma, k, hk, hM⟩, _, hG16, hli32, _, hfr, h9, h10, _, h12, _, _, h15, _, h17,
    _⟩ := hwf
  obtain ⟨gPrev, gNext, gMem, gAv, gFm, gFl, gGrp, _, _, _, gSlots, _⟩ := hG
  have hsr := gSlots idx hidx
  rw [hs] at hsr
  have hH : BytesAt m (x.slotAddr idx + BitVec.ofNat 64 (16 * off) - 4#64)
      (0#8 :: hbN idx :: leBytes16 (BitVec.ofNat 16 (idx * (x.stride / 16) + off))) := by
    have hp := hsr.1
    unfold SlotPrefixRep at hp
    split at hp
    · rename_i h0
      subst h0
      rw [show x.slotAddr idx + BitVec.ofNat 64 (16 * 0) = x.slotAddr idx by simp]
      exact hp
    · exact hp.2
  have hmaR := hMA ma hma
  have hmaI := si_ma hsi ma hma
  have hsm := stride_mod x
  have hoff : 16 * off + preq + 4 ≤ x.stride := hsl.2.2.2.1
  have hP := slotAddr_toNat hsi hx hidx off (by omega)
  have hq : x.stride = 16 * (x.stride / 16) := by omega
  have hidxl : idx ≤ x.lastIdx := by have := F.len; omega
  have hW : idx * (x.stride / 16) + off < 65536 := by
    rcases h15 with h15 | h15
    · have := mul_succ_le (S := x.stride) (show idx < x.lastIdx + 1 by omega)
      have e : idx * x.stride = 16 * (idx * (x.stride / 16)) := by
        rw [hq, Nat.mul_left_comm]; simp
      omega
    · have : idx = 0 := by omega
      subst this; simp; omega
  have hWn : (BitVec.ofNat 16 (idx * (x.stride / 16) + off)).toNat = idx * (x.stride / 16) + off := by
    simp; omega
  have hGa : x.slotAddr idx + BitVec.ofNat 64 (16 * off) +
      (0xfffffffffffffff0#64 - BitVec.ofNat 64 (16 * (BitVec.ofNat 16 (idx * (x.stride / 16) + off)).toNat))
      = x.groupAddr := by
    rw [hWn]
    apply BitVec.eq_of_toNat_eq
    have e : idx * x.stride = 16 * (idx * (x.stride / 16)) := by
      rw [hq, Nat.mul_left_comm]; simp
    have hb := F.bound
    have hf := F.fp
    have := mul_succ_le (S := x.stride) (show idx < x.lastIdx + 1 by omega)
    rw [BitVec.toNat_add, BitVec.toNat_sub, hP]
    simp only [BitVec.toNat_ofNat]
    generalize idx * (x.stride / 16) = t at *
    omega
  have hMb : x.metaAddr &&& 0xfffffffffffff000#64 = ma.base := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_page, hM, toNat_add_ofNat_q837l _ _ (by unfold PURE_USER_VA_LIMIT at hmaI; unfold META_AREA_NSLOTS at hmaI; omega)]
    unfold META_AREA_NSLOTS at hmaI
    omega
  obtain ⟨rG, cG⟩ := u64_read gGrp
  obtain ⟨rM, cM⟩ := u64_read gMem
  obtain ⟨rAV, cAV⟩ := u32_read gAv
  obtain ⟨rFM, cFM⟩ := u32_read gFm
  obtain ⟨rF, cF⟩ := u64_read gFl
  obtain ⟨rF16, cF16, rF8, cF8⟩ := u64_low gFl
  obtain ⟨rK, cK⟩ := u64_read hK
  obtain ⟨rK2, cK2⟩ := u64_read hmaR.2.1
  obtain ⟨r4, c4⟩ := u8_read hH
  obtain ⟨r3, c3⟩ := u8_read (bytesAt_drop hH 1)
  obtain ⟨r2, c2⟩ := u16_read (bytesAt_drop hH 2)
  have eK : (0x1011000#64 + 0x218#64 : BitVec 64) = mallocCtxAddr := by decide
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    hP, ?_⟩
  · rw [a_fc]; exact r4
  · rw [a_fd]; exact r3
  · rw [a_fe]; exact r2
  · rw [hGa]; exact rG
  · rw [hGa]; exact rM
  · exact rF8
  · exact rAV
  · exact rFM
  · rw [eK]; exact rK
  · rw [hMb, BitVec.add_zero]; exact rK2
  · exact rF16
  · exact rF
  · rw [a_fc]; exact c4
  · rw [a_fd]; exact c3
  · rw [a_fe]; exact c2
  · rw [hGa]; exact cG
  · exact cM
  · exact cF8
  · exact cAV
  · exact cFM
  · rw [eK]; exact cK
  · rw [hMb, BitVec.add_zero]; exact cK2
  · exact cF16
  · exact cF
  · rw [hfr]
    apply toNat_pack
    by_cases h0 : 0 < x.mapPages
    · have := F.bound; unfold fpLen at this; simp only [h0, if_true] at this; omega
    · omega

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_N24
/-!
# q812 `nontrivial_free` (Brief S): path E before the nested call, the representation

At `0x100b624` on the `next = 0` path the memory is the entry's with the prologue's frame and the
new usage word for `g.sc` written (`A1`: the frame window or that word). `NC.y1`: it represents
the caller's state with the usage updated and the child's group dropped (`Y1`), every byte of the
caller's regions being untouched.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812L2

theorem lock_ne_ctx {i j : Nat} (hi : i < 8) (hj : j < 0x3a0) :
    mallocLockAddr + BitVec.ofNat 64 i ≠ mallocCtxAddr + BitVec.ofNat 64 j := by
  intro h
  have := congrArg BitVec.toNat h
  rw [toNat_add_ofNat_q837l _ _ (by simp [mallocLockAddr]; omega),
    toNat_add_ofNat_q837l _ _ (by simp [mallocCtxAddr]; omega)] at this
  simp [mallocLockAddr, mallocCtxAddr] at this
  omega

theorem repl_ne_ctx {i j : Nat} (hi : i < 4) (hj : j < 0x3a0) :
    mallocReplacedAddr + BitVec.ofNat 64 i ≠ mallocCtxAddr + BitVec.ofNat 64 j := by
  intro h
  have := congrArg BitVec.toNat h
  rw [toNat_add_ofNat_q837l _ _ (by simp [mallocReplacedAddr]; omega),
    toNat_add_ofNat_q837l _ _ (by simp [mallocCtxAddr]; omega)] at this
  simp [mallocReplacedAddr, mallocCtxAddr] at this
  omega

theorem lock_img {i : Nat} (hi : i < 4) : InImage (mallocLockAddr + BitVec.ofNat 64 i) := by
  refine heapStatic_image (Or.inr (Or.inl ?_))
  simp only [InRange, mallocLockAddr]
  rw [toNat_add_ofNat_q837l _ _ (by simp; omega)]
  simp; omega

theorem repl_img {i : Nat} (hi : i < 4) : InImage (mallocReplacedAddr + BitVec.ofNat 64 i) := by
  refine heapStatic_image (Or.inr (Or.inr ?_))
  simp only [InRange, mallocReplacedAddr]
  rw [toNat_add_ofNat_q837l _ _ (by simp; omega)]
  simp; omega

theorem u64At_w64' {m : Memory} {a v : BitVec 64} (h : Q772.RwN m a 8) : U64At (m.write64 a v) a v := by
  have W := Q772.Wrote.w64_q837l (A := fun _ => True) v (fun _ _ => trivial) h
  intro i hi
  have hi8 : i < 8 := by simpa [leBytes64] using hi
  refine ⟨W.isRw_q837l (h i hi8), ?_⟩
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  unfold Mem.write64
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [Q772.read8_write8, BitVec.add_right_inj, if_true,
      if_false] <;> rfl

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {g : GroupDesc}
  {h3 : BitVec 8 × BitVec 16} {req off : Nat}

/-- No byte of the caller's regions is in `A1`. -/
theorem NC.a1Reg (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (h48 : g.sc < 48) {a : BitVec 64}
    (h : InMRegion p.st p.rs a) : ¬ A1 (s false).sp g.sc a := by
  have hM := (c.mb false).2.1.1 a h
  rintro (hw | ⟨j, hj, rfl⟩)
  · exact hM.2.2.1 ((c.win V).2 false _ hw).2.2.2
  · exact hM.2.2.2 (heapStatic_image (ctx_hs _ (by omega)))

theorem NC.a1RegW (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (h48 : g.sc < 48) {a : BitVec 64}
    (h : InMRegion (withUserSlot p.st p.gPos p.idx req off) p.rs a) : ¬ A1 (s false).sp g.sc a :=
  c.a1Reg V h48 (V.rtW.reg h)

/-- A context byte off `[0x50, 0x350)` is not in `A1`. -/
theorem NC.a1Ctx (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (h48 : g.sc < 48) {o : Nat}
    (ho : o < 0x3a0) (hn : ¬ (0x1d0 + 8 * g.sc ≤ o ∧ o < 0x1d0 + 8 * g.sc + 8)) :
    ¬ A1 (s false).sp g.sc (mallocCtxAddr + BitVec.ofNat 64 o) := by
  rintro (hw | ⟨j, hj, e⟩)
  · exact c.ctxW V false o ho hw
  · have := ctx_inj ho (by omega) e
    omega

theorem NC.w1 (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (h48 : g.sc < 48) (b : Bool)
    (Vu : BitVec 64) :
    Q772.Wrote (A1 (s false).sp g.sc) (s b).mem
      ((nM (s b) ((s false).sp + 0xffffffffffffffe0#64)).write64 (usageA g.sc) Vu) := by
  have rU : Q772.RwN (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) (usageA g.sc) 8 :=
    Q812C.rwN_of (c.ctx64 V b (by omega) ((c.mb b).1.1.2.2.2.2.2.2.2.2.2.2.2.2.1 g.sc h48)) 8
      (by simp [leBytes64])
  exact ((c.frw V b).mono_q837l (fun a h => Or.inl h)).trans_q837l
    (Q772.Wrote.w64_q837l Vu (fun j hj => Or.inr ⟨j, hj, by rw [add_ofNat_add_q837l]⟩) rU)

theorem NC.u1 (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (h48 : g.sc < 48) (b : Bool)
    (Vu : BitVec 64) :
    U64At ((nM (s b) ((s false).sp + 0xffffffffffffffe0#64)).write64 (usageA g.sc) Vu) (usageA g.sc) Vu :=
  u64At_w64' (Q812C.rwN_of (c.ctx64 V b (by omega)
    ((c.mb b).1.1.2.2.2.2.2.2.2.2.2.2.2.2.1 g.sc h48)) 8 (by simp [leBytes64]))

/-- `MRep` before the nested branch on path E. -/
theorem NC.y1 (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (h48 : g.sc < 48)
    (hnx : g.nextMeta = 0#64)
    (hfull : 1#32 <<< p.idx + (g.availMask ||| g.freedMask) = (2#32 <<< g.lastIdx) - 1#32)
    (b : Bool) (Vu : BitVec 64) :
    MRep { s b with mem := (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)).write64 (usageA g.sc) Vu }
      { p.st with usageByClass := p.st.usageByClass.set g.sc Vu, groups := p.st.groups.eraseIdx p.gPos, activeRings := p.st.activeRings } := by
  have W1 := c.w1 V h48 b Vu
  have hp : PV (s b).mem ((nM (s b) ((s false).sp + 0xffffffffffffffe0#64)).write64 (usageA g.sc) Vu) :=
    fun a => ⟨W1.perm a, W1.vm a⟩
  have hrep := (c.mb b).1
  have hsi := V.hsi
  have eMA : (withUserSlot p.st p.gPos p.idx req off).metaAreas = p.st.metaAreas := by rw [V.w]
  have eFR : (withUserSlot p.st p.gPos p.idx req off).freeMetaRing = p.st.freeMetaRing := by rw [V.w]
  have hl : p.st.usageByClass.length = 48 := by
    have := V.hsi.2.2.1; rw [V.w] at this; exact this
  have hr := V.offR (V.offB hnx)
  refine mrep_Y hrep hp (fun o ho hn => W1.rd _ (c.a1Ctx V h48 ho (by omega)))
    (fun i hi => W1.rd _ ?_) (fun i hi => W1.rd _ ?_) (fun ma hma y hy => W1.rd _ ?_)
    (fun f hf y hy => W1.rd _ ?_) (fun sc hsc => ?_) (fun sc hsc => ?_) (fun z hz => ?_) rfl rfl
  · rintro (hw | ⟨j, hj, e⟩)
    · exact ((c.win V).2 false _ hw).2.2.1 (lock_img hi)
    · exact lock_ne_ctx (by omega) (by omega) e
  · rintro (hw | ⟨j, hj, e⟩)
    · exact ((c.win V).2 false _ hw).2.2.1 (repl_img hi)
    · exact repl_ne_ctx hi (by omega) e
  · rw [← eMA] at hma
    exact c.a1RegW V h48 (Or.inr (Or.inl (inMeta_of hsi hma (by omega))))
  · rw [← eFR] at hf
    obtain ⟨-, ma, hma, k, hk, hfe⟩ := si_freeMeta hsi f hf
    have hc := si_metaAreas hsi ma hma
    unfold META_AREA_NSLOTS at hc
    rw [hfe, add_ofNat_add_q837l]
    exact c.a1RegW V h48 (Or.inr (Or.inl (inMeta_of hsi hma (by omega))))
  · have e : activeHeadMeta { p.st with usageByClass := p.st.usageByClass.set g.sc Vu, groups := p.st.groups.eraseIdx p.gPos, activeRings := p.st.activeRings } sc =
        activeHeadMeta p.st sc :=
      V.ahmE hr (F := p.st.freeMetaRing) (u := p.st.usageByClass.set g.sc Vu) (q := p.st.seq)
        (us := p.st.unmapSeq) sc
    rw [e]
    exact bytesAt_wr W1 (fun i hi => by
      have hi8 : i < 8 := by simpa [leBytes64] using hi
      rw [add_ofNat_add_q837l]; exact c.a1Ctx V h48 (by omega) (by omega)) (c.actS b hsc)
  · by_cases e : sc = g.sc
    · subst e
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega)]
      exact c.u1 V h48 b Vu
    · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e), ← List.getD_eq_getElem?_getD]
      exact bytesAt_wr W1 (fun i hi => by
        have hi8 : i < 8 := by simpa [leBytes64] using hi
        rw [add_ofNat_add_q837l]; exact c.a1Ctx V h48 (by omega) (by omega))
        (hrep.1.2.2.2.2.2.2.2.2.2.2.2.2.1 sc hsc)
  · have hzS : z ∈ p.st.groups := (List.eraseIdx_sublist _ _).subset hz
    have hzne : z ≠ g := ((mem_erase_iff' GroupDesc.groupId V.hg V.ids).1 hz).1
    have hid : z.groupId ≠ g.groupId := fun e => hzne (V.eq hzS e)
    refine V.grpKeep hfull (c.msepW V) hp W1 (fun a ha => Or.inl ⟨fun ht => ?_, fun hm => ?_⟩) hzS hid
      (hrep.2.2.2.1 z hzS)
    · exact c.a1RegW V h48 (Or.inl ht) ha
    · exact c.a1RegW V h48 (Or.inr (Or.inl hm)) ha

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_N25
/-!
# q812 `nontrivial_free` (Brief S): path E at the nested call, the representation

After `*(P) = 0` (the child's header word, `P = g.groupAddr`) the memory represents the inner
state of path E: the caller's with the usage updated, the child dropped and the parent's slot
turned free (`NC.ziE`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812L2

section
variable {st : MallocngState} {gPos idx : Nat} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

theorem VD.grpZi' (V : VD st gPos idx g h3 req off)
    (hfull : 1#32 <<< idx + (g.availMask ||| g.freedMask) = (2#32 <<< g.lastIdx) - 1#32)
    {env : HeapEnv} {rs : List (BitVec 64 × Nat)} (hsep : MSep env (withUserSlot st gPos idx req off) rs)
    {m1 m2 : Memory} (hp : PV m1 m2) (hW : Q772.Wrote (PW g.groupAddr) m1 m2)
    (hG : ∀ x ∈ st.groups.eraseIdx gPos, GroupRep m1 x)
    {pg : GroupDesc} (hpg : pg ∈ st.groups) {pidx : Nat} (hpi : pidx < pg.slots.length)
    {c pr poff : Nat} (hps : pg.slots[pidx] = .nestedGroup c pr poff) :
    ∀ z ∈ (st.groups.eraseIdx gPos).map (rqG pg.groupId pidx (.free (some (hdOf pg pidx poff)))),
      GroupRep m2 z := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
  have hxS : x ∈ st.groups := (List.eraseIdx_sublist _ _).subset hx
  have hxne : x ≠ g := ((mem_erase_iff' GroupDesc.groupId V.hg V.ids).1 hx).1
  have hid : x.groupId ≠ g.groupId := fun e => hxne (V.eq hxS e)
  have hk := V.grpKeep hfull hsep hp hW (fun a ha => Or.inr ha) hxS hid (hG x hx)
  by_cases e : x.groupId = pg.groupId
  · have := nodup_map_inj V.ids hxS hpg e
    subst this
    exact groupRep_rqFree hpi hps hk
  · rw [rqG_ne e]; exact hk

/-- The child's header word is in a group mapping of `W`. -/
theorem VD.pwReg (V : VD st gPos idx g h3 req off) {rs : List (BitVec 64 × Nat)} {a : BitVec 64}
    (h : PW g.groupAddr a) : InMRegion (withUserSlot st gPos idx req off) rs a := by
  obtain ⟨j, hj, rfl⟩ := h
  exact Or.inl (V.pFp hj).2

end

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {g : GroupDesc}
  {h3 : BitVec 8 × BitVec 16} {req off : Nat}

theorem NC.pwImg (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) {a : BitVec 64}
    (h : PW g.groupAddr a) : ¬ InImage a :=
  ((c.msepW V).1 a (V.pwReg h)).2.2.2

theorem NC.pwMeta (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) {a : BitVec 64}
    (h : PW g.groupAddr a) : ¬ InMetaArea (withUserSlot p.st p.gPos p.idx req off) a := by
  obtain ⟨j, hj, rfl⟩ := h
  exact fun hm => regApart (c.msepW V) (V.pFp hj).2 hm

/-- `MRep` at the nested call on path E. -/
theorem NC.ziE (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (h48 : g.sc < 48)
    (hnx : g.nextMeta = 0#64)
    (hfull : 1#32 <<< p.idx + (g.availMask ||| g.freedMask) = (2#32 <<< g.lastIdx) - 1#32)
    (b : Bool) (Vu : BitVec 64) {pg : GroupDesc} {pidx preq poff : Nat}
    (K : FK (withUserSlot p.st p.gPos p.idx req off) V.gW pg pidx preq poff) (f : BitVec 32)
    (t : State)
    (hm : t.mem = ((nM (s b) ((s false).sp + 0xffffffffffffffe0#64)).write64 (usageA g.sc) Vu).write64
      g.groupAddr 0#64)
    (ho : t.os = (s b).os) :
    MRep t (innerSt (stE (nxS V pg pidx f) p.gPos g.metaAddr) p.st.freeMetaRing p.st.nextAllocId
      (p.st.usageByClass.set g.sc Vu) pg.groupId pidx (hdOf pg pidx poff)) := by
  rw [V.ziEqE]
  have Y := c.y1 V h48 hnx hfull b Vu
  have W1 := c.w1 V h48 b Vu
  have hgne : pg.groupId ≠ g.groupId := by
    intro e
    have : pg = V.gW := nodup_map_inj (si_ids V.hsi) K.hpg V.wmem e
    subst this
    exact K.hns pidx K.hpi _ _ _ K.hpsl
  have hpgS : pg ∈ p.st.groups := V.memSt K.hpg hgne
  have rP : Q772.RwN ((nM (s b) ((s false).sp + 0xffffffffffffffe0#64)).write64 (usageA g.sc) Vu)
      g.groupAddr 8 :=
    W1.rwN (Q812C.rwN_of ((c.mb b).1.2.2.2.1 g V.mem).2.2.2.2.2.2.1 8 (by simp [leBytes64]))
  have W2 : Q772.Wrote (PW g.groupAddr)
      ((nM (s b) ((s false).sp + 0xffffffffffffffe0#64)).write64 (usageA g.sc) Vu) t.mem := by
    rw [hm]; exact Q772.Wrote.w64_q837l _ (fun j hj => ⟨j, hj, rfl⟩) rP
  have hp : PV ((nM (s b) ((s false).sp + 0xffffffffffffffe0#64)).write64 (usageA g.sc) Vu) t.mem :=
    fun a => ⟨W2.perm a, W2.vm a⟩
  have nI : ∀ a, InImage a → ¬ PW g.groupAddr a := fun a hi hw => c.pwImg V hw hi
  have hY := Y.1
  have R := mrep_Y (s2 := t) Y hp
    (fun o ho' hn => W2.rd _ (nI _ (heapStatic_image (ctx_hs o ho'))))
    (fun i hi => W2.rd _ (nI _ (lock_img hi)))
    (fun i hi => W2.rd _ (nI _ (repl_img hi)))
    (fun ma hma y hy => W2.rd _ (fun hw => c.pwMeta V hw (by
      have eMA : (withUserSlot p.st p.gPos p.idx req off).metaAreas = p.st.metaAreas := by rw [V.w]
      have hma' : ma ∈ (withUserSlot p.st p.gPos p.idx req off).metaAreas := by rw [eMA]; exact hma
      exact inMeta_of V.hsi hma' (by omega))))
    (fun fm hf y hy => W2.rd _ (fun hw => c.pwMeta V hw (by
      have eFR : (withUserSlot p.st p.gPos p.idx req off).freeMetaRing = p.st.freeMetaRing := by rw [V.w]
      have hf' : fm ∈ (withUserSlot p.st p.gPos p.idx req off).freeMetaRing := by rw [eFR]; exact hf
      obtain ⟨-, ma, hma, k, hk, hfe⟩ := si_freeMeta V.hsi fm hf'
      have hc := si_metaAreas V.hsi ma hma
      unfold META_AREA_NSLOTS at hc
      rw [hfe, add_ofNat_add_q837l]
      exact inMeta_of V.hsi hma (by omega))))
    (u := p.st.usageByClass.set g.sc Vu)
    (G := (p.st.groups.eraseIdx p.gPos).map (rqG pg.groupId pidx (.free (some (hdOf pg pidx poff)))))
    (R := p.st.activeRings)
    (fun sc hsc => by
      have e : activeHeadMeta { p.st with usageByClass := p.st.usageByClass.set g.sc Vu, groups := (p.st.groups.eraseIdx p.gPos).map (rqG pg.groupId pidx (.free (some (hdOf pg pidx poff)))), activeRings := p.st.activeRings } sc =
          activeHeadMeta { p.st with usageByClass := p.st.usageByClass.set g.sc Vu, groups := p.st.groups.eraseIdx p.gPos, activeRings := p.st.activeRings } sc := by
        rw [ahm_eq, ahm_eq]
        congr 1
        exact Option.map_congr (fun i _ => find_rq { p.st with usageByClass := p.st.usageByClass.set g.sc Vu, groups := p.st.groups.eraseIdx p.gPos, activeRings := p.st.activeRings } pg.groupId pidx _ i)
      rw [e]
      exact bytesAt_wr W2 (fun i hi => by
        have hi8 : i < 8 := by simpa [leBytes64] using hi
        rw [add_ofNat_add_q837l]; exact nI _ (heapStatic_image (ctx_hs _ (by omega))))
        (hY.2.2.2.2.2.2.2.2.2.2.2.1 sc hsc))
    (fun sc hsc => bytesAt_wr W2 (fun i hi => by
        have hi8 : i < 8 := by simpa [leBytes64] using hi
        rw [add_ofNat_add_q837l]; exact nI _ (heapStatic_image (ctx_hs _ (by omega))))
        (hY.2.2.2.2.2.2.2.2.2.2.2.2.1 sc hsc))
    (V.grpZi' hfull (c.msepW V) hp W2 (fun x hx => Y.2.2.2.1 x hx) hpgS K.hpi K.hpsl)
    (by rw [ho]) (by rw [ho])
  exact R

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_N26
/-!
# q812 `nontrivial_free` (Brief S): path E at the nested call, `MBody` and `AvailNotLazy`

`NC.mbE`, `NC.anlE`: the inner precondition's state clauses for the path-E inner state at any `t`
whose memory is the path-E memory with `*(g.groupAddr) = 0`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812L2

section
variable {st : MallocngState} {gPos idx : Nat} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

theorem VD.pgNe (V : VD st gPos idx g h3 req off) {pg : GroupDesc} {pidx preq poff : Nat}
    (K : FK (withUserSlot st gPos idx req off) V.gW pg pidx preq poff) : pg.groupId ≠ g.groupId := by
  intro e
  have : pg = V.gW := nodup_map_inj (si_ids V.hsi) K.hpg V.wmem e
  subst this
  exact K.hns pidx K.hpi _ _ _ K.hpsl

theorem VD.pgSt (V : VD st gPos idx g h3 req off) {pg : GroupDesc} {pidx preq poff : Nat}
    (K : FK (withUserSlot st gPos idx req off) V.gW pg pidx preq poff) : pg ∈ st.groups :=
  V.memSt K.hpg (V.pgNe K)

theorem VD.ubE (V : VD st gPos idx g h3 req off) {pg : GroupDesc} {pidx preq poff : Nat}
    (K : FK (withUserSlot st gPos idx req off) V.gW pg pidx preq poff) (hd : BitVec 8 × BitVec 16) :
    ∀ x ∈ st.groups.eraseIdx gPos, ub (rqG pg.groupId pidx (.free (some hd)) x) = ub x := by
  intro x hx
  refine ub_rq (fun e hi => ?_)
  have hxS : x ∈ st.groups := (List.eraseIdx_sublist _ _).subset hx
  have : x = pg := nodup_map_inj V.ids hxS (V.pgSt K) e
  subst this
  exact ⟨_, _, _, K.hpsl⟩

end

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {g : GroupDesc}
  {h3 : BitVec 8 × BitVec 16} {req off : Nat}

theorem NC.w12 (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (h48 : g.sc < 48) (b : Bool)
    (Vu : BitVec 64) (t : State)
    (hm : t.mem = ((nM (s b) ((s false).sp + 0xffffffffffffffe0#64)).write64 (usageA g.sc) Vu).write64
      g.groupAddr 0#64) :
    Q772.Wrote (fun a => A1 (s false).sp g.sc a ∨ PW g.groupAddr a) (s b).mem t.mem := by
  have W1 := c.w1 V h48 b Vu
  have rP : Q772.RwN ((nM (s b) ((s false).sp + 0xffffffffffffffe0#64)).write64 (usageA g.sc) Vu)
      g.groupAddr 8 :=
    W1.rwN (Q812C.rwN_of ((c.mb b).1.2.2.2.1 g V.mem).2.2.2.2.2.2.1 8 (by simp [leBytes64]))
  rw [hm]
  exact (W1.mono_q837l (fun a h => Or.inl h)).trans_q837l
    (Q772.Wrote.w64_q837l _ (fun j hj => Or.inr ⟨j, hj, rfl⟩) rP)

theorem NC.mbE (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (h48 : g.sc < 48)
    (hmp : g.mapPages = 0) (hnx : g.nextMeta = 0#64)
    (hfull : 1#32 <<< p.idx + (g.availMask ||| g.freedMask) = (2#32 <<< g.lastIdx) - 1#32)
    (b : Bool) (Vu : BitVec 64) {pg : GroupDesc} {pidx preq poff : Nat}
    (K : FK (withUserSlot p.st p.gPos p.idx req off) V.gW pg pidx preq poff) (f : BitVec 32)
    (t : State)
    (hm : t.mem = ((nM (s b) ((s false).sp + 0xffffffffffffffe0#64)).write64 (usageA g.sc) Vu).write64
      g.groupAddr 0#64)
    (ho : t.os = (s b).os) :
    MBody env p.L (innerSt (stE (nxS V pg pidx f) p.gPos g.metaAddr) p.st.freeMetaRing p.st.nextAllocId
      (p.st.usageByClass.set g.sc Vu) pg.groupId pidx (hdOf pg pidx poff)) p.rs (p.fl ++ [g.metaAddr]) t := by
  have hrep := c.ziE V h48 hnx hfull b Vu K f t hm ho
  have Z := V.zrE hmp pg pidx f g.metaAddr p.st.freeMetaRing (p.st.usageByClass.set g.sc Vu)
    (hdOf pg pidx poff)
  have e := V.ziEqE pg pidx f g.metaAddr (p.st.usageByClass.set g.sc Vu) (hdOf pg pidx poff)
  rw [e] at hrep Z ⊢
  have W := c.w12 V h48 b Vu t hm
  refine V.mbodyZi Z (φ := rqG pg.groupId pidx (.free (some (hdOf pg pidx poff)))) (fun _ => rfl) rfl
    rfl rfl rfl rfl ?_ (c.mb b) hrep (fun a => ⟨W.perm a, W.vm a⟩) (fun a hi hn => W.rd _ ?_)
  · exact V.blocksZi hfull (Zi := { p.st with usageByClass := p.st.usageByClass.set g.sc Vu, groups := (p.st.groups.eraseIdx p.gPos).map (rqG pg.groupId pidx (.free (some (hdOf pg pidx poff)))), activeRings := p.st.activeRings }) rfl (V.ubE K _)
  · rintro ((hw | ⟨j, hj, rfl⟩) | hp)
    · exact ((c.win V).2 false _ hw).2.2.1 hi
    · exact hn (ctx_hs _ (by omega))
    · exact c.pwImg V hp hi

theorem NC.anlE (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (h48 : g.sc < 48)
    (b : Bool) (Vu : BitVec 64) {pg : GroupDesc} {pidx : Nat} (f : BitVec 32) (hd : BitVec 8 × BitVec 16)
    (t : State)
    (hm : t.mem = ((nM (s b) ((s false).sp + 0xffffffffffffffe0#64)).write64 (usageA g.sc) Vu).write64
      g.groupAddr 0#64) :
    AvailNotLazy t (innerSt (stE (nxS V pg pidx f) p.gPos g.metaAddr) p.st.freeMetaRing p.st.nextAllocId
      (p.st.usageByClass.set g.sc Vu) pg.groupId pidx hd) := by
  have W := c.w12 V h48 b Vu t hm
  rw [V.ziEqE]
  exact Q812CI.anl_vm (fun a => W.vm a) rfl rfl (c.anl b)

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_N27
/-!
# q812 `nontrivial_free` (Brief S): the nested `get_meta`'s checks pass

`nnN_of`: for a child held in `nestedGroup` slot `idx` of `x` (`x.sc < 48`), the arithmetic of the
inlined `get_meta` (`NN`): alignment, `idx ≤ last_idx`, the slot's bits clear, the class, the
offset bounds against the class's unit size, and the mapping bound. Adapted from `Q812C.azn_of`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812C (f16_toNat units_le units_big units_27 si_trim stride_mod)

theorem nnN_of {X : MallocngState} (hsi : StateInv X) {x : GroupDesc} (hx : x ∈ X.groups)
    {idx : Nat} (hidx : idx < x.slots.length) {c preq off : Nat}
    (hs : x.slots[idx] = .nestedGroup c preq off)
    (hPt : (x.slotAddr idx + BitVec.ofNat 64 (16 * off)).toNat = x.groupAddr.toNat + (16 + idx * x.stride + 16 * off))
    (hfl : (packMetaFlags x.lastIdx x.freeable x.sc x.mapPages).toNat =
      x.lastIdx % 32 + 32 + x.sc % 64 * 64 + x.mapPages * 4096) :
    NN (x.slotAddr idx + BitVec.ofNat 64 (16 * off)) (hbN idx)
      (BitVec.ofNat 16 (idx * (x.stride / 16) + off))
      ((packMetaFlags x.lastIdx x.freeable x.sc x.mapPages).extractLsb' 8 8 ++
        (packMetaFlags x.lastIdx x.freeable x.sc x.mapPages).extractLsb' 0 8)
      ((packMetaFlags x.lastIdx x.freeable x.sc x.mapPages).extractLsb' 0 8)
      x.availMask x.freedMask (packMetaFlags x.lastIdx x.freeable x.sc x.mapPages)
      (BitVec.ofNat 16 (sizeClassUnits x.sc)) := by
  have hwf := si_wf hsi x hx
  have F := gfacts hwf
  have hsl := wf_slot hwf idx hidx
  rw [hs] at hsl
  have h48 : x.sc < 48 := hsl.2.1
  obtain ⟨_, _, _, _, hG16, hli32, _, hfr, h9, h10, _, h12, _, _, h15, _, h17, _⟩ := hwf
  have hsm := stride_mod x
  have hoff : 16 * off + preq + 4 ≤ x.stride := hsl.2.2.2.1
  have hoff255 : off ≤ 255 := hsl.2.2.1
  have hidxl : idx ≤ x.lastIdx := by have := F.len; omega
  have hhb : (hbN idx).toNat % 32 = idx := by rw [hbN_mod]; omega
  have hF16 := f16_toNat (packMetaFlags x.lastIdx x.freeable x.sc x.mapPages)
  have hF8 : ((packMetaFlags x.lastIdx x.freeable x.sc x.mapPages).extractLsb' 0 8).toNat =
      (packMetaFlags x.lastIdx x.freeable x.sc x.mapPages).toNat % 256 := by
    simp [BitVec.extractLsb'_toNat]
  have hsc : ((packMetaFlags x.lastIdx x.freeable x.sc x.mapPages).extractLsb' 8 8 ++
      (packMetaFlags x.lastIdx x.freeable x.sc x.mapPages).extractLsb' 0 8).toNat / 64 % 64 = x.sc := by
    rw [hF16, hfl]; omega
  have hmp : (packMetaFlags x.lastIdx x.freeable x.sc x.mapPages).toNat / 4096 = x.mapPages := by
    rw [hfl]; omega
  have hli8 : ((packMetaFlags x.lastIdx x.freeable x.sc x.mapPages).extractLsb' 0 8).toNat % 32 =
      x.lastIdx := by rw [hF8, hfl]; omega
  have hU : (BitVec.ofNat 16 (sizeClassUnits x.sc)).toNat = sizeClassUnits x.sc := by
    simp; have := (units_le _ h48).2; omega
  have hq : x.stride = 16 * (x.stride / 16) := by omega
  have hWn : (BitVec.ofNat 16 (idx * (x.stride / 16) + off)).toNat = idx * (x.stride / 16) + off := by
    simp
    rcases h15 with h15 | h15
    · have := mul_succ_le (S := x.stride) (show idx < x.lastIdx + 1 by omega)
      have e : idx * x.stride = 16 * (idx * (x.stride / 16)) := by
        rw [hq, Nat.mul_left_comm]; simp
      omega
    · have : idx = 0 := by omega
      subst this; simp; omega
  have hWmp : 0 < x.mapPages → (BitVec.ofNat 16 (idx * (x.stride / 16) + off)).toNat + 1 ≤
      x.mapPages * 256 := by
    intro h0
    have h12' := (h12 h0).2.2.2.1
    have := mul_succ_le (S := x.stride) (show idx < x.lastIdx + 1 by omega)
    have := Nat.mul_le_mul_right x.stride (show idx + 1 ≤ x.lastIdx + 1 by omega)
    have e : idx * x.stride = 16 * (idx * (x.stride / 16)) := by
      rw [hq, Nat.mul_left_comm]; simp
    rw [hWn]
    rw [Nat.add_mul, Nat.one_mul] at this
    generalize idx * (x.stride / 16) = t at *
    omega
  refine ⟨?_, ?_, ?_, ?_, by rw [hsc]; omega, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, hPt]
    simp only [BitVec.toNat_ofNat]
    rw [show (15 : Nat) % 2 ^ 64 = 2 ^ 4 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
    have e : idx * x.stride = 16 * (idx * (x.stride / 16)) := by
      rw [hq, Nat.mul_left_comm]; simp
    omega
  · rw [hhb, hli8]; exact hidxl
  · rw [hhb]
    have := hsl.1
    simp only [Bool.or_eq_false_iff, BitVec.getLsbD_or] at this
    exact this.1.1
  · rw [hhb]
    have := hsl.1
    simp only [Bool.or_eq_false_iff, BitVec.getLsbD_or] at this
    exact this.1.2
  · rw [hU, hhb, hWn]
    by_cases hc : x.lastIdx = 0 ∧ 0 < x.mapPages
    · have : idx = 0 := by omega
      subst this; simp
    · have hst : x.stride = sizeClassUnits x.sc * 16 := by
        unfold GroupDesc.stride groupStride sizeClassStride UNIT
        rw [if_pos h48, if_neg (by simpa using hc)]
      rw [hst, Nat.mul_div_cancel _ (by decide)]; omega
  · rw [hU, hhb, hWn]
    by_cases hc : x.lastIdx = 0 ∧ 0 < x.mapPages
    · have hst : x.stride = x.mapPages * 4096 - 16 := by
        unfold GroupDesc.stride groupStride
        rw [if_pos h48, if_pos (by simp [hc.1, hc.2])]
      have hi0 : idx = 0 := by omega
      subst hi0
      simp only [Nat.zero_mul, Nat.zero_add]
      rcases si_trim hsi x hx h48 hc.1 hc.2 with h28 | ⟨h27, h1⟩
      · have := units_big _ h48 h28; omega
      · rw [h27, units_27]; rw [hst, h1] at hoff; omega
    · have hst : x.stride = sizeClassUnits x.sc * 16 := by
        unfold GroupDesc.stride groupStride sizeClassStride UNIT
        rw [if_pos h48, if_neg (by simpa using hc)]
      rw [hst] at hoff
      rw [hst, Nat.mul_div_cancel _ (by decide)]; omega
  · intro h0
    rw [hmp] at h0 ⊢
    exact hWmp (by omega)

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_N28
/-!
# q812 `nontrivial_free` (Brief S): path E, the bytes written and the reads before the call

`NC.a1A`, `NC.pwA`: every byte path E writes before the nested call (frame, usage word, the child's
header word) is in the caller's footprint, read-write, neither frozen nor in the GOT. `NC.pEq`: the
parent's slot `pidx` at offset `poff` is the child's group. `NC.azE`, `NC.p0E`, `NC.tblE`: the reads
of the nested `get_meta` from the memory at `0x100b624`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812L2

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {g : GroupDesc}
  {h3 : BitVec 8 × BitVec 16} {req off : Nat}

theorem NC.a1A (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (h48 : g.sc < 48) (b : Bool)
    {a : BitVec 64} (h : A1 (s false).sp g.sc a) :
    MFp p.L p.st p.rs p.fl p.stackLo (s b) a ∧ IsRw (s b).mem a ∧ ¬ FrozenStatic a ∧ ¬ InGot a := by
  rcases h with hw | ⟨j, hj, rfl⟩
  · exact c.winA V b hw
  · have hs := ctx_hs (0x1d0 + 8 * g.sc + j) (by omega)
    have hU := (c.mb b).1.1.2.2.2.2.2.2.2.2.2.2.2.2.1 g.sc h48
    have hr := (hU j (by simp [leBytes64]; omega)).1
    rw [add_ofNat_add_q837l] at hr
    exact ⟨Or.inr (Or.inl hs), hr, heapStatic_not_frozen hs, heapStatic_not_got hs⟩

theorem NC.pwA (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool)
    {a : BitVec 64} (h : PW g.groupAddr a) :
    MFp p.L p.st p.rs p.fl p.stackLo (s b) a ∧ IsRw (s b).mem a ∧ ¬ FrozenStatic a ∧ ¬ InGot a := by
  have hni := c.pwImg V h
  obtain ⟨j, hj, rfl⟩ := h
  have hG := ((c.mb b).1.2.2.2.1 g V.mem).2.2.2.2.2.2.1
  have hr := (hG j (by simp [leBytes64]; omega)).1
  have F := gfacts (si_wf V.hsi _ V.wmem)
  have hb := F.bound
  have hf := F.fp
  have hS := F.stride
  have hjf : j < fpLen V.gW := by
    have : 16 ≤ (V.gW.lastIdx + 1) * V.gW.stride := by
      have := Nat.mul_le_mul_left (V.gW.lastIdx + 1) hS; omega
    omega
  have hnl : ¬ InLive p.L (g.groupAddr + BitVec.ofNat 64 j) := by
    intro hl
    obtain ⟨e, he, hre⟩ := hl
    exact (frame_noLive V.hsi (c.msepW V) (V.mabsW (c.mb false).2.2.1) V.wmem hjf
      (fun k hk o r _ h' => by omega)).1 ⟨e, List.mem_append_left _ he, hre⟩
  have htop : InTopGroup p.st (g.groupAddr + BitVec.ofNat 64 j) := V.rtW.top (V.pFp hj).2
  have hnf : ¬ InFlight p.fl (g.groupAddr + BitVec.ofNat 64 j) := by
    rintro ⟨m, hm, h1, h2⟩
    have hfl := (c.mb b).2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨⟨ma, hma, k, hk, rfl⟩, -, -⟩ := hfl.2 m hm
    have eMA : (withUserSlot p.st p.gPos p.idx req off).metaAreas = p.st.metaAreas := by rw [V.w]
    have hma' : ma ∈ (withUserSlot p.st p.gPos p.idx req off).metaAreas := by rw [eMA]; exact hma
    have hc := si_metaAreas V.hsi ma hma'
    unfold META_AREA_NSLOTS PURE_USER_VA_LIMIT at hc
    have hmN : (ma.base + BitVec.ofNat 64 (24 + 40 * k)).toNat = ma.base.toNat + (24 + 40 * k) :=
      toNat_add_ofNat_q837l _ _ (by omega)
    rw [hmN] at h1 h2
    have hmeta : InMetaArea p.st (g.groupAddr + BitVec.ofNat 64 j) :=
      ⟨ma, hma, by unfold InRange; omega⟩
    exact regApart (c.mb false).2.1 htop hmeta
  exact ⟨Or.inl ⟨Or.inl htop, hnl, hnf⟩, hr, fun hf' => hni (frozen_image hf'),
    fun hg => hni (frozen_image (Or.inl hg))⟩

end

section
variable {st : MallocngState} {gPos idx : Nat} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

/-- The parent's slot is the child's group; the child's class is below the parent's. -/
theorem VD.pEq (V : VD st gPos idx g h3 req off) {pg : GroupDesc} {pidx preq poff : Nat}
    (K : FK (withUserSlot st gPos idx req off) V.gW pg pidx preq poff) :
    pg.slotAddr pidx + BitVec.ofNat 64 (16 * poff) = g.groupAddr ∧ g.sc < pg.sc ∧ pg.sc < 48 ∧
      pidx < 32 := by
  have hw := wf_slot (si_wf V.hsi pg K.hpg) pidx K.hpi
  rw [K.hpsl] at hw
  obtain ⟨_, h48, _, _, cg, hcg, hid, hcsc, _, _, _, hga, _⟩ := hw
  have : cg = V.gW := nodup_map_inj (si_ids V.hsi) hcg V.wmem hid
  subst this
  have F := gfacts (si_wf V.hsi pg K.hpg)
  obtain ⟨_, _, _, _, _, hli32, _⟩ := si_wf V.hsi pg K.hpg
  exact ⟨hga.symm, hcsc, h48, by have := F.len; have := K.hpi; omega⟩

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_N29
/-!
# q812 `nontrivial_free` (Brief S): path E, the nested `get_meta`'s inputs at `0x100b624`

From the memory at `0x100b624` on path E (`(nM …).write64 (usageA g.sc) Vu`): `NC.azE` (`AZ` for
the parent's slot, with `P = g.groupAddr`), `NN` (`NC.nnE`), `NC.p0E` (`meta->mem = P`),
`NC.tblE` (the class-size table entry for the parent's class) and `NC.rPE` (`*(P)` writable).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812L2
open Q812C (AZ)

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {g : GroupDesc}
  {h3 : BitVec 8 × BitVec 16} {req off : Nat}

theorem NC.azE (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (h48 : g.sc < 48)
    (hnx : g.nextMeta = 0#64)
    (hfull : 1#32 <<< p.idx + (g.availMask ||| g.freedMask) = (2#32 <<< g.lastIdx) - 1#32)
    (b : Bool) (Vu : BitVec 64) {pg : GroupDesc} {pidx preq poff : Nat}
    (K : FK (withUserSlot p.st p.gPos p.idx req off) V.gW pg pidx preq poff) :
    AZ ((nM (s b) ((s false).sp + 0xffffffffffffffe0#64)).write64 (usageA g.sc) Vu) g.groupAddr
      pg.metaAddr (pkF pg) (withUserSlot p.st p.gPos p.idx req off).secret (hbN pidx)
      (BitVec.ofNat 16 (pidx * (pg.stride / 16) + poff))
      ((pkF pg).extractLsb' 8 8 ++ (pkF pg).extractLsb' 0 8) ((pkF pg).extractLsb' 0 8)
      pg.availMask pg.freedMask (BitVec.ofNat 16 (sizeClassUnits pg.sc)) ∧
    NN g.groupAddr (hbN pidx) (BitVec.ofNat 16 (pidx * (pg.stride / 16) + poff))
      ((pkF pg).extractLsb' 8 8 ++ (pkF pg).extractLsb' 0 8) ((pkF pg).extractLsb' 0 8)
      pg.availMask pg.freedMask (pkF pg) (BitVec.ofNat 16 (sizeClassUnits pg.sc)) ∧
    ((pkF pg).extractLsb' 8 8 ++ (pkF pg).extractLsb' 0 8).toNat / 64 % 64 = pg.sc := by
  have Y := c.y1 V h48 hnx hfull b Vu
  have eMA : (withUserSlot p.st p.gPos p.idx req off).metaAreas = p.st.metaAreas := by rw [V.w]
  have eSec : (withUserSlot p.st p.gPos p.idx req off).secret = p.st.secret := by rw [V.w]
  have hpgE : pg ∈ p.st.groups.eraseIdx p.gPos :=
    (mem_erase_iff' GroupDesc.groupId V.hg V.ids).2
      ⟨fun e => V.pgNe K (by rw [e]), V.pgSt K⟩
  have A := azN_of (m := (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)).write64 (usageA g.sc) Vu)
    V.hsi K.hpg (Y.2.2.2.1 pg hpgE)
    (fun ma hma => by rw [eSec]; exact Y.2.1 ma (by rw [← eMA]; exact hma))
    (by rw [eSec]; exact Y.1.1) K.hpi K.hpsl
  have N := nnN_of V.hsi K.hpg K.hpi K.hpsl A.2.1 A.2.2
  have hP := (V.pEq K).1
  rw [hP] at A N
  refine ⟨A.1, N, ?_⟩
  rw [Q812C.f16_toNat, A.2.2]
  have := (V.pEq K).2.2.1
  omega

theorem NC.p0E (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (h48 : g.sc < 48)
    (b : Bool) (Vu : BitVec 64) :
    ((nM (s b) ((s false).sp + 0xffffffffffffffe0#64)).write64 (usageA g.sc) Vu).read64
      (g.metaAddr + 0x10#64) = g.groupAddr ∧
    ((nM (s b) ((s false).sp + 0xffffffffffffffe0#64)).write64 (usageA g.sc) Vu).canRead
      (g.metaAddr + 0x10#64) 8 = true := by
  have W1 := c.w1 V h48 b Vu
  have hG := ((c.mb b).1.2.2.2.1 g V.mem).2.2.1
  refine Q812C.u64_read (bytesAt_wr W1 (fun i hi => ?_) hG)
  have hi8 : i < 8 := by simpa [leBytes64] using hi
  rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_ofNat_add_q837l]
  exact c.a1RegW V h48 (Or.inr (Or.inl (metaIn V.hsi V.wmem (y := 16 + i) (by omega))))

theorem NC.roE (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (h48 : g.sc < 48)
    (b : Bool) (Vu : BitVec 64) :
    Q812C.RoData ((nM (s b) ((s false).sp + 0xffffffffffffffe0#64)).write64 (usageA g.sc) Vu) :=
  Q812C.roData_of_loaded (s := { s b with mem :=
      (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)).write64 (usageA g.sc) Vu })
    (imageLoaded_ofG (c.ld b) (c.w1 V h48 b Vu) (fun x hx =>
      ⟨(c.a1A V h48 b hx).2.1, (c.a1A V h48 b hx).2.2.2⟩))

theorem NC.rPE (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (h48 : g.sc < 48)
    (b : Bool) (Vu : BitVec 64) :
    Q772.RwN ((nM (s b) ((s false).sp + 0xffffffffffffffe0#64)).write64 (usageA g.sc) Vu)
      g.groupAddr 8 :=
  (c.w1 V h48 b Vu).rwN (Q812C.rwN_of ((c.mb b).1.2.2.2.1 g V.mem).2.2.2.2.2.2.1 8 (by simp [leBytes64]))

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_N30
/-!
# q812 `nontrivial_free` (Brief S): path E (`next = 0`) from `0x100b624`

`nzE`: the `TZ6` obligation of `NZ6` for the path where the emptied child is on no ring: the
nested `get_meta` (`nzRun`), `*(P) = 0`, the recursive call on the parent (`nzInner`, with the
inner state `innerSt (stE …)`), and the return through `free_meta` (`nzAfter`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812C (TR)
open Q812L2

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {k : State → State} {g : GroupDesc}
  {h3 : BitVec 8 × BitVec 16} {req off : Nat}

/-- The frame words survive the usage store and `*(P) = 0`. -/
theorem NC.frE (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (h48 : g.sc < 48) (b : Bool)
    (Vu : BitVec 64) :
    let m' := ((nM (s b) ((s false).sp + 0xffffffffffffffe0#64)).write64 (usageA g.sc) Vu).write64
      g.groupAddr 0#64
    m'.read64 ((s false).sp + 0xffffffffffffffe0#64) = (s b).regs.read 29 ∧
      m'.read64 ((s false).sp + 0xffffffffffffffe0#64 + 8#64) = (s b).regs.read 30 ∧
      m'.read64 ((s false).sp + 0xffffffffffffffe0#64 + 0x10#64) = (s b).regs.read 19 ∧
      m'.read64 ((s false).sp + 0xffffffffffffffe0#64 + 0x10#64 + 8#64) = (s b).regs.read 20 := by
  intro m'
  have rU : Q772.RwN (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) (usageA g.sc) 8 :=
    Q812C.rwN_of (c.ctx64 V b (by omega) ((c.mb b).1.1.2.2.2.2.2.2.2.2.2.2.2.2.1 g.sc h48)) 8
      (by simp [leBytes64])
  have W : Q772.Wrote (fun a => (∃ j, j < 8 ∧ a = usageA g.sc + BitVec.ofNat 64 j) ∨ PW g.groupAddr a)
      (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) m' :=
    (Q772.Wrote.w64_q837l Vu (fun j hj => Or.inl ⟨j, hj, rfl⟩) rU).trans_q837l
      (Q772.Wrote.w64_q837l _ (fun j hj => Or.inr ⟨j, hj, rfl⟩)
        ((Q772.Wrote.w64_q837l (A := fun _ => True) Vu (fun _ _ => trivial) rU).rwN ((c.frw V b).rwN (Q812C.rwN_of ((c.mb b).1.2.2.2.1 g V.mem).2.2.2.2.2.2.1 8 (by simp [leBytes64])))))
  have hP : ∀ a, Win (s false).sp 0x20 a →
      m'.read8 a = (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)).read8 a := by
    intro a hw
    refine W.rd a ?_
    rintro (⟨j, hj, rfl⟩ | hp)
    · rw [add_ofNat_add_q837l] at hw; exact c.ctxW V b _ (by omega) hw
    · exact ((c.msepW V).1 a (V.pwReg hp)).2.2.1 ((c.win V).2 false a hw).2.2.2
  have h32 := (c.win V).1
  have R := nM_rd (s b) ((s false).sp + 0xffffffffffffffe0#64)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Q772.read64_congr_q837l hP _ (fun i hi => by
      have := win32_set h32 0 (by omega) i hi; rwa [BitVec.add_zero] at this)]
    exact R.1
  · rw [Q772.read64_congr_q837l hP _ (fun i hi => win32_set h32 8 (by omega) i hi)]
    exact R.2.1
  · rw [Q772.read64_congr_q837l hP _ (fun i hi => win32_set h32 16 (by omega) i hi)]
    exact R.2.2.1
  · rw [Q772.read64_congr_q837l hP _ (fun i hi => by
      have := win32_set h32 24 (by omega) i hi; rwa [← add_ofNat_add_q837l _ 16 8] at this)]
    exact R.2.2.2

/-- Path E from `0x100b624`. -/
theorem nzE (J : JPre k env p s g h3 req off) (h48 : g.sc < 48) (hmp : g.mapPages = 0)
    (V : VD p.st p.gPos p.idx g h3 req off) (hnx : g.nextMeta = 0#64) :
    TZ6 k env p s g (fun b => (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)).write64
      (usageA g.sc) (p.st.usageByClass.getD g.sc 0#64 - BitVec.ofNat 64 (g.lastIdx + 1))) := by
  obtain ⟨c, -, hfull, -, IH⟩ := J
  intro E S w hE hEx hS w0 w19 wh
  obtain ⟨pg, pidx, preq, poff, K⟩ := V.fk h48 hmp hfull
  have hPE := V.pEq K
  have AZN := fun b => c.azE V h48 hnx hfull b
    (p.st.usageByClass.getD g.sc 0#64 - BitVec.ofNat 64 (g.lastIdx + 1)) K
  have h32 := (c.win V).1
  have hl : p.st.usageByClass.length = 48 := by
    have := V.hsi.2.2.1; rw [V.w] at this; exact this
  have eFR : (withUserSlot p.st p.gPos p.idx req off).freeMetaRing = p.st.freeMetaRing := by rw [V.w]
  refine nzRun (M0 := g.metaAddr) (P := g.groupAddr) (M := pg.metaAddr) hS (c.hlt h32) w19
    (fun b => c.p0E V h48 b _) (fun b => (AZN b).1)
    (fun b => by rw [(AZN b).2.2]; exact Q812C.table_read (c.roE V h48 b _) hPE.2.2.1)
    (AZN false).2.1 (fun b => c.rPE V h48 b _) ?_
  intro T hT
  obtain ⟨u, hu⟩ := Q812CF4.bchoose hT
  have hu48 : (p.st.usageByClass.set g.sc
      (p.st.usageByClass.getD g.sc 0#64 - BitVec.ofNat 64 (g.lastIdx + 1))).length = 48 := by
    rw [List.length_set]; exact hl
  obtain ⟨pPos, hpz, hvac⟩ := V.vacE K hnx hu48 (hdOf pg pidx poff)
  rw [eFR] at hvac
  have hZ : (innerSt (stE (nxS V pg pidx 0#32) p.gPos g.metaAddr) p.st.freeMetaRing p.st.nextAllocId
      (p.st.usageByClass.set g.sc (p.st.usageByClass.getD g.sc 0#64 - BitVec.ofNat 64 (g.lastIdx + 1)))
      pg.groupId pidx (hdOf pg pidx poff)).groups[pPos]? =
      some (rqG pg.groupId pidx (.free (some (hdOf pg pidx poff)))
        (rqG pg.groupId pidx (.userAlloc p.st.nextAllocId 0 0) pg)) := by
    show ((stE (nxS V pg pidx 0#32) p.gPos g.metaAddr).groups.map _)[pPos]? = _
    rw [List.getElem?_map, hpz]; rfl
  have u31 : ∀ b, u b 31#5 = (s b).regs.read 31 := fun b =>
    ((hu b).2.2.2.2.2 31#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans (wh b 31#5 (by decide) (by decide))
  have hW := fun b => c.w12 V h48 b (p.st.usageByClass.getD g.sc 0#64 - BitVec.ofNat 64 (g.lastIdx + 1))
    { s b with mem := ((nM (s b) ((s false).sp + 0xffffffffffffffe0#64)).write64 (usageA g.sc)
      (p.st.usageByClass.getD g.sc 0#64 - BitVec.ofNat 64 (g.lastIdx + 1))).write64 g.groupAddr 0#64 } rfl
  have hAT : ∀ b a, (A1 (s false).sp g.sc a ∨ PW g.groupAddr a) →
      MFp p.L p.st p.rs p.fl p.stackLo (s b) a ∧ IsRw (s b).mem a ∧ ¬ FrozenStatic a ∧ ¬ InGot a := by
    intro b a h
    rcases h with h | h
    · exact c.a1A V h48 b h
    · exact c.pwA V b h
  have Z := V.zrE hmp pg pidx 0#32 g.metaAddr p.st.freeMetaRing
    (p.st.usageByClass.set g.sc (p.st.usageByClass.getD g.sc 0#64 - BitVec.ofNat 64 (g.lastIdx + 1)))
    (hdOf pg pidx poff)
  obtain ⟨-, -, -, -, -, -, lm, -⟩ := c.low
  refine nzInner c V h48 IH (E := E) (T := T) (u := u)
    (A := fun _ a => A1 (s false).sp g.sc a ∨ PW g.groupAddr a) (X0 := pg.metaAddr) (pidx := pidx)
    (pPos := pPos) hE hEx (fun b => (hu b).1) (fun b => (hu b).2.1) (fun b => ?_)
    (fun b => (hu b).2.2.2.2.1) u31 hW (fun b a h => (hAT b a h).2) (fun a hs hw => ?_) hZ rfl hPE.2.1
    hvac (fun b => c.anlE V h48 b _ 0#32 _ (T b) (hu b).1.mem)
    (fun b => c.mbE V h48 hmp hnx hfull b _ K 0#32 (T b) (hu b).1.mem (hu b).1.os) ?_
  · rw [(hu b).2.2.1, hbN_mod, Nat.mod_eq_of_lt hPE.2.2.2]
  · refine rd_w64_congr (rd_w64_congr ?_ _ _) _ _
    rw [(c.frw V false).rd a hw, (c.frw V true).rd a hw]
    exact lm a hs
  · refine nzAfter c V hE (fun b => (hu b).1) (fun b => ?_) (fun b => (hu b).2.2.2.1)
      (fun b => (hu b).2.2.2.2.1) (fun b j h21 h29 h30 => ?_) hW hAT Z.rt (fun a h => Z.reg h) Z.phys
      Z.ini Z.nid (fun b => c.frE V h48 b _)
    · rw [(hu b).2.2.2.2.2 19#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)]
      exact w19 b
    · have h30' : j.toNat ≠ 30 := fun e => h30 (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
      rw [(hu b).2.2.2.2.2 j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) h30']
      exact wh b j h21 h29

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_N31
/-!
# q812 `nontrivial_free` (Brief S): path D (`next = m`) before the nested branch, the representation

On path D the memory at `0x100b624` is the entry's with the frame, `mJD` (`active[sc] = 0`,
`m->prev = m->next = 0`) and the usage word written (`AD`). `VD.grpKeepM`: groups other than the
child keep their representation through stores off the regions or into the child's `meta`.
`NC.yD`: the memory represents the caller's state with the usage updated, the child dropped and its
ring emptied.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812L2

section
variable {st : MallocngState} {gPos idx : Nat} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

theorem VD.grpKeepM (V : VD st gPos idx g h3 req off)
    (hfull : 1#32 <<< idx + (g.availMask ||| g.freedMask) = (2#32 <<< g.lastIdx) - 1#32)
    {env : HeapEnv} {rs : List (BitVec 64 × Nat)} (hsep : MSep env (withUserSlot st gPos idx req off) rs)
    {m1 m2 : Memory} (hp : PV m1 m2) {A : BitVec 64 → Prop} (hW : Q772.Wrote A m1 m2)
    (hA : ∀ a, A a → NzW (withUserSlot st gPos idx req off) g.groupAddr a ∨
      ∃ y, y < 40 ∧ a = g.metaAddr + BitVec.ofNat 64 y)
    {x : GroupDesc} (hx : x ∈ st.groups) (hxg : x.groupId ≠ g.groupId) (h : GroupRep m1 x) :
    GroupRep m2 x := by
  have hxW := V.memW hx hxg
  have F := gfacts (si_wf V.hsi x hxW)
  have hxne : x ≠ V.gW := fun e => hxg (by rw [e]; rfl)
  refine groupRep_tr hp F (fun y hy hn => hW.rd _ (fun hA' => ?_)) (fun y hy => hW.rd _ (fun hA' => ?_)) h
  · have hfp : InFp x (x.groupAddr + BitVec.ofNat 64 y) := by
      unfold InFp InRange; rw [toNat_add_ofNat_q837l _ _ (by have := F.bound; omega)]; omega
    have htop := fp_top V.hsi _ x hxW (Nat.lt_succ_self _) hfp
    rcases hA _ hA' with (⟨h1, -⟩ | ⟨j, hj, e⟩) | ⟨y', hy', e⟩
    · exact h1 htop
    · refine nix_apart V.hsi hsep hxW V.wmem hxne (V.nsW hfull) hy hn ?_
      rw [e]; exact (V.pFp hj).1
    · have hm : InMetaArea (withUserSlot st gPos idx req off) (g.metaAddr + BitVec.ofNat 64 y') :=
        metaIn V.hsi V.wmem hy'
      rw [← e] at hm
      exact regApart hsep htop hm
  · rcases hA _ hA' with (⟨-, h2⟩ | ⟨j, hj, e⟩) | ⟨y', hy', e⟩
    · exact h2 (metaIn V.hsi hxW hy)
    · have hm := metaIn V.hsi hxW hy
      rw [e] at hm; exact regApart hsep (V.pFp hj).2 hm
    · have e2 := ms_eq (metaForm V.hsi hxW) (metaForm V.hsi V.wmem) hy hy' e
      exact hxne (nodup_map_inj (si_metas' V.hsi) hxW V.wmem e2)

end

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {g : GroupDesc}
  {h3 : BitVec 8 × BitVec 16} {req off : Nat}

theorem NC.wD (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (h48 : g.sc < 48) (b : Bool)
    (Vu : BitVec 64) :
    Q772.Wrote (AD (s false).sp g.sc g.metaAddr) (s b).mem
      ((mJD (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr g.sc).write64 (usageA g.sc) Vu) ∧
    Q772.RwN (mJD (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr g.sc) (usageA g.sc) 8 ∧
    U64At (mJD (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr g.sc) (activeA g.sc) 0#64 := by
  have WF := c.frw V b
  obtain ⟨hAF, WJ, EF⟩ := c.evD V b WF h48
  have rU : Q772.RwN (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) (usageA g.sc) 8 :=
    Q812C.rwN_of (c.ctx64 V b (by omega) ((c.mb b).1.1.2.2.2.2.2.2.2.2.2.2.2.2.1 g.sc h48)) 8
      (by simp [leBytes64])
  have L := (c.lrwN V b) V.gW V.wmem
  have h0 : Q772.RwN (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr 8 := by
    have := L.1; rwa [BitVec.add_zero] at this
  refine ⟨(WF.mono_q837l (fun a h => Or.inl (Or.inl h))).trans_q837l ((WJ.mono_q837l (fun a h => Or.inr h)).trans_q837l
    (Q772.Wrote.w64_q837l Vu (fun j hj => Or.inl (Or.inr ⟨j, hj, by rw [add_ofNat_add_q837l]⟩)) (WJ.rwN rU))),
    WJ.rwN rU, jd_act0 h48 hAF h0 L.2.1 (c.mni V)⟩

/-- A context byte off `active[g.sc]` and the usage word is not in `AD`. -/
theorem NC.adCtx (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (h48 : g.sc < 48) {o : Nat}
    (ho : o < 0x3a0) (hn1 : o < 0x1d0 + 8 * g.sc ∨ 0x1d0 + 8 * g.sc + 8 ≤ o)
    (hn2 : o < 0x50 + 8 * g.sc ∨ 0x50 + 8 * g.sc + 8 ≤ o) :
    ¬ AD (s false).sp g.sc g.metaAddr (mallocCtxAddr + BitVec.ofNat 64 o) := by
  rintro (h | h)
  · exact c.a1Ctx V h48 ho (by omega) h
  · exact jw_ctx (c.mni V) ho hn2 h48 h

/-- A byte of the caller's regions off the child's `meta` is not in `AD`. -/
theorem NC.adReg (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (h48 : g.sc < 48)
    {a : BitVec 64} (h : InMRegion (withUserSlot p.st p.gPos p.idx req off) p.rs a)
    (hn : ∀ y, y < 16 → a ≠ g.metaAddr + BitVec.ofNat 64 y) :
    ¬ AD (s false).sp g.sc g.metaAddr a := by
  rintro (h' | ⟨j, hj, e⟩ | ⟨y, hy, e⟩)
  · exact c.a1RegW V h48 h h'
  · refine ((c.msepW V).1 a h).2.2.2 ?_
    rw [e]; exact act_img' h48 j hj
  · exact hn y hy e

theorem lock_ne_ctx' {i j : Nat} (hi : i < 4) (hj : j < 0x3a0) :
    mallocLockAddr + BitVec.ofNat 64 i ≠ mallocCtxAddr + BitVec.ofNat 64 j := lock_ne_ctx (by omega) hj

/-- `MRep` before the nested branch on path D. -/
theorem NC.yD (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (h48 : g.sc < 48)
    (hnm : g.nextMeta = g.metaAddr)
    (hfull : 1#32 <<< p.idx + (g.availMask ||| g.freedMask) = (2#32 <<< g.lastIdx) - 1#32)
    (b : Bool) (Vu : BitVec 64) :
    MRep { s b with mem := (mJD (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr g.sc).write64 (usageA g.sc) Vu }
      { p.st with usageByClass := p.st.usageByClass.set g.sc Vu, groups := p.st.groups.eraseIdx p.gPos, activeRings := p.st.activeRings.set g.sc [] } := by
  obtain ⟨W1, rU', hA0⟩ := c.wD V h48 b Vu
  have hp : PV (s b).mem ((mJD (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr g.sc).write64 (usageA g.sc) Vu) :=
    fun a => ⟨W1.perm a, W1.vm a⟩
  have hrep := (c.mb b).1
  have hsi := V.hsi
  have eMA : (withUserSlot p.st p.gPos p.idx req off).metaAreas = p.st.metaAreas := by rw [V.w]
  have eFR : (withUserSlot p.st p.gPos p.idx req off).freeMetaRing = p.st.freeMetaRing := by rw [V.w]
  have hl : p.st.usageByClass.length = 48 := by
    have := V.hsi.2.2.1; rw [V.w] at this; exact this
  obtain ⟨Fms, Mms, MF, Fnd, Fnz⟩ := V.fq
  refine mrep_Y hrep hp (fun o ho hn => W1.rd _ (c.adCtx V h48 ho (by omega) (by omega)))
    (fun i hi => W1.rd _ ?_) (fun i hi => W1.rd _ ?_) (fun ma hma y hy => W1.rd _ ?_)
    (fun f hf y hy => W1.rd _ ?_) (fun sc hsc => ?_) (fun sc hsc => ?_) (fun z hz => ?_) rfl rfl
  · rintro ((hw | ⟨j, hj, e⟩) | ⟨j, hj, e⟩ | ⟨y, hy, e⟩)
    · exact ((c.win V).2 false _ hw).2.2.1 (lock_img hi)
    · exact lock_ne_ctx' hi (by omega) e
    · rw [activeA, ctx_off] at e; exact lock_ne_ctx' hi (by omega) e
    · exact c.mni V y (by omega) (by rw [← e]; exact lock_img hi)
  · rintro ((hw | ⟨j, hj, e⟩) | ⟨j, hj, e⟩ | ⟨y, hy, e⟩)
    · exact ((c.win V).2 false _ hw).2.2.1 (repl_img hi)
    · exact repl_ne_ctx hi (by omega) e
    · rw [activeA, ctx_off] at e; exact repl_ne_ctx hi (by omega) e
    · exact c.mni V y (by omega) (by rw [← e]; exact repl_img hi)
  · rw [← eMA] at hma
    have hc' := si_metaAreas hsi ma hma
    unfold PURE_USER_VA_LIMIT at hc'
    exact c.adReg V h48 (Or.inr (Or.inl (inMeta_of hsi hma (by omega))))
      (fun y' hy' => ms_hdr Mms hc'.2.1 hc'.2.2.2.1 hy (by omega))
  · rw [← eFR] at hf
    obtain ⟨-, ma, hma, k, hk, hfe⟩ := si_freeMeta hsi f hf
    have hc := si_metaAreas hsi ma hma
    unfold META_AREA_NSLOTS at hc
    refine c.adReg V h48 (by rw [hfe, add_ofNat_add_q837l]; exact Or.inr (Or.inl (inMeta_of hsi hma (by omega))))
      (fun y' hy' e => MF ?_)
    rw [← ms_eq (Fms f hf) Mms (by omega) (by omega) e]; exact hf
  · by_cases e : sc = g.sc
    · subst e
      have ez : activeHeadMeta { p.st with usageByClass := p.st.usageByClass.set g.sc Vu, groups := p.st.groups.eraseIdx p.gPos, activeRings := p.st.activeRings.set g.sc [] } g.sc = 0#64 := by
        have := V.ahmD0 (M := g.metaAddr) (u := p.st.usageByClass.set g.sc Vu) (q := p.st.seq)
          (us := p.st.unmapSeq) g.sc
        rw [V.postDEq] at this
        exact this
      rw [ez]
      have := bytesAt_wr (Q772.Wrote.w64_q837l (A := fun a => ∃ j, j < 8 ∧ a = usageA g.sc + BitVec.ofNat 64 j)
        Vu (fun j hj => ⟨j, hj, rfl⟩) rU') (fun i hi => by
          rintro ⟨j, hj, e⟩
          have hi8 : i < 8 := by simpa [leBytes64] using hi
          rw [activeA, ctx_off, usageA, ctx_off] at e
          have := ctx_inj (by omega) (by omega) e
          omega) hA0
      exact this
    · have e2 : activeHeadMeta { p.st with usageByClass := p.st.usageByClass.set g.sc Vu, groups := p.st.groups.eraseIdx p.gPos, activeRings := p.st.activeRings.set g.sc [] } sc = activeHeadMeta p.st sc := by
        have := V.ahmD (M := g.metaAddr) (u := p.st.usageByClass.set g.sc Vu) (q := p.st.seq)
          (us := p.st.unmapSeq) h48 hnm e
        rw [V.postDEq] at this
        exact this
      rw [e2]
      exact bytesAt_wr W1 (fun i hi => by
        have hi8 : i < 8 := by simpa [leBytes64] using hi
        rw [add_ofNat_add_q837l]
        exact c.adCtx V h48 (by omega) (by omega) (by omega)) (c.actS b hsc)
  · by_cases e : sc = g.sc
    · subst e
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega)]
      exact u64At_w64' rU'
    · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e), ← List.getD_eq_getElem?_getD]
      exact bytesAt_wr W1 (fun i hi => by
        have hi8 : i < 8 := by simpa [leBytes64] using hi
        rw [add_ofNat_add_q837l]; exact c.adCtx V h48 (by omega) (by omega) (by omega))
        (hrep.1.2.2.2.2.2.2.2.2.2.2.2.2.1 sc hsc)
  · have hzS : z ∈ p.st.groups := (List.eraseIdx_sublist _ _).subset hz
    have hzne : z ≠ g := ((mem_erase_iff' GroupDesc.groupId V.hg V.ids).1 hz).1
    have hid : z.groupId ≠ g.groupId := fun e => hzne (V.eq hzS e)
    refine V.grpKeepM hfull (c.msepW V) hp W1 (fun a ha => ?_) hzS hid (hrep.2.2.2.1 z hzS)
    rcases ha with h | ⟨j, hj, e⟩ | ⟨y, hy, e⟩
    · exact Or.inl (Or.inl ⟨fun ht => c.a1RegW V h48 (Or.inl ht) h,
        fun hm => c.a1RegW V h48 (Or.inr (Or.inl hm)) h⟩)
    · have hi : InImage a := by rw [e]; exact act_img' h48 j hj
      exact Or.inl (Or.inl ⟨fun ht => ((c.msepW V).1 a (Or.inl ht)).2.2.2 hi,
        fun hm => ((c.msepW V).1 a (Or.inr (Or.inl hm))).2.2.2 hi⟩)
    · exact Or.inr ⟨y, by omega, e⟩

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_N32
/-!
# q812 `nontrivial_free` (Brief S): path D at the nested call

`NC.zi2`: from `MRep` of `{p.st with usage := u, groups := eraseIdx gPos, activeRings := R}` at
`m0`, `*(g.groupAddr) = 0` gives `MRep` of the state with the parent's slot freed. `VD.ziEqD`,
`NC.ziD`, `NC.w12D`, `NC.mbD`, `NC.anlD`: the inner precondition's state clauses on path D.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812L2

section
variable {st : MallocngState} {gPos idx : Nat} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

theorem VD.ziEqD (V : VD st gPos idx g h3 req off) (pg : GroupDesc) (pidx : Nat)
    (f : BitVec 32) (M : BitVec 64) (sc : Nat) (u : List (BitVec 64)) (hd : BitVec 8 × BitVec 16) :
    innerSt (stD (nxS V pg pidx f) gPos M sc) st.freeMetaRing st.nextAllocId u pg.groupId pidx hd =
      { st with usageByClass := u, groups := (st.groups.eraseIdx gPos).map (rqG pg.groupId pidx (.free (some hd))), activeRings := st.activeRings.set sc [] } := by
  rw [← V.ziD pg pidx f M sc st.freeMetaRing u hd]
  simp only [innerSt, stD, stE, fkS, nxS]
  rw [V.w]

end

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {g : GroupDesc}
  {h3 : BitVec 8 × BitVec 16} {req off : Nat}

theorem NC.zi2 (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off)
    (hfull : 1#32 <<< p.idx + (g.availMask ||| g.freedMask) = (2#32 <<< g.lastIdx) - 1#32)
    (b : Bool) {m0 : Memory} {u : List (BitVec 64)} {R : List (List Nat)}
    (Y : MRep { s b with mem := m0 } { p.st with usageByClass := u, groups := p.st.groups.eraseIdx p.gPos, activeRings := R })
    (rP : Q772.RwN m0 g.groupAddr 8) {pg : GroupDesc} {pidx preq poff : Nat}
    (K : FK (withUserSlot p.st p.gPos p.idx req off) V.gW pg pidx preq poff)
    (t : State) (hm : t.mem = m0.write64 g.groupAddr 0#64) (ho : t.os = (s b).os) :
    MRep t { p.st with usageByClass := u, groups := (p.st.groups.eraseIdx p.gPos).map (rqG pg.groupId pidx (.free (some (hdOf pg pidx poff)))), activeRings := R } := by
  have hpgS : pg ∈ p.st.groups := V.pgSt K
  have W2 : Q772.Wrote (PW g.groupAddr) m0 t.mem := by
    rw [hm]; exact Q772.Wrote.w64_q837l _ (fun j hj => ⟨j, hj, rfl⟩) rP
  have hp : PV m0 t.mem := fun a => ⟨W2.perm a, W2.vm a⟩
  have nI : ∀ a, InImage a → ¬ PW g.groupAddr a := fun a hi hw => c.pwImg V hw hi
  have hY := Y.1
  have R := mrep_Y (s2 := t) Y hp
    (fun o ho' hn => W2.rd _ (nI _ (heapStatic_image (ctx_hs o ho'))))
    (fun i hi => W2.rd _ (nI _ (lock_img hi)))
    (fun i hi => W2.rd _ (nI _ (repl_img hi)))
    (fun ma hma y hy => W2.rd _ (fun hw => c.pwMeta V hw (by
      have eMA : (withUserSlot p.st p.gPos p.idx req off).metaAreas = p.st.metaAreas := by rw [V.w]
      have hma' : ma ∈ (withUserSlot p.st p.gPos p.idx req off).metaAreas := by rw [eMA]; exact hma
      exact inMeta_of V.hsi hma' (by omega))))
    (fun fm hf y hy => W2.rd _ (fun hw => c.pwMeta V hw (by
      have eFR : (withUserSlot p.st p.gPos p.idx req off).freeMetaRing = p.st.freeMetaRing := by rw [V.w]
      have hf' : fm ∈ (withUserSlot p.st p.gPos p.idx req off).freeMetaRing := by rw [eFR]; exact hf
      obtain ⟨-, ma, hma, k, hk, hfe⟩ := si_freeMeta V.hsi fm hf'
      have hc := si_metaAreas V.hsi ma hma
      unfold META_AREA_NSLOTS at hc
      rw [hfe, add_ofNat_add_q837l]
      exact inMeta_of V.hsi hma (by omega))))
    (u := u)
    (G := (p.st.groups.eraseIdx p.gPos).map (rqG pg.groupId pidx (.free (some (hdOf pg pidx poff)))))
    (R := R)
    (fun sc hsc => by
      have e : activeHeadMeta { p.st with usageByClass := u, groups := (p.st.groups.eraseIdx p.gPos).map (rqG pg.groupId pidx (.free (some (hdOf pg pidx poff)))), activeRings := R } sc =
          activeHeadMeta { p.st with usageByClass := u, groups := p.st.groups.eraseIdx p.gPos, activeRings := R } sc := by
        rw [ahm_eq, ahm_eq]
        congr 1
        exact Option.map_congr (fun i _ => find_rq { p.st with usageByClass := u, groups := p.st.groups.eraseIdx p.gPos, activeRings := R } pg.groupId pidx _ i)
      rw [e]
      exact bytesAt_wr W2 (fun i hi => by
        have hi8 : i < 8 := by simpa [leBytes64] using hi
        rw [add_ofNat_add_q837l]; exact nI _ (heapStatic_image (ctx_hs _ (by omega))))
        (hY.2.2.2.2.2.2.2.2.2.2.2.1 sc hsc))
    (fun sc hsc => bytesAt_wr W2 (fun i hi => by
        have hi8 : i < 8 := by simpa [leBytes64] using hi
        rw [add_ofNat_add_q837l]; exact nI _ (heapStatic_image (ctx_hs _ (by omega))))
        (hY.2.2.2.2.2.2.2.2.2.2.2.2.1 sc hsc))
    (V.grpZi' hfull (c.msepW V) hp W2 (fun x hx => Y.2.2.2.1 x hx) hpgS K.hpi K.hpsl)
    (by rw [ho]) (by rw [ho])
  exact R

theorem NC.ziD (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (h48 : g.sc < 48)
    (hnm : g.nextMeta = g.metaAddr)
    (hfull : 1#32 <<< p.idx + (g.availMask ||| g.freedMask) = (2#32 <<< g.lastIdx) - 1#32)
    (b : Bool) (Vu : BitVec 64) {pg : GroupDesc} {pidx preq poff : Nat}
    (K : FK (withUserSlot p.st p.gPos p.idx req off) V.gW pg pidx preq poff) (f : BitVec 32)
    (t : State)
    (hm : t.mem = ((mJD (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr g.sc).write64
      (usageA g.sc) Vu).write64 g.groupAddr 0#64)
    (ho : t.os = (s b).os) :
    MRep t (innerSt (stD (nxS V pg pidx f) p.gPos g.metaAddr g.sc) p.st.freeMetaRing p.st.nextAllocId
      (p.st.usageByClass.set g.sc Vu) pg.groupId pidx (hdOf pg pidx poff)) := by
  rw [V.ziEqD]
  exact c.zi2 V hfull b (c.yD V h48 hnm hfull b Vu)
    ((c.wD V h48 b Vu).1.rwN (Q812C.rwN_of ((c.mb b).1.2.2.2.1 g V.mem).2.2.2.2.2.2.1 8 (by simp [leBytes64])))
    K t hm ho

theorem NC.w12D (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (h48 : g.sc < 48) (b : Bool)
    (Vu : BitVec 64) (t : State)
    (hm : t.mem = ((mJD (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr g.sc).write64
      (usageA g.sc) Vu).write64 g.groupAddr 0#64) :
    Q772.Wrote (fun a => AD (s false).sp g.sc g.metaAddr a ∨ PW g.groupAddr a) (s b).mem t.mem := by
  have W1 := (c.wD V h48 b Vu).1
  have rP := W1.rwN (Q812C.rwN_of ((c.mb b).1.2.2.2.1 g V.mem).2.2.2.2.2.2.1 8 (by simp [leBytes64]))
  rw [hm]
  exact (W1.mono_q837l (fun a h => Or.inl h)).trans_q837l (Q772.Wrote.w64_q837l _ (fun j hj => Or.inr ⟨j, hj, rfl⟩) rP)

theorem NC.mbD (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (h48 : g.sc < 48)
    (hmp : g.mapPages = 0) (hnm : g.nextMeta = g.metaAddr)
    (hfull : 1#32 <<< p.idx + (g.availMask ||| g.freedMask) = (2#32 <<< g.lastIdx) - 1#32)
    (b : Bool) (Vu : BitVec 64) {pg : GroupDesc} {pidx preq poff : Nat}
    (K : FK (withUserSlot p.st p.gPos p.idx req off) V.gW pg pidx preq poff) (f : BitVec 32)
    (t : State)
    (hm : t.mem = ((mJD (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr g.sc).write64
      (usageA g.sc) Vu).write64 g.groupAddr 0#64)
    (ho : t.os = (s b).os) :
    MBody env p.L (innerSt (stD (nxS V pg pidx f) p.gPos g.metaAddr g.sc) p.st.freeMetaRing p.st.nextAllocId
      (p.st.usageByClass.set g.sc Vu) pg.groupId pidx (hdOf pg pidx poff)) p.rs (p.fl ++ [g.metaAddr]) t := by
  have hrep := c.ziD V h48 hnm hfull b Vu K f t hm ho
  have Z := V.zrD hmp pg pidx f g.metaAddr g.sc p.st.freeMetaRing (p.st.usageByClass.set g.sc Vu)
    (hdOf pg pidx poff)
  have e := V.ziEqD pg pidx f g.metaAddr g.sc (p.st.usageByClass.set g.sc Vu) (hdOf pg pidx poff)
  rw [e] at hrep Z ⊢
  have W := c.w12D V h48 b Vu t hm
  refine V.mbodyZi Z (φ := rqG pg.groupId pidx (.free (some (hdOf pg pidx poff)))) (fun _ => rfl) rfl
    rfl rfl rfl rfl ?_ (c.mb b) hrep (fun a => ⟨W.perm a, W.vm a⟩) (fun a hi hn => W.rd _ ?_)
  · exact V.blocksZi hfull (Zi := { p.st with usageByClass := p.st.usageByClass.set g.sc Vu, groups := (p.st.groups.eraseIdx p.gPos).map (rqG pg.groupId pidx (.free (some (hdOf pg pidx poff)))), activeRings := p.st.activeRings.set g.sc [] }) rfl (V.ubE K _)
  · rintro (((hw | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩ | ⟨y, hy, rfl⟩) | hp)
    · exact ((c.win V).2 false _ hw).2.2.1 hi
    · exact hn (ctx_hs _ (by omega))
    · rw [activeA, ctx_off] at hn; exact hn (ctx_hs _ (by omega))
    · exact c.mni V y (by omega) hi
    · exact c.pwImg V hp hi

theorem NC.anlD (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (h48 : g.sc < 48)
    (b : Bool) (Vu : BitVec 64) {pg : GroupDesc} {pidx : Nat} (f : BitVec 32) (hd : BitVec 8 × BitVec 16)
    (t : State)
    (hm : t.mem = ((mJD (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr g.sc).write64
      (usageA g.sc) Vu).write64 g.groupAddr 0#64) :
    AvailNotLazy t (innerSt (stD (nxS V pg pidx f) p.gPos g.metaAddr g.sc) p.st.freeMetaRing p.st.nextAllocId
      (p.st.usageByClass.set g.sc Vu) pg.groupId pidx hd) := by
  have W := c.w12D V h48 b Vu t hm
  rw [V.ziEqD]
  exact Q812CI.anl_vm (fun a => W.vm a) rfl rfl (c.anl b)

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_N33
/-!
# q812 `nontrivial_free` (Brief S): path D (`next = m`) from `0x100b624`

`NC.azG`: the nested `get_meta`'s inputs from `MRep` of the caller's state less the child (any
usage and rings). Path D's written bytes (`NC.adA`), `meta->mem` (`NC.p0D`), read-only data
(`NC.roD`), `*(P)` writable (`NC.rPD`), the frame words (`NC.frD`), and **`nzD`**.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812C (TR AZ)
open Q812L2

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {k : State → State} {g : GroupDesc}
  {h3 : BitVec 8 × BitVec 16} {req off : Nat}

theorem NC.rPD' (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (h48 : g.sc < 48) (b : Bool) :
    Q772.RwN (mJD (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr g.sc) g.groupAddr 8 :=
  (c.evD V b (c.frw V b) h48).2.1.rwN ((c.frw V b).rwN
    (Q812C.rwN_of ((c.mb b).1.2.2.2.1 g V.mem).2.2.2.2.2.2.1 8 (by simp [leBytes64])))

theorem NC.azG (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool) {m0 : Memory}
    {u : List (BitVec 64)} {R : List (List Nat)}
    (Y : MRep { s b with mem := m0 } { p.st with usageByClass := u, groups := p.st.groups.eraseIdx p.gPos, activeRings := R })
    {pg : GroupDesc} {pidx preq poff : Nat}
    (K : FK (withUserSlot p.st p.gPos p.idx req off) V.gW pg pidx preq poff) :
    AZ m0 g.groupAddr
      pg.metaAddr (pkF pg) (withUserSlot p.st p.gPos p.idx req off).secret (hbN pidx)
      (BitVec.ofNat 16 (pidx * (pg.stride / 16) + poff))
      ((pkF pg).extractLsb' 8 8 ++ (pkF pg).extractLsb' 0 8) ((pkF pg).extractLsb' 0 8)
      pg.availMask pg.freedMask (BitVec.ofNat 16 (sizeClassUnits pg.sc)) ∧
    NN g.groupAddr (hbN pidx) (BitVec.ofNat 16 (pidx * (pg.stride / 16) + poff))
      ((pkF pg).extractLsb' 8 8 ++ (pkF pg).extractLsb' 0 8) ((pkF pg).extractLsb' 0 8)
      pg.availMask pg.freedMask (pkF pg) (BitVec.ofNat 16 (sizeClassUnits pg.sc)) ∧
    ((pkF pg).extractLsb' 8 8 ++ (pkF pg).extractLsb' 0 8).toNat / 64 % 64 = pg.sc := by
  have eMA : (withUserSlot p.st p.gPos p.idx req off).metaAreas = p.st.metaAreas := by rw [V.w]
  have eSec : (withUserSlot p.st p.gPos p.idx req off).secret = p.st.secret := by rw [V.w]
  have hpgE : pg ∈ p.st.groups.eraseIdx p.gPos :=
    (mem_erase_iff' GroupDesc.groupId V.hg V.ids).2
      ⟨fun e => V.pgNe K (by rw [e]), V.pgSt K⟩
  have A := azN_of (m := m0)
    V.hsi K.hpg (Y.2.2.2.1 pg hpgE)
    (fun ma hma => by rw [eSec]; exact Y.2.1 ma (by rw [← eMA]; exact hma))
    (by rw [eSec]; exact Y.1.1) K.hpi K.hpsl
  have N := nnN_of V.hsi K.hpg K.hpi K.hpsl A.2.1 A.2.2
  have hP := (V.pEq K).1
  rw [hP] at A N
  refine ⟨A.1, N, ?_⟩
  rw [Q812C.f16_toNat, A.2.2]
  have := (V.pEq K).2.2.1
  omega


theorem NC.adA (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (h48 : g.sc < 48) (b : Bool)
    {a : BitVec 64} (h : AD (s false).sp g.sc g.metaAddr a) :
    MFp p.L p.st p.rs p.fl p.stackLo (s b) a ∧ IsRw (s b).mem a ∧ ¬ FrozenStatic a ∧ ¬ InGot a := by
  rcases h with h | h
  · exact c.a1A V h48 b h
  · rcases jw_sub (X := withUserSlot p.st p.gPos p.idx req off) h48 h with h' | h'
    · exact c.ewA V b h'
    · exact c.lwA V b (Or.inr h')

theorem NC.p0D (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (h48 : g.sc < 48)
    (b : Bool) (Vu : BitVec 64) :
    ((mJD (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr g.sc).write64 (usageA g.sc) Vu).read64
      (g.metaAddr + 0x10#64) = g.groupAddr ∧
    ((mJD (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr g.sc).write64 (usageA g.sc) Vu).canRead
      (g.metaAddr + 0x10#64) 8 = true := by
  have h := (c.jdWords V h48 b).2.2.1
  have rU := (c.wD V h48 b Vu).2.1
  refine Q812C.u64_read (bytesAt_wr (Q772.Wrote.w64_q837l (A := fun a => ∃ j, j < 8 ∧ a = usageA g.sc + BitVec.ofNat 64 j)
    Vu (fun j hj => ⟨j, hj, rfl⟩) rU) (fun i hi => ?_) h)
  rintro ⟨j, hj, e⟩
  have hi8 : i < 8 := by simpa [leBytes64] using hi
  refine c.mni V (16 + i) (by omega) ?_
  rw [← add_ofNat_add_q837l, show BitVec.ofNat 64 16 = (16#64 : BitVec 64) from rfl, e, usageA, ctx_off]
  exact heapStatic_image (ctx_hs _ (by omega))

theorem NC.roD (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (h48 : g.sc < 48)
    (b : Bool) (Vu : BitVec 64) :
    Q812C.RoData ((mJD (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr g.sc).write64 (usageA g.sc) Vu) :=
  Q812C.roData_of_loaded (s := { s b with mem :=
      (mJD (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr g.sc).write64 (usageA g.sc) Vu })
    (imageLoaded_ofG (c.ld b) (c.wD V h48 b Vu).1 (fun x hx =>
      ⟨(c.adA V h48 b hx).2.1, (c.adA V h48 b hx).2.2.2⟩))

theorem NC.rPD (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (h48 : g.sc < 48)
    (b : Bool) (Vu : BitVec 64) :
    Q772.RwN ((mJD (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr g.sc).write64 (usageA g.sc) Vu)
      g.groupAddr 8 :=
  (c.wD V h48 b Vu).1.rwN (Q812C.rwN_of ((c.mb b).1.2.2.2.1 g V.mem).2.2.2.2.2.2.1 8 (by simp [leBytes64]))

/-- The frame words survive `mJD`, the usage store and `*(P) = 0`. -/
theorem NC.frD (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (h48 : g.sc < 48) (b : Bool)
    (Vu : BitVec 64) :
    let m' := ((mJD (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr g.sc).write64 (usageA g.sc) Vu).write64
      g.groupAddr 0#64
    m'.read64 ((s false).sp + 0xffffffffffffffe0#64) = (s b).regs.read 29 ∧
      m'.read64 ((s false).sp + 0xffffffffffffffe0#64 + 8#64) = (s b).regs.read 30 ∧
      m'.read64 ((s false).sp + 0xffffffffffffffe0#64 + 0x10#64) = (s b).regs.read 19 ∧
      m'.read64 ((s false).sp + 0xffffffffffffffe0#64 + 0x10#64 + 8#64) = (s b).regs.read 20 := by
  intro m'
  have WF := c.frw V b
  obtain ⟨hAF, WJ, EF⟩ := c.evD V b WF h48
  have rU := (c.wD V h48 b Vu).2.1
  have W : Q772.Wrote (fun a => JW g.sc g.metaAddr a ∨ (∃ j, j < 8 ∧ a = usageA g.sc + BitVec.ofNat 64 j) ∨
      PW g.groupAddr a) (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) m' :=
    (WJ.mono_q837l (fun a h => Or.inl h)).trans_q837l ((Q772.Wrote.w64_q837l Vu (fun j hj => Or.inr (Or.inl ⟨j, hj, rfl⟩)) rU).trans_q837l
      (Q772.Wrote.w64_q837l _ (fun j hj => Or.inr (Or.inr ⟨j, hj, rfl⟩))
        ((Q772.Wrote.w64_q837l (A := fun _ => True) Vu (fun _ _ => trivial) rU).rwN (c.rPD' V h48 b))))
  have hP : ∀ a, Win (s false).sp 0x20 a →
      m'.read8 a = (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)).read8 a := by
    intro a hw
    refine W.rd a ?_
    rintro (hj | ⟨j, hj, rfl⟩ | hp)
    · rcases hj with ⟨j, hj, e⟩ | ⟨y, hy, e⟩
      · exact c.winNot V b hw (Or.inr ⟨8 * g.sc + j, by omega, by rw [e, activeA, ctx_off, Nat.add_assoc]⟩)
      · exact c.winNot V b hw (Or.inl ⟨V.gW, V.wmem, y, Or.inl hy, e⟩)
    · rw [add_ofNat_add_q837l] at hw; exact c.ctxW V b _ (by omega) hw
    · exact ((c.msepW V).1 a (V.pwReg hp)).2.2.1 ((c.win V).2 false a hw).2.2.2
  have h32 := (c.win V).1
  have R := nM_rd (s b) ((s false).sp + 0xffffffffffffffe0#64)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Q772.read64_congr_q837l hP _ (fun i hi => by
      have := win32_set h32 0 (by omega) i hi; rwa [BitVec.add_zero] at this)]
    exact R.1
  · rw [Q772.read64_congr_q837l hP _ (fun i hi => win32_set h32 8 (by omega) i hi)]
    exact R.2.1
  · rw [Q772.read64_congr_q837l hP _ (fun i hi => win32_set h32 16 (by omega) i hi)]
    exact R.2.2.1
  · rw [Q772.read64_congr_q837l hP _ (fun i hi => by
      have := win32_set h32 24 (by omega) i hi; rwa [← add_ofNat_add_q837l _ 16 8] at this)]
    exact R.2.2.2

/-- Path D from `0x100b624`. -/
theorem nzD (J : JPre k env p s g h3 req off) (h48 : g.sc < 48) (hmp : g.mapPages = 0)
    (V : VD p.st p.gPos p.idx g h3 req off) (hnm : g.nextMeta = g.metaAddr) :
    TZ6 k env p s g (fun b => (mJD (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr g.sc).write64
      (usageA g.sc) (p.st.usageByClass.getD g.sc 0#64 - BitVec.ofNat 64 (g.lastIdx + 1))) := by
  obtain ⟨c, -, hfull, -, IH⟩ := J
  intro E S w hE hEx hS w0 w19 wh
  obtain ⟨pg, pidx, preq, poff, K⟩ := V.fk h48 hmp hfull
  have hPE := V.pEq K
  have AZN := fun b => c.azG V b (c.yD V h48 hnm hfull b
    (p.st.usageByClass.getD g.sc 0#64 - BitVec.ofNat 64 (g.lastIdx + 1))) K
  have h32 := (c.win V).1
  have hl : p.st.usageByClass.length = 48 := by
    have := V.hsi.2.2.1; rw [V.w] at this; exact this
  have eFR : (withUserSlot p.st p.gPos p.idx req off).freeMetaRing = p.st.freeMetaRing := by rw [V.w]
  refine nzRun (M0 := g.metaAddr) (P := g.groupAddr) (M := pg.metaAddr) hS (c.hlt h32) w19
    (fun b => c.p0D V h48 b _) (fun b => (AZN b).1)
    (fun b => by rw [(AZN b).2.2]; exact Q812C.table_read (c.roD V h48 b _) hPE.2.2.1)
    (AZN false).2.1 (fun b => c.rPD V h48 b _) ?_
  intro T hT
  obtain ⟨u, hu⟩ := Q812CF4.bchoose hT
  have hu48 : (p.st.usageByClass.set g.sc
      (p.st.usageByClass.getD g.sc 0#64 - BitVec.ofNat 64 (g.lastIdx + 1))).length = 48 := by
    rw [List.length_set]; exact hl
  obtain ⟨pPos, hpz, hvac⟩ := V.vacD K hnm hu48 (hdOf pg pidx poff)
  rw [eFR] at hvac
  have hZ : (innerSt (stD (nxS V pg pidx 2#32) p.gPos g.metaAddr g.sc) p.st.freeMetaRing p.st.nextAllocId
      (p.st.usageByClass.set g.sc (p.st.usageByClass.getD g.sc 0#64 - BitVec.ofNat 64 (g.lastIdx + 1)))
      pg.groupId pidx (hdOf pg pidx poff)).groups[pPos]? =
      some (rqG pg.groupId pidx (.free (some (hdOf pg pidx poff)))
        (rqG pg.groupId pidx (.userAlloc p.st.nextAllocId 0 0) pg)) := by
    show ((stD (nxS V pg pidx 2#32) p.gPos g.metaAddr g.sc).groups.map _)[pPos]? = _
    rw [List.getElem?_map, hpz]; rfl
  have u31 : ∀ b, u b 31#5 = (s b).regs.read 31 := fun b =>
    ((hu b).2.2.2.2.2 31#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans (wh b 31#5 (by decide) (by decide))
  have hW := fun b => c.w12D V h48 b (p.st.usageByClass.getD g.sc 0#64 - BitVec.ofNat 64 (g.lastIdx + 1))
    { s b with mem := ((mJD (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr g.sc).write64 (usageA g.sc)
      (p.st.usageByClass.getD g.sc 0#64 - BitVec.ofNat 64 (g.lastIdx + 1))).write64 g.groupAddr 0#64 } rfl
  have hAT : ∀ b a, (AD (s false).sp g.sc g.metaAddr a ∨ PW g.groupAddr a) →
      MFp p.L p.st p.rs p.fl p.stackLo (s b) a ∧ IsRw (s b).mem a ∧ ¬ FrozenStatic a ∧ ¬ InGot a := by
    intro b a h
    rcases h with h | h
    · exact c.adA V h48 b h
    · exact c.pwA V b h
  have Z := V.zrD hmp pg pidx 2#32 g.metaAddr g.sc p.st.freeMetaRing
    (p.st.usageByClass.set g.sc (p.st.usageByClass.getD g.sc 0#64 - BitVec.ofNat 64 (g.lastIdx + 1)))
    (hdOf pg pidx poff)
  obtain ⟨-, -, -, -, -, -, lm, -⟩ := c.low
  refine nzInner c V h48 IH (E := E) (T := T) (u := u)
    (A := fun _ a => AD (s false).sp g.sc g.metaAddr a ∨ PW g.groupAddr a) (X0 := pg.metaAddr) (pidx := pidx)
    (pPos := pPos) hE hEx (fun b => (hu b).1) (fun b => (hu b).2.1) (fun b => ?_)
    (fun b => (hu b).2.2.2.2.1) u31 hW (fun b a h => (hAT b a h).2) (fun a hs hw => ?_) hZ rfl hPE.2.1
    hvac (fun b => c.anlD V h48 b _ 2#32 _ (T b) (hu b).1.mem)
    (fun b => c.mbD V h48 hmp hnm hfull b _ K 2#32 (T b) (hu b).1.mem (hu b).1.os) ?_
  · rw [(hu b).2.2.1, hbN_mod, Nat.mod_eq_of_lt hPE.2.2.2]
  · refine rd_w64_congr (rd_w64_congr (mJD_congr ?_ _ _) _ _) _ _
    rw [(c.frw V false).rd a hw, (c.frw V true).rd a hw]
    exact lm a hs
  · refine nzAfter c V hE (fun b => (hu b).1) (fun b => ?_) (fun b => (hu b).2.2.2.1)
      (fun b => (hu b).2.2.2.2.1) (fun b j h21 h29 h30 => ?_) hW hAT Z.rt (fun a h => Z.reg h) Z.phys
      Z.ini Z.nid (fun b => c.frD V h48 b _)
    · rw [(hu b).2.2.2.2.2 19#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)]
      exact w19 b
    · have h30' : j.toNat ≠ 30 := fun e => h30 (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
      rw [(hu b).2.2.2.2.2 j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) h30']
      exact wh b j h21 h29


end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_N34
/-!
# q812 `nontrivial_free` (Brief S): path C (`next ∉ {0, m}`), preliminaries

`VD.gfG`: the child's geometry facts. `NC.mrepN`: the frame stores keep `MRep` of the caller's
state. `CI.pvSc`, `CI.nSc`: the ring neighbours have the child's class, so `fixC` leaves the parent
alone (`VD.pgFix`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812L2

section
variable {X : MallocngState} {i : Nat} {y : GroupDesc} {ri : Nat}

theorem CI.pvSc (C : CI X i y ri) : ∃ x ∈ X.groups, x.metaAddr = cPv X y ri ∧ x.sc = y.sc := by
  have hn := C.h2
  have hri := C.hri
  have hA0 : 0 < (cA X y).length := by rw [C.A_len]; omega
  have hp : (ri + (cR X y).length - 1) % (cR X y).length < (cR X y).length := Nat.mod_lt _ (by omega)
  obtain ⟨x, hx, e1, hsc⟩ := C.grp (List.getElem_mem hp)
  have eP : cPv X y ri = (cA X y)[(ri + (cR X y).length - 1) % (cR X y).length]'(by rw [C.A_len]; exact hp) := by
    show ringPrev (cA X y) ri = _
    rw [ringPrev_get hA0]; simp only [C.A_len]
  rw [eP]
  exact ⟨x, hx, (C.A_get hp hx e1).symm, hsc⟩

theorem CI.nSc (C : CI X i y ri) : ∃ x ∈ X.groups, x.metaAddr = cN X y ri ∧ x.sc = y.sc := by
  have hn := C.h2
  have hri := C.hri
  have hA0 : 0 < (cA X y).length := by rw [C.A_len]; omega
  have hp : (ri + 1) % (cR X y).length < (cR X y).length := Nat.mod_lt _ (by omega)
  obtain ⟨x, hx, e1, hsc⟩ := C.grp (List.getElem_mem hp)
  have eN : cN X y ri = (cA X y)[(ri + 1) % (cR X y).length]'(by rw [C.A_len]; exact hp) := by
    show ringNext (cA X y) ri = _
    rw [ringNext_get hA0]; simp only [C.A_len]
  rw [eN]
  exact ⟨x, hx, (C.A_get hp hx e1).symm, hsc⟩

end

theorem fixC_id' {Pv N : BitVec 64} {hd : Bool} {x : GroupDesc} (h1 : x.metaAddr ≠ Pv)
    (h2 : x.metaAddr ≠ N) : fixC Pv N hd x = x := by
  unfold fixC
  simp [h1, h2]

section
variable {st : MallocngState} {gPos idx : Nat} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

/-- The child's geometry. -/
theorem VD.gfG (V : VD st gPos idx g h3 req off) : GFacts g := by
  have F := gfacts (si_wf V.hsi _ V.wmem)
  refine ⟨F.stride, by have := F.len; simpa [gw] using this, F.fp, F.top, F.bound,
    fun k hk o r h => ?_⟩
  by_cases e : k = idx
  · subst e
    rw [V.sget] at h
    simp [slotInt] at h
  · have hk' : k < V.gW.slots.length := by simpa [gw] using hk
    have := F.slot k hk' o r (by simpa [gw, List.getElem_set_ne (Ne.symm e)] using h)
    exact this

/-- A group other than the ring's members is left alone by `fixC`. -/
theorem VD.fixOff (V : VD st gPos idx g h3 req off) {ri : Nat}
    (C : CI (withUserSlot st gPos idx req off) gPos V.gW ri) {x : GroupDesc}
    (hx : x ∈ (withUserSlot st gPos idx req off).groups) (hsc : x.sc ≠ g.sc) (hd : Bool) :
    fixC (cPv (withUserSlot st gPos idx req off) V.gW ri) (cN (withUserSlot st gPos idx req off) V.gW ri) hd x = x := by
  obtain ⟨xP, hxP, eP, sP⟩ := C.pvSc
  obtain ⟨xN, hxN, eN, sN⟩ := C.nSc
  refine fixC_id' (fun e => hsc ?_) (fun e => hsc ?_)
  · have := nodup_map_inj (si_metas' V.hsi) hx hxP (e.trans eP.symm)
    subst this; exact sP
  · have := nodup_map_inj (si_metas' V.hsi) hx hxN (e.trans eN.symm)
    subst this; exact sN

end

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {g : GroupDesc}
  {h3 : BitVec 8 × BitVec 16} {req off : Nat}

/-- A group of the caller keeps its representation through the frame stores. -/
theorem NC.grpN (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool) {x : GroupDesc}
    (hx : x ∈ p.st.groups) :
    GroupRep (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) x := by
  have WF := c.frw V b
  have hp : PV (s b).mem (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) := fun a => ⟨WF.perm a, WF.vm a⟩
  have hnw : ∀ a, InMRegion (withUserSlot p.st p.gPos p.idx req off) p.rs a → ¬ Win (s false).sp 0x20 a :=
    fun a h hw => ((c.msepW V).1 a h).2.2.1 ((c.win V).2 false a hw).2.2.2
  have key : ∃ x' ∈ (withUserSlot p.st p.gPos p.idx req off).groups, x'.groupAddr = x.groupAddr ∧
      x'.metaAddr = x.metaAddr ∧ fpLen x' = fpLen x ∧ x'.nestingDepth = x.nestingDepth ∧ GFacts x := by
    by_cases e : x.groupId = g.groupId
    · have := V.eq hx e
      subst this
      exact ⟨V.gW, V.wmem, rfl, rfl, rfl, rfl, V.gfG⟩
    · exact ⟨x, V.memW hx e, rfl, rfl, rfl, rfl, gfacts (si_wf V.hsi x (V.memW hx e))⟩
  obtain ⟨x', hx', e1, e2, e3, e4, F⟩ := key
  refine groupRep_tr hp F (fun y hy hn => WF.rd _ (hnw _ ?_)) (fun y hy => WF.rd _ (hnw _ ?_))
    ((c.mb b).1.2.2.2.1 x hx)
  · have hfp : InFp x' (x.groupAddr + BitVec.ofNat 64 y) := by
      unfold InFp InRange; rw [e3, e1, toNat_add_ofNat_q837l _ _ (by have := F.bound; omega)]; omega
    exact Or.inl (fp_top V.hsi _ x' hx' (Nat.lt_succ_self _) hfp)
  · rw [← e2]; exact Or.inr (Or.inl (metaIn V.hsi hx' hy))

/-- The frame stores keep `MRep`. -/
theorem NC.mrepN (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool) :
    MRep { s b with mem := nM (s b) ((s false).sp + 0xffffffffffffffe0#64) } p.st := by
  have WF := c.frw V b
  have hp : PV (s b).mem (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) := fun a => ⟨WF.perm a, WF.vm a⟩
  have hrep := (c.mb b).1
  have hsi := V.hsi
  have eMA : (withUserSlot p.st p.gPos p.idx req off).metaAreas = p.st.metaAreas := by rw [V.w]
  have eFR : (withUserSlot p.st p.gPos p.idx req off).freeMetaRing = p.st.freeMetaRing := by rw [V.w]
  have hnw : ∀ a, InMRegion (withUserSlot p.st p.gPos p.idx req off) p.rs a → ¬ Win (s false).sp 0x20 a :=
    fun a h hw => ((c.msepW V).1 a h).2.2.1 ((c.win V).2 false a hw).2.2.2
  have R := mrep_Y (s2 := { s b with mem := nM (s b) ((s false).sp + 0xffffffffffffffe0#64) })
    (u := p.st.usageByClass) (G := p.st.groups) (R := p.st.activeRings) hrep hp
    (fun o ho hn => WF.rd _ (c.ctxW V b o ho))
    (fun i hi => WF.rd _ (fun hw => ((c.win V).2 false _ hw).2.2.1 (lock_img hi)))
    (fun i hi => WF.rd _ (fun hw => ((c.win V).2 false _ hw).2.2.1 (repl_img hi)))
    (fun ma hma y hy => WF.rd _ (hnw _ (by
      rw [← eMA] at hma; exact Or.inr (Or.inl (inMeta_of hsi hma (by omega))))))
    (fun f hf y hy => WF.rd _ (hnw _ (by
      rw [← eFR] at hf
      obtain ⟨-, ma, hma, k, hk, hfe⟩ := si_freeMeta hsi f hf
      have hc := si_metaAreas hsi ma hma
      unfold META_AREA_NSLOTS at hc
      rw [hfe, add_ofNat_add_q837l]
      exact Or.inr (Or.inl (inMeta_of hsi hma (by omega))))))
    (fun sc hsc => c.ctx64 V b (by omega) (c.actS b hsc))
    (fun sc hsc => c.ctx64 V b (by omega) (hrep.1.2.2.2.2.2.2.2.2.2.2.2.2.1 sc hsc))
    (fun z hz => c.grpN V b hz) rfl rfl
  exact R

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_N35
/-!
# q812 `nontrivial_free` (Brief S): path C (`next ∉ {0, m}`), the representation before the branch

`VD.cpnX`: the ring neighbours of the stand-in state are the vacated state's. `VD.ziEqC`: the inner
state of path C is the caller's state with the child dropped, the survivors relinked (`fixC`) and
the parent's slot freed. `VD.grpKeepF`: a relinked group keeps its representation through stores
off the regions. `NC.yC`: at `0x100b624` the memory represents the caller's state with the usage
updated, the child dropped, the survivors relinked and the ring entry removed.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812L2

theorem fmeta_congr {X Y : MallocngState} (h : X.groups = Y.groups) (i : Nat) : fmeta X i = fmeta Y i := by
  unfold fmeta; rw [h]

section
variable {st : MallocngState} {gPos idx : Nat} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

theorem VD.cpnX (V : VD st gPos idx g h3 req off) {pg : GroupDesc} {pidx preq poff : Nat}
    (K : FK (withUserSlot st gPos idx req off) V.gW pg pidx preq poff) (f : BitVec 32) (ri : Nat) :
    cPv (nxS V pg pidx f) (fakeG V.gW (st.nextAllocId + 1) f) ri = cPv (withUserSlot st gPos idx req off) V.gW ri ∧
    cN (nxS V pg pidx f) (fakeG V.gW (st.nextAllocId + 1) f) ri = cN (withUserSlot st gPos idx req off) V.gW ri := by
  have e : fmeta (nxS V pg pidx f) = fmeta (withUserSlot st gPos idx req off) :=
    funext (fun i => K.fme pg.groupId i)
  constructor
  · show ringPrev ((cR (nxS V pg pidx f) (fakeG V.gW (st.nextAllocId + 1) f)).map (fmeta (nxS V pg pidx f))) ri = _
    rw [e]; rfl
  · show ringNext ((cR (nxS V pg pidx f) (fakeG V.gW (st.nextAllocId + 1) f)).map (fmeta (nxS V pg pidx f))) ri = _
    rw [e]; rfl

theorem VD.ziEqC (V : VD st gPos idx g h3 req off) {pg : GroupDesc} {pidx preq poff : Nat}
    (K : FK (withUserSlot st gPos idx req off) V.gW pg pidx preq poff) (f : BitVec 32) (M : BitVec 64)
    (ri : Nat) (u : List (BitVec 64)) (hd : BitVec 8 × BitVec 16) :
    innerSt (stC (nxS V pg pidx f) gPos M (fakeG V.gW (st.nextAllocId + 1) f) ri) st.freeMetaRing st.nextAllocId u pg.groupId pidx hd =
      { st with usageByClass := u, groups := (st.groups.eraseIdx gPos).map (fun x => rqG pg.groupId pidx (.free (some hd)) (fixC (cPv (withUserSlot st gPos idx req off) V.gW ri) (cN (withUserSlot st gPos idx req off) V.gW ri) (decide (ri = 0)) x)), activeRings := (withUserSlot st gPos idx req off).activeRings.set V.gW.sc ((cR (withUserSlot st gPos idx req off) V.gW).eraseIdx ri) } := by
  have hG := V.ziC pg pidx f M (fakeG V.gW (st.nextAllocId + 1) f) ri st.freeMetaRing u hd
  obtain ⟨e1, e2⟩ := V.cpnX K f ri
  rw [e1, e2] at hG
  rw [← hG]
  simp only [innerSt, stC, fkS, nxS]
  rw [V.w]
  rfl

theorem gf_fixC {Pv N : BitVec 64} {hd : Bool} {x : GroupDesc} (F : GFacts x) : GFacts (fixC Pv N hd x) :=
  ⟨F.stride, F.len, F.fp, F.top, F.bound, F.slot⟩

/-- A relinked group keeps its representation through stores off the regions (or into the child's
header word). -/
theorem VD.grpKeepF (V : VD st gPos idx g h3 req off)
    (hfull : 1#32 <<< idx + (g.availMask ||| g.freedMask) = (2#32 <<< g.lastIdx) - 1#32)
    {env : HeapEnv} {rs : List (BitVec 64 × Nat)} (hsep : MSep env (withUserSlot st gPos idx req off) rs)
    {m1 m2 : Memory} (hp : PV m1 m2) {A : BitVec 64 → Prop} (hW : Q772.Wrote A m1 m2)
    (hA : ∀ a, A a → NzW (withUserSlot st gPos idx req off) g.groupAddr a)
    {Pv N : BitVec 64} {hd : Bool}
    {x : GroupDesc} (hx : x ∈ st.groups) (hxg : x.groupId ≠ g.groupId) (h : GroupRep m1 (fixC Pv N hd x)) :
    GroupRep m2 (fixC Pv N hd x) := by
  have hxW := V.memW hx hxg
  have F := gfacts (si_wf V.hsi x hxW)
  have hxne : x ≠ V.gW := fun e => hxg (by rw [e]; rfl)
  refine groupRep_tr (g := fixC Pv N hd x) hp (gf_fixC F) (fun y hy hn => hW.rd _ (fun hA' => ?_))
    (fun y hy => hW.rd _ (fun hA' => ?_)) h
  · have hy' : y < fpLen x := hy
    have hn' : NIX x y := hn
    have hfp : InFp x (x.groupAddr + BitVec.ofNat 64 y) := by
      unfold InFp InRange; rw [toNat_add_ofNat_q837l _ _ (by have := F.bound; omega)]; omega
    have htop := fp_top V.hsi _ x hxW (Nat.lt_succ_self _) hfp
    rcases hA _ hA' with ⟨h1, -⟩ | ⟨j, hj, e⟩
    · exact h1 htop
    · refine nix_apart V.hsi hsep hxW V.wmem hxne (V.nsW hfull) hy' hn' ?_
      have e' : x.groupAddr + BitVec.ofNat 64 y = g.groupAddr + BitVec.ofNat 64 j := e
      rw [e']; exact (V.pFp hj).1
  · have hm := metaIn V.hsi hxW hy
    rcases hA _ hA' with ⟨-, h2⟩ | ⟨j, hj, e⟩
    · exact h2 hm
    · have e' : x.metaAddr + BitVec.ofNat 64 y = g.groupAddr + BitVec.ofNat 64 j := e
      rw [e'] at hm; exact regApart hsep (V.pFp hj).2 hm

end

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {g : GroupDesc}
  {h3 : BitVec 8 × BitVec 16} {req off : Nat}

/-- A usage byte is in no region. -/
theorem NC.usNz (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (h48 : g.sc < 48)
    {a : BitVec 64} (h : US g.sc a) : NzW (withUserSlot p.st p.gPos p.idx req off) g.groupAddr a := by
  obtain ⟨j, hj, e⟩ := h
  have hi : InImage a := by
    rw [e, usageA, ctx_off]; exact heapStatic_image (ctx_hs _ (by omega))
  exact Or.inl ⟨fun ht => ((c.msepW V).1 a (Or.inl ht)).2.2.2 hi,
    fun hm => ((c.msepW V).1 a (Or.inr (Or.inl hm))).2.2.2 hi⟩

/-- `MRep` before the nested branch on path C. -/
theorem NC.yC (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) {ri : Nat}
    (C : CI (withUserSlot p.st p.gPos p.idx req off) p.gPos V.gW ri)
    (hfull : 1#32 <<< p.idx + (g.availMask ||| g.freedMask) = (2#32 <<< g.lastIdx) - 1#32)
    {FR : BitVec 32} {ai : Nat}
    (hFR : g.metaAddr = activeHeadMeta p.st g.sc → ∀ x ∈ p.st.groups,
      x.metaAddr = cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri → x.freedMask = FR ∧ x.activeIdx = ai)
    (b : Bool) (Vu : BitVec 64) :
    MRep { s b with mem := (mJC (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr (cPv (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (activeHeadMeta p.st g.sc) g.sc FR ai).write64 (usageA g.sc) Vu }
      { p.st with usageByClass := p.st.usageByClass.set g.sc Vu, groups := (p.st.groups.eraseIdx p.gPos).map (fixC (cPv (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (decide (ri = 0))), activeRings := (withUserSlot p.st p.gPos p.idx req off).activeRings.set V.gW.sc ((cR (withUserSlot p.st p.gPos p.idx req off) V.gW).eraseIdx ri) } := by
  have h48 : g.sc < 48 := C.h48
  have WF := c.frw V b
  have J := c.jcr V C b WF
  obtain ⟨xP, hxP, eP, -, -⟩ := C.pvG
  obtain ⟨xN, hxN, eN, -, -⟩ := C.nG
  have M0 := V.mrepMid C (c.msepW V) (c.mrepN V b) J ⟨xP, hxP, eP⟩ ⟨xN, hxN, eN⟩ hFR
  have rU0 : Q772.RwN (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) (usageA g.sc) 8 :=
    Q812C.rwN_of (c.ctx64 V b (by omega) ((c.mb b).1.1.2.2.2.2.2.2.2.2.2.2.2.2.1 g.sc h48)) 8
      (by simp [leBytes64])
  have rU := (J.wrote FR ai).rwN rU0
  have WU := Q772.Wrote.w64_q837l (A := US g.sc) Vu (fun j hj => ⟨j, hj, rfl⟩) rU
  have hp : PV _ _ := fun a => ⟨WU.perm a, WU.vm a⟩
  have hsi := V.hsi
  have nR : ∀ a, InMRegion (withUserSlot p.st p.gPos p.idx req off) p.rs a → ¬ US g.sc a :=
    fun a h hu => by
      obtain ⟨j, hj, e⟩ := hu
      exact ((c.msepW V).1 a h).2.2.2 (by rw [e, usageA, ctx_off]; exact heapStatic_image (ctx_hs _ (by omega)))
  have eMA : (withUserSlot p.st p.gPos p.idx req off).metaAreas = p.st.metaAreas := by rw [V.w]
  have eFR : (withUserSlot p.st p.gPos p.idx req off).freeMetaRing = p.st.freeMetaRing := by rw [V.w]
  have e1 : (withUserSlot p.st p.gPos p.idx req off).groups.eraseIdx p.gPos = p.st.groups.eraseIdx p.gPos := by
    rw [V.w]; exact List.eraseIdx_set_eq
  have hfmY : ∀ gid, gid ≠ V.gW.groupId →
      fmeta { p.st with usageByClass := p.st.usageByClass.set g.sc Vu, groups := (p.st.groups.eraseIdx p.gPos).map (fixC (cPv (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (decide (ri = 0))), activeRings := (withUserSlot p.st p.gPos p.idx req off).activeRings.set V.gW.sc ((cR (withUserSlot p.st p.gPos p.idx req off) V.gW).eraseIdx ri) } gid =
        fmeta (withUserSlot p.st p.gPos p.idx req off) gid := by
    intro gid hne
    rw [fmeta_congr (Y := stC (withUserSlot p.st p.gPos p.idx req off) p.gPos 0#64 V.gW ri)
      (by show _ = ((withUserSlot p.st p.gPos p.idx req off).groups.eraseIdx p.gPos).map _; rw [e1]) gid]
    exact fmeta_stC C hne
  refine mrep_Y (st := stZ p.st (withUserSlot p.st p.gPos p.idx req off) V.gW ri) M0 hp (fun o ho hn => WU.rd _ (nUS h48 ho (by omega)))
    (fun i hi => WU.rd _ ?_) (fun i hi => WU.rd _ ?_) (fun ma hma y hy => WU.rd _ (nR _ ?_))
    ?_ (fun sc hsc => ?_) (fun sc hsc => ?_) (fun z hz => ?_) rfl rfl
  · rintro ⟨j, hj, e⟩
    rw [usageA, ctx_off] at e; exact lock_ne_ctx' hi (by omega) e
  · rintro ⟨j, hj, e⟩
    rw [usageA, ctx_off] at e; exact repl_ne_ctx hi (by omega) e
  · have hma' : ma ∈ (withUserSlot p.st p.gPos p.idx req off).metaAreas := by rw [eMA]; exact hma
    exact Or.inr (Or.inl (inMeta_of hsi hma' (by omega)))
  · intro f hf y hy
    refine WU.rd _ (nR _ ?_)
    have hf' : f ∈ (withUserSlot p.st p.gPos p.idx req off).freeMetaRing := by rw [eFR]; exact hf
    obtain ⟨-, ma, hma, k, hk, hfe⟩ := si_freeMeta hsi f hf'
    have hc := si_metaAreas hsi ma hma
    unfold META_AREA_NSLOTS at hc
    rw [hfe, add_ofNat_add_q837l]
    exact Or.inr (Or.inl (inMeta_of hsi hma (by omega)))
  · have eY := (C.ahmY (Y := { p.st with usageByClass := p.st.usageByClass.set g.sc Vu, groups := (p.st.groups.eraseIdx p.gPos).map (fixC (cPv (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (decide (ri = 0))), activeRings := (withUserSlot p.st p.gPos p.idx req off).activeRings.set V.gW.sc ((cR (withUserSlot p.st p.gPos p.idx req off) V.gW).eraseIdx ri) }) rfl hfmY sc).trans
      (C.ahmY (Y := stZ p.st (withUserSlot p.st p.gPos p.idx req off) V.gW ri) rfl
        (fun gid _ => by rw [stZ, fmeta_stM (fZ_gid _ _ _) (fZ_meta _ _ _), V.fmetaW]) sc).symm
    show U64At _ _ (activeHeadMeta { p.st with usageByClass := p.st.usageByClass.set g.sc Vu, groups := (p.st.groups.eraseIdx p.gPos).map (fixC (cPv (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (decide (ri = 0))), activeRings := (withUserSlot p.st p.gPos p.idx req off).activeRings.set V.gW.sc ((cR (withUserSlot p.st p.gPos p.idx req off) V.gW).eraseIdx ri) } sc)
    rw [eY]
    exact bytesAt_wr WU (fun i hi => by
      have hi8 : i < 8 := by simpa [leBytes64] using hi
      rw [ctx_off]; exact nUS h48 (by omega) (by omega)) (ctx_act M0.1 sc hsc)
  · by_cases e : sc = g.sc
    · subst e
      have hl : p.st.usageByClass.length = 48 := by
        have := V.hsi.2.2.1; rw [V.w] at this; exact this
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega)]
      exact u64At_w64' rU
    · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e), ← List.getD_eq_getElem?_getD]
      exact bytesAt_wr WU (fun i hi => by
        have hi8 : i < 8 := by simpa [leBytes64] using hi
        rw [ctx_off]; exact nUS h48 (by omega) (by omega))
        (M0.1.2.2.2.2.2.2.2.2.2.2.2.2.1 sc hsc)
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
    have hxS : x ∈ p.st.groups := (List.eraseIdx_sublist _ _).subset hx
    have hxne : x ≠ g := ((mem_erase_iff' GroupDesc.groupId V.hg V.ids).1 hx).1
    have hid : x.groupId ≠ g.groupId := fun e => hxne (V.eq hxS e)
    have hR0 := M0.2.2.2.1 (fZ (withUserSlot p.st p.gPos p.idx req off) V.gW ri x) (List.mem_map_of_mem hxS)
    have ef : fZ (withUserSlot p.st p.gPos p.idx req off) V.gW ri x =
        fixC (cPv (withUserSlot p.st p.gPos p.idx req off) V.gW ri)
          (cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (decide (ri = 0)) x := by
      unfold fZ; rw [if_neg (show ¬ x.groupId = V.gW.groupId from hid)]
    rw [ef] at hR0
    exact V.grpKeepF hfull (c.msepW V) hp WU (fun a h => c.usNz V h48 h) hxS hid hR0

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_N36
/-!
# q812 `nontrivial_free` (Brief S): path C at the nested call

`AC`: the bytes written before the nested branch on path C (frame, usage word, `mJC`'s stores).
`NC.cjL`, `NC.acA`, `NC.wC`: they are writable and in the footprint. `VD.grpZiC`, `NC.zi2C`, `NC.ziC`:
after `*(P) = 0` the memory represents the inner state. `NC.mbC`, `NC.anlC`: the inner precondition's
state clauses. `NC.p0C`, `NC.roC`, `NC.rPC`, `NC.frC`, `NC.azR`: the reads of the nested `get_meta`
and the frame words.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812L2
open Q812C (AZ)

section
variable {st : MallocngState} {gPos idx : Nat} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

theorem VD.grpZiC (V : VD st gPos idx g h3 req off)
    (hfull : 1#32 <<< idx + (g.availMask ||| g.freedMask) = (2#32 <<< g.lastIdx) - 1#32)
    {env : HeapEnv} {rs : List (BitVec 64 × Nat)} (hsep : MSep env (withUserSlot st gPos idx req off) rs)
    {m1 m2 : Memory} (hp : PV m1 m2) (hW : Q772.Wrote (PW g.groupAddr) m1 m2) {Pv N : BitVec 64} {hd : Bool}
    (hG : ∀ x ∈ st.groups.eraseIdx gPos, GroupRep m1 (fixC Pv N hd x))
    {pg : GroupDesc} (hpg : pg ∈ st.groups) (hpF : fixC Pv N hd pg = pg) {pidx : Nat}
    (hpi : pidx < pg.slots.length) {c pr poff : Nat} (hps : pg.slots[pidx] = .nestedGroup c pr poff) :
    ∀ z ∈ ((st.groups.eraseIdx gPos).map (fixC Pv N hd)).map
      (rqG pg.groupId pidx (.free (some (hdOf pg pidx poff)))), GroupRep m2 z := by
  intro z hz
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  have hxS : x ∈ st.groups := (List.eraseIdx_sublist _ _).subset hx
  have hxne : x ≠ g := ((mem_erase_iff' GroupDesc.groupId V.hg V.ids).1 hx).1
  have hid : x.groupId ≠ g.groupId := fun e => hxne (V.eq hxS e)
  have hk := V.grpKeepF hfull hsep hp hW (fun a ha => Or.inr ha) hxS hid (hG x hx)
  by_cases e : x.groupId = pg.groupId
  · have := nodup_map_inj V.ids hxS hpg e
    subst this
    rw [hpF] at hk ⊢
    exact groupRep_rqFree hpi hps hk
  · rw [rqG_ne (x := fixC Pv N hd x) e]; exact hk

end

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {g : GroupDesc}
  {h3 : BitVec 8 × BitVec 16} {req off : Nat}

theorem NC.cjL (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) {ri : Nat}
    (C : CI (withUserSlot p.st p.gPos p.idx req off) p.gPos V.gW ri) {hd : Bool} {a : BitVec 64}
    (h : CJ g.sc g.metaAddr (cPv (withUserSlot p.st p.gPos p.idx req off) V.gW ri)
      (cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri) hd a) :
    LW2 (withUserSlot p.st p.gPos p.idx req off) a ∨ ActW a := by
  have hsc : g.sc < 48 := C.h48
  obtain ⟨xP, hxP, eP, -, -⟩ := C.pvG
  obtain ⟨xN, hxN, eN, -, -⟩ := C.nG
  rcases h with ⟨-, j, hj, he⟩ | ⟨y, hy, he⟩ | ⟨y, hy1, hy2, he⟩ | ⟨y, hy, he⟩ | ⟨-, y, hy1, hy2, he⟩
  · exact Or.inr ⟨8 * g.sc + j, by omega, by rw [he, activeA, ctx_off, Nat.add_assoc]⟩
  · exact Or.inl ⟨V.gW, V.wmem, y, Or.inl hy, he⟩
  · exact Or.inl ⟨xP, hxP, y, Or.inl hy2, by rw [eP]; exact he⟩
  · exact Or.inl ⟨xN, hxN, y, Or.inl (by omega), by rw [eN]; exact he⟩
  · exact Or.inl ⟨xN, hxN, y, Or.inr ⟨hy1, hy2⟩, by rw [eN]; exact he⟩

theorem NC.acA (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) {ri : Nat}
    (C : CI (withUserSlot p.st p.gPos p.idx req off) p.gPos V.gW ri) {hd : Bool} (b : Bool) {a : BitVec 64}
    (h : AC (s false).sp g.sc g.metaAddr (cPv (withUserSlot p.st p.gPos p.idx req off) V.gW ri)
      (cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri) hd a) :
    MFp p.L p.st p.rs p.fl p.stackLo (s b) a ∧ IsRw (s b).mem a ∧ ¬ FrozenStatic a ∧ ¬ InGot a := by
  rcases h with h | h
  · exact c.a1A V C.h48 b h
  · exact c.lw2A V b (c.cjL V C h)

/-- An `AC` byte is not in the frame window unless it is a window byte. -/
theorem NC.cjWin (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) {ri : Nat}
    (C : CI (withUserSlot p.st p.gPos p.idx req off) p.gPos V.gW ri) {hd : Bool} (b : Bool) {a : BitVec 64}
    (hw : Win (s false).sp 0x20 a)
    (h : CJ g.sc g.metaAddr (cPv (withUserSlot p.st p.gPos p.idx req off) V.gW ri)
      (cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri) hd a) : False := by
  rcases c.cjL V C h with ⟨x, hx, y, hy, rfl⟩ | ⟨j, hj, rfl⟩
  · exact c.metaWinX V hx (by omega) hw
  · exact c.ctxW V b _ (by omega) hw

/-- A `CJ` byte off the image is in a `meta`, which is not a heap-static image byte. -/
theorem NC.cjImg (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) {ri : Nat}
    (C : CI (withUserSlot p.st p.gPos p.idx req off) p.gPos V.gW ri) {hd : Bool} {a : BitVec 64}
    (hi : InImage a) (hn : ¬ HeapStatic a)
    (h : CJ g.sc g.metaAddr (cPv (withUserSlot p.st p.gPos p.idx req off) V.gW ri)
      (cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri) hd a) : False := by
  rcases c.cjL V C h with ⟨x, hx, y, hy, rfl⟩ | ⟨j, hj, rfl⟩
  · exact (c.metaFpX V hx (by omega)).2.2 hi
  · exact hn (ctx_hs _ (by omega))

theorem NC.wC (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) {ri : Nat}
    (C : CI (withUserSlot p.st p.gPos p.idx req off) p.gPos V.gW ri) (FR : BitVec 32) (ai : Nat) (b : Bool)
    (Vu : BitVec 64) :
    Q772.Wrote (AC (s false).sp g.sc g.metaAddr (cPv (withUserSlot p.st p.gPos p.idx req off) V.gW ri)
        (cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (decide (g.metaAddr = activeHeadMeta p.st g.sc)))
      (s b).mem
      ((mJC (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr (cPv (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (activeHeadMeta p.st g.sc) g.sc FR ai).write64 (usageA g.sc) Vu) ∧
    Q772.RwN (mJC (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr (cPv (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (activeHeadMeta p.st g.sc) g.sc FR ai)
      (usageA g.sc) 8 := by
  have h48 : g.sc < 48 := C.h48
  have WF := c.frw V b
  have J := c.jcr V C b WF
  have rU0 : Q772.RwN (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) (usageA g.sc) 8 :=
    Q812C.rwN_of (c.ctx64 V b (by omega) ((c.mb b).1.1.2.2.2.2.2.2.2.2.2.2.2.2.1 g.sc h48)) 8
      (by simp [leBytes64])
  have WJ := J.wrote FR ai
  exact ⟨(WF.mono_q837l (fun a h => Or.inl (Or.inl h))).trans_q837l ((WJ.mono_q837l (fun a h => Or.inr h)).trans_q837l
    (Q772.Wrote.w64_q837l Vu (fun j hj => Or.inl (Or.inr ⟨j, hj, by rw [add_ofNat_add_q837l]⟩)) (WJ.rwN rU0))),
    WJ.rwN rU0⟩

theorem NC.rPC (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) {ri : Nat}
    (C : CI (withUserSlot p.st p.gPos p.idx req off) p.gPos V.gW ri) (FR : BitVec 32) (ai : Nat) (b : Bool)
    (Vu : BitVec 64) :
    Q772.RwN ((mJC (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr (cPv (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (activeHeadMeta p.st g.sc) g.sc FR ai).write64 (usageA g.sc) Vu)
      g.groupAddr 8 :=
  (c.wC V C FR ai b Vu).1.rwN (Q812C.rwN_of ((c.mb b).1.2.2.2.1 g V.mem).2.2.2.2.2.2.1 8 (by simp [leBytes64]))

theorem NC.zi2C (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) {ri : Nat}
    (C : CI (withUserSlot p.st p.gPos p.idx req off) p.gPos V.gW ri)
    (hfull : 1#32 <<< p.idx + (g.availMask ||| g.freedMask) = (2#32 <<< g.lastIdx) - 1#32)
    (b : Bool) {m0 : Memory} {u : List (BitVec 64)} {R : List (List Nat)}
    (Y : MRep { s b with mem := m0 } { p.st with usageByClass := u, groups := (p.st.groups.eraseIdx p.gPos).map (fixC (cPv (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (decide (ri = 0))), activeRings := R })
    (rP : Q772.RwN m0 g.groupAddr 8) {pg : GroupDesc} {pidx preq poff : Nat}
    (K : FK (withUserSlot p.st p.gPos p.idx req off) V.gW pg pidx preq poff)
    (t : State) (hm : t.mem = m0.write64 g.groupAddr 0#64) (ho : t.os = (s b).os) :
    MRep t { p.st with usageByClass := u, groups := (p.st.groups.eraseIdx p.gPos).map (fun x => rqG pg.groupId pidx (.free (some (hdOf pg pidx poff))) (fixC (cPv (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (decide (ri = 0)) x)), activeRings := R } := by
  have eG : (p.st.groups.eraseIdx p.gPos).map (fun x => rqG pg.groupId pidx (.free (some (hdOf pg pidx poff))) (fixC (cPv (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (decide (ri = 0)) x)) =
      ((p.st.groups.eraseIdx p.gPos).map (fixC (cPv (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (decide (ri = 0)))).map (rqG pg.groupId pidx (.free (some (hdOf pg pidx poff)))) := by
    rw [List.map_map]; rfl
  rw [eG]
  have hpgS : pg ∈ p.st.groups := V.pgSt K
  have hpF := V.fixOff C K.hpg (by have := (V.pEq K).2.1; omega) (decide (ri = 0))
  have W2 : Q772.Wrote (PW g.groupAddr) m0 t.mem := by
    rw [hm]; exact Q772.Wrote.w64_q837l _ (fun j hj => ⟨j, hj, rfl⟩) rP
  have hp : PV m0 t.mem := fun a => ⟨W2.perm a, W2.vm a⟩
  have nI : ∀ a, InImage a → ¬ PW g.groupAddr a := fun a hi hw => c.pwImg V hw hi
  have hY := Y.1
  have R := mrep_Y (s2 := t) Y hp
    (fun o ho' hn => W2.rd _ (nI _ (heapStatic_image (ctx_hs o ho'))))
    (fun i hi => W2.rd _ (nI _ (lock_img hi)))
    (fun i hi => W2.rd _ (nI _ (repl_img hi)))
    (fun ma hma y hy => W2.rd _ (fun hw => c.pwMeta V hw (by
      have eMA : (withUserSlot p.st p.gPos p.idx req off).metaAreas = p.st.metaAreas := by rw [V.w]
      have hma' : ma ∈ (withUserSlot p.st p.gPos p.idx req off).metaAreas := by rw [eMA]; exact hma
      exact inMeta_of V.hsi hma' (by omega))))
    (fun fm hf y hy => W2.rd _ (fun hw => c.pwMeta V hw (by
      have eFR : (withUserSlot p.st p.gPos p.idx req off).freeMetaRing = p.st.freeMetaRing := by rw [V.w]
      have hf' : fm ∈ (withUserSlot p.st p.gPos p.idx req off).freeMetaRing := by rw [eFR]; exact hf
      obtain ⟨-, ma, hma, k, hk, hfe⟩ := si_freeMeta V.hsi fm hf'
      have hc := si_metaAreas V.hsi ma hma
      unfold META_AREA_NSLOTS at hc
      rw [hfe, add_ofNat_add_q837l]
      exact inMeta_of V.hsi hma (by omega))))
    (u := u)
    (G := ((p.st.groups.eraseIdx p.gPos).map (fixC (cPv (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (decide (ri = 0)))).map (rqG pg.groupId pidx (.free (some (hdOf pg pidx poff)))))
    (R := R)
    (fun sc hsc => by
      have e : activeHeadMeta { p.st with usageByClass := u, groups := ((p.st.groups.eraseIdx p.gPos).map (fixC (cPv (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (decide (ri = 0)))).map (rqG pg.groupId pidx (.free (some (hdOf pg pidx poff)))), activeRings := R } sc =
          activeHeadMeta { p.st with usageByClass := u, groups := (p.st.groups.eraseIdx p.gPos).map (fixC (cPv (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (decide (ri = 0))), activeRings := R } sc := by
        rw [ahm_eq, ahm_eq]
        congr 1
        exact Option.map_congr (fun i _ => find_rq { p.st with usageByClass := u, groups := (p.st.groups.eraseIdx p.gPos).map (fixC (cPv (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (decide (ri = 0))), activeRings := R } pg.groupId pidx _ i)
      rw [e]
      exact bytesAt_wr W2 (fun i hi => by
        have hi8 : i < 8 := by simpa [leBytes64] using hi
        rw [add_ofNat_add_q837l]; exact nI _ (heapStatic_image (ctx_hs _ (by omega))))
        (hY.2.2.2.2.2.2.2.2.2.2.2.1 sc hsc))
    (fun sc hsc => bytesAt_wr W2 (fun i hi => by
        have hi8 : i < 8 := by simpa [leBytes64] using hi
        rw [add_ofNat_add_q837l]; exact nI _ (heapStatic_image (ctx_hs _ (by omega))))
        (hY.2.2.2.2.2.2.2.2.2.2.2.2.1 sc hsc))
    (V.grpZiC hfull (c.msepW V) hp W2 (fun x hx => Y.2.2.2.1 _ (List.mem_map_of_mem hx)) hpgS hpF K.hpi K.hpsl)
    (by rw [ho]) (by rw [ho])
  exact R

theorem NC.ziC (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) {ri : Nat}
    (C : CI (withUserSlot p.st p.gPos p.idx req off) p.gPos V.gW ri)
    (hfull : 1#32 <<< p.idx + (g.availMask ||| g.freedMask) = (2#32 <<< g.lastIdx) - 1#32)
    {FR : BitVec 32} {ai : Nat}
    (hFR : g.metaAddr = activeHeadMeta p.st g.sc → ∀ x ∈ p.st.groups,
      x.metaAddr = cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri → x.freedMask = FR ∧ x.activeIdx = ai)
    (b : Bool) (Vu : BitVec 64) {pg : GroupDesc} {pidx preq poff : Nat}
    (K : FK (withUserSlot p.st p.gPos p.idx req off) V.gW pg pidx preq poff) (f : BitVec 32) (t : State)
    (hm : t.mem = ((mJC (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr (cPv (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (activeHeadMeta p.st g.sc) g.sc FR ai).write64 (usageA g.sc) Vu).write64 g.groupAddr 0#64)
    (ho : t.os = (s b).os) :
    MRep t (innerSt (stC (nxS V pg pidx f) p.gPos g.metaAddr (fakeG V.gW (p.st.nextAllocId + 1) f) ri)
      p.st.freeMetaRing p.st.nextAllocId (p.st.usageByClass.set g.sc Vu) pg.groupId pidx (hdOf pg pidx poff)) := by
  rw [V.ziEqC K]
  exact c.zi2C V C hfull b (c.yC V C hfull hFR b Vu) (c.rPC V C FR ai b Vu) K t hm ho

theorem NC.w12C (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) {ri : Nat}
    (C : CI (withUserSlot p.st p.gPos p.idx req off) p.gPos V.gW ri) (FR : BitVec 32) (ai : Nat) (b : Bool)
    (Vu : BitVec 64) (t : State)
    (hm : t.mem = ((mJC (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr (cPv (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (activeHeadMeta p.st g.sc) g.sc FR ai).write64 (usageA g.sc) Vu).write64 g.groupAddr 0#64) :
    Q772.Wrote (fun a => AC (s false).sp g.sc g.metaAddr (cPv (withUserSlot p.st p.gPos p.idx req off) V.gW ri)
        (cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (decide (g.metaAddr = activeHeadMeta p.st g.sc)) a ∨
      PW g.groupAddr a) (s b).mem t.mem := by
  have W1 := (c.wC V C FR ai b Vu).1
  rw [hm]
  exact (W1.mono_q837l (fun a h => Or.inl h)).trans_q837l (Q772.Wrote.w64_q837l _ (fun j hj => Or.inr ⟨j, hj, rfl⟩)
    (c.rPC V C FR ai b Vu))

theorem NC.mbC (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) {ri : Nat}
    (C : CI (withUserSlot p.st p.gPos p.idx req off) p.gPos V.gW ri)
    (hmp : g.mapPages = 0)
    (hfull : 1#32 <<< p.idx + (g.availMask ||| g.freedMask) = (2#32 <<< g.lastIdx) - 1#32)
    {FR : BitVec 32} {ai : Nat}
    (hFR : g.metaAddr = activeHeadMeta p.st g.sc → ∀ x ∈ p.st.groups,
      x.metaAddr = cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri → x.freedMask = FR ∧ x.activeIdx = ai)
    (b : Bool) (Vu : BitVec 64) {pg : GroupDesc} {pidx preq poff : Nat}
    (K : FK (withUserSlot p.st p.gPos p.idx req off) V.gW pg pidx preq poff) (f : BitVec 32) (t : State)
    (hm : t.mem = ((mJC (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr (cPv (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (activeHeadMeta p.st g.sc) g.sc FR ai).write64 (usageA g.sc) Vu).write64 g.groupAddr 0#64)
    (ho : t.os = (s b).os) :
    MBody env p.L (innerSt (stC (nxS V pg pidx f) p.gPos g.metaAddr (fakeG V.gW (p.st.nextAllocId + 1) f) ri)
      p.st.freeMetaRing p.st.nextAllocId (p.st.usageByClass.set g.sc Vu) pg.groupId pidx (hdOf pg pidx poff))
      p.rs (p.fl ++ [g.metaAddr]) t := by
  have h48 : g.sc < 48 := C.h48
  have hrep := c.ziC V C hfull hFR b Vu K f t hm ho
  have Z := V.zrC hmp pg pidx f g.metaAddr (fakeG V.gW (p.st.nextAllocId + 1) f) ri p.st.freeMetaRing
    (p.st.usageByClass.set g.sc Vu) (hdOf pg pidx poff)
  have e := V.ziEqC K f g.metaAddr ri (p.st.usageByClass.set g.sc Vu) (hdOf pg pidx poff)
  rw [e] at hrep Z ⊢
  have W := c.w12C V C FR ai b Vu t hm
  refine V.mbodyZi Z (φ := fun x => rqG pg.groupId pidx (.free (some (hdOf pg pidx poff))) (fixC (cPv (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (decide (ri = 0)) x))
    (fun _ => rfl) rfl rfl rfl rfl rfl ?_ (c.mb b) hrep (fun a => ⟨W.perm a, W.vm a⟩) (fun a hi hn => W.rd _ ?_)
  · refine V.blocksZi hfull rfl (fun x hx => ?_)
    refine (ub_rq (fun e hi => ?_)).trans rfl
    have hxS : x ∈ p.st.groups := (List.eraseIdx_sublist _ _).subset hx
    have : x = pg := nodup_map_inj V.ids hxS (V.pgSt K) e
    subst this
    exact ⟨_, _, _, K.hpsl⟩
  · rintro (((hw | ⟨j, hj, rfl⟩) | h) | hp)
    · exact ((c.win V).2 false _ hw).2.2.1 hi
    · exact hn (ctx_hs _ (by omega))
    · exact c.cjImg V C hi hn h
    · exact c.pwImg V hp hi

theorem NC.anlC (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) {ri : Nat}
    (C : CI (withUserSlot p.st p.gPos p.idx req off) p.gPos V.gW ri) (FR : BitVec 32) (ai : Nat)
    (b : Bool) (Vu : BitVec 64) {pg : GroupDesc} {pidx preq poff : Nat}
    (K : FK (withUserSlot p.st p.gPos p.idx req off) V.gW pg pidx preq poff) (f : BitVec 32)
    (hd : BitVec 8 × BitVec 16) (t : State)
    (hm : t.mem = ((mJC (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr (cPv (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (activeHeadMeta p.st g.sc) g.sc FR ai).write64 (usageA g.sc) Vu).write64 g.groupAddr 0#64) :
    AvailNotLazy t (innerSt (stC (nxS V pg pidx f) p.gPos g.metaAddr (fakeG V.gW (p.st.nextAllocId + 1) f) ri)
      p.st.freeMetaRing p.st.nextAllocId (p.st.usageByClass.set g.sc Vu) pg.groupId pidx hd) := by
  have W := c.w12C V C FR ai b Vu t hm
  rw [V.ziEqC K]
  exact Q812CI.anl_vm (fun a => W.vm a) rfl rfl (c.anl b)

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_N37
/-!
# q812 `nontrivial_free` (Brief S): path C (`next ∉ {0, m}`) from `0x100b624`

`NC.azR`: the nested `get_meta`'s inputs from `MRep` of any state with the caller's other fields and
the parent among its groups. `NC.p0C`, `NC.roC`, `NC.frC`: `meta->mem`, read-only data and the frame
words on path C. **`nzC`**: the `TZ6` obligation of path C.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812C (TR AZ)
open Q812L2

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {k : State → State} {g : GroupDesc}
  {h3 : BitVec 8 × BitVec 16} {req off : Nat}

theorem NC.azR (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool) {m0 : Memory}
    {u : List (BitVec 64)} {R : List (List Nat)} {G : List GroupDesc}
    (Y : MRep { s b with mem := m0 } { p.st with usageByClass := u, groups := G, activeRings := R })
    {pg : GroupDesc} {pidx preq poff : Nat}
    (K : FK (withUserSlot p.st p.gPos p.idx req off) V.gW pg pidx preq poff) (hpG : pg ∈ G) :
    AZ m0 g.groupAddr
      pg.metaAddr (pkF pg) (withUserSlot p.st p.gPos p.idx req off).secret (hbN pidx)
      (BitVec.ofNat 16 (pidx * (pg.stride / 16) + poff))
      ((pkF pg).extractLsb' 8 8 ++ (pkF pg).extractLsb' 0 8) ((pkF pg).extractLsb' 0 8)
      pg.availMask pg.freedMask (BitVec.ofNat 16 (sizeClassUnits pg.sc)) ∧
    NN g.groupAddr (hbN pidx) (BitVec.ofNat 16 (pidx * (pg.stride / 16) + poff))
      ((pkF pg).extractLsb' 8 8 ++ (pkF pg).extractLsb' 0 8) ((pkF pg).extractLsb' 0 8)
      pg.availMask pg.freedMask (pkF pg) (BitVec.ofNat 16 (sizeClassUnits pg.sc)) ∧
    ((pkF pg).extractLsb' 8 8 ++ (pkF pg).extractLsb' 0 8).toNat / 64 % 64 = pg.sc := by
  have eMA : (withUserSlot p.st p.gPos p.idx req off).metaAreas = p.st.metaAreas := by rw [V.w]
  have eSec : (withUserSlot p.st p.gPos p.idx req off).secret = p.st.secret := by rw [V.w]
  have A := azN_of (m := m0)
    V.hsi K.hpg (Y.2.2.2.1 pg hpG)
    (fun ma hma => by rw [eSec]; exact Y.2.1 ma (by rw [← eMA]; exact hma))
    (by rw [eSec]; exact Y.1.1) K.hpi K.hpsl
  have N := nnN_of V.hsi K.hpg K.hpi K.hpsl A.2.1 A.2.2
  have hP := (V.pEq K).1
  rw [hP] at A N
  refine ⟨A.1, N, ?_⟩
  rw [Q812C.f16_toNat, A.2.2]
  have := (V.pEq K).2.2.1
  omega

theorem NC.p0C (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) {ri : Nat}
    (C : CI (withUserSlot p.st p.gPos p.idx req off) p.gPos V.gW ri) (FR : BitVec 32) (ai : Nat) (b : Bool)
    (Vu : BitVec 64) :
    ((mJC (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr (cPv (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (activeHeadMeta p.st g.sc) g.sc FR ai).write64 (usageA g.sc) Vu).read64
      (g.metaAddr + 0x10#64) = g.groupAddr ∧
    ((mJC (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr (cPv (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (activeHeadMeta p.st g.sc) g.sc FR ai).write64 (usageA g.sc) Vu).canRead
      (g.metaAddr + 0x10#64) 8 = true := by
  have h48 : g.sc < 48 := C.h48
  have h := (c.jcWords V C FR ai b).2.2.1
  have rU := (c.wC V C FR ai b Vu).2
  refine Q812C.u64_read (bytesAt_wr (Q772.Wrote.w64_q837l (A := US g.sc) Vu (fun j hj => ⟨j, hj, rfl⟩) rU)
    (fun i hi => ?_) h)
  rintro ⟨j, hj, e⟩
  have hi8 : i < 8 := by simpa [leBytes64] using hi
  refine c.mni V (16 + i) (by omega) ?_
  rw [← add_ofNat_add_q837l, show BitVec.ofNat 64 16 = (16#64 : BitVec 64) from rfl, e, usageA, ctx_off]
  exact heapStatic_image (ctx_hs _ (by omega))

theorem NC.roC (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) {ri : Nat}
    (C : CI (withUserSlot p.st p.gPos p.idx req off) p.gPos V.gW ri) (FR : BitVec 32) (ai : Nat) (b : Bool)
    (Vu : BitVec 64) :
    Q812C.RoData ((mJC (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr (cPv (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (activeHeadMeta p.st g.sc) g.sc FR ai).write64 (usageA g.sc) Vu) :=
  Q812C.roData_of_loaded (s := { s b with mem :=
      (mJC (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr (cPv (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (activeHeadMeta p.st g.sc) g.sc FR ai).write64 (usageA g.sc) Vu })
    (imageLoaded_ofG (c.ld b) (c.wC V C FR ai b Vu).1 (fun x hx =>
      ⟨(c.acA V C b hx).2.1, (c.acA V C b hx).2.2.2⟩))

/-- The frame words survive `mJC`, the usage store and `*(P) = 0`. -/
theorem NC.frC (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) {ri : Nat}
    (C : CI (withUserSlot p.st p.gPos p.idx req off) p.gPos V.gW ri) (FR : BitVec 32) (ai : Nat) (b : Bool)
    (Vu : BitVec 64) :
    let m' := ((mJC (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr (cPv (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (activeHeadMeta p.st g.sc) g.sc FR ai).write64 (usageA g.sc) Vu).write64
      g.groupAddr 0#64
    m'.read64 ((s false).sp + 0xffffffffffffffe0#64) = (s b).regs.read 29 ∧
      m'.read64 ((s false).sp + 0xffffffffffffffe0#64 + 8#64) = (s b).regs.read 30 ∧
      m'.read64 ((s false).sp + 0xffffffffffffffe0#64 + 0x10#64) = (s b).regs.read 19 ∧
      m'.read64 ((s false).sp + 0xffffffffffffffe0#64 + 0x10#64 + 8#64) = (s b).regs.read 20 := by
  intro m'
  have h48 : g.sc < 48 := C.h48
  have WF := c.frw V b
  have J := c.jcr V C b WF
  have WJ := J.wrote FR ai
  have rU := (c.wC V C FR ai b Vu).2
  have rP0 : Q772.RwN (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.groupAddr 8 :=
    WF.rwN (Q812C.rwN_of ((c.mb b).1.2.2.2.1 g V.mem).2.2.2.2.2.2.1 8 (by simp [leBytes64]))
  have W : Q772.Wrote (fun a => CJ g.sc g.metaAddr (cPv (withUserSlot p.st p.gPos p.idx req off) V.gW ri)
        (cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (decide (g.metaAddr = activeHeadMeta p.st g.sc)) a ∨
      US g.sc a ∨ PW g.groupAddr a) (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) m' :=
    (WJ.mono_q837l (fun a h => Or.inl h)).trans_q837l ((Q772.Wrote.w64_q837l Vu (fun j hj => Or.inr (Or.inl ⟨j, hj, rfl⟩)) rU).trans_q837l
      (Q772.Wrote.w64_q837l _ (fun j hj => Or.inr (Or.inr ⟨j, hj, rfl⟩))
        ((Q772.Wrote.w64_q837l (A := fun _ => True) Vu (fun _ _ => trivial) rU).rwN (WJ.rwN rP0))))
  have hP : ∀ a, Win (s false).sp 0x20 a →
      m'.read8 a = (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)).read8 a := by
    intro a hw
    refine W.rd a ?_
    rintro (hj | ⟨j, hj, rfl⟩ | hp)
    · exact c.cjWin V C b hw hj
    · rw [usageA, ctx_off] at hw; exact c.ctxW V b _ (by omega) hw
    · exact ((c.msepW V).1 a (V.pwReg hp)).2.2.1 ((c.win V).2 false a hw).2.2.2
  have h32 := (c.win V).1
  have R := nM_rd (s b) ((s false).sp + 0xffffffffffffffe0#64)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Q772.read64_congr_q837l hP _ (fun i hi => by
      have := win32_set h32 0 (by omega) i hi; rwa [BitVec.add_zero] at this)]
    exact R.1
  · rw [Q772.read64_congr_q837l hP _ (fun i hi => win32_set h32 8 (by omega) i hi)]
    exact R.2.1
  · rw [Q772.read64_congr_q837l hP _ (fun i hi => win32_set h32 16 (by omega) i hi)]
    exact R.2.2.1
  · rw [Q772.read64_congr_q837l hP _ (fun i hi => by
      have := win32_set h32 24 (by omega) i hi; rwa [← add_ofNat_add_q837l _ 16 8] at this)]
    exact R.2.2.2

/-- Path C from `0x100b624`. -/
theorem nzC (J : JPre k env p s g h3 req off) (h48 : g.sc < 48) (hmp : g.mapPages = 0)
    (V : VD p.st p.gPos p.idx g h3 req off) {ri : Nat}
    (C : CI (withUserSlot p.st p.gPos p.idx req off) p.gPos V.gW ri) {FR : BitVec 32} {ai : Nat}
    (hFR : g.metaAddr = activeHeadMeta p.st g.sc → ∀ x ∈ p.st.groups,
      x.metaAddr = cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri → x.freedMask = FR ∧ x.activeIdx = ai) :
    TZ6 k env p s g (fun b => (mJC (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr
        (cPv (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri)
        (activeHeadMeta p.st g.sc) g.sc FR ai).write64
      (usageA g.sc) (p.st.usageByClass.getD g.sc 0#64 - BitVec.ofNat 64 (g.lastIdx + 1))) := by
  obtain ⟨c, -, hfull, -, IH⟩ := J
  intro E S w hE hEx hS w0 w19 wh
  obtain ⟨pg, pidx, preq, poff, K⟩ := V.fk h48 hmp hfull
  have hPE := V.pEq K
  have hpgE : pg ∈ p.st.groups.eraseIdx p.gPos :=
    (mem_erase_iff' GroupDesc.groupId V.hg V.ids).2
      ⟨fun e => V.pgNe K (by rw [e]), V.pgSt K⟩
  have hpF := V.fixOff C K.hpg (by omega) (decide (ri = 0))
  have AZN := fun b => c.azR V b (c.yC V C hfull hFR b
    (p.st.usageByClass.getD g.sc 0#64 - BitVec.ofNat 64 (g.lastIdx + 1))) K
    (List.mem_map.2 ⟨pg, hpgE, hpF⟩)
  have h32 := (c.win V).1
  have hl : p.st.usageByClass.length = 48 := by
    have := V.hsi.2.2.1; rw [V.w] at this; exact this
  have eFR : (withUserSlot p.st p.gPos p.idx req off).freeMetaRing = p.st.freeMetaRing := by rw [V.w]
  refine nzRun (M0 := g.metaAddr) (P := g.groupAddr) (M := pg.metaAddr) hS (c.hlt h32) w19
    (fun b => c.p0C V C FR ai b _) (fun b => (AZN b).1)
    (fun b => by rw [(AZN b).2.2]; exact Q812C.table_read (c.roC V C FR ai b _) hPE.2.2.1)
    (AZN false).2.1 (fun b => c.rPC V C FR ai b _) ?_
  intro T hT
  obtain ⟨u, hu⟩ := Q812CF4.bchoose hT
  have hu48 : (p.st.usageByClass.set g.sc
      (p.st.usageByClass.getD g.sc 0#64 - BitVec.ofNat 64 (g.lastIdx + 1))).length = 48 := by
    rw [List.length_set]; exact hl
  obtain ⟨pPos, hpz, hvac⟩ := V.vacC K C hu48 (hdOf pg pidx poff)
  rw [eFR] at hvac
  have hZ : (innerSt (stC (nxS V pg pidx 2#32) p.gPos g.metaAddr (fakeG V.gW (p.st.nextAllocId + 1) 2#32) ri)
      p.st.freeMetaRing p.st.nextAllocId
      (p.st.usageByClass.set g.sc (p.st.usageByClass.getD g.sc 0#64 - BitVec.ofNat 64 (g.lastIdx + 1)))
      pg.groupId pidx (hdOf pg pidx poff)).groups[pPos]? =
      some (rqG pg.groupId pidx (.free (some (hdOf pg pidx poff)))
        (fixC (cPv (nxS V pg pidx 2#32) (fakeG V.gW (p.st.nextAllocId + 1) 2#32) ri)
          (cN (nxS V pg pidx 2#32) (fakeG V.gW (p.st.nextAllocId + 1) 2#32) ri) (decide (ri = 0))
          (rqG pg.groupId pidx (.userAlloc p.st.nextAllocId 0 0) pg))) := by
    show ((stC (nxS V pg pidx 2#32) p.gPos g.metaAddr (fakeG V.gW (p.st.nextAllocId + 1) 2#32) ri).groups.map _)[pPos]? = _
    rw [List.getElem?_map, hpz]; rfl
  have u31 : ∀ b, u b 31#5 = (s b).regs.read 31 := fun b =>
    ((hu b).2.2.2.2.2 31#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans (wh b 31#5 (by decide) (by decide))
  have hW := fun b => c.w12C V C FR ai b (p.st.usageByClass.getD g.sc 0#64 - BitVec.ofNat 64 (g.lastIdx + 1))
    { s b with mem := ((mJC (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr
        (cPv (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri)
        (activeHeadMeta p.st g.sc) g.sc FR ai).write64 (usageA g.sc)
      (p.st.usageByClass.getD g.sc 0#64 - BitVec.ofNat 64 (g.lastIdx + 1))).write64 g.groupAddr 0#64 } rfl
  have hAT : ∀ b a, (AC (s false).sp g.sc g.metaAddr (cPv (withUserSlot p.st p.gPos p.idx req off) V.gW ri)
        (cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (decide (g.metaAddr = activeHeadMeta p.st g.sc)) a ∨
      PW g.groupAddr a) →
      MFp p.L p.st p.rs p.fl p.stackLo (s b) a ∧ IsRw (s b).mem a ∧ ¬ FrozenStatic a ∧ ¬ InGot a := by
    intro b a h
    rcases h with h | h
    · exact c.acA V C b h
    · exact c.pwA V b h
  have Z := V.zrC hmp pg pidx 2#32 g.metaAddr (fakeG V.gW (p.st.nextAllocId + 1) 2#32) ri p.st.freeMetaRing
    (p.st.usageByClass.set g.sc (p.st.usageByClass.getD g.sc 0#64 - BitVec.ofNat 64 (g.lastIdx + 1)))
    (hdOf pg pidx poff)
  obtain ⟨-, -, -, -, -, -, lm, -⟩ := c.low
  refine nzInner c V h48 IH (E := E) (T := T) (u := u)
    (A := fun _ a => AC (s false).sp g.sc g.metaAddr (cPv (withUserSlot p.st p.gPos p.idx req off) V.gW ri)
        (cN (withUserSlot p.st p.gPos p.idx req off) V.gW ri) (decide (g.metaAddr = activeHeadMeta p.st g.sc)) a ∨
      PW g.groupAddr a) (X0 := pg.metaAddr) (pidx := pidx)
    (pPos := pPos) hE hEx (fun b => (hu b).1) (fun b => (hu b).2.1) (fun b => ?_)
    (fun b => (hu b).2.2.2.2.1) u31 hW (fun b a h => (hAT b a h).2) (fun a hs hw => ?_) hZ rfl hPE.2.1
    hvac (fun b => c.anlC V C FR ai b _ K 2#32 _ (T b) (hu b).1.mem)
    (fun b => c.mbC V C hmp hfull hFR b _ K 2#32 (T b) (hu b).1.mem (hu b).1.os) ?_
  · rw [(hu b).2.2.1, hbN_mod, Nat.mod_eq_of_lt hPE.2.2.2]
  · refine rd_w64_congr (rd_w64_congr (mJC_congr ?_ _ _ _ _ _ _ _) _ _) _ _
    rw [(c.frw V false).rd a hw, (c.frw V true).rd a hw]
    exact lm a hs
  · refine nzAfter c V hE (fun b => (hu b).1) (fun b => ?_) (fun b => (hu b).2.2.2.1)
      (fun b => (hu b).2.2.2.2.1) (fun b j h21 h29 h30 => ?_) hW hAT Z.rt (fun a h => Z.reg h) Z.phys
      Z.ini Z.nid (fun b => c.frC V C FR ai b _)
    · rw [(hu b).2.2.2.2.2 19#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)]
      exact w19 b
    · have h30' : j.toNat ≠ 30 := fun e => h30 (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
      rw [(hu b).2.2.2.2.2 j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) h30']
      exact wh b j h21 h29

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_N38
/-!
# q812 `nontrivial_free` (Brief S): `ChachaPolyCt.ml2_nontrivialFreeOk_v2_dev`

`nz6_all`: the three dequeue paths of the nested branch (`nzE`: on no ring, `nzD`: alone on its
ring, `nzC`: on a ring with others) give `NZ6` for every kernel; `nf_of_nz6` assembles the contract.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

namespace Q812NF

theorem nz6_all_q837l_oai : ∀ k, Arm64Ct.KernelOk k → NZ6 k := by
  intro k hk env p s g h3 req off J h48 hmp V
  have c : NC env p s := J.1
  exact ⟨fun hnx => nzE J h48 hmp V hnx, fun hnm => nzD J h48 hmp V hnm,
    fun ri C xN hxN eN _ _ _ => nzC J h48 hmp V C (fun _ => c.hFRc V C hxN eN)⟩

end Q812NF

open ChachaPolyCt
end

theorem solution : type_of% @Q812NF.nz6_all_q837l_oai := @Q812NF.nz6_all_q837l_oai
