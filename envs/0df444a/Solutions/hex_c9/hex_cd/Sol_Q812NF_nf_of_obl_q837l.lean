-- Prove2me | solution 1 for Q812NF.nf_of_obl_q837l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T16:20:01.233637+00:00
-- url     : https://prove2.me/submissions/6d974e59-d06c-4c56-99c2-911ccd947959

import Std.Tactic.BVDecide
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4
import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2
import Definitions.hex_80.hex_40.Def_Q837L000
import Theorems.hex_20.hex_48.Thm_Arm64Ct_ctCallOut_of_treach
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
import Theorems.hex_12.hex_fa.Thm_Q812L2_SV_cast_q837l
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

theorem isRw_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) (h : IsRw m x) :
    IsRw (m.write8 a v) x := by
  refine ⟨(perm_write8 m a x v).trans h.1, ?_⟩
  by_cases e : x = a
  · subst e
    unfold Mem.metaReadable Mem.write8
    simp only [if_true]
    rcases m.cells x with _ | ⟨_ | ⟨p, w⟩, c⟩ <;> rfl
  · have h2 := h.2
    unfold Mem.metaReadable at h2 ⊢
    unfold Mem.write8
    simp only [if_neg e]
    exact h2

/-- The permissions, VM metadata and bytes `x` of a write elsewhere. -/
theorem vmMeta_write8_ne (m : Memory) (a x : BitVec 64) (v : BitVec 8) (h : x ≠ a) :
    (m.write8 a v).vmMeta x = m.vmMeta x := by
  unfold Mem.vmMeta Mem.write8
  simp only [if_neg h]

theorem code_write8 {m : Memory} {a : BitVec 64} (v : BitVec 8) (h : Code m) (ha : IsRw m a) :
    Code (m.write8 a v) := by
  intro i hi
  have hi' := h i hi
  have ne : 0x1001000#64 + BitVec.ofNat 64 i ≠ a := by
    intro e
    rw [e, ha.1] at hi'
    exact absurd hi'.1 (by decide)
  rw [perm_write8, read8_write8, if_neg ne]
  exact hi'

theorem rwN_write8 {m : Memory} {x : BitVec 64} {n : Nat} (a : BitVec 64) (v : BitVec 8)
    (h : RwN m x n) : RwN (m.write8 a v) x n := fun i hi => isRw_write8 _ _ _ _ (h i hi)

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



theorem rwN_write32 {m : Memory} {x : BitVec 64} {n : Nat} (a : BitVec 64) (v : BitVec 32)
    (h : RwN m x n) : RwN (m.write32 a v) x n := by
  unfold Mem.write32
  exact rwN_write8 _ _ (rwN_write8 _ _ (rwN_write8 _ _ (rwN_write8 _ _ h)))

theorem code_write32 {m : Memory} {a : BitVec 64} (v : BitVec 32) (h : Code m) (ha : RwN m a 4) :
    Code (m.write32 a v) := by
  unfold Mem.write32
  have k : ∀ i, i < 4 → IsRw m (a + BitVec.ofNat 64 i) := ha
  refine code_write8 _ (code_write8 _ (code_write8 _ (code_write8 _ h ?_) ?_) ?_) ?_
  · exact k 0 (by omega)
  · exact isRw_write8 _ _ _ _ (k 1 (by omega))
  · exact isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (k 2 (by omega)))
  · exact isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (k 3 (by omega))))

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

theorem clean_write (a : BitVec 64) (n : Nat) : Clean [.memWrite a n] := by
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

theorem x_stpPre (u : State) (off : BitVec 64) (hal : u.spAligned = true)
    (hw1 : Q772.RwN u.mem (u.sp + off) 8) (hw2 : Q772.RwN u.mem (u.sp + off + 8#64) 8) :
    execInstPure (.stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp off)) u
      = { u with mem := ((u.mem.write64 (u.sp + off) (u.regs.read 29)).write64 (u.sp + off + 8#64)
          (u.regs.read 30)), sp := u.sp + off, pc := u.pc + 4#64 } := by
  have e : evalAddrMode u (.PreIndex .sp off) = (u.sp + off, some (.sp, u.sp + off)) := by
    simp only [evalAddrMode, CpuState.readReg64]
  simp only [execInstPure, execStp, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    hal, e, MemWidth.bytes, Q772.canWrite_rw hw1, Q772.canWrite_rw hw2, Bool.not_true,
    Bool.false_eq_true, if_false, Bool.and_self, Mem.writeSized, CpuState.setMem,
    CpuState.advancePC, CpuState.writeReg64]
  rfl

theorem e_stpPre (u u' : State) (off : BitVec 64) (hd : u.dit = true) (hal : u.spAligned = true)
    (hw1 : Q772.RwN u.mem (u.sp + off) 8) (hw2 : Q772.RwN u.mem (u.sp + off + 8#64) 8) :
    instEffects u u' (.stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp off))
      = [.memWrite (u.sp + off) 8, .memWrite (u.sp + off + 8#64) 8] := by
  have e : (evalAddrMode u (.PreIndex .sp off)).1 = u.sp + off := by
    simp only [evalAddrMode, CpuState.readReg64]
  simp only [instEffects, hd, isDitCovered, if_true, instEffectsBase,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    hal, e, pairMemWidth, MemWidth.bytes, Q772.canWrite_rw hw1, Q772.canWrite_rw hw2,
    Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

theorem x_stp (u : State) (r1 r2 : BitVec 5) (off : BitVec 64) (hal : u.spAligned = true)
    (hw1 : Q772.RwN u.mem (u.sp + off) 8) (hw2 : Q772.RwN u.mem (u.sp + off + 8#64) 8)
    (h1 : (r1 == 31#5) = false) (h2 : (r2 == 31#5) = false) :
    execInstPure (.stp .W64 (.gpr r1) (.gpr r2) (.Offset .sp off)) u
      = { u with mem := ((u.mem.write64 (u.sp + off) (u.regs.read r1)).write64 (u.sp + off + 8#64)
          (u.regs.read r2)), pc := u.pc + 4#64 } := by
  have e : evalAddrMode u (.Offset .sp off) = (u.sp + off, none) := by
    simp only [evalAddrMode, CpuState.readReg64]
  simp only [execInstPure, execStp, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    hal, e, MemWidth.bytes, Q772.canWrite_rw hw1, Q772.canWrite_rw hw2, Bool.not_true,
    Bool.false_eq_true, if_false, Bool.and_self, Mem.writeSized, CpuState.setMem,
    CpuState.advancePC, CpuState.readReg64, h1, h2]

theorem e_stp (u u' : State) (r1 r2 : BitVec 5) (off : BitVec 64) (hd : u.dit = true)
    (hal : u.spAligned = true)
    (hw1 : Q772.RwN u.mem (u.sp + off) 8) (hw2 : Q772.RwN u.mem (u.sp + off + 8#64) 8) :
    instEffects u u' (.stp .W64 (.gpr r1) (.gpr r2) (.Offset .sp off))
      = [.memWrite (u.sp + off) 8, .memWrite (u.sp + off + 8#64) 8] := by
  have e : (evalAddrMode u (.Offset .sp off)).1 = u.sp + off := by
    simp only [evalAddrMode, CpuState.readReg64]
  simp only [instEffects, hd, isDitCovered, if_true, instEffectsBase,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    hal, e, pairMemWidth, MemWidth.bytes, Q772.canWrite_rw hw1, Q772.canWrite_rw hw2,
    Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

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

theorem x_movsp (u : State) :
    execInstPure (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false) u
      = { u with regs := u.regs.write 29 u.sp, pc := u.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]
  rw [addWC_add, BitVec.add_zero]

theorem x_movx (u : State) (d m : BitVec 5) (hd : (d == 31#5) = false)
    (hm : (m == 31#5) = false) :
    execInstPure (.logicalShift .W64 .ORR (.gpr d) .xzr (.gpr m) .LSL 0) u
      = { u with regs := u.regs.write d (u.regs.read m), pc := u.pc + 4#64 } := by
  simp [execInstPure, execLogicalShift, evalLogical, shiftVal, CpuState.readReg,
    CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hm,
    shift64]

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

theorem code_wrote {A : BitVec 64 → Prop} {m m' : Memory} (hc : Q772.Code m) (w : Q772.Wrote A m m')
    (hA : ∀ a, A a → IsRw m a) : Q772.Code m' := by
  intro i hi
  obtain ⟨hp, hr⟩ := hc i hi
  refine ⟨(w.perm _).trans hp, ?_⟩
  rw [w.rd _ ?_]
  · exact hr
  · intro ha
    have := (hA _ ha).1
    rw [hp] at this
    exact absurd this (by decide)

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

theorem c_le32 (x y : BitVec 64) (hx : x.toNat < 2^31) (hy : y.toNat < 2^31) :
    ConditionHolds .LE (fsub32 x y) = decide (x.toNat ≤ y.toNat) := by
  have := c_gt32 x y hx hy
  simp only [ConditionHolds] at this ⊢
  rw [this]; by_cases h : x.toNat ≤ y.toNat <;> simp [h] <;> omega

theorem c_hi32 (x y : BitVec 64) (hx : x.toNat < 2^31) (hy : y.toNat < 2^31) :
    ConditionHolds .HI (fsub32 x y) = decide (y.toNat < x.toNat) := by
  simp only [ConditionHolds, fsub32_c x y (by omega) (by omega), fsub32_z x y hx hy]
  by_cases h : x.toNat = y.toNat
  · simp [h]
  · by_cases h' : y.toNat ≤ x.toNat
    · simp [h, h']; omega
    · simp [h, h']; omega

theorem c_eq64 (x y : BitVec 64) : ConditionHolds .EQ (fsub64 x y) = decide (x = y) := by
  simp only [ConditionHolds, fsub64_z]

theorem c_ne64 (x y : BitVec 64) : ConditionHolds .NE (fsub64 x y) = decide (x ≠ y) := by
  simp only [ConditionHolds, fsub64_z]; simp

theorem c_cs64 (x y : BitVec 64) :
    ConditionHolds .CS (fsub64 x y) = decide (y.toNat ≤ x.toNat) := by
  simp only [ConditionHolds, fsub64_c]

theorem c_ne_log (r : BitVec 64) : ConditionHolds .NE (flog r) = decide (r ≠ 0#64) := by
  simp only [ConditionHolds, flog]
  by_cases h : r = 0#64
  · subst h; rfl
  · simp [h]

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

theorem awc32_add (x y : BitVec 32) : (AddWithCarry32 x y false).1 = x + y := by
  unfold AddWithCarry32; simp; bv_omega
theorem se32 (n : Nat) (h : n < 2^31) : BitVec.signExtend 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false]
  · apply BitVec.eq_of_toNat_eq; simp; omega
  · rw [BitVec.msb_eq_decide]; simp; omega

theorem awc_m16 (x : BitVec 64) : (AddWithCarry64 x 18446744073709551599#64 true).fst = x - 16#64 := by
  unfold AddWithCarry64; simp; bv_omega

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

theorem isReadable_tr {m m' : Memory} (hp : PV m m') {a : BitVec 64} (h : IsReadable m a) :
    IsReadable m' a := by
  unfold IsReadable at *; rw [(hp a).1, metaReadable_eq (hp a).2]; exact h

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

theorem ctxRep_tr {m m' : Memory} (hp : PV m m') {st : MallocngState}
    (hs : ∀ a, HeapStatic a → m'.read8 a = m.read8 a) (h : CtxRep m st) : CtxRep m' st := by
  dsimp only [CtxRep] at h ⊢
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20⟩ := h
  refine ⟨bytesAt_tr hp hs ?_ c1, bytesAt_tr hp hs ?_ c2, bytesAt_tr hp hs ?_ c3,
    bytesAt_tr hp hs ?_ c4, bytesAt_tr hp hs ?_ c5, bytesAt_tr hp hs ?_ c6, bytesAt_tr hp hs ?_ c7,
    bytesAt_tr hp hs ?_ c8, bytesAt_tr hp hs ?_ c9, bytesAt_tr hp hs ?_ c10,
    bytesAt_tr hp hs ?_ c11, fun sc hsc => bytesAt_tr hp hs ?_ (c12 sc hsc),
    fun sc hsc => bytesAt_tr hp hs ?_ (c13 sc hsc), fun sc hsc => bytesAt_tr hp hs ?_ (c14 sc hsc),
    fun sc hsc => bytesAt_tr hp hs ?_ (c15 sc hsc), bytesAt_tr hp hs ?_ c16,
    bytesAt_tr hp hs ?_ c17, bytesAt_tr hp hs ?_ c18, bytesAt_tr hp hs ?_ c19,
    bytesAt_tr hp hs ?_ c20⟩
  all_goals
    intro i hi
    simp only [len_leBytes64_q837l, len_leBytes32_q837l, List.length_cons, List.length_nil,
      List.length_replicate] at hi
    simp only [HeapStatic, InRange, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr]
    bv_omega

theorem inMeta_of {st : MallocngState} (hsi : StateInv st) {ma : MetaAreaDesc}
    (hma : ma ∈ st.metaAreas) {y : Nat} (hy : y < 4096) :
    InMetaArea st (ma.base + BitVec.ofNat 64 y) := by
  refine ⟨ma, hma, ?_⟩
  have := (si_metaAreas hsi ma hma).2.2.2.1
  unfold PURE_USER_VA_LIMIT at this
  unfold InRange; rw [toNat_add_ofNat_q837l _ _ (by omega)]; omega

theorem metaAreaRep_tr {m m' : Memory} (hp : PV m m') {st : MallocngState} (hsi : StateInv st)
    (hmeta : ∀ a, InMetaArea st a → m'.read8 a = m.read8 a) {ma : MetaAreaDesc}
    (hma : ma ∈ st.metaAreas) (h : MetaAreaRep m st.secret ma) : MetaAreaRep m' st.secret ma := by
  have hQ : ∀ y, y < 4096 →
      m'.read8 (ma.base + BitVec.ofNat 64 y) = m.read8 (ma.base + BitVec.ofNat 64 y) :=
    fun y hy => hmeta _ (inMeta_of hsi hma hy)
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨rwAt_tr hp h1, bytesAt_off0 hp _ hQ (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) h2,
    fun hn => bytesAt_off hp _ hQ 8 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) (h3 hn),
    bytesAt_off hp _ hQ 16 (fun i hi => by rw [len_leBytes32_q837l] at hi; omega) h4⟩

theorem freeMetaRep_tr {m m' : Memory} (hp : PV m m') {st : MallocngState} (hsi : StateInv st)
    (hmeta : ∀ a, InMetaArea st a → m'.read8 a = m.read8 a) {x : BitVec 64}
    (hx : x ∈ st.freeMetaRing) {i : Nat} (h : FreeMetaRep m st.freeMetaRing i x) :
    FreeMetaRep m' st.freeMetaRing i x := by
  obtain ⟨_, ma, hma, k, hk, rfl⟩ := si_freeMeta hsi x hx
  have hc := (si_metaAreas hsi ma hma).2.2.2.2
  unfold META_AREA_NSLOTS at hc
  have hQ : ∀ y, y < 4096 →
      m'.read8 (ma.base + BitVec.ofNat 64 y) = m.read8 (ma.base + BitVec.ofNat 64 y) :=
    fun y hy => hmeta _ (inMeta_of hsi hma hy)
  obtain ⟨h1, h2⟩ := h
  rw [add_ofNat_add_q837l] at h2
  refine ⟨bytesAt_off hp _ hQ _ (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) h1, ?_⟩
  rw [add_ofNat_add_q837l]
  exact bytesAt_off hp _ hQ _ (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) h2

/-! ## The `auxv` clauses -/

theorem auxv_clause_tr {m m' : Memory} (C : BitVec 64 → Nat → Prop) (D : Nat → Prop)
    (auxv : BitVec 64) (len : Nat)
    (hlibc : readLe m' (libcAddr + 8#64) 8 = readLe m (libcAddr + 8#64) 8)
    (x1 : readLe m (libcAddr + 8#64) 8 = auxv.toNat)
    (x4 : readLe m (auxv + BitVec.ofNat 64 (16 * len)) 8 = 0)
    (hr : ∀ y, y + 8 ≤ 16 * (len + 1) →
      readLe m' (auxv + BitVec.ofNat 64 y) 8 = readLe m (auxv + BitVec.ofNat 64 y) 8)
    (H : ∀ (auxv : BitVec 64) (k rnd : Nat), readLe m (libcAddr + 8#64) 8 = auxv.toNat →
      (∀ i < k, readLe m (auxv + BitVec.ofNat 64 (16 * i)) 8 ≠ 0) →
      C auxv k ∧ (readLe m (auxv + BitVec.ofNat 64 (16 * k)) 8 = 25 →
        readLe m (auxv + BitVec.ofNat 64 (16 * k + 8)) 8 = rnd → D rnd)) :
    ∀ (auxv : BitVec 64) (k rnd : Nat), readLe m' (libcAddr + 8#64) 8 = auxv.toNat →
      (∀ i < k, readLe m' (auxv + BitVec.ofNat 64 (16 * i)) 8 ≠ 0) →
      C auxv k ∧ (readLe m' (auxv + BitVec.ofNat 64 (16 * k)) 8 = 25 →
        readLe m' (auxv + BitVec.ofNat 64 (16 * k + 8)) 8 = rnd → D rnd) := by
  intro auxv' k rnd h1 h2
  have hav : auxv' = auxv := BitVec.eq_of_toNat_eq (by rw [← h1, hlibc, x1])
  subst hav
  have hk : k ≤ len := by
    refine Nat.le_of_not_lt (fun hlt => h2 len hlt ?_)
    rw [hr _ (by omega)]; exact x4
  have h2' : ∀ i < k, readLe m (auxv' + BitVec.ofNat 64 (16 * i)) 8 ≠ 0 := by
    intro i hi; rw [← hr _ (by omega)]; exact h2 i hi
  obtain ⟨c1, c2⟩ := H auxv' k rnd x1 h2'
  refine ⟨c1, fun h3 h4 => c2 ?_ ?_⟩
  · rw [← hr _ (by omega)]; exact h3
  · rw [← hr _ (by omega)]; exact h4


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

/-! ## Facts of a group -/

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
-- module Solutions.Q837L.Q812.CoreFree3
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
/-!
# q812 `__libc_free` (Brief M): one group replaced

`sU st g idx ns fm N`: group `g` of `st` with slot `idx` set to `ns` and `freed_mask` set to `fm`,
`nextAllocId := N`. `StateInv` carries over when the masks and the new slot meet `GroupWf`'s
clauses (`UH`); `MExtraInv`, `NoEmptyTrimmed`, `MSep`, `mPhys` carry over when the new group is
not empty. The two uses: the fast path's final state (the slot freed, its `freed_mask` bit set)
and `withUserSlot` of the vacated state (the slot handed out again under a fresh id).
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812CF

theorem mem_sU {st : MallocngState} {g : GroupDesc} {idx : Nat} {ns : SlotStatus} {fm : BitVec 32}
    {N : Nat} {y : GroupDesc} (hy : y ∈ (sU st g idx ns fm N).groups) :
    ∃ x ∈ st.groups, uG g.groupId (gU g idx ns fm) x = y :=
  List.mem_map.1 hy

theorem sU_mem {st : MallocngState} {g : GroupDesc} {idx : Nat} {ns : SlotStatus} {fm : BitVec 32}
    {N : Nat} {x : GroupDesc} (hx : x ∈ st.groups) :
    uG g.groupId (gU g idx ns fm) x ∈ (sU st g idx ns fm N).groups :=
  List.mem_map_of_mem hx

theorem map_uG {β : Type} {g : GroupDesc} {idx : Nat} {ns : SlotStatus} {fm : BitVec 32}
    (φ : GroupDesc → β) (hφ : φ (gU g idx ns fm) = φ g) {l : List GroupDesc}
    (hl : ∀ x ∈ l, x.groupId = g.groupId → x = g) :
    (l.map (uG g.groupId (gU g idx ns fm))).map φ = l.map φ := by
  rw [List.map_map]
  refine List.map_congr_left (fun x hx => ?_)
  show φ (uG _ _ x) = φ x
  by_cases h : x.groupId = g.groupId
  · rw [uG_eq h, hl x hx h, hφ]
  · rw [uG_ne h]

section
variable {st : MallocngState} {g : GroupDesc} {idx : Nat} {ns : SlotStatus} {fm : BitVec 32}
  {N : Nat}

theorem UH.ids (U : UH st g idx ns fm N) :
    (sU st g idx ns fm N).groups.map GroupDesc.groupId = st.groups.map GroupDesc.groupId :=
  map_uG _ rfl (fun x hx h => U.eq hx h)

theorem UH.metas (U : UH st g idx ns fm N) :
    (sU st g idx ns fm N).groups.map GroupDesc.metaAddr = st.groups.map GroupDesc.metaAddr :=
  map_uG _ rfl (fun x hx h => U.eq hx h)

theorem same_gU : Same g (gU g idx ns fm) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem same_refl (x : GroupDesc) : Same x x :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem UH.same (U : UH st g idx ns fm N) {x : GroupDesc} (hx : x ∈ st.groups) :
    Same x (uG g.groupId (gU g idx ns fm) x) := by
  by_cases h : x.groupId = g.groupId
  · rw [uG_eq h, U.eq hx h]; exact same_gU
  · rw [uG_ne h]; exact same_refl x

/-- Every group of `st` has its image in the new state, with the same fields. -/
theorem UH.lift (U : UH st g idx ns fm N) {x : GroupDesc} (hx : x ∈ st.groups) :
    ∃ y ∈ (sU st g idx ns fm N).groups, Same x y :=
  ⟨_, sU_mem hx, U.same hx⟩

/-- The slots of a replaced group. -/
theorem UH.slot (U : UH st g idx ns fm N) {x : GroupDesc} (hx : x ∈ st.groups) (j : Nat)
    (hj : j < (uG g.groupId (gU g idx ns fm) x).slots.length) :
    (x = g ∧ j = idx ∧ (uG g.groupId (gU g idx ns fm) x).slots[j] = ns) ∨
    ((uG g.groupId (gU g idx ns fm) x).slots[j] =
        x.slots[j]'(by
          by_cases h : x.groupId = g.groupId
          · rw [uG_eq h] at hj; rw [U.eq hx h]; simpa [gU] using hj
          · rw [uG_ne h] at hj; exact hj) ∧ ¬ (x = g ∧ j = idx)) := by
  by_cases h : x.groupId = g.groupId
  · have e := U.eq hx h
    subst e
    by_cases hji : j = idx
    · subst hji; left; refine ⟨rfl, rfl, ?_⟩
      simp [uG, gU]
    · right
      refine ⟨?_, fun h' => hji h'.2⟩
      simp [uG, gU, List.getElem_set_ne (Ne.symm hji)]
  · right
    refine ⟨by simp only [uG_ne h], fun h' => h (h'.1 ▸ rfl)⟩

theorem UH.len (U : UH st g idx ns fm N) {x : GroupDesc} (hx : x ∈ st.groups) :
    (uG g.groupId (gU g idx ns fm) x).slots.length = x.slots.length := by
  by_cases h : x.groupId = g.groupId
  · rw [uG_eq h, U.eq hx h]; simp [gU]
  · rw [uG_ne h]

theorem UH.sc (U : UH st g idx ns fm N) {x y : GroupDesc} (hxy : Same x y) {j : Nat} {b : Bool}
    {sl : SlotStatus} (h : SC st x j b sl) : SC (sU st g idx ns fm N) y j b sl := by
  have hsa : y.slotAddr j = x.slotAddr j := by unfold GroupDesc.slotAddr; rw [hxy.ga, hxy.str]
  unfold SC at h ⊢
  split at h
  · exact h
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h
    refine ⟨a1, Nat.lt_of_lt_of_le a2 U.hN, a3, by rw [hxy.str]; exact a4,
      fun e => by rw [hxy.sc]; exact a5 e, fun e => by rw [hxy.mp]; rw [hxy.sc] at e; exact a6 e⟩
  · obtain ⟨a1, a2, a3, a4, cg, hcg, c1, c2, c3, c4, c5, c6, c7⟩ := h
    obtain ⟨cg', hcg', S⟩ := U.lift hcg
    refine ⟨a1, by rw [hxy.sc]; exact a2, a3, by rw [hxy.str]; exact a4, cg', hcg',
      by rw [S.gid]; exact c1, by rw [S.sc, hxy.sc]; exact c2, by rw [S.mp]; exact c3,
      by rw [S.ps, hxy.gid]; exact c4, by rw [S.nd, hxy.nd]; exact c5,
      by rw [S.ga, hsa]; exact c6, by rw [S.nb]; exact c7⟩

/-- The bit of the new group at slot `j`. -/
theorem UH.bit (U : UH st g idx ns fm N) {j : Nat} (hj : j ≠ idx) :
    ((g.availMask ||| fm).getLsbD j || decide (g.activeIdx < j)) =
      ((g.availMask ||| g.freedMask).getLsbD j || decide (g.activeIdx < j)) := by
  rw [BitVec.getLsbD_or, BitVec.getLsbD_or, U.fmo j hj]

theorem UH.gwf (U : UH st g idx ns fm N) {x : GroupDesc} (hx : x ∈ st.groups) :
    GroupWf (sU st g idx ns fm N) (uG g.groupId (gU g idx ns fm) x) := by
  have hwf := si_wf U.hsi x hx
  have c23' : ∀ y : GroupDesc, Same x y → (y.sc < 48 → y.activeIdx < y.lastIdx →
      ∀ g2 ∈ (sU st g idx ns fm N).groups, g2.sc = y.sc → g2.activeIdx < g2.lastIdx →
        g2.groupId = y.groupId) := by
    intro y S h1 h2 g2 hg2 h3 h4
    obtain ⟨z, hz, rfl⟩ := mem_sU hg2
    have Sz := U.same hz
    have := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (S.sc ▸ h1)
      (by rw [← S.ai, ← S.li]; exact h2) z hz (by rw [← Sz.sc, h3, S.sc])
      (by rw [← Sz.ai, ← Sz.li]; exact h4)
    rw [Sz.gid, S.gid]; exact this
  by_cases h : x.groupId = g.groupId
  · have e := U.eq hx h
    subst e
    rw [uG_eq h]
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
      c20, c21, c22, c23, c24⟩ := hwf
    refine ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, U.fm4, c15, c16,
      by simp [gU, c17], U.fm1, c19, c20, U.fm2, U.fm3, c23' _ same_gU, ?_⟩
    intro j hj
    show SC _ _ j _ _
    by_cases hji : j = idx
    · subst hji
      have e : (gU x j ns fm).slots[j] = ns := by simp [gU]
      rw [e]; exact U.hns
    · have hj' : j < x.slots.length := by simpa [gU] using hj
      have e : (gU x idx ns fm).slots[j] = x.slots[j]'hj' := by
        simp [gU, List.getElem_set_ne (Ne.symm hji)]
      rw [e]
      show SC _ _ j (((x.availMask ||| fm).getLsbD j) || decide (x.activeIdx < j)) _
      rw [U.bit hji]
      exact U.sc same_gU (sc_of (si_wf U.hsi x hx) j _)
  · rw [uG_ne h]
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
      c20, c21, c22, c23, c24⟩ := hwf
    refine ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
      c20, c21, c22, c23' _ (same_refl x), ?_⟩
    intro j hj
    show SC _ _ j _ _
    exact U.sc (same_refl x) (sc_of (si_wf U.hsi x hx) j hj)

theorem find_uG (U : UH st g idx ns fm N) (i : Nat) :
    fmeta (sU st g idx ns fm N) i = fmeta st i := by
  unfold fmeta
  show (match (st.groups.map (uG g.groupId (gU g idx ns fm))).find? (fun x => x.groupId == i) with
      | some x => x.metaAddr
      | none => 0#64) = _
  rw [List.find?_map]
  have : ((fun x : GroupDesc => x.groupId == i) ∘ uG g.groupId (gU g idx ns fm)) =
      (fun x => x.groupId == i) := by
    funext x
    show ((uG g.groupId (gU g idx ns fm) x).groupId == i) = (x.groupId == i)
    by_cases h : x.groupId = g.groupId
    · rw [uG_eq h, h]; rfl
    · rw [uG_ne h]
  rw [this]
  cases hf : st.groups.find? (fun x => x.groupId == i) with
  | none => rfl
  | some x =>
    have hx := List.mem_of_find?_eq_some hf
    show (uG g.groupId (gU g idx ns fm) x).metaAddr = x.metaAddr
    exact (U.same hx).ma

theorem UH.si (U : UH st g idx ns fm N) : StateInv (sU st g idx ns fm N) := by
  have hsi := U.hsi
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20, c21, c22, c23, c24, c25, c26, c27, c28⟩ := hsi
  refine ⟨c1, c2, c3, c4, c5, c6, ?_, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20,
    by rw [U.ids]; exact c21, by rw [U.metas]; exact c22, by rw [U.metas]; exact c23, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro h0
    have := (c7 h0).2.2.2.2.2.1
    have hg := U.hg
    rw [this] at hg; cases hg
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_sU hy
    exact U.gwf hx
  · intro y hy pid pidx hps
    obtain ⟨x, hx, rfl⟩ := mem_sU hy
    have Sx := U.same hx
    rw [Sx.ps] at hps
    obtain ⟨pg, hpg, hpid, hpi, preq, poff, hpsl⟩ := c25 x hx pid pidx hps
    refine ⟨_, sU_mem hpg, by rw [(U.same hpg).gid]; exact hpid,
      by rw [U.len hpg]; exact hpi, preq, poff, ?_⟩
    rcases U.slot hpg pidx (by rw [U.len hpg]; exact hpi) with ⟨rfl, rfl, -⟩ | ⟨e, -⟩
    · exact absurd hpsl (U.nn _ _ _)
    · rw [e, Sx.gid]; exact hpsl
  · intro sc hsc
    obtain ⟨d1, d2, d3, d4⟩ := c26 sc hsc
    refine ⟨d1, fun i hi => ?_, fun i hi y hy hyi => ?_, fun i hi y hy hyi => ?_⟩
    · obtain ⟨x, hx, h1, h2⟩ := d2 i hi
      have Sx := U.same hx
      exact ⟨_, sU_mem hx, by rw [Sx.gid]; exact h1, by rw [Sx.sc]; exact h2⟩
    · obtain ⟨x, hx, rfl⟩ := mem_sU hy
      have Sx := U.same hx
      rw [Sx.gid] at hyi
      obtain ⟨a1, a2⟩ := d3 i hi x hx hyi
      refine ⟨by rw [Sx.av]; exact a1, ?_⟩
      by_cases h : x.groupId = g.groupId
      · rw [uG_eq h]; rw [U.eq hx h] at a2; exact U.fmr a2
      · rw [uG_ne h]; exact a2
    · obtain ⟨x, hx, rfl⟩ := mem_sU hy
      have Sx := U.same hx
      rw [Sx.gid] at hyi
      have := d4 i hi x hx hyi
      have hl : ((st.activeRings[sc]'hsc).map (fmeta (sU st g idx ns fm N))) =
          ((st.activeRings[sc]'hsc).map (fmeta st)) :=
        List.map_congr_left (fun i _ => find_uG U i)
      show (uG _ _ x).prevMeta =
          ringPrev ((st.activeRings[sc]'hsc).map (fmeta (sU st g idx ns fm N))) i ∧
        (uG _ _ x).nextMeta =
          ringNext ((st.activeRings[sc]'hsc).map (fmeta (sU st g idx ns fm N))) i
      rw [hl, Sx.pm, Sx.nm]
      exact this
  · obtain ⟨d1, d2⟩ := c27
    refine ⟨U.huid, fun y hy h => ?_⟩
    obtain ⟨x, hx, rfl⟩ := mem_sU hy
    have Sx := U.same hx
    have h' : x.sc ≥ 48 ∨ ∀ (hsc : x.sc < st.activeRings.length),
        x.groupId ∉ st.activeRings[x.sc]'hsc := by
      rw [Sx.sc, Sx.gid] at h; exact h
    obtain ⟨a1, a2, a3⟩ := d2 x hx h'
    refine ⟨by rw [Sx.pm]; exact a1, by rw [Sx.nm]; exact a2, fun h48 => ?_⟩
    rw [Sx.sc] at h48
    obtain ⟨b1, b2⟩ := a3 h48
    refine ⟨by rw [Sx.av]; exact b1, ?_⟩
    by_cases hh : x.groupId = g.groupId
    · have e := U.eq hx hh
      subst e
      rw [uG_eq hh]; exact U.fmz h' h48
    · rw [uG_ne hh]; exact b2
  · obtain ⟨d1, d2, d3, d4⟩ := c28
    refine ⟨d1, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩ <;>
      obtain ⟨x, hx, rfl⟩ := mem_sU hy <;> have Sx := U.same hx
    · intro h0; rw [Sx.ai, Sx.li]; exact d2 x hx (Sx.sc ▸ h0)
    · intro h1 h2 h3; rw [Sx.sc, Sx.mp]
      exact d3 x hx (Sx.sc ▸ h1) (Sx.li ▸ h2) (Sx.mp ▸ h3)
    · intro h1; rw [Sx.str]; exact d4 x hx (Sx.sc ▸ h1)

/-! ## `MExtraInv`, `NoEmptyTrimmed`, regions, `mPhys` -/

theorem UH.empty (U : UH st g idx ns fm N) (hne : ¬ GroupEmpty (gU g idx ns fm)) {x : GroupDesc}
    (hx : x ∈ st.groups) (h : GroupEmpty (uG g.groupId (gU g idx ns fm) x)) : GroupEmpty x := by
  by_cases hh : x.groupId = g.groupId
  · rw [uG_eq hh] at h; exact absurd h hne
  · rwa [uG_ne hh] at h

theorem UH.mextra (U : UH st g idx ns fm N) (hne : ¬ GroupEmpty (gU g idx ns fm))
    (h : MExtraInv st) : MExtraInv (sU st g idx ns fm N) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun y hy he => ?_, fun y1 hy1 y2 hy2 he1 he2 hsc => ?_, fun y hy => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := mem_sU hy
    have Sx := U.same hx
    rw [Sx.sc, Sx.mp]; exact h1 x hx (U.empty hne hx he)
  · obtain ⟨x1, hx1, rfl⟩ := mem_sU hy1
    obtain ⟨x2, hx2, rfl⟩ := mem_sU hy2
    have S1 := U.same hx1
    have S2 := U.same hx2
    rw [S1.gid, S2.gid]
    exact h2 x1 hx1 x2 hx2 (U.empty hne hx1 he1) (U.empty hne hx2 he2) (by rw [← S1.sc, ← S2.sc, hsc])
  · obtain ⟨x, hx, rfl⟩ := mem_sU hy
    have Sx := U.same hx
    rw [Sx.sc, Sx.mp]; exact h3 x hx

theorem UH.net (U : UH st g idx ns fm N) (hne : ¬ GroupEmpty (gU g idx ns fm))
    (h : NoEmptyTrimmed st) : NoEmptyTrimmed (sU st g idx ns fm N) := by
  intro y hy ht he
  obtain ⟨x, hx, rfl⟩ := mem_sU hy
  have Sx := U.same hx
  refine h x hx ?_ (U.empty hne hx he)
  obtain ⟨t1, t2, t3, t4⟩ := ht
  exact ⟨Sx.sc ▸ t1, Sx.li ▸ t2, Sx.mp ▸ t3, by rw [← Sx.mp, ← Sx.sc]; exact t4⟩

end

end Q812CF
end

section
-- module Solutions.Q837L.Q812.CoreFree4
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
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

theorem bit_toNat {idx : Nat} (h : idx < 32) : (1#32 <<< idx).toNat = 2 ^ idx := by
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 32), Nat.one_mul]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) h)

theorem bit_get {idx : Nat} (j : Nat) (h : idx < 32) :
    (1#32 <<< idx).getLsbD j = decide (j = idx) := by
  simp only [BitVec.getLsbD_shiftLeft]
  by_cases hj : j = idx
  · subst hj; simp; omega
  · simp [hj]; omega

section
variable {st : MallocngState} {g : GroupDesc} {idx aid r0 off : Nat}

theorem VS.wf (V : VS st g idx aid r0 off) : GroupWf st g := si_wf V.hsi g V.hg

theorem VS.sl (V : VS st g idx aid r0 off) :
    ((g.availMask ||| g.freedMask).getLsbD idx || decide (g.activeIdx < idx)) = false ∧
      aid < st.nextAllocId ∧ off ≤ 255 ∧ 16 * off + r0 + 4 ≤ g.stride ∧
      (MMAP_THRESHOLD ≤ r0 → g.sc = MMAP_SC) ∧
      (g.sc = MMAP_SC → (g.mapPages * 4096) - (16 + 16 * off + r0 + 4) < 4096) := by
  have := wf_slot V.wf idx V.hidx
  rw [V.hs] at this
  exact this

theorem VS.bits (V : VS st g idx aid r0 off) :
    g.availMask.getLsbD idx = false ∧ g.freedMask.getLsbD idx = false ∧ idx ≤ g.activeIdx := by
  have h := V.sl.1
  simp only [Bool.or_eq_false_iff, BitVec.getLsbD_or, decide_eq_false_iff_not] at h
  exact ⟨h.1.1, h.1.2, by omega⟩

theorem VS.idx32 (V : VS st g idx aid r0 off) : idx < 32 := by
  have := V.wf.2.2.2.2.2.1
  have := V.wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have := V.hidx
  omega

theorem VS.nn (V : VS st g idx aid r0 off) : ∀ c p o, g.slots[idx]'V.hidx ≠ .nestedGroup c p o := by
  intro c p o h; rw [V.hs] at h; cases h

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

theorem filterMap_set_none {α β : Type} (φ : α → Option β) {y : α} (hy : φ y = none) :
    ∀ (M : List α) (i : Nat), ((M.set i y).filterMap φ).Sublist (M.filterMap φ)
  | [], _ => by simp
  | x :: l, 0 => by
    simp only [List.set_cons_zero, List.filterMap_cons, hy]
    cases φ x with
    | none => exact List.Sublist.refl _
    | some w => exact List.Sublist.cons _ (List.Sublist.refl _)
  | x :: l, i + 1 => by
    simp only [List.set_cons_succ, List.filterMap_cons]
    cases φ x with
    | none => exact filterMap_set_none φ hy l i
    | some w => exact (filterMap_set_none φ hy l i).cons_cons _

theorem flatMap_sub {α β : Type} (f : α → α) (φ : α → List β) :
    ∀ (l : List α), (∀ x ∈ l, (φ (f x)).Sublist (φ x)) → ((l.map f).flatMap φ).Sublist (l.flatMap φ)
  | [], _ => List.Sublist.refl _
  | x :: l, h => by
    simp only [List.map_cons, List.flatMap_cons]
    exact List.Sublist.append (h x (by simp)) (flatMap_sub f φ l (fun y hy => h y (by simp [hy])))

/-- The new state's ids when slot `idx` becomes free. -/
theorem uids_free (V : VS st g idx aid r0 off) (h3 : BitVec 8 × BitVec 16) (fm : BitVec 32)
    (N : Nat) : ((sU st g idx (.free (some h3)) fm N).groups.flatMap userAllocIds).Nodup := by
  obtain ⟨d1, -⟩ := V.hsi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine List.Nodup.sublist (flatMap_sub _ _ _ (fun x hx => ?_)) d1
  by_cases h : x.groupId = g.groupId
  · rw [uG_eq h, nodup_map_inj (si_ids V.hsi) hx V.hg h]
    exact filterMap_set_none _ rfl _ _
  · rw [uG_ne h]; exact List.Sublist.refl _

/-! ## The two replacements -/

theorem fm_get (fm : BitVec 32) {idx : Nat} (h : idx < 32) (j : Nat) :
    (fm ||| 1#32 <<< idx).getLsbD j = (fm.getLsbD j || decide (j = idx)) := by
  rw [BitVec.getLsbD_or, bit_get j h]

end

end Q812CF
end

section
-- module Solutions.Q837L.Q812.ReallocFlags
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
/-!
# q812 `__libc_realloc`: flag and instruction lemmas

Condition flags of `subs`/`cmp` (`AddWithCarry` with the second operand inverted and carry in
set) in terms of the operands' natural values, and closed forms of `execInstPure` for some of
the register-only instructions of `__libc_realloc` (0x100cd24–0x100d114). Building blocks for the
lockstep proof of `minv_reallocOk_v2`.
-/

open Arm64 ChachaPolyCt

namespace Q812Re

theorem awc64_res (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).1 = x - y := by
  simp only [AddWithCarry64, if_true]
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt; have hy := y.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat,
    BitVec.truncate_eq_setWidth, BitVec.toNat_sub]
  omega

theorem awc64_z (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).2.z = decide (x = y) := by
  have h := awc64_res x y
  simp only [AddWithCarry64, if_true] at h ⊢
  rw [h]
  by_cases e : x = y
  · subst e; simp
  · simp only [decide_eq_false e]
    rw [beq_eq_false_iff_ne]
    intro h0
    apply e
    have := congrArg BitVec.toNat h0
    have hx := x.isLt; have hy := y.isLt
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at this
    apply BitVec.eq_of_toNat_eq
    omega

theorem x_cmp64 (u : State) (n m : BitVec 5) (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr m) .LSL 0) u
      = { u with pstate := (AddWithCarry64 (u.regs.read n) (~~~(u.regs.read m)) true).2, pc := u.pc + 4#64 } := by
  simp [execInstPure, execAddSubShift, evalAddSub, shiftVal, shift64, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, CpuState.setPState, hn, hm]

theorem c_ne64 (x y : BitVec 64) :
    ConditionHolds .NE (AddWithCarry64 x (~~~y) true).2 = !decide (x = y) := by
  simp only [ConditionHolds, awc64_z]

end Q812Re
end

section
-- module Solutions.Q837L.Q812.ReallocQb
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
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

theorem w32_rd (m : Memory) (a : BitVec 64) (v : BitVec 32) (k : Nat) (hk : k < 4) :
    (m.write32 a v).read8 (a + BitVec.ofNat 64 k) = (leBytes32 v)[k]'(by simp [leBytes32]; omega) := by
  unfold Mem.write32
  simp only
  rcases k with _ | _ | _ | _ | k
  · simp [Q772.read8_write8, leBytes32]
  · simp [Q772.read8_write8, leBytes32]
  · simp [Q772.read8_write8, leBytes32]
  · simp [Q772.read8_write8, leBytes32]
  · omega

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

theorem two_shl (last : Nat) (hl : last < 32) :
    ((2#32 <<< last) - 1#32).toNat = 2 ^ (last + 1) - 1 := by
  have h2 : (2#32 <<< last).toNat = 2 ^ (last + 1) % 2 ^ 32 := by
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [show (2 % 2 ^ 32) = 2 from rfl, ← Nat.pow_succ']
  by_cases h31 : last = 31
  · subst h31
    rw [BitVec.toNat_sub, h2]; rfl
  · rw [BitVec.toNat_sub, h2, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))]
    have : 2 ≤ 2 ^ (last + 1) := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (last + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have : 2 ^ (last + 1) < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) (by omega)
    have e1 : (1#32).toNat = 1 := rfl
    rw [e1, show 2 ^ 32 - 1 + 2 ^ (last + 1) = (2 ^ (last + 1) - 1) + 2 ^ 32 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem mask_full (x : BitVec 32) (last idx : Nat) (hl : last < 32) (hi : idx ≤ last)
    (hx : x.toNat < 2 ^ (last + 1)) (hb : ∀ j, j ≤ last → j ≠ idx → x.getLsbD j = true)
    (h0 : x.getLsbD idx = false) : 1#32 <<< idx + x = (2#32 <<< last) - 1#32 := by
  have i32 : idx < 32 := by omega
  have hand : (1#32 <<< idx) &&& x = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [BitVec.getLsbD_and, bit_get j i32, BitVec.getLsbD_zero]
    by_cases e : j = idx
    · subst e; rw [h0]; simp
    · simp [e]
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ hand]
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [BitVec.getLsbD_or, bit_get j i32, ← BitVec.testBit_toNat ((2#32 <<< last) - 1#32),
    two_shl last hl, Nat.testBit_two_pow_sub_one]
  by_cases hj' : j ≤ last
  · rw [decide_eq_true (show j < last + 1 by omega)]
    by_cases e : j = idx
    · simp [e]
    · rw [hb j hj' e]; simp
  · rw [decide_eq_false (show ¬ j < last + 1 by omega), decide_eq_false (show j ≠ idx by omega)]
    rw [← BitVec.testBit_toNat, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx
      (Nat.pow_le_pow_right (by decide) (by omega)))]
    rfl

section
variable {st : MallocngState} {g : GroupDesc} {idx aid r0 off : Nat}

/-- The code's test that the group stays non-empty. -/
theorem VS.notEmpty (V : VS st g idx aid r0 off) (ns : SlotStatus) (fm : BitVec 32)
    (hne : 1#32 <<< idx + (g.availMask ||| g.freedMask) ≠ (2#32 <<< g.lastIdx) - 1#32) :
    ¬ GroupEmpty (gU g idx ns fm) := by
  intro hE
  have hwf := V.wf
  obtain ⟨_, _, _, _, _, c6, c7, _, _, _, _, _, _, _, _, _, c17, c18, _, c20, c21, c22, _, _⟩ := hwf
  have hidx := V.hidx
  obtain ⟨ba, bf, -⟩ := V.bits
  apply hne
  refine mask_full _ g.lastIdx idx c6 (by omega) ?_ (fun j hj hji => ?_) ?_
  · rw [BitVec.toNat_or]; exact Nat.or_lt_two_pow c20 c21
  · have hjl : j < g.slots.length := by omega
    have hmem : g.slots[j] ∈ (gU g idx ns fm).slots := by
      simp only [gU]
      rw [List.mem_iff_getElem]
      exact ⟨j, by simp; omega, by simp [List.getElem_set, Ne.symm hji]⟩
    obtain ⟨h, hh⟩ := hE _ hmem
    have hs := wf_slot V.wf j hjl
    rw [hh] at hs
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hs
    rcases hs with hs | hs
    · exact hs
    · rw [BitVec.getLsbD_or, c22 j hs (by omega)]; simp
  · rw [BitVec.getLsbD_or, ba, bf]; rfl

end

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

theorem fw_eq (M : BitVec 64) (i : Nat) : M + 28#64 + BitVec.ofNat 64 i = M + BitVec.ofNat 64 (28 + i) :=
  add_ofNat_add_q837l M 28 i

section
variable {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {g : GroupDesc}

theorem fw_meta (hsi : StateInv st) (hg : g ∈ st.groups) {a : BitVec 64} (h : FW g.metaAddr a) :
    InMetaArea st a := by
  obtain ⟨i, hi, rfl⟩ := h
  rw [fw_eq]; exact metaIn hsi hg (by omega)

theorem fw_img (hsi : StateInv st) (hsep : MSep env st rs) (hg : g ∈ st.groups) {a : BitVec 64}
    (h : FW g.metaAddr a) : ¬ InImage a :=
  (hsep.1 a (Or.inr (Or.inl (fw_meta hsi hg h)))).2.2.2

theorem fw_fp (hsi : StateInv st) (hsep : MSep env st rs) (hg : g ∈ st.groups) {x : GroupDesc}
    (hx : x ∈ st.groups) {a : BitVec 64} (hfp : InFp x a) : ¬ FW g.metaAddr a := by
  intro h
  have htop := fp_top hsi _ x hx (Nat.lt_succ_self _) hfp
  have h3 := hsep.2.2.1 _ htop
  rcases hsep.2.2.2.2.2.1 _ (fw_meta hsi hg h) with h' | h'
  · exact h3.1 h'
  · exact h3.2 h'

theorem fw_fpY (hsi : StateInv st) (hsep : MSep env st rs) (hg : g ∈ st.groups) {x : GroupDesc}
    (hx : x ∈ st.groups) {y : Nat} (hy : y < fpLen x) :
    ¬ FW g.metaAddr (x.groupAddr + BitVec.ofNat 64 y) := by
  have Fx := gfacts (si_wf hsi x hx)
  refine fw_fp hsi hsep hg hx ?_
  have := Fx.bound
  unfold InFp InRange; rw [toNat_add_ofNat_q837l _ _ (by omega)]; omega

theorem fw_other (hsi : StateInv st) (hg : g ∈ st.groups) {x : GroupDesc} (hx : x ∈ st.groups)
    (hne : x ≠ g) {y : Nat} (hy : y < 40) : ¬ FW g.metaAddr (x.metaAddr + BitVec.ofNat 64 y) := by
  rintro ⟨i, hi, he⟩
  rw [fw_eq] at he
  obtain ⟨B, k, hB, hT, hk, hM⟩ := metaForm hsi hx
  obtain ⟨B', k', hB', hT', hk', hM'⟩ := metaForm hsi hg
  rw [hM, hM'] at he
  have e := (slot_eq hB hB' hT hT' hk hk' hy (by omega) he).2
  rw [← hM, ← hM'] at e
  have hnd : (st.groups.map GroupDesc.metaAddr).Nodup := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hsi
    exact h
  exact hne (nodup_map_inj hnd hx hg e)

theorem fw_self (hsi : StateInv st) (hg : g ∈ st.groups) {y : Nat} (hy : y < 40)
    (hy' : y < 28 ∨ 32 ≤ y) : ¬ FW g.metaAddr (g.metaAddr + BitVec.ofNat 64 y) := by
  rintro ⟨i, hi, he⟩
  rw [fw_eq] at he
  obtain ⟨B, k, hB, hT, hk, hM⟩ := metaForm hsi hg
  rw [hM, add_ofNat_add_q837l, add_ofNat_add_q837l] at he
  have := pg_eq hB hB hT hT (by omega) (by omega) he
  omega

theorem fw_free (hsi : StateInv st) (hg : g ∈ st.groups) {x : BitVec 64}
    (hx : x ∈ st.freeMetaRing) {y : Nat} (hy : y < 16) : ¬ FW g.metaAddr (x + BitVec.ofNat 64 y) := by
  rintro ⟨i, hi, he⟩
  rw [fw_eq] at he
  obtain ⟨B, k, hB, hT, hk, rfl⟩ := freeForm hsi hx
  obtain ⟨B', k', hB', hT', hk', hM⟩ := metaForm hsi hg
  rw [hM] at he
  have := (slot_eq hB hB' hT hT' hk hk' (by omega) (by omega) he).1
  omega

theorem fw_hdr (hsi : StateInv st) (hg : g ∈ st.groups) {ma : MetaAreaDesc}
    (hma : ma ∈ st.metaAreas) {y : Nat} (hy : y < 24) :
    ¬ FW g.metaAddr (ma.base + BitVec.ofNat 64 y) := by
  rintro ⟨i, hi, he⟩
  rw [fw_eq] at he
  obtain ⟨B, k, hB, hT, hk, hM⟩ := metaForm hsi hg
  have hc' := si_metaAreas hsi ma hma
  unfold PURE_USER_VA_LIMIT at hc'
  rw [hM, add_ofNat_add_q837l] at he
  have := pg_eq hc'.2.1 hB hc'.2.2.2.1 hT (by omega) (by omega) he
  omega

end

theorem w32_rd' (m : Memory) (a : BitVec 64) (v : BitVec 32) (k : Nat) (hk : k < 4) :
    (m.write32 a v).read8 (a + BitVec.ofNat 64 k) = (leBytes32 v)[k]'(by simp [leBytes32]; omega) :=
  w32_rd m a v k hk

section
variable {env : HeapEnv} {st : MallocngState} {rs : List (BitVec 64 × Nat)} {g : GroupDesc}
  {idx : Nat} {ns : SlotStatus} {fm : BitVec 32} {N : Nat}

theorem ah_sU (fm' : BitVec 32) (sc : Nat) :
    activeHeadMeta (sU st g idx ns fm N) sc = activeHeadMeta (sU st g idx ns fm' N) sc := by
  unfold activeHeadMeta
  show (match (st.activeRings.getD sc []).head? with
    | none => 0#64
    | some i => match (st.groups.map (uG g.groupId (gU g idx ns fm))).find?
        (fun (x : GroupDesc) => x.groupId == i) with
      | some x => x.metaAddr
      | none => 0#64) = (match (st.activeRings.getD sc []).head? with
    | none => 0#64
    | some i => match (st.groups.map (uG g.groupId (gU g idx ns fm'))).find?
        (fun (x : GroupDesc) => x.groupId == i) with
      | some x => x.metaAddr
      | none => 0#64)
  cases (st.activeRings.getD sc []).head? with
  | none => rfl
  | some i =>
    simp only
    rw [List.find?_map, List.find?_map]
    have e : ((fun x : GroupDesc => x.groupId == i) ∘ uG g.groupId (gU g idx ns fm)) =
        ((fun x : GroupDesc => x.groupId == i) ∘ uG g.groupId (gU g idx ns fm')) := by
      funext x; simp only [Function.comp, uG]; split <;> rfl
    rw [e]
    cases st.groups.find? ((fun x : GroupDesc => x.groupId == i) ∘ uG g.groupId (gU g idx ns fm')) with
    | none => rfl
    | some x => simp only [Option.map_some, uG]; split <;> rfl

theorem ctx_sU (fm' : BitVec 32) {m : Memory} (h : CtxRep m (sU st g idx ns fm' N)) :
    CtxRep m (sU st g idx ns fm N) := by
  dsimp only [CtxRep] at h ⊢
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20⟩ := h
  exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11,
    fun sc hsc => by rw [ah_sU fm' sc]; exact c12 sc hsc, c13, c14, c15, c16, c17, c18, c19, c20⟩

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

/-- `MRep` after the `freed_mask` store. -/
theorem mrepF (hsi : StateInv st) (hsep : MSep env st rs) (hg : g ∈ st.groups)
    (hns : slotInt ns = none) {s1 s2 : State} (h1 : MRep s1 (sU st g idx ns g.freedMask N))
    (hm : s2.mem = s1.mem.write32 (g.metaAddr + 28#64) fm) (hb : s2.os.brk = s1.os.brk)
    (hbs : s2.os.brkStart = s1.os.brkStart) :
    MRep s2 (sU st g idx ns fm N) := by
  have hgr0 := h1.2.2.2.1 _ (sU_mem (N := N) (fm := g.freedMask) (ns := ns) (idx := idx) hg)
  rw [uG_eq rfl] at hgr0
  have hrw : Q772.RwN s1.mem (g.metaAddr + 28#64) 4 := by
    have h5 := hgr0.2.2.2.2.1
    intro i hi
    have := (h5 i (by simp [leBytes32]; omega)).1
    exact this
  have W : Q772.Wrote (FW g.metaAddr) s1.mem s2.mem := by
    rw [hm]; exact Q772.Wrote.w32 _ (fun i hi => ⟨i, hi, rfl⟩) hrw
  have hp : PV s1.mem s2.mem := fun a => ⟨W.perm a, W.vm a⟩
  obtain ⟨hctx, hmas, hfree, hgroups, hav, hb1, hb2⟩ := h1
  refine ⟨ctx_sU g.freedMask (ctxRep_tr hp (fun a ha => W.rd a (fun h => fw_img hsi hsep hg h (heapStatic_image ha))) hctx),
    fun ma hma => ?_, fun i hi => ?_, fun y hy => ?_, fun i hi => by rw [(hp _).1]; exact hav i hi,
    by rw [hb]; exact hb1, by rw [hbs]; exact hb2⟩
  · obtain ⟨m1, m2, m3, m4⟩ := hmas ma hma
    have hQ : ∀ y, y < 24 →
        s2.mem.read8 (ma.base + BitVec.ofNat 64 y) = s1.mem.read8 (ma.base + BitVec.ofNat 64 y) :=
      fun y hy => W.rd _ (fw_hdr hsi hg hma hy)
    exact ⟨rwAt_tr hp m1, bytesAt_off0 hp _ hQ (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) m2,
      fun hn => bytesAt_off hp _ hQ 8 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) (m3 hn),
      bytesAt_off hp _ hQ 16 (fun i hi => by rw [len_leBytes32_q837l] at hi; omega) m4⟩
  · have hx : st.freeMetaRing[i] ∈ st.freeMetaRing := List.getElem_mem hi
    obtain ⟨f1, f2⟩ := hfree i hi
    have hQ : ∀ y, y < 16 → s2.mem.read8 (st.freeMetaRing[i] + BitVec.ofNat 64 y) =
        s1.mem.read8 (st.freeMetaRing[i] + BitVec.ofNat 64 y) :=
      fun y hy => W.rd _ (fw_free hsi hg hx hy)
    refine ⟨bytesAt_off0 hp _ hQ (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) f1, ?_⟩
    have f2' : BytesAt s1.mem (st.freeMetaRing[i] + BitVec.ofNat 64 8)
        (leBytes64 (ringNext st.freeMetaRing i)) := f2
    exact bytesAt_off hp _ hQ 8 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) f2'
  · obtain ⟨x, hx, rfl⟩ := mem_sU hy
    have Fx := gfacts (si_wf hsi x hx)
    by_cases hxg : x.groupId = g.groupId
    · have := nodup_map_inj (si_ids hsi) hx hg hxg
      subst this
      rw [uG_eq rfl]
      have hg0 := hgroups _ (sU_mem (N := N) (fm := x.freedMask) (ns := ns) (idx := idx) hx)
      rw [uG_eq rfl] at hg0
      have hbF : ∀ y, y < fpLen x → s2.mem.read8 (x.groupAddr + BitVec.ofNat 64 y) =
          s1.mem.read8 (x.groupAddr + BitVec.ofNat 64 y) :=
        fun y hy => W.rd _ (fw_fpY hsi hsep hg hx hy)
      have hmF : ∀ y, (y < 40 ∧ (y < 28 ∨ 32 ≤ y)) →
          s2.mem.read8 (x.metaAddr + BitVec.ofNat 64 y) = s1.mem.read8 (x.metaAddr + BitVec.ofNat 64 y) :=
        fun y hy => W.rd _ (fw_self hsi hg hy.1 hy.2)
      have hfp := Fx.fp
      have hS := Fx.stride
      dsimp only [GroupRep] at hg0 ⊢
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hg0
      have hb' : ∀ y, y < fpLen x → s2.mem.read8 (x.groupAddr + BitVec.ofNat 64 y) =
          s1.mem.read8 (x.groupAddr + BitVec.ofNat 64 y) := hbF
      refine ⟨bytesAt_off0 hp _ hmF (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) h1,
        bytesAt_off hp _ hmF 8 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) h2,
        bytesAt_off hp _ hmF 16 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) h3,
        bytesAt_off hp _ hmF 24 (fun i hi => by rw [len_leBytes32_q837l] at hi; omega) h4, ?_,
        bytesAt_off hp _ hmF 32 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) h6,
        bytesAt_off0 hp _ (Q := fun y => y < fpLen x) hb' (fun i hi => by
          rw [len_leBytes64_q837l] at hi; omega) h7,
        isRw_tr hp h8, by
          show s2.mem.read8 (x.groupAddr + 8#64) &&& 31#8 = BitVec.ofNat 8 (x.activeIdx % 32)
          rw [hb' 8 (by omega)]; exact h9, rwAt_tr hp h10, fun j hj => ?_, ?_, ?_⟩
      · intro i hi
        simp only [len_leBytes32_q837l] at hi
        refine ⟨W.isRw_q837l (h5 i (by simp [len_leBytes32_q837l]; omega)).1, ?_⟩
        show s2.mem.read8 (x.metaAddr + 28#64 + BitVec.ofNat 64 i) = _
        rw [hm, w32_rd' _ _ _ _ hi]; rfl
      · have F' := gfacts_gU Fx hns (idx := idx) x.freedMask
        have hj' : j < x.slots.length := by simpa [gU] using hj
        exact slotRep_tr hp F' hj (fun y hy => hb' y (by
          obtain ⟨y1, y2, -⟩ := hy
          have y2' : y < 12 + j * x.stride + x.stride := y2
          have := mul_succ_le (S := x.stride) (show j < x.lastIdx + 1 by have := Fx.len; omega)
          omega)) (h11 j hj)
      · intro hpos
        obtain ⟨e1, e2⟩ := h12 hpos
        refine ⟨bytesAt_off hp _ (Q := fun y => y < fpLen x) hb' _ (fun i hi => ?_) e1, rwAt_tr hp e2⟩
        simp at hi; subst hi
        have := Fx.top hpos
        show 12 + (x.lastIdx + 1) * x.stride + 0 < fpLen x
        omega
      · intro h0 hlt
        refine bytesAt_off hp _ (Q := fun y => y < fpLen x) hb' _ (fun i hi => ?_) (h13 h0 hlt)
        simp at hi; subst hi
        have : fpLen x = x.nestedBytes := by unfold fpLen; simp [show x.mapPages = 0 from h0]
        have hlt' : 12 + (x.lastIdx + 1) * x.stride < x.nestedBytes := hlt
        show 12 + (x.lastIdx + 1) * x.stride + 0 < fpLen x
        omega
    · rw [uG_ne hxg]
      have hne : x ≠ g := fun h => hxg (h ▸ rfl)
      have hg0 := hgroups _ (sU_mem (N := N) (fm := g.freedMask) (ns := ns) (idx := idx) hx)
      rw [uG_ne hxg] at hg0
      exact groupRep_tr hp Fx (fun y hy _ => W.rd _ (fw_fpY hsi hsep hg hx hy))
        (fun y hy => W.rd _ (fw_other hsi hg hx hne hy)) hg0

end

end Q812CF
end

section
-- module Solutions.Q837L.Q812.Extra4
/-!
# q812: generic facts about `MInv_v4` and `AvailNotLazy`

Transfers between `MInv_v4`/`MInvZ_v4` and `MInv_v3`/`MInvZ_v3`, and preservation of `AvailNotLazy`
under memory changes that keep VM metadata (or only clear `lazyFree`), under `HeapFrame`, and under
pure-state changes that keep `availMetaAreas` and `availMetaAreaBrk`.
-/

open ChachaPolyCt Arm64 Mng

namespace Q812X4

/-! ## Unpacking and packing -/

/-! ## `isLazyFree` is a function of `vmMeta` -/

theorem isLazyFree_eq (m : Memory) (a : BitVec 64) :
    m.isLazyFree a = match m.vmMeta a with
      | some v => v.lazyFree
      | none => false := by
  unfold Mem.isLazyFree Mem.vmMeta
  rcases m.cells a with _ | ⟨_ | ⟨p, v⟩, x⟩ <;> rfl

theorem isLazyFree_congr {m m' : Memory} {a : BitVec 64} (h : m'.vmMeta a = m.vmMeta a) :
    m'.isLazyFree a = m.isLazyFree a := by
  rw [isLazyFree_eq, isLazyFree_eq, h]

/-! ## `AvailNotLazy` under memory changes -/

/-- `AvailNotLazy` under a memory change that sets no byte lazily freed. -/
theorem availNotLazy_mono {s s' : State} {st : MallocngState} (hy : AvailNotLazy s st)
    (hm : ∀ a, s.mem.isLazyFree a = false → s'.mem.isLazyFree a = false) :
    AvailNotLazy s' st :=
  fun i hi => hm _ (hy i hi)

/-- `AvailNotLazy` under a memory change keeping `isLazyFree`. -/
theorem availNotLazy_mem {s s' : State} {st : MallocngState} (hy : AvailNotLazy s st)
    (hm : ∀ a, s'.mem.isLazyFree a = s.mem.isLazyFree a) : AvailNotLazy s' st :=
  availNotLazy_mono hy (fun a h => (hm a).trans h)

/-- `AvailNotLazy` under a memory change keeping VM metadata. -/
theorem availNotLazy_vm {s s' : State} {st : MallocngState} (hy : AvailNotLazy s st)
    (hv : ∀ a, s'.mem.vmMeta a = s.mem.vmMeta a) : AvailNotLazy s' st :=
  availNotLazy_mem hy (fun a => isLazyFree_congr (hv a))

/-- `AvailNotLazy` under a memory change keeping permissions and VM metadata. -/
theorem availNotLazy_pv {s s' : State} {st : MallocngState} (hy : AvailNotLazy s st)
    (hpv : ∀ a, s'.mem.perm a = s.mem.perm a ∧ s'.mem.vmMeta a = s.mem.vmMeta a) :
    AvailNotLazy s' st :=
  availNotLazy_vm hy (fun a => (hpv a).2)

/-! ## `AvailNotLazy` under pure-state changes -/

/-- `AvailNotLazy` for a new pure state with the same uncarved `meta_area` pages. -/
theorem availNotLazy_pure {s : State} {st st' : MallocngState} (hy : AvailNotLazy s st)
    (haa : st'.availMetaAreas = st.availMetaAreas)
    (hab : st'.availMetaAreaBrk = st.availMetaAreaBrk) : AvailNotLazy s st' := by
  intro i hi
  rw [hab]; rw [haa] at hi; exact hy i hi

end Q812X4
end

section
-- module Solutions.Q837L.Q812.L2Bridge
/-!
# q812 level 2: the bridge between `MInv_v3` and the level-2 view (Brief K, items 1, 2, 4)

1. `minv_to_l2` / `l2_to_minv`: `MInv_v3 env L R b n t s` is exactly
   `∃ st rs, StateInv st ∧ MExtraInv st ∧ NoEmptyTrimmed st ∧ MBody env L st rs [] s ∧ MAcct …`.
2. The run transfer: `heapFrame_of_lowEq` (two runs agreeing outside secrets that lie in live
   bytes and `others` are a `HeapFrame` of each other), `mbody_frame`, `macct_frame`,
   `stateInv`-side facts unchanged; packaged as `mbody_lowEq`, `macct_lowEq`, `minv_lowEq`.
3. Footprints: `mfp_heapCallFp` (`MFp ⊆ HeapCallFp`), `mfp_live` (live bytes are never in
   `MFp`, so an internal call keeps their permissions and bytes), `mfp_nested` (an inner call's
   footprint inside an outer call's, given that the inner state's new regions were unmapped at the
   outer entry), and `MemFrame`/`PermKept` composition.
-/

open ChachaPolyCt Arm64 Mng

set_option linter.unusedVariables false

namespace Q812L2

/-! ## 1. `MInv_v3` and `MBody` -/

/-! ## 2. The run transfer -/

open Q812Fr2 in
/-- `MBody` is kept by a `HeapFrame` (same pure state, reservations and `meta` slots in flight):
every conjunct reads only permissions, VM metadata, `os.brk`/`os.brkStart` and bytes outside the
live blocks and `others` (allocator regions, the allocator's statics, `libc`, and while
`initDone = 0` the `auxv` vector and seed). -/
theorem mbody_frame {env : HeapEnv} {L : Live} {st : MallocngState} {rs : List (BitVec 64 × Nat)}
    {fl : List (BitVec 64)} {s s' : State} (hsi : StateInv st) (hB : MBody env L st rs fl s)
    (hF : HeapFrame env L s s') : MBody env L st rs fl s' := by
  obtain ⟨hrep, hsep, habs, hlive, hstart, hanon, hom, hair, hrm, hcnt, hfl, hl3, hl48⟩ := hB
  obtain ⟨hpv, hbytes, hbrk, hbrkS, hphys, _⟩ := hF
  have hanon' : MAnon s' st := fun g hg hm i hi => by
    rw [Q812X3.isAnon_congr (hpv _).2]; exact hanon g hg hm i hi
  have hom' : OthersMapped env s' := fun a h => by rw [(hpv a).1]; exact hom a h
  have hrm' : RegionsMapped s' st rs := fun a h => by rw [(hpv a).1]; exact hrm a h
  have hp : PV s.mem s'.mem := hpv
  have hreg : ∀ a, InMRegion st rs a → ¬ InLive L a → s'.mem.read8 a = s.mem.read8 a := by
    intro a ha hl
    obtain ⟨_, _, ho, hi⟩ := hsep.1 a ha
    exact hbytes a hl ho (Or.inl hi)
  have himg : ∀ a, InImage a → (HeapStatic a ∨ FrozenStatic a) → s'.mem.read8 a = s.mem.read8 a := by
    intro a ha hsf
    refine hbytes a ?_ (fun ho => env.others_offImage a ho ha) (Or.inr hsf)
    rintro ⟨e, he, hr⟩
    exact ((hlive.2 e he).2 a hr).2.2 ha
  have hlibc : ∀ x j, x + j < 0x68 → s'.mem.read8 (libcAddr + BitVec.ofNat 64 x + BitVec.ofNat 64 j) =
      s.mem.read8 (libcAddr + BitVec.ofNat 64 x + BitVec.ofNat 64 j) := fun x j h =>
    himg _ (libc_image (libc_in j x h)) (Or.inr (Or.inr (Or.inl (libc_in j x h))))
  have hmeta : ∀ a, InMetaArea st a → s'.mem.read8 a = s.mem.read8 a := fun a ha =>
    hreg a (Or.inr (Or.inl ha)) (meta_noLive hsi hsep habs ha)
  refine ⟨?_, hsep, habs, ?_, ?_, hanon', hom', hair, hrm', hcnt, hfl, ?_, ?_⟩
  · -- MRep
    obtain ⟨hctx, hmas, hfree, hgroups, hav, hb1, hb2⟩ := hrep
    refine ⟨ctxRep_tr hp (fun a ha => himg a (heapStatic_image ha) (Or.inl ha)) hctx,
      fun ma hma => metaAreaRep_tr hp hsi hmeta hma (hmas ma hma),
      fun i hi => freeMetaRep_tr hp hsi hmeta (List.getElem_mem hi) (hfree i hi),
      fun g hg => ?_, fun i hi => by rw [(hpv _).1]; exact hav i hi,
      by rw [hbrk]; exact hb1, by rw [hbrkS]; exact hb2⟩
    have hwf := si_wf hsi g hg
    have F := gfacts hwf
    refine groupRep_tr hp F (fun y hy hn => ?_) (fun y hy => ?_) (hgroups g hg)
    · obtain ⟨hnl, htop⟩ := frame_noLive hsi hsep habs hg hy hn
      exact hreg _ (Or.inl htop) hnl
    · obtain ⟨_, _, ⟨ma, hma, k, hk, hmeq⟩, _⟩ := hwf
      have hc := (si_metaAreas hsi ma hma).2.2.2.2
      unfold META_AREA_NSLOTS at hc
      rw [hmeq, add_ofNat_add_q837l]
      exact hmeta _ (inMeta_of hsi hma (by omega))
  · -- HeapLive
    refine ⟨hlive.1, fun e he => ⟨(hlive.2 e he).1, fun a ha => ?_⟩⟩
    obtain ⟨x, y, z⟩ := (hlive.2 e he).2 a ha
    exact ⟨isRw_tr hp x, y, z⟩
  · -- MStart
    intro h0
    obtain ⟨hL, henv, auxv, pairs, x1, x2, x3, x4, x5, x6, x7⟩ := hstart h0
    subst hL
    have x2' := x2
    simp only [List.length_append, List.length_cons, List.length_nil] at x2'
    have hne : ∀ i < pairs.length, readLe s.mem (auxv + BitVec.ofNat 64 (16 * i)) 8 ≠ 0 := by
      intro i hi; rw [(x3 i hi).1]; exact (x3 i hi).2.2
    have hsame : ∀ j < 16 * (pairs.length + 1), s'.mem.read8 (auxv + BitVec.ofNat 64 j) =
        s.mem.read8 (auxv + BitVec.ofNat 64 j) := by
      intro j hj
      have hin : InRange auxv (16 * (pairs.length + 1)) (auxv + BitVec.ofNat 64 j) := by
        unfold InRange; rw [toNat_add_ofNat_q837l _ _ (by omega)]; omega
      exact hbytes _ (fun ⟨e, he, _⟩ => by cases he)
        ((henv.1.2 auxv pairs.length 0 x1 hne).1 _ hin)
        (Or.inl ((henv.2 auxv pairs.length 0 x1 hne).1 _ hin))
    have hr : ∀ y, y + 8 ≤ 16 * (pairs.length + 1) →
        readLe s'.mem (auxv + BitVec.ofNat 64 y) 8 = readLe s.mem (auxv + BitVec.ofNat 64 y) 8 := by
      intro y hy
      apply readLe_congr
      intro j hj
      rw [add_ofNat_add_q837l]; exact hsame _ (by omega)
    have hl8 : readLe s'.mem (libcAddr + 8#64) 8 = readLe s.mem (libcAddr + 8#64) 8 :=
      readLe_congr 8 _ (fun j hj => hlibc 8 j (by omega))
    refine ⟨rfl, ⟨⟨fun a ha => by rw [(hpv a).1]; exact henv.1.1 a ha, ?_⟩, ?_⟩, auxv, pairs,
      by rw [hl8]; exact x1, x2, fun i hi => ?_, by rw [hr _ (by omega)]; exact x4,
      fun j hj => isReadable_tr hp (x5 j hj), x6,
      fun rnd hrnd => ⟨(x7 rnd hrnd).1, fun j hj => isReadable_tr hp ((x7 rnd hrnd).2 j hj)⟩⟩
    · exact auxv_clause_tr (fun auxv k => ∀ a, InRange auxv (16 * (k + 1)) a → ¬ env.others a)
        (fun rnd => ∀ a, InRange (BitVec.ofNat 64 rnd) 16 a → ¬ env.others a) auxv pairs.length
        hl8 x1 x4 hr henv.1.2
    · exact auxv_clause_tr (fun auxv k => ∀ a, InRange auxv (16 * (k + 1)) a → ¬ InImage a)
        (fun rnd => ∀ a, InRange (BitVec.ofNat 64 rnd) 16 a → ¬ InImage a) auxv pairs.length
        hl8 x1 x4 hr henv.2
    · rw [hr _ (by omega), hr _ (by omega)]; exact x3 i hi
  · -- `need_locks`
    have := hlibc 3 0 (by omega)
    simp only [BitVec.add_zero] at this
    rw [this]; exact hl3
  · -- `page_size`
    rw [readLe_congr 8 _ (fun j hj => hlibc 48 j (by omega))]; exact hl48

/-! ## 4. Footprints -/

/-! ### `MemFrame` and `PermKept` composition -/

end Q812L2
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


theorem x_bcN (u : State) (c : CondCode) (off : BitVec 64) (h : ConditionHolds c u.pstate = false) :
    execInstPure (.bCond c off) u = { u with pc := u.pc + 4#64 } := by
  simp [execInstPure, h, CpuState.advancePC]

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

/-- The view of an entry state. -/
theorem sv_entry (u : State) (hc : Q772.Code u.mem) (hr : u.status = .Running)
    (hd : u.dit = true) : SV u u u.pc u.sp u.mem (fun j => u.regs.read j) none u.os :=
  ⟨rfl, rfl, rfl, fun _ => rfl, fun _ hp => (by cases hp), rfl, hr, hd, rfl, rfl, rfl, rfl, hc⟩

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

theorem x_ret (u : State) :
    execInstPure (.ret (.gpr 30#5)) u = { u with pc := u.regs.read 30 } := by
  simp [execInstPure, CpuState.readReg64, CpuState.setPC]

theorem x_sxtw (u : State) (d n : BitVec 5) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) :
    execInstPure (.bitfield .W64 .SBFM (.gpr d) (.gpr n) 0 31) u
      = { u with regs := u.regs.write d (sxtwV (u.regs.read n)), pc := u.pc + 4#64 } := by
  simp [execInstPure, execBitfield, CpuState.readReg, CpuState.readReg64, hd, hn,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]
  rfl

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

/-- `stp xr1, xr2, [sp, #off]` -/
theorem stStp (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (hal : SP.toNat % 16 = 0)
    (o : Nat) (r1 r2 : BitVec 5) (off X' : BitVec 64)
    (hdec : decode (Q772.word o) = some (.stp .W64 (.gpr r1) (.gpr r2) (.Offset .sp off)))
    (hw1 : ∀ b, Q772.RwN (m b) (SP + off) 8) (hw2 : ∀ b, Q772.RwN (m b) (SP + off + 8#64) 8)
    (h : ∀ T : Bool → State, (∀ b, SV (E b) (T b) X' SP
      (((m b).write64 (SP + off) (v b r1)).write64 (SP + off + 8#64) (v b r2)) (v b) (ps b) (O b)) →
      TR k s T Q)
    (hr1 : (r1 == 31#5) = false := by decide) (hr2 : (r2 == 31#5) = false := by decide)
    (hX' : X + 4#64 = X' := by decide)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) : TR k s S Q := by
  have hal' := sv_spAl hS hal
  have q1 : ∀ b, Q772.RwN (S b).mem ((S b).sp + off) 8 := fun b => by
    rw [(hS b).sp]; exact sv_rwN hS hw1 b
  have q2 : ∀ b, Q772.RwN (S b).mem ((S b).sp + off + 8#64) 8 := fun b => by
    rw [(hS b).sp]; exact sv_rwN hS hw2 b
  refine stM hS hlt o _ X' SP _ [.memWrite (SP + off) 8, .memWrite (SP + off + 8#64) 8]
    hdec (fun b => ?_) (fun b => ?_) (Q772.clean_write2 _ _ _ _) (fun b => ?_) h ha ho h4 hpv
    (fun e => by cases e)
  · rw [Q812W2.x_stp _ _ _ _ (hal' b) (q1 b) (q2 b) hr1 hr2, (hS b).sp, (hS b).mem, (hS b).regs,
      (hS b).regs, (hS b).pc, hX']
  · rw [Q812W2.e_stp _ _ _ _ _ (hS b).dit (hal' b) (q1 b) (q2 b), (hS b).sp]
  · exact Q772.code_write64_q837l _ (Q772.code_write64_q837l _ (hS b).code (hw1 b))
      (Q772.rwN_write64_q837l _ _ (hw2 b))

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
-- module Solutions.Q837L.Q812.L2Sub
/-!
# q812 level 2: `__syscall_ret`, `__errno_location` and `__vm_wait` in both runs (Brief K, item 3)

- `sysretRun`: `__syscall_ret` (`0x100b1fc`) entered with a result `x0` below `-4096` (every
  system call the allocator makes returns normally): back at the return address with every
  register as at the entry, the 32 bytes below the entry stack pointer written.
- `errnoRun`: `__errno_location` (`0x100b0f0`): `x0 := errnoAddr`.
- `vmwaitRun`: `__vm_wait` (`0x100e948`) with `vmlock` zero (`EnvOk`): `x0`–`x3` set to
  `vmlockAddr`, `vmlockAddr + 4`, `0`, `1`, the 32 bytes below the entry stack pointer written.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812L2

open Q812C (TR rd_wr upd)

theorem upd_apply (v : BitVec 5 → BitVec 64) (d : BitVec 5) (x : BitVec 64) (j : BitVec 5) :
    upd v d x j = if j = d then x else v j := rfl

/-! ## `__errno_location` -/

/-! ## `__vm_wait` (the short path: `vmlock` zero) -/

theorem upd_ne (v : BitVec 5 → BitVec 64) (d j : BitVec 5) (x : BitVec 64) (h : j ≠ d) :
    upd v d x j = v j := by
  unfold upd; exact if_neg h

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
-- module Solutions.Q837L.Q812.CoreFreeV4_8
/-!
# q812 `__libc_free` (Brief M): from the decode to the fast path's epilogue or the slow path

`0x100b9d0`–`0x100ba64`: the masks `self = 1 << idx` and `all = (2 << last) - 1`, the header
stores `p[-3] = 0xff`, `p[-2..-1] = 0` (`vMem`), the double-free check, then either the fast path
(`freed ≠ 0`, `self + (avail | freed) ≠ all`, `need_locks = 0`: `freed_mask := self + freed`, on
to the epilogue `0x100ba50`) or the slow path at `0x100ba70`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CF4

open Q812CF

open Q812C (TR rd_wr upd fsub32)
open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-! ## Stores through a register -/

/-! ## Values -/

theorem fsub32_z' (x y : BitVec 64) :
    (fsub32 x y).z = decide (x.setWidth 32 = y.setWidth 32) := by
  unfold fsub32 AddWithCarry32
  simp
  by_cases h : x.setWidth 32 = y.setWidth 32
  · simp [h]; bv_omega
  · simp [h]; bv_omega

end Q812CF4
end

section
-- module Solutions.Q837L.Q812.CoreFreeV4_9
/-!
# q812 `__libc_free` (Brief M): the run `0x100b9d0`–`0x100ba64`
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CF4

open Q812CF

open Q812C (TR rd_wr upd fsub32)
open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem awc32_m1 (x : BitVec 32) : (AddWithCarry32 x 4294967294#32 true).fst = x - 1#32 := by
  unfold AddWithCarry32; simp; bv_omega

theorem awc32_add' (x y : BitVec 32) : (AddWithCarry32 x y false).fst = x + y := by
  unfold AddWithCarry32; simp; bv_omega

end Q812CF4
end

section
-- module Solutions.Q837L.Q812.CoreFreeV4_10
/-!
# q812 `__libc_free` (Brief M): the entry checks and the prologue, `0x100b7d0`–`0x100b7f4`

`cbz x0` (not taken: `p ≠ 0`), `ands x5, x0, #0xf; b.eq` (taken: `p` is 16-aligned), then
`stp x29, x30, [sp, #-0x30]!; mov x29, sp; stp x19, x20, [sp, #0x10]; str x21, [sp, #0x20]`.
The first four instructions run at the entry stack pointer (`gst0`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CF4

open Q812CF

open Q812C (TR rd_wr upd)
open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd

section
variable {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}

/-- A store at a stack pointer at most the entry's. -/
theorem gM0 (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hle : ∀ b, SP.toNat ≤ (s b).sp.toNat) (hra : ∀ b, X ≠ (s b).regs.read 30)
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
  refine gst0 hS hle hra o i eff _ hdec (fun b => rfl) he hc (h _ (fun b => ?_)) ha ho h4 hpv hi
  have H := hS b
  rw [hx b]
  exact ⟨rfl, rfl, rfl, H.regs, H.fl, H.vregs, H.status, H.dit, H.tp, H.fpsr, H.excl, H.os,
    hcode b⟩

/-- `stp x29, x30, [sp, #off]!` at the entry stack pointer. -/
theorem stpPre0 (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hle : ∀ b, SP.toNat ≤ (s b).sp.toNat) (hra : ∀ b, X ≠ (s b).regs.read 30)
    (hal : SP.toNat % 16 = 0)
    (o : Nat) (off X' : BitVec 64)
    (hdec : decode (Q772.word o) = some (.stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp off)))
    (hw1 : ∀ b, Q772.RwN (m b) (SP + off) 8) (hw2 : ∀ b, Q772.RwN (m b) (SP + off + 8#64) 8)
    (h : ∀ T : Bool → State, (∀ b, SV (E b) (T b) X' (SP + off)
      (((m b).write64 (SP + off) (v b 29)).write64 (SP + off + 8#64) (v b 30)) (v b) (ps b) (O b)) →
      TR k s T Q)
    (hX' : X + 4#64 = X' := by decide)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) : TR k s S Q := by
  have hal' := sv_spAl hS hal
  have r1 : ∀ b, Q772.RwN (S b).mem ((S b).sp + off) 8 := fun b => by
    rw [(hS b).sp]; exact sv_rwN hS hw1 b
  have r2 : ∀ b, Q772.RwN (S b).mem ((S b).sp + off + 8#64) 8 := fun b => by
    rw [(hS b).sp]; exact sv_rwN hS hw2 b
  refine gM0 hS hle hra o _ X' (SP + off) _ [.memWrite (SP + off) 8, .memWrite (SP + off + 8#64) 8]
    hdec (fun b => ?_) (fun b => ?_) (Q772.clean_write2 _ _ _ _) (fun b => ?_) h ha ho h4 hpv
    (fun e => by cases e)
  · rw [Q812W2.x_stpPre _ _ (hal' b) (r1 b) (r2 b), (hS b).sp, (hS b).mem, (hS b).regs,
      (hS b).regs, (hS b).pc, hX']
  · rw [Q812W2.e_stpPre _ _ _ (hS b).dit (hal' b) (r1 b) (r2 b), (hS b).sp]
  · exact Q772.code_write64_q837l _ (Q772.code_write64_q837l _ (hS b).code (hw1 b))
      (Q772.rwN_write64_q837l _ _ (hw2 b))

end

end Q812CF4
end

section
-- module Solutions.Q837L.Q812.CoreFreeV4_12
/-!
# q812 `__libc_free` (Brief M): the epilogue, the frame's reads, and memories of the two runs

* `pM_rd`: the five saved registers read back from the prologue's frame;
* `ML`: two memories agree outside `A`; kept by equal writes and by any writes inside `A`;
* `epiRun`: `ldp x19, x20, [sp, #0x10]; ldr x21, [sp, #0x20]; ldp x29, x30, [sp], #0x30; ret`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CF4

open Q812CF

open Q812C (TR rd_wr upd)
open Q812L2

/-! ## The frame -/

/-! ## Two runs' memories -/

section
variable {A : BitVec 64 → Prop} {m₁ m₂ : Memory}

theorem ML.w8 (h : ML A m₁ m₂) (x : BitVec 64) (v : BitVec 8) : ML A (m₁.write8 x v) (m₂.write8 x v) := by
  intro a ha
  rw [Q772.read8_write8, Q772.read8_write8]
  split
  · rfl
  · exact h a ha

theorem ML.w8in (h : ML A m₁ m₂) {x : BitVec 64} (hx : A x) (v₁ v₂ : BitVec 8) :
    ML A (m₁.write8 x v₁) (m₂.write8 x v₂) := by
  intro a ha
  rw [Q772.read8_write8, Q772.read8_write8]
  split
  · rename_i e; exact absurd (e ▸ hx) ha
  · exact h a ha

theorem ML.w32 (h : ML A m₁ m₂) (x : BitVec 64) (v : BitVec 32) :
    ML A (m₁.write32 x v) (m₂.write32 x v) := by
  unfold Mem.write32; exact (((h.w8 _ _).w8 _ _).w8 _ _).w8 _ _

theorem ML.w64in (h : ML A m₁ m₂) {x : BitVec 64} (hx : Q772.InSet A x 8) (v₁ v₂ : BitVec 64) :
    ML A (m₁.write64 x v₁) (m₂.write64 x v₂) := by
  unfold Mem.write64
  exact (((((((h.w8in (hx 0 (by omega)) _ _).w8in (hx 1 (by omega)) _ _).w8in (hx 2 (by omega)) _ _).w8in
    (hx 3 (by omega)) _ _).w8in (hx 4 (by omega)) _ _).w8in (hx 5 (by omega)) _ _).w8in
    (hx 6 (by omega)) _ _).w8in (hx 7 (by omega)) _ _

end

/-! ## The epilogue -/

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
-- module Solutions.Q837L.Q812.CoreImplD5
/-!
# q812 `__libc_malloc_impl` (Brief N): size-class-63 instructions and the `unmap_seq` loop

Closed forms of the size-class-63 path's instructions (`cmn`, `ands`, `cmp` on 32 bits, the
post-indexed `strb`, the mask `and`/`orr`), the step for the post-indexed store, and `seqLoop`:
the loop `0x100c9fc`–`0x100ca04` zeroing `unmap_seq`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

open Q812C (TR rd_wr upd)
open Q812L2


section
variable {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}

theorem x_strbP (u : State) (ea : BitVec 64) (h1 : u.regs.read 1#5 = ea)
    (hw : u.mem.canWrite ea 1 = true) :
    execInstPure (.str .B8 .xzr (.PostIndex (.gpr 1#5) 1#64)) u
      = { u with mem := u.mem.writeSized .B8 ea 0#64, regs := u.regs.write 1#5 (ea + 1#64), pc := u.pc + 4#64 } := by
  simp [execInstPure, execStr, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, CpuState.readReg64, CpuState.writeReg64,
    CpuState.setMem, CpuState.advancePC, h1, hw]

/-- `strb wzr, [x1], #1` at `ea = x1`. -/
theorem sStP (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (o : Nat) (ea : BitVec 64)
    (hdec : decode (Q772.word o) = some (.str .B8 .xzr (.PostIndex (.gpr 1#5) 1#64)))
    (h1 : ∀ b, v b 1#5 = ea) (hw : ∀ b, IsRw (m b) ea)
    (hcode : ∀ b, Q772.Code ((m b).writeSized .B8 ea 0#64))
    (h : ∀ T : Bool → State,
      (∀ b, SV (E b) (T b) (X + 4#64) SP ((m b).writeSized .B8 ea 0#64) (upd (v b) 1#5 (ea + 1#64))
        (ps b) (O b)) → TR k s T Q)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) :
    TR k s S Q := by
  have cw : ∀ b, (S b).mem.canWrite ea 1 = true := fun b => by
    rw [(hS b).mem]; exact Q772.canWrite_rw (fun i hi => by
      have : i = 0 := by omega
      subst this; simpa using hw b)
  have r1 : ∀ b, (S b).regs.read 1#5 = ea := fun b => ((hS b).regs 1#5).trans (h1 b)
  refine gst hS hlt o _ [.memWrite ea 1] _ hdec (fun b => x_strbP (S b) ea (r1 b) (cw b))
    (fun b => ?_) (Q772.clean_write _ _) (h _ (fun b => ?_)) ha ho h4 hpv (by simp)
  · have d : (S b).dit = true := (hS b).dit
    simp [instEffects, d, isDitCovered, instEffectsBase, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      CpuState.readReg64, r1 b, cw b]
  · have H := hS b
    exact ⟨by rw [H.pc], H.sp, by rw [H.mem], fun j => by
      show ((S b).regs.write 1#5 (ea + 1#64)).read j = _
      rw [rd_wr]; unfold upd; split
      · rfl
      · exact H.regs j, H.fl, H.vregs, H.status, H.dit, H.tp, H.fpsr, H.excl, H.os, hcode b⟩

theorem zz_wrote (m : Memory) (A : BitVec 64) (hrw : ∀ j, j < 32 → IsRw m (A + BitVec.ofNat 64 j)) :
    ∀ n, n ≤ 32 → Q772.Wrote (fun a => ∃ j, j < 32 ∧ a = A + BitVec.ofNat 64 j) m (zz m A n)
  | 0, _ => Q772.Wrote.refl _ _
  | n + 1, hn => by
    have W := zz_wrote m A hrw n (by omega)
    exact W.trans_q837l (Q772.Wrote.w8 _ ⟨n, by omega, rfl⟩ (W.isRw_q837l (hrw n (by omega))))

theorem upd_upd (f : BitVec 5 → BitVec 64) (d : BitVec 5) (x y : BitVec 64) :
    upd (upd f d x) d y = upd f d y := by
  funext j; unfold upd; split <;> rfl

end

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

theorem filterMap_inj {α β : Type} (φ : α → Option β) :
    ∀ (l : List α), (l.filterMap φ).Nodup → ∀ (i j : Nat) (hi : i < l.length) (hj : j < l.length)
      (b : β), φ (l[i]'hi) = some b → φ (l[j]'hj) = some b → i = j
  | [], _, i, _, hi, _, _, _, _ => by simp at hi
  | x :: l, hn, i, j, hi, hj, b, h1, h2 => by
    rw [List.filterMap_cons] at hn
    rcases i with _ | i <;> rcases j with _ | j
    · rfl
    · exfalso
      simp only [List.getElem_cons_zero] at h1
      simp only [List.getElem_cons_succ] at h2
      rw [h1] at hn
      exact (List.nodup_cons.1 hn).1 (List.mem_filterMap.2 ⟨_, List.getElem_mem _, h2⟩)
    · exfalso
      simp only [List.getElem_cons_zero] at h2
      simp only [List.getElem_cons_succ] at h1
      rw [h2] at hn
      exact (List.nodup_cons.1 hn).1 (List.mem_filterMap.2 ⟨_, List.getElem_mem _, h1⟩)
    · simp only [List.getElem_cons_succ] at h1 h2
      have hn' : (l.filterMap φ).Nodup := by
        cases hφ : φ x with
        | none => rw [hφ] at hn; exact hn
        | some w => rw [hφ] at hn; exact (List.nodup_cons.1 hn).2
      rw [filterMap_inj φ l hn' i j (by simpa using hi) (by simpa using hj) b h1 h2]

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

theorem sub_flatMap {α β : Type} {f : α → List β} :
    ∀ {l : List α} {x : α}, x ∈ l → (f x).Sublist (l.flatMap f)
  | [], _, hx => by cases hx
  | z :: l, x, hx => by
    rw [List.flatMap_cons]
    rcases List.mem_cons.1 hx with rfl | hx'
    · exact List.sublist_append_left _ _
    · exact (sub_flatMap hx').trans (List.sublist_append_right _ _)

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

theorem vd_of {st : MallocngState} {gPos idx : Nat} (h : Vacated st gPos idx) :
    ∃ g h3 req off, VD st gPos idx g h3 req off := by
  obtain ⟨g, hg, ⟨h3, hs⟩, req, off, h1, h2, h3'⟩ := h
  exact ⟨g, h3, req, off, ⟨hg, hs, h1, h2, h3'⟩⟩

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

/-- The allocation ids of the freed-bit state are below `st.nextAllocId`. -/
theorem VD.aids (V : VD st gPos idx g h3 req off) (fm : BitVec 32) (M : Nat) :
    ∀ y ∈ (sU (withUserSlot st gPos idx req off) V.gW idx (.free (some h3)) fm M).groups,
      ∀ a ∈ userAllocIds y, a < st.nextAllocId := by
  have VS := V.vs
  have hnd : ((withUserSlot st gPos idx req off).groups.flatMap userAllocIds).Nodup :=
    (V.hsi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).1
  intro y hy a ha
  obtain ⟨x, hx, rfl⟩ := mem_sU hy
  have hlt : ∀ a ∈ userAllocIds x, a < st.nextAllocId + 1 := by
    intro a ha; rw [← V.wNext]; exact uid_lt hx V.hsi ha
  by_cases hxg : x.groupId = V.gW.groupId
  · have e := nodup_map_inj (si_ids V.hsi) hx V.wmem hxg
    subst e
    rw [uG_eq hxg] at ha
    -- `a` is the id of a slot `j ≠ idx` of `gW`
    unfold userAllocIds at ha
    obtain ⟨sl, hsl, he⟩ := List.mem_filterMap.1 ha
    obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hsl
    have hj' : j < V.gW.slots.length := by simpa [gU] using hj
    by_cases hji : j = idx
    · subst hji; simp [gU] at hje; subst hje; simp at he
    · have e1 : (gU V.gW idx (.free (some h3)) fm).slots[j] = V.gW.slots[j]'hj' := by
        simp [gU, List.getElem_set_ne (Ne.symm hji)]
      rw [e1] at hje
      cases hsj : V.gW.slots[j]'hj' with
      | free _ => rw [hsj] at hje; subst hje; simp at he
      | nestedGroup _ _ _ => rw [hsj] at hje; subst hje; simp at he
      | userAlloc a' r' o' =>
        rw [hsj] at hje; subst hje; simp only [Option.some.injEq] at he; subst he
        have h1 : a' < st.nextAllocId + 1 :=
          hlt a' (List.mem_filterMap.2 ⟨_, List.getElem_mem hj', by rw [hsj]⟩)
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h1) with h2 | h2
        · exact h2
        · exfalso
          -- two slots of `gW` with the id `st.nextAllocId`
          have hnd' : (userAllocIds V.gW).Nodup :=
            List.Nodup.sublist (sub_flatMap V.wmem) hnd
          unfold userAllocIds at hnd'
          have hi' : idx < V.gW.slots.length := by simp [gw, V.hidx]
          have hsi' : V.gW.slots[idx]'hi' = .userAlloc st.nextAllocId req off := V.wslot
          exact hji (filterMap_inj _ _ hnd' j idx hj' hi' st.nextAllocId
            (by rw [hsj, h2]) (by rw [hsi']))
  · rw [uG_ne hxg] at ha
    have h1 := hlt a ha
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h1) with h2 | h2
    · exact h2
    · exfalso
      subst h2
      have hm1 : st.nextAllocId ∈ userAllocIds V.gW := by
        unfold userAllocIds
        exact List.mem_filterMap.2 ⟨V.gW.slots[idx]'(by simp [gw, V.hidx]), List.getElem_mem _,
          by rw [V.wslot]⟩
      exact flatMap_disj hnd hx V.wmem (fun e => hxg (e ▸ rfl)) ha hm1

end

/-! ## The freed-bit state's invariants -/

/-- `CoreFree4.VS.uhF` with the hypotheses the freed-bit path has: the slot's bit joins
`freed_mask`, the group is on its active ring, and its stride is its class's. -/
theorem uhF' {X : MallocngState} {x : GroupDesc} {idx aid r0 off : Nat}
    (U : VS X x idx aid r0 off) (hstr : x.sc < 48 → sizeClassStride x.sc ≤ x.stride)
    (hring : (x.sc ≥ 48 ∨ ∀ (hsc : x.sc < X.activeRings.length), x.groupId ∉ X.activeRings[x.sc]'hsc) →
      x.sc < 48 → False)
    (h3 : BitVec 8 × BitVec 16) :
    UH X x idx (.free (some h3)) (x.freedMask ||| 1#32 <<< idx) X.nextAllocId := by
  have hwf := U.wf
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, c14, _, _, c17, c18, _, _, c21, c22, _, _⟩ := hwf
  have i32 := U.idx32
  obtain ⟨ba, bf, ba'⟩ := U.bits
  have hli : idx ≤ x.lastIdx := by have := U.hidx; omega
  have fne : x.freedMask ||| 1#32 <<< idx ≠ 0#32 := by
    intro h
    have := congrArg (fun x : BitVec 32 => x.getLsbD idx) h
    simp only [fm_get _ i32, decide_true, Bool.or_true, BitVec.getLsbD_zero] at this
    cases this
  refine ⟨U.hsi, U.hg, U.hidx, U.nn, Nat.le_refl _, ?_, ?_, ?_, fun h _ => hstr h,
    fun j hj => by rw [fm_get _ i32, decide_eq_false hj, Bool.or_false], fun _ => fne,
    fun h h48 => (hring h h48).elim, ?_, uids_free U h3 _ _⟩
  · apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [BitVec.getLsbD_and, fm_get _ i32, BitVec.getLsbD_zero]
    have := congrArg (fun x : BitVec 32 => x.getLsbD j) c18
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at this
    by_cases e : j = idx
    · subst e; rw [ba]; rfl
    · rw [decide_eq_false e, Bool.or_false, this]
  · rw [BitVec.toNat_or]
    exact Nat.or_lt_two_pow c21 (by rw [bit_toNat i32]; exact Nat.pow_lt_pow_right (by decide) (by omega))
  · intro i h1 h2; rw [fm_get _ i32, c22 i h1 h2]; rfl
  · show (((x.availMask ||| (x.freedMask ||| 1#32 <<< idx)).getLsbD idx) || _) = true
    rw [BitVec.getLsbD_or, fm_get _ i32]; simp

section
variable {st : MallocngState} {gPos idx : Nat} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

/-- The freed-bit state meets the invariants. -/
theorem VD.inv_stF (V : VD st gPos idx g h3 req off)
    (hstr : g.sc < 48 → sizeClassStride g.sc ≤ g.stride)
    (hring : (g.sc ≥ 48 ∨ ∀ (hsc : g.sc < st.activeRings.length), g.groupId ∉ st.activeRings[g.sc]'hsc) →
      g.sc < 48 → False)
    (hne : 1#32 <<< idx + (g.availMask ||| g.freedMask) ≠ (2#32 <<< g.lastIdx) - 1#32) :
    StateInv (stF st g (g.freedMask ||| 1#32 <<< idx)) ∧
      MExtraInv (stF st g (g.freedMask ||| 1#32 <<< idx)) ∧
      NoEmptyTrimmed (stF st g (g.freedMask ||| 1#32 <<< idx)) := by
  have VS := V.vs
  have hr' : (V.gW.sc ≥ 48 ∨ ∀ (hsc : V.gW.sc < (withUserSlot st gPos idx req off).activeRings.length),
      V.gW.groupId ∉ (withUserSlot st gPos idx req off).activeRings[V.gW.sc]'hsc) → V.gW.sc < 48 → False := by
    rw [V.w]; exact hring
  have U := uhF' VS hstr hr' h3
  have hne' : ¬ GroupEmpty (gU V.gW idx (.free (some h3)) (V.gW.freedMask ||| 1#32 <<< idx)) :=
    VS.notEmpty _ _ hne
  rw [V.wNext] at U
  have h1 := si_lower U.si (V.aids _ _)
  have h2 := U.mextra hne' V.hmx
  have h3' := U.net hne' V.hnet
  rw [V.stF_eq]
  exact ⟨h1, h2, h3'⟩

end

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
open Q812CF4 (gM0 stpPre0 sLd sBc sSt_q837l awc32_m1 awc32_add' fsub32_z')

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

theorem and31 (F8 : BitVec 8) (last : Nat) (hl : F8.toNat % 32 = last) :
    BitVec.setWidth 64 F8 &&& 31#64 = BitVec.setWidth 64 (BitVec.ofNat 32 last) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [show (31 : Nat) % 2 ^ 64 = 2 ^ 5 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  have := F8.isLt; omega

theorem and31' (F8 : BitVec 8) (last : Nat) (hl : F8.toNat % 32 = last) :
    BitVec.setWidth 64 F8 &&& 31#64 = BitVec.ofNat 64 last := by
  rw [and31 F8 last hl]; apply BitVec.eq_of_toNat_eq; simp; omega

theorem ubfx6 (F16 : BitVec 16) (sc : Nat) (hsc : F16.toNat / 64 % 64 = sc) :
    (BitVec.setWidth 64 F16 >>> 6) &&& 63#64 = BitVec.ofNat 64 sc := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]
  rw [show (63 : Nat) % 2 ^ 64 = 2 ^ 6 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  have := F16.isLt; omega

section
variable {k : State → State} {s : Bool → State} {Q : (Bool → State) → Prop}

/-- The entry run, to the `b.eq` at `0x100b36c`. -/
theorem entryN {SP M : BitVec 64} {idx last sc : Nat} {F8 : BitVec 8} {F16 : BitVec 16}
    {AV FM : BitVec 32}
    (hc : ∀ b, Q772.Code (s b).mem) (hr : ∀ b, (s b).status = .Running) (hd : ∀ b, (s b).dit = true)
    (hpc : ∀ b, (s b).pc = 0x100b320#64) (hsp : ∀ b, (s b).sp = SP)
    (hal : SP.toNat % 16 = 0) (h32 : 0x20 ≤ SP.toNat)
    (hra : ∀ b, (0x100b320#64 : BitVec 64) ≠ (s b).regs.read 30)
    (h0 : ∀ b, (s b).regs.read 0#5 = M) (h1 : ∀ b, (s b).regs.read 1#5 = BitVec.ofNat 64 idx)
    (hi : idx < 32) (hl : F8.toNat % 32 = last) (hsc : F16.toNat / 64 % 64 = sc)
    (hW : ∀ b a, Win SP 0x20 a → IsRw (s b).mem a)
    (hF8 : ∀ b, (nM (s b) (SP + 0xffffffffffffffe0#64)).read8 (M + 0x20#64) = F8 ∧
      (nM (s b) (SP + 0xffffffffffffffe0#64)).canRead (M + 0x20#64) 1 = true)
    (hF16 : ∀ b, (nM (s b) (SP + 0xffffffffffffffe0#64)).read16 (M + 0x20#64) = F16 ∧
      (nM (s b) (SP + 0xffffffffffffffe0#64)).canRead (M + 0x20#64) 2 = true)
    (hAV : ∀ b, (nM (s b) (SP + 0xffffffffffffffe0#64)).read32 (M + 0x18#64) = AV ∧
      (nM (s b) (SP + 0xffffffffffffffe0#64)).canRead (M + 0x18#64) 4 = true)
    (hFM : ∀ b, (nM (s b) (SP + 0xffffffffffffffe0#64)).read32 (M + 0x1c#64) = FM ∧
      (nM (s b) (SP + 0xffffffffffffffe0#64)).canRead (M + 0x1c#64) 4 = true)
    (H : ∀ T : Bool → State, (∀ b, ∃ u : BitVec 5 → BitVec 64,
      SV (s b) (T b) 0x100b36c#64 (SP + 0xffffffffffffffe0#64) (nM (s b) (SP + 0xffffffffffffffe0#64)) u
        (some (fsub32 (BitVec.setWidth 64 ((1#32 <<< idx) + (FM ||| AV)))
          (BitVec.setWidth 64 ((2#32 <<< last) - 1#32)))) (s b).os ∧
      u 0#5 = BitVec.ofNat 64 sc ∧ u 1#5 = BitVec.setWidth 64 (1#32 <<< idx) ∧
      u 3#5 = BitVec.setWidth 64 (FM ||| AV) ∧ u 6#5 = BitVec.setWidth 64 (BitVec.ofNat 32 last) ∧
      u 19#5 = M ∧ u 29#5 = SP + 0xffffffffffffffe0#64 ∧
      ∀ j : BitVec 5, 20 ≤ j.toNat → j ≠ 29#5 → u j = (s b).regs.read j) → TR k s T Q) :
    TR k s s Q := by
  have hS : ∀ b, SV (s b) (s b) 0x100b320#64 SP (s b).mem (fun j => (s b).regs.read j) none (s b).os :=
    fun b => by
      have := sv_entry (s b) (hc b) (hr b) (hd b)
      rw [hpc b, hsp b] at this; exact this
  have hle : ∀ b, SP.toNat ≤ (s b).sp.toNat := fun b => by rw [hsp b]; exact Nat.le_refl _
  have hw0 := fun b => win_rwN32 h32 (hW b) 0 (by omega)
  have hw8 := fun b => win_rwN32 h32 (hW b) 8 (by omega)
  refine stpPre0 hS hle hra hal 0xa320 0xffffffffffffffe0#64 0x100b324#64 rfl
    (fun b => by simpa using hw0 b) (fun b => by simpa using hw8 b) (fun T hT' => ?_)
  have hlt : ∀ b, (SP + 0xffffffffffffffe0#64).toNat < (s b).sp.toNat := fun b => by
    rw [hsp b, show (0xffffffffffffffe0#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 0x20) from rfl,
      toNat_subc SP 0x20 h32 (by decide) (by decide)]; omega
  have hal' : (SP + 0xffffffffffffffe0#64).toNat % 16 = 0 := by
    rw [show (0xffffffffffffffe0#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 0x20) from rfl,
      toNat_subc SP 0x20 h32 (by decide) (by decide)]; omega
  refine stR_q837l hT' hlt 0xa324 (.moveWide .W32 .MOVZ (.gpr 2#5) 0x0002#16 0) 0x100b328#64 2
    (fun _ => 2#64) rfl (fun b => by simp [(hT' b).pc]) (fun T hT => ?_)
  clear hT'
  refine stR_q837l hT hlt 0xa328 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false) 0x100b32c#64 29
    (fun _ => SP + 0xffffffffffffffe0#64) rfl
    (fun b => by rw [Q812W2.x_movsp]; simp [(hT b).sp, (hT b).pc]) (fun T hT' => ?_)
  clear hT
  have r16 := fun b => win_rwN32 h32 (hW b) 0x10 (by omega)
  have r24 := fun b => win_rwN32 h32 (hW b) 0x18 (by omega)
  refine stStp hT' hlt hal' 0xa32c 19 20 0x10#64 0x100b330#64 rfl
    (fun b => Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (by simpa using r16 b)))
    (fun b => Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (by
      rw [BitVec.add_assoc]; simpa [BitVec.add_assoc] using r24 b)))
    (fun T hT => ?_)
  clear hT'
  have eM : ∀ b, (((((s b).mem.write64 (SP + 0xffffffffffffffe0#64) ((s b).regs.read 29)).write64
      (SP + 0xffffffffffffffe0#64 + 8#64) ((s b).regs.read 30)).write64
      (SP + 0xffffffffffffffe0#64 + 0x10#64)
      (upd (upd (fun j => (s b).regs.read j) 2#5 2#64) 29#5 (SP + 0xffffffffffffffe0#64) 19#5)).write64
      (SP + 0xffffffffffffffe0#64 + 0x10#64 + 8#64)
      (upd (upd (fun j => (s b).regs.read j) 2#5 2#64) 29#5 (SP + 0xffffffffffffffe0#64) 20#5)) =
      nM (s b) (SP + 0xffffffffffffffe0#64) := fun b => by unfold nM; simp [upd]
  have hV : ∀ b, SV (s b) (T b) 0x100b330#64 (SP + 0xffffffffffffffe0#64)
      (nM (s b) (SP + 0xffffffffffffffe0#64)) _ none (s b).os := fun b =>
    ((hT b).cast_q837l rfl rfl (eM b) (fun _ => rfl)).weak
  clear hT
  have mi : idx % 32 = idx := Nat.mod_eq_of_lt hi
  refine stR_q837l hV hlt 0xa330 (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 0#5) .LSL 0) 0x100b334#64 19
    (fun _ => M) rfl
    (fun b => by rw [Q812W2.x_movx _ _ _ rfl rfl, (hV b).regs, (hV b).pc]; simp [h0 b]; done)
    (fun T hT => ?_)
  clear hV
  refine stR_q837l hT hlt 0xa334 (.moveWide .W32 .MOVZ (.gpr 0#5) 0x0001#16 0) 0x100b338#64 0
    (fun _ => 1#64) rfl (fun b => by simp [(hT b).pc]) (fun T hT' => ?_)
  clear hT
  refine stR_q837l hT' hlt 0xa338 (.dataProc2 .W32 .LSLV (.gpr 1#5) (.gpr 0#5) (.gpr 1#5)) 0x100b33c#64 1
    (fun _ => BitVec.setWidth 64 (1#32 <<< idx)) rfl
    (fun b => by simp [(hT' b).regs, (hT' b).pc, h1, mi]; done) (fun T hT => ?_)
  clear hT'
  refine sLd hT hlt 0xa33c .W32 .B8 0 (.Offset (.gpr 19#5) 0x20#64) (M + 0x20#64)
    (fun _ => BitVec.setWidth 64 F8) rfl (fun b => by simp [(hT b).regs])
    (fun b => (hF8 b).2) (fun b => by simp [(hF8 b).1]) (fun T hT' => ?_)
  clear hT
  refine sLd hT' hlt 0xa340 .W32 .W32 4 (.Offset (.gpr 19#5) 0x1c#64) (M + 0x1c#64)
    (fun _ => BitVec.setWidth 64 FM) rfl (fun b => by simp [(hT' b).regs])
    (fun b => (hFM b).2) (fun b => by simp [(hFM b).1]) (fun T hT => ?_)
  clear hT'
  refine sLd hT hlt 0xa344 .W32 .W32 3 (.Offset (.gpr 19#5) 0x18#64) (M + 0x18#64)
    (fun _ => BitVec.setWidth 64 AV) rfl (fun b => by simp [(hT b).regs])
    (fun b => (hAV b).2) (fun b => by simp [(hAV b).1]) (fun T hT' => ?_)
  clear hT
  refine stR_q837l hT' hlt 0xa348 (.logicalImm .W32 .AND (.gpr 6#5) (.gpr 0#5) 0x0000001f0000001f#64)
    0x100b34c#64 6 (fun _ => BitVec.setWidth 64 (BitVec.ofNat 32 last)) rfl
    (fun b => by
      simp [(hT' b).regs, (hT' b).pc, and31 F8 last hl]) (fun T hT => ?_)
  clear hT'
  refine sLd hT hlt 0xa34c .W32 .H16 5 (.Offset (.gpr 19#5) 0x20#64) (M + 0x20#64)
    (fun _ => BitVec.setWidth 64 F16) rfl (fun b => by simp [(hT b).regs])
    (fun b => (hF16 b).2) (fun b => by simp [(hF16 b).1]) (fun T hT' => ?_)
  clear hT
  refine stR_q837l hT' hlt 0xa350 (.bitfield .W64 .UBFM (.gpr 0#5) (.gpr 0#5) 0 4) 0x100b354#64 0
    (fun _ => BitVec.ofNat 64 last) rfl
    (fun b => by
      simp (config := {decide := true}) [(hT' b).regs, (hT' b).pc, and31' F8 last hl]) (fun T hT => ?_)
  clear hT'
  refine stR_q837l hT hlt 0xa354 (.logicalShift .W32 .ORR (.gpr 3#5) (.gpr 4#5) (.gpr 3#5) .LSL 0)
    0x100b358#64 3 (fun _ => BitVec.setWidth 64 (FM ||| AV)) rfl
    (fun b => by simp [(hT b).regs, (hT b).pc]; done) (fun T hT' => ?_)
  clear hT
  have ml : last % 32 = last := by omega
  refine stR_q837l hT' hlt 0xa358 (.dataProc2 .W32 .LSLV (.gpr 2#5) (.gpr 2#5) (.gpr 0#5)) 0x100b35c#64 2
    (fun _ => BitVec.setWidth 64 (2#32 <<< last)) rfl
    (fun b => by simp [(hT' b).regs, (hT' b).pc, ml]; done) (fun T hT => ?_)
  clear hT'
  refine stR_q837l hT hlt 0xa35c (.addSubShift .W32 .ADD (.gpr 4#5) (.gpr 1#5) (.gpr 3#5) .LSL 0)
    0x100b360#64 4 (fun _ => BitVec.setWidth 64 ((1#32 <<< idx) + (FM ||| AV))) rfl
    (fun b => by simp [(hT b).regs, (hT b).pc, awc32_add']; done) (fun T hT' => ?_)
  clear hT
  refine stR_q837l hT' hlt 0xa360 (.addSubImm .W32 .SUB (.gpr 2#5) (.gpr 2#5) 0x001#12 false) 0x100b364#64 2
    (fun _ => BitVec.setWidth 64 ((2#32 <<< last) - 1#32)) rfl
    (fun b => by simp [(hT' b).regs, (hT' b).pc, awc32_m1]; done) (fun T hT => ?_)
  clear hT'
  refine stR_q837l hT hlt 0xa364 (.bitfield .W64 .UBFM (.gpr 0#5) (.gpr 5#5) 6 11) 0x100b368#64 0
    (fun _ => BitVec.ofNat 64 sc) rfl
    (fun b => by
      simp (config := {decide := true}) [(hT b).regs, (hT b).pc, ubfx6 F16 sc hsc]) (fun T hT' => ?_)
  clear hT
  refine Q812L2.stF hT' hlt 0xa368 (.addSubShift .W32 .SUBS .xzr (.gpr 4#5) (.gpr 2#5) .LSL 0) 0x100b36c#64
    (fun _ => fsub32 (BitVec.setWidth 64 ((1#32 <<< idx) + (FM ||| AV)))
      (BitVec.setWidth 64 ((2#32 <<< last) - 1#32))) rfl
    (fun b => by simp [(hT' b).regs, (hT' b).pc, fsub32]; done) (fun T hT => ?_)
  clear hT'
  refine H T (fun b => ⟨_, hT b, by simp [upd], by simp [upd], by simp [upd], by simp [upd],
    by simp [upd], by simp [upd], fun j hj h29 => ?_⟩)
  have : j ≠ 0#5 := by rintro rfl; simp at hj
  have : j ≠ 1#5 := by rintro rfl; simp at hj
  have : j ≠ 2#5 := by rintro rfl; simp at hj
  have : j ≠ 3#5 := by rintro rfl; simp at hj
  have : j ≠ 4#5 := by rintro rfl; simp at hj
  have : j ≠ 5#5 := by rintro rfl; simp at hj
  have : j ≠ 6#5 := by rintro rfl; simp at hj
  have : j ≠ 19#5 := by rintro rfl; simp at hj
  simp [upd, *]

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_X
open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q812NF

theorem x_ldxr (u : State) (n t : BitVec 5) (acq : Bool) (ea : BitVec 64)
    (hn : (n == 31#5) = false) (ht : (t == 31#5) = false) (hea : u.regs.read n = ea)
    (hal : ea &&& 3#64 = 0#64) (hr : u.mem.canRead ea 4 = true) :
    execInstPure (.ldxr .W32 acq (.gpr n) (.gpr t)) u =
      { u with regs := u.regs.write t (BitVec.setWidth 64 (u.mem.read32 ea)), pc := u.pc + 4#64 } := by
  simp [execInstPure, checkRegSPAligned, CpuState.readReg64, MemWidth.isAligned, hn, hea, hal, hr,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, Mem.readSized, ht]
  done

theorem e_ldxr (u u' : State) (n t : BitVec 5) (acq : Bool) (ea : BitVec 64) (hd : u.dit = true)
    (hn : (n == 31#5) = false) (hea : u.regs.read n = ea)
    (hal : ea &&& 3#64 = 0#64) (hr : u.mem.canRead ea 4 = true) :
    instEffects u u' (.ldxr .W32 acq (.gpr n) (.gpr t)) = [.memRead ea 4] := by
  simp [instEffects, hd, isDitCovered, instEffectsBase, checkRegSPAligned, CpuState.readReg64,
    MemWidth.isAligned, hn, hea, hal, hr]

theorem x_stxrF (u : State) (rs n t : BitVec 5) (rel : Bool) (ea : BitVec 64)
    (hn : (n == 31#5) = false) (hrs : (rs == 31#5) = false) (hea : u.regs.read n = ea)
    (hal : ea &&& 3#64 = 0#64) (hw : u.mem.canWrite ea 4 = true) (hf : u.exclFails.headD false = true) :
    execInstPure (.stxr .W32 rel (.gpr rs) (.gpr n) (.gpr t)) u =
      { u with exclFails := u.exclFails.tail, regs := u.regs.write rs 1#64, pc := u.pc + 4#64 } := by
  simp [execInstPure, checkRegSPAligned, CpuState.readReg64, MemWidth.isAligned, hn, hea, hal, hw,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hrs, CpuState.exclWillFail, hf,
    CpuState.stepExclOracle]
  simp at hf; simp [hf]

theorem x_stxrS (u : State) (rs n t : BitVec 5) (rel : Bool) (ea : BitVec 64)
    (hn : (n == 31#5) = false) (hrs : (rs == 31#5) = false) (hea : u.regs.read n = ea)
    (ht : (t == 31#5) = false)
    (hal : ea &&& 3#64 = 0#64) (hw : u.mem.canWrite ea 4 = true) (hf : u.exclFails.headD false = false) :
    execInstPure (.stxr .W32 rel (.gpr rs) (.gpr n) (.gpr t)) u =
      { u with exclFails := u.exclFails.tail, regs := u.regs.write rs 0#64, pc := u.pc + 4#64, mem := Mem.writeSized u.mem MemWidth.W32 ea (u.regs.read t) } := by
  simp [execInstPure, checkRegSPAligned, CpuState.readReg64, MemWidth.isAligned, hn, hea, hal, hw,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hrs, CpuState.exclWillFail, hf,
    CpuState.stepExclOracle, CpuState.setMem]
  have ht' : t ≠ 31#5 := by simpa using ht
  simp at hf; simp [hf, ht']

theorem e_stxr (u u' : State) (rs n t : BitVec 5) (rel : Bool) (ea : BitVec 64) (hd : u.dit = true)
    (hn : (n == 31#5) = false) (hea : u.regs.read n = ea)
    (hal : ea &&& 3#64 = 0#64) (hw : u.mem.canWrite ea 4 = true) :
    instEffects u u' (.stxr .W32 rel (.gpr rs) (.gpr n) (.gpr t)) = [.memWrite ea 4] := by
  simp [instEffects, hd, isDitCovered, instEffectsBase, checkRegSPAligned, CpuState.readReg64,
    MemWidth.isAligned, hn, hea, hal, hw]

open Q812C (TR rd_wr upd)
open Q812L2

theorem SV.rebase {E E' u : State} {X SP : BitVec 64} {m : Memory} {v : BitVec 5 → BitVec 64}
    {ps : Option PState} {O : LinuxOsState} (h : SV E u X SP m v ps O) (h1 : E'.vregs = E.vregs)
    (h2 : E'.tpidrEl0 = E.tpidrEl0) (h3 : E'.fpsr = E.fpsr) (h4 : E'.exclFails = E.exclFails) :
    SV E' u X SP m v ps O :=
  ⟨h.pc, h.sp, h.mem, h.regs, h.fl, h.vregs.trans h1.symm, h.status, h.dit, h.tp.trans h2.symm,
    h.fpsr.trans h3.symm, h.excl.trans h4.symm, h.os, h.code⟩

theorem ws32 (m : Memory) (a : BitVec 64) (x : BitVec 32) :
    m.writeSized .W32 a (BitVec.setWidth 64 x) = m.write32 a x := by
  simp [Mem.writeSized]

section
variable {k : State → State} {s : Bool → State} {Q : (Bool → State) → Prop}
    {E0 : Bool → State} {SP A : BitVec 64} {m : Bool → Memory} {O : Bool → LinuxOsState}
    {v0 : Bool → BitVec 5 → BitVec 64} {X1 : BitVec 32} {FM : BitVec 32}


attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd

/-- One round of the `a_or` loop. -/
theorem aorIter (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (hal : A &&& 3#64 = 0#64) (hrw : ∀ b, Q772.RwN (m b) A 4) (hFM : ∀ b, (m b).read32 A = FM)
    (l : List Bool) (S : Bool → State) (v : Bool → BitVec 5 → BitVec 64)
    (hS : ∀ b, SV (eB (E0 b) l) (S b) 0x100b798#64 SP (m b) (v b) none (O b))
    (h2 : ∀ b, v b 2#5 = A) (h1 : ∀ b, v b 1#5 = BitVec.setWidth 64 X1)
    (Hf : l.headD false = true → ∀ T : Bool → State,
      (∀ b, SV (eB (E0 b) l.tail) (T b) 0x100b798#64 SP (m b)
        (upd (upd (v b) 0#5 (BitVec.setWidth 64 (X1 ||| FM))) 3#5 1#64) none (O b)) → TR k s T Q)
    (Hs : l.headD false = false → ∀ T : Bool → State,
      (∀ b, SV (eB (E0 b) l.tail) (T b) 0x100b7a8#64 SP ((m b).write32 A (X1 ||| FM))
        (upd (upd (v b) 0#5 (BitVec.setWidth 64 (X1 ||| FM))) 3#5 0#64) none (O b)) → TR k s T Q) :
    TR k s S Q := by
  have hrS : ∀ b, (S b).mem.canRead A 4 = true := fun b => by
    rw [(hS b).mem]; exact Q772.canRead_rw (hrw b)
  refine stL hS hlt 0xa798 (.ldxr .W32 true (.gpr 2#5) (.gpr 0#5)) 0x100b79c#64 SP
    (fun b => (S b).regs.write 0#5 (BitVec.setWidth 64 FM))
    (fun b => upd (v b) 0#5 (BitVec.setWidth 64 FM)) [.memRead A 4] rfl (fun b => ?_)
    (fun b j => ?_) (fun b => ?_) (Q772.clean_read _ _) (fun T hT => ?_) (by decide) (by decide)
    (by decide) (by unfold InMain; decide) (by simp)
  · have e : (S b).mem.read32 A = FM := by rw [(hS b).mem]; exact hFM b
    rw [x_ldxr (S b) 2#5 0#5 true A rfl rfl (by rw [(hS b).regs, h2]) hal (hrS b), (hS b).pc,
      e, ← (hS b).sp]; rfl
  · show ((S b).regs.write 0#5 _).read j = _
    rw [rd_wr, (hS b).regs]; rfl
  · exact e_ldxr _ _ 2#5 0#5 true A (hS b).dit rfl (by rw [(hS b).regs, h2]) hal (hrS b)
  refine stR_q837l hT hlt 0xa79c (.logicalShift .W32 .ORR (.gpr 0#5) (.gpr 1#5) (.gpr 0#5) .LSL 0)
    0x100b7a0#64 0 (fun _ => BitVec.setWidth 64 (X1 ||| FM)) rfl
    (fun b => by simp [(hT b).regs, (hT b).pc, h1]; done) (fun T hT' => ?_)
  clear hT
  have hwT : ∀ b, (T b).mem.canWrite A 4 = true := fun b => by
    rw [(hT' b).mem]; exact Q772.canWrite_rw (hrw b)
  have ha2 : ∀ b, (T b).regs.read 2#5 = A := fun b => by rw [(hT' b).regs]; simp [upd, h2]
  cases hf : l.headD false
  · -- the store succeeds
    have hx : ∀ b, execInstPure (.stxr .W32 true (.gpr 3#5) (.gpr 2#5) (.gpr 0#5)) (T b) = xS (T b) A :=
      fun b => x_stxrS (T b) 3#5 2#5 0#5 true A rfl rfl (ha2 b) rfl hal (hwT b)
        (by rw [(hT' b).excl]; exact hf)
    refine gst hT' hlt 0xa7a0 _ [.memWrite A 4] _ rfl hx
      (fun b => e_stxr _ _ 3#5 2#5 0#5 true A (hT' b).dit rfl (ha2 b) hal (hwT b))
      (Q772.clean_write _ _) ?_ (by decide) (by decide) (by decide) (by unfold InMain; decide)
      (by simp)
    have hU : ∀ b, SV (eB (E0 b) l.tail) (xS (T b) A)
        0x100b7a4#64 SP ((m b).write32 A (X1 ||| FM))
        (upd (upd (v b) 0#5 (BitVec.setWidth 64 (X1 ||| FM))) 3#5 0#64) none (O b) := fun b => by
      have H := hT' b
      refine ⟨(by show (T b).pc + 4#64 = _; rw [H.pc]; rfl), H.sp, ?_, fun j => ?_, (fun _ hp => by cases hp), H.vregs, H.status,
        H.dit, H.tp, H.fpsr, (by show (T b).exclFails.tail = _; rw [H.excl]), H.os, ?_⟩
      · show Mem.writeSized (T b).mem MemWidth.W32 A ((T b).regs.read 0#5) = _
        rw [H.mem, H.regs]
        have e : (if (0#5 : BitVec 5) = 0 then BitVec.setWidth 64 (X1 ||| FM) else
          if True then BitVec.setWidth 64 FM else v b 0#5) = BitVec.setWidth 64 (X1 ||| FM) := if_pos rfl
        simp only [upd]; rw [e, ws32]
      · show ((T b).regs.write 3#5 0#64).read j = _
        rw [rd_wr, H.regs]
        by_cases h3 : j = 3#5 <;> by_cases h0 : j = 0#5 <;> simp [upd, h3, h0]
      · exact Q772.code_write32 _ H.code (hrw b)
    refine stJ_q837l hU hlt 0xa7a4 (.cbz .W32 true (.gpr 3#5) 0xfffffffffffffff4#64) 0x100b7a8#64 rfl
      (fun b => by simp [(hU b).regs, (hU b).pc]) (fun T2 hT2 => Hs hf T2 hT2)
  · have hx : ∀ b, execInstPure (.stxr .W32 true (.gpr 3#5) (.gpr 2#5) (.gpr 0#5)) (T b) = xF (T b) :=
      fun b => x_stxrF (T b) 3#5 2#5 0#5 true A rfl rfl (ha2 b) hal (hwT b)
        (by rw [(hT' b).excl]; exact hf)
    refine gst hT' hlt 0xa7a0 _ [.memWrite A 4] _ rfl hx
      (fun b => e_stxr _ _ 3#5 2#5 0#5 true A (hT' b).dit rfl (ha2 b) hal (hwT b))
      (Q772.clean_write _ _) ?_ (by decide) (by decide) (by decide) (by unfold InMain; decide)
      (by simp)
    have hU : ∀ b, SV (eB (E0 b) l.tail) (xF (T b))
        0x100b7a4#64 SP (m b)
        (upd (upd (v b) 0#5 (BitVec.setWidth 64 (X1 ||| FM))) 3#5 1#64) none (O b) := fun b => by
      have H := hT' b
      refine ⟨(by show (T b).pc + 4#64 = _; rw [H.pc]; rfl), H.sp, H.mem, fun j => ?_, (fun _ hp => by cases hp), H.vregs, H.status,
        H.dit, H.tp, H.fpsr, (by show (T b).exclFails.tail = _; rw [H.excl]), H.os, H.code⟩
      show ((T b).regs.write 3#5 1#64).read j = _
      rw [rd_wr, H.regs]
      by_cases h3 : j = 3#5 <;> by_cases h0 : j = 0#5 <;> simp [upd, h3, h0]
    refine stJ_q837l hU hlt 0xa7a4 (.cbz .W32 true (.gpr 3#5) 0xfffffffffffffff4#64) 0x100b798#64 rfl
      (fun b => by simp [(hU b).regs, (hU b).pc]) (fun T2 hT2 => Hf hf T2 hT2)

/-- The `a_or` loop at `0x100b798`: `ldaxr w0, [x2]; orr w0, w1, w0; stlxr w3, w0, [x2];
cbnz w3, 0x100b798`, until the store succeeds. -/
theorem aorLoop (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (hal : A &&& 3#64 = 0#64) (hrw : ∀ b, Q772.RwN (m b) A 4) (hFM : ∀ b, (m b).read32 A = FM)
    (H : ∀ (l : List Bool) (T : Bool → State), (∀ b, ∃ u : BitVec 5 → BitVec 64,
      SV (eB (E0 b) l) (T b) 0x100b7a8#64 SP ((m b).write32 A (X1 ||| FM)) u none (O b) ∧
      u 0#5 = BitVec.setWidth 64 (X1 ||| FM) ∧ u 3#5 = 0#64 ∧
      ∀ j : BitVec 5, j ≠ 0#5 → j ≠ 3#5 → u j = v0 b j) → TR k s T Q) :
    ∀ (l : List Bool) (S : Bool → State) (v : Bool → BitVec 5 → BitVec 64),
      (∀ b, SV (eB (E0 b) l) (S b) 0x100b798#64 SP (m b) (v b) none (O b)) →
      (∀ b, v b 2#5 = A) → (∀ b, v b 1#5 = BitVec.setWidth 64 X1) →
      (∀ b (j : BitVec 5), j ≠ 0#5 → j ≠ 3#5 → v b j = v0 b j) → TR k s S Q := by
  intro l
  induction l with
  | nil =>
    intro S v hS h2 h1 hv
    refine aorIter hlt hal hrw hFM [] S v hS h2 h1 (fun h => by cases h) (fun _ T hT => H [] T
      (fun b => ⟨_, hT b, by simp [upd], by simp [upd], fun j j0 j3 => ?_⟩))
    simp [upd, j0, j3, hv b j j0 j3]
  | cons f l ih =>
    intro S v hS h2 h1 hv
    refine aorIter hlt hal hrw hFM (f :: l) S v hS h2 h1 (fun _ T hT => ih T _ hT
      (fun b => by simp [upd, h2]) (fun b => by simp [upd, h1]) (fun b j j0 j3 => ?_))
      (fun _ T hT => H l T (fun b => ⟨_, hT b, by simp [upd], by simp [upd], fun j j0 j3 => ?_⟩))
    · simp [upd, j0, j3, hv b j j0 j3]
    · simp [upd, j0, j3, hv b j j0 j3]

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

/-- `0x100b7a8`: `mov x0, #0; mov x1, #0`, then the epilogue. -/
theorem zeroN {S : Bool → State} {E : Bool → State} {B : BitVec 64} {u : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState}
    (hS : ∀ b, SV (E b) (S b) 0x100b7a8#64 B (m b) (u b) (ps b) (O b))
    (hlt : ∀ b, B.toNat < (s b).sp.toNat)
    (H : ∀ T : Bool → State, (∀ b, SV (E b) (T b) 0x100b7b0#64 B (m b)
      (upd (upd (u b) 0#5 0#64) 1#5 0#64) (ps b) (O b)) → TR k s T Q) :
    TR k s S Q := by
  refine stR_q837l hS hlt 0xa7a8 (.moveWide .W64 .MOVZ (.gpr 0#5) 0x0000#16 0) 0x100b7ac#64 0
    (fun _ => 0#64) rfl (fun b => by simp [(hS b).pc]) (fun T hT => ?_)
  refine stR_q837l hT hlt 0xa7ac (.moveWide .W64 .MOVZ (.gpr 1#5) 0x0000#16 0) 0x100b7b0#64 1
    (fun _ => 0#64) rfl (fun b => by simp [(hT b).pc]) H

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

/-- `QN` at a return. -/
theorem finalN (c : NC env p s) {E T : Bool → State} {M : Bool → Memory}
    {r : Bool → BitVec 5 → BitVec 64} {A : Bool → BitVec 64 → Prop} (w : MOut)
    (hE : ∀ b, (E b).vregs = (s b).vregs ∧ (E b).tpidrEl0 = (s b).tpidrEl0 ∧ (E b).fpsr = (s b).fpsr)
    (hEx : (E false).exclFails = (E true).exclFails)
    (hT : ∀ b, SV (E b) (T b) ((s b).regs.read 30) (s b).sp (M b) (r b) none (s b).os)
    (hr : ∀ b (j : BitVec 5), 19 ≤ j.toNat → r b j = (s b).regs.read j)
    (hr0 : r false 0#5 = r true 0#5) (hr1 : r false 1#5 = r true 1#5)
    (hW : ∀ b, Q772.Wrote (A b) (s b).mem (M b))
    (hA : ∀ b a, A b a → MFp p.L p.st p.rs p.fl p.stackLo (s b) a ∧ IsRw (s b).mem a ∧
      ¬ FrozenStatic a ∧ ¬ InGot a)
    (hML : ∀ a, ¬ (nSecOut p (s false)).mem a → (M false).read8 a = (M true).read8 a)
    (hrs : w.rs = p.rs)
    (hP : ∀ b, StateInv w.st ∧ AvailNotLazy (T b) w.st ∧ MExtraInv w.st ∧ NoEmptyTrimmed w.st ∧
      MBody env p.L w.st p.rs p.fl (T b) ∧ FreedMap env p.L p.st w.st p.rs (r b 0#5) (r b 1#5)) :
    QN env p s T := by
  have hW' : ∀ b, Q772.Wrote (A b) (s b).mem (T b).mem := fun b => by rw [(hT b).mem]; exact hW b
  have hld : ∀ b, ImageLoaded (T b) := fun b =>
    imageLoaded_ofG (c.ld b) (hW' b) (fun x hx => ⟨(hA b x hx).2.1, (hA b x hx).2.2.2⟩)
  have lowc := c.low
  obtain ⟨lr, lvl, lvh, lf, lp, lv, lm, lsp, lpc, ltp, lfp, ldit, lex, lst, los⟩ := lowc
  refine ⟨fun b => Or.inl ⟨(hT b).status, (hT b).pc, (hT b).sp⟩, hld false, hld true, w, ?_,
    fun b => ?_⟩
  · refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => absurd trivial hi, fun h => absurd trivial h,
      fun a => ?_, fun a => ?_, fun a ha => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [(hT false).regs, (hT true).regs]
      simp only [nSecOut, mSecOut, Arm64Ct.Secrets.afterCall, not_or, not_and, Decidable.not_not] at hi
      by_cases h19 : 19 ≤ i.toNat
      · rw [hr false i h19, hr true i h19]; exact lr i hi.1
      · have h2 := hi.2 (by omega)
        by_cases h0 : i = 0#5
        · subst h0; exact hr0
        · have := h2 h0; subst this; exact hr1
    · rw [(hT false).vregs, (hT true).vregs, (hE false).1, (hE true).1]
      simp only [nSecOut, mSecOut, Arm64Ct.Secrets.afterCall, not_or, Decidable.not_not] at hi
      exact lvl i hi.1
    · rw [(hT false).mem, (hT true).mem, (hW false).perm, (hW true).perm]; exact lp a
    · rw [(hT false).mem, (hT true).mem, (hW false).vm, (hW true).vm]; exact lv a
    · rw [(hT false).mem, (hT true).mem]; exact hML a ha
    · rw [(hT false).sp, (hT true).sp]; exact lsp
    · rw [(hT false).pc, (hT true).pc]; exact lr 30 (c.sec false).2.1
    · rw [(hT false).tp, (hT true).tp, (hE false).2.1, (hE true).2.1]; exact ltp
    · rw [(hT false).fpsr, (hT true).fpsr, (hE false).2.2, (hE true).2.2]; exact lfp
    · rw [(hT false).dit, (hT true).dit]
    · rw [(hT false).excl, (hT true).excl]; exact hEx
    · rw [(hT false).status, (hT true).status]
    · rw [(hT false).os, (hT true).os]; exact los
  · have h := hT b
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hP b
    refine ⟨⟨by rw [h.tp, (hE b).2.1], fun a ha => ⟨(hW' b).perm a, (hW' b).vm a⟩,
        fun a ha => (hW' b).rd a (fun hA' => (hA b a hA').2.2.1 ha)⟩, by rw [h.dit, c.dit b], ?_⟩
    refine ⟨⟨⟨h.status, h.pc, h.sp, fun i h1 h2 => by rw [h.regs]; exact hr b i h1,
        fun i _ _ => by rw [h.vregs, (hE b).1]⟩, fun a ha => ⟨(hW' b).perm a, (hW' b).vm a,
          (hW' b).rd a (fun hA' => ha (hA b a hA').1)⟩, fun a _ => ⟨(hW' b).perm a, (hW' b).vm a⟩,
        by rw [h.os], by rw [h.os], by rw [h.os], by rw [h.os], by rw [h.os], by rw [h.os],
        by rw [h.os]⟩, fun a => ⟨(hW' b).perm a, (hW' b).vm a⟩,
      by show (T b).os.physMemAvail = (s b).os.physMemAvail; rw [h.os], by rw [h.os], hrs,
      p1, p2, p3, p4, p5, by rw [h.regs, h.regs]; exact p6⟩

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

/-- `MBody` for a new pure state and memory. -/
theorem mbody_tr {env : HeapEnv} {L : Live} {rs : List (BitVec 64 × Nat)} {fl : List (BitVec 64)}
    {s s' : State} (h : MBody env L st rs fl s) (R : RT st st') (hrep : MRep s' st')
    (hub : userBlocks st' = userBlocks st)
    (hav1 : st'.availMetaAreas = st.availMetaAreas) (hav2 : st'.availMetaAreaBrk = st.availMetaAreaBrk)
    (hinit : st'.initDone ≠ 0)
    (hcnt : 101 * st'.metaAreas.length =
      st'.groups.length + st'.freeMetaRing.length + st'.availMetaCount + fl.length)
    (hfl : FlightOk st' fl)
    (hpv : ∀ a, s'.mem.perm a = s.mem.perm a ∧ s'.mem.vmMeta a = s.mem.vmMeta a)
    (himg : ∀ a, InImage a → ¬ HeapStatic a → s'.mem.read8 a = s.mem.read8 a) :
    MBody env L st' rs fl s' := by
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

theorem VD.init (V : VD st gPos idx g h3 req off) : st.initDone ≠ 0 := by
  intro h0
  have h0' : (withUserSlot st gPos idx req off).initDone = 0 := by rw [V.w]; exact h0
  have := (V.hsi.2.2.2.2.2.2.1 h0').2.2.2.2.2.1
  have hm := V.wmem
  rw [this] at hm
  cases hm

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
-- module Solutions.Q837L.Q812.NtFree_F1a
/-!
# q812 `nontrivial_free` (Brief S): the postcondition when no group is freed

`stM st f ar`: every group mapped by `f`, which keeps each group's id, mapping, address, `meta` and
user blocks (masks and ring links may change), and active rings `ar`. `postM`: from the new state's
invariants and representation, the contract's pure and representation clauses with nothing to unmap
(`FreedMap` with length `0`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812NF

section
variable {st : MallocngState} {f : GroupDesc → GroupDesc} {ar : List (List Nat)}

theorem GM.rt (hf : GM f) : RT st (stM st f ar) :=
  ⟨fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact ⟨x, hx, (hf.key x).symm⟩, rfl, rfl, rfl, rfl⟩

theorem GM.rt' (hf : GM f) : RT (stM st f ar) st :=
  ⟨fun x hx => ⟨f x, List.mem_map_of_mem hx, hf.key x⟩, rfl, rfl, rfl, rfl⟩

theorem GM.userBlocks (hf : GM f) : userBlocks (stM st f ar) = userBlocks st := by
  rw [ub_eq, ub_eq]
  show (st.groups.map f).flatMap UB = st.groups.flatMap UB
  rw [List.flatMap_map]
  simp only [Function.comp_def, hf.ub]

theorem GM.metas (hf : GM f) :
    (stM st f ar).groups.map GroupDesc.metaAddr = st.groups.map GroupDesc.metaAddr := by
  show (st.groups.map f).map GroupDesc.metaAddr = _
  rw [List.map_map]
  exact List.map_congr_left (fun x _ => hf.ma x)

theorem GM.phys (hf : GM f) : mPhys (stM st f ar) = mPhys st := by
  unfold mPhys
  show 4096 * st.metaAreas.length + ((st.groups.map f).map GroupDesc.physBytes).sum = _
  rw [List.map_map]
  congr 2
  refine List.map_congr_left (fun x _ => ?_)
  have := gKey_eq (hf.key x)
  show (f x).mapPages * 4096 = x.mapPages * 4096
  rw [this.2.1]

theorem GM.flight (hf : GM f) {fl : List (BitVec 64)} (h : FlightOk st fl) :
    FlightOk (stM st f ar) fl := by
  refine ⟨h.1, fun m hm => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h.2 m hm
  exact ⟨h1, h2, by rw [hf.metas]; exact h3⟩

theorem GM.freedMap (hf : GM f) {env : HeapEnv} {L : Live} {rs : List (BitVec 64 × Nat)} :
    FreedMap env L st (stM st f ar) rs 0#64 0#64 :=
  ⟨by rw [hf.phys]; rfl, rfl, rfl, rfl, rfl, fun a ha => Or.inl (hf.rt'.reg ha), Or.inl rfl⟩

end

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {g : GroupDesc}
  {h3 : BitVec 8 × BitVec 16} {req off : Nat} {f : GroupDesc → GroupDesc} {ar : List (List Nat)}

/-- The contract's pure and representation clauses when no group is freed. -/
theorem postM (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (hf : GM f) (b : Bool)
    {u : State} (hinv : StateInv (stM p.st f ar) ∧ MExtraInv (stM p.st f ar) ∧
      NoEmptyTrimmed (stM p.st f ar))
    (hrep : MRep u (stM p.st f ar))
    (hpv : ∀ a, u.mem.perm a = (s b).mem.perm a ∧ u.mem.vmMeta a = (s b).mem.vmMeta a)
    (himg : ∀ a, InImage a → ¬ HeapStatic a → u.mem.read8 a = (s b).mem.read8 a) :
    StateInv (stM p.st f ar) ∧ AvailNotLazy u (stM p.st f ar) ∧ MExtraInv (stM p.st f ar) ∧
      NoEmptyTrimmed (stM p.st f ar) ∧ MBody env p.L (stM p.st f ar) p.rs p.fl u ∧
      FreedMap env p.L p.st (stM p.st f ar) p.rs 0#64 0#64 := by
  have hb := c.mb b
  refine ⟨hinv.1, Q812X4.availNotLazy_pure (Q812X4.availNotLazy_pv (c.anl b) hpv) rfl rfl, hinv.2.1,
    hinv.2.2, ?_, hf.freedMap⟩
  refine mbody_tr hb hf.rt hrep hf.userBlocks rfl rfl V.init ?_ (hf.flight hb.2.2.2.2.2.2.2.2.2.2.1)
    hpv himg
  have := hb.2.2.2.2.2.2.2.2.2.1
  show 101 * p.st.metaAreas.length = (p.st.groups.map f).length + _ + _ + _
  rw [List.length_map]; exact this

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

/-- The prologues of two runs agree outside their frame. -/
theorem nM_ML {u₁ u₂ : State} {B : BitVec 64} {A : BitVec 64 → Prop}
    (h : ML A u₁.mem u₂.mem) (hA : ∀ o, o + 8 ≤ 0x20 → Q772.InSet A (B + BitVec.ofNat 64 o) 8) :
    ML A (nM u₁ B) (nM u₂ B) := by
  unfold nM
  have e18 : B + 0x10#64 + 8#64 = B + BitVec.ofNat 64 0x18 := by bv_omega
  exact (((h.w64in (by simpa using hA 0 (by omega)) _ _).w64in (hA 8 (by omega)) _ _).w64in
    (hA 0x10 (by omega)) _ _).w64in (by rw [e18]; exact hA 0x18 (by omega)) _ _

/-! ## The image -/

theorem frozen_image {a : BitVec 64} (h : FrozenStatic a) : InImage a := by
  simp only [FrozenStatic, InGot, InRange, libcAddr, InVmlock, vmlockAddr, InThreadDesc,
    threadDescAddr, gotAddr, gotLen] at h
  simp only [InImage, InRange]
  have e1 : (0x1000000#64 : BitVec 64).toNat = 0x1000000 := rfl
  rw [e1]
  rcases h with h | h | h | ⟨h, -⟩ <;> simp_all <;> omega

/-! ## The flags -/

theorem pack_mod (li sc mp : Nat) :
    packMetaFlags li true sc mp = packMetaFlags li true sc (mp % 2 ^ 52) := by
  unfold packMetaFlags
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

theorem zF_dec {g : GroupDesc} (hli : g.lastIdx < 32) (hsc : g.sc < 64) (hfr : g.freeable = true) :
    ((Q812C.zF g).extractLsb' 0 8).toNat % 32 = g.lastIdx ∧
      ((Q812C.zF g).extractLsb' 8 8 ++ (Q812C.zF g).extractLsb' 0 8).toNat / 64 % 64 = g.sc := by
  have hp := Q812C.toNat_pack g.lastIdx g.sc (g.mapPages % 2 ^ 52) (by omega)
  rw [← pack_mod] at hp
  have e : Q812C.zF g = packMetaFlags g.lastIdx true g.sc g.mapPages := by
    unfold Q812C.zF; rw [hfr]
  rw [Q812C.f16_toNat, e, BitVec.extractLsb'_toNat, hp]
  constructor <;> omega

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

theorem NC.excl (c : NC env p s) (b : Bool) : (s b).exclFails = (s false).exclFails := by
  cases b
  · rfl
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, lex, -, -⟩ := c.low
    exact lex.symm

theorem NC.hlt (c : NC env p s) (h32 : 0x20 ≤ (s false).sp.toNat) (b : Bool) :
    ((s false).sp + 0xffffffffffffffe0#64).toNat < (s b).sp.toNat := by
  rw [c.sp b, show (0xffffffffffffffe0#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 0x20) from rfl,
    toNat_subc _ 0x20 h32 (by decide) (by decide)]; omega

theorem B_add (SP : BitVec 64) : SP + 0xffffffffffffffe0#64 + 0x20#64 = SP := by bv_omega

theorem B_al {SP : BitVec 64} (h32 : 0x20 ≤ SP.toNat) (hal : SP.toNat % 16 = 0) :
    (SP + 0xffffffffffffffe0#64).toNat % 16 = 0 := by
  rw [show (0xffffffffffffffe0#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 0x20) from rfl,
    toNat_subc SP 0x20 h32 (by decide) (by decide)]; omega

/-- The `a_or` tail. -/
theorem aorTail (c : NC env p s) {S : Bool → State} {m : Bool → Memory}
    {v : Bool → BitVec 5 → BitVec 64} {M : BitVec 64} {X1 FM : BitVec 32}
    {A : Bool → BitVec 64 → Prop} (w : MOut)
    (hS : ∀ b, SV (s b) (S b) 0x100b794#64 ((s false).sp + 0xffffffffffffffe0#64) (m b) (v b) none
      (s b).os)
    (h32 : 0x20 ≤ (s false).sp.toNat)
    (h19 : ∀ b, v b 19#5 = M) (h1 : ∀ b, v b 1#5 = BitVec.setWidth 64 X1)
    (hv : ∀ b (j : BitVec 5), 21 ≤ j.toNat → j ≠ 29#5 → v b j = (s b).regs.read j)
    (hal : (M + 0x1c#64) &&& 3#64 = 0#64) (hrw : ∀ b, Q772.RwN (m b) (M + 0x1c#64) 4)
    (hFM : ∀ b, (m b).read32 (M + 0x1c#64) = FM)
    (hsep : ∀ i, i < 4 → ¬ Win (s false).sp 0x20 (M + 0x1c#64 + BitVec.ofNat 64 i))
    (hfr : ∀ b o, o + 8 ≤ 0x20 →
      Q772.RwN (m b) ((s false).sp + 0xffffffffffffffe0#64 + BitVec.ofNat 64 o) 8)
    (hf0 : ∀ b, (m b).read64 ((s false).sp + 0xffffffffffffffe0#64) = (s b).regs.read 29)
    (hf8 : ∀ b, (m b).read64 ((s false).sp + 0xffffffffffffffe0#64 + 8#64) = (s b).regs.read 30)
    (hf16 : ∀ b, (m b).read64 ((s false).sp + 0xffffffffffffffe0#64 + 0x10#64) = (s b).regs.read 19)
    (hf24 : ∀ b, (m b).read64 ((s false).sp + 0xffffffffffffffe0#64 + 0x10#64 + 8#64) =
      (s b).regs.read 20)
    (hW : ∀ b, Q772.Wrote (A b) (s b).mem ((m b).write32 (M + 0x1c#64) (X1 ||| FM)))
    (hA : ∀ b a, A b a → MFp p.L p.st p.rs p.fl p.stackLo (s b) a ∧ IsRw (s b).mem a ∧
      ¬ FrozenStatic a ∧ ¬ InGot a)
    (hML : ∀ a, ¬ (nSecOut p (s false)).mem a →
      ((m false).write32 (M + 0x1c#64) (X1 ||| FM)).read8 a =
        ((m true).write32 (M + 0x1c#64) (X1 ||| FM)).read8 a)
    (hrs : w.rs = p.rs)
    (hP : ∀ b (u : State), u.mem = (m b).write32 (M + 0x1c#64) (X1 ||| FM) → u.os = (s b).os →
      u.tpidrEl0 = (s b).tpidrEl0 → StateInv w.st ∧ AvailNotLazy u w.st ∧ MExtraInv w.st ∧ NoEmptyTrimmed w.st ∧
      MBody env p.L w.st p.rs p.fl u ∧ FreedMap env p.L p.st w.st p.rs 0#64 0#64) :
    TR k s S (QN env p s) := by
  have hlt := c.hlt h32
  refine stR_q837l hS hlt 0xa794 (.addSubImm .W64 .ADD (.gpr 2#5) (.gpr 19#5) 0x01c#12 false) 0x100b798#64 2
    (fun _ => M + 0x1c#64) rfl
    (fun b => by rw [x_addi_q837l _ _ _ _ rfl rfl, (hS b).regs, h19, (hS b).pc]; rfl) (fun T hT => ?_)
  have hT' : ∀ b, SV (eB (s b) (s false).exclFails) (T b) 0x100b798#64
      ((s false).sp + 0xffffffffffffffe0#64) (m b) (upd (v b) 2#5 (M + 0x1c#64)) none (s b).os :=
    fun b => SV.rebase (hT b) rfl rfl rfl (c.excl b).symm
  -- the final memory and its frame
  have WF : ∀ b, Q772.Wrote (FW M) (m b) ((m b).write32 (M + 0x1c#64) (X1 ||| FM)) := fun b =>
    Q772.Wrote.w32 _ (fun i hi => ⟨i, hi, rfl⟩) (hrw b)
  have hfw : ∀ o, o + 8 ≤ 0x20 → ∀ i, i < 8 →
      ¬ FW M ((s false).sp + 0xffffffffffffffe0#64 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
    intro o ho i hi ⟨j, hj, e⟩
    have := win32_set h32 o ho i hi
    rw [e] at this
    exact hsep j hj this
  have rd : ∀ b o, o + 8 ≤ 0x20 →
      ((m b).write32 (M + 0x1c#64) (X1 ||| FM)).read64
        ((s false).sp + 0xffffffffffffffe0#64 + BitVec.ofNat 64 o) =
      (m b).read64 ((s false).sp + 0xffffffffffffffe0#64 + BitVec.ofNat 64 o) := fun b o ho =>
    Q772.read64_congr_q837l (P := fun y => ¬ FW M y) (fun y hy => (WF b).rd y hy) _ (hfw o ho)
  have e0 : (s false).sp + 0xffffffffffffffe0#64 + BitVec.ofNat 64 0 =
      (s false).sp + 0xffffffffffffffe0#64 := by simp
  have e18 : (s false).sp + 0xffffffffffffffe0#64 + 0x10#64 + 8#64 =
      (s false).sp + 0xffffffffffffffe0#64 + BitVec.ofNat 64 0x18 := by bv_omega
  refine aorLoop (E0 := s) (O := fun b => (s b).os) (v0 := fun b => upd (v b) 2#5 (M + 0x1c#64))
    hlt hal hrw hFM (fun l T hT2 => ?_) (s false).exclFails T _ hT' (fun b => by simp [upd])
    (fun b => by rw [upd_ne _ _ _ _ (by decide)]; exact h1 b) (fun b j _ _ => rfl)
  obtain ⟨u, hU⟩ : ∃ u : Bool → BitVec 5 → BitVec 64, ∀ b,
      SV (eB (s b) l) (T b) 0x100b7a8#64 ((s false).sp + 0xffffffffffffffe0#64)
        ((m b).write32 (M + 0x1c#64) (X1 ||| FM)) (u b) none (s b).os ∧
      u b 0#5 = BitVec.setWidth 64 (X1 ||| FM) ∧ u b 3#5 = 0#64 ∧
      ∀ j : BitVec 5, j ≠ 0#5 → j ≠ 3#5 → u b j = upd (v b) 2#5 (M + 0x1c#64) j :=
    ⟨fun b => Classical.choose (hT2 b), fun b => Classical.choose_spec (hT2 b)⟩
  have hu := fun b => (hU b).1
  have uj := fun b => (hU b).2.2.2
  refine zeroN (fun b => hu b) hlt (fun T3 hT3 => ?_)
  have hR := fun b o ho => Q772.rwN_write32 (M + 0x1c#64) (X1 ||| FM) (hfr b o ho)
  have hY : ∀ b, ((m b).write32 (M + 0x1c#64) (X1 ||| FM)).read64
      ((s false).sp + 0xffffffffffffffe0#64 + 8#64) = (s false).regs.read 30 := fun b => by
    have := rd b 8 (by omega)
    rw [show (s false).sp + 0xffffffffffffffe0#64 + BitVec.ofNat 64 8 =
      (s false).sp + 0xffffffffffffffe0#64 + 8#64 from rfl] at this
    rw [this, hf8 b, c.x30 b]
  refine epiN (m := fun b => (m b).write32 (M + 0x1c#64) (X1 ||| FM))
    (Y := (s false).regs.read 30) hT3 (B_add _) hlt (fun b => c.sp b)
    (B_al h32 (by have := c.al false; exact this)) (fun b => c.ra_ne b _ (by decide) (by decide))
    hR hY (fun T4 hT4 => ?_)
  -- the registers at the return
  have hT5 : ∀ b, SV (eB (s b) l) (T4 b) ((s b).regs.read 30) (s b).sp
      ((m b).write32 (M + 0x1c#64) (X1 ||| FM))
      (upd (upd (upd (upd (upd (upd (u b) 0#5 0#64) 1#5 0#64) 19#5
        (((m b).write32 (M + 0x1c#64) (X1 ||| FM)).read64
          ((s false).sp + 0xffffffffffffffe0#64 + 0x10#64))) 20#5
        (((m b).write32 (M + 0x1c#64) (X1 ||| FM)).read64
          ((s false).sp + 0xffffffffffffffe0#64 + 0x10#64 + 8#64))) 29#5
        (((m b).write32 (M + 0x1c#64) (X1 ||| FM)).read64
          ((s false).sp + 0xffffffffffffffe0#64))) 30#5 ((s false).regs.read 30)) none (s b).os :=
    fun b => ((hT4 b).cast_q837l (c.x30 b).symm (c.sp b).symm rfl (fun _ => rfl))
  have hQ : QN env p s T4 := by
   refine finalN c w (E := fun b => eB (s b) l) (A := A) (fun b => ⟨rfl, rfl, rfl⟩) rfl hT5
    (fun b j hj => ?_) (by simp [upd]) (by simp [upd]) hW hA hML hrs (fun b => ?_)
   · -- callee-saved registers
     have r16 : ((m b).write32 (M + 0x1c#64) (X1 ||| FM)).read64
         ((s false).sp + 0xffffffffffffffe0#64 + 0x10#64) = (s b).regs.read 19 :=
       (rd b 0x10 (by omega)).trans (hf16 b)
     have r24 : ((m b).write32 (M + 0x1c#64) (X1 ||| FM)).read64
         ((s false).sp + 0xffffffffffffffe0#64 + 0x10#64 + 8#64) = (s b).regs.read 20 := by
       rw [e18, rd b 0x18 (by omega), ← e18]; exact hf24 b
     have r0 : ((m b).write32 (M + 0x1c#64) (X1 ||| FM)).read64
         ((s false).sp + 0xffffffffffffffe0#64) = (s b).regs.read 29 := by
       have := rd b 0 (by omega); rw [e0] at this; rw [this]; exact hf0 b
     by_cases j30 : j = 30#5
     · subst j30; simp [upd]; exact (c.x30 b).symm
     by_cases j29 : j = 29#5
     · subst j29; simp [upd, r0]
     by_cases j20 : j = 20#5
     · subst j20; simp [upd, r24]
     by_cases j19 : j = 19#5
     · subst j19; simp [upd, r16]
     have j0 : j ≠ 0#5 := by rintro rfl; simp at hj
     have j1 : j ≠ 1#5 := by rintro rfl; simp at hj
     have j2 : j ≠ 2#5 := by rintro rfl; simp at hj
     have j3 : j ≠ 3#5 := by rintro rfl; simp at hj
     have h20 : 21 ≤ j.toNat := by
       rcases Nat.lt_or_ge j.toNat 21 with h | h
       · exfalso
         rcases (show j.toNat = 19 ∨ j.toNat = 20 by omega) with e | e
         · exact j19 (BitVec.eq_of_toNat_eq (by simpa using e))
         · exact j20 (BitVec.eq_of_toNat_eq (by simpa using e))
       · exact h
     simp only [upd, j30, j29, j20, j19, j0, j1, if_false]
     rw [uj b j j0 j3]
     simp only [upd, j2, if_false]
     exact hv b j h20 j29
   · have hp := hP b (T4 b) (hT5 b).mem (hT5 b).os (hT5 b).tp
     simpa [upd] using hp

  exact Arm64Ct.treach_done (fun b => Or.inl (hQ.1 b)) hQ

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

theorem sw32 (z : BitVec 32) : (BitVec.setWidth 64 z).setWidth 32 = z := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  have := z.isLt
  omega

theorem and3_of {x : BitVec 64} (h : x.toNat % 4 = 0) : x &&& 3#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show (3 : Nat) % 2 ^ 64 = 2 ^ 2 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  simpa using h

theorem x_cbnz32T (u : State) (t : BitVec 5) (off : BitVec 64) (z : BitVec 32)
    (h : u.regs.read t = BitVec.setWidth 64 z) (hz : z ≠ 0#32) (ht : (t == 31#5) = false) :
    execInstPure (.cbz .W32 true (.gpr t) off) u = { u with pc := u.pc + off } := by
  have hz' : BitVec.setWidth 64 z ≠ 0#64 := fun e => hz (by rw [← sw32 z, e]; rfl)
  simp [execInstPure, CpuState.readReg, CpuState.readReg32, CpuState.readReg64, ht, h,
    CpuState.setPC, sw32, hz, hz']

theorem x_cbnz32F (u : State) (t : BitVec 5) (off : BitVec 64)
    (h : u.regs.read t = 0#64) (ht : (t == 31#5) = false) :
    execInstPure (.cbz .W32 true (.gpr t) off) u = { u with pc := u.pc + 4#64 } := by
  simp [execInstPure, CpuState.readReg, CpuState.readReg32, CpuState.readReg64, ht, h,
    CpuState.advancePC]

theorem c_eqF (x y : BitVec 32) :
    ConditionHolds .EQ (fsub32 (BitVec.setWidth 64 x) (BitVec.setWidth 64 y)) = decide (x = y) := by
  simp only [ConditionHolds, Q812CF4.fsub32_z', sw32]

theorem rd_w32_congr {m₁ m₂ : Memory} {a : BitVec 64} (h : m₁.read8 a = m₂.read8 a)
    (X : BitVec 64) (v : BitVec 32) : (m₁.write32 X v).read8 a = (m₂.write32 X v).read8 a := by
  unfold Mem.write32
  simp only [Q772.read8_write8]
  repeat' split
  all_goals first | rfl | exact h

theorem meta_al {st : MallocngState} (hsi : StateInv st) {x : GroupDesc} (hx : x ∈ st.groups) :
    (x.metaAddr + 0x1c#64) &&& 3#64 = 0#64 := by
  obtain ⟨B, k, hB, hT, hk, he⟩ := metaForm hsi hx
  apply and3_of
  rw [he, add_ofNat_add_q837l, toNat_add_ofNat_q837l _ _ (by omega)]
  omega

/-! ## The freed-bit state as `stM` -/

theorem gm_fF (gid : Nat) (fm : BitVec 32) : GM (fF gid fm) := by
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩ <;> unfold fF <;> split <;> rfl

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {k : State → State} {g : GroupDesc}
  {h3 : BitVec 8 × BitVec 16} {req off : Nat}

theorem VD.stF_eq' (V : VD p.st p.gPos p.idx g h3 req off) (fm : BitVec 32) :
    stF p.st g fm = stM p.st (fF g.groupId fm) p.st.activeRings := by
  unfold stF stM
  congr 1
  refine List.map_congr_left (fun x hx => ?_)
  unfold fF
  by_cases h : x.groupId = g.groupId
  · rw [uG_eq h, if_pos h, V.eq hx h]
  · rw [uG_ne h, if_neg h]

/-! ## The entry -/

/-- The entry run with the contract's values. -/
theorem NC.entry {Q : (Bool → State) → Prop} (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off)
    (H : ∀ T : Bool → State, (∀ b, ∃ u : BitVec 5 → BitVec 64,
      SV (s b) (T b) 0x100b36c#64 ((s false).sp + 0xffffffffffffffe0#64)
        (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) u
        (some (fsub32 (BitVec.setWidth 64 ((1#32 <<< p.idx) + (g.freedMask ||| g.availMask)))
          (BitVec.setWidth 64 ((2#32 <<< g.lastIdx) - 1#32)))) (s b).os ∧
      u 0#5 = BitVec.ofNat 64 g.sc ∧ u 1#5 = BitVec.setWidth 64 (1#32 <<< p.idx) ∧
      u 3#5 = BitVec.setWidth 64 (g.freedMask ||| g.availMask) ∧
      u 6#5 = BitVec.setWidth 64 (BitVec.ofNat 32 g.lastIdx) ∧
      u 19#5 = g.metaAddr ∧ u 29#5 = (s false).sp + 0xffffffffffffffe0#64 ∧
      ∀ j : BitVec 5, 20 ≤ j.toNat → j ≠ 29#5 → u j = (s b).regs.read j) → TR k s T Q) :
    TR k s s Q := by
  have VS := V.vs
  have hwf := VS.wf
  obtain ⟨_, _, _, _, _, hli, _, hfr, hsc9, _, _, _, _, _, _, _, hlen, _⟩ := hwf
  have hli' : g.lastIdx < 32 := hli
  have hsc' : g.sc < 64 := by unfold MMAP_SC at hsc9; have : g.sc < 48 ∨ g.sc = 63 := hsc9; omega
  have hidx : p.idx < 32 := by
    have := V.hidx
    have hl : g.slots.length = g.lastIdx + 1 := by simpa [gw] using hlen
    omega
  obtain ⟨hl, hs⟩ := zF_dec hli' hsc' hfr
  have hw := c.win V
  refine entryN (M := g.metaAddr) (idx := p.idx) (last := g.lastIdx) (sc := g.sc)
    (F8 := (Q812C.zF g).extractLsb' 0 8)
    (F16 := (Q812C.zF g).extractLsb' 8 8 ++ (Q812C.zF g).extractLsb' 0 8)
    (AV := g.availMask) (FM := g.freedMask)
    (fun b => Q772.code_of_loaded (c.ld b)) c.run c.dit c.pc (fun b => c.sp b) (c.al false) hw.1
    (fun b => c.ra_ne b _ (by decide) (by decide)) (fun b => (c.regs V b).1)
    (fun b => (c.regs V b).2.1) hidx hl hs (fun b a ha => (hw.2 b a ha).2.1)
    (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_) H
  · have := Q812C.u64_low (c.meta V b).1
    exact ⟨this.2.2.1, this.2.2.2⟩
  · have := Q812C.u64_low (c.meta V b).1
    exact ⟨this.1, this.2.1⟩
  · exact Q812C.u32_read (c.meta V b).2.1
  · exact Q812C.u32_read (c.meta V b).2.2

/-! ## The frame's facts -/

theorem NC.frw (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool) :
    Q772.Wrote (Win (s false).sp 0x20) (s b).mem (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) :=
  nM_wrote (c.win V).1 (fun a ha => ((c.win V).2 b a ha).2.1)

theorem NC.frRw (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool) (o : Nat)
    (ho : o + 8 ≤ 0x20) :
    Q772.RwN (nM (s b) ((s false).sp + 0xffffffffffffffe0#64))
      ((s false).sp + 0xffffffffffffffe0#64 + BitVec.ofNat 64 o) 8 :=
  (c.frw V b).rwN (win_rwN32 (c.win V).1 (fun a ha => ((c.win V).2 b a ha).2.1) o ho)

/-- The two runs' frames agree outside the secrets after the call. -/
theorem NC.frML (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) :
    ML (nSecOut p (s false)).mem (nM (s false) ((s false).sp + 0xffffffffffffffe0#64))
      (nM (s true) ((s false).sp + 0xffffffffffffffe0#64)) := by
  have hlow := c.low
  obtain ⟨-, -, -, -, -, -, lm, -⟩ := hlow
  refine nM_ML (fun a ha => lm a (fun h => ha (Or.inl h))) (fun o ho i hi => ?_)
  exact Or.inr ((c.win V).2 false _ (win32_set (c.win V).1 o ho i hi)).1

/-- The bytes of the frame window: in the footprint, read-write, neither frozen nor in the GOT. -/
theorem NC.winA (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool) {a : BitVec 64}
    (ha : Win (s false).sp 0x20 a) :
    MFp p.L p.st p.rs p.fl p.stackLo (s b) a ∧ IsRw (s b).mem a ∧ ¬ FrozenStatic a ∧ ¬ InGot a := by
  obtain ⟨h1, h2, h3', -⟩ := (c.win V).2 b a ha
  exact ⟨Or.inr (Or.inr (Or.inr (Or.inl h1))), h2, fun hf => h3' (frozen_image hf),
    fun hg => h3' (frozen_image (Or.inl hg))⟩

/-- The `freed_mask` bytes: in the footprint, read-write, neither frozen nor in the GOT. -/
theorem NC.fwA (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool) {a : BitVec 64}
    (ha : FW g.metaAddr a) :
    MFp p.L p.st p.rs p.fl p.stackLo (s b) a ∧ IsRw (s b).mem a ∧ ¬ FrozenStatic a ∧ ¬ InGot a := by
  obtain ⟨i, hi, rfl⟩ := ha
  rw [fw_eq]
  obtain ⟨h1, -, h3'⟩ := c.metaFp V (y := 28 + i) (by omega)
  have hgr := (c.mb b).1.2.2.2.1 g V.mem
  have hrw := (hgr.2.2.2.2.1 i (by simp [leBytes32]; omega)).1
  rw [add_ofNat_add_q837l] at hrw
  exact ⟨Or.inl h1, hrw, fun hf => h3' (frozen_image hf), fun hg => h3' (frozen_image (Or.inl hg))⟩

/-! ## The freed-bit post -/

/-- The postcondition's clauses for the freed-bit state. -/
theorem postA (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool) (fm : BitVec 32)
    (hinv : StateInv (stF p.st g fm) ∧ MExtraInv (stF p.st g fm) ∧ NoEmptyTrimmed (stF p.st g fm))
    (u : State) (htp : u.tpidrEl0 = (s b).tpidrEl0)
    (hu : u.mem = (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)).write32 (g.metaAddr + 0x1c#64) fm)
    (hos : u.os = (s b).os) :
    StateInv (stF p.st g fm) ∧ AvailNotLazy u (stF p.st g fm) ∧ MExtraInv (stF p.st g fm) ∧
      NoEmptyTrimmed (stF p.st g fm) ∧ MBody env p.L (stF p.st g fm) p.rs p.fl u ∧
      FreedMap env p.L p.st (stF p.st g fm) p.rs 0#64 0#64 := by
  have VS := V.vs
  have hrw : Q772.RwN (s b).mem (g.metaAddr + 0x1c#64) 4 := by
    intro i hi
    have := ((c.mb b).1.2.2.2.1 g V.mem).2.2.2.2.1 i (by simp [leBytes32]; omega)
    exact this.1
  -- the store on the entry memory
  let u1 : State := { s b with mem := (s b).mem.write32 (g.metaAddr + 0x1c#64) fm }
  have W1 : Q772.Wrote (FW g.metaAddr) (s b).mem u1.mem :=
    Q772.Wrote.w32 _ (fun i hi => ⟨i, hi, rfl⟩) hrw
  have hrep0 : MRep (s b) (sU (withUserSlot p.st p.gPos p.idx req off) V.gW p.idx (.free (some h3))
      V.gW.freedMask p.st.nextAllocId) := by
    rw [← V.pst]; exact (c.mb b).1
  have hrep1 := mrepF (fm := fm) V.hsi (c.msepW V) V.wmem rfl hrep0 (s2 := u1) rfl rfl rfl
  rw [← V.stF_eq, V.stF_eq'] at hrep1
  rw [V.stF_eq'] at hinv ⊢
  have hpv1 : ∀ a, u1.mem.perm a = (s b).mem.perm a ∧ u1.mem.vmMeta a = (s b).mem.vmMeta a :=
    fun a => ⟨W1.perm a, W1.vm a⟩
  have himg1 : ∀ a, InImage a → ¬ HeapStatic a → u1.mem.read8 a = (s b).mem.read8 a := by
    intro a ha _
    refine W1.rd a (fun hw => ?_)
    obtain ⟨i, hi, rfl⟩ := hw
    rw [fw_eq] at ha
    exact (c.metaFp V (y := 28 + i) (by omega)).2.2 ha
  have P1 := postM c V (gm_fF g.groupId fm) b hinv hrep1 hpv1 himg1
  -- the frame on top
  have WF := c.frw V b
  have hF : HeapFrame env p.L u1 u := by
    refine ⟨fun a => ?_, fun a hl ho _ => ?_, by rw [hos], by rw [hos],
      by show u.os.physMemAvail = (s b).os.physMemAvail; rw [hos], htp⟩
    · rw [hu]
      exact ⟨((Q772.Wrote.w32 (A := fun _ => True) fm (fun _ _ => trivial) (WF.rwN hrw)).perm a).trans
          ((WF.perm a).trans (W1.perm a).symm),
        ((Q772.Wrote.w32 (A := fun _ => True) fm (fun _ _ => trivial) (WF.rwN hrw)).vm a).trans
          ((WF.vm a).trans (W1.vm a).symm)⟩
    · rw [hu]
      exact rd_w32_congr (WF.rd a (fun hw => ho ((c.win V).2 b a hw).2.2.2)) _ _
  have hB := mbody_frame hinv.1 P1.2.2.2.2.1 hF
  have hpv : ∀ a, u.mem.perm a = (s b).mem.perm a ∧ u.mem.vmMeta a = (s b).mem.vmMeta a :=
    fun a => ⟨(hF.1 a).1.trans (hpv1 a).1, (hF.1 a).2.trans (hpv1 a).2⟩
  exact ⟨hinv.1, Q812X4.availNotLazy_pure (Q812X4.availNotLazy_pv (c.anl b) hpv) rfl rfl, hinv.2.1,
    hinv.2.2, hB, P1.2.2.2.2.2⟩

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_A3
/-!
# q812 `nontrivial_free` (Brief S): case A, the slot's bit joins `freed_mask`

`caseA`: the group does not become all free (`self + mask ≠ all`) and has a bit set in a mask
(`mask ≠ 0`): `b.eq` not taken, `cbnz w3` to the `a_or` tail. The new state is
`stF p.st g (freed ||| self)`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812NF

open Q812C (TR rd_wr upd fsub32)
open Q812L2
open Q812CF4 (ML)

theorem si_off {st : MallocngState} (hsi : StateInv st) :
    ∀ g ∈ st.groups,
      (g.sc ≥ 48 ∨ ∀ (hsc : g.sc < st.activeRings.length), g.groupId ∉ st.activeRings[g.sc]'hsc) →
        g.prevMeta = 0#64 ∧ g.nextMeta = 0#64 ∧
        (g.sc < 48 → g.availMask = 0#32 ∧ g.freedMask = 0#32) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hsi
  exact h.2

theorem wf_str {st : MallocngState} {x : GroupDesc} (h : GroupWf st x) :
    x.sc < 48 → (x.availMask ≠ 0#32 ∨ x.freedMask ≠ 0#32) → sizeClassStride x.sc ≤ x.stride := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h14, _⟩ := h
  exact h14

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {k : State → State} {g : GroupDesc}
  {h3 : BitVec 8 × BitVec 16} {req off : Nat}

theorem or_ne {a f : BitVec 32} (h : f ||| a ≠ 0#32) : a ≠ 0#32 ∨ f ≠ 0#32 := by
  by_cases ha : a = 0#32
  · by_cases hf : f = 0#32
    · exact absurd (by rw [ha, hf]; rfl) h
    · exact Or.inr hf
  · exact Or.inl ha

/-- The facts of the freed-bit state when the group keeps a bit in a mask. -/
theorem VD.invA (V : VD p.st p.gPos p.idx g h3 req off)
    (hne : 1#32 <<< p.idx + (g.availMask ||| g.freedMask) ≠ (2#32 <<< g.lastIdx) - 1#32)
    (hm : g.freedMask ||| g.availMask ≠ 0#32) :
    StateInv (stF p.st g (g.freedMask ||| 1#32 <<< p.idx)) ∧
      MExtraInv (stF p.st g (g.freedMask ||| 1#32 <<< p.idx)) ∧
      NoEmptyTrimmed (stF p.st g (g.freedMask ||| 1#32 <<< p.idx)) := by
  have VS := V.vs
  refine V.inv_stF (fun h48 => by have := wf_str VS.wf h48 (or_ne hm); exact this) (fun hr h48 => ?_) hne
  have hoff := si_off V.hsi _ V.wmem (by rw [V.w]; exact hr)
  have := (hoff.2.2 h48)
  exact hm (by rw [show g.freedMask = V.gW.freedMask from rfl, show g.availMask = V.gW.availMask from rfl,
    this.1, this.2]; rfl)

/-- Case A. -/
theorem caseA (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off)
    (hne : 1#32 <<< p.idx + (g.availMask ||| g.freedMask) ≠ (2#32 <<< g.lastIdx) - 1#32)
    (hm : g.freedMask ||| g.availMask ≠ 0#32) : TR k s s (QN env p s) := by
  have hw := c.win V
  have h32 := hw.1
  have hlt := c.hlt h32
  refine c.entry V (fun T hT => ?_)
  obtain ⟨u, hU⟩ := Q812CF4.bchoose hT
  have hne' : (1#32 <<< p.idx) + (g.freedMask ||| g.availMask) ≠ (2#32 <<< g.lastIdx) - 1#32 := by
    rw [BitVec.or_comm]; exact hne
  refine Q812CF4.sBc (fun b => (hU b).1) hlt 0xa36c .EQ 0x1c#64 0x100b370#64 rfl
    (by rw [c_eqF, decide_eq_false hne']; rfl) (fun T2 hT2 => ?_)
  refine stJ_q837l hT2 hlt 0xa370 (.cbz .W32 true (.gpr 3#5) 0x424#64) 0x100b794#64 rfl (fun b => ?_)
    (fun T3 hT3 => ?_)
  · rw [x_cbnz32T _ 3#5 _ (g.freedMask ||| g.availMask)
      (by rw [(hT2 b).regs]; exact (hU b).2.2.2.1) hm rfl, (hT2 b).pc]; rfl
  have hrw : ∀ b, Q772.RwN (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) (g.metaAddr + 0x1c#64) 4 :=
    fun b => Q812C.rwN_of (c.meta V b).2.2 4 (by simp [leBytes32])
  refine aorTail c (m := fun b => nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) (v := u)
    (M := g.metaAddr) (X1 := 1#32 <<< p.idx) (FM := g.freedMask)
    (A := fun b a => Win (s false).sp 0x20 a ∨ FW g.metaAddr a)
    ⟨stF p.st g (g.freedMask ||| 1#32 <<< p.idx), p.rs, 0, 0⟩ (fun b => (hT3 b).weak) h32
    (fun b => (hU b).2.2.2.2.2.1) (fun b => (hU b).2.2.1) (fun b j h1 h2 => (hU b).2.2.2.2.2.2.2 j (by omega) h2)
    (by have := meta_al V.hsi V.wmem; exact this) hrw (fun b => (Q812C.u32_read (c.meta V b).2.2).1)
    (fun i hi => c.metaWin' V 28 (n := 4) (by omega) i hi) (fun b o ho => c.frRw V b o ho)
    (fun b => (nM_rd (s b) _).1) (fun b => (nM_rd (s b) _).2.1) (fun b => (nM_rd (s b) _).2.2.1)
    (fun b => (nM_rd (s b) _).2.2.2)
    (fun b => ((c.frw V b).mono_q837l (fun a h => Or.inl h)).trans_q837l
      (Q772.Wrote.w32 _ (fun i hi => Or.inr ⟨i, hi, rfl⟩) (hrw b)))
    (fun b a ha => ha.elim (c.winA V b) (c.fwA V b))
    (fun a ha => Q812CF4.ML.w32 (c.frML V) _ _ a ha) rfl
    (fun b u' hu hos htp => ?_)
  exact postA c V b _ (V.invA hne hm) u' htp (by rw [hu, BitVec.or_comm]) hos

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

theorem sxtw_small (c : Nat) (h : c < 2 ^ 31) : sxtwV (BitVec.ofNat 64 c) = BitVec.ofNat 64 c := by
  unfold sxtwV
  have hb : (BitVec.ofNat 64 c)[31] = false := by
    have : (BitVec.ofNat 64 c).toNat < 2^31 := by simp; omega
    rw [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD]; exact Nat.testBit_lt_two_pow this
  simp [evalBitfield]
  apply BitVec.eq_of_toNat_eq
  simp [hb]
  rw [Nat.mod_eq_of_lt (by omega : c < 2 ^ 64)]
  rw [show (4294967295 : Nat) = 2 ^ 32 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]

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

/-- The `a_or` tail with the prologue's frame as memory and the freed-bit state. -/
theorem aorA (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) {T : Bool → State}
    {v : Bool → BitVec 5 → BitVec 64} {ps : Bool → Option PState}
    (hT : ∀ b, SV (s b) (T b) 0x100b794#64 ((s false).sp + 0xffffffffffffffe0#64)
      (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) (v b) (ps b) (s b).os)
    (h19 : ∀ b, v b 19#5 = g.metaAddr) (h1 : ∀ b, v b 1#5 = BitVec.setWidth 64 (1#32 <<< p.idx))
    (hv : ∀ b (j : BitVec 5), 21 ≤ j.toNat → j ≠ 29#5 → v b j = (s b).regs.read j)
    (hinv : StateInv (stF p.st g (g.freedMask ||| 1#32 <<< p.idx)) ∧
      MExtraInv (stF p.st g (g.freedMask ||| 1#32 <<< p.idx)) ∧
      NoEmptyTrimmed (stF p.st g (g.freedMask ||| 1#32 <<< p.idx))) :
    TR k s T (QN env p s) := by
  have h32 := (c.win V).1
  have hrw : ∀ b, Q772.RwN (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) (g.metaAddr + 0x1c#64) 4 :=
    fun b => Q812C.rwN_of (c.meta V b).2.2 4 (by simp [leBytes32])
  refine aorTail c (m := fun b => nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) (v := v)
    (M := g.metaAddr) (X1 := 1#32 <<< p.idx) (FM := g.freedMask)
    (A := fun b a => Win (s false).sp 0x20 a ∨ FW g.metaAddr a)
    ⟨stF p.st g (g.freedMask ||| 1#32 <<< p.idx), p.rs, 0, 0⟩ (fun b => (hT b).weak) h32
    h19 h1 hv
    (by have := meta_al V.hsi V.wmem; exact this) hrw (fun b => (Q812C.u32_read (c.meta V b).2.2).1)
    (fun i hi => c.metaWin' V 28 (n := 4) (by omega) i hi) (fun b o ho => c.frRw V b o ho)
    (fun b => (nM_rd (s b) _).1) (fun b => (nM_rd (s b) _).2.1) (fun b => (nM_rd (s b) _).2.2.1)
    (fun b => (nM_rd (s b) _).2.2.2)
    (fun b => ((c.frw V b).mono_q837l (fun a h => Or.inl h)).trans_q837l
      (Q772.Wrote.w32 _ (fun i hi => Or.inr ⟨i, hi, rfl⟩) (hrw b)))
    (fun b a ha => ha.elim (c.winA V b) (c.fwA V b))
    (fun a ha => Q812CF4.ML.w32 (c.frML V) _ _ a ha) rfl
    (fun b u' hu hos htp => ?_)
  exact postA c V b _ hinv u' htp (by rw [hu, BitVec.or_comm]) hos

/-- `0x100b370`–`0x100b75c` with `mask = 0`. -/
theorem qRun {Q : (Bool → State) → Prop} (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off)
    (hsc : g.sc < 48) {T : Bool → State} {u : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState}
    (hT : ∀ b, SV (s b) (T b) 0x100b370#64 ((s false).sp + 0xffffffffffffffe0#64)
      (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) (u b) (ps b) (s b).os)
    (u0 : ∀ b, u b 0#5 = BitVec.ofNat 64 g.sc) (u3 : ∀ b, u b 3#5 = 0#64)
    (u19 : ∀ b, u b 19#5 = g.metaAddr)
    (Hh : activeHeadMeta p.st g.sc = g.metaAddr → ∀ T' : Bool → State,
      (∀ b, ∃ v : BitVec 5 → BitVec 64, SV (s b) (T' b) 0x100b794#64
        ((s false).sp + 0xffffffffffffffe0#64) (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) v
        none (s b).os ∧ ∀ j : BitVec 5, j ≠ 0#5 → j ≠ 2#5 → j ≠ 3#5 → v j = u b j) → TR k s T' Q)
    (Hn : activeHeadMeta p.st g.sc ≠ g.metaAddr → ∀ T' : Bool → State,
      (∀ b, ∃ v : BitVec 5 → BitVec 64, SV (s b) (T' b) 0x100b760#64
        ((s false).sp + 0xffffffffffffffe0#64) (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) v
        none (s b).os ∧ v 0#5 = BitVec.ofNat 64 (g.sc + 10) ∧ v 2#5 = 0x1011218#64 ∧
        v 3#5 = activeHeadMeta p.st g.sc ∧
        ∀ j : BitVec 5, j ≠ 0#5 → j ≠ 2#5 → j ≠ 3#5 → v j = u b j) → TR k s T' Q) :
    TR k s T Q := by
  have hlt := c.hlt (c.win V).1
  refine stJ_q837l hT hlt 0xa370 (.cbz .W32 true (.gpr 3#5) 0x424#64) 0x100b374#64 rfl (fun b => ?_)
    (fun T1 hT1 => ?_)
  · rw [x_cbnz32F _ 3#5 _ (by rw [(hT b).regs]; exact u3 b) rfl, (hT b).pc]; rfl
  refine Q812L2.stF hT1 hlt 0xa374 (.addSubImm .W32 .SUBS .xzr (.gpr 0#5) 0x02f#12 false) 0x100b378#64
    (fun _ => fsub32 (BitVec.ofNat 64 g.sc) 47#64) rfl
    (fun b => by simp [(hT1 b).regs, (hT1 b).pc, fsub32, u0 b]) (fun T2 hT2 => ?_)
  refine Q812CF4.sBc hT2 hlt 0xa378 .LE 0x3cc#64 0x100b744#64 rfl
    (by rw [Q812C.c_le32 _ _ (by simp; omega) (by decide),
      decide_eq_true (show (BitVec.ofNat 64 g.sc).toNat ≤ (47#64 : BitVec 64).toNat by simp; omega)]; rfl)
    (fun T3 hT3 => ?_)
  refine stR_q837l hT3 hlt 0xa744 (.bitfield .W64 .SBFM (.gpr 0#5) (.gpr 0#5) 0 31) 0x100b748#64 0#5
    (fun _ => BitVec.ofNat 64 g.sc) rfl
    (fun b => by
      rw [x_sxtw _ 0#5 0#5 rfl rfl, (hT3 b).regs, u0 b, sxtw_small _ (by omega), (hT3 b).pc]; rfl)
    (fun T4 hT4 => ?_)
  refine stR_q837l hT4 hlt 0xa748 (.adr true (.gpr 2#5) 0x6000#64) 0x100b74c#64 2#5
    (fun _ => 0x1011000#64) rfl
    (fun b => by rw [x_adrp _ _ _ rfl, (hT4 b).pc]; rfl) (fun T5 hT5 => ?_)
  refine stR_q837l hT5 hlt 0xa74c (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) 0x00a#12 false) 0x100b750#64 0#5
    (fun _ => BitVec.ofNat 64 (g.sc + 10)) rfl
    (fun b => by
      rw [x_addi_q837l _ _ _ _ rfl rfl, (hT5 b).regs, (hT5 b).pc]
      simp only [upd_apply, if_pos rfl, if_neg (show (0#5 : BitVec 5) ≠ 2#5 by decide)]
      congr 2; apply BitVec.eq_of_toNat_eq; simp) (fun T6 hT6 => ?_)
  refine stR_q837l hT6 hlt 0xa750 (.addSubImm .W64 .ADD (.gpr 2#5) (.gpr 2#5) 0x218#12 false) 0x100b754#64 2#5
    (fun _ => 0x1011218#64) rfl
    (fun b => by
      rw [x_addi_q837l _ _ _ _ rfl rfl, (hT6 b).regs, (hT6 b).pc]
      simp only [upd_apply, if_neg (show (2#5 : BitVec 5) ≠ 0#5 by decide), if_pos rfl]; rfl)
    (fun T7 hT7 => ?_)
  have hah := fun b => Q812C.u64_read (c.ctx64 V b (j := 0x50 + 8 * g.sc) (by omega)
    (ctx_act (c.mb b).1.1 g.sc hsc))
  refine Q812CF4.sLd hT7 hlt 0xa754 .W64 .X64 3#5 (.RegOffset (.gpr 2#5) (.gpr 0#5) .UXTX 3)
    (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * g.sc)) (fun _ => activeHeadMeta p.st g.sc) rfl
    (fun b => by
      simp [(hT7 b).regs, mallocCtxAddr]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega)
    (fun b => (hah b).2) (fun b => by simp [(hah b).1]) (fun T8 hT8 => ?_)
  refine Q812L2.stF hT8 hlt 0xa758 (.addSubShift .W64 .SUBS .xzr (.gpr 3#5) (.gpr 19#5) .LSL 0) 0x100b75c#64
    (fun _ => fsub64 (activeHeadMeta p.st g.sc) g.metaAddr) rfl
    (fun b => by simp [(hT8 b).regs, (hT8 b).pc, fsub64, u19 b]) (fun T9 hT9 => ?_)
  by_cases he : activeHeadMeta p.st g.sc = g.metaAddr
  · refine Q812CF4.sBc hT9 hlt 0xa75c .EQ 0x38#64 0x100b794#64 rfl
      (by rw [Q812C.c_eq64, decide_eq_true he]; rfl) (fun T10 hT10 => Hh he T10 (fun b => ⟨_,
        (hT10 b).weak, fun j j0 j2 j3 => ?_⟩))
    simp [upd, j0, j2, j3]
  · refine Q812CF4.sBc hT9 hlt 0xa75c .EQ 0x38#64 0x100b760#64 rfl
      (by rw [Q812C.c_eq64, decide_eq_false he]; rfl) (fun T10 hT10 => Hn he T10 (fun b => ⟨_,
        (hT10 b).weak, by simp [upd], by simp [upd], by simp [upd], fun j j0 j2 j3 => ?_⟩))
    simp [upd, j0, j2, j3]

end


/-! ## The group heads its ring -/

theorem si_metas' {st : MallocngState} (hsi : StateInv st) :
    (st.groups.map GroupDesc.metaAddr).Nodup := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hsi
  exact h

theorem head_of {st : MallocngState} (hnd : (st.groups.map GroupDesc.metaAddr).Nodup)
    {x : GroupDesc} (hx : x ∈ st.groups) (h0 : x.metaAddr ≠ 0#64) {sc : Nat}
    (h : activeHeadMeta st sc = x.metaAddr) :
    (st.activeRings.getD sc []).head? = some x.groupId := by
  unfold activeHeadMeta at h
  split at h
  · exact absurd h.symm h0
  · rename_i gid hgid
    split at h
    · rename_i y hy
      have hym := List.mem_of_find?_eq_some hy
      have e := nodup_map_inj hnd hym hx h
      subst e
      have := List.find?_some hy
      simp only [beq_iff_eq] at this
      rw [hgid, this]
    · exact absurd h.symm h0

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {k : State → State} {g : GroupDesc}
  {h3 : BitVec 8 × BitVec 16} {req off : Nat}

theorem VD.metas (V : VD p.st p.gPos p.idx g h3 req off) :
    (p.st.groups.map GroupDesc.metaAddr).Nodup := by
  have h := si_metas' V.hsi
  rw [V.wgroups, List.map_set] at h
  have e : (p.st.groups.map GroupDesc.metaAddr).set p.gPos V.gW.metaAddr =
      p.st.groups.map GroupDesc.metaAddr :=
    set_self' (by simpa using V.gpos) (by rw [List.getElem_map, V.gget]; rfl)
  rwa [e] at h

theorem VD.wf (V : VD p.st p.gPos p.idx g h3 req off) :
    GroupWf (withUserSlot p.st p.gPos p.idx req off) V.gW := V.vs.wf

theorem VD.meta0 (V : VD p.st p.gPos p.idx g h3 req off) : g.metaAddr ≠ 0#64 := by
  obtain ⟨_, h, _⟩ := V.wf
  exact h

theorem VD.rlen (V : VD p.st p.gPos p.idx g h3 req off) : p.st.activeRings.length = 48 := by
  obtain ⟨_, _, _, _, _, h, _⟩ := V.hsi
  rw [V.w] at h
  exact h

/-- On its ring when it heads it. -/
theorem VD.ringH (V : VD p.st p.gPos p.idx g h3 req off) (hAH : activeHeadMeta p.st g.sc = g.metaAddr) :
    (g.sc ≥ 48 ∨ ∀ (hsc : g.sc < p.st.activeRings.length), g.groupId ∉ p.st.activeRings[g.sc]'hsc) →
      g.sc < 48 → False := by
  intro hr h48
  have hh := head_of V.metas V.mem V.meta0 hAH
  rcases hr with hr | hr
  · omega
  · have hl : g.sc < p.st.activeRings.length := by rw [V.rlen]; exact h48
    apply hr hl
    have e : p.st.activeRings.getD g.sc [] = p.st.activeRings[g.sc]'hl := by
      simp [List.getD_eq_getElem?_getD, hl]
    rw [e] at hh
    exact List.mem_of_getElem? (by
      rw [List.head?_eq_getElem?] at hh; exact hh)

/-- With `mask = 0` and the test `self + mask ≠ all`, the group has two slots or more. -/
theorem VD.last_pos (V : VD p.st p.gPos p.idx g h3 req off)
    (hne : 1#32 <<< p.idx + (g.availMask ||| g.freedMask) ≠ (2#32 <<< g.lastIdx) - 1#32)
    (hm0 : g.freedMask ||| g.availMask = 0#32) : g.lastIdx ≠ 0 := by
  intro h0
  have hl : g.slots.length = g.lastIdx + 1 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlen, _⟩ := V.wf
    simpa [gw] using hlen
  have hi : p.idx = 0 := by have := V.hidx; omega
  apply hne
  rw [hi, h0, BitVec.or_comm, hm0]
  rfl

theorem VD.sc48 (V : VD p.st p.gPos p.idx g h3 req off) (hl : g.lastIdx ≠ 0) : g.sc < 48 := by
  obtain ⟨_, _, _, _, _, _, _, _, h9, h10, _⟩ := V.wf
  have h9' : g.sc < 48 ∨ g.sc = 63 := h9
  rcases h9' with h | h
  · exact h
  · exact absurd (h10 h).1 hl

theorem stride_cls {x : GroupDesc} (h48 : x.sc < 48) (hl : x.lastIdx ≠ 0) :
    x.stride = sizeClassStride x.sc := by
  unfold GroupDesc.stride groupStride
  simp [h48, hl]

/-- Case QH: the group was full (`mask = 0`) and heads its active ring. -/
theorem caseQH (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off)
    (hne : 1#32 <<< p.idx + (g.availMask ||| g.freedMask) ≠ (2#32 <<< g.lastIdx) - 1#32)
    (hm0 : g.freedMask ||| g.availMask = 0#32) (hAH : activeHeadMeta p.st g.sc = g.metaAddr) :
    TR k s s (QN env p s) := by
  have hl := V.last_pos hne hm0
  have h48 := V.sc48 hl
  have hlt := c.hlt (c.win V).1
  refine c.entry V (fun T hT => ?_)
  obtain ⟨u, hU⟩ := Q812CF4.bchoose hT
  have hne' : (1#32 <<< p.idx) + (g.freedMask ||| g.availMask) ≠ (2#32 <<< g.lastIdx) - 1#32 := by
    rw [BitVec.or_comm]; exact hne
  refine Q812CF4.sBc (fun b => (hU b).1) hlt 0xa36c .EQ 0x1c#64 0x100b370#64 rfl
    (by rw [c_eqF, decide_eq_false hne']; rfl) (fun T2 hT2 => ?_)
  refine qRun c V h48 hT2 (fun b => (hU b).2.1) (fun b => by rw [(hU b).2.2.2.1, hm0]; rfl)
    (fun b => (hU b).2.2.2.2.2.1) (fun _ T' hT' => ?_) (fun h => absurd hAH h)
  obtain ⟨v, hV⟩ := Q812CF4.bchoose hT'
  have v19 : ∀ b, v b 19#5 = g.metaAddr := fun b => by
    rw [(hV b).2 _ (by decide) (by decide) (by decide)]; exact (hU b).2.2.2.2.2.1
  have v1 : ∀ b, v b 1#5 = BitVec.setWidth 64 (1#32 <<< p.idx) := fun b => by
    rw [(hV b).2 _ (by decide) (by decide) (by decide)]; exact (hU b).2.2.1
  have vh : ∀ b (j : BitVec 5), 20 ≤ j.toNat → j ≠ 29#5 → v b j = (s b).regs.read j :=
    fun b j h20 h29 => by
      rw [(hV b).2 j (by rintro rfl; simp at h20) (by rintro rfl; simp at h20)
        (by rintro rfl; simp at h20)]
      exact (hU b).2.2.2.2.2.2.2 j h20 h29
  refine aorA c V (v := v) (fun b => (hV b).1) v19 v1 (fun b j h h' => vh b j (by omega) h')
    (V.inv_stF (fun _ => by rw [stride_cls h48 hl]; exact Nat.le_refl _) (V.ringH hAH) hne)

end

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

section
variable {st : MallocngState} {g : GroupDesc} {idx : Nat} {ns : SlotStatus} {fm : BitVec 32}
  {N : Nat} {P Nx : GroupDesc → BitVec 64} {ar : List (List Nat)}

theorem mem_qS {y : GroupDesc} (hy : y ∈ (qS st g idx ns fm N P Nx ar).groups) :
    ∃ x ∈ st.groups, qG g idx ns fm P Nx x = y :=
  List.mem_map.1 hy

theorem qS_mem {x : GroupDesc} (hx : x ∈ st.groups) :
    qG g idx ns fm P Nx x ∈ (qS st g idx ns fm N P Nx ar).groups :=
  List.mem_map_of_mem (f := fun x => lk P Nx (uG g.groupId (gU g idx ns fm) x)) hx

theorem UQ.same (U : UQ st g idx ns fm N P Nx ar) {x : GroupDesc} (hx : x ∈ st.groups) :
    SameQ x (qG g idx ns fm P Nx x) := by
  by_cases h : x.groupId = g.groupId
  · rw [qG, uG_eq h, U.eq hx h]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [qG, uG_ne h]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem UQ.map {β : Type} (U : UQ st g idx ns fm N P Nx ar) (φ : GroupDesc → β)
    (hφ : ∀ x y, SameQ x y → φ y = φ x) :
    (qS st g idx ns fm N P Nx ar).groups.map φ = st.groups.map φ := by
  show (st.groups.map (qG g idx ns fm P Nx)).map φ = _
  rw [List.map_map]
  exact List.map_congr_left (fun x hx => hφ _ _ (U.same hx))

theorem UQ.ids (U : UQ st g idx ns fm N P Nx ar) :
    (qS st g idx ns fm N P Nx ar).groups.map GroupDesc.groupId = st.groups.map GroupDesc.groupId :=
  U.map _ (fun _ _ S => S.gid)

theorem UQ.metas (U : UQ st g idx ns fm N P Nx ar) :
    (qS st g idx ns fm N P Nx ar).groups.map GroupDesc.metaAddr = st.groups.map GroupDesc.metaAddr :=
  U.map _ (fun _ _ S => S.ma)

theorem UQ.lift (U : UQ st g idx ns fm N P Nx ar) {x : GroupDesc} (hx : x ∈ st.groups) :
    ∃ y ∈ (qS st g idx ns fm N P Nx ar).groups, SameQ x y :=
  ⟨_, qS_mem hx, U.same hx⟩

theorem UQ.slot (U : UQ st g idx ns fm N P Nx ar) {x : GroupDesc} (hx : x ∈ st.groups) (j : Nat)
    (hj : j < (qG g idx ns fm P Nx x).slots.length) :
    (x = g ∧ j = idx ∧ (qG g idx ns fm P Nx x).slots[j] = ns) ∨
    ((qG g idx ns fm P Nx x).slots[j] = x.slots[j]'(by rw [U.len hx] at hj; exact hj) ∧
      ¬ (x = g ∧ j = idx)) := by
  by_cases h : x.groupId = g.groupId
  · have e := U.eq hx h
    subst e
    by_cases hji : j = idx
    · subst hji; left; refine ⟨rfl, rfl, ?_⟩
      simp [qG, lk, uG, gU]
    · right
      refine ⟨?_, fun h' => hji h'.2⟩
      simp [qG, lk, uG, gU, List.getElem_set_ne (Ne.symm hji)]
  · right
    refine ⟨by simp only [qG, lk, uG_ne h], fun h' => h (h'.1 ▸ rfl)⟩

theorem UQ.sc (U : UQ st g idx ns fm N P Nx ar) {x y : GroupDesc} (hxy : SameQ x y) {j : Nat}
    {b : Bool} {sl : SlotStatus} (h : SC st x j b sl) : SC (qS st g idx ns fm N P Nx ar) y j b sl := by
  have hsa : y.slotAddr j = x.slotAddr j := by unfold GroupDesc.slotAddr; rw [hxy.ga, hxy.str]
  unfold SC at h ⊢
  split at h
  · exact h
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h
    refine ⟨a1, Nat.lt_of_lt_of_le a2 U.hN, a3, by rw [hxy.str]; exact a4,
      fun e => by rw [hxy.sc]; exact a5 e, fun e => by rw [hxy.mp]; rw [hxy.sc] at e; exact a6 e⟩
  · obtain ⟨a1, a2, a3, a4, cg, hcg, c1, c2, c3, c4, c5, c6, c7⟩ := h
    obtain ⟨cg', hcg', S⟩ := U.lift hcg
    refine ⟨a1, by rw [hxy.sc]; exact a2, a3, by rw [hxy.str]; exact a4, cg', hcg',
      by rw [S.gid]; exact c1, by rw [S.sc, hxy.sc]; exact c2, by rw [S.mp]; exact c3,
      by rw [S.ps, hxy.gid]; exact c4, by rw [S.nd, hxy.nd]; exact c5,
      by rw [S.ga, hsa]; exact c6, by rw [S.nb]; exact c7⟩

theorem UQ.bit (U : UQ st g idx ns fm N P Nx ar) {j : Nat} (hj : j ≠ idx) :
    ((g.availMask ||| fm).getLsbD j || decide (g.activeIdx < j)) =
      ((g.availMask ||| g.freedMask).getLsbD j || decide (g.activeIdx < j)) := by
  rw [BitVec.getLsbD_or, BitVec.getLsbD_or, U.fmo j hj]

theorem UQ.gwf (U : UQ st g idx ns fm N P Nx ar) {x : GroupDesc} (hx : x ∈ st.groups) :
    GroupWf (qS st g idx ns fm N P Nx ar) (qG g idx ns fm P Nx x) := by
  have hwf := si_wf U.hsi x hx
  have c23' : ∀ y : GroupDesc, SameQ x y → (y.sc < 48 → y.activeIdx < y.lastIdx →
      ∀ g2 ∈ (qS st g idx ns fm N P Nx ar).groups, g2.sc = y.sc → g2.activeIdx < g2.lastIdx →
        g2.groupId = y.groupId) := by
    intro y S h1 h2 g2 hg2 h3 h4
    obtain ⟨z, hz, rfl⟩ := mem_qS hg2
    have Sz := U.same hz
    have := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (S.sc ▸ h1)
      (by rw [← S.ai, ← S.li]; exact h2) z hz (by rw [← Sz.sc, h3, S.sc])
      (by rw [← Sz.ai, ← Sz.li]; exact h4)
    rw [Sz.gid, S.gid]; exact this
  by_cases h : x.groupId = g.groupId
  · have e := U.eq hx h
    subst e
    have S := U.same hx
    rw [qG, uG_eq h] at S ⊢
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
      c20, c21, c22, c23, c24⟩ := hwf
    refine ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, U.fm4, c15, c16,
      by simp [lk, gU, c17], U.fm1, c19, c20, U.fm2, U.fm3, c23' _ S, ?_⟩
    intro j hj
    show SC _ _ j _ _
    by_cases hji : j = idx
    · subst hji
      have e : (lk P Nx (gU x j ns fm)).slots[j]'hj = ns := by simp [lk, gU]
      rw [e]; exact U.hns
    · have hj' : j < x.slots.length := by simpa [lk, gU] using hj
      have e : (lk P Nx (gU x idx ns fm)).slots[j]'hj = x.slots[j]'hj' := by
        simp [lk, gU, List.getElem_set_ne (Ne.symm hji)]
      rw [e]
      show SC _ _ j (((x.availMask ||| fm).getLsbD j) || decide (x.activeIdx < j)) _
      rw [U.bit hji]
      exact U.sc S (sc_of (si_wf U.hsi x hx) j _)
  · have S := U.same hx
    rw [qG, uG_ne h] at S ⊢
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
      c20, c21, c22, c23, c24⟩ := hwf
    refine ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
      c20, c21, c22, c23' _ S, ?_⟩
    intro j hj
    show SC _ _ j _ _
    exact U.sc S (sc_of (si_wf U.hsi x hx) j hj)

theorem UQ.find (U : UQ st g idx ns fm N P Nx ar) (i : Nat) :
    fmeta (qS st g idx ns fm N P Nx ar) i = fmeta st i := by
  unfold fmeta
  show (match (st.groups.map (qG g idx ns fm P Nx)).find? (fun x => x.groupId == i) with
      | some x => x.metaAddr
      | none => 0#64) = _
  rw [List.find?_map]
  have : ((fun x : GroupDesc => x.groupId == i) ∘ qG g idx ns fm P Nx) =
      (fun x => x.groupId == i) := by
    funext x
    show ((qG g idx ns fm P Nx x).groupId == i) = (x.groupId == i)
    by_cases h : x.groupId = g.groupId
    · rw [qG, uG_eq h, h]; rfl
    · rw [qG, uG_ne h]; rfl
  rw [this]
  cases hf : st.groups.find? (fun x => x.groupId == i) with
  | none => rfl
  | some x =>
    have hx := List.mem_of_find?_eq_some hf
    show (qG g idx ns fm P Nx x).metaAddr = x.metaAddr
    exact (U.same hx).ma

end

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

theorem si_rings' {st : MallocngState} (hsi : StateInv st) (sc : Nat) (hsc : sc < st.activeRings.length) :
    ∀ gid ∈ st.activeRings[sc]'hsc, ∃ g ∈ st.groups, g.groupId = gid ∧ g.sc = sc := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hsi
  exact (h sc hsc).2.1

section
variable {st : MallocngState} {g : GroupDesc} {idx : Nat} {ns : SlotStatus} {fm : BitVec 32}
  {N : Nat}

theorem eR_eq (hsi : StateInv st) (h48 : g.sc < 48) :
    ∃ hsc : g.sc < st.activeRings.length, st.activeRings[g.sc]'hsc = eR st g := by
  have h6 : st.activeRings.length = 48 := hsi.2.2.2.2.2.1
  refine ⟨by omega, ?_⟩
  simp [eR, List.getD, List.getElem?_eq_getElem (show g.sc < st.activeRings.length by omega)]

/-- A group whose id is on `g`'s ring has `g`'s class. -/
theorem eR_sc (hsi : StateInv st) (h48 : g.sc < 48) {x : GroupDesc} (hx : x ∈ st.groups)
    (h : x.groupId ∈ eR st g) : x.sc = g.sc := by
  obtain ⟨hsc, e⟩ := eR_eq hsi h48
  rw [← e] at h
  obtain ⟨z, hz, h1, h2⟩ := si_rings' hsi g.sc hsc _ h
  rw [← nodup_map_inj (si_ids hsi) hz hx h1]; exact h2

/-- `queue` keeps the links of a group off `g`'s ring. -/
theorem eP_off {x : GroupDesc} (h1 : x.groupId ≠ g.groupId) (h2 : x.groupId ∉ eR st g) :
    eP st g x = x.prevMeta := by
  unfold eP
  rw [if_neg h1, if_neg (fun h => h2 (List.mem_of_head? h))]

theorem eN_off {x : GroupDesc} (h1 : x.groupId ≠ g.groupId) (h2 : x.groupId ∉ eR st g) :
    eN st g x = x.nextMeta := by
  unfold eN
  rw [if_neg h1, if_neg (fun h => h2 (List.mem_of_getLast? h))]

theorem eAr_get {sc : Nat} (hsc : sc < (eAr st g).length) :
    (eAr st g)[sc]'hsc = if g.sc = sc then eR st g ++ [g.groupId]
      else st.activeRings[sc]'(by rw [eAr_len] at hsc; exact hsc) := by
  simp only [eAr, List.getElem_set]

theorem eAr_mem_self {sc : Nat} (hsc : sc < (eAr st g).length) (h : g.sc = sc) :
    g.groupId ∈ (eAr st g)[sc]'hsc := by
  rw [eAr_get hsc, if_pos h]; simp

theorem mem_getD_of'' {l : List (List Nat)} {sc : Nat} (hsc : sc < l.length) {a : Nat}
    (h : a ∈ l[sc]'hsc) : a ∈ l.getD sc [] := by
  simp only [List.getD, List.getElem?_eq_getElem hsc, Option.getD_some]; exact h

theorem eAr_mem_of {sc sc' a : Nat} (e : sc = sc') (hsc : sc' < st.activeRings.length)
    (hsc2 : sc < (eAr st g).length) (hm : a ∈ st.activeRings[sc']'hsc) : a ∈ (eAr st g)[sc]'hsc2 := by
  subst e
  rw [eAr_get hsc2]
  split
  · rename_i h
    apply List.mem_append_left
    have := mem_getD_of'' hsc hm
    rw [← h] at this; exact this
  · exact hm

end

section
variable {st : MallocngState} {g : GroupDesc} {idx : Nat} {ns : SlotStatus} {fm : BitVec 32}
  {N : Nat} {P Nx : GroupDesc → BitVec 64} {ar : List (List Nat)}

theorem si_ring {X : MallocngState} (hsi : StateInv X) (sc : Nat) (hsc : sc < X.activeRings.length) :
    RingOk X sc (X.activeRings[sc]'hsc) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hsi
  exact h sc hsc

theorem UQ.qfm (U : UQ st g idx ns fm N (eP st g) (eN st g) (eAr st g)) (hfm : fm ≠ 0#32)
    {x : GroupDesc} (hx : x ∈ st.groups) (h : x.freedMask ≠ 0#32) :
    (qG g idx ns fm (eP st g) (eN st g) x).freedMask ≠ 0#32 := by
  by_cases e : x.groupId = g.groupId
  · rw [qG, uG_eq e]; exact hfm
  · rw [qG, uG_ne e]; exact h

/-- A ring of another class. -/
theorem UQ.ringOther (U : UQ st g idx ns fm N (eP st g) (eN st g) (eAr st g)) (h48 : g.sc < 48)
    (hfm : fm ≠ 0#32) {sc : Nat} (hs : g.sc ≠ sc) (hsc : sc < st.activeRings.length) :
    RingOk (qS st g idx ns fm N (eP st g) (eN st g) (eAr st g)) sc (st.activeRings[sc]'hsc) := by
  have hsi := U.hsi
  obtain ⟨d1, d2, d3, d4⟩ := si_ring hsi sc hsc
  have hsc' : ∀ x ∈ st.groups, x.groupId ∈ st.activeRings[sc]'hsc → x.sc = sc := by
    intro x hx hm
    obtain ⟨z, hz, h1, h2⟩ := d2 _ hm
    rw [← nodup_map_inj (si_ids hsi) hz hx h1]; exact h2
  have hoff : ∀ x ∈ st.groups, x.groupId ∈ st.activeRings[sc]'hsc →
      x.groupId ≠ g.groupId ∧ x.groupId ∉ eR st g := by
    intro x hx hm
    refine ⟨fun e => hs ?_, fun hm' => hs ?_⟩
    · rw [← U.eq hx e]; exact hsc' x hx hm
    · rw [← eR_sc hsi h48 hx hm']; exact hsc' x hx hm
  refine ⟨d1, fun i hi => ?_, fun i hi y hy hyi => ?_, fun i hi y hy hyi => ?_⟩
  · obtain ⟨x, hx, h1, h2⟩ := d2 i hi
    have Sx := U.same hx
    exact ⟨_, qS_mem hx, by rw [Sx.gid]; exact h1, by rw [Sx.sc]; exact h2⟩
  · obtain ⟨x, hx, rfl⟩ := mem_qS hy
    have Sx := U.same hx
    rw [Sx.gid] at hyi
    obtain ⟨a1, a2⟩ := d3 i hi x hx hyi
    exact ⟨by rw [Sx.av]; exact a1, U.qfm hfm hx a2⟩
  · obtain ⟨x, hx, rfl⟩ := mem_qS hy
    have Sx := U.same hx
    rw [Sx.gid] at hyi
    have hm : x.groupId ∈ st.activeRings[sc]'hsc := by rw [hyi]; exact List.getElem_mem hi
    obtain ⟨o1, o2⟩ := hoff x hx hm
    have := d4 i hi x hx hyi
    have hl : (st.activeRings[sc]'hsc).map (fmeta (qS st g idx ns fm N (eP st g) (eN st g) (eAr st g))) =
        (st.activeRings[sc]'hsc).map (fmeta st) :=
      List.map_congr_left (fun i _ => U.find i)
    show (lk (eP st g) (eN st g) (uG g.groupId (gU g idx ns fm) x)).prevMeta = _ ∧
      (lk (eP st g) (eN st g) (uG g.groupId (gU g idx ns fm) x)).nextMeta = _
    rw [hl, uG_ne o1]
    exact ⟨by show eP st g x = _; rw [eP_off o1 o2]; exact this.1,
      by show eN st g x = _; rw [eN_off o1 o2]; exact this.2⟩

/-- `g`'s ring, with `g` appended. -/
theorem UQ.ringSame (U : UQ st g idx ns fm N (eP st g) (eN st g) (eAr st g)) (h48 : g.sc < 48)
    (hoff : g.groupId ∉ eR st g) (hfm : fm ≠ 0#32) (hav : g.availMask = 0#32) :
    RingOk (qS st g idx ns fm N (eP st g) (eN st g) (eAr st g)) g.sc (eR st g ++ [g.groupId]) := by
  have hsi := U.hsi
  obtain ⟨hsc0, hR⟩ := eR_eq hsi h48
  have hold : RingOk st g.sc (eR st g) := hR ▸ si_ring hsi g.sc hsc0
  obtain ⟨d1, d2, d3, d4⟩ := hold
  have hne : ∀ x ∈ st.groups, x.groupId ∈ eR st g → x.groupId ≠ g.groupId :=
    fun x hx hm e => hoff (e ▸ hm)
  have hA : (eR st g ++ [g.groupId]).map
      (fmeta (qS st g idx ns fm N (eP st g) (eN st g) (eAr st g))) = eA st g ++ [g.metaAddr] := by
    rw [List.map_append]
    simp only [List.map_cons, List.map_nil]
    rw [U.find, fmeta_mem (si_ids hsi) U.hg]
    congr 1
    exact List.map_congr_left (fun i _ => U.find i)
  refine ⟨?_, fun i hi => ?_, fun i hi y hy hyi => ?_, fun i hi y hy hyi => ?_⟩
  · rw [List.nodup_append]
    exact ⟨d1, by simp, fun a ha b hb e => by
      rw [List.mem_singleton] at hb; subst hb; subst e; exact hoff ha⟩
  · rcases List.mem_append.1 hi with hi | hi
    · obtain ⟨x, hx, h1, h2⟩ := d2 i hi
      have Sx := U.same hx
      exact ⟨_, qS_mem hx, by rw [Sx.gid]; exact h1, by rw [Sx.sc]; exact h2⟩
    · rw [List.mem_singleton] at hi; subst hi
      have Sg := U.same U.hg
      exact ⟨_, qS_mem U.hg, Sg.gid, Sg.sc⟩
  · obtain ⟨x, hx, rfl⟩ := mem_qS hy
    have Sx := U.same hx
    rw [Sx.gid] at hyi
    cases hRe : eR st g with
    | nil => rw [hRe] at hi; simp at hi
    | cons r rs =>
      rw [hRe, List.cons_append, List.drop_succ_cons, List.drop_zero] at hi
      rcases List.mem_append.1 hi with hi | hi
      · have hi' : i ∈ (eR st g).drop 1 := by rw [hRe]; exact hi
        obtain ⟨a1, a2⟩ := d3 i hi' x hx hyi
        exact ⟨by rw [Sx.av]; exact a1, U.qfm hfm hx a2⟩
      · rw [List.mem_singleton] at hi
        subst hi
        have e := U.eq hx hyi
        subst e
        refine ⟨by rw [Sx.av]; exact hav, ?_⟩
        rw [qG, uG_eq rfl]; exact hfm
  · obtain ⟨x, hx, rfl⟩ := mem_qS hy
    have Sx := U.same hx
    rw [Sx.gid] at hyi
    rw [hA]
    show (lk (eP st g) (eN st g) (uG g.groupId (gU g idx ns fm) x)).prevMeta = _ ∧
      (lk (eP st g) (eN st g) (uG g.groupId (gU g idx ns fm) x)).nextMeta = _
    have hlen : i < (eR st g).length + 1 := by simpa using hi
    have hAl : (eA st g).length = (eR st g).length := List.length_map _
    rcases Nat.lt_or_ge i (eR st g).length with hlt | hge
    · -- an old member
      have hyi' : x.groupId = (eR st g)[i]'hlt := by rw [hyi, List.getElem_append_left hlt]
      have hm : x.groupId ∈ eR st g := by rw [hyi']; exact List.getElem_mem hlt
      have o1 := hne x hx hm
      rw [uG_ne o1]
      obtain ⟨p1, p2⟩ := d4 i hlt x hx hyi'
      refine ⟨?_, ?_⟩
      · show eP st g x = _
        unfold eP
        rw [if_neg o1]
        by_cases h0 : i = 0
        · subst h0
          have : (eR st g).head? = some x.groupId := by
            rw [hyi', List.head?_eq_getElem?, List.getElem?_eq_getElem hlt]
          rw [if_pos this, ringPrev_app0]
        · have : ¬ (eR st g).head? = some x.groupId := by
            intro h
            rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), hyi'] at h
            exact h0 (nodup_idx d1 (show 0 < (eR st g).length by omega) hlt (Option.some.inj h)).symm
          rw [if_neg this, ringPrev_app _ _ (by omega) (by rw [hAl]; exact hlt)]; exact p1
      · show eN st g x = _
        unfold eN
        rw [if_neg o1]
        by_cases hl : i + 1 = (eR st g).length
        · have : (eR st g).getLast? = some x.groupId := by
            rw [hyi', List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
            congr 2; omega
          rw [if_pos this, show i = (eA st g).length - 1 by omega, ringNext_appL _ _ (by omega)]
        · have : ¬ (eR st g).getLast? = some x.groupId := by
            intro h
            rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), hyi'] at h
            have := nodup_idx d1 (show (eR st g).length - 1 < (eR st g).length by omega) hlt
              (Option.some.inj h)
            omega
          rw [if_neg this, ringNext_app _ _ (by rw [hAl]; omega)]; exact p2
    · -- `g` itself
      have hi' : i = (eR st g).length := by omega
      subst hi'
      have hyg : x.groupId = g.groupId := by
        rw [hyi, List.getElem_append_right (Nat.le_refl _)]; simp
      have e := U.eq hx hyg
      subst e
      rw [uG_eq rfl]
      refine ⟨?_, ?_⟩
      · show eP st x (gU x idx ns fm) = _
        unfold eP; rw [if_pos (show (gU x idx ns fm).groupId = x.groupId from rfl), ← hAl, ringPrev_appN]
      · show eN st x (gU x idx ns fm) = _
        unfold eN; rw [if_pos (show (gU x idx ns fm).groupId = x.groupId from rfl), ← hAl, ringNext_appN]

/-- `StateInv` after `queue`. -/
theorem UQ.siE (U : UQ st g idx ns fm N (eP st g) (eN st g) (eAr st g)) (h48 : g.sc < 48)
    (hoff : g.groupId ∉ eR st g) (hfm : fm ≠ 0#32) (hav : g.availMask = 0#32) :
    StateInv (qS st g idx ns fm N (eP st g) (eN st g) (eAr st g)) := by
  have hsi := U.hsi
  have hR6 : st.activeRings.length = 48 := hsi.2.2.2.2.2.1
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20, c21, c22, c23, c24, c25, c26, c27, c28⟩ := hsi
  refine ⟨c1, c2, c3, c4, c5, by show (eAr st g).length = 48; rw [eAr_len]; exact c6, ?_, c8, c9,
    c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20,
    by rw [U.ids]; exact c21, by rw [U.metas]; exact c22, by rw [U.metas]; exact c23, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro h0
    have := (c7 h0).2.2.2.2.2.1
    have hg := U.hg
    rw [this] at hg; cases hg
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_qS hy
    exact U.gwf hx
  · intro y hy pid pidx hps
    obtain ⟨x, hx, rfl⟩ := mem_qS hy
    have Sx := U.same hx
    rw [Sx.ps] at hps
    obtain ⟨pg, hpg, hpid, hpi, preq, poff, hpsl⟩ := c25 x hx pid pidx hps
    refine ⟨_, qS_mem hpg, by rw [(U.same hpg).gid]; exact hpid,
      by rw [U.len hpg]; exact hpi, preq, poff, ?_⟩
    rcases U.slot hpg pidx (by rw [U.len hpg]; exact hpi) with ⟨rfl, rfl, -⟩ | ⟨e, -⟩
    · exact absurd hpsl (U.nn _ _ _)
    · rw [e, Sx.gid]; exact hpsl
  · intro sc hsc
    show RingOk _ sc ((eAr st g)[sc]'hsc)
    rw [eAr_get hsc]
    split
    · rename_i hs; subst hs; exact U.ringSame h48 hoff hfm hav
    · rename_i hs; exact U.ringOther h48 hfm hs _
  · obtain ⟨d1, d2⟩ := c27
    refine ⟨by have := U.huid; exact this, fun y hy h => ?_⟩
    obtain ⟨x, hx, rfl⟩ := mem_qS hy
    have Sx := U.same hx
    by_cases hxg : x.groupId = g.groupId
    · exfalso
      have e := U.eq hx hxg
      subst e
      rcases h with h | h
      · rw [Sx.sc] at h; omega
      · have hsc : (qG x idx ns fm (eP st x) (eN st x) x).sc < (eAr st x).length := by
          rw [Sx.sc, eAr_len]; omega
        exact h hsc (by rw [Sx.gid]; exact eAr_mem_self hsc Sx.sc.symm)
    · have h' : x.sc ≥ 48 ∨ ∀ (hsc : x.sc < st.activeRings.length),
          x.groupId ∉ st.activeRings[x.sc]'hsc := by
        rcases h with h | h
        · left; rw [Sx.sc] at h; exact h
        · right
          intro hsc hm
          have hsc' : (qG g idx ns fm (eP st g) (eN st g) x).sc < (eAr st g).length := by
            rw [Sx.sc, eAr_len]; exact hsc
          exact h hsc' (by rw [Sx.gid]; exact eAr_mem_of Sx.sc hsc hsc' hm)
      obtain ⟨a1, a2, a3⟩ := d2 x hx h'
      have hnR : x.groupId ∉ eR st g := by
        intro hm
        have hs := eR_sc U.hsi h48 hx hm
        rcases h' with h' | h'
        · omega
        · obtain ⟨hsc0, hR⟩ := eR_eq U.hsi h48
          refine h' (by omega) ?_
          have : st.activeRings[x.sc]'(by omega) = st.activeRings[g.sc]'hsc0 := by simp only [hs]
          rw [this, hR]; exact hm
      show (lk (eP st g) (eN st g) (uG g.groupId (gU g idx ns fm) x)).prevMeta = 0#64 ∧
        (lk (eP st g) (eN st g) (uG g.groupId (gU g idx ns fm) x)).nextMeta = 0#64 ∧
        ((lk (eP st g) (eN st g) (uG g.groupId (gU g idx ns fm) x)).sc < 48 →
          (lk (eP st g) (eN st g) (uG g.groupId (gU g idx ns fm) x)).availMask = 0#32 ∧
          (lk (eP st g) (eN st g) (uG g.groupId (gU g idx ns fm) x)).freedMask = 0#32)
      rw [uG_ne hxg]
      refine ⟨by show eP st g x = _; rw [eP_off hxg hnR]; exact a1,
        by show eN st g x = _; rw [eN_off hxg hnR]; exact a2, fun h48' => a3 h48'⟩
  · obtain ⟨d1, d2, d3, d4⟩ := c28
    refine ⟨d1, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩ <;>
      obtain ⟨x, hx, rfl⟩ := mem_qS hy <;> have Sx := U.same hx
    · intro h0; rw [Sx.ai, Sx.li]; exact d2 x hx (Sx.sc ▸ h0)
    · intro h1 h2 h3; rw [Sx.sc, Sx.mp]
      exact d3 x hx (Sx.sc ▸ h1) (Sx.li ▸ h2) (Sx.mp ▸ h3)
    · intro h1; rw [Sx.str]; exact d4 x hx (Sx.sc ▸ h1)

theorem UQ.empty (U : UQ st g idx ns fm N P Nx ar) (hne : ¬ GroupEmpty (gU g idx ns fm))
    {x : GroupDesc} (hx : x ∈ st.groups) (h : GroupEmpty (qG g idx ns fm P Nx x)) : GroupEmpty x := by
  by_cases hh : x.groupId = g.groupId
  · rw [qG, uG_eq hh] at h; exact absurd h hne
  · rw [qG, uG_ne hh] at h; exact h

theorem UQ.mextra (U : UQ st g idx ns fm N P Nx ar) (hne : ¬ GroupEmpty (gU g idx ns fm))
    (h : MExtraInv st) : MExtraInv (qS st g idx ns fm N P Nx ar) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun y hy he => ?_, fun y1 hy1 y2 hy2 he1 he2 hsc => ?_, fun y hy => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := mem_qS hy
    have Sx := U.same hx
    rw [Sx.sc, Sx.mp]; exact h1 x hx (U.empty hne hx he)
  · obtain ⟨x1, hx1, rfl⟩ := mem_qS hy1
    obtain ⟨x2, hx2, rfl⟩ := mem_qS hy2
    have S1 := U.same hx1
    have S2 := U.same hx2
    rw [S1.gid, S2.gid]
    exact h2 x1 hx1 x2 hx2 (U.empty hne hx1 he1) (U.empty hne hx2 he2) (by rw [← S1.sc, ← S2.sc, hsc])
  · obtain ⟨x, hx, rfl⟩ := mem_qS hy
    have Sx := U.same hx
    rw [Sx.sc, Sx.mp]; exact h3 x hx

theorem UQ.net (U : UQ st g idx ns fm N P Nx ar) (hne : ¬ GroupEmpty (gU g idx ns fm))
    (h : NoEmptyTrimmed st) : NoEmptyTrimmed (qS st g idx ns fm N P Nx ar) := by
  intro y hy ht he
  obtain ⟨x, hx, rfl⟩ := mem_qS hy
  have Sx := U.same hx
  refine h x hx ?_ (U.empty hne hx he)
  obtain ⟨t1, t2, t3, t4⟩ := ht
  exact ⟨Sx.sc ▸ t1, Sx.li ▸ t2, Sx.mp ▸ t3, by rw [← Sx.mp, ← Sx.sc]; exact t4⟩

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

/-- A group with no bit in a mask, not its ring's head, is off its ring. -/
theorem VD.offQ (V : VD st gPos idx g h3 req off) (h48 : g.sc < 48)
    (hm0 : g.freedMask ||| g.availMask = 0#32) (hAH : activeHeadMeta st g.sc ≠ g.metaAddr) :
    g.groupId ∉ eR (withUserSlot st gPos idx req off) V.gW := by
  intro hm
  have hsi := V.hsi
  obtain ⟨hsc, hR⟩ := eR_eq hsi (g := V.gW) h48
  obtain ⟨d1, d2, d3, d4⟩ := si_ring hsi _ hsc
  rw [hR] at d1 d2 d3
  have hf0 : g.freedMask = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have := congrArg (fun x : BitVec 32 => x.getLsbD j) hm0
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at this
    rw [this.1, BitVec.getLsbD_zero]
  cases hRe : eR (withUserSlot st gPos idx req off) V.gW with
  | nil => rw [hRe] at hm; cases hm
  | cons r rs =>
    rw [hRe] at hm d3
    rcases List.mem_cons.1 hm with e | e
    · -- the head
      apply hAH
      rw [ahm_eq]
      have e1 : st.activeRings.getD g.sc [] = eR (withUserSlot st gPos idx req off) V.gW := by
        show st.activeRings.getD g.sc [] = (withUserSlot st gPos idx req off).activeRings.getD g.sc []
        rw [V.w]
      rw [e1, hRe]
      simp only [List.head?_cons, Option.map_some, Option.getD_some]
      rw [← e, ← V.fmetaW]
      have := fmeta_mem (si_ids hsi) V.wmem
      exact this
    · have := (d3 g.groupId (by simpa using e) V.gW V.wmem rfl).2
      exact this hf0

/-- The `UQ` of the queued state. -/
theorem VD.uq (V : VD st gPos idx g h3 req off) (hstr : g.sc < 48 → sizeClassStride g.sc ≤ g.stride) :
    UQ (withUserSlot st gPos idx req off) V.gW idx (.free (some h3)) (V.gW.freedMask ||| 1#32 <<< idx)
      (withUserSlot st gPos idx req off).nextAllocId
      (eP (withUserSlot st gPos idx req off) V.gW) (eN (withUserSlot st gPos idx req off) V.gW)
      (eAr (withUserSlot st gPos idx req off) V.gW) := by
  have U := V.vs
  have hwf := U.wf
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, c14, _, _, c17, c18, _, _, c21, c22, _, _⟩ := hwf
  have i32 := U.idx32
  obtain ⟨ba, bf, ba'⟩ := U.bits
  have hli : idx ≤ V.gW.lastIdx := by have := U.hidx; omega
  refine ⟨U.hsi, U.hg, U.hidx, U.nn, Nat.le_refl _, ?_, ?_, ?_, fun h _ => hstr h,
    fun j hj => by rw [fm_get _ i32, decide_eq_false hj, Bool.or_false], ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [BitVec.getLsbD_and, fm_get _ i32, BitVec.getLsbD_zero]
    have := congrArg (fun x : BitVec 32 => x.getLsbD j) c18
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at this
    by_cases e : j = idx
    · subst e; rw [ba]; rfl
    · rw [decide_eq_false e, Bool.or_false, this]
  · rw [BitVec.toNat_or]
    exact Nat.or_lt_two_pow c21 (by rw [bit_toNat i32]; exact Nat.pow_lt_pow_right (by decide) (by omega))
  · intro i h1 h2; rw [fm_get _ i32, c22 i h1 h2]; rfl
  · show (((V.gW.availMask ||| (V.gW.freedMask ||| 1#32 <<< idx)).getLsbD idx) || _) = true
    rw [BitVec.getLsbD_or, fm_get _ i32]; simp
  · have h := uids_free U h3 (V.gW.freedMask ||| 1#32 <<< idx) (withUserSlot st gPos idx req off).nextAllocId
    show ((withUserSlot st gPos idx req off).groups.map (qG V.gW idx (.free (some h3))
      (V.gW.freedMask ||| 1#32 <<< idx) (eP (withUserSlot st gPos idx req off) V.gW)
        (eN (withUserSlot st gPos idx req off) V.gW))).flatMap userAllocIds |>.Nodup
    unfold sU at h
    rw [List.flatMap_map] at h ⊢
    exact h

theorem gm_fQ (X : MallocngState) (g : GroupDesc) (fm : BitVec 32) : GM (fQ X g fm) := by
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩ <;> unfold fQ lk fF <;> split <;> rfl

theorem VD.stQ_eq (V : VD st gPos idx g h3 req off) (fm : BitVec 32) :
    ({ qS (withUserSlot st gPos idx req off) V.gW idx (.free (some h3)) fm
        (withUserSlot st gPos idx req off).nextAllocId
        (eP (withUserSlot st gPos idx req off) V.gW) (eN (withUserSlot st gPos idx req off) V.gW)
        (eAr (withUserSlot st gPos idx req off) V.gW) with nextAllocId := st.nextAllocId } : MallocngState) =
      stQ st (withUserSlot st gPos idx req off) g fm := by
  have hG : (withUserSlot st gPos idx req off).groups.map
      (qG V.gW idx (.free (some h3)) fm (eP (withUserSlot st gPos idx req off) V.gW)
        (eN (withUserSlot st gPos idx req off) V.gW)) =
      st.groups.map (fQ (withUserSlot st gPos idx req off) g fm) := by
    have e1 : ∀ l : List GroupDesc, l.map (qG V.gW idx (.free (some h3)) fm
        (eP (withUserSlot st gPos idx req off) V.gW) (eN (withUserSlot st gPos idx req off) V.gW)) =
        (l.map (uG V.gW.groupId (gU V.gW idx (.free (some h3)) fm))).map
          (lk (eP (withUserSlot st gPos idx req off) g) (eN (withUserSlot st gPos idx req off) g)) := by
      intro l; rw [List.map_map]; rfl
    rw [e1, V.wgroups, map_set_uG V.gpos rfl (by rw [V.gget]; rfl), gU_gW V fm, List.map_map]
    refine List.map_congr_left (fun x hx => ?_)
    show lk _ _ (uG g.groupId (gF g fm) x) = lk _ _ (fF g.groupId fm x)
    unfold fF
    by_cases h : x.groupId = g.groupId
    · rw [uG_eq h, if_pos h, V.eq hx h]
    · rw [uG_ne h, if_neg h]
  have hw := V.w
  unfold stQ stM qS
  rw [hG]
  generalize hX : withUserSlot st gPos idx req off = X at hw
  subst hw
  rfl

/-- The queued state's invariants. -/
theorem VD.invQ (V : VD st gPos idx g h3 req off) (h48 : g.sc < 48) (hl : g.lastIdx ≠ 0)
    (hm0 : g.freedMask ||| g.availMask = 0#32) (hAH : activeHeadMeta st g.sc ≠ g.metaAddr)
    (hne : 1#32 <<< idx + (g.availMask ||| g.freedMask) ≠ (2#32 <<< g.lastIdx) - 1#32) :
    StateInv (stQ st (withUserSlot st gPos idx req off) g (g.freedMask ||| 1#32 <<< idx)) ∧
      MExtraInv (stQ st (withUserSlot st gPos idx req off) g (g.freedMask ||| 1#32 <<< idx)) ∧
      NoEmptyTrimmed (stQ st (withUserSlot st gPos idx req off) g (g.freedMask ||| 1#32 <<< idx)) := by
  have U := V.uq (fun _ => by rw [stride_cls h48 hl]; exact Nat.le_refl _)
  have hf0 : g.freedMask = 0#32 ∧ g.availMask = 0#32 := by
    refine ⟨BitVec.eq_of_getLsbD_eq fun j hj => ?_, BitVec.eq_of_getLsbD_eq fun j hj => ?_⟩ <;>
    · have := congrArg (fun x : BitVec 32 => x.getLsbD j) hm0
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at this
      simp [this.1, this.2]
  have i32 := V.vs.idx32
  have hfm : V.gW.freedMask ||| 1#32 <<< idx ≠ 0#32 := by
    intro h
    have := congrArg (fun x : BitVec 32 => x.getLsbD idx) h
    simp only [fm_get _ i32, decide_true, Bool.or_true, BitVec.getLsbD_zero] at this
    cases this
  have hsiQ := U.siE h48 (V.offQ h48 hm0 hAH) hfm hf0.2
  have haid : ∀ y ∈ (qS (withUserSlot st gPos idx req off) V.gW idx (.free (some h3))
      (V.gW.freedMask ||| 1#32 <<< idx) (withUserSlot st gPos idx req off).nextAllocId
      (eP (withUserSlot st gPos idx req off) V.gW) (eN (withUserSlot st gPos idx req off) V.gW)
      (eAr (withUserSlot st gPos idx req off) V.gW)).groups, ∀ a ∈ userAllocIds y,
        a < st.nextAllocId := by
    intro y hy a ha
    obtain ⟨x, hx, rfl⟩ := mem_qS hy
    have := V.aids (V.gW.freedMask ||| 1#32 <<< idx) (withUserSlot st gPos idx req off).nextAllocId _
      (sU_mem hx) a ha
    exact this
  have hlow := si_lower hsiQ haid
  have hne' : ¬ GroupEmpty (gU V.gW idx (.free (some h3)) (V.gW.freedMask ||| 1#32 <<< idx)) :=
    V.vs.notEmpty _ _ hne
  have hmx := U.mextra hne' V.hmx
  have hnet := U.net hne' V.hnet
  rw [← V.stQ_eq]
  exact ⟨hlow, hmx, hnet⟩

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

theorem lw_meta (hsi : StateInv st) {a : BitVec 64} (h : LW st a) : InMetaArea st a := by
  obtain ⟨x, hx, y, hy, rfl⟩ := h
  exact metaIn hsi hx (by omega)

theorem lw_img (hsi : StateInv st) (hsep : MSep env st rs) {a : BitVec 64} (h : LW st a) :
    ¬ InImage a :=
  (hsep.1 a (Or.inr (Or.inl (lw_meta hsi h)))).2.2.2

/-- Not a changed byte: neither in the image nor a link byte. -/
theorem notA_img (hsi : StateInv st) (hsep : MSep env st rs) {a : BitVec 64} (h : InImage a)
    (hn : ¬ ActW a) : ¬ (LW st a ∨ ActW a) := fun h' =>
  h'.elim (fun hl => lw_img hsi hsep hl h) hn

theorem notA_reg (hsi : StateInv st) (hsep : MSep env st rs) {a : BitVec 64}
    (h : InMRegion st rs a) (hl : ¬ LW st a) : ¬ (LW st a ∨ ActW a) := fun h' =>
  h'.elim hl (fun ha => (hsep.1 a h).2.2.2 (act_img ha))

theorem lw_other (hsi : StateInv st) {x : GroupDesc} (hx : x ∈ st.groups) {y : Nat} (hy : y < 40)
    (hy' : (16 ≤ y ∧ y < 28) ∨ 32 ≤ y) : ¬ LW st (x.metaAddr + BitVec.ofNat 64 y) := by
  rintro ⟨z, hz, y', hy'', he⟩
  obtain ⟨B, k, hB, hT, hk, hM⟩ := metaForm hsi hx
  obtain ⟨B', k', hB', hT', hk', hM'⟩ := metaForm hsi hz
  rw [hM, hM'] at he
  have e := (slot_eq hB hB' hT hT' hk hk' hy (by omega) he).1
  omega

theorem lw_free (hsi : StateInv st) {x : BitVec 64} (hx : x ∈ st.freeMetaRing) {y : Nat}
    (hy : y < 16) : ¬ LW st (x + BitVec.ofNat 64 y) := by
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

theorem lw_hdr (hsi : StateInv st) {ma : MetaAreaDesc} (hma : ma ∈ st.metaAreas) {y : Nat}
    (hy : y < 24) : ¬ LW st (ma.base + BitVec.ofNat 64 y) := by
  rintro ⟨z, hz, y', hy'', he⟩
  obtain ⟨B, k, hB, hT, hk, hM⟩ := metaForm hsi hz
  have hc' := si_metaAreas hsi ma hma
  unfold PURE_USER_VA_LIMIT at hc'
  rw [hM, add_ofNat_add_q837l] at he
  have := pg_eq hc'.2.1 hB hc'.2.2.2.1 hT (by omega) (by omega) he
  omega

theorem lw_fp (hsi : StateInv st) (hsep : MSep env st rs) {x : GroupDesc} (hx : x ∈ st.groups)
    {a : BitVec 64} (hfp : InFp x a) : ¬ (LW st a ∨ ActW a) := by
  have htop := fp_top hsi _ x hx (Nat.lt_succ_self _) hfp
  refine notA_reg hsi hsep (Or.inl htop) (fun h => ?_)
  have h3 := hsep.2.2.1 _ htop
  rcases hsep.2.2.2.2.2.1 _ (lw_meta hsi h) with h' | h'
  · exact h3.1 h'
  · exact h3.2 h'

theorem lw_fpY (hsi : StateInv st) (hsep : MSep env st rs) {x : GroupDesc} (hx : x ∈ st.groups)
    {y : Nat} (hy : y < fpLen x) : ¬ (LW st (x.groupAddr + BitVec.ofNat 64 y) ∨
      ActW (x.groupAddr + BitVec.ofNat 64 y)) := by
  have Fx := gfacts (si_wf hsi x hx)
  refine lw_fp hsi hsep hx ?_
  have := Fx.bound
  unfold InFp InRange; rw [toNat_add_ofNat_q837l _ _ (by omega)]; omega

theorem meta_reg (hsi : StateInv st) {x : GroupDesc} (hx : x ∈ st.groups) {y : Nat} (hy : y < 40) :
    InMRegion st rs (x.metaAddr + BitVec.ofNat 64 y) :=
  Or.inr (Or.inl (metaIn hsi hx hy))

/-- `MRep` after stores to ring links, `freed_mask` words and active heads. -/
theorem mrepL {X : MallocngState} (hsi : StateInv X) (hsep : MSep env X rs)
    (hma : X.metaAreas = st.metaAreas) (hfr : X.freeMetaRing = st.freeMetaRing)
    (hgeo : ∀ x ∈ st.groups, ∃ x' ∈ X.groups, x'.metaAddr = x.metaAddr ∧
      x'.groupAddr = x.groupAddr ∧ fpLen x' = fpLen x)
    (hF : ∀ x ∈ st.groups, GFacts x) {f : GroupDesc → GroupDesc}
    {ar : List (List Nat)}
    (hf : ∀ x ∈ st.groups, f x = LkOnly f x)
    {s1 s2 : State} (h1 : MRep s1 st)
    (W : Q772.Wrote (fun a => LW X a ∨ ActW a) s1.mem s2.mem)
    (hv : ∀ x ∈ st.groups, U64At s2.mem x.metaAddr (f x).prevMeta ∧
      U64At s2.mem (x.metaAddr + 8#64) (f x).nextMeta ∧
      U32At s2.mem (x.metaAddr + 28#64) (f x).freedMask)
    (hact : ∀ sc, sc < 48 →
      U64At s2.mem (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * sc)) (activeHeadMeta (stM st f ar) sc))
    (hb : s2.os.brk = s1.os.brk) (hbs : s2.os.brkStart = s1.os.brkStart) :
    MRep s2 (stM st f ar) := by
  have hp : PV s1.mem s2.mem := fun a => ⟨W.perm a, W.vm a⟩
  obtain ⟨hctx, hmas, hfree, hgroups, hav, hb1, hb2⟩ := h1
  have hC : ∀ o, (o < 0x50 ∨ (0x1d0 ≤ o ∧ o < 0x3a0)) →
      s2.mem.read8 (mallocCtxAddr + BitVec.ofNat 64 o) = s1.mem.read8 (mallocCtxAddr + BitVec.ofNat 64 o) :=
    fun o ho => W.rd _ (notA_img hsi hsep (heapStatic_image (ctx_hs o (by omega))) (ctx_notAct o ho))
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
        (fun i hi => W.rd _ (notA_img hsi hsep (heapStatic_image (lock_hs i hi)) (lock_notAct i hi)))
        (fun i hi => by rw [len_leBytes32_q837l] at hi; exact hi) c19,
      bytesAt_off0 hp mallocReplacedAddr (Q := fun i => i < 4)
        (fun i hi => W.rd _ (notA_img hsi hsep (heapStatic_image (repl_hs i hi)) (repl_notAct i hi)))
        (fun i hi => by rw [len_leBytes32_q837l] at hi; exact hi) c20⟩
  · obtain ⟨m1, m2, m3, m4⟩ := hmas ma hma'
    have hma2 : ma ∈ X.metaAreas := by rw [hma]; exact hma'
    have hQ : ∀ y, y < 24 →
        s2.mem.read8 (ma.base + BitVec.ofNat 64 y) = s1.mem.read8 (ma.base + BitVec.ofNat 64 y) :=
      fun y hy => W.rd _ (notA_reg hsi hsep (Or.inr (Or.inl (inMeta_of hsi hma2 (by omega))))
        (lw_hdr hsi hma2 hy))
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
      fun y hy => W.rd _ (notA_reg hsi hsep (hreg y hy) (lw_free hsi hx hy))
    refine ⟨bytesAt_off0 hp _ hQ (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) f1, ?_⟩
    have f2' : BytesAt s1.mem (st.freeMetaRing[i] + BitVec.ofNat 64 8)
        (leBytes64 (ringNext st.freeMetaRing i)) := f2
    exact bytesAt_off hp _ hQ 8 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) f2'
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    have Fx := hF x hx
    have hg0 := hgroups x hx
    obtain ⟨v1, v2, v3⟩ := hv x hx
    obtain ⟨x', hx', e1, e2, e3⟩ := hgeo x hx
    rw [hf x hx]
    unfold LkOnly
    have hbF : ∀ y, y < fpLen x → s2.mem.read8 (x.groupAddr + BitVec.ofNat 64 y) =
        s1.mem.read8 (x.groupAddr + BitVec.ofNat 64 y) :=
      fun y hy => W.rd _ (by rw [← e2]; exact lw_fpY hsi hsep hx' (by rw [e3]; exact hy))
    have hmF : ∀ y, (y < 40 ∧ ((16 ≤ y ∧ y < 28) ∨ 32 ≤ y)) →
        s2.mem.read8 (x.metaAddr + BitVec.ofNat 64 y) = s1.mem.read8 (x.metaAddr + BitVec.ofNat 64 y) :=
      fun y hy => W.rd _ (by
        rw [← e1]; exact notA_reg hsi hsep (meta_reg hsi hx' hy.1) (lw_other hsi hx' hy.1 hy.2))
    have hfp := Fx.fp
    have hS := Fx.stride
    dsimp only [GroupRep] at hg0 ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hg0
    refine ⟨v1, v2,
      bytesAt_off hp _ hmF 16 (fun i hi => by rw [len_leBytes64_q837l] at hi; omega) h3,
      bytesAt_off hp _ hmF 24 (fun i hi => by rw [len_leBytes32_q837l] at hi; omega) h4, v3,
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

section
variable {X : MallocngState}

theorem mDisj (hsi : StateInv X) {x y : GroupDesc} (hx : x ∈ X.groups) (hy : y ∈ X.groups)
    {o o' n n' : Nat} (ho : o + n ≤ 40) (ho' : o' + n' ≤ 40)
    (hd : x.metaAddr ≠ y.metaAddr ∨ o + n ≤ o' ∨ o' + n' ≤ o) {i j : Nat} (hi : i < n) (hj : j < n') :
    x.metaAddr + BitVec.ofNat 64 o + BitVec.ofNat 64 i ≠
      y.metaAddr + BitVec.ofNat 64 o' + BitVec.ofNat 64 j := by
  intro he
  rw [add_ofNat_add_q837l, add_ofNat_add_q837l] at he
  obtain ⟨B, k, hB, hT, hk, hM⟩ := metaForm hsi hx
  obtain ⟨B', k', hB', hT', hk', hM'⟩ := metaForm hsi hy
  rw [hM, hM'] at he
  have e := slot_eq hB hB' hT hT' hk hk' (by omega) (by omega) he
  rw [← hM, ← hM'] at e
  rcases hd with hd | hd
  · exact hd e.2
  · omega

theorem bw64 (hsi : StateInv X) {x y : GroupDesc} (hx : x ∈ X.groups) (hy : y ∈ X.groups)
    {o o' n : Nat} (ho : o + n ≤ 40) (ho' : o' + 8 ≤ 40)
    (hd : x.metaAddr ≠ y.metaAddr ∨ o + n ≤ o' ∨ o' + 8 ≤ o) {m : Memory}
    (hrw : Q772.RwN m (y.metaAddr + BitVec.ofNat 64 o') 8) (v : BitVec 64) {bs : List (BitVec 8)}
    (hl : bs.length = n) (h : BytesAt m (x.metaAddr + BitVec.ofNat 64 o) bs) :
    BytesAt (m.write64 (y.metaAddr + BitVec.ofNat 64 o') v) (x.metaAddr + BitVec.ofNat 64 o) bs :=
  bytesAt_wr (Q772.Wrote.w64_q837l (A := fun z => ∃ j < 8, z = y.metaAddr + BitVec.ofNat 64 o' + BitVec.ofNat 64 j)
    v (fun j hj => ⟨j, hj, rfl⟩) hrw)
    (fun i hi ⟨j, hj, he⟩ => mDisj hsi hx hy ho ho' hd (hl ▸ hi) hj he) h

theorem bw32 (hsi : StateInv X) {x y : GroupDesc} (hx : x ∈ X.groups) (hy : y ∈ X.groups)
    {o o' n : Nat} (ho : o + n ≤ 40) (ho' : o' + 4 ≤ 40)
    (hd : x.metaAddr ≠ y.metaAddr ∨ o + n ≤ o' ∨ o' + 4 ≤ o) {m : Memory}
    (hrw : Q772.RwN m (y.metaAddr + BitVec.ofNat 64 o') 4) (v : BitVec 32) {bs : List (BitVec 8)}
    (hl : bs.length = n) (h : BytesAt m (x.metaAddr + BitVec.ofNat 64 o) bs) :
    BytesAt (m.write32 (y.metaAddr + BitVec.ofNat 64 o') v) (x.metaAddr + BitVec.ofNat 64 o) bs :=
  bytesAt_wr (Q772.Wrote.w32 (A := fun z => ∃ j < 4, z = y.metaAddr + BitVec.ofNat 64 o' + BitVec.ofNat 64 j)
    v (fun j hj => ⟨j, hj, rfl⟩) hrw)
    (fun i hi ⟨j, hj, he⟩ => mDisj hsi hx hy ho ho' hd (hl ▸ hi) hj he) h

end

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

theorem VD.ringW (V : VD st gPos idx g h3 req off) :
    st.activeRings.getD g.sc [] = eR (withUserSlot st gPos idx req off) g := by
  show st.activeRings.getD g.sc [] = (withUserSlot st gPos idx req off).activeRings.getD g.sc []
  rw [V.w]

/-- The head and the tail of a non-empty ring. -/
theorem VD.ringQ (V : VD st gPos idx g h3 req off) (h48 : g.sc < 48)
    (hoff : g.groupId ∉ eR (withUserSlot st gPos idx req off) g)
    (hne : eR (withUserSlot st gPos idx req off) g ≠ []) :
    ∃ hG ∈ (withUserSlot st gPos idx req off).groups, ∃ tG ∈ (withUserSlot st gPos idx req off).groups,
      (eR (withUserSlot st gPos idx req off) g).head? = some hG.groupId ∧
      (eR (withUserSlot st gPos idx req off) g).getLast? = some tG.groupId ∧
      (eA (withUserSlot st gPos idx req off) g).head? = some hG.metaAddr ∧
      (eA (withUserSlot st gPos idx req off) g).getLast? = some tG.metaAddr ∧
      hG.prevMeta = tG.metaAddr ∧ hG.groupId ≠ g.groupId ∧ tG.groupId ≠ g.groupId ∧
      activeHeadMeta st g.sc = hG.metaAddr := by
  have hsi := V.hsi
  have hids := si_ids hsi
  obtain ⟨hsc, hR⟩ := eR_eq hsi (g := V.gW) h48
  obtain ⟨d1, d2, d3, d4⟩ := si_ring hsi _ hsc
  rw [hR] at d1 d2 d3 d4
  generalize hRR : eR (withUserSlot st gPos idx req off) g = R at hoff hne
  have hRR' : eR (withUserSlot st gPos idx req off) V.gW = R := hRR
  rw [hRR'] at d1 d2 d3 d4
  have hn : 0 < R.length := List.length_pos_iff.2 hne
  obtain ⟨hG, hhG, h1, -⟩ := d2 (R[0]'hn) (List.getElem_mem _)
  obtain ⟨tG, htG, t1, -⟩ := d2 (R[R.length - 1]'(by omega)) (List.getElem_mem _)
  have hA : eA (withUserSlot st gPos idx req off) g = R.map (fmeta (withUserSlot st gPos idx req off)) := by
    show (eR (withUserSlot st gPos idx req off) g).map _ = _; rw [hRR]
  have fH : fmeta (withUserSlot st gPos idx req off) (R[0]'hn) = hG.metaAddr := by
    rw [← h1]; exact fmeta_mem hids hhG
  have fT : fmeta (withUserSlot st gPos idx req off) (R[R.length - 1]'(by omega)) = tG.metaAddr := by
    rw [← t1]; exact fmeta_mem hids htG
  have hhd : R.head? = some hG.groupId := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hn, h1]
  have htl : R.getLast? = some tG.groupId := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), t1]
  refine ⟨hG, hhG, tG, htG, hhd, htl, ?_, ?_, ?_,
    fun e => hoff (by rw [← e, h1]; exact List.getElem_mem _),
    fun e => hoff (by rw [← e, t1]; exact List.getElem_mem _), ?_⟩
  · rw [hA, List.head?_map, hhd]
    simp only [Option.map_some]
    rw [fmeta_mem hids hhG]
  · rw [hA, List.getLast?_map, htl]
    simp only [Option.map_some]
    rw [fmeta_mem hids htG]
  · have e4 := (d4 0 hn hG hhG h1).1
    rw [e4]
    unfold ringPrev
    rw [isEmpty_ne (by simpa using hn)]
    simp only [Bool.false_eq_true, if_false, List.length_map, Nat.zero_add]
    rw [Nat.mod_eq_of_lt (by omega)]
    simp only [List.getD, List.getElem?_map, List.getElem?_eq_getElem (show R.length - 1 < R.length by omega),
      Option.map_some, Option.getD_some]
    exact fT
  · rw [ahm_eq, V.ringW, hRR, hhd]
    simp only [Option.map_some, Option.getD_some]
    rw [← V.fmetaW, fmeta_mem hids hhG]

/-- The head word is zero exactly for an empty ring. -/
theorem VD.ahm0 (V : VD st gPos idx g h3 req off) (h48 : g.sc < 48)
    (he : eR (withUserSlot st gPos idx req off) g = []) : activeHeadMeta st g.sc = 0#64 := by
  rw [ahm_eq, V.ringW, he]; rfl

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

theorem chN_congr {m₁ m₂ : Memory} {a : BitVec 64} (h : m₁.read8 a = m₂.read8 a) (M H T : BitVec 64) :
    (chN m₁ M H T).read8 a = (chN m₂ M H T).read8 a := by
  unfold chN
  exact rd_w64_congr (rd_w64_congr (rd_w64_congr (rd_w64_congr h _ _) _ _) _ _) _ _

theorem chE_congr {m₁ m₂ : Memory} {a : BitVec 64} (h : m₁.read8 a = m₂.read8 a) (M A : BitVec 64) :
    (chE m₁ M A).read8 a = (chE m₂ M A).read8 a := by
  unfold chE
  exact rd_w64_congr (rd_w64_congr (rd_w64_congr h _ _) _ _) _ _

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

theorem e08 (M : BitVec 64) : M + 0#64 + 8#64 = M + 8#64 := by
  rw [add_ofNat_add_q837l]

section
variable {X : MallocngState} {gM hG tG : GroupDesc}

theorem LRw.w64 {m : Memory} (h : LRw X m) (a v : BitVec 64) : LRw X (m.write64 a v) :=
  fun x hx => ⟨Q772.rwN_write64_q837l _ _ (h x hx).1, Q772.rwN_write64_q837l _ _ (h x hx).2.1,
    Q772.rwN_write64_q837l _ _ (h x hx).2.2⟩

theorem LRw.chN {m : Memory} (h : LRw X m) (M H T : BitVec 64) : LRw X (chN m M H T) :=
  (((h.w64 _ _).w64 _ _).w64 _ _).w64 _ _

theorem LRw.chE {m : Memory} (h : LRw X m) (M A : BitVec 64) : LRw X (chE m M A) :=
  ((h.w64 _ _).w64 _ _).w64 _ _

variable (hsi : StateInv X) (hg : gM ∈ X.groups) (hh : hG ∈ X.groups) (ht : tG ∈ X.groups)
  (hHM : hG.metaAddr ≠ gM.metaAddr) (hTM : tG.metaAddr ≠ gM.metaAddr)
include hsi hg hh ht hHM hTM

/-- The head's `prev` read by `ldr x0, [x3]`. -/
theorem chN_r1 {m : Memory} (hr : LRw X m) {bs : List (BitVec 8)} (hl : bs.length = 8)
    (h : BytesAt m (hG.metaAddr + 0#64) bs) :
    BytesAt (m.write64 (gM.metaAddr + 8#64) hG.metaAddr) (hG.metaAddr + 0#64) bs :=
  bw64 hsi hh hg (n := 8) (by omega) (by omega) (Or.inl hHM) (hr gM hg).2.1 _ hl h

/-- `g->next` read back by `ldr x0, [x19, #8]`. -/
theorem chN_r2 {m : Memory} (hr : LRw X m) :
    BytesAt (((m.write64 (gM.metaAddr + 8#64) hG.metaAddr).write64 (gM.metaAddr + 0#64)
      tG.metaAddr).write64 (tG.metaAddr + 8#64) gM.metaAddr) (gM.metaAddr + 8#64)
      (leBytes64 hG.metaAddr) := by
  have h1 := u64w (v := hG.metaAddr) (hr gM hg).2.1
  have h2 := bw64 hsi hg hg (o := 8) (o' := 0) (n := 8) (by omega) (by omega) (Or.inr (Or.inr (by omega)))
    ((hr.w64 _ _) gM hg).1 tG.metaAddr (len_leBytes64_q837l _) h1
  exact bw64 hsi hg ht (o := 8) (o' := 8) (n := 8) (by omega) (by omega) (Or.inl (Ne.symm hTM))
    (((hr.w64 _ _).w64 _ _) tG ht).2.1 gM.metaAddr (len_leBytes64_q837l _) h2

theorem chN_G0 {m : Memory} (hr : LRw X m) :
    BytesAt (chN m gM.metaAddr hG.metaAddr tG.metaAddr) (gM.metaAddr + 0#64) (leBytes64 tG.metaAddr) := by
  unfold chN
  have h2 := u64w (v := tG.metaAddr) ((hr.w64 (gM.metaAddr + 8#64) hG.metaAddr) gM hg).1
  have h3 := bw64 hsi hg ht (o := 0) (o' := 8) (n := 8) (by omega) (by omega) (Or.inl (Ne.symm hTM))
    (((hr.w64 _ _).w64 _ _) tG ht).2.1 gM.metaAddr (len_leBytes64_q837l _) h2
  exact bw64 hsi hg hh (o := 0) (o' := 0) (n := 8) (by omega) (by omega) (Or.inl (Ne.symm hHM))
    ((((hr.w64 _ _).w64 _ _).w64 _ _) hG hh).1 gM.metaAddr (len_leBytes64_q837l _) h3

theorem chN_G8 {m : Memory} (hr : LRw X m) :
    BytesAt (chN m gM.metaAddr hG.metaAddr tG.metaAddr) (gM.metaAddr + 8#64) (leBytes64 hG.metaAddr) := by
  unfold chN
  exact bw64 hsi hg hh (o := 8) (o' := 0) (n := 8) (by omega) (by omega) (Or.inl (Ne.symm hHM))
    ((((hr.w64 _ _).w64 _ _).w64 _ _) hG hh).1 gM.metaAddr (len_leBytes64_q837l _)
    (chN_r2 hsi hg hh ht hHM hTM hr)

theorem chN_H0 {m : Memory} (hr : LRw X m) :
    BytesAt (chN m gM.metaAddr hG.metaAddr tG.metaAddr) (hG.metaAddr + 0#64) (leBytes64 gM.metaAddr) := by
  unfold chN
  exact u64w ((((hr.w64 _ _).w64 _ _).w64 _ _) hG hh).1

theorem chN_T8 {m : Memory} (hr : LRw X m) :
    BytesAt (chN m gM.metaAddr hG.metaAddr tG.metaAddr) (tG.metaAddr + 8#64) (leBytes64 gM.metaAddr) := by
  unfold chN
  have h3 := u64w (v := gM.metaAddr) (((hr.w64 (gM.metaAddr + 8#64) hG.metaAddr).w64 (gM.metaAddr + 0#64) tG.metaAddr) tG ht).2.1
  exact bw64 hsi ht hh (o := 8) (o' := 0) (n := 8) (by omega) (by omega) (Or.inr (Or.inr (by omega)))
    ((((hr.w64 _ _).w64 _ _).w64 _ _) hG hh).1 gM.metaAddr (len_leBytes64_q837l _) h3

/-- A word `queue` does not store keeps its bytes. -/
theorem chN_X {m : Memory} (hr : LRw X m) {x : GroupDesc} (hx : x ∈ X.groups) {o n : Nat}
    (ho : o + n ≤ 40) (hd1 : x.metaAddr ≠ gM.metaAddr ∨ 16 ≤ o)
    (hd2 : x.metaAddr ≠ tG.metaAddr ∨ o + n ≤ 8 ∨ 16 ≤ o) (hd3 : x.metaAddr ≠ hG.metaAddr ∨ 8 ≤ o)
    {bs : List (BitVec 8)} (hl : bs.length = n) (h : BytesAt m (x.metaAddr + BitVec.ofNat 64 o) bs) :
    BytesAt (chN m gM.metaAddr hG.metaAddr tG.metaAddr) (x.metaAddr + BitVec.ofNat 64 o) bs := by
  unfold chN
  have h1 := bw64 hsi hx hg (o' := 8) ho (by omega)
    (by rcases hd1 with e | e
        · exact Or.inl e
        · exact Or.inr (Or.inr (by omega))) (hr gM hg).2.1 hG.metaAddr hl h
  have h2 := bw64 hsi hx hg (o' := 0) ho (by omega)
    (by rcases hd1 with e | e
        · exact Or.inl e
        · exact Or.inr (Or.inr (by omega))) ((hr.w64 _ _) gM hg).1 tG.metaAddr hl h1
  have h3 := bw64 hsi hx ht (o' := 8) ho (by omega) hd2
    (((hr.w64 _ _).w64 _ _) tG ht).2.1 gM.metaAddr hl h2
  exact bw64 hsi hx hh (o' := 0) ho (by omega)
    (by rcases hd3 with e | e
        · exact Or.inl e
        · exact Or.inr (Or.inr (by omega)))
    ((((hr.w64 _ _).w64 _ _).w64 _ _) hG hh).1 gM.metaAddr hl h3

end

/-! ## The empty ring -/

section
variable {X : MallocngState} {gM : GroupDesc}
variable (hsi : StateInv X) (hg : gM ∈ X.groups)
include hsi hg

theorem chE_G {m : Memory} (hr : LRw X m) {A : BitVec 64} (hrA : Q772.RwN m A 8)
    (hA : ∀ x ∈ X.groups, ∀ y, y < 40 → ∀ i, i < 8 → x.metaAddr + BitVec.ofNat 64 y ≠ A + BitVec.ofNat 64 i) :
    BytesAt (chE m gM.metaAddr A) (gM.metaAddr + 0#64) (leBytes64 gM.metaAddr) ∧
    BytesAt (chE m gM.metaAddr A) (gM.metaAddr + 8#64) (leBytes64 gM.metaAddr) := by
  unfold chE
  have W3 : ∀ {m' : Memory} (hrA : Q772.RwN m' A 8) {o n : Nat} (ho : o + n ≤ 40) {bs : List (BitVec 8)}
      (hl : bs.length = n) (h : BytesAt m' (gM.metaAddr + BitVec.ofNat 64 o) bs),
      BytesAt (m'.write64 A gM.metaAddr) (gM.metaAddr + BitVec.ofNat 64 o) bs := by
    intro m' hrA o n ho bs hl h
    refine bytesAt_wr (Q772.Wrote.w64_q837l (A := fun z => ∃ j < 8, z = A + BitVec.ofNat 64 j)
      _ (fun j hj => ⟨j, hj, rfl⟩) hrA) (fun i hi ⟨j, hj, he⟩ => ?_) h
    rw [add_ofNat_add_q837l] at he
    exact hA gM hg (o + i) (by omega) j (by omega) he
  rw [e08]
  have hrA2 : Q772.RwN ((m.write64 (gM.metaAddr + 0#64) gM.metaAddr).write64 (gM.metaAddr + 8#64)
      gM.metaAddr) A 8 := Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ hrA)
  have h1 := u64w (v := gM.metaAddr) (hr gM hg).1
  have h2 := bw64 hsi hg hg (o := 0) (o' := 8) (n := 8) (by omega) (by omega) (Or.inr (Or.inl (by omega)))
    ((hr.w64 _ _) gM hg).2.1 gM.metaAddr (len_leBytes64_q837l _) h1
  have h3 := u64w (v := gM.metaAddr) ((hr.w64 (gM.metaAddr + 0#64) gM.metaAddr) gM hg).2.1
  exact ⟨W3 hrA2 (o := 0) (by omega) (len_leBytes64_q837l _) h2, W3 hrA2 (o := 8) (by omega) (len_leBytes64_q837l _) h3⟩

end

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

theorem fQ_prev (X : MallocngState) (g : GroupDesc) (fm : BitVec 32) (x : GroupDesc) :
    (fQ X g fm x).prevMeta = eP X g x := by
  unfold fQ lk fF eP; split <;> rfl

theorem fQ_next (X : MallocngState) (g : GroupDesc) (fm : BitVec 32) (x : GroupDesc) :
    (fQ X g fm x).nextMeta = eN X g x := by
  unfold fQ lk fF eN; split <;> rfl

theorem fQ_freed (X : MallocngState) (g : GroupDesc) (fm : BitVec 32) (x : GroupDesc) :
    (fQ X g fm x).freedMask = if x.groupId = g.groupId then fm else x.freedMask := by
  unfold fQ lk fF; split <;> rfl

theorem fQ_lk (X : MallocngState) (g : GroupDesc) (fm : BitVec 32) (x : GroupDesc) :
    fQ X g fm x = LkOnly (fQ X g fm) x := by
  unfold LkOnly fQ lk fF; split <;> rfl

/-- Two active-head words of different classes are apart. -/
theorem act_ne {sc sc' i j : Nat} (hsc : sc < 48) (hsc' : sc' < 48) (hi : i < 8) (hj : j < 8)
    (h : sc ≠ sc') :
    mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * sc) + BitVec.ofNat 64 i ≠
      mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * sc') + BitVec.ofNat 64 j := by
  rw [add_ofNat_add_q837l, add_ofNat_add_q837l]
  intro e
  have := congrArg BitVec.toNat e
  rw [toNat_add_ofNat_q837l _ _ (by simp [mallocCtxAddr]; omega),
    toNat_add_ofNat_q837l _ _ (by simp [mallocCtxAddr]; omega)] at this
  omega

section
variable {st : MallocngState} {gPos idx : Nat} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

/-- The vacated group, off its ring, has zero links. -/
theorem VD.lnk0 (V : VD st gPos idx g h3 req off) (h48 : g.sc < 48)
    (hm0 : g.freedMask ||| g.availMask = 0#32) (hAH : activeHeadMeta st g.sc ≠ g.metaAddr) :
    g.prevMeta = 0#64 ∧ g.nextMeta = 0#64 := by
  have hoff := V.offQ h48 hm0 hAH
  obtain ⟨hsc, hR⟩ := eR_eq V.hsi (g := V.gW) h48
  have := si_off V.hsi _ V.wmem (Or.inr fun hsc' => by rw [hR]; exact hoff)
  exact ⟨this.1, this.2.1⟩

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

theorem VD.idInj (V : VD st gPos idx g h3 req off) {x y : GroupDesc}
    (hx : x ∈ (withUserSlot st gPos idx req off).groups) (hy : y ∈ (withUserSlot st gPos idx req off).groups)
    (h : x.groupId = y.groupId) : x = y :=
  nodup_map_inj (si_ids V.hsi) hx hy h

/-- The queued state's active heads. -/
theorem VD.ahmQ (V : VD st gPos idx g h3 req off) (h48 : g.sc < 48) (fm : BitVec 32) (sc : Nat) :
    activeHeadMeta (stQ st (withUserSlot st gPos idx req off) g fm) sc =
      if sc = g.sc ∧ eR (withUserSlot st gPos idx req off) g = [] then g.metaAddr
      else activeHeadMeta st sc := by
  have hf : ∀ i, fmeta (stQ st (withUserSlot st gPos idx req off) g fm) i = fmeta st i := by
    intro i
    unfold fmeta
    refine find_pr i _ _ ?_
    show (st.groups.map (fQ _ g fm)).map _ = _
    rw [List.map_map]
    refine List.map_congr_left (fun x _ => ?_)
    show ((fQ _ g fm x).groupId, (fQ _ g fm x).metaAddr) = (x.groupId, x.metaAddr)
    unfold fQ lk fF; split <;> rfl
  have hlen : (withUserSlot st gPos idx req off).activeRings.length = 48 := V.hsi.2.2.2.2.2.1
  rw [ahm_eq, ahm_eq]
  show (((eAr (withUserSlot st gPos idx req off) g).getD sc []).head?.map _).getD 0#64 = _
  rw [funext hf]
  by_cases e : sc = g.sc
  · subst e
    rw [show (eAr (withUserSlot st gPos idx req off) g).getD g.sc [] =
        eR (withUserSlot st gPos idx req off) g ++ [g.groupId] by
      unfold eAr
      simp [List.getD, List.getElem?_set, hlen, h48]]
    by_cases hR : eR (withUserSlot st gPos idx req off) g = []
    · rw [if_pos ⟨rfl, hR⟩, hR]
      simp only [List.nil_append, List.head?_cons, Option.map_some, Option.getD_some]
      rw [← V.fmetaW, show g.groupId = V.gW.groupId from rfl, fmeta_mem (si_ids V.hsi) V.wmem]
      rfl
    · rw [if_neg (fun h => hR h.2), V.ringW]
      obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil hR
      rw [hal]; rfl
  · rw [if_neg (fun h => e h.1)]
    rw [show (eAr (withUserSlot st gPos idx req off) g).getD sc [] = st.activeRings.getD sc [] by
      unfold eAr
      simp only [List.getD, List.getElem?_set, if_neg (Ne.symm e)]
      rw [V.w]]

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

theorem NC.lrwS (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool) :
    LRw (withUserSlot p.st p.gPos p.idx req off) (s b).mem := fun x hx =>
  have h := c.lkS V b hx
  ⟨Q812C.rwN_of h.1 8 (by simp [leBytes64]), Q812C.rwN_of h.2.1 8 (by simp [leBytes64]),
    Q812C.rwN_of h.2.2 4 (by simp [leBytes32])⟩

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
-- module Solutions.Q837L.Q812.NtFree_E8
/-!
# q812 `nontrivial_free` (Brief S): `queue`, the post

`chN_wrote`/`chE_wrote`: the bytes the two `queue` store sequences may change; `chE_X`: the `meta`
words the empty-ring stores keep. `postQ`: the contract's post clauses for the queued state
`stQ`, given the new link, `freed_mask` and active-head words in memory.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812C (TR rd_wr upd)
open Q812L2

theorem lw8 {X : MallocngState} {x : GroupDesc} (hx : x ∈ X.groups) :
    Q772.InSet (LW X) (x.metaAddr + 8#64) 8 := fun j hj =>
  ⟨x, hx, 8 + j, Or.inl (by omega), by rw [add_ofNat_add_q837l]⟩

theorem lw0 {X : MallocngState} {x : GroupDesc} (hx : x ∈ X.groups) :
    Q772.InSet (LW X) (x.metaAddr + 0#64) 8 := fun j hj =>
  ⟨x, hx, j, Or.inl (by omega), by rw [add_ofNat_add_q837l, Nat.zero_add]⟩

theorem lw28 {X : MallocngState} {x : GroupDesc} (hx : x ∈ X.groups) :
    Q772.InSet (LW X) (x.metaAddr + 0x1c#64) 4 := fun j hj =>
  ⟨x, hx, 28 + j, Or.inr (by omega), by rw [add_ofNat_add_q837l]⟩

theorem chN_wrote {X : MallocngState} {gM hG tG : GroupDesc} (hg : gM ∈ X.groups) (hh : hG ∈ X.groups)
    (ht : tG ∈ X.groups) {m : Memory} (hr : LRw X m) :
    Q772.Wrote (LW X) m (chN m gM.metaAddr hG.metaAddr tG.metaAddr) := by
  unfold chN
  exact (((Q772.Wrote.w64_q837l _ (lw8 hg) (hr gM hg).2.1).trans_q837l
    (Q772.Wrote.w64_q837l _ (lw0 hg) ((hr.w64 _ _) gM hg).1)).trans_q837l
    (Q772.Wrote.w64_q837l _ (lw8 ht) (((hr.w64 _ _).w64 _ _) tG ht).2.1)).trans_q837l
    (Q772.Wrote.w64_q837l _ (lw0 hh) ((((hr.w64 _ _).w64 _ _).w64 _ _) hG hh).1)

theorem chE_wrote {X : MallocngState} {gM : GroupDesc} (hg : gM ∈ X.groups) {m : Memory} (hr : LRw X m)
    {A : BitVec 64} (hrA : Q772.RwN m A 8) :
    Q772.Wrote (fun a => LW X a ∨ ∃ j < 8, a = A + BitVec.ofNat 64 j) m (chE m gM.metaAddr A) := by
  unfold chE
  rw [e08]
  exact ((Q772.Wrote.w64_q837l _ (fun j hj => Or.inl (lw0 hg j hj)) (hr gM hg).1).trans_q837l
    (Q772.Wrote.w64_q837l _ (fun j hj => Or.inl (lw8 hg j hj)) ((hr.w64 _ _) gM hg).2.1)).trans_q837l
    (Q772.Wrote.w64_q837l _ (fun j hj => Or.inr ⟨j, hj, rfl⟩)
      (Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ hrA)))

/-- A `meta` word the empty-ring stores do not write keeps its bytes. -/
theorem chE_X {X : MallocngState} {gM : GroupDesc} (hsi : StateInv X) (hg : gM ∈ X.groups) {m : Memory}
    (hr : LRw X m) {A : BitVec 64} (hrA : Q772.RwN m A 8)
    (hA : ∀ x ∈ X.groups, ∀ y, y < 40 → ∀ i, i < 8 →
      x.metaAddr + BitVec.ofNat 64 y ≠ A + BitVec.ofNat 64 i)
    {x : GroupDesc} (hx : x ∈ X.groups) {o n : Nat} (ho : o + n ≤ 40)
    (hd : x.metaAddr ≠ gM.metaAddr ∨ 16 ≤ o) {bs : List (BitVec 8)} (hl : bs.length = n)
    (h : BytesAt m (x.metaAddr + BitVec.ofNat 64 o) bs) :
    BytesAt (chE m gM.metaAddr A) (x.metaAddr + BitVec.ofNat 64 o) bs := by
  unfold chE
  rw [e08]
  have hd' : x.metaAddr ≠ gM.metaAddr ∨ o + n ≤ 0 ∨ 0 + 8 ≤ o := by
    rcases hd with e | e
    · exact Or.inl e
    · exact Or.inr (Or.inr (by omega))
  have hd'' : x.metaAddr ≠ gM.metaAddr ∨ o + n ≤ 8 ∨ 8 + 8 ≤ o := by
    rcases hd with e | e
    · exact Or.inl e
    · exact Or.inr (Or.inr (by omega))
  have h1 := bw64 hsi hx hg (o' := 0) ho (by omega) hd' (hr gM hg).1 gM.metaAddr hl h
  have h2 := bw64 hsi hx hg (o' := 8) ho (by omega) hd''
    ((hr.w64 (gM.metaAddr + 0#64) gM.metaAddr) gM hg).2.1 gM.metaAddr hl h1
  refine bytesAt_wr (Q772.Wrote.w64_q837l (A := fun z => ∃ j < 8, z = A + BitVec.ofNat 64 j)
    _ (fun j hj => ⟨j, hj, rfl⟩) (Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ hrA)))
    (fun i hi ⟨j, hj, he⟩ => ?_) h2
  rw [add_ofNat_add_q837l] at he
  exact hA x hx (o + i) (by omega) j hj he

/-! ## The post of the queued state -/

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {g : GroupDesc}
  {h3 : BitVec 8 × BitVec 16} {req off : Nat}

/-- The contract's post clauses for the queued state, given the stores' words. -/
theorem postQ (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool)
    (h48 : g.sc < 48) (hl : g.lastIdx ≠ 0) (hm0 : g.freedMask ||| g.availMask = 0#32)
    (hAH : activeHeadMeta p.st g.sc ≠ g.metaAddr)
    (hne : 1#32 <<< p.idx + (g.availMask ||| g.freedMask) ≠ (2#32 <<< g.lastIdx) - 1#32)
    {F : Memory → Memory}
    (hW : Q772.Wrote (fun a => LW (withUserSlot p.st p.gPos p.idx req off) a ∨ ActW a)
      (s b).mem (F (s b).mem))
    (hWN : Q772.Wrote (fun a => LW (withUserSlot p.st p.gPos p.idx req off) a ∨ ActW a)
      (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) (F (nM (s b) ((s false).sp + 0xffffffffffffffe0#64))))
    (hcg : ∀ (m m' : Memory) (a : BitVec 64), m.read8 a = m'.read8 a → (F m).read8 a = (F m').read8 a)
    (hv : ∀ x ∈ p.st.groups,
      U64At ((F (s b).mem).write32 (g.metaAddr + 0x1c#64) (g.freedMask ||| 1#32 <<< p.idx)) x.metaAddr
        (eP (withUserSlot p.st p.gPos p.idx req off) g x) ∧
      U64At ((F (s b).mem).write32 (g.metaAddr + 0x1c#64) (g.freedMask ||| 1#32 <<< p.idx))
        (x.metaAddr + 8#64) (eN (withUserSlot p.st p.gPos p.idx req off) g x) ∧
      U32At ((F (s b).mem).write32 (g.metaAddr + 0x1c#64) (g.freedMask ||| 1#32 <<< p.idx))
        (x.metaAddr + 28#64)
        (if x.groupId = g.groupId then g.freedMask ||| 1#32 <<< p.idx else x.freedMask))
    (hact : ∀ sc, sc < 48 →
      U64At ((F (s b).mem).write32 (g.metaAddr + 0x1c#64) (g.freedMask ||| 1#32 <<< p.idx))
        (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * sc))
        (if sc = g.sc ∧ eR (withUserSlot p.st p.gPos p.idx req off) g = [] then g.metaAddr
          else activeHeadMeta p.st sc))
    (u : State) (htp : u.tpidrEl0 = (s b).tpidrEl0)
    (hu : u.mem = (F (nM (s b) ((s false).sp + 0xffffffffffffffe0#64))).write32 (g.metaAddr + 0x1c#64)
      (g.freedMask ||| 1#32 <<< p.idx))
    (hos : u.os = (s b).os) :
    StateInv (stQ p.st (withUserSlot p.st p.gPos p.idx req off) g (g.freedMask ||| 1#32 <<< p.idx)) ∧
      AvailNotLazy u (stQ p.st (withUserSlot p.st p.gPos p.idx req off) g (g.freedMask ||| 1#32 <<< p.idx)) ∧
      MExtraInv (stQ p.st (withUserSlot p.st p.gPos p.idx req off) g (g.freedMask ||| 1#32 <<< p.idx)) ∧
      NoEmptyTrimmed (stQ p.st (withUserSlot p.st p.gPos p.idx req off) g (g.freedMask ||| 1#32 <<< p.idx)) ∧
      MBody env p.L (stQ p.st (withUserSlot p.st p.gPos p.idx req off) g (g.freedMask ||| 1#32 <<< p.idx))
        p.rs p.fl u ∧
      FreedMap env p.L p.st (stQ p.st (withUserSlot p.st p.gPos p.idx req off) g
        (g.freedMask ||| 1#32 <<< p.idx)) p.rs 0#64 0#64 := by
  have hrw : Q772.RwN (F (s b).mem) (g.metaAddr + 0x1c#64) 4 :=
    hW.rwN ((c.lrwS V b) V.gW V.wmem).2.2
  have hrwN : Q772.RwN (F (nM (s b) ((s false).sp + 0xffffffffffffffe0#64))) (g.metaAddr + 0x1c#64) 4 :=
    hWN.rwN ((c.lrwN V b) V.gW V.wmem).2.2
  let u1 : State := { s b with mem := (F (s b).mem).write32 (g.metaAddr + 0x1c#64) (g.freedMask ||| 1#32 <<< p.idx) }
  have W1 : Q772.Wrote (fun a => LW (withUserSlot p.st p.gPos p.idx req off) a ∨ ActW a) (s b).mem u1.mem :=
    hW.trans_q837l (Q772.Wrote.w32 _ (fun i hi => Or.inl (lw28 V.wmem i hi)) hrw)
  have hinv := V.invQ h48 hl hm0 hAH hne
  have hrep1 : MRep u1 (stQ p.st (withUserSlot p.st p.gPos p.idx req off) g (g.freedMask ||| 1#32 <<< p.idx)) :=
    mrepL V.hsi (c.msepW V) (by rw [V.w]) (by rw [V.w]) (fun x hx => V.geo hx) (fun x hx => V.gfX hx)
      (fun x _ => fQ_lk _ _ _ x) (c.mb b).1 W1
      (fun x hx => by rw [fQ_prev, fQ_next, fQ_freed]; exact hv x hx)
      (fun sc hsc => by rw [V.ahmQ h48]; exact hact sc hsc) rfl rfl
  have hpv1 : ∀ a, u1.mem.perm a = (s b).mem.perm a ∧ u1.mem.vmMeta a = (s b).mem.vmMeta a :=
    fun a => ⟨W1.perm a, W1.vm a⟩
  have himg1 : ∀ a, InImage a → ¬ HeapStatic a → u1.mem.read8 a = (s b).mem.read8 a := by
    intro a ha hns
    refine W1.rd a (fun hw => ?_)
    rcases hw with hw | ⟨j, hj, rfl⟩
    · exact lw_img V.hsi (c.msepW V) hw ha
    · exact hns (ctx_hs _ (by omega))
  have P1 := postM c V (gm_fQ (withUserSlot p.st p.gPos p.idx req off) g (g.freedMask ||| 1#32 <<< p.idx))
    b hinv hrep1 hpv1 himg1
  have WF := c.frw V b
  have WU : Q772.Wrote (fun _ => True) (s b).mem u.mem := by
    rw [hu]
    exact ((WF.mono_q837l (fun _ _ => trivial)).trans_q837l (hWN.mono_q837l (fun _ _ => trivial))).trans_q837l
      (Q772.Wrote.w32 _ (fun _ _ => trivial) hrwN)
  have hF : HeapFrame env p.L u1 u := by
    refine ⟨fun a => ?_, fun a hl ho _ => ?_, by rw [hos], by rw [hos],
      by show u.os.physMemAvail = (s b).os.physMemAvail; rw [hos], htp⟩
    · exact ⟨(WU.perm a).trans (W1.perm a).symm, (WU.vm a).trans (W1.vm a).symm⟩
    · rw [hu]
      exact rd_w32_congr (hcg _ _ a (WF.rd a (fun hw => ho ((c.win V).2 b a hw).2.2.2))) _ _
  have hB := mbody_frame hinv.1 P1.2.2.2.2.1 hF
  have hpv : ∀ a, u.mem.perm a = (s b).mem.perm a ∧ u.mem.vmMeta a = (s b).mem.vmMeta a :=
    fun a => ⟨WU.perm a, WU.vm a⟩
  exact ⟨hinv.1, Q812X4.availNotLazy_pure (Q812X4.availNotLazy_pv (c.anl b) hpv) rfl rfl, hinv.2.1,
    hinv.2.2, hB, P1.2.2.2.2.2⟩

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_E9
/-!
# q812 `nontrivial_free` (Brief S): `queue`, the stored words

The words `postQ` asks for, after the non-empty-ring stores `chN` (`NC.hvN`, `NC.hactN`) and the
empty-ring stores `chE` (`NC.hvE`, `NC.hactE`), each followed by `a_or`'s `freed_mask` store.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812C (TR rd_wr upd)
open Q812L2

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {g : GroupDesc}
  {h3 : BitVec 8 × BitVec 16} {req off : Nat}

/-- The link and `freed_mask` words after the non-empty-ring stores. -/
theorem NC.hvN (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool) (fm : BitVec 32)
    {hG tG : GroupDesc} (hhG : hG ∈ (withUserSlot p.st p.gPos p.idx req off).groups)
    (htG : tG ∈ (withUserSlot p.st p.gPos p.idx req off).groups)
    (e1 : (eR (withUserSlot p.st p.gPos p.idx req off) g).head? = some hG.groupId)
    (e2 : (eR (withUserSlot p.st p.gPos p.idx req off) g).getLast? = some tG.groupId)
    (e3 : (eA (withUserSlot p.st p.gPos p.idx req off) g).head? = some hG.metaAddr)
    (e4 : (eA (withUserSlot p.st p.gPos p.idx req off) g).getLast? = some tG.metaAddr)
    (hHg : hG.groupId ≠ g.groupId) (hTg : tG.groupId ≠ g.groupId) :
    ∀ x ∈ p.st.groups,
      U64At ((chN (s b).mem g.metaAddr hG.metaAddr tG.metaAddr).write32 (g.metaAddr + 0x1c#64) fm)
        x.metaAddr (eP (withUserSlot p.st p.gPos p.idx req off) g x) ∧
      U64At ((chN (s b).mem g.metaAddr hG.metaAddr tG.metaAddr).write32 (g.metaAddr + 0x1c#64) fm)
        (x.metaAddr + 8#64) (eN (withUserSlot p.st p.gPos p.idx req off) g x) ∧
      U32At ((chN (s b).mem g.metaAddr hG.metaAddr tG.metaAddr).write32 (g.metaAddr + 0x1c#64) fm)
        (x.metaAddr + 28#64) (if x.groupId = g.groupId then fm else x.freedMask) := by
  intro x hx
  have hsi := V.hsi
  have hr := c.lrwS V b
  have hHM : hG.metaAddr ≠ V.gW.metaAddr := fun e =>
    hHg ((show _ = V.gW.groupId from congrArg GroupDesc.groupId (V.metaInj (y := V.gW) hhG V.wmem e)))
  have hTM : tG.metaAddr ≠ V.gW.metaAddr := fun e =>
    hTg ((show _ = V.gW.groupId from congrArg GroupDesc.groupId (V.metaInj (y := V.gW) htG V.wmem e)))
  have r28 : Q772.RwN (chN (s b).mem V.gW.metaAddr hG.metaAddr tG.metaAddr)
      (V.gW.metaAddr + BitVec.ofNat 64 28) 4 :=
    ((hr.chN V.gW.metaAddr hG.metaAddr tG.metaAddr) V.gW V.wmem).2.2
  have K : ∀ {y : GroupDesc}, y ∈ (withUserSlot p.st p.gPos p.idx req off).groups → ∀ {o n : Nat},
      o + n ≤ 40 → (y.metaAddr ≠ V.gW.metaAddr ∨ o + n ≤ 28 ∨ 28 + 4 ≤ o) →
      ∀ {bs : List (BitVec 8)}, bs.length = n →
      BytesAt (chN (s b).mem V.gW.metaAddr hG.metaAddr tG.metaAddr) (y.metaAddr + BitVec.ofNat 64 o) bs →
      BytesAt ((chN (s b).mem V.gW.metaAddr hG.metaAddr tG.metaAddr).write32
        (V.gW.metaAddr + BitVec.ofNat 64 28) fm) (y.metaAddr + BitVec.ofNat 64 o) bs :=
    by intro y hy o n ho hd bs hl h; exact bw32 hsi hy V.wmem ho (by omega) hd r28 fm hl h
  by_cases hxg : x.groupId = g.groupId
  · rw [V.eq hx hxg]
    refine ⟨?_, ?_, ?_⟩
    · have h := K V.wmem (o := 0) (n := 8) (by omega) (Or.inr (Or.inl (by omega))) (len_leBytes64_q837l _)
        (chN_G0 hsi V.wmem hhG htG hHM hTM hr)
      rw [BitVec.add_zero] at h
      have ev : eP (withUserSlot p.st p.gPos p.idx req off) g g = tG.metaAddr := by
        unfold eP; rw [if_pos rfl, e4]; rfl
      rw [ev]; exact h
    · have h := K V.wmem (o := 8) (n := 8) (by omega) (Or.inr (Or.inl (by omega))) (len_leBytes64_q837l _)
        (chN_G8 hsi V.wmem hhG htG hHM hTM hr)
      have ev : eN (withUserSlot p.st p.gPos p.idx req off) g g = hG.metaAddr := by
        unfold eN; rw [if_pos rfl, e3]; rfl
      rw [ev]; exact h
    · rw [if_pos rfl]; exact u32w fm r28
  · have hxW := V.memW hx hxg
    have hxM : x.metaAddr ≠ V.gW.metaAddr := fun e =>
      hxg ((show _ = V.gW.groupId from congrArg GroupDesc.groupId (V.metaInj (y := V.gW) hxW V.wmem e)))
    have lx := c.lkS V b hxW
    refine ⟨?_, ?_, ?_⟩
    · by_cases hxH : x.groupId = hG.groupId
      · have ex := V.idInj hxW hhG hxH
        have ev : eP (withUserSlot p.st p.gPos p.idx req off) g x = g.metaAddr := by
          unfold eP; rw [if_neg hxg, if_pos (by rw [e1, hxH])]
        rw [ev, ex]
        have h := K hhG (o := 0) (by omega) (Or.inl hHM) (len_leBytes64_q837l _)
          (chN_H0 hsi V.wmem hhG htG hHM hTM hr)
        rw [BitVec.add_zero] at h; exact h
      · have ev : eP (withUserSlot p.st p.gPos p.idx req off) g x = x.prevMeta := by
          unfold eP
          rw [if_neg hxg, if_neg (by rw [e1]; exact fun h => hxH (Option.some.inj h).symm)]
        have hxHM : x.metaAddr ≠ hG.metaAddr := fun e =>
          hxH (congrArg GroupDesc.groupId (V.metaInj hxW hhG e))
        rw [ev]
        have h := K hxW (o := 0) (by omega) (Or.inl hxM) (len_leBytes64_q837l _)
          (chN_X hsi V.wmem hhG htG hHM hTM hr hxW (o := 0) (by omega) (Or.inl hxM)
            (Or.inr (Or.inl (by omega))) (Or.inl hxHM) (len_leBytes64_q837l _) lx.1)
        rw [BitVec.add_zero] at h; exact h
    · by_cases hxT : x.groupId = tG.groupId
      · have ex := V.idInj hxW htG hxT
        have ev : eN (withUserSlot p.st p.gPos p.idx req off) g x = g.metaAddr := by
          unfold eN; rw [if_neg hxg, if_pos (by rw [e2, hxT])]
        rw [ev, ex]
        exact K htG (o := 8) (by omega) (Or.inl hTM) (len_leBytes64_q837l _)
          (chN_T8 hsi V.wmem hhG htG hHM hTM hr)
      · have ev : eN (withUserSlot p.st p.gPos p.idx req off) g x = x.nextMeta := by
          unfold eN
          rw [if_neg hxg, if_neg (by rw [e2]; exact fun h => hxT (Option.some.inj h).symm)]
        have hxTM : x.metaAddr ≠ tG.metaAddr := fun e =>
          hxT (congrArg GroupDesc.groupId (V.metaInj hxW htG e))
        rw [ev]
        exact K hxW (o := 8) (by omega) (Or.inl hxM) (len_leBytes64_q837l _)
          (chN_X hsi V.wmem hhG htG hHM hTM hr hxW (o := 8) (by omega) (Or.inl hxM)
            (Or.inl hxTM) (Or.inr (by omega)) (len_leBytes64_q837l _) lx.2.1)
    · rw [if_neg hxg]
      exact K hxW (o := 28) (by omega) (Or.inl hxM) (len_leBytes32_q837l _)
        (chN_X hsi V.wmem hhG htG hHM hTM hr hxW (o := 28) (by omega) (Or.inl hxM)
          (Or.inr (Or.inr (by omega))) (Or.inr (by omega)) (len_leBytes32_q837l _) lx.2.2)

/-- The active heads after the non-empty-ring stores: unchanged. -/
theorem NC.hactN (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool) (fm : BitVec 32)
    {hG tG : GroupDesc} (hhG : hG ∈ (withUserSlot p.st p.gPos p.idx req off).groups)
    (htG : tG ∈ (withUserSlot p.st p.gPos p.idx req off).groups)
    (hne' : eR (withUserSlot p.st p.gPos p.idx req off) g ≠ []) :
    ∀ sc, sc < 48 →
      U64At ((chN (s b).mem g.metaAddr hG.metaAddr tG.metaAddr).write32 (g.metaAddr + 0x1c#64) fm)
        (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * sc))
        (if sc = g.sc ∧ eR (withUserSlot p.st p.gPos p.idx req off) g = [] then g.metaAddr
          else activeHeadMeta p.st sc) := by
  intro sc hsc
  rw [if_neg (fun h => hne' h.2)]
  have hr := c.lrwS V b
  have Wc : Q772.Wrote (LW (withUserSlot p.st p.gPos p.idx req off)) (s b).mem
      ((chN (s b).mem V.gW.metaAddr hG.metaAddr tG.metaAddr).write32 (V.gW.metaAddr + 0x1c#64) fm) :=
    (chN_wrote V.wmem hhG htG hr).trans_q837l
      (Q772.Wrote.w32 fm (lw28 V.wmem) ((hr.chN V.gW.metaAddr hG.metaAddr tG.metaAddr) V.gW V.wmem).2.2)
  exact bytesAt_wr Wc (fun i hi hw => lw_img V.hsi (c.msepW V) hw (by
    rw [add_ofNat_add_q837l]
    exact heapStatic_image (ctx_hs _ (by simp [leBytes64] at hi; omega)))) (c.actS b hsc)

/-- The link and `freed_mask` words after the empty-ring stores. -/
theorem NC.hvE (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool) (fm : BitVec 32)
    (h48 : g.sc < 48) (hR : eR (withUserSlot p.st p.gPos p.idx req off) g = []) :
    ∀ x ∈ p.st.groups,
      U64At ((chE (s b).mem g.metaAddr (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * g.sc))).write32
        (g.metaAddr + 0x1c#64) fm) x.metaAddr (eP (withUserSlot p.st p.gPos p.idx req off) g x) ∧
      U64At ((chE (s b).mem g.metaAddr (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * g.sc))).write32
        (g.metaAddr + 0x1c#64) fm) (x.metaAddr + 8#64) (eN (withUserSlot p.st p.gPos p.idx req off) g x) ∧
      U32At ((chE (s b).mem g.metaAddr (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * g.sc))).write32
        (g.metaAddr + 0x1c#64) fm) (x.metaAddr + 28#64)
        (if x.groupId = g.groupId then fm else x.freedMask) := by
  intro x hx
  have hsi := V.hsi
  have hr := c.lrwS V b
  have hrA : Q772.RwN (s b).mem (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * g.sc)) 8 :=
    Q812C.rwN_of (c.actS b h48) 8 (by simp [leBytes64])
  have hA : ∀ x ∈ (withUserSlot p.st p.gPos p.idx req off).groups, ∀ y, y < 40 → ∀ i, i < 8 →
      x.metaAddr + BitVec.ofNat 64 y ≠
        mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * g.sc) + BitVec.ofNat 64 i :=
    fun x hx y hy i hi e => (c.metaFpX V hx hy).2.2 (by
      rw [e, add_ofNat_add_q837l]; exact heapStatic_image (ctx_hs _ (by omega)))
  have r28 : Q772.RwN (chE (s b).mem V.gW.metaAddr (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * g.sc)))
      (V.gW.metaAddr + BitVec.ofNat 64 28) 4 :=
    ((hr.chE V.gW.metaAddr _) V.gW V.wmem).2.2
  have K : ∀ {y : GroupDesc}, y ∈ (withUserSlot p.st p.gPos p.idx req off).groups → ∀ {o n : Nat},
      o + n ≤ 40 → (y.metaAddr ≠ V.gW.metaAddr ∨ o + n ≤ 28 ∨ 28 + 4 ≤ o) →
      ∀ {bs : List (BitVec 8)}, bs.length = n →
      BytesAt (chE (s b).mem V.gW.metaAddr (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * g.sc)))
        (y.metaAddr + BitVec.ofNat 64 o) bs →
      BytesAt ((chE (s b).mem V.gW.metaAddr (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * g.sc))).write32
        (V.gW.metaAddr + BitVec.ofNat 64 28) fm) (y.metaAddr + BitVec.ofNat 64 o) bs :=
    by intro y hy o n ho hd bs hl h; exact bw32 hsi hy V.wmem ho (by omega) hd r28 fm hl h
  by_cases hxg : x.groupId = g.groupId
  · rw [V.eq hx hxg]
    have hG := chE_G hsi V.wmem hr hrA hA
    refine ⟨?_, ?_, ?_⟩
    · have h := K V.wmem (o := 0) (n := 8) (by omega) (Or.inr (Or.inl (by omega))) (len_leBytes64_q837l _) hG.1
      rw [BitVec.add_zero] at h
      have ev : eP (withUserSlot p.st p.gPos p.idx req off) g g = g.metaAddr := by
        unfold eP eA; rw [if_pos rfl, hR]; rfl
      rw [ev]; exact h
    · have h := K V.wmem (o := 8) (n := 8) (by omega) (Or.inr (Or.inl (by omega))) (len_leBytes64_q837l _) hG.2
      have ev : eN (withUserSlot p.st p.gPos p.idx req off) g g = g.metaAddr := by
        unfold eN eA; rw [if_pos rfl, hR]; rfl
      rw [ev]; exact h
    · rw [if_pos rfl]; exact u32w fm r28
  · have hxW := V.memW hx hxg
    have hxM : x.metaAddr ≠ V.gW.metaAddr := fun e =>
      hxg ((show _ = V.gW.groupId from congrArg GroupDesc.groupId (V.metaInj (y := V.gW) hxW V.wmem e)))
    have lx := c.lkS V b hxW
    refine ⟨?_, ?_, ?_⟩
    · have ev : eP (withUserSlot p.st p.gPos p.idx req off) g x = x.prevMeta := by
        unfold eP; rw [if_neg hxg, if_neg (by rw [hR]; simp)]
      rw [ev]
      have h := K hxW (o := 0) (by omega) (Or.inl hxM) (len_leBytes64_q837l _)
        (chE_X hsi V.wmem hr hrA hA hxW (o := 0) (by omega) (Or.inl hxM) (len_leBytes64_q837l _) lx.1)
      rw [BitVec.add_zero] at h; exact h
    · have ev : eN (withUserSlot p.st p.gPos p.idx req off) g x = x.nextMeta := by
        unfold eN; rw [if_neg hxg, if_neg (by rw [hR]; simp)]
      rw [ev]
      exact K hxW (o := 8) (by omega) (Or.inl hxM) (len_leBytes64_q837l _)
        (chE_X hsi V.wmem hr hrA hA hxW (o := 8) (by omega) (Or.inl hxM) (len_leBytes64_q837l _) lx.2.1)
    · rw [if_neg hxg]
      exact K hxW (o := 28) (by omega) (Or.inl hxM) (len_leBytes32_q837l _)
        (chE_X hsi V.wmem hr hrA hA hxW (o := 28) (by omega) (Or.inl hxM) (len_leBytes32_q837l _) lx.2.2)

/-- The active heads after the empty-ring stores. -/
theorem NC.hactE (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool) (fm : BitVec 32)
    (h48 : g.sc < 48) (hR : eR (withUserSlot p.st p.gPos p.idx req off) g = []) :
    ∀ sc, sc < 48 →
      U64At ((chE (s b).mem g.metaAddr (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * g.sc))).write32
        (g.metaAddr + 0x1c#64) fm) (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * sc))
        (if sc = g.sc ∧ eR (withUserSlot p.st p.gPos p.idx req off) g = [] then g.metaAddr
          else activeHeadMeta p.st sc) := by
  intro sc hsc
  have hr := c.lrwS V b
  have hrA : Q772.RwN (s b).mem (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * g.sc)) 8 :=
    Q812C.rwN_of (c.actS b h48) 8 (by simp [leBytes64])
  have r28 : Q772.RwN (chE (s b).mem V.gW.metaAddr (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * g.sc)))
      (V.gW.metaAddr + 0x1c#64) 4 :=
    ((hr.chE V.gW.metaAddr _) V.gW V.wmem).2.2
  have W32 := Q772.Wrote.w32 fm (lw28 V.wmem) r28
  have nLW : ∀ i, i < 8 → ¬ LW (withUserSlot p.st p.gPos p.idx req off)
      (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * sc) + BitVec.ofNat 64 i) := fun i hi hw =>
    lw_img V.hsi (c.msepW V) hw (by rw [add_ofNat_add_q837l]; exact heapStatic_image (ctx_hs _ (by omega)))
  by_cases e : sc = g.sc
  · subst e
    rw [if_pos ⟨rfl, hR⟩]
    have h1 : U64At (chE (s b).mem V.gW.metaAddr (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * V.gW.sc)))
        (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * V.gW.sc)) V.gW.metaAddr := by
      unfold chE; exact u64w (Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ hrA))
    exact bytesAt_wr W32 (fun i hi hw => nLW i (by simp [leBytes64] at hi; omega) hw) h1
  · rw [if_neg (fun h => e h.1)]
    have Wc := (chE_wrote V.wmem hr hrA).trans_q837l (W32.mono_q837l (fun a h => Or.inl h))
    exact bytesAt_wr Wc (fun i hi hw => by
      have hi8 : i < 8 := by simp [leBytes64] at hi; omega
      rcases hw with hw | ⟨j, hj, he⟩
      · exact nLW i hi8 hw
      · exact act_ne hsc h48 hi8 hj e he) (c.actS b hsc)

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
variable {A : BitVec 64 → Prop} {m₁ m₂ : Memory}

theorem mlw64 (h : Q812CF4.ML A m₁ m₂) (x v : BitVec 64) :
    Q812CF4.ML A (m₁.write64 x v) (m₂.write64 x v) := by
  unfold Mem.write64
  exact (((((((h.w8 _ _).w8 _ _).w8 _ _).w8 _ _).w8 _ _).w8 _ _).w8 _ _).w8 _ _

theorem ml_chN (h : Q812CF4.ML A m₁ m₂) (M H T : BitVec 64) :
    Q812CF4.ML A (chN m₁ M H T) (chN m₂ M H T) := by
  unfold chN; exact mlw64 (mlw64 (mlw64 (mlw64 h _ _) _ _) _ _) _ _

theorem ml_chE (h : Q812CF4.ML A m₁ m₂) (M a : BitVec 64) :
    Q812CF4.ML A (chE m₁ M a) (chE m₂ M a) := by
  unfold chE; exact mlw64 (mlw64 (mlw64 h _ _) _ _) _ _

end

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {k : State → State} {g : GroupDesc}
  {h3 : BitVec 8 × BitVec 16} {req off : Nat}

theorem NC.winNot (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool) {a : BitVec 64}
    (hw : Win (s false).sp 0x20 a) : ¬ (LW (withUserSlot p.st p.gPos p.idx req off) a ∨ ActW a) := by
  rintro (⟨x, hx, y, hy, rfl⟩ | ⟨j, hj, rfl⟩)
  · exact c.metaWinX V hx (by omega) hw
  · exact c.ctxW V b _ (by omega) hw

/-- The frame's words survive `queue`'s stores. -/
theorem NC.frRd (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool) {m' : Memory}
    (hW : Q772.Wrote (fun a => LW (withUserSlot p.st p.gPos p.idx req off) a ∨ ActW a)
      (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) m') :
    m'.read64 ((s false).sp + 0xffffffffffffffe0#64) = (s b).regs.read 29 ∧
      m'.read64 ((s false).sp + 0xffffffffffffffe0#64 + 8#64) = (s b).regs.read 30 ∧
      m'.read64 ((s false).sp + 0xffffffffffffffe0#64 + 0x10#64) = (s b).regs.read 19 ∧
      m'.read64 ((s false).sp + 0xffffffffffffffe0#64 + 0x10#64 + 8#64) = (s b).regs.read 20 := by
  have hP : ∀ a, Win (s false).sp 0x20 a →
      m'.read8 a = (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)).read8 a :=
    fun a hw => hW.rd a (c.winNot V b hw)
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

/-- `meta` bytes are apart from the active-head words. -/
theorem NC.actApart (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) {sc : Nat} (hsc : sc < 48) :
    ∀ x ∈ (withUserSlot p.st p.gPos p.idx req off).groups, ∀ y, y < 40 → ∀ i, i < 8 →
      x.metaAddr + BitVec.ofNat 64 y ≠ mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * sc) + BitVec.ofNat 64 i :=
  fun x hx y hy i hi e => (c.metaFpX V hx hy).2.2 (by
    rw [e, add_ofNat_add_q837l]; exact heapStatic_image (ctx_hs _ (by omega)))

/-- `queue` into an empty ring, then `a_or`. -/
theorem qTailE (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off)
    (h48 : g.sc < 48) (hl : g.lastIdx ≠ 0) (hm0 : g.freedMask ||| g.availMask = 0#32)
    (hAH : activeHeadMeta p.st g.sc ≠ g.metaAddr)
    (hne : 1#32 <<< p.idx + (g.availMask ||| g.freedMask) ≠ (2#32 <<< g.lastIdx) - 1#32)
    (hR : eR (withUserSlot p.st p.gPos p.idx req off) g = [])
    {T : Bool → State} {w : Bool → BitVec 5 → BitVec 64}
    (hT : ∀ b, SV (s b) (T b) 0x100b778#64 ((s false).sp + 0xffffffffffffffe0#64)
      (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) (w b) none (s b).os)
    (w19 : ∀ b, w b 19#5 = g.metaAddr) (w1 : ∀ b, w b 1#5 = BitVec.setWidth 64 (1#32 <<< p.idx))
    (w0 : ∀ b, w b 0#5 = BitVec.ofNat 64 (g.sc + 10)) (w2 : ∀ b, w b 2#5 = 0x1011218#64)
    (w3 : ∀ b, w b 3#5 = activeHeadMeta p.st g.sc)
    (wh : ∀ b (j : BitVec 5), 20 ≤ j.toNat → j ≠ 29#5 → w b j = (s b).regs.read j) :
    TR k s T (QN env p s) := by
  have h32 := (c.win V).1
  have hlt := c.hlt h32
  have h0 := V.ahm0 h48 hR
  have hrN := fun b => c.lrwN V b
  have hrA : ∀ b, Q772.RwN (nM (s b) ((s false).sp + 0xffffffffffffffe0#64))
      (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * g.sc)) 8 := fun b =>
    Q812C.rwN_of (c.ctx64 V b (j := 0x50 + 8 * g.sc) (by omega) (c.actS b h48)) 8 (by simp [leBytes64])
  refine stJ_q837l hT hlt 0xa778 (.cbz .W64 false (.gpr 3#5) 0x44#64) 0x100b7bc#64 rfl
    (fun b => by
      rw [x_cbz64T _ 3#5 _ rfl (by rw [(hT b).regs, w3, h0]), (hT b).pc]; rfl) (fun T5 hT5 => ?_)
  refine sStpG hT5 hlt 0xa7bc (.gpr 19#5) (.gpr 19#5) (.Offset (.gpr 19#5) 0#64) (g.metaAddr + 0#64)
    (fun _ => g.metaAddr) (fun _ => g.metaAddr) rfl (fun b => by simp [(hT5 b).regs, w19])
    (fun b => ((hrN b) V.gW V.wmem).1) (fun b => by rw [e08]; exact ((hrN b) V.gW V.wmem).2.1)
    (fun b => by simp [(hT5 b).regs, w19]) (fun b => by simp [(hT5 b).regs, w19]) (fun T6 hT6 => ?_)
  have hrA2 : ∀ b, Q772.RwN (((nM (s b) ((s false).sp + 0xffffffffffffffe0#64)).write64 (g.metaAddr + 0#64)
      g.metaAddr).write64 (g.metaAddr + 0#64 + 8#64) g.metaAddr)
      (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * g.sc)) 8 := fun b =>
    Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (hrA b))
  refine Q812CF4.sSt_q837l hT6 hlt 0xa7c0 .X64 (.gpr 19#5) (.RegOffset (.gpr 2#5) (.gpr 0#5) .UXTX 3)
    (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * g.sc)) (fun _ => g.metaAddr) rfl
    (fun b => by
      simp [(hT6 b).regs, w0, w2, mallocCtxAddr]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega)
    (fun b => hrA2 b) (fun b => by simp [(hT6 b).regs, w19])
    (fun b => Q772.code_write64_q837l _ (hT6 b).code (hrA2 b)) (fun T7 hT7 => ?_)
  refine stJ_q837l hT7 hlt 0xa7c4 (.b 0xffffffffffffffd0#64) 0x100b794#64 rfl
    (fun b => by simp [(hT7 b).pc]) (fun T8 hT8 => ?_)
  have hWN : ∀ b, Q772.Wrote (fun a => LW (withUserSlot p.st p.gPos p.idx req off) a ∨ ActW a)
      (nM (s b) ((s false).sp + 0xffffffffffffffe0#64))
      (chE (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr
        (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * g.sc))) := fun b =>
    (chE_wrote V.wmem (hrN b) (hrA b)).mono_q837l (fun a h => h.elim Or.inl (fun ⟨j, hj, e⟩ =>
      Or.inr ⟨8 * g.sc + j, by omega, by rw [e, add_ofNat_add_q837l, Nat.add_assoc]⟩))
  have hrA0 : ∀ b, Q772.RwN (s b).mem (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * g.sc)) 8 := fun b =>
    Q812C.rwN_of (c.actS b h48) 8 (by simp [leBytes64])
  have hW0 : ∀ b, Q772.Wrote (fun a => LW (withUserSlot p.st p.gPos p.idx req off) a ∨ ActW a)
      (s b).mem (chE (s b).mem g.metaAddr (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * g.sc))) := fun b =>
    (chE_wrote V.wmem (c.lrwS V b) (hrA0 b)).mono_q837l (fun a h => h.elim Or.inl (fun ⟨j, hj, e⟩ =>
      Or.inr ⟨8 * g.sc + j, by omega, by rw [e, add_ofNat_add_q837l, Nat.add_assoc]⟩))
  have hrw : ∀ b, Q772.RwN (chE (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr
      (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * g.sc))) (g.metaAddr + 0x1c#64) 4 := fun b =>
    (((hrN b).chE V.gW.metaAddr _) V.gW V.wmem).2.2
  have hFM : ∀ b, U32At (chE (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr
      (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * g.sc))) (g.metaAddr + 0x1c#64) g.freedMask := fun b =>
    chE_X V.hsi V.wmem (hrN b) (hrA b) (c.actApart V h48) V.wmem (o := 28) (by omega) (Or.inr (by omega))
      (len_leBytes32_q837l _) (c.lkN V b V.wmem).2.2
  refine aorTail c (m := fun b => chE (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr
      (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * g.sc)))
    (M := g.metaAddr) (X1 := 1#32 <<< p.idx) (FM := g.freedMask)
    (A := fun b a => Win (s false).sp 0x20 a ∨ (LW (withUserSlot p.st p.gPos p.idx req off) a ∨ ActW a))
    ⟨stQ p.st (withUserSlot p.st p.gPos p.idx req off) g (g.freedMask ||| 1#32 <<< p.idx), p.rs, 0, 0⟩
    (fun b => (hT8 b).cast_q837l rfl rfl rfl (fun _ => rfl)) h32
    w19 w1 (fun b j h h' => wh b j (by omega) h') (by have := meta_al V.hsi V.wmem; exact this) hrw (fun b => (Q812C.u32_read (hFM b)).1)
    (fun i hi => c.metaWin' V 28 (n := 4) (by omega) i hi) (fun b o ho => (hWN b).rwN (c.frRw V b o ho))
    (fun b => (c.frRd V b (hWN b)).1) (fun b => (c.frRd V b (hWN b)).2.1)
    (fun b => (c.frRd V b (hWN b)).2.2.1) (fun b => (c.frRd V b (hWN b)).2.2.2)
    (fun b => (((c.frw V b).mono_q837l (fun a h => Or.inl h)).trans_q837l ((hWN b).mono_q837l (fun a h => Or.inr h))).trans_q837l
      (Q772.Wrote.w32 _ (fun i hi => Or.inr (Or.inl (lw28 V.wmem i hi))) (hrw b)))
    (fun b a ha => ha.elim (c.winA V b) (c.lwA V b))
    (fun a ha => Q812CF4.ML.w32 (ml_chE (c.frML V) _ _) _ _ a ha) rfl
    (fun b u' hu hos htp => ?_)
  exact postQ c V b h48 hl hm0 hAH hne
    (F := fun m => chE m g.metaAddr (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * g.sc)))
    (hW0 b) (hWN b) (fun m m' a h => chE_congr h _ _) (c.hvE V b _ h48 hR) (c.hactE V b _ h48 hR)
    u' htp (by rw [hu, BitVec.or_comm]) hos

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

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {k : State → State} {g : GroupDesc}
  {h3 : BitVec 8 × BitVec 16} {req off : Nat}

/-- `queue` into a non-empty ring, then `a_or`. -/
theorem qTailN (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off)
    (h48 : g.sc < 48) (hl : g.lastIdx ≠ 0) (hm0 : g.freedMask ||| g.availMask = 0#32)
    (hAH : activeHeadMeta p.st g.sc ≠ g.metaAddr)
    (hne : 1#32 <<< p.idx + (g.availMask ||| g.freedMask) ≠ (2#32 <<< g.lastIdx) - 1#32)
    (hR : eR (withUserSlot p.st p.gPos p.idx req off) g ≠ [])
    {T : Bool → State} {w : Bool → BitVec 5 → BitVec 64}
    (hT : ∀ b, SV (s b) (T b) 0x100b778#64 ((s false).sp + 0xffffffffffffffe0#64)
      (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) (w b) none (s b).os)
    (w19 : ∀ b, w b 19#5 = g.metaAddr) (w1 : ∀ b, w b 1#5 = BitVec.setWidth 64 (1#32 <<< p.idx))
    (w3 : ∀ b, w b 3#5 = activeHeadMeta p.st g.sc)
    (wh : ∀ b (j : BitVec 5), 20 ≤ j.toNat → j ≠ 29#5 → w b j = (s b).regs.read j) :
    TR k s T (QN env p s) := by
  have h32 := (c.win V).1
  have hlt := c.hlt h32
  have hrN := fun b => c.lrwN V b
  obtain ⟨hG, hhG, tG, htG, e1, e2, e3, e4, ehp, hHg, hTg, eah⟩ :=
    V.ringQ h48 (V.offQ h48 hm0 hAH) hR
  have hH0 : hG.metaAddr ≠ 0#64 := by
    obtain ⟨_, h, _⟩ := si_wf V.hsi _ hhG; exact h
  have hHM : hG.metaAddr ≠ V.gW.metaAddr := fun e =>
    hHg (show _ = V.gW.groupId from congrArg GroupDesc.groupId (V.metaInj (y := V.gW) hhG V.wmem e))
  have hTM : tG.metaAddr ≠ V.gW.metaAddr := fun e =>
    hTg (show _ = V.gW.groupId from congrArg GroupDesc.groupId (V.metaInj (y := V.gW) htG V.wmem e))
  refine stJ_q837l hT hlt 0xa778 (.cbz .W64 false (.gpr 3#5) 0x44#64) 0x100b77c#64 rfl
    (fun b => by
      rw [x_cbz64F _ 3#5 _ rfl (by rw [(hT b).regs, w3, eah]; exact hH0), (hT b).pc]; rfl)
    (fun T5 hT5 => ?_)
  -- g->next = H
  refine Q812CF4.sSt_q837l hT5 hlt 0xa77c .X64 (.gpr 3#5) (.Offset (.gpr 19#5) 8#64) (g.metaAddr + 8#64)
    (fun _ => hG.metaAddr) rfl (fun b => by simp [(hT5 b).regs, w19])
    (fun b => ((hrN b) V.gW V.wmem).2.1) (fun b => by simp [(hT5 b).regs, w3, eah])
    (fun b => Q772.code_write64_q837l _ (hT5 b).code (((hrN b) V.gW V.wmem).2.1)) (fun T6 hT6 => ?_)
  have hT6' : ∀ b, SV (s b) (T6 b) (0x100b77c#64 + 4#64) ((s false).sp + 0xffffffffffffffe0#64)
      ((nM (s b) ((s false).sp + 0xffffffffffffffe0#64)).write64 (g.metaAddr + 8#64) hG.metaAddr)
      (w b) none (s b).os := fun b => (hT6 b).cast_q837l rfl rfl rfl (fun _ => rfl)
  -- x0 = H->prev = T
  have r1 : ∀ b, U64At ((nM (s b) ((s false).sp + 0xffffffffffffffe0#64)).write64 (g.metaAddr + 8#64)
      hG.metaAddr) (hG.metaAddr + 0#64) tG.metaAddr := fun b => by
    have := chN_r1 V.hsi V.wmem hhG htG hHM hTM (hrN b) (len_leBytes64_q837l _) (c.lkN V b hhG).1
    rw [ehp] at this; exact this
  refine Q812CF4.sLd hT6' hlt 0xa780 .W64 .X64 0#5 (.Offset (.gpr 3#5) 0#64) (hG.metaAddr + 0#64)
    (fun _ => tG.metaAddr) rfl (fun b => by simp [(hT6' b).regs, w3, eah])
    (fun b => (Q812C.u64_read (r1 b)).2) (fun b => by have := (Q812C.u64_read (r1 b)).1; simp only [BitVec.add_zero] at this; simp [this]) (fun T7 hT7 => ?_)
  -- g->prev = T
  have rw2 : ∀ b, Q772.RwN ((nM (s b) ((s false).sp + 0xffffffffffffffe0#64)).write64 (g.metaAddr + 8#64)
      hG.metaAddr) (g.metaAddr + 0#64) 8 := fun b =>
    (((hrN b).w64 (V.gW.metaAddr + 8#64) hG.metaAddr) V.gW V.wmem).1
  refine Q812CF4.sSt_q837l hT7 hlt 0xa784 .X64 (.gpr 0#5) (.Offset (.gpr 19#5) 0#64) (g.metaAddr + 0#64)
    (fun _ => tG.metaAddr) rfl (fun b => by simp [(hT7 b).regs, w19])
    (fun b => rw2 b) (fun b => by simp [(hT7 b).regs])
    (fun b => Q772.code_write64_q837l _ (hT7 b).code (rw2 b)) (fun T8 hT8 => ?_)
  have hT8' : ∀ b, SV (s b) (T8 b) (0x100b77c#64 + 4#64 + 4#64 + 4#64) ((s false).sp + 0xffffffffffffffe0#64)
      (((nM (s b) ((s false).sp + 0xffffffffffffffe0#64)).write64 (g.metaAddr + 8#64) hG.metaAddr).write64
        (g.metaAddr + 0#64) tG.metaAddr) (upd (w b) 0#5 tG.metaAddr) none (s b).os :=
    fun b => (hT8 b).cast_q837l rfl rfl rfl (fun _ => rfl)
  -- T->next = g
  have rw3 : ∀ b, Q772.RwN (((nM (s b) ((s false).sp + 0xffffffffffffffe0#64)).write64 (g.metaAddr + 8#64)
      hG.metaAddr).write64 (g.metaAddr + 0#64) tG.metaAddr) (tG.metaAddr + 8#64) 8 := fun b =>
    ((((hrN b).w64 (V.gW.metaAddr + 8#64) hG.metaAddr).w64 (V.gW.metaAddr + 0#64) tG.metaAddr) tG htG).2.1
  refine Q812CF4.sSt_q837l hT8' hlt 0xa788 .X64 (.gpr 19#5) (.Offset (.gpr 0#5) 8#64) (tG.metaAddr + 8#64)
    (fun _ => g.metaAddr) rfl (fun b => by simp [(hT8' b).regs])
    (fun b => rw3 b) (fun b => by simp [(hT8' b).regs, w19])
    (fun b => Q772.code_write64_q837l _ (hT8' b).code (rw3 b)) (fun T9 hT9 => ?_)
  have hT9' : ∀ b, SV (s b) (T9 b) (0x100b77c#64 + 4#64 + 4#64 + 4#64 + 4#64)
      ((s false).sp + 0xffffffffffffffe0#64)
      ((((nM (s b) ((s false).sp + 0xffffffffffffffe0#64)).write64 (g.metaAddr + 8#64) hG.metaAddr).write64
        (g.metaAddr + 0#64) tG.metaAddr).write64 (tG.metaAddr + 8#64) g.metaAddr)
      (upd (w b) 0#5 tG.metaAddr) none (s b).os :=
    fun b => (hT9 b).cast_q837l rfl rfl rfl (fun _ => rfl)
  -- x0 = g->next = H
  have r4 : ∀ b, BytesAt ((((nM (s b) ((s false).sp + 0xffffffffffffffe0#64)).write64 (g.metaAddr + 8#64)
      hG.metaAddr).write64 (g.metaAddr + 0#64) tG.metaAddr).write64 (tG.metaAddr + 8#64) g.metaAddr)
      (g.metaAddr + 8#64) (leBytes64 hG.metaAddr) := fun b =>
    chN_r2 V.hsi V.wmem hhG htG hHM hTM (hrN b)
  refine Q812CF4.sLd hT9' hlt 0xa78c .W64 .X64 0#5 (.Offset (.gpr 19#5) 8#64) (g.metaAddr + 8#64)
    (fun _ => hG.metaAddr) rfl (fun b => by simp [(hT9' b).regs, w19])
    (fun b => (Q812C.u64_read (r4 b)).2) (fun b => by have := (Q812C.u64_read (r4 b)).1; simp only [BitVec.add_zero] at this; simp [this]) (fun T10 hT10 => ?_)
  -- H->prev = g
  have rw5 : ∀ b, Q772.RwN ((((nM (s b) ((s false).sp + 0xffffffffffffffe0#64)).write64 (g.metaAddr + 8#64)
      hG.metaAddr).write64 (g.metaAddr + 0#64) tG.metaAddr).write64 (tG.metaAddr + 8#64) g.metaAddr)
      (hG.metaAddr + 0#64) 8 := fun b =>
    (((((hrN b).w64 (V.gW.metaAddr + 8#64) hG.metaAddr).w64 (V.gW.metaAddr + 0#64) tG.metaAddr).w64
      (tG.metaAddr + 8#64) V.gW.metaAddr) hG hhG).1
  refine Q812CF4.sSt_q837l hT10 hlt 0xa790 .X64 (.gpr 19#5) (.Offset (.gpr 0#5) 0#64) (hG.metaAddr + 0#64)
    (fun _ => g.metaAddr) rfl (fun b => by simp [(hT10 b).regs])
    (fun b => rw5 b) (fun b => by simp [(hT10 b).regs, w19])
    (fun b => Q772.code_write64_q837l _ (hT10 b).code (rw5 b)) (fun T11 hT11 => ?_)
  -- a_or
  have hWN : ∀ b, Q772.Wrote (fun a => LW (withUserSlot p.st p.gPos p.idx req off) a ∨ ActW a)
      (nM (s b) ((s false).sp + 0xffffffffffffffe0#64))
      (chN (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr hG.metaAddr tG.metaAddr) :=
    fun b => (chN_wrote V.wmem hhG htG (hrN b)).mono_q837l (fun a h => Or.inl h)
  have hW0 : ∀ b, Q772.Wrote (fun a => LW (withUserSlot p.st p.gPos p.idx req off) a ∨ ActW a)
      (s b).mem (chN (s b).mem g.metaAddr hG.metaAddr tG.metaAddr) :=
    fun b => (chN_wrote V.wmem hhG htG (c.lrwS V b)).mono_q837l (fun a h => Or.inl h)
  have hrw : ∀ b, Q772.RwN (chN (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr hG.metaAddr
      tG.metaAddr) (g.metaAddr + 0x1c#64) 4 := fun b =>
    (((hrN b).chN V.gW.metaAddr hG.metaAddr tG.metaAddr) V.gW V.wmem).2.2
  have hFM : ∀ b, U32At (chN (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr hG.metaAddr
      tG.metaAddr) (g.metaAddr + 0x1c#64) g.freedMask := fun b =>
    chN_X V.hsi V.wmem hhG htG hHM hTM (hrN b) V.wmem (o := 28) (by omega) (Or.inr (by omega))
      (Or.inl (Ne.symm hTM)) (Or.inr (by omega)) (len_leBytes32_q837l _) (c.lkN V b V.wmem).2.2
  refine aorTail c (m := fun b => chN (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr
      hG.metaAddr tG.metaAddr)
    (v := fun b => upd (upd (w b) 0#5 tG.metaAddr) 0#5 hG.metaAddr)
    (M := g.metaAddr) (X1 := 1#32 <<< p.idx) (FM := g.freedMask)
    (A := fun b a => Win (s false).sp 0x20 a ∨ (LW (withUserSlot p.st p.gPos p.idx req off) a ∨ ActW a))
    ⟨stQ p.st (withUserSlot p.st p.gPos p.idx req off) g (g.freedMask ||| 1#32 <<< p.idx), p.rs, 0, 0⟩
    (fun b => (hT11 b).cast_q837l rfl rfl rfl (fun _ => rfl)) h32
    (fun b => by simp [w19]) (fun b => by simp [w1])
    (fun b j h20 h29 => by
      have j0 : j ≠ 0#5 := by rintro rfl; simp at h20
      simp [j0]; exact wh b j (by omega) h29)
    (by have := meta_al V.hsi V.wmem; exact this) hrw (fun b => (Q812C.u32_read (hFM b)).1)
    (fun i hi => c.metaWin' V 28 (n := 4) (by omega) i hi) (fun b o ho => (hWN b).rwN (c.frRw V b o ho))
    (fun b => (c.frRd V b (hWN b)).1) (fun b => (c.frRd V b (hWN b)).2.1)
    (fun b => (c.frRd V b (hWN b)).2.2.1) (fun b => (c.frRd V b (hWN b)).2.2.2)
    (fun b => (((c.frw V b).mono_q837l (fun a h => Or.inl h)).trans_q837l ((hWN b).mono_q837l (fun a h => Or.inr h))).trans_q837l
      (Q772.Wrote.w32 _ (fun i hi => Or.inr (Or.inl (lw28 V.wmem i hi))) (hrw b)))
    (fun b a ha => ha.elim (c.winA V b) (c.lwA V b))
    (fun a ha => Q812CF4.ML.w32 (ml_chN (c.frML V) _ _ _) _ _ a ha) rfl
    (fun b u' hu hos htp => ?_)
  exact postQ c V b h48 hl hm0 hAH hne (F := fun m => chN m g.metaAddr hG.metaAddr tG.metaAddr)
    (hW0 b) (hWN b) (fun m m' a h => chN_congr h _ _ _)
    (c.hvN V b _ hhG htG e1 e2 e3 e4 hHg hTg) (c.hactN V b _ hhG htG hR)
    u' htp (by rw [hu, BitVec.or_comm]) hos

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_Fin
/-!
# q812 `nontrivial_free` (Brief S): the induction and the case split

* `CN k env n`: the contract `ml2_nontrivialFreeOk_v2` restricted to groups with `48 − sc < n`;
* `HQN k`: the remaining freed-bit case (the group has no bit in a mask and is not its ring's
  head: `queue` links it in);
* `HFull k`: the group becomes all free (`okay_to_free`, then either the `a_or` tail with an empty
  group kept, or `free_group`, possibly nested through the recursive call, whose contract is given
  for the larger classes);
* `nf_body`: the case split; `cn_all`: strong induction on `48 − sc`;
* `nf_of`: the published statement's type from `HQN` and `HFull`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812NF

open Q812C (TR)

section
variable {k : State → State}

/-- The case split. -/
theorem nf_body (hq : HQN k) (hf : HFull k) {env : HeapEnv} {p : MArgs} {s : Bool → State}
    (c : NC env p s) (IH : ∀ g, p.st.groups[p.gPos]? = some g → CN k env (48 - g.sc)) :
    TR k s s (QN env p s) := by
  obtain ⟨g, h3, req, off, V⟩ := vd_of (c.pre false).1
  by_cases hall : 1#32 <<< p.idx + (g.availMask ||| g.freedMask) = (2#32 <<< g.lastIdx) - 1#32
  · exact hf env p s g h3 req off c V hall (IH g V.hg)
  · by_cases hm : g.freedMask ||| g.availMask = 0#32
    · by_cases hh : activeHeadMeta p.st g.sc = g.metaAddr
      · exact caseQH c V hall hm hh
      · exact hq env p s g h3 req off c V hall hm hh
    · exact caseA c V hall hm

theorem nc_of {env : HeapEnv} {p : MArgs} {s : Bool → State} (hpc : ∀ b, (s b).pc = 0x100b320#64)
    (hrun : ∀ b, (s b).status = .Running) (hld : ∀ b, ImageLoaded (s b))
    (hpre : ∀ b, EnvOk (s b) ∧ (s b).dit = true ∧ (s b).sp.toNat % 16 = 0 ∧
      (s b).regs.read 30 ∈ [0x100ba94#64, 0x100b724#64] ∧ NPre env p (s b))
    (hlow : Arm64Ct.LowEq p.sec (s false) (s true)) : NC env p s :=
  ⟨hpc, hrun, hld, fun b => (hpre b).1, fun b => (hpre b).2.1, fun b => (hpre b).2.2.1,
    fun b => (hpre b).2.2.2.1, fun b => (hpre b).2.2.2.2, hlow⟩

/-- Strong induction on `48 − sc`. -/
theorem cn_all (hq : HQN k) (hf : HFull k) (env : HeapEnv) : ∀ n, CN k env n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold CN
    refine Arm64Ct.ctCallOut_of_treach k (fun p s hpc hrun hld hns hpre hlow => ?_)
    have c : NC env p s := nc_of hpc hrun hld
      (fun b => ⟨(hpre b).1, (hpre b).2.1, (hpre b).2.2.1, (hpre b).2.2.2.1, (hpre b).2.2.2.2.1⟩)
      hlow
    exact nf_body hq hf c (fun g hg => ih _ ((hpre false).2.2.2.2.2 g hg))

/-- The published statement's type from the two remaining cases. -/
theorem nf_of (hq : ∀ k, Arm64Ct.KernelOk k → HQN k) (hf : ∀ k, Arm64Ct.KernelOk k → HFull k) :
    ∀ k, Arm64Ct.KernelOk k → ∀ env,
      Arm64Ct.CtCallOut ImageLoaded EnvOk EnvKept [0x100ba94#64, 0x100b724#64] InMain
        (Arm64Ct.kernelProgram k) 0x100b320#64
        (fun (p : MArgs) s =>
          Vacated p.st p.gPos p.idx ∧ AvailNotLazy s p.st ∧ MBody env p.L p.st p.rs p.fl s ∧
            MSecPre env p s ∧
          ¬ p.sec.regs 0 ∧ ¬ p.sec.regs 1 ∧
          ∃ g, p.st.groups[p.gPos]? = some g ∧ s.regs.read 0 = g.metaAddr ∧
            s.regs.read 1 = BitVec.ofNat 64 p.idx ∧ StackOk p.stackLo (ntFreeStack g.sc) s)
        (fun p => p.sec) (fun p _ s₀ _ => mSecOut p (fun i => i = 0#5 ∨ i = 1#5) s₀)
        (fun p (w : MOut) s₀ s =>
          MCallPost env p.L p.st p.rs p.fl p.stackLo s₀ s ∧
          (∀ a, s.mem.perm a = s₀.mem.perm a ∧ s.mem.vmMeta a = s₀.mem.vmMeta a) ∧
          s.physMemAvail = s₀.physMemAvail ∧ s.os.brk = s₀.os.brk ∧
          w.rs = p.rs ∧
          Mng.StateInv w.st ∧ AvailNotLazy s w.st ∧ MExtraInv w.st ∧ NoEmptyTrimmed w.st ∧
          MBody env p.L w.st p.rs p.fl s ∧
          FreedMap env p.L p.st w.st p.rs (s.regs.read 0) (s.regs.read 1)) := by
  intro k hk env
  refine Arm64Ct.ctCallOut_of_treach k (fun p s hpc hrun hld hns hpre hlow => ?_)
  have c : NC env p s := nc_of hpc hrun hld hpre hlow
  exact nf_body (hq k hk) (hf k hk) c (fun g _ => cn_all (hq k hk) (hf k hk) env _)

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_E12
/-!
# q812 `nontrivial_free` (Brief S): case QN

`caseQN`: the group was full (`mask = 0`) and is not its ring's head: the entry, the head test,
`queue` (`0x100b760`–`0x100b7c4`) and `a_or`. `hqn`: Brief S's `HQN k`.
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

theorem x_cbnz64F (u : State) (r : BitVec 5) (off : BitVec 64) (hr : (r == 31#5) = false)
    (h : u.regs.read r = 0#64) :
    execInstPure (.cbz .W64 true (.gpr r) off) u = { u with pc := u.pc + 4#64 } := by
  simp [execInstPure, CpuState.readReg, CpuState.readReg64, hr, h, CpuState.advancePC]

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {k : State → State} {g : GroupDesc}
  {h3 : BitVec 8 × BitVec 16} {req off : Nat}

/-- Case QN: the group was full (`mask = 0`) and is not its ring's head. -/
theorem caseQN (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off)
    (hne : 1#32 <<< p.idx + (g.availMask ||| g.freedMask) ≠ (2#32 <<< g.lastIdx) - 1#32)
    (hm0 : g.freedMask ||| g.availMask = 0#32) (hAH : activeHeadMeta p.st g.sc ≠ g.metaAddr) :
    TR k s s (QN env p s) := by
  have hl := V.last_pos hne hm0
  have h48 := V.sc48 hl
  have hlt := c.hlt (c.win V).1
  have lk0 := V.lnk0 h48 hm0 hAH
  refine c.entry V (fun T hT => ?_)
  obtain ⟨u, hU⟩ := Q812CF4.bchoose hT
  have hne' : (1#32 <<< p.idx) + (g.freedMask ||| g.availMask) ≠ (2#32 <<< g.lastIdx) - 1#32 := by
    rw [BitVec.or_comm]; exact hne
  refine Q812CF4.sBc (fun b => (hU b).1) hlt 0xa36c .EQ 0x1c#64 0x100b370#64 rfl
    (by rw [c_eqF, decide_eq_false hne']; rfl) (fun T2 hT2 => ?_)
  refine qRun c V h48 hT2 (fun b => (hU b).2.1) (fun b => by rw [(hU b).2.2.2.1, hm0]; rfl)
    (fun b => (hU b).2.2.2.2.2.1) (fun h => absurd h hAH) (fun _ T' hT' => ?_)
  obtain ⟨v, hV⟩ := Q812CF4.bchoose hT'
  have v19 : ∀ b, v b 19#5 = g.metaAddr := fun b => by
    rw [(hV b).2.2.2.2 _ (by decide) (by decide) (by decide)]; exact (hU b).2.2.2.2.2.1
  have v1 : ∀ b, v b 1#5 = BitVec.setWidth 64 (1#32 <<< p.idx) := fun b => by
    rw [(hV b).2.2.2.2 _ (by decide) (by decide) (by decide)]; exact (hU b).2.2.1
  have vh : ∀ b (j : BitVec 5), 20 ≤ j.toNat → j ≠ 29#5 → v b j = (s b).regs.read j :=
    fun b j h20 h29 => by
      rw [(hV b).2.2.2.2 j (by rintro rfl; simp at h20) (by rintro rfl; simp at h20)
        (by rintro rfl; simp at h20)]
      exact (hU b).2.2.2.2.2.2.2 j h20 h29
  have hS0 := fun b => (hV b).1
  have n8 : ∀ b, U64At (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) (g.metaAddr + 8#64) 0#64 :=
    fun b => by
      have := (c.lkN V b V.wmem).2.1
      rw [show V.gW.nextMeta = 0#64 from lk0.2] at this; exact this
  have n0 : ∀ b, U64At (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) (g.metaAddr + 0#64) 0#64 :=
    fun b => by
      have := (c.lkN V b V.wmem).1
      rw [show V.gW.prevMeta = 0#64 from lk0.1] at this; exact this
  -- ldr x4, [x19, #8]; cbnz x4
  refine Q812CF4.sLd hS0 hlt 0xa760 .W64 .X64 4#5 (.Offset (.gpr 19#5) 8#64) (g.metaAddr + 8#64)
    (fun _ => 0#64) rfl (fun b => by simp [(hS0 b).regs, v19]) (fun b => (Q812C.u64_read (n8 b)).2)
    (fun b => by simp [(Q812C.u64_read (n8 b)).1]) (fun T1 hT1 => ?_)
  refine stJ_q837l hT1 hlt 0xa764 (.cbz .W64 true (.gpr 4#5) 0xfffffffffffffc18#64) 0x100b768#64 rfl
    (fun b => by
      rw [x_cbnz64F _ 4#5 _ rfl (by rw [(hT1 b).regs]; simp), (hT1 b).pc]; rfl)
    (fun T2 hT2 => ?_)
  -- ldr x5, [x19]; cbz x5
  refine Q812CF4.sLd hT2 hlt 0xa768 .W64 .X64 5#5 (.Offset (.gpr 19#5) 0#64) (g.metaAddr + 0#64)
    (fun _ => 0#64) rfl (fun b => by simp [(hT2 b).regs, v19])
    (fun b => (Q812C.u64_read (n0 b)).2)
    (fun b => by have := (Q812C.u64_read (n0 b)).1; simp only [BitVec.add_zero] at this; simp [this])
    (fun T3 hT3 => ?_)
  refine stJ_q837l hT3 hlt 0xa76c (.cbz .W64 false (.gpr 5#5) 0xc#64) 0x100b778#64 rfl
    (fun b => by
      rw [x_cbz64T _ 5#5 _ rfl (by rw [(hT3 b).regs]; simp), (hT3 b).pc]; rfl)
    (fun T4 hT4 => ?_)
  have hT4' : ∀ b, SV (s b) (T4 b) 0x100b778#64 ((s false).sp + 0xffffffffffffffe0#64)
      (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) (upd (upd (v b) 4#5 0#64) 5#5 0#64) none (s b).os :=
    fun b => (hT4 b).weak
  have w19 : ∀ b, upd (upd (v b) 4#5 0#64) 5#5 0#64 19#5 = g.metaAddr := fun b => by simp [v19]
  have w1 : ∀ b, upd (upd (v b) 4#5 0#64) 5#5 0#64 1#5 = BitVec.setWidth 64 (1#32 <<< p.idx) :=
    fun b => by simp [v1]
  have w3 : ∀ b, upd (upd (v b) 4#5 0#64) 5#5 0#64 3#5 = activeHeadMeta p.st g.sc :=
    fun b => by simp [(hV b).2.2.2.1]
  have wh : ∀ b (j : BitVec 5), 20 ≤ j.toNat → j ≠ 29#5 →
      upd (upd (v b) 4#5 0#64) 5#5 0#64 j = (s b).regs.read j := fun b j h20 h29 => by
    have j4 : j ≠ 4#5 := by rintro rfl; simp at h20
    have j5 : j ≠ 5#5 := by rintro rfl; simp at h20
    simp [j4, j5]; exact vh b j h20 h29
  by_cases hR : eR (withUserSlot p.st p.gPos p.idx req off) g = []
  · refine qTailE c V h48 hl hm0 hAH hne hR hT4' w19 w1 (fun b => by simp [(hV b).2.1])
      (fun b => by simp [(hV b).2.2.1]) w3 wh
  · exact qTailN c V h48 hl hm0 hAH hne hR hT4' w19 w1 w3 wh

/-- Brief S's `HQN`. -/
theorem hqn : HQN k := fun _ _ _ _ _ _ _ c V hne hm0 hAH => caseQN c V hne hm0 hAH

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_K1
/-!
# q812 `nontrivial_free` (Brief S): the kept empty group (`okay_to_free` returned 0)

When the freed slot was the group's last used one and `okay_to_free` keeps the group, the group is
freeable (GroupWf), has class `sc < 48`, its own mapping (`maplen ≠ 0`), the class stride (not
trimmed) and is alone on its active ring (`g->next == g`). Then `a_or` gives the freed-bit state
`stF`, now with an empty group, and `VD.invK` shows `StateInv`, `MExtraInv` and `NoEmptyTrimmed`
for it (LEVEL2 risk 3, `okay_to_free` against `MExtraInv`): an empty group is on its ring
(`empty_onRing`), a ring whose member links to itself has one member (`ring_alone`).
-/

open ChachaPolyCt Arm64 Mng Q812Fr2 Q812Rq Q812CF

set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Q812NF

theorem succ_mod_ne {i n : Nat} (hi : i < n) (hn : 2 ≤ n) : (i + 1) % n ≠ i := by
  by_cases h : i + 1 < n
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [show i + 1 = n by omega, Nat.mod_self]; omega

/-- A ring member whose `next` is itself is the ring's only member. -/
theorem ring_alone {X : MallocngState} (hsi : StateInv X) {sc : Nat} (hsc : sc < X.activeRings.length)
    {x : GroupDesc} (hx : x ∈ X.groups) (hxr : x.groupId ∈ X.activeRings[sc]'hsc)
    (hnx : x.nextMeta = x.metaAddr) {y : GroupDesc} (hy : y ∈ X.groups)
    (hyr : y.groupId ∈ X.activeRings[sc]'hsc) : y.groupId = x.groupId := by
  obtain ⟨d1, d2, d3, d4⟩ := si_ring hsi sc hsc
  generalize hR : X.activeRings[sc]'hsc = R at d1 d2 d3 d4 hxr hyr
  refine Classical.byContradiction fun hne => ?_
  obtain ⟨i, hi, hRi⟩ := List.getElem_of_mem hxr
  obtain ⟨k, hk, hRk⟩ := List.getElem_of_mem hyr
  have hik : i ≠ k := fun e => hne (by subst e; rw [← hRk, ← hRi])
  have hn : 2 ≤ R.length := by omega
  have hj := succ_mod_ne hi hn
  have hjl : (i + 1) % R.length < R.length := Nat.mod_lt _ (by omega)
  obtain ⟨z, hz, hz1, -⟩ := d2 (R[(i + 1) % R.length]'hjl) (List.getElem_mem _)
  have e4 := (d4 i hi x hx hRi.symm).2
  have hids := si_ids hsi
  have hnx' : x.nextMeta = z.metaAddr := by
    rw [e4]
    unfold ringNext
    have hne' : (R.map (fmeta X)).isEmpty = false := by
      cases R with
      | nil => simp at hi
      | cons a l => rfl
    rw [hne']
    simp only [Bool.false_eq_true, if_false, List.length_map]
    simp only [List.getD, List.getElem?_map, List.getElem?_eq_getElem hjl, Option.map_some,
      Option.getD_some]
    rw [← hz1, fmeta_mem hids hz]
  have hzx : z = x := nodup_map_inj (si_metas' hsi) hz hx (by rw [← hnx', hnx])
  have : R[(i + 1) % R.length]'hjl = R[i]'hi := by rw [← hz1, hzx, hRi]
  have hp := List.pairwise_iff_getElem.1 d1
  rcases Nat.lt_or_gt_of_ne hj with h | h
  · exact hp _ _ hjl hi h this
  · exact hp _ _ hi hjl h this.symm

/-- An empty group of class `sc < 48` is on its active ring. -/
theorem empty_onRing {X : MallocngState} (hsi : StateInv X) {y : GroupDesc} (hy : y ∈ X.groups)
    (h48 : y.sc < 48) (he : GroupEmpty y) (hsc : y.sc < X.activeRings.length) :
    y.groupId ∈ X.activeRings[y.sc]'hsc := by
  refine Classical.byContradiction fun hoff => ?_
  have hz := (si_off hsi y hy (Or.inr fun _ => hoff)).2.2 h48
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, c17, _, _, _, _, _, _, c24⟩ := si_wf hsi y hy
  have h0 : 0 < y.slots.length := by rw [c17]; omega
  obtain ⟨h, hs⟩ := he (y.slots[0]'h0) (List.getElem_mem _)
  have := c24 0 h0
  simp only [hs, hz.1, hz.2] at this
  simp at this

section
variable {st : MallocngState} {gPos idx : Nat} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

/-- The kept group is on its ring. -/
theorem VD.onRingK (V : VD st gPos idx g h3 req off) (h48 : g.sc < 48) (hnx : g.nextMeta = g.metaAddr)
    (hsc : V.gW.sc < (withUserSlot st gPos idx req off).activeRings.length) :
    V.gW.groupId ∈ (withUserSlot st gPos idx req off).activeRings[V.gW.sc]'hsc := by
  refine Classical.byContradiction fun hoff => ?_
  have hz := si_off V.hsi _ V.wmem (Or.inr fun _ => hoff)
  have h0 := (si_wf V.hsi _ V.wmem).2.1
  exact h0 (by rw [← hz.2.1]; exact hnx.symm)

/-- The state after `a_or` when `okay_to_free` keeps the emptied group. -/
theorem VD.invK (V : VD st gPos idx g h3 req off) (h48 : g.sc < 48) (hmp : 0 < g.mapPages)
    (hstr : sizeClassStride g.sc ≤ g.stride) (hnx : g.nextMeta = g.metaAddr) :
    StateInv (stF st g (g.freedMask ||| 1#32 <<< idx)) ∧
      MExtraInv (stF st g (g.freedMask ||| 1#32 <<< idx)) ∧
      NoEmptyTrimmed (stF st g (g.freedMask ||| 1#32 <<< idx)) := by
  have VS := V.vs
  have hsi := V.hsi
  have h6 : (withUserSlot st gPos idx req off).activeRings.length = 48 := hsi.2.2.2.2.2.1
  have hr' : (V.gW.sc ≥ 48 ∨ ∀ (hsc : V.gW.sc < (withUserSlot st gPos idx req off).activeRings.length),
      V.gW.groupId ∉ (withUserSlot st gPos idx req off).activeRings[V.gW.sc]'hsc) → V.gW.sc < 48 → False := by
    intro hoff _
    have hz := si_off hsi _ V.wmem hoff
    have h0 := (si_wf hsi _ V.wmem).2.1
    exact h0 (by rw [← hz.2.1]; exact hnx.symm)
  have U := uhF' VS (fun _ => hstr) hr' h3
  rw [V.wNext] at U
  have h1 := si_lower U.si (V.aids _ _)
  -- the only empty group of the class
  have alone : ∀ y ∈ (withUserSlot st gPos idx req off).groups, GroupEmpty y → y.sc = g.sc →
      y.groupId = g.groupId := by
    intro y hy hey hys
    have hsc : V.gW.sc < (withUserSlot st gPos idx req off).activeRings.length := by
      show g.sc < _; omega
    have hyr := empty_onRing hsi hy (by omega) hey (by omega)
    have hyr' : y.groupId ∈ (withUserSlot st gPos idx req off).activeRings[V.gW.sc]'hsc := by
      have e : y.sc = V.gW.sc := hys
      simp only [e] at hyr; exact hyr
    exact ring_alone hsi hsc V.wmem (V.onRingK h48 hnx hsc) hnx hy hyr'
  obtain ⟨m1, m2, m3⟩ := V.hmx
  have hmx : MExtraInv (sU (withUserSlot st gPos idx req off) V.gW idx (.free (some h3))
      (V.gW.freedMask ||| 1#32 <<< idx) (st.nextAllocId + 1)) := by
    refine ⟨fun y hy he => ?_, fun y1 hy1 y2 hy2 he1 he2 hsc => ?_, fun y hy => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := mem_sU hy
      have Sx := U.same hx
      rw [Sx.sc, Sx.mp]
      by_cases e : x.groupId = V.gW.groupId
      · rw [V.idW hx e]; exact ⟨h48, hmp⟩
      · rw [uG_ne e] at he; exact m1 x hx he
    · obtain ⟨x1, hx1, rfl⟩ := mem_sU hy1
      obtain ⟨x2, hx2, rfl⟩ := mem_sU hy2
      have S1 := U.same hx1
      have S2 := U.same hx2
      rw [S1.gid, S2.gid]
      rw [S1.sc, S2.sc] at hsc
      by_cases e1 : x1.groupId = V.gW.groupId
      · by_cases e2 : x2.groupId = V.gW.groupId
        · rw [e1, e2]
        · rw [uG_ne e2] at he2
          exact absurd (alone x2 hx2 he2 (by rw [← hsc, V.idW hx1 e1]; rfl)) e2
      · by_cases e2 : x2.groupId = V.gW.groupId
        · rw [uG_ne e1] at he1
          exact absurd (alone x1 hx1 he1 (by rw [hsc, V.idW hx2 e2]; rfl)) e1
        · rw [uG_ne e1] at he1; rw [uG_ne e2] at he2
          exact m2 x1 hx1 x2 hx2 he1 he2 hsc
    · obtain ⟨x, hx, rfl⟩ := mem_sU hy
      have Sx := U.same hx
      rw [Sx.sc, Sx.mp]; exact m3 x hx
  have hnet : NoEmptyTrimmed (sU (withUserSlot st gPos idx req off) V.gW idx (.free (some h3))
      (V.gW.freedMask ||| 1#32 <<< idx) (st.nextAllocId + 1)) := by
    intro y hy ht he
    obtain ⟨x, hx, rfl⟩ := mem_sU hy
    have Sx := U.same hx
    obtain ⟨t1, t2, t3, t4⟩ := ht
    rw [Sx.sc] at t1 t4
    rw [Sx.li] at t2
    rw [Sx.mp] at t3 t4
    by_cases e : x.groupId = V.gW.groupId
    · rw [V.idW hx e] at t2 t3 t4
      have hs : g.stride = g.mapPages * 4096 - 16 := by
        show groupStride g.sc g.lastIdx g.mapPages = _
        unfold groupStride
        have t2' : g.lastIdx = 0 := t2
        simp [h48, t2', hmp]
      have : g.mapPages * 4096 - 16 < sizeClassStride g.sc := t4
      omega
    · rw [uG_ne e] at he
      exact V.hnet x hx ⟨t1, t2, t3, t4⟩ he
  rw [V.stF_eq]
  exact ⟨h1, hmx, hnet⟩

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_K2
/-!
# q812 `nontrivial_free` (Brief S): the kept group, `0x100b36c`–`0x100b404`

`kHead`: from the entry with `self + mask = all` through the `okay_to_free` prefix (`freeable`,
`sc < 48`, `maplen`, the stride test of a one-slot group) to `0x100b404` (the `g->next != g` test),
on the kept path (`sc < 48`, `maplen ≠ 0`, the class stride fits). `VD.ahmK`: a kept group heads its
ring.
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

theorem zF8_toNat {g : GroupDesc} (hli : g.lastIdx < 32) (hsc : g.sc < 64) (hfr : g.freeable = true) :
    ((Q812C.zF g).extractLsb' 0 8).toNat = g.lastIdx + 32 + g.sc % 4 * 64 := by
  have hp := Q812C.toNat_pack g.lastIdx g.sc (g.mapPages % 2 ^ 52) (by omega)
  rw [← pack_mod] at hp
  have e : Q812C.zF g = packMetaFlags g.lastIdx true g.sc g.mapPages := by
    unfold Q812C.zF; rw [hfr]
  rw [e, BitVec.extractLsb'_toNat, hp]
  omega

theorem zF_page {g : GroupDesc} (hli : g.lastIdx < 32) (hsc : g.sc < 64) (hfr : g.freeable = true)
    (hmp : g.mapPages ≤ 264) :
    (Q812C.zF g &&& 0xfffffffffffff000#64).toNat = g.mapPages * 4096 := by
  have hp := Q812C.toNat_pack g.lastIdx g.sc (g.mapPages % 2 ^ 52) (by omega)
  rw [← pack_mod] at hp
  have e : Q812C.zF g = packMetaFlags g.lastIdx true g.sc g.mapPages := by
    unfold Q812C.zF; rw [hfr]
  rw [Q812C.toNat_page, e, hp]
  omega

theorem b5_of {y : BitVec 8} {li sc : Nat} (hli : li < 32) (hy : y.toNat = li + 32 + sc % 4 * 64) :
    (BitVec.setWidth 64 y).getLsbD 5 = true := by
  rw [BitVec.getLsbD_setWidth]
  simp only [BitVec.getLsbD, hy, Nat.testBit, Nat.shiftRight_eq_div_pow]
  have : (li + 32 + sc % 4 * 64) / 2 ^ 5 % 2 = 1 := by omega
  simp [Nat.one_and_eq_mod_two, this]

theorem x_tbzF5 (u : State) (r : BitVec 5) (off : BitVec 64) (hr : (r == 31#5) = false)
    (h : (u.regs.read r).getLsbD 5 = true) :
    execInstPure (.tbz .W32 false (.gpr r) 5 off) u = { u with pc := u.pc + 4#64 } := by
  have h' : ((u.regs.read r).getLsbD 5 == false) = false := by rw [h]; rfl
  simp only [execInstPure, CpuState.readReg64, hr, Bool.false_eq_true, if_false, h']
  rfl

theorem c_ls32 (x y : BitVec 64) (hx : x.toNat < 2^31) (hy : y.toNat < 2^31) :
    ConditionHolds .LS (fsub32 x y) = decide (x.toNat ≤ y.toNat) := by
  have := Q812C.c_hi32 x y hx hy
  simp only [ConditionHolds] at this ⊢
  rw [this]; by_cases h : x.toNat ≤ y.toNat <;> simp [h] <;> omega

section
variable {st : MallocngState} {gPos idx : Nat} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

/-- A kept group (alone on its ring) heads it. -/
theorem VD.ahmK (V : VD st gPos idx g h3 req off) (h48 : g.sc < 48) (hnx : g.nextMeta = g.metaAddr) :
    activeHeadMeta st g.sc = g.metaAddr := by
  have hsi := V.hsi
  obtain ⟨hsc, hR⟩ := eR_eq hsi (g := V.gW) h48
  have hon := V.onRingK h48 hnx hsc
  obtain ⟨_, d2, _, _⟩ := si_ring hsi V.gW.sc hsc
  rw [ahm_eq, V.ringW]
  have hR' : (withUserSlot st gPos idx req off).activeRings[V.gW.sc]'hsc =
      eR (withUserSlot st gPos idx req off) g := hR
  rw [hR'] at hon d2
  cases hh : eR (withUserSlot st gPos idx req off) g with
  | nil => rw [hh] at hon; simp at hon
  | cons a l =>
    have ha : a ∈ eR (withUserSlot st gPos idx req off) g := by rw [hh]; simp
    obtain ⟨y, hy, hya, -⟩ := d2 a ha
    have hyr : y.groupId ∈ (withUserSlot st gPos idx req off).activeRings[V.gW.sc]'hsc := by
      rw [hR', hya]; exact ha
    have hon' : V.gW.groupId ∈ (withUserSlot st gPos idx req off).activeRings[V.gW.sc]'hsc := by
      rw [hR']; exact hon
    have e := ring_alone hsi hsc V.wmem hon' hnx hy hyr
    simp only [List.head?_cons, Option.map_some, Option.getD_some]
    rw [← hya, e, ← V.fmetaW, fmeta_mem (si_ids hsi) V.wmem]
    rfl

end

theorem x_subi16 (u : State) (d n : BitVec 5) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .SUB (.gpr d) (.gpr n) 0x010#12 false) u =
      { u with regs := u.regs.write d (u.regs.read n - 16#64), pc := u.pc + 4#64 } := by
  simp [hd, hn, Q812C.awc_m16]

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {k : State → State} {g : GroupDesc}
  {h3 : BitVec 8 × BitVec 16} {req off : Nat}

theorem NC.roN (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool) :
    Q812C.RoData (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) :=
  Q812C.roData_of_loaded (s := { s b with mem := nM (s b) ((s false).sp + 0xffffffffffffffe0#64) })
    (imageLoaded_ofG (c.ld b) (c.frw V b) (fun x hx => ⟨(c.winA V b hx).2.1, (c.winA V b hx).2.2.2⟩))

/-- The kept path from the entry to `0x100b404`. -/
theorem kHead {Q : (Bool → State) → Prop} (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off)
    (hfull : 1#32 <<< p.idx + (g.availMask ||| g.freedMask) = (2#32 <<< g.lastIdx) - 1#32)
    (h48 : g.sc < 48) (hmp : 0 < g.mapPages) (hstr : sizeClassStride g.sc ≤ g.stride)
    (hnx : g.nextMeta = g.metaAddr)
    (H : ∀ T : Bool → State, (∀ b, ∃ v : BitVec 5 → BitVec 64,
      SV (s b) (T b) 0x100b404#64 ((s false).sp + 0xffffffffffffffe0#64)
        (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) v none (s b).os ∧
      v 0#5 = BitVec.ofNat 64 g.sc ∧ v 1#5 = BitVec.setWidth 64 (1#32 <<< p.idx) ∧
      v 3#5 = BitVec.setWidth 64 (g.freedMask ||| g.availMask) ∧ v 4#5 = g.metaAddr ∧
      v 6#5 = BitVec.setWidth 64 (BitVec.ofNat 32 g.lastIdx) ∧ v 8#5 = BitVec.ofNat 64 g.sc ∧
      v 19#5 = g.metaAddr ∧
      ∀ j : BitVec 5, 20 ≤ j.toNat → j ≠ 29#5 → v j = (s b).regs.read j) → TR k s T Q) :
    TR k s s Q := by
  have hlt := c.hlt (c.win V).1
  obtain ⟨_, _, _, _, _, hli, _, hfr, hsc9, _, _, _, _, _, _, _, hlen, _⟩ := V.vs.wf
  have hli' : g.lastIdx < 32 := hli
  have hfr' : g.freeable = true := hfr
  have hmp' : g.mapPages ≤ 264 := V.hmx.2.2 V.gW V.wmem h48
  have h8v := zF8_toNat hli' (by omega) hfr'
  have hpg := zF_page hli' (by omega) hfr' hmp'
  refine c.entry V (fun T hT => ?_)
  obtain ⟨u, hU⟩ := Q812CF4.bchoose hT
  have hfull' : (1#32 <<< p.idx) + (g.freedMask ||| g.availMask) = (2#32 <<< g.lastIdx) - 1#32 := by
    rw [BitVec.or_comm]; exact hfull
  have u19 : ∀ b, u b 19#5 = g.metaAddr := fun b => (hU b).2.2.2.2.2.1
  have u0 : ∀ b, u b 0#5 = BitVec.ofNat 64 g.sc := fun b => (hU b).2.1
  refine Q812CF4.sBc (fun b => (hU b).1) hlt 0xa36c .EQ 0x1c#64 0x100b388#64 rfl
    (by rw [c_eqF, decide_eq_true hfull']; rfl) (fun T1 hT1 => ?_)
  -- ldrb w2, [x19, #32]
  have hF := fun b => Q812C.u64_low (c.meta V b).1
  refine Q812CF4.sLd hT1 hlt 0xa388 .W32 .B8 2#5 (.Offset (.gpr 19#5) 0x20#64) (g.metaAddr + 32#64)
    (fun _ => BitVec.setWidth 64 ((Q812C.zF g).extractLsb' 0 8)) rfl
    (fun b => by simp [(hT1 b).regs, u19]) (fun b => (hF b).2.2.2)
    (fun b => by simp [(hF b).2.2.1]) (fun T2 hT2 => ?_)
  -- tbz w2, #5
  refine stJ_q837l hT2 hlt 0xa38c (.tbz .W32 false (.gpr 2#5) 5 0xffffffffffffffe4#64) 0x100b390#64 rfl
    (fun b => by
      rw [x_tbzF5 _ 2#5 _ rfl (by rw [(hT2 b).regs]; simp only [upd, if_pos rfl]; exact b5_of hli' h8v),
        (hT2 b).pc]; rfl) (fun T3 hT3 => ?_)
  -- cmp w0, #47
  refine Q812L2.stF hT3 hlt 0xa390 (.addSubImm .W32 .SUBS .xzr (.gpr 0#5) 0x02f#12 false) 0x100b394#64
    (fun _ => fsub32 (BitVec.ofNat 64 g.sc) 47#64) rfl
    (fun b => by simp [(hT3 b).regs, (hT3 b).pc, fsub32, u0 b]) (fun T4 hT4 => ?_)
  -- ldr x4, [x19, #8]
  have hN := fun b => Q812C.u64_read (c.lkN V b V.wmem).2.1
  refine Q812CF4.sLd hT4 hlt 0xa394 .W64 .X64 4#5 (.Offset (.gpr 19#5) 8#64) (g.metaAddr + 8#64)
    (fun _ => g.metaAddr) rfl (fun b => by simp [(hT4 b).regs, u19]) (fun b => (hN b).2)
    (fun b => by have := (hN b).1; rw [show V.gW.nextMeta = g.metaAddr from hnx] at this; simp; exact this)
    (fun T5 hT5 => ?_)
  -- b.gt
  refine Q812CF4.sBc hT5 hlt 0xa398 .GT 0x430#64 0x100b39c#64 rfl
    (by rw [Q812C.c_gt32 _ _ (by simp; omega) (by decide),
      decide_eq_false (show ¬ (47#64 : BitVec 64).toNat < (BitVec.ofNat 64 g.sc).toNat by simp; omega)]; rfl)
    (fun T6 hT6 => ?_)
  -- ldr x5, [x19, #32]
  have hF64 := fun b => Q812C.u64_read (c.meta V b).1
  refine Q812CF4.sLd hT6 hlt 0xa39c .W64 .X64 5#5 (.Offset (.gpr 19#5) 0x20#64) (g.metaAddr + 32#64)
    (fun _ => Q812C.zF g) rfl (fun b => by simp [(hT6 b).regs, u19]) (fun b => (hF64 b).2)
    (fun b => by simp [(hF64 b).1]) (fun T7 hT7 => ?_)
  -- tst x2, #0x1f
  refine Q812L2.stF hT7 hlt 0xa3a0 (.logicalImm .W64 .ANDS .xzr (.gpr 2#5) 0x1f#64) 0x100b3a4#64
    (fun _ => flog (BitVec.setWidth 64 ((Q812C.zF g).extractLsb' 0 8) &&& 0x1f#64)) rfl
    (fun b => by simp [(hT7 b).regs, (hT7 b).pc, flog]) (fun T8 hT8 => ?_)
  -- and x2, x5, #~0xfff
  refine stR_q837l hT8 hlt 0xa3a4 (.logicalImm .W64 .AND (.gpr 2#5) (.gpr 5#5) 0xfffffffffffff000#64)
    0x100b3a8#64 2#5 (fun _ => Q812C.zF g &&& 0xfffffffffffff000#64) rfl
    (fun b => by simp [(hT8 b).regs, (hT8 b).pc]) (fun T9 hT9 => ?_)
  have hlow : (BitVec.setWidth 64 ((Q812C.zF g).extractLsb' 0 8) &&& 0x1f#64).toNat = g.lastIdx := by
    rw [BitVec.toNat_and]; simp only [BitVec.toNat_setWidth, h8v]
    rw [show (0x1f#64 : BitVec 64).toNat = 2 ^ 5 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  have hpg0 : Q812C.zF g &&& 0xfffffffffffff000#64 ≠ 0#64 := by
    intro h0; rw [h0] at hpg; simp at hpg; omega
  -- the registers kept so far
  have kr : ∀ b (j : BitVec 5), j ≠ 2#5 → j ≠ 4#5 → j ≠ 5#5 → j ≠ 7#5 → j ≠ 8#5 →
      ∀ w : BitVec 5 → BitVec 64, (∀ i, i ≠ 2#5 → i ≠ 4#5 → i ≠ 5#5 → i ≠ 7#5 → i ≠ 8#5 → w i = u b i) →
      w j = u b j := fun b j a1 a2 a3 a4 a5 w hw => hw j a1 a2 a3 a4 a5
  have fin : ∀ b (w : BitVec 5 → BitVec 64),
      (∀ i, i ≠ 2#5 → i ≠ 4#5 → i ≠ 5#5 → i ≠ 7#5 → i ≠ 8#5 → w i = u b i) →
      w 4#5 = g.metaAddr → w 8#5 = BitVec.ofNat 64 g.sc →
      w 0#5 = BitVec.ofNat 64 g.sc ∧ w 1#5 = BitVec.setWidth 64 (1#32 <<< p.idx) ∧
      w 3#5 = BitVec.setWidth 64 (g.freedMask ||| g.availMask) ∧ w 4#5 = g.metaAddr ∧
      w 6#5 = BitVec.setWidth 64 (BitVec.ofNat 32 g.lastIdx) ∧ w 8#5 = BitVec.ofNat 64 g.sc ∧
      w 19#5 = g.metaAddr ∧ ∀ j : BitVec 5, 20 ≤ j.toNat → j ≠ 29#5 → w j = (s b).regs.read j := by
    intro b w hw h4 h8
    refine ⟨(hw _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hU b).2.1,
      (hw _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hU b).2.2.1,
      (hw _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hU b).2.2.2.1, h4,
      (hw _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hU b).2.2.2.2.1, h8,
      (hw _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hU b).2.2.2.2.2.1,
      fun j h20 h29 => ?_⟩
    rw [hw j (by rintro rfl; simp at h20) (by rintro rfl; simp at h20) (by rintro rfl; simp at h20)
      (by rintro rfl; simp at h20) (by rintro rfl; simp at h20)]
    exact (hU b).2.2.2.2.2.2.2 j h20 h29
  by_cases hl0 : g.lastIdx = 0
  · -- b.ne not taken
    refine Q812CF4.sBc hT9 hlt 0xa3a8 .NE 0x54#64 0x100b3ac#64 rfl
      (by
        rw [Q812C.c_ne_log, decide_eq_false (by
          intro h; apply h; apply BitVec.eq_of_toNat_eq; rw [hlow, hl0]; rfl)]; rfl)
      (fun T10 hT10 => ?_)
    refine stR_q837l hT10 hlt 0xa3ac (.bitfield .W64 .SBFM (.gpr 8#5) (.gpr 0#5) 0 31) 0x100b3b0#64 8#5
      (fun _ => BitVec.ofNat 64 g.sc) rfl
      (fun b => by
        rw [x_sxtw _ 8#5 0#5 rfl rfl, (hT10 b).regs, (hT10 b).pc]
        simp only [upd]; simp only [show (0#5 : BitVec 5) ≠ 2#5 by decide, show (0#5 : BitVec 5) ≠ 4#5 by decide,
          show (0#5 : BitVec 5) ≠ 5#5 by decide, if_false, u0 b]
        rw [sxtw_small _ (by omega)]; rfl) (fun T11 hT11 => ?_)
    refine stJ_q837l hT11 hlt 0xa3b0 (.cbz .W64 false (.gpr 2#5) 0x28#64) 0x100b3b4#64 rfl
      (fun b => by
        rw [x_cbz64F _ 2#5 _ rfl (by rw [(hT11 b).regs]; simpa [upd] using hpg0), (hT11 b).pc]; rfl)
      (fun T12 hT12 => ?_)
    refine stJ_q837l hT12 hlt 0xa3b4 .nop 0x100b3b8#64 rfl (fun b => by rw [x_nop, (hT12 b).pc]; rfl)
      (fun T13 hT13 => ?_)
    refine stR_q837l hT13 hlt 0xa3b8 (.adr false (.gpr 7#5) 0xffffffffffff5120#64) 0x100b3bc#64 7#5
      (fun _ => 0x10004d8#64) rfl (fun b => by rw [x_adr _ _ _ rfl, (hT13 b).pc]; rfl)
      (fun T14 hT14 => ?_)
    refine stR_q837l hT14 hlt 0xa3bc (.logicalImm .W64 .AND (.gpr 2#5) (.gpr 5#5) 0xfffffffffffff000#64)
      0x100b3c0#64 2#5 (fun _ => Q812C.zF g &&& 0xfffffffffffff000#64) rfl
      (fun b => by simp [(hT14 b).regs, (hT14 b).pc]) (fun T15 hT15 => ?_)
    refine stR_q837l hT15 hlt 0xa3c0 (.bitfield .W64 .SBFM (.gpr 8#5) (.gpr 0#5) 0 31) 0x100b3c4#64 8#5
      (fun _ => BitVec.ofNat 64 g.sc) rfl
      (fun b => by
        rw [x_sxtw _ 8#5 0#5 rfl rfl, (hT15 b).regs, (hT15 b).pc]
        simp only [upd]; simp only [show (0#5 : BitVec 5) ≠ 2#5 by decide, show (0#5 : BitVec 5) ≠ 4#5 by decide,
          show (0#5 : BitVec 5) ≠ 5#5 by decide, show (0#5 : BitVec 5) ≠ 8#5 by decide,
          show (0#5 : BitVec 5) ≠ 7#5 by decide, if_false, u0 b]
        rw [sxtw_small _ (by omega)]; rfl) (fun T16 hT16 => ?_)
    refine stR_q837l hT16 hlt 0xa3c4 (.addSubImm .W64 .SUB (.gpr 2#5) (.gpr 2#5) 0x010#12 false) 0x100b3c8#64 2#5
      (fun _ => (Q812C.zF g &&& 0xfffffffffffff000#64) - 16#64) rfl
      (fun b => by rw [x_subi16 _ _ _ rfl rfl, (hT16 b).regs, (hT16 b).pc]; simp [upd]) (fun T17 hT17 => ?_)
    have hro := fun b => Q812C.table_read (c.roN V b) h48
    refine Q812CF4.sLd hT17 hlt 0xa3c8 .W32 .H16 5#5 (.RegOffset (.gpr 7#5) (.gpr 0#5) .SXTW 1)
      (0x10004d8#64 + BitVec.ofNat 64 (2 * g.sc))
      (fun _ => BitVec.setWidth 64 (BitVec.ofNat 16 (sizeClassUnits g.sc))) rfl
      (fun b => by
        simp [(hT17 b).regs, u0 b]; rw [Q812C.se32 _ (by omega)]; apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega) (fun b => (hro b).2)
      (fun b => by simp [(hro b).1]) (fun T18 hT18 => ?_)
    have hu := (Q812C.units_le _ h48).2
    refine stR_q837l hT18 hlt 0xa3cc (.bitfield .W64 .UBFM (.gpr 5#5) (.gpr 5#5) 60 15) 0x100b3d0#64 5#5
      (fun _ => BitVec.ofNat 64 (sizeClassUnits g.sc * 16)) rfl
      (fun b => by
        simp (config := {decide := true}) [(hT18 b).regs, (hT18 b).pc]; congr 1
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_shiftLeft, BitVec.toNat_and, Nat.shiftLeft_eq]
        rw [show (65535 : Nat) = 2^16 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
        omega) (fun T19 hT19 => ?_)
    refine Q812L2.stF hT19 hlt 0xa3d0 (.addSubShift .W64 .SUBS .xzr (.gpr 2#5) (.gpr 5#5) .LSL 0) 0x100b3d4#64
      (fun _ => fsub64 ((Q812C.zF g &&& 0xfffffffffffff000#64) - 16#64)
        (BitVec.ofNat 64 (sizeClassUnits g.sc * 16))) rfl
      (fun b => by simp [(hT19 b).regs, (hT19 b).pc, fsub64]) (fun T20 hT20 => ?_)
    have hst : g.stride = g.mapPages * 4096 - 16 := by
      show groupStride g.sc g.lastIdx g.mapPages = _
      unfold groupStride; simp [h48, hl0, hmp]
    refine Q812CF4.sBc hT20 hlt 0xa3d4 .CS 0x30#64 0x100b404#64 rfl
      (by
        rw [Q812C.c_cs64, decide_eq_true]; · rfl
        have e1 : ((Q812C.zF g &&& 0xfffffffffffff000#64) - 16#64).toNat = g.mapPages * 4096 - 16 := by
          rw [BitVec.toNat_sub_of_le (by simp only [BitVec.le_def]; rw [hpg]; simp; omega), hpg]; rfl
        rw [e1]; simp only [BitVec.toNat_ofNat]
        have : sizeClassStride g.sc = sizeClassUnits g.sc * 16 := rfl
        omega)
      (fun T21 hT21 => H T21 (fun b => ⟨_, (hT21 b).weak, fin b _ (fun i a1 a2 a3 a4 a5 => by
        simp [upd, a1, a2, a3, a4, a5]) (by simp [upd]) (by simp [upd])⟩))
  · -- b.ne taken
    refine Q812CF4.sBc hT9 hlt 0xa3a8 .NE 0x54#64 0x100b3fc#64 rfl
      (by
        rw [Q812C.c_ne_log, decide_eq_true (by
          intro h; apply hl0; rw [← hlow, h]; rfl)]; rfl)
      (fun T10 hT10 => ?_)
    refine stR_q837l hT10 hlt 0xa3fc (.bitfield .W64 .SBFM (.gpr 8#5) (.gpr 0#5) 0 31) 0x100b400#64 8#5
      (fun _ => BitVec.ofNat 64 g.sc) rfl
      (fun b => by
        rw [x_sxtw _ 8#5 0#5 rfl rfl, (hT10 b).regs, (hT10 b).pc]
        simp only [upd]; simp only [show (0#5 : BitVec 5) ≠ 2#5 by decide, show (0#5 : BitVec 5) ≠ 4#5 by decide,
          show (0#5 : BitVec 5) ≠ 5#5 by decide, if_false, u0 b]
        rw [sxtw_small _ (by omega)]; rfl) (fun T11 hT11 => ?_)
    refine stJ_q837l hT11 hlt 0xa400 (.cbz .W64 false (.gpr 2#5) 0xffffffffffffffd8#64) 0x100b404#64 rfl
      (fun b => by
        rw [x_cbz64F _ 2#5 _ rfl (by rw [(hT11 b).regs]; simpa [upd] using hpg0), (hT11 b).pc]; rfl)
      (fun T12 hT12 => H T12 (fun b => ⟨_, (hT12 b).weak, fin b _ (fun i a1 a2 a3 a4 a5 => by
        simp [upd, a1, a2, a3, a4, a5]) (by simp [upd]) (by simp [upd])⟩))

end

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

theorem k_awc32_res (x y : BitVec 32) : (AddWithCarry32 x (~~~y) true).1 = x - y := by
  simp only [AddWithCarry32, if_true]
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt; have hy := y.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat,
    BitVec.truncate_eq_setWidth, BitVec.toNat_sub]
  omega

theorem k_add32 (u : State) (d n : BitVec 5) (imm : BitVec 12) (x : BitVec 32)
    (hx : u.regs.read n = BitVec.setWidth 64 x) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W32 .ADD (.gpr d) (.gpr n) imm false) u =
      { u with regs := u.regs.write d (BitVec.setWidth 64 (x + BitVec.setWidth 32 imm)), pc := u.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg64,
    CpuState.writeReg, CpuState.advancePC, hd, hn, hx, Q812C.awc32_add]

theorem k_sub32 (u : State) (d n : BitVec 5) (imm : BitVec 12) (x : BitVec 32)
    (hx : u.regs.read n = BitVec.setWidth 64 x) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W32 .SUB (.gpr d) (.gpr n) imm false) u =
      { u with regs := u.regs.write d (BitVec.setWidth 64 (x - BitVec.setWidth 32 imm)), pc := u.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg64,
    CpuState.writeReg, CpuState.advancePC, hd, hn, hx, k_awc32_res]

theorem k_add32n (u : State) (d n : BitVec 5) (imm : BitVec 12) (a c : Nat)
    (hx : u.regs.read n = BitVec.ofNat 64 a) (ha : a + c < 2 ^ 32) (hc : imm.toNat = c)
    (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W32 .ADD (.gpr d) (.gpr n) imm false) u =
      { u with regs := u.regs.write d (BitVec.ofNat 64 (a + c)), pc := u.pc + 4#64 } := by
  have e : BitVec.ofNat 64 a = BitVec.setWidth 64 (BitVec.ofNat 32 a) := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  rw [k_add32 u d n imm (BitVec.ofNat 32 a) (by rw [hx, e]) hd hn]
  have e2 : BitVec.setWidth 64 (BitVec.ofNat 32 a + BitVec.setWidth 32 imm) = BitVec.ofNat 64 (a + c) := by
    apply BitVec.eq_of_toNat_eq; simp [hc]; omega
  rw [e2]

theorem k_sub32n (u : State) (d n : BitVec 5) (imm : BitVec 12) (a c : Nat)
    (hx : u.regs.read n = BitVec.ofNat 64 a) (ha : c ≤ a) (ha2 : a < 2 ^ 32) (hc : imm.toNat = c)
    (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W32 .SUB (.gpr d) (.gpr n) imm false) u =
      { u with regs := u.regs.write d (BitVec.ofNat 64 (a - c)), pc := u.pc + 4#64 } := by
  have e : BitVec.ofNat 64 a = BitVec.setWidth 64 (BitVec.ofNat 32 a) := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  rw [k_sub32 u d n imm (BitVec.ofNat 32 a) (by rw [hx, e]) hd hn]
  have hi := imm.isLt
  have e2 : BitVec.setWidth 64 (BitVec.ofNat 32 a - BitVec.setWidth 32 imm) = BitVec.ofNat 64 (a - c) := by
    apply BitVec.eq_of_toNat_eq; simp [hc, BitVec.toNat_sub]; omega
  rw [e2]

theorem k_sbfiz3 (u : State) (d n : BitVec 5) (a : Nat) (hx : u.regs.read n = BitVec.ofNat 64 a)
    (ha : a < 2 ^ 28) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) :
    execInstPure (.bitfield .W64 .SBFM (.gpr d) (.gpr n) 61 31) u =
      { u with regs := u.regs.write d (BitVec.ofNat 64 (8 * a)), pc := u.pc + 4#64 } := by
  simp (config := {decide := true}) [execInstPure, evalBitfield, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg64, CpuState.writeReg, CpuState.advancePC, hd, hn, hx]
  have hb : (BitVec.ofNat 64 a)[31] = false := by
    have : (BitVec.ofNat 64 a).toNat < 2^31 := by simp; omega
    rw [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD]; exact Nat.testBit_lt_two_pow this
  simp only [hb, Bool.false_eq_true, if_false, BitVec.zero_and, BitVec.or_zero]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, BitVec.toNat_and, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (show a < 2^64 by omega), show (4294967295:Nat) = 2^32-1 by rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (show a < 2^32 by omega)]
  omega

theorem k_x_b (u : State) (off : BitVec 64) : execInstPure (.b off) u = { u with pc := u.pc + off } := by
  simp [execInstPure, CpuState.setPC]

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem ctx_bnc {m : Memory} {st : MallocngState} (h : CtxRep m st) (i : Nat) (hi : i < 32) :
    BytesAt m (mallocCtxAddr + BitVec.ofNat 64 (0x370 + i)) [st.bounces.getD i 0#8] := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h15, _⟩ := h
  exact h15 i hi

theorem ctx_use {m : Memory} {st : MallocngState} (h : CtxRep m st) (sc : Nat) (hsc : sc < 48) :
    U64At m (mallocCtxAddr + BitVec.ofNat 64 (0x1d0 + 8 * sc)) (st.usageByClass.getD sc 0#64) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h13, _⟩ := h
  exact h13 sc hsc

theorem c_le_zero : ConditionHolds .LE (PState.ofBits4 0#4) = false := by decide

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {k : State → State} {g : GroupDesc}
  {h3 : BitVec 8 × BitVec 16} {req off : Nat}

/-- A context byte read through the prologue's frame. -/
theorem NC.ctx8 (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off) (b : Bool) {j : Nat}
    (hj : j + 1 ≤ 0x3a0) {x : BitVec 8} (h : BytesAt (s b).mem (mallocCtxAddr + BitVec.ofNat 64 j) [x]) :
    BytesAt (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) (mallocCtxAddr + BitVec.ofNat 64 j) [x] :=
  bytesAt_wr (c.frw V b) (fun i hi => by
    rw [add_ofNat_add_q837l]; exact c.ctxW V b _ (by simp at hi; omega)) h

/-- `0x100b404` to `a_or` on the kept path. -/
theorem kTail (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off)
    (h48 : g.sc < 48) (h7 : 7 ≤ g.sc) (h38 : g.sc ≤ 38) (hmp : 0 < g.mapPages)
    (hstr : sizeClassStride g.sc ≤ g.stride) (hnx : g.nextMeta = g.metaAddr)
    (hbn : 99 < (p.st.bounces.getD (g.sc - 7) 0#8).toNat)
    (hus : ¬ (9 * (g.lastIdx + 1) ≤ (p.st.usageByClass.getD g.sc 0#64).toNat ∧ g.lastIdx + 1 < 20))
    {T : Bool → State} {v : Bool → BitVec 5 → BitVec 64}
    (hT : ∀ b, SV (s b) (T b) 0x100b404#64 ((s false).sp + 0xffffffffffffffe0#64)
      (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) (v b) none (s b).os)
    (v0 : ∀ b, v b 0#5 = BitVec.ofNat 64 g.sc) (v1 : ∀ b, v b 1#5 = BitVec.setWidth 64 (1#32 <<< p.idx))
    (v3 : ∀ b, v b 3#5 = BitVec.setWidth 64 (g.freedMask ||| g.availMask)) (v4 : ∀ b, v b 4#5 = g.metaAddr)
    (v6 : ∀ b, v b 6#5 = BitVec.setWidth 64 (BitVec.ofNat 32 g.lastIdx))
    (v8 : ∀ b, v b 8#5 = BitVec.ofNat 64 g.sc) (v19 : ∀ b, v b 19#5 = g.metaAddr)
    (vh : ∀ b (j : BitVec 5), 20 ≤ j.toNat → j ≠ 29#5 → v b j = (s b).regs.read j) :
    TR k s T (QN env p s) := by
  have hlt := c.hlt (c.win V).1
  obtain ⟨_, _, _, _, _, hli, _⟩ := V.vs.wf
  have hli' : g.lastIdx < 32 := hli
  have hinv := V.invK h48 hmp hstr hnx
  -- cmp x19, x4; b.eq
  refine Q812L2.stF hT hlt 0xa404 (.addSubShift .W64 .SUBS .xzr (.gpr 19#5) (.gpr 4#5) .LSL 0) 0x100b408#64
    (fun _ => fsub64 g.metaAddr g.metaAddr) rfl
    (fun b => by simp [(hT b).regs, (hT b).pc, fsub64, v19 b, v4 b]) (fun T1 hT1 => ?_)
  refine Q812CF4.sBc hT1 hlt 0xa408 .EQ 0x1c#64 0x100b424#64 rfl
    (by rw [Q812C.c_eq64, decide_eq_true rfl]; rfl) (fun T2 hT2 => ?_)
  -- sub w0, w0, #7
  refine stR_q837l hT2 hlt 0xa424 (.addSubImm .W32 .SUB (.gpr 0#5) (.gpr 0#5) 0x007#12 false) 0x100b428#64 0#5
    (fun _ => BitVec.ofNat 64 (g.sc - 7)) rfl
    (fun b => by
      rw [k_sub32n _ 0#5 0#5 _ g.sc 7 (by rw [(hT2 b).regs]; exact v0 b) h7 (by omega) rfl rfl rfl,
        (hT2 b).pc]; rfl) (fun T3 hT3 => ?_)
  -- adrp x20
  refine stR_q837l hT3 hlt 0xa428 (.adr true (.gpr 20#5) 0x6000#64) 0x100b42c#64 20#5
    (fun _ => 0x1011000#64) rfl
    (fun b => by rw [x_adrp _ _ _ rfl, (hT3 b).pc]; rfl) (fun T4 hT4 => ?_)
  -- cmp w0, #31; b.ls
  refine Q812L2.stF hT4 hlt 0xa42c (.addSubImm .W32 .SUBS .xzr (.gpr 0#5) 0x01f#12 false) 0x100b430#64
    (fun _ => fsub32 (BitVec.ofNat 64 (g.sc - 7)) 31#64) rfl
    (fun b => by simp [(hT4 b).regs, (hT4 b).pc, fsub32]) (fun T5 hT5 => ?_)
  refine Q812CF4.sBc hT5 hlt 0xa430 .LS 0x20#64 0x100b450#64 rfl
    (by rw [c_ls32 _ _ (by simp; omega) (by decide),
      decide_eq_true (show (BitVec.ofNat 64 (g.sc - 7)).toNat ≤ (31#64 : BitVec 64).toNat by simp; omega)]; rfl)
    (fun T6 hT6 => ?_)
  -- add x4, x20, #0x218
  refine stR_q837l hT6 hlt 0xa450 (.addSubImm .W64 .ADD (.gpr 4#5) (.gpr 20#5) 0x218#12 false) 0x100b454#64 4#5
    (fun _ => 0x1011218#64) rfl
    (fun b => by
      rw [x_addi_q837l _ _ _ _ rfl rfl, (hT6 b).regs, (hT6 b).pc]; simp [upd]) (fun T7 hT7 => ?_)
  -- add x0, x4, w0, sxtw
  refine stR_q837l hT7 hlt 0xa454 (.addSubExt .W64 .ADD (.gpr 0#5) (.gpr 4#5) (.gpr 0#5) .SXTW 0) 0x100b458#64 0#5
    (fun _ => 0x1011218#64 + BitVec.ofNat 64 (g.sc - 7)) rfl
    (fun b => by
      simp [(hT7 b).regs, (hT7 b).pc, Q812W2.addWC_add]
      rw [Q812C.se32 _ (by omega)]) (fun T8 hT8 => ?_)
  -- ldrb w0, [x0, #0x370]
  have hB := fun b => Q812C.u8_read (c.ctx8 V b (j := 0x370 + (g.sc - 7)) (by omega)
    (ctx_bnc (c.mb b).1.1 (g.sc - 7) (by omega)))
  refine Q812CF4.sLd hT8 hlt 0xa458 .W32 .B8 0#5 (.Offset (.gpr 0#5) 0x370#64)
    (mallocCtxAddr + BitVec.ofNat 64 (0x370 + (g.sc - 7)))
    (fun _ => BitVec.setWidth 64 (p.st.bounces.getD (g.sc - 7) 0#8)) rfl
    (fun b => by
      simp [(hT8 b).regs, mallocCtxAddr]
      apply BitVec.eq_of_toNat_eq; simp; omega)
    (fun b => (hB b).2) (fun b => by simp [(hB b).1]) (fun T9 hT9 => ?_)
  -- cmp w0, #99; b.ls (not taken)
  have hb8 := (p.st.bounces.getD (g.sc - 7) 0#8).isLt
  refine Q812L2.stF hT9 hlt 0xa45c (.addSubImm .W32 .SUBS .xzr (.gpr 0#5) 0x063#12 false) 0x100b460#64
    (fun _ => fsub32 (BitVec.setWidth 64 (p.st.bounces.getD (g.sc - 7) 0#8)) 99#64) rfl
    (fun b => by simp [(hT9 b).regs, (hT9 b).pc, fsub32]) (fun T10 hT10 => ?_)
  refine Q812CF4.sBc hT10 hlt 0xa460 .LS 0xffffffffffffffd4#64 0x100b464#64 rfl
    (by rw [c_ls32 _ _ (by simp; omega) (by decide),
      decide_eq_false (show ¬ (BitVec.setWidth 64 (p.st.bounces.getD (g.sc - 7) 0#8)).toNat ≤
        (99#64 : BitVec 64).toNat by
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; show ¬ _ ≤ 99; omega)]; rfl)
    (fun T11 hT11 => ?_)
  -- add x2, x8, #0x3a
  refine stR_q837l hT11 hlt 0xa464 (.addSubImm .W64 .ADD (.gpr 2#5) (.gpr 8#5) 0x03a#12 false) 0x100b468#64 2#5
    (fun _ => BitVec.ofNat 64 (g.sc + 58)) rfl
    (fun b => by
      rw [x_addi_q837l _ _ _ _ rfl rfl, (hT11 b).regs, (hT11 b).pc]
      simp [upd, v8 b]; congr 1; apply BitVec.eq_of_toNat_eq; simp) (fun T12 hT12 => ?_)
  -- add w6, w6, #1
  have e6 : ∀ b, v b 6#5 = BitVec.ofNat 64 g.lastIdx := fun b => by
    rw [v6 b]; apply BitVec.eq_of_toNat_eq; simp; omega
  refine stR_q837l hT12 hlt 0xa468 (.addSubImm .W32 .ADD (.gpr 6#5) (.gpr 6#5) 0x001#12 false) 0x100b46c#64 6#5
    (fun _ => BitVec.ofNat 64 (g.lastIdx + 1)) rfl
    (fun b => by
      rw [k_add32n _ 6#5 6#5 _ g.lastIdx 1 (by rw [(hT12 b).regs]; simp [upd]; exact e6 b) (by omega) rfl
        rfl rfl, (hT12 b).pc]; rfl) (fun T13 hT13 => ?_)
  -- sbfiz x0, x6, #3, #32
  refine stR_q837l hT13 hlt 0xa46c (.bitfield .W64 .SBFM (.gpr 0#5) (.gpr 6#5) 61 31) 0x100b470#64 0#5
    (fun _ => BitVec.ofNat 64 (8 * (g.lastIdx + 1))) rfl
    (fun b => by
      rw [k_sbfiz3 _ 0#5 6#5 (g.lastIdx + 1) (by rw [(hT13 b).regs]; simp [upd]) (by omega) rfl rfl,
        (hT13 b).pc]; rfl) (fun T14 hT14 => ?_)
  -- ldr x2, [x4, x2, lsl #3]  (usage)
  have hU := fun b => Q812C.u64_read (c.ctx64 V b (j := 0x1d0 + 8 * g.sc) (by omega)
    (ctx_use (c.mb b).1.1 g.sc h48))
  refine Q812CF4.sLd hT14 hlt 0xa470 .W64 .X64 2#5 (.RegOffset (.gpr 4#5) (.gpr 2#5) .UXTX 3)
    (mallocCtxAddr + BitVec.ofNat 64 (0x1d0 + 8 * g.sc)) (fun _ => p.st.usageByClass.getD g.sc 0#64) rfl
    (fun b => by
      simp [(hT14 b).regs, mallocCtxAddr]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega)
    (fun b => (hU b).2) (fun b => by simp [(hU b).1]) (fun T15 hT15 => ?_)
  -- add x0, x0, w6, sxtw
  refine stR_q837l hT15 hlt 0xa474 (.addSubExt .W64 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 6#5) .SXTW 0) 0x100b478#64 0#5
    (fun _ => BitVec.ofNat 64 (9 * (g.lastIdx + 1))) rfl
    (fun b => by
      simp [(hT15 b).regs, (hT15 b).pc, Q812W2.addWC_add]
      rw [Q812C.se32 _ (by omega)]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega) (fun T16 hT16 => ?_)
  -- cmp x2, x0
  refine Q812L2.stF hT16 hlt 0xa478 (.addSubShift .W64 .SUBS .xzr (.gpr 2#5) (.gpr 0#5) .LSL 0) 0x100b47c#64
    (fun _ => fsub64 (p.st.usageByClass.getD g.sc 0#64) (BitVec.ofNat 64 (9 * (g.lastIdx + 1)))) rfl
    (fun b => by simp [(hT16 b).regs, (hT16 b).pc, fsub64]) (fun T17 hT17 => ?_)
  -- ccmp w6, #19, #0, cs
  have hcs : ConditionHolds .CS (fsub64 (p.st.usageByClass.getD g.sc 0#64)
      (BitVec.ofNat 64 (9 * (g.lastIdx + 1)))) =
      decide (9 * (g.lastIdx + 1) ≤ (p.st.usageByClass.getD g.sc 0#64).toNat) := by
    rw [Q812C.c_cs64]; congr 1; simp; omega
  refine Q812L2.stF hT17 hlt 0xa47c (.condCompareImm .W32 true (.gpr 6#5) 0x13#5 0x0#4 .CS) 0x100b480#64
    (fun _ => if 9 * (g.lastIdx + 1) ≤ (p.st.usageByClass.getD g.sc 0#64).toNat then
      fsub32 (BitVec.ofNat 64 (g.lastIdx + 1)) 19#64 else PState.ofBits4 0#4) rfl
    (fun b => by
      have hc := (hT17 b).fl _ rfl
      by_cases hge : 9 * (g.lastIdx + 1) ≤ (p.st.usageByClass.getD g.sc 0#64).toNat
      · have hc' : ConditionHolds .CS (T17 b).pstate = true := by rw [hc, hcs]; exact decide_eq_true hge
        simp only [execInstPure, execCondCompare, hc', if_true, if_pos hge]
        simp [(hT17 b).regs, (hT17 b).pc, fsub32]
      · have hc' : ConditionHolds .CS (T17 b).pstate = false := by rw [hc, hcs]; exact decide_eq_false hge
        simp only [execInstPure, execCondCompare, hc', if_neg hge]
        simp [(hT17 b).pc]) (fun T18 hT18 => ?_)
  -- b.le (not taken)
  have hle : ConditionHolds .LE (if 9 * (g.lastIdx + 1) ≤ (p.st.usageByClass.getD g.sc 0#64).toNat then
      fsub32 (BitVec.ofNat 64 (g.lastIdx + 1)) 19#64 else PState.ofBits4 0#4) = false := by
    by_cases hge : 9 * (g.lastIdx + 1) ≤ (p.st.usageByClass.getD g.sc 0#64).toNat
    · rw [if_pos hge, Q812C.c_le32 _ _ (by simp; omega) (by decide)]
      simp; omega
    · rw [if_neg hge]; exact c_le_zero
  refine Q812CF4.sBc hT18 hlt 0xa480 .LE 0xffffffffffffffb4#64 0x100b484#64 rfl
    (by rw [hle]; rfl) (fun T19 hT19 => ?_)
  -- the registers a_or needs
  by_cases hm0 : g.freedMask ||| g.availMask = 0#32
  · -- mask = 0: the group heads its ring
    refine stJ_q837l hT19 hlt 0xa484 (.cbz .W32 true (.gpr 3#5) 0x310#64) 0x100b488#64 rfl
      (fun b => by
        rw [x_cbnz32F _ 3#5 _ (by rw [(hT19 b).regs]; simp [upd, v3 b, hm0]) rfl, (hT19 b).pc]; rfl)
      (fun T20 hT20 => ?_)
    refine stR_q837l hT20 hlt 0xa488 (.addSubImm .W64 .ADD (.gpr 2#5) (.gpr 8#5) 0x00a#12 false) 0x100b48c#64 2#5
      (fun _ => BitVec.ofNat 64 (g.sc + 10)) rfl
      (fun b => by
        rw [x_addi_q837l _ _ _ _ rfl rfl, (hT20 b).regs, (hT20 b).pc]
        simp [upd, v8 b]; congr 1; apply BitVec.eq_of_toNat_eq; simp) (fun T21 hT21 => ?_)
    have hah := fun b => Q812C.u64_read (c.ctx64 V b (j := 0x50 + 8 * g.sc) (by omega)
      (ctx_act (c.mb b).1.1 g.sc h48))
    refine Q812CF4.sLd hT21 hlt 0xa48c .W64 .X64 0#5 (.RegOffset (.gpr 4#5) (.gpr 2#5) .UXTX 3)
      (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * g.sc)) (fun _ => activeHeadMeta p.st g.sc) rfl
      (fun b => by
        simp [(hT21 b).regs, mallocCtxAddr]
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega)
      (fun b => (hah b).2) (fun b => by simp [(hah b).1]) (fun T22 hT22 => ?_)
    have hAH := V.ahmK h48 hnx
    refine Q812L2.stF hT22 hlt 0xa490 (.addSubShift .W64 .SUBS .xzr (.gpr 0#5) (.gpr 19#5) .LSL 0)
      0x100b494#64 (fun _ => fsub64 (activeHeadMeta p.st g.sc) g.metaAddr) rfl
      (fun b => by simp [(hT22 b).regs, (hT22 b).pc, fsub64, v19 b]) (fun T23 hT23 => ?_)
    refine Q812CF4.sBc hT23 hlt 0xa494 .NE 0xfffffffffffffee8#64 0x100b498#64 rfl
      (by rw [Q812C.c_ne64, decide_eq_false (fun h => h hAH)]; rfl) (fun T24 hT24 => ?_)
    refine stJ_q837l hT24 hlt 0xa498 (.b 0x2fc#64) 0x100b794#64 rfl
      (fun b => by rw [k_x_b, (hT24 b).pc]; rfl) (fun T25 hT25 => ?_)
    refine aorA c V (fun b => (hT25 b).weak) (fun b => by simp [upd, v19 b]) (fun b => by simp [upd, v1 b])
      (fun b j h21 h29 => ?_) hinv
    have j0 : j ≠ 0#5 := by rintro rfl; simp at h21
    have j2 : j ≠ 2#5 := by rintro rfl; simp at h21
    have j4 : j ≠ 4#5 := by rintro rfl; simp at h21
    have j6 : j ≠ 6#5 := by rintro rfl; simp at h21
    have j20 : j ≠ 20#5 := by rintro rfl; simp at h21
    simp [upd, j0, j2, j4, j6, j20]; exact vh b j (by omega) h29
  · -- mask ≠ 0
    refine stJ_q837l hT19 hlt 0xa484 (.cbz .W32 true (.gpr 3#5) 0x310#64) 0x100b794#64 rfl
      (fun b => by
        rw [x_cbnz32T _ 3#5 _ (g.freedMask ||| g.availMask) (by rw [(hT19 b).regs]; simp [upd, v3 b]) hm0 rfl,
          (hT19 b).pc]; rfl)
      (fun T20 hT20 => ?_)
    refine aorA c V (fun b => (hT20 b).weak) (fun b => by simp [upd, v19 b]) (fun b => by simp [upd, v1 b])
      (fun b j h21 h29 => ?_) hinv
    have j0 : j ≠ 0#5 := by rintro rfl; simp at h21
    have j2 : j ≠ 2#5 := by rintro rfl; simp at h21
    have j4 : j ≠ 4#5 := by rintro rfl; simp at h21
    have j6 : j ≠ 6#5 := by rintro rfl; simp at h21
    have j20 : j ≠ 20#5 := by rintro rfl; simp at h21
    simp [upd, j0, j2, j4, j6, j20]; exact vh b j (by omega) h29

/-- Case K: all slots free after this one and `okay_to_free` keeps the group (class `7..38`,
own mapping, class stride, alone on its ring, bouncing, usage low or count ≥ 20). -/
theorem caseK (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off)
    (hfull : 1#32 <<< p.idx + (g.availMask ||| g.freedMask) = (2#32 <<< g.lastIdx) - 1#32)
    (h7 : 7 ≤ g.sc) (h38 : g.sc ≤ 38) (hmp : 0 < g.mapPages)
    (hstr : sizeClassStride g.sc ≤ g.stride) (hnx : g.nextMeta = g.metaAddr)
    (hbn : 99 < (p.st.bounces.getD (g.sc - 7) 0#8).toNat)
    (hus : ¬ (9 * (g.lastIdx + 1) ≤ (p.st.usageByClass.getD g.sc 0#64).toNat ∧ g.lastIdx + 1 < 20)) :
    TR k s s (QN env p s) := by
  have h48 : g.sc < 48 := by omega
  refine kHead c V hfull h48 hmp hstr hnx (fun T hT => ?_)
  obtain ⟨v, hV⟩ := Q812CF4.bchoose hT
  exact kTail c V h48 h7 h38 hmp hstr hnx hbn hus (fun b => (hV b).1) (fun b => (hV b).2.1)
    (fun b => (hV b).2.2.1) (fun b => (hV b).2.2.2.1) (fun b => (hV b).2.2.2.2.1)
    (fun b => (hV b).2.2.2.2.2.1) (fun b => (hV b).2.2.2.2.2.2.1) (fun b => (hV b).2.2.2.2.2.2.2.1)
    (fun b => (hV b).2.2.2.2.2.2.2.2)

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_K4
/-!
# q812 `nontrivial_free` (Brief S): the all-free case reduced to `free_group`

`KeptK p g`: `okay_to_free(g)` returns 0 (with `freeable`, forced by `GroupWf`): class `7..38`
(`sc < 48` and `is_bouncing`'s range), its own mapping, at least the class stride, alone on its
active ring, `bounces[sc-7] ≥ 100`, and not (`9·cnt ≤ usage_by_class[sc]` and `cnt < 20`).

`HFree k`: the all-free case when `okay_to_free` returns 1 (`free_group`). `hfull_of`: `HFull`
from `HFree` and `caseK`. `nf_of_free`: the published statement's type from `HFree` alone.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false

namespace Q812NF

open Q812C (TR)

variable {k : State → State}

theorem hfull_of (hf : HFree k) : HFull k := by
  intro env p s g h3 req off c V hfull hcn
  by_cases hK : KeptK p g
  · obtain ⟨h7, h38, hmp, hstr, hnx, hbn, hus⟩ := hK
    exact caseK c V hfull h7 h38 hmp hstr hnx hbn hus
  · exact hf env p s g h3 req off c V hfull hK hcn

/-- The published statement's type from the `free_group` case alone. -/
theorem nf_of_free (hf : ∀ k, Arm64Ct.KernelOk k → HFree k) :
    ∀ k, Arm64Ct.KernelOk k → ∀ env,
      Arm64Ct.CtCallOut ImageLoaded EnvOk EnvKept [0x100ba94#64, 0x100b724#64] InMain
        (Arm64Ct.kernelProgram k) 0x100b320#64
        (fun (p : MArgs) s =>
          Vacated p.st p.gPos p.idx ∧ AvailNotLazy s p.st ∧ MBody env p.L p.st p.rs p.fl s ∧
            MSecPre env p s ∧
          ¬ p.sec.regs 0 ∧ ¬ p.sec.regs 1 ∧
          ∃ g, p.st.groups[p.gPos]? = some g ∧ s.regs.read 0 = g.metaAddr ∧
            s.regs.read 1 = BitVec.ofNat 64 p.idx ∧ StackOk p.stackLo (ntFreeStack g.sc) s)
        (fun p => p.sec) (fun p _ s₀ _ => mSecOut p (fun i => i = 0#5 ∨ i = 1#5) s₀)
        (fun p (w : MOut) s₀ s =>
          MCallPost env p.L p.st p.rs p.fl p.stackLo s₀ s ∧
          (∀ a, s.mem.perm a = s₀.mem.perm a ∧ s.mem.vmMeta a = s₀.mem.vmMeta a) ∧
          s.physMemAvail = s₀.physMemAvail ∧ s.os.brk = s₀.os.brk ∧
          w.rs = p.rs ∧
          Mng.StateInv w.st ∧ AvailNotLazy s w.st ∧ MExtraInv w.st ∧ NoEmptyTrimmed w.st ∧
          MBody env p.L w.st p.rs p.fl s ∧
          FreedMap env p.L p.st w.st p.rs (s.regs.read 0) (s.regs.read 1)) :=
  nf_of (fun k _ => hqn) (fun k hk => hfull_of (hf k hk))

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_K5
/-!
# q812 `nontrivial_free` (Brief S): `okay_to_free` dispatch, entry to `0x100b404`

`dHead`: from the entry with `self + mask = all` to the join points of `okay_to_free`'s first tests:
`0x100b7c8` (`sc > 47`), `0x100b3d8` (`sc < 48` and `maplen = 0`, or a one-slot group whose
`maplen·4096 − 16` is below the class stride: free, `if (g->next)` next), and `0x100b404` (the
`g->next != g` test). `RB`: the registers every join point keeps (`x3` mask, `x19` meta, `x21..`).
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

theorem rb_of {g : GroupDesc} {r u w : BitVec 5 → BitVec 64}
    (h3 : u 3#5 = BitVec.setWidth 64 (g.freedMask ||| g.availMask)) (h19 : u 19#5 = g.metaAddr)
    (hh : ∀ j : BitVec 5, 20 ≤ j.toNat → j ≠ 29#5 → u j = r j)
    (hw : ∀ i, i ≠ 0#5 → i ≠ 1#5 → i ≠ 2#5 → i ≠ 4#5 → i ≠ 5#5 → i ≠ 7#5 → i ≠ 8#5 → i ≠ 20#5 →
      w i = u i) : RB g r w := by
  refine ⟨(hw _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)).trans h3, (hw _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)).trans h19, fun j h21 h29 => ?_⟩
  have : ∀ c : BitVec 5, c.toNat < 21 → j ≠ c := by rintro c hc rfl; omega
  rw [hw j (this _ (by decide)) (this _ (by decide)) (this _ (by decide)) (this _ (by decide))
    (this _ (by decide)) (this _ (by decide)) (this _ (by decide)) (this _ (by decide))]
  exact hh j (by omega) h29

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {k : State → State} {g : GroupDesc}
  {h3 : BitVec 8 × BitVec 16} {req off : Nat}

/-- The dispatch from the entry to `0x100b7c8`, `0x100b3d8` or `0x100b404`. -/
theorem dHead {Q : (Bool → State) → Prop} (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off)
    (hfull : 1#32 <<< p.idx + (g.availMask ||| g.freedMask) = (2#32 <<< g.lastIdx) - 1#32)
    (HE : 47 < g.sc → ∀ T : Bool → State, (∀ b, ∃ v : BitVec 5 → BitVec 64,
      SV (s b) (T b) 0x100b7c8#64 ((s false).sp + 0xffffffffffffffe0#64)
        (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) v none (s b).os ∧
      RB g (s b).regs.read v ∧ v 0#5 = BitVec.ofNat 64 g.sc ∧ v 4#5 = g.nextMeta) → TR k s T Q)
    (HA : g.sc < 48 → (g.mapPages = 0 ∨ (g.lastIdx = 0 ∧ g.mapPages * 4096 - 16 < sizeClassStride g.sc)) →
      ∀ T : Bool → State, (∀ b, ∃ v : BitVec 5 → BitVec 64,
      SV (s b) (T b) 0x100b3d8#64 ((s false).sp + 0xffffffffffffffe0#64)
        (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) v none (s b).os ∧
      RB g (s b).regs.read v ∧ v 0#5 = BitVec.ofNat 64 g.sc ∧ v 4#5 = g.nextMeta ∧
      v 6#5 = BitVec.setWidth 64 (BitVec.ofNat 32 g.lastIdx) ∧ v 8#5 = BitVec.ofNat 64 g.sc) → TR k s T Q)
    (H0 : g.sc < 48 → 0 < g.mapPages → (g.lastIdx = 0 → sizeClassStride g.sc ≤ g.mapPages * 4096 - 16) →
      ∀ T : Bool → State, (∀ b, ∃ v : BitVec 5 → BitVec 64,
      SV (s b) (T b) 0x100b404#64 ((s false).sp + 0xffffffffffffffe0#64)
        (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) v none (s b).os ∧
      RB g (s b).regs.read v ∧ v 0#5 = BitVec.ofNat 64 g.sc ∧ v 4#5 = g.nextMeta ∧
      v 6#5 = BitVec.setWidth 64 (BitVec.ofNat 32 g.lastIdx) ∧ v 8#5 = BitVec.ofNat 64 g.sc ∧
      v 20#5 = (s b).regs.read 20#5) → TR k s T Q) :
    TR k s s Q := by
  have hlt := c.hlt (c.win V).1
  obtain ⟨_, _, _, _, _, hli, _, hfr, hsc9, _, _, _, _, _, _, _, hlen, _⟩ := V.vs.wf
  have hli' : g.lastIdx < 32 := hli
  have hfr' : g.freeable = true := hfr
  have hsc' : g.sc < 64 := by unfold MMAP_SC at hsc9; have : g.sc < 48 ∨ g.sc = 63 := hsc9; omega
  have h8v := zF8_toNat hli' hsc' hfr'
  refine c.entry V (fun T hT => ?_)
  obtain ⟨u, hU⟩ := Q812CF4.bchoose hT
  have hfull' : (1#32 <<< p.idx) + (g.freedMask ||| g.availMask) = (2#32 <<< g.lastIdx) - 1#32 := by
    rw [BitVec.or_comm]; exact hfull
  have u19 : ∀ b, u b 19#5 = g.metaAddr := fun b => (hU b).2.2.2.2.2.1
  have u0 : ∀ b, u b 0#5 = BitVec.ofNat 64 g.sc := fun b => (hU b).2.1
  have u3 : ∀ b, u b 3#5 = BitVec.setWidth 64 (g.freedMask ||| g.availMask) := fun b => (hU b).2.2.2.1
  have u6 : ∀ b, u b 6#5 = BitVec.setWidth 64 (BitVec.ofNat 32 g.lastIdx) := fun b => (hU b).2.2.2.2.1
  have uh : ∀ b (j : BitVec 5), 20 ≤ j.toNat → j ≠ 29#5 → u b j = (s b).regs.read j :=
    fun b => (hU b).2.2.2.2.2.2.2
  have RBu := fun b (w : BitVec 5 → BitVec 64) => rb_of (r := (s b).regs.read) (w := w) (u3 b) (u19 b) (uh b)
  refine Q812CF4.sBc (fun b => (hU b).1) hlt 0xa36c .EQ 0x1c#64 0x100b388#64 rfl
    (by rw [c_eqF, decide_eq_true hfull']; rfl) (fun T1 hT1 => ?_)
  -- ldrb w2, [x19, #32]
  have hF := fun b => Q812C.u64_low (c.meta V b).1
  refine Q812CF4.sLd hT1 hlt 0xa388 .W32 .B8 2#5 (.Offset (.gpr 19#5) 0x20#64) (g.metaAddr + 32#64)
    (fun _ => BitVec.setWidth 64 ((Q812C.zF g).extractLsb' 0 8)) rfl
    (fun b => by simp [(hT1 b).regs, u19]) (fun b => (hF b).2.2.2)
    (fun b => by simp [(hF b).2.2.1]) (fun T2 hT2 => ?_)
  -- tbz w2, #5
  refine stJ_q837l hT2 hlt 0xa38c (.tbz .W32 false (.gpr 2#5) 5 0xffffffffffffffe4#64) 0x100b390#64 rfl
    (fun b => by
      rw [x_tbzF5 _ 2#5 _ rfl (by rw [(hT2 b).regs]; simp only [upd, if_pos rfl]; exact b5_of hli' h8v),
        (hT2 b).pc]; rfl) (fun T3 hT3 => ?_)
  -- cmp w0, #47
  refine Q812L2.stF hT3 hlt 0xa390 (.addSubImm .W32 .SUBS .xzr (.gpr 0#5) 0x02f#12 false) 0x100b394#64
    (fun _ => fsub32 (BitVec.ofNat 64 g.sc) 47#64) rfl
    (fun b => by simp [(hT3 b).regs, (hT3 b).pc, fsub32, u0 b]) (fun T4 hT4 => ?_)
  -- ldr x4, [x19, #8]
  have hN := fun b => Q812C.u64_read (c.lkN V b V.wmem).2.1
  refine Q812CF4.sLd hT4 hlt 0xa394 .W64 .X64 4#5 (.Offset (.gpr 19#5) 8#64) (g.metaAddr + 8#64)
    (fun _ => g.nextMeta) rfl (fun b => by simp [(hT4 b).regs, u19]) (fun b => (hN b).2)
    (fun b => by simp; exact (hN b).1) (fun T5 hT5 => ?_)
  by_cases hgt : 47 < g.sc
  · refine Q812CF4.sBc hT5 hlt 0xa398 .GT 0x430#64 0x100b7c8#64 rfl
      (by rw [Q812C.c_gt32 _ _ (by simp; omega) (by decide),
        decide_eq_true (show (47#64 : BitVec 64).toNat < (BitVec.ofNat 64 g.sc).toNat by simp; omega)]; rfl)
      (fun T6 hT6 => HE hgt T6 (fun b => ⟨_, (hT6 b).weak, RBu b _ (fun i a0 a1 a2 a4 a5 a7 a8 a20 => by
        simp [upd, a2, a4]), by simp [upd, u0 b], by simp [upd]⟩))
  have h48 : g.sc < 48 := by omega
  have hmp' : g.mapPages ≤ 264 := V.hmx.2.2 V.gW V.wmem h48
  have hpg := zF_page hli' hsc' hfr' hmp'
  refine Q812CF4.sBc hT5 hlt 0xa398 .GT 0x430#64 0x100b39c#64 rfl
    (by rw [Q812C.c_gt32 _ _ (by simp; omega) (by decide),
      decide_eq_false (show ¬ (47#64 : BitVec 64).toNat < (BitVec.ofNat 64 g.sc).toNat by simp; omega)]; rfl)
    (fun T6 hT6 => ?_)
  -- ldr x5, [x19, #32]
  have hF64 := fun b => Q812C.u64_read (c.meta V b).1
  refine Q812CF4.sLd hT6 hlt 0xa39c .W64 .X64 5#5 (.Offset (.gpr 19#5) 0x20#64) (g.metaAddr + 32#64)
    (fun _ => Q812C.zF g) rfl (fun b => by simp [(hT6 b).regs, u19]) (fun b => (hF64 b).2)
    (fun b => by simp [(hF64 b).1]) (fun T7 hT7 => ?_)
  -- tst x2, #0x1f
  refine Q812L2.stF hT7 hlt 0xa3a0 (.logicalImm .W64 .ANDS .xzr (.gpr 2#5) 0x1f#64) 0x100b3a4#64
    (fun _ => flog (BitVec.setWidth 64 ((Q812C.zF g).extractLsb' 0 8) &&& 0x1f#64)) rfl
    (fun b => by simp [(hT7 b).regs, (hT7 b).pc, flog]) (fun T8 hT8 => ?_)
  -- and x2, x5, #~0xfff
  refine stR_q837l hT8 hlt 0xa3a4 (.logicalImm .W64 .AND (.gpr 2#5) (.gpr 5#5) 0xfffffffffffff000#64)
    0x100b3a8#64 2#5 (fun _ => Q812C.zF g &&& 0xfffffffffffff000#64) rfl
    (fun b => by simp [(hT8 b).regs, (hT8 b).pc]) (fun T9 hT9 => ?_)
  have hlow : (BitVec.setWidth 64 ((Q812C.zF g).extractLsb' 0 8) &&& 0x1f#64).toNat = g.lastIdx := by
    rw [BitVec.toNat_and]; simp only [BitVec.toNat_setWidth, h8v]
    rw [show (0x1f#64 : BitVec 64).toNat = 2 ^ 5 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  have hpgz : g.mapPages = 0 → Q812C.zF g &&& 0xfffffffffffff000#64 = 0#64 := fun h0 => by
    apply BitVec.eq_of_toNat_eq; rw [hpg, h0]; rfl
  have hpg0 : 0 < g.mapPages → Q812C.zF g &&& 0xfffffffffffff000#64 ≠ 0#64 := fun hm h0 => by
    rw [h0] at hpg; simp at hpg; omega
  by_cases hl0 : g.lastIdx = 0
  · -- b.ne not taken
    refine Q812CF4.sBc hT9 hlt 0xa3a8 .NE 0x54#64 0x100b3ac#64 rfl
      (by
        rw [Q812C.c_ne_log, decide_eq_false (by
          intro h; apply h; apply BitVec.eq_of_toNat_eq; rw [hlow, hl0]; rfl)]; rfl)
      (fun T10 hT10 => ?_)
    refine stR_q837l hT10 hlt 0xa3ac (.bitfield .W64 .SBFM (.gpr 8#5) (.gpr 0#5) 0 31) 0x100b3b0#64 8#5
      (fun _ => BitVec.ofNat 64 g.sc) rfl
      (fun b => by
        rw [x_sxtw _ 8#5 0#5 rfl rfl, (hT10 b).regs, (hT10 b).pc]
        simp only [upd]; simp only [show (0#5 : BitVec 5) ≠ 2#5 by decide, show (0#5 : BitVec 5) ≠ 4#5 by decide,
          show (0#5 : BitVec 5) ≠ 5#5 by decide, if_false, u0 b]
        rw [sxtw_small _ (by omega)]; rfl) (fun T11 hT11 => ?_)
    by_cases hm0 : g.mapPages = 0
    · refine stJ_q837l hT11 hlt 0xa3b0 (.cbz .W64 false (.gpr 2#5) 0x28#64) 0x100b3d8#64 rfl
        (fun b => by
          rw [x_cbz64T _ 2#5 _ rfl (by rw [(hT11 b).regs]; simp [upd]; exact hpgz hm0), (hT11 b).pc]; rfl)
        (fun T12 hT12 => HA h48 (Or.inl hm0) T12 (fun b => ⟨_, (hT12 b).weak,
          RBu b _ (fun i a0 a1 a2 a4 a5 a7 a8 a20 => by simp [upd, a2, a4, a5, a8]),
          by simp [upd, u0 b], by simp [upd], by simp [upd, u6 b], by simp [upd]⟩))
    have hmp : 0 < g.mapPages := by omega
    refine stJ_q837l hT11 hlt 0xa3b0 (.cbz .W64 false (.gpr 2#5) 0x28#64) 0x100b3b4#64 rfl
      (fun b => by
        rw [x_cbz64F _ 2#5 _ rfl (by rw [(hT11 b).regs]; simpa [upd] using hpg0 hmp), (hT11 b).pc]; rfl)
      (fun T12 hT12 => ?_)
    refine stJ_q837l hT12 hlt 0xa3b4 .nop 0x100b3b8#64 rfl (fun b => by rw [x_nop, (hT12 b).pc]; rfl)
      (fun T13 hT13 => ?_)
    refine stR_q837l hT13 hlt 0xa3b8 (.adr false (.gpr 7#5) 0xffffffffffff5120#64) 0x100b3bc#64 7#5
      (fun _ => 0x10004d8#64) rfl (fun b => by rw [x_adr _ _ _ rfl, (hT13 b).pc]; rfl)
      (fun T14 hT14 => ?_)
    refine stR_q837l hT14 hlt 0xa3bc (.logicalImm .W64 .AND (.gpr 2#5) (.gpr 5#5) 0xfffffffffffff000#64)
      0x100b3c0#64 2#5 (fun _ => Q812C.zF g &&& 0xfffffffffffff000#64) rfl
      (fun b => by simp [(hT14 b).regs, (hT14 b).pc]) (fun T15 hT15 => ?_)
    refine stR_q837l hT15 hlt 0xa3c0 (.bitfield .W64 .SBFM (.gpr 8#5) (.gpr 0#5) 0 31) 0x100b3c4#64 8#5
      (fun _ => BitVec.ofNat 64 g.sc) rfl
      (fun b => by
        rw [x_sxtw _ 8#5 0#5 rfl rfl, (hT15 b).regs, (hT15 b).pc]
        simp only [upd]; simp only [show (0#5 : BitVec 5) ≠ 2#5 by decide, show (0#5 : BitVec 5) ≠ 4#5 by decide,
          show (0#5 : BitVec 5) ≠ 5#5 by decide, show (0#5 : BitVec 5) ≠ 8#5 by decide,
          show (0#5 : BitVec 5) ≠ 7#5 by decide, if_false, u0 b]
        rw [sxtw_small _ (by omega)]; rfl) (fun T16 hT16 => ?_)
    refine stR_q837l hT16 hlt 0xa3c4 (.addSubImm .W64 .SUB (.gpr 2#5) (.gpr 2#5) 0x010#12 false) 0x100b3c8#64 2#5
      (fun _ => (Q812C.zF g &&& 0xfffffffffffff000#64) - 16#64) rfl
      (fun b => by rw [x_subi16 _ _ _ rfl rfl, (hT16 b).regs, (hT16 b).pc]; simp [upd]) (fun T17 hT17 => ?_)
    have hro := fun b => Q812C.table_read (c.roN V b) h48
    refine Q812CF4.sLd hT17 hlt 0xa3c8 .W32 .H16 5#5 (.RegOffset (.gpr 7#5) (.gpr 0#5) .SXTW 1)
      (0x10004d8#64 + BitVec.ofNat 64 (2 * g.sc))
      (fun _ => BitVec.setWidth 64 (BitVec.ofNat 16 (sizeClassUnits g.sc))) rfl
      (fun b => by
        simp [(hT17 b).regs, u0 b]; rw [Q812C.se32 _ (by omega)]; apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega) (fun b => (hro b).2)
      (fun b => by simp [(hro b).1]) (fun T18 hT18 => ?_)
    have hu := (Q812C.units_le _ h48).2
    refine stR_q837l hT18 hlt 0xa3cc (.bitfield .W64 .UBFM (.gpr 5#5) (.gpr 5#5) 60 15) 0x100b3d0#64 5#5
      (fun _ => BitVec.ofNat 64 (sizeClassUnits g.sc * 16)) rfl
      (fun b => by
        simp (config := {decide := true}) [(hT18 b).regs, (hT18 b).pc]; congr 1
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_shiftLeft, BitVec.toNat_and, Nat.shiftLeft_eq]
        rw [show (65535 : Nat) = 2^16 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
        omega) (fun T19 hT19 => ?_)
    refine Q812L2.stF hT19 hlt 0xa3d0 (.addSubShift .W64 .SUBS .xzr (.gpr 2#5) (.gpr 5#5) .LSL 0) 0x100b3d4#64
      (fun _ => fsub64 ((Q812C.zF g &&& 0xfffffffffffff000#64) - 16#64)
        (BitVec.ofNat 64 (sizeClassUnits g.sc * 16))) rfl
      (fun b => by simp [(hT19 b).regs, (hT19 b).pc, fsub64]) (fun T20 hT20 => ?_)
    have e1 : ((Q812C.zF g &&& 0xfffffffffffff000#64) - 16#64).toNat = g.mapPages * 4096 - 16 := by
      rw [BitVec.toNat_sub_of_le (by simp only [BitVec.le_def]; rw [hpg]; simp; omega), hpg]; rfl
    have ecl : sizeClassStride g.sc = sizeClassUnits g.sc * 16 := rfl
    by_cases hcs : sizeClassStride g.sc ≤ g.mapPages * 4096 - 16
    · refine Q812CF4.sBc hT20 hlt 0xa3d4 .CS 0x30#64 0x100b404#64 rfl
        (by
          rw [Q812C.c_cs64, decide_eq_true]; · rfl
          rw [e1]; simp only [BitVec.toNat_ofNat]; omega)
        (fun T21 hT21 => H0 h48 hmp (fun _ => hcs) T21 (fun b => ⟨_, (hT21 b).weak,
          RBu b _ (fun i a0 a1 a2 a4 a5 a7 a8 a20 => by simp [upd, a2, a4, a5, a7, a8]),
          by simp [upd, u0 b], by simp [upd], by simp [upd, u6 b], by simp [upd],
          by simp [upd]; exact uh b _ (by decide) (by decide)⟩))
    · refine Q812CF4.sBc hT20 hlt 0xa3d4 .CS 0x30#64 0x100b3d8#64 rfl
        (by
          rw [Q812C.c_cs64, decide_eq_false]; · rfl
          rw [e1]; simp only [BitVec.toNat_ofNat]; omega)
        (fun T21 hT21 => HA h48 (Or.inr ⟨hl0, by omega⟩) T21 (fun b => ⟨_, (hT21 b).weak,
          RBu b _ (fun i a0 a1 a2 a4 a5 a7 a8 a20 => by simp [upd, a2, a4, a5, a7, a8]),
          by simp [upd, u0 b], by simp [upd], by simp [upd, u6 b], by simp [upd]⟩))
  · -- b.ne taken
    refine Q812CF4.sBc hT9 hlt 0xa3a8 .NE 0x54#64 0x100b3fc#64 rfl
      (by
        rw [Q812C.c_ne_log, decide_eq_true (by
          intro h; apply hl0; rw [← hlow, h]; rfl)]; rfl)
      (fun T10 hT10 => ?_)
    refine stR_q837l hT10 hlt 0xa3fc (.bitfield .W64 .SBFM (.gpr 8#5) (.gpr 0#5) 0 31) 0x100b400#64 8#5
      (fun _ => BitVec.ofNat 64 g.sc) rfl
      (fun b => by
        rw [x_sxtw _ 8#5 0#5 rfl rfl, (hT10 b).regs, (hT10 b).pc]
        simp only [upd]; simp only [show (0#5 : BitVec 5) ≠ 2#5 by decide, show (0#5 : BitVec 5) ≠ 4#5 by decide,
          show (0#5 : BitVec 5) ≠ 5#5 by decide, if_false, u0 b]
        rw [sxtw_small _ (by omega)]; rfl) (fun T11 hT11 => ?_)
    by_cases hm0 : g.mapPages = 0
    · refine stJ_q837l hT11 hlt 0xa400 (.cbz .W64 false (.gpr 2#5) 0xffffffffffffffd8#64) 0x100b3d8#64 rfl
        (fun b => by
          rw [x_cbz64T _ 2#5 _ rfl (by rw [(hT11 b).regs]; simp [upd]; exact hpgz hm0), (hT11 b).pc]; rfl)
        (fun T12 hT12 => HA h48 (Or.inl hm0) T12 (fun b => ⟨_, (hT12 b).weak,
          RBu b _ (fun i a0 a1 a2 a4 a5 a7 a8 a20 => by simp [upd, a2, a4, a5, a8]),
          by simp [upd, u0 b], by simp [upd], by simp [upd, u6 b], by simp [upd]⟩))
    have hmp : 0 < g.mapPages := by omega
    refine stJ_q837l hT11 hlt 0xa400 (.cbz .W64 false (.gpr 2#5) 0xffffffffffffffd8#64) 0x100b404#64 rfl
      (fun b => by
        rw [x_cbz64F _ 2#5 _ rfl (by rw [(hT11 b).regs]; simpa [upd] using hpg0 hmp), (hT11 b).pc]; rfl)
      (fun T12 hT12 => H0 h48 hmp (fun h => absurd h hl0) T12 (fun b => ⟨_, (hT12 b).weak,
          RBu b _ (fun i a0 a1 a2 a4 a5 a7 a8 a20 => by simp [upd, a2, a4, a5, a8]),
          by simp [upd, u0 b], by simp [upd], by simp [upd, u6 b], by simp [upd],
          by simp [upd]; exact uh b _ (by decide) (by decide)⟩))

end

theorem rb_mono {g : GroupDesc} {r v w : BitVec 5 → BitVec 64} (h : RB g r v)
    (hw : ∀ i, i ≠ 0#5 → i ≠ 1#5 → i ≠ 2#5 → i ≠ 4#5 → i ≠ 5#5 → i ≠ 6#5 → i ≠ 7#5 → i ≠ 8#5 →
      i ≠ 20#5 → w i = v i) : RB g r w := by
  refine ⟨(hw _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)).trans h.1, (hw _ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).trans h.2.1, fun j h21 h29 => ?_⟩
  have : ∀ c : BitVec 5, c.toNat < 21 → j ≠ c := by rintro c hc rfl; omega
  rw [hw j (this _ (by decide)) (this _ (by decide)) (this _ (by decide)) (this _ (by decide))
    (this _ (by decide)) (this _ (by decide)) (this _ (by decide)) (this _ (by decide)) (this _ (by decide))]
  exact h.2.2 j h21 h29

theorem c_ls32_lo : ∀ sc, sc < 7 →
    ConditionHolds .LS (fsub32 (BitVec.setWidth 64 (BitVec.ofNat 32 sc - BitVec.setWidth 32 0x007#12)) 31#64)
      = false := by decide

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {k : State → State} {g : GroupDesc}
  {h3 : BitVec 8 × BitVec 16} {req off : Nat}

/-- The dispatch from `0x100b404` (when `okay_to_free` frees the group) to `0x100b3dc` (`g->next == 0`),
`0x100b4b4` (dequeue, `g->next ∉ {0, g}`) or `0x100b434` (`g` alone on its ring, not kept). -/
theorem dTail {Q : (Bool → State) → Prop} (c : NC env p s) (V : VD p.st p.gPos p.idx g h3 req off)
    (h48 : g.sc < 48) (hmp : 0 < g.mapPages)
    (hcs : g.lastIdx = 0 → sizeClassStride g.sc ≤ g.mapPages * 4096 - 16) (hnk : ¬ KeptK p g)
    {T : Bool → State} {v : Bool → BitVec 5 → BitVec 64}
    (hT : ∀ b, SV (s b) (T b) 0x100b404#64 ((s false).sp + 0xffffffffffffffe0#64)
      (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) (v b) none (s b).os)
    (vR : ∀ b, RB g (s b).regs.read (v b)) (v0 : ∀ b, v b 0#5 = BitVec.ofNat 64 g.sc)
    (v4 : ∀ b, v b 4#5 = g.nextMeta)
    (v6 : ∀ b, v b 6#5 = BitVec.setWidth 64 (BitVec.ofNat 32 g.lastIdx))
    (v8 : ∀ b, v b 8#5 = BitVec.ofNat 64 g.sc)
    (HB : g.nextMeta = 0#64 → ∀ T : Bool → State, (∀ b, ∃ w : BitVec 5 → BitVec 64,
      SV (s b) (T b) 0x100b3dc#64 ((s false).sp + 0xffffffffffffffe0#64)
        (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) w none (s b).os ∧
      RB g (s b).regs.read w ∧ w 0#5 = BitVec.ofNat 64 g.sc ∧ w 4#5 = 0#64 ∧
      w 6#5 = BitVec.setWidth 64 (BitVec.ofNat 32 g.lastIdx) ∧ w 8#5 = BitVec.ofNat 64 g.sc) → TR k s T Q)
    (HC : g.nextMeta ≠ g.metaAddr → g.nextMeta ≠ 0#64 → ∀ T : Bool → State, (∀ b, ∃ w : BitVec 5 → BitVec 64,
      SV (s b) (T b) 0x100b4b4#64 ((s false).sp + 0xffffffffffffffe0#64)
        (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) w none (s b).os ∧
      RB g (s b).regs.read w ∧ w 0#5 = activeHeadMeta p.st g.sc ∧ w 1#5 = 0x1011218#64 ∧
      w 4#5 = g.nextMeta ∧ w 8#5 = BitVec.ofNat 64 g.sc ∧ w 20#5 = 0x1011000#64) → TR k s T Q)
    (HD : g.nextMeta = g.metaAddr → ∀ T : Bool → State, (∀ b, ∃ w : BitVec 5 → BitVec 64,
      SV (s b) (T b) 0x100b434#64 ((s false).sp + 0xffffffffffffffe0#64)
        (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) w none (s b).os ∧
      RB g (s b).regs.read w ∧ w 8#5 = BitVec.ofNat 64 g.sc ∧ w 20#5 = 0x1011000#64) → TR k s T Q) :
    TR k s T Q := by
  have hlt := c.hlt (c.win V).1
  obtain ⟨_, _, _, _, _, hli, _⟩ := V.vs.wf
  have hli' : g.lastIdx < 32 := hli
  have v19 : ∀ b, v b 19#5 = g.metaAddr := fun b => (vR b).2.1
  refine Q812L2.stF hT hlt 0xa404 (.addSubShift .W64 .SUBS .xzr (.gpr 19#5) (.gpr 4#5) .LSL 0) 0x100b408#64
    (fun _ => fsub64 g.metaAddr g.nextMeta) rfl
    (fun b => by simp [(hT b).regs, (hT b).pc, fsub64, v19 b, v4 b]) (fun T1 hT1 => ?_)
  by_cases hnx : g.nextMeta = g.metaAddr
  · refine Q812CF4.sBc hT1 hlt 0xa408 .EQ 0x1c#64 0x100b424#64 rfl
      (by rw [Q812C.c_eq64, decide_eq_true hnx.symm]; rfl) (fun T2 hT2 => ?_)
    have fin : ∀ (T' : Bool → State) (w : Bool → BitVec 5 → BitVec 64) (ps : Bool → Option PState),
        (∀ b, SV (s b) (T' b) 0x100b434#64 ((s false).sp + 0xffffffffffffffe0#64)
          (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) (w b) (ps b) (s b).os) →
        (∀ b i, i ≠ 0#5 → i ≠ 1#5 → i ≠ 2#5 → i ≠ 4#5 → i ≠ 5#5 → i ≠ 6#5 → i ≠ 7#5 → i ≠ 8#5 →
          i ≠ 20#5 → w b i = v b i) → (∀ b, w b 8#5 = BitVec.ofNat 64 g.sc) →
        (∀ b, w b 20#5 = 0x1011000#64) → TR k s T' Q :=
      fun T' w ps hT' hw h8 h20 => HD hnx T' (fun b => ⟨_, (hT' b).weak, rb_mono (vR b) (hw b), h8 b, h20 b⟩)
    by_cases h7 : 7 ≤ g.sc
    · refine stR_q837l hT2 hlt 0xa424 (.addSubImm .W32 .SUB (.gpr 0#5) (.gpr 0#5) 0x007#12 false) 0x100b428#64 0#5
        (fun _ => BitVec.ofNat 64 (g.sc - 7)) rfl
        (fun b => by
          rw [k_sub32n _ 0#5 0#5 _ g.sc 7 (by rw [(hT2 b).regs]; exact v0 b) h7 (by omega) rfl rfl rfl,
            (hT2 b).pc]; rfl) (fun T3 hT3 => ?_)
      refine stR_q837l hT3 hlt 0xa428 (.adr true (.gpr 20#5) 0x6000#64) 0x100b42c#64 20#5
        (fun _ => 0x1011000#64) rfl
        (fun b => by rw [x_adrp _ _ _ rfl, (hT3 b).pc]; rfl) (fun T4 hT4 => ?_)
      refine Q812L2.stF hT4 hlt 0xa42c (.addSubImm .W32 .SUBS .xzr (.gpr 0#5) 0x01f#12 false) 0x100b430#64
        (fun _ => fsub32 (BitVec.ofNat 64 (g.sc - 7)) 31#64) rfl
        (fun b => by simp [(hT4 b).regs, (hT4 b).pc, fsub32]) (fun T5 hT5 => ?_)
      by_cases h38 : g.sc ≤ 38
      · refine Q812CF4.sBc hT5 hlt 0xa430 .LS 0x20#64 0x100b450#64 rfl
          (by rw [c_ls32 _ _ (by simp; omega) (by decide),
            decide_eq_true (show (BitVec.ofNat 64 (g.sc - 7)).toNat ≤ (31#64 : BitVec 64).toNat by
              simp; omega)]; rfl)
          (fun T6 hT6 => ?_)
        refine stR_q837l hT6 hlt 0xa450 (.addSubImm .W64 .ADD (.gpr 4#5) (.gpr 20#5) 0x218#12 false) 0x100b454#64
          4#5 (fun _ => 0x1011218#64) rfl
          (fun b => by
            rw [x_addi_q837l _ _ _ _ rfl rfl, (hT6 b).regs, (hT6 b).pc]; simp [upd]) (fun T7 hT7 => ?_)
        refine stR_q837l hT7 hlt 0xa454 (.addSubExt .W64 .ADD (.gpr 0#5) (.gpr 4#5) (.gpr 0#5) .SXTW 0) 0x100b458#64
          0#5 (fun _ => 0x1011218#64 + BitVec.ofNat 64 (g.sc - 7)) rfl
          (fun b => by
            simp [(hT7 b).regs, (hT7 b).pc, Q812W2.addWC_add]
            rw [Q812C.se32 _ (by omega)]) (fun T8 hT8 => ?_)
        have hB := fun b => Q812C.u8_read (c.ctx8 V b (j := 0x370 + (g.sc - 7)) (by omega)
          (ctx_bnc (c.mb b).1.1 (g.sc - 7) (by omega)))
        refine Q812CF4.sLd hT8 hlt 0xa458 .W32 .B8 0#5 (.Offset (.gpr 0#5) 0x370#64)
          (mallocCtxAddr + BitVec.ofNat 64 (0x370 + (g.sc - 7)))
          (fun _ => BitVec.setWidth 64 (p.st.bounces.getD (g.sc - 7) 0#8)) rfl
          (fun b => by
            simp [(hT8 b).regs, mallocCtxAddr]
            apply BitVec.eq_of_toNat_eq; simp; omega)
          (fun b => (hB b).2) (fun b => by simp [(hB b).1]) (fun T9 hT9 => ?_)
        have hb8 := (p.st.bounces.getD (g.sc - 7) 0#8).isLt
        refine Q812L2.stF hT9 hlt 0xa45c (.addSubImm .W32 .SUBS .xzr (.gpr 0#5) 0x063#12 false) 0x100b460#64
          (fun _ => fsub32 (BitVec.setWidth 64 (p.st.bounces.getD (g.sc - 7) 0#8)) 99#64) rfl
          (fun b => by simp [(hT9 b).regs, (hT9 b).pc, fsub32]) (fun T10 hT10 => ?_)
        have eb : (BitVec.setWidth 64 (p.st.bounces.getD (g.sc - 7) 0#8)).toNat =
            (p.st.bounces.getD (g.sc - 7) 0#8).toNat := by
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
        by_cases hbn : 99 < (p.st.bounces.getD (g.sc - 7) 0#8).toNat
        · refine Q812CF4.sBc hT10 hlt 0xa460 .LS 0xffffffffffffffd4#64 0x100b464#64 rfl
            (by rw [c_ls32 _ _ (by rw [eb]; omega) (by decide),
              decide_eq_false (show ¬ (BitVec.setWidth 64 (p.st.bounces.getD (g.sc - 7) 0#8)).toNat ≤
                (99#64 : BitVec 64).toNat by rw [eb]; show ¬ _ ≤ 99; omega)]; rfl)
            (fun T11 hT11 => ?_)
          refine stR_q837l hT11 hlt 0xa464 (.addSubImm .W64 .ADD (.gpr 2#5) (.gpr 8#5) 0x03a#12 false) 0x100b468#64
            2#5 (fun _ => BitVec.ofNat 64 (g.sc + 58)) rfl
            (fun b => by
              rw [x_addi_q837l _ _ _ _ rfl rfl, (hT11 b).regs, (hT11 b).pc]
              simp [upd, v8 b]; congr 1; apply BitVec.eq_of_toNat_eq; simp) (fun T12 hT12 => ?_)
          have e6 : ∀ b, v b 6#5 = BitVec.ofNat 64 g.lastIdx := fun b => by
            rw [v6 b]; apply BitVec.eq_of_toNat_eq; simp; omega
          refine stR_q837l hT12 hlt 0xa468 (.addSubImm .W32 .ADD (.gpr 6#5) (.gpr 6#5) 0x001#12 false) 0x100b46c#64
            6#5 (fun _ => BitVec.ofNat 64 (g.lastIdx + 1)) rfl
            (fun b => by
              rw [k_add32n _ 6#5 6#5 _ g.lastIdx 1 (by rw [(hT12 b).regs]; simp [upd]; exact e6 b) (by omega)
                rfl rfl rfl, (hT12 b).pc]; rfl) (fun T13 hT13 => ?_)
          refine stR_q837l hT13 hlt 0xa46c (.bitfield .W64 .SBFM (.gpr 0#5) (.gpr 6#5) 61 31) 0x100b470#64 0#5
            (fun _ => BitVec.ofNat 64 (8 * (g.lastIdx + 1))) rfl
            (fun b => by
              rw [k_sbfiz3 _ 0#5 6#5 (g.lastIdx + 1) (by rw [(hT13 b).regs]; simp [upd]) (by omega) rfl rfl,
                (hT13 b).pc]; rfl) (fun T14 hT14 => ?_)
          have hU := fun b => Q812C.u64_read (c.ctx64 V b (j := 0x1d0 + 8 * g.sc) (by omega)
            (ctx_use (c.mb b).1.1 g.sc h48))
          refine Q812CF4.sLd hT14 hlt 0xa470 .W64 .X64 2#5 (.RegOffset (.gpr 4#5) (.gpr 2#5) .UXTX 3)
            (mallocCtxAddr + BitVec.ofNat 64 (0x1d0 + 8 * g.sc)) (fun _ => p.st.usageByClass.getD g.sc 0#64) rfl
            (fun b => by
              simp [(hT14 b).regs, mallocCtxAddr]
              apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega)
            (fun b => (hU b).2) (fun b => by simp [(hU b).1]) (fun T15 hT15 => ?_)
          refine stR_q837l hT15 hlt 0xa474 (.addSubExt .W64 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 6#5) .SXTW 0) 0x100b478#64
            0#5 (fun _ => BitVec.ofNat 64 (9 * (g.lastIdx + 1))) rfl
            (fun b => by
              simp [(hT15 b).regs, (hT15 b).pc, Q812W2.addWC_add]
              rw [Q812C.se32 _ (by omega)]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega)
            (fun T16 hT16 => ?_)
          refine Q812L2.stF hT16 hlt 0xa478 (.addSubShift .W64 .SUBS .xzr (.gpr 2#5) (.gpr 0#5) .LSL 0)
            0x100b47c#64
            (fun _ => fsub64 (p.st.usageByClass.getD g.sc 0#64) (BitVec.ofNat 64 (9 * (g.lastIdx + 1)))) rfl
            (fun b => by simp [(hT16 b).regs, (hT16 b).pc, fsub64]) (fun T17 hT17 => ?_)
          have hcs' : ConditionHolds .CS (fsub64 (p.st.usageByClass.getD g.sc 0#64)
              (BitVec.ofNat 64 (9 * (g.lastIdx + 1)))) =
              decide (9 * (g.lastIdx + 1) ≤ (p.st.usageByClass.getD g.sc 0#64).toNat) := by
            rw [Q812C.c_cs64]; congr 1; simp; omega
          refine Q812L2.stF hT17 hlt 0xa47c (.condCompareImm .W32 true (.gpr 6#5) 0x13#5 0x0#4 .CS)
            0x100b480#64
            (fun _ => if 9 * (g.lastIdx + 1) ≤ (p.st.usageByClass.getD g.sc 0#64).toNat then
              fsub32 (BitVec.ofNat 64 (g.lastIdx + 1)) 19#64 else PState.ofBits4 0#4) rfl
            (fun b => by
              have hc := (hT17 b).fl _ rfl
              by_cases hge : 9 * (g.lastIdx + 1) ≤ (p.st.usageByClass.getD g.sc 0#64).toNat
              · have hc' : ConditionHolds .CS (T17 b).pstate = true := by
                  rw [hc, hcs']; exact decide_eq_true hge
                simp only [execInstPure, execCondCompare, hc', if_true, if_pos hge]
                simp [(hT17 b).regs, (hT17 b).pc, fsub32]
              · have hc' : ConditionHolds .CS (T17 b).pstate = false := by
                  rw [hc, hcs']; exact decide_eq_false hge
                simp only [execInstPure, execCondCompare, hc', if_neg hge]
                simp [(hT17 b).pc]) (fun T18 hT18 => ?_)
          by_cases hus : 9 * (g.lastIdx + 1) ≤ (p.st.usageByClass.getD g.sc 0#64).toNat ∧ g.lastIdx + 1 < 20
          · have hle : ConditionHolds .LE (if 9 * (g.lastIdx + 1) ≤ (p.st.usageByClass.getD g.sc 0#64).toNat
                then fsub32 (BitVec.ofNat 64 (g.lastIdx + 1)) 19#64 else PState.ofBits4 0#4) = true := by
              rw [if_pos hus.1, Q812C.c_le32 _ _ (by simp; omega) (by decide)]
              simp; omega
            refine Q812CF4.sBc hT18 hlt 0xa480 .LE 0xffffffffffffffb4#64 0x100b434#64 rfl
              (by rw [hle]; rfl) (fun T19 hT19 => fin T19 _ _ hT19 (fun b i a0 a1 a2 a4 a5 a6 a7 a8 a20 => by
                simp [upd, a0, a2, a4, a6, a20]) (fun b => by simp [upd, v8 b]) (fun b => by simp [upd]))
          · exfalso
            refine hnk ⟨h7, h38, hmp, ?_, hnx, hbn, hus⟩
            by_cases hl0 : g.lastIdx = 0
            · have hst : g.stride = g.mapPages * 4096 - 16 := by
                show groupStride g.sc g.lastIdx g.mapPages = _
                unfold groupStride; simp [h48, hl0, hmp]
              rw [hst]; exact hcs hl0
            · rw [stride_cls h48 hl0]; exact Nat.le_refl _
        · refine Q812CF4.sBc hT10 hlt 0xa460 .LS 0xffffffffffffffd4#64 0x100b434#64 rfl
            (by rw [c_ls32 _ _ (by rw [eb]; omega) (by decide),
              decide_eq_true (show (BitVec.setWidth 64 (p.st.bounces.getD (g.sc - 7) 0#8)).toNat ≤
                (99#64 : BitVec 64).toNat by rw [eb]; show _ ≤ 99; omega)]; rfl)
            (fun T11 hT11 => fin T11 _ _ hT11 (fun b i a0 a1 a2 a4 a5 a6 a7 a8 a20 => by
                simp [upd, a0, a4, a20]) (fun b => by simp [upd, v8 b]) (fun b => by simp [upd]))
      · refine Q812CF4.sBc hT5 hlt 0xa430 .LS 0x20#64 0x100b434#64 rfl
          (by rw [c_ls32 _ _ (by simp; omega) (by decide),
            decide_eq_false (show ¬ (BitVec.ofNat 64 (g.sc - 7)).toNat ≤ (31#64 : BitVec 64).toNat by
              simp; omega)]; rfl)
          (fun T6 hT6 => fin T6 _ _ hT6 (fun b i a0 a1 a2 a4 a5 a6 a7 a8 a20 => by
                simp [upd, a0, a20]) (fun b => by simp [upd, v8 b]) (fun b => by simp [upd]))
    · refine stR_q837l hT2 hlt 0xa424 (.addSubImm .W32 .SUB (.gpr 0#5) (.gpr 0#5) 0x007#12 false) 0x100b428#64 0#5
        (fun _ => BitVec.setWidth 64 (BitVec.ofNat 32 g.sc - BitVec.setWidth 32 0x007#12)) rfl
        (fun b => by
          rw [k_sub32 _ 0#5 0#5 _ (BitVec.ofNat 32 g.sc) (by
            rw [(hT2 b).regs, v0 b]; apply BitVec.eq_of_toNat_eq; simp; omega) rfl rfl, (hT2 b).pc]; rfl)
        (fun T3 hT3 => ?_)
      refine stR_q837l hT3 hlt 0xa428 (.adr true (.gpr 20#5) 0x6000#64) 0x100b42c#64 20#5
        (fun _ => 0x1011000#64) rfl
        (fun b => by rw [x_adrp _ _ _ rfl, (hT3 b).pc]; rfl) (fun T4 hT4 => ?_)
      refine Q812L2.stF hT4 hlt 0xa42c (.addSubImm .W32 .SUBS .xzr (.gpr 0#5) 0x01f#12 false) 0x100b430#64
        (fun _ => fsub32 (BitVec.setWidth 64 (BitVec.ofNat 32 g.sc - BitVec.setWidth 32 0x007#12)) 31#64) rfl
        (fun b => by simp [(hT4 b).regs, (hT4 b).pc, fsub32]) (fun T5 hT5 => ?_)
      refine Q812CF4.sBc hT5 hlt 0xa430 .LS 0x20#64 0x100b434#64 rfl
        (by rw [c_ls32_lo g.sc (by omega)]; rfl)
        (fun T6 hT6 => fin T6 _ _ hT6 (fun b i a0 a1 a2 a4 a5 a6 a7 a8 a20 => by
                simp [upd, a0, a20]) (fun b => by simp [upd, v8 b]) (fun b => by simp [upd]))
  · refine Q812CF4.sBc hT1 hlt 0xa408 .EQ 0x1c#64 0x100b40c#64 rfl
      (by rw [Q812C.c_eq64, decide_eq_false (fun h => hnx h.symm)]; rfl) (fun T2 hT2 => ?_)
    by_cases hn0 : g.nextMeta = 0#64
    · refine stJ_q837l hT2 hlt 0xa40c (.cbz .W64 false (.gpr 4#5) 0xffffffffffffffd0#64) 0x100b3dc#64 rfl
        (fun b => by
          rw [x_cbz64T _ 4#5 _ rfl (by rw [(hT2 b).regs, v4 b, hn0]), (hT2 b).pc]; rfl)
        (fun T3 hT3 => HB hn0 T3 (fun b => ⟨_, (hT3 b).weak, vR b, v0 b, by rw [v4 b, hn0], v6 b, v8 b⟩))
    refine stJ_q837l hT2 hlt 0xa40c (.cbz .W64 false (.gpr 4#5) 0xffffffffffffffd0#64) 0x100b410#64 rfl
      (fun b => by
        rw [x_cbz64F _ 4#5 _ rfl (by rw [(hT2 b).regs, v4 b]; exact hn0), (hT2 b).pc]; rfl)
      (fun T3 hT3 => ?_)
    refine stR_q837l hT3 hlt 0xa410 (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 8#5) 0x00a#12 false) 0x100b414#64 0#5
      (fun _ => BitVec.ofNat 64 (g.sc + 10)) rfl
      (fun b => by
        rw [x_addi_q837l _ _ _ _ rfl rfl, (hT3 b).regs, (hT3 b).pc]
        simp [v8 b]; congr 1; apply BitVec.eq_of_toNat_eq; simp) (fun T4 hT4 => ?_)
    refine stR_q837l hT4 hlt 0xa414 (.adr true (.gpr 20#5) 0x6000#64) 0x100b418#64 20#5
      (fun _ => 0x1011000#64) rfl
      (fun b => by rw [x_adrp _ _ _ rfl, (hT4 b).pc]; rfl) (fun T5 hT5 => ?_)
    refine stR_q837l hT5 hlt 0xa418 (.addSubImm .W64 .ADD (.gpr 1#5) (.gpr 20#5) 0x218#12 false) 0x100b41c#64 1#5
      (fun _ => 0x1011218#64) rfl
      (fun b => by
        rw [x_addi_q837l _ _ _ _ rfl rfl, (hT5 b).regs, (hT5 b).pc]; simp [upd]) (fun T6 hT6 => ?_)
    have hah := fun b => Q812C.u64_read (c.ctx64 V b (j := 0x50 + 8 * g.sc) (by omega)
      (ctx_act (c.mb b).1.1 g.sc h48))
    refine Q812CF4.sLd hT6 hlt 0xa41c .W64 .X64 0#5 (.RegOffset (.gpr 1#5) (.gpr 0#5) .UXTX 3)
      (mallocCtxAddr + BitVec.ofNat 64 (0x50 + 8 * g.sc)) (fun _ => activeHeadMeta p.st g.sc) rfl
      (fun b => by
        simp [(hT6 b).regs, mallocCtxAddr]
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega)
      (fun b => (hah b).2) (fun b => by simp [(hah b).1]) (fun T7 hT7 => ?_)
    refine stJ_q837l hT7 hlt 0xa420 (.b 0x94#64) 0x100b4b4#64 rfl
      (fun b => by rw [k_x_b, (hT7 b).pc]; rfl) (fun T8 hT8 => ?_)
    exact HC hnx hn0 T8 (fun b => ⟨_, (hT8 b).weak, rb_mono (vR b) (fun i a0 a1 a2 a4 a5 a6 a7 a8 a20 => by
      simp [upd, a0, a1, a20]), by simp [upd], by simp [upd], by simp [upd, v4 b], by simp [upd, v8 b],
      by simp [upd]⟩)

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_K6
/-!
# q812 `nontrivial_free` (Brief S): `HFree` from the five `free_group` join points

`JA`–`JE`: the all-free case at each join point of `okay_to_free`'s dispatch (states at
`0x100b3d8`, `0x100b3dc`, `0x100b4b4`, `0x100b434`, `0x100b7c8` with the registers of `dHead`/`dTail`).
`hfree_of`: `HFree k` from them, so with `nf_of_free` the published statement follows from `JA`–`JE`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false

namespace Q812NF

open Q812C (TR)
open Q812L2

variable {k : State → State}

theorem hfree_of (ha : JA k) (hb : JB k) (hc : JC k) (hd : JD k) (he : JE k) : HFree k := by
  intro env p s g h3 req off c V hfull hnk hcn
  have J : JPre k env p s g h3 req off := ⟨c, V, hfull, hnk, hcn⟩
  refine dHead c V hfull (he env p s g h3 req off J) (ha env p s g h3 req off J)
    (fun h48 hmp hcs T hT => ?_)
  obtain ⟨v, hV⟩ := Q812CF4.bchoose hT
  exact dTail c V h48 hmp hcs hnk (fun b => (hV b).1) (fun b => (hV b).2.1) (fun b => (hV b).2.2.1)
    (fun b => (hV b).2.2.2.1) (fun b => (hV b).2.2.2.2.1) (fun b => (hV b).2.2.2.2.2.1)
    (hb env p s g h3 req off J h48 hmp) (hc env p s g h3 req off J h48 hmp)
    (hd env p s g h3 req off J h48 hmp)

/-- The published statement's type from the five join points. -/
theorem nf_of_joins (hj : ∀ k, Arm64Ct.KernelOk k → JA k ∧ JB k ∧ JC k ∧ JD k ∧ JE k) :
    ∀ k, Arm64Ct.KernelOk k → ∀ env,
      Arm64Ct.CtCallOut ImageLoaded EnvOk EnvKept [0x100ba94#64, 0x100b724#64] InMain
        (Arm64Ct.kernelProgram k) 0x100b320#64
        (fun (p : MArgs) s =>
          Vacated p.st p.gPos p.idx ∧ AvailNotLazy s p.st ∧ MBody env p.L p.st p.rs p.fl s ∧
            MSecPre env p s ∧
          ¬ p.sec.regs 0 ∧ ¬ p.sec.regs 1 ∧
          ∃ g, p.st.groups[p.gPos]? = some g ∧ s.regs.read 0 = g.metaAddr ∧
            s.regs.read 1 = BitVec.ofNat 64 p.idx ∧ StackOk p.stackLo (ntFreeStack g.sc) s)
        (fun p => p.sec) (fun p _ s₀ _ => mSecOut p (fun i => i = 0#5 ∨ i = 1#5) s₀)
        (fun p (w : MOut) s₀ s =>
          MCallPost env p.L p.st p.rs p.fl p.stackLo s₀ s ∧
          (∀ a, s.mem.perm a = s₀.mem.perm a ∧ s.mem.vmMeta a = s₀.mem.vmMeta a) ∧
          s.physMemAvail = s₀.physMemAvail ∧ s.os.brk = s₀.os.brk ∧
          w.rs = p.rs ∧
          Mng.StateInv w.st ∧ AvailNotLazy s w.st ∧ MExtraInv w.st ∧ NoEmptyTrimmed w.st ∧
          MBody env p.L w.st p.rs p.fl s ∧
          FreedMap env p.L p.st w.st p.rs (s.regs.read 0) (s.regs.read 1)) :=
  nf_of_free (fun k hk => let h := hj k hk; hfree_of h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)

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

theorem c_hi32_lo : ∀ sc, sc < 7 →
    ConditionHolds .HI (fsub32 (BitVec.setWidth 64 (BitVec.ofNat 32 sc - BitVec.setWidth 32 0x007#12)) 31#64)
      = true := by decide

theorem zF_page52 {g : GroupDesc} (hli : g.lastIdx < 32) (hsc : g.sc < 64) (hfr : g.freeable = true)
    (hmp : g.mapPages < 2 ^ 40) :
    (Q812C.zF g &&& 0xfffffffffffff000#64).toNat = g.mapPages * 4096 := by
  have hp := Q812C.toNat_pack g.lastIdx g.sc (g.mapPages % 2 ^ 52) (by omega)
  rw [← pack_mod] at hp
  have e : Q812C.zF g = packMetaFlags g.lastIdx true g.sc g.mapPages := by
    unfold Q812C.zF; rw [hfr]
  rw [Q812C.toNat_page, e, hp]
  omega

section
variable {s : Bool → State} {k : State → State} {Q : (Bool → State) → Prop}
  {E : Bool → State} {SP : BitVec 64} {O : Bool → LinuxOsState}

/-- `0x100b4f4`–`0x100b538` with `maplen != 0` and `seq != 255`. -/
theorem seqRun {g : GroupDesc} {M : BitVec 64} {q : BitVec 8} {S : Bool → State} {m : Bool → Memory}
    {v : Bool → BitVec 5 → BitVec 64} {ps : Bool → Option PState}
    (hS : ∀ b, SV (E b) (S b) 0x100b4f4#64 SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (hli : g.lastIdx < 32) (hsc : g.sc < 64) (hfr : g.freeable = true) (hmp : 0 < g.mapPages)
    (hmp40 : g.mapPages < 2 ^ 40) (hq255 : q ≠ 255#8)
    (v0 : ∀ b, v b 0#5 = BitVec.ofNat 64 g.sc) (v19 : ∀ b, v b 19#5 = M)
    (hF : ∀ b, (m b).read64 (M + 32#64) = Q812C.zF g ∧ (m b).canRead (M + 32#64) 8 = true)
    (hq : ∀ b, BytesAt (m b) (mallocCtxAddr + 0x390#64) [q])
    (hrec : 7 ≤ g.sc → g.sc ≤ 38 → ∀ b, Q772.RwN (m b) (mallocCtxAddr + BitVec.ofNat 64 (0x350 + (g.sc - 7))) 1)
    (H : ∀ T : Bool → State, (∀ b, ∃ w : BitVec 5 → BitVec 64,
      SV (E b) (T b) 0x100b538#64 SP (mSeq (m b) q g.sc) w none (O b) ∧
      w 19#5 = M ∧ w 20#5 = 0x1011000#64 ∧ ∀ j : BitVec 5, 21 ≤ j.toNat → w j = v b j) → TR k s T Q) :
    TR k s S Q := by
  have hpg := zF_page52 hli hsc hfr hmp40
  have hpg0 : Q812C.zF g &&& 0xfffffffffffff000#64 ≠ 0#64 := fun h0 => by
    rw [h0] at hpg; simp at hpg; omega
  have hqlt := q.isLt
  have hqne : q.toNat ≠ 255 := fun h => hq255 (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
  -- the kept registers
  have fin : ∀ (T' : Bool → State) (w : Bool → BitVec 5 → BitVec 64),
      (∀ b, SV (E b) (T' b) 0x100b538#64 SP (mSeq (m b) q g.sc) (w b) none (O b)) →
      (∀ b j, j ≠ 0#5 → j ≠ 1#5 → j ≠ 2#5 → j ≠ 20#5 → w b j = v b j) →
      (∀ b, w b 20#5 = 0x1011000#64) → TR k s T' Q := by
    intro T' w hT' hw h20
    refine H T' (fun b => ⟨w b, hT' b,
      (hw b 19#5 (by decide) (by decide) (by decide) (by decide)).trans (v19 b), h20 b, fun j h21 => ?_⟩)
    have : ∀ c : BitVec 5, c.toNat < 21 → j ≠ c := by rintro c hc rfl; omega
    exact hw b j (this _ (by decide)) (this _ (by decide)) (this _ (by decide)) (this _ (by decide))
  -- ldr x1, [x19, #32]
  refine Q812CF4.sLd hS hlt 0xa4f4 .W64 .X64 1#5 (.Offset (.gpr 19#5) 0x20#64) (M + 32#64)
    (fun _ => Q812C.zF g) rfl (fun b => by simp [(hS b).regs, v19]) (fun b => (hF b).2)
    (fun b => by simp [(hF b).1]) (fun T1 hT1 => ?_)
  -- ands x1, x1, #~0xfff; b.eq (not taken)
  refine stRF hT1 hlt 0xa4f8 (.logicalImm .W64 .ANDS (.gpr 1#5) (.gpr 1#5) 0xfffffffffffff000#64)
    0x100b4fc#64 1#5 (fun _ => Q812C.zF g &&& 0xfffffffffffff000#64)
    (fun _ => flog (Q812C.zF g &&& 0xfffffffffffff000#64)) rfl
    (fun b => by simp [(hT1 b).regs, (hT1 b).pc, flog]) (fun T2 hT2 => ?_)
  refine Q812CF4.sBc hT2 hlt 0xa4fc .EQ 0x128#64 0x100b500#64 rfl
    (by rw [Q812C.c_eq_log, decide_eq_false hpg0]; rfl) (fun T3 hT3 => ?_)
  -- adrp x20; add x2, x20, #0x218; ldrb w1, [x2, #0x390]
  refine stR_q837l hT3 hlt 0xa500 (.adr true (.gpr 20#5) 0x6000#64) 0x100b504#64 20#5
    (fun _ => 0x1011000#64) rfl (fun b => by rw [x_adrp _ _ _ rfl, (hT3 b).pc]; rfl) (fun T4 hT4 => ?_)
  refine stR_q837l hT4 hlt 0xa504 (.addSubImm .W64 .ADD (.gpr 2#5) (.gpr 20#5) 0x218#12 false) 0x100b508#64 2#5
    (fun _ => 0x1011218#64) rfl
    (fun b => by rw [x_addi_q837l _ _ _ _ rfl rfl, (hT4 b).regs, (hT4 b).pc]; simp [upd]) (fun T5 hT5 => ?_)
  have hq8 := fun b => Q812C.u8_read (hq b)
  refine Q812CF4.sLd hT5 hlt 0xa508 .W32 .B8 1#5 (.Offset (.gpr 2#5) 0x390#64) (mallocCtxAddr + 0x390#64)
    (fun _ => BitVec.setWidth 64 q) rfl (fun b => by simp [(hT5 b).regs, mallocCtxAddr])
    (fun b => (hq8 b).2) (fun b => by simp [(hq8 b).1]) (fun T6 hT6 => ?_)
  -- cmp w1, #255; b.eq (not taken)
  refine Q812L2.stF hT6 hlt 0xa50c (.addSubImm .W32 .SUBS .xzr (.gpr 1#5) 0x0ff#12 false) 0x100b510#64
    (fun _ => fsub32 (BitVec.setWidth 64 q) 255#64) rfl
    (fun b => by simp [(hT6 b).regs, (hT6 b).pc, fsub32]) (fun T7 hT7 => ?_)
  have hq32 : (BitVec.setWidth 64 q).setWidth 32 ≠ (255#64 : BitVec 64).setWidth 32 := by
    intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_setWidth] at this
    simp only [BitVec.toNat_ofNat] at this
    omega
  refine Q812CF4.sBc hT7 hlt 0xa510 .EQ 0xec#64 0x100b514#64 rfl
    (by simp only [ConditionHolds, Q812CF4.fsub32_z', decide_eq_false hq32]; rfl) (fun T8 hT8 => ?_)
  -- add w1, w1, #1; strb w1, [x2, #0x390]
  have e1 : BitVec.setWidth 64 q = BitVec.ofNat 64 q.toNat := by
    apply BitVec.eq_of_toNat_eq; simp
  refine stR_q837l hT8 hlt 0xa514 (.addSubImm .W32 .ADD (.gpr 1#5) (.gpr 1#5) 0x001#12 false) 0x100b518#64 1#5
    (fun _ => BitVec.ofNat 64 (q.toNat + 1)) rfl
    (fun b => by
      rw [k_add32n _ 1#5 1#5 _ q.toNat 1 (by rw [(hT8 b).regs]; simp only [upd, if_pos rfl]; exact e1)
        (by omega) rfl rfl rfl, (hT8 b).pc]; rfl) (fun T9 hT9 => ?_)
  have hw1 : ∀ b, Q772.RwN (m b) (mallocCtxAddr + 0x390#64) 1 := fun b => Q812C.rwN_of (hq b) 1 (by simp)
  refine Q812CF4.sSt_q837l hT9 hlt 0xa518 .B8 (.gpr 1#5) (.Offset (.gpr 2#5) 0x390#64) (mallocCtxAddr + 0x390#64)
    (fun _ => BitVec.ofNat 64 (q.toNat + 1)) rfl
    (fun b => by simp [(hT9 b).regs, mallocCtxAddr]) (fun b => hw1 b)
    (fun b => by simp [(hT9 b).regs])
    (fun b => Q772.code_write8 _ (hT9 b).code (by have := hw1 b 0 (by decide); simpa using this))
    (fun T10 hT10 => ?_)
  by_cases h7 : 7 ≤ g.sc
  · refine stR_q837l hT10 hlt 0xa51c (.addSubImm .W32 .SUB (.gpr 0#5) (.gpr 0#5) 0x007#12 false) 0x100b520#64 0#5
      (fun _ => BitVec.ofNat 64 (g.sc - 7)) rfl
      (fun b => by
        rw [k_sub32n _ 0#5 0#5 _ g.sc 7 (by rw [(hT10 b).regs]; simp [upd, v0 b]) h7 (by omega) rfl rfl rfl,
          (hT10 b).pc]; rfl) (fun T11 hT11 => ?_)
    refine Q812L2.stF hT11 hlt 0xa520 (.addSubImm .W32 .SUBS .xzr (.gpr 0#5) 0x01f#12 false) 0x100b524#64
      (fun _ => fsub32 (BitVec.ofNat 64 (g.sc - 7)) 31#64) rfl
      (fun b => by simp [(hT11 b).regs, (hT11 b).pc, fsub32]) (fun T12 hT12 => ?_)
    by_cases h38 : g.sc ≤ 38
    · refine Q812CF4.sBc hT12 hlt 0xa524 .HI 0x14#64 0x100b528#64 rfl
        (by rw [Q812C.c_hi32 _ _ (by simp; omega) (by decide),
          decide_eq_false (show ¬ (31#64 : BitVec 64).toNat < (BitVec.ofNat 64 (g.sc - 7)).toNat by
            simp; omega)]; rfl) (fun T13 hT13 => ?_)
      refine stR_q837l hT13 hlt 0xa528 (.addSubImm .W64 .ADD (.gpr 1#5) (.gpr 20#5) 0x218#12 false) 0x100b52c#64
        1#5 (fun _ => 0x1011218#64) rfl
        (fun b => by rw [x_addi_q837l _ _ _ _ rfl rfl, (hT13 b).regs, (hT13 b).pc]; simp [upd]) (fun T14 hT14 => ?_)
      refine stR_q837l hT14 hlt 0xa52c (.addSubExt .W64 .ADD (.gpr 0#5) (.gpr 1#5) (.gpr 0#5) .SXTW 0) 0x100b530#64
        0#5 (fun _ => 0x1011218#64 + BitVec.ofNat 64 (g.sc - 7)) rfl
        (fun b => by
          simp [(hT14 b).regs, (hT14 b).pc, Q812W2.addWC_add]
          rw [Q812C.se32 _ (by omega)]) (fun T15 hT15 => ?_)
      refine Q812CF4.sLd hT15 hlt 0xa530 .W32 .B8 1#5 (.Offset (.gpr 1#5) 0x390#64) (mallocCtxAddr + 0x390#64)
        (fun _ => BitVec.ofNat 64 (q.toNat + 1)) rfl (fun b => by simp [(hT15 b).regs, mallocCtxAddr])
        (fun b => Q772.canRead_rw (Q772.rwN_write8 _ _ (hw1 b)))
        (fun b => by
          simp [Mem.writeSized, Q772.read8_write8]
          apply BitVec.eq_of_toNat_eq; simp; omega) (fun T16 hT16 => ?_)
      have hw2 := hrec h7 h38
      refine Q812CF4.sSt_q837l hT16 hlt 0xa534 .B8 (.gpr 1#5) (.Offset (.gpr 0#5) 0x350#64)
        (mallocCtxAddr + BitVec.ofNat 64 (0x350 + (g.sc - 7))) (fun _ => BitVec.ofNat 64 (q.toNat + 1)) rfl
        (fun b => by
          simp [(hT16 b).regs, mallocCtxAddr]
          apply BitVec.eq_of_toNat_eq; simp; omega)
        (fun b => Q772.rwN_write8 _ _ (hw2 b))
        (fun b => by simp [(hT16 b).regs])
        (fun b => Q772.code_write8 _ (hT16 b).code (by
          have := Q772.rwN_write8 (mallocCtxAddr + 0x390#64) ((BitVec.ofNat 64 (q.toNat + 1)).setWidth 8) (hw2 b) 0
            (by decide); simpa [Mem.writeSized] using this))
        (fun T17 hT17 => ?_)
      have em : ∀ b, mSeq (m b) q g.sc = ((m b).writeSized .B8 (mallocCtxAddr + 0x390#64)
          (BitVec.ofNat 64 (q.toNat + 1))).writeSized .B8 (mallocCtxAddr + BitVec.ofNat 64 (0x350 + (g.sc - 7)))
          (BitVec.ofNat 64 (q.toNat + 1)) := fun b => by unfold mSeq; rw [if_pos ⟨h7, h38⟩]
      exact fin T17 _ (fun b => by rw [em b]; exact (hT17 b).weak)
        (fun b j a0 a1 a2 a20 => by simp [upd, a0, a1, a2, a20]) (fun b => by simp [upd])
    · refine Q812CF4.sBc hT12 hlt 0xa524 .HI 0x14#64 0x100b538#64 rfl
        (by rw [Q812C.c_hi32 _ _ (by simp; omega) (by decide),
          decide_eq_true (show (31#64 : BitVec 64).toNat < (BitVec.ofNat 64 (g.sc - 7)).toNat by
            simp; omega)]; rfl) (fun T13 hT13 => ?_)
      have em : ∀ b, mSeq (m b) q g.sc = (m b).writeSized .B8 (mallocCtxAddr + 0x390#64)
          (BitVec.ofNat 64 (q.toNat + 1)) := fun b => by unfold mSeq; rw [if_neg (fun h => h38 h.2)]
      exact fin T13 _ (fun b => by rw [em b]; exact (hT13 b).weak)
        (fun b j a0 a1 a2 a20 => by simp [upd, a0, a1, a2, a20]) (fun b => by simp [upd])
  · refine stR_q837l hT10 hlt 0xa51c (.addSubImm .W32 .SUB (.gpr 0#5) (.gpr 0#5) 0x007#12 false) 0x100b520#64 0#5
      (fun _ => BitVec.setWidth 64 (BitVec.ofNat 32 g.sc - BitVec.setWidth 32 0x007#12)) rfl
      (fun b => by
        rw [k_sub32 _ 0#5 0#5 _ (BitVec.ofNat 32 g.sc) (by
          rw [(hT10 b).regs]; simp only [upd]; simp [v0 b]; apply BitVec.eq_of_toNat_eq; simp; omega) rfl rfl,
          (hT10 b).pc]; rfl)
      (fun T11 hT11 => ?_)
    refine Q812L2.stF hT11 hlt 0xa520 (.addSubImm .W32 .SUBS .xzr (.gpr 0#5) 0x01f#12 false) 0x100b524#64
      (fun _ => fsub32 (BitVec.setWidth 64 (BitVec.ofNat 32 g.sc - BitVec.setWidth 32 0x007#12)) 31#64) rfl
      (fun b => by simp [(hT11 b).regs, (hT11 b).pc, fsub32]) (fun T12 hT12 => ?_)
    refine Q812CF4.sBc hT12 hlt 0xa524 .HI 0x14#64 0x100b538#64 rfl
      (by rw [c_hi32_lo g.sc (by omega)]; rfl) (fun T13 hT13 => ?_)
    have em : ∀ b, mSeq (m b) q g.sc = (m b).writeSized .B8 (mallocCtxAddr + 0x390#64)
        (BitVec.ofNat 64 (q.toNat + 1)) := fun b => by unfold mSeq; rw [if_neg (fun h => h7 h.1)]
    exact fin T13 _ (fun b => by rw [em b]; exact (hT13 b).weak)
      (fun b j a0 a1 a2 a20 => by simp [upd, a0, a1, a2, a20]) (fun b => by simp [upd])

end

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

section
variable {s : Bool → State} {k : State → State} {Q : (Bool → State) → Prop}
  {E : Bool → State} {SP : BitVec 64} {O : Bool → LinuxOsState}

/-- `0x100b538`–`0x100b7b0`: mapinfo and `free_meta`. -/
theorem metaRun {M G F H P H' : BitVec 64} {S : Bool → State} {m : Bool → Memory}
    {v : Bool → BitVec 5 → BitVec 64} {ps : Bool → Option PState}
    (hS : ∀ b, SV (E b) (S b) 0x100b538#64 SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (v19 : ∀ b, v b 19#5 = M) (v20 : ∀ b, v b 20#5 = 0x1011000#64)
    (hF : ∀ b, (m b).read64 (M + 0x20#64) = F ∧ (m b).canRead (M + 0x20#64) 8 = true)
    (hG : ∀ b, (m b).read64 (M + 0x10#64) = G ∧ (m b).canRead (M + 0x10#64) 8 = true)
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
      w 0#5 = G ∧ w 1#5 = F &&& 0xfffffffffffff000#64 ∧ w 19#5 = M ∧ w 20#5 = 0x1011218#64 ∧
      ∀ j : BitVec 5, 21 ≤ j.toNat → w j = v b j) → TR k s T Q) :
    TR k s S Q := by
  have fin : ∀ (T' : Bool → State) (w : Bool → BitVec 5 → BitVec 64),
      (∀ b, SV (E b) (T' b) 0x100b7b0#64 SP (fqM (m b) M H P H') (w b) none (O b)) →
      (∀ b j, j ≠ 0#5 → j ≠ 1#5 → j ≠ 2#5 → j ≠ 20#5 → w b j = v b j) →
      (∀ b, w b 0#5 = G) → (∀ b, w b 1#5 = F &&& 0xfffffffffffff000#64) →
      (∀ b, w b 20#5 = 0x1011218#64) → TR k s T' Q := by
    intro T' w hT' hw h0 h1 h20
    refine Hk T' (fun b => ⟨w b, hT' b, h0 b, h1 b,
      (hw b 19#5 (by decide) (by decide) (by decide) (by decide)).trans (v19 b), h20 b, fun j h21 => ?_⟩)
    have : ∀ c : BitVec 5, c.toNat < 21 → j ≠ c := by rintro c hc rfl; omega
    exact hw b j (this _ (by decide)) (this _ (by decide)) (this _ (by decide)) (this _ (by decide))
  -- ldr x1, [x19, #0x20]; ldr x0, [x19, #0x10]
  refine Q812CF4.sLd hS hlt 0xa538 .W64 .X64 1#5 (.Offset (.gpr 19#5) 0x20#64) (M + 0x20#64)
    (fun _ => F) rfl (fun b => by simp [(hS b).regs, v19]) (fun b => (hF b).2)
    (fun b => by simp [(hF b).1]) (fun T1 hT1 => ?_)
  refine Q812CF4.sLd hT1 hlt 0xa53c .W64 .X64 0#5 (.Offset (.gpr 19#5) 0x10#64) (M + 0x10#64)
    (fun _ => G) rfl (fun b => by simp [(hT1 b).regs, v19]) (fun b => (hG b).2)
    (fun b => by simp [(hG b).1]) (fun T2 hT2 => ?_)
  -- and x1, x1, #~0xfff; add x20, x20, #0x218
  refine stR_q837l hT2 hlt 0xa540 (.logicalImm .W64 .AND (.gpr 1#5) (.gpr 1#5) 0xfffffffffffff000#64)
    0x100b544#64 1#5 (fun _ => F &&& 0xfffffffffffff000#64) rfl
    (fun b => by simp [(hT2 b).regs, (hT2 b).pc]) (fun T3 hT3 => ?_)
  refine stR_q837l hT3 hlt 0xa544 (.addSubImm .W64 .ADD (.gpr 20#5) (.gpr 20#5) 0x218#12 false) 0x100b548#64 20#5
    (fun _ => 0x1011218#64) rfl
    (fun b => by rw [x_addi_q837l _ _ _ _ rfl rfl, (hT3 b).regs, (hT3 b).pc]; simp [upd, v20 b]) (fun T4 hT4 => ?_)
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
      (upd (upd (upd (upd (upd (v b) 1#5 F) 0#5 G) 1#5 (F &&& 0xfffffffffffff000#64)) 20#5 0x1011218#64)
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
      (fun b j a0 a1 a2 a20 => by simp [upd, a0, a1, a2, a20]) (fun b => by simp [upd])
      (fun b => by simp [upd]) (fun b => by simp [upd])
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
        (upd (upd (upd (upd (upd (v b) 1#5 F) 0#5 G) 1#5 (F &&& 0xfffffffffffff000#64)) 20#5 0x1011218#64)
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
        (upd (upd (upd (upd (upd (upd (v b) 1#5 F) 0#5 G) 1#5 (F &&& 0xfffffffffffff000#64)) 20#5
          0x1011218#64) 2#5 H) 2#5 P) (ps b) (O b) := hT13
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
      (fun b j a0 a1 a2 a20 => by simp [upd, a0, a1, a2, a20]) (fun b => by simp [upd])
      (fun b => by simp [upd]) (fun b => by simp [upd])

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_K9
/-!
# q812 `nontrivial_free` (Brief S): the free path's return, `0x100b7b0` to `QN`

`freeEpi`: from `0x100b7b0` with the mapinfo in `x0`/`x1` (the same in both runs), the prologue's
frame in place and any final memory `m`, the epilogue and `ret` reach the contract's stop `QN`,
given the postcondition's pure and representation clauses for any state whose memory is `m`
(`FreedMap` with base `x0` and length `x1`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812C (TR rd_wr upd)
open Q812L2

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {k : State → State}

theorem freeEpi (c : NC env p s) {E S : Bool → State} {m : Bool → Memory}
    {u : Bool → BitVec 5 → BitVec 64} {X0 X1 : BitVec 64}
    {A : Bool → BitVec 64 → Prop} (w : MOut)
    (hE : ∀ b, (E b).vregs = (s b).vregs ∧ (E b).tpidrEl0 = (s b).tpidrEl0 ∧ (E b).fpsr = (s b).fpsr)
    (hEx : (E false).exclFails = (E true).exclFails)
    (hS : ∀ b, SV (E b) (S b) 0x100b7b0#64 ((s false).sp + 0xffffffffffffffe0#64) (m b) (u b) none
      (s b).os)
    (h32 : 0x20 ≤ (s false).sp.toNat)
    (h0 : ∀ b, u b 0#5 = X0) (h1 : ∀ b, u b 1#5 = X1)
    (hv : ∀ b (j : BitVec 5), 21 ≤ j.toNat → j ≠ 29#5 → u b j = (s b).regs.read j)
    (hfr : ∀ b o, o + 8 ≤ 0x20 →
      Q772.RwN (m b) ((s false).sp + 0xffffffffffffffe0#64 + BitVec.ofNat 64 o) 8)
    (hf0 : ∀ b, (m b).read64 ((s false).sp + 0xffffffffffffffe0#64) = (s b).regs.read 29)
    (hf8 : ∀ b, (m b).read64 ((s false).sp + 0xffffffffffffffe0#64 + 8#64) = (s b).regs.read 30)
    (hf16 : ∀ b, (m b).read64 ((s false).sp + 0xffffffffffffffe0#64 + 0x10#64) = (s b).regs.read 19)
    (hf24 : ∀ b, (m b).read64 ((s false).sp + 0xffffffffffffffe0#64 + 0x10#64 + 8#64) =
      (s b).regs.read 20)
    (hW : ∀ b, Q772.Wrote (A b) (s b).mem (m b))
    (hA : ∀ b a, A b a → MFp p.L p.st p.rs p.fl p.stackLo (s b) a ∧ IsRw (s b).mem a ∧
      ¬ FrozenStatic a ∧ ¬ InGot a)
    (hML : ∀ a, ¬ (nSecOut p (s false)).mem a → (m false).read8 a = (m true).read8 a)
    (hrs : w.rs = p.rs)
    (hP : ∀ b (v : State), v.mem = m b → v.os = (s b).os → v.tpidrEl0 = (s b).tpidrEl0 →
      StateInv w.st ∧ AvailNotLazy v w.st ∧ MExtraInv w.st ∧ NoEmptyTrimmed w.st ∧
      MBody env p.L w.st p.rs p.fl v ∧ FreedMap env p.L p.st w.st p.rs X0 X1) :
    TR k s S (QN env p s) := by
  have hlt := c.hlt h32
  have e0 : (s false).sp + 0xffffffffffffffe0#64 + BitVec.ofNat 64 0 =
      (s false).sp + 0xffffffffffffffe0#64 := by simp
  have hY : ∀ b, (m b).read64 ((s false).sp + 0xffffffffffffffe0#64 + 8#64) = (s false).regs.read 30 :=
    fun b => by rw [hf8 b, c.x30 b]
  refine epiN (Y := (s false).regs.read 30) hS (B_add _) hlt (fun b => c.sp b)
    (B_al h32 (by have := c.al false; exact this)) (fun b => c.ra_ne b _ (by decide) (by decide))
    hfr hY (fun T4 hT4 => ?_)
  have hT5 : ∀ b, SV (E b) (T4 b) ((s b).regs.read 30) (s b).sp (m b)
      (upd (upd (upd (upd (u b) 19#5 ((m b).read64 ((s false).sp + 0xffffffffffffffe0#64 + 0x10#64)))
        20#5 ((m b).read64 ((s false).sp + 0xffffffffffffffe0#64 + 0x10#64 + 8#64))) 29#5
        ((m b).read64 ((s false).sp + 0xffffffffffffffe0#64))) 30#5 ((s false).regs.read 30))
      none (s b).os :=
    fun b => ((hT4 b).cast_q837l (c.x30 b).symm (c.sp b).symm rfl (fun _ => rfl))
  have hQ : QN env p s T4 := by
   refine finalN c w (E := E) (A := A) hE hEx hT5 (fun b j hj => ?_) (by simp [upd, h0])
    (by simp [upd, h1]) hW hA hML hrs (fun b => ?_)
   · by_cases j30 : j = 30#5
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
     exact hv b j h21 j29
   · have hp := hP b (T4 b) (hT5 b).mem (hT5 b).os ((hT5 b).tp.trans (hE b).2.1)
     simpa [upd, h0, h1] using hp
  exact Arm64Ct.treach_done (fun b => Or.inl (hQ.1 b)) hQ

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_K10
/-!
# q812 `nontrivial_free` (Brief S): `free_group`'s usage update, `0x100b3dc`–`0x100b4f4`

`usageRun`: `ctx.usage_by_class[sc] -= last_idx + 1` (`nop; adr x20, ctx; ...; str; b`), from the
join point `0x100b3dc` with `x8 = sc`, `w6 = last_idx`, to the mapping test at `0x100b4f4`, generic
in the memory.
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

theorem addWC_sub' (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).1 = x - y := by
  show ((1#65 + ((~~~y).zeroExtend 65 + x.zeroExtend 65)).truncate 64) = x - y
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  have := y.isLt
  simp [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_not]
  omega

section
variable {s : Bool → State} {k : State → State} {Q : (Bool → State) → Prop}
  {E : Bool → State} {SP : BitVec 64} {O : Bool → LinuxOsState}

theorem usageRun {sc li : Nat} {U : BitVec 64} {S : Bool → State} {m : Bool → Memory}
    {v : Bool → BitVec 5 → BitVec 64} {ps : Bool → Option PState}
    (hS : ∀ b, SV (E b) (S b) 0x100b3dc#64 SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (hsc : sc < 48) (hli : li < 32)
    (v8 : ∀ b, v b 8#5 = BitVec.ofNat 64 sc)
    (v6 : ∀ b, v b 6#5 = BitVec.setWidth 64 (BitVec.ofNat 32 li))
    (hU : ∀ b, (m b).read64 (usageA sc) = U ∧ (m b).canRead (usageA sc) 8 = true)
    (rU : ∀ b, Q772.RwN (m b) (usageA sc) 8)
    (H : ∀ T : Bool → State, (∀ b, ∃ w : BitVec 5 → BitVec 64,
      SV (E b) (T b) 0x100b4f4#64 SP ((m b).write64 (usageA sc) (U - BitVec.ofNat 64 (li + 1))) w
        (ps b) (O b) ∧ w 20#5 = 0x1011218#64 ∧
      ∀ j : BitVec 5, j ≠ 1#5 → j ≠ 2#5 → j ≠ 6#5 → j ≠ 20#5 → w j = v b j) → TR k s T Q) :
    TR k s S Q := by
  refine stJ_q837l hS hlt 0xa3dc .nop 0x100b3e0#64 rfl (fun b => by rw [x_nop, (hS b).pc]; rfl)
    (fun T1 hT1 => ?_)
  refine stR_q837l hT1 hlt 0xa3e0 (.adr false (.gpr 20#5) 0x5e38#64) 0x100b3e4#64 20#5
    (fun _ => 0x1011218#64) rfl (fun b => by rw [x_adr _ _ _ rfl, (hT1 b).pc]; rfl) (fun T2 hT2 => ?_)
  refine stR_q837l hT2 hlt 0xa3e4 (.addSubImm .W64 .ADD (.gpr 2#5) (.gpr 8#5) 0x03a#12 false) 0x100b3e8#64
    2#5 (fun _ => BitVec.ofNat 64 (sc + 58)) rfl
    (fun b => by
      rw [x_addi_q837l _ _ _ _ rfl rfl, (hT2 b).regs, (hT2 b).pc]
      simp [upd, v8 b]; congr 1; apply BitVec.eq_of_toNat_eq; simp) (fun T3 hT3 => ?_)
  have e6 : ∀ b, v b 6#5 = BitVec.ofNat 64 li := fun b => by
    rw [v6 b]; apply BitVec.eq_of_toNat_eq; simp; omega
  refine stR_q837l hT3 hlt 0xa3e8 (.addSubImm .W32 .ADD (.gpr 6#5) (.gpr 6#5) 0x001#12 false) 0x100b3ec#64
    6#5 (fun _ => BitVec.ofNat 64 (li + 1)) rfl
    (fun b => by
      rw [k_add32n _ 6#5 6#5 _ li 1 (by rw [(hT3 b).regs]; simp [upd]; exact e6 b) (by omega)
        rfl rfl rfl, (hT3 b).pc]; rfl) (fun T4 hT4 => ?_)
  refine Q812CF4.sLd hT4 hlt 0xa3ec .W64 .X64 1#5 (.RegOffset (.gpr 20#5) (.gpr 2#5) .UXTX 3)
    (usageA sc) (fun _ => U) rfl
    (fun b => by
      simp [(hT4 b).regs, usageA, mallocCtxAddr]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega)
    (fun b => (hU b).2) (fun b => by simp [(hU b).1]) (fun T5 hT5 => ?_)
  refine stR_q837l hT5 hlt 0xa3f0 (.addSubExt .W64 .SUB (.gpr 1#5) (.gpr 1#5) (.gpr 6#5) .SXTW 0) 0x100b3f4#64
    1#5 (fun _ => U - BitVec.ofNat 64 (li + 1)) rfl
    (fun b => by
      simp [(hT5 b).regs, (hT5 b).pc, addWC_sub']
      rw [Q812C.se32 _ (by omega)]) (fun T6 hT6 => ?_)
  refine Q812CF4.sSt_q837l hT6 hlt 0xa3f4 .X64 (.gpr 1#5) (.RegOffset (.gpr 20#5) (.gpr 2#5) .UXTX 3)
    (usageA sc) (fun _ => U - BitVec.ofNat 64 (li + 1)) rfl
    (fun b => by
      simp [(hT6 b).regs, usageA, mallocCtxAddr]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega)
    (fun b => rU b) (fun b => by simp [(hT6 b).regs, upd])
    (fun b => Q772.code_write64_q837l _ (hT6 b).code (rU b)) (fun T7 hT7 => ?_)
  refine stJ_q837l hT7 hlt 0xa3f8 (.b 0xfc#64) 0x100b4f4#64 rfl
    (fun b => by rw [k_x_b, (hT7 b).pc]; rfl) (fun T8 hT8 => ?_)
  refine H T8 (fun b => ⟨_, hT8 b, by simp [upd], fun j j1 j2 j6 j20 => ?_⟩)
  simp [upd, j1, j2, j6, j20]
end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_K11
/-!
# q812 `nontrivial_free` (Brief S): `step_seq` with the wrap, and `record_seq`

`recRun`: `record_seq(sc)` from `0x100b51c` (`unmap_seq[sc-7] = seq` for `7 ≤ sc ≤ 38`), generic in
the memory and the `seq` byte. `wrapLoop`: the loop `0x100b608`–`0x100b610` zeroing `unmap_seq`
(the copy of `Q812CI.seqLoop` at this address). `seqWrap`: `0x100b4f4`–`0x100b538` for a group with
its own mapping and `seq = 255`: `unmap_seq` zeroed, `seq = 1`, then `record_seq`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812C (TR rd_wr upd fsub32 fsub64 flog)
open Q812L2
open Q812CI (zz zz_wrote upd_upd sStP)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

section
variable {s : Bool → State} {k : State → State} {Q : (Bool → State) → Prop}
  {E : Bool → State} {SP : BitVec 64} {O : Bool → LinuxOsState}

/-- `0x100b51c`–`0x100b538`: `record_seq(sc)`. -/
theorem recRun {sc : Nat} {Y : BitVec 8} {S : Bool → State} {m : Bool → Memory}
    {v : Bool → BitVec 5 → BitVec 64} {ps : Bool → Option PState}
    (hS : ∀ b, SV (E b) (S b) 0x100b51c#64 SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (hsc : sc < 64)
    (v0 : ∀ b, v b 0#5 = BitVec.ofNat 64 sc) (v20 : ∀ b, v b 20#5 = 0x1011000#64)
    (hY : ∀ b, (m b).read8 (mallocCtxAddr + 0x390#64) = Y ∧ (m b).canRead (mallocCtxAddr + 0x390#64) 1 = true)
    (hrec : 7 ≤ sc → sc ≤ 38 → ∀ b, Q772.RwN (m b) (mallocCtxAddr + BitVec.ofNat 64 (0x350 + (sc - 7))) 1)
    (H : ∀ T : Bool → State, (∀ b, ∃ w : BitVec 5 → BitVec 64,
      SV (E b) (T b) 0x100b538#64 SP (mRec (m b) sc Y) w none (O b) ∧
      ∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → w j = v b j) → TR k s T Q) :
    TR k s S Q := by
  have fin : ∀ (T' : Bool → State) (w : Bool → BitVec 5 → BitVec 64),
      (∀ b, SV (E b) (T' b) 0x100b538#64 SP (mRec (m b) sc Y) (w b) none (O b)) →
      (∀ b j, j ≠ 0#5 → j ≠ 1#5 → w b j = v b j) → TR k s T' Q := fun T' w hT' hw =>
    H T' (fun b => ⟨w b, hT' b, hw b⟩)
  by_cases h7 : 7 ≤ sc
  · refine stR_q837l hS hlt 0xa51c (.addSubImm .W32 .SUB (.gpr 0#5) (.gpr 0#5) 0x007#12 false) 0x100b520#64 0#5
      (fun _ => BitVec.ofNat 64 (sc - 7)) rfl
      (fun b => by
        rw [k_sub32n _ 0#5 0#5 _ sc 7 (by rw [(hS b).regs]; simp [upd, v0 b]) h7 (by omega) rfl rfl rfl,
          (hS b).pc]; rfl) (fun T11 hT11 => ?_)
    refine Q812L2.stF hT11 hlt 0xa520 (.addSubImm .W32 .SUBS .xzr (.gpr 0#5) 0x01f#12 false) 0x100b524#64
      (fun _ => fsub32 (BitVec.ofNat 64 (sc - 7)) 31#64) rfl
      (fun b => by simp [(hT11 b).regs, (hT11 b).pc, fsub32]) (fun T12 hT12 => ?_)
    by_cases h38 : sc ≤ 38
    · refine Q812CF4.sBc hT12 hlt 0xa524 .HI 0x14#64 0x100b528#64 rfl
        (by rw [Q812C.c_hi32 _ _ (by simp; omega) (by decide),
          decide_eq_false (show ¬ (31#64 : BitVec 64).toNat < (BitVec.ofNat 64 (sc - 7)).toNat by
            simp; omega)]; rfl) (fun T13 hT13 => ?_)
      refine stR_q837l hT13 hlt 0xa528 (.addSubImm .W64 .ADD (.gpr 1#5) (.gpr 20#5) 0x218#12 false) 0x100b52c#64
        1#5 (fun _ => 0x1011218#64) rfl
        (fun b => by rw [x_addi_q837l _ _ _ _ rfl rfl, (hT13 b).regs, (hT13 b).pc]; simp [upd, v20 b])
        (fun T14 hT14 => ?_)
      refine stR_q837l hT14 hlt 0xa52c (.addSubExt .W64 .ADD (.gpr 0#5) (.gpr 1#5) (.gpr 0#5) .SXTW 0) 0x100b530#64
        0#5 (fun _ => 0x1011218#64 + BitVec.ofNat 64 (sc - 7)) rfl
        (fun b => by
          simp [(hT14 b).regs, (hT14 b).pc, Q812W2.addWC_add]
          rw [Q812C.se32 _ (by omega)]) (fun T15 hT15 => ?_)
      refine Q812CF4.sLd hT15 hlt 0xa530 .W32 .B8 1#5 (.Offset (.gpr 1#5) 0x390#64) (mallocCtxAddr + 0x390#64)
        (fun _ => BitVec.setWidth 64 Y) rfl (fun b => by simp [(hT15 b).regs, mallocCtxAddr])
        (fun b => (hY b).2) (fun b => by simp [(hY b).1]) (fun T16 hT16 => ?_)
      have hw2 := hrec h7 h38
      refine Q812CF4.sSt_q837l hT16 hlt 0xa534 .B8 (.gpr 1#5) (.Offset (.gpr 0#5) 0x350#64)
        (mallocCtxAddr + BitVec.ofNat 64 (0x350 + (sc - 7))) (fun _ => BitVec.setWidth 64 Y) rfl
        (fun b => by
          simp [(hT16 b).regs, mallocCtxAddr]
          apply BitVec.eq_of_toNat_eq; simp; omega)
        (fun b => hw2 b)
        (fun b => by simp [(hT16 b).regs])
        (fun b => Q772.code_write8 _ (hT16 b).code (by
          have := hw2 b 0 (by decide); simpa using this))
        (fun T17 hT17 => ?_)
      have em : ∀ b, mRec (m b) sc Y = (m b).writeSized .B8
          (mallocCtxAddr + BitVec.ofNat 64 (0x350 + (sc - 7))) (BitVec.setWidth 64 Y) := fun b => by
        unfold mRec; rw [if_pos ⟨h7, h38⟩]
      exact fin T17 _ (fun b => by rw [em b]; exact (hT17 b).weak)
        (fun b j a0 a1 => by simp [upd, a0, a1])
    · refine Q812CF4.sBc hT12 hlt 0xa524 .HI 0x14#64 0x100b538#64 rfl
        (by rw [Q812C.c_hi32 _ _ (by simp; omega) (by decide),
          decide_eq_true (show (31#64 : BitVec 64).toNat < (BitVec.ofNat 64 (sc - 7)).toNat by
            simp; omega)]; rfl) (fun T13 hT13 => ?_)
      have em : ∀ b, mRec (m b) sc Y = m b := fun b => by unfold mRec; rw [if_neg (fun h => h38 h.2)]
      exact fin T13 _ (fun b => by rw [em b]; exact (hT13 b).weak)
        (fun b j a0 a1 => by simp [upd, a0, a1])
  · refine stR_q837l hS hlt 0xa51c (.addSubImm .W32 .SUB (.gpr 0#5) (.gpr 0#5) 0x007#12 false) 0x100b520#64 0#5
      (fun _ => BitVec.setWidth 64 (BitVec.ofNat 32 sc - BitVec.setWidth 32 0x007#12)) rfl
      (fun b => by
        rw [k_sub32 _ 0#5 0#5 _ (BitVec.ofNat 32 sc) (by
          rw [(hS b).regs]; simp [v0 b]; apply BitVec.eq_of_toNat_eq; simp; omega) rfl rfl,
          (hS b).pc]; rfl)
      (fun T11 hT11 => ?_)
    refine Q812L2.stF hT11 hlt 0xa520 (.addSubImm .W32 .SUBS .xzr (.gpr 0#5) 0x01f#12 false) 0x100b524#64
      (fun _ => fsub32 (BitVec.setWidth 64 (BitVec.ofNat 32 sc - BitVec.setWidth 32 0x007#12)) 31#64) rfl
      (fun b => by simp [(hT11 b).regs, (hT11 b).pc, fsub32]) (fun T12 hT12 => ?_)
    refine Q812CF4.sBc hT12 hlt 0xa524 .HI 0x14#64 0x100b538#64 rfl
      (by rw [c_hi32_lo sc (by omega)]; rfl) (fun T13 hT13 => ?_)
    have em : ∀ b, mRec (m b) sc Y = m b := fun b => by unfold mRec; rw [if_neg (fun h => h7 h.1)]
    exact fin T13 _ (fun b => by rw [em b]; exact (hT13 b).weak)
      (fun b j a0 a1 => by simp [upd, a0, a1])

/-- The loop `0x100b608`–`0x100b610` zeroing the 32 bytes from `A` (`Q812CI.seqLoop` here). -/
theorem wrapLoop {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (A : BitVec 64) (hA : A.toNat + 32 < 2 ^ 64)
    (hrw : ∀ b j, j < 32 → IsRw (m b) (A + BitVec.ofNat 64 j)) (hc : ∀ b, Q772.Code (m b))
    (h2 : ∀ b, v b 2#5 = A + 0x20#64)
    (h : ∀ (T : Bool → State) (p : Bool → Option PState),
      (∀ b, SV (E b) (T b) 0x100b614#64 SP (zz (m b) A 32) (upd (v b) 1#5 (A + 0x20#64)) (p b) (O b)) →
      TR k s T Q) :
    ∀ n i, i + n = 32 → 0 < n → ∀ (S : Bool → State) (ps : Bool → Option PState),
      (∀ b, SV (E b) (S b) 0x100b608#64 SP (zz (m b) A i) (upd (v b) 1#5 (A + BitVec.ofNat 64 i)) (ps b) (O b)) →
      TR k s S Q
  | 0, _, _, h0, _, _, _ => absurd h0 (by decide)
  | n + 1, i, hin, _, S, ps, hS => by
    have W := fun b => zz_wrote (m b) A (hrw b) i (by omega)
    refine sStP hS hlt 0xa608 (A + BitVec.ofNat 64 i) rfl (fun b => by simp [upd])
      (fun b => (W b).isRw_q837l (hrw b i (by omega)))
      (fun b => Q812W2.code_wrote (hc b) ((W b).trans_q837l (Q772.Wrote.w8 _ ⟨i, by omega, rfl⟩
        ((W b).isRw_q837l (hrw b i (by omega))))) (fun a ⟨j, hj, e⟩ => e ▸ hrw b j hj))
      (fun T1 h1 => ?_)
    have e1 : A + BitVec.ofNat 64 i + 1#64 = A + BitVec.ofNat 64 (i + 1) := by
      rw [BitVec.add_assoc, BitVec.ofNat_add]
    simp only [upd_upd, e1] at h1
    refine Q812L2.stF h1 hlt 0xa60c (.addSubShift .W64 .SUBS .xzr (.gpr 2#5) (.gpr 1#5) .LSL 0) 0x100b610#64
      (fun _ => (AddWithCarry64 (A + 0x20#64) (~~~(A + BitVec.ofNat 64 (i + 1))) true).2) rfl
      (fun b => by
        rw [Q812Re.x_cmp64 _ _ _ rfl rfl, (h1 b).regs, (h1 b).regs, (h1 b).pc]
        simp only [upd, if_neg (show (2#5 : BitVec 5) ≠ 1#5 by decide), if_pos, h2 b]; rfl)
      (fun T2 h2' => ?_) (hi := fun e => by cases e)
    by_cases hn : n = 0
    · subst hn
      have e32 : A + BitVec.ofNat 64 (i + 1) = A + 0x20#64 := by rw [show i + 1 = 32 by omega]
      refine stJ_q837l h2' hlt 0xa610 (.bCond .NE 0xfffffffffffffff8#64) 0x100b614#64 rfl
        (fun b => by
          rw [Q812R3S.x_bcN _ _ _ (by rw [(h2' b).fl _ rfl, Q812Re.c_ne64, e32]; simp), (h2' b).pc]; rfl)
        (fun T3 h3 => ?_)
      obtain rfl : i = 31 := by omega
      exact h T3 _ h3
    · have hne : A + 0x20#64 ≠ A + BitVec.ofNat 64 (i + 1) := by
        intro e; have := congrArg BitVec.toNat e
        rw [show (0x20#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, toNat_add_ofNat_q837l _ _ (by omega),
          toNat_add_ofNat_q837l _ _ (by omega)] at this
        omega
      refine stJ_q837l h2' hlt 0xa610 (.bCond .NE 0xfffffffffffffff8#64) 0x100b608#64 rfl
        (fun b => by
          have hc' : ConditionHolds .NE (T2 b).pstate = true := by
            rw [(h2' b).fl _ rfl, Q812Re.c_ne64]; simp [hne]
          simp only [execInstPure, hc', if_true, CpuState.setPC, (h2' b).pc]; rfl)
        (fun T3 h3 => ?_)
      exact wrapLoop hlt A hA hrw hc h2 h n (i + 1) (by omega) (by omega) T3 _ h3


theorem rwN_zz {m : Memory} {x A : BitVec 64} {n : Nat} (h : Q772.RwN m x n) : ∀ i, Q772.RwN (zz m A i) x n
  | 0 => h
  | i + 1 => Q772.rwN_write8 _ _ (rwN_zz h i)

/-- `0x100b4f4`–`0x100b538` with `maplen != 0` and `seq == 255`. -/
theorem seqWrap {g : GroupDesc} {M : BitVec 64} {S : Bool → State} {m : Bool → Memory}
    {v : Bool → BitVec 5 → BitVec 64} {ps : Bool → Option PState}
    (hS : ∀ b, SV (E b) (S b) 0x100b4f4#64 SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (hli : g.lastIdx < 32) (hsc : g.sc < 64) (hfr : g.freeable = true) (hmp : 0 < g.mapPages)
    (hmp40 : g.mapPages < 2 ^ 40)
    (v0 : ∀ b, v b 0#5 = BitVec.ofNat 64 g.sc) (v19 : ∀ b, v b 19#5 = M)
    (hF : ∀ b, (m b).read64 (M + 32#64) = Q812C.zF g ∧ (m b).canRead (M + 32#64) 8 = true)
    (hq : ∀ b, BytesAt (m b) (mallocCtxAddr + 0x390#64) [255#8])
    (hus : ∀ b j, j < 32 → IsRw (m b) (mallocCtxAddr + 0x350#64 + BitVec.ofNat 64 j))
    (hrec : 7 ≤ g.sc → g.sc ≤ 38 → ∀ b, Q772.RwN (m b) (mallocCtxAddr + BitVec.ofNat 64 (0x350 + (g.sc - 7))) 1)
    (H : ∀ T : Bool → State, (∀ b, ∃ w : BitVec 5 → BitVec 64,
      SV (E b) (T b) 0x100b538#64 SP (mWrap (m b) g.sc) w none (O b) ∧
      w 19#5 = M ∧ w 20#5 = 0x1011000#64 ∧ ∀ j : BitVec 5, 21 ≤ j.toNat → w j = v b j) → TR k s T Q) :
    TR k s S Q := by
  have hpg := zF_page52 hli hsc hfr hmp40
  have hpg0 : Q812C.zF g &&& 0xfffffffffffff000#64 ≠ 0#64 := fun h0 => by
    rw [h0] at hpg; simp at hpg; omega
  -- ldr x1, [x19, #32]; ands; b.eq (not taken)
  refine Q812CF4.sLd hS hlt 0xa4f4 .W64 .X64 1#5 (.Offset (.gpr 19#5) 0x20#64) (M + 32#64)
    (fun _ => Q812C.zF g) rfl (fun b => by simp [(hS b).regs, v19]) (fun b => (hF b).2)
    (fun b => by simp [(hF b).1]) (fun T1 hT1 => ?_)
  refine stRF hT1 hlt 0xa4f8 (.logicalImm .W64 .ANDS (.gpr 1#5) (.gpr 1#5) 0xfffffffffffff000#64)
    0x100b4fc#64 1#5 (fun _ => Q812C.zF g &&& 0xfffffffffffff000#64)
    (fun _ => flog (Q812C.zF g &&& 0xfffffffffffff000#64)) rfl
    (fun b => by simp [(hT1 b).regs, (hT1 b).pc, flog]) (fun T2 hT2 => ?_)
  refine Q812CF4.sBc hT2 hlt 0xa4fc .EQ 0x128#64 0x100b500#64 rfl
    (by rw [Q812C.c_eq_log, decide_eq_false hpg0]; rfl) (fun T3 hT3 => ?_)
  refine stR_q837l hT3 hlt 0xa500 (.adr true (.gpr 20#5) 0x6000#64) 0x100b504#64 20#5
    (fun _ => 0x1011000#64) rfl (fun b => by rw [x_adrp _ _ _ rfl, (hT3 b).pc]; rfl) (fun T4 hT4 => ?_)
  refine stR_q837l hT4 hlt 0xa504 (.addSubImm .W64 .ADD (.gpr 2#5) (.gpr 20#5) 0x218#12 false) 0x100b508#64 2#5
    (fun _ => 0x1011218#64) rfl
    (fun b => by rw [x_addi_q837l _ _ _ _ rfl rfl, (hT4 b).regs, (hT4 b).pc]; simp [upd]) (fun T5 hT5 => ?_)
  have hq8 := fun b => Q812C.u8_read (hq b)
  refine Q812CF4.sLd hT5 hlt 0xa508 .W32 .B8 1#5 (.Offset (.gpr 2#5) 0x390#64) (mallocCtxAddr + 0x390#64)
    (fun _ => BitVec.setWidth 64 (255#8)) rfl (fun b => by simp [(hT5 b).regs, mallocCtxAddr])
    (fun b => (hq8 b).2) (fun b => by simp [(hq8 b).1]) (fun T6 hT6 => ?_)
  refine Q812L2.stF hT6 hlt 0xa50c (.addSubImm .W32 .SUBS .xzr (.gpr 1#5) 0x0ff#12 false) 0x100b510#64
    (fun _ => fsub32 (BitVec.setWidth 64 (255#8)) 255#64) rfl
    (fun b => by simp [(hT6 b).regs, (hT6 b).pc, fsub32]) (fun T7 hT7 => ?_)
  refine Q812CF4.sBc hT7 hlt 0xa510 .EQ 0xec#64 0x100b5fc#64 rfl
    (by simp only [ConditionHolds, Q812CF4.fsub32_z']; decide) (fun T8 hT8 => ?_)
  -- adrp x1; add x2, x2, #0x370; add x1, x1, #0x568
  refine stR_q837l hT8 hlt 0xa5fc (.adr true (.gpr 1#5) 0x6000#64) 0x100b600#64 1#5
    (fun _ => 0x1011000#64) rfl (fun b => by rw [x_adrp _ _ _ rfl, (hT8 b).pc]; rfl) (fun T9 hT9 => ?_)
  refine stR_q837l hT9 hlt 0xa600 (.addSubImm .W64 .ADD (.gpr 2#5) (.gpr 2#5) 0x370#12 false) 0x100b604#64 2#5
    (fun _ => mallocCtxAddr + 0x350#64 + 0x20#64) rfl
    (fun b => by rw [x_addi_q837l _ _ _ _ rfl rfl, (hT9 b).regs, (hT9 b).pc]; simp [upd, mallocCtxAddr])
    (fun T10 hT10 => ?_)
  refine stR_q837l hT10 hlt 0xa604 (.addSubImm .W64 .ADD (.gpr 1#5) (.gpr 1#5) 0x568#12 false) 0x100b608#64 1#5
    (fun _ => mallocCtxAddr + 0x350#64 + BitVec.ofNat 64 0) rfl
    (fun b => by rw [x_addi_q837l _ _ _ _ rfl rfl, (hT10 b).regs, (hT10 b).pc]; simp [upd, mallocCtxAddr])
    (fun T11 hT11 => ?_)
  refine wrapLoop hlt (mallocCtxAddr + 0x350#64) (by simp [mallocCtxAddr]) hus (fun b => (hS b).code)
    (fun b => by simp [upd]) (fun T12 p hT12 => ?_) 32 0 rfl (by decide) T11 _ hT11
  -- add x1, x20, #0x218; mov w2, #1; strb w2, [x1, #0x390]; b record_seq
  refine stR_q837l hT12 hlt 0xa614 (.addSubImm .W64 .ADD (.gpr 1#5) (.gpr 20#5) 0x218#12 false) 0x100b618#64 1#5
    (fun _ => 0x1011218#64) rfl
    (fun b => by rw [x_addi_q837l _ _ _ _ rfl rfl, (hT12 b).regs, (hT12 b).pc]; simp [upd]) (fun T13 hT13 => ?_)
  refine stR_q837l hT13 hlt 0xa618 (.moveWide .W32 .MOVZ (.gpr 2#5) 0x0001#16 0) 0x100b61c#64 2#5
    (fun _ => 1#64) rfl (fun b => by simp [(hT13 b).pc, execMoveWide]) (fun T14 hT14 => ?_)
  have hw1 : ∀ b, Q772.RwN (zz (m b) (mallocCtxAddr + 0x350#64) 32) (mallocCtxAddr + 0x390#64) 1 :=
    fun b => rwN_zz (Q812C.rwN_of (hq b) 1 (by simp)) 32
  refine Q812CF4.sSt_q837l hT14 hlt 0xa61c .B8 (.gpr 2#5) (.Offset (.gpr 1#5) 0x390#64) (mallocCtxAddr + 0x390#64)
    (fun _ => 1#64) rfl
    (fun b => by simp [(hT14 b).regs, mallocCtxAddr]) (fun b => hw1 b)
    (fun b => by simp [(hT14 b).regs])
    (fun b => Q772.code_write8 _ (hT14 b).code (by have := hw1 b 0 (by decide); simpa using this))
    (fun T15 hT15 => ?_)
  refine stJ_q837l hT15 hlt 0xa620 (.b 0xfffffffffffffefc#64) 0x100b51c#64 rfl
    (fun b => by rw [k_x_b, (hT15 b).pc]; rfl) (fun T16 hT16 => ?_)
  refine recRun (Y := 1#8) hT16 hlt hsc (fun b => by simp [upd, v0 b]) (fun b => by simp [upd])
    (fun b => ⟨by simp [Mem.writeSized, Q772.read8_write8],
      Q772.canRead_rw (by simpa [Mem.writeSized] using Q772.rwN_write8 (mallocCtxAddr + 0x390#64) 1#8 (hw1 b))⟩)
    (fun h7 h38 b => by
      simpa [Mem.writeSized] using Q772.rwN_write8 (mallocCtxAddr + 0x390#64) 1#8 (rwN_zz (hrec h7 h38 b) 32))
    (fun T17 hT17 => H T17 (fun b => ?_))
  obtain ⟨w, hw, hwj⟩ := hT17 b
  refine ⟨w, hw, by rw [hwj _ (by decide) (by decide)]; simp [upd, v19 b],
    by rw [hwj _ (by decide) (by decide)]; simp [upd], fun j h21 => ?_⟩
  have : ∀ c : BitVec 5, c.toNat < 21 → j ≠ c := by rintro c hc rfl; omega
  rw [hwj _ (this _ (by decide)) (this _ (by decide))]
  simp [upd, this 2#5 (by decide), this 1#5 (by decide), this 20#5 (by decide)]

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_K12
/-!
# q812 `nontrivial_free` (Brief S): `free_group`'s common tail, `0x100b4f4` to `QN`

`tailFree`: from the mapping test at `0x100b4f4` for a group with its own mapping: `step_seq`
(`seqRun` for `seq ≠ 255`, `seqWrap` for `seq = 255`), `record_seq`, the mapinfo and `free_meta`
(`metaRun`), the epilogue and the return (`freeEpi`). The hypotheses are the reads and writable
words on the memory before each stage (`m`, `mSq m q sc` after `step_seq`/`record_seq`) and the
post clauses on the final memory `fqM (mSq m q sc) M H P H'`. Every join point of `free_group`
except the nested case reaches `0x100b4f4`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812C (TR rd_wr upd)
open Q812L2

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {k : State → State}

theorem tailFree (c : NC env p s) {E S : Bool → State} {m : Bool → Memory}
    {v : Bool → BitVec 5 → BitVec 64} {ps : Bool → Option PState} {g : GroupDesc}
    {M H P H' : BitVec 64} {q : BitVec 8} {A : Bool → BitVec 64 → Prop} (w : MOut)
    (hE : ∀ b, (E b).vregs = (s b).vregs ∧ (E b).tpidrEl0 = (s b).tpidrEl0 ∧ (E b).fpsr = (s b).fpsr)
    (hEx : (E false).exclFails = (E true).exclFails)
    (hS : ∀ b, SV (E b) (S b) 0x100b4f4#64 ((s false).sp + 0xffffffffffffffe0#64) (m b) (v b) (ps b)
      (s b).os)
    (h32 : 0x20 ≤ (s false).sp.toNat)
    (hli : g.lastIdx < 32) (hsc : g.sc < 64) (hfr : g.freeable = true) (hmp : 0 < g.mapPages)
    (hmp40 : g.mapPages < 2 ^ 40)
    (v0 : ∀ b, v b 0#5 = BitVec.ofNat 64 g.sc) (v19 : ∀ b, v b 19#5 = M)
    (hv : ∀ b (j : BitVec 5), 21 ≤ j.toNat → j ≠ 29#5 → v b j = (s b).regs.read j)
    -- `step_seq`, `record_seq`
    (hF : ∀ b, (m b).read64 (M + 32#64) = Q812C.zF g ∧ (m b).canRead (M + 32#64) 8 = true)
    (hq : ∀ b, BytesAt (m b) (mallocCtxAddr + 0x390#64) [q])
    (hus : q = 255#8 → ∀ b j, j < 32 → IsRw (m b) (mallocCtxAddr + 0x350#64 + BitVec.ofNat 64 j))
    (hrec : 7 ≤ g.sc → g.sc ≤ 38 → ∀ b,
      Q772.RwN (m b) (mallocCtxAddr + BitVec.ofNat 64 (0x350 + (g.sc - 7))) 1)
    -- `free_meta`
    (hF2 : ∀ b, (mSq (m b) q g.sc).read64 (M + 0x20#64) = Q812C.zF g ∧
      (mSq (m b) q g.sc).canRead (M + 0x20#64) 8 = true)
    (hG : ∀ b, (mSq (m b) q g.sc).read64 (M + 0x10#64) = g.groupAddr ∧
      (mSq (m b) q g.sc).canRead (M + 0x10#64) 8 = true)
    (r0 : ∀ b, Q772.RwN (mSq (m b) q g.sc) M 8) (r8 : ∀ b, Q772.RwN (mSq (m b) q g.sc) (M + 8#64) 8)
    (r16 : ∀ b, Q772.RwN (mSq (m b) q g.sc) (M + 0x10#64) 8)
    (r24 : ∀ b, Q772.RwN (mSq (m b) q g.sc) (M + 0x10#64 + 8#64) 8)
    (r32 : ∀ b, Q772.RwN (mSq (m b) q g.sc) (M + 0x20#64) 8)
    (hH : ∀ b, (mZ (mSq (m b) q g.sc) M).read64 (mallocCtxAddr + 0x10#64) = H ∧
      (mZ (mSq (m b) q g.sc) M).canRead (mallocCtxAddr + 0x10#64) 8 = true)
    (rH : H = 0#64 → ∀ b, Q772.RwN (mSq (m b) q g.sc) (mallocCtxAddr + 0x10#64) 8)
    (hP : H ≠ 0#64 → ∀ b, (mQ4 (mSq (m b) q g.sc) M H).read64 H = P ∧
      (mQ4 (mSq (m b) q g.sc) M H).canRead H 8 = true)
    (rP : H ≠ 0#64 → ∀ b, Q772.RwN (mSq (m b) q g.sc) (P + 8#64) 8)
    (hH' : H ≠ 0#64 → ∀ b, (mQ6 (mSq (m b) q g.sc) M H P).read64 (M + 8#64) = H' ∧
      (mQ6 (mSq (m b) q g.sc) M H P).canRead (M + 8#64) 8 = true)
    (rH' : H ≠ 0#64 → ∀ b, Q772.RwN (mSq (m b) q g.sc) H' 8)
    -- the return
    (hfr' : ∀ b o, o + 8 ≤ 0x20 → Q772.RwN (fqM (mSq (m b) q g.sc) M H P H')
      ((s false).sp + 0xffffffffffffffe0#64 + BitVec.ofNat 64 o) 8)
    (hf0 : ∀ b, (fqM (mSq (m b) q g.sc) M H P H').read64 ((s false).sp + 0xffffffffffffffe0#64) =
      (s b).regs.read 29)
    (hf8 : ∀ b, (fqM (mSq (m b) q g.sc) M H P H').read64 ((s false).sp + 0xffffffffffffffe0#64 + 8#64) =
      (s b).regs.read 30)
    (hf16 : ∀ b, (fqM (mSq (m b) q g.sc) M H P H').read64
      ((s false).sp + 0xffffffffffffffe0#64 + 0x10#64) = (s b).regs.read 19)
    (hf24 : ∀ b, (fqM (mSq (m b) q g.sc) M H P H').read64
      ((s false).sp + 0xffffffffffffffe0#64 + 0x10#64 + 8#64) = (s b).regs.read 20)
    (hW : ∀ b, Q772.Wrote (A b) (s b).mem (fqM (mSq (m b) q g.sc) M H P H'))
    (hA : ∀ b a, A b a → MFp p.L p.st p.rs p.fl p.stackLo (s b) a ∧ IsRw (s b).mem a ∧
      ¬ FrozenStatic a ∧ ¬ InGot a)
    (hML : ∀ a, ¬ (nSecOut p (s false)).mem a →
      (fqM (mSq (m false) q g.sc) M H P H').read8 a = (fqM (mSq (m true) q g.sc) M H P H').read8 a)
    (hrs : w.rs = p.rs)
    (hPost : ∀ b (u : State), u.mem = fqM (mSq (m b) q g.sc) M H P H' → u.os = (s b).os →
      u.tpidrEl0 = (s b).tpidrEl0 →
      StateInv w.st ∧ AvailNotLazy u w.st ∧ MExtraInv w.st ∧ NoEmptyTrimmed w.st ∧
      MBody env p.L w.st p.rs p.fl u ∧
      FreedMap env p.L p.st w.st p.rs g.groupAddr (Q812C.zF g &&& 0xfffffffffffff000#64)) :
    TR k s S (QN env p s) := by
  have hlt := c.hlt h32
  -- after `step_seq`/`record_seq`
  have K : ∀ T : Bool → State, (∀ b, ∃ u : BitVec 5 → BitVec 64,
      SV (E b) (T b) 0x100b538#64 ((s false).sp + 0xffffffffffffffe0#64) (mSq (m b) q g.sc) u none (s b).os ∧
      u 19#5 = M ∧ u 20#5 = 0x1011000#64 ∧ ∀ j : BitVec 5, 21 ≤ j.toNat → u j = v b j) →
      TR k s T (QN env p s) := by
    intro T hT
    obtain ⟨u, hU⟩ := Q812CF4.bchoose hT
    refine metaRun (fun b => (hU b).1) hlt (fun b => (hU b).2.1) (fun b => (hU b).2.2.1) hF2 hG r0 r8 r16
      r24 r32 hH rH hP rP hH' rH' (fun T2 hT2 => ?_)
    obtain ⟨u2, hU2⟩ := Q812CF4.bchoose hT2
    exact freeEpi c w hE hEx (fun b => (hU2 b).1) h32 (fun b => (hU2 b).2.1) (fun b => (hU2 b).2.2.1)
      (fun b j h21 h29 => by
        rw [(hU2 b).2.2.2.2.2 j h21, (hU b).2.2.2 j h21]; exact hv b j h21 h29)
      hfr' hf0 hf8 hf16 hf24 hW hA hML hrs (fun b u e1 e2 e3 => by
        have := hPost b u e1 e2 e3
        exact this)
  by_cases h255 : q = 255#8
  · have em : ∀ b, mSq (m b) q g.sc = mWrap (m b) g.sc := fun b => by unfold mSq; rw [if_pos h255]
    subst h255
    refine seqWrap hS hlt hli hsc hfr hmp hmp40 v0 v19 hF hq (hus rfl) hrec (fun T hT => K T (fun b => ?_))
    obtain ⟨u, hu, h19, h20, hj⟩ := hT b
    exact ⟨u, by rw [em b]; exact hu, h19, h20, hj⟩
  · have em : ∀ b, mSq (m b) q g.sc = mSeq (m b) q g.sc := fun b => by unfold mSq; rw [if_neg h255]
    refine seqRun hS hlt hli hsc hfr hmp hmp40 h255 v0 v19 hF hq hrec (fun T hT => K T (fun b => ?_))
    obtain ⟨u, hu, h19, h20, hj⟩ := hT b
    exact ⟨u, by rw [em b]; exact hu, h19, h20, hj⟩

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_K13
/-!
# q812 `nontrivial_free` (Brief S): `JE` and `JB` from the tail's obligations

`TailH`: the hypotheses of `tailFree` on the memory `m` at `0x100b4f4` (reads and writable words
before each stage, the frame at the return, the written set, the low-equivalence of the final
memories, and the post clauses of the final state). `JE_of`: `JE k` (`sc > 47`, `cbnz next` not
taken, `b 0x100b4f4`) from `TailH` on the frame memory. `JB_of`: `JB k` (`usage_by_class[sc]`
decremented, then `0x100b4f4`) from `TailH` on the frame memory with the usage word written.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Q812NF

open Q812C (TR rd_wr upd)
open Q812L2

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State} {k : State → State}

theorem tailFreeH (c : NC env p s) {E S : Bool → State} {m : Bool → Memory}
    {v : Bool → BitVec 5 → BitVec 64} {ps : Bool → Option PState} {g : GroupDesc}
    {M H P H' : BitVec 64} {q : BitVec 8} {A : Bool → BitVec 64 → Prop} {w : MOut}
    (hE : ∀ b, (E b).vregs = (s b).vregs ∧ (E b).tpidrEl0 = (s b).tpidrEl0 ∧ (E b).fpsr = (s b).fpsr)
    (hEx : (E false).exclFails = (E true).exclFails)
    (hS : ∀ b, SV (E b) (S b) 0x100b4f4#64 ((s false).sp + 0xffffffffffffffe0#64) (m b) (v b) (ps b)
      (s b).os)
    (v0 : ∀ b, v b 0#5 = BitVec.ofNat 64 g.sc) (v19 : ∀ b, v b 19#5 = M)
    (hv : ∀ b (j : BitVec 5), 21 ≤ j.toNat → j ≠ 29#5 → v b j = (s b).regs.read j)
    (T : TailH env p s m g M q H P H' w A) : TR k s S (QN env p s) :=
  tailFree c w hE hEx hS T.h32 T.hli T.hsc T.hfr T.hmp T.hmp40 v0 v19 hv T.hF T.hq T.hus T.hrec T.hF2
    T.hG T.r0 T.r8 T.r16 T.r24 T.r32 T.hH T.rH T.hP T.rP T.hH' T.rH' T.hfr' T.hf0 T.hf8 T.hf16 T.hf24
    T.hW T.hA T.hML T.hrs T.hPost

end

section
variable {st : MallocngState} {gPos idx : Nat} {g : GroupDesc} {h3 : BitVec 8 × BitVec 16}
  {req off : Nat}

/-- A vacated group of a large class is on no ring: zero links. -/
theorem VD.lnk48 (V : VD st gPos idx g h3 req off) (h48 : 48 ≤ g.sc) :
    g.prevMeta = 0#64 ∧ g.nextMeta = 0#64 := by
  have := si_off V.hsi _ V.wmem (Or.inl h48)
  exact ⟨this.1, this.2.1⟩

end

section
variable {k : State → State}

/-- `JE` from the tail's obligations on the frame memory. -/
theorem JE_of (h : ∀ env p s g h3 req off, JPre k env p s g h3 req off → 47 < g.sc →
    ∃ q H P H' w A, TailH env p s (fun b => nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g
      g.metaAddr q H P H' w A) : JE k := by
  intro env p s g h3 req off J h47 T hT
  obtain ⟨q, H, P, H', w, A, TH⟩ := h env p s g h3 req off J h47
  obtain ⟨c, V, -, -, -⟩ := J
  obtain ⟨v, hV⟩ := Q812CF4.bchoose hT
  have hlt := c.hlt TH.h32
  have hn0 := (V.lnk48 (by omega)).2
  refine stJ_q837l (fun b => (hV b).1) hlt 0xa7c8 (.cbz .W64 true (.gpr 4#5) 0xfffffffffffffbb4#64) 0x100b7cc#64 rfl
    (fun b => by
      rw [x_cbnz64F _ 4#5 _ rfl (by rw [((hV b).1).regs, (hV b).2.2.2, hn0]), ((hV b).1).pc]; rfl)
    (fun T1 hT1 => ?_)
  refine stJ_q837l hT1 hlt 0xa7cc (.b 0xfffffffffffffd28#64) 0x100b4f4#64 rfl
    (fun b => by rw [k_x_b, (hT1 b).pc]; rfl) (fun T2 hT2 => ?_)
  exact tailFreeH c (fun b => ⟨rfl, rfl, rfl⟩) (c.excl true).symm hT2 (fun b => (hV b).2.2.1)
    (fun b => ((hV b).2.1).2.1) (fun b j h21 h29 => ((hV b).2.1).2.2 j h21 h29) TH


/-- `JB` from the tail's obligations on the frame memory with `usage_by_class[sc]` written. -/
theorem JB_of (h : ∀ env p s g h3 req off, JPre k env p s g h3 req off → g.sc < 48 → 0 < g.mapPages →
    g.nextMeta = 0#64 →
    ∃ q H P H' w A, TailH env p s (fun b => (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)).write64
      (usageA g.sc) (p.st.usageByClass.getD g.sc 0#64 - BitVec.ofNat 64 (g.lastIdx + 1))) g
      g.metaAddr q H P H' w A) : JB k := by
  intro env p s g h3 req off J h48 hmp hn0 T hT
  obtain ⟨q, H, P, H', w, A, TH⟩ := h env p s g h3 req off J h48 hmp hn0
  obtain ⟨c, V, -, -, -⟩ := J
  obtain ⟨v, hV⟩ := Q812CF4.bchoose hT
  have hlt := c.hlt TH.h32
  have hU := fun b => Q812C.u64_read (c.ctx64 V b (j := 0x1d0 + 8 * g.sc) (by omega)
    (ctx_use (c.mb b).1.1 g.sc h48))
  have rU := fun b => Q812C.rwN_of (c.ctx64 V b (j := 0x1d0 + 8 * g.sc) (by omega)
    (ctx_use (c.mb b).1.1 g.sc h48)) 8 (by simp [leBytes64])
  refine usageRun (fun b => (hV b).1) hlt h48 TH.hli (fun b => (hV b).2.2.2.2.2)
    (fun b => (hV b).2.2.2.2.1) hU rU (fun T1 hT1 => ?_)
  obtain ⟨u, hu⟩ := Q812CF4.bchoose hT1
  exact tailFreeH c (fun b => ⟨rfl, rfl, rfl⟩) (c.excl true).symm (fun b => (hu b).1)
    (fun b => by rw [(hu b).2.2 0#5 (by decide) (by decide) (by decide) (by decide)]; exact (hV b).2.2.1)
    (fun b => by rw [(hu b).2.2 19#5 (by decide) (by decide) (by decide) (by decide)]; exact ((hV b).2.1).2.1)
    (fun b j h21 h29 => by
      have : ∀ c : BitVec 5, c.toNat < 21 → j ≠ c := by rintro c hc rfl; omega
      rw [(hu b).2.2 j (this _ (by decide)) (this _ (by decide)) (this _ (by decide)) (this _ (by decide))]
      exact ((hV b).2.1).2.2 j h21 h29) TH

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_K14
/-!
# q812 `nontrivial_free` (Brief S): the class re-read and the usage update, `0x100b4e4`–`0x100b4f4`

`usageRun0`: `usageRun` from `0x100b3e0` (after the `nop`). `scRun`: `0x100b4e4`–`0x100b5f8`
(the class from the flags halfword, `sc ≤ 47`, `last_idx` from the flags byte), then `usageRun0`,
to `0x100b4f4`. Generic in the memory.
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

theorem usageRun0 {sc li : Nat} {U : BitVec 64} {S : Bool → State} {m : Bool → Memory}
    {v : Bool → BitVec 5 → BitVec 64} {ps : Bool → Option PState}
    (hS : ∀ b, SV (E b) (S b) 0x100b3e0#64 SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (hsc : sc < 48) (hli : li < 32)
    (v8 : ∀ b, v b 8#5 = BitVec.ofNat 64 sc)
    (v6 : ∀ b, v b 6#5 = BitVec.ofNat 64 li)
    (hU : ∀ b, (m b).read64 (usageA sc) = U ∧ (m b).canRead (usageA sc) 8 = true)
    (rU : ∀ b, Q772.RwN (m b) (usageA sc) 8)
    (H : ∀ T : Bool → State, (∀ b, ∃ w : BitVec 5 → BitVec 64,
      SV (E b) (T b) 0x100b4f4#64 SP ((m b).write64 (usageA sc) (U - BitVec.ofNat 64 (li + 1))) w
        (ps b) (O b) ∧ w 20#5 = 0x1011218#64 ∧
      ∀ j : BitVec 5, j ≠ 1#5 → j ≠ 2#5 → j ≠ 6#5 → j ≠ 20#5 → w j = v b j) → TR k s T Q) :
    TR k s S Q := by
  refine stR_q837l hS hlt 0xa3e0 (.adr false (.gpr 20#5) 0x5e38#64) 0x100b3e4#64 20#5
    (fun _ => 0x1011218#64) rfl (fun b => by rw [x_adr _ _ _ rfl, (hS b).pc]; rfl) (fun T2 hT2 => ?_)
  refine stR_q837l hT2 hlt 0xa3e4 (.addSubImm .W64 .ADD (.gpr 2#5) (.gpr 8#5) 0x03a#12 false) 0x100b3e8#64
    2#5 (fun _ => BitVec.ofNat 64 (sc + 58)) rfl
    (fun b => by
      rw [x_addi_q837l _ _ _ _ rfl rfl, (hT2 b).regs, (hT2 b).pc]
      simp [upd, v8 b]; congr 1; apply BitVec.eq_of_toNat_eq; simp) (fun T3 hT3 => ?_)
  refine stR_q837l hT3 hlt 0xa3e8 (.addSubImm .W32 .ADD (.gpr 6#5) (.gpr 6#5) 0x001#12 false) 0x100b3ec#64
    6#5 (fun _ => BitVec.ofNat 64 (li + 1)) rfl
    (fun b => by
      rw [k_add32n _ 6#5 6#5 _ li 1 (by rw [(hT3 b).regs]; simp [upd]; exact v6 b) (by omega)
        rfl rfl rfl, (hT3 b).pc]; rfl) (fun T4 hT4 => ?_)
  refine Q812CF4.sLd hT4 hlt 0xa3ec .W64 .X64 1#5 (.RegOffset (.gpr 20#5) (.gpr 2#5) .UXTX 3)
    (usageA sc) (fun _ => U) rfl
    (fun b => by
      simp [(hT4 b).regs, usageA, mallocCtxAddr]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega)
    (fun b => (hU b).2) (fun b => by simp [(hU b).1]) (fun T5 hT5 => ?_)
  refine stR_q837l hT5 hlt 0xa3f0 (.addSubExt .W64 .SUB (.gpr 1#5) (.gpr 1#5) (.gpr 6#5) .SXTW 0) 0x100b3f4#64
    1#5 (fun _ => U - BitVec.ofNat 64 (li + 1)) rfl
    (fun b => by
      simp [(hT5 b).regs, (hT5 b).pc, addWC_sub']
      rw [Q812C.se32 _ (by omega)]) (fun T6 hT6 => ?_)
  refine Q812CF4.sSt_q837l hT6 hlt 0xa3f4 .X64 (.gpr 1#5) (.RegOffset (.gpr 20#5) (.gpr 2#5) .UXTX 3)
    (usageA sc) (fun _ => U - BitVec.ofNat 64 (li + 1)) rfl
    (fun b => by
      simp [(hT6 b).regs, usageA, mallocCtxAddr]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega)
    (fun b => rU b) (fun b => by simp [(hT6 b).regs, upd])
    (fun b => Q772.code_write64_q837l _ (hT6 b).code (rU b)) (fun T7 hT7 => ?_)
  refine stJ_q837l hT7 hlt 0xa3f8 (.b 0xfc#64) 0x100b4f4#64 rfl
    (fun b => by rw [k_x_b, (hT7 b).pc]; rfl) (fun T8 hT8 => ?_)
  refine H T8 (fun b => ⟨_, hT8 b, by simp [upd], fun j j1 j2 j6 j20 => ?_⟩)
  simp [upd, j1, j2, j6, j20]

/-- `0x100b4e4`–`0x100b4f4`: the class and `last_idx` re-read from the flags, the usage update. -/
theorem scRun {g : GroupDesc} {M U : BitVec 64} {S : Bool → State} {m : Bool → Memory}
    {v : Bool → BitVec 5 → BitVec 64} {ps : Bool → Option PState}
    (hS : ∀ b, SV (E b) (S b) 0x100b4e4#64 SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (hli : g.lastIdx < 32) (h48 : g.sc < 48) (hfr : g.freeable = true)
    (v19 : ∀ b, v b 19#5 = M)
    (hF16 : ∀ b, (m b).read16 (M + 0x20#64) = Q812C.zF16 g ∧ (m b).canRead (M + 0x20#64) 2 = true)
    (hF8 : ∀ b, (m b).read8 (M + 0x20#64) = Q812C.zF8 g ∧ (m b).canRead (M + 0x20#64) 1 = true)
    (hU : ∀ b, (m b).read64 (usageA g.sc) = U ∧ (m b).canRead (usageA g.sc) 8 = true)
    (rU : ∀ b, Q772.RwN (m b) (usageA g.sc) 8)
    (H : ∀ T : Bool → State, (∀ b, ∃ w : BitVec 5 → BitVec 64,
      SV (E b) (T b) 0x100b4f4#64 SP ((m b).write64 (usageA g.sc) (U - BitVec.ofNat 64 (g.lastIdx + 1))) w
        none (O b) ∧ w 0#5 = BitVec.ofNat 64 g.sc ∧ w 19#5 = M ∧
      ∀ j : BitVec 5, 21 ≤ j.toNat → w j = v b j) → TR k s T Q) :
    TR k s S Q := by
  have hp := Q812C.toNat_pack g.lastIdx g.sc (g.mapPages % 2 ^ 52) (by omega)
  rw [← pack_mod] at hp
  have e : Q812C.zF g = packMetaFlags g.lastIdx true g.sc g.mapPages := by
    unfold Q812C.zF; rw [hfr]
  have h16 : (Q812C.zF16 g).toNat / 64 % 64 = g.sc := by
    unfold Q812C.zF16; rw [Q812C.f16_toNat, e, hp]; omega
  have h8 : (Q812C.zF8 g).toNat % 32 = g.lastIdx := by
    unfold Q812C.zF8; rw [BitVec.extractLsb'_toNat, e, hp]; omega
  refine Q812CF4.sLd hS hlt 0xa4e4 .W32 .H16 0#5 (.Offset (.gpr 19#5) 0x20#64) (M + 0x20#64)
    (fun _ => BitVec.setWidth 64 (Q812C.zF16 g)) rfl (fun b => by simp [(hS b).regs, v19])
    (fun b => (hF16 b).2) (fun b => by simp [(hF16 b).1]) (fun T1 hT1 => ?_)
  refine stR_q837l hT1 hlt 0xa4e8 (.bitfield .W64 .UBFM (.gpr 0#5) (.gpr 0#5) 6 11) 0x100b4ec#64 0#5
    (fun _ => BitVec.ofNat 64 g.sc) rfl
    (fun b => by
      simp (config := {decide := true}) [(hT1 b).regs, (hT1 b).pc]; rw [Q812C.v_sc, h16])
    (fun T2 hT2 => ?_)
  refine Q812L2.stF hT2 hlt 0xa4ec (.addSubImm .W32 .SUBS .xzr (.gpr 0#5) 0x02f#12 false) 0x100b4f0#64
    (fun _ => fsub32 (BitVec.ofNat 64 g.sc) 47#64) rfl
    (fun b => by simp [(hT2 b).regs, (hT2 b).pc, fsub32]) (fun T3 hT3 => ?_)
  refine Q812CF4.sBc hT3 hlt 0xa4f0 .LE 0xfc#64 0x100b5ec#64 rfl
    (by rw [Q812C.c_le32 _ _ (by simp; omega) (by decide)]; simp; omega) (fun T4 hT4 => ?_)
  refine Q812CF4.sLd hT4 hlt 0xa5ec .W32 .B8 6#5 (.Offset (.gpr 19#5) 0x20#64) (M + 0x20#64)
    (fun _ => BitVec.setWidth 64 (Q812C.zF8 g)) rfl (fun b => by simp [(hT4 b).regs, upd, v19])
    (fun b => (hF8 b).2) (fun b => by simp [(hF8 b).1]) (fun T5 hT5 => ?_)
  refine stR_q837l hT5 hlt 0xa5f0 (.bitfield .W64 .SBFM (.gpr 8#5) (.gpr 0#5) 0 31) 0x100b5f4#64 8#5
    (fun _ => BitVec.ofNat 64 g.sc) rfl
    (fun b => by
      rw [x_sxtw _ 8#5 0#5 rfl rfl, (hT5 b).regs, (hT5 b).pc]
      simp only [upd]; simp only [show (0#5 : BitVec 5) ≠ 6#5 by decide, if_false, if_pos]
      rw [sxtw_small _ (by omega)]; rfl) (fun T6 hT6 => ?_)
  refine stR_q837l hT6 hlt 0xa5f4 (.logicalImm .W32 .AND (.gpr 6#5) (.gpr 6#5) 0x0000001f0000001f#64) 0x100b5f8#64
    6#5 (fun _ => BitVec.ofNat 64 g.lastIdx) rfl
    (fun b => by simp [(hT6 b).regs, (hT6 b).pc]; rw [Q812C.v1, h8]) (fun T7 hT7 => ?_)
  refine stJ_q837l hT7 hlt 0xa5f8 (.b 0xfffffffffffffde8#64) 0x100b3e0#64 rfl
    (fun b => by rw [k_x_b, (hT7 b).pc]; rfl) (fun T8 hT8 => ?_)
  refine usageRun0 (sc := g.sc) (li := g.lastIdx) hT8 hlt h48 hli (fun b => by simp [upd])
    (fun b => by simp [upd]) hU rU (fun T9 hT9 => H T9 (fun b => ?_))
  obtain ⟨w, hw, h20, hj⟩ := hT9 b
  refine ⟨w, hw.weak, by rw [hj 0#5 (by decide) (by decide) (by decide) (by decide)]; simp [upd],
    by rw [hj 19#5 (by decide) (by decide) (by decide) (by decide)]; simp [upd, v19 b], fun j h21 => ?_⟩
  have : ∀ c : BitVec 5, c.toNat < 21 → j ≠ c := by rintro c hc rfl; omega
  rw [hj j (this _ (by decide)) (this _ (by decide)) (this _ (by decide)) (this _ (by decide))]
  simp [upd, this 0#5 (by decide), this 6#5 (by decide), this 8#5 (by decide)]

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_K15
/-!
# q812 `nontrivial_free` (Brief S): `JD` (a group alone on its ring), `0x100b434`–`0x100b4f4`

`jdRun`: `ctx.active[sc]` (= `m`) loaded and cleared, `m->prev = m->next = 0`, the head test
(`m` was the head), the new head `0` (`cbz`), then `scRun` to `0x100b4f4`. `JDH`, `JD_of`: `JD k`
from the reads on the frame memory and `TailH` on the memory at `0x100b4f4`.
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

theorem jdRun {g : GroupDesc} {M U : BitVec 64} {S : Bool → State} {m : Bool → Memory}
    {v : Bool → BitVec 5 → BitVec 64} {ps : Bool → Option PState}
    (hS : ∀ b, SV (E b) (S b) 0x100b434#64 SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (hli : g.lastIdx < 32) (h48 : g.sc < 48) (hfr : g.freeable = true)
    (v8 : ∀ b, v b 8#5 = BitVec.ofNat 64 g.sc) (v19 : ∀ b, v b 19#5 = M)
    (v20 : ∀ b, v b 20#5 = 0x1011000#64)
    (hA : ∀ b, (m b).read64 (activeA g.sc) = M ∧ (m b).canRead (activeA g.sc) 8 = true)
    (rA : ∀ b, Q772.RwN (m b) (activeA g.sc) 8)
    (r0 : ∀ b, Q772.RwN (m b) M 8) (r8 : ∀ b, Q772.RwN (m b) (M + 8#64) 8)
    (hA2 : ∀ b, (mJD (m b) M g.sc).read64 (activeA g.sc) = 0#64 ∧
      (mJD (m b) M g.sc).canRead (activeA g.sc) 8 = true)
    (hF16 : ∀ b, (mJD (m b) M g.sc).read16 (M + 0x20#64) = Q812C.zF16 g ∧
      (mJD (m b) M g.sc).canRead (M + 0x20#64) 2 = true)
    (hF8 : ∀ b, (mJD (m b) M g.sc).read8 (M + 0x20#64) = Q812C.zF8 g ∧
      (mJD (m b) M g.sc).canRead (M + 0x20#64) 1 = true)
    (hU : ∀ b, (mJD (m b) M g.sc).read64 (usageA g.sc) = U ∧
      (mJD (m b) M g.sc).canRead (usageA g.sc) 8 = true)
    (rU : ∀ b, Q772.RwN (mJD (m b) M g.sc) (usageA g.sc) 8)
    (H : ∀ T : Bool → State, (∀ b, ∃ w : BitVec 5 → BitVec 64,
      SV (E b) (T b) 0x100b4f4#64 SP
        ((mJD (m b) M g.sc).write64 (usageA g.sc) (U - BitVec.ofNat 64 (g.lastIdx + 1))) w
        none (O b) ∧ w 0#5 = BitVec.ofNat 64 g.sc ∧ w 19#5 = M ∧
      ∀ j : BitVec 5, 21 ≤ j.toNat → w j = v b j) → TR k s T Q) :
    TR k s S Q := by
  have eA : ∀ x : BitVec 64, x = BitVec.ofNat 64 (g.sc + 10) →
      0x1011218#64 + (x <<< 3) = activeA g.sc := by
    rintro x rfl
    simp [activeA, mallocCtxAddr]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  refine stR_q837l hS hlt 0xa434 (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 20#5) 0x218#12 false) 0x100b438#64 0#5
    (fun _ => 0x1011218#64) rfl
    (fun b => by rw [x_addi_q837l _ _ _ _ rfl rfl, (hS b).regs, (hS b).pc]; simp [v20 b]) (fun T1 hT1 => ?_)
  refine stR_q837l hT1 hlt 0xa438 (.addSubImm .W64 .ADD (.gpr 1#5) (.gpr 8#5) 0x00a#12 false) 0x100b43c#64 1#5
    (fun _ => BitVec.ofNat 64 (g.sc + 10)) rfl
    (fun b => by
      rw [x_addi_q837l _ _ _ _ rfl rfl, (hT1 b).regs, (hT1 b).pc]
      simp [upd, v8 b]; congr 1; apply BitVec.eq_of_toNat_eq; simp) (fun T2 hT2 => ?_)
  refine Q812CF4.sLd hT2 hlt 0xa43c .W64 .X64 0#5 (.RegOffset (.gpr 0#5) (.gpr 1#5) .UXTX 3)
    (activeA g.sc) (fun _ => M) rfl
    (fun b => by simp [(hT2 b).regs, upd]; exact eA _ rfl)
    (fun b => (hA b).2) (fun b => by simp [(hA b).1]) (fun T3 hT3 => ?_)
  refine stR_q837l hT3 hlt 0xa440 (.addSubImm .W64 .ADD (.gpr 1#5) (.gpr 20#5) 0x218#12 false) 0x100b444#64 1#5
    (fun _ => 0x1011218#64) rfl
    (fun b => by rw [x_addi_q837l _ _ _ _ rfl rfl, (hT3 b).regs, (hT3 b).pc]; simp [upd, v20 b]) (fun T4 hT4 => ?_)
  refine stR_q837l hT4 hlt 0xa444 (.addSubImm .W64 .ADD (.gpr 2#5) (.gpr 8#5) 0x00a#12 false) 0x100b448#64 2#5
    (fun _ => BitVec.ofNat 64 (g.sc + 10)) rfl
    (fun b => by
      rw [x_addi_q837l _ _ _ _ rfl rfl, (hT4 b).regs, (hT4 b).pc]
      simp [upd, v8 b]; congr 1; apply BitVec.eq_of_toNat_eq; simp) (fun T5 hT5 => ?_)
  refine Q812CF4.sSt_q837l hT5 hlt 0xa448 .X64 .xzr (.RegOffset (.gpr 1#5) (.gpr 2#5) .UXTX 3)
    (activeA g.sc) (fun _ => 0#64) rfl
    (fun b => by simp [(hT5 b).regs, upd]; exact eA _ rfl)
    (fun b => rA b) (fun b => by simp)
    (fun b => Q772.code_write64_q837l _ (hT5 b).code (rA b)) (fun T6 hT6 => ?_)
  refine stJ_q837l hT6 hlt 0xa44c (.b 0x8c#64) 0x100b4d8#64 rfl
    (fun b => by rw [k_x_b, (hT6 b).pc]; rfl) (fun T7 hT7 => ?_)
  refine sStpG hT7 hlt 0xa4d8 .xzr .xzr (.Offset (.gpr 19#5) 0#64) M (fun _ => 0#64) (fun _ => 0#64) rfl
    (fun b => by simp [(hT7 b).regs, upd, v19])
    (fun b => Q772.rwN_write64_q837l _ _ (r0 b)) (fun b => Q772.rwN_write64_q837l _ _ (r8 b))
    (fun b => by simp) (fun b => by simp) (fun T8 hT8 => ?_)
  have hT8' : ∀ b, SV (E b) (T8 b) 0x100b4dc#64 SP (mJD (m b) M g.sc)
      (upd (upd (upd (upd (upd (v b) 0#5 0x1011218#64) 1#5 (BitVec.ofNat 64 (g.sc + 10))) 0#5 M) 1#5
        0x1011218#64) 2#5 (BitVec.ofNat 64 (g.sc + 10))) (ps b) (O b) := hT8
  refine Q812L2.stF hT8' hlt 0xa4dc (.addSubShift .W64 .SUBS .xzr (.gpr 19#5) (.gpr 0#5) .LSL 0)
    0x100b4e0#64 (fun _ => fsub64 M M) rfl
    (fun b => by simp [(hT8' b).regs, (hT8' b).pc, fsub64, upd, v19]) (fun T9 hT9 => ?_)
  refine Q812CF4.sBc hT9 hlt 0xa4e0 .EQ 0xa4#64 0x100b584#64 rfl
    (by rw [Q812C.c_eq64]; simp) (fun T10 hT10 => ?_)
  refine stR_q837l hT10 hlt 0xa584 (.addSubImm .W64 .ADD (.gpr 2#5) (.gpr 8#5) 0x00a#12 false) 0x100b588#64 2#5
    (fun _ => BitVec.ofNat 64 (g.sc + 10)) rfl
    (fun b => by
      rw [x_addi_q837l _ _ _ _ rfl rfl, (hT10 b).regs, (hT10 b).pc]
      simp [upd, v8 b]; congr 1; apply BitVec.eq_of_toNat_eq; simp) (fun T11 hT11 => ?_)
  refine stR_q837l hT11 hlt 0xa588 (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 20#5) 0x218#12 false) 0x100b58c#64 0#5
    (fun _ => 0x1011218#64) rfl
    (fun b => by rw [x_addi_q837l _ _ _ _ rfl rfl, (hT11 b).regs, (hT11 b).pc]; simp [upd, v20 b])
    (fun T12 hT12 => ?_)
  refine Q812CF4.sLd hT12 hlt 0xa58c .W64 .X64 4#5 (.RegOffset (.gpr 0#5) (.gpr 2#5) .UXTX 3)
    (activeA g.sc) (fun _ => 0#64) rfl
    (fun b => by simp [(hT12 b).regs, upd]; exact eA _ rfl)
    (fun b => (hA2 b).2) (fun b => by simp [(hA2 b).1]) (fun T13 hT13 => ?_)
  refine stJ_q837l hT13 hlt 0xa590 (.cbz .W64 false (.gpr 4#5) 0xffffffffffffff54#64) 0x100b4e4#64 rfl
    (fun b => by
      rw [x_cbz64T _ 4#5 _ rfl (by rw [(hT13 b).regs]; simp [upd]), (hT13 b).pc]; rfl)
    (fun T14 hT14 => ?_)
  refine scRun hT14 hlt hli h48 hfr (fun b => by simp [upd, v19 b]) hF16 hF8 hU rU
    (fun T15 hT15 => H T15 (fun b => ?_))
  obtain ⟨w, hw, h0, h19, hj⟩ := hT15 b
  refine ⟨w, hw, h0, h19, fun j h21 => ?_⟩
  have : ∀ c : BitVec 5, c.toNat < 21 → j ≠ c := by rintro c hc rfl; omega
  rw [hj j h21]
  simp [upd, this 0#5 (by decide), this 1#5 (by decide), this 2#5 (by decide), this 4#5 (by decide)]

end


section
variable {k : State → State}

/-- `JD` from `JDH` on the frame memory and `TailH` at `0x100b4f4`. -/
theorem JD_of (h : ∀ env p s g h3 req off, JPre k env p s g h3 req off → g.sc < 48 → 0 < g.mapPages →
    g.nextMeta = g.metaAddr →
    ∃ U q H P H' w A, JDH (fun b => nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g g.metaAddr U ∧
      TailH env p s (fun b => (mJD (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr g.sc).write64
        (usageA g.sc) (U - BitVec.ofNat 64 (g.lastIdx + 1))) g g.metaAddr q H P H' w A) : JD k := by
  intro env p s g h3 req off J h48 hmp hnm T hT
  obtain ⟨U, q, H, P, H', w, A, D, TH⟩ := h env p s g h3 req off J h48 hmp hnm
  obtain ⟨c, V, -, -, -⟩ := J
  obtain ⟨v, hV⟩ := Q812CF4.bchoose hT
  have hlt := c.hlt TH.h32
  refine jdRun (fun b => (hV b).1) hlt TH.hli h48 TH.hfr (fun b => (hV b).2.2.1) (fun b => ((hV b).2.1).2.1)
    (fun b => (hV b).2.2.2) D.hA D.rA D.r0 D.r8 D.hA2 D.hF16 D.hF8 D.hU D.rU (fun T1 hT1 => ?_)
  obtain ⟨u, hu⟩ := Q812CF4.bchoose hT1
  exact tailFreeH c (fun b => ⟨rfl, rfl, rfl⟩) (c.excl true).symm (fun b => (hu b).1)
    (fun b => (hu b).2.1) (fun b => (hu b).2.2.1)
    (fun b j h21 h29 => by rw [(hu b).2.2.2 j h21]; exact ((hV b).2.1).2.2 j h21 h29) TH

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_K16
/-!
# q812 `nontrivial_free` (Brief S): `activate_group`'s exclusive loop, `0x100b5cc`–`0x100b5dc`

`ldaxr w0, [x2]; cmp w3, w0; b.ne (not taken: nothing else writes); stlxr w0, w1, [x2];
cbnz w0, 0x100b5cc`, until the store succeeds (`actIter`, `actLoop`, after `aorIter`/`aorLoop`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812NF

open Q812C (TR rd_wr upd fsub32)
open Q812L2

section
variable {k : State → State} {s : Bool → State} {Q : (Bool → State) → Prop}
    {E0 : Bool → State} {SP A : BitVec 64} {m : Bool → Memory} {O : Bool → LinuxOsState}
    {v0 : Bool → BitVec 5 → BitVec 64} {X1 : BitVec 32} {FR : BitVec 32}

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd

/-- One round of the loop. -/
theorem actIter (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (hal : A &&& 3#64 = 0#64) (hrw : ∀ b, Q772.RwN (m b) A 4) (hFR : ∀ b, (m b).read32 A = FR)
    (l : List Bool) (S : Bool → State) (v : Bool → BitVec 5 → BitVec 64)
    (hS : ∀ b, SV (eB (E0 b) l) (S b) 0x100b5cc#64 SP (m b) (v b) none (O b))
    (h2 : ∀ b, v b 2#5 = A) (h1 : ∀ b, v b 1#5 = BitVec.setWidth 64 X1)
    (h3 : ∀ b, v b 3#5 = BitVec.setWidth 64 FR)
    (Hf : l.headD false = true → ∀ T : Bool → State,
      (∀ b, SV (eB (E0 b) l.tail) (T b) 0x100b5cc#64 SP (m b) (upd (v b) 0#5 1#64) none (O b)) →
      TR k s T Q)
    (Hs : l.headD false = false → ∀ T : Bool → State,
      (∀ b, SV (eB (E0 b) l.tail) (T b) 0x100b5e0#64 SP ((m b).write32 A X1) (upd (v b) 0#5 0#64)
        none (O b)) → TR k s T Q) :
    TR k s S Q := by
  have hrS : ∀ b, (S b).mem.canRead A 4 = true := fun b => by
    rw [(hS b).mem]; exact Q772.canRead_rw (hrw b)
  refine stL hS hlt 0xa5cc (.ldxr .W32 true (.gpr 2#5) (.gpr 0#5)) 0x100b5d0#64 SP
    (fun b => (S b).regs.write 0#5 (BitVec.setWidth 64 FR))
    (fun b => upd (v b) 0#5 (BitVec.setWidth 64 FR)) [.memRead A 4] rfl (fun b => ?_)
    (fun b j => ?_) (fun b => ?_) (Q772.clean_read _ _) (fun T hT => ?_) (by decide) (by decide)
    (by decide) (by unfold InMain; decide) (by simp)
  · have e : (S b).mem.read32 A = FR := by rw [(hS b).mem]; exact hFR b
    rw [x_ldxr (S b) 2#5 0#5 true A rfl rfl (by rw [(hS b).regs, h2]) hal (hrS b), (hS b).pc,
      e, ← (hS b).sp]; rfl
  · show ((S b).regs.write 0#5 _).read j = _
    rw [rd_wr, (hS b).regs]; rfl
  · exact e_ldxr _ _ 2#5 0#5 true A (hS b).dit rfl (by rw [(hS b).regs, h2]) hal (hrS b)
  refine Q812L2.stF hT hlt 0xa5d0 (.addSubShift .W32 .SUBS .xzr (.gpr 3#5) (.gpr 0#5) .LSL 0) 0x100b5d4#64
    (fun _ => fsub32 (BitVec.setWidth 64 FR) (BitVec.setWidth 64 FR)) rfl
    (fun b => by simp [(hT b).regs, (hT b).pc, fsub32, h3]) (fun T1 hT1 => ?_)
  refine Q812CF4.sBc hT1 hlt 0xa5d4 .NE 0xffffffffffffffec#64 0x100b5d8#64 rfl
    (by simp only [ConditionHolds, Q812CF4.fsub32_z']; simp) (fun T hT' => ?_)
  clear hT hT1
  have hwT : ∀ b, (T b).mem.canWrite A 4 = true := fun b => by
    rw [(hT' b).mem]; exact Q772.canWrite_rw (hrw b)
  have ha2 : ∀ b, (T b).regs.read 2#5 = A := fun b => by rw [(hT' b).regs]; simp [upd, h2]
  cases hf : l.headD false
  · have hx : ∀ b, execInstPure (.stxr .W32 true (.gpr 0#5) (.gpr 2#5) (.gpr 1#5)) (T b) = xSa (T b) A :=
      fun b => x_stxrS (T b) 0#5 2#5 1#5 true A rfl rfl (ha2 b) rfl hal (hwT b)
        (by rw [(hT' b).excl]; exact hf)
    refine gst hT' hlt 0xa5d8 _ [.memWrite A 4] _ rfl hx
      (fun b => e_stxr _ _ 0#5 2#5 1#5 true A (hT' b).dit rfl (ha2 b) hal (hwT b))
      (Q772.clean_write _ _) ?_ (by decide) (by decide) (by decide) (by unfold InMain; decide)
      (by simp)
    have hU : ∀ b, SV (eB (E0 b) l.tail) (xSa (T b) A)
        0x100b5dc#64 SP ((m b).write32 A X1) (upd (v b) 0#5 0#64) none (O b) := fun b => by
      have H := hT' b
      refine ⟨(by show (T b).pc + 4#64 = _; rw [H.pc]; rfl), H.sp, ?_, fun j => ?_, (fun _ hp => by cases hp),
        H.vregs, H.status, H.dit, H.tp, H.fpsr, (by show (T b).exclFails.tail = _; rw [H.excl]), H.os, ?_⟩
      · show Mem.writeSized (T b).mem MemWidth.W32 A ((T b).regs.read 1#5) = _
        rw [H.mem, H.regs]
        simp only [upd, show (1#5 : BitVec 5) ≠ 0#5 by decide, if_false, h1]; rw [ws32]
      · show ((T b).regs.write 0#5 0#64).read j = _
        rw [rd_wr, H.regs]
        by_cases h0 : j = 0#5 <;> simp [upd, h0]
      · exact Q772.code_write32 _ H.code (hrw b)
    refine stJ_q837l hU hlt 0xa5dc (.cbz .W32 true (.gpr 0#5) 0xfffffffffffffff0#64) 0x100b5e0#64 rfl
      (fun b => by simp [(hU b).regs, (hU b).pc]) (fun T2 hT2 => Hs hf T2 hT2)
  · have hx : ∀ b, execInstPure (.stxr .W32 true (.gpr 0#5) (.gpr 2#5) (.gpr 1#5)) (T b) = xFa (T b) :=
      fun b => x_stxrF (T b) 0#5 2#5 1#5 true A rfl rfl (ha2 b) hal (hwT b)
        (by rw [(hT' b).excl]; exact hf)
    refine gst hT' hlt 0xa5d8 _ [.memWrite A 4] _ rfl hx
      (fun b => e_stxr _ _ 0#5 2#5 1#5 true A (hT' b).dit rfl (ha2 b) hal (hwT b))
      (Q772.clean_write _ _) ?_ (by decide) (by decide) (by decide) (by unfold InMain; decide)
      (by simp)
    have hU : ∀ b, SV (eB (E0 b) l.tail) (xFa (T b))
        0x100b5dc#64 SP (m b) (upd (v b) 0#5 1#64) none (O b) := fun b => by
      have H := hT' b
      refine ⟨(by show (T b).pc + 4#64 = _; rw [H.pc]; rfl), H.sp, H.mem, fun j => ?_, (fun _ hp => by cases hp),
        H.vregs, H.status, H.dit, H.tp, H.fpsr, (by show (T b).exclFails.tail = _; rw [H.excl]), H.os, H.code⟩
      show ((T b).regs.write 0#5 1#64).read j = _
      rw [rd_wr, H.regs]
      by_cases h0 : j = 0#5 <;> simp [upd, h0]
    refine stJ_q837l hU hlt 0xa5dc (.cbz .W32 true (.gpr 0#5) 0xfffffffffffffff0#64) 0x100b5cc#64 rfl
      (fun b => by simp [(hU b).regs, (hU b).pc]) (fun T2 hT2 => Hf hf T2 hT2)

/-- The loop, until the store succeeds. -/
theorem actLoop (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (hal : A &&& 3#64 = 0#64) (hrw : ∀ b, Q772.RwN (m b) A 4) (hFR : ∀ b, (m b).read32 A = FR)
    (H : ∀ (l : List Bool) (T : Bool → State), (∀ b, ∃ u : BitVec 5 → BitVec 64,
      SV (eB (E0 b) l) (T b) 0x100b5e0#64 SP ((m b).write32 A X1) u none (O b) ∧
      u 0#5 = 0#64 ∧ ∀ j : BitVec 5, j ≠ 0#5 → u j = v0 b j) → TR k s T Q) :
    ∀ (l : List Bool) (S : Bool → State) (v : Bool → BitVec 5 → BitVec 64),
      (∀ b, SV (eB (E0 b) l) (S b) 0x100b5cc#64 SP (m b) (v b) none (O b)) →
      (∀ b, v b 2#5 = A) → (∀ b, v b 1#5 = BitVec.setWidth 64 X1) →
      (∀ b, v b 3#5 = BitVec.setWidth 64 FR) →
      (∀ b (j : BitVec 5), j ≠ 0#5 → v b j = v0 b j) → TR k s S Q := by
  intro l
  induction l with
  | nil =>
    intro S v hS h2 h1 h3 hv
    refine actIter hlt hal hrw hFR [] S v hS h2 h1 h3 (fun h => by cases h) (fun _ T hT => H [] T
      (fun b => ⟨_, hT b, by simp [upd], fun j j0 => ?_⟩))
    simp [upd, j0, hv b j j0]
  | cons f l ih =>
    intro S v hS h2 h1 h3 hv
    refine actIter hlt hal hrw hFR (f :: l) S v hS h2 h1 h3 (fun _ T hT => ih T _ hT
      (fun b => by simp [upd, h2]) (fun b => by simp [upd, h1]) (fun b => by simp [upd, h3])
      (fun b j j0 => ?_))
      (fun _ T hT => H l T (fun b => ⟨_, hT b, by simp [upd], fun j j0 => ?_⟩))
    · simp [upd, j0, hv b j j0]
    · simp [upd, j0, hv b j j0]

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_K17
/-!
# q812 `nontrivial_free` (Brief S): `activate_group(new head)`, `0x100b584`–`0x100b4e4`

`actRun`: the new head `N = ctx.active[sc] ≠ 0` loaded, its `avail_mask` (0: the `cbnz` to the trap
is not taken), `act = (2 << N->mem->active_idx) - 1`, `freed_mask &= ~act` by the exclusive loop,
`avail_mask = act & freed`, back to `0x100b4e4`. `mAct m N FR ai`: the memory after.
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

theorem awc32_m1' (x : BitVec 32) : (AddWithCarry32 x 4294967294#32 true).fst = x - 1#32 := by
  unfold AddWithCarry32; simp; bv_omega

theorem awc32_neg (x : BitVec 32) : (AddWithCarry32 0#32 (~~~x) true).fst = 0#32 - x := by
  unfold AddWithCarry32; simp; bv_omega

section
variable {s : Bool → State} {k : State → State} {Q : (Bool → State) → Prop}
  {E0 : Bool → State} {SP : BitVec 64} {O : Bool → LinuxOsState}

theorem actRun' {sc : Nat} {N GN : BitVec 64} {FR : BitVec 32} {AI : BitVec 8} {l : List Bool}
    {S : Bool → State} {m : Bool → Memory}
    {v : Bool → BitVec 5 → BitVec 64} {ps : Bool → Option PState}
    (hS : ∀ b, SV (eB (E0 b) l) (S b) 0x100b584#64 SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (h48 : sc < 48)
    (v8 : ∀ b, v b 8#5 = BitVec.ofNat 64 sc) (v20 : ∀ b, v b 20#5 = 0x1011000#64)
    (hN0 : N ≠ 0#64)
    (hA : ∀ b, (m b).read64 (activeA sc) = N ∧ (m b).canRead (activeA sc) 8 = true)
    (hAv : ∀ b, (m b).read32 (N + 0x18#64) = 0#32 ∧ (m b).canRead (N + 0x18#64) 4 = true)
    (hG : ∀ b, (m b).read64 (N + 0x10#64) = GN ∧ (m b).canRead (N + 0x10#64) 8 = true)
    (hI : ∀ b, (m b).read8 (GN + 8#64) = AI ∧ (m b).canRead (GN + 8#64) 1 = true)
    (hF : ∀ b, (m b).read32 (N + 0x1c#64) = FR ∧ (m b).canRead (N + 0x1c#64) 4 = true)
    (hal : (N + 0x1c#64) &&& 3#64 = 0#64)
    (rF : ∀ b, Q772.RwN (m b) (N + 0x1c#64) 4) (rV : ∀ b, Q772.RwN (m b) (N + 0x18#64) 4)
    (H : ∀ (l' : List Bool) (T : Bool → State), (∀ b, ∃ w : BitVec 5 → BitVec 64,
      SV (eB (E0 b) l') (T b) 0x100b4e4#64 SP (mAct (m b) N FR (AI.toNat % 32)) w none (O b) ∧
      ∀ j : BitVec 5, 8 ≤ j.toNat → w j = v b j) → TR k s T Q) :
    TR k s S Q := by
  have eA : ∀ x : BitVec 64, x = BitVec.ofNat 64 (sc + 10) →
      0x1011218#64 + (x <<< 3) = activeA sc := by
    rintro x rfl
    simp [activeA, mallocCtxAddr]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  refine stR_q837l hS hlt 0xa584 (.addSubImm .W64 .ADD (.gpr 2#5) (.gpr 8#5) 0x00a#12 false) 0x100b588#64 2#5
    (fun _ => BitVec.ofNat 64 (sc + 10)) rfl
    (fun b => by
      rw [x_addi_q837l _ _ _ _ rfl rfl, (hS b).regs, (hS b).pc]
      simp [upd, v8 b]; congr 1; apply BitVec.eq_of_toNat_eq; simp) (fun T1 hT1 => ?_)
  refine stR_q837l hT1 hlt 0xa588 (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 20#5) 0x218#12 false) 0x100b58c#64 0#5
    (fun _ => 0x1011218#64) rfl
    (fun b => by rw [x_addi_q837l _ _ _ _ rfl rfl, (hT1 b).regs, (hT1 b).pc]; simp [upd, v20 b])
    (fun T2 hT2 => ?_)
  refine Q812CF4.sLd hT2 hlt 0xa58c .W64 .X64 4#5 (.RegOffset (.gpr 0#5) (.gpr 2#5) .UXTX 3)
    (activeA sc) (fun _ => N) rfl
    (fun b => by simp [(hT2 b).regs, upd]; exact eA _ rfl)
    (fun b => (hA b).2) (fun b => by simp [(hA b).1]) (fun T3 hT3 => ?_)
  refine stJ_q837l hT3 hlt 0xa590 (.cbz .W64 false (.gpr 4#5) 0xffffffffffffff54#64) 0x100b594#64 rfl
    (fun b => by
      rw [x_cbz64F _ 4#5 _ rfl (by rw [(hT3 b).regs]; simpa [upd] using hN0), (hT3 b).pc]; rfl)
    (fun T4 hT4 => ?_)
  refine Q812CF4.sLd hT4 hlt 0xa594 .W32 .W32 0#5 (.Offset (.gpr 4#5) 0x18#64) (N + 0x18#64)
    (fun _ => 0#64) rfl (fun b => by simp [(hT4 b).regs, upd])
    (fun b => (hAv b).2) (fun b => by simp [(hAv b).1]) (fun T5 hT5 => ?_)
  refine stJ_q837l hT5 hlt 0xa598 (.cbz .W32 true (.gpr 0#5) 0xfffffffffffffde4#64) 0x100b59c#64 rfl
    (fun b => by
      rw [x_cbnz32F _ 0#5 _ (by rw [(hT5 b).regs]; simp [upd]) rfl, (hT5 b).pc]; rfl)
    (fun T6 hT6 => ?_)
  refine Q812CF4.sLd hT6 hlt 0xa59c .W64 .X64 0#5 (.Offset (.gpr 4#5) 0x10#64) (N + 0x10#64)
    (fun _ => GN) rfl (fun b => by simp [(hT6 b).regs, upd])
    (fun b => (hG b).2) (fun b => by simp [(hG b).1]) (fun T7 hT7 => ?_)
  refine stR_q837l hT7 hlt 0xa5a0 (.moveWide .W32 .MOVZ (.gpr 5#5) 0x0002#16 0) 0x100b5a4#64 5#5
    (fun _ => 2#64) rfl (fun b => by simp [(hT7 b).pc, execMoveWide]) (fun T8 hT8 => ?_)
  refine stR_q837l hT8 hlt 0xa5a4 (.addSubImm .W64 .ADD (.gpr 2#5) (.gpr 4#5) 0x01c#12 false) 0x100b5a8#64 2#5
    (fun _ => N + 0x1c#64) rfl
    (fun b => by rw [x_addi_q837l _ _ _ _ rfl rfl, (hT8 b).regs, (hT8 b).pc]; simp [upd]) (fun T9 hT9 => ?_)
  refine Q812CF4.sLd hT9 hlt 0xa5a8 .W32 .B8 0#5 (.Offset (.gpr 0#5) 8#64) (GN + 8#64)
    (fun _ => BitVec.setWidth 64 AI) rfl (fun b => by simp [(hT9 b).regs, upd])
    (fun b => (hI b).2) (fun b => by simp [(hI b).1]) (fun T10 hT10 => ?_)
  refine stR_q837l hT10 hlt 0xa5ac (.bitfield .W64 .UBFM (.gpr 0#5) (.gpr 0#5) 0 4) 0x100b5b0#64 0#5
    (fun _ => BitVec.ofNat 64 (AI.toNat % 32)) rfl
    (fun b => by simp (config := {decide := true}) [(hT10 b).regs, (hT10 b).pc]; rw [Q812C.v1])
    (fun T11 hT11 => ?_)
  have mi : AI.toNat % 32 % 32 = AI.toNat % 32 := Nat.mod_mod_of_dvd _ (by decide)
  refine stR_q837l hT11 hlt 0xa5b0 (.dataProc2 .W32 .LSLV (.gpr 5#5) (.gpr 5#5) (.gpr 0#5)) 0x100b5b4#64 5#5
    (fun _ => BitVec.setWidth 64 (2#32 <<< (AI.toNat % 32))) rfl
    (fun b => by simp [(hT11 b).regs, (hT11 b).pc, mi]; done) (fun T12 hT12 => ?_)
  refine stR_q837l hT12 hlt 0xa5b4 (.addSubImm .W32 .SUB (.gpr 6#5) (.gpr 5#5) 0x001#12 false) 0x100b5b8#64 6#5
    (fun _ => BitVec.setWidth 64 (actM (AI.toNat % 32))) rfl
    (fun b => by simp [(hT12 b).regs, (hT12 b).pc, awc32_m1']; done) (fun T13 hT13 => ?_)
  refine stR_q837l hT13 hlt 0xa5b8 (.addSubShift .W32 .SUB (.gpr 5#5) .xzr (.gpr 5#5) .LSL 0) 0x100b5bc#64 5#5
    (fun _ => BitVec.setWidth 64 (0#32 - 2#32 <<< (AI.toNat % 32))) rfl
    (fun b => by simp [(hT13 b).regs, (hT13 b).pc, awc32_neg]) (fun T14 hT14 => ?_)
  refine stJ_q837l hT14 hlt 0xa5bc (.b 0x8#64) 0x100b5c4#64 rfl
    (fun b => by rw [k_x_b, (hT14 b).pc]; rfl) (fun T15 hT15 => ?_)
  refine Q812CF4.sLd hT15 hlt 0xa5c4 .W32 .W32 3#5 (.Offset (.gpr 4#5) 0x1c#64) (N + 0x1c#64)
    (fun _ => BitVec.setWidth 64 FR) rfl (fun b => by simp [(hT15 b).regs, upd])
    (fun b => (hF b).2) (fun b => by simp [(hF b).1]) (fun T16 hT16 => ?_)
  refine stR_q837l hT16 hlt 0xa5c8 (.logicalShift .W32 .AND (.gpr 1#5) (.gpr 3#5) (.gpr 5#5) .LSL 0) 0x100b5cc#64 1#5
    (fun _ => BitVec.setWidth 64 (FR &&& (0#32 - 2#32 <<< (AI.toNat % 32)))) rfl
    (fun b => by simp [(hT16 b).regs, (hT16 b).pc]) (fun T17 hT17 => ?_)
  refine actLoop (FR := FR) (X1 := FR &&& (0#32 - 2#32 <<< (AI.toNat % 32)))
    (v0 := fun b => upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd (v b) 2#5 (BitVec.ofNat 64 (sc + 10)))
      0#5 0x1011218#64) 4#5 N) 0#5 0#64) 0#5 GN) 5#5 2#64) 2#5 (N + 0x1c#64)) 0#5 (BitVec.setWidth 64 AI)) 0#5
      (BitVec.ofNat 64 (AI.toNat % 32))) 5#5 (BitVec.setWidth 64 (2#32 <<< (AI.toNat % 32)))) 6#5
      (BitVec.setWidth 64 (actM (AI.toNat % 32)))) 5#5
      (BitVec.setWidth 64 (0#32 - 2#32 <<< (AI.toNat % 32)))) 3#5 (BitVec.setWidth 64 FR)) 1#5
      (BitVec.setWidth 64 (FR &&& (0#32 - 2#32 <<< (AI.toNat % 32)))))
    hlt hal rF (fun b => (hF b).1) (fun l' T18 hT18 => ?_) l T17 _ (fun b => (hT17 b).weak)
    (fun b => by simp [upd]) (fun b => by simp [upd]) (fun b => by simp [upd]) (fun b j j0 => rfl)
  obtain ⟨u, hU⟩ := Q812CF4.bchoose hT18
  have hU1 := fun b => (hU b).1
  refine stR_q837l hU1 hlt 0xa5e0 (.logicalShift .W32 .AND (.gpr 3#5) (.gpr 6#5) (.gpr 3#5) .LSL 0) 0x100b5e4#64 3#5
    (fun _ => BitVec.setWidth 64 (actM (AI.toNat % 32) &&& FR)) rfl
    (fun b => by
      simp [(hU1 b).regs, (hU1 b).pc, (hU b).2.2 6#5 (by decide), (hU b).2.2 3#5 (by decide), upd]) (fun T19 hT19 => ?_)
  have rV' : ∀ b, Q772.RwN ((m b).write32 (N + 0x1c#64) (FR &&& (0#32 - 2#32 <<< (AI.toNat % 32))))
      (N + 0x18#64) 4 := fun b => Q772.rwN_write32 _ _ (rV b)
  refine Q812CF4.sSt_q837l hT19 hlt 0xa5e4 .W32 (.gpr 3#5) (.Offset (.gpr 4#5) 0x18#64) (N + 0x18#64)
    (fun _ => BitVec.setWidth 64 (actM (AI.toNat % 32) &&& FR)) rfl
    (fun b => by simp [(hT19 b).regs, upd, (hU b).2.2 4#5 (by decide)])
    (fun b => rV' b) (fun b => by simp [(hT19 b).regs, upd])
    (fun b => by rw [ws32]; exact Q772.code_write32 _ (hT19 b).code (rV' b)) (fun T20 hT20 => ?_)
  refine stJ_q837l hT20 hlt 0xa5e8 (.b 0xfffffffffffffefc#64) 0x100b4e4#64 rfl
    (fun b => by rw [k_x_b, (hT20 b).pc]; rfl) (fun T21 hT21 => H l' T21 (fun b =>
      ⟨upd (u b) 3#5 (BitVec.setWidth 64 (actM (AI.toNat % 32) &&& FR)), ?_, fun j h8 => ?_⟩))
  · have := (hT21 b).weak
    rw [ws32] at this
    exact this
  · have : ∀ c : BitVec 5, c.toNat < 8 → j ≠ c := by rintro c hc rfl; omega
    simp only [upd, this 3#5 (by decide), if_false]
    rw [(hU b).2.2 j (this 0#5 (by decide))]
    simp [upd, this 0#5 (by decide), this 1#5 (by decide), this 2#5 (by decide), this 3#5 (by decide),
      this 4#5 (by decide), this 5#5 (by decide), this 6#5 (by decide)]

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_K18
/-!
# q812 `nontrivial_free` (Brief S): `JC` (dequeue from a ring with other groups), `0x100b4b4`–`0x100b4f4`

`jcRun`: `m->prev->next = m->next; m->next->prev = m->prev`; if `ctx.active[sc] == m` then
`ctx.active[sc] = m->next`; `m->prev = m->next = 0`; if `m` was the head at entry,
`activate_group(new head)` (`actRun'`); then `scRun` to `0x100b4f4`. `mDq`, `mJC`: the memories.
`JCH`, `JC_of`: `JC k` from the reads on the frame memory and `TailH` at `0x100b4f4`.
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
  {E0 : Bool → State} {SP : BitVec 64} {O : Bool → LinuxOsState}

theorem jcRun {g : GroupDesc} {M AH Pv N GN U : BitVec 64} {FR : BitVec 32} {AI : BitVec 8}
    {l : List Bool} {S : Bool → State} {m : Bool → Memory}
    {v : Bool → BitVec 5 → BitVec 64} {ps : Bool → Option PState}
    (hS : ∀ b, SV (eB (E0 b) l) (S b) 0x100b4b4#64 SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (hli : g.lastIdx < 32) (h48 : g.sc < 48) (hfr : g.freeable = true)
    (v0 : ∀ b, v b 0#5 = AH) (v4 : ∀ b, v b 4#5 = N) (v8 : ∀ b, v b 8#5 = BitVec.ofNat 64 g.sc)
    (v19 : ∀ b, v b 19#5 = M) (v20 : ∀ b, v b 20#5 = 0x1011000#64)
    (hPv0 : ∀ b, (m b).read64 M = Pv ∧ (m b).canRead M 8 = true)
    (rPv8 : ∀ b, Q772.RwN (m b) (Pv + 8#64) 8)
    (hPv1 : ∀ b, ((m b).write64 (Pv + 8#64) N).read64 M = Pv ∧
      ((m b).write64 (Pv + 8#64) N).canRead M 8 = true)
    (rN : ∀ b, Q772.RwN (m b) N 8)
    (hAH2 : ∀ b, (mD1 (m b) Pv N).read64 (activeA g.sc) = AH ∧
      (mD1 (m b) Pv N).canRead (activeA g.sc) 8 = true)
    (hN2 : M = AH → ∀ b, (mD1 (m b) Pv N).read64 (M + 8#64) = N ∧
      (mD1 (m b) Pv N).canRead (M + 8#64) 8 = true)
    (rA : ∀ b, Q772.RwN (m b) (activeA g.sc) 8)
    (r0 : ∀ b, Q772.RwN (m b) M 8) (r8 : ∀ b, Q772.RwN (m b) (M + 8#64) 8)
    (hN0 : N ≠ 0#64)
    (hA4 : M = AH → ∀ b, (mDq (m b) M Pv N AH g.sc).read64 (activeA g.sc) = N ∧
      (mDq (m b) M Pv N AH g.sc).canRead (activeA g.sc) 8 = true)
    (hAv : M = AH → ∀ b, (mDq (m b) M Pv N AH g.sc).read32 (N + 0x18#64) = 0#32 ∧
      (mDq (m b) M Pv N AH g.sc).canRead (N + 0x18#64) 4 = true)
    (hG : M = AH → ∀ b, (mDq (m b) M Pv N AH g.sc).read64 (N + 0x10#64) = GN ∧
      (mDq (m b) M Pv N AH g.sc).canRead (N + 0x10#64) 8 = true)
    (hI : M = AH → ∀ b, (mDq (m b) M Pv N AH g.sc).read8 (GN + 8#64) = AI ∧
      (mDq (m b) M Pv N AH g.sc).canRead (GN + 8#64) 1 = true)
    (hF : M = AH → ∀ b, (mDq (m b) M Pv N AH g.sc).read32 (N + 0x1c#64) = FR ∧
      (mDq (m b) M Pv N AH g.sc).canRead (N + 0x1c#64) 4 = true)
    (hal : (N + 0x1c#64) &&& 3#64 = 0#64)
    (rF : M = AH → ∀ b, Q772.RwN (mDq (m b) M Pv N AH g.sc) (N + 0x1c#64) 4)
    (rV : M = AH → ∀ b, Q772.RwN (mDq (m b) M Pv N AH g.sc) (N + 0x18#64) 4)
    (hF16 : ∀ b, (mJC (m b) M Pv N AH g.sc FR (AI.toNat % 32)).read16 (M + 0x20#64) = Q812C.zF16 g ∧
      (mJC (m b) M Pv N AH g.sc FR (AI.toNat % 32)).canRead (M + 0x20#64) 2 = true)
    (hF8 : ∀ b, (mJC (m b) M Pv N AH g.sc FR (AI.toNat % 32)).read8 (M + 0x20#64) = Q812C.zF8 g ∧
      (mJC (m b) M Pv N AH g.sc FR (AI.toNat % 32)).canRead (M + 0x20#64) 1 = true)
    (hU : ∀ b, (mJC (m b) M Pv N AH g.sc FR (AI.toNat % 32)).read64 (usageA g.sc) = U ∧
      (mJC (m b) M Pv N AH g.sc FR (AI.toNat % 32)).canRead (usageA g.sc) 8 = true)
    (rU : ∀ b, Q772.RwN (mJC (m b) M Pv N AH g.sc FR (AI.toNat % 32)) (usageA g.sc) 8)
    (H : ∀ (l' : List Bool) (T : Bool → State), (∀ b, ∃ w : BitVec 5 → BitVec 64,
      SV (eB (E0 b) l') (T b) 0x100b4f4#64 SP
        ((mJC (m b) M Pv N AH g.sc FR (AI.toNat % 32)).write64 (usageA g.sc)
          (U - BitVec.ofNat 64 (g.lastIdx + 1))) w none (O b) ∧
        w 0#5 = BitVec.ofNat 64 g.sc ∧ w 19#5 = M ∧
      ∀ j : BitVec 5, 21 ≤ j.toNat → w j = v b j) → TR k s T Q) :
    TR k s S Q := by
  have eA : ∀ x : BitVec 64, x = BitVec.ofNat 64 (g.sc + 10) →
      0x1011218#64 + (x <<< 3) = activeA g.sc := by
    rintro x rfl
    simp [activeA, mallocCtxAddr]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  -- the tail from `0x100b4e4` on the memory `mJC`
  have K : ∀ (l' : List Bool) (T : Bool → State), (∀ b, ∃ w : BitVec 5 → BitVec 64,
      SV (eB (E0 b) l') (T b) 0x100b4e4#64 SP (mJC (m b) M Pv N AH g.sc FR (AI.toNat % 32)) w none (O b) ∧
      w 19#5 = M ∧ ∀ j : BitVec 5, 21 ≤ j.toNat → w j = v b j) → TR k s T Q := by
    intro l' T hT
    obtain ⟨w, hw⟩ := Q812CF4.bchoose hT
    refine scRun (fun b => (hw b).1) hlt hli h48 hfr (fun b => (hw b).2.1) hF16 hF8 hU rU
      (fun T2 hT2 => H l' T2 (fun b => ?_))
    obtain ⟨u, hu, h0, h19, hj⟩ := hT2 b
    exact ⟨u, hu, h0, h19, fun j h21 => (hj j h21).trans ((hw b).2.2 j h21)⟩
  -- ldr x2, [x19]; add x1, x20, #0x218; add x3, x8, #10; str x4, [x2, #8]
  refine Q812CF4.sLd hS hlt 0xa4b4 .W64 .X64 2#5 (.Offset (.gpr 19#5) 0#64) M (fun _ => Pv) rfl
    (fun b => by simp [(hS b).regs, v19]) (fun b => (hPv0 b).2) (fun b => by simp [(hPv0 b).1])
    (fun T1 hT1 => ?_)
  refine stR_q837l hT1 hlt 0xa4b8 (.addSubImm .W64 .ADD (.gpr 1#5) (.gpr 20#5) 0x218#12 false) 0x100b4bc#64 1#5
    (fun _ => 0x1011218#64) rfl
    (fun b => by rw [x_addi_q837l _ _ _ _ rfl rfl, (hT1 b).regs, (hT1 b).pc]; simp [upd, v20 b]) (fun T2 hT2 => ?_)
  refine stR_q837l hT2 hlt 0xa4bc (.addSubImm .W64 .ADD (.gpr 3#5) (.gpr 8#5) 0x00a#12 false) 0x100b4c0#64 3#5
    (fun _ => BitVec.ofNat 64 (g.sc + 10)) rfl
    (fun b => by
      rw [x_addi_q837l _ _ _ _ rfl rfl, (hT2 b).regs, (hT2 b).pc]
      simp [upd, v8 b]; congr 1; apply BitVec.eq_of_toNat_eq; simp) (fun T3 hT3 => ?_)
  refine Q812CF4.sSt_q837l hT3 hlt 0xa4c0 .X64 (.gpr 4#5) (.Offset (.gpr 2#5) 8#64) (Pv + 8#64) (fun _ => N) rfl
    (fun b => by simp [(hT3 b).regs, upd]) (fun b => rPv8 b) (fun b => by simp [(hT3 b).regs, upd, v4 b])
    (fun b => Q772.code_write64_q837l _ (hT3 b).code (rPv8 b)) (fun T4 hT4 => ?_)
  -- ldr x2, [x19]; str x2, [x4]
  refine Q812CF4.sLd hT4 hlt 0xa4c4 .W64 .X64 2#5 (.Offset (.gpr 19#5) 0#64) M (fun _ => Pv) rfl
    (fun b => by simp [(hT4 b).regs, upd, v19]) (fun b => by simpa [Mem.writeSized] using (hPv1 b).2)
    (fun b => by simpa [Mem.writeSized] using (hPv1 b).1) (fun T5 hT5 => ?_)
  have rN1 : ∀ b, Q772.RwN ((m b).write64 (Pv + 8#64) N) N 8 := fun b => Q772.rwN_write64_q837l _ _ (rN b)
  refine Q812CF4.sSt_q837l hT5 hlt 0xa4c8 .X64 (.gpr 2#5) (.Offset (.gpr 4#5) 0#64) N (fun _ => Pv) rfl
    (fun b => by simp [(hT5 b).regs, upd, v4 b]) (fun b => by simpa [Mem.writeSized] using rN1 b)
    (fun b => by simp [(hT5 b).regs, upd])
    (fun b => by simpa [Mem.writeSized] using Q772.code_write64_q837l _ (hT5 b).code (by simpa [Mem.writeSized] using rN1 b))
    (fun T6 hT6 => ?_)
  have hT6' : ∀ b, SV (eB (E0 b) l) (T6 b) 0x100b4cc#64 SP (mD1 (m b) Pv N)
      (upd (upd (upd (upd (v b) 2#5 Pv) 1#5 0x1011218#64) 3#5 (BitVec.ofNat 64 (g.sc + 10))) 2#5 Pv)
        (ps b) (O b) := fun b => by
    have := hT6 b; simp only [Mem.writeSized] at this; exact this
  -- ldr x2, [x1, x3, lsl #3]; cmp x19, x2; b.eq
  refine Q812CF4.sLd hT6' hlt 0xa4cc .W64 .X64 2#5 (.RegOffset (.gpr 1#5) (.gpr 3#5) .UXTX 3)
    (activeA g.sc) (fun _ => AH) rfl
    (fun b => by simp [(hT6' b).regs, upd]; exact eA _ rfl)
    (fun b => (hAH2 b).2) (fun b => by simp [(hAH2 b).1]) (fun T7 hT7 => ?_)
  refine Q812L2.stF hT7 hlt 0xa4d0 (.addSubShift .W64 .SUBS .xzr (.gpr 19#5) (.gpr 2#5) .LSL 0)
    0x100b4d4#64 (fun _ => fsub64 M AH) rfl
    (fun b => by simp [(hT7 b).regs, (hT7 b).pc, fsub64, upd, v19]) (fun T8 hT8 => ?_)
  have rM : ∀ b (x : Memory), x = mD1 (m b) Pv N → Q772.RwN x M 8 := fun b x e => by
    subst e; exact Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (r0 b))
  have rM8 : ∀ b (x : Memory), x = mD1 (m b) Pv N → Q772.RwN x (M + 8#64) 8 := fun b x e => by
    subst e; exact Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (r8 b))
  by_cases hh : M = AH
  · refine Q812CF4.sBc hT8 hlt 0xa4d4 .EQ 0xa4#64 0x100b578#64 rfl
      (by rw [Q812C.c_eq64]; simp [hh]) (fun T9 hT9 => ?_)
    refine Q812CF4.sLd hT9 hlt 0xa578 .W64 .X64 2#5 (.Offset (.gpr 19#5) 8#64) (M + 8#64) (fun _ => N) rfl
      (fun b => by simp [(hT9 b).regs, upd, v19]) (fun b => (hN2 hh b).2) (fun b => by simp [(hN2 hh b).1])
      (fun T10 hT10 => ?_)
    have rA1 : ∀ b, Q772.RwN (mD1 (m b) Pv N) (activeA g.sc) 8 := fun b =>
      Q772.rwN_write64_q837l _ _ (Q772.rwN_write64_q837l _ _ (rA b))
    refine Q812CF4.sSt_q837l hT10 hlt 0xa57c .X64 (.gpr 2#5) (.RegOffset (.gpr 1#5) (.gpr 3#5) .UXTX 3)
      (activeA g.sc) (fun _ => N) rfl
      (fun b => by simp [(hT10 b).regs, upd]; exact eA _ rfl) (fun b => rA1 b)
      (fun b => by simp [(hT10 b).regs, upd])
      (fun b => Q772.code_write64_q837l _ (hT10 b).code (rA1 b)) (fun T11 hT11 => ?_)
    refine stJ_q837l hT11 hlt 0xa580 (.b 0xffffffffffffff58#64) 0x100b4d8#64 rfl
      (fun b => by rw [k_x_b, (hT11 b).pc]; rfl) (fun T12 hT12 => ?_)
    refine sStpG hT12 hlt 0xa4d8 .xzr .xzr (.Offset (.gpr 19#5) 0#64) M (fun _ => 0#64) (fun _ => 0#64) rfl
      (fun b => by simp [(hT12 b).regs, upd, v19])
      (fun b => Q772.rwN_write64_q837l _ _ (rM b _ rfl)) (fun b => Q772.rwN_write64_q837l _ _ (rM8 b _ rfl))
      (fun b => by simp) (fun b => by simp) (fun T13 hT13 => ?_)
    have em : ∀ b, (((mD1 (m b) Pv N).writeSized .X64 (activeA g.sc) N).write64 M 0#64).write64 (M + 8#64) 0#64
        = mDq (m b) M Pv N AH g.sc := fun b => by
      unfold mDq; rw [if_pos hh]; rfl
    refine Q812L2.stF (fun b => (hT13 b).cast_q837l rfl rfl (em b) (fun _ => rfl)) hlt 0xa4dc
      (.addSubShift .W64 .SUBS .xzr (.gpr 19#5) (.gpr 0#5) .LSL 0)
      0x100b4e0#64 (fun _ => fsub64 M AH) rfl
      (fun b => by simp [(hT13 b).regs, (hT13 b).pc, fsub64, upd, v19, v0]) (fun T14 hT14 => ?_)
    refine Q812CF4.sBc hT14 hlt 0xa4e0 .EQ 0xa4#64 0x100b584#64 rfl
      (by rw [Q812C.c_eq64]; simp [hh]) (fun T15 hT15 => ?_)
    refine actRun' hT15 hlt h48 (fun b => by simp [upd, v8 b]) (fun b => by simp [upd, v20 b]) hN0 (hA4 hh)
      (hAv hh) (hG hh) (hI hh) (hF hh) hal (rF hh) (rV hh) (fun l' T16 hT16 => K l' T16 (fun b => ?_))
    obtain ⟨w, hw, hj⟩ := hT16 b
    have ej : mJC (m b) M Pv N AH g.sc FR (AI.toNat % 32) = mAct (mDq (m b) M Pv N AH g.sc) N FR (AI.toNat % 32) := by
      unfold mJC; rw [if_pos hh]
    refine ⟨w, by rw [ej]; exact hw, by rw [hj 19#5 (by decide)]; simp [upd, v19 b], fun j h21 => ?_⟩
    have : ∀ c : BitVec 5, c.toNat < 21 → j ≠ c := by rintro c hc rfl; omega
    rw [hj j (by omega)]
    simp [upd, this 1#5 (by decide), this 2#5 (by decide), this 3#5 (by decide)]
  · refine Q812CF4.sBc hT8 hlt 0xa4d4 .EQ 0xa4#64 0x100b4d8#64 rfl
      (by rw [Q812C.c_eq64]; simp [hh]) (fun T9 hT9 => ?_)
    refine sStpG hT9 hlt 0xa4d8 .xzr .xzr (.Offset (.gpr 19#5) 0#64) M (fun _ => 0#64) (fun _ => 0#64) rfl
      (fun b => by simp [(hT9 b).regs, upd, v19])
      (fun b => rM b _ rfl) (fun b => rM8 b _ rfl)
      (fun b => by simp) (fun b => by simp) (fun T13 hT13 => ?_)
    have em : (fun b => ((mD1 (m b) Pv N).write64 M 0#64).write64 (M + 8#64) 0#64)
        = fun b => mDq (m b) M Pv N AH g.sc := by
      funext b; unfold mDq; rw [if_neg hh]
    refine Q812L2.stF (fun b => (hT13 b).cast_q837l rfl rfl (congrFun em b) (fun _ => rfl)) hlt 0xa4dc
      (.addSubShift .W64 .SUBS .xzr (.gpr 19#5) (.gpr 0#5) .LSL 0)
      0x100b4e0#64 (fun _ => fsub64 M AH) rfl
      (fun b => by simp [(hT13 b).regs, (hT13 b).pc, fsub64, upd, v19, v0]) (fun T14 hT14 => ?_)
    refine Q812CF4.sBc hT14 hlt 0xa4e0 .EQ 0xa4#64 0x100b4e4#64 rfl
      (by rw [Q812C.c_eq64]; simp [hh]) (fun T15 hT15 => K l T15 (fun b => ?_))
    have ej : mJC (m b) M Pv N AH g.sc FR (AI.toNat % 32) = mDq (m b) M Pv N AH g.sc := by
      unfold mJC; rw [if_neg hh]
    refine ⟨_, by rw [ej]; exact (hT15 b).weak, by simp [upd, v19 b], fun j h21 => ?_⟩
    have : ∀ c : BitVec 5, c.toNat < 21 → j ≠ c := by rintro c hc rfl; omega
    simp [upd, this 1#5 (by decide), this 2#5 (by decide), this 3#5 (by decide)]

end


section
variable {k : State → State}

/-- `JC` from `JCH` on the frame memory and `TailH` at `0x100b4f4`. -/
theorem JC_of (h : ∀ env p s g h3 req off, JPre k env p s g h3 req off → g.sc < 48 → 0 < g.mapPages →
    g.nextMeta ≠ g.metaAddr → g.nextMeta ≠ 0#64 →
    ∃ Pv GN U FR AI q H P H' w A,
      JCH (fun b => nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g g.metaAddr
        (activeHeadMeta p.st g.sc) Pv g.nextMeta GN U FR AI ∧
      TailH env p s (fun b => (mJC (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr Pv
        g.nextMeta (activeHeadMeta p.st g.sc) g.sc FR (AI.toNat % 32)).write64
        (usageA g.sc) (U - BitVec.ofNat 64 (g.lastIdx + 1))) g g.metaAddr q H P H' w A) : JC k := by
  intro env p s g h3 req off J h48 hmp hnm hn0 T hT
  obtain ⟨Pv, GN, U, FR, AI, q, H, P, H', w, A, D, TH⟩ := h env p s g h3 req off J h48 hmp hnm hn0
  obtain ⟨c, V, -, -, -⟩ := J
  obtain ⟨v, hV⟩ := Q812CF4.bchoose hT
  have hlt := c.hlt TH.h32
  refine jcRun (E0 := s) (l := (s false).exclFails)
    (fun b => SV.rebase (hV b).1 rfl rfl rfl (c.excl b).symm) hlt TH.hli h48 TH.hfr
    (fun b => (hV b).2.2.1) (fun b => (hV b).2.2.2.2.1) (fun b => (hV b).2.2.2.2.2.1)
    (fun b => ((hV b).2.1).2.1) (fun b => (hV b).2.2.2.2.2.2)
    D.hPv0 D.rPv8 D.hPv1 D.rN D.hAH2 D.hN2 D.rA D.r0 D.r8 hn0 D.hA4 D.hAv D.hG D.hI D.hF D.hal D.rF D.rV
    D.hF16 D.hF8 D.hU D.rU (fun l' T1 hT1 => ?_)
  obtain ⟨u, hu⟩ := Q812CF4.bchoose hT1
  exact tailFreeH (E := fun b => eB (s b) l') c (fun b => ⟨rfl, rfl, rfl⟩) rfl (fun b => (hu b).1)
    (fun b => (hu b).2.1) (fun b => (hu b).2.2.1)
    (fun b j h21 h29 => by rw [(hu b).2.2.2 j h21]; exact ((hV b).2.1).2.2 j h21 h29) TH

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_K19
/-!
# q812 `nontrivial_free` (Brief S): `JA` (the `if (g->next)` join) for groups with their own mapping

`jd440`: `jdRun` from `0x100b440` (`x0` = the loaded head `= m`). `jaRing`: `0x100b49c`–`0x100b4b0`
(`active[sc]` loaded, `m == m->next`: to `0x100b440`; else to the dequeue at `0x100b4b4`).
`JAz k`: `JA` for `maplen = 0` (the nested case, not done here). `JA_of`: `JA k` from `JAz k` and,
for `0 < maplen`, the obligations of the three paths (`next = 0`: as `JB`; `next = m`: `JDH`;
otherwise `JCH` and the head read), each with `TailH` at `0x100b4f4`.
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

theorem jd440 {g : GroupDesc} {M U : BitVec 64} {S : Bool → State} {m : Bool → Memory}
    {v : Bool → BitVec 5 → BitVec 64} {ps : Bool → Option PState}
    (hS : ∀ b, SV (E b) (S b) 0x100b440#64 SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (hli : g.lastIdx < 32) (h48 : g.sc < 48) (hfr : g.freeable = true)
    (v0 : ∀ b, v b 0#5 = M)
    (v8 : ∀ b, v b 8#5 = BitVec.ofNat 64 g.sc) (v19 : ∀ b, v b 19#5 = M)
    (v20 : ∀ b, v b 20#5 = 0x1011000#64)
    (D : JDH m g M U)
    (H : ∀ T : Bool → State, (∀ b, ∃ w : BitVec 5 → BitVec 64,
      SV (E b) (T b) 0x100b4f4#64 SP
        ((mJD (m b) M g.sc).write64 (usageA g.sc) (U - BitVec.ofNat 64 (g.lastIdx + 1))) w
        none (O b) ∧ w 0#5 = BitVec.ofNat 64 g.sc ∧ w 19#5 = M ∧
      ∀ j : BitVec 5, 21 ≤ j.toNat → w j = v b j) → TR k s T Q) :
    TR k s S Q := by
  have eA : ∀ x : BitVec 64, x = BitVec.ofNat 64 (g.sc + 10) →
      0x1011218#64 + (x <<< 3) = activeA g.sc := by
    rintro x rfl
    simp [activeA, mallocCtxAddr]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  refine stR_q837l hS hlt 0xa440 (.addSubImm .W64 .ADD (.gpr 1#5) (.gpr 20#5) 0x218#12 false) 0x100b444#64 1#5
    (fun _ => 0x1011218#64) rfl
    (fun b => by rw [x_addi_q837l _ _ _ _ rfl rfl, (hS b).regs, (hS b).pc]; simp [upd, v20 b]) (fun T4 hT4 => ?_)
  refine stR_q837l hT4 hlt 0xa444 (.addSubImm .W64 .ADD (.gpr 2#5) (.gpr 8#5) 0x00a#12 false) 0x100b448#64 2#5
    (fun _ => BitVec.ofNat 64 (g.sc + 10)) rfl
    (fun b => by
      rw [x_addi_q837l _ _ _ _ rfl rfl, (hT4 b).regs, (hT4 b).pc]
      simp [upd, v8 b]; congr 1; apply BitVec.eq_of_toNat_eq; simp) (fun T5 hT5 => ?_)
  refine Q812CF4.sSt_q837l hT5 hlt 0xa448 .X64 .xzr (.RegOffset (.gpr 1#5) (.gpr 2#5) .UXTX 3)
    (activeA g.sc) (fun _ => 0#64) rfl
    (fun b => by simp [(hT5 b).regs, upd]; exact eA _ rfl)
    (fun b => D.rA b) (fun b => by simp)
    (fun b => Q772.code_write64_q837l _ (hT5 b).code (D.rA b)) (fun T6 hT6 => ?_)
  refine stJ_q837l hT6 hlt 0xa44c (.b 0x8c#64) 0x100b4d8#64 rfl
    (fun b => by rw [k_x_b, (hT6 b).pc]; rfl) (fun T7 hT7 => ?_)
  refine sStpG hT7 hlt 0xa4d8 .xzr .xzr (.Offset (.gpr 19#5) 0#64) M (fun _ => 0#64) (fun _ => 0#64) rfl
    (fun b => by simp [(hT7 b).regs, upd, v19])
    (fun b => Q772.rwN_write64_q837l _ _ (D.r0 b)) (fun b => Q772.rwN_write64_q837l _ _ (D.r8 b))
    (fun b => by simp) (fun b => by simp) (fun T8 hT8 => ?_)
  have hT8' : ∀ b, SV (E b) (T8 b) 0x100b4dc#64 SP (mJD (m b) M g.sc)
      (upd (upd (v b) 1#5 0x1011218#64) 2#5 (BitVec.ofNat 64 (g.sc + 10))) (ps b) (O b) := hT8
  refine Q812L2.stF hT8' hlt 0xa4dc (.addSubShift .W64 .SUBS .xzr (.gpr 19#5) (.gpr 0#5) .LSL 0)
    0x100b4e0#64 (fun _ => fsub64 M M) rfl
    (fun b => by simp [(hT8' b).regs, (hT8' b).pc, fsub64, upd, v19, v0]) (fun T9 hT9 => ?_)
  refine Q812CF4.sBc hT9 hlt 0xa4e0 .EQ 0xa4#64 0x100b584#64 rfl
    (by rw [Q812C.c_eq64]; simp) (fun T10 hT10 => ?_)
  refine stR_q837l hT10 hlt 0xa584 (.addSubImm .W64 .ADD (.gpr 2#5) (.gpr 8#5) 0x00a#12 false) 0x100b588#64 2#5
    (fun _ => BitVec.ofNat 64 (g.sc + 10)) rfl
    (fun b => by
      rw [x_addi_q837l _ _ _ _ rfl rfl, (hT10 b).regs, (hT10 b).pc]
      simp [upd, v8 b]; congr 1; apply BitVec.eq_of_toNat_eq; simp) (fun T11 hT11 => ?_)
  refine stR_q837l hT11 hlt 0xa588 (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 20#5) 0x218#12 false) 0x100b58c#64 0#5
    (fun _ => 0x1011218#64) rfl
    (fun b => by rw [x_addi_q837l _ _ _ _ rfl rfl, (hT11 b).regs, (hT11 b).pc]; simp [upd, v20 b])
    (fun T12 hT12 => ?_)
  refine Q812CF4.sLd hT12 hlt 0xa58c .W64 .X64 4#5 (.RegOffset (.gpr 0#5) (.gpr 2#5) .UXTX 3)
    (activeA g.sc) (fun _ => 0#64) rfl
    (fun b => by simp [(hT12 b).regs, upd]; exact eA _ rfl)
    (fun b => (D.hA2 b).2) (fun b => by simp [(D.hA2 b).1]) (fun T13 hT13 => ?_)
  refine stJ_q837l hT13 hlt 0xa590 (.cbz .W64 false (.gpr 4#5) 0xffffffffffffff54#64) 0x100b4e4#64 rfl
    (fun b => by
      rw [x_cbz64T _ 4#5 _ rfl (by rw [(hT13 b).regs]; simp [upd]), (hT13 b).pc]; rfl)
    (fun T14 hT14 => ?_)
  refine scRun hT14 hlt hli h48 hfr (fun b => by simp [upd, v19 b]) D.hF16 D.hF8 D.hU D.rU
    (fun T15 hT15 => H T15 (fun b => ?_))
  obtain ⟨w, hw, h0, h19, hj⟩ := hT15 b
  refine ⟨w, hw, h0, h19, fun j h21 => ?_⟩
  have : ∀ c : BitVec 5, c.toNat < 21 → j ≠ c := by rintro c hc rfl; omega
  rw [hj j h21]
  simp [upd, this 0#5 (by decide), this 1#5 (by decide), this 2#5 (by decide), this 4#5 (by decide)]

end


theorem x_cbnz64T (u : State) (r : BitVec 5) (off : BitVec 64) (hr : (r == 31#5) = false)
    (h : u.regs.read r ≠ 0#64) :
    execInstPure (.cbz .W64 true (.gpr r) off) u = { u with pc := u.pc + off } := by
  simp [execInstPure, CpuState.readReg, CpuState.readReg64, hr, h, CpuState.setPC]

section
variable {k : State → State}

/-- `JA` from the nested case and the three paths' obligations for groups with their own mapping. -/
theorem JA_of (hz : JAz k)
    (hB : ∀ env p s g h3 req off, JPre k env p s g h3 req off → g.sc < 48 → 0 < g.mapPages →
      g.nextMeta = 0#64 →
      ∃ q H P H' w A, TailH env p s (fun b => (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)).write64
        (usageA g.sc) (p.st.usageByClass.getD g.sc 0#64 - BitVec.ofNat 64 (g.lastIdx + 1))) g
        g.metaAddr q H P H' w A)
    (hD : ∀ env p s g h3 req off, JPre k env p s g h3 req off → g.sc < 48 → 0 < g.mapPages →
      g.nextMeta = g.metaAddr →
      ∃ U q H P H' w A, JDH (fun b => nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g g.metaAddr U ∧
        TailH env p s (fun b => (mJD (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr g.sc).write64
          (usageA g.sc) (U - BitVec.ofNat 64 (g.lastIdx + 1))) g g.metaAddr q H P H' w A)
    (hC : ∀ env p s g h3 req off, JPre k env p s g h3 req off → g.sc < 48 → 0 < g.mapPages →
      g.nextMeta ≠ g.metaAddr → g.nextMeta ≠ 0#64 →
      ∃ Pv GN U FR AI q H P H' w A,
        (∀ b, (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)).read64 (activeA g.sc) =
          activeHeadMeta p.st g.sc ∧
          (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)).canRead (activeA g.sc) 8 = true) ∧
        JCH (fun b => nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g g.metaAddr
          (activeHeadMeta p.st g.sc) Pv g.nextMeta GN U FR AI ∧
        TailH env p s (fun b => (mJC (nM (s b) ((s false).sp + 0xffffffffffffffe0#64)) g.metaAddr Pv
          g.nextMeta (activeHeadMeta p.st g.sc) g.sc FR (AI.toNat % 32)).write64
          (usageA g.sc) (U - BitVec.ofNat 64 (g.lastIdx + 1))) g g.metaAddr q H P H' w A) :
    JA k := by
  intro env p s g h3 req off J h48 hcase T hT
  by_cases hm0 : g.mapPages = 0
  · exact hz env p s g h3 req off J h48 hm0 T hT
  have hmp : 0 < g.mapPages := Nat.pos_of_ne_zero hm0
  obtain ⟨c, V, -, -, -⟩ := id J
  obtain ⟨v, hV⟩ := Q812CF4.bchoose hT
  have hS := fun b => (hV b).1
  have v19 : ∀ b, v b 19#5 = g.metaAddr := fun b => ((hV b).2.1).2.1
  have vh := fun b => ((hV b).2.1).2.2
  have v4 : ∀ b, v b 4#5 = g.nextMeta := fun b => (hV b).2.2.2.1
  have v8 : ∀ b, v b 8#5 = BitVec.ofNat 64 g.sc := fun b => (hV b).2.2.2.2.2
  by_cases hn0 : g.nextMeta = 0#64
  · obtain ⟨q, H, P, H', w, A, TH⟩ := hB env p s g h3 req off J h48 hmp hn0
    have hlt := c.hlt TH.h32
    refine stJ_q837l hS hlt 0xa3d8 (.cbz .W64 true (.gpr 4#5) 0xc4#64) 0x100b3dc#64 rfl
      (fun b => by rw [x_cbnz64F _ 4#5 _ rfl (by rw [(hS b).regs, v4 b, hn0]), (hS b).pc]; rfl)
      (fun T1 hT1 => ?_)
    have hU := fun b => Q812C.u64_read (c.ctx64 V b (j := 0x1d0 + 8 * g.sc) (by omega)
      (ctx_use (c.mb b).1.1 g.sc h48))
    have rU := fun b => Q812C.rwN_of (c.ctx64 V b (j := 0x1d0 + 8 * g.sc) (by omega)
      (ctx_use (c.mb b).1.1 g.sc h48)) 8 (by simp [leBytes64])
    refine usageRun hT1 hlt h48 TH.hli v8 (fun b => (hV b).2.2.2.2.1) hU rU (fun T2 hT2 => ?_)
    obtain ⟨u, hu⟩ := Q812CF4.bchoose hT2
    exact tailFreeH c (fun b => ⟨rfl, rfl, rfl⟩) (c.excl true).symm (fun b => (hu b).1)
      (fun b => by rw [(hu b).2.2 0#5 (by decide) (by decide) (by decide) (by decide)]; exact (hV b).2.2.1)
      (fun b => by rw [(hu b).2.2 19#5 (by decide) (by decide) (by decide) (by decide)]; exact v19 b)
      (fun b j h21 h29 => by
        have : ∀ c : BitVec 5, c.toNat < 21 → j ≠ c := by rintro c hc rfl; omega
        rw [(hu b).2.2 j (this _ (by decide)) (this _ (by decide)) (this _ (by decide)) (this _ (by decide))]
        exact vh b j h21 h29) TH
  -- `g->next != 0`: to `0x100b49c`
  have hlt := c.hlt (c.win V).1
  refine stJ_q837l hS hlt 0xa3d8 (.cbz .W64 true (.gpr 4#5) 0xc4#64) 0x100b49c#64 rfl
    (fun b => by rw [x_cbnz64T _ 4#5 _ rfl (by rw [(hS b).regs, v4 b]; exact hn0), (hS b).pc]; rfl)
    (fun T1 hT1 => ?_)
  refine stR_q837l hT1 hlt 0xa49c (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 8#5) 0x00a#12 false) 0x100b4a0#64 0#5
    (fun _ => BitVec.ofNat 64 (g.sc + 10)) rfl
    (fun b => by
      rw [x_addi_q837l _ _ _ _ rfl rfl, (hT1 b).regs, (hT1 b).pc]
      simp [upd, v8 b]; congr 1; apply BitVec.eq_of_toNat_eq; simp) (fun T2 hT2 => ?_)
  refine stR_q837l hT2 hlt 0xa4a0 (.adr true (.gpr 20#5) 0x6000#64) 0x100b4a4#64 20#5
    (fun _ => 0x1011000#64) rfl (fun b => by rw [x_adrp _ _ _ rfl, (hT2 b).pc]; rfl) (fun T3 hT3 => ?_)
  refine stR_q837l hT3 hlt 0xa4a4 (.addSubImm .W64 .ADD (.gpr 1#5) (.gpr 20#5) 0x218#12 false) 0x100b4a8#64 1#5
    (fun _ => 0x1011218#64) rfl
    (fun b => by rw [x_addi_q837l _ _ _ _ rfl rfl, (hT3 b).regs, (hT3 b).pc]; simp [upd]) (fun T4 hT4 => ?_)
  refine Q812L2.stF hT4 hlt 0xa4a8 (.addSubShift .W64 .SUBS .xzr (.gpr 19#5) (.gpr 4#5) .LSL 0)
    0x100b4ac#64 (fun _ => fsub64 g.metaAddr g.nextMeta) rfl
    (fun b => by simp [(hT4 b).regs, (hT4 b).pc, fsub64, upd, v19, v4]) (fun T5 hT5 => ?_)
  have eA : ∀ x : BitVec 64, x = BitVec.ofNat 64 (g.sc + 10) →
      0x1011218#64 + (x <<< 3) = activeA g.sc := by
    rintro x rfl
    simp [activeA, mallocCtxAddr]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  by_cases hnm : g.nextMeta = g.metaAddr
  · obtain ⟨U, q, H, P, H', w, A, D, TH⟩ := hD env p s g h3 req off J h48 hmp hnm
    refine Q812CF4.sLd hT5 hlt 0xa4ac .W64 .X64 0#5 (.RegOffset (.gpr 1#5) (.gpr 0#5) .UXTX 3)
      (activeA g.sc) (fun _ => g.metaAddr) rfl
      (fun b => by simp [(hT5 b).regs, upd]; exact eA _ rfl)
      (fun b => (D.hA b).2) (fun b => by simp [(D.hA b).1]) (fun T6 hT6 => ?_)
    refine Q812CF4.sBc hT6 hlt 0xa4b0 .EQ 0xffffffffffffff90#64 0x100b440#64 rfl
      (by rw [Q812C.c_eq64]; simp [hnm]) (fun T7 hT7 => ?_)
    refine jd440 hT7 hlt TH.hli h48 TH.hfr (fun b => by simp [upd]) (fun b => by simp [upd, v8 b])
      (fun b => by simp [upd, v19 b]) (fun b => by simp [upd]) D (fun T8 hT8 => ?_)
    obtain ⟨u, hu⟩ := Q812CF4.bchoose hT8
    exact tailFreeH c (fun b => ⟨rfl, rfl, rfl⟩) (c.excl true).symm (fun b => (hu b).1)
      (fun b => (hu b).2.1) (fun b => (hu b).2.2.1)
      (fun b j h21 h29 => by
        have : ∀ c : BitVec 5, c.toNat < 21 → j ≠ c := by rintro c hc rfl; omega
        rw [(hu b).2.2.2 j h21]; simp [upd, this 0#5 (by decide), this 1#5 (by decide),
          this 20#5 (by decide)]; exact vh b j h21 h29) TH
  · obtain ⟨Pv, GN, U, FR, AI, q, H, P, H', w, A, hAH, D, TH⟩ := hC env p s g h3 req off J h48 hmp hnm hn0
    refine Q812CF4.sLd hT5 hlt 0xa4ac .W64 .X64 0#5 (.RegOffset (.gpr 1#5) (.gpr 0#5) .UXTX 3)
      (activeA g.sc) (fun _ => activeHeadMeta p.st g.sc) rfl
      (fun b => by simp [(hT5 b).regs, upd]; exact eA _ rfl)
      (fun b => (hAH b).2) (fun b => by simp [(hAH b).1]) (fun T6 hT6 => ?_)
    refine Q812CF4.sBc hT6 hlt 0xa4b0 .EQ 0xffffffffffffff90#64 0x100b4b4#64 rfl
      (by rw [Q812C.c_eq64]; simp [Ne.symm hnm]) (fun T7 hT7 => ?_)
    refine jcRun (E0 := s) (l := (s false).exclFails)
      (fun b => SV.rebase (hT7 b) rfl rfl rfl (c.excl b).symm) hlt TH.hli h48 TH.hfr
      (fun b => by simp [upd]) (fun b => by simp [upd, v4 b]) (fun b => by simp [upd, v8 b])
      (fun b => by simp [upd, v19 b]) (fun b => by simp [upd])
      D.hPv0 D.rPv8 D.hPv1 D.rN D.hAH2 D.hN2 D.rA D.r0 D.r8 hn0 D.hA4 D.hAv D.hG D.hI D.hF D.hal D.rF D.rV
      D.hF16 D.hF8 D.hU D.rU (fun l' T8 hT8 => ?_)
    obtain ⟨u, hu⟩ := Q812CF4.bchoose hT8
    exact tailFreeH (E := fun b => eB (s b) l') c (fun b => ⟨rfl, rfl, rfl⟩) rfl (fun b => (hu b).1)
      (fun b => (hu b).2.1) (fun b => (hu b).2.2.1)
      (fun b j h21 h29 => by
        have : ∀ c : BitVec 5, c.toNat < 21 → j ≠ c := by rintro c hc rfl; omega
        rw [(hu b).2.2.2 j h21]; simp [upd, this 0#5 (by decide), this 1#5 (by decide),
          this 20#5 (by decide)]; exact vh b j h21 h29) TH

end

end Q812NF
end

section
-- module Solutions.Q837L.Q812.NtFree_K20
/-!
# q812 `nontrivial_free` (Brief S): the published statement from the remaining obligations

`OB`, `OC`, `OD`, `OE`: the memory/model obligations of `free_group` for a group with its own
mapping, at the join points `0x100b3dc`/`0x100b3d8` (`next = 0`), `0x100b4b4`/`0x100b49c`
(`next ∉ {0, m}`), `0x100b434`/`0x100b440` (`next = m`), `0x100b7c8` (`sc > 47`): the reads
`JCH`/`JDH` on the frame memory and `TailH` on the memory at `0x100b4f4`. `JAz`: the nested case.
`nf_of_obl`: the published statement's type from them.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2 Q812Rq Q812CF

set_option maxRecDepth 100000
set_option linter.unusedVariables false

namespace Q812NF

open Q812C (TR)
open Q812L2

variable {k : State → State}

theorem joins_of (hz : JAz k) (hb : OB k) (hc : OC k) (hd : OD k) (he : OE k) :
    JA k ∧ JB k ∧ JC k ∧ JD k ∧ JE k :=
  ⟨JA_of hz hb hd hc, JB_of hb,
    JC_of (fun env p s g h3 req off J h48 hmp hnm hn0 => by
      obtain ⟨Pv, GN, U, FR, AI, q, H, P, H', w, A, -, D, TH⟩ := hc env p s g h3 req off J h48 hmp hnm hn0
      exact ⟨Pv, GN, U, FR, AI, q, H, P, H', w, A, D, TH⟩),
    JD_of hd, JE_of he⟩

/-- The published statement's type from the nested case and the obligations. -/
theorem nf_of_obl_q837l_oai (h : ∀ k, Arm64Ct.KernelOk k → JAz k ∧ OB k ∧ OC k ∧ OD k ∧ OE k) :
    ∀ k, Arm64Ct.KernelOk k → ∀ env,
      Arm64Ct.CtCallOut ImageLoaded EnvOk EnvKept [0x100ba94#64, 0x100b724#64] InMain
        (Arm64Ct.kernelProgram k) 0x100b320#64
        (fun (p : MArgs) s =>
          Vacated p.st p.gPos p.idx ∧ AvailNotLazy s p.st ∧ MBody env p.L p.st p.rs p.fl s ∧
            MSecPre env p s ∧
          ¬ p.sec.regs 0 ∧ ¬ p.sec.regs 1 ∧
          ∃ g, p.st.groups[p.gPos]? = some g ∧ s.regs.read 0 = g.metaAddr ∧
            s.regs.read 1 = BitVec.ofNat 64 p.idx ∧ StackOk p.stackLo (ntFreeStack g.sc) s)
        (fun p => p.sec) (fun p _ s₀ _ => mSecOut p (fun i => i = 0#5 ∨ i = 1#5) s₀)
        (fun p (w : MOut) s₀ s =>
          MCallPost env p.L p.st p.rs p.fl p.stackLo s₀ s ∧
          (∀ a, s.mem.perm a = s₀.mem.perm a ∧ s.mem.vmMeta a = s₀.mem.vmMeta a) ∧
          s.physMemAvail = s₀.physMemAvail ∧ s.os.brk = s₀.os.brk ∧
          w.rs = p.rs ∧
          Mng.StateInv w.st ∧ AvailNotLazy s w.st ∧ MExtraInv w.st ∧ NoEmptyTrimmed w.st ∧
          MBody env p.L w.st p.rs p.fl s ∧
          FreedMap env p.L p.st w.st p.rs (s.regs.read 0) (s.regs.read 1)) :=
  nf_of_joins (fun k hk => let H := h k hk; joins_of H.1 H.2.1 H.2.2.1 H.2.2.2.1 H.2.2.2.2)

end Q812NF
end

theorem solution : type_of% @Q812NF.nf_of_obl_q837l_oai := @Q812NF.nf_of_obl_q837l_oai
