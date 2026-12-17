-- Prove2me | solution 1 for Q812AS.segB_q851l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T14:56:50.805531+00:00
-- url     : https://prove2.me/submissions/5e3e38b8-6669-482c-808d-a770270fb380

import Std.Tactic.BVDecide
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4
import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2
import Definitions.hex_9a.hex_61.Def_ChachaPolyCt_StateInvTrim
import Definitions.hex_a2.hex_13.Def_Q851L000
import Theorems.hex_56.hex_57.Thm_Arm64Ct_treach_step

section
-- module Solutions.Q851L.Q772.Mem
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
/-!
# q771: reads over writes, and what writes keep
-/

open Arm64 ChachaPolyCt

namespace Q772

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



theorem code_write32 {m : Memory} {a : BitVec 64} (v : BitVec 32) (h : Code m) (ha : RwN m a 4) :
    Code (m.write32 a v) := by
  unfold Mem.write32
  have k : ∀ i, i < 4 → IsRw m (a + BitVec.ofNat 64 i) := ha
  refine code_write8 _ (code_write8 _ (code_write8 _ (code_write8 _ h ?_) ?_) ?_) ?_
  · exact k 0 (by omega)
  · exact isRw_write8 _ _ _ _ (k 1 (by omega))
  · exact isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (k 2 (by omega)))
  · exact isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (k 3 (by omega))))

theorem code_write64 {m : Memory} {a : BitVec 64} (v : BitVec 64) (h : Code m) (ha : RwN m a 8) :
    Code (m.write64 a v) := by
  unfold Mem.write64
  have k : ∀ i, i < 8 → IsRw m (a + BitVec.ofNat 64 i) := ha
  refine code_write8 _ (code_write8 _ (code_write8 _ (code_write8 _ (code_write8 _ (code_write8 _
    (code_write8 _ (code_write8 _ h ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact k 0 (by omega)
  · exact isRw_write8 _ _ _ _ (k 1 (by omega))
  · exact isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (k 2 (by omega)))
  · exact isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (k 3 (by omega))))
  · exact isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _
      (k 4 (by omega)))))
  · exact isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _
      (isRw_write8 _ _ _ _ (k 5 (by omega))))))
  · exact isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _
      (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (k 6 (by omega)))))))
  · exact isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _
      (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (isRw_write8 _ _ _ _ (k 7 (by omega))))))))

end Q772
end

section
-- module Solutions.Q851L.Q772.Exec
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

/-! ## Register-only and control-flow instructions -/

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
-- module Solutions.Q851L.Q772.Wrote
attribute [-simp] _root_.Q812Sv.wrap_dit _root_.Q812Sv.wrap_os _root_.Q812Sv.wrap_pc _root_.Q812Sv.wrap_pstate _root_.Q812Sv.wrap_regs _root_.Q812Sv.wrap_sp _root_.Q812Sv.wrap_status _root_.Q812Sv.wrap_tp _root_.Q812Sv.wrap_vregs
open Arm64 ChachaPolyCt

namespace Q772

theorem isRw_congr {m m' : Memory} {a : BitVec 64}
    (h : m'.perm a = m.perm a ∧ m'.vmMeta a = m.vmMeta a) (hm : IsRw m a) : IsRw m' a := by
  refine ⟨h.1.trans hm.1, ?_⟩
  obtain ⟨hp, hv⟩ := h
  obtain ⟨hp0, h2⟩ := hm
  unfold Mem.perm at hp hp0
  unfold Mem.vmMeta at hv
  unfold Mem.metaReadable at h2 ⊢
  rcases hc : m.cells a with _ | ⟨_ | ⟨p0, v0⟩, b0⟩ <;> rw [hc] at hp hp0 hv h2 <;> simp at hp0
  rcases hc' : m'.cells a with _ | ⟨_ | ⟨p1, v1⟩, b1⟩ <;> rw [hc'] at hp hv <;> simp at hp hv
  simp only [] at h2 ⊢
  rw [hv]; exact h2


theorem Wrote.refl (A : BitVec 64 → Prop) (m : Memory) : Wrote A m m :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

theorem Wrote.trans {A : BitVec 64 → Prop} {m1 m2 m3 : Memory} (h : Wrote A m1 m2)
    (g : Wrote A m2 m3) : Wrote A m1 m3 :=
  ⟨fun x => (g.perm x).trans (h.perm x), fun x => (g.vm x).trans (h.vm x),
    fun x hx => (g.rd x hx).trans (h.rd x hx)⟩

theorem Wrote.isRw {A : BitVec 64 → Prop} {m m' : Memory} (h : Wrote A m m') {x : BitVec 64}
    (hx : IsRw m x) : IsRw m' x := isRw_congr ⟨h.perm x, h.vm x⟩ hx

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
  w.trans (Wrote.w8 v (ha i hi) (w.isRw (h i hi)))

theorem Wrote.w32 {A : BitVec 64 → Prop} {m : Memory} {a : BitVec 64} (v : BitVec 32)
    (ha : InSet A a 4) (h : RwN m a 4) : Wrote A m (m.write32 a v) := by
  unfold Mem.write32
  exact ((((Wrote.refl A m).next ha h (i := 0) (by omega) _).next ha h (i := 1) (by omega) _).next
    ha h (i := 2) (by omega) _).next ha h (i := 3) (by omega) _

theorem Wrote.w64 {A : BitVec 64 → Prop} {m : Memory} {a : BitVec 64} (v : BitVec 64)
    (ha : InSet A a 8) (h : RwN m a 8) : Wrote A m (m.write64 a v) := by
  unfold Mem.write64
  exact ((((((((Wrote.refl A m).next ha h (i := 0) (by omega) _).next ha h (i := 1) (by omega) _).next
    ha h (i := 2) (by omega) _).next ha h (i := 3) (by omega) _).next ha h (i := 4) (by omega) _).next
    ha h (i := 5) (by omega) _).next ha h (i := 6) (by omega) _).next ha h (i := 7) (by omega) _


end Q772
end

section
-- module Solutions.Q851L.Q812.Wrap2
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

/-! ## The states of the prefix -/

/-! ## What the stack writes keep -/

/-! ## `realloc(NULL, n)` -/

end Q812W2
end

section
-- module Solutions.Q851L.Q812.Calloc1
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
end

section
-- module Solutions.Q851L.Q812.Frame2
open ChachaPolyCt Arm64 Mng

set_option linter.unusedVariables false

namespace Q812Fr2

/-! ## Generic list and arithmetic facts -/

theorem add_ofNat_add (a : BitVec 64) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  bv_omega

/-! ## Geometry of groups -/


/-! ## User blocks -/


/-! ## Memory transfer -/

/-! ## Groups in memory -/


/-! ## The context and `meta` areas -/

/-! ## The `auxv` clauses -/


/-! ## Static bytes -/

end Q812Fr2
end

section
-- module Solutions.Q851L.Q812.Calloc3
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

/-! ## The flags word of a `meta` -/

/-! ## Read-only data: the size-class table -/

/-! ## Facts of a group -/

/-! ## The leaf's numeric hypotheses and its result -/

/-! ## The leaf's reads in two memories that agree on them -/

/-! ## The leaf's reads are the allocator's or the image's -/

end Q812C
end

section
-- module Solutions.Q851L.Q812.Realloc3S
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
-- module Solutions.Q851L.Q812.L2Step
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

/-- A register write `d := x b`, no flags, no effects, next pc `Y`. -/
theorem stR {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}
    (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (o : Nat) (i : Instr) (Y : BitVec 64) (d : BitVec 5) (x : Bool → BitVec 64)
    (hdec : decode (Q772.word o) = some i)
    (hx : ∀ b, execInstPure i (S b) = { S b with regs := (S b).regs.write d (x b), pc := Y })
    (h : ∀ T : Bool → State,
      (∀ b, SV (E b) (T b) Y SP (m b) (upd (v b) d (x b)) (ps b) (O b)) → TR k s T Q)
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
    · exact H.regs j, H.fl, H.vregs, H.status, H.dit, H.tp, H.fpsr, H.excl, H.os, H.code⟩

/-- A jump to `Y` (registers, flags, memory unchanged), no effects. -/
theorem stJ {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {X SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}
    (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (o : Nat) (i : Instr) (Y : BitVec 64)
    (hdec : decode (Q772.word o) = some i)
    (hx : ∀ b, execInstPure i (S b) = { S b with pc := Y })
    (h : ∀ T : Bool → State, (∀ b, SV (E b) (T b) Y SP (m b) (v b) (ps b) (O b)) → TR k s T Q)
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
  exact ⟨rfl, H.sp, H.mem, H.regs, H.fl, H.vregs, H.status, H.dit, H.tp, H.fpsr, H.excl, H.os,
    H.code⟩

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

theorem x_addi (u : State) (d n : BitVec 5) (imm : BitVec 12) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false) u =
      { u with regs := u.regs.write d (u.regs.read n + BitVec.setWidth 64 imm), pc := u.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, execAddSubShift, evalAddSub, shiftVal, shift64, CpuState.readReg, CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, Q812W2.addWC_add]

/-! ## Stores and loads at the stack pointer -/

/-! ## Casting a view -/

/-! ## Stack windows -/

theorem toNat_addc (x : BitVec 64) (o : Nat) (h : x.toNat + o < 2 ^ 64) :
    (x + BitVec.ofNat 64 o).toNat = x.toNat + o := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show o < 2 ^ 64 by omega)]; exact Nat.mod_eq_of_lt h

end Q812L2
end

section
-- module Solutions.Q851L.Q812.CoreFreeV4_2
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


open Q812C (TR rd_wr upd fsub64 fsub32 flog)
open Q812L2
open Q812Re (strN )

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

end

end Q812CF4
end

section
-- module Solutions.Q851L.Q812.CoreImplS
/-!
# q812 `__libc_malloc_impl` (Brief N): stepping tools

`gst0`: one instruction at the entry stack pointer (the prologue's first store, the final `ret`),
not a stop since its pc is not the return address. `stSvcI`, `svKI`: the `L2Kern` `svc` step with
the stack pointer strictly below the entry's in place of a bound on the return address (the
malloc core returns to `0x100b25c` and `0x100cf8c`). `sLd`, `sSt`, `sBc`: loads, stores and
conditional branches. `mmapRunI`: `L2Mmap.mmapRun` with per-run registers (the caller's
callee-saved and scratch registers may hold secrets). `unlockRun`: `__unlock` with the lock word
zero.
-/

open Arm64 ChachaPolyCt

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

/-- A store of `sz` bytes of `x b` at `ea` (no writeback). -/
theorem sSt (hS : ∀ b, SV (E b) (S b) X SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat) (o : Nat) (sz : MemWidth) (rt : Reg)
    (addr : AddrMode) (ea : BitVec 64) (x : Bool → BitVec 64)
    (hdec : decode (Q772.word o) = some (.str sz rt addr))
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hw : ∀ b, Q772.RwN (m b) ea sz.bytes)
    (hx : ∀ b, (S b).readReg64 rt = x b)
    (hcode : ∀ b, Q772.Code ((m b).writeSized sz ea (x b)))
    (h : ∀ T : Bool → State,
      (∀ b, SV (E b) (T b) (X + 4#64) SP ((m b).writeSized sz ea (x b)) (v b) (ps b) (O b)) →
      TR k s T Q)
    (hal : ∀ u : State, checkAddrSPAligned u addr = true := by intro; rfl)
    (ha : X = 0x1001000#64 + BitVec.ofNat 64 o := by decide)
    (ho : o + 4 ≤ 0xe000 := by decide) (h4 : o % 4 = 0 := by decide)
    (hpv : ¬ InMain X := by unfold InMain; decide) :
    TR k s S Q := by
  have cw : ∀ b, (S b).mem.canWrite ea sz.bytes = true := fun b => by
    rw [(hS b).mem]; exact Q772.canWrite_rw (hw b)
  refine stM hS hlt o _ (X + 4#64) SP (fun b => (m b).writeSized sz ea (x b)) [.memWrite ea sz.bytes]
    hdec (fun b => ?_) (fun b => ?_) (Q772.clean_write _ _) hcode h ha ho h4 hpv (by simp)
  · have e1 := (hS b).sp
    have e2 := (hS b).mem
    have cw' : (m b).canWrite ea sz.bytes = true := Q772.canWrite_rw (hw b)
    simp only [execInstPure, execStr, hal, hea b, e2, cw', Bool.not_true, Bool.false_eq_true, if_false,
      hx b, CpuState.setMem, CpuState.advancePC, (hS b).pc]
    rw [← e1]
  · have d : (S b).dit = true := (hS b).dit
    simp only [instEffects, d, isDitCovered, Bool.and_true, if_true, instEffectsBase,
      hal, hea b, cw b, Bool.not_true, Bool.false_eq_true, if_false]

end

attribute [local irreducible] sxtwV zx

end Q812CI
end

section
-- module Solutions.Q851L.Q812.CoreImplE
/-!
# q812 `__libc_malloc_impl` (Brief N): the inlined `enframe`

From `0x100caa0` (stride in `x4`) to the epilogue at `0x100cb90`: the offset `off` from the slot's
old header or the counter, reduced below the slack, the header bytes, the suffix bytes. Addresses
are `tA G S idx c`, byte `c` of the slot's region (from 4 bytes before the slot).
-/

open Arm64 ChachaPolyCt Mng

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

open Q812C (TR rd_wr upd)
open Q812L2

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

/-! ## Writes -/

theorem rw_wS {m : Memory} {a : BitVec 64} (sz : MemWidth) (ea x : BitVec 64) (h : IsRw m a) :
    IsRw (m.writeSized sz ea x) a := by
  cases sz <;> simp only [Mem.writeSized, Mem.write16, Mem.write32, Mem.write64] <;>
    repeat (first | exact h | apply Q772.isRw_write8)

theorem code_wS {m : Memory} (sz : MemWidth) (ea x : BitVec 64) (h : Q772.Code m)
    (hw : Q772.RwN m ea sz.bytes) : Q772.Code (m.writeSized sz ea x) := by
  have k : ∀ i, i < sz.bytes → IsRw m (ea + BitVec.ofNat 64 i) := hw
  cases sz
  · exact Q772.code_write8 _ h (by have := k 0 (by decide); simpa using this)
  · simp only [Mem.writeSized, Mem.write16]
    refine Q772.code_write8 _ (Q772.code_write8 _ h ?_) ?_
    · exact k 0 (by decide)
    · exact Q772.isRw_write8 _ _ _ _ (k 1 (by decide))
  · exact Q772.code_write32 _ h hw
  · exact Q772.code_write64 _ h hw

theorem rd_wS_ne {m : Memory} (sz : MemWidth) (ea x a : BitVec 64)
    (h : ∀ j, j < sz.bytes → a ≠ ea + BitVec.ofNat 64 j) :
    (m.writeSized sz ea x).read8 a = m.read8 a := by
  cases sz
  · simp only [Mem.writeSized]; rw [Q772.read8_write8, if_neg]
    have := h 0 (by decide); simpa using this
  · simp only [Mem.writeSized, Mem.write16]
    rw [Q772.read8_write8, if_neg (h 1 (by decide)), Q772.read8_write8,
      if_neg (by have := h 0 (by decide); simpa using this)]
  · simp only [Mem.writeSized, Mem.write32]
    rw [Q772.read8_write8, if_neg (h 3 (by decide)), Q772.read8_write8, if_neg (h 2 (by decide)),
      Q772.read8_write8, if_neg (h 1 (by decide)), Q772.read8_write8,
      if_neg (by have := h 0 (by decide); simpa using this)]
  · simp only [Mem.writeSized, Mem.write64]
    rw [Q772.read8_write8, if_neg (h 7 (by decide)), Q772.read8_write8, if_neg (h 6 (by decide)),
      Q772.read8_write8, if_neg (h 5 (by decide)), Q772.read8_write8, if_neg (h 4 (by decide)),
      Q772.read8_write8, if_neg (h 3 (by decide)), Q772.read8_write8, if_neg (h 2 (by decide)),
      Q772.read8_write8, if_neg (h 1 (by decide)), Q772.read8_write8,
      if_neg (by have := h 0 (by decide); simpa using this)]

theorem bytesAt_wS {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (sz : MemWidth)
    (ea x : BitVec 64) (hb : BytesAt m a bs)
    (h : ∀ i, i < bs.length → ∀ j, j < sz.bytes → a + BitVec.ofNat 64 i ≠ ea + BitVec.ofNat 64 j) :
    BytesAt (m.writeSized sz ea x) a bs := fun i hi =>
  ⟨rw_wS sz ea x (hb i hi).1, by rw [rd_wS_ne sz ea x _ (h i hi)]; exact (hb i hi).2⟩

end Q812CI
end

section
-- module Solutions.Q851L.Q812.CoreImplL
/-!
# q812 `__libc_malloc_impl` (Brief N): the inline claim

The pure facts of the head group of a class with a nonzero `meta` (`headFacts`), the `MBody` of
the claimed state after the `avail_mask` store (`mbody_av`), and `inlinePath`: from `0x100c8b0`,
`inlineRun`, then `slotPath` (empty mask) or `finishM` (claimed slot).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812CI

open Q812C (TR rd_wr upd)
open Q812L2

theorem u32At_w32 {m : Memory} {a : BitVec 64} (v : BitVec 32) (h : Q772.RwN m a 4) :
    U32At (m.write32 a v) a v := by
  intro i hi
  have hi4 : i < 4 := by simpa [leBytes32] using hi
  refine ⟨(Q772.Wrote.w32 (A := fun _ => True) v (fun _ _ => trivial) h).isRw (h i hi4), ?_⟩
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  unfold Mem.write32
  rcases this with rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [Q772.read8_write8, BitVec.add_right_inj, if_true,
      if_false] <;> rfl

end Q812CI
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GM1
/-!
# q812 `alloc_slot` (Brief T): the mapped group's set-up, part 1 (`0x100c27c`–`0x100c2c4`)

After `mmap` returned `x0 = base`: `cmn x0, #1; b.eq` (not taken: `base < 2^48`), then the start of
the group's set-up: `x26 = len >> 12` (pages), `x3 = m->flags` word with the pages inserted
(`bfi x3, x26, #12, #52`) stored back, `x1 = (0xff0 / size) - 1` clamped to `[0, cnt - 1]` (the
`active_idx`), `x2 = cnt - 1`, `x28 = sxtw cnt`, `ctx.mmap_counter += 1`.

`segA`: generic in the memory and the registers.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd)
open Q812CF4 (sLd)
open Q812CI (sSt)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Q772.ldVal Mem.readSized

/-! ## Values -/

/-! ## Instructions -/

theorem xg_sub1 (u : State) (d n : BitVec 5) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W32 .SUB (.gpr d) (.gpr n) 0x001#12 false) u =
      { u with regs := u.regs.write d (sub1V (u.regs.read n)), pc := u.pc + 4#64 } := by
  simp [hd, hn]; rfl

/-! ## The run -/

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GM2
/-!
# q812 `alloc_slot` (Brief T): the mapped group's set-up, part 2 (`0x100c2c8`–`0x100c348`)

`usage_by_class[sc] += cnt`, `m->avail_mask = (2 << active_idx) - 1`, `m->mem = base`,
`m->freed_mask = (2 << (cnt - 1)) - 1 - avail`, `base->meta = m`, `base->active_idx`,
`m->avail_mask -= 1` (the claim of slot 0), the low half of the flags word (`last_idx`, `freeable`,
`sizeclass`), then `cbz m->next` (taken) to `queue` at `0x100c6f0`.

`segB`: generic in the memory and the registers; `mB` is the memory it leaves.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd)
open Q812CF4 (sLd)
open Q812CI (sSt)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Q772.ldVal Mem.readSized

/-! ## Values -/

/-! ## Facts -/

theorem uAd_eq : ∀ sc, sc < 48 →
    mallocCtxAddr + (AddWithCarry64 (BitVec.ofNat 64 sc) 58#64 false).fst <<< 3 = uAd sc := by decide

theorem sw_sub1 (x : BitVec 64) : BitVec.setWidth 64 (BitVec.setWidth 32 (sub1V x)) = sub1V x := by
  unfold sub1V; apply BitVec.eq_of_toNat_eq; simp

theorem u64At_w64 {m : Memory} {a v : BitVec 64} (h : Q772.RwN m a 8) : U64At (m.write64 a v) a v := by
  have W := Q772.Wrote.w64 (A := fun _ => True) v (fun _ _ => trivial) h
  intro i hi
  have hi8 : i < 8 := by simpa [leBytes64] using hi
  refine ⟨W.isRw (h i hi8), ?_⟩
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  unfold Mem.write64
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [Q772.read8_write8, BitVec.add_right_inj, if_true,
      if_false] <;> rfl

/-- Distinct bytes of two disjoint ranges. -/
theorem neB {a e : BitVec 64} {n k : Nat} (ha : a.toNat + n < 2 ^ 64) (he : e.toNat + k < 2 ^ 64)
    (h : a.toNat + n ≤ e.toNat ∨ e.toNat + k ≤ a.toNat) :
    ∀ i, i < n → ∀ j, j < k → a + BitVec.ofNat 64 i ≠ e + BitVec.ofNat 64 j := by
  intro i hi j hj hx
  have := congrArg BitVec.toNat hx
  rw [toNat_addc _ _ (by omega), toNat_addc _ _ (by omega)] at this
  omega

/-- Bytes of one range at distinct offsets. -/
theorem neO {a : BitVec 64} {x n y k : Nat} (ha : a.toNat + 64 < 2 ^ 64) (hx : x + n ≤ 64) (hy : y + k ≤ 64)
    (h : x + n ≤ y ∨ y + k ≤ x) :
    ∀ i, i < n → ∀ j, j < k → a + BitVec.ofNat 64 x + BitVec.ofNat 64 i ≠ a + BitVec.ofNat 64 y + BitVec.ofNat 64 j := by
  intro i hi j hj hx'
  have := congrArg BitVec.toNat hx'
  rw [add_ofNat_add, add_ofNat_add, toNat_addc _ _ (by omega), toNat_addc _ _ (by omega)] at this
  omega

theorem nb {a ea : BitVec 64} {n k : Nat} (ha : a.toNat + n < 2 ^ 64) (he : ea.toNat + k < 2 ^ 64)
    (h : a.toNat + n ≤ ea.toNat ∨ ea.toNat + k ≤ a.toNat) (bs : List (BitVec 8)) (hbs : bs.length = n)
    (sz : MemWidth) (hsz : sz.bytes = k) :
    ∀ i, i < bs.length → ∀ j, j < sz.bytes → a + BitVec.ofNat 64 i ≠ ea + BitVec.ofNat 64 j :=
  fun i hi j hj => neB ha he h i (by omega) j (by omega)

theorem rwO {m : Memory} {a : BitVec 64} (h : ∀ i, i < 40 → IsRw m (a + BitVec.ofNat 64 i))
    {x n : Nat} (hn : x + n ≤ 40) : Q772.RwN m (a + BitVec.ofNat 64 x) n := fun i hi => by
  rw [add_ofNat_add]; exact h _ (by omega)

/-! ## Instructions -/

theorem xg_andI (u : State) (d n : BitVec 5) (imm : BitVec 64) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.logicalImm .W32 .AND (.gpr d) (.gpr n) imm) u =
      { u with regs := u.regs.write d (and32 (u.regs.read n) (BitVec.setWidth 64 (BitVec.setWidth 32 imm))), pc := u.pc + 4#64 } := by
  simp [execLogicalImm, hd, hn, and32]

theorem xg_orrI (u : State) (d n : BitVec 5) (imm : BitVec 64) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.logicalImm .W32 .ORR (.gpr d) (.gpr n) imm) u =
      { u with regs := u.regs.write d (orr32 (u.regs.read n) (BitVec.setWidth 64 (BitVec.setWidth 32 imm))), pc := u.pc + 4#64 } := by
  simp [execLogicalImm, hd, hn, orr32]

theorem xg_lslv (u : State) (d n m : BitVec 5) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false)
    (hm : (m == 31#5) = false) :
    execInstPure (.dataProc2 .W32 .LSLV (.gpr d) (.gpr n) (.gpr m)) u =
      { u with regs := u.regs.write d (lslv32 (u.regs.read n) (u.regs.read m)), pc := u.pc + 4#64 } := by
  simp [execDataProc2, hd, hn, hm, lslv32]

theorem xg_orrL6 (u : State) :
    execInstPure (.logicalShift .W32 .ORR (.gpr 2#5) (.gpr 2#5) (.gpr 0x15#5) .LSL 6) u =
      { u with regs := u.regs.write 2#5 (orrL6 (u.regs.read 2#5) (u.regs.read 21#5)), pc := u.pc + 4#64 } := by
  simp [execLogicalShift, orrL6]

theorem xg_orr0 (u : State) :
    execInstPure (.logicalShift .W32 .ORR (.gpr 2#5) (.gpr 2#5) (.gpr 0x15#5) .LSL 0) u =
      { u with regs := u.regs.write 2#5 (orr0 (u.regs.read 2#5) (u.regs.read 21#5)), pc := u.pc + 4#64 } := by
  simp [execLogicalShift, orr0]

theorem xg_mvn (u : State) :
    execInstPure (.logicalShift .W32 .ORN (.gpr 4#5) .xzr (.gpr 4#5) .LSL 0) u =
      { u with regs := u.regs.write 4#5 (mvn32 (u.regs.read 4#5)), pc := u.pc + 4#64 } := by
  simp [execLogicalShift, mvn32]

theorem xg_add32 (u : State) :
    execInstPure (.addSubShift .W32 .ADD (.gpr 3#5) (.gpr 3#5) (.gpr 4#5) .LSL 0) u =
      { u with regs := u.regs.write 3#5 (add32 (u.regs.read 3#5) (u.regs.read 4#5)), pc := u.pc + 4#64 } := by
  simp [execAddSubShift, add32]

theorem xg_bfi5 (u : State) :
    execInstPure (.bitfield .W32 .BFM (.gpr 3#5) (.gpr 1#5) 0 4) u =
      { u with regs := u.regs.write 3#5 (bfi5 (u.regs.read 3#5) (u.regs.read 1#5)), pc := u.pc + 4#64 } := by
  simp [bfi5]

theorem xg_add64 (u : State) :
    execInstPure (.addSubShift .W64 .ADD (.gpr 0x1c#5) (.gpr 5#5) (.gpr 0x1c#5) .LSL 0) u =
      { u with regs := u.regs.write 28#5 (u.regs.read 5#5 + u.regs.read 28#5), pc := u.pc + 4#64 } := by
  simp [execAddSubShift, Q812W2.addWC_add]

theorem xg_add3a (u : State) :
    execInstPure (.addSubImm .W64 .ADD (.gpr 6#5) (.gpr 0x17#5) 0x03a#12 false) u =
      { u with regs := u.regs.write 6#5 (AddWithCarry64 (u.regs.read 23#5) 58#64 false).fst, pc := u.pc + 4#64 } := by
  simp

theorem xg_cbzT (u : State) (r : BitVec 5) (off : BitVec 64) (hr : (r == 31#5) = false)
    (h : u.regs.read r = 0#64) :
    execInstPure (.cbz .W64 false (.gpr r) off) u = { u with pc := u.pc + off } := by
  simp [execInstPure, CpuState.readReg, CpuState.readReg64, hr, h, CpuState.setPC]

/-! ## The run -/

section
variable {k : State → State} {s : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {O : Bool → LinuxOsState}

/-- `0x100c2c8`–`0x100c348` (then `queue` at `0x100c6f0`). -/
theorem segB_q851l_oai {S : Bool → State} {ps : Bool → Option PState} {base mA a1 c2 x28 : BitVec 64} {sc : Nat}
    {u : Bool → BitVec 64} {hb : Bool → BitVec 8} {H : Bool → BitVec 16}
    (hS : ∀ b, SV (E b) (S b) 0x100c2c8#64 SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (e0 : ∀ b, v b 0#5 = base) (e1 : ∀ b, v b 1#5 = a1) (e2 : ∀ b, v b 2#5 = c2)
    (e19 : ∀ b, v b 19#5 = mA) (e21 : ∀ b, v b 21#5 = BitVec.ofNat 64 sc)
    (e22 : ∀ b, v b 22#5 = 0x1011000#64) (e23 : ∀ b, v b 23#5 = BitVec.ofNat 64 sc)
    (e28 : ∀ b, v b 28#5 = x28) (hsc : sc < 48)
    (hA : mA.toNat + 64 < 2 ^ 64) (hBs : base.toNat + 16 < 2 ^ 64)
    (dMB : mA.toNat + 40 ≤ base.toNat ∨ base.toNat + 16 ≤ mA.toNat)
    (dMC : mA.toNat + 40 ≤ mallocCtxAddr.toNat ∨ mallocCtxAddr.toNat + 0x398 ≤ mA.toNat)
    (dBC : base.toNat + 16 ≤ mallocCtxAddr.toNat ∨ mallocCtxAddr.toNat + 0x398 ≤ base.toNat)
    (hrA : ∀ b i, i < 40 → IsRw (m b) (mA + BitVec.ofNat 64 i))
    (hrB : ∀ b i, i < 16 → IsRw (m b) (base + BitVec.ofNat 64 i))
    (hu : ∀ b, U64At (m b) (uAd sc) (u b))
    (hnx : ∀ b, U64At (m b) (mA + 8#64) 0#64)
    (hhb : ∀ b, (m b).read8 (base + 8#64) = hb b)
    (hH : ∀ b, BytesAt (m b) (mA + 0x20#64) (leBytes16 (H b)))
    (h : ∀ (T : Bool → State) (pp : Bool → Option PState),
      (∀ b, ∃ w, SV (E b) (T b) 0x100c6f0#64 SP (mB (m b) mA base sc (u b) x28 a1 c2 (hb b) (H b)) w (pp b) (O b) ∧
        w 0#5 = sub1V (avV a1) ∧ w 22#5 = mallocCtxAddr ∧
        ∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 2#5 → j ≠ 3#5 → j ≠ 4#5 → j ≠ 5#5 → j ≠ 6#5 → j ≠ 21#5 →
          j ≠ 22#5 → j ≠ 28#5 → w j = v b j) →
      TR k s T Q) :
    TR k s S Q := by
  have tC : mallocCtxAddr.toNat = 16847384 := rfl
  have tU : (uAd sc).toNat = 16847384 + 0x1d0 + 8 * sc := by
    unfold uAd; rw [toNat_addc _ _ (by rw [tC]; omega), tC]; omega
  have t8 : (mA + 8#64).toNat = mA.toNat + 8 := toNat_addc mA 8 (by omega)
  have t10 : (mA + 0x10#64).toNat = mA.toNat + 16 := toNat_addc mA 16 (by omega)
  have t18 : (mA + 0x18#64).toNat = mA.toNat + 24 := toNat_addc mA 24 (by omega)
  have t1c : (mA + 0x1c#64).toNat = mA.toNat + 28 := toNat_addc mA 28 (by omega)
  have t20 : (mA + 0x20#64).toNat = mA.toNat + 32 := toNat_addc mA 32 (by omega)
  have tb8 : (base + 8#64).toNat = base.toNat + 8 := toNat_addc base 8 (by omega)
  rw [tC] at dMC dBC
  have hc : ∀ b, Q772.Code (m b) := fun b => (hS b).code
  -- add x22, x22, #0x218
  refine stR hS hlt 0xb2c8 (.addSubImm .W64 .ADD (.gpr 22#5) (.gpr 22#5) 0x218#12 false) 0x100c2cc#64 22#5
    (fun _ => mallocCtxAddr) rfl
    (fun b => by rw [x_addi _ _ _ _ rfl rfl, (hS b).regs, (hS b).pc, e22 b]; rfl) (fun T1 h1 => ?_)
  -- add x6, x23, #0x3a
  refine stR h1 hlt 0xb2cc (.addSubImm .W64 .ADD (.gpr 6#5) (.gpr 0x17#5) 0x03a#12 false) 0x100c2d0#64 6#5
    (fun _ => (AddWithCarry64 (BitVec.ofNat 64 sc) 58#64 false).fst) rfl
    (fun b => by rw [xg_add3a, (h1 b).regs, (h1 b).pc]; simp [upd, e23 b]) (fun T2 h2 => ?_)
  -- movz w3, #2
  refine stR h2 hlt 0xb2d0 (.moveWide .W32 .MOVZ (.gpr 3#5) 0x0002#16 0) 0x100c2d4#64 3#5
    (fun _ => 2#64) rfl (fun b => by simp [(h2 b).pc, execMoveWide]) (fun T3 h3 => ?_)
  -- and w21, w21, #0x3f
  refine stR h3 hlt 0xb2d4 (.logicalImm .W32 .AND (.gpr 0x15#5) (.gpr 0x15#5) 0x0000003f0000003f#64) 0x100c2d8#64 21#5
    (fun _ => and32 (BitVec.ofNat 64 sc) 63#64) rfl
    (fun b => by rw [xg_andI _ _ _ _ rfl rfl, (h3 b).regs, (h3 b).pc]; simp [upd, e21 b]) (fun T4 h4 => ?_)
  -- lsl w4, w3, w1
  refine stR h4 hlt 0xb2d8 (.dataProc2 .W32 .LSLV (.gpr 4#5) (.gpr 3#5) (.gpr 1#5)) 0x100c2dc#64 4#5
    (fun _ => lslv32 2#64 a1) rfl
    (fun b => by rw [xg_lslv _ _ _ _ rfl rfl rfl, (h4 b).regs, (h4 b).regs, (h4 b).pc]; simp [upd, e1 b])
    (fun T5 h5 => ?_)
  -- sub w4, w4, #1
  refine stR h5 hlt 0xb2dc (.addSubImm .W32 .SUB (.gpr 4#5) (.gpr 4#5) 0x001#12 false) 0x100c2e0#64 4#5
    (fun _ => avV a1) rfl
    (fun b => by rw [xg_sub1 _ _ _ rfl rfl, (h5 b).regs, (h5 b).pc]; simp [upd]; rfl) (fun T6 h6 => ?_)
  -- ldr x5, [x22, x6, lsl #3]
  refine sLd h6 hlt 0xb2e0 .W64 .X64 5#5 (.RegOffset (.gpr 0x16#5) (.gpr 0x06#5) .UXTX 3) (uAd sc)
    (fun b => u b) rfl
    (fun b => by simp [(h6 b).regs, upd]; exact uAd_eq sc hsc)
    (fun b => (Q812C.u64_read (hu b)).2)
    (fun b => by simp [(Q812C.u64_read (hu b)).1]) (fun T7 h7 => ?_)
  -- lsl w3, w3, w2
  refine stR h7 hlt 0xb2e4 (.dataProc2 .W32 .LSLV (.gpr 3#5) (.gpr 3#5) (.gpr 2#5)) 0x100c2e8#64 3#5
    (fun _ => lslv32 2#64 c2) rfl
    (fun b => by rw [xg_lslv _ _ _ _ rfl rfl rfl, (h7 b).regs, (h7 b).regs, (h7 b).pc]; simp [upd, e2 b])
    (fun T8 h8 => ?_)
  -- and w2, w2, #0x1f
  refine stR h8 hlt 0xb2e8 (.logicalImm .W32 .AND (.gpr 2#5) (.gpr 2#5) 0x0000001f0000001f#64) 0x100c2ec#64 2#5
    (fun _ => and32 c2 31#64) rfl
    (fun b => by rw [xg_andI _ _ _ _ rfl rfl, (h8 b).regs, (h8 b).pc]; simp [upd, e2 b]) (fun T9 h9 => ?_)
  -- add x28, x5, x28
  refine stR h9 hlt 0xb2ec (.addSubShift .W64 .ADD (.gpr 0x1c#5) (.gpr 5#5) (.gpr 0x1c#5) .LSL 0) 0x100c2f0#64 28#5
    (fun b => u b + x28) rfl
    (fun b => by rw [xg_add64, (h9 b).regs, (h9 b).regs, (h9 b).pc]; simp [upd, e28 b]) (fun T10 h10 => ?_)
  -- str x28, [x22, x6, lsl #3]
  have rU : ∀ b, Q772.RwN (m b) (uAd sc) 8 := fun b => Q812C.rwN_of (hu b) 8 (by simp [leBytes64])
  refine sSt h10 hlt 0xb2f0 .X64 (.gpr 0x1c#5) (.RegOffset (.gpr 0x16#5) (.gpr 0x06#5) .UXTX 3) (uAd sc)
    (fun b => u b + x28) rfl
    (fun b => by simp [(h10 b).regs, upd]; exact uAd_eq sc hsc) rU
    (fun b => by simp [(h10 b).regs, upd])
    (fun b => Q812CI.code_wS _ _ _ (hc b) (rU b)) (fun T11 h11 => ?_)
  -- str w4, [x19, #0x18]
  have r18 : ∀ b, Q772.RwN (m b) (mA + 0x18#64) 4 := fun b => rwO (hrA b) (x := 24) (n := 4) (by omega)
  have r10 : ∀ b, Q772.RwN (m b) (mA + 0x10#64) 8 := fun b => rwO (hrA b) (x := 16) (n := 8) (by omega)
  have r1c : ∀ b, Q772.RwN (m b) (mA + 0x1c#64) 4 := fun b => rwO (hrA b) (x := 28) (n := 4) (by omega)
  have r20 : ∀ b, Q772.RwN (m b) (mA + 0x20#64) 2 := fun b => rwO (hrA b) (x := 32) (n := 2) (by omega)
  have rB0 : ∀ b, Q772.RwN (m b) base 8 := fun b i hi => hrB b i (by omega)
  have rB8 : ∀ b, Q772.RwN (m b) (base + 8#64) 1 := fun b i hi => by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_ofNat_add]; exact hrB b _ (by omega)
  have kw : ∀ {mm : Memory} {a : BitVec 64} {n : Nat} (sz : MemWidth) (ea x : BitVec 64),
      Q772.RwN mm a n → Q772.RwN (mm.writeSized sz ea x) a n := fun sz ea x h i hi => Q812CI.rw_wS sz ea x (h i hi)
  refine sSt h11 hlt 0xb2f4 .W32 (.gpr 4#5) (.Offset (.gpr 0x13#5) 0x18#64) (mA + 0x18#64)
    (fun _ => avV a1) rfl
    (fun b => by simp [(h11 b).regs, upd, e19 b]) (fun b => kw _ _ _ (r18 b))
    (fun b => by simp [(h11 b).regs, upd])
    (fun b => Q812CI.code_wS _ _ _ (h11 b).code (kw _ _ _ (r18 b))) (fun T12 h12 => ?_)
  -- orr w2, w2, #0x20
  refine stR h12 hlt 0xb2f8 (.logicalImm .W32 .ORR (.gpr 2#5) (.gpr 2#5) 0x0000002000000020#64) 0x100c2fc#64 2#5
    (fun _ => orr32 (and32 c2 31#64) 32#64) rfl
    (fun b => by rw [xg_orrI _ _ _ _ rfl rfl, (h12 b).regs, (h12 b).pc]; simp [upd]) (fun T13 h13 => ?_)
  -- str x0, [x19, #0x10]
  refine sSt h13 hlt 0xb2fc .X64 (.gpr 0#5) (.Offset (.gpr 0x13#5) 0x10#64) (mA + 0x10#64)
    (fun _ => base) rfl
    (fun b => by simp [(h13 b).regs, upd, e19 b]) (fun b => kw _ _ _ (kw _ _ _ (r10 b)))
    (fun b => by simp [(h13 b).regs, upd, e0 b])
    (fun b => Q812CI.code_wS _ _ _ (h13 b).code (kw _ _ _ (kw _ _ _ (r10 b)))) (fun T14 h14 => ?_)
  -- orr w2, w2, w21, lsl #6
  refine stR h14 hlt 0xb300 (.logicalShift .W32 .ORR (.gpr 2#5) (.gpr 2#5) (.gpr 0x15#5) .LSL 6) 0x100c304#64 2#5
    (fun _ => orrL6 (orr32 (and32 c2 31#64) 32#64) (and32 (BitVec.ofNat 64 sc) 63#64)) rfl
    (fun b => by rw [xg_orrL6, (h14 b).regs, (h14 b).regs, (h14 b).pc]; simp [upd]) (fun T15 h15 => ?_)
  -- ldr w4, [x19, #0x18]
  have av1 : ∀ b, U32At ((((m b).writeSized .X64 (uAd sc) (u b + x28)).writeSized .W32 (mA + 0x18#64)
      (avV a1)).writeSized .X64 (mA + 0x10#64) base) (mA + 0x18#64) (BitVec.setWidth 32 (avV a1)) := fun b =>
    Q812CI.bytesAt_wS _ _ _ (Q812CI.u32At_w32 _ (kw _ _ _ (r18 b)))
      (fun i hi j hj => neO (a := mA) (x := 24) (n := 4) (y := 16) (k := 8) hA (by omega) (by omega) (by omega)
        i (by simpa [leBytes32] using hi) j hj)
  refine sLd h15 hlt 0xb304 .W32 .W32 4#5 (.Offset (.gpr 0x13#5) 0x18#64) (mA + 0x18#64)
    (fun _ => avV a1) rfl
    (fun b => by simp [(h15 b).regs, upd, e19 b])
    (fun b => (Q812C.u32_read (av1 b)).2)
    (fun b => by simp only [Q772.ldVal, Mem.readSized, (Q812C.u32_read (av1 b)).1]; simp [sw_sub1, avV])
    (fun T16 h16 => ?_)
  -- mvn w4, w4
  refine stR h16 hlt 0xb308 (.logicalShift .W32 .ORN (.gpr 4#5) .xzr (.gpr 4#5) .LSL 0) 0x100c30c#64 4#5
    (fun _ => mvn32 (avV a1)) rfl
    (fun b => by rw [xg_mvn, (h16 b).regs, (h16 b).pc]; simp [upd]) (fun T17 h17 => ?_)
  -- add w3, w3, w4
  refine stR h17 hlt 0xb30c (.addSubShift .W32 .ADD (.gpr 3#5) (.gpr 3#5) (.gpr 4#5) .LSL 0) 0x100c310#64 3#5
    (fun _ => frV a1 c2) rfl
    (fun b => by rw [xg_add32, (h17 b).regs, (h17 b).regs, (h17 b).pc]; simp [upd]; rfl) (fun T18 h18 => ?_)
  -- str w3, [x19, #0x1c]
  refine sSt h18 hlt 0xb310 .W32 (.gpr 3#5) (.Offset (.gpr 0x13#5) 0x1c#64) (mA + 0x1c#64)
    (fun _ => frV a1 c2) rfl
    (fun b => by simp [(h18 b).regs, upd, e19 b]) (fun b => kw _ _ _ (kw _ _ _ (kw _ _ _ (r1c b))))
    (fun b => by simp [(h18 b).regs, upd])
    (fun b => Q812CI.code_wS _ _ _ (h18 b).code (kw _ _ _ (kw _ _ _ (kw _ _ _ (r1c b))))) (fun T19 h19 => ?_)
  -- str x19, [x0]
  refine sSt h19 hlt 0xb314 .X64 (.gpr 0x13#5) (.Offset (.gpr 0#5) 0#64) base
    (fun _ => mA) rfl
    (fun b => by simp [(h19 b).regs, upd, e0 b]) (fun b => kw _ _ _ (kw _ _ _ (kw _ _ _ (kw _ _ _ (rB0 b)))))
    (fun b => by simp [(h19 b).regs, upd, e19 b])
    (fun b => Q812CI.code_wS _ _ _ (h19 b).code (kw _ _ _ (kw _ _ _ (kw _ _ _ (kw _ _ _ (rB0 b))))))
    (fun T20 h20 => ?_)
  -- ldr x0, [x19, #0x10]
  have dbs : ∀ i, i < 8 → ∀ j, j < 8 → mA + 0x10#64 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j :=
    neB (by omega) (by omega) (by omega)
  have bs1 : ∀ b, U64At ((((((m b).writeSized .X64 (uAd sc) (u b + x28)).writeSized .W32 (mA + 0x18#64)
      (avV a1)).writeSized .X64 (mA + 0x10#64) base).writeSized .W32 (mA + 0x1c#64) (frV a1 c2)).writeSized
      .X64 base mA) (mA + 0x10#64) base := fun b =>
    Q812CI.bytesAt_wS _ _ _ (Q812CI.bytesAt_wS _ _ _ (u64At_w64 (kw _ _ _ (kw _ _ _ (r10 b))))
      (fun i hi j hj => neO (a := mA) (x := 16) (n := 8) (y := 28) (k := 4) hA (by omega) (by omega) (by omega)
        i (by simpa [leBytes64] using hi) j hj))
      (fun i hi j hj => dbs i (by simpa [leBytes64] using hi) j hj)
  refine sLd h20 hlt 0xb318 .W64 .X64 0#5 (.Offset (.gpr 0x13#5) 0x10#64) (mA + 0x10#64)
    (fun _ => base) rfl
    (fun b => by simp [(h20 b).regs, upd, e19 b])
    (fun b => (Q812C.u64_read (bs1 b)).2)
    (fun b => by simp [(Q812C.u64_read (bs1 b)).1]) (fun T21 h21 => ?_)
  -- ldrb w3, [x0, #8]
  have hb0 : ∀ b, BytesAt (m b) (base + 8#64) [hb b] := fun b i hi => by
    have : i = 0 := by simpa using hi
    subst this
    refine ⟨by simpa using (rB8 b) 0 (by omega), by simpa using hhb b⟩
  have W1 := fun b (P : BitVec 64) (n : Nat) (bs : List (BitVec 8)) (h : BytesAt (m b) P bs) (hl : bs.length = n)
      (d1 : P.toNat + n < 2 ^ 64) (d2 : P.toNat + n ≤ (uAd sc).toNat ∨ (uAd sc).toNat + 8 ≤ P.toNat) =>
    Q812CI.bytesAt_wS .X64 (uAd sc) (u b + x28) h (nb d1 (by omega) d2 bs hl .X64 rfl)
  have hb5 : ∀ b, BytesAt ((((((m b).writeSized .X64 (uAd sc) (u b + x28)).writeSized .W32 (mA + 0x18#64)
      (avV a1)).writeSized .X64 (mA + 0x10#64) base).writeSized .W32 (mA + 0x1c#64) (frV a1 c2)).writeSized
      .X64 base mA) (base + 8#64) [hb b] := fun b =>
    Q812CI.bytesAt_wS .X64 base mA (Q812CI.bytesAt_wS .W32 (mA + 0x1c#64) (frV a1 c2)
      (Q812CI.bytesAt_wS .X64 (mA + 0x10#64) base (Q812CI.bytesAt_wS .W32 (mA + 0x18#64) (avV a1)
        (W1 b _ 1 _ (hb0 b) rfl (by omega) (by omega))
        (nb (a := base + 8#64) (ea := mA + 0x18#64) (n := 1) (k := 4) (by omega) (by omega) (by omega) _ rfl .W32 rfl))
        (nb (a := base + 8#64) (ea := mA + 0x10#64) (n := 1) (k := 8) (by omega) (by omega) (by omega) _ rfl .X64 rfl))
        (nb (a := base + 8#64) (ea := mA + 0x1c#64) (n := 1) (k := 4) (by omega) (by omega) (by omega) _ rfl .W32 rfl))
        (nb (a := base + 8#64) (ea := base) (n := 1) (k := 8) (by omega) (by omega) (by omega) _ rfl .X64 rfl)
  refine sLd h21 hlt 0xb31c .W32 .B8 3#5 (.Offset (.gpr 0#5) 8#64) (base + 8#64)
    (fun b => BitVec.setWidth 64 (hb b)) rfl
    (fun b => by simp [(h21 b).regs, upd])
    (fun b => Q772.canRead_rw (fun i hi => by
      have : i = 0 := by simpa using hi
      subst this; simpa using ((hb5 b) 0 (by simp)).1))
    (fun b => by have := ((hb5 b) 0 (by simp)).2; simp at this; simp [this]) (fun T22 h22 => ?_)
  -- bfi w3, w1, #0, #5
  refine stR h22 hlt 0xb320 (.bitfield .W32 .BFM (.gpr 3#5) (.gpr 1#5) 0 4) 0x100c324#64 3#5
    (fun b => hdV (hb b) a1) rfl
    (fun b => by rw [xg_bfi5, (h22 b).regs, (h22 b).regs, (h22 b).pc]; simp [upd, e1 b]; rfl) (fun T23 h23 => ?_)
  -- strb w3, [x0, #8]
  refine sSt h23 hlt 0xb324 .B8 (.gpr 3#5) (.Offset (.gpr 0#5) 8#64) (base + 8#64)
    (fun b => hdV (hb b) a1) rfl
    (fun b => by simp [(h23 b).regs, upd])
    (fun b => kw _ _ _ (kw _ _ _ (kw _ _ _ (kw _ _ _ (kw _ _ _ (rB8 b))))))
    (fun b => by simp [(h23 b).regs, upd])
    (fun b => Q812CI.code_wS _ _ _ (h23 b).code (kw _ _ _ (kw _ _ _ (kw _ _ _ (kw _ _ _ (kw _ _ _ (rB8 b)))))))
    (fun T24 h24 => ?_)
  -- the three words read back from `mB6`
  have kH : ∀ b, BytesAt (mB6 (m b) mA base sc (u b) x28 a1 c2 (hb b)) (mA + 0x20#64) (leBytes16 (H b)) :=
    fun b => by
      unfold mB6
      exact Q812CI.bytesAt_wS _ _ _ (Q812CI.bytesAt_wS _ _ _ (Q812CI.bytesAt_wS _ _ _ (Q812CI.bytesAt_wS _ _ _
        (Q812CI.bytesAt_wS _ _ _ (W1 b _ 2 _ (hH b) rfl (by omega) (by omega))
        (nb (a := mA + 0x20#64) (ea := mA + 0x18#64) (n := 2) (k := 4) (by omega) (by omega) (by omega) _ rfl .W32 rfl))
        (nb (a := mA + 0x20#64) (ea := mA + 0x10#64) (n := 2) (k := 8) (by omega) (by omega) (by omega) _ rfl .X64 rfl))
        (nb (a := mA + 0x20#64) (ea := mA + 0x1c#64) (n := 2) (k := 4) (by omega) (by omega) (by omega) _ rfl .W32 rfl))
        (nb (a := mA + 0x20#64) (ea := base) (n := 2) (k := 8) (by omega) (by omega) (by omega) _ rfl .X64 rfl))
        (nb (a := mA + 0x20#64) (ea := base + 8#64) (n := 2) (k := 1) (by omega) (by omega) (by omega) _ rfl .B8 rfl)
  have kA : ∀ b, U32At (mB6 (m b) mA base sc (u b) x28 a1 c2 (hb b)) (mA + 0x18#64) (BitVec.setWidth 32 (avV a1)) :=
    fun b => by
      unfold mB6
      exact Q812CI.bytesAt_wS _ _ _ (Q812CI.bytesAt_wS _ _ _ (Q812CI.bytesAt_wS _ _ _ (av1 b)
        (nb (a := mA + 0x18#64) (ea := mA + 0x1c#64) (n := 4) (k := 4) (by omega) (by omega) (by omega) _ rfl .W32 rfl))
        (nb (a := mA + 0x18#64) (ea := base) (n := 4) (k := 8) (by omega) (by omega) (by omega) _ rfl .X64 rfl))
        (nb (a := mA + 0x18#64) (ea := base + 8#64) (n := 4) (k := 1) (by omega) (by omega) (by omega) _ rfl .B8 rfl)
  have kN : ∀ b, U64At (mB6 (m b) mA base sc (u b) x28 a1 c2 (hb b)) (mA + 8#64) 0#64 :=
    fun b => by
      unfold mB6
      exact Q812CI.bytesAt_wS _ _ _ (Q812CI.bytesAt_wS _ _ _ (Q812CI.bytesAt_wS _ _ _ (Q812CI.bytesAt_wS _ _ _
        (Q812CI.bytesAt_wS _ _ _ (W1 b _ 8 _ (hnx b) rfl (by omega) (by omega))
        (nb (a := mA + 8#64) (ea := mA + 0x18#64) (n := 8) (k := 4) (by omega) (by omega) (by omega) _ rfl .W32 rfl))
        (nb (a := mA + 8#64) (ea := mA + 0x10#64) (n := 8) (k := 8) (by omega) (by omega) (by omega) _ rfl .X64 rfl))
        (nb (a := mA + 8#64) (ea := mA + 0x1c#64) (n := 8) (k := 4) (by omega) (by omega) (by omega) _ rfl .W32 rfl))
        (nb (a := mA + 8#64) (ea := base) (n := 8) (k := 8) (by omega) (by omega) (by omega) _ rfl .X64 rfl))
        (nb (a := mA + 8#64) (ea := base + 8#64) (n := 8) (k := 1) (by omega) (by omega) (by omega) _ rfl .B8 rfl)
  -- ldrh w21, [x19, #0x20]
  refine sLd h24 hlt 0xb328 .W32 .H16 21#5 (.Offset (.gpr 0x13#5) 0x20#64) (mA + 0x20#64)
    (fun b => BitVec.setWidth 64 (H b)) rfl
    (fun b => by simp [(h24 b).regs, upd, e19 b])
    (fun b => (Q812C.u16_read (kH b)).2)
    (fun b => by have e := (Q812C.u16_read (kH b)).1; unfold mB6 at e; simp [e]) (fun T25 h25 => ?_)
  -- ldr w0, [x19, #0x18]
  refine sLd h25 hlt 0xb32c .W32 .W32 0#5 (.Offset (.gpr 0x13#5) 0x18#64) (mA + 0x18#64)
    (fun _ => avV a1) rfl
    (fun b => by simp [(h25 b).regs, upd, e19 b])
    (fun b => (Q812C.u32_read (kA b)).2)
    (fun b => by
      have e := (Q812C.u32_read (kA b)).1; unfold mB6 at e
      simp only [Q772.ldVal, Mem.readSized, e]; simp [sw_sub1, avV])
    (fun T26 h26 => ?_)
  -- ldr x1, [x19, #8]
  refine sLd h26 hlt 0xb330 .W64 .X64 1#5 (.Offset (.gpr 0x13#5) 8#64) (mA + 8#64)
    (fun _ => 0#64) rfl
    (fun b => by simp [(h26 b).regs, upd, e19 b])
    (fun b => (Q812C.u64_read (kN b)).2)
    (fun b => by have e := (Q812C.u64_read (kN b)).1; unfold mB6 at e; simp [e]) (fun T27 h27 => ?_)
  -- and w21, w21, #0xfffff000
  refine stR h27 hlt 0xb334 (.logicalImm .W32 .AND (.gpr 0x15#5) (.gpr 0x15#5) 0xfffff000fffff000#64) 0x100c338#64 21#5
    (fun b => and32 (BitVec.setWidth 64 (H b)) 4294963200#64) rfl
    (fun b => by rw [xg_andI _ _ _ _ rfl rfl, (h27 b).regs, (h27 b).pc]; simp [upd]) (fun T28 h28 => ?_)
  -- orr w2, w2, w21
  refine stR h28 hlt 0xb338 (.logicalShift .W32 .ORR (.gpr 2#5) (.gpr 2#5) (.gpr 0x15#5) .LSL 0) 0x100c33c#64 2#5
    (fun b => w2V sc c2 (H b)) rfl
    (fun b => by rw [xg_orr0, (h28 b).regs, (h28 b).regs, (h28 b).pc]; simp [upd]; rfl) (fun T29 h29 => ?_)
  -- sub w0, w0, #1
  refine stR h29 hlt 0xb33c (.addSubImm .W32 .SUB (.gpr 0#5) (.gpr 0#5) 0x001#12 false) 0x100c340#64 0#5
    (fun _ => sub1V (avV a1)) rfl
    (fun b => by rw [xg_sub1 _ _ _ rfl rfl, (h29 b).regs, (h29 b).pc]; simp [upd]) (fun T30 h30 => ?_)
  -- str w0, [x19, #0x18]
  have r6 : ∀ b {a : BitVec 64} {n : Nat}, Q772.RwN (m b) a n →
      Q772.RwN (mB6 (m b) mA base sc (u b) x28 a1 c2 (hb b)) a n := fun b {a n} h => by
    unfold mB6; exact kw _ _ _ (kw _ _ _ (kw _ _ _ (kw _ _ _ (kw _ _ _ (kw _ _ _ h)))))
  refine sSt h30 hlt 0xb340 .W32 (.gpr 0#5) (.Offset (.gpr 0x13#5) 0x18#64) (mA + 0x18#64)
    (fun _ => sub1V (avV a1)) rfl
    (fun b => by simp [(h30 b).regs, upd, e19 b]) (fun b => r6 b (r18 b))
    (fun b => by simp [(h30 b).regs, upd])
    (fun b => Q812CI.code_wS _ _ _ (h30 b).code (r6 b (r18 b))) (fun T31 h31 => ?_)
  -- strh w2, [x19, #0x20]
  refine sSt h31 hlt 0xb344 .H16 (.gpr 2#5) (.Offset (.gpr 0x13#5) 0x20#64) (mA + 0x20#64)
    (fun b => w2V sc c2 (H b)) rfl
    (fun b => by simp [(h31 b).regs, upd, e19 b]) (fun b => kw _ _ _ (r6 b (r20 b)))
    (fun b => by simp [(h31 b).regs, upd])
    (fun b => Q812CI.code_wS _ _ _ (h31 b).code (kw _ _ _ (r6 b (r20 b)))) (fun T32 h32 => ?_)
  -- cbz x1 (taken)
  refine stJ h32 hlt 0xb348 (.cbz .W64 false (.gpr 1#5) 0x3a8#64) 0x100c6f0#64 rfl
    (fun b => by rw [xg_cbzT _ _ _ rfl (by rw [(h32 b).regs]; simp [upd]), (h32 b).pc]; rfl)
    (fun T33 h33 => ?_)
  refine h T33 _ (fun b => ⟨_, h33 b, by simp [upd], by simp [upd], fun j a0 a1 a2 a3 a4 a5 a6 a21 a22 a28 => by
    simp [upd, a0, a1, a2, a3, a4, a5, a6, a21, a22, a28]⟩)

end

end Q812AS
end

theorem solution : type_of% @Q812AS.segB_q851l_oai := @Q812AS.segB_q851l_oai
