-- Prove2me | solution 1 for Q812AS.nestEnframe_q851l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T14:13:37.207548+00:00
-- url     : https://prove2.me/submissions/c747e2a0-a8b9-4598-94a7-558da4e5a9f1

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

theorem c_cs64 (x y : BitVec 64) :
    ConditionHolds .CS (fsub64 x y) = decide (y.toNat ≤ x.toNat) := by
  simp only [ConditionHolds, fsub64_c]

theorem c_cc64 (x y : BitVec 64) :
    ConditionHolds .CC (fsub64 x y) = decide (x.toNat < y.toNat) := by
  simp only [ConditionHolds, fsub64_c]
  by_cases h : y.toNat ≤ x.toNat <;> simp [h] <;> omega

end Q812C
end

section
-- module Solutions.Q851L.Q812.Calloc2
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

theorem awc_sub (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).fst = x - y := by
  unfold AddWithCarry64; simp; bv_omega
theorem awc32_add (x y : BitVec 32) : (AddWithCarry32 x y false).1 = x + y := by
  unfold AddWithCarry32; simp; bv_omega
theorem se32 (n : Nat) (h : n < 2^31) : BitVec.signExtend 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false]
  · apply BitVec.eq_of_toNat_eq; simp; omega
  · rw [BitVec.msb_eq_decide]; simp; omega

end Q812C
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

theorem SV.weak {E u : State} {X SP : BitVec 64} {m : Memory} {v : BitVec 5 → BitVec 64}
    {ps : Option PState} {O : LinuxOsState} (h : SV E u X SP m v ps O) : SV E u X SP m v none O :=
  ⟨h.pc, h.sp, h.mem, h.regs, fun _ hp => (by cases hp), h.vregs, h.status, h.dit, h.tp, h.fpsr,
    h.excl, h.os, h.code⟩

theorem SV.regs_eq {E u : State} {X SP : BitVec 64} {m : Memory} {v v' : BitVec 5 → BitVec 64}
    {ps : Option PState} {O : LinuxOsState} (h : SV E u X SP m v ps O) (hv : ∀ j, v j = v' j) :
    SV E u X SP m v' ps O :=
  ⟨h.pc, h.sp, h.mem, fun j => (h.regs j).trans (hv j), h.fl, h.vregs, h.status, h.dit, h.tp,
    h.fpsr, h.excl, h.os, h.code⟩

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

/-! ## Stores and loads at the stack pointer -/

/-! ## Casting a view -/

theorem SV.cast {E u : State} {X SP X' SP' : BitVec 64} {m m' : Memory}
    {v v' : BitVec 5 → BitVec 64} {ps : Option PState} {O : LinuxOsState}
    (h : SV E u X SP m v ps O) (hX : X = X') (hSP : SP = SP') (hm : m = m')
    (hv : ∀ j, v j = v' j) : SV E u X' SP' m' v' ps O := by
  subst hX; subst hSP; subst hm; exact h.regs_eq hv

/-! ## Stack windows -/

end Q812L2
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
  refine stJ hS hlt o (.bCond cond off) Y hdec (fun b => ?_) h ha ho h4 hpv (by simp)
  have hf := (hS b).fl p rfl
  have hpc := (hS b).pc
  rw [← hY]
  cases hc : ConditionHolds cond p
  · simp only [execInstPure, CpuState.advancePC, hf, hc, hpc]; rfl
  · simp only [execInstPure, CpuState.setPC, hf, hc, hpc]; rfl

end

attribute [local irreducible] sxtwV zx

end Q812CI
end

section
-- module Solutions.Q851L.Q812.CoreImplT
/-!
# q812 `__libc_malloc_impl` (Brief N): `__unlock` and the common tail

`unlockRun`: `__unlock` (`0x100dbb8`) with the lock word zero returns at once. `tailRun`: from
`0x100c8f8` (the claimed slot's `meta` in `x22`, its index in `x21`/`w23`, `req` in `x20`, the
counter in `w19`) through `__unlock` and the inlined `enframe` to the epilogue at `0x100cb90`.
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

theorem awc_add (x y : BitVec 64) : (AddWithCarry64 x y false).fst = x + y := by
  unfold AddWithCarry64; simp; bv_omega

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

theorem tA_add (G : BitVec 64) (S idx c d : Nat) :
    tA G S idx c + BitVec.ofNat 64 d = tA G S idx (c + d) := by
  unfold tA; rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]

theorem tA_neg (G : BitVec 64) (S idx c d : Nat) (hd : d ≤ c) (hd' : d < 2 ^ 64) :
    tA G S idx c + (0#64 - BitVec.ofNat 64 d) = tA G S idx (c - d) := by
  have : tA G S idx c = tA G S idx (c - d) + BitVec.ofNat 64 d := by
    rw [tA_add, Nat.sub_add_cancel hd]
  rw [this, BitVec.add_assoc]; simp; bv_omega

theorem tA_slot (G : BitVec 64) (S idx : Nat) :
    BitVec.ofNat 64 S * BitVec.ofNat 64 idx + (G + 16#64) = tA G S idx 4 := by
  unfold tA
  rw [← BitVec.ofNat_mul, BitVec.add_comm, BitVec.add_assoc]
  congr 1
  rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]
  congr 1; rw [Nat.mul_comm]; omega

theorem awc_t (x y : BitVec 64) : (AddWithCarry64 x y true).fst = x + y + 1#64 := by
  unfold AddWithCarry64; simp; bv_omega

theorem sub4_eq (x : BitVec 64) : x + 18446744073709551611#64 + 1#64 = x - 4#64 := by bv_omega

theorem ofNat_sub2 (Z r : Nat) (h : r ≤ Z) (hZ : Z < 2 ^ 64) :
    BitVec.ofNat 64 Z - BitVec.ofNat 64 r = BitVec.ofNat 64 (Z - r) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hZ, Nat.mod_eq_of_lt (show r < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show Z - r < 2 ^ 64 by omega)]
  omega

theorem tA_m (G : BitVec 64) (S idx c d : Nat) (hd : d ≤ c) (k : BitVec 64)
    (hk : k = 0#64 - BitVec.ofNat 64 d) (hd' : d < 2 ^ 64 := by omega) :
    tA G S idx c + k = tA G S idx (c - d) := by
  rw [hk]; exact tA_neg G S idx c d hd hd'

theorem tA_end (G : BitVec 64) (S idx : Nat) (hS : 4 ≤ S) :
    tA G S idx 4 + (BitVec.ofNat 64 S - 4#64) = tA G S idx S := by
  have e : tA G S idx 4 + (BitVec.ofNat 64 S - 4#64) = tA G S idx (4 + S) + (0#64 - BitVec.ofNat 64 4) := by
    rw [← tA_add]; bv_omega
  rw [e, tA_neg _ _ _ _ _ (by omega) (by omega)]; congr 1; omega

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

/-- Distinct bytes of the region are distinct addresses. -/
theorem tA_ne {G : BitVec 64} {S idx c c' : Nat} (hb : G.toNat + 12 + idx * S + S < 2 ^ 64)
    (hc : c < S) (hc' : c' < S) (h : c ≠ c') : tA G S idx c ≠ tA G S idx c' := by
  intro e
  have := congrArg BitVec.toNat e
  unfold tA at this
  rw [Q772.toNat_add_of _ _ (by omega), Q772.toNat_add_of _ _ (by omega)] at this
  omega

/-- A write of `sz` bytes at region byte `c` does not touch region byte `c'` outside it. -/
theorem rd_wS_tA {m : Memory} {G : BitVec 64} {S idx c c' : Nat}
    (hb : G.toNat + 12 + idx * S + S < 2 ^ 64) (sz : MemWidth) (x : BitVec 64)
    (hc : c + sz.bytes ≤ S) (hc' : c' < S) (h : c' < c ∨ c + sz.bytes ≤ c') :
    (m.writeSized sz (tA G S idx c) x).read8 (tA G S idx c') = m.read8 (tA G S idx c') := by
  refine rd_wS_ne sz _ x _ (fun j hj => ?_)
  rw [tA_add]
  exact tA_ne hb hc' (by omega) (by omega)

theorem rwN_tA {m : Memory} {G : BitVec 64} {S idx c n : Nat}
    (h : ∀ c, c < S → IsRw m (tA G S idx c)) (hc : c + n ≤ S) : Q772.RwN m (tA G S idx c) n :=
  fun i hi => by rw [tA_add]; exact h _ (by omega)

theorem tSm_le : ∀ x, x < 256 → x ≤ tSm x ∧ tSm x ≤ 2 * x := by decide

theorem tOff_le (o sl : Nat) (ho : o < 256) : tOff o sl ≤ sl ∧ tOff o sl ≤ o := by
  unfold tOff
  split
  · omega
  · have h1 := tSm_le sl (by omega)
    have h2 : o &&& tSm sl ≤ tSm sl := Nat.and_le_right
    have h3 : o &&& tSm sl ≤ o := Nat.and_le_left
    split <;> omega

theorem tOff0_lt (B3 : BitVec 8) (H16 : BitVec 16) (C : BitVec 64) : tOff0 B3 H16 C < 256 := by
  unfold tOff0; split <;> omega

theorem tO_le (B3 : BitVec 8) (H16 : BitVec 16) (C : BitVec 64) (Z req : Nat) :
    tO B3 H16 C Z req ≤ (Z - req - 4) / 16 ∧ tO B3 H16 C Z req < 256 := by
  have := tOff_le (tOff0 B3 H16 C) ((Z - req - 4) / 16) (tOff0_lt _ _ _)
  have := tOff0_lt B3 H16 C
  unfold tO; omega

theorem rr_wS {m : Memory} {G : BitVec 64} {S idx : Nat} (sz : MemWidth) (ea x : BitVec 64)
    (h : ∀ c, c < S → IsRw m (tA G S idx c)) : ∀ c, c < S → IsRw (m.writeSized sz ea x) (tA G S idx c) :=
  fun c hc => rw_wS sz ea x (h c hc)

theorem z32 (a b : Nat) (hb : b ≤ a) (hab : a - b < 2^32) (ha : a < 2^64) :
    (Q812C.fsub32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)).z = decide (a = b) := by
  unfold Q812C.fsub32 AddWithCarry32
  simp
  by_cases h : a = b
  · subst h; simp; bv_omega
  · simp [h]
    intro e; have := congrArg BitVec.toNat e
    simp [BitVec.toNat_add, BitVec.toNat_not] at this
    omega

theorem v32 (a b : Nat) (hb : b ≤ a) (hab : a - b < 2^32) (ha : a < 2^64) :
    BitVec.setWidth 64 (AddWithCarry32 (BitVec.setWidth 32 (BitVec.ofNat 64 a))
      (~~~(BitVec.setWidth 32 (BitVec.ofNat 64 b))) true).1 = BitVec.ofNat 64 (a - b) := by
  unfold AddWithCarry32
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_not]
  omega

theorem v32' (a b : Nat) (hb : b ≤ a) (hab : a - b < 2^32) (ha : a < 2^64) :
    BitVec.setWidth 64 (AddWithCarry32 (BitVec.ofNat 32 a) (~~~(BitVec.ofNat 32 b)) true).1 =
      BitVec.ofNat 64 (a - b) := by
  have := v32 a b hb hab ha
  simpa using this

theorem tA_subG (G : BitVec 64) (S idx d : Nat) :
    tA G S idx (4 + d) - (G + 16#64) = BitVec.ofNat 64 (idx * S + d) := by
  unfold tA
  rw [show 12 + idx * S + (4 + d) = (idx * S + d) + 16 by omega, BitVec.ofNat_add]
  bv_omega

theorem tA_diff (G : BitVec 64) (S idx c d : Nat) (h : c ≤ d) :
    tA G S idx d - tA G S idx c = BitVec.ofNat 64 (d - c) := by
  have : tA G S idx d = tA G S idx c + BitVec.ofNat 64 (d - c) := by
    rw [tA_add]; congr 1; omega
  rw [this]; bv_omega

theorem sx_neg (r : Nat) (h1 : 0 < r) (h2 : r < 2^31) :
    BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.ofNat 64 (2^32 - r))) =
      0#64 - BitVec.ofNat 64 r := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_signExtend]
  have hm : (BitVec.ofNat 32 (4294967296 - r)).msb = true := by
    rw [BitVec.msb_eq_decide]; simp; omega
  simp [hm]
  omega

theorem sx_neg' (r : Nat) (h1 : 0 < r) (h2 : r < 2^31) :
    BitVec.signExtend 64 (BitVec.ofNat 32 (2^32 - r)) = 0#64 - BitVec.ofNat 64 r := by
  have := sx_neg r h1 h2; simpa using this

theorem neg32 (r : Nat) (h1 : 0 < r) (h2 : r < 2^31) :
    BitVec.setWidth 64 (AddWithCarry32 0#32 (~~~(BitVec.setWidth 32 (BitVec.ofNat 64 r))) true).1 =
      BitVec.ofNat 64 (2^32 - r) := by
  unfold AddWithCarry32
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_not]
  omega

theorem div16 (idx Z off : Nat) (h : Z % 16 = 0) :
    (idx * Z + 16 * off) / 16 = idx * (Z / 16) + off := by
  obtain ⟨q, rfl⟩ : ∃ q, Z = 16 * q := ⟨Z / 16, by omega⟩
  rw [Nat.mul_div_cancel_left _ (by omega), Nat.mul_left_comm, ← Nat.mul_add,
    Nat.mul_div_cancel_left _ (by omega)]

theorem neg32' (r : Nat) (h1 : 0 < r) (h2 : r < 2^31) :
    BitVec.setWidth 64 (AddWithCarry32 0#32 (~~~(BitVec.ofNat 32 r)) true).1 =
      BitVec.ofNat 64 (2^32 - r) := by
  have := neg32 r h1 h2; simpa using this

theorem c_eqz (p : PState) : ConditionHolds .EQ p = p.z := rfl

theorem upd_ne' (v : BitVec 5 → BitVec 64) (d : BitVec 5) (x : BitVec 64) (j : BitVec 5)
    (h : d.toNat ≠ j.toNat) : upd v d x j = v j := by
  unfold upd; rw [if_neg]; intro e; subst e; exact h rfl

theorem or_ofNat (x y : Nat) (hx : x < 2^64) (hy : y < 2^64) :
    BitVec.ofNat 64 x ||| BitVec.ofNat 64 y = BitVec.ofNat 64 (x ||| y) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_or, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

theorem shr_ofNat (x k : Nat) (hx : x < 2^64) :
    BitVec.ofNat 64 x >>> k = BitVec.ofNat 64 (x / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hx]
  exact (Nat.mod_eq_of_lt (by have := Nat.div_le_self x (2^k); omega)).symm

theorem exW {P : Bool → (BitVec 5 → BitVec 64) → Prop} (h : ∀ b, ∃ w, P b w) :
    ∃ w : Bool → BitVec 5 → BitVec 64, ∀ b, P b (w b) :=
  ⟨fun b => Classical.choose (h b), fun b => Classical.choose_spec (h b)⟩

section
variable {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}

/-- A register write `d := x b` with flags `p b`, next pc `Y`, no effects. -/
theorem stRF {X : BitVec 64}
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
    · exact H.regs j, fun q hq => (by cases hq; rfl), H.vregs, H.status, H.dit, H.tp, H.fpsr,
    H.excl, H.os, H.code⟩

end

end Q812CI
end

section
-- module Solutions.Q851L.Q851.AllocSlot_GA8
/-!
# q812 `alloc_slot` (Brief T): the size test, `0x100c158`–`0x100c17c` and `0x100c1d4`–`0x100c1f4`

`sxtw x28, w20; cmp w20, #1; lsr x1, x4, #1` (`pagesize / 2 = 2048`); `b.eq` to the `cnt == 1`
adjustment (`size + 16 ≤ 2048`: `cnt = 2`, back to the test; else straight to the mapped group);
`mul x0, x24, x28; add x3, x0, #16; cmp x3, x1; b.ls` to the nested group `0x100c488`, else
`lsl w6, w20, #2; sxtw x6, w6` and the mapped group `0x100c180`.

`c2 sc u`: the count after the adjustment. `KR3`; obligations `GrpMap` (`0x100c180`,
`2048 < size * c2 + 16`) and `GrpNst` (`0x100c488`, `size * c2 + 16 ≤ 2048`);
`grpK_of hP hN' : GrpK k env NI`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd fsub32 fsub64)
open Q812CI (sBc)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Q772.ldVal Mem.readSized

theorem x_sxtwN (u : State) (d n : BitVec 5) (c : Nat) (hc : c < 2 ^ 31)
    (h : u.regs.read n = BitVec.ofNat 64 c) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) :
    execInstPure (.bitfield .W64 .SBFM (.gpr d) (.gpr n) 0 31) u =
      { u with regs := u.regs.write d (BitVec.ofNat 64 c), pc := u.pc + 4#64 } := by
  have h31 : (BitVec.ofNat 64 c)[31] = false := by
    first
      | simp [Nat.testBit_lt_two_pow hc]
      | (simp; exact Nat.testBit_lt_two_pow hc)
      | (rw [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat]; simp [Nat.testBit_lt_two_pow hc])
  simp (config := {decide := true}) [h, hd, hn, h31]
  congr 1; apply BitVec.eq_of_toNat_eq; simp
  rw [show (4294967295 : Nat) = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

end Q812AS
end

section
-- module Solutions.Q851L.Q851.AllocSlot_NP18
/-!
# q812 `alloc_slot` (Brief T): the nested group's `enframe` (`0x100c5b4`–`0x100c6a0`)

After the recursive `alloc_slot(j)` returned slot `idx` of the parent group (`g->mem` at `MT + 0x10`,
stride `Z`), the outer call frames the slot as a block of `n` bytes (`n = 16 * size_classes[sc] - 4`)
exactly as `__libc_malloc_impl`'s inlined `enframe` does (`Q812CI.tailB`): the offset from the slot's
old header or the counter `ctx.mmap_counter` (in `w2`), reduced below the slack, the header bytes,
the suffix bytes. Same pure model (`Q812CI.tA`, `tO`, `enM`); only the registers differ
(stride `x6`, `n` in `x3`/`w5`, `idx` in `w1`, counter in `w2`, meta in `x7`, slack `x9`, end `x8`).
Ends at `0x100c6a0` (the nested group's set-up) with `w3 = cnt + 1` (`w20 = cnt`).
-/

open Arm64 ChachaPolyCt Mng

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812C (TR rd_wr upd)
open Q812L2
open Q812CI (tA tOff0 tSm tOff tRem tM1 tM2 tM3 tM4 enM tA_add tA_neg tA_slot awc_t sub4_eq ofNat_sub2
  tA_m tA_end rw_wS code_wS rd_wS_ne bytesAt_wS tA_ne rd_wS_tA rwN_tA tO tSm_le tOff_le tOff0_lt tO_le
  rr_wS z32 v32 v32' tA_subG tA_diff sx_neg sx_neg' neg32 neg32' div16 c_eqz upd_ne' or_ofNat shr_ofNat
  exW stRF awc_add sLd sSt sBc)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

section
variable {k : State → State} {s S : Bool → State} {Q : (Bool → State) → Prop}
    {E : Bool → State} {SP : BitVec 64} {m : Bool → Memory} {v : Bool → BitVec 5 → BitVec 64}
    {ps : Bool → Option PState} {O : Bool → LinuxOsState}

set_option maxHeartbeats 1600000 in
/-- The nested group's `enframe`, from `0x100c5b4` to `0x100c6a0`. -/
theorem nestEnframe_q851l_oai {MT G C : BitVec 64} {Z idx n cnt : Nat} {B3 : BitVec 8} {H16 : BitVec 16}
    (hS : ∀ b, SV (E b) (S b) 0x100c5b4#64 SP (m b) (v b) (ps b) (O b))
    (hlt : ∀ b, SP.toNat < (s b).sp.toNat)
    (h1 : ∀ b, v b 1#5 = BitVec.ofNat 64 idx) (h2 : ∀ b, v b 2#5 = C)
    (h3 : ∀ b, v b 3#5 = BitVec.ofNat 64 n) (h5 : ∀ b, v b 5#5 = BitVec.ofNat 64 n)
    (h6 : ∀ b, v b 6#5 = BitVec.ofNat 64 Z) (h7 : ∀ b, v b 7#5 = MT)
    (h20 : ∀ b, v b 20#5 = BitVec.ofNat 64 cnt)
    (hG : ∀ b, U64At (m b) (MT + 0x10#64) G)
    (hz : ∀ b, (m b).read8 (tA G Z idx 0) = 0#8)
    (hb3 : ∀ b, (m b).read8 (tA G Z idx 1) = B3)
    (hh : B3 ≠ 0#8 → ∀ b, (m b).read16 (tA G Z idx 2) = H16)
    (hrw : ∀ b c, c < Z → IsRw (m b) (tA G Z idx c))
    (hZ16 : Z % 16 = 0) (hreq : n + 4 ≤ Z) (hidx : idx < 32) (hZ : Z < 2 ^ 60)
    (hrem : Z - 4 - n < 2 ^ 31) (hGb : G.toNat + 12 + idx * Z + Z < 2 ^ 64) (hcnt : cnt + 1 < 2 ^ 31)
    (hMT : ∀ c, c < Z → ∀ y, y < 8 → MT + 0x10#64 + BitVec.ofNat 64 y ≠ tA G Z idx c)
    (H : ∀ T : Bool → State, (∀ b, ∃ w : BitVec 5 → BitVec 64,
      SV (E b) (T b) 0x100c6a0#64 SP (enM G Z idx n (tO B3 H16 C Z n) (m b)) w none (O b) ∧
      w 0#5 = tA G Z idx (4 + 16 * tO B3 H16 C Z n) ∧ w 3#5 = BitVec.ofNat 64 (cnt + 1) ∧
      ∀ j : BitVec 5, 12 ≤ j.toNat ∨ j.toNat = 7 → w j = v b j) → TR k s T Q) :
    TR k s S Q := by
  have hO := tO_le B3 H16 C Z n
  have hsl : 16 * ((Z - n - 4) / 16) ≤ Z - n - 4 := Nat.mul_div_le _ _
  generalize hoff : tO B3 H16 C Z n = off at H hO
  -- the header byte, at `0x100c690`
  have K90 : ∀ T : Bool → State, (∀ b, ∃ w : BitVec 5 → BitVec 64,
      SV (E b) (T b) 0x100c690#64 SP (tM3 G Z idx n off
        (tM2 G Z idx off (tM1 G Z idx off (m b)))) w none (O b) ∧
      w 0#5 = tA G Z idx (4 + 16 * off) ∧ w 1#5 = BitVec.ofNat 64 idx ∧
      w 6#5 = BitVec.ofNat 64 (32 * ibHdrTag5 (tRem Z n off)) ∧
      (∀ c, c < Z → IsRw (tM3 G Z idx n off
        (tM2 G Z idx off (tM1 G Z idx off (m b)))) (tA G Z idx c)) ∧
      ∀ j : BitVec 5, 12 ≤ j.toNat ∨ j.toNat = 7 → w j = v b j) → TR k s T Q := by
    intro T hT0
    obtain ⟨w, hw⟩ := exW hT0
    have hT := fun b => (hw b).1
    have ht5 : ibHdrTag5 (tRem Z n off) ≤ 5 := by
      unfold ibHdrTag5; split
      · omega
      · split <;> omega
    refine stR hT hlt 0xb690 (.logicalImm .W32 .AND (.gpr 2#5) (.gpr 1#5) 0x0000001f0000001f#64)
      0x100c694#64 2 (fun _ => BitVec.ofNat 64 idx) rfl
      (fun b => by
        simp [(hT b).regs, (hT b).pc, (hw b).2.2.1]; congr 1; apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_and]
        rw [show (31 : Nat) = 2^5 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]; omega)
      (fun T hT => ?_)
    refine stR hT hlt 0xb694 (.addSubImm .W32 .ADD (.gpr 3#5) (.gpr 20#5) 0x001#12 false)
      0x100c698#64 3 (fun _ => BitVec.ofNat 64 (cnt + 1)) rfl
      (fun b => by
        simp [(hT b).regs, (hT b).pc, (hw b).2.2.2.2.2 20#5 (by decide), h20 b, Q812C.awc32_add]
        congr 1
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega)
      (fun T hT => ?_)
    refine stR hT hlt 0xb698 (.addSubShift .W32 .ADD (.gpr 2#5) (.gpr 6#5) (.gpr 2#5) .LSL 0)
      0x100c69c#64 2 (fun _ => BitVec.ofNat 64 (32 * ibHdrTag5 (tRem Z n off) + idx)) rfl
      (fun b => by
        simp [(hT b).regs, (hT b).pc, (hw b).2.2.2.1, Q812C.awc32_add]; congr 1
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega)
      (fun T hT => ?_)
    refine sSt hT hlt 0xb69c .B8 (.gpr 2#5) (.UnscaledOffset (.gpr 0#5) 0xfffffffffffffffd#64)
      (tA G Z idx (16 * off + 1))
      (fun _ => BitVec.ofNat 64 (32 * ibHdrTag5 (tRem Z n off) + idx)) rfl
      (fun b => by
        simp [(hT b).regs, (hw b).2.1]
        rw [tA_m G Z idx _ 3 (by omega) 0xfffffffffffffffd#64 (by decide)]; congr 1; omega)
      (fun b => rwN_tA (hw b).2.2.2.2.1 (by simp [MemWidth.bytes]; omega))
      (fun b => by simp [(hT b).regs])
      (fun b => code_wS _ _ _ (hT b).code (rwN_tA (hw b).2.2.2.2.1 (by simp [MemWidth.bytes]; omega)))
      (fun T hT' => H T (fun b => ⟨_, (hT' b).weak, by simp [(hw b).2.1], by simp, fun j hj => by
        simp (disch := (simp; omega)) only [upd_ne']; exact (hw b).2.2.2.2.2 j hj⟩))
  -- the header and the suffix, at `0x100c650`
  have K50 : ∀ T : Bool → State, (∀ b, ∃ w : BitVec 5 → BitVec 64,
      SV (E b) (T b) 0x100c650#64 SP (tM1 G Z idx off (m b)) w none (O b) ∧
      w 0#5 = tA G Z idx (4 + 16 * off) ∧ w 1#5 = BitVec.ofNat 64 idx ∧ w 4#5 = G + 16#64 ∧
      w 5#5 = BitVec.ofNat 64 n ∧ w 6#5 = 0#64 ∧ w 8#5 = tA G Z idx Z ∧
      (∀ c, c < Z → IsRw (tM1 G Z idx off (m b)) (tA G Z idx c)) ∧
      ∀ j : BitVec 5, 12 ≤ j.toNat ∨ j.toNat = 7 → w j = v b j) → TR k s T Q := by
    intro T hT0
    obtain ⟨w, hw⟩ := exW hT0
    have hT := fun b => (hw b).1
    have w0 := fun b => (hw b).2.1
    have w1 := fun b => (hw b).2.2.1
    have w4 := fun b => (hw b).2.2.2.1
    have w5 := fun b => (hw b).2.2.2.2.1
    have w6 := fun b => (hw b).2.2.2.2.2.1
    have w8 := fun b => (hw b).2.2.2.2.2.2.1
    have wrw := fun b => (hw b).2.2.2.2.2.2.2.1
    have wk := fun b => (hw b).2.2.2.2.2.2.2.2
    refine stR hT hlt 0xb650 (.addSubShift .W64 .SUB (.gpr 4#5) (.gpr 0#5) (.gpr 4#5) .LSL 0)
      0x100c654#64 4 (fun _ => BitVec.ofNat 64 (idx * Z + 16 * off)) rfl
      (fun b => by simp [(hT b).regs, (hT b).pc, w0 b, w4 b, Q812C.awc_sub, tA_subG]) (fun T hT => ?_)
    refine stR hT hlt 0xb654 (.logicalImm .W32 .AND (.gpr 1#5) (.gpr 1#5) 0x000000ff000000ff#64)
      0x100c658#64 1 (fun _ => BitVec.ofNat 64 idx) rfl
      (fun b => by
        simp [(hT b).regs, (hT b).pc, w1 b]; congr 1; apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_and]
        rw [show (255 : Nat) = 2^8 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]; omega) (fun T hT => ?_)
    refine sSt hT hlt 0xb658 .B8 (.gpr 1#5) (.UnscaledOffset (.gpr 0#5) 0xfffffffffffffffd#64)
      (tA G Z idx (16 * off + 1)) (fun _ => BitVec.ofNat 64 idx) rfl
      (fun b => by
        simp [(hT b).regs, w0 b]
        rw [tA_m G Z idx _ 3 (by omega) 0xfffffffffffffffd#64 (by decide)]; congr 1; omega)
      (fun b => rwN_tA (wrw b) (by simp [MemWidth.bytes]; omega))
      (fun b => by simp [(hT b).regs])
      (fun b => code_wS _ _ _ (hT b).code (rwN_tA (wrw b) (by simp [MemWidth.bytes]; omega)))
      (fun T hT => ?_)
    refine stR hT hlt 0xb65c (.addSubShift .W64 .SUB (.gpr 3#5) (.gpr 8#5) (.gpr 0#5) .LSL 0)
      0x100c660#64 3 (fun _ => BitVec.ofNat 64 (Z - (4 + 16 * off))) rfl
      (fun b => by
        simp [(hT b).regs, (hT b).pc, w0 b, w8 b, Q812C.awc_sub,
          tA_diff _ _ _ _ _ (show 4 + 16 * off ≤ Z by omega)])
      (fun T hT => ?_)
    refine stR hT hlt 0xb660 (.bitfield .W64 .UBFM (.gpr 4#5) (.gpr 4#5) 4 63) 0x100c664#64 4
      (fun _ => BitVec.ofNat 64 (idx * (Z / 16) + off)) rfl
      (fun b => by
        simp (config := {decide := true}) [(hT b).regs, (hT b).pc]; congr 1
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        rw [Nat.mod_eq_of_lt (show idx * Z + 16 * off < 2 ^ 64 by omega), div16 _ _ _ hZ16,
          Nat.mod_eq_of_lt (by have := div16 idx Z off hZ16; omega)]) (fun T hT => ?_)
    have wrw1 : ∀ b c, c < Z → IsRw (((tM1 G Z idx off (m b)).writeSized .B8 (tA G Z idx (16 * off + 1))
        (BitVec.ofNat 64 idx))) (tA G Z idx c) := fun b => rr_wS _ _ _ (wrw b)
    refine sSt hT hlt 0xb664 .H16 (.gpr 4#5) (.UnscaledOffset (.gpr 0#5) 0xfffffffffffffffe#64)
      (tA G Z idx (16 * off + 2)) (fun _ => BitVec.ofNat 64 (idx * (Z / 16) + off)) rfl
      (fun b => by
        simp [(hT b).regs, w0 b]
        rw [tA_m G Z idx _ 2 (by omega) 0xfffffffffffffffe#64 (by decide)]; congr 1; omega)
      (fun b => rwN_tA (wrw1 b) (by simp [MemWidth.bytes]; omega))
      (fun b => by simp [(hT b).regs])
      (fun b => code_wS _ _ _ (hT b).code (rwN_tA (wrw1 b) (by simp [MemWidth.bytes]; omega)))
      (fun T hT => ?_)
    have hre : Z - (4 + 16 * off) - n = tRem Z n off := by unfold tRem; omega
    have hrl : tRem Z n off < 2 ^ 31 := by unfold tRem; omega
    refine stRF hT hlt 0xb668 (.addSubShift .W32 .SUBS (.gpr 5#5) (.gpr 3#5) (.gpr 5#5) .LSL 0)
      0x100c66c#64 5 (fun _ => BitVec.ofNat 64 (tRem Z n off))
      (fun _ => Q812C.fsub32 (BitVec.ofNat 64 (Z - (4 + 16 * off))) (BitVec.ofNat 64 n)) rfl
      (fun b => by
        simp [(hT b).regs, (hT b).pc, w5 b, Q812C.fsub32]
        rw [v32' _ _ (by omega) (by omega) (by omega), hre]) (fun T hT => ?_)
    have hz32 := z32 (Z - (4 + 16 * off)) n (by omega) (by omega) (by omega)
    have wrw2 : ∀ b c, c < Z → IsRw (tM2 G Z idx off (tM1 G Z idx off (m b))) (tA G Z idx c) :=
      fun b => rr_wS _ _ _ (wrw1 b)
    by_cases h0 : tRem Z n off = 0
    · refine sBc hT hlt 0xb66c .EQ 0x24#64 0x100c690#64 rfl
        (by
          rw [c_eqz, hz32,
            decide_eq_true (show Z - (4 + 16 * off) = n by unfold tRem at h0; omega)]; rfl)
        (fun T hT' => ?_)
      have em : ∀ b, tM2 G Z idx off (tM1 G Z idx off (m b)) =
          tM3 G Z idx n off (tM2 G Z idx off (tM1 G Z idx off (m b))) := fun b => by
        unfold tM3; rw [if_pos h0]
      refine K90 T (fun b => ⟨_, ((hT' b).weak).cast rfl rfl (em b) (fun _ => rfl), ?_, ?_, ?_,
        fun c hc => by rw [← em b]; exact wrw2 b c hc, fun j hj => ?_⟩)
      · simp [w0 b]
      · simp
      · simp [w6 b, h0, ibHdrTag5]
      · simp (disch := (simp; omega)) only [upd_ne']; exact wk b j hj
    · refine sBc hT hlt 0xb66c .EQ 0x24#64 0x100c670#64 rfl
        (by
          rw [c_eqz, hz32,
            decide_eq_false (show ¬ Z - (4 + 16 * off) = n by unfold tRem at h0; omega)]; rfl)
        (fun T hT => ?_)
      refine stR hT hlt 0xb670 (.addSubShift .W32 .SUB (.gpr 1#5) .xzr (.gpr 5#5) .LSL 0)
        0x100c674#64 1 (fun _ => BitVec.ofNat 64 (2 ^ 32 - tRem Z n off)) rfl
        (fun b => by
          simp [(hT b).regs, (hT b).pc]; rw [neg32' _ (by omega) hrl]) (fun T hT => ?_)
      refine stF hT hlt 0xb674 (.addSubImm .W32 .SUBS .xzr (.gpr 5#5) 0x004#12 false) 0x100c678#64
        (fun _ => Q812C.fsub32 (BitVec.ofNat 64 (tRem Z n off)) 4#64) rfl
        (fun b => by simp [(hT b).regs, (hT b).pc, Q812C.fsub32]) (fun T hT => ?_)
      have hc3 : Z - tRem Z n off = 16 * off + 4 + n := by unfold tRem; omega
      refine sSt hT hlt 0xb678 .B8 .xzr (.RegOffset (.gpr 8#5) (.gpr 1#5) .SXTW 0)
        (tA G Z idx (16 * off + 4 + n)) (fun _ => 0#64) rfl
        (fun b => by
          simp [(hT b).regs, w8 b]
          rw [sx_neg' _ (by omega) hrl, tA_neg _ _ _ _ _ (by unfold tRem; omega) (by omega), hc3])
        (fun b => rwN_tA (wrw2 b) (by simp [MemWidth.bytes]; omega))
        (fun b => by simp [(hT b).regs])
        (fun b => code_wS _ _ _ (hT b).code (rwN_tA (wrw2 b) (by simp [MemWidth.bytes]; omega)))
        (fun T hT => ?_)
      have wrw3 : ∀ b c, c < Z → IsRw ((tM2 G Z idx off (tM1 G Z idx off (m b))).writeSized .B8
          (tA G Z idx (16 * off + 4 + n)) 0#64) (tA G Z idx c) := fun b => rr_wS _ _ _ (wrw2 b)
      have hle := Q812C.c_le32 (BitVec.ofNat 64 (tRem Z n off)) 4#64
        (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hrl) (by decide)
      -- the byte read back: the header byte written at `0x100c658`
      have hidx8 : ∀ M : Memory, ((M.writeSized .B8 (tA G Z idx (16 * off + 1))
          (BitVec.ofNat 64 idx)).writeSized .H16 (tA G Z idx (16 * off + 2))
            (BitVec.ofNat 64 (idx * (Z / 16) + off))).read8 (tA G Z idx (16 * off + 1)) =
          BitVec.ofNat 8 idx := fun M => by
        rw [rd_wS_tA hGb _ _ (by simp [MemWidth.bytes]; omega) (by omega) (by omega)]
        simp only [Mem.writeSized]; rw [Q772.read8_write8, if_pos rfl]
        apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
      by_cases h4 : tRem Z n off ≤ 4
      · refine sBc hT hlt 0xb67c .LE 0x68#64 0x100c6e4#64 rfl
          (by
            rw [hle, decide_eq_true (show (BitVec.ofNat 64 (tRem Z n off)).toNat ≤ (4#64).toNat by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact h4)]; rfl) (fun T hT => ?_)
        refine sLd hT hlt 0xb6e4 .W32 .B8 1 (.UnscaledOffset (.gpr 0#5) 0xfffffffffffffffd#64)
          (tA G Z idx (16 * off + 1)) (fun _ => BitVec.ofNat 64 idx) rfl
          (fun b => by
            simp [(hT b).regs, w0 b]
            rw [tA_m G Z idx _ 3 (by omega) 0xfffffffffffffffd#64 (by decide)]; congr 1; omega)
          (fun b => Q772.canRead_rw (rwN_tA (wrw3 b) (by simp [MemWidth.bytes]; omega)))
          (fun b => by
            simp only [Q772.ldVal, Mem.readSized, Bool.false_eq_true, if_false]
            rw [rd_wS_tA hGb _ _ (by simp [MemWidth.bytes]; omega) (by omega) (by omega), hidx8]
            apply BitVec.eq_of_toNat_eq; simp; omega) (fun T hT => ?_)
        refine stR hT hlt 0xb6e8 (.bitfield .W32 .UBFM (.gpr 6#5) (.gpr 5#5) 27 2) 0x100c6ec#64 6
          (fun _ => BitVec.ofNat 64 (32 * tRem Z n off)) rfl
          (fun b => by
            simp (config := {decide := true}) [(hT b).regs, (hT b).pc]; congr 1
            apply BitVec.eq_of_toNat_eq
            simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
            rw [show (7 : Nat) = 2^3 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]; omega) (fun T hT => ?_)
        refine stJ hT hlt 0xb6ec (.b 0xffffffffffffffa4#64) 0x100c690#64 rfl
          (fun b => by simp [(hT b).pc]) (fun T hT' => ?_)
        have em : ∀ b, (tM2 G Z idx off (tM1 G Z idx off (m b))).writeSized .B8
            (tA G Z idx (16 * off + 4 + n)) 0#64 =
            tM3 G Z idx n off (tM2 G Z idx off (tM1 G Z idx off (m b))) := fun b => by
          unfold tM3; rw [if_neg h0, if_pos h4]
        have hT2 := fun b => ((hT' b).weak).cast rfl rfl (em b) (fun _ => rfl)
        refine K90 T (fun b => ⟨_, hT2 b, ?_, ?_, ?_,
          fun c hc => by rw [← em b]; exact wrw3 b c hc, fun j hj => ?_⟩)
        · simp [w0 b]
        · simp
        · simp [ibHdrTag5, h0, h4]
        · simp (disch := (simp; omega)) only [upd_ne']; exact wk b j hj
      · refine sBc hT hlt 0xb67c .LE 0x68#64 0x100c680#64 rfl
          (by
            rw [hle, decide_eq_false (show ¬ (BitVec.ofNat 64 (tRem Z n off)).toNat ≤ (4#64).toNat by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact h4)]; rfl) (fun T hT => ?_)
        have hz5 : 16 * off + 4 + n ≤ Z - 5 := by unfold tRem at h4; omega
        refine sSt hT hlt 0xb680 .B8 .xzr (.UnscaledOffset (.gpr 8#5) 0xfffffffffffffffb#64)
          (tA G Z idx (Z - 5)) (fun _ => 0#64) rfl
          (fun b => by
            simp [(hT b).regs, w8 b]
            rw [tA_m G Z idx _ 5 (by omega) 0xfffffffffffffffb#64 (by decide)])
          (fun b => rwN_tA (wrw3 b) (by simp [MemWidth.bytes]; omega))
          (fun b => by simp [(hT b).regs])
          (fun b => code_wS _ _ _ (hT b).code (rwN_tA (wrw3 b) (by simp [MemWidth.bytes]; omega)))
          (fun T hT => ?_)
        refine stR hT hlt 0xb684 (.moveWide .W32 .MOVZ (.gpr 6#5) 0x00a0#16 0) 0x100c688#64 6
          (fun _ => 0xa0#64) rfl (fun b => by simp [(hT b).pc]) (fun T hT => ?_)
        have wrw4 := fun b => rr_wS (S := Z) (G := G) (idx := idx) .B8 (tA G Z idx (Z - 5)) 0#64 (wrw3 b)
        refine sSt hT hlt 0xb688 .W32 (.gpr 5#5) (.UnscaledOffset (.gpr 8#5) 0xfffffffffffffffc#64)
          (tA G Z idx (Z - 4)) (fun _ => BitVec.ofNat 64 (tRem Z n off)) rfl
          (fun b => by
            simp [(hT b).regs, w8 b]
            rw [tA_m G Z idx _ 4 (by omega) 0xfffffffffffffffc#64 (by decide)])
          (fun b => rwN_tA (wrw4 b) (by simp [MemWidth.bytes]; omega))
          (fun b => by simp [(hT b).regs])
          (fun b => code_wS _ _ _ (hT b).code (rwN_tA (wrw4 b) (by simp [MemWidth.bytes]; omega)))
          (fun T hT => ?_)
        have wrw5 := fun b => rr_wS (S := Z) (G := G) (idx := idx) .W32 (tA G Z idx (Z - 4))
          (BitVec.ofNat 64 (tRem Z n off)) (wrw4 b)
        refine sLd hT hlt 0xb68c .W32 .B8 1 (.UnscaledOffset (.gpr 0#5) 0xfffffffffffffffd#64)
          (tA G Z idx (16 * off + 1)) (fun _ => BitVec.ofNat 64 idx) rfl
          (fun b => by
            simp [(hT b).regs, w0 b]
            rw [tA_m G Z idx _ 3 (by omega) 0xfffffffffffffffd#64 (by decide)]; congr 1; omega)
          (fun b => Q772.canRead_rw (rwN_tA (wrw5 b) (by simp [MemWidth.bytes]; omega)))
          (fun b => by
            simp only [Q772.ldVal, Mem.readSized, Bool.false_eq_true, if_false]
            rw [rd_wS_tA hGb _ _ (by simp [MemWidth.bytes]; omega) (by omega) (by omega),
              rd_wS_tA hGb _ _ (by simp [MemWidth.bytes]; omega) (by omega) (by omega),
              rd_wS_tA hGb _ _ (by simp [MemWidth.bytes]; omega) (by omega) (by omega), hidx8]
            apply BitVec.eq_of_toNat_eq; simp; omega) (fun T hT' => ?_)
        have em : ∀ b, (((tM2 G Z idx off (tM1 G Z idx off (m b))).writeSized .B8
            (tA G Z idx (16 * off + 4 + n)) 0#64).writeSized .B8 (tA G Z idx (Z - 5)) 0#64).writeSized
              .W32 (tA G Z idx (Z - 4)) (BitVec.ofNat 64 (tRem Z n off)) =
            tM3 G Z idx n off (tM2 G Z idx off (tM1 G Z idx off (m b))) := fun b => by
          unfold tM3; rw [if_neg h0, if_neg h4]
        have hT2 := fun b => ((hT' b).weak).cast
          (show (0x100c68c#64 : BitVec 64) + 4#64 = 0x100c690#64 from rfl) rfl (em b) (fun _ => rfl)
        refine K90 T (fun b => ⟨_, hT2 b, ?_, ?_, ?_,
          fun c hc => by rw [← em b]; exact wrw5 b c hc, fun j hj => ?_⟩)
        · simp [w0 b]
        · simp
        · simp [ibHdrTag5, h0, h4]
        · simp (disch := (simp; omega)) only [upd_ne']; exact wk b j hj
  -- the offset prefix, at `0x100c62c`
  have K2c : ∀ T : Bool → State, (∀ b, ∃ w : BitVec 5 → BitVec 64,
      SV (E b) (T b) 0x100c62c#64 SP (m b) w none (O b) ∧
      w 0#5 = tA G Z idx 4 ∧ w 1#5 = BitVec.ofNat 64 idx ∧ w 2#5 = BitVec.ofNat 64 off ∧
      w 4#5 = G + 16#64 ∧ w 5#5 = BitVec.ofNat 64 n ∧ w 6#5 = 0#64 ∧ w 8#5 = tA G Z idx Z ∧
      ∀ j : BitVec 5, 12 ≤ j.toNat ∨ j.toNat = 7 → w j = v b j) → TR k s T Q := by
    intro T hT0
    obtain ⟨w, hw⟩ := exW hT0
    have hT := fun b => (hw b).1
    have w0 := fun b => (hw b).2.1
    have w1 := fun b => (hw b).2.2.1
    have w2 := fun b => (hw b).2.2.2.1
    have w4 := fun b => (hw b).2.2.2.2.1
    have w5 := fun b => (hw b).2.2.2.2.2.1
    have w6 := fun b => (hw b).2.2.2.2.2.2.1
    have w8 := fun b => (hw b).2.2.2.2.2.2.2.1
    have wk := fun b => (hw b).2.2.2.2.2.2.2.2
    by_cases hz0 : off = 0
    · refine stJ hT hlt 0xb62c (.cbz .W32 false (.gpr 2#5) 0x24#64) 0x100c650#64 rfl
        (fun b => by simp [(hT b).regs, (hT b).pc, w2 b, hz0]) (fun T hT' => ?_)
      have em : ∀ b, m b = tM1 G Z idx off (m b) := fun b => by unfold tM1; rw [if_pos hz0]
      have hT2 := fun b => ((hT' b).weak).cast rfl rfl (em b) (fun _ => rfl)
      refine K50 T (fun b => ⟨_, hT2 b, ?_, w1 b, w4 b, w5 b, w6 b, w8 b,
        fun c hc => by rw [← em b]; exact hrw b c hc, wk b⟩)
      rw [w0 b, hz0]
    · refine stJ hT hlt 0xb62c (.cbz .W32 false (.gpr 2#5) 0x24#64) 0x100c630#64 rfl
        (fun b => by
          simp [(hT b).regs, (hT b).pc, w2 b]
          intro e; have := congrArg BitVec.toNat e; simp at this; omega) (fun T hT => ?_)
      refine stR hT hlt 0xb630 (.bitfield .W32 .UBFM (.gpr 3#5) (.gpr 2#5) 28 27) 0x100c634#64 3
        (fun _ => BitVec.ofNat 64 (16 * off)) rfl
        (fun b => by
          simp (config := {decide := true}) [(hT b).regs, (hT b).pc, w2 b]; congr 1
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
          omega) (fun T hT => ?_)
      refine stR hT hlt 0xb634 (.moveWide .W32 .MOVN (.gpr 4#5) 0x001f#16 0) 0x100c638#64 4
        (fun _ => 0xffffffe0#64) rfl (fun b => by simp [(hT b).pc]; done) (fun T hT => ?_)
      have hoZ : 16 * off + 4 ≤ Z := by omega
      refine sSt hT hlt 0xb638 .B8 (.gpr 4#5) (.UnscaledOffset (.gpr 0#5) 0xfffffffffffffffd#64)
        (tA G Z idx 1) (fun _ => 0xffffffe0#64) rfl
        (fun b => by
          simp [(hT b).regs, w0 b]
          rw [tA_m G Z idx _ 3 (by omega) 0xfffffffffffffffd#64 (by decide)])
        (fun b => rwN_tA (hrw b) (by simp [MemWidth.bytes]; omega))
        (fun b => by simp [(hT b).regs])
        (fun b => code_wS _ _ _ (hT b).code (rwN_tA (hrw b) (by simp [MemWidth.bytes]; omega)))
        (fun T hT => ?_)
      have r1 := fun b => rr_wS (S := Z) (G := G) (idx := idx) .B8 (tA G Z idx 1) 0xffffffe0#64 (hrw b)
      refine sSt hT hlt 0xb63c .H16 (.gpr 2#5) (.UnscaledOffset (.gpr 0#5) 0xfffffffffffffffe#64)
        (tA G Z idx 2) (fun _ => BitVec.ofNat 64 off) rfl
        (fun b => by
          simp [(hT b).regs, w0 b]
          rw [tA_m G Z idx _ 2 (by omega) 0xfffffffffffffffe#64 (by decide)])
        (fun b => rwN_tA (r1 b) (by simp [MemWidth.bytes]; omega))
        (fun b => by simp [(hT b).regs, w2 b])
        (fun b => code_wS _ _ _ (hT b).code (rwN_tA (r1 b) (by simp [MemWidth.bytes]; omega)))
        (fun T hT => ?_)
      have r2 := fun b => rr_wS (S := Z) (G := G) (idx := idx) .H16 (tA G Z idx 2) (BitVec.ofNat 64 off) (r1 b)
      refine stR hT hlt 0xb640 (.addSubExt .W64 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 3#5) .SXTW 0)
        0x100c644#64 0 (fun _ => tA G Z idx (4 + 16 * off)) rfl
        (fun b => by
          simp [(hT b).regs, (hT b).pc, w0 b, awc_add]
          rw [Q812C.se32 _ (by omega), tA_add]) (fun T hT => ?_)
      refine sSt hT hlt 0xb644 .B8 .xzr (.UnscaledOffset (.gpr 0#5) 0xfffffffffffffffc#64)
        (tA G Z idx (16 * off)) (fun _ => 0#64) rfl
        (fun b => by
          simp [(hT b).regs]
          rw [tA_m G Z idx _ 4 (by omega) 0xfffffffffffffffc#64 (by decide)]; congr 1; omega)
        (fun b => rwN_tA (r2 b) (by simp [MemWidth.bytes]; omega))
        (fun b => by simp [(hT b).regs])
        (fun b => code_wS _ _ _ (hT b).code (rwN_tA (r2 b) (by simp [MemWidth.bytes]; omega)))
        (fun T hT => ?_)
      have em : ∀ b, (((m b).writeSized .B8 (tA G Z idx 1) 0xffffffe0#64).writeSized .H16
          (tA G Z idx 2) (BitVec.ofNat 64 off)).writeSized .B8 (tA G Z idx (16 * off)) 0#64 =
          tM1 G Z idx off (m b) := fun b => by unfold tM1; rw [if_neg hz0]
      have hGw : ∀ b, U64At (tM1 G Z idx off (m b)) (MT + 0x10#64) G := fun b => by
        rw [← em b]
        have dj : ∀ c, c < Z → ∀ sz : MemWidth, c + sz.bytes ≤ Z → ∀ x : BitVec 64, ∀ (M : Memory),
            U64At M (MT + 0x10#64) G → U64At (M.writeSized sz (tA G Z idx c) x) (MT + 0x10#64) G :=
          fun c hc sz hsz x M hM => bytesAt_wS sz _ x hM (fun i hi j hj => by
            rw [tA_add]; simp [leBytes64, leBytes32, leBytes16] at hi
            exact hMT _ (by omega) i hi)
        exact dj _ (by omega) .B8 (by simp [MemWidth.bytes]; omega) _ _
          (dj _ (by omega) .H16 (by simp [MemWidth.bytes]; omega) _ _
            (dj _ (by omega) .B8 (by simp [MemWidth.bytes]; omega) _ _ (hG b)))
      refine sLd hT hlt 0xb648 .W64 .X64 4 (.Offset (.gpr 7#5) 0x10#64) (MT + 0x10#64)
        (fun _ => G) rfl (fun b => by simp [(hT b).regs, wk b 7#5 (by decide), h7 b])
        (fun b => by rw [em b]; exact (Q812C.u64_read (hGw b)).2)
        (fun b => by rw [em b]; simp [(Q812C.u64_read (hGw b)).1]) (fun T hT => ?_)
      refine stR hT hlt 0xb64c (.addSubImm .W64 .ADD (.gpr 4#5) (.gpr 4#5) 0x010#12 false)
        0x100c650#64 4 (fun _ => G + 16#64) rfl
        (fun b => by simp [(hT b).regs, (hT b).pc, awc_add]) (fun T hT' => ?_)
      have hT2 := fun b => ((hT' b).weak).cast rfl rfl (em b) (fun _ => rfl)
      have r3 : ∀ b c, c < Z → IsRw (tM1 G Z idx off (m b)) (tA G Z idx c) := fun b c hc => by
        rw [← em b]; exact rw_wS _ _ _ (r2 b c hc)
      refine K50 T (fun b => ⟨_, hT2 b, by simp, by simp [w1 b], by simp, ?_, ?_, ?_, r3 b,
        fun j hj => ?_⟩)
      · simp [w5 b]
      · simp [w6 b]
      · simp [w8 b]
      · simp (disch := (simp; omega)) only [upd_ne']; exact wk b j hj
  have hrd : ∀ b c, c < Z → (m b).canRead (tA G Z idx c) 1 = true := fun b c hc =>
    Q772.canRead_rw (fun i hi => by
      rw [show i = 0 by omega, show tA G Z idx c + BitVec.ofNat 64 0 = tA G Z idx c by simp]
      exact hrw b c hc)
  -- the offset, at `0x100c5f0`
  have Kf0 : ∀ T : Bool → State, (∀ b, ∃ w : BitVec 5 → BitVec 64,
      SV (E b) (T b) 0x100c5f0#64 SP (m b) w none (O b) ∧
      w 0#5 = tA G Z idx 4 ∧ w 1#5 = BitVec.ofNat 64 idx ∧ w 2#5 = BitVec.ofNat 64 (tOff0 B3 H16 C) ∧
      w 3#5 = BitVec.ofNat 64 (Z - n - 4) ∧ w 4#5 = G + 16#64 ∧ w 5#5 = BitVec.ofNat 64 n ∧
      w 8#5 = tA G Z idx Z ∧ w 9#5 = BitVec.ofNat 64 ((Z - n - 4) / 16) ∧
      ∀ j : BitVec 5, 12 ≤ j.toNat ∨ j.toNat = 7 → w j = v b j) → TR k s T Q := by
    intro T hT0
    obtain ⟨w, hw⟩ := exW hT0
    have hT := fun b => (hw b).1
    have w0 := fun b => (hw b).2.1
    have w1 := fun b => (hw b).2.2.1
    have w2 := fun b => (hw b).2.2.2.1
    have w3 := fun b => (hw b).2.2.2.2.1
    have w4 := fun b => (hw b).2.2.2.2.2.1
    have w5 := fun b => (hw b).2.2.2.2.2.2.1
    have w8 := fun b => (hw b).2.2.2.2.2.2.2.1
    have w9 := fun b => (hw b).2.2.2.2.2.2.2.2.1
    have wk := fun b => (hw b).2.2.2.2.2.2.2.2.2
    have ho0 := tOff0_lt B3 H16 C
    refine sLd hT hlt 0xb5f0 .W32 .B8 6 (.UnscaledOffset (.gpr 0#5) 0xfffffffffffffffc#64)
      (tA G Z idx 0) (fun _ => 0#64) rfl
      (fun b => by simp [(hT b).regs, w0 b, tA_m G Z idx 4 4 (by omega) 0xfffffffffffffffc#64 (by decide)])
      (fun b => hrd b 0 (by omega)) (fun b => by simp [hz b]) (fun T hT => ?_)
    refine stJ hT hlt 0xb5f4 (.cbz .W32 true (.gpr 6#5) 0xfffffffffffffd58#64) 0x100c5f8#64 rfl
      (fun b => by simp [(hT b).regs, (hT b).pc]) (fun T hT => ?_)
    refine stF hT hlt 0xb5f8 (.addSubExt .W64 .SUBS .xzr (.gpr 9#5) (.gpr 2#5) .SXTW 0) 0x100c5fc#64
      (fun _ => Q812C.fsub64 (BitVec.ofNat 64 ((Z - n - 4) / 16)) (BitVec.ofNat 64 (tOff0 B3 H16 C)))
      rfl
      (fun b => by
        simp [(hT b).regs, (hT b).pc, w2 b, w9 b, Q812C.fsub64]
        rw [Q812C.se32 _ (by omega)]) (fun T hT => ?_)
    have hcs := Q812C.c_cs64 (BitVec.ofNat 64 ((Z - n - 4) / 16)) (BitVec.ofNat 64 (tOff0 B3 H16 C))
    have hsl64 : (Z - n - 4) / 16 < 2 ^ 64 := by omega
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsl64,
      Nat.mod_eq_of_lt (show tOff0 B3 H16 C < 2 ^ 64 by omega)] at hcs
    have hof : tOff (tOff0 B3 H16 C) ((Z - n - 4) / 16) = off := hoff
    by_cases hle : tOff0 B3 H16 C ≤ (Z - n - 4) / 16
    · refine sBc hT hlt 0xb5fc .CS 0x30#64 0x100c62c#64 rfl
        (by rw [hcs, decide_eq_true hle]; rfl) (fun T hT' => ?_)
      have e : tOff0 B3 H16 C = off := by rw [← hof]; unfold tOff; rw [if_pos hle]
      refine K2c T (fun b => ⟨_, (hT' b).weak, by simp [w0 b], by simp [w1 b], by simp [w2 b, e],
        by simp [w4 b], by simp [w5 b], by simp, by simp [w8 b],
        fun j hj => by simp (disch := (simp; omega)) only [upd_ne']; exact wk b j hj⟩)
    · refine sBc hT hlt 0xb5fc .CS 0x30#64 0x100c600#64 rfl
        (by rw [hcs, decide_eq_false hle]; rfl) (fun T hT => ?_)
      have hsl8 : (Z - n - 4) / 16 < 255 := by omega
      have hsm := tSm_le ((Z - n - 4) / 16) (by omega)
      refine stR hT hlt 0xb600 (.logicalShift .W64 .ORR (.gpr 3#5) (.gpr 9#5) (.gpr 3#5) .LSR 5)
        0x100c604#64 3 (fun _ => BitVec.ofNat 64 ((Z - n - 4) / 16 ||| (Z - n - 4) / 16 / 2)) rfl
        (fun b => by
          simp (config := {decide := true}) [(hT b).regs, (hT b).pc, w3 b, w9 b]
          rw [shr_ofNat _ _ (by omega), show (Z - n - 4) / 2 ^ 5 = (Z - n - 4) / 16 / 2 by omega])
        (fun T hT => ?_)
      refine stR hT hlt 0xb604 (.logicalShift .W32 .ORN (.gpr 10#5) .xzr (.gpr 9#5) .LSL 0)
        0x100c608#64 10 (fun _ => BitVec.setWidth 64 (~~~(BitVec.ofNat 32 ((Z - n - 4) / 16)))) rfl
        (fun b => by
          simp (config := {decide := true}) [(hT b).regs, (hT b).pc, w9 b]
          done) (fun T hT => ?_)
      generalize hA1 : (Z - n - 4) / 16 ||| (Z - n - 4) / 16 / 2 = A1 at hT
      have hA1l : A1 < 2 ^ 64 := by rw [← hA1]; exact Nat.or_lt_two_pow (by omega) (by omega)
      refine stR hT hlt 0xb608 (.logicalShift .W64 .ORR (.gpr 3#5) (.gpr 3#5) (.gpr 3#5) .LSR 2)
        0x100c60c#64 3 (fun _ => BitVec.ofNat 64 (A1 ||| A1 / 4)) rfl
        (fun b => by
          simp (config := {decide := true}) [(hT b).regs, (hT b).pc]
          rw [shr_ofNat _ _ hA1l]; done) (fun T hT => ?_)
      generalize hA2 : A1 ||| A1 / 4 = A2 at hT
      have hA2l : A2 < 2 ^ 64 := by rw [← hA2]; exact Nat.or_lt_two_pow hA1l (by omega)
      have hsmv : tSm ((Z - n - 4) / 16) = A2 ||| A2 / 16 := by
        rw [← hA2, ← hA1]; rfl
      refine stR hT hlt 0xb60c (.logicalShift .W64 .ORR (.gpr 3#5) (.gpr 3#5) (.gpr 3#5) .LSR 4)
        0x100c610#64 3 (fun _ => BitVec.ofNat 64 (tSm ((Z - n - 4) / 16))) rfl
        (fun b => by
          simp (config := {decide := true}) [(hT b).regs, (hT b).pc]
          rw [shr_ofNat _ _ hA2l, hsmv, or_ofNat _ _ hA2l (by omega)]) (fun T hT => ?_)
      generalize hsm' : tSm ((Z - n - 4) / 16) = SM at hT hsm
      generalize ha : tOff0 B3 H16 C &&& SM = a
      have hal : a ≤ SM := by rw [← ha]; exact Nat.and_le_right
      refine stR hT hlt 0xb610 (.logicalShift .W32 .AND (.gpr 11#5) (.gpr 2#5) (.gpr 3#5) .LSL 0)
        0x100c614#64 11 (fun _ => BitVec.ofNat 64 a) rfl
        (fun b => by
          simp (config := {decide := true}) [(hT b).regs, (hT b).pc, w2 b]
          congr 1; apply BitVec.eq_of_toNat_eq; rw [← ha]
          simp [BitVec.toNat_and]
          rw [Nat.mod_eq_of_lt (show tOff0 B3 H16 C < 2 ^ 32 by omega),
            Nat.mod_eq_of_lt (show SM < 2 ^ 32 by omega)]
          done) (fun T hT => ?_)
      refine stR hT hlt 0xb614 (.logicalShift .W32 .AND (.gpr 2#5) (.gpr 2#5) (.gpr 3#5) .LSL 0)
        0x100c618#64 2 (fun _ => BitVec.ofNat 64 a) rfl
        (fun b => by
          simp (config := {decide := true}) [(hT b).regs, (hT b).pc, w2 b]
          congr 1; apply BitVec.eq_of_toNat_eq; rw [← ha]
          simp [BitVec.toNat_and]
          rw [Nat.mod_eq_of_lt (show tOff0 B3 H16 C < 2 ^ 32 by omega),
            Nat.mod_eq_of_lt (show SM < 2 ^ 32 by omega)]) (fun T hT => ?_)
      refine stF hT hlt 0xb618 (.addSubShift .W64 .SUBS .xzr (.gpr 9#5) (.gpr 2#5) .LSL 0) 0x100c61c#64
        (fun _ => Q812C.fsub64 (BitVec.ofNat 64 ((Z - n - 4) / 16)) (BitVec.ofNat 64 a)) rfl
        (fun b => by simp [(hT b).regs, (hT b).pc, w9 b, Q812C.fsub64]) (fun T hT => ?_)
      refine stR hT hlt 0xb61c (.addSubShift .W32 .ADD (.gpr 2#5) (.gpr 11#5) (.gpr 10#5) .LSL 0)
        0x100c620#64 2 (fun _ => BitVec.ofNat 64 ((a + (2 ^ 32 - 1 - (Z - n - 4) / 16)) % 2 ^ 32)) rfl
        (fun b => by
          simp [(hT b).regs, (hT b).pc, Q812C.awc32_add]
          congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_not]
          rw [Nat.mod_eq_of_lt (show (Z - n - 4) / 16 < 4294967296 by omega)]) (fun T hT => ?_)
      have hcc := Q812C.c_cc64 (BitVec.ofNat 64 ((Z - n - 4) / 16)) (BitVec.ofNat 64 a)
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsl64,
        Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega)] at hcc
      have hoffv : off = if (Z - n - 4) / 16 < a then a - (Z - n - 4) / 16 - 1 else a := by
        rw [← hof]; unfold tOff; rw [if_neg hle, hsm', ha]
      refine stR hT hlt 0xb620 (.condSelect .W32 .CSEL (.gpr 2#5) (.gpr 2#5) (.gpr 11#5) .CC)
        0x100c624#64 2 (fun _ => BitVec.ofNat 64 off) rfl
        (fun b => by
          simp [(hT b).regs, (hT b).pc, (hT b).fl _ rfl, Q812C.fsub64_c]
          rw [Nat.mod_eq_of_lt hsl64, Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega), hoffv]
          congr 1
          by_cases hc : (Z - n - 4) / 16 < a
          · rw [if_pos hc, if_pos hc]; apply BitVec.eq_of_toNat_eq; simp; omega
          · rw [if_neg hc, if_neg hc]; apply BitVec.eq_of_toNat_eq; simp; omega)
        (fun T hT => ?_)
      have hoffle : off ≤ (Z - n - 4) / 16 := by rw [← hof]; exact (tOff_le _ _ ho0).1
      refine stF hT hlt 0xb624 (.addSubExt .W64 .SUBS .xzr (.gpr 9#5) (.gpr 2#5) .SXTW 0) 0x100c628#64
        (fun _ => Q812C.fsub64 (BitVec.ofNat 64 ((Z - n - 4) / 16)) (BitVec.ofNat 64 off))
        rfl
        (fun b => by
          simp [(hT b).regs, (hT b).pc, w9 b, Q812C.fsub64]
          rw [Q812C.se32 _ (by omega)]) (fun T hT => ?_)
      have hcc2 := Q812C.c_cc64 (BitVec.ofNat 64 ((Z - n - 4) / 16)) (BitVec.ofNat 64 off)
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsl64,
        Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega)] at hcc2
      refine sBc hT hlt 0xb628 .CC 0xfffffffffffffd24#64 0x100c62c#64 rfl
        (by rw [hcc2, decide_eq_false (by omega)]; rfl) (fun T hT' => ?_)
      refine K2c T (fun b => ⟨_, (hT' b).weak, by simp [w0 b], by simp [w1 b], by simp,
        by simp [w4 b], by simp [w5 b], by simp, by simp [w8 b],
        fun j hj => by simp (disch := (simp; omega)) only [upd_ne']; exact wk b j hj⟩)
  -- `0x100c5b4`–`0x100c5ec`
  refine sLd hS hlt 0xb5b4 .W64 .X64 4 (.Offset (.gpr 7#5) 0x10#64) (MT + 0x10#64)
    (fun _ => G) rfl (fun b => by simp [(hS b).regs, h7 b])
    (fun b => (Q812C.u64_read (hG b)).2) (fun b => by simp [(Q812C.u64_read (hG b)).1])
    (fun T hT => ?_)
  refine stR hT hlt 0xb5b8 (.bitfield .W64 .SBFM (.gpr 0#5) (.gpr 1#5) 0 31) 0x100c5bc#64 0
    (fun _ => BitVec.ofNat 64 idx) rfl
    (fun b => by
      rw [x_sxtwN _ _ _ idx (by omega) (by rw [(hT b).regs]; simp [h1 b]) rfl rfl, (hT b).pc]; rfl)
    (fun T hT => ?_)
  refine stR hT hlt 0xb5bc (.addSubShift .W64 .SUB (.gpr 3#5) (.gpr 6#5) (.gpr 3#5) .LSL 0)
    0x100c5c0#64 3 (fun _ => BitVec.ofNat 64 Z - BitVec.ofNat 64 n) rfl
    (fun b => by simp [(hT b).regs, (hT b).pc, h6 b, h3 b, Q812C.awc_sub]) (fun T hT => ?_)
  refine stR hT hlt 0xb5c0 (.addSubImm .W64 .SUB (.gpr 8#5) (.gpr 6#5) 0x004#12 false)
    0x100c5c4#64 8 (fun _ => BitVec.ofNat 64 Z - 4#64) rfl
    (fun b => by simp [(hT b).regs, (hT b).pc, h6 b, awc_t, sub4_eq]) (fun T hT => ?_)
  refine stR hT hlt 0xb5c4 (.addSubImm .W64 .ADD (.gpr 4#5) (.gpr 4#5) 0x010#12 false)
    0x100c5c8#64 4 (fun _ => G + 16#64) rfl
    (fun b => by simp [(hT b).regs, (hT b).pc, awc_add]) (fun T hT => ?_)
  refine stR hT hlt 0xb5c8 (.addSubImm .W64 .SUB (.gpr 3#5) (.gpr 3#5) 0x004#12 false)
    0x100c5cc#64 3 (fun _ => BitVec.ofNat 64 (Z - n - 4)) rfl
    (fun b => by
      simp [(hT b).regs, (hT b).pc, awc_t, sub4_eq]
      rw [ofNat_sub2 _ _ (by omega) (by omega), show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl,
        ofNat_sub2 _ _ (by omega) (by omega), Nat.sub_sub]) (fun T hT => ?_)
  refine stR hT hlt 0xb5cc (.logicalImm .W32 .AND (.gpr 2#5) (.gpr 2#5) 0x000000ff000000ff#64)
    0x100c5d0#64 2 (fun _ => BitVec.ofNat 64 (C.toNat % 256)) rfl
    (fun b => by
      simp [(hT b).regs, (hT b).pc, h2 b]; congr 1; apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_and]
      rw [show (255 : Nat) = 2^8 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]; omega) (fun T hT => ?_)
  refine stR hT hlt 0xb5d0 (.bitfield .W64 .UBFM (.gpr 9#5) (.gpr 3#5) 4 63) 0x100c5d4#64 9
    (fun _ => BitVec.ofNat 64 ((Z - n - 4) / 16)) rfl
    (fun b => by
      simp (config := {decide := true}) [(hT b).regs, (hT b).pc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]) (fun T hT => ?_)
  refine stR hT hlt 0xb5d4 (.dataProc3 .W64 .MADD (.gpr 0#5) (.gpr 0#5) (.gpr 6#5) (.gpr 4#5))
    0x100c5d8#64 0 (fun _ => tA G Z idx 4) rfl
    (fun b => by
      simp [(hT b).regs, (hT b).pc, h6 b]; rw [← tA_slot, BitVec.add_comm, BitVec.mul_comm])
    (fun T hT => ?_)
  refine stR hT hlt 0xb5d8 (.addSubShift .W64 .ADD (.gpr 8#5) (.gpr 0#5) (.gpr 8#5) .LSL 0)
    0x100c5dc#64 8 (fun _ => tA G Z idx Z) rfl
    (fun b => by simp [(hT b).regs, (hT b).pc, awc_add, tA_end _ _ _ (show 4 ≤ Z by omega)])
    (fun T hT => ?_)
  refine sLd hT hlt 0xb5dc .W32 .B8 6 (.UnscaledOffset (.gpr 0#5) 0xfffffffffffffffd#64)
    (tA G Z idx 1) (fun _ => BitVec.setWidth 64 B3) rfl
    (fun b => by simp [(hT b).regs, tA_m G Z idx 4 3 (by omega) 0xfffffffffffffffd#64 (by decide)])
    (fun b => hrd b 1 (by omega)) (fun b => by simp [hb3 b]) (fun T hT => ?_)
  by_cases hB : B3 = 0#8
  · refine stJ hT hlt 0xb5e0 (.cbz .W32 false (.gpr 6#5) 0x10#64) 0x100c5f0#64 rfl
      (fun b => by simp [(hT b).regs, (hT b).pc, hB]) (fun T hT' => ?_)
    refine Kf0 T (fun b => ⟨_, (hT' b).weak, by simp, by simp [h1 b], ?_, by simp, by simp, by simp [h5 b],
      by simp, by simp, fun j hj => by simp (disch := (simp; omega)) only [upd_ne']⟩)
    simp [tOff0, hB]
  · refine stJ hT hlt 0xb5e0 (.cbz .W32 false (.gpr 6#5) 0x10#64) 0x100c5e4#64 rfl
      (fun b => by
        simp [(hT b).regs, (hT b).pc]
        intro e; apply hB; apply BitVec.eq_of_toNat_eq; have := congrArg BitVec.toNat e
        simp at this; have := B3.isLt; simp; omega) (fun T hT => ?_)
    have hH := hh hB
    refine sLd hT hlt 0xb5e4 .W32 .H16 2 (.UnscaledOffset (.gpr 0#5) 0xfffffffffffffffe#64)
      (tA G Z idx 2) (fun _ => BitVec.setWidth 64 H16) rfl
      (fun b => by simp [(hT b).regs, tA_m G Z idx 4 2 (by omega) 0xfffffffffffffffe#64 (by decide)])
      (fun b => Q772.canRead_rw (rwN_tA (hrw b) (by simp [MemWidth.bytes]; omega)))
      (fun b => by simp [hH b]) (fun T hT => ?_)
    refine stR hT hlt 0xb5e8 (.addSubImm .W32 .ADD (.gpr 2#5) (.gpr 2#5) 0x001#12 false)
      0x100c5ec#64 2 (fun _ => BitVec.ofNat 64 (H16.toNat + 1)) rfl
      (fun b => by
        simp [(hT b).regs, (hT b).pc, Q812C.awc32_add]; congr 1
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega) (fun T hT => ?_)
    refine stR hT hlt 0xb5ec (.logicalImm .W32 .AND (.gpr 2#5) (.gpr 2#5) 0x000000ff000000ff#64)
      0x100c5f0#64 2 (fun _ => BitVec.ofNat 64 (tOff0 B3 H16 C)) rfl
      (fun b => by
        simp [(hT b).regs, (hT b).pc, tOff0, hB]; congr 1; apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_and]
        rw [show (255 : Nat) = 2^8 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]; omega)
      (fun T hT' => ?_)
    refine Kf0 T (fun b => ⟨_, (hT' b).weak, by simp, by simp [h1 b], by simp, by simp, by simp,
      by simp [h5 b], by simp, by simp,
      fun j hj => by simp (disch := (simp; omega)) only [upd_ne']⟩)

end

end Q812AS
end

theorem solution : type_of% @Q812AS.nestEnframe_q851l_oai := @Q812AS.nestEnframe_q851l_oai
