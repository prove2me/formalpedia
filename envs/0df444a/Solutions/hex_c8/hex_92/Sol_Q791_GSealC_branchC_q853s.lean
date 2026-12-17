-- Prove2me | solution 1 for Q791.GSealC.branchC_q853s
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T17:55:28.802489+00:00
-- url     : https://prove2.me/submissions/c6568301-08f1-46ba-a33c-58614d037e73

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_24.hex_9d.Def_ChachaPolyCt_Calls
import Definitions.hex_5d.hex_be.Def_ChachaPolyCt_ErrQ
import Definitions.hex_f9.hex_17.Def_ChachaPolyCt_Glue
import Definitions.hex_b8.hex_ab.Def_ChachaPolyCt_Heap
import Definitions.hex_11.hex_1a.Def_ChachaPolyCt_Heap_v2
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_f6.hex_ed.Def_Q853S000
import Theorems.hex_c2.hex_a1.Thm_Arm64Ct_fetch_of_codeAt
import Theorems.hex_f5.hex_4d.Thm_Arm64Ct_rwN_wrote
import Theorems.hex_3b.hex_69.Thm_Arm64Ct_wrote_refl
import Theorems.hex_65.hex_65.Thm_ChachaPolyCt_Inst_codeAt_wrote_offImage
import Theorems.hex_f6.hex_76.Thm_Q789_stepLdp_q853s

section
-- module Solutions.Q853S.Q789.Fw.Common
/-!
# q771: determinism, runs, instruction fetch (copied from q770)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q789

/-! ## Instruction fetch from `ImageLoaded` -/

theorem fetch (prog : Program) {m : Memory} (hc : Code m) (a : BitVec 64) (o : Nat)
    (ha : a = BitVec.ofNat 64 (0x1001000 + o)) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) :
    prog.fetchMem m a = decode (word o) :=
  Arm64Ct.fetch_of_codeAt prog hc a o (by rw [ha, BitVec.ofNat_add]) ho h4 (by decide) (by decide)

end Q789
end

section
-- module Solutions.Q853S.Q789.Fw.Mem
/-!
# q771: reads over writes, and what writes keep
-/

open Arm64 ChachaPolyCt

namespace Q789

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

theorem canWrite_rw {m : Memory} {a : BitVec 64} {n : Nat} (h : RwN m a n) :
    m.canWrite a n = true := by
  unfold Mem.canWrite
  exact allPerm_rw m _ (by decide) n a h



end Q789

/-! ## The environment (`EnvOk`) along a frame -/
end

section
-- module Solutions.Q853S.Q789.Fw.Exec
/-!
# q771: lockstep symbolic execution of two runs

`Reach k s₀ S Q`: the two states `S false`, `S true` run, with the same effect trace `tr` (free of
`.varTime`), to states satisfying `Q`, passing through no stop state of the calls entered at `s₀`.
Both relational and functional clauses of a `CtRun` follow (`ctTraceEquiv_of_clean`).
-/

open Arm64 ChachaPolyCt

namespace Q789

theorem ctTraceEquiv_of_clean {tr : List Effect} (h : Clean tr) : ctTraceEquiv tr tr := by
  refine ⟨tr, ?_, ?_⟩ <;>
  · unfold ctTrace?
    induction tr with
    | nil => rfl
    | cons a l ih =>
      rw [List.mapM_cons, h a (by simp), ih (fun e he => h e (by simp [he]))]
      rfl

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

theorem ctTraceEquiv_prefix {a b c : List Effect} (hc : Clean c) (h : ctTraceEquiv a b) :
    ctTraceEquiv (c ++ a) (c ++ b) := by
  obtain ⟨t, ht, -⟩ := ctTraceEquiv_of_clean hc
  obtain ⟨u, ha, hb⟩ := h
  have app : ∀ x y t u, ctTrace? x = some t → ctTrace? y = some u →
      ctTrace? (x ++ y) = some (t ++ u) := by
    intro x y t u h1 h2
    unfold ctTrace? at *
    rw [List.mapM_append, h1, h2]; rfl
  exact ⟨t ++ u, app _ _ _ _ ht ha, app _ _ _ _ ht hb⟩

/-- One instruction, the same in both runs, with the same effects. -/
theorem step (pcv : BitVec 64) (o : Nat) (i : Instr) (eff : List Effect) (f : Bool → State → State)
    (hdec : decode (word o) = some i) (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hi : i ≠ .system false 0#16)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hx : ∀ b, execInstPure i (S b) = f b (S b))
    (he : ∀ b, instEffects (S b) (f b (S b)) i = eff) (hc : Clean eff)
    (h : Reach k s₀ (fun b => f b (S b)) Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide)
    (hspf : ∀ b, (S b).sp.toNat ≤ (s₀ b).sp.toNat → (f b (S b)).sp.toNat ≤ (s₀ b).sp.toNat :=
      by intro b h; exact h) : Reach k s₀ S Q := by
  intro hsb
  obtain ⟨tr, S', hr, hcs, hcl, hq⟩ := h (fun b => hspf b (hsb b))
  have hf : ∀ b, (kernelProgram k).fetchMem (S b).mem (S b).pc = some i := by
    intro b
    rw [hpc b, fetch _ (hg b).1 pcv o ha ho h4, hdec]
  have hcl' : Clean (.pc pcv :: eff) := by
    intro e he'
    rw [List.mem_cons] at he'
    rcases he' with rfl | h
    · rfl
    · exact hc e h
  refine ⟨fun b => (.pc pcv :: eff) ++ tr b, S', fun b => ?_, hcs,
    ctTraceEquiv_prefix hcl' hcl, hq⟩
  · have hstep : Step (kernelProgram k) (S b) (f b (S b)) := by
      rw [← hx b]; exact Step.exec (hg b).2.1 (hf b) hi
    have e : stepEffects (kernelProgram k) (S b) (f b (S b)) = .pc pcv :: eff := by
      unfold stepEffects
      rw [hf b]
      simp only [he b, hpc b]
    rw [← e]
    refine .step ?_ hstep (hr b)
    rintro ((⟨-, h1, -⟩ | ⟨c, h1⟩ | ⟨c, h1⟩) | h1 | h1)
    · rw [hpc b] at h1; exact hra b h1
    · rw [(hg b).2.1] at h1; cases h1
    · rw [(hg b).2.1] at h1; cases h1
    · exact absurd (hsb b) (by omega)
    · rw [hpc b] at h1; exact hm h1

theorem clean_nil : Clean [] := fun _ h => (List.not_mem_nil h).elim

theorem clean_read (a : BitVec 64) (n : Nat) : Clean [.memRead a n] := by
  intro e h; simp at h; subst h; rfl

theorem clean_write2 (a b : BitVec 64) (n m : Nat) : Clean [.memWrite a n, .memWrite b m] := by
  intro e h; simp at h; rcases h with rfl | rfl <;> rfl

/-! ## Register-only and control-flow instructions -/

/-- A DIT-covered instruction without effects of its own. -/
theorem stepA (pcv : BitVec 64) (o : Nat) (i : Instr) (f : Bool → State → State)
    (hdec : decode (word o) = some i) (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hi : i ≠ .system false 0#16)
    (hcov : isDitCovered i = true) (hbase : ∀ s s' : State, instEffectsBase s s' i = [])
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hx : ∀ b, execInstPure i (S b) = f b (S b))
    (h : Reach k s₀ (fun b => f b (S b)) Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide)
    (hspf : ∀ b, (S b).sp.toNat ≤ (s₀ b).sp.toNat → (f b (S b)).sp.toNat ≤ (s₀ b).sp.toNat :=
      by intro b h; exact h) : Reach k s₀ S Q := by
  refine step pcv o i [] f hdec ha ho h4 hi hg hpc hra hx (fun b => ?_) clean_nil h hm hspf
  unfold instEffects
  rw [(hg b).2.2, hcov]
  exact hbase _ _

/-! ## Loads and stores -/

theorem eff_ldr (s s' : State) (w : Width) (sz : MemWidth) (rt : Reg) (addr : AddrMode)
    (ea : BitVec 64) (hdit : s.dit = true) (hal : checkAddrSPAligned s addr = true)
    (hea : (evalAddrMode s addr).1 = ea) (hr : s.mem.canRead ea sz.bytes = true) :
    instEffects s s' (.ldr w sz false rt addr) = [.memRead ea sz.bytes] := by
  simp only [instEffects, hdit, isDitCovered, Bool.and_true, if_true, instEffectsBase, hal, hea,
    hr, Bool.not_true, Bool.false_eq_true, if_false]

/-- `stp` of two doublewords, without write-back. -/
theorem stepStp (pcv : BitVec 64) (o : Nat) (r1 r2 : Reg)
    (addr : AddrMode) (ea : BitVec 64) (v1 v2 : Bool → BitVec 64)
    (hdec : decode (word o) = some (.stp .W64 r1 r2 addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hal : ∀ b, checkAddrSPAligned (S b) addr = true)
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hw1 : ∀ b, RwN (S b).mem ea 8) (hw2 : ∀ b, RwN (S b).mem (ea + 8#64) 8)
    (hv1 : ∀ b, (S b).readReg64 r1 = v1 b) (hv2 : ∀ b, (S b).readReg64 r2 = v2 b)
    (h : Reach k s₀ (fun b => { S b with
      mem := ((S b).mem.write64 ea (v1 b)).write64 (ea + 8#64) (v2 b), pc := pcv + 4#64 }) Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) :
    Reach k s₀ S Q := by
  refine step pcv o _ [.memWrite ea 8, .memWrite (ea + 8#64) 8]
    (fun b s => { s with
      mem := (s.mem.write64 ea (v1 b)).write64 (ea + 8#64) (v2 b),
      pc := pcv + 4#64 })
    hdec ha ho h4 (by simp) hg hpc hra (fun b => ?_) (fun b => ?_) (clean_write2 _ _ _ _) h hm
  · simp only [execInstPure, execStp, hal b, hea b, MemWidth.bytes, canWrite_rw (hw1 b),
      canWrite_rw (hw2 b), Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self,
      Mem.writeSized, hv1 b, hv2 b, CpuState.setMem, CpuState.advancePC, hpc b]
  · simp only [instEffects, (hg b).2.2, isDitCovered, Bool.and_true, if_true, instEffectsBase,
      hal b, hea b, pairMemWidth, MemWidth.bytes, canWrite_rw (hw1 b), canWrite_rw (hw2 b),
      Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

end Q789
end

section
-- module Solutions.Q853S.Q789.SealErrBase
/-!
# q789 seal error path: memory and instruction lemmas

`Wrote` (ported from q771), readable loads, and the execution of the instructions of
`aead_chacha20_poly1305_sealv` / `chacha20_poly1305_sealv` on their error paths.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q789.SealErr

theorem rd_write (r : RegFile) (d i : BitVec 5) (v : BitVec 64) :
    (r.write d v).read i = if i = d then v else r.read i := rfl

theorem toNat_add_of (x : BitVec 64) (i : Nat) (h : x.toNat + i < 2 ^ 64) :
    (x + BitVec.ofNat 64 i).toNat = x.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega),
    Nat.mod_eq_of_lt h]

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
  Arm64Ct.wrote_refl A m

theorem Wrote.trans {A : BitVec 64 → Prop} {m1 m2 m3 : Memory} (h : Wrote A m1 m2)
    (g : Wrote A m2 m3) : Wrote A m1 m3 :=
  ⟨fun x => (g.perm x).trans (h.perm x), fun x => (g.vm x).trans (h.vm x),
    fun x hx => (g.rd x hx).trans (h.rd x hx)⟩

theorem Wrote.isRw {A : BitVec 64 → Prop} {m m' : Memory} (h : Wrote A m m') {x : BitVec 64}
    (hx : IsRw m x) : IsRw m' x := isRw_congr ⟨h.perm x, h.vm x⟩ hx

theorem Wrote.rwN {A : BitVec 64 → Prop} {m m' : Memory} (h : Wrote A m m') {x : BitVec 64}
    {n : Nat} (hx : RwN m x n) : RwN m' x n :=
  Arm64Ct.rwN_wrote h hx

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

theorem Wrote.w64 {A : BitVec 64 → Prop} {m : Memory} {a : BitVec 64} (v : BitVec 64)
    (ha : InSet A a 8) (h : RwN m a 8) : Wrote A m (m.write64 a v) := by
  unfold Mem.write64
  exact ((((((((Wrote.refl A m).next ha h (i := 0) (by omega) _).next ha h (i := 1) (by omega) _).next
    ha h (i := 2) (by omega) _).next ha h (i := 3) (by omega) _).next ha h (i := 4) (by omega) _).next
    ha h (i := 5) (by omega) _).next ha h (i := 6) (by omega) _).next ha h (i := 7) (by omega) _

/-- A further 8-byte write inside `A` at writable bytes. -/
theorem Wrote.then64 {A : BitVec 64 → Prop} {m m' : Memory} {a : BitVec 64} (v : BitVec 64)
    (w : Wrote A m m') (ha : InSet A a 8) (h : RwN m a 8) : Wrote A m (m'.write64 a v) :=
  w.trans (Wrote.w64 v ha (w.rwN h))

theorem code_wrote {A : BitVec 64 → Prop} {m m' : Memory} (hc : Code m) (w : Wrote A m m')
    (hA : ∀ x, A x → ¬ InImage x) : Code m' :=
  ChachaPolyCt.Inst.codeAt_wrote_offImage hc w hA

/-! ## Readable loads -/

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

/-! ## Instructions -/

theorem addWC_add (x y : BitVec 64) : (AddWithCarry64 x y false).1 = x + y := by
  show ((0#65 + (y.zeroExtend 65 + x.zeroExtend 65)).truncate 64) = x + y
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  have := y.isLt
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_ofNat]
  omega

theorem addWC_sub (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).1 = x - y := by
  show ((1#65 + ((~~~y).zeroExtend 65 + x.zeroExtend 65)).truncate 64) = x - y
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  have := y.isLt
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_not, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem addWC_c (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).2.c = decide (y.toNat ≤ x.toNat) := by
  show (1#65 + ((~~~y).zeroExtend 65 + x.zeroExtend 65)).msb = _
  rw [BitVec.msb_eq_decide]
  have := x.isLt
  have := y.isLt
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_not, BitVec.toNat_ofNat, decide_eq_decide]
  omega

theorem addWC_z (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).2.z = decide (x = y) := by
  show ((1#65 + ((~~~y).zeroExtend 65 + x.zeroExtend 65)).truncate 64 == 0#64) = _
  have e := addWC_sub x y
  change ((1#65 + ((~~~y).zeroExtend 65 + x.zeroExtend 65)).truncate 64) = x - y at e
  rw [e]
  by_cases h : x = y
  · subst h; rw [BitVec.sub_self]; simp only [beq_self_eq_true, decide_true]
  · have : x - y ≠ 0#64 := fun h' => h (by
      have hh := congrArg BitVec.toNat h'
      have := x.isLt
      have := y.isLt
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at hh
      apply BitVec.eq_of_toNat_eq
      omega)
    simp [this, h]

theorem exec_addi (s : State) (d n : BitVec 5) (imm : BitVec 12) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false) s
      = { s with regs := s.regs.write d (s.regs.read n + imm.zeroExtend 64), pc := s.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, addWC_add]

/-- `cmp xn, xm`. -/
theorem exec_cmp (s : State) (n m : BitVec 5) (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr m) .LSL 0) s
      = { s with pstate := (AddWithCarry64 (s.regs.read n) (~~~(s.regs.read m)) true).snd, pc := s.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, shiftVal, shift64, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, CpuState.setPState, hn, hm]

/-- `cmp xn, #imm`. -/
theorem exec_cmpi (s : State) (n : BitVec 5) (imm : BitVec 12) (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .SUBS .xzr (.gpr n) imm false) s
      = { s with pstate := (AddWithCarry64 (s.regs.read n) (~~~(imm.zeroExtend 64)) true).snd, pc := s.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, CpuState.setPState, hn]

theorem exec_bcond (s : State) (c : CondCode) (off : BitVec 64) :
    execInstPure (.bCond c off) s
      = { s with pc := if ConditionHolds c s.pstate then s.pc + off else s.pc + 4#64 } := by
  show (if _ then _ else _) = _
  split <;> rfl

theorem exec_b (s : State) (off : BitVec 64) :
    execInstPure (.b off) s = { s with pc := s.pc + off } := rfl

/-! ## Frame slots -/

theorem nf8 (base : BitVec 64) (o : Nat) :
    base + BitVec.ofNat 64 o + 8#64 = base + BitVec.ofNat 64 (o + 8) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem aligned_of (x : BitVec 64) (h : x.toNat % 16 = 0) : (x &&& 0xf#64 == 0#64) = true := by
  rw [beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0xf#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  simpa using h

theorem and64_facts (x : BitVec 64) :
    (x &&& 0xffffffffffffffc0#64).toNat % 64 = 0 ∧ (x &&& 0xffffffffffffffc0#64).toNat ≤ x.toNat ∧
      x.toNat < (x &&& 0xffffffffffffffc0#64).toNat + 64 := by
  have e : x &&& 0xffffffffffffffc0#64 = (x >>> 6) <<< 6 := by
    have hm : ∀ i, i < 64 → (0xffffffffffffffc0#64 : BitVec 64).getLsbD i = decide (6 ≤ i) := by
      decide
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, hm i hi, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    by_cases h : i < 6
    · simp [h]
    · simp only [h, decide_false, Bool.not_false, Bool.and_true, hi, decide_true, Bool.true_and]
      rw [show 6 + (i - 6) = i by omega]
      have : 6 ≤ i := by omega
      simp [this]
  rw [e, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  have := x.isLt
  simp only [Nat.reducePow]
  omega

end Q789.SealErr
end

section
-- module Solutions.Q853S.Q789.SealErrPre
/-!
# q789 seal error path: from the wrapper's entry to the static's `cmp x4, x25`

Both runs execute the wrapper `aead_chacha20_poly1305_sealv` (frame, the tag length byte, the
two stack arguments, the call) and the static `chacha20_poly1305_sealv`'s prologue (frame, the
callee-saved registers, `sp` aligned to 64, `tag_len` reloaded into `x25`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q789.SealErr

theorem nfk (base : BitVec 64) (o j : Nat) :
    base + BitVec.ofNat 64 o + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (o + j) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

end Q789.SealErr
end

section
-- module Solutions.Q853S.Q789.SealErr2Loop
/-!
# q789 seal method: the loop summing the iovec lengths (0x1003bd0-0x1003bdc)

```
0x1003bd0  ldr  x11, [x10], #24
0x1003bd4  subs x9, x9, #0x18
0x1003bd8  add  x8, x11, x8
0x1003bdc  b.ne 0x1003bd0
```

`sum_loop`: from the loop head with `x8 = 0`, `x9 = 24 n`, `x10 = at + 16`, the two runs reach
0x1003be0 with `x8` the (wrapping) sum of the `n` length words, everything else unchanged except
`x9`, `x10`, `x11` and the flags.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q789.SealErr2

open Q789.SealErr

theorem exec_ldrpost (s : State) (d n : BitVec 5) (off : BitVec 64) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hr : s.mem.canRead (s.regs.read n) 8 = true) :
    execInstPure (.ldr .W64 .X64 false (.gpr d) (.PostIndex (.gpr n) off)) s
      = { s with
          regs := (s.regs.write n (s.regs.read n + off)).write d (s.mem.read64 (s.regs.read n)),
          pc := s.pc + 4#64 } := by
  simp [execInstPure, execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    evalAddrMode, CpuState.readReg64, MemWidth.bytes, hr, Mem.readSized, CpuState.writeReg,
    CpuState.writeReg64, CpuState.advancePC, hd, hn]

theorem exec_subsi (s : State) (d n : BitVec 5) (imm : BitVec 12) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .SUBS (.gpr d) (.gpr n) imm false) s
      = { s with
          regs := s.regs.write d (s.regs.read n - imm.zeroExtend 64),
          pstate := (AddWithCarry64 (s.regs.read n) (~~~(imm.zeroExtend 64)) true).snd,
          pc := s.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, CpuState.setPState, hd, hn,
    addWC_sub]

theorem exec_addr (s : State) (d n m : BitVec 5) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr m) .LSL 0) s
      = { s with regs := s.regs.write d (s.regs.read n + s.regs.read m), pc := s.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, shiftVal, shift64, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, hm, addWC_add]

theorem rd_ne (r : RegFile) (d i : BitVec 5) (v : BitVec 64) (h : i ≠ d) :
    (r.write d v).read i = r.read i := by
  rw [rd_write, if_neg h]

theorem rd_same (r : RegFile) (d : BitVec 5) (v : BitVec 64) : (r.write d v).read d = v := by
  rw [rd_write, if_pos rfl]

theorem ofNat_sum_take (lens : List Nat) (d : Nat) (h : d < lens.length) :
    BitVec.ofNat 64 (lens[d]'h) + BitVec.ofNat 64 (lens.take d).sum
      = BitVec.ofNat 64 (lens.take (d + 1)).sum := by
  rw [← List.take_concat_get h, List.concat_eq_append, List.sum_append, List.sum_singleton, BitVec.ofNat_add,
    BitVec.add_comm]

theorem ne_flag (m : Nat) (h1 : 24 * (m + 1) < 2 ^ 64) :
    ConditionHolds .NE (AddWithCarry64 (BitVec.ofNat 64 (24 * (m + 1)))
      (~~~((0x018#12).zeroExtend 64)) true).snd = decide (m ≠ 0) := by
  have key : BitVec.ofNat 64 (24 * (m + 1)) = BitVec.ofNat 64 24 ↔ m = 0 := by
    constructor
    · intro e
      have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (show 24 < 2 ^ 64 by decide)] at this
      omega
    · rintro rfl; rfl
  simp only [ConditionHolds, addWC_z]
  rw [show (0x018#12).zeroExtend 64 = BitVec.ofNat 64 24 from rfl, decide_eq_decide.mpr key]
  by_cases hm : m = 0
  · rw [decide_eq_true hm, decide_eq_false (fun h => h hm)]; rfl
  · rw [decide_eq_false hm, decide_eq_true hm]; rfl

theorem pc_back : (0x1003bd0#64 + 4#64 + 4#64 + 4#64 + 0xfffffffffffffff4#64 : BitVec 64)
    = 0x1003bd0#64 := by decide

/-- The loop, by induction on the number `m` of entries left. -/
theorem sum_loop_aux {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}
    (at_ : BitVec 64) (lens : List Nat) (hlen : 24 * lens.length < 2 ^ 64)
    (hra : ∀ b, (s₀ b).regs.read 30 ∉ [0x1003bd0#64, 0x1003bd4#64, 0x1003bd8#64, 0x1003bdc#64]) :
    ∀ (m d : Nat) (S : Bool → State), d + m = lens.length → 0 < m → Good S →
    (∀ b, (S b).pc = 0x1003bd0#64) →
    (∀ b, (S b).regs.read 8#5 = BitVec.ofNat 64 (lens.take d).sum) →
    (∀ b, (S b).regs.read 9#5 = BitVec.ofNat 64 (24 * m)) →
    (∀ b, (S b).regs.read 10#5 = at_ + BitVec.ofNat 64 (24 * d + 16)) →
    (∀ b j (h : j < lens.length), (S b).mem.canRead (at_ + BitVec.ofNat 64 (24 * j + 16)) 8 = true ∧
      (S b).mem.read64 (at_ + BitVec.ofNat 64 (24 * j + 16)) = BitVec.ofNat 64 (lens[j]'h)) →
    (∀ (R : Bool → RegFile) (ps : Bool → PState),
      (∀ b (i : BitVec 5), i ≠ 8#5 → i ≠ 9#5 → i ≠ 10#5 → i ≠ 11#5 →
        (R b).read i = (S b).regs.read i) →
      (∀ b, (R b).read 8#5 = BitVec.ofNat 64 lens.sum) →
      Reach k s₀ (fun b => { S b with regs := R b, pstate := ps b, pc := 0x1003be0#64 }) Q) →
    Reach k s₀ S Q := by
  intro m
  induction m with
  | zero => intro d S _ h; omega
  | succ m ih =>
  intro d S hdm _ hg hpc hx8 hx9 hx10 hmem hcont
  have hd : d < lens.length := by omega
  have hne : ∀ b (pc : BitVec 64),
      pc ∈ [0x1003bd0#64, 0x1003bd4#64, 0x1003bd8#64, 0x1003bdc#64] → pc ≠ (s₀ b).regs.read 30 :=
    fun b pc hm h => hra b (h ▸ hm)
  -- ldr x11, [x10], #24
  refine step 0x1003bd0#64 11216 (.ldr .W64 .X64 false (.gpr 11#5) (.PostIndex (.gpr 10#5) 0x18#64))
    [.memRead (at_ + BitVec.ofNat 64 (24 * d + 16)) 8]
    (fun _ t => { t with
      regs := (t.regs.write 10#5 (at_ + BitVec.ofNat 64 (24 * d + 16) + 0x18#64)).write 11#5
        (BitVec.ofNat 64 (lens[d]'hd)),
      pc := 0x1003bd0#64 + 4#64 })
    rfl rfl (by decide) (by decide) (by simp) hg hpc (fun b => hne b _ (by simp))
    (fun b => ?_) (fun b => ?_) (clean_read _ _) ?_
  · rw [exec_ldrpost _ _ _ _ rfl rfl (by rw [hx10 b]; exact (hmem b d hd).1), hx10 b,
      (hmem b d hd).2, hpc b]
  · exact eff_ldr _ _ .W64 .X64 _ _ _ (hg b).2.2 rfl
      (by simp [evalAddrMode, CpuState.readReg64, hx10 b]) (hmem b d hd).1
  -- subs x9, x9, #0x18
  refine stepA 0x1003bd4#64 11220 (.addSubImm .W64 .SUBS (.gpr 9#5) (.gpr 9#5) 0x018#12 false)
    (fun _ t => { t with
      regs := t.regs.write 9#5 (t.regs.read 9#5 - (0x018#12).zeroExtend 64),
      pstate := (AddWithCarry64 (t.regs.read 9#5) (~~~((0x018#12).zeroExtend 64)) true).snd,
      pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg (fun b => rfl) (fun b => hne b _ (by simp))
    (fun b => exec_subsi _ _ _ _ rfl rfl) ?_
  -- add x8, x11, x8
  refine stepA 0x1003bd8#64 11224 (.addSubShift .W64 .ADD (.gpr 8#5) (.gpr 11#5) (.gpr 8#5) .LSL 0)
    (fun _ t => { t with
      regs := t.regs.write 8#5 (t.regs.read 11#5 + t.regs.read 8#5),
      pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg (fun b => rfl)
    (fun b => hne b _ (by simp)) (fun b => exec_addr _ _ _ _ rfl rfl rfl) ?_
  -- the flags: `x9` was `24 (m + 1)`
  have e9 : ∀ b, (((S b).regs.write 10#5 (at_ + BitVec.ofNat 64 (24 * d + 16) + 0x18#64)).write
      11#5 (BitVec.ofNat 64 (lens[d]'hd))).read 9#5 = BitVec.ofNat 64 (24 * (m + 1)) := by
    intro b; rw [rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide), hx9 b]
  have hz := ne_flag m (by omega)
  have e8 : ∀ b, (((S b).regs.write 10#5 (at_ + BitVec.ofNat 64 (24 * d + 16) + 0x18#64)).write
      11#5 (BitVec.ofNat 64 (lens[d]'hd))).read 11#5 +
      (((S b).regs.write 10#5 (at_ + BitVec.ofNat 64 (24 * d + 16) + 0x18#64)).write
      11#5 (BitVec.ofNat 64 (lens[d]'hd))).read 8#5 = BitVec.ofNat 64 (lens.take (d + 1)).sum := by
    intro b
    rw [rd_same, rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide), hx8 b, ofNat_sum_take]
  have r89 : ∀ (r : RegFile) (v : BitVec 64), (r.write 9#5 v).read 11#5 + (r.write 9#5 v).read 8#5
      = r.read 11#5 + r.read 8#5 := fun r v => by
    rw [rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide)]
  by_cases hm : m = 0
  · subst hm
    refine stepA 0x1003bdc#64 11228 (.bCond .NE 0xfffffffffffffff4#64)
      (fun _ t => { t with pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg (fun b => rfl)
      (fun b => hne b _ (by simp)) (fun b => ?_) ?_
    · rw [exec_bcond]; dsimp only; rw [e9 b, hz, if_neg (by decide)]
    refine hcont _ _ (fun b i h8 h9 h10 h11 => ?_) (fun b => ?_)
    · dsimp only
      simp only [rd_ne _ _ _ _ h8, rd_ne _ _ _ _ h9, rd_ne _ _ _ _ h10, rd_ne _ _ _ _ h11]
    · dsimp only
      rw [rd_same, r89, e8 b, show d + 1 = lens.length by omega, List.take_length]
  · refine stepA 0x1003bdc#64 11228 (.bCond .NE 0xfffffffffffffff4#64)
      (fun _ t => { t with pc := t.pc + 0xfffffffffffffff4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg (fun b => rfl)
      (fun b => hne b _ (by simp)) (fun b => ?_) ?_
    · rw [exec_bcond]; dsimp only; rw [e9 b, hz, if_pos (decide_eq_true hm)]
    refine ih (d + 1) _ (by omega) (by omega) hg (fun b => pc_back) (fun b => ?_) (fun b => ?_)
      (fun b => ?_) hmem (fun R ps hR h8 => hcont R ps (fun b i h8 h9 h10 h11 => ?_) h8)
    · dsimp only
      rw [rd_same, r89, e8 b]
    · dsimp only
      rw [rd_ne _ _ _ _ (by decide), rd_same, e9 b]
      rw [show (0x018#12).zeroExtend 64 = BitVec.ofNat 64 24 from rfl]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    · dsimp only
      rw [rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide),
        rd_same, show (0x18#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, nfk]
      congr 2
    · rw [hR b i h8 h9 h10 h11]
      dsimp only
      simp only [rd_ne _ _ _ _ h8, rd_ne _ _ _ _ h9, rd_ne _ _ _ _ h10, rd_ne _ _ _ _ h11]

/-- The loop summing the iovec lengths: from 0x1003bd0 with `x8 = 0`, `x9 = 24 n`,
`x10 = at + 16` (n ≥ 1 entries whose length words, at `at + 24 j + 16`, are readable and hold
`lens`), both runs reach 0x1003be0 with `x8` the sum, memory and all other state unchanged except
`x9`, `x10`, `x11` and the flags. -/
theorem sum_loop {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}
    (at_ : BitVec 64) (lens : List Nat) (hlen : 24 * lens.length < 2 ^ 64) (hpos : 0 < lens.length)
    (hra : ∀ b, (s₀ b).regs.read 30 ∉ [0x1003bd0#64, 0x1003bd4#64, 0x1003bd8#64, 0x1003bdc#64])
    (hg : Good S) (hpc : ∀ b, (S b).pc = 0x1003bd0#64)
    (hx8 : ∀ b, (S b).regs.read 8#5 = 0#64)
    (hx9 : ∀ b, (S b).regs.read 9#5 = BitVec.ofNat 64 (24 * lens.length))
    (hx10 : ∀ b, (S b).regs.read 10#5 = at_ + BitVec.ofNat 64 16)
    (hmem : ∀ b j (h : j < lens.length),
      (S b).mem.canRead (at_ + BitVec.ofNat 64 (24 * j + 16)) 8 = true ∧
      (S b).mem.read64 (at_ + BitVec.ofNat 64 (24 * j + 16)) = BitVec.ofNat 64 (lens[j]'h))
    (hcont : ∀ (R : Bool → RegFile) (ps : Bool → PState),
      (∀ b (i : BitVec 5), i ≠ 8#5 → i ≠ 9#5 → i ≠ 10#5 → i ≠ 11#5 →
        (R b).read i = (S b).regs.read i) →
      (∀ b, (R b).read 8#5 = BitVec.ofNat 64 lens.sum) →
      Reach k s₀ (fun b => { S b with regs := R b, pstate := ps b, pc := 0x1003be0#64 }) Q) :
    Reach k s₀ S Q :=
  sum_loop_aux at_ lens hlen hra lens.length 0 S (by omega) hpos hg hpc
    (fun b => by rw [hx8 b]; rfl) hx9 (fun b => by rw [hx10 b]) hmem hcont

end Q789.SealErr2
end

section
-- module Solutions.Q853S.Q789.SealErr2Path
/-!
# q789 seal method: from the checks to `ERR_put_error` along the "too large" path

Both checks pass (`max_out_tag_len ≥ tag_len`, `nonce_len = 12`); `ldp x19, x20, [x29, #96]`
loads the AD span; `cbz x2` falls through (at least one iovec); the iovec lengths are summed
(`sum_loop`); the sum is at least `2^38 - 64` (`b.cc` not taken), so the runs reach
`bl ERR_put_error` with `(30, 0, 117, file, 140)`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q789.SealErr2

open Q789.SealErr

theorem exec_cbz_nz (s : State) (n : BitVec 5) (off : BitVec 64) (hn : (n == 31#5) = false)
    (h : s.regs.read n ≠ 0#64) :
    execInstPure (.cbz .W64 false (.gpr n) off) s = { s with pc := s.pc + 4#64 } := by
  simp [execInstPure, CpuState.readReg, CpuState.readReg64, CpuState.advancePC, hn, h]

theorem exec_addlsl1 (s : State) (d n m : BitVec 5) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr m) .LSL 1) s
      = { s with
          regs := s.regs.write d (s.regs.read n + s.regs.read m <<< 1),
          pc := s.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, shiftVal, shift64, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, hm, addWC_add]

theorem exec_movx0 (s : State) (d : BitVec 5) (hd : (d == 31#5) = false) :
    execInstPure (.logicalShift .W64 .ORR (.gpr d) .xzr .xzr .LSL 0) s
      = { s with regs := s.regs.write d 0#64, pc := s.pc + 4#64 } := by
  simp [execInstPure, evalLogical, shiftVal, shift64, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd]

theorem exec_lsl3 (s : State) (d n : BitVec 5) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.bitfield .W64 .UBFM (.gpr d) (.gpr n) 61 60) s
      = { s with regs := s.regs.write d (s.regs.read n <<< 3), pc := s.pc + 4#64 } := by
  simp [execInstPure, execBitfield, evalBitfield, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn] <;> rfl

theorem exec_movimm (s : State) (d : BitVec 5) (imm : BitVec 64) (hd : (d == 31#5) = false) :
    execInstPure (.logicalImm .W64 .ORR (.gpr d) .xzr imm) s
      = { s with regs := s.regs.write d imm, pc := s.pc + 4#64 } := by
  simp [execInstPure, evalLogical, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd]

theorem times24 (n : Nat) (h : 24 * n < 2 ^ 64) :
    (BitVec.ofNat 64 n + BitVec.ofNat 64 n <<< 1) <<< 3 = BitVec.ofNat 64 (24 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have h1 : n < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (show n * 2 ^ 1 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show n + n * 2 ^ 1 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show (n + n * 2 ^ 1) * 2 ^ 3 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 24 * n < 2 ^ 64 by omega)]
  omega

theorem ne12_false :
    ConditionHolds .NE (AddWithCarry64 (BitVec.ofNat 64 12) (~~~((0x00c#12).zeroExtend 64)) true).snd
      = false := by
  simp only [ConditionHolds, addWC_z]
  decide

end Q789.SealErr2
end

section
-- module Solutions.Q853S.Q791.SealAsm1Base
/-!
# q791 `seal_asm1_chacha`: instruction and memory lemmas

Execution lemmas for the instructions of the assembly-kernel success path of
`chacha20_poly1305_sealv` that the error paths (q789) did not use (`mov xd, xm`, `cbz`/`cbnz`
taken, `ldp`/`stp` of `q` registers, loads from readable memory), and byte-level memory facts.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.SealAsm1

open Q789 Q789.SealErr Q789.SealErr2

/-! ## Execution -/

theorem exec_movr (s : State) (d m : BitVec 5) (hd : (d == 31#5) = false)
    (hm : (m == 31#5) = false) :
    execInstPure (.logicalShift .W64 .ORR (.gpr d) .xzr (.gpr m) .LSL 0) s
      = { s with regs := s.regs.write d (s.regs.read m), pc := s.pc + 4#64 } := by
  simp [execInstPure, evalLogical, shiftVal, shift64, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hm]

theorem exec_cbz_z (s : State) (n : BitVec 5) (off : BitVec 64) (hn : (n == 31#5) = false)
    (h : s.regs.read n = 0#64) :
    execInstPure (.cbz .W64 false (.gpr n) off) s = { s with pc := s.pc + off } := by
  simp [execInstPure, CpuState.readReg, CpuState.readReg64, CpuState.setPC, hn, h]

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

/-! ## Memory -/

/-! ## Conditions -/

theorem cond_cs (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    ConditionHolds .CS (AddWithCarry64 (BitVec.ofNat 64 x) (~~~(BitVec.ofNat 64 y)) true).snd
      = decide (y ≤ x) := by
  simp only [ConditionHolds, addWC_c, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

theorem cond_cc (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    ConditionHolds .CC (AddWithCarry64 (BitVec.ofNat 64 x) (~~~(BitVec.ofNat 64 y)) true).snd
      = decide (x < y) := by
  simp only [ConditionHolds, addWC_c, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  by_cases h : y ≤ x
  · simp [h, Nat.not_lt.mpr h]
  · simp [h, Nat.lt_of_not_le h]

theorem cond_hi (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    ConditionHolds .HI (AddWithCarry64 (BitVec.ofNat 64 x) (~~~(BitVec.ofNat 64 y)) true).snd
      = decide (y < x) := by
  simp only [ConditionHolds, addWC_c, addWC_z, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt hy]
  have e : (BitVec.ofNat 64 x = BitVec.ofNat 64 y) ↔ x = y := by
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      simpa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using this
    · rintro rfl; rfl
  by_cases h1 : y ≤ x <;> by_cases h2 : x = y <;> simp [h1, h2, e] <;> omega

end Q791.SealAsm1
end

section
-- module Solutions.Q853S.Q791.SealAsm1Call
/-!
# q791 `seal_asm1_chacha`: the invariant between the static's prologue and epilogue, leaf calls

`Gen p s b2 X`: the facts every state of the path keeps from the method's entry states `s` (frame
slots, `x25 = tag_len`, `x29`, `sp`, memory written only in the method's write set `GW`, the
mappings, the OS state and the thread pointer kept, the low halves of `v8`–`v15` kept), with the
two runs agreeing on `FPSR`, the exclusive-failure schedule and `x31`. `reach_leaf` runs a leaf
call (`PlainCall`) in lockstep from a `Gen` state and gives a `Gen` state at its return.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.SealAsm1

open Q789 Q789.SealErr Q789.SealErr2

theorem sp3_facts {b2 : BitVec 64} (h : 864 ≤ b2.toNat) :
    (sp3 b2).toNat % 64 = 0 ∧ (sp3 b2).toNat ≤ b2.toNat - 864 ∧
      b2.toNat - 864 < (sp3 b2).toNat + 64 := by
  have f3 := and64_facts (b2 - 864#64)
  have e864 : (b2 - 864#64).toNat = b2.toNat - 864 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  rw [e864] at f3
  exact f3

end Q791.SealAsm1
end

section
-- module Solutions.Q853S.Q791.SealAsm1Branch
/-!
# q791 `seal_asm1_chacha`: from the checks to the key load (0x1003c7c)

Both checks pass (`max_out_tag_len ≥ tag_len`, `nonce_len = 12`); `ldp x19, x20, [x29, #96]`
loads the AD array and its length. With no iovec, `cbz x2` goes to 0x1003c48 (`x23`, `x22`,
`stp x5, x3, [sp, #96]`, `b.cc` on one AD chunk at most); with one, the length sum loop runs, the
sum is below `2^38 - 64` (`b.cc` to 0x1003c60), and neither `b.hi` (more than two iovecs, more
than one AD chunk) is taken. Both reach 0x1003c7c (`AtKey`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.SealAsm1

open Q789 Q789.SealErr Q789.SealErr2

theorem exec_bcond_f (s : State) (c : CondCode) (off : BitVec 64)
    (h : ConditionHolds c s.pstate = false) :
    execInstPure (.bCond c off) s = { s with pc := s.pc + 4#64 } := by
  rw [exec_bcond, h]; rfl

theorem exec_bcond_t (s : State) (c : CondCode) (off : BitVec 64)
    (h : ConditionHolds c s.pstate = true) :
    execInstPure (.bCond c off) s = { s with pc := s.pc + off } := by
  rw [exec_bcond, h]; rfl

theorem reach_norm {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}
    (S' : Bool → State) (h : ∀ b, S b = S' b) (r : Reach k s₀ S' Q) : Reach k s₀ S Q := by
  rw [show S = S' from funext h]; exact r

end Q791.SealAsm1
end

section
-- module Solutions.Q853S.Q791.GSealAsm1Call
/-!
# q791 generic seal, assembly-kernel path (`gseal_asm1`): the invariant and leaf calls

Generic copy of `SealAsm1Call` (and of the frame lemmas of `SealAsm1Key`), relative to the
method's entry pair `s` (for `GW`, the mappings, the OS state, the thread pointer, `v8`–`v15`)
and to the static's entry pair `Te` (frame slots `GSlots`, the caller's frame
`[b2 + 96, b2 + fs)` kept), with `fs` the distance from the static's frame base `b2` to the
method's entry `sp` (`144` in `SealAsm1`).

`GGen p s Te b2 fs X`: what every state of the path keeps. Own writes and leaf calls avoid the
whole `[b2, b2 + fs)` (`GGA`), which keeps both the static's saved registers and the caller's
frame (stack arguments, and for XChaCha20 the subkey and the derived nonce).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GSeal.Asm1

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.GSeal

section
variable {p : ApiArgs} {s Te : Bool → State} {b2 : BitVec 64} {fs : Nat}

theorem GHyp.f3 (H : GHyp p s b2 fs) :
    (sp3 b2).toNat % 64 = 0 ∧ (sp3 b2).toNat ≤ b2.toNat - 864 ∧
      b2.toNat - 864 < (sp3 b2).toNat + 64 := sp3_facts (by have := H.lo; omega)

theorem GHyp.lowS (H : GHyp p s b2 fs) {a : BitVec 64} (h1 : p.stackLo.toNat ≤ a.toNat)
    (h2 : a.toNat < (sp3 b2).toNat + 688) :
    stackBelow p.stackLo (b2 + BitVec.ofNat 64 fs) a ∧ ¬ InRange b2 fs a := by
  have := H.f3
  have := H.lo
  have := H.h48
  unfold stackBelow InRange
  rw [toNat_add_of _ _ (by omega)]
  omega

theorem GHyp.frame (H : GHyp p s b2 fs) (o n : Nat) (h : o + n ≤ 688) (i : Nat) (hi : i < n) :
    stackBelow p.stackLo (b2 + BitVec.ofNat 64 fs) (sp3 b2 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∧
      ¬ InRange b2 fs (sp3 b2 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  have := H.f3
  have := H.lo
  have := H.h48
  apply H.lowS
  · rw [nfk, toNat_add_of _ _ (by omega)]; omega
  · rw [nfk, toNat_add_of _ _ (by omega)]; omega

theorem GHyp.rwS (H : GHyp p s b2 fs) (b : Bool) (o n : Nat) (h : o + n ≤ 688) :
    RwN (s b).mem (sp3 b2 + BitVec.ofNat 64 o) n := fun i hi =>
  (H.stk b _ (H.frame o n h i hi).1).1

end

end Q791.GSeal.Asm1
end

section
-- module Solutions.Q853S.Q791.GSealAsm1Branch
/-!
# q791 generic seal, assembly-kernel path: from the checks to the key load (0x1003c7c)

Generic copy of `SealAsm1.branchK`, from the state `V` after the static's prologue
(`GSeal.gprologue`, `GMid0`): the argument registers are the static entry `Te`'s. Also
`ggen_key`: the state at the key load as a `GGen` state.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GSeal.Asm1

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.GSeal

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 4000000 in
theorem gbranchK {k : State → State} (p : ApiArgs) (s Te : Bool → State) (b2 : BitVec 64) (fs : Nat)
    (Q : (Bool → State) → Prop) (V : Bool → State) (H : GHyp p s b2 fs)
    (hm : GMid0 Te p.stackLo b2 p.tagLen V)
    (hTw : ∀ b, Wrote (stackBelow p.stackLo (s b).sp) (s b).mem (Te b).mem)
    (hrwT : ∀ b (o n : Nat), o + n ≤ 120 → RwN (Te b).mem (b2 + BitVec.ofNat 64 o) n)
    (hx1 : ∀ b, (Te b).regs.read 1#5 = p.iovAt)
    (hx2 : ∀ b, (Te b).regs.read 2#5 = BitVec.ofNat 64 p.iov.length)
    (hx3 : ∀ b, (Te b).regs.read 3#5 = p.tag.1)
    (hx4 : ∀ b, (Te b).regs.read 4#5 = BitVec.ofNat 64 p.tag.2)
    (hx5 : ∀ b, (Te b).regs.read 5#5 = p.cell)
    (hx7 : ∀ b, (Te b).regs.read 7#5 = BitVec.ofNat 64 12)
    (ha0 : ∀ b, (V b).mem.read64 (b2 + BitVec.ofNat 64 96) = p.advAt)
    (ha1 : ∀ b, (V b).mem.read64 (b2 + BitVec.ofNat 64 104) = BitVec.ofNat 64 p.adv.length)
    (htg : p.tag.2 < 2 ^ 64) (htl : p.tagLen < 2 ^ 64) (hok : p.tagLen ≤ p.tag.2)
    (hiov : p.iov.length ≤ 1) (hadv : p.adv.length ≤ 1)
    (hmem : ∀ b j (h : j < (p.iov.map fun v => v.2.2).length),
      (V b).mem.canRead (p.iovAt + BitVec.ofNat 64 (24 * j + 16)) 8 = true ∧
      (V b).mem.read64 (p.iovAt + BitVec.ofNat 64 (24 * j + 16))
        = BitVec.ofNat 64 ((p.iov.map fun v => v.2.2)[j]'h))
    (hsum : (p.iov.map fun v => v.2.2).sum < callLimit)
    (hcont : ∀ W : Bool → State, AtKey p b2 V W → Reach k s W Q) :
    Reach k s V Q := by
  have hra := H.ra
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005660#64 → ∀ b, pc ≠ (s b).regs.read 30 :=
    fun pc h b => by rw [hra b]; exact h
  have f3 := H.f3
  have hlo := H.lo
  have h48 := H.h48
  have hfs1 := H.fs1
  have rw' : ∀ b (o n : Nat), o + n ≤ 120 → RwN (V b).mem (b2 + BitVec.ofNat 64 o) n :=
    fun b o n h => (hm.fr.mem b).rwN (hrwT b o n h)
  have rwl : ∀ b (o n : Nat), o + n ≤ 688 → RwN (V b).mem (sp3 b2 + BitVec.ofNat 64 o) n :=
    fun b o n h => (hm.fr.mem b).rwN ((hTw b).rwN (H.rwS b o n h))
  have wS : ∀ b, Wrote (stackBelow p.stackLo (b2 + BitVec.ofNat 64 fs)) (V b).mem
      (((V b).mem.write64 (sp3 b2 + BitVec.ofNat 64 96) p.cell).write64
        (sp3 b2 + BitVec.ofNat 64 96 + 8#64) p.tag.1) := fun b =>
    ((Wrote.refl _ _).then64 p.cell (fun i hi => (H.frame 96 8 (by omega) i hi).1)
      (rwl b 96 8 (by omega))).then64 p.tag.1
      (by rw [nf8]; exact fun i hi => (H.frame 104 8 (by omega) i hi).1)
      (by rw [nf8]; exact rwl b 104 8 (by omega))
  have gS : ∀ b, Code (((V b).mem.write64 (sp3 b2 + BitVec.ofNat 64 96) p.cell).write64
        (sp3 b2 + BitVec.ofNat 64 96 + 8#64) p.tag.1) := fun b =>
    code_wrote (hm.fr.good b).1 (wS b) (fun x hx => (H.stk b x hx).2)
  have spal : ∀ b, (V b).spAligned = true := fun b => by
    show ((V b).sp &&& 0xf#64 == 0#64) = true
    rw [hm.fr.sp b]; exact aligned_of _ (by omega)
  -- cmp x4, x25
  refine stepA 0x1003b8c#64 11148 (.addSubShift .W64 .SUBS .xzr (.gpr 4#5) (.gpr 25#5) .LSL 0)
    (fun _ t => { t with
      pstate := (AddWithCarry64 (BitVec.ofNat 64 p.tag.2) (~~~(BitVec.ofNat 64 p.tagLen)) true).snd,
      pc := 0x1003b90#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => hm.fr.good b) hm.pc (hne _ (by decide)) (fun b => ?_) ?_
  · rw [exec_cmp _ _ _ rfl rfl, hm.lo8 b 4#5 (by decide), hx4 b, hm.fr.x25 b, hm.pc b]
    try rfl
  -- b.cs taken
  refine stepA 0x1003b90#64 11152 (.bCond .CS 0x20#64)
    (fun _ t => { t with pc := t.pc + 0x20#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) ?_
  · rw [exec_bcond]; dsimp only; rw [if_pos (by rw [cond_cs _ _ htg htl]; exact decide_eq_true hok)]
  -- cmp x7, #12
  refine stepA 0x1003bb0#64 11184 (.addSubImm .W64 .SUBS .xzr (.gpr 7#5) 0x00c#12 false)
    (fun _ t => { t with
      pstate := (AddWithCarry64 (BitVec.ofNat 64 12) (~~~((0x00c#12).zeroExtend 64)) true).snd,
      pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) ?_
  · rw [exec_cmpi _ _ _ rfl, hm.lo8 b 7#5 (by decide), hx7 b]
  -- b.ne not taken
  refine stepA 0x1003bb4#64 11188 (.bCond .NE 0x54#64)
    (fun _ t => { t with pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) ?_
  · rw [exec_bcond]; dsimp only; rw [ne12_false, if_neg (by decide)]
  -- ldp x19, x20, [x29, #96]
  refine stepLdp_q853s 0x1003bb8#64 11192 19#5 20#5 (.Offset (.gpr 29#5) 0x60#64)
    (b2 + BitVec.ofNat 64 96) (fun _ => p.advAt) (fun _ => BitVec.ofNat 64 p.adv.length)
    rfl rfl (by decide) (by decide) rfl rfl
    (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun _ => rfl) (fun b => ?_)
    (fun b => rw' b 96 8 (by omega)) (fun b => by rw [nf8]; exact rw' b 104 8 (by omega))
    (fun b => ha0 b) (fun b => by rw [nf8]; exact ha1 b) ?_
  · simp (config := { decide := true }) only [evalAddrMode, CpuState.readReg64, ↓reduceIte]
    show ((V b).regs.read 29#5 + 0x60#64, none) = _
    rw [hm.fr.x29 b, show (0x60#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl, nfk]
  refine reach_norm (fun b => { V b with
    regs := ((V b).regs.write 19#5 p.advAt).write 20#5 (BitVec.ofNat 64 p.adv.length),
    pstate := (AddWithCarry64 (BitVec.ofNat 64 12) (~~~((0x00c#12).zeroExtend 64)) true).snd,
    pc := 0x1003bbc#64 }) (fun b => rfl) ?_
  have hx2V : ∀ b, (V b).regs.read 2#5 = BitVec.ofNat 64 p.iov.length := fun b => by
    rw [hm.lo8 b 2#5 (by decide), hx2 b]
  have hx1V : ∀ b, (V b).regs.read 1#5 = p.iovAt := fun b => by rw [hm.lo8 b 1#5 (by decide), hx1 b]
  have hx3V : ∀ b, (V b).regs.read 3#5 = p.tag.1 := fun b => by rw [hm.lo8 b 3#5 (by decide), hx3 b]
  have hx5V : ∀ b, (V b).regs.read 5#5 = p.cell := fun b => by rw [hm.lo8 b 5#5 (by decide), hx5 b]
  have hadv' : p.adv.length < 2 ^ 64 := by omega
  rcases (by omega : p.iov.length = 0 ∨ p.iov.length = 1) with h0 | h1
  · -- no iovec: cbz taken
    refine stepA 0x1003bbc#64 11196 (.cbz .W64 false (.gpr 2#5) 0x8c#64)
      (fun _ t => { t with pc := t.pc + 0x8c#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) ?_
    · refine exec_cbz_z _ _ _ rfl ?_
      show (((V b).regs.write 19#5 _).write 20#5 _).read 2#5 = 0#64
      rw [rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide), hx2V b, h0]
    -- mov x23, x2
    refine stepA 0x1003c48#64 11336 (.logicalShift .W64 .ORR (.gpr 23#5) .xzr (.gpr 2#5) .LSL 0)
      (fun _ t => { t with regs := t.regs.write 23#5 (t.regs.read 2#5), pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movr _ _ _ rfl rfl) ?_
    -- mov x22, x1
    refine stepA 0x1003c4c#64 11340 (.logicalShift .W64 .ORR (.gpr 22#5) .xzr (.gpr 1#5) .LSL 0)
      (fun _ t => { t with regs := t.regs.write 22#5 (t.regs.read 1#5), pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movr _ _ _ rfl rfl) ?_
    -- cmp x20, #2
    refine stepA 0x1003c50#64 11344 (.addSubImm .W64 .SUBS .xzr (.gpr 20#5) 0x002#12 false)
      (fun _ t => { t with
        pstate := (AddWithCarry64 (t.regs.read 20#5) (~~~((0x002#12).zeroExtend 64)) true).snd,
        pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => exec_cmpi _ _ _ rfl) ?_
    -- stp x5, x3, [sp, #96]
    refine stepStp 0x1003c54#64 11348 (.gpr 5#5) (.gpr 3#5) (.Offset .sp 0x60#64)
      (sp3 b2 + BitVec.ofNat 64 96) (fun _ => p.cell) (fun _ => p.tag.1)
      rfl rfl (by decide) (by decide) (fun b => hm.fr.good b) (fun _ => rfl)
      (hne _ (by decide)) (fun b => by unfold checkAddrSPAligned checkRegSPAligned; exact spal b) (fun b => ?_)
      (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_) ?_
    · show ((V b).sp + 0x60#64, none) = _
      rw [hm.fr.sp b]
    · exact rwl b 96 8 (by omega)
    · rw [nf8]; exact rwl b 104 8 (by omega)
    · simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]
      exact hx5V b
    · simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]
      exact hx3V b
    -- b.cc taken
    refine stepA 0x1003c58#64 11352 (.bCond .CC 0x24#64)
      (fun _ t => { t with pc := t.pc + 0x24#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => ⟨gS b, (hm.fr.good b).2.1, (hm.fr.good b).2.2⟩) (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) ?_
    · rw [exec_bcond]; dsimp only
      simp (config := { decide := true }) only [rd_write, ↓reduceIte]
      rw [show (0x002#12).zeroExtend 64 = BitVec.ofNat 64 2 from rfl, cond_cc _ _ hadv' (by decide),
        decide_eq_true (by omega), if_pos rfl]
    refine hcont _ ⟨fun _ => rfl, fun b i h8 h9 h10 h11 h19 h20 h22 h23 => ?_, fun b => ?_,
      fun b => ?_, fun b => ?_, fun b => ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    · dsimp only
      simp only [rd_write, h8, h9, h10, h11, h19, h20, h22, h23, ↓reduceIte]
    · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
      exact hx1V b
    · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
      exact hx2V b
  · -- one iovec
    have hlen : 24 * (p.iov.map fun v => v.2.2).length < 2 ^ 64 := by simp only [List.length_map]; omega
    have hpos : 0 < (p.iov.map fun v => v.2.2).length := by simp only [List.length_map]; omega
    have hn0 : BitVec.ofNat 64 p.iov.length ≠ 0#64 := by rw [h1]; decide
    refine stepA 0x1003bbc#64 11196 (.cbz .W64 false (.gpr 2#5) 0x8c#64)
      (fun _ t => { t with pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) ?_
    · refine exec_cbz_nz _ _ _ rfl ?_
      show (((V b).regs.write 19#5 _).write 20#5 _).read 2#5 ≠ 0#64
      rw [rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide), hx2V b]
      exact hn0
    -- add x9, x2, x2, lsl #1
    refine stepA 0x1003bc0#64 11200 (.addSubShift .W64 .ADD (.gpr 9#5) (.gpr 2#5) (.gpr 2#5) .LSL 1)
      (fun _ t => { t with
        regs := t.regs.write 9#5 (t.regs.read 2#5 + t.regs.read 2#5 <<< 1),
        pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide))
      (fun b => exec_addlsl1 _ _ _ _ rfl rfl rfl) ?_
    -- mov x8, xzr
    refine stepA 0x1003bc4#64 11204 (.logicalShift .W64 .ORR (.gpr 8#5) .xzr .xzr .LSL 0)
      (fun _ t => { t with regs := t.regs.write 8#5 0#64, pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide))
      (fun b => exec_movx0 _ _ rfl) ?_
    -- add x10, x1, #0x10
    refine stepA 0x1003bc8#64 11208 (.addSubImm .W64 .ADD (.gpr 10#5) (.gpr 1#5) 0x010#12 false)
      (fun _ t => { t with
        regs := t.regs.write 10#5 (t.regs.read 1#5 + (0x010#12).zeroExtend 64),
        pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide))
      (fun b => exec_addi _ _ _ _ rfl rfl) ?_
    -- lsl x9, x9, #3
    refine stepA 0x1003bcc#64 11212 (.bitfield .W64 .UBFM (.gpr 9#5) (.gpr 9#5) 61 60)
      (fun _ t => { t with regs := t.regs.write 9#5 (t.regs.read 9#5 <<< 3), pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide))
      (fun b => exec_lsl3 _ _ _ rfl rfl) ?_
    -- the loop
    refine sum_loop p.iovAt (p.iov.map fun v => v.2.2) hlen hpos (fun b => by rw [hra b]; decide)
      (fun b => hm.fr.good b) (fun _ => rfl) (fun b => ?_) (fun b => ?_) (fun b => ?_) hmem
      (fun R ps hR h8 => ?_)
    · dsimp only
      simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    · dsimp only
      simp (config := { decide := true }) only [rd_write, ↓reduceIte]
      rw [hx2V b]
      have := times24 _ (show 24 * p.iov.length < 2 ^ 64 by omega)
      simpa using this
    · dsimp only
      simp (config := { decide := true }) only [rd_write, ↓reduceIte]
      rw [hx1V b]
      rfl
    -- registers after the loop, against `V`
    refine reach_norm (fun b => { V b with regs := R b, pstate := ps b, pc := 0x1003be0#64 })
      (fun b => rfl) ?_
    have hRV : ∀ b (i : BitVec 5), i ≠ 8#5 → i ≠ 9#5 → i ≠ 10#5 → i ≠ 11#5 → i ≠ 19#5 →
        i ≠ 20#5 → (R b).read i = (V b).regs.read i := by
      intro b i h8 h9 h10 h11 h19 h20
      rw [hR b i h8 h9 h10 h11]
      dsimp only
      simp only [rd_ne _ _ _ _ h8, rd_ne _ _ _ _ h9, rd_ne _ _ _ _ h10, rd_ne _ _ _ _ h19,
        rd_ne _ _ _ _ h20]
    have hR19 : ∀ b, (R b).read 19#5 = p.advAt := fun b => by
      rw [hR b _ (by decide) (by decide) (by decide) (by decide)]
      dsimp only
      simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    have hR20 : ∀ b, (R b).read 20#5 = BitVec.ofNat 64 p.adv.length := fun b => by
      rw [hR b _ (by decide) (by decide) (by decide) (by decide)]
      dsimp only
      simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    have hsum64 : (p.iov.map fun v => v.2.2).sum < 2 ^ 64 := by unfold callLimit at hsum; omega
    -- mov x9, #0x3fffffffc0
    refine stepA 0x1003be0#64 11232 (.logicalImm .W64 .ORR (.gpr 9#5) .xzr 0x0000003fffffffc0#64)
      (fun _ t => { t with regs := t.regs.write 9#5 0x0000003fffffffc0#64, pc := 0x1003be4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide))
      (fun b => by rw [exec_movimm _ _ _ rfl]; rfl) ?_
    -- cmp x8, x9
    refine stepA 0x1003be4#64 11236 (.addSubShift .W64 .SUBS .xzr (.gpr 8#5) (.gpr 9#5) .LSL 0)
      (fun _ t => { t with
        pstate := (AddWithCarry64 (t.regs.read 8#5) (~~~(t.regs.read 9#5)) true).snd,
        pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide))
      (fun b => exec_cmp _ _ _ rfl rfl) ?_
    -- b.cc taken
    refine stepA 0x1003be8#64 11240 (.bCond .CC 0x78#64)
      (fun _ t => { t with pc := t.pc + 0x78#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) ?_
    · rw [exec_bcond]
      dsimp only
      rw [rd_ne _ _ _ _ (show (8#5 : BitVec 5) ≠ 9#5 by decide), h8 b, rd_same,
        show (0x0000003fffffffc0#64 : BitVec 64) = BitVec.ofNat 64 274877906880 from rfl,
        cond_cc _ _ hsum64 (by decide), decide_eq_true (by unfold callLimit at hsum; omega),
        if_pos rfl]
    -- mov x22, x1
    refine stepA 0x1003c60#64 11360 (.logicalShift .W64 .ORR (.gpr 22#5) .xzr (.gpr 1#5) .LSL 0)
      (fun _ t => { t with regs := t.regs.write 22#5 (t.regs.read 1#5), pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movr _ _ _ rfl rfl) ?_
    -- mov x23, x2
    refine stepA 0x1003c64#64 11364 (.logicalShift .W64 .ORR (.gpr 23#5) .xzr (.gpr 2#5) .LSL 0)
      (fun _ t => { t with regs := t.regs.write 23#5 (t.regs.read 2#5), pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movr _ _ _ rfl rfl) ?_
    -- cmp x2, #2
    refine stepA 0x1003c68#64 11368 (.addSubImm .W64 .SUBS .xzr (.gpr 2#5) 0x002#12 false)
      (fun _ t => { t with
        pstate := (AddWithCarry64 (t.regs.read 2#5) (~~~((0x002#12).zeroExtend 64)) true).snd,
        pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => exec_cmpi _ _ _ rfl) ?_
    -- stp x5, x3, [sp, #96]
    refine stepStp 0x1003c6c#64 11372 (.gpr 5#5) (.gpr 3#5) (.Offset .sp 0x60#64)
      (sp3 b2 + BitVec.ofNat 64 96) (fun _ => p.cell) (fun _ => p.tag.1)
      rfl rfl (by decide) (by decide) (fun b => hm.fr.good b) (fun _ => rfl)
      (hne _ (by decide)) (fun b => by unfold checkAddrSPAligned checkRegSPAligned; exact spal b) (fun b => ?_)
      (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_) ?_
    · show ((V b).sp + 0x60#64, none) = _
      rw [hm.fr.sp b]
    · exact rwl b 96 8 (by omega)
    · rw [nf8]; exact rwl b 104 8 (by omega)
    · simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]
      rw [hRV b _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hx5V b
    · simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]
      rw [hRV b _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hx3V b
    -- b.hi not taken
    refine stepA 0x1003c70#64 11376 (.bCond .HI 0xd4#64)
      (fun _ t => { t with pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => ⟨gS b, (hm.fr.good b).2.1, (hm.fr.good b).2.2⟩) (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) ?_
    · refine exec_bcond_f _ _ _ ?_
      show ConditionHolds .HI (AddWithCarry64 ((R b).read 2#5) (~~~((0x002#12).zeroExtend 64)) true).snd = false
      rw [hRV b _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx2V b,
        h1, show (0x002#12).zeroExtend 64 = BitVec.ofNat 64 2 from rfl,
        cond_hi _ _ (by decide) (by decide)]
      all_goals rfl
    -- cmp x20, #1
    refine stepA 0x1003c74#64 11380 (.addSubImm .W64 .SUBS .xzr (.gpr 20#5) 0x001#12 false)
      (fun _ t => { t with
        pstate := (AddWithCarry64 (t.regs.read 20#5) (~~~((0x001#12).zeroExtend 64)) true).snd,
        pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => ⟨gS b, (hm.fr.good b).2.1, (hm.fr.good b).2.2⟩) (fun _ => rfl) (hne _ (by decide)) (fun b => exec_cmpi _ _ _ rfl) ?_
    -- b.hi not taken
    refine stepA 0x1003c78#64 11384 (.bCond .HI 0xcc#64)
      (fun _ t => { t with pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => ⟨gS b, (hm.fr.good b).2.1, (hm.fr.good b).2.2⟩) (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) ?_
    · refine exec_bcond_f _ _ _ ?_
      show ConditionHolds .HI (AddWithCarry64 ((R b).read 20#5) (~~~((0x001#12).zeroExtend 64)) true).snd = false
      rw [hR20 b, show (0x001#12).zeroExtend 64 = BitVec.ofNat 64 1 from rfl,
        cond_hi _ _ hadv' (by decide), decide_eq_false (by omega)]
      all_goals rfl
    refine hcont _ ⟨fun _ => rfl, fun b i h8 h9 h10 h11 h19 h20 h22 h23 => ?_, fun b => ?_,
      fun b => ?_, fun b => ?_, fun b => ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    · dsimp only
      simp only [rd_write, h8, h9, h10, h11, h19, h20, h22, h23, ↓reduceIte]
      exact hRV b i h8 h9 h10 h11 h19 h20
    · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
      exact hR19 b
    · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
      exact hR20 b
    · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
      rw [hRV b _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hx1V b
    · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
      rw [hRV b _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hx2V b


end Q791.GSeal.Asm1
end

section
-- module Solutions.Q853S.Q791.GSealCBranch
/-!
# q791 `gseal_c`: from the checks to the C fallback (0x1003d44)

`SealAsm2.branchK2` for the C fallback: the dispatch reaches 0x1003d44 by one of three edges:

* no iovec (`cbz x2` taken to 0x1003c48): `mov x23, x2; mov x22, x1; cmp x20, #2; stp x5, x3,
  [sp, #96]`, `b.cc` not taken (at least two AD chunks), `b` 0x1003d44;
* more than two iovecs: the length sum loop, `b.cc` taken to 0x1003c60, `mov x22, x1;
  mov x23, x2; cmp x2, #2; stp x5, x3, [sp, #96]`, `b.hi` taken;
* one or two iovecs and more than one AD chunk: as above, `b.hi` not taken, `cmp x20, #1`,
  `b.hi` taken.

`AtC`: the state at 0x1003d44, `AtKey` of the states with `pc` moved to 0x1003c7c (so
`SealAsm1.gen_key` applies).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.GSealC

open Q789 Q789.SealErr Q789.SealErr2 Q791.SealAsm1 Q791.SealAsm2 Q791.GSeal Q791.GSeal.Asm1 Q791.GSeal.Asm2

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 4000000 in
theorem branchC_q853s_oai {k : State → State} (p : ApiArgs) (s Te : Bool → State) (b2 : BitVec 64) (fs : Nat)
    (Q : (Bool → State) → Prop) (V : Bool → State) (H : GHyp p s b2 fs)
    (hm : GMid0 Te p.stackLo b2 p.tagLen V)
    (hTw : ∀ b, Wrote (stackBelow p.stackLo (s b).sp) (s b).mem (Te b).mem)
    (hrwT : ∀ b (o n : Nat), o + n ≤ 120 → RwN (Te b).mem (b2 + BitVec.ofNat 64 o) n)
    (hx1 : ∀ b, (Te b).regs.read 1#5 = p.iovAt)
    (hx2 : ∀ b, (Te b).regs.read 2#5 = BitVec.ofNat 64 p.iov.length)
    (hx3 : ∀ b, (Te b).regs.read 3#5 = p.tag.1)
    (hx4 : ∀ b, (Te b).regs.read 4#5 = BitVec.ofNat 64 p.tag.2)
    (hx5 : ∀ b, (Te b).regs.read 5#5 = p.cell)
    (hx7 : ∀ b, (Te b).regs.read 7#5 = BitVec.ofNat 64 12)
    (ha0 : ∀ b, (V b).mem.read64 (b2 + BitVec.ofNat 64 96) = p.advAt)
    (ha1 : ∀ b, (V b).mem.read64 (b2 + BitVec.ofNat 64 104) = BitVec.ofNat 64 p.adv.length)
    (htg : p.tag.2 < 2 ^ 64) (htl : p.tagLen < 2 ^ 64) (hok : p.tagLen ≤ p.tag.2)
    (hc : 2 < p.iov.length ∨ 1 < p.adv.length) (hn64 : 24 * p.iov.length < 2 ^ 64)
    (hadv64 : p.adv.length < 2 ^ 64)
    (hmem : ∀ b j (h : j < (p.iov.map fun v => v.2.2).length),
      (V b).mem.canRead (p.iovAt + BitVec.ofNat 64 (24 * j + 16)) 8 = true ∧
      (V b).mem.read64 (p.iovAt + BitVec.ofNat 64 (24 * j + 16))
        = BitVec.ofNat 64 ((p.iov.map fun v => v.2.2)[j]'h))
    (hsum : (p.iov.map fun v => v.2.2).sum < callLimit)
    (hcont : ∀ W : Bool → State, AtC p b2 V W → Reach k s W Q) :
    Reach k s V Q := by
  have hra := H.ra
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005660#64 → ∀ b, pc ≠ (s b).regs.read 30 :=
    fun pc h b => by rw [hra b]; exact h
  have f3 := H.f3
  have hlo := H.lo
  have h48 := H.h48; have hfs1 := H.fs1; have hfs2 := H.fs2
  have rw' : ∀ b (o n : Nat), o + n ≤ 120 → RwN (V b).mem (b2 + BitVec.ofNat 64 o) n :=
    fun b o n h => (hm.fr.mem b).rwN (hrwT b o n h)
  have rwl : ∀ b (o n : Nat), o + n ≤ 688 → RwN (V b).mem (sp3 b2 + BitVec.ofNat 64 o) n :=
    fun b o n h => (hm.fr.mem b).rwN ((hTw b).rwN (H.rwS b o n h))
  have wS : ∀ b, Wrote (stackBelow p.stackLo (b2 + BitVec.ofNat 64 fs)) (V b).mem
      (((V b).mem.write64 (sp3 b2 + BitVec.ofNat 64 96) p.cell).write64
        (sp3 b2 + BitVec.ofNat 64 96 + 8#64) p.tag.1) := fun b =>
    ((Wrote.refl _ _).then64 p.cell (fun i hi => (H.frame 96 8 (by omega) i hi).1)
      (rwl b 96 8 (by omega))).then64 p.tag.1
      (by rw [nf8]; exact fun i hi => (H.frame 104 8 (by omega) i hi).1)
      (by rw [nf8]; exact rwl b 104 8 (by omega))
  have gS : ∀ b, Code (((V b).mem.write64 (sp3 b2 + BitVec.ofNat 64 96) p.cell).write64
        (sp3 b2 + BitVec.ofNat 64 96 + 8#64) p.tag.1) := fun b =>
    code_wrote (hm.fr.good b).1 (wS b) (fun x hx => (H.stk b x hx).2)
  have spal : ∀ b, (V b).spAligned = true := fun b => by
    show ((V b).sp &&& 0xf#64 == 0#64) = true
    rw [hm.fr.sp b]; exact aligned_of _ (by omega)
  -- cmp x4, x25
  refine stepA 0x1003b8c#64 11148 (.addSubShift .W64 .SUBS .xzr (.gpr 4#5) (.gpr 25#5) .LSL 0)
    (fun _ t => { t with
      pstate := (AddWithCarry64 (BitVec.ofNat 64 p.tag.2) (~~~(BitVec.ofNat 64 p.tagLen)) true).snd,
      pc := 0x1003b90#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => hm.fr.good b) hm.pc (hne _ (by decide)) (fun b => ?_) ?_
  · rw [exec_cmp _ _ _ rfl rfl, hm.lo8 b 4#5 (by decide), hx4 b, hm.fr.x25 b, hm.pc b]
    try rfl
  -- b.cs taken
  refine stepA 0x1003b90#64 11152 (.bCond .CS 0x20#64)
    (fun _ t => { t with pc := t.pc + 0x20#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) ?_
  · rw [exec_bcond]; dsimp only; rw [if_pos (by rw [cond_cs _ _ htg htl]; exact decide_eq_true hok)]
  -- cmp x7, #12
  refine stepA 0x1003bb0#64 11184 (.addSubImm .W64 .SUBS .xzr (.gpr 7#5) 0x00c#12 false)
    (fun _ t => { t with
      pstate := (AddWithCarry64 (BitVec.ofNat 64 12) (~~~((0x00c#12).zeroExtend 64)) true).snd,
      pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) ?_
  · rw [exec_cmpi _ _ _ rfl, hm.lo8 b 7#5 (by decide), hx7 b]
  -- b.ne not taken
  refine stepA 0x1003bb4#64 11188 (.bCond .NE 0x54#64)
    (fun _ t => { t with pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) ?_
  · rw [exec_bcond]; dsimp only; rw [ne12_false, if_neg (by decide)]
  -- ldp x19, x20, [x29, #96]
  refine stepLdp_q853s 0x1003bb8#64 11192 19#5 20#5 (.Offset (.gpr 29#5) 0x60#64)
    (b2 + BitVec.ofNat 64 96) (fun _ => p.advAt) (fun _ => BitVec.ofNat 64 p.adv.length)
    rfl rfl (by decide) (by decide) rfl rfl
    (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun _ => rfl) (fun b => ?_)
    (fun b => rw' b 96 8 (by omega)) (fun b => by rw [nf8]; exact rw' b 104 8 (by omega))
    (fun b => ha0 b) (fun b => by rw [nf8]; exact ha1 b) ?_
  · simp (config := { decide := true }) only [evalAddrMode, CpuState.readReg64, ↓reduceIte]
    show ((V b).regs.read 29#5 + 0x60#64, none) = _
    rw [hm.fr.x29 b, show (0x60#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl, nfk]
  refine reach_norm (fun b => { V b with
    regs := ((V b).regs.write 19#5 p.advAt).write 20#5 (BitVec.ofNat 64 p.adv.length),
    pstate := (AddWithCarry64 (BitVec.ofNat 64 12) (~~~((0x00c#12).zeroExtend 64)) true).snd,
    pc := 0x1003bbc#64 }) (fun b => rfl) ?_
  have hx2V : ∀ b, (V b).regs.read 2#5 = BitVec.ofNat 64 p.iov.length := fun b => by
    rw [hm.lo8 b 2#5 (by decide), hx2 b]
  have hx1V : ∀ b, (V b).regs.read 1#5 = p.iovAt := fun b => by rw [hm.lo8 b 1#5 (by decide), hx1 b]
  have hx3V : ∀ b, (V b).regs.read 3#5 = p.tag.1 := fun b => by rw [hm.lo8 b 3#5 (by decide), hx3 b]
  have hx5V : ∀ b, (V b).regs.read 5#5 = p.cell := fun b => by rw [hm.lo8 b 5#5 (by decide), hx5 b]
  have hadv' : p.adv.length < 2 ^ 64 := hadv64
  by_cases hn : p.iov.length = 0
  · -- no iovec: cbz x2 taken
    have had : 1 < p.adv.length := by omega
    refine stepA 0x1003bbc#64 11196 (.cbz .W64 false (.gpr 2#5) 0x8c#64)
      (fun _ t => { t with pc := t.pc + 0x8c#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) ?_
    · refine exec_cbz_z _ _ _ rfl ?_
      show (((V b).regs.write 19#5 _).write 20#5 _).read 2#5 = 0#64
      rw [rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide), hx2V b, hn]
    -- mov x23, x2
    refine stepA 0x1003c48#64 11336 (.logicalShift .W64 .ORR (.gpr 23#5) .xzr (.gpr 2#5) .LSL 0)
      (fun _ t => { t with regs := t.regs.write 23#5 (t.regs.read 2#5), pc := 0x1003c4c#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide))
      (fun b => by rw [exec_movr _ _ _ rfl rfl]; rfl) ?_
    -- mov x22, x1
    refine stepA 0x1003c4c#64 11340 (.logicalShift .W64 .ORR (.gpr 22#5) .xzr (.gpr 1#5) .LSL 0)
      (fun _ t => { t with regs := t.regs.write 22#5 (t.regs.read 1#5), pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movr _ _ _ rfl rfl) ?_
    -- cmp x20, #2
    refine stepA 0x1003c50#64 11344 (.addSubImm .W64 .SUBS .xzr (.gpr 20#5) 0x002#12 false)
      (fun _ t => { t with
        pstate := (AddWithCarry64 (t.regs.read 20#5) (~~~((0x002#12).zeroExtend 64)) true).snd,
        pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => exec_cmpi _ _ _ rfl) ?_
    -- stp x5, x3, [sp, #96]
    refine stepStp 0x1003c54#64 11348 (.gpr 5#5) (.gpr 3#5) (.Offset .sp 0x60#64)
      (sp3 b2 + BitVec.ofNat 64 96) (fun _ => p.cell) (fun _ => p.tag.1)
      rfl rfl (by decide) (by decide) (fun b => hm.fr.good b) (fun _ => rfl)
      (hne _ (by decide)) (fun b => by unfold checkAddrSPAligned checkRegSPAligned; exact spal b)
      (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_) ?_
    · show ((V b).sp + 0x60#64, none) = _
      rw [hm.fr.sp b]
    · exact rwl b 96 8 (by omega)
    · rw [nf8]; exact rwl b 104 8 (by omega)
    · simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]
      exact hx5V b
    · simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]
      exact hx3V b
    -- b.cc not taken
    refine stepA 0x1003c58#64 11352 (.bCond .CC 0x24#64)
      (fun _ t => { t with pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => ⟨gS b, (hm.fr.good b).2.1, (hm.fr.good b).2.2⟩) (fun _ => rfl) (hne _ (by decide))
      (fun b => ?_) ?_
    · refine exec_bcond_f _ _ _ ?_
      show ConditionHolds .CC (AddWithCarry64 ((((((V b).regs.write 19#5 p.advAt).write 20#5
        (BitVec.ofNat 64 p.adv.length)).write 23#5 _).write 22#5 _).read 20#5)
        (~~~((0x002#12).zeroExtend 64)) true).snd = false
      rw [rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide), rd_same,
        show (0x002#12).zeroExtend 64 = BitVec.ofNat 64 2 from rfl,
        cond_cc _ _ hadv' (by decide), decide_eq_false (by omega)]
    -- b 0x1003d44
    refine stepA 0x1003c5c#64 11356 (.b 0xe8#64)
      (fun _ t => { t with pc := t.pc + 0xe8#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => ⟨gS b, (hm.fr.good b).2.1, (hm.fr.good b).2.2⟩) (fun _ => rfl) (hne _ (by decide))
      (fun b => exec_b _ _) ?_
    refine hcont _ ⟨fun _ => rfl, fun _ => rfl, fun b i h8 h9 h10 h11 h19 h20 h22 h23 => ?_,
      fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    · dsimp only
      simp only [rd_write, h19, h20, h22, h23, ↓reduceIte]
    · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
      exact hx1V b
    · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
      exact hx2V b
  have hlen : 24 * (p.iov.map fun v => v.2.2).length < 2 ^ 64 := by simp only [List.length_map]; omega
  have hpos : 0 < (p.iov.map fun v => v.2.2).length := by simp only [List.length_map]; omega
  have hn0 : BitVec.ofNat 64 p.iov.length ≠ 0#64 := by
    intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at this
    omega
  refine stepA 0x1003bbc#64 11196 (.cbz .W64 false (.gpr 2#5) 0x8c#64)
    (fun _ t => { t with pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) ?_
  · refine exec_cbz_nz _ _ _ rfl ?_
    show (((V b).regs.write 19#5 _).write 20#5 _).read 2#5 ≠ 0#64
    rw [rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide), hx2V b]
    exact hn0
  -- add x9, x2, x2, lsl #1
  refine stepA 0x1003bc0#64 11200 (.addSubShift .W64 .ADD (.gpr 9#5) (.gpr 2#5) (.gpr 2#5) .LSL 1)
    (fun _ t => { t with
      regs := t.regs.write 9#5 (t.regs.read 2#5 + t.regs.read 2#5 <<< 1),
      pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide))
    (fun b => exec_addlsl1 _ _ _ _ rfl rfl rfl) ?_
  -- mov x8, xzr
  refine stepA 0x1003bc4#64 11204 (.logicalShift .W64 .ORR (.gpr 8#5) .xzr .xzr .LSL 0)
    (fun _ t => { t with regs := t.regs.write 8#5 0#64, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide))
    (fun b => exec_movx0 _ _ rfl) ?_
  -- add x10, x1, #0x10
  refine stepA 0x1003bc8#64 11208 (.addSubImm .W64 .ADD (.gpr 10#5) (.gpr 1#5) 0x010#12 false)
    (fun _ t => { t with
      regs := t.regs.write 10#5 (t.regs.read 1#5 + (0x010#12).zeroExtend 64),
      pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide))
    (fun b => exec_addi _ _ _ _ rfl rfl) ?_
  -- lsl x9, x9, #3
  refine stepA 0x1003bcc#64 11212 (.bitfield .W64 .UBFM (.gpr 9#5) (.gpr 9#5) 61 60)
    (fun _ t => { t with regs := t.regs.write 9#5 (t.regs.read 9#5 <<< 3), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide))
    (fun b => exec_lsl3 _ _ _ rfl rfl) ?_
  -- the loop
  refine sum_loop p.iovAt (p.iov.map fun v => v.2.2) hlen hpos (fun b => by rw [hra b]; decide)
    (fun b => hm.fr.good b) (fun _ => rfl) (fun b => ?_) (fun b => ?_) (fun b => ?_) hmem
    (fun R ps hR h8 => ?_)
  · dsimp only
    simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · dsimp only
    simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    rw [hx2V b]
    have := times24 _ hn64
    simpa using this
  · dsimp only
    simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    rw [hx1V b]
    rfl
  -- registers after the loop, against `V`
  refine reach_norm (fun b => { V b with regs := R b, pstate := ps b, pc := 0x1003be0#64 })
    (fun b => rfl) ?_
  have hRV : ∀ b (i : BitVec 5), i ≠ 8#5 → i ≠ 9#5 → i ≠ 10#5 → i ≠ 11#5 → i ≠ 19#5 →
      i ≠ 20#5 → (R b).read i = (V b).regs.read i := by
    intro b i h8 h9 h10 h11 h19 h20
    rw [hR b i h8 h9 h10 h11]
    dsimp only
    simp only [rd_ne _ _ _ _ h8, rd_ne _ _ _ _ h9, rd_ne _ _ _ _ h10, rd_ne _ _ _ _ h19,
      rd_ne _ _ _ _ h20]
  have hR19 : ∀ b, (R b).read 19#5 = p.advAt := fun b => by
    rw [hR b _ (by decide) (by decide) (by decide) (by decide)]
    dsimp only
    simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  have hR20 : ∀ b, (R b).read 20#5 = BitVec.ofNat 64 p.adv.length := fun b => by
    rw [hR b _ (by decide) (by decide) (by decide) (by decide)]
    dsimp only
    simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  have hsum64 : (p.iov.map fun v => v.2.2).sum < 2 ^ 64 := by unfold callLimit at hsum; omega
  -- mov x9, #0x3fffffffc0
  refine stepA 0x1003be0#64 11232 (.logicalImm .W64 .ORR (.gpr 9#5) .xzr 0x0000003fffffffc0#64)
    (fun _ t => { t with regs := t.regs.write 9#5 0x0000003fffffffc0#64, pc := 0x1003be4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide))
    (fun b => by rw [exec_movimm _ _ _ rfl]; rfl) ?_
  -- cmp x8, x9
  refine stepA 0x1003be4#64 11236 (.addSubShift .W64 .SUBS .xzr (.gpr 8#5) (.gpr 9#5) .LSL 0)
    (fun _ t => { t with
      pstate := (AddWithCarry64 (t.regs.read 8#5) (~~~(t.regs.read 9#5)) true).snd,
      pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide))
    (fun b => exec_cmp _ _ _ rfl rfl) ?_
  -- b.cc taken
  refine stepA 0x1003be8#64 11240 (.bCond .CC 0x78#64)
    (fun _ t => { t with pc := t.pc + 0x78#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) ?_
  · rw [exec_bcond]
    dsimp only
    rw [rd_ne _ _ _ _ (show (8#5 : BitVec 5) ≠ 9#5 by decide), h8 b, rd_same,
      show (0x0000003fffffffc0#64 : BitVec 64) = BitVec.ofNat 64 274877906880 from rfl,
      cond_cc _ _ hsum64 (by decide), decide_eq_true (by unfold callLimit at hsum; omega),
      if_pos rfl]
  -- mov x22, x1
  refine stepA 0x1003c60#64 11360 (.logicalShift .W64 .ORR (.gpr 22#5) .xzr (.gpr 1#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 22#5 (t.regs.read 1#5), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movr _ _ _ rfl rfl) ?_
  -- mov x23, x2
  refine stepA 0x1003c64#64 11364 (.logicalShift .W64 .ORR (.gpr 23#5) .xzr (.gpr 2#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 23#5 (t.regs.read 2#5), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movr _ _ _ rfl rfl) ?_
  -- cmp x2, #2
  refine stepA 0x1003c68#64 11368 (.addSubImm .W64 .SUBS .xzr (.gpr 2#5) 0x002#12 false)
    (fun _ t => { t with
      pstate := (AddWithCarry64 (t.regs.read 2#5) (~~~((0x002#12).zeroExtend 64)) true).snd,
      pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => hm.fr.good b) (fun _ => rfl) (hne _ (by decide)) (fun b => exec_cmpi _ _ _ rfl) ?_
  -- stp x5, x3, [sp, #96]
  refine stepStp 0x1003c6c#64 11372 (.gpr 5#5) (.gpr 3#5) (.Offset .sp 0x60#64)
    (sp3 b2 + BitVec.ofNat 64 96) (fun _ => p.cell) (fun _ => p.tag.1)
    rfl rfl (by decide) (by decide) (fun b => hm.fr.good b) (fun _ => rfl)
    (hne _ (by decide)) (fun b => by unfold checkAddrSPAligned checkRegSPAligned; exact spal b) (fun b => ?_)
    (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_) ?_
  · show ((V b).sp + 0x60#64, none) = _
    rw [hm.fr.sp b]
  · exact rwl b 96 8 (by omega)
  · rw [nf8]; exact rwl b 104 8 (by omega)
  · simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]
    rw [hRV b _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hx5V b
  · simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]
    rw [hRV b _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hx3V b
  by_cases h2 : 2 < p.iov.length
  · -- b.hi taken
    refine stepA 0x1003c70#64 11376 (.bCond .HI 0xd4#64)
      (fun _ t => { t with pc := t.pc + 0xd4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      (fun b => ⟨gS b, (hm.fr.good b).2.1, (hm.fr.good b).2.2⟩) (fun _ => rfl) (hne _ (by decide))
      (fun b => ?_) ?_
    · refine exec_bcond_t _ _ _ ?_
      show ConditionHolds .HI (AddWithCarry64 ((R b).read 2#5) (~~~((0x002#12).zeroExtend 64)) true).snd = true
      rw [hRV b _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx2V b,
        show (0x002#12).zeroExtend 64 = BitVec.ofNat 64 2 from rfl,
        cond_hi _ _ (by omega) (by decide), decide_eq_true h2]
    refine hcont _ ⟨fun _ => rfl, fun _ => rfl, fun b i h8 h9 h10 h11 h19 h20 h22 h23 => ?_,
      fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    · dsimp only
      simp only [rd_write, h8, h9, h10, h11, h19, h20, h22, h23, ↓reduceIte]
      exact hRV b i h8 h9 h10 h11 h19 h20
    · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
      exact hR19 b
    · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
      exact hR20 b
    · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
      rw [hRV b _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hx1V b
    · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
      rw [hRV b _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact hx2V b
  have had : 1 < p.adv.length := by omega
  -- b.hi not taken
  refine stepA 0x1003c70#64 11376 (.bCond .HI 0xd4#64)
    (fun _ t => { t with pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨gS b, (hm.fr.good b).2.1, (hm.fr.good b).2.2⟩) (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) ?_
  · refine exec_bcond_f _ _ _ ?_
    show ConditionHolds .HI (AddWithCarry64 ((R b).read 2#5) (~~~((0x002#12).zeroExtend 64)) true).snd = false
    rw [hRV b _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx2V b,
      show (0x002#12).zeroExtend 64 = BitVec.ofNat 64 2 from rfl,
      cond_hi _ _ (by omega) (by decide), decide_eq_false h2]
  -- cmp x20, #1
  refine stepA 0x1003c74#64 11380 (.addSubImm .W64 .SUBS .xzr (.gpr 20#5) 0x001#12 false)
    (fun _ t => { t with
      pstate := (AddWithCarry64 (t.regs.read 20#5) (~~~((0x001#12).zeroExtend 64)) true).snd,
      pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨gS b, (hm.fr.good b).2.1, (hm.fr.good b).2.2⟩) (fun _ => rfl) (hne _ (by decide)) (fun b => exec_cmpi _ _ _ rfl) ?_
  -- b.hi taken
  refine stepA 0x1003c78#64 11384 (.bCond .HI 0xcc#64)
    (fun _ t => { t with pc := t.pc + 0xcc#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨gS b, (hm.fr.good b).2.1, (hm.fr.good b).2.2⟩) (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) ?_
  · refine exec_bcond_t _ _ _ ?_
    show ConditionHolds .HI (AddWithCarry64 ((R b).read 20#5) (~~~((0x001#12).zeroExtend 64)) true).snd = true
    rw [hR20 b, show (0x001#12).zeroExtend 64 = BitVec.ofNat 64 1 from rfl,
      cond_hi _ _ hadv' (by decide), decide_eq_true had]
  refine hcont _ ⟨fun _ => rfl, fun _ => rfl, fun b i h8 h9 h10 h11 h19 h20 h22 h23 => ?_,
    fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  · dsimp only
    simp only [rd_write, h8, h9, h10, h11, h19, h20, h22, h23, ↓reduceIte]
    exact hRV b i h8 h9 h10 h11 h19 h20
  · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    exact hR19 b
  · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    exact hR20 b
  · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    rw [hRV b _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hx1V b
  · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    rw [hRV b _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hx2V b

end Q791.GSealC
end

theorem solution : type_of% @Q791.GSealC.branchC_q853s_oai := @Q791.GSealC.branchC_q853s_oai
