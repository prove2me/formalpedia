-- Prove2me | solution 1 for Q798.Init.init_tail_q853x
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T17:19:00.955815+00:00
-- url     : https://prove2.me/submissions/799f621b-c86a-4a55-959b-0ee7318406e5

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_24.hex_9d.Def_ChachaPolyCt_Calls
import Definitions.hex_5d.hex_be.Def_ChachaPolyCt_ErrQ
import Definitions.hex_f9.hex_17.Def_ChachaPolyCt_Glue
import Definitions.hex_b8.hex_ab.Def_ChachaPolyCt_Heap
import Definitions.hex_11.hex_1a.Def_ChachaPolyCt_Heap_v2
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_c0.hex_8d.Def_Q853X000
import Theorems.hex_c2.hex_a1.Thm_Arm64Ct_fetch_of_codeAt
import Theorems.hex_9e.hex_97.Thm_ChachaPolyCt_Inst_imageLoaded_wrote_offImage
import Theorems.hex_20.hex_6c.Thm_Q789_SealErr_Wrote_refl_q853x
import Theorems.hex_65.hex_94.Thm_Q789_SealErr_Wrote_rwN_q853x
import Theorems.hex_b1.hex_90.Thm_Q789_SealErr_Wrote_then64_q853x
import Theorems.hex_8e.hex_f0.Thm_Q789_SealErr_aligned_of_q853x
import Theorems.hex_13.hex_df.Thm_Q789_SealErr_code_wrote_q853x
import Theorems.hex_b4.hex_d7.Thm_Q789_SealErr_rd_write_q853x
import Theorems.hex_b7.hex_ec.Thm_Q789_SealErr_toNat_add_of_q853x
import Theorems.hex_6c.hex_47.Thm_Q789_code_of_loaded_q853x
import Theorems.hex_af.hex_52.Thm_Q789_stepA_q853x
import Theorems.hex_4c.hex_e3.Thm_Q789_stepStr_q853x

section
-- module Solutions.Q853X.Q789.Fw.Common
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
-- module Solutions.Q853X.Q789.Fw.Mem
/-!
# q771: reads over writes, and what writes keep
-/

open Arm64 ChachaPolyCt

namespace Q789

theorem read8_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).read8 x = if x = a then v else m.read8 x := by
  unfold Mem.read8 Mem.write8
  by_cases h : x = a <;> simp [h]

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

theorem ne_of_off {x a : BitVec 64} {n i : Nat} (h : Off x a n) (hi : i < n) (hn : n ≤ 2 ^ 64) :
    x ≠ a + BitVec.ofNat 64 i := by
  intro e
  (try unfold Off at h); unfold Arm64Ct.Off at h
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

theorem read64_congr {m m' : Memory} {P : BitVec 64 → Prop} (h : ∀ a, P a → m'.read8 a = m.read8 a)
    (x : BitVec 64) (hx : ∀ i, i < 8 → P (x + BitVec.ofNat 64 i)) : m'.read64 x = m.read64 x := by
  unfold Mem.read64
  rw [h _ (hx 0 (by omega)), h (x + 1#64) (hx 1 (by omega)), h (x + 2#64) (hx 2 (by omega)),
    h (x + 3#64) (hx 3 (by omega)), h (x + 4#64) (hx 4 (by omega)),
    h (x + 5#64) (hx 5 (by omega)), h (x + 6#64) (hx 6 (by omega)),
    h (x + 7#64) (hx 7 (by omega))]


theorem read64_write64_apart (m : Memory) (a x v : BitVec 64) (h : Apart x 8 a 8) :
    (m.write64 a v).read64 x = m.read64 x :=
  read64_congr (P := fun y => Off y a 8) (fun y hy => read8_write64_off m a y v hy) x h

end Q789

/-! ## The environment (`EnvOk`) along a frame -/
end

section
-- module Solutions.Q853X.Q789.Fw.Exec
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

theorem Reach.done (hs : ∀ b, CallStop (s₀ b) (S b)) (h : Q S) : Reach k s₀ S Q :=
  fun _ => ⟨fun _ => [], S, fun b => .here (Or.inl (hs b)), hs, ⟨[], rfl, rfl⟩, h⟩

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

theorem clean_read (a : BitVec 64) (n : Nat) : Clean [.memRead a n] := by
  intro e h; simp at h; subst h; rfl

theorem clean_read2 (a b : BitVec 64) (n m : Nat) : Clean [.memRead a n, .memRead b m] := by
  intro e h; simp at h; rcases h with rfl | rfl <;> rfl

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

theorem stepLdr (pcv : BitVec 64) (o : Nat) (w : Width) (sz : MemWidth) (d : BitVec 5)
    (addr : AddrMode) (ea : BitVec 64) (v : Bool → BitVec 64)
    (hdec : decode (word o) = some (.ldr w sz false (.gpr d) addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hd : (d == 31#5) = false)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hal : ∀ b, checkAddrSPAligned (S b) addr = true)
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hr : ∀ b, RwN (S b).mem ea sz.bytes)
    (hv : ∀ b, ldVal w ((S b).mem.readSized sz false ea) = v b)
    (h : Reach k s₀ (fun b => { S b with regs := (S b).regs.write d (v b), pc := pcv + 4#64 }) Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) :
    Reach k s₀ S Q := by
  refine step pcv o _ [.memRead ea sz.bytes]
    (fun b s => { s with regs := s.regs.write d (v b), pc := pcv + 4#64 })
    hdec ha ho h4 (by simp) hg hpc hra (fun b => ?_) (fun b => ?_) (clean_read _ _) h hm
  · rw [exec_ldr (S b) w sz d addr ea (v b) hd (hal b) (hea b) (canRead_rw (hr b)) (hv b), hpc b]
  · exact eff_ldr _ _ w sz _ addr ea (hg b).2.2 (hal b) (by rw [hea b]) (canRead_rw (hr b))

/-- `ldp x_d1, x_d2, [sp], #off`. -/
theorem stepLdpPost (pcv : BitVec 64) (o : Nat) (d1 d2 : BitVec 5) (off sp : BitVec 64)
    (v1 v2 : Bool → BitVec 64)
    (hdec : decode (word o) = some (.ldp .W64 false (.gpr d1) (.gpr d2) (.PostIndex .sp off)))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (h1 : (d1 == 31#5) = false) (h2 : (d2 == 31#5) = false)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hsp : ∀ b, (S b).sp = sp) (hal : ∀ b, (S b).spAligned = true)
    (hr1 : ∀ b, RwN (S b).mem sp 8) (hr2 : ∀ b, RwN (S b).mem (sp + 8#64) 8)
    (hv1 : ∀ b, (S b).mem.read64 sp = v1 b) (hv2 : ∀ b, (S b).mem.read64 (sp + 8#64) = v2 b)
    (h : Reach k s₀ (fun b => { S b with
      regs := ((S b).regs.write d1 (v1 b)).write d2 (v2 b),
      sp := sp + off, pc := pcv + 4#64 }) Q)
    (hup : ∀ b, (sp + off).toNat ≤ (s₀ b).sp.toNat)
    (hm : ¬ InMain pcv := by unfold InMain; decide) :
    Reach k s₀ S Q := by
  refine step pcv o _ [.memRead sp 8, .memRead (sp + 8#64) 8]
    (fun b s => { s with
      regs := (s.regs.write d1 (v1 b)).write d2 (v2 b), sp := sp + off,
      pc := pcv + 4#64 })
    hdec ha ho h4 (by simp) hg hpc hra (fun b => ?_) (fun b => ?_) (clean_read2 _ _ _ _) h hm
    (fun b _ => hup b)
  · have e : evalAddrMode (S b) (.PostIndex .sp off) = (sp, some (.sp, sp + off)) := by
      simp only [evalAddrMode, CpuState.readReg64, hsp b]
    simp only [execInstPure, execLdp, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      hal b, e, MemWidth.bytes, canRead_rw (hr1 b),
      canRead_rw (hr2 b), Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self,
      Mem.readSized, hv1 b, hv2 b, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, h1,
      h2, hpc b]
  · have e : (evalAddrMode (S b) (.PostIndex .sp off)).1 = sp := by
      simp only [evalAddrMode, CpuState.readReg64, hsp b]
    simp only [instEffects, (hg b).2.2, isDitCovered, Bool.and_true, if_true, instEffectsBase,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      hal b, e, pairMemWidth, MemWidth.bytes, canRead_rw (hr1 b), canRead_rw (hr2 b),
      Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

end Q789
end

section
-- module Solutions.Q853X.Q789.SealErrBase
/-!
# q789 seal error path: memory and instruction lemmas

`Wrote` (ported from q771), readable loads, and the execution of the instructions of
`aead_chacha20_poly1305_sealv` / `chacha20_poly1305_sealv` on their error paths.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q789.SealErr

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

/-- The image stays loaded under writes off the image. -/
theorem imageLoaded_wrote {A : BitVec 64 → Prop} {s s' : State} (h : ImageLoaded s)
    (w : Wrote A s.mem s'.mem) (hA : ∀ x, A x → ¬ InImage x) : ImageLoaded s' :=
  ChachaPolyCt.Inst.imageLoaded_wrote_offImage h w hA

/-! ## Readable loads -/

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

/-! ## Instructions -/

/-- `mov wd, wzr`. -/
theorem exec_movwzr (s : State) (d : BitVec 5) (hd : (d == 31#5) = false) :
    execInstPure (.logicalShift .W32 .ORR (.gpr d) .xzr .xzr .LSL 0) s
      = { s with regs := s.regs.write d 0#64, pc := s.pc + 4#64 } := by
  simp [execInstPure, evalLogical, shiftVal, shift32, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd]

theorem exec_ret (s : State) : execInstPure (.ret (.gpr 30#5)) s
    = { s with pc := s.regs.read 30#5 } := by
  simp [execInstPure, CpuState.readReg64, CpuState.setPC]

/-! ## Frame slots -/

end Q789.SealErr
end

section
-- module Solutions.Q853X.Q791.CtxInv
/-!
# M16: the context representation `CInv`

`CInv env q c s`: the 576-byte `EVP_AEAD_CTX` at `q` represents `c` in `s`.

* Always: `q ≠ 0` and the object ends below `2^48` (`q.toNat + 576 ≤ 2^48`), so that every byte
  `q + i` (`i < 576`) is a byte of `CtxObj q` and the representation depends only on the object
  (`frame`). Every caller can supply the bound: `ObjOk` puts the object in a live block and
  `HeapOk_v2.live` keeps live blocks below `2^48`; `new` gets it from `FreshBlock`.
* A cleared context (`c.zeroed = true`, after `EVP_AEAD_CTX_zero`'s `memset(ctx, 0, 576)`): the
  `aead` pointer (the first 8 bytes) is `NULL`. Nothing else is recorded: `zero` must map *every*
  represented `c` (any key, AEAD, tag length) to `{c with zeroed := true}` on the same all-zero
  object, so the cleared form cannot mention the key, the AEAD or the tag length. `NULL` is what
  `cleanup` (`ctx->aead == NULL`: return), `free` (`ctx->aead == NULL`: just `OPENSSL_free`) and
  `aead` (returns `NULL` in both runs) need.
* A live context (`c.zeroed = false`): the `aead` pointer is the static `EVP_AEAD` of `c.aead`
  (`aeadAddr`), the 32 key bytes at `q + 8` are `c.key`, the tag-length byte at `q + 568` is
  `c.tagLen`, and `c.tagLen ≤ 16`. These are exactly the bytes the code reads:
  - the API functions load `ctx->aead` and call through its method table (`init` at +8,
    `cleanup` at +24, `sealv` at +40, `openv_detached` at +48, `get_iv` at +56, `tag_len` at +64,
    all from `.rodata`, `ImageLoaded`); since `aeadAddr c.aead` is determined by the public
    `p.ae`, the loaded pointer and every branch on it agree in the two runs although the object's
    bytes may be secret;
  - `EVP_AEAD_CTX_tag_len` loads the tag-length byte and stores `tag_len + extra_in_len` to the
    public result cell: equal in both runs because the byte is the public `p.tagLen`;
  - the methods (M13/M14 `GluePre`) need the byte to be the public `tagLen ≤ 16`, and the open
    verdict reads `ctxOfBytes p.ae m q = ⟨p.ae, key, tagLen, false⟩ = c`.
  `new`/`init`/`init_with_direction` establish it: `aead_chacha20_poly1305_init` (0x1003a94)
  stores the tag-length byte (`effTagLen`) at +568 and the key at +8..+40 (two `q` stores), the
  API stores `ctx->aead` at +0; nothing else of the object is read later.
  `cleanup` writes `NULL` to `ctx->aead` (the ChaCha20 `cleanup` method is a bare `ret`) and
  its contract asks nothing afterwards.
-/

open Arm64 ChachaPolyCt

namespace Q791.Ctx

theorem toNat_add_ofNat (q : BitVec 64) (i : Nat) (h : q.toNat + i < 2 ^ 64) :
    (q + BitVec.ofNat 64 i).toNat = q.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega),
    Nat.mod_eq_of_lt h]

/-- Every byte `q + i`, `i < 576`, of an object below `2^48` is a byte of `CtxObj q`. -/
theorem ctxObj_add {q : BitVec 64} (h0 : q ≠ 0#64) (hb : q.toNat + ctxSize ≤ 2 ^ 48) {i : Nat}
    (hi : i < ctxSize) : CtxObj q (q + BitVec.ofNat 64 i) := by
  unfold ctxSize at hb hi
  refine ⟨h0, ?_, ?_⟩ <;> rw [toNat_add_ofNat q i (by omega)] <;> (try unfold ctxSize) <;> omega

end Q791.Ctx
end

section
-- module Solutions.Q853X.Q791.CtxApi
/-!
# M16: facts at the entry of an API function on a context object

From `ApiPre`, `ObjOk` and `CtxHolds CInv`: the argument registers, the object's bytes
read-write, the `ctx->aead` pointer (the same in both runs: it is fixed by the public `ae`,
`zeroed`), and the success-path postcondition of a leaf-shaped run (`LeafFin`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.Ctx

open Q789

variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {sh : Shape} {s : State}

/-- The fields of `ApiPre` this file uses. -/
theorem apiPre_parts (hA : ApiPre HInv EInv env p sh s) :
    HInv env p.L p.R p.b p.n p.t s ∧ ArgsAtExcept s sh.args sh.free ∧
      (∀ i : BitVec 5, i.toNat < min 8 sh.args.length → i.toNat ∉ sh.free → ¬ p.sec.regs i) ∧
      ¬ p.sec.regs 30 := by
  obtain ⟨hHI, _, _, _, _, _, _, _, _, hargs, _, _, _, _, _, _, _, _, _, _, _, _, hreg, h30, _,
    _⟩ := hA
  exact ⟨hHI, hargs, hreg, h30⟩

end Q791.Ctx
end

section
-- module Solutions.Q853X.Q791.CtxFin
/-!
# M16: the end of an API function that wrote its stack frame and its object

`RegFin s S' W`: the final states `S'` of runs from `s` that wrote only bytes of `W` (stack below
the entry `sp`, the context object), restored `sp`, `x0` and the callee-saved registers, and
returned to `x30`. From it: `LowEq` with `Secrets.afterCall sec (x0 public) M` for `W ⊆ M`,
`AbiReturn`, `Quiet`, `ImageLoaded`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.Ctx

open Q789 Q789.SealErr

/-- Two 8-byte ranges apart as numbers (below `2^48`) are `Apart`. -/
theorem apart_of_lt {x a : BitVec 64} (hx : x.toNat + 8 ≤ 2 ^ 48) (ha : a.toNat + 8 ≤ 2 ^ 48)
    (h : x.toNat + 8 ≤ a.toNat ∨ a.toNat + 8 ≤ x.toNat) : Apart x 8 a 8 := by
  intro i hi
  (try unfold Off); unfold Arm64Ct.Off
  have e1 : (x + BitVec.ofNat 64 i).toNat = x.toNat + i := toNat_add_of_q853x _ _ (by omega)
  rw [BitVec.toNat_sub, e1]
  rcases h with h | h
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rw [show 2 ^ 64 - a.toNat + (x.toNat + i) = (x.toNat + i - a.toNat) + 2 ^ 64 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

end Q791.Ctx
end

section
-- module Solutions.Q853X.Q791.CtxCleanup
/-!
# M16 `CtxOk.cleanup`: `EVP_AEAD_CTX_cleanup`

```
1005340 ldr x8, [x0]             ; ctx->aead (aeadWord p, the same in both runs)
1005344 cbz x8, 100536c          ; cleared context: return
1005348 stp x29, x30, [sp, #-32]!
100534c ldr x8, [x8, #24]        ; aead->cleanup = 0x1003b00 (.rodata)
1005350 str x19, [sp, #16]
1005354 mov x29, sp
1005358 mov x19, x0
100535c blr x8                   ; 0x1003b00: ret
1005360 str xzr, [x19]           ; ctx->aead = NULL
1005364 ldr x19, [sp, #16]
1005368 ldp x29, x30, [sp], #32
100536c ret
```
Writes only the 32-byte frame below the entry `sp` and the object (`RegFin`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.Ctx

open Q789 Q789.SealErr

theorem spAligned_of' {s : State} (h : s.sp.toNat % 16 = 0) : s.spAligned = true := by
  show (s.sp &&& 0xf#64 == 0#64) = true
  exact aligned_of_q853x _ h

end Q791.Ctx
end

section
-- module Solutions.Q853X.Q791.CtxGetIv
/-!
# M16 `CtxOk.getIv`: `EVP_AEAD_CTX_get_iv`

```
1005f90 ldr x8, [x0]             ; ctx->aead = aeadAddr p.ae
1005f94 ldr x3, [x8, #0x38]      ; aead->get_iv = NULL for both AEADs (.rodata)
1005f98 cbz x3, 1005fa0          ; taken
1005fa0 stp x29, x30, [sp, #-16]!
1005fa4 adrp x3, 0x1000000
1005fa8 add x3, x3, #0x280
1005fac mov w0, #30
1005fb0 mov w1, wzr
1005fb4 mov w2, #66
1005fb8 mov w4, #591
1005fbc mov x29, sp
1005fc0 bl ERR_put_error         ; ErrOk.put, lib 30, reason 66
1005fc4 mov w0, wzr
1005fc8 ldp x29, x30, [sp], #16
1005fcc ret
```
The put is called with the secrets `secG`: `x5`–`x29`, the caller's `x30`/`x31` if secret (the
argument registers `x0`–`x4` hold public constants), the caller's vector registers, the flags, the
caller's secret memory and the stack below the entry `sp`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.Ctx

open Q789 Q789.SealErr

theorem reach_named {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}
    (h : ∀ U, U = S → Reach k s₀ U Q) : Reach k s₀ S Q := h S rfl

end Q791.Ctx
end

section
-- module Solutions.Q853X.Q798.InitBase
/-!
# q798 M16 `init`, `initDir`, `free`, `new`: shared lemmas

## Plan

`EVP_AEAD_CTX_init` (0x1005248), entry `x0 = q`, `x1 = aeadAddr ae`, `x2 = key`, `x3 = len64 key_len`,
`x4 = len64 tag_len`; one return site 0x1001b9c. Every branch is on public values (the AEAD's
`.rodata` slots, `key_len`, `tag_len`), so both runs follow the same path:
```
1005248 stp x29, x30, [sp, #-32]!     ; frame B = sp - 32
100524c ldr x8, [x1, #8]              ; aead->init = 0x1003a94 (.rodata, both AEADs)
1005250 str x19, [sp, #16]
1005254 mov x19, x0
1005258 mov x29, sp
100525c cbz x8, ...                   ; not taken
1005260 ldrb w8, [x1]                 ; aead->key_len = 32 (.rodata, both AEADs)
1005264 cmp x3, x8
1005268 b.ne 10052b0                  ; key_len ≠ 32: path A
100526c str x1, [x19]                 ; ctx->aead = aead (public value)
1005270 ldr x8, [x1, #8]; cbz x8 (not taken); mov x0..x3; blr x8 -> 0x1003a94
 1003a94 cmp x3, #0; mov w8, #16; csel x8, x8, x3, eq   ; x8 = effTagLen tag_len
 1003aa0 cmp x8, #17; b.lo 1003ad8
   path B (effTagLen > 16): stp x29,x30,[sp,#-16]!; nop; adr x3; mov w0,#30; mov w1,wzr;
     mov w2,#117; mov w4,#55; mov x29,sp; bl ERR_put_error (site 0x1003acc);
     mov w0, wzr; ldp; ret -> 100528c cbnz w0 (not taken); b 10052cc
   path C: 1003ad8 cmp x2, #32; b.ne (not taken: x2 = 32); ldp q1, q0, [x1] (the key);
     strb w8, [x0, #0x238]; stur q0, [x0, #0x18]; stur q1, [x0, #8]; mov w0, #1; ret
     -> 100528c cbnz w0 (taken) -> 10052d4
path A: 10052b0 adrp/add x3; mov w0,#30; mov w1,wzr; mov w2,#120; mov w4,#87;
  10052c8 bl ERR_put_error (site 0x10052cc)
10052cc mov w0, wzr; str xzr, [x19]   ; ctx->aead = NULL
10052d4 ldr x19, [sp, #16]; ldp x29, x30, [sp], #32; ret
```
`ok ↔ key_len = 32 ∧ tag_len ≤ 16 ↔ ¬ A ∧ ¬ B`. Writes: the frames (stack below the entry `sp`)
and the object (`GWO`), so the error paths use `errCallPre_ofO` / `apiPost_putO` (the `GWO`
versions of q789's `errCallPre_of` / `apiPost_put`). Success: `apiPost_quietO`, and `CInv` from
the stored bytes (the key is outside the object: `ApiPre`). The final `LowEq` (`FinI`): `x0` the
same constant, `x19`–`x30` restored, `v0`, `v1` (the key) are caller-saved (secret after the call),
written memory is in the frame or the object.

`EVP_AEAD_CTX_init_with_direction` (0x1005370): the same without the `aead->init` null test
before the key-length check; the method call is the same. `free` (0x1005304): cleared context
tail-calls `OPENSSL_free`; otherwise frame, `blr` cleanup (`ret`), `str xzr`, tail call.
`new` (0x1005174): `OPENSSL_malloc(576)`, `memset`, the init logic, `OPENSSL_free` on failure.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q798.Init

open Q789 Q789.SealErr Q791.Ctx

theorem returnSites_ctxInit : returnSites ctxInitAddr = [0x1001b9c#64] := by decide +kernel

/-! ## Instructions -/

/-! ## Flags -/

end Q798.Init
end

section
-- module Solutions.Q853X.Q798.InitKey
/-!
# q798: the method's key store

`aead_chacha20_poly1305_init` loads the 32 key bytes with `ldp q1, q0, [x1]` and stores them with
`stur q0, [x0, #0x18]; stur q1, [x0, #8]` after the tag-length byte (`strb w8, [x0, #0x238]`):
`key_store` reads the 32 bytes at `q + 8` back.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.Init

open Q789 Q789.SealErr Q791.Ctx

/-! ## The contract's pieces, named -/

/-- The object's bound, from `ObjOk` and `HeapOk_v2.live`. -/
theorem obj_bound {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {sh : Shape} {s : State} (hH : HeapOk_v2 prog HInv) (hA : ApiPre HInv EInv env p sh s)
    (hobj : ObjOk p) : p.q.toNat + ctxSize ≤ 2 ^ 48 := by
  obtain ⟨h0, e, he, _, hine⟩ := hobj
  have hl := ((hH.live _ _ _ _ _ _ _ hA.1).2 e he).1
  have h1 := hine p.q ⟨h0, by unfold InRange ctxSize; omega⟩
  unfold InRange at h1
  have hq : p.q.toNat < 2 ^ 48 := by omega
  have h2 := hine (p.q + BitVec.ofNat 64 575) ⟨h0, by
    unfold InRange; rw [toNat_add_of_q853x _ _ (by omega)]; unfold ctxSize; omega⟩
  unfold InRange at h2
  rw [toNat_add_of_q853x _ _ (by omega)] at h2
  unfold ctxSize; omega

end Q798.Init
end

section
-- module Solutions.Q853X.Q798.InitTail
/-!
# q798 `init`: the shared failure tail after an `ERR_put_error`

```
10052cc mov w0, wzr
10052d0 str xzr, [x19]        ; ctx->aead = NULL
10052d4 ldr x19, [sp, #16]
10052d8 ldp x29, x30, [sp], #32
10052dc ret
```
`init_tail`: from the states `T` at `0x10052cc` (both failure paths reach it after their
`ERR_put_error`), the runs reach `InitQ`, given what the paths established before.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q798.Init

open Q789 Q789.SealErr Q791.Ctx

set_option maxHeartbeats 8000000 in
theorem init_tail_q853x_oai {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk_v2 (kernelProgram k) HInv)
    {env : HeapEnv} {p : ApiArgs} {s₁ s₂ : State}
    (hpre : ∀ b, InitPre HInv EInv env p (pair s₁ s₂ b))
    (hlow : LowEq p.sec (pair s₁ s₂ false) (pair s₁ s₂ true))
    (hdec : decide (p.key.2 = 32 ∧ p.k1 ≤ 16) = false)
    {B : BitVec 64} (hB : B = (pair s₁ s₂ false).sp - 32#64)
    {T : Bool → State} {Y : Secrets} {w : Live × List (BitVec 32)}
    (tL : ∀ b, ImageLoaded (T b)) (tR : ∀ b, (T b).status = .Running)
    (tD : ∀ b, (T b).dit = true) (tP : ∀ b, (T b).pc = 0x10052cc#64) (tS : ∀ b, (T b).sp = B)
    (t19 : ∀ b, (T b).regs.read 19#5 = p.q)
    (tK : ∀ b (i : BitVec 5), 20 ≤ i.toNat → i.toNat ≤ 28 →
      (T b).regs.read i = (pair s₁ s₂ b).regs.read i)
    (tV : ∀ b (i : BitVec 5), 8 ≤ i.toNat → i.toNat ≤ 15 →
      ((T b).vregs.read i).extractLsb' 0 64 = ((pair s₁ s₂ b).vregs.read i).extractLsb' 0 64)
    (tM0 : ∀ b, (T b).mem.read64 B = (pair s₁ s₂ b).regs.read 29#5)
    (tM8 : ∀ b, (T b).mem.read64 (B + 8#64) = (pair s₁ s₂ b).regs.read 30#5)
    (tM16 : ∀ b, (T b).mem.read64 (B + 0x10#64) = (pair s₁ s₂ b).regs.read 19#5)
    (tPerm : ∀ b a, (stackBelow p.stackLo (pair s₁ s₂ false).sp a ∨ CtxObj p.q a) →
      (T b).mem.perm a = (pair s₁ s₂ b).mem.perm a ∧
        (T b).mem.vmMeta a = (pair s₁ s₂ b).mem.vmMeta a)
    (hlT : LowEq Y (T false) (T true)) (hY31 : ¬ p.sec.regs 31#5 → ¬ Y.regs 31#5)
    (hYm : ∀ a, Y.mem a → p.sec.mem a ∨ stackBelow p.stackLo (pair s₁ s₂ false).sp a ∨
      CtxObj p.q a)
    (hfin : ∀ b S', Quiet (GWO p (initShape p) (pair s₁ s₂ b)) (T b) S' →
      AbiReturn (pair s₁ s₂ b) S' →
      ApiPost HInv EInv env p (initShape p) [] w (pair s₁ s₂ b) S' ∧ EnvKept (pair s₁ s₂ b) S') :
    Reach k (pair s₁ s₂) T (InitQ HInv EInv env p (pair s₁ s₂)) := by
  have hdit : ∀ b, (pair s₁ s₂ b).dit = true := fun b => (hpre b).2.1
  have hA := fun b => (hpre b).2.2.2.2.1
  have hobj := (hpre false).2.2.2.2.2.1
  have h30v : ∀ b, (pair s₁ s₂ b).regs.read 30 = 0x1001b9c#64 := by
    intro b
    have hm := (hpre b).2.2.2.1
    rw [returnSites_ctxInit] at hm
    simpa using hm
  have hra : ∀ b (x : BitVec 64), 0x1003000 ≤ x.toNat → x ≠ (pair s₁ s₂ b).regs.read 30 := by
    intro b x hx e; rw [h30v b] at e; subst e; simp at hx
  have h0 : p.q ≠ 0#64 := hobj.1
  have hb := obj_bound hH (hA false) hobj
  have hstkOk : ∀ b, StackOk p.stackLo ctxStackNeed (pair s₁ s₂ b) := by
    intro b
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hA b
    exact h
  have h30s : ¬ p.sec.regs 30 := (apiPre_parts (hA false)).2.2.2
  have hlow' := hlow
  obtain ⟨lreg, lvlo, lvhi, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ :=
    hlow'
  have hsp0 := (hstkOk false).1
  have hsp48 := (hstkOk false).2.1
  have hBn : B.toNat + 32 = (pair s₁ s₂ false).sp.toNat := by
    subst hB; rw [BitVec.toNat_sub]; unfold ctxStackNeed at hsp0
    simp only [BitVec.toNat_ofNat]; omega
  have hsp : ∀ b, (pair s₁ s₂ b).sp = B + 32#64 := by
    intro b
    have e0 : (pair s₁ s₂ false).sp = B + 32#64 := by subst hB; bv_omega
    cases b
    · exact e0
    · exact lsp.symm.trans e0
  have hspeq : ∀ b, (pair s₁ s₂ b).sp = (pair s₁ s₂ false).sp := fun b => by rw [hsp b, hsp false]
  have hlo : p.stackLo.toNat + 32736 ≤ B.toNat := by unfold ctxStackNeed at hsp0; omega
  have hal : B.toNat % 16 = 0 := by have := (hpre false).2.2.1; omega
  have alB : (B &&& 0xf#64 == 0#64) = true := aligned_of_q853x _ hal
  have hstk : ∀ b a, stackBelow p.stackLo (pair s₁ s₂ b).sp a → env.others a := by
    intro b a ha
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := hA b
    exact h a ha
  have hlive := fun b => hH.live _ _ _ _ _ _ _ (apiPre_parts (hA b)).1
  have hobjF : ∀ b a, CtxObj p.q a → IsRw (pair s₁ s₂ b).mem a ∧ ¬ env.others a ∧ ¬ InImage a := by
    intro b a ha
    obtain ⟨_, e, he, _, hine⟩ := hobj
    exact ((hlive b).2 e he).2 a (hine a ha)
  have hstkB : ∀ o, o < 32 → stackBelow p.stackLo (pair s₁ s₂ false).sp (B + BitVec.ofNat 64 o) := by
    intro o ho
    unfold stackBelow; rw [toNat_add_of_q853x _ _ (by omega)]; omega
  have hrwS : ∀ b o n, o + n ≤ 32 → RwN (T b).mem (B + BitVec.ofNat 64 o) n := by
    intro b o n h i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs := hstkB (o + i) (by omega)
    have hs' := hs
    rw [show (pair s₁ s₂ false).sp = (pair s₁ s₂ b).sp by rw [hsp b, hsp false]] at hs'
    exact isRw_congr (tPerm b _ (Or.inl hs)) ((hstkOk b).2.2 _ hs').1
  have hqO : ∀ i, i < 8 → CtxObj p.q (p.q + BitVec.ofNat 64 i) := fun i hi =>
    ctxObj_add h0 hb (by unfold ctxSize; omega)
  have hrwQ : ∀ b, RwN (T b).mem p.q 8 := fun b i hi =>
    isRw_congr (tPerm b _ (Or.inr (hqO i hi))) (hobjF b _ (hqO i hi)).1
  have r0 : ∀ b, RwN (T b).mem B 8 := fun b => by simpa using hrwS b 0 8 (by omega)
  have r8 : ∀ b, RwN (T b).mem (B + 8#64) 8 := fun b => hrwS b 8 8 (by omega)
  have r16 : ∀ b, RwN (T b).mem (B + 0x10#64) 8 := fun b => hrwS b 16 8 (by omega)
  -- the stack frame is apart from the object
  have hsep : B.toNat + 32 ≤ p.q.toNat ∨ p.q.toNat + 576 ≤ B.toNat := by
    rcases Nat.lt_or_ge (B.toNat + 31) p.q.toNat with h | h
    · exact Or.inl (by omega)
    rcases Nat.lt_or_ge B.toNat (p.q.toNat + 576) with h' | h'
    · exfalso
      rcases Nat.lt_or_ge B.toNat p.q.toNat with h'' | h''
      · have hq : stackBelow p.stackLo (pair s₁ s₂ false).sp p.q := by
          unfold stackBelow; omega
        exact (hobjF false p.q ⟨h0, by unfold InRange; unfold ctxSize; omega⟩).2.1
          (hstk false _ hq)
      · have hq : stackBelow p.stackLo (pair s₁ s₂ false).sp B := by
          unfold stackBelow; omega
        exact (hobjF false B ⟨h0, by unfold InRange; unfold ctxSize; omega⟩).2.1 (hstk false _ hq)
    · exact Or.inr h'
  have t8 : (B + 8#64).toNat = B.toNat + 8 := toNat_add_of_q853x _ 8 (by omega)
  have t16 : (B + 0x10#64).toNat = B.toNat + 16 := toNat_add_of_q853x _ 16 (by omega)
  have hq8 : p.q.toNat + 8 ≤ 2 ^ 48 := by unfold ctxSize at hb; omega
  have aq16 : Apart (B + 0x10#64) 8 p.q 8 := apart_of_lt (by omega) hq8 (by omega)
  have aq0 : Apart B 8 p.q 8 := apart_of_lt (by omega) hq8 (by omega)
  have aq8 : Apart (B + 8#64) 8 p.q 8 := apart_of_lt (by omega) hq8 (by omega)
  have hInQ : InSet (CtxObj p.q) p.q 8 := hqO
  have wQ : ∀ b, Wrote (CtxObj p.q) (T b).mem ((T b).mem.write64 p.q 0#64) := fun b =>
    (Wrote.refl_q853x _ _).then64_q853x _ hInQ (hrwQ b)
  have hOimg : ∀ a, CtxObj p.q a → ¬ InImage a := fun a h => (hobjF false a h).2.2
  have hgT : ∀ b, Code (T b).mem ∧ (T b).status = .Running ∧ (T b).dit = true := fun b =>
    ⟨code_of_loaded_q853x (tL b), tR b, tD b⟩
  -- mov w0, wzr
  refine stepA_q853x 0x10052cc#64 0x42cc (.logicalShift .W32 .ORR (.gpr 0#5) .xzr .xzr .LSL 0)
    (fun _ t => { t with regs := t.regs.write 0#5 0#64, pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    hgT tP (fun b => hra b _ (by decide)) (fun b => exec_movwzr _ _ rfl) ?_
  -- str xzr, [x19]
  refine stepStr_q853x 0x10052d0#64 0x42d0 .X64 .xzr (.Offset (.gpr 19#5) 0#64) p.q
    (fun _ => 0#64) (by rfl) rfl (by omega) (by omega)
    (fun b => hgT b) (fun b => by show (T b).pc + 4#64 = _; rw [tP b]; rfl)
    (fun b => hra b _ (by decide)) (fun b => rfl) (fun b => ?_) (fun b => hrwQ b)
    (fun b => rfl) ?_
  · simp only [evalAddrMode, CpuState.readReg64]
    rw [show ((19#5 : BitVec 5) == 31#5) = false from rfl, if_neg (by simp)]
    simp (config := { decide := true }) only [rd_write_q853x, ↓reduceIte, t19 b, BitVec.add_zero]
  refine reach_named fun Z hZ => ?_
  have zM : ∀ b, (Z b).mem = (T b).mem.write64 p.q 0#64 := fun b => by subst hZ; rfl
  have zR : ∀ b, (Z b).regs = (T b).regs.write 0#5 0#64 := fun b => by subst hZ; rfl
  have zP : ∀ b, (Z b).pc = 0x10052d4#64 := fun b => by
    subst hZ; rfl
  have zS : ∀ b, (Z b).sp = B := fun b => by subst hZ; exact tS b
  have zF : ∀ b, (Z b).status = .Running ∧ (Z b).dit = true ∧ (Z b).os = (T b).os ∧
      (Z b).tpidrEl0 = (T b).tpidrEl0 ∧ (Z b).fpsr = (T b).fpsr ∧
      (Z b).exclFails = (T b).exclFails ∧ (Z b).vregs = (T b).vregs ∧
      (Z b).pstate = (T b).pstate := fun b => by
    subst hZ; exact ⟨tR b, tD b, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have wZ : ∀ b, Wrote (CtxObj p.q) (T b).mem (Z b).mem := fun b => by rw [zM b]; exact wQ b
  have zC : ∀ b, Code (Z b).mem := fun b => code_wrote_q853x (hgT b).1 (wZ b) hOimg
  have v19 : ∀ b, (Z b).mem.read64 (B + 0x10#64) = (pair s₁ s₂ b).regs.read 19#5 := fun b => by
    rw [zM b, read64_write64_apart _ _ _ _ aq16, tM16 b]
  have v29 : ∀ b, (Z b).mem.read64 B = (pair s₁ s₂ b).regs.read 29#5 := fun b => by
    rw [zM b, read64_write64_apart _ _ _ _ aq0, tM0 b]
  have v30 : ∀ b, (Z b).mem.read64 (B + 8#64) = (pair s₁ s₂ b).regs.read 30#5 := fun b => by
    rw [zM b, read64_write64_apart _ _ _ _ aq8, tM8 b]
  -- ldr x19, [sp, #16]
  refine stepLdr 0x10052d4#64 0x42d4 .W64 .X64 19#5 (.Offset .sp 0x10#64) (B + 0x10#64)
    (fun b => (pair s₁ s₂ b).regs.read 19#5) (by rfl) rfl (by omega) (by omega) rfl
    (fun b => ⟨zC b, (zF b).1, (zF b).2.1⟩) zP
    (fun b => hra b _ (by decide))
    (fun b => by
      simp only [checkAddrSPAligned]
      exact spAligned_of' (by rw [zS b]; exact hal))
    (fun b => by simp only [evalAddrMode, CpuState.readReg64, zS b])
    (fun b => (wZ b).rwN_q853x (r16 b))
    (fun b => by simp only [ldVal, Mem.readSized]; rw [v19 b]) ?_
  -- ldp x29, x30, [sp], #32
  refine stepLdpPost 0x10052d8#64 0x42d8 29#5 30#5 0x20#64 B
    (fun b => (pair s₁ s₂ b).regs.read 29#5) (fun b => (pair s₁ s₂ b).regs.read 30#5)
    (by rfl) rfl (by omega) (by omega) rfl rfl
    (fun b => ⟨zC b, (zF b).1, (zF b).2.1⟩) (fun b => rfl)
    (fun b => hra b _ (by decide)) zS
    (fun b => spAligned_of' (by rw [zS b]; exact hal))
    (fun b => (wZ b).rwN_q853x (r0 b)) (fun b => (wZ b).rwN_q853x (r8 b))
    (fun b => by show (Z b).mem.read64 _ = _; rw [v29 b])
    (fun b => by show (Z b).mem.read64 _ = _; rw [v30 b]) ?_
    (fun b => by rw [hsp b]; exact Nat.le_refl _)
  -- ret
  refine stepA_q853x 0x10052dc#64 0x42dc (.ret (.gpr 30#5))
    (fun _ t => { t with pc := t.regs.read 30#5 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨zC b, (zF b).1, (zF b).2.1⟩) (fun b => rfl)
    (fun b => hra b _ (by decide)) (fun b => exec_ret _) ?_
  refine reach_named fun S' hS' => ?_
  have sM : ∀ b, (S' b).mem = (Z b).mem := fun b => by subst hS'; rfl
  have sS : ∀ b, (S' b).sp = (pair s₁ s₂ b).sp := fun b => by
    subst hS'; show B + 0x20#64 = _; rw [hsp b]
  have sP : ∀ b, (S' b).pc = (pair s₁ s₂ b).regs.read 30#5 := fun b => by
    subst hS'; simp (config := { decide := true }) only [rd_write_q853x, ↓reduceIte]
  have sF : ∀ b, (S' b).status = .Running ∧ (S' b).dit = true ∧ (S' b).os = (T b).os ∧
      (S' b).tpidrEl0 = (T b).tpidrEl0 ∧ (S' b).fpsr = (T b).fpsr ∧
      (S' b).exclFails = (T b).exclFails ∧ (S' b).vregs = (T b).vregs ∧
      (S' b).pstate = (T b).pstate := fun b => by
    subst hS'; exact zF b
  have sR : ∀ b (i : BitVec 5), (S' b).regs.read i = if i = 30#5 then (pair s₁ s₂ b).regs.read 30#5
      else if i = 29#5 then (pair s₁ s₂ b).regs.read 29#5
      else if i = 19#5 then (pair s₁ s₂ b).regs.read 19#5
      else if i = 0#5 then 0#64 else (T b).regs.read i := fun b i => by
    subst hS'; simp only [rd_write_q853x, zR b]
  have s0 : ∀ b, (S' b).regs.read 0#5 = 0#64 := fun b => by
    rw [sR]; simp (config := { decide := true }) only [↓reduceIte]
  have sK : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 30 →
      (S' b).regs.read i = (pair s₁ s₂ b).regs.read i := by
    intro b i h19 h30
    rw [sR]
    by_cases e30 : i = 30#5
    · rw [if_pos e30, e30]
    rw [if_neg e30]
    by_cases e29 : i = 29#5
    · rw [if_pos e29, e29]
    rw [if_neg e29]
    by_cases e19 : i = 19#5
    · rw [if_pos e19, e19]
    rw [if_neg e19, if_neg (by rintro rfl; simp at h19)]
    exact tK b i (by
      rcases Nat.lt_or_ge i.toNat 20 with h | h
      · exfalso; apply e19; bv_omega
      · exact h) (by
      rcases Nat.lt_or_ge i.toNat 29 with h | h
      · omega
      · exfalso
        rcases (by omega : i.toNat = 29 ∨ i.toNat = 30) with e | e
        · apply e29; bv_omega
        · apply e30; bv_omega)
  have s31 : ∀ b, (S' b).regs.read 31#5 = (T b).regs.read 31#5 := fun b => by
    rw [sR]; simp (config := { decide := true }) only [↓reduceIte]
  have wS : ∀ b, Wrote (CtxObj p.q) (T b).mem (S' b).mem := fun b => by rw [sM b]; exact wZ b
  have hq2 : ∀ b, Quiet (GWO p (initShape p) (pair s₁ s₂ b)) (T b) (S' b) := by
    intro b
    refine ⟨fun a ha => ⟨(wS b).perm a, (wS b).vm a, (wS b).rd a fun h => ha (Or.inr h)⟩,
      fun a _ => ⟨(wS b).perm a, (wS b).vm a⟩, (sF b).2.2.1, (sF b).2.2.2.1⟩
  have hret : ∀ b, AbiReturn (pair s₁ s₂ b) (S' b) := fun b =>
    ⟨(sF b).1, sP b, sS b, fun i h1 h2 => sK b i h1 (by omega),
      fun i h1 h2 => by rw [(sF b).2.2.2.2.2.2.1, tV b i h1 h2]⟩
  have hAP := fun b => hfin b (S' b) (hq2 b) (hret b)
  obtain ⟨treg, tvlo, tvhi, tfl, tperm, tvm, tmem, tsp, tpc, ttp, tfpsr, tdit, texcl, tst, tos⟩ :=
    hlT
  refine Reach.done (fun b => Or.inl ⟨(sF b).1, sP b, sS b⟩)
    ⟨fun b => imageLoaded_wrote (s := T b) (tL b) (wS b) hOimg, w, ?_, fun b => ⟨(hAP b).2,
      by rw [(sF b).2.1, hdit b], (hAP b).1, ?_, fun h => by rw [hdec] at h; cases h⟩⟩
  · refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => absurd trivial hi,
      fun h => absurd trivial h, fun a => ?_, fun a => ?_, fun a ha => ?_,
      by rw [sS, sS]; exact lsp, by rw [sP, sP]; exact lreg 30 h30s,
      by rw [(sF false).2.2.2.1, (sF true).2.2.2.1]; exact ttp,
      by rw [(sF false).2.2.2.2.1, (sF true).2.2.2.2.1]; exact tfpsr,
      by rw [(sF false).2.1, (sF true).2.1],
      by rw [(sF false).2.2.2.2.2.1, (sF true).2.2.2.2.2.1]; exact texcl,
      by rw [(sF false).1, (sF true).1],
      by rw [(sF false).2.2.1, (sF true).2.2.1]; exact tos⟩
    · have hs : ¬ p.sec.regs i := fun h => hi (Or.inl h)
      have hlt := i.isLt
      by_cases h0 : i = 0#5
      · subst h0; rw [s0, s0]
      rcases (by omega : i.toNat ≤ 18 ∨ (19 ≤ i.toNat ∧ i.toNat ≤ 30) ∨ i.toNat = 31)
        with h | h | h
      · exact absurd (Or.inr ⟨h, h0⟩) hi
      · rw [sK false i h.1 h.2, sK true i h.1 h.2]; exact lreg i hs
      · have : i = 31#5 := by bv_omega
        subst this
        rw [s31, s31]
        exact treg _ (hY31 hs)
    · have h8 : 8 ≤ i.toNat ∧ i.toNat ≤ 15 := by
        refine Classical.byContradiction fun h => hi (Or.inr h)
      rw [(sF false).2.2.2.2.2.2.1, (sF true).2.2.2.2.2.2.1, tV false i h8.1 h8.2,
        tV true i h8.1 h8.2]
      exact lvlo i (fun h => hi (Or.inl h))
    · rw [(wS false).perm, (wS true).perm]; exact tperm a
    · rw [(wS false).vm, (wS true).vm]; exact tvm a
    · have hnO : ¬ CtxObj p.q a := fun h => ha (Or.inr (Or.inr (Or.inr (Or.inl h))))
      rw [(wS false).rd a hnO, (wS true).rd a hnO]
      refine tmem a fun h => ?_
      rcases hYm a h with h | h | h
      · exact ha (Or.inl h)
      · exact ha (Or.inr (Or.inr (Or.inl h)))
      · exact hnO h
  · rw [hdec]; unfold retInt boolInt
    rw [show (S' b).regs.read 0 = (S' b).regs.read 0#5 from rfl, s0]
    rfl

end Q798.Init
end

theorem solution : type_of% @Q798.Init.init_tail_q853x_oai := @Q798.Init.init_tail_q853x_oai
