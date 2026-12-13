-- Prove2me | solution 1 for Q798.Init.ctx_initDir_q806x
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T17:36:00.89231+00:00
-- url     : https://prove2.me/submissions/a783c459-b29a-4989-9da0-d0388026d752

import Definitions.hex_f9.hex_17.Def_ChachaPolyCt_Glue
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_5c.hex_3b.Def_Q806X000
import Theorems.hex_99.hex_f3.Thm_Q789_SealErr_Wrote_refl_q806x
import Theorems.hex_53.hex_17.Thm_Q789_SealErr_Wrote_rwN_q806x
import Theorems.hex_62.hex_2e.Thm_Q789_SealErr_Wrote_then64_q806x
import Theorems.hex_00.hex_87.Thm_Q789_SealErr_aligned_of_q806x
import Theorems.hex_e7.hex_8e.Thm_Q789_SealErr_code_wrote_q806x
import Theorems.hex_34.hex_68.Thm_Q789_SealErr_exec_addfromsp_q806x
import Theorems.hex_c0.hex_fb.Thm_Q789_SealErr_exec_bl_q806x
import Theorems.hex_e1.hex_9f.Thm_Q789_SealErr_exec_movz32_q806x
import Theorems.hex_c2.hex_34.Thm_Q789_SealErr_rd_write_q806x
import Theorems.hex_8e.hex_fb.Thm_Q789_SealErr_toNat_add_of_q806x
import Theorems.hex_40.hex_46.Thm_Q789_code_of_loaded_q806x
import Theorems.hex_72.hex_a5.Thm_Q789_stepA_q806x
import Theorems.hex_f1.hex_26.Thm_Q789_stepStpPre_q806x
import Theorems.hex_e7.hex_08.Thm_Q789_stepStr_q806x
import Theorems.hex_51.hex_36.Thm_Q791_Ctx_exec_movr0_q806x

section
-- module Solutions.Q806X.Q789.Compose
/-!
# M13, M14 (and M16's method calls): `ApiPost` from the callees' posts, session-13 bundles (q789)

Port of q780's `Solutions/Q780/Compose.lean` to the shared environment. The glue's run, entered at
`s₀` with `ApiPre`, is its own instructions and leaf calls (bytes change only in its write set `GW`:
the stack below the entry `sp`, the outputs and the cells; no mapping, no OS state, no thread
pointer: `Quiet`), with at most one `ERR_put_error` (`ErrCallPost` and the `EnvKept` of its
`CtCallOut`). q780 needed three repair hypotheses (C: the put keeps its own blocks' mappings,
D: `errno` in `others`, E: `others` off `libc`). Here none: the session-13 bundles give them.
Results: `apiPost_quiet`, `apiPost_put` (with `ObjKept`), `errCallPre_of`, and `envKept` of both
paths.
-/

open Arm64 ChachaPolyCt

namespace Q789

/-! ## Layout facts -/

theorem errStatic_image {a : BitVec 64} (h : ErrStatic a) : InImage a := by
  simp only [ErrStatic, InRange, InImage, bsslThreadLocalAddr, muslTsdAddr, tdTsdAddr,
    tdTsdUsedAddr, BitVec.toNat_ofNat] at *; omega

theorem heapStatic_image {a : BitVec 64} (h : HeapStatic a) : InImage a := by
  simp only [HeapStatic, InRange, InImage, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr,
    BitVec.toNat_ofNat] at *; omega

theorem errno_image {a : BitVec 64} (h : InErrno a) : InImage a := by
  simp only [InErrno, InRange, InImage, errnoAddr, BitVec.toNat_ofNat] at *; omega

theorem frozen_image {a : BitVec 64} (h : FrozenStatic a) : InImage a := by
  simp only [FrozenStatic, InGot, InThreadDesc, InErrno, InVmlock, InRange, InImage, gotAddr, gotLen,
    libcAddr, vmlockAddr, threadDescAddr, errnoAddr, tdTsdAddr, tdTsdUsedAddr, BitVec.toNat_ofNat] at *; omega

theorem inLive_append {L N : Live} {a : BitVec 64} : InLive (L ++ N) a ↔ InLive L a ∨ InLive N a := by
  unfold InLive; simp [List.mem_append, or_and_right, exists_or]

theorem metaReadable_of_vmMeta {m m' : Memory} {a : BitVec 64} (h : m'.vmMeta a = m.vmMeta a) :
    m'.metaReadable a = m.metaReadable a := by
  unfold Mem.vmMeta at h; unfold Mem.metaReadable
  split <;> split <;> simp_all

theorem isRw_of_kept {m m' : Memory} {a : BitVec 64} (hp : m'.perm a = m.perm a)
    (hv : m'.vmMeta a = m.vmMeta a) (h : IsRw m a) : IsRw m' a :=
  ⟨hp ▸ h.1, (metaReadable_of_vmMeta hv) ▸ h.2⟩

theorem pairwise_ne {α : Type} {R : α → α → Prop} : ∀ {L : List α}, L.Pairwise R →
    ∀ {e f : α}, e ∈ L → f ∈ L → e ≠ f → R e f ∨ R f e
  | [], _, _, _, he, _, _ => absurd he List.not_mem_nil
  | x :: xs, h, e, f, he, hf, hne => by
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.1 he with rfl | he' <;> rcases List.mem_cons.1 hf with rfl | hf'
    · exact absurd rfl hne
    · exact Or.inl (h.1 f hf')
    · exact Or.inr (h.1 e he')
    · exact pairwise_ne h.2 he' hf' hne

/-! ## Quiet segments -/

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {sh : Shape} {s₀ : State}

/-- What the write set avoids under `ApiPre`: it lies in caller memory (`others` or a live block),
off the queue's blocks and off the image. -/
theorem gw_facts (hH : HeapOk prog HInv) (hpre : ApiPre HInv EInv env p sh s₀)
    {a : BitVec 64} (ha : GW p sh s₀ a) :
    (env.others a ∨ InLive p.L a) ∧ ¬ InLive p.O a ∧ ¬ InImage a := by
  obtain ⟨hHI, _, hOL, _, _, _, _, _, _, _, _, _, _, hbuf, _, _, _, _, _, _, _, _, _, _, _,
    hstk⟩ := hpre
  have hlive := (hH.live _ _ _ _ _ _ _ hHI).2
  have notO_of_others : env.others a → ¬ InLive p.O a := by
    rintro ho ⟨e, he, hin⟩
    exact ((hlive e (hOL e he)).2 a hin).2.1 ho
  rcases ha with hs | ⟨x, hx, hin⟩
  · have ho := hstk a hs
    exact ⟨Or.inl ho, notO_of_others ho, env.others_offImage a ho⟩
  · have hxall : x ∈ sh.all := by
      unfold Shape.all; simp only [List.mem_append] at hx ⊢; rcases hx with h | h <;> simp [h]
    obtain ⟨hcm, _⟩ := hbuf x hxall a hin
    rcases hcm with ⟨⟨e, he, hine⟩, hnO⟩ | ho
    · exact ⟨Or.inr ⟨e, he, hine⟩, hnO, ((hlive e he).2 a hine).2.2⟩
    · exact ⟨Or.inl ho, notO_of_others ho, env.others_offImage a ho⟩

theorem heapCallFp_of_gw {a : BitVec 64} (ha : GW p sh s₀ a) :
    HeapCallFp env p.L p.stackLo s₀ (fun a => ErrStatic a ∨ InLive p.O a ∨ CtxObj p.q a ∨
      ∃ x ∈ sh.outs ++ sh.cells.map cellBuf, InBuf x a) a := by
  rcases ha with h | h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))

theorem envKept_trans {s₀ s₁ s₂ : State} (h₁ : EnvKept s₀ s₁) (h₂ : EnvKept s₁ s₂) :
    EnvKept s₀ s₂ :=
  ⟨by rw [h₂.1, h₁.1], fun a ha => ⟨by rw [(h₂.2.1 a ha).1, (h₁.2.1 a ha).1],
    by rw [(h₂.2.1 a ha).2, (h₁.2.1 a ha).2]⟩, fun a ha => by rw [h₂.2.2 a ha, h₁.2.2 a ha]⟩

end
end Q789
end

section
-- module Solutions.Q806X.Q789.Fw.Common
/-!
# q771: determinism, runs, instruction fetch (copied from q770)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q789

theorem step_det (k : State → State) {s t u : State}
    (h1 : Step (kernelProgram k) s t) (h2 : Step (kernelProgram k) s u) : t = u := by
  cases h1 with
  | exec _ f1 n1 =>
    cases h2 with
    | exec _ f2 _ => rw [f1] at f2; cases f2; rfl
    | exec_svc _ f2 _ => rw [f1] at f2; cases f2; exact absurd rfl n1
    | halt_unmapped _ f2 => rw [f1] at f2; cases f2
  | exec_svc _ f1 v1 =>
    cases h2 with
    | exec _ f2 n2 => rw [f1] at f2; cases f2; exact absurd rfl n2
    | exec_svc _ _ v2 =>
      obtain ⟨r1, a1, e1⟩ := v1
      obtain ⟨r2, a2, e2⟩ := v2
      have a1' : r1 = k s := a1
      have a2' : r2 = k s := a2
      rw [e1, e2, a1', a2']
    | halt_unmapped _ f2 => rw [f1] at f2; cases f2
  | halt_unmapped _ f1 =>
    cases h2 with
    | exec _ f2 _ => rw [f1] at f2; cases f2
    | exec_svc _ f2 _ => rw [f1] at f2; cases f2
    | halt_unmapped _ _ => rfl

theorem runTo_det (k : State → State) {stop : State → Prop} {s t u : State} {a b : List Effect}
    (h1 : RunTo (kernelProgram k) stop s t a) (h2 : RunTo (kernelProgram k) stop s u b) :
    t = u ∧ a = b := by
  induction h1 generalizing u b with
  | here h =>
    cases h2 with
    | here _ => exact ⟨rfl, rfl⟩
    | step hc _ _ => exact absurd h hc
  | step hc hs _ ih =>
    cases h2 with
    | here h => exact absurd h hc
    | step _ hs' hr' =>
      cases step_det k hs hs'
      obtain ⟨e1, e2⟩ := ih hr'
      exact ⟨e1, by rw [e2]⟩

theorem step_running {prog : Program} {s t : State} (h : Step prog s t) : s.status = .Running := by
  cases h <;> assumption

theorem reaches_of_runTo (k : State → State) {stop : State → Prop} {s t : State} {a : List Effect}
    (h : RunTo (kernelProgram k) stop s t a) (tr : List Effect) :
    StepReachesTrace (kernelProgram k) (fun s _ => stop s) s tr := by
  induction h generalizing tr with
  | here h => exact .here h
  | step _ hs _ ih =>
    refine .step (step_running hs) ⟨_, hs⟩ (fun s' hs' => ?_)
    cases step_det k hs hs'
    exact ih _

theorem ctRun_of_runs (k : State → State) {entry : BitVec 64} {stop : State → State → Prop}
    {P W : Type} {Pre : P → State → Prop} {secIn : P → Secrets}
    {secOut : P → W → State → State → Secrets} {Post : P → W → State → State → Prop}
    (H : ∀ p s₁ s₂, s₁.pc = entry → s₁.status = .Running → ImageLoaded s₁ → ImageLoaded s₂ →
      ¬ stop s₁ s₁ → ¬ stop s₂ s₂ → Pre p s₁ → Pre p s₂ → LowEq (secIn p) s₁ s₂ →
      ∃ s₁' s₂' tr₁ tr₂, RunTo (kernelProgram k) (stop s₁) s₁ s₁' tr₁ ∧
        RunTo (kernelProgram k) (stop s₂) s₂ s₂' tr₂ ∧ ctTraceEquiv tr₁ tr₂ ∧
        ImageLoaded s₁' ∧ ImageLoaded s₂' ∧
        ∃ w, LowEq (secOut p w s₁ s₁') s₁' s₂' ∧ Post p w s₁ s₁' ∧ Post p w s₂ s₂') :
    CtRun (kernelProgram k) entry stop Pre secIn secOut Post := by
  intro p s₁ s₂ h1 h2 h3 h4 h5 h6 h7 h8 h9
  obtain ⟨s₁', s₂', tr₁, tr₂, r1, r2, ht, i1, i2, rest⟩ := H p s₁ s₂ h1 h2 h3 h4 h5 h6 h7 h8 h9
  refine ⟨reaches_of_runTo k r1 [], ?_⟩
  intro t₁ t₂ a₁ a₂ q1 q2
  obtain ⟨e1, e2⟩ := runTo_det k r1 q1
  obtain ⟨e3, e4⟩ := runTo_det k r2 q2
  subst e1; subst e2; subst e3; subst e4
  exact ⟨ht, i1, i2, rest⟩

/-! ## Instruction fetch from `ImageLoaded` -/

theorem len_fileBytes (o n : Nat) : (fileBytes o n).length = n := by
  simp [fileBytes]

theorem getD_fileBytes (o n i : Nat) (h : i < n) :
    (fileBytes o n).getD i 0#8 = scriptElfAt (o + i) := by
  unfold fileBytes
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
  rfl

theorem fetch (prog : Program) {m : Memory} (hc : Code m) (a : BitVec 64) (o : Nat)
    (ha : a = BitVec.ofNat 64 (0x1001000 + o)) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) :
    prog.fetchMem m a = decode (word o) := by
  have e : a.toNat = 0x1001000 + o := by rw [ha, BitVec.toNat_ofNat]; omega
  have key : ∀ j, j < 4 → m.perm (a + BitVec.ofNat 64 j) = some ⟨true, false, true⟩ ∧
      m.read8 (a + BitVec.ofNat 64 j) = scriptElfAt (o + j) := by
    intro j hj
    have := hc (o + j) (by omega)
    have e' : a + BitVec.ofNat 64 j = 0x1001000#64 + BitVec.ofNat 64 (o + j) := by
      rw [ha, BitVec.ofNat_add, BitVec.ofNat_add, BitVec.add_assoc]
    rw [e']; exact this
  have k0 := key 0 (by omega)
  have k1 := key 1 (by omega)
  have k2 := key 2 (by omega)
  have k3 := key 3 (by omega)
  have e0 : a + BitVec.ofNat 64 0 = a := BitVec.add_zero _
  rw [e0, Nat.add_zero] at k0
  have a1 : a + 1#64 = a + BitVec.ofNat 64 1 := rfl
  have a2 : a + 1#64 + 1#64 = a + BitVec.ofNat 64 2 := by rw [BitVec.add_assoc]; rfl
  have a3 : a + BitVec.ofNat 64 2 + 1#64 = a + BitVec.ofNat 64 3 := by rw [BitVec.add_assoc]; rfl
  have hexec : m.canExec a 4 = true := by
    unfold Mem.canExec
    simp only [Mem.allPerm, a2, a3]
    rw [a1, k0.1, k1.1, k2.1, k3.1]
    rfl
  have hread : m.read32 a = word o := by
    unfold Mem.read32 word
    simp only []
    rw [e0]
    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
      show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl,
      show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, k0.2, k1.2, k2.2, k3.2]
  unfold CpuProgram.fetchMem
  rw [e, if_neg (by omega), hexec, hread]
  rfl

end Q789
end

section
-- module Solutions.Q806X.Q789.Fw.Compose
/-!
# q771: composing an inner call, and the missing clause

`CtCall` gives a run of the callee to its own first return `CallStop t`. A caller entered at `s₀`
needs the same states to be no `CallStop s₀`. `CtCall` says nothing about the callee's intermediate
states, so this does not follow from `HeapOk`. `Below prog t` is the clause that is missing: the
callee never raises `sp` above its entry value before it returns. With it, an inner call composes
(`call_compose`) whenever the caller has a non-empty frame.
-/

open Arm64 ChachaPolyCt

namespace Q789

theorem runTo_compose {prog : Program} {stopIn stopOut : State → Prop} {t u v : State}
    {a b : List Effect}
    (h1 : RunTo prog stopIn t u a) (hne : ∀ w, ¬ stopIn w → w.status = .Running → ¬ stopOut w)
    (h2 : RunTo prog stopOut u v b) : RunTo prog stopOut t v (a ++ b) := by
  induction h1 with
  | here _ => exact h2
  | step hc hs _ ih =>
    rw [List.append_assoc]
    exact .step (hne _ hc (step_running hs)) hs (ih h2)

end Q789
end

section
-- module Solutions.Q806X.Q789.Fw.Mem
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

theorem add_ofNat_ne (a : BitVec 64) {i j : Nat} (hi : i < 2 ^ 64) (hj : j < 2 ^ 64)
    (h : i ≠ j) : a + BitVec.ofNat 64 i ≠ a + BitVec.ofNat 64 j := by
  intro e
  have e' := (BitVec.add_right_inj a).mp e
  have := congrArg BitVec.toNat e'
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this
  exact h this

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

/-- `vmlock` lies in the image. -/
theorem inImage_of_inVmlock {a : BitVec 64} (h : InVmlock a) : InImage a := by
  simp only [InVmlock, InRange, vmlockAddr, InImage, BitVec.toNat_ofNat] at h ⊢
  omega

/-- `EnvOk` transfers to a state with the same thread pointer, that keeps the image's writable
bytes read-write and the bytes of `vmlock`. -/
theorem envOk_of {s s' : State} (h : EnvOk s) (tp : s'.tpidrEl0 = s.tpidrEl0)
    (rw : ∀ a, InWritableImage a → IsRw s.mem a → IsRw s'.mem a)
    (vm : ∀ a, InVmlock a → s'.mem.read8 a = s.mem.read8 a) : EnvOk s' :=
  ⟨tp.trans h.1, fun a ha => rw a ha (h.2.1 a ha), fun a ha => (vm a ha).trans (h.2.2 a ha)⟩
end

section
-- module Solutions.Q806X.Q789.Fw.Exec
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

/-- A run to `NStop` that ends at the call's return is a run to `CallStop`. -/
theorem runTo_callStop_of_nstop {prog : Program} {t u v : State} {tr : List Effect}
    (h : RunTo prog (NStop t) u v tr) (hv : CallStop t v) : RunTo prog (CallStop t) u v tr := by
  induction h with
  | here _ => exact .here hv
  | step hc hs _ ih => exact .step (fun h => hc (Or.inl h)) hs (ih hv)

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

theorem ctTraceEquiv_append {a b c d : List Effect} (h1 : ctTraceEquiv a b)
    (h2 : ctTraceEquiv c d) : ctTraceEquiv (a ++ c) (b ++ d) := by
  obtain ⟨t, ha, hb⟩ := h1
  obtain ⟨u, hc, hd⟩ := h2
  have app : ∀ x y t u, ctTrace? x = some t → ctTrace? y = some u →
      ctTrace? (x ++ y) = some (t ++ u) := by
    intro x y t u h1 h2
    unfold ctTrace? at *
    rw [List.mapM_append, h1, h2]; rfl
  exact ⟨t ++ u, app _ _ _ _ ha hc, app _ _ _ _ hb hd⟩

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

theorem clean_write (a : BitVec 64) (n : Nat) : Clean [.memWrite a n] := by
  intro e h; simp at h; subst h; rfl

theorem clean_read2 (a b : BitVec 64) (n m : Nat) : Clean [.memRead a n, .memRead b m] := by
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
-- module Solutions.Q806X.Q789.Fw.Nest
/-!
# q782: both conjuncts of `CtCallOut` from runs to `NStop`

A call proof gives, for two admissible entry states, runs to `NStop` (the stop of `StaysNested`)
that end at the call's return. Then the `CtRun` conjunct holds (the runs are runs to `CallStop`),
and so does `StaysNested` (take both entry states equal; by determinism the run to `CallStop` is
that run).
-/

open Arm64 ChachaPolyCt

namespace Q789

theorem lowEq_refl (S : Secrets) (s : State) : LowEq S s s :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

theorem runTo_stop {prog : Program} {stop : State → Prop} {s v : State} {tr : List Effect}
    (h : RunTo prog stop s v tr) : stop v := by
  induction h with
  | here h => exact h
  | step _ _ _ ih => exact ih

/-- An inner call's run that stays nested (from `StaysNested`), then the caller's run from its
return: one run of the caller to `NStop`, the caller having a non-empty frame. -/
theorem nstop_compose {prog : Program} {s₀ t u v : State} {a b : List Effect}
    (h1 : RunTo prog (NStop t) t u a) (hframe : t.sp.toNat < s₀.sp.toNat)
    (h2 : RunTo prog (NStop s₀) u v b) : RunTo prog (NStop s₀) t v (a ++ b) := by
  refine runTo_compose h1 (fun w hw hr hs => ?_) h2
  unfold NStop at hs hw
  apply hw
  rcases hs with (⟨-, -, hsp⟩ | ⟨c, h⟩ | ⟨c, h⟩) | hlt | hm
  · exact Or.inr (Or.inl (by rw [hsp]; exact hframe))
  · rw [hr] at h; cases h
  · rw [hr] at h; cases h
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr hm)

theorem ctCallOut_of_nruns (k : State → State) {entry : BitVec 64} {P W : Type}
    {Pre : P → State → Prop} {secIn : P → Secrets}
    {secOut : P → W → State → State → Secrets} {Post : P → W → State → State → Prop}
    (H : ∀ p s₁ s₂, s₁.pc = entry → s₁.status = .Running → ImageLoaded s₁ → ImageLoaded s₂ →
      ¬ CallStop s₁ s₁ → ¬ CallStop s₂ s₂ →
      (EnvOk s₁ ∧ s₁.dit = true ∧ s₁.sp.toNat % 16 = 0 ∧ s₁.regs.read 30 ∈ returnSites entry ∧
        Pre p s₁) →
      (EnvOk s₂ ∧ s₂.dit = true ∧ s₂.sp.toNat % 16 = 0 ∧ s₂.regs.read 30 ∈ returnSites entry ∧
        Pre p s₂) →
      LowEq (secIn p) s₁ s₂ →
      ∃ s₁' s₂' tr₁ tr₂, RunTo (kernelProgram k) (NStop s₁) s₁ s₁' tr₁ ∧
        RunTo (kernelProgram k) (NStop s₂) s₂ s₂' tr₂ ∧ CallStop s₁ s₁' ∧ CallStop s₂ s₂' ∧
        ctTraceEquiv tr₁ tr₂ ∧ ImageLoaded s₁' ∧ ImageLoaded s₂' ∧
        ∃ w, LowEq (secOut p w s₁ s₁') s₁' s₂' ∧
          (EnvKept s₁ s₁' ∧ s₁'.dit = s₁.dit ∧ Post p w s₁ s₁') ∧
          (EnvKept s₂ s₂' ∧ s₂'.dit = s₂.dit ∧ Post p w s₂ s₂')) :
    CtCallOut (kernelProgram k) entry Pre secIn secOut Post := by
  refine ⟨ctRun_of_runs k fun p s₁ s₂ h1 h2 h3 h4 h5 h6 h7 h8 h9 => ?_, fun p s h1 h2 h3 h5 h7 => ?_⟩
  · obtain ⟨s₁', s₂', tr₁, tr₂, r1, r2, c1, c2, rest⟩ := H p s₁ s₂ h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact ⟨s₁', s₂', tr₁, tr₂, runTo_callStop_of_nstop r1 c1, runTo_callStop_of_nstop r2 c2, rest⟩
  · obtain ⟨s', -, tr', -, r1, -, c1, -⟩ :=
      H p s s h1 h2 h3 h3 h5 h5 h7 h7 (lowEq_refl _ s)
    intro v tr hv
    obtain ⟨e1, e2⟩ := runTo_det k (runTo_callStop_of_nstop r1 c1) hv
    subst e1; subst e2
    exact r1

end Q789
end

section
-- module Solutions.Q806X.Q789.Fw.Call
/-!
# q784: a whole inner call inside the lockstep runs

`Q771.Reach` (since q784) relates the two runs' traces by `ctTraceEquiv`, so a callee that meets a
`CtCallOut` contract can be stepped over in one go: both runs enter it at the same public
parameter, and continue from its two stop states, which agree outside the callee's output secrets.
-/

open Arm64 ChachaPolyCt

namespace Q789

theorem runTo_of_reaches {prog : Program} {stop : State → Prop} {s : State} {tr : List Effect}
    (h : StepReachesTrace prog (fun s _ => stop s) s tr) :
    ∃ t a, RunTo prog stop s t a := by
  induction h with
  | here h => exact ⟨_, _, .here h⟩
  | @step s _ _ hp _ ih =>
    by_cases c : stop s
    · exact ⟨_, _, .here c⟩
    obtain ⟨s', hs⟩ := hp
    obtain ⟨t, a, r⟩ := ih s' hs
    exact ⟨t, _, .step c hs r⟩

/-- q789: `Q784.reach_call` for the session-13 `CtCallOut` (`EnvOk` at entry, `EnvKept` at the
stop). -/
theorem reach_call {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}
    {entry : BitVec 64} {P W : Type} {Pre : P → State → Prop} {secIn : P → Secrets}
    {secOut : P → W → State → State → Secrets} {Post : P → W → State → State → Prop}
    (hc : CtCallOut (kernelProgram k) entry Pre secIn secOut Post) (p : P)
    (hpc : ∀ b, (S b).pc = entry) (hrun : ∀ b, (S b).status = .Running)
    (hil : ∀ b, ImageLoaded (S b)) (hnot : ∀ b, ¬ CallStop (S b) (S b))
    (hpre : ∀ b, EnvOk (S b) ∧ (S b).dit = true ∧ (S b).sp.toNat % 16 = 0 ∧
      (S b).regs.read 30 ∈ returnSites entry ∧ Pre p (S b))
    (hlow : LowEq (secIn p) (S false) (S true))
    (hframe : ∀ b, (S b).sp.toNat < (s₀ b).sp.toNat)
    (hpostRun : ∀ b w s', Post p w (S b) s' → s'.status = .Running)
    (h : ∀ (T : Bool → State) (w : W), (∀ b, CallStop (S b) (T b)) → (∀ b, ImageLoaded (T b)) →
      LowEq (secOut p w (S false) (T false)) (T false) (T true) →
      (∀ b, EnvKept (S b) (T b) ∧ (T b).dit = (S b).dit ∧ Post p w (S b) (T b)) →
      Reach k s₀ T Q) :
    Reach k s₀ S Q := by
  intro _
  have run : ∀ b, ∃ t a, RunTo (kernelProgram k) (CallStop (S b)) (S b) t a := by
    intro b
    have := (hc.1 p (S b) (S b) (hpc b) (hrun b) (hil b) (hil b) (hnot b) (hnot b) (hpre b)
      (hpre b) (lowEq_refl _ _)).1
    exact runTo_of_reaches this
  obtain ⟨t1, a1, r1⟩ := run false
  obtain ⟨t2, a2, r2⟩ := run true
  obtain ⟨heq, il1, il2, w, hlw, hp1, hp2⟩ :=
    (hc.1 p (S false) (S true) (hpc false) (hrun false) (hil false) (hil true) (hnot false)
      (hnot true) (hpre false) (hpre true) hlow).2 t1 t2 a1 a2 r1 r2
  obtain ⟨T, hT⟩ : ∃ T : Bool → State, T = fun b => bif b then t2 else t1 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : Bool → List Effect, A = fun b => bif b then a2 else a1 := ⟨_, rfl⟩
  have rT : ∀ b, RunTo (kernelProgram k) (CallStop (S b)) (S b) (T b) (A b) := by
    intro b; cases b
    · rw [hT, hA]; exact r1
    · rw [hT, hA]; exact r2
  have pT : ∀ b, EnvKept (S b) (T b) ∧ (T b).dit = (S b).dit ∧ Post p w (S b) (T b) := by
    intro b; cases b
    · rw [hT]; exact hp1
    · rw [hT]; exact hp2
  have cT : ∀ b, CallStop (S b) (T b) := fun b => runTo_stop (rT b)
  have spT : ∀ b, (T b).sp = (S b).sp := by
    intro b
    rcases cT b with ⟨-, -, e⟩ | ⟨c, e⟩ | ⟨c, e⟩
    · exact e
    · rw [hpostRun b w _ (pT b).2.2] at e; cases e
    · rw [hpostRun b w _ (pT b).2.2] at e; cases e
  have ilT : ∀ b, ImageLoaded (T b) := by
    intro b; cases b
    · rw [hT]; exact il1
    · rw [hT]; exact il2
  have lT : LowEq (secOut p w (S false) (T false)) (T false) (T true) := by
    rw [hT]; exact hlw
  obtain ⟨tr, S', hr, hcs, he, hq⟩ := h T w cT ilT lT pT
    (fun b => by rw [spT b]; exact Nat.le_of_lt (hframe b))
  have nest : ∀ b, RunTo (kernelProgram k) (NStop (S b)) (S b) (T b) (A b) := by
    intro b
    exact (hc.2 p (S b) (hpc b) (hrun b) (hil b) (hnot b) (hpre b)) _ _ (rT b)
  refine ⟨fun b => A b ++ tr b, S', fun b => nstop_compose (nest b) (hframe b) (hr b), hcs, ?_, hq⟩
  have e1 : A false = a1 := by rw [hA]; rfl
  have e2 : A true = a2 := by rw [hA]; rfl
  show ctTraceEquiv (A false ++ tr false) (A true ++ tr true)
  rw [e1, e2]
  exact ctTraceEquiv_append heq he

end Q789
end

section
-- module Solutions.Q806X.Q789.SealErrBase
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

theorem isReadable_congr {m m' : Memory} {a : BitVec 64}
    (h : m'.perm a = m.perm a ∧ m'.vmMeta a = m.vmMeta a) (hm : IsReadable m a) :
    IsReadable m' a := by
  refine ⟨by rw [h.1]; exact hm.1, ?_⟩
  obtain ⟨hp, hv⟩ := h
  obtain ⟨-, h2⟩ := hm
  unfold Mem.vmMeta at hv
  unfold Mem.metaReadable at h2 ⊢
  rcases hc : m.cells a with _ | ⟨_ | ⟨p0, v0⟩, b0⟩ <;> rw [hc] at hv h2 <;>
    rcases hc' : m'.cells a with _ | ⟨_ | ⟨p1, v1⟩, b1⟩ <;> rw [hc'] at hv <;> simp at hv ⊢
  simp only [] at h2
  rw [hv]; exact h2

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

/-- `EnvOk` transfers along writes off the image that keep the thread pointer. -/
theorem Wrote.envOk {A : BitVec 64 → Prop} {s s' : State} (w : Wrote A s.mem s'.mem)
    (hA : ∀ x, A x → ¬ InImage x) (tp : s'.tpidrEl0 = s.tpidrEl0) (h : EnvOk s) : EnvOk s' :=
  envOk_of h tp (fun _ _ hx => w.isRw hx)
    (fun a ha => w.rd a (fun h' => hA a h' (inImage_of_inVmlock ha)))

/-- Every frozen segment of the image lies inside the static image. -/
theorem frozen_inImage : ∀ r ∈ scriptImg.segments, r.perm.frozen = true → ∀ i, i < r.bytes.length →
    InImage (r.start + BitVec.ofNat 64 i) := by
  intro r hr hfr i hi
  unfold scriptImg at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  have go : ∀ (s : BitVec 64) (n : Nat), 0x1000000 ≤ s.toNat → s.toNat + n ≤ 0x1012000 → i < n →
      InImage (s + BitVec.ofNat 64 i) := by
    intro s n h1 h2 h3
    unfold InImage InRange
    rw [toNat_add_of_q806x s i (by omega)]
    simp only [BitVec.toNat_ofNat]
    omega
  rcases hr with rfl | rfl | rfl | rfl
  · simp only [len_fileBytes] at hi
    exact go 0x1000000#64 _ (by decide) (by decide) hi
  · simp only [len_fileBytes] at hi
    exact go 0x1001000#64 _ (by decide) (by decide) hi
  · simp [Perm.frozen] at hfr
  · simp [Perm.frozen] at hfr

theorem metaReadable_wrote {A : BitVec 64 → Prop} {m m' : Memory} (w : Wrote A m m') (x : BitVec 64)
    (hx : m.metaReadable x = true) : m'.metaReadable x = true := by
  have hp := w.perm x
  have hv := w.vm x
  unfold Mem.metaReadable at hx ⊢
  unfold Mem.perm at hp
  unfold Mem.vmMeta at hv
  rcases h1 : m.cells x with _ | ⟨_ | ⟨p, v⟩, b⟩ <;>
    rcases h2 : m'.cells x with _ | ⟨_ | ⟨p', v'⟩, b'⟩ <;>
    rw [h1] at hx hp hv <;> rw [h2] at hp hv <;> simp at hp hv ⊢
  simp only [] at hx
  rw [hv]; exact hx

/-- The image stays loaded under writes off the image. -/
theorem imageLoaded_wrote {A : BitVec 64 → Prop} {s s' : State} (h : ImageLoaded s)
    (w : Wrote A s.mem s'.mem) (hA : ∀ x, A x → ¬ InImage x) : ImageLoaded s' := by
  refine ⟨fun r hr hfr i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨a, b, c⟩ := h.1 r hr hfr i hi
    exact ⟨(w.perm _).trans a, metaReadable_wrote w _ b,
      (w.rd _ (fun ha => hA _ ha (frozen_inImage r hr hfr i hi))).trans c⟩
  · obtain ⟨a, b, c⟩ := h.2 i hi
    refine ⟨(w.perm _).trans a, metaReadable_wrote w _ b, (w.rd _ fun ha => hA _ ha ?_).trans c⟩
    have hi' : i < 0x68 := hi
    unfold InImage InRange
    rw [toNat_add_of_q806x gotAddr i (by show 0x100fe10 + i < 2 ^ 64; omega)]
    simp only [gotAddr, BitVec.toNat_ofNat]
    omega

/-! ## Readable loads -/

theorem allPerm_r (m : Memory) :
    ∀ n (a : BitVec 64), (∀ i, i < n → IsReadable m (a + BitVec.ofNat 64 i)) →
      m.allPerm (·.r) a n = true := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro a h
    unfold Mem.allPerm
    have h0 : IsReadable m a := by simpa using h 0 (by omega)
    obtain ⟨⟨p, hp, hr⟩, _⟩ := h0
    rw [hp, ih]
    · simpa using hr
    intro i hi
    have := h (i + 1) (by omega)
    rwa [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
      ← BitVec.ofNat_add, Nat.add_comm 1 i]

theorem allMeta_r (m : Memory) :
    ∀ n (a : BitVec 64), (∀ i, i < n → IsReadable m (a + BitVec.ofNat 64 i)) →
      m.allMetaReadable a n = true := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro a h
    unfold Mem.allMetaReadable
    have h0 : IsReadable m a := by simpa using h 0 (by omega)
    rw [h0.2, ih]
    · rfl
    intro i hi
    have := h (i + 1) (by omega)
    rwa [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
      ← BitVec.ofNat_add, Nat.add_comm 1 i]

theorem canRead_r {m : Memory} {a : BitVec 64} {n : Nat}
    (h : ∀ i, i < n → IsReadable m (a + BitVec.ofNat 64 i)) : m.canRead a n = true := by
  unfold Mem.canRead
  rw [allPerm_r m n a h, allMeta_r m n a h]
  rfl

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

theorem exec_nop (s : State) : execInstPure .nop s = { s with pc := s.pc + 4#64 } := rfl

theorem exec_adr (s : State) (d : BitVec 5) (off : BitVec 64) (hd : (d == 31#5) = false) :
    execInstPure (.adr false (.gpr d) off) s
      = { s with regs := s.regs.write d (s.pc + off), pc := s.pc + 4#64 } := by
  simp [execInstPure, CpuState.writeReg64, CpuState.advancePC, hd]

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
-- module Solutions.Q806X.Q791.CtxInv
/-!
# M16: the context representation `CInv`

`CInv env q c s`: the 576-byte `EVP_AEAD_CTX` at `q` represents `c` in `s`.

* Always: `q ≠ 0` and the object ends below `2^48` (`q.toNat + 576 ≤ 2^48`), so that every byte
  `q + i` (`i < 576`) is a byte of `CtxObj q` and the representation depends only on the object
  (`frame`). Every caller can supply the bound: `ObjOk` puts the object in a live block and
  `HeapOk.live` keeps live blocks below `2^48`; `new` gets it from `FreshBlock`.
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

theorem add_add_ofNat (q : BitVec 64) (a j : Nat) :
    q + BitVec.ofNat 64 a + BitVec.ofNat 64 j = q + BitVec.ofNat 64 (a + j) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

end Q791.Ctx
end

section
-- module Solutions.Q806X.Q791.CtxLeaf
/-!
# M16: helpers for the leaf-shaped API functions

`LeafFin s S' v`: the final states `S'` of a run from `s` that only wrote `x0 := v b` (and maybe
scratch registers it does not care about are untouched), and returned to `x30` with the entry
`sp`. From it: `LowEq` with any `Secrets.afterCall sec (x0 public) M`, `LeafPost`, `EnvKept`,
`ImageLoaded`. Also a load from readable (not writable) memory, `stepLdrR`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.Ctx

open Q789

/-- As `Q791.Assemble.nruns_of_reach`. -/
theorem nruns_of_reach {k : State → State} {W : Type} {s₁ s₂ : State} {SO : Secrets}
    {Post : W → State → State → Prop}
    (h : Q789.Reach k (pair s₁ s₂) (pair s₁ s₂) (fun S' => (∀ b, ImageLoaded (S' b)) ∧
      ∃ w : W, LowEq SO (S' false) (S' true) ∧
        ∀ b, EnvKept (pair s₁ s₂ b) (S' b) ∧ (S' b).dit = (pair s₁ s₂ b).dit ∧
          Post w (pair s₁ s₂ b) (S' b))) :
    ∃ s₁' s₂' tr₁ tr₂, RunTo (kernelProgram k) (Q789.NStop s₁) s₁ s₁' tr₁ ∧
      RunTo (kernelProgram k) (Q789.NStop s₂) s₂ s₂' tr₂ ∧ CallStop s₁ s₁' ∧ CallStop s₂ s₂' ∧
      ctTraceEquiv tr₁ tr₂ ∧ ImageLoaded s₁' ∧ ImageLoaded s₂' ∧
      ∃ w, LowEq SO s₁' s₂' ∧
        (EnvKept s₁ s₁' ∧ s₁'.dit = s₁.dit ∧ Post w s₁ s₁') ∧
        (EnvKept s₂ s₂' ∧ s₂'.dit = s₂.dit ∧ Post w s₂ s₂') := by
  obtain ⟨tr, S', hr, hc, he, hil, w, hlow, hp⟩ := h (fun _ => Nat.le_refl _)
  exact ⟨S' false, S' true, tr false, tr true, hr false, hr true, hc false, hc true, he,
    hil false, hil true, w, hlow, hp false, hp true⟩

/-- As `Q791.Assemble.pair_facts`. -/
theorem pair_facts {entry : BitVec 64} {S : Secrets} {Pre : State → Prop} {s₁ s₂ : State}
    (h1 : s₁.pc = entry) (h2 : s₁.status = .Running) (h3 : ImageLoaded s₁)
    (h4 : ImageLoaded s₂) (h5 : ¬ CallStop s₁ s₁) (h6 : ¬ CallStop s₂ s₂) (h7 : Pre s₁)
    (h8 : Pre s₂) (h9 : LowEq S s₁ s₂) :
    (∀ b, (pair s₁ s₂ b).pc = entry) ∧ (∀ b, (pair s₁ s₂ b).status = .Running) ∧
      (∀ b, ImageLoaded (pair s₁ s₂ b)) ∧ (∀ b, ¬ CallStop (pair s₁ s₂ b) (pair s₁ s₂ b)) ∧
      (∀ b, Pre (pair s₁ s₂ b)) ∧ LowEq S (pair s₁ s₂ false) (pair s₁ s₂ true) := by
  have hpc : s₂.pc = entry := h9.2.2.2.2.2.2.2.2.1 ▸ h1
  have hst : s₂.status = .Running := h9.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ h2
  refine ⟨?_, ?_, ?_, ?_, ?_, h9⟩ <;> intro b <;> cases b <;> assumption

/-- `ldr` (no write-back) from readable memory. -/
theorem stepLdrR {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}
    (pcv : BitVec 64) (o : Nat) (w : Width) (sz : MemWidth) (d : BitVec 5)
    (addr : AddrMode) (ea : BitVec 64) (v : Bool → BitVec 64)
    (hdec : decode (word o) = some (.ldr w sz false (.gpr d) addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hd : (d == 31#5) = false)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hal : ∀ b, checkAddrSPAligned (S b) addr = true)
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hr : ∀ b, (S b).mem.canRead ea sz.bytes = true)
    (hv : ∀ b, ldVal w ((S b).mem.readSized sz false ea) = v b)
    (h : Reach k s₀ (fun b => { S b with regs := (S b).regs.write d (v b), pc := pcv + 4#64 }) Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) :
    Reach k s₀ S Q := by
  refine step pcv o _ [.memRead ea sz.bytes]
    (fun b s => { s with regs := s.regs.write d (v b), pc := pcv + 4#64 })
    hdec ha ho h4 (by simp) hg hpc hra (fun b => ?_) (fun b => ?_) (clean_read _ _) h hm
  · rw [exec_ldr (S b) w sz d addr ea (v b) hd (hal b) (hea b) (hr b) (hv b), hpc b]
  · exact eff_ldr _ _ w sz _ addr ea (hg b).2.2 (hal b) (by rw [hea b]) (hr b)

/-- The `.rodata` byte at `a` (inside the first, read-only segment) as loaded. -/
theorem rodata_byte {s : State} (h : ImageLoaded s) (i : Nat) (hi : i < 0x1000) :
    IsReadable s.mem (0x1000000#64 + BitVec.ofNat 64 i) ∧
      s.mem.read8 (0x1000000#64 + BitVec.ofNat 64 i) = scriptElfAt i := by
  have hr : (scriptImg.segments[0]'(by decide +kernel)) ∈ scriptImg.segments := List.getElem_mem _
  have hb : (scriptImg.segments[0]'(by decide +kernel)).bytes = fileBytes 0 0x1000 := rfl
  have := h.1 _ hr rfl i (by rw [hb, len_fileBytes]; exact hi)
  rw [hb, getD_fileBytes _ _ _ hi, Nat.zero_add] at this
  obtain ⟨h1, h2, h3⟩ := this
  refine ⟨⟨⟨_, h1, rfl⟩, h2⟩, h3⟩

end Q791.Ctx
end

section
-- module Solutions.Q806X.Q791.CtxApi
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
-- module Solutions.Q806X.Q791.CtxObjW
/-!
# M16: runs that also write the context object, and tail calls

`GWO p sh s₀`: the write set of an API function that may write its context object (stack below
the entry `sp`, outputs, cells, and `CtxObj p.q`). `apiPost_quietO` is `Q789.apiPost_quiet` for
it. `reach_tail`: a tail call (`b f` with the entry `sp` and `x30`) whose callee meets a
`CtCallOut` contract ends the caller's run at the callee's stop.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q791.Ctx

open Q789

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {sh : Shape} {s₀ : State}

theorem gwo_facts (hH : HeapOk prog HInv) (hpre : ApiPre HInv EInv env p sh s₀)
    (hobj : ObjOk p) {a : BitVec 64} (ha : GWO p sh s₀ a) :
    (env.others a ∨ InLive p.L a) ∧ ¬ InLive p.O a ∧ ¬ InImage a := by
  rcases ha with hg | hc
  · exact gw_facts hH hpre hg
  obtain ⟨_, e, he, heO, hine⟩ := hobj
  have hlive := hH.live _ _ _ _ _ _ _ hpre.1
  have hae := (hlive.2 e he).2 a (hine a hc)
  refine ⟨Or.inr ⟨e, he, hine a hc⟩, ?_, hae.2.2⟩
  rintro ⟨f, hf, hinf⟩
  have hne : e ≠ f := fun h => heO (h ▸ hf)
  rcases pairwise_ne hlive.1 he (hpre.2.2.1 f hf) hne with h | h
  · exact h a (hine a hc) hinf
  · exact h a hinf (hine a hc)

theorem heapCallFp_of_gwo {a : BitVec 64} (ha : GWO p sh s₀ a) :
    HeapCallFp env p.L p.stackLo s₀ (fun a => ErrStatic a ∨ InLive p.O a ∨ CtxObj p.q a ∨
      ∃ x ∈ sh.outs ++ sh.cells.map cellBuf, InBuf x a) a := by
  rcases ha with h | h
  · exact heapCallFp_of_gw h
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))

/-- Own steps and leaf calls that write the stack, the outputs, the cells and the object. -/
theorem apiPost_quietO (hH : HeapOk prog HInv) (hErr : ErrOk prog HInv EInv)
    (hpre : ApiPre HInv EInv env p sh s₀) (hobj : ObjOk p) {s : State}
    (hq : Quiet (GWO p sh s₀) s₀ s) (hret : AbiReturn s₀ s) :
    ApiPost HInv EInv env p sh [] ([], p.Q) s₀ s ∧ EnvKept s₀ s := by
  have hq' := hq
  obtain ⟨hmf, hpk, hos, htp⟩ := hq'
  have hHI := hpre.1
  have hEI := hpre.2.1
  have hF := fun {a} (h : GWO p sh s₀ a) => gwo_facts hH hpre hobj h
  refine ⟨⟨⟨hret, ?_, fun a _ => hpk a trivial, by rw [hos], by rw [hos], by rw [hos],
    by rw [hos], by rw [hos], by rw [hos], by rw [hos]⟩, fun _ => rfl, by simp, ?_, ?_⟩,
    ⟨htp, fun a _ => hpk a trivial, fun a ha => (hmf a (fun hg =>
      (hF hg).2.2 (frozen_image ha))).2.2⟩⟩
  · intro a ha; exact hmf a (fun hg => ha (heapCallFp_of_gwo hg))
  · have hfr : HeapFrame env p.L s₀ s := by
      refine ⟨fun a => hpk a trivial, ?_, by rw [hos], by rw [hos], ?_, htp⟩
      · intro a hL ho _
        by_cases hg : GWO p sh s₀ a
        · rcases (hF hg).1 with h | h
          · exact absurd h ho
          · exact absurd h hL
        · exact (hmf a hg).2.2
      · show s.os.physMemAvail = s₀.os.physMemAvail; rw [hos]
    have := hH.frame _ _ _ _ _ _ _ _ hHI hfr
    simpa [apiKeptPhys, apiKeptCount, apiKeptBytes, apiNFirst] using this
  · have hfr : ErrFrame p.O s₀ s := by
      refine ⟨fun a ha => ?_, htp⟩
      have hng : ¬ GWO p sh s₀ a := by
        intro hg
        obtain ⟨_, hnO, hni⟩ := hF hg
        rcases ha with hs | hl
        · exact hni (errStatic_image hs)
        · exact hnO hl
      exact ⟨(hpk a trivial).1, (hpk a trivial).2, (hmf a hng).2.2⟩
    have := hErr.frame _ _ _ _ _ hEI hfr
    simpa using this

end

end Q791.Ctx
end

section
-- module Solutions.Q806X.Q791.CtxFin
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
  unfold Off
  have e1 : (x + BitVec.ofNat 64 i).toNat = x.toNat + i := toNat_add_of_q806x _ _ (by omega)
  rw [BitVec.toNat_sub, e1]
  rcases h with h | h
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rw [show 2 ^ 64 - a.toNat + (x.toNat + i) = (x.toNat + i - a.toNat) + 2 ^ 64 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

end Q791.Ctx
end

section
-- module Solutions.Q806X.Q791.CtxCleanup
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

theorem exec_blr' (s : State) (n : BitVec 5) (hn : (n == 31#5) = false) :
    execInstPure (.blr (.gpr n)) s
      = { s with regs := s.regs.write 30#5 (s.pc + 4#64), pc := s.regs.read n } := by
  simp [execInstPure, CpuState.readReg64, CpuState.writeReg64, CpuState.setPC, hn]

theorem exec_cbz_nz' (s : State) (n : BitVec 5) (off : BitVec 64) (hn : (n == 31#5) = false)
    (h : s.regs.read n ≠ 0#64) :
    execInstPure (.cbz .W64 false (.gpr n) off) s = { s with pc := s.pc + 4#64 } := by
  simp [execInstPure, CpuState.readReg, CpuState.readReg64, CpuState.advancePC, hn, h]

theorem spAligned_of' {s : State} (h : s.sp.toNat % 16 = 0) : s.spAligned = true := by
  show (s.sp &&& 0xf#64 == 0#64) = true
  exact aligned_of_q806x _ h

theorem rodata_canRead {s : State} (h : ImageLoaded s) (i n : Nat) (hi : i + n ≤ 0x1000) :
    s.mem.canRead (0x1000000#64 + BitVec.ofNat 64 i) n = true := by
  apply canRead_r
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact (rodata_byte h (i + j) (by omega)).1

theorem rodata_read64 {s : State} (h : ImageLoaded s) (i : Nat) (hi : i + 8 ≤ 0x1000) :
    s.mem.read64 (0x1000000#64 + BitVec.ofNat 64 i) =
      scriptElfAt (i + 7) ++ scriptElfAt (i + 6) ++ scriptElfAt (i + 5) ++ scriptElfAt (i + 4) ++
      scriptElfAt (i + 3) ++ scriptElfAt (i + 2) ++ scriptElfAt (i + 1) ++ scriptElfAt i := by
  have k : ∀ j, j < 8 → s.mem.read8 (0x1000000#64 + BitVec.ofNat 64 i + BitVec.ofNat 64 j) =
      scriptElfAt (i + j) := by
    intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (rodata_byte h (i + j) (by omega)).2
  unfold Mem.read64
  have k0 := k 0 (by omega)
  rw [BitVec.add_zero, Nat.add_zero] at k0
  rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, BitVec.add_zero, k0,
    show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, k 1 (by omega),
    show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, k 2 (by omega),
    show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, k 3 (by omega),
    show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, k 4 (by omega),
    show (5#64 : BitVec 64) = BitVec.ofNat 64 5 from rfl, k 5 (by omega),
    show (6#64 : BitVec 64) = BitVec.ofNat 64 6 from rfl, k 6 (by omega),
    show (7#64 : BitVec 64) = BitVec.ofNat 64 7 from rfl, k 7 (by omega)]

end Q791.Ctx
end

section
-- module Solutions.Q806X.Q791.CtxGetIv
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
-- module Solutions.Q806X.Q791.CtxTagLen
/-!
# M16 `CtxOk.tagLen`: `EVP_AEAD_CTX_tag_len`

```
1005fd0 stp x29, x30, [sp, #-32]!
1005fd4 ldr x8, [x0]             ; ctx->aead
1005fd8 stp x20, x19, [sp, #16]
1005fdc mov x19, x1              ; out_tag_len
1005fe0 mov x29, sp
1005fe4 ldr x8, [x8, #0x40]      ; aead->tag_len = NULL for both AEADs (.rodata)
1005fe8 cbz x8, 1005ffc          ; taken
1005ffc ldrb w0, [x0, #0x238]    ; ctx->tag_len (public through CInv)
1006000 adds x8, x0, x3          ; tag_len + extra_in_len
1006004 b.lo 1006044             ; no carry: success
1006008 mov w4, #613             ; carry: ERR_put_error(30, 0, 69, file, 613)
100600c adrp x3, 0x1000000
1006010 add x3, x3, #0x280
1006014 mov w0, #30
1006018 mov w1, wzr
100601c mov w2, #69
1006020 bl ERR_put_error
1006024 mov x8, xzr
1006028 mov w0, wzr
100602c b 1006048
1006044 mov w0, #1
1006048 str x8, [x19]            ; *out_tag_len
100604c ldp x20, x19, [sp, #16]
1006050 ldp x29, x30, [sp], #32
1006054 ret
```
The stored value is public in both branches (the sum, or 0). The put is called with the secrets
`secG` of `CtxGetIv`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q791.Ctx

open Q789 Q789.SealErr

theorem ldrb_val (m : Memory) (a : BitVec 64) (n : Nat) (h : (m.read8 a).toNat = n) :
    ldVal .W32 (m.readSized .B8 false a) = BitVec.ofNat 64 n := by
  subst h
  apply BitVec.eq_of_toNat_eq
  have := (m.read8 a).isLt
  simp [ldVal, Mem.readSized, BitVec.toNat_setWidth]


theorem r8w64_in (m : Memory) (a v : BitVec 64) (i : Nat) (hi : i < 8) :
    (m.write64 a v).read8 (a + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8 := by
  unfold Mem.write64
  simp only [read8_write8]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [BitVec.add_right_inj, if_true, if_false,
      BitVec.ofNat_eq_ofNat, Nat.reduceMul] <;> rfl

/-- Reading the bytes of an 8-byte write gives the same values over any memory. -/
theorem r8w64_eq (m m' : Memory) (c v a : BitVec 64) (ha : InRange c 8 a) :
    (m.write64 c v).read8 a = (m'.write64 c v).read8 a := by
  have e : a = c + BitVec.ofNat 64 (a - c).toNat := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
  have hlt : (a - c).toNat < 8 := by
    unfold InRange at ha; rw [BitVec.toNat_sub]; omega
  rw [e, r8w64_in _ _ _ _ hlt, r8w64_in _ _ _ _ hlt]

end Q791.Ctx
end

section
-- module Solutions.Q806X.Q798.InitBase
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

theorem returnSites_put_method : (0x1003acc#64 : BitVec 64) ∈ returnSites errPutAddr := by
  decide +kernel

/-- `aead->init` of both static `EVP_AEAD`s is `aead_chacha20_poly1305_init`. -/
theorem init_slot (ae : Aead) : ∃ i, i + 8 ≤ 0x1000 ∧
    aeadAddr ae + 8#64 = 0x1000000#64 + BitVec.ofNat 64 i ∧
    scriptElfAt (i + 7) ++ scriptElfAt (i + 6) ++ scriptElfAt (i + 5) ++ scriptElfAt (i + 4) ++
      scriptElfAt (i + 3) ++ scriptElfAt (i + 2) ++ scriptElfAt (i + 1) ++ scriptElfAt i =
      0x1003a94#64 := by
  cases ae
  · exact ⟨0x328, by omega, by decide, by decide⟩
  · exact ⟨0x370, by omega, by decide, by decide⟩

/-- `aead->key_len` of both static `EVP_AEAD`s is 32. -/
theorem keyLen_slot (ae : Aead) : ∃ i, i < 0x1000 ∧
    aeadAddr ae + 0#64 = 0x1000000#64 + BitVec.ofNat 64 i ∧ (scriptElfAt i).toNat = 32 := by
  cases ae
  · exact ⟨0x320, by omega, by decide, by decide⟩
  · exact ⟨0x368, by omega, by decide, by decide⟩

theorem rodata_read8 {s : State} (h : ImageLoaded s) (i : Nat) (hi : i < 0x1000) :
    s.mem.canRead (0x1000000#64 + BitVec.ofNat 64 i) 1 = true ∧
      s.mem.read8 (0x1000000#64 + BitVec.ofNat 64 i) = scriptElfAt i := by
  refine ⟨rodata_canRead h i 1 (by omega), (rodata_byte h i hi).2⟩

/-! ## Instructions -/

theorem exec_csel (s : State) (d n m : BitVec 5) (c : CondCode) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.condSelect .W64 .CSEL (.gpr d) (.gpr n) (.gpr m) c) s
      = { s with
          regs := s.regs.write d (if ConditionHolds c s.pstate then s.regs.read n else s.regs.read m),
          pc := s.pc + 4#64 } := by
  simp [execInstPure, execCondSelect, CpuState.readReg, CpuState.readReg64, CpuState.writeReg,
    CpuState.writeReg64, CpuState.advancePC, hd, hn, hm]

/-- `cbnz wn`. -/
theorem exec_cbnz32 (s : State) (n : BitVec 5) (off : BitVec 64) (hn : (n == 31#5) = false) :
    execInstPure (.cbz .W32 true (.gpr n) off) s
      = { s with pc := if (s.regs.read n).setWidth 32 = 0#32 then s.pc + 4#64 else s.pc + off } := by
  have e : ((s.readReg .W32 (.gpr n)) == 0#64) = decide ((s.regs.read n).setWidth 32 = 0#32) := by
    simp only [CpuState.readReg, CpuState.readReg32, CpuState.readReg64, hn]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.truncate_eq_setWidth]
    generalize (s.regs.read n).setWidth 32 = x
    by_cases hx : x = 0#32
    · subst hx; decide
    · rw [decide_eq_false hx]
      apply beq_false_of_ne
      intro h'
      apply hx
      have := congrArg (BitVec.setWidth 32) h'
      simpa using this
  by_cases h : (s.regs.read n).setWidth 32 = 0#32
  · rw [if_pos h]
    simp only [execInstPure, e, h, decide_true, ↓reduceIte, CpuState.advancePC]
    rfl
  · rw [if_neg h]
    simp only [execInstPure, e, h, decide_false, ↓reduceIte, CpuState.setPC]
    rfl

section
variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

/-- `ldp q_d1, q_d2` from readable memory, without write-back. -/
theorem stepLdpQ (pcv : BitVec 64) (o : Nat) (d1 d2 : BitVec 5)
    (addr : AddrMode) (ea : BitVec 64) (v1 v2 : Bool → BitVec 128)
    (hdec : decode (word o) = some (.ldpSimd .Q128 d1 d2 addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hal : ∀ b, checkAddrSPAligned (S b) addr = true)
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hr1 : ∀ b, (S b).mem.canRead ea 16 = true) (hr2 : ∀ b, (S b).mem.canRead (ea + 16#64) 16 = true)
    (hv1 : ∀ b, (S b).mem.read128 ea = v1 b) (hv2 : ∀ b, (S b).mem.read128 (ea + 16#64) = v2 b)
    (h : Reach k s₀ (fun b => { S b with
      vregs := ((S b).vregs.write d1 (v1 b)).write d2 (v2 b), pc := pcv + 4#64 }) Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) :
    Reach k s₀ S Q := by
  refine step pcv o _ [.memRead ea 16, .memRead (ea + 16#64) 16]
    (fun b s => { s with vregs := (s.vregs.write d1 (v1 b)).write d2 (v2 b), pc := pcv + 4#64 })
    hdec ha ho h4 (by simp) hg hpc hra (fun b => ?_) (fun b => ?_) (clean_read2 _ _ _ _) h hm
  · simp only [execInstPure, hal b, hea b, SimdMemSize.bytes, hr1 b, hr2 b, Bool.not_true,
      Bool.false_eq_true, if_false, Bool.and_self, Mem.readSimdSized, hv1 b, hv2 b,
      CpuState.writeVReg128, CpuState.advancePC, hpc b]
  · simp only [instEffects, (hg b).2.2, isDitCovered, Bool.and_true, if_true, instEffectsBase,
      hal b, hea b, SimdMemSize.bytes, hr1 b, hr2 b, Bool.not_true, Bool.false_eq_true, if_false,
      Bool.and_self]

/-- `str q_r` (`stur`), without write-back. -/
theorem stepStrQ (pcv : BitVec 64) (o : Nat) (r : BitVec 5)
    (addr : AddrMode) (ea : BitVec 64)
    (hdec : decode (word o) = some (.strSimd .Q128 r addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hal : ∀ b, checkAddrSPAligned (S b) addr = true)
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hw : ∀ b, RwN (S b).mem ea 16) (v : Bool → BitVec 128) (hv : ∀ b, (S b).vregs.read r = v b)
    (h : Reach k s₀ (fun b => { S b with
      mem := (S b).mem.write128 ea (v b), pc := pcv + 4#64 }) Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) :
    Reach k s₀ S Q := by
  refine step pcv o _ [.memWrite ea 16]
    (fun b s => { s with mem := s.mem.write128 ea (v b), pc := pcv + 4#64 })
    hdec ha ho h4 (by simp) hg hpc hra (fun b => ?_) (fun b => ?_) (clean_write _ _) h hm
  · simp only [execInstPure, hal b, hea b, SimdMemSize.bytes, canWrite_rw (hw b),
      Bool.not_true, Bool.false_eq_true, if_false,
      Mem.writeSimdSized, CpuState.readVReg128, CpuState.setMem, CpuState.advancePC, hpc b, hv b]
  · simp only [instEffects, (hg b).2.2, isDitCovered, Bool.and_true, if_true, instEffectsBase,
      hal b, hea b, SimdMemSize.bytes, canWrite_rw (hw b),
      Bool.not_true, Bool.false_eq_true, if_false]

end

/-! ## Flags -/

theorem z_sub (x y : BitVec 64) :
    ConditionHolds .NE (AddWithCarry64 x (~~~y) true).2 = decide (x ≠ y) := by
  simp only [ConditionHolds, addWC_z]
  by_cases h : x = y <;> simp [h]

theorem eq_sub (x y : BitVec 64) :
    ConditionHolds .EQ (AddWithCarry64 x (~~~y) true).2 = decide (x = y) := by
  simp only [ConditionHolds, addWC_z]

theorem cc_sub (x y : BitVec 64) :
    ConditionHolds .CC (AddWithCarry64 x (~~~y) true).2 = decide (x.toNat < y.toNat) := by
  simp only [ConditionHolds, addWC_c]
  by_cases h : y.toNat ≤ x.toNat
  · simp [h]; try omega
  · simp [h]; try omega

/-- `effTagLen` as the method computes it. -/
theorem csel_tag (k1 : Nat) (hk : k1 < 2 ^ 64) :
    (if ConditionHolds .EQ (AddWithCarry64 (BitVec.ofNat 64 k1) (~~~((0#12 : BitVec 12).zeroExtend 64)) true).2
      then (BitVec.zeroExtend 64 (0x0010#16 : BitVec 16)) else BitVec.ofNat 64 k1) =
      BitVec.ofNat 64 (effTagLen k1) := by
  rw [eq_sub]
  unfold effTagLen
  by_cases h : k1 = 0
  · subst h; decide
  · have : BitVec.ofNat 64 k1 ≠ 0#64 := by
      intro e
      have := congrArg BitVec.toNat e
      simp at this
      omega
    simp [this, h]

theorem effTagLen_le (k1 : Nat) : effTagLen k1 ≤ 16 ↔ k1 ≤ 16 := by
  unfold effTagLen; split <;> omega

theorem vread_write_eq (vf : VRegFile) (j : BitVec 5) (v : BitVec 128) :
    (vf.write j v).read j = v := by
  simp only [VRegFile.read, VRegFile.write, if_true]

theorem vread_write_ne' (vf : VRegFile) (i j : BitVec 5) (v : BitVec 128) (h : i ≠ j) :
    (vf.write j v).read i = vf.read i := by
  simp only [VRegFile.read, VRegFile.write, h, if_false]

end Q798.Init
end

section
-- module Solutions.Q806X.Q798.InitPut
/-!
# q798: q789's quiet-segment composition with the context object in the write set

`errCallPre_ofO`, `apiPost_putO`: `Q789.errCallPre_of` and `Q789.apiPost_put` for segments that
also write the context object (`GWO`, `CtxObjW.lean`), as `init`'s paths do (`ctx->aead` stored
before the method's `ERR_put_error`, `NULL` stored after the API's).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q798.Init

open Q789 Q789.SealErr Q791.Ctx

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {sh : Shape} {s₀ : State}

theorem heapFrame_of_quietO (hH : HeapOk prog HInv) (hpre : ApiPre HInv EInv env p sh s₀)
    (hobj : ObjOk p) {L : Live} (hLL : ∀ a, InLive p.L a → InLive L a)
    {s s' : State} (hq : Quiet (GWO p sh s₀) s s') : HeapFrame env L s s' := by
  obtain ⟨hmf, hpk, hos, htp⟩ := hq
  refine ⟨fun a => hpk a trivial, ?_, by rw [hos], by rw [hos], ?_, htp⟩
  · intro a hL ho _
    by_cases hg : GWO p sh s₀ a
    · rcases (gwo_facts hH hpre hobj hg).1 with h | h
      · exact absurd h ho
      · exact absurd (hLL a h) hL
    · exact (hmf a hg).2.2
  · show s'.os.physMemAvail = s.os.physMemAvail; rw [hos]

theorem errFrame_of_quietO (hH : HeapOk prog HInv) (hpre : ApiPre HInv EInv env p sh s₀)
    (hobj : ObjOk p) {N : Live}
    (hN : ∀ a, InLive N a → ¬ env.others a ∧ ¬ InLive p.L a)
    {s s' : State} (hq : Quiet (GWO p sh s₀) s s') : ErrFrame (p.O ++ N) s s' := by
  obtain ⟨hmf, hpk, _, htp'⟩ := hq
  refine ⟨fun a ha => ?_, htp'⟩
  have hng : ¬ GWO p sh s₀ a := by
    intro hg
    obtain ⟨hoL, hnO, hni⟩ := gwo_facts hH hpre hobj hg
    rcases ha with hs | hl
    · exact hni (errStatic_image hs)
    · rcases inLive_append.1 hl with h | h
      · exact hnO h
      · exact hoL.elim (hN a h).1 (hN a h).2
  exact ⟨(hpk a trivial).1, (hpk a trivial).2, (hmf a hng).2.2⟩

theorem envKept_quietO (hH : HeapOk prog HInv) (hpre : ApiPre HInv EInv env p sh s₀)
    (hobj : ObjOk p) {s s' : State} (hq : Quiet (GWO p sh s₀) s s') : EnvKept s s' := by
  obtain ⟨hmf, hpk, _, htp⟩ := hq
  refine ⟨htp, fun a _ => hpk a trivial, fun a ha => ?_⟩
  exact (hmf a (fun hg => (gwo_facts hH hpre hobj hg).2.2 (frozen_image ha))).2.2

/-- `ERR_put_error`'s precondition at the call, after a segment that may write the object. -/
theorem errCallPre_ofO (hH : HeapOk prog HInv) (hErr : ErrOk prog HInv EInv)
    (hpre : ApiPre HInv EInv env p sh s₀) (hobj : ObjOk p) (hallocs : sh.allocs = [])
    {s₁ : State}
    (hq : Quiet (GWO p sh s₀) s₀ s₁) (hsp : s₁.sp.toNat ≤ s₀.sp.toNat)
    (hneed : p.stackLo.toNat + errStackNeed ≤ s₁.sp.toNat) {sec' : Secrets}
    (hsec : ∀ a, sec'.mem a → p.sec.mem a ∨ GWO p sh s₀ a) (h30 : ¬ sec'.regs 30)
    (lib reason : Nat) :
    ErrCallPre HInv EInv env (putArgs p sec' lib reason) s₁ := by
  have hpre' := hpre
  obtain ⟨hHI, hEI, hOL, hphys, hcount, hbytes, hR, _, _, _, _, _, _, _, _, _, _, _, _,
    hsecm, _, _, _, _, hstkok, hstk⟩ := hpre'
  refine ⟨?_, ?_, hOL, ?_, hR, ?_, h30, ⟨hneed, ?_, ?_⟩, ?_⟩
  · exact hH.frame _ _ _ _ _ _ _ _ hHI (heapFrame_of_quietO hH hpre hobj (fun a h => h) hq)
  · simpa [putArgs] using hErr.frame _ _ _ _ _ hEI (by
      simpa using errFrame_of_quietO (N := []) hH hpre hobj (fun a h => by
        obtain ⟨e, he, _⟩ := h; simp at he) hq)
  · intro hO
    have hO' : p.O = [] := hO
    simp only [apiPhys, apiCount, apiBytes, apiFirst, hO', hallocs, if_true, List.map_nil,
      List.sum_nil, Nat.one_mul, Nat.add_zero] at hphys hcount hbytes
    exact ⟨hphys, hcount, hbytes⟩
  · intro a ha
    rcases hsec a ha with hs | hg
    · exact hsecm a hs
    · obtain ⟨hoL, hnO, _⟩ := gwo_facts hH hpre hobj hg
      rcases hoL with ho | hL
      · exact Or.inr ho
      · exact Or.inl ⟨hL, hnO⟩
  · have := hstkok.2.1; omega
  · intro a ha
    have ha0 : stackBelow p.stackLo s₀.sp a := ⟨ha.1, by have := ha.2; omega⟩
    obtain ⟨hrw, hni⟩ := hstkok.2.2 a ha0
    exact ⟨isRw_of_kept (hq.2.1 a trivial).1 (hq.2.1 a trivial).2 hrw, hni⟩
  · intro a ha
    exact hstk a ⟨ha.1, by have := ha.2; omega⟩

/-- Error path with object writes: quiet segment, one `ERR_put_error`, quiet segment. -/
theorem apiPost_putO (hH : HeapOk prog HInv) (hErr : ErrOk prog HInv EInv)
    (hpre : ApiPre HInv EInv env p sh s₀) (hobj : ObjOk p)
    {s₁ s₂ s₃ : State} {sec' : Secrets} {lib reason : Nat} {Q' : List (BitVec 32)} {N : Live}
    (hq1 : Quiet (GWO p sh s₀) s₀ s₁) (hsp : s₁.sp.toNat ≤ s₀.sp.toNat)
    (hput : ErrCallPost HInv EInv env (putArgs p sec' lib reason) Q' N s₁ s₂)
    (henv : EnvKept s₁ s₂)
    (hq2 : Quiet (GWO p sh s₀) s₂ s₃) (hret : AbiReturn s₀ s₃) :
    ApiPost HInv EInv env p sh [] (N, Q') s₀ s₃ ∧ EnvKept s₀ s₃ := by
  have hq1' := hq1
  have hq2' := hq2
  obtain ⟨hmf1, hpk1, hos1, htp1⟩ := hq1'
  obtain ⟨hmf2, hpk2, hos2, htp2⟩ := hq2'
  obtain ⟨hhp, hON, hfresh, hHI2, hEI2⟩ := hput
  obtain ⟨hretP, hmfP, hpkP, hbsP, hfsP, htrP, hsaP, hssP, hsmP, hspP⟩ := hhp
  have hfp : ∀ a, HeapCallFp env p.L p.stackLo s₁ (fun a => ErrStatic a ∨ InLive p.O a) a →
      HeapCallFp env p.L p.stackLo s₀ (fun a => ErrStatic a ∨ InLive p.O a ∨ CtxObj p.q a ∨
        ∃ x ∈ sh.outs ++ sh.cells.map cellBuf, InBuf x a) a := by
    intro a h
    rcases h with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨h.1, by have := h.2; omega⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · rcases h with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  have hNfacts : ∀ a, InLive N a → ¬ env.others a ∧ ¬ InLive p.L a := by
    rintro a ⟨e, he, hin⟩
    obtain ⟨_, _, _, _, hall⟩ := hfresh e he
    exact ⟨(hall a hin).2.2.1, (hall a hin).2.1⟩
  refine ⟨⟨⟨hret, ?_, ?_, by rw [hos2, hbsP, hos1], by rw [hos2, hfsP, hos1],
    by rw [hos2, htrP, hos1], by rw [hos2, hsaP, hos1], by rw [hos2, hssP, hos1],
    by rw [hos2, hsmP, hos1], by rw [hos2, hspP, hos1]⟩, hON, ?_, ?_, ?_⟩,
    envKept_trans (envKept_trans (envKept_quietO hH hpre hobj hq1) henv)
      (envKept_quietO hH hpre hobj hq2)⟩
  · intro a ha
    have hg : ¬ GWO p sh s₀ a := fun hg => ha (heapCallFp_of_gwo hg)
    have h1 := hmf1 a hg
    have h2 := hmfP a (fun h => ha (hfp a h))
    have h3 := hmf2 a hg
    exact ⟨by rw [h3.1, h2.1, h1.1], by rw [h3.2.1, h2.2.1, h1.2.1], by rw [h3.2.2, h2.2.2, h1.2.2]⟩
  · intro a ha
    have h2 := hpkP a ha
    exact ⟨by rw [(hpk2 a trivial).1, h2.1, (hpk1 a trivial).1],
      by rw [(hpk2 a trivial).2, h2.2, (hpk1 a trivial).2]⟩
  · intro e he
    rw [List.append_nil] at he
    obtain ⟨h0, hn, hal, hb, hall⟩ := hfresh e he
    refine ⟨h0, hn, hal, hb, fun a ha => ?_⟩
    obtain ⟨hrw, hnl, hno, hni⟩ := hall a ha
    exact ⟨isRw_of_kept (hpk2 a trivial).1 (hpk2 a trivial).2 hrw, hnl, hno, hni⟩
  · have hHF := heapFrame_of_quietO (L := p.L ++ N) hH hpre hobj
      (fun a h => inLive_append.2 (Or.inl h)) hq2
    have := hH.frame _ _ _ _ _ _ _ _ hHI2 hHF
    by_cases hN : N = []
    · subst hN; simpa [putArgs, apiKeptPhys, apiKeptCount, apiKeptBytes, apiNFirst] using this
    · simpa [putArgs, apiKeptPhys, apiKeptCount, apiKeptBytes, apiNFirst, hN] using this
  · exact hErr.frame _ _ _ _ _ hEI2 (errFrame_of_quietO hH hpre hobj hNfacts hq2)

end

/-! ## The final states of an `init`-shaped run -/

theorem finI_lowEq {s S' : Bool → State} {W : BitVec 64 → Prop} {sec : Secrets}
    {M : BitVec 64 → Prop} (F : FinI s S' W) (hlow : LowEq sec (s false) (s true))
    (h30 : ¬ sec.regs 30#5) (hWM : ∀ a, W a → M a) :
    LowEq (Secrets.afterCall sec (fun i => i = 0#5) M) (S' false) (S' true) := by
  obtain ⟨lreg, lvlo, lvhi, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ :=
    hlow
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun hi => ?_, fun a => ?_, fun a => ?_,
    fun a ha => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases h0 : i = 0#5
    · subst h0; exact F.x0
    have hk : 19 ≤ i.toNat := Nat.le_of_not_lt (fun hlt => hi (Or.inr ⟨by omega, h0⟩))
    rw [F.keep false i hk, F.keep true i hk]
    exact lreg i (fun h => hi (Or.inl h))
  · have h8 : 8 ≤ i.toNat ∧ i.toNat ≤ 15 :=
      Classical.byContradiction fun h => hi (Or.inr h)
    rw [F.vregs false i (by omega), F.vregs true i (by omega)]
    exact lvlo i (fun h => hi (Or.inl h))
  · exact absurd trivial hi
  · exact absurd trivial hi
  · rw [(F.wrote false).perm, (F.wrote true).perm]; exact lperm a
  · rw [(F.wrote false).vm, (F.wrote true).vm]; exact lvm a
  · have hW : ¬ W a := fun h => ha (Or.inr (hWM a h))
    rw [(F.wrote false).rd a hW, (F.wrote true).rd a hW]
    exact lmem a (fun h => ha (Or.inl h))
  · rw [F.sp, F.sp]; exact lsp
  · rw [F.pc, F.pc]; exact lreg 30#5 h30
  · rw [F.tp, F.tp]; exact ltp
  · rw [F.fpsr, F.fpsr]; exact lfpsr
  · rw [F.dit, F.dit]; exact ldit
  · rw [F.excl, F.excl]; exact lexcl
  · rw [F.st, F.st]; exact lst
  · rw [F.os, F.os]; exact los

theorem finI_abi {s S' : Bool → State} {W : BitVec 64 → Prop} (F : FinI s S' W) (b : Bool)
    (hrun : (s b).status = .Running) : AbiReturn (s b) (S' b) :=
  ⟨by rw [F.st, hrun], F.pc b, F.sp b, fun i h1 _ => F.keep b i h1,
    fun i h1 _ => by rw [F.vregs b i (by omega)]⟩

theorem finI_quiet {s S' : Bool → State} {W W' : BitVec 64 → Prop} (F : FinI s S' W)
    (hW : ∀ a, W a → W' a) (b : Bool) : Quiet W' (s b) (S' b) :=
  ⟨fun a ha => ⟨(F.wrote b).perm a, (F.wrote b).vm a, (F.wrote b).rd a (fun h => ha (hW a h))⟩,
    fun a _ => ⟨(F.wrote b).perm a, (F.wrote b).vm a⟩, F.os b, F.tp b⟩

end Q798.Init
end

section
-- module Solutions.Q806X.Q798.InitKey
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

theorem cat8 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) (j : Nat) (hj : j < 8) :
    (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0).extractLsb' (8 * j) 8 =
      [b0, b1, b2, b3, b4, b5, b6, b7][j]'(by simp; omega) := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    have : i < 8 := hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, List.getElem_cons_succ,
      List.getElem_cons_zero]
    simp (disch := omega) only [decide_eq_true, Bool.true_and, if_pos, if_neg, Nat.reduceMul]
    congr 1 <;> omega

theorem read64_byte (m : Memory) (a : BitVec 64) (j : Nat) (hj : j < 8) :
    (m.read64 a).extractLsb' (8 * j) 8 = m.read8 (a + BitVec.ofNat 64 j) := by
  unfold Mem.read64
  rw [cat8 _ _ _ _ _ _ _ _ j hj]
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem cat_lo (hi lo : BitVec 64) (j : Nat) (hj : j < 8) :
    (hi ++ lo).extractLsb' (8 * j) 8 = lo.extractLsb' (8 * j) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  have : i < 8 := hi'
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp (disch := omega) only [decide_eq_true, Bool.true_and, if_pos]

theorem cat_hi (hi lo : BitVec 64) (j : Nat) (hj : 8 ≤ j) (hj' : j < 16) :
    (hi ++ lo).extractLsb' (8 * j) 8 = hi.extractLsb' (8 * (j - 8)) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  have : i < 8 := hi'
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp (disch := omega) only [decide_eq_true, Bool.true_and, if_neg]
  congr 1; omega

theorem read128_byte (m : Memory) (a : BitVec 64) (j : Nat) (hj : j < 16) :
    (m.read128 a).extractLsb' (8 * j) 8 = m.read8 (a + BitVec.ofNat 64 j) := by
  unfold Mem.read128
  by_cases h : j < 8
  · rw [cat_lo _ _ j h, read64_byte _ _ j h]
  · rw [cat_hi _ _ j (by omega) hj, read64_byte _ _ (j - 8) (by omega),
      show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat,
      show 8 + (j - 8) = j by omega]

theorem ext_lo (v : BitVec 128) (i : Nat) (hi : i < 8) :
    (v.extractLsb' 0 64).extractLsb' (8 * i) 8 = v.extractLsb' (8 * i) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_extractLsb']
  have : j < 8 := hj
  simp (disch := omega) only [decide_eq_true, Bool.true_and]
  congr 1; omega

theorem ext_hi (v : BitVec 128) (i : Nat) (hi : i < 8) :
    (v.extractLsb' 64 64).extractLsb' (8 * i) 8 = v.extractLsb' (8 * (i + 8)) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_extractLsb']
  have : j < 8 := hj
  simp (disch := omega) only [decide_eq_true, Bool.true_and]
  congr 1; omega

theorem off_lt (a : BitVec 64) (i d n : Nat) (hi : i < d) (hd : d < 2 ^ 32)
    (hn' : n + 2 ^ 32 ≤ 2 ^ 64) :
    Off (a + BitVec.ofNat 64 i) (a + BitVec.ofNat 64 d) n := by
  unfold Off
  have e : a + BitVec.ofNat 64 i - (a + BitVec.ofNat 64 d) = BitVec.ofNat 64 i - BitVec.ofNat 64 d := by
    bv_omega
  rw [e, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem off_ge (a : BitVec 64) (i d n : Nat) (hi : d + n ≤ i) (hi' : i < 2 ^ 32) :
    Off (a + BitVec.ofNat 64 i) (a + BitVec.ofNat 64 d) n := by
  unfold Off
  have e : a + BitVec.ofNat 64 i - (a + BitVec.ofNat 64 d) = BitVec.ofNat 64 (i - d) := by
    rw [show i = d + (i - d) by omega, BitVec.ofNat_add]
    rw [show d + (i - d) - d = i - d by omega]
    bv_omega
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Byte `i` of a 16-byte store. -/
theorem read8_write128_in (m : Memory) (a : BitVec 64) (v : BitVec 128) (i : Nat) (hi : i < 16) :
    (m.write128 a v).read8 (a + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8 := by
  unfold Mem.write128
  by_cases h : i < 8
  · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
      read8_write64_off _ _ _ _ (off_lt a i 8 8 h (by omega) (by omega)),
      r8w64_in _ _ _ i h, ext_lo _ _ h]
  · have e : a + BitVec.ofNat 64 i = a + 8#64 + BitVec.ofNat 64 (i - 8) := by
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat]
      congr 2; omega
    rw [e, r8w64_in _ _ _ (i - 8) (by omega), ext_hi _ _ (by omega)]
    congr 2; omega

/-- A byte outside a 16-byte store (numerically, all below `2^32` from `a`). -/
theorem read8_write128_out (m : Memory) (a : BitVec 64) (v : BitVec 128) (i d : Nat)
    (h : i < d ∨ d + 16 ≤ i) (hi : i < 2 ^ 32) (hd : d + 8 < 2 ^ 32) :
    (m.write128 (a + BitVec.ofNat 64 d) v).read8 (a + BitVec.ofNat 64 i) =
      m.read8 (a + BitVec.ofNat 64 i) := by
  unfold Mem.write128
  have e : a + BitVec.ofNat 64 d + 8#64 = a + BitVec.ofNat 64 (d + 8) := by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat]
  rw [e]
  rcases h with h | h
  · rw [read8_write64_off _ _ _ _ (off_lt a i (d + 8) 8 (by omega) (by omega) (by omega)),
      read8_write64_off _ _ _ _ (off_lt a i d 8 (by omega) (by omega) (by omega))]
  · rw [read8_write64_off _ _ _ _ (off_ge a i (d + 8) 8 (by omega) hi),
      read8_write64_off _ _ _ _ (off_ge a i d 8 (by omega) hi)]

/-- The method's stores read back: the 32 bytes at `q + 8` are the key's. -/
theorem key_store (m1 : Memory) (q kp : BitVec 64) (t : BitVec 8) (j : Nat) (hj : j < 32) :
    (((m1.write8 (q + 0x238#64) t).write128 (q + 0x18#64) (m1.read128 (kp + 16#64))).write128
      (q + 8#64) (m1.read128 kp)).read8 (q + BitVec.ofNat 64 (8 + j)) =
      m1.read8 (kp + BitVec.ofNat 64 j) := by
  have e8 : (q + 8#64 : BitVec 64) = q + BitVec.ofNat 64 8 := rfl
  have e18 : (q + 0x18#64 : BitVec 64) = q + BitVec.ofNat 64 24 := rfl
  have e238 : (q + 0x238#64 : BitVec 64) = q + BitVec.ofNat 64 568 := rfl
  by_cases h : j < 16
  · rw [← add_add_ofNat, ← e8, read8_write128_in _ _ _ j h, read128_byte _ _ j h]
  · rw [e8, read8_write128_out _ _ _ _ _ (by omega) (by omega) (by omega),
      show 8 + j = 24 + (j - 16) by omega, ← add_add_ofNat, e18,
      read8_write128_in _ _ _ (j - 16) (by omega), read128_byte _ _ (j - 16) (by omega),
      show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_add_ofNat,
      show 16 + (j - 16) = j by omega]

/-- The tag-length byte survives the key stores. -/
theorem tag_store (m1 : Memory) (q : BitVec 64) (t : BitVec 8) (v0 v1 : BitVec 128) :
    (((m1.write8 (q + 0x238#64) t).write128 (q + 0x18#64) v0).write128 (q + 8#64) v1).read8
      (q + 0x238#64) = t := by
  have e8 : (q + 8#64 : BitVec 64) = q + BitVec.ofNat 64 8 := rfl
  have e18 : (q + 0x18#64 : BitVec 64) = q + BitVec.ofNat 64 24 := rfl
  have e238 : (q + 0x238#64 : BitVec 64) = q + BitVec.ofNat 64 568 := rfl
  rw [e8, e18, e238, read8_write128_out _ _ _ _ _ (by omega) (by omega) (by omega),
    read8_write128_out _ _ _ _ _ (by omega) (by omega) (by omega), read8_write8, if_pos rfl]

/-- The object's first word survives the method's stores. -/
theorem obj_store_read64 (m : Memory) (q A : BitVec 64) (t : BitVec 8) (v0 v1 : BitVec 128) :
    ((((m.write64 q A).write8 (q + 0x238#64) t).write128 (q + 0x18#64) v0).write128
      (q + 8#64) v1).read64 q = A := by
  have e8 : (q + 8#64 : BitVec 64) = q + BitVec.ofNat 64 8 := rfl
  have e18 : (q + 0x18#64 : BitVec 64) = q + BitVec.ofNat 64 24 := rfl
  have e238 : (q + 0x238#64 : BitVec 64) = q + BitVec.ofNat 64 568 := rfl
  refine (read64_congr (m := m.write64 q A)
    (P := fun a => ∃ i, i < 8 ∧ a = q + BitVec.ofNat 64 i) ?_ q ?_).trans
    (read64_write64_same m q A)
  · rintro a ⟨i, hi, rfl⟩
    rw [e8, e18, e238, read8_write128_out _ _ _ _ _ (by omega) (by omega) (by omega),
      read8_write128_out _ _ _ _ _ (by omega) (by omega) (by omega), read8_write8,
      if_neg (add_ofNat_ne q (by omega) (by omega) (by omega))]
  · intro i hi; exact ⟨i, hi, rfl⟩

theorem wrote_then8 {A : BitVec 64 → Prop} {m m' : Memory} {a : BitVec 64} (v : BitVec 8)
    (w : Wrote A m m') (ha : A a) (h : IsRw m a) : Wrote A m (m'.write8 a v) :=
  w.trans (Wrote.w8 v ha (w.isRw h))

theorem wrote_then128 {A : BitVec 64 → Prop} {m m' : Memory} {a : BitVec 64} (v : BitVec 128)
    (w : Wrote A m m') (ha : InSet A a 16) (h : RwN m a 16) : Wrote A m (m'.write128 a v) := by
  unfold Mem.write128
  have h1 : InSet A a 8 := fun i hi => ha i (by omega)
  have h2 : InSet A (a + 8#64) 8 := fun i hi => by
    have := ha (8 + i) (by omega)
    rwa [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat]
  have r1 : RwN m a 8 := fun i hi => h i (by omega)
  have r2 : RwN m (a + 8#64) 8 := fun i hi => by
    have := h (8 + i) (by omega)
    rwa [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat]
  exact (w.then64_q806x _ h1 r1).then64_q806x _ h2 r2

/-! ## The contract's pieces, named -/

/-- The object's bound, from `ObjOk` and `HeapOk.live`. -/
theorem obj_bound {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {sh : Shape} {s : State} (hH : HeapOk prog HInv) (hA : ApiPre HInv EInv env p sh s)
    (hobj : ObjOk p) : p.q.toNat + ctxSize ≤ 2 ^ 48 := by
  obtain ⟨h0, e, he, _, hine⟩ := hobj
  have hl := ((hH.live _ _ _ _ _ _ _ hA.1).2 e he).1
  have h1 := hine p.q ⟨h0, by unfold InRange ctxSize; omega⟩
  unfold InRange at h1
  have hq : p.q.toNat < 2 ^ 48 := by omega
  have h2 := hine (p.q + BitVec.ofNat 64 575) ⟨h0, by
    unfold InRange; rw [toNat_add_of_q806x _ _ (by omega)]; unfold ctxSize; omega⟩
  unfold InRange at h2
  rw [toNat_add_of_q806x _ _ (by omega)] at h2
  unfold ctxSize; omega

end Q798.Init
end

section
-- module Solutions.Q806X.Q798.InitB
/-!
# q798 `init`, path B: `key_len = 32`, `tag_len > 16` (the method's `ERR_put_error`)

From the method's entry (`MethodIn`):
```
1003a94 cmp x3, #0; mov w8, #16; csel x8, x8, x3, eq   ; x8 = effTagLen tag_len
1003aa0 cmp x8, #17; b.lo ...                           ; not taken
1003aa8 stp x29, x30, [sp, #-16]!
1003aac nop; adr x3, ...; mov w0, #30; mov w1, wzr; mov w2, #117; mov w4, #55; mov x29, sp
1003ac8 bl ERR_put_error
1003acc mov w0, wzr; ldp x29, x30, [sp], #16; ret
100528c cbnz w0, ...                                    ; not taken
1005290 b 10052cc                                       ; `init_tail`
```
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q798.Init

open Q789 Q789.SealErr Q791.Ctx

theorem off_of_not_inRange {q a : BitVec 64} (hq : q.toNat + 8 ≤ 2 ^ 48)
    (h : ¬ InRange q 8 a) : Off a q 8 := by
  unfold Off; unfold InRange at h; rw [BitVec.toNat_sub]
  have := a.isLt
  rcases Nat.lt_or_ge a.toNat q.toNat with h' | h'
  · omega
  · have : q.toNat + 8 ≤ a.toNat := by omega
    omega

end Q798.Init
end

section
-- module Solutions.Q806X.Q798.InitC
/-!
# q798 `init`, path C: `key_len = 32`, `tag_len ≤ 16` (success)

From the method's entry (`MethodIn`):
```
1003a94 cmp x3, #0; mov w8, #16; csel x8, x8, x3, eq   ; x8 = effTagLen tag_len
1003aa0 cmp x8, #17; b.lo 1003ad8                       ; taken
1003ad8 cmp x2, #32; b.ne ...                           ; not taken
1003ae0 ldp q1, q0, [x1]                                ; the key (secret)
1003ae4 strb w8, [x0, #0x238]
1003ae8 stur q0, [x0, #0x18]
1003aec stur q1, [x0, #8]
1003af0 mov w0, #1
1003af4 ret
100528c cbnz w0, 10052d4                                ; taken
10052d4 ldr x19, [sp, #16]; ldp x29, x30, [sp], #32; ret
```
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q798.Init

open Q789 Q789.SealErr Q791.Ctx

theorem rwN1 {m : Memory} {a : BitVec 64} (h : IsRw m a) : RwN m a MemWidth.B8.bytes := by
  intro i hi
  have : i = 0 := by simp [MemWidth.bytes] at hi; omega
  subst this; rwa [BitVec.add_zero]

end Q798.Init
end

section
-- module Solutions.Q806X.Q798.DirPre
/-!
# q798 `initDir` (`EVP_AEAD_CTX_init_with_direction`): entry facts and the prefix to the method

The same as `init` (`InitPre.lean`) with the key-length check first and the method's return site
`0x10053ac`:
```
1005370 stp x29, x30, [sp, #-32]!
1005374 ldrb w8, [x1]         ; 32
1005378 str x19, [sp, #16]
100537c mov x19, x0
1005380 mov x29, sp
1005384 cmp x3, x8
1005388 b.ne 10053b4          ; path A when taken
100538c str x1, [x19]         ; ctx->aead
1005390 ldr x8, [x1, #8]      ; 0x1003a94
1005394 cbz x8, ...           ; not taken
1005398 mov x0, x19; mov x1, x2; mov x2, x3; mov x3, x4
10053a8 blr x8
10053ac cbnz w0, 10053d8; b 10053d0
10053b4 adrp x3; add x3, x3, #0x280; mov w0, #30; mov w1, wzr; mov w2, #120; mov w4, #87
10053cc bl ERR_put_error
10053d0 mov w0, wzr; str xzr, [x19]
10053d8 ldr x19, [sp, #16]; ldp x29, x30, [sp], #32; ret
```
The `direction` argument (`x5`) is not read: `aead_chacha20_poly1305_init` has no `init_with_direction`
slot (`ldr x8, [x1, #8]` is the `init` slot and is non-null).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q798.Init

open Q789 Q789.SealErr Q791.Ctx

theorem returnSites_ctxInitDir : returnSites ctxInitDirAddr = [0x1001be4#64] := by decide +kernel

theorem returnSites_put_dirA : (0x10053d0#64 : BitVec 64) ∈ returnSites errPutAddr := by
  decide +kernel

section
variable {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : State}

theorem dir_args (hA : ApiPre HInv EInv env p (initDirShape p) s) :
    s.regs.read 0#5 = p.q ∧ s.regs.read 1#5 = aeadAddr p.ae ∧ s.regs.read 2#5 = p.key.1 ∧
      s.regs.read 3#5 = len64 p.key.2 ∧ s.regs.read 4#5 = len64 p.k1 ∧
      ∀ i : BitVec 5, i.toNat < 6 → ¬ p.sec.regs i := by
  obtain ⟨_, ⟨ha, _⟩, hreg, _⟩ := apiPre_parts hA
  refine ⟨ha 0 (by simp [initDirShape]) (by omega) (by simp [initDirShape]),
    ha 1 (by simp [initDirShape]) (by omega) (by simp [initDirShape]),
    ha 2 (by simp [initDirShape]) (by omega) (by simp [initDirShape]),
    ha 3 (by simp [initDirShape]) (by omega) (by simp [initDirShape]),
    ha 4 (by simp [initDirShape]) (by omega) (by simp [initDirShape]),
    fun i hi => hreg i (by simp [initDirShape]; omega) (by simp [initDirShape])⟩

theorem dir_key_facts (hA : ApiPre HInv EInv env p (initDirShape p) s) (hk : p.key.2 = 32) :
    p.key.1.toNat + 32 ≤ 2 ^ 48 ∧ ∀ j, j < 32 →
      IsReadable s.mem (p.key.1 + BitVec.ofNat 64 j) ∧
      ¬ stackBelow p.stackLo s.sp (p.key.1 + BitVec.ofNat 64 j) ∧
      ¬ CtxObj p.q (p.key.1 + BitVec.ofNat 64 j) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hbd, hrd, _, hall, _⟩ := hA
  have hin : p.key ∈ (initDirShape p).all := by simp [initDirShape, Shape.all]
  have hin2 : p.key ∈ (initDirShape p).ins ++ (initDirShape p).arrays := by simp [initDirShape]
  have hb := hbd _ hin
  rw [hk] at hb
  refine ⟨hb, fun j hj => ?_⟩
  have hI : InBuf p.key (p.key.1 + BitVec.ofNat 64 j) := by
    unfold InBuf InRange; rw [toNat_add_of_q806x _ _ (by omega)]; omega
  exact ⟨hrd _ hin2 _ hI, (hall _ hin _ hI).2.1, (hall _ hin _ hI).2.2.2⟩

theorem dir_keyLen_lt (hA : ApiPre HInv EInv env p (initDirShape p) s) : p.key.2 < 2 ^ 64 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hbd, _⟩ := hA
  have hin : p.key ∈ (initDirShape p).all := by simp [initDirShape, Shape.all]
  have hb := hbd _ hin
  omega

end

set_option maxHeartbeats 8000000 in
theorem dir_prefix {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk (kernelProgram k) HInv)
    {env : HeapEnv} {p : ApiArgs} {s₁ s₂ : State} {Q : (Bool → State) → Prop}
    (hpc : ∀ b, (pair s₁ s₂ b).pc = ctxInitDirAddr) (hrun : ∀ b, (pair s₁ s₂ b).status = .Running)
    (hil : ∀ b, ImageLoaded (pair s₁ s₂ b))
    (hpre : ∀ b, DirPre HInv EInv env p (pair s₁ s₂ b))
    (hlow : LowEq p.sec (pair s₁ s₂ false) (pair s₁ s₂ true))
    (hk32 : p.key.2 = 32)
    (h : ∀ U, DirMethodIn p (pair s₁ s₂) U → Reach k (pair s₁ s₂) U Q) :
    Reach k (pair s₁ s₂) (pair s₁ s₂) Q := by
  have hg : Good (pair s₁ s₂) := fun b => ⟨code_of_loaded_q806x (hil b), hrun b, (hpre b).2.1⟩
  have hdit : ∀ b, (pair s₁ s₂ b).dit = true := fun b => (hpre b).2.1
  have hA := fun b => (hpre b).2.2.2.2.1
  have hobj := (hpre false).2.2.2.2.2.1
  have hk1 := (hpre false).2.2.2.2.2.2
  have h30v : ∀ b, (pair s₁ s₂ b).regs.read 30 = 0x1001be4#64 := by
    intro b
    have hm := (hpre b).2.2.2.1
    rw [returnSites_ctxInitDir] at hm
    simpa using hm
  have hra : ∀ b (x : BitVec 64), 0x1003000 ≤ x.toNat → x ≠ (pair s₁ s₂ b).regs.read 30 := by
    intro b x hx e; rw [h30v b] at e; subst e; simp at hx
  have harg := fun b => dir_args (hA b)
  have h0 : p.q ≠ 0#64 := hobj.1
  have hb := obj_bound hH (hA false) hobj
  have hstkOk : ∀ b, StackOk p.stackLo ctxStackNeed (pair s₁ s₂ b) := by
    intro b
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hA b
    exact h
  have hlow' := hlow
  obtain ⟨lreg, lvlo, lvhi, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ :=
    hlow'
  -- the stack: `B = sp - 32`
  obtain ⟨B, hB⟩ : ∃ B, B = (pair s₁ s₂ false).sp - 32#64 := ⟨_, rfl⟩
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
  have hlo : p.stackLo.toNat + 32736 ≤ B.toNat := by unfold ctxStackNeed at hsp0; omega
  have hal : B.toNat % 16 = 0 := by have := (hpre false).2.2.1; omega
  let W : BitVec 64 → Prop := fun a => stackBelow p.stackLo (pair s₁ s₂ false).sp a ∨ CtxObj p.q a
  have hstk : ∀ b a, stackBelow p.stackLo (pair s₁ s₂ b).sp a → env.others a := by
    intro b a ha
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := hA b
    exact h a ha
  have hlive := fun b => hH.live _ _ _ _ _ _ _ (apiPre_parts (hA b)).1
  have hobjF : ∀ b a, CtxObj p.q a → IsRw (pair s₁ s₂ b).mem a ∧ ¬ env.others a ∧ ¬ InImage a := by
    intro b a ha
    obtain ⟨_, e, he, _, hine⟩ := hobj
    exact ((hlive b).2 e he).2 a (hine a ha)
  have hWimg : ∀ a, W a → ¬ InImage a := by
    rintro a (h | h)
    · exact env.others_offImage a (hstk false a h)
    · exact (hobjF false a h).2.2
  have hstkB : ∀ o, o < 32 → stackBelow p.stackLo (pair s₁ s₂ false).sp (B + BitVec.ofNat 64 o) := by
    intro o ho
    unfold stackBelow; rw [toNat_add_of_q806x _ _ (by omega)]; omega
  have hrwS : ∀ b o n, o + n ≤ 32 → RwN (pair s₁ s₂ b).mem (B + BitVec.ofNat 64 o) n := by
    intro b o n h i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs := hstkB (o + i) (by omega)
    rw [show (pair s₁ s₂ false).sp = (pair s₁ s₂ b).sp by rw [hsp b, hsp false]] at hs
    exact ((hstkOk b).2.2 _ hs).1
  have hInS : ∀ o, o + 8 ≤ 32 → InSet W (B + BitVec.ofNat 64 o) 8 := by
    intro o ho i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact Or.inl (hstkB (o + i) (by omega))
  have hInQ : InSet W p.q 8 := fun i hi => Or.inr (ctxObj_add h0 hb (by unfold ctxSize; omega))
  have hrwQ : ∀ b, RwN (pair s₁ s₂ b).mem p.q 8 := fun b i hi =>
    (hobjF b _ (ctxObj_add h0 hb (by unfold ctxSize; omega))).1
  have r0 : ∀ b, RwN (pair s₁ s₂ b).mem B 8 := fun b => by simpa using hrwS b 0 8 (by omega)
  have r8 : ∀ b, RwN (pair s₁ s₂ b).mem (B + 8#64) 8 := fun b => hrwS b 8 8 (by omega)
  have r16 : ∀ b, RwN (pair s₁ s₂ b).mem (B + 0x10#64) 8 := fun b => hrwS b 16 8 (by omega)
  have i0 : InSet W B 8 := by simpa using hInS 0 (by omega)
  have i8 : InSet W (B + 8#64) 8 := hInS 8 (by omega)
  have i16 : InSet W (B + 0x10#64) 8 := hInS 16 (by omega)
  have wr1 : ∀ b, Wrote W (pair s₁ s₂ b).mem
      (((pair s₁ s₂ b).mem.write64 B ((pair s₁ s₂ b).regs.read 29#5)).write64 (B + 8#64)
        ((pair s₁ s₂ b).regs.read 30#5)) := fun b =>
    ((Wrote.refl_q806x W _).then64_q806x _ i0 (r0 b)).then64_q806x _ i8 (r8 b)
  have wr2 : ∀ b, Wrote W (pair s₁ s₂ b).mem
      ((((pair s₁ s₂ b).mem.write64 B ((pair s₁ s₂ b).regs.read 29#5)).write64 (B + 8#64)
        ((pair s₁ s₂ b).regs.read 30#5)).write64 (B + 0x10#64) ((pair s₁ s₂ b).regs.read 19#5)) :=
    fun b => (wr1 b).then64_q806x _ i16 (r16 b)
  have hcode := fun b => code_of_loaded_q806x (hil b)
  have alB : (B &&& 0xf#64 == 0#64) = true := aligned_of_q806x _ hal
  have hspeq : ∀ b, (pair s₁ s₂ b).sp = (pair s₁ s₂ false).sp := fun b => by rw [hsp b, hsp false]
  -- stp x29, x30, [sp, #-32]!
  have eB : B + 32#64 + 0xffffffffffffffe0#64 = B + BitVec.ofNat 64 0 := by bv_omega
  refine stepStpPre_q806x 0x1005370#64 0x4370 (.gpr 29#5) (.gpr 30#5) 0xffffffffffffffe0#64
    (B + 32#64) (fun b => (pair s₁ s₂ b).regs.read 29#5) (fun b => (pair s₁ s₂ b).regs.read 30#5)
    (by rfl) rfl (by omega) (by omega) hg hpc
    (fun b => hra b _ (by decide)) (fun b => hsp b)
    (fun b => spAligned_of' (by show (pair s₁ s₂ b).sp.toNat % 16 = 0; exact (hpre b).2.2.1))
    ?_ ?_ ?_ ?_ ?_
    (by rw [eB, toNat_add_of_q806x _ _ (by omega), toNat_add_of_q806x _ _ (by omega)]; omega)
  · intro b; rw [eB]; exact hrwS b 0 8 (by omega)
  · intro b
    rw [eB, show B + BitVec.ofNat 64 0 + 8#64 = B + BitVec.ofNat 64 8 from (by bv_omega)]
    exact hrwS b 8 8 (by omega)
  · intro b; simp (config := { decide := true }) [CpuState.readReg64, rd_write_q806x]
  · intro b; simp (config := { decide := true }) [CpuState.readReg64, rd_write_q806x]
  have eB' : B + 32#64 + 0xffffffffffffffe0#64 = B := by bv_omega
  rw [eB']
  -- ldrb w8, [x1]
  obtain ⟨jk, hjk, hejk, hvjk⟩ := keyLen_slot p.ae
  refine stepLdrR 0x1005374#64 0x4374 .W32 .B8 8#5 (.Offset (.gpr 1#5) 0#64)
    (0x1000000#64 + BitVec.ofNat 64 jk) (fun _ => BitVec.ofNat 64 32) (by rfl) rfl (by omega)
    (by omega) rfl (fun b => ⟨code_wrote_q806x (hcode b) (wr1 b) hWimg, hrun b, hdit b⟩) (fun b => rfl)
    (fun b => hra b _ (by decide)) (fun b => rfl) (fun b => ?_) (fun b => ?_) (fun b => ?_) ?_
  · simp only [evalAddrMode, CpuState.readReg64]
    rw [show ((1#5 : BitVec 5) == 31#5) = false from rfl, if_neg (by simp)]
    simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, (harg b).2.1, hejk]
  · exact (rodata_read8 (imageLoaded_wrote (hil b) (wr1 b) hWimg) jk hjk).1
  · exact ldrb_val _ _ _ (by
      rw [(rodata_read8 (imageLoaded_wrote (hil b) (wr1 b) hWimg) jk hjk).2, hvjk])
  -- str x19, [sp, #16]
  refine stepStr_q806x 0x1005378#64 0x4378 .X64 (.gpr 19#5) (.Offset .sp 0x10#64) (B + 0x10#64)
    (fun b => (pair s₁ s₂ b).regs.read 19#5) (by rfl) rfl (by omega) (by omega)
    (fun b => ⟨code_wrote_q806x (hcode b) (wr1 b) hWimg, hrun b, hdit b⟩) (fun b => rfl)
    (fun b => hra b _ (by decide)) (fun b => alB) (fun b => rfl)
    (fun b => (wr1 b).rwN_q806x (r16 b))
    (fun b => by simp (config := { decide := true }) [CpuState.readReg64, rd_write_q806x]) ?_
  -- mov x19, x0
  refine stepA_q806x 0x100537c#64 0x437c (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 0#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 19#5 (t.regs.read 0#5), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨code_wrote_q806x (hcode b) (wr2 b) hWimg, hrun b, hdit b⟩) (fun b => rfl)
    (fun b => hra b _ (by decide)) (fun b => exec_movr0_q806x _ _ _ rfl rfl) ?_
  -- mov x29, sp
  refine stepA_q806x 0x1005380#64 0x4380 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false)
    (fun _ t => { t with
      regs := t.regs.write 29#5 (t.sp + BitVec.zeroExtend 64 (0#12 : BitVec 12)),
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨code_wrote_q806x (hcode b) (wr2 b) hWimg, hrun b, hdit b⟩) (fun b => rfl)
    (fun b => hra b _ (by decide)) (fun b => exec_addfromsp_q806x _ _ _ rfl) ?_
  -- cmp x3, x8
  refine stepA_q806x 0x1005384#64 0x4384 (.addSubShift .W64 .SUBS .xzr (.gpr 3#5) (.gpr 8#5) .LSL 0)
    (fun _ t => { t with
      pstate := (AddWithCarry64 (t.regs.read 3#5) (~~~(t.regs.read 8#5)) true).snd,
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨code_wrote_q806x (hcode b) (wr2 b) hWimg, hrun b, hdit b⟩) (fun b => rfl)
    (fun b => hra b _ (by decide)) (fun b => exec_cmp _ _ _ rfl rfl) ?_
  -- b.ne (not taken)
  have e3 : ∀ b, (pair s₁ s₂ b).regs.read 3#5 = 32#64 := fun b => by
    rw [(harg b).2.2.2.1, hk32]; rfl
  refine stepA_q806x 0x1005388#64 0x4388 (.bCond .NE 0x2c#64)
    (fun _ t => { t with pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨code_wrote_q806x (hcode b) (wr2 b) hWimg, hrun b, hdit b⟩) (fun b => rfl)
    (fun b => hra b _ (by decide)) (fun b => ?_) ?_
  · rw [exec_bcond]
    simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, e3, z_sub]
    try rfl
  -- str x1, [x19]
  have wr3 : ∀ b, Wrote W (pair s₁ s₂ b).mem
      (((((pair s₁ s₂ b).mem.write64 B ((pair s₁ s₂ b).regs.read 29#5)).write64 (B + 8#64)
        ((pair s₁ s₂ b).regs.read 30#5)).write64 (B + 0x10#64)
          ((pair s₁ s₂ b).regs.read 19#5)).write64 p.q (aeadAddr p.ae)) :=
    fun b => (wr2 b).then64_q806x _ hInQ (hrwQ b)
  refine stepStr_q806x 0x100538c#64 0x438c .X64 (.gpr 1#5) (.Offset (.gpr 19#5) 0#64) p.q
    (fun _ => aeadAddr p.ae) (by rfl) rfl (by omega) (by omega)
    (fun b => ⟨code_wrote_q806x (hcode b) (wr2 b) hWimg, hrun b, hdit b⟩)
    (fun b => rfl) (fun b => hra b _ (by decide)) (fun b => rfl) (fun b => ?_)
    (fun b => (wr2 b).rwN_q806x (hrwQ b))
    (fun b => by
      simp (config := { decide := true }) only [CpuState.readReg64, rd_write_q806x, ↓reduceIte,
        (harg b).2.1]; try rfl) ?_
  · simp only [evalAddrMode, CpuState.readReg64]
    rw [show ((19#5 : BitVec 5) == 31#5) = false from rfl, if_neg (by simp)]
    simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, (harg b).1, BitVec.add_zero]
  -- ldr x8, [x1, #8]
  obtain ⟨ir, hir, hear, hval⟩ := init_slot p.ae
  refine stepLdrR 0x1005390#64 0x4390 .W64 .X64 8#5 (.Offset (.gpr 1#5) 0x8#64)
    (0x1000000#64 + BitVec.ofNat 64 ir) (fun _ => 0x1003a94#64) (by rfl) rfl (by omega) (by omega)
    rfl (fun b => ⟨code_wrote_q806x (hcode b) (wr3 b) hWimg, hrun b, hdit b⟩) (fun b => rfl)
    (fun b => hra b _ (by decide)) (fun b => rfl) (fun b => ?_) (fun b => ?_) (fun b => ?_) ?_
  · simp only [evalAddrMode, CpuState.readReg64]
    rw [show ((1#5 : BitVec 5) == 31#5) = false from rfl, if_neg (by simp)]
    simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, (harg b).2.1, hear]
  · exact rodata_canRead (imageLoaded_wrote (hil b) (wr3 b) hWimg) ir 8 hir
  · show Mem.read64 _ _ = _
    rw [rodata_read64 (imageLoaded_wrote (hil b) (wr3 b) hWimg) ir hir, hval]
  -- cbz x8 (not taken)
  refine stepA_q806x 0x1005394#64 0x4394 (.cbz .W64 false (.gpr 8#5) 0x50#64)
    (fun _ t => { t with pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨code_wrote_q806x (hcode b) (wr3 b) hWimg, hrun b, hdit b⟩) (fun b => rfl)
    (fun b => hra b _ (by decide)) (fun b => exec_cbz_nz' _ _ _ rfl (by
      simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte])) ?_
  -- mov x0, x19; mov x1, x2; mov x2, x3; mov x3, x4
  refine stepA_q806x 0x1005398#64 0x4398 (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 19#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 0#5 (t.regs.read 19#5), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨code_wrote_q806x (hcode b) (wr3 b) hWimg, hrun b, hdit b⟩) (fun b => rfl)
    (fun b => hra b _ (by decide)) (fun b => exec_movr0_q806x _ _ _ rfl rfl) ?_
  refine stepA_q806x 0x100539c#64 0x439c (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 2#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 1#5 (t.regs.read 2#5), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨code_wrote_q806x (hcode b) (wr3 b) hWimg, hrun b, hdit b⟩) (fun b => rfl)
    (fun b => hra b _ (by decide)) (fun b => exec_movr0_q806x _ _ _ rfl rfl) ?_
  refine stepA_q806x 0x10053a0#64 0x43a0 (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 3#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 2#5 (t.regs.read 3#5), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨code_wrote_q806x (hcode b) (wr3 b) hWimg, hrun b, hdit b⟩) (fun b => rfl)
    (fun b => hra b _ (by decide)) (fun b => exec_movr0_q806x _ _ _ rfl rfl) ?_
  refine stepA_q806x 0x10053a4#64 0x43a4 (.logicalShift .W64 .ORR (.gpr 3#5) .xzr (.gpr 4#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 3#5 (t.regs.read 4#5), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨code_wrote_q806x (hcode b) (wr3 b) hWimg, hrun b, hdit b⟩) (fun b => rfl)
    (fun b => hra b _ (by decide)) (fun b => exec_movr0_q806x _ _ _ rfl rfl) ?_
  -- blr x8
  refine stepA_q806x 0x10053a8#64 0x43a8 (.blr (.gpr 8#5))
    (fun _ t => { t with regs := t.regs.write 30#5 (t.pc + 4#64), pc := t.regs.read 8#5 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨code_wrote_q806x (hcode b) (wr3 b) hWimg, hrun b, hdit b⟩) (fun b => rfl)
    (fun b => hra b _ (by decide)) (fun b => exec_blr' _ _ rfl) ?_
  refine h _ ⟨fun b => ?_, fun b => ?_, fun b => ?_, fun b => hrun b, fun b => hdit b,
    fun b => rfl, fun b => rfl, fun b => rfl, fun b => rfl, fun b => rfl, fun b => ?_, fun b => ?_,
    fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_,
    fun b i h5 h8 h19 h29 h30 => ?_⟩
  · subst hB; rfl
  · subst hB; rfl
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, (harg b).1]
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, (harg b).2.2.1]
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, e3]
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, (harg b).2.2.2.2.1]; rfl
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, (harg b).2.2.2.2.1]; rfl
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, (harg b).1]
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, hsp b]
    subst hB; bv_omega
  · simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; try rfl
  · have n0 : i ≠ 0#5 := by rintro rfl; simp at h5
    have n1 : i ≠ 1#5 := by rintro rfl; simp at h5
    have n2 : i ≠ 2#5 := by rintro rfl; simp at h5
    have n3 : i ≠ 3#5 := by rintro rfl; simp at h5
    simp only [rd_write_q806x, n0, n1, n2, n3, h8, h19, h29, h30, ↓reduceIte]

end Q798.Init
end

section
-- module Solutions.Q806X.Q798.DirTail
/-!
# q798 `initDir`: the shared failure tail after an `ERR_put_error`

```
10053d0 mov w0, wzr
10052d0 str xzr, [x19]        ; ctx->aead = NULL
10053d8 ldr x19, [sp, #16]
10052d8 ldp x29, x30, [sp], #32
10052dc ret
```
`dir_tail`: from the states `T` at `0x10053d0` (both failure paths reach it after their
`ERR_put_error`), the runs reach `DirQ`, given what the paths established before.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q798.Init

open Q789 Q789.SealErr Q791.Ctx

set_option maxHeartbeats 8000000 in
theorem dir_tail {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk (kernelProgram k) HInv)
    {env : HeapEnv} {p : ApiArgs} {s₁ s₂ : State}
    (hpre : ∀ b, DirPre HInv EInv env p (pair s₁ s₂ b))
    (hlow : LowEq p.sec (pair s₁ s₂ false) (pair s₁ s₂ true))
    (hdec : decide (p.key.2 = 32 ∧ p.k1 ≤ 16) = false)
    {B : BitVec 64} (hB : B = (pair s₁ s₂ false).sp - 32#64)
    {T : Bool → State} {Y : Secrets} {w : Live × List (BitVec 32)}
    (tL : ∀ b, ImageLoaded (T b)) (tR : ∀ b, (T b).status = .Running)
    (tD : ∀ b, (T b).dit = true) (tP : ∀ b, (T b).pc = 0x10053d0#64) (tS : ∀ b, (T b).sp = B)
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
    (hfin : ∀ b S', Quiet (GWO p (initDirShape p) (pair s₁ s₂ b)) (T b) S' →
      AbiReturn (pair s₁ s₂ b) S' →
      ApiPost HInv EInv env p (initDirShape p) [] w (pair s₁ s₂ b) S' ∧ EnvKept (pair s₁ s₂ b) S') :
    Reach k (pair s₁ s₂) T (DirQ HInv EInv env p (pair s₁ s₂)) := by
  have hdit : ∀ b, (pair s₁ s₂ b).dit = true := fun b => (hpre b).2.1
  have hA := fun b => (hpre b).2.2.2.2.1
  have hobj := (hpre false).2.2.2.2.2.1
  have h30v : ∀ b, (pair s₁ s₂ b).regs.read 30 = 0x1001be4#64 := by
    intro b
    have hm := (hpre b).2.2.2.1
    rw [returnSites_ctxInitDir] at hm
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
  have alB : (B &&& 0xf#64 == 0#64) = true := aligned_of_q806x _ hal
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
    unfold stackBelow; rw [toNat_add_of_q806x _ _ (by omega)]; omega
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
  have t8 : (B + 8#64).toNat = B.toNat + 8 := toNat_add_of_q806x _ 8 (by omega)
  have t16 : (B + 0x10#64).toNat = B.toNat + 16 := toNat_add_of_q806x _ 16 (by omega)
  have hq8 : p.q.toNat + 8 ≤ 2 ^ 48 := by unfold ctxSize at hb; omega
  have aq16 : Apart (B + 0x10#64) 8 p.q 8 := apart_of_lt (by omega) hq8 (by omega)
  have aq0 : Apart B 8 p.q 8 := apart_of_lt (by omega) hq8 (by omega)
  have aq8 : Apart (B + 8#64) 8 p.q 8 := apart_of_lt (by omega) hq8 (by omega)
  have hInQ : InSet (CtxObj p.q) p.q 8 := hqO
  have wQ : ∀ b, Wrote (CtxObj p.q) (T b).mem ((T b).mem.write64 p.q 0#64) := fun b =>
    (Wrote.refl_q806x _ _).then64_q806x _ hInQ (hrwQ b)
  have hOimg : ∀ a, CtxObj p.q a → ¬ InImage a := fun a h => (hobjF false a h).2.2
  have hgT : ∀ b, Code (T b).mem ∧ (T b).status = .Running ∧ (T b).dit = true := fun b =>
    ⟨code_of_loaded_q806x (tL b), tR b, tD b⟩
  -- mov w0, wzr
  refine stepA_q806x 0x10053d0#64 0x43d0 (.logicalShift .W32 .ORR (.gpr 0#5) .xzr .xzr .LSL 0)
    (fun _ t => { t with regs := t.regs.write 0#5 0#64, pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    hgT tP (fun b => hra b _ (by decide)) (fun b => exec_movwzr _ _ rfl) ?_
  -- str xzr, [x19]
  refine stepStr_q806x 0x10053d4#64 0x43d4 .X64 .xzr (.Offset (.gpr 19#5) 0#64) p.q
    (fun _ => 0#64) (by rfl) rfl (by omega) (by omega)
    (fun b => hgT b) (fun b => by show (T b).pc + 4#64 = _; rw [tP b]; rfl)
    (fun b => hra b _ (by decide)) (fun b => rfl) (fun b => ?_) (fun b => hrwQ b)
    (fun b => rfl) ?_
  · simp only [evalAddrMode, CpuState.readReg64]
    rw [show ((19#5 : BitVec 5) == 31#5) = false from rfl, if_neg (by simp)]
    simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, t19 b, BitVec.add_zero]
  refine reach_named fun Z hZ => ?_
  have zM : ∀ b, (Z b).mem = (T b).mem.write64 p.q 0#64 := fun b => by subst hZ; rfl
  have zR : ∀ b, (Z b).regs = (T b).regs.write 0#5 0#64 := fun b => by subst hZ; rfl
  have zP : ∀ b, (Z b).pc = 0x10053d8#64 := fun b => by
    subst hZ; rfl
  have zS : ∀ b, (Z b).sp = B := fun b => by subst hZ; exact tS b
  have zF : ∀ b, (Z b).status = .Running ∧ (Z b).dit = true ∧ (Z b).os = (T b).os ∧
      (Z b).tpidrEl0 = (T b).tpidrEl0 ∧ (Z b).fpsr = (T b).fpsr ∧
      (Z b).exclFails = (T b).exclFails ∧ (Z b).vregs = (T b).vregs ∧
      (Z b).pstate = (T b).pstate := fun b => by
    subst hZ; exact ⟨tR b, tD b, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have wZ : ∀ b, Wrote (CtxObj p.q) (T b).mem (Z b).mem := fun b => by rw [zM b]; exact wQ b
  have zC : ∀ b, Code (Z b).mem := fun b => code_wrote_q806x (hgT b).1 (wZ b) hOimg
  have v19 : ∀ b, (Z b).mem.read64 (B + 0x10#64) = (pair s₁ s₂ b).regs.read 19#5 := fun b => by
    rw [zM b, read64_write64_apart _ _ _ _ aq16, tM16 b]
  have v29 : ∀ b, (Z b).mem.read64 B = (pair s₁ s₂ b).regs.read 29#5 := fun b => by
    rw [zM b, read64_write64_apart _ _ _ _ aq0, tM0 b]
  have v30 : ∀ b, (Z b).mem.read64 (B + 8#64) = (pair s₁ s₂ b).regs.read 30#5 := fun b => by
    rw [zM b, read64_write64_apart _ _ _ _ aq8, tM8 b]
  -- ldr x19, [sp, #16]
  refine stepLdr 0x10053d8#64 0x43d8 .W64 .X64 19#5 (.Offset .sp 0x10#64) (B + 0x10#64)
    (fun b => (pair s₁ s₂ b).regs.read 19#5) (by rfl) rfl (by omega) (by omega) rfl
    (fun b => ⟨zC b, (zF b).1, (zF b).2.1⟩) zP
    (fun b => hra b _ (by decide))
    (fun b => by
      simp only [checkAddrSPAligned]
      exact spAligned_of' (by rw [zS b]; exact hal))
    (fun b => by simp only [evalAddrMode, CpuState.readReg64, zS b])
    (fun b => (wZ b).rwN_q806x (r16 b))
    (fun b => by simp only [ldVal, Mem.readSized]; rw [v19 b]) ?_
  -- ldp x29, x30, [sp], #32
  refine stepLdpPost 0x10053dc#64 0x43dc 29#5 30#5 0x20#64 B
    (fun b => (pair s₁ s₂ b).regs.read 29#5) (fun b => (pair s₁ s₂ b).regs.read 30#5)
    (by rfl) rfl (by omega) (by omega) rfl rfl
    (fun b => ⟨zC b, (zF b).1, (zF b).2.1⟩) (fun b => rfl)
    (fun b => hra b _ (by decide)) zS
    (fun b => spAligned_of' (by rw [zS b]; exact hal))
    (fun b => (wZ b).rwN_q806x (r0 b)) (fun b => (wZ b).rwN_q806x (r8 b))
    (fun b => by show (Z b).mem.read64 _ = _; rw [v29 b])
    (fun b => by show (Z b).mem.read64 _ = _; rw [v30 b]) ?_
    (fun b => by rw [hsp b]; exact Nat.le_refl _)
  -- ret
  refine stepA_q806x 0x10053e0#64 0x43e0 (.ret (.gpr 30#5))
    (fun _ t => { t with pc := t.regs.read 30#5 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨zC b, (zF b).1, (zF b).2.1⟩) (fun b => rfl)
    (fun b => hra b _ (by decide)) (fun b => exec_ret _) ?_
  refine reach_named fun S' hS' => ?_
  have sM : ∀ b, (S' b).mem = (Z b).mem := fun b => by subst hS'; rfl
  have sS : ∀ b, (S' b).sp = (pair s₁ s₂ b).sp := fun b => by
    subst hS'; show B + 0x20#64 = _; rw [hsp b]
  have sP : ∀ b, (S' b).pc = (pair s₁ s₂ b).regs.read 30#5 := fun b => by
    subst hS'; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
  have sF : ∀ b, (S' b).status = .Running ∧ (S' b).dit = true ∧ (S' b).os = (T b).os ∧
      (S' b).tpidrEl0 = (T b).tpidrEl0 ∧ (S' b).fpsr = (T b).fpsr ∧
      (S' b).exclFails = (T b).exclFails ∧ (S' b).vregs = (T b).vregs ∧
      (S' b).pstate = (T b).pstate := fun b => by
    subst hS'; exact zF b
  have sR : ∀ b (i : BitVec 5), (S' b).regs.read i = if i = 30#5 then (pair s₁ s₂ b).regs.read 30#5
      else if i = 29#5 then (pair s₁ s₂ b).regs.read 29#5
      else if i = 19#5 then (pair s₁ s₂ b).regs.read 19#5
      else if i = 0#5 then 0#64 else (T b).regs.read i := fun b i => by
    subst hS'; simp only [rd_write_q806x, zR b]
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
  have hq2 : ∀ b, Quiet (GWO p (initDirShape p) (pair s₁ s₂ b)) (T b) (S' b) := by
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

section
-- module Solutions.Q806X.Q798.DirA
/-!
# q798 `initDir`, path A: `key_len ≠ 32` (the API's `ERR_put_error`)

```
1005370 stp x29, x30, [sp, #-32]!; ldrb w8, [x1]; str x19, [sp, #16]; mov x19, x0; mov x29, sp
1005384 cmp x3, x8
1005388 b.ne 10053b4          ; taken
10053b4 adrp x3; add x3, x3, #0x280; mov w0, #30; mov w1, wzr; mov w2, #120; mov w4, #87
10053cc bl ERR_put_error
10053d0 ...                   ; `dir_tail`
```
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q798.Init

open Q789 Q789.SealErr Q791.Ctx

set_option maxHeartbeats 16000000 in
theorem dir_pathA {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    {env : HeapEnv} {p : ApiArgs} {s₁ s₂ : State}
    (hpc : ∀ b, (pair s₁ s₂ b).pc = ctxInitDirAddr) (hrun : ∀ b, (pair s₁ s₂ b).status = .Running)
    (hil : ∀ b, ImageLoaded (pair s₁ s₂ b))
    (hpre : ∀ b, DirPre HInv EInv env p (pair s₁ s₂ b))
    (hlow : LowEq p.sec (pair s₁ s₂ false) (pair s₁ s₂ true))
    (hk32 : p.key.2 ≠ 32) :
    Reach k (pair s₁ s₂) (pair s₁ s₂) (DirQ HInv EInv env p (pair s₁ s₂)) := by
  have hg : Good (pair s₁ s₂) := fun b => ⟨code_of_loaded_q806x (hil b), hrun b, (hpre b).2.1⟩
  have hdit : ∀ b, (pair s₁ s₂ b).dit = true := fun b => (hpre b).2.1
  have hE : ∀ b, EnvOk (pair s₁ s₂ b) := fun b => (hpre b).1
  have hA := fun b => (hpre b).2.2.2.2.1
  have hobj := (hpre false).2.2.2.2.2.1
  have h30v : ∀ b, (pair s₁ s₂ b).regs.read 30 = 0x1001be4#64 := by
    intro b
    have hm := (hpre b).2.2.2.1
    rw [returnSites_ctxInitDir] at hm
    simpa using hm
  have hra : ∀ b (x : BitVec 64), 0x1003000 ≤ x.toNat → x ≠ (pair s₁ s₂ b).regs.read 30 := by
    intro b x hx e; rw [h30v b] at e; subst e; simp at hx
  have harg := fun b => dir_args (hA b)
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
  -- the stack: `B = sp - 32`
  obtain ⟨B, hB⟩ : ∃ B, B = (pair s₁ s₂ false).sp - 32#64 := ⟨_, rfl⟩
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
  let W : BitVec 64 → Prop := fun a => stackBelow p.stackLo (pair s₁ s₂ false).sp a ∨ CtxObj p.q a
  have hstk : ∀ b a, stackBelow p.stackLo (pair s₁ s₂ b).sp a → env.others a := by
    intro b a ha
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := hA b
    exact h a ha
  have hlive := fun b => hH.live _ _ _ _ _ _ _ (apiPre_parts (hA b)).1
  have hobjF : ∀ b a, CtxObj p.q a → IsRw (pair s₁ s₂ b).mem a ∧ ¬ env.others a ∧ ¬ InImage a := by
    intro b a ha
    obtain ⟨_, e, he, _, hine⟩ := hobj
    exact ((hlive b).2 e he).2 a (hine a ha)
  have hobjL : ∀ a, CtxObj p.q a → InLive p.L a := by
    intro a ha
    obtain ⟨_, e, he, _, hine⟩ := hobj
    exact ⟨e, he, hine a ha⟩
  have hWimg : ∀ a, W a → ¬ InImage a := by
    rintro a (h | h)
    · exact env.others_offImage a (hstk false a h)
    · exact (hobjF false a h).2.2
  have hstkB : ∀ o, o < 32 → stackBelow p.stackLo (pair s₁ s₂ false).sp (B + BitVec.ofNat 64 o) := by
    intro o ho
    unfold stackBelow; rw [toNat_add_of_q806x _ _ (by omega)]; omega
  have hrwS : ∀ b o n, o + n ≤ 32 → RwN (pair s₁ s₂ b).mem (B + BitVec.ofNat 64 o) n := by
    intro b o n h i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs := hstkB (o + i) (by omega)
    rw [show (pair s₁ s₂ false).sp = (pair s₁ s₂ b).sp by rw [hsp b, hsp false]] at hs
    exact ((hstkOk b).2.2 _ hs).1
  have hInS : ∀ o, o + 8 ≤ 32 →
      InSet (stackBelow p.stackLo (pair s₁ s₂ false).sp) (B + BitVec.ofNat 64 o) 8 := by
    intro o ho i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hstkB (o + i) (by omega)
  have r0 : ∀ b, RwN (pair s₁ s₂ b).mem B 8 := fun b => by simpa using hrwS b 0 8 (by omega)
  have r8 : ∀ b, RwN (pair s₁ s₂ b).mem (B + 8#64) 8 := fun b => hrwS b 8 8 (by omega)
  have r16 : ∀ b, RwN (pair s₁ s₂ b).mem (B + 0x10#64) 8 := fun b => hrwS b 16 8 (by omega)
  have i0 := by simpa using hInS 0 (by omega)
  have i8 : InSet _ (B + 8#64) 8 := hInS 8 (by omega)
  have i16 : InSet _ (B + 0x10#64) 8 := hInS 16 (by omega)
  have wr1 : ∀ b, Wrote (stackBelow p.stackLo (pair s₁ s₂ false).sp) (pair s₁ s₂ b).mem
      (((pair s₁ s₂ b).mem.write64 B ((pair s₁ s₂ b).regs.read 29#5)).write64 (B + 8#64)
        ((pair s₁ s₂ b).regs.read 30#5)) := fun b =>
    ((Wrote.refl_q806x _ _).then64_q806x _ i0 (r0 b)).then64_q806x _ i8 (r8 b)
  have wr2 : ∀ b, Wrote (stackBelow p.stackLo (pair s₁ s₂ false).sp) (pair s₁ s₂ b).mem
      ((((pair s₁ s₂ b).mem.write64 B ((pair s₁ s₂ b).regs.read 29#5)).write64 (B + 8#64)
        ((pair s₁ s₂ b).regs.read 30#5)).write64 (B + 0x10#64) ((pair s₁ s₂ b).regs.read 19#5)) :=
    fun b => (wr1 b).then64_q806x _ i16 (r16 b)
  have hSimg : ∀ a, stackBelow p.stackLo (pair s₁ s₂ false).sp a → ¬ InImage a := fun a h =>
    env.others_offImage a (hstk false a h)
  have hcode := fun b => code_of_loaded_q806x (hil b)
  have alB : (B &&& 0xf#64 == 0#64) = true := aligned_of_q806x _ hal
  have hq8 : p.q.toNat + 8 ≤ 2 ^ 48 := by unfold ctxSize at hb; omega
  -- stp x29, x30, [sp, #-32]!
  have eB : B + 32#64 + 0xffffffffffffffe0#64 = B + BitVec.ofNat 64 0 := by bv_omega
  refine stepStpPre_q806x 0x1005370#64 0x4370 (.gpr 29#5) (.gpr 30#5) 0xffffffffffffffe0#64
    (B + 32#64) (fun b => (pair s₁ s₂ b).regs.read 29#5) (fun b => (pair s₁ s₂ b).regs.read 30#5)
    (by rfl) rfl (by omega) (by omega) hg hpc
    (fun b => hra b _ (by decide)) (fun b => hsp b)
    (fun b => spAligned_of' (by show (pair s₁ s₂ b).sp.toNat % 16 = 0; exact (hpre b).2.2.1))
    ?_ ?_ ?_ ?_ ?_
    (by rw [eB, toNat_add_of_q806x _ _ (by omega), toNat_add_of_q806x _ _ (by omega)]; omega)
  · intro b; rw [eB]; exact hrwS b 0 8 (by omega)
  · intro b
    rw [eB, show B + BitVec.ofNat 64 0 + 8#64 = B + BitVec.ofNat 64 8 from (by bv_omega)]
    exact hrwS b 8 8 (by omega)
  · intro b; simp (config := { decide := true }) [CpuState.readReg64, rd_write_q806x]
  · intro b; simp (config := { decide := true }) [CpuState.readReg64, rd_write_q806x]
  have eB' : B + 32#64 + 0xffffffffffffffe0#64 = B := by bv_omega
  rw [eB']
  -- ldrb w8, [x1]
  obtain ⟨jk, hjk, hejk, hvjk⟩ := keyLen_slot p.ae
  refine stepLdrR 0x1005374#64 0x4374 .W32 .B8 8#5 (.Offset (.gpr 1#5) 0#64)
    (0x1000000#64 + BitVec.ofNat 64 jk) (fun _ => BitVec.ofNat 64 32) (by rfl) rfl (by omega)
    (by omega) rfl (fun b => ⟨code_wrote_q806x (hcode b) (wr1 b) hSimg, hrun b, hdit b⟩) (fun b => rfl)
    (fun b => hra b _ (by decide)) (fun b => rfl) (fun b => ?_) (fun b => ?_) (fun b => ?_) ?_
  · simp only [evalAddrMode, CpuState.readReg64]
    rw [show ((1#5 : BitVec 5) == 31#5) = false from rfl, if_neg (by simp)]
    simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, (harg b).2.1, hejk]
  · exact (rodata_read8 (imageLoaded_wrote (hil b) (wr1 b) hSimg) jk hjk).1
  · exact ldrb_val _ _ _ (by
      rw [(rodata_read8 (imageLoaded_wrote (hil b) (wr1 b) hSimg) jk hjk).2, hvjk])
  -- str x19, [sp, #16]
  refine stepStr_q806x 0x1005378#64 0x4378 .X64 (.gpr 19#5) (.Offset .sp 0x10#64) (B + 0x10#64)
    (fun b => (pair s₁ s₂ b).regs.read 19#5) (by rfl) rfl (by omega) (by omega)
    (fun b => ⟨code_wrote_q806x (hcode b) (wr1 b) hSimg, hrun b, hdit b⟩) (fun b => rfl)
    (fun b => hra b _ (by decide)) (fun b => alB) (fun b => rfl)
    (fun b => (wr1 b).rwN_q806x (r16 b))
    (fun b => by simp (config := { decide := true }) [CpuState.readReg64, rd_write_q806x]) ?_
  -- mov x19, x0
  refine stepA_q806x 0x100537c#64 0x437c (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 0#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 19#5 (t.regs.read 0#5), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨code_wrote_q806x (hcode b) (wr2 b) hSimg, hrun b, hdit b⟩) (fun b => rfl)
    (fun b => hra b _ (by decide)) (fun b => exec_movr0_q806x _ _ _ rfl rfl) ?_
  -- mov x29, sp
  refine stepA_q806x 0x1005380#64 0x4380 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false)
    (fun _ t => { t with
      regs := t.regs.write 29#5 (t.sp + BitVec.zeroExtend 64 (0#12 : BitVec 12)),
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨code_wrote_q806x (hcode b) (wr2 b) hSimg, hrun b, hdit b⟩) (fun b => rfl)
    (fun b => hra b _ (by decide)) (fun b => exec_addfromsp_q806x _ _ _ rfl) ?_
  -- cmp x3, x8
  refine stepA_q806x 0x1005384#64 0x4384 (.addSubShift .W64 .SUBS .xzr (.gpr 3#5) (.gpr 8#5) .LSL 0)
    (fun _ t => { t with
      pstate := (AddWithCarry64 (t.regs.read 3#5) (~~~(t.regs.read 8#5)) true).snd,
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨code_wrote_q806x (hcode b) (wr2 b) hSimg, hrun b, hdit b⟩) (fun b => rfl)
    (fun b => hra b _ (by decide)) (fun b => exec_cmp _ _ _ rfl rfl) ?_
  -- b.ne (taken)
  have hkl := dir_keyLen_lt (hA false)
  have hne : len64 p.key.2 ≠ BitVec.ofNat 64 32 := by
    intro h
    have := congrArg BitVec.toNat h
    simp only [len64, BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt hkl] at this
    exact hk32 this
  refine stepA_q806x 0x1005388#64 0x4388 (.bCond .NE 0x2c#64)
    (fun _ t => { t with pc := t.pc + 0x2c#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨code_wrote_q806x (hcode b) (wr2 b) hSimg, hrun b, hdit b⟩) (fun b => rfl)
    (fun b => hra b _ (by decide)) (fun b => ?_) ?_
  · rw [exec_bcond]
    simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, (harg b).2.2.2.1, z_sub]
    rw [if_pos (by simpa using hne)]
  refine reach_named fun V hV => ?_
  have vM : ∀ b, (V b).mem = ((((pair s₁ s₂ b).mem.write64 B ((pair s₁ s₂ b).regs.read 29#5)).write64
      (B + 8#64) ((pair s₁ s₂ b).regs.read 30#5)).write64 (B + 0x10#64)
        ((pair s₁ s₂ b).regs.read 19#5)) := fun b => by subst hV; rfl
  have vS : ∀ b, (V b).sp = B := fun b => by subst hV; rfl
  have vP : ∀ b, (V b).pc = 0x10053b4#64 := fun b => by subst hV; rfl
  have vF : ∀ b, (V b).status = .Running ∧ (V b).dit = true ∧ (V b).os = (pair s₁ s₂ b).os ∧
      (V b).tpidrEl0 = (pair s₁ s₂ b).tpidrEl0 ∧ (V b).vregs = (pair s₁ s₂ b).vregs ∧
      (V b).fpsr = (pair s₁ s₂ b).fpsr ∧ (V b).exclFails = (pair s₁ s₂ b).exclFails := fun b => by
    subst hV; exact ⟨hrun b, hdit b, rfl, rfl, rfl, rfl, rfl⟩
  have v19 : ∀ b, (V b).regs.read 19#5 = p.q := fun b => by
    subst hV; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, (harg b).1]
  have vR : ∀ b (i : BitVec 5), i ≠ 8#5 → i ≠ 19#5 → i ≠ 29#5 →
      (V b).regs.read i = (pair s₁ s₂ b).regs.read i := fun b i h8 h19 h29 => by
    subst hV; simp only [rd_write_q806x, h8, h19, h29, ↓reduceIte]
  have wrV : ∀ b, Wrote (stackBelow p.stackLo (pair s₁ s₂ false).sp) (pair s₁ s₂ b).mem (V b).mem :=
    fun b => by rw [vM b]; exact wr2 b
  have hgV : ∀ b, Code (V b).mem ∧ (V b).status = .Running ∧ (V b).dit = true := fun b =>
    ⟨code_wrote_q806x (hcode b) (wrV b) hSimg, (vF b).1, (vF b).2.1⟩
  -- adrp x3, ...; add x3, x3, #0x280
  refine stepA_q806x 0x10053b4#64 0x43b4 (.adr true (.gpr 3#5) 0xffffffffffffb000#64)
    (fun _ t => { t with regs := t.regs.write 3#5 0x1000000#64, pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    hgV vP (fun b => hra b _ (by decide))
    (fun b => exec_adrp _ _ _ 0x10053b4#64 _ rfl (vP b) (by decide)) ?_
  refine stepA_q806x 0x10053b8#64 0x43b8 (.addSubImm .W64 .ADD (.gpr 3#5) (.gpr 3#5) 0x280#12 false)
    (fun _ t => { t with
      regs := t.regs.write 3#5 (t.regs.read 3#5 + BitVec.zeroExtend 64 (0x280#12 : BitVec 12)),
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    hgV (fun b => by simp only [vP b]; rfl) (fun b => hra b _ (by decide))
    (fun b => exec_addi _ _ _ _ rfl rfl) ?_
  -- mov w0, #30
  refine stepA_q806x 0x10053bc#64 0x43bc (.moveWide .W32 .MOVZ (.gpr 0#5) 0x001e#16 0)
    (fun _ t => { t with regs := t.regs.write 0#5 ((0x001e#16).zeroExtend 64), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    hgV (fun b => by simp only [vP b]; rfl) (fun b => hra b _ (by decide))
    (fun b => exec_movz32_q806x _ _ _ rfl) ?_
  -- mov w1, wzr
  refine stepA_q806x 0x10053c0#64 0x43c0 (.logicalShift .W32 .ORR (.gpr 1#5) .xzr .xzr .LSL 0)
    (fun _ t => { t with regs := t.regs.write 1#5 0#64, pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    hgV (fun b => by simp only [vP b]; rfl) (fun b => hra b _ (by decide))
    (fun b => exec_movwzr _ _ rfl) ?_
  -- mov w2, #120
  refine stepA_q806x 0x10053c4#64 0x43c4 (.moveWide .W32 .MOVZ (.gpr 2#5) 0x0078#16 0)
    (fun _ t => { t with regs := t.regs.write 2#5 ((0x0078#16).zeroExtend 64), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    hgV (fun b => by simp only [vP b]; rfl) (fun b => hra b _ (by decide))
    (fun b => exec_movz32_q806x _ _ _ rfl) ?_
  -- mov w4, #87
  refine stepA_q806x 0x10053c8#64 0x43c8 (.moveWide .W32 .MOVZ (.gpr 4#5) 0x0057#16 0)
    (fun _ t => { t with regs := t.regs.write 4#5 ((0x0057#16).zeroExtend 64), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    hgV (fun b => by simp only [vP b]; rfl) (fun b => hra b _ (by decide))
    (fun b => exec_movz32_q806x _ _ _ rfl) ?_
  -- bl ERR_put_error
  refine stepA_q806x 0x10053cc#64 0x43cc (.bl 0xfffffffffffffb6c#64)
    (fun _ t => { t with regs := t.regs.write 30#5 (t.pc + 4#64), pc := t.pc + 0xfffffffffffffb6c#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    hgV (fun b => by simp only [vP b]; rfl) (fun b => hra b _ (by decide))
    (fun b => exec_bl_q806x _ _) ?_
  refine reach_named fun U2 hU2 => ?_
  have uM : ∀ b, (U2 b).mem = (V b).mem := fun b => by subst hU2; rfl
  have uS : ∀ b, (U2 b).sp = B := fun b => by subst hU2; exact vS b
  have uP : ∀ b, (U2 b).pc = errPutAddr := fun b => by
    subst hU2; dsimp only; rw [vP b]; unfold errPutAddr; rfl
  have uF : ∀ b, (U2 b).status = .Running ∧ (U2 b).dit = true ∧ (U2 b).os = (pair s₁ s₂ b).os ∧
      (U2 b).tpidrEl0 = (pair s₁ s₂ b).tpidrEl0 ∧ (U2 b).vregs = (pair s₁ s₂ b).vregs ∧
      (U2 b).fpsr = (pair s₁ s₂ b).fpsr ∧ (U2 b).exclFails = (pair s₁ s₂ b).exclFails := by
    intro b
    have h := vF b
    subst hU2; exact h
  have u30 : ∀ b, (U2 b).regs.read 30#5 = 0x10053d0#64 := fun b => by
    subst hU2; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; rw [vP b]; rfl
  have u0 : ∀ b, ((U2 b).regs.read 0).setWidth 32 = BitVec.ofNat 32 30 := fun b => by
    subst hU2; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
  have u2 : ∀ b, ((U2 b).regs.read 2).setWidth 32 = BitVec.ofNat 32 120 := fun b => by
    subst hU2; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
  have uLo : ∀ i : BitVec 5, i.toNat ≤ 4 → (U2 false).regs.read i = (U2 true).regs.read i := by
    intro i hi
    have : i = 0#5 ∨ i = 1#5 ∨ i = 2#5 ∨ i = 3#5 ∨ i = 4#5 := by bv_omega
    subst hU2
    rcases this with rfl | rfl | rfl | rfl | rfl <;>
      simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
  have uK : ∀ b (i : BitVec 5), 5 ≤ i.toNat → i ≠ 30#5 →
      (U2 b).regs.read i = (V b).regs.read i := by
    intro b i h5 h30
    have n0 : i ≠ 0#5 := by rintro rfl; simp at h5
    have n1 : i ≠ 1#5 := by rintro rfl; simp at h5
    have n2 : i ≠ 2#5 := by rintro rfl; simp at h5
    have n3 : i ≠ 3#5 := by rintro rfl; simp at h5
    have n4 : i ≠ 4#5 := by rintro rfl; simp at h5
    subst hU2
    simp only [rd_write_q806x, n0, n1, n2, n3, n4, h30, ↓reduceIte]
  have wrU : ∀ b, Wrote (stackBelow p.stackLo (pair s₁ s₂ false).sp) (pair s₁ s₂ b).mem
      (U2 b).mem := fun b => by rw [uM b]; exact wrV b
  -- the call
  have hq1 : ∀ b, Quiet (GWO p (initDirShape p) (pair s₁ s₂ b)) (pair s₁ s₂ b) (U2 b) := by
    intro b
    refine ⟨fun a ha => ⟨(wrU b).perm a, (wrU b).vm a, (wrU b).rd a ?_⟩,
      fun a _ => ⟨(wrU b).perm a, (wrU b).vm a⟩, (uF b).2.2.1, (uF b).2.2.2.1⟩
    intro h
    exact ha (Or.inl (Or.inl (by rw [hspeq b]; exact h)))
  have hspU : ∀ b, (U2 b).sp.toNat ≤ (pair s₁ s₂ b).sp.toNat := fun b => by
    rw [uS b, hspeq b]; omega
  have hsec' : ∀ b a, (secG p (B + 32#64)).mem a →
      p.sec.mem a ∨ GWO p (initDirShape p) (pair s₁ s₂ b) a := by
    rintro b a (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl (Or.inl (by rw [hsp b]; exact h)))
  have hpub : ∀ i : BitVec 5, i.toNat ≤ 4 → ¬ (secG p (B + 32#64)).regs i := by
    rintro i hi ⟨h, -⟩; omega
  have h30' : ¬ (secG p (B + 32#64)).regs 30 := by
    rintro ⟨-, h | h⟩
    · exact absurd h (by decide)
    · exact h30s h
  have hOL : ∀ e ∈ p.O, e ∈ p.L := (hA false).2.2.1
  refine reach_call (hErr.put env) (putArgs p (secG p (B + 32#64)) 30 120)
    uP (fun b => (uF b).1) (fun b => imageLoaded_wrote (s := pair s₁ s₂ b) (hil b)
      (wrU b) hSimg) ?_ (fun b => ?_) ?_
    (fun b => by rw [uS b, hspeq b]; omega) (fun b w s' h => h.1.1.1)
    (fun T N hcs hilT hlT hpT => ?_)
  · intro b
    rintro (⟨-, h, -⟩ | ⟨c, h⟩ | ⟨c, h⟩)
    · rw [uP b, show (U2 b).regs.read 30 = (U2 b).regs.read 30#5 from rfl, u30 b] at h
      exact absurd h (by decide)
    · rw [(uF b).1] at h; cases h
    · rw [(uF b).1] at h; cases h
  · refine ⟨(wrU b).envOk hSimg (uF b).2.2.2.1 (hE b),
      (uF b).2.1, by rw [uS b]; exact hal, by
        show (U2 b).regs.read 30#5 ∈ _
        rw [u30 b]; exact returnSites_put_dirA,
      errCallPre_ofO hH hErr (hA b) hobj rfl (hq1 b) (hspU b)
        (by rw [uS b]; unfold errStackNeed; omega) (hsec' b) h30' 30 120, u0 b, u2 b,
      (show (30 : Nat) < 2 ^ 32 by decide), (show (120 : Nat) < 2 ^ 32 by decide),
      fun h => absurd (h.1 : (30 : Nat) = 2) (show (30 : Nat) ≠ 2 by decide), hpub⟩
  · refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun h => absurd trivial h,
      fun a => ?_, fun a => ?_, fun a ha => ?_, by rw [uS, uS], by rw [uP, uP],
      by rw [(uF false).2.2.2.1, (uF true).2.2.2.1]; exact ltp,
      by rw [(uF false).2.2.2.2.2.1, (uF true).2.2.2.2.2.1]; exact lfpsr,
      by rw [(uF false).2.1, (uF true).2.1],
      by rw [(uF false).2.2.2.2.2.2, (uF true).2.2.2.2.2.2]; exact lexcl,
      by rw [(uF false).1, (uF true).1],
      by rw [(uF false).2.2.1, (uF true).2.2.1]; exact los⟩
    · have hlt := i.isLt
      rcases Nat.lt_or_ge i.toNat 5 with h | h
      · exact uLo i (by omega)
      · have hs : ¬ p.sec.regs i := fun h' => hi ⟨h, Or.inr h'⟩
        have h29 : 29 < i.toNat := by
          rcases Nat.lt_or_ge 29 i.toNat with h' | h'
          · exact h'
          · exact absurd ⟨h, Or.inl h'⟩ hi
        rcases (by omega : i.toNat = 30 ∨ i.toNat = 31) with e | e
        · have : i = 30#5 := by bv_omega
          subst this; rw [u30, u30]
        · have : i = 31#5 := by bv_omega
          subst this
          rw [uK false _ (by decide) (by decide), uK true _ (by decide) (by decide),
            vR false _ (by decide) (by decide) (by decide),
            vR true _ (by decide) (by decide) (by decide)]
          exact lreg _ hs
    · rw [(uF false).2.2.2.2.1, (uF true).2.2.2.2.1]; exact lvlo i hi
    · rw [(uF false).2.2.2.2.1, (uF true).2.2.2.2.1]; exact lvhi i hi
    · rw [(wrU false).perm, (wrU true).perm]; exact lperm a
    · rw [(wrU false).vm, (wrU true).vm]; exact lvm a
    · have hns : ¬ stackBelow p.stackLo (pair s₁ s₂ false).sp a := fun h =>
        ha (Or.inr (by rw [hsp false] at h; exact h))
      rw [(wrU false).rd a hns, (wrU true).rd a hns]
      exact lmem a (fun h => ha (Or.inl h))
  -- after the put
  have hpost := fun b => (hpT b).2.2
  have habi := fun b => (hpost b).1.1
  have tS : ∀ b, (T b).sp = B := fun b => ((habi b).2.2.1).trans (uS b)
  have tP : ∀ b, (T b).pc = 0x10053d0#64 := fun b => ((habi b).2.1).trans (u30 b)
  have tD : ∀ b, (T b).dit = true := fun b => ((hpT b).2.1).trans (uF b).2.1
  have tK : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 →
      (T b).regs.read i = (U2 b).regs.read i := fun b i h1 h2 => (habi b).2.2.2.1 i h1 h2
  have notfp : ∀ b a, stackBelow p.stackLo (pair s₁ s₂ false).sp a → B.toNat ≤ a.toNat →
      ¬ HeapCallFp env p.L p.stackLo (U2 b) (fun a => ErrStatic a ∨ InLive p.O a) a := by
    intro b a ha hge
    have hoth := hstk false a ha
    have hni := env.others_offImage a hoth
    rintro (⟨-, h, -⟩ | h | h | h | h | h)
    · exact h hoth
    · exact hni (Q789.heapStatic_image h)
    · unfold stackBelow at h; rw [uS b] at h; omega
    · exact hni (Q789.errno_image h)
    · exact hni (Q789.errStatic_image h)
    · obtain ⟨e, he, hin⟩ := h
      exact (((hlive false).2 e (hOL e he)).2 a hin).2.1 hoth
  have tRd : ∀ b x, B.toNat ≤ x.toNat → x.toNat + 8 ≤ (pair s₁ s₂ false).sp.toNat →
      (T b).mem.read64 x = (U2 b).mem.read64 x := by
    intro b x h1 h2
    refine read64_congr (P := fun a => stackBelow p.stackLo (pair s₁ s₂ false).sp a ∧
      B.toNat ≤ a.toNat) (fun a ha => ((hpost b).1.2.1 a (notfp b a ha.1 ha.2)).2.2) x ?_
    intro i hi
    have e := toNat_add_of_q806x x i (by omega)
    refine ⟨?_, by rw [e]; omega⟩
    unfold stackBelow; rw [e]; omega
  have tPm : ∀ b a, (stackBelow p.stackLo (pair s₁ s₂ false).sp a ∨ CtxObj p.q a) →
      (T b).mem.perm a = (pair s₁ s₂ b).mem.perm a ∧
        (T b).mem.vmMeta a = (pair s₁ s₂ b).mem.vmMeta a := by
    intro b a h
    have h' := (hpost b).1.2.2.1 a (by
      rcases h with h | h
      · exact Or.inl (hstk false a h)
      · exact Or.inr ⟨hobjL a h, fun x => x⟩)
    exact ⟨h'.1.trans ((wrU b).perm a), h'.2.trans ((wrU b).vm a)⟩
  have t8 : (B + 8#64).toNat = B.toNat + 8 := toNat_add_of_q806x _ 8 (by omega)
  have t16 : (B + 0x10#64).toNat = B.toNat + 16 := toNat_add_of_q806x _ 16 (by omega)
  have a016 : Apart B 8 (B + 0x10#64) 8 := apart_of_lt (by omega) (by omega) (by omega)
  have a816 : Apart (B + 8#64) 8 (B + 0x10#64) 8 := apart_of_lt (by omega) (by omega) (by omega)
  have a08 : Apart B 8 (B + 8#64) 8 := apart_of_lt (by omega) (by omega) (by omega)
  refine dir_tail hH hpre hlow (by simp [hk32]) hB (T := T)
    (Y := errSecOut (putArgs p (secG p (B + 32#64)) 30 120) (U2 false))
    (w := (N, errPush p.Q (errPack 30 120)))
    hilT (fun b => (habi b).1) tD tP tS
    (fun b => by rw [tK b _ (by decide) (by decide), uK b _ (by decide) (by decide), v19 b])
    (fun b i h1 h2 => by
      rw [tK b i (by omega) (by omega), uK b i (by omega) (by rintro rfl; simp at h2),
        vR b i (by rintro rfl; simp at h1) (by rintro rfl; simp at h1)
          (by rintro rfl; simp at h2)])
    (fun b i h1 h2 => by rw [(habi b).2.2.2.2 i h1 h2, (uF b).2.2.2.2.1])
    (fun b => by
      rw [tRd b B (by omega) (by omega), uM b, vM b, read64_write64_apart _ _ _ _ a016,
        read64_write64_apart _ _ _ _ a08, read64_write64_same])
    (fun b => by
      rw [tRd b _ (by omega) (by omega), uM b, vM b, read64_write64_apart _ _ _ _ a816,
        read64_write64_same])
    (fun b => by rw [tRd b _ (by omega) (by omega), uM b, vM b, read64_write64_same])
    tPm hlT ?_ ?_ ?_
  · intro hs
    rintro (⟨-, h | h⟩ | h)
    · exact absurd h (by decide)
    · exact hs h
    · exact absurd h.1 (by decide)
  · rintro a ((h | h) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl (by rw [hsp false]; exact h))
    · refine Or.inr (Or.inl ?_)
      have h' : stackBelow p.stackLo (U2 false).sp a := h
      unfold stackBelow at h' ⊢
      rw [uS] at h'
      omega
  · intro b S' hq hret
    exact apiPost_putO hH hErr (hA b) hobj (hq1 b) (hspU b) (hpost b) (hpT b).1 hq hret

end Q798.Init
end

section
-- module Solutions.Q806X.Q798.DirB
/-!
# q798 `initDir`, path B: `key_len = 32`, `tag_len > 16` (the method's `ERR_put_error`)

From the method's entry (`DirMethodIn`):
```
1003a94 cmp x3, #0; mov w8, #16; csel x8, x8, x3, eq   ; x8 = effTagLen tag_len
1003aa0 cmp x8, #17; b.lo ...                           ; not taken
1003aa8 stp x29, x30, [sp, #-16]!
1003aac nop; adr x3, ...; mov w0, #30; mov w1, wzr; mov w2, #117; mov w4, #55; mov x29, sp
1003ac8 bl ERR_put_error
1003acc mov w0, wzr; ldp x29, x30, [sp], #16; ret
10053ac cbnz w0, ...                                    ; not taken
10053b0 b 10053d0                                       ; `dir_tail`
```
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q798.Init

open Q789 Q789.SealErr Q791.Ctx

set_option maxHeartbeats 16000000 in
theorem dir_pathB {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    {env : HeapEnv} {p : ApiArgs} {s₁ s₂ : State}
    (hpc : ∀ b, (pair s₁ s₂ b).pc = ctxInitDirAddr) (hrun : ∀ b, (pair s₁ s₂ b).status = .Running)
    (hil : ∀ b, ImageLoaded (pair s₁ s₂ b))
    (hpre : ∀ b, DirPre HInv EInv env p (pair s₁ s₂ b))
    (hlow : LowEq p.sec (pair s₁ s₂ false) (pair s₁ s₂ true))
    (hk32 : p.key.2 = 32) (hk16 : 16 < p.k1) :
    Reach k (pair s₁ s₂) (pair s₁ s₂) (DirQ HInv EInv env p (pair s₁ s₂)) := by
  refine dir_prefix hH hpc hrun hil hpre hlow hk32 fun U hU => ?_
  have hdit : ∀ b, (pair s₁ s₂ b).dit = true := fun b => (hpre b).2.1
  have hE : ∀ b, EnvOk (pair s₁ s₂ b) := fun b => (hpre b).1
  have hA := fun b => (hpre b).2.2.2.2.1
  have hobj := (hpre false).2.2.2.2.2.1
  have hk1 := (hpre false).2.2.2.2.2.2
  have h30v : ∀ b, (pair s₁ s₂ b).regs.read 30 = 0x1001be4#64 := by
    intro b
    have hm := (hpre b).2.2.2.1
    rw [returnSites_ctxInitDir] at hm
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
  -- the stack
  obtain ⟨B, hB⟩ : ∃ B, B = (pair s₁ s₂ false).sp - 32#64 := ⟨_, rfl⟩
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
  obtain ⟨C, hC⟩ : ∃ C, C = B - 16#64 := ⟨_, rfl⟩
  have hCn : C.toNat + 16 = B.toNat := by subst hC; rw [BitVec.toNat_sub]; simp; omega
  have eCB : C + 16#64 = B := by subst hC; bv_omega
  have halC : C.toNat % 16 = 0 := by omega
  let W : BitVec 64 → Prop := fun a => stackBelow p.stackLo (pair s₁ s₂ false).sp a ∨ CtxObj p.q a
  have hstk : ∀ b a, stackBelow p.stackLo (pair s₁ s₂ b).sp a → env.others a := by
    intro b a ha
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := hA b
    exact h a ha
  have hlive := fun b => hH.live _ _ _ _ _ _ _ (apiPre_parts (hA b)).1
  have hobjF : ∀ b a, CtxObj p.q a → IsRw (pair s₁ s₂ b).mem a ∧ ¬ env.others a ∧ ¬ InImage a := by
    intro b a ha
    obtain ⟨_, e, he, _, hine⟩ := hobj
    exact ((hlive b).2 e he).2 a (hine a ha)
  have hobjL : ∀ a, CtxObj p.q a → InLive p.L a := by
    intro a ha
    obtain ⟨_, e, he, _, hine⟩ := hobj
    exact ⟨e, he, hine a ha⟩
  have hWimg : ∀ a, W a → ¬ InImage a := by
    rintro a (h | h)
    · exact env.others_offImage a (hstk false a h)
    · exact (hobjF false a h).2.2
  -- stack bytes from `C = sp - 48`
  have hstkC : ∀ o, o < 48 → stackBelow p.stackLo (pair s₁ s₂ false).sp (C + BitVec.ofNat 64 o) := by
    intro o ho
    unfold stackBelow; rw [toNat_add_of_q806x _ _ (by omega)]; omega
  have hrwC : ∀ b o n, o + n ≤ 48 → RwN (pair s₁ s₂ b).mem (C + BitVec.ofNat 64 o) n := by
    intro b o n h i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs := hstkC (o + i) (by omega)
    rw [show (pair s₁ s₂ false).sp = (pair s₁ s₂ b).sp by rw [hsp b, hsp false]] at hs
    exact ((hstkOk b).2.2 _ hs).1
  have hInC : ∀ o, o + 8 ≤ 48 → InSet W (C + BitVec.ofNat 64 o) 8 := by
    intro o ho i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact Or.inl (hstkC (o + i) (by omega))
  have hInCs : ∀ o, o + 8 ≤ 48 →
      InSet (stackBelow p.stackLo (pair s₁ s₂ false).sp) (C + BitVec.ofNat 64 o) 8 := by
    intro o ho i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hstkC (o + i) (by omega)
  have eB0 : B = C + BitVec.ofNat 64 16 := eCB.symm
  have eB8 : B + 8#64 = C + BitVec.ofNat 64 24 := by rw [← eCB]; bv_omega
  have eB16 : B + 0x10#64 = C + BitVec.ofNat 64 32 := by rw [← eCB]; bv_omega
  have eC8 : C + 8#64 = C + BitVec.ofNat 64 8 := rfl
  have eC0 : C = C + BitVec.ofNat 64 0 := by simp
  have hInQ : InSet W p.q 8 := fun i hi => Or.inr (ctxObj_add h0 hb (by unfold ctxSize; omega))
  have hrwQ : ∀ b, RwN (pair s₁ s₂ b).mem p.q 8 := fun b i hi =>
    (hobjF b _ (ctxObj_add h0 hb (by unfold ctxSize; omega))).1
  have hq8 : p.q.toNat + 8 ≤ 2 ^ 48 := by unfold ctxSize at hb; omega
  -- the API frame and the method frame are apart from the object
  have hsep : C.toNat + 48 ≤ p.q.toNat ∨ p.q.toNat + 576 ≤ C.toNat := by
    rcases Nat.lt_or_ge (C.toNat + 47) p.q.toNat with h | h
    · exact Or.inl (by omega)
    rcases Nat.lt_or_ge C.toNat (p.q.toNat + 576) with h' | h'
    · exfalso
      rcases Nat.lt_or_ge C.toNat p.q.toNat with h'' | h''
      · have hq : stackBelow p.stackLo (pair s₁ s₂ false).sp p.q := by
          unfold stackBelow; omega
        exact (hobjF false p.q ⟨h0, by unfold InRange; unfold ctxSize; omega⟩).2.1
          (hstk false _ hq)
      · have hq : stackBelow p.stackLo (pair s₁ s₂ false).sp C := by
          unfold stackBelow; omega
        exact (hobjF false C ⟨h0, by unfold InRange; unfold ctxSize; omega⟩).2.1 (hstk false _ hq)
    · exact Or.inr h'
  have tB8 : (B + 8#64).toNat = B.toNat + 8 := toNat_add_of_q806x _ 8 (by omega)
  have tB16 : (B + 0x10#64).toNat = B.toNat + 16 := toNat_add_of_q806x _ 16 (by omega)
  have tC8 : (C + 8#64).toNat = C.toNat + 8 := toNat_add_of_q806x _ 8 (by omega)
  have aq16 : Apart (B + 0x10#64) 8 p.q 8 := apart_of_lt (by omega) hq8 (by omega)
  have aq0 : Apart B 8 p.q 8 := apart_of_lt (by omega) hq8 (by omega)
  have aq8 : Apart (B + 8#64) 8 p.q 8 := apart_of_lt (by omega) hq8 (by omega)
  have a016 : Apart B 8 (B + 0x10#64) 8 := apart_of_lt (by omega) (by omega) (by omega)
  have a816 : Apart (B + 8#64) 8 (B + 0x10#64) 8 := apart_of_lt (by omega) (by omega) (by omega)
  have a08 : Apart B 8 (B + 8#64) 8 := apart_of_lt (by omega) (by omega) (by omega)
  have aC0 : ∀ x, B.toNat ≤ x.toNat → x.toNat + 8 ≤ 2 ^ 48 → Apart x 8 C 8 := fun x h1 h2 =>
    apart_of_lt (by omega) (by omega) (by omega)
  have aC8 : ∀ x, B.toNat ≤ x.toNat → x.toNat + 8 ≤ 2 ^ 48 → Apart x 8 (C + 8#64) 8 :=
    fun x h1 h2 => apart_of_lt (by omega) (by omega) (by omega)
  have aCC : Apart C 8 (C + 8#64) 8 := apart_of_lt (by omega) (by omega) (by omega)
  -- the memory at the method's entry
  have hUm : ∀ b, (U b).mem = (((((pair s₁ s₂ b).mem.write64 B ((pair s₁ s₂ b).regs.read 29#5)).write64
      (B + 8#64) ((pair s₁ s₂ b).regs.read 30#5)).write64 (B + 0x10#64)
        ((pair s₁ s₂ b).regs.read 19#5)).write64 p.q (aeadAddr p.ae)) := by
    intro b; rw [hU.mem b, ← hB]
  have wr3 : ∀ b, Wrote W (pair s₁ s₂ b).mem (U b).mem := fun b => by
    rw [hUm b, eB16, eB8, eB0]
    exact ((((Wrote.refl_q806x W _).then64_q806x _ (hInC 16 (by omega)) (hrwC b 16 8 (by omega))).then64_q806x _
      (hInC 24 (by omega)) (hrwC b 24 8 (by omega))).then64_q806x _ (hInC 32 (by omega))
      (hrwC b 32 8 (by omega))).then64_q806x _ hInQ (hrwQ b)
  have wrS : ∀ b, Wrote (stackBelow p.stackLo (pair s₁ s₂ false).sp) (pair s₁ s₂ b).mem
      ((((pair s₁ s₂ b).mem.write64 B ((pair s₁ s₂ b).regs.read 29#5)).write64
      (B + 8#64) ((pair s₁ s₂ b).regs.read 30#5)).write64 (B + 0x10#64)
        ((pair s₁ s₂ b).regs.read 19#5)) := fun b => by
    rw [eB16, eB8, eB0]
    exact (((Wrote.refl_q806x _ _).then64_q806x _ (hInCs 16 (by omega)) (hrwC b 16 8 (by omega))).then64_q806x _
      (hInCs 24 (by omega)) (hrwC b 24 8 (by omega))).then64_q806x _ (hInCs 32 (by omega))
      (hrwC b 32 8 (by omega))
  have hcode := fun b => code_of_loaded_q806x (hil b)
  have hUc : ∀ b, Code (U b).mem := fun b => code_wrote_q806x (hcode b) (wr3 b) hWimg
  have hUsp : ∀ b, (U b).sp = B := fun b => by rw [hU.sp b, ← hB]
  -- the tag length
  have hk1' : p.k1 < 2 ^ 64 := hk1
  have heT : effTagLen p.k1 = p.k1 := by unfold effTagLen; split <;> omega
  obtain ⟨T8, hT8⟩ : ∃ T8 : BitVec 64, T8 = BitVec.ofNat 64 (effTagLen p.k1) := ⟨_, rfl⟩
  have hT8n : T8.toNat = p.k1 := by
    rw [hT8, BitVec.toNat_ofNat, heT, Nat.mod_eq_of_lt hk1']
  -- cmp x3, #0
  refine stepA_q806x 0x1003a94#64 0x2a94 (.addSubImm .W64 .SUBS .xzr (.gpr 3#5) 0#12 false)
    (fun _ t => { t with
      pstate := (AddWithCarry64 (t.regs.read 3#5) (~~~((0#12 : BitVec 12).zeroExtend 64)) true).snd,
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨hUc b, hU.st b, hU.dit b⟩) hU.pc
    (fun b => hra b _ (by decide)) (fun b => exec_cmpi _ _ _ rfl) ?_
  -- mov w8, #16
  refine stepA_q806x 0x1003a98#64 0x2a98 (.moveWide .W32 .MOVZ (.gpr 8#5) 0x0010#16 0)
    (fun _ t => { t with regs := t.regs.write 8#5 ((0x0010#16).zeroExtend 64), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨hUc b, hU.st b, hU.dit b⟩) (fun b => by simp only [hU.pc b]; rfl)
    (fun b => hra b _ (by decide)) (fun b => exec_movz32_q806x _ _ _ rfl) ?_
  -- csel x8, x8, x3, eq
  refine stepA_q806x 0x1003a9c#64 0x2a9c (.condSelect .W64 .CSEL (.gpr 8#5) (.gpr 8#5) (.gpr 3#5) .EQ)
    (fun _ t => { t with regs := t.regs.write 8#5 T8, pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨hUc b, hU.st b, hU.dit b⟩) (fun b => by simp only [hU.pc b]; rfl)
    (fun b => hra b _ (by decide)) (fun b => ?_) ?_
  · rw [exec_csel _ _ _ _ _ rfl rfl rfl]
    simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, hU.x3 b, csel_tag _ hk1', hT8]
  -- cmp x8, #17
  refine stepA_q806x 0x1003aa0#64 0x2aa0 (.addSubImm .W64 .SUBS .xzr (.gpr 8#5) 0x011#12 false)
    (fun _ t => { t with
      pstate := (AddWithCarry64 (t.regs.read 8#5) (~~~((0x011#12 : BitVec 12).zeroExtend 64)) true).snd,
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨hUc b, hU.st b, hU.dit b⟩) (fun b => by simp only [hU.pc b]; rfl)
    (fun b => hra b _ (by decide)) (fun b => exec_cmpi _ _ _ rfl) ?_
  -- b.lo (not taken)
  refine stepA_q806x 0x1003aa4#64 0x2aa4 (.bCond .CC 0x34#64)
    (fun _ t => { t with pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨hUc b, hU.st b, hU.dit b⟩) (fun b => by simp only [hU.pc b]; rfl)
    (fun b => hra b _ (by decide)) (fun b => ?_) ?_
  · rw [exec_bcond]
    simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, cc_sub]
    try rw [if_neg (by rw [hT8n]; simp; omega)]
  -- stp x29, x30, [sp, #-16]!
  have eC : B + 0xfffffffffffffff0#64 = C := by rw [hC]; bv_omega
  refine stepStpPre_q806x 0x1003aa8#64 0x2aa8 (.gpr 29#5) (.gpr 30#5) 0xfffffffffffffff0#64 B
    (fun _ => B) (fun _ => 0x10053ac#64)
    (by rfl) rfl (by omega) (by omega) (fun b => ⟨hUc b, hU.st b, hU.dit b⟩)
    (fun b => by simp only [hU.pc b]; rfl)
    (fun b => hra b _ (by decide)) (fun b => hUsp b)
    (fun b => spAligned_of' (by show (U b).sp.toNat % 16 = 0; rw [hUsp b]; exact hal))
    (fun b => by rw [eC]; exact (wr3 b).rwN_q806x (by rw [eC0]; exact hrwC b 0 8 (by omega)))
    (fun b => by rw [eC]; exact (wr3 b).rwN_q806x (hrwC b 8 8 (by omega)))
    (fun b => by
      simp (config := { decide := true }) only [CpuState.readReg64, rd_write_q806x, ↓reduceIte, hU.x29 b,
        ← hB])
    (fun b => by
      simp (config := { decide := true }) only [CpuState.readReg64, rd_write_q806x, ↓reduceIte, hU.x30 b])
    ?_ (by rw [eC]; omega)
  rw [eC]
  refine reach_named fun V hV => ?_
  have vM : ∀ b, (V b).mem = ((U b).mem.write64 C B).write64 (C + 8#64) 0x10053ac#64 := fun b => by
    subst hV; rfl
  have vS : ∀ b, (V b).sp = C := fun b => by subst hV; rfl
  have vP : ∀ b, (V b).pc = 0x1003aac#64 := fun b => by subst hV; rfl
  have vF : ∀ b, (V b).status = .Running ∧ (V b).dit = true ∧ (V b).os = (pair s₁ s₂ b).os ∧
      (V b).tpidrEl0 = (pair s₁ s₂ b).tpidrEl0 ∧ (V b).vregs = (pair s₁ s₂ b).vregs ∧
      (V b).fpsr = (pair s₁ s₂ b).fpsr ∧ (V b).exclFails = (pair s₁ s₂ b).exclFails := fun b => by
    subst hV
    exact ⟨hU.st b, hU.dit b, hU.os b, hU.tp b, hU.vregs b, hU.fpsr b, hU.excl b⟩
  have vR : ∀ b (i : BitVec 5), i ≠ 8#5 → (V b).regs.read i = (U b).regs.read i := fun b i hi => by
    subst hV; simp only [rd_write_q806x, hi, ↓reduceIte]
  have wrM : ∀ b, Wrote (stackBelow p.stackLo (pair s₁ s₂ false).sp) (U b).mem (V b).mem :=
    fun b => by
      rw [vM b]
      exact ((Wrote.refl_q806x _ _).then64_q806x _ (by rw [eC0]; exact hInCs 0 (by omega))
        (by rw [eC0]; exact (wr3 b).rwN_q806x (hrwC b 0 8 (by omega)))).then64_q806x _ (hInCs 8 (by omega))
        ((wr3 b).rwN_q806x (hrwC b 8 8 (by omega)))
  have wrV : ∀ b, Wrote W (pair s₁ s₂ b).mem (V b).mem := fun b => by
    rw [vM b]
    exact ((wr3 b).then64_q806x _ (by rw [eC0]; exact hInC 0 (by omega))
      (by rw [eC0]; exact hrwC b 0 8 (by omega))).then64_q806x _ (hInC 8 (by omega)) (hrwC b 8 8 (by omega))
  have hgV : ∀ b, Code (V b).mem ∧ (V b).status = .Running ∧ (V b).dit = true := fun b =>
    ⟨code_wrote_q806x (hcode b) (wrV b) hWimg, (vF b).1, (vF b).2.1⟩
  -- nop
  refine stepA_q806x 0x1003aac#64 0x2aac .nop (fun _ t => { t with pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    hgV vP (fun b => hra b _ (by decide)) (fun b => exec_nop _) ?_
  -- adr x3, ...
  refine stepA_q806x 0x1003ab0#64 0x2ab0 (.adr false (.gpr 3#5) 0xffffffffffffc816#64)
    (fun _ t => { t with regs := t.regs.write 3#5 (t.pc + 0xffffffffffffc816#64), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    hgV (fun b => by simp only [vP b]; rfl) (fun b => hra b _ (by decide))
    (fun b => exec_adr _ _ _ rfl) ?_
  -- mov w0, #30
  refine stepA_q806x 0x1003ab4#64 0x2ab4 (.moveWide .W32 .MOVZ (.gpr 0#5) 0x001e#16 0)
    (fun _ t => { t with regs := t.regs.write 0#5 ((0x001e#16).zeroExtend 64), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    hgV (fun b => by simp only [vP b]; rfl) (fun b => hra b _ (by decide))
    (fun b => exec_movz32_q806x _ _ _ rfl) ?_
  -- mov w1, wzr
  refine stepA_q806x 0x1003ab8#64 0x2ab8 (.logicalShift .W32 .ORR (.gpr 1#5) .xzr .xzr .LSL 0)
    (fun _ t => { t with regs := t.regs.write 1#5 0#64, pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    hgV (fun b => by simp only [vP b]; rfl) (fun b => hra b _ (by decide))
    (fun b => exec_movwzr _ _ rfl) ?_
  -- mov w2, #117
  refine stepA_q806x 0x1003abc#64 0x2abc (.moveWide .W32 .MOVZ (.gpr 2#5) 0x0075#16 0)
    (fun _ t => { t with regs := t.regs.write 2#5 ((0x0075#16).zeroExtend 64), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    hgV (fun b => by simp only [vP b]; rfl) (fun b => hra b _ (by decide))
    (fun b => exec_movz32_q806x _ _ _ rfl) ?_
  -- mov w4, #55
  refine stepA_q806x 0x1003ac0#64 0x2ac0 (.moveWide .W32 .MOVZ (.gpr 4#5) 0x0037#16 0)
    (fun _ t => { t with regs := t.regs.write 4#5 ((0x0037#16).zeroExtend 64), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    hgV (fun b => by simp only [vP b]; rfl) (fun b => hra b _ (by decide))
    (fun b => exec_movz32_q806x _ _ _ rfl) ?_
  -- mov x29, sp
  refine stepA_q806x 0x1003ac4#64 0x2ac4 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false)
    (fun _ t => { t with
      regs := t.regs.write 29#5 (t.sp + BitVec.zeroExtend 64 (0#12 : BitVec 12)),
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    hgV (fun b => by simp only [vP b]; rfl) (fun b => hra b _ (by decide))
    (fun b => exec_addfromsp_q806x _ _ _ rfl) ?_
  -- bl ERR_put_error
  refine stepA_q806x 0x1003ac8#64 0x2ac8 (.bl 0x1470#64)
    (fun _ t => { t with regs := t.regs.write 30#5 (t.pc + 4#64), pc := t.pc + 0x1470#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    hgV (fun b => by simp only [vP b]; rfl) (fun b => hra b _ (by decide))
    (fun b => exec_bl_q806x _ _) ?_
  refine reach_named fun U2 hU2 => ?_
  have uM : ∀ b, (U2 b).mem = (V b).mem := fun b => by subst hU2; rfl
  have uS : ∀ b, (U2 b).sp = C := fun b => by subst hU2; exact vS b
  have uP : ∀ b, (U2 b).pc = errPutAddr := fun b => by
    subst hU2; dsimp only; rw [vP b]; unfold errPutAddr; rfl
  have uF : ∀ b, (U2 b).status = .Running ∧ (U2 b).dit = true ∧ (U2 b).os = (pair s₁ s₂ b).os ∧
      (U2 b).tpidrEl0 = (pair s₁ s₂ b).tpidrEl0 ∧ (U2 b).vregs = (pair s₁ s₂ b).vregs ∧
      (U2 b).fpsr = (pair s₁ s₂ b).fpsr ∧ (U2 b).exclFails = (pair s₁ s₂ b).exclFails := by
    intro b
    have h := vF b
    subst hU2; exact h
  have u30 : ∀ b, (U2 b).regs.read 30#5 = 0x1003acc#64 := fun b => by
    subst hU2; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; rw [vP b]; rfl
  have u0 : ∀ b, ((U2 b).regs.read 0).setWidth 32 = BitVec.ofNat 32 30 := fun b => by
    subst hU2; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
  have u2 : ∀ b, ((U2 b).regs.read 2).setWidth 32 = BitVec.ofNat 32 117 := fun b => by
    subst hU2; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
  have uLo : ∀ i : BitVec 5, i.toNat ≤ 4 → (U2 false).regs.read i = (U2 true).regs.read i := by
    intro i hi
    have : i = 0#5 ∨ i = 1#5 ∨ i = 2#5 ∨ i = 3#5 ∨ i = 4#5 := by bv_omega
    subst hU2
    rcases this with rfl | rfl | rfl | rfl | rfl <;>
      simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    rw [vP false, vP true]
  have uK : ∀ b (i : BitVec 5), 5 ≤ i.toNat → i ≠ 29#5 → i ≠ 30#5 →
      (U2 b).regs.read i = (V b).regs.read i := by
    intro b i h5 h29 h30
    have n0 : i ≠ 0#5 := by rintro rfl; simp at h5
    have n1 : i ≠ 1#5 := by rintro rfl; simp at h5
    have n2 : i ≠ 2#5 := by rintro rfl; simp at h5
    have n3 : i ≠ 3#5 := by rintro rfl; simp at h5
    have n4 : i ≠ 4#5 := by rintro rfl; simp at h5
    subst hU2
    simp only [rd_write_q806x, n0, n1, n2, n3, n4, h29, h30, ↓reduceIte]
  have wrU : ∀ b, Wrote W (pair s₁ s₂ b).mem (U2 b).mem := fun b => by rw [uM b]; exact wrV b
  -- the call
  have hq1 : ∀ b, Quiet (GWO p (initDirShape p) (pair s₁ s₂ b)) (pair s₁ s₂ b) (U2 b) := by
    intro b
    refine ⟨fun a ha => ⟨(wrU b).perm a, (wrU b).vm a, (wrU b).rd a ?_⟩,
      fun a _ => ⟨(wrU b).perm a, (wrU b).vm a⟩, (uF b).2.2.1, (uF b).2.2.2.1⟩
    rintro (h | h)
    · exact ha (Or.inl (Or.inl (by rw [hspeq b]; exact h)))
    · exact ha (Or.inr h)
  have hspU : ∀ b, (U2 b).sp.toNat ≤ (pair s₁ s₂ b).sp.toNat := fun b => by
    rw [uS b, hspeq b]; omega
  have hsec' : ∀ b a, (secG p (B + 32#64)).mem a →
      p.sec.mem a ∨ GWO p (initDirShape p) (pair s₁ s₂ b) a := by
    rintro b a (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl (Or.inl (by rw [hsp b]; exact h)))
  have hpub : ∀ i : BitVec 5, i.toNat ≤ 4 → ¬ (secG p (B + 32#64)).regs i := by
    rintro i hi ⟨h, -⟩; omega
  have h30' : ¬ (secG p (B + 32#64)).regs 30 := by
    rintro ⟨-, h | h⟩
    · exact absurd h (by decide)
    · exact h30s h
  have hOL : ∀ e ∈ p.O, e ∈ p.L := (hA false).2.2.1
  refine reach_call (hErr.put env) (putArgs p (secG p (B + 32#64)) 30 117)
    uP (fun b => (uF b).1) (fun b => imageLoaded_wrote (s := pair s₁ s₂ b) (hil b)
      (wrU b) hWimg) ?_ (fun b => ?_) ?_
    (fun b => by rw [uS b, hspeq b]; omega) (fun b w s' h => h.1.1.1)
    (fun T N hcs hilT hlT hpT => ?_)
  · intro b
    rintro (⟨-, h, -⟩ | ⟨c, h⟩ | ⟨c, h⟩)
    · rw [uP b, show (U2 b).regs.read 30 = (U2 b).regs.read 30#5 from rfl, u30 b] at h
      exact absurd h (by decide)
    · rw [(uF b).1] at h; cases h
    · rw [(uF b).1] at h; cases h
  · refine ⟨(wrU b).envOk hWimg (uF b).2.2.2.1 (hE b),
      (uF b).2.1, by rw [uS b]; exact halC, by
        show (U2 b).regs.read 30#5 ∈ _
        rw [u30 b]; exact returnSites_put_method,
      errCallPre_ofO hH hErr (hA b) hobj rfl (hq1 b) (hspU b)
        (by rw [uS b]; unfold errStackNeed; omega) (hsec' b) h30' 30 117, u0 b, u2 b,
      (show (30 : Nat) < 2 ^ 32 by decide), (show (117 : Nat) < 2 ^ 32 by decide),
      fun h => absurd (h.1 : (30 : Nat) = 2) (show (30 : Nat) ≠ 2 by decide), hpub⟩
  · refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun h => absurd trivial h,
      fun a => ?_, fun a => ?_, fun a ha => ?_, by rw [uS, uS], by rw [uP, uP],
      by rw [(uF false).2.2.2.1, (uF true).2.2.2.1]; exact ltp,
      by rw [(uF false).2.2.2.2.2.1, (uF true).2.2.2.2.2.1]; exact lfpsr,
      by rw [(uF false).2.1, (uF true).2.1],
      by rw [(uF false).2.2.2.2.2.2, (uF true).2.2.2.2.2.2]; exact lexcl,
      by rw [(uF false).1, (uF true).1],
      by rw [(uF false).2.2.1, (uF true).2.2.1]; exact los⟩
    · have hlt := i.isLt
      rcases Nat.lt_or_ge i.toNat 5 with h | h
      · exact uLo i (by omega)
      · have hs : ¬ p.sec.regs i := fun h' => hi ⟨h, Or.inr h'⟩
        have h29 : 29 < i.toNat := by
          rcases Nat.lt_or_ge 29 i.toNat with h' | h'
          · exact h'
          · exact absurd ⟨h, Or.inl h'⟩ hi
        rcases (by omega : i.toNat = 30 ∨ i.toNat = 31) with e | e
        · have : i = 30#5 := by bv_omega
          subst this; rw [u30, u30]
        · have : i = 31#5 := by bv_omega
          subst this
          rw [uK false _ (by decide) (by decide) (by decide), uK true _ (by decide) (by decide)
            (by decide), vR false _ (by decide), vR true _ (by decide),
            hU.keep false _ (by decide) (by decide) (by decide) (by decide) (by decide),
            hU.keep true _ (by decide) (by decide) (by decide) (by decide) (by decide)]
          exact lreg _ hs
    · rw [(uF false).2.2.2.2.1, (uF true).2.2.2.2.1]; exact lvlo i hi
    · rw [(uF false).2.2.2.2.1, (uF true).2.2.2.2.1]; exact lvhi i hi
    · rw [(wrU false).perm, (wrU true).perm]; exact lperm a
    · rw [(wrU false).vm, (wrU true).vm]; exact lvm a
    · have hns : ¬ stackBelow p.stackLo (pair s₁ s₂ false).sp a := fun h =>
        ha (Or.inr (by rw [hsp false] at h; exact h))
      rw [uM false, uM true, (wrM false).rd a hns, (wrM true).rd a hns, hUm false, hUm true]
      by_cases hin : InRange p.q 8 a
      · exact r8w64_eq _ _ _ _ _ hin
      · rw [read8_write64_off _ _ _ _ (off_of_not_inRange hq8 hin),
          read8_write64_off _ _ _ _ (off_of_not_inRange hq8 hin), (wrS false).rd a hns,
          (wrS true).rd a hns]
        exact lmem a (fun h => ha (Or.inl h))
  -- after the put
  have hpost := fun b => (hpT b).2.2
  have habi := fun b => (hpost b).1.1
  have tS : ∀ b, (T b).sp = C := fun b => ((habi b).2.2.1).trans (uS b)
  have tP : ∀ b, (T b).pc = 0x1003acc#64 := fun b => ((habi b).2.1).trans (u30 b)
  have tD : ∀ b, (T b).dit = true := fun b => ((hpT b).2.1).trans (uF b).2.1
  have tK : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 →
      (T b).regs.read i = (U2 b).regs.read i := fun b i h1 h2 => (habi b).2.2.2.1 i h1 h2
  have notfp : ∀ b a, stackBelow p.stackLo (pair s₁ s₂ false).sp a → C.toNat ≤ a.toNat →
      ¬ HeapCallFp env p.L p.stackLo (U2 b) (fun a => ErrStatic a ∨ InLive p.O a) a := by
    intro b a ha hge
    have hoth := hstk false a ha
    have hni := env.others_offImage a hoth
    rintro (⟨-, h, -⟩ | h | h | h | h | h)
    · exact h hoth
    · exact hni (Q789.heapStatic_image h)
    · unfold stackBelow at h; rw [uS b] at h; omega
    · exact hni (Q789.errno_image h)
    · exact hni (Q789.errStatic_image h)
    · obtain ⟨e, he, hin⟩ := h
      exact (((hlive false).2 e (hOL e he)).2 a hin).2.1 hoth
  have tRd : ∀ b x, C.toNat ≤ x.toNat → x.toNat + 8 ≤ (pair s₁ s₂ false).sp.toNat →
      (T b).mem.read64 x = (U2 b).mem.read64 x := by
    intro b x h1 h2
    refine read64_congr (P := fun a => stackBelow p.stackLo (pair s₁ s₂ false).sp a ∧
      C.toNat ≤ a.toNat) (fun a ha => ((hpost b).1.2.1 a (notfp b a ha.1 ha.2)).2.2) x ?_
    intro i hi
    have e := toNat_add_of_q806x x i (by omega)
    refine ⟨?_, by rw [e]; omega⟩
    unfold stackBelow; rw [e]; omega
  have tPm : ∀ b a, (stackBelow p.stackLo (pair s₁ s₂ false).sp a ∨ CtxObj p.q a) →
      (T b).mem.perm a = (pair s₁ s₂ b).mem.perm a ∧
        (T b).mem.vmMeta a = (pair s₁ s₂ b).mem.vmMeta a := by
    intro b a h
    have h' := (hpost b).1.2.2.1 a (by
      rcases h with h | h
      · exact Or.inl (hstk false a h)
      · exact Or.inr ⟨hobjL a h, fun x => x⟩)
    exact ⟨h'.1.trans ((wrU b).perm a), h'.2.trans ((wrU b).vm a)⟩
  have tRw : ∀ b o, o + 8 ≤ 48 → RwN (T b).mem (C + BitVec.ofNat 64 o) 8 := fun b o ho i hi =>
    isRw_congr (tPm b _ (Or.inl (by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hstkC (o + i) (by omega))))
      (hrwC b o 8 ho i hi)
  have tvC0 : ∀ b, (T b).mem.read64 C = B := fun b => by
    rw [tRd b C (Nat.le_refl _) (by omega), uM b, vM b, read64_write64_apart _ _ _ _ aCC,
      read64_write64_same]
  have tvC8 : ∀ b, (T b).mem.read64 (C + 8#64) = 0x10053ac#64 := fun b => by
    rw [tRd b _ (by omega) (by omega), uM b, vM b, read64_write64_same]
  have hgT : ∀ b, Code (T b).mem ∧ (T b).status = .Running ∧ (T b).dit = true := fun b =>
    ⟨code_of_loaded_q806x (hilT b), (habi b).1, tD b⟩
  -- mov w0, wzr
  refine stepA_q806x 0x1003acc#64 0x2acc (.logicalShift .W32 .ORR (.gpr 0#5) .xzr .xzr .LSL 0)
    (fun _ t => { t with regs := t.regs.write 0#5 0#64, pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    hgT tP (fun b => hra b _ (by decide)) (fun b => exec_movwzr _ _ rfl) ?_
  -- ldp x29, x30, [sp], #16
  refine stepLdpPost 0x1003ad0#64 0x2ad0 29#5 30#5 0x10#64 C
    (fun _ => B) (fun _ => 0x10053ac#64)
    (by rfl) rfl (by omega) (by omega) rfl rfl
    (fun b => hgT b) (fun b => by show (T b).pc + 4#64 = _; rw [tP b]; rfl)
    (fun b => hra b _ (by decide)) tS
    (fun b => spAligned_of' (by show (T b).sp.toNat % 16 = 0; rw [tS b]; exact halC))
    (fun b => by rw [eC0]; exact tRw b 0 (by omega)) (fun b => tRw b 8 (by omega))
    (fun b => tvC0 b) (fun b => tvC8 b) ?_
    (fun b => by rw [eCB, hspeq b]; omega)
  -- ret
  refine stepA_q806x 0x1003ad4#64 0x2ad4 (.ret (.gpr 30#5))
    (fun _ t => { t with pc := t.regs.read 30#5 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => hgT b) (fun b => rfl) (fun b => hra b _ (by decide)) (fun b => exec_ret _) ?_
  -- cbnz w0 (not taken)
  refine stepA_q806x 0x10053ac#64 0x43ac (.cbz .W32 true (.gpr 0#5) 0x2c#64)
    (fun _ t => { t with pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => hgT b)
    (fun b => by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte])
    (fun b => hra b _ (by decide)) (fun b => ?_) ?_
  · rw [exec_cbnz32 _ _ _ rfl]
    simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    try rfl
  -- b 10053d0
  refine stepA_q806x 0x10053b0#64 0x43b0 (.b 0x20#64)
    (fun _ t => { t with pc := t.pc + 0x20#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => hgT b)
    (fun b => by simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; try rfl)
    (fun b => hra b _ (by decide)) (fun b => exec_b _ _) ?_
  refine reach_named fun T' hT' => ?_
  have t'M : ∀ b, (T' b).mem = (T b).mem := fun b => by subst hT'; rfl
  have t'S : ∀ b, (T' b).sp = B := fun b => by subst hT'; exact eCB
  have t'P : ∀ b, (T' b).pc = 0x10053d0#64 := fun b => by
    subst hT'; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]; try rfl
  have t'F : ∀ b, (T' b).status = .Running ∧ (T' b).dit = true ∧ (T' b).os = (T b).os ∧
      (T' b).tpidrEl0 = (T b).tpidrEl0 ∧ (T' b).vregs = (T b).vregs ∧
      (T' b).fpsr = (T b).fpsr ∧ (T' b).exclFails = (T b).exclFails ∧
      (T' b).pstate = (T b).pstate := fun b => by
    subst hT'; exact ⟨(habi b).1, tD b, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have t'R : ∀ b (i : BitVec 5), (T' b).regs.read i = if i = 30#5 then 0x10053ac#64
      else if i = 29#5 then B else if i = 0#5 then 0#64 else (T b).regs.read i := fun b i => by
    subst hT'; simp only [rd_write_q806x]
  have t'K : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 28 →
      (T' b).regs.read i = (V b).regs.read i := by
    intro b i h1 h2
    have n0 : i ≠ 0#5 := by rintro rfl; simp at h1
    have n29 : i ≠ 29#5 := by rintro rfl; simp at h2
    have n30 : i ≠ 30#5 := by rintro rfl; simp at h2
    rw [t'R, if_neg n30, if_neg n29, if_neg n0, tK b i h1 (by omega), uK b i (by omega) n29 n30]
  have hY := hlT
  obtain ⟨treg, tvlo, tvhi, tfl, tperm, tvm, tmem, tsp, tpc, ttp, tfpsr, tdit, texcl, tst, tos⟩ :=
    hlT
  refine dir_tail hH hpre hlow (by simp; omega) hB (T := T')
    (Y := errSecOut (putArgs p (secG p (B + 32#64)) 30 117) (U2 false))
    (w := (N, errPush p.Q (errPack 30 117)))
    (fun b => imageLoaded_wrote (s := T b) (A := fun _ => False) (hilT b)
      (by rw [t'M b]; exact Wrote.refl_q806x _ _) (fun _ h => h.elim))
    (fun b => (t'F b).1) (fun b => (t'F b).2.1) t'P t'S
    (fun b => by
      rw [t'K b _ (by decide) (by decide), vR b _ (by decide), hU.x19 b])
    (fun b i h1 h2 => by
      rw [t'K b i (by omega) h2, vR b i (by rintro rfl; simp at h1), hU.keep b i (by omega)
        (by rintro rfl; simp at h1) (by rintro rfl; simp at h1) (by rintro rfl; simp at h2)
        (by rintro rfl; simp at h2)])
    (fun b i h1 h2 => by
      rw [(t'F b).2.2.2.2.1, (habi b).2.2.2.2 i h1 h2, (uF b).2.2.2.2.1])
    (fun b => by
      rw [t'M b, tRd b B (by omega) (by omega), uM b, vM b,
        read64_write64_apart _ _ _ _ (aC8 B (Nat.le_refl _) (by omega)),
        read64_write64_apart _ _ _ _ (aC0 B (Nat.le_refl _) (by omega)), hUm b,
        read64_write64_apart _ _ _ _ aq0, read64_write64_apart _ _ _ _ a016,
        read64_write64_apart _ _ _ _ a08, read64_write64_same])
    (fun b => by
      rw [t'M b, tRd b _ (by omega) (by omega), uM b, vM b,
        read64_write64_apart _ _ _ _ (aC8 _ (by omega) (by omega)),
        read64_write64_apart _ _ _ _ (aC0 _ (by omega) (by omega)), hUm b,
        read64_write64_apart _ _ _ _ aq8, read64_write64_apart _ _ _ _ a816,
        read64_write64_same])
    (fun b => by
      rw [t'M b, tRd b _ (by omega) (by omega), uM b, vM b,
        read64_write64_apart _ _ _ _ (aC8 _ (by omega) (by omega)),
        read64_write64_apart _ _ _ _ (aC0 _ (by omega) (by omega)), hUm b,
        read64_write64_apart _ _ _ _ aq16, read64_write64_same])
    (fun b a h => by rw [t'M b]; exact tPm b a h)
    ?_ ?_ ?_ ?_
  · refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun h => ?_, fun a => ?_, fun a => ?_,
      fun a ha => ?_, by rw [t'S, t'S], by rw [t'P, t'P],
      by rw [(t'F false).2.2.2.1, (t'F true).2.2.2.1]; exact ttp,
      by rw [(t'F false).2.2.2.2.2.1, (t'F true).2.2.2.2.2.1]; exact tfpsr,
      by rw [(t'F false).2.1, (t'F true).2.1],
      by rw [(t'F false).2.2.2.2.2.2.1, (t'F true).2.2.2.2.2.2.1]; exact texcl,
      by rw [(t'F false).1, (t'F true).1],
      by rw [(t'F false).2.2.1, (t'F true).2.2.1]; exact tos⟩
    · rw [t'R, t'R]
      by_cases e30 : i = 30#5
      · rw [if_pos e30, if_pos e30]
      rw [if_neg e30, if_neg e30]
      by_cases e29 : i = 29#5
      · rw [if_pos e29, if_pos e29]
      rw [if_neg e29, if_neg e29]
      by_cases e0 : i = 0#5
      · rw [if_pos e0, if_pos e0]
      rw [if_neg e0, if_neg e0]
      exact treg i hi
    · rw [(t'F false).2.2.2.2.1, (t'F true).2.2.2.2.1]; exact tvlo i hi
    · rw [(t'F false).2.2.2.2.1, (t'F true).2.2.2.2.1]; exact tvhi i hi
    · rw [(t'F false).2.2.2.2.2.2.2, (t'F true).2.2.2.2.2.2.2]; exact tfl h
    · rw [t'M, t'M]; exact tperm a
    · rw [t'M, t'M]; exact tvm a
    · rw [t'M, t'M]; exact tmem a ha
  · intro hs
    rintro (⟨-, h | h⟩ | h)
    · exact absurd h (by decide)
    · exact hs h
    · exact absurd h.1 (by decide)
  · rintro a ((h | h) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl (by rw [hsp false]; exact h))
    · refine Or.inr (Or.inl ?_)
      have h' : stackBelow p.stackLo (U2 false).sp a := h
      unfold stackBelow at h' ⊢
      rw [uS] at h'
      omega
  · intro b S' hq hret
    obtain ⟨hmf, hpk, hos, htp⟩ := hq
    have hq' : Quiet (GWO p (initDirShape p) (pair s₁ s₂ b)) (T b) S' :=
      ⟨fun a ha => by rw [← t'M b]; exact hmf a ha, fun a ha => by rw [← t'M b]; exact hpk a ha,
        by rw [hos, (t'F b).2.2.1], by rw [htp, (t'F b).2.2.2.1]⟩
    exact apiPost_putO hH hErr (hA b) hobj (hq1 b) (hspU b) (hpost b) (hpT b).1 hq' hret

end Q798.Init
end

section
-- module Solutions.Q806X.Q798.DirC
/-!
# q798 `initDir`, path C: `key_len = 32`, `tag_len ≤ 16` (success)

From the method's entry (`DirMethodIn`):
```
1003a94 cmp x3, #0; mov w8, #16; csel x8, x8, x3, eq   ; x8 = effTagLen tag_len
1003aa0 cmp x8, #17; b.lo 1003ad8                       ; taken
1003ad8 cmp x2, #32; b.ne ...                           ; not taken
1003ae0 ldp q1, q0, [x1]                                ; the key (secret)
1003ae4 strb w8, [x0, #0x238]
1003ae8 stur q0, [x0, #0x18]
1003aec stur q1, [x0, #8]
1003af0 mov w0, #1
1003af4 ret
10053ac cbnz w0, 10053d8                                ; taken
10053d8 ldr x19, [sp, #16]; ldp x29, x30, [sp], #32; ret
```
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q798.Init

open Q789 Q789.SealErr Q791.Ctx

set_option maxHeartbeats 16000000 in
theorem dir_pathC {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv)
    {env : HeapEnv} {p : ApiArgs} {s₁ s₂ : State}
    (hpc : ∀ b, (pair s₁ s₂ b).pc = ctxInitDirAddr) (hrun : ∀ b, (pair s₁ s₂ b).status = .Running)
    (hil : ∀ b, ImageLoaded (pair s₁ s₂ b))
    (hpre : ∀ b, DirPre HInv EInv env p (pair s₁ s₂ b))
    (hlow : LowEq p.sec (pair s₁ s₂ false) (pair s₁ s₂ true))
    (hk32 : p.key.2 = 32) (hk16 : p.k1 ≤ 16) :
    Reach k (pair s₁ s₂) (pair s₁ s₂) (DirQ HInv EInv env p (pair s₁ s₂)) := by
  refine dir_prefix hH hpc hrun hil hpre hlow hk32 fun U hU => ?_
  have hdit : ∀ b, (pair s₁ s₂ b).dit = true := fun b => (hpre b).2.1
  have hA := fun b => (hpre b).2.2.2.2.1
  have hobj := (hpre false).2.2.2.2.2.1
  have hk1 := (hpre false).2.2.2.2.2.2
  have h30v : ∀ b, (pair s₁ s₂ b).regs.read 30 = 0x1001be4#64 := by
    intro b
    have hm := (hpre b).2.2.2.1
    rw [returnSites_ctxInitDir] at hm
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
  have hlsp := hlow.2.2.2.2.2.2.2.1
  -- the stack
  obtain ⟨B, hB⟩ : ∃ B, B = (pair s₁ s₂ false).sp - 32#64 := ⟨_, rfl⟩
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
    · exact hlsp.symm.trans e0
  have hspeq : ∀ b, (pair s₁ s₂ b).sp = (pair s₁ s₂ false).sp := fun b => by rw [hsp b, hsp false]
  have hlo : p.stackLo.toNat + 32736 ≤ B.toNat := by unfold ctxStackNeed at hsp0; omega
  have hal : B.toNat % 16 = 0 := by have := (hpre false).2.2.1; omega
  have alB : (B &&& 0xf#64 == 0#64) = true := aligned_of_q806x _ hal
  let W : BitVec 64 → Prop := fun a => stackBelow p.stackLo (pair s₁ s₂ false).sp a ∨ CtxObj p.q a
  have hstk : ∀ b a, stackBelow p.stackLo (pair s₁ s₂ b).sp a → env.others a := by
    intro b a ha
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := hA b
    exact h a ha
  have hlive := fun b => hH.live _ _ _ _ _ _ _ (apiPre_parts (hA b)).1
  have hobjF : ∀ b a, CtxObj p.q a → IsRw (pair s₁ s₂ b).mem a ∧ ¬ env.others a ∧ ¬ InImage a := by
    intro b a ha
    obtain ⟨_, e, he, _, hine⟩ := hobj
    exact ((hlive b).2 e he).2 a (hine a ha)
  have hWimg : ∀ a, W a → ¬ InImage a := by
    rintro a (h | h)
    · exact env.others_offImage a (hstk false a h)
    · exact (hobjF false a h).2.2
  have hstkB : ∀ o, o < 32 → stackBelow p.stackLo (pair s₁ s₂ false).sp (B + BitVec.ofNat 64 o) := by
    intro o ho
    unfold stackBelow; rw [toNat_add_of_q806x _ _ (by omega)]; omega
  have hrwS : ∀ b o n, o + n ≤ 32 → RwN (pair s₁ s₂ b).mem (B + BitVec.ofNat 64 o) n := by
    intro b o n h i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs := hstkB (o + i) (by omega)
    rw [show (pair s₁ s₂ false).sp = (pair s₁ s₂ b).sp by rw [hsp b, hsp false]] at hs
    exact ((hstkOk b).2.2 _ hs).1
  have hInS : ∀ o, o + 8 ≤ 32 → InSet W (B + BitVec.ofNat 64 o) 8 := by
    intro o ho i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact Or.inl (hstkB (o + i) (by omega))
  have hInQ : InSet W p.q 8 := fun i hi => Or.inr (ctxObj_add h0 hb (by unfold ctxSize; omega))
  have hrwQ : ∀ b, RwN (pair s₁ s₂ b).mem p.q 8 := fun b i hi =>
    (hobjF b _ (ctxObj_add h0 hb (by unfold ctxSize; omega))).1
  have r0 : ∀ b, RwN (pair s₁ s₂ b).mem B 8 := fun b => by simpa using hrwS b 0 8 (by omega)
  have r8 : ∀ b, RwN (pair s₁ s₂ b).mem (B + 8#64) 8 := fun b => hrwS b 8 8 (by omega)
  have r16 : ∀ b, RwN (pair s₁ s₂ b).mem (B + 0x10#64) 8 := fun b => hrwS b 16 8 (by omega)
  have i0 : InSet W B 8 := by simpa using hInS 0 (by omega)
  have i8 : InSet W (B + 8#64) 8 := hInS 8 (by omega)
  have i16 : InSet W (B + 0x10#64) 8 := hInS 16 (by omega)
  have hUm : ∀ b, (U b).mem = (((((pair s₁ s₂ b).mem.write64 B ((pair s₁ s₂ b).regs.read 29#5)).write64
      (B + 8#64) ((pair s₁ s₂ b).regs.read 30#5)).write64 (B + 0x10#64)
        ((pair s₁ s₂ b).regs.read 19#5)).write64 p.q (aeadAddr p.ae)) := by
    intro b; rw [hU.mem b, ← hB]
  have wr3 : ∀ b, Wrote W (pair s₁ s₂ b).mem (U b).mem := fun b => by
    rw [hUm b]
    exact ((((Wrote.refl_q806x W _).then64_q806x _ i0 (r0 b)).then64_q806x _ i8 (r8 b)).then64_q806x _ i16
      (r16 b)).then64_q806x _ hInQ (hrwQ b)
  have hcode := fun b => code_of_loaded_q806x (hil b)
  have hUc : ∀ b, Code (U b).mem := fun b => code_wrote_q806x (hcode b) (wr3 b) hWimg
  -- the method's facts
  have hk1' : p.k1 < 2 ^ 64 := hk1
  have he16 : effTagLen p.k1 ≤ 16 := (effTagLen_le p.k1).2 hk16
  obtain ⟨T8, hT8⟩ : ∃ T8 : BitVec 64, T8 = BitVec.ofNat 64 (effTagLen p.k1) := ⟨_, rfl⟩
  have hkf := fun b => dir_key_facts (hA b) hk32
  have hkb := (hkf false).1
  have hq568 : CtxObj p.q (p.q + 0x238#64) := ctxObj_add h0 hb (i := 568) (by unfold ctxSize; omega)
  have hInQ16 : ∀ o, o + 16 ≤ 576 → InSet W (p.q + BitVec.ofNat 64 o) 16 := by
    intro o ho i hi
    rw [add_add_ofNat]
    exact Or.inr (ctxObj_add h0 hb (by unfold ctxSize; omega))
  have hrwQ16 : ∀ b o, o + 16 ≤ 576 → RwN (pair s₁ s₂ b).mem (p.q + BitVec.ofNat 64 o) 16 := by
    intro b o ho i hi
    rw [add_add_ofNat]
    exact (hobjF b _ (ctxObj_add h0 hb (by unfold ctxSize; omega))).1
  let M6 : Bool → Memory := fun b =>
    ((((U b).mem.write8 (p.q + 0x238#64) (T8.truncate 8)).write128 (p.q + 0x18#64)
      ((U b).mem.read128 (p.key.1 + 16#64))).write128 (p.q + 8#64) ((U b).mem.read128 p.key.1))
  have wA : ∀ b, Wrote W (pair s₁ s₂ b).mem ((U b).mem.write8 (p.q + 0x238#64) (T8.truncate 8)) :=
    fun b => wrote_then8 _ (wr3 b) (Or.inr hq568) (hobjF b _ hq568).1
  have wB : ∀ b, Wrote W (pair s₁ s₂ b).mem (((U b).mem.write8 (p.q + 0x238#64)
      (T8.truncate 8)).write128 (p.q + 0x18#64) ((U b).mem.read128 (p.key.1 + 16#64))) :=
    fun b => wrote_then128 _ (wA b) (hInQ16 24 (by omega)) (hrwQ16 b 24 (by omega))
  have wC : ∀ b, Wrote W (pair s₁ s₂ b).mem (M6 b) :=
    fun b => wrote_then128 _ (wB b) (hInQ16 8 (by omega)) (hrwQ16 b 8 (by omega))
  -- cmp x3, #0
  refine stepA_q806x 0x1003a94#64 0x2a94 (.addSubImm .W64 .SUBS .xzr (.gpr 3#5) 0#12 false)
    (fun _ t => { t with
      pstate := (AddWithCarry64 (t.regs.read 3#5) (~~~((0#12 : BitVec 12).zeroExtend 64)) true).snd,
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨hUc b, hU.st b, hU.dit b⟩) hU.pc
    (fun b => hra b _ (by decide)) (fun b => exec_cmpi _ _ _ rfl) ?_
  -- mov w8, #16
  refine stepA_q806x 0x1003a98#64 0x2a98 (.moveWide .W32 .MOVZ (.gpr 8#5) 0x0010#16 0)
    (fun _ t => { t with regs := t.regs.write 8#5 ((0x0010#16).zeroExtend 64), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨hUc b, hU.st b, hU.dit b⟩) (fun b => by simp only [hU.pc b]; rfl)
    (fun b => hra b _ (by decide)) (fun b => exec_movz32_q806x _ _ _ rfl) ?_
  -- csel x8, x8, x3, eq
  refine stepA_q806x 0x1003a9c#64 0x2a9c (.condSelect .W64 .CSEL (.gpr 8#5) (.gpr 8#5) (.gpr 3#5) .EQ)
    (fun _ t => { t with regs := t.regs.write 8#5 T8, pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨hUc b, hU.st b, hU.dit b⟩) (fun b => by simp only [hU.pc b]; rfl)
    (fun b => hra b _ (by decide)) (fun b => ?_) ?_
  · rw [exec_csel _ _ _ _ _ rfl rfl rfl]
    simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, hU.x3 b, csel_tag _ hk1', hT8]
  -- cmp x8, #17
  refine stepA_q806x 0x1003aa0#64 0x2aa0 (.addSubImm .W64 .SUBS .xzr (.gpr 8#5) 0x011#12 false)
    (fun _ t => { t with
      pstate := (AddWithCarry64 (t.regs.read 8#5) (~~~((0x011#12 : BitVec 12).zeroExtend 64)) true).snd,
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨hUc b, hU.st b, hU.dit b⟩) (fun b => by simp only [hU.pc b]; rfl)
    (fun b => hra b _ (by decide)) (fun b => exec_cmpi _ _ _ rfl) ?_
  -- b.lo (taken)
  have hT8n : T8.toNat = effTagLen p.k1 := by
    rw [hT8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine stepA_q806x 0x1003aa4#64 0x2aa4 (.bCond .CC 0x34#64)
    (fun _ t => { t with pc := t.pc + 0x34#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨hUc b, hU.st b, hU.dit b⟩) (fun b => by simp only [hU.pc b]; rfl)
    (fun b => hra b _ (by decide)) (fun b => ?_) ?_
  · rw [exec_bcond]
    simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, cc_sub]
    try rw [if_pos (by rw [hT8n]; simp; omega)]
  -- cmp x2, #32
  refine stepA_q806x 0x1003ad8#64 0x2ad8 (.addSubImm .W64 .SUBS .xzr (.gpr 2#5) 0x020#12 false)
    (fun _ t => { t with
      pstate := (AddWithCarry64 (t.regs.read 2#5) (~~~((0x020#12 : BitVec 12).zeroExtend 64)) true).snd,
      pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨hUc b, hU.st b, hU.dit b⟩) (fun b => by simp only [hU.pc b]; rfl)
    (fun b => hra b _ (by decide)) (fun b => exec_cmpi _ _ _ rfl) ?_
  -- b.ne (not taken)
  refine stepA_q806x 0x1003adc#64 0x2adc (.bCond .NE 0x1c#64)
    (fun _ t => { t with pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨hUc b, hU.st b, hU.dit b⟩) (fun b => by simp only [hU.pc b]; rfl)
    (fun b => hra b _ (by decide)) (fun b => ?_) ?_
  · rw [exec_bcond]
    simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, z_sub, hU.x2 b]
    try rfl
  -- ldp q1, q0, [x1]
  have hkr : ∀ b j, j < 32 → IsReadable (U b).mem (p.key.1 + BitVec.ofNat 64 j) := fun b j hj =>
    isReadable_congr ⟨(wr3 b).perm _, (wr3 b).vm _⟩ ((hkf b).2 j hj).1
  refine stepLdpQ 0x1003ae0#64 0x2ae0 1#5 0#5 (.Offset (.gpr 1#5) 0#64) p.key.1
    (fun b => (U b).mem.read128 p.key.1) (fun b => (U b).mem.read128 (p.key.1 + 16#64))
    (by rfl) rfl (by omega) (by omega)
    (fun b => ⟨hUc b, hU.st b, hU.dit b⟩) (fun b => by simp only [hU.pc b]; rfl)
    (fun b => hra b _ (by decide)) (fun b => rfl) (fun b => ?_) (fun b => ?_) (fun b => ?_)
    (fun b => rfl) (fun b => rfl) ?_
  · simp only [evalAddrMode, CpuState.readReg64]
    rw [show ((1#5 : BitVec 5) == 31#5) = false from rfl, if_neg (by simp)]
    simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, hU.x1 b, BitVec.add_zero]
  · exact canRead_r fun i hi => hkr b i (by omega)
  · refine canRead_r fun i hi => ?_
    have := hkr b (16 + i) (by omega)
    rw [← add_add_ofNat] at this
    exact this
  -- strb w8, [x0, #0x238]
  refine stepStr_q806x 0x1003ae4#64 0x2ae4 .B8 (.gpr 8#5) (.Offset (.gpr 0#5) 0x238#64)
    (p.q + 0x238#64) (fun _ => T8) (by rfl) rfl (by omega) (by omega)
    (fun b => ⟨hUc b, hU.st b, hU.dit b⟩) (fun b => by simp only [hU.pc b]; rfl)
    (fun b => hra b _ (by decide)) (fun b => rfl) (fun b => ?_)
    (fun b => rwN1 ((wr3 b).isRw (hobjF b _ hq568).1))
    (fun b => by
      simp (config := { decide := true }) only [CpuState.readReg64, rd_write_q806x, ↓reduceIte]
      try rfl) ?_
  · simp only [evalAddrMode, CpuState.readReg64]
    rw [show ((0#5 : BitVec 5) == 31#5) = false from rfl, if_neg (by simp)]
    simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, hU.x0 b]
  -- name the state after the tag byte
  refine reach_named fun V hV => ?_
  have vM : ∀ b, (V b).mem = (U b).mem.write8 (p.q + 0x238#64) (T8.truncate 8) := fun b => by
    subst hV; rfl
  have vP : ∀ b, (V b).pc = 0x1003ae8#64 := fun b => by subst hV; rfl
  have vF : ∀ b, (V b).status = .Running ∧ (V b).dit = true ∧ (V b).os = (U b).os ∧
      (V b).tpidrEl0 = (U b).tpidrEl0 ∧ (V b).fpsr = (U b).fpsr ∧
      (V b).exclFails = (U b).exclFails ∧ (V b).sp = (U b).sp := fun b => by
    subst hV; exact ⟨hU.st b, hU.dit b, rfl, rfl, rfl, rfl, rfl⟩
  have vV : ∀ b, (V b).vregs = (((U b).vregs.write 1#5 ((U b).mem.read128 p.key.1)).write 0#5
      ((U b).mem.read128 (p.key.1 + 16#64))) := fun b => by subst hV; rfl
  have v0 : ∀ b, (V b).regs.read 0#5 = p.q := fun b => by
    subst hV; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte, hU.x0 b]
  have vR : ∀ b (i : BitVec 5), i ≠ 8#5 → (V b).regs.read i = (U b).regs.read i := fun b i hi => by
    subst hV; simp only [rd_write_q806x, hi, ↓reduceIte]
  have vC : ∀ b, Code (V b).mem := fun b => by rw [vM b]; exact code_wrote_q806x (hcode b) (wA b) hWimg
  -- stur q0, [x0, #0x18]
  refine stepStrQ 0x1003ae8#64 0x2ae8 0#5 (.UnscaledOffset (.gpr 0#5) 0x18#64) (p.q + 0x18#64)
    (by rfl) rfl (by omega) (by omega)
    (fun b => ⟨vC b, (vF b).1, (vF b).2.1⟩) vP
    (fun b => hra b _ (by decide)) (fun b => rfl) (fun b => ?_)
    (fun b => by rw [vM b]; exact (wA b).rwN_q806x (hrwQ16 b 24 (by omega)))
    (fun b => (U b).mem.read128 (p.key.1 + 16#64))
    (fun b => by rw [vV b]; exact vread_write_eq _ _ _) ?_
  · simp only [evalAddrMode, CpuState.readReg64]
    rw [show ((0#5 : BitVec 5) == 31#5) = false from rfl, if_neg (by simp), v0 b]
  -- stur q1, [x0, #8]
  have wB' : ∀ b, Wrote W (pair s₁ s₂ b).mem ((V b).mem.write128 (p.q + 0x18#64)
      ((U b).mem.read128 (p.key.1 + 16#64))) := fun b => by rw [vM b]; exact wB b
  refine stepStrQ 0x1003aec#64 0x2aec 1#5 (.UnscaledOffset (.gpr 0#5) 0x8#64) (p.q + 8#64)
    (by rfl) rfl (by omega) (by omega)
    (fun b => ⟨code_wrote_q806x (hcode b) (wB' b) hWimg, (vF b).1, (vF b).2.1⟩)
    (fun b => rfl)
    (fun b => hra b _ (by decide)) (fun b => rfl) (fun b => ?_)
    (fun b => (wB' b).rwN_q806x (hrwQ16 b 8 (by omega))) (fun b => (U b).mem.read128 p.key.1)
    (fun b => by
      show (V b).vregs.read 1#5 = _
      rw [vV b]; exact (vread_write_ne' _ _ _ _ (by decide)).trans (vread_write_eq _ _ _)) ?_
  · show evalAddrMode { V b with mem := _, pc := _ } _ = _
    simp only [evalAddrMode, CpuState.readReg64]
    rw [show ((0#5 : BitVec 5) == 31#5) = false from rfl, if_neg (by simp), v0 b]
  -- name the state after the key stores
  refine reach_named fun X hX => ?_
  have xM : ∀ b, (X b).mem = M6 b := fun b => by subst hX; show _ = _; simp only [vM b]; rfl
  have xP : ∀ b, (X b).pc = 0x1003af0#64 := fun b => by subst hX; rfl
  have xF : ∀ b, (X b).status = .Running ∧ (X b).dit = true ∧ (X b).os = (U b).os ∧
      (X b).tpidrEl0 = (U b).tpidrEl0 ∧ (X b).fpsr = (U b).fpsr ∧
      (X b).exclFails = (U b).exclFails ∧ (X b).sp = (U b).sp ∧ (X b).vregs = (V b).vregs ∧
      (X b).regs = (V b).regs := fun b => by
    subst hX; exact ⟨(vF b).1, (vF b).2.1, (vF b).2.2.1, (vF b).2.2.2.1, (vF b).2.2.2.2.1,
      (vF b).2.2.2.2.2.1, (vF b).2.2.2.2.2.2, rfl, rfl⟩
  have xC : ∀ b, Code (X b).mem := fun b => by rw [xM b]; exact code_wrote_q806x (hcode b) (wC b) hWimg
  -- mov w0, #1
  refine stepA_q806x 0x1003af0#64 0x2af0 (.moveWide .W32 .MOVZ (.gpr 0#5) 0x0001#16 0)
    (fun _ t => { t with regs := t.regs.write 0#5 ((0x0001#16).zeroExtend 64), pc := t.pc + 4#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨xC b, (xF b).1, (xF b).2.1⟩) xP
    (fun b => hra b _ (by decide)) (fun b => exec_movz32_q806x _ _ _ rfl) ?_
  -- ret
  have x30 : ∀ b, (X b).regs.read 30#5 = 0x10053ac#64 := fun b => by
    rw [(xF b).2.2.2.2.2.2.2.2, vR b _ (by decide), hU.x30 b]
  refine stepA_q806x 0x1003af4#64 0x2af4 (.ret (.gpr 30#5))
    (fun _ t => { t with pc := t.regs.read 30#5 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨xC b, (xF b).1, (xF b).2.1⟩)
    (fun b => by show (X b).pc + 4#64 = _; rw [xP b]; rfl)
    (fun b => hra b _ (by decide)) (fun b => exec_ret _) ?_
  -- cbnz w0 (taken)
  refine stepA_q806x 0x10053ac#64 0x43ac (.cbz .W32 true (.gpr 0#5) 0x2c#64)
    (fun _ t => { t with pc := t.pc + 0x2c#64 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨xC b, (xF b).1, (xF b).2.1⟩)
    (fun b => (show ((X b).regs.write 0#5 (BitVec.zeroExtend 64 (0x0001#16 : BitVec 16))).read 30#5
        = 0x10053ac#64 by rw [rd_write_q806x, if_neg (by decide), x30 b]))
    (fun b => hra b _ (by decide)) (fun b => ?_) ?_
  · rw [exec_cbnz32 _ _ _ rfl]
    simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
    try rfl
  -- the frame's read-backs
  have hUsp : ∀ b, (U b).sp = B := fun b => by rw [hU.sp b, ← hB]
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
  have t8 : (B + 8#64).toNat = B.toNat + 8 := toNat_add_of_q806x _ 8 (by omega)
  have t16 : (B + 0x10#64).toNat = B.toNat + 16 := toNat_add_of_q806x _ 16 (by omega)
  have hq8 : p.q.toNat + 8 ≤ 2 ^ 48 := by unfold ctxSize at hb; omega
  have aq16 : Apart (B + 0x10#64) 8 p.q 8 := apart_of_lt (by omega) hq8 (by omega)
  have aq0 : Apart B 8 p.q 8 := apart_of_lt (by omega) hq8 (by omega)
  have aq8 : Apart (B + 8#64) 8 p.q 8 := apart_of_lt (by omega) hq8 (by omega)
  have a016 : Apart B 8 (B + 0x10#64) 8 := apart_of_lt (by omega) (by omega) (by omega)
  have a816 : Apart (B + 8#64) 8 (B + 0x10#64) 8 := apart_of_lt (by omega) (by omega) (by omega)
  have a08 : Apart B 8 (B + 8#64) 8 := apart_of_lt (by omega) (by omega) (by omega)
  -- the method wrote only the object
  have hInO16 : ∀ o, o + 16 ≤ 576 → InSet (CtxObj p.q) (p.q + BitVec.ofNat 64 o) 16 := by
    intro o ho i hi
    rw [add_add_ofNat]
    exact ctxObj_add h0 hb (by unfold ctxSize; omega)
  have wO : ∀ b, Wrote (CtxObj p.q) (U b).mem (M6 b) := fun b =>
    wrote_then128 _ (wrote_then128 _ (wrote_then8 _ (Wrote.refl_q806x _ _) hq568
      ((wr3 b).isRw (hobjF b _ hq568).1))
      (hInO16 24 (by omega)) ((wr3 b).rwN_q806x (hrwQ16 b 24 (by omega))))
      (hInO16 8 (by omega)) ((wr3 b).rwN_q806x (hrwQ16 b 8 (by omega)))
  -- name the state at 0x10053d8
  refine reach_named fun Z hZ => ?_
  have zM : ∀ b, (Z b).mem = M6 b := fun b => by subst hZ; exact xM b
  have zP : ∀ b, (Z b).pc = 0x10053d8#64 := fun b => by
    subst hZ
    show ((X b).regs.write 0#5 (BitVec.zeroExtend 64 (0x0001#16 : BitVec 16))).read 30#5 + 0x2c#64 = _
    rw [rd_write_q806x, if_neg (by decide), x30 b]; rfl
  have zS : ∀ b, (Z b).sp = B := fun b => by subst hZ; exact (xF b).2.2.2.2.2.2.1.trans (hUsp b)
  have zF : ∀ b, (Z b).status = .Running ∧ (Z b).dit = true ∧ (Z b).os = (pair s₁ s₂ b).os ∧
      (Z b).tpidrEl0 = (pair s₁ s₂ b).tpidrEl0 ∧ (Z b).fpsr = (pair s₁ s₂ b).fpsr ∧
      (Z b).exclFails = (pair s₁ s₂ b).exclFails := fun b => by
    subst hZ
    exact ⟨(xF b).1, (xF b).2.1, (xF b).2.2.1.trans (hU.os b), (xF b).2.2.2.1.trans (hU.tp b),
      (xF b).2.2.2.2.1.trans (hU.fpsr b), (xF b).2.2.2.2.2.1.trans (hU.excl b)⟩
  have zV : ∀ b (i : BitVec 5), 2 ≤ i.toNat → (Z b).vregs.read i = (pair s₁ s₂ b).vregs.read i := by
    intro b i hi
    have n0 : i ≠ 0#5 := by rintro rfl; simp at hi
    have n1 : i ≠ 1#5 := by rintro rfl; simp at hi
    subst hZ
    show (X b).vregs.read i = _
    rw [(xF b).2.2.2.2.2.2.2.1, vV b, vread_write_ne' _ _ _ _ n0, vread_write_ne' _ _ _ _ n1,
      hU.vregs b]
  have z0 : ∀ b, (Z b).regs.read 0#5 = BitVec.zeroExtend 64 (0x0001#16 : BitVec 16) := fun b => by
    subst hZ; show ((X b).regs.write 0#5 _).read 0#5 = _; rw [rd_write_q806x, if_pos rfl]
  have zK : ∀ b (i : BitVec 5), 20 ≤ i.toNat → i ≠ 29#5 → i ≠ 30#5 →
      (Z b).regs.read i = (pair s₁ s₂ b).regs.read i := by
    intro b i hi h29 h30
    have n0 : i ≠ 0#5 := by rintro rfl; simp at hi
    have n8 : i ≠ 8#5 := by rintro rfl; simp at hi
    have n19 : i ≠ 19#5 := by rintro rfl; simp at hi
    subst hZ
    show ((X b).regs.write 0#5 _).read i = _
    rw [rd_write_q806x, if_neg n0, (xF b).2.2.2.2.2.2.2.2, vR b i n8,
      hU.keep b i (by omega) n8 n19 h29 h30]
  have zC : ∀ b, Code (Z b).mem := fun b => by rw [zM b]; exact code_wrote_q806x (hcode b) (wC b) hWimg
  -- the frame bytes are not the object's
  have hnO : ∀ o, o < 32 → ¬ CtxObj p.q (B + BitVec.ofNat 64 o) := by
    intro o ho h
    exact (hobjF false _ h).2.1 (hstk false _ (hstkB o ho))
  have rdF : ∀ b o, o + 8 ≤ 32 → (M6 b).read64 (B + BitVec.ofNat 64 o) =
      (U b).mem.read64 (B + BitVec.ofNat 64 o) := by
    intro b o ho
    refine read64_congr (P := fun a => ¬ CtxObj p.q a) (fun a ha => (wO b).rd a ha) _ ?_
    intro i hi
    rw [add_add_ofNat]; exact hnO _ (by omega)
  have v19 : ∀ b, (M6 b).read64 (B + 0x10#64) = (pair s₁ s₂ b).regs.read 19#5 := by
    intro b
    rw [show (B + 0x10#64 : BitVec 64) = B + BitVec.ofNat 64 16 from rfl, rdF b 16 (by omega),
      hUm b, read64_write64_apart _ _ _ _ aq16, read64_write64_same]
  have v29 : ∀ b, (M6 b).read64 B = (pair s₁ s₂ b).regs.read 29#5 := by
    intro b
    have := rdF b 0 (by omega)
    rw [BitVec.add_zero] at this
    rw [this, hUm b, read64_write64_apart _ _ _ _ aq0, read64_write64_apart _ _ _ _ a016,
      read64_write64_apart _ _ _ _ a08, read64_write64_same]
  have v30 : ∀ b, (M6 b).read64 (B + 8#64) = (pair s₁ s₂ b).regs.read 30#5 := by
    intro b
    rw [show (B + 8#64 : BitVec 64) = B + BitVec.ofNat 64 8 from rfl, rdF b 8 (by omega),
      hUm b, read64_write64_apart _ _ _ _ aq8, read64_write64_apart _ _ _ _ a816,
      read64_write64_same]
  have zr0 : ∀ b, RwN (Z b).mem B 8 := fun b => by rw [zM b]; exact (wC b).rwN_q806x (r0 b)
  have zr8 : ∀ b, RwN (Z b).mem (B + 8#64) 8 := fun b => by rw [zM b]; exact (wC b).rwN_q806x (r8 b)
  have zr16 : ∀ b, RwN (Z b).mem (B + 0x10#64) 8 := fun b => by rw [zM b]; exact (wC b).rwN_q806x (r16 b)
  -- ldr x19, [sp, #16]
  refine stepLdr 0x10053d8#64 0x43d8 .W64 .X64 19#5 (.Offset .sp 0x10#64) (B + 0x10#64)
    (fun b => (pair s₁ s₂ b).regs.read 19#5) (by rfl) rfl (by omega) (by omega) rfl
    (fun b => ⟨zC b, (zF b).1, (zF b).2.1⟩) zP
    (fun b => hra b _ (by decide))
    (fun b => by
      simp only [checkAddrSPAligned]
      exact spAligned_of' (by rw [zS b]; exact hal))
    (fun b => by simp only [evalAddrMode, CpuState.readReg64, zS b])
    zr16 (fun b => by simp only [ldVal, Mem.readSized]; rw [zM b, v19 b]) ?_
  -- ldp x29, x30, [sp], #32
  refine stepLdpPost 0x10053dc#64 0x43dc 29#5 30#5 0x20#64 B
    (fun b => (pair s₁ s₂ b).regs.read 29#5) (fun b => (pair s₁ s₂ b).regs.read 30#5)
    (by rfl) rfl (by omega) (by omega) rfl rfl
    (fun b => ⟨zC b, (zF b).1, (zF b).2.1⟩) (fun b => rfl)
    (fun b => hra b _ (by decide)) zS
    (fun b => spAligned_of' (by rw [zS b]; exact hal))
    zr0 zr8 (fun b => by show (Z b).mem.read64 _ = _; rw [zM b, v29 b])
    (fun b => by show (Z b).mem.read64 _ = _; rw [zM b, v30 b]) ?_
    (fun b => by rw [hsp b]; exact Nat.le_refl _)
  -- ret
  refine stepA_q806x 0x10053e0#64 0x43e0 (.ret (.gpr 30#5))
    (fun _ t => { t with pc := t.regs.read 30#5 })
    (by rfl) rfl (by omega) (by omega) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨zC b, (zF b).1, (zF b).2.1⟩) (fun b => rfl)
    (fun b => hra b _ (by decide)) (fun b => exec_ret _) ?_
  refine reach_named fun S' hS' => ?_
  have sM : ∀ b, (S' b).mem = M6 b := fun b => by subst hS'; exact zM b
  have sS : ∀ b, (S' b).sp = (pair s₁ s₂ b).sp := fun b => by
    subst hS'; show B + 0x20#64 = _; rw [hsp b]
  have sP : ∀ b, (S' b).pc = (pair s₁ s₂ b).regs.read 30#5 := fun b => by
    subst hS'; simp (config := { decide := true }) only [rd_write_q806x, ↓reduceIte]
  have sR : ∀ b (i : BitVec 5), (S' b).regs.read i = if i = 30#5 then (pair s₁ s₂ b).regs.read 30#5
      else if i = 29#5 then (pair s₁ s₂ b).regs.read 29#5
      else if i = 19#5 then (pair s₁ s₂ b).regs.read 19#5 else (Z b).regs.read i := fun b i => by
    subst hS'; simp only [rd_write_q806x]
  have F : FinI (pair s₁ s₂) S' W := by
    refine ⟨fun b => by rw [sM b]; exact wC b, fun b => ?_, fun b i hi => ?_, fun b => ?_,
      fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, sS, sP, ?_, fun b i hi => ?_⟩
    · subst hS'; exact (zF b).1.trans (hrun b).symm
    · subst hS'; exact zV b i hi
    · subst hS'; exact (zF b).2.2.2.1
    · subst hS'; exact (zF b).2.2.2.2.1
    · subst hS'; exact (zF b).2.1.trans (hdit b).symm
    · subst hS'; exact (zF b).2.2.2.2.2
    · subst hS'; exact (zF b).2.2.1
    · rw [sR, sR]; simp only [show (0#5 : BitVec 5) ≠ 30#5 by decide,
        show (0#5 : BitVec 5) ≠ 29#5 by decide, show (0#5 : BitVec 5) ≠ 19#5 by decide,
        if_false, z0]
    · rw [sR]
      by_cases e30 : i = 30#5
      · rw [if_pos e30, e30]
      rw [if_neg e30]
      by_cases e29 : i = 29#5
      · rw [if_pos e29, e29]
      rw [if_neg e29]
      by_cases e19 : i = 19#5
      · rw [if_pos e19, e19]
      rw [if_neg e19]
      exact zK b i (by
        rcases Nat.lt_or_ge i.toNat 20 with h | h
        · exfalso; apply e19; bv_omega
        · exact h) e29 e30
  have hWG : ∀ b a, W a → GWO p (initDirShape p) (pair s₁ s₂ b) a := by
    rintro b a (h | h)
    · left; left; rw [hspeq b]; exact h
    · exact Or.inr h
  refine Reach.done (fun b => Or.inl ⟨by subst hS'; exact (zF b).1, sP b, sS b⟩)
    ⟨fun b => by
      have := imageLoaded_wrote (hil b) (F.wrote b) hWimg
      exact this, ([], p.Q),
      finI_lowEq F hlow h30s (fun a h => by
        rcases h with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))), fun b => ?_⟩
  obtain ⟨hpost, hek⟩ := apiPost_quietO hH hErr (hA b) hobj (finI_quiet F (hWG b) b)
    (finI_abi F b (hrun b))
  have hdec : decide (p.key.2 = 32 ∧ p.k1 ≤ 16) = true := by simp [hk32, hk16]
  refine ⟨hek, F.dit b, hpost, ?_, fun _ => ?_⟩
  · rw [hdec]; unfold retInt boolInt
    rw [show (S' b).regs.read 0 = (S' b).regs.read 0#5 from rfl, sR]
    simp only [show (0#5 : BitVec 5) ≠ 30#5 by decide,
        show (0#5 : BitVec 5) ≠ 29#5 by decide, show (0#5 : BitVec 5) ≠ 19#5 by decide,
        if_false, z0, if_true]
    rfl
  · refine ⟨h0, hb, fun h => absurd h (by simp), fun _ => ⟨?_, ?_, ?_, he16, show 1 ≤ effTagLen p.k1 by unfold effTagLen; split <;> omega⟩⟩
    · rw [sM b]; show (M6 b).read64 p.q = _
      simp only [M6, hUm b]
      exact obj_store_read64 _ _ _ _ _ _
    · rw [sM b]
      show readBytes (M6 b) (p.q + 8#64) 32 = readBytes (pair s₁ s₂ b).mem p.key.1 p.key.2
      rw [hk32]
      unfold readBytes
      apply List.map_congr_left
      intro j hj
      have hj' := List.mem_range.1 hj
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat]
      simp only [M6]
      rw [key_store _ _ _ _ j hj']
      refine (wr3 b).rd _ ?_
      rintro (h | h)
      · exact ((hkf b).2 j hj').2.1 (by rw [hspeq b]; exact h)
      · exact ((hkf b).2 j hj').2.2 h
    · rw [sM b]; show ((M6 b).read8 (p.q + 0x238#64)).toNat = _
      simp only [M6]
      rw [tag_store, BitVec.toNat_setWidth, hT8n]
      omega

end Q798.Init
end

section
-- module Solutions.Q806X.Q798.Dir
/-!
# q798: `CtxOk.initDir` (`EVP_AEAD_CTX_init_with_direction`)

The paths as for `init`: `DirA` (`key_len ≠ 32`), `DirB` (`key_len = 32`, `tag_len > 16`, the
method's `ERR_put_error`), `DirC` (success); the failure paths share `DirTail`. The `direction`
bound `p.k2 ≤ 1` is not needed.
-/

open Arm64 ChachaPolyCt

namespace Q798.Init

open Q789 Q789.SealErr Q791.Ctx

theorem ctx_initDir_q806x_oai {k : State → State} (hk : KernelOk k)
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk (kernelProgram k) HInv) (hErr : ErrOk (kernelProgram k) HInv EInv) :
    ∀ env, CtCallOut (kernelProgram k) ctxInitDirAddr
    (fun p s => ApiPre HInv EInv env p (initDirShape p) s ∧ ObjOk p ∧ p.k1 < 2 ^ 64 ∧ p.k2 ≤ 1)
    (fun p => p.sec) (fun p _ s₀ _ => apiSecOut p (initDirShape p) (fun _ => False) s₀)
    (fun p w s₀ s =>
      let ok := decide (p.key.2 = 32 ∧ p.k1 ≤ 16)
      ApiPost HInv EInv env p (initDirShape p) [] w s₀ s ∧ retInt s = boolInt ok ∧
      (ok = true → Q791.Ctx.CInv env p.q ⟨p.ae, bufBytes s₀.mem p.key, effTagLen p.k1, false⟩ s))
:= by
  intro env
  refine Q789.ctCallOut_of_nruns k fun p s₁ s₂ h1 h2 h3 h4 h5 h6 h7 h8 h9 => ?_
  obtain ⟨hpc, hrun, hil, hns, hpre0, hlow⟩ := pair_facts (Pre := fun s => EnvOk s ∧
    s.dit = true ∧ s.sp.toNat % 16 = 0 ∧ s.regs.read 30 ∈ returnSites ctxInitDirAddr ∧
    (ApiPre HInv EInv env p (initDirShape p) s ∧ ObjOk p ∧ p.k1 < 2 ^ 64 ∧ p.k2 ≤ 1))
    h1 h2 h3 h4 h5 h6 h7 h8 h9
  have hpre : ∀ b, DirPre HInv EInv env p (pair s₁ s₂ b) := fun b =>
    have h := hpre0 b
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩
  apply nruns_of_reach
  by_cases hk32 : p.key.2 = 32
  · by_cases hk16 : p.k1 ≤ 16
    · exact dir_pathC hH hErr hpc hrun hil hpre hlow hk32 hk16
    · exact dir_pathB hH hErr hpc hrun hil hpre hlow hk32 (by omega)
  · exact dir_pathA hH hErr hpc hrun hil hpre hlow hk32

end Q798.Init
end

theorem solution : type_of% @Q798.Init.ctx_initDir_q806x_oai := @Q798.Init.ctx_initDir_q806x_oai
