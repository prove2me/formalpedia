-- Prove2me | solution 1 for ChachaPolyClear.xchacha_seal_clears_key_false
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T16:53:37.209918+00:00
-- url     : https://prove2.me/submissions/9d05e2cf-1013-4d81-bcd3-ae5b6d4221a1

import Lean
import Definitions.hex_a3.hex_b7.Def_ChachaPolyClear_Call
import Definitions.hex_5d.hex_be.Def_ChachaPolyCt_ErrQ
import Definitions.hex_f9.hex_17.Def_ChachaPolyCt_Glue
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_d4.hex_0d.Def_XClr000
import Theorems.hex_34.hex_d8.Thm_ChachaPolyCt_hchachaOk
import Theorems.hex_3e.hex_b3.Thm_ChachaPolyCt_kernelSealOk
import Theorems.hex_d2.hex_ec.Thm_ChachaPolyCt_memOk
import Theorems.hex_dc.hex_08.Thm_XClr_B_effs_clean_xclr
import Theorems.hex_67.hex_8e.Thm_XClr_B_effs_eq_xclr
import Theorems.hex_02.hex_d2.Thm_XClr_B_goodM_xclr
import Theorems.hex_30.hex_c5.Thm_XClr_B_regsR_xclr
import Theorems.hex_7e.hex_11.Thm_XClr_B_run1_xclr
import Theorems.hex_90.hex_68.Thm_XClr_B_run2_xclr
import Theorems.hex_70.hex_34.Thm_XQ791_GSeal_Asm1_gkeySeg_xclr

section
-- module Solutions.XClr.XQ789.Compose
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

namespace XQ789

/-! ## Layout facts -/

theorem errStatic_image {a : BitVec 64} (h : ErrStatic a) : InImage a := by
  simp only [ErrStatic, InRange, InImage, bsslThreadLocalAddr, muslTsdAddr, tdTsdAddr,
    tdTsdUsedAddr, BitVec.toNat_ofNat] at *; omega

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

/-! ## Quiet segments -/

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {sh : Shape} {s₀ : State}

/-- What the write set avoids under `ApiPre`: it lies in caller memory (`others` or a live block),
off the queue's blocks and off the image. -/
theorem gw_facts (hH : XClr.HeapLF prog HInv) (hpre : ApiPre HInv EInv env p sh s₀)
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

theorem heapFrame_of_quiet (hH : XClr.HeapLF prog HInv) (hpre : ApiPre HInv EInv env p sh s₀)
    {L : Live} (hLL : ∀ a, InLive p.L a → InLive L a)
    {s s' : State} (hq : Quiet (GW p sh s₀) s s') : HeapFrame env L s s' := by
  obtain ⟨hmf, hpk, hos, htp⟩ := hq
  refine ⟨fun a => hpk a trivial, ?_, by rw [hos], by rw [hos], ?_, htp⟩
  · intro a hL ho _
    by_cases hg : GW p sh s₀ a
    · rcases (gw_facts hH hpre hg).1 with h | h
      · exact absurd h ho
      · exact absurd (hLL a h) hL
    · exact (hmf a hg).2.2
  · show s'.os.physMemAvail = s.os.physMemAvail; rw [hos]

theorem errFrame_of_quiet (hH : XClr.HeapLF prog HInv) (hpre : ApiPre HInv EInv env p sh s₀) {N : Live}
    (hN : ∀ a, InLive N a → ¬ env.others a ∧ ¬ InLive p.L a)
    {s s' : State} (hq : Quiet (GW p sh s₀) s s') : ErrFrame (p.O ++ N) s s' := by
  obtain ⟨hmf, hpk, _, htp'⟩ := hq
  refine ⟨fun a ha => ?_, htp'⟩
  have hng : ¬ GW p sh s₀ a := by
    intro hg
    obtain ⟨hoL, hnO, hni⟩ := gw_facts hH hpre hg
    rcases ha with hs | hl
    · exact hni (errStatic_image hs)
    · rcases inLive_append.1 hl with h | h
      · exact hnO h
      · exact hoL.elim (hN a h).1 (hN a h).2
  exact ⟨(hpk a trivial).1, (hpk a trivial).2, (hmf a hng).2.2⟩

theorem heapCallFp_of_gw {a : BitVec 64} (ha : GW p sh s₀ a) :
    HeapCallFp env p.L p.stackLo s₀ (fun a => ErrStatic a ∨ InLive p.O a ∨ CtxObj p.q a ∨
      ∃ x ∈ sh.outs ++ sh.cells.map cellBuf, InBuf x a) a := by
  rcases ha with h | h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))

/-- `EnvKept` across a quiet segment. -/
theorem envKept_quiet (hH : XClr.HeapLF prog HInv) (hpre : ApiPre HInv EInv env p sh s₀)
    {s s' : State} (hq : Quiet (GW p sh s₀) s s') : EnvKept s s' := by
  obtain ⟨hmf, hpk, _, htp⟩ := hq
  refine ⟨htp, fun a _ => hpk a trivial, fun a ha => ?_⟩
  exact (hmf a (fun hg => (gw_facts hH hpre hg).2.2 (frozen_image ha))).2.2

/-- Success path: own steps and leaf calls only. -/
theorem apiPost_quiet (hH : XClr.HeapLF prog HInv) (hErr : XClr.ErrF prog HInv EInv)
    (hpre : ApiPre HInv EInv env p sh s₀) {s : State}
    (hq : Quiet (GW p sh s₀) s₀ s) (hret : AbiReturn s₀ s) :
    ApiPost HInv EInv env p sh [] ([], p.Q) s₀ s ∧ EnvKept s₀ s := by
  have hq' := hq
  obtain ⟨hmf, hpk, hos, htp⟩ := hq'
  have hHI := hpre.1
  have hEI := hpre.2.1
  refine ⟨⟨⟨hret, ?_, fun a _ => hpk a trivial, by rw [hos], by rw [hos], by rw [hos],
    by rw [hos], by rw [hos], by rw [hos], by rw [hos]⟩, fun _ => rfl, by simp, ?_, ?_⟩,
    envKept_quiet hH hpre hq⟩
  · intro a ha; exact hmf a (fun hg => ha (heapCallFp_of_gw hg))
  · have := hH.frame _ _ _ _ _ _ _ _ hHI (heapFrame_of_quiet hH hpre (fun a h => h) hq)
    simpa [apiKeptPhys, apiKeptCount, apiKeptBytes, apiNFirst] using this
  · have := hErr.frame _ _ _ _ _ hEI (by
      simpa using errFrame_of_quiet (N := []) hH hpre (fun a h => by
        obtain ⟨e, he, _⟩ := h; simp at he) hq)
    simpa using this

/-- The context object is not in the write set. -/
theorem not_gw_ctx (hH : XClr.HeapLF prog HInv) (hpre : ApiPre HInv EInv env p sh s₀) (hobj : ObjOk p)
    {a : BitVec 64} (ha : CtxObj p.q a) : ¬ GW p sh s₀ a := by
  obtain ⟨hHI, _, _, _, _, _, _, _, _, _, _, _, _, hbuf, _, _, _, _, _, _, _, _, _, _, _,
    hstk⟩ := hpre
  obtain ⟨_, e, he, _, hine⟩ := hobj
  have hlive := (hH.live _ _ _ _ _ _ _ hHI).2
  rintro (hs | ⟨x, hx, hin⟩)
  · exact ((hlive e he).2 a (hine a ha)).2.1 (hstk a hs)
  · have hxall : x ∈ sh.all := by
      unfold Shape.all; simp only [List.mem_append] at hx ⊢; rcases hx with h | h <;> simp [h]
    exact (hbuf x hxall a hin).2.2.2 ha

theorem objKept_quiet (hH : XClr.HeapLF prog HInv) (hpre : ApiPre HInv EInv env p sh s₀)
    (hobj : ObjOk p) {s s' : State} (hq : Quiet (GW p sh s₀) s s') : ObjKept p.q s s' :=
  fun a ha => (hq.1 a (not_gw_ctx hH hpre hobj ha)).2.2

end
end XQ789
end

section
-- module Solutions.XClr.XQ789.Fw.Common
/-!
# q771: determinism, runs, instruction fetch (copied from q770)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace XQ789

theorem step_running {prog : Program} {s t : State} (h : Step prog s t) : s.status = .Running := by
  cases h <;> assumption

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

end XQ789
end

section
-- module Solutions.XClr.XQ789.Fw.Compose
/-!
# q771: composing an inner call, and the missing clause

`CtCall` gives a run of the callee to its own first return `CallStop t`. A caller entered at `s₀`
needs the same states to be no `CallStop s₀`. `CtCall` says nothing about the callee's intermediate
states, so this does not follow from `XClr.HeapLF`. `Below prog t` is the clause that is missing: the
callee never raises `sp` above its entry value before it returns. With it, an inner call composes
(`call_compose`) whenever the caller has a non-empty frame.
-/

open Arm64 ChachaPolyCt

namespace XQ789

theorem runTo_compose {prog : Program} {stopIn stopOut : State → Prop} {t u v : State}
    {a b : List Effect}
    (h1 : RunTo prog stopIn t u a) (hne : ∀ w, ¬ stopIn w → w.status = .Running → ¬ stopOut w)
    (h2 : RunTo prog stopOut u v b) : RunTo prog stopOut t v (a ++ b) := by
  induction h1 with
  | here _ => exact h2
  | step hc hs _ ih =>
    rw [List.append_assoc]
    exact .step (hne _ hc (step_running hs)) hs (ih h2)

end XQ789
end

section
-- module Solutions.XClr.XQ789.Fw.Mem
/-!
# q771: reads over writes, and what writes keep
-/

open Arm64 ChachaPolyCt

namespace XQ789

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



theorem rwN_write64 {m : Memory} {x : BitVec 64} {n : Nat} (a : BitVec 64) (v : BitVec 64)
    (h : RwN m x n) : RwN (m.write64 a v) x n := by
  unfold Mem.write64
  exact rwN_write8 _ _ (rwN_write8 _ _ (rwN_write8 _ _ (rwN_write8 _ _
    (rwN_write8 _ _ (rwN_write8 _ _ (rwN_write8 _ _ (rwN_write8 _ _ h)))))))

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

theorem ne_of_off {x a : BitVec 64} {n i : Nat} (h : Off x a n) (hi : i < n) (hn : n ≤ 2 ^ 64) :
    x ≠ a + BitVec.ofNat 64 i := by
  intro e
  unfold Off at h
  rw [e, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)] at h
  omega

theorem read8_write32_off (m : Memory) (a x : BitVec 64) (v : BitVec 32) (h : Off x a 4) :
    (m.write32 a v).read8 x = m.read8 x := by
  unfold Mem.write32
  simp only [read8_write8]
  rw [if_neg (ne_of_off h (i := 3) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 2) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 1) (by omega) (by omega)),
    if_neg (ne_of_off h (i := 0) (by omega) (by omega))]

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

theorem read64_write32_apart (m : Memory) (a x : BitVec 64) (v : BitVec 32) (h : Apart x 8 a 4) :
    (m.write32 a v).read64 x = m.read64 x :=
  read64_congr (P := fun y => Off y a 4) (fun y hy => read8_write32_off m a y v hy) x h

end XQ789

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
-- module Solutions.XClr.XQ789.Fw.Exec
/-!
# q771: lockstep symbolic execution of two runs

`Reach k s₀ S Q`: the two states `S false`, `S true` run, with the same effect trace `tr` (free of
`.varTime`), to states satisfying `Q`, passing through no stop state of the calls entered at `s₀`.
Both relational and functional clauses of a `CtRun` follow (`ctTraceEquiv_of_clean`).
-/

open Arm64 ChachaPolyCt

namespace XQ789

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

theorem stepStr (pcv : BitVec 64) (o : Nat) (sz : MemWidth) (rt : Reg)
    (addr : AddrMode) (ea : BitVec 64) (v : Bool → BitVec 64)
    (hdec : decode (word o) = some (.str sz rt addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hal : ∀ b, checkAddrSPAligned (S b) addr = true)
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hw : ∀ b, RwN (S b).mem ea sz.bytes)
    (hv : ∀ b, (S b).readReg64 rt = v b)
    (h : Reach k s₀ (fun b => { S b with
      mem := (S b).mem.writeSized sz ea (v b),
      pc := pcv + 4#64 }) Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) :
    Reach k s₀ S Q := by
  refine step pcv o _ [.memWrite ea sz.bytes]
    (fun b s => { s with mem := s.mem.writeSized sz ea (v b), pc := pcv + 4#64 })
    hdec ha ho h4 (by simp) hg hpc hra (fun b => ?_) (fun b => ?_) (clean_write _ _) h hm
  · simp only [execInstPure, execStr, hal b, hea b, canWrite_rw (hw b), Bool.not_true,
      Bool.false_eq_true, if_false, hv b, CpuState.setMem, CpuState.advancePC, hpc b]
  · simp only [instEffects, (hg b).2.2, isDitCovered, Bool.and_true, if_true, instEffectsBase,
      hal b, hea b, canWrite_rw (hw b), Bool.not_true, Bool.false_eq_true, if_false]

/-- `ldp x_d1, x_d2` of two doublewords, without write-back. -/
theorem stepLdp (pcv : BitVec 64) (o : Nat) (d1 d2 : BitVec 5)
    (addr : AddrMode) (ea : BitVec 64) (v1 v2 : Bool → BitVec 64)
    (hdec : decode (word o) = some (.ldp .W64 false (.gpr d1) (.gpr d2) addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (h1 : (d1 == 31#5) = false) (h2 : (d2 == 31#5) = false)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hal : ∀ b, checkAddrSPAligned (S b) addr = true)
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hr1 : ∀ b, RwN (S b).mem ea 8) (hr2 : ∀ b, RwN (S b).mem (ea + 8#64) 8)
    (hv1 : ∀ b, (S b).mem.read64 ea = v1 b) (hv2 : ∀ b, (S b).mem.read64 (ea + 8#64) = v2 b)
    (h : Reach k s₀ (fun b => { S b with
      regs := ((S b).regs.write d1 (v1 b)).write d2 (v2 b),
      pc := pcv + 4#64 }) Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) :
    Reach k s₀ S Q := by
  refine step pcv o _ [.memRead ea 8, .memRead (ea + 8#64) 8]
    (fun b s => { s with regs := (s.regs.write d1 (v1 b)).write d2 (v2 b), pc := pcv + 4#64 })
    hdec ha ho h4 (by simp) hg hpc hra (fun b => ?_) (fun b => ?_) (clean_read2 _ _ _ _) h hm
  · simp only [execInstPure, execLdp, hal b, hea b, MemWidth.bytes, canRead_rw (hr1 b),
      canRead_rw (hr2 b), Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self,
      Mem.readSized, hv1 b, hv2 b, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, h1,
      h2, hpc b]
  · simp only [instEffects, (hg b).2.2, isDitCovered, Bool.and_true, if_true, instEffectsBase,
      hal b, hea b, pairMemWidth, MemWidth.bytes, canRead_rw (hr1 b), canRead_rw (hr2 b),
      Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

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

/-- `stp x29, x30, [sp, #off]!`. -/
theorem stepStpPre (pcv : BitVec 64) (o : Nat) (r1 r2 : Reg) (off sp : BitVec 64)
    (v1 v2 : Bool → BitVec 64)
    (hdec : decode (word o) = some (.stp .W64 r1 r2 (.PreIndex .sp off)))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hsp : ∀ b, (S b).sp = sp) (hal : ∀ b, (S b).spAligned = true)
    (hw1 : ∀ b, RwN (S b).mem (sp + off) 8) (hw2 : ∀ b, RwN (S b).mem (sp + off + 8#64) 8)
    (hv1 : ∀ b, (S b).readReg64 r1 = v1 b) (hv2 : ∀ b, (S b).readReg64 r2 = v2 b)
    (h : Reach k s₀ (fun b => { S b with
      mem := ((S b).mem.write64 (sp + off) (v1 b)).write64 (sp + off + 8#64) (v2 b),
      sp := sp + off, pc := pcv + 4#64 }) Q)
    (hno : (sp + off).toNat ≤ sp.toNat)
    (hm : ¬ InMain pcv := by unfold InMain; decide) :
    Reach k s₀ S Q := by
  refine step pcv o _ [.memWrite (sp + off) 8, .memWrite (sp + off + 8#64) 8]
    (fun b s => { s with
      mem := (s.mem.write64 (sp + off) (v1 b)).write64 (sp + off + 8#64) (v2 b),
      sp := sp + off, pc := pcv + 4#64 })
    hdec ha ho h4 (by simp) hg hpc hra (fun b => ?_) (fun b => ?_) (clean_write2 _ _ _ _) h hm
    (fun b hb => by show (sp + off).toNat ≤ _; rw [hsp b] at hb; omega)
  · have e : evalAddrMode (S b) (.PreIndex .sp off) = (sp + off, some (.sp, sp + off)) := by
      simp only [evalAddrMode, CpuState.readReg64, hsp b]
    simp only [execInstPure, execStp, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      hal b, e, MemWidth.bytes, canWrite_rw (hw1 b),
      canWrite_rw (hw2 b), Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self,
      Mem.writeSized, hv1 b, hv2 b, CpuState.setMem, CpuState.advancePC, CpuState.writeReg64,
      hpc b]
  · have e : (evalAddrMode (S b) (.PreIndex .sp off)).1 = sp + off := by
      simp only [evalAddrMode, CpuState.readReg64, hsp b]
    simp only [instEffects, (hg b).2.2, isDitCovered, Bool.and_true, if_true, instEffectsBase,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      hal b, e, pairMemWidth, MemWidth.bytes, canWrite_rw (hw1 b), canWrite_rw (hw2 b),
      Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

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

end XQ789
end

section
-- module Solutions.XClr.XQ789.Fw.Nest
/-!
# q782: both conjuncts of `CtCallOut` from runs to `NStop`

A call proof gives, for two admissible entry states, runs to `NStop` (the stop of `StaysNested`)
that end at the call's return. Then the `CtRun` conjunct holds (the runs are runs to `CallStop`),
and so does `StaysNested` (take both entry states equal; by determinism the run to `CallStop` is
that run).
-/

open Arm64 ChachaPolyCt

namespace XQ789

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

end XQ789
end

section
-- module Solutions.XClr.XQ789.Fw.Call
/-!
# q784: a whole inner call inside the lockstep runs

`Q771.Reach` (since q784) relates the two runs' traces by `ctTraceEquiv`, so a callee that meets a
`CtCallOut` contract can be stepped over in one go: both runs enter it at the same public
parameter, and continue from its two stop states, which agree outside the callee's output secrets.
-/

open Arm64 ChachaPolyCt

namespace XQ789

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

end XQ789
end

section
-- module Solutions.XClr.XQ789.SealErrBase
/-!
# q789 seal error path: memory and instruction lemmas

`Wrote` (ported from q771), readable loads, and the execution of the instructions of
`aead_chacha20_poly1305_sealv` / `chacha20_poly1305_sealv` on their error paths.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace XQ789.SealErr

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

theorem Wrote.refl (A : BitVec 64 → Prop) (m : Memory) : Wrote A m m :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

theorem Wrote.trans {A : BitVec 64 → Prop} {m1 m2 m3 : Memory} (h : Wrote A m1 m2)
    (g : Wrote A m2 m3) : Wrote A m1 m3 :=
  ⟨fun x => (g.perm x).trans (h.perm x), fun x => (g.vm x).trans (h.vm x),
    fun x hx => (g.rd x hx).trans (h.rd x hx)⟩

theorem Wrote.isRw {A : BitVec 64 → Prop} {m m' : Memory} (h : Wrote A m m') {x : BitVec 64}
    (hx : IsRw m x) : IsRw m' x := isRw_congr ⟨h.perm x, h.vm x⟩ hx

theorem Wrote.rwN {A : BitVec 64 → Prop} {m m' : Memory} (h : Wrote A m m') {x : BitVec 64}
    {n : Nat} (hx : RwN m x n) : RwN m' x n := fun i hi => h.isRw (hx i hi)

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
    rw [toNat_add_of s i (by omega)]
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
    rw [toNat_add_of gotAddr i (by show 0x100fe10 + i < 2 ^ 64; omega)]
    simp only [gotAddr, BitVec.toNat_ofNat]
    omega

theorem code_wrote {A : BitVec 64 → Prop} {m m' : Memory} (hc : Code m) (w : Wrote A m m')
    (hA : ∀ x, A x → ¬ InImage x) : Code m' := by
  intro i hi
  obtain ⟨h1, h2⟩ := hc i hi
  refine ⟨(w.perm _).trans h1, (w.rd _ fun ha => hA _ ha ?_).trans h2⟩
  unfold InImage InRange
  rw [toNat_add_of _ i (by simp; omega)]
  simp only [BitVec.toNat_ofNat]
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

/-- `ldp x_d1, x_d2` of two doublewords, without write-back, from readable memory. -/
theorem stepLdpR (pcv : BitVec 64) (o : Nat) (d1 d2 : BitVec 5)
    (addr : AddrMode) (ea : BitVec 64) (v1 v2 : Bool → BitVec 64)
    (hdec : decode (word o) = some (.ldp .W64 false (.gpr d1) (.gpr d2) addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (h1 : (d1 == 31#5) = false) (h2 : (d2 == 31#5) = false)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hal : ∀ b, checkAddrSPAligned (S b) addr = true)
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hr1 : ∀ b, (S b).mem.canRead ea 8 = true) (hr2 : ∀ b, (S b).mem.canRead (ea + 8#64) 8 = true)
    (hv1 : ∀ b, (S b).mem.read64 ea = v1 b) (hv2 : ∀ b, (S b).mem.read64 (ea + 8#64) = v2 b)
    (h : Reach k s₀ (fun b => { S b with
      regs := ((S b).regs.write d1 (v1 b)).write d2 (v2 b),
      pc := pcv + 4#64 }) Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) :
    Reach k s₀ S Q := by
  refine step pcv o _ [.memRead ea 8, .memRead (ea + 8#64) 8]
    (fun b s => { s with regs := (s.regs.write d1 (v1 b)).write d2 (v2 b), pc := pcv + 4#64 })
    hdec ha ho h4 (by simp) hg hpc hra (fun b => ?_) (fun b => ?_) (clean_read2 _ _ _ _) h hm
  · simp only [execInstPure, execLdp, hal b, hea b, MemWidth.bytes, hr1 b,
      hr2 b, Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self,
      Mem.readSized, hv1 b, hv2 b, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, h1,
      h2, hpc b]
  · simp only [instEffects, (hg b).2.2, isDitCovered, Bool.and_true, if_true, instEffectsBase,
      hal b, hea b, pairMemWidth, MemWidth.bytes, hr1 b, hr2 b,
      Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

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

theorem exec_subsp (s : State) (imm : BitVec 12) :
    execInstPure (.addSubImm .W64 .SUB .sp .sp imm false) s
      = { s with sp := s.sp - imm.zeroExtend 64, pc := s.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, addWC_sub]

theorem exec_addsp (s : State) (imm : BitVec 12) :
    execInstPure (.addSubImm .W64 .ADD .sp .sp imm false) s
      = { s with sp := s.sp + imm.zeroExtend 64, pc := s.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, addWC_add]

/-- `add xd, sp, #imm` (`mov x29, sp` with `imm = 0`). -/
theorem exec_addfromsp (s : State) (d : BitVec 5) (imm : BitVec 12) (hd : (d == 31#5) = false) :
    execInstPure (.addSubImm .W64 .ADD (.gpr d) .sp imm false) s
      = { s with regs := s.regs.write d (s.sp + imm.zeroExtend 64), pc := s.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, addWC_add, hd]

theorem exec_subfromsp (s : State) (d : BitVec 5) (imm : BitVec 12) (hd : (d == 31#5) = false) :
    execInstPure (.addSubImm .W64 .SUB (.gpr d) .sp imm false) s
      = { s with regs := s.regs.write d (s.sp - imm.zeroExtend 64), pc := s.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, addWC_sub, hd]

/-- `mov sp, xn`. -/
theorem exec_movsp (s : State) (n : BitVec 5) (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .ADD .sp (.gpr n) 0#12 false) s
      = { s with sp := s.regs.read n, pc := s.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, addWC_add, hn]

theorem exec_addi (s : State) (d n : BitVec 5) (imm : BitVec 12) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false) s
      = { s with regs := s.regs.write d (s.regs.read n + imm.zeroExtend 64), pc := s.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, addWC_add]

/-- `and sp, xn, #mask`. -/
theorem exec_andsp (s : State) (n : BitVec 5) (mask : BitVec 64) (hn : (n == 31#5) = false) :
    execInstPure (.logicalImm .W64 .AND .sp (.gpr n) mask) s
      = { s with sp := s.regs.read n &&& mask, pc := s.pc + 4#64 } := by
  simp [execInstPure, evalLogical, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hn]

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

theorem exec_bl (s : State) (off : BitVec 64) :
    execInstPure (.bl off) s = { s with regs := s.regs.write 30#5 (s.pc + 4#64), pc := s.pc + off } := by
  rfl

theorem exec_movz32 (s : State) (d : BitVec 5) (imm : BitVec 16) (hd : (d == 31#5) = false) :
    execInstPure (.moveWide .W32 .MOVZ (.gpr d) imm 0) s
      = { s with regs := s.regs.write d (imm.zeroExtend 64), pc := s.pc + 4#64 } := by
  simp [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd]

theorem exec_ret (s : State) : execInstPure (.ret (.gpr 30#5)) s
    = { s with pc := s.regs.read 30#5 } := by
  simp [execInstPure, CpuState.readReg64, CpuState.setPC]

/-! ## Frame slots -/

theorem apart_nat (b : BitVec 64) (o k o' n : Nat) (h : o + k ≤ o' ∨ o' + n ≤ o)
    (ho : o + k < 2 ^ 32) (ho' : o' + n < 2 ^ 32) :
    Apart (b + BitVec.ofNat 64 o) k (b + BitVec.ofNat 64 o') n := by
  intro i hi
  unfold Off
  have e : b + BitVec.ofNat 64 o + BitVec.ofNat 64 i - (b + BitVec.ofNat 64 o')
      = BitVec.ofNat 64 (o + i) - BitVec.ofNat 64 o' := by
    rw [BitVec.ofNat_add]; bv_omega
  rw [e, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem r64w64 (m : Memory) (base v : BitVec 64) (o o' : Nat) (h : o + 8 ≤ o' ∨ o' + 8 ≤ o)
    (ho : o < 2 ^ 31) (ho' : o' < 2 ^ 31) :
    (m.write64 (base + BitVec.ofNat 64 o') v).read64 (base + BitVec.ofNat 64 o)
      = m.read64 (base + BitVec.ofNat 64 o) :=
  read64_write64_apart _ _ _ _ (apart_nat base o 8 o' 8 h (by omega) (by omega))

theorem nf8 (base : BitVec 64) (o : Nat) :
    base + BitVec.ofNat 64 o + 8#64 = base + BitVec.ofNat 64 (o + 8) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-- The bytes `[base + o, base + o + n)` lie in the stack below `sp0 = base + top`. -/
theorem inSet_frame (lo base : BitVec 64) (top o n : Nat) (hon : o + n ≤ top)
    (hb : lo.toNat ≤ base.toNat) (ht : base.toNat + top < 2 ^ 64) :
    InSet (stackBelow lo (base + BitVec.ofNat 64 top)) (base + BitVec.ofNat 64 o) n := by
  intro i hi
  unfold stackBelow
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_of _ _ (by omega),
    toNat_add_of _ _ (by omega)]
  omega

theorem rwN_frame {m : Memory} (lo base : BitVec 64) (top o n : Nat) (hon : o + n ≤ top)
    (hb : lo.toNat ≤ base.toNat) (ht : base.toNat + top < 2 ^ 64)
    (h : ∀ a, stackBelow lo (base + BitVec.ofNat 64 top) a → IsRw m a) :
    RwN m (base + BitVec.ofNat 64 o) n :=
  fun i hi => h _ (inSet_frame lo base top o n hon hb ht i hi)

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

end XQ789.SealErr
end

section
-- module Solutions.XClr.XQ789.SealErrPre
/-!
# q789 seal error path: from the wrapper's entry to the static's `cmp x4, x25`

Both runs execute the wrapper `aead_chacha20_poly1305_sealv` (frame, the tag length byte, the
two stack arguments, the call) and the static `chacha20_poly1305_sealv`'s prologue (frame, the
callee-saved registers, `sp` aligned to 64, `tag_len` reloaded into `x25`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace XQ789.SealErr

theorem nfk (base : BitVec 64) (o j : Nat) :
    base + BitVec.ofNat 64 o + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (o + j) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

end XQ789.SealErr
end

section
-- module Solutions.XClr.XQ789.SealErr
/-!
# q789: `seal_err_chacha`, the loop-free error paths of the ChaCha20 seal method

The two runs execute the wrapper and the static's prologue (`prologue`), take the same branch on
the public `max_out_tag_len < tag_len` or `nonce_len ≠ 12` (`branches`), call `ERR_put_error`
(`reach_call` with `XClr.ErrF.put`), and return through both epilogues (`epilogue`). The stop state's
obligations come from `apiPost_put` and the two `LowEq`s.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace XQ789.SealErr

/-- What the proof uses of `ApiPre`/`GluePre` for the seal method, in one state. -/
theorem api_facts {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : State} (hH : XClr.HeapLF prog HInv) (hA : ApiPre HInv EInv env p (glueSealShape p) s)
    (hG : GluePre p s) :
    s.regs.read 0#5 = p.q ∧ s.regs.read 4#5 = BitVec.ofNat 64 p.tag.2 ∧
    s.regs.read 7#5 = BitVec.ofNat 64 p.nonce.2 ∧ p.tag.2 ≤ 2 ^ 48 ∧ p.nonce.2 ≤ 2 ^ 48 ∧
    p.stackLo.toNat + 24576 ≤ s.sp.toNat ∧ s.sp.toNat ≤ 2 ^ 48 ∧
    (∀ a, stackBelow p.stackLo s.sp a → IsRw s.mem a ∧ ¬ InImage a ∧ env.others a) ∧
    (∀ i, i < 16 → IsReadable s.mem (s.sp + BitVec.ofNat 64 i)) ∧
    IsRw s.mem (p.q + 0x238#64) ∧ ¬ env.others (p.q + 0x238#64) ∧
    (s.mem.read8 (p.q + 0x238#64)).toNat = p.tagLen ∧ p.tagLen ≤ 16 ∧
    (∀ i : BitVec 5, i.toNat < 8 → ¬ p.sec.regs i) ∧ ¬ p.sec.regs 30 := by
  obtain ⟨hHI, -, -, -, -, -, -, -, -, hargs, hbnd, -, -, -, -, -, -, -, -, -, -, hstkarg, hsecreg,
    h30, hstkok, hstkoth⟩ := hA
  obtain ⟨hobj, htl, htl16, -⟩ := hG
  have a0 := hargs.1 0 (by simp [glueSealShape]) (by omega) List.not_mem_nil
  have a4 := hargs.1 4 (by simp [glueSealShape]) (by omega) List.not_mem_nil
  have a7 := hargs.1 7 (by simp [glueSealShape]) (by omega) List.not_mem_nil
  have btag := hbnd p.tag (by simp [glueSealShape, Shape.all])
  have bnon := hbnd p.nonce (by simp [glueSealShape, Shape.all])
  obtain ⟨hq0, e, he, -, hine⟩ := hobj
  have hlive := ((hH.live _ _ _ _ _ _ _ hHI).2 e he)
  have hqq : p.q.toNat < 2 ^ 48 := by
    have := hine p.q ⟨hq0, by unfold InRange; simp [ctxSize]⟩
    unfold InRange at this; omega
  have hin : CtxObj p.q (p.q + 0x238#64) := by
    refine ⟨hq0, ?_⟩
    unfold InRange ctxSize
    rw [show (0x238#64 : BitVec 64) = BitVec.ofNat 64 568 from rfl, toNat_add_of _ _ (by omega)]
    omega
  have hr := hlive.2 _ (hine _ hin)
  refine ⟨by simpa [glueSealShape] using a0, by simpa [glueSealShape, len64] using a4,
    by simpa [glueSealShape, len64] using a7, by simp at btag; omega, by simp at bnon; omega,
    hstkok.1, hstkok.2.1, fun a ha => ⟨(hstkok.2.2 a ha).1, (hstkok.2.2 a ha).2, hstkoth a ha⟩,
    fun i hi => (hstkarg _ ?_).2, hr.1, hr.2.1, ?_, htl16, fun i hi => hsecreg i (by
      simp [glueSealShape]; omega) (by simp [glueSealShape]), h30⟩
  · show InRange s.sp (8 * ((glueSealShape p).args.length - 8)) _
    simp only [glueSealShape, List.length_cons, List.length_nil]
    have := hstkok.2.1
    unfold InRange
    rw [toNat_add_of _ _ (by omega)]
    omega
  · simpa [ctxTagLenOff] using htl

end XQ789.SealErr
end

section
-- module Solutions.XClr.XQ789.SealErr2Loop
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

namespace XQ789.SealErr2

open XQ789.SealErr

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

end XQ789.SealErr2
end

section
-- module Solutions.XClr.XQ789.SealErr2Path
/-!
# q789 seal method: from the checks to `ERR_put_error` along the "too large" path

Both checks pass (`max_out_tag_len ≥ tag_len`, `nonce_len = 12`); `ldp x19, x20, [x29, #96]`
loads the AD span; `cbz x2` falls through (at least one iovec); the iovec lengths are summed
(`sum_loop`); the sum is at least `2^38 - 64` (`b.cc` not taken), so the runs reach
`bl ERR_put_error` with `(30, 0, 117, file, 140)`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace XQ789.SealErr2

open XQ789.SealErr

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

end XQ789.SealErr2
end

section
-- module Solutions.XClr.XQ789.SealErr2
/-!
# q789: `seal_err2_chacha`, the "input too large" error path of the ChaCha20 seal method

The two runs execute the wrapper and the static's prologue (`prologue2`), pass both checks, load
`x19`, `x20`, sum the iovec lengths (`sum_loop`) and, the sum being at least `2^38 - 64`, call
`ERR_put_error(30, 0, 117, file, 140)` (`branches2`, `tail2`); from there the proof is that of
`seal_err_chacha` (the put via `reach_call`, the epilogue), with `x19`, `x20` among the secrets
at the call (`secP2`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace XQ789.SealErr2

open XQ789.SealErr

theorem readLe_read64 (m : Memory) (a : BitVec 64) : (m.read64 a).toNat = readLe m a 8 := by
  have app : ∀ {n : Nat} (x : BitVec n) (y : BitVec 8),
      (x ++ y).toNat = x.toNat * 256 + y.toNat := by
    intro n x y
    rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]
  unfold Mem.read64
  simp only [readLe, app, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero]
  omega

variable {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}

theorem iov_bound {s : State} (hA : ApiPre HInv EInv env p (glueSealShape p) s) :
    p.iovAt.toNat + 24 * p.iov.length ≤ 2 ^ 48 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hbnd, -⟩ := hA
  have := hbnd (p.iovAt, 24 * p.iov.length) (by simp [glueSealShape, Shape.all, vecArrays])
  simpa using this

end XQ789.SealErr2
end

section
-- module Solutions.XClr.XQ791.SealAsm1Base
/-!
# q791 `seal_asm1_chacha`: instruction and memory lemmas

Execution lemmas for the instructions of the assembly-kernel success path of
`chacha20_poly1305_sealv` that the error paths (q789) did not use (`mov xd, xm`, `cbz`/`cbnz`
taken, `ldp`/`stp` of `q` registers, loads from readable memory), and byte-level memory facts.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace XQ791.SealAsm1

open XQ789 XQ789.SealErr XQ789.SealErr2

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

theorem exec_cbnz_nz (s : State) (n : BitVec 5) (off : BitVec 64) (hn : (n == 31#5) = false)
    (h : s.regs.read n ≠ 0#64) :
    execInstPure (.cbz .W64 true (.gpr n) off) s = { s with pc := s.pc + off } := by
  simp [execInstPure, CpuState.readReg, CpuState.readReg64, CpuState.setPC, hn, h]

theorem exec_cbnz_z (s : State) (n : BitVec 5) (off : BitVec 64) (hn : (n == 31#5) = false)
    (h : s.regs.read n = 0#64) :
    execInstPure (.cbz .W64 true (.gpr n) off) s = { s with pc := s.pc + 4#64 } := by
  simp [execInstPure, CpuState.readReg, CpuState.readReg64, CpuState.advancePC, hn, h]

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

/-- `ldr x_d` of a doubleword from readable memory, without write-back. -/
theorem stepLdrR (pcv : BitVec 64) (o : Nat) (d : BitVec 5)
    (addr : AddrMode) (ea : BitVec 64) (v : Bool → BitVec 64)
    (hdec : decode (word o) = some (.ldr .W64 .X64 false (.gpr d) addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hd : (d == 31#5) = false)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hal : ∀ b, checkAddrSPAligned (S b) addr = true)
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hr : ∀ b, (S b).mem.canRead ea 8 = true)
    (hv : ∀ b, (S b).mem.read64 ea = v b)
    (h : Reach k s₀ (fun b => { S b with regs := (S b).regs.write d (v b), pc := pcv + 4#64 }) Q)
    (hm : ¬ InMain pcv := by unfold InMain; decide) :
    Reach k s₀ S Q := by
  refine step pcv o _ [.memRead ea 8]
    (fun b s => { s with regs := s.regs.write d (v b), pc := pcv + 4#64 })
    hdec ha ho h4 (by simp) hg hpc hra (fun b => ?_) (fun b => ?_) (clean_read _ _) h hm
  · rw [exec_ldr (S b) .W64 .X64 d addr ea (v b) hd (hal b) (hea b) (hr b)
      (by simp only [ldVal, Mem.readSized, hv b]), hpc b]
  · exact eff_ldr _ _ .W64 .X64 _ addr ea (hg b).2.2 (hal b) (by rw [hea b]) (hr b)

/-! ## Memory -/

theorem Wrote.mono {A B : BitVec 64 → Prop} {m m' : Memory} (w : Wrote A m m')
    (h : ∀ a, A a → B a) : Wrote B m m' :=
  ⟨w.perm, w.vm, fun x hx => w.rd x (fun ha => hx (h x ha))⟩

theorem Wrote.w32 {A : BitVec 64 → Prop} {m : Memory} {a : BitVec 64} (v : BitVec 32)
    (ha : InSet A a 4) (h : RwN m a 4) : Wrote A m (m.write32 a v) := by
  unfold Mem.write32
  have e0 : a + 0#64 = a + BitVec.ofNat 64 0 := rfl
  have e1 : a + 1#64 = a + BitVec.ofNat 64 1 := rfl
  have e2 : a + 2#64 = a + BitVec.ofNat 64 2 := rfl
  have e3 : a + 3#64 = a + BitVec.ofNat 64 3 := rfl
  simp only [e0, e1, e2, e3]
  exact ((((Wrote.refl A m).next ha h (i := 0) (by omega) _).next ha h (i := 1) (by omega) _).next
    ha h (i := 2) (by omega) _).next ha h (i := 3) (by omega) _

theorem Wrote.then32 {A : BitVec 64 → Prop} {m m' : Memory} {a : BitVec 64} (v : BitVec 32)
    (w : Wrote A m m') (ha : InSet A a 4) (h : RwN m a 4) : Wrote A m (m'.write32 a v) :=
  w.trans (Wrote.w32 v ha (w.rwN h))

theorem read8_write64_in (m : Memory) (a v : BitVec 64) (i : Nat) (hi : i < 8) :
    (m.write64 a v).read8 (a + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8 := by
  unfold Mem.write64
  simp only [read8_write8]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [BitVec.add_right_inj, if_true, if_false,
      BitVec.ofNat_eq_ofNat, Nat.reduceMul] <;> rfl

theorem readLe_zero : ∀ (n : Nat) (m : Memory) (a : BitVec 64), Zero m a n → readLe m a n = 0
  | 0, _, _, _ => rfl
  | n + 1, m, a, h => by
    have h0 := h 0 (by omega)
    rw [BitVec.add_zero] at h0
    have ih := readLe_zero n m (a + 1#64) (fun i hi => by
      have := h (i + 1) (by omega)
      rwa [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
        ← BitVec.ofNat_add, Nat.add_comm 1 i])
    simp only [readLe, h0, ih]
    rfl

theorem zero_write64 (m : Memory) (a : BitVec 64) : Zero (m.write64 a 0#64) a 8 := by
  intro i hi
  rw [read8_write64_in _ _ _ _ hi]
  simp

theorem zero_congr {m m' : Memory} {a : BitVec 64} {n : Nat} (h : Zero m a n)
    (hk : ∀ i, i < n → m'.read8 (a + BitVec.ofNat 64 i) = m.read8 (a + BitVec.ofNat 64 i)) :
    Zero m' a n := fun i hi => (hk i hi).trans (h i hi)

/-- Reading the bytes of an 8-byte write gives the same values over any memory. -/
theorem read8_write64_eq (m m' : Memory) (c v a : BitVec 64) (ha : InRange c 8 a) :
    (m.write64 c v).read8 a = (m'.write64 c v).read8 a := by
  have e : a = c + BitVec.ofNat 64 (a - c).toNat := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
  have hlt : (a - c).toNat < 8 := by
    unfold InRange at ha; rw [BitVec.toNat_sub]; omega
  rw [e, read8_write64_in _ _ _ _ hlt, read8_write64_in _ _ _ _ hlt]

theorem readLe_write64_same (m : Memory) (a v : BitVec 64) :
    readLe (m.write64 a v) a 8 = v.toNat := by
  rw [← readLe_read64, read64_write64_same]

theorem r64w32 (m : Memory) (base : BitVec 64) (v : BitVec 32) (o o' : Nat)
    (h : o + 8 ≤ o' ∨ o' + 4 ≤ o) (ho : o < 2 ^ 31) (ho' : o' < 2 ^ 31) :
    (m.write32 (base + BitVec.ofNat 64 o') v).read64 (base + BitVec.ofNat 64 o)
      = m.read64 (base + BitVec.ofNat 64 o) :=
  read64_write32_apart _ _ _ _ (apart_nat base o 8 o' 4 h (by omega) (by omega))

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

end XQ791.SealAsm1
end

section
-- module Solutions.XClr.XQ791.SealAsm1Call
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

namespace XQ791.SealAsm1

open XQ789 XQ789.SealErr XQ789.SealErr2

theorem sp3_facts {b2 : BitVec 64} (h : 864 ≤ b2.toNat) :
    (sp3 b2).toNat % 64 = 0 ∧ (sp3 b2).toNat ≤ b2.toNat - 864 ∧
      b2.toNat - 864 < (sp3 b2).toNat + 64 := by
  have f3 := and64_facts (b2 - 864#64)
  have e864 : (b2 - 864#64).toNat = b2.toNat - 864 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  rw [e864] at f3
  exact f3

section
variable {p : ApiArgs} {s : Bool → State} {b2 : BitVec 64}

theorem lowEq_callSec (pr : BitVec 5 → Prop) (pm : BitVec 64 → Prop) {X : Bool → State}
    (hlow : LowEq p.sec (s false) (s true))
    (hperm : ∀ b a, (X b).mem.perm a = (s b).mem.perm a)
    (hvm : ∀ b a, (X b).mem.vmMeta a = (s b).mem.vmMeta a)
    (hos : ∀ b, (X b).os = (s b).os) (htp : ∀ b, (X b).tpidrEl0 = (s b).tpidrEl0)
    (hfpsr : (X false).fpsr = (X true).fpsr) (hexcl : (X false).exclFails = (X true).exclFails)
    (h31 : ¬ p.sec.regs 31 → (X false).regs.read 31 = (X true).regs.read 31)
    (hsp : (X false).sp = (X true).sp) (hpc : (X false).pc = (X true).pc)
    (hdit : (X false).dit = (X true).dit) (hst : (X false).status = (X true).status)
    (hr : ∀ i, pr i → (X false).regs.read i = (X true).regs.read i)
    (hm : ∀ a, pm a → (X false).mem.read8 a = (X true).mem.read8 a) :
    LowEq (callSec p pr pm) (X false) (X true) := by
  obtain ⟨_, _, _, _, lperm, lvm, _, _, _, ltp, _, _, _, _, los⟩ := hlow
  refine ⟨fun i hi => ?_, fun i hi => absurd trivial hi, fun i hi => absurd trivial hi,
    fun h => absurd trivial h, fun a => by rw [hperm, hperm]; exact lperm a,
    fun a => by rw [hvm, hvm]; exact lvm a, fun a ha => hm a (Classical.not_not.mp ha), hsp, hpc,
    by rw [htp, htp]; exact ltp, hfpsr, hdit, hexcl, hst, by rw [hos, hos]; exact los⟩
  by_cases h : i = 31#5
  · subst h
    exact h31 (fun h' => hi (Or.inl ⟨rfl, h'⟩))
  · exact hr i (Classical.byContradiction fun h' => hi (Or.inr ⟨h, h'⟩))

end

end XQ791.SealAsm1
end

section
-- module Solutions.XClr.XQ791.SealAsm1Branch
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

namespace XQ791.SealAsm1

open XQ789 XQ789.SealErr XQ789.SealErr2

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

end XQ791.SealAsm1
end

section
-- module Solutions.XClr.XQ791.SealAsm1Key
/-!
# q791 `seal_asm1_chacha`: the key copy and the nonce `memmove` (0x1003c7c → 0x1003ca4)

`ldp q0, q1, [x0]` loads the key from the context, `str wzr, [sp, #0x290]` zeroes the counter,
`stp q0, q1, [sp, #0x270]` stores the key in the data block, and `memmove(sp + 0x294, nonce, 12)`
copies the nonce.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace XQ791.SealAsm1

open XQ789 XQ789.SealErr XQ789.SealErr2

section
variable {p : ApiArgs} {s : Bool → State} {b2 : BitVec 64}

theorem Loc.congr {m m' : Memory} (h : Loc p b2 m)
    (hk : ∀ i, i < 16 → m'.read8 (sp3 b2 + BitVec.ofNat 64 96 + BitVec.ofNat 64 i)
      = m.read8 (sp3 b2 + BitVec.ofNat 64 96 + BitVec.ofNat 64 i)) : Loc p b2 m' := by
  refine ⟨?_, ?_⟩
  · rw [read64_congr (P := fun a => m'.read8 a = m.read8 a) (fun a h => h) _
      (fun i hi => hk i (by omega))]
    exact h.o96
  · rw [read64_congr (P := fun a => m'.read8 a = m.read8 a) (fun a h => h) _
      (fun i hi => by
        have := hk (8 + i) (by omega)
        rw [nfk] at this
        rw [nfk, show 104 + i = 96 + (8 + i) by omega]
        exact this)]
    exact h.o104

end

end XQ791.SealAsm1
end

section
-- module Solutions.XClr.XQ791.SealAsm1Kern
/-!
# q791 `seal_asm1_chacha`: the kernel call (0x10040e4 → 0x10041d4)

`add x5, sp, #0x270; bl chacha20_poly1305_seal` with the iovec's buffers (or zeros) in `x0`–`x2`
and the AD chunk (or zeros) in `x3`, `x4`; then `b 0x10041d4`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace XQ791.SealAsm1

open XQ789 XQ789.SealErr XQ789.SealErr2

theorem zero_sub {m : Memory} {a : BitVec 64} {n : Nat} (h : Zero m a n) (o k : Nat)
    (hk : o + k ≤ n) : Zero m (a + BitVec.ofNat 64 o) k := fun i hi => by
  rw [nfk]; exact h _ (by omega)

end XQ791.SealAsm1
end

section
-- module Solutions.XClr.XQ791.SealAsm1Tail
/-!
# q791 `seal_asm1_chacha`: the tag copy, `*out_tag_len`, and the epilogue (0x10041d4 → return)

`ldp x8, x0, [sp, #0x60]` (the cell and the tag pointer), `cmp x25, #0x11; b.cs` (not taken: the
tag length is at most 16), `cbz x25` (no copy for an empty tag), `memmove(out_tag, sp + 0x270,
tag_len)`, `mov w0, #1; str x25, [x8]`, `b 0x1003c28`, and the static's and the wrapper's
epilogues (`epilogue1`: q789's `epilogue` from 0x1003c28, keeping `x0`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace XQ791.SealAsm1

open XQ789 XQ789.SealErr XQ789.SealErr2


theorem isReadable_of_isRw {m : Memory} {a : BitVec 64} (h : IsRw m a) : IsReadable m a :=
  ⟨⟨_, h.1, rfl⟩, h.2⟩

end XQ791.SealAsm1
end

section
-- module Solutions.XClr.XQ791.SealAsm1Facts
/-!
# q791 `seal_asm1_chacha`: facts from the method's precondition

The argument registers and stack slots, the context's key bytes, the argument arrays and their
contents, and the buffers the leaf calls receive.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace XQ791.SealAsm1

open XQ789 XQ789.SealErr XQ789.SealErr2

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s0 : State}

theorem all_of_ins {x : Buf} (hx : x ∈ (glueSealShape p).ins) : x ∈ (glueSealShape p).all := by
  unfold Shape.all; simp [hx]

theorem all_of_outs {x : Buf} (hx : x ∈ (glueSealShape p).outs) : x ∈ (glueSealShape p).all := by
  unfold Shape.all; simp [hx]

theorem all_of_arrays {x : Buf} (hx : x ∈ (glueSealShape p).arrays) :
    x ∈ (glueSealShape p).all := by
  unfold Shape.all; simp [hx]

theorem all_of_cell : cellBuf p.cell ∈ (glueSealShape p).all := by
  unfold Shape.all; simp [glueSealShape]

theorem buf_bound (hA : ApiPre HInv EInv env p (glueSealShape p) s0) {x : Buf}
    (hx : x ∈ (glueSealShape p).all) : x.1.toNat + x.2 ≤ 2 ^ 48 :=
  hA.2.2.2.2.2.2.2.2.2.2.1 x hx

theorem buf_ns (hA : ApiPre HInv EInv env p (glueSealShape p) s0) {x : Buf}
    (hx : x ∈ (glueSealShape p).all) {a : BitVec 64} (ha : InBuf x a) :
    ¬ stackBelow p.stackLo s0.sp a :=
  (hA.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x hx a ha).2.1

theorem buf_rd (hA : ApiPre HInv EInv env p (glueSealShape p) s0) {x : Buf}
    (hx : x ∈ (glueSealShape p).ins) {a : BitVec 64} (ha : InBuf x a) : IsReadable s0.mem a :=
  hA.2.2.2.2.2.2.2.2.2.2.2.1 x (List.mem_append_left _ hx) a ha

theorem buf_rw (hA : ApiPre HInv EInv env p (glueSealShape p) s0) {x : Buf}
    (hx : x ∈ (glueSealShape p).outs) {a : BitVec 64} (ha : InBuf x a) : IsRw s0.mem a :=
  hA.2.2.2.2.2.2.2.2.2.2.2.2.1 x (List.mem_append_left _ hx) a ha

theorem cell_rw (hA : ApiPre HInv EInv env p (glueSealShape p) s0) {a : BitVec 64}
    (ha : InBuf (cellBuf p.cell) a) : IsRw s0.mem a :=
  hA.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (List.mem_append_right _ (by simp [glueSealShape])) a ha

theorem inBuf_add {x : Buf} (hb : x.1.toNat + x.2 ≤ 2 ^ 48) {i : Nat} (hi : i < x.2) :
    InBuf x (x.1 + BitVec.ofNat 64 i) := by
  unfold InBuf InRange
  rw [toNat_add_of _ _ (by omega)]
  omega

/-- The bytes of an argument array: readable, outside the write set. -/
theorem arr_ok (hA : ApiPre HInv EInv env p (glueSealShape p) s0) {x : Buf}
    (hx : x ∈ (glueSealShape p).arrays) {i : Nat} (hi : i < x.2) :
    IsReadable s0.mem (x.1 + BitVec.ofNat 64 i) ∧
      ¬ GW p (glueSealShape p) s0 (x.1 + BitVec.ofNat 64 i) := by
  have hb := buf_bound hA (all_of_arrays hx)
  have hin := inBuf_add hb hi
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hrd, -, hall, -, -, hdis, -, hcarr, -⟩ := hA
  refine ⟨hrd x (List.mem_append_right _ hx) _ hin, ?_⟩
  rintro (hs | ⟨o, ho, hin'⟩)
  · exact (hall x (all_of_arrays hx) _ hin).2.1 hs
  · rcases List.mem_append.mp ho with ho | ho
    · exact hdis o (List.mem_append_left _ ho) x (List.mem_append_right _ hx) _ hin' hin
    · simp only [glueSealShape, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false] at ho
      subst ho
      exact hcarr p.cell (by simp [glueSealShape]) x hx _ hin' hin

theorem args_regs (hA : ApiPre HInv EInv env p (glueSealShape p) s0) :
    s0.regs.read 3#5 = p.tag.1 ∧ s0.regs.read 5#5 = p.cell ∧ s0.regs.read 6#5 = p.nonce.1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hargs, -⟩ := hA
  have a3 := hargs.1 3 (by simp [glueSealShape]) (by omega) List.not_mem_nil
  have a5 := hargs.1 5 (by simp [glueSealShape]) (by omega) List.not_mem_nil
  have a6 := hargs.1 6 (by simp [glueSealShape]) (by omega) List.not_mem_nil
  exact ⟨by simpa [glueSealShape] using a3, by simpa [glueSealShape] using a5,
    by simpa [glueSealShape] using a6⟩

theorem read64_of_readLe {m : Memory} {a : BitVec 64} {n : Nat} (h : readLe m a 8 = n) :
    m.read64 a = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  have hlt := (m.read64 a).isLt
  rw [readLe_read64, h] at *
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

theorem stack_args (hA : ApiPre HInv EInv env p (glueSealShape p) s0) :
    s0.mem.read64 (s0.sp + BitVec.ofNat 64 0) = p.advAt ∧
      s0.mem.read64 (s0.sp + BitVec.ofNat 64 8) = BitVec.ofNat 64 p.adv.length := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hargs, -⟩ := hA
  have a0 := hargs.2 0 (by simp [glueSealShape])
  have a1 := hargs.2 1 (by simp [glueSealShape])
  simp only [glueSealShape, len64] at a0 a1
  refine ⟨?_, ?_⟩
  · rw [read64_of_readLe a0]; simp
  · rw [read64_of_readLe a1]
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, BitVec.toNat_ofNat]
    apply BitVec.eq_of_toNat_eq
    simp

theorem iov_vals (hG : GluePre p s0) {v : Iovec} (hv : p.iov = [v]) :
    s0.mem.read64 (p.iovAt + BitVec.ofNat 64 0) = v.1 ∧
      s0.mem.read64 (p.iovAt + BitVec.ofNat 64 8) = v.2.1 ∧
      s0.mem.read64 (p.iovAt + BitVec.ofNat 64 16) = BitVec.ofNat 64 v.2.2 := by
  obtain ⟨h1, h2, h3⟩ := hG.2.2.2.1 0 (by simp [hv])
  simp only [hv, List.getElem_cons_zero, Nat.mul_zero, Nat.zero_add] at h1 h2 h3
  refine ⟨?_, ?_, read64_of_readLe h3⟩
  · rw [read64_of_readLe h1]; simp
  · rw [read64_of_readLe h2]; simp

theorem ad_vals (hG : GluePre p s0) {a : Buf} (ha : p.adv = [a]) :
    s0.mem.read64 (p.advAt + BitVec.ofNat 64 0) = a.1 ∧
      s0.mem.read64 (p.advAt + BitVec.ofNat 64 8) = BitVec.ofNat 64 a.2 := by
  obtain ⟨h1, h2⟩ := hG.2.2.2.2.1 0 (by simp [ha])
  simp only [ha, List.getElem_cons_zero, Nat.mul_zero, Nat.zero_add] at h1 h2
  refine ⟨?_, read64_of_readLe h2⟩
  rw [read64_of_readLe h1]; simp

theorem iov_arr : (p.iovAt, 24 * p.iov.length) ∈ (glueSealShape p).arrays := by
  simp [glueSealShape, vecArrays]

theorem ad_arr : (p.advAt, 16 * p.adv.length) ∈ (glueSealShape p).arrays := by
  simp [glueSealShape, vecArrays]

theorem iov_in {v : Iovec} (hv : p.iov = [v]) : (v.2.1, v.2.2) ∈ (glueSealShape p).ins := by
  simp [glueSealShape, hv, Iovec.inBuf]

theorem iov_out {v : Iovec} (hv : p.iov = [v]) : (v.1, v.2.2) ∈ (glueSealShape p).outs := by
  simp [glueSealShape, hv, Iovec.outBuf]

theorem ad_in {a : Buf} (ha : p.adv = [a]) : a ∈ (glueSealShape p).ins := by
  simp [glueSealShape, ha]

theorem nonce_in : p.nonce ∈ (glueSealShape p).ins := by
  simp [glueSealShape]

theorem tag_out : p.tag ∈ (glueSealShape p).outs := by
  simp [glueSealShape]

theorem gw_out {x : Buf} (hx : x ∈ (glueSealShape p).outs) {a : BitVec 64} (ha : InBuf x a) :
    GW p (glueSealShape p) s0 a :=
  Or.inr ⟨x, List.mem_append_left _ hx, ha⟩

theorem gw_cell {a : BitVec 64} (ha : InBuf (cellBuf p.cell) a) : GW p (glueSealShape p) s0 a :=
  Or.inr ⟨_, List.mem_append_right _ (by simp [glueSealShape]), ha⟩

theorem iov_sd (hA : ApiPre HInv EInv env p (glueSealShape p) s0) {v : Iovec} (hv : p.iov = [v]) :
    SameOrDisjoint (v.1, v.2.2) (v.2.1, v.2.2) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hal, -⟩ := hA
  have h := hal 0 (by simp [glueSealShape, hv]) (1 + p.adv.length) (by simp [glueSealShape, hv]; omega)
  have e1 : ((glueSealShape p).outs[0]'(by simp [glueSealShape, hv])) = (v.1, v.2.2) := by
    simp [glueSealShape, hv, Iovec.outBuf]
  have e2 : ((glueSealShape p).ins[1 + p.adv.length]'(by simp [glueSealShape, hv]; omega)) =
      (v.2.1, v.2.2) := by
    simp only [glueSealShape, hv, List.map_cons, List.map_nil]
    rw [List.getElem_append_right (by simp; omega)]
    simp [Iovec.inBuf]
  rw [e1, e2] at h
  rcases h with h | ⟨-, h⟩
  · exact Or.inr h
  · exact Or.inl h

theorem iov_small {v : Iovec} (hv : p.iov = [v])
    (hsmall : (p.iov.map fun v => v.2.2).sum < callLimit) : v.2.2 < 2 ^ 38 - 64 := by
  simp only [hv, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    callLimit] at hsmall
  omega

end

end XQ791.SealAsm1
end

section
-- module Solutions.XClr.XQ791.GSealBase
/-!
# q791 generic seal framework: the static `chacha20_poly1305_sealv` from its own entry

Both seal methods (`aead_chacha20_poly1305_sealv` at 0x1003b04 and
`aead_xchacha20_poly1305_sealv` at 0x1004878) call the same static `chacha20_poly1305_sealv`
(0x1003b64). The ChaCha20 slices are written from the ChaCha20 method's entry; here the static's
paths are stated ONCE from the static's entry `T`, generic in the caller's frame:

* `s` — the method's entry pair (kept for `ApiPre`, `GW`, the secrets and the final `apiSecOut`);
* `T` — the static's entry pair (pc 0x1003b64), `b2` its frame base (`(T b).sp = b2 + 96`),
  `fs` the distance from `b2` to the method's entry `sp` (144 for ChaCha20, 272 for XChaCha20);
* `K` (`x0`), `N` (`x6`), `nl` (`x7`): the key pointer, the nonce pointer and the nonce length
  the static is given; `R` (`x30`): its return address.

`StaticPre` is what holds at `T`; `StaticOut … ok w V` is what holds at the static's return `R`
(continuation-passing: a static path proves `Reach k s T Q` from
`∀ w V, StaticOut … ok w V → Reach k s V Q`). `StaticOut` carries the method's final obligations
in a form independent of the wrapper's epilogue: `post` gives `ApiPost`/`ObjKept`/`EnvKept` for any
state that agrees with `V` in memory, OS state and thread pointer and returns from the method
(`AbiReturn`), `low` the low equivalence at the method's output secrets with `x1`–`x30` secret
(the wrapper restores `x19`–`x30` from its frame), `top` the wrapper's frame `[T.sp, s.sp)`
untouched.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace XQ791.GSeal

open XQ789 XQ789.SealErr XQ789.SealErr2 XQ791.SealAsm1

section
variable {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s T : Bool → State} {b2 : BitVec 64} {fs : Nat} {K N R : BitVec 64} {nl : Nat}
  {prog : Program}

theorem StaticPre.h48 (G : StaticPre HInv EInv env p s T b2 fs K N R nl) :
    b2.toNat + fs ≤ 2 ^ 48 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hstkok, -⟩ :=
    G.api false
  have h1 := hstkok.2.1
  have e := G.sp0 false
  have := G.fs2
  have hb : b2.toNat + fs < 2 ^ 64 ∨ 2 ^ 64 ≤ b2.toNat + fs := by omega
  rcases hb with hb | hb
  · rw [e, toNat_add_of _ _ hb] at h1; exact h1
  · exfalso
    have := G.lo
    have : (s false).sp.toNat = (b2.toNat + fs) % 2 ^ 64 := by
      rw [e, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := fs) (by omega)]
    have := b2.isLt
    have := hstkok.1
    simp only [glueSealShape, glueStackNeed] at this
    omega

theorem StaticPre.spn (G : StaticPre HInv EInv env p s T b2 fs K N R nl) (b : Bool) :
    (s b).sp.toNat = b2.toNat + fs := by
  have := G.h48; rw [G.sp0 b, toNat_add_of _ _ (by omega)]

theorem StaticPre.tspn (G : StaticPre HInv EInv env p s T b2 fs K N R nl) (b : Bool) :
    (T b).sp.toNat = b2.toNat + 96 := by
  have := G.h48; have := G.fs1; rw [G.sp b, toNat_add_of _ _ (by omega)]

/-- The stack below the method's entry `sp`, at the static's entry: writable, off the image, in
`others`. -/
theorem StaticPre.stk (G : StaticPre HInv EInv env p s T b2 fs K N R nl) (b : Bool) {a : BitVec 64}
    (ha : stackBelow p.stackLo (s b).sp a) :
    IsRw (T b).mem a ∧ ¬ InImage a ∧ env.others a := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hstkok, hstk⟩ :=
    G.api b
  exact ⟨(G.mem b).isRw (hstkok.2.2 a ha).1, (hstkok.2.2 a ha).2, hstk a ha⟩

/-- The static's own region (below its entry `sp`) lies in the method's. -/
theorem StaticPre.below (G : StaticPre HInv EInv env p s T b2 fs K N R nl) (b : Bool)
    {a : BitVec 64} (ha : stackBelow p.stackLo (b2 + BitVec.ofNat 64 96) a) :
    stackBelow p.stackLo (s b).sp a := by
  have := G.h48; have := G.fs1
  unfold stackBelow at ha ⊢
  rw [toNat_add_of _ _ (by omega)] at ha
  rw [G.spn b]; omega

end

end XQ791.GSeal
end

section
-- module Solutions.XClr.XQ791.GSealErrPre
/-!
# q791 generic seal: the static's prologue and its first two checks, from the static's entry

```
0x1003b64  stp  x29, x30, [sp, #-96]!
0x1003b68  sub  x9, sp, #0x360
0x1003b6c  stp  x28, x27, [sp, #16]
0x1003b70  mov  x29, sp
0x1003b74  stp  x26, x25 / x24, x23 / x22, x21 / x20, x19 at sp + 32 .. 80
0x1003b84  and  sp, x9, #~0x3f
0x1003b88  ldr  x25, [x29, #112]          (the tag length, the third stack argument)
0x1003b8c  cmp  x4, x25; b.cs 0x1003bb0    (max_out_tag_len < tag_len: put(103, 124))
0x1003bb0  cmp  x7, #12; b.ne 0x1003c08    (nonce_len ≠ 12: put(121, 128))
```

A copy of `XQ789.SealErr.prologue`'s second half and of `XQ789.SealErr.branches`, relative to the
static's entry pair `T` (the frame slots hold `T`'s registers).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace XQ791.GSeal

open XQ789 XQ789.SealErr XQ789.SealErr2 XQ791.SealAsm1

theorem gslots_congr {T : State} {b2 : BitVec 64} {m m' : Memory}
    (h : GSlots T b2 m) (hb : b2.toNat + 96 < 2 ^ 64)
    (hm : ∀ a, InRange b2 96 a → m'.read8 a = m.read8 a) : GSlots T b2 m' := by
  have r : ∀ o : Nat, o + 8 ≤ 96 →
      m'.read64 (b2 + BitVec.ofNat 64 o) = m.read64 (b2 + BitVec.ofNat 64 o) := by
    intro o ho
    refine read64_congr (P := InRange b2 96) hm _ (fun i hi => ?_)
    rw [nfk]
    unfold InRange
    rw [toNat_add_of _ _ (by omega)]
    omega
  obtain ⟨h0, h8, h16, h24, h32, h40, h48, h56, h64, h72, h80, h88⟩ := h
  exact ⟨(r 0 (by omega)).trans h0, (r 8 (by omega)).trans h8, (r 16 (by omega)).trans h16,
    (r 24 (by omega)).trans h24, (r 32 (by omega)).trans h32, (r 40 (by omega)).trans h40,
    (r 48 (by omega)).trans h48, (r 56 (by omega)).trans h56, (r 64 (by omega)).trans h64,
    (r 72 (by omega)).trans h72, (r 80 (by omega)).trans h80, (r 88 (by omega)).trans h88⟩

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 4000000 in
theorem gprologue {k : State → State} (s T : Bool → State) (lo b2 : BitVec 64) (tl : Nat)
    (Q : (Bool → State) → Prop)
    (hg : Good T) (hil : ∀ b, ImageLoaded (T b))
    (hpc : ∀ b, (T b).pc = 0x1003b64#64) (hsp : ∀ b, (T b).sp = b2 + BitVec.ofNat 64 96)
    (hra : ∀ b, (s b).regs.read 30 = 0x1005660#64)
    (hal : b2.toNat % 16 = 0) (hlo2 : lo.toNat + 1024 ≤ b2.toNat) (h48 : b2.toNat + 128 < 2 ^ 64)
    (hspo : ∀ b, b2.toNat + 96 ≤ (s b).sp.toNat)
    (hstk : ∀ b a, stackBelow lo (b2 + BitVec.ofNat 64 96) a → IsRw (T b).mem a)
    (hstkI : ∀ a, stackBelow lo (b2 + BitVec.ofNat 64 96) a → ¬ InImage a)
    (h112 : ∀ b, RwN (T b).mem (b2 + BitVec.ofNat 64 112) 8)
    (htl : ∀ b, (T b).mem.read64 (b2 + BitVec.ofNat 64 112) = BitVec.ofNat 64 tl)
    (hcont : ∀ V : Bool → State, GMid0 T lo b2 tl V → Reach k s V Q) :
    Reach k s T Q := by
  have hlo : lo.toNat ≤ b2.toNat := by omega
  have hA := hstkI
  have rw' : ∀ b (o n : Nat), o + n ≤ 96 → RwN (T b).mem (b2 + BitVec.ofNat 64 o) n :=
    fun b o n h => rwN_frame lo b2 96 o n h hlo (by omega) (hstk b)
  have ins : ∀ (o : Nat), o + 8 ≤ 96 →
      InSet (stackBelow lo (b2 + BitVec.ofNat 64 96)) (b2 + BitVec.ofNat 64 o) 8 :=
    fun o h => inSet_frame lo b2 96 o 8 h hlo (by omega)
  have al : ∀ o : Nat, o % 16 = 0 → o ≤ 96 →
      ((b2 + BitVec.ofNat 64 o) &&& 0xf#64 == 0#64) = true := fun o h1 h2 =>
    aligned_of _ (by rw [toNat_add_of _ _ (by omega)]; omega)
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005660#64 → ∀ b, pc ≠ (s b).regs.read 30 :=
    fun pc h b => by rw [hra b]; exact h
  have w3 : ∀ b, Wrote (stackBelow lo (b2 + BitVec.ofNat 64 96)) (T b).mem (T b).mem :=
    fun b => Wrote.refl _ _
  have g1 : ∀ b (W : Memory), Wrote (stackBelow lo (b2 + BitVec.ofNat 64 96)) (T b).mem W →
      Code W := fun b W w => code_wrote (hg b).1 w hA
  -- stp x29, x30, [sp, #-96]!
  have e0 : b2 + BitVec.ofNat 64 96 + 0xffffffffffffffa0#64 = b2 + BitVec.ofNat 64 0 := by bv_omega
  refine stepStpPre 0x1003b64#64 11108 (.gpr 29#5) (.gpr 30#5) 0xffffffffffffffa0#64
    (b2 + BitVec.ofNat 64 96) (fun b => (T b).regs.read 29#5) (fun b => (T b).regs.read 30#5)
    rfl rfl (by decide) (by decide) hg hpc
    (hne _ (by decide)) hsp (fun b => by
      show ((T b).sp &&& 0xf#64 == 0#64) = true; rw [hsp b]; exact al 96 rfl (by omega))
    (fun b => by rw [e0]; exact rw' b 0 8 (by omega))
    (fun b => by rw [e0, nf8]; exact rw' b 8 8 (by omega))
    (fun _ => rfl) (fun _ => rfl) ?_
    (by rw [e0, toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega)]; omega)
  simp only [e0, nf8, Nat.reduceAdd]
  have w4 := fun b => ((w3 b).then64 ((T b).regs.read 29#5) (ins 0 (by omega))
    (rw' b 0 8 (by omega))).then64 ((T b).regs.read 30#5) (ins 8 (by omega)) (rw' b 8 8 (by omega))
  -- sub x9, sp, #0x360
  refine stepA 0x1003b68#64 11112 (.addSubImm .W64 .SUB (.gpr 9#5) .sp 0x360#12 false)
    (fun _ t => { t with regs := t.regs.write 9#5 (b2 - 864#64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w4 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
  · rw [exec_subfromsp _ _ _ rfl]
    dsimp only
    rw [show (0x360#12).zeroExtend 64 = BitVec.ofNat 64 864 from rfl,
      show b2 + BitVec.ofNat 64 0 - BitVec.ofNat 64 864 = b2 - 864#64 by bv_omega]
  refine stepStp 0x1003b6c#64 11116 (.gpr 28#5) (.gpr 27#5) (.Offset .sp 16#64)
    (b2 + BitVec.ofNat 64 16) (fun b => (T b).regs.read 28#5) (fun b => (T b).regs.read 27#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w4 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 16, none) = _; rw [nfk])
    (fun b => (w4 b).rwN (rw' b 16 8 (by omega)))
    (fun b => by rw [nf8]; exact (w4 b).rwN (rw' b (16 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w5 := fun b => ((w4 b).then64 ((T b).regs.read 28#5) (ins 16 (by omega))
    (rw' b 16 8 (by omega))).then64 ((T b).regs.read 27#5) (ins (16 + 8) (by omega))
    (rw' b (16 + 8) 8 (by omega))
  -- mov x29, sp
  refine stepA 0x1003b70#64 11120 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0x000#12 false)
    (fun _ t => { t with regs := t.regs.write 29#5 (b2 + BitVec.ofNat 64 0), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w5 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
  · rw [exec_addfromsp _ _ _ rfl]
    dsimp only
    rw [show (0x000#12).zeroExtend 64 = BitVec.ofNat 64 0 from rfl, nfk]
  refine stepStp 0x1003b74#64 11124 (.gpr 26#5) (.gpr 25#5) (.Offset .sp 32#64)
    (b2 + BitVec.ofNat 64 32) (fun b => (T b).regs.read 26#5) (fun b => (T b).regs.read 25#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w5 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 32, none) = _; rw [nfk])
    (fun b => (w5 b).rwN (rw' b 32 8 (by omega)))
    (fun b => by rw [nf8]; exact (w5 b).rwN (rw' b (32 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w6 := fun b => ((w5 b).then64 ((T b).regs.read 26#5) (ins 32 (by omega))
    (rw' b 32 8 (by omega))).then64 ((T b).regs.read 25#5) (ins (32 + 8) (by omega))
    (rw' b (32 + 8) 8 (by omega))
  refine stepStp 0x1003b78#64 11128 (.gpr 24#5) (.gpr 23#5) (.Offset .sp 48#64)
    (b2 + BitVec.ofNat 64 48) (fun b => (T b).regs.read 24#5) (fun b => (T b).regs.read 23#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w6 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 48, none) = _; rw [nfk])
    (fun b => (w6 b).rwN (rw' b 48 8 (by omega)))
    (fun b => by rw [nf8]; exact (w6 b).rwN (rw' b (48 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w7 := fun b => ((w6 b).then64 ((T b).regs.read 24#5) (ins 48 (by omega))
    (rw' b 48 8 (by omega))).then64 ((T b).regs.read 23#5) (ins (48 + 8) (by omega))
    (rw' b (48 + 8) 8 (by omega))
  refine stepStp 0x1003b7c#64 11132 (.gpr 22#5) (.gpr 21#5) (.Offset .sp 64#64)
    (b2 + BitVec.ofNat 64 64) (fun b => (T b).regs.read 22#5) (fun b => (T b).regs.read 21#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w7 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 64, none) = _; rw [nfk])
    (fun b => (w7 b).rwN (rw' b 64 8 (by omega)))
    (fun b => by rw [nf8]; exact (w7 b).rwN (rw' b (64 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w8 := fun b => ((w7 b).then64 ((T b).regs.read 22#5) (ins 64 (by omega))
    (rw' b 64 8 (by omega))).then64 ((T b).regs.read 21#5) (ins (64 + 8) (by omega))
    (rw' b (64 + 8) 8 (by omega))
  refine stepStp 0x1003b80#64 11136 (.gpr 20#5) (.gpr 19#5) (.Offset .sp 80#64)
    (b2 + BitVec.ofNat 64 80) (fun b => (T b).regs.read 20#5) (fun b => (T b).regs.read 19#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w8 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 80, none) = _; rw [nfk])
    (fun b => (w8 b).rwN (rw' b 80 8 (by omega)))
    (fun b => by rw [nf8]; exact (w8 b).rwN (rw' b (80 + 8) 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  simp only [nf8, Nat.reduceAdd]
  have w9 := fun b => ((w8 b).then64 ((T b).regs.read 20#5) (ins 80 (by omega))
    (rw' b 80 8 (by omega))).then64 ((T b).regs.read 19#5) (ins (80 + 8) (by omega))
    (rw' b (80 + 8) 8 (by omega))
  -- and sp, x9, #~0x3f
  have f3 := and64_facts (b2 - 864#64)
  have e864 : (b2 - 864#64).toNat = b2.toNat - 864 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  refine stepA 0x1003b84#64 11140 (.logicalImm .W64 .AND .sp (.gpr 9#5) 0xffffffffffffffc0#64)
    (fun _ t => { t with sp := sp3 b2, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w9 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
    (hspf := fun b _ => by
      show (sp3 b2).toNat ≤ _
      have := hspo b; unfold sp3; omega)
  · rw [exec_andsp _ _ _ rfl]
    simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    rfl
  -- ldr x25, [x29, #112]
  refine stepLdr 0x1003b88#64 11144 .W64 .X64 25#5 (.Offset (.gpr 29#5) 0x70#64)
    (b2 + BitVec.ofNat 64 112) (fun _ => BitVec.ofNat 64 tl) rfl rfl (by decide) (by decide) rfl
    (fun b => ⟨g1 b _ (w9 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun _ => rfl) (fun b => ?_) (fun b => (w9 b).rwN (h112 b))
    (fun b => ?_) ?_
  · simp (config := { decide := true }) only [evalAddrMode, CpuState.readReg64, rd_write,
      ↓reduceIte]
    show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 112, none) = _
    rw [nfk]
  · simp only [ldVal, Mem.readSized]
    simp (disch := omega) only [r64w64]
    exact htl b
  refine hcont _ ⟨⟨(fun b => ⟨g1 b _ (w9 b), (hg b).2.1, (hg b).2.2⟩),
    fun b => imageLoaded_wrote (hil b) (w9 b) hA, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_, w9, ?_, ?_⟩,
    fun _ => rfl, ?_, ?_, ?_⟩
  · intro b i h1 h2 h3
    have n : ∀ j : BitVec 5, (j.toNat < 21 ∨ 28 < j.toNat) → i ≠ j := by
      rintro j hj rfl; omega
    simp only [rd_write, h3, n 29#5 (by decide), n 9#5 (by decide), ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b
    constructor <;> simp (disch := omega) only [r64w64, read64_write64_same]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b i hi
    have n : ∀ j : BitVec 5, 7 < j.toNat → i ≠ j := by
      rintro j hj rfl; omega
    simp only [rd_write, n 25#5 (by decide), n 29#5 (by decide), n 9#5 (by decide), ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]

end XQ791.GSeal
end

section
-- module Solutions.XClr.XQ791.GSealErr
/-!
# q791 generic seal: the static's first two error paths, from its entry to its return

`gseal_err_tag`: from `StaticPre` at the static's entry, when `max_out_tag_len < tag_len` or
`nonce_len ≠ 12` (the latter never happens for XChaCha20, whose wrapper passes 12), both runs run
the static's prologue (`gprologue`), take the same branch (`gbranches`), call `ERR_put_error` and
return through the static's epilogue (`gput_out`), reaching `StaticOut … false`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace XQ791.GSeal

open XQ789 XQ789.SealErr XQ789.SealErr2 XQ791.SealAsm1

section
variable {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s T : Bool → State} {b2 : BitVec 64} {fs : Nat} {K N R : BitVec 64} {nl : Nat}

/-- Bytes of the caller's frame between the static's frame and the method's entry `sp` are
writable at the static's entry. -/
theorem StaticPre.rwTop (G : StaticPre HInv EInv env p s T b2 fs K N R nl) (b : Bool)
    (o n : Nat) (h : o + n ≤ fs) : RwN (T b).mem (b2 + BitVec.ofNat 64 o) n := by
  have := G.h48; have := G.lo
  exact rwN_frame p.stackLo b2 fs o n h (by omega) (by omega)
    (fun a ha => (G.stk b (by rw [G.sp0 b]; exact ha)).1)

theorem StaticPre.rwLow (G : StaticPre HInv EInv env p s T b2 fs K N R nl) (b : Bool)
    {a : BitVec 64} (ha : stackBelow p.stackLo (b2 + BitVec.ofNat 64 96) a) :
    IsRw (T b).mem a := (G.stk b (G.below b ha)).1

theorem StaticPre.offImage (G : StaticPre HInv EInv env p s T b2 fs K N R nl)
    {a : BitVec 64} (ha : stackBelow p.stackLo (b2 + BitVec.ofNat 64 96) a) : ¬ InImage a :=
  (G.stk false (G.below false ha)).2.1

end

end XQ791.GSeal
end

section
-- module Solutions.XClr.XQ791.GSealAsm1Call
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

namespace XQ791.GSeal.Asm1

open XQ789 XQ789.SealErr XQ789.SealErr2 XQ791.SealAsm1 XQ791.GSeal

section
variable {p : ApiArgs} {s Te : Bool → State} {b2 : BitVec 64} {fs : Nat}

theorem GHyp.f3 (H : GHyp p s b2 fs) :
    (sp3 b2).toNat % 64 = 0 ∧ (sp3 b2).toNat ≤ b2.toNat - 864 ∧
      b2.toNat - 864 < (sp3 b2).toNat + 64 := sp3_facts (by have := H.lo; omega)

theorem GHyp.in96 (H : GHyp p s b2 fs) {a : BitVec 64} (h : InRange b2 96 a) : InRange b2 fs a := by
  have := H.fs1
  unfold InRange at *; omega

theorem GHyp.lowS (H : GHyp p s b2 fs) {a : BitVec 64} (h1 : p.stackLo.toNat ≤ a.toNat)
    (h2 : a.toNat < (sp3 b2).toNat + 688) :
    stackBelow p.stackLo (b2 + BitVec.ofNat 64 fs) a ∧ ¬ InRange b2 fs a := by
  have := H.f3
  have := H.lo
  have := H.h48
  unfold stackBelow InRange
  rw [toNat_add_of _ _ (by omega)]
  omega

theorem GHyp.gw (H : GHyp p s b2 fs) (b : Bool) {a : BitVec 64}
    (h : stackBelow p.stackLo (b2 + BitVec.ofNat 64 fs) a) : GW p (glueSealShape p) (s b) a :=
  Or.inl (by rw [H.sp b]; exact h)

theorem GHyp.frame (H : GHyp p s b2 fs) (o n : Nat) (h : o + n ≤ 688) (i : Nat) (hi : i < n) :
    stackBelow p.stackLo (b2 + BitVec.ofNat 64 fs) (sp3 b2 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∧
      ¬ InRange b2 fs (sp3 b2 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  have := H.f3
  have := H.lo
  have := H.h48
  apply H.lowS
  · rw [nfk, toNat_add_of _ _ (by omega)]; omega
  · rw [nfk, toNat_add_of _ _ (by omega)]; omega

theorem GHyp.toNat (H : GHyp p s b2 fs) (o : Nat) (h : o < 688) :
    (sp3 b2 + BitVec.ofNat 64 o).toNat = (sp3 b2).toNat + o := by
  have := H.f3
  have := H.lo
  have := H.h48
  exact toNat_add_of _ _ (by omega)

theorem GHyp.inA (H : GHyp p s b2 fs) (b : Bool) (o n : Nat) (h : o + n ≤ 688) :
    InSet (GGA p s b2 fs b) (sp3 b2 + BitVec.ofNat 64 o) n := fun i hi =>
  ⟨H.gw b (H.frame o n h i hi).1, (H.frame o n h i hi).2⟩

theorem GHyp.rwS (H : GHyp p s b2 fs) (b : Bool) (o n : Nat) (h : o + n ≤ 688) :
    RwN (s b).mem (sp3 b2 + BitVec.ofNat 64 o) n := fun i hi =>
  (H.stk b _ (H.frame o n h i hi).1).1

theorem GHyp.nin (H : GHyp p s b2 fs) {o i o' n : Nat} (hoi : o + i < 688) (ho' : o' < 688)
    (h : o + i < o' ∨ o' + n ≤ o + i) :
    ¬ InRange (sp3 b2 + BitVec.ofNat 64 o') n (sp3 b2 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [nfk, H.toNat _ hoi, H.toNat _ ho']
  omega

theorem GHyp.nsb (H : GHyp p s b2 fs) {o i : Nat} (hoi : o + i < 688) :
    ¬ stackBelow p.stackLo (sp3 b2) (sp3 b2 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  unfold stackBelow
  rw [nfk, H.toNat _ hoi]
  omega

theorem GHyp.inBufFr (H : GHyp p s b2 fs) {o n : Nat} (h : o + n ≤ 688) {a : BitVec 64}
    (ha : InBuf (sp3 b2 + BitVec.ofNat 64 o, n) a) :
    ∃ i, i < n ∧ a = sp3 b2 + BitVec.ofNat 64 o + BitVec.ofNat 64 i := by
  have := H.f3
  have := H.lo
  have := H.h48
  unfold InBuf InRange at ha
  rw [H.toNat o (by omega)] at ha
  refine ⟨a.toNat - ((sp3 b2).toNat + o), by dsimp only at ha; omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [nfk, H.toNat _ (by dsimp only at ha; omega)]
  dsimp only at ha
  omega

theorem GHyp.inR (H : GHyp p s b2 fs) {o' n o m : Nat} (h1 : o' ≤ o) (h2 : o + m ≤ o' + n)
    (h3 : o' + n ≤ 688) :
    InSet (InRange (sp3 b2 + BitVec.ofNat 64 o') n) (sp3 b2 + BitVec.ofNat 64 o) m := by
  intro i hi
  unfold InRange
  rw [nfk, H.toNat _ (by omega), H.toNat _ (by omega)]
  omega

/-- `sp3 < b2 + fs`; the stack below `sp3` lies below the method's entry `sp`. -/
theorem GHyp.sb (H : GHyp p s b2 fs) {a : BitVec 64} (ha : stackBelow p.stackLo (sp3 b2) a) :
    stackBelow p.stackLo (b2 + BitVec.ofNat 64 fs) a := by
  have := H.f3
  have := H.lo
  have := H.h48
  unfold stackBelow at ha ⊢
  rw [toNat_add_of _ _ (by omega)]
  omega

/-- A byte not below `b2 + fs` (a caller buffer) is outside `[b2, b2 + fs)`. -/
theorem GHyp.nR (H : GHyp p s b2 fs) {a : BitVec 64}
    (ha : ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 fs) a) : ¬ InRange b2 fs a := by
  intro hr
  have := H.lo
  have := H.h48
  apply ha
  unfold InRange at hr
  unfold stackBelow
  rw [toNat_add_of _ _ (by omega)]
  omega

variable {k : State → State} {Q : (Bool → State) → Prop}

theorem GGen.envOk {U : Bool → State} (H : GHyp p s b2 fs) (hG : GGen p s Te b2 fs U) (b : Bool) :
    EnvOk (U b) :=
  (hG.mem b).envOk (H.gwI b) (hG.tp b) (H.env b)

/-- A leaf call from a `GGen` state, in lockstep. -/
theorem greach_leaf {α : Type} {entry : BitVec 64} {sh : PlainArgs α → PlainShape}
    {pre : PlainArgs α → State → Prop} {secOut : PlainArgs α → State → Secrets}
    {post : PlainArgs α → State → State → Prop}
    (hc : PlainCall (kernelProgram k) entry sh pre secOut post) (a : PlainArgs α)
    (H : GHyp p s b2 fs) {U : Bool → State} (hG : GGen p s Te b2 fs U)
    (hpcU : ∀ b, (U b).pc = entry)
    (ret : BitVec 64) (hx30 : ∀ b, (U b).regs.read 30 = ret) (hret : ret ∈ returnSites entry)
    (hne : entry ≠ ret) (hlo : a.stackLo = p.stackLo)
    (hpre : ∀ b, PlainPre a.sec a.stackLo (sh a) (U b) ∧ pre a (U b))
    (hlow : LowEq a.sec (U false) (U true))
    (h31 : ¬ p.sec.regs 31 → ¬ (secOut a (U false)).regs 31)
    (hfp : ∀ b c, PlainOut (sh a) c → GW p (glueSealShape p) (s b) c ∧ ¬ InRange b2 fs c)
    (hcont : ∀ T : Bool → State, GGen p s Te b2 fs T → (∀ b, (T b).pc = ret) →
      (∀ b, PlainPost a.stackLo (sh a) (U b) (T b) ∧ post a (U b) (T b)) → Reach k s T Q) :
    Reach k s U Q := by
  have f3 := H.f3
  have hlo2 := H.lo
  have h48 := H.h48
  have hfs1 := H.fs1
  have hspU : ∀ b, (U b).sp.toNat < (s b).sp.toNat := fun b => by
    rw [hG.sp b, H.sp b, toNat_add_of _ _ (by omega)]; omega
  have hfp' : ∀ b c, (PlainOut (sh a) c ∨ stackBelow a.stackLo (U b).sp c) →
      GW p (glueSealShape p) (s b) c ∧ ¬ InRange b2 fs c := by
    intro b c h
    rcases h with h | h
    · exact hfp b c h
    · rw [hlo, hG.sp b] at h
      obtain ⟨h1, h2⟩ := h
      exact ⟨H.gw b (H.lowS h1 (by omega)).1, (H.lowS h1 (by omega)).2⟩
  refine reach_call hc a hpcU (fun b => (hG.good b).2.1) hG.il (fun b => ?_) (fun b => ?_) hlow
    hspU (fun b w s' h => h.1.1.1) (fun T w hcs hilT hlT hpT => ?_)
  · rintro (⟨-, h, -⟩ | ⟨c, h⟩ | ⟨c, h⟩)
    · rw [hpcU b, hx30 b] at h; exact hne h
    · rw [(hG.good b).2.1] at h; cases h
    · rw [(hG.good b).2.1] at h; cases h
  · refine ⟨hG.envOk H b, (hG.good b).2.2, ?_, by rw [hx30 b]; exact hret, hpre b⟩
    rw [hG.sp b]; omega
  have hlT' : LowEq (secOut a (U false)) (T false) (T true) := hlT
  obtain ⟨treg, _, _, _, _, _, _, _, _, _, tfpsr, _, texcl, _, _⟩ := hlT'
  have hpp := fun b => (hpT b).2.2.1
  refine hcont T ⟨fun b => ⟨code_of_loaded (hilT b), (hpp b).1.1, (hpT b).2.1.trans (hG.good b).2.2⟩,
    hilT, fun b => ((hpp b).1.2.2.1).trans (hG.sp b), fun b => ?_,
    fun b => (hpp b).2.2.2.1.trans (hG.os b), fun b => (hpp b).2.2.2.2.1.trans (hG.tp b),
    fun b i h1 h2 => ((hpp b).1.2.2.2.2 i h1 h2).trans (hG.v8 b i h1 h2), tfpsr, texcl,
    fun h => treg 31 (h31 h), fun b => ?_, fun b x h1 h2 => ?_,
    fun b => ((hpp b).1.2.2.2.1 29#5 (by decide) (by decide)).trans (hG.x29 b),
    fun b => ((hpp b).1.2.2.2.1 25#5 (by decide) (by decide)).trans (hG.x25 b)⟩
    (fun b => by rw [(hpp b).1.2.1, hx30 b]) (fun b => (hpT b).2.2)
  · refine ⟨fun x => ((hpp b).2.2.1 x trivial).1.trans ((hG.mem b).perm x),
      fun x => ((hpp b).2.2.1 x trivial).2.trans ((hG.mem b).vm x), fun x hx => ?_⟩
    exact ((hpp b).2.1 x (fun h => hx (hfp' b x h).1)).2.2.trans ((hG.mem b).rd x hx)
  · exact gslots_congr (hG.slot b) (by omega)
      (fun x hx => ((hpp b).2.1 x (fun h => (hfp' b x h).2 (H.in96 hx))).2.2)
  · exact ((hpp b).2.1 x (fun h => (hfp' b x h).2 h1)).2.2.trans (hG.top b x h1 h2)

/-- Region writes: `Wrote` into `GGA` keeps a `GGen` state. -/
theorem GGen.ofWrote {U X : Bool → State} (H : GHyp p s b2 fs) (hG : GGen p s Te b2 fs X)
    (w : ∀ b, Wrote (GGA p s b2 fs b) (X b).mem (U b).mem)
    (hst : ∀ b, (U b).status = (X b).status) (hdit : ∀ b, (U b).dit = (X b).dit)
    (hsp : ∀ b, (U b).sp = (X b).sp) (hos : ∀ b, (U b).os = (X b).os)
    (htp : ∀ b, (U b).tpidrEl0 = (X b).tpidrEl0)
    (hv8 : ∀ b (i : BitVec 5), 8 ≤ i.toNat → i.toNat ≤ 15 →
      ((U b).vregs.read i).extractLsb' 0 64 = ((X b).vregs.read i).extractLsb' 0 64)
    (hfpsr : ∀ b, (U b).fpsr = (X b).fpsr) (hexcl : ∀ b, (U b).exclFails = (X b).exclFails)
    (h31 : ∀ b, (U b).regs.read 31 = (X b).regs.read 31)
    (h29 : ∀ b, (U b).regs.read 29#5 = (X b).regs.read 29#5)
    (h25 : ∀ b, (U b).regs.read 25#5 = (X b).regs.read 25#5) : GGen p s Te b2 fs U := by
  have h48 := H.h48
  have hfs1 := H.fs1
  refine ⟨fun b => ⟨code_wrote (hG.good b).1 (w b) (fun x hx => H.gwI b x hx.1),
      (hst b).trans (hG.good b).2.1, (hdit b).trans (hG.good b).2.2⟩,
    fun b => imageLoaded_wrote (hG.il b) (w b) (fun x hx => H.gwI b x hx.1),
    fun b => (hsp b).trans (hG.sp b), fun b => (hG.mem b).trans (Wrote.mono (w b) fun a h => h.1),
    fun b => (hos b).trans (hG.os b), fun b => (htp b).trans (hG.tp b),
    fun b i h1 h2 => (hv8 b i h1 h2).trans (hG.v8 b i h1 h2),
    by rw [hfpsr, hfpsr]; exact hG.fpsr, by rw [hexcl, hexcl]; exact hG.excl,
    fun h => by rw [h31, h31]; exact hG.x31 h,
    fun b => gslots_congr (hG.slot b) (by omega) (fun a ha => (w b).rd a (fun h => h.2 (H.in96 ha))),
    fun b a h1 h2 => ((w b).rd a (fun h => h.2 h1)).trans (hG.top b a h1 h2),
    fun b => (h29 b).trans (hG.x29 b), fun b => (h25 b).trans (hG.x25 b)⟩

theorem GGen.regUpd {T : Bool → State}
    (h : GGen p s Te b2 fs T) (R : Bool → RegFile) (ps : Bool → PState) (f : Bool → BitVec 64)
    (h31 : ∀ b, (R b).read 31 = (T b).regs.read 31)
    (h29 : ∀ b, (R b).read 29#5 = (T b).regs.read 29#5)
    (h25 : ∀ b, (R b).read 25#5 = (T b).regs.read 25#5) :
    GGen p s Te b2 fs (fun b => { T b with regs := R b, pstate := ps b, pc := f b }) :=
  ⟨h.good, h.il, h.sp, h.mem, h.os, h.tp, h.v8, h.fpsr, h.excl,
    fun hh => by show (R false).read 31 = (R true).read 31; rw [h31, h31]; exact h.x31 hh,
    h.slot, h.top, fun b => (h29 b).trans (h.x29 b), fun b => (h25 b).trans (h.x25 b)⟩

theorem GGen.pcUpd {T : Bool → State}
    (h : GGen p s Te b2 fs T) (f : Bool → BitVec 64) :
    GGen p s Te b2 fs (fun b => { T b with pc := f b }) :=
  ⟨h.good, h.il, h.sp, h.mem, h.os, h.tp, h.v8, h.fpsr, h.excl, h.x31, h.slot, h.top, h.x29, h.x25⟩

end

end XQ791.GSeal.Asm1
end

section
-- module Solutions.XClr.XQ791.GSealAsm1Branch
/-!
# q791 generic seal, assembly-kernel path: from the checks to the key load (0x1003c7c)

Generic copy of `SealAsm1.branchK`, from the state `V` after the static's prologue
(`GSeal.gprologue`, `GMid0`): the argument registers are the static entry `Te`'s. Also
`ggen_key`: the state at the key load as a `GGen` state.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace XQ791.GSeal.Asm1

open XQ789 XQ789.SealErr XQ789.SealErr2 XQ791.SealAsm1 XQ791.GSeal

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
  refine stepLdp 0x1003bb8#64 11192 19#5 20#5 (.Offset (.gpr 29#5) 0x60#64)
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


/-- The state at the key load, as a `GGen` state. -/
theorem ggen_key {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s Te : Bool → State} {b2 : BitVec 64} {fs : Nat} {K N R : BitVec 64} {nl : Nat}
    (G : StaticPre HInv EInv env p s Te b2 fs K N R nl) (H : GHyp p s b2 fs) {V W : Bool → State}
    (hm : GMid0 Te p.stackLo b2 p.tagLen V) (hk : AtKey p b2 V W) : GGen p s Te b2 fs W := by
  have fr := hm.fr
  have h48 := H.h48
  have hfs1 := H.fs1
  have hl := G.low
  obtain ⟨lreg, -, -, -, -, -, -, -, -, -, lfpsr, -, lexcl, -, -⟩ := hl
  have wVW : ∀ b, Wrote (GGA p s b2 fs b) (V b).mem (W b).mem := fun b => by
    rw [hk.mem b]
    refine ((Wrote.refl _ _).then64 _ (H.inA b 96 8 (by omega))
      ((fr.mem b).rwN ((G.mem b).rwN (H.rwS b 96 8 (by omega))))).then64 _ ?_ ?_
    · rw [nf8]; exact H.inA b 104 8 (by omega)
    · rw [nf8]; exact (fr.mem b).rwN ((G.mem b).rwN (H.rwS b 104 8 (by omega)))
  have rk : ∀ b (i : BitVec 5), 19 ≤ i.toNat ∨ i.toNat ≤ 7 ∨ 24 ≤ i.toNat →
      i ≠ 19#5 → i ≠ 20#5 → i ≠ 22#5 → i ≠ 23#5 → (W b).regs.read i = (V b).regs.read i := by
    intro b i h h19 h20 h22 h23
    refine hk.regs b i ?_ ?_ ?_ ?_ h19 h20 h22 h23 <;> rintro rfl <;> simp at h
  refine ⟨fun b => ⟨code_wrote (code_of_loaded (fr.il b)) (wVW b) (fun x hx => H.gwI b x hx.1),
      (hk.st b).trans (fr.good b).2.1, (hk.dit b).trans (fr.good b).2.2⟩,
    fun b => imageLoaded_wrote (fr.il b) (wVW b) (fun x hx => H.gwI b x hx.1),
    fun b => (hk.sp b).trans (fr.sp b),
    fun b => ((Wrote.mono (G.mem b) fun a h => Or.inl h).trans
      (Wrote.mono (fr.mem b) fun a h => Or.inl (G.below b h))).trans
      (Wrote.mono (wVW b) fun a h => h.1),
    fun b => (hk.os b).trans ((fr.os b).trans (G.os b)),
    fun b => (hk.tp b).trans ((fr.tp b).trans (G.tp b)),
    fun b i h1 h2 => by rw [hk.vregs b, fr.vregs b]; exact G.v8 b i h1 h2,
    by rw [hk.fpsr, hk.fpsr, fr.fpsr, fr.fpsr]; exact lfpsr,
    by rw [hk.excl, hk.excl, fr.excl, fr.excl]; exact lexcl,
    fun h => ?_,
    fun b => gslots_congr (fr.slot b) (by omega) (fun a ha => (wVW b).rd a (fun h => h.2 (H.in96 ha))),
    fun b a h1 h2 => ?_, fun b => ?_, fun b => ?_⟩
  · show (W false).regs.read 31#5 = (W true).regs.read 31#5
    rw [rk false _ (by decide) (by decide) (by decide) (by decide) (by decide),
      rk true _ (by decide) (by decide) (by decide) (by decide) (by decide), fr.x31, fr.x31]
    exact lreg 31 (by
      rintro (h' | h')
      · exact h h'
      · exact absurd h'.2 (by decide))
  · have nb : ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 96) a := by
      unfold stackBelow; unfold InRange at h1 h2; rw [toNat_add_of _ _ (by omega)]; omega
    exact ((wVW b).rd a (fun h => h.2 h1)).trans ((fr.mem b).rd a nb)
  · rw [rk b _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact fr.x29 b
  · rw [rk b _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact fr.x25 b

end XQ791.GSeal.Asm1
end

section
-- module Solutions.XClr.XQ791.GSealAsm1Kern
/-!
# q791 generic seal, assembly-kernel path: the kernel call (0x10040e4 → 0x10041d4)

Generic copy of `SealAsm1.kcall`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace XQ791.GSeal.Asm1

open XQ789 XQ789.SealErr XQ789.SealErr2 XQ791.SealAsm1 XQ791.GSeal

attribute [local irreducible] Mem.write64 Mem.read64 Mem.write128 Mem.read128 in
set_option maxHeartbeats 4000000 in
theorem gkcall {k : State → State} (hk : KernelOk k) (p : ApiArgs) (s Te : Bool → State)
    (b2 : BitVec 64) (fs : Nat) (Q : (Bool → State) → Prop) (Y : Bool → State) (H : GHyp p s b2 fs)
    (hG : GGen p s Te b2 fs Y) (hpc : ∀ b, (Y b).pc = 0x10040e4#64) (hloc : ∀ b, Loc p b2 (Y b).mem)
    (hz1 : ∀ b, Zero (Y b).mem (sp3 b2 + BitVec.ofNat 64 656) 4)
    (hz2 : ∀ b, Zero (Y b).mem (sp3 b2 + BitVec.ofNat 64 672) 16)
    (out inp ad : BitVec 64) (n adLen : Nat)
    (hx0 : ∀ b, (Y b).regs.read 0#5 = out) (hx1 : ∀ b, (Y b).regs.read 1#5 = inp)
    (hx2 : ∀ b, (Y b).regs.read 2#5 = BitVec.ofNat 64 n) (hx3 : ∀ b, (Y b).regs.read 3#5 = ad)
    (hx4 : ∀ b, (Y b).regs.read 4#5 = BitVec.ofNat 64 adLen)
    (hb : ∀ x ∈ [(inp, n), (ad, adLen), (out, n)], x.1.toNat + x.2 ≤ 2 ^ 48)
    (hns : ∀ x ∈ [(inp, n), (ad, adLen), (out, n)], ∀ a, InBuf x a →
      ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 fs) a)
    (hrd : ∀ b, ∀ x ∈ [(inp, n), (ad, adLen)], ∀ a, InBuf x a → IsReadable (s b).mem a)
    (hrw : ∀ b a, InBuf (out, n) a → IsRw (s b).mem a)
    (hgw : ∀ b a, InBuf (out, n) a → GW p (glueSealShape p) (s b) a)
    (hsd : SameOrDisjoint (out, n) (inp, n))
    (hn : n < 2 ^ 38 - 64) (hl : adLen < 2 ^ 63)
    (hcont : ∀ T, GAtB p s Te b2 fs T → Reach k s T Q) :
    Reach k s Y Q := by
  have hra := H.ra
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005660#64 → ∀ b, pc ≠ (s b).regs.read 30 :=
    fun pc h b => by rw [hra b]; exact h
  have f3 := H.f3
  have hlo := H.lo
  have h48 := H.h48
  have e624 : (0x270#12).zeroExtend 64 = BitVec.ofNat 64 624 := rfl
  have hsb : ∀ a, stackBelow p.stackLo (sp3 b2) a →
      stackBelow p.stackLo (b2 + BitVec.ofNat 64 fs) a := fun a ha => H.sb ha
  -- add x5, sp, #0x270
  refine stepA 0x10040e4#64 12516 (.addSubImm .W64 .ADD (.gpr 5#5) .sp 0x270#12 false)
    (fun _ t => { t with
      regs := t.regs.write 5#5 (t.sp + (0x270#12).zeroExtend 64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good hpc (hne _ (by decide)) (fun b => exec_addfromsp _ _ _ rfl) ?_
  -- bl chacha20_poly1305_seal
  refine stepA 0x10040e8#64 12520 (.bl 0x2958#64)
    (fun _ t => { t with regs := t.regs.write 30#5 (t.pc + 4#64), pc := t.pc + 0x2958#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good (fun b => by show (Y b).pc + 4#64 = _; rw [hpc b]; rfl) (hne _ (by decide))
    (fun b => exec_bl _ _) ?_
  refine reach_norm (fun b => { Y b with
    regs := ((Y b).regs.write 5#5 ((Y b).sp + (0x270#12).zeroExtend 64)).write 30#5
      ((Y b).pc + 4#64 + 4#64),
    pc := (Y b).pc + 4#64 + 0x2958#64 }) (fun b => rfl) ?_
  have hGU : GGen p s Te b2 fs (fun b => { Y b with
      regs := ((Y b).regs.write 5#5 ((Y b).sp + (0x270#12).zeroExtend 64)).write 30#5
        ((Y b).pc + 4#64 + 4#64),
      pc := (Y b).pc + 4#64 + 0x2958#64 }) := by
    refine GGen.ofWrote H hG (fun b => Wrote.refl _ _) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun b => ?_) (fun b => ?_) (fun b => ?_)
    all_goals dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  have hreg : ∀ b, ∀ i : BitVec 5, i ≠ 5#5 → i ≠ 30#5 →
      (((Y b).regs.write 5#5 ((Y b).sp + (0x270#12).zeroExtend 64)).write 30#5
        ((Y b).pc + 4#64 + 4#64)).read i = (Y b).regs.read i := by
    intro b i h5 h30
    rw [rd_ne _ _ _ _ h30, rd_ne _ _ _ _ h5]
  have hr5 : ∀ b, (((Y b).regs.write 5#5 ((Y b).sp + (0x270#12).zeroExtend 64)).write 30#5
        ((Y b).pc + 4#64 + 4#64)).read 5#5 = sp3 b2 + BitVec.ofNat 64 624 := by
    intro b
    rw [rd_ne _ _ _ _ (by decide), rd_same, hG.sp b, e624]
  have hr30 : ∀ b, (((Y b).regs.write 5#5 ((Y b).sp + (0x270#12).zeroExtend 64)).write 30#5
        ((Y b).pc + 4#64 + 4#64)).read 30#5 = 0x10040ec#64 := by
    intro b
    rw [rd_same, hpc b]; rfl
  have hfr : ∀ a, InBuf (sp3 b2 + BitVec.ofNat 64 624, 64) a →
      ∃ i, i < 64 ∧ a = sp3 b2 + BitVec.ofNat 64 624 + BitVec.ofNat 64 i :=
    fun a ha => H.inBufFr (by omega) ha
  have e48 : sp3 b2 + BitVec.ofNat 64 624 + 48#64 = sp3 b2 + BitVec.ofNat 64 672 := by
    rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, nfk]
  have hinB : ∀ x ∈ [(inp, n), (ad, adLen), (out, n)], ∀ a, InBuf x a →
      ∀ i, i < 64 → a ≠ sp3 b2 + BitVec.ofNat 64 624 + BitVec.ofNat 64 i := by
    intro x hx a ha i hi e
    subst e
    exact hns x hx _ ha (H.frame 624 64 (by omega) i hi).1
  refine greach_leaf (ChachaPolyCt.kernelSealOk k hk)
    ⟨callSec p pk (InBuf (sp3 b2 + BitVec.ofNat 64 624 + 48#64, 16)), p.stackLo,
      ⟨out, inp, n, ad, adLen, sp3 b2 + BitVec.ofNat 64 624, 0#64, 0⟩⟩
    H hGU (fun b => by show (Y b).pc + 4#64 + 0x2958#64 = _; rw [hpc b]; rfl) 0x10040ec#64
    (fun b => hr30 b) (by decide) (by decide) rfl (fun b => ?_) ?_ (fun h h' => ?_) ?_
    (fun T hGT hpcT hpost => ?_)
  · refine ⟨⟨⟨fun i hi _ => ?_, fun j hj => absurd hj (by simp [kShape]; omega)⟩,
      by simp [kShape], by simp [kShape], by simp [kShape], fun i hi h => ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_⟩, ⟨hsd, ?_, ?_, by show n + 0 < 2 ^ 38 - 64; omega, hl⟩, ?_, ?_, fun a ha h => h ha⟩
    · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by simp [kShape] at hi; omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl
      · show (((Y b).regs.write 5#5 _).write 30#5 _).read 0#5 = out
        rw [hreg b _ (by decide) (by decide)]; exact hx0 b
      · show (((Y b).regs.write 5#5 _).write 30#5 _).read 1#5 = inp
        rw [hreg b _ (by decide) (by decide)]; exact hx1 b
      · show (((Y b).regs.write 5#5 _).write 30#5 _).read 2#5 = len64 n
        rw [hreg b _ (by decide) (by decide)]; exact hx2 b
      · show (((Y b).regs.write 5#5 _).write 30#5 _).read 3#5 = ad
        rw [hreg b _ (by decide) (by decide)]; exact hx3 b
      · show (((Y b).regs.write 5#5 _).write 30#5 _).read 4#5 = len64 adLen
        rw [hreg b _ (by decide) (by decide)]; exact hx4 b
      · exact hr5 b
    · simp only [kShape] at hi
      rcases h with ⟨rfl, -⟩ | ⟨-, h⟩
      · simp at hi
      · exact h (Or.inl (by omega))
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exact absurd h (by decide)
      · exact h (Or.inr rfl)
    · simp only [kShape, if_pos, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false, List.singleton_append]
      rintro x (rfl | rfl | rfl | rfl | rfl)
      · have := hb (inp, n) (by simp); exact ⟨by dsimp only at this ⊢; omega, by dsimp only at this ⊢; omega⟩
      · have := hb (ad, adLen) (by simp); exact ⟨by dsimp only at this ⊢; omega, by dsimp only at this ⊢; omega⟩
      · exact ⟨by decide, by decide⟩
      · have := hb (out, n) (by simp); exact ⟨by dsimp only at this ⊢; omega, by dsimp only at this ⊢; omega⟩
      · refine ⟨by show (64 : Nat) < 2 ^ 64; omega, ?_⟩
        show (sp3 b2 + BitVec.ofNat 64 624).toNat + 64 ≤ 2 ^ 64
        rw [H.toNat _ (by omega)]; omega
    · simp only [kShape, if_pos, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl) a ha
      · exact isReadable_congr ⟨(hGU.mem b).perm a, (hGU.mem b).vm a⟩ (hrd b _ (by simp) a ha)
      · exact isReadable_congr ⟨(hGU.mem b).perm a, (hGU.mem b).vm a⟩ (hrd b _ (by simp) a ha)
      · exact absurd ha.2 (by simp)
    · simp only [kShape, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl) a ha
      · exact (hGU.mem b).isRw (hrw b a ha)
      · obtain ⟨i, hi, rfl⟩ := hfr a ha
        exact (hGU.mem b).isRw (H.stk b _ (H.frame 624 64 (by omega) i hi).1).1
    · simp only [kShape, if_pos, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false, List.singleton_append]
      rintro x (rfl | rfl | rfl | rfl | rfl) a ha h'
      · exact hns _ (by simp) a ha (hsb a ⟨h'.1, lt_of_lt_of_eq h'.2 (congrArg BitVec.toNat (hG.sp b))⟩)
      · exact hns _ (by simp) a ha (hsb a ⟨h'.1, lt_of_lt_of_eq h'.2 (congrArg BitVec.toNat (hG.sp b))⟩)
      · exact absurd ha.2 (by simp)
      · exact hns _ (by simp) a ha (hsb a ⟨h'.1, lt_of_lt_of_eq h'.2 (congrArg BitVec.toNat (hG.sp b))⟩)
      · obtain ⟨i, hi, rfl⟩ := hfr a ha
        exact H.nsb (by omega) ⟨h'.1, lt_of_lt_of_eq h'.2 (congrArg BitVec.toNat (hG.sp b))⟩
    · simp only [kShape, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl) a ha hf
      · exact H.gwI b a (hgw b a ha) (frozen_image hf)
      · obtain ⟨i, hi, rfl⟩ := hfr a ha
        exact (H.stk b _ (H.frame 624 64 (by omega) i hi).1).2 (frozen_image hf)
    · refine ⟨by show p.stackLo.toNat + 1024 ≤ (Y b).sp.toNat; rw [hG.sp b]; omega,
        by show (Y b).sp.toNat ≤ _; rw [hG.sp b]; omega, fun a ha => ?_⟩
      have ha' : stackBelow p.stackLo (sp3 b2) a := by rw [← hG.sp b]; exact ha
      have hS := H.stk b a (hsb a ha')
      exact ⟨(hG.mem b).isRw hS.1, hS.2⟩
    · simp only [kShape, if_pos, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false, List.singleton_append]
      rintro x (rfl | rfl | rfl | rfl) a ha ha'
      · obtain ⟨i, hi, rfl⟩ := hfr a ha; exact hinB _ (by simp) _ ha' i hi rfl
      · obtain ⟨i, hi, rfl⟩ := hfr a ha; exact hinB _ (by simp) _ ha' i hi rfl
      · exact absurd ha'.2 (by simp)
      · obtain ⟨i, hi, rfl⟩ := hfr a ha; exact hinB _ (by simp) _ ha' i hi rfl
    · show readLe (Y b).mem (sp3 b2 + BitVec.ofNat 64 624 + BitVec.ofNat 64 32) 4 = 0
      rw [nfk]; exact readLe_zero 4 _ _ (hz1 b)
    · show readLe (Y b).mem (sp3 b2 + BitVec.ofNat 64 624 + 48#64) 8 = 0
      rw [e48]; exact readLe_zero 8 _ _ (fun i hi => hz2 b i (by omega))
    · show readLe (Y b).mem (sp3 b2 + BitVec.ofNat 64 624 + BitVec.ofNat 64 56) 8 = 0
      rw [nfk]
      have := zero_sub (hz2 b) 8 8 (by omega)
      rw [nfk] at this
      exact readLe_zero 8 _ _ this
  · refine lowEq_callSec pk _ H.low (fun b a => ((hGU.mem b).perm a))
      (fun b a => ((hGU.mem b).vm a)) hGU.os hGU.tp hGU.fpsr hGU.excl hGU.x31
      ((hGU.sp false).trans (hGU.sp true).symm) (by show (Y false).pc + _ + _ = (Y true).pc + _ + _; rw [hpc, hpc])
      (by rw [(hGU.good false).2.2, (hGU.good true).2.2])
      (by rw [(hGU.good false).2.1, (hGU.good true).2.1]) (fun i hi => ?_) (fun a ha => ?_)
    · rcases hi with hi | rfl
      · have : i = 0#5 ∨ i = 1#5 ∨ i = 2#5 ∨ i = 3#5 ∨ i = 4#5 ∨ i = 5#5 := by bv_omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl
        · show (((Y false).regs.write 5#5 _).write 30#5 _).read 0#5 = (((Y true).regs.write 5#5 _).write 30#5 _).read 0#5
          rw [hreg false _ (by decide) (by decide), hreg true _ (by decide) (by decide), hx0, hx0]
        · show (((Y false).regs.write 5#5 _).write 30#5 _).read 1#5 = (((Y true).regs.write 5#5 _).write 30#5 _).read 1#5
          rw [hreg false _ (by decide) (by decide), hreg true _ (by decide) (by decide), hx1, hx1]
        · show (((Y false).regs.write 5#5 _).write 30#5 _).read 2#5 = (((Y true).regs.write 5#5 _).write 30#5 _).read 2#5
          rw [hreg false _ (by decide) (by decide), hreg true _ (by decide) (by decide), hx2, hx2]
        · show (((Y false).regs.write 5#5 _).write 30#5 _).read 3#5 = (((Y true).regs.write 5#5 _).write 30#5 _).read 3#5
          rw [hreg false _ (by decide) (by decide), hreg true _ (by decide) (by decide), hx3, hx3]
        · show (((Y false).regs.write 5#5 _).write 30#5 _).read 4#5 = (((Y true).regs.write 5#5 _).write 30#5 _).read 4#5
          rw [hreg false _ (by decide) (by decide), hreg true _ (by decide) (by decide), hx4, hx4]
        · exact (hr5 false).trans (hr5 true).symm
      · exact (hr30 false).trans (hr30 true).symm
    · rw [e48] at ha
      obtain ⟨i, hi, rfl⟩ := H.inBufFr (by omega) ha
      exact (hz2 false i hi).trans (hz2 true i hi).symm
  · exact h (by simpa [plainSecOut, Secrets.afterCall, callSec] using h')
  · rintro b c ⟨x, hx, hc⟩
    simp only [kShape, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · refine ⟨hgw b c hc, fun hr => hns _ (by simp) c hc ?_⟩
      unfold InRange at hr; unfold stackBelow; rw [toNat_add_of _ _ (by omega)]; omega
    · obtain ⟨i, hi, rfl⟩ := hfr c hc
      exact H.inA b 624 64 (by omega) i hi
  · -- b 0x10041d4
    refine stepA 0x10040ec#64 12524 (.b 0xe8#64)
      (fun _ t => { t with pc := t.pc + 0xe8#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      hGT.good hpcT (hne _ (by decide)) (fun b => exec_b _ _) ?_
    refine hcont _ ⟨hGT.pcUpd _, fun b => by show (T b).pc + 0xe8#64 = _; rw [hpcT b]; rfl,
      fun b => Loc.congr (hloc b) (fun i hi => ((hpost b).1.2.1 _ ?_).2.2)⟩
    rintro (⟨x, hx, hc⟩ | hs)
    · simp only [kShape, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hns _ (by simp) _ hc (H.frame 96 16 (by omega) i hi).1
      · exact H.nin (o := 96) (i := i) (o' := 624) (n := 64) (by omega) (by omega) (by omega) hc
    · exact H.nsb (by omega) ⟨hs.1, lt_of_lt_of_eq hs.2 (congrArg BitVec.toNat (hG.sp b))⟩

end XQ791.GSeal.Asm1
end

section
-- module Solutions.XClr.XQ791.GSealAsm1Mid
/-!
# q791 generic seal, assembly-kernel path: from the nonce copy to the kernel call
(0x1003ca4 → 0x10040e4)

Generic copy of `SealAsm1Mid` (`adSeg`, `midSeg`).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace XQ791.GSeal.Asm1

open XQ789 XQ789.SealErr XQ789.SealErr2 XQ791.SealAsm1 XQ791.GSeal

/-- An argument array of the method in the runs' memory: readable, out of the write set, with its
doublewords. -/
theorem garr_read {p : ApiArgs} {s Te Z : Bool → State} {b2 : BitVec 64} {fs : Nat}
    (hG : GGen p s Te b2 fs Z)
    (b : Bool) (at_ : BitVec 64) (len o : Nat) (ho : o + 8 ≤ len)
    (h : ∀ i, i < len → IsReadable (s b).mem (at_ + BitVec.ofNat 64 i) ∧
      ¬ GW p (glueSealShape p) (s b) (at_ + BitVec.ofNat 64 i)) :
    (Z b).mem.canRead (at_ + BitVec.ofNat 64 o) 8 = true ∧
      (Z b).mem.read64 (at_ + BitVec.ofNat 64 o) = (s b).mem.read64 (at_ + BitVec.ofNat 64 o) := by
  refine ⟨canRead_r fun i hi => ?_, read64_congr (P := fun x => ¬ GW p (glueSealShape p) (s b) x)
    (fun x hx => (hG.mem b).rd x hx) _ (fun i hi => ?_)⟩
  · rw [nfk]; exact isReadable_congr ⟨(hG.mem b).perm _, (hG.mem b).vm _⟩ (h _ (by omega)).1
  · rw [nfk]; exact (h _ (by omega)).2

attribute [local irreducible] Mem.write64 Mem.read64 Mem.write128 Mem.read128 in
set_option maxHeartbeats 4000000 in
theorem gadSeg {k : State → State} (hk : KernelOk k) (p : ApiArgs) (s Te : Bool → State)
    (b2 : BitVec 64) (fs : Nat) (Q : (Bool → State) → Prop) (Z : Bool → State) (H : GHyp p s b2 fs)
    (hG : GGen p s Te b2 fs Z)
    (hpc : ∀ b, (Z b).pc = if p.adv = [] then 0x10040dc#64 else 0x1003dec#64)
    (hloc : ∀ b, Loc p b2 (Z b).mem)
    (hz1 : ∀ b, Zero (Z b).mem (sp3 b2 + BitVec.ofNat 64 656) 4)
    (hz2 : ∀ b, Zero (Z b).mem (sp3 b2 + BitVec.ofNat 64 672) 16)
    (out inp : BitVec 64) (n : Nat)
    (hx0 : ∀ b, (Z b).regs.read 0#5 = out) (hx1 : ∀ b, (Z b).regs.read 1#5 = inp)
    (hx2 : ∀ b, (Z b).regs.read 2#5 = BitVec.ofNat 64 n)
    (hx19 : ∀ b, (Z b).regs.read 19#5 = p.advAt)
    (hio : GCBuf p b2 fs (inp, n) ∧ GCBuf p b2 fs (out, n) ∧ (∀ b a, InBuf (inp, n) a → IsReadable (s b).mem a) ∧
      (∀ b a, InBuf (out, n) a → IsRw (s b).mem a) ∧
      (∀ b a, InBuf (out, n) a → GW p (glueSealShape p) (s b) a) ∧
      SameOrDisjoint (out, n) (inp, n) ∧ n < 2 ^ 38 - 64)
    (hadv : p.adv.length ≤ 1)
    (hadR : ∀ b i, i < 16 * p.adv.length → IsReadable (s b).mem (p.advAt + BitVec.ofNat 64 i) ∧
      ¬ GW p (glueSealShape p) (s b) (p.advAt + BitVec.ofNat 64 i))
    (hadV : ∀ b a, p.adv = [a] → (s b).mem.read64 (p.advAt + BitVec.ofNat 64 0) = a.1 ∧
      (s b).mem.read64 (p.advAt + BitVec.ofNat 64 8) = BitVec.ofNat 64 a.2)
    (hab : ∀ a, p.adv = [a] → GAdOk p s b2 fs a)
    (hcont : ∀ T, GAtB p s Te b2 fs T → Reach k s T Q) :
    Reach k s Z Q := by
  have hra := H.ra
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005660#64 → ∀ b, pc ≠ (s b).regs.read 30 :=
    fun pc h b => by rw [hra b]; exact h
  obtain ⟨hci, hco, hird, horw, hogw, hsd, hn⟩ := hio
  rcases h : p.adv with _ | ⟨a, l⟩
  · simp only [h, if_true] at hpc
    -- mov x3, xzr; mov x4, xzr
    refine stepA 0x10040dc#64 12508 (.logicalShift .W64 .ORR (.gpr 3#5) .xzr .xzr .LSL 0)
      (fun _ t => { t with regs := t.regs.write 3#5 0#64, pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      hG.good hpc (hne _ (by decide)) (fun b => exec_movx0 _ _ rfl) ?_
    refine stepA 0x10040e0#64 12512 (.logicalShift .W64 .ORR (.gpr 4#5) .xzr .xzr .LSL 0)
      (fun _ t => { t with regs := t.regs.write 4#5 0#64, pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      hG.good (fun b => by show (Z b).pc + 4#64 = _; rw [hpc b]; rfl) (hne _ (by decide))
      (fun b => exec_movx0 _ _ rfl) ?_
    refine reach_norm (fun b => { Z b with
      regs := ((Z b).regs.write 3#5 0#64).write 4#5 0#64,
      pstate := (Z b).pstate, pc := (Z b).pc + 4#64 + 4#64 }) (fun b => rfl) ?_
    refine gkcall hk p s Te b2 fs Q _ H (hG.regUpd _ _ _ (fun b => ?_) (fun b => ?_) (fun b => ?_))
      (fun b => by show (Z b).pc + 4#64 + 4#64 = _; rw [hpc b]; rfl) hloc hz1 hz2 out inp 0#64 n 0
      (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_) ?_ ?_ ?_ horw hogw hsd hn
      (by decide) hcont
    any_goals (simp (config := { decide := true }) only [rd_write, ↓reduceIte])
    · exact hx0 b
    · exact hx1 b
    · exact hx2 b
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl)
      · exact hci.1
      · show (0#64 : BitVec 64).toNat + 0 ≤ 2 ^ 48; decide
      · exact hco.1
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl) c hc
      · exact hci.2 c hc
      · exact absurd hc.2 (by simp)
      · exact hco.2 c hc
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro b x (rfl | rfl) c hc
      · exact hird b c hc
      · exact absurd hc.2 (by simp)
  · have hl : l = [] := by
      rcases l with _ | ⟨_, _⟩
      · rfl
      · rw [h] at hadv; simp at hadv
    subst hl
    have hpc' : ∀ b, (Z b).pc = 0x1003dec#64 := fun b => by rw [hpc b, h]; simp
    have hao := hab a h
    have hlen : p.adv.length = 1 := by rw [h]; rfl
    have hr := fun b o (ho : o + 8 ≤ 16) => garr_read hG b p.advAt 16 o ho
      (fun i hi => hadR b i (by omega))
    -- ldp x3, x4, [x19]
    refine stepLdpR 0x1003dec#64 11756 3#5 4#5 (.Offset (.gpr 19#5) 0#64) p.advAt
      (fun _ => a.1) (fun _ => BitVec.ofNat 64 a.2)
      rfl rfl (by decide) (by decide) rfl rfl hG.good hpc' (hne _ (by decide)) (fun _ => rfl)
      (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_) ?_
    · simp (config := { decide := true }) only [evalAddrMode, CpuState.readReg64, ↓reduceIte]
      rw [hx19 b, BitVec.add_zero]
    · have := (hr b 0 (by omega)).1; rwa [BitVec.add_zero] at this
    · have := (hr b 8 (by omega)).1; rwa [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl]
    · have := (hr b 0 (by omega)).2
      rw [BitVec.add_zero] at this
      rw [this, ← BitVec.add_zero p.advAt, show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl]
      exact (hadV b a h).1
    · have := (hr b 8 (by omega)).2
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, this]
      exact (hadV b a h).2
    -- b 0x10040e4
    refine stepA 0x1003df0#64 11760 (.b 0x2f4#64)
      (fun _ t => { t with pc := t.pc + 0x2f4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      hG.good (fun _ => rfl) (hne _ (by decide)) (fun b => exec_b _ _) ?_
    refine reach_norm (fun b => { Z b with
      regs := ((Z b).regs.write 3#5 a.1).write 4#5 (BitVec.ofNat 64 a.2),
      pstate := (Z b).pstate, pc := 0x1003dec#64 + 4#64 + 0x2f4#64 }) (fun b => rfl) ?_
    refine gkcall hk p s Te b2 fs Q _ H (hG.regUpd _ _ _ (fun b => ?_) (fun b => ?_) (fun b => ?_))
      (fun b => rfl) hloc hz1 hz2 out inp a.1 n a.2
      (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_) ?_ ?_ ?_ horw hogw hsd hn
      hao.n hcont
    any_goals (simp (config := { decide := true }) only [rd_write, ↓reduceIte])
    · exact hx0 b
    · exact hx1 b
    · exact hx2 b
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl)
      · exact hci.1
      · exact hao.c.1
      · exact hco.1
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl) c hc
      · exact hci.2 c hc
      · exact hao.c.2 c hc
      · exact hco.2 c hc
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro b x (rfl | rfl) c hc
      · exact hird b c hc
      · exact hao.rd b c hc

attribute [local irreducible] Mem.write64 Mem.read64 Mem.write128 Mem.read128 in
set_option maxHeartbeats 4000000 in
theorem gmidSeg {k : State → State} (hk : KernelOk k) (p : ApiArgs) (s Te : Bool → State)
    (b2 : BitVec 64) (fs : Nat) (Q : (Bool → State) → Prop) (T : Bool → State) (H : GHyp p s b2 fs)
    (hA : GAtA p s Te b2 fs T) (hiov : p.iov.length ≤ 1) (hadv : p.adv.length ≤ 1)
    (hivR : ∀ b i, i < 24 * p.iov.length → IsReadable (s b).mem (p.iovAt + BitVec.ofNat 64 i) ∧
      ¬ GW p (glueSealShape p) (s b) (p.iovAt + BitVec.ofNat 64 i))
    (hivV : ∀ b v, p.iov = [v] → (s b).mem.read64 (p.iovAt + BitVec.ofNat 64 0) = v.1 ∧
      (s b).mem.read64 (p.iovAt + BitVec.ofNat 64 8) = v.2.1 ∧
      (s b).mem.read64 (p.iovAt + BitVec.ofNat 64 16) = BitVec.ofNat 64 v.2.2)
    (hio : ∀ v, p.iov = [v] → GIovOk p s b2 fs v)
    (hadR : ∀ b i, i < 16 * p.adv.length → IsReadable (s b).mem (p.advAt + BitVec.ofNat 64 i) ∧
      ¬ GW p (glueSealShape p) (s b) (p.advAt + BitVec.ofNat 64 i))
    (hadV : ∀ b a, p.adv = [a] → (s b).mem.read64 (p.advAt + BitVec.ofNat 64 0) = a.1 ∧
      (s b).mem.read64 (p.advAt + BitVec.ofNat 64 8) = BitVec.ofNat 64 a.2)
    (hab : ∀ a, p.adv = [a] → GAdOk p s b2 fs a)
    (hcont : ∀ T', GAtB p s Te b2 fs T' → Reach k s T' Q) :
    Reach k s T Q := by
  have hra := H.ra
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005660#64 → ∀ b, pc ≠ (s b).regs.read 30 :=
    fun pc h b => by rw [hra b]; exact h
  have f3 := H.f3
  have hlo := H.lo
  have h48 := H.h48
  have hG := hA.gen
  have spal : ∀ b, (T b).spAligned = true := fun b => by
    show ((T b).sp &&& 0xf#64 == 0#64) = true
    rw [hG.sp b]; exact aligned_of _ (by omega)
  have rwT : ∀ b (o n : Nat), o + n ≤ 688 → RwN (T b).mem (sp3 b2 + BitVec.ofNat 64 o) n :=
    fun b o n h => (hG.mem b).rwN (H.rwS b o n h)
  -- mov x24, x23
  refine stepA 0x1003ca4#64 11428 (.logicalShift .W64 .ORR (.gpr 24#5) .xzr (.gpr 23#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 24#5 (t.regs.read 23#5), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good hA.pc (hne _ (by decide)) (fun b => exec_movr _ _ _ rfl rfl) ?_
  -- cmp x23, #2
  refine stepA 0x1003ca8#64 11432 (.addSubImm .W64 .SUBS .xzr (.gpr 23#5) 0x002#12 false)
    (fun _ t => { t with
      pstate := (AddWithCarry64 (t.regs.read 23#5) (~~~((0x002#12).zeroExtend 64)) true).snd,
      pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good (fun b => by show (T b).pc + 4#64 = _; rw [hA.pc b]; rfl) (hne _ (by decide))
    (fun b => exec_cmpi _ _ _ rfl) ?_
  -- b.cc 0x1003dd4
  refine stepA 0x1003cac#64 11436 (.bCond .CC 0x128#64)
    (fun _ t => { t with pc := t.pc + 0x128#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good (fun b => by show (T b).pc + 4#64 + 4#64 = _; rw [hA.pc b]; rfl) (hne _ (by decide))
    (fun b => exec_bcond_t _ _ _ ?_) ?_
  · show ConditionHolds .CC (AddWithCarry64 ((T b).regs.read 23#5)
      (~~~((0x002#12).zeroExtend 64)) true).snd = true
    rw [hA.x23 b, show (0x002#12).zeroExtend 64 = BitVec.ofNat 64 2 from rfl,
      cond_cc _ _ (by omega) (by decide), decide_eq_true (by omega)]
  -- str xzr, [sp, #0x2a8]; str xzr, [sp, #0x2a0]
  refine stepStr 0x1003dd4#64 11732 .X64 .xzr (.Offset .sp 0x2a8#64)
    (sp3 b2 + BitVec.ofNat 64 680) (fun _ => 0#64)
    rfl rfl (by decide) (by decide) hG.good (fun b => by
      show (T b).pc + 4#64 + 4#64 + 0x128#64 = _; rw [hA.pc b]; rfl) (hne _ (by decide))
    (fun b => by unfold checkAddrSPAligned checkRegSPAligned; exact spal b) (fun b => ?_)
    (fun b => rwT b 680 8 (by omega)) (fun _ => rfl) ?_
  · show ((T b).sp + 0x2a8#64, none) = _
    rw [hG.sp b]
  have w1 : ∀ b, Wrote (GGA p s b2 fs b) (T b).mem
      ((T b).mem.writeSized .X64 (sp3 b2 + BitVec.ofNat 64 680) 0#64) := fun b =>
    (Wrote.refl _ _).then64 _ (H.inA b 680 8 (by omega)) (rwT b 680 8 (by omega))
  refine stepStr 0x1003dd8#64 11736 .X64 .xzr (.Offset .sp 0x2a0#64)
    (sp3 b2 + BitVec.ofNat 64 672) (fun _ => 0#64)
    rfl rfl (by decide) (by decide)
    (fun b => ⟨code_wrote (hG.good b).1 (w1 b) (fun x hx => H.gwI b x hx.1), (hG.good b).2.1,
      (hG.good b).2.2⟩) (fun _ => rfl) (hne _ (by decide))
    (fun b => by unfold checkAddrSPAligned checkRegSPAligned; exact spal b) (fun b => ?_)
    (fun b => (w1 b).rwN (rwT b 672 8 (by omega))) (fun _ => rfl) ?_
  · show ((T b).sp + 0x2a0#64, none) = _
    rw [hG.sp b]
  refine reach_norm (fun b => { T b with
    regs := (T b).regs.write 24#5 ((T b).regs.read 23#5),
    pstate := (AddWithCarry64 ((T b).regs.read 23#5) (~~~((0x002#12).zeroExtend 64)) true).snd,
    mem := ((T b).mem.writeSized .X64 (sp3 b2 + BitVec.ofNat 64 680) 0#64).writeSized .X64
      (sp3 b2 + BitVec.ofNat 64 672) 0#64,
    pc := 0x1003dd8#64 + 4#64 }) (fun b => rfl) ?_
  have w2 : ∀ b, Wrote (GGA p s b2 fs b) (T b).mem
      (((T b).mem.writeSized .X64 (sp3 b2 + BitVec.ofNat 64 680) 0#64).writeSized .X64
        (sp3 b2 + BitVec.ofNat 64 672) 0#64) := fun b =>
    (w1 b).then64 _ (H.inA b 672 8 (by omega)) (rwT b 672 8 (by omega))
  have w3 : ∀ b, Wrote (InRange (sp3 b2 + BitVec.ofNat 64 672) 16) (T b).mem
      (((T b).mem.writeSized .X64 (sp3 b2 + BitVec.ofNat 64 680) 0#64).writeSized .X64
        (sp3 b2 + BitVec.ofNat 64 672) 0#64) := fun b =>
    ((Wrote.refl _ _).then64 _ (H.inR (by omega) (by omega) (by omega)) (rwT b 680 8 (by omega))).then64 _
      (H.inR (by omega) (by omega) (by omega)) (rwT b 672 8 (by omega))
  have w4 : ∀ b, Wrote (InRange (sp3 b2 + BitVec.ofNat 64 672) 8)
      ((T b).mem.writeSized .X64 (sp3 b2 + BitVec.ofNat 64 680) 0#64)
      (((T b).mem.writeSized .X64 (sp3 b2 + BitVec.ofNat 64 680) 0#64).writeSized .X64
        (sp3 b2 + BitVec.ofNat 64 672) 0#64) := fun b =>
    (Wrote.refl _ _).then64 _ (H.inR (by omega) (by omega) (by omega))
      ((w1 b).rwN (rwT b 672 8 (by omega)))
  have hGR : GGen p s Te b2 fs (fun b => { T b with
      regs := (T b).regs.write 24#5 ((T b).regs.read 23#5),
      pstate := (AddWithCarry64 ((T b).regs.read 23#5) (~~~((0x002#12).zeroExtend 64)) true).snd,
      mem := ((T b).mem.writeSized .X64 (sp3 b2 + BitVec.ofNat 64 680) 0#64).writeSized .X64
        (sp3 b2 + BitVec.ofNat 64 672) 0#64,
      pc := 0x1003dd8#64 + 4#64 }) := by
    refine GGen.ofWrote H hG w2 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun b => ?_) (fun b => ?_) (fun b => ?_)
    all_goals dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  have hlocR : ∀ b, Loc p b2 (((T b).mem.writeSized .X64 (sp3 b2 + BitVec.ofNat 64 680) 0#64).writeSized
      .X64 (sp3 b2 + BitVec.ofNat 64 672) 0#64) := fun b =>
    Loc.congr (hA.loc b) (fun i hi => (w3 b).rd _ (H.nin (by omega) (by omega) (by omega)))
  have hz1 : ∀ b, Zero (((T b).mem.writeSized .X64 (sp3 b2 + BitVec.ofNat 64 680) 0#64).writeSized
      .X64 (sp3 b2 + BitVec.ofNat 64 672) 0#64) (sp3 b2 + BitVec.ofNat 64 656) 4 := fun b =>
    zero_congr (hA.z656 b) (fun i hi => (w3 b).rd _ (H.nin (by omega) (by omega) (by omega)))
  have hz2 : ∀ b, Zero (((T b).mem.writeSized .X64 (sp3 b2 + BitVec.ofNat 64 680) 0#64).writeSized
      .X64 (sp3 b2 + BitVec.ofNat 64 672) 0#64) (sp3 b2 + BitVec.ofNat 64 672) 16 := by
    intro b i hi
    rcases (by omega : i < 8 ∨ 8 ≤ i) with h | h
    · exact zero_write64 _ _ i h
    · rw [(w4 b).rd _ (H.nin (by omega) (by omega) (by omega))]
      have := zero_write64 (T b).mem (sp3 b2 + BitVec.ofNat 64 680) (i - 8) (by omega)
      rwa [nfk, show 680 + (i - 8) = 672 + i by omega, ← nfk] at this
  have hR19 : ∀ b, ((T b).regs.write 24#5 ((T b).regs.read 23#5)).read 19#5 = p.advAt := fun b => by
    rw [rd_ne _ _ _ _ (by decide)]; exact hA.x19 b
  have hR20 : ∀ b, ((T b).regs.write 24#5 ((T b).regs.read 23#5)).read 20#5
      = BitVec.ofNat 64 p.adv.length := fun b => by
    rw [rd_ne _ _ _ _ (by decide)]; exact hA.x20 b
  have hR22 : ∀ b, ((T b).regs.write 24#5 ((T b).regs.read 23#5)).read 22#5 = p.iovAt := fun b => by
    rw [rd_ne _ _ _ _ (by decide)]; exact hA.x22 b
  have hR24 : ∀ b, ((T b).regs.write 24#5 ((T b).regs.read 23#5)).read 24#5
      = BitVec.ofNat 64 p.iov.length := fun b => by
    rw [rd_same]; exact hA.x23 b
  have hadv' : p.adv.length < 2 ^ 64 := by omega
  rcases hv : p.iov with _ | ⟨v, l⟩
  · -- no iovec: cbz x24 taken
    have h0 : p.iov.length = 0 := by rw [hv]; rfl
    refine stepA 0x1003ddc#64 11740 (.cbz .W64 false (.gpr 24#5) 0x2f0#64)
      (fun _ t => { t with pc := t.pc + 0x2f0#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      hGR.good (fun _ => rfl) (hne _ (by decide))
      (fun b => exec_cbz_z _ _ _ rfl (by show _ = _; rw [hR24 b, h0])) ?_
    -- mov x1, xzr; mov x0, xzr; mov x2, xzr
    refine stepA 0x10040cc#64 12492 (.logicalShift .W64 .ORR (.gpr 1#5) .xzr .xzr .LSL 0)
      (fun _ t => { t with regs := t.regs.write 1#5 0#64, pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      hGR.good (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movx0 _ _ rfl) ?_
    refine stepA 0x10040d0#64 12496 (.logicalShift .W64 .ORR (.gpr 0#5) .xzr .xzr .LSL 0)
      (fun _ t => { t with regs := t.regs.write 0#5 0#64, pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      hGR.good (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movx0 _ _ rfl) ?_
    refine stepA 0x10040d4#64 12500 (.logicalShift .W64 .ORR (.gpr 2#5) .xzr .xzr .LSL 0)
      (fun _ t => { t with regs := t.regs.write 2#5 0#64, pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      hGR.good (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movx0 _ _ rfl) ?_
    -- cbnz x20
    refine stepA 0x10040d8#64 12504 (.cbz .W64 true (.gpr 20#5) 0xfffffffffffffd14#64)
      (fun _ t => { t with pc := if p.adv = [] then t.pc + 4#64 else t.pc + 0xfffffffffffffd14#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      hGR.good (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) ?_
    · by_cases ha : p.adv = []
      · rw [if_pos ha]
        refine exec_cbnz_z _ _ _ rfl ?_
        show ((T b).regs.write 24#5 ((T b).regs.read 23#5)).read 20#5 = 0#64
        rw [hR20 b, ha]; rfl
      · rw [if_neg ha]
        have hz : ((T b).regs.write 24#5 ((T b).regs.read 23#5)).read 20#5 ≠ 0#64 := by
          rw [hR20 b]
          have : p.adv.length = 1 := by
            have : p.adv.length ≠ 0 := fun h0 => ha (List.eq_nil_of_length_eq_zero h0)
            omega
          rw [this]
          intro h; have := congrArg BitVec.toNat h; simp at this
        exact exec_cbnz_nz _ _ _ rfl hz
    refine reach_norm (fun b => { T b with
      regs := ((((T b).regs.write 24#5 ((T b).regs.read 23#5)).write 1#5 0#64).write 0#5 0#64).write
        2#5 0#64,
      pstate := (AddWithCarry64 ((T b).regs.read 23#5) (~~~((0x002#12).zeroExtend 64)) true).snd,
      mem := ((T b).mem.writeSized .X64 (sp3 b2 + BitVec.ofNat 64 680) 0#64).writeSized .X64
        (sp3 b2 + BitVec.ofNat 64 672) 0#64,
      pc := if p.adv = [] then 0x10040d8#64 + 4#64 else 0x10040d8#64 + 0xfffffffffffffd14#64 })
      (fun b => rfl) ?_
    have epc : (0x10040d8#64 + 0xfffffffffffffd14#64 : BitVec 64) = 0x1003dec#64 := by decide
    refine gadSeg hk p s Te b2 fs Q _ H (hGR.regUpd _ _ _ (fun b => ?_) (fun b => ?_) (fun b => ?_))
      (fun _ => by dsimp only; rw [epc]; rfl) hlocR hz1 hz2 0#64 0#64 0 (fun b => ?_) (fun b => ?_) (fun b => ?_)
      (fun b => ?_) ⟨⟨by decide, fun a ha => absurd ha.2 (by simp)⟩,
        ⟨by decide, fun a ha => absurd ha.2 (by simp)⟩, fun b a ha => absurd ha.2 (by simp),
        fun b a ha => absurd ha.2 (by simp), fun b a ha => absurd ha.2 (by simp), Or.inl rfl,
        by decide⟩ hadv hadR hadV hab hcont
    any_goals (dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte])
    all_goals first | rfl | exact hA.x19 b
  · have hl : l = [] := by
      rcases l with _ | ⟨_, _⟩
      · rfl
      · rw [hv] at hiov; simp at hiov
    subst hl
    have h1 : p.iov.length = 1 := by rw [hv]; rfl
    have hvo := hio v hv
    have hr := fun b o (ho : o + 8 ≤ 24) => garr_read hG b p.iovAt 24 o ho
      (fun i hi => hivR b i (by omega))
    -- cbz x24 not taken
    refine stepA 0x1003ddc#64 11740 (.cbz .W64 false (.gpr 24#5) 0x2f0#64)
      (fun _ t => { t with pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      hGR.good (fun _ => rfl) (hne _ (by decide))
      (fun b => exec_cbz_nz _ _ _ rfl (by show _ ≠ _; rw [hR24 b, h1]; decide)) ?_
    -- ldp x0, x1, [x22]
    refine stepLdpR 0x1003de0#64 11744 0#5 1#5 (.Offset (.gpr 22#5) 0#64) p.iovAt
      (fun _ => v.1) (fun _ => v.2.1)
      rfl rfl (by decide) (by decide) rfl rfl hGR.good (fun _ => rfl) (hne _ (by decide))
      (fun _ => rfl) (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_) ?_
    · simp (config := { decide := true }) only [evalAddrMode, CpuState.readReg64, ↓reduceIte]
      show (((T b).regs.write 24#5 ((T b).regs.read 23#5)).read 22#5 + 0#64, none) = _
      rw [hR22 b, BitVec.add_zero]
    · have := (hr b 0 (by omega)).1
      rw [BitVec.add_zero] at this
      exact canRead_r fun i hi => isReadable_congr ⟨(w2 b).perm _, (w2 b).vm _⟩ (by
        have := hivR b i (by omega)
        exact isReadable_congr ⟨(hG.mem b).perm _, (hG.mem b).vm _⟩ this.1)
    · exact canRead_r fun i hi => isReadable_congr ⟨(w2 b).perm _, (w2 b).vm _⟩ (by
        have := hivR b (8 + i) (by omega)
        rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, nfk]
        exact isReadable_congr ⟨(hG.mem b).perm _, (hG.mem b).vm _⟩ this.1)
    · show Mem.read64 (((T b).mem.writeSized .X64 _ 0#64).writeSized .X64 _ 0#64) p.iovAt = _
      rw [read64_congr (P := fun x => ¬ GGA p s b2 fs b x) (fun x hx => (w2 b).rd x hx) _
        (fun i hi => fun hx => (hivR b i (by omega)).2 hx.1)]
      have := (hr b 0 (by omega)).2
      rw [BitVec.add_zero] at this
      rw [this, ← BitVec.add_zero p.iovAt, show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl]
      exact (hivV b v hv).1
    · show Mem.read64 (((T b).mem.writeSized .X64 _ 0#64).writeSized .X64 _ 0#64) (p.iovAt + 8#64) = _
      rw [read64_congr (P := fun x => ¬ GGA p s b2 fs b x) (fun x hx => (w2 b).rd x hx) _
        (fun i hi => fun hx => (hivR b (8 + i) (by omega)).2 (by
          rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, nfk] at hx; exact hx.1))]
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, (hr b 8 (by omega)).2]
      exact (hivV b v hv).2.1
    -- ldr x2, [x22, #16]
    refine stepLdrR 0x1003de4#64 11748 2#5 (.Offset (.gpr 22#5) 0x10#64) (p.iovAt + BitVec.ofNat 64 16)
      (fun _ => BitVec.ofNat 64 v.2.2)
      rfl rfl (by decide) (by decide) rfl hGR.good (fun _ => rfl) (hne _ (by decide))
      (fun _ => rfl) (fun b => ?_) (fun b => ?_) (fun b => ?_) ?_
    · simp (config := { decide := true }) only [evalAddrMode, CpuState.readReg64, ↓reduceIte]
      show (((((T b).regs.write 24#5 ((T b).regs.read 23#5)).write 0#5 v.1).write 1#5 v.2.1).read 22#5
        + 0x10#64, none) = _
      rw [rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide), hR22 b]
    · exact canRead_r fun i hi => isReadable_congr ⟨(w2 b).perm _, (w2 b).vm _⟩ (by
        have := hivR b (16 + i) (by omega)
        rw [nfk]
        exact isReadable_congr ⟨(hG.mem b).perm _, (hG.mem b).vm _⟩ this.1)
    · show Mem.read64 (((T b).mem.writeSized .X64 _ 0#64).writeSized .X64 _ 0#64) _ = _
      rw [read64_congr (P := fun x => ¬ GGA p s b2 fs b x) (fun x hx => (w2 b).rd x hx) _
        (fun i hi => fun hx => (hivR b (16 + i) (by omega)).2 (by rw [nfk] at hx; exact hx.1)),
        (hr b 16 (by omega)).2]
      exact (hivV b v hv).2.2
    -- cbz x20
    refine stepA 0x1003de8#64 11752 (.cbz .W64 false (.gpr 20#5) 0x2f4#64)
      (fun _ t => { t with pc := if p.adv = [] then 0x10040dc#64 else 0x1003dec#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      hGR.good (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) ?_
    · have e20 : (((((T b).regs.write 24#5 ((T b).regs.read 23#5)).write 0#5 v.1).write 1#5
          v.2.1).write 2#5 (BitVec.ofNat 64 v.2.2)).read 20#5 = BitVec.ofNat 64 p.adv.length := by
        rw [rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide), hR20 b]
      by_cases ha : p.adv = []
      · rw [if_pos ha]
        refine exec_cbz_z _ _ _ rfl ?_
        show _ = _
        rw [e20, ha]; rfl
      · rw [if_neg ha]
        refine exec_cbz_nz _ _ _ rfl ?_
        show _ ≠ _
        rw [e20]
        have : p.adv.length = 1 := by
          have : p.adv.length ≠ 0 := fun h0 => ha (List.eq_nil_of_length_eq_zero h0)
          omega
        rw [this]
        intro h; have := congrArg BitVec.toNat h; simp at this
    refine reach_norm (fun b => { T b with
      regs := (((((T b).regs.write 24#5 ((T b).regs.read 23#5)).write 0#5 v.1).write 1#5
          v.2.1).write 2#5 (BitVec.ofNat 64 v.2.2)),
      pstate := (AddWithCarry64 ((T b).regs.read 23#5) (~~~((0x002#12).zeroExtend 64)) true).snd,
      mem := ((T b).mem.writeSized .X64 (sp3 b2 + BitVec.ofNat 64 680) 0#64).writeSized .X64
        (sp3 b2 + BitVec.ofNat 64 672) 0#64,
      pc := if p.adv = [] then 0x10040dc#64 else 0x1003dec#64 }) (fun b => rfl) ?_
    refine gadSeg hk p s Te b2 fs Q _ H (hGR.regUpd _ _ _ (fun b => ?_) (fun b => ?_) (fun b => ?_))
      (fun _ => rfl) hlocR hz1 hz2 v.1 v.2.1 v.2.2 (fun b => ?_) (fun b => ?_) (fun b => ?_)
      (fun b => ?_) ⟨hvo.ci, hvo.co, hvo.rd, hvo.rw, hvo.gw, hvo.sd, hvo.n⟩ hadv hadR hadV hab hcont
    any_goals (dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte])
    all_goals first | rfl | exact hA.x19 b

end XQ791.GSeal.Asm1
end

section
-- module Solutions.XClr.XQ791.GSealAsm1Tail
/-!
# q791 generic seal, assembly-kernel path: the tag copy, `*out_tag_len`, the static's epilogue
(0x10041d4 → `ret` 0x1003c44)

Generic copy of `SealAsm1Tail` (`fin0`, `tailSeg`), and `gepilogue1`: `GSeal.gepilogue` from
0x1003c28 (no `mov w0, wzr`), keeping `x0`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace XQ791.GSeal.Asm1

open XQ789 XQ789.SealErr XQ789.SealErr2 XQ791.SealAsm1 XQ791.GSeal

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 4000000 in
/-- The static's epilogue from 0x1003c28 to `ret`, keeping `x0`. -/
theorem gepilogue1 {k : State → State} (s T P : Bool → State) (lo b2 : BitVec 64)
    (Q : (Bool → State) → Prop)
    (hgP : Good P) (hpcP : ∀ b, (P b).pc = 0x1003c28#64)
    (hx29 : ∀ b, (P b).regs.read 29#5 = b2 + BitVec.ofNat 64 0)
    (hsl : ∀ b, GSlots (T b) b2 (P b).mem)
    (hrw : ∀ b a, stackBelow lo (b2 + BitVec.ofNat 64 96) a → IsRw (P b).mem a)
    (hspT : ∀ b, (T b).sp = b2 + BitVec.ofNat 64 96)
    (hspo : ∀ b, b2.toNat + 96 ≤ (s b).sp.toNat)
    (hra : ∀ b, (s b).regs.read 30 = 0x1005660#64)
    (hal : b2.toNat % 16 = 0) (hlo2 : lo.toNat + 1024 ≤ b2.toNat) (h48 : b2.toNat + 128 < 2 ^ 64)
    (hcont : ∀ V, GFin1 T P V → Reach k s V Q) :
    Reach k s P Q := by
  have hlo : lo.toNat ≤ b2.toNat := by omega
  have rw' : ∀ b (o n : Nat), o + n ≤ 96 → RwN (P b).mem (b2 + BitVec.ofNat 64 o) n :=
    fun b o n h => rwN_frame lo b2 96 o n h hlo (by omega) (hrw b)
  have al : ∀ o : Nat, o % 16 = 0 → o ≤ 96 →
      ((b2 + BitVec.ofNat 64 o) &&& 0xf#64 == 0#64) = true := fun o h1 h2 =>
    aligned_of _ (by rw [toNat_add_of _ _ (by omega)]; omega)
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005660#64 → ∀ b, pc ≠ (s b).regs.read 30 :=
    fun pc h b => by rw [hra b]; exact h
  have spo : ∀ b (o : Nat), o ≤ 96 → (b2 + BitVec.ofNat 64 o).toNat ≤ (s b).sp.toNat := by
    intro b o h; rw [toNat_add_of _ _ (by omega)]; have := hspo b; omega
  -- mov sp, x29
  refine stepA 0x1003c28#64 11304 (.addSubImm .W64 .ADD .sp (.gpr 29#5) 0#12 false)
    (fun _ t => { t with sp := b2 + BitVec.ofNat 64 0, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hgP hpcP (hne _ (by decide)) (fun b => ?_) ?_
    (hspf := fun b _ => spo b 0 (by omega))
  · rw [exec_movsp _ _ rfl, hx29 b]
  refine stepLdp 0x1003c2c#64 11308 20#5 19#5 (.Offset .sp 80#64) (b2 + BitVec.ofNat 64 80)
    (fun b => (T b).regs.read 20#5) (fun b => (T b).regs.read 19#5)
    rfl rfl (by decide) (by decide) rfl rfl hgP
    (fun b => by show (P b).pc + 4#64 = _; rw [hpcP b]; rfl) (hne _ (by decide))
    (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 80, none) = _; rw [nfk])
    (fun b => rw' b 80 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (80 + 8) 8 (by omega))
    (fun b => (hsl b).o80) (fun b => by rw [nf8]; exact (hsl b).o88) ?_
  refine stepLdp 0x1003c30#64 11312 22#5 21#5 (.Offset .sp 64#64) (b2 + BitVec.ofNat 64 64)
    (fun b => (T b).regs.read 22#5) (fun b => (T b).regs.read 21#5)
    rfl rfl (by decide) (by decide) rfl rfl hgP (fun _ => rfl) (hne _ (by decide))
    (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 64, none) = _; rw [nfk])
    (fun b => rw' b 64 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (64 + 8) 8 (by omega))
    (fun b => (hsl b).o64) (fun b => by rw [nf8]; exact (hsl b).o72) ?_
  refine stepLdp 0x1003c34#64 11316 24#5 23#5 (.Offset .sp 48#64) (b2 + BitVec.ofNat 64 48)
    (fun b => (T b).regs.read 24#5) (fun b => (T b).regs.read 23#5)
    rfl rfl (by decide) (by decide) rfl rfl hgP (fun _ => rfl) (hne _ (by decide))
    (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 48, none) = _; rw [nfk])
    (fun b => rw' b 48 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (48 + 8) 8 (by omega))
    (fun b => (hsl b).o48) (fun b => by rw [nf8]; exact (hsl b).o56) ?_
  refine stepLdp 0x1003c38#64 11320 26#5 25#5 (.Offset .sp 32#64) (b2 + BitVec.ofNat 64 32)
    (fun b => (T b).regs.read 26#5) (fun b => (T b).regs.read 25#5)
    rfl rfl (by decide) (by decide) rfl rfl hgP (fun _ => rfl) (hne _ (by decide))
    (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 32, none) = _; rw [nfk])
    (fun b => rw' b 32 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (32 + 8) 8 (by omega))
    (fun b => (hsl b).o32) (fun b => by rw [nf8]; exact (hsl b).o40) ?_
  refine stepLdp 0x1003c3c#64 11324 28#5 27#5 (.Offset .sp 16#64) (b2 + BitVec.ofNat 64 16)
    (fun b => (T b).regs.read 28#5) (fun b => (T b).regs.read 27#5)
    rfl rfl (by decide) (by decide) rfl rfl hgP (fun _ => rfl) (hne _ (by decide))
    (fun b => al 0 rfl (by omega)) (fun b => by
      show (b2 + BitVec.ofNat 64 0 + BitVec.ofNat 64 16, none) = _; rw [nfk])
    (fun b => rw' b 16 8 (by omega)) (fun b => by rw [nf8]; exact rw' b (16 + 8) 8 (by omega))
    (fun b => (hsl b).o16) (fun b => by rw [nf8]; exact (hsl b).o24) ?_
  -- ldp x29, x30, [sp], #96
  refine stepLdpPost 0x1003c40#64 11328 29#5 30#5 0x60#64 (b2 + BitVec.ofNat 64 0)
    (fun b => (T b).regs.read 29#5) (fun b => (T b).regs.read 30#5)
    rfl rfl (by decide) (by decide) rfl rfl hgP (fun _ => rfl) (hne _ (by decide))
    (fun _ => rfl) (fun b => al 0 rfl (by omega))
    (fun b => rw' b 0 8 (by omega)) (fun b => by rw [nf8]; exact rw' b 8 8 (by omega))
    (fun b => (hsl b).o0) (fun b => by rw [nf8]; exact (hsl b).o8) ?_
    (fun b => by rw [show (0x60#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl, nfk]; exact spo b 96 (by omega))
  rw [show (0x60#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl, nfk]
  -- ret
  refine stepA 0x1003c44#64 11332 (.ret (.gpr 30#5))
    (fun _ t => { t with pc := t.regs.read 30#5 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hgP (fun _ => rfl) (hne _ (by decide)) (fun b => exec_ret _) ?_
  refine hcont _ ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun b => (hspT b).symm, ?_, ?_, ?_, ?_⟩
  · intro b; dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b i h1 h2
    have : i = 19#5 ∨ i = 20#5 ∨ i = 21#5 ∨ i = 22#5 ∨ i = 23#5 ∨ i = 24#5 ∨ i = 25#5 ∨
        i = 26#5 ∨ i = 27#5 ∨ i = 28#5 ∨ i = 29#5 ∨ i = 30#5 := by bv_omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp (config := { decide := true }) only [rd_write, ↓reduceIte]

attribute [local irreducible] Mem.write64 Mem.read64 Mem.write128 Mem.read128 in
set_option maxHeartbeats 4000000 in
theorem gfin0 {k : State → State} (p : ApiArgs) (s Te : Bool → State)
    (b2 : BitVec 64) (fs : Nat) (Q : (Bool → State) → Prop) (Z : Bool → State) (H : GHyp p s b2 fs)
    (hG : GGen p s Te b2 fs Z) (hpc : ∀ b, (Z b).pc = 0x10041f8#64)
    (hx8 : ∀ b, (Z b).regs.read 8#5 = p.cell)
    (hcA : ∀ b, InSet (GGA p s b2 fs b) p.cell 8) (hcR : ∀ b, RwN (s b).mem p.cell 8)
    (hcont : ∀ E, GEndSt p s Te b2 fs E → Reach k s E Q) :
    Reach k s Z Q := by
  have hra := H.ra
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005660#64 → ∀ b, pc ≠ (s b).regs.read 30 :=
    fun pc h b => by rw [hra b]; exact h
  -- mov w0, #1
  refine stepA 0x10041f8#64 12792 (.moveWide .W32 .MOVZ (.gpr 0#5) 0x0001#16 0)
    (fun _ t => { t with regs := t.regs.write 0#5 ((0x0001#16).zeroExtend 64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good hpc (hne _ (by decide)) (fun b => exec_movz32 _ _ _ rfl) ?_
  -- str x25, [x8]
  refine stepStr 0x10041fc#64 12796 .X64 (.gpr 25#5) (.Offset (.gpr 8#5) 0#64) p.cell
    (fun _ => BitVec.ofNat 64 p.tagLen)
    rfl rfl (by decide) (by decide) hG.good
    (fun b => by show (Z b).pc + 4#64 = _; rw [hpc b]; rfl) (hne _ (by decide))
    (fun _ => rfl) (fun b => ?_) (fun b => (hG.mem b).rwN (hcR b)) (fun b => ?_) ?_
  · simp (config := { decide := true }) only [evalAddrMode, CpuState.readReg64, ↓reduceIte]
    show (((Z b).regs.write 0#5 _).read 8#5 + 0#64, none) = _
    rw [rd_ne _ _ _ _ (by decide), hx8 b, BitVec.add_zero]
  · simp (config := { decide := true }) only [CpuState.readReg64, ↓reduceIte]
    show ((Z b).regs.write 0#5 _).read 25#5 = _
    rw [rd_ne _ _ _ _ (by decide), hG.x25 b]
  have w : ∀ b, Wrote (GGA p s b2 fs b) (Z b).mem
      ((Z b).mem.writeSized .X64 p.cell (BitVec.ofNat 64 p.tagLen)) := fun b =>
    (Wrote.refl _ _).then64 _ (hcA b) ((hG.mem b).rwN (hcR b))
  -- b 0x1003c28
  refine stepA 0x1004200#64 12800 (.b 0xfffffffffffffa28#64)
    (fun _ t => { t with pc := t.pc + 0xfffffffffffffa28#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨code_wrote (hG.good b).1 (w b) (fun x hx => H.gwI b x hx.1), (hG.good b).2.1,
      (hG.good b).2.2⟩) (fun _ => rfl) (hne _ (by decide)) (fun b => exec_b _ _) ?_
  refine reach_norm (fun b => { Z b with
    regs := (Z b).regs.write 0#5 ((0x0001#16).zeroExtend 64),
    mem := (Z b).mem.writeSized .X64 p.cell (BitVec.ofNat 64 p.tagLen),
    pc := 0x10041fc#64 + 4#64 + 0xfffffffffffffa28#64 }) (fun b => rfl) ?_
  have epc : (0x10041fc#64 + 4#64 + 0xfffffffffffffa28#64 : BitVec 64) = 0x1003c28#64 := by decide
  refine hcont _ ⟨GGen.ofWrote H hG w (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun b => ?_) (fun b => ?_)
    (fun b => ?_), fun b => epc, fun b => ?_, fun b => ⟨(Z b).mem, hG.mem b, rfl⟩⟩
  all_goals dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  all_goals rfl

attribute [local irreducible] Mem.write64 Mem.read64 Mem.write128 Mem.read128 in
set_option maxHeartbeats 4000000 in
theorem gtailSeg {k : State → State} (hk : KernelOk k) (p : ApiArgs) (s Te : Bool → State)
    (b2 : BitVec 64) (fs : Nat) (Q : (Bool → State) → Prop) (T : Bool → State) (H : GHyp p s b2 fs)
    (hB : GAtB p s Te b2 fs T) (hok : p.tagLen ≤ p.tag.2) (htl16 : p.tagLen ≤ 16)
    (htb : p.tag.1.toNat + p.tag.2 ≤ 2 ^ 48)
    (htR : ∀ b a, InBuf p.tag a → IsRw (s b).mem a)
    (htS : ∀ a, InBuf p.tag a → ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 fs) a)
    (htG : ∀ b a, InBuf p.tag a → GW p (glueSealShape p) (s b) a)
    (hcA : ∀ b, InSet (GGA p s b2 fs b) p.cell 8) (hcR : ∀ b, RwN (s b).mem p.cell 8)
    (hcont : ∀ E, GEndSt p s Te b2 fs E → Reach k s E Q) :
    Reach k s T Q := by
  have hra := H.ra
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005660#64 → ∀ b, pc ≠ (s b).regs.read 30 :=
    fun pc h b => by rw [hra b]; exact h
  have f3 := H.f3
  have hlo := H.lo
  have h48 := H.h48
  have hG := hB.gen
  have spal : ∀ b, (T b).spAligned = true := fun b => by
    show ((T b).sp &&& 0xf#64 == 0#64) = true
    rw [hG.sp b]; exact aligned_of _ (by omega)
  have rwT : ∀ b (o n : Nat), o + n ≤ 688 → RwN (T b).mem (sp3 b2 + BitVec.ofNat 64 o) n :=
    fun b o n h => (hG.mem b).rwN (H.rwS b o n h)
  -- ldp x8, x0, [sp, #0x60]
  refine stepLdp 0x10041d4#64 12756 8#5 0#5 (.Offset .sp 0x60#64) (sp3 b2 + BitVec.ofNat 64 96)
    (fun _ => p.cell) (fun _ => p.tag.1)
    rfl rfl (by decide) (by decide) rfl rfl hG.good hB.pc (hne _ (by decide))
    (fun b => by unfold checkAddrSPAligned checkRegSPAligned; exact spal b) (fun b => ?_)
    (fun b => rwT b 96 8 (by omega)) (fun b => by rw [nf8]; exact rwT b 104 8 (by omega))
    (fun b => (hB.loc b).o96) (fun b => by rw [nf8]; exact (hB.loc b).o104) ?_
  · show ((T b).sp + 0x60#64, none) = _
    rw [hG.sp b]
  -- cmp x25, #0x11
  refine stepA 0x10041d8#64 12760 (.addSubImm .W64 .SUBS .xzr (.gpr 25#5) 0x011#12 false)
    (fun _ t => { t with
      pstate := (AddWithCarry64 (t.regs.read 25#5) (~~~((0x011#12).zeroExtend 64)) true).snd,
      pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good (fun _ => rfl) (hne _ (by decide)) (fun b => exec_cmpi _ _ _ rfl) ?_
  have hR25 : ∀ b, (((T b).regs.write 8#5 p.cell).write 0#5 p.tag.1).read 25#5
      = BitVec.ofNat 64 p.tagLen := fun b => by
    rw [rd_ne _ _ _ _ (by decide), rd_ne _ _ _ _ (by decide), hG.x25 b]
  -- b.cs not taken
  refine stepA 0x10041dc#64 12764 (.bCond .CS 0x30#64)
    (fun _ t => { t with pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hG.good (fun _ => rfl) (hne _ (by decide)) (fun b => exec_bcond_f _ _ _ ?_) ?_
  · show ConditionHolds .CS (AddWithCarry64 ((((T b).regs.write 8#5 p.cell).write 0#5 p.tag.1).read
      25#5) (~~~((0x011#12).zeroExtend 64)) true).snd = false
    rw [hR25 b, show (0x011#12).zeroExtend 64 = BitVec.ofNat 64 17 from rfl,
      cond_cs _ _ (by omega) (by decide), decide_eq_false (by omega)]
  refine reach_norm (fun b => { T b with
    regs := ((T b).regs.write 8#5 p.cell).write 0#5 p.tag.1,
    pstate := (AddWithCarry64 ((((T b).regs.write 8#5 p.cell).write 0#5 p.tag.1).read 25#5)
      (~~~((0x011#12).zeroExtend 64)) true).snd,
    pc := 0x10041d4#64 + 4#64 + 4#64 + 4#64 }) (fun b => rfl) ?_
  have hGR := hG.regUpd (fun b => ((T b).regs.write 8#5 p.cell).write 0#5 p.tag.1)
    (fun b => (AddWithCarry64 ((((T b).regs.write 8#5 p.cell).write 0#5 p.tag.1).read 25#5)
      (~~~((0x011#12).zeroExtend 64)) true).snd) (fun _ => 0x10041d4#64 + 4#64 + 4#64 + 4#64)
    (fun b => by simp (config := { decide := true }) only [rd_write, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [rd_write, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [rd_write, ↓reduceIte])
  by_cases h0 : p.tagLen = 0
  · -- cbz x25 taken
    refine stepA 0x10041e0#64 12768 (.cbz .W64 false (.gpr 25#5) 0x18#64)
      (fun _ t => { t with pc := t.pc + 0x18#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      hGR.good (fun _ => rfl) (hne _ (by decide))
      (fun b => exec_cbz_z _ _ _ rfl (by show _ = _; rw [hR25 b, h0])) ?_
    exact gfin0 p s Te b2 fs Q _ H (hGR.pcUpd _) (fun _ => rfl)
      (fun b => by simp (config := { decide := true }) only [rd_write, ↓reduceIte]) hcA hcR hcont
  -- cbz x25 not taken
  refine stepA 0x10041e0#64 12768 (.cbz .W64 false (.gpr 25#5) 0x18#64)
    (fun _ t => { t with pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hGR.good (fun _ => rfl) (hne _ (by decide))
    (fun b => exec_cbz_nz _ _ _ rfl (by
      show _ ≠ _; rw [hR25 b]; intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (by omega)] at this
      exact h0 this)) ?_
  -- add x1, sp, #0x270
  refine stepA 0x10041e4#64 12772 (.addSubImm .W64 .ADD (.gpr 1#5) .sp 0x270#12 false)
    (fun _ t => { t with
      regs := t.regs.write 1#5 (t.sp + (0x270#12).zeroExtend 64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hGR.good (fun _ => rfl) (hne _ (by decide)) (fun b => exec_addfromsp _ _ _ rfl) ?_
  -- mov x2, x25
  refine stepA 0x10041e8#64 12776 (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 25#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 2#5 (t.regs.read 25#5), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hGR.good (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movr _ _ _ rfl rfl) ?_
  -- mov x19, x8
  refine stepA 0x10041ec#64 12780 (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 8#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 19#5 (t.regs.read 8#5), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hGR.good (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movr _ _ _ rfl rfl) ?_
  -- bl memmove
  refine stepA 0x10041f0#64 12784 (.bl 0x9714#64)
    (fun _ t => { t with regs := t.regs.write 30#5 (t.pc + 4#64), pc := t.pc + 0x9714#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hGR.good (fun _ => rfl) (hne _ (by decide)) (fun b => exec_bl _ _) ?_
  refine reach_norm (fun b => { T b with
    regs := (((((((T b).regs.write 8#5 p.cell).write 0#5 p.tag.1).write 1#5
      ((T b).sp + (0x270#12).zeroExtend 64)).write 2#5
      ((((T b).regs.write 8#5 p.cell).write 0#5 p.tag.1).read 25#5)).write 19#5 p.cell).write 30#5
      0x10041f4#64),
    pstate := (AddWithCarry64 ((((T b).regs.write 8#5 p.cell).write 0#5 p.tag.1).read 25#5)
      (~~~((0x011#12).zeroExtend 64)) true).snd,
    pc := memmoveAddr }) (fun b => rfl) ?_
  have hGU := hG.regUpd (fun b => (((((((T b).regs.write 8#5 p.cell).write 0#5 p.tag.1).write 1#5
      ((T b).sp + (0x270#12).zeroExtend 64)).write 2#5
      ((((T b).regs.write 8#5 p.cell).write 0#5 p.tag.1).read 25#5)).write 19#5 p.cell).write 30#5
      0x10041f4#64))
    (fun b => (AddWithCarry64 ((((T b).regs.write 8#5 p.cell).write 0#5 p.tag.1).read 25#5)
      (~~~((0x011#12).zeroExtend 64)) true).snd) (fun _ => memmoveAddr)
    (fun b => by simp (config := { decide := true }) only [rd_write, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [rd_write, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [rd_write, ↓reduceIte])
  have hsb : ∀ a, stackBelow p.stackLo (sp3 b2) a →
      stackBelow p.stackLo (b2 + BitVec.ofNat 64 fs) a := fun a ha => H.sb ha
  have htin : ∀ a, InBuf (p.tag.1, p.tagLen) a → InBuf p.tag a := fun a ha => by
    unfold InBuf InRange at ha ⊢; dsimp only at ha ⊢; omega
  have e624 : (0x270#12).zeroExtend 64 = BitVec.ofNat 64 624 := rfl
  refine greach_leaf (ChachaPolyCt.memOk k hk).memmove
    ⟨callSec p pr3 (fun _ => False), p.stackLo, ⟨p.tag.1, sp3 b2 + BitVec.ofNat 64 624, p.tagLen⟩⟩
    H hGU (fun _ => rfl) 0x10041f4#64 (fun b => ?_) (by decide) (by decide) rfl (fun b => ?_) ?_
    (fun h h' => ?_) ?_ (fun T' hGT hpcT hpost => ?_)
  · simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · refine ⟨⟨⟨fun i hi _ => ?_, fun j hj => absurd hj (by simp [copyShape]; omega)⟩, by simp [copyShape],
      by simp [copyShape], by simp [copyShape], fun i hi h => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      by show p.tagLen ≤ 2 ^ 63; omega⟩
    · have : i = 0 ∨ i = 1 ∨ i = 2 := by simp [copyShape] at hi; omega
      rcases this with rfl | rfl | rfl
      · show _ = p.tag.1
        simp (config := { decide := true }) only [rd_write, ↓reduceIte]
      · show _ = sp3 b2 + BitVec.ofNat 64 624
        simp (config := { decide := true }) only [rd_write, ↓reduceIte]
        rw [hG.sp b, e624]
      · show _ = len64 p.tagLen
        simp (config := { decide := true }) only [rd_write, ↓reduceIte]
        exact hR25 b
    · simp only [copyShape] at hi
      rcases h with ⟨rfl, -⟩ | ⟨-, h⟩
      · simp at hi
      · exact h (Or.inl (by omega))
    · rintro (⟨h, -⟩ | ⟨-, h⟩)
      · exact absurd h (by decide)
      · exact h (Or.inr rfl)
    · simp only [copyShape, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false]
      rintro x (rfl | rfl)
      · refine ⟨by show p.tagLen < 2 ^ 64; omega, ?_⟩
        show (sp3 b2 + BitVec.ofNat 64 624).toNat + p.tagLen ≤ 2 ^ 64
        rw [H.toNat _ (by omega)]; omega
      · exact ⟨by show p.tagLen < 2 ^ 64; omega, by show p.tag.1.toNat + p.tagLen ≤ 2 ^ 64; omega⟩
    · simp only [copyShape, List.mem_cons, List.not_mem_nil, or_false]
      rintro x rfl a ha
      obtain ⟨i, hi, rfl⟩ := H.inBufFr (show 624 + p.tagLen ≤ 688 by omega) ha
      exact isReadable_of_isRw (rwT b 624 p.tagLen (by omega) i hi)
    · simp only [copyShape, List.mem_cons, List.not_mem_nil, or_false]
      rintro x rfl a ha
      exact (hG.mem b).isRw (htR b a (htin a ha))
    · simp only [copyShape, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false]
      rintro x (rfl | rfl) a ha h'
      · obtain ⟨i, hi, rfl⟩ := H.inBufFr (show 624 + p.tagLen ≤ 688 by omega) ha
        exact H.nsb (by omega) ⟨h'.1, lt_of_lt_of_eq h'.2 (congrArg BitVec.toNat (hG.sp b))⟩
      · exact htS a (htin a ha)
          (hsb a ⟨h'.1, lt_of_lt_of_eq h'.2 (congrArg BitVec.toNat (hG.sp b))⟩)
    · simp only [copyShape, List.mem_cons, List.not_mem_nil, or_false]
      rintro x rfl a ha hf
      exact H.gwI b a (htG b a (htin a ha)) (frozen_image hf)
    · refine ⟨by show p.stackLo.toNat + 256 ≤ (T b).sp.toNat; rw [hG.sp b]; omega,
        by show (T b).sp.toNat ≤ _; rw [hG.sp b]; omega, fun a ha => ?_⟩
      have ha' : stackBelow p.stackLo (sp3 b2) a := by rw [← hG.sp b]; exact ha
      have hS := H.stk b a (hsb a ha')
      exact ⟨(hG.mem b).isRw hS.1, hS.2⟩
  · refine lowEq_callSec pr3 (fun _ => False) H.low (fun b a => ((hGU.mem b).perm a))
      (fun b a => ((hGU.mem b).vm a)) hGU.os hGU.tp hGU.fpsr hGU.excl hGU.x31
      ((hGU.sp false).trans (hGU.sp true).symm) rfl
      (by rw [(hGU.good false).2.2, (hGU.good true).2.2])
      (by rw [(hGU.good false).2.1, (hGU.good true).2.1]) (fun i hi => ?_) (fun a h => h.elim)
    rcases hi with hi | rfl
    · have : i = 0#5 ∨ i = 1#5 ∨ i = 2#5 := by bv_omega
      rcases this with rfl | rfl | rfl <;> dsimp only <;>
        simp (config := { decide := true }) only [rd_write, ↓reduceIte]
      · rw [hG.sp, hG.sp]
      · rw [hG.x25, hG.x25]
    · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · exact h (by simpa [copySecOut, Secrets.afterCall, Secrets.minusMem, callSec] using h')
  · rintro b c ⟨x, hx, hc⟩
    simp only [copyShape, List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    refine ⟨htG b c (htin c hc), fun hr => htS c (htin c hc) ?_⟩
    unfold InRange at hr; unfold stackBelow; rw [toNat_add_of _ _ (by omega)]; omega
  · -- mov x8, x19
    refine stepA 0x10041f4#64 12788 (.logicalShift .W64 .ORR (.gpr 8#5) .xzr (.gpr 19#5) .LSL 0)
      (fun _ t => { t with regs := t.regs.write 8#5 (t.regs.read 19#5), pc := t.pc + 4#64 })
      rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
      hGT.good hpcT (hne _ (by decide)) (fun b => exec_movr _ _ _ rfl rfl) ?_
    refine gfin0 p s Te b2 fs Q _ H (hGT.regUpd _ (fun b => (T' b).pstate) _ (fun b => ?_) (fun b => ?_)
      (fun b => ?_)) (fun b => by show (T' b).pc + 4#64 = _; rw [hpcT b]; rfl) (fun b => ?_)
      hcA hcR hcont
    · rw [rd_ne _ _ _ _ (by decide)]
    · rw [rd_ne _ _ _ _ (by decide)]
    · rw [rd_ne _ _ _ _ (by decide)]
    · show ((T' b).regs.write 8#5 ((T' b).regs.read 19#5)).read 8#5 = _
      rw [rd_same, (hpost b).1.1.2.2.2.1 _ (by decide) (by decide)]
      simp (config := { decide := true }) only [rd_write, ↓reduceIte]

end XQ791.GSeal.Asm1
end

section
-- module Solutions.XClr.XQ791.GSealErr2
/-!
# q791 generic seal: the "too large" error path, from the static's entry to its return

A copy of `XQ789.SealErr2.branches2`/`tail2` from `GMid0` (relative to the static's entry `T`):
both checks of `gseal_err_tag` pass, `ldp x19, x20, [x29, #96]`, the iovec length loop
(`XQ789.SealErr2.sum_loop`, reused), `cmp x8, #0x3fffffffc0; b.cc` not taken, and
`ERR_put_error(30, 0, 117, file, 140)`; then `gput_out`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace XQ791.GSeal

open XQ789 XQ789.SealErr XQ789.SealErr2 XQ791.SealAsm1


section
variable {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s T : Bool → State} {b2 : BitVec 64} {fs : Nat} {K N R : BitVec 64} {nl : Nat}

/-- The iovec length words, read from a state after the static's prologue. -/
theorem StaticPre.iovFacts (G : StaticPre HInv EInv env p s T b2 fs K N R nl) {tl : Nat}
    {V : Bool → State} (hm : GMid0 T p.stackLo b2 tl V) :
    ∀ b j (h : j < (p.iov.map fun v => v.2.2).length),
      (V b).mem.canRead (p.iovAt + BitVec.ofNat 64 (24 * j + 16)) 8 = true ∧
      (V b).mem.read64 (p.iovAt + BitVec.ofNat 64 (24 * j + 16))
        = BitVec.ofNat 64 ((p.iov.map fun v => v.2.2)[j]'h) := by
  intro b j hj
  have hA := G.api b
  have hb := iov_bound hA
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hread, -, hall, -⟩ := hA
  have hmemb : (p.iovAt, 24 * p.iov.length) ∈ (glueSealShape p).all := by
    simp [glueSealShape, Shape.all, vecArrays]
  have hmemr : (p.iovAt, 24 * p.iov.length) ∈ (glueSealShape p).ins ++ (glueSealShape p).arrays := by
    simp [glueSealShape, vecArrays]
  have hjl : j < p.iov.length := by simpa using hj
  have inb : ∀ i, i < 8 → InBuf (p.iovAt, 24 * p.iov.length)
      (p.iovAt + BitVec.ofNat 64 (24 * j + 16) + BitVec.ofNat 64 i) := by
    intro i hi
    rw [nfk]
    unfold InBuf InRange
    rw [toNat_add_of _ _ (by omega)]
    constructor <;> dsimp only <;> omega
  have w := (G.mem b).trans (XQ791.SealAsm1.Wrote.mono (hm.fr.mem b) (fun a h => G.below b h))
  constructor
  · exact canRead_r fun i hi => isReadable_congr ⟨w.perm _, w.vm _⟩ (hread _ hmemr _ (inb i hi))
  · rw [read64_congr (P := fun x => ¬ stackBelow p.stackLo (s b).sp x)
      (fun x hx => w.rd x hx) _ (fun i hi => (hall _ hmemb _ (inb i hi)).2.1)]
    have e := ((G.glue b).2.2.2.1 j hjl).2.2
    rw [← readLe_read64] at e
    have hlt := ((s b).mem.read64 (p.iovAt + BitVec.ofNat 64 (24 * j + 16))).isLt
    apply BitVec.eq_of_toNat_eq
    simp only [List.getElem_map, BitVec.toNat_ofNat]
    omega

end

end XQ791.GSeal
end

section
-- module Solutions.XClr.XQ791.GSealAsm1
/-!
# q791 generic seal: the assembly-kernel success path of the static, from `StaticPre` to
`StaticOut … true`

`gseal_asm1N`: from the static's entry `T` (`StaticPre … T b2 fs K N R 12`), with at most one
iovec and one AD chunk, both runs execute the static's prologue (`GSeal.gprologue`), the checks
and the dispatch to the assembly kernel (`gbranchK`), the key copy and the nonce `memmove`
(`gkeySeg`), the call to `chacha20_poly1305_seal` (`gmidSeg`), the tag `memmove` and the store of
`*out_tag_len` (`gtailSeg`) and the static's epilogue (`gepilogue1`), returning 1 at `R`.

## Why an extra hypothesis (`hN`)

`gseal_asm1N` has one hypothesis beyond the stub `GSeal.gseal_asm1`:
`hN : N.toNat + 12 ≤ 2 ^ 64`, the nonce buffer does not wrap around the address space. The
static passes `(N, 12)` to `memmove` (0x1003ca0), and the leaf contract `MemOk.memmove`
(`copyShape`) requires `src.toNat + n ≤ 2 ^ 64`. `StaticPre` only says that the 12 bytes
`N + i` are readable and either outside the method's write set `GW` or inside the caller's frame
`[b2 + 96, b2 + fs)`; a readable `N` with `N.toNat + 12 > 2 ^ 64` (and so `N + i` wrapping to
low addresses) is not excluded by `StaticPre`, so the call's precondition cannot be shown from the
stub's hypotheses alone (it is not a defect of the program). Both callers satisfy `hN`:
ChaCha20 passes `N = p.nonce.1` (`ApiPre`'s buffer bound `nonce.1 + nonce.2 ≤ 2 ^ 48`), XChaCha20
passes `N = b2 + 132` (inside its frame, below `2 ^ 48`), see `XSealAsm1.lean`. The key `K` needs
no bound: the static only loads it (`ldp q0, q1, [x0]`), which needs readability alone.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace XQ791.GSeal.Asm1

open XQ789 XQ789.SealErr XQ789.SealErr2 XQ791.SealAsm1 XQ791.GSeal

/-- A byte of a buffer that does not wrap is at an offset below its length. -/
theorem inBuf_split {x : BitVec 64} {n : Nat} (hx : x.toNat + n ≤ 2 ^ 64) {a : BitVec 64}
    (ha : InBuf (x, n) a) : ∃ i, i < n ∧ a = x + BitVec.ofNat 64 i := by
  unfold InBuf InRange at ha
  dsimp only at ha
  refine ⟨a.toNat - x.toNat, by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_of _ _ (by omega)]
  omega

end XQ791.GSeal.Asm1
end

section
-- module Solutions.XClr.A1
/-! Copy of `GSeal.Asm1.gseal_asm1N` whose continuation also gets the static's write set
(`Wrote GW`), `os` and `tpidrEl0` at the return (piece A of the XClr disproof). -/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace XQ791.GSeal.Asm1

open XQ789 XQ789.SealErr XQ789.SealErr2 XQ791.SealAsm1 XQ791.GSeal

set_option maxHeartbeats 4000000 in
theorem gseal_asm1N' {k : State → State} (hk : KernelOk k)
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : XClr.HeapLF (kernelProgram k) HInv) (hErr : XClr.ErrF (kernelProgram k) HInv EInv)
    {env : HeapEnv} {p : ApiArgs} {s T : Bool → State} {b2 : BitVec 64} {fs : Nat}
    {K N R : BitVec 64} (G : StaticPre HInv EInv env p s T b2 fs K N R 12)
    (hN : N.toNat + 12 ≤ 2 ^ 64)
    (htag : p.tagLen ≤ p.tag.2) (hsmall : (p.iov.map fun v => v.2.2).sum < callLimit)
    (hiov : p.iov.length ≤ 1) (hadv : p.adv.length ≤ 1) (Q : (Bool → State) → Prop)
    (hcont : ∀ w V, StaticOut HInv EInv env p s T true w V →
      (∀ b, Wrote (GW p (glueSealShape p) (s b)) (s b).mem (V b).mem ∧ (V b).os = (s b).os ∧
        (V b).tpidrEl0 = (s b).tpidrEl0) → Reach k s V Q) :
    Reach k s T Q := by
  have h48 := G.h48
  have hfs1 := G.fs1
  have hfs2 := G.fs2
  have hlo2 := G.lo
  have hA := G.api
  have hGl := G.glue
  have hF := fun b => api_facts hH (hA b) (hGl b)
  obtain ⟨lreg, lvlo, lvhi, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ :=
    G.low0
  have H : GHyp p s b2 fs := ⟨G.sp0, G.ra, G.al, G.lo, G.h48, G.fs1, G.fs2, G.envOk,
    fun b a ha => by
      have := (hF b).2.2.2.2.2.2.2.1 a (by rw [G.sp0 b]; exact ha)
      exact ⟨this.1, this.2.1⟩,
    fun b a ha => (gw_facts hH (hA b) ha).2.2, G.low0⟩
  have nsb : ∀ {x : Buf}, x ∈ (glueSealShape p).all → ∀ a, InBuf x a →
      ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 fs) a :=
    fun hx a ha => by rw [← G.sp0 false]; exact buf_ns (hA false) hx ha
  have hcb : p.cell.toNat + 8 ≤ 2 ^ 48 := buf_bound (hA false) (all_of_cell (p := p))
  have hcR : ∀ b, RwN (s b).mem p.cell 8 := fun b i hi => cell_rw (hA b) (inBuf_add hcb hi)
  have htl16 : p.tagLen ≤ 16 := (hF false).2.2.2.2.2.2.2.2.2.2.2.2.1
  -- the prologue
  refine gprologue s T p.stackLo b2 p.tagLen Q G.good G.il G.pc G.sp G.ra G.al (by omega)
    (by omega) (fun b => by rw [G.spn b]; omega) (fun b a ha => G.rwLow b ha)
    (fun a ha => G.offImage ha) (fun b => G.rwTop b 112 8 (by omega)) G.a16 (fun V hm => ?_)
  -- the checks and the dispatch
  have nb : ∀ (o i : Nat), 96 ≤ o → o + i < 2 ^ 32 →
      ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 96) (b2 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
    intro o i h1 h2
    unfold stackBelow
    rw [nfk, toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega)]
    omega
  refine gbranchK p s T b2 fs Q V H hm G.mem (fun b o n h => G.rwTop b o n (by omega)) G.x1 G.x2
    G.x3 G.x4 G.x5 G.x7 (fun b => ?_) (fun b => ?_)
    (by have := (hF false).2.2.2.1; omega) (by omega) htag hiov hadv (G.iovFacts hm) hsmall
    (fun W hK => ?_)
  · rw [read64_congr (P := fun x => ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 96) x)
      (fun x hx => (hm.fr.mem b).rd x hx) _ (fun i hi => nb 96 i (by omega) (by omega))]
    exact G.a0 b
  · rw [read64_congr (P := fun x => ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 96) x)
      (fun x hx => (hm.fr.mem b).rd x hx) _ (fun i hi => nb 104 i (by omega) (by omega))]
    exact G.a8 b
  -- the key and the nonce
  have hGW := ggen_key G H hm hK
  have hxW : ∀ b (i : BitVec 5), i.toNat ≤ 7 → (W b).regs.read i = (T b).regs.read i := by
    intro b i hi
    rw [hK.regs b i (by rintro rfl; simp at hi) (by rintro rfl; simp at hi)
      (by rintro rfl; simp at hi) (by rintro rfl; simp at hi) (by rintro rfl; simp at hi)
      (by rintro rfl; simp at hi) (by rintro rfl; simp at hi) (by rintro rfl; simp at hi)]
    exact hm.lo8 b i hi
  have hsp3 := H.f3
  have hnS : ∀ a, InBuf (N, 12) a → ¬ stackBelow p.stackLo (sp3 b2) a := by
    intro a ha hsb
    obtain ⟨i, hi, rfl⟩ := inBuf_split hN ha
    rcases G.nonceIn false i hi with h | h
    · apply h
      refine Or.inl ?_
      rw [G.sp0 false]
      exact H.sb hsb
    · unfold InRange at h
      unfold stackBelow at hsb
      rw [toNat_add_of _ _ (by omega)] at h
      omega
  refine gkeySeg_xclr hk p s T b2 fs K N Q W H hGW hK.pc (fun b => ⟨?_, ?_⟩)
    (fun b => (hxW b 0#5 (by decide)).trans (G.x0 b))
    (fun b => (hxW b 6#5 (by decide)).trans (G.x6 b))
    hK.x19 hK.x20 hK.x22 hK.x23
    (fun b i hi => isReadable_congr ⟨((hGW.mem b).perm _).trans ((G.mem b).perm _).symm,
      ((hGW.mem b).vm _).trans ((G.mem b).vm _).symm⟩ (G.key b i hi))
    (fun b a ha => by
      obtain ⟨i, hi, rfl⟩ := inBuf_split hN ha
      exact isReadable_congr ⟨((hGW.mem b).perm _).trans ((G.mem b).perm _).symm,
        ((hGW.mem b).vm _).trans ((G.mem b).vm _).symm⟩ (G.nonce b i hi))
    hnS hN (fun T' hT => ?_)
  · rw [hK.mem b, nf8, r64w64 _ _ _ 96 (96 + 8) (by omega) (by omega) (by omega),
      read64_write64_same]
  · rw [hK.mem b, nf8]; exact read64_write64_same _ _ _
  -- the kernel
  refine gmidSeg hk p s T b2 fs Q T' H hT hiov hadv
    (fun b i hi => arr_ok (hA b) iov_arr hi)
    (fun b v hv => iov_vals (hGl b) hv)
    (fun v hv => ⟨⟨buf_bound (hA false) (all_of_ins (iov_in hv)), nsb (all_of_ins (iov_in hv))⟩,
       ⟨buf_bound (hA false) (all_of_outs (iov_out hv)), nsb (all_of_outs (iov_out hv))⟩,
       fun b a ha => buf_rd (hA b) (iov_in hv) ha, fun b a ha => buf_rw (hA b) (iov_out hv) ha,
       fun b a ha => gw_out (iov_out hv) ha, iov_sd (hA false) hv, iov_small hv hsmall⟩)
    (fun b i hi => arr_ok (hA b) ad_arr hi)
    (fun b a ha => ad_vals (hGl b) ha)
    (fun a ha => ⟨⟨buf_bound (hA false) (all_of_ins (ad_in ha)), nsb (all_of_ins (ad_in ha))⟩,
       fun b x hx => buf_rd (hA b) (ad_in ha) hx,
       by have := buf_bound (hA false) (all_of_ins (ad_in ha)); omega⟩)
    (fun T'' hB => ?_)
  -- the tag, `*out_tag_len`
  refine gtailSeg hk p s T b2 fs Q T'' H hB htag htl16 (buf_bound (hA false) (all_of_outs tag_out))
    (fun b a ha => buf_rw (hA b) tag_out ha) (fun a ha => nsb (all_of_outs tag_out) a ha)
    (fun b a ha => gw_out tag_out ha)
    (fun b i hi => ⟨gw_cell (inBuf_add hcb hi),
      H.nR (nsb (all_of_cell (p := p)) _ (inBuf_add hcb hi))⟩) hcR
    (fun E hEnd => ?_)
  -- the static's epilogue
  have hGE := hEnd.gen
  refine gepilogue1 s T E p.stackLo b2 Q hGE.good hEnd.pc hGE.x29 hGE.slot
    (fun b a ha => (hGE.mem b).isRw ((hF b).2.2.2.2.2.2.2.1 a (G.below b ha)).1) G.sp
    (fun b => by rw [G.spn b]; omega) G.ra G.al (by omega) (by omega) (fun V hFin => ?_)
  have hilV : ∀ b, ImageLoaded (V b) := fun b => by
    unfold ImageLoaded; rw [hFin.mem b]; exact hGE.il b
  refine hcont ([], p.Q) V ⟨fun b => ⟨code_of_loaded (hilV b), (hFin.st b).trans (hGE.good b).2.1,
      (hFin.dit b).trans (hGE.good b).2.2⟩, hilV, hFin.pc, hFin.sp, hFin.hi,
    fun b => by rw [hFin.x0 b, hEnd.x0 b]; rfl,
    fun b i h1 h2 => by rw [hFin.vregs b]; exact (hGE.v8 b i h1 h2).trans (G.v8 b i h1 h2).symm,
    ?_, ?_, ?_, fun _ b => ?_⟩ (fun b => ⟨by rw [hFin.mem b]; exact hGE.mem b,
      by rw [hFin.os b, hGE.os b], by rw [hFin.tp b, hGE.tp b]⟩)
  · -- low equivalence at the static's return
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => absurd trivial hi, fun h => absurd trivial h,
      fun a => ?_, fun a => ?_, fun a ha => ?_, by rw [hFin.sp, hFin.sp]; exact G.low.2.2.2.2.2.2.2.1,
      by rw [hFin.pc, hFin.pc, G.x30, G.x30],
      by rw [hFin.tp, hFin.tp, hGE.tp, hGE.tp]; exact ltp,
      by rw [hFin.fpsr, hFin.fpsr]; exact hGE.fpsr,
      by rw [hFin.dit, hFin.dit, (hGE.good false).2.2, (hGE.good true).2.2],
      by rw [hFin.excl, hFin.excl]; exact hGE.excl,
      by rw [hFin.st, hFin.st, (hGE.good false).2.1, (hGE.good true).2.1],
      by rw [hFin.os, hFin.os, hGE.os, hGE.os]; exact los⟩
    · have hs : ¬ p.sec.regs i := fun h => hi (Or.inl h)
      have hlt := i.isLt
      by_cases h0 : i = 0#5
      · subst h0
        rw [hFin.x0, hFin.x0, hEnd.x0, hEnd.x0]
      have h31 : i = 31#5 := by
        have : ¬ (1 ≤ i.toNat ∧ i.toNat ≤ 30) := fun h => hi (Or.inr h)
        have : i.toNat ≠ 0 := fun h => h0 (by bv_omega)
        bv_omega
      subst h31
      rw [hFin.x31, hFin.x31]
      exact hGE.x31 hs
    · have hs : ¬ p.sec.vlo i := fun h => hi (Or.inl h)
      have h8 : 8 ≤ i.toNat ∧ i.toNat ≤ 15 := Classical.byContradiction fun h => hi (Or.inr h)
      rw [hFin.vregs, hFin.vregs, hGE.v8 false i h8.1 h8.2, hGE.v8 true i h8.1 h8.2]
      exact lvlo i hs
    · rw [hFin.mem, hFin.mem, (hGE.mem false).perm, (hGE.mem true).perm]; exact lperm a
    · rw [hFin.mem, hFin.mem, (hGE.mem false).vm, (hGE.mem true).vm]; exact lvm a
    · have hs : ¬ p.sec.mem a := fun h => ha (Or.inl h)
      rw [hFin.mem, hFin.mem]
      obtain ⟨M0, w0, e0⟩ := hEnd.cell false
      obtain ⟨M1, w1, e1⟩ := hEnd.cell true
      rw [e0, e1]
      by_cases hc : InRange p.cell 8 a
      · exact read8_write64_eq _ _ _ _ _ hc
      have nGW : ∀ b, ¬ GW p (glueSealShape p) (s b) a := by
        intro b
        rintro (h | ⟨x, hx, hin⟩)
        · refine ha (Or.inr (Or.inr (Or.inl ?_)))
          have h' : stackBelow p.stackLo (s b).sp a := h
          rwa [G.sp0 b, ← G.sp0 false] at h'
        · rcases List.mem_append.mp hx with hx | hx
          · exact ha (Or.inr (Or.inl ⟨x, hx, hin⟩))
          · simp only [glueSealShape, List.map_cons, List.map_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hx
            subst hx
            exact hc hin
      have off : ∀ (b : Bool) (M : Memory), Wrote (GW p (glueSealShape p) (s b)) (s b).mem M →
          (M.write64 p.cell (BitVec.ofNat 64 p.tagLen)).read8 a = (s b).mem.read8 a := by
        intro b M w
        rw [(Wrote.w64 (A := fun x => InRange p.cell 8 x) (BitVec.ofNat 64 p.tagLen)
          (a := p.cell)
          (fun i hi => show InRange p.cell 8 (p.cell + BitVec.ofNat 64 i) from
            inBuf_add (x := cellBuf p.cell) hcb hi) (w.rwN (hcR b))).rd a hc]
        exact w.rd a (nGW b)
      rw [off false M0 w0, off true M1 w1]
      exact lmem a hs
  · -- the caller's frame is untouched
    intro b a h1 h2
    rw [G.tspn b] at h1
    rw [G.spn b] at h2
    rw [hFin.mem b]
    refine ⟨hGE.top b a ⟨by omega, by omega⟩ (fun h => by unfold InRange at h; omega),
      ((hGE.mem b).perm a).trans ((G.mem b).perm a).symm,
      ((hGE.mem b).vm a).trans ((G.mem b).vm a).symm⟩
  · -- the method's postcondition, for any return state agreeing with `V`
    intro b X hXm hXo hXt hret
    have hq : Quiet (GW p (glueSealShape p) (s b)) (s b) X :=
      ⟨fun a ha => by
        rw [hXm, hFin.mem b]; exact ⟨(hGE.mem b).perm a, (hGE.mem b).vm a, (hGE.mem b).rd a ha⟩,
       fun a _ => by rw [hXm, hFin.mem b]; exact ⟨(hGE.mem b).perm a, (hGE.mem b).vm a⟩,
       by rw [hXo, hFin.os b, hGE.os b], by rw [hXt, hFin.tp b, hGE.tp b]⟩
    have hAP := apiPost_quiet hH hErr (hA b) hq hret
    exact ⟨hAP.1, objKept_quiet hH (hA b) (hGl b).1 hq, hAP.2⟩
  · obtain ⟨M, -, hM⟩ := hEnd.cell b
    rw [hFin.mem b, hM, readLe_write64_same, BitVec.toNat_ofNat]
    omega

end XQ791.GSeal.Asm1
end

section
-- module Solutions.XClr.XQ791.XSealPro
/-!
# q791 XChaCha20 seal: the wrapper's prologue and the nonce-length branch

```
0x1004878  sub  sp, sp, #0xb0
0x100487c  cmp  x7, #0x18
0x1004880  stp  x29, x30, [sp, #0x50]
0x1004884  add  x29, sp, #0x50
0x1004888  str  x27, [sp, #0x60]
0x100488c  stp  x26, x25, [sp, #0x70]
0x1004890  stp  x24, x23, [sp, #0x80]
0x1004894  stp  x22, x21, [sp, #0x90]
0x1004898  stp  x20, x19, [sp, #0xa0]
0x100489c  b.ne 0x1004910
0x1004910  nop; adr x3, 0x10002c6; mov w0, #30; mov w1, wzr; mov w2, #121; mov w4, #244
0x1004928  bl   ERR_put_error
```

`b2` is the static's frame base: the method's entry `sp` is `b2 + 272`, the wrapper's `sp` after
`sub sp, sp, #0xb0` is `b2 + 96`, its saved registers lie at `b2 + 176` … `b2 + 272`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace XQ791.XSeal

open XQ789 XQ789.SealErr XQ789.SealErr2

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 4000000 in
theorem xprologue {k : State → State} (s : Bool → State) (lo b2 : BitVec 64) (nl : Nat)
    (Q : (Bool → State) → Prop)
    (hg : Good s) (hil : ∀ b, ImageLoaded (s b))
    (hpc : ∀ b, (s b).pc = 0x1004878#64) (hsp : ∀ b, (s b).sp = b2 + BitVec.ofNat 64 272)
    (hra : ∀ b, (s b).regs.read 30 = 0x1005660#64)
    (hal : b2.toNat % 16 = 0) (hlo : lo.toNat ≤ b2.toNat) (h48 : b2.toNat + 272 < 2 ^ 64)
    (hstk : ∀ b a, stackBelow lo (b2 + BitVec.ofNat 64 272) a → IsRw (s b).mem a)
    (hstkI : ∀ a, stackBelow lo (b2 + BitVec.ofNat 64 272) a → ¬ InImage a)
    (hx7 : ∀ b, (s b).regs.read 7#5 = BitVec.ofNat 64 nl)
    (hcont : ∀ U : Bool → State, XPro s lo b2 nl 0x100489c#64 U → Reach k s U Q) :
    Reach k s s Q := by
  have hA := hstkI
  have rw' : ∀ b (o n : Nat), o + n ≤ 272 → RwN (s b).mem (b2 + BitVec.ofNat 64 o) n :=
    fun b o n h => rwN_frame lo b2 272 o n h hlo h48 (hstk b)
  have ins : ∀ (o : Nat), o + 8 ≤ 272 →
      InSet (stackBelow lo (b2 + BitVec.ofNat 64 272)) (b2 + BitVec.ofNat 64 o) 8 :=
    fun o h => inSet_frame lo b2 272 o 8 h hlo h48
  have al96 : ((b2 + BitVec.ofNat 64 96) &&& 0xf#64 == 0#64) = true :=
    aligned_of _ (by rw [toNat_add_of _ _ (by omega)]; omega)
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005660#64 → ∀ b, pc ≠ (s b).regs.read 30 :=
    fun pc h b => by rw [hra b]; exact h
  have spo : ∀ b (o : Nat), o ≤ 272 → (b2 + BitVec.ofNat 64 o).toNat ≤ (s b).sp.toNat := by
    intro b o h; rw [hsp b, toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega)]; omega
  have w0 : ∀ b, Wrote (stackBelow lo (b2 + BitVec.ofNat 64 272)) (s b).mem (s b).mem :=
    fun b => Wrote.refl _ _
  have g1 : ∀ b (W : Memory), Wrote (stackBelow lo (b2 + BitVec.ofNat 64 272)) (s b).mem W →
      Code W := fun b W w => code_wrote (hg b).1 w hA
  -- sub sp, sp, #0xb0
  refine stepA 0x1004878#64 14456 (.addSubImm .W64 .SUB .sp .sp 0x0b0#12 false)
    (fun _ t => { t with sp := b2 + BitVec.ofNat 64 96, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg hpc
    (hne _ (by decide)) (fun b => ?_) ?_ (hspf := fun b _ => spo b 96 (by omega))
  · rw [exec_subsp, hsp b, show (0x0b0#12).zeroExtend 64 = BitVec.ofNat 64 176 from rfl]
    congr 1; bv_omega
  -- cmp x7, #0x18
  refine stepA 0x100487c#64 14460 (.addSubImm .W64 .SUBS .xzr (.gpr 7#5) 0x018#12 false)
    (fun _ t => { t with pstate := (AddWithCarry64 (BitVec.ofNat 64 nl)
      (~~~((0x018#12).zeroExtend 64)) true).snd, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl) hg
    (fun b => by show (s b).pc + 4#64 = _; rw [hpc b]; rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
  · rw [exec_cmpi _ _ _ rfl]; dsimp only; rw [hx7 b]
  -- stp x29, x30, [sp, #0x50]
  refine stepStp 0x1004880#64 14464 (.gpr 29#5) (.gpr 30#5) (.Offset .sp 0x50#64)
    (b2 + BitVec.ofNat 64 176) (fun b => (s b).regs.read 29#5) (fun b => (s b).regs.read 30#5)
    rfl rfl (by decide) (by decide) (fun b => hg b)
    (fun b => by show (s b).pc + 4#64 + 4#64 = _; rw [hpc b]; rfl)
    (hne _ (by decide)) (fun b => al96) (fun b => by
      show (b2 + BitVec.ofNat 64 96 + BitVec.ofNat 64 80, none) = _; rw [nfk])
    (fun b => rw' b 176 8 (by omega)) (fun b => by rw [nf8]; exact rw' b 184 8 (by omega))
    (fun _ => rfl) (fun _ => rfl) ?_
  simp only [nf8, Nat.reduceAdd]
  have w1 := fun b => ((w0 b).then64 ((s b).regs.read 29#5) (ins 176 (by omega))
    (rw' b 176 8 (by omega))).then64 ((s b).regs.read 30#5) (ins 184 (by omega))
    (rw' b 184 8 (by omega))
  -- add x29, sp, #0x50
  refine stepA 0x1004884#64 14468 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0x050#12 false)
    (fun _ t => { t with regs := t.regs.write 29#5 (b2 + BitVec.ofNat 64 176), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨g1 b _ (w1 b), (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => ?_) ?_
  · rw [exec_addfromsp _ _ _ rfl]
    dsimp only
    rw [show (0x050#12).zeroExtend 64 = BitVec.ofNat 64 80 from rfl, nfk]
  -- str x27, [sp, #0x60]
  refine stepStr 0x1004888#64 14472 .X64 (.gpr 27#5) (.Offset .sp 0x60#64)
    (b2 + BitVec.ofNat 64 192) (fun b => (s b).regs.read 27#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w1 b), (hg b).2.1, (hg b).2.2⟩)
    (fun _ => rfl) (hne _ (by decide)) (fun b => al96) (fun b => by
      show (b2 + BitVec.ofNat 64 96 + BitVec.ofNat 64 96, none) = _; rw [nfk])
    (fun b => (w1 b).rwN (rw' b 192 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte])
    ?_
  dsimp only [Mem.writeSized]
  have w2 := fun b => (w1 b).then64 ((s b).regs.read 27#5) (ins 192 (by omega))
    (rw' b 192 8 (by omega))
  -- stp x26, x25, [sp, #0x70]
  refine stepStp 0x100488c#64 14476 (.gpr 26#5) (.gpr 25#5) (.Offset .sp 0x70#64)
    (b2 + BitVec.ofNat 64 208) (fun b => (s b).regs.read 26#5) (fun b => (s b).regs.read 25#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w2 b), (hg b).2.1, (hg b).2.2⟩)
    (fun _ => rfl)
    (hne _ (by decide)) (fun b => al96) (fun b => by
      show (b2 + BitVec.ofNat 64 96 + BitVec.ofNat 64 112, none) = _; rw [nfk])
    (fun b => (w2 b).rwN (rw' b 208 8 (by omega)))
    (fun b => by rw [nf8]; exact (w2 b).rwN (rw' b 216 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte])
    ?_
  simp only [nf8, Nat.reduceAdd]
  have w3 := fun b => ((w2 b).then64 ((s b).regs.read 26#5) (ins 208 (by omega))
    (rw' b 208 8 (by omega))).then64 ((s b).regs.read 25#5) (ins 216 (by omega))
    (rw' b 216 8 (by omega))
  -- stp x24, x23, [sp, #0x80]
  refine stepStp 0x1004890#64 14480 (.gpr 24#5) (.gpr 23#5) (.Offset .sp 0x80#64)
    (b2 + BitVec.ofNat 64 224) (fun b => (s b).regs.read 24#5) (fun b => (s b).regs.read 23#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w3 b), (hg b).2.1, (hg b).2.2⟩)
    (fun _ => rfl)
    (hne _ (by decide)) (fun b => al96) (fun b => by
      show (b2 + BitVec.ofNat 64 96 + BitVec.ofNat 64 128, none) = _; rw [nfk])
    (fun b => (w3 b).rwN (rw' b 224 8 (by omega)))
    (fun b => by rw [nf8]; exact (w3 b).rwN (rw' b 232 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte])
    ?_
  simp only [nf8, Nat.reduceAdd]
  have w4 := fun b => ((w3 b).then64 ((s b).regs.read 24#5) (ins 224 (by omega))
    (rw' b 224 8 (by omega))).then64 ((s b).regs.read 23#5) (ins 232 (by omega))
    (rw' b 232 8 (by omega))
  -- stp x22, x21, [sp, #0x90]
  refine stepStp 0x1004894#64 14484 (.gpr 22#5) (.gpr 21#5) (.Offset .sp 0x90#64)
    (b2 + BitVec.ofNat 64 240) (fun b => (s b).regs.read 22#5) (fun b => (s b).regs.read 21#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w4 b), (hg b).2.1, (hg b).2.2⟩)
    (fun _ => rfl)
    (hne _ (by decide)) (fun b => al96) (fun b => by
      show (b2 + BitVec.ofNat 64 96 + BitVec.ofNat 64 144, none) = _; rw [nfk])
    (fun b => (w4 b).rwN (rw' b 240 8 (by omega)))
    (fun b => by rw [nf8]; exact (w4 b).rwN (rw' b 248 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte])
    ?_
  simp only [nf8, Nat.reduceAdd]
  have w5 := fun b => ((w4 b).then64 ((s b).regs.read 22#5) (ins 240 (by omega))
    (rw' b 240 8 (by omega))).then64 ((s b).regs.read 21#5) (ins 248 (by omega))
    (rw' b 248 8 (by omega))
  -- stp x20, x19, [sp, #0xa0]
  refine stepStp 0x1004898#64 14488 (.gpr 20#5) (.gpr 19#5) (.Offset .sp 0xa0#64)
    (b2 + BitVec.ofNat 64 256) (fun b => (s b).regs.read 20#5) (fun b => (s b).regs.read 19#5)
    rfl rfl (by decide) (by decide) (fun b => ⟨g1 b _ (w5 b), (hg b).2.1, (hg b).2.2⟩)
    (fun _ => rfl)
    (hne _ (by decide)) (fun b => al96) (fun b => by
      show (b2 + BitVec.ofNat 64 96 + BitVec.ofNat 64 160, none) = _; rw [nfk])
    (fun b => (w5 b).rwN (rw' b 256 8 (by omega)))
    (fun b => by rw [nf8]; exact (w5 b).rwN (rw' b 264 8 (by omega)))
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte])
    (fun b => by simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte])
    ?_
  simp only [nf8, Nat.reduceAdd]
  have w6 := fun b => ((w5 b).then64 ((s b).regs.read 20#5) (ins 256 (by omega))
    (rw' b 256 8 (by omega))).then64 ((s b).regs.read 19#5) (ins 264 (by omega))
    (rw' b 264 8 (by omega))
  refine hcont _ ⟨fun b => ⟨g1 b _ (w6 b), (hg b).2.1, (hg b).2.2⟩,
    fun b => imageLoaded_wrote (hil b) (w6 b) hA, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun b i hi => rd_ne _ _ _ _ hi, fun b => rd_same _ _ _, fun _ => rfl, w6, fun b => ?_⟩
  constructor <;> simp (disch := omega) only [r64w64, read64_write64_same]

theorem eq24_false :
    ConditionHolds .NE (AddWithCarry64 (BitVec.ofNat 64 24) (~~~((0x018#12).zeroExtend 64)) true).snd
      = false := by
  decide

set_option maxHeartbeats 1000000 in
/-- `nl = 24`: `b.ne` falls through to 0x10048a0. -/
theorem xpro_eq {k : State → State} {s : Bool → State} {lo b2 : BitVec 64}
    {Q : (Bool → State) → Prop} {U : Bool → State} (hU : XPro s lo b2 24 0x100489c#64 U)
    (hra : ∀ b, (s b).regs.read 30 = 0x1005660#64)
    (hcont : ∀ V : Bool → State, XPro s lo b2 24 0x10048a0#64 V → Reach k s V Q) :
    Reach k s U Q := by
  refine stepA 0x100489c#64 14492 (.bCond .NE 0x74#64)
    (fun _ t => { t with pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hU.good hU.pc (fun b => by rw [hra b]; decide) (fun b => ?_) ?_
  · rw [exec_bcond, hU.flags b, eq24_false]; rfl
  exact hcont _ ⟨hU.good, hU.il, fun b => by show (U b).pc + 4#64 = _; rw [hU.pc b]; rfl,
    hU.sp, hU.st, hU.dit, hU.tp, hU.fpsr, hU.excl, hU.os, hU.vregs, hU.regs, hU.x29, hU.flags,
    hU.mem, hU.slot⟩

end XQ791.XSeal
end

section
-- module Solutions.XClr.XQ791.XSealJoin
/-!
# q791 XChaCha20 seal: from the join 0x1004930 to the method's return, and the stop obligations

```
0x1004930  ldp  x20, x19, [sp, #0xa0]
0x1004934  ldr  x27, [sp, #0x60]
0x1004938  ldp  x22, x21, [sp, #0x90]
0x100493c  ldp  x24, x23, [sp, #0x80]
0x1004940  ldp  x26, x25, [sp, #0x70]
0x1004944  ldp  x29, x30, [sp, #0x50]
0x1004948  add  sp, sp, #0xb0
0x100494c  ret
```

Both paths of the method reach 0x1004930 with `w0` set: the static's return (`b 0x1004930` at
0x100490c) and the nonce-length error (`mov w0, wzr` at 0x100492c). `WOut` is what they bring;
`xjoin` runs the epilogue and discharges `XQ789.SealErrQ`.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace XQ791.XSeal

open XQ789 XQ789.SealErr XQ789.SealErr2 XQ791.GSeal XQ791.SealAsm1

attribute [local irreducible] Mem.write64 Mem.read64 in
set_option maxHeartbeats 4000000 in
theorem xepilogue {k : State → State} (s V : Bool → State) (b2 : BitVec 64)
    (Q : (Bool → State) → Prop)
    (hgV : Good V) (hpcV : ∀ b, (V b).pc = 0x1004930#64)
    (hspV : ∀ b, (V b).sp = b2 + BitVec.ofNat 64 96)
    (h28 : ∀ b, (V b).regs.read 28#5 = (s b).regs.read 28#5)
    (hsl : ∀ b, XWSlots (s b) b2 (V b).mem)
    (rw' : ∀ b (o : Nat), 176 ≤ o → o + 8 ≤ 272 → RwN (V b).mem (b2 + BitVec.ofNat 64 o) 8)
    (hsp : ∀ b, (s b).sp = b2 + BitVec.ofNat 64 272)
    (hra : ∀ b, (s b).regs.read 30 = 0x1005660#64)
    (hal : b2.toNat % 16 = 0) (h48 : b2.toNat + 272 < 2 ^ 64)
    (hQ : ∀ S', XFin s V S' → Q S') :
    Reach k s V Q := by
  have al : ∀ b, ((V b).sp &&& 0xf#64 == 0#64) = true := fun b => by
    rw [hspV b]; exact aligned_of _ (by rw [toNat_add_of _ _ (by omega)]; omega)
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005660#64 → ∀ b, pc ≠ (s b).regs.read 30 :=
    fun pc h b => by rw [hra b]; exact h
  have spo : ∀ b (o : Nat), o ≤ 272 → (b2 + BitVec.ofNat 64 o).toNat ≤ (s b).sp.toNat := by
    intro b o h; rw [hsp b, toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega)]; omega
  -- ldp x20, x19, [sp, #0xa0]
  refine stepLdp 0x1004930#64 14640 20#5 19#5 (.Offset .sp 0xa0#64) (b2 + BitVec.ofNat 64 256)
    (fun b => (s b).regs.read 20#5) (fun b => (s b).regs.read 19#5)
    rfl rfl (by decide) (by decide) rfl rfl hgV hpcV (hne _ (by decide)) al
    (fun b => by show ((V b).sp + BitVec.ofNat 64 160, none) = _; rw [hspV b, nfk])
    (fun b => rw' b 256 (by omega) (by omega))
    (fun b => by rw [nf8]; exact rw' b 264 (by omega) (by omega))
    (fun b => (hsl b).o256) (fun b => by rw [nf8]; exact (hsl b).o264) ?_
  -- ldr x27, [sp, #0x60]
  refine stepLdrR 0x1004934#64 14644 27#5 (.Offset .sp 0x60#64) (b2 + BitVec.ofNat 64 192)
    (fun b => (s b).regs.read 27#5) rfl rfl (by decide) (by decide) rfl hgV (fun _ => rfl)
    (hne _ (by decide)) al
    (fun b => by show ((V b).sp + BitVec.ofNat 64 96, none) = _; rw [hspV b, nfk])
    (fun b => canRead_rw (rw' b 192 (by omega) (by omega))) (fun b => (hsl b).o192) ?_
  refine stepLdp 0x1004938#64 14648 22#5 21#5 (.Offset .sp 0x90#64) (b2 + BitVec.ofNat 64 240)
    (fun b => (s b).regs.read 22#5) (fun b => (s b).regs.read 21#5)
    rfl rfl (by decide) (by decide) rfl rfl hgV (fun _ => rfl) (hne _ (by decide)) al
    (fun b => by show ((V b).sp + BitVec.ofNat 64 144, none) = _; rw [hspV b, nfk])
    (fun b => rw' b 240 (by omega) (by omega))
    (fun b => by rw [nf8]; exact rw' b 248 (by omega) (by omega))
    (fun b => (hsl b).o240) (fun b => by rw [nf8]; exact (hsl b).o248) ?_
  refine stepLdp 0x100493c#64 14652 24#5 23#5 (.Offset .sp 0x80#64) (b2 + BitVec.ofNat 64 224)
    (fun b => (s b).regs.read 24#5) (fun b => (s b).regs.read 23#5)
    rfl rfl (by decide) (by decide) rfl rfl hgV (fun _ => rfl) (hne _ (by decide)) al
    (fun b => by show ((V b).sp + BitVec.ofNat 64 128, none) = _; rw [hspV b, nfk])
    (fun b => rw' b 224 (by omega) (by omega))
    (fun b => by rw [nf8]; exact rw' b 232 (by omega) (by omega))
    (fun b => (hsl b).o224) (fun b => by rw [nf8]; exact (hsl b).o232) ?_
  refine stepLdp 0x1004940#64 14656 26#5 25#5 (.Offset .sp 0x70#64) (b2 + BitVec.ofNat 64 208)
    (fun b => (s b).regs.read 26#5) (fun b => (s b).regs.read 25#5)
    rfl rfl (by decide) (by decide) rfl rfl hgV (fun _ => rfl) (hne _ (by decide)) al
    (fun b => by show ((V b).sp + BitVec.ofNat 64 112, none) = _; rw [hspV b, nfk])
    (fun b => rw' b 208 (by omega) (by omega))
    (fun b => by rw [nf8]; exact rw' b 216 (by omega) (by omega))
    (fun b => (hsl b).o208) (fun b => by rw [nf8]; exact (hsl b).o216) ?_
  refine stepLdp 0x1004944#64 14660 29#5 30#5 (.Offset .sp 0x50#64) (b2 + BitVec.ofNat 64 176)
    (fun b => (s b).regs.read 29#5) (fun b => (s b).regs.read 30#5)
    rfl rfl (by decide) (by decide) rfl rfl hgV (fun _ => rfl) (hne _ (by decide)) al
    (fun b => by show ((V b).sp + BitVec.ofNat 64 80, none) = _; rw [hspV b, nfk])
    (fun b => rw' b 176 (by omega) (by omega))
    (fun b => by rw [nf8]; exact rw' b 184 (by omega) (by omega))
    (fun b => (hsl b).o176) (fun b => by rw [nf8]; exact (hsl b).o184) ?_
  -- add sp, sp, #0xb0
  refine stepA 0x1004948#64 14664 (.addSubImm .W64 .ADD .sp .sp 0x0b0#12 false)
    (fun _ t => { t with sp := b2 + BitVec.ofNat 64 272, pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hgV (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) ?_
    (hspf := fun b _ => spo b 272 (by omega))
  · rw [exec_addsp]
    dsimp only
    rw [hspV b, show (0x0b0#12).zeroExtend 64 = BitVec.ofNat 64 176 from rfl, nfk]
  -- ret
  refine stepA 0x100494c#64 14668 (.ret (.gpr 30#5))
    (fun _ t => { t with pc := t.regs.read 30#5 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hgV (fun _ => rfl) (hne _ (by decide)) (fun b => exec_ret _) ?_
  refine Reach.done (fun b => Or.inl ⟨(hgV b).2.1, ?_, (hsp b).symm⟩) (hQ _ ⟨fun _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun b => (hsp b).symm, ?_, ?_, ?_, ?_⟩)
  · dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]; rfl
  · intro b; dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  · intro b i h1 h2
    have : i = 19#5 ∨ i = 20#5 ∨ i = 21#5 ∨ i = 22#5 ∨ i = 23#5 ∨ i = 24#5 ∨ i = 25#5 ∨
        i = 26#5 ∨ i = 27#5 ∨ i = 28#5 ∨ i = 29#5 ∨ i = 30#5 := by bv_omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp (config := { decide := true }) only [rd_write, ↓reduceIte, h28]

end XQ791.XSeal
end

section
-- module Solutions.XClr.XQ791.XSealErrN
/-!
# q791 XChaCha20 seal, nonce-length error path (`xseal_err_nonce`)

From the prologue (`xprologue`) the two runs take `b.ne 0x1004910` on the public `nonce_len ≠ 24`,
set up `ERR_put_error(30, 0, 121, file, 244)`, call it at 0x1004928 (`reach_call` with
`XClr.ErrF.put`), set `w0 = 0` at 0x100492c and reach the join 0x1004930 (`WOut`), from which `xjoin`
returns. The verdict `glueSealOk` is false for a nonce that is not 24 bytes long. A copy of
`XQ791.XOpenErr.xopen_err_nonce` with the seal frame (176 bytes, `x27` saved) and the join.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace XQ791.XSeal

open XQ789 XQ789.SealErr XQ789.SealErr2 XQ791.GSeal XQ791.SealAsm1

theorem returnSites_xseal : returnSites (glueSealAddr .xchacha) = [0x1005660#64] := by
  decide +kernel

theorem ra_xseal {x : BitVec 64} (h : x ∈ returnSites (glueSealAddr .xchacha)) :
    x = 0x1005660#64 := by
  rw [returnSites_xseal] at h
  simpa using h

theorem xhyp {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} (hH : XClr.HeapLF prog HInv)
    (hpre : ∀ b, XQ791.XSealPre HInv EInv env p (s b)) (hlow : LowEq p.sec (s false) (s true)) :
    XHyp HInv EInv env p s ((s false).sp - 272#64) := by
  have hF := fun b => api_facts hH (hpre b).2.2.2.2.1 (hpre b).2.2.2.2.2.2
  obtain ⟨b2, hb2⟩ : ∃ b2, b2 = (s false).sp - 272#64 := ⟨_, rfl⟩
  rw [← hb2]
  have hspf := (hF false).2.2.2.2.2.1
  have hsp48 := (hF false).2.2.2.2.2.2.1
  have hsp : ∀ b, (s b).sp = b2 + BitVec.ofNat 64 272 := by
    intro b
    have e : (s false).sp = b2 + BitVec.ofNat 64 272 := by subst hb2; bv_omega
    cases b
    · exact e
    · exact hlow.2.2.2.2.2.2.2.1.symm.trans e
  have hb2n : b2.toNat + 272 = (s false).sp.toNat := by
    rw [hsp false, toNat_add_of _ _ (by subst hb2; bv_omega)]
  refine ⟨fun b => (hpre b).1, fun b => (hpre b).2.1, fun b => ra_xseal (hpre b).2.2.2.1,
    fun b => (hpre b).2.2.2.2.1, (hpre false).2.2.2.2.2.1, fun b => (hpre b).2.2.2.2.2.2, hsp,
    by have := (hpre false).2.2.1; omega, by omega, by omega, fun b a ha => ?_⟩
  rw [← hsp b] at ha; exact (hF b).2.2.2.2.2.2.2.1 a ha

end XQ791.XSeal
end

section
-- module Solutions.XClr.XQ791.XSealSet
/-!
# q791 XChaCha20 seal: from the fall-through 0x10048a0 to `bl CRYPTO_hchacha20`

```
0x10048a0  mov  x19, x0
0x10048a4  ldp  x26, x25, [x29, #0x60]     ; the stack arguments (AD array, AD count)
0x10048a8  sub  x0, x29, #0x20             ; the subkey buffer sp + 0x30
0x10048ac  mov  x20, x1
0x10048b0  add  x1, x19, #0x8              ; the context's key
0x10048b4  mov  x21, x2
0x10048b8  mov  x2, x6                     ; the 24-byte nonce
0x10048bc  mov  x22, x5
0x10048c0  mov  x23, x4
0x10048c4  mov  x24, x3
0x10048c8  mov  x27, x6
0x10048cc  bl   CRYPTO_hchacha20
```
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace XQ791.XSeal

open XQ789 XQ789.SealErr XQ789.SealErr2 XQ791.GSeal XQ791.SealAsm1

theorem isReadable_of_rw {m : Memory} {a : BitVec 64} (h : IsRw m a) : IsReadable m a :=
  ⟨⟨_, h.1, rfl⟩, h.2⟩

theorem exec_subi' (s : State) (d n : BitVec 5) (imm : BitVec 12) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .SUB (.gpr d) (.gpr n) imm false) s
      = { s with regs := s.regs.write d (s.regs.read n - imm.zeroExtend 64), pc := s.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, addWC_sub]

set_option maxHeartbeats 4000000 in
theorem xsetup {k : State → State} {s : Bool → State} {lo b2 q : BitVec 64}
    {Q : (Bool → State) → Prop} {U : Bool → State} (hU : XPro s lo b2 24 0x10048a0#64 U)
    (hra : ∀ b, (s b).regs.read 30 = 0x1005660#64) (h48 : b2.toNat + 272 + 16 < 2 ^ 64)
    (hq0 : ∀ b, (s b).regs.read 0#5 = q)
    (hargs : ∀ b i, i < 16 → IsReadable (s b).mem (b2 + BitVec.ofNat 64 (272 + i)))
    (hcont : ∀ V : Bool → State, XH s lo b2 q V → Reach k s V Q) :
    Reach k s U Q := by
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005660#64 → ∀ b, pc ≠ (s b).regs.read 30 :=
    fun pc h b => by rw [hra b]; exact h
  have hg := hU.good
  -- mov x19, x0
  refine stepA 0x10048a0#64 14496 (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 0#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 19#5 (t.regs.read 0#5), pc := 0x10048a4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hg hU.pc (hne _ (by decide)) (fun b => ?_) ?_
  · rw [exec_movr _ _ _ rfl rfl, hU.pc b]; rfl
  -- ldp x26, x25, [x29, #0x60]
  have rd1 : ∀ b (o : Nat), o + 8 ≤ 16 →
      (U b).mem.canRead (b2 + BitVec.ofNat 64 (272 + o)) 8 = true := by
    intro b o ho
    refine canRead_r fun i hi => ?_
    rw [nfk, Nat.add_assoc]
    exact isReadable_congr ⟨(hU.mem b).perm _, (hU.mem b).vm _⟩ (hargs b _ (by omega))
  have rv : ∀ b (o : Nat), o + 8 ≤ 16 → (U b).mem.read64 (b2 + BitVec.ofNat 64 (272 + o)) =
      (s b).mem.read64 (b2 + BitVec.ofNat 64 (272 + o)) := by
    intro b o ho
    refine read64_congr (P := fun x => ¬ stackBelow lo (b2 + BitVec.ofNat 64 272) x)
      (fun x hx => (hU.mem b).rd x hx) _ (fun i hi => ?_)
    unfold stackBelow
    rw [nfk, toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega)]
    omega
  refine stepLdpR 0x10048a4#64 14500 26#5 25#5 (.Offset (.gpr 29#5) 0x60#64)
    (b2 + BitVec.ofNat 64 272)
    (fun b => (s b).mem.read64 (b2 + BitVec.ofNat 64 272))
    (fun b => (s b).mem.read64 (b2 + BitVec.ofNat 64 280))
    rfl rfl (by decide) (by decide) rfl rfl hg (fun _ => rfl)
    (hne _ (by decide)) (fun _ => rfl) (fun b => ?_) (fun b => rd1 b 0 (by omega))
    (fun b => by rw [nf8]; exact rd1 b 8 (by omega)) (fun b => rv b 0 (by omega))
    (fun b => by rw [nf8]; exact rv b 8 (by omega)) ?_
  · simp (config := { decide := true }) only [evalAddrMode, CpuState.readReg64, rd_write,
      ↓reduceIte]
    rw [hU.x29 b]
    show (b2 + BitVec.ofNat 64 176 + BitVec.ofNat 64 96, none) = _
    rw [nfk]
  -- sub x0, x29, #0x20
  refine stepA 0x10048a8#64 14504 (.addSubImm .W64 .SUB (.gpr 0#5) (.gpr 29#5) 0x020#12 false)
    (fun _ t => { t with regs := t.regs.write 0#5 (b2 + BitVec.ofNat 64 144), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hg (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) ?_
  · rw [exec_subi' _ _ _ _ rfl rfl]
    simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    rw [hU.x29 b, show (0x020#12).zeroExtend 64 = BitVec.ofNat 64 32 from rfl,
      show b2 + BitVec.ofNat 64 176 - BitVec.ofNat 64 32 = b2 + BitVec.ofNat 64 144 by bv_omega]
  refine stepA 0x10048ac#64 14508 (.logicalShift .W64 .ORR (.gpr 20#5) .xzr (.gpr 1#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 20#5 (t.regs.read 1#5), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hg (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movr _ _ _ rfl rfl) ?_
  refine stepA 0x10048b0#64 14512 (.addSubImm .W64 .ADD (.gpr 1#5) (.gpr 19#5) 0x008#12 false)
    (fun _ t => { t with regs := t.regs.write 1#5 (t.regs.read 19#5 + (0x008#12).zeroExtend 64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hg (fun _ => rfl) (hne _ (by decide)) (fun b => exec_addi _ _ _ _ rfl rfl) ?_
  refine stepA 0x10048b4#64 14516 (.logicalShift .W64 .ORR (.gpr 21#5) .xzr (.gpr 2#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 21#5 (t.regs.read 2#5), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hg (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movr _ _ _ rfl rfl) ?_
  refine stepA 0x10048b8#64 14520 (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 6#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 2#5 (t.regs.read 6#5), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hg (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movr _ _ _ rfl rfl) ?_
  refine stepA 0x10048bc#64 14524 (.logicalShift .W64 .ORR (.gpr 22#5) .xzr (.gpr 5#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 22#5 (t.regs.read 5#5), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hg (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movr _ _ _ rfl rfl) ?_
  refine stepA 0x10048c0#64 14528 (.logicalShift .W64 .ORR (.gpr 23#5) .xzr (.gpr 4#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 23#5 (t.regs.read 4#5), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hg (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movr _ _ _ rfl rfl) ?_
  refine stepA 0x10048c4#64 14532 (.logicalShift .W64 .ORR (.gpr 24#5) .xzr (.gpr 3#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 24#5 (t.regs.read 3#5), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hg (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movr _ _ _ rfl rfl) ?_
  refine stepA 0x10048c8#64 14536 (.logicalShift .W64 .ORR (.gpr 27#5) .xzr (.gpr 6#5) .LSL 0)
    (fun _ t => { t with regs := t.regs.write 27#5 (t.regs.read 6#5), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hg (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movr _ _ _ rfl rfl) ?_
  refine stepA 0x10048cc#64 14540 (.bl 0x14c#64)
    (fun _ t => { t with regs := t.regs.write 30#5 (t.pc + 4#64), pc := t.pc + 0x14c#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hg (fun _ => rfl) (hne _ (by decide)) (fun b => exec_bl _ _) ?_
  have r : ∀ b (i : BitVec 5), i ≠ 29#5 → (U b).regs.read i = (s b).regs.read i := hU.regs
  refine hcont _ ⟨hg, hU.il, fun _ => rfl, hU.sp, hU.st, hU.dit, hU.tp, hU.fpsr, hU.excl, hU.os,
    hU.vregs, hU.mem, hU.slot, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals intro b; dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  all_goals first
    | rfl
    | exact r b _ (by decide)
    | exact (r b _ (by decide)).trans (hq0 b)
    | (rw [r b _ (by decide), hq0 b]; rfl)
    | exact hU.x29 b

end XQ791.XSeal
end

section
-- module Solutions.XClr.XQ791.XSealHC
/-!
# q791 XChaCha20 seal: the call `CRYPTO_hchacha20(sp + 0x30, ctx + 8, nonce)` in lockstep

`ChachaPolyCt.hchachaOk` (M10, a `PlainCall`) taken with every memory byte, every register but
`x0`–`x2` and `x30`, the flags and the SIMD registers secret (`SealAsm1.callSec`). Its
preconditions: the subkey buffer `[b2 + 144, b2 + 176)` lies in the stack below the method's entry
`sp` (writable, off the image), the key (the context's bytes 8–40) and the nonce's first 16 bytes
are readable and outside that stack (`not_gw_ctx`, `buf_ns`), so the three buffers are disjoint.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace XQ791.XSeal

open XQ789 XQ789.SealErr XQ789.SealErr2 XQ791.GSeal XQ791.SealAsm1

theorem returnSites_hchacha : (0x10048d0#64 : BitVec 64) ∈ returnSites hchachaAddr := by
  decide +kernel

theorem xwslots_congr2 {s : State} {b2 : BitVec 64} {m m' : Memory}
    (h : XWSlots s b2 m) (hb : b2.toNat + 272 < 2 ^ 64)
    (hm : ∀ a, InRange (b2 + BitVec.ofNat 64 176) 96 a → m'.read8 a = m.read8 a) :
    XWSlots s b2 m' := by
  have r : ∀ o : Nat, 176 ≤ o → o + 8 ≤ 272 →
      m'.read64 (b2 + BitVec.ofNat 64 o) = m.read64 (b2 + BitVec.ofNat 64 o) := by
    intro o h1 h2
    refine read64_congr (P := InRange (b2 + BitVec.ofNat 64 176) 96) hm _ (fun i hi => ?_)
    rw [nfk]
    unfold InRange
    rw [toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega)]
    omega
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  exact ⟨(r 176 (by omega) (by omega)).trans h1, (r 184 (by omega) (by omega)).trans h2,
    (r 192 (by omega) (by omega)).trans h3, (r 208 (by omega) (by omega)).trans h4,
    (r 216 (by omega) (by omega)).trans h5, (r 224 (by omega) (by omega)).trans h6,
    (r 232 (by omega) (by omega)).trans h7, (r 240 (by omega) (by omega)).trans h8,
    (r 248 (by omega) (by omega)).trans h9, (r 256 (by omega) (by omega)).trans h10,
    (r 264 (by omega) (by omega)).trans h11⟩

section
variable {prog : Program} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s0 : State}

/-- The context's bytes are read-write. -/
theorem ctxObj_rw (hH : XClr.HeapLF prog HInv) (hA : ApiPre HInv EInv env p (glueSealShape p) s0)
    (hG : GluePre p s0) {a : BitVec 64} (hin : CtxObj p.q a) : IsRw s0.mem a := by
  obtain ⟨hHI, -⟩ := hA
  obtain ⟨⟨hq0, e, he, -, hine⟩, -⟩ := hG
  exact (((hH.live _ _ _ _ _ _ _ hHI).2 e he).2 _ (hine _ hin)).1

theorem ctx_q48 (hH : XClr.HeapLF prog HInv) (hA : ApiPre HInv EInv env p (glueSealShape p) s0)
    (hG : GluePre p s0) : p.q.toNat < 2 ^ 48 := by
  obtain ⟨hHI, -⟩ := hA
  obtain ⟨⟨hq0, e, he, -, hine⟩, -⟩ := hG
  have hlive := (hH.live _ _ _ _ _ _ _ hHI).2 e he
  have := hine p.q ⟨hq0, by unfold InRange; simp [ctxSize]⟩
  have := hlive.1
  unfold InRange at *
  omega

/-- A byte of the key `(q + 8, 32)` is a byte of the context. -/
theorem key_ctx (hq0 : p.q ≠ 0#64) (hq : p.q.toNat < 2 ^ 48) {a : BitVec 64}
    (ha : InBuf (p.q + 8#64, 32) a) : CtxObj p.q a := by
  refine ⟨hq0, ?_⟩
  unfold InBuf InRange at ha
  rw [show (p.q + 8#64) = p.q + BitVec.ofNat 64 8 from rfl, toNat_add_of _ _ (by omega)] at ha
  unfold InRange ctxSize
  simp only at ha
  omega

end

end XQ791.XSeal
end

section
-- module Solutions.XClr.XQ791.XSealHCall
/-!
# q791 XChaCha20 seal: `CRYPTO_hchacha20`'s precondition and the lockstep call (`xhcall`)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace XQ791.XSeal

open XQ789 XQ789.SealErr XQ789.SealErr2 XQ791.GSeal XQ791.SealAsm1

section
variable {k : State → State} {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
  {s : Bool → State} {b2 : BitVec 64}

set_option maxHeartbeats 2000000 in
theorem xh_pre (hH : XClr.HeapLF (kernelProgram k) HInv) (X : XHyp HInv EInv env p s b2)
    (hn24 : p.nonce.2 = 24) {U : Bool → State} (hU : XH s p.stackLo b2 p.q U) (b : Bool) :
    PlainPre (hArgs p b2).sec (hArgs p b2).stackLo (hShape (hArgs p b2)) (U b) ∧
      BufDisjoint ((hArgs p b2).arg.out, 32) ((hArgs p b2).arg.key, 32) ∧
      BufDisjoint ((hArgs p b2).arg.out, 32) ((hArgs p b2).arg.nonce, 16) := by
  have hA := X.api b
  have hG := X.glue b
  have hq48 := ctx_q48 hH hA hG
  have hq0 : p.q ≠ 0#64 := hG.1.1
  have hlo := X.lo
  have h48 := X.h48
  have hx6 := (args_regs hA).2.2
  have hnb := buf_bound hA (all_of_ins (nonce_in (p := p)))
  -- the three buffers
  have hout : ∀ a, InBuf (b2 + BitVec.ofNat 64 144, 32) a →
      stackBelow p.stackLo (b2 + BitVec.ofNat 64 272) a ∧
        ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 96) a := by
    intro a ha
    unfold InBuf InRange at ha
    simp only at ha
    rw [toNat_add_of _ _ (by omega)] at ha
    unfold stackBelow
    rw [toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega)]
    omega
  have hkey : ∀ a, InBuf (p.q + 8#64, 32) a → IsReadable (s b).mem a ∧
      ¬ stackBelow p.stackLo (s b).sp a := by
    intro a ha
    have hc := key_ctx hq0 hq48 ha
    exact ⟨isReadable_of_rw (ctxObj_rw hH hA hG hc),
      fun h => not_gw_ctx hH hA hG.1 hc (Or.inl h)⟩
  have hnon : ∀ a, InBuf (p.nonce.1, 16) a → IsReadable (s b).mem a ∧
      ¬ stackBelow p.stackLo (s b).sp a := by
    intro a ha
    have ha' : InBuf p.nonce a := by
      unfold InBuf InRange at ha ⊢; simp only at ha; omega
    exact ⟨buf_rd hA nonce_in ha', buf_ns hA (all_of_ins nonce_in) ha'⟩
  have hsb : ∀ a, stackBelow p.stackLo (b2 + BitVec.ofNat 64 96) a →
      stackBelow p.stackLo (s b).sp a := by
    intro a ha
    unfold stackBelow at ha ⊢
    rw [X.sp b, toNat_add_of _ _ (by omega)]
    rw [toNat_add_of _ _ (by omega)] at ha
    omega
  have hsb2 : ∀ a, stackBelow p.stackLo (b2 + BitVec.ofNat 64 272) a →
      stackBelow p.stackLo (s b).sp a := fun a ha => by rw [X.sp b]; exact ha
  refine ⟨⟨⟨fun i hi _ => ?_, fun j hj => absurd hj (by simp [hShape, hArgs]; omega)⟩, by simp [hShape],
    by simp [hShape], by simp [hShape], fun i hi h => ?_, ?_, fun x hx => ?_, fun x hx a ha => ?_,
    fun x hx a ha => ?_, fun x hx a ha h => ?_, fun x hx a ha hf => ?_, ?_⟩, ?_, ?_⟩
  · simp only [hShape, hArgs, List.length_cons, List.length_nil] at hi
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact hU.x0 b
    · exact hU.x1 b
    · exact (hU.x2 b).trans (hx6)
  · simp only [hShape] at hi
    rcases h with ⟨rfl, -⟩ | ⟨-, h⟩
    · simp at hi
    · exact h (Or.inl hi)
  · rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact absurd h (by decide)
    · exact h (Or.inr rfl)
  · simp only [hShape, hArgs, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · refine ⟨show (32 : Nat) < 2 ^ 64 by decide, ?_⟩
      show (p.q + BitVec.ofNat 64 8).toNat + 32 ≤ 2 ^ 64
      rw [toNat_add_of _ _ (by omega)]; omega
    · refine ⟨show (16 : Nat) < 2 ^ 64 by decide, by simp only; omega⟩
    · refine ⟨show (32 : Nat) < 2 ^ 64 by decide, ?_⟩
      show (b2 + BitVec.ofNat 64 144).toNat + 32 ≤ 2 ^ 64
      rw [toNat_add_of _ _ (by omega)]; omega
  · simp only [hShape, hArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact isReadable_congr ⟨(hU.mem b).perm a, (hU.mem b).vm a⟩ (hkey a ha).1
    · exact isReadable_congr ⟨(hU.mem b).perm a, (hU.mem b).vm a⟩ (hnon a ha).1
  · simp only [hShape, hArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact (hU.mem b).isRw (X.stk b a (hout a ha).1).1
  · rw [hU.sp b] at h
    simp only [hShape, hArgs, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact (hkey a ha).2 (hsb a h)
    · exact (hnon a ha).2 (hsb a h)
    · exact (hout a ha).2 h
  · simp only [hShape, hArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact (X.stk b a (hout a ha).1).2.1 (frozen_image hf)
  · refine ⟨?_, ?_, fun a ha => ?_⟩
    · show p.stackLo.toNat + 256 ≤ (U b).sp.toNat
      rw [hU.sp b, toNat_add_of _ _ (by omega)]; omega
    · show (U b).sp.toNat ≤ 2 ^ 48
      rw [hU.sp b, toNat_add_of _ _ (by omega)]; omega
    · have ha' : stackBelow p.stackLo (b2 + BitVec.ofNat 64 272) a := by
        have : stackBelow p.stackLo (b2 + BitVec.ofNat 64 96) a := by rw [← hU.sp b]; exact ha
        unfold stackBelow at this ⊢
        rw [toNat_add_of _ _ (by omega)] at this ⊢
        omega
      exact ⟨(hU.mem b).isRw (X.stk b a ha').1, (X.stk b a ha').2.1⟩
  · intro a ho hk
    exact (hkey a hk).2 (hsb2 a (hout a ho).1)
  · intro a ho hk
    exact (hnon a hk).2 (hsb2 a (hout a ho).1)

end

end XQ791.XSeal
end

section
-- module Solutions.XClr.XQ791.XSealArgs
/-!
# q791 XChaCha20 seal: from `CRYPTO_hchacha20`'s return to the static's entry

```
0x10048d0  ldr  x8, [x27, #0x10]          ; nonce[16..24)
0x10048d4  ldrb w9, [x19, #0x238]         ; the context's tag length
0x10048d8  sub  x0, x29, #0x20            ; the subkey (sp + 0x30 = b2 + 144)
0x10048dc  add  x6, sp, #0x24             ; the 12-byte nonce (b2 + 132)
0x10048e0  mov  x1, x20;  mov x2, x21;  mov x3, x24;  mov x4, x23;  mov x5, x22
0x10048f4  mov  w7, #0xc
0x10048f8  str  wzr, [sp, #0x24]
0x10048fc  stur x8, [sp, #0x28]
0x1004900  stp  x25, x9, [sp, #0x8]
0x1004904  str  x26, [sp]
0x1004908  bl   chacha20_poly1305_sealv   ; return 0x100490c
```
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace XQ791.XSeal

open XQ789 XQ789.SealErr XQ789.SealErr2 XQ791.GSeal XQ791.SealAsm1

theorem exec_movr' (s : State) (d m : BitVec 5) (v : BitVec 64) (hd : (d == 31#5) = false)
    (hm : (m == 31#5) = false) (hv : s.regs.read m = v) :
    execInstPure (.logicalShift .W64 .ORR (.gpr d) .xzr (.gpr m) .LSL 0) s
      = { s with regs := s.regs.write d v, pc := s.pc + 4#64 } := by
  rw [exec_movr _ _ _ hd hm, hv]

theorem pc_static : (0x1004904#64 + 4#64 + 0xfffffffffffff25c#64 : BitVec 64) = 0x1003b64#64 := by
  decide

attribute [local irreducible] Mem.write64 Mem.read64 Mem.write32 in
set_option maxHeartbeats 4000000 in
theorem xargs1 {k : State → State} {p : ApiArgs} {s : Bool → State} {b2 : BitVec 64} {tl : Nat}
    {Q : (Bool → State) → Prop} {Y : Bool → State} (hY : XR p s b2 Y)
    (hra : ∀ b, (s b).regs.read 30 = 0x1005660#64)
    (hn6 : ∀ b, (s b).regs.read 6#5 = p.nonce.1)
    (hnr : ∀ b, (Y b).mem.canRead (p.nonce.1 + 0x10#64) 8 = true)
    (hqrw : ∀ b, IsRw (Y b).mem (p.q + 0x238#64))
    (htl : ∀ b, ((Y b).mem.read8 (p.q + 0x238#64)).toNat = tl)
    (hcont : ∀ Z : Bool → State, XZ p s b2 tl Z → Reach k s Z Q) :
    Reach k s Y Q := by
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005660#64 → ∀ b, pc ≠ (s b).regs.read 30 :=
    fun pc h b => by rw [hra b]; exact h
  have hg := hY.good
  -- ldr x8, [x27, #0x10]
  refine stepLdrR 0x10048d0#64 14544 8#5 (.Offset (.gpr 27#5) 0x10#64) (p.nonce.1 + 0x10#64)
    (fun b => (Y b).mem.read64 (p.nonce.1 + 0x10#64)) rfl rfl (by decide) (by decide) rfl hg hY.pc
    (hne _ (by decide)) (fun _ => rfl) (fun b => ?_) hnr (fun _ => rfl) ?_
  · show ((Y b).regs.read 27#5 + 0x10#64, none) = _
    rw [hY.x27 b, hn6 b]
  -- ldrb w9, [x19, #0x238]
  refine stepLdr 0x10048d4#64 14548 .W32 .B8 9#5 (.Offset (.gpr 19#5) 0x238#64) (p.q + 0x238#64)
    (fun _ => BitVec.ofNat 64 tl) rfl rfl (by decide) (by decide) rfl hg (fun _ => rfl)
    (hne _ (by decide)) (fun _ => rfl) (fun b => ?_) (fun b => ?_) (fun b => ?_) ?_
  · simp only [evalAddrMode, CpuState.readReg64, rd_write]
    rw [if_neg (by decide), if_neg (by decide), hY.x19 b]
  · intro i hi
    have : i = 0 := by simp [MemWidth.bytes] at hi; omega
    subst this
    simpa using hqrw b
  · simp only [ldVal, Mem.readSized, Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    have := htl b
    have h8 := ((Y b).mem.read8 (p.q + 0x238#64)).isLt
    simp only [BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_ofNat] at *
    omega
  -- sub x0, x29, #0x20
  refine stepA 0x10048d8#64 14552 (.addSubImm .W64 .SUB (.gpr 0#5) (.gpr 29#5) 0x020#12 false)
    (fun _ t => { t with regs := t.regs.write 0#5 (b2 + BitVec.ofNat 64 144), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hg (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) ?_
  · rw [exec_subi' _ _ _ _ rfl rfl]
    simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    rw [hY.x29 b, show (0x020#12).zeroExtend 64 = BitVec.ofNat 64 32 from rfl,
      show b2 + BitVec.ofNat 64 176 - BitVec.ofNat 64 32 = b2 + BitVec.ofNat 64 144 by bv_omega]
  -- add x6, sp, #0x24
  refine stepA 0x10048dc#64 14556 (.addSubImm .W64 .ADD (.gpr 6#5) .sp 0x024#12 false)
    (fun _ t => { t with regs := t.regs.write 6#5 (b2 + BitVec.ofNat 64 132), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hg (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) ?_
  · rw [exec_addfromsp _ _ _ rfl]
    dsimp only
    rw [hY.sp b, show (0x024#12).zeroExtend 64 = BitVec.ofNat 64 36 from rfl, nfk]
  refine stepA 0x10048e0#64 14560 (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 20#5) .LSL 0)
    (fun b t => { t with regs := t.regs.write 1#5 ((Y b).regs.read 20#5), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hg (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movr' _ _ _ _ rfl rfl (by
      simp (config := { decide := true }) only [rd_write, ↓reduceIte])) ?_
  refine stepA 0x10048e4#64 14564 (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 21#5) .LSL 0)
    (fun b t => { t with regs := t.regs.write 2#5 ((Y b).regs.read 21#5), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hg (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movr' _ _ _ _ rfl rfl (by
      simp (config := { decide := true }) only [rd_write, ↓reduceIte])) ?_
  refine stepA 0x10048e8#64 14568 (.logicalShift .W64 .ORR (.gpr 3#5) .xzr (.gpr 24#5) .LSL 0)
    (fun b t => { t with regs := t.regs.write 3#5 ((Y b).regs.read 24#5), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hg (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movr' _ _ _ _ rfl rfl (by
      simp (config := { decide := true }) only [rd_write, ↓reduceIte])) ?_
  refine stepA 0x10048ec#64 14572 (.logicalShift .W64 .ORR (.gpr 4#5) .xzr (.gpr 23#5) .LSL 0)
    (fun b t => { t with regs := t.regs.write 4#5 ((Y b).regs.read 23#5), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hg (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movr' _ _ _ _ rfl rfl (by
      simp (config := { decide := true }) only [rd_write, ↓reduceIte])) ?_
  refine stepA 0x10048f0#64 14576 (.logicalShift .W64 .ORR (.gpr 5#5) .xzr (.gpr 22#5) .LSL 0)
    (fun b t => { t with regs := t.regs.write 5#5 ((Y b).regs.read 22#5), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hg (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movr' _ _ _ _ rfl rfl (by
      simp (config := { decide := true }) only [rd_write, ↓reduceIte])) ?_
  refine stepA 0x10048f4#64 14580 (.moveWide .W32 .MOVZ (.gpr 7#5) 0x000c#16 0)
    (fun _ t => { t with regs := t.regs.write 7#5 ((0x000c#16).zeroExtend 64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hg (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movz32 _ _ _ rfl) ?_
  refine hcont _ ⟨hg, hY.il, fun _ => rfl, hY.sp, hY.tp, hY.os, hY.fpsr, hY.excl, fun h => ?_,
    fun b i h1 h2 => hY.v8 b i h1 h2, hY.mem, hY.slot, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    exact hY.x31 h
  all_goals intro b; dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  all_goals first
    | rfl
    | exact hY.x19 b
    | exact hY.x20 b
    | exact hY.x21 b
    | exact hY.x22 b
    | exact hY.x23 b
    | exact hY.x24 b
    | exact hY.x25 b
    | exact hY.x26 b
    | exact hY.x27 b
    | exact hY.x28 b
    | exact hY.x29 b

attribute [local irreducible] Mem.write64 Mem.read64 Mem.write32 in
set_option maxHeartbeats 4000000 in
theorem xargs2 {k : State → State} {p : ApiArgs} {s : Bool → State} {b2 : BitVec 64} {tl : Nat}
    {Q : (Bool → State) → Prop} {Y : Bool → State} (hY : XZ p s b2 tl Y)
    (hra : ∀ b, (s b).regs.read 30 = 0x1005660#64)
    (hal : b2.toNat % 16 = 0) (hlo : p.stackLo.toNat ≤ b2.toNat) (h48 : b2.toNat + 272 < 2 ^ 64)
    (hstk : ∀ b a, stackBelow p.stackLo (b2 + BitVec.ofNat 64 272) a → IsRw (s b).mem a)
    (hstkI : ∀ a, stackBelow p.stackLo (b2 + BitVec.ofNat 64 272) a → ¬ InImage a)
    (hcont : ∀ T : Bool → State, XA p s b2 tl T → Reach k s T Q) :
    Reach k s Y Q := by
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005660#64 → ∀ b, pc ≠ (s b).regs.read 30 :=
    fun pc h b => by rw [hra b]; exact h
  have hg := hY.good
  have rw' : ∀ b (o n : Nat), o + n ≤ 272 → RwN (Y b).mem (b2 + BitVec.ofNat 64 o) n :=
    fun b o n h => (hY.mem b).rwN (rwN_frame p.stackLo b2 272 o n h hlo h48 (hstk b))
  have ins : ∀ (o n : Nat), o + n ≤ 272 →
      InSet (stackBelow p.stackLo (b2 + BitVec.ofNat 64 272)) (b2 + BitVec.ofNat 64 o) n :=
    fun o n h => inSet_frame p.stackLo b2 272 o n h hlo h48
  have al : ∀ b, ((Y b).sp &&& 0xf#64 == 0#64) = true := fun b => by
    rw [hY.sp b]; exact aligned_of _ (by rw [toNat_add_of _ _ (by omega)]; omega)
  -- str wzr, [sp, #0x24]
  refine stepStr 0x10048f8#64 14584 .W32 .xzr (.Offset .sp 0x24#64)
    (b2 + BitVec.ofNat 64 132) (fun _ => 0#64)
    rfl rfl (by decide) (by decide) hg hY.pc (hne _ (by decide)) al
    (fun b => ?_) (fun b => rw' b 132 4 (by omega)) (fun _ => rfl) ?_
  · show ((Y b).sp + 0x24#64, none) = _
    rw [hY.sp b]; show (b2 + BitVec.ofNat 64 96 + BitVec.ofNat 64 36, none) = _; rw [nfk]
  dsimp only [Mem.writeSized]
  have w1 := fun b => XQ791.SealAsm1.Wrote.then32 ((0#64 : BitVec 64).truncate 32)
    (Wrote.refl (stackBelow p.stackLo (b2 + BitVec.ofNat 64 272)) (Y b).mem)
    (ins 132 4 (by omega)) (rw' b 132 4 (by omega))
  -- stur x8, [sp, #0x28]
  refine stepStr 0x10048fc#64 14588 .X64 (.gpr 8#5) (.UnscaledOffset .sp 0x28#64)
    (b2 + BitVec.ofNat 64 136) (fun b => (Y b).regs.read 8#5)
    rfl rfl (by decide) (by decide)
    (fun b => ⟨code_wrote (hg b).1 (w1 b) hstkI, (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) al (fun b => ?_) (fun b => (w1 b).rwN (rw' b 136 8 (by omega)))
    (fun b => rfl)
    ?_
  · show ((Y b).sp + 0x28#64, none) = _
    rw [hY.sp b]; show (b2 + BitVec.ofNat 64 96 + BitVec.ofNat 64 40, none) = _; rw [nfk]
  dsimp only [Mem.writeSized]
  have w2 := fun b => (w1 b).then64 ((Y b).regs.read 8#5) (ins 136 8 (by omega))
    (rw' b 136 8 (by omega))
  -- stp x25, x9, [sp, #0x8]
  refine stepStp 0x1004900#64 14592 (.gpr 25#5) (.gpr 9#5) (.Offset .sp 0x8#64)
    (b2 + BitVec.ofNat 64 104) (fun b => (s b).mem.read64 (b2 + BitVec.ofNat 64 280))
    (fun _ => BitVec.ofNat 64 tl)
    rfl rfl (by decide) (by decide)
    (fun b => ⟨code_wrote (hg b).1 (w2 b) hstkI, (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) al (fun b => ?_) (fun b => (w2 b).rwN (rw' b 104 8 (by omega)))
    (fun b => by rw [nf8]; exact (w2 b).rwN (rw' b 112 8 (by omega)))
    (fun b => by
      exact hY.x25 b)
    (fun b => hY.x9 b)
    ?_
  · show ((Y b).sp + 0x8#64, none) = _
    rw [hY.sp b]; show (b2 + BitVec.ofNat 64 96 + BitVec.ofNat 64 8, none) = _; rw [nfk]
  simp only [nf8, Nat.reduceAdd]
  have w3 := fun b => ((w2 b).then64 ((s b).mem.read64 (b2 + BitVec.ofNat 64 280))
    (ins 104 8 (by omega)) (rw' b 104 8 (by omega))).then64 (BitVec.ofNat 64 tl)
    (ins 112 8 (by omega)) (rw' b 112 8 (by omega))
  -- str x26, [sp]
  refine stepStr 0x1004904#64 14596 .X64 (.gpr 26#5) (.Offset .sp 0x0#64)
    (b2 + BitVec.ofNat 64 96) (fun b => (s b).mem.read64 (b2 + BitVec.ofNat 64 272))
    rfl rfl (by decide) (by decide)
    (fun b => ⟨code_wrote (hg b).1 (w3 b) hstkI, (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) al (fun b => ?_) (fun b => (w3 b).rwN (rw' b 96 8 (by omega)))
    (fun b => by
      exact hY.x26 b)
    ?_
  · show ((Y b).sp + 0x0#64, none) = _
    rw [hY.sp b]; show (b2 + BitVec.ofNat 64 96 + BitVec.ofNat 64 0, none) = _; rw [nfk]
  dsimp only [Mem.writeSized]
  have w4 := fun b => (w3 b).then64 ((s b).mem.read64 (b2 + BitVec.ofNat 64 272))
    (ins 96 8 (by omega)) (rw' b 96 8 (by omega))
  -- bl chacha20_poly1305_sealv
  refine stepA 0x1004908#64 14600 (.bl 0xfffffffffffff25c#64)
    (fun _ t => { t with regs := t.regs.write 30#5 (t.pc + 4#64), pc := t.pc + 0xfffffffffffff25c#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨code_wrote (hg b).1 (w4 b) hstkI, (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => exec_bl _ _) ?_
  refine hcont _ ⟨fun b => ⟨code_wrote (hg b).1 (w4 b) hstkI, (hg b).2.1, (hg b).2.2⟩,
    fun b => imageLoaded_wrote (hY.il b) (w4 b) hstkI, fun _ => pc_static, hY.sp, hY.tp, hY.os,
    hY.fpsr, hY.excl, fun h => ?_, fun b i h1 h2 => hY.v8 b i h1 h2,
    fun b => (hY.mem b).trans (w4 b), fun b => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    exact hY.x31 h
  · have hs := hY.slot b
    constructor <;> simp (disch := omega) only [r64w64, r64w32]
    all_goals first
      | exact hs.o176
      | exact hs.o184
      | exact hs.o192
      | exact hs.o208
      | exact hs.o216
      | exact hs.o224
      | exact hs.o232
      | exact hs.o240
      | exact hs.o248
      | exact hs.o256
      | exact hs.o264
  all_goals intro b
  all_goals first
    | (simp (disch := omega) only [r64w64, read64_write64_same])
    | (dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte])
  all_goals first
    | rfl
    | exact hY.x19 b | exact hY.x20 b | exact hY.x21 b | exact hY.x22 b | exact hY.x23 b
    | exact hY.x24 b | exact hY.x25 b | exact hY.x26 b | exact hY.x27 b | exact hY.x28 b
    | exact hY.x29 b
    | exact hY.x0 b
    | exact hY.x1 b
    | exact hY.x2 b
    | exact hY.x3 b
    | exact hY.x4 b
    | exact hY.x5 b
    | exact hY.x6 b
    | exact hY.x7 b


end XQ791.XSeal
end

section
-- module Solutions.XClr.A2
/-!
# Piece A of the XClr disproof: copies of `xhcall`, `xargs1`, `xargs2` that carry the subkey

`xhcall'` also hands on `CRYPTO_hchacha20`'s Post (the 32 bytes at `b2 + 144`, in terms of the
method's entry memory); `xargs1'`/`xargs2'` also hand on which bytes the argument stores leave alone.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000

namespace XQ791.XSeal

open XQ789 XQ789.SealErr XQ789.SealErr2 XQ791.GSeal XQ791.SealAsm1

theorem readBytes_congr {m m' : Memory} {a : BitVec 64} {n : Nat}
    (h : ∀ j, j < n → m.read8 (a + BitVec.ofNat 64 j) = m'.read8 (a + BitVec.ofNat 64 j)) :
    readBytes m a n = readBytes m' a n := by
  unfold readBytes
  exact List.map_congr_left fun j hj => h j (List.mem_range.mp hj)

set_option maxHeartbeats 2000000 in
theorem xhcall' {k : State → State} (hk : KernelOk k)
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s : Bool → State} {b2 : BitVec 64} {Q : (Bool → State) → Prop}
    (hH : XClr.HeapLF (kernelProgram k) HInv) (X : XHyp HInv EInv env p s b2)
    (hlow : LowEq p.sec (s false) (s true)) (hn24 : p.nonce.2 = 24)
    {U : Bool → State} (hU : XH s p.stackLo b2 p.q U)
    (hcont : ∀ Y : Bool → State, XR p s b2 Y →
      (∀ b, readBytes (Y b).mem (b2 + BitVec.ofNat 64 144) 32 =
        hchacha20 (readBytes (s b).mem (p.q + 8#64) 32) (readBytes (s b).mem p.nonce.1 16)) →
      Reach k s Y Q) :
    Reach k s U Q := by
  have hlo := X.lo
  have h48 := X.h48
  have hx6 := fun b => (args_regs (X.api b)).2.2
  have hrunU : ∀ b, (U b).status = .Running := fun b => (hU.good b).2.1
  have hlow' := hlow
  obtain ⟨lreg, lvlo, lvhi, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ :=
    hlow'
  have hfp : ∀ b a, (PlainOut (hShape (hArgs p b2)) a ∨ stackBelow p.stackLo (U b).sp a) →
      stackBelow p.stackLo (b2 + BitVec.ofNat 64 272) a ∧
        ¬ InRange (b2 + BitVec.ofNat 64 176) 96 a := by
    intro b a h
    unfold stackBelow InRange
    rw [toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega)]
    rcases h with ⟨x, hx, ha⟩ | h
    · simp only [hShape, hArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx
      unfold InBuf InRange at ha
      simp only at ha
      rw [toNat_add_of _ _ (by omega)] at ha
      omega
    · unfold stackBelow at h
      rw [hU.sp b, toNat_add_of _ _ (by omega)] at h
      omega
  refine reach_call (ChachaPolyCt.hchachaOk k hk) (hArgs p b2) hU.pc hrunU hU.il ?_
    (fun b => ?_) ?_ ?_ (fun b w s' h => h.1.1.1) (fun T w hcs hilT hlT hpT => ?_)
  · intro b
    rintro (⟨-, h, -⟩ | ⟨c, h⟩ | ⟨c, h⟩)
    · rw [hU.pc b, show (U b).regs.read 30 = (U b).regs.read 30#5 from rfl, hU.x30 b] at h
      exact absurd h (by decide)
    · rw [hrunU b] at h; cases h
    · rw [hrunU b] at h; cases h
  · obtain ⟨h1, h2, h3⟩ := xh_pre hH X hn24 hU b
    refine ⟨(hU.mem b).envOk (fun a h => (X.stk b a h).2.1) (hU.tp b) (X.envOk b),
      (hU.dit b).trans (X.dit b), ?_, ?_, h1, h2, h3⟩
    · rw [hU.sp b, toNat_add_of _ _ (by omega)]; have := X.al; omega
    · show (U b).regs.read 30#5 ∈ _
      rw [hU.x30 b]; exact returnSites_hchacha
  · refine lowEq_callSec prH (fun _ => False) hlow (fun b a => (hU.mem b).perm a)
      (fun b a => (hU.mem b).vm a) hU.os hU.tp (by rw [hU.fpsr, hU.fpsr]; exact lfpsr)
      (by rw [hU.excl, hU.excl]; exact lexcl)
      (fun h => by
        show (U false).regs.read 31#5 = (U true).regs.read 31#5
        rw [hU.x31, hU.x31]; exact lreg _ h)
      (by rw [hU.sp, hU.sp]) (by rw [hU.pc, hU.pc]) (by rw [hU.dit, hU.dit]; exact ldit)
      (by rw [hU.st, hU.st]; exact lst) (fun i hi => ?_) (fun a h => h.elim)
    rcases hi with hi | rfl
    · have : i = 0#5 ∨ i = 1#5 ∨ i = 2#5 := by bv_omega
      rcases this with rfl | rfl | rfl
      · rw [hU.x0, hU.x0]
      · rw [hU.x1, hU.x1]
      · rw [hU.x2, hU.x2, hx6, hx6]
    · show (U false).regs.read 30#5 = (U true).regs.read 30#5
      rw [hU.x30, hU.x30]
  · intro b
    rw [hU.sp b, X.sp b, toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega)]; omega
  have hpp := fun b => (hpT b).2.2.1
  have habi := fun b => (hpp b).1
  obtain ⟨treg, -, -, -, -, -, -, -, -, -, tfpsr, -, texcl, -, -⟩ := hlT
  have hk19 : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 →
      (T b).regs.read i = (U b).regs.read i := fun b i h1 h2 => (habi b).2.2.2.1 i h1 h2
  refine hcont T ⟨fun b => ⟨code_of_loaded (hilT b), (habi b).1,
      (hpT b).2.1.trans ((hU.dit b).trans (X.dit b))⟩, hilT,
    fun b => (habi b).2.1.trans (hU.x30 b), fun b => (habi b).2.2.1.trans (hU.sp b),
    fun b => (hpp b).2.2.2.2.1.trans (hU.tp b), fun b => (hpp b).2.2.2.1.trans (hU.os b),
    tfpsr, texcl, fun h => treg 31#5 ?_, fun b i h1 h2 => ?_, fun b => ?_, fun b => ?_,
    fun b => (hk19 b _ (by decide) (by decide)).trans (hU.x19 b),
    fun b => (hk19 b _ (by decide) (by decide)).trans (hU.x20 b),
    fun b => (hk19 b _ (by decide) (by decide)).trans (hU.x21 b),
    fun b => (hk19 b _ (by decide) (by decide)).trans (hU.x22 b),
    fun b => (hk19 b _ (by decide) (by decide)).trans (hU.x23 b),
    fun b => (hk19 b _ (by decide) (by decide)).trans (hU.x24 b),
    fun b => (hk19 b _ (by decide) (by decide)).trans (hU.x25 b),
    fun b => (hk19 b _ (by decide) (by decide)).trans (hU.x26 b),
    fun b => (hk19 b _ (by decide) (by decide)).trans (hU.x27 b),
    fun b => (hk19 b _ (by decide) (by decide)).trans (hU.x28 b),
    fun b => (hk19 b _ (by decide) (by decide)).trans (hU.x29 b)⟩ (fun b => ?_)
  · rintro ((⟨-, h'⟩ | ⟨h', -⟩) | ⟨h', -⟩)
    · exact h h'
    · exact h' rfl
    · exact absurd h' (by decide)
  · rw [(habi b).2.2.2.2 i h1 h2, hU.vregs b]
  · exact ⟨fun x => ((hpp b).2.2.1 x trivial).1.trans ((hU.mem b).perm x),
      fun x => ((hpp b).2.2.1 x trivial).2.trans ((hU.mem b).vm x),
      fun x hx => ((hpp b).2.1 x (fun h => hx (hfp b x h).1)).2.2.trans ((hU.mem b).rd x hx)⟩
  · have := X.h48
    exact xwslots_congr2 (hU.slot b) (by omega)
      (fun x hx => ((hpp b).2.1 x (fun h => (hfp b x h).2 hx)).2.2)
  · have hp : readBytes (T b).mem (b2 + BitVec.ofNat 64 144) 32 =
        hchacha20 (readBytes (U b).mem (p.q + 8#64) 32) (readBytes (U b).mem p.nonce.1 16) :=
      (hpT b).2.2.2
    refine hp.trans ?_
    have hA := X.api b
    have hq48 := ctx_q48 hH hA (X.glue b)
    have hq0 : p.q ≠ 0#64 := (X.glue b).1.1
    have hnb := buf_bound hA (all_of_ins (nonce_in (p := p)))
    congr 1
    · refine readBytes_congr fun j hj => (hU.mem b).rd _ fun h => ?_
      refine not_gw_ctx hH hA (X.glue b).1 (key_ctx hq0 hq48 ?_) (Or.inl (by rw [X.sp b]; exact h))
      show InRange (p.q + BitVec.ofNat 64 8) 32 (p.q + BitVec.ofNat 64 8 + BitVec.ofNat 64 j)
      unfold InRange
      rw [nfk, toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega)]
      omega
    · refine readBytes_congr fun j hj => (hU.mem b).rd _ fun h => ?_
      exact buf_ns hA (all_of_ins nonce_in) (inBuf_add (x := p.nonce) (i := j) hnb (by omega)) (by rw [X.sp b]; exact h)

attribute [local irreducible] Mem.write64 Mem.read64 Mem.write32 in
set_option maxHeartbeats 4000000 in
theorem xargs1' {k : State → State} {p : ApiArgs} {s : Bool → State} {b2 : BitVec 64} {tl : Nat}
    {Q : (Bool → State) → Prop} {Y : Bool → State} (hY : XR p s b2 Y)
    (hra : ∀ b, (s b).regs.read 30 = 0x1005660#64)
    (hn6 : ∀ b, (s b).regs.read 6#5 = p.nonce.1)
    (hnr : ∀ b, (Y b).mem.canRead (p.nonce.1 + 0x10#64) 8 = true)
    (hqrw : ∀ b, IsRw (Y b).mem (p.q + 0x238#64))
    (htl : ∀ b, ((Y b).mem.read8 (p.q + 0x238#64)).toNat = tl)
    (hcont : ∀ Z : Bool → State, XZ p s b2 tl Z → (∀ b, (Z b).mem = (Y b).mem) → Reach k s Z Q) :
    Reach k s Y Q := by
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005660#64 → ∀ b, pc ≠ (s b).regs.read 30 :=
    fun pc h b => by rw [hra b]; exact h
  have hg := hY.good
  -- ldr x8, [x27, #0x10]
  refine stepLdrR 0x10048d0#64 14544 8#5 (.Offset (.gpr 27#5) 0x10#64) (p.nonce.1 + 0x10#64)
    (fun b => (Y b).mem.read64 (p.nonce.1 + 0x10#64)) rfl rfl (by decide) (by decide) rfl hg hY.pc
    (hne _ (by decide)) (fun _ => rfl) (fun b => ?_) hnr (fun _ => rfl) ?_
  · show ((Y b).regs.read 27#5 + 0x10#64, none) = _
    rw [hY.x27 b, hn6 b]
  -- ldrb w9, [x19, #0x238]
  refine stepLdr 0x10048d4#64 14548 .W32 .B8 9#5 (.Offset (.gpr 19#5) 0x238#64) (p.q + 0x238#64)
    (fun _ => BitVec.ofNat 64 tl) rfl rfl (by decide) (by decide) rfl hg (fun _ => rfl)
    (hne _ (by decide)) (fun _ => rfl) (fun b => ?_) (fun b => ?_) (fun b => ?_) ?_
  · simp only [evalAddrMode, CpuState.readReg64, rd_write]
    rw [if_neg (by decide), if_neg (by decide), hY.x19 b]
  · intro i hi
    have : i = 0 := by simp [MemWidth.bytes] at hi; omega
    subst this
    simpa using hqrw b
  · simp only [ldVal, Mem.readSized, Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    have := htl b
    have h8 := ((Y b).mem.read8 (p.q + 0x238#64)).isLt
    simp only [BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_ofNat] at *
    omega
  -- sub x0, x29, #0x20
  refine stepA 0x10048d8#64 14552 (.addSubImm .W64 .SUB (.gpr 0#5) (.gpr 29#5) 0x020#12 false)
    (fun _ t => { t with regs := t.regs.write 0#5 (b2 + BitVec.ofNat 64 144), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hg (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) ?_
  · rw [exec_subi' _ _ _ _ rfl rfl]
    simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    rw [hY.x29 b, show (0x020#12).zeroExtend 64 = BitVec.ofNat 64 32 from rfl,
      show b2 + BitVec.ofNat 64 176 - BitVec.ofNat 64 32 = b2 + BitVec.ofNat 64 144 by bv_omega]
  -- add x6, sp, #0x24
  refine stepA 0x10048dc#64 14556 (.addSubImm .W64 .ADD (.gpr 6#5) .sp 0x024#12 false)
    (fun _ t => { t with regs := t.regs.write 6#5 (b2 + BitVec.ofNat 64 132), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hg (fun _ => rfl) (hne _ (by decide)) (fun b => ?_) ?_
  · rw [exec_addfromsp _ _ _ rfl]
    dsimp only
    rw [hY.sp b, show (0x024#12).zeroExtend 64 = BitVec.ofNat 64 36 from rfl, nfk]
  refine stepA 0x10048e0#64 14560 (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 20#5) .LSL 0)
    (fun b t => { t with regs := t.regs.write 1#5 ((Y b).regs.read 20#5), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hg (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movr' _ _ _ _ rfl rfl (by
      simp (config := { decide := true }) only [rd_write, ↓reduceIte])) ?_
  refine stepA 0x10048e4#64 14564 (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 21#5) .LSL 0)
    (fun b t => { t with regs := t.regs.write 2#5 ((Y b).regs.read 21#5), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hg (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movr' _ _ _ _ rfl rfl (by
      simp (config := { decide := true }) only [rd_write, ↓reduceIte])) ?_
  refine stepA 0x10048e8#64 14568 (.logicalShift .W64 .ORR (.gpr 3#5) .xzr (.gpr 24#5) .LSL 0)
    (fun b t => { t with regs := t.regs.write 3#5 ((Y b).regs.read 24#5), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hg (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movr' _ _ _ _ rfl rfl (by
      simp (config := { decide := true }) only [rd_write, ↓reduceIte])) ?_
  refine stepA 0x10048ec#64 14572 (.logicalShift .W64 .ORR (.gpr 4#5) .xzr (.gpr 23#5) .LSL 0)
    (fun b t => { t with regs := t.regs.write 4#5 ((Y b).regs.read 23#5), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hg (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movr' _ _ _ _ rfl rfl (by
      simp (config := { decide := true }) only [rd_write, ↓reduceIte])) ?_
  refine stepA 0x10048f0#64 14576 (.logicalShift .W64 .ORR (.gpr 5#5) .xzr (.gpr 22#5) .LSL 0)
    (fun b t => { t with regs := t.regs.write 5#5 ((Y b).regs.read 22#5), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hg (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movr' _ _ _ _ rfl rfl (by
      simp (config := { decide := true }) only [rd_write, ↓reduceIte])) ?_
  refine stepA 0x10048f4#64 14580 (.moveWide .W32 .MOVZ (.gpr 7#5) 0x000c#16 0)
    (fun _ t => { t with regs := t.regs.write 7#5 ((0x000c#16).zeroExtend 64), pc := t.pc + 4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hg (fun _ => rfl) (hne _ (by decide)) (fun b => exec_movz32 _ _ _ rfl) ?_
  refine hcont _ ⟨hg, hY.il, fun _ => rfl, hY.sp, hY.tp, hY.os, hY.fpsr, hY.excl, fun h => ?_,
    fun b i h1 h2 => hY.v8 b i h1 h2, hY.mem, hY.slot, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ (fun _ => rfl)
  · simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    exact hY.x31 h
  all_goals intro b; dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte]
  all_goals first
    | rfl
    | exact hY.x19 b
    | exact hY.x20 b
    | exact hY.x21 b
    | exact hY.x22 b
    | exact hY.x23 b
    | exact hY.x24 b
    | exact hY.x25 b
    | exact hY.x26 b
    | exact hY.x27 b
    | exact hY.x28 b
    | exact hY.x29 b

attribute [local irreducible] Mem.write64 Mem.read64 Mem.write32 in
set_option maxHeartbeats 4000000 in
theorem xargs2' {k : State → State} {p : ApiArgs} {s : Bool → State} {b2 : BitVec 64} {tl : Nat}
    {Q : (Bool → State) → Prop} {Y : Bool → State} (hY : XZ p s b2 tl Y)
    (hra : ∀ b, (s b).regs.read 30 = 0x1005660#64)
    (hal : b2.toNat % 16 = 0) (hlo : p.stackLo.toNat ≤ b2.toNat) (h48 : b2.toNat + 272 < 2 ^ 64)
    (hstk : ∀ b a, stackBelow p.stackLo (b2 + BitVec.ofNat 64 272) a → IsRw (s b).mem a)
    (hstkI : ∀ a, stackBelow p.stackLo (b2 + BitVec.ofNat 64 272) a → ¬ InImage a)
    (hcont : ∀ T : Bool → State, XA p s b2 tl T →
      (∀ b a, ¬ InRange (b2 + BitVec.ofNat 64 96) 48 a → (T b).mem.read8 a = (Y b).mem.read8 a) →
      Reach k s T Q) :
    Reach k s Y Q := by
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1005660#64 → ∀ b, pc ≠ (s b).regs.read 30 :=
    fun pc h b => by rw [hra b]; exact h
  have hg := hY.good
  have rw' : ∀ b (o n : Nat), o + n ≤ 272 → RwN (Y b).mem (b2 + BitVec.ofNat 64 o) n :=
    fun b o n h => (hY.mem b).rwN (rwN_frame p.stackLo b2 272 o n h hlo h48 (hstk b))
  have ins : ∀ (o n : Nat), o + n ≤ 272 →
      InSet (stackBelow p.stackLo (b2 + BitVec.ofNat 64 272)) (b2 + BitVec.ofNat 64 o) n :=
    fun o n h => inSet_frame p.stackLo b2 272 o n h hlo h48
  have al : ∀ b, ((Y b).sp &&& 0xf#64 == 0#64) = true := fun b => by
    rw [hY.sp b]; exact aligned_of _ (by rw [toNat_add_of _ _ (by omega)]; omega)
  -- str wzr, [sp, #0x24]
  refine stepStr 0x10048f8#64 14584 .W32 .xzr (.Offset .sp 0x24#64)
    (b2 + BitVec.ofNat 64 132) (fun _ => 0#64)
    rfl rfl (by decide) (by decide) hg hY.pc (hne _ (by decide)) al
    (fun b => ?_) (fun b => rw' b 132 4 (by omega)) (fun _ => rfl) ?_
  · show ((Y b).sp + 0x24#64, none) = _
    rw [hY.sp b]; show (b2 + BitVec.ofNat 64 96 + BitVec.ofNat 64 36, none) = _; rw [nfk]
  dsimp only [Mem.writeSized]
  have w1 := fun b => XQ791.SealAsm1.Wrote.then32 ((0#64 : BitVec 64).truncate 32)
    (Wrote.refl (stackBelow p.stackLo (b2 + BitVec.ofNat 64 272)) (Y b).mem)
    (ins 132 4 (by omega)) (rw' b 132 4 (by omega))
  -- stur x8, [sp, #0x28]
  refine stepStr 0x10048fc#64 14588 .X64 (.gpr 8#5) (.UnscaledOffset .sp 0x28#64)
    (b2 + BitVec.ofNat 64 136) (fun b => (Y b).regs.read 8#5)
    rfl rfl (by decide) (by decide)
    (fun b => ⟨code_wrote (hg b).1 (w1 b) hstkI, (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) al (fun b => ?_) (fun b => (w1 b).rwN (rw' b 136 8 (by omega)))
    (fun b => rfl)
    ?_
  · show ((Y b).sp + 0x28#64, none) = _
    rw [hY.sp b]; show (b2 + BitVec.ofNat 64 96 + BitVec.ofNat 64 40, none) = _; rw [nfk]
  dsimp only [Mem.writeSized]
  have w2 := fun b => (w1 b).then64 ((Y b).regs.read 8#5) (ins 136 8 (by omega))
    (rw' b 136 8 (by omega))
  -- stp x25, x9, [sp, #0x8]
  refine stepStp 0x1004900#64 14592 (.gpr 25#5) (.gpr 9#5) (.Offset .sp 0x8#64)
    (b2 + BitVec.ofNat 64 104) (fun b => (s b).mem.read64 (b2 + BitVec.ofNat 64 280))
    (fun _ => BitVec.ofNat 64 tl)
    rfl rfl (by decide) (by decide)
    (fun b => ⟨code_wrote (hg b).1 (w2 b) hstkI, (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) al (fun b => ?_) (fun b => (w2 b).rwN (rw' b 104 8 (by omega)))
    (fun b => by rw [nf8]; exact (w2 b).rwN (rw' b 112 8 (by omega)))
    (fun b => by
      exact hY.x25 b)
    (fun b => hY.x9 b)
    ?_
  · show ((Y b).sp + 0x8#64, none) = _
    rw [hY.sp b]; show (b2 + BitVec.ofNat 64 96 + BitVec.ofNat 64 8, none) = _; rw [nfk]
  simp only [nf8, Nat.reduceAdd]
  have w3 := fun b => ((w2 b).then64 ((s b).mem.read64 (b2 + BitVec.ofNat 64 280))
    (ins 104 8 (by omega)) (rw' b 104 8 (by omega))).then64 (BitVec.ofNat 64 tl)
    (ins 112 8 (by omega)) (rw' b 112 8 (by omega))
  -- str x26, [sp]
  refine stepStr 0x1004904#64 14596 .X64 (.gpr 26#5) (.Offset .sp 0x0#64)
    (b2 + BitVec.ofNat 64 96) (fun b => (s b).mem.read64 (b2 + BitVec.ofNat 64 272))
    rfl rfl (by decide) (by decide)
    (fun b => ⟨code_wrote (hg b).1 (w3 b) hstkI, (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) al (fun b => ?_) (fun b => (w3 b).rwN (rw' b 96 8 (by omega)))
    (fun b => by
      exact hY.x26 b)
    ?_
  · show ((Y b).sp + 0x0#64, none) = _
    rw [hY.sp b]; show (b2 + BitVec.ofNat 64 96 + BitVec.ofNat 64 0, none) = _; rw [nfk]
  dsimp only [Mem.writeSized]
  have w4 := fun b => (w3 b).then64 ((s b).mem.read64 (b2 + BitVec.ofNat 64 272))
    (ins 96 8 (by omega)) (rw' b 96 8 (by omega))
  have insR : ∀ (o n : Nat), 96 ≤ o → o + n ≤ 144 →
      InSet (InRange (b2 + BitVec.ofNat 64 96) 48) (b2 + BitVec.ofNat 64 o) n := by
    intro o n h1 h2 i hi
    unfold InRange
    rw [nfk, toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega)]
    omega
  have w4' := fun b => (((((XQ791.SealAsm1.Wrote.then32 ((0#64 : BitVec 64).truncate 32)
    (Wrote.refl (InRange (b2 + BitVec.ofNat 64 96) 48) (Y b).mem)
    (insR 132 4 (by omega) (by omega)) (rw' b 132 4 (by omega))).then64 ((Y b).regs.read 8#5)
    (insR 136 8 (by omega) (by omega)) (rw' b 136 8 (by omega))).then64
    ((s b).mem.read64 (b2 + BitVec.ofNat 64 280))
    (insR 104 8 (by omega) (by omega)) (rw' b 104 8 (by omega))).then64 (BitVec.ofNat 64 tl)
    (insR 112 8 (by omega) (by omega)) (rw' b 112 8 (by omega))).then64
    ((s b).mem.read64 (b2 + BitVec.ofNat 64 272))
    (insR 96 8 (by omega) (by omega)) (rw' b 96 8 (by omega)))
  -- bl chacha20_poly1305_sealv
  refine stepA 0x1004908#64 14600 (.bl 0xfffffffffffff25c#64)
    (fun _ t => { t with regs := t.regs.write 30#5 (t.pc + 4#64), pc := t.pc + 0xfffffffffffff25c#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    (fun b => ⟨code_wrote (hg b).1 (w4 b) hstkI, (hg b).2.1, (hg b).2.2⟩) (fun _ => rfl)
    (hne _ (by decide)) (fun b => exec_bl _ _) ?_
  refine hcont _ ⟨fun b => ⟨code_wrote (hg b).1 (w4 b) hstkI, (hg b).2.1, (hg b).2.2⟩,
    fun b => imageLoaded_wrote (hY.il b) (w4 b) hstkI, fun _ => pc_static, hY.sp, hY.tp, hY.os,
    hY.fpsr, hY.excl, fun h => ?_, fun b i h1 h2 => hY.v8 b i h1 h2,
    fun b => (hY.mem b).trans (w4 b), fun b => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ (fun b a ha => (w4' b).rd a ha)
  · simp (config := { decide := true }) only [rd_write, ↓reduceIte]
    exact hY.x31 h
  · have hs := hY.slot b
    constructor <;> simp (disch := omega) only [r64w64, r64w32]
    all_goals first
      | exact hs.o176
      | exact hs.o184
      | exact hs.o192
      | exact hs.o208
      | exact hs.o216
      | exact hs.o224
      | exact hs.o232
      | exact hs.o240
      | exact hs.o248
      | exact hs.o256
      | exact hs.o264
  all_goals intro b
  all_goals first
    | (simp (disch := omega) only [r64w64, read64_write64_same])
    | (dsimp only; simp (config := { decide := true }) only [rd_write, ↓reduceIte])
  all_goals first
    | rfl
    | exact hY.x19 b | exact hY.x20 b | exact hY.x21 b | exact hY.x22 b | exact hY.x23 b
    | exact hY.x24 b | exact hY.x25 b | exact hY.x26 b | exact hY.x27 b | exact hY.x28 b
    | exact hY.x29 b
    | exact hY.x0 b
    | exact hY.x1 b
    | exact hY.x2 b
    | exact hY.x3 b
    | exact hY.x4 b
    | exact hY.x5 b
    | exact hY.x6 b
    | exact hY.x7 b

end XQ791.XSeal
end

section
-- module Solutions.XClr.XQ791.XSealSP
/-!
# q791 XChaCha20 seal: the static's entry satisfies `GSeal.StaticPre`

`xstaticPre`: from `XA` (the facts at 0x1003b64 after the wrapper's prologue, the HChaCha20 call
and the argument stores) to `StaticPre … s T b2 272 (b2 + 144) (b2 + 132) 0x100490c 12`. The
subkey `[b2 + 144, b2 + 176)` and the nonce `[b2 + 132, b2 + 144)` lie in the wrapper's frame.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace XQ791.XSeal

open XQ789 XQ789.SealErr XQ789.SealErr2 XQ791.GSeal XQ791.SealAsm1

theorem args_regs12 {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s0 : State} (hA : ApiPre HInv EInv env p (glueSealShape p) s0) :
    s0.regs.read 1#5 = p.iovAt ∧ s0.regs.read 2#5 = BitVec.ofNat 64 p.iov.length := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hargs, -⟩ := hA
  have a1 := hargs.1 1 (by simp [glueSealShape]) (by omega) List.not_mem_nil
  have a2 := hargs.1 2 (by simp [glueSealShape]) (by omega) List.not_mem_nil
  exact ⟨by simpa [glueSealShape] using a1, by simpa [glueSealShape, len64] using a2⟩

set_option maxHeartbeats 4000000 in
theorem xstaticPre {prog : Program}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : ApiArgs}
    {s T : Bool → State} {b2 : BitVec 64} (hH : XClr.HeapLF prog HInv)
    (X : XHyp HInv EInv env p s b2) (hlow : LowEq p.sec (s false) (s true))
    (hT : XA p s b2 p.tagLen T) :
    StaticPre HInv EInv env p s T b2 272 (b2 + BitVec.ofNat 64 144) (b2 + BitVec.ofNat 64 132)
      0x100490c#64 12 := by
  have hF := fun b => api_facts hH (X.api b) (X.glue b)
  have hlo := X.lo
  have h48 := X.h48
  have hA12 := fun b => args_regs12 (X.api b)
  have hA356 := fun b => args_regs (X.api b)
  have hsa := fun b => stack_args (X.api b)
  have ha0 : ∀ b, (s b).mem.read64 (b2 + BitVec.ofNat 64 272) = p.advAt := fun b => by
    have := (hsa b).1; rw [X.sp b, nfk] at this; exact this
  have ha8 : ∀ b, (s b).mem.read64 (b2 + BitVec.ofNat 64 280) = BitVec.ofNat 64 p.adv.length :=
    fun b => by have := (hsa b).2; rw [X.sp b, nfk] at this; exact this
  have hpub8 : ∀ i : BitVec 5, i.toNat < 8 → ¬ p.sec.regs i := (hF false).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlow' := hlow
  obtain ⟨lreg, lvlo, lvhi, lfl, lperm, lvm, lmem, lsp, lpc, ltp, lfpsr, ldit, lexcl, lst, los⟩ :=
    hlow'
  have hin : ∀ (o i : Nat), 96 ≤ o → o + i < 272 →
      stackBelow p.stackLo (b2 + BitVec.ofNat 64 272) (b2 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∧
      InRange (b2 + BitVec.ofNat 64 96) (272 - 96) (b2 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
    intro o i h1 h2
    unfold stackBelow InRange
    rw [nfk, toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega),
      toNat_add_of _ _ (by omega)]
    omega
  have hgT := hT.good
  refine ⟨X.envOk, X.dit, X.api, X.glue, X.ra, hlow, X.sp, by decide, by decide, X.al, X.lo,
    hT.good, hT.il, hT.pc, hT.sp, fun b => by rw [X.sp b]; exact hT.mem b, hT.os, hT.tp, hT.v8,
    hT.x0, fun b => (hT.x1 b).trans (hA12 b).1, fun b => (hT.x2 b).trans (hA12 b).2,
    fun b => (hT.x3 b).trans (hA356 b).1, fun b => (hT.x4 b).trans (hF b).2.1,
    fun b => (hT.x5 b).trans (hA356 b).2.1, hT.x6, hT.x7, hT.x30,
    fun b => (hT.a0 b).trans (ha0 b), fun b => (hT.a8 b).trans (ha8 b), hT.a16, ?_, by decide,
    fun b i hi => ?_, fun b i hi => Or.inr (hin 144 i (by omega) (by omega)).2,
    fun b i hi => ?_, fun b i hi => Or.inr (hin 132 i (by omega) (by omega)).2⟩
  · refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => absurd trivial hi, fun h => absurd trivial h,
      fun a => ?_, fun a => ?_, fun a ha => ?_, by rw [hT.sp, hT.sp], by rw [hT.pc, hT.pc],
      by rw [hT.tp, hT.tp]; exact ltp, hT.fpsr, by rw [(hgT false).2.2, (hgT true).2.2], hT.excl,
      by rw [(hgT false).2.1, (hgT true).2.1], by rw [hT.os, hT.os]; exact los⟩
    · have hs : ¬ p.sec.regs i := fun h => hi (Or.inl h)
      have hlt := i.isLt
      rcases (by omega : i.toNat ≤ 7 ∨ (8 ≤ i.toNat ∧ i.toNat ≤ 18) ∨
          (19 ≤ i.toNat ∧ i.toNat ≤ 30) ∨ i.toNat = 31) with h | h | h | h
      · have : i = 0#5 ∨ i = 1#5 ∨ i = 2#5 ∨ i = 3#5 ∨ i = 4#5 ∨ i = 5#5 ∨ i = 6#5 ∨ i = 7#5 := by
          bv_omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hT.x0, hT.x0]
        · rw [hT.x1, hT.x1]; exact lreg _ hs
        · rw [hT.x2, hT.x2]; exact lreg _ hs
        · rw [hT.x3, hT.x3]; exact lreg _ hs
        · rw [hT.x4, hT.x4]; exact lreg _ hs
        · rw [hT.x5, hT.x5]; exact lreg _ hs
        · rw [hT.x6, hT.x6]
        · rw [hT.x7, hT.x7]
      · exact absurd (Or.inr h) hi
      · have : i = 19#5 ∨ i = 20#5 ∨ i = 21#5 ∨ i = 22#5 ∨ i = 23#5 ∨ i = 24#5 ∨ i = 25#5 ∨
            i = 26#5 ∨ i = 27#5 ∨ i = 28#5 ∨ i = 29#5 ∨ i = 30#5 := by bv_omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hT.x19, hT.x19]
        · rw [hT.x20, hT.x20]; exact lreg _ (hpub8 _ (by decide))
        · rw [hT.x21, hT.x21]; exact lreg _ (hpub8 _ (by decide))
        · rw [hT.x22, hT.x22]; exact lreg _ (hpub8 _ (by decide))
        · rw [hT.x23, hT.x23]; exact lreg _ (hpub8 _ (by decide))
        · rw [hT.x24, hT.x24]; exact lreg _ (hpub8 _ (by decide))
        · rw [hT.x25, hT.x25, ha8, ha8]
        · rw [hT.x26, hT.x26, ha0, ha0]
        · rw [hT.x27, hT.x27]; exact lreg _ (hpub8 _ (by decide))
        · rw [hT.x28, hT.x28]; exact lreg _ hs
        · rw [hT.x29, hT.x29]
        · rw [hT.x30, hT.x30]
      · have : i = 31#5 := by bv_omega
        subst this
        exact hT.x31 hs
    · have hs : ¬ p.sec.vlo i := fun h => hi (Or.inl h)
      have h8 : 8 ≤ i.toNat ∧ i.toNat ≤ 15 := Classical.byContradiction fun h => hi (Or.inr h)
      rw [hT.v8 false i h8.1 h8.2, hT.v8 true i h8.1 h8.2]
      exact lvlo i hs
    · rw [(hT.mem false).perm, (hT.mem true).perm]; exact lperm a
    · rw [(hT.mem false).vm, (hT.mem true).vm]; exact lvm a
    · have hns : ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 272) a := fun h =>
        ha (Or.inr (by rw [X.sp false]; exact h))
      rw [(hT.mem false).rd a hns, (hT.mem true).rd a hns]
      exact lmem a (fun h => ha (Or.inl h))
  · exact isReadable_of_rw ((hT.mem b).isRw (X.stk b _ (hin 144 i (by omega) (by omega)).1).1)
  · exact isReadable_of_rw ((hT.mem b).isRw (X.stk b _ (hin 132 i (by omega) (by omega)).1).1)

end XQ791.XSeal
end

section
-- module Solutions.XClr.Blueprint
/-!
# Blueprint: disproof of `ChachaPolyClear.xchacha_seal_clears_key`

Pieces (each `sorry` here is one prover's job; `disproof` at the end is assembled from them):

* **Inst** (`heapLF0`): the satisfiable heap instance the forked slices run on.
* **A** (`method_reach`): the XChaCha20 seal method `aead_xchacha20_poly1305_sealv` (0x1004878),
  `nonce_len = 24`, the static's assembly success path (`gseal_asm1N`), ends in `MethOut`, which
  keeps the HChaCha20 subkey at the method's entry `sp - 0x80`.
* **B** (`reach_nest`, `outer_reach`): `EVP_AEAD_CTX_seal` → `EVP_AEAD_CTX_sealv` → the method, on
  the two concrete states of `Conc`, ending with the subkeys at `Conc.subkeyAt`.
* **C** (`linux_of_runTo`, `exists_kernelOk`, the entry facts): from `Reach` on `kernelProgram k` to
  runs of `Program.linux`, and the statement's hypotheses at the concrete states.
-/

open Arm64 ChachaPolyCt ChachaPolyClear Arm64Ct ChachaPolyBoringssl

set_option maxRecDepth 100000

namespace XClr

open XQ789 XQ791

/-! ## Inst: the heap instance -/

theorem errF0 (prog : Program) : ErrF prog HInv0 EInv0 := ⟨fun _ _ _ _ _ _ _ => trivial⟩

/-! ## A: the method -/

/-! ## B: the outer calls -/

/-! ## C: to `Program.linux`, and the statement's hypotheses -/

/-! ## The disproof -/

end XClr
end

section
-- module Solutions.XClr.D
/-! # Blueprint pieces proved in the main session: `heapLF0`, `reach_nest`, a `readBytes` lemma -/

open Arm64 ChachaPolyCt ChachaPolyClear Arm64Ct

namespace XClr

open XQ789

theorem heapLF0' (prog : Program) : HeapLF prog HInv0 := by
  refine ⟨fun env L R b n t s s' h hf => ?_, fun _ _ _ _ _ _ _ h => h⟩
  refine ⟨h.1, fun e he => ⟨(h.2 e he).1, fun a ha => ?_⟩⟩
  obtain ⟨hrw, ho, hi⟩ := (h.2 e he).2 a ha
  exact ⟨isRw_of_kept (hf.1 a).1 (hf.1 a).2 hrw, ho, hi⟩

theorem reach_nest' {k : State → State} {s₀ M : Bool → State} {Qm Q : (Bool → State) → Prop}
    (hm : Reach k M M Qm) (hframe : ∀ b, (M b).sp.toNat < (s₀ b).sp.toNat)
    (hrun : ∀ t, Qm t → ∀ b, (t b).status = .Running)
    (h : ∀ t : Bool → State, (∀ b, CallStop (M b) (t b)) → Qm t → Reach k s₀ t Q) :
    Reach k s₀ M Q := by
  intro _
  obtain ⟨tr, t, hr, hcs, hce, hq⟩ := hm (fun _ => Nat.le_refl _)
  have hsp : ∀ b, (t b).sp.toNat ≤ (s₀ b).sp.toNat := by
    intro b
    rcases hcs b with ⟨-, -, e⟩ | hterm
    · rw [e]; exact Nat.le_of_lt (hframe b)
    · have := hrun t hq b
      unfold Terminated at hterm
      rcases hterm with ⟨c, e⟩ | ⟨c, e⟩ <;> rw [this] at e <;> cases e
  obtain ⟨tr', t', hr', hcs', hce', hq'⟩ := h t hcs hq hsp
  exact ⟨fun b => tr b ++ tr' b, t', fun b => nstop_compose (hr b) (hframe b) (hr' b), hcs',
    ctTraceEquiv_append hce hce', hq'⟩

theorem readBytes_getD_zero (m : Memory) (a : BitVec 64) (n : Nat) :
    (readBytes m a (n + 1)).getD 0 0#8 = m.read8 a := by
  simp [readBytes]

end XClr
end

section
-- module Solutions.XClr.A
/-!
# Piece A: the XChaCha20 seal method keeps the HChaCha20 subkey (`XClr.method_reach'`)

The method `aead_xchacha20_poly1305_sealv` with `nonce_len = 24`, assembled as in
`XQ791.XSeal.xseal_of_static`, but from the subkey-carrying copies `xhcall'`, `xargs1'`, `xargs2'`
(`A2.lean`) and the static's success path `gseal_asm1N'` (`A1.lean`, which also hands on the
static's write set), then `b 0x1004930` and `xepilogue`. Proved for any heap instance
(`method_reach_gen`), then for `HInv0`/`EInv0`/`env0` with `heapLF0'` (D.lean).
-/

open Arm64 ChachaPolyCt ChachaPolyClear Arm64Ct ChachaPolyBoringssl

set_option maxRecDepth 100000

namespace XClr

open XQ789 XQ791 XQ789.SealErr XQ789.SealErr2 XQ791.GSeal XQ791.SealAsm1
  XQ791.XSeal

set_option maxHeartbeats 4000000 in
/-- **A**, for any heap instance. -/
theorem method_reach_gen {k : State → State} (hk : KernelOk k)
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapLF (kernelProgram k) HInv) (hErr : ErrF (kernelProgram k) HInv EInv)
    (env : HeapEnv) (p : ApiArgs) (s : Bool → State)
    (hpc : ∀ b, (s b).pc = glueSealAddr .xchacha) (hrun : ∀ b, (s b).status = .Running)
    (hil : ∀ b, ImageLoaded (s b))
    (hpre : ∀ b, XSealPre HInv EInv env p (s b))
    (hlow : LowEq p.sec (s false) (s true)) (hnonce : p.nonce.2 = 24)
    (htag : p.tagLen ≤ p.tag.2) (hsmall : (p.iov.map fun v => v.2.2).sum < callLimit)
    (hiov : p.iov.length ≤ 1) (hadv : p.adv.length ≤ 1) :
    Reach k s s (fun t => ∀ b, MethOut p (s b) (t b)) := by
  have X := xhyp hH hpre hlow
  obtain ⟨b2, hb2⟩ : ∃ b2, b2 = (s false).sp - 272#64 := ⟨_, rfl⟩
  rw [← hb2] at X
  have hF := fun b => api_facts hH (X.api b) (X.glue b)
  have hlo := X.lo
  have h48' := X.h48
  have h48 : b2.toNat + 272 < 2 ^ 64 := by omega
  have hg : Good s := fun b => ⟨code_of_loaded (hil b), hrun b, X.dit b⟩
  have hstk := X.stk
  refine xprologue s p.stackLo b2 24 _ hg hil (fun b => hpc b) X.sp X.ra X.al (by omega) h48
    (fun b a ha => (hstk b a ha).1) (fun a ha => (hstk false a ha).2.1)
    (fun b => by rw [(hF b).2.2.1, hnonce]) (fun U hP => ?_)
  refine xpro_eq hP X.ra (fun U hU => ?_)
  refine xsetup hU X.ra (by omega) (fun b => (hF b).1) (fun b i hi => ?_) (fun V hV => ?_)
  · have := (hF b).2.2.2.2.2.2.2.2.1 i hi
    rwa [X.sp b, nfk] at this
  refine xhcall' hk hH X hlow hnonce hV (fun Y hY hsub => ?_)
  have hqA : ∀ b, ¬ stackBelow p.stackLo (b2 + BitVec.ofNat 64 272) (p.q + 0x238#64) :=
    fun b h => (hF b).2.2.2.2.2.2.2.2.2.2.1 (hstk b _ h).2.2
  refine xargs1' (tl := p.tagLen) hY X.ra (fun b => (args_regs (X.api b)).2.2)
    (fun b => canRead_r fun i hi => ?_) (fun b => (hY.mem b).isRw (hF b).2.2.2.2.2.2.2.2.2.1)
    (fun b => by rw [(hY.mem b).rd _ (hqA b)]; exact (hF b).2.2.2.2.2.2.2.2.2.2.2.1)
    (fun Z hZ hZm => ?_)
  · have hnb := buf_bound (X.api b) (all_of_ins (nonce_in (p := p)))
    rw [show p.nonce.1 + 0x10#64 + BitVec.ofNat 64 i = p.nonce.1 + BitVec.ofNat 64 (16 + i) by
      rw [BitVec.add_assoc, show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
        BitVec.ofNat_add]]
    exact isReadable_congr ⟨(hY.mem b).perm _, (hY.mem b).vm _⟩
      (buf_rd (X.api b) nonce_in (inBuf_add hnb (by omega)))
  refine xargs2' hZ X.ra X.al (by omega) h48 (fun b a ha => (hstk b a ha).1)
    (fun a ha => (hstk false a ha).2.1) (fun T hT hTm => ?_)
  refine XQ791.GSeal.Asm1.gseal_asm1N' hk hH hErr (xstaticPre hH X hlow hT)
    (by rw [toNat_add_of _ _ (by omega)]; omega) htag hsmall hiov hadv _ (fun w V hO hW => ?_)
  -- b 0x1004930
  refine stepA 0x100490c#64 14604 (.b 0x24#64)
    (fun _ t => { t with pc := 0x1004930#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hO.good (fun b => (hO.pc b).trans (hT.x30 b)) (fun b => by rw [X.ra b]; decide)
    (fun b => by rw [exec_b, hO.pc b, hT.x30 b]; rfl) ?_
  have hspT : ∀ b, (T b).sp.toNat = b2.toNat + 96 := fun b => by
    rw [hT.sp b, toNat_add_of _ _ (by omega)]
  have hsps : ∀ b, (s b).sp.toNat = b2.toNat + 272 := fun b => by
    rw [X.sp b, toNat_add_of _ _ (by omega)]
  refine xepilogue s _ b2 _ (fun b => hO.good b) (fun _ => rfl)
    (fun b => (hO.sp b).trans (hT.sp b))
    (fun b => (hO.hi b 28#5 (by decide) (by decide)).trans (hT.x28 b)) (fun b => ?_)
    (fun b o h1 h2 => ?_) X.sp X.ra X.al h48 (fun S' hFin => ?_)
  · refine xwslots_congr2 (hT.slot b) h48 (fun a ha => (hO.top b a ?_ ?_).1)
    · unfold InRange at ha; rw [toNat_add_of _ _ (by omega)] at ha; rw [hspT b]; omega
    · unfold InRange at ha; rw [toNat_add_of _ _ (by omega)] at ha; rw [hsps b]; omega
  · intro i hi
    have hst : stackBelow p.stackLo (b2 + BitVec.ofNat 64 272)
        (b2 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
      unfold stackBelow; rw [nfk, toNat_add_of _ _ (by omega), toNat_add_of _ _ h48]; omega
    have ht : (T b).sp.toNat ≤ (b2 + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat ∧
        (b2 + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat < (s b).sp.toNat := by
      rw [hspT b, hsps b, nfk, toNat_add_of _ _ (by omega)]; omega
    have := hO.top b _ ht.1 ht.2
    exact isRw_congr ⟨this.2.1, this.2.2⟩ ((hT.mem b).isRw (hstk b _ hst).1)
  intro b
  refine ⟨(hFin.st b).trans (hO.good b).2.1, ?_, ?_, fun i h1 h2 => hFin.hi b i h1 (by omega),
    (hFin.os b).trans (hW b).2.1, (hFin.tp b).trans (hW b).2.2,
    (hFin.dit b).trans ((hO.good b).2.2.trans (X.dit b).symm),
    fun a => ?_, fun a ha => ?_, ?_⟩
  · unfold ImageLoaded; rw [hFin.mem b]; exact hO.il b
  · show (S' b).regs.read 0#5 = _
    rw [hFin.x0 b]; exact (hO.x0 b).trans rfl
  · rw [hFin.mem b]; exact ⟨(hW b).1.perm a, (hW b).1.vm a⟩
  · rw [hFin.mem b]; exact (hW b).1.rd a ha
  · rw [hFin.mem b, show (s b).sp - 0x80#64 = b2 + BitVec.ofNat 64 144 by rw [X.sp b]; bv_omega,
      ← hsub b]
    refine readBytes_congr fun j hj => ?_
    have ha : (b2 + BitVec.ofNat 64 144 + BitVec.ofNat 64 j).toNat = b2.toNat + 144 + j := by
      rw [nfk, toNat_add_of _ _ (by omega)]; omega
    refine (hO.top b _ (by rw [hspT b, ha]; omega) (by rw [hsps b, ha]; omega)).1.trans ?_
    refine (hTm b _ ?_).trans (by rw [hZm b])
    unfold InRange; rw [ha, toNat_add_of _ _ (by omega)]; omega

/-- **A.** The statement of `XClr.method_reach`. -/
theorem method_reach' {k : State → State} (hk : KernelOk k) (p : ApiArgs) (s : Bool → State)
    (hpc : ∀ b, (s b).pc = glueSealAddr .xchacha) (hrun : ∀ b, (s b).status = .Running)
    (hil : ∀ b, ImageLoaded (s b))
    (hpre : ∀ b, XSealPre HInv0 EInv0 env0 p (s b))
    (_hra : ∀ b, (s b).regs.read 30 = 0x1005660#64)
    (hlow : LowEq p.sec (s false) (s true)) (hnonce : p.nonce.2 = 24)
    (htag : p.tagLen ≤ p.tag.2) (hsmall : (p.iov.map fun v => v.2.2).sum < callLimit)
    (hiov : p.iov.length ≤ 1) (hadv : p.adv.length ≤ 1) :
    Reach k s s (fun t => ∀ b, MethOut p (s b) (t b)) :=
  method_reach_gen hk (heapLF0' _) (errF0 _) env0 p s hpc hrun hil hpre hlow hnonce htag hsmall
    hiov hadv

end XClr
end

section
-- module Solutions.XClr.B0
/-!
# B0: concrete steps, then `Reach`

`run n s` executes `n` instructions of `s` (fetched as every program fetches them); `goodR s₀ n s`
checks that none of them is a supervisor call and that no state before the last is an `NStop s₀`
(and the last has `sp` at or below `s₀`'s); `effs n s` are the effects of the `n` steps. Then a
lockstep `Reach` from the states after the steps gives one from the states before
(`reach_run`), when both runs emit the same, clean, effects.

The 78-step run equations (`B1K4`, `B1K5`) are closed by `rfl` (about 20 s each); the effect
checks by `decide +kernel`.
-/

open Arm64 ChachaPolyCt Arm64Ct

namespace XClr.B

theorem not_nstop {s₀ s : State} (h : nstopB s₀ s = false) : ¬ XQ789.NStop s₀ s := by
  unfold nstopB at h
  unfold XQ789.NStop CallStop Terminated InMain
  cases hs : s.status <;> simp_all [isTerm] <;> omega

theorem fetch_eq (p q : Program) (m : Memory) (a : BitVec 64) : p.fetchMem m a = q.fetchMem m a :=
  rfl

theorem runTo_run {k : State → State} (s₀ : State) : ∀ n s, goodR s₀ n s = true →
    ∀ v tr, RunTo (kernelProgram k) (XQ789.NStop s₀) (run n s) v tr →
      RunTo (kernelProgram k) (XQ789.NStop s₀) s v (effs n s ++ tr) := by
  intro n
  induction n with
  | zero => intro s _ v tr h; exact h
  | succ n ih =>
    intro s h v tr hr
    simp only [goodR, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨hns, hrun⟩, hm⟩ := h
    unfold run at hr
    unfold effs
    split at hm
    · rename_i i hf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hm hrun
      obtain ⟨hsvc, hg⟩ := hm
      rw [hf] at hr
      have hf' : (kernelProgram k).fetchMem s.mem s.pc = some i := by rw [fetch_eq]; exact hf
      have hs := RunTo.step (not_nstop hns) (Step.exec hrun hf' hsvc) (ih _ hg v tr hr)
      have e : stepEffects (kernelProgram k) s (execInstPure i s) =
          .pc s.pc :: instEffects s (execInstPure i s) i := by
        unfold stepEffects; rw [hf']
      rw [e] at hs
      simpa [List.append_assoc] using hs
    · exact absurd hm (by simp)

theorem run_sp (s₀ : State) : ∀ n s, goodR s₀ n s = true → (run n s).sp.toNat ≤ s₀.sp.toNat := by
  intro n
  induction n with
  | zero => intro s h; simpa [goodR, run] using h
  | succ n ih =>
    intro s h
    simp only [goodR, Bool.and_eq_true] at h
    obtain ⟨-, hm⟩ := h
    unfold run
    split at hm
    · rename_i i hf
      simp only [Bool.and_eq_true] at hm
      exact ih _ hm.2
    · exact absurd hm (by simp)

theorem clean_of_simple {E : List Effect} (h : E.all simpleB = true) : XQ789.Clean E := by
  intro e he
  have := List.all_eq_true.mp h e he
  cases e <;> simp_all [simpleB, ctEffect?]

/-- Concrete steps, then `Reach`. -/
theorem reach_run {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop} (n : Nat)
    (hg : ∀ b, goodR (s₀ b) n (S b) = true) (he : effs n (S true) = effs n (S false))
    (hc : (effs n (S false)).all simpleB = true)
    (h : XQ789.Reach k s₀ (fun b => run n (S b)) Q) : XQ789.Reach k s₀ S Q := by
  intro _
  obtain ⟨tr, S', hr, hcs, hce, hq⟩ := h (fun b => run_sp _ n _ (hg b))
  refine ⟨fun b => effs n (S b) ++ tr b, S', fun b => runTo_run _ n _ (hg b) _ _ (hr b), hcs, ?_,
    hq⟩
  show ctTraceEquiv (effs n (S false) ++ tr false) (effs n (S true) ++ tr true)
  rw [he]
  exact XQ789.ctTraceEquiv_prefix (clean_of_simple hc) hce

end XClr.B
end

section
-- module Solutions.XClr.B1
/-!
# B1: the 78 concrete steps from `EVP_AEAD_CTX_seal`'s entry to the method's entry

The runs `false`/`true` (keys `k1`/`k2`) are evaluated by the kernel, each key separately: with the
key a free variable the kernel's evaluation is not cached and blows up (measured: 10 steps took
minutes), while a closed 78-step run takes about 12 s.

At the method's entry both runs are at `Mst key`: the entry state with the registers and flags
of the run (they do not depend on the key), `sp = 0x7fffffeffe40`, `pc = 0x1004878`, and the
memory `mem0 key` with the 23 doubleword stores of the two prologues (`WS`).
-/

open Arm64 ChachaPolyCt Arm64Ct

set_option maxRecDepth 100000

namespace XClr.B

open Conc

/-! ## The entry state's memory (as in `cleanup_clears_key`) -/

theorem cells_eq (key) (a : BitVec 64) : (mem0 key).cells a = cellAt key a.toNat := rfl

theorem perm0 (key) (a : BitVec 64) : (mem0 key).perm a = permAt a.toNat := by
  unfold Mem.perm; rw [cells_eq]; unfold cellAt; cases permAt a.toNat <;> rfl

theorem vmMeta0 (key) (a : BitVec 64) :
    (mem0 key).vmMeta a = (permAt a.toNat).map (fun _ => ({} : LinuxVmMeta)) := by
  unfold Mem.vmMeta; rw [cells_eq]; unfold cellAt; cases permAt a.toNat <;> rfl

theorem metaReadable0 (key) (a : BitVec 64) : (mem0 key).metaReadable a = true := by
  unfold Mem.metaReadable; rw [cells_eq]; unfold cellAt; cases permAt a.toNat <;> rfl

theorem read80 (key) (a : BitVec 64) :
    (mem0 key).read8 a = ((permAt a.toNat).map (fun _ => byteAt key a.toNat)).getD 0#8 := by
  unfold Mem.read8; rw [cells_eq]; unfold cellAt; cases permAt a.toNat <;> rfl

theorem read8_of_perm (key) (a : BitVec 64) {p : Perm} (h : permAt a.toNat = some p) :
    (mem0 key).read8 a = byteAt key a.toNat := by
  rw [read80, h]; rfl

theorem toNat_add_ofNat (b : BitVec 64) (i : Nat) (h : b.toNat + i < 2 ^ 64) :
    (b + BitVec.ofNat 64 i).toNat = b.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have : i < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt h]

theorem fileBytes_getD {off n i : Nat} (h : i < n) :
    (fileBytes off n).getD i 0#8 = scriptElfAt (off + i) := by
  simp [fileBytes, List.getD_eq_getElem?_getD, h]

theorem scriptElf_getD {i : Nat} (h : i < scriptElfLen) :
    scriptElf.getD i 0#8 = scriptElfAt i := by
  simp [scriptElf, List.getD_eq_getElem?_getD, h]

theorem permAt_ctx {n : Nat} (h : 0x600000000000 ≤ n ∧ n < 0x600000000240) :
    permAt n = some Perm.rw := by
  unfold permAt; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h]

theorem permAt_buf {n : Nat} (h : 0x600000001000 ≤ n ∧ n < 0x600000002000) :
    permAt n = some Perm.rw := by
  unfold permAt
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h]

theorem permAt_stack {n : Nat} (h : 0x7fffffef0000 ≤ n ∧ n < 0x7ffffff00000) :
    permAt n = some Perm.rw := by
  unfold permAt
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos h]

/-- The bytes of `mem0` outside the image and the key: zero, except the method pointer and the
tag length in the context. -/
theorem byteAt_nonkey (k1 k2 : Nat → BitVec 8) {n : Nat}
    (h : ¬ (0x600000000008 ≤ n ∧ n < 0x600000000028)) : byteAt k1 n = byteAt k2 n := by
  unfold byteAt; rw [if_neg h, if_neg h]

/-! ## Stores -/

theorem cells_write8 (m : Memory) (a z : BitVec 64) (v : BitVec 8) (h : z ≠ a) :
    (m.write8 a v).cells z = m.cells z := by
  unfold Mem.write8; simp only [if_neg h]

theorem cells_write8_congr (m₁ m₂ : Memory) (a z : BitVec 64) (v : BitVec 8)
    (ha : m₁.cells a = m₂.cells a) (hz : m₁.cells z = m₂.cells z) :
    (m₁.write8 a v).cells z = (m₂.write8 a v).cells z := by
  unfold Mem.write8
  by_cases h : z = a
  · subst h; simp only [if_true, ha]
  · simp only [if_neg h, hz]

theorem cells_write64 (m : Memory) (a z v : BitVec 64)
    (h : ∀ i, i < 8 → z ≠ a + BitVec.ofNat 64 i) : (m.write64 a v).cells z = m.cells z := by
  unfold Mem.write64
  simp only []
  rw [cells_write8 _ _ _ _ (h 7 (by omega)), cells_write8 _ _ _ _ (h 6 (by omega)),
    cells_write8 _ _ _ _ (h 5 (by omega)), cells_write8 _ _ _ _ (h 4 (by omega)),
    cells_write8 _ _ _ _ (h 3 (by omega)), cells_write8 _ _ _ _ (h 2 (by omega)),
    cells_write8 _ _ _ _ (h 1 (by omega)), cells_write8 _ _ _ _ (h 0 (by omega))]

theorem cells_ws (m : Memory) (ws : List (BitVec 64 × BitVec 64)) (z : BitVec 64)
    (h : ¬ Written ws z) : (wsApply m ws).cells z = m.cells z := by
  induction ws generalizing m with
  | nil => rfl
  | cons e ws ih =>
    obtain ⟨a, v⟩ := e
    show (wsApply (m.write64 a v) ws).cells z = _
    rw [ih _ (fun ⟨e, he, i, hi, hz⟩ => h ⟨e, List.mem_cons_of_mem _ he, i, hi, hz⟩)]
    exact cells_write64 _ _ _ _ (fun i hi hz => h ⟨(a, v), List.mem_cons_self, i, hi, hz⟩)

theorem cells_write64_congr (m₁ m₂ : Memory) (a v : BitVec 64) (P : BitVec 64 → Prop)
    (hP : ∀ i, i < 8 → P (a + BitVec.ofNat 64 i)) (h : ∀ z, P z → m₁.cells z = m₂.cells z) :
    ∀ z, P z → (m₁.write64 a v).cells z = (m₂.write64 a v).cells z := by
  have c := fun (m₁ m₂ : Memory) (b : BitVec 64) (w : BitVec 8)
      (hb : P b) (h : ∀ z, P z → m₁.cells z = m₂.cells z) z (hz : P z) =>
    cells_write8_congr m₁ m₂ b z w (h b hb) (h z hz)
  have p : ∀ j, j < 8 → P (a + BitVec.ofNat 64 j) := hP
  intro z hz
  unfold Mem.write64
  simp only []
  exact c _ _ _ _ (p 7 (by omega)) (c _ _ _ _ (p 6 (by omega)) (c _ _ _ _ (p 5 (by omega))
    (c _ _ _ _ (p 4 (by omega)) (c _ _ _ _ (p 3 (by omega)) (c _ _ _ _ (p 2 (by omega))
    (c _ _ _ _ (p 1 (by omega)) (c _ _ _ _ (p 0 (by omega)) h))))))) z hz

theorem cells_ws_congr (m₁ m₂ : Memory) (ws : List (BitVec 64 × BitVec 64)) (z : BitVec 64)
    (h : ∀ y, (y = z ∨ Written ws y) → m₁.cells y = m₂.cells y) :
    (wsApply m₁ ws).cells z = (wsApply m₂ ws).cells z := by
  induction ws generalizing m₁ m₂ with
  | nil => exact h z (Or.inl rfl)
  | cons e ws ih =>
    obtain ⟨a, v⟩ := e
    show (wsApply (m₁.write64 a v) ws).cells z = (wsApply (m₂.write64 a v) ws).cells z
    apply ih
    intro y hy
    refine cells_write64_congr m₁ m₂ a v (fun y => y = z ∨ Written ((a, v) :: ws) y)
      (fun i hi => Or.inr ⟨(a, v), List.mem_cons_self, i, hi, rfl⟩) h y ?_
    rcases hy with hy | ⟨e, he, i, hi, hz⟩
    · exact Or.inl hy
    · exact Or.inr ⟨e, List.mem_cons_of_mem _ he, i, hi, hz⟩

theorem perm_write64 (m : Memory) (a x v : BitVec 64) : (m.write64 a v).perm x = m.perm x := by
  unfold Mem.write64; simp only [XQ789.perm_write8]

theorem perm_ws (m : Memory) (ws : List (BitVec 64 × BitVec 64)) (x : BitVec 64) :
    (wsApply m ws).perm x = m.perm x := by
  induction ws generalizing m with
  | nil => rfl
  | cons e ws ih => obtain ⟨a, v⟩ := e; exact (ih _).trans (perm_write64 _ _ _ _)

theorem metaReadable_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8)
    (h : m.metaReadable x = true) : (m.write8 a v).metaReadable x = true := by
  unfold Mem.metaReadable Mem.write8
  by_cases e : x = a
  · subst e
    simp only [if_true]
    rcases m.cells x with _ | ⟨_ | ⟨p, w⟩, c⟩ <;> rfl
  · simp only [if_neg e]; exact h

theorem metaReadable_ws (m : Memory) (ws : List (BitVec 64 × BitVec 64)) (x : BitVec 64)
    (h : m.metaReadable x = true) : (wsApply m ws).metaReadable x = true := by
  induction ws generalizing m with
  | nil => exact h
  | cons e ws ih =>
    obtain ⟨a, v⟩ := e
    apply ih
    unfold Mem.write64
    simp only []
    repeat apply metaReadable_write8
    exact h

theorem read8_of_cells {m₁ m₂ : Memory} {x : BitVec 64} (h : m₁.cells x = m₂.cells x) :
    m₁.read8 x = m₂.read8 x := by unfold Mem.read8; rw [h]
theorem vmMeta_of_cells {m₁ m₂ : Memory} {x : BitVec 64} (h : m₁.cells x = m₂.cells x) :
    m₁.vmMeta x = m₂.vmMeta x := by unfold Mem.vmMeta; rw [h]

/-! ## The two prologues' stores and the method's entry state -/

theorem ws_range : ∀ e ∈ WS, ∀ i, i < 8 →
    0x7fffffeffe40 ≤ (e.1 + BitVec.ofNat 64 i).toNat ∧
      (e.1 + BitVec.ofNat 64 i).toNat < 0x7fffffefff00 := by decide

theorem written_range {z : BitVec 64} (h : Written WS z) :
    0x7fffffeffe40 ≤ z.toNat ∧ z.toNat < 0x7fffffefff00 := by
  obtain ⟨e, he, i, hi, rfl⟩ := h
  exact ws_range e he i hi

theorem not_written {z : BitVec 64} (h : z.toNat < 0x7fffffeffe40 ∨ 0x7fffffefff00 ≤ z.toNat) :
    ¬ Written WS z := fun hw => by have := written_range hw; omega


end XClr.B
end

section
-- module Solutions.XClr.B1K
/-! # B1K: the kernel evaluations of the prefix, one per file (each about 12 s; several in one
file were much slower) -/

open Arm64 ChachaPolyCt Arm64Ct

namespace XClr.B

open Conc

theorem map_range_getD {f : Nat → BitVec 64} {L : List (BitVec 64)}
    (h : (List.range 32).map f = L) (i : Nat) (hi : i < 32) : f i = L.getD i 0#64 := by
  rw [← h, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

theorem rg_of {key : Nat → BitVec 8}
    (h : (List.range 32).map (fun i => (Rg key).read (BitVec.ofNat 5 i)) = RL) (i : Nat)
    (hi : i < 32) : (Rg key).read (BitVec.ofNat 5 i) = RL.getD i 0#64 :=
  map_range_getD (f := fun i => (Rg key).read (BitVec.ofNat 5 i)) h i hi

end XClr.B
end

section
-- module Solutions.XClr.B2
/-!
# B2: the memory at the method's entry

`Mmem key` is `mem0 key` with the prologues' stores, all in `[0x7fffffeffe40, 0x7fffffefff00)`.
Permissions are `permAt`, every byte is readable as VM metadata goes, and away from the key the
cells do not depend on the key (`cellsM_k1`), so concrete facts are evaluated for `k1`.
-/

open Arm64 ChachaPolyCt Arm64Ct

set_option maxRecDepth 100000

namespace XClr.B

open Conc

theorem permM (key) (a : BitVec 64) : (Mmem key).perm a = permAt a.toNat := by
  unfold Mmem; rw [perm_ws, perm0]

theorem metaM (key) (a : BitVec 64) : (Mmem key).metaReadable a = true :=
  metaReadable_ws _ _ _ (metaReadable0 _ _)

theorem isRwM (key) {a : BitVec 64} (h : permAt a.toNat = some Perm.rw) : IsRw (Mmem key) a :=
  ⟨by rw [permM, h], metaM _ _⟩

theorem readableM (key) {a : BitVec 64} (h : permAt a.toNat = some Perm.rw) :
    IsReadable (Mmem key) a :=
  ⟨⟨Perm.rw, by rw [permM, h], rfl⟩, metaM _ _⟩

theorem cellsM_off (key) {a : BitVec 64}
    (h : a.toNat < 0x7fffffeffe40 ∨ 0x7fffffefff00 ≤ a.toNat) :
    (Mmem key).cells a = (mem0 key).cells a :=
  cells_ws _ _ _ (not_written h)

theorem read8M_off (key) {a : BitVec 64}
    (h : a.toNat < 0x7fffffeffe40 ∨ 0x7fffffefff00 ≤ a.toNat) :
    (Mmem key).read8 a = (mem0 key).read8 a :=
  read8_of_cells (cellsM_off key h)

theorem cells0_nonkey (k k' : Nat → BitVec 8) {a : BitVec 64} (h : ¬ KeyR a) :
    (mem0 k).cells a = (mem0 k').cells a := by
  rw [cells_eq, cells_eq]; unfold cellAt; rw [byteAt_nonkey k k' h]

theorem cellsM_nonkey (k k' : Nat → BitVec 8) {a : BitVec 64} (h : ¬ KeyR a) :
    (Mmem k).cells a = (Mmem k').cells a := by
  apply cells_ws_congr
  rintro y (rfl | hy)
  · exact cells0_nonkey k k' h
  · apply cells0_nonkey
    have := written_range hy
    unfold KeyR; omega

theorem read8M_nonkey (k k' : Nat → BitVec 8) {a : BitVec 64} (h : ¬ KeyR a) :
    (Mmem k).read8 a = (Mmem k').read8 a := read8_of_cells (cellsM_nonkey k k' h)

theorem vmMetaM (k k' : Nat → BitVec 8) (a : BitVec 64) :
    (Mmem k).vmMeta a = (Mmem k').vmMeta a := by
  by_cases h : KeyR a
  · unfold KeyR at h
    rw [vmMeta_of_cells (cellsM_off k (by omega)), vmMeta_of_cells (cellsM_off k' (by omega)),
      vmMeta0, vmMeta0]
  · exact vmMeta_of_cells (cellsM_nonkey k k' h)

theorem readLe_congr {m₁ m₂ : Memory} : ∀ (n : Nat) (a : BitVec 64),
    (∀ i, i < n → m₁.read8 (a + BitVec.ofNat 64 i) = m₂.read8 (a + BitVec.ofNat 64 i)) →
    readLe m₁ a n = readLe m₂ a n := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro a h
    unfold readLe
    have h0 := h 0 (by omega)
    rw [BitVec.add_zero] at h0
    rw [h0, ih (a + 1#64) (fun i hi => by
      have := h (i + 1) (by omega)
      rwa [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
        ← BitVec.ofNat_add, Nat.add_comm 1 i])]

/-- A little-endian read away from the key does not depend on the key. -/
theorem readLeM (key) (a : BitVec 64) (n : Nat)
    (h : ∀ i, i < n → ¬ KeyR (a + BitVec.ofNat 64 i)) :
    readLe (Mmem key) a n = readLe (Mmem k1) a n :=
  readLe_congr n a (fun i hi => read8M_nonkey _ _ (h i hi))

theorem read64M (key) (a : BitVec 64) (h : ∀ i, i < 8 → ¬ KeyR (a + BitVec.ofNat 64 i)) :
    (Mmem key).read64 a = (Mmem k1).read64 a :=
  XQ789.read64_congr (P := fun y => ¬ KeyR y) (fun y hy => read8M_nonkey _ _ hy) a h

/-- Bytes `[a, a + n)` with `a + n` below the key or `a` above it. -/
theorem nokey_of (a : BitVec 64) (n : Nat)
    (h : a.toNat + n ≤ 0x600000000008 ∨ (0x600000000028 ≤ a.toNat ∧ a.toNat + n < 2 ^ 64)) :
    ∀ i, i < n → ¬ KeyR (a + BitVec.ofNat 64 i) := by
  intro i hi
  unfold KeyR
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

end XClr.B
end

section
-- module Solutions.XClr.B3
/-!
# B3: the method's entry `Mst key`: `ImageLoaded`, `EnvOk`, the parameter `pB`, `LowEq`

`pB`: the context, one iovec (`out = in = bufs`, length 0) and one AD entry `(NULL, 0)` on the
seal frame, the tag `(bufs, 16)`, the cell `out_len = bufs + 0x100`, the nonce `(bufs + 0x200, 24)`;
the key is the only secret; one live block (the context), no queue blocks, large credits.
-/

open Arm64 ChachaPolyCt ChachaPolyClear Arm64Ct ChachaPolyBoringssl

set_option maxRecDepth 100000

namespace XClr.B

open Conc

theorem notImg {a : BitVec 64} (h : 0x1012000 ≤ a.toNat) : ¬ InImage a := by
  unfold InImage InRange
  rw [show (0x1000000#64).toNat = 0x1000000 from rfl]; omega

/-! ## `ImageLoaded`, `EnvOk` -/

theorem read8M_low (key) {a : BitVec 64} (h : a.toNat < 0x7fffffeffe40) {p : Perm}
    (hp : permAt a.toNat = some p) : (Mmem key).read8 a = byteAt key a.toNat := by
  rw [read8M_off key (Or.inl h), read8_of_perm key a hp]

theorem imageLoadedM (key) : ImageLoaded (Mst key) := by
  refine ⟨?_, ?_⟩
  · intro r hr hf i hi
    simp only [scriptImg, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · simp only [fileBytes, List.length_map, List.length_range] at hi
      have ha : (0x1000000#64 + BitVec.ofNat 64 i).toNat = 0x1000000 + i :=
        toNat_add_ofNat _ _ (by rw [show (0x1000000#64).toNat = 0x1000000 from rfl]; omega)
      have hp : permAt (0x1000000#64 + BitVec.ofNat 64 i).toNat = some segRO := by
        rw [ha]; unfold permAt; rw [if_pos (by omega)]
      refine ⟨by show (Mmem key).perm _ = _; rw [permM, hp]; rfl, metaM _ _, ?_⟩
      show (Mmem key).read8 _ = _
      rw [read8M_low _ (by omega) hp, ha, fileBytes_getD hi]
      unfold byteAt fixByte
      rw [if_neg (by omega), if_pos (by omega)]
      exact congrArg scriptElfAt (by omega)
    · simp only [fileBytes, List.length_map, List.length_range] at hi
      have ha : (0x1001000#64 + BitVec.ofNat 64 i).toNat = 0x1001000 + i :=
        toNat_add_ofNat _ _ (by rw [show (0x1001000#64).toNat = 0x1001000 from rfl]; omega)
      have hp : permAt (0x1001000#64 + BitVec.ofNat 64 i).toNat = some segRX := by
        rw [ha]; unfold permAt; rw [if_neg (by omega), if_pos (by omega)]
      refine ⟨by show (Mmem key).perm _ = _; rw [permM, hp]; rfl, metaM _ _, ?_⟩
      show (Mmem key).read8 _ = _
      rw [read8M_low _ (by omega) hp, ha, fileBytes_getD hi]
      unfold byteAt fixByte
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      exact congrArg scriptElfAt (by omega)
    · exact absurd hf (by decide)
    · exact absurd hf (by decide)
  · intro i hi
    simp only [gotLen] at hi
    have ha : (gotAddr + BitVec.ofNat 64 i).toNat = 0x100fe10 + i :=
      toNat_add_ofNat _ _ (by rw [show gotAddr.toNat = 0x100fe10 from rfl]; omega)
    have hp : permAt (gotAddr + BitVec.ofNat 64 i).toNat = some Perm.rw := by
      rw [ha]; unfold permAt; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    refine ⟨by show (Mmem key).perm _ = _; rw [permM, hp], metaM _ _, ?_⟩
    show (Mmem key).read8 _ = _
    rw [read8M_low _ (by omega) hp, ha,
      scriptElf_getD (by simp only [gotOff, scriptElfLen]; omega)]
    unfold byteAt fixByte
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    exact congrArg scriptElfAt (by simp only [gotOff]; omega)

theorem envOkM (key) : EnvOk (Mst key) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro a ha
    unfold InWritableImage InRange at ha
    rw [show (0x100fe10#64).toNat = 0x100fe10 from rfl,
      show (0x1010e78#64).toNat = 0x1010e78 from rfl] at ha
    apply isRwM
    unfold permAt; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  · intro a ha
    unfold InVmlock InRange vmlockAddr at ha
    rw [show (0x1011e20#64).toNat = 0x1011e20 from rfl] at ha
    show (Mmem key).read8 a = _
    rw [read8M_low key (by omega) (p := Perm.rw)
      (by unfold permAt; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)])]
    unfold byteAt fixByte
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem got_hooks : ∀ i, i < 16 → scriptElfAt (0xde30 + i) = 0#8 := by decide

theorem osslHooksOffM (key) : OsslHooksOff (Mst key) := by
  intro a ha
  unfold OsslHookBytes InRange osslHooksAddr at ha
  rw [show (0x100fe30#64).toNat = 0x100fe30 from rfl] at ha
  have hp : permAt a.toNat = some Perm.rw := by
    unfold permAt; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  refine ⟨readableM key hp, ?_⟩
  show (Mmem key).read8 a = _
  rw [read8M_low key (by omega) hp]
  unfold byteAt fixByte
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  have := got_hooks (a.toNat - 0x100fe30) (by omega)
  rw [show 0xde30 + (a.toNat - 0x100fe30) = a.toNat - 0x1002000 by omega] at this
  exact this

/-! ## The registers -/

theorem rgM {key : Nat → BitVec 8}
    (hR : (List.range 32).map (fun i => (Rg key).read (BitVec.ofNat 5 i)) = RL) (i : Nat)
    (hi : i < 32) : (Mst key).regs.read (BitVec.ofNat 5 i) = RL.getD i 0#64 :=
  rg_of hR i hi

theorem regs_eq {k k' : Nat → BitVec 8}
    (h : (List.range 32).map (fun i => (Rg k).read (BitVec.ofNat 5 i)) = RL)
    (h' : (List.range 32).map (fun i => (Rg k').read (BitVec.ofNat 5 i)) = RL) (i : BitVec 5) :
    (Mst k).regs.read i = (Mst k').regs.read i := by
  have e : i = BitVec.ofNat 5 i.toNat := by simp
  rw [e, rgM h _ i.isLt, rgM h' _ i.isLt]

/-! ## `LowEq` -/

theorem lowEqM {k k' : Nat → BitVec 8}
    (h : (List.range 32).map (fun i => (Rg k).read (BitVec.ofNat 5 i)) = RL)
    (h' : (List.range 32).map (fun i => (Rg k').read (BitVec.ofNat 5 i)) = RL) :
    LowEq (Secrets.memOnly (CtxKey ctxQ)) (Mst k) (Mst k') := by
  refine ⟨fun i _ => regs_eq h h' i, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, ?_, ?_, ?_,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · intro a; show (Mmem k).perm a = (Mmem k').perm a; rw [permM, permM]
  · intro a; exact vmMetaM k k' a
  · intro a ha
    change ¬ InRange (ctxQ + 8#64) 32 a at ha
    unfold InRange at ha
    rw [show (ctxQ + 8#64).toNat = 0x600000000008 from rfl] at ha
    exact read8M_nonkey k k' (by unfold KeyR; omega)

end XClr.B
end

section
-- module Solutions.XClr.B4
/-!
# B4: the method's precondition `XSealPre HInv0 EInv0 env0 pB (Mst key)`
-/

open Arm64 ChachaPolyCt ChachaPolyClear Arm64Ct ChachaPolyBoringssl

set_option maxRecDepth 100000

namespace XClr.B

open Conc

theorem shape_eq : glueSealShape pB =
    { args := [0x600000000000#64, 0x7fffffeffeb8#64, 1#64, 0x600000001000#64, 16#64,
        0x600000001100#64, 0x600000001200#64, 24#64, 0x7fffffeffea8#64, 1#64],
      ins := [(0x600000001200#64, 24), (0#64, 0), (0x600000001000#64, 0)],
      outs := [(0x600000001000#64, 0), (0x600000001000#64, 16)],
      cells := [0x600000001100#64],
      arrays := [(0x7fffffeffeb8#64, 24), (0x7fffffeffea8#64, 16)],
      allocs := [], need := 24576, inplace := [(0, 2)] } := rfl

/-- The stack below the method's entry: `[0x7fffffef0000, 0x7fffffeffe40)`. -/
theorem stackBelowM (key) (a : BitVec 64) :
    stackBelow pB.stackLo (Mst key).sp a ↔ 0x7fffffef0000 ≤ a.toNat ∧ a.toNat < 0x7fffffeffe40 :=
  Iff.rfl

theorem inBuf_iff (x : Buf) (a : BitVec 64) : InBuf x a ↔ x.1.toNat ≤ a.toNat ∧ a.toNat < x.1.toNat + x.2 :=
  Iff.rfl

theorem env0_others (a : BitVec 64) : env0.others a ↔ ¬ InImage a ∧ ¬ InRange ctxQ 576 a :=
  Iff.rfl

theorem callerMem_of {a : BitVec 64} (h : 0x1012000 ≤ a.toNat)
    (h2 : a.toNat < 0x600000000000 ∨ 0x600000000240 ≤ a.toNat) :
    CallerMem env0 pB.L pB.O a := by
  refine Or.inr ⟨notImg h, ?_⟩
  unfold InRange; rw [show ctxQ.toNat = 0x600000000000 from rfl]; omega

theorem all_bufy : ∀ x ∈ (glueSealShape pB).all, ∀ a, InBuf x a → Bufy a := by
  rw [shape_eq]
  intro x hx a ha
  simp only [Shape.all, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    List.mem_cons, List.not_mem_nil, or_false, cellBuf] at hx
  rw [inBuf_iff] at ha
  unfold Bufy
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [BitVec.toNat_ofNat] at ha <;> omega

theorem disj (x y : Buf) (h : x.1.toNat + x.2 ≤ y.1.toNat ∨ y.1.toNat + y.2 ≤ x.1.toNat ∨
    x.2 = 0 ∨ y.2 = 0) : BufDisjoint x y := by
  intro a hx hy
  rw [inBuf_iff] at hx hy
  omega

theorem disj_of_B {x y : Buf} (h : disjB x y = true) : BufDisjoint x y :=
  disj x y (by simp only [disjB, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h; omega)

theorem outs_ins_B : ∀ j (hj : j < (glueSealShape pB).outs.length) k
    (hk : k < (glueSealShape pB).ins.length),
    disjB (glueSealShape pB).outs[j] (glueSealShape pB).ins[k] = true := by decide

theorem outs_cells_B : ∀ o ∈ (glueSealShape pB).outs ++ (glueSealShape pB).ins,
    ∀ x ∈ List.map cellBuf (glueSealShape pB).cells ++ (glueSealShape pB).arrays,
    disjB o x = true := by decide

set_option maxHeartbeats 1000000 in
theorem apiPreM {key : Nat → BitVec 8}
    (hR : (List.range 32).map (fun i => (Rg key).read (BitVec.ofNat 5 i)) = RL) :
    ApiPre HInv0 EInv0 env0 pB (glueSealShape pB) (Mst key) := by
  have hsp : (Mst key).sp.toNat = 0x7fffffeffe40 := rfl
  refine ⟨?_, trivial, by simp [pB], by decide, by decide, by decide, Nat.le_refl _,
    by simp [shape_eq], osslHooksOffM key, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · -- the heap instance
    refine ⟨List.pairwise_singleton _ _, fun e he => ?_⟩
    simp only [pB, List.mem_cons, List.not_mem_nil, or_false] at he
    subst he
    refine ⟨by decide, fun a ha => ?_⟩
    unfold InRange at ha
    simp only [BitVec.toNat_ofNat] at ha
    refine ⟨isRwM key (permAt_ctx (by omega)), fun h => h.2 ?_, notImg (by omega)⟩
    unfold InRange; rw [show ctxQ.toNat = 0x600000000000 from rfl]; omega
  · -- arguments
    refine ⟨fun i hi h8 _ => ?_, fun j hj => ?_⟩
    · rw [rgM hR i (by omega)]
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · have hl : (glueSealShape pB).args.length = 10 := rfl
      have hj' : j = 0 ∨ j = 1 := by omega
      rcases hj' with rfl | rfl
      · show readLe (Mmem key) (0x7fffffeffe40#64 + BitVec.ofNat 64 (8 * 0)) 8 =
          (0x7fffffeffea8#64).toNat
        rw [readLeM key _ _ (nokey_of _ _ (Or.inr ⟨by decide, by decide⟩))]; decide +kernel
      · show readLe (Mmem key) (0x7fffffeffe40#64 + BitVec.ofNat 64 (8 * 1)) 8 = (1#64).toNat
        rw [readLeM key _ _ (nokey_of _ _ (Or.inr ⟨by decide, by decide⟩))]; decide +kernel
  · rw [shape_eq]; decide
  · -- inputs and arrays readable
    intro x hx a ha
    have hb := all_bufy x (by
      simp only [Shape.all, List.mem_append] at hx ⊢
      rcases hx with h | h
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inr h) a ha
    unfold Bufy at hb
    apply readableM
    rcases hb with hb | hb
    · exact permAt_buf hb
    · exact permAt_stack (by omega)
  · -- outputs and cells writable
    intro x hx a ha
    have hb := all_bufy x (by
      simp only [Shape.all, List.mem_append] at hx ⊢
      rcases hx with h | h
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)) a ha
    unfold Bufy at hb
    apply isRwM
    rcases hb with hb | hb
    · exact permAt_buf hb
    · exact permAt_stack (by omega)
  · -- caller memory, away from the stack below `sp`, the stack arguments and the context
    intro x hx a ha
    have hb := all_bufy x hx a ha
    unfold Bufy at hb
    refine ⟨callerMem_of (by omega) (by omega), fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [stackBelowM] at h; omega
    · unfold StackArgBytes InRange at h
      rw [shape_eq, hsp] at h
      simp only [List.length_cons, List.length_nil] at h
      omega
    · unfold CtxObj InRange ctxSize at h
      simp only [pB, BitVec.toNat_ofNat] at h
      omega
  · rw [shape_eq]
    exact List.pairwise_pair.2 (disj_of_B (by decide))
  · intro j hj k hk
    left
    exact disj_of_B (outs_ins_B j hj k hk)
  · intro o ho x hx
    exact disj_of_B (outs_cells_B o ho x hx)
  · rw [shape_eq]; simp
  · rw [shape_eq]
    intro c hc x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc hx
    subst hc
    apply disj
    rcases hx with rfl | rfl <;> simp [cellBuf]
  · -- secrets in caller memory
    intro a ha
    change InRange (ctxQ + 8#64) 32 a at ha
    unfold InRange at ha
    rw [show (ctxQ + 8#64).toNat = 0x600000000008 from rfl] at ha
    refine Or.inl ⟨⟨(0x600000000000#64, 576), by simp [pB], ?_⟩, fun ⟨e, he, _⟩ => by
      simp [pB] at he⟩
    unfold InRange; simp only [BitVec.toNat_ofNat]; omega
  · intro x hx a ha hs
    change InRange (ctxQ + 8#64) 32 a at hs
    unfold InRange at hs
    rw [show (ctxQ + 8#64).toNat = 0x600000000008 from rfl] at hs
    have hb := all_bufy x (by
      simp only [Shape.all, List.mem_append] at hx ⊢
      rcases hx with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h) a ha
    unfold Bufy at hb
    omega
  · intro a ha
    unfold StackArgBytes InRange at ha
    rw [shape_eq, hsp] at ha
    simp only [List.length_cons, List.length_nil] at ha
    refine ⟨fun hs => ?_, readableM key (permAt_stack (by omega))⟩
    change InRange (ctxQ + 8#64) 32 a at hs
    unfold InRange at hs
    rw [show (ctxQ + 8#64).toNat = 0x600000000008 from rfl] at hs
    omega
  · intro i _ _ h; exact h
  · intro h; exact h
  · refine ⟨by rw [hsp]; decide, by rw [hsp]; decide, fun a ha => ?_⟩
    rw [stackBelowM] at ha
    exact ⟨isRwM key (permAt_stack (by omega)), notImg (by omega)⟩
  · intro a ha
    rw [stackBelowM] at ha
    rw [env0_others]
    refine ⟨notImg (by omega), ?_⟩
    unfold InRange; rw [show ctxQ.toNat = 0x600000000000 from rfl]; omega

theorem gluePreM (key) : GluePre pB (Mst key) := by
  refine ⟨⟨by decide, (0x600000000000#64, 576), by simp [pB], by simp [pB], fun a h => h.2⟩,
    ?_, by decide, ?_, ?_, by decide, by decide⟩
  · show ((Mmem key).read8 (0x600000000000#64 + 568#64)).toNat = 16
    rw [read8M_nonkey key k1 (by unfold KeyR; decide)]
    decide +kernel
  · intro i hi
    simp only [pB, List.length_cons, List.length_nil] at hi
    have : i = 0 := by omega
    subst this
    show readLe (Mmem key) (0x7fffffeffeb8#64 + BitVec.ofNat 64 (24 * 0)) 8 =
        (0x600000001000#64).toNat ∧
      readLe (Mmem key) (0x7fffffeffeb8#64 + BitVec.ofNat 64 (24 * 0 + 8)) 8 =
        (0x600000001000#64).toNat ∧
      readLe (Mmem key) (0x7fffffeffeb8#64 + BitVec.ofNat 64 (24 * 0 + 16)) 8 = 0
    rw [readLeM key _ _ (nokey_of _ _ (Or.inr ⟨by decide, by decide⟩)),
      readLeM key _ _ (nokey_of _ _ (Or.inr ⟨by decide, by decide⟩)),
      readLeM key _ _ (nokey_of _ _ (Or.inr ⟨by decide, by decide⟩))]
    decide +kernel
  · intro i hi
    simp only [pB, List.length_cons, List.length_nil] at hi
    have : i = 0 := by omega
    subst this
    show readLe (Mmem key) (0x7fffffeffea8#64 + BitVec.ofNat 64 (16 * 0)) 8 = (0#64).toNat ∧
      readLe (Mmem key) (0x7fffffeffea8#64 + BitVec.ofNat 64 (16 * 0 + 8)) 8 = 0
    rw [readLeM key _ _ (nokey_of _ _ (Or.inr ⟨by decide, by decide⟩)),
      readLeM key _ _ (nokey_of _ _ (Or.inr ⟨by decide, by decide⟩))]
    decide +kernel

theorem xsealPreM {key : Nat → BitVec 8}
    (hR : (List.range 32).map (fun i => (Rg key).read (BitVec.ofNat 5 i)) = RL) :
    XQ791.XSealPre HInv0 EInv0 env0 pB (Mst key) := by
  refine ⟨envOkM key, rfl, show (0x7fffffeffe40#64).toNat % 16 = 0 by decide, ?_, apiPreM hR, rfl, gluePreM key⟩
  rw [show (Mst key).regs.read 30 = RL.getD 30 0#64 from rgM hR 30 (by omega)]
  decide

end XClr.B
end

section
-- module Solutions.XClr.B5
/-!
# B5: from the method's return (0x1005660) to `EVP_AEAD_CTX_seal`'s return

```
EVP_AEAD_CTX_sealv:
0x1005660  cbz  w0, 0x10055d4          (w0 = 1: not taken)
0x1005664  mov  w0, #1
0x1005668  b    0x1005620
0x1005620  ldp  x20, x19, [sp, #0x40]
0x1005624  ldp  x22, x21, [sp, #0x30]
0x1005628  ldp  x24, x23, [sp, #0x20]
0x100562c  ldp  x29, x30, [sp, #0x10]
0x1005630  add  sp, sp, #0x50
0x1005634  ret                         (to 0x1005490)
EVP_AEAD_CTX_seal:
0x1005490  cbz  w0, 0x10054a8          (not taken)
0x1005494  ldr  x8, [x19]              (x19 = out_len)
0x1005498  mov  w0, #1
0x100549c  add  x8, x8, x22
0x10054a0  str  x8, [x19]
0x10054a4  b    0x10054c4
0x10054c4  ldp  x20, x19, [sp, #0x60]
0x10054c8  ldp  x22, x21, [sp, #0x50]
0x10054cc  ldp  x29, x30, [sp, #0x40]
0x10054d0  add  sp, sp, #0x70
0x10054d4  ret                         (to 0x1002d50)
```

The only store is to `*out_len`; the stop state's memory is the method's return memory with one
doubleword written at `out_len` (`SufOut`).
-/

open Arm64 ChachaPolyCt Arm64Ct

set_option maxRecDepth 1000000

namespace XClr.B

open XQ789 XQ789.SealErr XQ791.SealAsm1

theorem exec_cbz32_nz (s : State) (off : BitVec 64) (h : s.regs.read 0#5 = 1#64) :
    execInstPure (.cbz .W32 false (.gpr 0#5) off) s = { s with pc := s.pc + 4#64 } := by
  simp [execInstPure, CpuState.readReg, CpuState.readReg32, CpuState.readReg64,
    CpuState.advancePC, h]

theorem exec_addr (s : State) (d n m : BitVec 5) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr m) .LSL 0) s
      = { s with regs := s.regs.write d (s.regs.read n + s.regs.read m), pc := s.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, shiftVal, shift64, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, hm, addWC_add]

theorem rwN_of {m : Memory} (a : BitVec 64) (h : ∀ x : BitVec 64, a.toNat ≤ x.toNat →
    x.toNat < a.toNat + 8 → IsRw m x) (ha : a.toNat + 8 < 2 ^ 64) : RwN m a 8 := by
  intro i hi
  apply h <;> rw [toNat_add_of _ _ (by omega)] <;> omega

set_option maxHeartbeats 4000000 in
theorem suffix {k : State → State} (s₀ T : Bool → State) (Q : (Bool → State) → Prop)
    (h : SufIn T) (hra : ∀ b, (s₀ b).regs.read 30 = 0x1002d50#64)
    (hsp₀ : ∀ b, (s₀ b).sp = 0x7fffffefff00#64)
    (hQ : ∀ S', SufOut T S' → Q S') : Reach k s₀ T Q := by
  have hne : ∀ (pc : BitVec 64), pc ≠ 0x1002d50#64 → ∀ b, pc ≠ (s₀ b).regs.read 30 :=
    fun pc hp b => by rw [hra b]; exact hp
  have spo : ∀ b (x : BitVec 64), x.toNat ≤ 0x7fffffefff00 → x.toNat ≤ (s₀ b).sp.toNat :=
    fun b x hx => by rw [hsp₀ b]; exact hx
  have rwS : ∀ b (a : BitVec 64), 0x7fffffeffe40 ≤ a.toNat → a.toNat + 8 ≤ 0x7fffffefff00 →
      RwN (T b).mem a 8 := fun b a h1 h2 =>
    rwN_of a (fun x hx1 hx2 => h.rw b x (by omega) (by omega)) (by omega)
  -- cbz w0
  refine stepA 0x1005660#64 18016 (.cbz .W32 false (.gpr 0#5) 0xffffffffffffff74#64)
    (fun _ t => { t with pc := 0x1005664#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    h.good h.pc (hne _ (by decide)) (fun b => by rw [exec_cbz32_nz _ _ (h.x0 b), h.pc b]; rfl) ?_
  -- mov w0, #1
  refine stepA 0x1005664#64 18020 (.moveWide .W32 .MOVZ (.gpr 0#5) 0x0001#16 0)
    (fun _ t => { t with regs := t.regs.write 0#5 1#64, pc := 0x1005668#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    h.good (fun _ => rfl) (hne _ (by decide)) (fun b => by rw [exec_movz32 _ _ _ rfl]; rfl) ?_
  -- b 0x1005620
  refine stepA 0x1005668#64 18024 (.b 0xffffffffffffffb8#64)
    (fun _ t => { t with pc := t.pc + 0xffffffffffffffb8#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    h.good (fun _ => rfl) (hne _ (by decide)) (fun b => exec_b _ _) ?_
  show Reach k s₀ (fun b => { T b with
    regs := ((T b).regs.write 0#5 1#64),
    pc := 0x1005668#64 + 0xffffffffffffffb8#64 }) Q
  have pcb : (0x1005668#64 : BitVec 64) + 0xffffffffffffffb8#64 = 0x1005620#64 := by decide
  have al : ∀ b, (T b).spAligned = true := fun b => by
    unfold CpuState.spAligned; rw [h.sp b]; decide
  have ea : ∀ b (off : BitVec 64) (R : RegFile) (pc : BitVec 64),
      evalAddrMode ({ T b with regs := R, pc := pc } : State) (.Offset .sp off) =
        (0x7fffffeffe40#64 + off, none) := fun b off R pc => by
    simp only [evalAddrMode, CpuState.readReg64, h.sp b]
  -- ldp x20, x19, [sp, #0x40]
  refine stepLdp 0x1005620#64 17952 20#5 19#5 (.Offset .sp 0x40#64) 0x7fffffeffe80#64
    (fun _ => 16#64) (fun _ => 0x600000001100#64)
    rfl rfl (by decide) (by decide) rfl rfl h.good (fun _ => pcb) (hne _ (by decide)) al
    (fun b => ea b _ _ _)
    (fun b => rwS b _ (by decide) (by decide)) (fun b => rwS b _ (by decide) (by decide))
    h.m80 (fun b => h.m88 b) ?_
  show Reach k s₀ (fun b => { T b with
    regs := ((((T b).regs.write 0#5 1#64).write 20#5 16#64).write 19#5 0x600000001100#64),
    pc := 0x1005624#64 }) Q
  -- ldp x22, x21, [sp, #0x30]
  refine stepLdp 0x1005624#64 17956 22#5 21#5 (.Offset .sp 0x30#64) 0x7fffffeffe70#64
    (fun _ => 0#64) (fun _ => 0x600000001000#64)
    rfl rfl (by decide) (by decide) rfl rfl h.good (fun _ => rfl) (hne _ (by decide)) al
    (fun b => ea b _ _ _)
    (fun b => rwS b _ (by decide) (by decide)) (fun b => rwS b _ (by decide) (by decide))
    h.m70 (fun b => h.m78 b) ?_
  show Reach k s₀ (fun b => { T b with
    regs := ((((((T b).regs.write 0#5 1#64).write 20#5 16#64).write 19#5 0x600000001100#64).write
      22#5 0#64).write 21#5 0x600000001000#64),
    pc := 0x1005628#64 }) Q
  -- ldp x24, x23, [sp, #0x20]
  refine stepLdp 0x1005628#64 17960 24#5 23#5 (.Offset .sp 0x20#64) 0x7fffffeffe60#64
    (fun _ => 0#64) (fun _ => 0#64)
    rfl rfl (by decide) (by decide) rfl rfl h.good (fun _ => rfl) (hne _ (by decide)) al
    (fun b => ea b _ _ _)
    (fun b => rwS b _ (by decide) (by decide)) (fun b => rwS b _ (by decide) (by decide))
    h.m60 (fun b => h.m68 b) ?_
  -- ldp x29, x30, [sp, #0x10]
  refine stepLdp (S := fun b => { T b with
      regs := ((((((((T b).regs.write 0#5 1#64).write 20#5 16#64).write 19#5
        0x600000001100#64).write 22#5 0#64).write 21#5 0x600000001000#64).write 24#5 0#64).write
        23#5 0#64),
      pc := 0x100562c#64 })
    0x100562c#64 17964 29#5 30#5 (.Offset .sp 0x10#64) 0x7fffffeffe50#64
    (fun _ => 0x7fffffeffed0#64) (fun _ => 0x1005490#64)
    rfl rfl (by decide) (by decide) rfl rfl h.good (fun _ => rfl) (hne _ (by decide)) al
    (fun b => ea b _ _ _)
    (fun b => rwS b _ (by decide) (by decide)) (fun b => rwS b _ (by decide) (by decide))
    h.m50 (fun b => h.m58 b) ?_
  -- add sp, sp, #0x50
  refine stepA 0x1005630#64 17968 (.addSubImm .W64 .ADD .sp .sp 0x050#12 false)
    (fun _ t => { t with sp := 0x7fffffeffe90#64, pc := 0x1005634#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    h.good (fun _ => rfl) (hne _ (by decide))
    (fun b => by rw [exec_addsp]; simp only [h.sp b, BitVec.reduceAdd, BitVec.reduceZeroExtend])
    ?_ (hspf := fun b _ => spo b 0x7fffffeffe90#64 (by decide))
  -- ret
  refine stepA 0x1005634#64 17972 (.ret (.gpr 30#5))
    (fun _ t => { t with pc := 0x1005490#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    h.good (fun _ => rfl) (hne _ (by decide))
    (fun b => by rw [exec_ret]; simp (config := { decide := true }) only [rd_write, ↓reduceIte])
    ?_
  -- the state at `EVP_AEAD_CTX_seal`'s 0x1005490
  show Reach k s₀ (fun b => { T b with
    regs := ((((((((((T b).regs.write 0#5 1#64).write 20#5 16#64).write 19#5
      0x600000001100#64).write 22#5 0#64).write 21#5 0x600000001000#64).write 24#5 0#64).write
      23#5 0#64).write 29#5 0x7fffffeffed0#64).write 30#5 0x1005490#64),
    sp := (0x7fffffeffe90#64),
    pc := 0x1005490#64 }) Q
  -- cbz w0
  refine stepA 0x1005490#64 17552 (.cbz .W32 false (.gpr 0#5) 0x18#64)
    (fun _ t => { t with pc := 0x1005494#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    h.good (fun _ => rfl) (hne _ (by decide))
    (fun b => by
      rw [exec_cbz32_nz _ _ (by simp (config := { decide := true }) only [rd_write, ↓reduceIte])]
      rfl)
    ?_
  -- ldr x8, [x19]
  refine stepLdrR 0x1005494#64 17556 8#5 (.Offset (.gpr 19#5) 0#64) 0x600000001100#64
    (fun b => (T b).mem.read64 0x600000001100#64)
    rfl rfl (by decide) (by decide) rfl h.good (fun _ => rfl) (hne _ (by decide))
    (fun b => rfl)
    (fun b => by
      simp (config := { decide := true }) only [evalAddrMode, CpuState.readReg64, rd_write,
        ↓reduceIte, BitVec.add_zero])
    (fun b => canRead_rw (h.rwc b)) (fun b => rfl) ?_
  -- mov w0, #1
  refine stepA 0x1005498#64 17560 (.moveWide .W32 .MOVZ (.gpr 0#5) 0x0001#16 0)
    (fun _ t => { t with regs := t.regs.write 0#5 1#64, pc := 0x100549c#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    h.good (fun _ => rfl) (hne _ (by decide)) (fun b => by rw [exec_movz32 _ _ _ rfl]; rfl) ?_
  -- add x8, x8, x22
  refine stepA 0x100549c#64 17564 (.addSubShift .W64 .ADD (.gpr 8#5) (.gpr 8#5) (.gpr 22#5) .LSL 0)
    (fun _ t => { t with
      regs := t.regs.write 8#5 (t.regs.read 8#5 + t.regs.read 22#5)
      pc := 0x10054a0#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    h.good (fun _ => rfl) (hne _ (by decide)) (fun b => by rw [exec_addr _ _ _ _ rfl rfl rfl]; rfl)
    ?_
  -- str x8, [x19]
  refine stepStr 0x10054a0#64 17568 .X64 (.gpr 8#5) (.Offset (.gpr 19#5) 0#64) 0x600000001100#64
    (fun b => (T b).mem.read64 0x600000001100#64 + 0#64)
    rfl rfl (by decide) (by decide) h.good (fun _ => rfl) (hne _ (by decide))
    (fun b => rfl)
    (fun b => by
      simp (config := { decide := true }) only [evalAddrMode, CpuState.readReg64, rd_write,
        ↓reduceIte, BitVec.add_zero])
    (fun b => h.rwc b)
    (fun b => by
      simp (config := { decide := true }) only [CpuState.readReg64, rd_write, ↓reduceIte]) ?_
  -- normalize: registers are irrelevant from here on except those the epilogue restores
  have wsz : ∀ (m : Memory) (a v : BitVec 64), m.writeSized .X64 a v = m.write64 a v :=
    fun _ _ _ => rfl
  simp only [wsz]
  have hg' : Good (fun b => { T b with
      mem := (T b).mem.write64 0x600000001100#64 ((T b).mem.read64 0x600000001100#64 + 0#64) }) :=
    fun b => ⟨code_write64 _ (h.good b).1 (h.rwc b), (h.good b).2.1, (h.good b).2.2⟩
  have rwT : ∀ b (a : BitVec 64), 0x7fffffeffe40 ≤ a.toNat → a.toNat + 8 ≤ 0x7fffffefff00 →
      RwN ((T b).mem.write64 0x600000001100#64 ((T b).mem.read64 0x600000001100#64 + 0#64)) a 8 :=
    fun b a h1 h2 => rwN_write64 _ _ (rwS b a h1 h2)
  have rdT : ∀ b (a : BitVec 64), Apart a 8 0x600000001100#64 8 →
      ((T b).mem.write64 0x600000001100#64 ((T b).mem.read64 0x600000001100#64 + 0#64)).read64 a
        = (T b).mem.read64 a := fun b a ha => read64_write64_apart _ _ _ _ ha
  -- b 0x10054c4
  refine stepA (S := fun b => { T b with
      regs := (((((((((((((T b).regs.write 0#5 1#64).write 20#5 16#64).write 19#5
        0x600000001100#64).write 22#5 0#64).write 21#5 0x600000001000#64).write 24#5 0#64).write
        23#5 0#64).write 29#5 0x7fffffeffed0#64).write 30#5 0x1005490#64).write 8#5
        ((T b).mem.read64 0x600000001100#64)).write 0#5 1#64).write 8#5
        ((T b).mem.read64 0x600000001100#64 + 0#64)),
      sp := (0x7fffffeffe90#64),
      pc := (0x10054a4#64),
      mem := (T b).mem.write64 0x600000001100#64 ((T b).mem.read64 0x600000001100#64 + 0#64) })
    0x10054a4#64 17572 (.b 0x20#64)
    (fun _ t => { t with pc := t.pc + 0x20#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hg' (fun _ => rfl) (hne _ (by decide)) (fun b => exec_b _ _) ?_
  have pcb2 : (0x10054a4#64 : BitVec 64) + 0x20#64 = 0x10054c4#64 := by decide
  have al2 : ∀ (b : Bool) (R : RegFile) (pc : BitVec 64) (m : Memory),
      ({ T b with regs := R, sp := 0x7fffffeffe90#64, pc := pc, mem := m } : State).spAligned
        = true := fun b R pc m => by
    show ((0x7fffffeffe90#64 : BitVec 64) &&& 0b1111#64 == 0#64) = true; decide
  have ea2 : ∀ b (off : BitVec 64) (R : RegFile) (pc : BitVec 64) (m : Memory),
      evalAddrMode ({ T b with regs := R, sp := 0x7fffffeffe90#64, pc := pc, mem := m } : State)
        (.Offset .sp off) = (0x7fffffeffe90#64 + off, none) := fun b off R pc m => by
    simp only [evalAddrMode, CpuState.readReg64]
  -- ldp x20, x19, [sp, #0x60]
  refine stepLdp 0x10054c4#64 17604 20#5 19#5 (.Offset .sp 0x60#64) 0x7fffffeffef0#64
    (fun _ => 0#64) (fun _ => 0#64)
    rfl rfl (by decide) (by decide) rfl rfl hg' (fun _ => pcb2) (hne _ (by decide))
    (fun b => al2 b _ _ _) (fun b => ea2 b _ _ _ _)
    (fun b => rwT b _ (by decide) (by decide)) (fun b => rwT b _ (by decide) (by decide))
    (fun b => (rdT b _ (by unfold Apart Off; decide)).trans (h.mf0 b))
    (fun b => (rdT b _ (by unfold Apart Off; decide)).trans (h.mf8 b)) ?_
  -- ldp x22, x21, [sp, #0x50]
  refine stepLdp 0x10054c8#64 17608 22#5 21#5 (.Offset .sp 0x50#64) 0x7fffffeffee0#64
    (fun _ => 0#64) (fun _ => 0#64)
    rfl rfl (by decide) (by decide) rfl rfl hg' (fun _ => rfl) (hne _ (by decide))
    (fun b => al2 b _ _ _) (fun b => ea2 b _ _ _ _)
    (fun b => rwT b _ (by decide) (by decide)) (fun b => rwT b _ (by decide) (by decide))
    (fun b => (rdT b _ (by unfold Apart Off; decide)).trans (h.me0 b))
    (fun b => (rdT b _ (by unfold Apart Off; decide)).trans (h.me8 b)) ?_
  -- ldp x29, x30, [sp, #0x40]
  refine stepLdp 0x10054cc#64 17612 29#5 30#5 (.Offset .sp 0x40#64) 0x7fffffeffed0#64
    (fun _ => 0#64) (fun _ => 0x1002d50#64)
    rfl rfl (by decide) (by decide) rfl rfl hg' (fun _ => rfl) (hne _ (by decide))
    (fun b => al2 b _ _ _) (fun b => ea2 b _ _ _ _)
    (fun b => rwT b _ (by decide) (by decide)) (fun b => rwT b _ (by decide) (by decide))
    (fun b => (rdT b _ (by unfold Apart Off; decide)).trans (h.md0 b))
    (fun b => (rdT b _ (by unfold Apart Off; decide)).trans (h.md8 b)) ?_
  -- add sp, sp, #0x70
  refine stepA 0x10054d0#64 17616 (.addSubImm .W64 .ADD .sp .sp 0x070#12 false)
    (fun _ t => { t with sp := 0x7fffffefff00#64, pc := 0x10054d4#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hg' (fun _ => rfl) (hne _ (by decide))
    (fun b => by rw [exec_addsp]; simp only [BitVec.reduceAdd, BitVec.reduceZeroExtend])
    ?_ (hspf := fun b _ => spo b 0x7fffffefff00#64 (by decide))
  -- ret
  refine stepA 0x10054d4#64 17620 (.ret (.gpr 30#5))
    (fun _ t => { t with pc := 0x1002d50#64 })
    rfl rfl (by decide) (by decide) (by decide) rfl (fun _ _ => rfl)
    hg' (fun _ => rfl) (hne _ (by decide))
    (fun b => by rw [exec_ret]; simp (config := { decide := true }) only [rd_write, ↓reduceIte])
    ?_
  refine Reach.done (fun b => Or.inl ⟨(h.good b).2.1, (hra b).symm, (hsp₀ b).symm⟩) (hQ _ ?_)
  intro b
  exact ⟨(h.good b).2.1, rfl, rfl, _, rfl⟩
end XClr.B
end

section
-- module Solutions.XClr.B6
/-!
# B6: from the method's `MethOut` to the suffix's `SufIn`, and the subkey's inputs

The method leaves every byte outside `GW` unchanged; the seal and sealv frames
`[0x7fffffeffe40, 0x7fffffefff00)` are outside `GW` (above the method's entry `sp`, away from the
outputs and the cell), so the suffix's frame slots read as at the method's entry, where they are
evaluated for `k1` (they are away from the key).
-/

open Arm64 ChachaPolyCt ChachaPolyClear Arm64Ct ChachaPolyBoringssl

set_option maxRecDepth 100000

namespace XClr.B

open Conc XQ789 XQ791 XQ789.SealErr

theorem notGW (key) {a : BitVec 64} (h : 0x7fffffeffe40 ≤ a.toNat) (h' : a.toNat < 0x7fffffefff00) :
    ¬ GW pB (glueSealShape pB) (Mst key) a := by
  have hsp : (Mst key).sp.toNat = 0x7fffffeffe40 := rfl
  rintro (⟨_, h2⟩ | ⟨x, hx, hin⟩)
  · omega
  · rw [shape_eq] at hx
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false, cellBuf] at hx
    rw [inBuf_iff] at hin
    rcases hx with rfl | rfl | rfl <;> simp only [BitVec.toNat_ofNat] at hin <;> omega

/-- A doubleword in the frames reads after the method as at its entry, as for `k1`. -/
theorem slot {key} {T : State} (hq : MethOut pB (Mst key) T) (X : BitVec 64)
    (hlo : 0x7fffffeffe40 ≤ X.toNat) (hhi : X.toNat + 8 ≤ 0x7fffffefff00) :
    T.mem.read64 X = (Mmem k1).read64 X := by
  rw [read64_congr (P := fun a => ¬ GW pB (glueSealShape pB) (Mst key) a) (m := (Mst key).mem)
    (m' := T.mem) (fun a ha => hq.mem a ha) X (fun i hi => notGW key (by
      rw [toNat_add_ofNat _ _ (by omega)]; omega) (by rw [toNat_add_ofNat _ _ (by omega)]; omega))]
  exact read64M key X (nokey_of X 8 (Or.inr ⟨by omega, by omega⟩))

theorem slots : (Mmem k1).read64 0x7fffffeffe50#64 = 0x7fffffeffed0#64 ∧
    (Mmem k1).read64 0x7fffffeffe58#64 = 0x1005490#64 ∧
    (Mmem k1).read64 0x7fffffeffe60#64 = 0#64 ∧
    (Mmem k1).read64 0x7fffffeffe68#64 = 0#64 ∧
    (Mmem k1).read64 0x7fffffeffe70#64 = 0#64 ∧
    (Mmem k1).read64 0x7fffffeffe78#64 = 0x600000001000#64 ∧
    (Mmem k1).read64 0x7fffffeffe80#64 = 16#64 ∧
    (Mmem k1).read64 0x7fffffeffe88#64 = 0x600000001100#64 ∧
    (Mmem k1).read64 0x7fffffeffed0#64 = 0#64 ∧
    (Mmem k1).read64 0x7fffffeffed8#64 = 0x1002d50#64 ∧
    (Mmem k1).read64 0x7fffffeffee0#64 = 0#64 ∧
    (Mmem k1).read64 0x7fffffeffee8#64 = 0#64 ∧
    (Mmem k1).read64 0x7fffffeffef0#64 = 0#64 ∧
    (Mmem k1).read64 0x7fffffeffef8#64 = 0#64 := by
  decide +kernel

theorem isRw_after {key} {T : State} (hq : MethOut pB (Mst key) T) {a : BitVec 64}
    (h : permAt a.toNat = some Perm.rw) : IsRw T.mem a :=
  isRw_congr (hq.perm a) (isRwM key h)

theorem sufIn {T : Bool → State} (hcs : ∀ b, CallStop (Mst (kk b)) (T b))
    (hq : ∀ b, MethOut pB (Mst (kk b)) (T b))
    (hR : ∀ b, (List.range 32).map (fun i => (Rg (kk b)).read (BitVec.ofNat 5 i)) = RL) :
    SufIn T := by
  have hcs' : ∀ b, (T b).pc = 0x1005660#64 ∧ (T b).sp = 0x7fffffeffe40#64 := by
    intro b
    rcases hcs b with ⟨_, hpc, hsp⟩ | ht
    · refine ⟨?_, hsp⟩
      rw [hpc, show (Mst (kk b)).regs.read 30 = RL.getD 30 0#64 from rgM (hR b) 30 (by omega)]
      rfl
    · exfalso
      have hr := (hq b).run
      rcases ht with ⟨c, hc⟩ | ⟨c, hc⟩ <;> rw [hr] at hc <;> cases hc
  obtain ⟨s50, s58, s60, s68, s70, s78, s80, s88, sd0, sd8, se0, se8, sf0, sf8⟩ := slots
  refine ⟨fun b => ⟨code_of_loaded (hq b).il, (hq b).run, (hq b).dit.trans rfl⟩,
    fun b => (hcs' b).1, fun b => (hcs' b).2, fun b => (hq b).x0, ?_, ?_,
    fun b => (slot (hq b) _ (by decide) (by decide)).trans s50,
    fun b => (slot (hq b) _ (by decide) (by decide)).trans s58,
    fun b => (slot (hq b) _ (by decide) (by decide)).trans s60,
    fun b => (slot (hq b) _ (by decide) (by decide)).trans s68,
    fun b => (slot (hq b) _ (by decide) (by decide)).trans s70,
    fun b => (slot (hq b) _ (by decide) (by decide)).trans s78,
    fun b => (slot (hq b) _ (by decide) (by decide)).trans s80,
    fun b => (slot (hq b) _ (by decide) (by decide)).trans s88,
    fun b => (slot (hq b) _ (by decide) (by decide)).trans sd0,
    fun b => (slot (hq b) _ (by decide) (by decide)).trans sd8,
    fun b => (slot (hq b) _ (by decide) (by decide)).trans se0,
    fun b => (slot (hq b) _ (by decide) (by decide)).trans se8,
    fun b => (slot (hq b) _ (by decide) (by decide)).trans sf0,
    fun b => (slot (hq b) _ (by decide) (by decide)).trans sf8⟩
  · intro b a h1 h2
    exact isRw_after (hq b) (permAt_stack (by omega))
  · intro b i hi
    apply isRw_after (hq b) (permAt_buf ?_)
    rw [toNat_add_ofNat _ _ (by rw [show (0x600000001100#64).toNat = 0x600000001100 from rfl]; omega),
      show (0x600000001100#64).toNat = 0x600000001100 from rfl]
    omega

/-! ## The subkey's inputs at the method's entry -/

theorem keyBytesM (key : Nat → BitVec 8) :
    readBytes (Mmem key) (0x600000000000#64 + 8#64) 32 = keyL key := by
  unfold readBytes keyL
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  have ha : (0x600000000000#64 + 8#64 + BitVec.ofNat 64 j).toNat = 0x600000000008 + j :=
    toNat_add_ofNat _ _ (by rw [show (0x600000000000#64 + 8#64).toNat = 0x600000000008 from rfl]; omega)
  rw [read8M_off key (Or.inl (by omega)),
    read8_of_perm key _ (p := Perm.rw) (permAt_ctx (by omega)), ha]
  unfold byteAt
  rw [if_pos (by omega)]
  exact congrArg key (by omega)

theorem nonce0 : readBytes (Mmem k1) 0x600000001200#64 16 = List.replicate 16 0#8 := by
  decide +kernel

theorem nonceBytesM (key : Nat → BitVec 8) :
    readBytes (Mmem key) 0x600000001200#64 16 = List.replicate 16 0#8 := by
  rw [← nonce0]
  unfold readBytes
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  exact read8M_nonkey key k1 (nokey_of _ 16 (Or.inr ⟨by decide, by decide⟩) j hj)

theorem subkey_offB : ∀ j, j < 32 → 8 ≤ (subkeyAt + BitVec.ofNat 64 j - 0x600000001100#64).toNat := by
  decide

theorem subkey_off (j : Nat) (hj : j < 32) :
    Off (subkeyAt + BitVec.ofNat 64 j) 0x600000001100#64 8 := subkey_offB j hj

end XClr.B
end

section
-- module Solutions.XClr.B
/-!
# B: `EVP_AEAD_CTX_seal` on the two concrete states (`outer_reach`)

1. The 78 instructions from `EVP_AEAD_CTX_seal`'s entry to the XChaCha20 seal method's entry,
   evaluated per key in the kernel (`B1K*`): no stop on the way, equal and clean effects, and the
   method's entry state `Mst key` (`B1`).
2. The method (`method_reach`) on `pB` (`B4`), nested with `reach_nest'` (`D`).
3. The tails of `EVP_AEAD_CTX_sealv` and `EVP_AEAD_CTX_seal` (`B5`), whose only store is
   `*out_len`, away from the subkey; the subkey is the method's `MethOut.subkey` with the key and
   the zero nonce read at the method's entry (`B6`).
-/

open Arm64 ChachaPolyCt ChachaPolyClear Arm64Ct ChachaPolyBoringssl

set_option maxRecDepth 100000

namespace XClr.B

open Conc XQ789 XQ791

theorem runM (b : Bool) : run 78 (st (kk b)) = Mst (kk b) := by
  cases b
  · exact run1_xclr
  · exact run2_xclr

theorem subkeyAt_eq : 0x7fffffeffe40#64 - 0x80#64 = subkeyAt := by decide

/-- The final memory: the method's, with `*out_len` written; the subkey is the method's. -/
theorem final_subkey {T : Bool → State} {key : Nat → BitVec 8} {b : Bool}
    (hq : MethOut pB (Mst key) (T b)) {m : Memory} {v : BitVec 64}
    (hm : m = (T b).mem.write64 0x600000001100#64 v) :
    readBytes m subkeyAt 32 = hchacha20 (keyL key) (List.replicate 16 0#8) := by
  have h1 : readBytes m subkeyAt 32 = readBytes (T b).mem subkeyAt 32 := by
    subst hm
    unfold readBytes
    apply List.map_congr_left
    intro j hj
    rw [List.mem_range] at hj
    exact read8_write64_off _ _ _ _ (subkey_off j hj)
  have hs := hq.subkey
  have e1 : (Mst key).sp - 0x80#64 = subkeyAt := subkeyAt_eq
  have e2 : (Mst key).mem = Mmem key := rfl
  have e3 : pB.q + 8#64 = 0x600000000000#64 + 8#64 := rfl
  have e4 : pB.nonce.1 = 0x600000001200#64 := rfl
  rw [e1, e2, e3, e4, keyBytesM, nonceBytesM] at hs
  rw [h1, hs]

end XClr.B

namespace XClr

open Arm64 ChachaPolyCt ChachaPolyClear Arm64Ct ChachaPolyBoringssl XQ789 XQ791 B

theorem outer_reach' {k : State → State} (hk : KernelOk k) :
    Reach k (fun b => Conc.st (kk b)) (fun b => Conc.st (kk b))
      (fun t => ∀ b, readBytes (t b).mem Conc.subkeyAt 32 =
        hchacha20 (Conc.keyL (kk b)) (List.replicate 16 0#8)) := by
  -- 1. the prefix
  refine reach_run 78 goodM_xclr effs_eq_xclr effs_clean_xclr ?_
  rw [show (fun b => run 78 (Conc.st (kk b))) = fun b => Mst (kk b) from funext runM]
  -- 2. the method, nested
  have hm := method_reach' hk pB (fun b => Mst (kk b)) (fun _ => rfl) (fun _ => rfl)
    (fun b => imageLoadedM (kk b)) (fun b => xsealPreM (regsR_xclr b))
    (fun b => by
      show (Mst (kk b)).regs.read 30 = _
      rw [show (Mst (kk b)).regs.read 30 = RL.getD 30 0#64 from rgM (regsR_xclr b) 30 (by omega)]
      rfl)
    (lowEqM (regsR_xclr false) (regsR_xclr true)) rfl (Nat.le_refl _) (by decide) (Nat.le_refl _)
    (Nat.le_refl _)
  refine reach_nest' hm (fun b => by
      show (0x7fffffeffe40#64).toNat < (Conc.spTop - 0x100#64).toNat
      decide)
    (fun t ht b => (ht b).run) (fun t hcs hq => ?_)
  -- 3. the suffix
  refine suffix _ t _ (sufIn hcs hq regsR_xclr) (fun b => by
      show Conc.regs0.read 30 = _
      decide)
    (fun b => by
      show Conc.spTop - 0x100#64 = _
      decide) (fun S' hS' b => ?_)
  obtain ⟨_, _, _, v, hv⟩ := hS' b
  exact final_subkey (hq b) hv

end XClr
end

section
-- module Solutions.XClr.CKern
/-! # Piece C, the kernel: a deterministic kernel `KernelOk k` exists (copied from the
constant-time mission's `Q758.exists_kernelOk'`), and runs of `kernelProgram k` are runs of
`Program.linux`. -/

open Arm64 Arm64.Process ChachaPolyCt Arm64Ct

namespace XClr.CKern

/-! The proposed repair: `PlacementView` also compares the status. -/

/-! ## Every modeled syscall has a successor -/

theorem ite_two {α : Type} {c : Prop} [Decidable c] {R : α → α → Prop} {a b x y : α}
    (h₁ : c → R a b) (h₂ : ¬ c → R x y) : R (if c then a else x) (if c then b else y) := by
  by_cases h : c
  · rw [if_pos h, if_pos h]; exact h₁ h
  · rw [if_neg h, if_neg h]; exact h₂ h

/-! ## The two placing calls, made deterministic -/

theorem std_mmap (s : State) (h : s.readReg64 Reg.x8 = 222#64) :
    Syscall.standard s (kmmap s) := by
  unfold Syscall.standard Syscall.dispatch
  rw [h]
  have hfind : Syscall.standardTable.find? (·.1 == 222#64) = some (SYS_MMAP, execMmapRel) := by rfl
  rw [hfind]
  exact kmmap_rel s

theorem std_mremap (s : State) (h : s.readReg64 Reg.x8 = 216#64) :
    Syscall.standard s (kmremap s) := by
  unfold Syscall.standard Syscall.dispatch
  rw [h]
  have hfind : Syscall.standardTable.find? (·.1 == 216#64) = some (SYS_MREMAP, execMremapRel) := by
    rfl
  rw [hfind]
  exact kmremap_rel s

theorem allPerm_congr (m₁ m₂ : Memory) (h : ∀ a, m₁.perm a = m₂.perm a) (p : Option Perm → Bool)
    (n : Nat) : ∀ a, m₁.allPerm p a n = m₂.allPerm p a n := by
  induction n with
  | zero => intro a; rfl
  | succ n ih => intro a; simp only [Mem.allPerm, h, ih]

theorem countPerm_congr (m₁ m₂ : Memory) (h : ∀ a, m₁.perm a = m₂.perm a)
    (p : Option Perm → Bool) (a : BitVec 64) (n : Nat) :
    m₁.countPerm p a n = m₂.countPerm p a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [Mem.countPerm, h, ih]

theorem mmapAt_congr (s₁ s₂ : State) (h0 : s₁.regs.read 0 = s₂.regs.read 0)
    (hst : s₁.status = s₂.status) (hp : s₁.physMemAvail = s₂.physMemAvail)
    (base : BitVec 64) (size : Nat) (prot : BitVec 64) (b₁ b₂ : Memory) (r : Nat) :
    (execMmapAt s₁ base size prot b₁ r).regs.read 0 =
      (execMmapAt s₂ base size prot b₂ r).regs.read 0 ∧
    (execMmapAt s₁ base size prot b₁ r).status = (execMmapAt s₂ base size prot b₂ r).status := by
  unfold execMmapAt
  rw [hp]
  split
  · dsimp only
    split
    · exact ⟨rfl, hst⟩
    · exact ⟨rfl, hst⟩
  split
  · exact ⟨h0, rfl⟩
  · exact ⟨rfl, hst⟩

theorem kmmap_congr (s₁ s₂ : State) (h : PlacementView' s₁ s₂) :
    (kmmap s₁).regs.read 0 = (kmmap s₂).regs.read 0 ∧ (kmmap s₁).status = (kmmap s₂).status := by
  obtain ⟨⟨hr, hperm, _, hphys, _⟩, hst⟩ := h
  have h0 : s₁.readReg64 Reg.x0 = s₂.readReg64 Reg.x0 := hr 0 (Or.inl (by decide))
  have h1 : s₁.readReg64 Reg.x1 = s₂.readReg64 Reg.x1 := hr 1 (Or.inl (by decide))
  have h2 : s₁.readReg64 Reg.x2 = s₂.readReg64 Reg.x2 := hr 2 (Or.inl (by decide))
  have h3 : s₁.readReg64 Reg.x3 = s₂.readReg64 Reg.x3 := hr 3 (Or.inl (by decide))
  have h5 : s₁.readReg64 Reg.x5 = s₂.readReg64 Reg.x5 := hr 5 (Or.inl (by decide))
  have h00 : s₁.regs.read 0 = s₂.regs.read 0 := hr 0 (Or.inl (by decide))
  have hvalid : ∀ size, (fun base => ValidMmapAddr s₁.mem base size) =
      (fun base => ValidMmapAddr s₂.mem base size) := by
    intro size
    funext base
    unfold ValidMmapAddr Mem.canMap
    rw [allPerm_congr _ _ hperm]
  have hex : ∀ size, (∃ base, ValidMmapAddr s₁.mem base size) =
      (∃ base, ValidMmapAddr s₂.mem base size) := fun size => congrArg Exists (hvalid size)
  unfold kmmap
  dsimp only
  simp only [h0, h1, h2, h3, h5, Mem.countRw, countPerm_congr _ _ hperm,
    allPerm_congr _ _ hperm, hvalid, hex]
  refine ite_two (R := R) (fun _ => ⟨h00, rfl⟩) fun _ => ?_
  refine ite_two (R := R) (fun _ => ⟨rfl, hst⟩) fun _ => ?_
  refine ite_two (R := R) (fun _ => ?_) fun _ => ?_
  · refine ite_two (R := R) (fun _ => ⟨h00, rfl⟩) fun _ => ?_
    exact ite_two (R := R) (fun _ => ⟨h00, rfl⟩) fun _ => mmapAt_congr _ _ h00 hst hphys _ _ _ _ _ _
  · by_cases h : ∃ base, ValidMmapAddr s₂.mem base (Arm64.pageAlignUp (s₂.readReg64 Reg.x1).toNat)
    · have h' : ∃ base, ValidMmapAddr s₁.mem base (Arm64.pageAlignUp (s₁.readReg64 Reg.x1).toNat) := by
        rw [h1, hex]; exact h
      rw [dif_pos h', dif_pos h]
      exact mmapAt_congr _ _ h00 hst hphys _ _ _ _ _ _
    · have h' : ¬ ∃ base, ValidMmapAddr s₁.mem base (Arm64.pageAlignUp (s₁.readReg64 Reg.x1).toNat) := by
        rw [h1, hex]; exact h
      rw [dif_neg h', dif_neg h]
      exact ⟨h00, rfl⟩

theorem kmremap_congr (s₁ s₂ : State) (h : PlacementView' s₁ s₂) :
    (kmremap s₁).regs.read 0 = (kmremap s₂).regs.read 0 ∧
      (kmremap s₁).status = (kmremap s₂).status := by
  obtain ⟨⟨hr, _, _, _, _⟩, hst⟩ := h
  have h0 : s₁.readReg64 Reg.x0 = s₂.readReg64 Reg.x0 := hr 0 (Or.inl (by decide))
  have h1 : s₁.readReg64 Reg.x1 = s₂.readReg64 Reg.x1 := hr 1 (Or.inl (by decide))
  have h2 : s₁.readReg64 Reg.x2 = s₂.readReg64 Reg.x2 := hr 2 (Or.inl (by decide))
  have h3 : s₁.readReg64 Reg.x3 = s₂.readReg64 Reg.x3 := hr 3 (Or.inl (by decide))
  have h00 : s₁.regs.read 0 = s₂.regs.read 0 := hr 0 (Or.inl (by decide))
  unfold kmremap
  dsimp only
  simp only [h0, h1, h2, h3]
  refine ite_two (R := R) (fun _ => ⟨h00, rfl⟩) fun _ => ?_
  refine ite_two (R := R) (fun _ => ⟨rfl, hst⟩) fun _ => ?_
  exact ite_two (R := R) (fun _ => ⟨h00, rfl⟩) fun _ => ⟨rfl, hst⟩

/-- Under the repaired view a deterministic kernel exists. -/
theorem exists_kernelOkRep : ∃ k, KernelOk' k := by
  refine ⟨kern, fun s => ?_, fun s₁ s₂ hat h => ?_⟩
  · unfold kern
    split
    · exact std_mmap s ‹_›
    split
    · exact std_mremap s ‹_›
    · exact Classical.choose_spec (total_std s)
  · have h8 : s₁.readReg64 Reg.x8 = s₂.readReg64 Reg.x8 := h.1.1 8 (Or.inr (by decide))
    have hat' : s₁.readReg64 Reg.x8 = 222#64 ∨ s₁.readReg64 Reg.x8 = 216#64 := hat
    unfold kern
    rw [← h8]
    rcases hat' with e | e
    · simp only [e, if_true]
      exact kmmap_congr s₁ s₂ h
    · simp only [e, show (216#64 : BitVec 64) ≠ 222#64 by decide, if_false, if_true]
      exact kmremap_congr s₁ s₂ h

end XClr.CKern
end

section
-- module Solutions.XClr.C
/-! # Piece C: from `kernelProgram k` to `Program.linux`, a kernel, and the entry facts -/

open Arm64 ChachaPolyCt ChachaPolyClear Arm64Ct ChachaPolyBoringssl

set_option maxRecDepth 100000

namespace XClr

theorem step_linux {k : State → State} (hk : KernelOk k) {s s' : State}
    (h : Step (kernelProgram k) s s') : Step Program.linux s s' := by
  cases h with
  | exec hr hf hn => exact Step.exec hr hf hn
  | exec_svc hr hf hs =>
    obtain ⟨sRaw, h1, h2⟩ := hs
    exact Step.exec_svc hr hf ⟨sRaw, by rw [h1]; exact hk.1 s, h2⟩
  | halt_unmapped hr hf => exact Step.halt_unmapped hr hf

theorem linux_of_runTo' {k : State → State} (hk : KernelOk k) {P : State → Prop} {s t : State}
    {tr : List Effect} (h : RunTo (kernelProgram k) P s t tr) : RunTo Program.linux P s t tr := by
  induction h with
  | here hp => exact RunTo.here hp
  | step hc hs _ ih => exact RunTo.step hc (step_linux hk hs) ih

theorem exists_kernelOk' : ∃ k, KernelOk k := by
  obtain ⟨k, h1, h2⟩ := CKern.exists_kernelOkRep
  exact ⟨k, h1, fun s₁ s₂ hat hv => h2 s₁ s₂ hat ⟨hv, hv.2.2.2.2⟩⟩


/-! ## The entry facts -/

namespace CE

open Conc

theorem cells_eq (key) (a : BitVec 64) : (st key).mem.cells a = cellAt key a.toNat := rfl

theorem perm_eq (key) (a : BitVec 64) : (st key).mem.perm a = permAt a.toNat := by
  unfold Mem.perm; rw [cells_eq]; unfold cellAt; cases permAt a.toNat <;> rfl

theorem vmMeta_eq (key) (a : BitVec 64) :
    (st key).mem.vmMeta a = (permAt a.toNat).map (fun _ => ({} : LinuxVmMeta)) := by
  unfold Mem.vmMeta; rw [cells_eq]; unfold cellAt; cases permAt a.toNat <;> rfl

theorem metaReadable_eq (key) (a : BitVec 64) : (st key).mem.metaReadable a = true := by
  unfold Mem.metaReadable; rw [cells_eq]; unfold cellAt; cases permAt a.toNat <;> rfl

theorem read8_eq (key) (a : BitVec 64) :
    (st key).mem.read8 a = ((permAt a.toNat).map (fun _ => byteAt key a.toNat)).getD 0#8 := by
  unfold Mem.read8; rw [cells_eq]; unfold cellAt; cases permAt a.toNat <;> rfl

theorem read8_of_perm (key) (a : BitVec 64) {p : Perm} (h : permAt a.toNat = some p) :
    (st key).mem.read8 a = byteAt key a.toNat := by
  rw [read8_eq, h]; rfl

theorem isRw_of (key) (a : BitVec 64) (h : permAt a.toNat = some Perm.rw) : IsRw (st key).mem a :=
  ⟨by rw [perm_eq, h], metaReadable_eq _ _⟩

theorem isReadable_of (key) (a : BitVec 64) (h : permAt a.toNat = some Perm.rw) :
    IsReadable (st key).mem a :=
  ⟨⟨Perm.rw, by rw [perm_eq, h], rfl⟩, metaReadable_eq _ _⟩

theorem toNat_add_ofNat (b : BitVec 64) (i : Nat) (h : b.toNat + i < 2 ^ 64) :
    (b + BitVec.ofNat 64 i).toNat = b.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have : i < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt h]

theorem fileBytes_getD {off n i : Nat} (h : i < n) :
    (fileBytes off n).getD i 0#8 = scriptElfAt (off + i) := by
  simp [fileBytes, List.getD_eq_getElem?_getD, h]

theorem scriptElf_getD {i : Nat} (h : i < scriptElfLen) :
    scriptElf.getD i 0#8 = scriptElfAt i := by
  simp [scriptElf, List.getD_eq_getElem?_getD, h]

theorem permAt_ctx {n : Nat} (h : 0x600000000000 ≤ n ∧ n < 0x600000000240) :
    permAt n = some Perm.rw := by
  unfold permAt; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h]

theorem permAt_buf {n : Nat} (h : 0x600000001000 ≤ n ∧ n < 0x600000002000) :
    permAt n = some Perm.rw := by
  unfold permAt
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h]

theorem permAt_stack {n : Nat} (h : 0x7fffffef0000 ≤ n ∧ n < 0x7ffffff00000) :
    permAt n = some Perm.rw := by
  unfold permAt
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos h]

theorem imageLoaded (key) : ImageLoaded (st key) := by
  refine ⟨?_, ?_⟩
  · intro r hr hf i hi
    simp only [scriptImg, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · simp only [fileBytes, List.length_map, List.length_range] at hi
      have ha : (0x1000000#64 + BitVec.ofNat 64 i).toNat = 0x1000000 + i :=
        toNat_add_ofNat _ _ (by rw [show (0x1000000#64).toNat = 0x1000000 from rfl]; omega)
      have hp : permAt (0x1000000#64 + BitVec.ofNat 64 i).toNat = some segRO := by
        rw [ha]; unfold permAt; rw [if_pos (by omega)]
      refine ⟨by rw [perm_eq, hp]; rfl, metaReadable_eq _ _, ?_⟩
      rw [read8_of_perm _ _ hp, ha, fileBytes_getD hi]
      unfold byteAt fixByte
      rw [if_neg (by omega), if_pos (by omega)]
      exact congrArg scriptElfAt (by omega)
    · simp only [fileBytes, List.length_map, List.length_range] at hi
      have ha : (0x1001000#64 + BitVec.ofNat 64 i).toNat = 0x1001000 + i :=
        toNat_add_ofNat _ _ (by rw [show (0x1001000#64).toNat = 0x1001000 from rfl]; omega)
      have hp : permAt (0x1001000#64 + BitVec.ofNat 64 i).toNat = some segRX := by
        rw [ha]; unfold permAt; rw [if_neg (by omega), if_pos (by omega)]
      refine ⟨by rw [perm_eq, hp]; rfl, metaReadable_eq _ _, ?_⟩
      rw [read8_of_perm _ _ hp, ha, fileBytes_getD hi]
      unfold byteAt fixByte
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      exact congrArg scriptElfAt (by omega)
    · exact absurd hf (by decide)
    · exact absurd hf (by decide)
  · intro i hi
    simp only [gotLen] at hi
    have ha : (gotAddr + BitVec.ofNat 64 i).toNat = 0x100fe10 + i :=
      toNat_add_ofNat _ _ (by rw [show gotAddr.toNat = 0x100fe10 from rfl]; omega)
    have hp : permAt (gotAddr + BitVec.ofNat 64 i).toNat = some Perm.rw := by
      rw [ha]; unfold permAt; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    refine ⟨by rw [perm_eq, hp], metaReadable_eq _ _, ?_⟩
    rw [read8_of_perm _ _ hp, ha,
      scriptElf_getD (by simp only [gotOff, scriptElfLen]; omega)]
    unfold byteAt fixByte
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    exact congrArg scriptElfAt (by simp only [gotOff]; omega)

theorem envOk (key) : EnvOk (st key) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro a ha
    unfold InWritableImage InRange at ha
    rw [show (0x100fe10#64).toNat = 0x100fe10 from rfl,
      show (0x1010e78#64).toNat = 0x1010e78 from rfl] at ha
    apply isRw_of
    unfold permAt; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  · intro a ha
    unfold InVmlock InRange vmlockAddr at ha
    rw [show (0x1011e20#64).toNat = 0x1011e20 from rfl] at ha
    rw [read8_of_perm key a (p := Perm.rw)
      (by unfold permAt; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)])]
    unfold byteAt fixByte
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem r0 (key) : (st key).regs.read 0 = ctxQ := rfl
theorem r1 (key) : (st key).regs.read 1 = bufs := rfl
theorem r2 (key) : (st key).regs.read 2 = bufs + 0x100#64 := rfl
theorem r3 (key) : (st key).regs.read 3 = 16#64 := rfl
theorem r4 (key) : (st key).regs.read 4 = bufs + 0x200#64 := rfl
theorem r5 (key) : (st key).regs.read 5 = 24#64 := rfl
theorem r6 (key) : (st key).regs.read 6 = bufs := rfl
theorem r7 (key) : (st key).regs.read 7 = 0#64 := rfl
theorem r30 (key) : (st key).regs.read 30 = 0x1002d50#64 := rfl
theorem sp_eq (key) : (st key).sp = spTop - 0x100#64 := rfl

theorem hsp : (spTop - 0x100#64).toNat = 0x7fffffefff00 := rfl
theorem hlo : (spTop - 0x100#64 - BitVec.ofNat 64 32768).toNat = 0x7fffffef7f00 := rfl
theorem hq : ctxQ.toNat = 0x600000000000 := rfl
theorem hb : bufs.toNat = 0x600000001000 := rfl
theorem hcell : (bufs + 0x100#64).toNat = 0x600000001100 := rfl
theorem hnonce : (bufs + 0x200#64).toNat = 0x600000001200 := rfl

theorem notImg {a : BitVec 64} (h : 0x1012000 ≤ a.toNat) : ¬ InImage a := by
  unfold InImage InRange
  rw [show (0x1000000#64).toNat = 0x1000000 from rfl]; omega

theorem read8_stack (key) (a : BitVec 64) (h : 0x7fffffef0000 ≤ a.toNat ∧ a.toNat < 0x7ffffff00000) :
    (st key).mem.read8 a = 0#8 := by
  rw [read8_of_perm key a (permAt_stack h)]
  unfold byteAt fixByte
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem read64_sp (key) (k : Nat) (hk : k ≤ 8) :
    (st key).mem.read64 (spTop - 0x100#64 + BitVec.ofNat 64 k) = 0#64 := by
  have hz : ∀ j, j < 16 →
      (st key).mem.read8 (spTop - 0x100#64 + BitVec.ofNat 64 k + BitVec.ofNat 64 j) = 0#8 := by
    intro j hj
    apply read8_stack
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by rw [hsp]; omega), hsp]; omega),
      toNat_add_ofNat _ _ (by rw [hsp]; omega), hsp]
    omega
  unfold Mem.read64
  simp only []
  rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, hz 0 (by omega),
    show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, hz 1 (by omega),
    show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, hz 2 (by omega),
    show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, hz 3 (by omega),
    show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, hz 4 (by omega),
    show (5#64 : BitVec 64) = BitVec.ofNat 64 5 from rfl, hz 5 (by omega),
    show (6#64 : BitVec 64) = BitVec.ofNat 64 6 from rfl, hz 6 (by omega),
    show (7#64 : BitVec 64) = BitVec.ofNat 64 7 from rfl, hz 7 (by omega)]
  rfl

theorem callEntry (key) : CallEntry sealAddr 32768 (st key) := by
  refine ⟨rfl, rfl, imageLoaded key, envOk key, rfl, ?_, ?_, ?_⟩
  · rw [sp_eq, hsp]
  · rw [r30]; decide +kernel
  · refine ⟨?_, ?_, ?_⟩
    · rw [sp_eq, hlo, hsp]; omega
    · rw [sp_eq, hsp]; decide
    · intro a ha
      unfold stackBelow at ha
      rw [sp_eq, hlo, hsp] at ha
      exact ⟨isRw_of key a (permAt_stack (by omega)), notImg (by omega)⟩

/-- An object in the context or the buffer page is `ObjOk`. -/
theorem objOk_of (key) (q : BitVec 64) (n : Nat)
    (hp : ∀ a : BitVec 64, q.toNat ≤ a.toNat → a.toNat < q.toNat + n → permAt a.toNat = some Perm.rw)
    (hlo' : 0x1012000 ≤ q.toNat) (hhi : q.toNat + n ≤ 0x7fffffef0000) :
    ObjOk q n 32768 (st key) := by
  refine ⟨by omega, ?_⟩
  intro a ha
  unfold InRange at ha
  refine ⟨isRw_of key a (hp a ha.1 ha.2), notImg (by omega), ?_⟩
  unfold stackBelow
  rw [sp_eq, hlo, hsp]; omega

theorem rdOk_of (key) (q : BitVec 64) (n : Nat) (h : ObjOk q n 32768 (st key)) :
    RdOk q n 32768 (st key) :=
  ⟨h.1, fun a ha => ⟨⟨⟨Perm.rw, (h.2 a ha).1.1, rfl⟩, (h.2 a ha).1.2⟩, (h.2 a ha).2⟩⟩

theorem sealArgsOk (key) : SealArgsOk 32768 (st key) := by
  have h0 : (st key).mem.read64 (st key).sp = 0#64 := by
    have := read64_sp key 0 (by omega); rw [sp_eq]; simpa using this
  have h8 : (st key).mem.read64 ((st key).sp + 8#64) = 0#64 := read64_sp key 8 (by omega)
  have oq : ObjOk ctxQ 576 32768 (st key) :=
    objOk_of key _ _ (fun a h1 h2 => permAt_ctx (by rw [hq] at h1 h2; omega)) (by rw [hq]; omega)
      (by rw [hq]; omega)
  have ob : ObjOk bufs 16 32768 (st key) :=
    objOk_of key _ _ (fun a h1 h2 => permAt_buf (by rw [hb] at h1 h2; omega)) (by rw [hb]; omega)
      (by rw [hb]; omega)
  have oc : ObjOk (bufs + 0x100#64) 8 32768 (st key) :=
    objOk_of key _ _ (fun a h1 h2 => permAt_buf (by rw [hcell] at h1 h2; omega))
      (by rw [hcell]; omega) (by rw [hcell]; omega)
  have on : ObjOk (bufs + 0x200#64) 24 32768 (st key) :=
    objOk_of key _ _ (fun a h1 h2 => permAt_buf (by rw [hnonce] at h1 h2; omega))
      (by rw [hnonce]; omega) (by rw [hnonce]; omega)
  have oi : ObjOk bufs 0 32768 (st key) :=
    objOk_of key _ _ (fun a h1 h2 => by omega) (by rw [hb]; omega) (by rw [hb]; omega)
  have oa : RdOk 0#64 0 32768 (st key) :=
    ⟨by decide, fun a ha => by unfold InRange at ha; omega⟩
  simp only [SealArgsOk]
  rw [r0, r1, r2, r3, r4, r5, r6, r7, h0, h8]
  refine ⟨rfl, by decide, by decide, by decide, ?_, ?_, oq, ob, oc, rdOk_of _ _ _ on,
    rdOk_of _ _ _ oi, oa, Or.inl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sp_eq, hsp]; decide
  · intro a ha
    unfold InRange at ha; rw [sp_eq, hsp] at ha
    exact isReadable_of key a (permAt_stack (by omega))
  all_goals
    unfold NoOverlap InRange
    intro a h1 h2
    simp only [sp_eq, hsp, hq, hb, hcell, hnonce, BitVec.toNat_ofNat] at h1 h2
    omega

theorem read8_congr (key) (a : BitVec 64)
    (h : ¬ (0x600000000008 ≤ a.toNat ∧ a.toNat < 0x600000000028)) :
    (st key).mem.read8 a = (st k1).mem.read8 a := by
  rw [read8_eq, read8_eq]
  have : byteAt key a.toNat = byteAt k1 a.toNat := by
    unfold byteAt; rw [if_neg h, if_neg h]
  rw [this]

theorem read64_congr (m₁ m₂ : Memory) (a : BitVec 64)
    (h : ∀ j, j < 8 → m₁.read8 (a + BitVec.ofNat 64 j) = m₂.read8 (a + BitVec.ofNat 64 j)) :
    m₁.read64 a = m₂.read64 a := by
  unfold Mem.read64
  simp only []
  rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, h 0 (by omega),
    show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, h 1 (by omega),
    show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, h 2 (by omega),
    show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, h 3 (by omega),
    show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, h 4 (by omega),
    show (5#64 : BitVec 64) = BitVec.ofNat 64 5 from rfl, h 5 (by omega),
    show (6#64 : BitVec 64) = BitVec.ofNat 64 6 from rfl, h 6 (by omega),
    show (7#64 : BitVec 64) = BitVec.ofNat 64 7 from rfl, h 7 (by omega)]

theorem read64_q (key) : (st key).mem.read64 ctxQ = xchachaAead := by
  rw [read64_congr _ (st k1).mem _ (fun j hj => read8_congr key _ (by
    rw [toNat_add_ofNat _ _ (by rw [hq]; omega), hq]; omega))]
  decide +kernel

theorem read8_tag (key) : (st key).mem.read8 (ctxQ + 0x238#64) = 16#8 := by
  rw [read8_congr key _ (by rw [show (ctxQ + 0x238#64).toNat = 0x600000000238 from rfl]; omega)]
  decide +kernel

theorem ctxAt (key) : XChachaCtxAt ((st key).regs.read 0) (keyL key) (st key) := by
  rw [r0]
  refine ⟨by simp [keyL], read64_q key, ?_, read8_tag key⟩
  intro i hi
  have ha : (ctxQ + 8#64 + BitVec.ofNat 64 i).toNat = 0x600000000008 + i := by
    rw [toNat_add_ofNat _ _ (by rw [show (ctxQ + 8#64).toNat = 0x600000000008 from rfl]; omega)]
    rfl
  rw [read8_of_perm key _ (permAt_ctx (by rw [ha]; omega)), ha]
  unfold byteAt
  rw [if_pos (by omega)]
  simp [keyL, List.getD_eq_getElem?_getD, hi]

end CE

theorem entry' (key : Nat → BitVec 8) :
    CallEntry sealAddr 32768 (Conc.st key) ∧ SealArgsOk 32768 (Conc.st key) ∧
      XChachaCtxAt ((Conc.st key).regs.read 0) (Conc.keyL key) (Conc.st key) :=
  ⟨CE.callEntry key, CE.sealArgsOk key, CE.ctxAt key⟩

theorem entry_low' :
    LowEq (Secrets.memOnly (CtxKey ((Conc.st Conc.k1).regs.read 0))) (Conc.st Conc.k1)
      (Conc.st Conc.k2) := by
  rw [CE.r0]
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, ?_, ?_, ?_,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · intro a; rw [CE.perm_eq, CE.perm_eq]
  · intro a; rw [CE.vmMeta_eq, CE.vmMeta_eq]
  · intro a ha
    change ¬ InRange (Conc.ctxQ + 8#64) 32 a at ha
    unfold InRange at ha
    rw [show (Conc.ctxQ + 8#64).toNat = 0x600000000008 from rfl] at ha
    rw [CE.read8_eq, CE.read8_eq]
    have : Conc.byteAt Conc.k1 a.toNat = Conc.byteAt Conc.k2 a.toNat := by
      unfold Conc.byteAt; rw [if_neg (by omega), if_neg (by omega)]
    rw [this]
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem subkeyAt_outside' :
    ¬ (InRange ((Conc.st Conc.k1).regs.read 1) ((Conc.st Conc.k1).regs.read 3).toNat Conc.subkeyAt ∨
      InRange ((Conc.st Conc.k1).regs.read 2) 8 Conc.subkeyAt) := by
  rw [CE.r1, CE.r2, CE.r3]
  unfold InRange
  rw [CE.hb, CE.hcell, show Conc.subkeyAt.toNat = 0x7fffffeffdc0 from rfl,
    show (16#64 : BitVec 64).toNat = 16 from rfl]
  omega

theorem subkeys_differ' :
    (hchacha20 (Conc.keyL Conc.k1) (List.replicate 16 0#8)).getD 0 0#8 ≠
      (hchacha20 (Conc.keyL Conc.k2) (List.replicate 16 0#8)).getD 0 0#8 := by
  decide +kernel

end XClr
end

section
-- module Solutions.XClr.Final
/-! # The disproof of `ChachaPolyClear.xchacha_seal_clears_key`, from the proved pieces -/

open Arm64 ChachaPolyCt ChachaPolyClear Arm64Ct ChachaPolyBoringssl

namespace XClr

open XQ789

theorem disproof' : ¬ Claim := by
  intro hc
  obtain ⟨k, hk⟩ := exists_kernelOk'
  obtain ⟨tr, t, hrun, hstop, -, hsub⟩ := outer_reach' hk (fun _ => Nat.le_refl _)
  have r : ∀ b, RunTo Program.linux (CallStop (Conc.st (kk b))) (Conc.st (kk b)) (t b) (tr b) :=
    fun b => linux_of_runTo' hk (runTo_callStop_of_nstop (hrun b) (hstop b))
  obtain ⟨e1, a1, c1⟩ := entry' Conc.k1
  obtain ⟨e2, a2, c2⟩ := entry' Conc.k2
  have h := hc _ _ _ _ e1 e2 a1 a2 c1 c2 entry_low' _ _ _ _ (r false) (r true)
  have hm := h.2.2.2.2.2.2.1 Conc.subkeyAt (fun hs => by
    rcases hs with hs | hs
    · exact hs
    · exact subkeyAt_outside' hs)
  apply subkeys_differ'
  rw [show Conc.k1 = kk false from rfl, show Conc.k2 = kk true from rfl, ← hsub false,
    ← hsub true, readBytes_getD_zero, readBytes_getD_zero]
  exact hm

/-- The negation of `ChachaPolyClear.xchacha_seal_clears_key`, spelled as published
(`ChachaPolyClear.xchacha_seal_clears_key_false`). -/
theorem xseal_false :
    ¬ (∀ (s₁ s₂ : State) (k₁ k₂ : List (BitVec 8)),
    CallEntry sealAddr 32768 s₁ → CallEntry sealAddr 32768 s₂ →
    SealArgsOk 32768 s₁ → SealArgsOk 32768 s₂ →
    XChachaCtxAt (s₁.regs.read 0) k₁ s₁ → XChachaCtxAt (s₂.regs.read 0) k₂ s₂ →
    Arm64Ct.LowEq (Secrets.memOnly (CtxKey (s₁.regs.read 0))) s₁ s₂ →
    ∀ s₁' s₂' tr₁ tr₂,
      Arm64Ct.RunTo Program.linux (Arm64Ct.CallStop s₁) s₁ s₁' tr₁ →
      Arm64Ct.RunTo Program.linux (Arm64Ct.CallStop s₂) s₂ s₂' tr₂ →
      ClearedExcept (fun a => InRange (s₁.regs.read 1) (s₁.regs.read 3).toNat a ∨
        InRange (s₁.regs.read 2) 8 a) s₁' s₂') :=
  disproof'

end XClr
end

theorem solution : type_of% @XClr.xseal_false := @XClr.xseal_false
