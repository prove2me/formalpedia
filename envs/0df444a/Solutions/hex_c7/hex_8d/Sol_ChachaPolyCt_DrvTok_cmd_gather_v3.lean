-- Prove2me | solution 1 for ChachaPolyCt.DrvTok.cmd_gather_v3
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T19:24:33.458917+00:00
-- url     : https://prove2.me/submissions/3d994f34-62d2-4dea-9623-c0e670413339

import Definitions.hex_30.hex_68.Def_ChachaPolyCt_DrvTok_v2
import Definitions.hex_2c.hex_e3.Def_ChachaPolyCt_Driver
import Definitions.hex_ce.hex_30.Def_ChachaPolyCt_DrvTok
import Theorems.hex_e7.hex_15.Thm_ChachaPolyCt_ioOk
import Theorems.hex_bb.hex_58.Thm_ChachaPolyCt_startOk_and_exitOk_v2
import Definitions.hex_11.hex_1a.Def_ChachaPolyCt_Heap_v2
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf

section
section
section
section
/-!
# q810: from the first-form command contracts (with one extra fact) to `TokGoal_v2`

`TokGoalX` is `TokGoal` plus: each running final state is at the loop head or has file
descriptor 0 as at the token's entry. With `TokEntry_v2` it gives `TokGoal_v2`: at the loop head
the interpreter's step succeeded, and `take?` succeeds only within standard input; elsewhere the
offset `p'.pos` is the entry's `p.pos`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q810D

theorem take?_pos {stdin : Bytes} {st : St} {n : Nat} {r : Bytes × St}
    (h : take? stdin st n = some r) : r.2.pos ≤ stdin.length := by
  unfold take? at h
  split at h
  · cases h; assumption
  · cases h

theorem takeAll_pos {stdin : Bytes} :
    ∀ {st : St} {ns : List Nat} {r : List Bytes × St}, takeAll stdin st ns = some r →
      st.pos ≤ stdin.length → r.2.pos ≤ stdin.length
  | st, [], r, h, hp => by
    simp only [takeAll, Option.some.injEq] at h; subst h; exact hp
  | st, n :: ns, r, h, _ => by
    simp only [takeAll] at h
    cases h1 : take? stdin st n with
    | none => simp [h1] at h
    | some x =>
      cases h2 : takeAll stdin x.2 ns with
      | none => simp [h1, h2] at h
      | some y =>
        simp [h1, h2] at h
        subst h
        exact takeAll_pos (r := y) h2 (take?_pos h1)

theorem tokStep_pos {stdin : Bytes} {st st' : St} {t : Bytes} {v : Option Bool}
    (h : tokStep stdin st t = some (st', v)) (hp : st.pos ≤ stdin.length) :
    st'.pos ≤ stdin.length := by
  unfold tokStep at h
  cases hpt : parseTok t with
  | none => simp [hpt] at h
  | some tok =>
    simp only [hpt, Option.bind_some] at h
    cases tok <;> simp only [stepTok] at h
    all_goals
      first
      | (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; exact hp)
      | skip
    all_goals
      first
      | (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; exact hp)
      | skip
    all_goals
      first
      | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
            Prod.mk.injEq] at h
         obtain ⟨c, -, x, hx, h⟩ := h
         have hx' := takeAll_pos hx hp
         first
         | (obtain ⟨rfl, -⟩ := h; exact hx')
         | (split at h <;> simp_all))
      | skip
    all_goals
      first
      | (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
            Prod.mk.injEq] at h
         obtain ⟨c, -, h⟩ := h
         obtain ⟨rfl, -⟩ := h
         exact hp)
      | skip
    all_goals
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨x, hx, h⟩ := h
      have hx' := take?_pos hx
      split at h <;> (simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; exact hx')

/-- `TokGoal` with, for the shared result `w`: each running final state is at the loop head or
`w.pos = p.pos`. -/
def TokGoalX (H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (E : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (C : HeapEnv → BitVec 64 → Ctx → State → Prop) (env : HeapEnv) (p : DrvArgs)
    (s S' : Bool → State) : Prop :=
  ImageLoaded (S' false) ∧ ImageLoaded (S' true) ∧
  ∃ w, LowEq (drvSecOut w (S' false)) (S' false) (S' true) ∧
    TokPost H E C env p w (s false) (S' false) ∧ TokPost H E C env p w (s true) (S' true) ∧
    ∀ b, (S' b).status = .Running → (S' b).pc = loopHead ∨ w.pos = p.pos ∨
      ∀ st, DrvRep C env p (s b) st →
        ∃ st' v, tokStep (s b).os.fs.stdin st p.tok = some (st', v) ∧ st'.pos = w.pos

/-- `Cmd` with the goal `TokGoalX`. -/
def CmdX (k : State → State) (H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (E : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (C : HeapEnv → BitVec 64 → Ctx → State → Prop) (env : HeapEnv) (p : DrvArgs)
    (s : Bool → State) (T : BitVec 64) (M : Prop) : Prop :=
  ∀ V : Bool → State, DAt p s (slot p) T V → M →
    TReach k (fun b => TokStop (s b)) V (TokGoalX H E C env p s)

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

theorem toV1 {s : Bool → State} (he : TokEntry_v2 H E C env p s) : TokEntry H E C env p s :=
  ⟨he.1, he.2.1, he.2.2.1, he.2.2.2.1, fun b => (he.2.2.2.2.1 b).1, he.2.2.2.2.2⟩

theorem post_v2 {s₀ s : State} {w : DrvArgs} (hpre : TokPre_v2 H E C env p s₀)
    (hpost : TokPost H E C env p w s₀ s)
    (hx : s.status = .Running → s.pc = loopHead ∨ w.pos = p.pos ∨
      ∀ st, DrvRep C env p s₀ st →
        ∃ st' v, tokStep s₀.os.fs.stdin st p.tok = some (st', v) ∧ st'.pos = w.pos) :
    TokPost_v2 H E C env p w s₀ s := by
  refine ⟨hpost, fun hr => ?_⟩
  obtain ⟨hfr, -, -, -, -, -, -, -, -, -, -, -, -, hloop⟩ := hpost hr
  have hstdin : s.os.fs.stdin = s₀.os.fs.stdin := hfr.2.2.2.2.1
  show w.pos ≤ s.os.fs.stdin.length
  rw [hstdin]
  rcases hx hr with hpc | hw | hst
  · obtain ⟨-, -, -, -, -, -, st, hrep, -⟩ := hpre.1
    obtain ⟨-, -, hstep⟩ := hloop hpc
    obtain ⟨st', v, hts, hrep'⟩ := hstep st hrep
    rw [← hrep'.1]
    exact tokStep_pos hts (hrep.1 ▸ hpre.2)
  · rw [hw]; exact hpre.2
  · obtain ⟨-, -, -, -, -, -, st, hrep, -⟩ := hpre.1
    obtain ⟨st', v, hts, hpos⟩ := hst st hrep
    rw [← hpos]
    exact tokStep_pos hts (hrep.1 ▸ hpre.2)

theorem goal_v2_of_X {s S' : Bool → State} (he : TokEntry_v2 H E C env p s)
    (h : TokGoalX H E C env p s S') : TokGoal_v2 H E C env p s S' := by
  obtain ⟨i1, i2, w, hl, p1, p2, hx⟩ := h
  exact ⟨i1, i2, w, hl, post_v2 (he.2.2.2.2.1 false) p1 (hx false),
    post_v2 (he.2.2.2.2.1 true) p2 (hx true)⟩

theorem treach_mono' {k : State → State} {St : Bool → State → Prop} {S : Bool → State}
    {Q Q' : (Bool → State) → Prop} (h : TReach k St S Q) (hq : ∀ S', Q S' → Q' S') :
    TReach k St S Q' := by
  obtain ⟨tr, S', h1, h2, h3⟩ := h
  exact ⟨tr, S', h1, h2, hq _ h3⟩

theorem cmd_v2_of_X {k : State → State} {s : Bool → State} {T : BitVec 64} {M : Prop}
    (he : TokEntry_v2 H E C env p s) (h : CmdX k H E C env p s T M) : Cmd_v2 k H E C env p s T M :=
  fun V hV hM => treach_mono' (h V hV hM) (fun _ hq => goal_v2_of_X he hq)

end Q810D

end
end

section
section
/-!
# q786 (copied from q771): determinism, runs, instruction fetch (copied from q770)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

set_option maxRecDepth 100000

namespace Q786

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

/-- The instruction word at file offset `o` of the code segment. -/
def word (o : Nat) : BitVec 32 :=
  scriptElfAt (o + 3) ++ scriptElfAt (o + 2) ++ scriptElfAt (o + 1) ++ scriptElfAt o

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

end Q786

end
end

section
section
/-!
# q786 (copied from q771): reads over writes, and what writes keep
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem read32_congr {m m' : Memory} {P : BitVec 64 → Prop} (h : ∀ a, P a → m'.read8 a = m.read8 a)
    (x : BitVec 64) (hx : ∀ i, i < 4 → P (x + BitVec.ofNat 64 i)) : m'.read32 x = m.read32 x := by
  unfold Mem.read32
  rw [h _ (hx 0 (by omega)), h (x + 1#64) (hx 1 (by omega)), h (x + 2#64) (hx 2 (by omega)),
    h (x + 3#64) (hx 3 (by omega))]

theorem read64_congr {m m' : Memory} {P : BitVec 64 → Prop} (h : ∀ a, P a → m'.read8 a = m.read8 a)
    (x : BitVec 64) (hx : ∀ i, i < 8 → P (x + BitVec.ofNat 64 i)) : m'.read64 x = m.read64 x := by
  unfold Mem.read64
  rw [h _ (hx 0 (by omega)), h (x + 1#64) (hx 1 (by omega)), h (x + 2#64) (hx 2 (by omega)),
    h (x + 3#64) (hx 3 (by omega)), h (x + 4#64) (hx 4 (by omega)),
    h (x + 5#64) (hx 5 (by omega)), h (x + 6#64) (hx 6 (by omega)),
    h (x + 7#64) (hx 7 (by omega))]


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

/-- `n` writable bytes at `a`. -/
def RwN (m : Memory) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i, i < n → IsRw m (a + BitVec.ofNat 64 i)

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

/-- `x` is not among the `n` bytes at `a`. -/
def Off (x a : BitVec 64) (n : Nat) : Prop := n ≤ (x - a).toNat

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

theorem bytes32 (v : BitVec 32) :
    v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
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
  simp (disch := omega) only [if_pos, if_neg, decide_eq_true, Bool.true_and]
  congr 1; omega

theorem read32_write32_same (m : Memory) (a : BitVec 64) (v : BitVec 32) :
    (m.write32 a v).read32 a = v := by
  unfold Mem.read32 Mem.write32
  simp (config := { decide := true }) only [read8_write8, BitVec.add_right_inj, if_true, if_false]
  exact bytes32 v

/-- The `k` bytes at `x` are apart from the `n` bytes at `a`. -/
def Apart (x : BitVec 64) (k : Nat) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i, i < k → Off (x + BitVec.ofNat 64 i) a n

theorem read64_write64_apart (m : Memory) (a x v : BitVec 64) (h : Apart x 8 a 8) :
    (m.write64 a v).read64 x = m.read64 x :=
  read64_congr (P := fun y => Off y a 8) (fun y hy => read8_write64_off m a y v hy) x h

theorem read64_write32_apart (m : Memory) (a x : BitVec 64) (v : BitVec 32) (h : Apart x 8 a 4) :
    (m.write32 a v).read64 x = m.read64 x :=
  read64_congr (P := fun y => Off y a 4) (fun y hy => read8_write32_off m a y v hy) x h

end Q786

namespace Q786

end Q786

end
end

section
section
/-!
# q786: lockstep execution of two runs to an arbitrary stop (the driver's token)

`TReach k St S Q`: the two states `S false`, `S true` run, each to the first state where its stop
`St b` holds, with constant-time equivalent effect traces, to states satisfying `Q`. This is
q771's `Reach` (calls, stop `NStop`) with the stop a parameter, so that `main`'s token code, which
stops at `TokStop` and runs inside `main`, can be executed the same way.

- `TReach.done`, `tstep` (one instruction, the same in both runs, same clean effects), `tstepA`
  (no effects of its own), `tstepLdr`, `tstepStr`;
- `treach_call`: an inner call under its `CtCallOut` contract (its `StaysNested` keeps its states
  off any stop whose running states are in `main`);
- `ctRun_of_treach`: the `CtRun` of the code from `entry` to `stop`, from `TReach` of every
  admissible pair.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

def Clean (tr : List Effect) : Prop := ∀ e ∈ tr, ctEffect? e = some e

theorem ctTraceEquiv_of_clean {tr : List Effect} (h : Clean tr) : ctTraceEquiv tr tr := by
  refine ⟨tr, ?_, ?_⟩ <;>
  · unfold ctTrace?
    induction tr with
    | nil => rfl
    | cons a l ih =>
      rw [List.mapM_cons, h a (by simp), ih (fun e he => h e (by simp [he]))]
      rfl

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

theorem ctTraceEquiv_prefix {a b c : List Effect} (hc : Clean c) (h : ctTraceEquiv a b) :
    ctTraceEquiv (c ++ a) (c ++ b) :=
  ctTraceEquiv_append (ctTraceEquiv_of_clean hc) h

variable {k : State → State} {St : Bool → State → Prop} {S : Bool → State}
  {Q : (Bool → State) → Prop}

theorem _root_.ChachaPolyCt.DrvTok.TReach.done (hs : ∀ b, St b (S b)) (h : Q S) : TReach k St S Q :=
  ⟨fun _ => [], S, fun b => .here (hs b), ⟨[], rfl, rfl⟩, h⟩

/-- One instruction, the same in both runs, with the same clean effects. -/
theorem tstep (pcv : BitVec 64) (o : Nat) (i : Instr) (eff : List Effect)
    (f : Bool → State → State)
    (hdec : decode (word o) = some i) (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hi : i ≠ .system false 0#16)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hns : ∀ b, ¬ St b (S b))
    (hx : ∀ b, execInstPure i (S b) = f b (S b))
    (he : ∀ b, instEffects (S b) (f b (S b)) i = eff) (hc : Clean eff)
    (h : TReach k St (fun b => f b (S b)) Q) : TReach k St S Q := by
  obtain ⟨tr, S', hr, hcl, hq⟩ := h
  have hf : ∀ b, (kernelProgram k).fetchMem (S b).mem (S b).pc = some i := by
    intro b
    rw [hpc b, fetch _ (hg b).1 pcv o ha ho h4, hdec]
  have hcl' : Clean (.pc pcv :: eff) := by
    intro e he'
    rw [List.mem_cons] at he'
    rcases he' with rfl | h
    · rfl
    · exact hc e h
  refine ⟨fun b => (.pc pcv :: eff) ++ tr b, S', fun b => ?_, ctTraceEquiv_prefix hcl' hcl, hq⟩
  have hstep : Step (kernelProgram k) (S b) (f b (S b)) := by
    rw [← hx b]; exact Step.exec (hg b).2.1 (hf b) hi
  have e : stepEffects (kernelProgram k) (S b) (f b (S b)) = .pc pcv :: eff := by
    unfold stepEffects
    rw [hf b]
    simp only [he b, hpc b]
  rw [← e]
  exact .step (hns b) hstep (hr b)

theorem clean_nil : Clean [] := fun _ h => (List.not_mem_nil h).elim

theorem clean_read (a : BitVec 64) (n : Nat) : Clean [.memRead a n] := by
  intro e h; simp at h; subst h; rfl

theorem clean_write (a : BitVec 64) (n : Nat) : Clean [.memWrite a n] := by
  intro e h; simp at h; subst h; rfl

/-- A DIT-covered instruction without effects of its own. -/
theorem tstepA (pcv : BitVec 64) (o : Nat) (i : Instr) (f : Bool → State → State)
    (hdec : decode (word o) = some i) (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hi : i ≠ .system false 0#16)
    (hcov : isDitCovered i = true) (hbase : ∀ s s' : State, instEffectsBase s s' i = [])
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hns : ∀ b, ¬ St b (S b))
    (hx : ∀ b, execInstPure i (S b) = f b (S b))
    (h : TReach k St (fun b => f b (S b)) Q) : TReach k St S Q := by
  refine tstep pcv o i [] f hdec ha ho h4 hi hg hpc hns hx (fun b => ?_) clean_nil h
  unfold instEffects
  rw [(hg b).2.2, hcov]
  exact hbase _ _

/-- The value a load of width `w` writes to its register. -/
def ldVal (w : Width) (x : BitVec 64) : BitVec 64 :=
  match w with
  | .W32 => (x.truncate 32).zeroExtend 64
  | .W64 => x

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

/-- A load from readable memory, the same address in both runs. -/
theorem tstepLdr (pcv : BitVec 64) (o : Nat) (w : Width) (sz : MemWidth) (d : BitVec 5)
    (addr : AddrMode) (ea : BitVec 64) (v : Bool → BitVec 64)
    (hdec : decode (word o) = some (.ldr w sz false (.gpr d) addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hd : (d == 31#5) = false)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hns : ∀ b, ¬ St b (S b))
    (hal : ∀ b, checkAddrSPAligned (S b) addr = true)
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hr : ∀ b, (S b).mem.canRead ea sz.bytes = true)
    (hv : ∀ b, ldVal w ((S b).mem.readSized sz false ea) = v b)
    (h : TReach k St (fun b => { S b with regs := (S b).regs.write d (v b), pc := pcv + 4#64 }) Q) :
    TReach k St S Q := by
  refine tstep pcv o _ [.memRead ea sz.bytes]
    (fun b s => { s with regs := s.regs.write d (v b), pc := pcv + 4#64 })
    hdec ha ho h4 (by simp) hg hpc hns (fun b => ?_) (fun b => ?_) (clean_read _ _) h
  · rw [exec_ldr (S b) w sz d addr ea (v b) hd (hal b) (hea b) (hr b) (hv b), hpc b]
  · exact eff_ldr _ _ w sz _ addr ea (hg b).2.2 (hal b) (by rw [hea b]) (hr b)

/-- A store to writable memory, the same address in both runs. -/
theorem tstepStr (pcv : BitVec 64) (o : Nat) (sz : MemWidth) (rt : Reg)
    (addr : AddrMode) (ea : BitVec 64) (v : Bool → BitVec 64)
    (hdec : decode (word o) = some (.str sz rt addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hns : ∀ b, ¬ St b (S b))
    (hal : ∀ b, checkAddrSPAligned (S b) addr = true)
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hw : ∀ b, RwN (S b).mem ea sz.bytes)
    (hv : ∀ b, (S b).readReg64 rt = v b)
    (h : TReach k St (fun b => { S b with
      mem := (S b).mem.writeSized sz ea (v b), pc := pcv + 4#64 }) Q) :
    TReach k St S Q := by
  refine tstep pcv o _ [.memWrite ea sz.bytes]
    (fun b s => { s with mem := s.mem.writeSized sz ea (v b), pc := pcv + 4#64 })
    hdec ha ho h4 (by simp) hg hpc hns (fun b => ?_) (fun b => ?_) (clean_write _ _) h
  · simp only [execInstPure, execStr, hal b, hea b, canWrite_rw (hw b), Bool.not_true,
      Bool.false_eq_true, if_false, hv b, CpuState.setMem, CpuState.advancePC, hpc b]
  · simp only [instEffects, (hg b).2.2, isDitCovered, Bool.and_true, if_true, instEffectsBase,
      hal b, hea b, canWrite_rw (hw b), Bool.not_true, Bool.false_eq_true, if_false]

/-! ## Inner calls -/

theorem step_running' {prog : Program} {s t : State} (h : Step prog s t) : s.status = .Running := by
  cases h <;> assumption

theorem runTo_stop {prog : Program} {stop : State → Prop} {s v : State} {tr : List Effect}
    (h : RunTo prog stop s v tr) : stop v := by
  induction h with
  | here h => exact h
  | step _ _ _ ih => exact ih

theorem runTo_compose {prog : Program} {stopIn stopOut : State → Prop} {t u v : State}
    {a b : List Effect}
    (h1 : RunTo prog stopIn t u a) (hne : ∀ w, ¬ stopIn w → w.status = .Running → ¬ stopOut w)
    (h2 : RunTo prog stopOut u v b) : RunTo prog stopOut t v (a ++ b) := by
  induction h1 with
  | here _ => exact h2
  | step hc hs _ ih =>
    rw [List.append_assoc]
    exact .step (hne _ hc (step_running' hs)) hs (ih h2)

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

theorem lowEq_refl (S : Secrets) (s : State) : LowEq S s s :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- The stop of `StaysNested`. -/
def NStop (t u : State) : Prop := CallStop t u ∨ t.sp.toNat < u.sp.toNat ∨ InMain u.pc

/-- A run to `CallStop` that stays nested is a run to `NStop`. -/
theorem nrun_of_staysNested {prog : Program} {t v : State} {tr : List Effect}
    (hn : StaysNested prog t) (h : RunTo prog (CallStop t) t v tr) :
    RunTo prog (NStop t) t v tr := by
  have := hn v tr h
  -- `StaysNested`'s stop is literally `NStop t`
  exact this

/-- A stop whose running states are in `main`, at or above `sp₀`. -/
def MainStop (St : State → Prop) (sp₀ : BitVec 64) : Prop :=
  ∀ u, St u → u.status = .Running → InMain u.pc ∨ sp₀.toNat < u.sp.toNat

/-- An inner call made by both runs at `T` under the contract `hc`, its admissible pair: the
callee runs to its return (or the end of the process) without meeting the outer stop, and the
outer runs continue from there. -/
theorem treach_call {entry : BitVec 64} {P W : Type} {Pre : P → State → Prop}
    {secIn : P → Secrets} {secOut : P → W → State → State → Secrets}
    {Post : P → W → State → State → Prop} {T : Bool → State}
    (hc : CtCallOut (kernelProgram k) entry Pre secIn secOut Post) (p : P)
    (hpc : ∀ b, (T b).pc = entry) (hrun : ∀ b, (T b).status = .Running)
    (hil : ∀ b, ImageLoaded (T b)) (hns : ∀ b, ¬ CallStop (T b) (T b))
    (hpre : ∀ b, EnvOk (T b) ∧ (T b).dit = true ∧ (T b).sp.toNat % 16 = 0 ∧
      (T b).regs.read 30 ∈ returnSites entry ∧ Pre p (T b))
    (hlow : LowEq (secIn p) (T false) (T true))
    (hst : ∀ b, MainStop (St b) (T b).sp)
    (h : ∀ (w : W) (U : Bool → State), (∀ b, CallStop (T b) (U b)) → (∀ b, ImageLoaded (U b)) →
      LowEq (secOut p w (T false) (U false)) (U false) (U true) →
      (∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit ∧ Post p w (T b) (U b)) →
      TReach k St U Q) :
    TReach k St T Q := by
  obtain ⟨hrun1, hnest⟩ := hc
  obtain ⟨-, hall⟩ := hrun1 p (T false) (T true) (hpc false) (hrun false) (hil false)
    (hil true) (hns false) (hns true) (hpre false) (hpre true) hlow
  -- each run exists (the contract's reachability, at the pair `(T b, T b)`)
  have hex : ∀ b, ∃ U tr, RunTo (kernelProgram k) (CallStop (T b)) (T b) U tr := fun b =>
    runTo_of_reaches (hrun1 p (T b) (T b) (hpc b) (hrun b) (hil b) (hil b) (hns b) (hns b)
      (hpre b) (hpre b) (lowEq_refl _ _)).1
  obtain ⟨U0, tr0, r0⟩ := hex false
  obtain ⟨U1, tr1, r1⟩ := hex true
  obtain ⟨heq, hil0, hil1, w, hlowU, hp0, hp1⟩ := hall U0 U1 tr0 tr1 r0 r1
  let U : Bool → State := fun b => if b then U1 else U0
  let trs : Bool → List Effect := fun b => if b then tr1 else tr0
  have rU : ∀ b, RunTo (kernelProgram k) (CallStop (T b)) (T b) (U b) (trs b) := by
    intro b; cases b
    · exact r0
    · exact r1
  obtain ⟨tr', S', hr', hcl', hq'⟩ := h w U (fun b => runTo_stop (rU b))
    (fun b => by cases b <;> assumption) hlowU (fun b => by cases b <;> assumption)
  refine ⟨fun b => trs b ++ tr' b, S', fun b => ?_, ctTraceEquiv_append heq hcl', hq'⟩
  have hn := hnest p (T b) (hpc b) (hrun b) (hil b) (hns b) (hpre b)
  refine runTo_compose (nrun_of_staysNested hn (rU b)) (fun u hu hr hs => ?_) (hr' b)
  rcases hst b u hs hr with hm | hsp
  · exact hu (Or.inr (Or.inr hm))
  · exact hu (Or.inr (Or.inl hsp))

end Q786

end
end

section
section
/-!
# q786: M17's `CtRun` from lockstep runs of the token (`drvOk_of_treach`)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

end Q786

end
end

section
section
/-!
# q786: leaf calls from `main` inside a token (the dispatch chain's `strncmp`/`strcmp`)

`CallInv env p s₀ S R`: both runs at `main`'s stack pointer, the image loaded, the shared
environment, memory changed since the token's entry `s₀` only in the scratch stack and the extra
bytes `R` (permissions and VM metadata not at all), the operating-system state and the thread
pointer unchanged, and the two runs low-equivalent for the token's secrets.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem metaReadable_of_pv {m m' : Memory} {a : BitVec 64} (hp : m'.perm a = m.perm a)
    (hv : m'.vmMeta a = m.vmMeta a) : m'.metaReadable a = m.metaReadable a := by
  unfold Mem.metaReadable
  unfold Mem.perm at hp
  unfold Mem.vmMeta at hv
  rcases h1 : m.cells a with _ | ⟨_ | ⟨p, v⟩, c⟩ <;>
    rcases h2 : m'.cells a with _ | ⟨_ | ⟨p', v'⟩, c'⟩ <;>
    rw [h1] at hp hv <;> rw [h2] at hp hv <;> simp at hp hv ⊢
  rw [hv]

theorem isRw_of_pv {m m' : Memory} {a : BitVec 64} (hp : m'.perm a = m.perm a)
    (hv : m'.vmMeta a = m.vmMeta a) (h : IsRw m a) : IsRw m' a :=
  ⟨hp.trans h.1, (metaReadable_of_pv hp hv).trans h.2⟩

theorem isReadable_of_pv {m m' : Memory} {a : BitVec 64} (hp : m'.perm a = m.perm a)
    (hv : m'.vmMeta a = m.vmMeta a) (h : IsReadable m a) : IsReadable m' a :=
  ⟨by rw [hp]; exact h.1, (metaReadable_of_pv hp hv).trans h.2⟩

theorem lowEq_mono {S T : Secrets} {s₁ s₂ : State} (hs : S.Sub T) (h : LowEq S s₁ s₂) :
    LowEq T s₁ s₂ := by
  obtain ⟨hr, hl, hh, hf, hp, hv, hm, rest⟩ := h
  obtain ⟨sr, sl, sh, sf, sm⟩ := hs
  exact ⟨fun i hi => hr i (fun h => hi (sr i h)), fun i hi => hl i (fun h => hi (sl i h)),
    fun i hi => hh i (fun h => hi (sh i h)), fun hi => hf (fun h => hi (sf h)), hp, hv,
    fun a ha => hm a (fun h => ha (sm a h)), rest⟩

/-- Registers outside `S`'s secret ones that hold equal values may be made public. -/
theorem lowEq_pubRegs {S : Secrets} {s₁ s₂ : State} (P : BitVec 5 → Prop)
    (hP : ∀ i, P i → s₁.regs.read i = s₂.regs.read i) (h : LowEq S s₁ s₂) :
    LowEq { S with regs := fun i => S.regs i ∧ ¬ P i } s₁ s₂ := by
  obtain ⟨hr, rest⟩ := h
  refine ⟨fun i hi => ?_, rest⟩
  by_cases hp : P i
  · exact hP i hp
  · exact hr i (fun h => hi ⟨h, hp⟩)

theorem inWritableImage_inImage {a : BitVec 64} (h : InWritableImage a) : InImage a := by
  unfold InWritableImage InRange at h
  unfold InImage InRange
  have e1 : (0x100fe10#64 : BitVec 64).toNat = 0x100fe10 := rfl
  have e2 : (0x1010e78#64 : BitVec 64).toNat = 0x1010e78 := rfl
  have e3 : (0x1000000#64 : BitVec 64).toNat = 0x1000000 := rfl
  rw [e1, e2] at h; rw [e3]
  omega

/-- `EnvOk` survives a call that keeps the environment. -/
theorem envOk_of_kept {s₀ s : State} (h : EnvOk s₀) (hk : EnvKept s₀ s) : EnvOk s :=
  ⟨hk.1.trans h.1, fun a ha =>
    isRw_of_pv (hk.2.1 a (inWritableImage_inImage ha)).1 (hk.2.1 a (inWritableImage_inImage ha)).2
      (h.2.1 a ha),
   fun a ha => (hk.2.2 a (Or.inr (Or.inr (Or.inl ha)))).trans (h.2.2 a ha)⟩

theorem memFrame_trans {A B : BitVec 64 → Prop} {s₁ s₂ s₃ : State} (h1 : MemFrame A s₁ s₂)
    (h2 : MemFrame B s₂ s₃) : MemFrame (fun a => A a ∨ B a) s₁ s₃ := by
  intro a ha
  have a1 := h1 a (fun h => ha (Or.inl h))
  have a2 := h2 a (fun h => ha (Or.inr h))
  exact ⟨a2.1.trans a1.1, a2.2.1.trans a1.2.1, a2.2.2.trans a1.2.2⟩

theorem memFrame_mono {A B : BitVec 64 → Prop} {s₁ s₂ : State} (h : MemFrame A s₁ s₂)
    (hab : ∀ a, A a → B a) : MemFrame B s₁ s₂ :=
  fun a ha => h a (fun h' => ha (hab a h'))

end Q786

end
end

section
section
/-! # q786: a `strcmp` call from `main` (the analogue of `treach_strncmp`) -/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

end Q786

end
end

section
section
/-!
# q786: `DrvMem` survives code that writes only `main`'s frame and the scratch stack

`drvMem_of_frame`: from `DrvMem` at `s₀`, a later state with the same permissions, VM metadata,
operating-system state, thread pointer and stack pointer, whose bytes differ only in `main`'s frame
and the scratch stack below it, satisfies `DrvMem` for the same parameter. (The representations
`HInv` and `EInv` are carried by the families' `frame` clauses.) This covers every stretch of a
token between calls that change other memory: `main`'s own stores to its locals, and leaf calls
that write only their own stack.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem toNat_add_ofNat (a : BitVec 64) (j : Nat) (h : a.toNat + j < 2 ^ 64) :
    (a + BitVec.ofNat 64 j).toNat = a.toNat + j := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have : j < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt h]

theorem readLe_congr {m m' : Memory} {a : BitVec 64} {n : Nat}
    (h : ∀ j, j < n → m'.read8 (a + BitVec.ofNat 64 j) = m.read8 (a + BitVec.ofNat 64 j)) :
    readLe m' a n = readLe m a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have h0 := h 0 (Nat.succ_pos _)
    rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a] at h0
    show (m'.read8 a).toNat + 256 * readLe m' (a + 1#64) n =
      (m.read8 a).toNat + 256 * readLe m (a + 1#64) n
    rw [h0, ih (fun j hj => ?_)]
    rw [show a + 1#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (j + 1) by
      rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (1#64)]]
    exact h (j + 1) (by omega)

theorem readBytes_congr {m m' : Memory} {a : BitVec 64} {n : Nat}
    (h : ∀ j, j < n → m'.read8 (a + BitVec.ofNat 64 j) = m.read8 (a + BitVec.ofNat 64 j)) :
    readBytes m' a n = readBytes m a n := by
  unfold readBytes
  exact List.map_congr_left (fun j hj => h j (List.mem_range.mp hj))

theorem errStatic_image {a : BitVec 64} (h : ErrStatic a) : InImage a := by
  simp only [ErrStatic, InRange, InImage, bsslThreadLocalAddr, muslTsdAddr, tdTsdAddr,
    tdTsdUsedAddr, BitVec.toNat_ofNat] at *
  omega

theorem hooks_image {a : BitVec 64} (h : OsslHookBytes a) : InImage a := by
  simp only [OsslHookBytes, InRange, InImage, osslHooksAddr, BitVec.toNat_ofNat] at *
  omega

theorem exitBytes_image {a : BitVec 64} (h : ExitBytes a) : InImage a := by
  simp only [ExitBytes, ExitStatics, InRange, InImage, finiBoundsAddr, oflHeadAddr, oflLockAddr,
    stdinUsedAddr, stdoutUsedAddr, stderrUsedAddr, stderrFileAddr, libcAddr, BitVec.reduceAdd,
    BitVec.toNat_ofNat] at *
  omega

theorem drvGlobals_image {a : BitVec 64} (h : DrvGlobals a) : InImage a := by
  simp only [DrvGlobals, InRange, InImage, slotsAddr, BitVec.toNat_ofNat] at *
  omega

/-- A byte at offset `j < n` of a range `[x, x + n)` that does not wrap. -/
theorem inRange_off (x : BitVec 64) (n j : Nat) (hj : j < n) (hx : x.toNat + n ≤ 2 ^ 64) :
    InRange x n (x + BitVec.ofNat 64 j) := by
  unfold InRange
  rw [toNat_add_ofNat x j (by omega)]
  omega

/-- Every byte of a range inside the image. -/
theorem img_range (x : BitVec 64) (n : Nat) (h : 0x1000000 ≤ x.toNat ∧ x.toNat + n ≤ 0x1012000) :
    ∀ j, j < n → InImage (x + BitVec.ofNat 64 j) := by
  intro j hj
  unfold InImage InRange
  rw [toNat_add_ofNat x j (by omega)]
  simp only [BitVec.toNat_ofNat]
  omega

theorem drvMem_of_frame {prog : Program}
    {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk_v2 prog H) (hE : ErrOk prog H E) {env : HeapEnv} {p : DrvArgs} {s₀ s : State}
    (hd : DrvMem H E env p s₀) (hst : s.status = .Running) (hsp : s.sp = s₀.sp)
    (hpv : ∀ a, s.mem.perm a = s₀.mem.perm a ∧ s.mem.vmMeta a = s₀.mem.vmMeta a)
    (hby : ∀ a, ¬ (MainFrame p a ∨ DrvScratch p a) → s.mem.read8 a = s₀.mem.read8 a)
    (hos : s.os = s₀.os) (htp : s.tpidrEl0 = s₀.tpidrEl0) : DrvMem H E env p s := by
  obtain ⟨d1, d2, dH, dE, dB, dPre, dHk, dEnv, dSl, dNs, dCap, dLe, dC0, dEnt, dArgv, dAb, dPb,
    dIn, dOut, dReg, dAo, dDis, dExit, dAl, dLo, dHi⟩ := hd
  have nOth : ∀ a, ¬ env.others a → s.mem.read8 a = s₀.mem.read8 a := fun a ha =>
    hby a (fun h => ha (dReg a h).1)
  have nImg : ∀ a, InImage a → s.mem.read8 a = s₀.mem.read8 a := fun a ha =>
    nOth a (fun h => env.others_offImage a h ha)
  have hlive := (hH.live env p.L p.R p.b p.n p.t s₀ dH).2
  have nLive : ∀ e ∈ p.L, ∀ a, InRange e.1 e.2 a → s.mem.read8 a = s₀.mem.read8 a :=
    fun e he a ha => nOth a ((hlive e he).2 a ha).2.1
  have rd : ∀ a, IsReadable s₀.mem a → IsReadable s.mem a := fun a h =>
    isReadable_of_pv (hpv a).1 (hpv a).2 h
  have rw' : ∀ a, IsRw s₀.mem a → IsRw s.mem a := fun a h => isRw_of_pv (hpv a).1 (hpv a).2 h
  have imgLe : ∀ (x : BitVec 64) (n : Nat), (∀ j, j < n → InImage (x + BitVec.ofNat 64 j)) →
      readLe s.mem x n = readLe s₀.mem x n := fun x n h =>
    readLe_congr fun j hj => nImg _ (h j hj)
  have hDis : ∀ a, ArgvMem p a → s.mem.read8 a = s₀.mem.read8 a := fun a ha =>
    hby a (fun h => dDis a h ha)
  refine ⟨hst, hsp.trans d2, ?_, ?_, dB, ?_, ?_, ?_, ?_, ?_, ?_, dLe, dC0, ?_, ?_, dAb, dPb,
    hos ▸ dIn, hos ▸ dOut, fun a ha => ⟨(dReg a ha).1, rw' a (dReg a ha).2⟩, dAo, dDis, ?_, dAl,
    dLo, dHi⟩
  · -- the allocator's representation
    refine hH.frame env p.L p.R p.b p.n p.t s₀ s dH ⟨fun a => hpv a, fun a _ ho _ => nOth a ho,
      by rw [hos], by rw [hos], by show s.os.physMemAvail = s₀.os.physMemAvail; rw [hos], htp⟩
  · -- the error queue's
    refine hE.frame env p.O p.Q s₀ s dE ⟨fun a ha => ⟨(hpv a).1, (hpv a).2, ?_⟩, htp⟩
    rcases ha with ha | ⟨e, he, ha⟩
    · exact nImg a (errStatic_image ha)
    · exact nLive e (dB.2.2.1 e he) a ha
  · -- the contexts' size prefixes
    intro x hx
    rw [← dPre x hx]
    obtain ⟨hL, -⟩ := dB.2.2.2.2.1 x hx
    have hb := (hlive _ hL).1
    refine readLe_congr fun j hj => nLive _ hL _ (inRange_off _ _ _ (by simp [ctxBlock]; omega)
      (by simp only [ctxBlock] at hb ⊢; omega))
  · intro a ha
    exact ⟨rd a (dHk a ha).1, (nImg a (hooks_image ha)).trans (dHk a ha).2⟩
  · refine ⟨htp.trans dEnv.1, fun a ha => rw' a (dEnv.2.1 a ha), fun a ha => ?_⟩
    refine (nImg a ?_).trans (dEnv.2.2 a ha)
    simp only [InVmlock, InRange, vmlockAddr, InImage, BitVec.toNat_ofNat] at ha ⊢
    omega
  · rw [← dSl]; exact imgLe _ _ fun j hj => drvGlobals_image (by
      unfold DrvGlobals; exact (inRange_off slotsAddr 24 j (by omega) (by decide)))
  · rw [← dNs]; exact imgLe _ _ fun j hj => drvGlobals_image (by
      unfold DrvGlobals
      have := inRange_off slotsAddr 24 (8 + j) (by omega) (by decide)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this)
  · rw [← dCap]; exact imgLe _ _ fun j hj => drvGlobals_image (by
      unfold DrvGlobals
      have := inRange_off slotsAddr 24 (16 + j) (by omega) (by decide)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this)
  · -- the table's entries
    intro j hj
    have hcap : p.cap ≠ 0 := by omega
    have hT : (p.tab, 16 * p.cap) ∈ p.L := by
      have := dB.2.2.2.1 (p.tab, 16 * p.cap) (by simp [DrvArgs.tableBlock, hcap])
      exact this.1
    have hb := (hlive _ hT).1
    have tb : ∀ o, o < 16 → s.mem.read8 (p.tab + BitVec.ofNat 64 (16 * j + o)) =
        s₀.mem.read8 (p.tab + BitVec.ofNat 64 (16 * j + o)) := fun o ho =>
      nLive _ hT _ (inRange_off _ _ _ (by simp only at hb ⊢; omega) (by simp only at hb ⊢; omega))
    have h0 := dEnt j hj
    revert h0
    cases p.slots[j]'hj with
    | none => intro h0; show s.mem.read8 _ = _; rw [tb 9 (by omega)]; exact h0
    | some x =>
      rintro ⟨e1, e2, e3⟩
      refine ⟨?_, by rw [tb 8 (by omega)]; exact e2, by rw [tb 9 (by omega)]; exact e3⟩
      rw [← e1]
      refine readLe_congr fun i hi => ?_
      have := tb i (by omega)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  · -- the command line
    obtain ⟨a1, a2, a3⟩ := dArgv
    refine ⟨a1, fun j hj => ⟨?_, ?_⟩, fun a ha => rd a (a3 a ha)⟩
    · rw [← (a2 j hj).1]
      refine readLe_congr fun i hi => hDis _ (Or.inl ?_)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_off _ _ _ (by omega) (by omega)
    · refine (readBytes_congr fun i hi => hDis _ (Or.inr ⟨j, hj, ?_⟩)).trans (a2 j hj).2
      exact inRange_off _ _ _ hi (by have := dPb j hj; omega)
  · -- the exit path's view
    obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12⟩ := dExit
    have il : ∀ (x : BitVec 64) (n : Nat), 0x1000000 ≤ x.toNat ∧ x.toNat + n ≤ 0x1012000 →
        readLe s.mem x n = readLe s₀.mem x n := fun x n h => imgLe x n (img_range x n h)
    refine ⟨fun a ha => rd a (x1 a ha), fun a ha => rw' a (x2 a ha), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩
    · rw [il _ _ (by decide), il _ _ (by decide)]; exact x3
    · rw [il _ _ (by decide)]; exact x4
    · rw [il _ _ (by decide)]; exact x5
    · rw [nImg _ (by simp only [InImage, InRange, libcAddr, BitVec.reduceAdd, BitVec.toNat_ofNat]; omega)]
      exact x6
    · rw [il _ _ (by decide)]; exact x7
    · rw [il _ _ (by decide)]; exact x8
    · rw [il _ _ (by decide)]; exact x9
    · rw [il _ _ (by decide)]; exact x10
    · rw [il _ _ (by decide), il _ _ (by decide)]; exact x11
    · rw [il _ _ (by decide), il _ _ (by decide)]; exact x12

end Q786

end
end

section
section
/-!
# q786: the effects of the register and branch instructions `main`'s dispatch uses
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem addWC_add (x y : BitVec 64) : (AddWithCarry64 x y false).1 = x + y := by
  show ((0#65 + (y.zeroExtend 65 + x.zeroExtend 65)).truncate 64) = x + y
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  have := y.isLt
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_ofNat]
  omega

theorem exec_movx (s : State) (d m : BitVec 5) (hd : (d == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.logicalShift .W64 .ORR (.gpr d) .xzr (.gpr m) .LSL 0) s
      = { s with regs := s.regs.write d (s.regs.read m), pc := s.pc + 4#64 } := by
  simp [execInstPure, execLogicalShift, evalLogical, shiftVal, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hm, shift64]

theorem exec_adrp (s : State) (d : BitVec 5) (off v : BitVec 64) (hd : (d == 31#5) = false)
    (h : (s.pc &&& 0xfffffffffffff000#64) + off = v) :
    execInstPure (.adr true (.gpr d) off) s
      = { s with regs := s.regs.write d v, pc := s.pc + 4#64 } := by
  subst h
  simp only [execInstPure, CpuState.writeReg64, CpuState.advancePC, hd, if_true,
    Bool.false_eq_true, if_false]

theorem exec_addi (s : State) (d n : BitVec 5) (imm : BitVec 12) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false) s
      = { s with regs := s.regs.write d (s.regs.read n + imm.zeroExtend 64), pc := s.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn]
  rw [addWC_add]

theorem exec_movz32 (s : State) (d : BitVec 5) (imm : BitVec 16) (hd : (d == 31#5) = false) :
    execInstPure (.moveWide .W32 .MOVZ (.gpr d) imm 0) s
      = { s with regs := s.regs.write d (imm.zeroExtend 64), pc := s.pc + 4#64 } := by
  simp [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd]

theorem exec_bl (s : State) (off : BitVec 64) :
    execInstPure (.bl off) s = { s with regs := s.regs.write 30#5 (s.pc + 4#64), pc := s.pc + off } := by
  rfl

theorem exec_cbz32 (s : State) (off : BitVec 64) (d : BitVec 5) :
    execInstPure (.cbz .W32 false (.gpr d) off) s
      = { s with pc := if (s.readReg .W32 (.gpr d) == 0#64) = true then s.pc + off else s.pc + 4#64 } := by
  show (if _ then s.setPC (s.pc + off) else s.advancePC) = _
  by_cases hz : (s.readReg .W32 (.gpr d) == 0#64) = true
  · simp only [hz, if_true]; rfl
  · simp only [hz, if_false, Bool.false_eq_true]; rfl

end Q786

end
end

section
section
/-!
# q786: one probe of `main`'s dispatch chain

`mov x0, x27; adrp x1, 0x1000000; add x1, x1, #lit; mov w2, #n; bl strncmp; cbz w0, target`:
both runs call `strncmp(tok, lit, n)` and branch the same way on its public result.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem rd_write (r : RegFile) (d i : BitVec 5) (v : BitVec 64) :
    (r.write d v).read i = if i = d then v else r.read i := rfl

/-- A stop whose running states are at a loop head or at `main`'s epilogue (`TokStop`). -/
def TokLike (St : Bool → State → Prop) : Prop :=
  ∀ b u, St b u → u.status = .Running → u.pc = loopHead ∨ u.pc = mainEpilogue

theorem tokLike_tokStop (s : Bool → State) : TokLike (fun b => TokStop (s b)) := by
  intro b u h hr
  rcases h with ⟨-, -, (⟨h, -⟩ | h)⟩ | ⟨c, h⟩ | ⟨c, h⟩
  · exact Or.inl h
  · exact Or.inr h
  · rw [hr] at h; cases h
  · rw [hr] at h; cases h

theorem mainStop_of_tokLike {St : Bool → State → Prop} (h : TokLike St) (sp : BitVec 64) :
    ∀ b, MainStop (St b) sp := by
  intro b u hs hr
  left
  rcases h b u hs hr with e | e <;> rw [e] <;> unfold InMain <;> decide

theorem not_stop {St : Bool → State → Prop} (h : TokLike St) {u : State} {b : Bool}
    (hr : u.status = .Running) (h1 : u.pc ≠ loopHead) (h2 : u.pc ≠ mainEpilogue) : ¬ St b u :=
  fun hs => (h b u hs hr).elim h1 h2

end Q786

end
end

section
section
/-!
# Strings the dispatch compares: literals in read-only data, the token on the command line

`CStrAt` facts for the dispatch's `strncmp`/`strcmp` arguments, their transport along a
`MemFrame`, and the secrecy facts (`drvSec` memory is off the image and off the command line).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

/-- `CStrAt` along a memory frame that misses the string. -/
theorem cstrAt_frame {fp : BitVec 64 → Prop} {s₀ s : State} {a : BitVec 64} {u : Bytes}
    (hf : MemFrame fp s₀ s) (h : CStrAt s₀.mem a u)
    (hd : ∀ j, j ≤ u.length → ¬ fp (a + BitVec.ofNat 64 j)) : CStrAt s.mem a u := by
  refine ⟨h.1, h.2.1, ?_, ?_⟩
  · rw [← h.2.2.1]; unfold readBytes
    refine List.map_congr_left (fun j hj => ?_)
    have hj := List.mem_range.mp hj
    exact (hf _ (hd j (by omega))).2.2
  · intro j hj
    obtain ⟨hp, hv, -⟩ := hf _ (hd j hj)
    obtain ⟨⟨q, hq, hr⟩, hm⟩ := h.2.2.2 j hj
    refine ⟨⟨q, by rw [hp]; exact hq, hr⟩, ?_⟩
    rw [metaReadable_of_pv hp hv]; exact hm

theorem cstr_tok (p : DrvArgs) : cstr (p.args.getD (p.i - 1) []) = tokStr p ++ [0#8] := by
  unfold cstr tokStr DrvArgs.tok; rw [List.getD_eq_getElem?_getD]

theorem tokStr_nz (p : DrvArgs) : ∀ b ∈ tokStr p, b ≠ 0#8 := by
  intro b hb
  unfold tokStr at hb
  have := List.all_takeWhile (p := fun x : BitVec 8 => decide (x ≠ 0#8)) (l := p.tok)
  rw [List.all_eq_true] at this
  simpa using this b hb

/-- The token is a C string on the command line, and every byte of it is command line. -/
theorem tok_cstrAt {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {E : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv} {p : DrvArgs}
    {s : State} (hd : DrvMem H E env p s) (hi1 : 1 ≤ p.i) (hi2 : p.i ≤ p.args.length) :
    CStrAt s.mem (tokAddr p) (tokStr p) ∧
      readLe s.mem (p.argv + BitVec.ofNat 64 (8 * p.i)) 8 = (tokAddr p).toNat ∧
      ∀ a, InRange (tokAddr p) ((tokStr p).length + 1) a → ArgvMem p a := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hav, -, hb48, -⟩ := hd
  obtain ⟨hlen, hj, hrd⟩ := hav
  have hlt : p.i - 1 < p.argp.length := by omega
  have ht : tokAddr p = p.argp[p.i - 1]'hlt := by
    unfold tokAddr; rw [List.getElem?_eq_getElem hlt]; rfl
  obtain ⟨hle, hbytes⟩ := hj (p.i - 1) hlt
  have hcl := cstr_tok p
  have hlen' : (cstr (p.args.getD (p.i - 1) [])).length = (tokStr p).length + 1 := by
    rw [hcl, List.length_append, List.length_singleton]
  have hmem : ∀ a, InRange (tokAddr p) ((tokStr p).length + 1) a → ArgvMem p a := by
    intro a ha
    refine Or.inr ⟨p.i - 1, hlt, ?_⟩
    rw [hlen', ← ht]; exact ha
  have h48 := hb48 (p.i - 1) hlt
  rw [hlen', ← ht] at h48
  refine ⟨⟨by omega, tokStr_nz p, ?_, ?_⟩, ?_, hmem⟩
  · rw [← hlen', ht, hbytes, hcl]
  · intro j hj
    apply hrd; apply hmem
    unfold InRange
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  · rw [ht, ← hle]; congr 2; congr 1; omega

end Q786

end
end

section
section
/-! # q786: `cbz w0` / `cbnz w0` on a call's public result -/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem exec_cbnz32 (s : State) (off : BitVec 64) (d : BitVec 5) :
    execInstPure (.cbz .W32 true (.gpr d) off) s
      = { s with pc := if (s.readReg .W32 (.gpr d) == 0#64) = true then s.pc + 4#64 else s.pc + off } := by
  show (if _ then s.setPC (s.pc + off) else s.advancePC) = _
  by_cases hz : (s.readReg .W32 (.gpr d) == 0#64) = true
  · simp only [hz, if_true]; rfl
  · simp only [hz, if_false, Bool.false_eq_true]; rfl

end Q786

end
end

section
section
/-! # q786: `bl strncmp` / `bl strcmp` from `main`, through the call to its return site -/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

/-- The state after `bl`: return address `r` in `x30`, `pc` at the callee. -/
def blS (r tgt : BitVec 64) (s : State) : State := { s with regs := s.regs.write 30#5 r, pc := tgt }

theorem bl_step {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}
    (htl : TokLike St) (o : Nat) (offbl tgt : BitVec 64)
    (hdec : decode (word o) = some (.bl offbl)) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hnl : BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue)
    (hbl : BitVec.ofNat 64 (0x1001000 + o) + offbl = tgt)
    {S : Bool → State} (hg : Good S) (hpc : ∀ b, (S b).pc = BitVec.ofNat 64 (0x1001000 + o))
    (h : TReach k St (fun b => blS (BitVec.ofNat 64 (0x1001000 + o + 4)) tgt (S b)) Q) :
    TReach k St S Q := by
  refine tstepA _ o _ (fun _ s => blS (BitVec.ofNat 64 (0x1001000 + o + 4)) tgt s)
    hdec rfl ho h4 (by simp) rfl (fun _ _ => rfl) hg hpc
    (fun b => not_stop htl (hg b).2.1 (by rw [hpc b]; exact hnl.1) (by rw [hpc b]; exact hnl.2))
    (fun b => ?_) h
  have e1 : (S b).pc + 4#64 = BitVec.ofNat 64 (0x1001000 + o + 4) := by
    rw [hpc b, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]
  have e2 : (S b).pc + offbl = tgt := by rw [hpc b, hbl]
  rw [exec_bl]
  simp only [e1, e2, blS]

end Q786

end
end

section
section
/-!
# q786: the token's entry and the dispatch invariant `DAt`

From an admissible entry pair (`TokEntry`) at the loop head: the stack facts every call needs,
`CallInv` at the start, and `DAt` (the dispatch invariant: `CallInv`, the `pc`, the callee-saved
registers as at entry except `x27`, which holds the token's address).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

theorem tokEntry_drvMem {s : Bool → State} (h : TokEntry H E C env p s) (b : Bool) :
    DrvMem H E env p (s b) := (h.2.2.2.2.1 b).1.1

theorem tokEntry_drvAt {s : Bool → State} (h : TokEntry H E C env p s) (b : Bool) :
    DrvAt H E env p (s b) := (h.2.2.2.2.1 b).1

theorem memFrame_refl (fp : BitVec 64 → Prop) (s : State) : MemFrame fp s s :=
  fun _ _ => ⟨rfl, rfl, rfl⟩

/-- A frame `R` the dispatch may write besides the scratch stack: off the command line. -/
def ROk (p : DrvArgs) (R : BitVec 64 → Prop) : Prop :=
  ∀ a, R a → ¬ ArgvMem p a ∧ ¬ InImage a

/-- The token's string, at any point of the dispatch. -/
theorem tok_at {s : Bool → State} (h : TokEntry H E C env p s) {R : BitVec 64 → Prop}
    (hR : ROk p R) {U : Bool → State} (hU : CallInv p s U R) (b : Bool) :
    CStrAt (U b).mem (tokAddr p) (tokStr p) := by
  have hd := tokEntry_drvMem h b
  have hi := tokEntry_drvAt h b
  obtain ⟨ht, -, hm⟩ := tok_cstrAt hd hi.2.2.2.2.2.2.2.2.2.2.1 hi.2.2.2.2.2.2.2.2.2.2.2
  refine cstrAt_frame (hU.fr b) ht (fun j hj => ?_)
  have ha : ArgvMem p (tokAddr p + BitVec.ofNat 64 j) := by
    apply hm; unfold InRange
    rw [toNat_add_ofNat _ _ (by have := ht.1; omega)]; omega
  rintro (hs | hr)
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdisj, -⟩ := hd
    exact hdisj _ (Or.inr hs) ha
  · exact (hR _ hr).1 ha

end Q786

namespace Q786

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

end Q786

end
end

section
section
/-!
# q786: the loop head: `ldr x27, [x25, x24, lsl #3]` and the first probe (`strncmp(tok, "new:", 4)`)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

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

theorem readLe_read64 (m : Memory) (a : BitVec 64) : (m.read64 a).toNat = readLe m a 8 := by
  have app : ∀ {n : Nat} (x : BitVec n) (y : BitVec 8),
      (x ++ y).toNat = x.toNat * 256 + y.toNat := by
    intro n x y
    rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]
  unfold Mem.read64
  simp only [readLe, app, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero]
  omega

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

end Q786

end
end

section
section
/-!
# q786: the dispatch's standard probes, `0x1001770` to `0x10018a7`

Thirteen `strncmp` probes in a row (`init:` … `getiv:`), each a `probeD`. Every match goes to
its command's code (a hypothesis here); no match goes on to the `taglen:` probe at `0x10018a8`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

end Q786

end
end

section
section
/-! # q786: an 8-byte store of a public value inside the frame `R` keeps `CallInv` -/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem vmMeta_write8_of {m : Memory} {a : BitVec 64} (v : BitVec 8) (h : m.metaReadable a = true)
    (x : BitVec 64) : (m.write8 a v).vmMeta x = m.vmMeta x := by
  by_cases e : x = a
  · subst e
    unfold Mem.vmMeta Mem.write8
    unfold Mem.metaReadable at h
    simp only [if_true]
    rcases hc : m.cells x with _ | ⟨_ | ⟨p, w⟩, c⟩
    · rfl
    · rfl
    · rw [hc] at h
      simp only [VmMeta.readable, VmMeta.onWrite, Bool.not_eq_true'] at h ⊢
      cases w; simp only at h ⊢; rw [h]
  · exact vmMeta_write8_ne m a x v e

theorem write64_pv {m : Memory} {a : BitVec 64} (v : BitVec 64) (h : RwN m a 8) (x : BitVec 64) :
    (m.write64 a v).perm x = m.perm x ∧ (m.write64 a v).vmMeta x = m.vmMeta x := by
  have k : ∀ i, i < 8 → IsRw m (a + BitVec.ofNat 64 i) := h
  have mr : ∀ (m' : Memory) i, (∀ y, m'.perm y = m.perm y ∧ m'.vmMeta y = m.vmMeta y) → i < 8 →
      m'.metaReadable (a + BitVec.ofNat 64 i) = true := fun m' i hm hi => by
    rw [metaReadable_of_pv (hm _).1 (hm _).2]; exact (k i hi).2
  have step : ∀ (m' : Memory) (i : Nat) (w : BitVec 8), i < 8 →
      (∀ y, m'.perm y = m.perm y ∧ m'.vmMeta y = m.vmMeta y) →
      ∀ y, (m'.write8 (a + BitVec.ofNat 64 i) w).perm y = m.perm y ∧
        (m'.write8 (a + BitVec.ofNat 64 i) w).vmMeta y = m.vmMeta y :=
    fun m' i w hi hm y => ⟨(perm_write8 _ _ _ _).trans (hm y).1,
      (vmMeta_write8_of w (mr m' i hm hi) y).trans (hm y).2⟩
  unfold Mem.write64
  refine step _ 7 _ (by omega) (step _ 6 _ (by omega) (step _ 5 _ (by omega) (step _ 4 _ (by omega)
    (step _ 3 _ (by omega) (step _ 2 _ (by omega) (step _ 1 _ (by omega)
      (step _ 0 _ (by omega) (fun _ => ⟨rfl, rfl⟩)))))))) x

theorem read8_write64_congr {m m' : Memory} (a v x : BitVec 64) (h : m.read8 x = m'.read8 x) :
    (m.write64 a v).read8 x = (m'.write64 a v).read8 x := by
  unfold Mem.write64
  simp only [read8_write8, h]

theorem off_of_ne {x a : BitVec 64} (h : ∀ i, i < 8 → x ≠ a + BitVec.ofNat 64 i) : Off x a 8 := by
  unfold Off
  rcases Nat.lt_or_ge (x - a).toNat 8 with hlt | hge
  · exfalso
    apply h _ hlt
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  · exact hge

/-- An 8-byte store of the same value at the same address in both runs, every byte in `R`,
writable and off the image, keeps `CallInv`. -/
theorem callInv_store {p : DrvArgs} {s₀ S : Bool → State} {R : BitVec 64 → Prop}
    (hinv : CallInv p s₀ S R) (ea v pc' : BitVec 64) (hw : ∀ b, RwN (S b).mem ea 8)
    (hR : ∀ i, i < 8 → R (ea + BitVec.ofNat 64 i))
    (hni : ∀ i, i < 8 → ¬ InImage (ea + BitVec.ofNat 64 i)) :
    CallInv p s₀ (fun b => { S b with mem := (S b).mem.write64 ea v, pc := pc' }) R := by
  have hpv := fun b => write64_pv (m := (S b).mem) v (hw b)
  have img : ∀ x, InImage x → Off x ea 8 := fun x hx =>
    off_of_ne (fun i hi e => hni i hi (e ▸ hx))
  obtain ⟨g, il, sp, en, fr, pv, os, tp, low⟩ := hinv
  refine ⟨fun b => ⟨?_, (g b).2.1, (g b).2.2⟩, fun b => ?_, sp, fun b => ?_, fun b x hx => ?_,
    fun b x => ?_, os, tp, ?_⟩
  · exact code_write64 v (g b).1 (hw b)
  · obtain ⟨h1, h2⟩ := il b
    refine ⟨fun r hr hf i hi => ?_, fun i hi => ?_⟩
    · obtain ⟨a1, a2, a3⟩ := h1 r hr hf i hi
      have hoff : Off (r.start + BitVec.ofNat 64 i) ea 8 := off_of_ne (fun j hj e => by
        have hrw := ((hw b) j hj).1
        rw [← e, a1] at hrw
        have hp : r.perm = Perm.rw := Option.some.inj hrw
        rw [hp] at hf
        revert hf; decide)
      refine ⟨(hpv b _).1.trans a1, ?_, ?_⟩
      · rw [metaReadable_of_pv (hpv b _).1 (hpv b _).2]; exact a2
      · rw [read8_write64_off _ _ _ _ hoff]; exact a3
    · obtain ⟨a1, a2, a3⟩ := h2 i hi
      have hin : InImage (gotAddr + BitVec.ofNat 64 i) := by
        unfold InImage InRange gotAddr
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        simp only [gotLen] at hi
        omega
      refine ⟨(hpv b _).1.trans a1, ?_, ?_⟩
      · rw [metaReadable_of_pv (hpv b _).1 (hpv b _).2]; exact a2
      · rw [read8_write64_off _ _ _ _ (img _ hin)]; exact a3
  · obtain ⟨e1, e2, e3⟩ := en b
    refine ⟨e1, fun a ha => isRw_of_pv (hpv b a).1 (hpv b a).2 (e2 a ha), fun a ha => ?_⟩
    have hin : InImage a := by
      simp only [InVmlock, InRange, vmlockAddr, InImage, BitVec.toNat_ofNat] at ha ⊢
      omega
    rw [read8_write64_off _ _ _ _ (img _ hin)]; exact e3 a ha
  · have hoff : Off x ea 8 := off_of_ne (fun i hi e => hx (Or.inr (e ▸ hR i hi)))
    obtain ⟨f1, f2, f3⟩ := fr b x hx
    exact ⟨(hpv b x).1.trans f1, (hpv b x).2.trans f2,
      (read8_write64_off _ _ _ _ hoff).trans f3⟩
  · exact ⟨(hpv b x).1.trans (pv b x).1, (hpv b x).2.trans (pv b x).2⟩
  · obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, _, l10, l11, l12, l13, l14, l15⟩ := low
    exact ⟨l1, l2, l3, l4, fun a => by rw [(hpv false a).1, (hpv true a).1]; exact l5 a,
      fun a => by rw [(hpv false a).2, (hpv true a).2]; exact l6 a,
      fun a ha => read8_write64_congr _ _ _ (l7 a ha), l8, rfl, l10, l11, l12, l13, l14, l15⟩

end Q786

end
end

section
section
/-!
# q786: generic dispatch steps (`dstep`, `pstep`) and the frame slot `main` writes

`dstep`: one pure instruction writing a low register (`x0`–`x18`) in both runs, in terms of
`DAt`. `pstep`: one pure instruction changing only `pc`. `slot p`: the local at `sp + 0x70`
(`stur x24, [x29, #-0x30]`), the only memory the dispatch writes outside the calls.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}
  {p : DrvArgs} {s : Bool → State} {R : BitVec 64 → Prop}

end Q786

end
end

section
section
/-!
# q786: the dispatch's last probes (`taglen:` with its `stur`, `query:`, `err`, `clear`)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

/-- `x29` at any point of the dispatch. -/
theorem dAt_x29 {s U : Bool → State} {R : BitVec 64 → Prop} {pc : BitVec 64}
    (he : TokEntry H E C env p s) (hU : DAt p s R pc U) (b : Bool) :
    (U b).regs.read 29#5 = p.sp + 0xa0#64 := by
  rw [hU.cs b 29#5 (by decide) (by decide) (by decide)]
  exact (tokEntry_drvAt he b).2.2.2.2.2.2.2.2.1

/-- `x24` at any point of the dispatch. -/
theorem dAt_x24 {s U : Bool → State} {R : BitVec 64 → Prop} {pc : BitVec 64}
    (he : TokEntry H E C env p s) (hU : DAt p s R pc U) (b : Bool) :
    (U b).regs.read 24#5 = BitVec.ofNat 64 p.i := by
  rw [hU.cs b 24#5 (by decide) (by decide) (by decide)]
  exact (tokEntry_drvAt he b).2.2.2.2.2.1

end Q786

end
end

section
section
/-!
# q786: a token that stops at `main`'s epilogue with `p' = p`

`epi_goal`: from the dispatch invariant at `mainEpilogue` with `x0` equal in both runs, the
token's goal `Q810D.TokGoalX` holds with the next parameter `p` (nothing allocated, nothing freed).
`malformed`: the malformed-token exit (`mov w0, #2` at `0x1002948`, then the epilogue).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem lowEq_exit {p : DrvArgs} {u v : State} (h : LowEq (drvSec p false) u v)
    (h0 : u.regs.read 0 = v.regs.read 0) : LowEq (drvSec p true) u v := by
  obtain ⟨l1, rest⟩ := h
  refine ⟨fun i hi => ?_, rest⟩
  by_cases e : i = 0#5
  · subst e; exact h0
  · exact l1 i (fun h' => hi (by simp only [drvSec] at h' ⊢; exact ⟨h'.1, fun ⟨_, e'⟩ => e e'⟩))

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

end Q786

end
end

section
section
/-!
# q786: M17 (`drvOk_of_families`) from the dispatch and one lemma per command

`dispatch` runs a token from the loop head through `main`'s whole dispatch chain (16 `strncmp`
and 2 `strcmp` probes, the `stur` of the token index) to each command's code, and proves the
malformed-token exit outright. `drvOk_of_families'` assembles M17 from `dispatch` and the
command lemmas `cmd_*`, each the token's contract from its command's first instruction.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

/-! ## The commands (blueprint: each is the token's contract from its command's code) -/


end Q786

end
end

section
section
/-!
# q786: the driver's state across a heap or queue call (`drvMem_gen`)

`drvMem_of_frame` generalised: the next parameter may change the live blocks, the credits and
the queue, and the frame is the one a heap or queue call gives (bytes kept in `others` outside
main's frame and scratch, in the image outside the allocator's, queue's and `errno`'s statics,
and in the live blocks the queue does not own).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem live_disj {L : Live}
    (hp : L.Pairwise (fun e f => ∀ a, InRange e.1 e.2 a → ¬ InRange f.1 f.2 a))
    {e f : BitVec 64 × Nat} (he : e ∈ L) (hf : f ∈ L) (hne : e ≠ f) :
    ∀ a, InRange e.1 e.2 a → ¬ InRange f.1 f.2 a := by
  induction L with
  | nil => cases he
  | cons h t ih =>
    rw [List.pairwise_cons] at hp
    rcases List.mem_cons.mp he with rfl | he'
    · rcases List.mem_cons.mp hf with rfl | hf'
      · exact absurd rfl hne
      · exact hp.1 f hf'
    · rcases List.mem_cons.mp hf with rfl | hf'
      · exact fun a ha hb => hp.1 e he' a hb ha
      · exact ih hp.2 he' hf'

/-- A live block outside the queue's: its bytes are not the queue's. -/
theorem notInO {p : DrvArgs} (hB : DrvBlocks p)
    (hp : p.L.Pairwise (fun e f => ∀ a, InRange e.1 e.2 a → ¬ InRange f.1 f.2 a))
    {e : BitVec 64 × Nat} (he : e ∈ p.L) (hno : e ∉ p.O) {a : BitVec 64} (ha : InRange e.1 e.2 a) :
    ¬ InLive p.O a := by
  rintro ⟨f, hf, hfa⟩
  exact live_disj hp he (hB.2.2.1 f hf) (fun h => hno (h ▸ hf)) a ha hfa

/-- An image byte outside the allocator's, the queue's and `errno`'s statics. -/
def KeptImg (a : BitVec 64) : Prop := InImage a ∧ ¬ HeapStatic a ∧ ¬ ErrStatic a ∧ ¬ InErrno a

/-- A static range is kept. -/
theorem kept_range (x : BitVec 64) (n : Nat)
    (h : 0x1000000 ≤ x.toNat ∧ x.toNat + n ≤ 0x1012000 ∧
      (x.toNat + n ≤ 0x1011218 ∨ 0x1011218 + 0x3a0 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x1011000 ∨ 0x1011000 + 4 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x1011004 ∨ 0x1011004 + 4 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x1011020 ∨ 0x1011020 + 0x60 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x10115e0 ∨ 0x10115e0 + 0x840 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x10110f8 ∨ 0x10110f8 + 8 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x10110ba ∨ 0x10110ba + 1 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x10110ac ∨ 0x10110ac + 4 ≤ x.toNat)) :
    ∀ j, j < n → KeptImg (x + BitVec.ofNat 64 j) := by
  intro j hj
  have e := toNat_add_ofNat x j (by omega)
  unfold KeptImg InImage HeapStatic ErrStatic InErrno InRange mallocCtxAddr mallocLockAddr
    mallocReplacedAddr bsslThreadLocalAddr muslTsdAddr tdTsdAddr tdTsdUsedAddr errnoAddr
  simp only [e, BitVec.toNat_ofNat]
  omega

/-- Every byte of a kept static range. -/
theorem kept_in (x : BitVec 64) (n : Nat)
    (h : 0x1000000 ≤ x.toNat ∧ x.toNat + n ≤ 0x1012000 ∧
      (x.toNat + n ≤ 0x1011218 ∨ 0x1011218 + 0x3a0 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x1011000 ∨ 0x1011000 + 4 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x1011004 ∨ 0x1011004 + 4 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x1011020 ∨ 0x1011020 + 0x60 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x10115e0 ∨ 0x10115e0 + 0x840 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x10110f8 ∨ 0x10110f8 + 8 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x10110ba ∨ 0x10110ba + 1 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x10110ac ∨ 0x10110ac + 4 ≤ x.toNat)) :
    ∀ a, InRange x n a → KeptImg a := by
  intro a ha
  unfold InRange at ha
  unfold KeptImg InImage HeapStatic ErrStatic InErrno InRange mallocCtxAddr mallocLockAddr
    mallocReplacedAddr bsslThreadLocalAddr muslTsdAddr tdTsdAddr tdTsdUsedAddr errnoAddr
  simp only [BitVec.toNat_ofNat]
  omega

theorem kept_le {m m' : Memory} (x : BitVec 64) (n : Nat)
    (hk : ∀ a, KeptImg a → m'.read8 a = m.read8 a) (hr : ∀ j, j < n → KeptImg (x + BitVec.ofNat 64 j)) :
    readLe m' x n = readLe m x n :=
  readLe_congr fun j hj => hk _ (hr j hj)

end Q786

end
end

section
section
/-! # q786: exec lemmas for the next-token tail (`ldp`, `mov w0, wzr`, `cmp`, `b.ne`, `b`) -/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

theorem awc_sub (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).1 = x - y := by
  unfold AddWithCarry64
  apply BitVec.eq_of_toNat_eq
  simp only [if_true, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_sub, BitVec.toNat_not, BitVec.toNat_ofNat]
  have := x.isLt; have := y.isLt
  omega

/-- The flags of `cmp x, y`. -/
def cmp64 (x y : BitVec 64) : PState := (AddWithCarry64 x (~~~y) true).2

theorem cmp64_z (x y : BitVec 64) : (cmp64 x y).z = decide (x = y) := by
  have : (cmp64 x y).z = ((AddWithCarry64 x (~~~y) true).1 == 0#64) := rfl
  rw [this, awc_sub]
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq]
  exact BitVec.sub_eq_iff_eq_add.trans (by rw [BitVec.zero_add])

theorem cond_ne (x y : BitVec 64) : ConditionHolds .NE (cmp64 x y) = decide (x ≠ y) := by
  show (!(cmp64 x y).z) = _
  rw [cmp64_z, ← decide_not]

theorem exec_cmpx (s : State) (n m : BitVec 5) (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr m) .LSL 0) s
      = { s with pstate := cmp64 (s.regs.read n) (s.regs.read m), pc := s.pc + 4#64 } := by
  simp [execInstPure, execAddSubShift, evalAddSub, shiftVal, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hn, hm, shift64, cmp64,
    CpuState.setPState]

theorem exec_movwzr (s : State) (d : BitVec 5) (hd : (d == 31#5) = false) :
    execInstPure (.logicalShift .W32 .ORR (.gpr d) .xzr .xzr .LSL 0) s
      = { s with regs := s.regs.write d 0#64, pc := s.pc + 4#64 } := by
  simp [execInstPure, execLogicalShift, evalLogical, shiftVal, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd]
  rfl

theorem exec_bne (s : State) (off : BitVec 64) :
    execInstPure (.bCond .NE off) s
      = { s with pc := if ConditionHolds .NE s.pstate then s.pc + off else s.pc + 4#64 } := by
  simp only [execInstPure]
  split <;> rfl

theorem exec_b (s : State) (off : BitVec 64) : execInstPure (.b off) s = { s with pc := s.pc + off } :=
  rfl

/-- The state after `ldp`. -/
def ldpS (d1 d2 : BitVec 5) (v1 v2 pc : BitVec 64) (s : State) : State := { s with regs := (s.regs.write d1 v1).write d2 v2, pc := pc }

theorem clean_read2 (a b : BitVec 64) (n m : Nat) : Clean [.memRead a n, .memRead b m] := by
  intro e h; simp at h; rcases h with rfl | rfl <;> rfl

/-- `ldp x_d1, x_d2` of two doublewords without write-back, the same address in both runs. -/
theorem tstepLdp {k : State → State} {St : Bool → State → Prop} {S : Bool → State}
    {Q : (Bool → State) → Prop} (pcv : BitVec 64) (o : Nat) (d1 d2 : BitVec 5)
    (addr : AddrMode) (ea : BitVec 64) (v1 v2 : Bool → BitVec 64)
    (hdec : decode (word o) = some (.ldp .W64 false (.gpr d1) (.gpr d2) addr))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (h1 : (d1 == 31#5) = false) (h2 : (d2 == 31#5) = false)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hns : ∀ b, ¬ St b (S b))
    (hal : ∀ b, checkAddrSPAligned (S b) addr = true)
    (hea : ∀ b, evalAddrMode (S b) addr = (ea, none))
    (hr1 : ∀ b, RwN (S b).mem ea 8) (hr2 : ∀ b, RwN (S b).mem (ea + 8#64) 8)
    (hv1 : ∀ b, (S b).mem.read64 ea = v1 b) (hv2 : ∀ b, (S b).mem.read64 (ea + 8#64) = v2 b)
    (h : TReach k St (fun b => ldpS d1 d2 (v1 b) (v2 b) (pcv + 4#64) (S b)) Q) :
    TReach k St S Q := by
  refine tstep pcv o _ [.memRead ea 8, .memRead (ea + 8#64) 8]
    (fun b s => ldpS d1 d2 (v1 b) (v2 b) (pcv + 4#64) s)
    hdec ha ho h4 (by simp) hg hpc hns (fun b => ?_) (fun b => ?_) (clean_read2 _ _ _ _) h
  · simp only [execInstPure, execLdp, hal b, hea b, MemWidth.bytes, canRead_rw (hr1 b),
      canRead_rw (hr2 b), Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self,
      Mem.readSized, hv1 b, hv2 b, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, h1,
      h2, hpc b, ldpS]
  · simp only [instEffects, (hg b).2.2, isDitCovered, Bool.and_true, if_true, instEffectsBase,
      hal b, hea b, pairMemWidth, MemWidth.bytes, canRead_rw (hr1 b), canRead_rw (hr2 b),
      Bool.not_true, Bool.false_eq_true, if_false, Bool.and_self]

end Q786

end
end

section
section
/-!
# q786: the next-token tail at `0x1001c24`

`ldp x24, x8, [x29, #-0x30]; mov w0, wzr; add x24, x24, #1; cmp x24, x8; b.ne loop; b epilogue`.
`next_tail`: from a state at `0x1001c24` meeting `TokPost` without its loop-head clause
(`TokPostM`), with the interpreter's step, the token stops at the loop head (index `i + 1`) or,
after the last token, at `main`'s epilogue, and `Q810D.TokGoalX` holds.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

namespace Q786

/-- `TokPost` without its loop-head clause (for a running state). -/
def TokPostM (H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (E : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (env : HeapEnv) (p p' : DrvArgs) (s₀ s : State) : Prop :=
  DrvFrame env p s₀ s ∧
    p'.argv = p.argv ∧ p'.argp = p.argp ∧ p'.args = p.args ∧ p'.sp = p.sp ∧
    p'.stackLo = p.stackLo ∧ p'.R = p.R ∧ s.dit = s₀.dit ∧
    (p'.cap = p.cap ∨ (tableGrowReqs p ≠ [] ∧ p'.cap = if p.cap = 0 then 4 else 2 * p.cap)) ∧
    p.b + drvUsedPhys p ≤ p'.b + drvUsedPhys p' ∧
    p.n + drvUsedCount p ≤ p'.n + drvUsedCount p' ∧ p.t + drvUsedBytes p ≤ p'.t + drvUsedBytes p' ∧
    DrvMem H E env p' s

/-- A register, flags and `pc` change keeps `TokPostM`. -/
theorem tokPostM_regs {prog : Program}
    {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
    (hH : HeapOk_v2 prog H) (hE : ErrOk prog H E) {env : HeapEnv} {p p' : DrvArgs} {s₀ w : State}
    (h : TokPostM H E env p p' s₀ w) (R : RegFile) (ps : PState) (pc : BitVec 64) :
    TokPostM H E env p p' s₀ { w with regs := R, pstate := ps, pc := pc } := by
  obtain ⟨⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩, e1, e2, e3, e4, e5, e6, e7, e8, c1, c2, c3, hd⟩ := h
  exact ⟨⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩, e1, e2, e3, e4, e5, e6, e7, e8, c1, c2, c3,
    drvMem_of_frame hH hE hd hd.1 rfl (fun _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) rfl rfl⟩

/-- A slot representation depends only on memory. -/
theorem slotRep_mem {prog : Program} {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
    {C : HeapEnv → BitVec 64 → Ctx → State → Prop} (hC : CtxOk prog H E C) {env : HeapEnv}
    {s s' : State} (hm : s'.mem = s.mem) (x : Option SlotPub) (c : Option Ctx)
    (h : SlotRep C env s x c) : SlotRep C env s' x c := by
  cases x <;> cases c <;> simp only [SlotRep] at h ⊢
  exact ⟨hC.frame env _ _ s s' h.1 (fun a _ => by rw [hm]; exact ⟨rfl, rfl, rfl⟩), h.2⟩

theorem drvRep_mem {prog : Program} {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
    {C : HeapEnv → BitVec 64 → Ctx → State → Prop} (hC : CtxOk prog H E C) {env : HeapEnv}
    {p : DrvArgs} {s s' : State} (hm : s'.mem = s.mem) {st : St} (h : DrvRep C env p s st) :
    DrvRep C env p s' st :=
  ⟨h.1, h.2.1, fun x hx => slotRep_mem hC hm x.1 x.2 (h.2.2 x hx)⟩

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

/-- The final state of the tail. -/
def tailS (R : RegFile) (ps : PState) (pc : BitVec 64) (w : State) : State := { w with regs := R, pstate := ps, pc := pc }

end Q786

end
end

section
section
/-!
# q788: exec lemmas for `write_u64`, `aead_of` and the `query:` command
-/

open Arm64 ChachaPolyCt Q786 ChachaPolyCt.DrvTok

namespace Q788

theorem exec_cbz64 (s : State) (off : BitVec 64) (d : BitVec 5) (hd : (d == 31#5) = false) :
    execInstPure (.cbz .W64 false (.gpr d) off) s
      = { s with pc := if s.regs.read d = 0#64 then s.pc + off else s.pc + 4#64 } := by
  show (if _ then s.setPC (s.pc + off) else s.advancePC) = _
  by_cases hz : s.regs.read d = 0#64
  · simp only [if_pos hz]
    rw [if_pos (by simp [CpuState.readReg, CpuState.readReg64, hd, hz])]; rfl
  · simp only [if_neg hz]
    rw [if_neg (by simp [CpuState.readReg, CpuState.readReg64, hd, hz])]; rfl

theorem exec_cmpi0 (s : State) (n : BitVec 5) (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .SUBS .xzr (.gpr n) 0#12 false) s
      = { s with pstate := cmp64 (s.regs.read n) 0#64, pc := s.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hn, cmp64, CpuState.setPState]

theorem exec_addr (s : State) (d n m : BitVec 5) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr m) .LSL 0) s
      = { s with regs := s.regs.write d (s.regs.read n + s.regs.read m), pc := s.pc + 4#64 } := by
  simp [execInstPure, execAddSubShift, evalAddSub, shiftVal, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, hm, shift64]
  rw [addWC_add]

theorem exec_subr (s : State) (d n m : BitVec 5) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .SUB (.gpr d) (.gpr n) (.gpr m) .LSL 0) s
      = { s with regs := s.regs.write d (s.regs.read n - s.regs.read m), pc := s.pc + 4#64 } := by
  simp [execInstPure, execAddSubShift, evalAddSub, shiftVal, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, hm, shift64]
  rw [awc_sub]

theorem exec_bcond (s : State) (c : CondCode) (off : BitVec 64) :
    execInstPure (.bCond c off) s
      = { s with pc := if ConditionHolds c s.pstate then s.pc + off else s.pc + 4#64 } := by
  simp only [execInstPure]
  split <;> rfl

theorem exec_movxzr (s : State) (d : BitVec 5) (hd : (d == 31#5) = false) :
    execInstPure (.logicalShift .W64 .ORR (.gpr d) .xzr .xzr .LSL 0) s
      = { s with regs := s.regs.write d 0#64, pc := s.pc + 4#64 } := by
  simp [execInstPure, execLogicalShift, evalLogical, shiftVal, CpuState.readReg,
    CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, shift64]

theorem clean_write2 (a b : BitVec 64) (n m : Nat) : Clean [.memWrite a n, .memWrite b m] := by
  intro e h; simp at h; rcases h with rfl | rfl <;> rfl

end Q788

end
end

section
section
/-!
# q788: `CallInv` for states off `main`'s stack pointer (the shadow `WInv`)

Inside a function `main` calls, the stack pointer is below `p.sp`, so `CallInv` (which fixes
`sp = p.sp`) does not hold. `WInv p s₀ R Y` asks `CallInv` of the shadow states `Y b` with `sp`
reset to `p.sp` and `pc` to `0`: all of `CallInv` except the stack pointer and `pc`, which are
tracked by hand.
-/

open Arm64 ChachaPolyCt Q786 ChachaPolyCt.DrvTok

namespace Q788

/-- Change registers, stack pointer, `pc` and flags: keeps `CallInv` with `sp := p.sp` when the
registers outside `x0`–`x18` agree. -/
theorem callInv_set {p : DrvArgs} {s₀ S : Bool → State} {R : BitVec 64 → Prop}
    (h : CallInv p s₀ S R) (Rf : Bool → RegFile) (pc' : BitVec 64) (ps : Bool → PState)
    (hpub : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (Rf false).read i = (Rf true).read i) :
    CallInv p s₀ (fun b => { S b with regs := Rf b, sp := p.sp, pc := pc', pstate := ps b }) R := by
  obtain ⟨g, il, _, en, fr, pv, os, tp, low⟩ := h
  obtain ⟨_, l2, l3, _, l5, l6, l7, _, _, l10, l11, l12, l13, l14, l15⟩ := low
  exact ⟨fun b => g b, il, fun _ => rfl, en, fr, pv, os, tp,
    ⟨fun i hi => hpub i (by simpa [drvSec] using hi), l2, l3, fun hf => absurd trivial hf, l5, l6,
      l7, rfl, rfl, l10, l11, l12, l13, l14, l15⟩⟩

/-- The shadow invariant. -/
def WInv (p : DrvArgs) (s₀ : Bool → State) (R : BitVec 64 → Prop) (Y : Bool → State) : Prop :=
  CallInv p s₀ (fun b => { Y b with sp := p.sp, pc := 0#64 }) R

theorem wInv_of {p : DrvArgs} {s₀ S : Bool → State} {R : BitVec 64 → Prop}
    (h : CallInv p s₀ S R) : WInv p s₀ R S :=
  callInv_set h (fun b => (S b).regs) 0#64 (fun b => (S b).pstate)
    (fun i hi => h.low.1 i (by simpa [drvSec] using hi))

theorem wInv_set {p : DrvArgs} {s₀ Y : Bool → State} {R : BitVec 64 → Prop}
    (h : WInv p s₀ R Y) (Rf : Bool → RegFile) (spf pcf : Bool → BitVec 64) (ps : Bool → PState)
    (hpub : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (Rf false).read i = (Rf true).read i) :
    WInv p s₀ R (fun b => { Y b with regs := Rf b, sp := spf b, pc := pcf b, pstate := ps b }) :=
  callInv_set h Rf 0#64 ps hpub

/-- Back to `CallInv` once the stack pointer is `p.sp` again. -/
theorem callInv_of_wInv {p : DrvArgs} {s₀ Y : Bool → State} {R : BitVec 64 → Prop}
    (h : WInv p s₀ R Y) (pc' : BitVec 64) :
    CallInv p s₀ (fun b => { Y b with sp := p.sp, pc := pc' }) R :=
  callInv_set h (fun b => (Y b).regs) pc' (fun b => (Y b).pstate)
    (fun i hi => h.low.1 i (by simpa [drvSec] using hi))

theorem wInv_good {p : DrvArgs} {s₀ Y : Bool → State} {R : BitVec 64 → Prop}
    (h : WInv p s₀ R Y) : Good Y := fun b => h.good b

theorem wInv_low {p : DrvArgs} {s₀ Y : Bool → State} {R : BitVec 64 → Prop}
    (h : WInv p s₀ R Y) (i : BitVec 5) (hi : 18 < i.toNat) :
    (Y false).regs.read i = (Y true).regs.read i :=
  h.low.1 i (by simp [drvSec]; omega)

end Q788

end
end

section
section
/-!
# q788: `write_u64` (`0x1003718`) called from `main` inside a token

```
1003718 sub sp, sp, #0x30          1003748 cmp x0, #0
100371c stp x20, x19, [sp, #32]    100374c add x19, x19, x0
1003720 add x19, sp, #0x8          1003750 sub x20, x20, x0
1003724 mov w20, #0x8              1003754 b.gt 0x1003734
1003728 stp x29, x30, [sp, #16]    1003758 mov w0, wzr
100372c add x29, sp, #0x10         100375c ldp x20, x19, [sp, #32]
1003730 str x0, [sp, #8]           1003760 ldp x29, x30, [sp, #16]
1003734 mov w0, #0x1               1003764 add sp, sp, #0x30
1003738 cbz x20, 0x100375c         1003768 ret
100373c mov x1, x19
1003740 mov x2, x20
1003744 bl write
```
`write(1, buf, 8)` returns 8 (`IoOk.write`), so the loop runs once and `write_u64` returns 1.
-/

open Arm64 ChachaPolyCt Q786 ChachaPolyCt.DrvTok

namespace Q788

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- One effect-free instruction on states under `WInv`. -/
theorem wstepA {p : DrvArgs} {s₀ : Bool → State} {R : BitVec 64 → Prop} {Y : Bool → State}
    (htl : TokLike St) (o : Nat) (i : Instr) (f : Bool → State → State)
    (hdec : decode (word o) = some i) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hi : i ≠ .system false 0#16) (hcov : isDitCovered i = true)
    (hbase : ∀ s s' : State, instEffectsBase s s' i = [])
    (hnl : BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue)
    (hW : WInv p s₀ R Y) (hpc : ∀ b, (Y b).pc = BitVec.ofNat 64 (0x1001000 + o))
    (hx : ∀ b, execInstPure i (Y b) = f b (Y b))
    (h : TReach k St (fun b => f b (Y b)) Q) : TReach k St Y Q :=
  tstepA _ o i f hdec rfl ho h4 hi hcov hbase (wInv_good hW) hpc
    (fun b => not_stop htl (wInv_good hW b).2.1 (by rw [hpc b]; exact hnl.1)
      (by rw [hpc b]; exact hnl.2)) hx h

theorem spAligned_of {x : BitVec 64} (h : x.toNat % 16 = 0) :
    ((x &&& 0b1111#64) == 0#64) = true := by
  rw [beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  have : (0b1111#64 : BitVec 64).toNat = 2 ^ 4 - 1 := rfl
  rw [this, Nat.and_two_pow_sub_one_eq_mod]
  simpa using h


end Q788

end
end

section
section
/-!
# q788: the `write(1, buf, 8)` call inside `write_u64`, and `write_u64` from `main`
-/

open Arm64 ChachaPolyCt Q786 ChachaPolyCt.DrvTok

namespace Q788

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

end Q788

end
end

section
section
/-!
# q788: leaf calls from `main` (`CtxOk.aeadFn`, `CtxOk.query`), and `write_u64` with its frame
-/

open Arm64 ChachaPolyCt Q786 ChachaPolyCt.DrvTok

namespace Q788

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- Change registers, `pc` and flags (the stack pointer stays). -/
theorem callInv_gen {p : DrvArgs} {s₀ S : Bool → State} {R : BitVec 64 → Prop}
    (h : CallInv p s₀ S R) (Rf : Bool → RegFile) (pc' : BitVec 64) (ps : Bool → PState)
    (hpub : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (Rf false).read i = (Rf true).read i) :
    CallInv p s₀ (fun b => { S b with regs := Rf b, pc := pc', pstate := ps b }) R := by
  obtain ⟨g, il, sp, en, fr, pv, os, tp, low⟩ := h
  obtain ⟨_, l2, l3, _, l5, l6, l7, l8, _, l10, l11, l12, l13, l14, l15⟩ := low
  exact ⟨fun b => g b, il, sp, en, fr, pv, os, tp,
    ⟨fun i hi => hpub i (by simpa [drvSec] using hi), l2, l3, fun hf => absurd trivial hf, l5, l6,
      l7, l8, rfl, l10, l11, l12, l13, l14, l15⟩⟩

end Q788

end
end

section
section
/-!
# q788: the driver's state across a change of the output trace, its interpreter representation
across a frame, and the token's bytes
-/

open Arm64 ChachaPolyCt Q786 ChachaPolyCt.DrvTok

namespace Q788

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

theorem mem_ctxs {x : SlotPub} (hx : some x ∈ p.slots) : x ∈ p.ctxs := by
  unfold DrvArgs.ctxs
  exact List.mem_filterMap.2 ⟨some x, hx, rfl⟩

/-- A byte of a C string. -/
theorem cstr_byte {m : Memory} {a : BitVec 64} {bs : Bytes} (h : CStrAt m a bs) (j : Nat)
    (hj : j ≤ bs.length) : (bs ++ [0#8])[j]? = some (m.read8 (a + BitVec.ofNat 64 j)) := by
  rw [← h.2.2.1]
  unfold readBytes
  rw [List.getElem?_map, List.getElem?_range (by omega)]
  rfl

end Q788

end
end

section
section
/-!
# q788: `aead_of` (`0x1003808`), the `query:` command's AEAD from its letter

```
1003808 and w8, w0, #0xff        100381c b 0x1003a7c   (EVP_aead_chacha20_poly1305)
100380c cmp w8, #0x78            1003820 b 0x1003a88   (EVP_aead_xchacha20_poly1305)
1003810 b.eq 0x1003820           1003824 mov x0, xzr
1003814 cmp w8, #0x63            1003828 ret
1003818 b.ne 0x1003824
```
-/

open Arm64 ChachaPolyCt Q786 ChachaPolyCt.DrvTok

namespace Q788

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}
  {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop}

/-- One effect-free instruction under `CallInv` (registers, `pc`, flags). -/
theorem cstep {p : DrvArgs} {s₀ T : Bool → State} {R : BitVec 64 → Prop}
    (htl : TokLike St) (o : Nat) (i : Instr) (Rf : Bool → RegFile) (pc' : BitVec 64) (ps : Bool → PState)
    (hdec : decode (word o) = some i) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hi : i ≠ .system false 0#16) (hcov : isDitCovered i = true)
    (hbase : ∀ s s' : State, instEffectsBase s s' i = [])
    (hnl : BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue)
    (hinv : CallInv p s₀ T R) (hpc : ∀ b, (T b).pc = BitVec.ofNat 64 (0x1001000 + o))
    (hx : ∀ b, execInstPure i (T b) = { T b with regs := Rf b, pc := pc', pstate := ps b })
    (hpub : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (Rf false).read i = (Rf true).read i)
    (h : CallInv p s₀ (fun b => { T b with regs := Rf b, pc := pc', pstate := ps b }) R →
      TReach k St (fun b => { T b with regs := Rf b, pc := pc', pstate := ps b }) Q) :
    TReach k St T Q :=
  tstepA _ o i (fun b _ => { T b with regs := Rf b, pc := pc', pstate := ps b }) hdec rfl ho h4 hi
    hcov hbase hinv.good hpc
    (fun b => not_stop htl (hinv.good b).2.1 (by rw [hpc b]; exact hnl.1) (by rw [hpc b]; exact hnl.2))
    hx (h (callInv_gen hinv Rf pc' ps hpub))

theorem pub_write {R : Bool → RegFile} (hR : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R false).read i = (R true).read i)
    (d : BitVec 5) (v : BitVec 64) (hd : d.toNat ≤ 18) :
    ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → ((R false).write d v).read i = ((R true).write d v).read i := by
  intro i hi
  have : i ≠ d := fun e => hi (e ▸ hd)
  simp only [rd_write, this, if_false]
  exact hR i hi

end Q788

end
end

section
section
/-!
# q788: one round of the `query:` command: `bl EVP_AEAD_<getter>`, `bl write_u64`

From `0x1002390` on, the command calls each of the four getters on the AEAD (kept in `x24`) and
writes the result with `write_u64`; `QI` is what holds between the rounds.
-/

open Arm64 ChachaPolyCt Q786 ChachaPolyCt.DrvTok

namespace Q788

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}
  {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

end Q788

end
end

section
section
/-!
# q788: the `query:` command (`0x1002374`)

```
1002374 ldrb w0, [x27, #6]        1002390 bl EVP_AEAD_key_length      ...
1002378 cbz w0, malformed         1002394 bl write_u64                10023c0 bl EVP_AEAD_max_tag_len
100237c bl aead_of                1002398 cbz w0, exit(2)             10023c4 bl write_u64
1002380 cbz x0, malformed         100239c mov x0, x24                 10023c8 cbnz w0, next token
1002384 ldrb w8, [x27, #7]        10023a0 bl EVP_AEAD_nonce_length    10023cc b exit(2)
1002388 cbnz w8, malformed        ...
100238c mov x24, x0
```
-/

open Arm64 ChachaPolyCt Q786 ChachaPolyCt.DrvTok

namespace Q788

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}
  {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

end Q788

end
end

section
section
/-!
# q788: the dispatch's last probes with the loop index in its slot

q786's `DAt p s (slot p)` lets the slot at `p.sp + 0x70` hold anything. The `taglen:` probe's
`stur x24, [x29, #-0x30]` (`0x10018bc`) stores the index there, and the later probes keep it:
each inner call is run with the call states themselves as the frame's origin (`callInv_self`),
so its continuation sees that only the scratch stack changed (`callInv_comb`).
-/

open Arm64 ChachaPolyCt Q786 ChachaPolyCt.DrvTok

namespace Q788

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

end Q788

end
end

section
section
/-!
# q788: M17 (`drvOk_of_families`) with the slot carried to the last four commands

`dispatch'` is q786's `dispatch` with the last four probes replaced by the slot-keeping ones of
`ProbesS`, so `taglen:`, `query:`, `err` and `clear` are entered with `Q810D.CmdSX` (the loop index in
its slot). The other nine commands write the slot themselves and keep q786's `Q810D.CmdX`.
-/

open Arm64 ChachaPolyCt Q786 ChachaPolyCt.DrvTok

namespace Q788

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

/-! ## The command stubs (q786's, with `Q810D.CmdSX` for `taglen:`, `err` and `clear`) -/


end Q788

end
end

section
section
/-!
# q796: an error-queue call from `main` (`ERR_clear_error`, `ERR_get_error`)

`errArgs p`: the queue call's public parameter at the token's parameter `p` (the token's secrets,
its blocks, credits and queue). `errNext p N Q'`: the token's parameter after the call, with the
first-use blocks `N` (now nonempty by `FreshBlock`'s `0 < n`) added to the live blocks and the
queue's, the credits of a first use spent, and the queue `Q'`.

- `errPre_of`: the queue call's precondition from the driver's state and the token's credits;
- `drvBlocks_errNext`: `DrvBlocks` after the call (the first-use blocks are fresh and nonempty);
- `errPost_facts`: what the token's postcondition needs after the call (frame, credits, `DrvMem`
  at the next parameter, the interpreter view, `main`'s frame kept).
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

theorem heapStatic_image {a : BitVec 64} (h : HeapStatic a) : InImage a := by
  simp only [HeapStatic, InRange, InImage, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr,
    BitVec.toNat_ofNat] at *; omega

theorem errno_image {a : BitVec 64} (h : InErrno a) : InImage a := by
  simp only [InErrno, InRange, InImage, errnoAddr, BitVec.toNat_ofNat] at *; omega

/-- The first-use indicator of a queue call that allocated `N`. -/
def firstOf (N : Live) : Nat := if N = [] then 0 else 1

/-- The token's parameter after a queue call. -/
def errNext (p : DrvArgs) (N : Live) (Q' : List (BitVec 32)) : DrvArgs :=
  { p with
    L := p.L ++ N
    b := p.b - firstOf N * errFirstPhys
    n := p.n - firstOf N * errFirstCount
    t := p.t - firstOf N * errFirstBytes
    O := p.O ++ N
    Q := Q' }

/-- A context object lies in a live block outside the queue's. -/
theorem ctxObj_live {prog : Program} (hH : HeapOk_v2 prog H) {s : State} (hd : DrvMem H E env p s)
    {x : SlotPub} (hx : x ∈ p.ctxs) {a : BitVec 64} (ha : CtxObj x.q a) :
    InLive p.L a ∧ ¬ InLive p.O a := by
  obtain ⟨-, -, dH, -, dB, -⟩ := hd
  obtain ⟨hL, hnO⟩ := dB.2.2.2.2.1 x hx
  have hl := hH.live env p.L p.R p.b p.n p.t s dH
  have hlive := hl.2 _ hL
  have hin : InRange (ctxBlock x).1 (ctxBlock x).2 a := by
    obtain ⟨hq, a1, a2⟩ := ha
    have hb := hlive.1
    unfold ctxBlock at hb ⊢
    unfold InRange
    simp only at hb ⊢
    have hq8 : 8 ≤ x.q.toNat := by
      rcases Nat.lt_or_ge x.q.toNat 8 with hlt | hge
      · exfalso
        rw [BitVec.toNat_sub] at hb
        simp only [BitVec.toNat_ofNat] at hb
        have := x.q.isLt
        rw [Nat.mod_eq_of_lt (by omega)] at hb
        simp only [ctxSize] at hb
        omega
      · exact hge
    have he : (x.q - 8#64).toNat = x.q.toNat - 8 := by
      rw [BitVec.toNat_sub]
      simp only [BitVec.toNat_ofNat]
      have := x.q.isLt
      omega
    rw [he]
    constructor <;> omega
  exact ⟨⟨_, hL, hin⟩, notInO dB hl.1 hL hnO hin⟩

theorem inRange_self {x : BitVec 64} {n : Nat} (h : 0 < n) : InRange x n x := by
  unfold InRange; omega

/-- `main`'s frame is apart from the scratch stack. -/
theorem mainFrame_not_scratch {a : BitVec 64} (h : MainFrame p a) : ¬ DrvScratch p a := by
  unfold MainFrame InRange at h
  unfold DrvScratch stackBelow
  omega

end Q796

end
end

section
section
/-!
# q796: the `clear` command (`0x1001904`)

```
1001904 bl ERR_clear_error
1001908 b  0x1001c24            (the next-token tail)
```
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

end Q796

end
end

section
section
/-!
# q796: q786's `next_tail` asking only for the callee-saved registers the loop head reads

`next_tail'` is `Q786.next_tail` (copied) with `x19`, `x23` and `x28` free: the `err` command saves
`argv` in `x19` and never restores it; the loop head (`DrvAt`) reads `x20`–`x22`, `x25`, `x26`, `x29`.
-/

open Arm64 ChachaPolyCt Q786 ChachaPolyCt.DrvTok

namespace Q796

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

/-- The next-token tail. -/
theorem next_tail' {k : State → State} (hH : HeapOk_v2 (kernelProgram k) H)
    (hE : ErrOk (kernelProgram k) H E) (hC : CtxOk (kernelProgram k) H E C)
    {s : Bool → State} (he : TokEntry H E C env p s) (p' : DrvArgs) (hi' : p'.i = p.i + 1)
    {W : Bool → State} (hg : Good W) (hil : ∀ b, ImageLoaded (W b))
    (hpc : ∀ b, (W b).pc = 0x1001c24#64)
    (hlow : LowEq (drvSec p' false) (W false) (W true))
    (hcs : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 24#5 → i ≠ 27#5 →
      i ≠ 19#5 → i ≠ 23#5 → i ≠ 28#5 → (W b).regs.read i = (s b).regs.read i)
    (hslot : ∀ b, (W b).mem.read64 (p.sp + 0x70#64) = BitVec.ofNat 64 p.i)
    (hargc : ∀ b, readLe (W b).mem (p.sp + 0x78#64) 8 = p.args.length + 1)
    (hpm : ∀ b, TokPostM H E env p p' (s b) (W b))
    (hrep : ∀ b st, DrvRep C env p (s b) st → ∃ st' v,
      tokStep (s b).os.fs.stdin st p.tok = some (st', v) ∧ DrvRep C env p' (W b) st') :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have hda := tokEntry_drvAt he
  have hi1 := (hda false).2.2.2.2.2.2.2.2.2.2.1
  have hi2 := (hda false).2.2.2.2.2.2.2.2.2.2.2
  have hdW : ∀ b, DrvMem H E env p' (W b) := fun b => (hpm b).2.2.2.2.2.2.2.2.2.2.2.2
  have hsp' : p'.sp = p.sp := (hpm false).2.2.2.2.1
  have hWsp : ∀ b, (W b).sp = p.sp := fun b => ((hdW b).2.1).trans hsp'
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hab, -⟩ := hdW false
  have hargs' : p'.args = p.args := (hpm false).2.2.2.1
  have hlen : p.args.length + 1 < 2 ^ 64 := by
    rw [hargs'] at hab; omega
  have hrw : ∀ b j, j < 16 → IsRw (W b).mem (p.sp + 0x70#64 + BitVec.ofNat 64 j) := by
    intro b j hj
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreg, -, -, -, -, -, h48⟩ := hdW b
    refine (hreg _ (Or.inl ?_)).2
    simp only [mainFrameSize, hsp'] at h48
    have e : (p.sp + 0x70#64 + BitVec.ofNat 64 j).toNat = p.sp.toNat + 0x70 + j := by
      rw [BitVec.toNat_add, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    unfold MainFrame InRange
    rw [hsp', e]
    simp only [mainFrameSize]
    omega
  let i1 := BitVec.ofNat 64 p.i
  let ac := BitVec.ofNat 64 (p.args.length + 1)
  have run : ∀ b, (W b).status = .Running := fun b => (hg b).2.1
  have nst : ∀ (U : Bool → State) (c : BitVec 64), (∀ b, (U b).status = .Running) →
      (∀ b, (U b).pc = c) → c ≠ loopHead → c ≠ mainEpilogue → ∀ b, ¬ TokStop (s b) (U b) :=
    fun U c hr hp h1 h2 b => not_stop (tokLike_tokStop s) (hr b) (by rw [hp b]; exact h1)
      (by rw [hp b]; exact h2)
  -- ldp x24, x8, [x29, #-0x30]
  refine tstepLdp 0x1001c24#64 0xc24 24#5 8#5 (.Offset (.gpr 29#5) 0xffffffffffffffd0#64)
    (p.sp + 0x70#64) (fun _ => i1) (fun _ => ac) rfl rfl (by decide) (by decide) rfl rfl hg hpc
    (nst W _ run hpc (by decide) (by decide)) (fun _ => rfl) (fun b => ?_) (fun b j hj => ?_)
    (fun b j hj => ?_) hslot (fun b => ?_) ?_
  · simp only [evalAddrMode, CpuState.readReg64,
      show ((29#5 : BitVec 5) == 31#5) = false from rfl, Bool.false_eq_true, if_false]
    have h29 : (s b).regs.read 29#5 = p.sp + 0xa0#64 := (hda b).2.2.2.2.2.2.2.2.1
    rw [hcs b 29#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h29, BitVec.add_assoc]; rfl
  · exact hrw b j (by omega)
  · have := hrw b (8 + j) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  · apply BitVec.eq_of_toNat_eq
    rw [readLe_read64, show p.sp + 0x70#64 + 8#64 = p.sp + 0x78#64 by rw [BitVec.add_assoc]; rfl,
      hargc b]
    simp only [ac, BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt hlen).symm
  -- mov w0, wzr; add x24, x24, #1; cmp x24, x8
  let R1 : Bool → RegFile := fun b => ((W b).regs.write 24#5 i1).write 8#5 ac
  let R2 : Bool → RegFile := fun b => (R1 b).write 0#5 0#64
  let R3 : Bool → RegFile := fun b => (R2 b).write 24#5 ((R2 b).read 24#5 + (1#12 : BitVec 12).zeroExtend 64)
  let ps : PState := cmp64 (i1 + 1#64) ac
  have r24 : ∀ b, (R3 b).read 24#5 = i1 + 1#64 := fun b => by simp [R3, R2, R1, rd_write]
  have r8 : ∀ b, (R3 b).read 8#5 = ac := fun b => by simp [R3, R2, R1, rd_write]
  have r0 : ∀ b, (R3 b).read 0#5 = 0#64 := fun b => by simp [R3, R2, R1, rd_write]
  have rhi : ∀ b (j : BitVec 5), 18 < j.toNat → j ≠ 24#5 → (R3 b).read j = (W b).regs.read j :=
    fun b j hj h24 => by
      have n8 : j ≠ 8#5 := fun e => by rw [e] at hj; simp at hj
      have n0 : j ≠ 0#5 := fun e => by rw [e] at hj; simp at hj
      simp [R3, R2, R1, rd_write, h24, n8, n0]
  refine tstepA _ 0xc28 (.logicalShift .W32 .ORR (.gpr 0#5) .xzr .xzr .LSL 0)
    (fun b _ => { W b with regs := R2 b, pc := 0x1001c24#64 + 4#64 + 4#64 })
    rfl rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (fun b => hg b) (fun _ => rfl)
    (nst _ _ run (fun _ => rfl) (by decide) (by decide))
    (fun b => by rw [exec_movwzr _ _ rfl]; rfl) ?_
  refine tstepA _ 0xc2c (.addSubImm .W64 .ADD (.gpr 24#5) (.gpr 24#5) 1#12 false)
    (fun b _ => { W b with regs := R3 b, pc := 0x1001c24#64 + 4#64 + 4#64 + 4#64 })
    rfl rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (fun b => hg b) (fun _ => rfl)
    (nst _ _ run (fun _ => rfl) (by decide) (by decide))
    (fun b => by rw [exec_addi _ _ _ _ rfl rfl]) ?_
  refine tstepA _ 0xc30 (.addSubShift .W64 .SUBS .xzr (.gpr 24#5) (.gpr 8#5) .LSL 0)
    (fun b _ => tailS (R3 b) ps (0x1001c24#64 + 4#64 + 4#64 + 4#64 + 4#64) (W b))
    rfl rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (fun b => hg b) (fun _ => rfl)
    (nst _ _ run (fun _ => rfl) (by decide) (by decide))
    (fun b => by rw [exec_cmpx _ _ _ rfl rfl]; simp only [r24, r8]; rfl) ?_
  -- the final states and their goal
  have goal : ∀ pc : BitVec 64, (pc = loopHead → p.i ≠ p.args.length) →
      (pc = loopHead ∨ pc = mainEpilogue) →
      Q810D.TokGoalX H E C env p s (fun b => tailS (R3 b) ps pc (W b)) := by
    intro pc hne hpc'
    have post : ∀ b, TokPost H E C env p p' (s b) (tailS (R3 b) ps pc (W b)) := by
      intro b _
      obtain ⟨f, e1, e2, e3, e4, e5, e6, e7, e8, c1, c2, c3, hd⟩ :=
        tokPostM_regs hH hE (hpm b) (R3 b) ps pc
      refine ⟨f, e1, e2, e3, e4, e5, e6, e7, e8, c1, c2, c3, hd, fun hl => ?_⟩
      have hnl := hne hl
      have d := hda b
      refine ⟨hi', ⟨hd, (hg b).2.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, by rw [hi', e3]; omega⟩,
        fun st hst => ?_⟩
      · show (R3 b).read 20#5 = _
        rw [rhi b 20#5 (by decide) (by decide), hcs b 20#5 (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)]; exact d.2.2.1
      · show (R3 b).read 21#5 = _
        rw [rhi b 21#5 (by decide) (by decide), hcs b 21#5 (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)]; exact d.2.2.2.1
      · show (R3 b).read 22#5 = _
        rw [rhi b 22#5 (by decide) (by decide), hcs b 22#5 (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)]; exact d.2.2.2.2.1
      · show (R3 b).read 24#5 = _
        rw [r24 b, hi']; simp only [i1]; rw [BitVec.ofNat_add]
      · show (R3 b).read 25#5 = _
        rw [rhi b 25#5 (by decide) (by decide), hcs b 25#5 (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide), e1]; exact d.2.2.2.2.2.2.1
      · show (R3 b).read 26#5 = _
        rw [rhi b 26#5 (by decide) (by decide), hcs b 26#5 (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)]; exact d.2.2.2.2.2.2.2.1
      · show (R3 b).read 29#5 = _
        rw [rhi b 29#5 (by decide) (by decide), hcs b 29#5 (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide), e4]; exact d.2.2.2.2.2.2.2.2.1
      · show readLe (W b).mem _ 8 = _
        rw [e4, e3]; exact hargc b
      · obtain ⟨st', v, h1, h2⟩ := hrep b st hst
        exact ⟨st', v, h1, drvRep_mem (s := W b) (s' := tailS (R3 b) ps pc (W b)) hC rfl h2⟩
    refine ⟨hil false, hil true, p', ?_, post false, post true, fun b _ => Or.inr (Or.inr
      fun st hst => (hrep b st hst).imp fun st' ⟨v, h1, h2⟩ => ⟨v, h1, h2.1⟩)⟩
    unfold drvSecOut
    rw [if_pos (show (tailS (R3 false) ps pc (W false)).status = .Running from run false)]
    obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15⟩ := hlow
    refine ⟨fun j hj => ?_, l2, l3, fun h => absurd trivial h, l5, l6, l7, l8, rfl, l10, l11, l12,
      l13, l14, l15⟩
    show (R3 false).read j = (R3 true).read j
    by_cases h0 : j = 0#5
    · rw [h0, r0, r0]
    by_cases h24 : j = 24#5
    · rw [h24, r24, r24]
    have hj' : 18 < j.toNat := by
      rcases Nat.lt_or_ge 18 j.toNat with h | h
      · exact h
      · exact absurd ⟨h, fun ⟨_, e⟩ => h0 e⟩ hj
    rw [rhi false j hj' h24, rhi true j hj' h24]
    exact l1 j (fun h => by simp only [drvSec] at h; omega)
  -- b.ne
  have hcnd : ConditionHolds .NE ps = decide (i1 + 1#64 ≠ ac) := cond_ne _ _
  by_cases hc : i1 + 1#64 ≠ ac
  · have hne : p.i ≠ p.args.length := fun e => hc (by simp only [i1, ac]; rw [e, BitVec.ofNat_add])
    refine tstepA _ 0xc34 (.bCond .NE 0xfffffffffffffb24#64)
      (fun b _ => tailS (R3 b) ps loopHead (W b))
      rfl rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (fun b => hg b) (fun _ => rfl)
      (nst _ _ run (fun _ => rfl) (by decide) (by decide))
      (fun b => by
        have e1 : (0x1001c24#64 + 4#64 + 4#64 + 4#64 + 4#64 : BitVec 64) + 0xfffffffffffffb24#64
            = loopHead := by decide
        rw [exec_bne]
        simp only [tailS, hcnd, decide_eq_true hc, decide_true, if_true, e1]) ?_
    exact TReach.done (fun b => Or.inl ⟨run b, (hWsp b).trans (tokEntry_drvMem he b).2.1.symm,
      Or.inl ⟨rfl, by show (R3 b).read 24#5 = _; rw [r24 b, (hda b).2.2.2.2.2.1]⟩⟩)
      (goal loopHead (fun _ => hne) (Or.inl rfl))
  · refine tstepA _ 0xc34 (.bCond .NE 0xfffffffffffffb24#64)
      (fun b _ => tailS (R3 b) ps (0x1001c38#64) (W b))
      rfl rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (fun b => hg b) (fun _ => rfl)
      (nst _ _ run (fun _ => rfl) (by decide) (by decide))
      (fun b => by
        have e1 : (0x1001c24#64 + 4#64 + 4#64 + 4#64 + 4#64 : BitVec 64) + 4#64 = 0x1001c38#64 := by
          decide
        rw [exec_bne]
        simp only [tailS, hcnd, decide_eq_false hc, Bool.false_eq_true, if_false, e1]) ?_
    refine tstepA _ 0xc38 (.b 0xd14#64) (fun b _ => tailS (R3 b) ps mainEpilogue (W b))
      rfl rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (fun b => hg b) (fun _ => rfl)
      (nst _ _ run (fun _ => rfl) (by decide) (by decide))
      (fun b => by rw [exec_b]; rfl) ?_
    exact TReach.done (fun b => Or.inl ⟨run b, (hWsp b).trans (tokEntry_drvMem he b).2.1.symm,
      Or.inr rfl⟩) (goal mainEpilogue (fun h => absurd h (by decide)) (Or.inr rfl))

end Q796

end
end

section
section
/-!
# q796: 32-bit and 8-bit stores under `CallInv`

`callInv_mem`: any memory update that keeps the code, every permission and VM metadata, the bytes
outside a frame `R` (off the image), and makes the two runs agree on public bytes, keeps `CallInv`.
`callInv_store32` / `callInv_store8`: a `str w` / `strb w` of the same value in both runs.
-/

open Arm64 ChachaPolyCt Q786 ChachaPolyCt.DrvTok

namespace Q796

theorem write8_pv {m : Memory} {a : BitVec 64} (v : BitVec 8) (h : IsRw m a) (x : BitVec 64) :
    (m.write8 a v).perm x = m.perm x ∧ (m.write8 a v).vmMeta x = m.vmMeta x :=
  ⟨perm_write8 _ _ _ _, vmMeta_write8_of v h.2 x⟩

theorem write32_pv {m : Memory} {a : BitVec 64} (v : BitVec 32) (h : RwN m a 4) (x : BitVec 64) :
    (m.write32 a v).perm x = m.perm x ∧ (m.write32 a v).vmMeta x = m.vmMeta x := by
  have k : ∀ i, i < 4 → IsRw m (a + BitVec.ofNat 64 i) := h
  have mr : ∀ (m' : Memory) i, (∀ y, m'.perm y = m.perm y ∧ m'.vmMeta y = m.vmMeta y) → i < 4 →
      m'.metaReadable (a + BitVec.ofNat 64 i) = true := fun m' i hm hi => by
    rw [metaReadable_of_pv (hm _).1 (hm _).2]; exact (k i hi).2
  have step : ∀ (m' : Memory) (i : Nat) (w : BitVec 8), i < 4 →
      (∀ y, m'.perm y = m.perm y ∧ m'.vmMeta y = m.vmMeta y) →
      ∀ y, (m'.write8 (a + BitVec.ofNat 64 i) w).perm y = m.perm y ∧
        (m'.write8 (a + BitVec.ofNat 64 i) w).vmMeta y = m.vmMeta y :=
    fun m' i w hi hm y => ⟨(perm_write8 _ _ _ _).trans (hm y).1,
      (vmMeta_write8_of w (mr m' i hm hi) y).trans (hm y).2⟩
  unfold Mem.write32
  exact step _ 3 _ (by omega) (step _ 2 _ (by omega) (step _ 1 _ (by omega)
      (step _ 0 _ (by omega) (fun _ => ⟨rfl, rfl⟩)))) x

theorem read8_write32_congr {m m' : Memory} (a : BitVec 64) (v : BitVec 32) (x : BitVec 64)
    (h : m.read8 x = m'.read8 x) : (m.write32 a v).read8 x = (m'.write32 a v).read8 x := by
  unfold Mem.write32
  simp only [read8_write8, h]

theorem read8_write8_congr {m m' : Memory} (a : BitVec 64) (v : BitVec 8) (x : BitVec 64)
    (h : m.read8 x = m'.read8 x) : (m.write8 a v).read8 x = (m'.write8 a v).read8 x := by
  simp only [read8_write8, h]

theorem off_of_ne4 {x a : BitVec 64} (h : ∀ i, i < 4 → x ≠ a + BitVec.ofNat 64 i) : Off x a 4 := by
  unfold Off
  rcases Nat.lt_or_ge (x - a).toNat 4 with hlt | hge
  · exfalso
    apply h _ hlt
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  · exact hge

/-- A memory update of both runs that keeps `CallInv`. -/
theorem callInv_mem {p : DrvArgs} {s₀ S : Bool → State} {R : BitVec 64 → Prop}
    (hinv : CallInv p s₀ S R) (m' : Bool → Memory) (pc' : BitVec 64)
    (hcode : ∀ b, Code (m' b))
    (hpv : ∀ b x, (m' b).perm x = (S b).mem.perm x ∧ (m' b).vmMeta x = (S b).mem.vmMeta x)
    (hoff : ∀ b x, ¬ R x → (m' b).read8 x = (S b).mem.read8 x)
    (hni : ∀ x, R x → ¬ InImage x)
    (hRrw : ∀ b x, R x → (S b).mem.perm x = some Perm.rw)
    (hlow : ∀ x, ¬ (drvSec p false).mem x → (m' false).read8 x = (m' true).read8 x) :
    CallInv p s₀ (fun b => { S b with mem := m' b, pc := pc' }) R := by
  have img : ∀ b x, InImage x → (m' b).read8 x = (S b).mem.read8 x := fun b x hx =>
    hoff b x (fun h => hni x h hx)
  obtain ⟨g, il, sp, en, fr, pv, os, tp, low⟩ := hinv
  refine ⟨fun b => ⟨hcode b, (g b).2.1, (g b).2.2⟩, fun b => ?_, sp, fun b => ?_, fun b x hx => ?_,
    fun b x => ?_, os, tp, ?_⟩
  · obtain ⟨h1, h2⟩ := il b
    refine ⟨fun r hr hf i hi => ?_, fun i hi => ?_⟩
    · obtain ⟨a1, a2, a3⟩ := h1 r hr hf i hi
      refine ⟨(hpv b _).1.trans a1, ?_, ?_⟩
      · rw [metaReadable_of_pv (hpv b _).1 (hpv b _).2]; exact a2
      · rw [hoff b _ (fun hR => ?_)]
        · exact a3
        · have hrw := hRrw b _ hR
          rw [a1] at hrw
          have hp : r.perm = Perm.rw := Option.some.inj hrw
          rw [hp] at hf; revert hf; decide
    · obtain ⟨a1, a2, a3⟩ := h2 i hi
      have hin : InImage (gotAddr + BitVec.ofNat 64 i) := by
        unfold InImage InRange gotAddr
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        simp only [gotLen] at hi
        omega
      refine ⟨(hpv b _).1.trans a1, ?_, ?_⟩
      · rw [metaReadable_of_pv (hpv b _).1 (hpv b _).2]; exact a2
      · rw [img b _ hin]; exact a3
  · obtain ⟨e1, e2, e3⟩ := en b
    refine ⟨e1, fun a ha => isRw_of_pv (hpv b a).1 (hpv b a).2 (e2 a ha), fun a ha => ?_⟩
    have hin : InImage a := by
      simp only [InVmlock, InRange, vmlockAddr, InImage, BitVec.toNat_ofNat] at ha ⊢
      omega
    rw [img b _ hin]; exact e3 a ha
  · obtain ⟨f1, f2, f3⟩ := fr b x hx
    exact ⟨(hpv b x).1.trans f1, (hpv b x).2.trans f2,
      (hoff b x (fun h => hx (Or.inr h))).trans f3⟩
  · exact ⟨(hpv b x).1.trans (pv b x).1, (hpv b x).2.trans (pv b x).2⟩
  · obtain ⟨l1, l2, l3, l4, l5, l6, _, l8, _, l10, l11, l12, l13, l14, l15⟩ := low
    exact ⟨l1, l2, l3, l4, fun a => by rw [(hpv false a).1, (hpv true a).1]; exact l5 a,
      fun a => by rw [(hpv false a).2, (hpv true a).2]; exact l6 a,
      hlow, l8, rfl, l10, l11, l12, l13, l14, l15⟩

end Q796

end
end

section
section
/-!
# q796: `write(1, sp + 0x98, n)` from `main`'s own frame (`n ≤ 8`)

The `err` command and the shared status block write their bytes from `main`'s local at
`x29 - 8 = sp + 0x98`. `wm_call` crosses the call under `CallInv` (adapted from q788's `wu_call`,
whose buffer is in `write_u64`'s frame).
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem pc_add4 (x : BitVec 64) (o : Nat) (h : x = BitVec.ofNat 64 (0x1001000 + o)) :
    x + 4#64 = BitVec.ofNat 64 (0x1001000 + (o + 4)) := by
  rw [h, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add, Nat.add_assoc]

end Q796

end
end

section
section
/-!
# q796: the `err` command after `ERR_get_error` (`0x1002618` to the next-token tail)

```
1002618 sub  x24, x29, #8
100261c mov  w25, #4
1002620 stur w0, [x29, #-8]
1002624 cbz  x25, 1002684        ; write_all(sp + 0x98, 4): one write of 4 bytes
...     (the loop of `wloop`)
1002684 mov  x25, x19
1002688 b    1001c24
```
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem callInv_monoR {p : DrvArgs} {s₀ S : Bool → State} {R R' : BitVec 64 → Prop}
    (h : CallInv p s₀ S R) (hR : ∀ x, R x → R' x) : CallInv p s₀ S R' :=
  ⟨h.good, h.il, h.sp, h.envok,
    fun b => memFrame_mono (h.fr b) fun x hx => hx.elim Or.inl (fun h' => Or.inr (hR x h')),
    h.pv, h.os, h.tp, h.low⟩

theorem addWC_sub96 (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).1 = x - y := by
  show ((1#65 + ((~~~y).zeroExtend 65 + x.zeroExtend 65)).truncate 64) = x - y
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  have := y.isLt
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_not, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem exec_subi96 (s : State) (d n : BitVec 5) (imm : BitVec 12) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .SUB (.gpr d) (.gpr n) imm false) s
      = { s with regs := s.regs.write d (s.regs.read n - imm.zeroExtend 64), pc := s.pc + 4#64 } := by
  simp [execInstPure, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, addWC_sub96]

end Q796

end
end

section
section
/-!
# q796: the `err` command (`0x1002610`)

```
1002610 mov  x19, x25
1002614 bl   ERR_get_error
1002618 ...  (err_tail: store w0 at sp + 0x98, write the 4 bytes, mov x25, x19; b 1001c24)
```
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

end Q796

end
end

section
section
/-!
# q796: instruction lemmas for the driver's parsers (`slot_field`, `field`)
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

/-- `sub wd, wn, #imm`. -/
def subwI (x : BitVec 64) (imm : BitVec 12) : BitVec 64 :=
  ((evalAddSub .W32 .SUB (((x.truncate 32).zeroExtend 64 : BitVec 64)) (imm.zeroExtend 64)).1.truncate 32).zeroExtend 64

/-- The flags of `cmp wn, #imm` / `cmn wn, #imm`. -/
def flagsWI (op : AddSubOp) (x : BitVec 64) (imm : BitVec 12) : PState :=
  ((evalAddSub .W32 op (((x.truncate 32).zeroExtend 64 : BitVec 64)) (imm.zeroExtend 64)).2).getD default

/-- `and wd, wn, #mask`. -/
def andwI (x mask : BitVec 64) : BitVec 64 :=
  ((((((x.truncate 32).zeroExtend 64 : BitVec 64) &&& mask).truncate 32).zeroExtend 64 : BitVec 64).truncate 32).zeroExtend 64

theorem exec_subwI (s : State) (d n : BitVec 5) (imm : BitVec 12) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W32 .SUB (.gpr d) (.gpr n) imm false) s
      = { s with regs := s.regs.write d (subwI (s.regs.read n) imm), pc := s.pc + 4#64 } := by
  simp only [execInstPure, execAddSubImm, CpuState.readReg, CpuState.readReg32, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, Bool.false_eq_true, if_false,
    subwI, evalAddSub]
  try rfl

theorem exec_cmpwI (s : State) (op : AddSubOp) (hop : op = .SUBS ∨ op = .ADDS) (n : BitVec 5)
    (imm : BitVec 12) (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W32 op .xzr (.gpr n) imm false) s
      = { s with pstate := flagsWI op (s.regs.read n) imm, pc := s.pc + 4#64 } := by
  rcases hop with rfl | rfl <;>
  simp only [execInstPure, execAddSubImm, CpuState.readReg, CpuState.readReg32, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, CpuState.setPState, hn,
    Bool.false_eq_true, if_false, flagsWI, evalAddSub] <;> try rfl

theorem exec_andwI (s : State) (d n : BitVec 5) (mask : BitVec 64) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.logicalImm .W32 .AND (.gpr d) (.gpr n) mask) s
      = { s with regs := s.regs.write d (andwI (s.regs.read n) mask), pc := s.pc + 4#64 } := by
  simp only [execInstPure, execLogicalImm, CpuState.readReg, CpuState.readReg32, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn, Bool.false_eq_true, if_false,
    andwI, evalLogical]
  try rfl

theorem exec_movz64 (s : State) (d : BitVec 5) (imm : BitVec 16) (hw : Nat) (hd : (d == 31#5) = false) :
    execInstPure (.moveWide .W64 .MOVZ (.gpr d) imm hw) s
      = { s with regs := s.regs.write d (imm.zeroExtend 64 <<< hw), pc := s.pc + 4#64 } := by
  simp only [execInstPure, execMoveWide, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC,
    hd, Bool.false_eq_true, if_false]
  try rfl

theorem exec_movk64 (s : State) (d : BitVec 5) (imm : BitVec 16) (hw : Nat) (hd : (d == 31#5) = false) :
    execInstPure (.moveWide .W64 .MOVK (.gpr d) imm hw) s
      = { s with regs := s.regs.write d ((s.regs.read d &&& ~~~(0xffff#64 <<< hw)) ||| imm.zeroExtend 64 <<< hw), pc := s.pc + 4#64 } := by
  simp only [execInstPure, execMoveWide, CpuState.readReg, CpuState.readReg64, CpuState.writeReg,
    CpuState.writeReg64, CpuState.advancePC, hd, Bool.false_eq_true, if_false]
  try rfl

theorem exec_umulh (s : State) (d n m : BitVec 5) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.dataProc3 .W64 .UMULH (.gpr d) (.gpr n) (.gpr m) .xzr) s
      = { s with regs := s.regs.write d (BitVec.ofNat 64 ((s.regs.read n).toNat * (s.regs.read m).toNat / 2 ^ 64)), pc := s.pc + 4#64 } := by
  simp only [execInstPure, execDataProc3, CpuState.readReg, CpuState.readReg64, CpuState.writeReg,
    CpuState.writeReg64, CpuState.advancePC, hd, hn, hm, Bool.false_eq_true, if_false]
  have e : BitVec.truncate 64 ((BitVec.zeroExtend 128 (s.regs.read n) * BitVec.zeroExtend 128 (s.regs.read m)) >>> 64)
      = BitVec.ofNat 64 ((s.regs.read n).toNat * (s.regs.read m).toNat / 2 ^ 64) := by
    apply BitVec.eq_of_toNat_eq
    have hx := (s.regs.read n).isLt
    have hy := (s.regs.read m).isLt
    have hp : (s.regs.read n).toNat * (s.regs.read m).toNat < 2 ^ 128 := by
      calc _ < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hx hy
        _ = 2 ^ 128 := by rfl
    have hq : (s.regs.read n).toNat * (s.regs.read m).toNat / 2 ^ 64 < 2 ^ 64 := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]; calc _ < 2 ^ 128 := hp
        _ = 2 ^ 64 * 2 ^ 64 := by rfl
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      BitVec.toNat_mul, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt (a := (s.regs.read n).toNat) (by omega),
      Nat.mod_eq_of_lt (a := (s.regs.read m).toNat) (by omega), Nat.mod_eq_of_lt hp,
      Nat.mod_eq_of_lt hq]
  rw [e]

theorem exec_lslv (s : State) (d n m : BitVec 5) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.dataProc2 .W64 .LSLV (.gpr d) (.gpr n) (.gpr m)) s
      = { s with regs := s.regs.write d (shift64 (s.regs.read n) .LSL (s.regs.read m).toNat), pc := s.pc + 4#64 } := by
  simp only [execInstPure, execDataProc2, CpuState.readReg, CpuState.readReg64, CpuState.writeReg,
    CpuState.writeReg64, CpuState.advancePC, hd, hn, hm, Bool.false_eq_true, if_false]
  try rfl

theorem exec_tstr (s : State) (n m : BitVec 5) (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.logicalShift .W64 .ANDS .xzr (.gpr n) (.gpr m) .LSL 0) s
      = { s with pstate := { n := (s.regs.read n &&& s.regs.read m).msb, z := (s.regs.read n &&& s.regs.read m) == 0#64, c := false, v := false }, pc := s.pc + 4#64 } := by
  simp [execInstPure, execLogicalShift, CpuState.readReg, CpuState.readReg64, CpuState.writeReg,
    CpuState.writeReg64, CpuState.advancePC, CpuState.setPState, hn, hm, evalLogical, shiftVal, shift64]

theorem exec_movw (s : State) (d m : BitVec 5) (hd : (d == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.logicalShift .W32 .ORR (.gpr d) .xzr (.gpr m) .LSL 0) s
      = { s with regs := s.regs.write d (((s.regs.read m).truncate 32).zeroExtend 64), pc := s.pc + 4#64 } := by
  simp [execInstPure, execLogicalShift, CpuState.readReg, CpuState.readReg32, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hm, evalLogical, shiftVal, shift32]

theorem exec_madd' (s : State) (d rn rm ra : BitVec 5) (hd : (d == 31#5) = false)
    (hn : (rn == 31#5) = false) (hm : (rm == 31#5) = false) (ha : (ra == 31#5) = false) :
    execInstPure (.dataProc3 .W64 .MADD (.gpr d) (.gpr rn) (.gpr rm) (.gpr ra)) s
      = { s with regs := s.regs.write d ((s.regs.read ra) + (s.regs.read rn) * (s.regs.read rm)), pc := s.pc + 4#64 } := by
  simp [execInstPure, execDataProc3, CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64,
    CpuState.advancePC, hd, hn, hm, ha]

theorem exec_addlsl' (s : State) (d n m : BitVec 5) (sh : Nat) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr m) .LSL sh) s
      = { s with regs := s.regs.write d (s.regs.read n + shift64 (s.regs.read m) .LSL sh), pc := s.pc + 4#64 } := by
  simp only [execInstPure, execAddSubShift, CpuState.readReg, CpuState.readReg64, CpuState.writeReg,
    CpuState.writeReg64, CpuState.advancePC, hd, hn, hm, Bool.false_eq_true, if_false, evalAddSub,
    shiftVal]
  simp only [addWC_add]
  try rfl

end Q796

end
end

section
section
/-!
# q796: flags and byte facts for the parsers
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

theorem cmp64_c' (x y : BitVec 64) : (cmp64 x y).c = decide (y.toNat ≤ x.toNat) := by
  have : (cmp64 x y).c
      = ((1#65 : BitVec 65) + ((~~~y).zeroExtend 65 + x.zeroExtend 65)).msb := rfl
  rw [this, BitVec.msb_eq_decide, decide_eq_decide]
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_not, BitVec.toNat_ofNat]
  have := x.isLt; have := y.isLt
  omega

theorem cmp64_z' (x y : BitVec 64) : (cmp64 x y).z = decide (x = y) := by
  have : (cmp64 x y).z = ((AddWithCarry64 x (~~~y) true).1 == 0#64) := rfl
  rw [this, addWC_sub96]
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq]
  exact BitVec.sub_eq_iff_eq_add.trans (by rw [BitVec.zero_add])

theorem cond_hi' (x y : BitVec 64) : ConditionHolds .HI (cmp64 x y) = decide (y.toNat < x.toNat) := by
  show ((cmp64 x y).c && !(cmp64 x y).z) = _
  rw [cmp64_c', cmp64_z', Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro ⟨h1, h2⟩
    exact Nat.lt_of_le_of_ne h1 (fun e => h2 (BitVec.eq_of_toNat_eq e.symm))
  · intro h
    exact ⟨by omega, fun e => by rw [e] at h; omega⟩

theorem cond_cs' (x y : BitVec 64) : ConditionHolds .CS (cmp64 x y) = decide (y.toNat ≤ x.toNat) :=
  cmp64_c' x y

/-- Every byte. -/
theorem byte_all {P : BitVec 8 → Prop} (h : ∀ n, n < 256 → P (BitVec.ofNat 8 n)) : ∀ c, P c := by
  intro c
  have := h c.toNat c.isLt
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this

/-- A byte zero-extended. -/
abbrev zb8 (c : BitVec 8) : BitVec 64 := c.zeroExtend 64

def isDig (c : BitVec 8) : Prop := 48 ≤ c.toNat ∧ c.toNat ≤ 57

instance (c : BitVec 8) : Decidable (isDig c) := by unfold isDig; infer_instance

theorem digit?_of {c : BitVec 8} (h : isDig c) : digit? c = some (c.toNat - 48) := by
  unfold digit?; exact if_pos h

theorem digit?_none {c : BitVec 8} (h : ¬ isDig c) : digit? c = none := by
  unfold digit?; exact if_neg h

theorem b_ne3a : ∀ c : BitVec 8, ConditionHolds .NE (flagsWI .SUBS (zb8 c) 0x3a#12) = decide (c ≠ 0x3a#8) :=
  byte_all (by decide +kernel)

theorem b_cc : ∀ c : BitVec 8,
    ConditionHolds .CC (flagsWI .SUBS (subwI (zb8 c) 0x30#12) 0xa#12) = decide (isDig c) :=
  byte_all (by decide +kernel)

theorem b_and : ∀ c : BitVec 8, isDig c →
    andwI (zb8 c) 0x0000000f0000000f#64 = BitVec.ofNat 64 (c.toNat - 48) :=
  byte_all (by decide +kernel)

theorem b_hi3a : ∀ c : BitVec 8, ConditionHolds .HI (flagsWI .SUBS (zb8 c) 0x3a#12) = decide (58 < c.toNat) :=
  byte_all (by decide +kernel)

theorem b_delim : ∀ c : BitVec 8, c.toNat ≤ 58 →
    ((shift64 1#64 .LSL (zb8 c).toNat &&& 0x0400100000000001#64) == 0#64) =
      decide (¬ (c = 0#8 ∨ c = 0x2c#8 ∨ c = 0x3a#8)) :=
  byte_all (by decide +kernel)

end Q796

end
end

section
section
/-!
# q796: the digit loop of `slot_field` (`0x1003624`-`0x1003648`)

```
1003624 and   w14, w11, #0xf
1003628 sub   x11, x8, x14          ; x8 = 2^40 (MAXLEN)
100362c umulh x11, x11, x12         ; x12 = 0x199999999999999a: (2^40 - d) / 10
1003630 cmp   x9, x11
1003634 b.hi  1003608               ; overflow: return -1
1003638 madd  x9, x9, x13, x14      ; x13 = 10
100363c ldrb  w11, [x10, #1]!
1003640 sub   w14, w11, #0x30
1003644 cmp   w14, #0xa
1003648 b.lo  1003624
```
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- Byte `j` of the token and its terminating zero (zero past it). -/
def tb (p : DrvArgs) (j : Nat) : BitVec 8 := (tokStr p ++ [0#8]).getD j 0#8

theorem addr_succ (A : BitVec 64) (i : Nat) : A + BitVec.ofNat 64 i + 1#64 = A + BitVec.ofNat 64 (i + 1) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp

theorem tok_drop_cons {p : DrvArgs} {i : Nat} (hi : i < (tokStr p).length) :
    (tokStr p).drop i = tb p i :: (tokStr p).drop (i + 1) := by
  unfold tb
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
  simp only [Option.getD_some]
  exact List.drop_eq_getElem_cons hi

theorem tb_len (p : DrvArgs) : tb p (tokStr p).length = 0#8 := by
  unfold tb; simp

theorem tb_nz {p : DrvArgs} {i : Nat} (hi : i < (tokStr p).length) : tb p i ≠ 0#8 := by
  have h := tok_drop_cons hi
  exact tokStr_nz p _ (List.mem_of_mem_drop (by rw [h]; exact List.mem_cons_self))

theorem tb_lt_of_nz {p : DrvArgs} {i : Nat} (hi : i ≤ (tokStr p).length) (h : tb p i ≠ 0#8) :
    i < (tokStr p).length := by
  rcases Nat.lt_or_ge i (tokStr p).length with h' | h'
  · exact h'
  · exfalso; apply h; rw [show i = (tokStr p).length by omega, tb_len]

theorem isDig_nz {c : BitVec 8} (h : isDig c) : c ≠ 0#8 := by
  intro e; subst e; unfold isDig at h; simp at h

/-- The overflow test of `slot_field`. -/
theorem sf_sub (d : Nat) (hd : d ≤ 9) :
    (0x10000000000#64 - BitVec.ofNat 64 d).toNat = 0x10000000000 - d := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show d < 2 ^ 64 by omega)]
  omega

theorem sf_umulh (d : Nat) (hd : d ≤ 9) :
    (BitVec.ofNat 64 ((0x10000000000#64 - BitVec.ofNat 64 d).toNat *
      (0x199999999999999a#64 : BitVec 64).toNat / 2 ^ 64)).toNat = (0x10000000000 - d) / 10 := by
  rw [sf_sub d hd, show (0x199999999999999a#64 : BitVec 64).toNat = 0x199999999999999a from
    BitVec.toNat_ofNat _ _]
  have hq : (0x10000000000 - d) * 0x199999999999999a / 2 ^ 64 < 2 ^ 64 := by omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq]
  omega

theorem madd_val (x d : Nat) (h : x * 10 + d < 2 ^ 64) :
    BitVec.ofNat 64 d + BitVec.ofNat 64 x * 10#64 = BitVec.ofNat 64 (x * 10 + d) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

theorem digits_cons_dig {max x d : Nat} {any : Bool} {b : BitVec 8} {bs : Bytes}
    (hb : digit? b = some d) (hle : ¬ x * 10 + d > max) :
    digits max x any (b :: bs) = digits max (x * 10 + d) true bs := by
  rw [digits, hb]; simp only [hle, if_false]

theorem digits_cons_over {max x d : Nat} {any : Bool} {b : BitVec 8} {bs : Bytes}
    (hb : digit? b = some d) (hgt : x * 10 + d > max) :
    digits max x any (b :: bs) = none := by
  rw [digits, hb]; simp only [hgt, if_true]

theorem digits_cons_nd {max x : Nat} {any : Bool} {b : BitVec 8} {bs : Bytes}
    (hb : digit? b = none) : digits max x any (b :: bs) = some (x, any, b :: bs) := by
  rw [digits, hb]

theorem digits_nil' (max x : Nat) (any : Bool) : digits max x any [] = some (x, any, []) := by
  rw [digits]

theorem rws (r : RegFile) (d : BitVec 5) (v : BitVec 64) : (r.write d v).read d = v := by
  rw [rd_write, if_pos rfl]

theorem rwn (r : RegFile) {d i : BitVec 5} (v : BitVec 64) (h : i ≠ d) : (r.write d v).read i = r.read i := by
  rw [rd_write, if_neg h]

theorem maxLen_eq : maxLen = 0x10000000000 := by unfold maxLen; rfl

theorem ofNat_toNat_lt {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

end Q796

end
end

section
section
/-!
# q796: `slot_field` (`0x10035e8`), its exits and its whole contract
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem shl4 (v : Nat) (h : v < 2 ^ 59) : shift64 (BitVec.ofNat 64 v) .LSL 4 = BitVec.ofNat 64 (16 * v) := by
  apply BitVec.eq_of_toNat_eq
  simp only [shift64, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : v < 2 ^ 64), show 2 ^ (4 % 64) = 16 from rfl]
  omega

theorem zx_ldb : ∀ e : BitVec 8,
    BitVec.zeroExtend 64 (BitVec.truncate 32 (if false = true then BitVec.signExtend 64 e else BitVec.zeroExtend 64 e))
      = zb8 e := byte_all (by decide +kernel)

/-- A delimiter after a number: the end of the token, `,` or `:`. -/
abbrev Dl (c : BitVec 8) : Prop := c = 0#8 ∨ c = 0x2c#8 ∨ c = 0x3a#8

theorem cond_eq_z (q : PState) : ConditionHolds .EQ q = q.z := rfl

end Q796

end
end

section
section
/-!
# q796: `slot_field`'s contract against the specification's `field maxLen`
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

theorem digits_suffix {max : Nat} : ∀ (s : Bytes) (x : Nat) (any : Bool) (x' : Nat) (a' : Bool) (r : Bytes),
    digits max x any s = some (x', a', r) → ∃ k, r = s.drop k
  | [], x, any, x', a', r, h => by
    rw [digits_nil'] at h; cases h; exact ⟨0, rfl⟩
  | b :: bs, x, any, x', a', r, h => by
    rcases hd : digit? b with _ | d
    · rw [digits_cons_nd hd] at h; cases h; exact ⟨0, rfl⟩
    · by_cases hgt : x * 10 + d > max
      · rw [digits_cons_over hd hgt] at h; cases h
      · rw [digits_cons_dig hd hgt] at h
        obtain ⟨k, hk⟩ := digits_suffix bs _ _ _ _ _ h
        exact ⟨k + 1, by rw [hk]; rfl⟩

theorem ascii_colon : ascii ':' = 0x3a#8 := by decide
theorem ascii_comma : ascii ',' = 0x2c#8 := by decide

theorem field_colon {mx : Nat} {L : Bytes} {c : BitVec 8} (hc : c = 0x3a#8) : field mx (c :: L) = num mx L := by
  subst hc; simp only [field, ascii_colon, if_true]

theorem digits_zero_any {max : Nat} {b : BitVec 8} {bs : Bytes} (hd : isDig b) (hm : 9 ≤ max) (a a' : Bool) :
    digits max 0 a (b :: bs) = digits max 0 a' (b :: bs) := by
  have hb := digit?_of hd
  have hle : ¬ 0 * 10 + (b.toNat - 48) > max := by unfold isDig at hd; omega
  rw [digits_cons_dig hb hle, digits_cons_dig hb hle]

/-- The digit loop's end: `field` exactly when a delimiter follows. -/
theorem field_some_loop {mx : Nat} (hm9 : 9 ≤ mx) {p : DrvArgs} {j : Nat} (hjl : j < (tokStr p).length)
    (hc : tb p j = 0x3a#8)
    (hd : isDig (tb p (j + 1))) {x' : Nat} {r : Bytes}
    (hs : digits mx 0 true ((tokStr p).drop (j + 1)) = some (x', true, r)) :
    field mx ((tokStr p).drop j) =
      if Dl (tb p ((tokStr p).length - r.length)) then some (x', r) else none := by
  have hl' : j + 1 < (tokStr p).length := tb_lt_of_nz (by omega) (isDig_nz hd)
  obtain ⟨k, hk⟩ := digits_suffix _ _ _ _ _ _ hs
  rw [List.drop_drop] at hk
  rw [tok_drop_cons hjl, field_colon hc]
  unfold num
  rw [tok_drop_cons hl'] at hs ⊢
  rw [digits_zero_any hd hm9 false true, hs]
  rcases r with _ | ⟨b, bs⟩
  · simp only [List.length_nil, Nat.sub_zero, tb_len]
    rw [if_pos (Or.inl rfl)]
  · have hlt : j + 1 + k < (tokStr p).length := by
      rcases Nat.lt_or_ge (j + 1 + k) (tokStr p).length with h' | h'
      · exact h'
      · rw [List.drop_of_length_le h'] at hk; cases hk
    have hlen : (b :: bs).length = (tokStr p).length - (j + 1 + k) := by rw [hk, List.length_drop]
    have hb : tb p ((tokStr p).length - (b :: bs).length) = b := by
      rw [hlen, show (tokStr p).length - ((tokStr p).length - (j + 1 + k)) = j + 1 + k by omega]
      have := tok_drop_cons hlt
      rw [← hk] at this
      exact (List.cons.inj this).1.symm
    rw [hb]
    have hb0 : b ≠ 0#8 := tokStr_nz p b (by
      have : b ∈ (tokStr p).drop (j + 1 + k) := by rw [← hk]; exact List.mem_cons_self
      exact List.mem_of_mem_drop this)
    simp only [ascii_colon, ascii_comma]
    by_cases h1 : b = 0x3a#8
    · rw [if_pos (Or.inl h1), if_pos (Or.inr (Or.inr h1))]
    · by_cases h2 : b = 0x2c#8
      · rw [if_pos (Or.inr h2), if_pos (Or.inr (Or.inl h2))]
      · rw [if_neg (fun h' => h'.elim h1 h2), if_neg (fun h' => h'.elim hb0 (fun h'' => h''.elim h2 h1))]

theorem maxLen_ge9 : 9 ≤ maxLen := by rw [maxLen_eq]; omega

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

end Q796

end
end

section
section
/-!
# q796: the digit loop of `field` (`0x10037a4`-`0x10037c8`)

`field(&cursor, &out, max)`: the value is in `x10`, the cursor in `x9`, the byte in `x11`, the digit in
`x13`, `0xcccccccccccccccd` in `x8`, `10` in `x12`, `max` in `x2`. The overflow test is
`x10 > umulh(max - d, 0xcccccccccccccccd) >> 3`, i.e. `x10 > (max - d) / 10`.
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

end Q796

end
end

section
section
/-!
# q796: `field(&cursor, &out, max)` (`0x100376c`): its exits, head, tail and whole contract
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

end Q796

end
end

section
section
/-!
# q796: the exits a parsing command needs

`epi_goal_R` / `malformed_R`: q786's malformed-token exit for a frame `R` inside `main`'s locals
(the parsers' cursor and outputs), not only the loop index's slot. `tag_fail`: `0x1001bb0` with
`w0 = 0`. `next_tail19`: q786's next-token tail without `x19` (the next token's `DrvAt` does not
constrain it; a command may keep its slot index there).
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

theorem locals_frame (h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48) {a : BitVec 64} (h : MainLocals p a) :
    MainFrame p a := by
  unfold MainLocals InRange mainLocalsSize at h; unfold MainFrame InRange mainFrameSize; omega

/-- `epi_goal` for a frame `R` in `main`'s locals. -/
theorem epi_goal_R {prog : Program} (hH : HeapOk_v2 prog H) (hE : ErrOk prog H E) {s V : Bool → State}
    (he : TokEntry H E C env p s) {R : BitVec 64 → Prop} (hRL : ∀ a, R a → MainLocals p a)
    (hV : CallInv p s V R)
    (hpc : ∀ b, (V b).pc = mainEpilogue) (h0 : (V false).regs.read 0 = (V true).regs.read 0) :
    Q810D.TokGoalX H E C env p s V := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h48⟩ :=
    tokEntry_drvMem he false
  have run : ∀ b, (V b).status = .Running := fun b => (hV.good b).2.1
  have post : ∀ b, TokPost H E C env p p (s b) (V b) := by
    intro b _
    have hd := tokEntry_drvMem he b
    have hos := hV.os b
    refine ⟨⟨memFrame_mono (hV.fr b) (fun a ha => ?_), hV.tp b, by rw [hos], by rw [hos],
      by rw [hos], fun fd _ _ => by rw [hos], by rw [hos], by rw [hos], by rw [hos], by rw [hos]⟩,
      rfl, rfl, rfl, rfl, rfl, rfl, ?_, Or.inl rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
      ?_, fun h => absurd ((hpc b).symm.trans h) (by decide)⟩
    · rcases ha with ha | ha
      · exact Or.inr (Or.inr (Or.inl ha))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (hRL a ha))))
    · rw [(hV.good b).2.2, (tokEntry_drvAt he b).2.1]
    · refine drvMem_of_frame hH hE hd (run b) (by rw [hV.sp b, hd.2.1]) (hV.pv b)
        (fun a ha => ((hV.fr b) a (fun h => ha ?_)).2.2) hos (hV.tp b)
      rcases h with h | h
      · exact Or.inr h
      · exact Or.inl (locals_frame h48 (hRL _ h))
  refine ⟨hV.il false, hV.il true, p, ?_, post false, post true, fun _ _ => Or.inr (Or.inl rfl)⟩
  unfold drvSecOut
  rw [if_pos (run false), hpc false, decide_eq_true rfl]
  exact lowEq_exit hV.low h0

/-- The malformed-token exit (`0x1002948`) for a frame `R` in `main`'s locals. -/
theorem malformed_R {k : State → State} (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    {s : Bool → State} (he : TokEntry H E C env p s) {R : BitVec 64 → Prop}
    (hRL : ∀ a, R a → MainLocals p a) {U : Bool → State} (hU : CallInv p s U R)
    (hpc : ∀ b, (U b).pc = 0x1002948#64) :
    TReach k (fun b => TokStop (s b)) U (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  let R1 : Bool → RegFile := fun b => (U b).regs.write 0#5 2#64
  refine cstep htl 0x1948 (.moveWide .W32 .MOVZ (.gpr 0#5) 2#16 0) R1 mainEpilogue
    (fun b => (U b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hU
    (fun b => by rw [hpc b])
    (fun b => by
      rw [exec_movz32 _ _ _ rfl, hpc b, show (0x1002948#64 : BitVec 64) + 4#64 = mainEpilogue by decide,
        show (2#16 : BitVec 16).zeroExtend 64 = 2#64 by decide])
    (pub_write (R := fun b => (U b).regs) (fun i hi => hU.low.1 i (by simpa [drvSec] using hi)) 0#5 2#64
      (by decide)) ?_
  intro hV
  refine TReach.done (fun b => Or.inl ⟨(hV.good b).2.1, ?_, Or.inr rfl⟩)
    (epi_goal_R hH hE he hRL hV (fun _ => rfl) (by
      show (R1 false).read 0#5 = (R1 true).read 0#5
      rw [rws, rws]))
  rw [hV.sp b, (tokEntry_drvMem he b).2.1]


end Q796

end
end

section
section
/-!
# q796: the slot table as `slot_field` reads it, from `DrvMem`
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

/-- The state byte of slot `v` (`+9`): `0` free, `1` live, `2` zeroed. -/
def entB (p : DrvArgs) (v : Nat) : BitVec 8 :=
  match p.slots[v]? with
  | some (some x) => if x.zeroed then 2#8 else 1#8
  | _ => 0#8

theorem off_of_others {s : State} {x P : BitVec 64} (hd : DrvMem H E env p s)
    (hP : ∀ i, i < 8 → MainFrame p (P + BitVec.ofNat 64 i)) (hx : ¬ env.others x) : Off x P 8 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, dReg, -⟩ := hd
  exact off_of_ne fun i hi e => hx (e ▸ (dReg _ (Or.inl (hP i hi))).1)

theorem wimg_slots (j : Nat) (hj : j < 24) : InWritableImage (0x1011008#64 + BitVec.ofNat 64 j) := by
  unfold InWritableImage InRange
  right
  rw [toNat_add_ofNat _ _ (by simp; omega)]
  simp only [BitVec.toNat_ofNat]
  omega

theorem sf_facts {prog : Program} (hH : HeapOk_v2 prog H) {s : State} (hd : DrvMem H E env p s)
    (P : BitVec 64) (hP : ∀ i, i < 8 → MainFrame p (P + BitVec.ofNat 64 i)) :
    s.mem.read64 (0x1011000#64 + 0x10#64) = BitVec.ofNat 64 p.slots.length ∧
    s.mem.canRead (0x1011000#64 + 0x10#64) 8 = true ∧
    Apart (0x1011000#64 + 0x10#64) 8 P 8 ∧
    s.mem.read64 (0x1011000#64 + 8#64) = p.tab ∧
    s.mem.canRead (0x1011000#64 + 8#64) 8 = true ∧
    Apart (0x1011000#64 + 8#64) 8 P 8 ∧
    p.slots.length < 2 ^ 64 ∧
    ∀ v, v < p.slots.length → Off (p.tab + BitVec.ofNat 64 (16 * v) + 9#64) P 8 ∧
      s.mem.read8 (p.tab + BitVec.ofNat 64 (16 * v) + 9#64) = entB p v ∧
      s.mem.canRead (p.tab + BitVec.ofNat 64 (16 * v) + 9#64) 1 = true := by
  have hd' := hd
  obtain ⟨d1, d2, dH, dE, dB, dPre, dHk, dEnv, dSl, dNs, dCap, dLe, dC0, dEnt, dArgv, dAb, dPb,
    dIn, dOut, dReg, dAo, dDis, dExit, dAl, dLo, dHi⟩ := hd
  have hlive := (hH.live env p.L p.R p.b p.n p.t s dH).2
  have eNs : (0x1011000#64 + 0x10#64 : BitVec 64) = 0x1011008#64 + BitVec.ofNat 64 8 := by decide
  have eSl : (0x1011000#64 + 8#64 : BitVec 64) = 0x1011008#64 + BitVec.ofNat 64 0 := by decide
  have rwg : ∀ o, o + 8 ≤ 24 → RwN s.mem (0x1011008#64 + BitVec.ofNat 64 o) 8 := fun o ho i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact dEnv.2.1 _ (wimg_slots _ (by omega))
  have apg : ∀ o, o + 8 ≤ 24 → Apart (0x1011008#64 + BitVec.ofNat 64 o) 8 P 8 := fun o ho i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    refine off_of_others hd' hP (fun h => env.others_offImage _ h ?_)
    exact inWritableImage_inImage (wimg_slots _ (by omega))
  have hlen : p.slots.length < 2 ^ 64 := by
    have := (s.mem.read64 nslotsAddr).isLt
    rw [readLe_read64, dNs] at this
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hlen, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [readLe_read64, show (0x1011000#64 + 0x10#64 : BitVec 64) = nslotsAddr by decide, dNs,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen]
  · rw [eNs]; exact canRead_rw (rwg 8 (by omega))
  · rw [eNs]; exact apg 8 (by omega)
  · apply BitVec.eq_of_toNat_eq
    rw [readLe_read64, show (0x1011000#64 + 8#64 : BitVec 64) = slotsAddr by decide, dSl]
  · rw [eSl]; exact canRead_rw (rwg 0 (by omega))
  · rw [eSl]; exact apg 0 (by omega)
  · intro v hv
    have hcap : p.cap ≠ 0 := by omega
    have hT : (p.tab, 16 * p.cap) ∈ p.L := (dB.2.2.2.1 (p.tab, 16 * p.cap) (by simp [DrvArgs.tableBlock, hcap])).1
    have hb := (hlive _ hT).1
    have ea : p.tab + BitVec.ofNat 64 (16 * v) + 9#64 = p.tab + BitVec.ofNat 64 (16 * v + 9) := by
      rw [BitVec.add_assoc, BitVec.ofNat_add]
    have hin : InRange p.tab (16 * p.cap) (p.tab + BitVec.ofNat 64 (16 * v + 9)) :=
      inRange_off _ _ _ (by omega) (by simp only at hb; omega)
    have hl := (hlive _ hT).2 _ hin
    rw [ea]
    refine ⟨off_of_others hd' hP hl.2.1, ?_, canRead_rw (fun i hi => by
      obtain rfl : i = 0 := by omega
      rw [BitVec.add_zero]; exact hl.1)⟩
    have he := dEnt v hv
    unfold entB
    rw [List.getElem?_eq_getElem hv]
    revert he
    cases p.slots[v] with
    | none => intro he; exact he
    | some x => intro he; exact he.2.2

end Q796

end
end

section
section
/-!
# q796: the specification side of `taglen:`
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

/-- After `Pre p n lit` (a literal without `0` of length `n`), the token starts with `lit`. -/
theorem tokStr_pre {p : DrvArgs} {n : Nat} {lit : Bytes} (hl : lit.length = n) (h0 : (0#8 : BitVec 8) ∉ lit)
    (hpre : (tokStr p ++ [0#8]).take n = (lit ++ [0#8]).take n) : ∃ r, tokStr p = lit ++ r := by
  have en : (lit ++ [0#8]).take n = lit := by rw [List.take_append_of_le_length (by omega), ← hl, List.take_length]
  rw [en] at hpre
  rcases Nat.lt_or_ge (tokStr p).length n with hlt | hge
  · exfalso
    rw [List.take_append, List.take_of_length_le (by omega)] at hpre
    obtain ⟨m, hm⟩ : ∃ m, n - (tokStr p).length = m + 1 := ⟨n - (tokStr p).length - 1, by omega⟩
    rw [hm] at hpre
    apply h0
    rw [← hpre]; simp
  · rw [List.take_append_of_le_length hge] at hpre
    exact ⟨(tokStr p).drop n, by rw [← hpre, List.take_append_drop]⟩

end Q796

end
end

section
section
/-!
# q796: `status` (`0x10036bc`) called from `main` inside a token

```
10036bc sub  sp, sp, #0x30          10036e8 mov  x1, x19
10036c0 stp  x29, x30, [sp, #0x10]  10036ec mov  x2, x20
10036c4 add  x29, sp, #0x10         10036f0 bl   write
10036c8 cmp  w0, #0x0               10036f4 cmp  x0, #0x0
10036cc stp  x20, x19, [sp, #0x20]  10036f8 add  x19, x19, x0
10036d0 sub  x19, x29, #0x4         10036fc sub  x20, x20, x0
10036d4 cset w8, ne                 1003700 b.gt 0x10036e0
10036d8 mov  w20, #0x1              1003704 mov  w0, wzr
10036dc sturb w8, [x29, #-0x4]      1003708 ldp  x20, x19, [sp, #0x20]
10036e0 mov  w0, #0x1               100370c ldp  x29, x30, [sp, #0x10]
10036e4 cbz  x20, 0x1003708         1003710 add  sp, sp, #0x30
                                    1003714 ret
```
`write(1, buf, 1)` returns 1 (`IoOk.write`), so the loop runs once and `status` returns 1.
This mirrors q788's `write_u64` (`Solutions/Q788/WriteU64.lean`, `Solutions/Q788/WriteCall.lean`).
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

end Q796

end
end

section
section
/-!
# q796: crossing a context-API call (`CtxOk`) from `main`

`secA p na`: the token's secrets with the first `na` argument registers public. `apiOf p na x`: a
context call's parameter on slot object `x` (callers override the shape fields with `{ · with … }`).
`apiPre_of`: `ApiPre` from `DrvMem`, the token's credits and the shape's own obligations.
`apiPost_facts`: after the call, as `errPost_facts` for the error queue: the token's frame, the
credits, `DrvMem` and the interpreter view at `errNext p w.1 w.2`, and `main`'s frame off `R`.
`apiSecOut_sub`: the call's secrets out are among the token's at the next parameter.
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

/-- A context object lies in its block, past the block's 8-byte size prefix. -/
theorem ctxObj_block {y : SlotPub} (hb : (ctxBlock y).1.toNat + (ctxBlock y).2 ≤ 2 ^ 48)
    {a : BitVec 64} (ha : CtxObj y.q a) :
    InRange (ctxBlock y).1 (ctxBlock y).2 a ∧ y.q.toNat ≤ a.toNat ∧
      (y.q - 8#64).toNat + 8 = y.q.toNat := by
  obtain ⟨hq, a1, a2⟩ := ha
  unfold ctxBlock at hb ⊢
  unfold InRange
  simp only at hb ⊢
  have hq8 : 8 ≤ y.q.toNat := by
    rcases Nat.lt_or_ge y.q.toNat 8 with hlt | hge
    · exfalso
      rw [BitVec.toNat_sub] at hb
      simp only [BitVec.toNat_ofNat] at hb
      have := y.q.isLt
      rw [Nat.mod_eq_of_lt (by omega)] at hb
      simp only [ctxSize] at hb
      omega
    · exact hge
  have he : (y.q - 8#64).toNat = y.q.toNat - 8 := by
    rw [BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat]
    have := y.q.isLt
    omega
  rw [he]
  refine ⟨⟨by omega, ?_⟩, a1, by omega⟩
  simp only [ctxSize] at a2 ⊢
  omega

/-- The size prefix of a context's block is not the context object. -/
theorem ctxBlock_pre {y : SlotPub} (hb : (ctxBlock y).1.toNat + (ctxBlock y).2 ≤ 2 ^ 48)
    {a : BitVec 64} (ha : InRange (y.q - 8#64) 8 a) : ¬ CtxObj y.q a := fun h => by
  obtain ⟨-, h1, h2⟩ := ctxObj_block hb h
  unfold InRange at ha
  omega

/-- Another live block's bytes are not the context object. -/
theorem ctxObj_other {L : Live}
    (hp : L.Pairwise (fun e f => ∀ a, InRange e.1 e.2 a → ¬ InRange f.1 f.2 a))
    {y : SlotPub} (hy : ctxBlock y ∈ L) (hb : (ctxBlock y).1.toNat + (ctxBlock y).2 ≤ 2 ^ 48)
    {e : BitVec 64 × Nat} (he : e ∈ L) (hne : e ≠ ctxBlock y) {a : BitVec 64}
    (ha : InRange e.1 e.2 a) : ¬ CtxObj y.q a := fun h =>
  live_disj hp he hy hne a ha (ctxObj_block hb h).1

/-- `drvMem_gen` when the call may also change the context object at `y.q`. -/
theorem drvMem_genCtx {prog : Program} (hH : HeapOk_v2 prog H) {s₀ s : State}
    (hd : DrvMem H E env p s₀) {y : SlotPub} (hy : y ∈ p.ctxs)
    (L' O' : Live) (b' n' t' : Nat) (Q' : List (BitVec 32))
    (hH' : H env L' p.R b' n' t' s) (hE' : E env O' Q' s)
    (hB' : DrvBlocks { p with L := L', b := b', n := n', t := t', O := O', Q := Q' })
    (hst : s.status = .Running) (hsp : s.sp = s₀.sp)
    (hpk : ∀ a, env.others a ∨ InImage a ∨ (InLive p.L a ∧ ¬ InLive p.O a) →
      s.mem.perm a = s₀.mem.perm a ∧ s.mem.vmMeta a = s₀.mem.vmMeta a)
    (hbo : ∀ a, env.others a → ¬ (MainFrame p a ∨ DrvScratch p a) → s.mem.read8 a = s₀.mem.read8 a)
    (hbi : ∀ a, KeptImg a → s.mem.read8 a = s₀.mem.read8 a)
    (hbl : ∀ a, InLive p.L a → ¬ InLive p.O a → ¬ CtxObj y.q a → s.mem.read8 a = s₀.mem.read8 a)
    (hfs : s.os.fs = s₀.os.fs) (htp : s.tpidrEl0 = s₀.tpidrEl0) :
    DrvMem H E env { p with L := L', b := b', n := n', t := t', O := O', Q := Q' } s := by
  obtain ⟨d1, d2, dH, dE, dB, dPre, dHk, dEnv, dSl, dNs, dCap, dLe, dC0, dEnt, dArgv, dAb, dPb,
    dIn, dOut, dReg, dAo, dDis, dExit, dAl, dLo, dHi⟩ := hd
  have hl := hH.live env p.L p.R p.b p.n p.t s₀ dH
  have hlive := hl.2
  have hyL := (dB.2.2.2.2.1 y hy).1
  have hyO := (dB.2.2.2.2.1 y hy).2
  have hyb := (hlive _ hyL).1
  have nLive : ∀ e ∈ p.L, e ∉ p.O → e ≠ ctxBlock y → ∀ a, InRange e.1 e.2 a →
      s.mem.read8 a = s₀.mem.read8 a :=
    fun e he hno hne a ha => hbl a ⟨e, he, ha⟩ (notInO dB hl.1 he hno ha)
      (ctxObj_other hl.1 hyL hyb he hne ha)
  have nPre : ∀ a, InRange (y.q - 8#64) 8 a → s.mem.read8 a = s₀.mem.read8 a := fun a ha => by
    have hin : InRange (ctxBlock y).1 (ctxBlock y).2 a := by
      unfold ctxBlock InRange at *; simp only at hyb ⊢; omega
    exact hbl a ⟨_, hyL, hin⟩ (notInO dB hl.1 hyL hyO hin) (ctxBlock_pre hyb ha)
  have rdI : ∀ a, InImage a → IsReadable s₀.mem a → IsReadable s.mem a := fun a hi h =>
    isReadable_of_pv (hpk a (Or.inr (Or.inl hi))).1 (hpk a (Or.inr (Or.inl hi))).2 h
  have rdO : ∀ a, env.others a → IsReadable s₀.mem a → IsReadable s.mem a := fun a hi h =>
    isReadable_of_pv (hpk a (Or.inl hi)).1 (hpk a (Or.inl hi)).2 h
  have rwI : ∀ a, InImage a → IsRw s₀.mem a → IsRw s.mem a := fun a hi h =>
    isRw_of_pv (hpk a (Or.inr (Or.inl hi))).1 (hpk a (Or.inr (Or.inl hi))).2 h
  have rwO : ∀ a, env.others a → IsRw s₀.mem a → IsRw s.mem a := fun a hi h =>
    isRw_of_pv (hpk a (Or.inl hi)).1 (hpk a (Or.inl hi)).2 h
  have hDis : ∀ a, ArgvMem p a → s.mem.read8 a = s₀.mem.read8 a := fun a ha =>
    hbo a (dAo a ha) (fun h => dDis a h ha)
  refine ⟨hst, hsp.trans d2, hH', hE', hB', ?_, ?_, ?_, ?_, ?_, ?_, dLe, dC0, ?_, ?_, dAb, dPb,
    hfs ▸ dIn, hfs ▸ dOut, fun a ha => ⟨(dReg a ha).1, rwO a (dReg a ha).1 (dReg a ha).2⟩, dAo,
    dDis, ?_, dAl, dLo, dHi⟩
  · -- the contexts' size prefixes
    intro x hx
    rw [← dPre x hx]
    obtain ⟨hL, hnO⟩ := dB.2.2.2.2.1 x hx
    have hb := (hlive _ hL).1
    by_cases hxy : ctxBlock x = ctxBlock y
    · have e : x.q - 8#64 = y.q - 8#64 := congrArg Prod.fst hxy
      rw [e]
      exact readLe_congr fun j hj => nPre _ (inRange_off _ _ _ hj
        (by simp only [ctxBlock] at hyb; omega))
    · exact readLe_congr fun j hj => nLive _ hL hnO hxy _ (inRange_off _ _ _
        (by simp [ctxBlock]; omega) (by simp only [ctxBlock] at hb ⊢; omega))
  · intro a ha
    exact ⟨rdI a (hooks_image ha) (dHk a ha).1, (hbi a (kept_in _ _ (by decide) a ha)).trans (dHk a ha).2⟩
  · exact ⟨htp.trans dEnv.1, fun a ha => rwI a (inWritableImage_inImage ha) (dEnv.2.1 a ha),
      fun a ha => (hbi a (kept_in vmlockAddr 8 (by decide) a ha)).trans (dEnv.2.2 a ha)⟩
  · rw [← dSl]; exact kept_le _ _ hbi (kept_range _ _ (by decide))
  · rw [← dNs]; exact kept_le _ _ hbi (kept_range _ _ (by decide))
  · rw [← dCap]; exact kept_le _ _ hbi (kept_range _ _ (by decide))
  · -- the table's entries
    intro j hj
    have hcap : p.cap ≠ 0 := by simp only at hj dLe ⊢; omega
    have hT : (p.tab, 16 * p.cap) ∈ p.L := (dB.2.2.2.1 (p.tab, 16 * p.cap)
      (by simp [DrvArgs.tableBlock, hcap])).1
    have hTO : (p.tab, 16 * p.cap) ∉ p.O := (dB.2.2.2.1 (p.tab, 16 * p.cap)
      (by simp [DrvArgs.tableBlock, hcap])).2
    have hTy : (p.tab, 16 * p.cap) ≠ ctxBlock y := fun h => by
      have := congrArg Prod.snd h
      simp only [ctxBlock, ctxSize] at this
      omega
    have hb := (hlive _ hT).1
    have tb : ∀ o, o < 16 → s.mem.read8 (p.tab + BitVec.ofNat 64 (16 * j + o)) =
        s₀.mem.read8 (p.tab + BitVec.ofNat 64 (16 * j + o)) := fun o ho =>
      nLive _ hT hTO hTy _ (inRange_off _ _ _ (by simp only at hb hj ⊢; omega)
        (by simp only at hb ⊢; omega))
    have h0 := dEnt j hj
    revert h0
    cases p.slots[j]'hj with
    | none => intro h0; show s.mem.read8 _ = _; rw [tb 9 (by omega)]; exact h0
    | some x =>
      rintro ⟨e1, e2, e3⟩
      refine ⟨?_, by rw [tb 8 (by omega)]; exact e2, by rw [tb 9 (by omega)]; exact e3⟩
      rw [← e1]
      refine readLe_congr fun i hi => ?_
      have := tb i (by omega)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  · -- the command line
    obtain ⟨a1, a2, a3⟩ := dArgv
    refine ⟨a1, fun j hj => ⟨?_, ?_⟩, fun a ha => rdO a (dAo a ha) (a3 a ha)⟩
    · dsimp only at hj ⊢
      rw [← (a2 j hj).1]
      refine readLe_congr fun i hi => hDis _ (Or.inl ?_)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_off _ _ _ (by omega) (by omega)
    · dsimp only at hj ⊢
      refine (readBytes_congr fun i hi => hDis _ (Or.inr ⟨j, hj, ?_⟩)).trans (a2 j hj).2
      exact inRange_off _ _ _ hi (by have := dPb j hj; omega)
  · -- the exit path's view
    obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12⟩ := dExit
    have il : ∀ (x : BitVec 64) (n : Nat), (∀ j, j < n → KeptImg (x + BitVec.ofNat 64 j)) →
        readLe s.mem x n = readLe s₀.mem x n := fun x n h => kept_le x n hbi h
    refine ⟨fun a ha => rdI a (exitBytes_image ha) (x1 a ha), fun a ha => rwI a ?_ (x2 a ha), ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · revert ha; unfold InImage InRange oflLockAddr; simp only [BitVec.toNat_ofNat]; omega
    · rw [il _ _ (kept_range _ _ (by decide)), il _ _ (kept_range _ _ (by decide))]; exact x3
    · rw [il _ _ (kept_range _ _ (by decide))]; exact x4
    · rw [il _ _ (kept_range _ _ (by decide))]; exact x5
    · rw [hbi _ ?_]
      · exact x6
      · exact kept_in (libcAddr + 3#64) 1 (by decide) _ ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
    · rw [il _ _ (kept_range _ _ (by decide))]; exact x7
    · rw [il _ _ (kept_range _ _ (by decide))]; exact x8
    · rw [il _ _ (kept_range _ _ (by decide))]; exact x9
    · rw [il _ _ (kept_range _ _ (by decide))]; exact x10
    · rw [il _ _ (kept_range _ _ (by decide)), il _ _ (kept_range _ _ (by decide))]; exact x11
    · rw [il _ _ (kept_range _ _ (by decide)), il _ _ (kept_range _ _ (by decide))]; exact x12

end Q796

end
end

section
section
/-!
# q796: `taglen:`'s success path from `0x1002908`

```
1002908 adrp x8, 0x1011000          100291c ldr  x0, [x8, x9]
100290c lsl  x9, x19, #4            1002920 bl   EVP_AEAD_CTX_tag_len
1002910 sub  x1, x29, #0x20         1002924 bl   status
1002914 ldr  x8, [x8, #0x8]         1002928 cbz  w0, 0x100296c
1002918 ldp  x3, x2, [x29, #-0x18]  100292c ldur x0, [x29, #-0x20]
                                    1002930 bl   write_u64
                                    1002934 cbz  w0, 0x100296c
                                    1002938 mov  w0, #0x1
                                    100293c b    0x1001bb0   (cbnz w0 → 0x1001c24)
```
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

theorem exec_lsl4 (s : State) (d n : BitVec 5) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.bitfield .W64 .UBFM (.gpr d) (.gpr n) 60 59) s
      = { s with regs := s.regs.write d (s.regs.read n <<< 4), pc := s.pc + 4#64 } := by
  simp [execInstPure, execBitfield, evalBitfield, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn] <;> rfl

theorem shl4' (v : Nat) (h : v < 2 ^ 59) : BitVec.ofNat 64 v <<< 4 = BitVec.ofNat 64 (16 * v) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : v < 2 ^ 64)]
  omega

/-- A live slot's object: non-null, in its live block outside the queue's. -/
theorem slot_obj {prog : Program} (hH : HeapOk_v2 prog H) {s : State} (hd : DrvMem H E env p s)
    {y : SlotPub} (hy : y ∈ p.ctxs) :
    y.q ≠ 0#64 ∧ ctxBlock y ∈ p.L ∧ ctxBlock y ∉ p.O ∧
      (ctxBlock y).1.toNat + (ctxBlock y).2 ≤ 2 ^ 48 ∧
      ∀ a, CtxObj y.q a → InRange (ctxBlock y).1 (ctxBlock y).2 a ∧ ¬ env.others a := by
  obtain ⟨-, -, dH, -, dB, -⟩ := hd
  obtain ⟨hL, hnO⟩ := dB.2.2.2.2.1 y hy
  have hl := hH.live env p.L p.R p.b p.n p.t s dH
  have hb : (ctxBlock y).1.toNat + (ctxBlock y).2 ≤ 2 ^ 48 := (hl.2 _ hL).1
  refine ⟨fun h0 => ?_, hL, hnO, hb, fun a ha => ?_⟩
  · unfold ctxBlock at hb
    rw [h0] at hb
    simp only [ctxSize] at hb
    have : ((0#64 : BitVec 64) - 8#64).toNat = 2 ^ 64 - 8 := by decide
    rw [this] at hb
    omega
  · have hin := (ctxObj_block hb ha).1
    exact ⟨hin, ((hl.2 _ hL).2 a hin).2.1⟩

end Q796

end
end

section
section
/-!
# q796: `taglen:` from its first instruction (`0x1002318`)

```
1002318 add  x8, x27, #6           ; the cursor, at the token's ':'
100231c sub  x0, x29, #8
1002320 mov  w1, wzr
1002324 stur x8, [x29, #-8]
1002328 bl   slot_field
100232c stur xzr, [x29, #-0x20]
1002330 tbnz x0, #63, 0x100236c
1002334 mov  x19, x0
1002338 sub  x0, x29, #8           ; field(&cursor, &in, SIZE_MAX)
100233c sub  x1, x29, #0x10
1002340 mov  x2, #-1
1002344 bl   field
1002348 cbz  w0, 0x1001bb0
100234c sub  x0, x29, #8           ; field(&cursor, &extra_in, SIZE_MAX)
1002350 sub  x1, x29, #0x18
1002354 mov  x2, #-1
1002358 bl   field
100235c cbz  w0, 0x1001bb0
1002360 ldur x8, [x29, #-8]
1002364 ldrb w8, [x8]
1002368 cbz  w8, 0x1002908         ; the success path (`tag_tail`)
100236c mov  w0, wzr
1002370 b    0x1001bb0
```
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

theorem entB_one {v : Nat} (h : entB p v = 1#8) : ∃ y, p.slots[v]? = some (some y) ∧ y.zeroed = false := by
  unfold entB at h
  split at h
  · rename_i y hy
    refine ⟨y, hy, ?_⟩
    cases hz : y.zeroed
    · rfl
    · rw [hz] at h; exact absurd h (by decide)
  · exact absurd h (by decide)

end Q796

end
end

section
section
/-!
# q804 `new:`: the key length's digit loop (`0x10019b0`-`0x10019dc`)

```
10019b0 and   w12, w10, #0xf
10019b4 sub   x8, x21, x12          ; x21 = 2^40 (MAXLEN)
10019b8 umulh x8, x8, x22           ; x22 = 0x199999999999999a
10019bc cmp   x28, x8
10019c0 b.hi  1002948               ; overflow: malformed
10019c4 madd  x28, x28, x20, x12    ; x20 = 10
10019c8 ldrb  w10, [x9], #1
10019cc mov   x8, x11
10019d0 sub   w11, w10, #0x30
10019d4 cmp   w11, #0xa
10019d8 add   x11, x8, #1
10019dc b.lo  10019b0
```
A port of q796's `sf_loop` (as q804 `Slotop.sl_loop`): the value in `x28`, the byte in `x10`, the
cursor `x9` post-indexed, and `x11` = the cursor + 3 (`x8` at the exit).
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem exec_ldrbPost (s : State) (d n : BitVec 5) (off : BitVec 64) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hr : s.mem.canRead (s.regs.read n) 1 = true) :
    execInstPure (.ldr .W32 .B8 false (.gpr d) (.PostIndex (.gpr n) off)) s
      = { s with regs := (s.regs.write n (s.regs.read n + off)).write d ((s.mem.read8 (s.regs.read n)).zeroExtend 64), pc := s.pc + 4#64 } := by
  simp [execInstPure, execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    evalAddrMode, CpuState.readReg64, MemWidth.bytes, hr, Mem.readSized, CpuState.writeReg,
    CpuState.writeReg64, CpuState.advancePC, hd, hn]

end Q804.New

end
end

section
section
/-!
# q804 `new:`: the tag length's digit loop (`0x10019fc`-`0x1001a24`)

```
10019fc and   w10, w9, #0xf
1001a00 sub   x9, x21, x10
1001a04 umulh x9, x9, x22
1001a08 cmp   x26, x9
1001a0c b.hi  1002948
1001a10 madd  x26, x26, x20, x10
1001a14 ldurb w9, [x8, #-1]
1001a18 add   x8, x8, #1
1001a1c sub   w10, w9, #0x30
1001a20 cmp   w10, #0xa
1001a24 b.lo  10019fc
```
The value in `x26`, the byte in `x9`, `x8` = its address + 2.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

end Q804.New

end
end

section
section
/-!
# q804 `new:`: the specification side of `new:`/`init:`/`initd:`
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

end Q804.New

end
end

section
section
/-!
# q804 `new:`: instruction lemmas for the parse (`csinc`, `csel`)
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

end Q804.New

end
end

section
section
/-!
# q804 `new:`: the kind and the keyword's end (`0x100190c`-`0x1001948`)

```
100190c ldrb w8, [x27]          ; t[0]
1001910 mov  x26, x24           ; the loop index
1001914 cmp  w8, #'n' ; b.ne 1001924
100191c mov  w19, wzr ; b 1001934                       ; new: kind 0
1001924 ldrb w8, [x27, #4] ; cmp w8, #'d' ; mov w8, #1
1001930 cinc w19, w8, eq                                 ; init: 1, initd: 2
1001934 cmp w19, #1 ; mov w8, #4 ; mov w9, #3 ; cinc x8, x8, eq
1001944 cmp w19, #0 ; csel x23, x9, x8, eq              ; x23 = kind + 3
```
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}
  {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

end Q804.New

end
end

section
section
/-!
# q804 `new:`: a leaf call from `main` with the token's own secrets (`x0` may be secret)

`Q788.treach_leaf` with `pp.sec = drvSec p false` instead of `secX0 p`: no need for `x0` to agree
before the call (it is dead before `EVP_aead_*`).
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

end Q804.New

end
end

section
section
/-!
# q804 `new:`: the AEAD letter and the key length's first digit (`0x100194c`-`0x10019ac`)

```
100194c add  x24, x27, x23 ; ldrb w8, [x24] ; cmp w8, #':' ; b.ne 1002948
100195c ldrb w8, [x24, #1] ; cmp w8, #'x' ; b.eq 1001978
1001968 cmp  w8, #'c' ; b.ne 1002948 ; bl EVP_aead_chacha20_poly1305 ; b 100197c
1001978 bl   EVP_aead_xchacha20_poly1305
100197c cbz  x0, 1002948
1001980 ldrb w8, [x24, #2] ; cmp w8, #':' ; b.ne 1002948
100198c ldrb w10, [x24, #3] ; sub w8, w10, #0x3a ; cmn w8, #10 ; b.lo 1002948
100199c add  x8, x27, x23 ; mov x28, xzr ; mov x13, x26 ; add x9, x8, #4 ; add x11, x8, #7
```
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}
  {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

end Q804.New

end
end

section
section
/-!
# q804 `new:`: between the digit loops (`0x10019e0`) and after them (`0x1001a28`-`0x1001a98`)

```
10019e0 cmp  w10, #':' ; b.ne 1002948
10019e8 ldrb w9, [x9] ; sub w10, w9, #0x3a ; cmn w10, #10 ; b.lo 1002948 ; mov x26, xzr
1001a28 mov  x27, x0 ; cmp w9, #':' ; mov w0, #2 ; b.hi 100294c
1001a38 mov  w10, #1 ; mov x11, #1 ; lsl x10, x10, x9 ; movk x11, ... ; tst x10, x11 ; b.eq 100294c
1001a54 cmp  w19, #2 ; b.ne 1001a94
1001a5c cmp  w9, #':' ; b.ne 100294c ; ldurb w9, [x8, #-1] ; cmp w9, #'s' ; b.eq 1001a78
1001a70 cmp  w9, #'o' ; b.ne 100294c
1001a78 cmp  w9, #'s' ; ldrb w9, [x8] ; cset w10, eq ; b 1001a98
1001a94 mov  w10, wzr
1001a98 cbnz w9, 100294c
```
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}
  {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

end Q804.New

end
end

section
section
/-!
# q804 `new:`: the end of the token (`0x1001a28`-`0x1001a98`), see `NewParseC`
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}
  {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

end Q804.New

end
end

section
section
/-!
# q804 `new:`: the whole parse (`0x100190c` to `0x1001a9c`)

`new_parse`: from the command's entry, either the malformed exit (any parse failure) or the state at
`0x1001a9c` (`PAt`) with the kind in `x19`, the AEAD in `x27`, the key length in `x28`, the tag
length in `x26`, the direction in `x10`, the loop index in `x13`, and `parseTok` of the token.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

theorem tb_pre {lit r : Bytes} (h : tokStr p = lit ++ r) (j : Nat) (hj : j < lit.length) :
    tb p j = lit.getD j 0#8 := by
  unfold tb
  rw [h, List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_left hj,
    List.getD_eq_getElem?_getD]

end Q804.New

end
end

section
section
/-!
# q804 `new:`: lockstep execution with an arbitrary secret set (`XI`)

`CallInv` fixes the secrets to the token's (`drvSec p false`). Once `secret` has read a key into
a fresh heap block, that block is secret too, and `CallInv` no longer holds. `XI S U` is the part
of `CallInv` that execution needs, for any secret set `S`: both runs good, image loaded, in the
shared environment, low-equivalent for `S`. Memory and operating-system facts are tracked by hand.

- `xi_regs`, `xstepR`: an effect-free instruction (registers, `sp`, `pc`, flags);
- `xi_mem`: any memory update keeping permissions, the protected image bytes, and public bytes;
- `xi_store64`, `xi_store8`, `xi_store32`: stores;
- `xstepLdr`: a load.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- The lockstep invariant for a secret set `S`. -/
structure XI (S : Secrets) (U : Bool → State) : Prop where
  good : Good U
  il : ∀ b, ImageLoaded (U b)
  envok : ∀ b, EnvOk (U b)
  low : LowEq S (U false) (U true)

/-- `S` holds every place a call may leave secret (`Secrets.afterCall`). -/
structure AfterClosed (S : Secrets) : Prop where
  regs : ∀ i : BitVec 5, i.toNat ≤ 18 → S.regs i
  vlo : ∀ i : BitVec 5, ¬ (8 ≤ i.toNat ∧ i.toNat ≤ 15) → S.vlo i
  vhi : ∀ i, S.vhi i
  flags : S.flags

theorem afterClosed_drvSec (p : DrvArgs) : AfterClosed (drvSec p false) :=
  ⟨fun i h => by simp [drvSec]; omega, fun i h => h, fun _ => trivial, trivial⟩

/-- `S` with the memory `M` secret too. -/
def addMem (S : Secrets) (M : BitVec 64 → Prop) : Secrets :=
  { S with mem := fun a => S.mem a ∨ M a }

theorem afterClosed_addMem {S : Secrets} (h : AfterClosed S) (M : BitVec 64 → Prop) :
    AfterClosed (addMem S M) := ⟨h.regs, h.vlo, h.vhi, h.flags⟩

theorem xi_mono {S S' : Secrets} {U : Bool → State} (h : XI S U) (hs : S.Sub S') : XI S' U :=
  ⟨h.good, h.il, h.envok, lowEq_mono hs h.low⟩

/-! ## Registers -/

theorem xi_regs {S : Secrets} {T : Bool → State} (h : XI S T) (Rf : Bool → RegFile)
    (spv pc' : BitVec 64) (ps : Bool → PState)
    (hpub : ∀ i : BitVec 5, ¬ S.regs i → (Rf false).read i = (Rf true).read i)
    (hfl : ¬ S.flags → ps false = ps true) :
    XI S (fun b => { T b with regs := Rf b, sp := spv, pc := pc', pstate := ps b }) := by
  obtain ⟨g, il, en, low⟩ := h
  obtain ⟨_, l2, l3, _, l5, l6, l7, _, _, l10, l11, l12, l13, l14, l15⟩ := low
  exact ⟨fun b => g b, il, en, ⟨hpub, l2, l3, hfl, l5, l6, l7, rfl, rfl, l10, l11, l12, l13, l14, l15⟩⟩

/-- One effect-free instruction under `XI` (registers, stack pointer, `pc`, flags). -/
theorem xstepR {S : Secrets} {T : Bool → State}
    (htl : TokLike St) (o : Nat) (i : Instr) (Rf : Bool → RegFile) (spv pc' : BitVec 64)
    (ps : Bool → PState)
    (hdec : decode (word o) = some i) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hi : i ≠ .system false 0#16) (hcov : isDitCovered i = true)
    (hbase : ∀ s s' : State, instEffectsBase s s' i = [])
    (hnl : BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue)
    (hX : XI S T) (hpc : ∀ b, (T b).pc = BitVec.ofNat 64 (0x1001000 + o))
    (hx : ∀ b, execInstPure i (T b) = { T b with regs := Rf b, sp := spv, pc := pc', pstate := ps b })
    (hpub : ∀ i : BitVec 5, ¬ S.regs i → (Rf false).read i = (Rf true).read i)
    (hfl : ¬ S.flags → ps false = ps true)
    (h : XI S (fun b => { T b with regs := Rf b, sp := spv, pc := pc', pstate := ps b }) →
      TReach k St (fun b => { T b with regs := Rf b, sp := spv, pc := pc', pstate := ps b }) Q) :
    TReach k St T Q :=
  tstepA _ o i (fun b _ => { T b with regs := Rf b, sp := spv, pc := pc', pstate := ps b }) hdec rfl
    ho h4 hi hcov hbase hX.good hpc
    (fun b => not_stop htl (hX.good b).2.1 (by rw [hpc b]; exact hnl.1) (by rw [hpc b]; exact hnl.2))
    hx (h (xi_regs hX Rf spv pc' ps hpub hfl))

/-- `xstepR` when the instruction keeps `sp` and the flags. -/
theorem xstepR' {S : Secrets} {T : Bool → State}
    (htl : TokLike St) (o : Nat) (i : Instr) (Rf : Bool → RegFile) (pc' : BitVec 64)
    (hdec : decode (word o) = some i) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hi : i ≠ .system false 0#16) (hcov : isDitCovered i = true)
    (hbase : ∀ s s' : State, instEffectsBase s s' i = [])
    (hnl : BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue)
    (hX : XI S T) (hpc : ∀ b, (T b).pc = BitVec.ofNat 64 (0x1001000 + o))
    (hx : ∀ b, execInstPure i (T b) = { T b with regs := Rf b, pc := pc' })
    (hpub : ∀ i : BitVec 5, ¬ S.regs i → (Rf false).read i = (Rf true).read i)
    (h : XI S (fun b => { T b with regs := Rf b, pc := pc' }) →
      TReach k St (fun b => { T b with regs := Rf b, pc := pc' }) Q) :
    TReach k St T Q := by
  have hsp : ∀ b, (T b).sp = (T false).sp := fun b => by
    cases b
    · rfl
    · exact hX.low.2.2.2.2.2.2.2.1.symm
  have e : ∀ b, ({ T b with regs := Rf b, pc := pc' } : State) =
      { T b with regs := Rf b, sp := (T false).sp, pc := pc', pstate := (T b).pstate } := fun b => by
    rw [← hsp b]
  refine xstepR htl o i Rf (T false).sp pc' (fun b => (T b).pstate) hdec ho h4 hi hcov hbase hnl hX
    hpc (fun b => by rw [hx b, e b]) hpub (fun hf => hX.low.2.2.2.1 hf) ?_
  intro hX'
  have ee : (fun b => ({ T b with regs := Rf b, sp := (T false).sp, pc := pc', pstate := (T b).pstate } : State))
      = (fun b => ({ T b with regs := Rf b, pc := pc' } : State)) := funext fun b => (e b).symm
  rw [ee] at hX' ⊢
  exact h hX'

/-! ## Memory -/

/-- Image bytes no store of the driver touches: those not read-write, the GOT, `vmlock`. -/
def Prot (m : Memory) (a : BitVec 64) : Prop :=
  ¬ IsRw m a ∨ InGot a ∨ InVmlock a

theorem xi_mem {S : Secrets} {T : Bool → State} (h : XI S T) (m' : Bool → Memory) (pc' : BitVec 64)
    (hpv : ∀ b x, (m' b).perm x = (T b).mem.perm x ∧ (m' b).vmMeta x = (T b).mem.vmMeta x)
    (hprot : ∀ b x, Prot (T b).mem x → (m' b).read8 x = (T b).mem.read8 x)
    (hlow : ∀ a, ¬ S.mem a → (m' false).read8 a = (m' true).read8 a) :
    XI S (fun b => { T b with mem := m' b, pc := pc' }) := by
  obtain ⟨g, il, en, low⟩ := h
  have notRw : ∀ b x (pm : Perm), (T b).mem.perm x = some pm → pm ≠ Perm.rw → ¬ IsRw (T b).mem x :=
    fun b x pm hp hne hrw => hne (Option.some.inj (hp.symm.trans hrw.1))
  refine ⟨fun b => ⟨fun i hi => ?_, (g b).2.1, (g b).2.2⟩, fun b => ?_, fun b => ?_, ?_⟩
  · obtain ⟨c1, c2⟩ := (g b).1 i hi
    refine ⟨(hpv b _).1.trans c1, ?_⟩
    rw [hprot b _ (Or.inl (notRw b _ _ c1 (by decide)))]
    exact c2
  · obtain ⟨h1, h2⟩ := il b
    refine ⟨fun r hr hf i hi => ?_, fun i hi => ?_⟩
    · obtain ⟨a1, a2, a3⟩ := h1 r hr hf i hi
      have hne : r.perm ≠ Perm.rw := fun e => by rw [e] at hf; revert hf; decide
      refine ⟨(hpv b _).1.trans a1, ?_, ?_⟩
      · rw [metaReadable_of_pv (hpv b _).1 (hpv b _).2]; exact a2
      · rw [hprot b _ (Or.inl (notRw b _ _ a1 hne))]; exact a3
    · obtain ⟨a1, a2, a3⟩ := h2 i hi
      have hin : InGot (gotAddr + BitVec.ofNat 64 i) := by
        unfold InGot gotAddr
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        simp only [gotLen] at hi ⊢
        omega
      refine ⟨(hpv b _).1.trans a1, ?_, ?_⟩
      · rw [metaReadable_of_pv (hpv b _).1 (hpv b _).2]; exact a2
      · rw [hprot b _ (Or.inr (Or.inl hin))]; exact a3
  · obtain ⟨e1, e2, e3⟩ := en b
    exact ⟨e1, fun a ha => isRw_of_pv (hpv b a).1 (hpv b a).2 (e2 a ha),
      fun a ha => (hprot b a (Or.inr (Or.inr ha))).trans (e3 a ha)⟩
  · obtain ⟨l1, l2, l3, l4, l5, l6, _, l8, _, l10, l11, l12, l13, l14, l15⟩ := low
    exact ⟨l1, l2, l3, l4, fun a => by rw [(hpv false a).1, (hpv true a).1]; exact l5 a,
      fun a => by rw [(hpv false a).2, (hpv true a).2]; exact l6 a, hlow, l8, rfl, l10, l11, l12,
      l13, l14, l15⟩

/-- The bytes `[ea, ea + n)` are read-write and off the GOT and `vmlock`. -/
def StoreOk (m : Memory) (ea : BitVec 64) (n : Nat) : Prop :=
  RwN m ea n ∧ ∀ i, i < n → ¬ InGot (ea + BitVec.ofNat 64 i) ∧ ¬ InVmlock (ea + BitVec.ofNat 64 i)

theorem storeOk_of_off {m : Memory} {ea : BitVec 64} {n : Nat} (hw : RwN m ea n)
    (hni : ∀ i, i < n → ¬ InImage (ea + BitVec.ofNat 64 i)) : StoreOk m ea n := by
  refine ⟨hw, fun i hi => ⟨fun h => hni i hi ?_, fun h => hni i hi ?_⟩⟩
  · unfold InGot gotAddr at h; unfold InImage InRange
    simp only [BitVec.toNat_ofNat, gotLen] at h ⊢; omega
  · unfold InVmlock InRange vmlockAddr at h; unfold InImage InRange
    simp only [BitVec.toNat_ofNat] at h ⊢; omega

/-- A protected byte is not one of the stored bytes. -/
theorem prot_ne {m : Memory} {ea : BitVec 64} {n : Nat} (h : StoreOk m ea n) {x : BitVec 64}
    (hx : Prot m x) : ∀ i, i < n → x ≠ ea + BitVec.ofNat 64 i := by
  intro i hi e
  subst e
  rcases hx with h1 | h1 | h1
  · exact h1 (h.1 i hi)
  · exact (h.2 i hi).1 h1
  · exact (h.2 i hi).2 h1

theorem xi_store64 {S : Secrets} {T : Bool → State} (h : XI S T) (ea : BitVec 64) (v : Bool → BitVec 64)
    (pc' : BitVec 64) (hw : ∀ b, StoreOk (T b).mem ea 8)
    (hv : v false = v true ∨ ∀ i, i < 8 → S.mem (ea + BitVec.ofNat 64 i)) :
    XI S (fun b => { T b with mem := (T b).mem.write64 ea (v b), pc := pc' }) := by
  refine xi_mem h _ pc' (fun b x => write64_pv (v b) (hw b).1 x) (fun b x hx => ?_) (fun a ha => ?_)
  · exact read8_write64_off _ _ _ _ (off_of_ne (prot_ne (hw b) hx))
  · rcases hv with hv | hs
    · rw [hv]; exact read8_write64_congr _ _ _ (h.low.2.2.2.2.2.2.1 a ha)
    · have hoff : Off a ea 8 := off_of_ne fun i hi e => ha (e ▸ hs i hi)
      rw [read8_write64_off _ _ _ _ hoff, read8_write64_off _ _ _ _ hoff]
      exact h.low.2.2.2.2.2.2.1 a ha

theorem xi_store8 {S : Secrets} {T : Bool → State} (h : XI S T) (ea : BitVec 64) (v : Bool → BitVec 8)
    (pc' : BitVec 64) (hw : ∀ b, StoreOk (T b).mem ea 1)
    (hv : v false = v true ∨ S.mem ea) :
    XI S (fun b => { T b with mem := (T b).mem.write8 ea (v b), pc := pc' }) := by
  have hw1 : ∀ b, IsRw (T b).mem ea := fun b => by
    have := (hw b).1 0 (by omega); simpa using this
  refine xi_mem h _ pc' (fun b x => write8_pv (v b) (hw1 b) x) (fun b x hx => ?_) (fun a ha => ?_)
  · have hne : x ≠ ea := by
      have := prot_ne (hw b) hx 0 (by omega); simpa using this
    rw [read8_write8, if_neg hne]
  · rcases hv with hv | hs
    · rw [hv]; exact read8_write8_congr _ _ _ (h.low.2.2.2.2.2.2.1 a ha)
    · have hne : a ≠ ea := fun e => ha (e ▸ hs)
      rw [read8_write8, if_neg hne, read8_write8, if_neg hne]
      exact h.low.2.2.2.2.2.2.1 a ha

end Q804.New

namespace Q804.New

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- A doubleword store under `XI`. -/
theorem xstepStr {S : Secrets} {T : Bool → State} (htl : TokLike St) (o : Nat) (sz : MemWidth)
    (rt : Reg) (addr : AddrMode) (ea : BitVec 64) (v : Bool → BitVec 64)
    (hdec : decode (word o) = some (.str sz rt addr)) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hnl : BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue)
    (hX : XI S T) (hpc : ∀ b, (T b).pc = BitVec.ofNat 64 (0x1001000 + o))
    (hal : ∀ b, checkAddrSPAligned (T b) addr = true)
    (hea : ∀ b, evalAddrMode (T b) addr = (ea, none))
    (hw : ∀ b, RwN (T b).mem ea sz.bytes)
    (hv : ∀ b, (T b).readReg64 rt = v b)
    (h : TReach k St (fun b => { T b with mem := (T b).mem.writeSized sz ea (v b), pc := BitVec.ofNat 64 (0x1001000 + o) + 4#64 }) Q) :
    TReach k St T Q :=
  tstepStr _ o sz rt addr ea v hdec rfl ho h4 hX.good hpc
    (fun b => not_stop htl (hX.good b).2.1 (by rw [hpc b]; exact hnl.1) (by rw [hpc b]; exact hnl.2))
    hal hea hw hv h

end Q804.New

end
end

section
section
/-!
# q804 `new:`: instruction lemmas (`stp`/`ldp` with write-back, `csel`, `csinc`, `cmp` immediate)
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

/-- `csinc xd, xn, xzr, c`. -/
theorem exec_csincz (s : State) (d n : BitVec 5) (c : CondCode) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.condSelect .W64 .CSINC (.gpr d) (.gpr n) .xzr c) s
      = { s with regs := s.regs.write d (if ConditionHolds c s.pstate then s.regs.read n else 1#64),
                 pc := s.pc + 4#64 } := by
  by_cases hc : ConditionHolds c s.pstate = true <;>
  simp [execInstPure, execCondSelect, CpuState.readReg, CpuState.readReg64, CpuState.writeReg,
    CpuState.writeReg64, CpuState.advancePC, hd, hn, hc]

/-- `cmp xn, #imm`. -/
theorem exec_cmpi (s : State) (n : BitVec 5) (imm : BitVec 12) (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .SUBS .xzr (.gpr n) imm false) s
      = { s with pstate := cmp64 (s.regs.read n) (imm.zeroExtend 64), pc := s.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hn, cmp64, CpuState.setPState]

/-- `GT` after `cmp x, #0` for `x < 2^63`: `x > 0`. -/
theorem cond_gt0 (x : BitVec 64) (hx : x.toNat < 2 ^ 63) :
    ConditionHolds .GT (cmp64 x 0#64) = decide (0 < x.toNat) := by
  have hz : (cmp64 x 0#64).z = decide (x = 0#64) := cmp64_z x 0#64
  have hn : (cmp64 x 0#64).n = false := by
    simp only [cmp64, AddWithCarry64, BitVec.msb_eq_decide]
    simp only [BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_not, BitVec.toNat_setWidth, if_true]
    simp only [decide_eq_false_iff_not, Nat.not_le]
    omega
  have hv : (cmp64 x 0#64).v = false := by
    simp only [cmp64, AddWithCarry64, BitVec.msb_eq_decide]
    simp only [BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_not, BitVec.toNat_setWidth, if_true, BitVec.toNat_signExtend]
    have h1 : (~~~0#64 : BitVec 64).msb = true := by decide
    have h2 : x.msb = false := by
      rw [BitVec.msb_eq_decide]; simp only [decide_eq_false_iff_not, Nat.not_le]; omega
    rw [h1, h2]
    simp only [if_true, Bool.false_eq_true, if_false, Nat.add_zero]
    rw [bne_eq_false_iff_eq]
    congr 1
    simp only [eq_iff_iff]
    omega
  show (!(cmp64 x 0#64).z && ((cmp64 x 0#64).n == (cmp64 x 0#64).v)) = _
  rw [hz, hn, hv]
  by_cases h : x = 0#64
  · subst h; decide
  · have : 0 < x.toNat := by
      rcases Nat.eq_zero_or_pos x.toNat with h0 | h0
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h0)) h
      · exact h0
    simp [h, this]

end Q804.New

end
end

section
section
/-!
# q804 `new:`: crossing a `CtCall` contract under `XI`, and `OPENSSL_malloc`

`xcall` crosses any callee contract from a pair under `XI S` (the caller's secrets `S`), giving
the callee's postcondition and the low-equivalence for its output secrets. `xi_after` rebuilds
`XI` after the call. `xcall_malloc` is `OPENSSL_malloc` (`OsslOk.malloc`).
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- A call under `XI` (any `CtCall` contract). -/
theorem xcall {entry : BitVec 64} {P : Type} {Pre : P → State → Prop} {secIn : P → Secrets}
    {secOut : P → State → State → Secrets} {Post : P → State → State → Prop}
    (hc : CtCall (kernelProgram k) entry Pre secIn secOut Post) (pp : P)
    (htl : TokLike St) {S : Secrets} {T : Bool → State} (hX : XI S T)
    (hpc : ∀ b, (T b).pc = entry) (hal : ∀ b, (T b).sp.toNat % 16 = 0) (r : BitVec 64)
    (hr30 : ∀ b, (T b).regs.read 30#5 = r) (hrs : r ∈ returnSites entry) (hne : r ≠ entry)
    (hpre : ∀ b, Pre pp (T b)) (hlow : LowEq (secIn pp) (T false) (T true))
    (h : ∀ U : Bool → State, (∀ b, CallStop (T b) (U b)) → (∀ b, ImageLoaded (U b)) →
      LowEq (secOut pp (T false) (U false)) (U false) (U true) →
      (∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit ∧ Post pp (T b) (U b)) →
      TReach k St U Q) :
    TReach k St T Q := by
  refine treach_call (Q := Q) hc pp hpc (fun b => (hX.good b).2.1) hX.il (fun b hc => ?_)
    (fun b => ⟨hX.envok b, (hX.good b).2.2, hal b,
      by show (T b).regs.read 30#5 ∈ _; rw [hr30 b]; exact hrs, hpre b⟩)
    hlow (fun b => mainStop_of_tokLike htl _ b) (fun _ U h1 h2 h3 h4 => h U h1 h2 h3 h4)
  rcases hc with ⟨-, hc, -⟩ | ht
  · rw [hpc b, show (T b).regs.read 30 = (T b).regs.read 30#5 from rfl, hr30 b] at hc
    exact hne hc.symm
  · rcases ht with ⟨c, hc⟩ | ⟨c, hc⟩ <;> rw [(hX.good b).2.1] at hc <;> cases hc

/-- `XI` after a call that returned (`AbiReturn`), for output secrets inside `S`. -/
theorem xi_after {S S' : Secrets} {T U : Bool → State} (hX : XI S T)
    (hil : ∀ b, ImageLoaded (U b)) (hlow : LowEq S' (U false) (U true)) (hs : S'.Sub S)
    (hk : ∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit) (hrun : ∀ b, (U b).status = .Running) :
    XI S U :=
  ⟨fun b => ⟨code_of_loaded (hil b), hrun b, by rw [(hk b).2]; exact (hX.good b).2.2⟩, hil,
    fun b => envOk_of_kept (hX.envok b) (hk b).1, lowEq_mono hs hlow⟩

/-- `S` with `x0` and `x30` public (an allocator call's input secrets). -/
def pub030 (S : Secrets) : Secrets :=
  { S with regs := fun i => S.regs i ∧ ¬ (i = 0#5 ∨ i = 30#5) }

theorem lowEq_pub030 {S : Secrets} {s₁ s₂ : State} (h : LowEq S s₁ s₂)
    (h0 : s₁.regs.read 0#5 = s₂.regs.read 0#5) (h30 : s₁.regs.read 30#5 = s₂.regs.read 30#5) :
    LowEq (pub030 S) s₁ s₂ :=
  lowEq_pubRegs (fun i => i = 0#5 ∨ i = 30#5)
    (fun i hi => by rcases hi with rfl | rfl <;> assumption) h

/-- The allocator's output secrets lie in `S` when `S` is `AfterClosed` and holds the stack. -/
theorem heapSecOut_sub {S : Secrets} (hcl : AfterClosed S) (p : HeapArgs) (s₀ : State)
    (hp : p.sec = pub030 S) (hstk : ∀ a, stackBelow p.stackLo s₀.sp a → S.mem a) :
    (heapSecOut p s₀).Sub S := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i _ => hcl.vhi i, fun _ => hcl.flags, fun a ha => ?_⟩
  · rcases hi with h | ⟨h, -⟩
    · rw [hp] at h; exact h.1
    · exact hcl.regs i h
  · rcases hi with h | h
    · rw [hp] at h; exact h
    · exact hcl.vlo i h
  · rcases ha with h | h
    · rw [hp] at h; exact h
    · exact hstk a h

/-- The allocator arguments for secrets `S`. -/
def mArgs (S : Secrets) (L : Live) (R b n t req : Nat) (lo : BitVec 64) : HeapArgs :=
  { sec := pub030 S, L := L, R := R, b := b, n := n, t := t, req := req, req2 := 0, idx := 0,
    stackLo := lo }

/-- `OPENSSL_malloc(req)` under `XI`. -/
theorem xcall_malloc {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    (hO : OsslOk (kernelProgram k) HInv) (htl : TokLike St) {S : Secrets} {T : Bool → State}
    (env : HeapEnv) (L : Live) (R bb nn tt req : Nat) (lo : BitVec 64)
    (hX : XI S T) (hcl : AfterClosed S)
    (hpc : ∀ b, (T b).pc = osslMallocAddr) (hal : ∀ b, (T b).sp.toNat % 16 = 0) (r : BitVec 64)
    (hr30 : ∀ b, (T b).regs.read 30#5 = r) (hrs : r ∈ returnSites osslMallocAddr)
    (hne : r ≠ osslMallocAddr)
    (h0 : ∀ b, (T b).regs.read 0#5 = BitVec.ofNat 64 req)
    (hinv : ∀ b, HInv env L R bb nn tt (T b))
    (hsecL : ∀ a, S.mem a → InLive L a ∨ env.others a)
    (hstk : ∀ b, StackOk lo osslStackNeed (T b)) (hstko : ∀ b a, stackBelow lo (T b).sp a → env.others a)
    (hstkS : ∀ a, stackBelow lo (T false).sp a → S.mem a)
    (hhooks : ∀ b, OsslHooksOff (T b)) (hhs : ∀ a, OsslHookBytes a → ¬ S.mem a)
    (hreq : req + 8 < 2 ^ 64 ∧ req + 8 ≤ R ∧ mallocPhysCost (req + 8) ≤ bb ∧
      mapCountCost (req + 8) ≤ nn ∧ mapByteCost (req + 8) ≤ tt)
    (h : ∀ U : Bool → State, XI S U →
      (∀ b, HeapCallPost env L lo (fun _ => False) (fun _ => False) (T b) (U b) ∧
        FreshBlock env.others L (U b).mem ((U b).regs.read 0 - 8#64) (req + 8) ∧
        readLe (U b).mem ((U b).regs.read 0 - 8#64) 8 = req ∧
        HInv env (L ++ [((U b).regs.read 0 - 8#64, req + 8)]) R (bb - mallocPhysCost (req + 8))
          (nn - mapCountCost (req + 8)) (tt - mapByteCost (req + 8)) (U b)) →
      (∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit) →
      (U false).regs.read 0#5 = (U true).regs.read 0#5 →
      TReach k St U Q) :
    TReach k St T Q := by
  let pp := mArgs S L R bb nn tt req lo
  have hlow : LowEq pp.sec (T false) (T true) :=
    lowEq_pub030 hX.low (by rw [h0, h0]) (by rw [hr30, hr30])
  refine xcall (hO.malloc env) pp htl hX hpc hal r hr30 hrs hne (fun b => ?_) hlow ?_
  · refine ⟨⟨⟨hinv b, hsecL, fun h => h.2 (Or.inl rfl), fun h => h.2 (Or.inr rfl), ?_, hstko b⟩,
      hhooks b, hhs, hstk b⟩, h0 b, hreq⟩
    obtain ⟨s1, s2, s3⟩ := hstk b
    exact ⟨by simp only [pp, mArgs, osslStackNeed, heapStackNeed] at s1 ⊢; omega, s2, s3⟩
  intro U hcs hil hlowU hpost
  have hsp0 : (T false).sp = (T true).sp := hX.low.2.2.2.2.2.2.2.1
  have hsub : (heapSecOut pp (T false)).Sub S := heapSecOut_sub hcl pp (T false) rfl hstkS
  have hrun : ∀ b, (U b).status = .Running := fun b => (hpost b).2.2.1.1.1
  have hX' : XI S U := xi_after hX hil hlowU hsub (fun b => ⟨(hpost b).1, (hpost b).2.1⟩) hrun
  have hx0 : (U false).regs.read 0#5 = (U true).regs.read 0#5 :=
    hlowU.1 0#5 (by
      rintro (h | ⟨-, h⟩)
      · exact h.2 (Or.inl rfl)
      · exact h rfl)
  exact h U hX' (fun b => (hpost b).2.2) (fun b => ⟨(hpost b).1, (hpost b).2.1⟩) hx0

end Q804.New

end
end

section
section
/-!
# q804: `secret(n, room)` (`0x100382c`), its prologue

```
100382c stp  x29, x30, [sp, #-48]!     1003844 mov  x29, sp
1003830 cmp  x0, x1                    1003848 cmp  x8, #1
1003834 stp  x20, x19, [sp, #32]       100384c csinc x0, x8, xzr, hi
1003838 mov  x19, x0                   1003850 bl   OPENSSL_malloc
100383c csel x8, x0, x1, hi
1003840 str  x21, [sp, #16]
```
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- `max n room`, as `cmp x0, x1; csel x8, x0, x1, hi` computes it. -/
def secMax (n room : BitVec 64) : BitVec 64 := if room.toNat < n.toNat then n else room

/-- The request `max(n, room, 1)` (`cmp x8, #1; csinc x0, x8, xzr, hi`). -/
def secReq (n room : BitVec 64) : BitVec 64 :=
  if 1 < (secMax n room).toNat then secMax n room else 1#64


/-! ## Small helpers -/

theorem treach_congr {U U' : Bool → State} (e : ∀ b, U b = U' b) (h : TReach k St U' Q) :
    TReach k St U Q := by
  have : U = U' := funext e
  subst this; exact h

theorem xi_congr {S : Secrets} {U U' : Bool → State} (e : ∀ b, U b = U' b) (h : XI S U) : XI S U' := by
  have : U = U' := funext e
  subst this; exact h

/-- Writing a register keeps the public registers equal when the value is public or the register
secret. -/
theorem pubw {S : Secrets} {R : Bool → RegFile}
    (hR : ∀ i : BitVec 5, ¬ S.regs i → (R false).read i = (R true).read i) (d : BitVec 5)
    (v : Bool → BitVec 64) (hv : ¬ S.regs d → v false = v true) :
    ∀ i : BitVec 5, ¬ S.regs i → ((R false).write d (v false)).read i = ((R true).write d (v true)).read i := by
  intro i hi
  rw [rd_write, rd_write]
  by_cases e : i = d
  · subst e; simp only [if_true]; exact hv hi
  · simp only [e, if_false]; exact hR i hi

end Q804.New

end
end

section
section
/-!
# q804: `secret(n, room)`'s read loop: the invariant `SecL` at `0x1003860`

`SecL … T0 u m n off d W`: run state `W` at the loop head of the `secret` call entered at `T0`,
having read `d` of `n` bytes into the `OPENSSL_malloc` block `u` of `m` bytes.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem frozen_image {a : BitVec 64} (h : FrozenStatic a) : InImage a := by
  simp only [FrozenStatic, InGot, InVmlock, InThreadDesc, InRange, InImage, gotAddr, gotLen,
    libcAddr, vmlockAddr, threadDescAddr, BitVec.toNat_ofNat] at *; omega

theorem envKept_trans {s₁ s₂ s₃ : State} (h1 : EnvKept s₁ s₂) (h2 : EnvKept s₂ s₃) : EnvKept s₁ s₃ :=
  ⟨h2.1.trans h1.1, fun a ha => ⟨(h2.2.1 a ha).1.trans (h1.2.1 a ha).1,
    (h2.2.1 a ha).2.trans (h1.2.1 a ha).2⟩, fun a ha => (h2.2.2 a ha).trans (h1.2.2 a ha)⟩

/-! ## `secret`'s request -/

/-! ## The prologue's memory -/

end Q804.New

end
end

section
section
/-!
# q804: the exit path's view (`ExitView`) survives a memory frame that misses its bytes
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

theorem exitBytes_facts {a : BitVec 64} (h : ExitBytes a) :
    InImage a ∧ ¬ HeapStatic a ∧ ¬ InErrno a := by
  simp only [ExitBytes, ExitStatics, InRange, InImage, HeapStatic, InErrno, finiBoundsAddr,
    oflHeadAddr, oflLockAddr, stdinUsedAddr, stdoutUsedAddr, stderrUsedAddr, stderrFileAddr,
    libcAddr, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr, errnoAddr, BitVec.toNat_ofNat,
    BitVec.toNat_add] at *
  omega

theorem readLe_keep {fp : BitVec 64 → Prop} {s s' : State} (hf : MemFrame fp s s')
    (hfp : ∀ a, ExitBytes a → ¬ fp a) (A : BitVec 64) (l : Nat)
    (hsub : ∀ j, j < l → ExitBytes (A + BitVec.ofNat 64 j)) :
    readLe s'.mem A l = readLe s.mem A l :=
  readLe_congr fun j hj => (hf _ (hfp _ (hsub j hj))).2.2

theorem exitView_frame {fp : BitVec 64 → Prop} {s s' : State} (hv : ExitView s) (hk : EnvKept s s')
    (hf : MemFrame fp s s') (hfp : ∀ a, ExitBytes a → ¬ fp a) : ExitView s' := by
  have hpv : ∀ a, ExitBytes a → s'.mem.perm a = s.mem.perm a ∧ s'.mem.vmMeta a = s.mem.vmMeta a :=
    fun a ha => hk.2.1 a (exitBytes_facts ha).1
  have rng : ∀ (A : BitVec 64) (l off len : Nat), A.toNat + off + len ≤ 2 ^ 64 → off + l ≤ len →
      (∀ a, InRange A len a → ExitBytes a) →
      ∀ j, j < l → ExitBytes (A + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
    intro A l off len h1 h2 h3 j hj
    apply h3
    unfold InRange
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have : off < 2 ^ 64 := by omega
    have : j < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt (a := off) (by omega), Nat.mod_eq_of_lt (a := j) (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have e0 : ∀ A : BitVec 64, A = A + BitVec.ofNat 64 0 := fun A => by simp
  have keep : ∀ (A : BitVec 64) (l off len : Nat), A.toNat + off + len ≤ 2 ^ 64 → off + l ≤ len →
      (∀ a, InRange A len a → ExitBytes a) →
      readLe s'.mem (A + BitVec.ofNat 64 off) l = readLe s.mem (A + BitVec.ofNat 64 off) l :=
    fun A l off len h1 h2 h3 => readLe_keep hf hfp _ l (rng A l off len h1 h2 h3)
  have fb : ∀ a, InRange finiBoundsAddr 16 a → ExitBytes a := fun a h => Or.inl (Or.inl h)
  have oh : ∀ a, InRange oflHeadAddr 8 a → ExitBytes a := fun a h => Or.inl (Or.inr (Or.inl h))
  have ol : ∀ a, InRange oflLockAddr 4 a → ExitBytes a := fun a h => Or.inl (Or.inr (Or.inr (Or.inl h)))
  have su : ∀ a, InRange stdinUsedAddr 8 a → ExitBytes a :=
    fun a h => Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
  have so : ∀ a, InRange stdoutUsedAddr 8 a → ExitBytes a :=
    fun a h => Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  have se : ∀ a, InRange stderrUsedAddr 8 a → ExitBytes a :=
    fun a h => Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  have sf : ∀ a, InRange stderrFileAddr 0xe8 a → ExitBytes a :=
    fun a h => Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12⟩ := hv
  refine ⟨fun a ha => isReadable_of_pv (hpv a ha).1 (hpv a ha).2 (v1 a ha),
    fun a ha => isRw_of_pv (hpv a (ol a ha)).1 (hpv a (ol a ha)).2 (v2 a ha), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · have a1 := keep finiBoundsAddr 8 0 16 (by decide) (by decide) fb
    have a2 := keep finiBoundsAddr 8 8 16 (by decide) (by decide) fb
    rw [← e0] at a1
    rw [a1, show finiBoundsAddr + 8#64 = finiBoundsAddr + BitVec.ofNat 64 8 from rfl, a2]; exact v3
  · have a1 := keep oflHeadAddr 8 0 8 (by decide) (by decide) oh
    rw [← e0] at a1; rw [a1]; exact v4
  · have a1 := keep oflLockAddr 4 0 4 (by decide) (by decide) ol
    rw [← e0] at a1; rw [a1]; exact v5
  · have hb : ExitBytes (libcAddr + 3#64) := Or.inr (by
      unfold InRange libcAddr; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    rw [(hf _ (hfp _ hb)).2.2]; exact v6
  · have a1 := keep stdinUsedAddr 8 0 8 (by decide) (by decide) su
    rw [← e0] at a1; rw [a1]; exact v7
  · have a1 := keep stdoutUsedAddr 8 0 8 (by decide) (by decide) so
    rw [← e0] at a1; rw [a1]; exact v8
  · have a1 := keep stderrUsedAddr 8 0 8 (by decide) (by decide) se
    rw [← e0] at a1; rw [a1]; exact v9
  · have a1 := keep stderrFileAddr 4 0x8c 0xe8 (by decide) (by decide) sf
    rw [show stderrFileAddr + 0x8c#64 = stderrFileAddr + BitVec.ofNat 64 0x8c from rfl, a1]; exact v10
  · have a1 := keep stderrFileAddr 8 8 0xe8 (by decide) (by decide) sf
    have a2 := keep stderrFileAddr 8 0x10 0xe8 (by decide) (by decide) sf
    rw [show stderrFileAddr + 0x8#64 = stderrFileAddr + BitVec.ofNat 64 8 from rfl,
      show stderrFileAddr + 0x10#64 = stderrFileAddr + BitVec.ofNat 64 0x10 from rfl, a1, a2]; exact v11
  · have a1 := keep stderrFileAddr 8 0x28 0xe8 (by decide) (by decide) sf
    have a2 := keep stderrFileAddr 8 0x38 0xe8 (by decide) (by decide) sf
    rw [show stderrFileAddr + 0x28#64 = stderrFileAddr + BitVec.ofNat 64 0x28 from rfl,
      show stderrFileAddr + 0x38#64 = stderrFileAddr + BitVec.ofNat 64 0x38 from rfl, a1, a2]; exact v12

end Q804.New

end
end

section
section
/-!
# q804: one `read` of `secret`'s loop (`0x1003860`–`0x1003870`, then `read(0, u + d, n - d)`)
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- `S` with the argument registers `x0`–`x2` and `x30` public (a `read`/`write` call's input). -/
def pubIo (S : Secrets) : Secrets :=
  { S with regs := fun i => S.regs i ∧ ¬ (i = 0#5 ∨ i = 1#5 ∨ i = 2#5 ∨ i = 30#5) }

theorem u_ge8 {u : BitVec 64} {m : Nat} (hne : u - 8#64 ≠ 0#64) (hu : (u - 8#64).toNat + (m + 8) ≤ 2 ^ 48) :
    8 ≤ u.toNat := by
  rcases Nat.lt_or_ge u.toNat 8 with h | h
  · exfalso
    rw [BitVec.toNat_sub] at hu; simp only [BitVec.toNat_ofNat] at hu
    rw [Nat.mod_eq_of_lt (by omega)] at hu; omega
  · exact h

end Q804.New

end
end

section
section
/-!
# q804: the rest of an iteration of `secret`'s loop (`0x1003874`–`0x1003880`), or `exit(2)`
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem readBytes_split (m : Memory) (a : BitVec 64) (d r : Nat) :
    readBytes m a (d + r) = readBytes m a d ++ readBytes m (a + BitVec.ofNat 64 d) r := by
  unfold readBytes
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  simp only [Function.comp]
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem take_drop_split (l : List (BitVec 8)) (off d r : Nat) :
    (l.drop off).take (d + r) = (l.drop off).take d ++ (l.drop (off + d)).take r := by
  rw [List.take_add, List.drop_drop]

theorem ofNat_sub_ofNat (a b : Nat) (hb : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (a := a) ha, Nat.mod_eq_of_lt (a := b) (by omega), Nat.mod_eq_of_lt (a := a - b) (by omega)]
  omega

end Q804.New

end
end

section
section
/-!
# q804: `secret(n, room)` as a call lemma (`treach_secret`)

The loop (`sec_loop`, by induction on the bytes left), the epilogue (`sec_epi`) and the whole call.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem xi_regs' {S : Secrets} {T : Bool → State} (h : XI S T) (Rf : Bool → RegFile) (pc' : BitVec 64)
    (hpub : ∀ i : BitVec 5, ¬ S.regs i → (Rf false).read i = (Rf true).read i) :
    XI S (fun b => { T b with regs := Rf b, pc := pc' }) := by
  obtain ⟨g, il, en, low⟩ := h
  obtain ⟨_, l2, l3, l4, l5, l6, l7, l8, _, l10, l11, l12, l13, l14, l15⟩ := low
  exact ⟨fun b => g b, il, en, ⟨hpub, l2, l3, l4, l5, l6, l7, l8, rfl, l10, l11, l12, l13, l14, l15⟩⟩

end Q804.New

end
end

section
section
/-!
# q804 `new:`: the state at `bl secret` (`0x1001b54`)

`SAt`: after the slot search (and the table's growth or the appended free slot), at the call of
`secret(K, 0)`. The driver's state holds at the intermediate parameter `p1` (table maybe moved and
grown, slots maybe `++ [none]`), the frame since the token's entry is the token's footprint, and
the credits for the two remaining requests (`oReq K`, `oReq 576`) are left.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

end Q804.New

end
end

section
section
/-!
# q804 `new:`: `DrvMem` at a new parameter whose globals and table are given (`drvMem_mk`)

q786's `drvMem_gen` with the globals, the table's entries, the blocks, the contexts' prefixes and
the standard streams supplied directly (the token rewrites the globals and the table, adds a
context and reads standard input); the rest (hooks, `EnvOk`, `argv`, the exit path's view, the
regions) carries over from a state where `DrvMem` held.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

end Q804.New

end
end

section
section
/-!
# q804 `new:`: the free-slot search loop (`0x1001ac0`-`0x1001ad8`)

```
1001ac0 ldrb w9, [x0, x8]        ; x8 = 16 j + 9: slot j's live byte
1001ac4 cbz  w9, 1001adc         ; free: found
1001ac8 add  x23, x23, #1
1001acc add  x8, x8, #16
1001ad0 cmp  x24, x23
1001ad4 b.ne 1001ac0
1001ad8 b    1001aec             ; none free
1001adc cmp  x23, x24
1001ae0 b.ne 1001b40             ; (found, j < nslots)
```
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

end Q804.New

end
end

section
section
/-!
# q804 `new:`: from the parsed state to the end of the free-slot search

```
1001a9c adrp x8, 0x1011000
1001aa0 mov  x23, xzr
1001aa4 stur x13, [x29, #-0x30]      ; the loop index (slot local)
1001aa8 ldr  x24, [x8, #0x10]        ; nslots
1001aac stur w10, [x29, #-0x40]      ; the direction
1001ab0 cbz  x24, 1001adc
1001ab4 adrp x8, 0x1011000
1001ab8 ldr  x0, [x8, #8]            ; slots
1001abc mov  w8, #9
  (the loop, `NewScan`)
1001adc cmp  x23, x24
1001ae0 b.ne 1001b40
1001ae4 adrp x8, 0x1011000
1001ae8 ldr  x0, [x8, #8]
```
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

end Q804.New

end
end

section
section
/-!
# q804 `new:`: `slot_pre`, from `PAt` (`0x1001a9c`) through the free-slot search

Either a free slot `j` (at `0x1001b40`) or none (at `0x1001aec`, `x0` = the table, `x23 = x24` =
the number of slots); the slot local (`sp + 0x70`) holds the loop index and `sp + 0x60` the
direction.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

end Q804.New

end
end

section
section
/-!
# q804 `new:`: `0x1001b40`-`0x1001b50`, the arguments of `secret(K, 0)`

```
1001b40 cmp   w19, #0
1001b44 mov   x0, x28                ; K
1001b48 mov   x1, xzr                ; room 0
1001b4c stur  x25, [x29, #-0x38]     ; argv saved (sp + 0x68)
1001b50 csinc w25, wzr, wzr, ne      ; heap = (kind == 0)
```
`BAt` is `SAt` at `0x1001b40` (before these five instructions).
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

end Q804.New

end
end

section
section
/-!
# q804 `new:`: helpers for the slot search, and the found case (`BAt` with `p1 = p`)
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

end Q804.New

end
end

section
section
/-!
# q804 `new:`: `DrvMem` after the appended free slot (`app_dm`)

From `DrvMem p` at `u0` (before the table's growth, if any) to `DrvMem p1` at `u'`, where `p1` has
the slots `p.slots ++ [none]`, the table at `p1.tab` (its first entries copied from the old table),
and the new entry's live byte zero.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

end Q804.New

end
end

section
section
/-!
# q804 `new:`: the appended free slot (`0x1001b28`-`0x1001b3c`)

```
1001b28 add  x9, x0, x24, lsl #4     ; the new entry
1001b2c add  x8, x24, #1
1001b30 adrp x10, 0x1011000
1001b34 mov  x23, x24                ; the slot: nslots
1001b38 str  x8, [x10, #0x10]        ; nslots + 1
1001b3c strb wzr, [x9, #9]           ; live = FREE
```
`GAt`: the state at `0x1001b28` (after the table's growth, if any), relative to a reference state
`U0` where `DrvMem p` held. `app_tail`: `GAt` to `BAt` with `p1` the grown parameter and the free
slot appended.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

end Q804.New

end
end

section
section
/-!
# q804 `new:`: `app_tail`, from `GAt` (`0x1001b28`) to `BAt` (`0x1001b40`)
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

end Q804.New

end
end

section
section
/-!
# q804 `new:`: the table's growth (`0x1001afc`-`0x1001b24`), to `GAt`

```
1001afc lsl  x8, x24, #1            ; ubfm x8, x24, #63, #62
1001b00 cmp  x24, #0
1001b04 mov  w9, #4
1001b08 csel x23, x9, x8, eq        ; nc = cap ? 2 * cap : 4
1001b0c lsl  x1, x23, #4            ; 16 * nc
1001b10 bl   realloc
1001b14 cbz  x0, 0x1002974          ; dead (a fresh block is not null)
1001b18 adrp x8, 0x1011000
1001b1c str  x0, [x8, #8]           ; slots
1001b20 adrp x8, 0x1011000
1001b24 str  x23, [x8, #0x18]       ; cap
```
`realloc` is `HeapOk_v2.realloc` of the table block (capacity `≠ 0`) or `HeapOk_v2.realloc_null`
(capacity `0`, table `NULL`). The allocator contract is used for the program actually run, so
`grow_path'` takes `HeapOk_v2 (kernelProgram k) H`.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-! ## Instructions -/

/-! ## `realloc` under `XI` -/

/-! ## Facts for the post-call part -/

end Q804.New

end
end

section
section
/-!
# q804 `new:`: no free slot (`0x1001aec`): the capacity test, and the append without growth

```
1001aec adrp x8, 0x1011000
1001af0 ldr  x8, [x8, #0x18]     ; cap
1001af4 cmp  x24, x8
1001af8 b.ne 0x1001b28           ; room: append
1001afc ...                      ; grow (realloc)
```
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

end Q804.New

end
end

section
section
/-!
# q804 `new:`: `new_slot`, from `PAt` (`0x1001a9c`) to `SAt` (`bl secret`, `0x1001b54`)

The slot search (`slot_pre`); a free slot (`found_bat`), or none: the capacity test (`full_path`,
with the table's growth `grow_path`), the append (`app_tail`); then `0x1001b40`-`0x1001b50` (`b40`).
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

end Q804.New

end
end

section
section
/-!
# q804 `new:`: `bl secret` (`0x1001b54`), from `SAt` to `KAt` (`0x1001b58`, the key block `u`)
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

end Q804.New

end
end

section
section
/-!
# q804 `new:`: the state after the context's creation (`FAt`, `0x1001bf8`)

Relative to the state `W` at `bl secret` (where `DrvMem p1` held): the key block `u`, the
context `q` (if `ok`), the allocator's list `p1.L ++ [key block] ++ X` (`X`: the error queue's
first-use blocks `N` and the context's block), the error queue at `p1.O ++ N`, and memory
changed only in `AFp` (allocator memory, the stack below `sp`, the queue's statics and blocks,
`errno`, and the slot's 16-byte entry `ent`).
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

end Q804.New

end
end

section
section
/-!
# q804 `new:`: `OPENSSL_free(u)` of an `OPENSSL_malloc` block under `XI` (`xcall_free`), and
`xcallOut` (a `CtCallOut` contract under `XI`)
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- A call with a public output under `XI` (any `CtCallOut` contract). -/
theorem xcallOut {entry : BitVec 64} {P Wt : Type} {Pre : P → State → Prop} {secIn : P → Secrets}
    {secOut : P → Wt → State → State → Secrets} {Post : P → Wt → State → State → Prop}
    (hc : CtCallOut (kernelProgram k) entry Pre secIn secOut Post) (pp : P)
    (htl : TokLike St) {S : Secrets} {T : Bool → State} (hX : XI S T)
    (hpc : ∀ b, (T b).pc = entry) (hal : ∀ b, (T b).sp.toNat % 16 = 0) (r : BitVec 64)
    (hr30 : ∀ b, (T b).regs.read 30#5 = r) (hrs : r ∈ returnSites entry) (hne : r ≠ entry)
    (hpre : ∀ b, Pre pp (T b)) (hlow : LowEq (secIn pp) (T false) (T true))
    (h : ∀ (w : Wt) (U : Bool → State), (∀ b, CallStop (T b) (U b)) → (∀ b, ImageLoaded (U b)) →
      LowEq (secOut pp w (T false) (U false)) (U false) (U true) →
      (∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit ∧ Post pp w (T b) (U b)) →
      TReach k St U Q) :
    TReach k St T Q := by
  refine treach_call (Q := Q) hc pp hpc (fun b => (hX.good b).2.1) hX.il (fun b hc => ?_)
    (fun b => ⟨hX.envok b, (hX.good b).2.2, hal b,
      by show (T b).regs.read 30#5 ∈ _; rw [hr30 b]; exact hrs, hpre b⟩)
    hlow (fun b => mainStop_of_tokLike htl _ b) h
  rcases hc with ⟨-, hc, -⟩ | ht
  · rw [hpc b, show (T b).regs.read 30 = (T b).regs.read 30#5 from rfl, hr30 b] at hc
    exact hne hc.symm
  · rcases ht with ⟨c, hc⟩ | ⟨c, hc⟩ <;> rw [(hX.good b).2.1] at hc <;> cases hc

/-- The `OPENSSL_free` arguments. -/
def fArgs (S : Secrets) (L : Live) (R b n t req idx : Nat) (lo : BitVec 64) : HeapArgs :=
  { sec := pub030 S, L := L, R := R, b := b, n := n, t := t, req := req, req2 := 0, idx := idx,
    stackLo := lo }

/-- `OPENSSL_free(u)` under `XI`, of the block at index `idx` (`(u - 8, req + 8)`, prefix public). -/
theorem xcall_free {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    (hO : OsslOk (kernelProgram k) HInv) (htl : TokLike St) {S : Secrets} {T : Bool → State}
    (env : HeapEnv) (L : Live) (R bb nn tt req idx : Nat) (lo u : BitVec 64)
    (hX : XI S T) (hcl : AfterClosed S)
    (hpc : ∀ b, (T b).pc = osslFreeAddr) (hal : ∀ b, (T b).sp.toNat % 16 = 0) (r : BitVec 64)
    (hr30 : ∀ b, (T b).regs.read 30#5 = r) (hrs : r ∈ returnSites osslFreeAddr)
    (hne : r ≠ osslFreeAddr)
    (h0 : ∀ b, (T b).regs.read 0#5 = u)
    (hinv : ∀ b, HInv env L R bb nn tt (T b))
    (hsecL : ∀ a, S.mem a → InLive L a ∨ env.others a)
    (hstk : ∀ b, StackOk lo osslStackNeed (T b)) (hstko : ∀ b a, stackBelow lo (T b).sp a → env.others a)
    (hstkS : ∀ a, stackBelow lo (T false).sp a → S.mem a)
    (hhooks : ∀ b, OsslHooksOff (T b)) (hhs : ∀ a, OsslHookBytes a → ¬ S.mem a)
    (hblk : blockAt L idx = some (u - 8#64, req + 8))
    (hpre : ∀ b, readLe (T b).mem (u - 8#64) 8 = req)
    (hprs : ∀ a, OsslPrefix u a → ¬ S.mem a)
    (h : ∀ U : Bool → State, XI (S.minusMem (InRange (u - 8#64) (req + 8))) U →
      (∀ b, HeapCallPost env L lo (InRange (u - 8#64) (req + 8)) (InRange (u - 8#64) (req + 8))
          (T b) (U b) ∧
        HInv env (L.eraseIdx idx) R (bb + freePhysRefund (req + 8)) (nn + mapCountCost (req + 8))
          (tt + mapByteCost (req + 8)) (U b)) →
      (∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit) →
      TReach k St U Q) :
    TReach k St T Q := by
  let pp := fArgs S L R bb nn tt req idx lo
  have hlow : LowEq pp.sec (T false) (T true) :=
    lowEq_pub030 hX.low (by rw [h0, h0]) (by rw [hr30, hr30])
  refine xcall (hO.free env) pp htl hX hpc hal r hr30 hrs hne (fun b => ?_) hlow ?_
  · refine ⟨⟨⟨hinv b, hsecL, fun h => h.2 (Or.inl rfl), fun h => h.2 (Or.inr rfl), ?_, hstko b⟩,
      hhooks b, fun a ha hs => hhs a ha hs, hstk b⟩, ⟨?_, ?_⟩, fun a ha hs => hprs a (by rw [← h0 b]; exact ha) hs⟩
    · obtain ⟨s1, s2, s3⟩ := hstk b
      exact ⟨by simp only [pp, fArgs, osslStackNeed, heapStackNeed] at s1 ⊢; omega, s2, s3⟩
    · show blockAt L idx = some ((T b).regs.read 0#5 - 8#64, req + 8); rw [h0 b]; exact hblk
    · show readLe (T b).mem ((T b).regs.read 0#5 - 8#64) 8 = req; rw [h0 b]; exact hpre b
  intro U hcs hil hlowU hpost
  have hsp0 : (T false).sp = (T true).sp := hX.low.2.2.2.2.2.2.2.1
  have hsub : (heapSecOut pp (T false)).Sub S := heapSecOut_sub hcl pp (T false) rfl hstkS
  have hrun : ∀ b, (U b).status = .Running := fun b => by
    obtain ⟨e, -, hp, -⟩ := (hpost b).2.2
    exact hp.1.1
  have hsub' : ((heapSecOut pp (T false)).minusMem
      (fun a => ∃ e, blockAt pp.L pp.idx = some e ∧ InRange e.1 e.2 a)).Sub
      (S.minusMem (InRange (u - 8#64) (req + 8))) := by
    obtain ⟨s1, s2, s3, s4, s5⟩ := hsub
    refine ⟨s1, s2, s3, s4, fun a ha => ⟨s5 a ha.1, fun hk => ha.2 ⟨_, hblk, hk⟩⟩⟩
  have hX' : XI (S.minusMem (InRange (u - 8#64) (req + 8))) U :=
    ⟨fun b => ⟨code_of_loaded (hil b), hrun b, by rw [(hpost b).2.1]; exact (hX.good b).2.2⟩, hil,
      fun b => envOk_of_kept (hX.envok b) (hpost b).1, lowEq_mono hsub' hlowU⟩
  refine h U hX' (fun b => ?_) (fun b => ⟨(hpost b).1, (hpost b).2.1⟩)
  obtain ⟨e, he, hp, hi⟩ := (hpost b).2.2
  have : e = (u - 8#64, req + 8) := by
    have := hblk.symm.trans he
    exact (Option.some.inj this).symm
  subst this
  exact ⟨hp, hi⟩

end Q804.New

end
end

section
section
/-!
# q804 `new:`: list facts for the new parameter (`pFin`)
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

end Q804.New

end
end

section
section
/-!
# q804 `new:`: the new parameter's blocks (`DrvBlocks (pFin …)`) and credits
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {p p1 : DrvArgs} {K : Nat} {ok : Bool} {q : BitVec 64} {kind : Nat} {a : Aead} {T : Nat}
  {X N : Live} {Q2 : List (BitVec 32)} {b2 n2 t2 : Nat}

end Q804.New

end
end

section
section
/-!
# q804 `new:`: what the footprint `AFp` leaves alone
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p p1 : DrvArgs}

end Q804.New

end
end

section
section
/-!
# q804 `new:`: the token's postcondition at the tail (`fin_post`), from the facts `FinAt`
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

end Q804.New

end
end

section
section
/-!
# q804 `new:`: the interpreter's step on the token (`fin_rep`)
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

end Q804.New

end
end

section
section
/-!
# q804 `new:`: `bl status` (`0x1001c10`) and `0x1001c14`-`0x1001c20`, to the next token

```
1001c10 bl   status
1001c14 ldur x25, [x29, #-0x38]      ; argv
1001c18 adrp x26, 0x1000000
1001c1c add  x26, x26, #0x30c         ; "new:"
1001c20 cbz  w0, ...                  ; status returned 1: not taken
1001c24 (next_tail')
```
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

end Q804.New

end
end

section
section
/-!
# q804 `new:`: `0x1001bf8`-`0x1001c0c`, from `FAt` to `FinAt` (`OPENSSL_free` of the key, the
`live` byte)

```
1001bf8 mov  x0, x24
1001bfc bl   OPENSSL_free
1001c00 cmp  w25, #0
1001c04 mov  w0, w25
1001c08 cset w8, ne                ; csinc w8, wzr, wzr, eq
1001c0c strb w8, [x23, #9]
1001c10 bl   status                ; (stat_part)
```
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

theorem eraseIdx_mid {α : Type} (A B : List α) (k : α) : (A ++ [k] ++ B).eraseIdx A.length = A ++ B := by
  rw [List.append_assoc, List.eraseIdx_append_of_length_le (Nat.le_refl _)]; simp

end Q804.New

end
end

section
section
/-!
# q804 `new:`: `0x1001b58`-`0x1001b6c`, from `KAt` to the branch on the kind (`CAt`)

```
1001b58 adrp x8, 0x1011000
1001b5c mov  x24, x0                ; the key block
1001b60 ldr  x8, [x8, #8]           ; slots
1001b64 add  x23, x8, x23, lsl #4   ; the entry
1001b68 strb w25, [x23, #8]         ; heap = (kind = 0)
1001b6c cbz  w19, 1001bb8           ; new: / init:, initd:
```
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

end Q804.New

end
end

section
section
/-!
# q804 `new:`: `ApiPre` for a call with one input buffer (the key)
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop} {env : HeapEnv}

end Q804.New

end
end

section
section
/-!
# q804 `new:`: facts at `CAt` (hooks, stack, secrets, the key block)
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

theorem isReadable_of_rw {m : Memory} {a : BitVec 64} (h : IsRw m a) : IsReadable m a :=
  ⟨⟨Perm.rw, h.1, rfl⟩, h.2⟩

section
variable {prog : Program} (hH : HeapOk_v2 prog H) {s : Bool → State} {kind : Nat} {a : Aead} {K T : Nat} {dir : Bool} {W : Bool → State} {p1 : DrvArgs} {u : BitVec 64} {Y : Bool → State}

end

end Q804.New

end
end

section
section
/-!
# q804 `new:`: the `new:` branch (`0x1001bb8`-`0x1001bd8`), from `CAt` to `FAt`

```
1001bb8 mov  x0, x27; mov x1, x24; mov x2, x28; mov x3, x26
1001bc8 bl   EVP_AEAD_CTX_new
1001bcc cmp  x0, #0
1001bd0 str  x0, [x23]
1001bd4 cset w25, ne
1001bd8 b    1001bf8
```
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

end Q804.New

end
end

section
section
/-!
# q804 `new:`: the `new:` branch (`0x1001bb8`-`0x1001bd8`), from `CAt` to `FAt` (with the `FAt` record)
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

end Q804.New

end
end

section
section
/-!
# q804 `new:`: the `init:`/`initd:` branch (`0x1001b70`-`0x1001bf4`), from `CAt` to `FAt`

```
1001b70 mov  w0, #0x240             1001b98 bl   EVP_AEAD_CTX_init
1001b74 bl   xalloc                 1001b9c b    1001be4
1001b78 cmp  w19, #0x1              1001bdc ldur w5, [x29, #-64]
1001b7c mov  x1, x27                1001be0 bl   EVP_AEAD_CTX_init_with_direction
1001b80 mov  x2, x24                1001be4 mov  w25, w0
1001b84 mov  x3, x28                1001be8 cbnz w0, 1001bf8
1001b88 mov  x4, x26                1001bec ldr  x0, [x23]
1001b8c str  x0, [x23]              1001bf0 bl   OPENSSL_free
1001b90 b.ne 1001bdc                1001bf4 str  xzr, [x23]
1001b94 mov  x5, xzr

10038a8 stp  x29, x30, [sp, #-16]!  10038b8 bl   OPENSSL_malloc
10038ac cmp  x0, #0x1               10038bc cbz  x0, 10038c8
10038b0 mov  x29, sp                10038c0 ldp  x29, x30, [sp], #16
10038b4 csinc x0, x0, xzr, hi       10038c4 ret
```
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

section
variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

end

section
variable {prog : Program} (hH : HeapOk_v2 prog H) {s : Bool → State} {kind : Nat} {a : Aead} {K T : Nat} {dir : Bool} {W : Bool → State} {p1 : DrvArgs} {u v : BitVec 64} {Z : Bool → State}

end

end Q804.New

end
end

section
section
/-!
# q804 `new:`: `0x1001b58`-`0x1001bf8`, from `KAt` to `FAt` (`ctx_part'`)

`ctx_pre` (to the branch on the kind), then `cx_new0_path` (`new:`) or `cx_newK_path`
(`init:`, `initd:`).
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

end Q804.New

end
end

section
section
/-!
# q804 `new:`: from `bl secret` (`0x1001b54`, `SAt`) to the token's goal

`sec_call` (`secret`), `ctx_part` (`0x1001b58`-`0x1001bf8`: the entry's `heap` byte, the context's
creation in the three branches, `OPENSSL_free` of a context `init` refused), `fin_part`
(`OPENSSL_free` of the key, the `live` byte, `status`, the tail).
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

end Q804.New

end
end

section
section
/-!
# q804 `new:` / `init:` / `initd:`: the command lemma (assembly point)

`cmd_new_main` is the published statement's body: `new_parse`, `new_slot` and the gaps
`new_from_secret` and `grow_path`.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.New

end Q804.New

end
end

section
section
/-!
# q850 `seal:`/`open:` (`do_seal_open`, `0x100297c`): definitions and small helpers

`SIn p s T sealing`: the pair `T` at `do_seal_open`'s first instruction, called from `main`
(`0x1001bac`, return address `0x1001bb0`) with the token in `x0` and `sealing` in `w1`; `main`'s
frame as at the token's entry except the loop index's slot (written with `p.i`).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

/-- `do_seal_open`'s frame base (`sub sp, sp, #0xa0` from `main`'s `sp`). -/
def fq (p : DrvArgs) : BitVec 64 := p.sp - 0xa0#64

end Q850.Seal

end
end

section
section
/-!
# q850 `do_seal_open`'s epilogue (`0x10029bc`-`0x10029d8`) and its failure exit

```
10029b8 mov  w0, wzr                 ; failure (from the parse)
10029bc ldp  x20, x19, [sp, #0x90]
10029c0 ldp  x22, x21, [sp, #0x80]
10029c4 ldp  x24, x23, [sp, #0x70]
10029c8 ldp  x26, x25, [sp, #0x60]
10029cc ldp  x28, x27, [sp, #0x50]
10029d0 ldp  x29, x30, [sp, #0x40]
10029d4 add  sp, sp, #0xa0
10029d8 ret                          ; to 0x1001bb0
```
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop} {p : DrvArgs}

end Q850.Seal

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}

end Q850.Seal

end
end

section
section
/-!
# q850: a generic `read(0, buf, len)` call under `XI` (`rd_call`)

From any pair at `read`'s entry (`x0 = 0`, `x1 = buf`, `x2 = len`, return address `ra`, the same
`sp0` in both runs) to its return: the count `r = readCount`, the effect `RdEff` per run, and `XI`
with the bytes read secret. No frame of the caller is assumed: the stack below `sp0` and the buffer
are the call's only footprint. Reused by every inlined `secret` loop (`rd_loop`).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- What `read(0, buf, ·)` returning `r` at offset `off` leaves, from the call `w` to the return `v`. -/
structure RdEff (lo sp0 buf : BitVec 64) (off r : Nat) (w v : State) : Prop where
  sp : v.sp = sp0
  keep : ∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → v.regs.read i = w.regs.read i
  vkeep : ∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat ≤ 15 →
    (v.vregs.read i).extractLsb' 0 64 = (w.vregs.read i).extractLsb' 0 64
  x0 : v.regs.read 0#5 = BitVec.ofNat 64 r
  mf : MemFrame (fun a => InRange buf r a ∨ stackBelow lo sp0 a) w v
  pk : PermKept (fun _ => True) w v
  ek : EnvKept w v
  dit : v.dit = w.dit
  bytes : readBytes v.mem buf r = (w.os.fs.stdin.drop off).take r
  os : ∃ e, w.os.fs.fds 0#64 = some e ∧
    v.os = { w.os with fs := w.os.fs.setFd 0#64 (some { e with offset := off + r }) }

theorem rd_call (hio : IoOk (kernelProgram k)) (htl : TokLike St) {S : Secrets} {X : Bool → State}
    (hcl : AfterClosed S) (hX : XI S X) (lo sp0 buf : BitVec 64) (len off : Nat) (ra : BitVec 64)
    (hra : ra ∈ returnSites readAddr) (hne : ra ≠ readAddr)
    (hpc : ∀ b, (X b).pc = readAddr) (hsp : ∀ b, (X b).sp = sp0) (hal : sp0.toNat % 16 = 0)
    (hlo : lo.toNat + 256 ≤ sp0.toNat) (h48 : sp0.toNat ≤ 2 ^ 48)
    (hx0 : ∀ b, (X b).regs.read 0#5 = 0#64) (hx1 : ∀ b, (X b).regs.read 1#5 = buf)
    (hx2 : ∀ b, (X b).regs.read 2#5 = BitVec.ofNat 64 len) (hx30 : ∀ b, (X b).regs.read 30#5 = ra)
    (hstk : ∀ b a, stackBelow lo sp0 a → IsRw (X b).mem a ∧ ¬ InImage a)
    (hstkS : ∀ a, stackBelow lo sp0 a → S.mem a)
    (hbuf : ∀ b a, InRange buf len a → IsRw (X b).mem a ∧ ¬ InImage a ∧ ¬ stackBelow lo sp0 a)
    (hb48 : buf.toNat + len ≤ 2 ^ 48) (hin : ∀ b, StdinAt (X b) off)
    (h : ∀ (r : Nat) (U : Bool → State), r = readCount (X false).os.fs.stdin off len → r ≤ len →
      XI (addMem S (InRange buf r)) U → (∀ b, RdEff lo sp0 buf off r (X b) (U b)) →
      (∀ b, (U b).pc = ra) → TReach k St U Q) :
    TReach k St X Q := by
  let pp : PlainArgs IoArgs := { sec := pubIo S, stackLo := lo, arg := { buf := buf, n := len, off := off } }
  have hlowX : LowEq pp.sec (X false) (X true) :=
    lowEq_pubRegs (fun i => i = 0#5 ∨ i = 1#5 ∨ i = 2#5 ∨ i = 30#5) (fun i hi => by
      rcases hi with rfl | rfl | rfl | rfl
      · exact (hx0 false).trans (hx0 true).symm
      · exact (hx1 false).trans (hx1 true).symm
      · exact (hx2 false).trans (hx2 true).symm
      · exact (hx30 false).trans (hx30 true).symm) hX.low
  have hlen64 : len < 2 ^ 64 := by omega
  refine xcall hio.read pp htl hX hpc (fun b => by rw [hsp b]; exact hal) ra hx30 hra hne
    (fun b => ?_) hlowX ?_
  · refine ⟨⟨⟨fun i hi _ => ?_, fun j hj => absurd hj (by simp [readShape]; omega)⟩, by simp [readShape],
      by simp [readShape], by simp [readShape], fun i hi h => ?_,
      fun h => h.2 (Or.inr (Or.inr (Or.inr rfl))), fun x hx => ?_,
      fun x hx => by simp [readShape] at hx, fun x hx a ha => ?_, fun x hx a ha hs => ?_,
      fun x hx a ha hf => ?_, ⟨?_, ?_, fun a ha => ?_⟩⟩, hin b, ?_⟩
    · rcases i with _ | _ | _ | i
      · exact hx0 b
      · exact hx1 b
      · exact hx2 b
      · exact absurd hi (by simp [readShape])
    · have hi' : i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2 := by simp [readShape] at hi; omega
      apply h.2
      rcases hi' with e | e | e
      · exact Or.inl (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
      · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq (by rw [e]; rfl)))
      · exact Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq (by rw [e]; rfl))))
    · simp [readShape, pp] at hx; subst hx
      exact ⟨hlen64, show buf.toNat + len ≤ 2 ^ 64 by omega⟩
    · simp [readShape, pp] at hx; subst hx; exact (hbuf b a ha).1
    · simp [readShape, pp] at hx; subst hx
      rw [hsp b] at hs
      exact (hbuf b a ha).2.2 hs
    · simp [readShape, pp] at hx; subst hx
      exact (hbuf b a ha).2.1 (frozen_image hf)
    · show lo.toNat + 256 ≤ (X b).sp.toNat
      rw [hsp b]; exact hlo
    · show (X b).sp.toNat ≤ 2 ^ 48
      rw [hsp b]; exact h48
    · rw [hsp b] at ha; exact hstk b a ha
    · show buf.toNat + len ≤ 2 ^ 48; exact hb48
  intro U hcs hil hlowU hpost
  let r := readCount (X false).os.fs.stdin off len
  have hlen : (X false).os.fs.stdin.length = (X true).os.fs.stdin.length :=
    hX.low.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrb : ∀ b, readCount (X b).os.fs.stdin off len = r := fun b => by
    cases b; rfl; simp only [r, readCount, hlen]
  have hr : r ≤ len := by simp only [r, readCount]; omega
  have hP : ∀ b, SysPost lo (InBuf (buf, readCount (X b).os.fs.stdin off len)) (X b) (U b) ∧
      (U b).regs.read 0 = len64 (readCount (X b).os.fs.stdin off len) ∧
      readBytes (U b).mem buf (readCount (X b).os.fs.stdin off len) =
        ((X b).os.fs.stdin.drop off).take (readCount (X b).os.fs.stdin off len) ∧
      ∃ e, (X b).os.fs.fds 0#64 = some e ∧ (U b).os = { (X b).os with fs := (X b).os.fs.setFd 0#64 (some { e with offset := off + readCount (X b).os.fs.stdin off len }) } :=
    fun b => (hpost b).2.2
  simp only [hrb] at hP
  have hsp' : ∀ b, SysPost lo (InBuf (buf, r)) (X b) (U b) := fun b => (hP b).1
  have hsub : (Secrets.afterCall pp.sec (fun i => i = 0#5)
      (fun a => InBuf (pp.arg.buf, readCount (X false).os.fs.stdin pp.arg.off pp.arg.n) a ∨
        stackBelow pp.stackLo (X false).sp a)).Sub (addMem S (InRange buf r)) := by
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i _ => hcl.vhi i, fun _ => hcl.flags, fun a ha => ?_⟩
    · rcases hi with h | ⟨h, -⟩
      · exact h.1
      · exact hcl.regs i h
    · rcases hi with h | h
      · exact h
      · exact hcl.vlo i h
    · rcases ha with h | h | h
      · exact Or.inl h
      · right; exact h
      · left; apply hstkS
        simp only [pp] at h; rw [hsp false] at h; exact h
  have hXU : XI (addMem S (InRange buf r)) U :=
    xi_after (xi_mono hX ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h,
      fun a ha => Or.inl ha⟩) hil hlowU hsub
      (fun b => ⟨(hpost b).1, (hpost b).2.1⟩) (fun b => (hsp' b).1.1)
  refine h r U rfl hr hXU (fun b => ⟨?_, fun i h1 h2 => ?_, fun i h1 h2 => (hsp' b).1.2.2.2.2 i h1 h2,
    (hP b).2.1, ?_, fun a _ => (hsp' b).2.2.1 a trivial, ⟨(hsp' b).2.2.2.1,
      fun a _ => (hsp' b).2.2.1 a trivial, fun a ha => ?_⟩, (hsp' b).2.2.2.2.1, (hP b).2.2.1,
      (hP b).2.2.2⟩) (fun b => ?_)
  · rw [(hsp' b).1.2.2.1]; exact hsp b
  · exact (hsp' b).1.2.2.2.1 i h1 h2
  · have := (hsp' b).2.1
    refine memFrame_mono this fun a ha => ?_
    rcases ha with ha | ha
    · exact Or.inl ha
    · right; rw [hsp b] at ha; exact ha
  · have hni : InImage a := frozen_image ha
    refine ((hsp' b).2.1 a ?_).2.2
    rintro (h' | h')
    · exact (hbuf b a (by unfold InBuf InRange at h'; unfold InRange; simp only at h'; omega)).2.1 hni
    · rw [hsp b] at h'; exact (hstk b a h').2 hni
  · rw [(hsp' b).1.2.1]; exact hx30 b

end Q850.Seal

end
end

section
section
/-!
# q850: a generic inlined `read_all` loop (`rd_loop`), with explicit pc and registers

The loop `script.c`'s `secret` compiles to when inlined (`do_seal_open`, `do_scatter`,
`do_gather`, `do_vec`), at offset `o` (address `0x1001000 + o`), cursor `rC`, bytes left `rR`:

```
o+0x00 cbz  xR, o+0x28            ; all read
o+0x04 mov  w0, wzr
o+0x08 mov  x1, xC
o+0x0c mov  x2, xR
o+0x10 bl   read
o+0x14 cmp  x0, #0
o+0x18 add  xC, xC, x0
o+0x1c sub  xR, xR, x0
o+0x20 b.gt o
o+0x24 b    E                     ; short input: exit(2)
```

The caller's state is an abstract invariant `J d b w` (`d` bytes read), kept by register changes
outside `rC`, `rR` among `x19`–`x29`, and by `read`'s effect `RdEff`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- The loop's head with `d` of `n` bytes read into `u`. -/
structure RLHead (o : Nat) (rC rR : BitVec 5) (u sp0 : BitVec 64) (n d : Nat)
    (J : Nat → Bool → State → Prop) (W : Bool → State) : Prop where
  pc : ∀ b, (W b).pc = BitVec.ofNat 64 (0x1001000 + o)
  sp : ∀ b, (W b).sp = sp0
  xc : ∀ b, (W b).regs.read rC = u + BitVec.ofNat 64 d
  xr : ∀ b, (W b).regs.read rR = BitVec.ofNat 64 (n - d)
  j : ∀ b, J d b (W b)

theorem pcA (o j : Nat) : BitVec.ofNat 64 (0x1001000 + o) + BitVec.ofNat 64 j =
    BitVec.ofNat 64 (0x1001000 + (o + j)) := by
  rw [← BitVec.ofNat_add, Nat.add_assoc]

theorem pc_back (o : Nat) (h : o < 2 ^ 40) :
    BitVec.ofNat 64 (0x1001000 + (o + 0x20)) + 0xffffffffffffffe0#64 = BitVec.ofNat 64 (0x1001000 + o) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem addMem_merge {S : Secrets} {u : BitVec 64} {d r n : Nat} (hun : u.toNat + n ≤ 2 ^ 48)
    (hdr : d + r ≤ n) :
    (addMem (addMem S (InRange u d)) (InRange (u + BitVec.ofNat 64 d) r)).Sub
      (addMem S (InRange u (d + r))) := by
  refine ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h, fun a ha => ?_⟩
  rcases ha with (h | h) | h
  · exact Or.inl h
  · right; unfold InRange at h ⊢; omega
  · right; unfold InRange at h ⊢
    rw [Q786.toNat_add_ofNat _ _ (by omega)] at h; omega

end Q850.Seal

end
end

section
section
/-!
# q850: a GENERIC inlined `secret` block: `OPENSSL_malloc` then the read loop (`mrd`)

Every inlined `secret(n, room)` of `script.c` (`do_seal_open`, `main`'s `scatter:`/`gather:`,
`do_vec`) compiles to: the request computed into `x0`, `bl OPENSSL_malloc` (offset `obl`), a few
caller-specific instructions (`cbz x0` to `exit(3)`, moves of the pointer into the loop's cursor
register and of `n` into its remaining register, maybe a store of the pointer), then the read loop
`rd_loop` (`RLCode o rC rR …`).

`mal_call`: the call `bl OPENSSL_malloc` at offset `obl` under `XI`, to its return with `MalPost`.
`mrd`: `mal_call`, then the caller's glue `hglue` (from the return to the loop head with the
caller's loop invariant `J u` at `d = 0`), then `rd_loop`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- What `OPENSSL_malloc(req)` called from `t` (the state at the `bl`, offset `obl`) leaves at its
return `v`, per run: the block `(u - 8, req + 8)`. -/
structure MalPost (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop) (env : HeapEnv)
    (L : Live) (R bb nn tt : Nat) (lo : BitVec 64) (req : Nat) (obl : Nat) (t : State)
    (u : BitVec 64) (v : State) : Prop where
  pc : v.pc = BitVec.ofNat 64 (0x1001000 + (obl + 4))
  sp : v.sp = t.sp
  x0 : v.regs.read 0#5 = u
  keep : ∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → v.regs.read i = t.regs.read i
  vkeep : ∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat ≤ 15 →
    (v.vregs.read i).extractLsb' 0 64 = (t.vregs.read i).extractLsb' 0 64
  inv : HInv env (L ++ [(u - 8#64, req + 8)]) R (bb - mallocPhysCost (req + 8))
    (nn - mapCountCost (req + 8)) (tt - mapByteCost (req + 8)) v
  fresh : FreshBlock env.others L v.mem (u - 8#64) (req + 8)
  pre : readLe v.mem (u - 8#64) 8 = req
  mf : MemFrame (HeapCallFp env L lo t (fun _ => False)) t v
  pk : PermKept (fun a => env.others a ∨ InLive L a) t v
  ek : EnvKept t v
  dit : v.dit = t.dit
  os : v.os.brkStart = t.os.brkStart ∧ v.os.fs = t.os.fs ∧ v.os.trace = t.os.trace ∧
    v.os.sigActions = t.os.sigActions ∧ v.os.sigAltStack = t.os.sigAltStack ∧
    v.os.sigMask = t.os.sigMask ∧ v.os.sigPending = t.os.sigPending

end Q850.Seal

end
end

section
section
/-!
# q850: `seal:` (`0x1001a88`) and `open:` (`0x1001ba0`) up to `do_seal_open`'s entry

```
1001a88 mov x0, x27          1001ba0 mov x0, x27
1001a8c mov w1, #1           1001ba4 mov w1, wzr
1001a90 b   1001ba8          1001ba8 stur x24, [x29, #-0x30]
                             1001bac bl  do_seal_open
```
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:` / `open:`: the blueprint of `do_seal_open` (`0x100297c`)

`dso` (SealDso) = `dso_parse` (the prologue and the five fields; every failure is `dso_fail`) then
`dso_body` (SealBBlue: `dso_body_of`).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:`: the body's state (`BR`, `BAt`) from `PAt` (`0x1002c0c`) to the frees

`BR … y Lx O' Q' bb nn tt c w` (per run, relative to the run's `PAt` state `y` and token entry
`s0`): `do_seal_open`'s frame (`sp = fq p`, the saved registers, `mo` and `!ip` in the frame), the
allocator holding `p.L ++ Lx` with credits `bb nn tt`, the queue at `O' Q'`, the blocks `Lx` fresh,
memory changed since `y` only in `BFp` (allocator memory, its statics, the scratch stack, `errno`,
the queue's statics and blocks, the slot's context object `sq p si`), the contexts kept, standard
input `c` bytes on from `p.pos`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

/-- The slot `si`'s context object (`0` if none). -/
def sq (p : DrvArgs) (si : Nat) : BitVec 64 :=
  match p.slots[si]? with
  | some (some y) => y.q
  | _ => 0#64

/-- What the body may change in memory (since `PAt`). -/
def BFp (env : HeapEnv) (p : DrvArgs) (q : BitVec 64) (a : BitVec 64) : Prop :=
  (¬ InLive p.L a ∧ ¬ env.others a ∧ ¬ InImage a) ∨ HeapStatic a ∨ DrvScratch p a ∨ InErrno a ∨
    ErrStatic a ∨ InLive p.O a ∨ CtxObj q a

/-- The block of `OPENSSL_malloc(max n 1)` at user pointer `u`. -/
def blk (u : BitVec 64) (n : Nat) : BitVec 64 × Nat := (u - 8#64, max n 1 + 8)

/-- Credits of a list of blocks. -/
def costP (A : Live) : Nat := (A.map fun e => mallocPhysCost e.2).sum
def costC (A : Live) : Nat := (A.map fun e => mapCountCost e.2).sum
def costB (A : Live) : Nat := (A.map fun e => mapByteCost e.2).sum

/-- The `n` bytes of run `y`'s standard input from `p.pos + off`. -/
def seg (p : DrvArgs) (y : State) (off n : Nat) : Bytes := (y.os.fs.stdin.drop (p.pos + off)).take n

/-- The in-block's request: `max il mo` in place, `il` otherwise. -/
def rqIn (il mo : Nat) (ip : Bool) : Nat := if ip then max il mo else il

/-- A driver block at `u` (request `max m 1`) whose first bytes are `bs`. -/
structure BlkOk (w : State) (u : BitVec 64) (m : Nat) (bs : Bytes) : Prop where
  pre : readLe w.mem (u - 8#64) 8 = max m 1
  bytes : readBytes w.mem u bs.length = bs

/-- The parameter after the token: the queue's first use `N`, contents `Q'`, the next index and
standard input's position. -/
def pNext (p : DrvArgs) (N : Live) (Q' : List (BitVec 32)) (c : Nat) : DrvArgs :=
  { errNext p N Q' with i := p.i + 1, pos := p.pos + c }

end Q850.Seal

end
end

section
section
/-!
# q850 `gather:` (`0x1001ef4`, inlined in `main`): the blueprint's states

```
1001ef4-1002128  parse: slot (x26), nl (x27), ad (x28), il (x19), tl (x23), inplace tail;
                 stp x25, x24, [x29, #-56] (argv at sp+0x68, i at sp+0x70); !ip at x29-72 = sp+0x58
10023fc  nonce: malloc(max(nl,1)) 0x2404, [sp+0x40] = nb, read loop 0x2418 (x25 cursor, x24 left)
1002440  ad:    malloc(max(ad,1)) 0x2448, [sp+0x38] = ab, read loop 0x245c (x25, x24)
1002484  in:    x19 = max(il,1), malloc 0x2494, [sp+0x50] = il, [sp+0x60] = ib, loop 0x24a8 (x24, x25)
10024d0  tag:   malloc(max(tl,1)) 0x24dc, [sp+0x48] = tb, loop 0x24ec (x24, x25)
1002514  out:   x25 = ib; unless ip: x25 = malloc(x19) 0x2524
1002530  open_gather 0x2568 (x23 := ab, x28 := nb on the way)
100256c  status byte at x29-8 = sp+0x98, write loop 0x2584 (x26, x27)
10025ac  x19 = il; if ok: write loop 0x25b8 (x24 = out, x19)
10025e0  frees: out unless ip, tag, in, ad (x23), nonce (x28, at 0x28f4)
10028f8  ldur x25, [x29, #-56]; x26 = 0x100030c; b 0x1001c24 (next_tail')
100296c  exit(2) (short input / short write); 1002974 exit(3) (malloc null: unreachable)
```
The body's state `GR` is `Seal.BR` with `sp = p.sp` and the frame `GFp` = `BFp` plus `main`'s locals
`gather:` writes (`GLoc`); the parse's cells (`!ip`, argv, i) are kept by the frame.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New Q850.Seal

namespace Q850.Gat

/-- `main`'s locals the parse writes: `!ip` (`sp + 0x58`), argv (`sp + 0x68`), `i` (`sp + 0x70`). -/
def gR (p : DrvArgs) (a : BitVec 64) : Prop := InRange (p.sp + 0x58#64) 0x20 a

/-- The parsed token at `0x10023fc` (before `secret(nl, 0)`). -/
structure GAt (p : DrvArgs) (s : Bool → State) (Y : Bool → State) (si nl ad il tl : Nat)
    (ip : Bool) : Prop where
  w : WInv p s (gR p) Y
  pc : ∀ b, (Y b).pc = 0x10023fc#64
  sp : ∀ b, (Y b).sp = p.sp
  cs : ∀ b (i : BitVec 5), 20 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 23#5 → i ≠ 26#5 → i ≠ 27#5 →
    i ≠ 28#5 → (Y b).regs.read i = (s b).regs.read i
  x19 : ∀ b, (Y b).regs.read 19#5 = BitVec.ofNat 64 il
  x23 : ∀ b, (Y b).regs.read 23#5 = BitVec.ofNat 64 tl
  x26 : ∀ b, (Y b).regs.read 26#5 = BitVec.ofNat 64 si
  x27 : ∀ b, (Y b).regs.read 27#5 = BitVec.ofNat 64 nl
  x28 : ∀ b, (Y b).regs.read 28#5 = BitVec.ofNat 64 ad
  l68 : ∀ b, (Y b).mem.read64 (p.sp + 0x68#64) = (s b).regs.read 25#5
  l70 : ∀ b, (Y b).mem.read64 (p.sp + 0x70#64) = BitVec.ofNat 64 p.i
  ipf : ∀ b, (Y b).mem.read32 (p.sp + 0x58#64) = if ip then 0#32 else 1#32
  tok : parseTok p.tok = some (Tok.gather si nl ad il tl ip)
  live : ∃ y, p.slots[si]? = some (some y) ∧ y.zeroed = false
  bnd : nl ≤ maxLen ∧ ad ≤ maxLen ∧ il ≤ maxLen ∧ tl ≤ maxLen

/-- The hypotheses every phase shares. -/
structure GEnv (k : State → State) (H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (E : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (C : HeapEnv → BitVec 64 → Ctx → State → Prop) (env : HeapEnv) (p : DrvArgs)
    (s : Bool → State) (Y : Bool → State) (si nl ad il tl : Nat) (ip : Bool) : Prop where
  hk : KernelOk k
  hH : HeapOk_v2 (kernelProgram k) H
  hE : ErrOk (kernelProgram k) H E
  hO : OsslOk (kernelProgram k) H
  hC : CtxOk (kernelProgram k) H E C
  he : TokEntry H E C env p s
  hsp : ∀ b, StdinPos p (s b)
  hY : GAt p s Y si nl ad il tl ip

/-- `main`'s locals the body writes: the outgoing stack arguments and the buffer pointers
(`[sp, sp + 0x58)`), the in pointer (`x29 - 64`), the status byte's cell (`x29 - 8`). -/
def GLoc (p : DrvArgs) (a : BitVec 64) : Prop :=
  InRange p.sp 0x58 a ∨ InRange (p.sp + 0x60#64) 8 a ∨ InRange (p.sp + 0x98#64) 8 a

/-- What the body may change in memory (since `GAt`). -/
def GFp (env : HeapEnv) (p : DrvArgs) (q : BitVec 64) (a : BitVec 64) : Prop :=
  BFp env p q a ∨ GLoc p a

/-- The body's per-run state, relative to the run's `GAt` state `y` (`Seal.BR` in `main`'s frame). -/
structure GR (H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (E : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (C : HeapEnv → BitVec 64 → Ctx → State → Prop) (env : HeapEnv) (p : DrvArgs) (si : Nat)
    (y : State) (Lx O' : Live) (Q' : List (BitVec 32)) (bb nn tt c : Nat)
    (w : State) : Prop where
  sp : w.sp = p.sp
  inv : H env (p.L ++ Lx) p.R bb nn tt w
  einv : E env O' Q' w
  lx : ∀ e ∈ Lx, ∀ a, InRange e.1 e.2 a → ¬ InLive p.L a ∧ ¬ env.others a ∧ ¬ InImage a
  mf : MemFrame (GFp env p (sq p si)) y w
  pk : PermKept (fun a => env.others a ∨ InImage a ∨ InLive p.L a) y w
  ek : EnvKept y w
  ck : ∀ x ∈ p.ctxs, ∀ c, C env x.q c y → C env x.q c w
  stdin : w.os.fs.stdin = y.os.fs.stdin
  entries : w.os.fs.entries = y.os.fs.entries
  fds : ∀ fd, fd ≠ 0#64 → w.os.fs.fds fd = y.os.fs.fds fd
  fd0 : ∃ e, y.os.fs.fds 0#64 = some e ∧ w.os.fs.fds 0#64 = some { e with offset := p.pos + c }
  cle : p.pos + c ≤ y.os.fs.stdin.length
  osk : w.os.brkStart = y.os.brkStart ∧ w.os.sigActions = y.os.sigActions ∧
    w.os.sigAltStack = y.os.sigAltStack ∧ w.os.sigMask = y.os.sigMask ∧
    w.os.sigPending = y.os.sigPending

/-- The body's pair state at `pc` with secrets `S`. -/
structure GB (H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (E : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (C : HeapEnv → BitVec 64 → Ctx → State → Prop) (env : HeapEnv) (p : DrvArgs) (si : Nat)
    (Y : Bool → State) (S : Secrets) (pc : BitVec 64) (Lx O' : Live)
    (Q' : List (BitVec 32)) (bb nn tt c : Nat) (W : Bool → State) : Prop where
  xi : XI S W
  pc : ∀ b, (W b).pc = pc
  r : ∀ b, GR H E C env p si (Y b) Lx O' Q' bb nn tt c (W b)

/-- The registers the body never writes (callee-saved through every call): `x20`-`x22`, `x29`. -/
def GFix (Y W : Bool → State) : Prop :=
  ∀ b (i : BitVec 5), (i = 20#5 ∨ i = 21#5 ∨ i = 22#5 ∨ i = 29#5) →
    (W b).regs.read i = (Y b).regs.read i

/-- The blocks of the four reads and the out block (none in place). -/
def GA (nb ab ib tb ob : BitVec 64) (nl ad il tl : Nat) (ip : Bool) : Live :=
  [blk nb nl, blk ab ad, blk ib il, blk tb tl] ++ (if ip then [] else [blk ob il])

/-- The secrets once the four blocks hold standard input. -/
def GS4 (p : DrvArgs) (nb ab ib tb : BitVec 64) (nl ad il tl : Nat) : Secrets :=
  addMem (addMem (addMem (addMem (drvSec p false) (InRange nb nl)) (InRange ab ad)) (InRange ib il))
    (InRange tb tl)

/-- After the call: the out buffer too. -/
def GS5 (p : DrvArgs) (nb ab ib tb ob : BitVec 64) (nl ad il tl : Nat) : Secrets :=
  addMem (GS4 p nb ab ib tb nl ad il tl) (InRange ob il)

/-- At `0x1002530` (before the AEAD call's argument set-up). -/
structure G5 (H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (E : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (C : HeapEnv → BitVec 64 → Ctx → State → Prop) (env : HeapEnv) (p : DrvArgs)
    (s : Bool → State) (Y : Bool → State) (si nl ad il tl : Nat) (ip : Bool)
    (nb ab ib tb ob : BitVec 64) (W : Bool → State) : Prop where
  ba : GB H E C env p si Y (GS4 p nb ab ib tb nl ad il tl) 0x1002530#64
    (GA nb ab ib tb ob nl ad il tl ip) p.O p.Q
    (p.b - costP (GA nb ab ib tb ob nl ad il tl ip)) (p.n - costC (GA nb ab ib tb ob nl ad il tl ip))
    (p.t - costB (GA nb ab ib tb ob nl ad il tl ip)) (nl + ad + il + tl) W
  fx : GFix Y W
  x26 : ∀ b, (W b).regs.read 26#5 = BitVec.ofNat 64 si
  x23 : ∀ b, (W b).regs.read 23#5 = BitVec.ofNat 64 tl
  x27 : ∀ b, (W b).regs.read 27#5 = BitVec.ofNat 64 nl
  x28 : ∀ b, (W b).regs.read 28#5 = BitVec.ofNat 64 ad
  x25 : ∀ b, (W b).regs.read 25#5 = ob
  nbm : ∀ b, (W b).mem.read64 (p.sp + 0x40#64) = nb
  abm : ∀ b, (W b).mem.read64 (p.sp + 0x38#64) = ab
  tbm : ∀ b, (W b).mem.read64 (p.sp + 0x48#64) = tb
  ilm : ∀ b, (W b).mem.read64 (p.sp + 0x50#64) = BitVec.ofNat 64 il
  ibm : ∀ b, (W b).mem.read64 (p.sp + 0x60#64) = ib
  kn : ∀ b, BlkOk (W b) nb nl (seg p (s b) 0 nl)
  ka : ∀ b, BlkOk (W b) ab ad (seg p (s b) nl ad)
  ki : ∀ b, BlkOk (W b) ib il (seg p (s b) (nl + ad) il)
  kt : ∀ b, BlkOk (W b) tb tl (seg p (s b) (nl + ad + il) tl)
  ko : ip = false → ∀ b, readLe (W b).mem (ob - 8#64) 8 = max il 1
  oip : ip = true → ob = ib

/-- From the call's return (`0x100256c`) to the frees (`0x10025e0`): the queue's first use `N`,
contents `Q2`; `x23 = ab`, `x28 = nb`, `x25 = ob`. -/
structure G6 (H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (E : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (C : HeapEnv → BitVec 64 → Ctx → State → Prop) (env : HeapEnv) (p : DrvArgs)
    (Y : Bool → State) (si nl ad il tl : Nat) (ip : Bool)
    (nb ab ib tb ob : BitVec 64) (N : Live) (Q2 : List (BitVec 32)) (pc : BitVec 64)
    (W : Bool → State) : Prop where
  ba : GB H E C env p si Y (GS5 p nb ab ib tb ob nl ad il tl) pc
    (GA nb ab ib tb ob nl ad il tl ip ++ N) (p.O ++ N) Q2
    (p.b - costP (GA nb ab ib tb ob nl ad il tl ip) - firstOf N * errFirstPhys)
    (p.n - costC (GA nb ab ib tb ob nl ad il tl ip) - firstOf N * errFirstCount)
    (p.t - costB (GA nb ab ib tb ob nl ad il tl ip) - firstOf N * errFirstBytes) (nl + ad + il + tl) W
  nO : p.O ≠ [] → N = []
  nne : ∀ e ∈ N, 0 < e.2
  fx : GFix Y W
  x23 : ∀ b, (W b).regs.read 23#5 = ab
  x25 : ∀ b, (W b).regs.read 25#5 = ob
  x28 : ∀ b, (W b).regs.read 28#5 = nb
  tbm : ∀ b, (W b).mem.read64 (p.sp + 0x48#64) = tb
  ilm : ∀ b, (W b).mem.read64 (p.sp + 0x50#64) = BitVec.ofNat 64 il
  ibm : ∀ b, (W b).mem.read64 (p.sp + 0x60#64) = ib
  pn : ∀ b, readLe (W b).mem (nb - 8#64) 8 = max nl 1
  pa : ∀ b, readLe (W b).mem (ab - 8#64) 8 = max ad 1
  pi : ∀ b, readLe (W b).mem (ib - 8#64) 8 = max il 1
  pt : ∀ b, readLe (W b).mem (tb - 8#64) 8 = max tl 1
  po : ip = false → ∀ b, readLe (W b).mem (ob - 8#64) 8 = max il 1
  oip : ip = true → ob = ib
  orw : ∀ b a, InRange ob il a → IsRw (W b).mem a ∧ ¬ InImage a ∧ ¬ DrvScratch p a

/-- After the frees, at `0x10028f8`: only the queue's `N` left. -/
structure G8 (H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (E : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (C : HeapEnv → BitVec 64 → Ctx → State → Prop) (env : HeapEnv) (p : DrvArgs)
    (Y : Bool → State) (si nl ad il tl : Nat) (N : Live) (Q2 : List (BitVec 32))
    (W : Bool → State) : Prop where
  ba : GB H E C env p si Y (drvSec p false) 0x10028f8#64 N (p.O ++ N) Q2
    (p.b - firstOf N * errFirstPhys) (p.n - firstOf N * errFirstCount)
    (p.t - firstOf N * errFirstBytes) (nl + ad + il + tl) W
  nO : p.O ≠ [] → N = []
  nne : ∀ e ∈ N, 0 < e.2
  fx : GFix Y W

end Q850.Gat

end
end

section
section
/-!
# q850 `gather:`: the blueprint (phases as continuation lemmas)

- `g_parse` `0x1001ef4`-`0x10023f8`: DAt at the entry -> malformed exits, or `GAt` at `0x10023fc`
  (PROVED as `g_parse_pf`, GatP1-GatP14);
- `g_secrets` `0x10023fc`-`0x100252c`: the four inlined `secret`s and `xalloc(il)` -> `G5`;
- `g_aead` `0x1002530`-`0x1002568`: `EVP_AEAD_CTX_open_gather` (`CtxOk.openGather`) -> `G6` at `0x100256c`;
- `g_write` `0x100256c`-`0x10025dc`: the status byte and (if ok) the output's `write_all` -> `G6` at `0x10025e0`;
- `g_free` `0x10025e0`-`0x10028f4`: the five/four `OPENSSL_free`s -> `G8` at `0x10028f8`;
- `g_fin` `0x10028f8`: argv back in `x25`, `x26 = newStrAddr`, `b 0x1001c24`, `next_tail'`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New Q850.Seal

namespace Q850.Gat

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {Y : Bool → State} {si nl ad il tl : Nat} {ip : Bool}

end Q850.Gat

end
end

section
section
/-!
# q850 `seal:`/`open:`: the sub-blueprint of `dso_body` (`0x1002c0c` to `main`'s tail)

Phases (each a continuation lemma; exits inside go to `b_exit2`):
- `b_nonce` `0x1002c0c`-`0x1002c4c`: `mrd` (malloc `0xc14`, loop `0x1c28` x22/x24) to `0x1002c50`;
- `b_ad`    `0x1002c50`-`0x1002c90`: `mrd` (malloc `0xc58`, loop `0x1c6c` x24/x25) to `0x1002c94`;
- `b_in`    `0x1002c94`-`0x1002cec`: `mrd` (malloc `0xcb4`, loop `0x1cc8` x25/x23) to `0x1002cf0`;
- `b_outb`  `0x1002cf0`-`0x1002d10`: `xalloc(mo)` unless in place, to `0x1002d14`;
- `b_aead`  `0x1002d14`-`0x1002d78`: the AEAD call (`CtxOk.seal_`/`open_` via `xcallOut`) to `0x1002d7c`;
- `b_stat`  `0x1002d7c`-`0x1002db8`: the status byte and its `write_all`, to `0x1002dbc`;
- `b_outw`  `0x1002dbc`-`0x1002de8`: the output's `write_all`, to `0x1002df4`;
- `b_free`  `0x1002df4`-`0x1002e18`: the four `OPENSSL_free`s, to `0x1002e1c`;
- `b_fin`   `0x1002e1c`: `w0 = 1`, `dso_epi`, `main`'s `cbnz`, `next_tail19`;
- `b_exit2` `0x1002dec`: `exit(2)` (short standard input).

Proved phases live in their own modules (`b_exit2_pf` SealBP2, `b_nonce_pf` SealBP6, `b_ad_pf` SealBP7,
`b_in_pf` SealBP8, `b_outb_pf` SealBP9, `b_aead_pf` SealBA14, `b_stat_pf` SealBW5, `b_outw_pf` SealBW6);
only the open phases are stated here.
`dso_body_of` (the composition) is in SealBFinal.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:`: facts at any body state (`BR`)

`sq_facts` (the slot's context), `bfp_not` (what `BFp` leaves alone), `bfr` (the frame since the
token's entry), `b_scr` (the scratch stack), `b_glob` (the driver's globals), `b_ent` (the slot's
table entry).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

/-- What `BFp` does not hold. -/
theorem bfp_not {prog : Program} (hH : HeapOk_v2 prog H) {w : State} (hd : DrvMem H E env p w)
    {q : BitVec 64} (hq : ∀ a, CtxObj q a → InLive p.L a ∧ ¬ InLive p.O a) :
    (∀ x, env.others x → ¬ DrvScratch p x → ¬ BFp env p q x) ∧
    (∀ x, KeptImg x → ¬ BFp env p q x) ∧
    (∀ x, InLive p.L x → ¬ InLive p.O x → ¬ CtxObj q x → ¬ BFp env p q x) ∧
    (∀ x, InLive p.L x → ¬ env.others x ∧ ¬ InImage x) := by
  have hScr : ∀ x, DrvScratch p x → env.others x := fun x hx =>
    (hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x (Or.inr hx)).1
  obtain ⟨-, -, dH, -, dB, -⟩ := hd
  have hl := hH.live env p.L p.R p.b p.n p.t w dH
  have hLo : ∀ x, InLive p.L x → ¬ env.others x ∧ ¬ InImage x := fun x ⟨e, he, hx⟩ =>
    ⟨((hl.2 e he).2 x hx).2.1, ((hl.2 e he).2 x hx).2.2⟩
  have hOL : ∀ x, InLive p.O x → InLive p.L x := fun x ⟨e, he, hx⟩ => ⟨e, dB.2.2.1 e he, hx⟩
  refine ⟨fun x ho hs h => ?_, fun x hk h => ?_, fun x hL hO hE h => ?_, hLo⟩
  · have hi := env.others_offImage x ho
    rcases h with h | h | h | h | h | h | h
    · exact h.2.1 ho
    · exact hi (heapStatic_image h)
    · exact hs h
    · exact hi (errno_image h)
    · exact hi (errStatic_image h)
    · exact (hLo x (hOL x h)).1 ho
    · exact (hLo x (hq x h).1).1 ho
  · obtain ⟨hi, h1, h2, h3⟩ := hk
    rcases h with h | h | h | h | h | h | h
    · exact h.2.2 hi
    · exact h1 h
    · exact env.others_offImage x (hScr x h) hi
    · exact h3 h
    · exact h2 h
    · exact (hLo x (hOL x h)).2 hi
    · exact (hLo x (hq x h).1).2 hi
  · have hlo := hLo x hL
    rcases h with h | h | h | h | h | h | h
    · exact h.1 hL
    · exact hlo.2 (heapStatic_image h)
    · exact hlo.1 (hScr x h)
    · exact hlo.2 (errno_image h)
    · exact hlo.2 (errStatic_image h)
    · exact hO h
    · exact hE h

/-- A context object lies in its block. -/
theorem ctx_inBlock {x : SlotPub} (hb : (x.q - 8#64).toNat + (ctxSize + 8) ≤ 2 ^ 48) {a : BitVec 64}
    (ha : CtxObj x.q a) : InRange (ctxBlock x).1 (ctxBlock x).2 a := by
  obtain ⟨hq, a1, a2⟩ := ha
  unfold ctxBlock InRange
  simp only
  have hq8 : 8 ≤ x.q.toNat := by
    rcases Nat.lt_or_ge x.q.toNat 8 with hlt | hge
    · exfalso
      rw [BitVec.toNat_sub] at hb
      simp only [BitVec.toNat_ofNat] at hb
      have := x.q.isLt
      rw [Nat.mod_eq_of_lt (by omega)] at hb
      simp only [ctxSize] at hb
      omega
    · exact hge
  have he : (x.q - 8#64).toNat = x.q.toNat - 8 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  rw [he]; simp only [ctxSize] at a2 ⊢; omega

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:`: flat states in `do_seal_open`'s frame (`sp = fq p = p.sp - 0xa0`)

`sst p U R pc ps m`: the state `U` with registers `R`, `sp = fq p`, `pc`, flags `ps`, memory `m`.
`sstepR` (a register/flags instruction to the next `pc`), `sstepP` (to any `pc`), `sstp` (an `stp`
into the frame), `winv_store32` (a public 32-bit store into the region), `tok_memS` (the token's
bytes). Ports of the `do_vec` job's `vst`/`vstepR`/`vstp` (q850 Task B) to this frame.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {s : Bool → State}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- The `pc` of offset `o`. -/
abbrev pcO (o : Nat) : BitVec 64 := BitVec.ofNat 64 (0x1001000 + o)

theorem winv_eq {s₀ : Bool → State} {R : BitVec 64 → Prop} {Y Y' : Bool → State}
    (e : ∀ b, Y b = Y' b) (h : WInv p s₀ R Y) : WInv p s₀ R Y' := by
  have : Y = Y' := funext e
  subst this; exact h

theorem spub {R : Bool → RegFile} (hR : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R false).read i = (R true).read i)
    (d : BitVec 5) (v : BitVec 64) :
    ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → ((R false).write d v).read i = ((R true).write d v).read i := by
  intro i hi
  simp only [rd_write]
  split
  · rfl
  · exact hR i hi

/-! ## The frame -/

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:`: the AEAD call's arguments (`0x1002d14` to the `bl`)

```
1d14 ldr  x8, [x21, #8]          ; the slot table
1d18 lsl  x9, x26, #4
1d1c stur xzr, [x29, #-16]       ; out_len = 0
1d20 ldr  x0, [x8, x9]           ; the slot's context
1d24 cbz  w28, 1d54              ; open
o    ldur x3, [x29, #-24]        ; mo        (o = 1d28 seal, 1d54 open)
o+4  ldr  x4, [sp, #32]          ; nonce
o+8  sub  x2, x29, #16           ; &out_len
o+c  mov x1, x25 ; mov x5, x20 ; mov x6, x24 ; mov x7, x19
o+1c str  x27, [sp, #8]          ; ad_len
o+20 str  x22, [sp]              ; ad
o+24 bl   EVP_AEAD_CTX_seal / _open
```

Generic steps under `XI S` (`S` holding `x0`-`x18`): `xL` (load), `xR` (register), `xS` (64-bit
store of a value known in both runs). `aead_pre`: from `0x1002d14` to the callee's entry, the state
`{T b with regs := aeadRegs …, pc := aeadTgt sealing, mem := aeadMem …}`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem rdW32 (s : State) (d : BitVec 5) (hd : (d == 31#5) = false) :
    s.readReg .W32 (.gpr d) = ((s.regs.read d).truncate 32).zeroExtend 64 := by
  simp [CpuState.readReg, CpuState.readReg32, CpuState.readReg64, hd]

theorem apartF (q : BitVec 64) (a c k n : Nat) (ha : a < 2 ^ 32) (hc : c < 2 ^ 32) (hk : k ≤ 8)
    (hn : n ≤ 8) (h : a + k ≤ c ∨ c + n ≤ a) :
    Apart (q + BitVec.ofNat 64 a) k (q + BitVec.ofNat 64 c) n := by
  intro i hi
  unfold Off
  have := q.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem xi_bl {S : Secrets} {T : Bool → State} (hX : XI S T) (r tgt : BitVec 64) :
    XI S (fun b => blS r tgt (T b)) :=
  xi_regs' hX (fun b => (T b).regs.write 30#5 r) tgt fun i hi => by
    rw [rd_write, rd_write]; split
    · rfl
    · exact hX.low.1 i hi

theorem storeOk_sub {m : Memory} {f : BitVec 64} {n : Nat} (h : StoreOk m f n) (c j : Nat)
    (hc : c + j ≤ n) : StoreOk m (f + BitVec.ofNat 64 c) j := by
  have e : ∀ i, f + BitVec.ofNat 64 c + BitVec.ofNat 64 i = f + BitVec.ofNat 64 (c + i) := fun i => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · rw [e]; exact h.1 (c + i) (by omega)
  · rw [e]; exact h.2 (c + i) (by omega)

theorem storeOk_w64 {m : Memory} {x : BitVec 64} {n : Nat} (h : StoreOk m x n) (a v : BitVec 64) :
    StoreOk (m.write64 a v) x n :=
  ⟨rwN_write64 a v h.1, h.2⟩

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:`: the AEAD call's parameter, credits, verdict and input secrets

`aeadSec S f` (the caller's secrets `S` without the argument registers, `x30`, the stack arguments
`[f, f + 16)` and the result cell `[f + 0x30, f + 0x38)`), `aeadPP` (the `ApiArgs`), `cred` (the
credits of the four blocks from `TokPre`), `open_verdict` (the token's verdict is `openOk` of the
bytes read), `low_aead` (`LowEq (aeadSec S f)` at the callee's entry).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

theorem rd8w64in (m : Memory) (a v : BitVec 64) (i : Nat) (hi : i < 8) :
    (m.write64 a v).read8 (a + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8 := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  unfold Mem.write64
  rcases h with h | h | h | h | h | h | h | h <;> subst h <;>
    simp (config := { decide := true }) only [read8_write8, BitVec.add_right_inj, if_true, if_false]

theorem off_fj (f : BitVec 64) (j c : Nat) (hj : j < 2 ^ 32) (hc : c < 2 ^ 32) (h : c + 8 ≤ j ∨ j + 8 ≤ c) :
    Off (f + BitVec.ofNat 64 j) (f + BitVec.ofNat 64 c) 8 := by
  have := apartF f j c 1 8 hj hc (by omega) (by omega) (by omega) 0 (by omega)
  simpa using this

theorem inRange_j {x a : BitVec 64} {n : Nat} (h : InRange x n a) (hx : x.toNat + n ≤ 2 ^ 64) :
    ∃ j, j < n ∧ a = x + BitVec.ofNat 64 j := by
  unfold InRange at h
  refine ⟨a.toNat - x.toNat, by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_ofNat _ _ (by omega)]; omega

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:`: facts at the AEAD call (`BP4` and the callee's entry)

`aeadMem_off`/`aeadMem_pv` (the frame stores touch only `[f, f + 0x40)`), `blk_in` (a buffer in
its block), `bp4f` (the per-run facts at `BP4`: the live blocks, the scratch stack, the frame,
the slot's context and its representation at `Y`).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

/-- A buffer lies in its block. -/
theorem blk_in {u : BitVec 64} {n m : Nat} (h : (u - 8#64).toNat + (max m 1 + 8) ≤ 2 ^ 48) (hnm : n ≤ m) :
    (u - 8#64).toNat + 8 = u.toNat ∧ u.toNat + n ≤ 2 ^ 48 ∧
    ∀ a, InRange u n a → InRange (u - 8#64) (max m 1 + 8) a := by
  have h8 : 8 ≤ u.toNat := by
    rcases Nat.lt_or_ge u.toNat 8 with hl | hl
    · exfalso
      rw [BitVec.toNat_sub] at h; simp only [BitVec.toNat_ofNat] at h
      have := u.isLt; omega
    · exact hl
  have e : (u - 8#64).toNat + 8 = u.toNat := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; have := u.isLt; omega
  refine ⟨e, by have := Nat.le_max_left m 1; omega, fun a ha => ?_⟩
  unfold InRange at ha ⊢; have := Nat.le_max_left m 1; omega

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:`: `ApiPre` of the AEAD call at the callee's entry

`b_hooks` (the allocator hooks at a body state), `aPP` (the call's parameter from the blocks),
`a4_facts` (the blocks of `BP4`: live, disjoint, read-write, fresh), `aead_apiPre`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:`: `ApiPre` and `ObjOk` of the AEAD call (`aead_apiPre`)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

end Q850.Seal

end
end

section
section
/-!
# q796: M17 (`drvOk_of_families`) with `query:` (q788), `clear`, `err` and `taglen:` (q796) proved
-/

open Arm64 ChachaPolyCt Q786 Q788 ChachaPolyCt.DrvTok

namespace Q796

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}


end Q796

end
end

section
section
/-!
# q804 `slotop`: list facts about the slot table (`List.set` and `filterMap`)
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.Slotop

end Q804.Slotop

end
end

section
section
/-!
# q804 `slotop`: `DrvMem` after a store into one entry of the slot table

`drvMem_tab`: from `DrvMem` at `s₀`, a later state whose bytes differ only in table entry `v`
(16 bytes at `tab + 16 v`), same permissions, operating system, `sp`, gives `DrvMem` for the
parameter whose slots are `sl` (entry `v` as the new memory holds it, the others unchanged),
given its `DrvBlocks` and that its contexts' objects are old ones.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.Slotop

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

end Q804.Slotop

end
end

section
section
/-!
# q804 `slotop`: crossing a context-API call that may change the slot's own context

`apiPost_gen`: q796's `apiPost_facts` without its `hkeep` (the call keeps the slot's context);
instead of the interpreter view it gives that every other context is kept.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.Slotop

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

end Q804.Slotop

end
end

section
section
/-!
# q804 `slotop`: the interpreter view and the secrets when one slot changes
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.Slotop

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

/-- `DrvRep` slot by slot. -/
theorem drvRep_get {s : State} {st : St} (hr : DrvRep C env p s st) (j : Nat) (h1 : j < p.slots.length)
    (h2 : j < st.slots.length) : SlotRep C env s (p.slots[j]'h1) (st.slots[j]'h2) :=
  hr.2.2 (p.slots[j], st.slots[j]) (by
    rw [List.mem_iff_getElem]
    exact ⟨j, by simp; omega, by simp⟩)

end Q804.Slotop

end
end

section
section
/-!
# q804 `slotop`: the `zero:` branch (`0x1002240`)

```
1002240 ldr  x0, [x19]              ; the slot's context
1002244 bl   EVP_AEAD_CTX_zero
1002248 mov  w8, #2
100224c strb w8, [x19, #9]          ; live := ZEROED
1002250 b    0x1001c24
```
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q804.Slotop

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs}

theorem slot_lt {v : Nat} {y : SlotPub} (hy : p.slots[v]? = some (some y)) : v < p.slots.length := by
  rcases Nat.lt_or_ge v p.slots.length with h | h
  · exact h
  · rw [List.getElem?_eq_none h] at hy; cases hy

/-- The interpreter's slot `v` from `DrvRep`. -/
theorem drvRep_slot' {s : State} {st : St} (hr : DrvRep C env p s st) {v : Nat} {y : SlotPub}
    (hy : p.slots[v]? = some (some y)) :
    ∃ c, st.slots[v]? = some (some c) ∧
      C env y.q c s ∧ c.aead = y.aead ∧ c.tagLen = y.tagLen ∧ c.zeroed = y.zeroed := by
  have hvl := slot_lt hy
  have hv2 : v < st.slots.length := by rw [hr.2.1]; exact hvl
  have h := drvRep_get hr v hvl hv2
  have e1 : p.slots[v]'hvl = some y := by
    rw [List.getElem?_eq_getElem hvl] at hy; exact Option.some.inj hy
  rw [e1] at h
  rw [List.getElem?_eq_getElem hv2]
  revert h
  cases st.slots[v]'hv2 with
  | none => simp [SlotRep]
  | some c => intro h; exact ⟨c, rfl, h⟩

end Q804.Slotop

end
end

section
section
/-!
# q850 `seal:`/`open:`: the context at the AEAD call and `open`'s verdict (`aead_ctx`)

The slot's context `c` (from the token's `DrvRep`) still represents the object at the callee's
entry; for `open`, its verdict on the bytes in the three buffers is the token's verdict `p.v`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

theorem seg_len {p : DrvArgs} {y : State} {off n : Nat} (h : p.pos + off + n ≤ y.os.fs.stdin.length) :
    (seg p y off n).length = n := by
  unfold seg; simp only [List.length_take, List.length_drop]; omega

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:`: helpers for the AEAD call's return

`aeadMem_off2` (the frame stores touch only `[f, f + 16)` and the cell), `a4_pre` (the block
prefixes lie in their blocks, away from the out buffer), `ck_call` (every context survives the
call).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:`: the AEAD call's return (`APost`, `ap_keep`, `ap_xi`)

`APost … W T0 U w`: the callee's entry `T0` (from `W` at `0x1002d14`: the frame stores of
`aeadMem`, registers `x19`-`x29` kept, `x30 = aeadRet sealing`) and the return `U` with the facts of
`CtxOk.seal_`/`open_` (`ApiPost`, `CtxKept`, the public output `w`, the low equality). `ap_keep`:
a byte off the call's footprint and the frame stores is kept from `W` to `U`. `ap_xi`: `XI S5 U`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:`: what the AEAD call keeps (`ap_kL`, `ap_kO`, `ap_kI`, `ap_fb`)

From `ap_keep`: a live byte (of `p.L ++ A4`) outside the queue's blocks, the context object and the
out buffer; a byte of `others` off the scratch stack below `fq p` and off the frame stores; an image
byte outside the allocator's, the queue's statics and `errno`; the frame bytes other than the
stores (`ap_fb`).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:`: the body's state after the AEAD call (`ap_br`)

`ap_br`: `BR` at the return `U` (with `pc` set to `0x1002d7c`), the blocks `A4 ++ N`, the queue at
`p.O ++ N`, `Q2`, the credits less the queue's first use.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:`: `BP5` after the AEAD call (`ap_bp5`)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:`: the slot table at `BP4` (`bp4_tab`) and the callee's registers

`bp4_tab`: the facts `aead_pre` needs about the slot table (`slotsAddr` holds `p.tab`, the slot's
entry holds `y.q`, read-write, apart from the result cell, `si < 2^59`). `aeadRegs_hi`: `x19`-`x29`
are the caller's; `aeadRegs_lo`: `x0`-`x7` and `x30` do not depend on the caller's registers.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:`: the AEAD call phase `b_aead` (`b_aead_pf`)

`0x1002d14` to `0x1002d7c`: `aead_pre` (arguments, `bl`), `xcallOut` on `CtxOk.seal_` / `open_`
(precondition `aead_apiPre` + `aead_ctx`, low inputs `low_aead`), the return (`APost`, `ap_xi`,
`ap_bp5`), and after `seal` the `b 0x1002d7c` at `0x1002d50`. `b_aead_pf` has exactly the type of
`SealBBlue.b_aead`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:` (prover F): the body's state `BR` at `PAt` and under steps

`lf` (facts of the token's entry), `xi_Y` (`XI` at `PAt`), `br0` (`BR` at `PAt`: no blocks, no
input read), `br_step` (GENERIC: a step changing memory only in the scratch stack outside the
frame's cells other than `[fq+0x20, fq+0x28)`, or in the body's blocks off the queue's, keeping
permissions and the OS state except standard input's offset), `br_regs` (registers, `pc`, flags).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

theorem inLive_r {L Lx : Live} {a : BitVec 64} (h : InLive Lx a) : InLive (L ++ Lx) a := by
  obtain ⟨e, he, ha⟩ := h; exact ⟨e, List.mem_append_right _ he, ha⟩

theorem inLive_l {L Lx : Live} {a : BitVec 64} (h : InLive L a) : InLive (L ++ Lx) a := by
  obtain ⟨e, he, ha⟩ := h; exact ⟨e, List.mem_append_left _ he, ha⟩

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:` (prover F): `b_exit2_pf`, `exit(2)` from `0x1002dec`

```
1dec mov w0, #2
1df0 bl  exit
```
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

theorem exit_errS {a : BitVec 64} (h : ExitBytes a) : ¬ ErrStatic a := by
  simp only [ExitBytes, ExitStatics, ErrStatic, InRange, finiBoundsAddr, oflHeadAddr, oflLockAddr,
    stdinUsedAddr, stdoutUsedAddr, stderrUsedAddr, stderrFileAddr, libcAddr, bsslThreadLocalAddr,
    muslTsdAddr, tdTsdAddr, tdTsdUsedAddr, BitVec.toNat_ofNat, BitVec.toNat_add] at *
  omega


end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:` (prover F): `BR` across `OPENSSL_malloc` (`br_mal`) and standard input

`br_mal` (GENERIC): `BR` at the `bl OPENSSL_malloc` and `MalPost` give `BR` at the return with the
block `blk u m` appended to `Lx` and its credits spent. `br_stdin`: standard input at `p.pos + c`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

theorem errS_facts {a : BitVec 64} (h : ErrStatic a) : ¬ HeapStatic a ∧ ¬ InErrno a := by
  simp only [ErrStatic, HeapStatic, InErrno, InRange, bsslThreadLocalAddr, muslTsdAddr, tdTsdAddr,
    tdTsdUsedAddr, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr, errnoAddr,
    BitVec.toNat_ofNat] at *
  omega

theorem readBytes_len (m : Memory) (a : BitVec 64) (n : Nat) : (readBytes m a n).length = n := by
  simp [readBytes]

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:` (prover F): GENERIC inlined `secret` block on `BAt` (`bsec`)

`bsec`: from `BAt` at `bl OPENSSL_malloc` (offset `obl`, `x0 = max m 1`) to the read loop's exit
`o + 0x28` with `n ≤ m` bytes of standard input read into the new block `blk u m`:
`mal_call`, `br_mal`, the caller's glue `hglue` (from the call's return `U` to the loop head `U'`,
keeping `BR`), then `rd_loop` with the invariant `BR` (input `c + d`), the bytes read, the
registers and memory of `U'` outside the buffer and the scratch stack. A short read goes to
`b_exit2_pf`. The caller's continuation (given inside `hglue`, so it may mention `U'`) gets
`BAt` at `o + 0x28` with the bytes secret and `RdDone` (registers, cursor, memory, bytes).
REUSABLE by any inlined `secret` of `do_seal_open` (nonce, ad, in).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

theorem u_bnd {u : BitVec 64} {m : Nat} (hne : u - 8#64 ≠ 0#64)
    (hu : (u - 8#64).toNat + (max m 1 + 8) ≤ 2 ^ 48) : 8 ≤ u.toNat ∧ u.toNat + m ≤ 2 ^ 48 ∧
      (u - 8#64).toNat = u.toNat - 8 := by
  have h8 := u_ge8 hne hu
  have e : (u - 8#64).toNat = u.toNat - 8 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  refine ⟨h8, ?_, e⟩
  rw [e] at hu; omega

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:` (prover F): helpers for the three `secret` blocks and the out block

`br_eq` (`BR` of a state with the same memory, OS, `tpidr`, `sp`), `br_st64` (a store into the
frame's cell `[fq + 0x20, fq + 0x28)`), `xLp` (a load of a value known in both runs into any
register), the credits (`costP_snoc`, `cred_k`), `blk_nf` (the body's blocks are off `others`).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

variable {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-! ## Credits -/

/-- The user bytes and the size prefix of `blk u m` lie in the block. -/
theorem blk_parts {u : BitVec 64} {m : Nat} (hb : (u - 8#64).toNat + (max m 1 + 8) ≤ 2 ^ 48)
    (hne : u - 8#64 ≠ 0#64) :
    (∀ a, InRange u m a → InRange (blk u m).1 (blk u m).2 a) ∧
    (∀ j, j < 8 → InRange (blk u m).1 (blk u m).2 (u - 8#64 + BitVec.ofNat 64 j) ∧
      ¬ InRange u m (u - 8#64 + BitVec.ofNat 64 j)) := by
  obtain ⟨hu8, hun, hue⟩ := u_bnd hne hb
  refine ⟨fun a ha => ?_, fun j hj => ?_⟩
  · unfold blk InRange at *; simp only at *; rw [hue]; omega
  · have e : (u - 8#64 + BitVec.ofNat 64 j).toNat = u.toNat - 8 + j := by
      rw [toNat_add_ofNat _ _ (by omega), hue]
    unfold blk InRange; simp only; rw [e, hue]; omega

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:` (prover F): `b_nonce_pf`, the nonce block `0x1002c0c` to `0x1002c50`

```
1c0c cmp   x20, #1
1c10 csinc x0, x20, xzr, hi        ; max(nl, 1)
1c14 bl    OPENSSL_malloc
1c18 str   x0, [sp, #32]
1c1c cbz   x0, 1e24                ; exit(3): excluded (malloc returns non-null)
1c20 ldr   x22, [sp, #32]
1c24 mov   x24, x20
1c28 … read loop (x22 cursor, x24 left), short read -> b 1dec
```
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

/-- `max n 1` by `cmp xn, #1; csinc x0, xn, xzr, hi`. -/
theorem csinc_max (n : Nat) (hn : n < 2 ^ 64) :
    (if ConditionHolds .HI (cmp64 (BitVec.ofNat 64 n) ((1#12 : BitVec 12).zeroExtend 64)) = true then
      BitVec.ofNat 64 n else 1#64) = BitVec.ofNat 64 (max n 1) := by
  rw [cond_hi']
  have e1 : ((1#12 : BitVec 12).zeroExtend 64).toNat = 1 := by decide
  have e2 : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  rw [e1, e2]
  by_cases h : 1 < n
  · simp only [h, decide_true, if_true]; rw [show max n 1 = n by omega]
  · simp only [h, decide_false, Bool.false_eq_true, if_false]; rw [show max n 1 = 1 by omega]


end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:` (prover F): `b_ad_pf`, the additional data's block `0x1002c50` to `0x1002c94`

```
1c50 cmp   x27, #1
1c54 csinc x0, x27, xzr, hi        ; max(ad, 1)
1c58 bl    OPENSSL_malloc
1c5c cbz   x0, 1e24                ; exit(3): excluded (malloc returns non-null)
1c60 mov   x22, x0
1c64 mov   x24, x0
1c68 mov   x25, x27
1c6c … read loop (x24 cursor, x25 left), short read -> b 1dec
```
Also GENERIC helpers for the later blocks: `blk_bnd0`, `blk_parts0` (no `u - 8 ≠ 0` needed),
`rb_congr`, `blkOk_congr`, `blk_apart`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

theorem blk_bnd0 {u : BitVec 64} {m : Nat} (hb : (u - 8#64).toNat + (max m 1 + 8) ≤ 2 ^ 48) :
    8 ≤ u.toNat ∧ u.toNat + m ≤ 2 ^ 48 ∧ (u - 8#64).toNat = u.toNat - 8 := by
  have hu8 : 8 ≤ u.toNat := by
    rcases Nat.lt_or_ge u.toNat 8 with h | h
    · exfalso
      rw [BitVec.toNat_sub] at hb; simp only [BitVec.toNat_ofNat] at hb
      rw [Nat.mod_eq_of_lt (by omega)] at hb; omega
    · exact h
  have hue : (u - 8#64).toNat = u.toNat - 8 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  refine ⟨hu8, ?_, hue⟩
  rw [hue] at hb; omega

theorem blk_parts0 {u : BitVec 64} {m : Nat} (hb : (u - 8#64).toNat + (max m 1 + 8) ≤ 2 ^ 48) :
    (∀ a, InRange u m a → InRange (blk u m).1 (blk u m).2 a) ∧
    (∀ j, j < 8 → InRange (blk u m).1 (blk u m).2 (u - 8#64 + BitVec.ofNat 64 j) ∧
      ¬ InRange u m (u - 8#64 + BitVec.ofNat 64 j)) := by
  obtain ⟨hu8, hun, hue⟩ := blk_bnd0 hb
  refine ⟨fun a ha => ?_, fun j hj => ?_⟩
  · unfold blk InRange at *; simp only at *; rw [hue]; omega
  · have e : (u - 8#64 + BitVec.ofNat 64 j).toNat = u.toNat - 8 + j := by
      rw [toNat_add_ofNat _ _ (by omega), hue]
    unfold blk InRange; simp only; rw [e, hue]; omega

theorem rb_congr {m m' : Memory} {a : BitVec 64} {n : Nat}
    (h : ∀ j, j < n → m'.read8 (a + BitVec.ofNat 64 j) = m.read8 (a + BitVec.ofNat 64 j)) :
    readBytes m' a n = readBytes m a n := by
  unfold readBytes
  exact List.map_congr_left (fun j hj => h j (List.mem_range.mp hj))

/-- `BlkOk` survives when the block's bytes are kept. -/
theorem blkOk_congr {w w' : State} {u : BitVec 64} {m : Nat} {bs : Bytes}
    (hb : (u - 8#64).toNat + (max m 1 + 8) ≤ 2 ^ 48) (hl : bs.length ≤ m)
    (h : ∀ a, InRange (blk u m).1 (blk u m).2 a → w'.mem.read8 a = w.mem.read8 a)
    (hk : BlkOk w u m bs) : BlkOk w' u m bs := by
  obtain ⟨hp1, hp2⟩ := blk_parts0 hb
  obtain ⟨-, hun, -⟩ := blk_bnd0 hb
  refine ⟨?_, ?_⟩
  · rw [← hk.pre]; exact readLe_congr fun j hj => h _ (hp2 j hj).1
  · rw [rb_congr (m := w.mem) fun j hj => h _ (hp1 _ (inRange_off _ _ _ (by omega) (by omega)))]
    exact hk.bytes


end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:` (prover F): `b_in_pf`, the input's block `0x1002c94` to `0x1002cf0`

```
1c94 ldur  x9, [x29, #-24]         ; mo
1c98 ldr   w10, [sp, #28]          ; ip ? 0 : 1
1c9c cmp   x19, x9
1ca0 csel  x9, x19, x9, hi         ; max(il, mo)
1ca4 cmp   w10, #0
1ca8 csel  x8, x19, x9, ne         ; rqIn il mo ip
1cac cmp   x8, #1
1cb0 csinc x0, x8, xzr, hi         ; max(rq, 1)
1cb4 bl    OPENSSL_malloc
1cb8 cbz   x0, 1e24                ; exit(3): excluded
1cbc mov   x24, x0
1cc0 mov   x25, x0
1cc4 mov   x23, x19
1cc8 … read loop (x25 cursor, x23 left), short read -> b 1dec
```
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

theorem ld32ip {m : Memory} {a : BitVec 64} (ip : Bool) (h : m.read32 a = if ip then 0#32 else 1#32) :
    ldVal .W32 (m.readSized .W32 false a) = if ip then 0#64 else 1#64 := by
  have e : ldVal .W32 (m.readSized .W32 false a) = (m.read32 a).zeroExtend 64 := by
    simp [ldVal, Mem.readSized]
  rw [e, h]; cases ip <;> rfl


end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:` (prover F): `b_outb_pf`, the out buffer `0x1002cf0` to `0x1002d14`

```
1cf0 ldr   w8, [sp, #28]           ; ip ? 0 : 1
1cf4 mov   x25, x24                ; in place: ob = ib
1cf8 cbz   w8, 1d14
1cfc ldur  x8, [x29, #-24]         ; mo
1d00 cmp   x8, #1
1d04 csinc x0, x8, xzr, hi         ; max(mo, 1)
1d08 bl    OPENSSL_malloc
1d0c mov   x25, x0
1d10 cbz   x0, 1e24                ; exit(3): excluded
1d14 …
```
GENERIC `bmal`: `OPENSSL_malloc(max m 1)` alone from a body state (the first half of `bsec`).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

theorem cbz32_v (s : State) (v : Bool) (h : s.regs.read 8#5 = if v then 0#64 else 1#64) :
    (s.readReg .W32 (.gpr 8#5) == 0#64) = v := by
  cases v <;> simp [CpuState.readReg, CpuState.readReg32, CpuState.readReg64, h]


end Q850.Seal

end
end

section
section
/-!
# q850 (prover G): a generic `write(1, buf, len)` call under `XI` (`wr_call`)

The analogue of `rd_call` (SealRdCall) for `IoOk.write`: from any pair at `write`'s entry
(`x0 = 1`, `x1 = buf`, `x2 = len`, return address `ra`, the same `sp0` in both runs) to its return:
`x0 = min len maxRwCount`, the effect `WrEff` per run (memory changed only below `sp0`, the OS state
changed only in its trace), and `XI S` (the bytes written may be secret).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- What `write(1, buf, len)` leaves, from the call `w` to the return `v`. -/
structure WrEff (lo sp0 : BitVec 64) (len : Nat) (w v : State) : Prop where
  sp : v.sp = sp0
  keep : ∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → v.regs.read i = w.regs.read i
  vkeep : ∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat ≤ 15 →
    (v.vregs.read i).extractLsb' 0 64 = (w.vregs.read i).extractLsb' 0 64
  x0 : v.regs.read 0#5 = BitVec.ofNat 64 (min len maxRwCount)
  mf : MemFrame (stackBelow lo sp0) w v
  pk : ∀ a, v.mem.perm a = w.mem.perm a ∧ v.mem.vmMeta a = w.mem.vmMeta a
  ek : EnvKept w v
  dit : v.dit = w.dit
  tp : v.tpidrEl0 = w.tpidrEl0
  os : ∃ t, v.os = { w.os with trace := t }

theorem wr_call (hio : IoOk (kernelProgram k)) (htl : TokLike St) {S : Secrets} {X : Bool → State}
    (hcl : AfterClosed S) (hX : XI S X) (lo sp0 buf : BitVec 64) (len : Nat) (ra : BitVec 64)
    (hra : ra ∈ returnSites writeAddr) (hne : ra ≠ writeAddr)
    (hpc : ∀ b, (X b).pc = writeAddr) (hsp : ∀ b, (X b).sp = sp0) (hal : sp0.toNat % 16 = 0)
    (hlo : lo.toNat + 256 ≤ sp0.toNat) (h48 : sp0.toNat ≤ 2 ^ 48)
    (hx0 : ∀ b, (X b).regs.read 0#5 = 1#64) (hx1 : ∀ b, (X b).regs.read 1#5 = buf)
    (hx2 : ∀ b, (X b).regs.read 2#5 = BitVec.ofNat 64 len) (hx30 : ∀ b, (X b).regs.read 30#5 = ra)
    (hstk : ∀ b a, stackBelow lo sp0 a → IsRw (X b).mem a ∧ ¬ InImage a)
    (hstkS : ∀ a, stackBelow lo sp0 a → S.mem a)
    (hbuf : ∀ b a, InRange buf len a → IsRw (X b).mem a ∧ ¬ stackBelow lo sp0 a)
    (hb48 : buf.toNat + len ≤ 2 ^ 48) (hout : ∀ b, StdoutOk (X b))
    (h : ∀ U : Bool → State, XI S U → (∀ b, WrEff lo sp0 len (X b) (U b)) →
      (∀ b, (U b).pc = ra) → TReach k St U Q) :
    TReach k St X Q := by
  let pp : PlainArgs IoArgs := { sec := pubIo S, stackLo := lo, arg := { buf := buf, n := len, off := 0 } }
  have hlowX : LowEq pp.sec (X false) (X true) :=
    lowEq_pubRegs (fun i => i = 0#5 ∨ i = 1#5 ∨ i = 2#5 ∨ i = 30#5) (fun i hi => by
      rcases hi with rfl | rfl | rfl | rfl
      · exact (hx0 false).trans (hx0 true).symm
      · exact (hx1 false).trans (hx1 true).symm
      · exact (hx2 false).trans (hx2 true).symm
      · exact (hx30 false).trans (hx30 true).symm) hX.low
  have hlen64 : len < 2 ^ 64 := by omega
  have hrwN : ∀ b, RwN (X b).mem buf (min len maxRwCount) := fun b i hi =>
    (hbuf b _ (by
      unfold InRange
      rw [Q786.toNat_add_ofNat _ _ (by omega)]
      omega)).1
  refine xcall hio.write pp htl hX hpc (fun b => by rw [hsp b]; exact hal) ra hx30 hra hne
    (fun b => ?_) hlowX ?_
  · refine ⟨⟨⟨fun i hi _ => ?_, fun j hj => absurd hj (by simp [writeShape]; omega)⟩, by simp [writeShape],
      by simp [writeShape], by simp [writeShape], fun i hi h => ?_,
      fun h => h.2 (Or.inr (Or.inr (Or.inr rfl))), fun x hx => ?_,
      fun x hx a ha => ?_, fun x hx => by simp [writeShape] at hx,
      fun x hx a ha hs => ?_, fun x hx => by simp [writeShape] at hx, ⟨?_, ?_, fun a ha => ?_⟩⟩,
      hout b, ?_, ?_⟩
    · rcases i with _ | _ | _ | i
      · exact hx0 b
      · exact hx1 b
      · exact hx2 b
      · exact absurd hi (by simp [writeShape])
    · have hi' : i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2 := by simp [writeShape] at hi; omega
      apply h.2
      rcases hi' with e | e | e
      · exact Or.inl (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
      · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq (by rw [e]; rfl)))
      · exact Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq (by rw [e]; rfl))))
    · simp [writeShape, pp] at hx; subst hx
      exact ⟨hlen64, show buf.toNat + len ≤ 2 ^ 64 by omega⟩
    · simp [writeShape, pp] at hx; subst hx
      have hr := (hbuf b a ha).1
      exact ⟨⟨_, hr.1, rfl⟩, hr.2⟩
    · simp [writeShape, pp] at hx; subst hx
      rw [hsp b] at hs
      exact (hbuf b a ha).2 hs
    · show lo.toNat + 256 ≤ (X b).sp.toNat
      rw [hsp b]; exact hlo
    · show (X b).sp.toNat ≤ 2 ^ 48
      rw [hsp b]; exact h48
    · rw [hsp b] at ha; exact hstk b a ha
    · exact canRead_rw (hrwN b)
    · show buf.toNat + len ≤ 2 ^ 48; exact hb48
  intro U hcs hil hlowU hpost
  have hP : ∀ b, SysPost lo (fun _ => False) (X b) (U b) ∧
      (U b).regs.read 0 = len64 (min len maxRwCount) ∧
      ∃ t, (U b).os = { (X b).os with trace := t } :=
    fun b => ⟨(hpost b).2.2.1, (hpost b).2.2.2.1, _, (hpost b).2.2.2.2⟩
  have hsub : (Secrets.afterCall pp.sec (fun i => i = 0#5)
      (stackBelow pp.stackLo (X false).sp)).Sub S := by
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i _ => hcl.vhi i, fun _ => hcl.flags, fun a ha => ?_⟩
    · rcases hi with h | ⟨h, -⟩
      · exact h.1
      · exact hcl.regs i h
    · rcases hi with h | h
      · exact h
      · exact hcl.vlo i h
    · rcases ha with h | h
      · exact h
      · apply hstkS
        simp only [pp] at h; rw [hsp false] at h; exact h
  have hXU : XI S U :=
    xi_after hX hil hlowU hsub (fun b => ⟨(hpost b).1, (hpost b).2.1⟩) (fun b => (hP b).1.1.1)
  refine h U hXU (fun b => ⟨?_, fun i h1 h2 => (hP b).1.1.2.2.2.1 i h1 h2,
    fun i h1 h2 => (hP b).1.1.2.2.2.2 i h1 h2, (hP b).2.1, ?_, fun a => (hP b).1.2.2.1 a trivial,
    (hpost b).1, (hpost b).2.1, (hP b).1.2.2.2.1, (hP b).2.2⟩) (fun b => ?_)
  · rw [(hP b).1.1.2.2.1]; exact hsp b
  · refine memFrame_mono (hP b).1.2.1 fun a ha => ?_
    rcases ha with ha | ha
    · exact ha.elim
    · rw [hsp b] at ha; exact ha
  · rw [(hP b).1.1.2.1]; exact hx30 b

end Q850.Seal

end
end

section
section
/-!
# q850 (prover G): a generic inlined `write_all` loop (`wr_loop`), with explicit pc and registers

The loop `script.c`'s `write_all` compiles to when inlined, at offset `o` (address
`0x1001000 + o`), cursor `rC`, bytes left `rR`, exit `cbz` offset `offZ`:

```
o+0x00 cbz  xR, offZ              ; all written
o+0x04 mov  w0, #1
o+0x08 mov  x1, xC
o+0x0c mov  x2, xR
o+0x10 bl   write
o+0x14 cmp  x0, #0
o+0x18 add  xC, xC, x0
o+0x1c sub  xR, xR, x0
o+0x20 b.gt o
```

`write` always transfers `min left maxRwCount > 0` bytes (`IoOk.write`), so the loop never leaves by
the fall-through after `b.gt` (exit(2)); it ends at `o + offZ` with all `n` bytes written. The
caller's state is an abstract invariant `J d b w` (`d` bytes written), kept by register changes
outside `rC`, `rR` among `x19`–`x29`, and by `write`'s effect `WrEff`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- The loop's head with `d` of `n` bytes written from `u`. -/
structure WLHead (o : Nat) (rC rR : BitVec 5) (u sp0 : BitVec 64) (n d : Nat)
    (J : Nat → Bool → State → Prop) (W : Bool → State) : Prop where
  pc : ∀ b, (W b).pc = BitVec.ofNat 64 (0x1001000 + o)
  sp : ∀ b, (W b).sp = sp0
  xc : ∀ b, (W b).regs.read rC = u + BitVec.ofNat 64 d
  xr : ∀ b, (W b).regs.read rR = BitVec.ofNat 64 (n - d)
  j : ∀ b, J d b (W b)

end Q850.Seal

end
end

section
section
/-!
# q850 (prover G): the output phases' state `BK` and its transport to `BP6`

- `wcS`, `wcO`: the two inlined `write_all` loops of `do_seal_open` (status `0x1002d94`, output
  `0x1002dc8`) as `WLCode`.
- `cells_congr'`, GENERIC `br_step'`: `br_step` also allowing changes in the frame's bytes
  `[fq + 0x30, fq + 0x40)` (none of `Saved`, `mo`, `!ip`).
- `BK … w0 w` (per run, relative to the phase's first state `w0`): `BR` at `w`, memory changed since
  `w0` only below `fq` or at the status byte `fq + 0x3c`, permissions kept, `x22/x24/x25/x29` kept.
  `bk_regs`, `bk_wr` (a `write` call), `bk_st8` (the status byte store) keep it; `bk_bp6` gives `BP6`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

end Q850.Seal

end
end

section
section
/-!
# q850 (prover G): `BK` to `BP6` (`bk_bp6`), `BP5` as `BP6` (`bp5_bp6`), frame words under `BK`
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:` (prover G): `b_stat_pf`, the status byte and its `write_all`

```
1d7c cmp   w0, #0
1d80 mov   w19, w0
1d84 sub   x20, x29, #4             ; fq + 0x3c
1d88 cset  w8, ne
1d8c mov   w21, #1
1d90 sturb w8, [x29, #-4]
1d94 … write_all loop (x20 cursor, x21 left = 1), exit cbz x21 -> 1dbc
```
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:` (prover G): `b_outw_pf`, the output's `write_all` on success

```
1dbc cbz  w19, 1df4                 ; the AEAD call failed: nothing to write
1dc0 ldur x19, [x29, #-16]          ; out_len (public)
1dc4 mov  x20, x25                  ; the out buffer
1dc8 … write_all loop (x20 cursor, x19 left), exit cbz x19 -> 1df4
```
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:` (prover H): `BR` across `OPENSSL_free` (`br_free`)

GENERIC `br_free`: `BR` at the `bl OPENSSL_free` with `Lx = A ++ [blk u m] ++ B` and the call's
`HeapCallPost` (footprint and freed range the block) and allocator invariant at
`eraseIdx (p.L ++ A).length` give `BR` at the return with `Lx = A ++ B` and the block's credits
back. `nfp_free`: what the call leaves alone (the frame, the other live blocks, the queue's
statics).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

theorem pw_mid {X B : Live} {f : BitVec 64 × Nat}
    (h : (X ++ f :: B).Pairwise (fun e g => ∀ a, InRange e.1 e.2 a → ¬ InRange g.1 g.2 a)) :
    ∀ e ∈ X ++ B, ∀ a, InRange e.1 e.2 a → ¬ InRange f.1 f.2 a := by
  intro e he a ha hf
  rw [List.pairwise_append] at h
  rcases List.mem_append.1 he with he | he
  · exact h.2.2 e he f (List.mem_cons_self) a ha hf
  · rw [List.pairwise_cons] at h
    exact h.2.1.1 e he a hf ha

theorem lx_eq (L A B : Live) (f : BitVec 64 × Nat) : L ++ (A ++ [f] ++ B) = (L ++ A) ++ f :: B := by
  simp

theorem hcf_split {L : Live} {lo : BitVec 64} {w : State} {F : BitVec 64 → Prop} {a : BitVec 64}
    (h : HeapCallFp env L lo w F a) : HeapCallFp env L lo w (fun _ => False) a ∨ F a := by
  rcases h with h | h | h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr h

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:` (prover H): GENERIC `OPENSSL_free` of a body block on `BAt` (`bfree`)

`bfree`: from `BAt (addMem (drvSec p false) M)` at a `bl OPENSSL_free` (offset `obl`, `x0 = u`,
`Lx = A ++ [blk u m] ++ B`, the prefix `max m 1`) to the return with `BR` at `Lx = A ++ B`, the
secrets `M` minus the block, registers `x19`-`x29`, the frame and the other live blocks kept.
REUSABLE by any `OPENSSL_free` of a body block (also scatter/gather/do_vec).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:` (prover H): `bfree'` (free a buffer's block, its secret bytes gone) and
`bmov0` (`mov x0, xN` on `BAt`)

`bfree'`: `bfree` with the secrets `InRange u m' ∨ R` (`m' ≤ m`, `R` in the other blocks) going to
`R`. GENERIC.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:` (prover H): the last three `OPENSSL_free`s, `0x1002e04` to `0x1002e1c`

```
1e04 mov  x0, x24          ; in
1e08 bl   OPENSSL_free
1e0c mov  x0, x22          ; ad
1e10 bl   OPENSSL_free
1e14 ldr  x0, [sp, #32]    ; nonce
1e18 bl   OPENSSL_free
1e1c …
```
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

/-- A block's prefix is kept when the block's bytes are. -/
theorem pre_keep {m m' : Memory} {u : BitVec 64} {n : Nat}
    (hb : (u - 8#64).toNat + (max n 1 + 8) ≤ 2 ^ 48)
    (h : ∀ a, InRange (blk u n).1 (blk u n).2 a → m'.read8 a = m.read8 a) :
    readLe m' (u - 8#64) 8 = readLe m (u - 8#64) 8 :=
  readLe_congr fun j hj => h _ ((blk_parts0 hb).2 j hj).1

/-- A block of `Lx` is in `InLive (p.L ++ Lx)`. -/
theorem blk_live {L Lx : Live} {u : BitVec 64} {n : Nat} (he : blk u n ∈ Lx) :
    ∀ a, InRange (blk u n).1 (blk u n).2 a → InLive (L ++ Lx) a :=
  fun a ha => ⟨_, List.mem_append_right _ he, ha⟩

theorem live_mono {L A B : Live} (h : ∀ e ∈ A, e ∈ B) : ∀ a, InLive (L ++ A) a → InLive (L ++ B) a := by
  rintro a ⟨e, he, hea⟩
  refine ⟨e, ?_, hea⟩
  rcases List.mem_append.1 he with he | he
  · exact List.mem_append_left _ he
  · exact List.mem_append_right _ (h e he)

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:` (prover H): **`b_free_pf`**, the four `OPENSSL_free`s, `0x1002df4` to
`0x1002e1c`

```
1df4 ldr  w8, [sp, #28]    ; ip ? 0 : 1
1df8 cbz  w8, 1e04
1dfc mov  x0, x25          ; out (not in place)
1e00 bl   OPENSSL_free
1e04 …                     ; free3: in, ad, nonce
```
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}


end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:` (prover H): `b_fin` facts — the interpreter's step (`rep_fin`), the
contexts kept (`c_at`), `DrvBlocks` at the next parameter (`drvBlocks_next`)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

/-- `DrvBlocks` after the token: the queue's first-use blocks `N` (nonempty, off `p.L`) added. -/
theorem drvBlocks_next {N : Live} {Q' : List (BitVec 32)} (hB : DrvBlocks p)
    (hpw : (p.L ++ N).Pairwise (fun e f => ∀ a, InRange e.1 e.2 a → ¬ InRange f.1 f.2 a))
    (hne : ∀ e ∈ N, 0 < e.2) (hNL : ∀ e ∈ N, ∀ a, InRange e.1 e.2 a → ¬ InLive p.L a) :
    DrvBlocks (errNext p N Q') := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hB
  have nL : ∀ e ∈ N, e ∉ p.L := fun e he hL =>
    hNL e he e.1 (inRange_self (hne e he)) ⟨e, hL, inRange_self (hne e he)⟩
  have hpN : N.Pairwise (fun e f => ∀ a, InRange e.1 e.2 a → ¬ InRange f.1 f.2 a) :=
    (List.pairwise_append.1 hpw).2.1
  have nN : N.Nodup := by
    refine List.Pairwise.imp_of_mem ?_ hpN
    intro e f he _ h hef
    subst hef
    exact h e.1 (inRange_self (hne e he)) (inRange_self (hne e he))
  show (p.L ++ N).Nodup ∧ (p.ctxs.map SlotPub.q).Nodup ∧ (∀ e ∈ p.O ++ N, e ∈ p.L ++ N) ∧
    (∀ e ∈ p.tableBlock, e ∈ p.L ++ N ∧ e ∉ p.O ++ N) ∧
    (∀ x ∈ p.ctxs, ctxBlock x ∈ p.L ++ N ∧ ctxBlock x ∉ p.O ++ N) ∧
    ∀ e ∈ p.L ++ N, e ∈ p.O ++ N ∨ p.tableBlock = some e ∨ ∃ x ∈ p.ctxs, e = ctxBlock x
  refine ⟨?_, b2, fun e he => ?_, fun e he => ?_, fun x hx => ?_, fun e he => ?_⟩
  · exact List.nodup_append.2 ⟨b1, nN, fun a ha b hb hab => nL b hb (hab ▸ ha)⟩
  · rcases List.mem_append.1 he with h | h
    · exact List.mem_append_left _ (b3 e h)
    · exact List.mem_append_right _ h
  · obtain ⟨h1, h2⟩ := b4 e he
    refine ⟨List.mem_append_left _ h1, fun h => ?_⟩
    rcases List.mem_append.1 h with h | h
    · exact h2 h
    · exact nL e h h1
  · obtain ⟨h1, h2⟩ := b5 x hx
    refine ⟨List.mem_append_left _ h1, fun h => ?_⟩
    rcases List.mem_append.1 h with h | h
    · exact h2 h
    · exact nL _ h h1
  · rcases List.mem_append.1 he with h | h
    · rcases b6 e h with h' | h' | h'
      · exact Or.inl (List.mem_append_left _ h')
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr h')
    · exact Or.inl (List.mem_append_right _ h)

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:` (prover H): `TokPostM` at `main`'s next-token tail (`tpm_fin`)

From a body state `w` at the frees' end (`Lx = N`, `O' = p.O ++ N`, the credits less the queue's
first use, standard input `nl + ad + il` on), any state `F` with `w`'s memory, OS state and
thread pointer at `main`'s stack pointer satisfies `TokPostM` at `pNext p N Q2 (nl + ad + il)`,
provided the queue's first-use blocks are nonempty (`hne`; see the progress file: `b_fin`'s
interface lacks this fact).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:` (prover H): `b_fin_pf'` — `return 1`, the epilogue, `main`'s `cbnz`, the
next-token tail

```
1002e1c mov  w0, #1
1002e20 b    10029bc            ; dso_epi, ret to 0x1001bb0
1001bb0 cbnz w0, 1001c24        ; next_tail19
```
`b_fin_pf'` has `b_fin`'s type plus the hypothesis `hne : ∀ e ∈ N, 0 < e.2` (the queue's
first-use blocks are nonempty), which `DrvBlocks` at the next parameter (`(p.L ++ N).Nodup`)
needs and which `b_fin`'s interface does not carry (see the progress file).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:`: `dso_body` assembled from the proved phases
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {sealing : Bool} {Y : Bool → State} {si nl ad il mo : Nat} {ip : Bool}

end Q850.Seal

end
end

section
section
/-!
# q850 `gather:`: the body's state `GR` at `GAt` and under steps (port of SealBP1/SealBA1)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New Q850.Seal

namespace Q850.Gat

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {Y : Bool → State} {si nl ad il tl : Nat} {ip : Bool}

/-- The slot's public entry. -/
theorem gsq_facts (hY : GAt p s Y si nl ad il tl ip) :
    ∃ y, p.slots[si]? = some (some y) ∧ y.zeroed = false ∧ y ∈ p.ctxs ∧ sq p si = y.q ∧
      si < p.slots.length := by
  obtain ⟨y, hy, hz⟩ := hY.live
  refine ⟨y, hy, hz, ?_, by simp [sq, hy], ?_⟩
  · unfold DrvArgs.ctxs
    rw [List.mem_filterMap]
    exact ⟨some y, List.mem_of_getElem? hy, rfl⟩
  · rcases Nat.lt_or_ge si p.slots.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hy
      cases hy

/-- `main`'s frame is below `2^48`. -/
theorem g48 (hz : GEnv k H E C env p s Y si nl ad il tl ip) : p.sp.toNat + 0x100 ≤ 2 ^ 48 :=
  (tokEntry_drvMem hz.he false).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem gR_frame (h48 : p.sp.toNat + 0x100 ≤ 2 ^ 48) {a : BitVec 64} (h : gR p a) : MainFrame p a := by
  have e : (p.sp + 0x58#64).toNat = p.sp.toNat + 0x58 := toNat_add_ofNat _ 0x58 (by omega)
  unfold gR InRange at h; rw [e] at h; unfold MainFrame InRange mainFrameSize; omega

theorem gLoc_frame (h48 : p.sp.toNat + 0x100 ≤ 2 ^ 48) {a : BitVec 64} (h : GLoc p a) : MainFrame p a := by
  have e1 : (p.sp + 0x60#64).toNat = p.sp.toNat + 0x60 := toNat_add_ofNat _ 0x60 (by omega)
  have e2 : (p.sp + 0x98#64).toNat = p.sp.toNat + 0x98 := toNat_add_ofNat _ 0x98 (by omega)
  unfold GLoc InRange at h; rw [e1, e2] at h; unfold MainFrame InRange mainFrameSize; omega

theorem gR_locals (h48 : p.sp.toNat + 0x100 ≤ 2 ^ 48) {a : BitVec 64} (h : gR p a) : MainLocals p a := by
  have e : (p.sp + 0x58#64).toNat = p.sp.toNat + 0x58 := toNat_add_ofNat _ 0x58 (by omega)
  unfold gR InRange at h; rw [e] at h; unfold MainLocals InRange mainLocalsSize; omega

theorem gLoc_locals (h48 : p.sp.toNat + 0x100 ≤ 2 ^ 48) {a : BitVec 64} (h : GLoc p a) : MainLocals p a := by
  have e1 : (p.sp + 0x60#64).toNat = p.sp.toNat + 0x60 := toNat_add_ofNat _ 0x60 (by omega)
  have e2 : (p.sp + 0x98#64).toNat = p.sp.toNat + 0x98 := toNat_add_ofNat _ 0x98 (by omega)
  unfold GLoc InRange at h; rw [e1, e2] at h; unfold MainLocals InRange mainLocalsSize; omega

/-- Facts of the token's entry. -/
theorem glf (hz : GEnv k H E C env p s Y si nl ad il tl ip) :
    (∀ a, InLive p.L a → ¬ env.others a ∧ ¬ InImage a) ∧
    (∀ a, DrvScratch p a → env.others a ∧ ¬ InImage a) ∧
    (∀ x ∈ p.ctxs, ∀ a, CtxObj x.q a → InLive p.L a) ∧
    (∀ a, InLive p.O a → InLive p.L a) ∧
    (∀ a, MainFrame p a → env.others a ∧ ¬ InImage a) := by
  have hd := tokEntry_drvMem hz.he false
  obtain ⟨-, -, dH, -, dB, -, -, -, -, -, -, -, -, -, -, -, -, -, -, dReg, -⟩ := hd
  have hl := hz.hH.live env p.L p.R p.b p.n p.t (s false) dH
  exact ⟨fun a ⟨e, he, ha⟩ => ⟨((hl.2 e he).2 a ha).2.1, ((hl.2 e he).2 a ha).2.2⟩,
    fun a ha => ⟨(dReg a (Or.inr ha)).1, env.others_offImage a (dReg a (Or.inr ha)).1⟩,
    fun x hx a ha => (ctxObj_live hz.hH (tokEntry_drvMem hz.he false) hx ha).1,
    fun a ⟨e, he, ha⟩ => ⟨e, dB.2.2.1 e he, ha⟩,
    fun a ha => ⟨(dReg a (Or.inl ha)).1, env.others_offImage a (dReg a (Or.inl ha)).1⟩⟩

/-- `XI` at the parsed token. -/
theorem gxi_Y (hz : GEnv k H E C env p s Y si nl ad il tl ip) : XI (drvSec p false) Y := by
  obtain ⟨g, il', _, en, _, _, _, _, low⟩ := hz.hY.w
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, _, _, l10, l11, l12, l13, l14, l15⟩ := low
  exact ⟨fun b => g b, il', en, ⟨l1, l2, l3, l4, l5, l6, l7, by rw [hz.hY.sp, hz.hY.sp],
    by rw [hz.hY.pc, hz.hY.pc], l10, l11, l12, l13, l14, l15⟩⟩

/-- `GR` at the parsed token. -/
theorem gr0 (hz : GEnv k H E C env p s Y si nl ad il tl ip) (b : Bool) :
    GR H E C env p si (Y b) [] p.O p.Q p.b p.n p.t 0 (Y b) := by
  have hd := tokEntry_drvMem hz.he b
  have hw := hz.hY.w
  have h48 := g48 hz
  obtain ⟨-, -, dH, dE, dB, -, -, -, -, -, -, -, -, -, -, -, -, dIn, -, dReg, -⟩ := hd
  have hos : (Y b).os = (s b).os := hw.os b
  have hpv := hw.pv b
  have hfr := hw.fr b
  have htp : (Y b).tpidrEl0 = (s b).tpidrEl0 := hw.tp b
  have hl := hz.hH.live env p.L p.R p.b p.n p.t (s b) dH
  have hnot : ∀ a, ¬ env.others a → (Y b).mem.read8 a = (s b).mem.read8 a := fun a ha =>
    (hfr a (fun h => ha (by
      rcases h with h | h
      · exact (dReg a (Or.inr h)).1
      · exact (dReg a (Or.inl (gR_frame h48 h))).1))).2.2
  refine ⟨hz.hY.sp b, ?_, ?_, fun e he => by simp at he, memFrame_refl _ _, fun a _ => ⟨rfl, rfl⟩,
    ⟨rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩, fun x _ c h => h, rfl, rfl, fun _ _ => rfl, ?_, ?_,
    ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  · rw [List.append_nil]
    exact hz.hH.frame env p.L p.R p.b p.n p.t (s b) (Y b) dH ⟨fun a => hpv a,
      fun a _ ho _ => hnot a ho, by rw [hos], by rw [hos],
      by show (Y b).os.physMemAvail = (s b).os.physMemAvail; rw [hos], htp⟩
  · refine hz.hE.frame env p.O p.Q (s b) (Y b) dE ⟨fun a ha => ⟨(hpv a).1, (hpv a).2, hnot a ?_⟩, htp⟩
    rcases ha with ha | ⟨e, he, ha⟩
    · exact fun ho => env.others_offImage a ho (errStatic_image ha)
    · exact ((hl.2 e (dB.2.2.1 e he)).2 a ha).2.1
  · obtain ⟨e, h1, -, -, h4⟩ := dIn
    refine ⟨e, by rw [hos]; exact h1, ?_⟩
    rw [hos, h1, Nat.add_zero, ← h4]
  · rw [hos, Nat.add_zero]; exact hz.hsp b

/-- GENERIC: `GR` survives a step changing memory only in `F` (the scratch stack, the body's
locals `GLoc`, or the body's blocks off the queue's), keeping permissions, `tpidr`, `sp` and the
OS state except standard input's offset. -/
theorem gr_step (hz : GEnv k H E C env p s Y si nl ad il tl ip) {b : Bool}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c c' : Nat} {w w' : State}
    (hr : GR H E C env p si (Y b) Lx O' Q' bb nn tt c w)
    (hO' : ∀ a, InLive O' a → InLive (p.L ++ Lx) a)
    {F : BitVec 64 → Prop}
    (hF : ∀ a, F a → (DrvScratch p a ∨ GLoc p a) ∨ (InLive Lx a ∧ ¬ InLive O' a))
    (hmf : MemFrame F w w')
    (hpv : ∀ a, w'.mem.perm a = w.mem.perm a ∧ w'.mem.vmMeta a = w.mem.vmMeta a)
    (htp : w'.tpidrEl0 = w.tpidrEl0) (hsp : w'.sp = w.sp)
    (hos : w'.os.brk = w.os.brk ∧ w'.os.brkStart = w.os.brkStart ∧
      w'.os.physMemAvail = w.os.physMemAvail ∧ w'.os.sigActions = w.os.sigActions ∧
      w'.os.sigAltStack = w.os.sigAltStack ∧ w'.os.sigMask = w.os.sigMask ∧
      w'.os.sigPending = w.os.sigPending)
    (hfs : w'.os.fs.stdin = w.os.fs.stdin ∧ w'.os.fs.entries = w.os.fs.entries ∧
      ∀ fd, fd ≠ 0#64 → w'.os.fs.fds fd = w.os.fs.fds fd)
    (hfd0 : ∃ e, (Y b).os.fs.fds 0#64 = some e ∧
      w'.os.fs.fds 0#64 = some { e with offset := p.pos + c' })
    (hcle : p.pos + c' ≤ (Y b).os.fs.stdin.length) :
    GR H E C env p si (Y b) Lx O' Q' bb nn tt c' w' := by
  obtain ⟨hLo, hSc, hCx, -, hMF⟩ := glf hz
  have h48 := g48 hz
  have hl := hz.hH.live env _ _ _ _ _ w hr.inv
  have hLo' : ∀ a, InLive (p.L ++ Lx) a → ¬ env.others a := fun a ⟨e, he, ha⟩ =>
    ((hl.2 e he).2 a ha).2.1
  have hLx : ∀ a, InLive Lx a → ¬ env.others a ∧ ¬ InImage a ∧ ¬ InLive p.L a := fun a ⟨e, he, ha⟩ =>
    ⟨(hr.lx e he a ha).2.1, (hr.lx e he a ha).2.2, (hr.lx e he a ha).1⟩
  have hSG : ∀ a, DrvScratch p a ∨ GLoc p a → env.others a ∧ ¬ InImage a := fun a h => by
    rcases h with h | h
    · exact hSc a h
    · exact hMF a (gLoc_frame h48 h)
  have hFo : ∀ a, F a → ¬ InImage a := fun a ha => by
    rcases hF a ha with h | h
    · exact (hSG a h).2
    · exact (hLx a h.1).2.1
  have hkeep : ∀ a, ¬ F a → w'.mem.read8 a = w.mem.read8 a := fun a ha => (hmf a ha).2.2
  refine ⟨hsp.trans hr.sp, ?_, ?_, hr.lx, ?_, fun a ha => ⟨(hpv a).1.trans (hr.pk a ha).1,
    (hpv a).2.trans (hr.pk a ha).2⟩, ⟨htp.trans hr.ek.1, fun a ha => ⟨(hpv a).1.trans (hr.ek.2.1 a ha).1,
    (hpv a).2.trans (hr.ek.2.1 a ha).2⟩, fun a ha => (hkeep a (fun hf => hFo a hf (frozen_image ha))).trans
    (hr.ek.2.2 a ha)⟩, fun x hx c h => ?_, hfs.1.trans hr.stdin, hfs.2.1.trans hr.entries,
    fun fd h => (hfs.2.2 fd h).trans (hr.fds fd h), hfd0, hcle,
    ⟨hos.2.1.trans hr.osk.1, hos.2.2.2.1.trans hr.osk.2.1, hos.2.2.2.2.1.trans hr.osk.2.2.1,
      hos.2.2.2.2.2.1.trans hr.osk.2.2.2.1, hos.2.2.2.2.2.2.trans hr.osk.2.2.2.2⟩⟩
  · refine hz.hH.frame env _ _ _ _ _ w w' hr.inv ⟨hpv, fun a hL ho _ => hkeep a (fun ha => ?_),
      hos.1, hos.2.1, hos.2.2.1, htp⟩
    rcases hF a ha with h | h
    · exact ho (hSG a h).1
    · exact hL (inLive_r h.1)
  · refine hz.hE.frame env O' Q' w w' hr.einv ⟨fun a ha => ⟨(hpv a).1, (hpv a).2, hkeep a (fun hf => ?_)⟩, htp⟩
    rcases ha with ha | ha
    · exact hFo a hf (errStatic_image ha)
    · rcases hF a hf with h | h
      · exact hLo' a (hO' a ha) (hSG a h).1
      · exact h.2 ha
  · refine memFrame_mono (memFrame_trans hr.mf hmf) fun a ha => ?_
    rcases ha with h | h
    · exact h
    · rcases hF a h with h | h
      · rcases h with h | h
        · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr h
      · exact Or.inl (Or.inl ⟨(hLx a h.1).2.2, (hLx a h.1).1, (hLx a h.1).2.1⟩)
  · refine hz.hC.frame env x.q c w w' (hr.ck x hx c h) fun a ha => ⟨(hpv a).1, (hpv a).2,
      hkeep a fun hf => ?_⟩
    rcases hF a hf with h | h
    · exact (hLo a (hCx x hx a ha)).1 (hSG a h).1
    · exact (hLx a h.1).2.2 (hCx x hx a ha)

/-- `GR` survives a change of registers, `pc` and flags. -/
theorem gr_regs (hz : GEnv k H E C env p s Y si nl ad il tl ip) {b : Bool}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : GR H E C env p si (Y b) Lx O' Q' bb nn tt c w)
    (hO' : ∀ a, InLive O' a → InLive (p.L ++ Lx) a) (R : RegFile) (pc' : BitVec 64) (ps : PState) :
    GR H E C env p si (Y b) Lx O' Q' bb nn tt c { w with regs := R, pc := pc', pstate := ps } :=
  gr_step hz hr hO' (F := fun _ => False) (fun _ h => h.elim) (memFrame_refl _ _)
    (fun _ => ⟨rfl, rfl⟩) rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, fun _ _ => rfl⟩
    hr.fd0 hr.cle

/-- `GR` survives a change of registers and `pc`. -/
theorem gr_regs' (hz : GEnv k H E C env p s Y si nl ad il tl ip) {b : Bool}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : GR H E C env p si (Y b) Lx O' Q' bb nn tt c w)
    (hO' : ∀ a, InLive O' a → InLive (p.L ++ Lx) a) (R : RegFile) (pc' : BitVec 64) :
    GR H E C env p si (Y b) Lx O' Q' bb nn tt c { w with regs := R, pc := pc' } :=
  gr_regs hz hr hO' R pc' w.pstate

/-- The queue's blocks at the parsed token lie in `p.L`. -/
theorem gO0 (hz : GEnv k H E C env p s Y si nl ad il tl ip) (Lx : Live) :
    ∀ a, InLive p.O a → InLive (p.L ++ Lx) a := fun a h => inLive_l ((glf hz).2.2.2.1 a h)

/-- The slot's context object lies in a live block outside the queue's. -/
theorem gsq_live (hz : GEnv k H E C env p s Y si nl ad il tl ip) (b : Bool) :
    ∀ a, CtxObj (sq p si) a → InLive p.L a ∧ ¬ InLive p.O a := by
  obtain ⟨y, -, -, hy, hq, -⟩ := gsq_facts hz.hY
  rw [hq]
  exact fun a ha => ctxObj_live hz.hH (tokEntry_drvMem hz.he b) hy ha

/-- The frame since the token's entry. -/
theorem gfr (hz : GEnv k H E C env p s Y si nl ad il tl ip) {b : Bool}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : GR H E C env p si (Y b) Lx O' Q' bb nn tt c w) :
    MemFrame (fun a => gR p a ∨ GFp env p (sq p si) a) (s b) w ∧
    PermKept (fun a => env.others a ∨ InImage a ∨ InLive p.L a) (s b) w ∧
    w.tpidrEl0 = (s b).tpidrEl0 ∧ w.os.fs.stdin = (s b).os.fs.stdin := by
  have hw := hz.hY.w
  have hos : (Y b).os = (s b).os := hw.os b
  refine ⟨fun a ha => ?_, fun a ha => ?_, ?_, by rw [hr.stdin, hos]⟩
  · have h1 := hr.mf a (fun h => ha (Or.inr h))
    have h2 := hw.fr b a (fun h => by
      rcases h with h | h
      · exact ha (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl h)))))
      · exact ha (Or.inl h))
    exact ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩
  · have h1 := hr.pk a ha
    have h2 := hw.pv b a
    exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  · rw [hr.ek.1]; exact hw.tp b

/-- The scratch stack and `main`'s frame at a body state. -/
theorem g_scr (hz : GEnv k H E C env p s Y si nl ad il tl ip) {b : Bool}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : GR H E C env p si (Y b) Lx O' Q' bb nn tt c w) :
    ∀ a, DrvScratch p a ∨ MainFrame p a → IsRw w.mem a ∧ ¬ InImage a ∧ env.others a := by
  intro a ha
  have hd := tokEntry_drvMem hz.he b
  have hreg := (hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a (Or.symm ha))
  have hpk := (gfr hz hr).2.1 a (Or.inl hreg.1)
  exact ⟨isRw_of_pv hpk.1 hpk.2 hreg.2, env.others_offImage a hreg.1, hreg.1⟩

/-- Any context of the token's entry, at `Y`. -/
theorem gc_at (hz : GEnv k H E C env p s Y si nl ad il tl ip) (b : Bool) {x : SlotPub}
    (hx : x ∈ p.ctxs) {c : Ctx} (hc : C env x.q c (s b)) : C env x.q c (Y b) := by
  have hd := tokEntry_drvMem hz.he b
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreg, -⟩ := tokEntry_drvMem hz.he b
  have hl := fun a (ha : CtxObj x.q a) => ctxObj_live hz.hH hd hx ha
  have hn := bfp_not hz.hH hd (q := x.q) hl
  refine hz.hC.frame env _ c (s b) (Y b) hc fun a ha => hz.hY.w.fr b a fun h => ?_
  have hL := (hl a ha).1
  have hno := (hn.2.2.2 a hL).1
  rcases h with h | h
  · exact hno (hreg a (Or.inr h)).1
  · exact hno (hreg a (Or.inl (gR_frame (g48 hz) h))).1

end Q850.Gat

end
end

section
section
/-!
# q850 `gather:`: `g_fin` (`0x10028f8`) — argv back in `x25`, `x26 = newStrAddr`, `b 0x1001c24`,
`next_tail'` (port of SealBQ6-8)

```
10028f8 ldur x25, [x29, #-56]
10028fc adrp x26, 1000000
1002900 add  x26, x26, #0x30c
1002904 b    1001c24
```
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New Q850.Seal

namespace Q850.Gat

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {Y : Bool → State} {si nl ad il tl : Nat} {ip : Bool}

/-- The driver's globals at a body state. -/
theorem gb_glob (hz : GEnv k H E C env p s Y si nl ad il tl ip) {b : Bool}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : GR H E C env p si (Y b) Lx O' Q' bb nn tt c w) :
    ∀ a, KeptImg a → w.mem.read8 a = (s b).mem.read8 a := by
  intro a ha
  have hd := tokEntry_drvMem hz.he b
  have hn := bfp_not hz.hH hd (gsq_live hz b)
  have hMF := (glf hz).2.2.2.2
  refine ((gfr hz hr).1 a ?_).2.2
  rintro (h | h | h)
  · exact (hMF a (gR_frame (g48 hz) h)).2 ha.1
  · exact hn.2.1 a ha h
  · exact (hMF a (gLoc_frame (g48 hz) h)).2 ha.1

theorem takeAll4 (stdin : Bytes) (st : St) (a b c d : Nat) (h : st.pos + a + b + c + d ≤ stdin.length) :
    takeAll stdin st [a, b, c, d] = some ([(stdin.drop st.pos).take a, (stdin.drop (st.pos + a)).take b,
      (stdin.drop (st.pos + a + b)).take c, (stdin.drop (st.pos + a + b + c)).take d],
      { st with pos := st.pos + a + b + c + d }) := by
  have h1 : st.pos + a ≤ stdin.length := by omega
  have h2 : st.pos + a + b ≤ stdin.length := by omega
  have h3 : st.pos + a + b + c ≤ stdin.length := by omega
  simp [takeAll, take?, h1, h2, h3, h]

/-- **The interpreter's step** on the token, to a state the body state `w` represents. -/
theorem grep_fin (hz : GEnv k H E C env p s Y si nl ad il tl ip) {b : Bool}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt : Nat} {w : State}
    (hr : GR H E C env p si (Y b) Lx O' Q' bb nn tt (nl + ad + il + tl) w) (N : Live)
    (Q2 : List (BitVec 32)) :
    ∀ st, DrvRep C env p (s b) st → ∃ st' v, tokStep (s b).os.fs.stdin st p.tok = some (st', v) ∧
      DrvRep C env (pNext p N Q2 (nl + ad + il + tl)) w st' := by
  intro st hst
  obtain ⟨y, hy, hyz, -, -, -⟩ := gsq_facts hz.hY
  obtain ⟨c, hc, -, -, -, hcz⟩ := Q804.Slotop.drvRep_slot' hst hy
  have hcz' : c.zeroed = false := hcz.trans hyz
  have hle : st.pos + nl + ad + il + tl ≤ (s b).os.fs.stdin.length := by
    have := hr.cle
    rw [hz.hY.w.os b] at this
    rw [hst.1]; omega
  have hbs := takeAll4 (s b).os.fs.stdin st nl ad il tl hle
  have hrep : DrvRep C env (pNext p N Q2 (nl + ad + il + tl)) w
      { st with pos := st.pos + nl + ad + il + tl } := by
    refine ⟨by show st.pos + nl + ad + il + tl = p.pos + (nl + ad + il + tl); rw [hst.1]; omega,
      hst.2.1, fun x hx => ?_⟩
    have hr0 := hst.2.2 x hx
    obtain ⟨x1, x2⟩ := x
    cases x1 with
    | none => cases x2 <;> simpa [SlotRep] using hr0
    | some y' =>
      cases x2 with
      | none => simp [SlotRep] at hr0
      | some c' =>
        obtain ⟨h1, r2, r3, r4⟩ := hr0
        have hy' : y' ∈ p.ctxs := mem_ctxs (List.of_mem_zip hx).1
        exact ⟨hr.ck y' hy' c' (gc_at hz b hy' h1), r2, r3, r4⟩
  have hsl : slot? st si false = some c := by
    unfold slot?; rw [hc]; simp [hcz']
  unfold tokStep
  rw [hz.hY.tok]
  refine ⟨_, some (gatherOk c (((s b).os.fs.stdin.drop st.pos).take nl)
    (((s b).os.fs.stdin.drop (st.pos + nl)).take ad) (((s b).os.fs.stdin.drop (st.pos + nl + ad)).take il)
    (((s b).os.fs.stdin.drop (st.pos + nl + ad + il)).take tl)), ?_, hrep⟩
  simp only [Option.bind_some, stepTok, hsl, hbs]
  rfl

/-- `TokPostM` at `main`'s next-token tail. -/
theorem gtpm_fin (hz : GEnv k H E C env p s Y si nl ad il tl ip) {N : Live}
    {Q2 : List (BitVec 32)} (hne : ∀ e ∈ N, 0 < e.2) (hN : p.O ≠ [] → N = []) {b : Bool}
    {w F : State}
    (hr : GR H E C env p si (Y b) N (p.O ++ N) Q2 (p.b - firstOf N * errFirstPhys)
      (p.n - firstOf N * errFirstCount) (p.t - firstOf N * errFirstBytes) (nl + ad + il + tl) w)
    (hFm : F.mem = w.mem) (hFtp : F.tpidrEl0 = w.tpidrEl0) (hFos : F.os = w.os)
    (hFsp : F.sp = p.sp) (hFst : F.status = .Running) (hFdit : F.dit = true) :
    TokPostM H E env p (pNext p N Q2 (nl + ad + il + tl)) (s b) F := by
  have hd := tokEntry_drvMem hz.he b
  have h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48 := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have h48' := g48 hz
  have hreg := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsp0 : (s b).sp = p.sp := hd.2.1
  obtain ⟨y, -, -, hyc, hq, -⟩ := gsq_facts hz.hY
  have hn := bfp_not hz.hH hd (gsq_live hz b)
  obtain ⟨hmf, hpk, htp, hstd⟩ := gfr hz hr
  have hos : (Y b).os = (s b).os := hz.hY.w.os b
  have hOL := (glf hz).2.2.2.1
  have hLo := (glf hz).1
  have hpr := hz.he.2.2.2.2.1 b
  have hcr : drvNeedPhys p ≤ p.b ∧ drvNeedCount p ≤ p.n ∧ drvNeedBytes p ≤ p.t :=
    ⟨hpr.2.1, hpr.2.2.1, hpr.2.2.2.1⟩
  have hHF : ∀ G : State, G.mem = w.mem → G.os.brk = w.os.brk → G.os.brkStart = w.os.brkStart →
      G.os.physMemAvail = w.os.physMemAvail → G.tpidrEl0 = w.tpidrEl0 →
      H env (p.L ++ N) p.R (p.b - firstOf N * errFirstPhys) (p.n - firstOf N * errFirstCount)
        (p.t - firstOf N * errFirstBytes) G := fun G hm h1 h2 h3 h4 =>
    hz.hH.frame env _ _ _ _ _ w G hr.inv ⟨fun a => by rw [hm]; exact ⟨rfl, rfl⟩,
      fun a _ _ _ => by rw [hm], h1, h2, h3, h4⟩
  have hEF : ∀ G : State, G.mem = w.mem → G.tpidrEl0 = w.tpidrEl0 → E env (p.O ++ N) Q2 G :=
    fun G hm h4 => hz.hE.frame env _ _ w G hr.einv ⟨fun a _ => by rw [hm]; exact ⟨rfl, rfl, rfl⟩, h4⟩
  have hpw := (hz.hH.live env _ _ _ _ _ w hr.inv).1
  have hB' : DrvBlocks (errNext p N Q2) :=
    drvBlocks_next hd.2.2.2.2.1 hpw hne (fun e he a ha => (hr.lx e he a ha).1)
  have kF : ∀ a, ¬ (gR p a ∨ GFp env p (sq p si) a) → F.mem.read8 a = (s b).mem.read8 a :=
    fun a ha => by rw [hFm]; exact (hmf a ha).2.2
  let F' : State := { F with os := { F.os with fs := (s b).os.fs } }
  have hDM := drvMem_genCtx hz.hH hd hyc (p.L ++ N) (p.O ++ N) _ _ _ Q2
    (hHF F' hFm (by show F.os.brk = _; rw [hFos]) (by show F.os.brkStart = _; rw [hFos])
      (by show F.os.physMemAvail = _; rw [hFos]) hFtp)
    (hEF F' hFm hFtp) hB' hFst (hFsp.trans hsp0.symm)
    (fun a ha => by
      show F.mem.perm a = _ ∧ F.mem.vmMeta a = _
      rw [hFm]
      rcases ha with ha | ha | ha
      · exact hpk a (Or.inl ha)
      · exact hpk a (Or.inr (Or.inl ha))
      · exact hpk a (Or.inr (Or.inr ha.1)))
    (fun a ho hns => kF a (fun h => by
      rcases h with h | h | h
      · exact hns (Or.inl (gR_frame h48' h))
      · exact hn.1 a ho (fun h' => hns (Or.inr h')) h
      · exact hns (Or.inl (gLoc_frame h48' h))))
    (fun a ha => by show F.mem.read8 a = _; rw [hFm]; exact gb_glob hz hr a ha)
    (fun a hL hO hc => kF a (fun h => by
      rcases h with h | h | h
      · exact (hLo a hL).1 (hreg a (Or.inl (gR_frame h48' h))).1
      · exact hn.2.2.1 a hL hO (by rw [hq]; exact hc) h
      · exact (hLo a hL).1 (hreg a (Or.inl (gLoc_frame h48' h))).1))
    rfl (hFtp.trans htp)
  obtain ⟨-, -, -, -, dB, dPre, dHk, dEnv, dSl, dNs, dCap, dLe, dC0, dEnt, dArgv, dAb, dPb,
    -, -, dReg, dAo, dDis, dExit, dAl, dLo, dHi⟩ := hDM
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, dIn, dOut, -⟩ := hd
  have hcrd : p.b + drvUsedPhys p ≤ (errNext p N Q2).b + drvUsedPhys (errNext p N Q2) ∧
      p.n + drvUsedCount p ≤ (errNext p N Q2).n + drvUsedCount (errNext p N Q2) ∧
      p.t + drvUsedBytes p ≤ (errNext p N Q2).t + drvUsedBytes (errNext p N Q2) := by
    by_cases hN0 : N = []
    · subst hN0
      simp [errNext, firstOf, drvUsedPhys, drvUsedCount, drvUsedBytes, DrvArgs.tableBlock,
        DrvArgs.ctxs]
    · have hO : p.O = [] := Classical.byContradiction fun h => hN0 (hN h)
      have hcr' := hcr
      simp only [drvNeedPhys, drvNeedCount, drvNeedBytes, errIfFirst, hO, if_true] at hcr'
      simp only [errNext, firstOf, hN0, if_false, drvUsedPhys, drvUsedCount, drvUsedBytes, hO,
        List.nil_append, if_true, DrvArgs.tableBlock, DrvArgs.ctxs]
      omega
  refine ⟨⟨fun a ha => ?_, hFtp.trans htp, ?_, ?_, ?_, fun fd h0 _ => ?_, ?_, ?_, ?_, ?_⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, hFdit.trans (tokEntry_drvAt hz.he b).2.1.symm, Or.inl rfl,
    hcrd.1, hcrd.2.1, hcrd.2.2,
    ⟨hFst, hFsp, hHF F hFm (by rw [hFos]) (by rw [hFos]) (by rw [hFos]) hFtp, hEF F hFm hFtp, dB, dPre,
      dHk, dEnv, dSl, dNs, dCap, dLe, dC0, dEnt, dArgv, dAb, dPb, ?_, ?_, dReg, dAo, dDis, dExit, dAl,
      dLo, dHi⟩⟩
  · rw [hFm]
    refine (hmf a fun h => ha ?_)
    rcases h with h | h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inl (gR_locals h48' h))))
    · rcases h with h | h | h | h | h | h | h
      · exact Or.inl ⟨h.2.1, h.2.2⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inl (hLo a (hOL a h))
      · exact Or.inl (hLo a (gsq_live hz b a h).1)
    · exact Or.inr (Or.inr (Or.inr (Or.inl (gLoc_locals h48' h))))
  · rw [hFos, hr.osk.1, hos]
  · rw [hFos, hr.entries, hos]
  · rw [hFos, hstd]
  · rw [hFos, hr.fds fd h0, hos]
  · rw [hFos, hr.osk.2.1, hos]
  · rw [hFos, hr.osk.2.2.1, hos]
  · rw [hFos, hr.osk.2.2.2.1, hos]
  · rw [hFos, hr.osk.2.2.2.2, hos]
  · obtain ⟨e, he1, he2⟩ := hr.fd0
    obtain ⟨e0, h1, h2, h3, h4⟩ := dIn
    rw [hos, h1] at he1
    cases he1
    exact ⟨{ e with offset := p.pos + (nl + ad + il + tl) }, by rw [hFos]; exact he2, h2, h3, rfl⟩
  · rw [hFos, hr.fds 1#64 (by decide), hos]; exact dOut

end Q850.Gat

end
end

section
section
/-!
# q850 `gather:`: XI step helpers for `main`'s code (any offset other than the loop head and
the epilogue; Seal's `xLp`/`xR` assume offsets past `0x1950`)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New Q850.Seal

namespace Q850.Gat

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem gnl (o : Nat) (h1 : 0x760 ≤ o) (h2 : o < 0x3000) (h3 : o ≠ 0x194c) :
    BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue := by
  constructor <;> intro e <;> have := congrArg BitVec.toNat e <;>
    simp [loopHead, mainEpilogue] at this <;> omega

/-- A load of a value `v` common to both runs, into any register. -/
theorem xLg {S : Secrets} (htl : TokLike St)
    (o : Nat) (w : Width) (sz : MemWidth) (d : BitVec 5) (addr : AddrMode) (ea v : BitVec 64)
    (hdec : decode (word o) = some (.ldr w sz false (.gpr d) addr))
    (h1 : 0x760 ≤ o) (h2 : o < 0x3000) (h3 : o ≠ 0x194c) (h4 : o % 4 = 0) (hd : (d == 31#5) = false)
    {T : Bool → State} (hX : XI S T) (hpc : ∀ b, (T b).pc = pcO o)
    (hal : ∀ b, checkAddrSPAligned (T b) addr = true)
    (hea : ∀ b, evalAddrMode (T b) addr = (ea, none))
    (hr : ∀ b, (T b).mem.canRead ea sz.bytes = true)
    (hv : ∀ b, ldVal w ((T b).mem.readSized sz false ea) = v)
    (h : XI S (fun b => { T b with regs := (T b).regs.write d v, pc := pcO (o + 4) }) →
      TReach k St (fun b => { T b with regs := (T b).regs.write d v, pc := pcO (o + 4) }) Q) :
    TReach k St T Q := by
  refine tstepLdr (pcO o) o w sz d addr ea (fun _ => v) hdec rfl (by omega) h4 hd hX.good hpc
    (fun b => not_stop htl (hX.good b).2.1 (by rw [hpc b]; exact (gnl o h1 h2 h3).1)
      (by rw [hpc b]; exact (gnl o h1 h2 h3).2)) hal hea hr hv ?_
  rw [pc_add4 _ o rfl]
  exact h (xi_regs' hX _ _ (pubw (R := fun b => (T b).regs) (fun i hi => hX.low.1 i hi) d
    (fun _ => v) (fun _ => rfl)))

/-- A register write of a value `v` common to both runs, into any register. -/
theorem xRg {S : Secrets} (htl : TokLike St)
    (o : Nat) (i : Instr) (d : BitVec 5) (v : BitVec 64)
    (hdec : decode (word o) = some i) (h1 : 0x760 ≤ o) (h2 : o < 0x3000) (h3 : o ≠ 0x194c)
    (h4 : o % 4 = 0)
    (hi : i ≠ .system false 0#16) (hcov : isDitCovered i = true)
    (hbase : ∀ s s' : State, instEffectsBase s s' i = [])
    {T : Bool → State} (hX : XI S T) (hpc : ∀ b, (T b).pc = pcO o)
    (hx : ∀ b, execInstPure i (T b) = { T b with regs := (T b).regs.write d v, pc := pcO (o + 4) })
    (h : XI S (fun b => { T b with regs := (T b).regs.write d v, pc := pcO (o + 4) }) →
      TReach k St (fun b => { T b with regs := (T b).regs.write d v, pc := pcO (o + 4) }) Q) :
    TReach k St T Q :=
  xstepR' htl o i (fun b => (T b).regs.write d v) (pcO (o + 4)) hdec (by omega) h4 hi hcov hbase
    (gnl o h1 h2 h3) hX hpc hx (pubw (R := fun b => (T b).regs) (fun i hi => hX.low.1 i hi) d
      (fun _ => v) (fun _ => rfl)) h

end Q850.Gat

end
end

section
section
/-!
# q850 `gather:`: frame-cell facts and `g_fin_pf`
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New Q850.Seal

namespace Q850.Gat

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {Y : Bool → State} {si nl ad il tl : Nat} {ip : Bool}

/-- `main`'s frame bytes are writable at a body state. -/
theorem gm_rw (hz : GEnv k H E C env p s Y si nl ad il tl ip) {b : Bool}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : GR H E C env p si (Y b) Lx O' Q' bb nn tt c w) (o n : Nat) (h : o + n ≤ 0x100) :
    RwN w.mem (p.sp + BitVec.ofNat 64 o) n := by
  have h48 := g48 hz
  intro i hi
  have e1 : (p.sp + BitVec.ofNat 64 o).toNat = p.sp.toNat + o := toNat_add_ofNat _ _ (by omega)
  have e2 : (p.sp + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = p.sp.toNat + o + i := by
    rw [toNat_add_ofNat _ _ (by rw [e1]; omega), e1]
  refine (g_scr hz hr _ (Or.inr ?_)).1
  unfold MainFrame InRange mainFrameSize; rw [e2]; omega

/-- A byte of `main`'s frame outside `GLoc` keeps its `GAt` value. -/
theorem gm_keep (hz : GEnv k H E C env p s Y si nl ad il tl ip) {b : Bool}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : GR H E C env p si (Y b) Lx O' Q' bb nn tt c w) (a : BitVec 64) (hM : MainFrame p a)
    (hG : ¬ GLoc p a) : w.mem.read8 a = (Y b).mem.read8 a := by
  have hd := tokEntry_drvMem hz.he b
  have hn := bfp_not hz.hH hd (gsq_live hz b)
  have ho := ((glf hz).2.2.2.2 a hM).1
  refine (hr.mf a ?_).2.2
  rintro (h | h)
  · exact hn.1 a ho (mainFrame_not_scratch hM) h
  · exact hG h

/-- A 64-bit cell `[sp + o, sp + o + 8)` of `main`'s frame off `GLoc` keeps its `GAt` value. -/
theorem gm_keep64 (hz : GEnv k H E C env p s Y si nl ad il tl ip) {b : Bool}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : GR H E C env p si (Y b) Lx O' Q' bb nn tt c w) (o : Nat)
    (h1 : 0x68 ≤ o) (h2 : o + 8 ≤ 0x98) :
    w.mem.read64 (p.sp + BitVec.ofNat 64 o) = (Y b).mem.read64 (p.sp + BitVec.ofNat 64 o) := by
  have h48 := g48 hz
  refine read64_congr (P := fun a => MainFrame p a ∧ ¬ GLoc p a)
    (fun a ha => gm_keep hz hr a ha.1 ha.2) _ (fun i hi => ?_)
  have e1 : (p.sp + BitVec.ofNat 64 o).toNat = p.sp.toNat + o := toNat_add_ofNat _ _ (by omega)
  have e2 : (p.sp + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = p.sp.toNat + o + i := by
    rw [toNat_add_ofNat _ _ (by rw [e1]; omega), e1]
  have e3 : (p.sp + 0x60#64).toNat = p.sp.toNat + 0x60 := toNat_add_ofNat _ 0x60 (by omega)
  have e4 : (p.sp + 0x98#64).toNat = p.sp.toNat + 0x98 := toNat_add_ofNat _ 0x98 (by omega)
  unfold MainFrame GLoc InRange mainFrameSize; rw [e2, e3, e4]; omega

/-- The registers the body never writes are the token entry's. -/
theorem gfix_s (hz : GEnv k H E C env p s Y si nl ad il tl ip) {W : Bool → State} (hf : GFix Y W)
    (b : Bool) (i : BitVec 5) (hi : i = 20#5 ∨ i = 21#5 ∨ i = 22#5 ∨ i = 29#5) :
    (W b).regs.read i = (s b).regs.read i := by
  rw [hf b i hi]
  rcases hi with rfl | rfl | rfl | rfl <;> exact hz.hY.cs b _ (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

/-- **`g_fin`**. -/
theorem g_fin_pf (hz : GEnv k H E C env p s Y si nl ad il tl ip) {N : Live} {Q2 : List (BitVec 32)}
    {W : Bool → State} (hW : G8 H E C env p Y si nl ad il tl N Q2 W) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  have hda := tokEntry_drvAt hz.he
  have hd := tokEntry_drvMem hz.he
  have h48 := g48 hz
  have hX := hW.ba.xi
  have h29 : ∀ b, (W b).regs.read 29#5 = p.sp + 0xa0#64 := fun b =>
    (gfix_s hz hW.fx b 29#5 (by simp)).trans (hda b).2.2.2.2.2.2.2.2.1
  -- ldur x25, [x29, #-56]
  refine xLg htl 0x18f8 .W64 .X64 25#5 (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffc8#64)
    (p.sp + 0x68#64) p.argv rfl (by decide) (by decide) (by decide) (by decide) rfl hX hW.ba.pc
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((29#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      show ((W b).regs.read 29#5 + _, _) = _
      rw [h29 b, BitVec.add_assoc]; rfl)
    (fun b => canRead_rw (gm_rw hz (hW.ba.r b) 0x68 8 (by omega)))
    (fun b => by
      simp only [ldVal, Mem.readSized]
      rw [show p.sp + 0x68#64 = p.sp + BitVec.ofNat 64 0x68 from rfl,
        gm_keep64 hz (hW.ba.r b) 0x68 (by omega) (by omega)]
      rw [show p.sp + BitVec.ofNat 64 0x68 = p.sp + 0x68#64 from rfl, hz.hY.l68 b]
      exact (hda b).2.2.2.2.2.2.1) ?_
  intro hX1
  -- adrp x26, 0x1000000
  refine xRg htl 0x18fc (.adr true (.gpr 26#5) 0xffffffffffffe000#64) 26#5 0x1000000#64 rfl
    (by decide) (by decide) (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) hX1 (fun _ => rfl)
    (fun b => by rw [exec_adrp _ _ _ 0x1000000#64 rfl (by show (pcO (0x18f8 + 4) &&& 0xfffffffffffff000#64) + 0xffffffffffffe000#64 = 0x1000000#64; decide)]; rfl) ?_
  intro hX2
  -- add x26, x26, #0x30c
  refine xRg htl 0x1900 (.addSubImm .W64 .ADD (.gpr 26#5) (.gpr 26#5) 0x30c#12 false) 26#5
    0x100030c#64 rfl (by decide) (by decide) (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    hX2 (fun _ => rfl)
    (fun b => by
      rw [exec_addi _ _ _ _ rfl rfl]
      simp only [rd_write, if_true]
      rfl) ?_
  intro hX3
  -- b 0x1001c24
  refine xstepR' htl 0x1904 (.b 0xfffffffffffff320#64) _ (pcO (0x1900 + 4) + 0xfffffffffffff320#64)
    rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (gnl 0x1904 (by decide) (by decide) (by decide)) hX3 (fun _ => rfl)
    (fun b => by rw [Q786.exec_b]) (fun i hi => hX3.low.1 i hi) ?_
  intro hF
  refine next_tail' hz.hH hz.hE hz.hC hz.he (pNext p N Q2 (nl + ad + il + tl)) rfl hF.good hF.il
    (fun _ => by show pcO (0x1900 + 4) + 0xfffffffffffff320#64 = 0x1001c24#64; decide) hF.low (fun b i a1 a2 a24 a27 a19 a23 a28 => ?_)
    (fun b => ?_) (fun b => ?_)
    (fun b => gtpm_fin hz hW.nne hW.nO (hW.ba.r b) rfl rfl rfl (hW.ba.r b).sp (hF.good b).2.1
      (hF.good b).2.2)
    (fun b st hst => ?_)
  · -- the callee-saved registers
    show ((((W b).regs.write 25#5 p.argv).write 26#5 0x1000000#64).write 26#5 0x100030c#64).read i = _
    have : i = 20#5 ∨ i = 21#5 ∨ i = 22#5 ∨ i = 25#5 ∨ i = 26#5 ∨ i = 29#5 := by
      have e : i = BitVec.ofNat 5 i.toNat := by simp
      generalize i.toNat = n at e a1 a2
      subst e
      have : n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨
        n = 29 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [rd_write]; simp; exact gfix_s hz hW.fx b _ (by simp)
    · simp only [rd_write]; simp; exact gfix_s hz hW.fx b _ (by simp)
    · simp only [rd_write]; simp; exact gfix_s hz hW.fx b _ (by simp)
    · simp only [rd_write]; simp; exact (hda b).2.2.2.2.2.2.1.symm
    · simp only [rd_write]; simp; exact (hda b).2.2.2.2.2.2.2.1.symm
    · simp only [rd_write]; simp; exact gfix_s hz hW.fx b _ (by simp)
  · -- the loop index's slot
    show (W b).mem.read64 (p.sp + 0x70#64) = BitVec.ofNat 64 p.i
    rw [show p.sp + 0x70#64 = p.sp + BitVec.ofNat 64 0x70 from rfl,
      gm_keep64 hz (hW.ba.r b) 0x70 (by omega) (by omega)]
    exact hz.hY.l70 b
  · -- argc
    show readLe (W b).mem (p.sp + 0x78#64) 8 = p.args.length + 1
    rw [← (hda b).2.2.2.2.2.2.2.2.2.1]
    have hn := bfp_not hz.hH (hd b) (gsq_live hz b)
    refine readLe_congr fun j hj => ((gfr hz (hW.ba.r b)).1 _ ?_).2.2
    have e : (p.sp + 0x78#64 + BitVec.ofNat 64 j).toNat = p.sp.toNat + 0x78 + j := by
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
        toNat_add_ofNat _ _ (by omega)]
    have hMF : MainFrame p (p.sp + 0x78#64 + BitVec.ofNat 64 j) := by
      unfold MainFrame InRange mainFrameSize; rw [e]; omega
    have e3 : (p.sp + 0x58#64).toNat = p.sp.toNat + 0x58 := toNat_add_ofNat _ 0x58 (by omega)
    have e4 : (p.sp + 0x60#64).toNat = p.sp.toNat + 0x60 := toNat_add_ofNat _ 0x60 (by omega)
    have e5 : (p.sp + 0x98#64).toNat = p.sp.toNat + 0x98 := toNat_add_ofNat _ 0x98 (by omega)
    rintro (h | h | h)
    · unfold gR InRange at h; rw [e, e3] at h; omega
    · exact hn.1 _ ((glf hz).2.2.2.2 _ hMF).1 (mainFrame_not_scratch hMF) h
    · unfold GLoc InRange at h; rw [e, e4, e5] at h; omega
  · obtain ⟨st', v, h1, h2⟩ := grep_fin hz (hW.ba.r b) N Q2 st hst
    refine ⟨st', v, h1, drvRep_mem hz.hC ?_ h2⟩
    rfl

end Q850.Gat

end
end

section
section
/-!
# q850 `gather:`: `GR` across `OPENSSL_free` (port of SealBQ1/SealBQ2: `gr_free`, `gbfree`)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New Q850.Seal

namespace Q850.Gat

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {Y : Bool → State} {si nl ad il tl : Nat} {ip : Bool}

/-- The allocator's hooks are off at any body state. -/
theorem g_hooks (hz : GEnv k H E C env p s Y si nl ad il tl ip) {b : Bool}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : GR H E C env p si (Y b) Lx O' Q' bb nn tt c w) : OsslHooksOff w := by
  intro x hx
  have hdk := (tokEntry_drvMem hz.he b).2.2.2.2.2.2.1 x hx
  have hk : KeptImg x := kept_in _ _ (by decide) x hx
  have hp := (gfr hz hr).2.1 x (Or.inr (Or.inl hk.1))
  exact ⟨isReadable_of_pv hp.1 hp.2 hdk.1, (gb_glob hz hr x hk).trans hdk.2⟩

/-- A body block's bytes. -/
theorem gblk_nf (hz : GEnv k H E C env p s Y si nl ad il tl ip) {b : Bool}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : GR H E C env p si (Y b) Lx O' Q' bb nn tt c w) {e : BitVec 64 × Nat}
    (he : e ∈ Lx) : e.1.toNat + e.2 ≤ 2 ^ 48 ∧ ∀ a, InRange e.1 e.2 a →
      IsRw w.mem a ∧ ¬ env.others a ∧ ¬ InImage a ∧ ¬ InLive p.L a ∧ ¬ DrvScratch p a := by
  have hl := hz.hH.live env _ _ _ _ _ w hr.inv
  have h1 := hl.2 e (List.mem_append_right _ he)
  refine ⟨h1.1, fun a ha => ⟨(h1.2 a ha).1, (h1.2 a ha).2.1, (h1.2 a ha).2.2, (hr.lx e he a ha).1,
    fun hs => (h1.2 a ha).2.1 ((glf hz).2.1 a hs).1⟩⟩

/-- What an allocator call from a body state (`sp = p.sp`) leaves alone. -/
theorem ghcfp_not (hz : GEnv k H E C env p s Y si nl ad il tl ip) {L : Live} {w : State}
    (hsp : w.sp = p.sp) (hL : ∀ a, InLive L a → ¬ env.others a ∧ ¬ InImage a) :
    (∀ a, InLive L a → ¬ HeapCallFp env L p.stackLo w (fun _ => False) a) ∧
    (∀ a, MainFrame p a → ¬ HeapCallFp env L p.stackLo w (fun _ => False) a) ∧
    (∀ a, ErrStatic a → ¬ HeapCallFp env L p.stackLo w (fun _ => False) a) := by
  obtain ⟨-, hSc, -, -, hMF⟩ := glf hz
  refine ⟨fun a ha h => ?_, fun a ha h => ?_, fun a ha h => ?_⟩
  · rcases h with h | h | h | h | h
    · exact h.1 ha
    · exact (hL a ha).2 (heapStatic_image h)
    · rw [hsp] at h; exact (hL a ha).1 (hSc a h).1
    · exact (hL a ha).2 (errno_image h)
    · exact h
  · have hs := hMF a ha
    rcases h with h | h | h | h | h
    · exact h.2.1 hs.1
    · exact hs.2 (heapStatic_image h)
    · rw [hsp] at h; exact mainFrame_not_scratch ha h
    · exact hs.2 (errno_image h)
    · exact h
  · have hi := errStatic_image ha
    rcases h with h | h | h | h | h
    · exact h.2.2 hi
    · exact (errS_facts ha).1 h
    · rw [hsp] at h; exact (hSc a h).2 hi
    · exact (errS_facts ha).2 h
    · exact h

/-- What `OPENSSL_free` of `blk u m` from a body state leaves alone. -/
theorem gnfp_free (hz : GEnv k H E C env p s Y si nl ad il tl ip) {b : Bool}
    {A B O' : Live} {Q' : List (BitVec 32)} {bb nn tt c m : Nat} {w : State} {u : BitVec 64}
    (hr : GR H E C env p si (Y b) (A ++ [blk u m] ++ B) O' Q' bb nn tt c w) :
    (∀ a, InRange (u - 8#64) (max m 1 + 8) a → ¬ InLive p.L a ∧ ¬ env.others a ∧ ¬ InImage a) ∧
    (∀ a, InLive (p.L ++ (A ++ B)) a → ¬ InRange (u - 8#64) (max m 1 + 8) a) ∧
    (∀ a, InLive (p.L ++ (A ++ B)) a →
      ¬ HeapCallFp env (p.L ++ (A ++ [blk u m] ++ B)) p.stackLo w (InRange (u - 8#64) (max m 1 + 8)) a) ∧
    (∀ a, MainFrame p a →
      ¬ HeapCallFp env (p.L ++ (A ++ [blk u m] ++ B)) p.stackLo w (InRange (u - 8#64) (max m 1 + 8)) a) ∧
    (∀ a, ErrStatic a →
      ¬ HeapCallFp env (p.L ++ (A ++ [blk u m] ++ B)) p.stackLo w (InRange (u - 8#64) (max m 1 + 8)) a) := by
  have hl := hz.hH.live env _ _ _ _ _ w hr.inv
  have hF : ∀ a, InRange (u - 8#64) (max m 1 + 8) a → ¬ InLive p.L a ∧ ¬ env.others a ∧ ¬ InImage a :=
    fun a ha => hr.lx (blk u m) (by simp) a ha
  have hpw := hl.1
  rw [lx_eq] at hpw
  have hd : ∀ a, InLive (p.L ++ (A ++ B)) a → ¬ InRange (u - 8#64) (max m 1 + 8) a := by
    rintro a ⟨e, he, ha⟩
    refine pw_mid (X := p.L ++ A) (B := B) (f := blk u m) hpw e ?_ a ha
    simpa [List.append_assoc] using he
  have hL' : ∀ a, InLive (p.L ++ (A ++ [blk u m] ++ B)) a → ¬ env.others a ∧ ¬ InImage a :=
    fun a ⟨e, he, ha⟩ => ⟨((hl.2 e he).2 a ha).2.1, ((hl.2 e he).2 a ha).2.2⟩
  obtain ⟨n1, n2, n3⟩ := ghcfp_not hz hr.sp hL'
  have sub : ∀ a, InLive (p.L ++ (A ++ B)) a → InLive (p.L ++ (A ++ [blk u m] ++ B)) a := by
    rintro a ⟨e, he, ha⟩
    refine ⟨e, ?_, ha⟩
    simp only [List.mem_append, List.mem_singleton] at he ⊢
    rcases he with he | he | he
    · exact Or.inl he
    · exact Or.inr (Or.inl (Or.inl he))
    · exact Or.inr (Or.inr he)
  refine ⟨hF, hd, fun a ha h => ?_, fun a ha h => ?_, fun a ha h => ?_⟩
  · rcases hcf_split h with h | h
    · exact n1 a (sub a ha) h
    · exact hd a ha h
  · rcases hcf_split h with h | h
    · exact n2 a ha h
    · exact (hF a h).2.1 ((glf hz).2.2.2.2 a ha).1
  · rcases hcf_split h with h | h
    · exact n3 a ha h
    · exact (hF a h).2.2 (errStatic_image ha)

/-- GENERIC: `GR` across `OPENSSL_free(u)` of the body's block `blk u m`. -/
theorem gr_free (hz : GEnv k H E C env p s Y si nl ad il tl ip) {b : Bool}
    {A B O' : Live} {Q' : List (BitVec 32)} {bb nn tt c m : Nat} {w v : State} {u : BitVec 64}
    (hr : GR H E C env p si (Y b) (A ++ [blk u m] ++ B) O' Q' bb nn tt c w)
    (hO' : ∀ a, InLive O' a → InLive (p.L ++ (A ++ B)) a)
    (hp : HeapCallPost env (p.L ++ (A ++ [blk u m] ++ B)) p.stackLo
      (InRange (u - 8#64) (max m 1 + 8)) (InRange (u - 8#64) (max m 1 + 8)) w v)
    (hi : H env ((p.L ++ (A ++ [blk u m] ++ B)).eraseIdx (p.L ++ A).length) p.R
      (bb + freePhysRefund (max m 1 + 8)) (nn + mapCountCost (max m 1 + 8))
      (tt + mapByteCost (max m 1 + 8)) v)
    (hek : EnvKept w v) :
    GR H E C env p si (Y b) (A ++ B) O' Q' (bb + mallocPhysCost (max m 1 + 8))
      (nn + mapCountCost (max m 1 + 8)) (tt + mapByteCost (max m 1 + 8)) c v := by
  obtain ⟨hLo, hSc, hCx, -⟩ := glf hz
  obtain ⟨hF, hd, nL, nQ, nE⟩ := gnfp_free hz hr
  have hkp : ∀ a, ¬ HeapCallFp env (p.L ++ (A ++ [blk u m] ++ B)) p.stackLo w
      (InRange (u - 8#64) (max m 1 + 8)) a →
      v.mem.perm a = w.mem.perm a ∧ v.mem.vmMeta a = w.mem.vmMeta a ∧ v.mem.read8 a = w.mem.read8 a :=
    fun a ha => hp.2.1 a ha
  have hfs : v.os.fs = w.os.fs := hp.2.2.2.2.1
  have sub : ∀ e ∈ A ++ B, e ∈ A ++ [blk u m] ++ B := fun e he => by
    simp only [List.mem_append, List.mem_singleton] at he ⊢
    rcases he with he | he
    · exact Or.inl (Or.inl he)
    · exact Or.inr he
  refine ⟨hp.1.2.2.1.trans hr.sp, ?_, ?_, fun e he a ha => hr.lx e (sub e he) a ha, ?_, ?_,
    envKept_trans hr.ek hek, fun x hx c h => ?_,
    by rw [hfs]; exact hr.stdin, by rw [hfs]; exact hr.entries, fun fd h => by rw [hfs]; exact hr.fds fd h,
    by rw [hfs]; exact hr.fd0, hr.cle, ⟨hp.2.2.2.1.trans hr.osk.1, hp.2.2.2.2.2.2.1.trans hr.osk.2.1,
      hp.2.2.2.2.2.2.2.1.trans hr.osk.2.2.1, hp.2.2.2.2.2.2.2.2.1.trans hr.osk.2.2.2.1,
      hp.2.2.2.2.2.2.2.2.2.trans hr.osk.2.2.2.2⟩⟩
  · have e : (p.L ++ (A ++ [blk u m] ++ B)).eraseIdx (p.L ++ A).length = p.L ++ (A ++ B) := by
      rw [show p.L ++ (A ++ [blk u m] ++ B) = (p.L ++ A) ++ [blk u m] ++ B by simp, eraseIdx_mid]
      simp
    rw [e] at hi
    exact hi
  · refine hz.hE.frame env O' Q' w v hr.einv ⟨fun a ha => ?_, hek.1⟩
    rcases ha with ha | ha
    · exact hkp a (nE a ha)
    · exact hkp a (nL a (hO' a ha))
  · refine memFrame_mono (memFrame_trans hr.mf hp.2.1) fun a ha => ?_
    rcases ha with h | h
    · exact h
    · rcases hcf_split h with h | h
      · rcases h with h | h | h | h | h
        · exact Or.inl (Or.inl ⟨fun h' => h.1 (inLive_l h'), h.2.1, h.2.2⟩)
        · exact Or.inl (Or.inr (Or.inl h))
        · rw [hr.sp] at h; exact Or.inl (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact h.elim
      · exact Or.inl (Or.inl (hF a h))
  · intro a ha
    have h1 := hr.pk a ha
    rcases ha with ha | ha | ha
    · have h2 := hp.2.2.1 a (Or.inl ha)
      exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
    · have h2 := hek.2.1 a ha
      exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
    · have h2 := hp.2.2.1 a (Or.inr ⟨inLive_l ha, hd a (inLive_l ha)⟩)
      exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
  · exact hz.hC.frame env x.q c w v (hr.ck x hx c h) fun a ha =>
      hkp a (nL a (inLive_l (hCx x hx a ha)))

/-- `GR` with fewer credits. -/
theorem gr_mono (hz : GEnv k H E C env p s Y si nl ad il tl ip) {b : Bool}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt bb' nn' tt' c : Nat} {w : State}
    (hr : GR H E C env p si (Y b) Lx O' Q' bb nn tt c w)
    (h1 : bb' ≤ bb) (h2 : nn' ≤ nn) (h3 : tt' ≤ tt) :
    GR H E C env p si (Y b) Lx O' Q' bb' nn' tt' c w :=
  { hr with inv := hz.hH.mono env _ _ _ _ _ _ _ _ w hr.inv h1 h2 h3 }

/-- The code of the call: `bl OPENSSL_free` at offset `obl` in `main`. -/
structure GFreeCode (obl : Nat) (offf : BitVec 64) : Prop where
  dec : decode (word obl) = some (.bl offf)
  tgt : BitVec.ofNat 64 (0x1001000 + obl) + offf = osslFreeAddr
  ra : BitVec.ofNat 64 (0x1001000 + obl + 4) ∈ returnSites osslFreeAddr
  lo : 0x760 ≤ obl
  hi : obl + 4 < 0x3000
  ne : obl ≠ 0x194c
  al : obl % 4 = 0

/-- **GENERIC** `OPENSSL_free(u)` of the body's block `blk u m`. -/
theorem gbfree (hz : GEnv k H E C env p s Y si nl ad il tl ip)
    {M : BitVec 64 → Prop} {A B O' : Live} {u : BitVec 64} {m : Nat}
    (hML : ∀ a, M a → InLive (A ++ [blk u m] ++ B) a)
    (hMp : ∀ a, OsslPrefix u a → ¬ M a)
    {obl : Nat} {offf : BitVec 64} (hfc : GFreeCode obl offf)
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {W : Bool → State}
    (hW : GB H E C env p si Y (addMem (drvSec p false) M) (pcO obl) (A ++ [blk u m] ++ B)
      O' Q' bb nn tt c W)
    (hO' : ∀ a, InLive O' a → InLive (p.L ++ (A ++ B)) a)
    (h0 : ∀ b, (W b).regs.read 0#5 = u)
    (hpre : ∀ b, readLe (W b).mem (u - 8#64) 8 = max m 1)
    (h : ∀ U : Bool → State,
      XI (addMem (drvSec p false) (fun a => M a ∧ ¬ InRange (u - 8#64) (max m 1 + 8) a)) U →
      (∀ b, GR H E C env p si (Y b) (A ++ B) O' Q' (bb + mallocPhysCost (max m 1 + 8))
        (nn + mapCountCost (max m 1 + 8)) (tt + mapByteCost (max m 1 + 8)) c (U b)) →
      (∀ b, (U b).pc = pcO (obl + 4)) →
      (∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (U b).regs.read i = (W b).regs.read i) →
      (∀ b a, MainFrame p a ∨ InLive (p.L ++ (A ++ B)) a → (U b).mem.read8 a = (W b).mem.read8 a) →
      TReach k (fun b => TokStop (s b)) U (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  obtain ⟨hdec, htgt, hra, hlo1, hhi1, hne1, h4⟩ := hfc
  obtain ⟨hLo, hSc, hCx, -⟩ := glf hz
  have hdm := tokEntry_drvMem hz.he false
  have hqal : p.sp.toNat % 16 = 0 := hdm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlo : p.stackLo.toNat + drvStackNeed ≤ p.sp.toNat := hdm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h48 := g48 hz
  have hcl := afterClosed_addMem (afterClosed_drvSec p) M
  let r : BitVec 64 := BitVec.ofNat 64 (0x1001000 + obl + 4)
  have er : r = pcO (obl + 4) := by simp only [r, pcO, Nat.add_assoc]
  have hrne : r ≠ osslFreeAddr := by
    intro e
    have := congrArg BitVec.toNat e
    simp only [r, osslFreeAddr, BitVec.toNat_ofNat] at this
    omega
  have hspW : ∀ b, (W b).sp = p.sp := fun b => (hW.r b).sp
  have hF : ∀ a, InRange (u - 8#64) (max m 1 + 8) a → ¬ InLive p.L a ∧ ¬ env.others a ∧ ¬ InImage a :=
    fun a ha => (hW.r false).lx (blk u m) (by simp) a ha
  have hprB : ∀ a, OsslPrefix u a → InRange (u - 8#64) (max m 1 + 8) a := fun a ha => by
    unfold OsslPrefix InRange at ha; unfold InRange; omega
  have hT : ∀ b, GR H E C env p si (Y b) (A ++ [blk u m] ++ B) O' Q' bb nn tt c
      (blS r osslFreeAddr (W b)) := fun b =>
    gr_regs' hz (hW.r b) (fun a ha => by
      obtain ⟨e, he, hea⟩ := hO' a ha
      refine ⟨e, ?_, hea⟩
      simp only [List.mem_append, List.mem_singleton] at he ⊢
      rcases he with he | he | he
      · exact Or.inl he
      · exact Or.inr (Or.inl (Or.inl he))
      · exact Or.inr (Or.inr he)) _ _
  refine bl_step htl obl offf osslFreeAddr hdec (by omega) h4 (gnl obl hlo1 (by omega) hne1) htgt
    hW.xi.good (fun b => hW.pc b) ?_
  refine xcall_free hz.hO htl env (p.L ++ (A ++ [blk u m] ++ B)) p.R bb nn tt (max m 1)
    (p.L ++ A).length p.stackLo u (xi_bl hW.xi r osslFreeAddr) hcl (fun _ => rfl)
    (fun b => by show (W b).sp.toNat % 16 = 0; rw [hspW b]; exact hqal) r
    (fun b => by show ((W b).regs.write 30#5 r).read 30#5 = r; rw [rws]) hra hrne
    (fun b => by show ((W b).regs.write 30#5 r).read 0#5 = u; rw [rwn _ _ (by decide)]; exact h0 b)
    (fun b => (hT b).inv) (fun a ha => ?_) (fun b => ?_) (fun b a ha => ?_) (fun a ha => ?_)
    (fun b => g_hooks hz (hT b)) (fun a ha hs => ?_) ?_ (fun b => hpre b) (fun a ha hs => ?_) ?_
  · rcases ha with (⟨x, hx, hq⟩ | h) | h
    · exact Or.inl (inLive_l (hCx x hx a hq))
    · exact Or.inr (hSc a h).1
    · exact Or.inl (inLive_r (hML a h))
  · refine ⟨?_, ?_, fun a ha => ?_⟩
    · show _ ≤ (W b).sp.toNat
      rw [hspW b]; simp only [osslStackNeed, heapStackNeed, drvStackNeed] at hlo ⊢; omega
    · show (W b).sp.toNat ≤ _
      rw [hspW b]; omega
    · have ha' : DrvScratch p a := by unfold DrvScratch; rw [← hspW b]; exact ha
      have := g_scr hz (hW.r b) a (Or.inl ha')
      exact ⟨this.1, this.2.1⟩
  · have ha' : DrvScratch p a := by unfold DrvScratch; rw [← hspW b]; exact ha
    exact (hSc a ha').1
  · have ha' : DrvScratch p a := by unfold DrvScratch; rw [← hspW false]; exact ha
    exact Or.inl (Or.inr ha')
  · have hi := hooks_image ha
    rcases hs with (⟨x, hx, hq⟩ | h) | h
    · exact (hLo a (hCx x hx a hq)).2 hi
    · exact (hSc a h).2 hi
    · obtain ⟨e, he, hea⟩ := hML a h
      exact ((gblk_nf hz (hW.r false) he).2 a hea).2.2.1 hi
  · simp [blockAt, blk]
  · have hb := hF a (hprB a ha)
    rcases hs with (⟨x, hx, hq⟩ | h) | h
    · exact hb.1 (hCx x hx a hq)
    · exact hb.2.1 (hSc a h).1
    · exact hMp a ha h
  intro U hXU hpost hek
  have hab := fun b => (hpost b).1.1
  refine h U (xi_mono hXU ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h, fun a ha => ?_⟩)
    (fun b => gr_free hz (hT b) hO' (hpost b).1 (hpost b).2 (hek b).1) (fun b => ?_)
    (fun b i h1 h2 => ?_) (fun b a ha => ?_)
  · obtain ⟨h1 | h1, h2⟩ := ha
    · exact Or.inl h1
    · exact Or.inr ⟨h1, h2⟩
  · rw [(hab b).2.1, ← er]; show ((W b).regs.write 30#5 r).read 30#5 = r; rw [rws]
  · rw [(hab b).2.2.2.1 i h1 h2]
    show ((W b).regs.write 30#5 r).read i = _
    rw [rwn _ _ (fun e => by subst e; simp at h2)]
  · obtain ⟨-, -, nL, nQ, -⟩ := gnfp_free hz (hT b)
    rcases ha with ha | ha
    · exact ((hpost b).1.2.1 a (nQ a ha)).2.2
    · exact ((hpost b).1.2.1 a (nL a ha)).2.2

end Q850.Gat

end
end

section
section
/-!
# q850 `gather:`: `gmov0`, `gbfree'` (port of SealBQ3) and frame-cell helpers for the frees
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New Q850.Seal

namespace Q850.Gat

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {Y : Bool → State} {si nl ad il tl : Nat} {ip : Bool}

/-- `mov x0, xN` on `GB`. -/
theorem gmov0 (hz : GEnv k H E C env p s Y si nl ad il tl ip) {S : Secrets}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {W : Bool → State}
    (o : Nat) (n : BitVec 5) (u : BitVec 64)
    (hdec : decode (word o) = some (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr n) .LSL 0))
    (h1 : 0x760 ≤ o) (h2 : o + 4 < 0x3000) (h3 : o ≠ 0x194c) (h4 : o % 4 = 0) (hn : (n == 31#5) = false)
    (hW : GB H E C env p si Y S (pcO o) Lx O' Q' bb nn tt c W)
    (hO' : ∀ a, InLive O' a → InLive (p.L ++ Lx) a)
    (hu : ∀ b, (W b).regs.read n = u)
    (h : GB H E C env p si Y S (pcO (o + 4)) Lx O' Q' bb nn tt c
      (fun b => { W b with regs := (W b).regs.write 0#5 u, pc := pcO (o + 4) }) →
      TReach k (fun b => TokStop (s b)) (fun b => { W b with regs := (W b).regs.write 0#5 u, pc := pcO (o + 4) })
        (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  refine xstepR' htl o (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr n) .LSL 0)
    (fun b => (W b).regs.write 0#5 u) (pcO (o + 4)) hdec (by omega) h4 (by simp) rfl (fun _ _ => rfl)
    (gnl o h1 (by omega) h3) hW.xi (fun b => hW.pc b)
    (fun b => by rw [exec_movx _ _ _ rfl hn, hW.pc b, pc_add4 _ o rfl, hu b])
    (pubw (R := fun b => (W b).regs) (fun i hi => hW.xi.low.1 i hi) 0#5 (fun _ => u) (fun _ => rfl))
    (fun hX => h ⟨hX, fun _ => rfl, fun b => gr_regs' hz (hW.r b) hO' _ _⟩)

/-- **GENERIC** `OPENSSL_free(u)` of `blk u m` whose secret bytes are `InRange u m'`. -/
theorem gbfree' (hz : GEnv k H E C env p s Y si nl ad il tl ip)
    {R : BitVec 64 → Prop} {A B O' : Live} {u : BitVec 64} {m m' : Nat} (hm : m' ≤ m)
    (hR : ∀ a, R a → InLive (A ++ B) a)
    {obl : Nat} {offf : BitVec 64} (hfc : GFreeCode obl offf)
    {Q' : List (BitVec 32)} {bb nn tt c : Nat} {W : Bool → State}
    (hW : GB H E C env p si Y (addMem (drvSec p false) (fun a => InRange u m' a ∨ R a))
      (pcO obl) (A ++ [blk u m] ++ B) O' Q' bb nn tt c W)
    (hO' : ∀ a, InLive O' a → InLive (p.L ++ (A ++ B)) a)
    (h0 : ∀ b, (W b).regs.read 0#5 = u)
    (hpre : ∀ b, readLe (W b).mem (u - 8#64) 8 = max m 1)
    (h : ∀ U : Bool → State, XI (addMem (drvSec p false) R) U →
      (∀ b, GR H E C env p si (Y b) (A ++ B) O' Q' (bb + mallocPhysCost (max m 1 + 8))
        (nn + mapCountCost (max m 1 + 8)) (tt + mapByteCost (max m 1 + 8)) c (U b)) →
      (∀ b, (U b).pc = pcO (obl + 4)) →
      (∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (U b).regs.read i = (W b).regs.read i) →
      (∀ b a, MainFrame p a ∨ InLive (p.L ++ (A ++ B)) a → (U b).mem.read8 a = (W b).mem.read8 a) →
      TReach k (fun b => TokStop (s b)) U (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have hmem : blk u m ∈ A ++ [blk u m] ++ B := by simp
  have hb : (u - 8#64).toNat + (max m 1 + 8) ≤ 2 ^ 48 := by
    simpa [blk] using (gblk_nf hz (hW.r false) hmem).1
  obtain ⟨hu8, hun, hue⟩ := blk_bnd0 hb
  have hUin : ∀ a, InRange u m' a → InRange (u - 8#64) (max m 1 + 8) a := fun a ha => by
    unfold InRange at *; rw [hue]; have := Nat.le_max_left m 1; omega
  have hsub : ∀ a, InLive (A ++ B) a → InLive (A ++ [blk u m] ++ B) a := by
    rintro a ⟨e, he, hea⟩
    refine ⟨e, ?_, hea⟩
    simp only [List.mem_append, List.mem_singleton] at he ⊢
    rcases he with he | he
    · exact Or.inl (Or.inl he)
    · exact Or.inr he
  refine gbfree hz (M := fun a => InRange u m' a ∨ R a) (fun a ha => ?_) (fun a ha hM => ?_) hfc hW hO'
    h0 hpre (fun U hX hU hpc hrg hm' => h U (xi_mono hX ⟨fun _ h => h, fun _ h => h, fun _ h => h,
      fun h => h, fun a ha => ?_⟩) hU hpc hrg hm')
  · rcases ha with ha | ha
    · exact ⟨blk u m, hmem, hUin a ha⟩
    · exact hsub a (hR a ha)
  · have hP : InRange (u - 8#64) (max m 1 + 8) a := by
      unfold OsslPrefix InRange at ha; unfold InRange; omega
    rcases hM with hM | hM
    · unfold OsslPrefix InRange at ha; unfold InRange at hM; rw [hue] at ha; omega
    · exact (gnfp_free hz (hW.r false)).2.1 a (inLive_r (hR a hM)) hP
  · rcases ha with ha | ⟨ha | ha, hn⟩
    · exact Or.inl ha
    · exact absurd (hUin a ha) hn
    · exact Or.inr ha

/-- A frame cell `[sp + o, sp + o + n)` off `GLoc`. -/
theorem gcell (h48 : p.sp.toNat + 0x100 ≤ 2 ^ 48) (o n : Nat)
    (h : (0x58 ≤ o ∧ o + n ≤ 0x60) ∨ (0x68 ≤ o ∧ o + n ≤ 0x98)) (i : Nat) (hi : i < n) :
    MainFrame p (p.sp + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∧
      ¬ GLoc p (p.sp + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  have e1 : (p.sp + BitVec.ofNat 64 o).toNat = p.sp.toNat + o := toNat_add_ofNat _ _ (by omega)
  have e2 : (p.sp + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = p.sp.toNat + o + i := by
    rw [toNat_add_ofNat _ _ (by rw [e1]; omega), e1]
  have e3 : (p.sp + 0x60#64).toNat = p.sp.toNat + 0x60 := toNat_add_ofNat _ 0x60 (by omega)
  have e4 : (p.sp + 0x98#64).toNat = p.sp.toNat + 0x98 := toNat_add_ofNat _ 0x98 (by omega)
  unfold MainFrame GLoc InRange mainFrameSize; rw [e2, e3, e4]; omega

/-- The `!ip` cell at a body state. -/
theorem g_ipf (hz : GEnv k H E C env p s Y si nl ad il tl ip) {b : Bool}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : GR H E C env p si (Y b) Lx O' Q' bb nn tt c w) :
    w.mem.read32 (p.sp + 0x58#64) = if ip then 0#32 else 1#32 := by
  rw [← hz.hY.ipf b, show p.sp + 0x58#64 = p.sp + BitVec.ofNat 64 0x58 from rfl]
  exact read32_congr (P := fun a => MainFrame p a ∧ ¬ GLoc p a)
    (fun a ha => gm_keep hz hr a ha.1 ha.2) _ (fun i hi => gcell (g48 hz) 0x58 4 (by omega) i hi)

/-- `main`'s stack pointer is 16-byte aligned. -/
theorem g_sa (hz : GEnv k H E C env p s Y si nl ad il tl ip) (w : State) (hw : w.sp = p.sp) :
    w.spAligned = true := by
  show ((w.sp &&& 0b1111#64) == 0#64) = true
  rw [hw]
  exact spAligned_of (tokEntry_drvMem hz.he false).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem gcost (A : Live) (u : BitVec 64) (m : Nat) :
    costP (A ++ [blk u m]) = costP A + mallocPhysCost (max m 1 + 8) ∧
    costC (A ++ [blk u m]) = costC A + mapCountCost (max m 1 + 8) ∧
    costB (A ++ [blk u m]) = costB A + mapByteCost (max m 1 + 8) := by
  simp [costP, costC, costB, blk]

end Q850.Gat

end
end

section
section
/-!
# q850 `gather:`: `g_free_pf` — the frees `0x10025e0`-`0x10028f4`

```
10025e0 ldur w8, [x29, #-72]     ; !ip
10025e4 cbz  w8, 10025f0
10025e8 mov  x0, x25             ; out (not in place)
10025ec bl   OPENSSL_free
10025f0 ldr  x0, [sp, #72]       ; tag
10025f4 bl   OPENSSL_free
10025f8 ldur x0, [x29, #-64]     ; in
10025fc bl   OPENSSL_free
1002600 mov  x0, x23             ; ad
1002604 bl   OPENSSL_free
1002608 mov  x0, x28             ; nonce
100260c b    10028f4
10028f4 bl   OPENSSL_free
```
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New Q850.Seal

namespace Q850.Gat

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {Y : Bool → State} {si nl ad il tl : Nat} {ip : Bool}

theorem gfcO : GFreeCode 0x15ec 0x3bac#64 :=
  ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide⟩
theorem gfcT : GFreeCode 0x15f4 0x3ba4#64 :=
  ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide⟩
theorem gfcI : GFreeCode 0x15fc 0x3b9c#64 :=
  ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide⟩
theorem gfcA : GFreeCode 0x1604 0x3b94#64 :=
  ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide⟩
theorem gfcN : GFreeCode 0x18f4 0x38a4#64 :=
  ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem gmf_off (h48 : p.sp.toNat + 0x100 ≤ 2 ^ 48) (o n : Nat) (h : o + n ≤ 0x100) (i : Nat)
    (hi : i < n) : MainFrame p (p.sp + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  have e1 : (p.sp + BitVec.ofNat 64 o).toNat = p.sp.toNat + o := toNat_add_ofNat _ _ (by omega)
  have e2 : (p.sp + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = p.sp.toNat + o + i := by
    rw [toNat_add_ofNat _ _ (by rw [e1]; omega), e1]
  unfold MainFrame InRange mainFrameSize; rw [e2]; omega

theorem w0_hi (R : RegFile) (v : BitVec 64) (i : BitVec 5) (h : 19 ≤ i.toNat) :
    (R.write 0#5 v).read i = R.read i := rwn _ _ (fun e => by subst e; simp at h)

theorem w8_hi (R : RegFile) (v : BitVec 64) (i : BitVec 5) (h : 19 ≤ i.toNat) :
    (R.write 8#5 v).read i = R.read i := rwn _ _ (fun e => by subst e; simp at h)

theorem gfix_19 {W U : Bool → State} (hf : GFix Y W)
    (h : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (U b).regs.read i = (W b).regs.read i) :
    GFix Y U := fun b i hi => by
  rw [h b i (by rcases hi with rfl | rfl | rfl | rfl <;> decide)
    (by rcases hi with rfl | rfl | rfl | rfl <;> decide)]
  exact hf b i hi

/-- The last four frees, `0x10025f0` to `0x10028f8`. -/
theorem gfree4 (hz : GEnv k H E C env p s Y si nl ad il tl ip) {nb ab ib tb : BitVec 64}
    {N O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {W : Bool → State}
    (hW : GB H E C env p si Y (addMem (drvSec p false)
        (fun a => InRange tb tl a ∨ (InRange ib il a ∨ (InRange ab ad a ∨ (InRange nb nl a ∨ False)))))
      (pcO 0x15f0) ([blk nb nl, blk ab ad, blk ib il] ++ [blk tb tl] ++ N) O' Q' bb nn tt c W)
    (hO' : ∀ a, InLive O' a → InLive (p.L ++ N) a) (hfx : GFix Y W)
    (h23 : ∀ b, (W b).regs.read 23#5 = ab) (h28 : ∀ b, (W b).regs.read 28#5 = nb)
    (htb : ∀ b, (W b).mem.read64 (p.sp + 0x48#64) = tb)
    (hib : ∀ b, (W b).mem.read64 (p.sp + 0x60#64) = ib)
    (hpn : ∀ b, readLe (W b).mem (nb - 8#64) 8 = max nl 1)
    (hpa : ∀ b, readLe (W b).mem (ab - 8#64) 8 = max ad 1)
    (hpi : ∀ b, readLe (W b).mem (ib - 8#64) 8 = max il 1)
    (hpt : ∀ b, readLe (W b).mem (tb - 8#64) 8 = max tl 1)
    (h : ∀ V : Bool → State, GB H E C env p si Y (drvSec p false) 0x10028f8#64 N O' Q'
        (bb + mallocPhysCost (max tl 1 + 8) + mallocPhysCost (max il 1 + 8) +
          mallocPhysCost (max ad 1 + 8) + mallocPhysCost (max nl 1 + 8))
        (nn + mapCountCost (max tl 1 + 8) + mapCountCost (max il 1 + 8) + mapCountCost (max ad 1 + 8) +
          mapCountCost (max nl 1 + 8))
        (tt + mapByteCost (max tl 1 + 8) + mapByteCost (max il 1 + 8) + mapByteCost (max ad 1 + 8) +
          mapByteCost (max nl 1 + 8)) c V → GFix Y V →
      TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  have h48 := g48 hz
  have hda := tokEntry_drvAt hz.he
  have hmem : ∀ {x : BitVec 64} {n : Nat}, blk x n ∈ [blk nb nl, blk ab ad, blk ib il] ++ [blk tb tl] ++ N →
      (x - 8#64).toNat + (max n 1 + 8) ≤ 2 ^ 48 := fun hm => by
    simpa [blk] using (gblk_nf hz (hW.r false) hm).1
  have hbN := hmem (x := nb) (n := nl) (by simp)
  have hbA := hmem (x := ab) (n := ad) (by simp)
  have hbI := hmem (x := ib) (n := il) (by simp)
  have hOx : ∀ (A : Live), ∀ a, InLive O' a → InLive (p.L ++ (A ++ N)) a := fun A a ha =>
    live_mono (fun e he => List.mem_append_right _ he) a (hO' a ha)
  have h29 : ∀ b, (W b).regs.read 29#5 = p.sp + 0xa0#64 := fun b =>
    (gfix_s hz hfx b 29#5 (by simp)).trans (hda b).2.2.2.2.2.2.2.2.1
  -- ldr x0, [sp, #72]
  refine xLg htl 0x15f0 .W64 .X64 0#5 (.Offset .sp 0x48#64) (p.sp + 0x48#64) tb rfl (by decide)
    (by decide) (by decide) (by decide) rfl hW.xi (fun b => hW.pc b)
    (fun b => by
      simp only [checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned]
      exact g_sa hz _ (hW.r b).sp)
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64]
      show ((W b).sp + _, _) = _
      rw [(hW.r b).sp])
    (fun b => canRead_rw (gm_rw hz (hW.r b) 0x48 8 (by omega)))
    (fun b => by simp only [ldVal, Mem.readSized]; exact htb b) ?_
  intro hX1
  -- free(tag)
  refine gbfree' hz (A := [blk nb nl, blk ab ad, blk ib il]) (B := N) (m' := tl) (Nat.le_refl _)
    (R := fun a => InRange ib il a ∨ (InRange ab ad a ∨ (InRange nb nl a ∨ False))) (fun a ha => ?_)
    gfcT ⟨hX1, fun _ => rfl, fun b => gr_regs' hz (hW.r b) (fun a ha => live_mono
      (fun e he => List.mem_append_right _ he) a (hO' a ha)) _ _⟩
    (hOx _) (fun b => rws _ _ _) (fun b => hpt b) ?_
  · rcases ha with ha | ha | ha | ha
    · exact ⟨_, by simp, (blk_parts0 hbI).1 a ha⟩
    · exact ⟨_, by simp, (blk_parts0 hbA).1 a ha⟩
    · exact ⟨_, by simp, (blk_parts0 hbN).1 a ha⟩
    · exact ha.elim
  intro U1 hXU1 hU1 hpc1 hrg1 hm1
  have k1 : ∀ b a, MainFrame p a ∨ InLive (p.L ++ ([blk nb nl, blk ab ad, blk ib il] ++ N)) a →
      (U1 b).mem.read8 a = (W b).mem.read8 a := fun b a ha => hm1 b a ha
  have r1 : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (U1 b).regs.read i = (W b).regs.read i :=
    fun b i a1 a2 => (hrg1 b i a1 a2).trans (w0_hi _ _ i a1)
  -- ldur x0, [x29, #-64]
  refine xLg htl 0x15f8 .W64 .X64 0#5 (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffc0#64)
    (p.sp + 0x60#64) ib rfl (by decide) (by decide) (by decide) (by decide) rfl hXU1 (fun b => hpc1 b)
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((29#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      show ((U1 b).regs.read 29#5 + _, _) = _
      rw [r1 b 29#5 (by decide) (by decide), h29 b, BitVec.add_assoc]; rfl)
    (fun b => canRead_rw (gm_rw hz (hU1 b) 0x60 8 (by omega)))
    (fun b => by
      simp only [ldVal, Mem.readSized]
      rw [← hib b]
      exact read64_congr (P := fun a => MainFrame p a) (fun a ha => k1 b a (Or.inl ha)) _
        (fun i hi => gmf_off h48 0x60 8 (by omega) i hi)) ?_
  intro hX2
  have hbT := hmem (x := tb) (n := tl) (by simp)
  -- free(in)
  refine gbfree' hz (A := [blk nb nl, blk ab ad]) (B := N) (m' := il) (Nat.le_refl _)
    (R := fun a => InRange ab ad a ∨ (InRange nb nl a ∨ False)) (fun a ha => ?_) gfcI
    ⟨hX2, fun _ => rfl, fun b => gr_regs' hz (hU1 b) (hOx _) _ _⟩
    (hOx _) (fun b => rws _ _ _) (fun b => ?_) ?_
  · rcases ha with ha | ha | ha
    · exact ⟨_, by simp, (blk_parts0 hbA).1 a ha⟩
    · exact ⟨_, by simp, (blk_parts0 hbN).1 a ha⟩
    · exact ha.elim
  · show readLe (U1 b).mem (ib - 8#64) 8 = max il 1
    exact (pre_keep hbI (fun a ha => k1 b a (Or.inr (blk_live (L := p.L)
      (Lx := [blk nb nl, blk ab ad, blk ib il] ++ N) (by simp) a ha)))).trans (hpi b)
  intro U2 hXU2 hU2 hpc2 hrg2 hm2
  have r2 : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (U2 b).regs.read i = (W b).regs.read i :=
    fun b i a1 a2 => (hrg2 b i a1 a2).trans ((w0_hi _ _ i a1).trans (r1 b i a1 a2))
  -- mov x0, x23
  refine gmov0 hz 0x1600 23#5 ab rfl (by decide) (by decide) (by decide) (by decide) rfl
    ⟨hXU2, fun b => hpc2 b, hU2⟩ (hOx _) (fun b => (r2 b 23#5 (by decide) (by decide)).trans (h23 b)) ?_
  intro hW3
  -- free(ad)
  refine gbfree' hz (A := [blk nb nl]) (B := N) (m' := ad) (Nat.le_refl _)
    (R := fun a => InRange nb nl a ∨ False) (fun a ha => ?_) gfcA hW3
    (hOx _) (fun b => rws _ _ _) (fun b => ?_) ?_
  · rcases ha with ha | ha
    · exact ⟨_, by simp, (blk_parts0 hbN).1 a ha⟩
    · exact ha.elim
  · show readLe (U2 b).mem (ab - 8#64) 8 = max ad 1
    refine (pre_keep hbA (fun a ha => hm2 b a (Or.inr (blk_live (L := p.L)
      (Lx := [blk nb nl, blk ab ad] ++ N) (by simp) a ha)))).trans ?_
    exact (pre_keep hbA (fun a ha => k1 b a (Or.inr (blk_live (L := p.L)
      (Lx := [blk nb nl, blk ab ad, blk ib il] ++ N) (by simp) a ha)))).trans (hpa b)
  intro U3 hXU3 hU3 hpc3 hrg3 hm3
  have r3 : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (U3 b).regs.read i = (W b).regs.read i :=
    fun b i a1 a2 => (hrg3 b i a1 a2).trans ((w0_hi _ _ i a1).trans (r2 b i a1 a2))
  -- mov x0, x28
  refine gmov0 hz 0x1608 28#5 nb rfl (by decide) (by decide) (by decide) (by decide) rfl
    ⟨hXU3, fun b => hpc3 b, hU3⟩ (hOx _) (fun b => (r3 b 28#5 (by decide) (by decide)).trans (h28 b)) ?_
  intro hW4
  -- b 0x10028f4
  refine xstepR' htl 0x160c (.b 0x2e8#64) _ (pcO (0x1608 + 4) + 0x2e8#64) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (gnl 0x160c (by decide) (by decide) (by decide)) hW4.xi
    (fun _ => rfl) (fun b => by rw [Q786.exec_b]) (fun i hi => hW4.xi.low.1 i hi) ?_
  intro hX5
  -- free(nonce)
  refine gbfree' hz (A := []) (B := N) (m' := nl) (Nat.le_refl _) (R := fun _ => False)
    (fun a ha => ha.elim) gfcN
    ⟨hX5, fun _ => by show pcO (0x1608 + 4) + 0x2e8#64 = pcO 0x18f4; decide,
      fun b => gr_regs' hz (hW4.r b) (hOx _) _ _⟩
    (hOx []) (fun b => rws _ _ _) (fun b => ?_) ?_
  · show readLe (U3 b).mem (nb - 8#64) 8 = max nl 1
    refine (pre_keep hbN (fun a ha => hm3 b a (Or.inr (blk_live (L := p.L)
      (Lx := [blk nb nl] ++ N) (by simp) a ha)))).trans ?_
    refine (pre_keep hbN (fun a ha => hm2 b a (Or.inr (blk_live (L := p.L)
      (Lx := [blk nb nl, blk ab ad] ++ N) (by simp) a ha)))).trans ?_
    exact (pre_keep hbN (fun a ha => k1 b a (Or.inr (blk_live (L := p.L)
      (Lx := [blk nb nl, blk ab ad, blk ib il] ++ N) (by simp) a ha)))).trans (hpn b)
  intro U4 hXU4 hU4 hpc4 hrg4 _
  refine h U4 ⟨xi_mono hXU4 ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h, fun a ha => ?_⟩,
    fun b => (hpc4 b).trans (by decide), fun b => hU4 b⟩ (gfix_19 hfx fun b i a1 a2 => ?_)
  · rcases ha with ha | ha
    · exact ha
    · exact ha.elim
  · exact (hrg4 b i a1 a2).trans ((w0_hi _ _ i a1).trans (r3 b i a1 a2))

end Q850.Gat

end
end

section
section
/-!
# q850 `gather:`: **`g_free_pf`** (`0x10025e0` to `0x10028f8`)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New Q850.Seal

namespace Q850.Gat

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {Y : Bool → State} {si nl ad il tl : Nat} {ip : Bool}

theorem costs_GA (nb ab ib tb ob : BitVec 64) (nl ad il tl : Nat) (ip : Bool) :
    costP (GA nb ab ib tb ob nl ad il tl ip) = mallocPhysCost (max nl 1 + 8) + mallocPhysCost (max ad 1 + 8) +
      mallocPhysCost (max il 1 + 8) + mallocPhysCost (max tl 1 + 8) +
      (if ip then 0 else mallocPhysCost (max il 1 + 8)) ∧
    costC (GA nb ab ib tb ob nl ad il tl ip) = mapCountCost (max nl 1 + 8) + mapCountCost (max ad 1 + 8) +
      mapCountCost (max il 1 + 8) + mapCountCost (max tl 1 + 8) +
      (if ip then 0 else mapCountCost (max il 1 + 8)) ∧
    costB (GA nb ab ib tb ob nl ad il tl ip) = mapByteCost (max nl 1 + 8) + mapByteCost (max ad 1 + 8) +
      mapByteCost (max il 1 + 8) + mapByteCost (max tl 1 + 8) +
      (if ip then 0 else mapByteCost (max il 1 + 8)) := by
  cases ip <;> simp [costP, costC, costB, GA, blk, Nat.add_assoc]

/-- **`g_free`**: the frees, `0x10025e0` to `0x10028f8`. -/
theorem g_free_pf (hz : GEnv k H E C env p s Y si nl ad il tl ip) {nb ab ib tb ob : BitVec 64}
    {N : Live} {Q2 : List (BitVec 32)} {W : Bool → State}
    (hW : G6 H E C env p Y si nl ad il tl ip nb ab ib tb ob N Q2 0x10025e0#64 W)
    (h : ∀ V, G8 H E C env p Y si nl ad il tl N Q2 V →
      TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  have h48 := g48 hz
  have hda := tokEntry_drvAt hz.he
  have hOL := (glf hz).2.2.2.1
  have hO : ∀ (A : Live), ∀ a, InLive (p.O ++ N) a → InLive (p.L ++ (A ++ N)) a := by
    rintro A a ⟨e, he, hea⟩
    rcases List.mem_append.1 he with he | he
    · exact inLive_l (hOL a ⟨e, he, hea⟩)
    · exact ⟨e, List.mem_append_right _ (List.mem_append_right _ he), hea⟩
  have hO3 : ∀ a, InLive (p.O ++ N) a → InLive (p.L ++ N) a := by
    rintro a ⟨e, he, hea⟩
    rcases List.mem_append.1 he with he | he
    · exact inLive_l (hOL a ⟨e, he, hea⟩)
    · exact ⟨e, List.mem_append_right _ he, hea⟩
  have hX0 : XI (addMem (drvSec p false) (fun a => InRange ob il a ∨ (InRange tb tl a ∨
      (InRange ib il a ∨ (InRange ab ad a ∨ (InRange nb nl a ∨ False)))))) W :=
    xi_mono hW.ba.xi ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h, fun a ha => by
      rcases ha with (((((h1 | h1) | h1) | h1) | h1) | h1)
      · exact Or.inl h1
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
      · exact Or.inr (Or.inr (Or.inl h1))
      · exact Or.inr (Or.inl h1)⟩
  have h29 : ∀ b, (W b).regs.read 29#5 = p.sp + 0xa0#64 := fun b =>
    (gfix_s hz hW.fx b 29#5 (by simp)).trans (hda b).2.2.2.2.2.2.2.2.1
  have hbB : ∀ {x : BitVec 64} {n : Nat}, blk x n ∈ GA nb ab ib tb ob nl ad il tl ip ++ N →
      (x - 8#64).toNat + (max n 1 + 8) ≤ 2 ^ 48 := fun hm => by
    simpa [blk] using (gblk_nf hz (hW.ba.r false) hm).1
  have hbN := hbB (x := nb) (n := nl) (by simp [GA])
  have hbA := hbB (x := ab) (n := ad) (by simp [GA])
  have hbI := hbB (x := ib) (n := il) (by simp [GA])
  have hbT := hbB (x := tb) (n := tl) (by simp [GA])
  have hcs := costs_GA nb ab ib tb ob nl ad il tl ip
  -- ldur w8, [x29, #-72]
  refine xLg htl 0x15e0 .W32 .W32 8#5 (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffb8#64)
    (p.sp + 0x58#64) (if ip then 0#64 else 1#64) rfl (by decide) (by decide) (by decide) (by decide) rfl
    hX0 (fun b => (hW.ba.pc b).trans rfl)
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((29#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      show ((W b).regs.read 29#5 + _, _) = _
      rw [h29 b, BitVec.add_assoc]; rfl)
    (fun b => canRead_rw (gm_rw hz (hW.ba.r b) 0x58 4 (by omega)))
    (fun b => ld32ip ip (g_ipf hz (hW.ba.r b))) ?_
  intro hX1
  cases ip
  · -- not in place: cbz not taken
    refine xstepR' htl 0x15e4 (.cbz .W32 false (.gpr 8#5) 0xc#64)
      (fun b => (W b).regs.write 8#5 (if false then 0#64 else 1#64)) (pcO 0x15e8) rfl
      (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (gnl 0x15e4 (by decide) (by decide) (by decide))
      hX1 (fun _ => rfl)
      (fun b => by
        rw [exec_cbz32, cbz32_v _ false (by
          show ((W b).regs.write 8#5 (if false then 0#64 else 1#64)).read 8#5 = _
          rw [rws])]
        rfl)
      (fun i hi => hX1.low.1 i hi) ?_
    intro hX2
    have hGA : GA nb ab ib tb ob nl ad il tl false ++ N =
        [blk nb nl, blk ab ad, blk ib il, blk tb tl] ++ [blk ob il] ++ N := by simp [GA]
    have hR2 : ∀ b, GR H E C env p si (Y b) ([blk nb nl, blk ab ad, blk ib il, blk tb tl] ++ [blk ob il] ++ N)
        (p.O ++ N) Q2 (p.b - costP (GA nb ab ib tb ob nl ad il tl false) - firstOf N * errFirstPhys)
        (p.n - costC (GA nb ab ib tb ob nl ad il tl false) - firstOf N * errFirstCount)
        (p.t - costB (GA nb ab ib tb ob nl ad il tl false) - firstOf N * errFirstBytes) (nl + ad + il + tl)
        { W b with regs := (W b).regs.write 8#5 (if false then 0#64 else 1#64), pc := pcO 0x15e8 } :=
      fun b => by rw [← hGA]; exact gr_regs' hz (hW.ba.r b) (hO _) _ _
    -- mov x0, x25
    refine gmov0 hz 0x15e8 25#5 ob rfl (by decide) (by decide) (by decide) (by decide) rfl
      ⟨hX2, fun _ => rfl, hR2⟩ (hO _) (fun b => (w8_hi _ _ 25#5 (by decide)).trans (hW.x25 b)) ?_
    intro hW3
    have hbO := hbB (x := ob) (n := il) (by simp [GA])
    -- free(out)
    refine gbfree' hz (A := [blk nb nl, blk ab ad, blk ib il, blk tb tl]) (B := N) (m' := il)
      (Nat.le_refl _) (R := fun a => InRange tb tl a ∨ (InRange ib il a ∨ (InRange ab ad a ∨
        (InRange nb nl a ∨ False)))) (fun a ha => ?_) gfcO hW3 (hO _) (fun b => rws _ _ _)
      (fun b => hW.po rfl b) ?_
    · rcases ha with ha | ha | ha | ha | ha
      · exact ⟨_, by simp, (blk_parts0 hbT).1 a ha⟩
      · exact ⟨_, by simp, (blk_parts0 hbI).1 a ha⟩
      · exact ⟨_, by simp, (blk_parts0 hbA).1 a ha⟩
      · exact ⟨_, by simp, (blk_parts0 hbN).1 a ha⟩
      · exact ha.elim
    intro U hXU hU hpcU hrgU hmU
    have rU : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (U b).regs.read i = (W b).regs.read i :=
      fun b i a1 a2 => (hrgU b i a1 a2).trans ((w0_hi _ _ i a1).trans (w8_hi _ _ i a1))
    have kU : ∀ b {x : BitVec 64} {n : Nat}, blk x n ∈ [blk nb nl, blk ab ad, blk ib il, blk tb tl] →
        (x - 8#64).toNat + (max n 1 + 8) ≤ 2 ^ 48 →
        readLe (U b).mem (x - 8#64) 8 = readLe (W b).mem (x - 8#64) 8 := fun b x n hm hb =>
      pre_keep hb (fun a ha => hmU b a (Or.inr (blk_live (L := p.L)
        (Lx := [blk nb nl, blk ab ad, blk ib il, blk tb tl] ++ N) (List.mem_append_left _ hm) a ha)))
    have kM : ∀ b (o : Nat), o + 8 ≤ 0x100 →
        (U b).mem.read64 (p.sp + BitVec.ofNat 64 o) = (W b).mem.read64 (p.sp + BitVec.ofNat 64 o) :=
      fun b o ho => read64_congr (P := fun a => MainFrame p a) (fun a ha => hmU b a (Or.inl ha)) _
        (fun i hi => gmf_off h48 o 8 (by omega) i hi)
    refine gfree4 hz (nb := nb) (ab := ab) (ib := ib) (tb := tb) (N := N)
      ⟨xi_mono hXU ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h, fun a ha => ha⟩,
        fun b => hpcU b, fun b => hU b⟩ hO3 (gfix_19 hW.fx rU)
      (fun b => (rU b 23#5 (by decide) (by decide)).trans (hW.x23 b))
      (fun b => (rU b 28#5 (by decide) (by decide)).trans (hW.x28 b))
      (fun b => (kM b 0x48 (by omega)).trans (hW.tbm b))
      (fun b => (kM b 0x60 (by omega)).trans (hW.ibm b))
      (fun b => (kU b (by simp) hbN).trans (hW.pn b))
      (fun b => (kU b (by simp) hbA).trans (hW.pa b))
      (fun b => (kU b (by simp) hbI).trans (hW.pi b))
      (fun b => (kU b (by simp) hbT).trans (hW.pt b)) ?_
    intro V hV hfV
    refine h V ⟨⟨hV.xi, hV.pc, fun b => gr_mono hz (hV.r b) ?_ ?_ ?_⟩, hW.nO, hW.nne, hfV⟩
    · rw [hcs.1]; simp only [Bool.false_eq_true, if_false]; omega
    · rw [hcs.2.1]; simp only [Bool.false_eq_true, if_false]; omega
    · rw [hcs.2.2]; simp only [Bool.false_eq_true, if_false]; omega
  · -- in place: cbz taken
    have hob : ob = ib := hW.oip rfl
    subst hob
    refine xstepR' htl 0x15e4 (.cbz .W32 false (.gpr 8#5) 0xc#64)
      (fun b => (W b).regs.write 8#5 (if true then 0#64 else 1#64)) (pcO 0x15f0) rfl
      (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (gnl 0x15e4 (by decide) (by decide) (by decide))
      hX1 (fun _ => rfl)
      (fun b => by
        rw [exec_cbz32, cbz32_v _ true (by
          show ((W b).regs.write 8#5 (if true then 0#64 else 1#64)).read 8#5 = _
          rw [rws])]
        rfl)
      (fun i hi => hX1.low.1 i hi) ?_
    intro hX2
    have hGA : GA nb ab ob tb ob nl ad il tl true ++ N =
        [blk nb nl, blk ab ad, blk ob il] ++ [blk tb tl] ++ N := by simp [GA]
    have hR2 : ∀ b, GR H E C env p si (Y b) ([blk nb nl, blk ab ad, blk ob il] ++ [blk tb tl] ++ N)
        (p.O ++ N) Q2 (p.b - costP (GA nb ab ob tb ob nl ad il tl true) - firstOf N * errFirstPhys)
        (p.n - costC (GA nb ab ob tb ob nl ad il tl true) - firstOf N * errFirstCount)
        (p.t - costB (GA nb ab ob tb ob nl ad il tl true) - firstOf N * errFirstBytes) (nl + ad + il + tl)
        { W b with regs := (W b).regs.write 8#5 (if true then 0#64 else 1#64), pc := pcO 0x15f0 } :=
      fun b => by rw [← hGA]; exact gr_regs' hz (hW.ba.r b) (hO _) _ _
    refine gfree4 hz (nb := nb) (ab := ab) (ib := ob) (tb := tb) (N := N)
      ⟨xi_mono hX2 ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h, fun a ha => by
        rcases ha with h1 | h1 | h1 | h1
        · exact Or.inl h1
        · exact Or.inr (Or.inr (Or.inl h1))
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr h1)⟩, fun _ => rfl, hR2⟩ hO3
      (gfix_19 hW.fx fun b i a1 _ => w8_hi _ _ i a1)
      (fun b => (w8_hi _ _ 23#5 (by decide)).trans (hW.x23 b))
      (fun b => (w8_hi _ _ 28#5 (by decide)).trans (hW.x28 b))
      (fun b => hW.tbm b) (fun b => hW.ibm b) (fun b => hW.pn b) (fun b => hW.pa b) (fun b => hW.pi b)
      (fun b => hW.pt b) ?_
    intro V hV hfV
    refine h V ⟨⟨hV.xi, hV.pc, fun b => gr_mono hz (hV.r b) ?_ ?_ ?_⟩, hW.nO, hW.nne, hfV⟩
    · rw [hcs.1]; simp only [if_true]; omega
    · rw [hcs.2.1]; simp only [if_true]; omega
    · rw [hcs.2.2]; simp only [if_true]; omega

end Q850.Gat

end
end

section
section
/-!
# q850 `gather:`: the inlined `write_all` loop at main-code offsets (port of SealBW2's `wr_loop`,
whose `WLCode` assumes offsets past `0x1950`)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New Q850.Seal

namespace Q850.Gat

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem gnlA {o j : Nat} (h1 : 0x760 ≤ o) (hn : o + 0x24 ≤ 0x194c ∨ 0x194c < o) (hj : j ≤ 0x20)
    (h2 : o + j < 0x3000) :
    BitVec.ofNat 64 (0x1001000 + (o + j)) ≠ loopHead ∧
      BitVec.ofNat 64 (0x1001000 + (o + j)) ≠ mainEpilogue :=
  gnl (o + j) (by omega) h2 (by omega)

/-- The loop's instructions at `o`. -/
structure GWLCode (o : Nat) (rC rR : BitVec 5) (offZ offbl : BitVec 64) : Prop where
  d0 : decode (word o) = some (.cbz .W64 false (.gpr rR) offZ)
  d1 : decode (word (o + 4)) = some (.moveWide .W32 .MOVZ (.gpr 0#5) 1#16 0)
  d2 : decode (word (o + 8)) = some (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr rC) .LSL 0)
  d3 : decode (word (o + 0xc)) = some (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr rR) .LSL 0)
  d4 : decode (word (o + 0x10)) = some (.bl offbl)
  d5 : decode (word (o + 0x14)) = some (.addSubImm .W64 .SUBS .xzr (.gpr 0#5) 0#12 false)
  d6 : decode (word (o + 0x18)) = some (.addSubShift .W64 .ADD (.gpr rC) (.gpr rC) (.gpr 0#5) .LSL 0)
  d7 : decode (word (o + 0x1c)) = some (.addSubShift .W64 .SUB (.gpr rR) (.gpr rR) (.gpr 0#5) .LSL 0)
  d8 : decode (word (o + 0x20)) = some (.bCond .GT 0xffffffffffffffe0#64)
  bl : BitVec.ofNat 64 (0x1001000 + (o + 0x10)) + offbl = writeAddr
  ra : BitVec.ofNat 64 (0x1001000 + (o + 0x14)) ∈ returnSites writeAddr
  rne : BitVec.ofNat 64 (0x1001000 + (o + 0x14)) ≠ writeAddr
  lo : 0x760 ≤ o
  hi : o + 0x24 < 0x3000
  al : o % 4 = 0
  c31 : (rC == 31#5) = false
  r31 : (rR == 31#5) = false
  cr : rC ≠ rR
  c0 : rC ≠ 0#5 ∧ rC ≠ 1#5 ∧ rC ≠ 2#5 ∧ rC ≠ 30#5
  r0 : rR ≠ 0#5 ∧ rR ≠ 1#5 ∧ rR ≠ 2#5 ∧ rR ≠ 30#5
  cb : 19 ≤ rC.toNat ∧ rC.toNat ≤ 29
  rb : 19 ≤ rR.toNat ∧ rR.toNat ≤ 29
  nh : o + 0x24 ≤ 0x194c ∨ 0x194c < o

theorem maxRw_pos : 0 < maxRwCount := by decide

/-- One iteration from the head with `d < n` written: back to the head with
`d + min (n - d) maxRwCount`. -/
theorem gwr_iter (hio : IoOk (kernelProgram k)) (htl : TokLike St) {S : Secrets} (hcl : AfterClosed S)
    {o : Nat} {rC rR : BitVec 5} {offZ offbl : BitVec 64} (hc : GWLCode o rC rR offZ offbl)
    {u sp0 lo : BitVec 64} {n d : Nat} {J : Nat → Bool → State → Prop}
    (hal : sp0.toNat % 16 = 0) (hlo : lo.toNat + 256 ≤ sp0.toNat) (h48 : sp0.toNat ≤ 2 ^ 48)
    (hstkS : ∀ a, stackBelow lo sp0 a → S.mem a) (hun : u.toNat + n ≤ 2 ^ 48)
    (hJreg : ∀ d b (w : State) (R' : RegFile) (pc' : BitVec 64) (ps : PState), J d b w →
      (∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ rC → i ≠ rR → R'.read i = w.regs.read i) →
      J d b { w with regs := R', pc := pc', pstate := ps })
    (hJpre : ∀ d b (w : State), J d b w → d < n → StdoutOk w ∧
      (∀ a, stackBelow lo sp0 a → IsRw w.mem a ∧ ¬ InImage a) ∧
      (∀ a, InRange (u + BitVec.ofNat 64 d) (n - d) a → IsRw w.mem a ∧ ¬ stackBelow lo sp0 a))
    (hJwr : ∀ d b (w v : State), J d b w → d < n → WrEff lo sp0 (n - d) w v →
      J (d + min (n - d) maxRwCount) b v)
    {W : Bool → State} (hX : XI S W) (hW : WLHead o rC rR u sp0 n d J W)
    (hd : d < n)
    (hnext : ∀ W' : Bool → State, XI S W' →
      WLHead o rC rR u sp0 n (d + min (n - d) maxRwCount) J W' → TReach k St W' Q) :
    TReach k St W Q := by
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, hbl, hra, hrne, hlo', hhi, h4, c31, r31, hcr,
    ⟨c0, c1, c2, c30⟩, ⟨r0, r1, r2, r30⟩, hcb, hrb, hnh⟩ := hc
  have pW : ∀ i : BitVec 5, ¬ S.regs i → (W false).regs.read i = (W true).regs.read i :=
    fun i hi => hX.low.1 i hi
  have hnd : n - d ≠ 0 := by omega
  have hR0 : ∀ b, (W b).regs.read rR ≠ 0#64 := fun b => by
    rw [hW.xr b]; intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (by omega)] at this; omega
  -- cbz xR (not taken)
  refine xstepR' htl o (.cbz .W64 false (.gpr rR) offZ) (fun b => (W b).regs)
    (BitVec.ofNat 64 (0x1001000 + (o + 4))) d0 (by omega) h4 (by simp) rfl (fun _ _ => rfl)
    (by have := gnlA (o := o) (j := 0) hlo' hnh (by omega) (by omega); simpa using this) hX hW.pc
    (fun b => by rw [exec_cbz64 _ _ _ r31, if_neg (hR0 b), hW.pc b, pcA]) pW ?_
  intro hX1
  -- mov w0, #1
  let R1 : Bool → RegFile := fun b => (W b).regs.write 0#5 ((1#16).zeroExtend 64)
  have pR1 := pubw (R := fun b => (W b).regs) pW 0#5 (fun _ => (1#16).zeroExtend 64) (fun _ => rfl)
  refine xstepR' htl (o + 4) (.moveWide .W32 .MOVZ (.gpr 0#5) 1#16 0) R1
    (BitVec.ofNat 64 (0x1001000 + (o + 8))) d1 (by omega) (by omega) (by simp) rfl (fun _ _ => rfl)
    (by have := gnlA (o := o) (j := 4) hlo' hnh (by omega) (by omega); simpa using this) hX1 (fun _ => rfl)
    (fun b => by rw [exec_movz32 _ _ _ rfl, pcA, Nat.add_assoc]) pR1 ?_
  intro hX2
  -- mov x1, xC
  have hR1c : ∀ b, (R1 b).read rC = u + BitVec.ofNat 64 d := fun b => by
    show ((W b).regs.write 0#5 _).read rC = _
    rw [rd_write, if_neg c0, hW.xc b]
  let R2 : Bool → RegFile := fun b => (R1 b).write 1#5 ((R1 b).read rC)
  have pR2 := pubw (R := R1) pR1 1#5 (fun b => (R1 b).read rC) (fun _ => by rw [hR1c, hR1c])
  refine xstepR' htl (o + 8) (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr rC) .LSL 0) R2
    (BitVec.ofNat 64 (0x1001000 + (o + 0xc))) d2 (by omega) (by omega) (by simp) rfl (fun _ _ => rfl)
    (by have := gnlA (o := o) (j := 8) hlo' hnh (by omega) (by omega); simpa using this) hX2 (fun _ => rfl)
    (fun b => by rw [exec_movx _ _ _ rfl c31, pcA, Nat.add_assoc]) pR2 ?_
  intro hX3
  -- mov x2, xR
  have hR2r : ∀ b, (R2 b).read rR = BitVec.ofNat 64 (n - d) := fun b => by
    show (((W b).regs.write 0#5 _).write 1#5 _).read rR = _
    rw [rd_write, if_neg r1, rd_write, if_neg r0, hW.xr b]
  let R3 : Bool → RegFile := fun b => (R2 b).write 2#5 ((R2 b).read rR)
  have pR3 := pubw (R := R2) pR2 2#5 (fun b => (R2 b).read rR) (fun _ => by rw [hR2r, hR2r])
  refine xstepR' htl (o + 0xc) (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr rR) .LSL 0) R3
    (BitVec.ofNat 64 (0x1001000 + (o + 0x10))) d3 (by omega) (by omega) (by simp) rfl (fun _ _ => rfl)
    (by have := gnlA (o := o) (j := 0xc) hlo' hnh (by omega) (by omega); simpa using this) hX3 (fun _ => rfl)
    (fun b => by rw [exec_movx _ _ _ rfl r31, pcA, Nat.add_assoc]) pR3 ?_
  intro hX4
  -- bl write
  let ra : BitVec 64 := BitVec.ofNat 64 (0x1001000 + (o + 0x14))
  let R4 : Bool → RegFile := fun b => (R3 b).write 30#5 ra
  have pR4 := pubw (R := R3) pR3 30#5 (fun _ => ra) (fun _ => rfl)
  refine xstepR' htl (o + 0x10) (.bl offbl) R4 writeAddr d4 (by omega) (by omega) (by simp)
    rfl (fun _ _ => rfl) (by have := gnlA (o := o) (j := 0x10) hlo' hnh (by omega) (by omega); simpa using this)
    hX4 (fun _ => rfl)
    (fun b => by
      rw [exec_bl]; dsimp only
      rw [pcA, Nat.add_assoc, hbl]) pR4 ?_
  intro hX5
  have hx0 : ∀ b, (R4 b).read 0#5 = 1#64 := fun b => by
    simp +decide only [R4, R3, R2, R1, rd_write, if_false, if_true, ↓reduceIte]
  have hx1 : ∀ b, (R4 b).read 1#5 = u + BitVec.ofNat 64 d := fun b => by
    have := hR1c b
    simp +decide only [R4, R3, R2, rd_write, if_false, if_true, ↓reduceIte] at this ⊢; exact this
  have hx2 : ∀ b, (R4 b).read 2#5 = BitVec.ofNat 64 (n - d) := fun b => by
    have := hR2r b
    simp +decide only [R4, R3, rd_write, if_false, if_true, ↓reduceIte] at this ⊢; exact this
  have hxr : ∀ b (i : BitVec 5), ¬ (i = 0#5 ∨ i = 1#5 ∨ i = 2#5 ∨ i = 30#5) →
      (R4 b).read i = (W b).regs.read i := by
    intro b i hi
    simp only [R4, R3, R2, R1, rd_write]
    simp only [show ¬ i = 30#5 from fun e => hi (Or.inr (Or.inr (Or.inr e))),
      show ¬ i = 2#5 from fun e => hi (Or.inr (Or.inr (Or.inl e))),
      show ¬ i = 1#5 from fun e => hi (Or.inr (Or.inl e)),
      show ¬ i = 0#5 from fun e => hi (Or.inl e), if_false]
  have hJX : ∀ b, J d b { W b with regs := R4 b, pc := writeAddr, pstate := (W b).pstate } :=
    fun b => hJreg d b (W b) (R4 b) writeAddr (W b).pstate (hW.j b) (fun i h1 h2 _ _ => hxr b i (by
      rintro (rfl | rfl | rfl | rfl) <;> simp at h1 h2))
  have hpre := fun b => hJpre d b _ (hJX b) hd
  have hud : (u + BitVec.ofNat 64 d).toNat = u.toNat + d := Q786.toNat_add_ofNat _ _ (by omega)
  refine wr_call hio htl hcl hX5 lo sp0 (u + BitVec.ofNat 64 d) (n - d) ra hra hrne
    (fun _ => rfl) (fun b => hW.sp b) hal hlo h48 hx0 hx1 hx2 (fun b => rws _ _ _)
    (fun b a ha => (hpre b).2.1 a ha) hstkS
    (fun b a ha => (hpre b).2.2 a ha) (by rw [hud]; omega) (fun b => (hpre b).1) ?_
  intro U hXU hU hUpc
  let r := min (n - d) maxRwCount
  have hr0 : 0 < r := by have := maxRw_pos; simp only [r]; omega
  have hrle : r ≤ n - d := Nat.min_le_left _ _
  have hr63 : r < 2 ^ 63 := by simp only [r, maxRwCount]; omega
  have hJU : ∀ b, J (d + r) b (U b) := fun b => hJwr d b _ (U b) (hJX b) hd (hU b)
  have pU : ∀ i : BitVec 5, ¬ S.regs i → (U false).regs.read i = (U true).regs.read i :=
    fun i hi => hXU.low.1 i hi
  have hUx0 : ∀ b, (U b).regs.read 0#5 = BitVec.ofNat 64 r := fun b => (hU b).x0
  have hUc : ∀ b, (U b).regs.read rC = u + BitVec.ofNat 64 d := fun b => by
    rw [(hU b).keep rC hcb.1 hcb.2]
    show (R4 b).read rC = _
    rw [hxr b rC (by rintro (h | h | h | h) <;> simp_all)]; exact hW.xc b
  have hUr : ∀ b, (U b).regs.read rR = BitVec.ofNat 64 (n - d) := fun b => by
    rw [(hU b).keep rR hrb.1 hrb.2]
    show (R4 b).read rR = _
    rw [hxr b rR (by rintro (h | h | h | h) <;> simp_all)]; exact hW.xr b
  -- cmp x0, #0
  let P1 : PState := cmp64 (BitVec.ofNat 64 r) 0#64
  refine xstepR htl (o + 0x14) (.addSubImm .W64 .SUBS .xzr (.gpr 0#5) 0#12 false) (fun b => (U b).regs)
    sp0 (BitVec.ofNat 64 (0x1001000 + (o + 0x18))) (fun _ => P1) d5 (by omega) (by omega) (by simp) rfl
    (fun _ _ => rfl) (by have := gnlA (o := o) (j := 0x14) hlo' hnh (by omega) (by omega); simpa using this) hXU hUpc
    (fun b => by rw [exec_cmpi0 _ _ rfl, hUx0 b, hUpc b, ← (hU b).sp, pcA, Nat.add_assoc]) pU
    (fun _ => rfl) ?_
  intro hY1
  -- add xC, xC, x0
  let R6 : Bool → RegFile := fun b => (U b).regs.write rC ((U b).regs.read rC + (U b).regs.read 0#5)
  have pR6 := pubw (R := fun b => (U b).regs) pU rC
    (fun b => (U b).regs.read rC + (U b).regs.read 0#5) (fun _ => by rw [hUc, hUc, hUx0, hUx0])
  refine xstepR' htl (o + 0x18) (.addSubShift .W64 .ADD (.gpr rC) (.gpr rC) (.gpr 0#5) .LSL 0) R6
    (BitVec.ofNat 64 (0x1001000 + (o + 0x1c))) d6 (by omega) (by omega) (by simp) rfl (fun _ _ => rfl)
    (by have := gnlA (o := o) (j := 0x18) hlo' hnh (by omega) (by omega); simpa using this) hY1 (fun _ => rfl)
    (fun b => by rw [exec_addr _ _ _ _ c31 c31 rfl, pcA, Nat.add_assoc]) pR6 ?_
  intro hY2
  -- sub xR, xR, x0
  have h6r : ∀ b, (R6 b).read rR = BitVec.ofNat 64 (n - d) := fun b => by
    simp only [R6]; rw [rwn _ _ (Ne.symm hcr)]; exact hUr b
  have h60 : ∀ b, (R6 b).read 0#5 = BitVec.ofNat 64 r := fun b => by
    simp only [R6]; rw [rwn _ _ (Ne.symm c0)]; exact hUx0 b
  let R7 : Bool → RegFile := fun b => (R6 b).write rR ((R6 b).read rR - (R6 b).read 0#5)
  have pR7 := pubw (R := R6) pR6 rR (fun b => (R6 b).read rR - (R6 b).read 0#5)
    (fun _ => by rw [h6r, h6r, h60, h60])
  refine xstepR' htl (o + 0x1c) (.addSubShift .W64 .SUB (.gpr rR) (.gpr rR) (.gpr 0#5) .LSL 0) R7
    (BitVec.ofNat 64 (0x1001000 + (o + 0x20))) d7 (by omega) (by omega) (by simp) rfl (fun _ _ => rfl)
    (by have := gnlA (o := o) (j := 0x1c) hlo' hnh (by omega) (by omega); simpa using this) hY2 (fun _ => rfl)
    (fun b => by rw [exec_subr _ _ _ _ r31 r31 rfl, pcA, Nat.add_assoc]) pR7 ?_
  intro hY3
  have h7c : ∀ b, (R7 b).read rC = u + BitVec.ofNat 64 (d + r) := fun b => by
    simp only [R7, R6]; rw [rwn _ _ hcr, rws, hUc b, hUx0 b, BitVec.add_assoc, BitVec.ofNat_add]
  have h7r : ∀ b, (R7 b).read rR = BitVec.ofNat 64 (n - (d + r)) := fun b => by
    simp only [R7]; rw [rws, h6r b, h60 b, ofNat_sub_ofNat _ _ hrle (by omega), Nat.sub_sub]
  have h7k : ∀ b (i : BitVec 5), i ≠ rC → i ≠ rR → (R7 b).read i = (U b).regs.read i := fun b i h1 h2 => by
    simp only [R7, R6]; rw [rwn _ _ h2, rwn _ _ h1]
  have hJ7 : ∀ b (pc' : BitVec 64), J (d + r) b { U b with regs := R7 b, sp := sp0, pc := pc', pstate := P1 } :=
    fun b pc' => by
      have e : ({ U b with regs := R7 b, sp := sp0, pc := pc', pstate := P1 } : State) =
          { U b with regs := R7 b, pc := pc', pstate := P1 } := by rw [← (hU b).sp]
      rw [e]; exact hJreg (d + r) b (U b) (R7 b) pc' P1 (hJU b) (fun i _ _ h1 h2 => h7k b i h1 h2)
  -- b.gt (taken)
  have hcg : ConditionHolds .GT P1 = true := by
    rw [cond_gt0 _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show r < 2 ^ 64 by omega)]
    exact decide_eq_true hr0
  refine xstepR' htl (o + 0x20) (.bCond .GT 0xffffffffffffffe0#64) R7 (BitVec.ofNat 64 (0x1001000 + o))
    d8 (by omega) (by omega) (by simp) rfl (fun _ _ => rfl)
    (by have := gnlA (o := o) (j := 0x20) hlo' hnh (by omega) (by omega); simpa using this) hY3 (fun _ => rfl)
    (fun b => by
      rw [exec_bcond]; dsimp only
      rw [hcg, if_pos rfl, pc_back o (by omega)]) pR7 ?_
  intro hY4
  exact hnext _ hY4 ⟨fun _ => rfl, fun _ => rfl, h7c, h7r, fun b => hJ7 b _⟩

/-- The whole loop from its head with `d ≤ n` written: to `o + offZ` with all `n` bytes written. -/
theorem gwr_loop (hio : IoOk (kernelProgram k)) (htl : TokLike St) {S : Secrets} (hcl : AfterClosed S)
    {o : Nat} {rC rR : BitVec 5} {offZ offbl : BitVec 64} (hc : GWLCode o rC rR offZ offbl)
    {u sp0 lo : BitVec 64} {n : Nat} {J : Nat → Bool → State → Prop}
    (hal : sp0.toNat % 16 = 0) (hlo : lo.toNat + 256 ≤ sp0.toNat) (h48 : sp0.toNat ≤ 2 ^ 48)
    (hstkS : ∀ a, stackBelow lo sp0 a → S.mem a) (hun : u.toNat + n ≤ 2 ^ 48)
    (hJreg : ∀ d b (w : State) (R' : RegFile) (pc' : BitVec 64) (ps : PState), J d b w →
      (∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ rC → i ≠ rR → R'.read i = w.regs.read i) →
      J d b { w with regs := R', pc := pc', pstate := ps })
    (hJpre : ∀ d b (w : State), J d b w → d < n → StdoutOk w ∧
      (∀ a, stackBelow lo sp0 a → IsRw w.mem a ∧ ¬ InImage a) ∧
      (∀ a, InRange (u + BitVec.ofNat 64 d) (n - d) a → IsRw w.mem a ∧ ¬ stackBelow lo sp0 a))
    (hJwr : ∀ d b (w v : State), J d b w → d < n → WrEff lo sp0 (n - d) w v →
      J (d + min (n - d) maxRwCount) b v)
    (hdone : ∀ W : Bool → State, XI S W →
      (∀ b, (W b).pc = BitVec.ofNat 64 (0x1001000 + o) + offZ) → (∀ b, (W b).sp = sp0) →
      (∀ b, (W b).regs.read rC = u + BitVec.ofNat 64 n) → (∀ b, J n b (W b)) → TReach k St W Q) :
    ∀ d (W : Bool → State), d ≤ n → XI S W → WLHead o rC rR u sp0 n d J W → TReach k St W Q := by
  suffices H : ∀ m d (W : Bool → State), n - d ≤ m → d ≤ n → XI S W →
      WLHead o rC rR u sp0 n d J W → TReach k St W Q from
    fun d W hd hX hW => H (n - d) d W (Nat.le_refl _) hd hX hW
  intro m
  induction m with
  | zero =>
    intro d W hm hd hX hW
    have e : d = n := by omega
    subst e
    -- cbz xR (taken)
    obtain ⟨d0, -, -, -, -, -, -, -, -, -, -, -, hlo', hhi, h4, -, r31, -, -, -, -, -, hnh⟩ := hc
    refine xstepR' htl o (.cbz .W64 false (.gpr rR) offZ) (fun b => (W b).regs)
      (BitVec.ofNat 64 (0x1001000 + o) + offZ) d0 (by omega) h4 (by simp) rfl (fun _ _ => rfl)
      (by have := gnlA (o := o) (j := 0) hlo' hnh (by omega) (by omega); simpa using this) hX hW.pc
      (fun b => by rw [exec_cbz64 _ _ _ r31, if_pos (by rw [hW.xr b]; simp), hW.pc b]) hX.low.1 ?_
    intro hX1
    exact hdone _ hX1 (fun _ => rfl) (fun b => hW.sp b) (fun b => hW.xc b)
      (fun b => hJreg d b (W b) (W b).regs _ (W b).pstate (hW.j b) (fun _ _ _ _ _ => rfl))
  | succ m ih =>
    intro d W hm hd hX hW
    rcases Nat.lt_or_ge d n with hdn | hdn
    · have := maxRw_pos
      exact gwr_iter hio htl hcl hc hal hlo h48 hstkS hun hJreg hJpre hJwr hX hW hdn
        (fun W' hX' hW' => ih _ W' (by omega) (by omega) hX' hW')
    · exact ih d W (by omega) hd hX hW

end Q850.Gat

end
end

section
section
/-!
# q850 `gather:`: the write phase's per-run state `GK` (port of SealBW3/BW4's `BK`)

`GK … w0 w`: `GR` at `w`, memory changed since `w0` only in the scratch stack (`write`'s frames
below `sp`) or at the status byte `sp + 0x98`, permissions kept, `x20 x21 x22 x23 x25 x28 x29` kept.
`gwcS`/`gwcO`: the status and output `write_all` loops (`0x1002584`, `0x10025b8`) as `GWLCode`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New Q850.Seal

namespace Q850.Gat

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {Y : Bool → State} {si nl ad il tl : Nat} {ip : Bool}

theorem gwcS : GWLCode 0x1584 26#5 27#5 0x28#64 0xc828#64 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide, by decide,
   by decide, rfl, rfl, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem gwcO : GWLCode 0x15b8 24#5 19#5 0x28#64 0xc7f4#64 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide, by decide,
   by decide, rfl, rfl, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- What the write phase may change in memory. -/
def GWg (p : DrvArgs) (a : BitVec 64) : Prop :=
  DrvScratch p a ∨ InRange (p.sp + 0x98#64) 1 a

/-- The registers the write phase keeps. -/
def GKR (i : BitVec 5) : Prop :=
  i = 20#5 ∨ i = 21#5 ∨ i = 22#5 ∨ i = 23#5 ∨ i = 25#5 ∨ i = 28#5 ∨ i = 29#5

structure GK (H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (E : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (C : HeapEnv → BitVec 64 → Ctx → State → Prop) (env : HeapEnv) (p : DrvArgs) (si : Nat)
    (y : State) (Lx O' : Live) (Q' : List (BitVec 32)) (bb nn tt c : Nat) (w0 w : State) : Prop where
  br : GR H E C env p si y Lx O' Q' bb nn tt c w
  mf : MemFrame (GWg p) w0 w
  pv : ∀ a, w.mem.perm a = w0.mem.perm a ∧ w.mem.vmMeta a = w0.mem.vmMeta a
  rg : ∀ i, GKR i → w.regs.read i = w0.regs.read i

theorem gkr_rng {i : BitVec 5} (h : GKR i) : 19 ≤ i.toNat ∧ i.toNat ≤ 29 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem gk_refl {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {y w0 : State}
    (h : GR H E C env p si y Lx O' Q' bb nn tt c w0) : GK H E C env p si y Lx O' Q' bb nn tt c w0 w0 :=
  ⟨h, memFrame_refl _ _, fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩

theorem gk_regs (hz : GEnv k H E C env p s Y si nl ad il tl ip) {b : Bool}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w0 w : State}
    (h : GK H E C env p si (Y b) Lx O' Q' bb nn tt c w0 w)
    (hO' : ∀ a, InLive O' a → InLive (p.L ++ Lx) a) (R : RegFile) (pc' : BitVec 64) (ps : PState)
    (hR : ∀ i, GKR i → R.read i = w.regs.read i) :
    GK H E C env p si (Y b) Lx O' Q' bb nn tt c w0 { w with regs := R, pc := pc', pstate := ps } :=
  ⟨gr_regs hz h.br hO' R pc' ps, h.mf, h.pv, fun i hi => (hR i hi).trans (h.rg i hi)⟩

/-- `GK` after a `write` call from `sp`. -/
theorem gk_wr (hz : GEnv k H E C env p s Y si nl ad il tl ip) {b : Bool}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w0 w v : State} {n : Nat}
    (h : GK H E C env p si (Y b) Lx O' Q' bb nn tt c w0 w)
    (hO' : ∀ a, InLive O' a → InLive (p.L ++ Lx) a) (he : WrEff p.stackLo p.sp n w v) :
    GK H E C env p si (Y b) Lx O' Q' bb nn tt c w0 v := by
  obtain ⟨t, hos⟩ := he.os
  refine ⟨gr_step hz h.br hO' (F := stackBelow p.stackLo p.sp) (fun a ha => Or.inl (Or.inl ha))
      he.mf he.pk he.tp (he.sp.trans h.br.sp.symm) ?_ ?_ ?_ h.br.cle, ?_,
    fun a => ⟨(he.pk a).1.trans (h.pv a).1, (he.pk a).2.trans (h.pv a).2⟩,
    fun i hi => (he.keep i (gkr_rng hi).1 (gkr_rng hi).2).trans (h.rg i hi)⟩
  · rw [hos]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [hos]; exact ⟨rfl, rfl, fun _ _ => rfl⟩
  · rw [hos]; exact h.br.fd0
  · refine memFrame_mono (memFrame_trans h.mf he.mf) fun a ha => ?_
    rcases ha with ha | ha
    · exact ha
    · exact Or.inl ha

/-- `GK` after the status byte's store at `sp + 0x98`. -/
theorem gk_st8 (hz : GEnv k H E C env p s Y si nl ad il tl ip) {b : Bool}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w0 w : State}
    (h : GK H E C env p si (Y b) Lx O' Q' bb nn tt c w0 w)
    (hO' : ∀ a, InLive O' a → InLive (p.L ++ Lx) a) (v : BitVec 8) (pc' : BitVec 64)
    (hrw : IsRw w.mem (p.sp + 0x98#64)) :
    GK H E C env p si (Y b) Lx O' Q' bb nn tt c w0
      { w with mem := w.mem.write8 (p.sp + 0x98#64) v, pc := pc' } := by
  have h48 := g48 hz
  have e3 : (p.sp + 0x98#64).toNat = p.sp.toNat + 0x98 := toNat_add_ofNat _ 0x98 (by omega)
  have hmf : MemFrame (InRange (p.sp + 0x98#64) 1) w { w with mem := w.mem.write8 (p.sp + 0x98#64) v, pc := pc' } :=
    fun a ha => ⟨(write8_pv v hrw a).1, (write8_pv v hrw a).2, by
      show (w.mem.write8 _ v).read8 a = _
      rw [read8_write8, if_neg (fun e => ha (by subst e; unfold InRange; omega))]⟩
  refine ⟨gr_step hz h.br hO' (F := InRange (p.sp + 0x98#64) 1)
      (fun a ha => Or.inl (Or.inr (Or.inr (Or.inr (by unfold InRange at ha ⊢; omega)))))
      hmf (fun a => write8_pv v hrw a) rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, fun _ _ => rfl⟩
      h.br.fd0 h.br.cle, ?_,
    fun a => ⟨(write8_pv v hrw a).1.trans (h.pv a).1, (write8_pv v hrw a).2.trans (h.pv a).2⟩, h.rg⟩
  refine memFrame_mono (memFrame_trans h.mf hmf) fun a ha => ?_
  rcases ha with ha | ha
  · exact ha
  · exact Or.inr ha

/-- A frame word `[sp + j, sp + j + 8)` below the status byte is kept under `GK`. -/
theorem gk_r64 (hz : GEnv k H E C env p s Y si nl ad il tl ip) {b : Bool}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w0 w : State}
    (h : GK H E C env p si (Y b) Lx O' Q' bb nn tt c w0 w) (j : Nat) (hj : j + 8 ≤ 0x98) :
    w.mem.read64 (p.sp + BitVec.ofNat 64 j) = w0.mem.read64 (p.sp + BitVec.ofNat 64 j) := by
  have h48 := g48 hz
  refine read64_congr (P := fun a => ¬ GWg p a) (fun a ha => (h.mf a ha).2.2) _ fun i hi => ?_
  have e1 : (p.sp + BitVec.ofNat 64 j).toNat = p.sp.toNat + j := toNat_add_ofNat _ _ (by omega)
  have e2 : (p.sp + BitVec.ofNat 64 j + BitVec.ofNat 64 i).toNat = p.sp.toNat + j + i := by
    rw [toNat_add_ofNat _ _ (by rw [e1]; omega), e1]
  have e3 : (p.sp + 0x98#64).toNat = p.sp.toNat + 0x98 := toNat_add_ofNat _ 0x98 (by omega)
  unfold GWg DrvScratch stackBelow InRange; rw [e2, e3]; omega

/-- A body block's bytes are off `GWg`. -/
theorem gk_blk (hz : GEnv k H E C env p s Y si nl ad il tl ip) {b : Bool}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : GR H E C env p si (Y b) Lx O' Q' bb nn tt c w) {e : BitVec 64 × Nat} (he : e ∈ Lx)
    (a : BitVec 64) (ha : InRange e.1 e.2 a) : ¬ GWg p a := by
  have h48 := g48 hz
  have hb := (gblk_nf hz hr he).2 a ha
  have e3 : (p.sp + 0x98#64).toNat = p.sp.toNat + 0x98 := toNat_add_ofNat _ 0x98 (by omega)
  rintro (h' | h')
  · exact hb.2.2.2.2 h'
  · refine hb.2.1 ((glf hz).2.2.2.2 a ?_).1
    unfold MainFrame InRange mainFrameSize; unfold InRange at h'; rw [e3] at h'; omega

/-- `G6` at `V` from `G6` at `W` and `GK` from `W` to `V`. -/
theorem gk_g6 (hz : GEnv k H E C env p s Y si nl ad il tl ip) {nb ab ib tb ob : BitVec 64}
    {N : Live} {Q2 : List (BitVec 32)} {pc0 pc : BitVec 64} {W V : Bool → State}
    (hW : G6 H E C env p Y si nl ad il tl ip nb ab ib tb ob N Q2 pc0 W)
    (hX : XI (GS5 p nb ab ib tb ob nl ad il tl) V) (hpc : ∀ b, (V b).pc = pc)
    (hK : ∀ b, GK H E C env p si (Y b) (GA nb ab ib tb ob nl ad il tl ip ++ N) (p.O ++ N) Q2
      (p.b - costP (GA nb ab ib tb ob nl ad il tl ip) - firstOf N * errFirstPhys)
      (p.n - costC (GA nb ab ib tb ob nl ad il tl ip) - firstOf N * errFirstCount)
      (p.t - costB (GA nb ab ib tb ob nl ad il tl ip) - firstOf N * errFirstBytes) (nl + ad + il + tl)
      (W b) (V b)) :
    G6 H E C env p Y si nl ad il tl ip nb ab ib tb ob N Q2 pc V := by
  have kpre : ∀ b (u : BitVec 64) (m : Nat), blk u m ∈ GA nb ab ib tb ob nl ad il tl ip →
      readLe (V b).mem (u - 8#64) 8 = readLe (W b).mem (u - 8#64) 8 := by
    intro b u m hu
    have hu' : blk u m ∈ GA nb ab ib tb ob nl ad il tl ip ++ N := List.mem_append_left _ hu
    have hbd := (gblk_nf hz (hK b).br hu').1
    simp only [blk] at hbd
    refine readLe_congr fun j hj => ((hK b).mf _ ?_).2.2
    exact gk_blk hz (hK b).br hu' _ ((blk_parts0 hbd).2 j hj).1
  have r64 : ∀ b (j : Nat), j + 8 ≤ 0x98 →
      (V b).mem.read64 (p.sp + BitVec.ofNat 64 j) = (W b).mem.read64 (p.sp + BitVec.ofNat 64 j) :=
    fun b j hj => gk_r64 hz (hK b) j hj
  refine ⟨⟨hX, hpc, fun b => (hK b).br⟩, hW.nO, hW.nne,
    fun b i hi => ((hK b).rg i (by rcases hi with h | h | h | h <;> simp [GKR, h])).trans (hW.fx b i hi),
    fun b => ((hK b).rg 23#5 (by simp [GKR])).trans (hW.x23 b),
    fun b => ((hK b).rg 25#5 (by simp [GKR])).trans (hW.x25 b),
    fun b => ((hK b).rg 28#5 (by simp [GKR])).trans (hW.x28 b),
    fun b => (r64 b 0x48 (by omega)).trans (hW.tbm b),
    fun b => (r64 b 0x50 (by omega)).trans (hW.ilm b),
    fun b => (r64 b 0x60 (by omega)).trans (hW.ibm b),
    fun b => (kpre b nb nl (by simp [GA])).trans (hW.pn b),
    fun b => (kpre b ab ad (by simp [GA])).trans (hW.pa b),
    fun b => (kpre b ib il (by simp [GA])).trans (hW.pi b),
    fun b => (kpre b tb tl (by simp [GA])).trans (hW.pt b),
    fun hip b => (kpre b ob il (by subst hip; simp [GA])).trans (hW.po hip b), hW.oip,
    fun b a ha => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hW.orw b a ha
  exact ⟨isRw_of_pv ((hK b).pv a).1 ((hK b).pv a).2 h1, h2, h3⟩

/-- StdoutOk at any body state. -/
theorem g_out (hz : GEnv k H E C env p s Y si nl ad il tl ip) {b : Bool}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : GR H E C env p si (Y b) Lx O' Q' bb nn tt c w) : StdoutOk w := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ho, -⟩ := tokEntry_drvMem hz.he b
  unfold StdoutOk
  rw [hr.fds 1#64 (by decide), hz.hY.w.os b]; exact ho

end Q850.Gat

end
end

section
section
/-!
# q850 `gather:`: `g_stat`, the status byte and its `write_all` (`0x100256c` to `0x10025ac`)

```
256c cmp   w0, #0
2570 mov   w24, w0
2574 sub   x26, x29, #8             ; sp + 0x98
2578 cset  w8, ne
257c mov   w27, #1
2580 sturb w8, [x29, #-8]
2584 … write_all loop (x26 cursor, x27 left = 1), exit cbz x27 -> 25ac
```
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New Q850.Seal

namespace Q850.Gat

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {Y : Bool → State} {si nl ad il tl : Nat} {ip : Bool}

theorem gs5_closed (nb ab ib tb ob : BitVec 64) : AfterClosed (GS5 p nb ab ib tb ob nl ad il tl) := by
  unfold GS5 GS4
  exact afterClosed_addMem (afterClosed_addMem (afterClosed_addMem (afterClosed_addMem
    (afterClosed_addMem (afterClosed_drvSec p) _) _) _) _) _

theorem gs5_scr {nb ab ib tb ob : BitVec 64} {a : BitVec 64} (h : DrvScratch p a) :
    (GS5 p nb ab ib tb ob nl ad il tl).mem a :=
  Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))

theorem gO_N {L A N O : Live} (hO : ∀ a, InLive O a → InLive L a) :
    ∀ a, InLive (O ++ N) a → InLive (L ++ (A ++ N)) a := by
  rintro a ⟨e, he, ha⟩
  rcases List.mem_append.1 he with he | he
  · exact inLive_l (hO a ⟨e, he, ha⟩)
  · exact inLive_r (inLive_r ⟨e, he, ha⟩)

theorem e_98 (f : BitVec 64) : f + 0xa0#64 - (8#12).zeroExtend 64 = f + 0x98#64 := by
  rw [show (8#12).zeroExtend 64 = (8#64 : BitVec 64) by decide]
  apply BitVec.eq_of_toNat_eq
  have := f.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem e_98' (f : BitVec 64) : f + 0xa0#64 + 0xfffffffffffffff8#64 = f + 0x98#64 := by
  rw [BitVec.add_assoc]; rfl

theorem gkr_ne {i : BitVec 5} (h : GKR i) : i ≠ 19#5 ∧ i ≠ 24#5 ∧ i ≠ 26#5 ∧ i ≠ 27#5 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem g_wloop_facts (hz : GEnv k H E C env p s Y si nl ad il tl ip) :
    p.sp.toNat % 16 = 0 ∧ p.stackLo.toNat + 256 ≤ p.sp.toNat ∧ p.sp.toNat ≤ 2 ^ 48 := by
  have hdm := tokEntry_drvMem hz.he false
  have hqal : p.sp.toNat % 16 = 0 := hdm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlo : p.stackLo.toNat + drvStackNeed ≤ p.sp.toNat :=
    hdm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h48 := g48 hz
  simp only [drvStackNeed] at hlo
  exact ⟨hqal, by omega, by omega⟩

theorem g_stat (hz : GEnv k H E C env p s Y si nl ad il tl ip) {nb ab ib tb ob : BitVec 64}
    {N : Live} {Q2 : List (BitVec 32)} {r : BitVec 64} {W : Bool → State}
    (hW : G6 H E C env p Y si nl ad il tl ip nb ab ib tb ob N Q2 0x100256c#64 W)
    (hr0 : ∀ b, (W b).regs.read 0#5 = r)
    (h : ∀ V, G6 H E C env p Y si nl ad il tl ip nb ab ib tb ob N Q2 0x10025ac#64 V →
      (∀ b, (V b).regs.read 24#5 = (r.setWidth 32).zeroExtend 64) →
      TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  have hio := ChachaPolyCt.ioOk k hz.hk
  have hcl := gs5_closed (p := p) (nl := nl) (ad := ad) (il := il) (tl := tl) nb ab ib tb ob
  obtain ⟨hqal, hlo, hsp48⟩ := g_wloop_facts hz
  have h48 := g48 hz
  have hda := tokEntry_drvAt hz.he
  have hX := hW.ba.xi
  have hr := hW.ba.r
  have hO' := gO_N (A := GA nb ab ib tb ob nl ad il tl ip) (N := N) (glf hz).2.2.2.1
  have hpc0 : ∀ b, (W b).pc = pcO 0x156c := hW.ba.pc
  have h29 : ∀ b, (W b).regs.read 29#5 = p.sp + 0xa0#64 := fun b =>
    (gfix_s hz hW.fx b 29#5 (by simp)).trans (hda b).2.2.2.2.2.2.2.2.1
  have pW : ∀ i : BitVec 5, ¬ (GS5 p nb ab ib tb ob nl ad il tl).regs i →
      (W false).regs.read i = (W true).regs.read i := fun i hi => hX.low.1 i hi
  -- cmp w0, #0
  let Fl : PState := flagsWI .SUBS r 0#12
  refine xstepR htl 0x156c (.addSubImm .W32 .SUBS .xzr (.gpr 0#5) 0#12 false) (fun b => (W b).regs)
    p.sp (pcO 0x1570) (fun _ => Fl) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (gnl 0x156c (by decide) (by decide) (by decide)) hX hpc0
    (fun b => by rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl, hr0 b, hpc0 b, ← (hr b).sp]; rfl)
    pW (fun _ => rfl) ?_
  intro hX1
  -- mov w24, w0
  let v24 : BitVec 64 := (r.setWidth 32).zeroExtend 64
  let R1 : Bool → RegFile := fun b => (W b).regs.write 24#5 v24
  have pR1 := pubw (R := fun b => (W b).regs) pW 24#5 (fun _ => v24) (fun _ => rfl)
  refine xstepR' htl 0x1570 (.logicalShift .W32 .ORR (.gpr 24#5) .xzr (.gpr 0#5) .LSL 0) R1
    (pcO 0x1574) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (gnl 0x1570 (by decide) (by decide) (by decide)) hX1 (fun _ => rfl)
    (fun b => by rw [exec_movw _ _ _ rfl rfl]; simp only [hr0 b]; rfl) pR1 ?_
  intro hX2
  -- sub x26, x29, #8
  let R2 : Bool → RegFile := fun b => (R1 b).write 26#5 (p.sp + 0x98#64)
  have pR2 := pubw (R := R1) pR1 26#5 (fun _ => p.sp + 0x98#64) (fun _ => rfl)
  refine xstepR' htl 0x1574 (.addSubImm .W64 .SUB (.gpr 26#5) (.gpr 29#5) 8#12 false) R2
    (pcO 0x1578) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (gnl 0x1574 (by decide) (by decide) (by decide)) hX2 (fun _ => rfl)
    (fun b => by
      rw [exec_subi96 _ _ _ _ rfl rfl]
      have e : (R1 b).read 29#5 = p.sp + 0xa0#64 := by
        simp only [R1]; rw [rwn _ _ (by decide)]; exact h29 b
      simp only [e, e_98]; rfl) pR2 ?_
  intro hX3
  -- cset w8, ne
  let cs : BitVec 64 := if Fl.z = true then 0#64 else 1#64
  let R3 : Bool → RegFile := fun b => (R2 b).write 8#5 cs
  have pR3 := pubw (R := R2) pR2 8#5 (fun _ => cs) (fun _ => rfl)
  refine xstepR' htl 0x1578 (.condSelect .W32 .CSINC (.gpr 8#5) .xzr .xzr .EQ) R3
    (pcO 0x157c) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (gnl 0x1578 (by decide) (by decide) (by decide)) hX3 (fun _ => rfl)
    (fun b => by
      simp only [R3, cs]
      cases hz : Fl.z <;>
      simp [execInstPure, execCondSelect, ConditionHolds, CpuState.readReg, CpuState.readReg32,
        CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hz] <;> rfl) pR3 ?_
  intro hX4
  -- mov w27, #1
  let R4 : Bool → RegFile := fun b => (R3 b).write 27#5 ((1#16).zeroExtend 64)
  have pR4 := pubw (R := R3) pR3 27#5 (fun _ => (1#16).zeroExtend 64) (fun _ => rfl)
  refine xstepR' htl 0x157c (.moveWide .W32 .MOVZ (.gpr 27#5) 1#16 0) R4
    (pcO 0x1580) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (gnl 0x157c (by decide) (by decide) (by decide)) hX4 (fun _ => rfl)
    (fun b => by rw [exec_movz32 _ _ _ rfl]; rfl) pR4 ?_
  intro hX5
  -- sturb w8, [x29, #-8]
  let T5 : Bool → State := fun b => { W b with regs := R4 b, sp := p.sp, pc := pcO 0x1580, pstate := Fl }
  have hX5' : XI (GS5 p nb ab ib tb ob nl ad il tl) T5 := xi_congr (fun b => rfl) hX5
  have eT5 : ∀ b, T5 b = { W b with regs := R4 b, pc := pcO 0x1580, pstate := Fl } := fun b => by
    simp only [T5]; rw [← (hr b).sp]
  have hT5r : ∀ b, GR H E C env p si (Y b) (GA nb ab ib tb ob nl ad il tl ip ++ N) (p.O ++ N) Q2
      (p.b - costP (GA nb ab ib tb ob nl ad il tl ip) - firstOf N * errFirstPhys)
      (p.n - costC (GA nb ab ib tb ob nl ad il tl ip) - firstOf N * errFirstCount)
      (p.t - costB (GA nb ab ib tb ob nl ad il tl ip) - firstOf N * errFirstBytes) (nl + ad + il + tl)
      (T5 b) := fun b => by rw [eT5]; exact gr_regs hz (hr b) hO' _ _ _
  have e98 : (p.sp + 0x98#64).toNat = p.sp.toNat + 0x98 := toNat_add_ofNat _ 0x98 (by omega)
  have hmf98 : ∀ a, InRange (p.sp + 0x98#64) 1 a → MainFrame p a := fun a ha => by
    unfold MainFrame InRange mainFrameSize; unfold InRange at ha; rw [e98] at ha; omega
  have hrw : ∀ b, RwN (T5 b).mem (p.sp + 0x98#64) 1 := fun b => gm_rw hz (hT5r b) 0x98 1 (by omega)
  have hso : ∀ b, StoreOk (T5 b).mem (p.sp + 0x98#64) 1 := fun b =>
    storeOk_of_off (hrw b) fun i hi => by
      have : i = 0 := by omega
      subst this
      simpa using (g_scr hz (hT5r b) _ (Or.inr (hmf98 _ (by unfold InRange; omega)))).2.1
  have h29' : ∀ b, (R4 b).read 29#5 = p.sp + 0xa0#64 := fun b => by
    simp only [R4, R3, R2, R1]
    rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]; exact h29 b
  refine treach_congr (U' := T5) (fun b => rfl) ?_
  refine xstepStr htl 0x1580 .B8 (.gpr 8#5) (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffff8#64)
    (p.sp + 0x98#64) (fun _ => cs) rfl (by decide) (by decide) (gnl 0x1580 (by decide) (by decide) (by decide))
    hX5' (fun _ => rfl)
    (fun b => by simp [checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64]
      simp [T5, h29' b, e_98'])
    (fun b => hrw b)
    (fun b => by
      simp only [T5, CpuState.readReg64, show ((8#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      simp only [R4, R3]; rw [rwn _ _ (by decide), rws]) ?_
  have hX6 := xi_store8 hX5' (p.sp + 0x98#64) (fun _ => cs.truncate 8) (pcO 0x1584) hso (Or.inl rfl)
  let V0 : Bool → State := fun b =>
    { T5 b with mem := (T5 b).mem.write8 (p.sp + 0x98#64) (cs.truncate 8), pc := pcO 0x1584 }
  refine treach_congr (U' := V0) (fun b => rfl) ?_
  -- the write loop
  let J : Nat → Bool → State → Prop := fun _ b w =>
    GK H E C env p si (Y b) (GA nb ab ib tb ob nl ad il tl ip ++ N) (p.O ++ N) Q2
      (p.b - costP (GA nb ab ib tb ob nl ad il tl ip) - firstOf N * errFirstPhys)
      (p.n - costC (GA nb ab ib tb ob nl ad il tl ip) - firstOf N * errFirstCount)
      (p.t - costB (GA nb ab ib tb ob nl ad il tl ip) - firstOf N * errFirstBytes) (nl + ad + il + tl)
      (W b) w ∧
    w.regs.read 24#5 = v24
  have hJ0 : ∀ b, J 0 b (V0 b) := fun b => by
    have hk1 : GK H E C env p si (Y b) (GA nb ab ib tb ob nl ad il tl ip ++ N) (p.O ++ N) Q2
        (p.b - costP (GA nb ab ib tb ob nl ad il tl ip) - firstOf N * errFirstPhys)
        (p.n - costC (GA nb ab ib tb ob nl ad il tl ip) - firstOf N * errFirstCount)
        (p.t - costB (GA nb ab ib tb ob nl ad il tl ip) - firstOf N * errFirstBytes) (nl + ad + il + tl)
        (W b) (T5 b) := by
      rw [eT5]
      refine gk_regs hz (gk_refl (hr b)) hO' _ _ _ fun i hi => ?_
      obtain ⟨n19, n24, n26, n27⟩ := gkr_ne hi
      have n8 : i ≠ 8#5 := by rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      simp only [R4, R3, R2, R1]
      rw [rwn _ _ n27, rwn _ _ n8, rwn _ _ n26, rwn _ _ n24]
    refine ⟨gk_st8 hz hk1 hO' _ _ ((hrw b) 0 (by omega) |> fun h => by simpa using h), ?_⟩
    show (R4 b).read 24#5 = v24
    simp only [R4, R3, R2, R1]
    rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rws]
  refine gwr_loop hio htl hcl gwcS (u := p.sp + 0x98#64) (sp0 := p.sp) (lo := p.stackLo) (n := 1) (J := J)
    hqal hlo hsp48 (fun a ha => gs5_scr ha)
    (by rw [e98]; omega) ?_ ?_ ?_ ?_ 0 V0 (by omega) hX6 ⟨fun _ => rfl, fun b => (hT5r b).sp, ?_, ?_, hJ0⟩
  · intro d b w R' pc' ps hJ hR
    refine ⟨gk_regs hz hJ.1 hO' R' pc' ps fun i hi => ?_, ?_⟩
    · exact hR i (gkr_rng hi).1 (gkr_rng hi).2 (gkr_ne hi).2.2.1 (gkr_ne hi).2.2.2
    · exact (hR 24#5 (by decide) (by decide) (by decide) (by decide)).trans hJ.2
  · intro d b w hJ hd
    have hd0 : d = 0 := by omega
    subst hd0
    refine ⟨g_out hz hJ.1.br, fun a ha => ⟨(g_scr hz hJ.1.br a (Or.inl ha)).1,
      (g_scr hz hJ.1.br a (Or.inl ha)).2.1⟩, fun a ha => ?_⟩
    have ha' : InRange (p.sp + 0x98#64) 1 a := by simpa using ha
    refine ⟨(g_scr hz hJ.1.br a (Or.inr (hmf98 a ha'))).1, ?_⟩
    unfold InRange at ha'; unfold stackBelow; rw [e98] at ha'; omega
  · intro d b w v hJ hd he
    exact ⟨gk_wr hz hJ.1 hO' he, (he.keep 24#5 (by decide) (by decide)).trans hJ.2⟩
  · intro V hXV hpcV hspV h26V hJV
    exact h V (gk_g6 hz hW hXV (fun b => (hpcV b).trans (by decide)) fun b => (hJV b).1)
      (fun b => (hJV b).2)
  · intro b
    show (R4 b).read 26#5 = _
    simp only [R4, R3, R2]
    rw [rwn _ _ (by decide), rwn _ _ (by decide), rws]; simp
  · intro b
    show (R4 b).read 27#5 = _
    simp only [R4]; rw [rws]; rfl

end Q850.Gat

end
end

section
section
/-!
# q850 `gather:`: `g_outw` (the output's `write_all` on success) and **`g_write_pf`**

```
25ac ldr  x19, [sp, #80]            ; il (public)
25b0 cbz  w24, 25e0                 ; the AEAD call failed: nothing to write
25b4 mov  x24, x25                  ; the out buffer
25b8 … write_all loop (x24 cursor, x19 left), exit cbz x19 -> 25e0
```
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New Q850.Seal

namespace Q850.Gat

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {Y : Bool → State} {si nl ad il tl : Nat} {ip : Bool}

theorem cbz32_24 (s : State) (r32 : BitVec 32) (h : s.regs.read 24#5 = r32.zeroExtend 64) :
    (s.readReg .W32 (.gpr 24#5) == 0#64) = decide (r32 = 0#32) := by
  rw [rdW32 _ _ rfl, h]
  have e : ((r32.zeroExtend 64).truncate 32).zeroExtend 64 = r32.setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    have := r32.isLt
    simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth]
    omega
  rw [e]
  by_cases hr : r32 = 0#32
  · subst hr; decide
  · have h1 : r32.setWidth 64 ≠ 0#64 := by
      intro e2; apply hr; apply BitVec.eq_of_toNat_eq
      have h2 := congrArg BitVec.toNat e2
      have := r32.isLt
      rw [BitVec.toNat_setWidth] at h2
      simp only [BitVec.toNat_ofNat] at h2 ⊢
      omega
    simp [h1, hr]

/-- The out buffer lies below `2^48`. -/
theorem gob_bnd (hz : GEnv k H E C env p s Y si nl ad il tl ip) {nb ab ib tb ob : BitVec 64}
    {N : Live} {Q2 : List (BitVec 32)} {pc : BitVec 64} {W : Bool → State}
    (hW : G6 H E C env p Y si nl ad il tl ip nb ab ib tb ob N Q2 pc W) :
    ob.toNat + il ≤ 2 ^ 48 := by
  cases hip : ip
  · have hm : blk ob il ∈ GA nb ab ib tb ob nl ad il tl ip ++ N := by
      apply List.mem_append_left; subst hip; simp [GA]
    have hb := (gblk_nf hz (hW.ba.r false) hm).1
    simp only [blk] at hb
    exact (blk_bnd0 hb).2.1
  · have hm : blk ib il ∈ GA nb ab ib tb ob nl ad il tl ip ++ N := by
      apply List.mem_append_left; simp [GA]
    have hb := (gblk_nf hz (hW.ba.r false) hm).1
    simp only [blk] at hb
    rw [hW.oip hip]; exact (blk_bnd0 hb).2.1

theorem g_outw (hz : GEnv k H E C env p s Y si nl ad il tl ip) {nb ab ib tb ob : BitVec 64}
    {N : Live} {Q2 : List (BitVec 32)} {r32 : BitVec 32} {W : Bool → State}
    (hW : G6 H E C env p Y si nl ad il tl ip nb ab ib tb ob N Q2 0x10025ac#64 W)
    (h24 : ∀ b, (W b).regs.read 24#5 = r32.zeroExtend 64)
    (h : ∀ V, G6 H E C env p Y si nl ad il tl ip nb ab ib tb ob N Q2 0x10025e0#64 V →
      TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  have hio := ChachaPolyCt.ioOk k hz.hk
  have hcl := gs5_closed (p := p) (nl := nl) (ad := ad) (il := il) (tl := tl) nb ab ib tb ob
  obtain ⟨hqal, hlo, hsp48⟩ := g_wloop_facts hz
  have hX := hW.ba.xi
  have hr := hW.ba.r
  have hO' := gO_N (A := GA nb ab ib tb ob nl ad il tl ip) (N := N) (glf hz).2.2.2.1
  have hpc0 : ∀ b, (W b).pc = pcO 0x15ac := hW.ba.pc
  -- ldr x19, [sp, #80]
  let ol : BitVec 64 := BitVec.ofNat 64 il
  refine xLg htl 0x15ac .W64 .X64 19#5 (.Offset .sp 0x50#64) (p.sp + 0x50#64) ol rfl (by decide)
    (by decide) (by decide) (by decide) rfl hX hpc0
    (fun b => by
      simp only [checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned]
      exact g_sa hz _ (hr b).sp)
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64]
      show ((W b).sp + _, _) = _
      rw [(hr b).sp])
    (fun b => canRead_rw (gm_rw hz (hr b) 0x50 8 (by omega)))
    (fun b => by simp only [ldVal, Mem.readSized]; exact hW.ilm b) ?_
  intro hX1
  let W1 : Bool → State := fun b => { W b with regs := (W b).regs.write 19#5 ol, pc := pcO 0x15b0 }
  have hK1 : ∀ b, GK H E C env p si (Y b) (GA nb ab ib tb ob nl ad il tl ip ++ N) (p.O ++ N) Q2
      (p.b - costP (GA nb ab ib tb ob nl ad il tl ip) - firstOf N * errFirstPhys)
      (p.n - costC (GA nb ab ib tb ob nl ad il tl ip) - firstOf N * errFirstCount)
      (p.t - costB (GA nb ab ib tb ob nl ad il tl ip) - firstOf N * errFirstBytes) (nl + ad + il + tl)
      (W b) { W1 b with regs := (W1 b).regs, pc := (W1 b).pc, pstate := (W1 b).pstate } := fun b =>
    gk_regs hz (gk_refl (hr b)) hO' _ _ _ fun i hi => rwn _ _ (gkr_ne hi).1
  have h24' : ∀ b, (W1 b).regs.read 24#5 = r32.zeroExtend 64 := fun b => by
    show ((W b).regs.write 19#5 ol).read 24#5 = _
    rw [rwn _ _ (by decide)]; exact h24 b
  by_cases hr0 : r32 = 0#32
  · -- cbz w24 (taken)
    refine xstepR' htl 0x15b0 (.cbz .W32 false (.gpr 24#5) 0x30#64) (fun b => (W1 b).regs)
      (pcO 0x15e0) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
      (gnl 0x15b0 (by decide) (by decide) (by decide)) hX1 (fun _ => rfl)
      (fun b => by
        rw [exec_cbz32, cbz32_24 _ r32 (h24' b)]
        simp only [hr0, decide_true, if_true]; rfl)
      (fun i hi => hX1.low.1 i hi) ?_
    intro hX2
    exact h _ (gk_g6 hz hW hX2 (fun _ => rfl) fun b => gk_regs hz (hK1 b) hO' (W1 b).regs (pcO 0x15e0)
      (W1 b).pstate (fun _ _ => rfl))
  -- cbz w24 (not taken)
  refine xstepR' htl 0x15b0 (.cbz .W32 false (.gpr 24#5) 0x30#64) (fun b => (W1 b).regs)
    (pcO 0x15b4) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (gnl 0x15b0 (by decide) (by decide) (by decide)) hX1 (fun _ => rfl)
    (fun b => by
      rw [exec_cbz32, cbz32_24 _ r32 (h24' b)]
      simp only [hr0, decide_false, Bool.false_eq_true, if_false]; rfl)
    (fun i hi => hX1.low.1 i hi) ?_
  intro hX2
  -- mov x24, x25
  let R2 : Bool → RegFile := fun b => ((W b).regs.write 19#5 ol).write 24#5 ob
  refine xstepR' htl 0x15b4 (.logicalShift .W64 .ORR (.gpr 24#5) .xzr (.gpr 25#5) .LSL 0) R2
    (pcO 0x15b8) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (gnl 0x15b4 (by decide) (by decide) (by decide)) hX2 (fun _ => rfl)
    (fun b => by
      rw [exec_movx _ _ _ rfl rfl]
      have e : (W1 b).regs.read 25#5 = ob := by
        show ((W b).regs.write 19#5 ol).read 25#5 = ob
        rw [rwn _ _ (by decide)]; exact hW.x25 b
      rw [e]; rfl)
    (pubw (R := fun b => (W b).regs.write 19#5 ol)
      (pubw (R := fun b => (W b).regs) (fun i hi => hX.low.1 i hi) 19#5 (fun _ => ol) (fun _ => rfl))
      24#5 (fun _ => ob) (fun _ => rfl)) ?_
  intro hX3
  let V0 : Bool → State := fun b => { W b with regs := R2 b, pc := pcO 0x15b8, pstate := (W b).pstate }
  have hX3' : XI (GS5 p nb ab ib tb ob nl ad il tl) V0 := xi_congr (fun b => rfl) hX3
  refine treach_congr (U' := V0) (fun b => rfl) ?_
  -- the write loop
  have hob := gob_bnd hz hW
  have hil : il < 2 ^ 64 := by omega
  let J : Nat → Bool → State → Prop := fun _ b w =>
    GK H E C env p si (Y b) (GA nb ab ib tb ob nl ad il tl ip ++ N) (p.O ++ N) Q2
      (p.b - costP (GA nb ab ib tb ob nl ad il tl ip) - firstOf N * errFirstPhys)
      (p.n - costC (GA nb ab ib tb ob nl ad il tl ip) - firstOf N * errFirstCount)
      (p.t - costB (GA nb ab ib tb ob nl ad il tl ip) - firstOf N * errFirstBytes) (nl + ad + il + tl)
      (W b) w
  have hJ0 : ∀ b, J 0 b (V0 b) := fun b =>
    gk_regs hz (gk_refl (hr b)) hO' _ _ _ fun i hi => by
      simp only [R2]
      rw [rwn _ _ (gkr_ne hi).2.1, rwn _ _ (gkr_ne hi).1]
  refine gwr_loop hio htl hcl gwcO (u := ob) (sp0 := p.sp) (lo := p.stackLo) (n := il) (J := J)
    hqal hlo hsp48 (fun a ha => gs5_scr ha) hob ?_ ?_ ?_ ?_ 0 V0 (by omega) hX3'
    ⟨fun _ => rfl, fun b => (hr b).sp, ?_, ?_, hJ0⟩
  · intro d b w R' pc' ps hJ hR
    exact gk_regs hz hJ hO' R' pc' ps fun i hi =>
      hR i (gkr_rng hi).1 (gkr_rng hi).2 (gkr_ne hi).2.1 (gkr_ne hi).1
  · intro d b w hJ hd
    refine ⟨g_out hz hJ.br, fun a ha => ⟨(g_scr hz hJ.br a (Or.inl ha)).1,
      (g_scr hz hJ.br a (Or.inl ha)).2.1⟩, fun a ha => ?_⟩
    have hod : (ob + BitVec.ofNat 64 d).toNat = ob.toNat + d := toNat_add_ofNat _ _ (by omega)
    have ha' : InRange ob il a := by unfold InRange at ha ⊢; rw [hod] at ha; omega
    obtain ⟨h1, -, h3⟩ := hW.orw b a ha'
    exact ⟨isRw_of_pv (hJ.pv a).1 (hJ.pv a).2 h1, h3⟩
  · intro d b w v hJ hd he
    exact gk_wr hz hJ hO' he
  · intro V hXV hpcV hspV h24V hJV
    exact h V (gk_g6 hz hW hXV (fun b => (hpcV b).trans (by decide)) hJV)
  · intro b
    show (R2 b).read 24#5 = _
    simp only [R2]; rw [rws]; simp
  · intro b
    show (R2 b).read 19#5 = _
    simp only [R2]; rw [rwn _ _ (by decide), rws]; simp [ol]

/-- **`g_write`**: the status byte and the output, `0x100256c` to `0x10025e0`. -/
theorem g_write_pf (hz : GEnv k H E C env p s Y si nl ad il tl ip) {nb ab ib tb ob : BitVec 64}
    {N : Live} {Q2 : List (BitVec 32)} {r : BitVec 64} {W : Bool → State}
    (hW : G6 H E C env p Y si nl ad il tl ip nb ab ib tb ob N Q2 0x100256c#64 W)
    (hr : ∀ b, (W b).regs.read 0#5 = r)
    (h : ∀ V, G6 H E C env p Y si nl ad il tl ip nb ab ib tb ob N Q2 0x10025e0#64 V →
      TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) :=
  g_stat hz hW hr fun _ hV h24 => g_outw hz hV h24 h

end Q850.Gat

end
end

section
section
/-!
# q850 `gather:`: the AEAD call's arguments (`0x1002530` to the callee's entry)

```
2530 adrp x8, 0x1011000
2534 lsl  x9, x26, #4             ; 16 * si
2538 ldur x4, [x29, #-64]         ; ib
253c ldr  x8, [x8, #8]            ; the slot table
2540 ldr  x5, [sp, #80]           ; il
2544 mov  x7, x23                 ; tl
2548 ldr  x23, [sp, #56]          ; ab
254c mov  x1, x25                 ; ob
2550 mov  x3, x27                 ; nl
2554 ldr  x0, [x8, x9]            ; the slot's context
2558 str  x28, [sp, #8]           ; ad (stack argument ad_len)
255c ldp  x28, x6, [sp, #64]      ; nb, tb
2560 str  x23, [sp]               ; ab (stack argument ad)
2564 mov  x2, x28                 ; nb
2568 bl   EVP_AEAD_CTX_open_gather
```
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New Q850.Seal

namespace Q850.Gat

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {Y : Bool → State} {si nl ad il tl : Nat} {ip : Bool}
  {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- A 64-bit store of a value known in both runs (main code). -/
theorem xSg {S : Secrets} (htl : TokLike St) (o : Nat) (rt : Reg) (addr : AddrMode) (ea v : BitVec 64)
    (hdec : decode (word o) = some (.str .X64 rt addr)) (h1 : 0x760 ≤ o) (h2 : o < 0x3000)
    (h3 : o ≠ 0x194c) (h4 : o % 4 = 0) {T : Bool → State} (hX : XI S T) (hpc : ∀ b, (T b).pc = pcO o)
    (hal : ∀ b, checkAddrSPAligned (T b) addr = true)
    (hea : ∀ b, evalAddrMode (T b) addr = (ea, none))
    (hw : ∀ b, StoreOk (T b).mem ea 8) (hv : ∀ b, (T b).readReg64 rt = v)
    (h : XI S (fun b => { T b with mem := (T b).mem.write64 ea v, pc := pcO (o + 4) }) →
      TReach k St (fun b => { T b with mem := (T b).mem.write64 ea v, pc := pcO (o + 4) }) Q) :
    TReach k St T Q := by
  refine xstepStr htl o .X64 rt addr ea (fun _ => v) hdec (by omega) h4 (gnl o h1 h2 h3) hX
    hpc hal hea (fun b => (hw b).1) hv ?_
  rw [pc_add4 _ o rfl]
  exact h (xi_store64 hX ea (fun _ => v) _ hw (Or.inl rfl))

/-- `ldp xd1, xd2, [sp, #c]` of two values known in both runs (main code). -/
theorem xLdpg {S : Secrets} (htl : TokLike St) (o : Nat) (d1 d2 : BitVec 5) (c ea v1 v2 : BitVec 64)
    (hdec : decode (word o) = some (.ldp .W64 false (.gpr d1) (.gpr d2) (.Offset .sp c)))
    (h1 : 0x760 ≤ o) (h2 : o < 0x3000) (h3 : o ≠ 0x194c) (h4 : o % 4 = 0)
    (hd1 : (d1 == 31#5) = false) (hd2 : (d2 == 31#5) = false)
    {T : Bool → State} (hX : XI S T) (hpc : ∀ b, (T b).pc = pcO o)
    (hal : ∀ b, checkAddrSPAligned (T b) (.Offset .sp c) = true)
    (hea : ∀ b, evalAddrMode (T b) (.Offset .sp c) = (ea, none))
    (hr1 : ∀ b, RwN (T b).mem ea 8) (hr2 : ∀ b, RwN (T b).mem (ea + 8#64) 8)
    (hv1 : ∀ b, (T b).mem.read64 ea = v1) (hv2 : ∀ b, (T b).mem.read64 (ea + 8#64) = v2)
    (h : XI S (fun b => { T b with regs := ((T b).regs.write d1 v1).write d2 v2, pc := pcO (o + 4) }) →
      TReach k St (fun b => { T b with regs := ((T b).regs.write d1 v1).write d2 v2, pc := pcO (o + 4) }) Q) :
    TReach k St T Q := by
  refine tstepLdp (pcO o) o d1 d2 (.Offset .sp c) ea (fun _ => v1) (fun _ => v2) hdec rfl (by omega) h4
    hd1 hd2 hX.good hpc
    (fun b => not_stop htl (hX.good b).2.1 (by rw [hpc b]; exact (gnl o h1 h2 h3).1)
      (by rw [hpc b]; exact (gnl o h1 h2 h3).2)) hal hea hr1 hr2 hv1 hv2 ?_
  simp only [ldpS]
  rw [pc_add4 _ o rfl]
  exact h (xi_regs' hX _ _ (pubw (R := fun b => (T b).regs.write d1 v1)
    (pubw (R := fun b => (T b).regs) (fun i hi => hX.low.1 i hi) d1 (fun _ => v1) (fun _ => rfl))
    d2 (fun _ => v2) (fun _ => rfl)))

/-- The return address of the AEAD call. -/
def gRet : BitVec 64 := pcO 0x156c

/-- The registers at the callee's entry. -/
def gRegs (tab q nb ob ib tb ab : BitVec 64) (si nl il tl : Nat) (R : RegFile) : RegFile :=
  (((((((((((((R.write 8#5 0x1011000#64).write 9#5 (BitVec.ofNat 64 (16 * si))).write 4#5 ib).write
    8#5 tab).write 5#5 (BitVec.ofNat 64 il)).write 7#5 (BitVec.ofNat 64 tl)).write 23#5 ab).write
    1#5 ob).write 3#5 (BitVec.ofNat 64 nl)).write 0#5 q).write 28#5 nb).write 6#5 tb).write 2#5 nb).write
    30#5 gRet

/-- The memory at the callee's entry: the stack arguments `ad`, `ad_len`. -/
def gMem (f ab : BitVec 64) (ad : Nat) (m : Memory) : Memory :=
  (m.write64 (f + 8#64) (BitVec.ofNat 64 ad)).write64 f ab

/-- The slot's table entry at a body state holds its context's address. -/
theorem gb_ent (hz : GEnv k H E C env p s Y si nl ad il tl ip) {b : Bool}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : GR H E C env p si (Y b) Lx O' Q' bb nn tt c w) :
    readLe w.mem (p.tab + BitVec.ofNat 64 (16 * si)) 8 = (sq p si).toNat := by
  have hd := tokEntry_drvMem hz.he b
  have h48 := g48 hz
  have hn := bfp_not hz.hH hd (gsq_live hz b)
  obtain ⟨y, hy, -, hyc, hq, hsi⟩ := gsq_facts hz.hY
  obtain ⟨-, -, dH, -, dB, -, -, -, -, -, -, dLe, -, dEnt, -⟩ := hd
  have hl := hz.hH.live env p.L p.R p.b p.n p.t (s b) dH
  have hcap : p.cap ≠ 0 := by omega
  have htb := dB.2.2.2.1 (p.tab, 16 * p.cap) (by simp [DrvArgs.tableBlock, hcap])
  have ht48 := (hl.2 _ htb.1).1
  have hcb := dB.2.2.2.2.1 y hyc
  have hcb48 := (hl.2 _ hcb.1).1
  have hey : p.slots[si]'hsi = some y := by
    rw [List.getElem?_eq_getElem hsi] at hy; exact Option.some.inj hy
  have he := dEnt si hsi
  rw [hey] at he
  rw [hq, ← he.1]
  refine readLe_congr fun j hj => ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hin : InRange (p.tab, 16 * p.cap).1 (p.tab, 16 * p.cap).2 (p.tab + BitVec.ofNat 64 (16 * si + j)) :=
    inRange_off _ _ _ (by omega) (by simp only at ht48 ⊢; omega)
  have hL : InLive p.L (p.tab + BitVec.ofNat 64 (16 * si + j)) := ⟨_, htb.1, hin⟩
  have hnoM : ∀ a, MainFrame p a → ¬ InLive p.L a := fun a hM hL' =>
    ((glf hz).1 a hL').1 ((glf hz).2.2.2.2 a hM).1
  refine ((gfr hz hr).1 _ ?_).2.2
  rintro (h | h | h)
  · exact hnoM _ (gR_frame h48 h) hL
  · refine hn.2.2.1 _ hL (notInO dB hl.1 htb.1 htb.2 hin) (fun hc => ?_) h
    rw [hq] at hc
    have hne : (p.tab, 16 * p.cap) ≠ ctxBlock y := fun e => by
      have := congrArg Prod.snd e
      simp only [ctxBlock, ctxSize] at this
      omega
    exact live_disj hl.1 htb.1 hcb.1 hne _ hin (ctx_inBlock hcb48 hc)
  · exact hnoM _ (gLoc_frame h48 h) hL

/-- The slot table at `G5`. -/
theorem g5_tab (hz : GEnv k H E C env p s Y si nl ad il tl ip) {nb ab ib tb ob : BitVec 64}
    {W : Bool → State} (hW : G5 H E C env p s Y si nl ad il tl ip nb ab ib tb ob W) {y : SlotPub}
    (hy : p.slots[si]? = some (some y)) :
    (∀ b, (W b).mem.read64 slotsAddr = p.tab) ∧ (∀ b, (W b).mem.canRead slotsAddr 8 = true) ∧
    (∀ b, (W b).mem.read64 (p.tab + BitVec.ofNat 64 (16 * si)) = y.q) ∧
    (∀ b, RwN (W b).mem (p.tab + BitVec.ofNat 64 (16 * si)) 8) ∧ si < 2 ^ 59 := by
  obtain ⟨y', hy', -, -, hq, hsi⟩ := gsq_facts hz.hY
  rw [hy] at hy'; cases hy'
  have hd := tokEntry_drvMem hz.he false
  obtain ⟨-, -, dH, -, dB, -, -, -, -, -, -, dLe, -, -, -⟩ := hd
  have hl := hz.hH.live env p.L p.R p.b p.n p.t (s false) dH
  have hcap : p.cap ≠ 0 := by omega
  have htb := dB.2.2.2.1 (p.tab, 16 * p.cap) (by simp [DrvArgs.tableBlock, hcap])
  have ht48 := (hl.2 _ htb.1).1
  simp only at ht48
  have eA : ∀ j, j < 16 → p.tab + BitVec.ofNat 64 (16 * si) + BitVec.ofNat 64 j =
      p.tab + BitVec.ofNat 64 (16 * si + j) := fun j _ => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨fun b => ?_, fun b => ?_, fun b => ?_, fun b i hi => ?_, by omega⟩
  · apply BitVec.eq_of_toNat_eq
    rw [readLe_read64, ← (tokEntry_drvMem hz.he b).2.2.2.2.2.2.2.2.1]
    exact readLe_congr fun i hi => gb_glob hz (hW.ba.r b) _ (kept_in _ _ (by decide) _
      (inRange_off _ _ _ hi (by decide)))
  · exact canRead_rw fun i hi => (hW.ba.xi.envok b).2.1 _ (wimg_slots i (by omega))
  · apply BitVec.eq_of_toNat_eq
    rw [readLe_read64, gb_ent hz (hW.ba.r b), hq]
  · have hl' := hz.hH.live env _ _ _ _ _ _ (hW.ba.r b).inv
    rw [eA i (by omega)]
    exact ((hl'.2 _ (List.mem_append_left _ htb.1)).2 _
      (inRange_off _ _ _ (by omega) (by simp only; omega))).1

end Q850.Gat

end
end

section
section
/-!
# q850 `gather:`: `gather_pre`, from `G5` at `0x1002530` to `EVP_AEAD_CTX_open_gather`'s entry
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New Q850.Seal

namespace Q850.Gat

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {Y : Bool → State} {si nl ad il tl : Nat} {ip : Bool}

/-- A flat pair state: `W` with registers `R`, pc and memory `M`. -/
def gF (W : Bool → State) (R : Bool → RegFile) (pc : BitVec 64) (M : Bool → Memory) : Bool → State :=
  fun b => { W b with regs := R b, pc := pc, mem := M b }

section
variable {St : Bool → State → Prop} {Q : (Bool → State) → Prop} {S : Secrets}

theorem xRgF (htl : TokLike St) (o : Nat) (i : Instr) (d : BitVec 5) (v : BitVec 64)
    (hdec : decode (word o) = some i) (h1 : 0x760 ≤ o) (h2 : o < 0x3000) (h3 : o ≠ 0x194c)
    (h4 : o % 4 = 0) (hi : i ≠ .system false 0#16) (hcov : isDitCovered i = true)
    (hbase : ∀ s s' : State, instEffectsBase s s' i = [])
    {W : Bool → State} {R : Bool → RegFile} {M : Bool → Memory} (hX : XI S (gF W R (pcO o) M))
    (hx : ∀ b, execInstPure i (gF W R (pcO o) M b) =
      { gF W R (pcO o) M b with regs := (R b).write d v, pc := pcO (o + 4) })
    (h : XI S (gF W (fun b => (R b).write d v) (pcO (o + 4)) M) →
      TReach k St (gF W (fun b => (R b).write d v) (pcO (o + 4)) M) Q) :
    TReach k St (gF W R (pcO o) M) Q :=
  xRg htl o i d v hdec h1 h2 h3 h4 hi hcov hbase hX (fun _ => rfl) hx h

theorem xLgF (htl : TokLike St)
    (o : Nat) (w : Width) (sz : MemWidth) (d : BitVec 5) (addr : AddrMode) (ea v : BitVec 64)
    (hdec : decode (word o) = some (.ldr w sz false (.gpr d) addr))
    (h1 : 0x760 ≤ o) (h2 : o < 0x3000) (h3 : o ≠ 0x194c) (h4 : o % 4 = 0) (hd : (d == 31#5) = false)
    {W : Bool → State} {R : Bool → RegFile} {M : Bool → Memory} (hX : XI S (gF W R (pcO o) M))
    (hal : ∀ b, checkAddrSPAligned (gF W R (pcO o) M b) addr = true)
    (hea : ∀ b, evalAddrMode (gF W R (pcO o) M b) addr = (ea, none))
    (hr : ∀ b, (M b).canRead ea sz.bytes = true)
    (hv : ∀ b, ldVal w ((M b).readSized sz false ea) = v)
    (h : XI S (gF W (fun b => (R b).write d v) (pcO (o + 4)) M) →
      TReach k St (gF W (fun b => (R b).write d v) (pcO (o + 4)) M) Q) :
    TReach k St (gF W R (pcO o) M) Q :=
  xLg htl o w sz d addr ea v hdec h1 h2 h3 h4 hd hX (fun _ => rfl) hal hea hr hv h

theorem xSgF (htl : TokLike St) (o : Nat) (rt : Reg) (addr : AddrMode) (ea v : BitVec 64)
    (hdec : decode (word o) = some (.str .X64 rt addr)) (h1 : 0x760 ≤ o) (h2 : o < 0x3000)
    (h3 : o ≠ 0x194c) (h4 : o % 4 = 0)
    {W : Bool → State} {R : Bool → RegFile} {M : Bool → Memory} (hX : XI S (gF W R (pcO o) M))
    (hal : ∀ b, checkAddrSPAligned (gF W R (pcO o) M b) addr = true)
    (hea : ∀ b, evalAddrMode (gF W R (pcO o) M b) addr = (ea, none))
    (hw : ∀ b, StoreOk (M b) ea 8) (hv : ∀ b, (gF W R (pcO o) M b).readReg64 rt = v)
    (h : XI S (gF W R (pcO (o + 4)) (fun b => (M b).write64 ea v)) →
      TReach k St (gF W R (pcO (o + 4)) (fun b => (M b).write64 ea v)) Q) :
    TReach k St (gF W R (pcO o) M) Q :=
  xSg htl o rt addr ea v hdec h1 h2 h3 h4 hX (fun _ => rfl) hal hea hw hv h

theorem xLdpgF (htl : TokLike St) (o : Nat) (d1 d2 : BitVec 5) (c ea v1 v2 : BitVec 64)
    (hdec : decode (word o) = some (.ldp .W64 false (.gpr d1) (.gpr d2) (.Offset .sp c)))
    (h1 : 0x760 ≤ o) (h2 : o < 0x3000) (h3 : o ≠ 0x194c) (h4 : o % 4 = 0)
    (hd1 : (d1 == 31#5) = false) (hd2 : (d2 == 31#5) = false)
    {W : Bool → State} {R : Bool → RegFile} {M : Bool → Memory} (hX : XI S (gF W R (pcO o) M))
    (hal : ∀ b, checkAddrSPAligned (gF W R (pcO o) M b) (.Offset .sp c) = true)
    (hea : ∀ b, evalAddrMode (gF W R (pcO o) M b) (.Offset .sp c) = (ea, none))
    (hr1 : ∀ b, RwN (M b) ea 8) (hr2 : ∀ b, RwN (M b) (ea + 8#64) 8)
    (hv1 : ∀ b, (M b).read64 ea = v1) (hv2 : ∀ b, (M b).read64 (ea + 8#64) = v2)
    (h : XI S (gF W (fun b => ((R b).write d1 v1).write d2 v2) (pcO (o + 4)) M) →
      TReach k St (gF W (fun b => ((R b).write d1 v1).write d2 v2) (pcO (o + 4)) M) Q) :
    TReach k St (gF W R (pcO o) M) Q :=
  xLdpg htl o d1 d2 c ea v1 v2 hdec h1 h2 h3 h4 hd1 hd2 hX (fun _ => rfl) hal hea hr1 hr2 hv1 hv2 h

end

theorem gather_pre (hz : GEnv k H E C env p s Y si nl ad il tl ip) {nb ab ib tb ob : BitVec 64}
    {W : Bool → State} (hW : G5 H E C env p s Y si nl ad il tl ip nb ab ib tb ob W) {y : SlotPub}
    (hy : p.slots[si]? = some (some y))
    (h : ∀ U : Bool → State, XI (GS4 p nb ab ib tb nl ad il tl) U →
      (∀ b, U b = { W b with
        regs := gRegs p.tab y.q nb ob ib tb ab si nl il tl (W b).regs,
        pc := ctxOpenGatherAddr, mem := gMem p.sp ab ad (W b).mem }) →
      TReach k (fun b => TokStop (s b)) U (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  have h48 := g48 hz
  have hda := tokEntry_drvAt hz.he
  obtain ⟨htab, htabr, hent, hentr, hsi⟩ := g5_tab hz hW hy
  have hr := hW.ba.r
  have hsp : ∀ b, (W b).sp = p.sp := fun b => (hr b).sp
  have h29 : ∀ b, (W b).regs.read 29#5 = p.sp + 0xa0#64 := fun b =>
    (gfix_s hz hW.fx b 29#5 (by simp)).trans (hda b).2.2.2.2.2.2.2.2.1
  have hsa : ∀ b, checkAddrSPAligned (W b) (.Offset .sp 0#64) = true := fun b => by
    simp only [checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned]
    exact g_sa hz _ (hsp b)
  have hsal : ∀ (w : State), w.sp = p.sp → ∀ c, checkAddrSPAligned w (.Offset .sp c) = true := fun w hw c => by
    simp only [checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned]
    exact g_sa hz _ hw
  have hrw : ∀ b (o n : Nat), o + n ≤ 0x100 → RwN (W b).mem (p.sp + BitVec.ofNat 64 o) n :=
    fun b o n hn => gm_rw hz (hr b) o n hn
  have hso : ∀ b (o : Nat), o + 8 ≤ 0x58 → StoreOk (W b).mem (p.sp + BitVec.ofNat 64 o) 8 := fun b o ho =>
    storeOk_of_off (hrw b o 8 (by omega)) fun i hi => by
      have e1 : (p.sp + BitVec.ofNat 64 o).toNat = p.sp.toNat + o := toNat_add_ofNat _ _ (by omega)
      have e2 : (p.sp + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = p.sp.toNat + o + i := by
        rw [toNat_add_ofNat _ _ (by rw [e1]; omega), e1]
      refine (g_scr hz (hr b) _ (Or.inr ?_)).2.1
      unfold MainFrame InRange mainFrameSize; rw [e2]; omega
  have eW : ∀ b, W b = gF W (fun b => (W b).regs) (pcO 0x1530) (fun b => (W b).mem) b := fun b => by
    simp only [gF]
    rw [show pcO 0x1530 = 0x1002530#64 from rfl, ← hW.ba.pc b]
  refine treach_congr eW ?_
  have hX0 := xi_congr eW hW.ba.xi
  have hal : ∀ {R : Bool → RegFile} {pc : BitVec 64} {M : Bool → Memory} (b : Bool) (c : BitVec 64),
      checkAddrSPAligned (gF W R pc M b) (.Offset .sp c) = true := fun b c => by
    simp only [checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned]
    exact g_sa hz _ (hsp b)
  have hea : ∀ {R : Bool → RegFile} {pc : BitVec 64} {M : Bool → Memory} (b : Bool) (c : BitVec 64),
      evalAddrMode (gF W R pc M b) (.Offset .sp c) = (p.sp + c, none) := fun b c => by
    simp only [evalAddrMode, CpuState.readReg64]
    show ((W b).sp + _, _) = _
    rw [hsp b]
  -- adrp x8, 0x1011000
  refine xRgF htl 0x1530 (.adr true (.gpr 8#5) 0xf000#64) 8#5 0x1011000#64 rfl
    (by decide) (by decide) (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) hX0
    (fun b => by rw [exec_adrp _ _ _ 0x1011000#64 rfl (by show (pcO 0x1530 &&& 0xfffffffffffff000#64) + 0xf000#64 = 0x1011000#64; decide)]; rfl) ?_
  intro hX1
  -- lsl x9, x26, #4
  refine xRgF htl 0x1534 (.bitfield .W64 .UBFM (.gpr 9#5) (.gpr 26#5) 60 59) 9#5
    (BitVec.ofNat 64 (16 * si)) rfl (by decide) (by decide) (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) hX1
    (fun b => by
      rw [exec_lsl4 _ _ _ rfl rfl]
      simp only [gF]
      rw [pc_add4 _ 0x1534 rfl, rwn _ _ (by decide), hW.x26 b, shl4' si hsi]) ?_
  intro hX2
  -- ldur x4, [x29, #-64]
  refine xLgF htl 0x1538 .W64 .X64 4#5 (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffc0#64)
    (p.sp + 0x60#64) ib rfl (by decide) (by decide) (by decide) (by decide) rfl hX2
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [gF, evalAddrMode, CpuState.readReg64, show ((29#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      rw [rwn _ _ (by decide), rwn _ _ (by decide), h29 b, BitVec.add_assoc]; rfl)
    (fun b => canRead_rw (hrw b 0x60 8 (by omega)))
    (fun b => by simp only [ldVal, Mem.readSized]; exact hW.ibm b) ?_
  intro hX3
  -- ldr x8, [x8, #8]
  refine xLgF htl 0x153c .W64 .X64 8#5 (.Offset (.gpr 8#5) 8#64) slotsAddr p.tab rfl (by decide)
    (by decide) (by decide) (by decide) rfl hX3
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [gF, evalAddrMode, CpuState.readReg64, show ((8#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      rw [rwn _ _ (by decide), rwn _ _ (by decide), rws]; rfl)
    (fun b => htabr b) (fun b => by simp only [ldVal, Mem.readSized]; exact htab b) ?_
  intro hX4
  -- ldr x5, [sp, #80]
  refine xLgF htl 0x1540 .W64 .X64 5#5 (.Offset .sp 0x50#64) (p.sp + 0x50#64) (BitVec.ofNat 64 il) rfl
    (by decide) (by decide) (by decide) (by decide) rfl hX4 (fun b => hal b _) (fun b => hea b _)
    (fun b => canRead_rw (hrw b 0x50 8 (by omega)))
    (fun b => by simp only [ldVal, Mem.readSized]; exact hW.ilm b) ?_
  intro hX5
  -- mov x7, x23
  refine xRgF htl 0x1544 (.logicalShift .W64 .ORR (.gpr 7#5) .xzr (.gpr 23#5) .LSL 0) 7#5
    (BitVec.ofNat 64 tl) rfl (by decide) (by decide) (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) hX5
    (fun b => by
      rw [exec_movx _ _ _ rfl rfl]
      simp only [gF]
      rw [pc_add4 _ 0x1544 rfl, rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide),
        rwn _ _ (by decide), rwn _ _ (by decide), hW.x23 b]) ?_
  intro hX6
  -- ldr x23, [sp, #56]
  refine xLgF htl 0x1548 .W64 .X64 23#5 (.Offset .sp 0x38#64) (p.sp + 0x38#64) ab rfl
    (by decide) (by decide) (by decide) (by decide) rfl hX6 (fun b => hal b _) (fun b => hea b _)
    (fun b => canRead_rw (hrw b 0x38 8 (by omega)))
    (fun b => by simp only [ldVal, Mem.readSized]; exact hW.abm b) ?_
  intro hX7
  -- mov x1, x25
  refine xRgF htl 0x154c (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 25#5) .LSL 0) 1#5
    ob rfl (by decide) (by decide) (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) hX7
    (fun b => by
      rw [exec_movx _ _ _ rfl rfl]
      simp only [gF]
      rw [pc_add4 _ 0x154c rfl, rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide),
        rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), hW.x25 b]) ?_
  intro hX8
  -- mov x3, x27
  refine xRgF htl 0x1550 (.logicalShift .W64 .ORR (.gpr 3#5) .xzr (.gpr 27#5) .LSL 0) 3#5
    (BitVec.ofNat 64 nl) rfl (by decide) (by decide) (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) hX8
    (fun b => by
      rw [exec_movx _ _ _ rfl rfl]
      simp only [gF]
      rw [pc_add4 _ 0x1550 rfl, rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide),
        rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide),
        rwn _ _ (by decide), hW.x27 b]) ?_
  intro hX9
  -- ldr x0, [x8, x9]
  refine xLgF htl 0x1554 .W64 .X64 0#5 (.RegOffset (.gpr 8#5) (.gpr 9#5) .UXTX 0)
    (p.tab + BitVec.ofNat 64 (16 * si)) y.q rfl (by decide) (by decide) (by decide) (by decide) rfl
    hX9
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [gF, evalAddrMode, extendVal, CpuState.readReg64,
        show ((8#5 : BitVec 5) == 31#5) = false from rfl, show ((9#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      simp [rd_write])
    (fun b => canRead_rw (hentr b))
    (fun b => by simp only [ldVal, Mem.readSized]; exact hent b) ?_
  intro hX10
  -- str x28, [sp, #8]
  refine xSgF htl 0x1558 (.gpr 28#5) (.Offset .sp 8#64) (p.sp + 8#64) (BitVec.ofNat 64 ad) rfl
    (by decide) (by decide) (by decide) (by decide) hX10 (fun b => hal b _) (fun b => hea b _)
    (fun b => hso b 8 (by omega))
    (fun b => by
      simp only [gF, CpuState.readReg64, show ((28#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide),
        rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide),
        rwn _ _ (by decide), rwn _ _ (by decide), hW.x28 b]) ?_
  intro hX11
  -- ldp x28, x6, [sp, #64]
  have ap : ∀ (c : Nat), 0x10 ≤ c → c + 8 ≤ 0x100 → ∀ b,
      ((W b).mem.write64 (p.sp + 8#64) (BitVec.ofNat 64 ad)).read64 (p.sp + BitVec.ofNat 64 c) =
        (W b).mem.read64 (p.sp + BitVec.ofNat 64 c) := fun c h1 h2 b =>
    read64_write64_apart _ _ _ _ (apartF p.sp c 8 8 8 (by omega) (by omega) (by omega) (by omega)
      (Or.inr (by omega)))
  refine xLdpgF htl 0x155c 28#5 6#5 0x40#64 (p.sp + 0x40#64) nb tb rfl (by decide) (by decide)
    (by decide) (by decide) rfl rfl hX11 (fun b => hal b _) (fun b => hea b _)
    (fun b => rwN_write64 _ _ (hrw b 0x40 8 (by omega)))
    (fun b => by
      rw [BitVec.add_assoc]
      exact rwN_write64 _ _ (hrw b 0x48 8 (by omega)))
    (fun b => (ap 0x40 (by omega) (by omega) b).trans (hW.nbm b))
    (fun b => by
      rw [BitVec.add_assoc]
      exact (ap 0x48 (by omega) (by omega) b).trans (hW.tbm b)) ?_
  intro hX12
  -- str x23, [sp]
  refine xSgF htl 0x1560 (.gpr 23#5) (.Offset .sp 0#64) p.sp ab rfl
    (by decide) (by decide) (by decide) (by decide) hX12 (fun b => hal b _)
    (fun b => (hea b _).trans (by rw [BitVec.add_zero]))
    (fun b => by
      have := storeOk_w64 (hso b 0 (by omega)) (p.sp + 8#64) (BitVec.ofNat 64 ad)
      simpa using this)
    (fun b => by
      simp only [gF, CpuState.readReg64, show ((23#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide),
        rwn _ _ (by decide), rws]) ?_
  intro hX13
  -- mov x2, x28
  refine xRgF htl 0x1564 (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 28#5) .LSL 0) 2#5
    nb rfl (by decide) (by decide) (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) hX13
    (fun b => by
      rw [exec_movx _ _ _ rfl rfl]
      simp only [gF]
      rw [pc_add4 _ 0x1564 rfl, rwn _ _ (by decide), rws]) ?_
  intro hX14
  -- bl EVP_AEAD_CTX_open_gather
  refine bl_step htl 0x1568 0x37ec#64 ctxOpenGatherAddr rfl (by decide) (by decide)
    (gnl _ (by decide) (by decide) (by decide)) (by decide) hX14.good (fun _ => rfl) ?_
  exact h _ (xi_bl hX14 _ _) fun b => rfl

end Q850.Gat

end
end

section
section
/-!
# q850 `gather:`: the `open_gather` call's secrets `gSec`, parameter `gPP`, and `low_gather`
(port of SealBA3's `aeadSec`/`aeadPP`/`aeadMem_low`/`low_aead`)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New Q850.Seal

namespace Q850.Gat

/-- The call's input secrets: `S` minus `x0`-`x7`, `x30` and the stack arguments `[f, f + 16)`. -/
def gSec (S : Secrets) (f : BitVec 64) : Secrets :=
  { S with
    regs := fun i => S.regs i ∧ ¬ (i.toNat < 8 ∨ i = 30#5)
    mem := fun a => S.mem a ∧ ¬ InRange f 16 a }

/-- The `open_gather` parameter. -/
def gPP (p : DrvArgs) (S : Secrets) (y : SlotPub) (A : Live) (nb ab ib tb ob : BitVec 64)
    (nl ad il tl : Nat) (ok : Bool) : ApiArgs :=
  { sec := gSec S p.sp, L := p.L ++ A, R := p.R, b := p.b - costP A, n := p.n - costC A,
    t := p.t - costB A, O := p.O, Q := p.Q, q := y.q, ae := y.aead, tagLen := y.tagLen,
    zeroed := y.zeroed, key := (0#64, 0), nonce := (nb, nl), ad := (ab, ad), inp := (ib, il),
    out := (ob, il), tag := (tb, tl), extra := (0#64, 0), cell := 0#64, cell2 := 0#64,
    iov := [], adv := [], iovAt := 0#64, advAt := 0#64, k1 := 0, k2 := 0, ok := ok, idx := 0,
    stackLo := p.stackLo }

/-- The gather call's parameter at `G5`. -/
def gAP (p : DrvArgs) (si nl ad il tl : Nat) (ip : Bool) (y : SlotPub) (nb ab ib tb ob : BitVec 64) :
    ApiArgs :=
  gPP p (GS4 p nb ab ib tb nl ad il tl) y (GA nb ab ib tb ob nl ad il tl ip) nb ab ib tb ob nl ad il tl
    (p.v.getD false)

/-- The written stack-argument bytes agree in both runs. -/
theorem gMem_low {f ab : BitVec 64} {ad : Nat} (hf : f.toNat + 0x10 ≤ 2 ^ 64) (m1 m2 : Memory)
    {a : BitVec 64} (ha : InRange f 16 a) :
    (gMem f ab ad m1).read8 a = (gMem f ab ad m2).read8 a := by
  unfold gMem
  obtain ⟨j, hj, rfl⟩ := inRange_j ha (by omega)
  rcases Nat.lt_or_ge j 8 with h8 | h8
  · rw [rd8w64in _ _ _ _ h8, rd8w64in _ _ _ _ h8]
  · have hoff := off_fj f j 0 (by omega) (by omega) (Or.inl (by omega))
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at hoff
    rw [read8_write64_off _ _ _ _ hoff, read8_write64_off _ _ _ _ hoff]
    have e : f + BitVec.ofNat 64 j = f + 8#64 + BitVec.ofNat 64 (j - 8) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
    rw [e, rd8w64in _ _ _ _ (by omega), rd8w64in _ _ _ _ (by omega)]

/-- The call's input secrets are low at the callee's entry. -/
theorem low_gather {S : Secrets} {U : Bool → State} (hX : XI S U) {f ab : BitVec 64} {ad : Nat}
    (hf : f.toNat + 0x10 ≤ 2 ^ 64) {m : Bool → Memory} (hm : ∀ b, (U b).mem = gMem f ab ad (m b))
    (hR : ∀ i : BitVec 5, (i.toNat < 8 ∨ i = 30#5) → (U false).regs.read i = (U true).regs.read i) :
    LowEq (gSec S f) (U false) (U true) := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15⟩ := hX.low
  refine ⟨fun i hi => ?_, l2, l3, l4, l5, l6, fun a ha => ?_, l8, l9, l10, l11, l12, l13, l14, l15⟩
  · rcases Classical.em (i.toNat < 8 ∨ i = 30#5) with h | h
    · exact hR i h
    · exact l1 i fun hs => hi ⟨hs, h⟩
  · rcases Classical.em (InRange f 16 a) with h | h
    · rw [hm, hm]; exact gMem_low hf _ _ h
    · exact l7 a fun hs => ha ⟨hs, h⟩

theorem gRegs_hi (tab q nb ob ib tb ab : BitVec 64) (si nl il tl : Nat) (R : RegFile)
    (i : BitVec 5) (h1 : 19 ≤ i.toNat) (h2 : i.toNat ≤ 29) (h23 : i ≠ 23#5) (h28 : i ≠ 28#5) :
    (gRegs tab q nb ob ib tb ab si nl il tl R).read i = R.read i := by
  unfold gRegs
  simp only [rd_write]
  have n : ∀ k : Nat, k < 19 → i ≠ BitVec.ofNat 5 k := fun k hk e => by
    rw [e] at h1; simp only [BitVec.toNat_ofNat] at h1; omega
  have n30 : i ≠ 30#5 := fun e => by rw [e] at h2; simp at h2
  rw [if_neg n30, if_neg (n 2 (by omega)), if_neg (n 6 (by omega)), if_neg h28, if_neg (n 0 (by omega)),
    if_neg (n 3 (by omega)), if_neg (n 1 (by omega)), if_neg h23, if_neg (n 7 (by omega)),
    if_neg (n 5 (by omega)), if_neg (n 8 (by omega)), if_neg (n 4 (by omega)), if_neg (n 9 (by omega)),
    if_neg (n 8 (by omega))]

theorem gRegs_lo (tab q nb ob ib tb ab : BitVec 64) (si nl il tl : Nat) (R R' : RegFile)
    (i : BitVec 5) (h : i.toNat < 8 ∨ i = 30#5) :
    (gRegs tab q nb ob ib tb ab si nl il tl R).read i = (gRegs tab q nb ob ib tb ab si nl il tl R').read i := by
  rcases h with h | rfl
  · have e : i = BitVec.ofNat 5 i.toNat := by simp
    generalize i.toNat = n at e h
    subst e
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rfl

theorem gRegs_23 (tab q nb ob ib tb ab : BitVec 64) (si nl il tl : Nat) (R : RegFile) :
    (gRegs tab q nb ob ib tb ab si nl il tl R).read 23#5 = ab ∧
      (gRegs tab q nb ob ib tb ab si nl il tl R).read 28#5 = nb := by
  unfold gRegs
  constructor <;> simp +decide only [rd_write, ↓reduceIte]

end Q850.Gat

end
end

section
section
/-!
# q850 `gather:`: facts at the `open_gather` call (port of SealBA3 `cred`, SealBA4/5/8)

`gcred` (the token's credits cover the blocks and the queue's first use), `gather_verdict`,
`gMem_off`/`gMem_pv` (the stack-argument stores touch only `[f, f + 16)`), `g5_facts` (the
buffers at `G5`), `g5_pre` (the block prefixes, off the out buffer).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New Q850.Seal

namespace Q850.Gat

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {Y : Bool → State} {si nl ad il tl : Nat} {ip : Bool}

theorem drvReqs_g (h : parseTok p.tok = some (Tok.gather si nl ad il tl ip)) :
    drvReqs p = [oReq nl, oReq ad, oReq il, oReq tl] ++ (if ip then [] else [oReq il]) := by
  unfold drvReqs tableGrowReqs tokReqs
  have hm : isMake p.tok = false := by unfold isMake; rw [h]
  rw [hm, h]
  simp only [Bool.false_eq_true, false_and, if_false, List.nil_append]
  rfl

theorem GA_reqs (nb ab ib tb ob : BitVec 64) :
    (GA nb ab ib tb ob nl ad il tl ip).map (fun e => e.2) =
      ([oReq nl, oReq ad, oReq il, oReq tl] ++ (if ip then [] else [oReq il])).map (fun r => r.size) := by
  cases ip <;> rfl

/-- The token's credits cover the five blocks and the queue's first use. -/
theorem gcred (hz : GEnv k H E C env p s Y si nl ad il tl ip) (nb ab ib tb ob : BitVec 64) :
    errIfFirst p errFirstPhys + costP (GA nb ab ib tb ob nl ad il tl ip) ≤ p.b ∧
    errIfFirst p errFirstCount + costC (GA nb ab ib tb ob nl ad il tl ip) ≤ p.n ∧
    errIfFirst p errFirstBytes + costB (GA nb ab ib tb ob nl ad il tl ip) ≤ p.t ∧ 400 ≤ p.R ∧
    ∀ e ∈ GA nb ab ib tb ob nl ad il tl ip, e.2 ≤ p.R := by
  obtain ⟨-, h1, h2, h3, h4, h5, -⟩ := hz.he.2.2.2.2.1 false
  have hr := drvReqs_g (p := p) hz.hY.tok
  have ep : costP (GA nb ab ib tb ob nl ad il tl ip) = ((drvReqs p).map fun r => mallocPhysCost r.size).sum := by
    rw [hr]; cases ip <;> simp [costP, GA, blk, oReq]
  have ec : costC (GA nb ab ib tb ob nl ad il tl ip) = reqsCount (drvReqs p) := by
    rw [hr]; cases ip <;> simp [costC, reqsCount, GA, blk, oReq]
  have eb : costB (GA nb ab ib tb ob nl ad il tl ip) = reqsBytes (drvReqs p) := by
    rw [hr]; cases ip <;> simp [costB, reqsBytes, GA, blk, oReq]
  refine ⟨by rw [ep]; exact h1, by rw [ec]; exact h2, by rw [eb]; exact h3, h4, fun e he => ?_⟩
  have : e.2 ∈ (GA nb ab ib tb ob nl ad il tl ip).map (fun e => e.2) := List.mem_map_of_mem he
  rw [GA_reqs, ← hr] at this
  obtain ⟨r, hr', e'⟩ := List.mem_map.1 this
  rw [← e']; exact h5 r hr'

/-- `open_gather`'s verdict on the bytes read is the token's. -/
theorem gather_verdict {s0 : State} {st : St} {c : Ctx} (hpos : st.pos = p.pos)
    (hv : tokVerdict s0.os.fs.stdin st p.tok = p.v)
    (htok : parseTok p.tok = some (Tok.gather si nl ad il tl ip))
    (hc : st.slots[si]? = some (some c)) (hz : c.zeroed = false)
    (hle : p.pos + (nl + ad + il + tl) ≤ s0.os.fs.stdin.length) :
    p.v = some (gatherOk c (seg p s0 0 nl) (seg p s0 nl ad) (seg p s0 (nl + ad) il)
      (seg p s0 (nl + ad + il) tl)) := by
  rw [← hv]
  unfold tokVerdict tokStep seg
  rw [htok]
  simp only [Option.bind, stepTok, slot?, hc, hz, Bool.not_false, Bool.true_or, if_true, takeAll,
    take?, hpos]
  have e1 : p.pos + nl ≤ s0.os.fs.stdin.length := by omega
  have e2 : p.pos + nl + ad ≤ s0.os.fs.stdin.length := by omega
  have e3 : p.pos + nl + ad + il ≤ s0.os.fs.stdin.length := by omega
  have e3' : p.pos + nl + ad + il + tl ≤ s0.os.fs.stdin.length := by omega
  have e4 : p.pos + (nl + ad) ≤ s0.os.fs.stdin.length := by omega
  have e5 : p.pos + (nl + (ad + il)) ≤ s0.os.fs.stdin.length := by omega
  have e6 : p.pos + (nl + (ad + (il + tl))) ≤ s0.os.fs.stdin.length := by omega
  simp [e1, e2, e3, e3', e4, e5, e6, hle, Nat.add_assoc]

theorem off_out16 {f a : BitVec 64} (hf : f.toNat + 0x10 ≤ 2 ^ 64) (ha : ¬ InRange f 16 a) (c : Nat)
    (hc : c + 8 ≤ 16) : Off a (f + BitVec.ofNat 64 c) 8 := by
  unfold InRange at ha; unfold Off
  have := a.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem gMem_off {f ab : BitVec 64} {ad : Nat} (m : Memory) (hf : f.toNat + 0x10 ≤ 2 ^ 64)
    {a : BitVec 64} (ha : ¬ InRange f 16 a) : (gMem f ab ad m).read8 a = m.read8 a := by
  unfold gMem
  have h0 := off_out16 hf ha 0 (by omega)
  have h8 := off_out16 hf ha 8 (by omega)
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at h0
  rw [read8_write64_off _ _ _ _ h0, read8_write64_off _ _ _ _ h8]

theorem gMem_pv {f ab : BitVec 64} {ad : Nat} {m : Memory} (hw : StoreOk m f 16) (x : BitVec 64) :
    (gMem f ab ad m).perm x = m.perm x ∧ (gMem f ab ad m).vmMeta x = m.vmMeta x := by
  unfold gMem
  have w8 := (Seal.storeOk_sub hw 8 8 (by omega)).1
  have w0 := (Seal.storeOk_sub hw 0 8 (by omega)).1
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at w0
  have a2 := write64_pv (BitVec.ofNat 64 ad) w8 x
  have a3 := write64_pv ab (rwN_write64 (f + 8#64) (BitVec.ofNat 64 ad) w0) x
  exact ⟨a3.1.trans a2.1, a3.2.trans a2.2⟩

theorem isRw_gMem {f ab : BitVec 64} {ad : Nat} {m : Memory} (hw : StoreOk m f 16) {x : BitVec 64}
    (h : IsRw m x) : IsRw (gMem f ab ad m) x :=
  isRw_of_pv (gMem_pv hw x).1 (gMem_pv hw x).2 h

/-- The stack-argument stores are allowed at a body state. -/
theorem g_fr (hz : GEnv k H E C env p s Y si nl ad il tl ip) {b : Bool}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : GR H E C env p si (Y b) Lx O' Q' bb nn tt c w) : StoreOk w.mem p.sp 16 := by
  have h48 := g48 hz
  have hs := g_scr hz hr
  have hM : ∀ i, i < 16 → MainFrame p (p.sp + BitVec.ofNat 64 i) := fun i hi => by
    unfold MainFrame InRange mainFrameSize
    rw [toNat_add_ofNat _ _ (by omega)]; omega
  exact storeOk_of_off (fun i hi => (hs _ (Or.inr (hM i hi))).1) (fun i hi => (hs _ (Or.inr (hM i hi))).2.1)

/-- `[sp, sp + 16)` is in `main`'s frame. -/
theorem g16_frame (hz : GEnv k H E C env p s Y si nl ad il tl ip) {a : BitVec 64}
    (h : InRange p.sp 16 a) : MainFrame p a := by
  have h48 := g48 hz
  unfold InRange at h; unfold MainFrame InRange mainFrameSize; omega

/-- The live blocks of `GA` at a body state. -/
theorem gA_live (hz : GEnv k H E C env p s Y si nl ad il tl ip) {nb ab ib tb ob : BitVec 64} {b : Bool}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : GR H E C env p si (Y b) (GA nb ab ib tb ob nl ad il tl ip ++ Lx) O' Q' bb nn tt c w) :
    ∀ e ∈ GA nb ab ib tb ob nl ad il tl ip, e.1.toNat + e.2 ≤ 2 ^ 48 ∧
      ∀ a, InRange e.1 e.2 a → IsRw w.mem a ∧ ¬ env.others a ∧ ¬ InImage a ∧ ¬ InLive p.L a ∧
        ¬ InLive p.O a ∧ InLive (p.L ++ GA nb ab ib tb ob nl ad il tl ip) a := fun e he => by
  have hOL := (glf hz).2.2.2.1
  have hl := hz.hH.live env _ _ _ _ _ _ hr.inv
  have he' : e ∈ p.L ++ (GA nb ab ib tb ob nl ad il tl ip ++ Lx) :=
    List.mem_append_right _ (List.mem_append_left _ he)
  refine ⟨(hl.2 e he').1, fun a ha => ?_⟩
  have h1 := (hl.2 e he').2 a ha
  have h2 := hr.lx e (List.mem_append_left _ he) a ha
  exact ⟨h1.1, h1.2.1, h1.2.2, h2.1, fun h => h2.1 (hOL a h), e, List.mem_append_right _ he, ha⟩

/-- The blocks of `GA` are pairwise disjoint. -/
theorem gA_pw (hz : GEnv k H E C env p s Y si nl ad il tl ip) {nb ab ib tb ob : BitVec 64} {b : Bool}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : GR H E C env p si (Y b) (GA nb ab ib tb ob nl ad il tl ip ++ Lx) O' Q' bb nn tt c w) :
    (GA nb ab ib tb ob nl ad il tl ip).Pairwise
      (fun e f => ∀ a, InRange e.1 e.2 a → InRange f.1 f.2 a → False) := by
  have hl := hz.hH.live env _ _ _ _ _ _ hr.inv
  have := (List.pairwise_append.1 (List.pairwise_append.1 hl.1).2.1).1
  exact this

end Q850.Gat

end
end

section
section
/-!
# q850 `gather:`: the buffers at `G5` (`g5_facts`, `g5_pre`; port of SealBA5 `a4_facts`, SealBA8 `a4_pre`)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New Q850.Seal

namespace Q850.Gat

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {Y : Bool → State} {si nl ad il tl : Nat} {ip : Bool}

theorem g5_r (hz : GEnv k H E C env p s Y si nl ad il tl ip) {nb ab ib tb ob : BitVec 64}
    {W : Bool → State} (hW : G5 H E C env p s Y si nl ad il tl ip nb ab ib tb ob W) (b : Bool) :
    GR H E C env p si (Y b) (GA nb ab ib tb ob nl ad il tl ip ++ []) p.O p.Q
      (p.b - costP (GA nb ab ib tb ob nl ad il tl ip)) (p.n - costC (GA nb ab ib tb ob nl ad il tl ip))
      (p.t - costB (GA nb ab ib tb ob nl ad il tl ip)) (nl + ad + il + tl) (W b) := by
  rw [List.append_nil]; exact hW.ba.r b

/-- The out block is `blk ob il` in both cases. -/
theorem g_ob_mem {nb ab ib tb ob : BitVec 64} (hip : ip = true → ob = ib) :
    blk ob il ∈ GA nb ab ib tb ob nl ad il tl ip := by
  cases ip
  · simp [GA]
  · rw [hip rfl]; simp [GA]

/-- The blocks at `G5`, per run (any `Lx` extending `GA`). -/
theorem gA_facts (hz : GEnv k H E C env p s Y si nl ad il tl ip) {nb ab ib tb ob : BitVec 64} {b : Bool}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : GR H E C env p si (Y b) (GA nb ab ib tb ob nl ad il tl ip ++ Lx) O' Q' bb nn tt c w)
    (hip : ip = true → ob = ib) :
    (∀ a, InRange nb nl a ∨ InRange ab ad a ∨ InRange ib il a ∨ InRange tb tl a ∨ InRange ob il a →
      IsRw w.mem a ∧ ¬ env.others a ∧ ¬ InImage a ∧ ¬ InLive p.L a ∧ ¬ InLive p.O a ∧
      InLive (p.L ++ GA nb ab ib tb ob nl ad il tl ip) a) ∧
    nb.toNat + nl ≤ 2 ^ 48 ∧ ab.toNat + ad ≤ 2 ^ 48 ∧ ib.toNat + il ≤ 2 ^ 48 ∧ tb.toNat + tl ≤ 2 ^ 48 ∧
    ob.toNat + il ≤ 2 ^ 48 ∧
    (∀ a, InRange ob il a → ¬ InRange nb nl a ∧ ¬ InRange ab ad a ∧ ¬ InRange tb tl a) ∧
    (ip = false → ∀ a, InRange ob il a → ¬ InRange ib il a) := by
  have hA := gA_live hz hr
  have hp := gA_pw hz hr
  have m1 : blk nb nl ∈ GA nb ab ib tb ob nl ad il tl ip := by simp [GA]
  have m2 : blk ab ad ∈ GA nb ab ib tb ob nl ad il tl ip := by simp [GA]
  have m3 : blk ib il ∈ GA nb ab ib tb ob nl ad il tl ip := by simp [GA]
  have m4 : blk tb tl ∈ GA nb ab ib tb ob nl ad il tl ip := by simp [GA]
  have m5 := g_ob_mem (nl := nl) (ad := ad) (il := il) (tl := tl) (nb := nb) (ab := ab) (tb := tb) hip
  obtain ⟨-, b1, k1⟩ := blk_in (n := nl) (hA _ m1).1 (Nat.le_refl _)
  obtain ⟨-, b2, k2⟩ := blk_in (n := ad) (hA _ m2).1 (Nat.le_refl _)
  obtain ⟨-, b3, k3⟩ := blk_in (n := il) (hA _ m3).1 (Nat.le_refl _)
  obtain ⟨-, b4, k4⟩ := blk_in (n := tl) (hA _ m4).1 (Nat.le_refl _)
  obtain ⟨-, b5, k5⟩ := blk_in (n := il) (hA _ m5).1 (Nat.le_refl _)
  refine ⟨fun a ha => ?_, b1, b2, b3, b4, b5, fun a h5 => ?_, fun hf a h5 h3 => ?_⟩
  · rcases ha with h | h | h | h | h
    · exact (hA _ m1).2 a (k1 a h)
    · exact (hA _ m2).2 a (k2 a h)
    · exact (hA _ m3).2 a (k3 a h)
    · exact (hA _ m4).2 a (k4 a h)
    · exact (hA _ m5).2 a (k5 a h)
  · cases ip
    · simp only [GA, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
        List.pairwise_cons, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at hp
      exact ⟨fun h1 => hp.1.2.2.2 a (k1 a h1) (k5 a h5), fun h2 => hp.2.1.2.2 a (k2 a h2) (k5 a h5),
        fun h4 => hp.2.2.2.1 a (k4 a h4) (k5 a h5)⟩
    · have e := hip rfl; subst e
      simp only [GA, ↓reduceIte, List.cons_append, List.nil_append, List.append_nil,
        List.pairwise_cons, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at hp
      exact ⟨fun h1 => hp.1.2.1 a (k1 a h1) (k5 a h5), fun h2 => hp.2.1.1 a (k2 a h2) (k5 a h5),
        fun h4 => hp.2.2.1 a (k5 a h5) (k4 a h4)⟩
  · subst hf
    simp only [GA, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
      List.pairwise_cons, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at hp
    exact hp.2.2.1.2 a (k3 a h3) (k5 a h5)

theorem g5_facts (hz : GEnv k H E C env p s Y si nl ad il tl ip) {nb ab ib tb ob : BitVec 64}
    {W : Bool → State} (hW : G5 H E C env p s Y si nl ad il tl ip nb ab ib tb ob W) (b : Bool) :
    (∀ a, InRange nb nl a ∨ InRange ab ad a ∨ InRange ib il a ∨ InRange tb tl a ∨ InRange ob il a →
      IsRw (W b).mem a ∧ ¬ env.others a ∧ ¬ InImage a ∧ ¬ InLive p.L a ∧ ¬ InLive p.O a ∧
      InLive (p.L ++ GA nb ab ib tb ob nl ad il tl ip) a) ∧
    nb.toNat + nl ≤ 2 ^ 48 ∧ ab.toNat + ad ≤ 2 ^ 48 ∧ ib.toNat + il ≤ 2 ^ 48 ∧ tb.toNat + tl ≤ 2 ^ 48 ∧
    ob.toNat + il ≤ 2 ^ 48 ∧
    (∀ a, InRange ob il a → ¬ InRange nb nl a ∧ ¬ InRange ab ad a ∧ ¬ InRange tb tl a) ∧
    (ip = false → ∀ a, InRange ob il a → ¬ InRange ib il a) :=
  gA_facts hz (g5_r hz hW b) hW.oip

/-- The block prefixes: in their blocks (fresh, live), off the out buffer. -/
theorem gA_pre (hz : GEnv k H E C env p s Y si nl ad il tl ip) {nb ab ib tb ob : BitVec 64} {b : Bool}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : GR H E C env p si (Y b) (GA nb ab ib tb ob nl ad il tl ip ++ Lx) O' Q' bb nn tt c w)
    (hip : ip = true → ob = ib) :
    ∀ a, (InRange (nb - 8#64) 8 a ∨ InRange (ab - 8#64) 8 a ∨ InRange (ib - 8#64) 8 a ∨
        InRange (tb - 8#64) 8 a ∨ (ip = false ∧ InRange (ob - 8#64) 8 a)) →
      ¬ InRange ob il a ∧ ¬ env.others a ∧ ¬ InImage a ∧ ¬ InLive p.L a ∧ ¬ InLive p.O a ∧
        InLive (p.L ++ GA nb ab ib tb ob nl ad il tl ip) a := by
  have hA := gA_live hz hr
  have hpA := gA_pw hz hr
  have pre_in : ∀ (u : BitVec 64) (m : Nat), (u - 8#64).toNat + (max m 1 + 8) ≤ 2 ^ 48 →
      ∀ a, InRange (u - 8#64) 8 a → InRange (u - 8#64) (max m 1 + 8) a ∧ ¬ InRange u m a := by
    intro u m h a ha
    obtain ⟨e8, -, -⟩ := blk_in (n := 0) h (Nat.zero_le _)
    unfold InRange at ha ⊢; omega
  have m5 := g_ob_mem (nl := nl) (ad := ad) (il := il) (tl := tl) (nb := nb) (ab := ab) (tb := tb) hip
  obtain ⟨-, -, k5⟩ := blk_in (n := il) (hA _ m5).1 (Nat.le_refl _)
  have gen : ∀ (u : BitVec 64) (m : Nat), blk u m ∈ GA nb ab ib tb ob nl ad il tl ip →
      ∀ a, InRange (u - 8#64) 8 a → ¬ InRange ob il a ∧ ¬ env.others a ∧ ¬ InImage a ∧
        ¬ InLive p.L a ∧ ¬ InLive p.O a ∧ InLive (p.L ++ GA nb ab ib tb ob nl ad il tl ip) a := by
    intro u m hm a h
    have := pre_in u m (hA _ hm).1 a h
    have h1 := (hA _ hm).2 a this.1
    refine ⟨fun ho => ?_, h1.2⟩
    by_cases e : blk u m = blk ob il
    · have e1 : u - 8#64 = ob - 8#64 := congrArg Prod.fst e
      have e2 : max m 1 + 8 = max il 1 + 8 := congrArg Prod.snd e
      have : u = ob := by simpa using e1
      subst this
      exact (pre_in u il (hA _ m5).1 a h).2 ho
    · exact live_disj hpA hm m5 e a this.1 (k5 a ho)
  intro a ha
  rcases ha with h | h | h | h | ⟨-, h⟩
  · exact gen nb nl (by simp [GA]) a h
  · exact gen ab ad (by simp [GA]) a h
  · exact gen ib il (by simp [GA]) a h
  · exact gen tb tl (by simp [GA]) a h
  · exact gen ob il m5 a h

end Q850.Gat

end
end

section
section
/-!
# q850 `gather:`: `ApiPre` and `ObjOk` of the `open_gather` call (`g_apiPre`; port of SealBA6)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New Q850.Seal

namespace Q850.Gat

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {Y : Bool → State} {si nl ad il tl : Nat} {ip : Bool}

/-- The stack facts of `main`'s frame. -/
theorem g_stk (hz : GEnv k H E C env p s Y si nl ad il tl ip) :
    p.sp.toNat % 16 = 0 ∧ p.stackLo.toNat + drvStackNeed ≤ p.sp.toNat ∧ p.sp.toNat + 0x100 ≤ 2 ^ 48 :=
  (tokEntry_drvMem hz.he false).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem g_apiPre (hz : GEnv k H E C env p s Y si nl ad il tl ip) {nb ab ib tb ob : BitVec 64}
    {W : Bool → State} (hW : G5 H E C env p s Y si nl ad il tl ip nb ab ib tb ob W) {y : SlotPub}
    (hy : p.slots[si]? = some (some y)) (b : Bool) (R : RegFile) (pc' : BitVec 64)
    (h0 : R.read 0#5 = y.q) (h1 : R.read 1#5 = ob) (h2 : R.read 2#5 = nb)
    (h3 : R.read 3#5 = BitVec.ofNat 64 nl) (h4 : R.read 4#5 = ib) (h5 : R.read 5#5 = BitVec.ofNat 64 il)
    (h6 : R.read 6#5 = tb) (h7 : R.read 7#5 = BitVec.ofNat 64 tl) :
    ApiPre H E env (gAP p si nl ad il tl ip y nb ab ib tb ob) (gatherShape (gAP p si nl ad il tl ip y nb ab ib tb ob))
      { W b with regs := R, pc := pc', mem := gMem p.sp ab ad (W b).mem } ∧
    ObjOk (gAP p si nl ad il tl ip y nb ab ib tb ob) := by
  have hr := hW.ba.r b
  obtain ⟨hbuf, b1, b2, b3, b4, b5, dO, dI⟩ := g5_facts hz hW b
  obtain ⟨-, hlo, h48⟩ := g_stk hz
  have hscr := g_scr hz hr
  have hfr := g_fr hz hr
  have hf16 : p.sp.toNat + 0x10 ≤ 2 ^ 64 := by omega
  have hrwU : ∀ a, IsRw (W b).mem a → IsRw (gMem p.sp ab ad (W b).mem) a := fun a h => isRw_gMem hfr h
  have hFo : ∀ a, InRange p.sp 16 a → env.others a := fun a h => (hscr a (Or.inr (g16_frame hz h))).2.2
  have hkeep : ∀ a, ¬ env.others a → (gMem p.sp ab ad (W b).mem).read8 a = (W b).mem.read8 a :=
    fun a h => gMem_off _ hf16 fun h' => h (hFo a h')
  -- the slot's context
  obtain ⟨y', hy', -, hyc, hq, -⟩ := gsq_facts hz.hY
  rw [hy] at hy'; cases hy'
  have hd := tokEntry_drvMem hz.he b
  have hobj := slot_obj hz.hH hd hyc
  have hLo : ∀ a, InLive p.L a → ¬ env.others a := fun a h => ((glf hz).1 a h).1
  have hcq : ∀ a, CtxObj y.q a → InLive p.L a := fun a h => (gsq_live hz b a (by rw [hq]; exact h)).1
  have hOL : ∀ e ∈ p.O, e ∈ p.L := fun e he => hd.2.2.2.2.1.2.2.1 e he
  have hcr := gcred hz nb ab ib tb ob
  -- buffers
  have hB : ∀ a, InRange nb nl a ∨ InRange ab ad a ∨ InRange ib il a ∨ InRange tb tl a ∨ InRange ob il a →
      CallerMem env (p.L ++ GA nb ab ib tb ob nl ad il tl ip) p.O a ∧
      ¬ stackBelow p.stackLo p.sp a ∧ ¬ InRange p.sp 16 a ∧ ¬ CtxObj y.q a ∧ ¬ env.others a := fun a ha => by
    obtain ⟨-, ho, -, hL, hO, hLA⟩ := hbuf a ha
    exact ⟨Or.inl ⟨hLA, hO⟩, fun h => ho (hscr a (Or.inl h)).2.2, fun h => ho (hFo a h),
      fun h => hL (hcq a h), ho⟩
  have hsp : (W b).sp = p.sp := hr.sp
  refine ⟨?_, hobj.1, ctxBlock y, List.mem_append_left _ hobj.2.1, hobj.2.2.1,
    fun a h => (hobj.2.2.2.2 a h).1⟩
  simp only [ApiPre, Shape.all, gatherShape, gAP, gPP, StackArgBytes, List.length_cons,
    List.length_nil, List.map_nil, List.append_nil]
  refine ⟨?_, ?_, fun e he => List.mem_append_left _ (hOL e he), ?_, ?_, ?_, hcr.2.2.2.1,
    by simp, ?_, ?_, ?_, ?_, ?_, ?_, List.pairwise_singleton _ _, ?_, by simp, List.Pairwise.nil,
    by simp, ?_, by simp, ?_, ?_, ?_, ?_, ?_⟩
  · -- the allocator
    exact hz.hH.frame env _ _ _ _ _ (W b) _ hr.inv ⟨fun a => gMem_pv hfr a, fun a _ ho _ => hkeep a ho,
      rfl, rfl, rfl, rfl⟩
  · -- the queue
    refine hz.hE.frame env _ _ (W b) _ hr.einv ⟨fun a ha => ⟨(gMem_pv hfr a).1, (gMem_pv hfr a).2,
      hkeep a fun h => ?_⟩, rfl⟩
    rcases ha with ha | ⟨e, he, hx⟩
    · exact env.others_offImage a h (errStatic_image ha)
    · exact hLo a ⟨e, hOL e he, hx⟩ h
  · have := hcr.1; simp only [apiPhys, apiFirst, errIfFirst, List.map_nil, List.sum_nil] at this ⊢
    split <;> simp_all <;> omega
  · have := hcr.2.1; simp only [apiCount, apiFirst, errIfFirst, List.map_nil, List.sum_nil] at this ⊢
    split <;> simp_all <;> omega
  · have := hcr.2.2.1; simp only [apiBytes, apiFirst, errIfFirst, List.map_nil, List.sum_nil] at this ⊢
    split <;> simp_all <;> omega
  · -- the hooks
    intro a ha
    have hk := g_hooks hz hr a ha
    have hni : InImage a := (kept_in _ _ (by decide) a ha).1
    refine ⟨isReadable_of_pv (gMem_pv hfr a).1 (gMem_pv hfr a).2 hk.1, ?_⟩
    rw [hkeep a fun h => env.others_offImage a h hni]; exact hk.2
  · -- the arguments
    refine ⟨fun i hi _ _ => ?_, fun j hj => ?_⟩
    · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact h2
      · exact h3
      · exact h4
      · exact h5
      · exact h6
      · exact h7
    · have : j = 0 ∨ j = 1 := by simp at hj; omega
      show readLe (gMem p.sp ab ad (W b).mem) ((W b).sp + BitVec.ofNat 64 (8 * j)) 8 = _
      rw [hsp]
      rcases this with rfl | rfl
      · rw [← readLe_read64, show p.sp + BitVec.ofNat 64 (8 * 0) = p.sp by simp]
        unfold gMem; rw [read64_write64_same]; rfl
      · rw [← readLe_read64, show p.sp + BitVec.ofNat 64 (8 * 1) = p.sp + 8#64 from rfl]
        unfold gMem
        have hap := apartF p.sp 8 0 8 8 (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))
        simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at hap
        rw [read64_write64_apart _ _ _ _ hap, read64_write64_same]; rfl
  · intro x hx
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact b1
    · exact b3
    · exact b4
    · exact b2
    · exact b5
  · intro x hx a ha
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    refine isReadable_of_rw (hrwU a ?_)
    rcases hx with rfl | rfl | rfl | rfl
    · exact (hbuf a (Or.inl ha)).1
    · exact (hbuf a (Or.inr (Or.inr (Or.inl ha)))).1
    · exact (hbuf a (Or.inr (Or.inr (Or.inr (Or.inl ha))))).1
    · exact (hbuf a (Or.inr (Or.inl ha))).1
  · intro x hx a ha
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    subst hx
    exact hrwU a (hbuf a (Or.inr (Or.inr (Or.inr (Or.inr ha))))).1
  · intro x hx a ha
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.mem_nil_iff, or_false] at hx
    show CallerMem _ _ _ a ∧ ¬ stackBelow _ (W b).sp a ∧ ¬ InRange (W b).sp (8 * (10 - 8)) a ∧ _
    rw [hsp]
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have := hB a (Or.inl ha); exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1⟩
    · have := hB a (Or.inr (Or.inr (Or.inl ha))); exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1⟩
    · have := hB a (Or.inr (Or.inr (Or.inr (Or.inl ha)))); exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1⟩
    · have := hB a (Or.inr (Or.inl ha)); exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1⟩
    · have := hB a (Or.inr (Or.inr (Or.inr (Or.inr ha)))); exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1⟩
  · intro j hj k hk
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by simp at hk; omega
    rcases this with rfl | rfl | rfl | rfl
    · exact Or.inl fun a h1 h2 => (dO a h1).1 h2
    · cases ip
      · exact Or.inl fun a h1 h2 => dI rfl a h1 h2
      · exact Or.inr ⟨by simp, hW.oip rfl⟩
    · exact Or.inl fun a h1 h2 => (dO a h1).2.2 h2
    · exact Or.inl fun a h1 h2 => (dO a h1).2.1 h2
  · intro a ha
    rcases ha.1 with ((((⟨x, hx, hqx⟩ | hs) | h) | h) | h) | h
    · have := ctxObj_live hz.hH hd hx hqx
      exact Or.inl ⟨by obtain ⟨e, he, hxe⟩ := this.1; exact ⟨e, List.mem_append_left _ he, hxe⟩, this.2⟩
    · exact Or.inr (hscr a (Or.inl hs)).2.2
    · exact (hB a (Or.inl h)).1
    · exact (hB a (Or.inr (Or.inl h))).1
    · exact (hB a (Or.inr (Or.inr (Or.inl h)))).1
    · exact (hB a (Or.inr (Or.inr (Or.inr (Or.inl h))))).1
  · intro a ha
    rw [hsp] at ha
    exact ⟨fun hs => hs.2 ha, isReadable_of_rw (hrwU a (hscr a (Or.inr (g16_frame hz ha))).1)⟩
  · intro i hi _ h; exact h.2 (Or.inl (by omega))
  · intro h; exact h.2 (Or.inr rfl)
  · show p.stackLo.toNat + ctxStackNeed ≤ (W b).sp.toNat ∧ (W b).sp.toNat ≤ 2 ^ 48 ∧
      ∀ a, stackBelow p.stackLo (W b).sp a → IsRw (gMem p.sp ab ad (W b).mem) a ∧ ¬ InImage a
    rw [hsp]
    exact ⟨by simp only [ctxStackNeed, drvStackNeed] at hlo ⊢; omega, by omega,
      fun a ha => ⟨hrwU a (hscr a (Or.inl ha)).1, (hscr a (Or.inl ha)).2.1⟩⟩
  · intro a ha
    rw [show ({ W b with regs := R, pc := pc', mem := gMem p.sp ab ad (W b).mem } : State).sp = p.sp
      from hsp] at ha
    exact (hscr a (Or.inl ha)).2.2

end Q850.Gat

end
end

section
section
/-!
# q850 `gather:`: the verdict tie `g_ctx` and the call's return (`GAPost`, `ga_keep`, `ga_xi`)
(port of SealBA7 `aead_ctx`, SealBA9)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New Q850.Seal

namespace Q850.Gat

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {Y : Bool → State} {si nl ad il tl : Nat} {ip : Bool}

theorem g_ctx (hz : GEnv k H E C env p s Y si nl ad il tl ip) {nb ab ib tb ob : BitVec 64}
    {W : Bool → State} (hW : G5 H E C env p s Y si nl ad il tl ip nb ab ib tb ob W) {y : SlotPub}
    (hy : p.slots[si]? = some (some y)) (b : Bool) (R : RegFile) (pc' : BitVec 64) :
    ∃ c, CtxHolds C env (gAP p si nl ad il tl ip y nb ab ib tb ob) c
        { W b with regs := R, pc := pc', mem := gMem p.sp ab ad (W b).mem } ∧
      gatherOk c (bufBytes (gMem p.sp ab ad (W b).mem) (nb, nl))
          (bufBytes (gMem p.sp ab ad (W b).mem) (ab, ad))
          (bufBytes (gMem p.sp ab ad (W b).mem) (ib, il))
          (bufBytes (gMem p.sp ab ad (W b).mem) (tb, tl)) = p.v.getD false := by
  have hr := hW.ba.r b
  obtain ⟨hbuf, b1, b2, b3, b4, -, -, -⟩ := g5_facts hz hW b
  obtain ⟨-, -, h48⟩ := g_stk hz
  have hscr := g_scr hz hr
  have hfr := g_fr hz hr
  have hf16 : p.sp.toNat + 0x10 ≤ 2 ^ 64 := by omega
  have hk : ∀ a, ¬ env.others a → (gMem p.sp ab ad (W b).mem).read8 a = (W b).mem.read8 a :=
    fun a ho => gMem_off _ hf16 fun h => ho (hscr a (Or.inr (g16_frame hz h))).2.2
  obtain ⟨y', hy', hzy, hyc, hq, -⟩ := gsq_facts hz.hY
  rw [hy] at hy'; cases hy'
  have hd := tokEntry_drvMem hz.he b
  obtain ⟨st, hst, hv⟩ := (hz.he.2.2.2.2.1 b).2.2.2.2.2.2
  obtain ⟨c, hcs, hc, ha, ht, hzc⟩ := Q804.Slotop.drvRep_slot' hst hy
  have hcY : C env y.q c (Y b) := gc_at hz b hyc hc
  have hcW : C env y.q c (W b) := hr.ck y hyc c hcY
  refine ⟨c, ⟨hz.hC.frame env y.q c (W b) _ hcW fun a hca => ?_, ha, ht, hzc⟩, ?_⟩
  · have ho := ((glf hz).1 a (gsq_live hz b a (by rw [hq]; exact hca)).1).1
    exact ⟨(gMem_pv hfr a).1, (gMem_pv hfr a).2, hk a ho⟩
  · have hos : (Y b).os = (s b).os := hz.hY.w.os b
    have hle : p.pos + (nl + ad + il + tl) ≤ (s b).os.fs.stdin.length := by
      have := hr.cle; rw [hos] at this; exact this
    have hv' := gather_verdict hst.1 hv hz.hY.tok hcs (by rw [hzc]; exact hzy) hle
    rw [hv']
    simp only [Option.getD_some]
    have hbytes : ∀ (u : BitVec 64) (n off : Nat), p.pos + off + n ≤ (s b).os.fs.stdin.length →
        (∀ a, InRange u n a → ¬ env.others a) → u.toNat + n ≤ 2 ^ 48 →
        readBytes (W b).mem u (seg p (s b) off n).length = seg p (s b) off n →
        bufBytes (gMem p.sp ab ad (W b).mem) (u, n) = seg p (s b) off n := by
      intro u n off h1 h2 h3 h4
      unfold bufBytes
      rw [Seal.seg_len h1] at h4
      rw [← h4]
      exact readBytes_congr fun j hj => hk _ (h2 _ (inRange_off _ _ _ hj (by omega)))
    rw [hbytes nb nl 0 (by omega) (fun a h => (hbuf a (Or.inl h)).2.1) b1 (hW.kn b).bytes,
      hbytes ab ad nl (by omega) (fun a h => (hbuf a (Or.inr (Or.inl h))).2.1) b2 (hW.ka b).bytes,
      hbytes ib il (nl + ad) (by omega) (fun a h => (hbuf a (Or.inr (Or.inr (Or.inl h)))).2.1) b3
        (hW.ki b).bytes,
      hbytes tb tl (nl + ad + il) (by omega) (fun a h => (hbuf a (Or.inr (Or.inr (Or.inr (Or.inl h))))).2.1)
        b4 (hW.kt b).bytes]

/-- The `open_gather` call, from the callee's entry `T0` to its return `U`. -/
structure GAPost (H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (E : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (C : HeapEnv → BitVec 64 → Ctx → State → Prop) (env : HeapEnv) (p : DrvArgs)
    (si nl ad il tl : Nat) (ip : Bool) (y : SlotPub) (nb ab ib tb ob : BitVec 64)
    (W T0 U : Bool → State) (w : Live × List (BitVec 32)) : Prop where
  mem : ∀ b, (T0 b).mem = gMem p.sp ab ad (W b).mem
  sp : ∀ b, (T0 b).sp = (W b).sp
  os : ∀ b, (T0 b).os = (W b).os
  tp : ∀ b, (T0 b).tpidrEl0 = (W b).tpidrEl0
  rg : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 23#5 → i ≠ 28#5 →
    (T0 b).regs.read i = (W b).regs.read i
  r23 : ∀ b, (T0 b).regs.read 23#5 = ab
  r28 : ∀ b, (T0 b).regs.read 28#5 = nb
  r30 : ∀ b, (T0 b).regs.read 30#5 = gRet
  iL : ∀ b, ImageLoaded (U b)
  low : LowEq (apiSecOut (gAP p si nl ad il tl ip y nb ab ib tb ob)
    (gatherShape (gAP p si nl ad il tl ip y nb ab ib tb ob)) (fun _ => False) (T0 false)) (U false) (U true)
  ek : ∀ b, EnvKept (T0 b) (U b) ∧ (U b).dit = (T0 b).dit
  ap : ∀ b, ApiPost H E env (gAP p si nl ad il tl ip y nb ab ib tb ob)
    (gatherShape (gAP p si nl ad il tl ip y nb ab ib tb ob)) [] w (T0 b) (U b)
  ck : ∀ b, CtxKept C env (gAP p si nl ad il tl ip y nb ab ib tb ob) (T0 b) (U b)

/-- A byte off the call's footprint and the stack-argument stores is kept from `W` to `U`. -/
theorem ga_keep (hz : GEnv k H E C env p s Y si nl ad il tl ip) {nb ab ib tb ob : BitVec 64}
    {W : Bool → State} (hW : G5 H E C env p s Y si nl ad il tl ip nb ab ib tb ob W) {y : SlotPub}
    {T0 U : Bool → State} {w : Live × List (BitVec 32)}
    (hA : GAPost H E C env p si nl ad il tl ip y nb ab ib tb ob W T0 U w) (b : Bool) (a : BitVec 64)
    (h1 : InLive (p.L ++ GA nb ab ib tb ob nl ad il tl ip) a ∨ env.others a ∨ InImage a)
    (h2 : ¬ HeapStatic a) (h3 : ¬ stackBelow p.stackLo p.sp a) (h4 : ¬ InErrno a)
    (h5 : ¬ ErrStatic a) (h6 : ¬ InLive p.O a) (h7 : ¬ CtxObj y.q a) (h8 : ¬ InRange ob il a)
    (h9 : ¬ InRange p.sp 16 a) :
    (U b).mem.perm a = (W b).mem.perm a ∧ (U b).mem.vmMeta a = (W b).mem.vmMeta a ∧
      (U b).mem.read8 a = (W b).mem.read8 a := by
  obtain ⟨-, -, h48⟩ := g_stk hz
  have hfr := g_fr hz (hW.ba.r b)
  have hmf := (hA.ap b).1.2.1
  have hsp : (T0 b).sp = p.sp := (hA.sp b).trans (hW.ba.r b).sp
  have hu := hmf a (by
    rintro (⟨n1, n2, n3⟩ | h | h | h | h | h | h | ⟨x, hx, hxa⟩)
    · rcases h1 with h | h | h
      · exact n1 h
      · exact n2 h
      · exact n3 h
    · exact h2 h
    · rw [hsp] at h; exact h3 h
    · exact h4 h
    · exact h5 h
    · exact h6 h
    · exact h7 h
    · simp only [gAP, gPP, gatherShape, List.map_nil, List.append_nil, List.mem_cons, List.mem_nil_iff,
        or_false] at hx
      subst hx; exact h8 hxa)
  rw [hA.mem b] at hu
  exact ⟨hu.1.trans (gMem_pv hfr a).1, hu.2.1.trans (gMem_pv hfr a).2,
    hu.2.2.trans (gMem_off _ (by omega) h9)⟩

/-- The secrets after the call are within `GS5`. -/
theorem ga_sub {y : SlotPub} (hyc : y ∈ p.ctxs) {nb ab ib tb ob : BitVec 64} {T0 : State}
    (hsp : T0.sp = p.sp) :
    (apiSecOut (gAP p si nl ad il tl ip y nb ab ib tb ob) (gatherShape (gAP p si nl ad il tl ip y nb ab ib tb ob))
      (fun _ => False) T0).Sub (GS5 p nb ab ib tb ob nl ad il tl) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i _ => trivial, fun _ => trivial, fun a ha => ?_⟩
  · simp only [apiSecOut, Secrets.afterCall, gAP, gPP, gSec, GS5, GS4, addMem, drvSec] at hi ⊢
    rcases hi with h | h
    · exact h.1
    · exact ⟨h.1, by simp⟩
  · simp only [apiSecOut, Secrets.afterCall, gAP, gPP, gSec, GS5, GS4, addMem, drvSec] at hi ⊢
    rcases hi with h | h
    · exact h
    · exact h
  · simp only [apiSecOut, Secrets.afterCall, gAP, gPP, gSec, gatherShape, GS5, GS4,
      addMem, List.mem_cons, List.mem_nil_iff, or_false, exists_eq_left] at ha ⊢
    rcases ha with h | h | h | h
    · exact Or.inl h.1
    · exact Or.inr h
    · rw [hsp] at h
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨y, hyc, h⟩)))))

/-- `XI GS5` at the call's return. -/
theorem ga_xi (hz : GEnv k H E C env p s Y si nl ad il tl ip) {nb ab ib tb ob : BitVec 64}
    {W : Bool → State} (hW : G5 H E C env p s Y si nl ad il tl ip nb ab ib tb ob W) {y : SlotPub}
    (hy : p.slots[si]? = some (some y))
    {T0 U : Bool → State} {w : Live × List (BitVec 32)}
    (hA : GAPost H E C env p si nl ad il tl ip y nb ab ib tb ob W T0 U w)
    (hX0 : XI (GS4 p nb ab ib tb nl ad il tl) T0) : XI (GS5 p nb ab ib tb ob nl ad il tl) U := by
  obtain ⟨y', hy', -, hyc, -, -⟩ := gsq_facts hz.hY
  rw [hy] at hy'; cases hy'
  exact xi_after (xi_mono hX0 ⟨fun i h => h, fun i h => h, fun i h => h, fun h => h,
      fun x h => Or.inl h⟩) hA.iL hA.low
    (ga_sub hyc ((hA.sp false).trans (hW.ba.r false).sp)) hA.ek
    (fun b => (hA.ap b).1.1.1)

end Q850.Gat

end
end

section
section
/-!
# q850 `gather:`: what the call keeps (`ga_kL`, `ga_kO`, `ga_kI`) and `GR` at its return (`ga_gr`)
(port of SealBA10/11)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New Q850.Seal

namespace Q850.Gat

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {Y : Bool → State} {si nl ad il tl : Nat} {ip : Bool}

theorem g5_live (hz : GEnv k H E C env p s Y si nl ad il tl ip) {nb ab ib tb ob : BitVec 64}
    {W : Bool → State} (hW : G5 H E C env p s Y si nl ad il tl ip nb ab ib tb ob W) (b : Bool)
    {a : BitVec 64} (h : InLive (p.L ++ GA nb ab ib tb ob nl ad il tl ip) a) :
    IsRw (W b).mem a ∧ ¬ env.others a ∧ ¬ InImage a := by
  have hl := hz.hH.live env _ _ _ _ _ _ (hW.ba.r b).inv
  obtain ⟨e, he, hx⟩ := h
  exact (hl.2 e he).2 a hx

theorem ga_kL (hz : GEnv k H E C env p s Y si nl ad il tl ip) {nb ab ib tb ob : BitVec 64}
    {W : Bool → State} (hW : G5 H E C env p s Y si nl ad il tl ip nb ab ib tb ob W) {y : SlotPub}
    {T0 U : Bool → State} {w : Live × List (BitVec 32)}
    (hA : GAPost H E C env p si nl ad il tl ip y nb ab ib tb ob W T0 U w) (b : Bool) (a : BitVec 64)
    (h1 : InLive (p.L ++ GA nb ab ib tb ob nl ad il tl ip) a) (h6 : ¬ InLive p.O a)
    (h7 : ¬ CtxObj y.q a) (h8 : ¬ InRange ob il a) :
    (U b).mem.perm a = (W b).mem.perm a ∧ (U b).mem.vmMeta a = (W b).mem.vmMeta a ∧
      (U b).mem.read8 a = (W b).mem.read8 a := by
  have hl := g5_live hz hW b h1
  have hs := g_scr hz (hW.ba.r b)
  exact ga_keep hz hW hA b a (Or.inl h1) (fun h => hl.2.2 (heapStatic_image h))
    (fun h => hl.2.1 (hs a (Or.inl h)).2.2) (fun h => hl.2.2 (errno_image h))
    (fun h => hl.2.2 (errStatic_image h)) h6 h7 h8
    (fun h => hl.2.1 (hs a (Or.inr (g16_frame hz h))).2.2)

theorem ga_kO (hz : GEnv k H E C env p s Y si nl ad il tl ip) {nb ab ib tb ob : BitVec 64}
    {W : Bool → State} (hW : G5 H E C env p s Y si nl ad il tl ip nb ab ib tb ob W) {y : SlotPub}
    (hy : p.slots[si]? = some (some y))
    {T0 U : Bool → State} {w : Live × List (BitVec 32)}
    (hA : GAPost H E C env p si nl ad il tl ip y nb ab ib tb ob W T0 U w) (b : Bool) (a : BitVec 64)
    (h1 : env.others a) (h3 : ¬ stackBelow p.stackLo p.sp a) (h9 : ¬ InRange p.sp 16 a) :
    (U b).mem.perm a = (W b).mem.perm a ∧ (U b).mem.vmMeta a = (W b).mem.vmMeta a ∧
      (U b).mem.read8 a = (W b).mem.read8 a := by
  have hni := env.others_offImage a h1
  obtain ⟨y', hy', -, -, hq, -⟩ := gsq_facts hz.hY
  rw [hy] at hy'; cases hy'
  have hbuf := (g5_facts hz hW b).1
  exact ga_keep hz hW hA b a (Or.inr (Or.inl h1)) (fun h => hni (heapStatic_image h)) h3
    (fun h => hni (errno_image h)) (fun h => hni (errStatic_image h))
    (fun h => ((glf hz).1 a ((glf hz).2.2.2.1 a h)).1 h1)
    (fun h => ((glf hz).1 a (gsq_live hz b a (by rw [hq]; exact h)).1).1 h1)
    (fun h => (hbuf a (Or.inr (Or.inr (Or.inr (Or.inr h))))).2.1 h1) h9

theorem ga_kI (hz : GEnv k H E C env p s Y si nl ad il tl ip) {nb ab ib tb ob : BitVec 64}
    {W : Bool → State} (hW : G5 H E C env p s Y si nl ad il tl ip nb ab ib tb ob W) {y : SlotPub}
    (hy : p.slots[si]? = some (some y))
    {T0 U : Bool → State} {w : Live × List (BitVec 32)}
    (hA : GAPost H E C env p si nl ad il tl ip y nb ab ib tb ob W T0 U w) (b : Bool) (a : BitVec 64)
    (h1 : InImage a) (h2 : ¬ HeapStatic a) (h4 : ¬ InErrno a) (h5 : ¬ ErrStatic a) :
    (U b).mem.perm a = (W b).mem.perm a ∧ (U b).mem.vmMeta a = (W b).mem.vmMeta a ∧
      (U b).mem.read8 a = (W b).mem.read8 a := by
  have hs := g_scr hz (hW.ba.r b)
  obtain ⟨y', hy', -, -, hq, -⟩ := gsq_facts hz.hY
  rw [hy] at hy'; cases hy'
  have hbuf := (g5_facts hz hW b).1
  exact ga_keep hz hW hA b a (Or.inr (Or.inr h1)) h2 (fun h => (hs a (Or.inl h)).2.1 h1) h4 h5
    (fun h => ((glf hz).1 a ((glf hz).2.2.2.1 a h)).2 h1)
    (fun h => ((glf hz).1 a (gsq_live hz b a (by rw [hq]; exact h)).1).2 h1)
    (fun h => (hbuf a (Or.inr (Or.inr (Or.inr (Or.inr h))))).2.2.1 h1)
    (fun h => (hs a (Or.inr (g16_frame hz h))).2.1 h1)

/-- `[sp, sp + 16)` lies in `GLoc`. -/
theorem g16_loc (hz : GEnv k H E C env p s Y si nl ad il tl ip) {a : BitVec 64}
    (h : InRange p.sp 16 a) : GLoc p a := by
  unfold InRange at h; exact Or.inl (by unfold InRange; omega)

theorem ga_gr (hz : GEnv k H E C env p s Y si nl ad il tl ip) {nb ab ib tb ob : BitVec 64}
    {W : Bool → State} (hW : G5 H E C env p s Y si nl ad il tl ip nb ab ib tb ob W) {y : SlotPub}
    (hy : p.slots[si]? = some (some y))
    {T0 U : Bool → State} {w : Live × List (BitVec 32)}
    (hA : GAPost H E C env p si nl ad il tl ip y nb ab ib tb ob W T0 U w) (b : Bool) :
    GR H E C env p si (Y b) (GA nb ab ib tb ob nl ad il tl ip ++ w.1) (p.O ++ w.1) w.2
      (p.b - costP (GA nb ab ib tb ob nl ad il tl ip) - firstOf w.1 * errFirstPhys)
      (p.n - costC (GA nb ab ib tb ob nl ad il tl ip) - firstOf w.1 * errFirstCount)
      (p.t - costB (GA nb ab ib tb ob nl ad il tl ip) - firstOf w.1 * errFirstBytes) (nl + ad + il + tl)
      (U b) := by
  have hr := hW.ba.r b
  obtain ⟨-, -, h48⟩ := g_stk hz
  have hs := g_scr hz hr
  have hd := tokEntry_drvMem hz.he b
  obtain ⟨y', hy', -, hyc, hq, -⟩ := gsq_facts hz.hY
  rw [hy] at hy'; cases hy'
  have hbuf := (g5_facts hz hW b).1
  have hfr := g_fr hz hr
  have hpL : ∀ a, InLive p.L a → InLive (p.L ++ GA nb ab ib tb ob nl ad il tl ip) a :=
    fun a ⟨e, he, hx⟩ => ⟨e, List.mem_append_left _ he, hx⟩
  have hHP := (hA.ap b).1
  have hab := hHP.1
  have hfs : (U b).os.fs = (W b).os.fs := hHP.2.2.2.2.1.trans (congrArg _ (hA.os b))
  have hFo : ∀ a, InRange p.sp 16 a → env.others a := fun a h => (hs a (Or.inr (g16_frame hz h))).2.2
  -- the memory frame since `Y`
  have hmf : ∀ a, ¬ GFp env p (sq p si) a → (U b).mem.perm a = (W b).mem.perm a ∧
      (U b).mem.vmMeta a = (W b).mem.vmMeta a ∧ (U b).mem.read8 a = (W b).mem.read8 a := by
    intro a ha
    by_cases hL : InLive p.L a
    · exact ga_kL hz hW hA b a (hpL a hL)
        (fun h => ha (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
        (fun h => ha (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [hq]; exact h)))))))))
        (fun h => (hbuf a (Or.inr (Or.inr (Or.inr (Or.inr h))))).2.2.2.1 hL)
    by_cases ho : env.others a
    · exact ga_kO hz hW hy hA b a ho (fun h => ha (Or.inl (Or.inr (Or.inr (Or.inl h)))))
        (fun h => ha (Or.inr (g16_loc hz h)))
    by_cases hi : InImage a
    · exact ga_kI hz hW hy hA b a hi (fun h => ha (Or.inl (Or.inr (Or.inl h))))
        (fun h => ha (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))))
        (fun h => ha (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
    · exact (ha (Or.inl (Or.inl ⟨hL, ho, hi⟩))).elim
  have ekWT : EnvKept (W b) (T0 b) := by
    refine ⟨hA.tp b, fun a _ => by rw [hA.mem b]; exact gMem_pv hfr a, fun a ha => ?_⟩
    have hi := frozen_image ha
    rw [hA.mem b]
    exact gMem_off _ (by omega) (fun h => env.others_offImage a (hFo a h) hi)
  have hinv := (hA.ap b).2.2.2.1
  have einv := (hA.ap b).2.2.2.2
  have eL : (gAP p si nl ad il tl ip y nb ab ib tb ob).L ++ w.1 ++ [] =
      p.L ++ (GA nb ab ib tb ob nl ad il tl ip ++ w.1) := by
    simp [gAP, gPP]
  have ef : apiNFirst w.1 = firstOf w.1 := rfl
  simp only [eL, apiKeptPhys, apiKeptCount, apiKeptBytes, List.map_nil, List.sum_nil, Nat.add_zero,
    ef] at hinv
  refine ⟨hab.2.2.1.trans ((hA.sp b).trans hr.sp),
    hz.hH.frame env _ _ _ _ _ (U b) _ hinv ⟨fun x => ⟨rfl, rfl⟩, fun x _ _ _ => rfl, rfl, rfl, rfl, rfl⟩,
    hz.hE.frame env _ _ (U b) _ einv ⟨fun x _ => ⟨rfl, rfl, rfl⟩, rfl⟩, ?_, ?_, ?_, ?_, ?_,
    (congrArg (fun f => f.stdin) hfs).trans hr.stdin,
    (congrArg (fun f => f.entries) hfs).trans hr.entries,
    fun fd hfd => (congrArg (fun f => f.fds fd) hfs).trans (hr.fds fd hfd), ?_, hr.cle, ?_⟩
  · -- lx
    intro e he a ha
    rcases List.mem_append.1 he with he | he
    · exact hr.lx e he a ha
    · have := ((hA.ap b).2.2.1 e (List.mem_append_left _ he)).2.2.2.2 a ha
      exact ⟨fun h => this.2.1 (hpL a h), this.2.2.1, this.2.2.2⟩
  · -- mf
    intro a ha
    have h1 := hmf a ha
    have h2 := hr.mf a ha
    exact ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩
  · -- pk
    intro a ha
    have h2 := hr.pk a ha
    have h1 : (U b).mem.perm a = (T0 b).mem.perm a ∧ (U b).mem.vmMeta a = (T0 b).mem.vmMeta a := by
      rcases ha with h | h | h
      · exact hHP.2.2.1 a (Or.inl h)
      · exact (hA.ek b).1.2.1 a h
      · exact hHP.2.2.1 a (Or.inr ⟨hpL a h, id⟩)
    have h3 := gMem_pv (ab := ab) (ad := ad) hfr a
    rw [← hA.mem b] at h3
    exact ⟨h1.1.trans (h3.1.trans h2.1), h1.2.trans (h3.2.trans h2.2)⟩
  · -- ek
    exact envKept_trans (envKept_trans hr.ek ekWT) (hA.ek b).1
  · -- ck
    intro x hx c hc
    have hcW := hr.ck x hx c hc
    have hl := hz.hH.live env p.L p.R p.b p.n p.t (s b) hd.2.2.1
    have hxo := slot_obj hz.hH hd hx
    by_cases hxy : x.q = y.q
    · have hcT : C env x.q c (T0 b) := hz.hC.frame env x.q c (W b) (T0 b) hcW fun a ha => by
        have ho := hxo.2.2.2.2 a ha
        rw [hA.mem b]
        exact ⟨(gMem_pv hfr a).1, (gMem_pv hfr a).2, gMem_off _ (by omega)
          (fun h => ho.2 (hFo a h))⟩
      rw [hxy] at hcT ⊢
      exact hz.hC.frame env y.q c (U b) _ ((hA.ck b) c hcT) fun a _ => ⟨rfl, rfl, rfl⟩
    · have hyo := slot_obj hz.hH hd hyc
      refine hz.hC.frame env x.q c (W b) _ hcW fun a ha => ?_
      have hLa : InLive p.L a := ⟨_, hxo.2.1, (hxo.2.2.2.2 a ha).1⟩
      refine ga_kL hz hW hA b a (hpL a hLa) (ctxObj_live hz.hH hd hx ha).2 ?_
        (fun h => (hbuf a (Or.inr (Or.inr (Or.inr (Or.inr h))))).2.2.2.1 hLa)
      exact ctxObj_other hl.1 hyo.2.1 hyo.2.2.2.1 hxo.2.1
        (fun e => hxy (by
          have e1 : x.q - 8#64 = y.q - 8#64 := congrArg Prod.fst e
          simpa using e1)) (hxo.2.2.2.2 a ha).1
  · -- fd0
    obtain ⟨e, h1, h2⟩ := hr.fd0
    exact ⟨e, h1, (congrArg (fun f => f.fds 0#64) hfs).trans h2⟩
  · -- osk
    obtain ⟨k1, k2, k3, k4, k5⟩ := hr.osk
    have ho := hA.os b
    exact ⟨hHP.2.2.2.1.trans ((congrArg _ ho).trans k1),
      hHP.2.2.2.2.2.2.1.trans ((congrArg _ ho).trans k2),
      hHP.2.2.2.2.2.2.2.1.trans ((congrArg _ ho).trans k3),
      hHP.2.2.2.2.2.2.2.2.1.trans ((congrArg _ ho).trans k4),
      hHP.2.2.2.2.2.2.2.2.2.trans ((congrArg _ ho).trans k5)⟩

end Q850.Gat

end
end

section
section
/-!
# q850 `gather:`: `G6` after the call (`ga_g6`) and the phase `g_aead` (`g_aead_pf`)
(port of SealBA12/14)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New Q850.Seal

namespace Q850.Gat

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {Y : Bool → State} {si nl ad il tl : Nat} {ip : Bool}

/-- A 64-bit word of `main`'s frame above the stack arguments is kept by the call. -/
theorem ga_fw (hz : GEnv k H E C env p s Y si nl ad il tl ip) {nb ab ib tb ob : BitVec 64}
    {W : Bool → State} (hW : G5 H E C env p s Y si nl ad il tl ip nb ab ib tb ob W) {y : SlotPub}
    (hy : p.slots[si]? = some (some y))
    {T0 U : Bool → State} {w : Live × List (BitVec 32)}
    (hA : GAPost H E C env p si nl ad il tl ip y nb ab ib tb ob W T0 U w) (b : Bool) (c : Nat)
    (h1 : 16 ≤ c) (h2 : c + 8 ≤ 0x100) :
    (U b).mem.read64 (p.sp + BitVec.ofNat 64 c) = (W b).mem.read64 (p.sp + BitVec.ofNat 64 c) := by
  obtain ⟨-, -, h48⟩ := g_stk hz
  have hs := g_scr hz (hW.ba.r b)
  refine read64_congr (P := fun a => MainFrame p a ∧ ¬ stackBelow p.stackLo p.sp a ∧ ¬ InRange p.sp 16 a)
    (fun a ha => (ga_kO hz hW hy hA b a (hs a (Or.inr ha.1)).2.2 ha.2.1 ha.2.2).2.2) _ (fun i hi => ?_)
  have e1 : (p.sp + BitVec.ofNat 64 c).toNat = p.sp.toNat + c := toNat_add_ofNat _ _ (by omega)
  have e2 : (p.sp + BitVec.ofNat 64 c + BitVec.ofNat 64 i).toNat = p.sp.toNat + c + i := by
    rw [toNat_add_ofNat _ _ (by rw [e1]; omega), e1]
  unfold MainFrame stackBelow InRange mainFrameSize; rw [e2]; omega

theorem ga_g6 (hz : GEnv k H E C env p s Y si nl ad il tl ip) {nb ab ib tb ob : BitVec 64}
    {W : Bool → State} (hW : G5 H E C env p s Y si nl ad il tl ip nb ab ib tb ob W) {y : SlotPub}
    (hy : p.slots[si]? = some (some y))
    {T0 U : Bool → State} {w : Live × List (BitVec 32)}
    (hA : GAPost H E C env p si nl ad il tl ip y nb ab ib tb ob W T0 U w)
    (hXU : XI (GS5 p nb ab ib tb ob nl ad il tl) U) (hpc : ∀ b, (U b).pc = 0x100256c#64) :
    G6 H E C env p Y si nl ad il tl ip nb ab ib tb ob w.1 w.2 0x100256c#64 U := by
  obtain ⟨y', hy', -, hyc, hq, -⟩ := gsq_facts hz.hY
  rw [hy] at hy'; cases hy'
  have hrU : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (U b).regs.read i = (T0 b).regs.read i :=
    fun b i h1 h2 => (hA.ap b).1.1.2.2.2.1 i h1 h2
  have kpre : ∀ b a, (InRange (nb - 8#64) 8 a ∨ InRange (ab - 8#64) 8 a ∨ InRange (ib - 8#64) 8 a ∨
      InRange (tb - 8#64) 8 a ∨ (ip = false ∧ InRange (ob - 8#64) 8 a)) →
      (U b).mem.read8 a = (W b).mem.read8 a := fun b a h => by
    obtain ⟨h8, -, -, hL, hO, hLA⟩ := gA_pre hz (g5_r hz hW b) hW.oip a h
    exact (ga_kL hz hW hA b a hLA hO (fun hc => hL (gsq_live hz b a (by rw [hq]; exact hc)).1) h8).2.2
  have hbd : ∀ e ∈ GA nb ab ib tb ob nl ad il tl ip, e.1.toNat + e.2 ≤ 2 ^ 48 := fun e he =>
    (gA_live hz (g5_r hz hW false) e he).1
  have bn := hbd (blk nb nl) (by simp [GA])
  have ba' := hbd (blk ab ad) (by simp [GA])
  have bi := hbd (blk ib il) (by simp [GA])
  have bt := hbd (blk tb tl) (by simp [GA])
  simp only [blk] at bn ba' bi bt
  refine ⟨⟨hXU, hpc, ga_gr hz hW hy hA⟩, (hA.ap false).2.1,
    fun e he => ((hA.ap false).2.2.1 e (List.mem_append_left _ he)).2.1, fun b i hi => ?_,
    fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, ?_, ?_, ?_, ?_, ?_,
    hW.oip, ?_⟩
  · have hi' : 19 ≤ i.toNat ∧ i.toNat ≤ 29 ∧ i ≠ 23#5 ∧ i ≠ 28#5 := by
      rcases hi with rfl | rfl | rfl | rfl <;> decide
    rw [hrU b i hi'.1 hi'.2.1, hA.rg b i hi'.1 hi'.2.1 hi'.2.2.1 hi'.2.2.2]
    exact hW.fx b i hi
  · rw [hrU b 23#5 (by decide) (by decide)]; exact hA.r23 b
  · rw [hrU b 25#5 (by decide) (by decide), hA.rg b 25#5 (by decide) (by decide) (by decide) (by decide)]
    exact hW.x25 b
  · rw [hrU b 28#5 (by decide) (by decide)]; exact hA.r28 b
  · exact (ga_fw hz hW hy hA b 0x48 (by omega) (by omega)).trans (hW.tbm b)
  · exact (ga_fw hz hW hy hA b 0x50 (by omega) (by omega)).trans (hW.ilm b)
  · exact (ga_fw hz hW hy hA b 0x60 (by omega) (by omega)).trans (hW.ibm b)
  · intro b
    exact (readLe_congr fun j hj => kpre b _ (Or.inl (inRange_off _ _ _ hj (by omega)))).trans
      (hW.kn b).pre
  · intro b
    exact (readLe_congr fun j hj => kpre b _ (Or.inr (Or.inl (inRange_off _ _ _ hj (by omega))))).trans
      (hW.ka b).pre
  · intro b
    exact (readLe_congr fun j hj => kpre b _ (Or.inr (Or.inr (Or.inl (inRange_off _ _ _ hj
      (by omega)))))).trans (hW.ki b).pre
  · intro b
    exact (readLe_congr fun j hj => kpre b _ (Or.inr (Or.inr (Or.inr (Or.inl (inRange_off _ _ _ hj
      (by omega))))))).trans (hW.kt b).pre
  · intro hip b
    have bo := hbd (blk ob il) (by subst hip; simp [GA])
    simp only [blk] at bo
    exact (readLe_congr fun j hj => kpre b _ (Or.inr (Or.inr (Or.inr (Or.inr ⟨hip, inRange_off _ _ _ hj
      (by omega)⟩))))).trans (hW.ko hip b)
  · intro b a ha
    obtain ⟨hrw, ho, hi, -, -, hLA⟩ := (g5_facts hz hW b).1 a (Or.inr (Or.inr (Or.inr (Or.inr ha))))
    have h1 := (hA.ap b).1.2.2.1 a (Or.inr ⟨hLA, id⟩)
    have h3 := gMem_pv (ab := ab) (ad := ad) (g_fr hz (hW.ba.r b)) a
    rw [← hA.mem b] at h3
    exact ⟨isRw_of_pv (h1.1.trans h3.1) (h1.2.trans h3.2) hrw, hi,
      fun h => ho (g_scr hz (hW.ba.r b) a (Or.inl h)).2.2⟩

/-- **`g_aead`**: `0x1002530` to `0x100256c`, the `open_gather` call. -/
theorem g_aead_pf (hz : GEnv k H E C env p s Y si nl ad il tl ip) {nb ab ib tb ob : BitVec 64}
    {W : Bool → State} (hW : G5 H E C env p s Y si nl ad il tl ip nb ab ib tb ob W)
    (h : ∀ (N : Live) (Q2 : List (BitVec 32)) (r : BitVec 64) (V : Bool → State),
      G6 H E C env p Y si nl ad il tl ip nb ab ib tb ob N Q2 0x100256c#64 V →
      (∀ b, (V b).regs.read 0#5 = r) →
      TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  obtain ⟨y, hy, hzy, -, -, -⟩ := gsq_facts hz.hY
  obtain ⟨hal16, -, h48⟩ := g_stk hz
  refine gather_pre hz hW hy ?_
  intro T0 hX0 hT0
  have hapi : ∀ b, ApiPre H E env (gAP p si nl ad il tl ip y nb ab ib tb ob)
      (gatherShape (gAP p si nl ad il tl ip y nb ab ib tb ob)) (T0 b) ∧
      ObjOk (gAP p si nl ad il tl ip y nb ab ib tb ob) := fun b => by
    rw [hT0 b]; exact g_apiPre hz hW hy b _ _ rfl rfl rfl rfl rfl rfl rfl rfl
  have hlow : LowEq (gAP p si nl ad il tl ip y nb ab ib tb ob).sec (T0 false) (T0 true) :=
    low_gather hX0 (by omega) (m := fun b => (W b).mem) (fun b => by rw [hT0 b])
      (fun i hi => by rw [hT0 false, hT0 true]; exact gRegs_lo _ _ _ _ _ _ _ _ _ _ _ _ _ i hi)
  have hal : ∀ b, (T0 b).sp.toNat % 16 = 0 := fun b => by
    rw [hT0 b]; show (W b).sp.toNat % 16 = 0; rw [(hW.ba.r b).sp]; exact hal16
  have h30 : ∀ b, (T0 b).regs.read 30#5 = gRet := fun b => by
    rw [hT0 b]; exact rws _ _ _
  refine xcallOut (hz.hC.openGather env) (gAP p si nl ad il tl ip y nb ab ib tb ob) htl hX0
    (fun b => by rw [hT0 b]) hal gRet h30 (by decide) (by decide) (fun b => ?_) hlow ?_
  · obtain ⟨c, hc, hv⟩ := g_ctx hz hW hy b
      (gRegs p.tab y.q nb ob ib tb ab si nl il tl (W b).regs) ctxOpenGatherAddr
    rw [← hT0 b] at hc
    refine ⟨(hapi b).1, (hapi b).2, hzy, c, hc, ?_⟩
    rw [hT0 b]; exact hv
  intro w U _ hil hlowU hpost
  have hA : GAPost H E C env p si nl ad il tl ip y nb ab ib tb ob W T0 U w :=
    { mem := fun b => by rw [hT0 b]
      sp := fun b => by rw [hT0 b]
      os := fun b => by rw [hT0 b]
      tp := fun b => by rw [hT0 b]
      rg := fun b i h1 h2 h3 h4 => by rw [hT0 b]; exact gRegs_hi _ _ _ _ _ _ _ _ _ _ _ _ i h1 h2 h3 h4
      r23 := fun b => by rw [hT0 b]; exact (gRegs_23 _ _ _ _ _ _ _ _ _ _ _ _).1
      r28 := fun b => by rw [hT0 b]; exact (gRegs_23 _ _ _ _ _ _ _ _ _ _ _ _).2
      r30 := h30
      iL := hil
      low := hlowU
      ek := fun b => ⟨(hpost b).1, (hpost b).2.1⟩
      ap := fun b => (hpost b).2.2.1
      ck := fun b => (hpost b).2.2.2.1 }
  have hXU := ga_xi hz hW hy hA hX0
  have hpcU : ∀ b, (U b).pc = 0x100256c#64 := fun b => by
    rw [(hpost b).2.2.1.1.1.2.1]; exact (h30 b).trans (by decide)
  refine h w.1 w.2 ((U false).regs.read 0#5) U (ga_g6 hz hW hy hA hXU hpcU) fun b => ?_
  cases b
  · rfl
  · exact (hlowU.1 0#5 (by simp [apiSecOut, Secrets.afterCall, gAP, gPP, gSec])).symm

end Q850.Gat

end
end

section
section
/-!
# q850 `gather:`: the inlined `read_all` loop at main-code offsets (port of SealRdLoop's `rd_loop`,
whose `RLCode` assumes offsets past `0x1950`): `GRLCode`, `grd_iter`, `grd_loop`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New Q850.Seal

namespace Q850.Gat

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- The loop's instructions at `o`. -/
structure GRLCode (o : Nat) (rC rR : BitVec 5) (offbl offE : BitVec 64) : Prop where
  d0 : decode (word o) = some (.cbz .W64 false (.gpr rR) 0x28#64)
  d1 : decode (word (o + 4)) = some (.logicalShift .W32 .ORR (.gpr 0#5) .xzr .xzr .LSL 0)
  d2 : decode (word (o + 8)) = some (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr rC) .LSL 0)
  d3 : decode (word (o + 0xc)) = some (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr rR) .LSL 0)
  d4 : decode (word (o + 0x10)) = some (.bl offbl)
  d5 : decode (word (o + 0x14)) = some (.addSubImm .W64 .SUBS .xzr (.gpr 0#5) 0#12 false)
  d6 : decode (word (o + 0x18)) = some (.addSubShift .W64 .ADD (.gpr rC) (.gpr rC) (.gpr 0#5) .LSL 0)
  d7 : decode (word (o + 0x1c)) = some (.addSubShift .W64 .SUB (.gpr rR) (.gpr rR) (.gpr 0#5) .LSL 0)
  d8 : decode (word (o + 0x20)) = some (.bCond .GT 0xffffffffffffffe0#64)
  d9 : decode (word (o + 0x24)) = some (.b offE)
  bl : BitVec.ofNat 64 (0x1001000 + (o + 0x10)) + offbl = readAddr
  ra : BitVec.ofNat 64 (0x1001000 + (o + 0x14)) ∈ returnSites readAddr
  rne : BitVec.ofNat 64 (0x1001000 + (o + 0x14)) ≠ readAddr
  lo : 0x760 ≤ o
  hi : o + 0x28 < 0x3000
  al : o % 4 = 0
  c31 : (rC == 31#5) = false
  r31 : (rR == 31#5) = false
  cr : rC ≠ rR
  c0 : rC ≠ 0#5 ∧ rC ≠ 1#5 ∧ rC ≠ 2#5 ∧ rC ≠ 30#5
  r0 : rR ≠ 0#5 ∧ rR ≠ 1#5 ∧ rR ≠ 2#5 ∧ rR ≠ 30#5
  cb : 19 ≤ rC.toNat ∧ rC.toNat ≤ 29
  rb : 19 ≤ rR.toNat ∧ rR.toNat ≤ 29
  nh : o + 0x28 ≤ 0x194c ∨ 0x194c < o

theorem gnlR {o j : Nat} (h1 : 0x760 ≤ o) (hn : o + 0x28 ≤ 0x194c ∨ 0x194c < o) (hj : j ≤ 0x24)
    (h2 : o + j < 0x3000) :
    BitVec.ofNat 64 (0x1001000 + (o + j)) ≠ loopHead ∧
      BitVec.ofNat 64 (0x1001000 + (o + j)) ≠ mainEpilogue :=
  gnl (o + j) (by omega) h2 (by omega)

/-- One iteration from the head with `d < n` read: back to the head with `d + r` (`r > 0`), or the
short exit `b E` with standard input exhausted. -/
theorem grd_iter (hio : IoOk (kernelProgram k)) (htl : TokLike St) {S : Secrets} (hcl : AfterClosed S)
    {o : Nat} {rC rR : BitVec 5} {offbl offE : BitVec 64} (hc : GRLCode o rC rR offbl offE)
    {u sp0 lo : BitVec 64} {n off d : Nat} {J : Nat → Bool → State → Prop}
    (hal : sp0.toNat % 16 = 0) (hlo : lo.toNat + 256 ≤ sp0.toNat) (h48 : sp0.toNat ≤ 2 ^ 48)
    (hstkS : ∀ a, stackBelow lo sp0 a → S.mem a) (hun : u.toNat + n ≤ 2 ^ 48)
    (hJreg : ∀ d b (w : State) (R' : RegFile) (pc' : BitVec 64) (ps : PState), J d b w →
      (∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ rC → i ≠ rR → R'.read i = w.regs.read i) →
      J d b { w with regs := R', pc := pc', pstate := ps })
    (hJpre : ∀ d b (w : State), J d b w → d < n → StdinAt w (off + d) ∧
      (∀ a, stackBelow lo sp0 a → IsRw w.mem a ∧ ¬ InImage a) ∧
      (∀ a, InRange (u + BitVec.ofNat 64 d) (n - d) a → IsRw w.mem a ∧ ¬ InImage a ∧ ¬ stackBelow lo sp0 a))
    (hJrd : ∀ d r b (w v : State), J d b w → d < n → r ≤ n - d →
      RdEff lo sp0 (u + BitVec.ofNat 64 d) (off + d) r w v → J (d + r) b v)
    {W : Bool → State} (hX : XI (addMem S (InRange u d)) W) (hW : RLHead o rC rR u sp0 n d J W)
    (hd : d < n)
    (hnext : ∀ r (W' : Bool → State), 0 < r → d + r ≤ n → XI (addMem S (InRange u (d + r))) W' →
      RLHead o rC rR u sp0 n (d + r) J W' → TReach k St W' Q)
    (hshort : ∀ V : Bool → State, XI (addMem S (InRange u d)) V →
      (∀ b, (V b).pc = BitVec.ofNat 64 (0x1001000 + (o + 0x24)) + offE) → (∀ b, (V b).sp = sp0) →
      (∀ b, J d b (V b)) → (∀ b, (V b).os.fs.stdin.length ≤ off + d) → TReach k St V Q) :
    TReach k St W Q := by
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, hbl, hra, hrne, hlo', hhi, h4, c31, r31, hcr,
    ⟨c0, c1, c2, c30⟩, ⟨r0, r1, r2, r30⟩, hcb, hrb, hnh⟩ := hc
  let Sd := addMem S (InRange u d)
  have pW : ∀ i : BitVec 5, ¬ Sd.regs i → (W false).regs.read i = (W true).regs.read i :=
    fun i hi => hX.low.1 i hi
  have hnd : n - d ≠ 0 := by omega
  have hR0 : ∀ b, (W b).regs.read rR ≠ 0#64 := fun b => by
    rw [hW.xr b]; intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (by omega)] at this; omega
  -- cbz xR (not taken)
  refine xstepR' htl o (.cbz .W64 false (.gpr rR) 0x28#64) (fun b => (W b).regs)
    (BitVec.ofNat 64 (0x1001000 + (o + 4))) d0 (by omega) h4 (by simp) rfl (fun _ _ => rfl)
    (by have := gnlR (o := o) (j := 0) hlo' hnh (by omega) (by omega); simpa using this) hX hW.pc
    (fun b => by rw [exec_cbz64 _ _ _ r31, if_neg (hR0 b), hW.pc b, pcA]) pW ?_
  intro hX1
  -- mov w0, wzr
  let R1 : Bool → RegFile := fun b => (W b).regs.write 0#5 0#64
  have pR1 := pubw (R := fun b => (W b).regs) pW 0#5 (fun _ => 0#64) (fun _ => rfl)
  refine xstepR' htl (o + 4) (.logicalShift .W32 .ORR (.gpr 0#5) .xzr .xzr .LSL 0) R1
    (BitVec.ofNat 64 (0x1001000 + (o + 8))) d1 (by omega) (by omega) (by simp) rfl (fun _ _ => rfl)
    (by have := gnlR (o := o) (j := 4) hlo' hnh (by omega) (by omega); simpa using this) hX1 (fun _ => rfl)
    (fun b => by rw [Q786.exec_movwzr _ _ rfl, pcA, Nat.add_assoc]) pR1 ?_
  intro hX2
  -- mov x1, xC
  have hR1c : ∀ b, (R1 b).read rC = u + BitVec.ofNat 64 d := fun b => by
    show ((W b).regs.write 0#5 0#64).read rC = _
    rw [rd_write, if_neg c0, hW.xc b]
  let R2 : Bool → RegFile := fun b => (R1 b).write 1#5 ((R1 b).read rC)
  have pR2 := pubw (R := R1) pR1 1#5 (fun b => (R1 b).read rC) (fun _ => by rw [hR1c, hR1c])
  refine xstepR' htl (o + 8) (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr rC) .LSL 0) R2
    (BitVec.ofNat 64 (0x1001000 + (o + 0xc))) d2 (by omega) (by omega) (by simp) rfl (fun _ _ => rfl)
    (by have := gnlR (o := o) (j := 8) hlo' hnh (by omega) (by omega); simpa using this) hX2 (fun _ => rfl)
    (fun b => by rw [exec_movx _ _ _ rfl c31, pcA, Nat.add_assoc]) pR2 ?_
  intro hX3
  -- mov x2, xR
  have hR2r : ∀ b, (R2 b).read rR = BitVec.ofNat 64 (n - d) := fun b => by
    show (((W b).regs.write 0#5 0#64).write 1#5 _).read rR = _
    rw [rd_write, if_neg r1, rd_write, if_neg r0, hW.xr b]
  let R3 : Bool → RegFile := fun b => (R2 b).write 2#5 ((R2 b).read rR)
  have pR3 := pubw (R := R2) pR2 2#5 (fun b => (R2 b).read rR) (fun _ => by rw [hR2r, hR2r])
  refine xstepR' htl (o + 0xc) (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr rR) .LSL 0) R3
    (BitVec.ofNat 64 (0x1001000 + (o + 0x10))) d3 (by omega) (by omega) (by simp) rfl (fun _ _ => rfl)
    (by have := gnlR (o := o) (j := 0xc) hlo' hnh (by omega) (by omega); simpa using this) hX3 (fun _ => rfl)
    (fun b => by rw [exec_movx _ _ _ rfl r31, pcA, Nat.add_assoc]) pR3 ?_
  intro hX4
  -- bl read
  let ra : BitVec 64 := BitVec.ofNat 64 (0x1001000 + (o + 0x14))
  let R4 : Bool → RegFile := fun b => (R3 b).write 30#5 ra
  have pR4 := pubw (R := R3) pR3 30#5 (fun _ => ra) (fun _ => rfl)
  refine xstepR' htl (o + 0x10) (.bl offbl) R4 readAddr d4 (by omega) (by omega) (by simp)
    rfl (fun _ _ => rfl) (by have := gnlR (o := o) (j := 0x10) hlo' hnh (by omega) (by omega); simpa using this)
    hX4 (fun _ => rfl)
    (fun b => by
      rw [exec_bl]; dsimp only
      rw [pcA, Nat.add_assoc, hbl]) pR4 ?_
  intro hX5
  have hx0 : ∀ b, (R4 b).read 0#5 = 0#64 := fun b => by
    simp +decide only [R4, R3, R2, R1, rd_write, if_false, if_true, ↓reduceIte]
  have hx1 : ∀ b, (R4 b).read 1#5 = u + BitVec.ofNat 64 d := fun b => by
    have := hR1c b
    simp +decide only [R4, R3, R2, rd_write, if_false, if_true, ↓reduceIte] at this ⊢; exact this
  have hx2 : ∀ b, (R4 b).read 2#5 = BitVec.ofNat 64 (n - d) := fun b => by
    have := hR2r b
    simp +decide only [R4, R3, rd_write, if_false, if_true, ↓reduceIte] at this ⊢; exact this
  have hxr : ∀ b (i : BitVec 5), ¬ (i = 0#5 ∨ i = 1#5 ∨ i = 2#5 ∨ i = 30#5) →
      (R4 b).read i = (W b).regs.read i := by
    intro b i hi
    simp only [R4, R3, R2, R1, rd_write]
    simp only [show ¬ i = 30#5 from fun e => hi (Or.inr (Or.inr (Or.inr e))),
      show ¬ i = 2#5 from fun e => hi (Or.inr (Or.inr (Or.inl e))),
      show ¬ i = 1#5 from fun e => hi (Or.inr (Or.inl e)),
      show ¬ i = 0#5 from fun e => hi (Or.inl e), if_false]
  have hJX : ∀ b, J d b { W b with regs := R4 b, pc := readAddr, pstate := (W b).pstate } :=
    fun b => hJreg d b (W b) (R4 b) readAddr (W b).pstate (hW.j b) (fun i h1 h2 _ _ => hxr b i (by
      rintro (rfl | rfl | rfl | rfl) <;> simp at h1 h2))
  have hpre := fun b => hJpre d b _ (hJX b) hd
  have hud : (u + BitVec.ofNat 64 d).toNat = u.toNat + d := Q786.toNat_add_ofNat _ _ (by omega)
  refine rd_call hio htl (afterClosed_addMem hcl _) hX5 lo sp0 (u + BitVec.ofNat 64 d) (n - d)
    (off + d) ra hra hrne (fun _ => rfl) (fun b => hW.sp b) hal hlo h48 hx0 hx1 hx2 (fun b => rws _ _ _)
    (fun b a ha => (hpre b).2.1 a ha) (fun a ha => Or.inl (hstkS a ha))
    (fun b a ha => (hpre b).2.2 a ha) (by rw [hud]; omega) (fun b => (hpre b).1) ?_
  intro r U hr hrle hXU hU hUpc
  have hr63 : r < 2 ^ 63 := by rw [hr]; simp only [readCount, maxRwCount]; omega
  have hJU : ∀ b, J (d + r) b (U b) := fun b => hJrd d r b _ (U b) (hJX b) hd hrle (hU b)
  have hXU' : XI (addMem S (InRange u (d + r))) U := xi_mono hXU (addMem_merge hun (by omega))
  let Sr := addMem S (InRange u (d + r))
  have pU : ∀ i : BitVec 5, ¬ Sr.regs i → (U false).regs.read i = (U true).regs.read i :=
    fun i hi => hXU'.low.1 i hi
  have hUx0 : ∀ b, (U b).regs.read 0#5 = BitVec.ofNat 64 r := fun b => (hU b).x0
  have hUc : ∀ b, (U b).regs.read rC = u + BitVec.ofNat 64 d := fun b => by
    rw [(hU b).keep rC hcb.1 hcb.2]
    show (R4 b).read rC = _
    rw [hxr b rC (by rintro (h | h | h | h) <;> simp_all)]; exact hW.xc b
  have hUr : ∀ b, (U b).regs.read rR = BitVec.ofNat 64 (n - d) := fun b => by
    rw [(hU b).keep rR hrb.1 hrb.2]
    show (R4 b).read rR = _
    rw [hxr b rR (by rintro (h | h | h | h) <;> simp_all)]; exact hW.xr b
  -- cmp x0, #0
  let P1 : PState := cmp64 (BitVec.ofNat 64 r) 0#64
  refine xstepR htl (o + 0x14) (.addSubImm .W64 .SUBS .xzr (.gpr 0#5) 0#12 false) (fun b => (U b).regs)
    sp0 (BitVec.ofNat 64 (0x1001000 + (o + 0x18))) (fun _ => P1) d5 (by omega) (by omega) (by simp) rfl
    (fun _ _ => rfl) (by have := gnlR (o := o) (j := 0x14) hlo' hnh (by omega) (by omega); simpa using this) hXU' hUpc
    (fun b => by rw [exec_cmpi0 _ _ rfl, hUx0 b, hUpc b, ← (hU b).sp, pcA, Nat.add_assoc]) pU
    (fun _ => rfl) ?_
  intro hY1
  -- add xC, xC, x0
  let R6 : Bool → RegFile := fun b => (U b).regs.write rC ((U b).regs.read rC + (U b).regs.read 0#5)
  have pR6 := pubw (R := fun b => (U b).regs) pU rC
    (fun b => (U b).regs.read rC + (U b).regs.read 0#5) (fun _ => by rw [hUc, hUc, hUx0, hUx0])
  refine xstepR' htl (o + 0x18) (.addSubShift .W64 .ADD (.gpr rC) (.gpr rC) (.gpr 0#5) .LSL 0) R6
    (BitVec.ofNat 64 (0x1001000 + (o + 0x1c))) d6 (by omega) (by omega) (by simp) rfl (fun _ _ => rfl)
    (by have := gnlR (o := o) (j := 0x18) hlo' hnh (by omega) (by omega); simpa using this) hY1 (fun _ => rfl)
    (fun b => by rw [exec_addr _ _ _ _ c31 c31 rfl, pcA, Nat.add_assoc]) pR6 ?_
  intro hY2
  -- sub xR, xR, x0
  have h6r : ∀ b, (R6 b).read rR = BitVec.ofNat 64 (n - d) := fun b => by
    simp only [R6]; rw [rwn _ _ (Ne.symm hcr)]; exact hUr b
  have h60 : ∀ b, (R6 b).read 0#5 = BitVec.ofNat 64 r := fun b => by
    simp only [R6]; rw [rwn _ _ (Ne.symm c0)]; exact hUx0 b
  let R7 : Bool → RegFile := fun b => (R6 b).write rR ((R6 b).read rR - (R6 b).read 0#5)
  have pR7 := pubw (R := R6) pR6 rR (fun b => (R6 b).read rR - (R6 b).read 0#5)
    (fun _ => by rw [h6r, h6r, h60, h60])
  refine xstepR' htl (o + 0x1c) (.addSubShift .W64 .SUB (.gpr rR) (.gpr rR) (.gpr 0#5) .LSL 0) R7
    (BitVec.ofNat 64 (0x1001000 + (o + 0x20))) d7 (by omega) (by omega) (by simp) rfl (fun _ _ => rfl)
    (by have := gnlR (o := o) (j := 0x1c) hlo' hnh (by omega) (by omega); simpa using this) hY2 (fun _ => rfl)
    (fun b => by rw [exec_subr _ _ _ _ r31 r31 rfl, pcA, Nat.add_assoc]) pR7 ?_
  intro hY3
  have h7c : ∀ b, (R7 b).read rC = u + BitVec.ofNat 64 (d + r) := fun b => by
    simp only [R7, R6]; rw [rwn _ _ hcr, rws, hUc b, hUx0 b, BitVec.add_assoc, BitVec.ofNat_add]
  have h7r : ∀ b, (R7 b).read rR = BitVec.ofNat 64 (n - (d + r)) := fun b => by
    simp only [R7]; rw [rws, h6r b, h60 b, ofNat_sub_ofNat _ _ hrle (by omega), Nat.sub_sub]
  have h7k : ∀ b (i : BitVec 5), i ≠ rC → i ≠ rR → (R7 b).read i = (U b).regs.read i := fun b i h1 h2 => by
    simp only [R7, R6]; rw [rwn _ _ h2, rwn _ _ h1]
  have hJ7 : ∀ b (pc' : BitVec 64), J (d + r) b { U b with regs := R7 b, sp := sp0, pc := pc', pstate := P1 } :=
    fun b pc' => by
      have e : ({ U b with regs := R7 b, sp := sp0, pc := pc', pstate := P1 } : State) =
          { U b with regs := R7 b, pc := pc', pstate := P1 } := by rw [← (hU b).sp]
      rw [e]; exact hJreg (d + r) b (U b) (R7 b) pc' P1 (hJU b) (fun i _ _ h1 h2 => h7k b i h1 h2)
  -- b.gt
  have hc : ConditionHolds .GT P1 = decide (0 < r) := by
    rw [cond_gt0 _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show r < 2 ^ 64 by omega)]
  by_cases hr0 : 0 < r
  · refine xstepR' htl (o + 0x20) (.bCond .GT 0xffffffffffffffe0#64) R7 (BitVec.ofNat 64 (0x1001000 + o))
      d8 (by omega) (by omega) (by simp) rfl (fun _ _ => rfl)
      (by have := gnlR (o := o) (j := 0x20) hlo' hnh (by omega) (by omega); simpa using this) hY3 (fun _ => rfl)
      (fun b => by
        rw [exec_bcond]; dsimp only
        rw [hc, decide_eq_true hr0, if_pos rfl, pc_back o (by omega)]) pR7 ?_
    intro hY4
    exact hnext r _ hr0 (by omega) hY4 ⟨fun _ => rfl, fun _ => rfl, h7c, h7r, fun b => hJ7 b _⟩
  · have hr00 : r = 0 := by omega
    refine xstepR' htl (o + 0x20) (.bCond .GT 0xffffffffffffffe0#64) R7
      (BitVec.ofNat 64 (0x1001000 + (o + 0x24)))
      d8 (by omega) (by omega) (by simp) rfl (fun _ _ => rfl)
      (by have := gnlR (o := o) (j := 0x20) hlo' hnh (by omega) (by omega); simpa using this) hY3 (fun _ => rfl)
      (fun b => by
        rw [exec_bcond]; dsimp only
        rw [hc, decide_eq_false hr0]
        simp only [Bool.false_eq_true, if_false]
        rw [pcA, Nat.add_assoc]) pR7 ?_
    intro hY4
    refine xstepR' htl (o + 0x24) (.b offE) R7
      (BitVec.ofNat 64 (0x1001000 + (o + 0x24)) + offE)
      d9 (by omega) (by omega) (by simp) rfl (fun _ _ => rfl)
      (by have := gnlR (o := o) (j := 0x24) hlo' hnh (by omega) (by omega); simpa using this) hY4 (fun _ => rfl)
      (fun b => by rw [Q786.exec_b]) pR7 ?_
    intro hY5
    subst hr00
    refine hshort _ (xi_mono hY5 ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h,
      fun a ha => by simpa using ha⟩) (fun _ => rfl) (fun _ => rfl)
      (fun b => by have := hJ7 b (BitVec.ofNat 64 (0x1001000 + (o + 0x24)) + offE); simpa using this)
      (fun b => ?_)
    have hlenW : (W false).os.fs.stdin.length = (W true).os.fs.stdin.length :=
      hX.low.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hr' : 0 = readCount (W false).os.fs.stdin (off + d) (n - d) := hr
    have hl0 : (W false).os.fs.stdin.length ≤ off + d := by
      simp only [readCount, maxRwCount] at hr'; omega
    have hsd : ((U b).os.fs.stdin) = (W b).os.fs.stdin := by
      obtain ⟨e, -, hos⟩ := (hU b).os
      rw [hos]; rfl
    show (U b).os.fs.stdin.length ≤ off + d
    rw [hsd]
    cases b
    · exact hl0
    · rw [← hlenW]; exact hl0

/-- The whole loop from its head with `d ≤ n` read: to `o + 0x28` with all `n` bytes read, or the
short exit `b E` (`d' < n` read, standard input exhausted). -/
theorem grd_loop (hio : IoOk (kernelProgram k)) (htl : TokLike St) {S : Secrets} (hcl : AfterClosed S)
    {o : Nat} {rC rR : BitVec 5} {offbl offE : BitVec 64} (hc : GRLCode o rC rR offbl offE)
    {u sp0 lo : BitVec 64} {n off : Nat} {J : Nat → Bool → State → Prop}
    (hal : sp0.toNat % 16 = 0) (hlo : lo.toNat + 256 ≤ sp0.toNat) (h48 : sp0.toNat ≤ 2 ^ 48)
    (hstkS : ∀ a, stackBelow lo sp0 a → S.mem a) (hun : u.toNat + n ≤ 2 ^ 48)
    (hJreg : ∀ d b (w : State) (R' : RegFile) (pc' : BitVec 64) (ps : PState), J d b w →
      (∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ rC → i ≠ rR → R'.read i = w.regs.read i) →
      J d b { w with regs := R', pc := pc', pstate := ps })
    (hJpre : ∀ d b (w : State), J d b w → d < n → StdinAt w (off + d) ∧
      (∀ a, stackBelow lo sp0 a → IsRw w.mem a ∧ ¬ InImage a) ∧
      (∀ a, InRange (u + BitVec.ofNat 64 d) (n - d) a → IsRw w.mem a ∧ ¬ InImage a ∧ ¬ stackBelow lo sp0 a))
    (hJrd : ∀ d r b (w v : State), J d b w → d < n → r ≤ n - d →
      RdEff lo sp0 (u + BitVec.ofNat 64 d) (off + d) r w v → J (d + r) b v)
    (hdone : ∀ W : Bool → State, XI (addMem S (InRange u n)) W →
      (∀ b, (W b).pc = BitVec.ofNat 64 (0x1001000 + (o + 0x28))) → (∀ b, (W b).sp = sp0) →
      (∀ b, (W b).regs.read rC = u + BitVec.ofNat 64 n) → (∀ b, J n b (W b)) → TReach k St W Q)
    (hshort : ∀ (d : Nat) (V : Bool → State), d < n → XI (addMem S (InRange u d)) V →
      (∀ b, (V b).pc = BitVec.ofNat 64 (0x1001000 + (o + 0x24)) + offE) → (∀ b, (V b).sp = sp0) →
      (∀ b, J d b (V b)) → (∀ b, (V b).os.fs.stdin.length ≤ off + d) → TReach k St V Q) :
    ∀ d (W : Bool → State), d ≤ n → XI (addMem S (InRange u d)) W →
      RLHead o rC rR u sp0 n d J W → TReach k St W Q := by
  suffices H : ∀ m d (W : Bool → State), n - d ≤ m → d ≤ n → XI (addMem S (InRange u d)) W →
      RLHead o rC rR u sp0 n d J W → TReach k St W Q from
    fun d W hd hX hW => H (n - d) d W (Nat.le_refl _) hd hX hW
  intro m
  induction m with
  | zero =>
    intro d W hm hd hX hW
    have e : d = n := by omega
    subst e
    -- cbz xR (taken)
    obtain ⟨d0, -, -, -, -, -, -, -, -, -, -, -, -, hlo', hhi, h4, -, r31, -, -, -, -, -, hnh⟩ := hc
    refine xstepR' htl o (.cbz .W64 false (.gpr rR) 0x28#64) (fun b => (W b).regs)
      (BitVec.ofNat 64 (0x1001000 + (o + 0x28))) d0 (by omega) h4 (by simp) rfl (fun _ _ => rfl)
      (by have := gnlR (o := o) (j := 0) hlo' hnh (by omega) (by omega); simpa using this) hX hW.pc
      (fun b => by rw [exec_cbz64 _ _ _ r31, if_pos (by rw [hW.xr b]; simp), hW.pc b, pcA]) hX.low.1 ?_
    intro hX1
    exact hdone _ hX1 (fun _ => rfl) (fun b => hW.sp b) (fun b => hW.xc b)
      (fun b => hJreg d b (W b) (W b).regs _ (W b).pstate (hW.j b) (fun _ _ _ _ _ => rfl))
  | succ m ih =>
    intro d W hm hd hX hW
    rcases Nat.lt_or_ge d n with hdn | hdn
    · exact grd_iter hio htl hcl hc hal hlo h48 hstkS hun hJreg hJpre hJrd hX hW hdn
        (fun r W' hr hdr hX' hW' => ih (d + r) W' (by omega) hdr hX' hW')
        (fun V hXV hpc hsp hJ hst => hshort d V hdn hXV hpc hsp hJ hst)
    · exact ih d W (by omega) hd hX hW

end Q850.Gat

end
end

section
section
/-!
# q850 `gather:`: `OPENSSL_malloc` + read loop at main-code offsets (port of SealBMal's `mal_call`,
`mrd`, whose `MalCode` assumes offsets past `0x1950`): `GMalCode`, `gmal_call`, `gmrd`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New Q850.Seal

namespace Q850.Gat

variable {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- The code of the call: `bl OPENSSL_malloc` at offset `obl`. -/
structure GMalCode (obl : Nat) (offm : BitVec 64) : Prop where
  dec : decode (word obl) = some (.bl offm)
  tgt : BitVec.ofNat 64 (0x1001000 + obl) + offm = osslMallocAddr
  ra : BitVec.ofNat 64 (0x1001000 + (obl + 4)) ∈ returnSites osslMallocAddr
  lo : 0x760 ≤ obl
  hi : obl + 4 < 0x3000
  al : obl % 4 = 0
  nh : obl ≠ 0x194c

/-- GENERIC: `bl OPENSSL_malloc` at offset `obl` with `x0 = req`, under `XI S`. -/
theorem gmal_call {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    (hH : HeapOk_v2 (kernelProgram k) HInv) (hO : OsslOk (kernelProgram k) HInv) (htl : TokLike St) {S : Secrets} (hcl : AfterClosed S)
    {obl : Nat} {offm : BitVec 64} (hm : GMalCode obl offm)
    {env : HeapEnv} {L : Live} {R bb nn tt req : Nat} {lo sp0 : BitVec 64}
    {T : Bool → State} (hX : XI S T) (hpc : ∀ b, (T b).pc = BitVec.ofNat 64 (0x1001000 + obl))
    (hsp : ∀ b, (T b).sp = sp0) (hal : sp0.toNat % 16 = 0)
    (hlo : lo.toNat + osslStackNeed ≤ sp0.toNat) (h48 : sp0.toNat ≤ 2 ^ 48)
    (h0 : ∀ b, (T b).regs.read 0#5 = BitVec.ofNat 64 req)
    (hinv : ∀ b, HInv env L R bb nn tt (T b))
    (hsecL : ∀ a, S.mem a → InLive L a ∨ env.others a)
    (hstk : ∀ b a, stackBelow lo sp0 a → IsRw (T b).mem a ∧ ¬ InImage a ∧ env.others a)
    (hstkS : ∀ a, stackBelow lo sp0 a → S.mem a)
    (hhooks : ∀ b, OsslHooksOff (T b)) (hhs : ∀ a, OsslHookBytes a → ¬ S.mem a)
    (hreq : req + 8 < 2 ^ 64 ∧ req + 8 ≤ R ∧ mallocPhysCost (req + 8) ≤ bb ∧
      mapCountCost (req + 8) ≤ nn ∧ mapByteCost (req + 8) ≤ tt)
    (h : ∀ (u : BitVec 64) (U : Bool → State), XI S U → u ≠ 0#64 →
      (∀ b, MalPost HInv env L R bb nn tt lo req obl (T b) u (U b)) → TReach k St U Q) :
    TReach k St T Q := by
  obtain ⟨hdec, htgt, hra, hlo1, hhi1, h4, hnh⟩ := hm
  let r : BitVec 64 := BitVec.ofNat 64 (0x1001000 + obl + 4)
  have er : r = BitVec.ofNat 64 (0x1001000 + (obl + 4)) := by simp only [r, Nat.add_assoc]
  refine bl_step htl obl offm osslMallocAddr hdec (by omega) h4 (gnl obl hlo1 (by omega) hnh) htgt
    hX.good hpc ?_
  have hX' : XI S (fun b => blS r osslMallocAddr (T b)) :=
    xi_regs' hX (fun b => (T b).regs.write 30#5 r) osslMallocAddr (fun i hi => by
      rw [rd_write, rd_write]; split
      · rfl
      · exact hX.low.1 i hi)
  have hrne : r ≠ osslMallocAddr := by
    rw [er]; intro e
    have := congrArg BitVec.toNat e
    simp only [osslMallocAddr, BitVec.toNat_ofNat] at this
    omega
  refine xcall_malloc hO htl env L R bb nn tt req lo hX' hcl (fun _ => rfl)
    (fun b => by show (T b).sp.toNat % 16 = 0; rw [hsp b]; exact hal) r
    (fun b => by show ((T b).regs.write 30#5 r).read 30#5 = r; rw [rws]) (by rw [er]; exact hra) hrne
    (fun b => by show ((T b).regs.write 30#5 r).read 0#5 = _; rw [rwn _ _ (by decide)]; exact h0 b)
    (fun b => hH.frame env _ _ _ _ _ (T b) _ (hinv b)
      ⟨fun x => ⟨rfl, rfl⟩, fun x _ _ _ => rfl, rfl, rfl, rfl, rfl⟩)
    hsecL
    (fun b => ⟨by show _ ≤ (T b).sp.toNat; rw [hsp b]; exact hlo,
      by show (T b).sp.toNat ≤ _; rw [hsp b]; exact h48,
      fun a ha => by
        have ha' : stackBelow lo sp0 a := by rw [← hsp b]; exact ha
        exact ⟨(hstk b a ha').1, (hstk b a ha').2.1⟩⟩)
    (fun b a ha => by
      have ha' : stackBelow lo sp0 a := by rw [← hsp b]; exact ha
      exact (hstk b a ha').2.2)
    (fun a ha => hstkS a (by rw [← hsp false]; exact ha)) (fun b => hhooks b) hhs hreq ?_
  intro U hXU hpost hek hx0
  let u := (U false).regs.read 0#5
  have hu : ∀ b, (U b).regs.read 0#5 = u := fun b => by cases b; rfl; exact hx0.symm
  have hfr : ∀ b, FreshBlock env.others L (U b).mem (u - 8#64) (req + 8) := fun b => by
    have := (hpost b).2.1; rw [show (U b).regs.read 0 = u from hu b] at this; exact this
  have hu0 : u ≠ 0#64 := by
    intro e
    have := (hfr false).2.2.2.1
    rw [e, show ((0#64 : BitVec 64) - 8#64).toNat = 2 ^ 64 - 8 by decide] at this
    omega
  refine h u U hXU hu0 fun b => ?_
  obtain ⟨⟨⟨_, hpcU, hspU, hkeep, hvk⟩, hmf, hpk, hbs, hfs, htr, hsa, hsas, hsm, hsg⟩, -, hpre, hinvU⟩ :=
    hpost b
  rw [show (U b).regs.read 0 = u from hu b] at hpre hinvU
  refine ⟨?_, hspU, hu b, fun i h1 h2 => ?_, hvk, hinvU, hfr b, hpre, hmf, fun a ha => ?_, (hek b).1,
    (hek b).2, ⟨hbs, hfs, htr, hsa, hsas, hsm, hsg⟩⟩
  · rw [hpcU]; show ((T b).regs.write 30#5 r).read 30#5 = _; rw [rws, er]
  · rw [hkeep i h1 h2]
    show ((T b).regs.write 30#5 r).read i = _
    rw [rwn _ _ (fun e => by subst e; simp at h2)]
  · rcases ha with ha | ha
    · exact hpk a (Or.inl ha)
    · exact hpk a (Or.inr ⟨ha, id⟩)

end Q850.Gat

end
end

section
section
/-!
# q850 `gather:`: `exit(2)` at `0x100296c` (`g_exit2`), `GR` across `OPENSSL_malloc` (`gr_mal`),
standard input at a body state (`gr_stdin`) (ports of SealBP2/SealBP3)

```
296c mov w0, #2
2970 bl  exit
```
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New Q850.Seal

namespace Q850.Gat

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {Y : Bool → State} {si nl ad il tl : Nat} {ip : Bool}

/-- `EnvKept` from the token's entry to a body state. -/
theorem gek_s (hz : GEnv k H E C env p s Y si nl ad il tl ip) {b : Bool}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : GR H E C env p si (Y b) Lx O' Q' bb nn tt c w) : EnvKept (s b) w := by
  have hw := hz.hY.w
  have hd := tokEntry_drvMem hz.he b
  have h48 := g48 hz
  have hreg := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have e1 : EnvKept (s b) (Y b) := ⟨hw.tp b, fun a _ => hw.pv b a, fun a ha => by
    refine (hw.fr b a fun h => ?_).2.2
    have hi := frozen_image ha
    rcases h with h | h
    · exact env.others_offImage a (hreg a (Or.inr h)).1 hi
    · exact env.others_offImage a (hreg a (Or.inl (gR_frame h48 h))).1 hi⟩
  exact envKept_trans e1 hr.ek

/-- **`exit(2)`** from `0x100296c` (short standard input). -/
theorem g_exit2 (hz : GEnv k H E C env p s Y si nl ad il tl ip)
    {M : BitVec 64 → Prop} (hM : ∀ a, M a → ¬ InImage a)
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {W : Bool → State}
    (hW : GB H E C env p si Y (addMem (drvSec p false) M) 0x100296c#64 Lx O' Q' bb nn tt c W) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  have hex := (ChachaPolyCt.startOk_and_exitOk_v2 k hz.hk).2
  obtain ⟨hqal, hlo, h48⟩ := g_stk hz
  obtain ⟨hLo, hSc, hCx, hOL, hMF⟩ := glf hz
  have hX := hW.xi
  have pW : ∀ i : BitVec 5, ¬ (addMem (drvSec p false) M).regs i →
      (W false).regs.read i = (W true).regs.read i := fun i hi => hX.low.1 i hi
  -- mov w0, #2
  let R5 : Bool → RegFile := fun b => (W b).regs.write 0#5 ((2#16 : BitVec 16).zeroExtend 64)
  have pR5 := pubw (R := fun b => (W b).regs) pW 0#5 (fun _ => (2#16 : BitVec 16).zeroExtend 64)
    (fun _ => rfl)
  refine xstepR' htl 0x196c (.moveWide .W32 .MOVZ (.gpr 0#5) 2#16 0) R5 0x1002970#64 rfl (by decide)
    (by decide) (by simp) rfl (fun _ _ => rfl) (gnl 0x196c (by decide) (by decide) (by decide)) hX
    (fun b => hW.pc b) (fun b => by rw [exec_movz32 _ _ _ rfl, hW.pc b]; rfl) pR5 ?_
  intro hX5
  -- bl exit
  let R6 : Bool → RegFile := fun b => (R5 b).write 30#5 0x1002974#64
  have pR6 := pubw (R := R5) pR5 30#5 (fun _ => 0x1002974#64) (fun _ => rfl)
  refine xstepR' htl 0x1970 (.bl 0x8848#64) R6 exitAddr rfl (by decide) (by decide) (by simp)
    rfl (fun _ _ => rfl) (gnl 0x1970 (by decide) (by decide) (by decide)) hX5 (fun _ => rfl)
    (fun b => by
      rw [exec_bl]; dsimp only
      rw [show (0x1002970#64 : BitVec 64) + 4#64 = 0x1002974#64 by decide,
        show (0x1002970#64 : BitVec 64) + 0x8848#64 = exitAddr by decide]) pR6 ?_
  intro hX6
  let Sr := addMem (drvSec p false) M
  let pp : PlainArgs Unit := { sec := { Sr with regs := fun i => Sr.regs i ∧ ¬ i = 0#5 }, stackLo := p.stackLo, arg := () }
  have hlowY := lowEq_pubRegs (fun i => i = 0#5) (fun i hi => by subst hi; rfl) hX6.low
  have hspW : ∀ b, (W b).sp = p.sp := fun b => (hW.r b).sp
  refine xcall hex pp htl hX6 (fun _ => rfl) (fun b => by show (W b).sp.toNat % 16 = 0; rw [hspW b]; exact hqal)
    0x1002974#64 (fun _ => rfl) (by decide) (by decide) (fun b => ?_) hlowY ?_
  · have hr := hW.r b
    have hd := tokEntry_drvMem hz.he b
    have hdx := hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hfr := (gfr hz hr).1
    have hfp : ∀ a, ExitBytes a → ¬ (gR p a ∨ GFp env p (sq p si) a) := by
      intro a ha h
      obtain ⟨hi, hhs, her⟩ := exitBytes_facts ha
      rcases h with h | (h | h | h | h | h | h | h) | h
      · exact env.others_offImage a (hMF a (gR_frame h48 h)).1 hi
      · exact h.2.2 hi
      · exact hhs h
      · exact (hSc a h).2 hi
      · exact her h
      · exact exit_errS ha h
      · exact (hLo a (hOL a h)).2 hi
      · exact (hLo a (gsq_live hz b a h).1).2 hi
      · exact env.others_offImage a (hMF a (gLoc_frame h48 h)).1 hi
    have hek : EnvKept (s b) (W b) := gek_s hz hr
    have hev : ExitView (W b) := exitView_frame hdx hek hfr hfp
    refine ⟨hev, fun a ha hs => ?_, fun h => h.2 rfl, ?_⟩
    · obtain ⟨hi, -, -⟩ := exitBytes_facts ha
      rcases hs with (⟨x, hx, hq⟩ | h) | h
      · exact (hLo a (hCx x hx a hq)).2 hi
      · exact (hSc a h).2 hi
      · exact hM a h hi
    · refine ⟨?_, ?_, fun a ha => ?_⟩
      · show p.stackLo.toNat + exitStackNeed ≤ (W b).sp.toNat
        rw [hspW b]; simp only [exitStackNeed, drvStackNeed] at hlo ⊢; omega
      · show (W b).sp.toNat ≤ 2 ^ 48; rw [hspW b]; omega
      · have ha' : DrvScratch p a := by
          have : (R6 b) = (R6 b) := rfl
          simpa [DrvScratch, hspW b] using ha
        exact ⟨(g_scr hz hr a (Or.inl ha')).1, (g_scr hz hr a (Or.inl ha')).2.1⟩
  · intro U _ hil hlowU hpost
    have hterm : ∀ b, Terminated (U b) := fun b => Or.inl ⟨_, (hpost b).2.2⟩
    have hnr : ∀ b, (U b).status ≠ .Running := fun b hr => by
      rcases hterm b with ⟨c, hc⟩ | ⟨c, hc⟩ <;> rw [hr] at hc <;> cases hc
    refine TReach.done (fun b => Or.inr (hterm b)) ⟨hil false, hil true, p, ?_,
      fun hr => absurd hr (hnr false), fun hr => absurd hr (hnr true), fun b hr => absurd hr (hnr b)⟩
    unfold drvSecOut
    rw [if_neg (hnr false)]
    refine lowEq_mono ?_ hlowU
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i _ => trivial, fun _ => trivial, fun _ _ => trivial⟩
    · rcases hi with h | ⟨h, -⟩
      · exact h.1
      · exact ⟨h, by simp⟩
    · rcases hi with h | h
      · exact h
      · exact h

/-- GENERIC: `GR` across `OPENSSL_malloc(max m 1)`. -/
theorem gr_mal (hz : GEnv k H E C env p s Y si nl ad il tl ip) {b : Bool}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c m obl : Nat} {w v : State} {u : BitVec 64}
    (hr : GR H E C env p si (Y b) Lx O' Q' bb nn tt c w)
    (hO' : ∀ a, InLive O' a → InLive (p.L ++ Lx) a)
    (hp : MalPost H env (p.L ++ Lx) p.R bb nn tt p.stackLo (max m 1) obl w u v) :
    GR H E C env p si (Y b) (Lx ++ [blk u m]) O' Q'
      (bb - mallocPhysCost (max m 1 + 8)) (nn - mapCountCost (max m 1 + 8))
      (tt - mapByteCost (max m 1 + 8)) c v := by
  obtain ⟨hLo, hSc, hCx, -⟩ := glf hz
  have hl := hz.hH.live env _ _ _ _ _ w hr.inv
  have hL' : ∀ a, InLive (p.L ++ Lx) a → ¬ env.others a ∧ ¬ InImage a := fun a ⟨e, he, ha⟩ =>
    ⟨((hl.2 e he).2 a ha).2.1, ((hl.2 e he).2 a ha).2.2⟩
  obtain ⟨n1, -, n3⟩ := ghcfp_not hz hr.sp hL'
  have hkp : ∀ a, ¬ HeapCallFp env (p.L ++ Lx) p.stackLo w (fun _ => False) a →
      v.mem.perm a = w.mem.perm a ∧ v.mem.vmMeta a = w.mem.vmMeta a ∧ v.mem.read8 a = w.mem.read8 a :=
    fun a ha => hp.mf a ha
  have hfs : v.os.fs = w.os.fs := hp.os.2.1
  refine ⟨hp.sp.trans hr.sp, ?_, ?_, ?_, ?_, ?_, envKept_trans hr.ek hp.ek, fun x hx c h => ?_,
    by rw [hfs]; exact hr.stdin, by rw [hfs]; exact hr.entries, fun fd h => by rw [hfs]; exact hr.fds fd h,
    by rw [hfs]; exact hr.fd0, hr.cle, ⟨hp.os.1.trans hr.osk.1, hp.os.2.2.2.1.trans hr.osk.2.1,
      hp.os.2.2.2.2.1.trans hr.osk.2.2.1, hp.os.2.2.2.2.2.1.trans hr.osk.2.2.2.1,
      hp.os.2.2.2.2.2.2.trans hr.osk.2.2.2.2⟩⟩
  · rw [← List.append_assoc]; exact hp.inv
  · refine hz.hE.frame env O' Q' w v hr.einv ⟨fun a ha => ?_, hp.ek.1⟩
    rcases ha with ha | ha
    · exact hkp a (n3 a ha)
    · exact hkp a (n1 a (hO' a ha))
  · intro e he a ha
    rcases List.mem_append.1 he with he | he
    · exact hr.lx e he a ha
    · rw [List.mem_singleton] at he; subst he
      obtain ⟨-, h1, h2, h3⟩ := hp.fresh.2.2.2.2 a ha
      exact ⟨fun h => h1 (inLive_l h), h2, h3⟩
  · refine memFrame_mono (memFrame_trans hr.mf hp.mf) fun a ha => ?_
    rcases ha with h | h
    · exact h
    · rcases h with h | h | h | h | h
      · exact Or.inl (Or.inl ⟨fun h' => h.1 (inLive_l h'), h.2.1, h.2.2⟩)
      · exact Or.inl (Or.inr (Or.inl h))
      · rw [hr.sp] at h; exact Or.inl (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact h.elim
  · intro a ha
    have h1 := hr.pk a ha
    rcases ha with ha | ha | ha
    · have h2 := hp.pk a (Or.inl ha)
      exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
    · have h2 := hp.ek.2.1 a ha
      exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
    · have h2 := hp.pk a (Or.inr (inLive_l ha))
      exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
  · exact hz.hC.frame env x.q c w v (hr.ck x hx c h) fun a ha => hkp a (n1 a (inLive_l (hCx x hx a ha)))

/-- Standard input at a body state, `c` bytes on. -/
theorem gr_stdin (hz : GEnv k H E C env p s Y si nl ad il tl ip) {b : Bool}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : GR H E C env p si (Y b) Lx O' Q' bb nn tt c w) : StdinAt w (p.pos + c) := by
  obtain ⟨e, h1, h2⟩ := hr.fd0
  obtain ⟨e', h1', h2', h3', -⟩ := (tokEntry_drvMem hz.he b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [hz.hY.w.os b, h1'] at h1
  cases h1
  exact ⟨_, h2, h2', h3', rfl⟩

end Q850.Gat

end
end

section
section
/-!
# q850 `gather:`: GENERIC inlined `secret` block on `GB` (`gsec`; port of SealBP4's `bsec`)

From `GB` at `bl OPENSSL_malloc` (offset `obl`, `x0 = max m 1`) to the read loop's exit `o + 0x28`
with `n ≤ m` bytes of standard input read into the new block `blk u m`: `gmal_call`, `gr_mal`, the
caller's glue, `grd_loop`; a short read goes to `g_exit2`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New Q850.Seal

namespace Q850.Gat

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {Y : Bool → State} {si nl ad il tl : Nat} {ip : Bool}

/-- What the read loop leaves at its exit `V`, relative to its head `U'`. -/
def GRdDone (p : DrvArgs) (s : Bool → State) (rC rR : BitVec 5) (u : BitVec 64) (n c : Nat)
    (U' V : Bool → State) : Prop :=
  ∀ b, (∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ rC → i ≠ rR →
      (V b).regs.read i = (U' b).regs.read i) ∧
    (V b).regs.read rC = u + BitVec.ofNat 64 n ∧
    (∀ a, ¬ InRange u n a → ¬ DrvScratch p a → (V b).mem.read8 a = (U' b).mem.read8 a) ∧
    readBytes (V b).mem u n = seg p (s b) c n

/-- What `OPENSSL_malloc(max m 1)` called from `W` leaves at its return `U`. -/
def GMalDone (p : DrvArgs) (Lx : Live) (obl m : Nat) (u : BitVec 64) (W U : Bool → State) : Prop :=
  ∀ b, (U b).pc = pcO (obl + 4) ∧ (U b).regs.read 0#5 = u ∧
    (∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → (U b).regs.read i = (W b).regs.read i) ∧
    (∀ a, (InLive Lx a ∨ MainFrame p a) → (U b).mem.read8 a = (W b).mem.read8 a) ∧
    readLe (U b).mem (u - 8#64) 8 = max m 1 ∧ u - 8#64 ≠ 0#64

/-- **GENERIC inlined `secret`** on `GB`. -/
theorem gsec (hz : GEnv k H E C env p s Y si nl ad il tl ip)
    {M : BitVec 64 → Prop} (hM : ∀ a, M a → ¬ InImage a)
    {Lx : Live} (hML : ∀ a, M a → InLive Lx a)
    {obl : Nat} {offm : BitVec 64} (hm : GMalCode obl offm)
    {o : Nat} {rC rR : BitVec 5} {offbl offE : BitVec 64} (hc : GRLCode o rC rR offbl offE)
    (hE : BitVec.ofNat 64 (0x1001000 + (o + 0x24)) + offE = 0x100296c#64)
    {bb nn tt c m n : Nat} {W : Bool → State}
    (hW : GB H E C env p si Y (addMem (drvSec p false) M) (pcO obl) Lx p.O p.Q bb nn tt c W)
    (h0 : ∀ b, (W b).regs.read 0#5 = BitVec.ofNat 64 (max m 1)) (hnm : n ≤ m)
    (hm60 : m < 2 ^ 60)
    (hcred : mallocPhysCost (max m 1 + 8) ≤ bb ∧ mapCountCost (max m 1 + 8) ≤ nn ∧
      mapByteCost (max m 1 + 8) ≤ tt ∧ max m 1 + 8 ≤ p.R)
    (hglue : ∀ (u : BitVec 64) (U : Bool → State), XI (addMem (drvSec p false) M) U → u ≠ 0#64 →
      (∀ b, GR H E C env p si (Y b) (Lx ++ [blk u m]) p.O p.Q
          (bb - mallocPhysCost (max m 1 + 8)) (nn - mapCountCost (max m 1 + 8))
          (tt - mapByteCost (max m 1 + 8)) c (U b)) →
      GMalDone p Lx obl m u W U →
      (∀ U' : Bool → State, XI (addMem (drvSec p false) M) U' →
        (∀ b, GR H E C env p si (Y b) (Lx ++ [blk u m]) p.O p.Q
          (bb - mallocPhysCost (max m 1 + 8)) (nn - mapCountCost (max m 1 + 8))
          (tt - mapByteCost (max m 1 + 8)) c (U' b) ∧ (U' b).pc = pcO o ∧
          (U' b).regs.read rC = u ∧ (U' b).regs.read rR = BitVec.ofNat 64 n) →
        (∀ V : Bool → State,
          GB H E C env p si Y (addMem (drvSec p false) (fun a => M a ∨ InRange u n a))
            (pcO (o + 0x28)) (Lx ++ [blk u m]) p.O p.Q (bb - mallocPhysCost (max m 1 + 8))
            (nn - mapCountCost (max m 1 + 8)) (tt - mapByteCost (max m 1 + 8)) (c + n) V →
          GRdDone p s rC rR u n c U' V →
          TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s)) →
        TReach k (fun b => TokStop (s b)) U' (Q810D.TokGoalX H E C env p s)) →
      TReach k (fun b => TokStop (s b)) U (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  have hio := ChachaPolyCt.ioOk k hz.hk
  obtain ⟨hqal, hlo, h48⟩ := g_stk hz
  have hbel : ∀ a, stackBelow p.stackLo p.sp a → DrvScratch p a := fun a h => h
  obtain ⟨hLo, hSc, hCx, hOL, hMF⟩ := glf hz
  have hcl := afterClosed_addMem (afterClosed_drvSec p) M
  have hlo' : p.stackLo.toNat + osslStackNeed ≤ p.sp.toNat := by
    simp only [osslStackNeed, heapStackNeed, drvStackNeed] at hlo ⊢; omega
  refine gmal_call hz.hH hz.hO htl hcl hm hW.xi (fun b => hW.pc b) (fun b => (hW.r b).sp) hqal hlo'
    (by omega) h0 (fun b => (hW.r b).inv) (fun a ha => ?_)
    (fun b a ha => g_scr hz (hW.r b) a (Or.inl ha)) (fun a ha => Or.inl (Or.inr (hbel a ha)))
    (fun b => g_hooks hz (hW.r b)) (fun a ha hs => ?_)
    ⟨by omega, hcred.2.2.2, hcred.1, hcred.2.1, hcred.2.2.1⟩ ?_
  · rcases ha with (⟨x, hx, hq⟩ | h) | h
    · exact Or.inl (inLive_l (hCx x hx a hq))
    · exact Or.inr (hSc a h).1
    · exact Or.inl (inLive_r (hML a h))
  · have hi := hooks_image ha
    rcases hs with (⟨x, hx, hq⟩ | h) | h
    · exact (hLo a (hCx x hx a hq)).2 hi
    · exact (hSc a h).2 hi
    · exact hM a h hi
  intro u U hXU hu0 hpost
  have hfr := (hpost false).fresh
  obtain ⟨hu8, hun, hue⟩ := u_bnd hfr.1 hfr.2.2.2.1
  have hU : ∀ b, GR H E C env p si (Y b) (Lx ++ [blk u m]) p.O p.Q
      (bb - mallocPhysCost (max m 1 + 8)) (nn - mapCountCost (max m 1 + 8))
      (tt - mapByteCost (max m 1 + 8)) c (U b) := fun b =>
    gr_mal hz (hW.r b) (gO0 hz Lx) (hpost b)
  refine hglue u U hXU hu0 hU (fun b => ?_) ?_
  · have hr := hW.r b
    have hl := hz.hH.live env _ _ _ _ _ (W b) hr.inv
    have hL' : ∀ a, InLive (p.L ++ Lx) a → ¬ env.others a ∧ ¬ InImage a := fun a ⟨e, he, ha⟩ =>
      ⟨((hl.2 e he).2 a ha).2.1, ((hl.2 e he).2 a ha).2.2⟩
    obtain ⟨n1, n2, -⟩ := ghcfp_not hz hr.sp hL'
    refine ⟨(hpost b).pc, (hpost b).x0, fun i h1 h2 => (hpost b).keep i h1 h2, fun a ha => ?_,
      (hpost b).pre, hfr.1⟩
    rcases ha with ha | ha
    · exact ((hpost b).mf a (n1 a (inLive_r ha))).2.2
    · exact ((hpost b).mf a (n2 a ha)).2.2
  intro U' hXU' hU' hDone
  -- the block's facts
  have hblk : ∀ a, InRange u m a → InRange (blk u m).1 (blk u m).2 a := fun a ha => by
    unfold blk InRange at *; simp only at *; rw [hue]; omega
  have hbm : blk u m ∈ Lx ++ [blk u m] := List.mem_append_right _ (List.mem_singleton_self _)
  -- the loop's invariant
  let S := addMem (drvSec p false) M
  let J : Nat → Bool → State → Prop := fun d b w =>
    GR H E C env p si (Y b) (Lx ++ [blk u m]) p.O p.Q
      (bb - mallocPhysCost (max m 1 + 8)) (nn - mapCountCost (max m 1 + 8))
      (tt - mapByteCost (max m 1 + 8)) (c + d) w ∧
    readBytes w.mem u d = seg p (s b) c d ∧
    (∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ rC → i ≠ rR → w.regs.read i = (U' b).regs.read i) ∧
    (∀ a, ¬ InRange u n a → ¬ DrvScratch p a → w.mem.read8 a = (U' b).mem.read8 a)
  have hblkF : ∀ b (w : State) d, J d b w → ∀ a, InRange u m a →
      IsRw w.mem a ∧ ¬ env.others a ∧ ¬ InImage a ∧ ¬ InLive p.L a := fun b w d hJ a ha => by
    have hl := hz.hH.live env _ _ _ _ _ w hJ.1.inv
    have h1 := (hl.2 _ (List.mem_append_right _ hbm)).2 a (hblk a ha)
    have h2 := hJ.1.lx _ hbm a (hblk a ha)
    exact ⟨h1.1, h1.2.1, h1.2.2, h2.1⟩
  have hsub : ∀ d r a, d + r ≤ m → InRange (u + BitVec.ofNat 64 d) r a → InRange u m a := by
    intro d r a h ha
    unfold InRange at *
    rw [toNat_add_ofNat _ _ (by omega)] at ha; omega
  refine grd_loop hio htl hcl hc (u := u) (sp0 := p.sp) (lo := p.stackLo) (n := n) (off := p.pos + c)
    (J := J) hqal (by simp only [drvStackNeed] at hlo; omega) (by omega)
    (fun a ha => Or.inl (Or.inr (hbel a ha))) (by omega) ?_ ?_ ?_ ?_ ?_ 0 U' (Nat.zero_le _)
    (xi_mono hXU' ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h, fun a ha => Or.inl ha⟩)
    ⟨fun b => (hU' b).2.1, fun b => (hU' b).1.sp, fun b => by rw [(hU' b).2.2.1, BitVec.add_zero],
      fun b => by rw [(hU' b).2.2.2, Nat.sub_zero], fun b => ⟨(hU' b).1, by simp [readBytes, seg],
        fun _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩⟩
  · -- registers
    intro d b w R' pc' ps hJ hR
    exact ⟨gr_regs hz hJ.1 (gO0 hz _) R' pc' ps, hJ.2.1, fun i h1 h2 h3 h4 => (hR i h1 h2 h3 h4).trans
      (hJ.2.2.1 i h1 h2 h3 h4), hJ.2.2.2⟩
  · -- `read`'s preconditions
    intro d b w hJ hd
    refine ⟨by rw [Nat.add_assoc]; exact gr_stdin hz hJ.1, fun a ha => ?_, fun a ha => ?_⟩
    · exact ⟨(g_scr hz hJ.1 a (Or.inl ha)).1, (g_scr hz hJ.1 a (Or.inl ha)).2.1⟩
    · have hm' := hsub d (n - d) a (by omega) ha
      obtain ⟨f1, f2, f3, -⟩ := hblkF b w d hJ a hm'
      exact ⟨f1, f3, fun hs => f2 (hSc a (hbel a hs)).1⟩
  · -- `read`'s effect
    intro d r b w v hJ hd hr hR
    obtain ⟨hr0, hbytes, hregs, hmem⟩ := hJ
    obtain ⟨e, he, hvos⟩ := hR.os
    have hlen : r ≤ w.os.fs.stdin.length - (p.pos + c + d) := by
      have := congrArg List.length hR.bytes
      rw [readBytes_len, List.length_take, List.length_drop] at this; omega
    have hwin : w.os.fs.stdin = (s b).os.fs.stdin := by rw [hr0.stdin, hz.hY.w.os b]
    have hYin : (Y b).os.fs.stdin = (s b).os.fs.stdin := by rw [hz.hY.w.os b]
    have hF : ∀ a, (InRange (u + BitVec.ofNat 64 d) r a ∨ stackBelow p.stackLo p.sp a) →
        (DrvScratch p a ∨ GLoc p a) ∨
        (InLive (Lx ++ [blk u m]) a ∧ ¬ InLive p.O a) := by
      intro a ha
      rcases ha with ha | ha
      · right
        have hm' := hsub d r a (by omega) ha
        exact ⟨⟨_, hbm, hblk a hm'⟩, fun h => (hblkF b w d ⟨hr0, hbytes, hregs, hmem⟩ a hm').2.2.2
          (hOL a h)⟩
      · left
        exact Or.inl ha
    have hkeep : ∀ a, ¬ InRange (u + BitVec.ofNat 64 d) r a → ¬ DrvScratch p a →
        v.mem.read8 a = w.mem.read8 a := fun a h1 h2 =>
      (hR.mf a (by rintro (h | h); exact h1 h; exact h2 h)).2.2
    obtain ⟨e0, he0, hw0⟩ := hr0.fd0
    rw [hw0] at he; cases he
    refine ⟨gr_step hz hr0 (gO0 hz _) hF hR.mf (fun a => hR.pk a trivial) hR.ek.1
      (by rw [hR.sp, hr0.sp]) (by rw [hvos]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (by rw [hvos]; exact ⟨rfl, rfl, fun fd hfd => by simp [FsState.setFd, hfd]⟩)
      ⟨e0, he0, by rw [hvos]; simp [FsState.setFd]; omega⟩
      (by rw [hYin]; rw [hwin] at hlen; have := hr0.cle; rw [hYin] at this; omega), ?_,
      fun i h1 h2 h3 h4 => ((hR.keep i h1 h2).trans (hregs i h1 h2 h3 h4)), fun a h1 h2 => ?_⟩
    · show readBytes v.mem u (d + r) = seg p (s b) c (d + r)
      rw [readBytes_split, seg, take_drop_split, ← seg, ← hbytes, hR.bytes, hwin, Nat.add_assoc]
      congr 1
      refine readBytes_congr fun j hj => hkeep _ (fun h => ?_) (fun h => ?_)
      · unfold InRange at h
        rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at h; omega
      · have hm' : InRange u m (u + BitVec.ofNat 64 j) := by
          unfold InRange; rw [toNat_add_ofNat _ _ (by omega)]; omega
        exact (hblkF b w d ⟨hr0, hbytes, hregs, hmem⟩ _ hm').2.1 (hSc _ h).1
    · refine (hkeep a (fun h => h1 ?_) h2).trans (hmem a h1 h2)
      have := hsub d r a (by omega) h
      unfold InRange at h ⊢; rw [toNat_add_ofNat _ _ (by omega)] at h; omega
  · -- done
    intro V hXV hpc hsp hxc hJ
    refine hDone V ⟨xi_mono hXV ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h, fun a ha => by
      rcases ha with h | h
      · rcases h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)⟩, hpc, fun b => (hJ b).1⟩ fun b =>
      ⟨(hJ b).2.2.1, hxc b, (hJ b).2.2.2, (hJ b).2.1⟩
  · -- short standard input: `exit(2)`
    intro d V hd hXV hpc hsp hJ _
    refine g_exit2 hz (M := fun a => M a ∨ InRange u d a) (fun a ha => ?_)
      ⟨xi_mono hXV ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h, fun a ha => by
        rcases ha with h | h
        · rcases h with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)⟩, fun b => by rw [hpc b, hE], fun b => (hJ b).1⟩
    rcases ha with h | h
    · exact hM a h
    · exact (hblkF false (V false) d (hJ false) a (by unfold InRange at h ⊢; omega)).2.2.1

end Q850.Gat

end
end

section
section
/-!
# q850 `gather:`: helpers for the four `secret`s (`gr_eq`, `gr_st64`, `gblk_apart`)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New Q850.Seal

namespace Q850.Gat

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {Y : Bool → State} {si nl ad il tl : Nat} {ip : Bool}

theorem gr_eq (hz : GEnv k H E C env p s Y si nl ad il tl ip) {b : Bool}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w w' : State}
    (hr : GR H E C env p si (Y b) Lx O' Q' bb nn tt c w)
    (hO' : ∀ a, InLive O' a → InLive (p.L ++ Lx) a)
    (hm : w'.mem = w.mem) (hos : w'.os = w.os) (htp : w'.tpidrEl0 = w.tpidrEl0) (hsp : w'.sp = w.sp) :
    GR H E C env p si (Y b) Lx O' Q' bb nn tt c w' :=
  gr_step hz hr hO' (F := fun _ => False) (fun _ h => h.elim) (fun a _ => by rw [hm]; exact ⟨rfl, rfl, rfl⟩)
    (fun _ => by rw [hm]; exact ⟨rfl, rfl⟩) htp hsp (by rw [hos]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (by rw [hos]; exact ⟨rfl, rfl, fun _ _ => rfl⟩) (by rw [hos]; exact hr.fd0) hr.cle

/-- A cell `[sp + o, sp + o + 8)` of `main`'s frame: in `GLoc` (for `o + 8 ≤ 0x58` or `o = 0x60`),
store allowed. -/
theorem gcell8 (hz : GEnv k H E C env p s Y si nl ad il tl ip) {b : Bool}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : GR H E C env p si (Y b) Lx O' Q' bb nn tt c w) (o : Nat) (ho : o + 8 ≤ 0x58 ∨ o = 0x60) :
    StoreOk w.mem (p.sp + BitVec.ofNat 64 o) 8 ∧
      ∀ a, InRange (p.sp + BitVec.ofNat 64 o) 8 a → GLoc p a ∧ MainFrame p a := by
  have h48 := g48 hz
  have e1 : (p.sp + BitVec.ofNat 64 o).toNat = p.sp.toNat + o := toNat_add_ofNat _ _ (by omega)
  have hG : ∀ a, InRange (p.sp + BitVec.ofNat 64 o) 8 a → GLoc p a ∧ MainFrame p a := fun a ha => by
    have e3 : (p.sp + 0x60#64).toNat = p.sp.toNat + 0x60 := toNat_add_ofNat _ 0x60 (by omega)
    unfold InRange at ha; rw [e1] at ha
    refine ⟨?_, by unfold MainFrame InRange mainFrameSize; omega⟩
    unfold GLoc InRange; rw [e3]; omega
  refine ⟨storeOk_of_off (gm_rw hz hr o 8 (by omega)) fun i hi => ?_, hG⟩
  exact (g_scr hz hr _ (Or.inr (hG _ (inRange_off _ _ _ hi (by rw [e1]; omega))).2)).2.1

/-- `GR` across a store into a `GLoc` cell. -/
theorem gr_st64 (hz : GEnv k H E C env p s Y si nl ad il tl ip) {b : Bool}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : GR H E C env p si (Y b) Lx O' Q' bb nn tt c w)
    (hO' : ∀ a, InLive O' a → InLive (p.L ++ Lx) a) (o : Nat) (ho : o + 8 ≤ 0x58 ∨ o = 0x60)
    (v pc' : BitVec 64) :
    GR H E C env p si (Y b) Lx O' Q' bb nn tt c
      { w with mem := w.mem.write64 (p.sp + BitVec.ofNat 64 o) v, pc := pc' } := by
  obtain ⟨hst, hcl⟩ := gcell8 hz hr o ho
  have h48 := g48 hz
  have e1 : (p.sp + BitVec.ofNat 64 o).toNat = p.sp.toNat + o := toNat_add_ofNat _ _ (by omega)
  refine gr_step hz hr hO' (F := fun a => InRange (p.sp + BitVec.ofNat 64 o) 8 a)
    (fun a ha => Or.inl (Or.inr (hcl a ha).1)) (fun a ha => ?_)
    (fun a => write64_pv v hst.1 a) rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, fun _ _ => rfl⟩
    hr.fd0 hr.cle
  refine ⟨(write64_pv v hst.1 a).1, (write64_pv v hst.1 a).2, read8_write64_off _ _ _ _ (off_of_ne ?_)⟩
  intro i hi e
  apply ha
  rw [e]; exact inRange_off _ _ _ hi (by rw [e1]; omega)

/-- Live blocks are apart: an earlier block of `Lx` and its last one. -/
theorem gblk_apart (hz : GEnv k H E C env p s Y si nl ad il tl ip) {b : Bool}
    {L1 : Live} {f : BitVec 64 × Nat} {O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat}
    {w : State} (hr : GR H E C env p si (Y b) (L1 ++ [f]) O' Q' bb nn tt c w)
    {e : BitVec 64 × Nat} (he : e ∈ L1) (a : BitVec 64) (ha : InRange e.1 e.2 a) :
    ¬ InRange f.1 f.2 a := by
  have hl := (hz.hH.live env _ _ _ _ _ w hr.inv).1
  rw [List.pairwise_append, List.pairwise_append] at hl
  exact hl.2.1.2.2 e he f (List.mem_singleton_self _) a ha

/-- A body block's byte is off `main`'s frame and the scratch stack. -/
theorem gblk_off (hz : GEnv k H E C env p s Y si nl ad il tl ip) {b : Bool}
    {Lx O' : Live} {Q' : List (BitVec 32)} {bb nn tt c : Nat} {w : State}
    (hr : GR H E C env p si (Y b) Lx O' Q' bb nn tt c w) {e : BitVec 64 × Nat}
    (he : e ∈ Lx) (a : BitVec 64) (ha : InRange e.1 e.2 a) :
    ¬ MainFrame p a ∧ ¬ DrvScratch p a := by
  have h := ((gblk_nf hz hr he).2 a ha).2.1
  exact ⟨fun h' => h ((glf hz).2.2.2.2 a h').1, fun h' => h ((glf hz).2.1 a h').1⟩

end Q850.Gat

end
end

section
section
/-!
# q850 `gather:`: the nonce block `0x10023fc` to `0x1002440` (`g_nonce`; port of SealBP6 `b_nonce_pf`)

```
23fc cmp   x27, #1
2400 csinc x0, x27, xzr, hi        ; max(nl, 1)
2404 bl    OPENSSL_malloc
2408 mov   x24, x27
240c mov   x25, x0
2410 str   x0, [sp, #64]
2414 cbz   x0, 2974                ; exit(3): excluded (malloc returns non-null)
2418 … read loop (x25 cursor, x24 left), short read -> b 296c
```
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New Q850.Seal

namespace Q850.Gat

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {Y : Bool → State} {si nl ad il tl : Nat} {ip : Bool}

theorem gmcN : GMalCode 0x1404 0x3d1c#64 :=
  ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide⟩
theorem grcN : GRLCode 0x1418 25#5 24#5 0xc960#64 0x530#64 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide, by decide,
   by decide, rfl, rfl, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem cost1 (u : BitVec 64) (n : Nat) :
    costP [blk u n] = mallocPhysCost (max n 1 + 8) ∧ costC [blk u n] = mapCountCost (max n 1 + 8) ∧
    costB [blk u n] = mapByteCost (max n 1 + 8) := by
  simp [costP, costC, costB, blk]

/-- The credits of the five blocks, one at a time. -/
theorem gcred_k (hz : GEnv k H E C env p s Y si nl ad il tl ip) :
    mallocPhysCost (max nl 1 + 8) + mallocPhysCost (max ad 1 + 8) + mallocPhysCost (max il 1 + 8) +
      mallocPhysCost (max tl 1 + 8) + (if ip then 0 else mallocPhysCost (max il 1 + 8)) ≤ p.b ∧
    mapCountCost (max nl 1 + 8) + mapCountCost (max ad 1 + 8) + mapCountCost (max il 1 + 8) +
      mapCountCost (max tl 1 + 8) + (if ip then 0 else mapCountCost (max il 1 + 8)) ≤ p.n ∧
    mapByteCost (max nl 1 + 8) + mapByteCost (max ad 1 + 8) + mapByteCost (max il 1 + 8) +
      mapByteCost (max tl 1 + 8) + (if ip then 0 else mapByteCost (max il 1 + 8)) ≤ p.t ∧
    max nl 1 + 8 ≤ p.R ∧ max ad 1 + 8 ≤ p.R ∧ max il 1 + 8 ≤ p.R ∧ max tl 1 + 8 ≤ p.R := by
  obtain ⟨c1, c2, c3, -, c5⟩ := gcred hz 0#64 0#64 0#64 0#64 0#64
  obtain ⟨e1, e2, e3⟩ := costs_GA 0#64 0#64 0#64 0#64 0#64 nl ad il tl ip
  refine ⟨by rw [e1] at c1; omega, by rw [e2] at c2; omega, by rw [e3] at c3; omega,
    c5 (blk 0#64 nl) (by simp [GA]), c5 (blk 0#64 ad) (by simp [GA]), c5 (blk 0#64 il) (by simp [GA]),
    c5 (blk 0#64 tl) (by simp [GA])⟩

/-- **The nonce block**, `0x10023fc` to `0x1002440`. -/
theorem g_nonce (hz : GEnv k H E C env p s Y si nl ad il tl ip)
    (h : ∀ (nb : BitVec 64) (W : Bool → State),
      GB H E C env p si Y (addMem (drvSec p false) (InRange nb nl)) 0x1002440#64 [blk nb nl] p.O p.Q
        (p.b - costP [blk nb nl]) (p.n - costC [blk nb nl]) (p.t - costB [blk nb nl]) nl W →
      (∀ b, (∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 24#5 → i ≠ 25#5 →
          (W b).regs.read i = (Y b).regs.read i) ∧
        (W b).mem.read64 (p.sp + BitVec.ofNat 64 0x40) = nb ∧ BlkOk (W b) nb nl (seg p (s b) 0 nl) ∧
        (∀ a, MainFrame p a → ¬ InRange (p.sp + BitVec.ofNat 64 0x40) 8 a →
          (W b).mem.read8 a = (Y b).mem.read8 a)) →
      TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) Y (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  have hX0 := gxi_Y hz
  have hY := hz.hY
  have h48 := g48 hz
  have hnl : nl < 2 ^ 40 + 1 := by have := hY.bnd.1; unfold maxLen at this; omega
  obtain ⟨cP, cC, cB, cR1, -, -, -⟩ := gcred_k hz
  -- cmp x27, #1
  refine xstepR htl 0x13fc (.addSubImm .W64 .SUBS .xzr (.gpr 27#5) 1#12 false) (fun b => (Y b).regs)
    p.sp (pcO 0x1400) (fun _ => cmp64 (BitVec.ofNat 64 nl) ((1#12 : BitVec 12).zeroExtend 64)) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (gnl 0x13fc (by decide) (by decide) (by decide)) hX0 (fun b => hY.pc b)
    (fun b => by rw [exec_cmpi _ _ _ rfl, hY.x27 b, hY.pc b, ← hY.sp b]; rfl)
    (fun i hi => hX0.low.1 i hi) (fun _ => rfl) ?_
  intro hX1
  -- csinc x0, x27, xzr, hi
  refine xstepR' htl 0x1400 (.condSelect .W64 .CSINC (.gpr 0#5) (.gpr 27#5) .xzr .HI)
    (fun b => (Y b).regs.write 0#5 (BitVec.ofNat 64 (max nl 1))) (pcO 0x1404) rfl (by decide)
    (by decide) (by simp) rfl (fun _ _ => rfl) (gnl 0x1400 (by decide) (by decide) (by decide)) hX1
    (fun _ => rfl)
    (fun b => by
      rw [exec_csincz _ _ _ _ rfl rfl]
      simp only [hY.x27 b, csinc_max nl (by omega)]
      rfl)
    (pubw (R := fun b => (Y b).regs) (fun i hi => hX0.low.1 i hi) 0#5
      (fun _ => BitVec.ofNat 64 (max nl 1)) (fun _ => rfl)) ?_
  intro hX2
  -- the malloc and the read loop
  refine gsec hz (M := fun _ => False) (fun _ h => h.elim) (Lx := []) (fun _ h => h.elim) gmcN grcN
    (by decide) (c := 0) (m := nl) (n := nl)
    ⟨xi_mono hX2 ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h, fun a ha => Or.inl ha⟩,
      fun _ => rfl, fun b => gr_eq hz (gr0 hz b) (gO0 hz []) rfl rfl rfl (hY.sp b).symm⟩
    (fun b => rws _ _ _) (Nat.le_refl _) (by omega)
    ⟨by omega, by omega, by omega, cR1⟩ ?_
  intro u U hXU hu0 hUgr hMD hK
  have hU27 : ∀ b, (U b).regs.read 27#5 = BitVec.ofNat 64 nl := fun b => by
    rw [(hMD b).2.2.1 27#5 (by decide) (by decide)]
    show ((Y b).regs.write 0#5 _).read 27#5 = _
    rw [rwn _ _ (by decide), hY.x27 b]
  have hspU : ∀ b, (U b).sp = p.sp := fun b => (hUgr b).sp
  -- mov x24, x27
  refine xRg htl 0x1408 (.logicalShift .W64 .ORR (.gpr 24#5) .xzr (.gpr 27#5) .LSL 0) 24#5
    (BitVec.ofNat 64 nl) rfl (by decide) (by decide) (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) hXU (fun b => (hMD b).1)
    (fun b => by rw [exec_movx _ _ _ rfl rfl, hU27 b, (hMD b).1]; rfl) ?_
  intro hX3
  -- mov x25, x0
  refine xRg htl 0x140c (.logicalShift .W64 .ORR (.gpr 25#5) .xzr (.gpr 0#5) .LSL 0) 25#5
    u rfl (by decide) (by decide) (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) hX3 (fun _ => rfl)
    (fun b => by
      rw [exec_movx _ _ _ rfl rfl]
      simp only [rwn _ _ (show (0#5 : BitVec 5) ≠ 24#5 by decide), (hMD b).2.1]
      rfl) ?_
  intro hX4
  -- str x0, [sp, #64]
  refine xSg htl 0x1410 (.gpr 0#5) (.Offset .sp 0x40#64) (p.sp + BitVec.ofNat 64 0x40) u rfl
    (by decide) (by decide) (by decide) (by decide) hX4 (fun _ => rfl)
    (fun b => by
      simp only [checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned]
      exact g_sa hz _ (hspU b))
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64]
      show ((U b).sp + _, _) = _
      rw [hspU b])
    (fun b => (gcell8 hz (hUgr b) 0x40 (Or.inl (by omega))).1)
    (fun b => by
      simp only [CpuState.readReg64, show ((0#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      show (((U b).regs.write 24#5 _).write 25#5 u).read 0#5 = u
      rw [rwn _ _ (by decide), rwn _ _ (by decide)]; exact (hMD b).2.1) ?_
  intro hX5
  -- cbz x0, 2974 (not taken)
  refine xstepR' htl 0x1414 (.cbz .W64 false (.gpr 0#5) 0x560#64)
    (fun b => ((U b).regs.write 24#5 (BitVec.ofNat 64 nl)).write 25#5 u) (pcO 0x1418) rfl (by decide)
    (by decide) (by simp) rfl (fun _ _ => rfl) (gnl 0x1414 (by decide) (by decide) (by decide)) hX5
    (fun _ => rfl)
    (fun b => by
      rw [exec_cbz64 _ _ _ rfl]
      have e0 : (((U b).regs.write 24#5 (BitVec.ofNat 64 nl)).write 25#5 u).read 0#5 = u := by
        rw [rwn _ _ (by decide), rwn _ _ (by decide)]; exact (hMD b).2.1
      simp only [e0, hu0, ↓reduceIte]
      rfl)
    (fun i hi => hX5.low.1 i hi) ?_
  intro hX6
  let U' : Bool → State := fun b => { (U b) with
    regs := ((U b).regs.write 24#5 (BitVec.ofNat 64 nl)).write 25#5 u,
    mem := (U b).mem.write64 (p.sp + BitVec.ofNat 64 0x40) u, pc := pcO 0x1418 }
  have hGR6 : ∀ b, GR H E C env p si (Y b) ([] ++ [blk u nl]) p.O p.Q
      (p.b - mallocPhysCost (max nl 1 + 8)) (p.n - mapCountCost (max nl 1 + 8))
      (p.t - mapByteCost (max nl 1 + 8)) 0 (U' b) := fun b =>
    gr_eq hz (gr_st64 hz (hUgr b) (gO0 hz _) 0x40 (Or.inl (by omega)) u (pcO (0x1410 + 4))) (gO0 hz _)
      rfl rfl rfl rfl
  refine treach_congr (U' := U') (fun b => rfl) ?_
  refine hK _ (xi_congr (fun b => rfl) hX6) (fun b => ⟨hGR6 b, rfl, by
      show (((U b).regs.write 24#5 _).write 25#5 u).read 25#5 = u
      rw [rws], by
      show (((U b).regs.write 24#5 _).write 25#5 u).read 24#5 = _
      rw [rwn _ _ (by decide), rws]⟩) ?_
  -- after the loop
  intro V hV hRD
  have e0 : (0 : Nat) + nl = nl := Nat.zero_add nl
  rw [e0] at hV
  obtain ⟨k1, k2, k3⟩ := cost1 u nl
  refine h u V ⟨xi_mono hV.xi ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h, fun a ha => by
      rcases ha with h | h
      · exact Or.inl h
      · rcases h with h | h
        · exact h.elim
        · exact Or.inr h⟩, fun b => (hV.pc b).trans rfl, fun b => by
      rw [k1, k2, k3]; exact hV.r b⟩ fun b => ?_
  have hrV := hV.r b
  have hbm : blk u nl ∈ ([] ++ [blk u nl] : Live) := List.mem_singleton_self _
  obtain ⟨hb48, -⟩ := gblk_nf hz hrV hbm
  have hfr := blk_parts (u := u) (m := nl) (by simpa [blk] using hb48) (hMD b).2.2.2.2.2
  have hoff := gblk_off hz hrV hbm
  -- memory: V against U' (off the buffer and the scratch stack)
  have hVU : ∀ a, (¬ InRange u nl a ∧ ¬ DrvScratch p a) → (V b).mem.read8 a = (U' b).mem.read8 a :=
    fun a ha => (hRD b).2.2.1 a ha.1 ha.2
  have hMFk : ∀ a, MainFrame p a → (V b).mem.read8 a = (U' b).mem.read8 a := fun a hM =>
    hVU a ⟨fun h' => (hoff a (hfr.1 a h')).1 hM, mainFrame_not_scratch hM⟩
  have e40 : (p.sp + BitVec.ofNat 64 0x40).toNat = p.sp.toNat + 0x40 := toNat_add_ofNat _ _ (by omega)
  have hcM : ∀ i, i < 8 → MainFrame p (p.sp + BitVec.ofNat 64 0x40 + BitVec.ofNat 64 i) := fun i hi => by
    unfold MainFrame InRange mainFrameSize
    rw [toNat_add_ofNat _ _ (by rw [e40]; omega), e40]; omega
  refine ⟨fun i h1 h2 h3 h4 => ?_, ?_, ⟨?_, ?_⟩, fun a hM hc => ?_⟩
  · rw [(hRD b).1 i h1 h2 h4 h3]
    show (((U b).regs.write 24#5 _).write 25#5 u).read i = _
    rw [rwn _ _ h4, rwn _ _ h3, (hMD b).2.2.1 i h1 h2]
    show ((Y b).regs.write 0#5 _).read i = _
    rw [rwn _ _ (fun e => by subst e; simp at h1)]
  · rw [read64_congr (P := fun a => MainFrame p a) (fun a ha => hMFk a ha) _ hcM]
    exact read64_write64_same _ _ _
  · rw [← (hMD b).2.2.2.2.1]
    refine readLe_congr fun j hj => ?_
    have hj1 := hfr.2 j hj
    rw [hVU _ ⟨hj1.2, (hoff _ hj1.1).2⟩]
    refine read8_write64_off _ _ _ _ (off_of_ne fun i hi e => ?_)
    exact (hoff _ hj1.1).1 (by rw [e]; exact hcM i hi)
  · have hb := (hRD b).2.2.2
    have hl : (seg p (s b) 0 nl).length = nl := by rw [← hb, readBytes_len]
    rw [hl]; exact hb
  · rw [hMFk a hM]
    show ((U b).mem.write64 (p.sp + BitVec.ofNat 64 0x40) u).read8 a = _
    rw [read8_write64_off _ _ _ _ (off_of_ne fun i hi e => hc (by
      rw [e]; exact inRange_off _ _ _ hi (by rw [e40]; omega)))]
    exact (hMD b).2.2.2.1 a (Or.inr hM)

end Q850.Gat

end
end

section
section
/-!
# q850 `gather:`: the additional data's block `0x1002440` to `0x1002484` (`g_ad`)

```
2440 cmp   x28, #1
2444 csinc x0, x28, xzr, hi        ; max(ad, 1)
2448 bl    OPENSSL_malloc
244c mov   x24, x28
2450 mov   x25, x0
2454 str   x0, [sp, #56]
2458 cbz   x0, 2974
245c … read loop (x25 cursor, x24 left), short read -> b 296c
```
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New Q850.Seal

namespace Q850.Gat

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {Y : Bool → State} {si nl ad il tl : Nat} {ip : Bool}

theorem gmcA : GMalCode 0x1448 0x3cd8#64 :=
  ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide⟩
theorem grcA : GRLCode 0x145c 25#5 24#5 0xc91c#64 0x4ec#64 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide, by decide,
   by decide, rfl, rfl, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem seg_le' (p : DrvArgs) (y : State) (off n : Nat) : (seg p y off n).length ≤ n := by
  unfold seg; exact List.length_take_le _ _

/-- A cell `[sp + o, +8)` (`o + 8 ≤ 0x100`) of `main`'s frame, byte by byte. -/
theorem gcellM (h48 : p.sp.toNat + 0x100 ≤ 2 ^ 48) (o : Nat) (ho : o + 8 ≤ 0x100) (i : Nat) (hi : i < 8) :
    MainFrame p (p.sp + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∧
      ∀ o', o' + 8 ≤ 0x100 → (o + 8 ≤ o' ∨ o' + 8 ≤ o) →
        ¬ InRange (p.sp + BitVec.ofNat 64 o') 8 (p.sp + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  have e1 : (p.sp + BitVec.ofNat 64 o).toNat = p.sp.toNat + o := toNat_add_ofNat _ _ (by omega)
  have e2 : (p.sp + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = p.sp.toNat + o + i := by
    rw [toNat_add_ofNat _ _ (by rw [e1]; omega), e1]
  refine ⟨by unfold MainFrame InRange mainFrameSize; rw [e2]; omega, fun o' h1 h2 => ?_⟩
  have e3 : (p.sp + BitVec.ofNat 64 o').toNat = p.sp.toNat + o' := toNat_add_ofNat _ _ (by omega)
  unfold InRange; rw [e2, e3]; omega

/-- **The additional data's block**, `0x1002440` to `0x1002484`. -/
theorem g_ad (hz : GEnv k H E C env p s Y si nl ad il tl ip) {nb : BitVec 64} {W : Bool → State}
    (hW : GB H E C env p si Y (addMem (drvSec p false) (InRange nb nl)) 0x1002440#64 [blk nb nl] p.O p.Q
      (p.b - costP [blk nb nl]) (p.n - costC [blk nb nl]) (p.t - costB [blk nb nl]) nl W)
    (hW' : ∀ b, (∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 24#5 → i ≠ 25#5 →
          (W b).regs.read i = (Y b).regs.read i) ∧
        (W b).mem.read64 (p.sp + BitVec.ofNat 64 0x40) = nb ∧ BlkOk (W b) nb nl (seg p (s b) 0 nl) ∧
        (∀ a, MainFrame p a → ¬ InRange (p.sp + BitVec.ofNat 64 0x40) 8 a →
          (W b).mem.read8 a = (Y b).mem.read8 a))
    (h : ∀ (ab : BitVec 64) (V : Bool → State),
      GB H E C env p si Y (addMem (addMem (drvSec p false) (InRange nb nl)) (InRange ab ad)) 0x1002484#64
        [blk nb nl, blk ab ad] p.O p.Q (p.b - costP [blk nb nl, blk ab ad])
        (p.n - costC [blk nb nl, blk ab ad]) (p.t - costB [blk nb nl, blk ab ad]) (nl + ad) V →
      (∀ b, (∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 24#5 → i ≠ 25#5 →
          (V b).regs.read i = (Y b).regs.read i) ∧
        (V b).mem.read64 (p.sp + BitVec.ofNat 64 0x40) = nb ∧
        (V b).mem.read64 (p.sp + BitVec.ofNat 64 0x38) = ab ∧
        BlkOk (V b) nb nl (seg p (s b) 0 nl) ∧ BlkOk (V b) ab ad (seg p (s b) nl ad) ∧
        (∀ a, MainFrame p a → ¬ InRange (p.sp + BitVec.ofNat 64 0x40) 8 a →
          ¬ InRange (p.sp + BitVec.ofNat 64 0x38) 8 a → (V b).mem.read8 a = (Y b).mem.read8 a)) →
      TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  have hX0 := hW.xi
  have hY := hz.hY
  have h48 := g48 hz
  have had : ad < 2 ^ 40 + 1 := by have := hY.bnd.2.1; unfold maxLen at this; omega
  obtain ⟨cP, cC, cB, -, cR2, -, -⟩ := gcred_k hz
  obtain ⟨k1, k2, k3⟩ := cost1 nb nl
  have hW28 : ∀ b, (W b).regs.read 28#5 = BitVec.ofNat 64 ad := fun b =>
    ((hW' b).1 28#5 (by decide) (by decide) (by decide) (by decide)).trans (hY.x28 b)
  -- cmp x28, #1
  refine xstepR htl 0x1440 (.addSubImm .W64 .SUBS .xzr (.gpr 28#5) 1#12 false) (fun b => (W b).regs)
    p.sp (pcO 0x1444) (fun _ => cmp64 (BitVec.ofNat 64 ad) ((1#12 : BitVec 12).zeroExtend 64)) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (gnl 0x1440 (by decide) (by decide) (by decide)) hX0 (fun b => hW.pc b)
    (fun b => by rw [exec_cmpi _ _ _ rfl, hW28 b, hW.pc b, ← (hW.r b).sp]; rfl)
    (fun i hi => hX0.low.1 i hi) (fun _ => rfl) ?_
  intro hX1
  -- csinc x0, x28, xzr, hi
  refine xstepR' htl 0x1444 (.condSelect .W64 .CSINC (.gpr 0#5) (.gpr 28#5) .xzr .HI)
    (fun b => (W b).regs.write 0#5 (BitVec.ofNat 64 (max ad 1))) (pcO 0x1448) rfl (by decide)
    (by decide) (by simp) rfl (fun _ _ => rfl) (gnl 0x1444 (by decide) (by decide) (by decide)) hX1
    (fun _ => rfl)
    (fun b => by
      rw [exec_csincz _ _ _ _ rfl rfl]
      simp only [hW28 b, csinc_max ad (by omega)]
      rfl)
    (pubw (R := fun b => (W b).regs) (fun i hi => hX0.low.1 i hi) 0#5
      (fun _ => BitVec.ofNat 64 (max ad 1)) (fun _ => rfl)) ?_
  intro hX2
  -- the malloc and the read loop
  refine gsec hz (M := InRange nb nl) (fun a ha => ((gblk_nf hz (hW.r false) (List.mem_singleton_self _)).2 a
      ((blk_parts0 (by simpa [blk] using (gblk_nf hz (hW.r false) (List.mem_singleton_self _)).1)).1 a ha)).2.2.1)
    (Lx := [blk nb nl]) (fun a ha => ⟨_, List.mem_singleton_self _,
      (blk_parts0 (by simpa [blk] using (gblk_nf hz (hW.r false) (List.mem_singleton_self _)).1)).1 a ha⟩)
    gmcA grcA (by decide) (c := nl) (m := ad) (n := ad)
    ⟨hX2, fun _ => rfl, fun b => gr_eq hz (hW.r b) (gO0 hz _) rfl rfl rfl (hW.r b).sp.symm⟩
    (fun b => rws _ _ _) (Nat.le_refl _) (by omega)
    ⟨by rw [k1]; omega, by rw [k2]; omega, by rw [k3]; omega, cR2⟩ ?_
  intro u U hXU hu0 hUgr hMD hK
  have hU28 : ∀ b, (U b).regs.read 28#5 = BitVec.ofNat 64 ad := fun b => by
    rw [(hMD b).2.2.1 28#5 (by decide) (by decide)]
    show ((W b).regs.write 0#5 _).read 28#5 = _
    rw [rwn _ _ (by decide), hW28 b]
  have hspU : ∀ b, (U b).sp = p.sp := fun b => (hUgr b).sp
  -- mov x24, x28
  refine xRg htl 0x144c (.logicalShift .W64 .ORR (.gpr 24#5) .xzr (.gpr 28#5) .LSL 0) 24#5
    (BitVec.ofNat 64 ad) rfl (by decide) (by decide) (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) hXU (fun b => (hMD b).1)
    (fun b => by rw [exec_movx _ _ _ rfl rfl, hU28 b, (hMD b).1]; rfl) ?_
  intro hX3
  -- mov x25, x0
  refine xRg htl 0x1450 (.logicalShift .W64 .ORR (.gpr 25#5) .xzr (.gpr 0#5) .LSL 0) 25#5
    u rfl (by decide) (by decide) (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) hX3 (fun _ => rfl)
    (fun b => by
      rw [exec_movx _ _ _ rfl rfl]
      simp only [rwn _ _ (show (0#5 : BitVec 5) ≠ 24#5 by decide), (hMD b).2.1]
      rfl) ?_
  intro hX4
  -- str x0, [sp, #56]
  refine xSg htl 0x1454 (.gpr 0#5) (.Offset .sp 0x38#64) (p.sp + BitVec.ofNat 64 0x38) u rfl
    (by decide) (by decide) (by decide) (by decide) hX4 (fun _ => rfl)
    (fun b => by
      simp only [checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned]
      exact g_sa hz _ (hspU b))
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64]
      show ((U b).sp + _, _) = _
      rw [hspU b])
    (fun b => (gcell8 hz (hUgr b) 0x38 (Or.inl (by omega))).1)
    (fun b => by
      simp only [CpuState.readReg64, show ((0#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      show (((U b).regs.write 24#5 _).write 25#5 u).read 0#5 = u
      rw [rwn _ _ (by decide), rwn _ _ (by decide)]; exact (hMD b).2.1) ?_
  intro hX5
  -- cbz x0, 2974 (not taken)
  refine xstepR' htl 0x1458 (.cbz .W64 false (.gpr 0#5) 0x51c#64)
    (fun b => ((U b).regs.write 24#5 (BitVec.ofNat 64 ad)).write 25#5 u) (pcO 0x145c) rfl (by decide)
    (by decide) (by simp) rfl (fun _ _ => rfl) (gnl 0x1458 (by decide) (by decide) (by decide)) hX5
    (fun _ => rfl)
    (fun b => by
      rw [exec_cbz64 _ _ _ rfl]
      have e0 : (((U b).regs.write 24#5 (BitVec.ofNat 64 ad)).write 25#5 u).read 0#5 = u := by
        rw [rwn _ _ (by decide), rwn _ _ (by decide)]; exact (hMD b).2.1
      simp only [e0, hu0, ↓reduceIte]
      rfl)
    (fun i hi => hX5.low.1 i hi) ?_
  intro hX6
  let U' : Bool → State := fun b => { (U b) with
    regs := ((U b).regs.write 24#5 (BitVec.ofNat 64 ad)).write 25#5 u,
    mem := (U b).mem.write64 (p.sp + BitVec.ofNat 64 0x38) u, pc := pcO 0x145c }
  have hGR6 : ∀ b, GR H E C env p si (Y b) ([blk nb nl] ++ [blk u ad]) p.O p.Q
      (p.b - costP [blk nb nl] - mallocPhysCost (max ad 1 + 8))
      (p.n - costC [blk nb nl] - mapCountCost (max ad 1 + 8))
      (p.t - costB [blk nb nl] - mapByteCost (max ad 1 + 8)) nl (U' b) := fun b =>
    gr_eq hz (gr_st64 hz (hUgr b) (gO0 hz _) 0x38 (Or.inl (by omega)) u (pcO (0x1454 + 4))) (gO0 hz _)
      rfl rfl rfl rfl
  refine treach_congr (U' := U') (fun b => rfl) ?_
  refine hK _ (xi_congr (fun b => rfl) hX6) (fun b => ⟨hGR6 b, rfl, by
      show (((U b).regs.write 24#5 _).write 25#5 u).read 25#5 = u
      rw [rws], by
      show (((U b).regs.write 24#5 _).write 25#5 u).read 24#5 = _
      rw [rwn _ _ (by decide), rws]⟩) ?_
  -- after the loop
  intro V hV hRD
  obtain ⟨j1, j2, j3⟩ := cost1 u ad
  have eP : p.b - costP [blk nb nl] - mallocPhysCost (max ad 1 + 8) = p.b - costP [blk nb nl, blk u ad] := by
    rw [k1]; simp only [costP, blk, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  have eC : p.n - costC [blk nb nl] - mapCountCost (max ad 1 + 8) = p.n - costC [blk nb nl, blk u ad] := by
    rw [k2]; simp only [costC, blk, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  have eB : p.t - costB [blk nb nl] - mapByteCost (max ad 1 + 8) = p.t - costB [blk nb nl, blk u ad] := by
    rw [k3]; simp only [costB, blk, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  refine h u V ⟨xi_mono hV.xi ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h, fun a ha => by
      rcases ha with h | h
      · exact Or.inl (Or.inl h)
      · rcases h with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h⟩, fun b => (hV.pc b).trans rfl, fun b => by
      rw [← eP, ← eC, ← eB]; exact hV.r b⟩ fun b => ?_
  have hrV := hV.r b
  have hbm : blk u ad ∈ ([blk nb nl] ++ [blk u ad] : Live) := List.mem_append_right _ (List.mem_singleton_self _)
  have hbn : blk nb nl ∈ ([blk nb nl] ++ [blk u ad] : Live) := List.mem_append_left _ (List.mem_singleton_self _)
  obtain ⟨hb48, -⟩ := gblk_nf hz hrV hbm
  obtain ⟨hn48, -⟩ := gblk_nf hz hrV hbn
  have hfr := blk_parts (u := u) (m := ad) (by simpa [blk] using hb48) (hMD b).2.2.2.2.2
  have hoff := gblk_off hz hrV hbm
  have hoffn := gblk_off hz hrV hbn
  obtain ⟨hr1, hn1, hk1, hm1⟩ := hW' b
  have hVU : ∀ a, (¬ InRange u ad a ∧ ¬ DrvScratch p a) → (V b).mem.read8 a = (U' b).mem.read8 a :=
    fun a ha => (hRD b).2.2.1 a ha.1 ha.2
  have hMFk : ∀ a, MainFrame p a → (V b).mem.read8 a = (U' b).mem.read8 a := fun a hM =>
    hVU a ⟨fun h' => (hoff a (hfr.1 a h')).1 hM, mainFrame_not_scratch hM⟩
  -- U' against W off the new cell (main frame) or in the nonce block
  have hU'W : ∀ a, (MainFrame p a ∧ ¬ InRange (p.sp + BitVec.ofNat 64 0x38) 8 a) ∨ InRange (blk nb nl).1 (blk nb nl).2 a →
      (U' b).mem.read8 a = (W b).mem.read8 a := fun a ha => by
    show ((U b).mem.write64 (p.sp + BitVec.ofNat 64 0x38) u).read8 a = _
    have e38 : (p.sp + BitVec.ofNat 64 0x38).toNat = p.sp.toNat + 0x38 := toNat_add_ofNat _ _ (by omega)
    rcases ha with ⟨hM, hc⟩ | hB
    · rw [read8_write64_off _ _ _ _ (off_of_ne fun i hi e => hc (by
        rw [e]; exact inRange_off _ _ _ hi (by rw [e38]; omega)))]
      exact (hMD b).2.2.2.1 a (Or.inr hM)
    · rw [read8_write64_off _ _ _ _ (off_of_ne fun i hi e => (hoffn a hB).1 (by
        rw [e]; exact (gcellM h48 0x38 (by omega) i hi).1))]
      exact (hMD b).2.2.2.1 a (Or.inl ⟨_, List.mem_singleton_self _, hB⟩)
  refine ⟨fun i h1 h2 h3 h4 => ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, fun a hM hc1 hc2 => ?_⟩
  · rw [(hRD b).1 i h1 h2 h4 h3]
    show (((U b).regs.write 24#5 _).write 25#5 u).read i = _
    rw [rwn _ _ h4, rwn _ _ h3, (hMD b).2.2.1 i h1 h2]
    show ((W b).regs.write 0#5 _).read i = _
    rw [rwn _ _ (fun e => by subst e; simp at h1)]
    exact hr1 i h1 h2 h3 h4
  · rw [read64_congr (P := fun a => MainFrame p a ∧ ¬ InRange (p.sp + BitVec.ofNat 64 0x38) 8 a)
      (fun a ha => (hMFk a ha.1).trans (hU'W a (Or.inl ha))) _
      (fun i hi => ⟨(gcellM h48 0x40 (by omega) i hi).1, (gcellM h48 0x40 (by omega) i hi).2 0x38 (by omega)
        (Or.inr (by omega))⟩)]
    exact hn1
  · rw [read64_congr (P := fun a => MainFrame p a) (fun a ha => hMFk a ha) _
      (fun i hi => (gcellM h48 0x38 (by omega) i hi).1)]
    exact read64_write64_same _ _ _
  · refine blkOk_congr (by simpa [blk] using hn48) (seg_le' _ _ _ _) (fun a ha => ?_) hk1
    have hnb : ¬ InRange u ad a := fun h' =>
      gblk_apart hz hrV (List.mem_singleton_self _) a ha (hfr.1 a h')
    exact (hVU a ⟨hnb, (hoffn a ha).2⟩).trans (hU'W a (Or.inr ha))
  · rw [← (hMD b).2.2.2.2.1]
    refine readLe_congr fun j hj => ?_
    have hj1 := hfr.2 j hj
    rw [hVU _ ⟨hj1.2, (hoff _ hj1.1).2⟩]
    refine read8_write64_off _ _ _ _ (off_of_ne fun i hi e => ?_)
    exact (hoff _ hj1.1).1 (by rw [e]; exact (gcellM h48 0x38 (by omega) i hi).1)
  · have hb := (hRD b).2.2.2
    have hl : (seg p (s b) nl ad).length = ad := by rw [← hb, readBytes_len]
    rw [hl]; exact hb
  · rw [hMFk a hM, hU'W a (Or.inl ⟨hM, hc2⟩)]
    exact hm1 a hM hc1

end Q850.Gat

end
end

section
section
/-!
# q850 `gather:`: the input's block `0x1002484` to `0x10024d0` (`g_in`)

```
2484 cmp   x19, #1
2488 mov   x25, x19                ; il
248c csinc x0, x19, xzr, hi        ; max(il, 1)
2490 mov   x19, x0
2494 bl    OPENSSL_malloc
2498 mov   x24, x0
249c str   x25, [sp, #80]          ; il
24a0 stur  x0, [x29, #-64]         ; ib at sp + 0x60
24a4 cbz   x0, 2974
24a8 … read loop (x24 cursor, x25 left), short read -> b 296c
```
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New Q850.Seal

namespace Q850.Gat

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {Y : Bool → State} {si nl ad il tl : Nat} {ip : Bool}

theorem gmcI : GMalCode 0x1494 0x3c8c#64 :=
  ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide⟩
theorem grcI : GRLCode 0x14a8 24#5 25#5 0xc8d0#64 0x4a0#64 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide, by decide,
   by decide, rfl, rfl, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem cost2 (u v : BitVec 64) (n m : Nat) :
    costP [blk u n, blk v m] = mallocPhysCost (max n 1 + 8) + mallocPhysCost (max m 1 + 8) ∧
    costC [blk u n, blk v m] = mapCountCost (max n 1 + 8) + mapCountCost (max m 1 + 8) ∧
    costB [blk u n, blk v m] = mapByteCost (max n 1 + 8) + mapByteCost (max m 1 + 8) := by
  simp [costP, costC, costB, blk]

theorem cost3 (u v w : BitVec 64) (n m l : Nat) :
    costP [blk u n, blk v m, blk w l] = costP [blk u n, blk v m] + mallocPhysCost (max l 1 + 8) ∧
    costC [blk u n, blk v m, blk w l] = costC [blk u n, blk v m] + mapCountCost (max l 1 + 8) ∧
    costB [blk u n, blk v m, blk w l] = costB [blk u n, blk v m] + mapByteCost (max l 1 + 8) := by
  simp only [costP, costC, costB, blk, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

/-- A store into a cell of `main`'s frame leaves bytes off the cell. -/
theorem gwoff (h48 : p.sp.toNat + 0x100 ≤ 2 ^ 48) (o : Nat) (ho : o + 8 ≤ 0x100) (m : Memory)
    (v a : BitVec 64) (ha : ¬ InRange (p.sp + BitVec.ofNat 64 o) 8 a) :
    (m.write64 (p.sp + BitVec.ofNat 64 o) v).read8 a = m.read8 a := by
  have e1 : (p.sp + BitVec.ofNat 64 o).toNat = p.sp.toNat + o := toNat_add_ofNat _ _ (by omega)
  exact read8_write64_off _ _ _ _ (off_of_ne fun i hi e => ha (by
    rw [e]; exact inRange_off _ _ _ hi (by rw [e1]; omega)))

/-- A byte off `main`'s frame is off each of its cells. -/
theorem gcell_nmf (h48 : p.sp.toNat + 0x100 ≤ 2 ^ 48) (o : Nat) (ho : o + 8 ≤ 0x100) {a : BitVec 64}
    (ha : ¬ MainFrame p a) : ¬ InRange (p.sp + BitVec.ofNat 64 o) 8 a := by
  have e1 : (p.sp + BitVec.ofNat 64 o).toNat = p.sp.toNat + o := toNat_add_ofNat _ _ (by omega)
  intro hin; apply ha
  unfold InRange at hin; rw [e1] at hin
  unfold MainFrame InRange mainFrameSize; omega

/-- `x29` at a body state whose registers are the parsed token's. -/
theorem g29 (hz : GEnv k H E C env p s Y si nl ad il tl ip) (b : Bool) :
    (Y b).regs.read 29#5 = p.sp + 0xa0#64 :=
  (hz.hY.cs b 29#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
    (tokEntry_drvAt hz.he b).2.2.2.2.2.2.2.2.1

/-- **The input's block**, `0x1002484` to `0x10024d0`. -/
theorem g_in (hz : GEnv k H E C env p s Y si nl ad il tl ip) {nb ab : BitVec 64} {W : Bool → State}
    (hW : GB H E C env p si Y (addMem (addMem (drvSec p false) (InRange nb nl)) (InRange ab ad)) 0x1002484#64
      [blk nb nl, blk ab ad] p.O p.Q (p.b - costP [blk nb nl, blk ab ad])
      (p.n - costC [blk nb nl, blk ab ad]) (p.t - costB [blk nb nl, blk ab ad]) (nl + ad) W)
    (hW' : ∀ b, (∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 24#5 → i ≠ 25#5 →
          (W b).regs.read i = (Y b).regs.read i) ∧
        (W b).mem.read64 (p.sp + BitVec.ofNat 64 0x40) = nb ∧
        (W b).mem.read64 (p.sp + BitVec.ofNat 64 0x38) = ab ∧
        BlkOk (W b) nb nl (seg p (s b) 0 nl) ∧ BlkOk (W b) ab ad (seg p (s b) nl ad))
    (h : ∀ (ib : BitVec 64) (V : Bool → State),
      GB H E C env p si Y (addMem (addMem (addMem (drvSec p false) (InRange nb nl)) (InRange ab ad))
          (InRange ib il)) 0x10024d0#64
        [blk nb nl, blk ab ad, blk ib il] p.O p.Q (p.b - costP [blk nb nl, blk ab ad, blk ib il])
        (p.n - costC [blk nb nl, blk ab ad, blk ib il]) (p.t - costB [blk nb nl, blk ab ad, blk ib il])
        (nl + ad + il) V →
      (∀ b, (∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 19#5 → i ≠ 24#5 → i ≠ 25#5 →
          (V b).regs.read i = (Y b).regs.read i) ∧
        (V b).regs.read 19#5 = BitVec.ofNat 64 (max il 1) ∧
        (V b).mem.read64 (p.sp + BitVec.ofNat 64 0x40) = nb ∧
        (V b).mem.read64 (p.sp + BitVec.ofNat 64 0x38) = ab ∧
        (V b).mem.read64 (p.sp + BitVec.ofNat 64 0x50) = BitVec.ofNat 64 il ∧
        (V b).mem.read64 (p.sp + BitVec.ofNat 64 0x60) = ib ∧
        BlkOk (V b) nb nl (seg p (s b) 0 nl) ∧ BlkOk (V b) ab ad (seg p (s b) nl ad) ∧
        BlkOk (V b) ib il (seg p (s b) (nl + ad) il)) →
      TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  have hX0 := hW.xi
  have hY := hz.hY
  have h48 := g48 hz
  have hil : il < 2 ^ 40 + 1 := by have := hY.bnd.2.2.1; unfold maxLen at this; omega
  obtain ⟨cP, cC, cB, -, -, cR3, -⟩ := gcred_k hz
  obtain ⟨k1, k2, k3⟩ := cost2 nb ab nl ad
  have hW19 : ∀ b, (W b).regs.read 19#5 = BitVec.ofNat 64 il := fun b =>
    ((hW' b).1 19#5 (by decide) (by decide) (by decide) (by decide)).trans (hY.x19 b)
  have hW29 : ∀ b, (W b).regs.read 29#5 = p.sp + 0xa0#64 := fun b =>
    ((hW' b).1 29#5 (by decide) (by decide) (by decide) (by decide)).trans (g29 hz b)
  -- cmp x19, #1
  refine xstepR htl 0x1484 (.addSubImm .W64 .SUBS .xzr (.gpr 19#5) 1#12 false) (fun b => (W b).regs)
    p.sp (pcO 0x1488) (fun _ => cmp64 (BitVec.ofNat 64 il) ((1#12 : BitVec 12).zeroExtend 64)) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (gnl 0x1484 (by decide) (by decide) (by decide)) hX0 (fun b => hW.pc b)
    (fun b => by rw [exec_cmpi _ _ _ rfl, hW19 b, hW.pc b, ← (hW.r b).sp]; rfl)
    (fun i hi => hX0.low.1 i hi) (fun _ => rfl) ?_
  intro hX1
  -- mov x25, x19
  refine xRg htl 0x1488 (.logicalShift .W64 .ORR (.gpr 25#5) .xzr (.gpr 19#5) .LSL 0) 25#5
    (BitVec.ofNat 64 il) rfl (by decide) (by decide) (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) hX1 (fun _ => rfl)
    (fun b => by rw [exec_movx _ _ _ rfl rfl]; simp only [hW19 b]; rfl) ?_
  intro hX2
  -- csinc x0, x19, xzr, hi
  refine xRg htl 0x148c (.condSelect .W64 .CSINC (.gpr 0#5) (.gpr 19#5) .xzr .HI) 0#5
    (BitVec.ofNat 64 (max il 1)) rfl (by decide) (by decide) (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) hX2 (fun _ => rfl)
    (fun b => by
      rw [exec_csincz _ _ _ _ rfl rfl]
      have e : ((W b).regs.write 25#5 (BitVec.ofNat 64 il)).read 19#5 = BitVec.ofNat 64 il := by
        rw [rwn _ _ (by decide), hW19 b]
      simp only [e, csinc_max il (by omega)]
      rfl) ?_
  intro hX3
  -- mov x19, x0
  refine xRg htl 0x1490 (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 0#5) .LSL 0) 19#5
    (BitVec.ofNat 64 (max il 1)) rfl (by decide) (by decide) (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) hX3 (fun _ => rfl)
    (fun b => by rw [exec_movx _ _ _ rfl rfl]; simp only [rws]; rfl) ?_
  intro hX4
  let R4 : Bool → RegFile := fun b => ((((W b).regs.write 25#5 (BitVec.ofNat 64 il)).write 0#5
    (BitVec.ofNat 64 (max il 1))).write 19#5 (BitVec.ofNat 64 (max il 1)))
  have hR4 : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i ≠ 19#5 → i ≠ 25#5 →
      (R4 b).read i = (W b).regs.read i := fun b i h1 h3 h4 => by
    show ((((W b).regs.write 25#5 _).write 0#5 _).write 19#5 _).read i = _
    rw [rwn _ _ h3, rwn _ _ (fun e => by subst e; simp at h1), rwn _ _ h4]
  -- the malloc and the read loop
  have hnfn : (nb - 8#64).toNat + (max nl 1 + 8) ≤ 2 ^ 48 := by
    simpa [blk] using (gblk_nf hz (hW.r false) (by simp : blk nb nl ∈ [blk nb nl, blk ab ad])).1
  have hnfa : (ab - 8#64).toNat + (max ad 1 + 8) ≤ 2 ^ 48 := by
    simpa [blk] using (gblk_nf hz (hW.r false) (by simp : blk ab ad ∈ [blk nb nl, blk ab ad])).1
  have hbn := blk_parts0 hnfn
  have hba := blk_parts0 hnfa
  refine gsec hz (M := fun a => InRange nb nl a ∨ InRange ab ad a)
    (fun a ha => by
      rcases ha with ha | ha
      · exact ((gblk_nf hz (hW.r false) (by simp : blk nb nl ∈ [blk nb nl, blk ab ad])).2 a (hbn.1 a ha)).2.2.1
      · exact ((gblk_nf hz (hW.r false) (by simp : blk ab ad ∈ [blk nb nl, blk ab ad])).2 a (hba.1 a ha)).2.2.1)
    (Lx := [blk nb nl, blk ab ad])
    (fun a ha => by
      rcases ha with ha | ha
      · exact ⟨blk nb nl, by simp, hbn.1 a ha⟩
      · exact ⟨blk ab ad, by simp, hba.1 a ha⟩)
    gmcI grcI (by decide) (c := nl + ad) (m := il) (n := il)
    ⟨xi_mono hX4 ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h, fun a ha => by
        rcases ha with (h | h) | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)⟩,
      fun _ => rfl, fun b => gr_eq hz (hW.r b) (gO0 hz _) rfl rfl rfl (hW.r b).sp.symm⟩
    (fun b => by
      show ((((W b).regs.write 25#5 _).write 0#5 _).write 19#5 _).read 0#5 = _
      rw [rwn _ _ (by decide), rws]) (Nat.le_refl _) (by omega)
    ⟨by rw [k1]; omega, by rw [k2]; omega, by rw [k3]; omega, cR3⟩ ?_
  intro u U hXU hu0 hUgr hMD hK
  have hUr : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (U b).regs.read i = (R4 b).read i :=
    fun b i h1 h2 => (hMD b).2.2.1 i h1 h2
  have hU25 : ∀ b, (U b).regs.read 25#5 = BitVec.ofNat 64 il := fun b => by
    rw [hUr b 25#5 (by decide) (by decide)]
    show ((((W b).regs.write 25#5 _).write 0#5 _).write 19#5 _).read 25#5 = _
    rw [rwn _ _ (by decide), rwn _ _ (by decide), rws]
  have hU29 : ∀ b, (U b).regs.read 29#5 = p.sp + 0xa0#64 := fun b => by
    rw [hUr b 29#5 (by decide) (by decide), hR4 b 29#5 (by decide) (by decide) (by decide), hW29 b]
  have hspU : ∀ b, (U b).sp = p.sp := fun b => (hUgr b).sp
  -- mov x24, x0
  refine xRg htl 0x1498 (.logicalShift .W64 .ORR (.gpr 24#5) .xzr (.gpr 0#5) .LSL 0) 24#5
    u rfl (by decide) (by decide) (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) hXU (fun b => (hMD b).1)
    (fun b => by rw [exec_movx _ _ _ rfl rfl, (hMD b).2.1, (hMD b).1]; rfl) ?_
  intro hX5
  -- str x25, [sp, #80]
  refine xSg htl 0x149c (.gpr 25#5) (.Offset .sp 0x50#64) (p.sp + BitVec.ofNat 64 0x50)
    (BitVec.ofNat 64 il) rfl (by decide) (by decide) (by decide) (by decide) hX5 (fun _ => rfl)
    (fun b => by
      simp only [checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned]
      exact g_sa hz _ (hspU b))
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64]
      show ((U b).sp + _, _) = _
      rw [hspU b])
    (fun b => (gcell8 hz (hUgr b) 0x50 (Or.inl (by omega))).1)
    (fun b => by
      simp only [CpuState.readReg64, show ((25#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      show ((U b).regs.write 24#5 u).read 25#5 = _
      rw [rwn _ _ (by decide)]; exact hU25 b) ?_
  intro hX6
  have hG6 : ∀ b, GR H E C env p si (Y b) ([blk nb nl, blk ab ad] ++ [blk u il]) p.O p.Q
      (p.b - costP [blk nb nl, blk ab ad] - mallocPhysCost (max il 1 + 8))
      (p.n - costC [blk nb nl, blk ab ad] - mapCountCost (max il 1 + 8))
      (p.t - costB [blk nb nl, blk ab ad] - mapByteCost (max il 1 + 8)) (nl + ad)
      { (U b) with
        mem := (U b).mem.write64 (p.sp + BitVec.ofNat 64 0x50) (BitVec.ofNat 64 il),
        pc := pcO (0x149c + 4) } := fun b =>
    gr_st64 hz (hUgr b) (gO0 hz _) 0x50 (Or.inl (by omega)) _ _
  -- stur x0, [x29, #-64]
  refine xSg htl 0x14a0 (.gpr 0#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffc0#64)
    (p.sp + BitVec.ofNat 64 0x60) u rfl (by decide) (by decide) (by decide) (by decide) hX6 (fun _ => rfl)
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((29#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      show (((U b).regs.write 24#5 u).read 29#5 + _, _) = _
      rw [rwn _ _ (by decide), hU29 b, BitVec.add_assoc]; rfl)
    (fun b => (gcell8 hz (hG6 b) 0x60 (Or.inr rfl)).1)
    (fun b => by
      simp only [CpuState.readReg64, show ((0#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      show ((U b).regs.write 24#5 u).read 0#5 = u
      rw [rwn _ _ (by decide)]; exact (hMD b).2.1) ?_
  intro hX7
  -- cbz x0, 2974 (not taken)
  refine xstepR' htl 0x14a4 (.cbz .W64 false (.gpr 0#5) 0x4d0#64)
    (fun b => (U b).regs.write 24#5 u) (pcO 0x14a8) rfl (by decide)
    (by decide) (by simp) rfl (fun _ _ => rfl) (gnl 0x14a4 (by decide) (by decide) (by decide)) hX7
    (fun _ => rfl)
    (fun b => by
      rw [exec_cbz64 _ _ _ rfl]
      have e0 : ((U b).regs.write 24#5 u).read 0#5 = u := by
        rw [rwn _ _ (by decide)]; exact (hMD b).2.1
      simp only [e0, hu0, ↓reduceIte]
      rfl)
    (fun i hi => hX7.low.1 i hi) ?_
  intro hX8
  let U' : Bool → State := fun b => { (U b) with
    regs := (U b).regs.write 24#5 u,
    mem := ((U b).mem.write64 (p.sp + BitVec.ofNat 64 0x50) (BitVec.ofNat 64 il)).write64
      (p.sp + BitVec.ofNat 64 0x60) u, pc := pcO 0x14a8 }
  have hGR8 : ∀ b, GR H E C env p si (Y b) ([blk nb nl, blk ab ad] ++ [blk u il]) p.O p.Q
      (p.b - costP [blk nb nl, blk ab ad] - mallocPhysCost (max il 1 + 8))
      (p.n - costC [blk nb nl, blk ab ad] - mapCountCost (max il 1 + 8))
      (p.t - costB [blk nb nl, blk ab ad] - mapByteCost (max il 1 + 8)) (nl + ad) (U' b) := fun b =>
    gr_eq hz (gr_st64 hz (hG6 b) (gO0 hz _) 0x60 (Or.inr rfl) u (pcO (0x14a0 + 4))) (gO0 hz _)
      rfl rfl rfl rfl
  refine treach_congr (U' := U') (fun b => rfl) ?_
  refine hK _ (xi_congr (fun b => rfl) hX8) (fun b => ⟨hGR8 b, rfl, by
      show ((U b).regs.write 24#5 u).read 24#5 = u
      rw [rws], by
      show ((U b).regs.write 24#5 u).read 25#5 = _
      rw [rwn _ _ (by decide), hU25 b]⟩) ?_
  -- after the loop
  intro V hV hRD
  obtain ⟨j1, j2, j3⟩ := cost3 nb ab u nl ad il
  have eP : p.b - costP [blk nb nl, blk ab ad] - mallocPhysCost (max il 1 + 8) =
      p.b - costP [blk nb nl, blk ab ad, blk u il] := by rw [j1]; omega
  have eC : p.n - costC [blk nb nl, blk ab ad] - mapCountCost (max il 1 + 8) =
      p.n - costC [blk nb nl, blk ab ad, blk u il] := by rw [j2]; omega
  have eB : p.t - costB [blk nb nl, blk ab ad] - mapByteCost (max il 1 + 8) =
      p.t - costB [blk nb nl, blk ab ad, blk u il] := by rw [j3]; omega
  refine h u V ⟨xi_mono hV.xi ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h, fun a ha => by
      rcases ha with h | ((h | h) | h)
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h⟩, fun b => (hV.pc b).trans rfl, fun b => by
      rw [← eP, ← eC, ← eB]; exact hV.r b⟩ fun b => ?_
  have hrV := hV.r b
  have hbm : blk u il ∈ ([blk nb nl, blk ab ad] ++ [blk u il] : Live) := by simp
  obtain ⟨hb48, -⟩ := gblk_nf hz hrV hbm
  have hfr := blk_parts (u := u) (m := il) (by simpa [blk] using hb48) (hMD b).2.2.2.2.2
  have hoff := gblk_off hz hrV hbm
  obtain ⟨hr1, hn1, ha1, hkn, hka⟩ := hW' b
  have hVU : ∀ a, ¬ InRange u il a → ¬ DrvScratch p a → (V b).mem.read8 a = (U' b).mem.read8 a :=
    fun a h1 h2 => (hRD b).2.2.1 a h1 h2
  have hMFk : ∀ a, MainFrame p a → (V b).mem.read8 a = (U' b).mem.read8 a := fun a hM =>
    hVU a (fun h' => (hoff a (hfr.1 a h')).1 hM) (mainFrame_not_scratch hM)
  have hU'U : ∀ a, ¬ InRange (p.sp + BitVec.ofNat 64 0x50) 8 a →
      ¬ InRange (p.sp + BitVec.ofNat 64 0x60) 8 a → (U' b).mem.read8 a = (U b).mem.read8 a :=
    fun a h5 h6 => (gwoff h48 0x60 (by omega) _ _ _ h6).trans (gwoff h48 0x50 (by omega) _ _ _ h5)
  have hnmf : ∀ a, ¬ MainFrame p a → (U' b).mem.read8 a = (U b).mem.read8 a := fun a ha =>
    hU'U a (gcell_nmf h48 0x50 (by omega) ha) (gcell_nmf h48 0x60 (by omega) ha)
  have hUW : ∀ a, (InLive [blk nb nl, blk ab ad] a ∨ MainFrame p a) →
      (U b).mem.read8 a = (W b).mem.read8 a := fun a ha => (hMD b).2.2.2.1 a ha
  -- a cell below 0x50 of main's frame
  have hlow : ∀ o, o + 8 ≤ 0x50 → (V b).mem.read64 (p.sp + BitVec.ofNat 64 o) =
      (W b).mem.read64 (p.sp + BitVec.ofNat 64 o) := fun o ho =>
    read64_congr (P := fun a => MainFrame p a ∧ ¬ InRange (p.sp + BitVec.ofNat 64 0x50) 8 a ∧
        ¬ InRange (p.sp + BitVec.ofNat 64 0x60) 8 a)
      (fun a ha => (hMFk a ha.1).trans ((hU'U a ha.2.1 ha.2.2).trans (hUW a (Or.inr ha.1)))) _
      (fun i hi => ⟨(gcellM h48 o (by omega) i hi).1, (gcellM h48 o (by omega) i hi).2 0x50 (by omega)
        (by omega), (gcellM h48 o (by omega) i hi).2 0x60 (by omega) (by omega)⟩)
  -- an old block
  have hold : ∀ e ∈ ([blk nb nl, blk ab ad] : Live), ∀ a, InRange e.1 e.2 a →
      (V b).mem.read8 a = (W b).mem.read8 a := fun e he a ha => by
    have heo := gblk_off hz hrV (List.mem_append_left _ he) a ha
    rw [hVU a (fun h' => gblk_apart hz hrV he a ha (hfr.1 a h')) heo.2, hnmf a heo.1]
    exact hUW a (Or.inl ⟨e, he, ha⟩)
  refine ⟨fun i h1 h2 h3 h4 h5 => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩⟩
  · rw [(hRD b).1 i h1 h2 h4 h5]
    show ((U b).regs.write 24#5 u).read i = _
    rw [rwn _ _ h4, hUr b i h1 h2, hR4 b i h1 h3 h5]
    exact hr1 i h1 h2 h4 h5
  · rw [(hRD b).1 19#5 (by decide) (by decide) (by decide) (by decide)]
    show ((U b).regs.write 24#5 u).read 19#5 = _
    rw [rwn _ _ (by decide), hUr b 19#5 (by decide) (by decide)]
    show ((((W b).regs.write 25#5 _).write 0#5 _).write 19#5 _).read 19#5 = _
    rw [rws]
  · rw [hlow 0x40 (by omega)]; exact hn1
  · rw [hlow 0x38 (by omega)]; exact ha1
  · rw [read64_congr (P := fun a => MainFrame p a ∧ ¬ InRange (p.sp + BitVec.ofNat 64 0x60) 8 a)
      (m := (U b).mem.write64 (p.sp + BitVec.ofNat 64 0x50) (BitVec.ofNat 64 il))
      (fun a ha => (hMFk a ha.1).trans (gwoff h48 0x60 (by omega) _ _ _ ha.2)) _
      (fun i hi => ⟨(gcellM h48 0x50 (by omega) i hi).1, (gcellM h48 0x50 (by omega) i hi).2 0x60 (by omega)
        (by omega)⟩)]
    exact read64_write64_same _ _ _
  · rw [read64_congr (P := fun a => MainFrame p a) (fun a ha => hMFk a ha) _
      (fun i hi => (gcellM h48 0x60 (by omega) i hi).1)]
    exact read64_write64_same _ _ _
  · exact blkOk_congr hnfn (seg_le' _ _ _ _)
      (fun a ha => hold _ (by simp) a ha) hkn
  · exact blkOk_congr hnfa (seg_le' _ _ _ _)
      (fun a ha => hold _ (by simp) a ha) hka
  · rw [← (hMD b).2.2.2.2.1]
    refine readLe_congr fun j hj => ?_
    have hj1 := hfr.2 j hj
    have heo := hoff _ hj1.1
    rw [hVU _ hj1.2 heo.2, hnmf _ heo.1]
  · have hb := (hRD b).2.2.2
    have hl : (seg p (s b) (nl + ad) il).length = il := by rw [← hb, readBytes_len]
    rw [hl]; exact hb

end Q850.Gat

end
end

section
section
/-!
# q850 `gather:`: the tag's block `0x10024d0` to `0x1002514` (`g_tag`)

```
24d0 cmp   x23, #1
24d4 mov   x25, x23                ; tl
24d8 csinc x0, x23, xzr, hi        ; max(tl, 1)
24dc bl    OPENSSL_malloc
24e0 mov   x24, x0
24e4 str   x0, [sp, #72]           ; tb
24e8 cbz   x0, 2974
24ec … read loop (x24 cursor, x25 left), short read -> b 296c
```
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New Q850.Seal

namespace Q850.Gat

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {Y : Bool → State} {si nl ad il tl : Nat} {ip : Bool}

theorem gmcT : GMalCode 0x14dc 0x3c44#64 :=
  ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide⟩
theorem grcT : GRLCode 0x14ec 24#5 25#5 0xc88c#64 0x45c#64 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide, by decide,
   by decide, rfl, rfl, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem cost4 (u v w x : BitVec 64) (n m l t : Nat) :
    costP [blk u n, blk v m, blk w l, blk x t] = costP [blk u n, blk v m, blk w l] + mallocPhysCost (max t 1 + 8) ∧
    costC [blk u n, blk v m, blk w l, blk x t] = costC [blk u n, blk v m, blk w l] + mapCountCost (max t 1 + 8) ∧
    costB [blk u n, blk v m, blk w l, blk x t] = costB [blk u n, blk v m, blk w l] + mapByteCost (max t 1 + 8) := by
  simp only [costP, costC, costB, blk, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

/-- **The tag's block**, `0x10024d0` to `0x1002514`. -/
theorem g_tag (hz : GEnv k H E C env p s Y si nl ad il tl ip) {nb ab ib : BitVec 64} {W : Bool → State}
    (hW : GB H E C env p si Y (addMem (addMem (addMem (drvSec p false) (InRange nb nl)) (InRange ab ad))
          (InRange ib il)) 0x10024d0#64
        [blk nb nl, blk ab ad, blk ib il] p.O p.Q (p.b - costP [blk nb nl, blk ab ad, blk ib il])
        (p.n - costC [blk nb nl, blk ab ad, blk ib il]) (p.t - costB [blk nb nl, blk ab ad, blk ib il])
        (nl + ad + il) W)
    (hW' : ∀ b, (∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 19#5 → i ≠ 24#5 → i ≠ 25#5 →
          (W b).regs.read i = (Y b).regs.read i) ∧
        (W b).regs.read 19#5 = BitVec.ofNat 64 (max il 1) ∧
        (W b).mem.read64 (p.sp + BitVec.ofNat 64 0x40) = nb ∧
        (W b).mem.read64 (p.sp + BitVec.ofNat 64 0x38) = ab ∧
        (W b).mem.read64 (p.sp + BitVec.ofNat 64 0x50) = BitVec.ofNat 64 il ∧
        (W b).mem.read64 (p.sp + BitVec.ofNat 64 0x60) = ib ∧
        BlkOk (W b) nb nl (seg p (s b) 0 nl) ∧ BlkOk (W b) ab ad (seg p (s b) nl ad) ∧
        BlkOk (W b) ib il (seg p (s b) (nl + ad) il))
    (h : ∀ (tb : BitVec 64) (V : Bool → State),
      GB H E C env p si Y (GS4 p nb ab ib tb nl ad il tl) 0x1002514#64
        [blk nb nl, blk ab ad, blk ib il, blk tb tl] p.O p.Q
        (p.b - costP [blk nb nl, blk ab ad, blk ib il, blk tb tl])
        (p.n - costC [blk nb nl, blk ab ad, blk ib il, blk tb tl])
        (p.t - costB [blk nb nl, blk ab ad, blk ib il, blk tb tl]) (nl + ad + il + tl) V →
      (∀ b, (∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 19#5 → i ≠ 24#5 → i ≠ 25#5 →
          (V b).regs.read i = (Y b).regs.read i) ∧
        (V b).regs.read 19#5 = BitVec.ofNat 64 (max il 1) ∧
        (V b).mem.read64 (p.sp + BitVec.ofNat 64 0x40) = nb ∧
        (V b).mem.read64 (p.sp + BitVec.ofNat 64 0x38) = ab ∧
        (V b).mem.read64 (p.sp + BitVec.ofNat 64 0x48) = tb ∧
        (V b).mem.read64 (p.sp + BitVec.ofNat 64 0x50) = BitVec.ofNat 64 il ∧
        (V b).mem.read64 (p.sp + BitVec.ofNat 64 0x60) = ib ∧
        BlkOk (V b) nb nl (seg p (s b) 0 nl) ∧ BlkOk (V b) ab ad (seg p (s b) nl ad) ∧
        BlkOk (V b) ib il (seg p (s b) (nl + ad) il) ∧
        BlkOk (V b) tb tl (seg p (s b) (nl + ad + il) tl)) →
      TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  have hX0 := hW.xi
  have hY := hz.hY
  have h48 := g48 hz
  have htl' : tl < 2 ^ 40 + 1 := by have := hY.bnd.2.2.2; unfold maxLen at this; omega
  obtain ⟨cP, cC, cB, -, -, -, cR4⟩ := gcred_k hz
  obtain ⟨k1, k2, k3⟩ := cost3 nb ab ib nl ad il
  obtain ⟨k1', k2', k3'⟩ := cost2 nb ab nl ad
  have hW23 : ∀ b, (W b).regs.read 23#5 = BitVec.ofNat 64 tl := fun b =>
    ((hW' b).1 23#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hY.x23 b)
  -- cmp x23, #1
  refine xstepR htl 0x14d0 (.addSubImm .W64 .SUBS .xzr (.gpr 23#5) 1#12 false) (fun b => (W b).regs)
    p.sp (pcO 0x14d4) (fun _ => cmp64 (BitVec.ofNat 64 tl) ((1#12 : BitVec 12).zeroExtend 64)) rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (gnl 0x14d0 (by decide) (by decide) (by decide)) hX0 (fun b => hW.pc b)
    (fun b => by rw [exec_cmpi _ _ _ rfl, hW23 b, hW.pc b, ← (hW.r b).sp]; rfl)
    (fun i hi => hX0.low.1 i hi) (fun _ => rfl) ?_
  intro hX1
  -- mov x25, x23
  refine xRg htl 0x14d4 (.logicalShift .W64 .ORR (.gpr 25#5) .xzr (.gpr 23#5) .LSL 0) 25#5
    (BitVec.ofNat 64 tl) rfl (by decide) (by decide) (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) hX1 (fun _ => rfl)
    (fun b => by rw [exec_movx _ _ _ rfl rfl]; simp only [hW23 b]; rfl) ?_
  intro hX2
  -- csinc x0, x23, xzr, hi
  refine xRg htl 0x14d8 (.condSelect .W64 .CSINC (.gpr 0#5) (.gpr 23#5) .xzr .HI) 0#5
    (BitVec.ofNat 64 (max tl 1)) rfl (by decide) (by decide) (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) hX2 (fun _ => rfl)
    (fun b => by
      rw [exec_csincz _ _ _ _ rfl rfl]
      have e : ((W b).regs.write 25#5 (BitVec.ofNat 64 tl)).read 23#5 = BitVec.ofNat 64 tl := by
        rw [rwn _ _ (by decide), hW23 b]
      simp only [e, csinc_max tl (by omega)]
      rfl) ?_
  intro hX3
  let R3 : Bool → RegFile := fun b => (((W b).regs.write 25#5 (BitVec.ofNat 64 tl)).write 0#5
    (BitVec.ofNat 64 (max tl 1)))
  have hR3 : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i ≠ 25#5 →
      (R3 b).read i = (W b).regs.read i := fun b i h1 h4 => by
    show (((W b).regs.write 25#5 _).write 0#5 _).read i = _
    rw [rwn _ _ (fun e => by subst e; simp at h1), rwn _ _ h4]
  -- the malloc and the read loop
  have hm3 : ∀ x : BitVec 64 × Nat, x = blk nb nl ∨ x = blk ab ad ∨ x = blk ib il →
      x ∈ ([blk nb nl, blk ab ad, blk ib il] : Live) := fun x hx => by
    rcases hx with e | e | e <;> simp [e]
  have hnfn : (nb - 8#64).toNat + (max nl 1 + 8) ≤ 2 ^ 48 := by
    simpa [blk] using (gblk_nf hz (hW.r false) (hm3 _ (Or.inl rfl))).1
  have hnfa : (ab - 8#64).toNat + (max ad 1 + 8) ≤ 2 ^ 48 := by
    simpa [blk] using (gblk_nf hz (hW.r false) (hm3 _ (Or.inr (Or.inl rfl)))).1
  have hnfi : (ib - 8#64).toNat + (max il 1 + 8) ≤ 2 ^ 48 := by
    simpa [blk] using (gblk_nf hz (hW.r false) (hm3 _ (Or.inr (Or.inr rfl)))).1
  have hbn := blk_parts0 hnfn
  have hba := blk_parts0 hnfa
  have hbi := blk_parts0 hnfi
  refine gsec hz (M := fun a => (InRange nb nl a ∨ InRange ab ad a) ∨ InRange ib il a)
    (fun a ha => by
      rcases ha with (ha | ha) | ha
      · exact ((gblk_nf hz (hW.r false) (hm3 _ (Or.inl rfl))).2 a (hbn.1 a ha)).2.2.1
      · exact ((gblk_nf hz (hW.r false) (hm3 _ (Or.inr (Or.inl rfl)))).2 a (hba.1 a ha)).2.2.1
      · exact ((gblk_nf hz (hW.r false) (hm3 _ (Or.inr (Or.inr rfl)))).2 a (hbi.1 a ha)).2.2.1)
    (Lx := [blk nb nl, blk ab ad, blk ib il])
    (fun a ha => by
      rcases ha with (ha | ha) | ha
      · exact ⟨blk nb nl, hm3 _ (Or.inl rfl), hbn.1 a ha⟩
      · exact ⟨blk ab ad, hm3 _ (Or.inr (Or.inl rfl)), hba.1 a ha⟩
      · exact ⟨blk ib il, hm3 _ (Or.inr (Or.inr rfl)), hbi.1 a ha⟩)
    gmcT grcT (by decide) (c := nl + ad + il) (m := tl) (n := tl)
    ⟨xi_mono hX3 ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h, fun a ha => by
        rcases ha with ((h | h) | h) | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (Or.inl h))
        · exact Or.inr (Or.inl (Or.inr h))
        · exact Or.inr (Or.inr h)⟩,
      fun _ => rfl, fun b => gr_eq hz (hW.r b) (gO0 hz _) rfl rfl rfl (hW.r b).sp.symm⟩
    (fun b => by
      show (((W b).regs.write 25#5 _).write 0#5 _).read 0#5 = _
      rw [rws]) (Nat.le_refl _) (by omega)
    ⟨by rw [k1, k1']; omega, by rw [k2, k2']; omega, by rw [k3, k3']; omega, cR4⟩ ?_
  intro u U hXU hu0 hUgr hMD hK
  have hUr : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (U b).regs.read i = (R3 b).read i :=
    fun b i h1 h2 => (hMD b).2.2.1 i h1 h2
  have hU25 : ∀ b, (U b).regs.read 25#5 = BitVec.ofNat 64 tl := fun b => by
    rw [hUr b 25#5 (by decide) (by decide)]
    show (((W b).regs.write 25#5 _).write 0#5 _).read 25#5 = _
    rw [rwn _ _ (by decide), rws]
  have hspU : ∀ b, (U b).sp = p.sp := fun b => (hUgr b).sp
  -- mov x24, x0
  refine xRg htl 0x14e0 (.logicalShift .W64 .ORR (.gpr 24#5) .xzr (.gpr 0#5) .LSL 0) 24#5
    u rfl (by decide) (by decide) (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) hXU (fun b => (hMD b).1)
    (fun b => by rw [exec_movx _ _ _ rfl rfl, (hMD b).2.1, (hMD b).1]; rfl) ?_
  intro hX5
  -- str x0, [sp, #72]
  refine xSg htl 0x14e4 (.gpr 0#5) (.Offset .sp 0x48#64) (p.sp + BitVec.ofNat 64 0x48)
    u rfl (by decide) (by decide) (by decide) (by decide) hX5 (fun _ => rfl)
    (fun b => by
      simp only [checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned]
      exact g_sa hz _ (hspU b))
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64]
      show ((U b).sp + _, _) = _
      rw [hspU b])
    (fun b => (gcell8 hz (hUgr b) 0x48 (Or.inl (by omega))).1)
    (fun b => by
      simp only [CpuState.readReg64, show ((0#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      show ((U b).regs.write 24#5 u).read 0#5 = u
      rw [rwn _ _ (by decide)]; exact (hMD b).2.1) ?_
  intro hX6
  -- cbz x0, 2974 (not taken)
  refine xstepR' htl 0x14e8 (.cbz .W64 false (.gpr 0#5) 0x48c#64)
    (fun b => (U b).regs.write 24#5 u) (pcO 0x14ec) rfl (by decide)
    (by decide) (by simp) rfl (fun _ _ => rfl) (gnl 0x14e8 (by decide) (by decide) (by decide)) hX6
    (fun _ => rfl)
    (fun b => by
      rw [exec_cbz64 _ _ _ rfl]
      have e0 : ((U b).regs.write 24#5 u).read 0#5 = u := by
        rw [rwn _ _ (by decide)]; exact (hMD b).2.1
      simp only [e0, hu0, ↓reduceIte]
      rfl)
    (fun i hi => hX6.low.1 i hi) ?_
  intro hX8
  let U' : Bool → State := fun b => { (U b) with
    regs := (U b).regs.write 24#5 u,
    mem := (U b).mem.write64 (p.sp + BitVec.ofNat 64 0x48) u, pc := pcO 0x14ec }
  have hGR8 : ∀ b, GR H E C env p si (Y b) ([blk nb nl, blk ab ad, blk ib il] ++ [blk u tl]) p.O p.Q
      (p.b - costP [blk nb nl, blk ab ad, blk ib il] - mallocPhysCost (max tl 1 + 8))
      (p.n - costC [blk nb nl, blk ab ad, blk ib il] - mapCountCost (max tl 1 + 8))
      (p.t - costB [blk nb nl, blk ab ad, blk ib il] - mapByteCost (max tl 1 + 8)) (nl + ad + il)
      (U' b) := fun b =>
    gr_eq hz (gr_st64 hz (hUgr b) (gO0 hz _) 0x48 (Or.inl (by omega)) u (pcO (0x14e4 + 4))) (gO0 hz _)
      rfl rfl rfl rfl
  refine treach_congr (U' := U') (fun b => rfl) ?_
  refine hK _ (xi_congr (fun b => rfl) hX8) (fun b => ⟨hGR8 b, rfl, by
      show ((U b).regs.write 24#5 u).read 24#5 = u
      rw [rws], by
      show ((U b).regs.write 24#5 u).read 25#5 = _
      rw [rwn _ _ (by decide), hU25 b]⟩) ?_
  -- after the loop
  intro V hV hRD
  obtain ⟨j1, j2, j3⟩ := cost4 nb ab ib u nl ad il tl
  have eP : p.b - costP [blk nb nl, blk ab ad, blk ib il] - mallocPhysCost (max tl 1 + 8) =
      p.b - costP [blk nb nl, blk ab ad, blk ib il, blk u tl] := by rw [j1]; omega
  have eC : p.n - costC [blk nb nl, blk ab ad, blk ib il] - mapCountCost (max tl 1 + 8) =
      p.n - costC [blk nb nl, blk ab ad, blk ib il, blk u tl] := by rw [j2]; omega
  have eB : p.t - costB [blk nb nl, blk ab ad, blk ib il] - mapByteCost (max tl 1 + 8) =
      p.t - costB [blk nb nl, blk ab ad, blk ib il, blk u tl] := by rw [j3]; omega
  refine h u V ⟨xi_mono hV.xi ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h, fun a ha => by
      rcases ha with h | (((h | h) | h) | h)
      · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h⟩, fun b => (hV.pc b).trans rfl, fun b => by
      rw [← eP, ← eC, ← eB]; exact hV.r b⟩ fun b => ?_
  have hrV := hV.r b
  have hbm : blk u tl ∈ ([blk nb nl, blk ab ad, blk ib il] ++ [blk u tl] : Live) := by simp
  obtain ⟨hb48, -⟩ := gblk_nf hz hrV hbm
  have hfr := blk_parts (u := u) (m := tl) (by simpa [blk] using hb48) (hMD b).2.2.2.2.2
  have hoff := gblk_off hz hrV hbm
  obtain ⟨hr1, hr19, hn1, ha1, hl1, hi1, hkn, hka, hki⟩ := hW' b
  have hVU : ∀ a, ¬ InRange u tl a → ¬ DrvScratch p a → (V b).mem.read8 a = (U' b).mem.read8 a :=
    fun a h1 h2 => (hRD b).2.2.1 a h1 h2
  have hMFk : ∀ a, MainFrame p a → (V b).mem.read8 a = (U' b).mem.read8 a := fun a hM =>
    hVU a (fun h' => (hoff a (hfr.1 a h')).1 hM) (mainFrame_not_scratch hM)
  have hnmf : ∀ a, ¬ MainFrame p a → (U' b).mem.read8 a = (U b).mem.read8 a := fun a ha =>
    gwoff h48 0x48 (by omega) _ _ _ (gcell_nmf h48 0x48 (by omega) ha)
  have hUW : ∀ a, (InLive [blk nb nl, blk ab ad, blk ib il] a ∨ MainFrame p a) →
      (U b).mem.read8 a = (W b).mem.read8 a := fun a ha => (hMD b).2.2.2.1 a ha
  -- a cell of main's frame off 0x48
  have hcell : ∀ o, o + 8 ≤ 0x100 → (o + 8 ≤ 0x48 ∨ 0x50 ≤ o) →
      (V b).mem.read64 (p.sp + BitVec.ofNat 64 o) = (W b).mem.read64 (p.sp + BitVec.ofNat 64 o) :=
    fun o ho ho' =>
    read64_congr (P := fun a => MainFrame p a ∧ ¬ InRange (p.sp + BitVec.ofNat 64 0x48) 8 a)
      (fun a ha => (hMFk a ha.1).trans ((gwoff h48 0x48 (by omega) _ _ _ ha.2).trans (hUW a (Or.inr ha.1)))) _
      (fun i hi => ⟨(gcellM h48 o ho i hi).1, (gcellM h48 o ho i hi).2 0x48 (by omega) (by omega)⟩)
  -- an old block
  have hold : ∀ e ∈ ([blk nb nl, blk ab ad, blk ib il] : Live), ∀ a, InRange e.1 e.2 a →
      (V b).mem.read8 a = (W b).mem.read8 a := fun e he a ha => by
    have heo := gblk_off hz hrV (List.mem_append_left _ he) a ha
    rw [hVU a (fun h' => gblk_apart hz hrV he a ha (hfr.1 a h')) heo.2, hnmf a heo.1]
    exact hUW a (Or.inl ⟨e, he, ha⟩)
  refine ⟨fun i h1 h2 h3 h4 h5 => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩⟩
  · rw [(hRD b).1 i h1 h2 h4 h5]
    show ((U b).regs.write 24#5 u).read i = _
    rw [rwn _ _ h4, hUr b i h1 h2, hR3 b i h1 h5]
    exact hr1 i h1 h2 h3 h4 h5
  · rw [(hRD b).1 19#5 (by decide) (by decide) (by decide) (by decide)]
    show ((U b).regs.write 24#5 u).read 19#5 = _
    rw [rwn _ _ (by decide), hUr b 19#5 (by decide) (by decide), hR3 b 19#5 (by decide) (by decide)]
    exact hr19
  · rw [hcell 0x40 (by omega) (by omega)]; exact hn1
  · rw [hcell 0x38 (by omega) (by omega)]; exact ha1
  · rw [read64_congr (P := fun a => MainFrame p a) (fun a ha => hMFk a ha) _
      (fun i hi => (gcellM h48 0x48 (by omega) i hi).1)]
    exact read64_write64_same _ _ _
  · rw [hcell 0x50 (by omega) (by omega)]; exact hl1
  · rw [hcell 0x60 (by omega) (by omega)]; exact hi1
  · exact blkOk_congr hnfn (seg_le' _ _ _ _) (fun a ha => hold _ (hm3 _ (Or.inl rfl)) a ha) hkn
  · exact blkOk_congr hnfa (seg_le' _ _ _ _) (fun a ha => hold _ (hm3 _ (Or.inr (Or.inl rfl))) a ha) hka
  · exact blkOk_congr hnfi (seg_le' _ _ _ _) (fun a ha => hold _ (hm3 _ (Or.inr (Or.inr rfl))) a ha) hki
  · rw [← (hMD b).2.2.2.2.1]
    refine readLe_congr fun j hj => ?_
    have hj1 := hfr.2 j hj
    have heo := hoff _ hj1.1
    rw [hVU _ hj1.2 heo.2, hnmf _ heo.1]
  · have hb := (hRD b).2.2.2
    have hl : (seg p (s b) (nl + ad + il) tl).length = tl := by rw [← hb, readBytes_len]
    rw [hl]; exact hb

end Q850.Gat

end
end

section
section
/-!
# q850 `gather:`: the out block `0x1002514` to `0x1002530` (`g_outb`)

```
2514 ldur  x25, [x29, #-64]        ; ib
2518 ldur  w8, [x29, #-72]         ; !ip
251c cbz   w8, 2530
2520 mov   x0, x19                 ; max(il, 1)
2524 bl    OPENSSL_malloc
2528 mov   x25, x0
252c cbz   x0, 2974
```

`gmal`: a plain `OPENSSL_malloc` call on `GB` (the prologue of `gsec`).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New Q850.Seal

namespace Q850.Gat

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {Y : Bool → State} {si nl ad il tl : Nat} {ip : Bool}

/-- **A plain `OPENSSL_malloc(max m 1)`** on `GB`. -/
theorem gmal (hz : GEnv k H E C env p s Y si nl ad il tl ip)
    {M : BitVec 64 → Prop} (hM : ∀ a, M a → ¬ InImage a)
    {Lx : Live} (hML : ∀ a, M a → InLive Lx a)
    {obl : Nat} {offm : BitVec 64} (hm : GMalCode obl offm)
    {bb nn tt c m : Nat} {W : Bool → State}
    (hW : GB H E C env p si Y (addMem (drvSec p false) M) (pcO obl) Lx p.O p.Q bb nn tt c W)
    (h0 : ∀ b, (W b).regs.read 0#5 = BitVec.ofNat 64 (max m 1))
    (hm60 : m < 2 ^ 60)
    (hcred : mallocPhysCost (max m 1 + 8) ≤ bb ∧ mapCountCost (max m 1 + 8) ≤ nn ∧
      mapByteCost (max m 1 + 8) ≤ tt ∧ max m 1 + 8 ≤ p.R)
    (h : ∀ (u : BitVec 64) (U : Bool → State), XI (addMem (drvSec p false) M) U → u ≠ 0#64 →
      (∀ b, GR H E C env p si (Y b) (Lx ++ [blk u m]) p.O p.Q
          (bb - mallocPhysCost (max m 1 + 8)) (nn - mapCountCost (max m 1 + 8))
          (tt - mapByteCost (max m 1 + 8)) c (U b)) →
      GMalDone p Lx obl m u W U →
      TReach k (fun b => TokStop (s b)) U (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  obtain ⟨hqal, hlo, h48⟩ := g_stk hz
  have hbel : ∀ a, stackBelow p.stackLo p.sp a → DrvScratch p a := fun a h => h
  obtain ⟨hLo, hSc, hCx, hOL, hMF⟩ := glf hz
  have hcl := afterClosed_addMem (afterClosed_drvSec p) M
  have hlo' : p.stackLo.toNat + osslStackNeed ≤ p.sp.toNat := by
    simp only [osslStackNeed, heapStackNeed, drvStackNeed] at hlo ⊢; omega
  refine gmal_call hz.hH hz.hO htl hcl hm hW.xi (fun b => hW.pc b) (fun b => (hW.r b).sp) hqal hlo'
    (by omega) h0 (fun b => (hW.r b).inv) (fun a ha => ?_)
    (fun b a ha => g_scr hz (hW.r b) a (Or.inl ha)) (fun a ha => Or.inl (Or.inr (hbel a ha)))
    (fun b => g_hooks hz (hW.r b)) (fun a ha hs => ?_)
    ⟨by omega, hcred.2.2.2, hcred.1, hcred.2.1, hcred.2.2.1⟩ ?_
  · rcases ha with (⟨x, hx, hq⟩ | h) | h
    · exact Or.inl (inLive_l (hCx x hx a hq))
    · exact Or.inr (hSc a h).1
    · exact Or.inl (inLive_r (hML a h))
  · have hi := hooks_image ha
    rcases hs with (⟨x, hx, hq⟩ | h) | h
    · exact (hLo a (hCx x hx a hq)).2 hi
    · exact (hSc a h).2 hi
    · exact hM a h hi
  intro u U hXU hu0 hpost
  have hfr := (hpost false).fresh
  have hU : ∀ b, GR H E C env p si (Y b) (Lx ++ [blk u m]) p.O p.Q
      (bb - mallocPhysCost (max m 1 + 8)) (nn - mapCountCost (max m 1 + 8))
      (tt - mapByteCost (max m 1 + 8)) c (U b) := fun b =>
    gr_mal hz (hW.r b) (gO0 hz Lx) (hpost b)
  refine h u U hXU hu0 hU (fun b => ?_)
  have hr := hW.r b
  have hl := hz.hH.live env _ _ _ _ _ (W b) hr.inv
  have hL' : ∀ a, InLive (p.L ++ Lx) a → ¬ env.others a ∧ ¬ InImage a := fun a ⟨e, he, ha⟩ =>
    ⟨((hl.2 e he).2 a ha).2.1, ((hl.2 e he).2 a ha).2.2⟩
  obtain ⟨n1, n2, -⟩ := ghcfp_not hz hr.sp hL'
  refine ⟨(hpost b).pc, (hpost b).x0, fun i h1 h2 => (hpost b).keep i h1 h2, fun a ha => ?_,
    (hpost b).pre, hfr.1⟩
  rcases ha with ha | ha
  · exact ((hpost b).mf a (n1 a (inLive_r ha))).2.2
  · exact ((hpost b).mf a (n2 a ha)).2.2

theorem blkOk_mem {w w' : State} {u : BitVec 64} {m : Nat} {bs : Bytes} (h : w'.mem = w.mem)
    (hk : BlkOk w u m bs) : BlkOk w' u m bs := by
  obtain ⟨h1, h2⟩ := hk
  exact ⟨by rw [h]; exact h1, by rw [h]; exact h2⟩

/-- **The out block**, `0x1002514` to `0x1002530`, onto `G5`. -/
theorem g_outb (hz : GEnv k H E C env p s Y si nl ad il tl ip) {nb ab ib tb : BitVec 64} {W : Bool → State}
    (hW : GB H E C env p si Y (GS4 p nb ab ib tb nl ad il tl) 0x1002514#64
        [blk nb nl, blk ab ad, blk ib il, blk tb tl] p.O p.Q
        (p.b - costP [blk nb nl, blk ab ad, blk ib il, blk tb tl])
        (p.n - costC [blk nb nl, blk ab ad, blk ib il, blk tb tl])
        (p.t - costB [blk nb nl, blk ab ad, blk ib il, blk tb tl]) (nl + ad + il + tl) W)
    (hW' : ∀ b, (∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 19#5 → i ≠ 24#5 → i ≠ 25#5 →
          (W b).regs.read i = (Y b).regs.read i) ∧
        (W b).regs.read 19#5 = BitVec.ofNat 64 (max il 1) ∧
        (W b).mem.read64 (p.sp + BitVec.ofNat 64 0x40) = nb ∧
        (W b).mem.read64 (p.sp + BitVec.ofNat 64 0x38) = ab ∧
        (W b).mem.read64 (p.sp + BitVec.ofNat 64 0x48) = tb ∧
        (W b).mem.read64 (p.sp + BitVec.ofNat 64 0x50) = BitVec.ofNat 64 il ∧
        (W b).mem.read64 (p.sp + BitVec.ofNat 64 0x60) = ib ∧
        BlkOk (W b) nb nl (seg p (s b) 0 nl) ∧ BlkOk (W b) ab ad (seg p (s b) nl ad) ∧
        BlkOk (W b) ib il (seg p (s b) (nl + ad) il) ∧
        BlkOk (W b) tb tl (seg p (s b) (nl + ad + il) tl))
    (h : ∀ ob W, G5 H E C env p s Y si nl ad il tl ip nb ab ib tb ob W →
      TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  have hX0 := hW.xi
  have hY := hz.hY
  have h48 := g48 hz
  have hil : il < 2 ^ 40 + 1 := by have := hY.bnd.2.2.1; unfold maxLen at this; omega
  have hW29 : ∀ b, (W b).regs.read 29#5 = p.sp + 0xa0#64 := fun b =>
    ((hW' b).1 29#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (g29 hz b)
  -- ldur x25, [x29, #-64]
  refine xLg htl 0x1514 .W64 .X64 25#5 (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffc0#64)
    (p.sp + 0x60#64) ib rfl (by decide) (by decide) (by decide) (by decide) rfl hX0 (fun b => hW.pc b)
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((29#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      rw [hW29 b, BitVec.add_assoc]; rfl)
    (fun b => canRead_rw (gm_rw hz (hW.r b) 0x60 8 (by omega)))
    (fun b => by simp only [ldVal, Mem.readSized]; exact (hW' b).2.2.2.2.2.2.1) ?_
  intro hX1
  -- ldur w8, [x29, #-72]
  refine xLg htl 0x1518 .W32 .W32 8#5 (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffb8#64)
    (p.sp + 0x58#64) (if ip then 0#64 else 1#64) rfl (by decide) (by decide) (by decide) (by decide) rfl
    hX1 (fun _ => rfl)
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((29#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      show (((W b).regs.write 25#5 ib).read 29#5 + _, _) = _
      rw [rwn _ _ (by decide), hW29 b, BitVec.add_assoc]; rfl)
    (fun b => canRead_rw (gm_rw hz (hW.r b) 0x58 4 (by omega)))
    (fun b => ld32ip ip (g_ipf hz (w := W b) (hW.r b))) ?_
  intro hX2
  let R2 : Bool → RegFile := fun b => ((W b).regs.write 25#5 ib).write 8#5 (if ip then 0#64 else 1#64)
  have hR2 : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i ≠ 25#5 → (R2 b).read i = (W b).regs.read i :=
    fun b i h1 h2 => by
      show (((W b).regs.write 25#5 _).write 8#5 _).read i = _
      rw [rwn _ _ (fun e => by subst e; simp at h1), rwn _ _ h2]
  have hYr : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 19#5 → i ≠ 24#5 → i ≠ 25#5 →
      (R2 b).read i = (Y b).regs.read i := fun b i h1 h2 h3 h4 h5 =>
    (hR2 b i h1 h5).trans ((hW' b).1 i h1 h2 h3 h4 h5)
  have hfix : ∀ b (i : BitVec 5), (i = 20#5 ∨ i = 21#5 ∨ i = 22#5 ∨ i = 29#5) →
      (R2 b).read i = (Y b).regs.read i := fun b i hi => by
    rcases hi with rfl | rfl | rfl | rfl <;>
      exact hYr b _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have hcells : ∀ (m : Bool → Memory), (∀ b a, MainFrame p a → (m b).read8 a = (W b).mem.read8 a) →
      ∀ b o, o + 8 ≤ 0x100 → (m b).read64 (p.sp + BitVec.ofNat 64 o) = (W b).mem.read64 (p.sp + BitVec.ofNat 64 o) :=
    fun m hm b o ho => read64_congr (P := fun a => MainFrame p a) (fun a ha => hm b a ha) _
      (fun i hi => (gcellM h48 o ho i hi).1)
  obtain ⟨cP, cC, cB, -, -, cR3, -⟩ := gcred_k hz
  cases ip
  · -- not in place: cbz not taken, malloc the out block
    refine xstepR' htl 0x151c (.cbz .W32 false (.gpr 8#5) 0x14#64) R2 (pcO 0x1520) rfl (by decide)
      (by decide) (by simp) rfl (fun _ _ => rfl) (gnl 0x151c (by decide) (by decide) (by decide)) hX2
      (fun _ => rfl)
      (fun b => by
        rw [exec_cbz32, rdW32 _ _ rfl]; dsimp only
        rw [rws]; rfl)
      (fun i hi => hX2.low.1 i hi) ?_
    intro hX3
    -- mov x0, x19
    refine xRg htl 0x1520 (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 19#5) .LSL 0) 0#5
      (BitVec.ofNat 64 (max il 1)) rfl (by decide) (by decide) (by decide) (by decide) (by simp) rfl
      (fun _ _ => rfl) hX3 (fun _ => rfl)
      (fun b => by
        rw [exec_movx _ _ _ rfl rfl]
        have e : (R2 b).read 19#5 = BitVec.ofNat 64 (max il 1) :=
          (hR2 b 19#5 (by decide) (by decide)).trans (hW' b).2.1
        simp only [e]; rfl) ?_
    intro hX4
    simp only [Bool.false_eq_true, if_false, Nat.add_zero] at cP cC cB
    -- bl OPENSSL_malloc
    have hm4 : ∀ x : BitVec 64 × Nat, x = blk nb nl ∨ x = blk ab ad ∨ x = blk ib il ∨ x = blk tb tl →
        x ∈ ([blk nb nl, blk ab ad, blk ib il, blk tb tl] : Live) := fun x hx => by
      rcases hx with e | e | e | e <;> simp [e]
    have hpt : ∀ (v : BitVec 64) (n : Nat), blk v n ∈ ([blk nb nl, blk ab ad, blk ib il, blk tb tl] : Live) →
        ∀ a, InRange v n a → InRange (blk v n).1 (blk v n).2 a ∧ ¬ InImage a := fun v n hv a ha => by
      have hb := blk_parts0 (by simpa [blk] using (gblk_nf hz (hW.r false) hv).1)
      exact ⟨hb.1 a ha, ((gblk_nf hz (hW.r false) hv).2 a (hb.1 a ha)).2.2.1⟩
    obtain ⟨k1, k2, k3⟩ := cost4 nb ab ib tb nl ad il tl
    obtain ⟨k1', k2', k3'⟩ := cost3 nb ab ib nl ad il
    obtain ⟨k1'', k2'', k3''⟩ := cost2 nb ab nl ad
    refine gmal hz (M := fun a => ((InRange nb nl a ∨ InRange ab ad a) ∨ InRange ib il a) ∨ InRange tb tl a)
      (fun a ha => by
        rcases ha with ((ha | ha) | ha) | ha
        · exact (hpt _ _ (hm4 _ (Or.inl rfl)) a ha).2
        · exact (hpt _ _ (hm4 _ (Or.inr (Or.inl rfl))) a ha).2
        · exact (hpt _ _ (hm4 _ (Or.inr (Or.inr (Or.inl rfl)))) a ha).2
        · exact (hpt _ _ (hm4 _ (Or.inr (Or.inr (Or.inr rfl)))) a ha).2)
      (Lx := [blk nb nl, blk ab ad, blk ib il, blk tb tl])
      (fun a ha => by
        rcases ha with ((ha | ha) | ha) | ha
        · exact ⟨_, hm4 _ (Or.inl rfl), (hpt _ _ (hm4 _ (Or.inl rfl)) a ha).1⟩
        · exact ⟨_, hm4 _ (Or.inr (Or.inl rfl)), (hpt _ _ (hm4 _ (Or.inr (Or.inl rfl))) a ha).1⟩
        · exact ⟨_, hm4 _ (Or.inr (Or.inr (Or.inl rfl))),
            (hpt _ _ (hm4 _ (Or.inr (Or.inr (Or.inl rfl)))) a ha).1⟩
        · exact ⟨_, hm4 _ (Or.inr (Or.inr (Or.inr rfl))),
            (hpt _ _ (hm4 _ (Or.inr (Or.inr (Or.inr rfl)))) a ha).1⟩)
      (m := il) (⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide⟩ :
        GMalCode 0x1524 0x3bfc#64)
      ⟨xi_mono hX4 ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h, fun a ha => by
          rcases ha with ((((h | h) | h) | h) | h)
          · exact Or.inl h
          · exact Or.inr (Or.inl (Or.inl (Or.inl h)))
          · exact Or.inr (Or.inl (Or.inl (Or.inr h)))
          · exact Or.inr (Or.inl (Or.inr h))
          · exact Or.inr (Or.inr h)⟩,
        fun _ => rfl, fun b => gr_eq hz (hW.r b) (gO0 hz _) rfl rfl rfl rfl⟩
      (fun b => rws _ _ _) (by omega)
      ⟨by rw [k1, k1', k1'']; omega, by rw [k2, k2', k2'']; omega, by rw [k3, k3', k3'']; omega, cR3⟩ ?_
    intro u U hXU hu0 hUgr hMD
    -- mov x25, x0
    refine xRg htl 0x1528 (.logicalShift .W64 .ORR (.gpr 25#5) .xzr (.gpr 0#5) .LSL 0) 25#5
      u rfl (by decide) (by decide) (by decide) (by decide) (by simp) rfl
      (fun _ _ => rfl) hXU (fun b => (hMD b).1)
      (fun b => by rw [exec_movx _ _ _ rfl rfl, (hMD b).2.1, (hMD b).1]; rfl) ?_
    intro hX5
    -- cbz x0, 2974 (not taken)
    refine xstepR' htl 0x152c (.cbz .W64 false (.gpr 0#5) 0x448#64)
      (fun b => (U b).regs.write 25#5 u) (pcO 0x1530) rfl (by decide)
      (by decide) (by simp) rfl (fun _ _ => rfl) (gnl 0x152c (by decide) (by decide) (by decide)) hX5
      (fun _ => rfl)
      (fun b => by
        rw [exec_cbz64 _ _ _ rfl]
        have e0 : ((U b).regs.write 25#5 u).read 0#5 = u := by
          rw [rwn _ _ (by decide)]; exact (hMD b).2.1
        simp only [e0, hu0, ↓reduceIte]
        rfl)
      (fun i hi => hX5.low.1 i hi) ?_
    intro hX6
    have hUr : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 25#5 →
        ((U b).regs.write 25#5 u).read i = (R2 b).read i := fun b i h1 h2 h3 => by
      rw [rwn _ _ h3, (hMD b).2.2.1 i h1 h2]
      exact rwn _ _ (fun e => by subst e; simp at h1)
    have hUm : ∀ b a, (InLive [blk nb nl, blk ab ad, blk ib il, blk tb tl] a ∨ MainFrame p a) →
        (U b).mem.read8 a = (W b).mem.read8 a := fun b a ha => (hMD b).2.2.2.1 a ha
    have hUY : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 19#5 → i ≠ 24#5 → i ≠ 25#5 →
        ((U b).regs.write 25#5 u).read i = (Y b).regs.read i := fun b i h1 h2 h3 h4 h5 =>
      (hUr b i h1 h2 h5).trans (hYr b i h1 h2 h3 h4 h5)
    obtain ⟨j1, j2, j3⟩ := gcost [blk nb nl, blk ab ad, blk ib il, blk tb tl] u il
    refine h u _ ⟨⟨xi_mono hX6 ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h, fun a ha => by
        rcases ha with h | (((h | h) | h) | h)
        · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
        · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inr h)
        · exact Or.inr h⟩, fun _ => rfl, fun b => ?_⟩,
      fun b i hi => (hUr b i (by rcases hi with rfl | rfl | rfl | rfl <;> decide)
        (by rcases hi with rfl | rfl | rfl | rfl <;> decide)
        (by rcases hi with rfl | rfl | rfl | rfl <;> decide)).trans (hfix b i hi),
      fun b => (hUY b 26#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hY.x26 b),
      fun b => (hUY b 23#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hY.x23 b),
      fun b => (hUY b 27#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hY.x27 b),
      fun b => (hUY b 28#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hY.x28 b),
      fun b => rws _ _ _,
      fun b => ((hcells (fun b => (U b).mem) (fun b a ha => hUm b a (Or.inr ha)) b 0x40 (by omega)).trans
        (hW' b).2.2.1),
      fun b => ((hcells (fun b => (U b).mem) (fun b a ha => hUm b a (Or.inr ha)) b 0x38 (by omega)).trans
        (hW' b).2.2.2.1),
      fun b => ((hcells (fun b => (U b).mem) (fun b a ha => hUm b a (Or.inr ha)) b 0x48 (by omega)).trans
        (hW' b).2.2.2.2.1),
      fun b => ((hcells (fun b => (U b).mem) (fun b a ha => hUm b a (Or.inr ha)) b 0x50 (by omega)).trans
        (hW' b).2.2.2.2.2.1),
      fun b => ((hcells (fun b => (U b).mem) (fun b a ha => hUm b a (Or.inr ha)) b 0x60 (by omega)).trans
        (hW' b).2.2.2.2.2.2.1),
      fun b => blkOk_congr (by simpa [blk] using (gblk_nf hz (hW.r false) (hm4 _ (Or.inl rfl))).1)
        (seg_le' _ _ _ _) (fun a ha => hUm b a (Or.inl ⟨_, hm4 _ (Or.inl rfl), ha⟩)) (hW' b).2.2.2.2.2.2.2.1,
      fun b => blkOk_congr (by simpa [blk] using (gblk_nf hz (hW.r false) (hm4 _ (Or.inr (Or.inl rfl)))).1)
        (seg_le' _ _ _ _) (fun a ha => hUm b a (Or.inl ⟨_, hm4 _ (Or.inr (Or.inl rfl)), ha⟩))
        (hW' b).2.2.2.2.2.2.2.2.1,
      fun b => blkOk_congr (by simpa [blk] using
          (gblk_nf hz (hW.r false) (hm4 _ (Or.inr (Or.inr (Or.inl rfl))))).1)
        (seg_le' _ _ _ _) (fun a ha => hUm b a (Or.inl ⟨_, hm4 _ (Or.inr (Or.inr (Or.inl rfl))), ha⟩))
        (hW' b).2.2.2.2.2.2.2.2.2.1,
      fun b => blkOk_congr (by simpa [blk] using
          (gblk_nf hz (hW.r false) (hm4 _ (Or.inr (Or.inr (Or.inr rfl))))).1)
        (seg_le' _ _ _ _) (fun a ha => hUm b a (Or.inl ⟨_, hm4 _ (Or.inr (Or.inr (Or.inr rfl))), ha⟩))
        (hW' b).2.2.2.2.2.2.2.2.2.2,
      fun _ b => (hMD b).2.2.2.2.1,
      fun e => absurd e (by decide)⟩
    show GR H E C env p si (Y b) ([blk nb nl, blk ab ad, blk ib il, blk tb tl] ++ [blk u il]) p.O p.Q
      (p.b - costP ([blk nb nl, blk ab ad, blk ib il, blk tb tl] ++ [blk u il]))
      (p.n - costC ([blk nb nl, blk ab ad, blk ib il, blk tb tl] ++ [blk u il]))
      (p.t - costB ([blk nb nl, blk ab ad, blk ib il, blk tb tl] ++ [blk u il])) (nl + ad + il + tl) _
    rw [j1, j2, j3, ← Nat.sub_sub, ← Nat.sub_sub, ← Nat.sub_sub]
    exact gr_eq hz (hUgr b) (gO0 hz _) rfl rfl rfl rfl
  · -- in place: cbz taken
    refine xstepR' htl 0x151c (.cbz .W32 false (.gpr 8#5) 0x14#64) R2 (pcO 0x1530) rfl (by decide)
      (by decide) (by simp) rfl (fun _ _ => rfl) (gnl 0x151c (by decide) (by decide) (by decide)) hX2
      (fun _ => rfl)
      (fun b => by
        rw [exec_cbz32, rdW32 _ _ rfl]; dsimp only
        rw [rws]; rfl)
      (fun i hi => hX2.low.1 i hi) ?_
    intro hX3
    have hm4 : ∀ x : BitVec 64 × Nat, x = blk nb nl ∨ x = blk ab ad ∨ x = blk ib il ∨ x = blk tb tl →
        x ∈ ([blk nb nl, blk ab ad, blk ib il, blk tb tl] : Live) := fun x hx => by
      rcases hx with e | e | e | e <;> simp [e]
    have eGA : GA nb ab ib tb ib nl ad il tl true = [blk nb nl, blk ab ad, blk ib il, blk tb tl] := by
      simp [GA]
    refine h ib _ ⟨⟨hX3, fun _ => rfl, fun b => ?_⟩,
      fun b i hi => hfix b i hi,
      fun b => (hYr b 26#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hY.x26 b),
      fun b => (hYr b 23#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hY.x23 b),
      fun b => (hYr b 27#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hY.x27 b),
      fun b => (hYr b 28#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hY.x28 b),
      fun b => by
        show (((W b).regs.write 25#5 ib).write 8#5 _).read 25#5 = ib
        rw [rwn _ _ (by decide), rws],
      fun b => (hW' b).2.2.1, fun b => (hW' b).2.2.2.1, fun b => (hW' b).2.2.2.2.1,
      fun b => (hW' b).2.2.2.2.2.1, fun b => (hW' b).2.2.2.2.2.2.1,
      fun b => blkOk_mem (w := W b) rfl (hW' b).2.2.2.2.2.2.2.1, fun b => blkOk_mem (w := W b) rfl (hW' b).2.2.2.2.2.2.2.2.1,
      fun b => blkOk_mem (w := W b) rfl (hW' b).2.2.2.2.2.2.2.2.2.1, fun b => blkOk_mem (w := W b) rfl (hW' b).2.2.2.2.2.2.2.2.2.2,
      fun e => absurd e (by decide), fun _ => rfl⟩
    rw [eGA]
    exact gr_eq hz (hW.r b) (gO0 hz _) rfl rfl rfl rfl

end Q850.Gat

end
end

section
section
/-!
# q850 `gather:`: the four inlined `secret`s and the out block, `0x10023fc` to `0x1002530`
(`g_secrets_pf`)

`g_nonce` (GatS4), `g_ad` (GatS5), `g_in` (GatS6), `g_tag` (GatS7), `g_outb` (GatS8).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New Q850.Seal

namespace Q850.Gat

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {Y : Bool → State} {si nl ad il tl : Nat} {ip : Bool}

theorem g_secrets_pf (hz : GEnv k H E C env p s Y si nl ad il tl ip)
    (h : ∀ nb ab ib tb ob W, G5 H E C env p s Y si nl ad il tl ip nb ab ib tb ob W →
      TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) Y (Q810D.TokGoalX H E C env p s) := by
  refine g_nonce hz fun nb W1 h1 h1' => ?_
  refine g_ad hz h1 h1' fun ab W2 h2 h2' => ?_
  refine g_in hz h2 (fun b => ⟨(h2' b).1, (h2' b).2.1, (h2' b).2.2.1, (h2' b).2.2.2.1,
    (h2' b).2.2.2.2.1⟩) fun ib W3 h3 h3' => ?_
  refine g_tag hz h3 h3' fun tb W4 h4 h4' => ?_
  exact g_outb hz h4 h4' fun ob W5 h5 => h nb ab ib tb ob W5 h5

end Q850.Gat

end
end

section
section
/-!
# q850 `seal:`/`open:`: the inlined digit loops of `do_seal_open`

All five loops (`0x10029f4`, `0x1002aa0`, `0x1002af8`, `0x1002b50`, `0x1002bac`) are
```
o      and   wdg, wc, #0xf
o+4    sub   xc, xK, xdg
o+8    umulh xc, xc, xM
o+12   cmp   xA, xc
o+16   b.hi  fail                  ; x * 10 + d > 2^40
o+20   madd  xA, xA, xT, xdg
o+24   ldurb wc, [x8, #off]
o+28   add   x8, x8, #1
o+32   sub   wdg, wc, #0x30
o+36   cmp   wdg, #10
o+40   b.cc  o
```
`sdcore`: the first six (a port of the `do_vec` job's `dcore`); `dg_loop`: the whole loop against
the specification's `digits`, generic in `o`, the registers and `off`.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {s : Bool → State}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- Registers outside `x0`-`x18` equal in the two runs. -/
abbrev Pub (R : Bool → RegFile) : Prop := ∀ j : BitVec 5, ¬ j.toNat ≤ 18 → (R false).read j = (R true).read j

theorem cc_dig (ch : BitVec 8) :
    ConditionHolds .CC (flagsWI .SUBS (subwI (zb8 ch) 0x030#12) 0x00a#12) = decide (isDig ch) := b_cc ch

theorem digits_end {x : Nat} {j : Nat} (hj : j ≤ (tokStr p).length) (hn : ¬ isDig (tb p j)) :
    digits maxLen x true ((tokStr p).drop j) = some (x, true, (tokStr p).drop j) := by
  rcases Nat.lt_or_ge j (tokStr p).length with hl | hl
  · rw [tok_drop_cons hl, digits_cons_nd (digit?_none hn)]
  · rw [List.drop_of_length_le hl, digits_nil']

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:`: the specification side of the parse

`soBody sealing r`: `parseTok`'s branch for `seal:`/`open:` followed by `r`; `parse_so`;
`fields_snoc` (one more field); `so_ok` (five fields and the in-place tail give the token).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796

namespace Q850.Seal

theorem fields_snoc : ∀ (k : Nat) (s : Bytes) (vs : List Nat) (r : Bytes) (x : Nat) (r' : Bytes),
    fields k s = some (vs, r) → field maxLen r = some (x, r') → fields (k + 1) s = some (vs ++ [x], r')
  | 0, s, vs, r, x, r', h1, h2 => by
    simp only [fields, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    simp only [fields, h2, List.nil_append]
    rfl
  | k + 1, s, vs, r, x, r', h1, h2 => by
    rw [fields] at h1 ⊢
    rcases hf : field maxLen s with _ | ⟨v, r1⟩
    · simp only [hf, Option.bind_eq_bind, Option.bind_none] at h1; cases h1
    · simp only [hf, Option.bind_eq_bind, Option.bind_some] at h1 ⊢
      rcases hk : fields k r1 with _ | ⟨vs1, r2⟩
      · simp only [hk, Option.bind_none] at h1; cases h1
      · simp only [hk, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        have := fields_snoc k r1 vs1 _ x r' hk h2
        simp only [this, Option.bind_some, Option.pure_def, List.cons_append]

theorem ip_p : inplaceTail [0x3a#8, 0x70#8] = some true := by decide

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:`: `do_seal_open`'s prologue, `0x100297c`-`0x10029f0`

```
197c sub  sp, sp, #0xa0             19a4 b.ne 19b8               ; never: t[4] = ':'
1980 ldrb w8, [x0, #4]              19a8 ldrb w9, [x0, #5]
1984 stp  x29, x30, [sp, #0x40]     19ac sub  w8, w9, #0x3a
1988 add  x29, sp, #0x40            19b0 cmn  w8, #10
198c stp  x28, x27, [sp, #0x50]     19b4 b.cs 19dc               ; t[5] a digit, else 19b8
1990 cmp  w8, #0x3a                 19dc mov  x11, #0x9999999999999999
1994 stp  x26, x25, [sp, #0x60]     19e0 mov  x26, xzr
1998 stp  x24, x23, [sp, #0x70]     19e4 add  x8, x0, #11
199c stp  x22, x21, [sp, #0x80]     19e8 mov  x10, #0x10000000000
19a0 stp  x20, x19, [sp, #0x90]     19ec eor  x11, x11, #0x8000000000000003
                                    19f0 mov  w12, #10
```
`pro_l1`: from `SIn` to the first digit loop's head `0x10029f4` (`L1`) or the failure exit.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {s : Bool → State}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:`: `do_seal_open`'s prologue, the proof (`pro_l1`)
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {s : Bool → State}
  {k : State → State}

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:`: the first field (the slot), `0x10029f4`-`0x1002a78`

After the digit loop (`x26`, from `t[5]`, ldurb offset `-5`):
```
1a20 cmp  w9, #0x3a          1a48 adrp x10, 0x1011000       1a64 add  x10, x10, x26, lsl #4
1a24 mov  w0, wzr            1a4c ldr  x10, [x10, #0x10]    1a68 ldrb w10, [x10, #9]
1a28 b.hi 19bc               1a50 cmp  x26, x10             1a6c cmp  w10, #1
1a2c mov  w10, #1            1a54 b.cs 19b8                 1a70 b.ne 19bc
1a30 mov  x11, #1            1a58 adrp x21, 0x1011000       1a74 cmp  w9, #0x3a
1a34 lsl  x10, x10, x9       1a5c mov  w0, wzr              1a78 b.ne 19bc
1a38 movk x11, #0x1000, lsl #32   1a60 ldr x10, [x21, #8]
1a3c movk x11, #0x400, lsl #48
1a40 tst  x10, x11
1a44 b.eq 19bc
```
`PS`: the pair at a field's start `B` after the fields `vs`; `f1`: from `L1` to `PS` at `0x1002a7c`.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {s : Bool → State}
  {k : State → State}

theorem b_ne1 : ∀ c : BitVec 8, ConditionHolds .NE (flagsWI .SUBS (zb8 c) 0x001#12) = decide (c ≠ 1#8) :=
  byte_all (by decide +kernel)

theorem mask_val : ((((1#64 &&& ~~~(0xffff#64 <<< 32)) ||| (0x1000#16 : BitVec 16).zeroExtend 64 <<< 32) &&&
    ~~~(0xffff#64 <<< 48)) ||| (0x0400#16 : BitVec 16).zeroExtend 64 <<< 48 : BitVec 64) = 0x0400100000000001#64 := by
  decide

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:`: one middle field of `do_seal_open` (fields 2-4)

At `B` (`0x1002a7c`, `0x1002ad4`, `0x1002b2c`; accumulator `x20`, `x27`, `x19`), the cursor `x8`
with `[x8, #offA]` the byte after the previous field's `:`:
```
B      ldurb w9, [x8, #offA]
B+4    sub   w10, w9, #0x3a
B+8    cmn   w10, #10
B+12   b.cc  0x10029b8             ; not a digit
B+16   mov   x11, #0x9999999999999999
B+20   mov   xA, xzr
B+24   mov   x10, #0x10000000000
B+28   eor   x11, x11, #0x8000000000000003
B+32   mov   w12, #10
B+36   (dg_loop, ldurb offset offA + 1)
B+80   cmp   w9, #':'
B+84   b.ne  0x10029b8
```
`mid_field`: to `0x10029b8` or to `B + 88` with `field maxLen` of the token from the `:`.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {s : Bool → State}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem b_ccA : ∀ c : BitVec 8,
    ConditionHolds .CC (flagsWI .ADDS (subwI (zb8 c) 0x3a#12) 0xa#12) = decide (¬ isDig c) :=
  byte_all (by decide +kernel)


/-- The success of one `:`-field: the token at `jp` is `:`, digits from `jp + 1` to `j`. -/
theorem field_ok {jp j x' : Nat} (hjp : jp < (tokStr p).length) (hc : tb p jp = 0x3a#8)
    (hd : isDig (tb p (jp + 1))) (hj : j ≤ (tokStr p).length) (hcj : tb p j = 0x3a#8)
    (hs : digits maxLen 0 true ((tokStr p).drop (jp + 1)) = some (x', true, (tokStr p).drop j)) :
    field maxLen ((tokStr p).drop jp) = some (x', (tokStr p).drop j) := by
  rw [field_some_loop maxLen_ge9 hjp hc hd hs, List.length_drop,
    show (tokStr p).length - ((tokStr p).length - j) = j by omega, if_pos (Or.inr (Or.inr hcj))]

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:`: the first field, the proof (`f1`)
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {s : Bool → State}
  {k : State → State}

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:`: fields 2-4 (`0x1002a7c`, `0x1002ad4`, `0x1002b2c`), instances of `mid_field`
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {s : Bool → State}
  {k : State → State}

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:`: the fifth field (`mo`), `0x1002b84`-`0x1002bd4`
```
1b84 ldurb w10, [x8, #-2]    1b98 mov w28, w1        1bac (dg_loop: c=w10, dg=w14, K=x11, M=x12,
1b88 sub   w9, w10, #0x3a    1b9c mov x9, xzr              T=x13, A=x9, ldurb offset -1)
1b8c cmn   w9, #10           1ba0 mov x11, #1<<40
1b90 b.cc  19b8              1ba4 eor x12, x12, #0x8000000000000003
1b94 mov   x12, #0x99..99    1ba8 mov w13, #10
```
`P5`: the pair at `0x1002bd8` after the loop.
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {s : Bool → State}
  {k : State → State}

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:`: stores into `do_seal_open`'s frame on flat states
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {s : Bool → State}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem apart_qn (q : BitVec 64) (a c k n : Nat) (ha : a < 2 ^ 32) (hc : c < 2 ^ 32) (hk : k ≤ 8)
    (hn : n ≤ 8) (h : a + k ≤ c ∨ c + n ≤ a) :
    Apart (q + BitVec.ofNat 64 a) k (q + BitVec.ofNat 64 c) n := by
  intro i hi
  unfold Off
  have := q.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem cbz_zb8 : ∀ c : BitVec 8,
    ((((zb8 c).truncate 32).zeroExtend 64 : BitVec 64) == 0#64) = decide (c = 0#8) :=
  byte_all (by decide +kernel)

theorem b_ne70 : ∀ c : BitVec 8, ConditionHolds .NE (flagsWI .SUBS (zb8 c) 0x070#12) = decide (c ≠ 0x70#8) :=
  byte_all (by decide +kernel)

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:`: the in-place tail, `0x1002bd8`-`0x1002c08`, to `PAt`
```
1bd8 stur  x9, [x29, #-24]     1bf0 b.ne  19b8
1bdc cbz   w10, 1c04           1bf4 ldrb  w8, [x8]
1be0 cmp   w10, #':'           1bf8 cbnz  w8, 19b8
1be4 b.ne  19b8                1bfc str   wzr, [sp, #0x1c]
1be8 ldurb w9, [x8, #-1]       1c00 b     1c0c
1bec cmp   w9, #'p'            1c04 mov   w8, #1 ; 1c08 str w8, [sp, #0x1c]
```
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {s : Bool → State}
  {k : State → State}

end Q850.Seal

end
end

section
section
/-!
# q850 `seal:`/`open:`: the in-place tail's steps (`ftail`), `0x1002bd8` to `PAt` at `0x1002c0c`
-/

open Arm64 ChachaPolyCt Q786 Q788 Q796 ChachaPolyCt.DrvTok

namespace Q850.Seal

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {s : Bool → State}
  {k : State → State}

theorem drop_nil_of_tb {j : Nat} (hj : j ≤ (tokStr p).length) (hz : tb p j = 0#8) : (tokStr p).drop j = [] := by
  have : j = (tokStr p).length := by
    rcases Nat.lt_or_ge j (tokStr p).length with h | h
    · exact absurd hz (tb_nz h)
    · omega
  subst this; exact List.drop_length

end Q850.Seal

end
end

section
section
/-!
# q850 `gather:` parse (`0x1001ef4`-`0x10023f8`): flat states in `main`'s frame

`gst p U R pc ps m`: `U` with registers `R`, `sp = p.sp`, `pc`, flags `ps`, memory `m` (the
parse's states; the invariant is `WInv p s (gR p)`). Steps `gstepR`/`gstepP`, the token's bytes
(`gldb`, post-indexed `gldbP`), the driver's globals (`gglob`), the two malformed exits
(`gx48`: `0x1002948`; `gx4c`: the epilogue with `w0 = 2`), the stores into `gR`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New Q850.Seal

namespace Q850.Gat

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {s : Bool → State}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- A state of the parse written flat over `U`. -/
def gst (p : DrvArgs) (U : State) (R : RegFile) (pc : BitVec 64) (ps : PState) (m : Memory) : State :=
  { U with regs := R, sp := p.sp, pc := pc, pstate := ps, mem := m }

/-- A `main` code offset the step lemmas accept. -/
def GOk (o : Nat) : Prop := 0x760 ≤ o ∧ o + 4 ≤ 0x3000 ∧ o ≠ 0x194c ∧ o % 4 = 0

instance (o : Nat) : Decidable (GOk o) := by unfold GOk; infer_instance

theorem gok_nl {o : Nat} (h : GOk o) :
    BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue :=
  gnl o h.1 (by have := h.2.1; omega) h.2.2.1

/-- A register/flags-only instruction on flat states, to any `pc`. -/
theorem gstepP {s₀ U : Bool → State} {Rg : BitVec 64 → Prop} (htl : TokLike St) (o : Nat) (i : Instr)
    (Ra Rb : Bool → RegFile) (psa psb : Bool → PState) (m : Bool → Memory) (pc' : BitVec 64)
    (hdec : decode (word o) = some i) (hr : GOk o)
    (hi : i ≠ .system false 0#16) (hcov : isDitCovered i = true)
    (hbase : ∀ s s' : State, instEffectsBase s s' i = [])
    (hW : WInv p s₀ Rg (fun b => gst p (U b) (Ra b) (pcO o) (psa b) (m b)))
    (hx : ∀ b, execInstPure i (gst p (U b) (Ra b) (pcO o) (psa b) (m b)) =
      gst p (U b) (Rb b) pc' (psb b) (m b))
    (hpub : Pub Rb)
    (h : WInv p s₀ Rg (fun b => gst p (U b) (Rb b) pc' (psb b) (m b)) →
      TReach k St (fun b => gst p (U b) (Rb b) pc' (psb b) (m b)) Q) :
    TReach k St (fun b => gst p (U b) (Ra b) (pcO o) (psa b) (m b)) Q :=
  wstepA htl o i (fun b _ => gst p (U b) (Rb b) pc' (psb b) (m b))
    hdec (by have := hr.2.1; omega) hr.2.2.2 hi hcov hbase (gok_nl hr) hW (fun _ => rfl) hx
    (h (winv_eq (fun b => rfl) (wInv_set hW Rb (fun _ => p.sp) (fun _ => pc') psb hpub)))

/-- A register/flags-only instruction on flat states, to the next `pc`. -/
theorem gstepR {s₀ U : Bool → State} {Rg : BitVec 64 → Prop} (htl : TokLike St) (o : Nat) (i : Instr)
    (Ra Rb : Bool → RegFile) (psa psb : Bool → PState) (m : Bool → Memory)
    (hdec : decode (word o) = some i) (hr : GOk o)
    (hi : i ≠ .system false 0#16) (hcov : isDitCovered i = true)
    (hbase : ∀ s s' : State, instEffectsBase s s' i = [])
    (hW : WInv p s₀ Rg (fun b => gst p (U b) (Ra b) (pcO o) (psa b) (m b)))
    (hx : ∀ b, execInstPure i (gst p (U b) (Ra b) (pcO o) (psa b) (m b)) =
      gst p (U b) (Rb b) (pcO (o + 4)) (psb b) (m b))
    (hpub : Pub Rb)
    (h : WInv p s₀ Rg (fun b => gst p (U b) (Rb b) (pcO (o + 4)) (psb b) (m b)) →
      TReach k St (fun b => gst p (U b) (Rb b) (pcO (o + 4)) (psb b) (m b)) Q) :
    TReach k St (fun b => gst p (U b) (Ra b) (pcO o) (psa b) (m b)) Q :=
  gstepP htl o i Ra Rb psa psb m _ hdec hr hi hcov hbase hW hx hpub h

/-! ## The region `gR` -/

theorem gh48 (he : TokEntry H E C env p s) : p.sp.toNat + 0x100 ≤ 2 ^ 48 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h48⟩ :=
    tokEntry_drvMem he false
  simpa [mainFrameSize] using h48

theorem gR_rok (he : TokEntry H E C env p s) : ROk p (gR p) := by
  intro a ha
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreg, -, hdisj, -, -, -, -⟩ :=
    tokEntry_drvMem he false
  have hf := gR_frame (gh48 he) ha
  exact ⟨hdisj a (Or.inl hf), env.others_offImage a (hreg a (Or.inl hf)).1⟩

theorem gR_rw (he : TokEntry H E C env p s) {Y : Bool → State} (hW : WInv p s (gR p) Y) (b : Bool)
    {a : BitVec 64} (ha : gR p a) : IsRw (Y b).mem a := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreg, -⟩ := tokEntry_drvMem he b
  exact isRw_of_pv (hW.pv b _).1 (hW.pv b _).2 (hreg _ (Or.inl (gR_frame (gh48 he) ha))).2

/-- The token's bytes under `WInv` for `gR`. -/
theorem tok_memG (he : TokEntry H E C env p s) {Y : Bool → State} (hW : WInv p s (gR p) Y)
    (b : Bool) (i : Nat) (hi : i ≤ (tokStr p).length) :
    (Y b).mem.read8 (tokAddr p + BitVec.ofNat 64 i) = tb p i ∧
    (Y b).mem.canRead (tokAddr p + BitVec.ofNat 64 i) 1 = true := by
  have hc := tok_at he (gR_rok he) hW b
  refine ⟨?_, canRead_of 1 _ (fun j hj => by
    have : j = 0 := by omega
    subst this
    simpa using hc.2.2.2 i hi)⟩
  have := cstr_byte hc i hi
  unfold tb
  rw [List.getD_eq_getElem?_getD, this]
  rfl

/-- `ldrb wc, [xn, #off]` (offset or unscaled) of the token's byte `j`. -/
theorem gldb (he : TokEntry H E C env p s) {U : Bool → State} (htl : TokLike St) (o : Nat)
    (c n : BitVec 5) (addr : AddrMode) (off : BitVec 64) (j : Nat)
    (Ra : Bool → RegFile) (ps : Bool → PState) (m : Bool → Memory)
    (hdec : decode (word o) = some (.ldr .W32 .B8 false (.gpr c) addr)) (hr : GOk o)
    (hm : addr = .Offset (.gpr n) off ∨ addr = .UnscaledOffset (.gpr n) off)
    (hc31 : (c == 31#5) = false) (hn31 : (n == 31#5) = false) (hc18 : c.toNat ≤ 18)
    (hj : j ≤ (tokStr p).length)
    (hP : ∀ b, (Ra b).read n + off = tokAddr p + BitVec.ofNat 64 j)
    (hW : WInv p s (gR p) (fun b => gst p (U b) (Ra b) (pcO o) (ps b) (m b)))
    (h : WInv p s (gR p) (fun b => gst p (U b) ((Ra b).write c (zb8 (tb p j))) (pcO (o + 4)) (ps b) (m b)) →
      TReach k St (fun b => gst p (U b) ((Ra b).write c (zb8 (tb p j))) (pcO (o + 4)) (ps b) (m b)) Q) :
    TReach k St (fun b => gst p (U b) (Ra b) (pcO o) (ps b) (m b)) Q := by
  have hb := fun b => tok_memG he hW b j hj
  have hnl := gok_nl hr
  refine tstepLdr (pcO o) o .W32 .B8 c addr
    (tokAddr p + BitVec.ofNat 64 j) (fun _ => zb8 (tb p j)) hdec rfl (by have := hr.2.1; omega) hr.2.2.2 hc31
    (wInv_good hW) (fun _ => rfl)
    (fun b => not_stop htl (wInv_good hW b).2.1 hnl.1 hnl.2)
    (fun b => by rcases hm with rfl | rfl <;> simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      rcases hm with rfl | rfl <;>
      · simp only [evalAddrMode, CpuState.readReg64, gst, hn31, Bool.false_eq_true, if_false]
        rw [hP b])
    (fun b => (hb b).2)
    (fun b => by simp only [ldVal, Mem.readSized]; rw [(hb b).1]; exact zx_ldb _) ?_
  have e : ∀ b, ({ gst p (U b) (Ra b) (pcO o) (ps b) (m b) with
      regs := (gst p (U b) (Ra b) (pcO o) (ps b) (m b)).regs.write c (zb8 (tb p j)),
      pc := pcO o + 4#64 } : State) = gst p (U b) ((Ra b).write c (zb8 (tb p j))) (pcO (o + 4)) (ps b) (m b) :=
    fun b => by rw [pc_add4 _ o rfl]; rfl
  refine Q804.New.treach_congr e (h ?_)
  exact winv_eq (fun b => rfl) (wInv_set hW (fun b => (Ra b).write c (zb8 (tb p j))) (fun _ => p.sp)
    (fun _ => pcO (o + 4)) ps (fun i hi => by
      have hic : i ≠ c := fun e => hi (e ▸ hc18)
      rw [rwn _ _ hic, rwn _ _ hic]; exact wInv_low hW i (by omega)))

/-- `ldrb wc, [xn], #1` of the token's byte `j` (`xn` = its address). -/
theorem gldbP (he : TokEntry H E C env p s) {U : Bool → State} (htl : TokLike St) (o : Nat)
    (c n : BitVec 5) (j : Nat) (Ra : Bool → RegFile) (ps : Bool → PState) (m : Bool → Memory)
    (hdec : decode (word o) = some (.ldr .W32 .B8 false (.gpr c) (.PostIndex (.gpr n) 1#64)))
    (hr : GOk o) (hc31 : (c == 31#5) = false) (hn31 : (n == 31#5) = false) (hc18 : c.toNat ≤ 18)
    (hn18 : n.toNat ≤ 18) (hcn : c ≠ n) (hj : j ≤ (tokStr p).length)
    (hP : ∀ b, (Ra b).read n = tokAddr p + BitVec.ofNat 64 j)
    (hW : WInv p s (gR p) (fun b => gst p (U b) (Ra b) (pcO o) (ps b) (m b)))
    (h : WInv p s (gR p) (fun b => gst p (U b)
        (((Ra b).write n (tokAddr p + BitVec.ofNat 64 (j + 1))).write c (zb8 (tb p j))) (pcO (o + 4)) (ps b) (m b)) →
      TReach k St (fun b => gst p (U b)
        (((Ra b).write n (tokAddr p + BitVec.ofNat 64 (j + 1))).write c (zb8 (tb p j))) (pcO (o + 4)) (ps b) (m b)) Q) :
    TReach k St (fun b => gst p (U b) (Ra b) (pcO o) (ps b) (m b)) Q := by
  have hb := fun b => tok_memG he hW b j hj
  have hnl := gok_nl hr
  let a := tokAddr p + BitVec.ofNat 64 j
  let f : Bool → State → State := fun b _ => gst p (U b)
    (((Ra b).write n (tokAddr p + BitVec.ofNat 64 (j + 1))).write c (zb8 (tb p j))) (pcO (o + 4)) (ps b) (m b)
  refine tstep (pcO o) o _ [.memRead a 1] f hdec rfl (by have := hr.2.1; omega) hr.2.2.2 (by simp)
    (wInv_good hW) (fun _ => rfl) (fun b => not_stop htl (wInv_good hW b).2.1 hnl.1 hnl.2)
    (fun b => ?_) (fun b => ?_) (clean_read _ _) ?_
  · show execInstPure _ (gst p (U b) (Ra b) (pcO o) (ps b) (m b)) = gst p (U b) _ _ _ _
    rw [exec_ldrbPost _ _ _ _ hc31 hn31 (by simp only [gst]; rw [hP b]; exact (hb b).2)]
    have h1 : (m b).read8 (tokAddr p + BitVec.ofNat 64 j) = tb p j := (hb b).1
    simp only [gst]
    rw [hP b, h1, pc_add4 _ o rfl, addr_succ]
  · have := eff_ldr (gst p (U b) (Ra b) (pcO o) (ps b) (m b)) (f b (gst p (U b) (Ra b) (pcO o) (ps b) (m b)))
      .W32 .B8 (.gpr c) (.PostIndex (.gpr n) 1#64) a (wInv_good hW b).2.2
      (by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
      (by simp [evalAddrMode, CpuState.readReg64, hn31, gst, hP b, a]) ((hb b).2)
    simpa [MemWidth.bytes] using this
  · refine h (winv_eq (fun b => rfl) (wInv_set hW _ (fun _ => p.sp) (fun _ => pcO (o + 4)) ps
      (fun i hi => ?_)))
    have h1 : i ≠ c := fun e => hi (e ▸ hc18)
    have h2 : i ≠ n := fun e => hi (e ▸ hn18)
    rw [rwn _ _ h1, rwn _ _ h1, rwn _ _ h2, rwn _ _ h2]; exact wInv_low hW i (by omega)

/-! ## Loads of known values (globals) -/

/-- A load of a value known in both runs (registers `x0`-`x18`). -/
theorem gldr {U : Bool → State} {Rg : BitVec 64 → Prop} (htl : TokLike St) (o : Nat) (w : Width)
    (sz : MemWidth) (d : BitVec 5) (addr : AddrMode) (ea v : BitVec 64)
    (Ra : Bool → RegFile) (ps : Bool → PState) (m : Bool → Memory)
    (hdec : decode (word o) = some (.ldr w sz false (.gpr d) addr)) (hr : GOk o)
    (hd31 : (d == 31#5) = false) (hd18 : d.toNat ≤ 18)
    (hal : ∀ b, checkAddrSPAligned (gst p (U b) (Ra b) (pcO o) (ps b) (m b)) addr = true)
    (hea : ∀ b, evalAddrMode (gst p (U b) (Ra b) (pcO o) (ps b) (m b)) addr = (ea, none))
    (hrd : ∀ b, (m b).canRead ea sz.bytes = true)
    (hv : ∀ b, ldVal w ((m b).readSized sz false ea) = v)
    (hW : WInv p s Rg (fun b => gst p (U b) (Ra b) (pcO o) (ps b) (m b)))
    (h : WInv p s Rg (fun b => gst p (U b) ((Ra b).write d v) (pcO (o + 4)) (ps b) (m b)) →
      TReach k St (fun b => gst p (U b) ((Ra b).write d v) (pcO (o + 4)) (ps b) (m b)) Q) :
    TReach k St (fun b => gst p (U b) (Ra b) (pcO o) (ps b) (m b)) Q := by
  have hnl := gok_nl hr
  refine tstepLdr (pcO o) o w sz d addr ea (fun _ => v) hdec rfl (by have := hr.2.1; omega) hr.2.2.2 hd31
    (wInv_good hW) (fun _ => rfl)
    (fun b => not_stop htl (wInv_good hW b).2.1 hnl.1 hnl.2) hal hea hrd hv ?_
  have e : ∀ b, ({ gst p (U b) (Ra b) (pcO o) (ps b) (m b) with
      regs := (gst p (U b) (Ra b) (pcO o) (ps b) (m b)).regs.write d v,
      pc := pcO o + 4#64 } : State) = gst p (U b) ((Ra b).write d v) (pcO (o + 4)) (ps b) (m b) :=
    fun b => by rw [pc_add4 _ o rfl]; rfl
  refine Q804.New.treach_congr e (h ?_)
  exact winv_eq (fun b => rfl) (wInv_set hW (fun b => (Ra b).write d v) (fun _ => p.sp)
    (fun _ => pcO (o + 4)) ps (fun i hi => by
      have hic : i ≠ d := fun e => hi (e ▸ hd18)
      rw [rwn _ _ hic, rwn _ _ hic]; exact wInv_low hW i (by omega)))

/-- The driver's globals and the slot table under `WInv` for `gR`. -/
theorem gglob (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    (he : TokEntry H E C env p s) {Y : Bool → State} (hW : WInv p s (gR p) Y) (b : Bool) :
    (Y b).mem.read64 (0x1011000#64 + 0x10#64) = BitVec.ofNat 64 p.slots.length ∧
    (Y b).mem.canRead (0x1011000#64 + 0x10#64) 8 = true ∧
    (Y b).mem.read64 (0x1011000#64 + 8#64) = p.tab ∧
    (Y b).mem.canRead (0x1011000#64 + 8#64) 8 = true ∧
    p.slots.length < 2 ^ 64 ∧
    ∀ v, v < p.slots.length →
      (Y b).mem.read8 (p.tab + BitVec.ofNat 64 (16 * v) + 9#64) = entB p v ∧
      (Y b).mem.canRead (p.tab + BitVec.ofNat 64 (16 * v) + 9#64) 1 = true := by
  have hd := tokEntry_drvMem he b
  have h48 := gh48 he
  have hby : ∀ a, ¬ (MainFrame p a ∨ DrvScratch p a) → (Y b).mem.read8 a = (s b).mem.read8 a :=
    fun a ha => (hW.fr b a (fun h => ha (by
      rcases h with h | h
      · exact Or.inr h
      · exact Or.inl (gR_frame h48 h)))).2.2
  have hdY := drvMem_of_frame hH hE hd (hW.good b).2.1 ((hW.sp b).trans hd.2.1.symm) (hW.pv b) hby
    (hW.os b) (hW.tp b)
  have hP : ∀ i, i < 8 → MainFrame p (p.sp + 0x70#64 + BitVec.ofNat 64 i) := fun i hi => by
    have hean : (p.sp + 0x70#64).toNat = p.sp.toNat + 0x70 := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    unfold MainFrame InRange mainFrameSize
    rw [toNat_add_ofNat (p.sp + 0x70#64) i (by omega), hean]
    omega
  obtain ⟨a1, a2, -, a4, a5, -, a7, a8⟩ := sf_facts hH hdY (p.sp + 0x70#64) hP
  exact ⟨a1, a2, a4, a5, a7, fun v hv => (a8 v hv).2⟩

/-! ## The malformed exits -/

/-- `0x1002948` (`mov w0, #2`, the epilogue). -/
theorem gx48 (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    (he : TokEntry H E C env p s) {U : Bool → State} (Rf : Bool → RegFile) (psf : Bool → PState)
    (m : Bool → Memory)
    (hW : WInv p s (gR p) (fun b => gst p (U b) (Rf b) (pcO 0x1948) (psf b) (m b))) :
    TReach k (fun b => TokStop (s b)) (fun b => gst p (U b) (Rf b) (pcO 0x1948) (psf b) (m b))
      (Q810D.TokGoalX H E C env p s) :=
  malformed_R hH hE he (fun a h => gR_locals (gh48 he) h) (callInv_of_wInv hW (pcO 0x1948))
    (fun _ => rfl)

/-- The epilogue `0x100294c` with `w0 = 2`. -/
theorem gx4c (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    (he : TokEntry H E C env p s) {U : Bool → State} (Rf : Bool → RegFile) (psf : Bool → PState)
    (m : Bool → Memory)
    (hW : WInv p s (gR p) (fun b => gst p (U b) (Rf b) (pcO 0x194c) (psf b) (m b)))
    (h0 : ∀ b, (Rf b).read 0#5 = 2#64) :
    TReach k (fun b => TokStop (s b)) (fun b => gst p (U b) (Rf b) (pcO 0x194c) (psf b) (m b))
      (Q810D.TokGoalX H E C env p s) := by
  have hU := callInv_of_wInv hW mainEpilogue
  refine TReach.done (fun b => Or.inl ⟨(hU.good b).2.1, ?_, Or.inr rfl⟩)
    (epi_goal_R hH hE he (fun a h => gR_locals (gh48 he) h) hU (fun _ => rfl)
      ((h0 false).trans (h0 true).symm))
  show p.sp = (s b).sp
  rw [(tokEntry_drvMem he b).2.1]

/-! ## Stores into `gR` -/

/-- An 8-byte store of a common value into `gR`. -/
theorem winvG_store64 (he : TokEntry H E C env p s) {Y : Bool → State}
    (hW : WInv p s (gR p) Y) (ea v pcf : BitVec 64)
    (hR : ∀ i, i < 8 → gR p (ea + BitVec.ofNat 64 i)) :
    WInv p s (gR p) (fun b => { Y b with mem := (Y b).mem.write64 ea v, pc := pcf }) :=
  callInv_store hW ea v 0#64 (fun b i hi => gR_rw he hW b (hR i hi))
    hR (fun i hi => ((gR_rok he) _ (hR i hi)).2)

/-- A 4-byte store of a common value into `gR`. -/
theorem winvG_store32 (he : TokEntry H E C env p s) {Y : Bool → State}
    (hW : WInv p s (gR p) Y) (ea : BitVec 64) (v : BitVec 32) (pcf : BitVec 64)
    (hR : ∀ i, i < 4 → gR p (ea + BitVec.ofNat 64 i)) :
    WInv p s (gR p) (fun b => { Y b with mem := (Y b).mem.write32 ea v, pc := pcf }) := by
  have hw : ∀ b, RwN (Y b).mem ea 4 := fun b i hi => gR_rw he hW b (hR i hi)
  exact callInv_mem hW (fun b => (Y b).mem.write32 ea v) 0#64
    (fun b => code_write32 v (hW.good b).1 (hw b))
    (fun b x => write32_pv v (hw b) x)
    (fun b x hx => read8_write32_off _ _ _ _ (off_of_ne4 fun i hi e => hx (e ▸ hR i hi)))
    (fun x hx => ((gR_rok he) x hx).2) (fun b x hx => (gR_rw he hW b hx).1)
    (fun x hx => read8_write32_congr ea v x (hW.low.2.2.2.2.2.2.1 x hx))

theorem gR_off (he : TokEntry H E C env p s) (o n : Nat) (h1 : 0x58 ≤ o) (h2 : o + n ≤ 0x78) :
    ∀ i, i < n → gR p (p.sp + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  intro i hi
  have h48 := gh48 he
  have e1 : (p.sp + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = p.sp.toNat + (o + i) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
  have e2 : (p.sp + 0x58#64).toNat = p.sp.toNat + 0x58 := toNat_add_ofNat _ 0x58 (by omega)
  unfold gR InRange
  rw [e1, e2]
  omega

end Q850.Gat

end
end

section
section
/-!
# q850 `gather:` parse: the generic digit loop of `main`'s inlined fields

All five loops share the core
```
o      and   wdg, wc, #0xf
o+4    sub   xt, x21, xdg          ; x21 = 2^40
o+8    umulh xu, xt, x22           ; x22 = 0x199999999999999a
o+12   cmp   xA, xu
o+16   b.hi  0x1002948             ; overflow
o+20   madd  xA, xA, x20, xdg      ; x20 = 10
```
followed by a loop-specific tail (the next byte, pointer moves, `b.cc o`). `gcore` runs the core;
`gloop` the whole loop, the tail given as a hypothesis (`htail`) with an invariant `I` on the
pointer registers at the head and `Ex` at the exit.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New Q850.Seal

namespace Q850.Gat

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {s : Bool → State}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- The six shared instructions. -/
theorem gcore {U : Bool → State} {Rg : BitVec 64 → Prop} (htl : TokLike St) (o : Nat)
    (c dg t u A : BitVec 5) (offh tgt : BitVec 64)
    (Ra : Bool → RegFile) (ps : Bool → PState) (m : Bool → Memory)
    (h0 : decode (word o) = some (.logicalImm .W32 .AND (.gpr dg) (.gpr c) 0x0000000f0000000f#64))
    (h1 : decode (word (o + 4)) = some (.addSubShift .W64 .SUB (.gpr t) (.gpr 21#5) (.gpr dg) .LSL 0))
    (h2 : decode (word (o + 4 + 4)) = some (.dataProc3 .W64 .UMULH (.gpr u) (.gpr t) (.gpr 22#5) .xzr))
    (h3 : decode (word (o + 4 + 4 + 4)) = some (.addSubShift .W64 .SUBS .xzr (.gpr A) (.gpr u) .LSL 0))
    (h4' : decode (word (o + 4 + 4 + 4 + 4)) = some (.bCond .HI offh))
    (h5 : decode (word (o + 4 + 4 + 4 + 4 + 4)) =
      some (.dataProc3 .W64 .MADD (.gpr A) (.gpr A) (.gpr 20#5) (.gpr dg)))
    (hr1 : 0x760 ≤ o) (hr2 : o + 24 ≤ 0x194c) (h4 : o % 4 = 0)
    (hc31 : (c == 31#5) = false) (hdg31 : (dg == 31#5) = false) (ht31 : (t == 31#5) = false)
    (hu31 : (u == 31#5) = false) (hA31 : (A == 31#5) = false)
    (dg21 : (21#5 : BitVec 5) ≠ dg) (dg22 : (22#5 : BitVec 5) ≠ dg) (dg20 : (20#5 : BitVec 5) ≠ dg)
    (t22 : (22#5 : BitVec 5) ≠ t) (t20 : (20#5 : BitVec 5) ≠ t) (u20 : (20#5 : BitVec 5) ≠ u)
    (tdg : dg ≠ t) (udg : dg ≠ u) (At : A ≠ t) (Au : A ≠ u) (Adg : A ≠ dg)
    (ch : BitVec 8) (hdig : isDig ch) (x : Nat) (hx : x ≤ maxLen)
    (hcv : ∀ b, (Ra b).read c = zb8 ch) (hKv : ∀ b, (Ra b).read 21#5 = 0x10000000000#64)
    (hMv : ∀ b, (Ra b).read 22#5 = 0x199999999999999a#64) (hTv : ∀ b, (Ra b).read 20#5 = 10#64)
    (hAv : ∀ b, (Ra b).read A = BitVec.ofNat 64 x) (hpub : Pub Ra)
    (htgt : pcO (o + 4 + 4 + 4 + 4) + offh = tgt)
    (hW : WInv p s Rg (fun b => gst p (U b) (Ra b) (pcO o) (ps b) (m b)))
    (hF : maxLen < x * 10 + (ch.toNat - 48) → ∀ (Rf : Bool → RegFile) (psf : Bool → PState), Pub Rf →
      WInv p s Rg (fun b => gst p (U b) (Rf b) tgt (psf b) (m b)) →
      TReach k St (fun b => gst p (U b) (Rf b) tgt (psf b) (m b)) Q)
    (hN : x * 10 + (ch.toNat - 48) ≤ maxLen → ∀ (Rn : Bool → RegFile) (psn : Bool → PState),
      (∀ b, (Rn b).read A = BitVec.ofNat 64 (x * 10 + (ch.toNat - 48))) →
      (∀ b i, i ≠ dg → i ≠ t → i ≠ u → i ≠ A → (Rn b).read i = (Ra b).read i) → Pub Rn →
      WInv p s Rg (fun b => gst p (U b) (Rn b) (pcO (o + 4 + 4 + 4 + 4 + 4 + 4)) (psn b) (m b)) →
      TReach k St (fun b => gst p (U b) (Rn b) (pcO (o + 4 + 4 + 4 + 4 + 4 + 4)) (psn b) (m b)) Q) :
    TReach k St (fun b => gst p (U b) (Ra b) (pcO o) (ps b) (m b)) Q := by
  have hd9 : ch.toNat - 48 ≤ 9 := by unfold isDig at hdig; omega
  have hxle : x ≤ 0x10000000000 := by rw [maxLen_eq] at hx; exact hx
  generalize hd : ch.toNat - 48 = d at hd9 hF hN
  -- and wdg, wc, #0xf
  let R1 : Bool → RegFile := fun b => (Ra b).write dg (BitVec.ofNat 64 d)
  have pR1 := spub (R := Ra) hpub dg (BitVec.ofNat 64 d)
  refine gstepR htl o _ Ra R1 ps ps m h0 ⟨by omega, by omega, by omega, by omega⟩ (by simp) rfl
    (fun _ _ => rfl) hW
    (fun b => by
      rw [exec_andwI _ _ _ _ hdg31 hc31]; simp only [gst]; rw [pc_add4 _ o rfl, hcv b, b_and _ hdig, hd])
    pR1 fun hW1 => ?_
  -- sub xt, x21, xdg
  let R2 : Bool → RegFile := fun b => (R1 b).write t (0x10000000000#64 - BitVec.ofNat 64 d)
  have pR2 := spub (R := R1) pR1 t (0x10000000000#64 - BitVec.ofNat 64 d)
  refine gstepR htl (o + 4) _ R1 R2 ps ps m h1 ⟨by omega, by omega, by omega, by omega⟩ (by simp) rfl
    (fun _ _ => rfl) hW1 (fun b => by
      rw [exec_subr _ _ _ _ ht31 rfl hdg31]; simp only [gst]; rw [pc_add4 _ (o + 4) rfl]
      rw [show (R1 b).read 21#5 = 0x10000000000#64 by rw [rwn _ _ dg21]; exact hKv b,
        show (R1 b).read dg = BitVec.ofNat 64 d from rws _ _ _])
    pR2 fun hW2 => ?_
  -- umulh xu, xt, x22
  let q : Nat := (0x10000000000 - d) / 10
  let R3 : Bool → RegFile := fun b => (R2 b).write u (BitVec.ofNat 64 q)
  have pR3 := spub (R := R2) pR2 u (BitVec.ofNat 64 q)
  refine gstepR htl (o + 4 + 4) _ R2 R3 ps ps m h2 ⟨by omega, by omega, by omega, by omega⟩ (by simp) rfl
    (fun _ _ => rfl) hW2 (fun b => by
      rw [exec_umulh _ _ _ _ hu31 ht31 rfl]; simp only [gst]; rw [pc_add4 _ (o + 4 + 4) rfl]
      rw [show (R2 b).read t = 0x10000000000#64 - BitVec.ofNat 64 d from rws _ _ _,
        show (R2 b).read 22#5 = 0x199999999999999a#64 by
          rw [rwn _ _ t22, rwn _ _ dg22]; exact hMv b]
      have : BitVec.ofNat 64 ((0x10000000000#64 - BitVec.ofNat 64 d).toNat *
          (0x199999999999999a#64 : BitVec 64).toNat / 2 ^ 64) = BitVec.ofNat 64 q := by
        apply BitVec.eq_of_toNat_eq
        rw [sf_umulh d hd9, ofNat_toNat_lt (by omega)]
      rw [this])
    pR3 fun hW3 => ?_
  -- cmp xA, xu
  let ps4 : Bool → PState := fun _ => cmp64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 q)
  have eA3 : ∀ b, (R3 b).read A = BitVec.ofNat 64 x := fun b => by
    rw [rwn _ _ Au, rwn _ _ At, rwn _ _ Adg]; exact hAv b
  refine gstepR htl (o + 4 + 4 + 4) _ R3 R3 ps ps4 m h3 ⟨by omega, by omega, by omega, by omega⟩ (by simp) rfl
    (fun _ _ => rfl) hW3 (fun b => by
      rw [exec_cmpx _ _ _ hA31 hu31]; simp only [gst]; rw [pc_add4 _ (o + 4 + 4 + 4) rfl]
      rw [eA3 b, show (R3 b).read u = BitVec.ofNat 64 q from rws _ _ _])
    pR3 fun hW4 => ?_
  have hcond : ConditionHolds .HI (ps4 false) = decide (x * 10 + d > maxLen) := by
    show ConditionHolds .HI (cmp64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 q)) = _
    rw [cond_hi', ofNat_toNat_lt (by omega), ofNat_toNat_lt (by omega), maxLen_eq]
    exact decide_eq_decide.mpr (by omega)
  by_cases hov : x * 10 + d > maxLen
  · refine gstepP htl (o + 4 + 4 + 4 + 4) _ R3 R3 ps4 ps4 m tgt h4' ⟨by omega, by omega, by omega, by omega⟩
      (by simp) rfl (fun _ _ => rfl) hW4 (fun b => by
        have hT : ConditionHolds .HI (ps4 b) = true := by
          rw [show ps4 b = ps4 false from rfl, hcond]; exact decide_eq_true hov
        rw [exec_bcond]; simp only [gst, hT, if_true]; rw [htgt])
      pR3 (hF hov R3 ps4 pR3)
  · have hxd : x * 10 + d ≤ maxLen := by omega
    have hxd' : x * 10 + d < 2 ^ 64 := by rw [maxLen_eq] at hxd; omega
    refine gstepR htl (o + 4 + 4 + 4 + 4) _ R3 R3 ps4 ps4 m h4' ⟨by omega, by omega, by omega, by omega⟩
      (by simp) rfl (fun _ _ => rfl) hW4 (fun b => by
        have hT : ConditionHolds .HI (ps4 b) = false := by
          rw [show ps4 b = ps4 false from rfl, hcond]; exact decide_eq_false hov
        rw [exec_bcond]; simp only [gst, hT, Bool.false_eq_true, if_false]
        rw [pc_add4 _ (o + 4 + 4 + 4 + 4) rfl])
      pR3 fun hW5 => ?_
    -- madd xA, xA, x20, xdg
    let R6 : Bool → RegFile := fun b => (R3 b).write A (BitVec.ofNat 64 (x * 10 + d))
    have pR6 := spub (R := R3) pR3 A (BitVec.ofNat 64 (x * 10 + d))
    refine gstepR htl (o + 4 + 4 + 4 + 4 + 4) _ R3 R6 ps4 ps4 m h5 ⟨by omega, by omega, by omega, by omega⟩
      (by simp) rfl (fun _ _ => rfl) hW5 (fun b => by
        rw [exec_madd' _ _ _ _ _ hA31 hA31 rfl hdg31]; simp only [gst]
        rw [pc_add4 _ (o + 4 + 4 + 4 + 4 + 4) rfl, eA3 b,
          show (R3 b).read dg = BitVec.ofNat 64 d by rw [rwn _ _ udg, rwn _ _ tdg]; exact rws _ _ _,
          show (R3 b).read 20#5 = 10#64 by rw [rwn _ _ u20, rwn _ _ t20, rwn _ _ dg20]; exact hTv b,
          madd_val x d hxd'])
      pR6 fun hW6 => hN hxd R6 ps4 (fun b => rws _ _ _) (fun b i hid hit hiu hiA => by
        rw [rwn _ _ hiA, rwn _ _ hiu, rwn _ _ hit, rwn _ _ hid]) pR6 hW6

/-- **The digit loop** at `o`: from the token's digit `i` with the value so far `x` (`xA`), to
`0x1002948` (overflow) or to the exit `o + L` at the first non-digit `j`. -/
theorem gloop (he : TokEntry H E C env p s) {U : Bool → State} (htl : TokLike St) (o L : Nat)
    (c dg t u A : BitVec 5) (offh : BitVec 64) (m : Bool → Memory)
    (h0 : decode (word o) = some (.logicalImm .W32 .AND (.gpr dg) (.gpr c) 0x0000000f0000000f#64))
    (h1 : decode (word (o + 4)) = some (.addSubShift .W64 .SUB (.gpr t) (.gpr 21#5) (.gpr dg) .LSL 0))
    (h2 : decode (word (o + 4 + 4)) = some (.dataProc3 .W64 .UMULH (.gpr u) (.gpr t) (.gpr 22#5) .xzr))
    (h3 : decode (word (o + 4 + 4 + 4)) = some (.addSubShift .W64 .SUBS .xzr (.gpr A) (.gpr u) .LSL 0))
    (h4' : decode (word (o + 4 + 4 + 4 + 4)) = some (.bCond .HI offh))
    (h5 : decode (word (o + 4 + 4 + 4 + 4 + 4)) =
      some (.dataProc3 .W64 .MADD (.gpr A) (.gpr A) (.gpr 20#5) (.gpr dg)))
    (hr1 : 0x760 ≤ o) (hr2 : o + 24 ≤ 0x194c) (h4 : o % 4 = 0)
    (hc31 : (c == 31#5) = false) (hdg31 : (dg == 31#5) = false) (ht31 : (t == 31#5) = false)
    (hu31 : (u == 31#5) = false) (hA31 : (A == 31#5) = false)
    (dg21 : (21#5 : BitVec 5) ≠ dg) (dg22 : (22#5 : BitVec 5) ≠ dg) (dg20 : (20#5 : BitVec 5) ≠ dg)
    (t22 : (22#5 : BitVec 5) ≠ t) (t20 : (20#5 : BitVec 5) ≠ t) (u20 : (20#5 : BitVec 5) ≠ u)
    (tdg : dg ≠ t) (udg : dg ≠ u) (At : A ≠ t) (Au : A ≠ u) (Adg : A ≠ dg)
    (t21 : (21#5 : BitVec 5) ≠ t) (u21 : (21#5 : BitVec 5) ≠ u) (u22 : (22#5 : BitVec 5) ≠ u)
    (A20 : (20#5 : BitVec 5) ≠ A) (A21 : (21#5 : BitVec 5) ≠ A) (A22 : (22#5 : BitVec 5) ≠ A)
    (htgt : pcO (o + 4 + 4 + 4 + 4) + offh = pcO 0x1948)
    (keep : BitVec 5 → Prop) (kA : keep A) (k20 : keep 20#5) (k21 : keep 21#5) (k22 : keep 22#5)
    (hkeep : ∀ r, keep r → r ≠ A → r ≠ dg ∧ r ≠ t ∧ r ≠ u)
    (I Ex : Nat → (Bool → RegFile) → Prop)
    (hI : ∀ i (Ra Rn : Bool → RegFile), I i Ra →
      (∀ b r, r ≠ dg → r ≠ t → r ≠ u → r ≠ A → (Rn b).read r = (Ra b).read r) → I i Rn)
    (hF : ∀ (Rf : Bool → RegFile) (psf : Bool → PState), Pub Rf →
      WInv p s (gR p) (fun b => gst p (U b) (Rf b) (pcO 0x1948) (psf b) (m b)) →
      TReach k St (fun b => gst p (U b) (Rf b) (pcO 0x1948) (psf b) (m b)) Q)
    (htail : ∀ (i : Nat) (Rn : Bool → RegFile) (psn : Bool → PState), i < (tokStr p).length →
      I i Rn → Pub Rn →
      WInv p s (gR p) (fun b => gst p (U b) (Rn b) (pcO (o + 24)) (psn b) (m b)) →
      (∀ (R' : Bool → RegFile) (ps' : Bool → PState), isDig (tb p (i + 1)) →
        (∀ b, (R' b).read c = zb8 (tb p (i + 1))) → (∀ b r, keep r → (R' b).read r = (Rn b).read r) →
        Pub R' → I (i + 1) R' →
        WInv p s (gR p) (fun b => gst p (U b) (R' b) (pcO o) (ps' b) (m b)) →
        TReach k St (fun b => gst p (U b) (R' b) (pcO o) (ps' b) (m b)) Q) →
      (∀ (R' : Bool → RegFile) (ps' : Bool → PState), ¬ isDig (tb p (i + 1)) →
        (∀ b, (R' b).read c = zb8 (tb p (i + 1))) → (∀ b r, keep r → (R' b).read r = (Rn b).read r) →
        Pub R' → Ex (i + 1) R' →
        WInv p s (gR p) (fun b => gst p (U b) (R' b) (pcO (o + L)) (ps' b) (m b)) →
        TReach k St (fun b => gst p (U b) (R' b) (pcO (o + L)) (ps' b) (m b)) Q) →
      TReach k St (fun b => gst p (U b) (Rn b) (pcO (o + 24)) (psn b) (m b)) Q) :
    ∀ (n i x : Nat) (Ra : Bool → RegFile) (ps : Bool → PState),
    (tokStr p).length - i ≤ n → i < (tokStr p).length → isDig (tb p i) → x ≤ maxLen →
    (∀ b, (Ra b).read c = zb8 (tb p i)) → (∀ b, (Ra b).read 21#5 = 0x10000000000#64) →
    (∀ b, (Ra b).read 22#5 = 0x199999999999999a#64) → (∀ b, (Ra b).read 20#5 = 10#64) →
    (∀ b, (Ra b).read A = BitVec.ofNat 64 x) → I i Ra → Pub Ra →
    WInv p s (gR p) (fun b => gst p (U b) (Ra b) (pcO o) (ps b) (m b)) →
    (∀ (x' j : Nat) (Rn : Bool → RegFile) (psn : Bool → PState),
      digits maxLen x true ((tokStr p).drop i) = some (x', true, (tokStr p).drop j) →
      i < j → j ≤ (tokStr p).length → ¬ isDig (tb p j) → x' ≤ maxLen →
      (∀ b, (Rn b).read A = BitVec.ofNat 64 x') → (∀ b, (Rn b).read c = zb8 (tb p j)) → Ex j Rn →
      (∀ b r, keep r → r ≠ A → (Rn b).read r = (Ra b).read r) → Pub Rn →
      WInv p s (gR p) (fun b => gst p (U b) (Rn b) (pcO (o + L)) (psn b) (m b)) →
      TReach k St (fun b => gst p (U b) (Rn b) (pcO (o + L)) (psn b) (m b)) Q) →
    TReach k St (fun b => gst p (U b) (Ra b) (pcO o) (ps b) (m b)) Q := by
  intro n
  induction n with
  | zero => intro i x Ra ps hn hi; omega
  | succ n ih =>
  intro i x Ra ps hn hi hdig hx hcv hKv hMv hTv hAv hIa hpub hW hD
  refine gcore htl o c dg t u A offh (pcO 0x1948) Ra ps m h0 h1 h2 h3 h4' h5 hr1 hr2 h4
    hc31 hdg31 ht31 hu31 hA31 dg21 dg22 dg20 t22 t20 u20 tdg udg At Au Adg (tb p i) hdig x hx
    hcv hKv hMv hTv hAv hpub htgt hW (fun _ => hF) ?_
  intro hxd Rn psn hAn hon pRn hW6
  have e24 : o + 4 + 4 + 4 + 4 + 4 + 4 = o + 24 := by omega
  rw [e24] at hW6 ⊢
  generalize hd : (tb p i).toNat - 48 = d at hxd hAn
  have hd9 : d ≤ 9 := by unfold isDig at hdig; omega
  have hIn : I i Rn := hI i Ra Rn hIa hon
  have hdg : digit? (tb p i) = some d := by rw [← hd]; exact digit?_of hdig
  have hstep : digits maxLen x true ((tokStr p).drop i) =
      digits maxLen (x * 10 + d) true ((tokStr p).drop (i + 1)) := by
    rw [tok_drop_cons hi, digits_cons_dig hdg (by omega)]
  have hi1 : i + 1 ≤ (tokStr p).length := hi
  -- registers kept by the core
  have hko : ∀ b r, keep r → r ≠ A → (Rn b).read r = (Ra b).read r := fun b r hr hrA => by
    obtain ⟨n1, n2, n3⟩ := hkeep r hr hrA
    exact hon b r n1 n2 n3 hrA
  refine htail i Rn psn hi hIn pRn hW6 ?_ ?_
  · -- the next digit
    intro R' ps' hdc hc' hk' pR' hI' hW'
    have hi2 : i + 1 < (tokStr p).length := tb_lt_of_nz hi1 (isDig_nz hdc)
    have k1 : ∀ b r, keep r → r ≠ A → (R' b).read r = (Ra b).read r := fun b r hr hrA => by
      rw [hk' b r hr]; exact hko b r hr hrA
    refine ih (i + 1) (x * 10 + d) R' ps' (by omega) hi2 hdc hxd hc'
      (fun b => by rw [k1 b _ k21 A21]; exact hKv b)
      (fun b => by rw [k1 b _ k22 A22]; exact hMv b)
      (fun b => by rw [k1 b _ k20 A20]; exact hTv b)
      (fun b => by rw [hk' b A kA]; exact hAn b) hI' pR' hW' ?_
    intro x' j Rn' psn' hdj hij hjl hnd hx' hA' hc'' hE' ho' pRn' hW''
    refine hD x' j Rn' psn' (by rw [hstep]; exact hdj) (by omega) hjl hnd hx' hA' hc'' hE'
      (fun b r hr hrA => by rw [ho' b r hr hrA]; exact k1 b r hr hrA) pRn' hW''
  · -- the end of the digits
    intro R' ps' hdc hc' hk' pR' hE' hW'
    exact hD (x * 10 + d) (i + 1) R' ps' (by rw [hstep]; exact digits_end hi1 hdc) (by omega) hi1 hdc hxd
      (fun b => by rw [hk' b A kA]; exact hAn b) hc' hE'
      (fun b r hr hrA => by rw [hk' b r hr]; exact hko b r hr hrA) pR' hW'

end Q850.Gat

end
end

section
section
/-!
# q850 `gather:` parse: the slot field's digit loop (`0x1001f28`-`0x1001f6c`)

```
f28 and w18, w13, #0xf ; sub x8, x21, x18 ; umulh x9, x8, x22 ; cmp x26, x9 ; b.hi 1948
f3c madd x26, x26, x20, x18
f40 ldrb w13, [x12], #1 ; mov x9, x15 ; mov x8, x14 ; mov x10, x16 ; sub w15, w13, #0x30
f54 mov x11, x17 ; add x14, x14, #1 ; cmp w15, #10 ; add x15, x9, #1 ; add x16, x16, #1
f68 add x17, x17, #1 ; b.cc f28
```
At the head with the digit `i`: `x12 = t + i + 1`, `x14 = t + i + 3`, `x15 = t + i + 5`,
`x16 = t + i + 7`, `x17 = t + i + 10` (`t` the token's address).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New Q850.Seal

namespace Q850.Gat

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {s : Bool → State}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- The registers the parse's loops keep (`x0`-`x7`, `x19`-`x31`). -/
def KP (r : BitVec 5) : Prop := r.toNat < 8 ∨ 18 < r.toNat

theorem kp_ne {r : BitVec 5} (hr : KP r) (d : BitVec 5) (hd : 8 ≤ d.toNat ∧ d.toNat ≤ 18) : r ≠ d := by
  rintro rfl; unfold KP at hr; omega

theorem kp_hk (A dg t u : BitVec 5) (h1 : 8 ≤ dg.toNat ∧ dg.toNat ≤ 18) (h2 : 8 ≤ t.toNat ∧ t.toNat ≤ 18)
    (h3 : 8 ≤ u.toNat ∧ u.toNat ≤ 18) : ∀ r, KP r → r ≠ A → r ≠ dg ∧ r ≠ t ∧ r ≠ u :=
  fun r hr _ => ⟨kp_ne hr dg h1, kp_ne hr t h2, kp_ne hr u h3⟩

/-- The token's address plus `x`, plus one. -/
theorem tadd1 (A : BitVec 64) {x y : Nat} (h : x + 1 = y) :
    A + BitVec.ofNat 64 x + (0x001#12 : BitVec 12).zeroExtend 64 = A + BitVec.ofNat 64 y := by
  rw [show ((0x001#12 : BitVec 12).zeroExtend 64 : BitVec 64) = 1#64 by decide, addr_succ, h]

theorem tofs (A : BitVec 64) {x y : Nat} (h : x = y) : A + BitVec.ofNat 64 x = A + BitVec.ofNat 64 y := by
  rw [h]

/-- Loop 1's head invariant. -/
def I1 (p : DrvArgs) (i : Nat) (R : Bool → RegFile) : Prop :=
  ∀ b, (R b).read 12#5 = tokAddr p + BitVec.ofNat 64 (i + 1) ∧
    (R b).read 14#5 = tokAddr p + BitVec.ofNat 64 (i + 3) ∧
    (R b).read 15#5 = tokAddr p + BitVec.ofNat 64 (i + 5) ∧
    (R b).read 16#5 = tokAddr p + BitVec.ofNat 64 (i + 7) ∧
    (R b).read 17#5 = tokAddr p + BitVec.ofNat 64 (i + 10)

/-- Loop 1's exit pointers (`j` the non-digit). -/
def E1 (p : DrvArgs) (j : Nat) (R : Bool → RegFile) : Prop :=
  ∀ b, (R b).read 12#5 = tokAddr p + BitVec.ofNat 64 (j + 1) ∧
    (R b).read 8#5 = tokAddr p + BitVec.ofNat 64 (j + 2) ∧
    (R b).read 9#5 = tokAddr p + BitVec.ofNat 64 (j + 4) ∧
    (R b).read 10#5 = tokAddr p + BitVec.ofNat 64 (j + 6) ∧
    (R b).read 11#5 = tokAddr p + BitVec.ofNat 64 (j + 9)

/-- Loop 1's tail, `0x1001f40`-`0x1001f6c`. -/
theorem tail1 (he : TokEntry H E C env p s) {U : Bool → State} (htl : TokLike St) (m : Bool → Memory)
    (i : Nat) (Rn : Bool → RegFile) (psn : Bool → PState) (hi : i < (tokStr p).length)
    (hI : I1 p i Rn) (pRn : Pub Rn)
    (hW : WInv p s (gR p) (fun b => gst p (U b) (Rn b) (pcO (0xf28 + 24)) (psn b) (m b)))
    (kD : ∀ (R' : Bool → RegFile) (ps' : Bool → PState), isDig (tb p (i + 1)) →
        (∀ b, (R' b).read 13#5 = zb8 (tb p (i + 1))) → (∀ b r, KP r → (R' b).read r = (Rn b).read r) →
        Pub R' → I1 p (i + 1) R' →
        WInv p s (gR p) (fun b => gst p (U b) (R' b) (pcO 0xf28) (ps' b) (m b)) →
        TReach k St (fun b => gst p (U b) (R' b) (pcO 0xf28) (ps' b) (m b)) Q)
    (kN : ∀ (R' : Bool → RegFile) (ps' : Bool → PState), ¬ isDig (tb p (i + 1)) →
        (∀ b, (R' b).read 13#5 = zb8 (tb p (i + 1))) → (∀ b r, KP r → (R' b).read r = (Rn b).read r) →
        Pub R' → E1 p (i + 1) R' →
        WInv p s (gR p) (fun b => gst p (U b) (R' b) (pcO (0xf28 + 0x48)) (ps' b) (m b)) →
        TReach k St (fun b => gst p (U b) (R' b) (pcO (0xf28 + 0x48)) (ps' b) (m b)) Q) :
    TReach k St (fun b => gst p (U b) (Rn b) (pcO (0xf28 + 24)) (psn b) (m b)) Q := by
  let T := tokAddr p
  let ch := tb p (i + 1)
  -- ldrb w13, [x12], #1
  refine gldbP he htl 0xf40 13#5 12#5 (i + 1) Rn psn m rfl (by decide) rfl rfl (by decide) (by decide)
    (by decide) hi (fun b => (hI b).1) hW fun hW1 => ?_
  let R1 : Bool → RegFile := fun b => ((Rn b).write 12#5 (T + BitVec.ofNat 64 (i + 1 + 1))).write 13#5 (zb8 ch)
  have pR1 : Pub R1 := spub (R := fun b => (Rn b).write 12#5 (T + BitVec.ofNat 64 (i + 1 + 1)))
    (spub pRn _ _) 13#5 (zb8 ch)
  -- mov x9, x15
  let R2 : Bool → RegFile := fun b => (R1 b).write 9#5 (T + BitVec.ofNat 64 (i + 1 + 4))
  refine gstepR htl 0xf44 (.logicalShift .W64 .ORR (.gpr 9#5) .xzr (.gpr 15#5) .LSL 0) R1 R2 psn psn m rfl (by decide) (by simp) rfl (fun _ _ => rfl) hW1
    (fun b => by
      rw [exec_movx _ _ _ rfl rfl]; simp only [gst]
      rw [pc_add4 _ 0xf44 rfl, show (R1 b).read 15#5 = T + BitVec.ofNat 64 (i + 1 + 4) by
        simp (config := {decide := true}) only [R1, rd_write, if_false]
        rw [(hI b).2.2.1]])
    (spub pR1 _ _) fun hW2 => ?_
  -- mov x8, x14
  let R3 : Bool → RegFile := fun b => (R2 b).write 8#5 (T + BitVec.ofNat 64 (i + 1 + 2))
  refine gstepR htl 0xf48 (.logicalShift .W64 .ORR (.gpr 8#5) .xzr (.gpr 14#5) .LSL 0) R2 R3 psn psn m rfl (by decide) (by simp) rfl (fun _ _ => rfl) hW2
    (fun b => by
      rw [exec_movx _ _ _ rfl rfl]; simp only [gst]
      rw [pc_add4 _ 0xf48 rfl, show (R2 b).read 14#5 = T + BitVec.ofNat 64 (i + 1 + 2) by
        simp (config := {decide := true}) only [R2, R1, rd_write, if_false]
        rw [(hI b).2.1]])
    (spub (spub pR1 _ _) _ _) fun hW3 => ?_
  -- mov x10, x16
  let R4 : Bool → RegFile := fun b => (R3 b).write 10#5 (T + BitVec.ofNat 64 (i + 1 + 6))
  refine gstepR htl 0xf4c (.logicalShift .W64 .ORR (.gpr 10#5) .xzr (.gpr 16#5) .LSL 0) R3 R4 psn psn m rfl (by decide) (by simp) rfl (fun _ _ => rfl) hW3
    (fun b => by
      rw [exec_movx _ _ _ rfl rfl]; simp only [gst]
      rw [pc_add4 _ 0xf4c rfl, show (R3 b).read 16#5 = T + BitVec.ofNat 64 (i + 1 + 6) by
        simp (config := {decide := true}) only [R3, R2, R1, rd_write, if_false]
        rw [(hI b).2.2.2.1]])
    (spub (spub (spub pR1 _ _) _ _) _ _) fun hW4 => ?_
  have pR4 : Pub R4 := spub (spub (spub pR1 _ _) _ _) _ _
  -- sub w15, w13, #0x30
  let R5 : Bool → RegFile := fun b => (R4 b).write 15#5 (subwI (zb8 ch) 0x030#12)
  refine gstepR htl 0xf50 (.addSubImm .W32 .SUB (.gpr 15#5) (.gpr 13#5) 0x030#12 false) R4 R5 psn psn m rfl (by decide) (by simp) rfl (fun _ _ => rfl) hW4
    (fun b => by
      rw [exec_subwI _ _ _ _ rfl rfl]; simp only [gst]
      rw [pc_add4 _ 0xf50 rfl, show (R4 b).read 13#5 = zb8 ch by
        simp (config := {decide := true}) only [R4, R3, R2, R1, rd_write, if_false, if_true]])
    (spub pR4 _ _) fun hW5 => ?_
  -- mov x11, x17
  let R6 : Bool → RegFile := fun b => (R5 b).write 11#5 (T + BitVec.ofNat 64 (i + 1 + 9))
  refine gstepR htl 0xf54 (.logicalShift .W64 .ORR (.gpr 11#5) .xzr (.gpr 17#5) .LSL 0) R5 R6 psn psn m rfl (by decide) (by simp) rfl (fun _ _ => rfl) hW5
    (fun b => by
      rw [exec_movx _ _ _ rfl rfl]; simp only [gst]
      rw [pc_add4 _ 0xf54 rfl, show (R5 b).read 17#5 = T + BitVec.ofNat 64 (i + 1 + 9) by
        simp (config := {decide := true}) only [R5, R4, R3, R2, R1, rd_write, if_false]
        rw [(hI b).2.2.2.2]])
    (spub (spub pR4 _ _) _ _) fun hW6 => ?_
  have pR6 : Pub R6 := spub (spub pR4 _ _) _ _
  -- add x14, x14, #1
  let R7 : Bool → RegFile := fun b => (R6 b).write 14#5 (T + BitVec.ofNat 64 (i + 1 + 3))
  refine gstepR htl 0xf58 (.addSubImm .W64 .ADD (.gpr 14#5) (.gpr 14#5) 0x001#12 false) R6 R7 psn psn m rfl (by decide) (by simp) rfl (fun _ _ => rfl) hW6
    (fun b => by
      rw [exec_addi _ _ _ _ rfl rfl]; simp only [gst]
      rw [pc_add4 _ 0xf58 rfl, show (R6 b).read 14#5 = T + BitVec.ofNat 64 (i + 3) by
        simp (config := {decide := true}) only [R6, R5, R4, R3, R2, R1, rd_write, if_false]
        exact (hI b).2.1, tadd1 _ (x := i + 3) (y := i + 1 + 3) (by omega)])
    (spub pR6 _ _) fun hW7 => ?_
  -- cmp w15, #10
  let ps8 : Bool → PState := fun _ => flagsWI .SUBS (subwI (zb8 ch) 0x030#12) 0x00a#12
  refine gstepR htl 0xf5c (.addSubImm .W32 .SUBS .xzr (.gpr 15#5) 0x00a#12 false) R7 R7 psn ps8 m rfl (by decide) (by simp) rfl (fun _ _ => rfl) hW7
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl]; simp only [gst]
      rw [pc_add4 _ 0xf5c rfl, show (R7 b).read 15#5 = subwI (zb8 ch) 0x030#12 by
        simp (config := {decide := true}) only [R7, R6, R5, rd_write, if_false, if_true]])
    (spub pR6 _ _) fun hW8 => ?_
  have pR7 : Pub R7 := spub pR6 _ _
  -- add x15, x9, #1
  let R8 : Bool → RegFile := fun b => (R7 b).write 15#5 (T + BitVec.ofNat 64 (i + 1 + 5))
  refine gstepR htl 0xf60 (.addSubImm .W64 .ADD (.gpr 15#5) (.gpr 9#5) 0x001#12 false) R7 R8 ps8 ps8 m rfl (by decide) (by simp) rfl (fun _ _ => rfl) hW8
    (fun b => by
      rw [exec_addi _ _ _ _ rfl rfl]; simp only [gst]
      rw [pc_add4 _ 0xf60 rfl, show (R7 b).read 9#5 = T + BitVec.ofNat 64 (i + 1 + 4) by
        simp (config := {decide := true}) only [R7, R6, R5, R4, R3, R2, rd_write, if_false, if_true],
        tadd1 _ (x := i + 1 + 4) (y := i + 1 + 5) (by omega)])
    (spub pR7 _ _) fun hW9 => ?_
  -- add x16, x16, #1
  let R9 : Bool → RegFile := fun b => (R8 b).write 16#5 (T + BitVec.ofNat 64 (i + 1 + 7))
  refine gstepR htl 0xf64 (.addSubImm .W64 .ADD (.gpr 16#5) (.gpr 16#5) 0x001#12 false) R8 R9 ps8 ps8 m rfl (by decide) (by simp) rfl (fun _ _ => rfl) hW9
    (fun b => by
      rw [exec_addi _ _ _ _ rfl rfl]; simp only [gst]
      rw [pc_add4 _ 0xf64 rfl, show (R8 b).read 16#5 = T + BitVec.ofNat 64 (i + 7) by
        simp (config := {decide := true}) only [R8, R7, R6, R5, R4, R3, R2, R1, rd_write, if_false]
        exact (hI b).2.2.2.1, tadd1 _ (x := i + 7) (y := i + 1 + 7) (by omega)])
    (spub (spub pR7 _ _) _ _) fun hW10 => ?_
  -- add x17, x17, #1
  let R10 : Bool → RegFile := fun b => (R9 b).write 17#5 (T + BitVec.ofNat 64 (i + 1 + 10))
  have pR10 : Pub R10 := spub (spub (spub pR7 _ _) _ _) _ _
  refine gstepR htl 0xf68 (.addSubImm .W64 .ADD (.gpr 17#5) (.gpr 17#5) 0x001#12 false) R9 R10 ps8 ps8 m rfl (by decide) (by simp) rfl (fun _ _ => rfl) hW10
    (fun b => by
      rw [exec_addi _ _ _ _ rfl rfl]; simp only [gst]
      rw [pc_add4 _ 0xf68 rfl, show (R9 b).read 17#5 = T + BitVec.ofNat 64 (i + 10) by
        simp (config := {decide := true}) only [R9, R8, R7, R6, R5, R4, R3, R2, R1, rd_write, if_false]
        exact (hI b).2.2.2.2, tadd1 _ (x := i + 10) (y := i + 1 + 10) (by omega)])
    pR10 fun hW11 => ?_
  -- facts on R10
  have e13 : ∀ b, (R10 b).read 13#5 = zb8 ch := fun b => by
    simp (config := {decide := true}) only [R10, R9, R8, R7, R6, R5, R4, R3, R2, R1, rd_write, if_false,
      if_true]
  have ek : ∀ b r, KP r → (R10 b).read r = (Rn b).read r := fun b r hr => by
    simp only [R10, R9, R8, R7, R6, R5, R4, R3, R2, R1, rd_write,
      if_neg (kp_ne hr 17#5 (by decide)), if_neg (kp_ne hr 16#5 (by decide)),
      if_neg (kp_ne hr 15#5 (by decide)), if_neg (kp_ne hr 14#5 (by decide)),
      if_neg (kp_ne hr 11#5 (by decide)), if_neg (kp_ne hr 10#5 (by decide)),
      if_neg (kp_ne hr 9#5 (by decide)), if_neg (kp_ne hr 8#5 (by decide)),
      if_neg (kp_ne hr 13#5 (by decide)), if_neg (kp_ne hr 12#5 (by decide))]
  have hcc : ∀ b, ConditionHolds .CC (ps8 b) = decide (isDig ch) := fun b => cc_dig ch
  by_cases hdc : isDig ch
  · have hT : ∀ b, ConditionHolds .CC (ps8 b) = true := fun b => by rw [hcc b]; exact decide_eq_true hdc
    refine gstepP htl 0xf6c (.bCond .CC 0xffffffffffffffbc#64) R10 R10 ps8 ps8 m (pcO 0xf28) rfl (by decide) (by simp) rfl (fun _ _ => rfl)
      hW11 (fun b => by
        rw [exec_bcond]; simp only [gst, hT b, if_true]
        rw [show pcO 0xf6c + 0xffffffffffffffbc#64 = pcO 0xf28 by decide])
      pR10 fun hW12 => kD R10 ps8 hdc e13 ek pR10 (fun b => ⟨?_, ?_, ?_, ?_, ?_⟩) hW12
    all_goals simp (config := {decide := true}) only [R10, R9, R8, R7, R6, R5, R4, R3, R2, R1, rd_write,
      if_false, if_true]
    all_goals exact tofs _ (by omega)
  · have hT : ∀ b, ConditionHolds .CC (ps8 b) = false := fun b => by rw [hcc b]; exact decide_eq_false hdc
    refine gstepR htl 0xf6c (.bCond .CC 0xffffffffffffffbc#64) R10 R10 ps8 ps8 m rfl (by decide) (by simp) rfl (fun _ _ => rfl)
      hW11 (fun b => by
        rw [exec_bcond]; simp only [gst, hT b, Bool.false_eq_true, if_false]
        rw [pc_add4 _ 0xf6c rfl])
      pR10 fun hW12 => kN R10 ps8 hdc e13 ek pR10 (fun b => ⟨?_, ?_, ?_, ?_, ?_⟩) hW12
    all_goals simp (config := {decide := true}) only [R10, R9, R8, R7, R6, R5, R4, R3, R2, R1, rd_write,
      if_false, if_true]
    all_goals exact tofs _ (by omega)

end Q850.Gat

end
end

section
section
/-!
# q850 `gather:` parse: the tails of loops 2 (`0x1001ff4`) and 3 (`0x1002050`)

Loop 2 (nonce length, `x27`; byte `w15`), head invariant `I2`: `x8 = t + i + 1`, `x9 = t + i + 3`,
`x10 = t + i + 5`, `x11 = t + i + 8`.
```
ff4 ldrb w15, [x8], #1 ; mov x12, x9 ; mov x13, x10 ; mov x14, x11 ; sub w9, w15, #0x30
1008 add x10, x10, #1 ; add x11, x11, #1 ; cmp w9, #10 ; add x9, x12, #1 ; b.cc fdc
```
Loop 3 (ad length, `x28`; byte `w9`), `I3`: `x12 = t + i + 1`, `x13 = t + i + 3`, `x14 = t + i + 6`.
```
1050 ldrb w9, [x12], #1 ; mov x8, x13 ; mov x10, x14 ; add x13, x13, #1 ; sub w11, w9, #0x30
1064 add x14, x14, #1 ; cmp w11, #10 ; b.cc 1038
```
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New Q850.Seal

namespace Q850.Gat

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {s : Bool → State}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

def I2 (p : DrvArgs) (i : Nat) (R : Bool → RegFile) : Prop :=
  ∀ b, (R b).read 8#5 = tokAddr p + BitVec.ofNat 64 (i + 1) ∧
    (R b).read 9#5 = tokAddr p + BitVec.ofNat 64 (i + 3) ∧
    (R b).read 10#5 = tokAddr p + BitVec.ofNat 64 (i + 5) ∧
    (R b).read 11#5 = tokAddr p + BitVec.ofNat 64 (i + 8)

def E2 (p : DrvArgs) (j : Nat) (R : Bool → RegFile) : Prop :=
  ∀ b, (R b).read 8#5 = tokAddr p + BitVec.ofNat 64 (j + 1) ∧
    (R b).read 12#5 = tokAddr p + BitVec.ofNat 64 (j + 2) ∧
    (R b).read 13#5 = tokAddr p + BitVec.ofNat 64 (j + 4) ∧
    (R b).read 14#5 = tokAddr p + BitVec.ofNat 64 (j + 7)

def I3 (p : DrvArgs) (i : Nat) (R : Bool → RegFile) : Prop :=
  ∀ b, (R b).read 12#5 = tokAddr p + BitVec.ofNat 64 (i + 1) ∧
    (R b).read 13#5 = tokAddr p + BitVec.ofNat 64 (i + 3) ∧
    (R b).read 14#5 = tokAddr p + BitVec.ofNat 64 (i + 6)

def E3 (p : DrvArgs) (j : Nat) (R : Bool → RegFile) : Prop :=
  ∀ b, (R b).read 12#5 = tokAddr p + BitVec.ofNat 64 (j + 1) ∧
    (R b).read 8#5 = tokAddr p + BitVec.ofNat 64 (j + 2) ∧
    (R b).read 10#5 = tokAddr p + BitVec.ofNat 64 (j + 5)

/-- Loop 2's tail. -/
theorem tail2 (he : TokEntry H E C env p s) {U : Bool → State} (htl : TokLike St) (m : Bool → Memory)
    (i : Nat) (Rn : Bool → RegFile) (psn : Bool → PState) (hi : i < (tokStr p).length)
    (hI : I2 p i Rn) (pRn : Pub Rn)
    (hW : WInv p s (gR p) (fun b => gst p (U b) (Rn b) (pcO (0xfdc + 24)) (psn b) (m b)))
    (kD : ∀ (R' : Bool → RegFile) (ps' : Bool → PState), isDig (tb p (i + 1)) →
        (∀ b, (R' b).read 15#5 = zb8 (tb p (i + 1))) → (∀ b r, KP r → (R' b).read r = (Rn b).read r) →
        Pub R' → I2 p (i + 1) R' →
        WInv p s (gR p) (fun b => gst p (U b) (R' b) (pcO 0xfdc) (ps' b) (m b)) →
        TReach k St (fun b => gst p (U b) (R' b) (pcO 0xfdc) (ps' b) (m b)) Q)
    (kN : ∀ (R' : Bool → RegFile) (ps' : Bool → PState), ¬ isDig (tb p (i + 1)) →
        (∀ b, (R' b).read 15#5 = zb8 (tb p (i + 1))) → (∀ b r, KP r → (R' b).read r = (Rn b).read r) →
        Pub R' → E2 p (i + 1) R' →
        WInv p s (gR p) (fun b => gst p (U b) (R' b) (pcO (0xfdc + 0x40)) (ps' b) (m b)) →
        TReach k St (fun b => gst p (U b) (R' b) (pcO (0xfdc + 0x40)) (ps' b) (m b)) Q) :
    TReach k St (fun b => gst p (U b) (Rn b) (pcO (0xfdc + 24)) (psn b) (m b)) Q := by
  let T := tokAddr p
  let ch := tb p (i + 1)
  -- ldrb w15, [x8], #1
  refine gldbP he htl 0xff4 15#5 8#5 (i + 1) Rn psn m rfl (by decide) rfl rfl (by decide) (by decide)
    (by decide) hi (fun b => (hI b).1) hW fun hW1 => ?_
  let R1 : Bool → RegFile := fun b => ((Rn b).write 8#5 (T + BitVec.ofNat 64 (i + 1 + 1))).write 15#5 (zb8 ch)
  have pR1 : Pub R1 := spub (R := fun b => (Rn b).write 8#5 (T + BitVec.ofNat 64 (i + 1 + 1)))
    (spub pRn _ _) 15#5 (zb8 ch)
  -- mov x12, x9
  let R2 : Bool → RegFile := fun b => (R1 b).write 12#5 (T + BitVec.ofNat 64 (i + 1 + 2))
  refine gstepR htl 0xff8 (.logicalShift .W64 .ORR (.gpr 12#5) .xzr (.gpr 9#5) .LSL 0) R1 R2 psn psn m rfl
    (by decide) (by simp) rfl (fun _ _ => rfl) hW1
    (fun b => by
      rw [exec_movx _ _ _ rfl rfl]; simp only [gst]
      rw [pc_add4 _ 0xff8 rfl, show (R1 b).read 9#5 = T + BitVec.ofNat 64 (i + 1 + 2) by
        simp (config := {decide := true}) only [R1, rd_write, if_false]
        rw [(hI b).2.1]])
    (spub pR1 _ _) fun hW2 => ?_
  -- mov x13, x10
  let R3 : Bool → RegFile := fun b => (R2 b).write 13#5 (T + BitVec.ofNat 64 (i + 1 + 4))
  refine gstepR htl 0xffc (.logicalShift .W64 .ORR (.gpr 13#5) .xzr (.gpr 10#5) .LSL 0) R2 R3 psn psn m rfl
    (by decide) (by simp) rfl (fun _ _ => rfl) hW2
    (fun b => by
      rw [exec_movx _ _ _ rfl rfl]; simp only [gst]
      rw [pc_add4 _ 0xffc rfl, show (R2 b).read 10#5 = T + BitVec.ofNat 64 (i + 1 + 4) by
        simp (config := {decide := true}) only [R2, R1, rd_write, if_false]
        rw [(hI b).2.2.1]])
    (spub (spub pR1 _ _) _ _) fun hW3 => ?_
  -- mov x14, x11
  let R4 : Bool → RegFile := fun b => (R3 b).write 14#5 (T + BitVec.ofNat 64 (i + 1 + 7))
  have pR4 : Pub R4 := spub (spub (spub pR1 _ _) _ _) _ _
  refine gstepR htl 0x1000 (.logicalShift .W64 .ORR (.gpr 14#5) .xzr (.gpr 11#5) .LSL 0) R3 R4 psn psn m rfl
    (by decide) (by simp) rfl (fun _ _ => rfl) hW3
    (fun b => by
      rw [exec_movx _ _ _ rfl rfl]; simp only [gst]
      rw [pc_add4 _ 0x1000 rfl, show (R3 b).read 11#5 = T + BitVec.ofNat 64 (i + 1 + 7) by
        simp (config := {decide := true}) only [R3, R2, R1, rd_write, if_false]
        rw [(hI b).2.2.2]])
    pR4 fun hW4 => ?_
  -- sub w9, w15, #0x30
  let R5 : Bool → RegFile := fun b => (R4 b).write 9#5 (subwI (zb8 ch) 0x030#12)
  refine gstepR htl 0x1004 (.addSubImm .W32 .SUB (.gpr 9#5) (.gpr 15#5) 0x030#12 false) R4 R5 psn psn m rfl
    (by decide) (by simp) rfl (fun _ _ => rfl) hW4
    (fun b => by
      rw [exec_subwI _ _ _ _ rfl rfl]; simp only [gst]
      rw [pc_add4 _ 0x1004 rfl, show (R4 b).read 15#5 = zb8 ch by
        simp (config := {decide := true}) only [R4, R3, R2, R1, rd_write, if_false, if_true]])
    (spub pR4 _ _) fun hW5 => ?_
  -- add x10, x10, #1
  let R6 : Bool → RegFile := fun b => (R5 b).write 10#5 (T + BitVec.ofNat 64 (i + 1 + 5))
  refine gstepR htl 0x1008 (.addSubImm .W64 .ADD (.gpr 10#5) (.gpr 10#5) 0x001#12 false) R5 R6 psn psn m rfl
    (by decide) (by simp) rfl (fun _ _ => rfl) hW5
    (fun b => by
      rw [exec_addi _ _ _ _ rfl rfl]; simp only [gst]
      rw [pc_add4 _ 0x1008 rfl, show (R5 b).read 10#5 = T + BitVec.ofNat 64 (i + 5) by
        simp (config := {decide := true}) only [R5, R4, R3, R2, R1, rd_write, if_false]
        exact (hI b).2.2.1, tadd1 _ (x := i + 5) (y := i + 1 + 5) (by omega)])
    (spub (spub pR4 _ _) _ _) fun hW6 => ?_
  -- add x11, x11, #1
  let R7 : Bool → RegFile := fun b => (R6 b).write 11#5 (T + BitVec.ofNat 64 (i + 1 + 8))
  have pR7 : Pub R7 := spub (spub (spub pR4 _ _) _ _) _ _
  refine gstepR htl 0x100c (.addSubImm .W64 .ADD (.gpr 11#5) (.gpr 11#5) 0x001#12 false) R6 R7 psn psn m rfl
    (by decide) (by simp) rfl (fun _ _ => rfl) hW6
    (fun b => by
      rw [exec_addi _ _ _ _ rfl rfl]; simp only [gst]
      rw [pc_add4 _ 0x100c rfl, show (R6 b).read 11#5 = T + BitVec.ofNat 64 (i + 8) by
        simp (config := {decide := true}) only [R6, R5, R4, R3, R2, R1, rd_write, if_false]
        exact (hI b).2.2.2, tadd1 _ (x := i + 8) (y := i + 1 + 8) (by omega)])
    pR7 fun hW7 => ?_
  -- cmp w9, #10
  let ps8 : Bool → PState := fun _ => flagsWI .SUBS (subwI (zb8 ch) 0x030#12) 0x00a#12
  refine gstepR htl 0x1010 (.addSubImm .W32 .SUBS .xzr (.gpr 9#5) 0x00a#12 false) R7 R7 psn ps8 m rfl
    (by decide) (by simp) rfl (fun _ _ => rfl) hW7
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl]; simp only [gst]
      rw [pc_add4 _ 0x1010 rfl, show (R7 b).read 9#5 = subwI (zb8 ch) 0x030#12 by
        simp (config := {decide := true}) only [R7, R6, R5, rd_write, if_false, if_true]])
    pR7 fun hW8 => ?_
  -- add x9, x12, #1
  let R8 : Bool → RegFile := fun b => (R7 b).write 9#5 (T + BitVec.ofNat 64 (i + 1 + 3))
  have pR8 : Pub R8 := spub pR7 _ _
  refine gstepR htl 0x1014 (.addSubImm .W64 .ADD (.gpr 9#5) (.gpr 12#5) 0x001#12 false) R7 R8 ps8 ps8 m rfl
    (by decide) (by simp) rfl (fun _ _ => rfl) hW8
    (fun b => by
      rw [exec_addi _ _ _ _ rfl rfl]; simp only [gst]
      rw [pc_add4 _ 0x1014 rfl, show (R7 b).read 12#5 = T + BitVec.ofNat 64 (i + 1 + 2) by
        simp (config := {decide := true}) only [R7, R6, R5, R4, R3, R2, rd_write, if_false, if_true],
        tadd1 _ (x := i + 1 + 2) (y := i + 1 + 3) (by omega)])
    pR8 fun hW9 => ?_
  have e15 : ∀ b, (R8 b).read 15#5 = zb8 ch := fun b => by
    simp (config := {decide := true}) only [R8, R7, R6, R5, R4, R3, R2, R1, rd_write, if_false, if_true]
  have ek : ∀ b r, KP r → (R8 b).read r = (Rn b).read r := fun b r hr => by
    simp only [R8, R7, R6, R5, R4, R3, R2, R1, rd_write,
      if_neg (kp_ne hr 9#5 (by decide)), if_neg (kp_ne hr 10#5 (by decide)),
      if_neg (kp_ne hr 11#5 (by decide)), if_neg (kp_ne hr 12#5 (by decide)),
      if_neg (kp_ne hr 13#5 (by decide)), if_neg (kp_ne hr 14#5 (by decide)),
      if_neg (kp_ne hr 15#5 (by decide)), if_neg (kp_ne hr 8#5 (by decide))]
  have hcc : ∀ b, ConditionHolds .CC (ps8 b) = decide (isDig ch) := fun b => cc_dig ch
  by_cases hdc : isDig ch
  · have hT : ∀ b, ConditionHolds .CC (ps8 b) = true := fun b => by rw [hcc b]; exact decide_eq_true hdc
    refine gstepP htl 0x1018 (.bCond .CC 0xffffffffffffffc4#64) R8 R8 ps8 ps8 m (pcO 0xfdc) rfl (by decide)
      (by simp) rfl (fun _ _ => rfl) hW9 (fun b => by
        rw [exec_bcond]; simp only [gst, hT b, if_true]
        rw [show pcO 0x1018 + 0xffffffffffffffc4#64 = pcO 0xfdc by decide])
      pR8 fun hW10 => kD R8 ps8 hdc e15 ek pR8 (fun b => ⟨?_, ?_, ?_, ?_⟩) hW10
    all_goals simp (config := {decide := true}) only [R8, R7, R6, R5, R4, R3, R2, R1, rd_write,
      if_false, if_true]
    all_goals exact tofs _ (by omega)
  · have hT : ∀ b, ConditionHolds .CC (ps8 b) = false := fun b => by rw [hcc b]; exact decide_eq_false hdc
    refine gstepR htl 0x1018 (.bCond .CC 0xffffffffffffffc4#64) R8 R8 ps8 ps8 m rfl (by decide)
      (by simp) rfl (fun _ _ => rfl) hW9 (fun b => by
        rw [exec_bcond]; simp only [gst, hT b, Bool.false_eq_true, if_false]
        rw [pc_add4 _ 0x1018 rfl])
      pR8 fun hW10 => kN R8 ps8 hdc e15 ek pR8 (fun b => ⟨?_, ?_, ?_, ?_⟩) hW10
    all_goals simp (config := {decide := true}) only [R8, R7, R6, R5, R4, R3, R2, R1, rd_write,
      if_false, if_true]
    all_goals exact tofs _ (by omega)

/-- Loop 3's tail. -/
theorem tail3 (he : TokEntry H E C env p s) {U : Bool → State} (htl : TokLike St) (m : Bool → Memory)
    (i : Nat) (Rn : Bool → RegFile) (psn : Bool → PState) (hi : i < (tokStr p).length)
    (hI : I3 p i Rn) (pRn : Pub Rn)
    (hW : WInv p s (gR p) (fun b => gst p (U b) (Rn b) (pcO (0x1038 + 24)) (psn b) (m b)))
    (kD : ∀ (R' : Bool → RegFile) (ps' : Bool → PState), isDig (tb p (i + 1)) →
        (∀ b, (R' b).read 9#5 = zb8 (tb p (i + 1))) → (∀ b r, KP r → (R' b).read r = (Rn b).read r) →
        Pub R' → I3 p (i + 1) R' →
        WInv p s (gR p) (fun b => gst p (U b) (R' b) (pcO 0x1038) (ps' b) (m b)) →
        TReach k St (fun b => gst p (U b) (R' b) (pcO 0x1038) (ps' b) (m b)) Q)
    (kN : ∀ (R' : Bool → RegFile) (ps' : Bool → PState), ¬ isDig (tb p (i + 1)) →
        (∀ b, (R' b).read 9#5 = zb8 (tb p (i + 1))) → (∀ b r, KP r → (R' b).read r = (Rn b).read r) →
        Pub R' → E3 p (i + 1) R' →
        WInv p s (gR p) (fun b => gst p (U b) (R' b) (pcO (0x1038 + 0x38)) (ps' b) (m b)) →
        TReach k St (fun b => gst p (U b) (R' b) (pcO (0x1038 + 0x38)) (ps' b) (m b)) Q) :
    TReach k St (fun b => gst p (U b) (Rn b) (pcO (0x1038 + 24)) (psn b) (m b)) Q := by
  let T := tokAddr p
  let ch := tb p (i + 1)
  -- ldrb w9, [x12], #1
  refine gldbP he htl 0x1050 9#5 12#5 (i + 1) Rn psn m rfl (by decide) rfl rfl (by decide) (by decide)
    (by decide) hi (fun b => (hI b).1) hW fun hW1 => ?_
  let R1 : Bool → RegFile := fun b => ((Rn b).write 12#5 (T + BitVec.ofNat 64 (i + 1 + 1))).write 9#5 (zb8 ch)
  have pR1 : Pub R1 := spub (R := fun b => (Rn b).write 12#5 (T + BitVec.ofNat 64 (i + 1 + 1)))
    (spub pRn _ _) 9#5 (zb8 ch)
  -- mov x8, x13
  let R2 : Bool → RegFile := fun b => (R1 b).write 8#5 (T + BitVec.ofNat 64 (i + 1 + 2))
  refine gstepR htl 0x1054 (.logicalShift .W64 .ORR (.gpr 8#5) .xzr (.gpr 13#5) .LSL 0) R1 R2 psn psn m rfl
    (by decide) (by simp) rfl (fun _ _ => rfl) hW1
    (fun b => by
      rw [exec_movx _ _ _ rfl rfl]; simp only [gst]
      rw [pc_add4 _ 0x1054 rfl, show (R1 b).read 13#5 = T + BitVec.ofNat 64 (i + 1 + 2) by
        simp (config := {decide := true}) only [R1, rd_write, if_false]
        rw [(hI b).2.1]])
    (spub pR1 _ _) fun hW2 => ?_
  -- mov x10, x14
  let R3 : Bool → RegFile := fun b => (R2 b).write 10#5 (T + BitVec.ofNat 64 (i + 1 + 5))
  refine gstepR htl 0x1058 (.logicalShift .W64 .ORR (.gpr 10#5) .xzr (.gpr 14#5) .LSL 0) R2 R3 psn psn m rfl
    (by decide) (by simp) rfl (fun _ _ => rfl) hW2
    (fun b => by
      rw [exec_movx _ _ _ rfl rfl]; simp only [gst]
      rw [pc_add4 _ 0x1058 rfl, show (R2 b).read 14#5 = T + BitVec.ofNat 64 (i + 1 + 5) by
        simp (config := {decide := true}) only [R2, R1, rd_write, if_false]
        rw [(hI b).2.2]])
    (spub (spub pR1 _ _) _ _) fun hW3 => ?_
  -- add x13, x13, #1
  let R4 : Bool → RegFile := fun b => (R3 b).write 13#5 (T + BitVec.ofNat 64 (i + 1 + 3))
  have pR4 : Pub R4 := spub (spub (spub pR1 _ _) _ _) _ _
  refine gstepR htl 0x105c (.addSubImm .W64 .ADD (.gpr 13#5) (.gpr 13#5) 0x001#12 false) R3 R4 psn psn m rfl
    (by decide) (by simp) rfl (fun _ _ => rfl) hW3
    (fun b => by
      rw [exec_addi _ _ _ _ rfl rfl]; simp only [gst]
      rw [pc_add4 _ 0x105c rfl, show (R3 b).read 13#5 = T + BitVec.ofNat 64 (i + 3) by
        simp (config := {decide := true}) only [R3, R2, R1, rd_write, if_false]
        exact (hI b).2.1, tadd1 _ (x := i + 3) (y := i + 1 + 3) (by omega)])
    pR4 fun hW4 => ?_
  -- sub w11, w9, #0x30
  let R5 : Bool → RegFile := fun b => (R4 b).write 11#5 (subwI (zb8 ch) 0x030#12)
  refine gstepR htl 0x1060 (.addSubImm .W32 .SUB (.gpr 11#5) (.gpr 9#5) 0x030#12 false) R4 R5 psn psn m rfl
    (by decide) (by simp) rfl (fun _ _ => rfl) hW4
    (fun b => by
      rw [exec_subwI _ _ _ _ rfl rfl]; simp only [gst]
      rw [pc_add4 _ 0x1060 rfl, show (R4 b).read 9#5 = zb8 ch by
        simp (config := {decide := true}) only [R4, R3, R2, R1, rd_write, if_false, if_true]])
    (spub pR4 _ _) fun hW5 => ?_
  -- add x14, x14, #1
  let R6 : Bool → RegFile := fun b => (R5 b).write 14#5 (T + BitVec.ofNat 64 (i + 1 + 6))
  have pR6 : Pub R6 := spub (spub pR4 _ _) _ _
  refine gstepR htl 0x1064 (.addSubImm .W64 .ADD (.gpr 14#5) (.gpr 14#5) 0x001#12 false) R5 R6 psn psn m rfl
    (by decide) (by simp) rfl (fun _ _ => rfl) hW5
    (fun b => by
      rw [exec_addi _ _ _ _ rfl rfl]; simp only [gst]
      rw [pc_add4 _ 0x1064 rfl, show (R5 b).read 14#5 = T + BitVec.ofNat 64 (i + 6) by
        simp (config := {decide := true}) only [R5, R4, R3, R2, R1, rd_write, if_false]
        exact (hI b).2.2, tadd1 _ (x := i + 6) (y := i + 1 + 6) (by omega)])
    pR6 fun hW6 => ?_
  -- cmp w11, #10
  let ps7 : Bool → PState := fun _ => flagsWI .SUBS (subwI (zb8 ch) 0x030#12) 0x00a#12
  refine gstepR htl 0x1068 (.addSubImm .W32 .SUBS .xzr (.gpr 11#5) 0x00a#12 false) R6 R6 psn ps7 m rfl
    (by decide) (by simp) rfl (fun _ _ => rfl) hW6
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl]; simp only [gst]
      rw [pc_add4 _ 0x1068 rfl, show (R6 b).read 11#5 = subwI (zb8 ch) 0x030#12 by
        simp (config := {decide := true}) only [R6, R5, rd_write, if_false, if_true]])
    pR6 fun hW7 => ?_
  have e9 : ∀ b, (R6 b).read 9#5 = zb8 ch := fun b => by
    simp (config := {decide := true}) only [R6, R5, R4, R3, R2, R1, rd_write, if_false, if_true]
  have ek : ∀ b r, KP r → (R6 b).read r = (Rn b).read r := fun b r hr => by
    simp only [R6, R5, R4, R3, R2, R1, rd_write,
      if_neg (kp_ne hr 9#5 (by decide)), if_neg (kp_ne hr 10#5 (by decide)),
      if_neg (kp_ne hr 11#5 (by decide)), if_neg (kp_ne hr 12#5 (by decide)),
      if_neg (kp_ne hr 13#5 (by decide)), if_neg (kp_ne hr 14#5 (by decide)),
      if_neg (kp_ne hr 8#5 (by decide))]
  have hcc : ∀ b, ConditionHolds .CC (ps7 b) = decide (isDig ch) := fun b => cc_dig ch
  by_cases hdc : isDig ch
  · have hT : ∀ b, ConditionHolds .CC (ps7 b) = true := fun b => by rw [hcc b]; exact decide_eq_true hdc
    refine gstepP htl 0x106c (.bCond .CC 0xffffffffffffffcc#64) R6 R6 ps7 ps7 m (pcO 0x1038) rfl (by decide)
      (by simp) rfl (fun _ _ => rfl) hW7 (fun b => by
        rw [exec_bcond]; simp only [gst, hT b, if_true]
        rw [show pcO 0x106c + 0xffffffffffffffcc#64 = pcO 0x1038 by decide])
      pR6 fun hW8 => kD R6 ps7 hdc e9 ek pR6 (fun b => ⟨?_, ?_, ?_⟩) hW8
    all_goals simp (config := {decide := true}) only [R6, R5, R4, R3, R2, R1, rd_write,
      if_false, if_true]
    all_goals exact tofs _ (by omega)
  · have hT : ∀ b, ConditionHolds .CC (ps7 b) = false := fun b => by rw [hcc b]; exact decide_eq_false hdc
    refine gstepR htl 0x106c (.bCond .CC 0xffffffffffffffcc#64) R6 R6 ps7 ps7 m rfl (by decide)
      (by simp) rfl (fun _ _ => rfl) hW7 (fun b => by
        rw [exec_bcond]; simp only [gst, hT b, Bool.false_eq_true, if_false]
        rw [pc_add4 _ 0x106c rfl])
      pR6 fun hW8 => kN R6 ps7 hdc e9 ek pR6 (fun b => ⟨?_, ?_, ?_⟩) hW8
    all_goals simp (config := {decide := true}) only [R6, R5, R4, R3, R2, R1, rd_write,
      if_false, if_true]
    all_goals exact tofs _ (by omega)

end Q850.Gat

end
end

section
section
/-!
# q850 `gather:` parse: the tails of loops 4 (`0x10020a4`) and 5 (`0x10020f0`)

Loop 4 (in length, `x19`; byte `w11`), `I4`: `x8 = t + i + 1`, `x10 = t + i + 4`.
```
10a4 ldrb w11, [x8], #1 ; mov x9, x10 ; sub w10, w11, #0x30 ; cmp w10, #10 ; add x10, x9, #1
10b8 b.cc 108c
```
Loop 5 (tag length, `x23`; byte `w8`), `I5`: `x9 = t + i + 2`.
```
10f0 ldurb w8, [x9, #-1] ; add x9, x9, #1 ; sub w10, w8, #0x30 ; cmp w10, #10 ; b.cc 10d8
```
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New Q850.Seal

namespace Q850.Gat

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {s : Bool → State}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

def I4 (p : DrvArgs) (i : Nat) (R : Bool → RegFile) : Prop :=
  ∀ b, (R b).read 8#5 = tokAddr p + BitVec.ofNat 64 (i + 1) ∧
    (R b).read 10#5 = tokAddr p + BitVec.ofNat 64 (i + 4)

def E4 (p : DrvArgs) (j : Nat) (R : Bool → RegFile) : Prop :=
  ∀ b, (R b).read 8#5 = tokAddr p + BitVec.ofNat 64 (j + 1) ∧
    (R b).read 9#5 = tokAddr p + BitVec.ofNat 64 (j + 3)

def I5 (p : DrvArgs) (i : Nat) (R : Bool → RegFile) : Prop :=
  ∀ b, (R b).read 9#5 = tokAddr p + BitVec.ofNat 64 (i + 2)

theorem tsub1 (A : BitVec 64) (x : Nat) :
    A + BitVec.ofNat 64 (x + 1) + 0xffffffffffffffff#64 = A + BitVec.ofNat 64 x := by
  rw [← addr_succ A x, BitVec.add_assoc,
    show (1#64 + 0xffffffffffffffff#64 : BitVec 64) = 0#64 by decide, BitVec.add_zero]

/-- Loop 4's tail. -/
theorem tail4 (he : TokEntry H E C env p s) {U : Bool → State} (htl : TokLike St) (m : Bool → Memory)
    (i : Nat) (Rn : Bool → RegFile) (psn : Bool → PState) (hi : i < (tokStr p).length)
    (hI : I4 p i Rn) (pRn : Pub Rn)
    (hW : WInv p s (gR p) (fun b => gst p (U b) (Rn b) (pcO (0x108c + 24)) (psn b) (m b)))
    (kD : ∀ (R' : Bool → RegFile) (ps' : Bool → PState), isDig (tb p (i + 1)) →
        (∀ b, (R' b).read 11#5 = zb8 (tb p (i + 1))) → (∀ b r, KP r → (R' b).read r = (Rn b).read r) →
        Pub R' → I4 p (i + 1) R' →
        WInv p s (gR p) (fun b => gst p (U b) (R' b) (pcO 0x108c) (ps' b) (m b)) →
        TReach k St (fun b => gst p (U b) (R' b) (pcO 0x108c) (ps' b) (m b)) Q)
    (kN : ∀ (R' : Bool → RegFile) (ps' : Bool → PState), ¬ isDig (tb p (i + 1)) →
        (∀ b, (R' b).read 11#5 = zb8 (tb p (i + 1))) → (∀ b r, KP r → (R' b).read r = (Rn b).read r) →
        Pub R' → E4 p (i + 1) R' →
        WInv p s (gR p) (fun b => gst p (U b) (R' b) (pcO (0x108c + 0x30)) (ps' b) (m b)) →
        TReach k St (fun b => gst p (U b) (R' b) (pcO (0x108c + 0x30)) (ps' b) (m b)) Q) :
    TReach k St (fun b => gst p (U b) (Rn b) (pcO (0x108c + 24)) (psn b) (m b)) Q := by
  let T := tokAddr p
  let ch := tb p (i + 1)
  -- ldrb w11, [x8], #1
  refine gldbP he htl 0x10a4 11#5 8#5 (i + 1) Rn psn m rfl (by decide) rfl rfl (by decide) (by decide)
    (by decide) hi (fun b => (hI b).1) hW fun hW1 => ?_
  let R1 : Bool → RegFile := fun b => ((Rn b).write 8#5 (T + BitVec.ofNat 64 (i + 1 + 1))).write 11#5 (zb8 ch)
  have pR1 : Pub R1 := spub (R := fun b => (Rn b).write 8#5 (T + BitVec.ofNat 64 (i + 1 + 1)))
    (spub pRn _ _) 11#5 (zb8 ch)
  -- mov x9, x10
  let R2 : Bool → RegFile := fun b => (R1 b).write 9#5 (T + BitVec.ofNat 64 (i + 1 + 3))
  refine gstepR htl 0x10a8 (.logicalShift .W64 .ORR (.gpr 9#5) .xzr (.gpr 10#5) .LSL 0) R1 R2 psn psn m rfl
    (by decide) (by simp) rfl (fun _ _ => rfl) hW1
    (fun b => by
      rw [exec_movx _ _ _ rfl rfl]; simp only [gst]
      rw [pc_add4 _ 0x10a8 rfl, show (R1 b).read 10#5 = T + BitVec.ofNat 64 (i + 1 + 3) by
        simp (config := {decide := true}) only [R1, rd_write, if_false]
        rw [(hI b).2]])
    (spub pR1 _ _) fun hW2 => ?_
  have pR2 : Pub R2 := spub pR1 _ _
  -- sub w10, w11, #0x30
  let R3 : Bool → RegFile := fun b => (R2 b).write 10#5 (subwI (zb8 ch) 0x030#12)
  refine gstepR htl 0x10ac (.addSubImm .W32 .SUB (.gpr 10#5) (.gpr 11#5) 0x030#12 false) R2 R3 psn psn m rfl
    (by decide) (by simp) rfl (fun _ _ => rfl) hW2
    (fun b => by
      rw [exec_subwI _ _ _ _ rfl rfl]; simp only [gst]
      rw [pc_add4 _ 0x10ac rfl, show (R2 b).read 11#5 = zb8 ch by
        simp (config := {decide := true}) only [R2, R1, rd_write, if_false, if_true]])
    (spub pR2 _ _) fun hW3 => ?_
  have pR3 : Pub R3 := spub pR2 _ _
  -- cmp w10, #10
  let ps4 : Bool → PState := fun _ => flagsWI .SUBS (subwI (zb8 ch) 0x030#12) 0x00a#12
  refine gstepR htl 0x10b0 (.addSubImm .W32 .SUBS .xzr (.gpr 10#5) 0x00a#12 false) R3 R3 psn ps4 m rfl
    (by decide) (by simp) rfl (fun _ _ => rfl) hW3
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl]; simp only [gst]
      rw [pc_add4 _ 0x10b0 rfl, show (R3 b).read 10#5 = subwI (zb8 ch) 0x030#12 by
        simp (config := {decide := true}) only [R3, rd_write, if_true]])
    pR3 fun hW4 => ?_
  -- add x10, x9, #1
  let R4 : Bool → RegFile := fun b => (R3 b).write 10#5 (T + BitVec.ofNat 64 (i + 1 + 4))
  have pR4 : Pub R4 := spub pR3 _ _
  refine gstepR htl 0x10b4 (.addSubImm .W64 .ADD (.gpr 10#5) (.gpr 9#5) 0x001#12 false) R3 R4 ps4 ps4 m rfl
    (by decide) (by simp) rfl (fun _ _ => rfl) hW4
    (fun b => by
      rw [exec_addi _ _ _ _ rfl rfl]; simp only [gst]
      rw [pc_add4 _ 0x10b4 rfl, show (R3 b).read 9#5 = T + BitVec.ofNat 64 (i + 1 + 3) by
        simp (config := {decide := true}) only [R3, R2, rd_write, if_false, if_true],
        tadd1 _ (x := i + 1 + 3) (y := i + 1 + 4) (by omega)])
    pR4 fun hW5 => ?_
  have e11 : ∀ b, (R4 b).read 11#5 = zb8 ch := fun b => by
    simp (config := {decide := true}) only [R4, R3, R2, R1, rd_write, if_false, if_true]
  have ek : ∀ b r, KP r → (R4 b).read r = (Rn b).read r := fun b r hr => by
    simp only [R4, R3, R2, R1, rd_write,
      if_neg (kp_ne hr 9#5 (by decide)), if_neg (kp_ne hr 10#5 (by decide)),
      if_neg (kp_ne hr 11#5 (by decide)), if_neg (kp_ne hr 8#5 (by decide))]
  have hcc : ∀ b, ConditionHolds .CC (ps4 b) = decide (isDig ch) := fun b => cc_dig ch
  by_cases hdc : isDig ch
  · have hT : ∀ b, ConditionHolds .CC (ps4 b) = true := fun b => by rw [hcc b]; exact decide_eq_true hdc
    refine gstepP htl 0x10b8 (.bCond .CC 0xffffffffffffffd4#64) R4 R4 ps4 ps4 m (pcO 0x108c) rfl (by decide)
      (by simp) rfl (fun _ _ => rfl) hW5 (fun b => by
        rw [exec_bcond]; simp only [gst, hT b, if_true]
        rw [show pcO 0x10b8 + 0xffffffffffffffd4#64 = pcO 0x108c by decide])
      pR4 fun hW6 => kD R4 ps4 hdc e11 ek pR4 (fun b => ⟨?_, ?_⟩) hW6
    all_goals simp (config := {decide := true}) only [R4, R3, R2, R1, rd_write, if_false, if_true]
    all_goals exact tofs _ (by omega)
  · have hT : ∀ b, ConditionHolds .CC (ps4 b) = false := fun b => by rw [hcc b]; exact decide_eq_false hdc
    refine gstepR htl 0x10b8 (.bCond .CC 0xffffffffffffffd4#64) R4 R4 ps4 ps4 m rfl (by decide)
      (by simp) rfl (fun _ _ => rfl) hW5 (fun b => by
        rw [exec_bcond]; simp only [gst, hT b, Bool.false_eq_true, if_false]
        rw [pc_add4 _ 0x10b8 rfl])
      pR4 fun hW6 => kN R4 ps4 hdc e11 ek pR4 (fun b => ⟨?_, ?_⟩) hW6
    all_goals simp (config := {decide := true}) only [R4, R3, R2, R1, rd_write, if_false, if_true]
    all_goals exact tofs _ (by omega)

/-- Loop 5's tail. -/
theorem tail5 (he : TokEntry H E C env p s) {U : Bool → State} (htl : TokLike St) (m : Bool → Memory)
    (i : Nat) (Rn : Bool → RegFile) (psn : Bool → PState) (hi : i < (tokStr p).length)
    (hI : I5 p i Rn) (pRn : Pub Rn)
    (hW : WInv p s (gR p) (fun b => gst p (U b) (Rn b) (pcO (0x10d8 + 24)) (psn b) (m b)))
    (kD : ∀ (R' : Bool → RegFile) (ps' : Bool → PState), isDig (tb p (i + 1)) →
        (∀ b, (R' b).read 8#5 = zb8 (tb p (i + 1))) → (∀ b r, KP r → (R' b).read r = (Rn b).read r) →
        Pub R' → I5 p (i + 1) R' →
        WInv p s (gR p) (fun b => gst p (U b) (R' b) (pcO 0x10d8) (ps' b) (m b)) →
        TReach k St (fun b => gst p (U b) (R' b) (pcO 0x10d8) (ps' b) (m b)) Q)
    (kN : ∀ (R' : Bool → RegFile) (ps' : Bool → PState), ¬ isDig (tb p (i + 1)) →
        (∀ b, (R' b).read 8#5 = zb8 (tb p (i + 1))) → (∀ b r, KP r → (R' b).read r = (Rn b).read r) →
        Pub R' → I5 p (i + 1) R' →
        WInv p s (gR p) (fun b => gst p (U b) (R' b) (pcO (0x10d8 + 0x2c)) (ps' b) (m b)) →
        TReach k St (fun b => gst p (U b) (R' b) (pcO (0x10d8 + 0x2c)) (ps' b) (m b)) Q) :
    TReach k St (fun b => gst p (U b) (Rn b) (pcO (0x10d8 + 24)) (psn b) (m b)) Q := by
  let T := tokAddr p
  let ch := tb p (i + 1)
  -- ldurb w8, [x9, #-1]
  refine gldb he htl 0x10f0 8#5 9#5 (.UnscaledOffset (.gpr 9#5) 0xffffffffffffffff#64)
    0xffffffffffffffff#64 (i + 1) Rn psn m rfl (by decide) (Or.inr rfl) rfl rfl (by decide) hi
    (fun b => by rw [(hI b)]; exact tsub1 _ _) hW fun hW1 => ?_
  let R1 : Bool → RegFile := fun b => (Rn b).write 8#5 (zb8 ch)
  have pR1 : Pub R1 := spub pRn _ _
  -- add x9, x9, #1
  let R2 : Bool → RegFile := fun b => (R1 b).write 9#5 (T + BitVec.ofNat 64 (i + 1 + 2))
  refine gstepR htl 0x10f4 (.addSubImm .W64 .ADD (.gpr 9#5) (.gpr 9#5) 0x001#12 false) R1 R2 psn psn m rfl
    (by decide) (by simp) rfl (fun _ _ => rfl) hW1
    (fun b => by
      rw [exec_addi _ _ _ _ rfl rfl]; simp only [gst]
      rw [pc_add4 _ 0x10f4 rfl, show (R1 b).read 9#5 = T + BitVec.ofNat 64 (i + 2) by
        simp (config := {decide := true}) only [R1, rd_write, if_false]
        exact hI b, tadd1 _ (x := i + 2) (y := i + 1 + 2) (by omega)])
    (spub pR1 _ _) fun hW2 => ?_
  have pR2 : Pub R2 := spub pR1 _ _
  -- sub w10, w8, #0x30
  let R3 : Bool → RegFile := fun b => (R2 b).write 10#5 (subwI (zb8 ch) 0x030#12)
  have pR3 : Pub R3 := spub pR2 _ _
  refine gstepR htl 0x10f8 (.addSubImm .W32 .SUB (.gpr 10#5) (.gpr 8#5) 0x030#12 false) R2 R3 psn psn m rfl
    (by decide) (by simp) rfl (fun _ _ => rfl) hW2
    (fun b => by
      rw [exec_subwI _ _ _ _ rfl rfl]; simp only [gst]
      rw [pc_add4 _ 0x10f8 rfl, show (R2 b).read 8#5 = zb8 ch by
        simp (config := {decide := true}) only [R2, R1, rd_write, if_false, if_true]])
    pR3 fun hW3 => ?_
  -- cmp w10, #10
  let ps4 : Bool → PState := fun _ => flagsWI .SUBS (subwI (zb8 ch) 0x030#12) 0x00a#12
  refine gstepR htl 0x10fc (.addSubImm .W32 .SUBS .xzr (.gpr 10#5) 0x00a#12 false) R3 R3 psn ps4 m rfl
    (by decide) (by simp) rfl (fun _ _ => rfl) hW3
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl]; simp only [gst]
      rw [pc_add4 _ 0x10fc rfl, show (R3 b).read 10#5 = subwI (zb8 ch) 0x030#12 by
        simp (config := {decide := true}) only [R3, rd_write, if_true]])
    pR3 fun hW4 => ?_
  have e8 : ∀ b, (R3 b).read 8#5 = zb8 ch := fun b => by
    simp (config := {decide := true}) only [R3, R2, R1, rd_write, if_false, if_true]
  have ek : ∀ b r, KP r → (R3 b).read r = (Rn b).read r := fun b r hr => by
    simp only [R3, R2, R1, rd_write,
      if_neg (kp_ne hr 9#5 (by decide)), if_neg (kp_ne hr 10#5 (by decide)),
      if_neg (kp_ne hr 8#5 (by decide))]
  have hI' : I5 p (i + 1) R3 := fun b => by
    simp (config := {decide := true}) only [R3, R2, rd_write, if_false, if_true]
    rfl
  have hcc : ∀ b, ConditionHolds .CC (ps4 b) = decide (isDig ch) := fun b => cc_dig ch
  by_cases hdc : isDig ch
  · have hT : ∀ b, ConditionHolds .CC (ps4 b) = true := fun b => by rw [hcc b]; exact decide_eq_true hdc
    exact gstepP htl 0x1100 (.bCond .CC 0xffffffffffffffd8#64) R3 R3 ps4 ps4 m (pcO 0x10d8) rfl (by decide)
      (by simp) rfl (fun _ _ => rfl) hW4 (fun b => by
        rw [exec_bcond]; simp only [gst, hT b, if_true]
        rw [show pcO 0x1100 + 0xffffffffffffffd8#64 = pcO 0x10d8 by decide])
      pR3 fun hW5 => kD R3 ps4 hdc e8 ek pR3 hI' hW5
  · have hT : ∀ b, ConditionHolds .CC (ps4 b) = false := fun b => by rw [hcc b]; exact decide_eq_false hdc
    exact gstepR htl 0x1100 (.bCond .CC 0xffffffffffffffd8#64) R3 R3 ps4 ps4 m rfl (by decide)
      (by simp) rfl (fun _ _ => rfl) hW4 (fun b => by
        rw [exec_bcond]; simp only [gst, hT b, Bool.false_eq_true, if_false]
        rw [pc_add4 _ 0x1100 rfl])
      pR3 fun hW5 => kN R3 ps4 hdc e8 ek pR3 hI' hW5

end Q850.Gat

end
end

section
section
/-! # q850 `gather:` parse: the five digit loops, instances of `gloop` -/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New Q850.Seal

namespace Q850.Gat

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {s : Bool → State}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- Loop 1 (`0xf28`). -/
theorem loop1 (he : TokEntry H E C env p s) {U : Bool → State} (htl : TokLike St) (m : Bool → Memory)
    (hF : ∀ (Rf : Bool → RegFile) (psf : Bool → PState), Pub Rf →
      WInv p s (gR p) (fun b => gst p (U b) (Rf b) (pcO 0x1948) (psf b) (m b)) →
      TReach k St (fun b => gst p (U b) (Rf b) (pcO 0x1948) (psf b) (m b)) Q) :
    ∀ (n i x : Nat) (Ra : Bool → RegFile) (ps : Bool → PState),
    (tokStr p).length - i ≤ n → i < (tokStr p).length → isDig (tb p i) → x ≤ maxLen →
    (∀ b, (Ra b).read 13#5 = zb8 (tb p i)) → (∀ b, (Ra b).read 21#5 = 0x10000000000#64) →
    (∀ b, (Ra b).read 22#5 = 0x199999999999999a#64) → (∀ b, (Ra b).read 20#5 = 10#64) →
    (∀ b, (Ra b).read 26#5 = BitVec.ofNat 64 x) → I1 p i Ra → Pub Ra →
    WInv p s (gR p) (fun b => gst p (U b) (Ra b) (pcO 0xf28) (ps b) (m b)) →
    (∀ (x' j : Nat) (Rn : Bool → RegFile) (psn : Bool → PState),
      digits maxLen x true ((tokStr p).drop i) = some (x', true, (tokStr p).drop j) →
      i < j → j ≤ (tokStr p).length → ¬ isDig (tb p j) → x' ≤ maxLen →
      (∀ b, (Rn b).read 26#5 = BitVec.ofNat 64 x') → (∀ b, (Rn b).read 13#5 = zb8 (tb p j)) → E1 p j Rn →
      (∀ b r, KP r → r ≠ 26#5 → (Rn b).read r = (Ra b).read r) → Pub Rn →
      WInv p s (gR p) (fun b => gst p (U b) (Rn b) (pcO (0xf28 + 0x48)) (psn b) (m b)) →
      TReach k St (fun b => gst p (U b) (Rn b) (pcO (0xf28 + 0x48)) (psn b) (m b)) Q) →
    TReach k St (fun b => gst p (U b) (Ra b) (pcO 0xf28) (ps b) (m b)) Q := by
  have hI : ∀ i (Ra Rn : Bool → RegFile), I1 p i Ra →
      (∀ b r, r ≠ 18#5 → r ≠ 8#5 → r ≠ 9#5 → r ≠ 26#5 → (Rn b).read r = (Ra b).read r) → I1 p i Rn :=
    fun i Ra Rn h hag b => by
      rw [hag b 12#5 (by decide) (by decide) (by decide) (by decide), hag b 14#5 (by decide) (by decide) (by decide) (by decide), hag b 15#5 (by decide) (by decide) (by decide) (by decide), hag b 16#5 (by decide) (by decide) (by decide) (by decide), hag b 17#5 (by decide) (by decide) (by decide) (by decide)]
      exact h b
  exact gloop he htl 0xf28 0x48 13#5 18#5 8#5 9#5 26#5 0xa10#64 m rfl rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
    KP (by unfold KP; decide) (by unfold KP; decide) (by unfold KP; decide) (by unfold KP; decide)
    (kp_hk _ _ _ _ (by decide) (by decide) (by decide))
    (fun i R => I1 p i R) (fun j R => E1 p j R) hI hF
    (fun i Rn psn hi hIn pRn hW kD kN => tail1 he htl m i Rn psn hi hIn pRn hW kD kN)

/-- Loop 2 (`0xfdc`). -/
theorem loop2 (he : TokEntry H E C env p s) {U : Bool → State} (htl : TokLike St) (m : Bool → Memory)
    (hF : ∀ (Rf : Bool → RegFile) (psf : Bool → PState), Pub Rf →
      WInv p s (gR p) (fun b => gst p (U b) (Rf b) (pcO 0x1948) (psf b) (m b)) →
      TReach k St (fun b => gst p (U b) (Rf b) (pcO 0x1948) (psf b) (m b)) Q) :
    ∀ (n i x : Nat) (Ra : Bool → RegFile) (ps : Bool → PState),
    (tokStr p).length - i ≤ n → i < (tokStr p).length → isDig (tb p i) → x ≤ maxLen →
    (∀ b, (Ra b).read 15#5 = zb8 (tb p i)) → (∀ b, (Ra b).read 21#5 = 0x10000000000#64) →
    (∀ b, (Ra b).read 22#5 = 0x199999999999999a#64) → (∀ b, (Ra b).read 20#5 = 10#64) →
    (∀ b, (Ra b).read 27#5 = BitVec.ofNat 64 x) → I2 p i Ra → Pub Ra →
    WInv p s (gR p) (fun b => gst p (U b) (Ra b) (pcO 0xfdc) (ps b) (m b)) →
    (∀ (x' j : Nat) (Rn : Bool → RegFile) (psn : Bool → PState),
      digits maxLen x true ((tokStr p).drop i) = some (x', true, (tokStr p).drop j) →
      i < j → j ≤ (tokStr p).length → ¬ isDig (tb p j) → x' ≤ maxLen →
      (∀ b, (Rn b).read 27#5 = BitVec.ofNat 64 x') → (∀ b, (Rn b).read 15#5 = zb8 (tb p j)) → E2 p j Rn →
      (∀ b r, KP r → r ≠ 27#5 → (Rn b).read r = (Ra b).read r) → Pub Rn →
      WInv p s (gR p) (fun b => gst p (U b) (Rn b) (pcO (0xfdc + 0x40)) (psn b) (m b)) →
      TReach k St (fun b => gst p (U b) (Rn b) (pcO (0xfdc + 0x40)) (psn b) (m b)) Q) →
    TReach k St (fun b => gst p (U b) (Ra b) (pcO 0xfdc) (ps b) (m b)) Q := by
  have hI : ∀ i (Ra Rn : Bool → RegFile), I2 p i Ra →
      (∀ b r, r ≠ 16#5 → r ≠ 12#5 → r ≠ 12#5 → r ≠ 27#5 → (Rn b).read r = (Ra b).read r) → I2 p i Rn :=
    fun i Ra Rn h hag b => by
      rw [hag b 8#5 (by decide) (by decide) (by decide) (by decide), hag b 9#5 (by decide) (by decide) (by decide) (by decide), hag b 10#5 (by decide) (by decide) (by decide) (by decide), hag b 11#5 (by decide) (by decide) (by decide) (by decide)]
      exact h b
  exact gloop he htl 0xfdc 0x40 15#5 16#5 12#5 12#5 27#5 0x95c#64 m rfl rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
    KP (by unfold KP; decide) (by unfold KP; decide) (by unfold KP; decide) (by unfold KP; decide)
    (kp_hk _ _ _ _ (by decide) (by decide) (by decide))
    (fun i R => I2 p i R) (fun j R => E2 p j R) hI hF
    (fun i Rn psn hi hIn pRn hW kD kN => tail2 he htl m i Rn psn hi hIn pRn hW kD kN)

/-- Loop 3 (`0x1038`). -/
theorem loop3 (he : TokEntry H E C env p s) {U : Bool → State} (htl : TokLike St) (m : Bool → Memory)
    (hF : ∀ (Rf : Bool → RegFile) (psf : Bool → PState), Pub Rf →
      WInv p s (gR p) (fun b => gst p (U b) (Rf b) (pcO 0x1948) (psf b) (m b)) →
      TReach k St (fun b => gst p (U b) (Rf b) (pcO 0x1948) (psf b) (m b)) Q) :
    ∀ (n i x : Nat) (Ra : Bool → RegFile) (ps : Bool → PState),
    (tokStr p).length - i ≤ n → i < (tokStr p).length → isDig (tb p i) → x ≤ maxLen →
    (∀ b, (Ra b).read 9#5 = zb8 (tb p i)) → (∀ b, (Ra b).read 21#5 = 0x10000000000#64) →
    (∀ b, (Ra b).read 22#5 = 0x199999999999999a#64) → (∀ b, (Ra b).read 20#5 = 10#64) →
    (∀ b, (Ra b).read 28#5 = BitVec.ofNat 64 x) → I3 p i Ra → Pub Ra →
    WInv p s (gR p) (fun b => gst p (U b) (Ra b) (pcO 0x1038) (ps b) (m b)) →
    (∀ (x' j : Nat) (Rn : Bool → RegFile) (psn : Bool → PState),
      digits maxLen x true ((tokStr p).drop i) = some (x', true, (tokStr p).drop j) →
      i < j → j ≤ (tokStr p).length → ¬ isDig (tb p j) → x' ≤ maxLen →
      (∀ b, (Rn b).read 28#5 = BitVec.ofNat 64 x') → (∀ b, (Rn b).read 9#5 = zb8 (tb p j)) → E3 p j Rn →
      (∀ b r, KP r → r ≠ 28#5 → (Rn b).read r = (Ra b).read r) → Pub Rn →
      WInv p s (gR p) (fun b => gst p (U b) (Rn b) (pcO (0x1038 + 0x38)) (psn b) (m b)) →
      TReach k St (fun b => gst p (U b) (Rn b) (pcO (0x1038 + 0x38)) (psn b) (m b)) Q) →
    TReach k St (fun b => gst p (U b) (Ra b) (pcO 0x1038) (ps b) (m b)) Q := by
  have hI : ∀ i (Ra Rn : Bool → RegFile), I3 p i Ra →
      (∀ b r, r ≠ 11#5 → r ≠ 8#5 → r ≠ 8#5 → r ≠ 28#5 → (Rn b).read r = (Ra b).read r) → I3 p i Rn :=
    fun i Ra Rn h hag b => by
      rw [hag b 12#5 (by decide) (by decide) (by decide) (by decide), hag b 13#5 (by decide) (by decide) (by decide) (by decide), hag b 14#5 (by decide) (by decide) (by decide) (by decide)]
      exact h b
  exact gloop he htl 0x1038 0x38 9#5 11#5 8#5 8#5 28#5 0x900#64 m rfl rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
    KP (by unfold KP; decide) (by unfold KP; decide) (by unfold KP; decide) (by unfold KP; decide)
    (kp_hk _ _ _ _ (by decide) (by decide) (by decide))
    (fun i R => I3 p i R) (fun j R => E3 p j R) hI hF
    (fun i Rn psn hi hIn pRn hW kD kN => tail3 he htl m i Rn psn hi hIn pRn hW kD kN)

/-- Loop 4 (`0x108c`). -/
theorem loop4 (he : TokEntry H E C env p s) {U : Bool → State} (htl : TokLike St) (m : Bool → Memory)
    (hF : ∀ (Rf : Bool → RegFile) (psf : Bool → PState), Pub Rf →
      WInv p s (gR p) (fun b => gst p (U b) (Rf b) (pcO 0x1948) (psf b) (m b)) →
      TReach k St (fun b => gst p (U b) (Rf b) (pcO 0x1948) (psf b) (m b)) Q) :
    ∀ (n i x : Nat) (Ra : Bool → RegFile) (ps : Bool → PState),
    (tokStr p).length - i ≤ n → i < (tokStr p).length → isDig (tb p i) → x ≤ maxLen →
    (∀ b, (Ra b).read 11#5 = zb8 (tb p i)) → (∀ b, (Ra b).read 21#5 = 0x10000000000#64) →
    (∀ b, (Ra b).read 22#5 = 0x199999999999999a#64) → (∀ b, (Ra b).read 20#5 = 10#64) →
    (∀ b, (Ra b).read 19#5 = BitVec.ofNat 64 x) → I4 p i Ra → Pub Ra →
    WInv p s (gR p) (fun b => gst p (U b) (Ra b) (pcO 0x108c) (ps b) (m b)) →
    (∀ (x' j : Nat) (Rn : Bool → RegFile) (psn : Bool → PState),
      digits maxLen x true ((tokStr p).drop i) = some (x', true, (tokStr p).drop j) →
      i < j → j ≤ (tokStr p).length → ¬ isDig (tb p j) → x' ≤ maxLen →
      (∀ b, (Rn b).read 19#5 = BitVec.ofNat 64 x') → (∀ b, (Rn b).read 11#5 = zb8 (tb p j)) → E4 p j Rn →
      (∀ b r, KP r → r ≠ 19#5 → (Rn b).read r = (Ra b).read r) → Pub Rn →
      WInv p s (gR p) (fun b => gst p (U b) (Rn b) (pcO (0x108c + 0x30)) (psn b) (m b)) →
      TReach k St (fun b => gst p (U b) (Rn b) (pcO (0x108c + 0x30)) (psn b) (m b)) Q) →
    TReach k St (fun b => gst p (U b) (Ra b) (pcO 0x108c) (ps b) (m b)) Q := by
  have hI : ∀ i (Ra Rn : Bool → RegFile), I4 p i Ra →
      (∀ b r, r ≠ 12#5 → r ≠ 9#5 → r ≠ 9#5 → r ≠ 19#5 → (Rn b).read r = (Ra b).read r) → I4 p i Rn :=
    fun i Ra Rn h hag b => by
      rw [hag b 8#5 (by decide) (by decide) (by decide) (by decide), hag b 10#5 (by decide) (by decide) (by decide) (by decide)]
      exact h b
  exact gloop he htl 0x108c 0x30 11#5 12#5 9#5 9#5 19#5 0x8ac#64 m rfl rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
    KP (by unfold KP; decide) (by unfold KP; decide) (by unfold KP; decide) (by unfold KP; decide)
    (kp_hk _ _ _ _ (by decide) (by decide) (by decide))
    (fun i R => I4 p i R) (fun j R => E4 p j R) hI hF
    (fun i Rn psn hi hIn pRn hW kD kN => tail4 he htl m i Rn psn hi hIn pRn hW kD kN)

/-- Loop 5 (`0x10d8`). -/
theorem loop5 (he : TokEntry H E C env p s) {U : Bool → State} (htl : TokLike St) (m : Bool → Memory)
    (hF : ∀ (Rf : Bool → RegFile) (psf : Bool → PState), Pub Rf →
      WInv p s (gR p) (fun b => gst p (U b) (Rf b) (pcO 0x1948) (psf b) (m b)) →
      TReach k St (fun b => gst p (U b) (Rf b) (pcO 0x1948) (psf b) (m b)) Q) :
    ∀ (n i x : Nat) (Ra : Bool → RegFile) (ps : Bool → PState),
    (tokStr p).length - i ≤ n → i < (tokStr p).length → isDig (tb p i) → x ≤ maxLen →
    (∀ b, (Ra b).read 8#5 = zb8 (tb p i)) → (∀ b, (Ra b).read 21#5 = 0x10000000000#64) →
    (∀ b, (Ra b).read 22#5 = 0x199999999999999a#64) → (∀ b, (Ra b).read 20#5 = 10#64) →
    (∀ b, (Ra b).read 23#5 = BitVec.ofNat 64 x) → I5 p i Ra → Pub Ra →
    WInv p s (gR p) (fun b => gst p (U b) (Ra b) (pcO 0x10d8) (ps b) (m b)) →
    (∀ (x' j : Nat) (Rn : Bool → RegFile) (psn : Bool → PState),
      digits maxLen x true ((tokStr p).drop i) = some (x', true, (tokStr p).drop j) →
      i < j → j ≤ (tokStr p).length → ¬ isDig (tb p j) → x' ≤ maxLen →
      (∀ b, (Rn b).read 23#5 = BitVec.ofNat 64 x') → (∀ b, (Rn b).read 8#5 = zb8 (tb p j)) → I5 p j Rn →
      (∀ b r, KP r → r ≠ 23#5 → (Rn b).read r = (Ra b).read r) → Pub Rn →
      WInv p s (gR p) (fun b => gst p (U b) (Rn b) (pcO (0x10d8 + 0x2c)) (psn b) (m b)) →
      TReach k St (fun b => gst p (U b) (Rn b) (pcO (0x10d8 + 0x2c)) (psn b) (m b)) Q) →
    TReach k St (fun b => gst p (U b) (Ra b) (pcO 0x10d8) (ps b) (m b)) Q := by
  have hI : ∀ i (Ra Rn : Bool → RegFile), I5 p i Ra →
      (∀ b r, r ≠ 10#5 → r ≠ 8#5 → r ≠ 8#5 → r ≠ 23#5 → (Rn b).read r = (Ra b).read r) → I5 p i Rn :=
    fun i Ra Rn h hag b => by rw [hag b 9#5 (by decide) (by decide) (by decide) (by decide)]; exact h b
  exact gloop he htl 0x10d8 0x2c 8#5 10#5 8#5 8#5 23#5 0x860#64 m rfl rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
    KP (by unfold KP; decide) (by unfold KP; decide) (by unfold KP; decide) (by unfold KP; decide)
    (kp_hk _ _ _ _ (by decide) (by decide) (by decide))
    (fun i R => I5 p i R) (fun j R => I5 p j R) hI hF
    (fun i Rn psn hi hIn pRn hW kD kN => tail5 he htl m i Rn psn hi hIn pRn hW kD kN)

end Q850.Gat

end
end

section
section
/-!
# q850 `gather:` parse: the specification side, and two generic straight-line pieces

* `gBody`, `parse_gather`, `field_ok0`, `gspec`: `parseTok` of a `gather:` token from its five fields.
* `gcolon`: `cmp wc, #':' ; b.ne tgt`.
* `ghead`: `ldrb wc, [xP, #off] ; sub wt, wc, #0x3a ; cmn wt, #10 ; b.cc tgt ; mov xA, xzr`
  (a field's first byte must be a digit).
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New Q850.Seal

namespace Q850.Gat

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {s : Bool → State}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

/-- `parseTok`'s `gather:` branch. -/
def gBody (r : Bytes) : Option Tok := do
  let (vs, r) ← fields 5 (ascii ':' :: r)
  let ip ← inplaceTail r
  match vs with
  | [s, n, ad, i, tl] => pure (.gather s n ad i tl ip)
  | _ => none

theorem parse_gather {t0 r : Bytes} (h : t0.takeWhile (· ≠ 0#8) = litGather ++ r) :
    parseTok t0 = gBody r := by
  have h' : t0.takeWhile (fun x => decide (x ≠ (0 : BitVec 8))) = litGather ++ r := h
  unfold parseTok
  rw [h']
  rfl

/-- A field ending at the token's end. -/
theorem field_ok0 {jp j x' : Nat} (hjp : jp < (tokStr p).length) (hc : tb p jp = 0x3a#8)
    (hd : isDig (tb p (jp + 1))) (hj : j ≤ (tokStr p).length) (hcj : tb p j = 0#8)
    (hs : digits maxLen 0 true ((tokStr p).drop (jp + 1)) = some (x', true, (tokStr p).drop j)) :
    field maxLen ((tokStr p).drop jp) = some (x', (tokStr p).drop j) := by
  rw [field_some_loop maxLen_ge9 hjp hc hd hs, List.length_drop,
    show (tokStr p).length - ((tokStr p).length - j) = j by omega, if_pos (Or.inl hcj)]

theorem drop6 {r : Bytes} (hr : tokStr p = litGather ++ r) : (tokStr p).drop 6 = ascii ':' :: r := by
  rw [hr]; rfl

/-- **The specification**: the five fields and the in-place tail give `parseTok`. -/
theorem gspec {r : Bytes} (hr : tokStr p = litGather ++ r) {j1 j2 j3 j4 j5 si nl ad il tl : Nat}
    {ip : Bool}
    (f1 : field maxLen ((tokStr p).drop 6) = some (si, (tokStr p).drop j1))
    (f2 : field maxLen ((tokStr p).drop j1) = some (nl, (tokStr p).drop j2))
    (f3 : field maxLen ((tokStr p).drop j2) = some (ad, (tokStr p).drop j3))
    (f4 : field maxLen ((tokStr p).drop j3) = some (il, (tokStr p).drop j4))
    (f5 : field maxLen ((tokStr p).drop j4) = some (tl, (tokStr p).drop j5))
    (hip : inplaceTail ((tokStr p).drop j5) = some ip) :
    parseTok p.tok = some (.gather si nl ad il tl ip) := by
  have h5 : fields 5 ((tokStr p).drop 6) = some ([si, nl, ad, il, tl], (tokStr p).drop j5) :=
    fields_snoc 4 _ [si, nl, ad, il] _ tl _
      (fields_snoc 3 _ [si, nl, ad] _ il _
        (fields_snoc 2 _ [si, nl] _ ad _
          (fields_snoc 1 _ [si] _ nl _
            (fields_snoc 0 _ [] _ si _ rfl f1) f2) f3) f4) f5
  have ht : p.tok.takeWhile (· ≠ 0#8) = litGather ++ r := hr
  rw [parse_gather ht]
  unfold gBody
  rw [← drop6 hr, h5]
  simp only [Option.bind_eq_bind, Option.bind_some, hip]
  rfl

/-- `cmp wc, #':' ; b.ne tgt`. -/
theorem gcolon {Rg : BitVec 64 → Prop} {U : Bool → State} (htl : TokLike St) (o : Nat) (c : BitVec 5)
    (offn tgt : BitVec 64) (Ra : Bool → RegFile) (ps : Bool → PState) (m : Bool → Memory)
    (d0 : decode (word o) = some (.addSubImm .W32 .SUBS .xzr (.gpr c) 0x03a#12 false))
    (d1 : decode (word (o + 4)) = some (.bCond .NE offn))
    (hr1 : 0x760 ≤ o) (hr2 : o + 8 ≤ 0x1948) (h4 : o % 4 = 0) (hc31 : (c == 31#5) = false)
    (ch : BitVec 8) (hcv : ∀ b, (Ra b).read c = zb8 ch) (hpub : Pub Ra)
    (htgt : pcO (o + 4) + offn = tgt)
    (hW : WInv p s Rg (fun b => gst p (U b) (Ra b) (pcO o) (ps b) (m b)))
    (hF : ∀ psf : Bool → PState, WInv p s Rg (fun b => gst p (U b) (Ra b) tgt (psf b) (m b)) →
      TReach k St (fun b => gst p (U b) (Ra b) tgt (psf b) (m b)) Q)
    (h : ch = 0x3a#8 → ∀ psn : Bool → PState,
      WInv p s Rg (fun b => gst p (U b) (Ra b) (pcO (o + 4 + 4)) (psn b) (m b)) →
      TReach k St (fun b => gst p (U b) (Ra b) (pcO (o + 4 + 4)) (psn b) (m b)) Q) :
    TReach k St (fun b => gst p (U b) (Ra b) (pcO o) (ps b) (m b)) Q := by
  let psA : Bool → PState := fun _ => flagsWI .SUBS (zb8 ch) 0x03a#12
  refine gstepR htl o _ Ra Ra ps psA m d0 ⟨by omega, by omega, by omega, by omega⟩ (by simp) rfl
    (fun _ _ => rfl) hW
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inl rfl) _ _ hc31]; simp only [gst]; rw [pc_add4 _ o rfl, hcv b])
    hpub fun hW1 => ?_
  have hne : ∀ b, ConditionHolds .NE (psA b) = decide (ch ≠ 0x3a#8) := fun b => Q796.b_ne3a ch
  by_cases hc : ch ≠ 0x3a#8
  · have hT : ∀ b, ConditionHolds .NE (psA b) = true := fun b => by rw [hne b]; exact decide_eq_true hc
    exact gstepP htl (o + 4) _ Ra Ra psA psA m tgt d1 ⟨by omega, by omega, by omega, by omega⟩
      (by simp) rfl (fun _ _ => rfl) hW1 (fun b => by
        rw [exec_bcond]; simp only [gst, hT b, if_true]; rw [htgt])
      hpub (hF psA)
  · have hT : ∀ b, ConditionHolds .NE (psA b) = false := fun b => by rw [hne b]; exact decide_eq_false hc
    exact gstepR htl (o + 4) _ Ra Ra psA psA m d1 ⟨by omega, by omega, by omega, by omega⟩
      (by simp) rfl (fun _ _ => rfl) hW1 (fun b => by
        rw [exec_bcond]; simp only [gst, hT b, Bool.false_eq_true, if_false]; rw [pc_add4 _ (o + 4) rfl])
      hpub (h (Classical.byContradiction hc) psA)

/-- The registers after `ghead`. -/
def hR (Ra : Bool → RegFile) (c t A : BitVec 5) (ch : BitVec 8) : Bool → RegFile :=
  fun b => (((Ra b).write c (zb8 ch)).write t (subwI (zb8 ch) 0x03a#12)).write A 0#64

theorem hR_pub {Ra : Bool → RegFile} (hpub : Pub Ra) (c t A : BitVec 5) (ch : BitVec 8) :
    Pub (hR Ra c t A ch) :=
  spub (R := fun b => ((Ra b).write c (zb8 ch)).write t (subwI (zb8 ch) 0x03a#12))
    (spub (R := fun b => (Ra b).write c (zb8 ch)) (spub hpub _ _) _ _) _ _

/-- A field's first byte: `ldrb wc, [xP, #off] ; sub wt, wc, #0x3a ; cmn wt, #10 ; b.cc tgt ;
mov xA, xzr`. -/
theorem ghead (he : TokEntry H E C env p s) {U : Bool → State} (htl : TokLike St) (o : Nat)
    (c P t A : BitVec 5) (off offc tgt : BitVec 64) (j : Nat)
    (Ra : Bool → RegFile) (ps : Bool → PState) (m : Bool → Memory)
    (d0 : decode (word o) = some (.ldr .W32 .B8 false (.gpr c) (.Offset (.gpr P) off)))
    (d1 : decode (word (o + 4)) = some (.addSubImm .W32 .SUB (.gpr t) (.gpr c) 0x03a#12 false))
    (d2 : decode (word (o + 4 + 4)) = some (.addSubImm .W32 .ADDS .xzr (.gpr t) 0x00a#12 false))
    (d3 : decode (word (o + 4 + 4 + 4)) = some (.bCond .CC offc))
    (d4 : decode (word (o + 4 + 4 + 4 + 4)) = some (.logicalShift .W64 .ORR (.gpr A) .xzr .xzr .LSL 0))
    (hr1 : 0x760 ≤ o) (hr2 : o + 20 ≤ 0x1948) (h4 : o % 4 = 0)
    (hc31 : (c == 31#5) = false) (hP31 : (P == 31#5) = false) (ht31 : (t == 31#5) = false)
    (hA31 : (A == 31#5) = false) (hc18 : c.toNat ≤ 18)
    (hj : j ≤ (tokStr p).length) (hP : ∀ b, (Ra b).read P + off = tokAddr p + BitVec.ofNat 64 j)
    (hpub : Pub Ra) (htgt : pcO (o + 4 + 4 + 4) + offc = tgt)
    (hW : WInv p s (gR p) (fun b => gst p (U b) (Ra b) (pcO o) (ps b) (m b)))
    (hF : ∀ (Rf : Bool → RegFile) (psf : Bool → PState), Pub Rf →
      (∀ b r, r ≠ c → r ≠ t → (Rf b).read r = (Ra b).read r) →
      WInv p s (gR p) (fun b => gst p (U b) (Rf b) tgt (psf b) (m b)) →
      TReach k St (fun b => gst p (U b) (Rf b) tgt (psf b) (m b)) Q)
    (h : isDig (tb p j) → ∀ psn : Bool → PState,
      WInv p s (gR p) (fun b => gst p (U b) (hR Ra c t A (tb p j) b) (pcO (o + 4 + 4 + 4 + 4 + 4)) (psn b) (m b)) →
      TReach k St (fun b => gst p (U b) (hR Ra c t A (tb p j) b) (pcO (o + 4 + 4 + 4 + 4 + 4)) (psn b) (m b)) Q) :
    TReach k St (fun b => gst p (U b) (Ra b) (pcO o) (ps b) (m b)) Q := by
  let ch := tb p j
  refine gldb he htl o c P (.Offset (.gpr P) off) off j Ra ps m d0 ⟨by omega, by omega, by omega, by omega⟩
    (Or.inl rfl) hc31 hP31 hc18 hj hP hW fun hW1 => ?_
  let R1 : Bool → RegFile := fun b => (Ra b).write c (zb8 ch)
  have pR1 : Pub R1 := spub hpub _ _
  let R2 : Bool → RegFile := fun b => (R1 b).write t (subwI (zb8 ch) 0x03a#12)
  have pR2 : Pub R2 := spub pR1 _ _
  refine gstepR htl (o + 4) _ R1 R2 ps ps m d1 ⟨by omega, by omega, by omega, by omega⟩ (by simp) rfl
    (fun _ _ => rfl) hW1
    (fun b => by
      rw [exec_subwI _ _ _ _ ht31 hc31]; simp only [gst]
      rw [pc_add4 _ (o + 4) rfl, show (R1 b).read c = zb8 ch from rws _ _ _])
    pR2 fun hW2 => ?_
  let psA : Bool → PState := fun _ => flagsWI .ADDS (subwI (zb8 ch) 0x3a#12) 0xa#12
  refine gstepR htl (o + 4 + 4) _ R2 R2 ps psA m d2 ⟨by omega, by omega, by omega, by omega⟩ (by simp) rfl
    (fun _ _ => rfl) hW2
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inr rfl) _ _ ht31]; simp only [gst]
      rw [pc_add4 _ (o + 4 + 4) rfl, show (R2 b).read t = subwI (zb8 ch) 0x03a#12 from rws _ _ _])
    pR2 fun hW3 => ?_
  have hcc : ∀ b, ConditionHolds .CC (psA b) = decide (¬ isDig ch) := fun b => b_ccA ch
  by_cases hd : isDig ch
  · have hT : ∀ b, ConditionHolds .CC (psA b) = false := fun b => by
      rw [hcc b]; exact decide_eq_false (fun h => h hd)
    refine gstepR htl (o + 4 + 4 + 4) _ R2 R2 psA psA m d3 ⟨by omega, by omega, by omega, by omega⟩
      (by simp) rfl (fun _ _ => rfl) hW3 (fun b => by
        rw [exec_bcond]; simp only [gst, hT b, Bool.false_eq_true, if_false]
        rw [pc_add4 _ (o + 4 + 4 + 4) rfl])
      pR2 fun hW4 => ?_
    exact gstepR htl (o + 4 + 4 + 4 + 4) _ R2 (hR Ra c t A ch) psA psA m d4
      ⟨by omega, by omega, by omega, by omega⟩ (by simp) rfl (fun _ _ => rfl) hW4
      (fun b => by
        rw [exec_movxzr _ _ hA31]; simp only [gst]; rw [pc_add4 _ (o + 4 + 4 + 4 + 4) rfl]; rfl)
      (hR_pub hpub c t A ch) (h hd psA)
  · have hT : ∀ b, ConditionHolds .CC (psA b) = true := fun b => by rw [hcc b]; exact decide_eq_true hd
    exact gstepP htl (o + 4 + 4 + 4) _ R2 R2 psA psA m tgt d3 ⟨by omega, by omega, by omega, by omega⟩
      (by simp) rfl (fun _ _ => rfl) hW3 (fun b => by
        rw [exec_bcond]; simp only [gst, hT b, if_true]; rw [htgt])
      pR2 (hF R2 psA pR2 fun b r hc ht => by simp only [R2, R1, rd_write, if_neg hc, if_neg ht])

end Q850.Gat

end
end

section
section
/-!
# q850 `gather:` parse: field 1's checks, `0x1001f70`-`0x1001fc4`

After loop 1 (`x26` the slot, `w13` the delimiter):
```
f70 cmp  w13, #':'       f90 tst  x14, x15          fb0 adrp x13, 0x1011000
f74 mov  w0, #2          f94 b.eq 0x100294c         fb4 ldr  x13, [x13, #8]
f78 b.hi 0x100294c       f98 adrp x14, 0x1011000    fb8 add  x13, x13, x26, lsl #4
f7c mov  w14, #1         f9c ldr  x14, [x14, #0x10] fbc ldrb w13, [x13, #9]
f80 mov  x15, #1         fa0 cmp  x26, x14          fc0 cmp  w13, #1
f84 lsl  x14, x14, x13   fa4 b.cs 0x100294c         fc4 b.ne 0x100294c
f88 movk x15, #0x1000, lsl #32   fa8 cmp w13, #':'
f8c movk x15, #0x400, lsl #48    fac b.ne 0x100294c
```
Every failure is the epilogue with `w0 = 2`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New Q850.Seal

namespace Q850.Gat

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {s : Bool → State}
  {k : State → State}

/-- **Field 1's checks.** -/
theorem gslot (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    (he : TokEntry H E C env p s) {U : Bool → State} (m : Bool → Memory)
    (Rn : Bool → RegFile) (psn : Bool → PState) (c : BitVec 8) (x' : Nat) (hx' : x' ≤ maxLen)
    (hcn : ∀ b, (Rn b).read 13#5 = zb8 c) (hAn : ∀ b, (Rn b).read 26#5 = BitVec.ofNat 64 x')
    (pRn : Pub Rn)
    (hWn : WInv p s (gR p) (fun b => gst p (U b) (Rn b) (pcO 0xf70) (psn b) (m b)))
    (h : c = 0x3a#8 → x' < p.slots.length → entB p x' = 1#8 →
      ∀ (R' : Bool → RegFile) (ps' : Bool → PState), Pub R' → (∀ b, (R' b).read 0#5 = 2#64) →
      (∀ b r, r ≠ 0#5 → r ≠ 13#5 → r ≠ 14#5 → r ≠ 15#5 → (R' b).read r = (Rn b).read r) →
      WInv p s (gR p) (fun b => gst p (U b) (R' b) (pcO 0xfc8) (ps' b) (m b)) →
      TReach k (fun b => TokStop (s b)) (fun b => gst p (U b) (R' b) (pcO 0xfc8) (ps' b) (m b))
        (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) (fun b => gst p (U b) (Rn b) (pcO 0xf70) (psn b) (m b))
      (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  -- cmp w13, #0x3a
  let psA : Bool → PState := fun _ => flagsWI .SUBS (zb8 c) 0x03a#12
  refine gstepR htl 0xf70 (.addSubImm .W32 .SUBS .xzr (.gpr 13#5) 0x03a#12 false) Rn Rn psn psA m rfl
    (by decide) (by simp) rfl (fun _ _ => rfl) hWn
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl]; simp only [gst]; rw [pc_add4 _ 0xf70 rfl, hcn b])
    pRn fun hW1 => ?_
  -- mov w0, #2
  let R1 : Bool → RegFile := fun b => (Rn b).write 0#5 2#64
  have pR1 : Pub R1 := spub pRn _ _
  refine gstepR htl 0xf74 (.moveWide .W32 .MOVZ (.gpr 0#5) 0x0002#16 0) Rn R1 psA psA m rfl
    (by decide) (by simp) rfl (fun _ _ => rfl) hW1
    (fun b => by rw [exec_movz32 _ _ _ rfl]; simp only [gst]; rw [pc_add4 _ 0xf74 rfl]; rfl)
    pR1 fun hW2 => ?_
  have F0 : ∀ (Rf : Bool → RegFile) (psf : Bool → PState),
      WInv p s (gR p) (fun b => gst p (U b) (Rf b) (pcO 0x194c) (psf b) (m b)) →
      (∀ b, (Rf b).read 0#5 = 2#64) →
      TReach k (fun b => TokStop (s b)) (fun b => gst p (U b) (Rf b) (pcO 0x194c) (psf b) (m b))
        (Q810D.TokGoalX H E C env p s) := fun Rf psf hw h0 => gx4c hH hE he Rf psf m hw h0
  -- b.hi
  have hhi : ∀ b, ConditionHolds .HI (psA b) = decide (58 < c.toNat) := fun b => b_hi3a c
  by_cases h58 : 58 < c.toNat
  · have hT : ∀ b, ConditionHolds .HI (psA b) = true := fun b => by rw [hhi b]; exact decide_eq_true h58
    exact gstepP htl 0xf78 (.bCond .HI 0x00000000000009d4#64) R1 R1 psA psA m (pcO 0x194c) rfl
      (by decide) (by simp) rfl (fun _ _ => rfl) hW2
      (fun b => by
        rw [exec_bcond]; simp only [gst, hT b, if_true]
        rw [show pcO 0xf78 + 0x00000000000009d4#64 = pcO 0x194c by decide])
      pR1 (fun hw => F0 R1 psA hw (fun b => rws _ _ _))
  have hT : ∀ b, ConditionHolds .HI (psA b) = false := fun b => by rw [hhi b]; exact decide_eq_false h58
  refine gstepR htl 0xf78 (.bCond .HI 0x00000000000009d4#64) R1 R1 psA psA m rfl
    (by decide) (by simp) rfl (fun _ _ => rfl) hW2
    (fun b => by
      rw [exec_bcond]; simp only [gst, hT b, Bool.false_eq_true, if_false]; rw [pc_add4 _ 0xf78 rfl])
    pR1 fun hW3 => ?_
  -- mov w14, #1 ; mov x15, #1 ; lsl x14, x14, x13 ; movk ; movk
  let R2 : Bool → RegFile := fun b => (R1 b).write 14#5 1#64
  refine gstepR htl 0xf7c (.moveWide .W32 .MOVZ (.gpr 14#5) 0x0001#16 0) R1 R2 psA psA m rfl
    (by decide) (by simp) rfl (fun _ _ => rfl) hW3
    (fun b => by rw [exec_movz32 _ _ _ rfl]; simp only [gst]; rw [pc_add4 _ 0xf7c rfl]; rfl)
    (spub pR1 _ _) fun hW4 => ?_
  let R3 : Bool → RegFile := fun b => (R2 b).write 15#5 1#64
  refine gstepR htl 0xf80 (.moveWide .W64 .MOVZ (.gpr 15#5) 0x0001#16 0) R2 R3 psA psA m rfl
    (by decide) (by simp) rfl (fun _ _ => rfl) hW4
    (fun b => by rw [exec_movz64 _ _ _ _ rfl]; simp only [gst]; rw [pc_add4 _ 0xf80 rfl]; rfl)
    (spub (spub pR1 _ _) _ _) fun hW5 => ?_
  have e13 : ∀ b, (R3 b).read 13#5 = zb8 c := fun b => by
    rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]; exact hcn b
  let sh : BitVec 64 := shift64 1#64 .LSL (zb8 c).toNat
  let R4 : Bool → RegFile := fun b => (R3 b).write 14#5 sh
  refine gstepR htl 0xf84 (.dataProc2 .W64 .LSLV (.gpr 14#5) (.gpr 14#5) (.gpr 13#5)) R3 R4 psA psA m rfl
    (by decide) (by simp) rfl (fun _ _ => rfl) hW5
    (fun b => by
      rw [exec_lslv _ _ _ _ rfl rfl rfl]; simp only [gst]
      rw [pc_add4 _ 0xf84 rfl, e13 b, show (R3 b).read 14#5 = 1#64 by rw [rwn _ _ (by decide)]; exact rws _ _ _])
    (spub (spub (spub pR1 _ _) _ _) _ _) fun hW6 => ?_
  let v1 : BitVec 64 := (1#64 &&& ~~~(0xffff#64 <<< 32)) ||| (0x1000#16 : BitVec 16).zeroExtend 64 <<< 32
  let R5 : Bool → RegFile := fun b => (R4 b).write 15#5 v1
  refine gstepR htl 0xf88 (.moveWide .W64 .MOVK (.gpr 15#5) 0x1000#16 32) R4 R5 psA psA m rfl
    (by decide) (by simp) rfl (fun _ _ => rfl) hW6
    (fun b => by
      rw [exec_movk64 _ _ _ _ rfl]; simp only [gst]
      rw [pc_add4 _ 0xf88 rfl, show (R4 b).read 15#5 = 1#64 by rw [rwn _ _ (by decide)]; exact rws _ _ _])
    (spub (spub (spub (spub pR1 _ _) _ _) _ _) _ _) fun hW7 => ?_
  let R6 : Bool → RegFile := fun b => (R5 b).write 15#5 0x0400100000000001#64
  have pR6 : Pub R6 := spub (spub (spub (spub (spub pR1 _ _) _ _) _ _) _ _) _ _
  refine gstepR htl 0xf8c (.moveWide .W64 .MOVK (.gpr 15#5) 0x0400#16 48) R5 R6 psA psA m rfl
    (by decide) (by simp) rfl (fun _ _ => rfl) hW7
    (fun b => by
      rw [exec_movk64 _ _ _ _ rfl]; simp only [gst]
      rw [pc_add4 _ 0xf8c rfl, show (R5 b).read 15#5 = v1 from rws _ _ _, mask_val])
    pR6 fun hW8 => ?_
  -- tst x14, x15
  let am : BitVec 64 := sh &&& 0x0400100000000001#64
  let psB : Bool → PState := fun _ => { n := am.msb, z := am == 0#64, c := false, v := false }
  refine gstepR htl 0xf90 (.logicalShift .W64 .ANDS .xzr (.gpr 14#5) (.gpr 15#5) .LSL 0) R6 R6 psA psB m rfl
    (by decide) (by simp) rfl (fun _ _ => rfl) hW8
    (fun b => by
      rw [exec_tstr _ _ _ rfl rfl]; simp only [gst]
      rw [pc_add4 _ 0xf90 rfl, show (R6 b).read 14#5 = sh by rw [rwn _ _ (by decide), rwn _ _ (by decide)]; exact rws _ _ _,
        show (R6 b).read 15#5 = 0x0400100000000001#64 from rws _ _ _])
    pR6 fun hW9 => ?_
  have e60 : ∀ b, (R6 b).read 0#5 = 2#64 := fun b => by
    rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide),
      rwn _ _ (by decide)]; exact rws _ _ _
  have hz : ∀ b, ConditionHolds .EQ (psB b) = decide (¬ Dl c) := fun b => by
    rw [cond_eq_z]; exact b_delim c (by omega)
  by_cases hdl' : ¬ Dl c
  · have hT : ∀ b, ConditionHolds .EQ (psB b) = true := fun b => by rw [hz b]; exact decide_eq_true hdl'
    exact gstepP htl 0xf94 (.bCond .EQ 0x00000000000009b8#64) R6 R6 psB psB m (pcO 0x194c) rfl
      (by decide) (by simp) rfl (fun _ _ => rfl) hW9
      (fun b => by
        rw [exec_bcond]; simp only [gst, hT b, if_true]
        rw [show pcO 0xf94 + 0x00000000000009b8#64 = pcO 0x194c by decide])
      pR6 (fun hw => F0 R6 psB hw e60)
  have hT : ∀ b, ConditionHolds .EQ (psB b) = false := fun b => by rw [hz b]; exact decide_eq_false hdl'
  refine gstepR htl 0xf94 (.bCond .EQ 0x00000000000009b8#64) R6 R6 psB psB m rfl
    (by decide) (by simp) rfl (fun _ _ => rfl) hW9
    (fun b => by
      rw [exec_bcond]; simp only [gst, hT b, Bool.false_eq_true, if_false]; rw [pc_add4 _ 0xf94 rfl])
    pR6 fun hW10 => ?_
  -- adrp x14 ; ldr x14, [x14, #0x10]
  let R7 : Bool → RegFile := fun b => (R6 b).write 14#5 0x1011000#64
  refine gstepR htl 0xf98 (.adr true (.gpr 14#5) 0x0000000000010000#64) R6 R7 psB psB m rfl
    (by decide) (by simp) rfl (fun _ _ => rfl) hW10
    (fun b => by
      rw [exec_adrp _ _ _ 0x1011000#64 rfl (by simp only [gst]; rfl)]; simp only [gst]; rw [pc_add4 _ 0xf98 rfl])
    (spub pR6 _ _) fun hW11 => ?_
  have hg := fun b => gglob hH hE he hW11 b
  refine gldr htl 0xf9c .W64 .X64 14#5 (.Offset (.gpr 14#5) 0x10#64) (0x1011000#64 + 0x10#64)
    (BitVec.ofNat 64 p.slots.length) R7 psB m rfl (by decide) rfl (by decide)
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, gst]
      rw [show ((14#5 : BitVec 5) == 31#5) = false from rfl]
      simp only [Bool.false_eq_true, if_false]
      rw [show (R7 b).read 14#5 = 0x1011000#64 from rws _ _ _])
    (fun b => (hg b).2.1) (fun b => by simp only [ldVal, Mem.readSized]; exact (hg b).1) hW11 fun hW12 => ?_
  let R8 : Bool → RegFile := fun b => (R7 b).write 14#5 (BitVec.ofNat 64 p.slots.length)
  have pR8 : Pub R8 := spub (spub pR6 _ _) _ _
  -- cmp x26, x14 ; b.cs
  have e26 : ∀ b, (R8 b).read 26#5 = BitVec.ofNat 64 x' := fun b => by
    simp only [R8, R7, R6, R5, R4, R3, R2, R1, rwn _ _ (show (26#5 : BitVec 5) ≠ 14#5 by decide),
      rwn _ _ (show (26#5 : BitVec 5) ≠ 15#5 by decide), rwn _ _ (show (26#5 : BitVec 5) ≠ 0#5 by decide)]
    exact hAn b
  let psC : Bool → PState := fun _ => cmp64 (BitVec.ofNat 64 x') (BitVec.ofNat 64 p.slots.length)
  refine gstepR htl 0xfa0 (.addSubShift .W64 .SUBS .xzr (.gpr 26#5) (.gpr 14#5) .LSL 0) R8 R8 psB psC m rfl
    (by decide) (by simp) rfl (fun _ _ => rfl) hW12
    (fun b => by
      rw [exec_cmpx _ _ _ rfl rfl]; simp only [gst]
      rw [pc_add4 _ 0xfa0 rfl, e26 b, show (R8 b).read 14#5 = BitVec.ofNat 64 p.slots.length from rws _ _ _])
    pR8 fun hW13 => ?_
  have e80 : ∀ b, (R8 b).read 0#5 = 2#64 := fun b => by
    rw [rwn _ _ (by decide), rwn _ _ (by decide)]; exact e60 b
  have hxm : x' < 2 ^ 64 := by rw [maxLen_eq] at hx'; omega
  have hcs : ∀ b, ConditionHolds .CS (psC b) = decide (p.slots.length ≤ x') := fun b => by
    show ConditionHolds .CS (cmp64 _ _) = _
    rw [cond_cs', ofNat_toNat_lt hxm, ofNat_toNat_lt (hg false).2.2.2.2.1]
  by_cases hns : p.slots.length ≤ x'
  · have hT : ∀ b, ConditionHolds .CS (psC b) = true := fun b => by rw [hcs b]; exact decide_eq_true hns
    exact gstepP htl 0xfa4 (.bCond .CS 0x00000000000009a8#64) R8 R8 psC psC m (pcO 0x194c) rfl
      (by decide) (by simp) rfl (fun _ _ => rfl) hW13
      (fun b => by
        rw [exec_bcond]; simp only [gst, hT b, if_true]
        rw [show pcO 0xfa4 + 0x00000000000009a8#64 = pcO 0x194c by decide])
      pR8 (fun hw => F0 R8 psC hw e80)
  have hT : ∀ b, ConditionHolds .CS (psC b) = false := fun b => by rw [hcs b]; exact decide_eq_false hns
  refine gstepR htl 0xfa4 (.bCond .CS 0x00000000000009a8#64) R8 R8 psC psC m rfl
    (by decide) (by simp) rfl (fun _ _ => rfl) hW13
    (fun b => by
      rw [exec_bcond]; simp only [gst, hT b, Bool.false_eq_true, if_false]; rw [pc_add4 _ 0xfa4 rfl])
    pR8 fun hW14 => ?_
  -- cmp w13, #':' ; b.ne
  have e813 : ∀ b, (R8 b).read 13#5 = zb8 c := fun b => by
    rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide),
      rwn _ _ (by decide)]; exact e13 b
  refine gcolon htl 0xfa8 13#5 0x00000000000009a0#64 (pcO 0x194c) R8 psC m rfl rfl (by omega) (by omega)
    (by omega) rfl c e813 pR8 (by decide) hW14 (fun psf hw => F0 R8 psf hw e80) fun hc psD hW15 => ?_
  -- adrp x13 ; ldr x13, [x13, #8] ; add x13, x13, x26, lsl #4 ; ldrb w13, [x13, #9]
  let R9 : Bool → RegFile := fun b => (R8 b).write 13#5 0x1011000#64
  refine gstepR htl 0xfb0 (.adr true (.gpr 13#5) 0x0000000000010000#64) R8 R9 psD psD m rfl
    (by decide) (by simp) rfl (fun _ _ => rfl) hW15
    (fun b => by
      rw [exec_adrp _ _ _ 0x1011000#64 rfl (by simp only [gst]; rfl)]; simp only [gst]; rw [pc_add4 _ 0xfb0 rfl])
    (spub pR8 _ _) fun hW16 => ?_
  have hg' := fun b => gglob hH hE he hW16 b
  refine gldr htl 0xfb4 .W64 .X64 13#5 (.Offset (.gpr 13#5) 0x8#64) (0x1011000#64 + 8#64) p.tab R9 psD m
    rfl (by decide) rfl (by decide)
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, gst]
      rw [show ((13#5 : BitVec 5) == 31#5) = false from rfl]
      simp only [Bool.false_eq_true, if_false]
      rw [show (R9 b).read 13#5 = 0x1011000#64 from rws _ _ _])
    (fun b => (hg' b).2.2.2.1) (fun b => by simp only [ldVal, Mem.readSized]; exact (hg' b).2.2.1) hW16
    fun hW17 => ?_
  let R10 : Bool → RegFile := fun b => (R9 b).write 13#5 p.tab
  have pR10 : Pub R10 := spub (spub pR8 _ _) _ _
  have hxm59 : x' < 2 ^ 59 := by rw [maxLen_eq] at hx'; omega
  let R11 : Bool → RegFile := fun b => (R10 b).write 13#5 (p.tab + BitVec.ofNat 64 (16 * x'))
  refine gstepR htl 0xfb8 (.addSubShift .W64 .ADD (.gpr 13#5) (.gpr 13#5) (.gpr 26#5) .LSL 4) R10 R11 psD psD m
    rfl (by decide) (by simp) rfl (fun _ _ => rfl) hW17
    (fun b => by
      rw [exec_addlsl' _ _ _ _ _ rfl rfl rfl]; simp only [gst]
      rw [pc_add4 _ 0xfb8 rfl, show (R10 b).read 13#5 = p.tab from rws _ _ _,
        show (R10 b).read 26#5 = BitVec.ofNat 64 x' by
          rw [rwn _ _ (by decide), rwn _ _ (by decide)]; exact e26 b,
        shl4 x' hxm59])
    (spub pR10 _ _) fun hW18 => ?_
  have hv : x' < p.slots.length := by omega
  let e := entB p x'
  have hg'' := fun b => gglob hH hE he hW18 b
  refine gldr htl 0xfbc .W32 .B8 13#5 (.Offset (.gpr 13#5) 0x9#64)
    (p.tab + BitVec.ofNat 64 (16 * x') + 9#64) (zb8 e) R11 psD m
    rfl (by decide) rfl (by decide)
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, gst]
      rw [show ((13#5 : BitVec 5) == 31#5) = false from rfl]
      simp only [Bool.false_eq_true, if_false]
      rw [show (R11 b).read 13#5 = p.tab + BitVec.ofNat 64 (16 * x') from rws _ _ _])
    (fun b => ((hg'' b).2.2.2.2.2 x' hv).2)
    (fun b => by
      simp only [ldVal, Mem.readSized]
      rw [show (m b).read8 (p.tab + BitVec.ofNat 64 (16 * x') + 9#64) = e from ((hg'' b).2.2.2.2.2 x' hv).1]
      exact zx_ldb _) hW18 fun hW19 => ?_
  let R12 : Bool → RegFile := fun b => (R11 b).write 13#5 (zb8 e)
  have pR12 : Pub R12 := spub (spub pR10 _ _) _ _
  have e120 : ∀ b, (R12 b).read 0#5 = 2#64 := fun b => by
    rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]; exact e80 b
  -- cmp w13, #1 ; b.ne
  let psE : Bool → PState := fun _ => flagsWI .SUBS (zb8 e) 0x001#12
  refine gstepR htl 0xfc0 (.addSubImm .W32 .SUBS .xzr (.gpr 13#5) 0x001#12 false) R12 R12 psD psE m rfl
    (by decide) (by simp) rfl (fun _ _ => rfl) hW19
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl]; simp only [gst]
      rw [pc_add4 _ 0xfc0 rfl, show (R12 b).read 13#5 = zb8 e from rws _ _ _])
    pR12 fun hW20 => ?_
  have hne1 : ∀ b, ConditionHolds .NE (psE b) = decide (e ≠ 1#8) := fun b => b_ne1 e
  by_cases he1 : e ≠ 1#8
  · have hT : ∀ b, ConditionHolds .NE (psE b) = true := fun b => by rw [hne1 b]; exact decide_eq_true he1
    exact gstepP htl 0xfc4 (.bCond .NE 0x0000000000000988#64) R12 R12 psE psE m (pcO 0x194c) rfl
      (by decide) (by simp) rfl (fun _ _ => rfl) hW20
      (fun b => by
        rw [exec_bcond]; simp only [gst, hT b, if_true]
        rw [show pcO 0xfc4 + 0x0000000000000988#64 = pcO 0x194c by decide])
      pR12 (fun hw => F0 R12 psE hw e120)
  have hT : ∀ b, ConditionHolds .NE (psE b) = false := fun b => by rw [hne1 b]; exact decide_eq_false he1
  refine gstepR htl 0xfc4 (.bCond .NE 0x0000000000000988#64) R12 R12 psE psE m rfl
    (by decide) (by simp) rfl (fun _ _ => rfl) hW20
    (fun b => by
      rw [exec_bcond]; simp only [gst, hT b, Bool.false_eq_true, if_false]; rw [pc_add4 _ 0xfc4 rfl])
    pR12 fun hW21 => ?_
  refine h hc hv (Classical.byContradiction he1) R12 psE pR12 e120 (fun b r h0 h13 h14 h15 => ?_) hW21
  simp only [R12, R11, R10, R9, R8, R7, R6, R5, R4, R3, R2, R1, rd_write, if_neg h0, if_neg h13,
    if_neg h14, if_neg h15]

end Q850.Gat

end
end

section
section
/-!
# q850 `gather:` parse: field 1 (the slot), `0x1001ef4`-`0x1001fc4`
```
ef4 ldrb w8, [x27, #6] ; cmp w8, #':' ; b.ne 0x1002948
f00 ldrb w13, [x27, #7] ; sub w8, w13, #0x3a ; cmn w8, #10 ; b.cc 0x1002948 ; mov x26, xzr
f14 add x12, x27, #8 ; add x14, x27, #10 ; add x15, x27, #12 ; add x16, x27, #14 ; add x17, x27, #17
f28 loop 1 ; f70 gslot
```
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New Q850.Seal

namespace Q850.Gat

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {s : Bool → State}
  {k : State → State}

theorem tz (A : BitVec 64) (imm : BitVec 12) (n : Nat) (h : imm.zeroExtend 64 = BitVec.ofNat 64 n) :
    A + imm.zeroExtend 64 = A + BitVec.ofNat 64 n := by rw [h]

/-- **Field 1.** -/
theorem gfield1 (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    (he : TokEntry H E C env p s) {U : Bool → State} (m : Bool → Memory)
    (R0 : Bool → RegFile) (ps0 : Bool → PState) (h6 : 6 < (tokStr p).length) (hc6 : tb p 6 = 0x3a#8)
    (h27 : ∀ b, (R0 b).read 27#5 = tokAddr p) (h20 : ∀ b, (R0 b).read 20#5 = 10#64)
    (h21 : ∀ b, (R0 b).read 21#5 = 0x10000000000#64)
    (h22 : ∀ b, (R0 b).read 22#5 = 0x199999999999999a#64) (pR0 : Pub R0)
    (hW0 : WInv p s (gR p) (fun b => gst p (U b) (R0 b) (pcO 0xef4) (ps0 b) (m b)))
    (h : ∀ (si j1 : Nat) (R : Bool → RegFile) (ps : Bool → PState),
      field maxLen ((tokStr p).drop 6) = some (si, (tokStr p).drop j1) → j1 < (tokStr p).length →
      tb p j1 = 0x3a#8 → si ≤ maxLen → si < p.slots.length → entB p si = 1#8 →
      (∀ b, (R b).read 26#5 = BitVec.ofNat 64 si) →
      (∀ b, (R b).read 12#5 = tokAddr p + BitVec.ofNat 64 (j1 + 1)) →
      (∀ b, (R b).read 8#5 = tokAddr p + BitVec.ofNat 64 (j1 + 2)) →
      (∀ b, (R b).read 9#5 = tokAddr p + BitVec.ofNat 64 (j1 + 4)) →
      (∀ b, (R b).read 10#5 = tokAddr p + BitVec.ofNat 64 (j1 + 6)) →
      (∀ b, (R b).read 11#5 = tokAddr p + BitVec.ofNat 64 (j1 + 9)) →
      (∀ b r, KP r → r ≠ 26#5 → r ≠ 0#5 → (R b).read r = (R0 b).read r) →
      (∀ b, (R b).read 0#5 = 2#64) → Pub R →
      WInv p s (gR p) (fun b => gst p (U b) (R b) (pcO 0xfc8) (ps b) (m b)) →
      TReach k (fun b => TokStop (s b)) (fun b => gst p (U b) (R b) (pcO 0xfc8) (ps b) (m b))
        (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) (fun b => gst p (U b) (R0 b) (pcO 0xef4) (ps0 b) (m b))
      (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  let T := tokAddr p
  have F8 : ∀ (Rf : Bool → RegFile) (psf : Bool → PState), Pub Rf →
      WInv p s (gR p) (fun b => gst p (U b) (Rf b) (pcO 0x1948) (psf b) (m b)) →
      TReach k (fun b => TokStop (s b)) (fun b => gst p (U b) (Rf b) (pcO 0x1948) (psf b) (m b))
        (Q810D.TokGoalX H E C env p s) := fun Rf psf _ hw => gx48 hH hE he Rf psf m hw
  -- ldrb w8, [x27, #6] ; cmp w8, #':' ; b.ne
  refine gldb he htl 0xef4 8#5 27#5 (.Offset (.gpr 27#5) 6#64) 6#64 6 R0 ps0 m rfl (by decide)
    (Or.inl rfl) rfl rfl (by decide) (by omega) (fun b => by rw [h27 b]) hW0 fun hW1 => ?_
  let R1 : Bool → RegFile := fun b => (R0 b).write 8#5 (zb8 (tb p 6))
  have pR1 : Pub R1 := spub pR0 _ _
  refine gcolon htl 0xef8 8#5 0x0000000000000a4c#64 (pcO 0x1948) R1 ps0 m rfl rfl (by omega) (by omega)
    (by omega) rfl (tb p 6) (fun b => rws _ _ _) pR1 (by decide) hW1 (fun psf hw => F8 R1 psf pR1 hw)
    fun _ psA hW2 => ?_
  have e27 : ∀ b, (R1 b).read 27#5 = T := fun b => by rw [rwn _ _ (by decide)]; exact h27 b
  -- ldrb w13, [x27, #7] ; sub w8, w13, #0x3a ; cmn ; b.cc ; mov x26, xzr
  refine ghead he htl 0xf00 13#5 27#5 8#5 26#5 7#64 0x0000000000000a3c#64 (pcO 0x1948) 7 R1 psA m
    rfl rfl rfl rfl rfl (by omega) (by omega) (by omega) rfl rfl rfl rfl (by decide) (by omega)
    (fun b => by rw [e27 b]) pR1 (by decide) hW2 (fun Rf psf pf _ hw => F8 Rf psf pf hw) fun hd7 psB hW3 => ?_
  let R2 := hR R1 13#5 8#5 26#5 (tb p 7)
  have pR2 : Pub R2 := hR_pub pR1 _ _ _ _
  have e27' : ∀ b, (R2 b).read 27#5 = T := fun b => by
    simp only [R2, hR, rwn _ _ (show (27#5 : BitVec 5) ≠ 26#5 by decide),
      rwn _ _ (show (27#5 : BitVec 5) ≠ 8#5 by decide), rwn _ _ (show (27#5 : BitVec 5) ≠ 13#5 by decide)]
    exact e27 b
  -- the five adds
  let R3 : Bool → RegFile := fun b => (R2 b).write 12#5 (T + BitVec.ofNat 64 (7 + 1))
  refine gstepR htl 0xf14 (.addSubImm .W64 .ADD (.gpr 12#5) (.gpr 27#5) 0x008#12 false) R2 R3 psB psB m rfl
    (by decide) (by simp) rfl (fun _ _ => rfl) hW3
    (fun b => by
      rw [exec_addi _ _ _ _ rfl rfl]; simp only [gst]
      rw [pc_add4 _ 0xf14 rfl, e27' b, tz _ _ (7 + 1) (by decide)])
    (spub pR2 _ _) fun hW4 => ?_
  let R4 : Bool → RegFile := fun b => (R3 b).write 14#5 (T + BitVec.ofNat 64 (7 + 3))
  refine gstepR htl 0xf18 (.addSubImm .W64 .ADD (.gpr 14#5) (.gpr 27#5) 0x00a#12 false) R3 R4 psB psB m rfl
    (by decide) (by simp) rfl (fun _ _ => rfl) hW4
    (fun b => by
      rw [exec_addi _ _ _ _ rfl rfl]; simp only [gst]
      rw [pc_add4 _ 0xf18 rfl, rwn _ _ (by decide), e27' b, tz _ _ (7 + 3) (by decide)])
    (spub (spub pR2 _ _) _ _) fun hW5 => ?_
  let R5 : Bool → RegFile := fun b => (R4 b).write 15#5 (T + BitVec.ofNat 64 (7 + 5))
  refine gstepR htl 0xf1c (.addSubImm .W64 .ADD (.gpr 15#5) (.gpr 27#5) 0x00c#12 false) R4 R5 psB psB m rfl
    (by decide) (by simp) rfl (fun _ _ => rfl) hW5
    (fun b => by
      rw [exec_addi _ _ _ _ rfl rfl]; simp only [gst]
      rw [pc_add4 _ 0xf1c rfl, rwn _ _ (by decide), rwn _ _ (by decide), e27' b, tz _ _ (7 + 5) (by decide)])
    (spub (spub (spub pR2 _ _) _ _) _ _) fun hW6 => ?_
  let R6 : Bool → RegFile := fun b => (R5 b).write 16#5 (T + BitVec.ofNat 64 (7 + 7))
  refine gstepR htl 0xf20 (.addSubImm .W64 .ADD (.gpr 16#5) (.gpr 27#5) 0x00e#12 false) R5 R6 psB psB m rfl
    (by decide) (by simp) rfl (fun _ _ => rfl) hW6
    (fun b => by
      rw [exec_addi _ _ _ _ rfl rfl]; simp only [gst]
      rw [pc_add4 _ 0xf20 rfl, rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), e27' b,
        tz _ _ (7 + 7) (by decide)])
    (spub (spub (spub (spub pR2 _ _) _ _) _ _) _ _) fun hW7 => ?_
  let R7 : Bool → RegFile := fun b => (R6 b).write 17#5 (T + BitVec.ofNat 64 (7 + 10))
  have pR7 : Pub R7 := spub (spub (spub (spub (spub pR2 _ _) _ _) _ _) _ _) _ _
  refine gstepR htl 0xf24 (.addSubImm .W64 .ADD (.gpr 17#5) (.gpr 27#5) 0x011#12 false) R6 R7 psB psB m rfl
    (by decide) (by simp) rfl (fun _ _ => rfl) hW7
    (fun b => by
      rw [exec_addi _ _ _ _ rfl rfl]; simp only [gst]
      rw [pc_add4 _ 0xf24 rfl, rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide),
        rwn _ _ (by decide), e27' b, tz _ _ (7 + 10) (by decide)])
    pR7 fun hW8 => ?_
  have hI1 : I1 p 7 R7 := fun b => by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      (simp (config := {decide := true}) only [R7, R6, R5, R4, R3, rd_write, if_false, if_true]; try rfl)
  -- R7 vs R0 on the kept registers
  have a70 : ∀ b r, KP r → r ≠ 26#5 → (R7 b).read r = (R0 b).read r := fun b r hr h26 => by
    simp only [R7, R6, R5, R4, R3, R2, R1, hR, rd_write, if_neg h26,
      if_neg (kp_ne hr 17#5 (by decide)), if_neg (kp_ne hr 16#5 (by decide)),
      if_neg (kp_ne hr 15#5 (by decide)), if_neg (kp_ne hr 14#5 (by decide)),
      if_neg (kp_ne hr 12#5 (by decide)), if_neg (kp_ne hr 8#5 (by decide)),
      if_neg (kp_ne hr 13#5 (by decide))]
  refine loop1 he htl m F8 (tokStr p).length 7 0 R7 psB (by omega) (tb_lt_of_nz (by omega) (isDig_nz hd7))
    hd7 (by rw [maxLen_eq]; omega)
    (fun b => by simp (config := {decide := true}) only [R7, R6, R5, R4, R3, R2, hR, rd_write, if_false, if_true])
    (fun b => by rw [a70 b 21#5 (by unfold KP; decide) (by decide)]; exact h21 b)
    (fun b => by rw [a70 b 22#5 (by unfold KP; decide) (by decide)]; exact h22 b)
    (fun b => by rw [a70 b 20#5 (by unfold KP; decide) (by decide)]; exact h20 b)
    (fun b => by simp (config := {decide := true}) only [R7, R6, R5, R4, R3, R2, hR, rd_write, if_false, if_true])
    hI1 pR7 hW8 ?_
  intro x' j Rn psn hdj hij hjl hnd hx' hAn hcn hE1 hkeep pRn hWn
  refine gslot hH hE he m Rn psn (tb p j) x' hx' hcn hAn pRn hWn fun hcj hv he1 R' ps' pR' h0 hag hW' => ?_
  have hjl' : j < (tokStr p).length := tb_lt_of_nz hjl (by rw [hcj]; decide)
  have hf1 : field maxLen ((tokStr p).drop 6) = some (x', (tokStr p).drop j) :=
    field_ok h6 hc6 hd7 hjl hcj hdj
  refine h x' j R' ps' hf1 hjl' hcj hx' hv he1 (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_)
    (fun b => ?_) (fun b => ?_) (fun b r hr h26 h0' => ?_) h0 pR' hW'
  · rw [hag b 26#5 (by decide) (by decide) (by decide) (by decide)]; exact hAn b
  · rw [hag b 12#5 (by decide) (by decide) (by decide) (by decide)]; exact (hE1 b).1
  · rw [hag b 8#5 (by decide) (by decide) (by decide) (by decide)]; exact (hE1 b).2.1
  · rw [hag b 9#5 (by decide) (by decide) (by decide) (by decide)]; exact (hE1 b).2.2.1
  · rw [hag b 10#5 (by decide) (by decide) (by decide) (by decide)]; exact (hE1 b).2.2.2.1
  · rw [hag b 11#5 (by decide) (by decide) (by decide) (by decide)]; exact (hE1 b).2.2.2.2
  · rw [hag b r h0' (kp_ne hr 13#5 (by decide)) (kp_ne hr 14#5 (by decide)) (kp_ne hr 15#5 (by decide)),
      hkeep b r hr h26]
    exact a70 b r hr h26

end Q850.Gat

end
end

section
section
/-!
# q850 `gather:` parse: fields 2 (`nl`, `0x1001fc8`) and 3 (`ad`, `0x100201c`)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New Q850.Seal

namespace Q850.Gat

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {s : Bool → State}
  {k : State → State}

/-- **Field 2** (`ldrb w15, [x12]` ... loop 2), to `0x100201c`. -/
theorem gf2 (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    (he : TokEntry H E C env p s) {U : Bool → State} (m : Bool → Memory)
    (R : Bool → RegFile) (ps : Bool → PState) (j1 : Nat)
    (hj1 : j1 < (tokStr p).length)
    (h12 : ∀ b, (R b).read 12#5 = tokAddr p + BitVec.ofNat 64 (j1 + 1))
    (h8 : ∀ b, (R b).read 8#5 = tokAddr p + BitVec.ofNat 64 (j1 + 2))
    (h9 : ∀ b, (R b).read 9#5 = tokAddr p + BitVec.ofNat 64 (j1 + 4))
    (h10 : ∀ b, (R b).read 10#5 = tokAddr p + BitVec.ofNat 64 (j1 + 6))
    (h11 : ∀ b, (R b).read 11#5 = tokAddr p + BitVec.ofNat 64 (j1 + 9))
    (h0 : ∀ b, (R b).read 0#5 = 2#64)
    (h20 : ∀ b, (R b).read 20#5 = 10#64) (h21 : ∀ b, (R b).read 21#5 = 0x10000000000#64)
    (h22 : ∀ b, (R b).read 22#5 = 0x199999999999999a#64) (pR : Pub R)
    (hW : WInv p s (gR p) (fun b => gst p (U b) (R b) (pcO 0xfc8) (ps b) (m b)))
    (h : ∀ (x' j2 : Nat) (Rn : Bool → RegFile) (psn : Bool → PState),
      isDig (tb p (j1 + 1)) →
      digits maxLen 0 true ((tokStr p).drop (j1 + 1)) = some (x', true, (tokStr p).drop j2) →
      j1 + 1 < j2 → j2 ≤ (tokStr p).length → ¬ isDig (tb p j2) → x' ≤ maxLen →
      (∀ b, (Rn b).read 27#5 = BitVec.ofNat 64 x') → (∀ b, (Rn b).read 15#5 = zb8 (tb p j2)) →
      E2 p j2 Rn → (∀ b r, KP r → r ≠ 27#5 → (Rn b).read r = (R b).read r) → Pub Rn →
      WInv p s (gR p) (fun b => gst p (U b) (Rn b) (pcO 0x101c) (psn b) (m b)) →
      TReach k (fun b => TokStop (s b)) (fun b => gst p (U b) (Rn b) (pcO 0x101c) (psn b) (m b))
        (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) (fun b => gst p (U b) (R b) (pcO 0xfc8) (ps b) (m b))
      (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  have F8 : ∀ (Rf : Bool → RegFile) (psf : Bool → PState), Pub Rf →
      WInv p s (gR p) (fun b => gst p (U b) (Rf b) (pcO 0x1948) (psf b) (m b)) →
      TReach k (fun b => TokStop (s b)) (fun b => gst p (U b) (Rf b) (pcO 0x1948) (psf b) (m b))
        (Q810D.TokGoalX H E C env p s) := fun Rf psf _ hw => gx48 hH hE he Rf psf m hw
  refine ghead he htl 0xfc8 15#5 12#5 12#5 27#5 0#64 0x978#64 (pcO 0x194c) (j1 + 1) R ps m
    rfl rfl rfl rfl rfl (by omega) (by omega) (by omega) rfl rfl rfl rfl (by decide) (by omega)
    (fun b => by rw [h12 b, BitVec.add_zero]) pR (by decide) hW (fun Rf psf _ hag hw => gx4c hH hE he Rf psf m hw (fun b => by
      rw [hag b 0#5 (by decide) (by decide)]; exact h0 b)) fun hd psB hW2 => ?_
  let R1 := hR R 15#5 12#5 27#5 (tb p (j1 + 1))
  have pR1 : Pub R1 := hR_pub pR _ _ _ _
  have a1 : ∀ b r, r ≠ 15#5 → r ≠ 12#5 → r ≠ 27#5 → (R1 b).read r = (R b).read r :=
    fun b r h1 h2 h3 => by simp only [R1, hR, rd_write, if_neg h1, if_neg h2, if_neg h3]
  have hI : I2 p (j1 + 1) R1 := fun b => by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [a1 b 8#5 (by decide) (by decide) (by decide), h8 b] <;> exact tofs _ (by omega)
    · rw [a1 b 9#5 (by decide) (by decide) (by decide), h9 b] <;> exact tofs _ (by omega)
    · rw [a1 b 10#5 (by decide) (by decide) (by decide), h10 b] <;> exact tofs _ (by omega)
    · rw [a1 b 11#5 (by decide) (by decide) (by decide), h11 b] <;> exact tofs _ (by omega)
  refine loop2 he htl m F8 (tokStr p).length (j1 + 1) 0 R1 psB (by omega)
    (tb_lt_of_nz (by omega) (isDig_nz hd)) hd (by rw [maxLen_eq]; omega)
    (fun b => by simp (config := {decide := true}) only [R1, hR, rd_write, if_false, if_true])
    (fun b => by rw [a1 b 21#5 (by decide) (by decide) (by decide)]; exact h21 b)
    (fun b => by rw [a1 b 22#5 (by decide) (by decide) (by decide)]; exact h22 b)
    (fun b => by rw [a1 b 20#5 (by decide) (by decide) (by decide)]; exact h20 b)
    (fun b => by simp (config := {decide := true}) only [R1, hR, rd_write, if_false, if_true] <;> rfl)
    hI pR1 hW2 ?_
  intro x' j Rn psn hdj hij hjl' hnd hx' hAn hcn hEx hkeep pRn hWn
  exact h x' j Rn psn hd hdj hij hjl' hnd hx' hAn hcn hEx (fun b r hr hA => by
    rw [hkeep b r hr hA, a1 b r (kp_ne hr 15#5 (by decide)) (kp_ne hr 12#5 (by decide)) hA]) pRn hWn

/-- **Field 3** (`cmp w15, #':'` ... loop 3), to `0x1002070`. -/
theorem gf3 (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    (he : TokEntry H E C env p s) {U : Bool → State} (m : Bool → Memory)
    (R : Bool → RegFile) (ps : Bool → PState) (j2 : Nat)
    (hj : j2 ≤ (tokStr p).length) (h15 : ∀ b, (R b).read 15#5 = zb8 (tb p j2)) (hEx : E2 p j2 R)
    (h20 : ∀ b, (R b).read 20#5 = 10#64) (h21 : ∀ b, (R b).read 21#5 = 0x10000000000#64)
    (h22 : ∀ b, (R b).read 22#5 = 0x199999999999999a#64) (pR : Pub R)
    (hW : WInv p s (gR p) (fun b => gst p (U b) (R b) (pcO 0x101c) (ps b) (m b)))
    (h : ∀ (x' j3 : Nat) (Rn : Bool → RegFile) (psn : Bool → PState),
      tb p j2 = 0x3a#8 → isDig (tb p (j2 + 1)) →
      digits maxLen 0 true ((tokStr p).drop (j2 + 1)) = some (x', true, (tokStr p).drop j3) →
      j2 + 1 < j3 → j3 ≤ (tokStr p).length → ¬ isDig (tb p j3) → x' ≤ maxLen →
      (∀ b, (Rn b).read 28#5 = BitVec.ofNat 64 x') → (∀ b, (Rn b).read 9#5 = zb8 (tb p j3)) →
      E3 p j3 Rn → (∀ b r, KP r → r ≠ 28#5 → (Rn b).read r = (R b).read r) → Pub Rn →
      WInv p s (gR p) (fun b => gst p (U b) (Rn b) (pcO 0x1070) (psn b) (m b)) →
      TReach k (fun b => TokStop (s b)) (fun b => gst p (U b) (Rn b) (pcO 0x1070) (psn b) (m b))
        (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) (fun b => gst p (U b) (R b) (pcO 0x101c) (ps b) (m b))
      (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  have F8 : ∀ (Rf : Bool → RegFile) (psf : Bool → PState), Pub Rf →
      WInv p s (gR p) (fun b => gst p (U b) (Rf b) (pcO 0x1948) (psf b) (m b)) →
      TReach k (fun b => TokStop (s b)) (fun b => gst p (U b) (Rf b) (pcO 0x1948) (psf b) (m b))
        (Q810D.TokGoalX H E C env p s) := fun Rf psf _ hw => gx48 hH hE he Rf psf m hw
  refine gcolon htl 0x101c 15#5 0x928#64 (pcO 0x1948) R ps m rfl rfl (by omega) (by omega) (by omega)
    rfl (tb p j2) h15 pR (by decide) hW (fun psf hw => F8 R psf pR hw) fun hc psA hW1 => ?_
  have hjl : j2 + 1 ≤ (tokStr p).length := tb_lt_of_nz hj (by rw [hc]; decide)
  refine ghead he htl 0x1024 9#5 8#5 8#5 28#5 0#64 0x918#64 (pcO 0x1948) (j2 + 1) R psA m
    rfl rfl rfl rfl rfl (by omega) (by omega) (by omega) rfl rfl rfl rfl (by decide) (by omega)
    (fun b => by rw [(hEx b).1, BitVec.add_zero]) pR (by decide) hW1 (fun Rf psf pf _ hw => F8 Rf psf pf hw) fun hd psB hW2 => ?_
  let R1 := hR R 9#5 8#5 28#5 (tb p (j2 + 1))
  have pR1 : Pub R1 := hR_pub pR _ _ _ _
  have a1 : ∀ b r, r ≠ 9#5 → r ≠ 8#5 → r ≠ 28#5 → (R1 b).read r = (R b).read r :=
    fun b r h1 h2 h3 => by simp only [R1, hR, rd_write, if_neg h1, if_neg h2, if_neg h3]
  have hI : I3 p (j2 + 1) R1 := fun b => by
    refine ⟨?_, ?_, ?_⟩
    · rw [a1 b 12#5 (by decide) (by decide) (by decide), (hEx b).2.1] <;> exact tofs _ (by omega)
    · rw [a1 b 13#5 (by decide) (by decide) (by decide), (hEx b).2.2.1] <;> exact tofs _ (by omega)
    · rw [a1 b 14#5 (by decide) (by decide) (by decide), (hEx b).2.2.2] <;> exact tofs _ (by omega)
  refine loop3 he htl m F8 (tokStr p).length (j2 + 1) 0 R1 psB (by omega)
    (tb_lt_of_nz (by omega) (isDig_nz hd)) hd (by rw [maxLen_eq]; omega)
    (fun b => by simp (config := {decide := true}) only [R1, hR, rd_write, if_false, if_true])
    (fun b => by rw [a1 b 21#5 (by decide) (by decide) (by decide)]; exact h21 b)
    (fun b => by rw [a1 b 22#5 (by decide) (by decide) (by decide)]; exact h22 b)
    (fun b => by rw [a1 b 20#5 (by decide) (by decide) (by decide)]; exact h20 b)
    (fun b => by simp (config := {decide := true}) only [R1, hR, rd_write, if_false, if_true] <;> rfl)
    hI pR1 hW2 ?_
  intro x' j Rn psn hdj hij hjl' hnd hx' hAn hcn hEx hkeep pRn hWn
  exact h x' j Rn psn hc hd hdj hij hjl' hnd hx' hAn hcn hEx (fun b r hr hA => by
    rw [hkeep b r hr hA, a1 b r (kp_ne hr 9#5 (by decide)) (kp_ne hr 8#5 (by decide)) hA]) pRn hWn

end Q850.Gat

end
end

section
section
/-!
# q850 `gather:` parse: fields 4 (`il`, `0x1002070`) and 5 (`tl`, `0x10020bc`)
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New Q850.Seal

namespace Q850.Gat

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {s : Bool → State}
  {k : State → State}

/-- **Field 4**, to `0x10020bc`. -/
theorem gf4 (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    (he : TokEntry H E C env p s) {U : Bool → State} (m : Bool → Memory)
    (R : Bool → RegFile) (ps : Bool → PState) (j3 : Nat)
    (hj : j3 ≤ (tokStr p).length) (h9 : ∀ b, (R b).read 9#5 = zb8 (tb p j3)) (hEx : E3 p j3 R)
    (h20 : ∀ b, (R b).read 20#5 = 10#64) (h21 : ∀ b, (R b).read 21#5 = 0x10000000000#64)
    (h22 : ∀ b, (R b).read 22#5 = 0x199999999999999a#64) (pR : Pub R)
    (hW : WInv p s (gR p) (fun b => gst p (U b) (R b) (pcO 0x1070) (ps b) (m b)))
    (h : ∀ (x' j4 : Nat) (Rn : Bool → RegFile) (psn : Bool → PState),
      tb p j3 = 0x3a#8 → isDig (tb p (j3 + 1)) →
      digits maxLen 0 true ((tokStr p).drop (j3 + 1)) = some (x', true, (tokStr p).drop j4) →
      j3 + 1 < j4 → j4 ≤ (tokStr p).length → ¬ isDig (tb p j4) → x' ≤ maxLen →
      (∀ b, (Rn b).read 19#5 = BitVec.ofNat 64 x') → (∀ b, (Rn b).read 11#5 = zb8 (tb p j4)) →
      E4 p j4 Rn → (∀ b r, KP r → r ≠ 19#5 → (Rn b).read r = (R b).read r) → Pub Rn →
      WInv p s (gR p) (fun b => gst p (U b) (Rn b) (pcO 0x10bc) (psn b) (m b)) →
      TReach k (fun b => TokStop (s b)) (fun b => gst p (U b) (Rn b) (pcO 0x10bc) (psn b) (m b))
        (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) (fun b => gst p (U b) (R b) (pcO 0x1070) (ps b) (m b))
      (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  have F8 : ∀ (Rf : Bool → RegFile) (psf : Bool → PState), Pub Rf →
      WInv p s (gR p) (fun b => gst p (U b) (Rf b) (pcO 0x1948) (psf b) (m b)) →
      TReach k (fun b => TokStop (s b)) (fun b => gst p (U b) (Rf b) (pcO 0x1948) (psf b) (m b))
        (Q810D.TokGoalX H E C env p s) := fun Rf psf _ hw => gx48 hH hE he Rf psf m hw
  refine gcolon htl 0x1070 9#5 0x8d4#64 (pcO 0x1948) R ps m rfl rfl (by omega) (by omega) (by omega)
    rfl (tb p j3) h9 pR (by decide) hW (fun psf hw => F8 R psf pR hw) fun hc psA hW1 => ?_
  have hjl : j3 + 1 ≤ (tokStr p).length := tb_lt_of_nz hj (by rw [hc]; decide)
  refine ghead he htl 0x1078 11#5 12#5 9#5 19#5 0#64 0x8c4#64 (pcO 0x1948) (j3 + 1) R psA m
    rfl rfl rfl rfl rfl (by omega) (by omega) (by omega) rfl rfl rfl rfl (by decide) (by omega)
    (fun b => by rw [(hEx b).1, BitVec.add_zero]) pR (by decide) hW1 (fun Rf psf pf _ hw => F8 Rf psf pf hw) fun hd psB hW2 => ?_
  let R1 := hR R 11#5 9#5 19#5 (tb p (j3 + 1))
  have pR1 : Pub R1 := hR_pub pR _ _ _ _
  have a1 : ∀ b r, r ≠ 11#5 → r ≠ 9#5 → r ≠ 19#5 → (R1 b).read r = (R b).read r :=
    fun b r h1 h2 h3 => by simp only [R1, hR, rd_write, if_neg h1, if_neg h2, if_neg h3]
  have hI : I4 p (j3 + 1) R1 := fun b => by
    refine ⟨?_, ?_⟩
    · rw [a1 b 8#5 (by decide) (by decide) (by decide), (hEx b).2.1] <;> exact tofs _ (by omega)
    · rw [a1 b 10#5 (by decide) (by decide) (by decide), (hEx b).2.2] <;> exact tofs _ (by omega)
  refine loop4 he htl m F8 (tokStr p).length (j3 + 1) 0 R1 psB (by omega)
    (tb_lt_of_nz (by omega) (isDig_nz hd)) hd (by rw [maxLen_eq]; omega)
    (fun b => by simp (config := {decide := true}) only [R1, hR, rd_write, if_false, if_true])
    (fun b => by rw [a1 b 21#5 (by decide) (by decide) (by decide)]; exact h21 b)
    (fun b => by rw [a1 b 22#5 (by decide) (by decide) (by decide)]; exact h22 b)
    (fun b => by rw [a1 b 20#5 (by decide) (by decide) (by decide)]; exact h20 b)
    (fun b => by simp (config := {decide := true}) only [R1, hR, rd_write, if_false, if_true] <;> rfl)
    hI pR1 hW2 ?_
  intro x' j Rn psn hdj hij hjl' hnd hx' hAn hcn hEx hkeep pRn hWn
  exact h x' j Rn psn hc hd hdj hij hjl' hnd hx' hAn hcn hEx (fun b r hr hA => by
    rw [hkeep b r hr hA, a1 b r (kp_ne hr 11#5 (by decide)) (kp_ne hr 9#5 (by decide)) hA]) pRn hWn

/-- **Field 5**, to `0x1002104`. -/
theorem gf5 (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    (he : TokEntry H E C env p s) {U : Bool → State} (m : Bool → Memory)
    (R : Bool → RegFile) (ps : Bool → PState) (j4 : Nat)
    (hj : j4 ≤ (tokStr p).length) (h11 : ∀ b, (R b).read 11#5 = zb8 (tb p j4)) (hEx : E4 p j4 R)
    (h20 : ∀ b, (R b).read 20#5 = 10#64) (h21 : ∀ b, (R b).read 21#5 = 0x10000000000#64)
    (h22 : ∀ b, (R b).read 22#5 = 0x199999999999999a#64) (pR : Pub R)
    (hW : WInv p s (gR p) (fun b => gst p (U b) (R b) (pcO 0x10bc) (ps b) (m b)))
    (h : ∀ (x' j5 : Nat) (Rn : Bool → RegFile) (psn : Bool → PState),
      tb p j4 = 0x3a#8 → isDig (tb p (j4 + 1)) →
      digits maxLen 0 true ((tokStr p).drop (j4 + 1)) = some (x', true, (tokStr p).drop j5) →
      j4 + 1 < j5 → j5 ≤ (tokStr p).length → ¬ isDig (tb p j5) → x' ≤ maxLen →
      (∀ b, (Rn b).read 23#5 = BitVec.ofNat 64 x') → (∀ b, (Rn b).read 8#5 = zb8 (tb p j5)) →
      I5 p j5 Rn → (∀ b r, KP r → r ≠ 23#5 → (Rn b).read r = (R b).read r) → Pub Rn →
      WInv p s (gR p) (fun b => gst p (U b) (Rn b) (pcO 0x1104) (psn b) (m b)) →
      TReach k (fun b => TokStop (s b)) (fun b => gst p (U b) (Rn b) (pcO 0x1104) (psn b) (m b))
        (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) (fun b => gst p (U b) (R b) (pcO 0x10bc) (ps b) (m b))
      (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  have F8 : ∀ (Rf : Bool → RegFile) (psf : Bool → PState), Pub Rf →
      WInv p s (gR p) (fun b => gst p (U b) (Rf b) (pcO 0x1948) (psf b) (m b)) →
      TReach k (fun b => TokStop (s b)) (fun b => gst p (U b) (Rf b) (pcO 0x1948) (psf b) (m b))
        (Q810D.TokGoalX H E C env p s) := fun Rf psf _ hw => gx48 hH hE he Rf psf m hw
  refine gcolon htl 0x10bc 11#5 0x888#64 (pcO 0x1948) R ps m rfl rfl (by omega) (by omega) (by omega)
    rfl (tb p j4) h11 pR (by decide) hW (fun psf hw => F8 R psf pR hw) fun hc psA hW1 => ?_
  have hjl : j4 + 1 ≤ (tokStr p).length := tb_lt_of_nz hj (by rw [hc]; decide)
  refine ghead he htl 0x10c4 8#5 8#5 10#5 23#5 0#64 0x878#64 (pcO 0x1948) (j4 + 1) R psA m
    rfl rfl rfl rfl rfl (by omega) (by omega) (by omega) rfl rfl rfl rfl (by decide) (by omega)
    (fun b => by rw [(hEx b).1, BitVec.add_zero]) pR (by decide) hW1 (fun Rf psf pf _ hw => F8 Rf psf pf hw) fun hd psB hW2 => ?_
  let R1 := hR R 8#5 10#5 23#5 (tb p (j4 + 1))
  have pR1 : Pub R1 := hR_pub pR _ _ _ _
  have a1 : ∀ b r, r ≠ 8#5 → r ≠ 10#5 → r ≠ 23#5 → (R1 b).read r = (R b).read r :=
    fun b r h1 h2 h3 => by simp only [R1, hR, rd_write, if_neg h1, if_neg h2, if_neg h3]
  have hI : I5 p (j4 + 1) R1 := fun b => by
    rw [a1 b 9#5 (by decide) (by decide) (by decide), (hEx b).2] <;> exact tofs _ (by omega)
  refine loop5 he htl m F8 (tokStr p).length (j4 + 1) 0 R1 psB (by omega)
    (tb_lt_of_nz (by omega) (isDig_nz hd)) hd (by rw [maxLen_eq]; omega)
    (fun b => by simp (config := {decide := true}) only [R1, hR, rd_write, if_false, if_true])
    (fun b => by rw [a1 b 21#5 (by decide) (by decide) (by decide)]; exact h21 b)
    (fun b => by rw [a1 b 22#5 (by decide) (by decide) (by decide)]; exact h22 b)
    (fun b => by rw [a1 b 20#5 (by decide) (by decide) (by decide)]; exact h20 b)
    (fun b => by simp (config := {decide := true}) only [R1, hR, rd_write, if_false, if_true] <;> rfl)
    hI pR1 hW2 ?_
  intro x' j Rn psn hdj hij hjl' hnd hx' hAn hcn hEx hkeep pRn hWn
  exact h x' j Rn psn hc hd hdj hij hjl' hnd hx' hAn hcn hEx (fun b r hr hA => by
    rw [hkeep b r hr hA, a1 b r (kp_ne hr 8#5 (by decide)) (kp_ne hr 10#5 (by decide)) hA]) pRn hWn

end Q850.Gat

end
end

section
section
/-!
# q850 `gather:` parse: stores into `gR` through `x29` (`stp x25, x24, [x29, #-56]`,
`stur wN, [x29, #-72]`), and `readReg .W32` on flat states
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New Q850.Seal

namespace Q850.Gat

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {s : Bool → State}
  {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}

theorem exec_stp29 (s : State) (a c : BitVec 5) (off ea : BitVec 64)
    (ha : (a == 31#5) = false) (hc : (c == 31#5) = false) (hea : s.regs.read 29#5 + off = ea)
    (hw1 : RwN s.mem ea 8) (hw2 : RwN s.mem (ea + 8#64) 8) :
    execInstPure (.stp .W64 (.gpr a) (.gpr c) (.Offset (.gpr 29#5) off)) s
      = { s with mem := (s.mem.write64 ea (s.regs.read a)).write64 (ea + 8#64) (s.regs.read c), pc := s.pc + 4#64 } := by
  simp only [execInstPure, execStp, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned,
    evalAddrMode, CpuState.readReg64, hea, MemWidth.bytes, canWrite_rw hw1, canWrite_rw hw2,
    Bool.and_self, Bool.not_true, Bool.false_eq_true, if_false, ha, hc, Mem.writeSized,
    CpuState.setMem, CpuState.advancePC, show ((29#5 : BitVec 5) == 31#5) = false from rfl]

theorem eff_stp29 (s s' : State) (a c : BitVec 5) (off ea : BitVec 64) (hdit : s.dit = true)
    (hea : s.regs.read 29#5 + off = ea)
    (hw1 : RwN s.mem ea 8) (hw2 : RwN s.mem (ea + 8#64) 8) :
    instEffects s s' (.stp .W64 (.gpr a) (.gpr c) (.Offset (.gpr 29#5) off))
      = [.memWrite ea 8, .memWrite (ea + 8#64) 8] := by
  have h2 : s.mem.canWrite (ea + BitVec.ofNat 64 8) 8 = true := canWrite_rw hw2
  simp only [instEffects, hdit, isDitCovered, if_true, instEffectsBase,
    checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, evalAddrMode,
    CpuState.readReg64, hea, pairMemWidth, MemWidth.bytes, canWrite_rw hw1, h2, Bool.and_self,
    Bool.not_true, Bool.false_eq_true, if_false, show ((29#5 : BitVec 5) == 31#5) = false from rfl]

theorem sp68_8 : p.sp + 0x68#64 + 8#64 = p.sp + 0x70#64 := by rw [BitVec.add_assoc]; rfl

/-- `stp xa, xc, [x29, #-56]` (`x29 = sp + 0xa0`): `[sp + 0x68] = xa`, `[sp + 0x70] = xc`. -/
theorem gstp29 (he : TokEntry H E C env p s) {U : Bool → State} (htl : TokLike St) (o : Nat)
    (a c : BitVec 5) (Ra : Bool → RegFile) (ps : Bool → PState) (m : Bool → Memory) (va vc : BitVec 64)
    (hdec : decode (word o) =
      some (.stp .W64 (.gpr a) (.gpr c) (.Offset (.gpr 29#5) 0xffffffffffffffc8#64)))
    (hr : GOk o) (ha : (a == 31#5) = false) (hc : (c == 31#5) = false)
    (h29 : ∀ b, (Ra b).read 29#5 = p.sp + 0xa0#64)
    (hva : ∀ b, (Ra b).read a = va) (hvc : ∀ b, (Ra b).read c = vc)
    (hW : WInv p s (gR p) (fun b => gst p (U b) (Ra b) (pcO o) (ps b) (m b)))
    (h : WInv p s (gR p) (fun b => gst p (U b) (Ra b) (pcO (o + 4)) (ps b)
        (((m b).write64 (p.sp + 0x68#64) va).write64 (p.sp + 0x70#64) vc)) →
      TReach k St (fun b => gst p (U b) (Ra b) (pcO (o + 4)) (ps b)
        (((m b).write64 (p.sp + 0x68#64) va).write64 (p.sp + 0x70#64) vc)) Q) :
    TReach k St (fun b => gst p (U b) (Ra b) (pcO o) (ps b) (m b)) Q := by
  let ea := p.sp + 0x68#64
  have hR1 : ∀ i, i < 8 → gR p (ea + BitVec.ofNat 64 i) := gR_off he 0x68 8 (by omega) (by omega)
  have hR2 : ∀ i, i < 8 → gR p (ea + 8#64 + BitVec.ofNat 64 i) := by
    rw [sp68_8]; exact gR_off he 0x70 8 (by omega) (by omega)
  have hw1 : ∀ b, RwN (gst p (U b) (Ra b) (pcO o) (ps b) (m b)).mem ea 8 :=
    fun b i hi => gR_rw he hW b (hR1 i hi)
  have hw2 : ∀ b, RwN (gst p (U b) (Ra b) (pcO o) (ps b) (m b)).mem (ea + 8#64) 8 :=
    fun b i hi => gR_rw he hW b (hR2 i hi)
  have hea : ∀ b, (gst p (U b) (Ra b) (pcO o) (ps b) (m b)).regs.read 29#5 + 0xffffffffffffffc8#64 = ea :=
    fun b => by show (Ra b).read 29#5 + _ = _; rw [h29 b, BitVec.add_assoc]; rfl
  refine tstep _ o _ [.memWrite ea 8, .memWrite (ea + 8#64) 8] (fun b _ =>
      gst p (U b) (Ra b) (pcO (o + 4)) (ps b) (((m b).write64 ea va).write64 (ea + 8#64) vc))
    hdec rfl (by have := hr.2.1; omega) hr.2.2.2 (by simp) (wInv_good hW) (fun _ => rfl)
    (fun b => not_stop htl (wInv_good hW b).2.1 (gok_nl hr).1 (gok_nl hr).2)
    (fun b => by
      rw [exec_stp29 _ _ _ _ _ ha hc (hea b) (hw1 b) (hw2 b)]
      simp only [gst]
      rw [hva b, hvc b, pc_add4 _ o rfl])
    (fun b => eff_stp29 _ _ _ _ _ _ (wInv_good hW b).2.2 (hea b) (hw1 b) (hw2 b))
    (clean_write2 _ _ _ _) ?_
  have hW1 := winvG_store64 he hW ea va 0#64 hR1
  have hW2 := winvG_store64 he hW1 (ea + 8#64) vc (pcO (o + 4)) hR2
  have e := (sp68_8 (p := p))
  simp only [ea] at hW2 ⊢
  rw [e] at hW2 ⊢
  exact h (winv_eq (fun b => rfl) hW2)

theorem rdW32g (p : DrvArgs) (U : State) (R : RegFile) (pc : BitVec 64) (ps : PState) (m : Memory)
    (d : BitVec 5) (hd : (d == 31#5) = false) :
    (gst p U R pc ps m).readReg .W32 (.gpr d) = ((R.read d).truncate 32).zeroExtend 64 := by
  simp [CpuState.readReg, CpuState.readReg32, CpuState.readReg64, hd, gst]

/-- `stur wN, [x29, #-72]` (`x29 = sp + 0xa0`): `[sp + 0x58] = wN`. -/
theorem gstr58 (he : TokEntry H E C env p s) {U : Bool → State} (htl : TokLike St) (o : Nat)
    (rt : Reg) (v : BitVec 64) (Ra : Bool → RegFile) (ps : Bool → PState) (m : Bool → Memory)
    (hdec : decode (word o) = some (.str .W32 rt (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffb8#64)))
    (hr : GOk o) (h29 : ∀ b, (Ra b).read 29#5 = p.sp + 0xa0#64)
    (hv : ∀ b, (gst p (U b) (Ra b) (pcO o) (ps b) (m b)).readReg64 rt = v)
    (hW : WInv p s (gR p) (fun b => gst p (U b) (Ra b) (pcO o) (ps b) (m b)))
    (h : WInv p s (gR p) (fun b => gst p (U b) (Ra b) (pcO (o + 4)) (ps b)
        ((m b).write32 (p.sp + 0x58#64) (v.truncate 32))) →
      TReach k St (fun b => gst p (U b) (Ra b) (pcO (o + 4)) (ps b)
        ((m b).write32 (p.sp + 0x58#64) (v.truncate 32))) Q) :
    TReach k St (fun b => gst p (U b) (Ra b) (pcO o) (ps b) (m b)) Q := by
  let ea := p.sp + 0x58#64
  have hR : ∀ i, i < 4 → gR p (ea + BitVec.ofNat 64 i) := gR_off he 0x58 4 (by omega) (by omega)
  refine tstepStr (pcO o) o .W32 rt _ ea (fun _ => v) hdec rfl (by have := hr.2.1; omega) hr.2.2.2
    (wInv_good hW) (fun _ => rfl)
    (fun b => not_stop htl (wInv_good hW b).2.1 (gok_nl hr).1 (gok_nl hr).2)
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, gst]
      rw [show ((29#5 : BitVec 5) == 31#5) = false from rfl]
      simp only [Bool.false_eq_true, if_false]
      rw [h29 b, BitVec.add_assoc]; rfl)
    (fun b i hi => gR_rw he hW b (hR i hi)) hv ?_
  rw [pc_add4 _ o rfl]
  exact h (winv_eq (fun b => rfl) (winvG_store32 he hW ea (v.truncate 32) (pcO (o + 4)) hR))

end Q850.Gat

end
end

section
section
/-!
# q850 `gather:` parse: the tail, `0x1002104`-`0x100212c` and `0x10023f4`-`0x10023f8`
```
1104 stp  x25, x24, [x29, #-56]     ; [sp+0x68] = x25, [sp+0x70] = x24 (= i)
1108 cbz  w8, 13f4                  ; end of token: in place = false
110c cmp  w8, #':' ; b.ne 0x1002948
1114 ldurb w8, [x9, #-1] ; cmp w8, #'p' ; b.ne 0x1002948
1120 ldrb w8, [x9] ; cbnz w8, 0x1002948
1128 stur wzr, [x29, #-72] ; b 13fc
13f4 mov  w8, #1 ; stur w8, [x29, #-72]
```
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New Q850.Seal

namespace Q850.Gat

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {s : Bool → State}
  {k : State → State}

theorem tailmem (m : Memory) (va vc : BitVec 64) (w : BitVec 32) :
    (((m.write64 (p.sp + 0x68#64) va).write64 (p.sp + 0x70#64) vc).write32 (p.sp + 0x58#64) w).read64
        (p.sp + 0x68#64) = va ∧
    (((m.write64 (p.sp + 0x68#64) va).write64 (p.sp + 0x70#64) vc).write32 (p.sp + 0x58#64) w).read64
        (p.sp + 0x70#64) = vc ∧
    (((m.write64 (p.sp + 0x68#64) va).write64 (p.sp + 0x70#64) vc).write32 (p.sp + 0x58#64) w).read32
        (p.sp + 0x58#64) = w := by
  refine ⟨?_, ?_, read32_write32_same _ _ _⟩
  · rw [read64_write32_apart _ _ _ _ (apart_qn p.sp 0x68 0x58 8 4 (by omega) (by omega) (by omega) (by omega)
      (Or.inr (by omega))),
      read64_write64_apart _ _ _ _ (apart_qn p.sp 0x68 0x70 8 8 (by omega) (by omega) (by omega) (by omega)
      (Or.inl (by omega))), read64_write64_same]
  · rw [read64_write32_apart _ _ _ _ (apart_qn p.sp 0x70 0x58 8 4 (by omega) (by omega) (by omega) (by omega)
      (Or.inr (by omega))), read64_write64_same]

/-- **The tail.** -/
theorem gtail (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    (he : TokEntry H E C env p s) {U : Bool → State} (m : Bool → Memory)
    (R : Bool → RegFile) (ps : Bool → PState) (j : Nat) (hj : j ≤ (tokStr p).length)
    (h8 : ∀ b, (R b).read 8#5 = zb8 (tb p j))
    (h9 : ∀ b, (R b).read 9#5 = tokAddr p + BitVec.ofNat 64 (j + 2))
    (h29 : ∀ b, (R b).read 29#5 = p.sp + 0xa0#64) (h24 : ∀ b, (R b).read 24#5 = BitVec.ofNat 64 p.i)
    (pR : Pub R)
    (hW : WInv p s (gR p) (fun b => gst p (U b) (R b) (pcO 0x1104) (ps b) (m b)))
    (h : ∀ (ip : Bool) (R' : Bool → RegFile) (ps' : Bool → PState) (m' : Bool → Memory),
      (tb p j = 0#8 ∨ tb p j = 0x3a#8) → inplaceTail ((tokStr p).drop j) = some ip →
      (∀ b r, r ≠ 8#5 → (R' b).read r = (R b).read r) → Pub R' →
      (∀ b, (m' b).read64 (p.sp + 0x68#64) = (R false).read 25#5) →
      (∀ b, (m' b).read64 (p.sp + 0x70#64) = BitVec.ofNat 64 p.i) →
      (∀ b, (m' b).read32 (p.sp + 0x58#64) = if ip then 0#32 else 1#32) →
      WInv p s (gR p) (fun b => gst p (U b) (R' b) (pcO 0x13fc) (ps' b) (m' b)) →
      TReach k (fun b => TokStop (s b)) (fun b => gst p (U b) (R' b) (pcO 0x13fc) (ps' b) (m' b))
        (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) (fun b => gst p (U b) (R b) (pcO 0x1104) (ps b) (m b))
      (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  let va := (R false).read 25#5
  have hva : ∀ b, (R b).read 25#5 = va := fun b => by
    cases b
    · rfl
    · exact (pR 25#5 (by decide)).symm
  let m1 : Bool → Memory := fun b =>
    ((m b).write64 (p.sp + 0x68#64) va).write64 (p.sp + 0x70#64) (BitVec.ofNat 64 p.i)
  have F8 : ∀ (Rf : Bool → RegFile) (psf : Bool → PState), Pub Rf →
      WInv p s (gR p) (fun b => gst p (U b) (Rf b) (pcO 0x1948) (psf b) (m1 b)) →
      TReach k (fun b => TokStop (s b)) (fun b => gst p (U b) (Rf b) (pcO 0x1948) (psf b) (m1 b))
        (Q810D.TokGoalX H E C env p s) := fun Rf psf _ hw => gx48 hH hE he Rf psf m1 hw
  refine gstp29 he htl 0x1104 25#5 24#5 R ps m va (BitVec.ofNat 64 p.i) rfl (by decide) rfl rfl h29 hva h24
    hW fun hW1 => ?_
  let c := tb p j
  have hx8 : ∀ b, ((((R b).read 8#5).truncate 32).zeroExtend 64 == 0#64) = decide (c = 0#8) := fun b => by
    rw [h8 b]; exact cbz_zb8 c
  by_cases hz : c = 0#8
  · have hT : ∀ b, ((((R b).read 8#5).truncate 32).zeroExtend 64 == 0#64) = true := fun b => by
      rw [hx8 b]; exact decide_eq_true hz
    refine gstepP htl 0x1108 (.cbz .W32 false (.gpr 8#5) 0x00000000000002ec#64) R R ps ps m1 (pcO 0x13f4) rfl
      (by decide) (by simp) rfl (fun _ _ => rfl) hW1
      (fun b => by
        rw [Q786.exec_cbz32]
        simp only [rdW32g _ _ _ _ _ _ 8#5 rfl, hT b, if_true]; simp only [gst]
        rw [show pcO 0x1108 + 0x00000000000002ec#64 = pcO 0x13f4 by decide])
      pR fun hW2 => ?_
    let R3 : Bool → RegFile := fun b => (R b).write 8#5 1#64
    have pR3 : Pub R3 := spub pR _ _
    refine gstepR htl 0x13f4 (.moveWide .W32 .MOVZ (.gpr 8#5) 0x0001#16 0) R R3 ps ps m1 rfl
      (by decide) (by simp) rfl (fun _ _ => rfl) hW2
      (fun b => by rw [exec_movz32 _ _ _ rfl]; simp only [gst]; rw [pc_add4 _ 0x13f4 rfl]; rfl)
      pR3 fun hW3 => ?_
    refine gstr58 he htl 0x13f8 (.gpr 8#5) 1#64 R3 ps m1 rfl (by decide)
      (fun b => by rw [rwn _ _ (by decide)]; exact h29 b)
      (fun b => by
        simp only [CpuState.readReg64, gst]
        rw [show ((8#5 : BitVec 5) == 31#5) = false from rfl]
        simp only [Bool.false_eq_true, if_false]
        exact rws _ _ _)
      hW3 fun hW4 => ?_
    have tm := fun b => tailmem (p := p) (m b) va (BitVec.ofNat 64 p.i) ((1#64 : BitVec 64).truncate 32)
    exact h false R3 ps _ (Or.inl hz) (by rw [drop_nil_of_tb hj hz]; rfl)
      (fun b r hr => rwn _ _ hr) pR3 (fun b => (tm b).1) (fun b => (tm b).2.1)
      (fun b => by rw [(tm b).2.2]; rfl) hW4
  have hT : ∀ b, ((((R b).read 8#5).truncate 32).zeroExtend 64 == 0#64) = false := fun b => by
    rw [hx8 b]; exact decide_eq_false hz
  refine gstepR htl 0x1108 (.cbz .W32 false (.gpr 8#5) 0x00000000000002ec#64) R R ps ps m1 rfl
    (by decide) (by simp) rfl (fun _ _ => rfl) hW1
    (fun b => by
      rw [Q786.exec_cbz32]
      simp only [rdW32g _ _ _ _ _ _ 8#5 rfl, hT b, Bool.false_eq_true, if_false]; simp only [gst]
      rw [pc_add4 _ 0x1108 rfl])
    pR fun hW2 => ?_
  have hjl : j < (tokStr p).length := tb_lt_of_nz hj hz
  refine gcolon htl 0x110c 8#5 0x0000000000000838#64 (pcO 0x1948) R ps m1 rfl rfl (by omega) (by omega)
    (by omega) rfl c h8 pR (by decide) hW2 (fun psf hw => F8 R psf pR hw) fun hc psA hW3 => ?_
  -- ldurb w8, [x9, #-1]
  refine gldb he htl 0x1114 8#5 9#5 (.UnscaledOffset (.gpr 9#5) 0xffffffffffffffff#64)
    0xffffffffffffffff#64 (j + 1) R psA m1 rfl (by decide) (Or.inr rfl) rfl rfl (by decide) (by omega)
    (fun b => by rw [h9 b]; exact tsub1 _ _) hW3 fun hW4 => ?_
  let c1 := tb p (j + 1)
  let R4 : Bool → RegFile := fun b => (R b).write 8#5 (zb8 c1)
  have pR4 : Pub R4 := spub pR _ _
  let psB : Bool → PState := fun _ => flagsWI .SUBS (zb8 c1) 0x070#12
  refine gstepR htl 0x1118 (.addSubImm .W32 .SUBS .xzr (.gpr 8#5) 0x070#12 false) R4 R4 psA psB m1 rfl
    (by decide) (by simp) rfl (fun _ _ => rfl) hW4
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl]; simp only [gst]
      rw [pc_add4 _ 0x1118 rfl, show (R4 b).read 8#5 = zb8 c1 from rws _ _ _])
    pR4 fun hW5 => ?_
  have hne' : ∀ b, ConditionHolds .NE (psB b) = decide (c1 ≠ 0x70#8) := fun b => b_ne70 c1
  by_cases hp' : c1 ≠ 0x70#8
  · have hT : ∀ b, ConditionHolds .NE (psB b) = true := fun b => by rw [hne' b]; exact decide_eq_true hp'
    exact gstepP htl 0x111c (.bCond .NE 0x000000000000082c#64) R4 R4 psB psB m1 (pcO 0x1948) rfl
      (by decide) (by simp) rfl (fun _ _ => rfl) hW5
      (fun b => by
        rw [exec_bcond]; simp only [gst, hT b, if_true]
        rw [show pcO 0x111c + 0x000000000000082c#64 = pcO 0x1948 by decide])
      pR4 (F8 R4 psB pR4)
  have hT' : ∀ b, ConditionHolds .NE (psB b) = false := fun b => by rw [hne' b]; exact decide_eq_false hp'
  refine gstepR htl 0x111c (.bCond .NE 0x000000000000082c#64) R4 R4 psB psB m1 rfl
    (by decide) (by simp) rfl (fun _ _ => rfl) hW5
    (fun b => by
      rw [exec_bcond]; simp only [gst, hT' b, Bool.false_eq_true, if_false]; rw [pc_add4 _ 0x111c rfl])
    pR4 fun hW6 => ?_
  have hpj : c1 = 0x70#8 := Classical.byContradiction hp'
  have hjl1 : j + 1 < (tokStr p).length :=
    tb_lt_of_nz (by omega) (by rw [show tb p (j + 1) = c1 from rfl, hpj]; decide)
  -- ldrb w8, [x9]
  refine gldb he htl 0x1120 8#5 9#5 (.Offset (.gpr 9#5) 0#64) 0#64 (j + 2) R4 psB m1 rfl (by decide)
    (Or.inl rfl) rfl rfl (by decide) (by omega)
    (fun b => by rw [rwn _ _ (by decide), h9 b, BitVec.add_zero]) hW6 fun hW7 => ?_
  let c2 := tb p (j + 2)
  let R5 : Bool → RegFile := fun b => (R4 b).write 8#5 (zb8 c2)
  have pR5 : Pub R5 := spub pR4 _ _
  have hx8' : ∀ b, ((((R5 b).read 8#5).truncate 32).zeroExtend 64 == 0#64) = decide (c2 = 0#8) := fun b => by
    rw [show (R5 b).read 8#5 = zb8 c2 from rws _ _ _]; exact cbz_zb8 c2
  by_cases hz2 : ¬ c2 = 0#8
  · have hT : ∀ b, ((((R5 b).read 8#5).truncate 32).zeroExtend 64 == 0#64) = false := fun b => by
      rw [hx8' b]; exact decide_eq_false hz2
    exact gstepP htl 0x1124 (.cbz .W32 true (.gpr 8#5) 0x0000000000000824#64) R5 R5 psB psB m1 (pcO 0x1948)
      rfl (by decide) (by simp) rfl (fun _ _ => rfl) hW7
      (fun b => by
        rw [Q786.exec_cbnz32]
        simp only [rdW32g _ _ _ _ _ _ 8#5 rfl, hT b, Bool.false_eq_true, if_false]; simp only [gst]
        rw [show pcO 0x1124 + 0x0000000000000824#64 = pcO 0x1948 by decide])
      pR5 (F8 R5 psB pR5)
  have hz2' : c2 = 0#8 := Classical.byContradiction hz2
  have hT2 : ∀ b, ((((R5 b).read 8#5).truncate 32).zeroExtend 64 == 0#64) = true := fun b => by
    rw [hx8' b]; exact decide_eq_true hz2'
  refine gstepR htl 0x1124 (.cbz .W32 true (.gpr 8#5) 0x0000000000000824#64) R5 R5 psB psB m1
    rfl (by decide) (by simp) rfl (fun _ _ => rfl) hW7
    (fun b => by
      rw [Q786.exec_cbnz32]
      simp only [rdW32g _ _ _ _ _ _ 8#5 rfl, hT2 b, if_true]; simp only [gst]
      rw [pc_add4 _ 0x1124 rfl])
    pR5 fun hW8 => ?_
  -- stur wzr, [x29, #-72] ; b 13fc
  refine gstr58 he htl 0x1128 .xzr 0#64 R5 psB m1 rfl (by decide)
    (fun b => by rw [rwn _ _ (by decide), rwn _ _ (by decide)]; exact h29 b) (fun b => rfl) hW8
    fun hW9 => ?_
  refine gstepP htl 0x112c (.b 0x00000000000002d0#64) R5 R5 psB psB _ (pcO 0x13fc) rfl
    (by decide) (by simp) rfl (fun _ _ => rfl) hW9
    (fun b => by
      rw [Q786.exec_b]; simp only [gst]
      rw [show pcO (0x1128 + 4) + 0x00000000000002d0#64 = pcO 0x13fc by decide])
    pR5 fun hW10 => ?_
  have tm := fun b => tailmem (p := p) (m b) va (BitVec.ofNat 64 p.i) ((0#64 : BitVec 64).truncate 32)
  refine h true R5 psB _ (Or.inr hc) ?_ (fun b r hr => by rw [rwn _ _ hr, rwn _ _ hr]) pR5
    (fun b => (tm b).1) (fun b => (tm b).2.1) (fun b => by rw [(tm b).2.2]; rfl) hW10
  rw [tok_drop_cons hjl, tok_drop_cons hjl1, drop_nil_of_tb (by omega) hz2', show tb p j = c from rfl, hc,
    show tb p (j + 1) = c1 from rfl, hpj]
  exact ip_p

end Q850.Gat

end
end

section
section
/-!
# q850 `gather:` parse assembled: `g_parse_pf` (DAt at `0x1001ef4` -> `GAt` at `0x10023fc`)

`gfield1` -> `gf2` -> `gf3` -> `gf4` -> `gf5` -> `gtail`, the specification by `gspec`.
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New Q850.Seal

namespace Q850.Gat

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {s : Bool → State}
  {k : State → State}

theorem slot_gR (he : TokEntry H E C env p s) {a : BitVec 64} (h : slot p a) : gR p a := by
  have h48 := gh48 he
  have e1 : (p.sp + 0x70#64).toNat = p.sp.toNat + 0x70 := toNat_add_ofNat _ 0x70 (by omega)
  have e2 : (p.sp + 0x58#64).toNat = p.sp.toNat + 0x58 := toNat_add_ofNat _ 0x58 (by omega)
  unfold slot InRange at h
  unfold gR InRange
  rw [e1] at h
  rw [e2]
  omega

theorem kp_of {r : BitVec 5} (h : 18 < r.toNat) : KP r := Or.inr h

theorem g_parse_pf (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    (he : TokEntry H E C env p s) {V : Bool → State} (hV : DAt p s (slot p) 0x1001ef4#64 V)
    (hpre : Pre p 7 litGather)
    (h : ∀ Y si nl ad il tl ip, GAt p s Y si nl ad il tl ip →
      TReach k (fun b => TokStop (s b)) Y (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s) := by
  obtain ⟨r, hr⟩ : ∃ r, tokStr p = litGather ++ r := tokStr_pre (lit := litGather) rfl (by decide) hpre
  have h6 : 6 < (tokStr p).length := by rw [hr, List.length_append]; simp [litGather]; omega
  have hc6 : tb p 6 = 0x3a#8 := by rw [Q804.New.tb_pre hr 6 (by decide)]; rfl
  have hda := tokEntry_drvAt he
  have csV : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 27#5 →
      (V b).regs.read i = (s b).regs.read i := fun b i a1 a2 a3 => hV.cs b i a1 a2 a3
  let R0 : Bool → RegFile := fun b => (V b).regs
  have v20 : ∀ b, (R0 b).read 20#5 = 10#64 := fun b =>
    (csV b 20#5 (by decide) (by decide) (by decide)).trans (hda b).2.2.1
  have v21 : ∀ b, (R0 b).read 21#5 = 0x10000000000#64 := fun b =>
    (csV b 21#5 (by decide) (by decide) (by decide)).trans ((hda b).2.2.2.1.trans (by rw [maxLen_eq]))
  have v22 : ∀ b, (R0 b).read 22#5 = 0x199999999999999a#64 := fun b =>
    (csV b 22#5 (by decide) (by decide) (by decide)).trans (hda b).2.2.2.2.1
  have hW0' : WInv p s (gR p) V := wInv_of (callInv_monoR hV.inv (fun a ha => slot_gR he ha))
  have pR0 : Pub R0 := fun i hi => wInv_low hW0' i (by omega)
  have eV : ∀ b, V b = gst p (V b) (R0 b) (pcO 0xef4) ((V b).pstate) ((V b).mem) := fun b => by
    simp only [gst, R0]
    rw [show p.sp = (V b).sp from (hV.inv.sp b).symm, show pcO 0xef4 = (V b).pc from (hV.pc b).symm]
  have hW0 := winv_eq eV hW0'
  refine treach_congr eV ?_
  refine gfield1 hH hE he (fun b => (V b).mem) R0 (fun b => (V b).pstate) h6 hc6 hV.x27 v20 v21 v22 pR0 hW0 ?_
  intro si j1 R1 ps1 f1 hj1 hcj1 hsi hsl hent h26 h12 h8 h9 h10 h11 ag1 h0 pR1 hW1
  have a1 : ∀ b (i : BitVec 5), 18 < i.toNat → i ≠ 26#5 → (R1 b).read i = (R0 b).read i :=
    fun b i hi h26' => ag1 b i (kp_of hi) h26' (fun e => by subst e; simp at hi)
  refine gf2 hH hE he _ R1 ps1 j1 hj1 h12 h8 h9 h10 h11 h0
    (fun b => (a1 b 20#5 (by decide) (by decide)).trans (v20 b))
    (fun b => (a1 b 21#5 (by decide) (by decide)).trans (v21 b))
    (fun b => (a1 b 22#5 (by decide) (by decide)).trans (v22 b)) pR1 hW1 ?_
  intro nl j2 R2 ps2 hd2 hdig2 hlt2 hj2 hnd2 hnl h27 h15 hE2 ag2 pR2 hW2
  have a2 : ∀ b (i : BitVec 5), 18 < i.toNat → i ≠ 26#5 → i ≠ 27#5 → (R2 b).read i = (R0 b).read i :=
    fun b i hi h26' h27' => (ag2 b i (kp_of hi) h27').trans (a1 b i hi h26')
  refine gf3 hH hE he _ R2 ps2 j2 hj2 h15 hE2
    (fun b => (a2 b 20#5 (by decide) (by decide) (by decide)).trans (v20 b))
    (fun b => (a2 b 21#5 (by decide) (by decide) (by decide)).trans (v21 b))
    (fun b => (a2 b 22#5 (by decide) (by decide) (by decide)).trans (v22 b)) pR2 hW2 ?_
  intro ad j3 R3 ps3 hc2 hd3 hdig3 hlt3 hj3 hnd3 had h28 h9' hE3 ag3 pR3 hW3
  have hj2l : j2 < (tokStr p).length := tb_lt_of_nz hj2 (by rw [hc2]; decide)
  have f2 : field maxLen ((tokStr p).drop j1) = some (nl, (tokStr p).drop j2) :=
    field_ok hj1 hcj1 hd2 hj2 hc2 hdig2
  have a3 : ∀ b (i : BitVec 5), 18 < i.toNat → i ≠ 26#5 → i ≠ 27#5 → i ≠ 28#5 →
      (R3 b).read i = (R0 b).read i :=
    fun b i hi h26' h27' h28' => (ag3 b i (kp_of hi) h28').trans (a2 b i hi h26' h27')
  refine gf4 hH hE he _ R3 ps3 j3 hj3 h9' hE3
    (fun b => (a3 b 20#5 (by decide) (by decide) (by decide) (by decide)).trans (v20 b))
    (fun b => (a3 b 21#5 (by decide) (by decide) (by decide) (by decide)).trans (v21 b))
    (fun b => (a3 b 22#5 (by decide) (by decide) (by decide) (by decide)).trans (v22 b)) pR3 hW3 ?_
  intro il j4 R4 ps4 hc3 hd4 hdig4 hlt4 hj4 hnd4 hil h19 h11' hE4 ag4 pR4 hW4
  have hj3l : j3 < (tokStr p).length := tb_lt_of_nz hj3 (by rw [hc3]; decide)
  have f3 : field maxLen ((tokStr p).drop j2) = some (ad, (tokStr p).drop j3) :=
    field_ok hj2l hc2 hd3 hj3 hc3 hdig3
  have a4 : ∀ b (i : BitVec 5), 18 < i.toNat → i ≠ 26#5 → i ≠ 27#5 → i ≠ 28#5 → i ≠ 19#5 →
      (R4 b).read i = (R0 b).read i :=
    fun b i hi h26' h27' h28' h19' => (ag4 b i (kp_of hi) h19').trans (a3 b i hi h26' h27' h28')
  refine gf5 hH hE he _ R4 ps4 j4 hj4 h11' hE4
    (fun b => (a4 b 20#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (v20 b))
    (fun b => (a4 b 21#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (v21 b))
    (fun b => (a4 b 22#5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (v22 b))
    pR4 hW4 ?_
  intro tl j5 R5 ps5 hc4 hd5 hdig5 hlt5 hj5 hnd5 htl h23 h8' hI5 ag5 pR5 hW5
  have hj4l : j4 < (tokStr p).length := tb_lt_of_nz hj4 (by rw [hc4]; decide)
  have f4 : field maxLen ((tokStr p).drop j3) = some (il, (tokStr p).drop j4) :=
    field_ok hj3l hc3 hd4 hj4 hc4 hdig4
  have a5 : ∀ b (i : BitVec 5), 18 < i.toNat → i ≠ 26#5 → i ≠ 27#5 → i ≠ 28#5 → i ≠ 19#5 → i ≠ 23#5 →
      (R5 b).read i = (R0 b).read i :=
    fun b i hi h26' h27' h28' h19' h23' => (ag5 b i (kp_of hi) h23').trans (a4 b i hi h26' h27' h28' h19')
  refine gtail hH hE he _ R5 ps5 j5 hj5 h8' hI5
    (fun b => (a5 b 29#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (dAt_x29 he hV b))
    (fun b => (a5 b 24#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (dAt_x24 he hV b)) pR5 hW5 ?_
  intro ip R6 ps6 m6 hDl hip ag6 pR6 hm68 hm70 hm58 hW6
  have f5 : field maxLen ((tokStr p).drop j4) = some (tl, (tokStr p).drop j5) := by
    rcases hDl with hz | hcol
    · exact field_ok0 hj4l hc4 hd5 hj5 hz hdig5
    · exact field_ok hj4l hc4 hd5 hj5 hcol hdig5
  have a6 : ∀ b (i : BitVec 5), 18 < i.toNat → i ≠ 26#5 → i ≠ 27#5 → i ≠ 28#5 → i ≠ 19#5 → i ≠ 23#5 →
      (R6 b).read i = (R0 b).read i :=
    fun b i hi h26' h27' h28' h19' h23' =>
      (ag6 b i (fun e => by subst e; simp at hi)).trans (a5 b i hi h26' h27' h28' h19' h23')
  have n8 : ∀ i : BitVec 5, 18 < i.toNat → i ≠ 8#5 := fun i hi e => by subst e; simp at hi
  refine h _ si nl ad il tl ip ⟨hW6, fun b => rfl, fun b => rfl, fun b i hi1 hi2 h23' h26' h27' h28' => ?_,
    fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, hm70, hm58,
    gspec hr f1 f2 f3 f4 f5 hip, entB_one hent, ⟨hnl, had, hil, htl⟩⟩
  · have h19' : i ≠ 19#5 := fun e => by subst e; simp at hi1
    show (R6 b).read i = _
    rw [a6 b i (by omega) h26' h27' h28' h19' h23']
    exact csV b i (by omega) hi2 h27'
  · show (R6 b).read _ = _
    rw [ag6 b 19#5 (by decide), ag5 b 19#5 (kp_of (by decide)) (by decide)]; exact h19 b
  · show (R6 b).read _ = _
    rw [ag6 b 23#5 (by decide)]; exact h23 b
  · show (R6 b).read _ = _
    rw [ag6 b 26#5 (by decide), ag5 b 26#5 (kp_of (by decide)) (by decide),
      ag4 b 26#5 (kp_of (by decide)) (by decide), ag3 b 26#5 (kp_of (by decide)) (by decide),
      ag2 b 26#5 (kp_of (by decide)) (by decide)]; exact h26 b
  · show (R6 b).read _ = _
    rw [ag6 b 27#5 (by decide), ag5 b 27#5 (kp_of (by decide)) (by decide),
      ag4 b 27#5 (kp_of (by decide)) (by decide), ag3 b 27#5 (kp_of (by decide)) (by decide)]; exact h27 b
  · show (R6 b).read _ = _
    rw [ag6 b 28#5 (by decide), ag5 b 28#5 (kp_of (by decide)) (by decide),
      ag4 b 28#5 (kp_of (by decide)) (by decide)]; exact h28 b
  · show (m6 b).read64 _ = _
    rw [hm68 b]
    have e25 : (R5 false).read 25#5 = (R5 b).read 25#5 := by
      cases b
      · rfl
      · exact pR5 25#5 (by decide)
    rw [e25, a5 b 25#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact csV b 25#5 (by decide) (by decide) (by decide)

end Q850.Gat

end
end

section
section
/-!
# q850 `gather:`: the command lemma assembled from the phases
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796 Q804.New Q850.Seal

namespace Q850.Gat

variable {H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
  {E : HeapEnv → Live → List (BitVec 32) → State → Prop}
  {C : HeapEnv → BitVec 64 → Ctx → State → Prop} {env : HeapEnv} {p : DrvArgs} {k : State → State}
  {s : Bool → State} {Y : Bool → State} {si nl ad il tl : Nat} {ip : Bool}

/-- The body: from the parsed token at `0x10023fc` to the token's goal. -/
theorem g_body_of (hz : GEnv k H E C env p s Y si nl ad il tl ip) :
    TReach k (fun b => TokStop (s b)) Y (Q810D.TokGoalX H E C env p s) :=
  g_secrets_pf hz fun _ _ _ _ _ _ h5 => g_aead_pf hz h5 fun _ _ _ _ h6 hr =>
    g_write_pf hz h6 hr fun _ h7 => g_free_pf hz h7 fun _ h8 => g_fin_pf hz h8

theorem cmd_gather_main (hk : KernelOk k)
    (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    (hO : OsslOk (kernelProgram k) H) (hC : CtxOk (kernelProgram k) H E C)
    (he : TokEntry H E C env p s) (hsp : ∀ b, StdinPos p (s b)) :
    Q810D.CmdX k H E C env p s 0x1001ef4#64 (Pre p 7 litGather) :=
  fun _ hV hpre => g_parse_pf hH hE he hV hpre
    fun _ _ _ _ _ _ _ hY => g_body_of ⟨hk, hH, hE, hO, hC, he, hsp, hY⟩

end Q850.Gat

end
end

section
section
/-!
# q850: `cmd_gather_v3` from the `gather:` development
-/

open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok

theorem ChachaPolyCt.DrvTok.cmd_gather_v3_dev :
    ∀ k, KernelOk k →
      ∀ HInv EInv CInv,
        HeapOk_v2 (kernelProgram k) HInv → ErrOk (kernelProgram k) HInv EInv →
        OsslOk (kernelProgram k) HInv → CtxOk (kernelProgram k) HInv EInv CInv →
        ∀ env p s, TokEntry_v2 HInv EInv CInv env p s →
          Cmd_v2 k HInv EInv CInv env p s 0x1001ef4#64 (Pre p 7 litGather) :=
  fun _ hk _ _ _ hH hE hO hC _ _ _ he =>
    Q810D.cmd_v2_of_X he (Q850.Gat.cmd_gather_main hk hH hE hO hC (Q810D.toV1 he)
      (fun b => (he.2.2.2.2.1 b).2))

end
end

end
end

section
open ChachaPolyCt.DrvTok

open ChachaPolyCt


theorem solution :
    ∀ k, KernelOk k →
      ∀ HInv EInv CInv,
        HeapOk_v2 (kernelProgram k) HInv → ErrOk (kernelProgram k) HInv EInv →
        OsslOk (kernelProgram k) HInv → CtxOk (kernelProgram k) HInv EInv CInv →
        ∀ env p s, TokEntry_v2 HInv EInv CInv env p s →
          Cmd_v2 k HInv EInv CInv env p s 0x1001ef4#64 (Pre p 7 litGather) := by
  apply ChachaPolyCt.DrvTok.cmd_gather_v3_dev <;> assumption

end
