-- Prove2me | solution 1 for ChachaPolyCt.DrvTok.cmd_new_v3
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-14T03:33:08.240797+00:00
-- url     : https://prove2.me/submissions/2b0cee14-1245-4e77-87a7-dedf1363ba26
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_30.hex_68.Def_ChachaPolyCt_DrvTok_v2
import Definitions.hex_2c.hex_e3.Def_ChachaPolyCt_Driver
import Definitions.hex_ce.hex_30.Def_ChachaPolyCt_DrvTok
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Theorems.hex_e7.hex_15.Thm_ChachaPolyCt_ioOk
import Theorems.hex_bb.hex_58.Thm_ChachaPolyCt_startOk_and_exitOk_v2
import Definitions.hex_11.hex_1a.Def_ChachaPolyCt_Heap_v2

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

theorem read32_write64_apart (m : Memory) (a x v : BitVec 64) (h : Apart x 4 a 8) :
    (m.write64 a v).read32 x = m.read32 x :=
  read32_congr (P := fun y => Off y a 8) (fun y hy => read8_write64_off m a y v hy) x h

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

/-- Rewrite the current pair of states. -/
theorem _root_.ChachaPolyCt.DrvTok.TReach.congr {S' : Bool → State} (e : ∀ b, S b = S' b) (h : TReach k St S' Q) :
    TReach k St S Q := by
  have : S = S' := funext e
  subst this; exact h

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

/-- The token's secrets with the argument registers `x0`–`x2` public. -/
def secArgs (p : DrvArgs) : Secrets :=
  { drvSec p false with regs := fun i => (drvSec p false).regs i ∧ ¬ (i = 0#5 ∨ i = 1#5 ∨ i = 2#5) }

theorem bitvec5_cases (i : BitVec 5) (h : i.toNat < 3) : i = 0#5 ∨ i = 1#5 ∨ i = 2#5 := by
  have : i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2 := by omega
  rcases this with h | h | h
  · left; exact BitVec.eq_of_toNat_eq h
  · right; left; exact BitVec.eq_of_toNat_eq h
  · right; right; exact BitVec.eq_of_toNat_eq h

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

/-- Changing registers and `pc` keeps `CallInv` when every register outside `x0`–`x18` ends equal
in the two runs. -/
theorem callInv_regs {p : DrvArgs} {s₀ S : Bool → State} {R : BitVec 64 → Prop}
    (h : CallInv p s₀ S R) (Rf : Bool → RegFile) (pc' : BitVec 64)
    (hpub : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (Rf false).read i = (Rf true).read i) :
    CallInv p s₀ (fun b => { S b with regs := Rf b, pc := pc' }) R := by
  obtain ⟨g, il, sp, en, fr, pv, os, tp, low⟩ := h
  obtain ⟨_, l2, l3, l4, l5, l6, l7, l8, _, l10, l11, l12, l13, l14, l15⟩ := low
  exact ⟨fun b => g b, il, sp, en, fr, pv, os, tp,
    ⟨fun i hi => hpub i (by simpa [drvSec] using hi), l2, l3, l4, l5, l6, l7, l8, rfl, l10, l11,
      l12, l13, l14, l15⟩⟩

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

/-- The stack facts from the driver's state. -/
theorem stack_facts {s : State} (hd : DrvMem H E env p s) :
    (∀ a, DrvScratch p a → IsRw s.mem a ∧ ¬ InImage a) ∧
    p.stackLo.toNat + drvStackNeed ≤ p.sp.toNat ∧ p.sp.toNat ≤ 2 ^ 48 ∧ p.sp.toNat % 16 = 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreg, -, -, -, hal, hlo, h48⟩ := hd
  refine ⟨fun a ha => ⟨(hreg a (Or.inr ha)).2, env.others_offImage a (hreg a (Or.inr ha)).1⟩,
    hlo, by simp only [mainFrameSize] at h48; omega, hal⟩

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

theorem slot_mainLocals {p : DrvArgs} (h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48) {a : BitVec 64}
    (h : slot p a) : MainLocals p a := by
  unfold slot InRange at h
  unfold MainLocals InRange mainLocalsSize
  simp only [mainFrameSize] at h48
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h
  omega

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

theorem exec_subsp (s : State) (imm : BitVec 12) :
    execInstPure (.addSubImm .W64 .SUB .sp .sp imm false) s
      = { s with sp := s.sp - imm.setWidth 64, pc := s.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]
  rw [awc_sub]

theorem exec_addsp (s : State) (imm : BitVec 12) :
    execInstPure (.addSubImm .W64 .ADD .sp .sp imm false) s
      = { s with sp := s.sp + imm.setWidth 64, pc := s.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC]
  rw [addWC_add]

theorem exec_addspr (s : State) (d : BitVec 5) (imm : BitVec 12) (hd : (d == 31#5) = false) :
    execInstPure (.addSubImm .W64 .ADD (.gpr d) .sp imm false) s
      = { s with regs := s.regs.write d (s.sp + imm.setWidth 64), pc := s.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd]
  rw [addWC_add]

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

theorem exec_ret (s : State) : execInstPure (.ret (.gpr 30#5)) s = { s with pc := s.regs.read 30#5 } := by
  simp [execInstPure, CpuState.readReg64, CpuState.setPC]

theorem exec_movxzr (s : State) (d : BitVec 5) (hd : (d == 31#5) = false) :
    execInstPure (.logicalShift .W64 .ORR (.gpr d) .xzr .xzr .LSL 0) s
      = { s with regs := s.regs.write d 0#64, pc := s.pc + 4#64 } := by
  simp [execInstPure, execLogicalShift, evalLogical, shiftVal, CpuState.readReg,
    CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, shift64]

theorem exec_stp (s : State) (a c : BitVec 5) (off ea : BitVec 64)
    (ha : (a == 31#5) = false) (hc : (c == 31#5) = false)
    (hal : s.spAligned = true) (hea : s.sp + off = ea)
    (hw1 : RwN s.mem ea 8) (hw2 : RwN s.mem (ea + 8#64) 8) :
    execInstPure (.stp .W64 (.gpr a) (.gpr c) (.Offset .sp off)) s
      = { s with mem := (s.mem.write64 ea (s.regs.read a)).write64 (ea + 8#64) (s.regs.read c), pc := s.pc + 4#64 } := by
  simp only [execInstPure, execStp, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, hal,
    evalAddrMode, CpuState.readReg64, hea, MemWidth.bytes, canWrite_rw hw1, canWrite_rw hw2,
    Bool.and_self, Bool.not_true, Bool.false_eq_true, if_false, ha, hc, Mem.writeSized,
    CpuState.setMem, CpuState.advancePC]

theorem eff_stp (s s' : State) (a c : BitVec 5) (off ea : BitVec 64) (hdit : s.dit = true)
    (hal : s.spAligned = true) (hea : s.sp + off = ea)
    (hw1 : RwN s.mem ea 8) (hw2 : RwN s.mem (ea + 8#64) 8) :
    instEffects s s' (.stp .W64 (.gpr a) (.gpr c) (.Offset .sp off))
      = [.memWrite ea 8, .memWrite (ea + 8#64) 8] := by
  have h2 : s.mem.canWrite (ea + BitVec.ofNat 64 8) 8 = true := canWrite_rw hw2
  simp only [instEffects, hdit, isDitCovered, Bool.and_true, if_true, instEffectsBase,
    checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, hal, evalAddrMode,
    CpuState.readReg64, hea, pairMemWidth, MemWidth.bytes, canWrite_rw hw1, h2, Bool.and_self,
    Bool.not_true, Bool.false_eq_true, if_false]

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

theorem callInv_frame {p : DrvArgs} {s₀ S : Bool → State} {R R' : BitVec 64 → Prop}
    (h : CallInv p s₀ S R) (hR : ∀ a, DrvScratch p a ∨ R a → DrvScratch p a ∨ R' a) :
    CallInv p s₀ S R' :=
  ⟨h.good, h.il, h.sp, h.envok, fun b => memFrame_mono (h.fr b) hR, h.pv, h.os, h.tp, h.low⟩

/-- An 8-byte store to the scratch stack (values may differ in the two runs: the scratch stack is
secret) keeps `CallInv`. -/
theorem callInv_storeS {p : DrvArgs} {s₀ S : Bool → State} {R : BitVec 64 → Prop}
    (hinv : CallInv p s₀ S R) (ea pc' : BitVec 64) (v : Bool → BitVec 64)
    (hw : ∀ b, RwN (S b).mem ea 8)
    (hR : ∀ i, i < 8 → R (ea + BitVec.ofNat 64 i))
    (hscr : ∀ i, i < 8 → DrvScratch p (ea + BitVec.ofNat 64 i))
    (hni : ∀ i, i < 8 → ¬ InImage (ea + BitVec.ofNat 64 i)) :
    CallInv p s₀ (fun b => { S b with mem := (S b).mem.write64 ea (v b), pc := pc' }) R := by
  have hpv := fun b => write64_pv (m := (S b).mem) (v b) (hw b)
  have img : ∀ x, InImage x → Off x ea 8 := fun x hx =>
    off_of_ne (fun i hi e => hni i hi (e ▸ hx))
  obtain ⟨g, il, sp, en, fr, pv, os, tp, low⟩ := hinv
  refine ⟨fun b => ⟨?_, (g b).2.1, (g b).2.2⟩, fun b => ?_, sp, fun b => ?_, fun b x hx => ?_,
    fun b x => ?_, os, tp, ?_⟩
  · exact code_write64 (v b) (g b).1 (hw b)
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
    refine ⟨l1, l2, l3, l4, fun a => by rw [(hpv false a).1, (hpv true a).1]; exact l5 a,
      fun a => by rw [(hpv false a).2, (hpv true a).2]; exact l6 a,
      fun a ha => ?_, l8, rfl, l10, l11, l12, l13, l14, l15⟩
    have hoff : Off a ea 8 := off_of_ne (fun i hi e => ha (Or.inr (e ▸ hscr i hi)))
    simp only
    rw [read8_write64_off _ _ _ _ hoff, read8_write64_off _ _ _ _ hoff]
    exact l7 a ha

theorem wInv_store {p : DrvArgs} {s₀ Y : Bool → State} {R : BitVec 64 → Prop}
    (h : WInv p s₀ R Y) (ea : BitVec 64) (v pcf : Bool → BitVec 64)
    (hw : ∀ b, RwN (Y b).mem ea 8)
    (hR : ∀ i, i < 8 → R (ea + BitVec.ofNat 64 i))
    (hscr : ∀ i, i < 8 → DrvScratch p (ea + BitVec.ofNat 64 i))
    (hni : ∀ i, i < 8 → ¬ InImage (ea + BitVec.ofNat 64 i)) :
    WInv p s₀ R (fun b => { Y b with mem := (Y b).mem.write64 ea (v b), pc := pcf b }) :=
  callInv_storeS h ea 0#64 v hw hR hscr hni

/-- Change `sp` and `pc` in both runs alike: keeps `LowEq`. -/
theorem lowEq_sppc {S : Secrets} {u v : State} (h : LowEq S u v) (x y : BitVec 64) :
    LowEq S { u with sp := x, pc := y } { v with sp := x, pc := y } := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, _, _, l10, l11, l12, l13, l14, l15⟩ := h
  exact ⟨l1, l2, l3, l4, l5, l6, l7, rfl, rfl, l10, l11, l12, l13, l14, l15⟩

/-- Two 8-byte ranges at offsets `a`, `c` from one base are apart. -/
theorem apart_q (q : BitVec 64) (a c : Nat) (ha : a < 2 ^ 32) (hc : c < 2 ^ 32)
    (h : a + 8 ≤ c ∨ c + 8 ≤ a) :
    Apart (q + BitVec.ofNat 64 a) 8 (q + BitVec.ofNat 64 c) 8 := by
  intro i hi
  unfold Off
  have := q.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The scratch stack between `stackLo` and `sp`. -/
theorem scr_q {p : DrvArgs} (hlo : p.stackLo.toNat + drvStackNeed ≤ p.sp.toNat) (o i : Nat)
    (hoi : o + i < 0x30) : DrvScratch p (p.sp - 0x30#64 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  unfold DrvScratch stackBelow
  have := p.sp.isLt
  simp only [drvStackNeed] at hlo
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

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

/-- `p.sp - 0x30` is 16-byte aligned. -/
theorem q_al {p : DrvArgs} (hal : p.sp.toNat % 16 = 0) (hlo : 0x30 ≤ p.sp.toNat) :
    (p.sp - 0x30#64).toNat % 16 = 0 := by
  rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega

theorem rwN_q {p : DrvArgs} {s₀ Y : Bool → State} {R : BitVec 64 → Prop}
    (hW : WInv p s₀ R Y) (hstk : ∀ b a, DrvScratch p a → IsRw (s₀ b).mem a ∧ ¬ InImage a)
    (hlo : p.stackLo.toNat + drvStackNeed ≤ p.sp.toNat) (b : Bool) (o : Nat) (ho : o + 8 ≤ 0x30) :
    RwN (Y b).mem (p.sp - 0x30#64 + BitVec.ofNat 64 o) 8 := fun i hi => by
  have hs := scr_q hlo o i (by omega)
  exact isRw_of_pv (hW.pv b _).1 (hW.pv b _).2 (hstk b _ hs).1

theorem q_add8 (q : BitVec 64) (o : Nat) : q + BitVec.ofNat 64 o + 8#64 = q + BitVec.ofNat 64 (o + 8) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-- `stp xa, xc, [sp, #oo]` in a frame `sp = p.sp - 0x30` under `WInv`. -/
theorem wstp {p : DrvArgs} {s₀ Y : Bool → State} {R : BitVec 64 → Prop}
    (htl : TokLike St) (o : Nat) (a c : BitVec 5) (oo : Nat)
    (hdec : decode (word o) = some (.stp .W64 (.gpr a) (.gpr c) (.Offset .sp (BitVec.ofNat 64 oo))))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hnl : BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue)
    (ha : (a == 31#5) = false) (hc : (c == 31#5) = false) (hoo : oo + 16 ≤ 0x30)
    (hW : WInv p s₀ R Y) (hRs : ∀ x, DrvScratch p x → R x)
    (hstk : ∀ b a, DrvScratch p a → IsRw (s₀ b).mem a ∧ ¬ InImage a)
    (hlo : p.stackLo.toNat + drvStackNeed ≤ p.sp.toNat) (hal : p.sp.toNat % 16 = 0)
    (hpc : ∀ b, (Y b).pc = BitVec.ofNat 64 (0x1001000 + o)) (hsp : ∀ b, (Y b).sp = p.sp - 0x30#64)
    (h : WInv p s₀ R (fun b => { Y b with
        mem := ((Y b).mem.write64 (p.sp - 0x30#64 + BitVec.ofNat 64 oo) ((Y b).regs.read a)).write64 (p.sp - 0x30#64 + BitVec.ofNat 64 (oo + 8)) ((Y b).regs.read c), pc := BitVec.ofNat 64 (0x1001000 + o) + 4#64 }) →
      TReach k St (fun b => { Y b with
        mem := ((Y b).mem.write64 (p.sp - 0x30#64 + BitVec.ofNat 64 oo) ((Y b).regs.read a)).write64 (p.sp - 0x30#64 + BitVec.ofNat 64 (oo + 8)) ((Y b).regs.read c), pc := BitVec.ofNat 64 (0x1001000 + o) + 4#64 }) Q) :
    TReach k St Y Q := by
  have hqal : (p.sp - 0x30#64).toNat % 16 = 0 := q_al hal (by simp only [drvStackNeed] at hlo; omega)
  have hqa : ∀ b, (Y b).spAligned = true := fun b => by
    show (((Y b).sp &&& 0b1111#64) == 0#64) = true
    rw [hsp b]; exact spAligned_of hqal
  let ea := p.sp - 0x30#64 + BitVec.ofNat 64 oo
  have hw1 : ∀ b, RwN (Y b).mem ea 8 := fun b => rwN_q hW hstk hlo b oo (by omega)
  have hw2 : ∀ b, RwN (Y b).mem (ea + 8#64) 8 := fun b => by
    rw [q_add8]; exact rwN_q hW hstk hlo b (oo + 8) (by omega)
  have hea : ∀ b, (Y b).sp + BitVec.ofNat 64 oo = ea := fun b => by rw [hsp b]
  refine tstep _ o _ [.memWrite ea 8, .memWrite (ea + 8#64) 8] (fun b s => { s with
      mem := (s.mem.write64 ea (s.regs.read a)).write64 (p.sp - 0x30#64 + BitVec.ofNat 64 (oo + 8)) (s.regs.read c), pc := BitVec.ofNat 64 (0x1001000 + o) + 4#64 })
    hdec rfl ho h4 (by simp) (wInv_good hW) hpc
    (fun b => not_stop htl (wInv_good hW b).2.1 (by rw [hpc b]; exact hnl.1) (by rw [hpc b]; exact hnl.2))
    (fun b => by rw [exec_stp _ _ _ _ _ ha hc (hqa b) (hea b) (hw1 b) (hw2 b), q_add8, hpc b])
    (fun b => eff_stp _ _ _ _ _ _ (wInv_good hW b).2.2 (hqa b) (hea b) (hw1 b) (hw2 b))
    (clean_write2 _ _ _ _) ?_
  have ni : ∀ (b : Bool) (j i : Nat), j + i < 0x30 → ¬ InImage (p.sp - 0x30#64 + BitVec.ofNat 64 j + BitVec.ofNat 64 i) :=
    fun b j i hji => (hstk b _ (scr_q hlo j i hji)).2
  have hW1 := wInv_store hW ea (fun b => (Y b).regs.read a) (fun _ => 0#64) hw1
    (fun i hi => hRs _ (scr_q hlo oo i (by omega))) (fun i hi => scr_q hlo oo i (by omega))
    (fun i hi => ni false oo i (by omega))
  have hW2 := wInv_store hW1 (p.sp - 0x30#64 + BitVec.ofNat 64 (oo + 8)) (fun b => (Y b).regs.read c)
    (fun _ => BitVec.ofNat 64 (0x1001000 + o) + 4#64)
    (fun b => by
      have := hw2 b; rw [q_add8] at this
      exact fun i hi => isRw_of_pv (write64_pv _ (hw1 b) _).1 (write64_pv _ (hw1 b) _).2 (this i hi))
    (fun i hi => hRs _ (scr_q hlo (oo + 8) i (by omega))) (fun i hi => scr_q hlo (oo + 8) i (by omega))
    (fun i hi => ni false (oo + 8) i (by omega))
  exact h hW2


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

theorem lowEq_of_wInv {p : DrvArgs} {s₀ Y : Bool → State} {R : BitVec 64 → Prop}
    (h : WInv p s₀ R Y) (hsp : (Y false).sp = (Y true).sp) (hpc : (Y false).pc = (Y true).pc) :
    LowEq (drvSec p false) (Y false) (Y true) := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, _, _, l10, l11, l12, l13, l14, l15⟩ := h.low
  exact ⟨l1, l2, l3, l4, l5, l6, l7, hsp, hpc, l10, l11, l12, l13, l14, l15⟩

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

/-- `DrvMem` does not read the output trace. -/
theorem drvMem_os {prog : Program} (hH : HeapOk_v2 prog H) (hE : ErrOk prog H E) {s : State}
    (hd : DrvMem H E env p s) (t : List TraceEvent) :
    DrvMem H E env p { s with os := { s.os with trace := t } } := by
  obtain ⟨d1, d2, dH, dE, dB, dPre, dHk, dEnv, dSl, dNs, dCap, dLe, dC0, dEnt, dArgv, dAb, dPb,
    dIn, dOut, dReg, dAo, dDis, dExit, dAl, dLo, dHi⟩ := hd
  refine ⟨d1, d2, ?_, ?_, dB, dPre, dHk, dEnv, dSl, dNs, dCap, dLe, dC0, dEnt, dArgv, dAb, dPb,
    dIn, dOut, dReg, dAo, dDis, dExit, dAl, dLo, dHi⟩
  · exact hH.frame env p.L p.R p.b p.n p.t s _ dH ⟨fun a => ⟨rfl, rfl⟩, fun a _ _ _ => rfl, rfl, rfl,
      rfl, rfl⟩
  · exact hE.frame env p.O p.Q s _ dE ⟨fun a _ => ⟨rfl, rfl, rfl⟩, rfl⟩

/-- `drvMem_of_frame` with the output trace changed. -/
theorem drvMem_trace {prog : Program} (hH : HeapOk_v2 prog H) (hE : ErrOk prog H E) {s₀ s : State}
    (hd : DrvMem H E env p s₀) (hst : s.status = .Running) (hsp : s.sp = s₀.sp)
    (hpv : ∀ a, s.mem.perm a = s₀.mem.perm a ∧ s.mem.vmMeta a = s₀.mem.vmMeta a)
    (hby : ∀ a, ¬ (MainFrame p a ∨ DrvScratch p a) → s.mem.read8 a = s₀.mem.read8 a)
    (hos : ∃ t, s.os = { s₀.os with trace := t }) (htp : s.tpidrEl0 = s₀.tpidrEl0) :
    DrvMem H E env p s := by
  obtain ⟨t, ht⟩ := hos
  have h1 := drvMem_of_frame (s := { s with os := s₀.os }) hH hE hd hst hsp hpv hby rfl htp
  have h2 := drvMem_os hH hE h1 t
  have e : ({ { s with os := s₀.os } with os := { ({ s with os := s₀.os } : State).os with trace := t } } : State) = s := by
    rw [← ht]
  rw [e] at h2
  exact h2

theorem mem_ctxs {x : SlotPub} (hx : some x ∈ p.slots) : x ∈ p.ctxs := by
  unfold DrvArgs.ctxs
  exact List.mem_filterMap.2 ⟨some x, hx, rfl⟩

/-- The interpreter's view of the slots survives a frame outside `main`'s frame and the scratch
stack. -/
theorem drvRep_frame {prog : Program} (hH : HeapOk_v2 prog H) (hC : CtxOk prog H E C) {s₀ s : State}
    (hd : DrvMem H E env p s₀)
    (hpv : ∀ a, s.mem.perm a = s₀.mem.perm a ∧ s.mem.vmMeta a = s₀.mem.vmMeta a)
    (hby : ∀ a, ¬ (MainFrame p a ∨ DrvScratch p a) → s.mem.read8 a = s₀.mem.read8 a)
    {st : St} (h : DrvRep C env p s₀ st) : DrvRep C env p s st := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, fun x hx => ?_⟩
  have hr := h3 x hx
  obtain ⟨x1, x2⟩ := x
  cases x1 with
  | none => cases x2 <;> simpa [SlotRep] using hr
  | some y =>
    cases x2 with
    | none => simp [SlotRep] at hr
    | some c =>
      obtain ⟨hc, r2, r3, r4⟩ := hr
      refine ⟨hC.frame env y.q c s₀ s hc fun a ha => ⟨(hpv a).1, (hpv a).2, hby a ?_⟩, r2, r3, r4⟩
      have hy : y ∈ p.ctxs := mem_ctxs (List.of_mem_zip hx).1
      obtain ⟨-, -, dH, -, dB, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreg, -⟩ := hd
      obtain ⟨hL, -⟩ := dB.2.2.2.2.1 y hy
      have hlive := (hH.live env p.L p.R p.b p.n p.t s₀ dH).2 _ hL
      intro hm
      apply ((hlive.2 a ?_).2.1) (hreg a hm).1
      obtain ⟨hq, a1, a2⟩ := ha
      have hb := hlive.1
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
      rw [he] at hb ⊢
      constructor <;> omega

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

/-- `cmp wn, #imm`. -/
theorem exec_cmp32 (s : State) (n : BitVec 5) (imm : BitVec 12) (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W32 .SUBS .xzr (.gpr n) imm false) s
      = { s with pstate := (AddWithCarry32 ((s.regs.read n).setWidth 32) (~~~(imm.setWidth 32)) true).2, pc := s.pc + 4#64 } := by
  simp [execInstPure, execAddSubImm, evalAddSub, CpuState.readReg, CpuState.readReg32,
    CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC,
    CpuState.setPState, hn]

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

/-- An `ApiArgs` with the given secrets (the leaf calls read only `sec`). -/
def leafArgs (S : Secrets) (lo : BitVec 64) : ApiArgs :=
  { sec := S, L := [], R := 0, b := 0, n := 0, t := 0, O := [], Q := [], q := 0#64, ae := .chacha,
    tagLen := 0, zeroed := false, key := (0#64, 0), nonce := (0#64, 0), ad := (0#64, 0),
    inp := (0#64, 0), out := (0#64, 0), tag := (0#64, 0), extra := (0#64, 0), cell := 0#64,
    cell2 := 0#64, iov := [], adv := [], iovAt := 0#64, advAt := 0#64, k1 := 0, k2 := 0,
    ok := false, idx := 0, stackLo := lo }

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

theorem exec_cbnz32 (s : State) (off : BitVec 64) (d : BitVec 5) :
    execInstPure (.cbz .W32 true (.gpr d) off) s
      = { s with pc := if (s.readReg .W32 (.gpr d) == 0#64) = true then s.pc + 4#64 else s.pc + off } := by
  show (if _ then s.setPC (s.pc + off) else s.advancePC) = _
  by_cases hz : (s.readReg .W32 (.gpr d) == 0#64) = true
  · simp only [hz, if_true, Bool.not_true, Bool.false_eq_true, if_false]; rfl
  · simp only [hz, if_false, Bool.false_eq_true, Bool.not_false, if_true]; rfl

theorem w32_zero (s : State) (d : BitVec 5) (v : BitVec 64) (hv : s.regs.read d = v) (hd : (d == 31#5) = false) :
    (s.readReg .W32 (.gpr d) == 0#64) = (v.setWidth 32 == 0#32) := by
  simp only [CpuState.readReg, CpuState.readReg32, CpuState.readReg64, hd, Bool.false_eq_true,
    if_false, hv]
  by_cases h : v.setWidth 32 = 0#32
  · rw [show BitVec.truncate 32 v = v.setWidth 32 from rfl, h]; rfl
  · have : BitVec.zeroExtend 64 (BitVec.truncate 32 v) ≠ 0#64 := by
      intro e; apply h
      apply BitVec.eq_of_toNat_eq
      have := congrArg BitVec.toNat e
      simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth] at this ⊢
      simp only [BitVec.toNat_ofNat] at this ⊢
      have : v.toNat % 2 ^ 32 < 2 ^ 64 := by omega
      omega
    rw [beq_eq_false_iff_ne.2 this, beq_eq_false_iff_ne.2 h]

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

theorem exec_ret' (s : State) (tgt : BitVec 64) (h : s.regs.read 30#5 = tgt) :
    execInstPure (.ret (.gpr 30#5)) s = { s with pc := tgt } := by
  show s.setPC (s.readReg64 (.gpr 30#5)) = _
  rw [show s.readReg64 (.gpr 30#5) = s.regs.read 30#5 from rfl, h]; rfl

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

theorem b_cc : ∀ c : BitVec 8,
    ConditionHolds .CC (flagsWI .SUBS (subwI (zb8 c) 0x30#12) 0xa#12) = decide (isDig c) :=
  byte_all (by decide +kernel)

theorem b_and : ∀ c : BitVec 8, isDig c →
    andwI (zb8 c) 0x0000000f0000000f#64 = BitVec.ofNat 64 (c.toNat - 48) :=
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

/-- `Y`'s registers outside `S` are `X`'s. -/
def Agree (S : List (BitVec 5)) (X Y : Bool → State) : Prop :=
  ∀ b (j : BitVec 5), j ∉ S → (Y b).regs.read j = (X b).regs.read j

theorem agree_refl (S : List (BitVec 5)) (X : Bool → State) : Agree S X X := fun _ _ _ => rfl

theorem agree_trans {S : List (BitVec 5)} {X Y Z : Bool → State} (h1 : Agree S X Y)
    (h2 : Agree S Y Z) : Agree S X Z := fun b j hj => (h2 b j hj).trans (h1 b j hj)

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

/-- A load, the same address and value in both runs, under `CallInv`. -/
theorem cldr {p : DrvArgs} {s₀ T : Bool → State} {R : BitVec 64 → Prop}
    (htl : TokLike St) (o : Nat) (w : Width) (sz : MemWidth) (d : BitVec 5) (addr : AddrMode)
    (ea v : BitVec 64) (hdec : decode (word o) = some (.ldr w sz false (.gpr d) addr))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hd : (d == 31#5) = false) (hd18 : d.toNat ≤ 18)
    (hnl : BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue)
    (hinv : CallInv p s₀ T R) (hpc : ∀ b, (T b).pc = BitVec.ofNat 64 (0x1001000 + o))
    (hal : ∀ b, checkAddrSPAligned (T b) addr = true)
    (hea : ∀ b, evalAddrMode (T b) addr = (ea, none))
    (hr : ∀ b, (T b).mem.canRead ea sz.bytes = true)
    (hv : ∀ b, ldVal w ((T b).mem.readSized sz false ea) = v)
    (h : CallInv p s₀ (fun b => { T b with regs := (T b).regs.write d v, pc := BitVec.ofNat 64 (0x1001000 + (o + 4)) }) R →
      TReach k St (fun b => { T b with regs := (T b).regs.write d v, pc := BitVec.ofNat 64 (0x1001000 + (o + 4)) }) Q) :
    TReach k St T Q := by
  refine tstepLdr _ o w sz d addr ea (fun _ => v) hdec rfl ho h4 hd hinv.good hpc
    (fun b => not_stop htl (hinv.good b).2.1 (by rw [hpc b]; exact hnl.1) (by rw [hpc b]; exact hnl.2))
    hal hea hr hv ?_
  have e : BitVec.ofNat 64 (0x1001000 + o) + 4#64 = BitVec.ofNat 64 (0x1001000 + (o + 4)) := pc_add4 _ o rfl
  rw [e]
  refine h (callInv_regs hinv _ _ (fun i hi => ?_))
  have h1 : i ≠ d := fun e => hi (e ▸ hd18)
  simp only [rd_write, h1, if_false]
  exact hinv.low.1 i (by simpa [drvSec] using hi)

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

/-- A one-byte store to the scratch stack keeps `CallInv` (values may differ in the two runs). -/
theorem st_callInv_store8 {p : DrvArgs} {s₀ S : Bool → State} {R : BitVec 64 → Prop}
    (hinv : CallInv p s₀ S R) (ea pc' : BitVec 64) (v : Bool → BitVec 8)
    (hw : ∀ b, IsRw (S b).mem ea) (hR : R ea) (hscr : DrvScratch p ea) (hni : ¬ InImage ea) :
    CallInv p s₀ (fun b => { S b with mem := (S b).mem.write8 ea (v b), pc := pc' }) R := by
  have hpv := fun b => Q796.write8_pv (m := (S b).mem) (v b) (hw b)
  have img : ∀ x, InImage x → x ≠ ea := fun x hx e => hni (e ▸ hx)
  obtain ⟨g, il, sp, en, fr, pv, os, tp, low⟩ := hinv
  refine ⟨fun b => ⟨?_, (g b).2.1, (g b).2.2⟩, fun b => ?_, sp, fun b => ?_, fun b x hx => ?_,
    fun b x => ?_, os, tp, ?_⟩
  · exact code_write8 (v b) (g b).1 (hw b)
  · obtain ⟨h1, h2⟩ := il b
    refine ⟨fun r hr hf i hi => ?_, fun i hi => ?_⟩
    · obtain ⟨a1, a2, a3⟩ := h1 r hr hf i hi
      have hne : r.start + BitVec.ofNat 64 i ≠ ea := fun e => by
        have hrw := (hw b).1
        rw [← e, a1] at hrw
        have hp : r.perm = Perm.rw := Option.some.inj hrw
        rw [hp] at hf
        revert hf; decide
      refine ⟨(hpv b _).1.trans a1, ?_, ?_⟩
      · rw [metaReadable_of_pv (hpv b _).1 (hpv b _).2]; exact a2
      · rw [read8_write8, if_neg hne]; exact a3
    · obtain ⟨a1, a2, a3⟩ := h2 i hi
      have hin : InImage (gotAddr + BitVec.ofNat 64 i) := by
        unfold InImage InRange gotAddr
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        simp only [gotLen] at hi
        omega
      refine ⟨(hpv b _).1.trans a1, ?_, ?_⟩
      · rw [metaReadable_of_pv (hpv b _).1 (hpv b _).2]; exact a2
      · rw [read8_write8, if_neg (img _ hin)]; exact a3
  · obtain ⟨e1, e2, e3⟩ := en b
    refine ⟨e1, fun a ha => isRw_of_pv (hpv b a).1 (hpv b a).2 (e2 a ha), fun a ha => ?_⟩
    have hin : InImage a := by
      simp only [InVmlock, InRange, vmlockAddr, InImage, BitVec.toNat_ofNat] at ha ⊢
      omega
    rw [read8_write8, if_neg (img _ hin)]; exact e3 a ha
  · have hne : x ≠ ea := fun e => hx (Or.inr (e ▸ hR))
    obtain ⟨f1, f2, f3⟩ := fr b x hx
    exact ⟨(hpv b x).1.trans f1, (hpv b x).2.trans f2,
      (by rw [read8_write8, if_neg hne]; exact f3)⟩
  · exact ⟨(hpv b x).1.trans (pv b x).1, (hpv b x).2.trans (pv b x).2⟩
  · obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, _, l10, l11, l12, l13, l14, l15⟩ := low
    refine ⟨l1, l2, l3, l4, fun a => by rw [(hpv false a).1, (hpv true a).1]; exact l5 a,
      fun a => by rw [(hpv false a).2, (hpv true a).2]; exact l6 a,
      fun a ha => ?_, l8, rfl, l10, l11, l12, l13, l14, l15⟩
    have hne : a ≠ ea := fun e => ha (Or.inr (e ▸ hscr))
    simp only
    rw [read8_write8, if_neg hne, read8_write8, if_neg hne]
    exact l7 a ha

theorem st_wInv_store8 {p : DrvArgs} {s₀ Y : Bool → State} {R : BitVec 64 → Prop}
    (h : WInv p s₀ R Y) (ea : BitVec 64) (v : Bool → BitVec 8) (pcf : Bool → BitVec 64)
    (hw : ∀ b, IsRw (Y b).mem ea) (hR : R ea) (hscr : DrvScratch p ea) (hni : ¬ InImage ea) :
    WInv p s₀ R (fun b => { Y b with mem := (Y b).mem.write8 ea (v b), pc := pcf b }) :=
  st_callInv_store8 h ea 0#64 v hw hR hscr hni

/-- An 8-byte read at offset `o ≥ 0xd` of the frame misses a byte store at offset `0xc`. -/
theorem st_r64w8 (m : Memory) (q : BitVec 64) (o : Nat) (v : BitVec 8) (h1 : 0xd ≤ o) (h2 : o ≤ 0x28) :
    (m.write8 (q + BitVec.ofNat 64 0xc) v).read64 (q + BitVec.ofNat 64 o) = m.read64 (q + BitVec.ofNat 64 o) :=
  read64_congr (P := fun y => y ≠ q + BitVec.ofNat 64 0xc) (fun y hy => by rw [read8_write8, if_neg hy]) _
    (fun i hi e => by
      have e' := congrArg BitVec.toNat e
      have := q.isLt
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e'
      omega)

theorem st_sub4 (x : BitVec 64) : x + 0x10#64 - (4#12).zeroExtend 64 = x + 0xc#64 := by
  rw [show (4#12).zeroExtend 64 = (4#64 : BitVec 64) by decide]
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- `status`'s prologue, first half: `sub sp`, `stp x29, x30`, `add x29`, `cmp w0, #0`. -/
theorem st_h1 {p : DrvArgs} {s₀ Y : Bool → State} {R : BitVec 64 → Prop}
    (htl : TokLike St) (hW : WInv p s₀ R Y) (hRs : ∀ x, DrvScratch p x → R x)
    (hstk : ∀ b a, DrvScratch p a → IsRw (s₀ b).mem a ∧ ¬ InImage a)
    (hlo : p.stackLo.toNat + drvStackNeed ≤ p.sp.toNat) (hal : p.sp.toNat % 16 = 0)
    (hpc : ∀ b, (Y b).pc = 0x10036bc#64) (hsp : ∀ b, (Y b).sp = p.sp)
    (h : ∀ T : Bool → State, WInv p s₀ R T → (∀ b, (T b).pc = 0x10036cc#64) →
      (∀ b, (T b).sp = p.sp - 0x30#64) →
      (∀ b, (T b).regs.read 29#5 = p.sp - 0x30#64 + 0x10#64) →
      (∀ b (i : BitVec 5), i ≠ 29#5 → (T b).regs.read i = (Y b).regs.read i) →
      (∀ b, (T b).mem.read64 (p.sp - 0x30#64 + 0x10#64) = (Y b).regs.read 29#5) →
      (∀ b, (T b).mem.read64 (p.sp - 0x30#64 + 0x10#64 + 8#64) = (Y b).regs.read 30#5) →
      (∀ b, (T b).os = (Y b).os) → (∀ b, (T b).dit = (Y b).dit) →
      TReach k St T Q) :
    TReach k St Y Q := by
  have pY : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (Y false).regs.read i = (Y true).regs.read i :=
    fun i hi => wInv_low hW i (by omega)
  -- sub sp, sp, #0x30
  refine wstepA htl 0x26bc (.addSubImm .W64 .SUB .sp .sp 0x30#12 false)
    (fun b s => { s with sp := p.sp - 0x30#64, pc := 0x10036c0#64 })
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hW (fun b => by rw [hpc b] <;> rfl)
    (fun b => by
      rw [exec_subsp, hpc b, hsp b]
      simp only [show (0x30#12 : BitVec 12).setWidth 64 = 0x30#64 by rfl,
        show (0x10036bc#64 : BitVec 64) + 4#64 = 0x10036c0#64 by decide]) ?_
  have hW1 := wInv_set hW (fun b => (Y b).regs) (fun _ => p.sp - 0x30#64) (fun _ => 0x10036c0#64)
    (fun b => (Y b).pstate) pY
  -- stp x29, x30, [sp, #16]
  refine wstp htl 0x26c0 29#5 30#5 0x10 rfl (by decide) (by decide) (by decide) rfl rfl (by decide)
    hW1 hRs hstk hlo hal (fun _ => rfl) (fun _ => rfl) ?_
  intro hW2
  -- add x29, sp, #16
  refine wstepA htl 0x26c4 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0x10#12 false)
    (fun b s => { s with regs := s.regs.write 29#5 (p.sp - 0x30#64 + 0x10#64), pc := 0x10036c8#64 })
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hW2
    (fun _ => show BitVec.ofNat 64 (0x1001000 + 0x26c0) + 4#64 = BitVec.ofNat 64 (0x1001000 + 0x26c4) by decide)
    (fun b => by
      rw [exec_addspr _ _ _ rfl]
      simp only [show (0x10#12 : BitVec 12).setWidth 64 = 0x10#64 by rfl,
        show BitVec.ofNat 64 (0x1001000 + 0x26c0) + 4#64 + 4#64 = 0x10036c8#64 by decide]) ?_
  let R1 : Bool → RegFile := fun b => (Y b).regs.write 29#5 (p.sp - 0x30#64 + 0x10#64)
  have p1 : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R1 false).read i = (R1 true).read i := fun i hi => by
    simp only [R1, rd_write]; split
    · rfl
    · exact pY i hi
  have hW3 := wInv_set hW2 R1 (fun _ => p.sp - 0x30#64) (fun _ => 0x10036c8#64) (fun b => (Y b).pstate) p1
  -- cmp w0, #0
  refine wstepA htl 0x26c8 (.addSubImm .W32 .SUBS .xzr (.gpr 0#5) 0#12 false)
    (fun b s => { s with pstate := flagsWI .SUBS ((Y b).regs.read 0#5) 0#12, pc := 0x10036cc#64 })
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hW3 (fun _ => rfl)
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl]
      have : ((Y b).regs.write 29#5 (p.sp - 0x30#64 + 0x10#64)).read 0#5 = (Y b).regs.read 0#5 := by
        simp [rd_write]
      simp only [this]
      rfl) ?_
  have hW4 := wInv_set hW3 R1 (fun _ => p.sp - 0x30#64) (fun _ => 0x10036cc#64)
    (fun b => flagsWI .SUBS ((Y b).regs.read 0#5) 0#12) p1
  have e18 : p.sp - 0x30#64 + 0x10#64 + 8#64 = p.sp - 0x30#64 + BitVec.ofNat 64 (0x10 + 8) := by
    rw [BitVec.add_assoc]; rfl
  refine h _ hW4 (fun _ => rfl) (fun _ => rfl) (fun b => ?_) (fun b i n29 => ?_)
    (fun b => ?_) (fun b => ?_) (fun _ => rfl) (fun _ => rfl)
  · show (R1 b).read 29#5 = _; simp [R1, rd_write]
  · show (R1 b).read i = _; simp only [R1, rd_write, n29, if_false]
  · show (((Y b).mem.write64 (p.sp - 0x30#64 + BitVec.ofNat 64 0x10) ((Y b).regs.read 29#5)).write64
      (p.sp - 0x30#64 + BitVec.ofNat 64 (0x10 + 8)) ((Y b).regs.read 30#5)).read64 (p.sp - 0x30#64 + 0x10#64) = _
    rw [read64_write64_apart _ _ _ _ (apart_q _ _ _ (by decide) (by decide) (by decide))]
    exact read64_write64_same _ _ _
  · show (((Y b).mem.write64 (p.sp - 0x30#64 + BitVec.ofNat 64 0x10) ((Y b).regs.read 29#5)).write64
      (p.sp - 0x30#64 + BitVec.ofNat 64 (0x10 + 8)) ((Y b).regs.read 30#5)).read64 (p.sp - 0x30#64 + 0x10#64 + 8#64) = _
    rw [e18]
    exact read64_write64_same _ _ _

/-- `status`'s prologue, second half: `stp x20, x19`, `sub x19`, `cset w8`, `mov w20`, `sturb w8`. -/
theorem st_h2 {p : DrvArgs} {s₀ Y : Bool → State} {R : BitVec 64 → Prop}
    (htl : TokLike St) (hW : WInv p s₀ R Y) (hRs : ∀ x, DrvScratch p x → R x)
    (hstk : ∀ b a, DrvScratch p a → IsRw (s₀ b).mem a ∧ ¬ InImage a)
    (hlo : p.stackLo.toNat + drvStackNeed ≤ p.sp.toNat) (hal : p.sp.toNat % 16 = 0)
    (hpc : ∀ b, (Y b).pc = 0x10036cc#64) (hsp : ∀ b, (Y b).sp = p.sp - 0x30#64)
    (hx29 : ∀ b, (Y b).regs.read 29#5 = p.sp - 0x30#64 + 0x10#64)
    (h : ∀ T : Bool → State, WInv p s₀ R T → (∀ b, (T b).pc = 0x10036e0#64) →
      (∀ b, (T b).sp = p.sp - 0x30#64) →
      (∀ b, (T b).regs.read 19#5 = p.sp - 0x30#64 + 0xc#64) → (∀ b, (T b).regs.read 20#5 = 1#64) →
      (∀ b (i : BitVec 5), i ≠ 8#5 → i ≠ 19#5 → i ≠ 20#5 → (T b).regs.read i = (Y b).regs.read i) →
      (∀ b, (T b).mem.read64 (p.sp - 0x30#64 + 0x10#64) = (Y b).mem.read64 (p.sp - 0x30#64 + 0x10#64)) →
      (∀ b, (T b).mem.read64 (p.sp - 0x30#64 + 0x10#64 + 8#64) =
        (Y b).mem.read64 (p.sp - 0x30#64 + 0x10#64 + 8#64)) →
      (∀ b, (T b).mem.read64 (p.sp - 0x30#64 + 0x20#64) = (Y b).regs.read 20#5) →
      (∀ b, (T b).mem.read64 (p.sp - 0x30#64 + 0x20#64 + 8#64) = (Y b).regs.read 19#5) →
      (∀ b, (T b).os = (Y b).os) → (∀ b, (T b).dit = (Y b).dit) →
      TReach k St T Q) :
    TReach k St Y Q := by
  have pY : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (Y false).regs.read i = (Y true).regs.read i :=
    fun i hi => wInv_low hW i (by omega)
  -- stp x20, x19, [sp, #32]
  refine wstp htl 0x26cc 20#5 19#5 0x20 rfl (by decide) (by decide) (by decide) rfl rfl (by decide)
    hW hRs hstk hlo hal (fun b => by rw [hpc b] <;> rfl) hsp ?_
  intro hW1
  -- sub x19, x29, #4
  refine wstepA htl 0x26d0 (.addSubImm .W64 .SUB (.gpr 19#5) (.gpr 29#5) 4#12 false)
    (fun b s => { s with regs := s.regs.write 19#5 (p.sp - 0x30#64 + 0xc#64), pc := 0x10036d4#64 })
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hW1
    (fun _ => show BitVec.ofNat 64 (0x1001000 + 0x26cc) + 4#64 = BitVec.ofNat 64 (0x1001000 + 0x26d0) by decide)
    (fun b => by
      rw [exec_subi96 _ _ _ _ rfl rfl]
      simp only [hx29 b, st_sub4,
        show BitVec.ofNat 64 (0x1001000 + 0x26cc) + 4#64 + 4#64 = 0x10036d4#64 by decide]) ?_
  let R1 : Bool → RegFile := fun b => (Y b).regs.write 19#5 (p.sp - 0x30#64 + 0xc#64)
  have p1 : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R1 false).read i = (R1 true).read i := fun i hi => by
    simp only [R1, rd_write]; split
    · rfl
    · exact pY i hi
  have hW2 := wInv_set hW1 R1 (fun b => (Y b).sp) (fun _ => 0x10036d4#64) (fun b => (Y b).pstate) p1
  -- cset w8, ne
  let cs : Bool → BitVec 64 := fun b => if (Y b).pstate.z = true then 0#64 else 1#64
  refine wstepA htl 0x26d4 (.condSelect .W32 .CSINC (.gpr 8#5) .xzr .xzr .EQ)
    (fun b s => { s with regs := s.regs.write 8#5 (cs b), pc := 0x10036d8#64 })
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hW2 (fun _ => rfl)
    (fun b => by
      simp only [cs]
      cases hz : (Y b).pstate.z <;>
      simp [execInstPure, execCondSelect, ConditionHolds, CpuState.readReg, CpuState.readReg32,
        CpuState.readReg64, CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hz]) ?_
  let R2 : Bool → RegFile := fun b => (R1 b).write 8#5 (cs b)
  have p2 : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R2 false).read i = (R2 true).read i := fun i hi => by
    simp only [R2, rd_write]; split
    · next e => subst e; simp at hi
    · exact p1 i hi
  have hW3 := wInv_set hW2 R2 (fun b => (Y b).sp) (fun _ => 0x10036d8#64) (fun b => (Y b).pstate) p2
  -- mov w20, #1
  refine wstepA htl 0x26d8 (.moveWide .W32 .MOVZ (.gpr 20#5) 1#16 0)
    (fun b s => { s with regs := s.regs.write 20#5 1#64, pc := 0x10036dc#64 })
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hW3 (fun _ => rfl)
    (fun b => by rw [exec_movz32 _ _ _ rfl]; rfl) ?_
  let R3 : Bool → RegFile := fun b => (R2 b).write 20#5 1#64
  have p3 : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R3 false).read i = (R3 true).read i := fun i hi => by
    simp only [R3, rd_write]; split
    · rfl
    · exact p2 i hi
  have hW4 := wInv_set hW3 R3 (fun b => (Y b).sp) (fun _ => 0x10036dc#64) (fun b => (Y b).pstate) p3
  -- sturb w8, [x29, #-4]
  refine tstepStr (BitVec.ofNat 64 (0x1001000 + 0x26dc)) 0x26dc .B8 (.gpr 8#5)
    (.UnscaledOffset (.gpr 29#5) 0xfffffffffffffffc#64) (p.sp - 0x30#64 + 0xc#64) cs rfl rfl
    (by decide) (by decide) (wInv_good hW4) (fun _ => rfl)
    (fun b => not_stop htl (wInv_good hW4 b).2.1 (by show (0x10036dc#64 : BitVec 64) ≠ loopHead; decide)
      (by show (0x10036dc#64 : BitVec 64) ≠ mainEpilogue; decide))
    (fun b => by simp [checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned])
    (fun b => by
      have e : p.sp - 0x30#64 + 0x10#64 + 0xfffffffffffffffc#64 = p.sp - 0x30#64 + 0xc#64 := by
        rw [BitVec.add_assoc]; rfl
      simp only [evalAddrMode, CpuState.readReg64]
      simp [rd_write, hx29 b, e])
    (fun b i hi => by
      have hi' : i = 0 := by simp [MemWidth.bytes] at hi; omega
      subst hi'
      simpa using rwN_q hW4 hstk hlo b 0xc (by decide) 0 (by decide))
    (fun b => by simp [CpuState.readReg64, rd_write]) ?_
  have hscr : DrvScratch p (p.sp - 0x30#64 + 0xc#64) := by simpa using scr_q hlo 0xc 0 (by decide)
  have hW5 := st_wInv_store8 hW4 (p.sp - 0x30#64 + 0xc#64) (fun b => (cs b).truncate 8)
    (fun _ => BitVec.ofNat 64 (0x1001000 + 0x26dc) + 4#64)
    (fun b => by simpa using rwN_q hW4 hstk hlo b 0xc (by decide) 0 (by decide))
    (hRs _ hscr) hscr (hstk false _ hscr).2
  let M1 : Bool → Memory := fun b => ((Y b).mem.write64 (p.sp - 0x30#64 + BitVec.ofNat 64 0x20)
    ((Y b).regs.read 20#5)).write64 (p.sp - 0x30#64 + BitVec.ofNat 64 (0x20 + 8)) ((Y b).regs.read 19#5)
  have e18 : p.sp - 0x30#64 + 0x10#64 + 8#64 = p.sp - 0x30#64 + BitVec.ofNat 64 0x18 := by
    rw [BitVec.add_assoc]; rfl
  have e28 : p.sp - 0x30#64 + 0x20#64 + 8#64 = p.sp - 0x30#64 + BitVec.ofNat 64 (0x20 + 8) := by
    rw [BitVec.add_assoc]; rfl
  refine h _ hW5
    (fun _ => show BitVec.ofNat 64 (0x1001000 + 0x26dc) + 4#64 = 0x10036e0#64 by decide)
    (fun b => hsp b) (fun b => ?_) (fun b => ?_) (fun b i n8 n19 n20 => ?_) (fun b => ?_) (fun b => ?_)
    (fun b => ?_) (fun b => ?_) (fun _ => rfl) (fun _ => rfl)
  · show (R3 b).read 19#5 = _; simp [R3, R2, R1, rd_write]
  · show (R3 b).read 20#5 = _; simp [R3, rd_write]
  · show (R3 b).read i = _; simp only [R3, R2, R1, rd_write, n8, n19, n20, if_false]
  · show ((M1 b).write8 (p.sp - 0x30#64 + BitVec.ofNat 64 0xc) ((cs b).truncate 8)).read64
      (p.sp - 0x30#64 + BitVec.ofNat 64 0x10) = _
    rw [st_r64w8 _ _ _ _ (by decide) (by decide)]
    simp only [M1]
    rw [read64_write64_apart _ _ _ _ (apart_q _ _ _ (by decide) (by decide) (by decide)),
      read64_write64_apart _ _ _ _ (apart_q _ _ _ (by decide) (by decide) (by decide))]
  · rw [e18]
    show ((M1 b).write8 (p.sp - 0x30#64 + BitVec.ofNat 64 0xc) ((cs b).truncate 8)).read64
      (p.sp - 0x30#64 + BitVec.ofNat 64 0x18) = _
    rw [st_r64w8 _ _ _ _ (by decide) (by decide)]
    simp only [M1]
    rw [read64_write64_apart _ _ _ _ (apart_q _ _ _ (by decide) (by decide) (by decide)),
      read64_write64_apart _ _ _ _ (apart_q _ _ _ (by decide) (by decide) (by decide))]
  · show ((M1 b).write8 (p.sp - 0x30#64 + BitVec.ofNat 64 0xc) ((cs b).truncate 8)).read64
      (p.sp - 0x30#64 + BitVec.ofNat 64 0x20) = _
    rw [st_r64w8 _ _ _ _ (by decide) (by decide)]
    simp only [M1]
    rw [read64_write64_apart _ _ _ _ (apart_q _ _ _ (by decide) (by decide) (by decide))]
    exact read64_write64_same _ _ _
  · rw [e28]
    show ((M1 b).write8 (p.sp - 0x30#64 + BitVec.ofNat 64 0xc) ((cs b).truncate 8)).read64
      (p.sp - 0x30#64 + BitVec.ofNat 64 (0x20 + 8)) = _
    rw [st_r64w8 _ _ _ _ (by decide) (by decide)]
    exact read64_write64_same _ _ _

/-- From `0x10036e0` (first pass) to `write`'s entry. -/
theorem st_mid {p : DrvArgs} {s₀ Y : Bool → State} {R : BitVec 64 → Prop}
    (htl : TokLike St) (hW : WInv p s₀ R Y)
    (hpc : ∀ b, (Y b).pc = 0x10036e0#64)
    (hx19 : ∀ b, (Y b).regs.read 19#5 = p.sp - 0x30#64 + 0xc#64) (hx20 : ∀ b, (Y b).regs.read 20#5 = 1#64)
    (h : ∀ T : Bool → State, WInv p s₀ R T → (∀ b, (T b).pc = writeAddr) →
      (∀ b, (T b).regs.read 0#5 = 1#64) → (∀ b, (T b).regs.read 1#5 = p.sp - 0x30#64 + 0xc#64) →
      (∀ b, (T b).regs.read 2#5 = 1#64) → (∀ b, (T b).regs.read 30#5 = 0x10036f4#64) →
      (∀ b (i : BitVec 5), 3 ≤ i.toNat → i.toNat ≤ 29 → (T b).regs.read i = (Y b).regs.read i) →
      (∀ b, (T b).mem = (Y b).mem) → (∀ b, (T b).sp = (Y b).sp) → (∀ b, (T b).os = (Y b).os) →
      (∀ b, (T b).dit = (Y b).dit) →
      TReach k St T Q) :
    TReach k St Y Q := by
  have pY : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (Y false).regs.read i = (Y true).regs.read i :=
    fun i hi => wInv_low hW i (by omega)
  -- mov w0, #1
  refine wstepA htl 0x26e0 (.moveWide .W32 .MOVZ (.gpr 0#5) 1#16 0)
    (fun b s => { s with regs := s.regs.write 0#5 1#64, pc := 0x10036e4#64 })
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hW (fun b => by rw [hpc b] <;> rfl)
    (fun b => by rw [exec_movz32 _ _ _ rfl, hpc b]; rfl) ?_
  let R1 : Bool → RegFile := fun b => (Y b).regs.write 0#5 1#64
  have p1 : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R1 false).read i = (R1 true).read i := fun i hi => by
    simp only [R1, rd_write]; split
    · rfl
    · exact pY i hi
  have hW1 := wInv_set hW R1 (fun b => (Y b).sp) (fun _ => 0x10036e4#64) (fun b => (Y b).pstate) p1
  -- cbz x20 (not taken)
  refine wstepA htl 0x26e4 (.cbz .W64 false (.gpr 20#5) 0x24#64)
    (fun b s => { s with pc := 0x10036e8#64 })
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hW1 (fun _ => rfl)
    (fun b => by
      rw [exec_cbz64 _ _ _ rfl]
      have : ((Y b).regs.write 0#5 1#64).read 20#5 = 1#64 := by simp [rd_write, hx20 b]
      simp only [this, show (1#64 : BitVec 64) ≠ 0#64 by decide, if_false]
      rfl) ?_
  have hW2 := wInv_set hW1 R1 (fun b => (Y b).sp) (fun _ => 0x10036e8#64) (fun b => (Y b).pstate) p1
  -- mov x1, x19
  refine wstepA htl 0x26e8 (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 19#5) .LSL 0)
    (fun b s => { s with regs := s.regs.write 1#5 (p.sp - 0x30#64 + 0xc#64), pc := 0x10036ec#64 })
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hW2 (fun _ => rfl)
    (fun b => by
      rw [exec_movx _ _ _ rfl rfl]
      have : ((Y b).regs.write 0#5 1#64).read 19#5 = p.sp - 0x30#64 + 0xc#64 := by simp [rd_write, hx19 b]
      simp only [this]
      rfl) ?_
  let R2 : Bool → RegFile := fun b => (R1 b).write 1#5 (p.sp - 0x30#64 + 0xc#64)
  have p2 : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R2 false).read i = (R2 true).read i := fun i hi => by
    simp only [R2, rd_write]; split
    · rfl
    · exact p1 i hi
  have hW3 := wInv_set hW2 R2 (fun b => (Y b).sp) (fun _ => 0x10036ec#64) (fun b => (Y b).pstate) p2
  -- mov x2, x20
  refine wstepA htl 0x26ec (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 20#5) .LSL 0)
    (fun b s => { s with regs := s.regs.write 2#5 1#64, pc := 0x10036f0#64 })
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hW3 (fun _ => rfl)
    (fun b => by
      rw [exec_movx _ _ _ rfl rfl]
      have : (((Y b).regs.write 0#5 1#64).write 1#5 (p.sp - 0x30#64 + 0xc#64)).read 20#5 = 1#64 := by
        simp [rd_write, hx20 b]
      simp only [this]
      rfl) ?_
  let R3 : Bool → RegFile := fun b => (R2 b).write 2#5 1#64
  have p3 : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R3 false).read i = (R3 true).read i := fun i hi => by
    simp only [R3, rd_write]; split
    · rfl
    · exact p2 i hi
  have hW4 := wInv_set hW3 R3 (fun b => (Y b).sp) (fun _ => 0x10036f0#64) (fun b => (Y b).pstate) p3
  -- bl write
  refine wstepA htl 0x26f0 (.bl 0xb6cc#64)
    (fun b s => { s with regs := s.regs.write 30#5 0x10036f4#64, pc := writeAddr })
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hW4 (fun _ => rfl)
    (fun b => by
      rw [exec_bl]
      simp only [show (0x10036f0#64 : BitVec 64) + 4#64 = 0x10036f4#64 by decide,
        show (0x10036f0#64 : BitVec 64) + 0xb6cc#64 = writeAddr by decide]) ?_
  let R4 : Bool → RegFile := fun b => (R3 b).write 30#5 0x10036f4#64
  have p4 : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R4 false).read i = (R4 true).read i := fun i hi => by
    simp only [R4, rd_write]; split
    · rfl
    · exact p3 i hi
  have hW5 := wInv_set hW4 R4 (fun b => (Y b).sp) (fun _ => writeAddr) (fun b => (Y b).pstate) p4
  refine h _ hW5 (fun _ => rfl) (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_)
    (fun b i h1 h2 => ?_) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  · show (R4 b).read 0#5 = _; simp [R4, R3, R2, R1, rd_write]
  · show (R4 b).read 1#5 = _; simp [R4, R3, R2, rd_write]
  · show (R4 b).read 2#5 = _; simp [R4, R3, rd_write]
  · show (R4 b).read 30#5 = _; simp [R4, rd_write]
  · show (R4 b).read i = _
    have n0 : i ≠ 0#5 := fun e => by rw [e] at h1; simp at h1
    have n1 : i ≠ 1#5 := fun e => by rw [e] at h1; simp at h1
    have n2 : i ≠ 2#5 := fun e => by rw [e] at h1; simp at h1
    have n30 : i ≠ 30#5 := fun e => by rw [e] at h2; simp at h2
    simp only [R4, R3, R2, R1, rd_write, n0, n1, n2, n30, if_false]

/-- `status`'s epilogue from `0x1003708`. -/
theorem st_tail {p : DrvArgs} {s₀ Y : Bool → State} {R : BitVec 64 → Prop}
    (htl : TokLike St) (hW : WInv p s₀ R Y)
    (hstk : ∀ b a, DrvScratch p a → IsRw (s₀ b).mem a ∧ ¬ InImage a)
    (hlo : p.stackLo.toNat + drvStackNeed ≤ p.sp.toNat) (hal : p.sp.toNat % 16 = 0)
    (hpc : ∀ b, (Y b).pc = 0x1003708#64) (hsp : ∀ b, (Y b).sp = p.sp - 0x30#64)
    (hx0 : ∀ b, (Y b).regs.read 0#5 = 1#64)
    (sv20 sv19 sv29 : BitVec 64) (r : BitVec 64)
    (hm20 : ∀ b, (Y b).mem.read64 (p.sp - 0x30#64 + 0x20#64) = sv20)
    (hm19 : ∀ b, (Y b).mem.read64 (p.sp - 0x30#64 + 0x20#64 + 8#64) = sv19)
    (hm29 : ∀ b, (Y b).mem.read64 (p.sp - 0x30#64 + 0x10#64) = sv29)
    (hm30 : ∀ b, (Y b).mem.read64 (p.sp - 0x30#64 + 0x10#64 + 8#64) = r)
    (h : ∀ V : Bool → State, CallInv p s₀ V R → (∀ b, (V b).pc = r) →
      (∀ b, (V b).regs.read 20#5 = sv20) → (∀ b, (V b).regs.read 19#5 = sv19) →
      (∀ b, (V b).regs.read 29#5 = sv29) → (∀ b, (V b).regs.read 30#5 = r) →
      (∀ b (i : BitVec 5), 21 ≤ i.toNat → i.toNat ≤ 28 → (V b).regs.read i = (Y b).regs.read i) →
      (∀ b, (V b).regs.read 0#5 = 1#64) → (∀ b, (V b).os = (Y b).os) →
      TReach k St V Q) :
    TReach k St Y Q := by
  have hqal : (p.sp - 0x30#64).toNat % 16 = 0 := q_al hal (by simp only [drvStackNeed] at hlo; omega)
  have pY : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (Y false).regs.read i = (Y true).regs.read i :=
    fun i hi => wInv_low hW i (by omega)
  have hqa : ∀ b, (Y b).spAligned = true := fun b => by
    show (((Y b).sp &&& 0b1111#64) == 0#64) = true
    rw [hsp b]; exact spAligned_of hqal
  have e28 : p.sp - 0x30#64 + 0x20#64 + 8#64 = p.sp - 0x30#64 + BitVec.ofNat 64 0x28 := by
    rw [BitVec.add_assoc]; rfl
  have e18 : p.sp - 0x30#64 + 0x10#64 + 8#64 = p.sp - 0x30#64 + BitVec.ofNat 64 0x18 := by
    rw [BitVec.add_assoc]; rfl
  -- ldp x20, x19, [sp, #32]
  refine tstepLdp (BitVec.ofNat 64 (0x1001000 + 0x2708)) 0x2708 20#5 19#5 (.Offset .sp 0x20#64)
    (p.sp - 0x30#64 + 0x20#64) (fun _ => sv20) (fun _ => sv19) rfl rfl (by decide) (by decide) rfl rfl
    (wInv_good hW) (fun b => by rw [hpc b] <;> rfl)
    (fun b => not_stop htl (wInv_good hW b).2.1 (by rw [hpc b] <;> decide) (by rw [hpc b] <;> decide))
    (fun b => hqa b) (fun b => by simp [evalAddrMode, CpuState.readReg64, hsp b])
    (fun b => rwN_q hW hstk hlo b 0x20 (by decide))
    (fun b => by rw [e28]; exact rwN_q hW hstk hlo b 0x28 (by decide))
    (fun b => hm20 b) (fun b => hm19 b) ?_
  let RG7 : Bool → RegFile := fun b => (((Y b).regs).write 20#5 sv20).write 19#5 sv19
  have pRG7 : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (RG7 false).read i = (RG7 true).read i := fun i hi => by
    simp only [RG7, rd_write]; split
    · rfl
    split
    · rfl
    · exact pY i hi
  have hW7 := wInv_set hW RG7 (fun b => (Y b).sp) (fun _ => 0x100370c#64) (fun b => (Y b).pstate) pRG7
  -- ldp x29, x30, [sp, #16]
  refine tstepLdp (BitVec.ofNat 64 (0x1001000 + 0x270c)) 0x270c 29#5 30#5 (.Offset .sp 0x10#64)
    (p.sp - 0x30#64 + 0x10#64) (fun _ => sv29) (fun _ => r) rfl rfl (by decide) (by decide) rfl rfl
    (wInv_good hW7) (fun _ => rfl)
    (fun b => not_stop htl (wInv_good hW7 b).2.1 (by show (0x100370c#64 : BitVec 64) ≠ loopHead; decide)
      (by show (0x100370c#64 : BitVec 64) ≠ mainEpilogue; decide))
    (fun b => hqa b) (fun b => by simp [evalAddrMode, CpuState.readReg64, hsp b, ldpS])
    (fun b => rwN_q hW hstk hlo b 0x10 (by decide))
    (fun b => by rw [e18]; exact rwN_q hW hstk hlo b 0x18 (by decide))
    (fun b => hm29 b) (fun b => hm30 b) ?_
  let RG8 : Bool → RegFile := fun b => ((RG7 b).write 29#5 sv29).write 30#5 r
  have pRG8 : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (RG8 false).read i = (RG8 true).read i := fun i hi => by
    simp only [RG8, rd_write]; split
    · rfl
    split
    · rfl
    · exact pRG7 i hi
  have hW8 := wInv_set hW7 RG8 (fun b => (Y b).sp) (fun _ => 0x1003710#64) (fun b => (Y b).pstate) pRG8
  -- add sp, sp, #0x30
  refine wstepA htl 0x2710 (.addSubImm .W64 .ADD .sp .sp 0x30#12 false)
    (fun b s => { s with sp := p.sp, pc := 0x1003714#64 })
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hW8 (fun _ => rfl)
    (fun b => by
      rw [exec_addsp]
      simp only [ldpS]
      rw [hsp b, show (0x30#12 : BitVec 12).setWidth 64 = 0x30#64 by rfl, BitVec.sub_add_cancel]
      rfl) ?_
  have hW9 := wInv_set hW8 RG8 (fun _ => p.sp) (fun _ => 0x1003714#64) (fun b => (Y b).pstate) pRG8
  -- ret
  refine wstepA htl 0x2714 (.ret (.gpr 30#5)) (fun b s => { s with pc := r })
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hW9 (fun _ => rfl)
    (fun b => by
      rw [exec_ret]
      simp [ldpS, rd_write]) ?_
  have hW10 := wInv_set hW9 RG8 (fun _ => p.sp) (fun _ => r) (fun b => (Y b).pstate) pRG8
  have hV := callInv_of_wInv hW10 r
  refine h _ hV (fun _ => rfl) (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_)
    (fun b i h1 h2 => ?_) (fun b => ?_) (fun b => rfl)
  · show (RG8 b).read 20#5 = sv20; simp [RG8, RG7, rd_write]
  · show (RG8 b).read 19#5 = sv19; simp [RG8, RG7, rd_write]
  · show (RG8 b).read 29#5 = sv29; simp [RG8, rd_write]
  · show (RG8 b).read 30#5 = r; simp [RG8, rd_write]
  · show (RG8 b).read i = _
    have n19 : i ≠ 19#5 := fun e => by rw [e] at h1; simp at h1
    have n20 : i ≠ 20#5 := fun e => by rw [e] at h1; simp at h1
    have n29 : i ≠ 29#5 := fun e => by rw [e] at h2; simp at h2
    have n30 : i ≠ 30#5 := fun e => by rw [e] at h2; simp at h2
    simp only [RG8, RG7, rd_write, n19, n20, n29, n30, if_false]
  · show (RG8 b).read 0#5 = 1#64; simp [RG8, RG7, rd_write, hx0 b]

/-- From `write`'s return (`0x10036f4`) to `status`'s return. -/
theorem st_after {p : DrvArgs} {s₀ U : Bool → State} {R : BitVec 64 → Prop}
    (htl : TokLike St) (hW : WInv p s₀ R U)
    (hstk : ∀ b a, DrvScratch p a → IsRw (s₀ b).mem a ∧ ¬ InImage a)
    (hlo : p.stackLo.toNat + drvStackNeed ≤ p.sp.toNat) (hal : p.sp.toNat % 16 = 0)
    (hpc : ∀ b, (U b).pc = 0x10036f4#64) (hsp : ∀ b, (U b).sp = p.sp - 0x30#64)
    (hx0 : ∀ b, (U b).regs.read 0#5 = 1#64) (hx20 : ∀ b, (U b).regs.read 20#5 = 1#64)
    (sv20 sv19 sv29 : BitVec 64) (r : BitVec 64)
    (hm20 : ∀ b, (U b).mem.read64 (p.sp - 0x30#64 + 0x20#64) = sv20)
    (hm19 : ∀ b, (U b).mem.read64 (p.sp - 0x30#64 + 0x20#64 + 8#64) = sv19)
    (hm29 : ∀ b, (U b).mem.read64 (p.sp - 0x30#64 + 0x10#64) = sv29)
    (hm30 : ∀ b, (U b).mem.read64 (p.sp - 0x30#64 + 0x10#64 + 8#64) = r)
    (h : ∀ V : Bool → State, CallInv p s₀ V R → (∀ b, (V b).pc = r) →
      (∀ b, (V b).regs.read 20#5 = sv20) → (∀ b, (V b).regs.read 19#5 = sv19) →
      (∀ b, (V b).regs.read 29#5 = sv29) → (∀ b, (V b).regs.read 30#5 = r) →
      (∀ b (i : BitVec 5), 21 ≤ i.toNat → i.toNat ≤ 28 → (V b).regs.read i = (U b).regs.read i) →
      (∀ b, (V b).regs.read 0#5 = 1#64) → (∀ b, (V b).os = (U b).os) →
      TReach k St V Q) :
    TReach k St U Q := by
  -- cmp x0, #0
  refine wstepA htl 0x26f4 (.addSubImm .W64 .SUBS .xzr (.gpr 0#5) 0#12 false) (fun _ s => { s with pstate := cmp64 1#64 0#64, pc := 0x10036f8#64 })
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hW hpc
    (fun b => by rw [exec_cmpi0 _ _ rfl, hx0 b, hpc b]; rfl) ?_
  have hW1 := wInv_set hW (fun b => (U b).regs) (fun b => (U b).sp) (fun _ => 0x10036f8#64)
    (fun _ => cmp64 1#64 0#64) (fun i hi => wInv_low hW i (by omega))
  -- add x19, x19, x0
  refine wstepA htl 0x26f8 (.addSubShift .W64 .ADD (.gpr 19#5) (.gpr 19#5) (.gpr 0#5) .LSL 0) (fun b s => { s with regs := s.regs.write 19#5 (s.regs.read 19#5 + 1#64), pc := 0x10036fc#64 })
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hW1 (fun _ => rfl)
    (fun b => by rw [exec_addr _ _ _ _ rfl rfl rfl]; simp only [hx0 b]; rfl) ?_
  have hW2 := wInv_set hW1 (fun b => (U b).regs.write 19#5 ((U b).regs.read 19#5 + 1#64))
    (fun b => (U b).sp) (fun _ => 0x10036fc#64) (fun _ => cmp64 1#64 0#64) (fun i hi => by
      simp only [rd_write]; split
      · rw [wInv_low hW 19#5 (by decide)]
      · exact wInv_low hW i (by omega))
  -- sub x20, x20, x0
  refine wstepA htl 0x26fc (.addSubShift .W64 .SUB (.gpr 20#5) (.gpr 20#5) (.gpr 0#5) .LSL 0) (fun b s => { s with regs := s.regs.write 20#5 0#64, pc := 0x1003700#64 })
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hW2 (fun _ => rfl)
    (fun b => by
      rw [exec_subr _ _ _ _ rfl rfl rfl]
      simp only [rd_write, show (20#5 : BitVec 5) ≠ 19#5 by decide, show (0#5 : BitVec 5) ≠ 19#5 by decide,
        if_false, hx0 b, hx20 b]
      rfl) ?_
  have hW3 := wInv_set hW2 (fun b => ((U b).regs.write 19#5 ((U b).regs.read 19#5 + 1#64)).write 20#5 0#64)
    (fun b => (U b).sp) (fun _ => 0x1003700#64) (fun _ => cmp64 1#64 0#64) (fun i hi => by
      simp only [rd_write]; split
      · rfl
      split
      · rw [wInv_low hW 19#5 (by decide)]
      · exact wInv_low hW i (by omega))
  -- b.gt 0x10036e0
  refine wstepA htl 0x2700 (.bCond .GT 0xffffffffffffffe0#64) (fun b s => { s with pc := 0x10036e0#64 })
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hW3 (fun _ => rfl)
    (fun b => by
      rw [exec_bcond]
      simp only [show ConditionHolds .GT (cmp64 1#64 0#64) = true by decide, if_true,
        show (0x1003700#64 : BitVec 64) + 0xffffffffffffffe0#64 = 0x10036e0#64 by decide]) ?_
  let RG : Bool → RegFile := fun b =>
    ((U b).regs.write 19#5 ((U b).regs.read 19#5 + 1#64)).write 20#5 0#64
  have pRG : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (RG false).read i = (RG true).read i := fun i hi => by
    simp only [RG, rd_write]; split
    · rfl
    split
    · rw [wInv_low hW 19#5 (by decide)]
    · exact wInv_low hW i (by omega)
  have hW4 := wInv_set hW3 RG (fun b => (U b).sp) (fun _ => 0x10036e0#64) (fun _ => cmp64 1#64 0#64) pRG
  -- mov w0, #1
  refine wstepA htl 0x26e0 (.moveWide .W32 .MOVZ (.gpr 0#5) 1#16 0)
    (fun b s => { s with regs := s.regs.write 0#5 1#64, pc := 0x10036e4#64 })
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hW4 (fun _ => rfl)
    (fun b => by rw [exec_movz32 _ _ _ rfl]; rfl) ?_
  let RG5 : Bool → RegFile := fun b => (RG b).write 0#5 1#64
  have pRG5 : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (RG5 false).read i = (RG5 true).read i := fun i hi => by
    simp only [RG5, rd_write]; split
    · rfl
    · exact pRG i hi
  have hW5 := wInv_set hW4 RG5 (fun b => (U b).sp) (fun _ => 0x10036e4#64) (fun _ => cmp64 1#64 0#64) pRG5
  -- cbz x20, 0x1003708
  refine wstepA htl 0x26e4 (.cbz .W64 false (.gpr 20#5) 0x24#64)
    (fun b s => { s with pc := 0x1003708#64 })
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hW5 (fun _ => rfl)
    (fun b => by
      rw [exec_cbz64 _ _ _ rfl]
      have : (RG5 b).read 20#5 = 0#64 := by simp [RG5, RG, rd_write]
      simp only [this, if_true]
      rfl) ?_
  have hW6 := wInv_set hW5 RG5 (fun b => (U b).sp) (fun _ => 0x1003708#64) (fun _ => cmp64 1#64 0#64) pRG5
  refine st_tail htl hW6 hstk hlo hal (fun _ => rfl) (fun b => hsp b) (fun b => by simp [RG5, rd_write])
    sv20 sv19 sv29 r (fun b => hm20 b) (fun b => hm19 b) (fun b => hm29 b) (fun b => hm30 b) ?_
  intro V hV hpcV h20 h19 h29 h30 hcs h0 hos
  refine h V hV hpcV h20 h19 h29 h30 (fun b i h1 h2 => ?_) h0 hos
  rw [hcs b i h1 h2]
  have n19 : i ≠ 19#5 := fun e => by rw [e] at h1; simp at h1
  have n20 : i ≠ 20#5 := fun e => by rw [e] at h1; simp at h1
  have n0 : i ≠ 0#5 := fun e => by rw [e] at h1; simp at h1
  show (RG5 b).read i = _
  simp only [RG5, RG, rd_write, n0, n19, n20, if_false]

theorem st_q_toNat {p : DrvArgs} (hlo : 0x30 ≤ p.sp.toNat) (o : Nat) (ho : o ≤ 0x30) :
    (p.sp - 0x30#64 + BitVec.ofNat 64 o).toNat = p.sp.toNat - 0x30 + o := by
  have := p.sp.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The call `write(1, sp + 0xc, 1)` at `0x10036f0` (entry `writeAddr`). -/
theorem st_call {p : DrvArgs} {s₀ T : Bool → State} {R : BitVec 64 → Prop}
    (hio : IoOk (kernelProgram k)) (hst : ∀ b, MainStop (St b) p.sp)
    (hW : WInv p s₀ R T)
    (hstk : ∀ b a, DrvScratch p a → IsRw (s₀ b).mem a ∧ ¬ InImage a)
    (hlo : p.stackLo.toNat + drvStackNeed ≤ p.sp.toNat) (hsp48 : p.sp.toNat ≤ 2 ^ 48)
    (hal : p.sp.toNat % 16 = 0) (hout : ∀ b, StdoutOk (T b))
    (hpc : ∀ b, (T b).pc = writeAddr) (hsp : ∀ b, (T b).sp = p.sp - 0x30#64)
    (h0 : ∀ b, (T b).regs.read 0#5 = 1#64) (h1 : ∀ b, (T b).regs.read 1#5 = p.sp - 0x30#64 + 0xc#64)
    (h2 : ∀ b, (T b).regs.read 2#5 = 1#64) (h30 : ∀ b, (T b).regs.read 30#5 = 0x10036f4#64)
    (h : ∀ U : Bool → State, WInv p (fun b => { s₀ b with os := (U b).os }) R U →
      (∀ b, (U b).pc = 0x10036f4#64) → (∀ b, (U b).sp = p.sp - 0x30#64) →
      (∀ b, (U b).regs.read 0#5 = 1#64) →
      (∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (U b).regs.read i = (T b).regs.read i) →
      (∀ b (o : Nat), 8 ≤ o → o + 8 ≤ 0x30 →
        (U b).mem.read64 (p.sp - 0x30#64 + BitVec.ofNat 64 o) = (T b).mem.read64 (p.sp - 0x30#64 + BitVec.ofNat 64 o)) →
      (∀ b, ∃ t, (U b).os = { (T b).os with trace := t }) →
      TReach k St U Q) :
    TReach k St T Q := by
  have hlo30 : 0x30 ≤ p.sp.toNat := by simp only [drvStackNeed] at hlo; omega
  have hqal : (p.sp - 0x30#64).toNat % 16 = 0 := q_al hal hlo30
  have hQ : (p.sp - 0x30#64).toNat = p.sp.toNat - 0x30 := by
    have := st_q_toNat hlo30 0 (by omega); simpa using this
  have hB : (p.sp - 0x30#64 + 0xc#64).toNat = p.sp.toNat - 0x30 + 0xc := st_q_toNat hlo30 0xc (by omega)
  let pp : PlainArgs IoArgs := ⟨secArgs p, p.stackLo, ⟨p.sp - 0x30#64 + 0xc#64, 1, 0⟩⟩
  have hsk : ∀ b, StackOk p.stackLo 256 (T b) := fun b => by
    refine ⟨by rw [hsp b, hQ]; simp only [drvStackNeed] at hlo; omega, by rw [hsp b, hQ]; omega,
      fun x hx => ?_⟩
    rw [hsp b] at hx
    have hx' : DrvScratch p x := by
      unfold DrvScratch stackBelow; unfold stackBelow at hx; rw [hQ] at hx; omega
    obtain ⟨hrw, hni⟩ := hstk b x hx'
    exact ⟨isRw_of_pv (hW.pv b x).1 (hW.pv b x).2 hrw, hni⟩
  have hbuf : ∀ b, RwN (T b).mem (p.sp - 0x30#64 + 0xc#64) 1 := fun b i hi =>
    rwN_q hW hstk hlo b 0xc (by decide) i (by omega)
  have hargs : ∀ b, ArgsAt (T b) (writeShape pp).args := fun b => by
    refine ⟨fun i hi _ => ?_, fun j hj => ?_⟩
    · simp only [writeShape, List.length_cons, List.length_nil] at hi
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl
      · exact h0 b
      · exact h1 b
      · exact h2 b
    · simp only [writeShape, List.length_cons, List.length_nil] at hj; omega
  have hpre : ∀ b, EnvOk (T b) ∧ (T b).dit = true ∧ (T b).sp.toNat % 16 = 0 ∧
      (T b).regs.read 30 ∈ returnSites writeAddr ∧
      (PlainPre pp.sec pp.stackLo (writeShape pp) (T b) ∧ StdoutOk (T b) ∧
        (T b).mem.canRead pp.arg.buf (min pp.arg.n maxRwCount) = true ∧
        pp.arg.buf.toNat + pp.arg.n ≤ 2 ^ 48) := fun b => by
    refine ⟨hW.envok b, (hW.good b).2.2, by rw [hsp b]; exact hqal, by show (T b).regs.read 30#5 ∈ _; rw [h30 b]; decide,
      ⟨hargs b, by simp [writeShape], by simp [writeShape], by simp [writeShape],
        fun i hi hs => hs.2 (bitvec5_cases i (by simpa [writeShape] using hi)),
        by simp [pp, secArgs, drvSec], ?_, ?_, by simp [writeShape], ?_, by simp [writeShape], hsk b⟩,
      hout b, ?_, ?_⟩
    · intro x hx
      simp only [writeShape, pp, List.nil_append, List.append_nil, List.mem_singleton] at hx
      subst hx
      refine ⟨show (1 : Nat) < 2 ^ 64 by decide, ?_⟩
      show (p.sp - 0x30#64 + 0xc#64).toNat + 1 ≤ 2 ^ 64
      rw [hB]; omega
    · intro x hx a ha
      simp only [writeShape, pp, List.nil_append, List.append_nil, List.mem_singleton] at hx
      subst hx
      obtain ⟨a1, a2⟩ := ha
      have : a = p.sp - 0x30#64 + 0xc#64 + BitVec.ofNat 64 (a.toNat - (p.sp - 0x30#64 + 0xc#64).toNat) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, hB]
        have := a.isLt
        simp only at a1 a2
        rw [hB] at a1 a2
        omega
      have hrw := hbuf b (a.toNat - (p.sp - 0x30#64 + 0xc#64).toNat) (by simp only at a2; omega)
      rw [← this] at hrw
      exact ⟨⟨_, hrw.1, rfl⟩, hrw.2⟩
    · intro x hx a ha hsb
      simp only [writeShape, pp, List.nil_append, List.append_nil, List.mem_singleton] at hx
      subst hx
      obtain ⟨a1, -⟩ := ha
      unfold stackBelow at hsb
      rw [hsp b, hQ] at hsb
      simp only at a1
      rw [hB] at a1
      omega
    · show (T b).mem.canRead (p.sp - 0x30#64 + 0xc#64) (min 1 maxRwCount) = true
      rw [show min 1 maxRwCount = 1 by decide]
      exact canRead_rw (hbuf b)
    · show (p.sp - 0x30#64 + 0xc#64).toNat + 1 ≤ 2 ^ 48
      rw [hB]; omega
  have hlowT := lowEq_of_wInv hW (by rw [hsp, hsp]) (by rw [hpc, hpc])
  have hlow : LowEq pp.sec (T false) (T true) :=
    lowEq_pubRegs (fun i => i = 0#5 ∨ i = 1#5 ∨ i = 2#5) (fun i hi => by
      rcases hi with rfl | rfl | rfl
      · rw [h0, h0]
      · rw [h1, h1]
      · rw [h2, h2]) hlowT
  refine treach_call (Q := Q) hio.write pp hpc (fun b => (hW.good b).2.1) hW.il
    (fun b hc => ?_) hpre hlow (fun b => ?_) ?_
  · rcases hc with ⟨-, hc, -⟩ | ht
    · rw [hpc b, show (T b).regs.read 30 = (T b).regs.read 30#5 from rfl, h30 b] at hc
      revert hc; decide
    · rcases ht with ⟨c, hc⟩ | ⟨c, hc⟩ <;> rw [(hW.good b).2.1] at hc <;> cases hc
  · intro u hu hr
    rcases hst b u hu hr with hm | hm
    · exact Or.inl hm
    · right; rw [hsp b, hQ]; omega
  intro w U hcs hil hlowU hpost
  have hsub : (Secrets.afterCall pp.sec (fun i => i = 0#5) (stackBelow pp.stackLo (T false).sp)).Sub
      (drvSec p false) := by
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i _ => trivial, fun _ => trivial, fun x hx => ?_⟩
    · rcases hi with ⟨h, -⟩ | ⟨h, -⟩
      · exact h
      · simpa [drvSec] using h
    · rcases hi with h | h
      · exact h
      · simpa [drvSec] using h
    · rcases hx with h | h
      · exact h
      · right; unfold DrvScratch stackBelow; unfold stackBelow at h; rw [hsp false, hQ] at h
        obtain ⟨h1, h2⟩ := h; exact ⟨h1, by omega⟩
  have hlowU' := lowEq_mono hsub hlowU
  obtain ⟨_, hsyp, _⟩ := hpost false
  refine h U ⟨fun b => ⟨code_of_loaded (hil b), (hpost b).2.2.1.1.1, ?_⟩, hil, fun _ => rfl,
      fun b => envOk_of_kept (hW.envok b) (hpost b).1, fun b => ?_, fun b x => ?_, fun _ => rfl,
      fun b => ?_, lowEq_sppc hlowU' p.sp 0#64⟩
    (fun b => ?_) (fun b => ?_) (fun b => ?_) (fun b i h1 h2 => (hpost b).2.2.1.1.2.2.2.1 i h1 h2)
    (fun b o ho1 ho2 => ?_) (fun b => ⟨_, (hpost b).2.2.2.2⟩)
  · rw [(hpost b).2.1]; exact (hW.good b).2.2
  · have hf : MemFrame (fun a => DrvScratch p a ∨ R a) (s₀ b) (T b) := hW.fr b
    have := memFrame_trans hf (hpost b).2.2.1.2.1
    refine memFrame_mono this fun x hx => ?_
    rcases hx with hx | hx | hx
    · exact hx
    · exact hx.elim
    · left; unfold DrvScratch stackBelow; unfold stackBelow at hx; rw [hsp b, hQ] at hx
      obtain ⟨h1, h2⟩ := hx; exact ⟨h1, by omega⟩
  · obtain ⟨p1, v1⟩ := (hpost b).2.2.1.2.2.1 x trivial
    exact ⟨p1.trans (hW.pv b x).1, v1.trans (hW.pv b x).2⟩
  · rw [(hpost b).2.2.1.2.2.2.1]; exact hW.tp b
  · exact (hpost b).2.2.1.1.2.1.trans (h30 b)
  · rw [(hpost b).2.2.1.1.2.2.1, hsp b]
  · exact (hpost b).2.2.2.1.trans (show len64 (min 1 maxRwCount) = 1#64 by decide)
  · refine read64_congr (P := fun a => ¬ (False ∨ stackBelow p.stackLo (T b).sp a))
      (fun a ha => ((hpost b).2.2.1.2.1 a ha).2.2) _ (fun i hi => ?_)
    rintro (hf | hsb)
    · exact hf
    · unfold stackBelow at hsb
      rw [hsp b, hQ] at hsb
      have := st_q_toNat hlo30 o (by omega)
      have h3 : (p.sp - 0x30#64 + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat
          = p.sp.toNat - 0x30 + o + i := by
        rw [BitVec.toNat_add, this, BitVec.toNat_ofNat]
        have : i < 2 ^ 64 := by omega
        rw [Nat.mod_eq_of_lt this]
        omega
      rw [h3] at hsb
      omega

/-- `bl status` from `main`: the call at `0x10036bc` with `x30 = r` (and `x0 = v` in both runs)
writes one byte to standard output and returns `1` to `r`, with the callee-saved registers kept and
only the trace of the operating-system state changed. -/
theorem treach_status {p : DrvArgs} {s₀ S : Bool → State} {R : BitVec 64 → Prop}
    (hio : IoOk (kernelProgram k)) (htl : TokLike St) (hst : ∀ b, MainStop (St b) p.sp)
    (hinv : CallInv p s₀ S R)
    (hstk : ∀ b a, DrvScratch p a → IsRw (s₀ b).mem a ∧ ¬ InImage a)
    (hlo : p.stackLo.toNat + drvStackNeed ≤ p.sp.toNat) (hsp48 : p.sp.toNat ≤ 2 ^ 48)
    (hal : p.sp.toNat % 16 = 0) (hout : ∀ b, StdoutOk (S b))
    (hpc : ∀ b, (S b).pc = 0x10036bc#64) (r : BitVec 64) (hr : ∀ b, (S b).regs.read 30#5 = r)
    (v : BitVec 64) (hv : ∀ b, (S b).regs.read 0#5 = v)
    (h : ∀ V : Bool → State, CallInv p (fun b => { s₀ b with os := (V b).os }) V R →
      (∀ b, (V b).pc = r) →
      (∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (V b).regs.read i = (S b).regs.read i) →
      (∀ b, (V b).regs.read 0#5 = 1#64) →
      (∀ b, ∃ t, (V b).os = { (S b).os with trace := t }) →
      TReach k St V Q) :
    TReach k St S Q := by
  let R' : BitVec 64 → Prop := fun a => DrvScratch p a ∨ R a
  have hinv' : CallInv p s₀ S R' := callInv_frame hinv fun a ha => by
    rcases ha with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  have hRs : ∀ x, DrvScratch p x → R' x := fun x hx => Or.inl hx
  have sv : ∀ i : BitVec 5, 18 < i.toNat → (S true).regs.read i = (S false).regs.read i :=
    fun i hi => (hinv.low.1 i (by simp [drvSec]; omega)).symm
  have hsv : ∀ (i : BitVec 5), 18 < i.toNat → ∀ b, (S b).regs.read i = (S false).regs.read i := by
    intro i hi b; cases b
    · rfl
    · exact sv i hi
  refine st_h1 htl (wInv_of hinv') hRs hstk hlo hal hpc hinv.sp ?_
  intro T1 hW1 hpc1 hsp1 h29 hr1 hm29 hm30 hos1 _
  refine st_h2 htl hW1 hRs hstk hlo hal hpc1 hsp1 h29 ?_
  intro T2 hW2 hpc2 hsp2 h19 h20 hr2 hm29' hm30' hm20 hm19 hos2 _
  refine st_mid htl hW2 hpc2 h19 h20 ?_
  intro T3 hW3 hpc3 h0 h1 h2 h30 hr3 hm3 hsp3 hos3 _
  have hos3' : ∀ b, (T3 b).os = (S b).os := fun b => by rw [hos3, hos2, hos1]
  refine st_call hio hst hW3 hstk hlo hsp48 hal
    (fun b => by unfold StdoutOk; rw [hos3' b]; exact hout b)
    hpc3 (fun b => by rw [hsp3, hsp2]) h0 h1 h2 h30 ?_
  intro U hWU hpcU hspU h0U hrU hmU hosU
  have hstk' : ∀ b a, DrvScratch p a → IsRw ({ s₀ b with os := (U b).os }).mem a ∧ ¬ InImage a := hstk
  have e28 : p.sp - 0x30#64 + 0x20#64 + 8#64 = p.sp - 0x30#64 + BitVec.ofNat 64 0x28 := by
    rw [BitVec.add_assoc]; rfl
  have e18 : p.sp - 0x30#64 + 0x10#64 + 8#64 = p.sp - 0x30#64 + BitVec.ofNat 64 0x18 := by
    rw [BitVec.add_assoc]; rfl
  have e20 : p.sp - 0x30#64 + 0x20#64 = p.sp - 0x30#64 + BitVec.ofNat 64 0x20 := rfl
  have e10 : p.sp - 0x30#64 + 0x10#64 = p.sp - 0x30#64 + BitVec.ofNat 64 0x10 := rfl
  -- registers of `T3` back to `S`
  have r3 : ∀ b (i : BitVec 5), 3 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 8#5 → i ≠ 19#5 → i ≠ 20#5 → i ≠ 29#5 →
      (T3 b).regs.read i = (S b).regs.read i := fun b i a1 a2 n8 n19 n20 n29 => by
    rw [hr3 b i a1 a2, hr2 b i n8 n19 n20, hr1 b i n29]
  refine st_after htl hWU hstk' hlo hal hpcU hspU h0U
    (fun b => by rw [hrU b 20#5 (by decide) (by decide), hr3 b 20#5 (by decide) (by decide), h20 b])
    ((S false).regs.read 20#5) ((S false).regs.read 19#5) ((S false).regs.read 29#5) r
    (fun b => by
      rw [e20, hmU b 0x20 (by decide) (by decide), hm3 b, ← e20, hm20 b,
        hr1 b 20#5 (by decide), hsv 20#5 (by decide) b])
    (fun b => by
      rw [e28, hmU b 0x28 (by decide) (by decide), hm3 b, ← e28, hm19 b,
        hr1 b 19#5 (by decide), hsv 19#5 (by decide) b])
    (fun b => by
      rw [e10, hmU b 0x10 (by decide) (by decide), hm3 b, ← e10, hm29' b, hm29 b,
        hsv 29#5 (by decide) b])
    (fun b => by
      rw [e18, hmU b 0x18 (by decide) (by decide), hm3 b, ← e18, hm30' b, hm30 b, hr b])
    ?_
  intro V hV hpcV h20V h19V h29V _ hcsV h0V hosV
  have eo : (fun b => { s₀ b with os := (V b).os }) = (fun b => { s₀ b with os := (U b).os }) :=
    funext fun b => by rw [hosV b]
  refine h V ?_ hpcV (fun b i a1 a2 => ?_) h0V (fun b => ?_)
  · rw [eo]
    exact callInv_frame hV fun a ha => by
      rcases ha with h | h | h
      · exact Or.inl h
      · exact Or.inl h
      · exact Or.inr h
  · by_cases e19 : i = 19#5
    · subst e19; rw [h19V b, hsv 19#5 (by decide) b]
    by_cases e20 : i = 20#5
    · subst e20; rw [h20V b, hsv 20#5 (by decide) b]
    by_cases e29 : i = 29#5
    · subst e29; rw [h29V b, hsv 29#5 (by decide) b]
    have n19 : 19 ≠ i.toNat := fun e => e19 (BitVec.eq_of_toNat_eq e.symm)
    have n20 : 20 ≠ i.toNat := fun e => e20 (BitVec.eq_of_toNat_eq e.symm)
    have n29 : i.toNat ≠ 29 := fun e => e29 (BitVec.eq_of_toNat_eq e)
    have n8 : i ≠ 8#5 := fun e => by rw [e] at a1; simp at a1
    rw [hcsV b i (by omega) (by omega), hrU b i a1 a2, r3 b i (by omega) a2 n8 e19 e20 e29]
  · obtain ⟨t, ht⟩ := hosU b
    exact ⟨t, by rw [hosV b, ht, hos3' b]⟩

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

theorem mainLocals_mainFrame {a : BitVec 64} (h : MainLocals p a) : MainFrame p a := by
  unfold MainLocals MainFrame InRange at *
  simp only [mainLocalsSize, mainFrameSize] at *
  omega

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

/-- `taglen:`'s frame: the loop index's slot and the four locals `sp + 0x80 … sp + 0xa0`. -/
def tagR (p : DrvArgs) (a : BitVec 64) : Prop := slot p a ∨ InRange (p.sp + 0x80#64) 0x20 a

theorem tagR_locals (h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48) {a : BitVec 64} (h : tagR p a) :
    MainLocals p a := by
  rcases h with h | h
  · exact slot_mainLocals h48 h
  · unfold InRange at h; unfold MainLocals InRange mainLocalsSize; simp only [mainFrameSize] at h48
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h; omega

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

/-- A doubleword of `main`'s frame is read-write. -/
theorem main_rw {s : State} (hd : DrvMem H E env p s) (c : Nat) (hc : c + 8 ≤ 0x100) :
    RwN s.mem (p.sp + BitVec.ofNat 64 c) 8 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreg, -, -, -, -, -, h48⟩ := hd
  intro i hi
  refine (hreg _ (Or.inl ?_)).2
  unfold MainFrame InRange
  simp only [mainFrameSize] at h48 ⊢
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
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

theorem rOk_tagR {u : State} (hd : DrvMem H E env p u) : ROk p (tagR p) := by
  intro a ha
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreg, -, hdisj, -, -, -, h48⟩ := hd
  have hf := locals_frame h48 (tagR_locals h48 ha)
  exact ⟨hdisj a (Or.inl hf), env.others_offImage a (hreg a (Or.inl hf)).1⟩

/-- The token's bytes, in any state of the dispatch with frame `tagR`. -/
theorem tok_mem {s X : Bool → State} (he : TokEntry H E C env p s) (hX : CallInv p s X (tagR p))
    (b : Bool) (i : Nat) (hi : i ≤ (tokStr p).length) :
    (X b).mem.read8 (tokAddr p + BitVec.ofNat 64 i) = tb p i ∧
    (X b).mem.canRead (tokAddr p + BitVec.ofNat 64 i) 1 = true := by
  have hc := tok_at he (rOk_tagR (tokEntry_drvMem he false)) hX b
  refine ⟨?_, canRead_of 1 _ (fun j hj => by
    have : j = 0 := by omega
    subst this
    simpa using hc.2.2.2 i hi)⟩
  have := cstr_byte hc i hi
  unfold tb
  rw [List.getD_eq_getElem?_getD, this]
  rfl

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

/-- A register write of the same value in both runs keeps the upper registers equal. -/
theorem pubw_any {R : Bool → RegFile} (hR : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R false).read i = (R true).read i)
    (d : BitVec 5) (v : BitVec 64) :
    ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → ((R false).write d v).read i = ((R true).write d v).read i := by
  intro i hi
  simp only [rd_write]
  split
  · rfl
  · exact hR i hi

theorem exec_ldrbPost (s : State) (d n : BitVec 5) (off : BitVec 64) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hr : s.mem.canRead (s.regs.read n) 1 = true) :
    execInstPure (.ldr .W32 .B8 false (.gpr d) (.PostIndex (.gpr n) off)) s
      = { s with regs := (s.regs.write n (s.regs.read n + off)).write d ((s.mem.read8 (s.regs.read n)).zeroExtend 64), pc := s.pc + 4#64 } := by
  simp [execInstPure, execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    evalAddrMode, CpuState.readReg64, MemWidth.bytes, hr, Mem.readSized, CpuState.writeReg,
    CpuState.writeReg64, CpuState.advancePC, hd, hn]

/-- `ldrb wd, [xn], #off` from the token, the same address and byte in both runs. -/
theorem cldrbPost {p : DrvArgs} {s₀ T : Bool → State} {R : BitVec 64 → Prop}
    (htl : TokLike St) (o : Nat) (d n : BitVec 5) (off : BitVec 64)
    (hdec : decode (word o) = some (.ldr .W32 .B8 false (.gpr d) (.PostIndex (.gpr n) off)))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) (hd18 : d.toNat ≤ 18) (hn18 : n.toNat ≤ 18)
    (hnl : BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue)
    (hinv : CallInv p s₀ T R) (hpc : ∀ b, (T b).pc = BitVec.ofNat 64 (0x1001000 + o))
    (a : BitVec 64) (ha : ∀ b, (T b).regs.read n = a) (c : BitVec 8)
    (hc : ∀ b, (T b).mem.read8 a = c) (hr : ∀ b, (T b).mem.canRead a 1 = true)
    (h : CallInv p s₀ (fun b => { T b with regs := ((T b).regs.write n (a + off)).write d (zb8 c), pc := BitVec.ofNat 64 (0x1001000 + (o + 4)) }) R →
      TReach k St (fun b => { T b with regs := ((T b).regs.write n (a + off)).write d (zb8 c), pc := BitVec.ofNat 64 (0x1001000 + (o + 4)) }) Q) :
    TReach k St T Q := by
  have hns : ∀ b, ¬ St b (T b) := fun b =>
    not_stop htl (hinv.good b).2.1 (by rw [hpc b]; exact hnl.1) (by rw [hpc b]; exact hnl.2)
  refine tstep (BitVec.ofNat 64 (0x1001000 + o)) o _ [.memRead a 1]
    (fun b s => { s with regs := (s.regs.write n (a + off)).write d (zb8 c), pc := BitVec.ofNat 64 (0x1001000 + (o + 4)) })
    hdec rfl ho h4 (by simp) hinv.good hpc hns (fun b => ?_) (fun b => ?_) (clean_read _ _) ?_
  · rw [exec_ldrbPost _ _ _ _ hd hn (by rw [ha b]; exact hr b), ha b, hc b, hpc b, pc_add4 _ o rfl]
  · have := eff_ldr (T b) ({ T b with regs := ((T b).regs.write n (a + off)).write d (zb8 c), pc := BitVec.ofNat 64 (0x1001000 + (o + 4)) })
      .W32 .B8 (.gpr d) (.PostIndex (.gpr n) off) a (hinv.good b).2.2
      (by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
      (by simp [evalAddrMode, CpuState.readReg64, hn, ha b]) (hr b)
    simpa [MemWidth.bytes] using this
  · refine h (callInv_regs hinv _ _ (fun i hi => ?_))
    have h1 : i ≠ d := fun e => hi (e ▸ hd18)
    have h2 : i ≠ n := fun e => hi (e ▸ hn18)
    simp only [rd_write, h1, h2, if_false]
    exact hinv.low.1 i (by simpa [drvSec] using hi)

/-- The state at the head of the key-length loop (`0x10019b0`). -/
structure KHead (p : DrvArgs) (s₀ X : Bool → State) (R : BitVec 64 → Prop) (i x : Nat) : Prop where
  inv : CallInv p s₀ X R
  pc : ∀ b, (X b).pc = BitVec.ofNat 64 (0x1001000 + 0x9b0)
  mem : ∀ b j, j ≤ (tokStr p).length →
    (X b).mem.read8 (tokAddr p + BitVec.ofNat 64 j) = tb p j ∧
    (X b).mem.canRead (tokAddr p + BitVec.ofNat 64 j) 1 = true
  dig : isDig (tb p i)
  ilt : i < (tokStr p).length
  xle : x ≤ maxLen
  x28 : ∀ b, (X b).regs.read 28#5 = BitVec.ofNat 64 x
  x9 : ∀ b, (X b).regs.read 9#5 = tokAddr p + BitVec.ofNat 64 (i + 1)
  x10 : ∀ b, (X b).regs.read 10#5 = zb8 (tb p i)
  x11 : ∀ b, (X b).regs.read 11#5 = tokAddr p + BitVec.ofNat 64 (i + 4)
  x21 : ∀ b, (X b).regs.read 21#5 = 0x10000000000#64
  x22 : ∀ b, (X b).regs.read 22#5 = 0x199999999999999a#64
  x20 : ∀ b, (X b).regs.read 20#5 = 10#64

/-- The key-length loop: overflow to `0x1002948`, or the end of the digits at `0x10019e0`. -/
theorem k_loop {p : DrvArgs} {s₀ : Bool → State} {R : BitVec 64 → Prop} (htl : TokLike St) :
    ∀ (n i x : Nat) (X : Bool → State), (tokStr p).length - i ≤ n → KHead p s₀ X R i x →
    (∀ Y : Bool → State, CallInv p s₀ Y R →
      (∀ b, (Y b).pc = 0x1002948#64) → TReach k St Y Q) →
    (∀ x' j, digits maxLen x true ((tokStr p).drop i) = some (x', true, (tokStr p).drop j) →
      i < j → j ≤ (tokStr p).length → ¬ isDig (tb p j) →
      ∀ Y : Bool → State, CallInv p s₀ Y R →
      (∀ b, (Y b).pc = BitVec.ofNat 64 (0x1001000 + 0x9e0)) →
      Agree [8#5, 9#5, 10#5, 11#5, 12#5, 28#5] X Y →
      (∀ b, (Y b).mem = (X b).mem) →
      (∀ b, (Y b).regs.read 28#5 = BitVec.ofNat 64 x') →
      (∀ b, (Y b).regs.read 9#5 = tokAddr p + BitVec.ofNat 64 (j + 1)) →
      (∀ b, (Y b).regs.read 8#5 = tokAddr p + BitVec.ofNat 64 (j + 3)) →
      (∀ b, (Y b).regs.read 10#5 = zb8 (tb p j)) →
      x' ≤ maxLen → TReach k St Y Q) →
    TReach k St X Q := by
  intro n
  induction n with
  | zero => intro i x X hn hX; exact absurd hX.ilt (by omega)
  | succ n ih =>
  intro i x X hn hX hF hD
  have hdig := hX.dig
  have hd9 : (tb p i).toNat - 48 ≤ 9 := by unfold isDig at hdig; omega
  have hdg : digit? (tb p i) = some ((tb p i).toNat - 48) := digit?_of hdig
  have hxle : x ≤ 0x10000000000 := by have := hX.xle; rw [maxLen_eq] at this; exact this
  generalize hd : (tb p i).toNat - 48 = d at hd9 hdg
  have hdrop := tok_drop_cons hX.ilt
  have pX : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (X false).regs.read i = (X true).regs.read i :=
    fun i hi => hX.inv.low.1 i (by simpa [drvSec] using hi)
  -- and w12, w10, #0xf
  let R1 : Bool → RegFile := fun b => (X b).regs.write 12#5 (BitVec.ofNat 64 d)
  have pR1 := pubw_any (R := fun b => (X b).regs) pX 12#5 (BitVec.ofNat 64 d)
  refine cstep htl 0x9b0 (.logicalImm .W32 .AND (.gpr 12#5) (.gpr 10#5) 0x0000000f0000000f#64) R1
    (BitVec.ofNat 64 (0x1001000 + (0x9b0 + 4))) (fun b => (X b).pstate) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) hX.inv hX.pc
    (fun b => by
      rw [exec_andwI _ _ _ _ rfl rfl, hX.x10 b, b_and _ hdig, hd, hX.pc b, pc_add4 _ 0x9b0 rfl]) pR1 ?_
  intro h1
  -- sub x8, x21, x12
  let R2 : Bool → RegFile := fun b => (R1 b).write 8#5 (0x10000000000#64 - BitVec.ofNat 64 d)
  have pR2 := pubw_any (R := R1) pR1 8#5 (0x10000000000#64 - BitVec.ofNat 64 d)
  refine cstep htl 0x9b4 (.addSubShift .W64 .SUB (.gpr 8#5) (.gpr 21#5) (.gpr 12#5) .LSL 0) R2
    (BitVec.ofNat 64 (0x1001000 + (0x9b4 + 4))) (fun b => (X b).pstate) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) h1 (fun _ => rfl)
    (fun b => by
      rw [exec_subr _ _ _ _ rfl rfl rfl, pc_add4 _ 0x9b4 rfl]
      have e21 : (R1 b).read 21#5 = 0x10000000000#64 := by
        simp only [R1]; rw [rwn _ _ (by decide)]; exact hX.x21 b
      have e12 : (R1 b).read 12#5 = BitVec.ofNat 64 d := rws _ _ _
      dsimp only
      rw [e21, e12]) pR2 ?_
  intro h2
  -- umulh x8, x8, x22
  let q : Nat := (0x10000000000 - d) / 10
  let R3 : Bool → RegFile := fun b => (R2 b).write 8#5 (BitVec.ofNat 64 q)
  have pR3 := pubw_any (R := R2) pR2 8#5 (BitVec.ofNat 64 q)
  refine cstep htl 0x9b8 (.dataProc3 .W64 .UMULH (.gpr 8#5) (.gpr 8#5) (.gpr 22#5) .xzr) R3
    (BitVec.ofNat 64 (0x1001000 + (0x9b8 + 4))) (fun b => (X b).pstate) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) h2 (fun _ => rfl)
    (fun b => by
      rw [exec_umulh _ _ _ _ rfl rfl rfl, pc_add4 _ 0x9b8 rfl]
      have e8 : (R2 b).read 8#5 = 0x10000000000#64 - BitVec.ofNat 64 d := rws _ _ _
      have e22 : (R2 b).read 22#5 = 0x199999999999999a#64 := by
        simp only [R2, R1]; rw [rwn _ _ (by decide), rwn _ _ (by decide)]; exact hX.x22 b
      dsimp only
      rw [e8, e22]
      have : BitVec.ofNat 64 ((0x10000000000#64 - BitVec.ofNat 64 d).toNat *
          (0x199999999999999a#64 : BitVec 64).toNat / 2 ^ 64) = BitVec.ofNat 64 q := by
        apply BitVec.eq_of_toNat_eq
        rw [sf_umulh d hd9, ofNat_toNat_lt (by omega)]
      rw [this]) pR3 ?_
  intro h3
  -- cmp x28, x8
  refine cstep htl 0x9bc (.addSubShift .W64 .SUBS .xzr (.gpr 28#5) (.gpr 8#5) .LSL 0) R3
    (BitVec.ofNat 64 (0x1001000 + (0x9bc + 4))) (fun _ => cmp64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 q))
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h3 (fun _ => rfl)
    (fun b => by
      rw [exec_cmpx _ _ _ rfl rfl, pc_add4 _ 0x9bc rfl]
      have e28 : (R3 b).read 28#5 = BitVec.ofNat 64 x := by
        simp only [R3, R2, R1]
        rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]; exact hX.x28 b
      have e8 : (R3 b).read 8#5 = BitVec.ofNat 64 q := rws _ _ _
      dsimp only
      rw [e28, e8]) pR3 ?_
  intro h4
  have hcond : ConditionHolds .HI (cmp64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 q)) =
      decide (x * 10 + d > maxLen) := by
    rw [cond_hi', ofNat_toNat_lt (by omega), ofNat_toNat_lt (by omega), maxLen_eq]
    exact decide_eq_decide.mpr (by omega)
  by_cases hov : x * 10 + d > maxLen
  · -- b.hi taken: overflow
    refine cstep htl 0x9c0 (.bCond .HI 0x0000000000000f88#64) R3 0x1002948#64
      (fun _ => cmp64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 q)) rfl (by decide) (by decide) (by simp)
      rfl (fun _ _ => rfl) (by decide) h4 (fun _ => rfl)
      (fun b => by
        rw [exec_bcond]; dsimp only
        rw [hcond, decide_eq_true hov, if_pos rfl]; rfl) pR3 ?_
    intro h5
    exact hF _ h5 (fun _ => rfl)
  · refine cstep htl 0x9c0 (.bCond .HI 0x0000000000000f88#64) R3 (BitVec.ofNat 64 (0x1001000 + 0x9c4))
      (fun _ => cmp64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 q)) rfl (by decide) (by decide) (by simp)
      rfl (fun _ _ => rfl) (by decide) h4 (fun _ => rfl)
      (fun b => by
        rw [exec_bcond]; dsimp only
        rw [hcond, decide_eq_false hov]
        simp only [Bool.false_eq_true, if_false]
        rw [show BitVec.ofNat 64 (0x1001000 + (0x9bc + 4)) + 4#64 = BitVec.ofNat 64 (0x1001000 + 0x9c4) by decide]) pR3 ?_
    intro h5
    have hxd : x * 10 + d ≤ maxLen := by omega
    have hxd' : x * 10 + d < 2 ^ 64 := by rw [maxLen_eq] at hxd; omega
    -- madd x28, x28, x20, x12
    let R6 : Bool → RegFile := fun b => (R3 b).write 28#5 (BitVec.ofNat 64 (x * 10 + d))
    have pR6 := pubw_any (R := R3) pR3 28#5 (BitVec.ofNat 64 (x * 10 + d))
    refine cstep htl 0x9c4 (.dataProc3 .W64 .MADD (.gpr 28#5) (.gpr 28#5) (.gpr 20#5) (.gpr 12#5)) R6
      (BitVec.ofNat 64 (0x1001000 + (0x9c4 + 4))) (fun _ => cmp64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 q))
      rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h5 (fun _ => rfl)
      (fun b => by
        rw [exec_madd' _ _ _ _ _ rfl rfl rfl rfl, pc_add4 _ 0x9c4 rfl]
        have e12 : (R3 b).read 12#5 = BitVec.ofNat 64 d := by
          simp only [R3, R2, R1]; rw [rwn _ _ (by decide), rwn _ _ (by decide), rws]
        have e28 : (R3 b).read 28#5 = BitVec.ofNat 64 x := by
          simp only [R3, R2, R1]; rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]
          exact hX.x28 b
        have e20 : (R3 b).read 20#5 = 10#64 := by
          simp only [R3, R2, R1]; rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]
          exact hX.x20 b
        dsimp only
        rw [e12, e28, e20, madd_val x d hxd']) pR6 ?_
    intro h6
    -- ldrb w10, [x9], #1
    have hi1 : i + 1 ≤ (tokStr p).length := hX.ilt
    have e9 : ∀ b, (R6 b).read 9#5 = tokAddr p + BitVec.ofNat 64 (i + 1) := fun b => by
      simp only [R6, R3, R2, R1]
      rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]
      exact hX.x9 b
    refine cldrbPost htl 0x9c8 10#5 9#5 1#64 rfl (by decide) (by decide) rfl rfl (by decide) (by decide)
      (by decide) h6 (fun _ => rfl) (tokAddr p + BitVec.ofNat 64 (i + 1)) e9 (tb p (i + 1))
      (fun b => (hX.mem b (i + 1) hi1).1) (fun b => (hX.mem b (i + 1) hi1).2) ?_
    intro h7
    let c := tb p (i + 1)
    let R7 : Bool → RegFile := fun b =>
      ((R6 b).write 9#5 (tokAddr p + BitVec.ofNat 64 (i + 1) + 1#64)).write 10#5 (zb8 c)
    have pR7 : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R7 false).read i = (R7 true).read i :=
      pubw_any (R := fun b => (R6 b).write 9#5 (tokAddr p + BitVec.ofNat 64 (i + 1) + 1#64))
        (pubw_any (R := R6) pR6 9#5 _) 10#5 _
    -- mov x8, x11
    let R8 : Bool → RegFile := fun b => (R7 b).write 8#5 (tokAddr p + BitVec.ofNat 64 (i + 4))
    have pR8 := pubw_any (R := R7) pR7 8#5 (tokAddr p + BitVec.ofNat 64 (i + 4))
    refine cstep htl 0x9cc (.logicalShift .W64 .ORR (.gpr 8#5) .xzr (.gpr 11#5) .LSL 0) R8
      (BitVec.ofNat 64 (0x1001000 + (0x9cc + 4))) (fun _ => cmp64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 q))
      rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h7 (fun _ => rfl)
      (fun b => by
        rw [exec_movx _ _ _ rfl rfl, pc_add4 _ 0x9cc rfl]
        have e11 : (R7 b).read 11#5 = tokAddr p + BitVec.ofNat 64 (i + 4) := by
          simp only [R7, R6, R3, R2, R1]
          rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide),
            rwn _ _ (by decide), rwn _ _ (by decide)]
          exact hX.x11 b
        dsimp only
        rw [e11]) pR8 ?_
    intro h8
    -- sub w11, w10, #0x30
    let R9 : Bool → RegFile := fun b => (R8 b).write 11#5 (subwI (zb8 c) 0x30#12)
    have pR9 := pubw_any (R := R8) pR8 11#5 (subwI (zb8 c) 0x30#12)
    refine cstep htl 0x9d0 (.addSubImm .W32 .SUB (.gpr 11#5) (.gpr 10#5) 0x30#12 false) R9
      (BitVec.ofNat 64 (0x1001000 + (0x9d0 + 4))) (fun _ => cmp64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 q))
      rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h8 (fun _ => rfl)
      (fun b => by
        rw [exec_subwI _ _ _ _ rfl rfl, pc_add4 _ 0x9d0 rfl]
        have e10 : (R8 b).read 10#5 = zb8 c := by simp only [R8, R7]; rw [rwn _ _ (by decide), rws]
        dsimp only
        rw [e10]) pR9 ?_
    intro h9
    -- cmp w11, #10
    refine cstep htl 0x9d4 (.addSubImm .W32 .SUBS .xzr (.gpr 11#5) 0xa#12 false) R9
      (BitVec.ofNat 64 (0x1001000 + (0x9d4 + 4))) (fun _ => flagsWI .SUBS (subwI (zb8 c) 0x30#12) 0xa#12)
      rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h9 (fun _ => rfl)
      (fun b => by
        rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl, pc_add4 _ 0x9d4 rfl]
        have e11 : (R9 b).read 11#5 = subwI (zb8 c) 0x30#12 := rws _ _ _
        dsimp only
        rw [e11]) pR9 ?_
    intro h10
    -- add x11, x8, #1
    let R10 : Bool → RegFile := fun b => (R9 b).write 11#5 (tokAddr p + BitVec.ofNat 64 (i + 1 + 4))
    have pR10 := pubw_any (R := R9) pR9 11#5 (tokAddr p + BitVec.ofNat 64 (i + 1 + 4))
    refine cstep htl 0x9d8 (.addSubImm .W64 .ADD (.gpr 11#5) (.gpr 8#5) 0x001#12 false) R10
      (BitVec.ofNat 64 (0x1001000 + (0x9d8 + 4))) (fun _ => flagsWI .SUBS (subwI (zb8 c) 0x30#12) 0xa#12)
      rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h10 (fun _ => rfl)
      (fun b => by
        rw [exec_addi _ _ _ _ rfl rfl, pc_add4 _ 0x9d8 rfl]
        have e8 : (R9 b).read 8#5 = tokAddr p + BitVec.ofNat 64 (i + 4) := by
          simp only [R9, R8]; rw [rwn _ _ (by decide), rws]
        dsimp only
        rw [e8, show ((0x001#12 : BitVec 12).zeroExtend 64) = 1#64 by decide, addr_succ,
          show i + 4 + 1 = i + 1 + 4 by omega]) pR10 ?_
    intro h11
    have ag : ∀ b (j : BitVec 5), j ∉ [8#5, 9#5, 10#5, 11#5, 12#5, 28#5] →
        (R10 b).read j = (X b).regs.read j := by
      intro b j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
      obtain ⟨n8, n9, n10, n11, n12, n28⟩ := hj
      simp only [R10, R9, R8, R7, R6, R3, R2, R1]
      rw [rwn _ _ n11, rwn _ _ n11, rwn _ _ n8, rwn _ _ n10, rwn _ _ n9, rwn _ _ n28, rwn _ _ n8,
        rwn _ _ n8, rwn _ _ n12]
    have e28' : ∀ b, (R10 b).read 28#5 = BitVec.ofNat 64 (x * 10 + d) := fun b => by
      simp only [R10, R9, R8, R7, R6]
      rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide),
        rwn _ _ (by decide), rws]
    have e9' : ∀ b, (R10 b).read 9#5 = tokAddr p + BitVec.ofNat 64 (i + 1 + 1) := fun b => by
      simp only [R10, R9, R8, R7]
      rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rws,
        addr_succ]
    have e10' : ∀ b, (R10 b).read 10#5 = zb8 c := fun b => by
      simp only [R10, R9, R8, R7]
      rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rws]
    have e8' : ∀ b, (R10 b).read 8#5 = tokAddr p + BitVec.ofNat 64 (i + 1 + 3) := fun b => by
      simp only [R10, R9, R8]
      rw [rwn _ _ (by decide), rwn _ _ (by decide), rws, show i + 1 + 3 = i + 4 by omega]
    have e11' : ∀ b, (R10 b).read 11#5 = tokAddr p + BitVec.ofNat 64 (i + 1 + 4) := fun b => rws _ _ _
    have hstep : digits maxLen x true ((tokStr p).drop i) =
        digits maxLen (x * 10 + d) true ((tokStr p).drop (i + 1)) := by
      rw [hdrop, digits_cons_dig hdg hov]
    by_cases hdc : isDig c
    · -- b.lo taken: the next digit
      refine cstep htl 0x9dc (.bCond .CC 0xffffffffffffffd4#64) R10 (BitVec.ofNat 64 (0x1001000 + 0x9b0))
        (fun _ => flagsWI .SUBS (subwI (zb8 c) 0x30#12) 0xa#12) rfl (by decide) (by decide) (by simp)
        rfl (fun _ _ => rfl) (by decide) h11 (fun _ => rfl)
        (fun b => by
          rw [exec_bcond]; dsimp only
          rw [b_cc, decide_eq_true hdc, if_pos rfl,
            show BitVec.ofNat 64 (0x1001000 + (0x9d8 + 4)) + 0xffffffffffffffd4#64 = BitVec.ofNat 64 (0x1001000 + 0x9b0) by decide]) pR10 ?_
      intro h12
      have hlt : i + 1 < (tokStr p).length := tb_lt_of_nz hi1 (isDig_nz hdc)
      refine ih (i + 1) (x * 10 + d) _ (by omega)
        ⟨h12, fun _ => rfl, fun b j hj => hX.mem b j hj, hdc, hlt, hxd, e28', e9', e10', e11',
          fun b => by
            show (R10 b).read 21#5 = _
            rw [ag b 21#5 (by decide)]; exact hX.x21 b,
          fun b => by
            show (R10 b).read 22#5 = _
            rw [ag b 22#5 (by decide)]; exact hX.x22 b,
          fun b => by
            show (R10 b).read 20#5 = _
            rw [ag b 20#5 (by decide)]; exact hX.x20 b⟩
        hF
        (fun x' j hr hij hjl hnd Y hY hpY agY hmY => hD x' j (hstep.trans hr) (by omega) hjl hnd Y hY hpY
          (agree_trans (fun b j hj => ag b j hj) agY) hmY)
    · -- falls through: the digits end
      refine cstep htl 0x9dc (.bCond .CC 0xffffffffffffffd4#64) R10 (BitVec.ofNat 64 (0x1001000 + 0x9e0))
        (fun _ => flagsWI .SUBS (subwI (zb8 c) 0x30#12) 0xa#12) rfl (by decide) (by decide) (by simp)
        rfl (fun _ _ => rfl) (by decide) h11 (fun _ => rfl)
        (fun b => by
          rw [exec_bcond]; dsimp only
          rw [b_cc, decide_eq_false hdc]
          simp only [Bool.false_eq_true, if_false]
          rw [show BitVec.ofNat 64 (0x1001000 + (0x9d8 + 4)) + 4#64 = BitVec.ofNat 64 (0x1001000 + 0x9e0) by decide]) pR10 ?_
      intro h12
      have hend : digits maxLen (x * 10 + d) true ((tokStr p).drop (i + 1)) =
          some (x * 10 + d, true, (tokStr p).drop (i + 1)) := by
        rcases Nat.lt_or_ge (i + 1) (tokStr p).length with hl | hl
        · rw [tok_drop_cons hl, digits_cons_nd (digit?_none hdc)]
        · rw [List.drop_eq_nil_of_le hl, digits_nil']
      exact hD (x * 10 + d) (i + 1) (hstep.trans hend) (by omega) hi1 hdc _ h12 (fun _ => rfl)
        (fun b j hj => ag b j hj) (fun _ => rfl) e28' e9' e8' e10' hxd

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

theorem addr_pred (A : BitVec 64) (j : Nat) :
    A + BitVec.ofNat 64 (j + 1) + 0xffffffffffffffff#64 = A + BitVec.ofNat 64 j := by
  rw [BitVec.add_assoc]
  have : BitVec.ofNat 64 (j + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 j := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [this]

/-- The state at the head of the tag-length loop (`0x10019fc`). -/
structure THead (p : DrvArgs) (s₀ X : Bool → State) (R : BitVec 64 → Prop) (i x : Nat) : Prop where
  inv : CallInv p s₀ X R
  pc : ∀ b, (X b).pc = BitVec.ofNat 64 (0x1001000 + 0x9fc)
  mem : ∀ b j, j ≤ (tokStr p).length →
    (X b).mem.read8 (tokAddr p + BitVec.ofNat 64 j) = tb p j ∧
    (X b).mem.canRead (tokAddr p + BitVec.ofNat 64 j) 1 = true
  dig : isDig (tb p i)
  ilt : i < (tokStr p).length
  xle : x ≤ maxLen
  x26 : ∀ b, (X b).regs.read 26#5 = BitVec.ofNat 64 x
  x9 : ∀ b, (X b).regs.read 9#5 = zb8 (tb p i)
  x8 : ∀ b, (X b).regs.read 8#5 = tokAddr p + BitVec.ofNat 64 (i + 2)
  x21 : ∀ b, (X b).regs.read 21#5 = 0x10000000000#64
  x22 : ∀ b, (X b).regs.read 22#5 = 0x199999999999999a#64
  x20 : ∀ b, (X b).regs.read 20#5 = 10#64

/-- The tag-length loop: overflow to `0x1002948`, or the end of the digits at `0x1001a28`. -/
theorem t_loop {p : DrvArgs} {s₀ : Bool → State} {R : BitVec 64 → Prop} (htl : TokLike St) :
    ∀ (n i x : Nat) (X : Bool → State), (tokStr p).length - i ≤ n → THead p s₀ X R i x →
    (∀ Y : Bool → State, CallInv p s₀ Y R →
      (∀ b, (Y b).pc = 0x1002948#64) → TReach k St Y Q) →
    (∀ x' j, digits maxLen x true ((tokStr p).drop i) = some (x', true, (tokStr p).drop j) →
      i < j → j ≤ (tokStr p).length → ¬ isDig (tb p j) →
      ∀ Y : Bool → State, CallInv p s₀ Y R →
      (∀ b, (Y b).pc = BitVec.ofNat 64 (0x1001000 + 0xa28)) →
      Agree [8#5, 9#5, 10#5, 26#5] X Y →
      (∀ b, (Y b).mem = (X b).mem) →
      (∀ b, (Y b).regs.read 26#5 = BitVec.ofNat 64 x') →
      (∀ b, (Y b).regs.read 9#5 = zb8 (tb p j)) →
      (∀ b, (Y b).regs.read 8#5 = tokAddr p + BitVec.ofNat 64 (j + 2)) →
      x' ≤ maxLen → TReach k St Y Q) →
    TReach k St X Q := by
  intro n
  induction n with
  | zero => intro i x X hn hX; exact absurd hX.ilt (by omega)
  | succ n ih =>
  intro i x X hn hX hF hD
  have hdig := hX.dig
  have hd9 : (tb p i).toNat - 48 ≤ 9 := by unfold isDig at hdig; omega
  have hdg : digit? (tb p i) = some ((tb p i).toNat - 48) := digit?_of hdig
  have hxle : x ≤ 0x10000000000 := by have := hX.xle; rw [maxLen_eq] at this; exact this
  generalize hd : (tb p i).toNat - 48 = d at hd9 hdg
  have hdrop := tok_drop_cons hX.ilt
  have pX : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (X false).regs.read i = (X true).regs.read i :=
    fun i hi => hX.inv.low.1 i (by simpa [drvSec] using hi)
  -- and w10, w9, #0xf
  let R1 : Bool → RegFile := fun b => (X b).regs.write 10#5 (BitVec.ofNat 64 d)
  have pR1 := pubw_any (R := fun b => (X b).regs) pX 10#5 (BitVec.ofNat 64 d)
  refine cstep htl 0x9fc (.logicalImm .W32 .AND (.gpr 10#5) (.gpr 9#5) 0x0000000f0000000f#64) R1
    (BitVec.ofNat 64 (0x1001000 + (0x9fc + 4))) (fun b => (X b).pstate) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) hX.inv hX.pc
    (fun b => by
      rw [exec_andwI _ _ _ _ rfl rfl, hX.x9 b, b_and _ hdig, hd, hX.pc b, pc_add4 _ 0x9fc rfl]) pR1 ?_
  intro h1
  -- sub x9, x21, x10
  let R2 : Bool → RegFile := fun b => (R1 b).write 9#5 (0x10000000000#64 - BitVec.ofNat 64 d)
  have pR2 := pubw_any (R := R1) pR1 9#5 (0x10000000000#64 - BitVec.ofNat 64 d)
  refine cstep htl 0xa00 (.addSubShift .W64 .SUB (.gpr 9#5) (.gpr 21#5) (.gpr 10#5) .LSL 0) R2
    (BitVec.ofNat 64 (0x1001000 + (0xa00 + 4))) (fun b => (X b).pstate) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) h1 (fun _ => rfl)
    (fun b => by
      rw [exec_subr _ _ _ _ rfl rfl rfl, pc_add4 _ 0xa00 rfl]
      have e21 : (R1 b).read 21#5 = 0x10000000000#64 := by
        simp only [R1]; rw [rwn _ _ (by decide)]; exact hX.x21 b
      have e10 : (R1 b).read 10#5 = BitVec.ofNat 64 d := rws _ _ _
      dsimp only
      rw [e21, e10]) pR2 ?_
  intro h2
  -- umulh x9, x9, x22
  let q : Nat := (0x10000000000 - d) / 10
  let R3 : Bool → RegFile := fun b => (R2 b).write 9#5 (BitVec.ofNat 64 q)
  have pR3 := pubw_any (R := R2) pR2 9#5 (BitVec.ofNat 64 q)
  refine cstep htl 0xa04 (.dataProc3 .W64 .UMULH (.gpr 9#5) (.gpr 9#5) (.gpr 22#5) .xzr) R3
    (BitVec.ofNat 64 (0x1001000 + (0xa04 + 4))) (fun b => (X b).pstate) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) h2 (fun _ => rfl)
    (fun b => by
      rw [exec_umulh _ _ _ _ rfl rfl rfl, pc_add4 _ 0xa04 rfl]
      have e9 : (R2 b).read 9#5 = 0x10000000000#64 - BitVec.ofNat 64 d := rws _ _ _
      have e22 : (R2 b).read 22#5 = 0x199999999999999a#64 := by
        simp only [R2, R1]; rw [rwn _ _ (by decide), rwn _ _ (by decide)]; exact hX.x22 b
      dsimp only
      rw [e9, e22]
      have : BitVec.ofNat 64 ((0x10000000000#64 - BitVec.ofNat 64 d).toNat *
          (0x199999999999999a#64 : BitVec 64).toNat / 2 ^ 64) = BitVec.ofNat 64 q := by
        apply BitVec.eq_of_toNat_eq
        rw [sf_umulh d hd9, ofNat_toNat_lt (by omega)]
      rw [this]) pR3 ?_
  intro h3
  -- cmp x26, x9
  refine cstep htl 0xa08 (.addSubShift .W64 .SUBS .xzr (.gpr 26#5) (.gpr 9#5) .LSL 0) R3
    (BitVec.ofNat 64 (0x1001000 + (0xa08 + 4))) (fun _ => cmp64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 q))
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h3 (fun _ => rfl)
    (fun b => by
      rw [exec_cmpx _ _ _ rfl rfl, pc_add4 _ 0xa08 rfl]
      have e26 : (R3 b).read 26#5 = BitVec.ofNat 64 x := by
        simp only [R3, R2, R1]
        rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]; exact hX.x26 b
      have e9 : (R3 b).read 9#5 = BitVec.ofNat 64 q := rws _ _ _
      dsimp only
      rw [e26, e9]) pR3 ?_
  intro h4
  have hcond : ConditionHolds .HI (cmp64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 q)) =
      decide (x * 10 + d > maxLen) := by
    rw [cond_hi', ofNat_toNat_lt (by omega), ofNat_toNat_lt (by omega), maxLen_eq]
    exact decide_eq_decide.mpr (by omega)
  by_cases hov : x * 10 + d > maxLen
  · refine cstep htl 0xa0c (.bCond .HI 0x0000000000000f3c#64) R3 0x1002948#64
      (fun _ => cmp64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 q)) rfl (by decide) (by decide) (by simp)
      rfl (fun _ _ => rfl) (by decide) h4 (fun _ => rfl)
      (fun b => by
        rw [exec_bcond]; dsimp only
        rw [hcond, decide_eq_true hov, if_pos rfl]; rfl) pR3 ?_
    intro h5
    exact hF _ h5 (fun _ => rfl)
  · refine cstep htl 0xa0c (.bCond .HI 0x0000000000000f3c#64) R3 (BitVec.ofNat 64 (0x1001000 + 0xa10))
      (fun _ => cmp64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 q)) rfl (by decide) (by decide) (by simp)
      rfl (fun _ _ => rfl) (by decide) h4 (fun _ => rfl)
      (fun b => by
        rw [exec_bcond]; dsimp only
        rw [hcond, decide_eq_false hov]
        simp only [Bool.false_eq_true, if_false]
        rw [show BitVec.ofNat 64 (0x1001000 + (0xa08 + 4)) + 4#64 = BitVec.ofNat 64 (0x1001000 + 0xa10) by decide]) pR3 ?_
    intro h5
    have hxd : x * 10 + d ≤ maxLen := by omega
    have hxd' : x * 10 + d < 2 ^ 64 := by rw [maxLen_eq] at hxd; omega
    -- madd x26, x26, x20, x10
    let R6 : Bool → RegFile := fun b => (R3 b).write 26#5 (BitVec.ofNat 64 (x * 10 + d))
    have pR6 := pubw_any (R := R3) pR3 26#5 (BitVec.ofNat 64 (x * 10 + d))
    refine cstep htl 0xa10 (.dataProc3 .W64 .MADD (.gpr 26#5) (.gpr 26#5) (.gpr 20#5) (.gpr 10#5)) R6
      (BitVec.ofNat 64 (0x1001000 + (0xa10 + 4))) (fun _ => cmp64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 q))
      rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h5 (fun _ => rfl)
      (fun b => by
        rw [exec_madd' _ _ _ _ _ rfl rfl rfl rfl, pc_add4 _ 0xa10 rfl]
        have e10 : (R3 b).read 10#5 = BitVec.ofNat 64 d := by
          simp only [R3, R2, R1]; rw [rwn _ _ (by decide), rwn _ _ (by decide), rws]
        have e26 : (R3 b).read 26#5 = BitVec.ofNat 64 x := by
          simp only [R3, R2, R1]; rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]
          exact hX.x26 b
        have e20 : (R3 b).read 20#5 = 10#64 := by
          simp only [R3, R2, R1]; rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]
          exact hX.x20 b
        dsimp only
        rw [e10, e26, e20, madd_val x d hxd']) pR6 ?_
    intro h6
    -- ldurb w9, [x8, #-1]
    have hi1 : i + 1 ≤ (tokStr p).length := hX.ilt
    let c := tb p (i + 1)
    have e8 : ∀ b, (R6 b).read 8#5 = tokAddr p + BitVec.ofNat 64 (i + 2) := fun b => by
      simp only [R6, R3, R2, R1]
      rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]
      exact hX.x8 b
    refine cldr htl 0xa14 .W32 .B8 9#5 (.UnscaledOffset (.gpr 8#5) 0xffffffffffffffff#64)
      (tokAddr p + BitVec.ofNat 64 (i + 1)) (zb8 c) rfl
      (by decide) (by decide) rfl (by decide) (by decide) h6 (fun _ => rfl)
      (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
      (fun b => by
        simp only [evalAddrMode, CpuState.readReg64, show ((8#5 : BitVec 5) == 31#5) = false from rfl,
          Bool.false_eq_true, if_false]
        show ((R6 b).read 8#5 + 0xffffffffffffffff#64, none) = _
        rw [e8 b, addr_pred])
      (fun b => (hX.mem b (i + 1) hi1).2)
      (fun b => by
        simp only [ldVal, Mem.readSized]; rw [(hX.mem b (i + 1) hi1).1]; exact zx_ldb _) ?_
    intro h7
    let R7 : Bool → RegFile := fun b => (R6 b).write 9#5 (zb8 c)
    have pR7 := pubw_any (R := R6) pR6 9#5 (zb8 c)
    -- add x8, x8, #1
    let R8 : Bool → RegFile := fun b => (R7 b).write 8#5 (tokAddr p + BitVec.ofNat 64 (i + 1 + 2))
    have pR8 := pubw_any (R := R7) pR7 8#5 (tokAddr p + BitVec.ofNat 64 (i + 1 + 2))
    refine cstep htl 0xa18 (.addSubImm .W64 .ADD (.gpr 8#5) (.gpr 8#5) 0x001#12 false) R8
      (BitVec.ofNat 64 (0x1001000 + (0xa18 + 4))) (fun _ => cmp64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 q))
      rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h7 (fun _ => rfl)
      (fun b => by
        rw [exec_addi _ _ _ _ rfl rfl, pc_add4 _ 0xa18 rfl]
        have e8' : (R7 b).read 8#5 = tokAddr p + BitVec.ofNat 64 (i + 2) := by
          simp only [R7]; rw [rwn _ _ (by decide)]; exact e8 b
        dsimp only
        rw [e8', show ((0x001#12 : BitVec 12).zeroExtend 64) = 1#64 by decide, addr_succ,
          show i + 2 + 1 = i + 1 + 2 by omega]) pR8 ?_
    intro h8
    -- sub w10, w9, #0x30
    let R9 : Bool → RegFile := fun b => (R8 b).write 10#5 (subwI (zb8 c) 0x30#12)
    have pR9 := pubw_any (R := R8) pR8 10#5 (subwI (zb8 c) 0x30#12)
    refine cstep htl 0xa1c (.addSubImm .W32 .SUB (.gpr 10#5) (.gpr 9#5) 0x30#12 false) R9
      (BitVec.ofNat 64 (0x1001000 + (0xa1c + 4))) (fun _ => cmp64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 q))
      rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h8 (fun _ => rfl)
      (fun b => by
        rw [exec_subwI _ _ _ _ rfl rfl, pc_add4 _ 0xa1c rfl]
        have e9 : (R8 b).read 9#5 = zb8 c := by simp only [R8, R7]; rw [rwn _ _ (by decide), rws]
        dsimp only
        rw [e9]) pR9 ?_
    intro h9
    -- cmp w10, #10
    refine cstep htl 0xa20 (.addSubImm .W32 .SUBS .xzr (.gpr 10#5) 0xa#12 false) R9
      (BitVec.ofNat 64 (0x1001000 + (0xa20 + 4))) (fun _ => flagsWI .SUBS (subwI (zb8 c) 0x30#12) 0xa#12)
      rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h9 (fun _ => rfl)
      (fun b => by
        rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl, pc_add4 _ 0xa20 rfl]
        have e10 : (R9 b).read 10#5 = subwI (zb8 c) 0x30#12 := rws _ _ _
        dsimp only
        rw [e10]) pR9 ?_
    intro h10
    have ag : ∀ b (j : BitVec 5), j ∉ [8#5, 9#5, 10#5, 26#5] →
        (R9 b).read j = (X b).regs.read j := by
      intro b j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
      obtain ⟨n8, n9, n10, n26⟩ := hj
      simp only [R9, R8, R7, R6, R3, R2, R1]
      rw [rwn _ _ n10, rwn _ _ n8, rwn _ _ n9, rwn _ _ n26, rwn _ _ n9, rwn _ _ n9, rwn _ _ n10]
    have e26' : ∀ b, (R9 b).read 26#5 = BitVec.ofNat 64 (x * 10 + d) := fun b => by
      simp only [R9, R8, R7, R6]
      rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rws]
    have e9' : ∀ b, (R9 b).read 9#5 = zb8 c := fun b => by
      simp only [R9, R8, R7]
      rw [rwn _ _ (by decide), rwn _ _ (by decide), rws]
    have e8' : ∀ b, (R9 b).read 8#5 = tokAddr p + BitVec.ofNat 64 (i + 1 + 2) := fun b => by
      simp only [R9, R8]
      rw [rwn _ _ (by decide), rws]
    have hstep : digits maxLen x true ((tokStr p).drop i) =
        digits maxLen (x * 10 + d) true ((tokStr p).drop (i + 1)) := by
      rw [hdrop, digits_cons_dig hdg hov]
    by_cases hdc : isDig c
    · refine cstep htl 0xa24 (.bCond .CC 0xffffffffffffffd8#64) R9 (BitVec.ofNat 64 (0x1001000 + 0x9fc))
        (fun _ => flagsWI .SUBS (subwI (zb8 c) 0x30#12) 0xa#12) rfl (by decide) (by decide) (by simp)
        rfl (fun _ _ => rfl) (by decide) h10 (fun _ => rfl)
        (fun b => by
          rw [exec_bcond]; dsimp only
          rw [b_cc, decide_eq_true hdc, if_pos rfl,
            show BitVec.ofNat 64 (0x1001000 + (0xa20 + 4)) + 0xffffffffffffffd8#64 = BitVec.ofNat 64 (0x1001000 + 0x9fc) by decide]) pR9 ?_
      intro h11
      have hlt : i + 1 < (tokStr p).length := tb_lt_of_nz hi1 (isDig_nz hdc)
      refine ih (i + 1) (x * 10 + d) _ (by omega)
        ⟨h11, fun _ => rfl, fun b j hj => hX.mem b j hj, hdc, hlt, hxd, e26', e9', e8',
          fun b => by
            show (R9 b).read 21#5 = _
            rw [ag b 21#5 (by decide)]; exact hX.x21 b,
          fun b => by
            show (R9 b).read 22#5 = _
            rw [ag b 22#5 (by decide)]; exact hX.x22 b,
          fun b => by
            show (R9 b).read 20#5 = _
            rw [ag b 20#5 (by decide)]; exact hX.x20 b⟩
        hF
        (fun x' j hr hij hjl hnd Y hY hpY agY hmY => hD x' j (hstep.trans hr) (by omega) hjl hnd Y hY hpY
          (agree_trans (fun b j hj => ag b j hj) agY) hmY)
    · refine cstep htl 0xa24 (.bCond .CC 0xffffffffffffffd8#64) R9 (BitVec.ofNat 64 (0x1001000 + 0xa28))
        (fun _ => flagsWI .SUBS (subwI (zb8 c) 0x30#12) 0xa#12) rfl (by decide) (by decide) (by simp)
        rfl (fun _ _ => rfl) (by decide) h10 (fun _ => rfl)
        (fun b => by
          rw [exec_bcond]; dsimp only
          rw [b_cc, decide_eq_false hdc]
          simp only [Bool.false_eq_true, if_false]
          rw [show BitVec.ofNat 64 (0x1001000 + (0xa20 + 4)) + 4#64 = BitVec.ofNat 64 (0x1001000 + 0xa28) by decide]) pR9 ?_
      intro h11
      have hend : digits maxLen (x * 10 + d) true ((tokStr p).drop (i + 1)) =
          some (x * 10 + d, true, (tokStr p).drop (i + 1)) := by
        rcases Nat.lt_or_ge (i + 1) (tokStr p).length with hl | hl
        · rw [tok_drop_cons hl, digits_cons_nd (digit?_none hdc)]
        · rw [List.drop_eq_nil_of_le hl, digits_nil']
      exact hD (x * 10 + d) (i + 1) (hstep.trans hend) (by omega) hi1 hdc _ h11 (fun _ => rfl)
        (fun b j hj => ag b j hj) (fun _ => rfl) e26' e9' e8' hxd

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

theorem parse_new {t0 r : Bytes} (h : t0.takeWhile (· ≠ 0#8) = litNew ++ r) :
    parseTok t0 = parseMake (fun _ => .new) false (0x3a#8 :: r) := by
  have h' : t0.takeWhile (fun x => decide (x ≠ (0 : BitVec 8))) = litNew ++ r := h
  unfold parseTok
  rw [h']
  rfl

theorem parse_init {t0 r : Bytes} (h : t0.takeWhile (· ≠ 0#8) = litInit ++ r) :
    parseTok t0 = parseMake (fun _ => .init) false (0x3a#8 :: r) := by
  have h' : t0.takeWhile (fun x => decide (x ≠ (0 : BitVec 8))) = litInit ++ r := h
  unfold parseTok
  rw [h']
  rfl

theorem parse_initd {t0 r : Bytes} (h : t0.takeWhile (· ≠ 0#8) = litInitd ++ r) :
    parseTok t0 = parseMake .initd true (0x3a#8 :: r) := by
  have h' : t0.takeWhile (fun x => decide (x ≠ (0 : BitVec 8))) = litInitd ++ r := h
  unfold parseTok
  rw [h']
  rfl

theorem ascii_colon : ascii ':' = 0x3a#8 := rfl
theorem ascii_s : ascii 's' = 0x73#8 := rfl
theorem ascii_o : ascii 'o' = 0x6f#8 := rfl

theorem digits_ft {max : Nat} {c : BitVec 8} {v : Bytes} (hc : isDig c) (hm : c.toNat - 48 ≤ max) :
    digits max 0 false (c :: v) = digits max 0 true (c :: v) := by
  have hdg := digit?_of hc
  have hle : ¬ 0 * 10 + (c.toNat - 48) > max := by omega
  rw [digits_cons_dig hdg hle, digits_cons_dig hdg hle]

/-- `num` from the machine's digit loop: a digit at `i`, `digits` to `j`, and a delimiter at `j`. -/
theorem num_of {p : DrvArgs} {i j x : Nat} (hd : isDig (tb p i)) (hi : i < (tokStr p).length)
    (h : digits maxLen 0 true ((tokStr p).drop i) = some (x, true, (tokStr p).drop j))
    (hj : j ≤ (tokStr p).length)
    (hdl : tb p j = 0#8 ∨ tb p j = 0x3a#8 ∨ tb p j = 0x2c#8) :
    num maxLen ((tokStr p).drop i) = some (x, (tokStr p).drop j) := by
  have hm : (tb p i).toNat - 48 ≤ maxLen := by rw [maxLen_eq]; unfold isDig at hd; omega
  unfold num
  rw [tok_drop_cons hi, digits_ft hd hm, ← tok_drop_cons hi, h]
  rcases Nat.lt_or_ge j (tokStr p).length with hl | hl
  · rw [tok_drop_cons hl]
    have hnz := tb_nz hl
    simp only
    rcases hdl with e | e | e
    · exact absurd e hnz
    · rw [if_pos (Or.inl (by rw [e]; rfl))]
    · rw [if_pos (Or.inr (by rw [e]; rfl))]
  · rw [List.drop_eq_nil_of_le hl]

theorem field_of {p : DrvArgs} {i x j : Nat} (hc : tb p i = 0x3a#8) (hi : i ≤ (tokStr p).length)
    (hn : num maxLen ((tokStr p).drop (i + 1)) = some (x, (tokStr p).drop j)) :
    field maxLen ((tokStr p).drop i) = some (x, (tokStr p).drop j) := by
  have hl : i < (tokStr p).length := tb_lt_of_nz hi (by rw [hc]; decide)
  rw [tok_drop_cons hl, hc]
  show (if (0x3a#8 : BitVec 8) = ascii ':' then num maxLen ((tokStr p).drop (i + 1)) else none) = _
  rw [if_pos (by rfl), hn]

/-- The machine's parse of `new:`/`init:`/`initd:` against the spec's `parseMake`. -/
theorem make_spec {p : DrvArgs} {m : Bool → Make} {isInitd : Bool} {o j1 j2 K T : Nat} {a : Aead}
    (hp : parseTok p.tok = parseMake m isInitd ((tokStr p).drop o))
    (h0 : tb p o = 0x3a#8) (ha : aeadOf (tb p (o + 1)) = some a) (h2 : tb p (o + 2) = 0x3a#8)
    (hd1 : isDig (tb p (o + 3)))
    (hK : digits maxLen 0 true ((tokStr p).drop (o + 3)) = some (K, true, (tokStr p).drop j1))
    (hj1 : tb p j1 = 0x3a#8) (hj1l : j1 ≤ (tokStr p).length)
    (hd2 : isDig (tb p (j1 + 1)))
    (hT : digits maxLen 0 true ((tokStr p).drop (j1 + 1)) = some (T, true, (tokStr p).drop j2))
    (hj2l : j2 ≤ (tokStr p).length)
    (htail : (isInitd = false ∧ tb p j2 = 0#8) ∨
      (isInitd = true ∧ tb p j2 = 0x3a#8 ∧ (tb p (j2 + 1) = 0x6f#8 ∨ tb p (j2 + 1) = 0x73#8) ∧
        tb p (j2 + 2) = 0#8)) :
    parseTok p.tok = some (.make (m (isInitd && decide (tb p (j2 + 1) = 0x73#8))) a K T) := by
  have hl3 : o + 3 < (tokStr p).length := tb_lt_of_nz (by
    rcases Nat.lt_or_ge (o + 3) (tokStr p).length with h | h
    · omega
    · exfalso; have := tb_len p
      have e : o + 3 = (tokStr p).length ∨ o + 3 > (tokStr p).length := by omega
      rcases e with e | e
      · rw [← e] at this; exact isDig_nz hd1 this
      · unfold tb at hd1
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)] at hd1
        unfold isDig at hd1; simp at hd1) (isDig_nz hd1)
  have hl0 : o < (tokStr p).length := by omega
  have hl1 : o + 1 < (tokStr p).length := by omega
  have hl2 : o + 2 < (tokStr p).length := by omega
  have hj1lt : j1 < (tokStr p).length := tb_lt_of_nz hj1l (by rw [hj1]; decide)
  have hd2l : j1 + 1 < (tokStr p).length := tb_lt_of_nz (by omega) (isDig_nz hd2)
  have fK : field maxLen ((tokStr p).drop (o + 2)) = some (K, (tokStr p).drop j1) :=
    field_of h2 (by omega) (num_of hd1 hl3 hK hj1l (Or.inr (Or.inl hj1)))
  have hT' : tb p j2 = 0#8 ∨ tb p j2 = 0x3a#8 ∨ tb p j2 = 0x2c#8 := by
    rcases htail with ⟨-, e⟩ | ⟨-, e, -⟩
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
  have fT : field maxLen ((tokStr p).drop j1) = some (T, (tokStr p).drop j2) :=
    field_of hj1 hj1l (num_of hd2 hd2l hT hj2l hT')
  rw [hp, tok_drop_cons hl0, tok_drop_cons hl1, h0]
  unfold parseMake
  simp only [ascii_colon, if_pos, ha, Option.map_some]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [fK]
  simp only [Option.bind_some]
  rw [fT]
  simp only [Option.bind_some]
  rcases htail with ⟨hI, e⟩ | ⟨hI, e, hds, e2⟩
  · subst hI
    have : (tokStr p).drop j2 = [] := by
      rcases Nat.lt_or_ge j2 (tokStr p).length with h | h
      · exact absurd e (tb_nz h)
      · exact List.drop_eq_nil_of_le h
    rw [this]
    simp
  · subst hI
    have hj2lt : j2 < (tokStr p).length := tb_lt_of_nz hj2l (by rw [e]; decide)
    have hj21 : j2 + 1 < (tokStr p).length :=
      tb_lt_of_nz (by omega) (by rcases hds with h | h <;> rw [h] <;> decide)
    have hj22 : (tokStr p).drop (j2 + 2) = [] := by
      rcases Nat.lt_or_ge (j2 + 2) (tokStr p).length with h | h
      · exact absurd e2 (tb_nz h)
      · exact List.drop_eq_nil_of_le h
    rw [tok_drop_cons hj2lt, tok_drop_cons hj21, hj22, e]
    rcases hds with h | h
    · rw [h]; simp [ascii_colon, ascii_o, ascii_s]
    · rw [h]; simp [ascii_colon, ascii_o, ascii_s]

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

theorem exec_csinc64 (s : State) (d n m : BitVec 5) (c : CondCode) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.condSelect .W64 .CSINC (.gpr d) (.gpr n) (.gpr m) c) s
      = { s with regs := s.regs.write d (if ConditionHolds c s.pstate then s.regs.read n else s.regs.read m + 1#64), pc := s.pc + 4#64 } := by
  by_cases hc : ConditionHolds c s.pstate = true <;>
  simp [execInstPure, execCondSelect, CpuState.readReg, CpuState.readReg64, CpuState.writeReg,
    CpuState.writeReg64, CpuState.advancePC, hd, hn, hm, hc]

theorem exec_csel64 (s : State) (d n m : BitVec 5) (c : CondCode) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.condSelect .W64 .CSEL (.gpr d) (.gpr n) (.gpr m) c) s
      = { s with regs := s.regs.write d (if ConditionHolds c s.pstate then s.regs.read n else s.regs.read m), pc := s.pc + 4#64 } := by
  by_cases hc : ConditionHolds c s.pstate = true <;>
  simp [execInstPure, execCondSelect, CpuState.readReg, CpuState.readReg64, CpuState.writeReg,
    CpuState.writeReg64, CpuState.advancePC, hd, hn, hm, hc]

/-- `csinc wd, wn, wn, c` with `xn = 1`: `1` or `2`. -/
theorem exec_csinc32_one (s : State) (d n : BitVec 5) (c : CondCode) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (h1 : s.regs.read n = 1#64) :
    execInstPure (.condSelect .W32 .CSINC (.gpr d) (.gpr n) (.gpr n) c) s
      = { s with regs := s.regs.write d (if ConditionHolds c s.pstate then 1#64 else 2#64), pc := s.pc + 4#64 } := by
  by_cases hc : ConditionHolds c s.pstate = true <;>
  simp [execInstPure, execCondSelect, CpuState.readReg, CpuState.readReg32, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg32, CpuState.writeReg64, CpuState.advancePC, hd, hn, hc, h1] <;> rfl

/-- `cset`-like `csinc wd, wzr, wzr, c`: `0` if `c`, else `1`. -/
theorem exec_csinczz (s : State) (d : BitVec 5) (c : CondCode) (hd : (d == 31#5) = false) :
    execInstPure (.condSelect .W32 .CSINC (.gpr d) .xzr .xzr c) s
      = { s with regs := s.regs.write d (if ConditionHolds c s.pstate then 0#64 else 1#64), pc := s.pc + 4#64 } := by
  by_cases hc : ConditionHolds c s.pstate = true <;>
  simp [execInstPure, execCondSelect, CpuState.readReg, CpuState.readReg32, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg32, CpuState.writeReg64, CpuState.advancePC, hd, hc] <;> rfl

theorem b_ne6e : ∀ c : BitVec 8, ConditionHolds .NE (flagsWI .SUBS (zb8 c) 0x6e#12) = decide (c ≠ 0x6e#8) :=
  byte_all (by decide +kernel)
theorem b_ne64 : ∀ c : BitVec 8, ConditionHolds .NE (flagsWI .SUBS (zb8 c) 0x64#12) = decide (c ≠ 0x64#8) :=
  byte_all (by decide +kernel)
theorem b_ne3a : ∀ c : BitVec 8, ConditionHolds .NE (flagsWI .SUBS (zb8 c) 0x3a#12) = decide (c ≠ 0x3a#8) :=
  byte_all (by decide +kernel)
theorem b_eq78 : ∀ c : BitVec 8, ConditionHolds .EQ (flagsWI .SUBS (zb8 c) 0x78#12) = decide (c = 0x78#8) :=
  byte_all (by decide +kernel)
theorem b_ne63 : ∀ c : BitVec 8, ConditionHolds .NE (flagsWI .SUBS (zb8 c) 0x63#12) = decide (c ≠ 0x63#8) :=
  byte_all (by decide +kernel)
theorem b_hi3a' : ∀ c : BitVec 8, ConditionHolds .HI (flagsWI .SUBS (zb8 c) 0x3a#12) = decide (58 < c.toNat) :=
  byte_all (by decide +kernel)
theorem b_eq73 : ∀ c : BitVec 8, ConditionHolds .EQ (flagsWI .SUBS (zb8 c) 0x73#12) = decide (c = 0x73#8) :=
  byte_all (by decide +kernel)
theorem b_ne73 : ∀ c : BitVec 8, ConditionHolds .NE (flagsWI .SUBS (zb8 c) 0x73#12) = decide (c ≠ 0x73#8) :=
  byte_all (by decide +kernel)
theorem b_ne6f : ∀ c : BitVec 8, ConditionHolds .NE (flagsWI .SUBS (zb8 c) 0x6f#12) = decide (c ≠ 0x6f#8) :=
  byte_all (by decide +kernel)

/-- The kind (`0`, `1`, `2`) compared with an immediate. -/
theorem k_eq (kind : Nat) (hk : kind ≤ 2) (j : Nat) (hj : j ≤ 2) :
    ConditionHolds .EQ (flagsWI .SUBS (BitVec.ofNat 64 kind) (BitVec.ofNat 12 j)) = decide (kind = j) := by
  rcases (show kind = 0 ∨ kind = 1 ∨ kind = 2 by omega) with rfl | rfl | rfl <;>
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> decide

theorem k_ne (kind : Nat) (hk : kind ≤ 2) (j : Nat) (hj : j ≤ 2) :
    ConditionHolds .NE (flagsWI .SUBS (BitVec.ofNat 64 kind) (BitVec.ofNat 12 j)) = decide (kind ≠ j) := by
  rcases (show kind = 0 ∨ kind = 1 ∨ kind = 2 by omega) with rfl | rfl | rfl <;>
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> decide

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

/-- From `0x1001934` (`x19` = the kind) to `0x100194c` (`x23` = the kind + 3). -/
theorem parse_a2 {s₀ : Bool → State} {R : BitVec 64 → Prop} (htl : TokLike St)
    (V : Bool → State) (hV : CallInv p s₀ V R)
    (hpc : ∀ b, (V b).pc = BitVec.ofNat 64 (0x1001000 + 0x934))
    (kind : Nat) (hk : kind ≤ 2) (h19 : ∀ b, (V b).regs.read 19#5 = BitVec.ofNat 64 kind)
    (h : ∀ Y : Bool → State, CallInv p s₀ Y R → (∀ b, (Y b).pc = BitVec.ofNat 64 (0x1001000 + 0x94c)) →
      Agree [8#5, 9#5, 23#5] V Y →
      (∀ b, (Y b).regs.read 23#5 = BitVec.ofNat 64 (kind + 3)) → TReach k St Y Q) :
    TReach k St V Q := by
  have pV : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (V false).regs.read i = (V true).regs.read i :=
    fun i hi => hV.low.1 i (by simpa [drvSec] using hi)
  let f1 := flagsWI .SUBS (BitVec.ofNat 64 kind) 0x001#12
  refine cstep htl 0x934 (.addSubImm .W32 .SUBS .xzr (.gpr 19#5) 0x001#12 false) (fun b => (V b).regs)
    (BitVec.ofNat 64 (0x1001000 + (0x934 + 4))) (fun _ => f1) rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (by decide) hV hpc
    (fun b => by rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl, h19 b, hpc b, pc_add4 _ 0x934 rfl]) pV ?_
  intro h1
  let R2 : Bool → RegFile := fun b => (V b).regs.write 8#5 4#64
  have pR2 := pubw_any (R := fun b => (V b).regs) pV 8#5 4#64
  refine cstep htl 0x938 (.moveWide .W32 .MOVZ (.gpr 8#5) 0x0004#16 0) R2
    (BitVec.ofNat 64 (0x1001000 + (0x938 + 4))) (fun _ => f1) rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (by decide) h1 (fun _ => rfl)
    (fun b => by
      rw [exec_movz32 _ _ _ rfl, pc_add4 _ 0x938 rfl,
        show (0x0004#16 : BitVec 16).zeroExtend 64 = 4#64 by decide]) pR2 ?_
  intro h2
  let R3 : Bool → RegFile := fun b => (R2 b).write 9#5 3#64
  have pR3 := pubw_any (R := R2) pR2 9#5 3#64
  refine cstep htl 0x93c (.moveWide .W32 .MOVZ (.gpr 9#5) 0x0003#16 0) R3
    (BitVec.ofNat 64 (0x1001000 + (0x93c + 4))) (fun _ => f1) rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (by decide) h2 (fun _ => rfl)
    (fun b => by
      rw [exec_movz32 _ _ _ rfl, pc_add4 _ 0x93c rfl,
        show (0x0003#16 : BitVec 16).zeroExtend 64 = 3#64 by decide]) pR3 ?_
  intro h3
  let v8 : BitVec 64 := if kind = 1 then 4#64 else 5#64
  let R4 : Bool → RegFile := fun b => (R3 b).write 8#5 v8
  have pR4 := pubw_any (R := R3) pR3 8#5 v8
  refine cstep htl 0x940 (.condSelect .W64 .CSINC (.gpr 8#5) (.gpr 8#5) (.gpr 8#5) .EQ) R4
    (BitVec.ofNat 64 (0x1001000 + (0x940 + 4))) (fun _ => f1) rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (by decide) h3 (fun _ => rfl)
    (fun b => by
      rw [exec_csinc64 _ _ _ _ _ rfl rfl rfl, pc_add4 _ 0x940 rfl]
      have e8 : (R3 b).read 8#5 = 4#64 := by simp only [R3, R2]; rw [rwn _ _ (by decide), rws]
      dsimp only
      have hc1 : ConditionHolds .EQ f1 = decide (kind = 1) := k_eq kind hk 1 (by decide)
      rw [e8, hc1]
      rw [show (4#64 : BitVec 64) + 1#64 = 5#64 by decide]
      by_cases h1 : kind = 1
      · simp only [R4, v8, h1, decide_true, if_true]
      · simp only [R4, v8, h1, decide_false, Bool.false_eq_true, if_false]) pR4 ?_
  intro h4
  let f2 := flagsWI .SUBS (BitVec.ofNat 64 kind) 0x000#12
  refine cstep htl 0x944 (.addSubImm .W32 .SUBS .xzr (.gpr 19#5) 0x000#12 false) R4
    (BitVec.ofNat 64 (0x1001000 + (0x944 + 4))) (fun _ => f2) rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (by decide) h4 (fun _ => rfl)
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl, pc_add4 _ 0x944 rfl]
      have e19 : (R4 b).read 19#5 = BitVec.ofNat 64 kind := by
        simp only [R4, R3, R2]
        rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]; exact h19 b
      dsimp only
      rw [e19]) pR4 ?_
  intro h5
  let R6 : Bool → RegFile := fun b => (R4 b).write 23#5 (BitVec.ofNat 64 (kind + 3))
  have pR6 := pubw_any (R := R4) pR4 23#5 (BitVec.ofNat 64 (kind + 3))
  refine cstep htl 0x948 (.condSelect .W64 .CSEL (.gpr 23#5) (.gpr 9#5) (.gpr 8#5) .EQ) R6
    (BitVec.ofNat 64 (0x1001000 + (0x948 + 4))) (fun _ => f2) rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (by decide) h5 (fun _ => rfl)
    (fun b => by
      rw [exec_csel64 _ _ _ _ _ rfl rfl rfl, pc_add4 _ 0x948 rfl]
      have e8 : (R4 b).read 8#5 = v8 := rws _ _ _
      have e9 : (R4 b).read 9#5 = 3#64 := by simp only [R4, R3]; rw [rwn _ _ (by decide), rws]
      dsimp only
      have hc2 : ConditionHolds .EQ f2 = decide (kind = 0) := k_eq kind hk 0 (by decide)
      rw [e8, e9, hc2]
      rcases (show kind = 0 ∨ kind = 1 ∨ kind = 2 by omega) with rfl | rfl | rfl <;> rfl) pR6 ?_
  intro h6
  refine h _ h6 (fun _ => rfl) (fun b j hj => ?_) (fun b => rws _ _ _)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
  obtain ⟨n8, n9, n23⟩ := hj
  show (R6 b).read j = _
  simp only [R6, R4, R3, R2]
  rw [rwn _ _ n23, rwn _ _ n8, rwn _ _ n9, rwn _ _ n8]

/-- From `0x100190c` to `0x100194c`: the kind in `x19`, the keyword's end `kind + 3` in `x23`, the
loop index in `x26`. -/
theorem parse_a {s : Bool → State} (he : TokEntry H E C env p s) (htl : TokLike St)
    (V : Bool → State) (hV : CallInv p s V (tagR p)) (hpc : ∀ b, (V b).pc = 0x100190c#64)
    (h27 : ∀ b, (V b).regs.read 27#5 = tokAddr p)
    (i24 : BitVec 64) (h24 : ∀ b, (V b).regs.read 24#5 = i24)
    (kind : Nat) (hk : kind = if tb p 0 = 0x6e#8 then 0 else if tb p 4 = 0x64#8 then 2 else 1)
    (h4 : tb p 0 ≠ 0x6e#8 → 4 ≤ (tokStr p).length)
    (h : ∀ Y : Bool → State, CallInv p s Y (tagR p) →
      (∀ b, (Y b).pc = BitVec.ofNat 64 (0x1001000 + 0x94c)) →
      Agree [8#5, 9#5, 19#5, 23#5, 26#5] V Y →
      (∀ b, (Y b).regs.read 19#5 = BitVec.ofNat 64 kind) →
      (∀ b, (Y b).regs.read 23#5 = BitVec.ofNat 64 (kind + 3)) →
      (∀ b, (Y b).regs.read 26#5 = i24) → TReach k St Y Q) :
    TReach k St V Q := by
  have pV : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (V false).regs.read i = (V true).regs.read i :=
    fun i hi => hV.low.1 i (by simpa [drvSec] using hi)
  have hk2 : kind ≤ 2 := by rw [hk]; split <;> (try split) <;> omega
  let T := tokAddr p
  let c0 := tb p 0
  -- ldrb w8, [x27]
  refine cldr htl 0x90c .W32 .B8 8#5 (.Offset (.gpr 27#5) 0#64) (T + BitVec.ofNat 64 0) (zb8 c0) rfl
    (by decide) (by decide) rfl (by decide) (by decide) hV (fun b => by rw [hpc b])
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((27#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      rw [h27 b])
    (fun b => (tok_mem he hV b 0 (by omega)).2)
    (fun b => by
      simp only [ldVal, Mem.readSized]; rw [(tok_mem he hV b 0 (by omega)).1]; exact zx_ldb _) ?_
  intro h1
  let R1 : Bool → RegFile := fun b => (V b).regs.write 8#5 (zb8 c0)
  have pR1 := pubw_any (R := fun b => (V b).regs) pV 8#5 (zb8 c0)
  -- mov x26, x24
  let R2 : Bool → RegFile := fun b => (R1 b).write 26#5 i24
  have pR2 := pubw_any (R := R1) pR1 26#5 i24
  refine cstep htl 0x910 (.logicalShift .W64 .ORR (.gpr 26#5) .xzr (.gpr 24#5) .LSL 0) R2
    (BitVec.ofNat 64 (0x1001000 + (0x910 + 4))) (fun b => (V b).pstate) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) h1 (fun _ => rfl)
    (fun b => by
      rw [exec_movx _ _ _ rfl rfl, pc_add4 _ 0x910 rfl]
      have e24 : (R1 b).read 24#5 = i24 := by simp only [R1]; rw [rwn _ _ (by decide)]; exact h24 b
      dsimp only
      rw [e24]) pR2 ?_
  intro h2
  -- cmp w8, #'n'
  let fn := flagsWI .SUBS (zb8 c0) 0x06e#12
  refine cstep htl 0x914 (.addSubImm .W32 .SUBS .xzr (.gpr 8#5) 0x06e#12 false) R2
    (BitVec.ofNat 64 (0x1001000 + (0x914 + 4))) (fun _ => fn) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) h2 (fun _ => rfl)
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl, pc_add4 _ 0x914 rfl]
      have e8 : (R2 b).read 8#5 = zb8 c0 := by simp only [R2, R1]; rw [rwn _ _ (by decide), rws]
      dsimp only
      rw [e8]) pR2 ?_
  intro h3
  have hne : ConditionHolds .NE fn = decide (c0 ≠ 0x6e#8) := b_ne6e c0
  have ag2 : ∀ b (j : BitVec 5), j ≠ 8#5 → j ≠ 26#5 → (R2 b).read j = (V b).regs.read j := by
    intro b j n8 n26; simp only [R2, R1]; rw [rwn _ _ n26, rwn _ _ n8]
  by_cases hc0 : c0 = 0x6e#8
  · -- new: kind 0
    have hk0 : kind = 0 := by rw [hk]; simp only [c0] at hc0; simp [hc0]
    refine cstep htl 0x918 (.bCond .NE 0x000000000000000c#64) R2 (BitVec.ofNat 64 (0x1001000 + 0x91c))
      (fun _ => fn) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h3 (fun _ => rfl)
      (fun b => by
        rw [exec_bcond]; dsimp only
        rw [hne, decide_eq_false (fun h => h hc0)]
        simp only [Bool.false_eq_true, if_false]
        rw [pc_add4 _ 0x918 rfl]) pR2 ?_
    intro h4
    let R5 : Bool → RegFile := fun b => (R2 b).write 19#5 0#64
    have pR5 := pubw_any (R := R2) pR2 19#5 0#64
    refine cstep htl 0x91c (.logicalShift .W32 .ORR (.gpr 19#5) .xzr .xzr .LSL 0) R5
      (BitVec.ofNat 64 (0x1001000 + (0x91c + 4))) (fun _ => fn) rfl (by decide) (by decide)
      (by simp) rfl (fun _ _ => rfl) (by decide) h4 (fun _ => rfl)
      (fun b => by rw [Q786.exec_movwzr _ _ rfl, pc_add4 _ 0x91c rfl]) pR5 ?_
    intro h5
    refine cstep htl 0x920 (.b 0x0000000000000014#64) R5 (BitVec.ofNat 64 (0x1001000 + 0x934))
      (fun _ => fn) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h5 (fun _ => rfl)
      (fun b => by rw [Q786.exec_b]; rfl) pR5 ?_
    intro h6
    refine parse_a2 htl _ h6 (fun _ => rfl) kind hk2 (fun b => by
        show (R5 b).read 19#5 = _; rw [rws, hk0]) ?_
    intro Y hY hpY agY h23
    refine h Y hY hpY (fun b j hj => ?_) (fun b => ?_) h23 (fun b => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
      obtain ⟨n8, n9, n19, n23, n26⟩ := hj
      rw [agY b j (by simp [n8, n9, n23])]
      show (R5 b).read j = _
      simp only [R5]; rw [rwn _ _ n19]; exact ag2 b j n8 n26
    · rw [agY b 19#5 (by decide)]; show (R5 b).read 19#5 = _; rw [rws, hk0]
    · rw [agY b 26#5 (by decide)]; show (R5 b).read 26#5 = _
      simp only [R5, R2]; rw [rwn _ _ (by decide), rws]
  · -- init/initd: t[4]
    have hl4 := h4 hc0
    let c4 := tb p 4
    refine cstep htl 0x918 (.bCond .NE 0x000000000000000c#64) R2 (BitVec.ofNat 64 (0x1001000 + 0x924))
      (fun _ => fn) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h3 (fun _ => rfl)
      (fun b => by
        rw [exec_bcond]; dsimp only
        rw [hne, decide_eq_true hc0, if_pos rfl]; rfl) pR2 ?_
    intro h4'
    refine cldr htl 0x924 .W32 .B8 8#5 (.Offset (.gpr 27#5) 4#64) (T + BitVec.ofNat 64 4) (zb8 c4) rfl
      (by decide) (by decide) rfl (by decide) (by decide) h4' (fun _ => rfl)
      (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
      (fun b => by
        simp only [evalAddrMode, CpuState.readReg64, show ((27#5 : BitVec 5) == 31#5) = false from rfl,
          Bool.false_eq_true, if_false]
        show ((R2 b).read 27#5 + 4#64, none) = _
        rw [ag2 b 27#5 (by decide) (by decide), h27 b])
      (fun b => (tok_mem he h4' b 4 hl4).2)
      (fun b => by
        simp only [ldVal, Mem.readSized]; rw [(tok_mem he h4' b 4 hl4).1]; exact zx_ldb _) ?_
    intro h5
    let R5 : Bool → RegFile := fun b => (R2 b).write 8#5 (zb8 c4)
    have pR5 := pubw_any (R := R2) pR2 8#5 (zb8 c4)
    let fd := flagsWI .SUBS (zb8 c4) 0x064#12
    refine cstep htl 0x928 (.addSubImm .W32 .SUBS .xzr (.gpr 8#5) 0x064#12 false) R5
      (BitVec.ofNat 64 (0x1001000 + (0x928 + 4))) (fun _ => fd) rfl (by decide) (by decide)
      (by simp) rfl (fun _ _ => rfl) (by decide) h5 (fun _ => rfl)
      (fun b => by
        rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl, pc_add4 _ 0x928 rfl]
        dsimp only
        rw [show (R5 b).read 8#5 = zb8 c4 from rws _ _ _]) pR5 ?_
    intro h6
    let R6 : Bool → RegFile := fun b => (R5 b).write 8#5 1#64
    have pR6 := pubw_any (R := R5) pR5 8#5 1#64
    refine cstep htl 0x92c (.moveWide .W32 .MOVZ (.gpr 8#5) 0x0001#16 0) R6
      (BitVec.ofNat 64 (0x1001000 + (0x92c + 4))) (fun _ => fd) rfl (by decide) (by decide)
      (by simp) rfl (fun _ _ => rfl) (by decide) h6 (fun _ => rfl)
      (fun b => by
        rw [exec_movz32 _ _ _ rfl, pc_add4 _ 0x92c rfl,
          show (0x0001#16 : BitVec 16).zeroExtend 64 = 1#64 by decide]) pR6 ?_
    intro h7
    let R7 : Bool → RegFile := fun b => (R6 b).write 19#5 (BitVec.ofNat 64 kind)
    have pR7 := pubw_any (R := R6) pR6 19#5 (BitVec.ofNat 64 kind)
    have hkv : (if ConditionHolds .NE fd = true then (1#64 : BitVec 64) else 2#64) = BitVec.ofNat 64 kind := by
      rw [b_ne64, hk]
      simp only [c0] at hc0
      rw [if_neg hc0]
      by_cases hd : tb p 4 = 0x64#8
      · simp only [c4, hd, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false, if_true]
      · simp only [c4, hd, ne_eq, not_false_eq_true, decide_true, if_true, if_false]
    refine cstep htl 0x930 (.condSelect .W32 .CSINC (.gpr 19#5) (.gpr 8#5) (.gpr 8#5) .NE) R7
      (BitVec.ofNat 64 (0x1001000 + (0x930 + 4))) (fun _ => fd) rfl (by decide) (by decide)
      (by simp) rfl (fun _ _ => rfl) (by decide) h7 (fun _ => rfl)
      (fun b => by
        rw [exec_csinc32_one _ _ _ _ rfl rfl (rws _ _ _), pc_add4 _ 0x930 rfl]
        dsimp only
        rw [hkv]) pR7 ?_
    intro h8
    refine parse_a2 htl _ h8 (fun _ => rfl) kind hk2 (fun b => rws _ _ _) ?_
    intro Y hY hpY agY h23
    refine h Y hY hpY (fun b j hj => ?_) (fun b => ?_) h23 (fun b => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
      obtain ⟨n8, n9, n19, n23, n26⟩ := hj
      rw [agY b j (by simp [n8, n9, n23])]
      show (R7 b).read j = _
      simp only [R7, R6, R5]; rw [rwn _ _ n19, rwn _ _ n8, rwn _ _ n8]; exact ag2 b j n8 n26
    · rw [agY b 19#5 (by decide)]; exact rws _ _ _
    · rw [agY b 26#5 (by decide)]; show (R7 b).read 26#5 = _
      simp only [R7, R6, R5, R2]
      rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rws]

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

theorem treach_leaf0 {entry : BitVec 64} {Pre : ApiArgs → State → Prop}
    {Post : ApiArgs → State → State → Prop} {p : DrvArgs} {s₀ T : Bool → State}
    {R : BitVec 64 → Prop}
    (hc : CtCall (kernelProgram k) entry Pre (fun (q : ApiArgs) => q.sec) (fun q _ _ => leafSecOut q) Post)
    (hPost : ∀ q u v, Post q u v → LeafPost u v)
    (hst : ∀ b, MainStop (St b) p.sp) (hinv : CallInv p s₀ T R)
    (hpc : ∀ b, (T b).pc = entry) (r : BitVec 64) (hr30 : ∀ b, (T b).regs.read 30#5 = r)
    (hrs : r ∈ returnSites entry) (hne : r ≠ entry) (hal : p.sp.toNat % 16 = 0)
    (pp : ApiArgs) (hsec : pp.sec = drvSec p false) (hpre : ∀ b, Pre pp (T b))
    (h : ∀ U : Bool → State, CallInv p s₀ U R → (∀ b, (U b).pc = r) →
      (∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (U b).regs.read i = (T b).regs.read i) →
      (∀ b, Post pp (T b) (U b)) → (∀ b, MemFrame (fun _ => False) (T b) (U b)) →
      TReach k St U Q) :
    TReach k St T Q := by
  have hpre' : ∀ b, EnvOk (T b) ∧ (T b).dit = true ∧ (T b).sp.toNat % 16 = 0 ∧
      (T b).regs.read 30 ∈ returnSites entry ∧ Pre pp (T b) := fun b =>
    ⟨hinv.envok b, (hinv.good b).2.2, by rw [hinv.sp b]; exact hal,
      by show (T b).regs.read 30#5 ∈ _; rw [hr30 b]; exact hrs, hpre b⟩
  have hlow : LowEq pp.sec (T false) (T true) := by rw [hsec]; exact hinv.low
  refine treach_call (Q := Q) hc pp hpc (fun b => (hinv.good b).2.1) hinv.il
    (fun b hc => ?_) hpre' hlow (fun b => by rw [hinv.sp b]; exact hst b) ?_
  · rcases hc with ⟨-, hc, -⟩ | ht
    · rw [hpc b, show (T b).regs.read 30 = (T b).regs.read 30#5 from rfl, hr30 b] at hc
      exact hne hc.symm
    · rcases ht with ⟨c, hc⟩ | ⟨c, hc⟩ <;> rw [(hinv.good b).2.1] at hc <;> cases hc
  intro w U hcs hil hlowU hpost
  have hsub : (leafSecOut pp).Sub (drvSec p false) := by
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i _ => trivial, fun _ => trivial, fun x hx => ?_⟩
    · rcases hi with h | ⟨h, -⟩
      · rw [hsec] at h; exact h
      · simpa [drvSec] using h
    · rcases hi with h | h
      · rw [hsec] at h; exact h
      · simpa [drvSec] using h
    · rcases hx with h | h
      · rw [hsec] at h; exact h
      · exact h.elim
  have lp : ∀ b, LeafPost (T b) (U b) := fun b => hPost _ _ _ (hpost b).2.2
  refine h U ⟨fun b => ⟨code_of_loaded (hil b), (lp b).1.1, ?_⟩, hil,
      fun b => ?_, fun b => envOk_of_kept (hinv.envok b) (hpost b).1, fun b => ?_,
      fun b x => ?_, fun b => ?_, fun b => ?_, lowEq_mono hsub hlowU⟩
    (fun b => ?_) (fun b i h1 h2 => (lp b).1.2.2.2.1 i h1 h2) (fun b => (hpost b).2.2)
    (fun b => (lp b).2.1)
  · rw [(hpost b).2.1]; exact (hinv.good b).2.2
  · rw [(lp b).1.2.2.1]; exact hinv.sp b
  · have := memFrame_trans (hinv.fr b) (lp b).2.1
    exact memFrame_mono this fun x hx => by
      rcases hx with hx | hx
      · exact hx
      · exact hx.elim
  · have := (lp b).2.1 x (fun h => h)
    exact ⟨this.1.trans (hinv.pv b x).1, this.2.1.trans (hinv.pv b x).2⟩
  · rw [(lp b).2.2.1]; exact hinv.os b
  · rw [(lp b).2.2.2]; exact hinv.tp b
  · exact (lp b).1.2.1.trans (hr30 b)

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

theorem b_ccd' : ∀ c : BitVec 8,
    ConditionHolds .CC (flagsWI .ADDS (subwI (zb8 c) 0x3a#12) 0xa#12) = decide (¬ isDig c) :=
  byte_all (by decide +kernel)

theorem ofNat_add_ofNat (A : BitVec 64) (o j : Nat) :
    A + BitVec.ofNat 64 o + BitVec.ofNat 64 j = A + BitVec.ofNat 64 (o + j) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- After `EVP_aead_*` (`0x100197c`) to the key-length loop's head. -/
theorem parse_b2 {s : Bool → State} (he : TokEntry H E C env p s) (htl : TokLike St)
    (V : Bool → State) (U : Bool → State) (hU : CallInv p s U (tagR p))
    (hpc : ∀ b, (U b).pc = BitVec.ofNat 64 (0x1001000 + 0x97c))
    (a : Aead) (hx0 : ∀ b, (U b).regs.read 0#5 = aeadAddr a)
    (o : Nat) (hol : o + 1 < (tokStr p).length)
    (hcs : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 24#5 → (U b).regs.read i = (V b).regs.read i)
    (h24 : ∀ b, (U b).regs.read 24#5 = tokAddr p + BitVec.ofNat 64 o)
    (h27 : ∀ b, (V b).regs.read 27#5 = tokAddr p) (h23 : ∀ b, (V b).regs.read 23#5 = BitVec.ofNat 64 o)
    (i24 : BitVec 64) (h26 : ∀ b, (V b).regs.read 26#5 = i24)
    (h20 : ∀ b, (V b).regs.read 20#5 = 10#64) (h21 : ∀ b, (V b).regs.read 21#5 = 0x10000000000#64)
    (h22 : ∀ b, (V b).regs.read 22#5 = 0x199999999999999a#64)
    (hF : ∀ Y : Bool → State, CallInv p s Y (tagR p) → (∀ b, (Y b).pc = 0x1002948#64) → TReach k St Y Q)
    (h : ∀ Y : Bool → State, tb p (o + 2) = 0x3a#8 → KHead p s Y (tagR p) (o + 3) 0 →
      (∀ b, (Y b).regs.read 0#5 = aeadAddr a) → (∀ b, (Y b).regs.read 13#5 = i24) →
      (∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 24#5 → i ≠ 28#5 →
        (Y b).regs.read i = (V b).regs.read i) →
      (∀ b, (Y b).regs.read 24#5 = tokAddr p + BitVec.ofNat 64 o) → TReach k St Y Q) :
    TReach k St U Q := by
  have pU : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (U false).regs.read i = (U true).regs.read i :=
    fun i hi => hU.low.1 i (by simpa [drvSec] using hi)
  let T := tokAddr p
  have e24 : ∀ b, (U b).regs.read 24#5 = T + BitVec.ofNat 64 o := h24
  -- cbz x0
  refine cstep htl 0x97c (.cbz .W64 false (.gpr 0#5) 0x0000000000000fcc#64) (fun b => (U b).regs)
    (BitVec.ofNat 64 (0x1001000 + (0x97c + 4))) (fun b => (U b).pstate) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) hU hpc
    (fun b => by
      rw [exec_cbz64 _ _ _ rfl, hx0 b, if_neg (by cases a <;> decide), hpc b, pc_add4 _ 0x97c rfl]) pU ?_
  intro h1
  -- ldrb w8, [x24, #2]
  have hl1 : o + 1 ≤ (tokStr p).length := by omega
  refine cldr htl 0x980 .W32 .B8 8#5 (.Offset (.gpr 24#5) 2#64) (T + BitVec.ofNat 64 (o + 2))
    (zb8 (tb p (o + 2))) rfl (by decide) (by decide) rfl (by decide) (by decide) h1 (fun _ => rfl)
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((24#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      show ((U b).regs.read 24#5 + 2#64, none) = _
      rw [e24 b, show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, ofNat_add_ofNat])
    (fun b => (tok_mem he h1 b (o + 2) (by omega)).2)
    (fun b => by
      simp only [ldVal, Mem.readSized]; rw [(tok_mem he h1 b (o + 2) (by omega)).1]; exact zx_ldb _) ?_
  intro h2
  let c2 := tb p (o + 2)
  let R2 : Bool → RegFile := fun b => (U b).regs.write 8#5 (zb8 c2)
  have pR2 := pubw_any (R := fun b => (U b).regs) pU 8#5 (zb8 c2)
  let f2 := flagsWI .SUBS (zb8 c2) 0x03a#12
  refine cstep htl 0x984 (.addSubImm .W32 .SUBS .xzr (.gpr 8#5) 0x03a#12 false) R2
    (BitVec.ofNat 64 (0x1001000 + (0x984 + 4))) (fun _ => f2) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) h2 (fun _ => rfl)
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl, pc_add4 _ 0x984 rfl]
      dsimp only
      rw [show (R2 b).read 8#5 = zb8 c2 from rws _ _ _]) pR2 ?_
  intro h3
  by_cases hc2 : c2 = 0x3a#8
  case neg =>
    refine cstep htl 0x988 (.bCond .NE 0x0000000000000fc0#64) R2 0x1002948#64
      (fun _ => f2) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h3 (fun _ => rfl)
      (fun b => by
        rw [exec_bcond]; dsimp only
        rw [b_ne3a, decide_eq_true hc2, if_pos rfl]; rfl) pR2 ?_
    intro h4
    exact hF _ h4 (fun _ => rfl)
  refine cstep htl 0x988 (.bCond .NE 0x0000000000000fc0#64) R2 (BitVec.ofNat 64 (0x1001000 + (0x988 + 4)))
    (fun _ => f2) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h3 (fun _ => rfl)
    (fun b => by
      rw [exec_bcond]; dsimp only
      rw [b_ne3a, decide_eq_false (fun h => h hc2)]
      simp only [Bool.false_eq_true, if_false]
      rw [pc_add4 _ 0x988 rfl]) pR2 ?_
  intro h4
  have hl2 : o + 2 < (tokStr p).length := tb_lt_of_nz (by omega) (by rw [show tb p (o + 2) = c2 from rfl, hc2]; decide)
  -- ldrb w10, [x24, #3]
  refine cldr htl 0x98c .W32 .B8 10#5 (.Offset (.gpr 24#5) 3#64) (T + BitVec.ofNat 64 (o + 3))
    (zb8 (tb p (o + 3))) rfl (by decide) (by decide) rfl (by decide) (by decide) h4 (fun _ => rfl)
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((24#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      show ((R2 b).read 24#5 + 3#64, none) = _
      rw [show (R2 b).read 24#5 = T + BitVec.ofNat 64 o by simp only [R2]; rw [rwn _ _ (by decide)]; exact e24 b,
        show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, ofNat_add_ofNat])
    (fun b => (tok_mem he h4 b (o + 3) (by omega)).2)
    (fun b => by
      simp only [ldVal, Mem.readSized]; rw [(tok_mem he h4 b (o + 3) (by omega)).1]; exact zx_ldb _) ?_
  intro h5
  let d3 := tb p (o + 3)
  let R5 : Bool → RegFile := fun b => (R2 b).write 10#5 (zb8 d3)
  have pR5 := pubw_any (R := R2) pR2 10#5 (zb8 d3)
  -- sub w8, w10, #0x3a
  let R6 : Bool → RegFile := fun b => (R5 b).write 8#5 (subwI (zb8 d3) 0x3a#12)
  have pR6 := pubw_any (R := R5) pR5 8#5 (subwI (zb8 d3) 0x3a#12)
  refine cstep htl 0x990 (.addSubImm .W32 .SUB (.gpr 8#5) (.gpr 10#5) 0x03a#12 false) R6
    (BitVec.ofNat 64 (0x1001000 + (0x990 + 4))) (fun _ => f2) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) h5 (fun _ => rfl)
    (fun b => by
      rw [exec_subwI _ _ _ _ rfl rfl, pc_add4 _ 0x990 rfl]
      dsimp only
      rw [show (R5 b).read 10#5 = zb8 d3 from rws _ _ _]) pR6 ?_
  intro h6
  let fd := flagsWI .ADDS (subwI (zb8 d3) 0x3a#12) 0xa#12
  refine cstep htl 0x994 (.addSubImm .W32 .ADDS .xzr (.gpr 8#5) 0x00a#12 false) R6
    (BitVec.ofNat 64 (0x1001000 + (0x994 + 4))) (fun _ => fd) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) h6 (fun _ => rfl)
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inr rfl) _ _ rfl, pc_add4 _ 0x994 rfl]
      dsimp only
      rw [show (R6 b).read 8#5 = subwI (zb8 d3) 0x3a#12 from rws _ _ _]) pR6 ?_
  intro h7
  by_cases hdg : isDig d3
  case neg =>
    refine cstep htl 0x998 (.bCond .CC 0x0000000000000fb0#64) R6 0x1002948#64
      (fun _ => fd) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h7 (fun _ => rfl)
      (fun b => by
        rw [exec_bcond]; dsimp only
        rw [b_ccd', decide_eq_true hdg, if_pos rfl]; rfl) pR6 ?_
    intro h8
    exact hF _ h8 (fun _ => rfl)
  refine cstep htl 0x998 (.bCond .CC 0x0000000000000fb0#64) R6 (BitVec.ofNat 64 (0x1001000 + (0x998 + 4)))
    (fun _ => fd) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h7 (fun _ => rfl)
    (fun b => by
      rw [exec_bcond]; dsimp only
      rw [b_ccd', decide_eq_false (fun h => h hdg)]
      simp only [Bool.false_eq_true, if_false]
      rw [pc_add4 _ 0x998 rfl]) pR6 ?_
  intro h8
  have ag6 : ∀ b (j : BitVec 5), j ≠ 8#5 → j ≠ 10#5 → (R6 b).read j = (U b).regs.read j := by
    intro b j n8 n10; simp only [R6, R5, R2]; rw [rwn _ _ n8, rwn _ _ n10, rwn _ _ n8]
  -- add x8, x27, x23
  let R7 : Bool → RegFile := fun b => (R6 b).write 8#5 (T + BitVec.ofNat 64 o)
  have pR7 := pubw_any (R := R6) pR6 8#5 (T + BitVec.ofNat 64 o)
  refine cstep htl 0x99c (.addSubShift .W64 .ADD (.gpr 8#5) (.gpr 27#5) (.gpr 23#5) .LSL 0) R7
    (BitVec.ofNat 64 (0x1001000 + (0x99c + 4))) (fun _ => fd) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) h8 (fun _ => rfl)
    (fun b => by
      rw [exec_addr _ _ _ _ rfl rfl rfl, pc_add4 _ 0x99c rfl]
      have e27 : (R6 b).read 27#5 = T := by
        rw [ag6 b 27#5 (by decide) (by decide), hcs b 27#5 (by decide) (by decide) (by decide)]; exact h27 b
      have e23 : (R6 b).read 23#5 = BitVec.ofNat 64 o := by
        rw [ag6 b 23#5 (by decide) (by decide), hcs b 23#5 (by decide) (by decide) (by decide)]; exact h23 b
      dsimp only
      rw [e27, e23]) pR7 ?_
  intro h9
  -- mov x28, xzr
  let R8 : Bool → RegFile := fun b => (R7 b).write 28#5 0#64
  have pR8 := pubw_any (R := R7) pR7 28#5 0#64
  refine cstep htl 0x9a0 (.logicalShift .W64 .ORR (.gpr 28#5) .xzr .xzr .LSL 0) R8
    (BitVec.ofNat 64 (0x1001000 + (0x9a0 + 4))) (fun _ => fd) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) h9 (fun _ => rfl)
    (fun b => by rw [exec_movxzr _ _ rfl, pc_add4 _ 0x9a0 rfl]) pR8 ?_
  intro h10
  -- mov x13, x26
  let R9 : Bool → RegFile := fun b => (R8 b).write 13#5 i24
  have pR9 := pubw_any (R := R8) pR8 13#5 i24
  refine cstep htl 0x9a4 (.logicalShift .W64 .ORR (.gpr 13#5) .xzr (.gpr 26#5) .LSL 0) R9
    (BitVec.ofNat 64 (0x1001000 + (0x9a4 + 4))) (fun _ => fd) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) h10 (fun _ => rfl)
    (fun b => by
      rw [exec_movx _ _ _ rfl rfl, pc_add4 _ 0x9a4 rfl]
      have e26 : (R8 b).read 26#5 = i24 := by
        simp only [R8, R7]; rw [rwn _ _ (by decide), rwn _ _ (by decide),
          ag6 b 26#5 (by decide) (by decide), hcs b 26#5 (by decide) (by decide) (by decide)]
        exact h26 b
      dsimp only
      rw [e26]) pR9 ?_
  intro h11
  -- add x9, x8, #4
  let R10 : Bool → RegFile := fun b => (R9 b).write 9#5 (T + BitVec.ofNat 64 (o + 3 + 1))
  have pR10 := pubw_any (R := R9) pR9 9#5 (T + BitVec.ofNat 64 (o + 3 + 1))
  have e8 : ∀ b, (R9 b).read 8#5 = T + BitVec.ofNat 64 o := fun b => by
    simp only [R9, R8, R7]; rw [rwn _ _ (by decide), rwn _ _ (by decide), rws]
  refine cstep htl 0x9a8 (.addSubImm .W64 .ADD (.gpr 9#5) (.gpr 8#5) 0x004#12 false) R10
    (BitVec.ofNat 64 (0x1001000 + (0x9a8 + 4))) (fun _ => fd) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) h11 (fun _ => rfl)
    (fun b => by
      rw [exec_addi _ _ _ _ rfl rfl, pc_add4 _ 0x9a8 rfl]
      dsimp only
      rw [e8 b, show ((0x004#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 4 by decide, ofNat_add_ofNat]) pR10 ?_
  intro h12
  -- add x11, x8, #7
  let R11 : Bool → RegFile := fun b => (R10 b).write 11#5 (T + BitVec.ofNat 64 (o + 3 + 4))
  have pR11 := pubw_any (R := R10) pR10 11#5 (T + BitVec.ofNat 64 (o + 3 + 4))
  refine cstep htl 0x9ac (.addSubImm .W64 .ADD (.gpr 11#5) (.gpr 8#5) 0x007#12 false) R11
    (BitVec.ofNat 64 (0x1001000 + (0x9ac + 4))) (fun _ => fd) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) h12 (fun _ => rfl)
    (fun b => by
      rw [exec_addi _ _ _ _ rfl rfl, pc_add4 _ 0x9ac rfl]
      dsimp only
      rw [show (R10 b).read 8#5 = T + BitVec.ofNat 64 o by simp only [R10]; rw [rwn _ _ (by decide)]; exact e8 b,
        show ((0x007#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 7 by decide, ofNat_add_ofNat]) pR11 ?_
  intro h13
  have ag : ∀ b (j : BitVec 5), j ≠ 8#5 → j ≠ 9#5 → j ≠ 10#5 → j ≠ 11#5 → j ≠ 13#5 → j ≠ 28#5 →
      (R11 b).read j = (U b).regs.read j := by
    intro b j n8 n9 n10 n11 n13 n28
    simp only [R11, R10, R9, R8, R7]
    rw [rwn _ _ n11, rwn _ _ n9, rwn _ _ n13, rwn _ _ n28, rwn _ _ n8]; exact ag6 b j n8 n10
  have csV : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 24#5 → i ≠ 28#5 →
      (R11 b).read i = (V b).regs.read i := fun b i a1 a2 a3 a4 => by
    rw [ag b i (by intro e; subst e; simp at a1) (by intro e; subst e; simp at a1)
      (by intro e; subst e; simp at a1) (by intro e; subst e; simp at a1)
      (by intro e; subst e; simp at a1) a4]
    exact hcs b i a1 a2 a3
  refine h _ hc2 ⟨h13, fun _ => rfl, fun b j hj => tok_mem he h13 b j hj, hdg, tb_lt_of_nz (by omega) (isDig_nz hdg), Nat.zero_le _,
      fun b => by show (R11 b).read 28#5 = _; simp only [R11, R10, R9, R8]; rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rws],
      fun b => by show (R11 b).read 9#5 = _; simp only [R11, R10]; rw [rwn _ _ (by decide), rws],
      fun b => by
        show (R11 b).read 10#5 = _
        simp only [R11, R10, R9, R8, R7, R6, R5]
        rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide),
          rwn _ _ (by decide), rwn _ _ (by decide), rws],
      fun b => rws _ _ _,
      fun b => by show (R11 b).read 21#5 = _; rw [csV b 21#5 (by decide) (by decide) (by decide) (by decide)]; exact h21 b,
      fun b => by show (R11 b).read 22#5 = _; rw [csV b 22#5 (by decide) (by decide) (by decide) (by decide)]; exact h22 b,
      fun b => by show (R11 b).read 20#5 = _; rw [csV b 20#5 (by decide) (by decide) (by decide) (by decide)]; exact h20 b⟩
    (fun b => by
      show (R11 b).read 0#5 = _
      rw [ag b 0#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact hx0 b)
    (fun b => by show (R11 b).read 13#5 = _; simp only [R11, R10]; rw [rwn _ _ (by decide), rwn _ _ (by decide), rws])
    csV
    (fun b => by
      show (R11 b).read 24#5 = _
      rw [ag b 24#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact e24 b)

/-- From `0x100194c` (`x23` = the keyword's end `o`, a `:` there) to the key-length loop's head. -/
theorem parse_b {s : Bool → State} (hC : CtxOk (kernelProgram k) H E C) (he : TokEntry H E C env p s)
    (htl : TokLike St) (hal : p.sp.toNat % 16 = 0)
    (V : Bool → State) (hV : CallInv p s V (tagR p))
    (hpc : ∀ b, (V b).pc = BitVec.ofNat 64 (0x1001000 + 0x94c))
    (o : Nat) (hcol : tb p o = 0x3a#8) (hol : o ≤ (tokStr p).length)
    (h27 : ∀ b, (V b).regs.read 27#5 = tokAddr p) (h23 : ∀ b, (V b).regs.read 23#5 = BitVec.ofNat 64 o)
    (i24 : BitVec 64) (h26 : ∀ b, (V b).regs.read 26#5 = i24)
    (h20 : ∀ b, (V b).regs.read 20#5 = 10#64) (h21 : ∀ b, (V b).regs.read 21#5 = 0x10000000000#64)
    (h22 : ∀ b, (V b).regs.read 22#5 = 0x199999999999999a#64)
    (hF : ∀ Y : Bool → State, CallInv p s Y (tagR p) → (∀ b, (Y b).pc = 0x1002948#64) → TReach k St Y Q)
    (h : ∀ (a : Aead) (Y : Bool → State), aeadOf (tb p (o + 1)) = some a → tb p (o + 2) = 0x3a#8 →
      KHead p s Y (tagR p) (o + 3) 0 →
      (∀ b, (Y b).regs.read 0#5 = aeadAddr a) → (∀ b, (Y b).regs.read 13#5 = i24) →
      (∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 24#5 → i ≠ 28#5 →
        (Y b).regs.read i = (V b).regs.read i) →
      (∀ b, (Y b).regs.read 24#5 = tokAddr p + BitVec.ofNat 64 o) → TReach k St Y Q) :
    TReach k St V Q := by
  have pV : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (V false).regs.read i = (V true).regs.read i :=
    fun i hi => hV.low.1 i (by simpa [drvSec] using hi)
  have hst := mainStop_of_tokLike htl p.sp
  let T := tokAddr p
  have hlo : o < (tokStr p).length := tb_lt_of_nz hol (by rw [hcol]; decide)
  -- add x24, x27, x23
  let R1 : Bool → RegFile := fun b => (V b).regs.write 24#5 (T + BitVec.ofNat 64 o)
  have pR1 := pubw_any (R := fun b => (V b).regs) pV 24#5 (T + BitVec.ofNat 64 o)
  refine cstep htl 0x94c (.addSubShift .W64 .ADD (.gpr 24#5) (.gpr 27#5) (.gpr 23#5) .LSL 0) R1
    (BitVec.ofNat 64 (0x1001000 + (0x94c + 4))) (fun b => (V b).pstate) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) hV hpc
    (fun b => by
      rw [exec_addr _ _ _ _ rfl rfl rfl, hpc b, pc_add4 _ 0x94c rfl, h27 b, h23 b]) pR1 ?_
  intro h1
  -- ldrb w8, [x24]
  refine cldr htl 0x950 .W32 .B8 8#5 (.Offset (.gpr 24#5) 0#64) (T + BitVec.ofNat 64 o)
    (zb8 0x3a#8) rfl (by decide) (by decide) rfl (by decide) (by decide) h1 (fun _ => rfl)
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((24#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      show ((R1 b).read 24#5 + 0#64, none) = _
      rw [rws, BitVec.add_zero])
    (fun b => (tok_mem he h1 b o hol).2)
    (fun b => by
      simp only [ldVal, Mem.readSized]; rw [(tok_mem he h1 b o hol).1, hcol]; exact zx_ldb _) ?_
  intro h2
  let R2 : Bool → RegFile := fun b => (R1 b).write 8#5 (zb8 0x3a#8)
  have pR2 := pubw_any (R := R1) pR1 8#5 (zb8 0x3a#8)
  let fc := flagsWI .SUBS (zb8 0x3a#8) 0x03a#12
  refine cstep htl 0x954 (.addSubImm .W32 .SUBS .xzr (.gpr 8#5) 0x03a#12 false) R2
    (BitVec.ofNat 64 (0x1001000 + (0x954 + 4))) (fun _ => fc) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) h2 (fun _ => rfl)
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl, pc_add4 _ 0x954 rfl]
      dsimp only
      rw [show (R2 b).read 8#5 = zb8 0x3a#8 from rws _ _ _]) pR2 ?_
  intro h3
  refine cstep htl 0x958 (.bCond .NE 0x0000000000000ff0#64) R2 (BitVec.ofNat 64 (0x1001000 + (0x958 + 4)))
    (fun _ => fc) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h3 (fun _ => rfl)
    (fun b => by
      rw [exec_bcond]; dsimp only
      rw [show ConditionHolds .NE fc = false by decide]
      simp only [Bool.false_eq_true, if_false]
      rw [pc_add4 _ 0x958 rfl]) pR2 ?_
  intro h4
  -- ldrb w8, [x24, #1]
  let c1 := tb p (o + 1)
  refine cldr htl 0x95c .W32 .B8 8#5 (.Offset (.gpr 24#5) 1#64) (T + BitVec.ofNat 64 (o + 1))
    (zb8 c1) rfl (by decide) (by decide) rfl (by decide) (by decide) h4 (fun _ => rfl)
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((24#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      show ((R2 b).read 24#5 + 1#64, none) = _
      rw [show (R2 b).read 24#5 = T + BitVec.ofNat 64 o by simp only [R2]; rw [rwn _ _ (by decide), rws],
        addr_succ])
    (fun b => (tok_mem he h4 b (o + 1) (by omega)).2)
    (fun b => by
      simp only [ldVal, Mem.readSized]; rw [(tok_mem he h4 b (o + 1) (by omega)).1]; exact zx_ldb _) ?_
  intro h5
  let R5 : Bool → RegFile := fun b => (R2 b).write 8#5 (zb8 c1)
  have pR5 := pubw_any (R := R2) pR2 8#5 (zb8 c1)
  let fx := flagsWI .SUBS (zb8 c1) 0x078#12
  refine cstep htl 0x960 (.addSubImm .W32 .SUBS .xzr (.gpr 8#5) 0x078#12 false) R5
    (BitVec.ofNat 64 (0x1001000 + (0x960 + 4))) (fun _ => fx) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) h5 (fun _ => rfl)
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl, pc_add4 _ 0x960 rfl]
      dsimp only
      rw [show (R5 b).read 8#5 = zb8 c1 from rws _ _ _]) pR5 ?_
  intro h6
  have ag5 : ∀ b (j : BitVec 5), j ≠ 8#5 → j ≠ 24#5 → (R5 b).read j = (V b).regs.read j := by
    intro b j n8 n24; simp only [R5, R2, R1]; rw [rwn _ _ n8, rwn _ _ n8, rwn _ _ n24]
  have e24 : ∀ b, (R5 b).read 24#5 = T + BitVec.ofNat 64 o := fun b => by
    simp only [R5, R2, R1]; rw [rwn _ _ (by decide), rwn _ _ (by decide), rws]
  -- the leaf call, from a `bl` at `0x1001000 + ob` to `aeadFnAddr a`, returning to `ret`
  have leaf : ∀ (a : Aead) (X : Bool → State), CallInv p s X (tagR p) →
      (∀ b, (X b).pc = aeadFnAddr a) → aeadOf c1 = some a →
      ∀ ret : BitVec 64, (∀ b, (X b).regs.read 30#5 = ret) → ret ∈ returnSites (aeadFnAddr a) →
      ret ≠ aeadFnAddr a →
      (∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (X b).regs.read i = (R5 b).read i) →
      (∀ U : Bool → State, CallInv p s U (tagR p) → (∀ b, (U b).pc = ret) →
        (∀ b, (U b).regs.read 0#5 = aeadAddr a) →
        (∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (U b).regs.read i = (R5 b).read i) →
        TReach k St U Q) → TReach k St X Q := by
    intro a X hX hpX _ ret h30 hrs hne hcsX hk
    refine treach_leaf0 (hC.aeadFn a) (fun _ _ _ hp => hp.1) hst hX hpX ret h30 hrs hne hal
      (leafArgs (drvSec p false) p.stackLo) rfl (fun b => by simp [leafArgs, drvSec]) ?_
    intro U hU hpU hcsU hpost _
    exact hk U hU hpU (fun b => (hpost b).2) (fun b i a1 a2 => (hcsU b i a1 a2).trans (hcsX b i a1 a2))
  have after : ∀ (a : Aead) (U : Bool → State), aeadOf c1 = some a → CallInv p s U (tagR p) →
      (∀ b, (U b).pc = BitVec.ofNat 64 (0x1001000 + 0x97c)) →
      (∀ b, (U b).regs.read 0#5 = aeadAddr a) →
      (∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (U b).regs.read i = (R5 b).read i) →
      TReach k St U Q := by
    intro a U ha hU hpU hx0 hcsU
    have hlo1 : o + 1 < (tokStr p).length := tb_lt_of_nz (by omega) (by
      intro e
      have : aeadOf c1 = none := by rw [show c1 = tb p (o + 1) from rfl, e]; rfl
      rw [this] at ha; cases ha)
    refine parse_b2 he htl V U hU hpU a hx0 o hlo1
      (fun b i a1 a2 a3 => (hcsU b i a1 a2).trans (ag5 b i (by intro e; subst e; simp at a1) a3))
      (fun b => (hcsU b 24#5 (by decide) (by decide)).trans (e24 b)) h27 h23 i24 h26 h20 h21 h22 hF ?_
    intro Y h2 hY hx0Y h13 hcs h24
    exact h a Y ha h2 hY hx0Y h13 hcs h24
  by_cases hx : c1 = 0x78#8
  · -- `x`: b.eq taken, `bl EVP_aead_xchacha20_poly1305`
    refine cstep htl 0x964 (.bCond .EQ 0x0000000000000014#64) R5 (BitVec.ofNat 64 (0x1001000 + 0x978))
      (fun _ => fx) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h6 (fun _ => rfl)
      (fun b => by
        rw [exec_bcond]; dsimp only
        rw [b_eq78, decide_eq_true hx, if_pos rfl]; rfl) pR5 ?_
    intro h7
    let R7 : Bool → RegFile := fun b => (R5 b).write 30#5 0x100197c#64
    have pR7 := pubw_any (R := R5) pR5 30#5 0x100197c#64
    refine cstep htl 0x978 (.bl 0x0000000000002110#64) R7 (aeadFnAddr .xchacha)
      (fun _ => fx) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h7 (fun _ => rfl)
      (fun b => by
        rw [exec_bl]; dsimp only
        rw [show BitVec.ofNat 64 (0x1001000 + 0x978) + 4#64 = 0x100197c#64 by decide,
          show BitVec.ofNat 64 (0x1001000 + 0x978) + 0x0000000000002110#64 = aeadFnAddr .xchacha by decide]) pR7 ?_
    intro h8
    refine leaf .xchacha _ h8 (fun _ => rfl) (by rw [hx]; rfl) 0x100197c#64 (fun b => rws _ _ _)
      (by decide) (by decide)
      (fun b i a1 a2 => by show (R7 b).read i = _; simp only [R7]; rw [rwn _ _ (by intro e; subst e; simp at a2)]) ?_
    intro U hU hpU hx0 hcsU
    exact after .xchacha U (by rw [hx]; rfl) hU (fun b => by rw [hpU b]) hx0 hcsU
  refine cstep htl 0x964 (.bCond .EQ 0x0000000000000014#64) R5 (BitVec.ofNat 64 (0x1001000 + (0x964 + 4)))
    (fun _ => fx) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h6 (fun _ => rfl)
    (fun b => by
      rw [exec_bcond]; dsimp only
      rw [b_eq78, decide_eq_false hx]
      simp only [Bool.false_eq_true, if_false]
      rw [pc_add4 _ 0x964 rfl]) pR5 ?_
  intro h7
  let fcc := flagsWI .SUBS (zb8 c1) 0x063#12
  refine cstep htl 0x968 (.addSubImm .W32 .SUBS .xzr (.gpr 8#5) 0x063#12 false) R5
    (BitVec.ofNat 64 (0x1001000 + (0x968 + 4))) (fun _ => fcc) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) h7 (fun _ => rfl)
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl, pc_add4 _ 0x968 rfl]
      dsimp only
      rw [show (R5 b).read 8#5 = zb8 c1 from rws _ _ _]) pR5 ?_
  intro h8
  by_cases hcc : c1 = 0x63#8
  case neg =>
    refine cstep htl 0x96c (.bCond .NE 0x0000000000000fdc#64) R5 0x1002948#64
      (fun _ => fcc) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h8 (fun _ => rfl)
      (fun b => by
        rw [exec_bcond]; dsimp only
        rw [b_ne63, decide_eq_true hcc, if_pos rfl]; rfl) pR5 ?_
    intro h9
    exact hF _ h9 (fun _ => rfl)
  refine cstep htl 0x96c (.bCond .NE 0x0000000000000fdc#64) R5 (BitVec.ofNat 64 (0x1001000 + (0x96c + 4)))
    (fun _ => fcc) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h8 (fun _ => rfl)
    (fun b => by
      rw [exec_bcond]; dsimp only
      rw [b_ne63, decide_eq_false (fun h => h hcc)]
      simp only [Bool.false_eq_true, if_false]
      rw [pc_add4 _ 0x96c rfl]) pR5 ?_
  intro h9
  let R9 : Bool → RegFile := fun b => (R5 b).write 30#5 0x1001974#64
  have pR9 := pubw_any (R := R5) pR5 30#5 0x1001974#64
  refine cstep htl 0x970 (.bl 0x000000000000210c#64) R9 (aeadFnAddr .chacha)
    (fun _ => fcc) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h9 (fun _ => rfl)
    (fun b => by
      rw [exec_bl]; dsimp only
      rw [show BitVec.ofNat 64 (0x1001000 + (0x96c + 4)) + 4#64 = 0x1001974#64 by decide,
        show BitVec.ofNat 64 (0x1001000 + (0x96c + 4)) + 0x000000000000210c#64 = aeadFnAddr .chacha by decide]) pR9 ?_
  intro h10
  refine leaf .chacha _ h10 (fun _ => rfl) (by rw [hcc]; rfl) 0x1001974#64 (fun b => rws _ _ _)
    (by decide) (by decide)
    (fun b i a1 a2 => by show (R9 b).read i = _; simp only [R9]; rw [rwn _ _ (by intro e; subst e; simp at a2)]) ?_
  intro U hU hpU hx0 hcsU
  have pU : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (U false).regs.read i = (U true).regs.read i :=
    fun i hi => hU.low.1 i (by simpa [drvSec] using hi)
  refine cstep htl 0x974 (.b 0x0000000000000008#64) (fun b => (U b).regs) (BitVec.ofNat 64 (0x1001000 + 0x97c))
    (fun b => (U b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hU
    (fun b => by rw [hpU b])
    (fun b => by rw [Q786.exec_b, hpU b]; rfl) pU ?_
  intro h11
  exact after .chacha _ (by rw [hcc]; rfl) h11 (fun _ => rfl) hx0 hcsU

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

/-- `0x10019e0`: the `:` after the key length and the tag length's first digit. -/
theorem parse_c {s : Bool → State} (he : TokEntry H E C env p s) (htl : TokLike St)
    (X : Bool → State) (hX : CallInv p s X (tagR p))
    (hpc : ∀ b, (X b).pc = BitVec.ofNat 64 (0x1001000 + 0x9e0))
    (j1 : Nat) (hj1 : j1 ≤ (tokStr p).length)
    (h10 : ∀ b, (X b).regs.read 10#5 = zb8 (tb p j1))
    (h9 : ∀ b, (X b).regs.read 9#5 = tokAddr p + BitVec.ofNat 64 (j1 + 1))
    (h8 : ∀ b, (X b).regs.read 8#5 = tokAddr p + BitVec.ofNat 64 (j1 + 3))
    (h20 : ∀ b, (X b).regs.read 20#5 = 10#64) (h21 : ∀ b, (X b).regs.read 21#5 = 0x10000000000#64)
    (h22 : ∀ b, (X b).regs.read 22#5 = 0x199999999999999a#64)
    (hF : ∀ Y : Bool → State, CallInv p s Y (tagR p) → (∀ b, (Y b).pc = 0x1002948#64) → TReach k St Y Q)
    (h : ∀ Y : Bool → State, tb p j1 = 0x3a#8 → THead p s Y (tagR p) (j1 + 1) 0 →
      Agree [9#5, 10#5, 26#5] X Y → TReach k St Y Q) :
    TReach k St X Q := by
  have pX : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (X false).regs.read i = (X true).regs.read i :=
    fun i hi => hX.low.1 i (by simpa [drvSec] using hi)
  let T := tokAddr p
  let c := tb p j1
  let fc := flagsWI .SUBS (zb8 c) 0x03a#12
  refine cstep htl 0x9e0 (.addSubImm .W32 .SUBS .xzr (.gpr 10#5) 0x03a#12 false) (fun b => (X b).regs)
    (BitVec.ofNat 64 (0x1001000 + (0x9e0 + 4))) (fun _ => fc) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) hX hpc
    (fun b => by rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl, h10 b, hpc b, pc_add4 _ 0x9e0 rfl]) pX ?_
  intro h1
  by_cases hc : c = 0x3a#8
  case neg =>
    refine cstep htl 0x9e4 (.bCond .NE 0x0000000000000f64#64) (fun b => (X b).regs) 0x1002948#64
      (fun _ => fc) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h1 (fun _ => rfl)
      (fun b => by
        rw [exec_bcond]; dsimp only
        rw [b_ne3a, decide_eq_true hc, if_pos rfl]; rfl) pX ?_
    intro h2
    exact hF _ h2 (fun _ => rfl)
  refine cstep htl 0x9e4 (.bCond .NE 0x0000000000000f64#64) (fun b => (X b).regs)
    (BitVec.ofNat 64 (0x1001000 + (0x9e4 + 4)))
    (fun _ => fc) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h1 (fun _ => rfl)
    (fun b => by
      rw [exec_bcond]; dsimp only
      rw [b_ne3a, decide_eq_false (fun h => h hc)]
      simp only [Bool.false_eq_true, if_false]
      rw [pc_add4 _ 0x9e4 rfl]) pX ?_
  intro h2
  have hlt : j1 < (tokStr p).length := tb_lt_of_nz hj1 (by rw [show tb p j1 = c from rfl, hc]; decide)
  -- ldrb w9, [x9]
  let d := tb p (j1 + 1)
  refine cldr htl 0x9e8 .W32 .B8 9#5 (.Offset (.gpr 9#5) 0#64) (T + BitVec.ofNat 64 (j1 + 1))
    (zb8 d) rfl (by decide) (by decide) rfl (by decide) (by decide) h2 (fun _ => rfl)
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((9#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      show ((X b).regs.read 9#5 + 0#64, none) = _
      rw [h9 b, BitVec.add_zero])
    (fun b => (tok_mem he h2 b (j1 + 1) (by omega)).2)
    (fun b => by
      simp only [ldVal, Mem.readSized]; rw [(tok_mem he h2 b (j1 + 1) (by omega)).1]; exact zx_ldb _) ?_
  intro h3
  let R3 : Bool → RegFile := fun b => (X b).regs.write 9#5 (zb8 d)
  have pR3 := pubw_any (R := fun b => (X b).regs) pX 9#5 (zb8 d)
  let R4 : Bool → RegFile := fun b => (R3 b).write 10#5 (subwI (zb8 d) 0x3a#12)
  have pR4 := pubw_any (R := R3) pR3 10#5 (subwI (zb8 d) 0x3a#12)
  refine cstep htl 0x9ec (.addSubImm .W32 .SUB (.gpr 10#5) (.gpr 9#5) 0x03a#12 false) R4
    (BitVec.ofNat 64 (0x1001000 + (0x9ec + 4))) (fun _ => fc) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) h3 (fun _ => rfl)
    (fun b => by
      rw [exec_subwI _ _ _ _ rfl rfl, pc_add4 _ 0x9ec rfl]
      dsimp only
      rw [show (R3 b).read 9#5 = zb8 d from rws _ _ _]) pR4 ?_
  intro h4
  let fd := flagsWI .ADDS (subwI (zb8 d) 0x3a#12) 0xa#12
  refine cstep htl 0x9f0 (.addSubImm .W32 .ADDS .xzr (.gpr 10#5) 0x00a#12 false) R4
    (BitVec.ofNat 64 (0x1001000 + (0x9f0 + 4))) (fun _ => fd) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) h4 (fun _ => rfl)
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inr rfl) _ _ rfl, pc_add4 _ 0x9f0 rfl]
      dsimp only
      rw [show (R4 b).read 10#5 = subwI (zb8 d) 0x3a#12 from rws _ _ _]) pR4 ?_
  intro h5
  by_cases hdg : isDig d
  case neg =>
    refine cstep htl 0x9f4 (.bCond .CC 0x0000000000000f54#64) R4 0x1002948#64
      (fun _ => fd) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h5 (fun _ => rfl)
      (fun b => by
        rw [exec_bcond]; dsimp only
        rw [b_ccd', decide_eq_true hdg, if_pos rfl]; rfl) pR4 ?_
    intro h6
    exact hF _ h6 (fun _ => rfl)
  refine cstep htl 0x9f4 (.bCond .CC 0x0000000000000f54#64) R4 (BitVec.ofNat 64 (0x1001000 + (0x9f4 + 4)))
    (fun _ => fd) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h5 (fun _ => rfl)
    (fun b => by
      rw [exec_bcond]; dsimp only
      rw [b_ccd', decide_eq_false (fun h => h hdg)]
      simp only [Bool.false_eq_true, if_false]
      rw [pc_add4 _ 0x9f4 rfl]) pR4 ?_
  intro h6
  let R7 : Bool → RegFile := fun b => (R4 b).write 26#5 0#64
  have pR7 := pubw_any (R := R4) pR4 26#5 0#64
  refine cstep htl 0x9f8 (.logicalShift .W64 .ORR (.gpr 26#5) .xzr .xzr .LSL 0) R7
    (BitVec.ofNat 64 (0x1001000 + (0x9f8 + 4))) (fun _ => fd) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) h6 (fun _ => rfl)
    (fun b => by rw [exec_movxzr _ _ rfl, pc_add4 _ 0x9f8 rfl]) pR7 ?_
  intro h7
  have ag : ∀ b (j : BitVec 5), j ∉ [9#5, 10#5, 26#5] → (R7 b).read j = (X b).regs.read j := by
    intro b j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
    obtain ⟨n9, n10, n26⟩ := hj
    simp only [R7, R4, R3]; rw [rwn _ _ n26, rwn _ _ n10, rwn _ _ n9]
  refine h _ hc ⟨h7, fun _ => rfl, fun b j hj => tok_mem he h7 b j hj, hdg,
      tb_lt_of_nz (by omega) (isDig_nz hdg), Nat.zero_le _,
      fun b => rws _ _ _,
      fun b => by show (R7 b).read 9#5 = _; simp only [R7, R4]; rw [rwn _ _ (by decide), rwn _ _ (by decide), rws],
      fun b => by show (R7 b).read 8#5 = _; rw [ag b 8#5 (by decide), h8 b],
      fun b => by show (R7 b).read 21#5 = _; rw [ag b 21#5 (by decide), h21 b],
      fun b => by show (R7 b).read 22#5 = _; rw [ag b 22#5 (by decide), h22 b],
      fun b => by show (R7 b).read 20#5 = _; rw [ag b 20#5 (by decide), h20 b]⟩
    (fun b j hj => ag b j hj)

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

/-- The token's end after the tag length at `j2`, as `parseMake` requires it. -/
def TailOk (p : DrvArgs) (kind j2 : Nat) : Prop :=
  (kind ≠ 2 ∧ tb p j2 = 0#8) ∨
    (kind = 2 ∧ tb p j2 = 0x3a#8 ∧ (tb p (j2 + 1) = 0x6f#8 ∨ tb p (j2 + 1) = 0x73#8) ∧
      tb p (j2 + 2) = 0#8)

/-- The direction bit `x10`: `1` for `initd:…:s`. -/
def dirB (p : DrvArgs) (kind j2 : Nat) : Bool := decide (kind = 2) && decide (tb p (j2 + 1) = 0x73#8)

theorem b_z32' : ∀ c : BitVec 8, ((zb8 c).setWidth 32 == 0#32) = decide (c = 0#8) :=
  byte_all (by decide +kernel)

theorem cbnz_w (s : State) (off : BitVec 64) (d : BitVec 5) (c : BitVec 8) (hd : (d == 31#5) = false)
    (h : s.regs.read d = zb8 c) :
    execInstPure (.cbz .W32 true (.gpr d) off) s
      = { s with pc := if c = 0#8 then s.pc + 4#64 else s.pc + off } := by
  rw [Q786.exec_cbnz32]
  congr 1
  rw [w32_zero _ _ _ h hd, b_z32']
  by_cases hc : c = 0#8 <;> simp [hc]

/-- From `0x1001a28` (after the tag length's digits, the byte `tb p j2` in `w9`) to `0x1001a9c`. -/
theorem parse_d {s : Bool → State} (he : TokEntry H E C env p s) (htl : TokLike St)
    (X : Bool → State) (hX : CallInv p s X (tagR p))
    (hpc : ∀ b, (X b).pc = BitVec.ofNat 64 (0x1001000 + 0xa28))
    (j2 : Nat) (hj2 : j2 ≤ (tokStr p).length)
    (hx9 : ∀ b, (X b).regs.read 9#5 = zb8 (tb p j2))
    (hx8 : ∀ b, (X b).regs.read 8#5 = tokAddr p + BitVec.ofNat 64 (j2 + 2))
    (a : Aead) (hx0 : ∀ b, (X b).regs.read 0#5 = aeadAddr a)
    (kind : Nat) (hk : kind ≤ 2) (hx19 : ∀ b, (X b).regs.read 19#5 = BitVec.ofNat 64 kind)
    (hF2 : ∀ Y : Bool → State, CallInv p s Y (tagR p) → (∀ b, (Y b).pc = mainEpilogue) →
      (∀ b, (Y b).regs.read 0#5 = 2#64) → TReach k St Y Q)
    (h : ∀ Y : Bool → State, CallInv p s Y (tagR p) → (∀ b, (Y b).pc = 0x1001a9c#64) →
      Agree [0#5, 8#5, 9#5, 10#5, 11#5, 27#5] X Y → TailOk p kind j2 →
      (∀ b, (Y b).regs.read 27#5 = aeadAddr a) →
      (∀ b, (Y b).regs.read 10#5 = if dirB p kind j2 then 1#64 else 0#64) → TReach k St Y Q) :
    TReach k St X Q := by
  have pX : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (X false).regs.read i = (X true).regs.read i :=
    fun i hi => hX.low.1 i (by simpa [drvSec] using hi)
  let T := tokAddr p
  let c := tb p j2
  -- mov x27, x0
  let R1 : Bool → RegFile := fun b => (X b).regs.write 27#5 (aeadAddr a)
  have pR1 := pubw_any (R := fun b => (X b).regs) pX 27#5 (aeadAddr a)
  refine cstep htl 0xa28 (.logicalShift .W64 .ORR (.gpr 27#5) .xzr (.gpr 0#5) .LSL 0) R1
    (BitVec.ofNat 64 (0x1001000 + (0xa28 + 4))) (fun b => (X b).pstate) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) hX hpc
    (fun b => by rw [exec_movx _ _ _ rfl rfl, hx0 b, hpc b, pc_add4 _ 0xa28 rfl]) pR1 ?_
  intro h1
  let fl := flagsWI .SUBS (zb8 c) 0x03a#12
  refine cstep htl 0xa2c (.addSubImm .W32 .SUBS .xzr (.gpr 9#5) 0x03a#12 false) R1
    (BitVec.ofNat 64 (0x1001000 + (0xa2c + 4))) (fun _ => fl) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) h1 (fun _ => rfl)
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl, pc_add4 _ 0xa2c rfl]
      dsimp only
      rw [show (R1 b).read 9#5 = zb8 c by simp only [R1]; rw [rwn _ _ (by decide)]; exact hx9 b]) pR1 ?_
  intro h2
  let R2 : Bool → RegFile := fun b => (R1 b).write 0#5 2#64
  have pR2 := pubw_any (R := R1) pR1 0#5 2#64
  refine cstep htl 0xa30 (.moveWide .W32 .MOVZ (.gpr 0#5) 0x0002#16 0) R2
    (BitVec.ofNat 64 (0x1001000 + (0xa30 + 4))) (fun _ => fl) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) h2 (fun _ => rfl)
    (fun b => by
      rw [exec_movz32 _ _ _ rfl, pc_add4 _ 0xa30 rfl,
        show (0x0002#16 : BitVec 16).zeroExtend 64 = 2#64 by decide]) pR2 ?_
  intro h3
  by_cases hhi : 58 < c.toNat
  · refine cstep htl 0xa34 (.bCond .HI 0x0000000000000f18#64) R2 mainEpilogue (fun _ => fl) rfl
      (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h3 (fun _ => rfl)
      (fun b => by
        rw [exec_bcond]; dsimp only
        rw [b_hi3a', decide_eq_true hhi, if_pos rfl]; rfl) pR2 ?_
    intro h4
    exact hF2 _ h4 (fun _ => rfl) (fun b => rws _ _ _)
  have hc58 : c.toNat ≤ 58 := by omega
  refine cstep htl 0xa34 (.bCond .HI 0x0000000000000f18#64) R2 (BitVec.ofNat 64 (0x1001000 + (0xa34 + 4)))
    (fun _ => fl) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h3 (fun _ => rfl)
    (fun b => by
      rw [exec_bcond]; dsimp only
      rw [b_hi3a', decide_eq_false hhi]
      simp only [Bool.false_eq_true, if_false]
      rw [pc_add4 _ 0xa34 rfl]) pR2 ?_
  intro h4
  -- mov w10, #1
  let R3 : Bool → RegFile := fun b => (R2 b).write 10#5 1#64
  have pR3 := pubw_any (R := R2) pR2 10#5 1#64
  refine cstep htl 0xa38 (.moveWide .W32 .MOVZ (.gpr 10#5) 0x0001#16 0) R3
    (BitVec.ofNat 64 (0x1001000 + (0xa38 + 4))) (fun _ => fl) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) h4 (fun _ => rfl)
    (fun b => by
      rw [exec_movz32 _ _ _ rfl, pc_add4 _ 0xa38 rfl,
        show (0x0001#16 : BitVec 16).zeroExtend 64 = 1#64 by decide]) pR3 ?_
  intro h5
  -- mov x11, #1
  let R4 : Bool → RegFile := fun b => (R3 b).write 11#5 1#64
  have pR4 := pubw_any (R := R3) pR3 11#5 1#64
  refine cstep htl 0xa3c (.moveWide .W64 .MOVZ (.gpr 11#5) 0x0001#16 0) R4
    (BitVec.ofNat 64 (0x1001000 + (0xa3c + 4))) (fun _ => fl) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) h5 (fun _ => rfl)
    (fun b => by
      rw [exec_movz64 _ _ _ _ rfl, pc_add4 _ 0xa3c rfl,
        show (0x0001#16 : BitVec 16).zeroExtend 64 <<< 0 = 1#64 by decide]) pR4 ?_
  intro h6
  -- lsl x10, x10, x9
  let M : BitVec 64 := shift64 1#64 .LSL (zb8 c).toNat
  let R5 : Bool → RegFile := fun b => (R4 b).write 10#5 M
  have pR5 := pubw_any (R := R4) pR4 10#5 M
  refine cstep htl 0xa40 (.dataProc2 .W64 .LSLV (.gpr 10#5) (.gpr 10#5) (.gpr 9#5)) R5
    (BitVec.ofNat 64 (0x1001000 + (0xa40 + 4))) (fun _ => fl) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) h6 (fun _ => rfl)
    (fun b => by
      rw [exec_lslv _ _ _ _ rfl rfl rfl, pc_add4 _ 0xa40 rfl]
      have e10 : (R4 b).read 10#5 = 1#64 := by simp only [R4, R3]; rw [rwn _ _ (by decide), rws]
      have e9 : (R4 b).read 9#5 = zb8 c := by
        simp only [R4, R3, R2, R1]
        rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]
        exact hx9 b
      dsimp only
      rw [e10, e9]) pR5 ?_
  intro h7
  let R6 : Bool → RegFile := fun b => (R5 b).write 11#5 0x0000100000000001#64
  have pR6 := pubw_any (R := R5) pR5 11#5 0x0000100000000001#64
  refine cstep htl 0xa44 (.moveWide .W64 .MOVK (.gpr 11#5) 0x1000#16 32) R6
    (BitVec.ofNat 64 (0x1001000 + (0xa44 + 4))) (fun _ => fl) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) h7 (fun _ => rfl)
    (fun b => by
      rw [exec_movk64 _ _ _ _ rfl, pc_add4 _ 0xa44 rfl]
      have e11 : (R5 b).read 11#5 = 1#64 := by simp only [R5, R4]; rw [rwn _ _ (by decide), rws]
      dsimp only
      rw [e11, show ((1#64 : BitVec 64) &&& ~~~(0xffff#64 <<< 32)) ||| (0x1000#16 : BitVec 16).zeroExtend 64 <<< 32
        = 0x0000100000000001#64 by decide]) pR6 ?_
  intro h8
  let R7 : Bool → RegFile := fun b => (R6 b).write 11#5 0x0400100000000001#64
  have pR7 := pubw_any (R := R6) pR6 11#5 0x0400100000000001#64
  refine cstep htl 0xa48 (.moveWide .W64 .MOVK (.gpr 11#5) 0x0400#16 48) R7
    (BitVec.ofNat 64 (0x1001000 + (0xa48 + 4))) (fun _ => fl) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) h8 (fun _ => rfl)
    (fun b => by
      rw [exec_movk64 _ _ _ _ rfl, pc_add4 _ 0xa48 rfl]
      have e11 : (R6 b).read 11#5 = 0x0000100000000001#64 := rws _ _ _
      dsimp only
      rw [e11, show ((0x0000100000000001#64 : BitVec 64) &&& ~~~(0xffff#64 <<< 48)) ||| (0x0400#16 : BitVec 16).zeroExtend 64 <<< 48
        = 0x0400100000000001#64 by decide]) pR7 ?_
  intro h9'
  let N : BitVec 64 := M &&& 0x0400100000000001#64
  let ps : PState := { n := N.msb, z := N == 0#64, c := false, v := false }
  refine cstep htl 0xa4c (.logicalShift .W64 .ANDS .xzr (.gpr 10#5) (.gpr 11#5) .LSL 0) R7
    (BitVec.ofNat 64 (0x1001000 + (0xa4c + 4))) (fun _ => ps) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) h9' (fun _ => rfl)
    (fun b => by
      rw [exec_tstr _ _ _ rfl rfl, pc_add4 _ 0xa4c rfl]
      have e11 : (R7 b).read 11#5 = 0x0400100000000001#64 := rws _ _ _
      have e10 : (R7 b).read 10#5 = M := by
        simp only [R7, R6, R5]; rw [rwn _ _ (by decide), rwn _ _ (by decide), rws]
      dsimp only
      rw [e11, e10]) pR7 ?_
  intro h10
  have hz : ConditionHolds .EQ ps = decide (¬ Dl c) := by
    rw [cond_eq_z]; exact b_delim c hc58
  by_cases hdl : Dl c
  case neg =>
    refine cstep htl 0xa50 (.bCond .EQ 0x0000000000000efc#64) R7 mainEpilogue (fun _ => ps) rfl
      (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h10 (fun _ => rfl)
      (fun b => by
        rw [exec_bcond]; dsimp only
        rw [hz, decide_eq_true hdl, if_pos rfl]; rfl) pR7 ?_
    intro h11
    exact hF2 _ h11 (fun _ => rfl) (fun b => by
      show (R7 b).read 0#5 = _
      simp only [R7, R6, R5, R4, R3]
      rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide),
        rwn _ _ (by decide), rws])
  refine cstep htl 0xa50 (.bCond .EQ 0x0000000000000efc#64) R7 (BitVec.ofNat 64 (0x1001000 + (0xa50 + 4)))
    (fun _ => ps) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h10 (fun _ => rfl)
    (fun b => by
      rw [exec_bcond]; dsimp only
      rw [hz, decide_eq_false (fun h => h hdl)]
      simp only [Bool.false_eq_true, if_false]
      rw [pc_add4 _ 0xa50 rfl]) pR7 ?_
  intro h11
  have ag7 : ∀ b (j : BitVec 5), j ≠ 0#5 → j ≠ 10#5 → j ≠ 11#5 → j ≠ 27#5 → (R7 b).read j = (X b).regs.read j := by
    intro b j n0 n10 n11 n27
    simp only [R7, R6, R5, R4, R3, R2, R1]
    rw [rwn _ _ n11, rwn _ _ n11, rwn _ _ n10, rwn _ _ n11, rwn _ _ n10, rwn _ _ n0, rwn _ _ n27]
  have e0 : ∀ b, (R7 b).read 0#5 = 2#64 := fun b => by
    simp only [R7, R6, R5, R4, R3]
    rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide),
      rwn _ _ (by decide), rws]
  have e27 : ∀ b, (R7 b).read 27#5 = aeadAddr a := fun b => by
    simp only [R7, R6, R5, R4, R3, R2, R1]
    rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide),
      rwn _ _ (by decide), rwn _ _ (by decide), rws]
  have e9 : ∀ b, (R7 b).read 9#5 = zb8 c := fun b => by
    rw [ag7 b 9#5 (by decide) (by decide) (by decide) (by decide)]; exact hx9 b
  have e8 : ∀ b, (R7 b).read 8#5 = T + BitVec.ofNat 64 (j2 + 2) := fun b => by
    rw [ag7 b 8#5 (by decide) (by decide) (by decide) (by decide)]; exact hx8 b
  have e19 : ∀ b, (R7 b).read 19#5 = BitVec.ofNat 64 kind := fun b => by
    rw [ag7 b 19#5 (by decide) (by decide) (by decide) (by decide)]; exact hx19 b
  -- the final `cbnz w9` at `0x1001a98`
  have fin : ∀ (Z : Bool → State) (e : BitVec 8), CallInv p s Z (tagR p) →
      (∀ b, (Z b).pc = BitVec.ofNat 64 (0x1001000 + 0xa98)) → (∀ b, (Z b).regs.read 9#5 = zb8 e) →
      (∀ b (j : BitVec 5), j ≠ 9#5 → j ≠ 10#5 → (Z b).regs.read j = (R7 b).read j) →
      (∀ b, (Z b).regs.read 10#5 = if dirB p kind j2 then 1#64 else 0#64) →
      (e = 0#8 → TailOk p kind j2) → TReach k St Z Q := by
    intro Z e hZ hpZ h9Z agZ h10Z htail
    have pZ : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (Z false).regs.read i = (Z true).regs.read i :=
      fun i hi => hZ.low.1 i (by simpa [drvSec] using hi)
    by_cases he0 : e = 0#8
    · refine cstep htl 0xa98 (.cbz .W32 true (.gpr 9#5) 0x0000000000000eb4#64) (fun b => (Z b).regs)
        0x1001a9c#64 (fun b => (Z b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
        (by decide) hZ hpZ
        (fun b => by rw [cbnz_w _ _ _ e rfl (h9Z b), if_pos he0, hpZ b]; rfl) pZ ?_
      intro hY
      refine h _ hY (fun _ => rfl) (fun b j hj => ?_) (htail he0) (fun b => ?_) h10Z
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
        obtain ⟨n0, n8, n9, n10, n11, n27⟩ := hj
        show (Z b).regs.read j = _
        rw [agZ b j n9 n10, ag7 b j n0 n10 n11 n27]
      · show (Z b).regs.read 27#5 = _
        rw [agZ b 27#5 (by decide) (by decide), e27 b]
    · refine cstep htl 0xa98 (.cbz .W32 true (.gpr 9#5) 0x0000000000000eb4#64) (fun b => (Z b).regs)
        mainEpilogue (fun b => (Z b).pstate) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
        (by decide) hZ hpZ
        (fun b => by rw [cbnz_w _ _ _ e rfl (h9Z b), if_neg he0, hpZ b]; rfl) pZ ?_
      intro hY
      exact hF2 _ hY (fun _ => rfl) (fun b => by
        show (Z b).regs.read 0#5 = _
        rw [agZ b 0#5 (by decide) (by decide), e0 b])
  let fk := flagsWI .SUBS (BitVec.ofNat 64 kind) 0x002#12
  refine cstep htl 0xa54 (.addSubImm .W32 .SUBS .xzr (.gpr 19#5) 0x002#12 false) R7
    (BitVec.ofNat 64 (0x1001000 + (0xa54 + 4))) (fun _ => fk) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) h11 (fun _ => rfl)
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl, pc_add4 _ 0xa54 rfl]
      dsimp only
      rw [e19 b]) pR7 ?_
  intro h12
  have hk2 : ConditionHolds .NE fk = decide (kind ≠ 2) := k_ne kind hk 2 (by decide)
  by_cases hk2' : kind = 2
  case neg =>
    refine cstep htl 0xa58 (.bCond .NE 0x000000000000003c#64) R7 (BitVec.ofNat 64 (0x1001000 + 0xa94))
      (fun _ => fk) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h12 (fun _ => rfl)
      (fun b => by
        rw [exec_bcond]; dsimp only
        rw [hk2, decide_eq_true hk2', if_pos rfl]; rfl) pR7 ?_
    intro h13
    let R8 : Bool → RegFile := fun b => (R7 b).write 10#5 0#64
    have pR8 := pubw_any (R := R7) pR7 10#5 0#64
    refine cstep htl 0xa94 (.logicalShift .W32 .ORR (.gpr 10#5) .xzr .xzr .LSL 0) R8
      (BitVec.ofNat 64 (0x1001000 + (0xa94 + 4))) (fun _ => fk) rfl (by decide) (by decide)
      (by simp) rfl (fun _ _ => rfl) (by decide) h13 (fun _ => rfl)
      (fun b => by rw [Q786.exec_movwzr _ _ rfl, pc_add4 _ 0xa94 rfl]) pR8 ?_
    intro h14
    refine fin _ c h14 (fun _ => rfl) (fun b => by show (R8 b).read 9#5 = _; simp only [R8]; rw [rwn _ _ (by decide)]; exact e9 b)
      (fun b j n9 n10 => by show (R8 b).read j = _; simp only [R8]; rw [rwn _ _ n10])
      (fun b => by
        show (R8 b).read 10#5 = _
        rw [rws]; simp [dirB, hk2']) (fun hc0 => Or.inl ⟨hk2', hc0⟩)
  refine cstep htl 0xa58 (.bCond .NE 0x000000000000003c#64) R7 (BitVec.ofNat 64 (0x1001000 + (0xa58 + 4)))
    (fun _ => fk) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h12 (fun _ => rfl)
    (fun b => by
      rw [exec_bcond]; dsimp only
      rw [hk2, decide_eq_false (fun h => h hk2')]
      simp only [Bool.false_eq_true, if_false]
      rw [pc_add4 _ 0xa58 rfl]) pR7 ?_
  intro h13
  refine cstep htl 0xa5c (.addSubImm .W32 .SUBS .xzr (.gpr 9#5) 0x03a#12 false) R7
    (BitVec.ofNat 64 (0x1001000 + (0xa5c + 4))) (fun _ => fl) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) h13 (fun _ => rfl)
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl, pc_add4 _ 0xa5c rfl]
      dsimp only
      rw [e9 b]) pR7 ?_
  intro h14
  by_cases hcol : c = 0x3a#8
  case neg =>
    refine cstep htl 0xa60 (.bCond .NE 0x0000000000000eec#64) R7 mainEpilogue
      (fun _ => fl) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h14 (fun _ => rfl)
      (fun b => by
        rw [exec_bcond]; dsimp only
        rw [b_ne3a, decide_eq_true hcol, if_pos rfl]; rfl) pR7 ?_
    intro h15
    exact hF2 _ h15 (fun _ => rfl) e0
  refine cstep htl 0xa60 (.bCond .NE 0x0000000000000eec#64) R7 (BitVec.ofNat 64 (0x1001000 + (0xa60 + 4)))
    (fun _ => fl) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h14 (fun _ => rfl)
    (fun b => by
      rw [exec_bcond]; dsimp only
      rw [b_ne3a, decide_eq_false (fun h => h hcol)]
      simp only [Bool.false_eq_true, if_false]
      rw [pc_add4 _ 0xa60 rfl]) pR7 ?_
  intro h15
  have hj2lt : j2 < (tokStr p).length := tb_lt_of_nz hj2 (by rw [show tb p j2 = c from rfl, hcol]; decide)
  -- ldurb w9, [x8, #-1]
  let d := tb p (j2 + 1)
  refine cldr htl 0xa64 .W32 .B8 9#5 (.UnscaledOffset (.gpr 8#5) 0xffffffffffffffff#64)
    (T + BitVec.ofNat 64 (j2 + 1)) (zb8 d) rfl
    (by decide) (by decide) rfl (by decide) (by decide) h15 (fun _ => rfl)
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((8#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      show ((R7 b).read 8#5 + 0xffffffffffffffff#64, none) = _
      rw [e8 b, show j2 + 2 = (j2 + 1) + 1 by omega, addr_pred])
    (fun b => (tok_mem he h15 b (j2 + 1) (by omega)).2)
    (fun b => by
      simp only [ldVal, Mem.readSized]; rw [(tok_mem he h15 b (j2 + 1) (by omega)).1]; exact zx_ldb _) ?_
  intro h16
  let R9 : Bool → RegFile := fun b => (R7 b).write 9#5 (zb8 d)
  have pR9 := pubw_any (R := R7) pR7 9#5 (zb8 d)
  let fs := flagsWI .SUBS (zb8 d) 0x073#12
  -- the last part from `0x1001a78`: `cmp w9, #'s'; ldrb w9, [x8]; cset; b`
  have last : ∀ Z : Bool → State, CallInv p s Z (tagR p) →
      (∀ b, (Z b).pc = BitVec.ofNat 64 (0x1001000 + 0xa78)) → (∀ b, (Z b).regs = R9 b) →
      (d = 0x6f#8 ∨ d = 0x73#8) → TReach k St Z Q := by
    intro Z hZ hpZ hrZ hd
    have pZ : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (Z false).regs.read i = (Z true).regs.read i :=
      fun i hi => by rw [hrZ false, hrZ true]; exact pR9 i hi
    refine cstep htl 0xa78 (.addSubImm .W32 .SUBS .xzr (.gpr 9#5) 0x073#12 false) (fun b => (Z b).regs)
      (BitVec.ofNat 64 (0x1001000 + (0xa78 + 4))) (fun _ => fs) rfl (by decide) (by decide)
      (by simp) rfl (fun _ _ => rfl) (by decide) hZ hpZ
      (fun b => by
        rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl, hpZ b, pc_add4 _ 0xa78 rfl, hrZ b, rws]) pZ ?_
    intro hA
    have hj21 : j2 + 1 < (tokStr p).length :=
      tb_lt_of_nz (by omega) (by rcases hd with h | h <;> rw [show tb p (j2 + 1) = d from rfl, h] <;> decide)
    let e := tb p (j2 + 2)
    refine cldr htl 0xa7c .W32 .B8 9#5 (.Offset (.gpr 8#5) 0#64) (T + BitVec.ofNat 64 (j2 + 2))
      (zb8 e) rfl (by decide) (by decide) rfl (by decide) (by decide) hA (fun _ => rfl)
      (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
      (fun b => by
        simp only [evalAddrMode, CpuState.readReg64, show ((8#5 : BitVec 5) == 31#5) = false from rfl,
          Bool.false_eq_true, if_false]
        show ((Z b).regs.read 8#5 + 0#64, none) = _
        rw [hrZ b, BitVec.add_zero]
        simp only [R9]; rw [rwn _ _ (by decide), e8 b])
      (fun b => (tok_mem he hA b (j2 + 2) (by omega)).2)
      (fun b => by
        simp only [ldVal, Mem.readSized]; rw [(tok_mem he hA b (j2 + 2) (by omega)).1]; exact zx_ldb _) ?_
    intro hB
    let dv : BitVec 64 := if dirB p kind j2 then 1#64 else 0#64
    let RB : Bool → RegFile := fun b => ((Z b).regs.write 9#5 (zb8 e)).write 10#5 dv
    have pRB : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (RB false).read i = (RB true).read i :=
      pubw_any (R := fun b => (Z b).regs.write 9#5 (zb8 e)) (pubw_any (R := fun b => (Z b).regs) pZ 9#5 _) 10#5 dv
    refine cstep htl 0xa80 (.condSelect .W32 .CSINC (.gpr 10#5) .xzr .xzr .NE) RB
      (BitVec.ofNat 64 (0x1001000 + (0xa80 + 4))) (fun _ => fs) rfl (by decide) (by decide)
      (by simp) rfl (fun _ _ => rfl) (by decide) hB (fun _ => rfl)
      (fun b => by
        rw [exec_csinczz _ _ _ rfl, pc_add4 _ 0xa80 rfl]
        have hv : (if ConditionHolds .NE fs = true then (0#64 : BitVec 64) else 1#64) = dv := by
          rw [b_ne73]
          by_cases hs : d = 0x73#8
          · simp [dv, dirB, hk2', hs, show tb p (j2 + 1) = d from rfl]
          · simp [dv, dirB, hk2', hs, show tb p (j2 + 1) = d from rfl]
        dsimp only
        rw [hv]) pRB ?_
    intro hC'
    refine cstep htl 0xa84 (.b 0x0000000000000014#64) RB (BitVec.ofNat 64 (0x1001000 + 0xa98))
      (fun _ => fs) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) hC' (fun _ => rfl)
      (fun b => by rw [Q786.exec_b]; rfl) pRB ?_
    intro hD
    refine fin _ e hD (fun _ => rfl)
      (fun b => by show (RB b).read 9#5 = _; simp only [RB]; rw [rwn _ _ (by decide), rws])
      (fun b j n9 n10 => by
        show (RB b).read j = _
        simp only [RB]; rw [rwn _ _ n10, rwn _ _ n9, hrZ b]; simp only [R9]; rw [rwn _ _ n9])
      (fun b => rws _ _ _)
      (fun he0 => Or.inr ⟨hk2', hcol, hd, he0⟩)
  refine cstep htl 0xa68 (.addSubImm .W32 .SUBS .xzr (.gpr 9#5) 0x073#12 false) R9
    (BitVec.ofNat 64 (0x1001000 + (0xa68 + 4))) (fun _ => fs) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) h16 (fun _ => rfl)
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl, pc_add4 _ 0xa68 rfl]
      dsimp only
      rw [show (R9 b).read 9#5 = zb8 d from rws _ _ _]) pR9 ?_
  intro h17
  by_cases hs : d = 0x73#8
  · refine cstep htl 0xa6c (.bCond .EQ 0x000000000000000c#64) R9 (BitVec.ofNat 64 (0x1001000 + 0xa78))
      (fun _ => fs) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h17 (fun _ => rfl)
      (fun b => by
        rw [exec_bcond]; dsimp only
        rw [b_eq73, decide_eq_true hs, if_pos rfl]; rfl) pR9 ?_
    intro h18
    exact last _ h18 (fun _ => rfl) (fun _ => rfl) (Or.inr hs)
  refine cstep htl 0xa6c (.bCond .EQ 0x000000000000000c#64) R9 (BitVec.ofNat 64 (0x1001000 + (0xa6c + 4)))
    (fun _ => fs) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h17 (fun _ => rfl)
    (fun b => by
      rw [exec_bcond]; dsimp only
      rw [b_eq73, decide_eq_false hs]
      simp only [Bool.false_eq_true, if_false]
      rw [pc_add4 _ 0xa6c rfl]) pR9 ?_
  intro h18
  let fo := flagsWI .SUBS (zb8 d) 0x06f#12
  refine cstep htl 0xa70 (.addSubImm .W32 .SUBS .xzr (.gpr 9#5) 0x06f#12 false) R9
    (BitVec.ofNat 64 (0x1001000 + (0xa70 + 4))) (fun _ => fo) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) h18 (fun _ => rfl)
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl, pc_add4 _ 0xa70 rfl]
      dsimp only
      rw [show (R9 b).read 9#5 = zb8 d from rws _ _ _]) pR9 ?_
  intro h19
  by_cases ho : d = 0x6f#8
  case neg =>
    refine cstep htl 0xa74 (.bCond .NE 0x0000000000000ed8#64) R9 mainEpilogue
      (fun _ => fo) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h19 (fun _ => rfl)
      (fun b => by
        rw [exec_bcond]; dsimp only
        rw [b_ne6f, decide_eq_true ho, if_pos rfl]; rfl) pR9 ?_
    intro h20
    exact hF2 _ h20 (fun _ => rfl) (fun b => by
      show (R9 b).read 0#5 = _; simp only [R9]; rw [rwn _ _ (by decide)]; exact e0 b)
  refine cstep htl 0xa74 (.bCond .NE 0x0000000000000ed8#64) R9 (BitVec.ofNat 64 (0x1001000 + 0xa78))
    (fun _ => fo) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h19 (fun _ => rfl)
    (fun b => by
      rw [exec_bcond]; dsimp only
      rw [b_ne6f, decide_eq_false (fun h => h ho)]
      simp only [Bool.false_eq_true, if_false]
      rw [show BitVec.ofNat 64 (0x1001000 + (0xa70 + 4)) + 4#64 = BitVec.ofNat 64 (0x1001000 + 0xa78) by decide]) pR9 ?_
  intro h20
  exact last _ h20 (fun _ => rfl) (fun _ => rfl) (Or.inl ho)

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

/-- The context-making kind: `0` `new`, `1` `init`, `2` `initd`. -/
def mkOf : Nat → Bool → Make
  | 0, _ => .new
  | 1, _ => .init
  | _, d => .initd d

/-- The state after the parse, at `0x1001a9c`. -/
structure PAt (p : DrvArgs) (s Y : Bool → State) (kind : Nat) (a : Aead) (K T : Nat) (dir : Bool) : Prop where
  inv : CallInv p s Y (tagR p)
  pc : ∀ b, (Y b).pc = 0x1001a9c#64
  cs : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 19#5 → i ≠ 23#5 → i ≠ 24#5 →
    i ≠ 26#5 → i ≠ 27#5 → i ≠ 28#5 → (Y b).regs.read i = (s b).regs.read i
  x13 : ∀ b, (Y b).regs.read 13#5 = BitVec.ofNat 64 p.i
  x19 : ∀ b, (Y b).regs.read 19#5 = BitVec.ofNat 64 kind
  x27 : ∀ b, (Y b).regs.read 27#5 = aeadAddr a
  x28 : ∀ b, (Y b).regs.read 28#5 = BitVec.ofNat 64 K
  x26 : ∀ b, (Y b).regs.read 26#5 = BitVec.ofNat 64 T
  x10 : ∀ b, (Y b).regs.read 10#5 = if dir then 1#64 else 0#64
  kle2 : kind ≤ 2
  dirk : dir = true → kind = 2
  spec : parseTok p.tok = some (.make (mkOf kind dir) a K T)
  kle : K ≤ maxLen
  tle : T ≤ maxLen

theorem tb_pre {lit r : Bytes} (h : tokStr p = lit ++ r) (j : Nat) (hj : j < lit.length) :
    tb p j = lit.getD j 0#8 := by
  unfold tb
  rw [h, List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_left hj,
    List.getD_eq_getElem?_getD]

/-- The epilogue with `w0 = 2` (the malformed-token exit), as q804 `Slotop.exit2`. -/
theorem exit2' {k : State → State} (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    {s : Bool → State} (he : TokEntry H E C env p s) {U : Bool → State} (hU : CallInv p s U (tagR p))
    (hpc : ∀ b, (U b).pc = mainEpilogue) (h0 : ∀ b, (U b).regs.read 0#5 = 2#64) :
    TReach k (fun b => TokStop (s b)) U (Q810D.TokGoalX H E C env p s) := by
  have h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h48⟩ :=
      tokEntry_drvMem he false
    exact h48
  refine TReach.done (fun b => Or.inl ⟨(hU.good b).2.1, ?_, Or.inr (hpc b)⟩)
    (epi_goal_R hH hE he (fun a h => tagR_locals h48 h) hU hpc ((h0 false).trans (h0 true).symm))
  rw [hU.sp b, (tokEntry_drvMem he b).2.1]

/-- The parse, generic in the keyword: `o = kind + 3` the keyword's end, `m`/`isInitd` the spec's
`parseMake` arguments. -/
theorem new_parse_gen {k : State → State} (hH : HeapOk_v2 (kernelProgram k) H)
    (hE : ErrOk (kernelProgram k) H E) (hC : CtxOk (kernelProgram k) H E C)
    {s : Bool → State} (he : TokEntry H E C env p s)
    (V : Bool → State) (hV : DAt p s (slot p) 0x100190c#64 V)
    (kind : Nat) (hk : kind = if tb p 0 = 0x6e#8 then 0 else if tb p 4 = 0x64#8 then 2 else 1)
    (h4 : tb p 0 ≠ 0x6e#8 → 4 ≤ (tokStr p).length)
    (hcol : tb p (kind + 3) = 0x3a#8) (hol : kind + 3 ≤ (tokStr p).length)
    (m : Bool → Make) (hm : ∀ d, m (decide (kind = 2) && d) = mkOf kind (decide (kind = 2) && d))
    (hp : parseTok p.tok = parseMake m (decide (kind = 2)) ((tokStr p).drop (kind + 3)))
    (h : ∀ (a : Aead) (K T : Nat) (dir : Bool) (Y : Bool → State), PAt p s Y kind a K T dir →
      TReach k (fun b => TokStop (s b)) Y (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  have hda := tokEntry_drvAt he
  have hd := tokEntry_drvMem he
  have h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h48⟩ := hd false
    exact h48
  have hal : p.sp.toNat % 16 = 0 := (stack_facts (hd false)).2.2.2
  have hRL : ∀ a, tagR p a → MainLocals p a := fun a h => tagR_locals h48 h
  have hV' : CallInv p s V (tagR p) := callInv_monoR hV.inv (fun a h => Or.inl h)
  have hF : ∀ Y : Bool → State, CallInv p s Y (tagR p) → (∀ b, (Y b).pc = 0x1002948#64) →
      TReach k (fun b => TokStop (s b)) Y (Q810D.TokGoalX H E C env p s) :=
    fun Y hY hpY => malformed_R hH hE he hRL hY hpY
  have hF2 : ∀ Y : Bool → State, CallInv p s Y (tagR p) → (∀ b, (Y b).pc = mainEpilogue) →
      (∀ b, (Y b).regs.read 0#5 = 2#64) → TReach k (fun b => TokStop (s b)) Y (Q810D.TokGoalX H E C env p s) :=
    fun Y hY hpY h0 => exit2' hH hE he hY hpY h0
  have hk2 : kind ≤ 2 := by rw [hk]; split <;> (try split) <;> omega
  have csV : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 27#5 →
      (V b).regs.read i = (s b).regs.read i := fun b i a1 a2 a3 => hV.cs b i a1 a2 a3
  have v20 : ∀ b, (V b).regs.read 20#5 = 10#64 := fun b =>
    (csV b 20#5 (by decide) (by decide) (by decide)).trans (hda b).2.2.1
  have v21 : ∀ b, (V b).regs.read 21#5 = 0x10000000000#64 := fun b =>
    (csV b 21#5 (by decide) (by decide) (by decide)).trans ((hda b).2.2.2.1.trans (by rw [maxLen_eq]))
  have v22 : ∀ b, (V b).regs.read 22#5 = 0x199999999999999a#64 := fun b =>
    (csV b 22#5 (by decide) (by decide) (by decide)).trans (hda b).2.2.2.2.1
  have v24 : ∀ b, (V b).regs.read 24#5 = BitVec.ofNat 64 p.i := fun b =>
    (csV b 24#5 (by decide) (by decide) (by decide)).trans (hda b).2.2.2.2.2.1
  refine parse_a he htl V hV' (fun b => hV.pc b) hV.x27 (BitVec.ofNat 64 p.i) v24 kind hk h4 ?_
  intro Y1 hY1 hp1 ag1 h19 h23 h26
  have c1 : ∀ b (i : BitVec 5), i ∉ [8#5, 9#5, 19#5, 23#5, 26#5] → (Y1 b).regs.read i = (V b).regs.read i :=
    fun b i hi => ag1 b i hi
  refine parse_b hC he htl hal Y1 hY1 hp1 (kind + 3) hcol hol
    (fun b => (c1 b 27#5 (by decide)).trans (hV.x27 b)) h23 (BitVec.ofNat 64 p.i) h26
    (fun b => (c1 b 20#5 (by decide)).trans (v20 b)) (fun b => (c1 b 21#5 (by decide)).trans (v21 b))
    (fun b => (c1 b 22#5 (by decide)).trans (v22 b)) hF ?_
  intro a Y2 ha hc2 hK h0 h13 hcs2 h24
  have hlK := hK.ilt
  refine k_loop htl (tokStr p).length (kind + 3 + 3) 0 Y2 (by omega) hK hF ?_
  intro K j1 hdK hij hjl hnd Y3 hY3 hp3 ag3 hm3 h28 h9 h8 h10 hKle
  refine parse_c he htl Y3 hY3 hp3 j1 hjl h10 h9 h8
    (fun b => (ag3 b 20#5 (by decide)).trans (hK.x20 b)) (fun b => (ag3 b 21#5 (by decide)).trans (hK.x21 b))
    (fun b => (ag3 b 22#5 (by decide)).trans (hK.x22 b)) hF ?_
  intro Y4 hcolj1 hT ag4
  refine t_loop htl (tokStr p).length (j1 + 1) 0 Y4 (by omega) hT hF ?_
  intro T j2 hdT hij2 hj2l hnd2 Y5 hY5 hp5 ag5 hm5 h26' h9' h8' hTle
  -- registers through the loops
  have g45 : ∀ b (i : BitVec 5), i ∉ [8#5, 9#5, 10#5, 11#5, 12#5, 26#5, 28#5] →
      (Y5 b).regs.read i = (Y2 b).regs.read i := by
    intro b i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    obtain ⟨n8, n9, n10, n11, n12, n26, n28⟩ := hi
    rw [ag5 b i (by simp [n8, n9, n10, n26]), ag4 b i (by simp [n9, n10, n26]),
      ag3 b i (by simp [n8, n9, n10, n11, n12, n28])]
  refine parse_d he htl Y5 hY5 hp5 j2 hj2l h9' h8' a
    (fun b => (g45 b 0#5 (by decide)).trans (h0 b)) kind hk2
    (fun b => (g45 b 19#5 (by decide)).trans ((hcs2 b 19#5 (by decide) (by decide) (by decide) (by decide)).trans (h19 b)))
    hF2 ?_
  intro Y6 hY6 hp6 ag6 htail h27 h10'
  have g6 : ∀ b (i : BitVec 5), i ∉ [0#5, 8#5, 9#5, 10#5, 11#5, 12#5, 26#5, 27#5, 28#5] →
      (Y6 b).regs.read i = (Y2 b).regs.read i := by
    intro b i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    obtain ⟨n0, n8, n9, n10, n11, n12, n26, n27, n28⟩ := hi
    rw [ag6 b i (by simp [n0, n8, n9, n10, n11, n27]), g45 b i (by simp [n8, n9, n10, n11, n12, n26, n28])]
  have hspec := make_spec (o := kind + 3) (m := m) (isInitd := decide (kind = 2)) hp hcol ha hc2 hK.dig hdK
    hcolj1 hjl hT.dig hdT hj2l (by
      rcases htail with ⟨n2, e⟩ | ⟨e2, e⟩
      · exact Or.inl ⟨decide_eq_false n2, e⟩
      · exact Or.inr ⟨decide_eq_true e2, e⟩)
  refine h a K T (dirB p kind j2) Y6 ⟨hY6, hp6, fun b i a1 a2 n19 n23 n24 n26 n27 n28 => ?_, fun b => ?_,
    fun b => ?_, h27, fun b => ?_, fun b => ?_, h10', hk2, fun hd => ?_, ?_, hKle, hTle⟩
  · have n0 : i ≠ 0#5 := by intro e; subst e; simp at a1
    have n8 : i ≠ 8#5 := by intro e; subst e; simp at a1
    have n9 : i ≠ 9#5 := by intro e; subst e; simp at a1
    have n10 : i ≠ 10#5 := by intro e; subst e; simp at a1
    have n11 : i ≠ 11#5 := by intro e; subst e; simp at a1
    have n12 : i ≠ 12#5 := by intro e; subst e; simp at a1
    rw [g6 b i (by simp [n0, n8, n9, n10, n11, n12, n26, n27, n28]), hcs2 b i a1 a2 n24 n28,
      c1 b i (by simp [n8, n9, n19, n23, n26])]
    exact csV b i a1 a2 n27
  · rw [g6 b 13#5 (by decide), h13 b]
  · rw [g6 b 19#5 (by decide), hcs2 b 19#5 (by decide) (by decide) (by decide) (by decide), h19 b]
  · rw [ag6 b 28#5 (by decide), ag5 b 28#5 (by decide), ag4 b 28#5 (by decide), h28 b]
  · rw [ag6 b 26#5 (by decide), h26' b]
  · unfold dirB at hd; simp only [Bool.and_eq_true, decide_eq_true_eq] at hd; exact hd.1
  · rw [hspec]
    show some (Tok.make (m (decide (kind = 2) && decide (tb p (j2 + 1) = 0x73#8))) a K T) = _
    rw [hm]
    rfl

/-- **The parse** of `new:`/`init:`/`initd:`. -/
theorem new_parse {k : State → State} (hH : HeapOk_v2 (kernelProgram k) H)
    (hE : ErrOk (kernelProgram k) H E) (hC : CtxOk (kernelProgram k) H E C)
    {s : Bool → State} (he : TokEntry H E C env p s)
    (V : Bool → State) (hV : DAt p s (slot p) 0x100190c#64 V)
    (hpre : Pre p 4 litNew ∨ Pre p 5 litInit ∨ Pre p 6 litInitd)
    (h : ∀ (kind : Nat) (a : Aead) (K T : Nat) (dir : Bool) (Y : Bool → State), PAt p s Y kind a K T dir →
      TReach k (fun b => TokStop (s b)) Y (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) V (Q810D.TokGoalX H E C env p s) := by
  rcases hpre with hp | hp | hp
  · obtain ⟨r, hr⟩ := tokStr_pre (lit := litNew) rfl (by decide) hp
    have hl : (tokStr p).length = 4 + r.length := by rw [hr]; simp [litNew]; omega
    have t0 : tb p 0 = 0x6e#8 := by rw [tb_pre hr 0 (by decide)]; rfl
    have t3 : tb p 3 = 0x3a#8 := by rw [tb_pre hr 3 (by decide)]; rfl
    refine new_parse_gen hH hE hC he V hV 0 (by rw [t0]; rfl) (fun h => absurd t0 h) t3 (by omega)
      (fun _ => .new) (fun _ => rfl) ?_ (h 0)
    rw [parse_new hr, hr]
    rfl
  · obtain ⟨r, hr⟩ := tokStr_pre (lit := litInit) rfl (by decide) hp
    have hl : (tokStr p).length = 5 + r.length := by rw [hr]; simp [litInit]; omega
    have t0 : tb p 0 = 0x69#8 := by rw [tb_pre hr 0 (by decide)]; rfl
    have t4 : tb p 4 = 0x3a#8 := by rw [tb_pre hr 4 (by decide)]; rfl
    refine new_parse_gen hH hE hC he V hV 1 (by rw [t0, t4]; rfl) (fun _ => by omega) t4 (by omega)
      (fun _ => .init) (fun _ => rfl) ?_ (h 1)
    rw [parse_init hr, hr]
    rfl
  · obtain ⟨r, hr⟩ := tokStr_pre (lit := litInitd) rfl (by decide) hp
    have hl : (tokStr p).length = 6 + r.length := by rw [hr]; simp [litInitd]; omega
    have t0 : tb p 0 = 0x69#8 := by rw [tb_pre hr 0 (by decide)]; rfl
    have t4 : tb p 4 = 0x64#8 := by rw [tb_pre hr 4 (by decide)]; rfl
    have t5 : tb p 5 = 0x3a#8 := by rw [tb_pre hr 5 (by decide)]; rfl
    refine new_parse_gen hH hE hC he V hV 2 (by rw [t0, t4]; rfl) (fun _ => by omega) t5 (by omega)
      .initd (fun _ => rfl) ?_ (h 2)
    rw [parse_initd hr, hr]
    rfl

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

theorem xi_of_callInv {p : DrvArgs} {s₀ U : Bool → State} {R : BitVec 64 → Prop}
    (h : CallInv p s₀ U R) : XI (drvSec p false) U :=
  ⟨h.good, h.il, h.envok, h.low⟩

theorem xi_mono {S S' : Secrets} {U : Bool → State} (h : XI S U) (hs : S.Sub S') : XI S' U :=
  ⟨h.good, h.il, h.envok, lowEq_mono hs h.low⟩

/-- `CallInv` re-based at the current pair, from `XI` with the token's secrets. -/
theorem callInv_of_xi {p : DrvArgs} {U : Bool → State} (h : XI (drvSec p false) U)
    (hsp : ∀ b, (U b).sp = p.sp) : CallInv p U U (fun _ => False) :=
  ⟨h.good, h.il, hsp, h.envok, fun b => memFrame_refl _ _, fun _ _ => ⟨rfl, rfl⟩, fun _ => rfl,
    fun _ => rfl, h.low⟩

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

/-- One instruction under `XI`, with the next pair given. -/
theorem xstep {S : Secrets} {T : Bool → State} (htl : TokLike St) (o : Nat) (i : Instr)
    (eff : List Effect) (U : Bool → State)
    (hdec : decode (word o) = some i) (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0)
    (hi : i ≠ .system false 0#16)
    (hnl : BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue)
    (hX : XI S T) (hpc : ∀ b, (T b).pc = BitVec.ofNat 64 (0x1001000 + o))
    (hx : ∀ b, execInstPure i (T b) = U b) (he : ∀ b, instEffects (T b) (U b) i = eff)
    (hc : Clean eff) (h : TReach k St U Q) : TReach k St T Q :=
  tstep _ o i eff (fun b _ => U b) hdec rfl ho h4 hi hX.good hpc
    (fun b => not_stop htl (hX.good b).2.1 (by rw [hpc b]; exact hnl.1) (by rw [hpc b]; exact hnl.2))
    hx he hc h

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

theorem exec_stpPre (s : State) (a c : BitVec 5) (off ea : BitVec 64)
    (ha : (a == 31#5) = false) (hc : (c == 31#5) = false)
    (hal : s.spAligned = true) (hea : s.sp + off = ea)
    (hw1 : RwN s.mem ea 8) (hw2 : RwN s.mem (ea + 8#64) 8) :
    execInstPure (.stp .W64 (.gpr a) (.gpr c) (.PreIndex .sp off)) s
      = { s with mem := (s.mem.write64 ea (s.regs.read a)).write64 (ea + 8#64) (s.regs.read c),
                 sp := ea, pc := s.pc + 4#64 } := by
  simp only [execInstPure, execStp, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, hal,
    evalAddrMode, CpuState.readReg64, hea, MemWidth.bytes, canWrite_rw hw1, canWrite_rw hw2,
    Bool.and_self, Bool.not_true, Bool.false_eq_true, if_false, ha, hc, Mem.writeSized,
    CpuState.setMem, CpuState.advancePC, CpuState.writeReg64]

theorem eff_stpPre (s s' : State) (a c : BitVec 5) (off ea : BitVec 64) (hdit : s.dit = true)
    (hal : s.spAligned = true) (hea : s.sp + off = ea)
    (hw1 : RwN s.mem ea 8) (hw2 : RwN s.mem (ea + 8#64) 8) :
    instEffects s s' (.stp .W64 (.gpr a) (.gpr c) (.PreIndex .sp off))
      = [.memWrite ea 8, .memWrite (ea + 8#64) 8] := by
  have h2 : s.mem.canWrite (ea + BitVec.ofNat 64 8) 8 = true := canWrite_rw hw2
  simp only [instEffects, hdit, isDitCovered, Bool.and_true, if_true, instEffectsBase,
    checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, hal, evalAddrMode,
    CpuState.readReg64, hea, pairMemWidth, MemWidth.bytes, canWrite_rw hw1, h2, Bool.and_self,
    Bool.not_true, Bool.false_eq_true, if_false]

theorem exec_ldpPost (s : State) (d1 d2 : BitVec 5) (off : BitVec 64)
    (h1 : (d1 == 31#5) = false) (h2 : (d2 == 31#5) = false)
    (hal : s.spAligned = true)
    (hr1 : RwN s.mem s.sp 8) (hr2 : RwN s.mem (s.sp + 8#64) 8) :
    execInstPure (.ldp .W64 false (.gpr d1) (.gpr d2) (.PostIndex .sp off)) s
      = { s with regs := (s.regs.write d1 (s.mem.read64 s.sp)).write d2 (s.mem.read64 (s.sp + 8#64)),
                 sp := s.sp + off, pc := s.pc + 4#64 } := by
  simp only [execInstPure, execLdp, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, hal,
    evalAddrMode, CpuState.readReg64, MemWidth.bytes, canRead_rw hr1, canRead_rw hr2,
    Bool.and_self, Bool.not_true, Bool.false_eq_true, if_false, Mem.readSized,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, h1, h2]
  try rfl

theorem eff_ldpPost (s s' : State) (d1 d2 : BitVec 5) (off : BitVec 64) (hdit : s.dit = true)
    (hal : s.spAligned = true)
    (hr1 : RwN s.mem s.sp 8) (hr2 : RwN s.mem (s.sp + 8#64) 8) :
    instEffects s s' (.ldp .W64 false (.gpr d1) (.gpr d2) (.PostIndex .sp off))
      = [.memRead s.sp 8, .memRead (s.sp + 8#64) 8] := by
  have h2 : s.mem.canRead (s.sp + BitVec.ofNat 64 8) 8 = true := canRead_rw hr2
  simp only [instEffects, hdit, isDitCovered, Bool.and_true, if_true, instEffectsBase,
    checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, hal, evalAddrMode,
    CpuState.readReg64, pairMemWidth, MemWidth.bytes, canRead_rw hr1, h2, Bool.and_self,
    Bool.not_true, Bool.false_eq_true, if_false]

/-- `csel xd, xn, xm, c`. -/
theorem exec_csel (s : State) (d n m : BitVec 5) (c : CondCode) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.condSelect .W64 .CSEL (.gpr d) (.gpr n) (.gpr m) c) s
      = { s with regs := s.regs.write d (if ConditionHolds c s.pstate then s.regs.read n else s.regs.read m),
                 pc := s.pc + 4#64 } := by
  by_cases hc : ConditionHolds c s.pstate = true <;>
  simp [execInstPure, execCondSelect, CpuState.readReg, CpuState.readReg64, CpuState.writeReg,
    CpuState.writeReg64, CpuState.advancePC, hd, hn, hm, hc]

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

/-- The memory after `secret`'s prologue: `x29, x30` at `q`, `x21` at `q + 16`, `x20, x19` at
`q + 32`. -/
def secProMem (s : State) (q : BitVec 64) : Memory :=
  ((((s.mem.write64 q (s.regs.read 29#5)).write64 (q + 8#64) (s.regs.read 30#5)).write64
    (q + 0x20#64) (s.regs.read 20#5)).write64 (q + 0x20#64 + 8#64) (s.regs.read 19#5)).write64
    (q + 0x10#64) (s.regs.read 21#5)

/-- The registers after `secret`'s prologue (before `bl`). -/
def secProRegs (s : State) (q : BitVec 64) : RegFile :=
  ((((s.regs.write 19#5 (s.regs.read 0#5)).write 8#5 (secMax (s.regs.read 0#5) (s.regs.read 1#5))).write
    29#5 q).write 0#5 (secReq (s.regs.read 0#5) (s.regs.read 1#5))).write 30#5 0x1003854#64

/-- The state at `OPENSSL_malloc`'s entry. -/
def secPro (s : State) (q : BitVec 64) : State :=
  { s with regs := secProRegs s q, mem := secProMem s q, sp := q, pc := osslMallocAddr, pstate := cmp64 (secMax (s.regs.read 0#5) (s.regs.read 1#5)) 1#64 }


/-! ## Small helpers -/

theorem storeOk_sub {m : Memory} {q : BitVec 64} {n : Nat} (h : StoreOk m q n) (o j : Nat)
    (hj : o + j ≤ n) : StoreOk m (q + BitVec.ofNat 64 o) j := by
  have e : ∀ i, q + BitVec.ofNat 64 o + BitVec.ofNat 64 i = q + BitVec.ofNat 64 (o + i) := fun i => by
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · rw [e]; exact h.1 _ (by omega)
  · rw [e]; exact h.2 _ (by omega)

theorem storeOk_pv {m m' : Memory} {a : BitVec 64} {n : Nat} (h : StoreOk m a n)
    (hpv : ∀ x, m'.perm x = m.perm x ∧ m'.vmMeta x = m.vmMeta x) : StoreOk m' a n :=
  ⟨fun i hi => isRw_of_pv (hpv _).1 (hpv _).2 (h.1 i hi), h.2⟩

theorem treach_congr {U U' : Bool → State} (e : ∀ b, U b = U' b) (h : TReach k St U' Q) :
    TReach k St U Q := by
  have : U = U' := funext e
  subst this; exact h

theorem xi_congr {S : Secrets} {U U' : Bool → State} (e : ∀ b, U b = U' b) (h : XI S U) : XI S U' := by
  have : U = U' := funext e
  subst this; exact h

/-- `m'` has `m`'s permissions and VM metadata. -/
def PV (m' m : Memory) : Prop := ∀ x, m'.perm x = m.perm x ∧ m'.vmMeta x = m.vmMeta x

theorem pv_refl (m : Memory) : PV m m := fun _ => ⟨rfl, rfl⟩

theorem pv_w64 {m m0 : Memory} {a : BitVec 64} (hm : PV m m0) (h : StoreOk m0 a 8) (v : BitVec 64) :
    PV (m.write64 a v) m0 := fun x =>
  ⟨(write64_pv v (storeOk_pv h hm).1 x).1.trans (hm x).1,
    (write64_pv v (storeOk_pv h hm).1 x).2.trans (hm x).2⟩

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

/-- `secret`'s prologue: ten instructions from `0x100382c` to `OPENSSL_malloc`'s entry. -/
theorem sec_pro {S : Secrets} {T : Bool → State} (htl : TokLike St) (sp0 : BitVec 64)
    (hX : XI S T) (hpc : ∀ b, (T b).pc = 0x100382c#64) (hsp : ∀ b, (T b).sp = sp0)
    (hal : sp0.toNat % 16 = 0) (hlo : 0x30 ≤ sp0.toNat)
    (hst : ∀ b, StoreOk (T b).mem (sp0 - 0x30#64) 0x30)
    (hsec : ∀ i, i < 0x30 → S.mem (sp0 - 0x30#64 + BitVec.ofNat 64 i)) (hfl : S.flags)
    (hn : (T false).regs.read 0#5 = (T true).regs.read 0#5)
    (hr : (T false).regs.read 1#5 = (T true).regs.read 1#5)
    (h : XI S (fun b => secPro (T b) (sp0 - 0x30#64)) →
      TReach k St (fun b => secPro (T b) (sp0 - 0x30#64)) Q) :
    TReach k St T Q := by
  let q := sp0 - 0x30#64
  have hqal : q.toNat % 16 = 0 := by
    show (sp0 - 0x30#64).toNat % 16 = 0
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  have hsa : ∀ b, (T b).spAligned = true := fun b => by
    show (((T b).sp &&& 0b1111#64) == 0#64) = true
    rw [hsp b]; exact spAligned_of hal
  have sq : ∀ o j, o + j ≤ 0x30 → ∀ b, StoreOk (T b).mem (q + BitVec.ofNat 64 o) j :=
    fun o j hj b => storeOk_sub (hst b) o j hj
  have sec8 : ∀ o, o + 8 ≤ 0x30 → ∀ i, i < 8 → S.mem (q + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun o ho i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hsec _ (by omega)
  have hnl : ∀ o : Nat, 0x2000 ≤ o → o < 0x3000 →
      BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue :=
    fun o h1 h2 => by
      constructor <;> intro e <;> have := congrArg BitVec.toNat e <;>
        simp [loopHead, mainEpilogue] at this <;> omega
  -- 1. stp x29, x30, [sp, #-48]!
  let M1 : Bool → Memory := fun b =>
    ((T b).mem.write64 q ((T b).regs.read 29#5)).write64 (q + 8#64) ((T b).regs.read 30#5)
  let U1 : Bool → State := fun b => { T b with mem := M1 b, sp := q, pc := 0x1003830#64 }
  have hq0 : ∀ b, StoreOk (T b).mem q 8 := fun b => by
    have := sq 0 8 (by decide) b; simpa using this
  have hq8 : ∀ b, StoreOk (T b).mem (q + 8#64) 8 := fun b => sq 8 8 (by decide) b
  have hX1 : XI S U1 := by
    have a1 := xi_store64 hX q (fun b => (T b).regs.read 29#5) (T false).pc hq0
      (Or.inr fun i hi => by have := sec8 0 (by decide) i hi; simpa using this)
    have a2 := xi_store64 a1 (q + 8#64) (fun b => (T b).regs.read 30#5) (T false).pc
      (fun b => storeOk_pv (hq8 b) (write64_pv _ (hq0 b).1)) (Or.inr fun i hi => sec8 8 (by decide) i hi)
    have a3 := xi_regs a2 (fun b => (T b).regs) q 0x1003830#64 (fun b => (T b).pstate)
      (fun i hi => hX.low.1 i hi) (fun hf => absurd hfl hf)
    exact xi_congr (fun b => rfl) a3
  have hea1 : ∀ b, (T b).sp + 0xffffffffffffffd0#64 = q := fun b => by
    rw [hsp b]; show sp0 + 0xffffffffffffffd0#64 = sp0 - 0x30#64; bv_omega
  refine xstep htl 0x282c (.stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp 0xffffffffffffffd0#64))
    [.memWrite q 8, .memWrite (q + 8#64) 8] U1 rfl (by decide) (by decide)
    (by simp) (hnl _ (by decide) (by decide)) hX (fun b => hpc b)
    (fun b => by
      rw [exec_stpPre _ _ _ _ q rfl rfl (hsa b) (hea1 b) (hq0 b).1 (hq8 b).1, hpc b]; rfl)
    (fun b => eff_stpPre _ _ _ _ _ q (hX.good b).2.2 (hsa b) (hea1 b) (hq0 b).1 (hq8 b).1)
    (clean_write2 _ _ _ _) ?_
  have pv1 : ∀ b, PV (M1 b) (T b).mem := fun b =>
    pv_w64 (pv_w64 (pv_refl _) (hq0 b) _) (hq8 b) _
  have pT : ∀ i : BitVec 5, ¬ S.regs i → (T false).regs.read i = (T true).regs.read i :=
    fun i hi => hX.low.1 i hi
  -- 2. cmp x0, x1
  refine xstepR htl 0x2830 (.addSubShift .W64 .SUBS .xzr (.gpr 0#5) (.gpr 1#5) .LSL 0)
    (fun b => (T b).regs) q 0x1003834#64 (fun b => cmp64 ((T b).regs.read 0#5) ((T b).regs.read 1#5))
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (hnl _ (by decide) (by decide)) hX1
    (fun _ => rfl) (fun b => by rw [exec_cmpx _ _ _ rfl rfl]; rfl) pT (fun hf => absurd hfl hf) ?_
  intro hX2
  -- 3. stp x20, x19, [sp, #32]
  have e28 : q + 0x20#64 + 8#64 = q + BitVec.ofNat 64 0x28 := by rw [BitVec.add_assoc]; rfl
  have hq20 : ∀ b, StoreOk (M1 b) (q + 0x20#64) 8 := fun b => storeOk_pv (sq 0x20 8 (by decide) b) (pv1 b)
  have hq28 : ∀ b, StoreOk (M1 b) (q + 0x20#64 + 8#64) 8 := fun b => by
    rw [e28]; exact storeOk_pv (sq 0x28 8 (by decide) b) (pv1 b)
  let M3 : Bool → Memory := fun b =>
    ((M1 b).write64 (q + 0x20#64) ((T b).regs.read 20#5)).write64 (q + 0x20#64 + 8#64) ((T b).regs.read 19#5)
  have pv3 : ∀ b, PV (M3 b) (T b).mem := fun b =>
    pv_w64 (pv_w64 (pv1 b) (sq 0x20 8 (by decide) b) _) (e28 ▸ sq 0x28 8 (by decide) b) _
  let P2 : Bool → PState := fun b => cmp64 ((T b).regs.read 0#5) ((T b).regs.read 1#5)
  let U2 : Bool → State := fun b => { U1 b with regs := (T b).regs, sp := q, pc := 0x1003834#64, pstate := P2 b }
  let U3 : Bool → State := fun b => { T b with mem := M3 b, sp := q, pc := 0x1003838#64, pstate := P2 b }
  have hsa2 : ∀ b, (U2 b).spAligned = true := fun b => by
    show ((q &&& 0b1111#64) == 0#64) = true; exact spAligned_of hqal
  refine xstep htl 0x2834 (.stp .W64 (.gpr 20#5) (.gpr 19#5) (.Offset .sp 0x20#64))
    [.memWrite (q + 0x20#64) 8, .memWrite (q + 0x20#64 + 8#64) 8]
    U3 rfl (by decide) (by decide)
    (by simp) (hnl _ (by decide) (by decide)) hX2 (fun _ => rfl)
    (fun b => by rw [exec_stp _ _ _ _ _ rfl rfl (hsa2 b) rfl (hq20 b).1 (hq28 b).1]; rfl)
    (fun b => eff_stp _ _ _ _ _ _ (hX2.good b).2.2 (hsa2 b) rfl (hq20 b).1 (hq28 b).1)
    (clean_write2 _ _ _ _) ?_
  have hX3 : XI S U3 := by
    have a1 := xi_store64 hX2 (q + 0x20#64) (fun b => (T b).regs.read 20#5) 0x1003838#64 hq20
      (Or.inr fun i hi => sec8 0x20 (by decide) i hi)
    have a2 := xi_store64 a1 (q + 0x20#64 + 8#64) (fun b => (T b).regs.read 19#5) 0x1003838#64
      (fun b => storeOk_pv (hq28 b) (write64_pv _ (hq20 b).1))
      (Or.inr fun i hi => by rw [e28]; exact sec8 0x28 (by decide) i hi)
    exact xi_congr (fun b => rfl) a2
  -- 4. mov x19, x0
  let R4 : Bool → RegFile := fun b => (T b).regs.write 19#5 ((T b).regs.read 0#5)
  have pR4 := pubw (R := fun b => (T b).regs) pT 19#5 (fun b => (T b).regs.read 0#5) (fun _ => hn)
  refine xstepR' htl 0x2838 (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 0#5) .LSL 0) R4
    0x100383c#64 rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (hnl _ (by decide) (by decide)) hX3 (fun _ => rfl)
    (fun b => by rw [exec_movx _ _ _ rfl rfl]; rfl) pR4 ?_
  intro hX4
  -- 5. csel x8, x0, x1, hi
  let R5 : Bool → RegFile := fun b => (R4 b).write 8#5 (secMax ((T b).regs.read 0#5) ((T b).regs.read 1#5))
  have pR5 := pubw (R := R4) pR4 8#5 (fun b => secMax ((T b).regs.read 0#5) ((T b).regs.read 1#5))
    (fun _ => by rw [hn, hr])
  refine xstepR' htl 0x283c (.condSelect .W64 .CSEL (.gpr 8#5) (.gpr 0#5) (.gpr 1#5) .HI) R5
    0x1003840#64 rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (hnl _ (by decide) (by decide)) hX4 (fun _ => rfl)
    (fun b => by
      rw [exec_csel _ _ _ _ _ rfl rfl rfl]
      have hci : ConditionHolds CondCode.HI (U3 b).pstate =
          decide (((T b).regs.read 1#5).toNat < ((T b).regs.read 0#5).toNat) := cond_hi' _ _
      simp only [hci, R5, R4, secMax, rd_write]
      by_cases hc : ((T b).regs.read 1#5).toNat < ((T b).regs.read 0#5).toNat <;> simp [hc] <;> rfl)
    pR5 ?_
  intro hX5
  -- 6. str x21, [sp, #16]
  let U5 : Bool → State := fun b => { U3 b with regs := R5 b, pc := 0x1003840#64 }
  have hq10 : ∀ b, StoreOk (U5 b).mem (q + 0x10#64) 8 := fun b =>
    storeOk_pv (sq 0x10 8 (by decide) b) (pv3 b)
  refine xstepStr htl 0x2840 .X64 (.gpr 21#5) (.Offset .sp 0x10#64) (q + 0x10#64)
    (fun b => (T b).regs.read 21#5) rfl (by decide) (by decide) (hnl _ (by decide) (by decide)) hX5
    (fun _ => rfl)
    (fun b => by
      simp only [checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned]
      show ((q &&& 0b1111#64) == 0#64) = true
      exact spAligned_of hqal)
    (fun b => rfl) (fun b => (hq10 b).1) (fun b => rfl) ?_
  have hX6 := xi_store64 hX5 (q + 0x10#64) (fun b => (T b).regs.read 21#5)
    (BitVec.ofNat 64 (0x1001000 + 0x2840) + 4#64) hq10 (Or.inr fun i hi => sec8 0x10 (by decide) i hi)
  let U6 : Bool → State := fun b => { U5 b with mem := (U5 b).mem.write64 (q + 0x10#64) ((T b).regs.read 21#5), pc := 0x1003844#64 }
  refine treach_congr (U' := U6) (fun b => rfl) ?_
  replace hX6 : XI S U6 := xi_congr (fun b => rfl) hX6
  -- 7. mov x29, sp
  let R7 : Bool → RegFile := fun b => (R5 b).write 29#5 q
  have pR7 := pubw (R := R5) pR5 29#5 (fun _ => q) (fun _ => rfl)
  refine xstepR' htl 0x2844 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false) R7
    0x1003848#64 rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (hnl _ (by decide) (by decide)) hX6 (fun _ => rfl)
    (fun b => by
      rw [exec_addspr _ _ _ rfl, show (0#12 : BitVec 12).setWidth 64 = 0#64 from rfl, BitVec.add_zero]
      rfl)
    pR7 ?_
  intro hX7
  -- 8. cmp x8, #1
  let U7 : Bool → State := fun b => { U6 b with regs := R7 b, pc := 0x1003848#64 }
  let P8 : Bool → PState := fun b => cmp64 (secMax ((T b).regs.read 0#5) ((T b).regs.read 1#5)) 1#64
  refine xstepR htl 0x2848 (.addSubImm .W64 .SUBS .xzr (.gpr 8#5) 1#12 false) R7 q 0x100384c#64 P8
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (hnl _ (by decide) (by decide)) hX7
    (fun _ => rfl)
    (fun b => by
      rw [exec_cmpi _ _ _ rfl]
      simp +decide only [R7, R5, rd_write, if_true]
      rfl)
    pR7 (fun hf => absurd hfl hf) ?_
  intro hX8
  -- 9. csinc x0, x8, xzr, hi
  let U8 : Bool → State := fun b => { U7 b with regs := R7 b, sp := q, pc := 0x100384c#64, pstate := P8 b }
  let R9 : Bool → RegFile := fun b => (R7 b).write 0#5 (secReq ((T b).regs.read 0#5) ((T b).regs.read 1#5))
  have pR9 := pubw (R := R7) pR7 0#5 (fun b => secReq ((T b).regs.read 0#5) ((T b).regs.read 1#5))
    (fun _ => by rw [hn, hr])
  refine xstepR' htl 0x284c (.condSelect .W64 .CSINC (.gpr 0#5) (.gpr 8#5) .xzr .HI) R9
    0x1003850#64 rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (hnl _ (by decide) (by decide)) hX8 (fun _ => rfl)
    (fun b => by
      rw [exec_csincz _ _ _ _ rfl rfl]
      have hci : ConditionHolds CondCode.HI (P8 b) =
          decide (1 < (secMax ((T b).regs.read 0#5) ((T b).regs.read 1#5)).toNat) := cond_hi' _ _
      simp +decide only [hci, R9, R7, R5, rd_write, if_true, secReq]
      by_cases hc : 1 < (secMax ((T b).regs.read 0#5) ((T b).regs.read 1#5)).toNat <;> simp [hc] <;> rfl)
    pR9 ?_
  intro hX9
  -- 10. bl OPENSSL_malloc
  let R10 : Bool → RegFile := fun b => (R9 b).write 30#5 0x1003854#64
  have pR10 := pubw (R := R9) pR9 30#5 (fun _ => 0x1003854#64) (fun _ => rfl)
  refine xstepR' htl 0x2850 (.bl 0x28d0#64) R10 osslMallocAddr rfl (by decide) (by decide) (by simp)
    rfl (fun _ _ => rfl) (hnl _ (by decide) (by decide)) hX9 (fun _ => rfl)
    (fun b => by
      rw [exec_bl]; dsimp only
      rw [show (0x1003850#64 : BitVec 64) + 4#64 = 0x1003854#64 by decide,
        show (0x1003850#64 : BitVec 64) + 0x28d0#64 = osslMallocAddr by decide]) pR10 ?_
  intro hX10
  have e : ∀ b, { U8 b with regs := R10 b, pc := osslMallocAddr } = secPro (T b) q := fun b => by
    unfold secPro secProRegs secProMem; rfl
  exact treach_congr (U' := fun b => secPro (T b) q) e (h (xi_congr e hX10))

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

theorem permKept_trans {A : BitVec 64 → Prop} {s₁ s₂ s₃ : State} (h1 : PermKept A s₁ s₂)
    (h2 : PermKept A s₂ s₃) : PermKept A s₁ s₃ :=
  fun a ha => ⟨(h2 a ha).1.trans (h1 a ha).1, (h2 a ha).2.trans (h1 a ha).2⟩

/-- The `secret` frame base. -/
def secQ (T0 : State) : BitVec 64 := T0.sp - 0x30#64

/-- What a `secret` call may change in memory (as an allocator call from `T0`). -/
def SecFp (env : HeapEnv) (L : Live) (lo : BitVec 64) (T0 : State) (a : BitVec 64) : Prop :=
  HeapCallFp env L lo T0 (fun _ => False) a

/-- `secret`'s loop head `0x1003860`, `d` of `n` bytes read into the block `u` of `m` bytes. -/
structure SecL (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop) (env : HeapEnv)
    (L : Live) (R bb nn tt : Nat) (lo : BitVec 64) (T0 : State) (u : BitVec 64)
    (m n off d : Nat) (W : State) : Prop where
  pc : W.pc = 0x1003860#64
  sp : W.sp = secQ T0
  x19 : W.regs.read 19#5 = BitVec.ofNat 64 (n - d)
  x20 : W.regs.read 20#5 = u
  x21 : W.regs.read 21#5 = u + BitVec.ofNat 64 d
  x29 : W.regs.read 29#5 = secQ T0
  keep : ∀ i : BitVec 5, 22 ≤ i.toNat → i.toNat ≤ 28 → W.regs.read i = T0.regs.read i
  vkeep : ∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat ≤ 15 →
    (W.vregs.read i).extractLsb' 0 64 = (T0.vregs.read i).extractLsb' 0 64
  frm : ∀ a, InRange (secQ T0) 0x30 a → W.mem.read8 a = (secProMem T0 (secQ T0)).read8 a
  inv : HInv env (L ++ [(u - 8#64, m + 8)]) R (bb - mallocPhysCost (m + 8))
    (nn - mapCountCost (m + 8)) (tt - mapByteCost (m + 8)) W
  fresh : FreshBlock env.others L W.mem (u - 8#64) (m + 8)
  pre : readLe W.mem (u - 8#64) 8 = m
  bytes : readBytes W.mem u d = (T0.os.fs.stdin.drop off).take d
  stdin : W.os.fs.stdin = T0.os.fs.stdin
  entries : W.os.fs.entries = T0.os.fs.entries
  fds : ∀ fd, fd ≠ 0#64 → W.os.fs.fds fd = T0.os.fs.fds fd
  fd0 : ∃ e, T0.os.fs.fds 0#64 = some e ∧ W.os.fs.fds 0#64 = some { e with offset := off + d }
  osk : W.os.brkStart = T0.os.brkStart ∧ W.os.trace = T0.os.trace ∧
    W.os.sigActions = T0.os.sigActions ∧ W.os.sigAltStack = T0.os.sigAltStack ∧
    W.os.sigMask = T0.os.sigMask ∧ W.os.sigPending = T0.os.sigPending
  mf : MemFrame (SecFp env L lo T0) T0 W
  pk : PermKept (fun a => env.others a ∨ InLive L a) T0 W
  ek : EnvKept T0 W
  dle : d ≤ n
  nm : n ≤ m

/-! ## `secret`'s request -/

theorem secReq_ge (n room : BitVec 64) : n.toNat ≤ (secReq n room).toNat := by
  unfold secReq secMax
  by_cases h1 : room.toNat < n.toNat
  · simp only [h1, if_true]
    by_cases h2 : 1 < n.toNat
    · simp [h2]
    · simp only [h2, if_false]; simp; omega
  · simp only [h1, if_false]
    by_cases h2 : 1 < room.toNat
    · simp [h2]; omega
    · simp only [h2, if_false]; simp; omega

/-! ## The prologue's memory -/

theorem off_range {q a : BitVec 64} (o : Nat) (ho : o + 8 ≤ 0x30) (hq : q.toNat + 0x30 ≤ 2 ^ 64)
    (ha : ¬ InRange q 0x30 a) : Off a (q + BitVec.ofNat 64 o) 8 := by
  unfold Off; unfold InRange at ha
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  have : (q.toNat + o % 2 ^ 64) % 2 ^ 64 = q.toNat + o := by
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [this]
  by_cases hlt : a.toNat < q.toNat
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · have : a.toNat ≥ q.toNat + 0x30 := by omega
    rw [show 2 ^ 64 - (q.toNat + o) + a.toNat = 2 ^ 64 + (a.toNat - (q.toNat + o)) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    omega

theorem secProMem_off (s : State) (q a : BitVec 64) (hq : q.toNat + 0x30 ≤ 2 ^ 64)
    (ha : ¬ InRange q 0x30 a) : (secProMem s q).read8 a = s.mem.read8 a := by
  unfold secProMem
  have e0 : q = q + BitVec.ofNat 64 0 := by simp
  have e8 : q + 8#64 = q + BitVec.ofNat 64 8 := rfl
  have e20 : q + 0x20#64 = q + BitVec.ofNat 64 0x20 := rfl
  have e28 : q + 0x20#64 + 8#64 = q + BitVec.ofNat 64 0x28 := by rw [BitVec.add_assoc]; rfl
  have e10 : q + 0x10#64 = q + BitVec.ofNat 64 0x10 := rfl
  rw [read8_write64_off _ _ _ _ (e10 ▸ off_range 0x10 (by decide) hq ha),
    read8_write64_off _ _ _ _ (e28 ▸ off_range 0x28 (by decide) hq ha),
    read8_write64_off _ _ _ _ (e20 ▸ off_range 0x20 (by decide) hq ha),
    read8_write64_off _ _ _ _ (e8 ▸ off_range 8 (by decide) hq ha),
    read8_write64_off _ _ _ _ (e0 ▸ off_range 0 (by decide) hq ha)]

/-- The `secret` frame lies in the stack below `sp0`. -/
theorem frame_below {lo sp0 a : BitVec 64} (hlo : lo.toNat + 0x30 ≤ sp0.toNat)
    (ha : InRange (sp0 - 0x30#64) 0x30 a) : stackBelow lo sp0 a := by
  unfold InRange at ha; unfold stackBelow
  rw [BitVec.toNat_sub] at ha; simp only [BitVec.toNat_ofNat] at ha
  rw [show (2 ^ 64 - 0x30 % 2 ^ 64 + sp0.toNat) % 2 ^ 64 = sp0.toNat - 0x30 by omega] at ha
  omega

theorem frame_off (sp0 : BitVec 64) (i : Nat) (hi : i < 0x30) (h30 : 0x30 ≤ sp0.toNat) :
    InRange (sp0 - 0x30#64) 0x30 (sp0 - 0x30#64 + BitVec.ofNat 64 i) :=
  inRange_off _ _ _ hi (by rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega)

/-- Facts about the prologue's state, per run. -/
theorem secPro_facts (env : HeapEnv) (L : Live) (lo : BitVec 64) (s : State)
    (hlo : lo.toNat + 0x30 + osslStackNeed ≤ s.sp.toNat) (hsp48 : s.sp.toNat ≤ 2 ^ 48)
    (hstk : ∀ a, stackBelow lo s.sp a → IsRw s.mem a ∧ ¬ InImage a ∧ env.others a) :
    let q := s.sp - 0x30#64
    StoreOk s.mem q 0x30 ∧ PV (secProMem s q) s.mem ∧
    (∀ a, ¬ InRange q 0x30 a → (secProMem s q).read8 a = s.mem.read8 a) ∧
    (∀ a, InRange q 0x30 a → stackBelow lo s.sp a) ∧
    HeapFrame env L s (secPro s q) ∧ StackOk lo osslStackNeed (secPro s q) ∧
    (OsslHooksOff s → OsslHooksOff (secPro s q)) ∧ EnvKept s (secPro s q) ∧
    MemFrame (InRange q 0x30) s (secPro s q) ∧ q.toNat = s.sp.toNat - 0x30 := by
  intro q
  have hqn : q.toNat = s.sp.toNat - 0x30 := by
    show (s.sp - 0x30#64).toNat = _
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat, osslStackNeed, heapStackNeed] at hlo ⊢; omega
  have hq : q.toNat + 0x30 ≤ 2 ^ 64 := by omega
  have hin : ∀ a, InRange q 0x30 a → stackBelow lo s.sp a := fun a ha =>
    frame_below (by simp only [osslStackNeed, heapStackNeed] at hlo; omega) ha
  have hst : StoreOk s.mem q 0x30 :=
    storeOk_of_off (fun i hi => (hstk _ (hin _ (frame_off _ i hi (by simp only [osslStackNeed, heapStackNeed] at hlo; omega)))).1)
      (fun i hi => (hstk _ (hin _ (frame_off _ i hi (by simp only [osslStackNeed, heapStackNeed] at hlo; omega)))).2.1)
  have sq : ∀ o, o + 8 ≤ 0x30 → StoreOk s.mem (q + BitVec.ofNat 64 o) 8 := fun o ho =>
    storeOk_sub hst o 8 ho
  have hpv : PV (secProMem s q) s.mem := by
    unfold secProMem
    have e28 : q + 0x20#64 + 8#64 = q + BitVec.ofNat 64 0x28 := by rw [BitVec.add_assoc]; rfl
    refine pv_w64 (pv_w64 (pv_w64 (pv_w64 (pv_w64 (pv_refl _) ?_ _) (sq 8 (by decide)) _)
      (sq 0x20 (by decide)) _) (e28 ▸ sq 0x28 (by decide)) _) (sq 0x10 (by decide)) _
    have := sq 0 (by decide); simpa using this
  have hoff : ∀ a, ¬ InRange q 0x30 a → (secProMem s q).read8 a = s.mem.read8 a :=
    fun a ha => secProMem_off s q a hq ha
  refine ⟨hst, hpv, hoff, hin, ⟨fun a => hpv a, fun a _ ho _ => ?_, rfl, rfl, rfl, rfl⟩,
    ⟨?_, ?_, fun a ha => ?_⟩, fun hh a ha => ?_, ⟨rfl, fun a _ => hpv a, fun a ha => ?_⟩,
    fun a ha => ⟨(hpv a).1, (hpv a).2, hoff a ha⟩, hqn⟩
  · exact hoff a fun h => ho (hstk a (hin a h)).2.2
  · show lo.toNat + osslStackNeed ≤ q.toNat
    simp only [osslStackNeed, heapStackNeed] at hlo ⊢; omega
  · show q.toNat ≤ 2 ^ 48; omega
  · have hb : stackBelow lo s.sp a := by
      unfold stackBelow at ha ⊢; simp only [secPro] at ha; omega
    exact ⟨isRw_of_pv (hpv a).1 (hpv a).2 (hstk a hb).1, (hstk a hb).2.1⟩
  · have hni : ¬ InRange q 0x30 a := fun h => (hstk a (hin a h)).2.1 (by
      unfold OsslHookBytes InRange osslHooksAddr at ha; unfold InImage InRange
      simp only [BitVec.toNat_ofNat] at ha ⊢; omega)
    obtain ⟨h1, h2⟩ := hh a ha
    exact ⟨isReadable_of_pv (hpv a).1 (hpv a).2 h1, by show (secProMem s q).read8 a = _; rw [hoff a hni]; exact h2⟩
  · exact hoff a fun h => (hstk a (hin a h)).2.1 (frozen_image ha)

/-- `secret`'s entry: the prologue, `OPENSSL_malloc(max(n, room, 1))`, `cbz x0` (not taken: the
block is fresh) and `mov x20, x0; mov x21, x0`, to the loop head with nothing read. -/
theorem sec_entry {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    (hH : HeapOk_v2 (kernelProgram k) HInv) (hO : OsslOk (kernelProgram k) HInv)
    (htl : TokLike St) {S : Secrets} {T : Bool → State} (env : HeapEnv) (L : Live)
    (R bb nn tt : Nat) (lo n room : BitVec 64) (off : Nat)
    (hX : XI S T) (hcl : AfterClosed S)
    (hpc : ∀ b, (T b).pc = 0x100382c#64)
    (h0 : ∀ b, (T b).regs.read 0#5 = n) (h1 : ∀ b, (T b).regs.read 1#5 = room)
    (hal : (T false).sp.toNat % 16 = 0)
    (hlo : lo.toNat + 0x30 + osslStackNeed ≤ (T false).sp.toNat) (hsp48 : (T false).sp.toNat ≤ 2 ^ 48)
    (hstk : ∀ b a, stackBelow lo (T b).sp a → IsRw (T b).mem a ∧ ¬ InImage a ∧ env.others a)
    (hstkS : ∀ a, stackBelow lo (T false).sp a → S.mem a)
    (hinv : ∀ b, HInv env L R bb nn tt (T b))
    (hsecL : ∀ a, S.mem a → InLive L a ∨ env.others a)
    (hhooks : ∀ b, OsslHooksOff (T b)) (hhs : ∀ a, OsslHookBytes a → ¬ S.mem a)
    (hreq : (secReq n room).toNat + 8 < 2 ^ 64 ∧ (secReq n room).toNat + 8 ≤ R ∧
      mallocPhysCost ((secReq n room).toNat + 8) ≤ bb ∧
      mapCountCost ((secReq n room).toNat + 8) ≤ nn ∧ mapByteCost ((secReq n room).toNat + 8) ≤ tt)
    (hin : ∀ b, StdinAt (T b) off)
    (h : ∀ (u : BitVec 64) (W : Bool → State), XI S W →
      (∀ b, SecL HInv env L R bb nn tt lo (T b) u (secReq n room).toNat n.toNat off 0 (W b)) →
      TReach k St W Q) :
    TReach k St T Q := by
  have hspe : (T false).sp = (T true).sp := hX.low.2.2.2.2.2.2.2.1
  generalize hs0 : (T false).sp = sp0 at hal hlo hsp48 hstkS
  have hsp : ∀ b, (T b).sp = sp0 := fun b => by cases b; exact hs0; exact hspe.symm.trans hs0
  let q := sp0 - 0x30#64
  have hF := fun b => secPro_facts env L lo (T b) (by rw [hsp b]; exact hlo) (by rw [hsp b]; exact hsp48)
    (hstk b)
  have hq : ∀ b, (T b).sp - 0x30#64 = q := fun b => by rw [hsp b]
  have hqn : q.toNat = sp0.toNat - 0x30 := by
    have := (hF false).2.2.2.2.2.2.2.2.2; rw [hs0] at this; exact this
  have hqn' : (sp0 - 0x30#64).toNat = sp0.toNat - 0x30 := hqn
  have hin30 : ∀ a, InRange q 0x30 a → stackBelow lo sp0 a := by
    have := (hF false).2.2.2.1; rw [hs0] at this; exact this
  refine sec_pro htl sp0 hX hpc hsp hal (by simp only [osslStackNeed, heapStackNeed] at hlo; omega)
    (fun b => by have := (hF b).1; rw [hq b] at this; exact this)
    (fun i hi => hstkS _ (hin30 _ (frame_off _ i hi (by simp only [osslStackNeed, heapStackNeed] at hlo; omega))))
    hcl.flags (by rw [h0, h0]) (by rw [h1, h1]) ?_
  intro hXp
  have hFb : ∀ b, HeapFrame env L (T b) (secPro (T b) q) ∧ StackOk lo osslStackNeed (secPro (T b) q) ∧
      OsslHooksOff (secPro (T b) q) ∧ EnvKept (T b) (secPro (T b) q) ∧
      MemFrame (InRange q 0x30) (T b) (secPro (T b) q) ∧ PV (secProMem (T b) q) (T b).mem := fun b => by
    have := hF b; rw [hq b] at this
    exact ⟨this.2.2.2.2.1, this.2.2.2.2.2.1, this.2.2.2.2.2.2.1 (hhooks b), this.2.2.2.2.2.2.2.1,
      this.2.2.2.2.2.2.2.2.1, this.2.1⟩
  have hreg : ∀ b, (secPro (T b) q).regs.read 0#5 = secReq n room := fun b => by
    show (secProRegs (T b) q).read 0#5 = _
    simp only [secProRegs, rd_write]; simp +decide only [if_false, if_true, h0, h1]
  refine xcall_malloc hO htl env L R bb nn tt (secReq n room).toNat lo hXp hcl (fun _ => rfl)
    (fun b => by show q.toNat % 16 = 0; rw [hqn]; omega) 0x1003854#64 (fun _ => rfl) (by decide)
    (by decide) (fun b => by rw [hreg b, BitVec.ofNat_toNat, BitVec.setWidth_eq])
    (fun b => hH.frame _ _ _ _ _ _ _ _ (hinv b) (hFb b).1) hsecL (fun b => (hFb b).2.1)
    (fun b a ha => (hstk b a (by rw [hsp b]; unfold stackBelow at ha ⊢; simp only [secPro] at ha; omega)).2.2)
    (fun a ha => hstkS a (by unfold stackBelow at ha ⊢; simp only [secPro] at ha; omega))
    (fun b => (hFb b).2.2.1) hhs hreq ?_
  intro U hXU hpost hek hx0
  let u := (U false).regs.read 0#5
  have hu : ∀ b, (U b).regs.read 0#5 = u := fun b => by cases b; rfl; exact hx0.symm
  have hab := fun b => (hpost b).1.1
  have hpcU : ∀ b, (U b).pc = 0x1003854#64 := fun b => (hab b).2.1
  have hun : u ≠ 0#64 := by
    intro e
    have hf : FreshBlock env.others L (U false).mem (u - 8#64) ((secReq n room).toNat + 8) :=
      (hpost false).2.1
    rw [e] at hf
    have := hf.2.2.2.1
    rw [show (0#64 - 8#64 : BitVec 64).toNat = 2 ^ 64 - 8 from rfl] at this
    omega
  have hnl : ∀ o : Nat, 0x2000 ≤ o → o < 0x3000 →
      BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue :=
    fun o h1 h2 => by
      constructor <;> intro e <;> have := congrArg BitVec.toNat e <;>
        simp [loopHead, mainEpilogue] at this <;> omega
  have pU : ∀ i : BitVec 5, ¬ S.regs i → (U false).regs.read i = (U true).regs.read i :=
    fun i hi => hXU.low.1 i hi
  -- cbz x0 (not taken)
  refine xstepR' htl 0x2854 (.cbz .W64 false (.gpr 0#5) 0x4c#64) (fun b => (U b).regs) 0x1003858#64
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (hnl _ (by decide) (by decide)) hXU
    (fun b => hpcU b)
    (fun b => by rw [exec_cbz64 _ _ _ rfl, if_neg (by rw [hu b]; exact hun), hpcU b]; rfl) pU ?_
  intro hX1
  -- mov x20, x0
  let R2 : Bool → RegFile := fun b => (U b).regs.write 20#5 ((U b).regs.read 0#5)
  have pR2 := pubw (R := fun b => (U b).regs) pU 20#5 (fun b => (U b).regs.read 0#5) (fun _ => hx0)
  refine xstepR' htl 0x2858 (.logicalShift .W64 .ORR (.gpr 20#5) .xzr (.gpr 0#5) .LSL 0) R2
    0x100385c#64 rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (hnl _ (by decide) (by decide)) hX1 (fun _ => rfl)
    (fun b => by rw [exec_movx _ _ _ rfl rfl]; rfl) pR2 ?_
  intro hX2
  -- mov x21, x0
  let R3 : Bool → RegFile := fun b => (R2 b).write 21#5 ((R2 b).read 0#5)
  have hR20 : ∀ b, (R2 b).read 0#5 = u := fun b => by
    show ((U b).regs.write 20#5 ((U b).regs.read 0#5)).read 0#5 = u
    rw [rd_write]; simp only [show (0#5 : BitVec 5) ≠ 20#5 by decide, if_false]; exact hu b
  have pR3 := pubw (R := R2) pR2 21#5 (fun b => (R2 b).read 0#5) (fun _ => by rw [hR20, hR20])
  refine xstepR' htl 0x285c (.logicalShift .W64 .ORR (.gpr 21#5) .xzr (.gpr 0#5) .LSL 0) R3
    0x1003860#64 rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (hnl _ (by decide) (by decide)) hX2 (fun _ => rfl)
    (fun b => by rw [exec_movx _ _ _ rfl rfl]; rfl) pR3 ?_
  intro hX3
  refine h u _ hX3 (fun b => ?_)
  have ab := hab b
  have hp := (hpost b).1
  have hR3 : ∀ i : BitVec 5, (R3 b).read i = if i = 21#5 then u else if i = 20#5 then u else (U b).regs.read i := by
    intro i
    show (((U b).regs.write 20#5 ((U b).regs.read 0#5)).write 21#5 ((R2 b).read 0#5)).read i = _
    simp only [rd_write, if_false, hu b]
    by_cases h21 : i = 21#5 <;> simp only [h21, if_true, if_false, hR20 b]
  have hPr : ∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → (U b).regs.read i = (secProRegs (T b) q).read i :=
    fun i h1 h2 => ab.2.2.2.1 i h1 h2
  have hqb : secQ (T b) = q := hq b
  have hfr : ∀ a, InRange q 0x30 a → ¬ HeapCallFp env L lo (secPro (T b) q) (fun _ => False) a := by
    intro a ha hfp
    have hb := hin30 a ha
    have hst := hstk b a (by rw [hsp b]; exact hb)
    rcases hfp with h | h | h | h | h
    · exact h.2.1 hst.2.2
    · exact hst.2.1 (heapStatic_image h)
    · unfold stackBelow at h; unfold InRange at ha; simp only [secPro] at h; omega
    · exact hst.2.1 (errno_image h)
    · exact h
  obtain ⟨e, he, -, -, heo⟩ := hin b
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    by show (U b).os.fs.stdin = _; rw [hp.2.2.2.2.1]; rfl,
    by show (U b).os.fs.entries = _; rw [hp.2.2.2.2.1]; rfl,
    fun fd _ => by show (U b).os.fs.fds fd = _; rw [hp.2.2.2.2.1]; rfl, ⟨e, he, ?_⟩, ?_,
    ?_, ?_, ?_, Nat.zero_le _, secReq_ge n room⟩
  · rw [hqb]; exact ab.2.2.1
  · show (R3 b).read 19#5 = _
    rw [hR3, if_neg (by decide), if_neg (by decide), hPr 19#5 (by decide) (by decide)]
    simp only [secProRegs, rd_write]
    simp +decide only [if_false, h0, Nat.sub_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq, ↓reduceIte]
  · show (R3 b).read 20#5 = _
    rw [hR3, if_neg (by decide), if_pos rfl]
  · show (R3 b).read 21#5 = _
    rw [hR3, if_pos rfl]; simp
  · show (R3 b).read 29#5 = _
    rw [hR3, if_neg (by decide), if_neg (by decide), hPr 29#5 (by decide) (by decide), hqb]
    simp only [secProRegs, rd_write]
    simp +decide only [if_false, if_true]
  · intro i h1 h2
    show (R3 b).read i = _
    have n21 : i ≠ 21#5 := fun e => by subst e; simp at h1
    have n20 : i ≠ 20#5 := fun e => by subst e; simp at h1
    rw [hR3, if_neg n21, if_neg n20, hPr i (by omega) (by omega)]
    have n30 : i ≠ 30#5 := fun e => by subst e; simp at h2
    have n29 : i ≠ 29#5 := fun e => by subst e; simp at h2
    have n19 : i ≠ 19#5 := fun e => by subst e; simp at h1
    have n8 : i ≠ 8#5 := fun e => by subst e; simp at h1
    have n0 : i ≠ 0#5 := fun e => by subst e; simp at h1
    simp only [secProRegs, rd_write, n30, n29, n19, n8, n0, if_false]
  · intro i h1 h2
    exact ab.2.2.2.2 i h1 h2
  · intro a ha
    rw [hqb] at ha
    show (U b).mem.read8 a = (secProMem (T b) (secQ (T b))).read8 a
    rw [hqb]
    have e1 : (U b).mem.read8 a = (secPro (T b) q).mem.read8 a := (hp.2.1 a (hfr a ha)).2.2
    rw [e1]; rfl
  · have hi := (hpost b).2.2.2
    rw [show (U b).regs.read 0 = u from hu b] at hi
    exact hH.frame _ _ _ _ _ _ _ _ hi ⟨fun _ => ⟨rfl, rfl⟩, fun _ _ _ _ => rfl, rfl, rfl, rfl, rfl⟩
  · have hi := (hpost b).2.1
    rw [show (U b).regs.read 0 = u from hu b] at hi
    exact hi
  · have hi := (hpost b).2.2.1
    rw [show (U b).regs.read 0 = u from hu b] at hi
    exact hi
  · simp [readBytes]
  · show (U b).os.fs.fds 0#64 = _
    rw [hp.2.2.2.2.1]
    show (T b).os.fs.fds 0#64 = _
    rw [he]; subst heo; rfl
  · exact ⟨hp.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1,
      hp.2.2.2.2.2.2.2.2.2⟩
  · have m1 := (hFb b).2.2.2.2.1
    have m2 := hp.2.1
    refine memFrame_mono (memFrame_trans m1 m2) fun a ha => ?_
    rcases ha with ha | ha
    · exact Or.inr (Or.inr (Or.inl (by rw [hsp b]; exact hin30 a ha)))
    · rcases ha with h | h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · refine Or.inr (Or.inr (Or.inl ?_))
        unfold stackBelow at h ⊢; simp only [secPro] at h; rw [hsp b]; omega
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact h.elim
  · intro a ha
    have e1 : (U b).mem.perm a = (secPro (T b) q).mem.perm a ∧ (U b).mem.vmMeta a = (secPro (T b) q).mem.vmMeta a :=
      hp.2.2.1 a (by rcases ha with h | h; exact Or.inl h; exact Or.inr ⟨h, id⟩)
    have e2 : (secProMem (T b) q).perm a = (T b).mem.perm a ∧ (secProMem (T b) q).vmMeta a = (T b).mem.vmMeta a :=
      (hFb b).2.2.2.2.2 a
    exact ⟨e1.1.trans e2.1, e1.2.trans e2.2⟩
  · exact envKept_trans (hFb b).2.2.2.1 (hek b).1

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

/-- `read`'s public parameter in `secret`'s loop. -/
def rdArgs (S : Secrets) (lo u : BitVec 64) (n off d : Nat) : PlainArgs IoArgs :=
  { sec := pubIo S, stackLo := lo, arg := { buf := u + BitVec.ofNat 64 d, n := n - d, off := off + d } }

/-- The bytes `[u + d, u + d + r)` lie in the block `[u - 8, u + m)` when `d + r ≤ m`. -/
theorem inBlock {u : BitVec 64} {m d r : Nat} (hu : (u - 8#64).toNat + (m + 8) ≤ 2 ^ 48)
    (hu0 : 8 ≤ u.toNat) (hdr : d + r ≤ m) (a : BitVec 64) (ha : InRange (u + BitVec.ofNat 64 d) r a) :
    InRange (u - 8#64) (m + 8) a := by
  unfold InRange at ha ⊢
  rw [BitVec.toNat_sub] at hu ⊢
  rw [BitVec.toNat_add, BitVec.toNat_ofNat] at ha
  simp only [BitVec.toNat_ofNat] at hu ⊢
  have : (2 ^ 64 - 8 % 2 ^ 64 + u.toNat) % 2 ^ 64 = u.toNat - 8 := by omega
  rw [this] at hu ⊢
  rw [Nat.mod_eq_of_lt (a := d) (by omega), Nat.mod_eq_of_lt (by omega)] at ha
  omega

theorem u_ge8 {u : BitVec 64} {m : Nat} (hne : u - 8#64 ≠ 0#64) (hu : (u - 8#64).toNat + (m + 8) ≤ 2 ^ 48) :
    8 ≤ u.toNat := by
  rcases Nat.lt_or_ge u.toNat 8 with h | h
  · exfalso
    rw [BitVec.toNat_sub] at hu; simp only [BitVec.toNat_ofNat] at hu
    rw [Nat.mod_eq_of_lt (by omega)] at hu; omega
  · exact h

/-- What `read` leaves in `secret`'s loop: the state `V` after the call from the loop head `W`. -/
def RdPost (T0 W V : State) (lo u : BitVec 64) (off d r n : Nat) : Prop :=
  V.pc = 0x1003874#64 ∧ V.sp = secQ T0 ∧
    (∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 29 → V.regs.read i = W.regs.read i) ∧
    (∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat ≤ 15 →
      (V.vregs.read i).extractLsb' 0 64 = (W.vregs.read i).extractLsb' 0 64) ∧
    V.regs.read 0#5 = BitVec.ofNat 64 r ∧
    MemFrame (fun a => InRange (u + BitVec.ofNat 64 d) r a ∨ stackBelow lo (secQ T0) a) W V ∧
    PermKept (fun _ => True) W V ∧ EnvKept W V ∧
    readBytes V.mem (u + BitVec.ofNat 64 d) r = (T0.os.fs.stdin.drop (off + d)).take r ∧
    (∃ e, W.os.fs.fds 0#64 = some e ∧
      V.os = { W.os with fs := W.os.fs.setFd 0#64 (some { e with offset := off + d + r }) }) ∧
    r = readCount T0.os.fs.stdin (off + d) (n - d)

/-- From the loop head with `d < n` bytes read: `cbz x19` (not taken), the three argument moves,
`bl read` and the call. `r` is the count `read` returns. -/
theorem sec_read {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    (hio : IoOk (kernelProgram k)) (htl : TokLike St) {S : Secrets} {T0 W : Bool → State}
    {env : HeapEnv} {L : Live} {R bb nn tt : Nat} {lo u : BitVec 64} {m n off d : Nat}
    (hcl : AfterClosed S) (hX : XI (addMem S (InRange u d)) W)
    (hW : ∀ b, SecL HInv env L R bb nn tt lo (T0 b) u m n off d (W b))
    (hd : d < n) (hn64 : n < 2 ^ 64) (hspe : (T0 false).sp = (T0 true).sp)
    (hstk : ∀ b a, stackBelow lo (T0 b).sp a → IsRw (T0 b).mem a ∧ ¬ InImage a ∧ env.others a)
    (hstkS : ∀ a, stackBelow lo (T0 false).sp a → S.mem a)
    (hlo : lo.toNat + 0x30 + osslStackNeed ≤ (T0 false).sp.toNat) (hsp48 : (T0 false).sp.toNat ≤ 2 ^ 48)
    (hin : ∀ b, StdinAt (T0 b) off) (hal0 : (T0 false).sp.toNat % 16 = 0)
    (h : ∀ (r : Nat) (V : Bool → State), r = readCount (T0 false).os.fs.stdin (off + d) (n - d) →
      XI (addMem S (InRange u (d + r))) V →
      (∀ b, RdPost (T0 b) (W b) (V b) lo u off d r n) →
      TReach k St V Q) :
    TReach k St W Q := by
  let Sd := addMem S (InRange u d)
  have hnl : ∀ o : Nat, 0x2000 ≤ o → o < 0x3000 →
      BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue :=
    fun o h1 h2 => by
      constructor <;> intro e <;> have := congrArg BitVec.toNat e <;>
        simp [loopHead, mainEpilogue] at this <;> omega
  have pW : ∀ i : BitVec 5, ¬ Sd.regs i → (W false).regs.read i = (W true).regs.read i :=
    fun i hi => hX.low.1 i hi
  -- cbz x19 (not taken)
  have h19 : ∀ b, (W b).regs.read 19#5 ≠ 0#64 := fun b => by
    rw [(hW b).x19]; intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (by omega)] at this; omega
  refine xstepR' htl 0x2860 (.cbz .W64 false (.gpr 19#5) 0x2c#64) (fun b => (W b).regs) 0x1003864#64
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (hnl _ (by decide) (by decide)) hX
    (fun b => (hW b).pc)
    (fun b => by rw [exec_cbz64 _ _ _ rfl, if_neg (h19 b), (hW b).pc]; rfl) pW ?_
  intro hX1
  -- mov w0, wzr
  let R1 : Bool → RegFile := fun b => (W b).regs.write 0#5 0#64
  have pR1 := pubw (R := fun b => (W b).regs) pW 0#5 (fun _ => 0#64) (fun _ => rfl)
  refine xstepR' htl 0x2864 (.logicalShift .W32 .ORR (.gpr 0#5) .xzr .xzr .LSL 0) R1 0x1003868#64
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (hnl _ (by decide) (by decide)) hX1
    (fun _ => rfl) (fun b => by rw [Q786.exec_movwzr _ _ rfl]; rfl) pR1 ?_
  intro hX2
  -- mov x1, x21
  let R2 : Bool → RegFile := fun b => (R1 b).write 1#5 ((R1 b).read 21#5)
  have hR1 : ∀ b, (R1 b).read 21#5 = u + BitVec.ofNat 64 d := fun b => by
    show ((W b).regs.write 0#5 0#64).read 21#5 = _
    rw [rd_write, if_neg (by decide), (hW b).x21]
  have pR2 := pubw (R := R1) pR1 1#5 (fun b => (R1 b).read 21#5) (fun _ => by rw [hR1, hR1])
  refine xstepR' htl 0x2868 (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 21#5) .LSL 0) R2 0x100386c#64
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (hnl _ (by decide) (by decide)) hX2
    (fun _ => rfl) (fun b => by rw [exec_movx _ _ _ rfl rfl]; rfl) pR2 ?_
  intro hX3
  -- mov x2, x19
  let R3 : Bool → RegFile := fun b => (R2 b).write 2#5 ((R2 b).read 19#5)
  have hR2 : ∀ b, (R2 b).read 19#5 = BitVec.ofNat 64 (n - d) := fun b => by
    show (((W b).regs.write 0#5 0#64).write 1#5 _).read 19#5 = _
    rw [rd_write, if_neg (by decide), rd_write, if_neg (by decide), (hW b).x19]
  have pR3 := pubw (R := R2) pR2 2#5 (fun b => (R2 b).read 19#5) (fun _ => by rw [hR2, hR2])
  refine xstepR' htl 0x286c (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 19#5) .LSL 0) R3 0x1003870#64
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (hnl _ (by decide) (by decide)) hX3
    (fun _ => rfl) (fun b => by rw [exec_movx _ _ _ rfl rfl]; rfl) pR3 ?_
  intro hX4
  -- bl read
  let R4 : Bool → RegFile := fun b => (R3 b).write 30#5 0x1003874#64
  have pR4 := pubw (R := R3) pR3 30#5 (fun _ => 0x1003874#64) (fun _ => rfl)
  refine xstepR' htl 0x2870 (.bl 0xb518#64) R4 readAddr rfl (by decide) (by decide) (by simp)
    rfl (fun _ _ => rfl) (hnl _ (by decide) (by decide)) hX4 (fun _ => rfl)
    (fun b => by
      rw [exec_bl]; dsimp only
      rw [show (0x1003870#64 : BitVec 64) + 4#64 = 0x1003874#64 by decide,
        show (0x1003870#64 : BitVec 64) + 0xb518#64 = readAddr by decide]) pR4 ?_
  intro hX5
  -- common facts
  have hspT : ∀ b, (T0 b).sp = (T0 false).sp := fun b => by cases b; rfl; exact hspe.symm
  generalize hs0 : (T0 false).sp = sp0 at hlo hsp48 hstkS hal0 hspT
  have hsq : ∀ b, secQ (T0 b) = sp0 - 0x30#64 := fun b => by
    show (T0 b).sp - 0x30#64 = _; rw [hspT b]
  have hqn : (sp0 - 0x30#64).toNat = sp0.toNat - 0x30 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat, osslStackNeed, heapStackNeed] at hlo ⊢; omega
  have hfr := fun b => (hW b).fresh
  have hne8 : u - 8#64 ≠ 0#64 := (hfr false).1
  have hub : (u - 8#64).toNat + ((m + 8)) ≤ 2 ^ 48 := (hfr false).2.2.2.1
  have hu8 : 8 ≤ u.toNat := u_ge8 hne8 hub
  have hun : u.toNat + m ≤ 2 ^ 48 := by
    rw [BitVec.toNat_sub] at hub; simp only [BitVec.toNat_ofNat] at hub
    rw [show (2 ^ 64 - 8 % 2 ^ 64 + u.toNat) % 2 ^ 64 = u.toNat - 8 by omega] at hub; omega
  have hdn := (hW false).dle
  have hnm := (hW false).nm
  have hud : (u + BitVec.ofNat 64 d).toNat = u.toNat + d := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := d) (by omega), Nat.mod_eq_of_lt (by omega)]
  have hblk : ∀ r, d + r ≤ m → ∀ a, InRange (u + BitVec.ofNat 64 d) r a → InRange (u - 8#64) (m + 8) a :=
    fun r hr a ha => inBlock hub hu8 hr a ha
  have hstq : ∀ b a, stackBelow lo (sp0 - 0x30#64) a → IsRw (W b).mem a ∧ ¬ InImage a ∧ env.others a :=
    fun b a ha => by
      have hb : stackBelow lo (T0 b).sp a := by
        rw [hspT b]; unfold stackBelow at ha ⊢; rw [hqn] at ha; omega
      have := hstk b a hb
      exact ⟨isRw_of_pv ((hW b).pk a (Or.inl this.2.2)).1 ((hW b).pk a (Or.inl this.2.2)).2 this.1,
        this.2.1, this.2.2⟩
  have hx0 : ∀ b, (R4 b).read 0#5 = 0#64 := fun b => by
    simp +decide only [R4, R3, R2, R1, rd_write, if_false, if_true, ↓reduceIte]
  have hx1 : ∀ b, (R4 b).read 1#5 = u + BitVec.ofNat 64 d := fun b => by
    have := hR1 b
    simp +decide only [R4, R3, R2, rd_write, if_false, if_true, ↓reduceIte] at this ⊢; exact this
  have hx2 : ∀ b, (R4 b).read 2#5 = BitVec.ofNat 64 (n - d) := fun b => by
    have := hR2 b
    simp +decide only [R4, R3, rd_write, if_false, if_true, ↓reduceIte] at this ⊢; exact this
  have hxr : ∀ b (i : BitVec 5), ¬ (i = 0#5 ∨ i = 1#5 ∨ i = 2#5 ∨ i = 30#5) → (R4 b).read i = (W b).regs.read i := by
    intro b i hi
    simp only [R4, R3, R2, R1, rd_write]
    simp only [show ¬ i = 30#5 from fun e => hi (Or.inr (Or.inr (Or.inr e))),
      show ¬ i = 2#5 from fun e => hi (Or.inr (Or.inr (Or.inl e))),
      show ¬ i = 1#5 from fun e => hi (Or.inr (Or.inl e)),
      show ¬ i = 0#5 from fun e => hi (Or.inl e), if_false]
  have hXsp : ∀ b, (W b).sp = sp0 - 0x30#64 := fun b => (hW b).sp.trans (hsq b)
  let pp := rdArgs Sd lo u n off d
  let X : Bool → State := fun b => { W b with regs := R4 b, pc := readAddr }
  have hlowX : LowEq pp.sec (X false) (X true) := by
    have := hX5.low
    exact lowEq_pubRegs (fun i => i = 0#5 ∨ i = 1#5 ∨ i = 2#5 ∨ i = 30#5) (fun i hi => by
      rcases hi with rfl | rfl | rfl | rfl
      · exact (hx0 false).trans (hx0 true).symm
      · exact (hx1 false).trans (hx1 true).symm
      · exact (hx2 false).trans (hx2 true).symm
      · rfl) this
  have hblkn : ∀ b a, InRange (u + BitVec.ofNat 64 d) (n - d) a →
      IsRw (W b).mem a ∧ ¬ InLive L a ∧ ¬ env.others a ∧ ¬ InImage a :=
    fun b a ha => (hfr b).2.2.2.2 a (hblk (n - d) (by omega) a ha)
  refine xcall hio.read pp htl hX5 (fun _ => rfl)
    (fun b => by show ((W b).sp).toNat % 16 = 0; rw [hXsp b, hqn]; omega) 0x1003874#64 (fun _ => rfl)
    (by decide) (by decide) (fun b => ?_) hlowX ?_
  · refine ⟨⟨⟨fun i hi _ => ?_, fun j hj => absurd hj (by simp [readShape]; omega)⟩, by simp [readShape], by simp [readShape],
      by simp [readShape], fun i hi h => ?_, fun h => h.2 (Or.inr (Or.inr (Or.inr rfl))), fun x hx => ?_,
      fun x hx => by simp [readShape] at hx, fun x hx a ha => ?_, fun x hx a ha hs => ?_,
      fun x hx a ha hf => ?_, ⟨?_, ?_, fun a ha => ?_⟩⟩, ?_, ?_⟩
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
    · simp [readShape, pp, rdArgs] at hx; subst hx
      refine ⟨by omega, ?_⟩; show (u + BitVec.ofNat 64 d).toNat + (n - d) ≤ 2 ^ 64; rw [hud]; omega
    · simp [readShape, pp, rdArgs] at hx; subst hx; exact (hblkn b a ha).1
    · simp [readShape, pp, rdArgs] at hx; subst hx
      have hs' : stackBelow lo (sp0 - 0x30#64) a := by rw [← hXsp b]; exact hs
      exact (hblkn b a ha).2.2.1 (hstq b a hs').2.2
    · simp [readShape, pp, rdArgs] at hx; subst hx
      exact (hblkn b a ha).2.2.2 (frozen_image hf)
    · show lo.toNat + 256 ≤ (W b).sp.toNat
      rw [hXsp b, hqn]; simp only [osslStackNeed, heapStackNeed] at hlo; omega
    · show (W b).sp.toNat ≤ 2 ^ 48
      rw [hXsp b, hqn]; omega
    · have hs' : stackBelow lo (sp0 - 0x30#64) a := by rw [← hXsp b]; exact ha
      exact ⟨(hstq b a hs').1, (hstq b a hs').2.1⟩
    · obtain ⟨e, he, hk, hr, -⟩ := hin b
      obtain ⟨e', he', hw⟩ := (hW b).fd0
      rw [he] at he'; cases he'
      exact ⟨_, hw, hk, hr, rfl⟩
    · show (u + BitVec.ofNat 64 d).toNat + (n - d) ≤ 2 ^ 48; rw [hud]; omega
  intro U hcs hil hlowU hpost
  let r := readCount (T0 false).os.fs.stdin (off + d) (n - d)
  have hstdX : ∀ b, (X b).os.fs.stdin = (T0 b).os.fs.stdin := fun b => (hW b).stdin
  have hlen : (T0 false).os.fs.stdin.length = (T0 true).os.fs.stdin.length := by
    have := hX.low.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [(hW false).stdin, (hW true).stdin] at this; exact this
  have hrb : ∀ b, readCount (X b).os.fs.stdin (off + d) (n - d) = r := fun b => by
    rw [hstdX b]; cases b; rfl; simp only [r, readCount, hlen]
  have hr : r ≤ n - d := by simp only [r, readCount]; omega
  have hP : ∀ b, SysPost lo (InBuf (u + BitVec.ofNat 64 d, readCount (X b).os.fs.stdin (off + d) (n - d))) (X b) (U b) ∧
      (U b).regs.read 0 = len64 (readCount (X b).os.fs.stdin (off + d) (n - d)) ∧
      readBytes (U b).mem (u + BitVec.ofNat 64 d) (readCount (X b).os.fs.stdin (off + d) (n - d)) =
        ((X b).os.fs.stdin.drop (off + d)).take (readCount (X b).os.fs.stdin (off + d) (n - d)) ∧
      ∃ e, (X b).os.fs.fds 0#64 = some e ∧ (U b).os = { (X b).os with fs := (X b).os.fs.setFd 0#64 (some { e with offset := off + d + readCount (X b).os.fs.stdin (off + d) (n - d) }) } :=
    fun b => (hpost b).2.2
  simp only [hrb] at hP
  have hsp : ∀ b, SysPost lo (InBuf (u + BitVec.ofNat 64 d, r)) (X b) (U b) := fun b => (hP b).1
  have hsub : (Secrets.afterCall pp.sec (fun i => i = 0#5)
      (fun a => InBuf (pp.arg.buf, readCount (X false).os.fs.stdin pp.arg.off pp.arg.n) a ∨
        stackBelow pp.stackLo (X false).sp a)).Sub (addMem S (InRange u (d + r))) := by
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i _ => hcl.vhi i, fun _ => hcl.flags, fun a ha => ?_⟩
    · rcases hi with h | ⟨h, -⟩
      · exact h.1
      · exact hcl.regs i h
    · rcases hi with h | h
      · exact h
      · exact hcl.vlo i h
    · rcases ha with (h | h) | h | h
      · exact Or.inl h
      · right; unfold InRange at h ⊢; omega
      · right
        have h' : InRange (u + BitVec.ofNat 64 d) r a := by
          have e := hrb false; simp only [pp, rdArgs] at h; rw [e] at h; exact h
        unfold InRange at h' ⊢; rw [hud] at h'; omega
      · left; apply hstkS
        unfold stackBelow at h ⊢; simp only [pp, rdArgs] at h
        have : (X false).sp.toNat = sp0.toNat - 0x30 := by show (W false).sp.toNat = _; rw [hXsp, hqn]
        omega
  have hXU : XI (addMem S (InRange u (d + r))) U :=
    xi_after (xi_mono hX5 ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h, fun a ha => by
      rcases ha with h | h
      · exact Or.inl h
      · right; unfold InRange at h ⊢; omega⟩) hil hlowU hsub
      (fun b => ⟨(hpost b).1, (hpost b).2.1⟩) (fun b => (hsp b).1.1)
  refine h r U rfl hXU (fun b => ⟨?_, ?_, fun i h1 h2 => ?_, fun i h1 h2 => (hsp b).1.2.2.2.2 i h1 h2,
    ?_, ?_, fun a _ => (hsp b).2.2.1 a trivial, ⟨(hsp b).2.2.2.1, fun a _ => (hsp b).2.2.1 a trivial,
      fun a ha => ?_⟩, ?_, ?_, ?_⟩)
  · exact (hsp b).1.2.1
  · rw [(hsp b).1.2.2.1]; exact (hW b).sp
  · rw [(hsp b).1.2.2.2.1 i h1 h2]
    show (R4 b).read i = _
    apply hxr b i
    have : 19 ≤ i.toNat := h1
    rintro (rfl | rfl | rfl | rfl) <;> simp at this h2
  · exact (hP b).2.1
  · have := (hsp b).2.1
    refine memFrame_mono this fun a ha => ?_
    rcases ha with ha | ha
    · exact Or.inl ha
    · right; rw [(hW b).sp] at ha; exact ha
  · have hni : InImage a := frozen_image ha
    refine ((hsp b).2.1 a ?_).2.2
    rintro (h' | h')
    · exact (hblkn b a (by unfold InBuf InRange at h'; unfold InRange; rw [hud] at h' ⊢; omega)).2.2.2 hni
    · have hs' : stackBelow lo (sp0 - 0x30#64) a := by rw [← hXsp b]; exact h'
      exact (hstq b a hs').2.1 hni
  · have := (hP b).2.2.1; rw [hstdX b] at this; exact this
  · exact (hP b).2.2.2
  · exact (hrb b).symm.trans (by rw [hstdX b])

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

/-- `S` with every memory byte secret (the secrets once the process has ended). -/
def allMem (S : Secrets) : Secrets := { S with mem := fun _ => True }

/-- After `read` returned `r`: `cmp x0, #0; add x21, x21, x0; sub x19, x19, x0; b.gt`. With
`r > 0` the loop head with `d + r` read; with `r = 0`, `mov w0, #2; bl exit`. -/
theorem sec_step {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    (hH : HeapOk_v2 (kernelProgram k) HInv) (hex : ExitOk (kernelProgram k)) (htl : TokLike St)
    (hstT : ∀ b u, Terminated u → St b u)
    {S : Secrets} {T0 W V : Bool → State}
    {env : HeapEnv} {L : Live} {R bb nn tt : Nat} {lo u : BitVec 64} {m n off d r : Nat}
    (hcl : AfterClosed S) (hW : ∀ b, SecL HInv env L R bb nn tt lo (T0 b) u m n off d (W b))
    (hd : d < n) (hn64 : n < 2 ^ 64) (hspe : (T0 false).sp = (T0 true).sp)
    (hstk : ∀ b a, stackBelow lo (T0 b).sp a → IsRw (T0 b).mem a ∧ ¬ InImage a ∧ env.others a)
    (hlo : lo.toNat + 0x30 + osslStackNeed ≤ (T0 false).sp.toNat) (hsp48 : (T0 false).sp.toNat ≤ 2 ^ 48)
    (hExS : ∀ a, ExitBytes a → ¬ S.mem a) (hev : ∀ b, ExitView (T0 b)) (hal0 : (T0 false).sp.toNat % 16 = 0)
    (hXV : XI (addMem S (InRange u (d + r))) V) (hV : ∀ b, RdPost (T0 b) (W b) (V b) lo u off d r n)
    (hnext : ∀ W' : Bool → State, 0 < r → XI (addMem S (InRange u (d + r))) W' →
      (∀ b, SecL HInv env L R bb nn tt lo (T0 b) u m n off (d + r) (W' b)) → TReach k St W' Q)
    (hshort : ∀ U : Bool → State, (∀ b, Terminated (U b)) → (∀ b, ImageLoaded (U b)) →
      LowEq (allMem S) (U false) (U true) → Q U) :
    TReach k St V Q := by
  have hnl : ∀ o : Nat, 0x2000 ≤ o → o < 0x3000 →
      BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue :=
    fun o h1 h2 => by
      constructor <;> intro e <;> have := congrArg BitVec.toNat e <;>
        simp [loopHead, mainEpilogue] at this <;> omega
  have hspT : ∀ b, (T0 b).sp = (T0 false).sp := fun b => by cases b; rfl; exact hspe.symm
  generalize hs0 : (T0 false).sp = sp0 at hlo hsp48 hspT hal0
  have hqn : (sp0 - 0x30#64).toNat = sp0.toNat - 0x30 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat, osslStackNeed, heapStackNeed] at hlo ⊢; omega
  have hsq : ∀ b, secQ (T0 b) = sp0 - 0x30#64 := fun b => by
    show (T0 b).sp - 0x30#64 = _; rw [hspT b]
  have hVsp : ∀ b, (V b).sp = sp0 - 0x30#64 := fun b => (hV b).2.1.trans (hsq b)
  have hrr : r ≤ n - d := by rw [(hV false).2.2.2.2.2.2.2.2.2.2]; simp only [readCount]; omega
  have hr63 : r < 2 ^ 63 := by rw [(hV false).2.2.2.2.2.2.2.2.2.2]; simp only [readCount, maxRwCount]; omega
  let Sr := addMem S (InRange u (d + r))
  have pV : ∀ i : BitVec 5, ¬ Sr.regs i → (V false).regs.read i = (V true).regs.read i :=
    fun i hi => hXV.low.1 i hi
  have hx0 : ∀ b, (V b).regs.read 0#5 = BitVec.ofNat 64 r := fun b => (hV b).2.2.2.2.1
  -- cmp x0, #0
  let P1 : PState := cmp64 (BitVec.ofNat 64 r) 0#64
  refine xstepR htl 0x2874 (.addSubImm .W64 .SUBS .xzr (.gpr 0#5) 0#12 false) (fun b => (V b).regs)
    (sp0 - 0x30#64) 0x1003878#64 (fun _ => P1) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (hnl _ (by decide) (by decide)) hXV (fun b => (hV b).1)
    (fun b => by rw [exec_cmpi0 _ _ rfl, hx0 b, (hV b).1, ← hVsp b]; rfl) pV (fun _ => rfl) ?_
  intro hX1
  -- add x21, x21, x0
  let R2 : Bool → RegFile := fun b => (V b).regs.write 21#5 ((V b).regs.read 21#5 + (V b).regs.read 0#5)
  have h21 : ∀ b, (V b).regs.read 21#5 = u + BitVec.ofNat 64 d := fun b => by
    rw [(hV b).2.2.1 21#5 (by decide) (by decide), (hW b).x21]
  have h19 : ∀ b, (V b).regs.read 19#5 = BitVec.ofNat 64 (n - d) := fun b => by
    rw [(hV b).2.2.1 19#5 (by decide) (by decide), (hW b).x19]
  have pR2 := pubw (R := fun b => (V b).regs) pV 21#5
    (fun b => (V b).regs.read 21#5 + (V b).regs.read 0#5) (fun _ => by rw [h21, h21, hx0, hx0])
  refine xstepR' htl 0x2878 (.addSubShift .W64 .ADD (.gpr 21#5) (.gpr 21#5) (.gpr 0#5) .LSL 0) R2
    0x100387c#64 rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (hnl _ (by decide) (by decide)) hX1 (fun _ => rfl) (fun b => by rw [exec_addr _ _ _ _ rfl rfl rfl]; rfl)
    pR2 ?_
  intro hX2
  -- sub x19, x19, x0
  let R3 : Bool → RegFile := fun b => (R2 b).write 19#5 ((R2 b).read 19#5 - (R2 b).read 0#5)
  have h19' : ∀ b, (R2 b).read 19#5 = BitVec.ofNat 64 (n - d) := fun b => by
    simp only [R2, rd_write]; simp +decide only [if_false, ↓reduceIte]; exact h19 b
  have h0' : ∀ b, (R2 b).read 0#5 = BitVec.ofNat 64 r := fun b => by
    simp only [R2, rd_write]; simp +decide only [if_false, ↓reduceIte]; exact hx0 b
  have pR3 := pubw (R := R2) pR2 19#5 (fun b => (R2 b).read 19#5 - (R2 b).read 0#5)
    (fun _ => by rw [h19', h19', h0', h0'])
  refine xstepR' htl 0x287c (.addSubShift .W64 .SUB (.gpr 19#5) (.gpr 19#5) (.gpr 0#5) .LSL 0) R3
    0x1003880#64 rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (hnl _ (by decide) (by decide)) hX2 (fun _ => rfl) (fun b => by rw [exec_subr _ _ _ _ rfl rfl rfl]; rfl)
    pR3 ?_
  intro hX3
  -- b.gt
  let pc4 : BitVec 64 := if 0 < r then 0x1003860#64 else 0x1003884#64
  refine xstepR' htl 0x2880 (.bCond .GT 0xffffffffffffffe0#64) R3 pc4 rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (hnl _ (by decide) (by decide)) hX3 (fun _ => rfl)
    (fun b => by
      have hc : ConditionHolds .GT P1 = decide (0 < r) := by
        rw [cond_gt0 _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)]
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show r < 2 ^ 64 by omega)]
      rw [exec_bcond]; dsimp only
      rw [hc]
      by_cases hr0 : 0 < r <;> simp [hr0, pc4] <;> rfl)
    pR3 ?_
  intro hX4
  have hR3 : ∀ b (i : BitVec 5), (R3 b).read i = if i = 19#5 then BitVec.ofNat 64 (n - (d + r))
      else if i = 21#5 then u + BitVec.ofNat 64 (d + r) else (V b).regs.read i := by
    intro b i
    show ((R2 b).write 19#5 _).read i = _
    rw [rd_write, h19' b, h0' b, ofNat_sub_ofNat _ _ hrr (by omega), Nat.sub_sub]
    simp only [R2, rd_write, h21 b, hx0 b, BitVec.add_assoc, BitVec.ofNat_add]
    all_goals (by_cases e19 : i = 19#5 <;> simp [e19])
  by_cases hr0 : 0 < r
  · have hpc4 : pc4 = 0x1003860#64 := by simp [pc4, hr0]
    simp only [hpc4] at hX4 ⊢
    refine hnext _ hr0 hX4 (fun b => ?_)
    obtain ⟨vpc, vsp, vregs, vv, vx0, vmf, vpk, vek, vbytes, ⟨e', he', vos⟩, vr⟩ := hV b
    have sW := hW b
    obtain ⟨e, he, hwe⟩ := sW.fd0
    rw [hwe] at he'; cases he'
    have hblk : ∀ a, InRange (u + BitVec.ofNat 64 d) r a → InRange (u - 8#64) (m + 8) a := by
      have hub := sW.fresh.2.2.2.1
      exact inBlock hub (u_ge8 sW.fresh.1 hub) (by have := sW.nm; omega)
    have hfrA : ∀ a, InRange (u - 8#64) (m + 8) a → ¬ env.others a ∧ ¬ InImage a :=
      fun a ha => ⟨(sW.fresh.2.2.2.2 a ha).2.2.1, (sW.fresh.2.2.2.2 a ha).2.2.2⟩
    have hstkq : ∀ a, stackBelow lo (secQ (T0 b)) a → stackBelow lo (T0 b).sp a := fun a ha => by
      rw [hsq b] at ha; rw [hspT b]; unfold stackBelow at ha ⊢; rw [hqn] at ha; omega
    have hstO : ∀ a, stackBelow lo (secQ (T0 b)) a → env.others a ∧ ¬ InImage a :=
      fun a ha => ⟨(hstk b a (hstkq a ha)).2.2, (hstk b a (hstkq a ha)).2.1⟩
    -- bytes outside the read buffer and the callee's stack are unchanged
    have hkeep : ∀ a, ¬ InRange (u + BitVec.ofNat 64 d) r a → ¬ stackBelow lo (secQ (T0 b)) a →
        (V b).mem.read8 a = (W b).mem.read8 a := fun a h1 h2 => (vmf a (by rintro (h | h); exact h1 h; exact h2 h)).2.2
    have hub := sW.fresh.2.2.2.1
    have hu8 := u_ge8 sW.fresh.1 hub
    have hun : u.toNat + m ≤ 2 ^ 48 := by
      rw [BitVec.toNat_sub] at hub; simp only [BitVec.toNat_ofNat] at hub
      rw [show (2 ^ 64 - 8 % 2 ^ 64 + u.toNat) % 2 ^ 64 = u.toNat - 8 by omega] at hub; omega
    have hdm : d + r ≤ m := by have := sW.nm; have := sW.dle; omega
    refine ⟨rfl, (hsq b).symm, ?_, ?_, ?_, ?_, fun i h1 h2 => ?_, fun i h1 h2 => (vv i h1 h2).trans (sW.vkeep i h1 h2),
      fun a ha => ?_, ?_, ⟨fun h => sW.fresh.1 h, sW.fresh.2.1, sW.fresh.2.2.1, sW.fresh.2.2.2.1, fun a ha => ?_⟩,
      ?_, ?_, ?_, ?_, ?_, ⟨e, he, ?_⟩, ?_, ?_, ?_, ?_, by have := sW.dle; omega, sW.nm⟩
    · show (R3 b).read 19#5 = _; rw [hR3]; simp
    · show (R3 b).read 20#5 = _; rw [hR3]; simp only [show (20#5 : BitVec 5) ≠ 19#5 by decide,
        show (20#5 : BitVec 5) ≠ 21#5 by decide, if_false]; rw [vregs 20#5 (by decide) (by decide)]; exact sW.x20
    · show (R3 b).read 21#5 = _; rw [hR3]; simp
    · show (R3 b).read 29#5 = _; rw [hR3]; simp only [show (29#5 : BitVec 5) ≠ 19#5 by decide,
        show (29#5 : BitVec 5) ≠ 21#5 by decide, if_false]; rw [vregs 29#5 (by decide) (by decide)]; exact sW.x29
    · show (R3 b).read i = _
      have n19 : i ≠ 19#5 := fun e => by subst e; simp at h1
      have n21 : i ≠ 21#5 := fun e => by subst e; simp at h1
      rw [hR3]; simp only [n19, n21, if_false]
      rw [vregs i (by omega) (by omega)]; exact sW.keep i h1 h2
    · show (V b).mem.read8 a = _
      rw [← sW.frm a ha]
      refine hkeep a (fun h => ?_) (fun h => ?_)
      · have := hfrA a (hblk a h)
        have hs : stackBelow lo (T0 b).sp a := by
          unfold InRange at ha; unfold stackBelow; unfold secQ at ha
          rw [hspT b] at ha ⊢; rw [hqn] at ha; simp only [osslStackNeed, heapStackNeed] at hlo; omega
        exact this.1 (hstk b a hs).2.2
      · unfold stackBelow at h; unfold InRange at ha; omega
    · refine hH.frame _ _ _ _ _ _ _ _ sW.inv ⟨fun a => vpk a trivial, fun a hl ho _ => ?_, ?_, ?_, ?_, vek.1⟩
      · refine hkeep a (fun h => hl ?_) (fun h => ho (hstO a h).1)
        exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), hblk a h⟩
      · show (V b).os.brk = (W b).os.brk; rw [vos]
      · show (V b).os.brkStart = (W b).os.brkStart; rw [vos]
      · show (V b).os.physMemAvail = (W b).os.physMemAvail; rw [vos]
    · obtain ⟨f1, f2, f3, f4⟩ := sW.fresh.2.2.2.2 a ha
      exact ⟨isRw_of_pv (vpk a trivial).1 (vpk a trivial).2 f1, f2, f3, f4⟩
    · show readLe (V b).mem _ 8 = m
      rw [← sW.pre]
      refine readLe_congr fun j hj => hkeep _ (fun h => ?_) (fun h => (hfrA _ (by
        simp only [InRange, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)).1 (hstO _ h).1)
      simp only [InRange, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat] at h; omega
    · show readBytes (V b).mem u (d + r) = _
      rw [readBytes_split, take_drop_split, vbytes, ← sW.bytes]
      congr 1
      refine readBytes_congr fun j hj => hkeep _ (fun h => ?_) (fun h => ?_)
      · simp only [InRange, BitVec.toNat_add, BitVec.toNat_ofNat] at h; omega
      · have := (hstO _ h).1
        refine (hfrA _ ?_).1 this
        simp only [InRange, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    · show (V b).os.fs.stdin = _; rw [vos, ← sW.stdin]; rfl
    · show (V b).os.fs.entries = _; rw [vos, ← sW.entries]; rfl
    · intro fd hfd
      show (V b).os.fs.fds fd = _; rw [vos, ← sW.fds fd hfd]
      simp [FsState.setFd, hfd]
    · show (V b).os.fs.fds 0#64 = _; rw [vos]
      simp [FsState.setFd, Nat.add_assoc]
    · obtain ⟨o1, o2, o3, o4, o5, o6⟩ := sW.osk
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · show (V b).os.brkStart = _; rw [vos]; exact o1
      · show (V b).os.trace = _; rw [vos]; exact o2
      · show (V b).os.sigActions = _; rw [vos]; exact o3
      · show (V b).os.sigAltStack = _; rw [vos]; exact o4
      · show (V b).os.sigMask = _; rw [vos]; exact o5
      · show (V b).os.sigPending = _; rw [vos]; exact o6
    · refine memFrame_mono (memFrame_trans sW.mf vmf) fun a ha => ?_
      rcases ha with ha | ha | ha
      · exact ha
      · exact Or.inl ⟨(sW.fresh.2.2.2.2 a (hblk a ha)).2.1, (hfrA a (hblk a ha)).1, (hfrA a (hblk a ha)).2⟩
      · exact Or.inr (Or.inr (Or.inl (hstkq a ha)))
    · exact permKept_trans sW.pk fun a _ => vpk a trivial
    · exact envKept_trans sW.ek vek
  · have hr00 : r = 0 := by omega
    have hpc4 : pc4 = 0x1003884#64 := by simp [pc4, hr0]
    simp only [hpc4] at hX4 ⊢
    -- mov w0, #2
    let R5 : Bool → RegFile := fun b => (R3 b).write 0#5 ((2#16 : BitVec 16).zeroExtend 64)
    have pR5 := pubw (R := R3) pR3 0#5 (fun _ => (2#16 : BitVec 16).zeroExtend 64) (fun _ => rfl)
    refine xstepR' htl 0x2884 (.moveWide .W32 .MOVZ (.gpr 0#5) 2#16 0) R5 0x1003888#64 rfl (by decide)
      (by decide) (by simp) rfl (fun _ _ => rfl) (hnl _ (by decide) (by decide)) hX4 (fun _ => rfl)
      (fun b => by rw [exec_movz32 _ _ _ rfl]; rfl) pR5 ?_
    intro hX5
    -- bl exit
    let R6 : Bool → RegFile := fun b => (R5 b).write 30#5 0x100388c#64
    have pR6 := pubw (R := R5) pR5 30#5 (fun _ => 0x100388c#64) (fun _ => rfl)
    refine xstepR' htl 0x2888 (.bl 0x7930#64) R6 exitAddr rfl (by decide) (by decide) (by simp)
      rfl (fun _ _ => rfl) (hnl _ (by decide) (by decide)) hX5 (fun _ => rfl)
      (fun b => by
        rw [exec_bl]; dsimp only
        rw [show (0x1003888#64 : BitVec 64) + 4#64 = 0x100388c#64 by decide,
          show (0x1003888#64 : BitVec 64) + 0x7930#64 = exitAddr by decide]) pR6 ?_
    intro hX6
    let pp : PlainArgs Unit := { sec := { Sr with regs := fun i => Sr.regs i ∧ ¬ i = 0#5 }, stackLo := lo, arg := () }
    have hlowY := lowEq_pubRegs (fun i => i = 0#5) (fun i hi => by subst hi; rfl) hX6.low
    have hstkq : ∀ b a, stackBelow lo (sp0 - 0x30#64) a → stackBelow lo (T0 b).sp a := fun b a ha => by
      rw [hspT b]; unfold stackBelow at ha ⊢; rw [hqn] at ha; omega
    refine xcall hex pp htl hX6 (fun _ => rfl) (fun b => by show (sp0 - 0x30#64).toNat % 16 = 0; rw [hqn]; omega)
      0x100388c#64 (fun _ => rfl) (by decide) (by decide) (fun b => ?_) hlowY ?_
    · obtain ⟨vpc, vsp, vregs, vv, vx0, vmf, vpk, vek, vbytes, ⟨e', he', vos⟩, vr⟩ := hV b
      have sW := hW b
      have hblk0 : ∀ a, InRange (u - 8#64) (m + 8) a → ¬ InImage a := fun a ha => (sW.fresh.2.2.2.2 a ha).2.2.2
      have hub := sW.fresh.2.2.2.1
      have hu8 := u_ge8 sW.fresh.1 hub
      have hdm : d ≤ m := by have := sW.nm; have := sW.dle; omega
      have hinb : ∀ a, InRange u (d + r) a → InRange (u - 8#64) (m + 8) a := fun a ha => by
        simp only [InRange, BitVec.toNat_sub, BitVec.toNat_ofNat] at ha ⊢; omega
      refine ⟨exitView_frame (hev b) (envKept_trans sW.ek vek) (memFrame_trans sW.mf vmf) ?_, ?_, ?_, ?_⟩
      · intro a ha hfp
        obtain ⟨hi, hhs, her⟩ := exitBytes_facts ha
        rcases hfp with (h | h | h | h | h) | h | h
        · exact h.2.2 hi
        · exact hhs h
        · exact (hstk b a h).2.1 hi
        · exact her h
        · exact h
        · unfold InRange at h; omega
        · rw [hsq b] at h; exact (hstk b a (hstkq b a h)).2.1 hi
      · intro a ha hs
        rcases hs with h | h
        · exact hExS a ha h
        · exact hblk0 a (hinb a h) (exitBytes_facts ha).1
      · exact fun h => h.2 rfl
      · refine ⟨?_, ?_, fun a ha => ?_⟩
        · show lo.toNat + exitStackNeed ≤ (sp0 - 0x30#64).toNat
          rw [hqn]; simp only [exitStackNeed, osslStackNeed, heapStackNeed] at hlo ⊢; omega
        · show (sp0 - 0x30#64).toNat ≤ 2 ^ 48; rw [hqn]; omega
        · have hs : stackBelow lo (T0 b).sp a := hstkq b a ha
          have := hstk b a hs
          refine ⟨?_, this.2.1⟩
          show IsRw (V b).mem a
          have p1 := sW.pk a (Or.inl this.2.2)
          have p2 := vpk a trivial
          exact isRw_of_pv (p2.1.trans p1.1) (p2.2.trans p1.2) this.1
    · intro U hcs hil hlowU hpost
      have hterm : ∀ b, Terminated (U b) := fun b => Or.inl ⟨_, (hpost b).2.2⟩
      refine TReach.done (fun b => hstT b _ (hterm b)) (hshort U hterm hil (lowEq_mono ?_ hlowU))
      refine ⟨fun i hi => ?_, fun i hi => ?_, fun i _ => hcl.vhi i, fun _ => hcl.flags, fun _ _ => trivial⟩
      · rcases hi with h | ⟨h, -⟩
        · exact h.1
        · exact hcl.regs i h
      · rcases hi with h | h
        · exact h
        · exact hcl.vlo i h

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

theorem secProMem_reads (s : State) (q : BitVec 64) :
    (secProMem s q).read64 q = s.regs.read 29#5 ∧
    (secProMem s q).read64 (q + 8#64) = s.regs.read 30#5 ∧
    (secProMem s q).read64 (q + 0x10#64) = s.regs.read 21#5 ∧
    (secProMem s q).read64 (q + 0x20#64) = s.regs.read 20#5 ∧
    (secProMem s q).read64 (q + 0x20#64 + 8#64) = s.regs.read 19#5 := by
  have e0 : q = q + BitVec.ofNat 64 0 := by simp
  have e8 : q + 8#64 = q + BitVec.ofNat 64 8 := rfl
  have e10 : q + 0x10#64 = q + BitVec.ofNat 64 0x10 := rfl
  have e20 : q + 0x20#64 = q + BitVec.ofNat 64 0x20 := rfl
  have e28 : q + 0x20#64 + 8#64 = q + BitVec.ofNat 64 0x28 := by rw [BitVec.add_assoc]; rfl
  unfold secProMem
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [e10, e28, e20, e8]
    conv => lhs; arg 2; rw [e0]
    rw [read64_write64_apart _ _ _ _ (apart_q q 0 0x10 (by decide) (by decide) (by decide)),
      read64_write64_apart _ _ _ _ (apart_q q 0 0x28 (by decide) (by decide) (by decide)),
      read64_write64_apart _ _ _ _ (apart_q q 0 0x20 (by decide) (by decide) (by decide)),
      read64_write64_apart _ _ _ _ (apart_q q 0 8 (by decide) (by decide) (by decide)), ← e0,
      read64_write64_same]
  · rw [e10, e28, e20, e8,
      read64_write64_apart _ _ _ _ (apart_q q 8 0x10 (by decide) (by decide) (by decide)),
      read64_write64_apart _ _ _ _ (apart_q q 8 0x28 (by decide) (by decide) (by decide)),
      read64_write64_apart _ _ _ _ (apart_q q 8 0x20 (by decide) (by decide) (by decide)),
      read64_write64_same]
  · rw [read64_write64_same]
  · rw [e10, e28, e20,
      read64_write64_apart _ _ _ _ (apart_q q 0x20 0x10 (by decide) (by decide) (by decide)),
      read64_write64_apart _ _ _ _ (apart_q q 0x20 0x28 (by decide) (by decide) (by decide)),
      read64_write64_same]
  · rw [e10, e28,
      read64_write64_apart _ _ _ _ (apart_q q 0x28 0x10 (by decide) (by decide) (by decide)),
      read64_write64_same]

/-- `secret`'s loop: from the loop head with `d` bytes read, to the loop head with all `n` read,
or `exit(2)` on short standard input. -/
theorem sec_loop {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    (hH : HeapOk_v2 (kernelProgram k) HInv) (hio : IoOk (kernelProgram k)) (hex : ExitOk (kernelProgram k))
    (htl : TokLike St) (hstT : ∀ b u, Terminated u → St b u)
    {S : Secrets} {T0 : Bool → State}
    {env : HeapEnv} {L : Live} {R bb nn tt : Nat} {lo u : BitVec 64} {m n off : Nat}
    (hcl : AfterClosed S) (hn64 : n < 2 ^ 64) (hspe : (T0 false).sp = (T0 true).sp)
    (hstk : ∀ b a, stackBelow lo (T0 b).sp a → IsRw (T0 b).mem a ∧ ¬ InImage a ∧ env.others a)
    (hstkS : ∀ a, stackBelow lo (T0 false).sp a → S.mem a)
    (hlo : lo.toNat + 0x30 + osslStackNeed ≤ (T0 false).sp.toNat) (hsp48 : (T0 false).sp.toNat ≤ 2 ^ 48)
    (hal0 : (T0 false).sp.toNat % 16 = 0) (hin : ∀ b, StdinAt (T0 b) off)
    (hExS : ∀ a, ExitBytes a → ¬ S.mem a) (hev : ∀ b, ExitView (T0 b))
    (hdone : ∀ W : Bool → State, XI (addMem S (InRange u n)) W →
      (∀ b, SecL HInv env L R bb nn tt lo (T0 b) u m n off n (W b)) → TReach k St W Q)
    (hshort : ∀ U : Bool → State, (∀ b, Terminated (U b)) → (∀ b, ImageLoaded (U b)) →
      LowEq (allMem S) (U false) (U true) → Q U) :
    ∀ d (W : Bool → State), XI (addMem S (InRange u d)) W →
      (∀ b, SecL HInv env L R bb nn tt lo (T0 b) u m n off d (W b)) → TReach k St W Q := by
  suffices H : ∀ j d (W : Bool → State), n - d ≤ j → XI (addMem S (InRange u d)) W →
      (∀ b, SecL HInv env L R bb nn tt lo (T0 b) u m n off d (W b)) → TReach k St W Q from
    fun d W hX hW => H (n - d) d W (Nat.le_refl _) hX hW
  intro j
  induction j with
  | zero =>
    intro d W hj hX hW
    have hdn := (hW false).dle
    have : d = n := by omega
    subst this
    exact hdone W hX hW
  | succ j ih =>
    intro d W hj hX hW
    by_cases hdn : d = n
    · subst hdn; exact hdone W hX hW
    have hd : d < n := by have := (hW false).dle; omega
    refine sec_read hio htl hcl hX hW hd hn64 hspe hstk hstkS hlo hsp48 hin hal0 ?_
    intro r V hr hXV hV
    exact sec_step hH hex htl hstT hcl hW hd hn64 hspe hstk hlo hsp48 hExS hev hal0 hXV hV
      (fun W' hr0 hX' hW' => ih (d + r) W' (by omega) hX' hW') hshort

/-- What a `secret(n, room)` call entered at `T0` leaves at its return `Z` (per run): the block `u`
of `m` bytes holding the next `n` bytes of standard input. -/
structure SecPost (HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop) (env : HeapEnv)
    (L : Live) (R bb nn tt : Nat) (lo : BitVec 64) (T0 : State) (u : BitVec 64)
    (m n off : Nat) (Z : State) : Prop where
  pc : Z.pc = T0.regs.read 30#5
  sp : Z.sp = T0.sp
  x0 : Z.regs.read 0#5 = u
  keep : ∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 30 → Z.regs.read i = T0.regs.read i
  vkeep : ∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat ≤ 15 →
    (Z.vregs.read i).extractLsb' 0 64 = (T0.vregs.read i).extractLsb' 0 64
  inv : HInv env (L ++ [(u - 8#64, m + 8)]) R (bb - mallocPhysCost (m + 8))
    (nn - mapCountCost (m + 8)) (tt - mapByteCost (m + 8)) Z
  fresh : FreshBlock env.others L Z.mem (u - 8#64) (m + 8)
  pre : readLe Z.mem (u - 8#64) 8 = m
  bytes : readBytes Z.mem u n = (T0.os.fs.stdin.drop off).take n
  stdin : Z.os.fs.stdin = T0.os.fs.stdin
  entries : Z.os.fs.entries = T0.os.fs.entries
  fds : ∀ fd, fd ≠ 0#64 → Z.os.fs.fds fd = T0.os.fs.fds fd
  fd0 : ∃ e, T0.os.fs.fds 0#64 = some e ∧ Z.os.fs.fds 0#64 = some { e with offset := off + n }
  osk : Z.os.brkStart = T0.os.brkStart ∧ Z.os.trace = T0.os.trace ∧
    Z.os.sigActions = T0.os.sigActions ∧ Z.os.sigAltStack = T0.os.sigAltStack ∧
    Z.os.sigMask = T0.os.sigMask ∧ Z.os.sigPending = T0.os.sigPending
  mf : MemFrame (SecFp env L lo T0) T0 Z
  pk : PermKept (fun a => env.others a ∨ InLive L a) T0 Z
  ek : EnvKept T0 Z
  nm : n ≤ m

theorem xi_regs' {S : Secrets} {T : Bool → State} (h : XI S T) (Rf : Bool → RegFile) (pc' : BitVec 64)
    (hpub : ∀ i : BitVec 5, ¬ S.regs i → (Rf false).read i = (Rf true).read i) :
    XI S (fun b => { T b with regs := Rf b, pc := pc' }) := by
  obtain ⟨g, il, en, low⟩ := h
  obtain ⟨_, l2, l3, l4, l5, l6, l7, l8, _, l10, l11, l12, l13, l14, l15⟩ := low
  exact ⟨fun b => g b, il, en, ⟨hpub, l2, l3, l4, l5, l6, l7, l8, rfl, l10, l11, l12, l13, l14, l15⟩⟩

/-- `ldp xa, xb, [sp], #off`, the same `sp` in both runs. -/
theorem tstepLdpPost {S : Bool → State} (pcv : BitVec 64) (o : Nat) (d1 d2 : BitVec 5)
    (off sp spv : BitVec 64) (v1 v2 : Bool → BitVec 64)
    (hdec : decode (word o) = some (.ldp .W64 false (.gpr d1) (.gpr d2) (.PostIndex .sp off)))
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (h1 : (d1 == 31#5) = false) (h2 : (d2 == 31#5) = false)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hns : ∀ b, ¬ St b (S b))
    (hsp : ∀ b, (S b).sp = sp) (hal : ∀ b, (S b).spAligned = true)
    (hr1 : ∀ b, RwN (S b).mem sp 8) (hr2 : ∀ b, RwN (S b).mem (sp + 8#64) 8)
    (hv1 : ∀ b, (S b).mem.read64 sp = v1 b) (hv2 : ∀ b, (S b).mem.read64 (sp + 8#64) = v2 b)
    (hspv : sp + off = spv)
    (h : TReach k St (fun b => { S b with regs := ((S b).regs.write d1 (v1 b)).write d2 (v2 b), sp := spv, pc := pcv + 4#64 }) Q) :
    TReach k St S Q := by
  refine tstep pcv o _ [.memRead sp 8, .memRead (sp + 8#64) 8]
    (fun b s => { s with regs := (s.regs.write d1 (v1 b)).write d2 (v2 b), sp := spv, pc := pcv + 4#64 })
    hdec ha ho h4 (by simp) hg hpc hns (fun b => ?_) (fun b => ?_) (clean_read2 _ _ _ _) h
  · have hr1' := hr1 b; have hr2' := hr2 b; rw [← hsp b] at hr1' hr2'
    rw [exec_ldpPost _ _ _ _ h1 h2 (hal b) hr1' hr2', hsp b, hv1 b, hv2 b, hspv, hpc b]
  · have hr1' := hr1 b; have hr2' := hr2 b; rw [← hsp b] at hr1' hr2'
    rw [eff_ldpPost _ _ _ _ _ (hg b).2.2 (hal b) hr1' hr2', hsp b]

theorem exec_ret_regs (s : State) (R : RegFile) (hR : s.regs = R) (tgt : BitVec 64)
    (h : R.read 30#5 = tgt) : execInstPure (.ret (.gpr 30#5)) s = { s with pc := tgt } := by
  subst hR; exact exec_ret' s tgt h

/-- `secret`'s exit from the loop head with all `n` bytes read: `cbz x19` (taken), `mov x0, x20`,
the register restores and `ret`. -/
theorem sec_epi {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    (hH : HeapOk_v2 (kernelProgram k) HInv) (htl : TokLike St) {S : Secrets} {T0 W : Bool → State}
    {env : HeapEnv} {L : Live} {R bb nn tt : Nat} {lo u : BitVec 64} {m n off : Nat}
    (hX : XI (addMem S (InRange u n)) W) (hW : ∀ b, SecL HInv env L R bb nn tt lo (T0 b) u m n off n (W b))
    (hspe : (T0 false).sp = (T0 true).sp)
    (hstk : ∀ b a, stackBelow lo (T0 b).sp a → IsRw (T0 b).mem a ∧ ¬ InImage a ∧ env.others a)
    (hlo : lo.toNat + 0x30 + osslStackNeed ≤ (T0 false).sp.toNat) (hsp48 : (T0 false).sp.toNat ≤ 2 ^ 48)
    (hal0 : (T0 false).sp.toNat % 16 = 0)
    (hT0r : ∀ i, ¬ S.regs i → (T0 false).regs.read i = (T0 true).regs.read i)
    (h30 : (T0 false).regs.read 30#5 = (T0 true).regs.read 30#5)
    (h : ∀ Z : Bool → State, XI (addMem S (InRange u n)) Z →
      (∀ b, SecPost HInv env L R bb nn tt lo (T0 b) u m n off (Z b)) → TReach k St Z Q) :
    TReach k St W Q := by
  have hnl : ∀ o : Nat, 0x2000 ≤ o → o < 0x3000 →
      BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue :=
    fun o h1 h2 => by
      constructor <;> intro e <;> have := congrArg BitVec.toNat e <;>
        simp [loopHead, mainEpilogue] at this <;> omega
  have hspT : ∀ b, (T0 b).sp = (T0 false).sp := fun b => by cases b; rfl; exact hspe.symm
  generalize hs0 : (T0 false).sp = sp0 at hlo hsp48 hspT hal0
  have hqn : (sp0 - 0x30#64).toNat = sp0.toNat - 0x30 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat, osslStackNeed, heapStackNeed] at hlo ⊢; omega
  have hsq : ∀ b, secQ (T0 b) = sp0 - 0x30#64 := fun b => by
    show (T0 b).sp - 0x30#64 = _; rw [hspT b]
  let q := sp0 - 0x30#64
  have hWsp : ∀ b, (W b).sp = q := fun b => (hW b).sp.trans (hsq b)
  let Sn := addMem S (InRange u n)
  have pW : ∀ i : BitVec 5, ¬ Sn.regs i → (W false).regs.read i = (W true).regs.read i :=
    fun i hi => hX.low.1 i hi
  -- cbz x19 (taken)
  have h19 : ∀ b, (W b).regs.read 19#5 = 0#64 := fun b => by rw [(hW b).x19]; simp
  refine xstepR' htl 0x2860 (.cbz .W64 false (.gpr 19#5) 0x2c#64) (fun b => (W b).regs) 0x100388c#64
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (hnl _ (by decide) (by decide)) hX
    (fun b => (hW b).pc)
    (fun b => by rw [exec_cbz64 _ _ _ rfl, if_pos (h19 b), (hW b).pc]; rfl) pW ?_
  intro hX1
  -- mov x0, x20
  let R2 : Bool → RegFile := fun b => (W b).regs.write 0#5 ((W b).regs.read 20#5)
  have pR2 := pubw (R := fun b => (W b).regs) pW 0#5 (fun b => (W b).regs.read 20#5)
    (fun _ => by rw [(hW false).x20, (hW true).x20])
  refine xstepR' htl 0x288c (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 20#5) .LSL 0) R2 0x1003890#64
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (hnl _ (by decide) (by decide)) hX1
    (fun _ => rfl) (fun b => by rw [exec_movx _ _ _ rfl rfl]; rfl) pR2 ?_
  intro hX2
  have hqal : q.toNat % 16 = 0 := by show (sp0 - 0x30#64).toNat % 16 = 0; rw [hqn]; omega
  have hfrm : ∀ b a, InRange q 0x30 a → (W b).mem.read8 a = (secProMem (T0 b) q).read8 a :=
    fun b a ha => by
      have := (hW b).frm a (by rw [hsq b]; exact ha); rw [hsq b] at this; exact this
  have h30' : 0x30 ≤ sp0.toNat := by simp only [osslStackNeed, heapStackNeed] at hlo; omega
  have hrd : ∀ b (c : Nat), c + 8 ≤ 0x30 →
      (W b).mem.read64 (q + BitVec.ofNat 64 c) = (secProMem (T0 b) q).read64 (q + BitVec.ofNat 64 c) :=
    fun b c hc => read64_congr (P := InRange q 0x30) (fun a ha => hfrm b a ha) _ (fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact frame_off sp0 (c + i) (by omega) h30')
  have hrw : ∀ b (c : Nat), c + 8 ≤ 0x30 → RwN (W b).mem (q + BitVec.ofNat 64 c) 8 := fun b c hc i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have ha := frame_off sp0 (c + i) (by omega) h30'
    have hb : stackBelow lo (T0 b).sp (sp0 - 0x30#64 + BitVec.ofNat 64 (c + i)) := by
      rw [hspT b]; exact frame_below (by simp only [osslStackNeed, heapStackNeed] at hlo; omega) ha
    have := hstk b _ hb
    exact isRw_of_pv ((hW b).pk _ (Or.inl this.2.2)).1 ((hW b).pk _ (Or.inl this.2.2)).2 this.1
  have hR := fun b => secProMem_reads (T0 b) q
  have pT : ∀ i : BitVec 5, ¬ Sn.regs i → (T0 false).regs.read i = (T0 true).regs.read i := hT0r
  -- ldp x20, x19, [sp, #0x20]
  let R3 : Bool → RegFile := fun b => ((R2 b).write 20#5 ((T0 b).regs.read 20#5)).write 19#5 ((T0 b).regs.read 19#5)
  have pR3 := pubw (R := fun b => (R2 b).write 20#5 ((T0 b).regs.read 20#5))
    (pubw (R := R2) pR2 20#5 (fun b => (T0 b).regs.read 20#5) (pT 20#5)) 19#5
    (fun b => (T0 b).regs.read 19#5) (pT 19#5)
  refine tstepLdp (BitVec.ofNat 64 (0x1001000 + 0x2890)) 0x2890 20#5 19#5 (.Offset .sp 0x20#64) (q + 0x20#64)
    (fun b => (T0 b).regs.read 20#5) (fun b => (T0 b).regs.read 19#5) rfl rfl (by decide) (by decide)
    rfl rfl hX2.good (fun _ => rfl)
    (fun b => not_stop htl (hX2.good b).2.1 (hnl 0x2890 (by decide) (by decide)).1 (hnl 0x2890 (by decide) (by decide)).2)
    (fun b => by
      simp only [checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned]
      show (((W b).sp &&& 0b1111#64) == 0#64) = true
      rw [hWsp b]; exact spAligned_of hqal)
    (fun b => by
      show ((W b).sp + 0x20#64, none) = _
      rw [hWsp b])
    (fun b => hrw b 0x20 (by decide))
    (fun b => by rw [BitVec.add_assoc]; exact hrw b 0x28 (by decide))
    (fun b => by rw [show q + 0x20#64 = q + BitVec.ofNat 64 0x20 from rfl]; exact (hrd b 0x20 (by decide)).trans (hR b).2.2.2.1)
    (fun b => by
      rw [show q + 0x20#64 + 8#64 = q + BitVec.ofNat 64 0x28 by rw [BitVec.add_assoc]; rfl]
      exact (hrd b 0x28 (by decide)).trans (by rw [← show q + 0x20#64 + 8#64 = q + BitVec.ofNat 64 0x28 by rw [BitVec.add_assoc]; rfl]; exact (hR b).2.2.2.2)) ?_
  have hX3 := xi_regs' hX2 R3 (BitVec.ofNat 64 (0x1001000 + 0x2890) + 4#64) pR3
  -- ldr x21, [sp, #0x10]
  let R4 : Bool → RegFile := fun b => (R3 b).write 21#5 ((T0 b).regs.read 21#5)
  have pR4 := pubw (R := R3) pR3 21#5 (fun b => (T0 b).regs.read 21#5) (pT 21#5)
  refine tstepLdr (BitVec.ofNat 64 (0x1001000 + 0x2894)) 0x2894 .W64 .X64 21#5 (.Offset .sp 0x10#64)
    (q + 0x10#64) (fun b => (T0 b).regs.read 21#5) rfl rfl (by decide) (by decide) rfl hX3.good
    (fun _ => show (BitVec.ofNat 64 (0x1001000 + 0x2890) + 4#64 : BitVec 64) = BitVec.ofNat 64 (0x1001000 + 0x2894) by decide)
    (fun b => not_stop htl (hX3.good b).2.1 (by show _ + 4#64 ≠ _; decide) (by show _ + 4#64 ≠ _; decide))
    (fun b => by
      simp only [checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned]
      show (((W b).sp &&& 0b1111#64) == 0#64) = true
      rw [hWsp b]; exact spAligned_of hqal)
    (fun b => by
      show ((W b).sp + 0x10#64, none) = _
      rw [hWsp b])
    (fun b => canRead_rw (hrw b 0x10 (by decide)))
    (fun b => by
      simp only [ldVal, Mem.readSized]
      show (W b).mem.read64 (q + BitVec.ofNat 64 0x10) = _
      exact (hrd b 0x10 (by decide)).trans (hR b).2.2.1) ?_
  have hX4 := xi_regs' hX3 R4 (BitVec.ofNat 64 (0x1001000 + 0x2894) + 4#64) pR4
  -- ldp x29, x30, [sp], #0x30
  let R5 : Bool → RegFile := fun b => ((R4 b).write 29#5 ((T0 b).regs.read 29#5)).write 30#5 ((T0 b).regs.read 30#5)
  have pR5 := pubw (R := fun b => (R4 b).write 29#5 ((T0 b).regs.read 29#5))
    (pubw (R := R4) pR4 29#5 (fun b => (T0 b).regs.read 29#5) (pT 29#5)) 30#5
    (fun b => (T0 b).regs.read 30#5) (fun _ => h30)
  have hq0 : q = q + BitVec.ofNat 64 0 := by simp
  refine tstepLdpPost (BitVec.ofNat 64 (0x1001000 + 0x2898)) 0x2898 29#5 30#5 0x30#64 q sp0
    (fun b => (T0 b).regs.read 29#5) (fun b => (T0 b).regs.read 30#5) rfl rfl (by decide) (by decide)
    rfl rfl hX4.good
    (fun _ => show (BitVec.ofNat 64 (0x1001000 + 0x2894) + 4#64 : BitVec 64) = BitVec.ofNat 64 (0x1001000 + 0x2898) by decide)
    (fun b => not_stop htl (hX4.good b).2.1 (by show _ + 4#64 ≠ _; decide) (by show _ + 4#64 ≠ _; decide))
    (fun b => hWsp b)
    (fun b => by show (((W b).sp &&& 0b1111#64) == 0#64) = true; rw [hWsp b]; exact spAligned_of hqal)
    (fun b => by rw [hq0]; exact hrw b 0 (by decide))
    (fun b => hrw b 8 (by decide))
    (fun b => by
      show (W b).mem.read64 q = _
      rw [hq0, hrd b 0 (by decide), ← hq0]; exact (hR b).1)
    (fun b => by
      show (W b).mem.read64 (q + BitVec.ofNat 64 8) = _
      exact (hrd b 8 (by decide)).trans (hR b).2.1)
    (by show sp0 - 0x30#64 + 0x30#64 = sp0; exact BitVec.sub_add_cancel _ _) ?_
  have hX5 : XI Sn (fun b => { W b with regs := R5 b, sp := sp0, pc := BitVec.ofNat 64 (0x1001000 + 0x2898) + 4#64 }) :=
    xi_congr (fun b => rfl) (xi_regs hX4 R5 sp0 (BitVec.ofNat 64 (0x1001000 + 0x2898) + 4#64)
      (fun b => (W b).pstate) pR5 (fun hf => hX4.low.2.2.2.1 hf))
  -- ret
  have hT30 : ∀ b, (T0 b).regs.read 30#5 = (T0 false).regs.read 30#5 := fun b => by
    cases b; rfl; exact h30.symm
  have hR5 : ∀ b (i : BitVec 5), (R5 b).read i =
      if i = 30#5 then (T0 b).regs.read 30#5 else if i = 29#5 then (T0 b).regs.read 29#5
      else if i = 21#5 then (T0 b).regs.read 21#5 else if i = 19#5 then (T0 b).regs.read 19#5
      else if i = 20#5 then (T0 b).regs.read 20#5 else if i = 0#5 then (W b).regs.read 20#5
      else (W b).regs.read i := fun b i => by
    simp only [R5, R4, R3, R2, rd_write]
  refine xstepR' htl 0x289c (.ret (.gpr 30#5)) R5 ((T0 false).regs.read 30#5) rfl (by decide)
    (by decide) (by simp) rfl (fun _ _ => rfl) (hnl _ (by decide) (by decide)) hX5
    (fun _ => show (BitVec.ofNat 64 (0x1001000 + 0x2898) + 4#64 : BitVec 64) = BitVec.ofNat 64 (0x1001000 + 0x289c) by decide)
    (fun b => by
      have e : (R5 b).read 30#5 = (T0 false).regs.read 30#5 := by rw [hR5]; simp only [if_true]; exact hT30 b
      exact exec_ret_regs _ (R5 b) rfl _ e)
    pR5 ?_
  intro hX6
  refine h _ hX6 (fun b => ?_)
  have sW := hW b
  refine ⟨(hT30 b).symm, (hspT b).symm, ?_, fun i h1 h2 => ?_, sW.vkeep,
    hH.frame _ _ _ _ _ _ _ _ sW.inv ⟨fun _ => ⟨rfl, rfl⟩, fun _ _ _ _ => rfl, rfl, rfl, rfl, rfl⟩,
    sW.fresh, sW.pre, by rw [Nat.add_zero] at *; exact sW.bytes, sW.stdin, sW.entries, sW.fds,
    sW.fd0, sW.osk, sW.mf, sW.pk, sW.ek, sW.nm⟩
  · show (R5 b).read 0#5 = u
    rw [hR5]; simp only [show (0#5 : BitVec 5) ≠ 30#5 by decide, show (0#5 : BitVec 5) ≠ 29#5 by decide,
      show (0#5 : BitVec 5) ≠ 21#5 by decide, show (0#5 : BitVec 5) ≠ 19#5 by decide,
      show (0#5 : BitVec 5) ≠ 20#5 by decide, if_false, if_true]
    exact sW.x20
  · show (R5 b).read i = _
    rw [hR5]
    by_cases e30 : i = 30#5
    · simp [e30]
    by_cases e29 : i = 29#5
    · simp [e29]
    by_cases e21 : i = 21#5
    · simp [e21]
    by_cases e19 : i = 19#5
    · simp [e19]
    by_cases e20 : i = 20#5
    · simp [e20]
    have e0 : i ≠ 0#5 := fun e => by subst e; simp at h1
    simp only [e30, e29, e21, e19, e20, e0, if_false]
    have h22 : 22 ≤ i.toNat := by
      have : i.toNat ≠ 19 := fun e => e19 (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
      have : i.toNat ≠ 20 := fun e => e20 (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
      have : i.toNat ≠ 21 := fun e => e21 (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
      omega
    have h28 : i.toNat ≤ 28 := by
      have : i.toNat ≠ 29 := fun e => e29 (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
      have : i.toNat ≠ 30 := fun e => e30 (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
      omega
    exact sW.keep i h22 h28

/-- **`secret(n, room)`** (`0x100382c`) as a call lemma: `OPENSSL_malloc(max(n, room, 1))`, then
`read` until `n` bytes of standard input are in the block; on short standard input `exit(2)`.
The caller's secrets `S` grow by the block's first `n` bytes. -/
theorem treach_secret {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    (hH : HeapOk_v2 (kernelProgram k) HInv) (hO : OsslOk (kernelProgram k) HInv)
    (hio : IoOk (kernelProgram k)) (hex : ExitOk (kernelProgram k))
    (htl : TokLike St) (hstT : ∀ b u, Terminated u → St b u)
    {S : Secrets} {T : Bool → State} (env : HeapEnv) (L : Live)
    (R bb nn tt : Nat) (lo n room : BitVec 64) (off : Nat)
    (hX : XI S T) (hcl : AfterClosed S)
    (hpc : ∀ b, (T b).pc = 0x100382c#64)
    (h0 : ∀ b, (T b).regs.read 0#5 = n) (h1 : ∀ b, (T b).regs.read 1#5 = room)
    (h30 : (T false).regs.read 30#5 = (T true).regs.read 30#5)
    (hal : (T false).sp.toNat % 16 = 0)
    (hlo : lo.toNat + 0x30 + osslStackNeed ≤ (T false).sp.toNat) (hsp48 : (T false).sp.toNat ≤ 2 ^ 48)
    (hstk : ∀ b a, stackBelow lo (T b).sp a → IsRw (T b).mem a ∧ ¬ InImage a ∧ env.others a)
    (hstkS : ∀ a, stackBelow lo (T false).sp a → S.mem a)
    (hinv : ∀ b, HInv env L R bb nn tt (T b))
    (hsecL : ∀ a, S.mem a → InLive L a ∨ env.others a)
    (hhooks : ∀ b, OsslHooksOff (T b)) (hhs : ∀ a, OsslHookBytes a → ¬ S.mem a)
    (hreq : (secReq n room).toNat + 8 < 2 ^ 64 ∧ (secReq n room).toNat + 8 ≤ R ∧
      mallocPhysCost ((secReq n room).toNat + 8) ≤ bb ∧
      mapCountCost ((secReq n room).toNat + 8) ≤ nn ∧ mapByteCost ((secReq n room).toNat + 8) ≤ tt)
    (hin : ∀ b, StdinAt (T b) off)
    (hExS : ∀ a, ExitBytes a → ¬ S.mem a) (hev : ∀ b, ExitView (T b))
    (hdone : ∀ (u : BitVec 64) (Z : Bool → State), XI (addMem S (InRange u n.toNat)) Z →
      (∀ b, SecPost HInv env L R bb nn tt lo (T b) u (secReq n room).toNat n.toNat off (Z b)) →
      TReach k St Z Q)
    (hshort : ∀ U : Bool → State, (∀ b, Terminated (U b)) → (∀ b, ImageLoaded (U b)) →
      LowEq (allMem S) (U false) (U true) → Q U) :
    TReach k St T Q := by
  have hspe : (T false).sp = (T true).sp := hX.low.2.2.2.2.2.2.2.1
  refine sec_entry hH hO htl env L R bb nn tt lo n room off hX hcl hpc h0 h1 hal hlo hsp48 hstk
    hstkS hinv hsecL hhooks hhs hreq hin ?_
  intro u W hXW hW
  have hX0 : XI (addMem S (InRange u 0)) W :=
    xi_mono hXW ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h, fun _ h => Or.inl h⟩
  exact sec_loop hH hio hex htl hstT hcl n.isLt hspe hstk hstkS hlo hsp48 hal hin hExS hev
    (fun W' hX' hW' => sec_epi hH htl hX' hW' hspe hstk hlo hsp48 hal (fun i hi => hX.low.1 i hi) h30
      (hdone u)) hshort 0 W hX0 hW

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

/-- The slots after the search: slot `v = lowestFreePub` is free, appended if needed. -/
def slots1 (sl : List (Option SlotPub)) : List (Option SlotPub) :=
  if lowestFreePub sl = sl.length then sl ++ [none] else sl

structure SAt (H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (E : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (C : HeapEnv → BitVec 64 → Ctx → State → Prop) (env : HeapEnv)
    (p : DrvArgs) (s W : Bool → State) (kind : Nat) (a : Aead) (K T : Nat) (dir : Bool)
    (p1 : DrvArgs) : Prop where
  xi : XI (drvSec p false) W
  pc : ∀ b, (W b).pc = 0x1001b54#64
  sp : ∀ b, (W b).sp = p.sp
  dm : ∀ b, DrvMem H E env p1 (W b)
  fr : ∀ b, DrvFrame env p (s b) (W b)
  dit : ∀ b, (W b).dit = (s b).dit
  -- the intermediate parameter
  e_argv : p1.argv = p.argv
  e_argp : p1.argp = p.argp
  e_args : p1.args = p.args
  e_sp : p1.sp = p.sp
  e_lo : p1.stackLo = p.stackLo
  e_R : p1.R = p.R
  e_O : p1.O = p.O
  e_Q : p1.Q = p.Q
  e_i : p1.i = p.i
  e_pos : p1.pos = p.pos
  e_slots : p1.slots = slots1 p.slots
  e_cap : p1.cap = p.cap ∨ (tableGrowReqs p ≠ [] ∧ p1.cap = if p.cap = 0 then 4 else 2 * p.cap)
  c_phys : p.b + drvUsedPhys p ≤ p1.b + drvUsedPhys p1
  c_count : p.n + drvUsedCount p ≤ p1.n + drvUsedCount p1
  c_bytes : p.t + drvUsedBytes p ≤ p1.t + drvUsedBytes p1
  -- the credits left for `secret` and the context
  r_phys : errIfFirst p1 errFirstPhys + mallocPhysCost (max K 1 + 8) + mallocPhysCost (ctxSize + 8)
    ≤ p1.b
  r_count : errIfFirst p1 errFirstCount + mapCountCost (max K 1 + 8) + mapCountCost (ctxSize + 8)
    ≤ p1.n
  r_bytes : errIfFirst p1 errFirstBytes + mapByteCost (max K 1 + 8) + mapByteCost (ctxSize + 8)
    ≤ p1.t
  r_R : 400 ≤ p1.R ∧ max K 1 + 8 ≤ p1.R ∧ ctxSize + 8 ≤ p1.R
  -- contexts kept since the entry
  ck : ∀ b, ∀ y ∈ p.ctxs, ∀ c, C env y.q c (s b) → C env y.q c (W b)
  -- registers
  cs : ∀ b (i : BitVec 5), 20 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 23#5 → i ≠ 24#5 → i ≠ 25#5 →
    i ≠ 26#5 → i ≠ 27#5 → i ≠ 28#5 → (W b).regs.read i = (s b).regs.read i
  x0 : ∀ b, (W b).regs.read 0#5 = BitVec.ofNat 64 K
  x1 : ∀ b, (W b).regs.read 1#5 = 0#64
  x19 : ∀ b, (W b).regs.read 19#5 = BitVec.ofNat 64 kind
  x23 : ∀ b, (W b).regs.read 23#5 = BitVec.ofNat 64 (lowestFreePub p.slots)
  x25 : ∀ b, (W b).regs.read 25#5 = if kind = 0 then 1#64 else 0#64
  x26 : ∀ b, (W b).regs.read 26#5 = BitVec.ofNat 64 T
  x27 : ∀ b, (W b).regs.read 27#5 = aeadAddr a
  x28 : ∀ b, (W b).regs.read 28#5 = BitVec.ofNat 64 K
  -- `main`'s locals
  l70 : ∀ b, (W b).mem.read64 (p.sp + 0x70#64) = BitVec.ofNat 64 p.i
  l68 : ∀ b, (W b).mem.read64 (p.sp + 0x68#64) = (s b).regs.read 25#5
  l60 : ∀ b, (W b).mem.read32 (p.sp + 0x60#64) = if dir then 1#32 else 0#32
  l78 : ∀ b, readLe (W b).mem (p.sp + 0x78#64) 8 = p.args.length + 1
  -- the parse
  kle2 : kind ≤ 2
  dirk : dir = true → kind = 2
  spec : parseTok p.tok = some (.make (mkOf kind dir) a K T)
  kle : K ≤ maxLen
  tle : T ≤ maxLen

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

/-- A kept image byte off the driver's globals. -/
def KG (a : BitVec 64) : Prop := KeptImg a ∧ ¬ DrvGlobals a

theorem kg_range (x : BitVec 64) (n : Nat)
    (h : 0x1000000 ≤ x.toNat ∧ x.toNat + n ≤ 0x1012000 ∧
      (x.toNat + n ≤ 0x1011218 ∨ 0x1011218 + 0x3a0 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x1011000 ∨ 0x1011000 + 4 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x1011004 ∨ 0x1011004 + 4 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x1011020 ∨ 0x1011020 + 0x60 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x10115e0 ∨ 0x10115e0 + 0x840 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x10110f8 ∨ 0x10110f8 + 8 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x10110ba ∨ 0x10110ba + 1 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x10110ac ∨ 0x10110ac + 4 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x1011008 ∨ 0x1011008 + 24 ≤ x.toNat)) :
    ∀ j, j < n → KG (x + BitVec.ofNat 64 j) := by
  intro j hj
  have e := toNat_add_ofNat x j (by omega)
  unfold KG DrvGlobals KeptImg InImage HeapStatic ErrStatic InErrno InRange mallocCtxAddr
    mallocLockAddr mallocReplacedAddr bsslThreadLocalAddr muslTsdAddr tdTsdAddr tdTsdUsedAddr errnoAddr
    slotsAddr
  simp only [e, BitVec.toNat_ofNat]
  omega

theorem kg_in (x : BitVec 64) (n : Nat)
    (h : 0x1000000 ≤ x.toNat ∧ x.toNat + n ≤ 0x1012000 ∧
      (x.toNat + n ≤ 0x1011218 ∨ 0x1011218 + 0x3a0 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x1011000 ∨ 0x1011000 + 4 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x1011004 ∨ 0x1011004 + 4 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x1011020 ∨ 0x1011020 + 0x60 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x10115e0 ∨ 0x10115e0 + 0x840 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x10110f8 ∨ 0x10110f8 + 8 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x10110ba ∨ 0x10110ba + 1 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x10110ac ∨ 0x10110ac + 4 ≤ x.toNat) ∧
      (x.toNat + n ≤ 0x1011008 ∨ 0x1011008 + 24 ≤ x.toNat)) :
    ∀ a, InRange x n a → KG a := by
  intro a ha
  unfold InRange at ha
  unfold KG DrvGlobals KeptImg InImage HeapStatic ErrStatic InErrno InRange mallocCtxAddr
    mallocLockAddr mallocReplacedAddr bsslThreadLocalAddr muslTsdAddr tdTsdAddr tdTsdUsedAddr errnoAddr
    slotsAddr
  simp only [BitVec.toNat_ofNat]
  omega

theorem kg_le {m m' : Memory} (x : BitVec 64) (n : Nat)
    (hk : ∀ a, KG a → m'.read8 a = m.read8 a) (hr : ∀ j, j < n → KG (x + BitVec.ofNat 64 j)) :
    readLe m' x n = readLe m x n :=
  readLe_congr fun j hj => hk _ (hr j hj)

/-- `DrvMem` at `p'` (same command line, stack, input position) from `DrvMem` at `p` earlier. -/
theorem drvMem_mk {prog : Program} (hH : HeapOk_v2 prog H) {s₀ s : State}
    (hd : DrvMem H E env p s₀) (p' : DrvArgs)
    (e1 : p'.argv = p.argv) (e2 : p'.argp = p.argp) (e3 : p'.args = p.args) (e4 : p'.sp = p.sp)
    (e5 : p'.stackLo = p.stackLo)
    (hH' : H env p'.L p'.R p'.b p'.n p'.t s) (hE' : E env p'.O p'.Q s) (hB' : DrvBlocks p')
    (hPre : ∀ x ∈ p'.ctxs, readLe s.mem (x.q - 8#64) 8 = ctxSize)
    (hst : s.status = .Running) (hsp : s.sp = s₀.sp)
    (hpk : ∀ a, env.others a ∨ InImage a →
      s.mem.perm a = s₀.mem.perm a ∧ s.mem.vmMeta a = s₀.mem.vmMeta a)
    (hbo : ∀ a, env.others a → ¬ (MainFrame p a ∨ DrvScratch p a) → s.mem.read8 a = s₀.mem.read8 a)
    (hbi : ∀ a, KG a → s.mem.read8 a = s₀.mem.read8 a)
    (hSl : readLe s.mem slotsAddr 8 = p'.tab.toNat)
    (hNs : readLe s.mem nslotsAddr 8 = p'.slots.length)
    (hCap : readLe s.mem capAddr 8 = p'.cap)
    (hLe : p'.slots.length ≤ p'.cap) (hC0 : p'.cap = 0 → p'.tab = 0#64)
    (hEnt : ∀ (j : Nat) (h : j < p'.slots.length), SlotEntryAt s.mem p'.tab j (p'.slots[j]'h))
    (hIn : ∃ e, s.os.fs.fds 0#64 = some e ∧ e.kind = .stdio ∧ e.accMode.canRead = true ∧
      e.offset = p'.pos)
    (hOut : ∃ e, s.os.fs.fds 1#64 = some e ∧ e.kind = .stdio ∧ e.accMode.canWrite = true)
    (htp : s.tpidrEl0 = s₀.tpidrEl0) :
    DrvMem H E env p' s := by
  obtain ⟨d1, d2, dH, dE, dB, dPre, dHk, dEnv, dSl, dNs, dCap, dLe, dC0, dEnt, dArgv, dAb, dPb,
    dIn, dOut, dReg, dAo, dDis, dExit, dAl, dLo, dHi⟩ := hd
  have rdI : ∀ a, InImage a → IsReadable s₀.mem a → IsReadable s.mem a := fun a hi h =>
    isReadable_of_pv (hpk a (Or.inr hi)).1 (hpk a (Or.inr hi)).2 h
  have rdO : ∀ a, env.others a → IsReadable s₀.mem a → IsReadable s.mem a := fun a hi h =>
    isReadable_of_pv (hpk a (Or.inl hi)).1 (hpk a (Or.inl hi)).2 h
  have rwI : ∀ a, InImage a → IsRw s₀.mem a → IsRw s.mem a := fun a hi h =>
    isRw_of_pv (hpk a (Or.inr hi)).1 (hpk a (Or.inr hi)).2 h
  have rwO : ∀ a, env.others a → IsRw s₀.mem a → IsRw s.mem a := fun a hi h =>
    isRw_of_pv (hpk a (Or.inl hi)).1 (hpk a (Or.inl hi)).2 h
  have hDis : ∀ a, ArgvMem p a → s.mem.read8 a = s₀.mem.read8 a := fun a ha =>
    hbo a (dAo a ha) (fun h => dDis a h ha)
  have eMF : ∀ a, (MainFrame p' a ∨ DrvScratch p' a) ↔ (MainFrame p a ∨ DrvScratch p a) := by
    intro a; unfold MainFrame DrvScratch; rw [e4, e5]
  have eAM : ∀ a, ArgvMem p' a ↔ ArgvMem p a := by
    intro a; unfold ArgvMem; rw [e1, e2, e3]
  refine ⟨hst, hsp.trans (d2.trans e4.symm), hH', hE', hB', hPre, ?_, ?_, hSl, hNs, hCap, hLe, hC0,
    hEnt, ?_, by rw [e1, e3]; exact dAb, ?_, hIn, hOut,
    fun a ha => ⟨(dReg a ((eMF a).1 ha)).1, rwO a (dReg a ((eMF a).1 ha)).1 (dReg a ((eMF a).1 ha)).2⟩,
    fun a ha => dAo a ((eAM a).1 ha), fun a h1 h2 => dDis a ((eMF a).1 h1) ((eAM a).1 h2), ?_,
    by rw [e4]; exact dAl, by rw [e4, e5]; exact dLo, by rw [e4]; exact dHi⟩
  · intro a ha
    exact ⟨rdI a (hooks_image ha) (dHk a ha).1, (hbi a (kg_in _ _ (by decide) a ha)).trans (dHk a ha).2⟩
  · exact ⟨htp.trans dEnv.1, fun a ha => rwI a (inWritableImage_inImage ha) (dEnv.2.1 a ha),
      fun a ha => (hbi a (kg_in vmlockAddr 8 (by decide) a ha)).trans (dEnv.2.2 a ha)⟩
  · -- the command line
    obtain ⟨a1, a2, a3⟩ := dArgv
    refine ⟨by rw [e2, e3]; exact a1, fun j hj => ⟨?_, ?_⟩,
      fun a ha => rdO a (dAo a ((eAM a).1 ha)) (a3 a ((eAM a).1 ha))⟩
    · have hj' : j < p.argp.length := by rw [← e2]; exact hj
      have q1 : (p'.argp[j]'hj) = p.argp[j]'hj' := by simp only [e2]
      rw [q1, e1, ← (a2 j hj').1]
      refine readLe_congr fun i hi => hDis _ (Or.inl ?_)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_off _ _ _ (by omega) (by omega)
    · have hj' : j < p.argp.length := by rw [← e2]; exact hj
      have q1 : (p'.argp[j]'hj) = p.argp[j]'hj' := by simp only [e2]
      rw [q1, e3]
      refine (readBytes_congr fun i hi => hDis _ (Or.inr ⟨j, hj', ?_⟩)).trans (a2 j hj').2
      exact inRange_off _ _ _ hi (by have := dPb j hj'; omega)
  · intro j hj
    have hj' : j < p.argp.length := by rw [← e2]; exact hj
    have q1 : (p'.argp[j]'hj) = p.argp[j]'hj' := by simp only [e2]
    rw [q1, e3]; exact dPb j hj'
  · -- the exit path's view
    obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12⟩ := dExit
    have il : ∀ (x : BitVec 64) (n : Nat), (∀ j, j < n → KG (x + BitVec.ofNat 64 j)) →
        readLe s.mem x n = readLe s₀.mem x n := fun x n h => kg_le x n hbi h
    refine ⟨fun a ha => rdI a (exitBytes_image ha) (x1 a ha), fun a ha => rwI a ?_ (x2 a ha), ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · revert ha; unfold InImage InRange oflLockAddr; simp only [BitVec.toNat_ofNat]; omega
    · rw [il _ _ (kg_range _ _ (by decide)), il _ _ (kg_range _ _ (by decide))]; exact x3
    · rw [il _ _ (kg_range _ _ (by decide))]; exact x4
    · rw [il _ _ (kg_range _ _ (by decide))]; exact x5
    · rw [hbi _ ?_]
      · exact x6
      · exact kg_in (libcAddr + 3#64) 1 (by decide) _ ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
    · rw [il _ _ (kg_range _ _ (by decide))]; exact x7
    · rw [il _ _ (kg_range _ _ (by decide))]; exact x8
    · rw [il _ _ (kg_range _ _ (by decide))]; exact x9
    · rw [il _ _ (kg_range _ _ (by decide))]; exact x10
    · rw [il _ _ (kg_range _ _ (by decide)), il _ _ (kg_range _ _ (by decide))]; exact x11
    · rw [il _ _ (kg_range _ _ (by decide)), il _ _ (kg_range _ _ (by decide))]; exact x12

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

theorem cbz_w (s : State) (off : BitVec 64) (d : BitVec 5) (c : BitVec 8) (hd : (d == 31#5) = false)
    (h : s.regs.read d = zb8 c) :
    execInstPure (.cbz .W32 false (.gpr d) off) s
      = { s with pc := if c = 0#8 then s.pc + off else s.pc + 4#64 } := by
  rw [Q786.exec_cbz32]
  congr 1
  rw [w32_zero _ _ _ h hd, b_z32']
  by_cases hc : c = 0#8 <;> simp [hc]

/-- The live byte is zero exactly at a free slot. -/
theorem entB_zero {p : DrvArgs} {j : Nat} (hj : j < p.slots.length) :
    entB p j = 0#8 ↔ p.slots[j]? = some none := by
  unfold entB
  rw [List.getElem?_eq_getElem hj]
  cases p.slots[j] with
  | none => simp
  | some x => by_cases hz : x.zeroed <;> simp [hz]

/-- The search loop's head (`0x1001ac0`), at slot `j`. -/
structure LHead (p : DrvArgs) (s₀ X Y0 : Bool → State) (R : BitVec 64 → Prop) (j : Nat) : Prop where
  inv : CallInv p s₀ X R
  pc : ∀ b, (X b).pc = BitVec.ofNat 64 (0x1001000 + 0xac0)
  mem : ∀ b, (X b).mem = (Y0 b).mem
  ag : Agree [8#5, 9#5, 23#5] Y0 X
  jlt : j < p.slots.length
  used : ∀ i, i < j → p.slots[i]? ≠ some none
  x0 : ∀ b, (X b).regs.read 0#5 = p.tab
  x8 : ∀ b, (X b).regs.read 8#5 = BitVec.ofNat 64 (16 * j + 9)
  x23 : ∀ b, (X b).regs.read 23#5 = BitVec.ofNat 64 j
  x24 : ∀ b, (X b).regs.read 24#5 = BitVec.ofNat 64 p.slots.length

theorem ofNat_ne_of_lt {a b : Nat} (h : a < b) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun e => by
  have := congrArg BitVec.toNat e
  simp only [BitVec.toNat_ofNat] at this
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hb] at this
  omega

theorem scan_loop {p : DrvArgs} {s₀ Y0 : Bool → State} {R : BitVec 64 → Prop} (htl : TokLike St)
    (hn : 16 * p.slots.length + 25 < 2 ^ 64)
    (hent : ∀ b j, j < p.slots.length →
      (Y0 b).mem.read8 (p.tab + BitVec.ofNat 64 (16 * j + 9)) = entB p j ∧
      (Y0 b).mem.canRead (p.tab + BitVec.ofNat 64 (16 * j + 9)) 1 = true) :
    ∀ (f j : Nat) (X : Bool → State), p.slots.length - j ≤ f → LHead p s₀ X Y0 R j →
    (∀ (j : Nat) (Z : Bool → State), j < p.slots.length → p.slots[j]? = some none →
      (∀ i, i < j → p.slots[i]? ≠ some none) → CallInv p s₀ Z R →
      (∀ b, (Z b).pc = BitVec.ofNat 64 (0x1001000 + 0xb40)) → Agree [8#5, 9#5, 23#5] Y0 Z →
      (∀ b, (Z b).mem = (Y0 b).mem) → (∀ b, (Z b).regs.read 23#5 = BitVec.ofNat 64 j) →
      TReach k St Z Q) →
    (∀ Z : Bool → State, (∀ i, i < p.slots.length → p.slots[i]? ≠ some none) → CallInv p s₀ Z R →
      (∀ b, (Z b).pc = BitVec.ofNat 64 (0x1001000 + 0xaec)) → Agree [8#5, 9#5, 23#5] Y0 Z →
      (∀ b, (Z b).mem = (Y0 b).mem) →
      (∀ b, (Z b).regs.read 23#5 = BitVec.ofNat 64 p.slots.length) → TReach k St Z Q) →
    TReach k St X Q := by
  intro f
  induction f with
  | zero => intro j X hf hX; exact absurd hX.jlt (by omega)
  | succ f ih =>
  intro j X hf hX hfound hfull
  have hjl := hX.jlt
  obtain ⟨hr8, hcr⟩ := hent false j hjl
  have pX : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (X false).regs.read i = (X true).regs.read i :=
    fun i hi => hX.inv.low.1 i (by simpa [drvSec] using hi)
  let ea : BitVec 64 := p.tab + BitVec.ofNat 64 (16 * j + 9)
  let c : BitVec 8 := entB p j
  -- ldrb w9, [x0, x8]
  refine cldr htl 0xac0 .W32 .B8 9#5 (.RegOffset (.gpr 0#5) (.gpr 8#5) .UXTX 0) ea (zb8 c) rfl
    (by decide) (by decide) rfl (by decide) (by decide) hX.inv hX.pc
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, extendVal, CpuState.readReg64,
        show ((0#5 : BitVec 5) == 31#5) = false from rfl, show ((8#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      rw [hX.x0 b, hX.x8 b]
      simp [ea])
    (fun b => by rw [hX.mem b]; exact (hent b j hjl).2)
    (fun b => by
      simp only [ldVal, Mem.readSized]; rw [hX.mem b, (hent b j hjl).1]; exact zx_ldb _) ?_
  intro h1
  let R1 : Bool → RegFile := fun b => (X b).regs.write 9#5 (zb8 c)
  have pR1 := pubw_any (R := fun b => (X b).regs) pX 9#5 (zb8 c)
  have hpc1 : ∀ b, ({ X b with regs := R1 b, pc := BitVec.ofNat 64 (0x1001000 + (0xac0 + 4)) } : State).pc =
      BitVec.ofNat 64 (0x1001000 + 0xac4) := fun _ => rfl
  by_cases hz : c = 0#8
  · -- cbz taken: slot j is free
    have hfree : p.slots[j]? = some none := (entB_zero hjl).1 hz
    refine cstep htl 0xac4 (.cbz .W32 false (.gpr 9#5) 0x0000000000000018#64) R1
      (BitVec.ofNat 64 (0x1001000 + 0xadc)) (fun b => (X b).pstate) rfl (by decide) (by decide)
      (by simp) rfl (fun _ _ => rfl) (by decide) h1 hpc1
      (fun b => by rw [cbz_w _ _ _ c rfl (rws _ _ _), if_pos hz]; rfl) pR1 ?_
    intro h2
    -- cmp x23, x24
    let ps : PState := cmp64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 p.slots.length)
    refine cstep htl 0xadc (.addSubShift .W64 .SUBS .xzr (.gpr 23#5) (.gpr 24#5) .LSL 0) R1
      (BitVec.ofNat 64 (0x1001000 + 0xae0)) (fun _ => ps) rfl (by decide) (by decide)
      (by simp) rfl (fun _ _ => rfl) (by decide) h2 (fun _ => rfl)
      (fun b => by
        rw [exec_cmpx _ _ _ rfl rfl]
        have e23 : (R1 b).read 23#5 = BitVec.ofNat 64 j := by rw [rwn _ _ (by decide)]; exact hX.x23 b
        have e24 : (R1 b).read 24#5 = BitVec.ofNat 64 p.slots.length := by
          rw [rwn _ _ (by decide)]; exact hX.x24 b
        dsimp only; rw [e23, e24]; rfl) pR1 ?_
    intro h3
    refine cstep htl 0xae0 (.bCond .NE 0x0000000000000060#64) R1 (BitVec.ofNat 64 (0x1001000 + 0xb40))
      (fun _ => ps) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h3 (fun _ => rfl)
      (fun b => by
        rw [exec_bcond]; dsimp only
        rw [cond_ne, decide_eq_true (ofNat_ne_of_lt hjl (by omega)), if_pos rfl]; rfl) pR1 ?_
    intro h4
    refine hfound j _ hjl hfree hX.used h4 (fun _ => rfl) (fun b r hr => ?_) (fun b => hX.mem b)
      (fun b => by show (R1 b).read 23#5 = _; rw [rwn _ _ (by decide)]; exact hX.x23 b)
    show (R1 b).read r = _
    have n9 : r ≠ 9#5 := fun e => hr (by simp [e])
    rw [rwn _ _ n9]; exact hX.ag b r hr
  · have hused : p.slots[j]? ≠ some none := fun h => hz ((entB_zero hjl).2 h)
    refine cstep htl 0xac4 (.cbz .W32 false (.gpr 9#5) 0x0000000000000018#64) R1
      (BitVec.ofNat 64 (0x1001000 + (0xac4 + 4))) (fun b => (X b).pstate) rfl (by decide) (by decide)
      (by simp) rfl (fun _ _ => rfl) (by decide) h1 hpc1
      (fun b => by rw [cbz_w _ _ _ c rfl (rws _ _ _), if_neg hz]; rfl) pR1 ?_
    intro h2
    -- add x23, x23, #1
    let R2 : Bool → RegFile := fun b => (R1 b).write 23#5 (BitVec.ofNat 64 (j + 1))
    have pR2 := pubw_any (R := R1) pR1 23#5 (BitVec.ofNat 64 (j + 1))
    refine cstep htl 0xac8 (.addSubImm .W64 .ADD (.gpr 23#5) (.gpr 23#5) 0x001#12 false) R2
      (BitVec.ofNat 64 (0x1001000 + (0xac8 + 4))) (fun b => (X b).pstate) rfl (by decide) (by decide)
      (by simp) rfl (fun _ _ => rfl) (by decide) h2 (fun _ => rfl)
      (fun b => by
        rw [exec_addi _ _ _ _ rfl rfl, pc_add4 _ 0xac8 rfl]
        have e23 : (R1 b).read 23#5 = BitVec.ofNat 64 j := by rw [rwn _ _ (by decide)]; exact hX.x23 b
        dsimp only; rw [e23]
        rw [show (0x001#12 : BitVec 12).zeroExtend 64 = 1#64 by decide, ← BitVec.ofNat_add]) pR2 ?_
    intro h3
    -- add x8, x8, #16
    let R3 : Bool → RegFile := fun b => (R2 b).write 8#5 (BitVec.ofNat 64 (16 * (j + 1) + 9))
    have pR3 := pubw_any (R := R2) pR2 8#5 (BitVec.ofNat 64 (16 * (j + 1) + 9))
    refine cstep htl 0xacc (.addSubImm .W64 .ADD (.gpr 8#5) (.gpr 8#5) 0x010#12 false) R3
      (BitVec.ofNat 64 (0x1001000 + (0xacc + 4))) (fun b => (X b).pstate) rfl (by decide) (by decide)
      (by simp) rfl (fun _ _ => rfl) (by decide) h3 (fun _ => rfl)
      (fun b => by
        rw [exec_addi _ _ _ _ rfl rfl, pc_add4 _ 0xacc rfl]
        have e8 : (R2 b).read 8#5 = BitVec.ofNat 64 (16 * j + 9) := by
          simp only [R2, R1]; rw [rwn _ _ (by decide), rwn _ _ (by decide)]; exact hX.x8 b
        dsimp only; rw [e8]
        rw [show (0x010#12 : BitVec 12).zeroExtend 64 = 16#64 by decide, ← BitVec.ofNat_add]
        congr 3) pR3 ?_
    intro h4
    -- cmp x24, x23
    let ps : PState := cmp64 (BitVec.ofNat 64 p.slots.length) (BitVec.ofNat 64 (j + 1))
    refine cstep htl 0xad0 (.addSubShift .W64 .SUBS .xzr (.gpr 24#5) (.gpr 23#5) .LSL 0) R3
      (BitVec.ofNat 64 (0x1001000 + (0xad0 + 4))) (fun _ => ps) rfl (by decide) (by decide)
      (by simp) rfl (fun _ _ => rfl) (by decide) h4 (fun _ => rfl)
      (fun b => by
        rw [exec_cmpx _ _ _ rfl rfl, pc_add4 _ 0xad0 rfl]
        have e23 : (R3 b).read 23#5 = BitVec.ofNat 64 (j + 1) := by
          simp only [R3, R2]; rw [rwn _ _ (by decide), rws]
        have e24 : (R3 b).read 24#5 = BitVec.ofNat 64 p.slots.length := by
          simp only [R3, R2, R1]; rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]
          exact hX.x24 b
        dsimp only; rw [e23, e24]) pR3 ?_
    intro h5
    have ag3 : Agree [8#5, 9#5, 23#5] Y0
        (fun b => { X b with regs := R3 b, pc := BitVec.ofNat 64 (0x1001000 + (0xad0 + 4)), pstate := ps }) := by
      intro b r hr
      show (R3 b).read r = _
      have n8 : r ≠ 8#5 := fun e => hr (by simp [e])
      have n9 : r ≠ 9#5 := fun e => hr (by simp [e])
      have n23 : r ≠ 23#5 := fun e => hr (by simp [e])
      simp only [R3, R2, R1]
      rw [rwn _ _ n8, rwn _ _ n23, rwn _ _ n9]; exact hX.ag b r hr
    by_cases hlast : j + 1 = p.slots.length
    · -- b.ne not taken, then b 0x1001aec
      refine cstep htl 0xad4 (.bCond .NE 0xffffffffffffffec#64) R3 (BitVec.ofNat 64 (0x1001000 + 0xad8))
        (fun _ => ps) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h5 (fun _ => rfl)
        (fun b => by
          rw [exec_bcond]; dsimp only
          rw [cond_ne, hlast, decide_eq_false (fun h => h rfl), if_neg (by simp)]; rfl) pR3 ?_
      intro h6
      refine cstep htl 0xad8 (.b 0x0000000000000014#64) R3 (BitVec.ofNat 64 (0x1001000 + 0xaec))
        (fun _ => ps) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h6 (fun _ => rfl)
        (fun b => by rw [Q786.exec_b]; rfl) pR3 ?_
      intro h7
      refine hfull _ (fun i hi => ?_) h7 (fun _ => rfl) ag3 (fun b => hX.mem b) (fun b => ?_)
      · rcases Nat.lt_or_ge i j with h | h
        · exact hX.used i h
        · have : i = j := by omega
          subst this; exact hused
      · show (R3 b).read 23#5 = _
        simp only [R3, R2]; rw [rwn _ _ (by decide), rws, hlast]
    · have hne : BitVec.ofNat 64 p.slots.length ≠ BitVec.ofNat 64 (j + 1) := fun h =>
        ofNat_ne_of_lt (show j + 1 < p.slots.length by omega) (by omega) h.symm
      refine cstep htl 0xad4 (.bCond .NE 0xffffffffffffffec#64) R3 (BitVec.ofNat 64 (0x1001000 + 0xac0))
        (fun _ => ps) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h5 (fun _ => rfl)
        (fun b => by
          rw [exec_bcond]; dsimp only
          rw [cond_ne, decide_eq_true hne, if_pos rfl]; rfl) pR3 ?_
      intro h6
      refine ih (j + 1) _ (by omega) ⟨h6, fun _ => rfl, fun b => hX.mem b, ag3, by omega,
        fun i hi => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_⟩ hfound hfull
      · rcases Nat.lt_or_ge i j with h | h
        · exact hX.used i h
        · have : i = j := by omega
          subst this; exact hused
      · show (R3 b).read 0#5 = _
        simp only [R3, R2, R1]
        rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]; exact hX.x0 b
      · show (R3 b).read 8#5 = _; simp only [R3]; rw [rws]
      · show (R3 b).read 23#5 = _
        simp only [R3, R2]; rw [rwn _ _ (by decide), rws]
      · show (R3 b).read 24#5 = _
        simp only [R3, R2, R1]
        rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]; exact hX.x24 b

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

theorem ml_dw (h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48) (c n : Nat) (hc : c + n ≤ 0xa0) (i : Nat)
    (hi : i < n) : MainLocals p (p.sp + BitVec.ofNat 64 c + BitVec.ofNat 64 i) := by
  unfold MainLocals InRange mainLocalsSize; simp only [mainFrameSize] at h48
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]; omega

theorem ml_facts {u : State} (hd : DrvMem H E env p u) {a : BitVec 64} (ha : MainLocals p a) :
    ¬ InImage a ∧ IsRw u.mem a ∧ env.others a := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreg, -, -, -, -, -, h48⟩ := hd
  have hf := locals_frame h48 ha
  exact ⟨env.others_offImage a (hreg a (Or.inl hf)).1, (hreg a (Or.inl hf)).2, (hreg a (Or.inl hf)).1⟩

/-- `DrvMem` along a `CallInv` whose frame is `main`'s locals. -/
theorem drvMem_ml {prog : Program} (hH : HeapOk_v2 prog H) (hE : ErrOk prog H E)
    {s : Bool → State} (he : TokEntry H E C env p s) {X : Bool → State}
    (hX : CallInv p s X (MainLocals p)) (b : Bool) : DrvMem H E env p (X b) := by
  have hd := tokEntry_drvMem he
  have h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h48⟩ := hd false
    exact h48
  exact drvMem_of_frame hH hE (hd b) (hX.good b).2.1 ((hX.sp b).trans (hd b).2.1.symm) (hX.pv b)
    (fun a ha => (hX.fr b a (fun h => ha (h.elim Or.inr (fun h' => Or.inl (locals_frame h48 h'))))).2.2)
    (hX.os b) (hX.tp b)

/-- A 32-bit store of the same value in both runs, into `R`. -/
theorem callInv_st32 {s₀ S : Bool → State} {R : BitVec 64 → Prop}
    (hinv : CallInv p s₀ S R) (ea : BitVec 64) (v : BitVec 32) (pc' : BitVec 64)
    (hw : ∀ b, RwN (S b).mem ea 4) (hR : ∀ i, i < 4 → R (ea + BitVec.ofNat 64 i))
    (hni : ∀ x, R x → ¬ InImage x) (hRrw : ∀ b x, R x → (S b).mem.perm x = some Perm.rw) :
    CallInv p s₀ (fun b => { S b with mem := (S b).mem.write32 ea v, pc := pc' }) R := by
  refine callInv_mem hinv _ pc' (fun b => code_write32 v (hinv.good b).1 (hw b))
    (fun b x => write32_pv v (hw b) x) (fun b x hx => ?_) hni hRrw
    (fun x hx => read8_write32_congr ea v x (hinv.low.2.2.2.2.2.2.1 x hx))
  exact read8_write32_off _ _ _ _ (off_of_ne4 fun i hi e => hx (e ▸ hR i hi))

theorem apart_sp' (h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48) (c d k n : Nat) (hc : c + k ≤ 0x100)
    (hd : d + n ≤ 0x100) (hcd : c + k ≤ d ∨ d + n ≤ c) :
    Apart (p.sp + BitVec.ofNat 64 c) k (p.sp + BitVec.ofNat 64 d) n := by
  intro i hi
  unfold Off
  simp only [mainFrameSize] at h48
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (a := c) (by omega), Nat.mod_eq_of_lt (a := d) (by omega),
    Nat.mod_eq_of_lt (a := i) (by omega), Nat.mod_eq_of_lt (a := p.sp.toNat + c) (by omega),
    Nat.mod_eq_of_lt (a := p.sp.toNat + d) (by omega), Nat.mod_eq_of_lt (a := p.sp.toNat + c + i) (by omega)]
  omega


/-- `cldr` for any destination (the loaded value is the same in both runs). -/
theorem cldr' {s₀ T : Bool → State} {R : BitVec 64 → Prop}
    (htl : TokLike St) (o : Nat) (w : Width) (sz : MemWidth) (d : BitVec 5) (addr : AddrMode)
    (ea v : BitVec 64) (hdec : decode (word o) = some (.ldr w sz false (.gpr d) addr))
    (ho : o + 4 ≤ 0xe000) (h4 : o % 4 = 0) (hd : (d == 31#5) = false)
    (hnl : BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue)
    (hinv : CallInv p s₀ T R) (hpc : ∀ b, (T b).pc = BitVec.ofNat 64 (0x1001000 + o))
    (hal : ∀ b, checkAddrSPAligned (T b) addr = true)
    (hea : ∀ b, evalAddrMode (T b) addr = (ea, none))
    (hr : ∀ b, (T b).mem.canRead ea sz.bytes = true)
    (hv : ∀ b, ldVal w ((T b).mem.readSized sz false ea) = v)
    (h : CallInv p s₀ (fun b => { T b with regs := (T b).regs.write d v, pc := BitVec.ofNat 64 (0x1001000 + (o + 4)) }) R →
      TReach k St (fun b => { T b with regs := (T b).regs.write d v, pc := BitVec.ofNat 64 (0x1001000 + (o + 4)) }) Q) :
    TReach k St T Q := by
  refine tstepLdr _ o w sz d addr ea (fun _ => v) hdec rfl ho h4 hd hinv.good hpc
    (fun b => not_stop htl (hinv.good b).2.1 (by rw [hpc b]; exact hnl.1) (by rw [hpc b]; exact hnl.2))
    hal hea hr hv ?_
  have e : BitVec.ofNat 64 (0x1001000 + o) + 4#64 = BitVec.ofNat 64 (0x1001000 + (o + 4)) := pc_add4 _ o rfl
  rw [e]
  refine h (callInv_regs hinv _ _ (pubw_any (R := fun b => (T b).regs)
    (fun i hi => hinv.low.1 i (by simpa [drvSec] using hi)) d v))

/-- `argc` in `main`'s frame (`sp + 0x78`) is neither scratch nor `tagR`. -/
theorem argc_off (h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48) (i : Nat) (hi : i < 8) :
    ¬ (DrvScratch p (p.sp + 0x78#64 + BitVec.ofNat 64 i) ∨ tagR p (p.sp + 0x78#64 + BitVec.ofNat 64 i)) := by
  have e : (p.sp + 0x78#64 + BitVec.ofNat 64 i).toNat = p.sp.toNat + 0x78 + i := by
    simp only [mainFrameSize] at h48
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]; omega
  have e70 : (p.sp + 0x70#64).toNat = p.sp.toNat + 0x70 := by
    simp only [mainFrameSize] at h48
    rw [show (0x70#64 : BitVec 64) = BitVec.ofNat 64 0x70 from rfl, toNat_add_ofNat _ _ (by omega)]
  have e80 : (p.sp + 0x80#64).toNat = p.sp.toNat + 0x80 := by
    simp only [mainFrameSize] at h48
    rw [show (0x80#64 : BitVec 64) = BitVec.ofNat 64 0x80 from rfl, toNat_add_ofNat _ _ (by omega)]
  unfold DrvScratch stackBelow tagR slot InRange
  rw [e, e70, e80]
  omega

theorem l78_w64 (h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48) (m : Memory) (c : Nat) (hc : c + 8 ≤ 0x78)
    (v : BitVec 64) :
    readLe (m.write64 (p.sp + BitVec.ofNat 64 c) v) (p.sp + 0x78#64) 8 = readLe m (p.sp + 0x78#64) 8 := by
  rw [← readLe_read64, ← readLe_read64,
    read64_write64_apart _ _ _ _ (apart_sp' h48 0x78 c 8 8 (by decide) (by omega) (by omega))]

theorem l78_w32 (h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48) (m : Memory) (c : Nat) (hc : c + 4 ≤ 0x78)
    (v : BitVec 32) :
    readLe (m.write32 (p.sp + BitVec.ofNat 64 c) v) (p.sp + 0x78#64) 8 = readLe m (p.sp + 0x78#64) 8 := by
  rw [← readLe_read64, ← readLe_read64,
    read64_write32_apart _ _ _ _ (apart_sp' h48 0x78 c 8 4 (by decide) (by omega) (by omega))]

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

/-- The table lies below `2^48` (when it holds a slot). -/
theorem tab48 {prog : Program} (hH : HeapOk_v2 prog H) {u : State} (hd : DrvMem H E env p u)
    (hn : 0 < p.slots.length) : p.tab.toNat + 16 * p.cap ≤ 2 ^ 48 ∧ p.slots.length ≤ p.cap := by
  obtain ⟨-, -, dH, -, dB, -, -, -, -, -, -, dLe, -⟩ := hd
  have hlive := (hH.live env p.L p.R p.b p.n p.t u dH).2
  have hcap : p.cap ≠ 0 := by omega
  have hT := dB.2.2.2.1 (p.tab, 16 * p.cap) (by simp [DrvArgs.tableBlock, hcap])
  exact ⟨(hlive _ hT.1).1, dLe⟩

theorem ea9' (x : BitVec 64) (v : Nat) : x + BitVec.ofNat 64 (16 * v) + 9#64 = x + BitVec.ofNat 64 (16 * v + 9) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem sub_mem {r : BitVec 5} (h : r ∈ [8#5, 9#5, 23#5]) : r ∈ [0#5, 8#5, 9#5, 23#5, 24#5] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> decide

theorem slot_pre {prog : Program} (hH : HeapOk_v2 prog H) (hE : ErrOk prog H E)
    {s : Bool → State} (he : TokEntry H E C env p s) (htl : TokLike St)
    {kind : Nat} {a : Aead} {K T : Nat} {dir : Bool} {Y : Bool → State}
    (hY : PAt p s Y kind a K T dir)
    (hF : ∀ (j : Nat) (Z : Bool → State), j < p.slots.length → p.slots[j]? = some none →
      (∀ i, i < j → p.slots[i]? ≠ some none) → CallInv p s Z (MainLocals p) →
      (∀ b, (Z b).pc = BitVec.ofNat 64 (0x1001000 + 0xb40)) → Agree [0#5, 8#5, 9#5, 23#5, 24#5] Y Z →
      (∀ b, (Z b).regs.read 23#5 = BitVec.ofNat 64 j) →
      (∀ b, (Z b).mem.read64 (p.sp + 0x70#64) = BitVec.ofNat 64 p.i) →
      (∀ b, (Z b).mem.read32 (p.sp + 0x60#64) = if dir then 1#32 else 0#32) →
      (∀ b, readLe (Z b).mem (p.sp + 0x78#64) 8 = p.args.length + 1) → TReach k St Z Q)
    (hN : ∀ Z : Bool → State, (∀ i, i < p.slots.length → p.slots[i]? ≠ some none) →
      CallInv p s Z (MainLocals p) →
      (∀ b, (Z b).pc = BitVec.ofNat 64 (0x1001000 + 0xaec)) → Agree [0#5, 8#5, 9#5, 23#5, 24#5] Y Z →
      (∀ b, (Z b).regs.read 0#5 = p.tab) →
      (∀ b, (Z b).regs.read 23#5 = BitVec.ofNat 64 p.slots.length) →
      (∀ b, (Z b).regs.read 24#5 = BitVec.ofNat 64 p.slots.length) →
      (∀ b, (Z b).mem.read64 (p.sp + 0x70#64) = BitVec.ofNat 64 p.i) →
      (∀ b, (Z b).mem.read32 (p.sp + 0x60#64) = if dir then 1#32 else 0#32) →
      (∀ b, readLe (Z b).mem (p.sp + 0x78#64) 8 = p.args.length + 1) → TReach k St Z Q) :
    TReach k St Y Q := by
  have hd := tokEntry_drvMem he
  have hda := tokEntry_drvAt he
  have h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h48⟩ := hd false
    exact h48
  have hYm : CallInv p s Y (MainLocals p) := callInv_monoR hY.inv (fun x h => tagR_locals h48 h)
  have hdY := drvMem_ml hH hE he hYm
  have h29 : ∀ b, (Y b).regs.read 29#5 = p.sp + 0xa0#64 := fun b => by
    rw [hY.cs b 29#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]
    exact (hda b).2.2.2.2.2.2.2.2.1
  have pY : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (Y false).regs.read i = (Y true).regs.read i :=
    fun i hi => hY.inv.low.1 i (by simpa [drvSec] using hi)
  have hpc0 : ∀ b, (Y b).pc = BitVec.ofNat 64 (0x1001000 + 0xa9c) := fun b => hY.pc b
  -- adrp x8, 0x1011000
  let R1 : Bool → RegFile := fun b => (Y b).regs.write 8#5 0x1011000#64
  have pR1 := pubw_any (R := fun b => (Y b).regs) pY 8#5 0x1011000#64
  refine cstep htl 0xa9c (.adr true (.gpr 8#5) 0x10000#64) R1
    (BitVec.ofNat 64 (0x1001000 + (0xa9c + 4))) (fun b => (Y b).pstate) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) hYm hpc0
    (fun b => by
      rw [exec_adrp _ _ _ 0x1011000#64 rfl (by rw [hpc0 b]; decide), hpc0 b, pc_add4 _ 0xa9c rfl]) pR1 ?_
  intro h1
  -- mov x23, xzr
  let R2 : Bool → RegFile := fun b => (R1 b).write 23#5 0#64
  have pR2 := pubw_any (R := R1) pR1 23#5 0#64
  refine cstep htl 0xaa0 (.logicalShift .W64 .ORR (.gpr 23#5) .xzr .xzr .LSL 0) R2
    (BitVec.ofNat 64 (0x1001000 + (0xaa0 + 4))) (fun b => (Y b).pstate) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) h1 (fun _ => rfl)
    (fun b => by rw [exec_movxzr _ _ rfl, pc_add4 _ 0xaa0 rfl]) pR2 ?_
  intro h2
  -- stur x13, [x29, #-0x30]
  have hw70 : ∀ b, RwN (Y b).mem (p.sp + 0x70#64) 8 := fun b => main_rw (hdY b) 0x70 (by decide)
  refine tstepStr (BitVec.ofNat 64 (0x1001000 + 0xaa4)) 0xaa4 .X64 (.gpr 13#5)
    (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffd0#64) (p.sp + 0x70#64) (fun _ => BitVec.ofNat 64 p.i)
    rfl rfl (by decide) (by decide) h2.good (fun _ => rfl)
    (fun b => not_stop htl (h2.good b).2.1
      (by show BitVec.ofNat 64 (0x1001000 + 0xaa4) ≠ loopHead; decide)
      (by show BitVec.ofNat 64 (0x1001000 + 0xaa4) ≠ mainEpilogue; decide))
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((29#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      show ((R2 b).read 29#5 + _, _) = _
      simp only [R2, R1]
      rw [rwn _ _ (by decide), rwn _ _ (by decide), h29 b, BitVec.add_assoc]; rfl)
    hw70
    (fun b => by
      simp only [CpuState.readReg64, show ((13#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      show (R2 b).read 13#5 = _
      simp only [R2, R1]
      rw [rwn _ _ (by decide), rwn _ _ (by decide)]; exact hY.x13 b) ?_
  have hW3 := callInv_store h2 (p.sp + 0x70#64) (BitVec.ofNat 64 p.i)
    (BitVec.ofNat 64 (0x1001000 + 0xaa8)) hw70 (fun i hi => ml_dw h48 0x70 8 (by decide) i hi)
    (fun i hi => (ml_facts (hdY false) (ml_dw h48 0x70 8 (by decide) i hi)).1)
  let W3 : Bool → State := fun b =>
    { Y b with regs := R2 b, pc := BitVec.ofNat 64 (0x1001000 + 0xaa8), pstate := (Y b).pstate, mem := (Y b).mem.write64 (p.sp + 0x70#64) (BitVec.ofNat 64 p.i) }
  refine TReach.congr (S' := W3) (fun b => by dsimp only; rw [pc_add4 _ 0xaa4 rfl]; rfl) ?_
  have h3 : CallInv p s W3 (MainLocals p) := hW3
  have hd3 := drvMem_ml hH hE he h3
  have hsf := fun b => sf_facts hH (hd3 b) (p.sp + 0x70#64)
    (fun i hi => locals_frame h48 (ml_dw h48 0x70 8 (by decide) i hi))
  -- ldr x24, [x8, #0x10]
  refine cldr' htl 0xaa8 .W64 .X64 24#5 (.Offset (.gpr 8#5) 0x10#64) (0x1011000#64 + 0x10#64)
    (BitVec.ofNat 64 p.slots.length) rfl (by decide) (by decide) rfl (by decide) h3 (fun _ => rfl)
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((8#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      show ((R2 b).read 8#5 + _, _) = _
      simp only [R2]; rw [rwn _ _ (by decide), rws])
    (fun b => (hsf b).2.1)
    (fun b => by simp only [ldVal, Mem.readSized]; exact (hsf b).1) ?_
  intro h4
  -- stur w10, [x29, #-0x40]
  let R4 : Bool → RegFile := fun b => (R2 b).write 24#5 (BitVec.ofNat 64 p.slots.length)
  let v32 : BitVec 32 := (if dir then 1#64 else 0#64).truncate 32
  have hw60 : ∀ b, RwN (W3 b).mem (p.sp + 0x60#64) 4 := fun b i hi =>
    (ml_facts (hd3 b) (ml_dw h48 0x60 4 (by decide) i hi)).2.1
  refine tstepStr (BitVec.ofNat 64 (0x1001000 + 0xaac)) 0xaac .W32 (.gpr 10#5)
    (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffc0#64) (p.sp + 0x60#64)
    (fun _ => if dir then 1#64 else 0#64)
    rfl rfl (by decide) (by decide) h4.good (fun _ => rfl)
    (fun b => not_stop htl (h4.good b).2.1
      (by show BitVec.ofNat 64 (0x1001000 + 0xaac) ≠ loopHead; decide)
      (by show BitVec.ofNat 64 (0x1001000 + 0xaac) ≠ mainEpilogue; decide))
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((29#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      show ((R4 b).read 29#5 + _, _) = _
      simp only [R4, R2, R1]
      rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), h29 b, BitVec.add_assoc]; rfl)
    hw60
    (fun b => by
      simp only [CpuState.readReg64, show ((10#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      show (R4 b).read 10#5 = _
      simp only [R4, R2, R1]
      rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]; exact hY.x10 b) ?_
  have hW5 := callInv_st32 h4 (p.sp + 0x60#64) v32 (BitVec.ofNat 64 (0x1001000 + 0xab0)) hw60
    (fun i hi => ml_dw h48 0x60 4 (by decide) i hi)
    (fun x hx => (ml_facts (hd3 false) hx).1) (fun b x hx => (ml_facts (hd3 b) hx).2.1.1)
  let W5 : Bool → State := fun b =>
    { W3 b with regs := R4 b, pc := BitVec.ofNat 64 (0x1001000 + 0xab0), mem := (W3 b).mem.write32 (p.sp + 0x60#64) v32 }
  refine TReach.congr (S' := W5) (fun b => by dsimp only; rw [pc_add4 _ 0xaac rfl]; rfl) ?_
  have h5 : CallInv p s W5 (MainLocals p) := hW5
  have hd5 := drvMem_ml hH hE he h5
  have l70 : ∀ b, (W5 b).mem.read64 (p.sp + 0x70#64) = BitVec.ofNat 64 p.i := fun b => by
    show Mem.read64 (Mem.write32 _ _ _) _ = _
    rw [read64_write32_apart _ _ _ _ (apart_sp' h48 0x70 0x60 8 4 (by decide) (by decide) (by decide))]
    exact read64_write64_same _ _ _
  have l60 : ∀ b, (W5 b).mem.read32 (p.sp + 0x60#64) = if dir then 1#32 else 0#32 := fun b => by
    show Mem.read32 (Mem.write32 _ _ _) _ = _
    rw [read32_write32_same]; cases dir <;> rfl
  have l78 : ∀ b, readLe (W5 b).mem (p.sp + 0x78#64) 8 = p.args.length + 1 := fun b => by
    show readLe (Mem.write32 (Mem.write64 (Y b).mem (p.sp + 0x70#64) _) (p.sp + 0x60#64) _) _ 8 = _
    rw [l78_w32 h48 _ 0x60 (by decide), l78_w64 h48 _ 0x70 (by decide),
      ← (hda b).2.2.2.2.2.2.2.2.2.1]
    exact readLe_congr fun i hi => (hY.inv.fr b _ (argc_off h48 i hi)).2.2
  have pW5 : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (W5 false).regs.read i = (W5 true).regs.read i :=
    fun i hi => h5.low.1 i (by simpa [drvSec] using hi)
  have agW5 : Agree [0#5, 8#5, 9#5, 23#5, 24#5] Y W5 := fun b r hr => by
    have n8 : r ≠ 8#5 := fun e => hr (by simp [e])
    have n23 : r ≠ 23#5 := fun e => hr (by simp [e])
    have n24 : r ≠ 24#5 := fun e => hr (by simp [e])
    show (R4 b).read r = _
    simp only [R4, R2, R1]; rw [rwn _ _ n24, rwn _ _ n23, rwn _ _ n8]
  have e24 : ∀ b, (W5 b).regs.read 24#5 = BitVec.ofNat 64 p.slots.length := fun b => rws _ _ _
  have e23 : ∀ b, (W5 b).regs.read 23#5 = 0#64 := fun b => by
    show (R4 b).read 23#5 = _; simp only [R4, R2]; rw [rwn _ _ (by decide), rws]
  -- the table's read
  have tabR := fun b => (sf_facts hH (hd5 b) (p.sp + 0x70#64)
    (fun i hi => locals_frame h48 (ml_dw h48 0x70 8 (by decide) i hi))).2.2.2
  -- cbz x24, 0x1001adc
  by_cases hn0 : p.slots.length = 0
  · refine cstep htl 0xab0 (.cbz .W64 false (.gpr 24#5) 0x2c#64) R4
      (BitVec.ofNat 64 (0x1001000 + 0xadc)) (fun b => (W5 b).pstate) rfl (by decide) (by decide)
      (by simp) rfl (fun _ _ => rfl) (by decide) h5 (fun _ => rfl)
      (fun b => by
        rw [exec_cbz64 _ _ _ rfl, if_pos (by rw [e24 b, hn0])]; rfl) pW5 ?_
    intro h6
    -- cmp x23, x24; b.ne (not taken)
    let ps : PState := cmp64 0#64 (BitVec.ofNat 64 p.slots.length)
    refine cstep htl 0xadc (.addSubShift .W64 .SUBS .xzr (.gpr 23#5) (.gpr 24#5) .LSL 0) R4
      (BitVec.ofNat 64 (0x1001000 + 0xae0)) (fun _ => ps) rfl (by decide) (by decide)
      (by simp) rfl (fun _ _ => rfl) (by decide) h6 (fun _ => rfl)
      (fun b => by rw [exec_cmpx _ _ _ rfl rfl, e23 b, e24 b]; rfl) pW5 ?_
    intro h7
    refine cstep htl 0xae0 (.bCond .NE 0x60#64) R4 (BitVec.ofNat 64 (0x1001000 + (0xae0 + 4)))
      (fun _ => ps) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h7 (fun _ => rfl)
      (fun b => by
        rw [exec_bcond]; dsimp only
        rw [cond_ne, hn0, if_neg (by decide)]; rfl) pW5 ?_
    intro h8
    -- adrp x8; ldr x0, [x8, #8]
    let R9 : Bool → RegFile := fun b => (R4 b).write 8#5 0x1011000#64
    have pR9 := pubw_any (R := R4) pW5 8#5 0x1011000#64
    refine cstep htl 0xae4 (.adr true (.gpr 8#5) 0x10000#64) R9
      (BitVec.ofNat 64 (0x1001000 + (0xae4 + 4))) (fun _ => ps) rfl (by decide) (by decide)
      (by simp) rfl (fun _ _ => rfl) (by decide) h8 (fun _ => rfl)
      (fun b => by
        rw [exec_adrp _ _ _ 0x1011000#64 rfl (by
          show (BitVec.ofNat 64 (0x1001000 + (0xae0 + 4)) &&& 0xfffffffffffff000#64) + 0x10000#64 = _
          decide)]; rfl) pR9 ?_
    intro h9
    refine cldr' htl 0xae8 .W64 .X64 0#5 (.Offset (.gpr 8#5) 8#64) (0x1011000#64 + 8#64) p.tab rfl
      (by decide) (by decide) rfl (by decide) h9 (fun _ => rfl)
      (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
      (fun b => by
        simp only [evalAddrMode, CpuState.readReg64, show ((8#5 : BitVec 5) == 31#5) = false from rfl,
          Bool.false_eq_true, if_false]
        show ((R9 b).read 8#5 + _, _) = _
        rw [rws])
      (fun b => (sf_facts hH (hd5 b) (p.sp + 0x70#64)
        (fun i hi => locals_frame h48 (ml_dw h48 0x70 8 (by decide) i hi))).2.2.2.2.1)
      (fun b => by
        simp only [ldVal, Mem.readSized]
        exact (sf_facts hH (hd5 b) (p.sp + 0x70#64)
          (fun i hi => locals_frame h48 (ml_dw h48 0x70 8 (by decide) i hi))).2.2.2.1) ?_
    intro h10
    refine hN _ (fun i hi => absurd hi (by omega)) h10 (fun _ => rfl) (fun b r hr => ?_)
      (fun b => rws _ _ _) (fun b => ?_) (fun b => ?_) (fun b => l70 b) (fun b => l60 b) (fun b => l78 b)
    · have n0 : r ≠ 0#5 := fun e => hr (by simp [e])
      have n8 : r ≠ 8#5 := fun e => hr (by simp [e])
      show ((R9 b).write 0#5 p.tab).read r = _
      rw [rwn _ _ n0, rwn _ _ n8]; exact agW5 b r hr
    · show ((R9 b).write 0#5 p.tab).read 23#5 = _
      rw [rwn _ _ (by decide), rwn _ _ (by decide), e23 b, hn0]
    · show ((R9 b).write 0#5 p.tab).read 24#5 = _
      rw [rwn _ _ (by decide), rwn _ _ (by decide)]; exact e24 b
  · have hn0' : 0 < p.slots.length := Nat.pos_of_ne_zero hn0
    have ht48 := tab48 hH (hd5 false) hn0'
    refine cstep htl 0xab0 (.cbz .W64 false (.gpr 24#5) 0x2c#64) R4
      (BitVec.ofNat 64 (0x1001000 + (0xab0 + 4))) (fun b => (W5 b).pstate) rfl (by decide) (by decide)
      (by simp) rfl (fun _ _ => rfl) (by decide) h5 (fun _ => rfl)
      (fun b => by
        rw [exec_cbz64 _ _ _ rfl, if_neg (by
          rw [e24 b]; exact ofNat_ne_of_lt (a := 0) hn0' (by omega) |>.symm)]; rfl) pW5 ?_
    intro h6
    let R7 : Bool → RegFile := fun b => (R4 b).write 8#5 0x1011000#64
    have pR7 := pubw_any (R := R4) pW5 8#5 0x1011000#64
    refine cstep htl 0xab4 (.adr true (.gpr 8#5) 0x10000#64) R7
      (BitVec.ofNat 64 (0x1001000 + (0xab4 + 4))) (fun b => (W5 b).pstate) rfl (by decide) (by decide)
      (by simp) rfl (fun _ _ => rfl) (by decide) h6 (fun _ => rfl)
      (fun b => by
        rw [exec_adrp _ _ _ 0x1011000#64 rfl (by
          show (BitVec.ofNat 64 (0x1001000 + (0xab0 + 4)) &&& 0xfffffffffffff000#64) + 0x10000#64 = _
          decide)]; rfl) pR7 ?_
    intro h7
    refine cldr' htl 0xab8 .W64 .X64 0#5 (.Offset (.gpr 8#5) 8#64) (0x1011000#64 + 8#64) p.tab rfl
      (by decide) (by decide) rfl (by decide) h7 (fun _ => rfl)
      (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
      (fun b => by
        simp only [evalAddrMode, CpuState.readReg64, show ((8#5 : BitVec 5) == 31#5) = false from rfl,
          Bool.false_eq_true, if_false]
        show ((R7 b).read 8#5 + _, _) = _
        rw [rws])
      (fun b => (sf_facts hH (hd5 b) (p.sp + 0x70#64)
        (fun i hi => locals_frame h48 (ml_dw h48 0x70 8 (by decide) i hi))).2.2.2.2.1)
      (fun b => by
        simp only [ldVal, Mem.readSized]
        exact (sf_facts hH (hd5 b) (p.sp + 0x70#64)
          (fun i hi => locals_frame h48 (ml_dw h48 0x70 8 (by decide) i hi))).2.2.2.1) ?_
    intro h8
    -- mov w8, #9
    let R9 : Bool → RegFile := fun b => ((R7 b).write 0#5 p.tab).write 8#5 (BitVec.ofNat 64 9)
    have pR9 := pubw_any (R := fun b => (R7 b).write 0#5 p.tab)
      (pubw_any (R := R7) pR7 0#5 p.tab) 8#5 (BitVec.ofNat 64 9)
    refine cstep htl 0xabc (.moveWide .W32 .MOVZ (.gpr 8#5) 9#16 0) R9
      (BitVec.ofNat 64 (0x1001000 + 0xac0)) (fun b => (W5 b).pstate) rfl (by decide) (by decide)
      (by simp) rfl (fun _ _ => rfl) (by decide) h8 (fun _ => rfl)
      (fun b => by rw [exec_movz32 _ _ _ rfl]; rfl) pR9 ?_
    intro h9
    let Y0 : Bool → State := fun b =>
      { W5 b with regs := R9 b, pc := BitVec.ofNat 64 (0x1001000 + 0xac0), pstate := (W5 b).pstate }
    have agY0 : ∀ b (r : BitVec 5), r ∉ [0#5, 8#5, 9#5, 23#5, 24#5] →
        (Y0 b).regs.read r = (Y b).regs.read r := fun b r hr => by
      have n0 : r ≠ 0#5 := fun e => hr (by simp [e])
      have n8 : r ≠ 8#5 := fun e => hr (by simp [e])
      show (R9 b).read r = _
      simp only [R9, R7]; rw [rwn _ _ n8, rwn _ _ n0, rwn _ _ n8]; exact agW5 b r hr
    have hent : ∀ b j, j < p.slots.length →
        (Y0 b).mem.read8 (p.tab + BitVec.ofNat 64 (16 * j + 9)) = entB p j ∧
        (Y0 b).mem.canRead (p.tab + BitVec.ofNat 64 (16 * j + 9)) 1 = true := fun b j hj => by
      have := tabR b |>.2.2.2.2 j hj
      rw [ea9'] at this
      exact ⟨this.2.1, this.2.2⟩
    refine scan_loop htl (by omega) hent (p.slots.length + 1) 0 Y0 (by omega)
      ⟨h9, fun _ => rfl, fun _ => rfl, agree_refl _ _, hn0', fun i hi => absurd hi (by omega),
        fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_⟩ ?_ ?_
    · show (R9 b).read 0#5 = _; simp only [R9]; rw [rwn _ _ (by decide), rws]
    · show (R9 b).read 8#5 = _; simp only [R9]; rw [rws]
    · show (R9 b).read 23#5 = _
      simp only [R9, R7]; rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]
      exact e23 b
    · show (R9 b).read 24#5 = _
      simp only [R9, R7]; rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]
      exact e24 b
    · intro j Z hj hfree hused hZ hpcZ agZ hmZ h23
      refine hF j Z hj hfree hused hZ hpcZ (fun b r hr => ?_) h23
        (fun b => by rw [hmZ b]; exact l70 b) (fun b => by rw [hmZ b]; exact l60 b)
        (fun b => by rw [hmZ b]; exact l78 b)
      have hr' : r ∉ [8#5, 9#5, 23#5] := fun h => hr (sub_mem h)
      rw [agZ b r hr', agY0 b r hr]
    · intro Z hused hZ hpcZ agZ hmZ h23
      refine hN Z hused hZ hpcZ (fun b r hr => ?_) (fun b => ?_) h23 (fun b => ?_)
        (fun b => by rw [hmZ b]; exact l70 b) (fun b => by rw [hmZ b]; exact l60 b)
        (fun b => by rw [hmZ b]; exact l78 b)
      · have hr' : r ∉ [8#5, 9#5, 23#5] := fun h => hr (sub_mem h)
        rw [agZ b r hr', agY0 b r hr]
      · rw [agZ b 0#5 (by decide)]
        show (R9 b).read 0#5 = _; simp only [R9]; rw [rwn _ _ (by decide), rws]
      · rw [agZ b 24#5 (by decide)]
        show (R9 b).read 24#5 = _
        simp only [R9, R7]; rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]
        exact e24 b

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

structure BAt (H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (E : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (C : HeapEnv → BitVec 64 → Ctx → State → Prop) (env : HeapEnv)
    (p : DrvArgs) (s W : Bool → State) (kind : Nat) (a : Aead) (K T : Nat) (dir : Bool)
    (p1 : DrvArgs) : Prop where
  xi : XI (drvSec p false) W
  pc : ∀ b, (W b).pc = BitVec.ofNat 64 (0x1001000 + 0xb40)
  sp : ∀ b, (W b).sp = p.sp
  dm : ∀ b, DrvMem H E env p1 (W b)
  fr : ∀ b, DrvFrame env p (s b) (W b)
  dit : ∀ b, (W b).dit = (s b).dit
  e_argv : p1.argv = p.argv
  e_argp : p1.argp = p.argp
  e_args : p1.args = p.args
  e_sp : p1.sp = p.sp
  e_lo : p1.stackLo = p.stackLo
  e_R : p1.R = p.R
  e_O : p1.O = p.O
  e_Q : p1.Q = p.Q
  e_i : p1.i = p.i
  e_pos : p1.pos = p.pos
  e_slots : p1.slots = slots1 p.slots
  e_cap : p1.cap = p.cap ∨ (tableGrowReqs p ≠ [] ∧ p1.cap = if p.cap = 0 then 4 else 2 * p.cap)
  c_phys : p.b + drvUsedPhys p ≤ p1.b + drvUsedPhys p1
  c_count : p.n + drvUsedCount p ≤ p1.n + drvUsedCount p1
  c_bytes : p.t + drvUsedBytes p ≤ p1.t + drvUsedBytes p1
  r_phys : errIfFirst p1 errFirstPhys + mallocPhysCost (max K 1 + 8) + mallocPhysCost (ctxSize + 8)
    ≤ p1.b
  r_count : errIfFirst p1 errFirstCount + mapCountCost (max K 1 + 8) + mapCountCost (ctxSize + 8)
    ≤ p1.n
  r_bytes : errIfFirst p1 errFirstBytes + mapByteCost (max K 1 + 8) + mapByteCost (ctxSize + 8)
    ≤ p1.t
  r_R : 400 ≤ p1.R ∧ max K 1 + 8 ≤ p1.R ∧ ctxSize + 8 ≤ p1.R
  ck : ∀ b, ∀ y ∈ p.ctxs, ∀ c, C env y.q c (s b) → C env y.q c (W b)
  cs : ∀ b (i : BitVec 5), 20 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 23#5 → i ≠ 24#5 →
    i ≠ 26#5 → i ≠ 27#5 → i ≠ 28#5 → (W b).regs.read i = (s b).regs.read i
  x19 : ∀ b, (W b).regs.read 19#5 = BitVec.ofNat 64 kind
  x23 : ∀ b, (W b).regs.read 23#5 = BitVec.ofNat 64 (lowestFreePub p.slots)
  x26 : ∀ b, (W b).regs.read 26#5 = BitVec.ofNat 64 T
  x27 : ∀ b, (W b).regs.read 27#5 = aeadAddr a
  x28 : ∀ b, (W b).regs.read 28#5 = BitVec.ofNat 64 K
  l70 : ∀ b, (W b).mem.read64 (p.sp + 0x70#64) = BitVec.ofNat 64 p.i
  l60 : ∀ b, (W b).mem.read32 (p.sp + 0x60#64) = if dir then 1#32 else 0#32
  l78 : ∀ b, readLe (W b).mem (p.sp + 0x78#64) 8 = p.args.length + 1
  kle2 : kind ≤ 2
  dirk : dir = true → kind = 2
  spec : parseTok p.tok = some (.make (mkOf kind dir) a K T)
  kle : K ≤ maxLen
  tle : T ≤ maxLen

theorem slots1_ctxs (sl : List (Option SlotPub)) : (slots1 sl).filterMap id = sl.filterMap id := by
  unfold slots1; split
  · simp
  · rfl

theorem ctxs_eq {p1 : DrvArgs} (h : p1.slots = slots1 p.slots) : p1.ctxs = p.ctxs := by
  unfold DrvArgs.ctxs; rw [h, slots1_ctxs]

theorem drvSec_eq {p1 : DrvArgs} (h : p1.slots = slots1 p.slots) (hsp : p1.sp = p.sp)
    (hlo : p1.stackLo = p.stackLo) (x : Bool) : drvSec p1 x = drvSec p x := by
  unfold drvSec DrvScratch; rw [ctxs_eq h, hsp, hlo]

/-- A write of 8 bytes inside `main`'s locals keeps `DrvMem`, the token's frame and the contexts. -/
theorem ml_write64 {prog : Program} (hH : HeapOk_v2 prog H) (hE : ErrOk prog H E) (hC : CtxOk prog H E C)
    {p1 : DrvArgs} {s0 u : State} (hd : DrvMem H E env p1 u) (hsp1 : p1.sp = p.sp)
    (c : Nat) (hc : c + 8 ≤ 0xa0) (v : BitVec 64) (u' : State)
    (hm : u'.mem = u.mem.write64 (p.sp + BitVec.ofNat 64 c) v) (hst : u'.status = u.status)
    (hsp : u'.sp = u.sp) (hos : u'.os = u.os) (htp : u'.tpidrEl0 = u.tpidrEl0) :
    DrvMem H E env p1 u' ∧ (DrvFrame env p s0 u → DrvFrame env p s0 u') ∧
    (∀ y ∈ p1.ctxs, ∀ q, C env y.q q u → C env y.q q u') := by
  have h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h48⟩ := hd
    rw [← hsp1]; exact h48
  have hml : ∀ i, i < 8 → MainLocals p (p.sp + BitVec.ofNat 64 c + BitVec.ofNat 64 i) :=
    fun i hi => ml_dw h48 c 8 hc i hi
  have hml1 : ∀ i, i < 8 → MainLocals p1 (p.sp + BitVec.ofNat 64 c + BitVec.ofNat 64 i) := by
    intro i hi; have := hml i hi; unfold MainLocals at this ⊢; rw [hsp1]; exact this
  have hw : RwN u.mem (p.sp + BitVec.ofNat 64 c) 8 := fun i hi => (ml_facts hd (hml1 i hi)).2.1
  have hpv : ∀ x, u'.mem.perm x = u.mem.perm x ∧ u'.mem.vmMeta x = u.mem.vmMeta x := fun x => by
    rw [hm]; exact write64_pv (m := u.mem) v hw x
  have hoff : ∀ x, (∀ i, i < 8 → x ≠ p.sp + BitVec.ofNat 64 c + BitVec.ofNat 64 i) →
      u'.mem.read8 x = u.mem.read8 x :=
    fun x hx => by rw [hm]; exact read8_write64_off _ _ _ _ (off_of_ne hx)
  refine ⟨?_, fun hf => ?_, fun y hy q hq => ?_⟩
  · refine drvMem_of_frame hH hE hd (hst.trans hd.1) hsp hpv (fun x hx => hoff x fun i hi e => hx ?_) hos htp
    exact Or.inl (locals_frame (p := p1) (by rw [hsp1]; exact h48) (e ▸ hml1 i hi))
  · obtain ⟨mf, r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := hf
    refine ⟨fun x hx => ?_, by rw [htp]; exact r1, by rw [hos]; exact r2, by rw [hos]; exact r3,
      by rw [hos]; exact r4, fun fd h0 h1 => by rw [hos]; exact r5 fd h0 h1, by rw [hos]; exact r6,
      by rw [hos]; exact r7, by rw [hos]; exact r8, by rw [hos]; exact r9⟩
    obtain ⟨m1, m2, m3⟩ := mf x hx
    refine ⟨(hpv x).1.trans m1, (hpv x).2.trans m2, ?_⟩
    rw [hoff x fun i hi e => hx (Or.inr (Or.inr (Or.inr (Or.inl (e ▸ hml i hi)))))]
    exact m3
  · refine hC.frame env y.q q u _ hq fun x hx => ⟨(hpv x).1, (hpv x).2, hoff x fun i hi e => ?_⟩
    obtain ⟨-, -, -, -, hobj⟩ := slot_obj hH hd hy
    exact (hobj x hx).2 (e ▸ (ml_facts hd (hml1 i hi)).2.2)

theorem h48_of {p1 : DrvArgs} {W : Bool → State} (hd : ∀ b, DrvMem H E env p1 (W b))
    (hsp1 : p1.sp = p.sp) : p.sp.toNat + mainFrameSize ≤ 2 ^ 48 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h48⟩ := hd false
  rw [← hsp1]; exact h48

theorem b40 {prog : Program} (hH : HeapOk_v2 prog H) (hE : ErrOk prog H E) (hC : CtxOk prog H E C)
    {s : Bool → State} (he : TokEntry H E C env p s) (htl : TokLike St)
    {kind : Nat} {a : Aead} {K T : Nat} {dir : Bool} {p1 : DrvArgs} {W : Bool → State}
    (hW : BAt H E C env p s W kind a K T dir p1)
    (h : ∀ W' : Bool → State, SAt H E C env p s W' kind a K T dir p1 → TReach k St W' Q) :
    TReach k St W Q := by
  have hda := tokEntry_drvAt he
  have hS := drvSec_eq (p := p) hW.e_slots hW.e_sp hW.e_lo false
  have pW : ∀ i : BitVec 5, ¬ (drvSec p false).regs i → (W false).regs.read i = (W true).regs.read i :=
    fun i hi => hW.xi.low.1 i hi
  have pub : ∀ (R : Bool → RegFile), (∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R false).read i = (R true).read i) →
      ∀ i : BitVec 5, ¬ (drvSec p false).regs i → (R false).read i = (R true).read i :=
    fun R hR i hi => hR i (by simpa [drvSec] using hi)
  have pW' : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (W false).regs.read i = (W true).regs.read i :=
    fun i hi => pW i (by simpa [drvSec] using hi)
  have h29 : ∀ b, (W b).regs.read 29#5 = p.sp + 0xa0#64 := fun b => by
    rw [hW.cs b 29#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact (hda b).2.2.2.2.2.2.2.2.1
  have h25 : ∀ b, (W b).regs.read 25#5 = p.argv := fun b => by
    rw [hW.cs b 25#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact (hda b).2.2.2.2.2.2.1
  -- cmp w19, #0
  let fk := flagsWI .SUBS (BitVec.ofNat 64 kind) 0x000#12
  refine xstepR htl 0xb40 (.addSubImm .W32 .SUBS .xzr (.gpr 19#5) 0x000#12 false) (fun b => (W b).regs)
    p.sp (BitVec.ofNat 64 (0x1001000 + (0xb40 + 4))) (fun _ => fk) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) hW.xi hW.pc
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl, hW.x19 b, hW.pc b, pc_add4 _ 0xb40 rfl, ← hW.sp b]) pW
    (fun _ => rfl) ?_
  intro h1
  -- mov x0, x28
  let R2 : Bool → RegFile := fun b => (W b).regs.write 0#5 (BitVec.ofNat 64 K)
  have pR2 := pubw_any (R := fun b => (W b).regs) pW' 0#5 (BitVec.ofNat 64 K)
  refine xstepR' htl 0xb44 (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 28#5) .LSL 0) R2
    (BitVec.ofNat 64 (0x1001000 + (0xb44 + 4))) rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (by decide) h1 (fun _ => rfl)
    (fun b => by rw [exec_movx _ _ _ rfl rfl, pc_add4 _ 0xb44 rfl]; dsimp only; rw [hW.x28 b])
    (pub R2 pR2) ?_
  intro h2
  -- mov x1, xzr
  let R3 : Bool → RegFile := fun b => (R2 b).write 1#5 0#64
  have pR3 := pubw_any (R := R2) pR2 1#5 0#64
  refine xstepR' htl 0xb48 (.logicalShift .W64 .ORR (.gpr 1#5) .xzr .xzr .LSL 0) R3
    (BitVec.ofNat 64 (0x1001000 + (0xb48 + 4))) rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (by decide) h2 (fun _ => rfl)
    (fun b => by rw [exec_movxzr _ _ rfl, pc_add4 _ 0xb48 rfl]) (pub R3 pR3) ?_
  intro h3
  -- stur x25, [x29, #-0x38]
  have hd1 := hW.dm
  have hsp1 := hW.e_sp
  have hw68 : ∀ b, RwN (W b).mem (p.sp + 0x68#64) 8 := fun b => by
    have := main_rw (hd1 b) 0x68 (by decide); rw [hsp1] at this; exact this
  have hni68 : ∀ i, i < 8 → ¬ InImage (p.sp + 0x68#64 + BitVec.ofNat 64 i) := by
    intro i hi
    have h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48 := by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h48⟩ := hd1 false
      rw [← hsp1]; exact h48
    have hm := ml_dw h48 0x68 8 (by decide) i hi
    have hm1 : MainLocals p1 (p.sp + 0x68#64 + BitVec.ofNat 64 i) := by
      unfold MainLocals at hm ⊢; rw [hsp1]; exact hm
    exact (ml_facts (hd1 false) hm1).1
  refine xstepStr htl 0xb4c .X64 (.gpr 25#5) (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffc8#64)
    (p.sp + 0x68#64) (fun _ => p.argv) rfl (by decide) (by decide) (by decide) h3 (fun _ => rfl)
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((29#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      show ((R3 b).read 29#5 + _, _) = _
      simp only [R3, R2]
      rw [rwn _ _ (by decide), rwn _ _ (by decide), h29 b, BitVec.add_assoc]; rfl)
    hw68
    (fun b => by
      simp only [CpuState.readReg64, show ((25#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      show (R3 b).read 25#5 = _
      simp only [R3, R2]
      rw [rwn _ _ (by decide), rwn _ _ (by decide)]; exact h25 b) ?_
  have h4 := xi_store64 h3 (p.sp + 0x68#64) (fun _ => p.argv)
    (BitVec.ofNat 64 (0x1001000 + 0xb4c) + 4#64) (fun b => storeOk_of_off (hw68 b) hni68) (Or.inl rfl)
  -- csinc w25, wzr, wzr, ne
  let v25 : BitVec 64 := if kind = 0 then 1#64 else 0#64
  let R5 : Bool → RegFile := fun b => (R3 b).write 25#5 v25
  have pR5 := pubw_any (R := R3) pR3 25#5 v25
  refine xstepR' htl 0xb50 (.condSelect .W32 .CSINC (.gpr 25#5) .xzr .xzr .NE) R5
    0x1001b54#64 rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (by decide) h4 (fun b => by rw [pc_add4 _ 0xb4c rfl])
    (fun b => by
      rw [exec_csinczz _ _ _ rfl]
      dsimp only
      rw [k_ne kind hW.kle2 0 (by decide)]
      have : (if decide (kind ≠ 0) = true then 0#64 else 1#64) = v25 := by
        by_cases hk : kind = 0 <;> simp [hk, v25]
      rw [this, pc_add4 _ 0xb4c rfl]; rfl) (pub R5 pR5) ?_
  intro h5
  refine h _ ?_
  -- the state
  have mw := fun b => ml_write64 (s0 := s b) hH hE hC (hd1 b) hsp1 0x68 (by decide) p.argv
    { W b with regs := R5 b, sp := p.sp, pc := 0x1001b54#64, pstate := fk, mem := (W b).mem.write64 (p.sp + 0x68#64) p.argv }
    rfl rfl (by rw [hW.sp b]) rfl rfl
  refine ⟨h5, fun _ => rfl, fun b => rfl, fun b => (mw b).1, fun b => (mw b).2.1 (hW.fr b),
    fun b => hW.dit b, hW.e_argv, hW.e_argp, hW.e_args, hW.e_sp, hW.e_lo, hW.e_R, hW.e_O, hW.e_Q,
    hW.e_i, hW.e_pos, hW.e_slots, hW.e_cap, hW.c_phys, hW.c_count, hW.c_bytes, hW.r_phys, hW.r_count,
    hW.r_bytes, hW.r_R, fun b y hy c hc => (mw b).2.2 y (by rw [ctxs_eq hW.e_slots]; exact hy) c
      (hW.ck b y hy c hc), fun b i a1 a2 a23 a24 a25 a26 a27 a28 => ?_, fun b => by
        show (R5 b).read 0#5 = _; simp only [R5, R3, R2]; rw [rwn _ _ (by decide), rwn _ _ (by decide), rws],
    ?_, ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_,
    fun b => ?_, fun b => ?_,
    hW.kle2, hW.dirk, hW.spec, hW.kle, hW.tle⟩
  · have n0 : i ≠ 0#5 := fun e => by subst e; simp at a1
    have n1 : i ≠ 1#5 := fun e => by subst e; simp at a1
    show (R5 b).read i = _
    simp only [R5, R3, R2]; rw [rwn _ _ a25, rwn _ _ n1, rwn _ _ n0]
    exact hW.cs b i a1 a2 a23 a24 a26 a27 a28
  · intro b; show (R5 b).read 1#5 = _
    simp only [R5, R3]; rw [rwn _ _ (by decide), rws]
  · intro b; show (R5 b).read 19#5 = _
    simp only [R5, R3, R2]; rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]
    exact hW.x19 b
  · show (R5 b).read 23#5 = _
    simp only [R5, R3, R2]; rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]
    exact hW.x23 b
  · show (R5 b).read 25#5 = _; simp only [R5]; rw [rws]
  · show (R5 b).read 26#5 = _
    simp only [R5, R3, R2]; rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]
    exact hW.x26 b
  · show (R5 b).read 27#5 = _
    simp only [R5, R3, R2]; rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]
    exact hW.x27 b
  · show (R5 b).read 28#5 = _
    simp only [R5, R3, R2]; rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]
    exact hW.x28 b
  · show Mem.read64 (Mem.write64 _ _ _) _ = _
    rw [read64_write64_apart _ _ _ _ (apart_sp' (h48_of hd1 hsp1) 0x70 0x68 8 8 (by decide) (by decide)
      (by decide))]
    exact hW.l70 b
  · show Mem.read64 (Mem.write64 _ _ _) _ = _
    rw [read64_write64_same]
    exact ((hda b).2.2.2.2.2.2.1).symm
  · show Mem.read32 (Mem.write64 _ _ _) _ = _
    rw [read32_write64_apart _ _ _ _ (apart_sp' (h48_of hd1 hsp1) 0x60 0x68 4 8 (by decide) (by decide)
      (by decide))]
    exact hW.l60 b
  · show readLe (Mem.write64 _ _ _) _ 8 = _
    rw [l78_w64 (h48_of hd1 hsp1) _ 0x68 (by decide)]
    exact hW.l78 b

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

theorem findIdx_found : ∀ (sl : List (Option SlotPub)) (j : Nat), j < sl.length →
    sl[j]? = some none → (∀ i, i < j → sl[i]? ≠ some none) →
    sl.findIdx? (·.isNone) = some j
  | [], j, hj, _, _ => absurd hj (by simp)
  | x :: xs, 0, _, h0, _ => by
    have hx : x = none := by simpa using h0
    subst hx; rw [List.findIdx?_cons]; rfl
  | x :: xs, j + 1, hj, hf, hu => by
    have hx : x.isNone = false := by
      have := hu 0 (by omega)
      simp only [List.getElem?_cons_zero, ne_eq, Option.some.injEq] at this
      cases x with
      | none => exact absurd rfl this
      | some _ => rfl
    rw [List.findIdx?_cons, hx]
    simp only [Bool.false_eq_true, if_false]
    rw [findIdx_found xs j (by simp at hj; omega) (by simpa using hf)
      (fun i hi => by have := hu (i + 1) (by omega); simpa using this)]
    rfl

theorem findIdx_none : ∀ (sl : List (Option SlotPub)), (∀ i, i < sl.length → sl[i]? ≠ some none) →
    sl.findIdx? (·.isNone) = none
  | [], _ => rfl
  | x :: xs, hu => by
    have hx : x.isNone = false := by
      have := hu 0 (by simp)
      simp only [List.getElem?_cons_zero, ne_eq, Option.some.injEq] at this
      cases x with
      | none => exact absurd rfl this
      | some _ => rfl
    rw [List.findIdx?_cons, hx]
    simp only [Bool.false_eq_true, if_false]
    rw [findIdx_none xs (fun i hi => by have := hu (i + 1) (by simp; omega); simpa using this)]
    rfl

theorem lfp_found {sl : List (Option SlotPub)} {j : Nat} (hj : j < sl.length) (hf : sl[j]? = some none)
    (hu : ∀ i, i < j → sl[i]? ≠ some none) : lowestFreePub sl = j := by
  unfold lowestFreePub; rw [findIdx_found sl j hj hf hu]; rfl

theorem lfp_full {sl : List (Option SlotPub)} (hu : ∀ i, i < sl.length → sl[i]? ≠ some none) :
    lowestFreePub sl = sl.length := by
  unfold lowestFreePub; rw [findIdx_none sl hu]; rfl

/-- The credits the token needs, split. -/
theorem need_parts {m : Make} {a : Aead} {K T : Nat} (hs : parseTok p.tok = some (.make m a K T)) :
    drvNeedPhys p = errIfFirst p errFirstPhys + reqsPhys (tableGrowReqs p) +
      mallocPhysCost (max K 1 + 8) + mallocPhysCost (ctxSize + 8) ∧
    drvNeedCount p = errIfFirst p errFirstCount + reqsCount (tableGrowReqs p) +
      mapCountCost (max K 1 + 8) + mapCountCost (ctxSize + 8) ∧
    drvNeedBytes p = errIfFirst p errFirstBytes + reqsBytes (tableGrowReqs p) +
      mapByteCost (max K 1 + 8) + mapByteCost (ctxSize + 8) ∧
    drvReqs p = tableGrowReqs p ++ [oReq K, oReq ctxSize] := by
  have ht : tokReqs p.tok = [oReq K, oReq ctxSize] := by
    unfold tokReqs; rw [hs]; rfl
  have hd : drvReqs p = tableGrowReqs p ++ [oReq K, oReq ctxSize] := by
    unfold drvReqs; rw [ht]
  refine ⟨?_, ?_, ?_, hd⟩
  · unfold drvNeedPhys; rw [hd]
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, reqsPhys, oReq, show max ctxSize 1 = ctxSize by decide]
    omega
  · unfold drvNeedCount; rw [hd]
    simp only [reqsCount, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, oReq, show max ctxSize 1 = ctxSize by decide, Bool.false_eq_true, if_false]
    omega
  · unfold drvNeedBytes; rw [hd]
    simp only [reqsBytes, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, oReq, show max ctxSize 1 = ctxSize by decide]
    omega

theorem grow_nil_of_lt {sl : List (Option SlotPub)} (h : lowestFreePub p.slots ≠ p.slots.length) :
    tableGrowReqs p = [] := by
  unfold tableGrowReqs; rw [if_neg (fun hh => h hh.2.1)]

/-- The driver's globals: the capacity's read, and all three read-write. -/
theorem cap_facts {u : State} (hd : DrvMem H E env p u) :
    u.mem.read64 (0x1011000#64 + 0x18#64) = BitVec.ofNat 64 p.cap ∧
    u.mem.canRead (0x1011000#64 + 0x18#64) 8 = true ∧
    (∀ o, o + 8 ≤ 24 → RwN u.mem (0x1011008#64 + BitVec.ofNat 64 o) 8) ∧ p.cap < 2 ^ 64 := by
  obtain ⟨d1, d2, dH, dE, dB, dPre, dHk, dEnv, dSl, dNs, dCap, dLe, dC0, dEnt, dArgv, dAb, dPb,
    dIn, dOut, dReg, dAo, dDis, dExit, dAl, dLo, dHi⟩ := hd
  have rwg : ∀ o, o + 8 ≤ 24 → RwN u.mem (0x1011008#64 + BitVec.ofNat 64 o) 8 := fun o ho i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact dEnv.2.1 _ (wimg_slots _ (by omega))
  have hcap : p.cap < 2 ^ 64 := by
    have := (u.mem.read64 capAddr).isLt
    rw [readLe_read64, dCap] at this
    omega
  have eC : (0x1011000#64 + 0x18#64 : BitVec 64) = 0x1011008#64 + BitVec.ofNat 64 16 := by decide
  refine ⟨?_, ?_, rwg, hcap⟩
  · apply BitVec.eq_of_toNat_eq
    rw [readLe_read64, show (0x1011000#64 + 0x18#64 : BitVec 64) = capAddr by decide, dCap,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap]
  · rw [eC]; exact canRead_rw (rwg 16 (by omega))

/-- `CallInv` from the entry in `main`'s locals gives the token's frame and keeps the contexts. -/
theorem frame_of_ci {prog : Program} (hH : HeapOk_v2 prog H) (hC : CtxOk prog H E C)
    {s Z : Bool → State} (he : TokEntry H E C env p s) (hZ : CallInv p s Z (MainLocals p)) (b : Bool) :
    DrvFrame env p (s b) (Z b) ∧ ∀ y ∈ p.ctxs, ∀ c, C env y.q c (s b) → C env y.q c (Z b) := by
  have hd := tokEntry_drvMem he
  refine ⟨⟨memFrame_mono (hZ.fr b) fun x hx => ?_, hZ.tp b, by rw [hZ.os b], by rw [hZ.os b],
    by rw [hZ.os b], fun fd _ _ => by rw [hZ.os b], by rw [hZ.os b], by rw [hZ.os b], by rw [hZ.os b],
    by rw [hZ.os b]⟩, fun y hy c hc => ?_⟩
  · rcases hx with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · obtain ⟨-, -, -, -, hobj⟩ := slot_obj hH (hd b) hy
    refine hC.frame env y.q c (s b) (Z b) hc fun x hx => ⟨(hZ.pv b x).1, (hZ.pv b x).2, ?_⟩
    refine (hZ.fr b x fun h => ?_).2.2
    have hreg := (hd b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rcases h with h | h
    · exact (hobj x hx).2 (hreg x (Or.inr h)).1
    · exact (hobj x hx).2 (hreg x (Or.inl (mainLocals_mainFrame h))).1

/-- The found case: a free slot `j` (`p1 = p`). -/
theorem found_bat {prog : Program} (hH : HeapOk_v2 prog H) (hE : ErrOk prog H E) (hC : CtxOk prog H E C)
    {s : Bool → State} (he : TokEntry H E C env p s)
    {kind : Nat} {a : Aead} {K T : Nat} {dir : Bool} {Y : Bool → State}
    (hY : PAt p s Y kind a K T dir) (j : Nat) (Z : Bool → State) (hj : j < p.slots.length)
    (hf : p.slots[j]? = some none) (hu : ∀ i, i < j → p.slots[i]? ≠ some none)
    (hZ : CallInv p s Z (MainLocals p)) (hpc : ∀ b, (Z b).pc = BitVec.ofNat 64 (0x1001000 + 0xb40))
    (ag : Agree [0#5, 8#5, 9#5, 23#5, 24#5] Y Z) (h23 : ∀ b, (Z b).regs.read 23#5 = BitVec.ofNat 64 j)
    (l70 : ∀ b, (Z b).mem.read64 (p.sp + 0x70#64) = BitVec.ofNat 64 p.i)
    (l60 : ∀ b, (Z b).mem.read32 (p.sp + 0x60#64) = if dir then 1#32 else 0#32)
    (l78 : ∀ b, readLe (Z b).mem (p.sp + 0x78#64) 8 = p.args.length + 1) :
    BAt H E C env p s Z kind a K T dir p := by
  have hda := tokEntry_drvAt he
  have hlf := lfp_found hj hf hu
  have hs1 : p.slots = slots1 p.slots := by
    unfold slots1; rw [if_neg (by omega)]
  have hG : tableGrowReqs p = [] := grow_nil_of_lt (sl := p.slots) (by omega)
  obtain ⟨n1, n2, n3, -⟩ := need_parts hY.spec
  have hpre := he.2.2.2.2.1 false
  have c1 := hpre.2.1
  have c2 := hpre.2.2.1
  have c3 := hpre.2.2.2.1
  have c4 := hpre.2.2.2.2.1
  have c5 := hpre.2.2.2.2.2.1
  obtain ⟨-, -, -, hd4⟩ := need_parts hY.spec
  rw [hG] at n1 n2 n3 hd4
  simp only [reqsPhys, reqsCount, reqsBytes, List.map_nil, List.sum_nil, Nat.add_zero] at n1 n2 n3
  have hR1 := c5 (oReq K) (by rw [hd4]; simp)
  have hR2 := c5 (oReq ctxSize) (by rw [hd4]; simp)
  simp only [oReq] at hR1 hR2
  refine ⟨xi_of_callInv hZ, hpc, hZ.sp, drvMem_ml hH hE he hZ, fun b => (frame_of_ci hH hC he hZ b).1,
    fun b => ((hZ.good b).2.2).trans ((hda b).2.1).symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, hs1, Or.inl rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, by omega, by omega, by omega,
    ⟨c4, by simpa [ctxSize] using hR1, by simpa [ctxSize] using hR2⟩,
    fun b => (frame_of_ci hH hC he hZ b).2, fun b i a1 a2 a23 a24 a26 a27 a28 => ?_, fun b => ?_,
    fun b => by rw [h23 b, hlf], fun b => ?_, fun b => ?_, fun b => ?_, l70, l60, l78, hY.kle2, hY.dirk,
    hY.spec, hY.kle, hY.tle⟩
  · have n0 : i ∉ [0#5, 8#5, 9#5, 23#5, 24#5] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, a23, a24⟩ <;> (subst e; simp at a1)
    rw [ag b i n0]
    exact hY.cs b i (by omega) a2 (fun e => by subst e; simp at a1) a23 a24 a26 a27 a28
  · rw [ag b 19#5 (by decide)]; exact hY.x19 b
  · rw [ag b 26#5 (by decide)]; exact hY.x26 b
  · rw [ag b 27#5 (by decide)]; exact hY.x27 b
  · rw [ag b 28#5 (by decide)]; exact hY.x28 b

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

theorem ctxs_app_none (sl : List (Option SlotPub)) : (sl ++ [none]).filterMap id = sl.filterMap id := by
  simp

theorem readLe_congr2 {m m' : Memory} {a a' : BitVec 64} {n : Nat}
    (h : ∀ j, j < n → m'.read8 (a' + BitVec.ofNat 64 j) = m.read8 (a + BitVec.ofNat 64 j)) :
    readLe m' a' n = readLe m a n := by
  induction n generalizing a a' with
  | zero => rfl
  | succ n ih =>
    have h0 := h 0 (Nat.succ_pos _)
    rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a,
      show a' + BitVec.ofNat 64 0 = a' from BitVec.add_zero a'] at h0
    show (m'.read8 a').toNat + 256 * readLe m' (a' + 1#64) n =
      (m.read8 a).toNat + 256 * readLe m (a + 1#64) n
    rw [h0, ih (fun j hj => ?_)]
    rw [show a + 1#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (j + 1) by
      rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (1#64)],
      show a' + 1#64 + BitVec.ofNat 64 j = a' + BitVec.ofNat 64 (j + 1) by
      rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (1#64)]]
    exact h (j + 1) (by omega)

theorem app_dm {prog : Program} (hH : HeapOk_v2 prog H) {u0 u' : State}
    (hd : DrvMem H E env p u0) (p1 : DrvArgs)
    (e1 : p1.argv = p.argv) (e2 : p1.argp = p.argp) (e3 : p1.args = p.args) (e4 : p1.sp = p.sp)
    (e5 : p1.stackLo = p.stackLo) (e6 : p1.pos = p.pos) (hsl : p1.slots = p.slots ++ [none])
    (hH' : H env p1.L p1.R p1.b p1.n p1.t u') (hE' : E env p1.O p1.Q u') (hB' : DrvBlocks p1)
    (hkeep : ∀ a, InLive p.L a → ¬ InRange p.tab (16 * p.cap) a → u'.mem.read8 a = u0.mem.read8 a)
    (hst : u'.status = .Running) (hsp : u'.sp = u0.sp)
    (hpk : ∀ a, env.others a ∨ InImage a →
      u'.mem.perm a = u0.mem.perm a ∧ u'.mem.vmMeta a = u0.mem.vmMeta a)
    (hbo : ∀ a, env.others a → ¬ (MainFrame p a ∨ DrvScratch p a) → u'.mem.read8 a = u0.mem.read8 a)
    (hbi : ∀ a, KG a → u'.mem.read8 a = u0.mem.read8 a)
    (hSl : readLe u'.mem slotsAddr 8 = p1.tab.toNat)
    (hNs : readLe u'.mem nslotsAddr 8 = p.slots.length + 1)
    (hCap : readLe u'.mem capAddr 8 = p1.cap)
    (hLe : p.slots.length + 1 ≤ p1.cap) (hC0 : p1.cap = 0 → p1.tab = 0#64)
    (hcopy : ∀ j, j < p.slots.length → ∀ o, o < 16 →
      u'.mem.read8 (p1.tab + BitVec.ofNat 64 (16 * j + o)) = u0.mem.read8 (p.tab + BitVec.ofNat 64 (16 * j + o)))
    (hnew : u'.mem.read8 (p1.tab + BitVec.ofNat 64 (16 * p.slots.length + 9)) = 0#8)
    (hfs : u'.os.fs = u0.os.fs) (htp : u'.tpidrEl0 = u0.tpidrEl0) :
    DrvMem H E env p1 u' := by
  have hd' := hd
  obtain ⟨d1, d2, dH, dE, dB, dPre, dHk, dEnv, dSl, dNs, dCap, dLe, dC0, dEnt, dArgv, dAb, dPb,
    dIn, dOut, dReg, dAo, dDis, dExit, dAl, dLo, dHi⟩ := hd
  have hl := hH.live env p.L p.R p.b p.n p.t u0 dH
  have hctx : p1.ctxs = p.ctxs := by unfold DrvArgs.ctxs; rw [hsl, ctxs_app_none]
  refine drvMem_mk hH hd' p1 e1 e2 e3 e4 e5 hH' hE' hB' ?_ hst hsp hpk hbo hbi hSl
    (by rw [hsl, List.length_append]; exact hNs) hCap (by rw [hsl, List.length_append]; exact hLe) hC0
    ?_ (by rw [hfs, e6]; exact dIn) (by rw [hfs]; exact dOut) htp
  · intro x hx
    rw [hctx] at hx
    rw [← dPre x hx]
    obtain ⟨hL, -⟩ := dB.2.2.2.2.1 x hx
    have hb := (hl.2 _ hL).1
    refine readLe_congr fun j hj => ?_
    have hin : InRange (ctxBlock x).1 (ctxBlock x).2 (x.q - 8#64 + BitVec.ofNat 64 j) :=
      inRange_off _ _ _ (by simp [ctxBlock]; omega) (by simp only [ctxBlock] at hb ⊢; omega)
    refine hkeep _ ⟨_, hL, hin⟩ fun ht => ?_
    have hcap : p.cap ≠ 0 := by
      intro h0; unfold InRange at ht; rw [h0] at ht; omega
    have hT := (dB.2.2.2.1 (p.tab, 16 * p.cap) (by simp [DrvArgs.tableBlock, hcap])).1
    have hne : ctxBlock x ≠ (p.tab, 16 * p.cap) := fun h => by
      have := congrArg Prod.snd h
      simp only [ctxBlock, ctxSize] at this
      omega
    exact live_disj hl.1 hL hT hne _ hin ht
  · intro j hj
    have hj' : j < p.slots.length + 1 := by rw [hsl, List.length_append] at hj; simpa using hj
    by_cases hjn : j = p.slots.length
    · subst hjn
      have e : (p1.slots[p.slots.length]'hj) = none := by
        simp only [hsl, List.getElem_append_right (Nat.le_refl _), Nat.sub_self]; rfl
      rw [e]; exact hnew
    · have hjl : j < p.slots.length := by omega
      have e : (p1.slots[j]'hj) = p.slots[j]'hjl := by
        simp only [hsl, List.getElem_append_left hjl]
      have h0 := dEnt j hjl
      rw [e]
      generalize p.slots[j]'hjl = x at h0 ⊢
      cases x with
      | none => exact (hcopy j hjl 9 (by omega)).trans h0
      | some x =>
        obtain ⟨r1, r2, r3⟩ := h0
        refine ⟨?_, (hcopy j hjl 8 (by omega)).trans r2, (hcopy j hjl 9 (by omega)).trans r3⟩
        rw [← r1]
        refine readLe_congr2 fun i hi => ?_
        have := hcopy j hjl i (by omega)
        rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc] at this
        exact this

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

/-- The parameter after the append. -/
def pApp (p : DrvArgs) (L1 : Live) (b1 n1 t1 : Nat) (tab1 : BitVec 64) (cap1 : Nat) : DrvArgs :=
  { p with L := L1, b := b1, n := n1, t := t1, tab := tab1, cap := cap1, slots := p.slots ++ [none] }

structure GAt (H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (E : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (C : HeapEnv → BitVec 64 → Ctx → State → Prop) (env : HeapEnv)
    (p : DrvArgs) (s U0 V : Bool → State) (kind : Nat) (a : Aead) (K T : Nat) (dir : Bool)
    (L1 : Live) (b1 n1 t1 : Nat) (tab1 : BitVec 64) (cap1 : Nat) : Prop where
  xi : XI (drvSec p false) V
  pc : ∀ b, (V b).pc = BitVec.ofNat 64 (0x1001000 + 0xb28)
  sp : ∀ b, (V b).sp = p.sp
  d0 : ∀ b, DrvMem H E env p (U0 b)
  fr : ∀ b, DrvFrame env p (s b) (V b)
  dit : ∀ b, (V b).dit = (s b).dit
  ck : ∀ b, ∀ y ∈ p.ctxs, ∀ c, C env y.q c (s b) → C env y.q c (V b)
  hH1 : ∀ b, H env L1 p.R b1 n1 t1 (V b)
  hE1 : ∀ b, E env p.O p.Q (V b)
  hB1 : DrvBlocks (pApp p L1 b1 n1 t1 tab1 cap1)
  tabL : (tab1, 16 * cap1) ∈ L1
  tabF : ∀ b x, InRange tab1 (16 * cap1) x → IsRw (V b).mem x ∧ ¬ env.others x ∧ ¬ InImage x
  tnew : ∀ x, InRange tab1 (16 * cap1) x → InLive p.L x → InRange p.tab (16 * p.cap) x
  t48 : tab1.toNat + 16 * cap1 ≤ 2 ^ 48
  keepL : ∀ b x, InLive p.L x → ¬ InRange p.tab (16 * p.cap) x → (V b).mem.read8 x = (U0 b).mem.read8 x
  pk : ∀ b x, env.others x ∨ InImage x →
    (V b).mem.perm x = (U0 b).mem.perm x ∧ (V b).mem.vmMeta x = (U0 b).mem.vmMeta x
  bo : ∀ b x, env.others x → ¬ (MainFrame p x ∨ DrvScratch p x) → (V b).mem.read8 x = (U0 b).mem.read8 x
  bi : ∀ b x, KG x → (V b).mem.read8 x = (U0 b).mem.read8 x
  fs : ∀ b, (V b).os.fs = (U0 b).os.fs
  tp : ∀ b, (V b).tpidrEl0 = (U0 b).tpidrEl0
  sl : ∀ b, readLe (V b).mem slotsAddr 8 = tab1.toNat
  cp : ∀ b, readLe (V b).mem capAddr 8 = cap1
  lt : p.slots.length < cap1
  copy : ∀ b j, j < p.slots.length → ∀ o, o < 16 →
    (V b).mem.read8 (tab1 + BitVec.ofNat 64 (16 * j + o)) = (U0 b).mem.read8 (p.tab + BitVec.ofNat 64 (16 * j + o))
  lfp : lowestFreePub p.slots = p.slots.length
  e_cap : cap1 = p.cap ∨ (tableGrowReqs p ≠ [] ∧ cap1 = if p.cap = 0 then 4 else 2 * p.cap)
  c_phys : p.b + drvUsedPhys p ≤ b1 + drvUsedPhys (pApp p L1 b1 n1 t1 tab1 cap1)
  c_count : p.n + drvUsedCount p ≤ n1 + drvUsedCount (pApp p L1 b1 n1 t1 tab1 cap1)
  c_bytes : p.t + drvUsedBytes p ≤ t1 + drvUsedBytes (pApp p L1 b1 n1 t1 tab1 cap1)
  r_phys : errIfFirst p errFirstPhys + mallocPhysCost (max K 1 + 8) + mallocPhysCost (ctxSize + 8) ≤ b1
  r_count : errIfFirst p errFirstCount + mapCountCost (max K 1 + 8) + mapCountCost (ctxSize + 8) ≤ n1
  r_bytes : errIfFirst p errFirstBytes + mapByteCost (max K 1 + 8) + mapByteCost (ctxSize + 8) ≤ t1
  r_R : 400 ≤ p.R ∧ max K 1 + 8 ≤ p.R ∧ ctxSize + 8 ≤ p.R
  cs : ∀ b (i : BitVec 5), 20 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 23#5 → i ≠ 24#5 →
    i ≠ 26#5 → i ≠ 27#5 → i ≠ 28#5 → (V b).regs.read i = (s b).regs.read i
  x0 : ∀ b, (V b).regs.read 0#5 = tab1
  x24 : ∀ b, (V b).regs.read 24#5 = BitVec.ofNat 64 p.slots.length
  x19 : ∀ b, (V b).regs.read 19#5 = BitVec.ofNat 64 kind
  x26 : ∀ b, (V b).regs.read 26#5 = BitVec.ofNat 64 T
  x27 : ∀ b, (V b).regs.read 27#5 = aeadAddr a
  x28 : ∀ b, (V b).regs.read 28#5 = BitVec.ofNat 64 K
  l70 : ∀ b, (V b).mem.read64 (p.sp + 0x70#64) = BitVec.ofNat 64 p.i
  l60 : ∀ b, (V b).mem.read32 (p.sp + 0x60#64) = if dir then 1#32 else 0#32
  l78 : ∀ b, readLe (V b).mem (p.sp + 0x78#64) 8 = p.args.length + 1
  kle2 : kind ≤ 2
  dirk : dir = true → kind = 2
  spec : parseTok p.tok = some (.make (mkOf kind dir) a K T)
  kle : K ≤ maxLen
  tle : T ≤ maxLen

/-- The `nslots` global's bytes. -/
theorem glob_i (i : Nat) (hi : i < 8) : DrvGlobals (0x1011000#64 + 0x10#64 + BitVec.ofNat 64 i) := by
  unfold DrvGlobals InRange slotsAddr
  have e : (0x1011000#64 + 0x10#64 : BitVec 64).toNat = 0x1011010 := by decide
  rw [toNat_add_ofNat _ _ (by rw [e]; omega), e]
  simp only [BitVec.toNat_ofNat]
  omega

theorem off_glob {x : BitVec 64} (h : ¬ DrvGlobals x) : Off x (0x1011000#64 + 0x10#64) 8 :=
  off_of_ne fun i hi e => h (e ▸ glob_i i hi)

theorem glob_not {x : BitVec 64} (h : DrvGlobals x) :
    ¬ HeapStatic x ∧ ¬ FrozenStatic x ∧ ¬ ErrStatic x ∧ ¬ InErrno x := by
  unfold DrvGlobals InRange slotsAddr at h
  unfold HeapStatic FrozenStatic ErrStatic InErrno InGot InVmlock InThreadDesc InRange mallocCtxAddr
    mallocLockAddr mallocReplacedAddr bsslThreadLocalAddr muslTsdAddr tdTsdAddr tdTsdUsedAddr errnoAddr
    gotAddr gotLen libcAddr vmlockAddr threadDescAddr
  simp only [BitVec.toNat_ofNat] at h ⊢
  omega

theorem storeOk_glob {u : State} (he : EnvOk u) : StoreOk u.mem (0x1011000#64 + 0x10#64) 8 := by
  refine ⟨fun i hi => ?_, fun i hi => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [show (0x1011000#64 + 0x10#64 : BitVec 64) = 0x1011008#64 + BitVec.ofNat 64 8 by decide,
      BitVec.add_assoc, ← BitVec.ofNat_add]
    exact he.2.1 _ (wimg_slots _ (by omega))
  · exact (glob_not (glob_i i hi)).2.1 (Or.inl h)
  · exact (glob_not (glob_i i hi)).2.1 (Or.inr (Or.inr (Or.inl h)))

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

theorem off_g8 (x : BitVec 64) (hx : 0x1011008 ≤ x.toNat ∧ x.toNat + 8 ≤ 0x1011010 ∨
    0x1011018 ≤ x.toNat ∧ x.toNat + 8 ≤ 0x1011020) (j : Nat) (hj : j < 8) :
    Off (x + BitVec.ofNat 64 j) (0x1011000#64 + 0x10#64) 8 := by
  unfold Off
  have e : (0x1011000#64 + 0x10#64 : BitVec 64).toNat = 0x1011010 := by decide
  rw [BitVec.toNat_sub, e, toNat_add_ofNat _ _ (by omega)]
  omega

theorem app_tail {prog : Program} (hH : HeapOk_v2 prog H) (hE : ErrOk prog H E) (hC : CtxOk prog H E C)
    (htl : TokLike St) {s U0 V : Bool → State}
    {kind : Nat} {a : Aead} {K T : Nat} {dir : Bool} {L1 : Live} {b1 n1 t1 : Nat} {tab1 : BitVec 64}
    {cap1 : Nat} (hV : GAt H E C env p s U0 V kind a K T dir L1 b1 n1 t1 tab1 cap1)
    (h : ∀ W, BAt H E C env p s W kind a K T dir (pApp p L1 b1 n1 t1 tab1 cap1) → TReach k St W Q) :
    TReach k St V Q := by
  have hlt := hV.lt
  have ht48 := hV.t48
  have pub : ∀ (R : Bool → RegFile), (∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R false).read i = (R true).read i) →
      ∀ i : BitVec 5, ¬ (drvSec p false).regs i → (R false).read i = (R true).read i :=
    fun R hR i hi => hR i (by simpa [drvSec] using hi)
  have pV : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (V false).regs.read i = (V true).regs.read i :=
    fun i hi => hV.xi.low.1 i (by simpa [drvSec] using hi)
  let n := p.slots.length
  have hn59 : n < 2 ^ 59 := by omega
  -- add x9, x0, x24, lsl #4
  let R1 : Bool → RegFile := fun b => (V b).regs.write 9#5 (tab1 + BitVec.ofNat 64 (16 * n))
  have pR1 := pubw_any (R := fun b => (V b).regs) pV 9#5 (tab1 + BitVec.ofNat 64 (16 * n))
  refine xstepR' htl 0xb28 (.addSubShift .W64 .ADD (.gpr 9#5) (.gpr 0#5) (.gpr 24#5) .LSL 4) R1
    (BitVec.ofNat 64 (0x1001000 + (0xb28 + 4))) rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (by decide) hV.xi hV.pc
    (fun b => by
      rw [exec_addlsl' _ _ _ _ _ rfl rfl rfl, hV.pc b, pc_add4 _ 0xb28 rfl, hV.x0 b, hV.x24 b,
        shl4 n hn59]) (pub R1 pR1) ?_
  intro h1
  -- add x8, x24, #1
  let R2 : Bool → RegFile := fun b => (R1 b).write 8#5 (BitVec.ofNat 64 (n + 1))
  have pR2 := pubw_any (R := R1) pR1 8#5 (BitVec.ofNat 64 (n + 1))
  refine xstepR' htl 0xb2c (.addSubImm .W64 .ADD (.gpr 8#5) (.gpr 24#5) 0x001#12 false) R2
    (BitVec.ofNat 64 (0x1001000 + (0xb2c + 4))) rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (by decide) h1 (fun _ => rfl)
    (fun b => by
      rw [exec_addi _ _ _ _ rfl rfl, pc_add4 _ 0xb2c rfl]
      have e24 : (R1 b).read 24#5 = BitVec.ofNat 64 n := by rw [rwn _ _ (by decide)]; exact hV.x24 b
      dsimp only; rw [e24]
      rw [show (0x001#12 : BitVec 12).zeroExtend 64 = 1#64 by decide, ← BitVec.ofNat_add]) (pub R2 pR2) ?_
  intro h2
  -- adrp x10, 0x1011000
  let R3 : Bool → RegFile := fun b => (R2 b).write 10#5 0x1011000#64
  have pR3 := pubw_any (R := R2) pR2 10#5 0x1011000#64
  refine xstepR' htl 0xb30 (.adr true (.gpr 10#5) 0x10000#64) R3
    (BitVec.ofNat 64 (0x1001000 + (0xb30 + 4))) rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (by decide) h2 (fun _ => rfl)
    (fun b => by
      rw [exec_adrp _ _ _ 0x1011000#64 rfl (by
        show (BitVec.ofNat 64 (0x1001000 + (0xb2c + 4)) &&& 0xfffffffffffff000#64) + 0x10000#64 = _
        decide)]; rfl) (pub R3 pR3) ?_
  intro h3
  -- mov x23, x24
  let R4 : Bool → RegFile := fun b => (R3 b).write 23#5 (BitVec.ofNat 64 n)
  have pR4 := pubw_any (R := R3) pR3 23#5 (BitVec.ofNat 64 n)
  refine xstepR' htl 0xb34 (.logicalShift .W64 .ORR (.gpr 23#5) .xzr (.gpr 24#5) .LSL 0) R4
    (BitVec.ofNat 64 (0x1001000 + (0xb34 + 4))) rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (by decide) h3 (fun _ => rfl)
    (fun b => by
      rw [exec_movx _ _ _ rfl rfl, pc_add4 _ 0xb34 rfl]
      have e24 : (R3 b).read 24#5 = BitVec.ofNat 64 n := by
        simp only [R3, R2, R1]; rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]
        exact hV.x24 b
      dsimp only; rw [e24]) (pub R4 pR4) ?_
  intro h4
  -- str x8, [x10, #0x10]
  let G : BitVec 64 := 0x1011000#64 + 0x10#64
  have hsG : ∀ b, StoreOk (V b).mem G 8 := fun b => storeOk_glob (hV.xi.envok b)
  refine xstepStr htl 0xb38 .X64 (.gpr 8#5) (.Offset (.gpr 10#5) 0x10#64) G
    (fun _ => BitVec.ofNat 64 (n + 1)) rfl (by decide) (by decide) (by decide) h4 (fun _ => rfl)
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((10#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      show ((R4 b).read 10#5 + _, _) = _
      simp only [R4]; rw [rwn _ _ (by decide), rws])
    (fun b => (hsG b).1)
    (fun b => by
      simp only [CpuState.readReg64, show ((8#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      show (R4 b).read 8#5 = _
      simp only [R4, R3]; rw [rwn _ _ (by decide), rwn _ _ (by decide), rws]) ?_
  have h5 := xi_store64 h4 G (fun _ => BitVec.ofNat 64 (n + 1))
    (BitVec.ofNat 64 (0x1001000 + 0xb38) + 4#64) (fun b => hsG b) (Or.inl rfl)
  -- strb wzr, [x9, #9]
  let TB : BitVec 64 := tab1 + BitVec.ofNat 64 (16 * n + 9)
  have hTBin : InRange tab1 (16 * cap1) TB := inRange_off _ _ _ (by omega) (by omega)
  have hTBf := fun b => hV.tabF b TB hTBin
  refine xstepStr htl 0xb3c .B8 .xzr (.Offset (.gpr 9#5) 9#64) TB (fun _ => 0#64) rfl (by decide)
    (by decide) (by decide) h5 (fun _ => pc_add4 _ 0xb38 rfl)
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((9#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      show ((R4 b).read 9#5 + _, _) = _
      simp only [R4, R3, R2]
      rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rws, ea9'])
    (fun b i hi => by
      have : i = 0 := by simp [MemWidth.bytes] at hi; omega
      subst this
      show IsRw (Mem.write64 _ _ _) (TB + BitVec.ofNat 64 0)
      rw [BitVec.add_zero]
      exact isRw_of_pv (write64_pv _ (hsG b).1 TB).1 (write64_pv _ (hsG b).1 TB).2 (hTBf b).1)
    (fun b => by simp [CpuState.readReg64]) ?_
  let Fm : Bool → Memory := fun b => ((V b).mem.write64 G (BitVec.ofNat 64 (n + 1))).write8 TB 0#8
  let F : Bool → State := fun b =>
    { V b with regs := R4 b, pc := BitVec.ofNat 64 (0x1001000 + 0xb40), mem := Fm b }
  refine TReach.congr (S' := F) (fun b => by dsimp only; rw [pc_add4 _ 0xb3c rfl]; rfl) ?_
  have hTBrw : ∀ b, StoreOk ((V b).mem.write64 G (BitVec.ofNat 64 (n + 1))) TB 1 := fun b =>
    storeOk_of_off (fun i hi => by
      have : i = 0 := by omega
      subst this; rw [BitVec.add_zero]
      exact isRw_of_pv (write64_pv _ (hsG b).1 TB).1 (write64_pv _ (hsG b).1 TB).2 (hTBf b).1)
      (fun i hi => by have : i = 0 := by omega
                      subst this; rw [BitVec.add_zero]; exact (hTBf false).2.2)
  have hXF : XI (drvSec p false) F :=
    xi_store8 h5 TB (fun _ => 0#8) (BitVec.ofNat 64 (0x1001000 + 0xb40)) hTBrw (Or.inl rfl)
  apply h
  -- memory facts
  have gImg : ∀ x, DrvGlobals x → InImage x := fun x hx => drvGlobals_image hx
  have hF8 : ∀ b x, ¬ DrvGlobals x → x ≠ TB → (Fm b).read8 x = (V b).mem.read8 x := fun b x h1 h2 => by
    show Mem.read8 (Mem.write8 _ _ _) _ = _
    rw [read8_write8, if_neg h2, read8_write64_off _ _ _ _ (off_glob h1)]
  have hFpv : ∀ b x, (Fm b).perm x = (V b).mem.perm x ∧ (Fm b).vmMeta x = (V b).mem.vmMeta x :=
    fun b x => by
      have w1 := write64_pv (BitVec.ofNat 64 (n + 1)) (hsG b).1 x
      have w2 := write8_pv (m := (V b).mem.write64 G (BitVec.ofNat 64 (n + 1))) 0#8
        (isRw_of_pv (write64_pv _ (hsG b).1 TB).1 (write64_pv _ (hsG b).1 TB).2 (hTBf b).1) x
      exact ⟨w2.1.trans w1.1, w2.2.trans w1.2⟩
  have nTB_img : ∀ x, InImage x → x ≠ TB := fun x hx e => (hTBf false).2.2 (e ▸ hx)
  have hd0 := hV.d0
  have hl0 := fun b => hH.live env p.L p.R p.b p.n p.t (U0 b) (hd0 b).2.2.1
  have hLiveOff : ∀ b x, InLive p.L x → ¬ env.others x ∧ ¬ InImage x := fun b x ⟨e, he, hx⟩ =>
    ((hl0 b).2 e he).2 x hx |>.2
  have h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h48⟩ := hd0 false
    exact h48
  have hMF : ∀ b x, MainFrame p x → (Fm b).read8 x = (V b).mem.read8 x := fun b x hx => by
    have ho := ((hd0 b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x (Or.inl hx)).1
    have hni := env.others_offImage x ho
    exact hF8 b x (fun h => hni (gImg x h)) (fun e => (hTBf false).2.1 (e ▸ ho))
  have hcap1 : cap1 ≠ 0 := by omega
  -- the parameter
  let p1 := pApp p L1 b1 n1 t1 tab1 cap1
  have hctx : p1.ctxs = p.ctxs := by
    show (p.slots ++ [none]).filterMap id = p.slots.filterMap id; exact ctxs_app_none _
  refine ⟨hXF, fun _ => rfl, fun b => hV.sp b, fun b => ?_, fun b => ?_, fun b => hV.dit b,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, hV.e_cap, hV.c_phys, hV.c_count, hV.c_bytes,
    hV.r_phys, hV.r_count, hV.r_bytes, hV.r_R, fun b y hy c hc => ?_,
    fun b i a1 a2 a23 a24 a26 a27 a28 => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_,
    fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, hV.kle2, hV.dirk, hV.spec, hV.kle, hV.tle⟩
  · -- DrvMem
    have hB := hV.hB1
    have hl1 := hH.live env L1 p.R b1 n1 t1 (V b) (hV.hH1 b)
    refine app_dm hH (hd0 b) p1 rfl rfl rfl rfl rfl rfl rfl ?_ ?_ hB (fun x hx ht => ?_) (hXF.good b).2.1
      ((hV.sp b).trans (hd0 b).2.1.symm) (fun x hx => ?_) (fun x hx hn => ?_) (fun x hx => ?_) ?_ ?_ ?_
      (by show _ ≤ cap1; omega) (fun h0 => absurd h0 hcap1) (fun j hj o ho => ?_) ?_ (hV.fs b) (hV.tp b)
    · -- the allocator
      refine hH.frame env L1 p.R b1 n1 t1 (V b) (F b) (hV.hH1 b)
        ⟨fun x => hFpv b x, fun x hx ho hi => ?_, rfl, rfl, rfl, rfl⟩
      refine hF8 b x (fun hg => ?_) (fun e => hx ⟨_, hV.tabL, e ▸ hTBin⟩)
      obtain ⟨g1, g2, -, -⟩ := glob_not hg
      rcases hi with hi | hi | hi
      · exact hi (gImg x hg)
      · exact g1 hi
      · exact g2 hi
    · -- the error queue
      refine hE.frame env p.O p.Q (V b) (F b) (hV.hE1 b) ⟨fun x hx => ⟨(hFpv b x).1, (hFpv b x).2, ?_⟩, rfl⟩
      rcases hx with hx | ⟨e, he, hxe⟩
      · exact hF8 b x (fun hg => (glob_not hg).2.2.1 hx) (nTB_img x (errStatic_image hx))
      · have heL : e ∈ L1 := hB.2.2.1 e he
        have hoff := (hl1.2 e heL).2 x hxe
        refine hF8 b x (fun hg => hoff.2.2 (gImg x hg)) (fun ex => ?_)
        have hTO : (tab1, 16 * cap1) ∉ p.O := (hB.2.2.2.1 (tab1, 16 * cap1)
          (by simp [p1, pApp, DrvArgs.tableBlock, hcap1])).2
        have hne : e ≠ (tab1, 16 * cap1) := fun h => hTO (h ▸ he)
        exact live_disj hl1.1 heL hV.tabL hne x hxe (ex ▸ hTBin)
    · -- live blocks
      have ho := hLiveOff b x hx
      rw [hF8 b x (fun hg => ho.2 (gImg x hg)) (fun e => ht (hV.tnew x (e ▸ hTBin) hx))]
      exact hV.keepL b x hx ht
    · exact ⟨(hFpv b x).1.trans (hV.pk b x hx).1, (hFpv b x).2.trans (hV.pk b x hx).2⟩
    · rw [hF8 b x (fun hg => env.others_offImage x hx (gImg x hg)) (fun e => (hTBf false).2.1 (e ▸ hx))]
      exact hV.bo b x hx hn
    · rw [hF8 b x hx.2 (nTB_img x hx.1.1)]; exact hV.bi b x hx
    · show readLe (Fm b) slotsAddr 8 = tab1.toNat
      rw [← hV.sl b]
      refine readLe_congr fun j hj => ?_
      have hoff := off_g8 slotsAddr (Or.inl (by decide)) j hj
      show Mem.read8 (Mem.write8 _ _ _) _ = _
      rw [read8_write8, if_neg (nTB_img _ ?_), read8_write64_off _ _ _ _ hoff]
      exact drvGlobals_image (inRange_off slotsAddr 24 j (by omega) (by decide))
    · show readLe (Fm b) nslotsAddr 8 = _
      have hrd : (Fm b).read64 nslotsAddr = BitVec.ofNat 64 (n + 1) := by
        rw [read64_congr (m := (V b).mem.write64 G (BitVec.ofNat 64 (n + 1))) (P := fun x => InImage x)
          (fun x hx => by show Mem.read8 (Mem.write8 _ _ _) _ = _; rw [read8_write8, if_neg (nTB_img x hx)])
          nslotsAddr (fun i hi => drvGlobals_image (inRange_off slotsAddr 24 (8 + i) (by omega) (by decide) |>
            fun h => by rw [show nslotsAddr = slotsAddr + BitVec.ofNat 64 8 by decide, BitVec.add_assoc,
              ← BitVec.ofNat_add]; exact h))]
        rw [show nslotsAddr = G by decide, read64_write64_same]
      rw [← readLe_read64, hrd, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    · show readLe (Fm b) capAddr 8 = cap1
      rw [← hV.cp b]
      refine readLe_congr fun j hj => ?_
      have hoff := off_g8 capAddr (Or.inr (by decide)) j hj
      show Mem.read8 (Mem.write8 _ _ _) _ = _
      rw [read8_write8, if_neg (nTB_img _ ?_), read8_write64_off _ _ _ _ hoff]
      exact drvGlobals_image (by
        rw [show capAddr = slotsAddr + BitVec.ofNat 64 16 by decide, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact inRange_off slotsAddr 24 (16 + j) (by omega) (by decide))
    · -- copies
      have hin : InRange tab1 (16 * cap1) (tab1 + BitVec.ofNat 64 (16 * j + o)) :=
        inRange_off _ _ _ (by omega) (by omega)
      show (Fm b).read8 (tab1 + BitVec.ofNat 64 (16 * j + o)) = _
      rw [hF8 b _ (fun hg => (hV.tabF b _ hin).2.2 (gImg _ hg)) (fun e => ?_)]
      · exact hV.copy b j hj o ho
      · have := congrArg BitVec.toNat e
        rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at this
        omega
    · show Mem.read8 (Mem.write8 _ TB _) TB = _
      rw [read8_write8, if_pos rfl]
  · -- the token's frame
    obtain ⟨mf, r⟩ := hV.fr b
    refine ⟨fun x hx => ?_, r⟩
    obtain ⟨m1, m2, m3⟩ := mf x hx
    refine ⟨(hFpv b x).1.trans m1, (hFpv b x).2.trans m2, ?_⟩
    rw [← m3]
    refine hF8 b x (fun hg => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hg)))))) (fun e => hx ?_)
    exact Or.inl ⟨e ▸ (hTBf false).2.1, e ▸ (hTBf false).2.2⟩
  · show p.slots ++ [none] = slots1 p.slots
    unfold slots1; rw [if_pos hV.lfp]
  · -- contexts
    have hc := hV.ck b y hy c hc
    obtain ⟨-, hbL, -, -, hobj⟩ := slot_obj hH (hd0 b) hy
    refine hC.frame env y.q c (V b) (F b) hc fun x hx => ⟨(hFpv b x).1, (hFpv b x).2, ?_⟩
    have hxL : InLive p.L x := ⟨_, hbL, (hobj x hx).1⟩
    have ho := hLiveOff b x hxL
    refine hF8 b x (fun hg => ho.2 (gImg x hg)) (fun e => ?_)
    have hcap : p.cap ≠ 0 := by
      intro h0; have := hV.tnew x (e ▸ hTBin) hxL; unfold InRange at this; rw [h0] at this; omega
    have hT := ((hd0 b).2.2.2.2.1.2.2.2.1 (p.tab, 16 * p.cap) (by simp [DrvArgs.tableBlock, hcap])).1
    have hne : ctxBlock y ≠ (p.tab, 16 * p.cap) := fun h => by
      have := congrArg Prod.snd h
      simp only [ctxBlock, ctxSize] at this
      omega
    exact live_disj (hl0 b).1 hbL hT hne x (hobj x hx).1 (hV.tnew x (e ▸ hTBin) hxL)
  · show (R4 b).read i = _
    have n8 : i ≠ 8#5 := fun e => by subst e; simp at a1
    have n9 : i ≠ 9#5 := fun e => by subst e; simp at a1
    have n10 : i ≠ 10#5 := fun e => by subst e; simp at a1
    simp only [R4, R3, R2, R1]
    rw [rwn _ _ a23, rwn _ _ n10, rwn _ _ n8, rwn _ _ n9]
    exact hV.cs b i a1 a2 a23 a24 a26 a27 a28
  · show (R4 b).read 19#5 = _
    simp only [R4, R3, R2, R1]
    rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]
    exact hV.x19 b
  · show (R4 b).read 23#5 = _
    simp only [R4]; rw [rws, hV.lfp]
  · show (R4 b).read 26#5 = _
    simp only [R4, R3, R2, R1]
    rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]
    exact hV.x26 b
  · show (R4 b).read 27#5 = _
    simp only [R4, R3, R2, R1]
    rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]
    exact hV.x27 b
  · show (R4 b).read 28#5 = _
    simp only [R4, R3, R2, R1]
    rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]
    exact hV.x28 b
  · show (Fm b).read64 _ = _
    rw [read64_congr (P := fun x => MainFrame p x) (hMF b) _ (fun i hi => ?_)]
    · exact hV.l70 b
    · exact locals_frame h48 (ml_dw h48 0x70 8 (by decide) i hi)
  · show (Fm b).read32 _ = _
    rw [read32_congr (P := fun x => MainFrame p x) (hMF b) _ (fun i hi => ?_)]
    · exact hV.l60 b
    · exact locals_frame h48 (ml_dw h48 0x60 4 (by decide) i hi)
  · show readLe (Fm b) _ 8 = _
    rw [← hV.l78 b]
    exact readLe_congr fun i hi => hMF b _ (locals_frame h48 (ml_dw h48 0x78 8 (by decide) i hi))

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

theorem gr_exec_lsl1 (s : State) (d n : BitVec 5) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) :
    execInstPure (.bitfield .W64 .UBFM (.gpr d) (.gpr n) 63 62) s
      = { s with regs := s.regs.write d (s.regs.read n <<< 1), pc := s.pc + 4#64 } := by
  simp [execInstPure, execBitfield, evalBitfield, CpuState.readReg, CpuState.readReg64,
    CpuState.writeReg, CpuState.writeReg64, CpuState.advancePC, hd, hn] <;> rfl

theorem gr_shl1 (v : Nat) (h : v < 2 ^ 62) : BitVec.ofNat 64 v <<< 1 = BitVec.ofNat 64 (2 * v) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : v < 2 ^ 64)]
  omega

/-! ## `realloc` under `XI` -/

/-- `S` with `x0`, `x1` and `x30` public (`realloc`'s input secrets). -/
def gr_pub (S : Secrets) : Secrets :=
  { S with regs := fun i => S.regs i ∧ ¬ (i = 0#5 ∨ i = 1#5 ∨ i = 30#5) }

theorem gr_lowEq_pub {S : Secrets} {s₁ s₂ : State} (h : LowEq S s₁ s₂)
    (h0 : s₁.regs.read 0#5 = s₂.regs.read 0#5) (h1 : s₁.regs.read 1#5 = s₂.regs.read 1#5)
    (h30 : s₁.regs.read 30#5 = s₂.regs.read 30#5) :
    LowEq (gr_pub S) s₁ s₂ :=
  lowEq_pubRegs (fun i => i = 0#5 ∨ i = 1#5 ∨ i = 30#5)
    (fun i hi => by rcases hi with rfl | rfl | rfl <;> assumption) h

theorem gr_secOut_sub {S : Secrets} (hcl : AfterClosed S) (pp : HeapArgs) (s₀ : State)
    (hp : pp.sec = gr_pub S) (hstk : ∀ a, stackBelow pp.stackLo s₀.sp a → S.mem a) :
    (heapSecOut pp s₀).Sub S := by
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

/-- The `realloc` arguments. -/
def gr_args (S : Secrets) (L : Live) (R b n t req idx : Nat) (lo : BitVec 64) : HeapArgs :=
  { sec := gr_pub S, L := L, R := R, b := b, n := n, t := t, req := req, req2 := 0, idx := idx,
    stackLo := lo }

/-- `realloc(ptr, req)` of the live block at index `idx`, under `XI`. -/
theorem gr_xrealloc (hH : HeapOk_v2 (kernelProgram k) H) (htl : TokLike St) {S : Secrets}
    {T : Bool → State} (env : HeapEnv) (L : Live) (R bb nn tt req idx : Nat) (lo : BitVec 64)
    (e : BitVec 64 × Nat)
    (hX : XI S T) (hcl : AfterClosed S)
    (hpc : ∀ b, (T b).pc = reallocAddr) (hal : ∀ b, (T b).sp.toNat % 16 = 0) (r : BitVec 64)
    (hr30 : ∀ b, (T b).regs.read 30#5 = r) (hrs : r ∈ returnSites reallocAddr)
    (hne : r ≠ reallocAddr)
    (hblk : blockAt L idx = some e) (h0 : ∀ b, (T b).regs.read 0#5 = e.1)
    (hfree : ∀ a, InRange e.1 e.2 a → ¬ S.mem a)
    (h1 : ∀ b, (T b).regs.read 1#5 = BitVec.ofNat 64 req)
    (hinv : ∀ b, H env L R bb nn tt (T b))
    (hsecL : ∀ a, S.mem a → InLive L a ∨ env.others a)
    (hstk : ∀ b, StackOk lo heapStackNeed (T b)) (hstko : ∀ b a, stackBelow lo (T b).sp a → env.others a)
    (hstkS : ∀ a, stackBelow lo (T false).sp a → S.mem a)
    (hreq : 1 ≤ req ∧ req ≤ R ∧ mallocPhysCost req ≤ bb ∧ mapCountCost req + 4 ≤ nn ∧
      mapByteCost req ≤ tt)
    (h : ∀ U : Bool → State, XI S U →
      (∀ b, HeapCallPost env L lo (InRange e.1 e.2) (InRange e.1 e.2) (T b) (U b) ∧
        FreshBlock env.others (L.eraseIdx idx) (U b).mem ((U b).regs.read 0) req ∧
        (∀ j < min e.2 req,
          (U b).mem.read8 ((U b).regs.read 0 + BitVec.ofNat 64 j) = (T b).mem.read8 (e.1 + BitVec.ofNat 64 j)) ∧
        H env (L.eraseIdx idx ++ [((U b).regs.read 0, req)]) R
          (bb - mallocPhysCost req + freePhysRefund e.2)
          (nn - mapCountCost req + mapCountCost e.2) (tt - mapByteCost req + mapByteCost e.2) (U b)) →
      (∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit) →
      (U false).regs.read 0#5 = (U true).regs.read 0#5 →
      TReach k St U Q) :
    TReach k St T Q := by
  let pp := gr_args S L R bb nn tt req idx lo
  have hlow : LowEq pp.sec (T false) (T true) :=
    gr_lowEq_pub hX.low (by rw [h0, h0]) (by rw [h1, h1]) (by rw [hr30, hr30])
  refine xcall (hH.realloc env) pp htl hX hpc hal r hr30 hrs hne (fun b => ?_) hlow ?_
  · refine ⟨⟨hinv b, hsecL, fun h => h.2 (Or.inl rfl), fun h => h.2 (Or.inr (Or.inr rfl)), hstk b,
      hstko b⟩, ⟨e, hblk, h0 b, fun a ha hs => hfree a ha hs⟩, fun h => h.2 (Or.inr (Or.inl rfl)),
      h1 b, hreq⟩
  intro U hcs hil hlowU hpost
  have hsub : (heapSecOut pp (T false)).Sub S := gr_secOut_sub hcl pp (T false) rfl hstkS
  have hrun : ∀ b, (U b).status = .Running := fun b => by
    obtain ⟨e', -, hp, -⟩ := (hpost b).2.2
    exact hp.1.1
  have hX' : XI S U := xi_after hX hil hlowU hsub (fun b => ⟨(hpost b).1, (hpost b).2.1⟩) hrun
  have hx0 : (U false).regs.read 0#5 = (U true).regs.read 0#5 :=
    hlowU.1 0#5 (by
      rintro (h | ⟨-, h⟩)
      · exact h.2 (Or.inl rfl)
      · exact h rfl)
  refine h U hX' (fun b => ?_) (fun b => ⟨(hpost b).1, (hpost b).2.1⟩) hx0
  obtain ⟨e', he', hp, hf, hc, hi⟩ := (hpost b).2.2
  have : e' = e := by
    have := hblk.symm.trans he'
    exact (Option.some.inj this).symm
  subst this
  exact ⟨hp, hf, hc, hi⟩

/-- `realloc(NULL, req)` under `XI`. -/
theorem gr_xrealloc_null (hH : HeapOk_v2 (kernelProgram k) H) (htl : TokLike St) {S : Secrets}
    {T : Bool → State} (env : HeapEnv) (L : Live) (R bb nn tt req : Nat) (lo : BitVec 64)
    (hX : XI S T) (hcl : AfterClosed S)
    (hpc : ∀ b, (T b).pc = reallocAddr) (hal : ∀ b, (T b).sp.toNat % 16 = 0) (r : BitVec 64)
    (hr30 : ∀ b, (T b).regs.read 30#5 = r) (hrs : r ∈ returnSites reallocAddr)
    (hne : r ≠ reallocAddr)
    (h0 : ∀ b, (T b).regs.read 0#5 = 0#64)
    (h1 : ∀ b, (T b).regs.read 1#5 = BitVec.ofNat 64 req)
    (hinv : ∀ b, H env L R bb nn tt (T b))
    (hsecL : ∀ a, S.mem a → InLive L a ∨ env.others a)
    (hstk : ∀ b, StackOk lo heapStackNeed (T b)) (hstko : ∀ b a, stackBelow lo (T b).sp a → env.others a)
    (hstkS : ∀ a, stackBelow lo (T false).sp a → S.mem a)
    (hreq : 1 ≤ req ∧ req ≤ R ∧ mallocPhysCost req ≤ bb ∧ mapCountCost req ≤ nn ∧
      mapByteCost req ≤ tt)
    (h : ∀ U : Bool → State, XI S U →
      (∀ b, HeapCallPost env L lo (fun _ => False) (fun _ => False) (T b) (U b) ∧
        FreshBlock env.others L (U b).mem ((U b).regs.read 0) req ∧
        H env (L ++ [((U b).regs.read 0, req)]) R (bb - mallocPhysCost req)
          (nn - mapCountCost req) (tt - mapByteCost req) (U b)) →
      (∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit) →
      (U false).regs.read 0#5 = (U true).regs.read 0#5 →
      TReach k St U Q) :
    TReach k St T Q := by
  let pp := gr_args S L R bb nn tt req 0 lo
  have hlow : LowEq pp.sec (T false) (T true) :=
    gr_lowEq_pub hX.low (by rw [h0, h0]) (by rw [h1, h1]) (by rw [hr30, hr30])
  refine xcall (hH.realloc_null env) pp htl hX hpc hal r hr30 hrs hne (fun b => ?_) hlow ?_
  · exact ⟨⟨hinv b, hsecL, fun h => h.2 (Or.inl rfl), fun h => h.2 (Or.inr (Or.inr rfl)), hstk b,
      hstko b⟩, h0 b, fun h => h.2 (Or.inr (Or.inl rfl)), h1 b, hreq⟩
  intro U hcs hil hlowU hpost
  have hsub : (heapSecOut pp (T false)).Sub S := gr_secOut_sub hcl pp (T false) rfl hstkS
  have hrun : ∀ b, (U b).status = .Running := fun b => (hpost b).2.2.1.1.1
  have hX' : XI S U := xi_after hX hil hlowU hsub (fun b => ⟨(hpost b).1, (hpost b).2.1⟩) hrun
  have hx0 : (U false).regs.read 0#5 = (U true).regs.read 0#5 :=
    hlowU.1 0#5 (by
      rintro (h | ⟨-, h⟩)
      · exact h.2 (Or.inl rfl)
      · exact h rfl)
  exact h U hX' (fun b => (hpost b).2.2) (fun b => ⟨(hpost b).1, (hpost b).2.1⟩) hx0

/-! ## Facts for the post-call part -/

theorem gr_glob (o i : Nat) (h : o + i < 24) :
    DrvGlobals (0x1011008#64 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  unfold DrvGlobals InRange slotsAddr
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by simp; omega)]
  simp only [BitVec.toNat_ofNat]
  omega

theorem gr_storeOk {u : State} (he : EnvOk u) (o : Nat) (ho : o + 8 ≤ 24) :
    StoreOk u.mem (0x1011008#64 + BitVec.ofNat 64 o) 8 := by
  refine ⟨fun i hi => ?_, fun i hi => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact he.2.1 _ (wimg_slots _ (by omega))
  · exact (glob_not (gr_glob o i (by omega))).2.1 (Or.inl h)
  · exact (glob_not (gr_glob o i (by omega))).2.1 (Or.inr (Or.inr (Or.inl h)))

theorem gr_off {x : BitVec 64} (h : ¬ DrvGlobals x) (o : Nat) (ho : o + 8 ≤ 24) :
    Off x (0x1011008#64 + BitVec.ofNat 64 o) 8 :=
  off_of_ne fun i hi e => h (e ▸ gr_glob o i (by omega))

theorem gr_post_mono {L : Live} {lo : BitVec 64} {X Y : BitVec 64 → Prop} {s₀ s : State}
    (h : HeapCallPost env L lo X X s₀ s) (hXY : ∀ a, X a → Y a) :
    HeapCallPost env L lo Y Y s₀ s := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, memFrame_mono h2 fun a ha => ?_, fun a ha => h3 a ?_, h4⟩
  · rcases ha with ha | ha | ha | ha | ha
    · exact Or.inl ha
    · exact Or.inr (Or.inl ha)
    · exact Or.inr (Or.inr (Or.inl ha))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ha)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (hXY a ha))))
  · rcases ha with ha | ⟨ha, hn⟩
    · exact Or.inl ha
    · exact Or.inr ⟨ha, fun hx => hn (hXY a hx)⟩

theorem gr_ctxs {L1 : Live} {b1 n1 t1 : Nat} {tab1 : BitVec 64} {cap1 : Nat} :
    (pApp p L1 b1 n1 t1 tab1 cap1).ctxs = p.ctxs := by
  show (p.slots ++ [none]).filterMap id = p.slots.filterMap id; exact ctxs_app_none _

theorem gr_used {L1 : Live} {b1 n1 t1 : Nat} {tab1 : BitVec 64} {cap1 : Nat} (hc : cap1 ≠ 0) :
    drvUsedPhys (pApp p L1 b1 n1 t1 tab1 cap1) + (p.tableBlock.map fun e => mallocPhysCost e.2).getD 0 =
      drvUsedPhys p + mallocPhysCost (16 * cap1) ∧
    drvUsedCount (pApp p L1 b1 n1 t1 tab1 cap1) + (p.tableBlock.map fun e => mapCountCost e.2).getD 0 =
      drvUsedCount p + mapCountCost (16 * cap1) ∧
    drvUsedBytes (pApp p L1 b1 n1 t1 tab1 cap1) + (p.tableBlock.map fun e => mapByteCost e.2).getD 0 =
      drvUsedBytes p + mapByteCost (16 * cap1) := by
  have hctx := gr_ctxs (p := p) (L1 := L1) (b1 := b1) (n1 := n1) (t1 := t1) (tab1 := tab1) (cap1 := cap1)
  have htb : (pApp p L1 b1 n1 t1 tab1 cap1).tableBlock = some (tab1, 16 * cap1) := by
    simp [DrvArgs.tableBlock, pApp, hc]
  have hO : (pApp p L1 b1 n1 t1 tab1 cap1).O = p.O := rfl
  refine ⟨?_, ?_, ?_⟩
  · unfold drvUsedPhys; rw [hctx, htb, hO]; simp only [Option.map_some, Option.getD_some]; omega
  · unfold drvUsedCount; rw [hctx, htb, hO]; simp only [Option.map_some, Option.getD_some]; omega
  · unfold drvUsedBytes; rw [hctx, htb, hO]; simp only [Option.map_some, Option.getD_some]; omega

theorem gr_blocks (dB : DrvBlocks p) {Lr : Live}
    (hLr : ∀ e, e ∈ Lr ↔ e ∈ p.L ∧ p.tableBlock ≠ some e) (hLrN : Lr.Nodup)
    {tab1 : BitVec 64} {cap1 : Nat} (hcap1 : cap1 ≠ 0) (hnew : (tab1, 16 * cap1) ∉ Lr) {b1 n1 t1 : Nat} :
    DrvBlocks (pApp p (Lr ++ [(tab1, 16 * cap1)]) b1 n1 t1 tab1 cap1) := by
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := dB
  have hctx := gr_ctxs (p := p) (L1 := Lr ++ [(tab1, 16 * cap1)]) (b1 := b1) (n1 := n1) (t1 := t1)
    (tab1 := tab1) (cap1 := cap1)
  have htb : (pApp p (Lr ++ [(tab1, 16 * cap1)]) b1 n1 t1 tab1 cap1).tableBlock = some (tab1, 16 * cap1) := by
    simp [DrvArgs.tableBlock, pApp, hcap1]
  have hOL : ∀ e ∈ p.O, e ∈ Lr := fun e he => (hLr e).2 ⟨d3 e he, fun ht => (d4 e ht).2 he⟩
  have hctxT : ∀ x ∈ p.ctxs, p.tableBlock ≠ some (ctxBlock x) := fun x _ ht => by
    unfold DrvArgs.tableBlock at ht
    split at ht
    · cases ht
    · have := congrArg Prod.snd (Option.some.inj ht)
      simp only [ctxBlock, ctxSize] at this
      omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (Lr ++ [(tab1, 16 * cap1)]).Nodup
    refine List.nodup_append.2 ⟨hLrN, List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩, fun a ha b hb => ?_⟩
    rw [List.mem_singleton] at hb; subst hb
    rintro rfl; exact hnew ha
  · rw [hctx]; exact d2
  · intro e he
    exact List.mem_append_left _ (hOL e he)
  · intro e he
    rw [htb] at he
    have he' : e = (tab1, 16 * cap1) := (Option.some.inj (Option.mem_def.1 he)).symm
    subst he'
    exact ⟨List.mem_append_right _ (List.mem_singleton.2 rfl), fun hO => hnew (hOL _ hO)⟩
  · intro x hx
    rw [hctx] at hx
    have hL := (hLr _).2 ⟨(d5 x hx).1, hctxT x hx⟩
    exact ⟨List.mem_append_left _ hL, (d5 x hx).2⟩
  · intro e he
    rcases List.mem_append.1 he with he | he
    · obtain ⟨heL, hnt⟩ := (hLr e).1 he
      rcases d6 e heL with h | h | ⟨x, hx, hxe⟩
      · exact Or.inl h
      · exact absurd h hnt
      · exact Or.inr (Or.inr ⟨x, by rw [hctx]; exact hx, hxe⟩)
    · rw [List.mem_singleton] at he
      exact Or.inr (Or.inl (by rw [htb, he]))

/-- The state at `realloc`'s entry relative to the state `Z` at `0x1001afc`. -/
structure GrT (p : DrvArgs) (Z T : Bool → State) (nc : Nat) : Prop where
  mem : ∀ b, (T b).mem = (Z b).mem
  sp : ∀ b, (T b).sp = p.sp
  os : ∀ b, (T b).os = (Z b).os
  tp : ∀ b, (T b).tpidrEl0 = (Z b).tpidrEl0
  x23 : ∀ b, (T b).regs.read 23#5 = BitVec.ofNat 64 nc
  cs : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 23#5 →
    (T b).regs.read i = (Z b).regs.read i

/-- The credits with the table's growth to `nc` slots. -/
theorem gr_need {kind : Nat} {a : Aead} {K T : Nat} {dir : Bool} {s : Bool → State}
    (he : TokEntry H E C env p s) (hs : parseTok p.tok = some (.make (mkOf kind dir) a K T))
    (hu : lowestFreePub p.slots = p.slots.length) (heq : p.slots.length = p.cap) {nc : Nat}
    (hnc : nc = if p.cap = 0 then 4 else 2 * p.cap) :
    errIfFirst p errFirstPhys + mallocPhysCost (16 * nc) + mallocPhysCost (max K 1 + 8) +
      mallocPhysCost (ctxSize + 8) ≤ p.b ∧
    errIfFirst p errFirstCount + mapCountCost (16 * nc) + (if p.cap = 0 then 0 else 4) +
      mapCountCost (max K 1 + 8) + mapCountCost (ctxSize + 8) ≤ p.n ∧
    errIfFirst p errFirstBytes + mapByteCost (16 * nc) + mapByteCost (max K 1 + 8) +
      mapByteCost (ctxSize + 8) ≤ p.t ∧
    (400 ≤ p.R ∧ max K 1 + 8 ≤ p.R ∧ ctxSize + 8 ≤ p.R ∧ 16 * nc ≤ p.R) ∧ tableGrowReqs p ≠ [] := by
  obtain ⟨n1, n2, n3, hd4⟩ := need_parts hs
  have hpre := he.2.2.2.2.1 false
  have c1 := hpre.2.1
  have c2 := hpre.2.2.1
  have c3 := hpre.2.2.2.1
  have c4 := hpre.2.2.2.2.1
  have c5 := hpre.2.2.2.2.2.1
  have hmk : isMake p.tok = true := by unfold isMake; rw [hs]
  have hG : tableGrowReqs p = [⟨16 * nc, decide (p.cap ≠ 0)⟩] := by
    unfold tableGrowReqs; rw [if_pos ⟨hmk, hu, heq⟩, hnc]
  rw [hG] at n1 n2 n3 hd4
  simp only [reqsPhys, reqsCount, reqsBytes, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.add_zero] at n1 n2 n3
  have hR1 := c5 (oReq K) (by rw [hd4]; simp)
  have hR2 := c5 (oReq ctxSize) (by rw [hd4]; simp)
  have hR3 := c5 ⟨16 * nc, decide (p.cap ≠ 0)⟩ (by rw [hd4]; simp)
  simp only [oReq] at hR1 hR2 hR3
  have e4 : (if decide (p.cap ≠ 0) = true then 4 else 0) = (if p.cap = 0 then 0 else 4) := by
    by_cases h : p.cap = 0 <;> simp [h]
  rw [e4] at n2
  refine ⟨by omega, by omega, by omega, ⟨c4, by simpa [ctxSize] using hR1, by simpa [ctxSize] using hR2, hR3⟩,
    by rw [hG]; simp⟩

theorem gr_errS_not {x : BitVec 64} (h : ErrStatic x) : ¬ HeapStatic x ∧ ¬ InErrno x := by
  unfold HeapStatic ErrStatic InErrno InRange mallocCtxAddr
    mallocLockAddr mallocReplacedAddr bsslThreadLocalAddr muslTsdAddr tdTsdAddr tdTsdUsedAddr errnoAddr at *
  simp only [BitVec.toNat_ofNat] at h ⊢
  omega

theorem gr_offS (j : Nat) (hj : j < 8) :
    Off (slotsAddr + BitVec.ofNat 64 j) (0x1011008#64 + BitVec.ofNat 64 16) 8 := by
  unfold Off slotsAddr
  have e : (0x1011008#64 + BitVec.ofNat 64 16 : BitVec 64).toNat = 0x1011018 := by decide
  rw [BitVec.toNat_sub, e, toNat_add_ofNat _ _ (by simp; omega)]
  simp only [BitVec.toNat_ofNat]
  omega

/-- After `realloc` (`0x1001b14`): the dead `cbz`, the two stores, and `GAt`. -/
theorem gr_post {prog : Program} (hH : HeapOk_v2 prog H) (hE : ErrOk prog H E) (hC : CtxOk prog H E C)
    {s : Bool → State} (he : TokEntry H E C env p s) (htl : TokLike St)
    {kind : Nat} {a : Aead} {K T : Nat} {dir : Bool} {Y Z : Bool → State}
    (hY : PAt p s Y kind a K T dir)
    (hu : ∀ i, i < p.slots.length → p.slots[i]? ≠ some none)
    (hZ : CallInv p s Z (MainLocals p))
    (ag : Agree [0#5, 8#5, 9#5, 23#5, 24#5] Y Z)
    (h24 : ∀ b, (Z b).regs.read 24#5 = BitVec.ofNat 64 p.slots.length)
    (l70 : ∀ b, (Z b).mem.read64 (p.sp + 0x70#64) = BitVec.ofNat 64 p.i)
    (l60 : ∀ b, (Z b).mem.read32 (p.sp + 0x60#64) = if dir then 1#32 else 0#32)
    (l78 : ∀ b, readLe (Z b).mem (p.sp + 0x78#64) 8 = p.args.length + 1)
    (heq : p.slots.length = p.cap)
    {Tc : Bool → State} {nc : Nat} (hnc : nc = if p.cap = 0 then 4 else 2 * p.cap)
    (hT : GrT p Z Tc nc)
    {Lr : Live} (hLr : ∀ e, e ∈ Lr ↔ e ∈ p.L ∧ p.tableBlock ≠ some e) (hLrN : Lr.Nodup)
    {U : Bool → State} (hXU : XI (drvSec p false) U)
    (hpcU : ∀ b, (U b).pc = BitVec.ofNat 64 (0x1001000 + 0xb14))
    (hpost : ∀ b, HeapCallPost env p.L p.stackLo (InRange p.tab (16 * p.cap))
      (InRange p.tab (16 * p.cap)) (Tc b) (U b))
    (hfresh : ∀ b, FreshBlock env.others Lr (U b).mem ((U b).regs.read 0) (16 * nc))
    (hcopy : ∀ b, ∀ j < 16 * p.cap,
      (U b).mem.read8 ((U b).regs.read 0 + BitVec.ofNat 64 j) = (Tc b).mem.read8 (p.tab + BitVec.ofNat 64 j))
    (hinv : ∀ b, H env (Lr ++ [((U b).regs.read 0, 16 * nc)]) p.R
      (p.b - mallocPhysCost (16 * nc) + (p.tableBlock.map fun e => mallocPhysCost e.2).getD 0)
      (p.n - mapCountCost (16 * nc) + (p.tableBlock.map fun e => mapCountCost e.2).getD 0)
      (p.t - mapByteCost (16 * nc) + (p.tableBlock.map fun e => mapByteCost e.2).getD 0) (U b))
    (hek : ∀ b, EnvKept (Tc b) (U b))
    (hx0 : (U false).regs.read 0#5 = (U true).regs.read 0#5)
    (hg : ∀ (U0 V : Bool → State) (L1 : Live) (b1 n1 t1 : Nat) (tab1 : BitVec 64) (cap1 : Nat),
      GAt H E C env p s U0 V kind a K T dir L1 b1 n1 t1 tab1 cap1 → TReach k St V Q) :
    TReach k St U Q := by
  let tab1 := (U false).regs.read 0#5
  have hU0 : ∀ b, (U b).regs.read 0#5 = tab1 := fun b => by
    cases b
    · rfl
    · exact hx0.symm
  have hfr : ∀ b, FreshBlock env.others Lr (U b).mem tab1 (16 * nc) := fun b => by
    have := hfresh b
    rw [show (U b).regs.read 0 = tab1 from hU0 b] at this
    exact this
  have hnc0 : nc ≠ 0 := by rw [hnc]; split <;> omega
  have hlt : p.slots.length < nc := by rw [hnc]; split <;> omega
  have pU : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (U false).regs.read i = (U true).regs.read i :=
    fun i hi => hXU.low.1 i (by simpa [drvSec] using hi)
  have pub : ∀ (R : Bool → RegFile), (∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R false).read i = (R true).read i) →
      ∀ i : BitVec 5, ¬ (drvSec p false).regs i → (R false).read i = (R true).read i :=
    fun R hR i hi => hR i (by simpa [drvSec] using hi)
  have hab := fun b => (hpost b).1
  have csU : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (U b).regs.read i = (Tc b).regs.read i :=
    fun b i h1 h2 => (hab b).2.2.2.1 i h1 h2
  have x23U : ∀ b, (U b).regs.read 23#5 = BitVec.ofNat 64 nc := fun b =>
    (csU b 23#5 (by decide) (by decide)).trans (hT.x23 b)
  have regZ : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 23#5 →
      (U b).regs.read i = (Z b).regs.read i := fun b i h1 h2 h3 =>
    (csU b i h1 h2).trans (hT.cs b i h1 h2 h3)
  have hspU : ∀ b, (U b).sp = p.sp := fun b => (hab b).2.2.1.trans (hT.sp b)
  -- cbz x0 (not taken: a fresh block is not null)
  refine xstepR' htl 0xb14 (.cbz .W64 false (.gpr 0#5) 0xe60#64) (fun b => (U b).regs)
    (BitVec.ofNat 64 (0x1001000 + (0xb14 + 4))) rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (by decide) hXU hpcU
    (fun b => by
      rw [exec_cbz64 _ _ _ rfl, if_neg (by rw [hU0 b]; exact (hfr false).1), hpcU b, pc_add4 _ 0xb14 rfl])
    (fun i hi => hXU.low.1 i hi) ?_
  intro h1
  -- adrp x8, 0x1011000
  let R1 : Bool → RegFile := fun b => (U b).regs.write 8#5 0x1011000#64
  have pR1 := pubw_any (R := fun b => (U b).regs) pU 8#5 0x1011000#64
  refine xstepR' htl 0xb18 (.adr true (.gpr 8#5) 0x10000#64) R1
    (BitVec.ofNat 64 (0x1001000 + (0xb18 + 4))) rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (by decide) h1 (fun _ => rfl)
    (fun b => by
      rw [exec_adrp _ _ _ 0x1011000#64 rfl (by
        show (BitVec.ofNat 64 (0x1001000 + (0xb14 + 4)) &&& 0xfffffffffffff000#64) + 0x10000#64 = _
        decide)]; rfl) (pub R1 pR1) ?_
  intro h2
  -- str x0, [x8, #8]
  let G1 : BitVec 64 := 0x1011008#64 + BitVec.ofNat 64 0
  let G3 : BitVec 64 := 0x1011008#64 + BitVec.ofNat 64 16
  have hs1 : ∀ b, StoreOk (U b).mem G1 8 := fun b => gr_storeOk (hXU.envok b) 0 (by omega)
  refine xstepStr htl 0xb1c .X64 (.gpr 0#5) (.Offset (.gpr 8#5) 0x8#64) G1 (fun _ => tab1) rfl
    (by decide) (by decide) (by decide) h2 (fun _ => rfl)
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((8#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      show ((R1 b).read 8#5 + _, _) = _
      simp only [R1]; rw [rws]; rfl)
    (fun b => (hs1 b).1)
    (fun b => by
      simp only [CpuState.readReg64, show ((0#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      show (R1 b).read 0#5 = _
      simp only [R1]; rw [rwn _ _ (by decide), hU0 b]) ?_
  have h3 := xi_store64 h2 G1 (fun _ => tab1) (BitVec.ofNat 64 (0x1001000 + 0xb1c) + 4#64)
    (fun b => hs1 b) (Or.inl rfl)
  -- adrp x8, 0x1011000
  let R2 : Bool → RegFile := fun b => (R1 b).write 8#5 0x1011000#64
  have pR2 := pubw_any (R := R1) pR1 8#5 0x1011000#64
  refine xstepR' htl 0xb20 (.adr true (.gpr 8#5) 0x10000#64) R2
    (BitVec.ofNat 64 (0x1001000 + (0xb20 + 4))) rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (by decide) h3 (fun _ => pc_add4 _ 0xb1c rfl)
    (fun b => by
      rw [exec_adrp _ _ _ 0x1011000#64 rfl (by
        show (BitVec.ofNat 64 (0x1001000 + 0xb1c) + 4#64 &&& 0xfffffffffffff000#64) + 0x10000#64 = _
        decide)]; rfl) (pub R2 pR2) ?_
  intro h4
  -- str x23, [x8, #0x18]
  refine xstepStr htl 0xb24 .X64 (.gpr 23#5) (.Offset (.gpr 8#5) 0x18#64) G3
    (fun _ => BitVec.ofNat 64 nc) rfl (by decide) (by decide) (by decide) h4 (fun _ => rfl)
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((8#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      show ((R2 b).read 8#5 + _, _) = _
      simp only [R2]; rw [rws]; rfl)
    (fun b => (gr_storeOk (h4.envok b) 16 (by omega)).1)
    (fun b => by
      simp only [CpuState.readReg64, show ((23#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      show (R2 b).read 23#5 = _
      simp only [R2, R1]; rw [rwn _ _ (by decide), rwn _ _ (by decide), x23U b]) ?_
  let Fm : Bool → Memory := fun b => ((U b).mem.write64 G1 tab1).write64 G3 (BitVec.ofNat 64 nc)
  let F : Bool → State := fun b =>
    { U b with regs := R2 b, pc := BitVec.ofNat 64 (0x1001000 + 0xb28), mem := Fm b }
  refine TReach.congr (S' := F) (fun b => by dsimp only; rw [pc_add4 _ 0xb24 rfl]; rfl) ?_
  have hXF : XI (drvSec p false) F :=
    xi_store64 h4 G3 (fun _ => BitVec.ofNat 64 nc) (BitVec.ofNat 64 (0x1001000 + 0xb28))
      (fun b => gr_storeOk (h4.envok b) 16 (by omega)) (Or.inl rfl)
  -- facts at `Z`
  have hda := tokEntry_drvAt he
  have hdZ := drvMem_ml hH hE he hZ
  have dB : DrvBlocks p := (hdZ false).2.2.2.2.1
  have hl := fun b => hH.live env p.L p.R p.b p.n p.t (Z b) (hdZ b).2.2.1
  have h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h48⟩ := hdZ false
    exact h48
  have hreg : ∀ x, MainFrame p x ∨ DrvScratch p x → env.others x := fun x hx => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, dReg, -⟩ := hdZ false
    exact (dReg x hx).1
  have liveOff : ∀ x, InLive p.L x → ¬ env.others x ∧ ¬ InImage x := fun x ⟨e, he, hx⟩ =>
    (((hl false).2 e he).2 x hx).2
  have tabR : ∀ x, InRange p.tab (16 * p.cap) x → InLive p.L x := fun x hx => by
    have hc : p.cap ≠ 0 := by intro h0; unfold InRange at hx; rw [h0] at hx; omega
    exact ⟨_, (dB.2.2.2.1 (p.tab, 16 * p.cap) (by simp [DrvArgs.tableBlock, hc])).1, hx⟩
  have notExt : ∀ e ∈ p.L, p.tableBlock ≠ some e → ∀ x, InRange e.1 e.2 x →
      ¬ InRange p.tab (16 * p.cap) x := fun e he hne x hx ht => by
    have hc : p.cap ≠ 0 := by intro h0; unfold InRange at ht; rw [h0] at ht; omega
    have hT' := (dB.2.2.2.1 (p.tab, 16 * p.cap) (by simp [DrvArgs.tableBlock, hc])).1
    have hne' : e ≠ (p.tab, 16 * p.cap) := fun h => hne (by simp [DrvArgs.tableBlock, hc, h])
    exact live_disj (hl false).1 he hT' hne' x hx ht
  -- the call's footprint
  have hcfp : ∀ b x, HeapCallFp env p.L p.stackLo (Tc b) (InRange p.tab (16 * p.cap)) x →
      DrvFp env p x := fun b x hx => by
    rcases hx with ⟨-, h2, h3⟩ | h1 | h1 | h1 | h1
    · exact Or.inl ⟨h2, h3⟩
    · exact Or.inr (Or.inl h1)
    · refine Or.inr (Or.inr (Or.inl ?_))
      unfold DrvScratch; rw [← hT.sp b]; exact h1
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h1)))))
    · exact Or.inl (liveOff x (tabR x h1))
  have nHCL : ∀ b x, InLive p.L x → ¬ InRange p.tab (16 * p.cap) x →
      ¬ HeapCallFp env p.L p.stackLo (Tc b) (InRange p.tab (16 * p.cap)) x := fun b x hL hn hx => by
    have ho := liveOff x hL
    rcases hx with ⟨h1, -, -⟩ | h1 | h1 | h1 | h1
    · exact h1 hL
    · exact ho.2 (heapStatic_image h1)
    · rw [hT.sp b] at h1; exact ho.1 (hreg x (Or.inr h1))
    · exact ho.2 (errno_image h1)
    · exact hn h1
  have nHCO : ∀ b x, env.others x → ¬ DrvScratch p x →
      ¬ HeapCallFp env p.L p.stackLo (Tc b) (InRange p.tab (16 * p.cap)) x := fun b x ho hn hx => by
    rcases hx with ⟨-, h2, -⟩ | h1 | h1 | h1 | h1
    · exact h2 ho
    · exact env.others_offImage x ho (heapStatic_image h1)
    · rw [hT.sp b] at h1; exact hn h1
    · exact env.others_offImage x ho (errno_image h1)
    · exact (liveOff x (tabR x h1)).1 ho
  have nHCK : ∀ b x, InImage x → ¬ HeapStatic x → ¬ InErrno x →
      ¬ HeapCallFp env p.L p.stackLo (Tc b) (InRange p.tab (16 * p.cap)) x := fun b x hi hs he' hx => by
    rcases hx with ⟨-, -, h3⟩ | h1 | h1 | h1 | h1
    · exact h3 hi
    · exact hs h1
    · rw [hT.sp b] at h1; exact env.others_offImage x (hreg x (Or.inr h1)) hi
    · exact he' h1
    · exact (liveOff x (tabR x h1)).2 hi
  have hUZ : ∀ b x, ¬ HeapCallFp env p.L p.stackLo (Tc b) (InRange p.tab (16 * p.cap)) x →
      (U b).mem.perm x = (Z b).mem.perm x ∧ (U b).mem.vmMeta x = (Z b).mem.vmMeta x ∧
        (U b).mem.read8 x = (Z b).mem.read8 x := fun b x h => by
    have := (hpost b).2.1 x h
    rw [hT.mem b] at this
    exact this
  -- the two stores
  have hF8 : ∀ b x, ¬ DrvGlobals x → (Fm b).read8 x = (U b).mem.read8 x := fun b x h => by
    show Mem.read8 (Mem.write64 (Mem.write64 _ _ _) _ _) _ = _
    rw [read8_write64_off _ _ _ _ (gr_off h 16 (by omega)), read8_write64_off _ _ _ _ (gr_off h 0 (by omega))]
  have hFpv : ∀ b x, (Fm b).perm x = (U b).mem.perm x ∧ (Fm b).vmMeta x = (U b).mem.vmMeta x :=
    fun b x => by
      have w1 := write64_pv tab1 (hs1 b).1 x
      have rw3 : RwN ((U b).mem.write64 G1 tab1) G3 8 := fun i hi =>
        isRw_of_pv (write64_pv tab1 (hs1 b).1 _).1 (write64_pv tab1 (hs1 b).1 _).2
          ((gr_storeOk (hXU.envok b) 16 (by omega)).1 i hi)
      have w2 := write64_pv (m := (U b).mem.write64 G1 tab1) (BitVec.ofNat 64 nc) rw3 x
      exact ⟨w2.1.trans w1.1, w2.2.trans w1.2⟩
  have gImg : ∀ x, DrvGlobals x → InImage x := fun x hx => drvGlobals_image hx
  have hFZ : ∀ b x, ¬ DrvGlobals x →
      ¬ HeapCallFp env p.L p.stackLo (Tc b) (InRange p.tab (16 * p.cap)) x →
      (Fm b).perm x = (Z b).mem.perm x ∧ (Fm b).vmMeta x = (Z b).mem.vmMeta x ∧
        (Fm b).read8 x = (Z b).mem.read8 x := fun b x hg hc => by
    obtain ⟨u1, u2, u3⟩ := hUZ b x hc
    exact ⟨(hFpv b x).1.trans u1, (hFpv b x).2.trans u2, (hF8 b x hg).trans u3⟩
  have hMF : ∀ b x, MainFrame p x → (Fm b).read8 x = (Z b).mem.read8 x := fun b x hx => by
    have ho := hreg x (Or.inl hx)
    exact (hFZ b x (fun hg => env.others_offImage x ho (gImg x hg))
      (nHCO b x ho (mainFrame_not_scratch hx))).2.2
  -- the credits
  obtain ⟨cP, cC, cB, cR, hG⟩ := gr_need he hY.spec (lfp_full hu) heq hnc
  let L1 : Live := Lr ++ [(tab1, 16 * nc)]
  let b1 := p.b - mallocPhysCost (16 * nc) + (p.tableBlock.map fun e => mallocPhysCost e.2).getD 0
  let n1 := p.n - mapCountCost (16 * nc) + (p.tableBlock.map fun e => mapCountCost e.2).getD 0
  let t1 := p.t - mapByteCost (16 * nc) + (p.tableBlock.map fun e => mapByteCost e.2).getD 0
  obtain ⟨u1, u2, u3⟩ := gr_used (p := p) (L1 := L1) (b1 := b1) (n1 := n1) (t1 := t1) (tab1 := tab1) hnc0
  have hnew : (tab1, 16 * nc) ∉ Lr := fun h =>
    ((hfr false).2.2.2.2 tab1 ⟨Nat.le_refl _, by omega⟩).2.1 ⟨_, h, ⟨Nat.le_refl _, by show tab1.toNat < tab1.toNat + 16 * nc; omega⟩⟩
  have hn0 : ∀ i : BitVec 5, 20 ≤ i.toNat → i ≠ 23#5 → i ≠ 24#5 → i ∉ [0#5, 8#5, 9#5, 23#5, 24#5] :=
    fun i a1 a23 a24 => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, a23, a24⟩ <;> (subst e; simp at a1)
  refine hg Z F L1 b1 n1 t1 tab1 nc
    ⟨hXF, fun _ => rfl, fun b => hspU b, hdZ, fun b => ?_,
      fun b => ((hXF.good b).2.2).trans ((hda b).2.1).symm, fun b y hy c hc => ?_, fun b => ?_,
      fun b => ?_, gr_blocks dB hLr hLrN hnc0 hnew, List.mem_append_right _ (List.mem_singleton.2 rfl),
      fun b x hx => ?_, fun x hx hL => ?_, (hfr false).2.2.2.1, fun b x hx ht => ?_,
      fun b x hx => ?_, fun b x ho hn => ?_, fun b x hk => ?_, fun b => ?_,
      fun b => (hek b).1.trans (hT.tp b), fun b => ?_, fun b => ?_, hlt, fun b j hj o ho => ?_,
      lfp_full hu, Or.inr ⟨hG, hnc⟩, by omega, by omega, by omega, by omega, by omega, by omega,
      ⟨cR.1, cR.2.1, cR.2.2.1⟩,
      fun b i a1 a2 a23 a24 a26 a27 a28 => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_,
      fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_,
      hY.kle2, hY.dirk, hY.spec, hY.kle, hY.tle⟩
  · -- the token's frame
    obtain ⟨mf, tp, bs, en, sd, fds, sa, sas, sm, sp⟩ := (frame_of_ci hH hC he hZ b).1
    obtain ⟨-, -, -, pbs, pfs, -, psa, psas, psm, psp⟩ := hpost b
    have ho := hT.os b
    refine ⟨fun x hx => ?_, ((hek b).1.trans (hT.tp b)).trans tp, ?_, ?_, ?_, fun fd h0 h1 => ?_,
      ?_, ?_, ?_, ?_⟩
    · obtain ⟨m1, m2, m3⟩ := mf x hx
      obtain ⟨f1, f2, f3⟩ := hFZ b x (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
        (fun h => hx (hcfp b x h))
      exact ⟨f1.trans m1, f2.trans m2, f3.trans m3⟩
    · show (U b).os.brkStart = _; rw [pbs, ho]; exact bs
    · show (U b).os.fs.entries = _; rw [pfs, ho]; exact en
    · show (U b).os.fs.stdin = _; rw [pfs, ho]; exact sd
    · show (U b).os.fs.fds fd = _; rw [pfs, ho]; exact fds fd h0 h1
    · show (U b).os.sigActions = _; rw [psa, ho]; exact sa
    · show (U b).os.sigAltStack = _; rw [psas, ho]; exact sas
    · show (U b).os.sigMask = _; rw [psm, ho]; exact sm
    · show (U b).os.sigPending = _; rw [psp, ho]; exact sp
  · -- contexts
    have hc' := (frame_of_ci hH hC he hZ b).2 y hy c hc
    obtain ⟨-, hbL, -, -, hobj⟩ := slot_obj hH (hdZ b) hy
    refine hC.frame env y.q c (Z b) (F b) hc' fun x hx => ?_
    have hxL : InLive p.L x := ⟨_, hbL, (hobj x hx).1⟩
    have hnt : p.tableBlock ≠ some (ctxBlock y) := fun ht => by
      unfold DrvArgs.tableBlock at ht
      split at ht
      · cases ht
      · have := congrArg Prod.snd (Option.some.inj ht)
        simp only [ctxBlock, ctxSize] at this
        omega
    exact hFZ b x (fun hg => (liveOff x hxL).2 (gImg x hg))
      (nHCL b x hxL (notExt _ hbL hnt x (hobj x hx).1))
  · -- the allocator
    have hi := hinv b
    rw [show (U b).regs.read 0 = tab1 from hU0 b] at hi
    refine hH.frame env L1 p.R b1 n1 t1 (U b) (F b) hi
      ⟨fun x => hFpv b x, fun x _ _ hi' => hF8 b x (fun hg => ?_), rfl, rfl, rfl, rfl⟩
    obtain ⟨g1, g2, -, -⟩ := glob_not hg
    rcases hi' with h | h | h
    · exact h (gImg x hg)
    · exact g1 h
    · exact g2 h
  · -- the error queue
    refine hE.frame env p.O p.Q (Z b) (F b) (hdZ b).2.2.2.1 ⟨fun x hx => ?_, (hek b).1.trans (hT.tp b)⟩
    rcases hx with hs | ⟨e, he', hxe⟩
    · have hi := errStatic_image hs
      exact hFZ b x (fun hg => (glob_not hg).2.2.1 hs)
        (nHCK b x hi (gr_errS_not hs).1 (gr_errS_not hs).2)
    · have heL := dB.2.2.1 e he'
      have hL : InLive p.L x := ⟨e, heL, hxe⟩
      have hnt : p.tableBlock ≠ some e := fun ht => (dB.2.2.2.1 e (Option.mem_def.2 ht)).2 he'
      exact hFZ b x (fun hg => (liveOff x hL).2 (gImg x hg)) (nHCL b x hL (notExt e heL hnt x hxe))
  · -- the new table
    have f := (hfr b).2.2.2.2 x hx
    exact ⟨isRw_of_pv (hFpv b x).1 (hFpv b x).2 f.1, f.2.2.1, f.2.2.2⟩
  · obtain ⟨e, he', hxe⟩ := hL
    by_cases ht : p.tableBlock = some e
    · unfold DrvArgs.tableBlock at ht
      split at ht
      · cases ht
      · have := Option.some.inj ht
        subst this
        exact hxe
    · exact absurd ⟨e, (hLr e).2 ⟨he', ht⟩, hxe⟩ ((hfr false).2.2.2.2 x hx).2.1
  · exact (hFZ b x (fun hg => (liveOff x hx).2 (gImg x hg)) (nHCL b x hx ht)).2.2
  · have hp : (U b).mem.perm x = (Z b).mem.perm x ∧ (U b).mem.vmMeta x = (Z b).mem.vmMeta x := by
      rcases hx with h | h
      · have := (hpost b).2.2.1 x (Or.inl h); rw [hT.mem b] at this; exact this
      · have := (hek b).2.1 x h; rw [hT.mem b] at this; exact this
    exact ⟨(hFpv b x).1.trans hp.1, (hFpv b x).2.trans hp.2⟩
  · exact (hFZ b x (fun hg => env.others_offImage x ho (gImg x hg))
      (nHCO b x ho (fun h => hn (Or.inr h)))).2.2
  · exact (hFZ b x hk.2 (nHCK b x hk.1.1 hk.1.2.1 hk.1.2.2.2)).2.2
  · show (U b).os.fs = _; rw [(hpost b).2.2.2.2.1, hT.os b]
  · -- slots
    show readLe (Fm b) slotsAddr 8 = tab1.toNat
    have e1 : readLe (Fm b) slotsAddr 8 = readLe ((U b).mem.write64 G1 tab1) slotsAddr 8 :=
      readLe_congr fun j hj => by
        show Mem.read8 (Mem.write64 _ _ _) _ = _
        rw [read8_write64_off _ _ _ _ (gr_offS j hj)]
    rw [e1, ← readLe_read64, show slotsAddr = G1 by decide, read64_write64_same]
  · -- cap
    show readLe (Fm b) capAddr 8 = nc
    have hnc64 : nc < 2 ^ 64 := by
      have := (hfr false).2.2.2.1; omega
    rw [← readLe_read64, show capAddr = G3 by decide]
    show (Mem.read64 (Mem.write64 _ G3 _) G3).toNat = _
    rw [read64_write64_same, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnc64]
  · -- the copied entries
    have hj' : 16 * j + o < 16 * p.cap := by omega
    have ht48 := (hfr false).2.2.2.1
    have hin : InRange tab1 (16 * nc) (tab1 + BitVec.ofNat 64 (16 * j + o)) :=
      inRange_off _ _ _ (by omega) (by omega)
    show (Fm b).read8 _ = _
    rw [hF8 b _ (fun hg => ((hfr b).2.2.2.2 _ hin).2.2.2 (gImg _ hg))]
    have := hcopy b _ hj'
    rw [show (U b).regs.read 0 = tab1 from hU0 b, hT.mem b] at this
    exact this
  · show (R2 b).read i = _
    have n8 : i ≠ 8#5 := fun e => by subst e; simp at a1
    simp only [R2, R1]
    rw [rwn _ _ n8, rwn _ _ n8, regZ b i (by omega) a2 a23, ag b i (hn0 i a1 a23 a24)]
    exact hY.cs b i (by omega) a2 (fun e => by subst e; simp at a1) a23 a24 a26 a27 a28
  · show (R2 b).read 0#5 = tab1
    simp only [R2, R1]; rw [rwn _ _ (by decide), rwn _ _ (by decide), hU0 b]
  · show (R2 b).read 24#5 = _
    simp only [R2, R1]
    rw [rwn _ _ (by decide), rwn _ _ (by decide), regZ b 24#5 (by decide) (by decide) (by decide)]
    exact h24 b
  · show (R2 b).read 19#5 = _
    simp only [R2, R1]
    rw [rwn _ _ (by decide), rwn _ _ (by decide), regZ b 19#5 (by decide) (by decide) (by decide),
      ag b 19#5 (by decide)]
    exact hY.x19 b
  · show (R2 b).read 26#5 = _
    simp only [R2, R1]
    rw [rwn _ _ (by decide), rwn _ _ (by decide), regZ b 26#5 (by decide) (by decide) (by decide),
      ag b 26#5 (by decide)]
    exact hY.x26 b
  · show (R2 b).read 27#5 = _
    simp only [R2, R1]
    rw [rwn _ _ (by decide), rwn _ _ (by decide), regZ b 27#5 (by decide) (by decide) (by decide),
      ag b 27#5 (by decide)]
    exact hY.x27 b
  · show (R2 b).read 28#5 = _
    simp only [R2, R1]
    rw [rwn _ _ (by decide), rwn _ _ (by decide), regZ b 28#5 (by decide) (by decide) (by decide),
      ag b 28#5 (by decide)]
    exact hY.x28 b
  · show (Fm b).read64 _ = _
    rw [read64_congr (P := fun x => MainFrame p x) (hMF b) _ (fun i hi => ?_)]
    · exact l70 b
    · exact locals_frame h48 (ml_dw h48 0x70 8 (by decide) i hi)
  · show (Fm b).read32 _ = _
    rw [read32_congr (P := fun x => MainFrame p x) (hMF b) _ (fun i hi => ?_)]
    · exact l60 b
    · exact locals_frame h48 (ml_dw h48 0x60 4 (by decide) i hi)
  · show readLe (Fm b) _ 8 = _
    rw [← l78 b]
    exact readLe_congr fun i hi => hMF b _ (locals_frame h48 (ml_dw h48 0x78 8 (by decide) i hi))

/-- **The table's growth** (`0x1001afc`-`0x1001b24`, `realloc`), to `GAt`: `grow_path` of
`NewFull.lean`, with the families over the program actually run (`kernelProgram k`). -/
theorem grow_path' (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    (hC : CtxOk (kernelProgram k) H E C)
    {s : Bool → State} (he : TokEntry H E C env p s) (htl : TokLike St)
    {kind : Nat} {a : Aead} {K T : Nat} {dir : Bool} {Y Z : Bool → State}
    (hY : PAt p s Y kind a K T dir)
    (hu : ∀ i, i < p.slots.length → p.slots[i]? ≠ some none)
    (hZ : CallInv p s Z (MainLocals p))
    (hpc : ∀ b, (Z b).pc = BitVec.ofNat 64 (0x1001000 + 0xafc))
    (ag : Agree [0#5, 8#5, 9#5, 23#5, 24#5] Y Z)
    (h0 : ∀ b, (Z b).regs.read 0#5 = p.tab)
    (h24 : ∀ b, (Z b).regs.read 24#5 = BitVec.ofNat 64 p.slots.length)
    (l70 : ∀ b, (Z b).mem.read64 (p.sp + 0x70#64) = BitVec.ofNat 64 p.i)
    (l60 : ∀ b, (Z b).mem.read32 (p.sp + 0x60#64) = if dir then 1#32 else 0#32)
    (l78 : ∀ b, readLe (Z b).mem (p.sp + 0x78#64) 8 = p.args.length + 1)
    (heq : p.slots.length = p.cap)
    (hg : ∀ (U0 V : Bool → State) (L1 : Live) (b1 n1 t1 : Nat) (tab1 : BitVec 64) (cap1 : Nat),
      GAt H E C env p s U0 V kind a K T dir L1 b1 n1 t1 tab1 cap1 → TReach k St V Q) :
    TReach k St Z Q := by
  have hdZ := drvMem_ml hH hE he hZ
  have dB : DrvBlocks p := (hdZ false).2.2.2.2.1
  have hl := hH.live env p.L p.R p.b p.n p.t (Z false) (hdZ false).2.2.1
  have hreg : ∀ x, MainFrame p x ∨ DrvScratch p x → env.others x := fun x hx => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, dReg, -⟩ := hdZ false
    exact (dReg x hx).1
  have hC0 : p.cap = 0 → p.tab = 0#64 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, dC0, -⟩ := hdZ false
    exact dC0
  let n := p.slots.length
  let nc := if p.cap = 0 then 4 else 2 * p.cap
  have hnc : nc = if p.cap = 0 then 4 else 2 * p.cap := rfl
  have hn44 : p.cap ≤ 2 ^ 44 := by
    by_cases hc : p.cap = 0
    · omega
    · have := (hl.2 _ (dB.2.2.2.1 (p.tab, 16 * p.cap) (by simp [DrvArgs.tableBlock, hc])).1).1
      simp only at this
      omega
  have hnc46 : nc < 2 ^ 46 := by rw [hnc]; split <;> omega
  have hnc1 : 0 < nc := by rw [hnc]; split <;> omega
  have hcn : p.cap ≤ nc := by rw [hnc]; split <;> omega
  obtain ⟨cP, cC, cB, cR, hG⟩ := gr_need he hY.spec (lfp_full hu) heq hnc
  have pZ : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (Z false).regs.read i = (Z true).regs.read i :=
    fun i hi => hZ.low.1 i (by simpa [drvSec] using hi)
  have pub : ∀ (R : Bool → RegFile), (∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R false).read i = (R true).read i) →
      ∀ i : BitVec 5, ¬ (drvSec p false).regs i → (R false).read i = (R true).read i :=
    fun R hR i hi => hR i (by simpa [drvSec] using hi)
  -- lsl x8, x24, #1
  let R1 : Bool → RegFile := fun b => (Z b).regs.write 8#5 (BitVec.ofNat 64 (2 * n))
  have pR1 := pubw_any (R := fun b => (Z b).regs) pZ 8#5 (BitVec.ofNat 64 (2 * n))
  refine xstepR' htl 0xafc (.bitfield .W64 .UBFM (.gpr 8#5) (.gpr 24#5) 63 62) R1
    (BitVec.ofNat 64 (0x1001000 + (0xafc + 4))) rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (by decide) (xi_of_callInv hZ) hpc
    (fun b => by
      rw [gr_exec_lsl1 _ _ _ rfl rfl, hpc b, pc_add4 _ 0xafc rfl, h24 b, gr_shl1 _ (by omega)])
    (pub R1 pR1) ?_
  intro h1
  have e24 : ∀ b, (R1 b).read 24#5 = BitVec.ofNat 64 n := fun b => by
    simp only [R1]; rw [rwn _ _ (by decide)]; exact h24 b
  -- cmp x24, #0
  let ps : PState := cmp64 (BitVec.ofNat 64 n) ((0x000#12 : BitVec 12).zeroExtend 64)
  refine xstepR htl 0xb00 (.addSubImm .W64 .SUBS .xzr (.gpr 24#5) 0x000#12 false) R1 p.sp
    (BitVec.ofNat 64 (0x1001000 + (0xb00 + 4))) (fun _ => ps) rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (by decide) h1 (fun _ => rfl)
    (fun b => by
      rw [exec_cmpi _ _ _ rfl, pc_add4 _ 0xb00 rfl, ← hZ.sp b]
      dsimp only
      rw [e24 b])
    (pub R1 pR1) (fun h => absurd trivial h) ?_
  intro h2
  -- mov w9, #4
  let R3 : Bool → RegFile := fun b => (R1 b).write 9#5 ((0x0004#16 : BitVec 16).zeroExtend 64)
  have pR3 := pubw_any (R := R1) pR1 9#5 ((0x0004#16 : BitVec 16).zeroExtend 64)
  refine xstepR' htl 0xb04 (.moveWide .W32 .MOVZ (.gpr 9#5) 0x0004#16 0) R3
    (BitVec.ofNat 64 (0x1001000 + (0xb04 + 4))) rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (by decide) h2 (fun _ => rfl)
    (fun b => by rw [exec_movz32 _ _ _ rfl, pc_add4 _ 0xb04 rfl]) (pub R3 pR3) ?_
  intro h3
  -- csel x23, x9, x8, eq
  have ev : ∀ b, (if ConditionHolds .EQ ps = true then (R3 b).read 9#5 else (R3 b).read 8#5) =
      BitVec.ofNat 64 nc := fun b => by
    have hz : ConditionHolds .EQ ps = decide (BitVec.ofNat 64 n = (0x000#12 : BitVec 12).zeroExtend 64) :=
      cmp64_z _ _
    simp only [hz, decide_eq_true_eq]
    simp only [R3, R1]
    rw [rws, rwn _ _ (by decide), rws]
    by_cases hc : p.cap = 0
    · have hn : n = 0 := by omega
      rw [if_pos (by rw [hn]; rfl), hnc, if_pos hc]; rfl
    · have hn : n ≠ 0 := by omega
      rw [if_neg (by
        intro e
        have := congrArg BitVec.toNat e
        simp only [BitVec.toNat_ofNat] at this
        rw [Nat.mod_eq_of_lt (by omega)] at this
        exact hn (by simpa using this)), hnc, if_neg hc]
      congr 1
      show 2 * p.slots.length = 2 * p.cap
      rw [heq]
  let R4 : Bool → RegFile := fun b => (R3 b).write 23#5 (BitVec.ofNat 64 nc)
  have pR4 := pubw_any (R := R3) pR3 23#5 (BitVec.ofNat 64 nc)
  refine xstepR' htl 0xb08 (.condSelect .W64 .CSEL (.gpr 23#5) (.gpr 9#5) (.gpr 8#5) .EQ) R4
    (BitVec.ofNat 64 (0x1001000 + (0xb08 + 4))) rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (by decide) h3 (fun _ => rfl)
    (fun b => by
      rw [exec_csel _ _ _ _ _ rfl rfl rfl, pc_add4 _ 0xb08 rfl]
      dsimp only
      rw [ev b]) (pub R4 pR4) ?_
  intro h4
  -- lsl x1, x23, #4
  let R5 : Bool → RegFile := fun b => (R4 b).write 1#5 (BitVec.ofNat 64 (16 * nc))
  have pR5 := pubw_any (R := R4) pR4 1#5 (BitVec.ofNat 64 (16 * nc))
  refine xstepR' htl 0xb0c (.bitfield .W64 .UBFM (.gpr 1#5) (.gpr 23#5) 60 59) R5
    (BitVec.ofNat 64 (0x1001000 + (0xb0c + 4))) rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (by decide) h4 (fun _ => rfl)
    (fun b => by
      rw [exec_lsl4 _ _ _ rfl rfl, pc_add4 _ 0xb0c rfl]
      dsimp only
      simp only [R4]
      rw [rws, shl4' _ (by omega)]) (pub R5 pR5) ?_
  intro h5
  -- bl realloc
  let rB : BitVec 64 := BitVec.ofNat 64 (0x1001000 + 0xb10 + 4)
  refine bl_step htl 0xb10 0xb210#64 reallocAddr rfl (by decide) (by decide) (by decide) (by decide)
    h5.good (fun _ => rfl) ?_
  let T5 : Bool → State := fun b =>
    { Z b with regs := R5 b, sp := p.sp, pc := BitVec.ofNat 64 (0x1001000 + (0xb0c + 4)), pstate := ps }
  have hX6 : XI (drvSec p false) (fun b => blS rB reallocAddr (T5 b)) :=
    xi_regs' h5 (fun b => (R5 b).write 30#5 rB) reallocAddr (fun i hi => by
      simp only [rd_write]; split
      · rfl
      · exact pR5 i (by simpa [drvSec] using hi))
  have r0 : ∀ b, (blS rB reallocAddr (T5 b)).regs.read 0#5 = p.tab := fun b => by
    show ((R5 b).write 30#5 rB).read 0#5 = _
    simp only [R5, R4, R3, R1]
    rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide),
      rwn _ _ (by decide)]
    exact h0 b
  have r1 : ∀ b, (blS rB reallocAddr (T5 b)).regs.read 1#5 = BitVec.ofNat 64 (16 * nc) := fun b => by
    show ((R5 b).write 30#5 rB).read 1#5 = _
    simp only [R5]; rw [rwn _ _ (by decide), rws]
  have hGT : GrT p Z (fun b => blS rB reallocAddr (T5 b)) nc := by
    refine ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun b => ?_, fun b i i1 i2 i23 => ?_⟩
    · show ((R5 b).write 30#5 rB).read 23#5 = _
      simp only [R5, R4]; rw [rwn _ _ (by decide), rwn _ _ (by decide), rws]
    · show ((R5 b).write 30#5 rB).read i = _
      have n30 : i ≠ 30#5 := fun e => by subst e; simp at i2
      have n1 : i ≠ 1#5 := fun e => by subst e; simp at i1
      have n9 : i ≠ 9#5 := fun e => by subst e; simp at i1
      have n8 : i ≠ 8#5 := fun e => by subst e; simp at i1
      simp only [R5, R4, R3, R1]
      rw [rwn _ _ n30, rwn _ _ n1, rwn _ _ i23, rwn _ _ n9, rwn _ _ n8]
  have hal : ∀ b, (blS rB reallocAddr (T5 b)).sp.toNat % 16 = 0 := fun b => (stack_facts (hdZ b)).2.2.2
  have hinv : ∀ b, H env p.L p.R p.b p.n p.t (blS rB reallocAddr (T5 b)) := fun b =>
    hH.frame env _ _ _ _ _ (Z b) _ (hdZ b).2.2.1 ⟨fun x => ⟨rfl, rfl⟩, fun x _ _ _ => rfl, rfl, rfl, rfl, rfl⟩
  have hsecL : ∀ x, (drvSec p false).mem x → InLive p.L x ∨ env.others x := by
    rintro x (⟨y, hy, hq⟩ | hs)
    · obtain ⟨-, hbL, -, -, hobj⟩ := slot_obj hH (hdZ false) hy
      exact Or.inl ⟨_, hbL, (hobj x hq).1⟩
    · exact Or.inr (hreg x (Or.inr hs))
  have hstk : ∀ b, StackOk p.stackLo heapStackNeed (blS rB reallocAddr (T5 b)) := fun b => by
    obtain ⟨hs1, hs2, hs3, -⟩ := stack_facts (hdZ b)
    exact ⟨by show _ ≤ p.sp.toNat; simp only [heapStackNeed, drvStackNeed] at hs2 ⊢; omega, hs3,
      fun x hx => hs1 x hx⟩
  have hstko : ∀ b x, stackBelow p.stackLo (blS rB reallocAddr (T5 b)).sp x → env.others x :=
    fun b x hx => hreg x (Or.inr hx)
  have hstkS : ∀ x, stackBelow p.stackLo (blS rB reallocAddr (T5 false)).sp x → (drvSec p false).mem x :=
    fun x hx => Or.inr hx
  have hpcU : ∀ U : Bool → State, (∀ b, AbiReturn (blS rB reallocAddr (T5 b)) (U b)) →
      ∀ b, (U b).pc = BitVec.ofNat 64 (0x1001000 + 0xb14) := fun U hU b => by
    rw [(hU b).2.1]
    show ((R5 b).write 30#5 rB).read 30 = _
    exact rws _ _ _
  by_cases hc0 : p.cap = 0
  · -- `realloc(NULL, 64)`
    have htb : p.tableBlock = none := by simp [DrvArgs.tableBlock, hc0]
    have cC' := cC
    rw [if_pos hc0] at cC'
    refine gr_xrealloc_null hH htl env p.L p.R p.b p.n p.t (16 * nc) p.stackLo hX6 (afterClosed_drvSec p)
      (fun _ => rfl) hal rB (fun b => rws _ _ _) (by decide) (by decide)
      (fun b => by rw [r0 b]; exact hC0 hc0) r1 hinv hsecL hstk hstko hstkS
      ⟨by omega, cR.2.2.2, by omega, by omega, by omega⟩ ?_
    intro U hXU hpo hek hx0
    refine gr_post hH hE hC he htl hY hu hZ ag h24 l70 l60 l78 heq hnc hGT (Lr := p.L)
      (fun e => ⟨fun h => ⟨h, by rw [htb]; simp⟩, fun h => h.1⟩) dB.1 hXU
      (hpcU U fun b => (hpo b).1.1) (fun b => gr_post_mono (hpo b).1 (fun _ h => h.elim))
      (fun b => (hpo b).2.1) (fun b j hj => absurd hj (by rw [hc0]; omega))
      (fun b => by rw [htb]; exact (hpo b).2.2) (fun b => (hek b).1) hx0 hg
  · -- `realloc(tab, 16 * nc)` of the table block
    have htb : p.tableBlock = some (p.tab, 16 * p.cap) := by simp [DrvArgs.tableBlock, hc0]
    have tabL : (p.tab, 16 * p.cap) ∈ p.L := (dB.2.2.2.1 _ (Option.mem_def.2 htb)).1
    obtain ⟨idx, hidx⟩ := List.mem_iff_getElem?.1 tabL
    have hLr : ∀ e, e ∈ p.L.eraseIdx idx ↔ e ∈ p.L ∧ p.tableBlock ≠ some e := by
      intro e
      rw [htb]
      constructor
      · intro h
        refine ⟨List.mem_of_mem_eraseIdx h, fun ht => ?_⟩
        have he : e = (p.tab, 16 * p.cap) := (Option.some.inj ht).symm
        subst he
        obtain ⟨i, hi, hgi⟩ := List.mem_eraseIdx_iff_getElem?.1 h
        have hlt : i < p.L.length := by
          rcases Nat.lt_or_ge i p.L.length with hlt | hge
          · exact hlt
          · rw [List.getElem?_eq_none hge] at hgi
            cases hgi
        exact hi ((List.getElem?_inj hlt dB.1).1 (hgi.trans hidx.symm))
      · rintro ⟨hL, hne⟩
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hL
        refine List.mem_eraseIdx_iff_getElem?.2 ⟨i, fun e => hne ?_, hi⟩
        subst e
        rw [hidx] at hi
        rw [Option.some.inj hi]
    have hfree : ∀ x, InRange p.tab (16 * p.cap) x → ¬ (drvSec p false).mem x := by
      rintro x hx (⟨y, hy, hq⟩ | hs)
      · obtain ⟨-, hbL, -, -, hobj⟩ := slot_obj hH (hdZ false) hy
        have hne : ctxBlock y ≠ (p.tab, 16 * p.cap) := fun h => by
          have := congrArg Prod.snd h
          simp only [ctxBlock, ctxSize] at this
          omega
        exact live_disj hl.1 hbL tabL hne x (hobj x hq).1 hx
      · exact ((hl.2 _ tabL).2 x hx).2.1 (hreg x (Or.inr hs))
    have cC' := cC
    rw [if_neg hc0] at cC'
    refine gr_xrealloc hH htl env p.L p.R p.b p.n p.t (16 * nc) idx p.stackLo (p.tab, 16 * p.cap) hX6
      (afterClosed_drvSec p) (fun _ => rfl) hal rB (fun b => rws _ _ _) (by decide) (by decide)
      hidx r0 hfree r1 hinv hsecL hstk hstko hstkS
      ⟨by omega, cR.2.2.2, by omega, by omega, by omega⟩ ?_
    intro U hXU hpo hek hx0
    refine gr_post hH hE hC he htl hY hu hZ ag h24 l70 l60 l78 heq hnc hGT (Lr := p.L.eraseIdx idx)
      hLr (List.Nodup.sublist (List.eraseIdx_sublist _ _) dB.1) hXU
      (hpcU U fun b => (hpo b).1.1) (fun b => (hpo b).1)
      (fun b => (hpo b).2.1) (fun b j hj => (hpo b).2.2.1 j (Nat.lt_min.2 ⟨hj, by omega⟩))
      (fun b => by rw [htb]; exact (hpo b).2.2.2) (fun b => (hek b).1) hx0 hg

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

theorem pApp_ctxs : (pApp p p.L p.b p.n p.t p.tab p.cap).ctxs = p.ctxs := by
  show (p.slots ++ [none]).filterMap id = p.slots.filterMap id; exact ctxs_app_none _

theorem drvBlocks_app (h : DrvBlocks p) : DrvBlocks (pApp p p.L p.b p.n p.t p.tab p.cap) := by
  unfold DrvBlocks at h ⊢; rw [pApp_ctxs]; exact h

theorem used_app :
    drvUsedPhys (pApp p p.L p.b p.n p.t p.tab p.cap) = drvUsedPhys p ∧
    drvUsedCount (pApp p p.L p.b p.n p.t p.tab p.cap) = drvUsedCount p ∧
    drvUsedBytes (pApp p p.L p.b p.n p.t p.tab p.cap) = drvUsedBytes p := by
  refine ⟨?_, ?_, ?_⟩
  · unfold drvUsedPhys; rw [pApp_ctxs]; rfl
  · unfold drvUsedCount; rw [pApp_ctxs]; rfl
  · unfold drvUsedBytes; rw [pApp_ctxs]; rfl

/-- The credits when the table does not grow. -/
theorem need_nogrow {kind : Nat} {a : Aead} {K T : Nat} {dir : Bool} {s : Bool → State}
    (he : TokEntry H E C env p s) (hs : parseTok p.tok = some (.make (mkOf kind dir) a K T))
    (hG : tableGrowReqs p = []) :
    errIfFirst p errFirstPhys + mallocPhysCost (max K 1 + 8) + mallocPhysCost (ctxSize + 8) ≤ p.b ∧
    errIfFirst p errFirstCount + mapCountCost (max K 1 + 8) + mapCountCost (ctxSize + 8) ≤ p.n ∧
    errIfFirst p errFirstBytes + mapByteCost (max K 1 + 8) + mapByteCost (ctxSize + 8) ≤ p.t ∧
    (400 ≤ p.R ∧ max K 1 + 8 ≤ p.R ∧ ctxSize + 8 ≤ p.R) := by
  obtain ⟨n1, n2, n3, hd4⟩ := need_parts hs
  have hpre := he.2.2.2.2.1 false
  have c1 := hpre.2.1
  have c2 := hpre.2.2.1
  have c3 := hpre.2.2.2.1
  have c4 := hpre.2.2.2.2.1
  have c5 := hpre.2.2.2.2.2.1
  rw [hG] at n1 n2 n3 hd4
  simp only [reqsPhys, reqsCount, reqsBytes, List.map_nil, List.sum_nil, Nat.add_zero] at n1 n2 n3
  have hR1 := c5 (oReq K) (by rw [hd4]; simp)
  have hR2 := c5 (oReq ctxSize) (by rw [hd4]; simp)
  simp only [oReq] at hR1 hR2
  exact ⟨by omega, by omega, by omega, c4, by simpa [ctxSize] using hR1, by simpa [ctxSize] using hR2⟩

/-- From `0x1001aec` (no free slot) to `GAt`. -/
theorem full_path (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E) (hC : CtxOk (kernelProgram k) H E C)
    {s : Bool → State} (he : TokEntry H E C env p s) (htl : TokLike St)
    {kind : Nat} {a : Aead} {K T : Nat} {dir : Bool} {Y Z : Bool → State}
    (hY : PAt p s Y kind a K T dir)
    (hu : ∀ i, i < p.slots.length → p.slots[i]? ≠ some none)
    (hZ : CallInv p s Z (MainLocals p))
    (hpc : ∀ b, (Z b).pc = BitVec.ofNat 64 (0x1001000 + 0xaec))
    (ag : Agree [0#5, 8#5, 9#5, 23#5, 24#5] Y Z)
    (h0 : ∀ b, (Z b).regs.read 0#5 = p.tab)
    (h24 : ∀ b, (Z b).regs.read 24#5 = BitVec.ofNat 64 p.slots.length)
    (l70 : ∀ b, (Z b).mem.read64 (p.sp + 0x70#64) = BitVec.ofNat 64 p.i)
    (l60 : ∀ b, (Z b).mem.read32 (p.sp + 0x60#64) = if dir then 1#32 else 0#32)
    (l78 : ∀ b, readLe (Z b).mem (p.sp + 0x78#64) 8 = p.args.length + 1)
    (hg : ∀ (U0 V : Bool → State) (L1 : Live) (b1 n1 t1 : Nat) (tab1 : BitVec 64) (cap1 : Nat),
      GAt H E C env p s U0 V kind a K T dir L1 b1 n1 t1 tab1 cap1 → TReach k St V Q) :
    TReach k St Z Q := by
  have hda := tokEntry_drvAt he
  have pZ : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (Z false).regs.read i = (Z true).regs.read i :=
    fun i hi => hZ.low.1 i (by simpa [drvSec] using hi)
  -- adrp x8
  let R1 : Bool → RegFile := fun b => (Z b).regs.write 8#5 0x1011000#64
  have pR1 := pubw_any (R := fun b => (Z b).regs) pZ 8#5 0x1011000#64
  refine cstep htl 0xaec (.adr true (.gpr 8#5) 0x10000#64) R1
    (BitVec.ofNat 64 (0x1001000 + (0xaec + 4))) (fun b => (Z b).pstate) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) hZ hpc
    (fun b => by
      rw [exec_adrp _ _ _ 0x1011000#64 rfl (by rw [hpc b]; decide), hpc b, pc_add4 _ 0xaec rfl]) pR1 ?_
  intro h1
  have hd1 := drvMem_ml hH hE he h1
  have hcf := fun b => cap_facts (hd1 b)
  have hcap64 := (hcf false).2.2.2
  -- ldr x8, [x8, #0x18]
  refine cldr' htl 0xaf0 .W64 .X64 8#5 (.Offset (.gpr 8#5) 0x18#64) (0x1011000#64 + 0x18#64)
    (BitVec.ofNat 64 p.cap) rfl (by decide) (by decide) rfl (by decide) h1 (fun _ => rfl)
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((8#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      show ((R1 b).read 8#5 + _, _) = _
      simp only [R1]; rw [rws])
    (fun b => (hcf b).2.1)
    (fun b => by simp only [ldVal, Mem.readSized]; exact (hcf b).1) ?_
  intro h2
  let R2 : Bool → RegFile := fun b => (R1 b).write 8#5 (BitVec.ofNat 64 p.cap)
  have pR2 := pubw_any (R := R1) pR1 8#5 (BitVec.ofNat 64 p.cap)
  have e24 : ∀ b, (R2 b).read 24#5 = BitVec.ofNat 64 p.slots.length := fun b => by
    simp only [R2, R1]; rw [rwn _ _ (by decide), rwn _ _ (by decide)]; exact h24 b
  -- cmp x24, x8
  let ps : PState := cmp64 (BitVec.ofNat 64 p.slots.length) (BitVec.ofNat 64 p.cap)
  refine cstep htl 0xaf4 (.addSubShift .W64 .SUBS .xzr (.gpr 24#5) (.gpr 8#5) .LSL 0) R2
    (BitVec.ofNat 64 (0x1001000 + 0xaf8)) (fun _ => ps) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) h2 (fun _ => rfl)
    (fun b => by
      rw [exec_cmpx _ _ _ rfl rfl]
      dsimp only [R1]
      rw [rwn _ _ (show (24#5 : BitVec 5) ≠ 8#5 by decide), rwn _ _ (show (24#5 : BitVec 5) ≠ 8#5 by decide),
        rws, h24 b]; rfl) pR2 ?_
  intro h3
  have hdZ := drvMem_ml hH hE he hZ
  obtain ⟨-, -, -, -, dB, -, -, -, -, -, -, dLe, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hdZ false
  have ag3 : ∀ b (r : BitVec 5), r ≠ 8#5 → (R2 b).read r = (Z b).regs.read r := fun b r hr => by
    simp only [R2, R1]; rw [rwn _ _ hr, rwn _ _ hr]
  by_cases hne : p.slots.length = p.cap
  · -- b.ne not taken: grow
    refine cstep htl 0xaf8 (.bCond .NE 0x30#64) R2 (BitVec.ofNat 64 (0x1001000 + (0xaf8 + 4)))
      (fun _ => ps) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h3 (fun _ => rfl)
      (fun b => by
        rw [exec_bcond]; dsimp only
        rw [cond_ne, hne, if_neg (by simp)]; rfl) pR2 ?_
    intro h4
    refine grow_path' hH hE hC he htl hY hu h4 (fun _ => rfl) (fun b r hr => ?_)
      (fun b => by show (R2 b).read 0#5 = _; rw [ag3 b _ (by decide)]; exact h0 b) e24 l70 l60 l78 hne hg
    have n8 : r ≠ 8#5 := fun e => hr (by simp [e])
    show (R2 b).read r = _
    rw [ag3 b r n8]; exact ag b r hr
  · -- b.ne taken: append
    have hlt : p.slots.length < p.cap := Nat.lt_of_le_of_ne dLe hne
    refine cstep htl 0xaf8 (.bCond .NE 0x30#64) R2 (BitVec.ofNat 64 (0x1001000 + 0xb28))
      (fun _ => ps) rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h3 (fun _ => rfl)
      (fun b => by
        rw [exec_bcond]; dsimp only
        rw [cond_ne, if_pos (by simpa using ofNat_ne_of_lt (a := p.slots.length) hlt hcap64)]; rfl) pR2 ?_
    intro h4
    let W : Bool → State := fun b =>
      { Z b with regs := R2 b, pc := BitVec.ofNat 64 (0x1001000 + 0xb28), pstate := ps }
    have hW : CallInv p s W (MainLocals p) := h4
    have hdW := drvMem_ml hH hE he hW
    have hcap0 : p.cap ≠ 0 := by omega
    have tabL : (p.tab, 16 * p.cap) ∈ p.L :=
      (dB.2.2.2.1 (p.tab, 16 * p.cap) (by simp [DrvArgs.tableBlock, hcap0])).1
    have hlive := fun b => hH.live env p.L p.R p.b p.n p.t (W b) (hdW b).2.2.1
    have hG : tableGrowReqs p = [] := by
      unfold tableGrowReqs; rw [if_neg (fun hh => hne hh.2.2)]
    obtain ⟨r1, r2, r3, rR⟩ := need_nogrow he hY.spec hG
    obtain ⟨u1, u2, u3⟩ := used_app (p := p)
    refine hg W W p.L p.b p.n p.t p.tab p.cap
      ⟨xi_of_callInv hW, fun _ => rfl, hW.sp, hdW, fun b => (frame_of_ci hH hC he hW b).1,
        fun b => ((hW.good b).2.2).trans ((hda b).2.1).symm, fun b => (frame_of_ci hH hC he hW b).2,
        fun b => (hdW b).2.2.1, fun b => (hdW b).2.2.2.1, drvBlocks_app dB, tabL,
        fun b x hx => ((hlive b).2 _ tabL).2 x hx, fun x hx _ => hx, ((hlive false).2 _ tabL).1,
        fun _ _ _ _ => rfl, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ => rfl, fun _ _ _ => rfl,
        fun _ => rfl, fun _ => rfl, fun b => (hdW b).2.2.2.2.2.2.2.2.1,
        fun b => (hdW b).2.2.2.2.2.2.2.2.2.2.1, hlt, fun _ _ _ _ _ => rfl, lfp_full hu, Or.inl rfl,
        by rw [u1]; exact Nat.le_refl _, by rw [u2]; exact Nat.le_refl _,
        by rw [u3]; exact Nat.le_refl _, r1, r2, r3, rR,
        fun b i a1 a2 a23 a24 a26 a27 a28 => ?_, ?_, ?_, ?_, ?_, ?_, ?_, l70, l60, l78,
        hY.kle2, hY.dirk, hY.spec, hY.kle, hY.tle⟩
    · have n0 : i ∉ [0#5, 8#5, 9#5, 23#5, 24#5] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, a23, a24⟩ <;> (subst e; simp at a1)
      show (R2 b).read i = _
      rw [ag3 b i (fun e => by subst e; simp at a1), ag b i n0]
      exact hY.cs b i (by omega) a2 (fun e => by subst e; simp at a1) a23 a24 a26 a27 a28
    · intro b; show (R2 b).read 0#5 = _; rw [ag3 b _ (by decide)]; exact h0 b
    · exact e24
    · intro b; show (R2 b).read 19#5 = _; rw [ag3 b _ (by decide), ag b 19#5 (by decide)]; exact hY.x19 b
    · intro b; show (R2 b).read 26#5 = _; rw [ag3 b _ (by decide), ag b 26#5 (by decide)]; exact hY.x26 b
    · intro b; show (R2 b).read 27#5 = _; rw [ag3 b _ (by decide), ag b 27#5 (by decide)]; exact hY.x27 b
    · intro b; show (R2 b).read 28#5 = _; rw [ag3 b _ (by decide), ag b 28#5 (by decide)]; exact hY.x28 b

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

theorem new_slot (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E) (hC : CtxOk (kernelProgram k) H E C)
    {s : Bool → State} (he : TokEntry H E C env p s) (htl : TokLike St)
    {kind : Nat} {a : Aead} {K T : Nat} {dir : Bool} {Y : Bool → State}
    (hY : PAt p s Y kind a K T dir)
    (h : ∀ (W : Bool → State) (p1 : DrvArgs), SAt H E C env p s W kind a K T dir p1 → TReach k St W Q) :
    TReach k St Y Q :=
  slot_pre hH hE he htl hY
    (fun j Z hj hf hu hZ hpc ag h23 l70 l60 l78 =>
      b40 hH hE hC he htl (found_bat hH hE hC he hY j Z hj hf hu hZ hpc ag h23 l70 l60 l78)
        (fun W' hS => h W' p hS))
    (fun Z hu hZ hpc ag h0 _ h24 l70 l60 l78 =>
      full_path hH hE hC he htl hY hu hZ hpc ag h0 h24 l70 l60 l78
        (fun _ _ _ _ _ _ _ _ hV => app_tail hH hE hC htl hV
          (fun W hW => b40 hH hE hC he htl hW (fun W' hS => h W' _ hS))))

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

/-- After `secret` returned the key block `u` (`max K 1` bytes, its first `K` the next `K` bytes of
standard input), relative to the state `W` at `bl secret`. -/
structure KAt (H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (env : HeapEnv) (p : DrvArgs) (s W Z : Bool → State) (K : Nat) (p1 : DrvArgs) (u : BitVec 64) :
    Prop where
  xi : XI (addMem (drvSec p false) (InRange u K)) Z
  pc : ∀ b, (Z b).pc = 0x1001b58#64
  sp : ∀ b, (Z b).sp = p.sp
  x0 : ∀ b, (Z b).regs.read 0#5 = u
  keep : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (Z b).regs.read i = (W b).regs.read i
  inv : ∀ b, H env (p1.L ++ [(u - 8#64, max K 1 + 8)]) p1.R (p1.b - mallocPhysCost (max K 1 + 8))
    (p1.n - mapCountCost (max K 1 + 8)) (p1.t - mapByteCost (max K 1 + 8)) (Z b)
  fresh : ∀ b, FreshBlock env.others p1.L (Z b).mem (u - 8#64) (max K 1 + 8)
  pre : ∀ b, readLe (Z b).mem (u - 8#64) 8 = max K 1
  bytes : ∀ b, readBytes (Z b).mem u K = ((s b).os.fs.stdin.drop p.pos).take K
  stdin : ∀ b, (Z b).os.fs.stdin = (W b).os.fs.stdin
  entries : ∀ b, (Z b).os.fs.entries = (W b).os.fs.entries
  fds : ∀ b fd, fd ≠ 0#64 → (Z b).os.fs.fds fd = (W b).os.fs.fds fd
  fd0 : ∀ b, ∃ e, (W b).os.fs.fds 0#64 = some e ∧ (Z b).os.fs.fds 0#64 = some { e with offset := p.pos + K }
  osk : ∀ b, (Z b).os.brkStart = (W b).os.brkStart ∧ (Z b).os.trace = (W b).os.trace ∧
    (Z b).os.sigActions = (W b).os.sigActions ∧ (Z b).os.sigAltStack = (W b).os.sigAltStack ∧
    (Z b).os.sigMask = (W b).os.sigMask ∧ (Z b).os.sigPending = (W b).os.sigPending
  mf : ∀ b, MemFrame (HeapCallFp env p1.L p.stackLo (W b) (fun _ => False)) (W b) (Z b)
  pk : ∀ b, PermKept (fun a => env.others a ∨ InLive p1.L a) (W b) (Z b)
  ek : ∀ b, EnvKept (W b) (Z b)
  pk2 : K ≤ max K 1

theorem secReq_K {K : Nat} (hK : K < 2 ^ 64) : (secReq (BitVec.ofNat 64 K) 0#64).toNat = max K 1 := by
  unfold secReq secMax
  have e : (BitVec.ofNat 64 K).toNat = K := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hK]
  have z : (0#64 : BitVec 64).toNat = 0 := rfl
  rw [z, e]
  by_cases h0 : 0 < K
  · rw [if_pos h0, e]
    by_cases h1 : 1 < K
    · rw [if_pos h1, e]; omega
    · rw [if_neg h1]; show 1 = max K 1; omega
  · rw [if_neg h0, z, if_neg (by omega)]; show 1 = _; omega

theorem drvSec_mem_live {prog : Program} (hH : HeapOk_v2 prog H) {p1 : DrvArgs} {u : State}
    (hd : DrvMem H E env p1 u) (hc : p1.ctxs = p.ctxs) (hsp : p1.sp = p.sp) (hlo : p1.stackLo = p.stackLo)
    {a : BitVec 64} (ha : (drvSec p false).mem a) :
    (InLive p1.L a ∧ ¬ InImage a ∧ ¬ env.others a) ∨ (env.others a ∧ DrvScratch p a ∧ IsRw u.mem a) := by
  obtain ⟨-, -, dH, -, dB, -, -, -, -, -, -, -, -, -, -, -, -, -, -, dReg, -⟩ := hd
  have hl := hH.live env p1.L p1.R p1.b p1.n p1.t u dH
  rcases ha with ⟨x, hx, hq⟩ | hs
  · rw [← hc] at hx
    have hL := (dB.2.2.2.2.1 x hx).1
    have hb := (hl.2 _ hL).1
    have hin := (ctxObj_block hb hq).1
    have hoff := (hl.2 _ hL).2 a hin
    exact Or.inl ⟨⟨_, hL, hin⟩, hoff.2.2, hoff.2.1⟩
  · have hs' : DrvScratch p1 a := by unfold DrvScratch at *; rw [hsp, hlo]; exact hs
    exact Or.inr ⟨(dReg a (Or.inr hs')).1, hs, (dReg a (Or.inr hs')).2⟩

/-- `bl secret`: from `SAt` to `KAt`, or the process ends (short standard input). -/
theorem sec_call {prog : Program} (hH : HeapOk_v2 (kernelProgram k) H) (hO : OsslOk (kernelProgram k) H)
    (hio : IoOk (kernelProgram k)) (hex : ExitOk (kernelProgram k))
    {s : Bool → State} (he : TokEntry H E C env p s)
    {kind : Nat} {a : Aead} {K T : Nat} {dir : Bool} {p1 : DrvArgs} {W : Bool → State}
    (hW : SAt H E C env p s W kind a K T dir p1)
    (h : ∀ (u : BitVec 64) (Z : Bool → State), KAt H env p s W Z K p1 u →
      TReach k (fun b => TokStop (s b)) Z (Q810D.TokGoalX H E C env p s)) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  have hK64 : K < 2 ^ 64 := by have := hW.kle; unfold maxLen at this; omega
  have hcx := ctxs_eq (p := p) hW.e_slots
  let r : BitVec 64 := BitVec.ofNat 64 (0x1001000 + 0xb54 + 4)
  refine bl_step htl 0xb54 0x1cd8#64 0x100382c#64 rfl (by decide) (by decide) (by decide) (by decide)
    hW.xi.good (fun b => hW.pc b) ?_
  have hX : XI (drvSec p false) (fun b => blS r 0x100382c#64 (W b)) :=
    xi_regs' hW.xi (fun b => (W b).regs.write 30#5 r) 0x100382c#64 (fun i hi => by
      rw [rd_write, rd_write]; split
      · rfl
      · exact hW.xi.low.1 i hi)
  have hd := hW.dm
  have hsp := hW.sp
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, dAl, dLo, dHi⟩ := hd false
  rw [hW.e_sp] at dAl dHi
  rw [hW.e_sp, hW.e_lo] at dLo
  have hrq := secReq_K hK64
  refine treach_secret hH hO hio hex htl (fun b u hu => Or.inr ?_) env p1.L p1.R p1.b p1.n p1.t
    p.stackLo (BitVec.ofNat 64 K) 0#64 p.pos hX (afterClosed_drvSec p) (fun _ => rfl)
    (fun b => by show ((W b).regs.write 30#5 r).read 0#5 = _; rw [rwn _ _ (by decide)]; exact hW.x0 b)
    (fun b => by show ((W b).regs.write 30#5 r).read 1#5 = _; rw [rwn _ _ (by decide)]; exact hW.x1 b)
    (by show ((W false).regs.write 30#5 r).read 30#5 = ((W true).regs.write 30#5 r).read 30#5
        rw [rws, rws])
    (by show (W false).sp.toNat % 16 = 0; rw [hsp]; exact dAl)
    (by show _ ≤ (W false).sp.toNat; rw [hsp]; simp only [osslStackNeed, heapStackNeed, drvStackNeed] at dLo ⊢; omega)
    (by show (W false).sp.toNat ≤ _; rw [hsp]; simp only [mainFrameSize] at dHi; omega)
    (fun b x hx => ?_) (fun x hx => Or.inr (by show stackBelow p.stackLo p.sp x; rw [← hsp false]; exact hx))
    (fun b => hH.frame env _ _ _ _ _ (W b) _ (hd b).2.2.1 ⟨fun x => ⟨rfl, rfl⟩, fun x _ _ _ => rfl, rfl, rfl, rfl, rfl⟩) (fun x hx => ?_) (fun b => (hd b).2.2.2.2.2.2.1) (fun x hx hs => ?_)
    ⟨by rw [hrq]; have := hW.kle; unfold maxLen at this; omega, by rw [hrq]; exact hW.r_R.2.1, by rw [hrq]; have := hW.r_phys; omega,
      by rw [hrq]; have := hW.r_count; omega, by rw [hrq]; have := hW.r_bytes; omega⟩
    (fun b => ?_) (fun x hx hs => ?_) (fun b => (hd b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (fun u Z hXZ hpost => ?_) (fun U hU hil hlow => ?_)
  · rcases hu with ⟨c, hc⟩ | ⟨c, hc⟩
    · exact Or.inl ⟨c, hc⟩
    · exact Or.inr ⟨c, hc⟩
  · -- the stack below `sp`
    have hx' : DrvScratch p1 x := by
      unfold DrvScratch; rw [hW.e_sp, hW.e_lo, ← hsp b]; exact hx
    have hr := (hd b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x (Or.inr hx')
    exact ⟨hr.2, env.others_offImage x hr.1, hr.1⟩
  · rcases drvSec_mem_live hH (hd false) hcx hW.e_sp hW.e_lo hx with h1 | h1
    · exact Or.inl h1.1
    · exact Or.inr h1.1
  · rcases drvSec_mem_live hH (hd false) hcx hW.e_sp hW.e_lo hs with h1 | h1
    · exact h1.2.1 (hooks_image hx)
    · exact env.others_offImage x h1.1 (hooks_image hx)
  · obtain ⟨e, h1, h2, h3, h4⟩ := (hd b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact ⟨e, h1, h2, h3, by rw [h4, hW.e_pos]⟩
  · rcases drvSec_mem_live hH (hd false) hcx hW.e_sp hW.e_lo hs with h1 | h1
    · exact h1.2.1 (exitBytes_image hx)
    · exact env.others_offImage x h1.1 (exitBytes_image hx)
  · -- returned
    have eK : (BitVec.ofNat 64 K).toNat = K := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hK64]
    rw [eK] at hXZ
    rw [hrq] at hpost
    refine h u Z ⟨hXZ, fun b => by rw [(hpost b).pc]; rfl, fun b => (hpost b).sp.trans (hsp b),
      fun b => (hpost b).x0, fun b i h1 h2 => ?_, fun b => (hpost b).inv, fun b => (hpost b).fresh,
      fun b => (hpost b).pre, fun b => ?_, fun b => (hpost b).stdin, fun b => (hpost b).entries,
      fun b => (hpost b).fds, fun b => ?_, fun b => (hpost b).osk, fun b => (hpost b).mf,
      fun b => (hpost b).pk, fun b => (hpost b).ek, by omega⟩
    · rw [(hpost b).keep i h1 (by omega)]
      show ((W b).regs.write 30#5 r).read i = _
      rw [rwn _ _ (fun e => by subst e; simp at h2)]
    · have := (hpost b).bytes
      rw [eK] at this
      rw [this]
      show (((W b).os.fs.stdin.drop p.pos).take K) = _
      rw [(hW.fr b).2.2.2.2.1]
    · obtain ⟨e, h1, h2⟩ := (hpost b).fd0
      exact ⟨e, h1, by rw [h2, eK]⟩
  · -- short standard input: the process ended
    have hnr : ∀ b, (U b).status ≠ .Running := fun b hr => by
      rcases hU b with ⟨c, hc⟩ | ⟨c, hc⟩ <;> rw [hr] at hc <;> cases hc
    refine ⟨hil false, hil true, p, ?_, fun hr => absurd hr (hnr false), fun hr => absurd hr (hnr true),
      fun b hr => absurd hr (hnr b)⟩
    unfold drvSecOut
    rw [if_neg (hnr false)]
    exact hlow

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

/-- The footprint from `bl secret` to `0x1001bf8`. -/
def AFp (env : HeapEnv) (p1 : DrvArgs) (ent : BitVec 64) (x : BitVec 64) : Prop :=
  (¬ InLive p1.L x ∧ ¬ env.others x ∧ ¬ InImage x) ∨ HeapStatic x ∨ DrvScratch p1 x ∨ InErrno x ∨
    ErrStatic x ∨ InLive p1.O x ∨ InRange ent 16 x

/-- The slot's entry. -/
def entOf (p p1 : DrvArgs) : BitVec 64 := p1.tab + BitVec.ofNat 64 (16 * lowestFreePub p.slots)

/-- The context block. -/
def ctxB (q : BitVec 64) : BitVec 64 × Nat := (q - 8#64, ctxSize + 8)

/-- The new slot. -/
def newX (q : BitVec 64) (kind : Nat) (a : Aead) (T : Nat) : SlotPub :=
  ⟨q, decide (kind = 0), a, effTagLen T, false⟩

/-- The parameter after the token. -/
def pFin (p p1 : DrvArgs) (K : Nat) (ok : Bool) (q : BitVec 64) (kind : Nat) (a : Aead) (T : Nat)
    (X N : Live) (Q2 : List (BitVec 32)) (b2 n2 t2 : Nat) : DrvArgs :=
  { p1 with L := p1.L ++ X, b := b2 + mallocPhysCost (max K 1 + 8), n := n2 + mapCountCost (max K 1 + 8), t := t2 + mapByteCost (max K 1 + 8), O := p1.O ++ N, Q := Q2, i := p.i + 1, pos := p.pos + K, slots := if ok then p1.slots.set (lowestFreePub p.slots) (some (newX q kind a T)) else p1.slots }

structure FAt (H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (E : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (C : HeapEnv → BitVec 64 → Ctx → State → Prop) (env : HeapEnv)
    (p : DrvArgs) (s W Z : Bool → State) (kind : Nat) (a : Aead) (K T : Nat)
    (p1 : DrvArgs) (u : BitVec 64) (ok : Bool) (q : BitVec 64) (X N : Live)
    (Q2 : List (BitVec 32)) (b2 n2 t2 : Nat) : Prop where
  xi : XI (addMem (addMem (drvSec p false) (InRange u K)) (fun x => ok = true ∧ CtxObj q x)) Z
  pc : ∀ b, (Z b).pc = 0x1001bf8#64
  sp : ∀ b, (Z b).sp = p.sp
  x23 : ∀ b, (Z b).regs.read 23#5 = entOf p p1
  x24 : ∀ b, (Z b).regs.read 24#5 = u
  x25 : ∀ b, (Z b).regs.read 25#5 = if ok then 1#64 else 0#64
  keep : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 23#5 → i ≠ 24#5 → i ≠ 25#5 →
    (Z b).regs.read i = (W b).regs.read i
  -- the allocator and the error queue
  inv : ∀ b, H env (p1.L ++ [(u - 8#64, max K 1 + 8)] ++ X) p1.R b2 n2 t2 (Z b)
  xmem : ∀ e, e ∈ X ↔ e ∈ N ∨ (ok = true ∧ e = ctxB q)
  npos : ∀ e ∈ N, 0 < e.2
  cbN : ok = true → ctxB q ∉ N
  einv : ∀ b, E env (p1.O ++ N) Q2 (Z b)
  nO : p1.O ≠ [] → N = []
  cphys : p1.b ≤ b2 + mallocPhysCost (max K 1 + 8) + (if N = [] then 0 else errFirstPhys) +
    (if ok then mallocPhysCost (ctxSize + 8) else 0)
  ccount : p1.n ≤ n2 + mapCountCost (max K 1 + 8) + (if N = [] then 0 else errFirstCount) +
    (if ok then mapCountCost (ctxSize + 8) else 0)
  cbytes : p1.t ≤ t2 + mapByteCost (max K 1 + 8) + (if N = [] then 0 else errFirstBytes) +
    (if ok then mapByteCost (ctxSize + 8) else 0)
  -- the key block
  kfresh : ∀ b, FreshBlock env.others p1.L (Z b).mem (u - 8#64) (max K 1 + 8)
  kpre : ∀ b, readLe (Z b).mem (u - 8#64) 8 = max K 1
  klen : ∀ b, p.pos + K ≤ (s b).os.fs.stdin.length
  -- the context
  okspec : ok = true ↔ (K = 32 ∧ T ≤ 16)
  ctx : ∀ b, ok = true → q ≠ 0#64 ∧ readLe (Z b).mem (q - 8#64) 8 = ctxSize ∧
    C env q ⟨a, ((s b).os.fs.stdin.drop p.pos).take K, effTagLen T, false⟩ (Z b)
  -- the entry
  e0 : ∀ b, ok = true → readLe (Z b).mem (entOf p p1) 8 = q.toNat
  e8 : ∀ b, (Z b).mem.read8 (p1.tab + BitVec.ofNat 64 (16 * lowestFreePub p.slots + 8)) =
    if kind = 0 then 1#8 else 0#8
  -- the frame since `W`
  mf : ∀ b, MemFrame (AFp env p1 (entOf p p1)) (W b) (Z b)
  pk : ∀ b, PermKept (fun x => env.others x ∨ InImage x ∨ InLive p1.L x) (W b) (Z b)
  tp : ∀ b, (Z b).tpidrEl0 = (W b).tpidrEl0
  -- the operating system
  stdin : ∀ b, (Z b).os.fs.stdin = (W b).os.fs.stdin
  entries : ∀ b, (Z b).os.fs.entries = (W b).os.fs.entries
  fds : ∀ b fd, fd ≠ 0#64 → (Z b).os.fs.fds fd = (W b).os.fs.fds fd
  fd0 : ∀ b, ∃ e, (W b).os.fs.fds 0#64 = some e ∧ (Z b).os.fs.fds 0#64 = some { e with offset := p.pos + K }
  osk : ∀ b, (Z b).os.brkStart = (W b).os.brkStart ∧ (Z b).os.trace = (W b).os.trace ∧
    (Z b).os.sigActions = (W b).os.sigActions ∧ (Z b).os.sigAltStack = (W b).os.sigAltStack ∧
    (Z b).os.sigMask = (W b).os.sigMask ∧ (Z b).os.sigPending = (W b).os.sigPending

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

theorem lfp_get : ∀ sl : List (Option SlotPub), lowestFreePub sl < sl.length →
    sl[lowestFreePub sl]? = some none := by
  intro sl
  unfold lowestFreePub
  induction sl with
  | nil => intro h; simp at h
  | cons x l ih =>
    intro h
    rw [List.findIdx?_cons] at h ⊢
    cases x with
    | none => simp
    | some y =>
      simp only [Option.isNone_some, Bool.false_eq_true, if_false] at h ⊢
      cases hf : List.findIdx? (fun x => x.isNone) l with
      | none => rw [hf] at h; simp at h
      | some i =>
        rw [hf] at h ih
        simp only [Option.map_some, Option.getD_some, List.length_cons] at h ih ⊢
        exact ih (by omega)

theorem lfp_le (sl : List (Option SlotPub)) : lowestFreePub sl ≤ sl.length := by
  unfold lowestFreePub
  induction sl with
  | nil => simp
  | cons x l ih =>
    rw [List.findIdx?_cons]
    cases x with
    | none => simp
    | some y =>
      simp only [Option.isNone_some, Bool.false_eq_true, if_false, List.length_cons]
      cases hf : List.findIdx? (fun x => x.isNone) l with
      | none => simp
      | some i => rw [hf] at ih; simp at ih ⊢; omega

theorem slots1_facts (sl : List (Option SlotPub)) :
    lowestFreePub sl < (slots1 sl).length ∧ (slots1 sl)[lowestFreePub sl]? = some none := by
  unfold slots1
  by_cases h : lowestFreePub sl = sl.length
  · rw [if_pos h, h]; simp
  · rw [if_neg h]
    have hl : lowestFreePub sl < sl.length := Nat.lt_of_le_of_ne (lfp_le sl) h
    exact ⟨hl, lfp_get sl hl⟩

theorem ctxs_set_perm : ∀ (sl : List (Option SlotPub)) (j : Nat) (x : SlotPub), sl[j]? = some none →
    ((sl.set j (some x)).filterMap id).Perm (x :: sl.filterMap id) := by
  intro sl
  induction sl with
  | nil => intro j x h; simp at h
  | cons y l ih =>
    intro j x h
    cases j with
    | zero =>
      simp at h; subst h; simp
    | succ j =>
      simp only [List.getElem?_cons_succ] at h
      have := ih j x h
      cases y with
      | none => simpa using this
      | some z =>
        simp only [List.set_cons_succ, List.filterMap_cons, id]
        exact (List.Perm.cons z this).trans (List.Perm.swap x z _)

theorem mem_zip_set : ∀ {α β : Type} (l1 : List α) (l2 : List β) (j : Nat) (a : α) (b : β)
    (x : α × β), x ∈ (l1.set j a).zip (l2.set j b) → x ∈ l1.zip l2 ∨ x = (a, b) := by
  intro α β l1
  induction l1 with
  | nil => intro l2 j a b x h; simp at h
  | cons y l ih =>
    intro l2 j a b x h
    cases l2 with
    | nil => simp at h
    | cons z m =>
      cases j with
      | zero =>
        simp only [List.set_cons_zero, List.zip_cons_cons, List.mem_cons] at h ⊢
        rcases h with h | h
        · exact Or.inr h
        · exact Or.inl (Or.inr h)
      | succ j =>
        simp only [List.set_cons_succ, List.zip_cons_cons, List.mem_cons] at h ⊢
        rcases h with h | h
        · exact Or.inl (Or.inl h)
        · rcases ih m j a b x h with h | h
          · exact Or.inl (Or.inr h)
          · exact Or.inr h

theorem findIdx_rel : ∀ (l1 : List (Option SlotPub)) (l2 : List (Option Ctx)), l1.length = l2.length →
    (∀ x ∈ l1.zip l2, x.1.isNone = x.2.isNone) →
    l1.findIdx? (·.isNone) = l2.findIdx? (·.isNone) := by
  intro l1
  induction l1 with
  | nil => intro l2 h _; cases l2 with
    | nil => rfl
    | cons _ _ => simp at h
  | cons y l ih =>
    intro l2 h hz
    cases l2 with
    | nil => simp at h
    | cons z m =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      have h0 : y.isNone = z.isNone := hz (y, z) (by simp)
      rw [List.findIdx?_cons, List.findIdx?_cons, h0,
        ih m h (fun x hx => hz x (by simp [hx]))]

theorem lowestFree_rel {l1 : List (Option SlotPub)} {l2 : List (Option Ctx)} (h : l1.length = l2.length)
    (hz : ∀ x ∈ l1.zip l2, x.1.isNone = x.2.isNone) : lowestFree l2 = lowestFreePub l1 := by
  unfold lowestFree lowestFreePub
  rw [findIdx_rel l1 l2 h hz, h]

/-- Positive-size blocks of a pairwise-disjoint list. -/
theorem pw_ne {L : Live} (hp : L.Pairwise (fun e f => ∀ a, InRange e.1 e.2 a → ¬ InRange f.1 f.2 a))
    {L1 L2 : Live} (hL : L = L1 ++ L2) {e f : BitVec 64 × Nat} (he : e ∈ L1) (hf : f ∈ L2)
    (hpos : 0 < f.2) : e ≠ f := by
  intro hef
  subst hL
  rw [List.pairwise_append] at hp
  have := hp.2.2 e he f hf f.1
  rw [hef] at this
  exact this ⟨Nat.le_refl _, by omega⟩ ⟨Nat.le_refl _, by omega⟩

theorem pw_nodup {L : Live} (hp : L.Pairwise (fun e f => ∀ a, InRange e.1 e.2 a → ¬ InRange f.1 f.2 a))
    (hpos : ∀ e ∈ L, 0 < e.2) : L.Nodup := by
  refine List.Pairwise.imp_of_mem ?_ hp
  intro e f he hf h hef
  subst hef
  have hp' := hpos e he
  exact h e.1 ⟨Nat.le_refl _, by omega⟩ ⟨Nat.le_refl _, by omega⟩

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

abbrev Disj : (BitVec 64 × Nat) → (BitVec 64 × Nat) → Prop :=
  fun e f => ∀ a, InRange e.1 e.2 a → ¬ InRange f.1 f.2 a

theorem pFin_ctxs_perm (hsl : p1.slots = slots1 p.slots) :
    ((pFin p p1 K ok q kind a T X N Q2 b2 n2 t2).ctxs).Perm
      (if ok then newX q kind a T :: p1.ctxs else p1.ctxs) := by
  unfold pFin DrvArgs.ctxs
  cases ok with
  | false => exact List.Perm.refl _
  | true =>
    have h := (slots1_facts p.slots).2
    rw [← hsl] at h
    exact ctxs_set_perm _ _ _ h

theorem pFin_ctxs_mem (hsl : p1.slots = slots1 p.slots) (y : SlotPub) :
    y ∈ (pFin p p1 K ok q kind a T X N Q2 b2 n2 t2).ctxs ↔ y ∈ p1.ctxs ∨ (ok = true ∧ y = newX q kind a T) := by
  rw [(pFin_ctxs_perm hsl).mem_iff]
  cases ok <;> simp [or_comm]

theorem pFin_ctxs_len (hsl : p1.slots = slots1 p.slots) :
    (pFin p p1 K ok q kind a T X N Q2 b2 n2 t2).ctxs.length = p1.ctxs.length + (if ok then 1 else 0) := by
  rw [(pFin_ctxs_perm hsl).length_eq]
  cases ok <;> simp

theorem ctxBlock_newX : ctxBlock (newX q kind a T) = ctxB q := rfl

theorem drvBlocks_fin (hB : DrvBlocks p1) (hpw : (p1.L ++ X).Pairwise Disj)
    (xmem : ∀ e, e ∈ X ↔ e ∈ N ∨ (ok = true ∧ e = ctxB q)) (npos : ∀ e ∈ N, 0 < e.2)
    (cbN : ok = true → ctxB q ∉ N) (hsl : p1.slots = slots1 p.slots) :
    DrvBlocks (pFin p p1 K ok q kind a T X N Q2 b2 n2 t2) := by
  obtain ⟨b1, b2', b3, b4, b5, b6⟩ := hB
  have xpos : ∀ e ∈ X, 0 < e.2 := fun e he => by
    rcases (xmem e).1 he with h | ⟨-, h⟩
    · exact npos e h
    · subst h; simp [ctxB]
  have hne : ∀ e ∈ p1.L, ∀ f ∈ X, e ≠ f := fun e he f hf =>
    pw_ne hpw rfl he hf (xpos f hf)
  have hXnd : X.Nodup := pw_nodup (List.pairwise_append.1 hpw).2.1 xpos
  have hNX : ∀ e ∈ N, e ∈ X := fun e he => (xmem e).2 (Or.inl he)
  have hcm := pFin_ctxs_mem (K := K) (ok := ok) (q := q) (kind := kind) (a := a) (T := T) (X := X)
    (N := N) (Q2 := Q2) (b2 := b2) (n2 := n2) (t2 := t2) hsl
  have hO1 : ∀ e ∈ p1.O, e ∈ p1.L := b3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (p1.L ++ X).Nodup
    exact List.nodup_append.2 ⟨b1, hXnd, hne⟩
  · rw [List.Perm.nodup_iff ((pFin_ctxs_perm hsl).map SlotPub.q)]
    cases ok with
    | false => exact b2'
    | true =>
      simp only [if_true, List.map_cons, List.nodup_cons]
      refine ⟨fun hq => ?_, b2'⟩
      obtain ⟨y, hy, hyq⟩ := List.mem_map.1 hq
      have hyL := (b5 y hy).1
      have e : ctxBlock y = ctxB q := by simp only [newX] at hyq; simp [ctxBlock, ctxB, hyq]
      exact hne _ hyL _ ((xmem _).2 (Or.inr ⟨rfl, rfl⟩)) e
  · intro e he
    show e ∈ p1.L ++ X
    rcases List.mem_append.1 he with h | h
    · exact List.mem_append_left _ (b3 e h)
    · exact List.mem_append_right _ (hNX e h)
  · intro e he
    have he' : e ∈ p1.tableBlock := he
    obtain ⟨hL, hO⟩ := b4 e he'
    have hpos : 0 < e.2 := by
      unfold DrvArgs.tableBlock at he'
      split at he'
      · simp at he'
      · simp at he'; subst he'; simp; omega
    refine ⟨List.mem_append_left _ hL, fun h => ?_⟩
    rcases List.mem_append.1 h with h | h
    · exact hO h
    · exact hne e hL e (hNX e h) rfl
  · intro y hy
    rcases (hcm y).1 hy with hy | ⟨hok, hy⟩
    · obtain ⟨hL, hO⟩ := b5 y hy
      refine ⟨List.mem_append_left _ hL, fun h => ?_⟩
      rcases List.mem_append.1 h with h | h
      · exact hO h
      · exact hne _ hL _ (hNX _ h) rfl
    · subst hy
      rw [ctxBlock_newX]
      have hX : ctxB q ∈ X := (xmem _).2 (Or.inr ⟨hok, rfl⟩)
      refine ⟨List.mem_append_right _ hX, fun h => ?_⟩
      rcases List.mem_append.1 h with h | h
      · exact hne _ (b3 _ h) _ hX rfl
      · exact cbN hok h
  · intro e he
    rcases List.mem_append.1 he with h | h
    · rcases b6 e h with h1 | h1 | ⟨y, hy, hye⟩
      · exact Or.inl (List.mem_append_left _ h1)
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr ⟨y, (hcm y).2 (Or.inl hy), hye⟩)
    · rcases (xmem e).1 h with h1 | ⟨hok, h1⟩
      · exact Or.inl (List.mem_append_right _ h1)
      · exact Or.inr (Or.inr ⟨newX q kind a T, (hcm _).2 (Or.inr ⟨hok, rfl⟩), h1⟩)

/-- The credits are conserved. -/
theorem credits_fin (hsl : p1.slots = slots1 p.slots) (nO : p1.O ≠ [] → N = [])
    (c1 : p.b + drvUsedPhys p ≤ p1.b + drvUsedPhys p1)
    (c2 : p.n + drvUsedCount p ≤ p1.n + drvUsedCount p1)
    (c3 : p.t + drvUsedBytes p ≤ p1.t + drvUsedBytes p1)
    (cphys : p1.b ≤ b2 + mallocPhysCost (max K 1 + 8) + (if N = [] then 0 else errFirstPhys) +
      (if ok then mallocPhysCost (ctxSize + 8) else 0))
    (ccount : p1.n ≤ n2 + mapCountCost (max K 1 + 8) + (if N = [] then 0 else errFirstCount) +
      (if ok then mapCountCost (ctxSize + 8) else 0))
    (cbytes : p1.t ≤ t2 + mapByteCost (max K 1 + 8) + (if N = [] then 0 else errFirstBytes) +
      (if ok then mapByteCost (ctxSize + 8) else 0)) :
    let p' := pFin p p1 K ok q kind a T X N Q2 b2 n2 t2
    p.b + drvUsedPhys p ≤ p'.b + drvUsedPhys p' ∧
    p.n + drvUsedCount p ≤ p'.n + drvUsedCount p' ∧ p.t + drvUsedBytes p ≤ p'.t + drvUsedBytes p' := by
  intro p'
  have hl := pFin_ctxs_len (K := K) (ok := ok) (q := q) (kind := kind) (a := a) (T := T) (X := X)
    (N := N) (Q2 := Q2) (b2 := b2) (n2 := n2) (t2 := t2) hsl
  have htb : p'.tableBlock = p1.tableBlock := rfl
  have hO : p'.O = p1.O ++ N := rfl
  have key : ∀ c : Nat, (if p1.O = [] then 0 else c) + (if N = [] then 0 else c) ≤
      (if p1.O ++ N = [] then 0 else c) := by
    intro c
    by_cases h1 : p1.O = []
    · by_cases h2 : N = [] <;> simp [h1, h2]
    · rw [nO h1]; simp [h1]
  refine ⟨?_, ?_, ?_⟩
  · unfold drvUsedPhys at c1 ⊢
    rw [htb, hO, hl]
    have := key errFirstPhys
    show p.b + _ ≤ b2 + mallocPhysCost (max K 1 + 8) + _
    cases ok <;> simp only [if_true, Bool.false_eq_true, if_false] at cphys ⊢ <;>
      rw [Nat.add_mul] <;> omega
  · unfold drvUsedCount at c2 ⊢
    rw [htb, hO, hl]
    have := key errFirstCount
    show p.n + _ ≤ n2 + mapCountCost (max K 1 + 8) + _
    cases ok <;> simp only [if_true, Bool.false_eq_true, if_false] at ccount ⊢ <;>
      rw [Nat.add_mul] <;> omega
  · unfold drvUsedBytes at c3 ⊢
    rw [htb, hO, hl]
    have := key errFirstBytes
    show p.t + _ ≤ t2 + mapByteCost (max K 1 + 8) + _
    cases ok <;> simp only [if_true, Bool.false_eq_true, if_false] at cbytes ⊢ <;>
      rw [Nat.add_mul] <;> omega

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

theorem slotEntry_congr {m m' : Memory} {tab : BitVec 64} {j : Nat} {x : Option SlotPub}
    (h : ∀ o, o < 16 → m'.read8 (tab + BitVec.ofNat 64 (16 * j + o)) = m.read8 (tab + BitVec.ofNat 64 (16 * j + o)))
    (hx : SlotEntryAt m tab j x) : SlotEntryAt m' tab j x := by
  cases x with
  | none => show m'.read8 _ = _; rw [h 9 (by omega)]; exact hx
  | some y =>
    obtain ⟨r1, r2, r3⟩ := hx
    refine ⟨?_, by rw [h 8 (by omega)]; exact r2, by rw [h 9 (by omega)]; exact r3⟩
    rw [← r1]
    refine readLe_congr fun i hi => ?_
    have := h i (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this

/-- Facts on the table at the slot. -/
structure TabF (env : HeapEnv) (p p1 : DrvArgs) : Prop where
  jlt : lowestFreePub p.slots < p1.slots.length
  jle : p1.slots.length ≤ p1.cap
  tabL : (p1.tab, 16 * p1.cap) ∈ p1.L
  tabO : (p1.tab, 16 * p1.cap) ∉ p1.O
  t48 : p1.tab.toNat + 16 * p1.cap ≤ 2 ^ 48
  ent : ∀ o, o < 16 → InRange (entOf p p1) 16 (p1.tab + BitVec.ofNat 64 (16 * lowestFreePub p.slots + o))
  entT : ∀ x, InRange (entOf p p1) 16 x → InRange p1.tab (16 * p1.cap) x
  entJ : ∀ j o, j < p1.cap → o < 16 → j ≠ lowestFreePub p.slots →
    ¬ InRange (entOf p p1) 16 (p1.tab + BitVec.ofNat 64 (16 * j + o))
  tabIn : ∀ j o, j < p1.cap → o < 16 → InRange p1.tab (16 * p1.cap) (p1.tab + BitVec.ofNat 64 (16 * j + o))

theorem tabF_of {prog : Program} (hH : HeapOk_v2 prog H) {w : State} (hd : DrvMem H E env p1 w)
    (hsl : p1.slots = slots1 p.slots) : TabF env p p1 := by
  obtain ⟨-, -, dH, -, dB, -, -, -, -, -, -, dLe, -, -⟩ := hd
  have hj := (slots1_facts p.slots).1
  rw [← hsl] at hj
  have hcap : p1.cap ≠ 0 := by omega
  have tb := dB.2.2.2.1 (p1.tab, 16 * p1.cap) (by simp [DrvArgs.tableBlock, hcap])
  have hl := hH.live env p1.L p1.R p1.b p1.n p1.t w dH
  have h48 := (hl.2 _ tb.1).1
  simp only at h48
  have eJ : (entOf p p1).toNat = p1.tab.toNat + 16 * lowestFreePub p.slots := by
    unfold entOf; rw [toNat_add_ofNat _ _ (by omega)]
  refine ⟨hj, dLe, tb.1, tb.2, h48, fun o ho => ?_, fun x hx => ?_, fun j o hj1 ho hjn hx => ?_,
    fun j o hj1 ho => inRange_off _ _ _ (by omega) (by omega)⟩
  · unfold InRange; rw [eJ, toNat_add_ofNat _ _ (by omega)]; omega
  · unfold InRange at hx ⊢; rw [eJ] at hx; omega
  · unfold InRange at hx; rw [eJ, toNat_add_ofNat _ _ (by omega)] at hx
    have : j = lowestFreePub p.slots := by omega
    exact hjn this

/-- What `AFp` does not hold. -/
theorem afp_not {prog : Program} (hH : HeapOk_v2 prog H) {w : State} (hd : DrvMem H E env p1 w)
    (ht : TabF env p p1) :
    (∀ x, InRange (entOf p p1) 16 x → InLive p1.L x ∧ ¬ InLive p1.O x ∧ ¬ env.others x ∧ ¬ InImage x) ∧
    (∀ x, env.others x → ¬ DrvScratch p1 x → ¬ AFp env p1 (entOf p p1) x) ∧
    (∀ x, KeptImg x → ¬ AFp env p1 (entOf p p1) x) ∧
    (∀ x, InLive p1.L x → ¬ InLive p1.O x → ¬ InRange (entOf p p1) 16 x → ¬ AFp env p1 (entOf p p1) x) ∧
    (∀ x, InLive p1.L x → ¬ env.others x ∧ ¬ InImage x) := by
  have hScr : ∀ x, DrvScratch p1 x → env.others x := fun x hx =>
    (hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x (Or.inr hx)).1
  obtain ⟨-, -, dH, -, dB, -⟩ := hd
  have hl := hH.live env p1.L p1.R p1.b p1.n p1.t w dH
  have hLo : ∀ x, InLive p1.L x → ¬ env.others x ∧ ¬ InImage x := fun x ⟨e, he, hx⟩ =>
    ⟨((hl.2 e he).2 x hx).2.1, ((hl.2 e he).2 x hx).2.2⟩
  have hOL : ∀ x, InLive p1.O x → InLive p1.L x := fun x ⟨e, he, hx⟩ => ⟨e, dB.2.2.1 e he, hx⟩
  have hent : ∀ x, InRange (entOf p p1) 16 x → InLive p1.L x ∧ ¬ InLive p1.O x := fun x hx =>
    ⟨⟨_, ht.tabL, ht.entT x hx⟩, notInO dB hl.1 ht.tabL ht.tabO (ht.entT x hx)⟩
  refine ⟨fun x hx => ⟨(hent x hx).1, (hent x hx).2, (hLo x (hent x hx).1).1, (hLo x (hent x hx).1).2⟩,
    fun x ho hs h => ?_, fun x hk h => ?_, fun x hL hO hE h => ?_, hLo⟩
  · have hi := env.others_offImage x ho
    rcases h with h | h | h | h | h | h | h
    · exact h.2.1 ho
    · exact hi (heapStatic_image h)
    · exact hs h
    · exact hi (errno_image h)
    · exact hi (errStatic_image h)
    · exact (hLo x (hOL x h)).1 ho
    · exact (hLo x (hent x h).1).1 ho
  · obtain ⟨hi, h1, h2, h3⟩ := hk
    rcases h with h | h | h | h | h | h | h
    · exact h.2.2 hi
    · exact h1 h
    · exact env.others_offImage x (hScr x h) hi
    · exact h3 h
    · exact h2 h
    · exact (hLo x (hOL x h)).2 hi
    · exact (hLo x (hent x h).1).2 hi
  · have hlo := hLo x hL
    rcases h with h | h | h | h | h | h | h
    · exact h.1 hL
    · exact hlo.2 (heapStatic_image h)
    · exact hlo.1 (hScr x h)
    · exact hlo.2 (errno_image h)
    · exact hlo.2 (errStatic_image h)
    · exact hO h
    · exact hE h

/-- `AFp` lies in the token's footprint. -/
theorem afp_drvFp {prog : Program} (hH : HeapOk_v2 prog H) {w : State} (hd : DrvMem H E env p1 w)
    (ht : TabF env p p1) (hsp : p1.sp = p.sp) (hlo : p1.stackLo = p.stackLo) {x : BitVec 64}
    (h : AFp env p1 (entOf p p1) x) : DrvFp env p x := by
  have hn := afp_not hH hd ht
  have hd' := hd
  obtain ⟨-, -, dH, -, dB, -⟩ := hd'
  rcases h with h | h | h | h | h | h | h
  · exact Or.inl ⟨h.2.1, h.2.2⟩
  · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr (Or.inl ?_)); unfold DrvScratch at *; rw [← hsp, ← hlo]; exact h
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · obtain ⟨e, he, hx⟩ := h
    exact Or.inl (hn.2.2.2.2 x ⟨e, dB.2.2.1 e he, hx⟩)
  · exact Or.inl ⟨(hn.1 x h).2.2.1, (hn.1 x h).2.2.2⟩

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

/-- The facts at the tail (`0x1001c24`), relative to `W` (`bl secret`) and `Z` (`FAt`). -/
structure FinAt (H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (E : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (C : HeapEnv → BitVec 64 → Ctx → State → Prop) (env : HeapEnv)
    (p : DrvArgs) (s W Z F : Bool → State) (kind : Nat) (a : Aead) (K T : Nat)
    (p1 : DrvArgs) (ok : Bool) (q : BitVec 64) (X N : Live)
    (Q2 : List (BitVec 32)) (b2 n2 t2 : Nat) : Prop where
  run : ∀ b, (F b).status = .Running
  sp : ∀ b, (F b).sp = p.sp
  dit : ∀ b, (F b).dit = true
  mf : ∀ b, MemFrame (AFp env p1 (entOf p p1)) (W b) (F b)
  pk : ∀ b, PermKept (fun x => env.others x ∨ InImage x ∨ InLive p1.L x) (W b) (F b)
  tp : ∀ b, (F b).tpidrEl0 = (W b).tpidrEl0
  inv : ∀ b, H env (p1.L ++ X) p1.R (b2 + mallocPhysCost (max K 1 + 8))
    (n2 + mapCountCost (max K 1 + 8)) (t2 + mapByteCost (max K 1 + 8)) (F b)
  einv : ∀ b, E env (p1.O ++ N) Q2 (F b)
  ctx : ∀ b, ok = true → readLe (F b).mem (q - 8#64) 8 = ctxSize ∧
    C env q ⟨a, ((s b).os.fs.stdin.drop p.pos).take K, effTagLen T, false⟩ (F b)
  e0 : ∀ b, ok = true → readLe (F b).mem (entOf p p1) 8 = q.toNat
  e8 : ∀ b, (F b).mem.read8 (p1.tab + BitVec.ofNat 64 (16 * lowestFreePub p.slots + 8)) =
    if kind = 0 then 1#8 else 0#8
  e9 : ∀ b, (F b).mem.read8 (p1.tab + BitVec.ofNat 64 (16 * lowestFreePub p.slots + 9)) =
    if ok then 1#8 else 0#8
  fs : ∀ b, (F b).os.fs = (Z b).os.fs
  osk : ∀ b, (F b).os.brkStart = (Z b).os.brkStart ∧ (F b).os.sigActions = (Z b).os.sigActions ∧
    (F b).os.sigAltStack = (Z b).os.sigAltStack ∧ (F b).os.sigMask = (Z b).os.sigMask ∧
    (F b).os.sigPending = (Z b).os.sigPending

theorem fin_post {prog : Program} (hH : HeapOk_v2 prog H) (hE : ErrOk prog H E) (hC : CtxOk prog H E C)
    {s : Bool → State} (he : TokEntry H E C env p s)
    {kind : Nat} {a : Aead} {K T : Nat} {dir : Bool} {W : Bool → State} {p1 : DrvArgs}
    (hW : SAt H E C env p s W kind a K T dir p1) {u : BitVec 64}
    {Z F : Bool → State} {ok : Bool} {q : BitVec 64} {X N : Live} {Q2 : List (BitVec 32)}
    {b2 n2 t2 : Nat} (hZ : FAt H E C env p s W Z kind a K T p1 u ok q X N Q2 b2 n2 t2)
    (hF : FinAt H E C env p s W Z F kind a K T p1 ok q X N Q2 b2 n2 t2) (b : Bool) :
    TokPostM H E env p (pFin p p1 K ok q kind a T X N Q2 b2 n2 t2) (s b) (F b) := by
  have hda := tokEntry_drvAt he
  have hd := hW.dm b
  have hd' := hd
  obtain ⟨d1, d2, dH, dE, dB, dPre, dHk, dEnv, dSl, dNs, dCap, dLe, dC0, dEnt, dArgv, dAb, dPb,
    dIn, dOut, dReg, dAo, dDis, dExit, dAl, dLo, dHi⟩ := hd'
  have ht := tabF_of hH hd hW.e_slots
  obtain ⟨nEnt, nOth, nKI, nLive, nLo⟩ := afp_not hH hd ht
  have hl := hH.live env p1.L p1.R p1.b p1.n p1.t (W b) dH
  have hlF := hH.live env _ _ _ _ _ (F b) (hF.inv b)
  have hcx := ctxs_eq (p := p) hW.e_slots
  let p' := pFin p p1 K ok q kind a T X N Q2 b2 n2 t2
  have hcm := pFin_ctxs_mem (K := K) (ok := ok) (q := q) (kind := kind) (a := a) (T := T) (X := X)
    (N := N) (Q2 := Q2) (b2 := b2) (n2 := n2) (t2 := t2) hW.e_slots
  have keepL : ∀ x, InLive p1.L x → ¬ InLive p1.O x → ¬ InRange (entOf p p1) 16 x →
      (F b).mem.read8 x = (W b).mem.read8 x := fun x h1 h2 h3 =>
    (hF.mf b x (nLive x h1 h2 h3)).2.2
  -- a context of `p1` is kept
  have ctxK : ∀ y ∈ p1.ctxs, ∀ x, InRange (ctxBlock y).1 (ctxBlock y).2 x →
      (F b).mem.read8 x = (W b).mem.read8 x := fun y hy x hx => by
    obtain ⟨hL, hO⟩ := dB.2.2.2.2.1 y hy
    refine keepL x ⟨_, hL, hx⟩ (notInO dB hl.1 hL hO hx) fun he => ?_
    have hne : ctxBlock y ≠ (p1.tab, 16 * p1.cap) := fun h => by
      have := congrArg Prod.snd h
      simp only [ctxBlock, ctxSize] at this
      omega
    exact live_disj hl.1 hL ht.tabL hne x hx (ht.entT x he)
  have hcr := credits_fin (K := K) (ok := ok) (q := q) (kind := kind) (a := a) (T := T) (X := X)
    (N := N) (Q2 := Q2) (b2 := b2) (n2 := n2) (t2 := t2) hW.e_slots hZ.nO hW.c_phys hW.c_count
    hW.c_bytes hZ.cphys hZ.ccount hZ.cbytes
  have hB' : DrvBlocks p' := drvBlocks_fin dB hlF.1 hZ.xmem hZ.npos hZ.cbN hW.e_slots
  have hsl' : p'.slots.length = p1.slots.length := by
    show (if ok = true then p1.slots.set (lowestFreePub p.slots) (some (newX q kind a T)) else p1.slots).length = p1.slots.length
    cases ok
    · rfl
    · exact List.length_set
  have hdm : DrvMem H E env p' (F b) := by
    refine drvMem_mk hH hd p' rfl rfl rfl rfl rfl (hF.inv b) (hF.einv b) hB' ?_ (hF.run b)
      ((hF.sp b).trans (hW.sp b).symm) (fun x hx => ?_) (fun x hx hn => ?_) (fun x hx => ?_) ?_
      ?_ ?_ (by rw [hsl']; exact dLe) dC0 (fun j hj => ?_) ?_ ?_ (hF.tp b)
    · -- the contexts' size prefixes
      intro y hy
      rcases (hcm y).1 hy with hy | ⟨hok, rfl⟩
      · rw [← dPre y hy]
        have hb := (hl.2 _ (dB.2.2.2.2.1 y hy).1).1
        exact readLe_congr fun j hj => ctxK y hy _ (inRange_off _ _ _
          (by simp [ctxBlock]; omega) (by simp only [ctxBlock] at hb ⊢; omega))
      · exact (hF.ctx b hok).1
    · rcases hx with h | h
      · exact hF.pk b x (Or.inl h)
      · exact hF.pk b x (Or.inr (Or.inl h))
    · exact (hF.mf b x (nOth x hx (fun h => hn (Or.inr h)))).2.2
    · exact (hF.mf b x (nKI x hx.1)).2.2
    · show readLe (F b).mem slotsAddr 8 = p1.tab.toNat
      rw [← dSl]
      exact readLe_congr fun j hj => (hF.mf b _ (nKI _ (kept_in _ _ (by decide) _
        (inRange_off _ _ _ hj (by decide))))).2.2
    · rw [hsl', ← dNs]
      exact readLe_congr fun j hj => (hF.mf b _ (nKI _ (kept_in _ _ (by decide) _
        (inRange_off _ _ _ hj (by decide))))).2.2
    · show readLe (F b).mem capAddr 8 = p1.cap
      rw [← dCap]
      exact readLe_congr fun j hj => (hF.mf b _ (nKI _ (kept_in _ _ (by decide) _
        (inRange_off _ _ _ hj (by decide))))).2.2
    · -- the entries
      have hj1 : j < p1.slots.length := by rw [hsl'] at hj; exact hj
      have hjc : j < p1.cap := by omega
      have kept : j ≠ lowestFreePub p.slots → ∀ o, o < 16 →
          (F b).mem.read8 (p1.tab + BitVec.ofNat 64 (16 * j + o)) =
            (W b).mem.read8 (p1.tab + BitVec.ofNat 64 (16 * j + o)) := fun hne o ho => by
        have hin := ht.tabIn j o hjc ho
        exact keepL _ ⟨_, ht.tabL, hin⟩ (notInO dB hl.1 ht.tabL ht.tabO hin) (ht.entJ j o hjc ho hne)
      by_cases hjj : j = lowestFreePub p.slots
      · subst hjj
        have hnone : p1.slots[lowestFreePub p.slots]'hj1 = none := by
          have := (slots1_facts p.slots).2
          rw [← hW.e_slots] at this
          rw [List.getElem?_eq_getElem hj1] at this
          exact Option.some.inj this
        show SlotEntryAt _ p1.tab _ ((if ok = true then p1.slots.set (lowestFreePub p.slots) (some (newX q kind a T)) else p1.slots)[lowestFreePub p.slots]'_)
        cases ok with
        | false =>
          simp only [Bool.false_eq_true, if_false]
          rw [hnone]
          show (F b).mem.read8 _ = _
          rw [hF.e9 b]; rfl
        | true =>
          simp only [if_true, List.getElem_set_self]
          refine ⟨?_, ?_, ?_⟩
          · have := hF.e0 b rfl
            unfold entOf at this
            exact this
          · rw [hF.e8 b]; simp [newX]
          · rw [hF.e9 b]; simp [newX]
      · have e : p'.slots[j]'hj = p1.slots[j]'hj1 := by
          show (if ok = true then p1.slots.set (lowestFreePub p.slots) (some (newX q kind a T)) else p1.slots)[j]'_ = _
          cases ok
          · rfl
          · simp only [if_true]; rw [List.getElem_set_ne (Ne.symm hjj)]
        rw [e]
        exact slotEntry_congr (kept hjj) (dEnt j hj1)
    · obtain ⟨e, h1, h2⟩ := hZ.fd0 b
      obtain ⟨e', h1', h2', h3', h4'⟩ := dIn
      rw [h1] at h1'
      cases h1'
      refine ⟨{ e with offset := p.pos + K }, by rw [hF.fs b]; exact h2, h2', h3', rfl⟩
    · obtain ⟨e', h1', h2', h3'⟩ := dOut
      exact ⟨e', by rw [hF.fs b, hZ.fds b 1#64 (by decide)]; exact h1', h2', h3'⟩
  -- the frame since the token's entry
  have hfr := hW.fr b
  have hfr' : DrvFrame env p (s b) (F b) := by
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := hfr
    obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hZ.osk b
    obtain ⟨q1, q2, q3, q4, q5⟩ := hF.osk b
    refine ⟨fun x hx => ?_, (hF.tp b).trans f2, by rw [q1, o1, f3], by rw [hF.fs b, hZ.entries b, f4],
      by rw [hF.fs b, hZ.stdin b, f5], fun fd h0 h1 => by rw [hF.fs b, hZ.fds b fd h0, f6 fd h0 h1],
      by rw [q2, o3, f7], by rw [q3, o4, f8], by rw [q4, o5, f9], by rw [q5, o6, f10]⟩
    have h2 := hF.mf b x (fun h => hx (afp_drvFp hH hd ht hW.e_sp hW.e_lo h))
    obtain ⟨g1, g2, g3⟩ := f1 x hx
    exact ⟨h2.1.trans g1, h2.2.1.trans g2, h2.2.2.trans g3⟩
  exact ⟨hfr', hW.e_argv, hW.e_argp, hW.e_args, hW.e_sp, hW.e_lo, hW.e_R,
    by rw [hF.dit b, (hda b).2.1], hW.e_cap, hcr.1, hcr.2.1, hcr.2.2, hdm⟩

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

theorem slotRep_none {s : State} (x : Option SlotPub) (y : Option Ctx) (h : SlotRep C env s x y) :
    x.isNone = y.isNone := by
  cases x <;> cases y <;> simp_all [SlotRep]

theorem fin_rep {prog : Program} (hH : HeapOk_v2 prog H) (hE : ErrOk prog H E) (hC : CtxOk prog H E C)
    {s : Bool → State} (he : TokEntry H E C env p s)
    {kind : Nat} {a : Aead} {K T : Nat} {dir : Bool} {W : Bool → State} {p1 : DrvArgs}
    (hW : SAt H E C env p s W kind a K T dir p1) {u : BitVec 64}
    {Z F : Bool → State} {ok : Bool} {q : BitVec 64} {X N : Live} {Q2 : List (BitVec 32)}
    {b2 n2 t2 : Nat} (hZ : FAt H E C env p s W Z kind a K T p1 u ok q X N Q2 b2 n2 t2)
    (hF : FinAt H E C env p s W Z F kind a K T p1 ok q X N Q2 b2 n2 t2) (b : Bool)
    (st : St) (hr : DrvRep C env p (s b) st) :
    ∃ st' v, tokStep (s b).os.fs.stdin st p.tok = some (st', v) ∧
      DrvRep C env (pFin p p1 K ok q kind a T X N Q2 b2 n2 t2) (F b) st' := by
  obtain ⟨hpos, hlen, hz⟩ := hr
  have hd := hW.dm b
  have hd' := hd
  obtain ⟨-, -, dH, -, dB, -⟩ := hd'
  have ht := tabF_of hH hd hW.e_slots
  obtain ⟨-, -, -, nLive, -⟩ := afp_not hH hd ht
  have hl := hH.live env p1.L p1.R p1.b p1.n p1.t (W b) dH
  have hcx := ctxs_eq (p := p) hW.e_slots
  have hlf : lowestFree st.slots = lowestFreePub p.slots :=
    lowestFree_rel hlen.symm fun x hx => slotRep_none x.1 x.2 (hz x hx)
  let j := lowestFreePub p.slots
  let key := ((s b).os.fs.stdin.drop p.pos).take K
  let c : Ctx := ⟨a, key, if T = 0 then 16 else T, false⟩
  let slotsI := if lowestFree st.slots = st.slots.length then st.slots ++ [none] else st.slots
  let st' : St := ⟨if ok then slotsI.set j (some c) else slotsI, p.pos + K⟩
  have hk : st.pos + K ≤ (s b).os.fs.stdin.length := by rw [hpos]; exact hZ.klen b
  refine ⟨st', none, ?_, ?_⟩
  · show (parseTok p.tok).bind (stepTok _ st) = _
    rw [hW.spec]
    simp only [Option.bind_some, stepTok, take?, if_pos hk]
    have e1 : (K = 32 ∧ T ≤ 16) ↔ ok = true := hZ.okspec.symm
    cases ok with
    | false =>
      have : ¬ (K = 32 ∧ T ≤ 16) := fun h => by simpa using e1.1 h
      simp only [this, if_false, Bool.false_eq_true, st', slotsI, key, hpos]
      rfl
    | true =>
      have : K = 32 ∧ T ≤ 16 := e1.2 rfl
      simp only [this, if_true, and_self, st', slotsI, key, hpos, hlf, c, j]
      rfl
  · -- the representation
    have keepC : ∀ y ∈ p.ctxs, ∀ cc, C env y.q cc (s b) → C env y.q cc (F b) := fun y hy cc hc => by
      have hW1 := hW.ck b y hy cc hc
      have hy1 : y ∈ p1.ctxs := by rw [hcx]; exact hy
      obtain ⟨hL, hO⟩ := dB.2.2.2.2.1 y hy1
      have hb := (hl.2 _ hL).1
      refine hC.frame env y.q cc (W b) (F b) hW1 fun x hx => ?_
      have hin := (ctxObj_block hb hx).1
      have hfr := hF.mf b x (nLive x ⟨_, hL, hin⟩ (notInO dB hl.1 hL hO hin) fun he => by
        have hne : ctxBlock y ≠ (p1.tab, 16 * p1.cap) := fun h => by
          have := congrArg Prod.snd h
          simp only [ctxBlock, ctxSize] at this
          omega
        exact live_disj hl.1 hL ht.tabL hne x hin (ht.entT x he))
      exact ⟨hfr.1, hfr.2.1, hfr.2.2⟩
    have base : ∀ x ∈ p.slots.zip st.slots, SlotRep C env (F b) x.1 x.2 := fun x hx => by
      have h0 := hz x hx
      obtain ⟨x1, x2⟩ := x
      cases x1 with
      | none => cases x2 <;> simp_all [SlotRep]
      | some y =>
        cases x2 with
        | none => simp [SlotRep] at h0
        | some cc =>
          obtain ⟨h1, h2, h3, h4⟩ := h0
          have hy : y ∈ p.ctxs := by
            unfold DrvArgs.ctxs
            exact List.mem_filterMap.2 ⟨some y, (List.of_mem_zip hx).1, rfl⟩
          exact ⟨keepC y hy cc h1, h2, h3, h4⟩
    have hsl := hW.e_slots
    have base1 : ∀ x ∈ p1.slots.zip slotsI, SlotRep C env (F b) x.1 x.2 := by
      rw [hsl]
      unfold slots1
      simp only [slotsI, hlf, hlen]
      split
      · intro x hx
        rw [List.zip_append (by rw [hlen])] at hx
        rcases List.mem_append.1 hx with hx | hx
        · exact base x hx
        · simp at hx; subst hx; trivial
      · exact base
    have hlen1 : slotsI.length = p1.slots.length := by
      rw [hsl]; unfold slots1
      simp only [slotsI, hlf, hlen]
      split <;> simp [hlen]
    refine ⟨rfl, ?_, ?_⟩
    · show (if ok = true then slotsI.set j (some c) else slotsI).length = (if ok = true then p1.slots.set (lowestFreePub p.slots) (some (newX q kind a T)) else p1.slots).length
      cases ok
      · exact hlen1
      · simp only [if_true, List.length_set]; exact hlen1
    · intro x hx
      change x ∈ (if ok = true then p1.slots.set (lowestFreePub p.slots) (some (newX q kind a T)) else p1.slots).zip
        (if ok then slotsI.set j (some c) else slotsI) at hx
      cases ok with
      | false => exact base1 x hx
      | true =>
        simp only [if_true] at hx
        rcases mem_zip_set _ _ _ _ _ x hx with hx | hx
        · exact base1 x hx
        · subst hx
          obtain ⟨-, hc⟩ := hF.ctx b rfl
          exact ⟨hc, rfl, rfl, rfl⟩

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

/-- A copy of `Q804.Slotop.tokPostM_loc`: a memory change in the scratch stack and `main`'s locals
and an output-trace change keep `TokPostM`. -/
theorem tokPostM_loc' {prog : Program} (hH : HeapOk_v2 prog H) (hE : ErrOk prog H E) {p' : DrvArgs}
    {s₀ u w : State} (h : TokPostM H E env p p' s₀ u)
    (hf : MemFrame (fun a => DrvScratch p a ∨ MainLocals p a) u w)
    (hos : ∃ t, w.os = { u.os with trace := t }) (htp : w.tpidrEl0 = u.tpidrEl0) (hdit : w.dit = u.dit)
    (hrun : w.status = .Running) (hsp : w.sp = u.sp)
    (hpv : ∀ a, w.mem.perm a = u.mem.perm a ∧ w.mem.vmMeta a = u.mem.vmMeta a) :
    TokPostM H E env p p' s₀ w := by
  obtain ⟨⟨mf, tp, e1, e2, e3, e4, e5, e6, e7, e8⟩, a1, a2, a3, a4, a5, a6, a7, a8, c1, c2, c3, hd⟩ := h
  obtain ⟨t, ht⟩ := hos
  have hsc : ∀ a, DrvScratch p a → DrvScratch p' a := fun a ha => by
    unfold DrvScratch at ha ⊢; rw [a4, a5]; exact ha
  have h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h48⟩ := hd
    rw [a4] at h48; exact h48
  have hml : ∀ a, MainLocals p a → MainFrame p' a := fun a ha => by
    have := locals_frame h48 ha
    unfold MainFrame at this ⊢; rw [a4]; exact this
  refine ⟨⟨memFrame_mono (memFrame_trans mf hf) (fun a ha => ?_), htp.trans tp,
    by rw [ht]; exact e1, by rw [ht]; exact e2, by rw [ht]; exact e3,
    fun fd h0 h1 => by rw [ht]; exact e4 fd h0 h1, by rw [ht]; exact e5, by rw [ht]; exact e6,
    by rw [ht]; exact e7, by rw [ht]; exact e8⟩, a1, a2, a3, a4, a5, a6, hdit.trans a7, a8, c1, c2, c3,
    drvMem_trace hH hE hd hrun hsp hpv
      (fun a ha => (hf a (fun h => h.elim (fun h' => ha (Or.inr (hsc a h')))
        (fun h' => ha (Or.inl (hml a h'))))).2.2) ⟨t, ht⟩ htp⟩
  rcases ha with ha | ha | ha
  · exact ha
  · exact Or.inr (Or.inr (Or.inl ha))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ha)))

theorem cbz_nt (s : State) (off : BitVec 64) (h : s.regs.read 0#5 = 1#64) :
    execInstPure (.cbz .W32 false (.gpr 0#5) off) s = { s with pc := s.pc + 4#64 } := by
  rw [exec_cbz32, w32_zero _ _ _ h rfl]
  simp only [show ((1#64 : BitVec 64).setWidth 32 == 0#32) = false by decide, Bool.false_eq_true,
    if_false]

theorem stat_part {k : State → State} (hio : IoOk (kernelProgram k))
    (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    (hC : CtxOk (kernelProgram k) H E C)
    {s : Bool → State} (he : TokEntry H E C env p s)
    {kind : Nat} {a : Aead} {K T : Nat} {dir : Bool} {W : Bool → State} {p1 : DrvArgs}
    (hW : SAt H E C env p s W kind a K T dir p1) {u : BitVec 64}
    {Z F : Bool → State} {ok : Bool} {q : BitVec 64} {X N : Live} {Q2 : List (BitVec 32)}
    {b2 n2 t2 : Nat} (hZ : FAt H E C env p s W Z kind a K T p1 u ok q X N Q2 b2 n2 t2)
    (hF : FinAt H E C env p s W Z F kind a K T p1 ok q X N Q2 b2 n2 t2)
    (hX : XI (drvSec (pFin p p1 K ok q kind a T X N Q2 b2 n2 t2) false) F)
    (hpc : ∀ b, (F b).pc = 0x1001c10#64)
    (hcs : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 23#5 → i ≠ 24#5 → i ≠ 25#5 →
      (F b).regs.read i = (W b).regs.read i)
    (h0 : ∀ b, (F b).regs.read 0#5 = if ok then 1#64 else 0#64) :
    TReach k (fun b => TokStop (s b)) F (Q810D.TokGoalX H E C env p s) := by
  have htl := tokLike_tokStop s
  let p' := pFin p p1 K ok q kind a T X N Q2 b2 n2 t2
  have hpm := fun b => fin_post hH hE hC he hW hZ hF b
  have hdF : ∀ b, DrvMem H E env p' (F b) := fun b => (hpm b).2.2.2.2.2.2.2.2.2.2.2.2
  have hsp' : p'.sp = p.sp := hW.e_sp
  have hlo' : p'.stackLo = p.stackLo := hW.e_lo
  obtain ⟨-, hlo, hsp48, hal⟩ := stack_facts (hdF false)
  have h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48 := h48_of hW.dm hW.e_sp
  have hda := tokEntry_drvAt he
  let r : BitVec 64 := BitVec.ofNat 64 (0x1001000 + 0xc10 + 4)
  refine bl_step htl 0xc10 0x1aac#64 0x10036bc#64 rfl (by decide) (by decide) (by decide) (by decide)
    hX.good (fun b => hpc b) ?_
  have hX1 : XI (drvSec p' false) (fun b => blS r 0x10036bc#64 (F b)) :=
    xi_regs' hX (fun b => (F b).regs.write 30#5 r) 0x10036bc#64 (fun i hi => by
      rw [rd_write, rd_write]; split
      · rfl
      · exact hX.low.1 i hi)
  have hC1 := callInv_of_xi hX1 (fun b => (hF.sp b).trans hsp'.symm)
  refine treach_status hio htl (fun b => by rw [hsp']; exact mainStop_of_tokLike htl p.sp b) hC1
    (fun b => (stack_facts (hdF b)).1) hlo hsp48 hal
    (fun b => by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ho, -, -, -, -, -, -, -⟩ := hdF b
      exact ho)
    (fun _ => rfl) r (fun b => rws _ _ _) (if ok then 1#64 else 0#64)
    (fun b => by show ((F b).regs.write 30#5 r).read 0#5 = _; rw [rwn _ _ (by decide)]; exact h0 b) ?_
  intro V hV hpcV hcsV h0V hosV
  have hXV := xi_of_callInv hV
  have pub : ∀ (R : Bool → RegFile), (∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R false).read i = (R true).read i) →
      ∀ i : BitVec 5, ¬ (drvSec p' false).regs i → (R false).read i = (R true).read i :=
    fun R hR i hi => hR i (by simpa [drvSec] using hi)
  have pV : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (V false).regs.read i = (V true).regs.read i :=
    fun i hi => hXV.low.1 i (by simpa [drvSec] using hi)
  -- registers kept since `F`
  have csV : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (V b).regs.read i = (F b).regs.read i :=
    fun b i h1 h2 => by
      rw [hcsV b i h1 h2]
      show ((F b).regs.write 30#5 r).read i = _
      have n30 : i ≠ 30#5 := fun e => by rw [e] at h2; simp at h2
      rw [rwn _ _ n30]
  have csS : ∀ b (i : BitVec 5), 20 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 23#5 → i ≠ 24#5 → i ≠ 25#5 →
      i ≠ 26#5 → i ≠ 27#5 → i ≠ 28#5 → (V b).regs.read i = (s b).regs.read i :=
    fun b i h1 h2 a23 a24 a25 a26 a27 a28 => by
      rw [csV b i (by omega) h2, hcs b i (by omega) h2 a23 a24 a25]
      exact hW.cs b i h1 h2 a23 a24 a25 a26 a27 a28
  have h29 : ∀ b, (V b).regs.read 29#5 = p.sp + 0xa0#64 := fun b => by
    rw [csS b 29#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]
    exact (hda b).2.2.2.2.2.2.2.2.1
  -- memory
  have hd := hW.dm
  have ht := tabF_of hH (hd false) hW.e_slots
  have mfp1 : ∀ x, MainFrame p x → MainFrame p1 x := fun x h => by
    unfold MainFrame at *; rw [hW.e_sp]; exact h
  have keepFW : ∀ b x, MainFrame p x → (F b).mem.read8 x = (W b).mem.read8 x := fun b x hx => by
    have hd' := hd b
    have hTb := tabF_of hH hd' hW.e_slots
    obtain ⟨-, nOth, -⟩ := afp_not hH hd' hTb
    have ho := (hd'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x (Or.inl (mfp1 x hx))).1
    exact (hF.mf b x (nOth x ho (mainFrame_not_scratch (mfp1 x hx)))).2.2
  have keepV : ∀ b x, ¬ DrvScratch p' x → (V b).mem.read8 x = (F b).mem.read8 x := fun b x hx =>
    (hV.fr b x (fun h => h.elim hx False.elim)).2.2
  have mfS : ∀ x, MainFrame p x → ¬ DrvScratch p' x := fun x hx h => by
    have h' : DrvScratch p x := by unfold DrvScratch at *; rw [← hsp', ← hlo']; exact h
    exact mainFrame_not_scratch hx h'
  have keepVW : ∀ b x, MainFrame p x → (V b).mem.read8 x = (W b).mem.read8 x := fun b x hx =>
    (keepV b x (mfS x hx)).trans (keepFW b x hx)
  have hmf : ∀ c n, c + n ≤ 0x100 → ∀ i, i < n → MainFrame p (p.sp + BitVec.ofNat 64 c + BitVec.ofNat 64 i) :=
    fun c n hc i hi => by
      unfold MainFrame InRange
      rw [BitVec.toNat_add, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]
      simp only [mainFrameSize] at h48 ⊢; omega
  -- ldur x25, [x29, #-0x38]
  have hrw68 : ∀ b, RwN (V b).mem (p.sp + 0x68#64) 8 := fun b i hi => by
    have := main_rw (hdF b) 0x68 (by decide)
    rw [hsp'] at this
    exact isRw_of_pv (hV.pv b _).1 (hV.pv b _).2 (this i hi)
  have hv68 : ∀ b, (V b).mem.read64 (p.sp + 0x68#64) = p.argv := fun b => by
    rw [read64_congr (P := MainFrame p) (fun x hx => keepVW b x hx) _ (fun i hi => hmf 0x68 8 (by decide) i hi),
      hW.l68 b]
    exact (hda b).2.2.2.2.2.2.1
  refine tstepLdr (BitVec.ofNat 64 (0x1001000 + 0xc14)) 0xc14 .W64 .X64 25#5
    (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffc8#64) (p.sp + 0x68#64) (fun _ => p.argv) rfl rfl
    (by decide) (by decide) rfl hXV.good (fun b => by rw [hpcV b])
    (fun b => not_stop htl (hXV.good b).2.1 (by rw [hpcV b]; decide) (by rw [hpcV b]; decide))
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((29#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      show ((V b).regs.read 29#5 + _, _) = _
      rw [h29 b, BitVec.add_assoc]; rfl)
    (fun b => canRead_rw (hrw68 b))
    (fun b => by simp only [ldVal, Mem.readSized]; exact hv68 b) ?_
  let R1 : Bool → RegFile := fun b => (V b).regs.write 25#5 p.argv
  have pR1 := pubw_any (R := fun b => (V b).regs) pV 25#5 p.argv
  have hX2 := xi_regs' hXV R1 (BitVec.ofNat 64 (0x1001000 + 0xc14) + 4#64) (pub R1 pR1)
  -- adrp x26, 0x1000000
  let R2 : Bool → RegFile := fun b => (R1 b).write 26#5 0x1000000#64
  have pR2 := pubw_any (R := R1) pR1 26#5 0x1000000#64
  refine xstepR' htl 0xc18 (.adr true (.gpr 26#5) 0xfffffffffffff000#64) R2
    (BitVec.ofNat 64 (0x1001000 + (0xc18 + 4))) rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (by decide) hX2 (fun _ => pc_add4 _ 0xc14 rfl)
    (fun b => by
      rw [exec_adrp _ _ _ 0x1000000#64 rfl (by
        show (BitVec.ofNat 64 (0x1001000 + 0xc14) + 4#64 &&& 0xfffffffffffff000#64) + 0xfffffffffffff000#64 = _
        decide)]
      rw [pc_add4 _ 0xc14 rfl]; rfl) (pub R2 pR2) ?_
  intro h3
  -- add x26, x26, #0x30c
  let R3 : Bool → RegFile := fun b => (R2 b).write 26#5 newStrAddr
  have pR3 := pubw_any (R := R2) pR2 26#5 newStrAddr
  refine xstepR' htl 0xc1c (.addSubImm .W64 .ADD (.gpr 26#5) (.gpr 26#5) 0x30c#12 false) R3
    (BitVec.ofNat 64 (0x1001000 + (0xc1c + 4))) rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (by decide) h3 (fun _ => rfl)
    (fun b => by
      rw [exec_addi _ _ _ _ rfl rfl, pc_add4 _ 0xc1c rfl]
      have e26 : (R2 b).read 26#5 = 0x1000000#64 := rws _ _ _
      dsimp only; rw [e26]; rfl) (pub R3 pR3) ?_
  intro h4
  -- cbz w0 (not taken: `status` returned 1)
  have hx0 : ∀ b, (R3 b).read 0#5 = 1#64 := fun b => by
    simp only [R3, R2, R1]; rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]
    exact h0V b
  refine xstepR' htl 0xc20 (.cbz .W32 false (.gpr 0#5) 0x0000000000000d4c#64) R3 0x1001c24#64 rfl
    (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (by decide) h4 (fun _ => rfl)
    (fun b => by
      rw [cbz_nt]
      · rfl
      · exact hx0 b) (pub R3 pR3) ?_
  intro h5
  -- the next token
  have hmemF : ∀ b, MemFrame (fun a => DrvScratch p a ∨ MainLocals p a) (F b) (V b) := fun b x hx => by
    have hn : ¬ DrvScratch p' x := fun h => hx (Or.inl (by unfold DrvScratch at *; rw [← hsp', ← hlo']; exact h))
    exact ⟨(hV.pv b x).1, (hV.pv b x).2, keepV b x hn⟩
  refine next_tail' hH hE hC he p' rfl h5.good h5.il (fun _ => rfl) h5.low
    (fun b i a1 a2 a24 a27 a19 a23 a28 => ?_) (fun b => ?_) (fun b => ?_) (fun b => ?_)
    (fun b st hst => ?_)
  · show (R3 b).read i = _
    have i20 : 20 ≤ i.toNat := by
      have : i.toNat ≠ 19 := fun e => a19 (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
      omega
    by_cases h26 : i = 26#5
    · subst h26; rw [rws]; exact ((hda b).2.2.2.2.2.2.2.1).symm
    · simp only [R3, R2]; rw [rwn _ _ h26, rwn _ _ h26]
      by_cases h25 : i = 25#5
      · subst h25; rw [rws]; exact ((hda b).2.2.2.2.2.2.1).symm
      · rw [rwn _ _ h25]
        exact csS b i i20 a2 a23 a24 h25 h26 a27 a28
  · show (V b).mem.read64 _ = _
    rw [read64_congr (P := MainFrame p) (fun x hx => keepVW b x hx) _ (fun i hi => hmf 0x70 8 (by decide) i hi)]
    exact hW.l70 b
  · show readLe (V b).mem _ 8 = _
    rw [← hW.l78 b]
    exact readLe_congr fun j hj => keepVW b _ (hmf 0x78 8 (by decide) j hj)
  · exact tokPostM_loc' hH hE (hpm b) (hmemF b) (hosV b) (hV.tp b)
      (((hV.good b).2.2).trans (hF.dit b).symm) (hV.good b).2.1 ((hV.sp b).trans (hsp'.trans (hF.sp b).symm))
      (hV.pv b)
  · obtain ⟨st', v, h1, h2⟩ := fin_rep hH hE hC he hW hZ hF b st hst
    refine ⟨st', v, h1, drvRep_frame hH hC (hdF b) ?_ ?_ h2⟩
    · exact fun x => hV.pv b x
    · exact fun x hx => keepV b x fun h => hx (Or.inr h)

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

theorem sub8_toNat {u : BitVec 64} (h : (u - 8#64).toNat + 8 ≤ 2 ^ 48) :
    (u - 8#64).toNat + 8 = u.toNat := by
  rw [← toNat_add_ofNat _ 8 (by omega), BitVec.sub_add_cancel]

theorem errS_not {x : BitVec 64} (h : ErrStatic x) : ¬ HeapStatic x ∧ ¬ InErrno x := by
  unfold HeapStatic ErrStatic InErrno InRange mallocCtxAddr
    mallocLockAddr mallocReplacedAddr bsslThreadLocalAddr muslTsdAddr tdTsdAddr tdTsdUsedAddr errnoAddr at *
  simp only [BitVec.toNat_ofNat] at h ⊢
  omega

theorem eraseIdx_mid {α : Type} (A B : List α) (k : α) : (A ++ [k] ++ B).eraseIdx A.length = A ++ B := by
  rw [List.append_assoc, List.eraseIdx_append_of_length_le (Nat.le_refl _)]; simp

theorem tab_ne {tab : BitVec 64} {cap j o o' : Nat} (h : tab.toNat + 16 * cap ≤ 2 ^ 48) (hj : j < cap)
    (ho : o < 16) (ho' : o' < 16) (hne : o ≠ o') :
    tab + BitVec.ofNat 64 (16 * j + o) ≠ tab + BitVec.ofNat 64 (16 * j + o') := fun e => by
  have := congrArg BitVec.toNat e
  rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at this
  omega

theorem mid_part {k : State → State} {Q : (Bool → State) → Prop}
    (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    (hO : OsslOk (kernelProgram k) H) (hC : CtxOk (kernelProgram k) H E C)
    {s : Bool → State} (he : TokEntry H E C env p s)
    {kind : Nat} {a : Aead} {K T : Nat} {dir : Bool} {W : Bool → State} {p1 : DrvArgs}
    (hW : SAt H E C env p s W kind a K T dir p1) {u : BitVec 64}
    {Z : Bool → State} {ok : Bool} {q : BitVec 64} {X N : Live} {Q2 : List (BitVec 32)}
    {b2 n2 t2 : Nat} (hZ : FAt H E C env p s W Z kind a K T p1 u ok q X N Q2 b2 n2 t2)
    (h : ∀ F : Bool → State, FinAt H E C env p s W Z F kind a K T p1 ok q X N Q2 b2 n2 t2 →
      XI (drvSec (pFin p p1 K ok q kind a T X N Q2 b2 n2 t2) false) F →
      (∀ b, (F b).pc = 0x1001c10#64) →
      (∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 23#5 → i ≠ 24#5 → i ≠ 25#5 →
        (F b).regs.read i = (W b).regs.read i) →
      (∀ b, (F b).regs.read 0#5 = if ok then 1#64 else 0#64) →
      TReach k (fun b => TokStop (s b)) F Q) :
    TReach k (fun b => TokStop (s b)) Z Q := by
  have htl := tokLike_tokStop s
  let S0 := addMem (addMem (drvSec p false) (InRange u K)) (fun x => ok = true ∧ CtxObj q x)
  let kb : BitVec 64 × Nat := (u - 8#64, max K 1 + 8)
  let Lf : Live := p1.L ++ [kb] ++ X
  let kbR : BitVec 64 → Prop := InRange (u - 8#64) (max K 1 + 8)
  let j := lowestFreePub p.slots
  let ea9 : BitVec 64 := p1.tab + BitVec.ofNat 64 (16 * j + 9)
  have hd := hW.dm
  have ht := tabF_of hH (hd false) hW.e_slots
  have hcx := ctxs_eq (p := p) hW.e_slots
  have hsp' := hW.e_sp
  have hlo' := hW.e_lo
  have pub : ∀ (R : Bool → RegFile), (∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R false).read i = (R true).read i) →
      ∀ i : BitVec 5, ¬ S0.regs i → (R false).read i = (R true).read i :=
    fun R hR i hi => hR i (by simpa [S0, addMem, drvSec] using hi)
  have pZ : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (Z false).regs.read i = (Z true).regs.read i :=
    fun i hi => hZ.xi.low.1 i (by simpa [addMem, drvSec] using hi)
  -- the blocks at `Z`
  have hlZ := fun b => hH.live env Lf p1.R b2 n2 t2 (Z b) (hZ.inv b)
  have hfr := hZ.kfresh false
  have hku : (u - 8#64).toNat + 8 = u.toNat := sub8_toNat (by have := hfr.2.2.2.1; omega)
  have kbF : ∀ x, kbR x → ¬ InLive p1.L x ∧ ¬ env.others x ∧ ¬ InImage x := fun x hx =>
    ⟨(hfr.2.2.2.2 x hx).2.1, (hfr.2.2.2.2 x hx).2.2.1, (hfr.2.2.2.2 x hx).2.2.2⟩
  have dXL : ∀ e ∈ p1.L ++ [kb], ∀ f ∈ X, ∀ x, InRange e.1 e.2 x → ¬ InRange f.1 f.2 x :=
    (List.pairwise_append.1 (hlZ false).1).2.2
  have liveF : ∀ x, InLive Lf x → ¬ env.others x ∧ ¬ InImage x := fun x ⟨e, he, hx⟩ =>
    ⟨(((hlZ false).2 e he).2 x hx).2.1, (((hlZ false).2 e he).2 x hx).2.2⟩
  have inL : ∀ x, InLive p1.L x → InLive Lf x := fun x ⟨e, he, hx⟩ =>
    ⟨e, List.mem_append_left _ (List.mem_append_left _ he), hx⟩
  have inX : ∀ x, InLive X x → InLive Lf x := fun x ⟨e, he, hx⟩ => ⟨e, List.mem_append_right _ he, hx⟩
  have xNk : ∀ x, InLive X x → ¬ kbR x := fun x ⟨f, hf, hx⟩ hk =>
    dXL kb (List.mem_append_right _ (List.mem_singleton.2 rfl)) f hf x hk hx
  have hScr : ∀ b x, DrvScratch p1 x → env.others x ∧ IsRw (W b).mem x := fun b x hx =>
    (hd b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x (Or.inr hx)
  -- the table entry
  have hea9 : InRange (entOf p p1) 16 ea9 := ht.ent 9 (by omega)
  have ea9L : InLive p1.L ea9 := ⟨_, ht.tabL, ht.entT _ hea9⟩
  have ea9X : ¬ InLive X ea9 := fun ⟨f, hf, hx⟩ =>
    dXL _ (List.mem_append_left _ ht.tabL) f hf ea9 (ht.entT _ hea9) hx
  have ea9O : ¬ InLive p1.O ea9 := by
    obtain ⟨-, -, dH, -, dB, -⟩ := hd false
    exact notInO dB (hH.live env p1.L p1.R p1.b p1.n p1.t (W false) dH).1 ht.tabL ht.tabO (ht.entT _ hea9)
  -- the secrets
  have hS0 : ∀ x, S0.mem x → (InLive p1.L x ∧ ¬ InImage x ∧ ¬ env.others x) ∨
      (env.others x ∧ DrvScratch p x) ∨ InRange u K x ∨ (ok = true ∧ CtxObj q x ∧ InLive X x) := by
    intro x hx
    rcases hx with (hx | hx) | ⟨hok, hq⟩
    · rcases drvSec_mem_live hH (hd false) hcx hsp' hlo' hx with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl ⟨h1.1, h1.2.1⟩)
    · exact Or.inr (Or.inr (Or.inl hx))
    · have hX : ctxB q ∈ X := (hZ.xmem _).2 (Or.inr ⟨hok, rfl⟩)
      have hb := ((hlZ false).2 _ (List.mem_append_right _ hX)).1
      have := (ctxObj_block (y := newX q kind a T) hb hq).1
      exact Or.inr (Or.inr (Or.inr ⟨hok, hq, ctxB q, hX, this⟩))
  have uK : ∀ x, InRange u K x → kbR x := fun x hx => by
    show InRange (u - 8#64) (max K 1 + 8) x
    unfold InRange at hx ⊢; have := Nat.le_max_left K 1; omega
  -- mov x0, x24
  let R1 : Bool → RegFile := fun b => (Z b).regs.write 0#5 u
  have pR1 := pubw_any (R := fun b => (Z b).regs) pZ 0#5 u
  refine xstepR' htl 0xbf8 (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 24#5) .LSL 0) R1
    (BitVec.ofNat 64 (0x1001000 + (0xbf8 + 4))) rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (by decide) hZ.xi (fun b => hZ.pc b)
    (fun b => by
      rw [exec_movx _ _ _ rfl rfl, hZ.pc b, pc_add4 _ 0xbf8 rfl]; dsimp only; rw [hZ.x24 b])
    (pub R1 pR1) ?_
  intro h1
  -- bl OPENSSL_free
  let rB : BitVec 64 := BitVec.ofNat 64 (0x1001000 + 0xbfc + 4)
  refine bl_step htl 0xbfc 0x459c#64 osslFreeAddr rfl (by decide) (by decide) (by decide) (by decide)
    h1.good (fun _ => rfl) ?_
  let T1 : Bool → State := fun b => { Z b with regs := R1 b, pc := BitVec.ofNat 64 (0x1001000 + (0xbf8 + 4)) }
  have hX2 : XI S0 (fun b => blS rB osslFreeAddr (T1 b)) :=
    xi_regs' h1 (fun b => (R1 b).write 30#5 rB) osslFreeAddr (fun i hi => by
      simp only [rd_write]; split
      · rfl
      · exact pR1 i (by simpa [S0, addMem, drvSec] using hi))
  obtain ⟨-, -, -, hal0⟩ := stack_facts (hd false)
  rw [hsp'] at hal0
  refine xcall_free hO htl env Lf p1.R b2 n2 t2 (max K 1) p1.L.length p.stackLo u hX2
    (afterClosed_addMem (afterClosed_addMem (afterClosed_drvSec p) _) _) (fun _ => rfl)
    (fun b => by show (Z b).sp.toNat % 16 = 0; rw [hZ.sp b]; exact hal0) rB
    (fun b => rws _ _ _) (by decide) (by decide)
    (fun b => by show ((R1 b).write 30#5 rB).read 0#5 = u; simp only [R1]; rw [rwn _ _ (by decide), rws])
    (fun b => hH.frame env _ _ _ _ _ (Z b) _ (hZ.inv b)
      ⟨fun x => ⟨rfl, rfl⟩, fun x _ _ _ => rfl, rfl, rfl, rfl, rfl⟩)
    (fun x hx => ?_) (fun b => ?_) (fun b x hx => ?_) (fun x hx => ?_) (fun b => ?_) (fun x hx hs => ?_)
    (by simp [blockAt, Lf, kb]) (fun b => hZ.kpre b) (fun x hx hs => ?_) ?_
  · -- the secrets lie in the live blocks or `others`
    rcases hS0 x hx with h1 | h1 | h1 | h1
    · exact Or.inl (inL x h1.1)
    · exact Or.inr h1.1
    · exact Or.inl ⟨kb, List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.2 rfl)), uK x h1⟩
    · exact Or.inl (inX x h1.2.2)
  · -- the stack
    obtain ⟨hs1, hs2, hs3, -⟩ := stack_facts (hd b)
    rw [hsp', hlo'] at hs2; rw [hsp'] at hs3
    refine ⟨by show _ ≤ (Z b).sp.toNat; rw [hZ.sp b]; simp only [osslStackNeed, heapStackNeed, drvStackNeed] at hs2 ⊢; omega,
      by show (Z b).sp.toNat ≤ _; rw [hZ.sp b]; exact hs3, fun x hx => ?_⟩
    have hx' : DrvScratch p1 x := by unfold DrvScratch; rw [hsp', hlo', ← hZ.sp b]; exact hx
    have hpk := hZ.pk b x (Or.inl (hScr b x hx').1)
    exact ⟨isRw_of_pv hpk.1 hpk.2 (hs1 x hx').1, (hs1 x hx').2⟩
  · have hx' : DrvScratch p1 x := by unfold DrvScratch; rw [hsp', hlo', ← hZ.sp b]; exact hx
    exact (hScr b x hx').1
  · have hx' : DrvScratch p x := by unfold DrvScratch; rw [← hZ.sp false]; exact hx
    exact Or.inl (Or.inl (Or.inr hx'))
  · -- the hooks
    intro x hx
    have hdk := ((hd b).2.2.2.2.2.2.1) x hx
    have hT := tabF_of hH (hd b) hW.e_slots
    obtain ⟨-, -, nKI, -, -⟩ := afp_not hH (hd b) hT
    have hm := hZ.mf b x (nKI x (kept_in _ _ (by decide) x hx))
    exact ⟨isReadable_of_pv hm.1 hm.2.1 hdk.1, hm.2.2.trans hdk.2⟩
  · rcases hS0 x hs with h1 | h1 | h1 | h1
    · exact h1.2.1 (hooks_image hx)
    · exact env.others_offImage x h1.1 (hooks_image hx)
    · exact (kbF x (uK x h1)).2.2 (hooks_image hx)
    · exact (liveF x (inX x h1.2.2)).2 (hooks_image hx)
  · -- the prefix is public
    have hk : kbR x := by show InRange (u - 8#64) (max K 1 + 8) x; unfold OsslPrefix InRange at hx; unfold InRange; omega
    rcases hS0 x hs with h1 | h1 | h1 | h1
    · exact (kbF x hk).1 h1.1
    · exact (kbF x hk).2.1 h1.1
    · unfold OsslPrefix InRange at hx; unfold InRange at h1; omega
    · exact xNk x h1.2.2 hk
  -- after `OPENSSL_free`
  intro U hXU hpost hek
  let T2 : Bool → State := fun b => blS rB osslFreeAddr (T1 b)
  have hab := fun b => (hpost b).1.1
  have hpcU : ∀ b, (U b).pc = BitVec.ofNat 64 (0x1001000 + 0xc00) := fun b => by
    rw [(hab b).2.1]; show ((R1 b).write 30#5 rB).read 30#5 = _; rw [rws]
  have hspU : ∀ b, (U b).sp = p.sp := fun b => (hab b).2.2.1.trans (hZ.sp b)
  have csU : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (U b).regs.read i = (Z b).regs.read i :=
    fun b i i1 i2 => by
      rw [(hab b).2.2.2.1 i i1 i2]
      show ((R1 b).write 30#5 rB).read i = _
      have n30 : i ≠ 30#5 := fun e => by rw [e] at i2; simp at i2
      have n0 : i ≠ 0#5 := fun e => by rw [e] at i1; simp at i1
      simp only [R1]; rw [rwn _ _ n30, rwn _ _ n0]
  let v0 : BitVec 64 := if ok then 1#64 else 0#64
  have hx25U : ∀ b, (U b).regs.read 25#5 = v0 := fun b => by
    rw [csU b 25#5 (by decide) (by decide)]; exact hZ.x25 b
  have hx23U : ∀ b, (U b).regs.read 23#5 = entOf p p1 := fun b => by
    rw [csU b 23#5 (by decide) (by decide)]; exact hZ.x23 b
  have pU : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (U false).regs.read i = (U true).regs.read i :=
    fun i hi => hXU.low.1 i (by simpa [S0, addMem, drvSec, Secrets.minusMem] using hi)
  have pub1 : ∀ (R : Bool → RegFile), (∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R false).read i = (R true).read i) →
      ∀ i : BitVec 5, ¬ (S0.minusMem kbR).regs i → (R false).read i = (R true).read i :=
    fun R hR i hi => hR i (by simpa [S0, addMem, drvSec, Secrets.minusMem] using hi)
  -- cmp w25, #0
  let fl := flagsWI .SUBS v0 0x000#12
  refine xstepR htl 0xc00 (.addSubImm .W32 .SUBS .xzr (.gpr 25#5) 0x000#12 false) (fun b => (U b).regs)
    p.sp (BitVec.ofNat 64 (0x1001000 + (0xc00 + 4))) (fun _ => fl) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) hXU hpcU
    (fun b => by
      rw [exec_cmpwI _ _ (Or.inl rfl) _ _ rfl, hx25U b, hpcU b, pc_add4 _ 0xc00 rfl, ← hspU b])
    (pub1 (fun b => (U b).regs) pU) (fun _ => rfl) ?_
  intro h4
  -- mov w0, w25
  let R5 : Bool → RegFile := fun b => (U b).regs.write 0#5 v0
  have pR5 := pubw_any (R := fun b => (U b).regs) pU 0#5 v0
  refine xstepR' htl 0xc04 (.logicalShift .W32 .ORR (.gpr 0#5) .xzr (.gpr 25#5) .LSL 0) R5
    (BitVec.ofNat 64 (0x1001000 + (0xc04 + 4))) rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (by decide) h4 (fun _ => rfl)
    (fun b => by
      rw [exec_movw _ _ _ rfl rfl, pc_add4 _ 0xc04 rfl]; dsimp only; rw [hx25U b]
      have : ((v0.truncate 32).zeroExtend 64 : BitVec 64) = v0 := by
        simp only [v0]; cases ok <;> rfl
      rw [this]) (pub1 R5 pR5) ?_
  intro h5
  -- csinc w8, wzr, wzr, eq
  let R6 : Bool → RegFile := fun b => (R5 b).write 8#5 v0
  have pR6 := pubw_any (R := R5) pR5 8#5 v0
  refine xstepR' htl 0xc08 (.condSelect .W32 .CSINC (.gpr 8#5) .xzr .xzr .EQ) R6
    (BitVec.ofNat 64 (0x1001000 + (0xc08 + 4))) rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (by decide) h5 (fun _ => rfl)
    (fun b => by
      rw [exec_csinczz _ _ _ rfl, pc_add4 _ 0xc08 rfl]; dsimp only
      have : (if ConditionHolds .EQ fl = true then 0#64 else 1#64) = v0 := by
        simp only [fl, v0]; cases ok <;> decide
      rw [this]) (pub1 R6 pR6) ?_
  intro h6
  -- strb w8, [x23, #9]
  have rwZ : ∀ b x, InLive p1.L x → IsRw (Z b).mem x := fun b x ⟨e, he, hx⟩ =>
    (((hlZ b).2 e (List.mem_append_left _ (List.mem_append_left _ he))).2 x hx).1
  have pkU : ∀ b x, env.others x ∨ (InLive Lf x ∧ ¬ kbR x) →
      (U b).mem.perm x = (Z b).mem.perm x ∧ (U b).mem.vmMeta x = (Z b).mem.vmMeta x :=
    fun b x hx => (hpost b).1.2.2.1 x hx
  have rwU : ∀ b x, InLive p1.L x → IsRw (U b).mem x := fun b x hx => by
    have hk : ¬ kbR x := fun hk => (kbF x hk).1 hx
    have := pkU b x (Or.inr ⟨inL x hx, hk⟩)
    exact isRw_of_pv this.1 this.2 (rwZ b x hx)
  let v8 : BitVec 8 := if ok then 1#8 else 0#8
  refine xstepStr htl 0xc0c .B8 (.gpr 8#5) (.Offset (.gpr 23#5) 9#64) ea9 (fun _ => v0) rfl (by decide)
    (by decide) (by decide) h6 (fun _ => rfl)
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((23#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      show ((R6 b).read 23#5 + _, _) = _
      simp only [R6, R5]
      rw [rwn _ _ (by decide), rwn _ _ (by decide), hx23U b]
      unfold entOf; rw [ea9'])
    (fun b i hi => by
      have : i = 0 := by simp [MemWidth.bytes] at hi; omega
      subst this
      show IsRw (U b).mem (ea9 + BitVec.ofNat 64 0)
      rw [BitVec.add_zero]
      exact rwU b ea9 ea9L)
    (fun b => by
      simp only [CpuState.readReg64, show ((8#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      show (R6 b).read 8#5 = _
      simp only [R6]; rw [rws]) ?_
  let F : Bool → State := fun b => { U b with regs := R6 b, sp := p.sp, pc := 0x1001c10#64, pstate := fl, mem := (U b).mem.write8 ea9 v8 }
  refine TReach.congr (S' := F) (fun b => by dsimp only; rw [pc_add4 _ 0xc0c rfl]; cases ok <;> rfl) ?_
  have hw1 : ∀ b, IsRw (U b).mem ea9 := fun b => rwU b ea9 ea9L
  have hXF : XI (S0.minusMem kbR) F :=
    xi_store8 h6 ea9 (fun _ => v8) 0x1001c10#64 (fun b => storeOk_of_off (fun i hi => by
        have : i = 0 := by omega
        subst this; rw [BitVec.add_zero]; exact hw1 b)
      (fun i hi => by
        have : i = 0 := by omega
        subst this; rw [BitVec.add_zero]; exact (liveF ea9 (inL ea9 ea9L)).2)) (Or.inl rfl)
  have hcm := pFin_ctxs_mem (K := K) (ok := ok) (q := q) (kind := kind) (a := a) (T := T) (X := X)
    (N := N) (Q2 := Q2) (b2 := b2) (n2 := n2) (t2 := t2) hW.e_slots
  have hsub : (S0.minusMem kbR).Sub (drvSec (pFin p p1 K ok q kind a T X N Q2 b2 n2 t2) false) := by
    refine ⟨fun i h => h, fun i h => h, fun i h => h, fun h => h, fun x hx => ?_⟩
    obtain ⟨hx, hnk⟩ := hx
    rcases hx with ((⟨y, hy, hq⟩ | hs) | hu) | ⟨hok, hq⟩
    · exact Or.inl ⟨y, (hcm y).2 (Or.inl (by rw [hcx]; exact hy)), hq⟩
    · refine Or.inr ?_
      unfold DrvScratch at hs ⊢
      show stackBelow p1.stackLo p1.sp x
      rw [hsp', hlo']; exact hs
    · exact absurd (uK x hu) hnk
    · exact Or.inl ⟨newX q kind a T, (hcm _).2 (Or.inr ⟨hok, rfl⟩), hq⟩
  -- memory facts
  have hFp : ∀ b x, (F b).mem.perm x = (U b).mem.perm x ∧ (F b).mem.vmMeta x = (U b).mem.vmMeta x :=
    fun b x => write8_pv v8 (hw1 b) x
  have hFb : ∀ b x, x ≠ ea9 → (F b).mem.read8 x = (U b).mem.read8 x := fun b x hx => by
    show ((U b).mem.write8 ea9 v8).read8 x = _
    rw [read8_write8, if_neg hx]
  have hcfp : ∀ b x, HeapCallFp env Lf p.stackLo (T2 b) kbR x → AFp env p1 (entOf p p1) x :=
    fun b x hx => by
      rcases hx with ⟨h1, h2, h3⟩ | h1 | h1 | h1 | h1
      · exact Or.inl ⟨fun h => h1 (inL x h), h2, h3⟩
      · exact Or.inr (Or.inl h1)
      · refine Or.inr (Or.inr (Or.inl ?_))
        unfold DrvScratch; rw [hsp', hlo']
        have e : (T2 b).sp = p.sp := hZ.sp b
        rw [e] at h1; exact h1
      · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
      · exact Or.inl (kbF x h1)
  have nHC : ∀ b x, InLive Lf x → ¬ kbR x → ¬ HeapCallFp env Lf p.stackLo (T2 b) kbR x :=
    fun b x hL hk hx => by
      have hlo := liveF x hL
      rcases hx with ⟨h1, -, -⟩ | h1 | h1 | h1 | h1
      · exact h1 hL
      · exact hlo.2 (heapStatic_image h1)
      · have e : (T2 b).sp = p.sp := hZ.sp b
        rw [e] at h1
        have : DrvScratch p1 x := by unfold DrvScratch; rw [hsp', hlo']; exact h1
        exact hlo.1 (hScr b x this).1
      · exact hlo.2 (errno_image h1)
      · exact hk h1
  have keepF : ∀ b x, InLive Lf x → ¬ kbR x → x ≠ ea9 →
      (F b).mem.perm x = (Z b).mem.perm x ∧ (F b).mem.vmMeta x = (Z b).mem.vmMeta x ∧
        (F b).mem.read8 x = (Z b).mem.read8 x := fun b x hL hk hne => by
    have hu := (hpost b).1.2.1 x (nHC b x hL hk)
    exact ⟨(hFp b x).1.trans hu.1, (hFp b x).2.trans hu.2.1, (hFb b x hne).trans hu.2.2⟩
  have jcap : j < p1.cap := by have := ht.jlt; have := ht.jle; omega
  have entI : ∀ i, entOf p p1 + BitVec.ofNat 64 i = p1.tab + BitVec.ofNat 64 (16 * j + i) := fun i => by
    unfold entOf; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have entK : ∀ b o, o < 16 → o ≠ 9 →
      (F b).mem.read8 (p1.tab + BitVec.ofNat 64 (16 * j + o)) =
        (Z b).mem.read8 (p1.tab + BitVec.ofNat 64 (16 * j + o)) := fun b o ho h9 => by
    have hin : InLive p1.L (p1.tab + BitVec.ofNat 64 (16 * j + o)) := ⟨_, ht.tabL, ht.entT _ (ht.ent o ho)⟩
    exact (keepF b _ (inL _ hin) (fun hk => (kbF _ hk).1 hin) (tab_ne ht.t48 jcap ho (by omega) h9)).2.2
  have hab' := hab
  refine h F ⟨fun b => (hab' b).1, fun b => rfl, fun b => (hek b).2.trans (hZ.xi.good b).2.2,
    fun b x hx => ?_, fun b x hx => ?_, fun b => (hek b).1.1.trans (hZ.tp b), fun b => ?_,
    fun b => ?_, fun b hok => ?_, fun b hok => ?_, fun b => ?_, fun b => ?_,
    fun b => (hpost b).1.2.2.2.2.1, fun b => ?_⟩ (xi_mono hXF hsub) (fun _ => rfl) (fun b i i1 i2 a23 a24 a25 => ?_)
    (fun b => ?_)
  · -- mf
    have hz := hZ.mf b x hx
    have hu := (hpost b).1.2.1 x (fun h => hx (hcfp b x h))
    have hne : x ≠ ea9 := fun e => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (e ▸ hea9)))))))
    exact ⟨(hFp b x).1.trans (hu.1.trans hz.1), (hFp b x).2.trans (hu.2.1.trans hz.2.1),
      (hFb b x hne).trans (hu.2.2.trans hz.2.2)⟩
  · -- pk
    have hz := hZ.pk b x hx
    have hu : (U b).mem.perm x = (Z b).mem.perm x ∧ (U b).mem.vmMeta x = (Z b).mem.vmMeta x := by
      rcases hx with h | h | h
      · exact pkU b x (Or.inl h)
      · exact (hek b).1.2.1 x h
      · exact pkU b x (Or.inr ⟨inL x h, fun hk => (kbF x hk).1 h⟩)
    exact ⟨(hFp b x).1.trans (hu.1.trans hz.1), (hFp b x).2.trans (hu.2.trans hz.2)⟩
  · -- inv
    have h0 := (hpost b).2
    have e : Lf.eraseIdx p1.L.length = p1.L ++ X := eraseIdx_mid _ _ _
    rw [e] at h0
    have hin : InLive (p1.L ++ X) ea9 := ⟨_, List.mem_append_left _ ht.tabL, ht.entT _ hea9⟩
    exact hH.frame env _ _ _ _ _ (U b) (F b) h0
      ⟨hFp b, fun x hx _ _ => hFb b x (fun e => hx (e ▸ hin)), rfl, rfl, rfl, rfl⟩
  · -- einv
    refine hE.frame env _ _ (Z b) (F b) (hZ.einv b) ⟨fun x hx => ?_, (hek b).1.1⟩
    rcases hx with hs | ⟨e, he, hx⟩
    · have hi := errStatic_image hs
      have hu := (hpost b).1.2.1 x (fun hc => by
        rcases hc with ⟨-, -, h3⟩ | h1 | h1 | h1 | h1
        · exact h3 hi
        · exact (errS_not hs).1 h1
        · have e : (T2 b).sp = p.sp := hZ.sp b
          rw [e] at h1
          have : DrvScratch p1 x := by unfold DrvScratch; rw [hsp', hlo']; exact h1
          exact env.others_offImage x (hScr b x this).1 hi
        · exact (errS_not hs).2 h1
        · exact (kbF x h1).2.2 hi)
      have hne : x ≠ ea9 := fun e => (liveF ea9 (inL ea9 ea9L)).2 (e ▸ hi)
      exact ⟨(hFp b x).1.trans hu.1, (hFp b x).2.trans hu.2.1, (hFb b x hne).trans hu.2.2⟩
    · rcases List.mem_append.1 he with he | he
      · obtain ⟨-, -, -, -, dB, -⟩ := hd false
        have hL : InLive p1.L x := ⟨e, dB.2.2.1 e he, hx⟩
        exact keepF b x (inL x hL) (fun hk => (kbF x hk).1 hL)
          (fun h => ea9O (h ▸ ⟨e, he, hx⟩))
      · have hXe : e ∈ X := (hZ.xmem e).2 (Or.inl he)
        exact keepF b x (inX x ⟨e, hXe, hx⟩) (xNk x ⟨e, hXe, hx⟩) (fun h => ea9X (h ▸ ⟨e, hXe, hx⟩))
  · -- ctx
    obtain ⟨-, hpre, hc⟩ := hZ.ctx b hok
    have hX : ctxB q ∈ X := (hZ.xmem _).2 (Or.inr ⟨hok, rfl⟩)
    have hb := ((hlZ false).2 _ (List.mem_append_right _ hX)).1
    have kc : ∀ x, InRange (q - 8#64) (ctxSize + 8) x →
        (F b).mem.perm x = (Z b).mem.perm x ∧ (F b).mem.vmMeta x = (Z b).mem.vmMeta x ∧
          (F b).mem.read8 x = (Z b).mem.read8 x := fun x hx =>
      keepF b x (inX x ⟨_, hX, hx⟩) (xNk x ⟨_, hX, hx⟩) (fun e => ea9X (e ▸ ⟨_, hX, hx⟩))
    refine ⟨?_, hC.frame env q _ (Z b) (F b) hc fun x hx =>
      kc x (ctxObj_block (y := newX q kind a T) hb hx).1⟩
    rw [← hpre]
    simp only [ctxB] at hb
    exact readLe_congr fun i hi => (kc _ (inRange_off _ _ _ (by omega) (by omega))).2.2
  · -- e0
    rw [← hZ.e0 b hok]
    refine readLe_congr fun i hi => ?_
    rw [entI i]
    exact entK b i (by omega) (by omega)
  · -- e8
    rw [entK b 8 (by omega) (by omega)]
    exact hZ.e8 b
  · -- e9
    show ((U b).mem.write8 ea9 v8).read8 ea9 = _
    rw [read8_write8, if_pos rfl]
  · -- osk
    obtain ⟨-, -, -, o1, -, -, o2, o3, o4, o5⟩ := (hpost b).1
    exact ⟨o1, o2, o3, o4, o5⟩
  · -- registers
    show (R6 b).read i = _
    have n8 : i ≠ 8#5 := fun e => by rw [e] at i1; simp at i1
    have n0 : i ≠ 0#5 := fun e => by rw [e] at i1; simp at i1
    simp only [R6, R5]
    rw [rwn _ _ n8, rwn _ _ n0, csU b i i1 i2]
    exact hZ.keep b i i1 i2 a23 a24 a25
  · show (R6 b).read 0#5 = _
    simp only [R6, R5]
    rw [rwn _ _ (by decide), rws]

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

/-- The state at the branch on the kind, relative to `W` (`bl secret`). -/
structure CAt (H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (E : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (env : HeapEnv) (p : DrvArgs) (s W Y : Bool → State) (K : Nat) (p1 : DrvArgs) (u : BitVec 64)
    (kind : Nat) : Prop where
  xi : XI (addMem (drvSec p false) (InRange u K)) Y
  sp : ∀ b, (Y b).sp = p.sp
  x23 : ∀ b, (Y b).regs.read 23#5 = entOf p p1
  x24 : ∀ b, (Y b).regs.read 24#5 = u
  keep : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 23#5 → i ≠ 24#5 →
    (Y b).regs.read i = (W b).regs.read i
  inv : ∀ b, H env (p1.L ++ [(u - 8#64, max K 1 + 8)]) p1.R (p1.b - mallocPhysCost (max K 1 + 8))
    (p1.n - mapCountCost (max K 1 + 8)) (p1.t - mapByteCost (max K 1 + 8)) (Y b)
  einv : ∀ b, E env p1.O p1.Q (Y b)
  fresh : ∀ b, FreshBlock env.others p1.L (Y b).mem (u - 8#64) (max K 1 + 8)
  pre : ∀ b, readLe (Y b).mem (u - 8#64) 8 = max K 1
  bytes : ∀ b, readBytes (Y b).mem u K = ((s b).os.fs.stdin.drop p.pos).take K
  mf : ∀ b, MemFrame (AFp env p1 (entOf p p1)) (W b) (Y b)
  pk : ∀ b, PermKept (fun x => env.others x ∨ InImage x ∨ InLive p1.L x) (W b) (Y b)
  tp : ∀ b, (Y b).tpidrEl0 = (W b).tpidrEl0
  e8 : ∀ b, (Y b).mem.read8 (p1.tab + BitVec.ofNat 64 (16 * lowestFreePub p.slots + 8)) =
    if kind = 0 then 1#8 else 0#8
  stdin : ∀ b, (Y b).os.fs.stdin = (W b).os.fs.stdin
  entries : ∀ b, (Y b).os.fs.entries = (W b).os.fs.entries
  fds : ∀ b fd, fd ≠ 0#64 → (Y b).os.fs.fds fd = (W b).os.fs.fds fd
  fd0 : ∀ b, ∃ e, (W b).os.fs.fds 0#64 = some e ∧ (Y b).os.fs.fds 0#64 = some { e with offset := p.pos + K }
  osk : ∀ b, (Y b).os.brkStart = (W b).os.brkStart ∧ (Y b).os.trace = (W b).os.trace ∧
    (Y b).os.sigActions = (W b).os.sigActions ∧ (Y b).os.sigAltStack = (W b).os.sigAltStack ∧
    (Y b).os.sigMask = (W b).os.sigMask ∧ (Y b).os.sigPending = (W b).os.sigPending

theorem ea8' (x : BitVec 64) (v : Nat) : x + BitVec.ofNat 64 (16 * v) + 8#64 = x + BitVec.ofNat 64 (16 * v + 8) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- `HeapCallFp` of a call at `W` lies in `AFp`. -/
theorem hcfp_afp {W : State} {p1 : DrvArgs} {ent : BitVec 64} (hsp : W.sp = p1.sp) {x : BitVec 64}
    (h : HeapCallFp env p1.L p1.stackLo W (fun _ => False) x) : AFp env p1 ent x := by
  rcases h with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr (Or.inl ?_)); unfold DrvScratch; rw [← hsp]; exact h
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact h.elim

theorem ctx_pre {k : State → State} {St : Bool → State → Prop} {Q : (Bool → State) → Prop}
    (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    (htl : TokLike St)
    {s : Bool → State} {kind : Nat} {a : Aead} {K T : Nat} {dir : Bool} {W : Bool → State}
    {p1 : DrvArgs} {C : HeapEnv → BitVec 64 → Ctx → State → Prop}
    (hW : SAt H E C env p s W kind a K T dir p1) {u : BitVec 64} {Z : Bool → State}
    (hZ : KAt H env p s W Z K p1 u)
    (h : ∀ Y : Bool → State, CAt H E env p s W Y K p1 u kind →
      (∀ b, (Y b).pc = if kind = 0 then 0x1001bb8#64 else 0x1001b70#64) → TReach k St Y Q) :
    TReach k St Z Q := by
  let S := addMem (drvSec p false) (InRange u K)
  have pub : ∀ (R : Bool → RegFile), (∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R false).read i = (R true).read i) →
      ∀ i : BitVec 5, ¬ S.regs i → (R false).read i = (R true).read i :=
    fun R hR i hi => hR i (by simpa [S, addMem, drvSec] using hi)
  have pZ : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (Z false).regs.read i = (Z true).regs.read i :=
    fun i hi => hZ.xi.low.1 i (by simpa [addMem, drvSec] using hi)
  have hd := hW.dm
  have ht := tabF_of hH (hd false) hW.e_slots
  have hsp' := hW.e_sp
  have hlo' := hW.e_lo
  let j := lowestFreePub p.slots
  let ea8 : BitVec 64 := p1.tab + BitVec.ofNat 64 (16 * j + 8)
  have jcap : j < p1.cap := by have := ht.jlt; have := ht.jle; omega
  have hcfp : ∀ b x, HeapCallFp env p1.L p.stackLo (W b) (fun _ => False) x → AFp env p1 (entOf p p1) x :=
    fun b x hx => by
      rw [← hlo'] at hx
      exact hcfp_afp ((hW.sp b).trans hsp'.symm) hx
  -- bytes kept since `W`
  have keptZ : ∀ b x, KeptImg x → (Z b).mem.perm x = (W b).mem.perm x ∧
      (Z b).mem.vmMeta x = (W b).mem.vmMeta x ∧ (Z b).mem.read8 x = (W b).mem.read8 x := fun b x hx => by
    have hT := tabF_of hH (hd b) hW.e_slots
    obtain ⟨-, -, nKI, -, -⟩ := afp_not hH (hd b) hT
    exact hZ.mf b x (fun h => nKI x hx (hcfp b x h))
  -- adrp x8, 0x1011000
  let R1 : Bool → RegFile := fun b => (Z b).regs.write 8#5 0x1011000#64
  have pR1 := pubw_any (R := fun b => (Z b).regs) pZ 8#5 0x1011000#64
  refine xstepR' htl 0xb58 (.adr true (.gpr 8#5) 0x10000#64) R1
    (BitVec.ofNat 64 (0x1001000 + (0xb58 + 4))) rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (by decide) hZ.xi (fun b => hZ.pc b)
    (fun b => by
      rw [exec_adrp _ _ _ 0x1011000#64 rfl (by rw [hZ.pc b]; decide), hZ.pc b]; rfl) (pub R1 pR1) ?_
  intro h1
  -- mov x24, x0
  let R2 : Bool → RegFile := fun b => (R1 b).write 24#5 u
  have pR2 := pubw_any (R := R1) pR1 24#5 u
  refine xstepR' htl 0xb5c (.logicalShift .W64 .ORR (.gpr 24#5) .xzr (.gpr 0#5) .LSL 0) R2
    (BitVec.ofNat 64 (0x1001000 + (0xb5c + 4))) rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (by decide) h1 (fun _ => rfl)
    (fun b => by
      rw [exec_movx _ _ _ rfl rfl, pc_add4 _ 0xb5c rfl]
      have e0 : (R1 b).read 0#5 = u := by rw [rwn _ _ (by decide)]; exact hZ.x0 b
      dsimp only; rw [e0]) (pub R2 pR2) ?_
  intro h2
  -- ldr x8, [x8, #8]
  have hrwS : ∀ b, RwN (Z b).mem slotsAddr 8 := fun b i hi =>
    (hZ.xi.envok b).2.1 _ (wimg_slots i (by omega))
  have hvS : ∀ b, (Z b).mem.read64 slotsAddr = p1.tab := fun b => by
    apply BitVec.eq_of_toNat_eq
    rw [readLe_read64, ← (hd b).2.2.2.2.2.2.2.2.1]
    exact readLe_congr fun i hi => (keptZ b _ (kept_in _ _ (by decide) _
      (inRange_off _ _ _ hi (by decide)))).2.2
  refine tstepLdr (BitVec.ofNat 64 (0x1001000 + 0xb60)) 0xb60 .W64 .X64 8#5 (.Offset (.gpr 8#5) 8#64)
    slotsAddr (fun _ => p1.tab) rfl rfl (by decide) (by decide) rfl h2.good (fun _ => rfl)
    (fun b => not_stop htl (h2.good b).2.1
      (by show BitVec.ofNat 64 (0x1001000 + (0xb5c + 4)) ≠ loopHead; decide)
      (by show BitVec.ofNat 64 (0x1001000 + (0xb5c + 4)) ≠ mainEpilogue; decide))
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((8#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      show ((R2 b).read 8#5 + _, _) = _
      simp only [R2, R1]; rw [rwn _ _ (by decide), rws]; rfl)
    (fun b => canRead_rw (hrwS b))
    (fun b => by simp only [ldVal, Mem.readSized]; exact hvS b) ?_
  let R3 : Bool → RegFile := fun b => (R2 b).write 8#5 p1.tab
  have pR3 := pubw_any (R := R2) pR2 8#5 p1.tab
  have h3 := xi_regs' h2 R3 (BitVec.ofNat 64 (0x1001000 + 0xb60) + 4#64) (pub R3 pR3)
  -- add x23, x8, x23, lsl #4
  have hj59 : j < 2 ^ 59 := by have := ht.t48; omega
  have hx23W : ∀ b, (W b).regs.read 23#5 = BitVec.ofNat 64 j := hW.x23
  let R4 : Bool → RegFile := fun b => (R3 b).write 23#5 (entOf p p1)
  have pR4 := pubw_any (R := R3) pR3 23#5 (entOf p p1)
  refine xstepR' htl 0xb64 (.addSubShift .W64 .ADD (.gpr 23#5) (.gpr 8#5) (.gpr 23#5) .LSL 4) R4
    (BitVec.ofNat 64 (0x1001000 + (0xb64 + 4))) rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (by decide) h3 (fun _ => pc_add4 _ 0xb60 rfl)
    (fun b => by
      rw [exec_addlsl' _ _ _ _ _ rfl rfl rfl, pc_add4 _ 0xb60 rfl, pc_add4 _ 0xb64 rfl]
      have e8 : (R3 b).read 8#5 = p1.tab := rws _ _ _
      have e23 : (R3 b).read 23#5 = BitVec.ofNat 64 j := by
        simp only [R3, R2, R1]; rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide),
          hZ.keep b 23#5 (by decide) (by decide)]; exact hx23W b
      dsimp only; rw [e8, e23, shl4 j hj59]; rfl) (pub R4 pR4) ?_
  intro h4
  -- strb w25, [x23, #8]
  have hx25 : ∀ b, (R4 b).read 25#5 = if kind = 0 then 1#64 else 0#64 := fun b => by
    simp only [R4, R3, R2, R1]
    rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide),
      hZ.keep b 25#5 (by decide) (by decide)]
    exact hW.x25 b
  have hlZ := fun b => hH.live env _ _ _ _ _ (Z b) (hZ.inv b)
  have hea8 : InRange (entOf p p1) 16 ea8 := ht.ent 8 (by omega)
  have ea8L : InLive p1.L ea8 := ⟨_, ht.tabL, ht.entT _ hea8⟩
  have rwZ8 : ∀ b, IsRw (Z b).mem ea8 := fun b =>
    (((hlZ b).2 _ (List.mem_append_left _ ht.tabL)).2 ea8 (ht.entT _ hea8)).1
  have ni8 : ¬ InImage ea8 :=
    (((hlZ false).2 _ (List.mem_append_left _ ht.tabL)).2 ea8 (ht.entT _ hea8)).2.2
  let v8 : BitVec 8 := if kind = 0 then 1#8 else 0#8
  refine xstepStr htl 0xb68 .B8 (.gpr 25#5) (.Offset (.gpr 23#5) 8#64) ea8
    (fun _ => if kind = 0 then 1#64 else 0#64) rfl (by decide) (by decide) (by decide) h4 (fun _ => rfl)
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((23#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      show ((R4 b).read 23#5 + _, _) = _
      simp only [R4]; rw [rws]; unfold entOf; rw [ea8'])
    (fun b i hi => by
      have : i = 0 := by simp [MemWidth.bytes] at hi; omega
      subst this
      show IsRw (Z b).mem (ea8 + BitVec.ofNat 64 0)
      rw [BitVec.add_zero]; exact rwZ8 b)
    (fun b => by
      simp only [CpuState.readReg64, show ((25#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      exact hx25 b) ?_
  let Y5 : Bool → State := fun b => { Z b with regs := R4 b, pc := BitVec.ofNat 64 (0x1001000 + 0xb6c), mem := (Z b).mem.write8 ea8 v8 }
  refine TReach.congr (S' := Y5) (fun b => by
    dsimp only; rw [pc_add4 _ 0xb68 rfl]; by_cases hk : kind = 0 <;> simp only [Y5, v8, hk, ↓reduceIte] <;> rfl) ?_
  have h5 : XI S Y5 := xi_store8 h4 ea8 (fun _ => v8) _ (fun b => storeOk_of_off (fun i hi => by
        have : i = 0 := by omega
        subst this; rw [BitVec.add_zero]; exact rwZ8 b)
      (fun i hi => by
        have : i = 0 := by omega
        subst this; rw [BitVec.add_zero]; exact ni8)) (Or.inl rfl)
  -- cbz w19
  have hk2 := hW.kle2
  have hx19 : ∀ b, (R4 b).read 19#5 = BitVec.ofNat 64 kind := fun b => by
    simp only [R4, R3, R2, R1]
    rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide),
      hZ.keep b 19#5 (by decide) (by decide)]
    exact hW.x19 b
  let pcK : BitVec 64 := if kind = 0 then 0x1001bb8#64 else 0x1001b70#64
  refine xstepR' htl 0xb6c (.cbz .W32 false (.gpr 19#5) 0x4c#64) R4 pcK rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) h5 (fun _ => rfl)
    (fun b => by
      rw [exec_cbz32]
      have e : (Y5 b).regs.read 19#5 = BitVec.ofNat 64 kind := hx19 b
      rw [w32_zero _ _ _ e rfl]
      have : kind = 0 ∨ kind = 1 ∨ kind = 2 := by omega
      rcases this with h0 | h0 | h0 <;> subst h0 <;> rfl) (pub R4 pR4) ?_
  intro h6
  have hYp : ∀ b x, ((Z b).mem.write8 ea8 v8).perm x = (Z b).mem.perm x ∧
      ((Z b).mem.write8 ea8 v8).vmMeta x = (Z b).mem.vmMeta x := fun b x => write8_pv v8 (rwZ8 b) x
  have hYb : ∀ b x, x ≠ ea8 → ((Z b).mem.write8 ea8 v8).read8 x = (Z b).mem.read8 x := fun b x hx => by
    rw [read8_write8, if_neg hx]
  have hfr := hZ.fresh false
  have hku : (u - 8#64).toNat + 8 = u.toNat := sub8_toNat (by have := hfr.2.2.2.1; omega)
  have kbF : ∀ x, InRange (u - 8#64) (max K 1 + 8) x → ¬ InLive p1.L x ∧ ¬ env.others x ∧ ¬ InImage x :=
    fun x hx => ⟨(hfr.2.2.2.2 x hx).2.1, (hfr.2.2.2.2 x hx).2.2.1, (hfr.2.2.2.2 x hx).2.2.2⟩
  have kne : ∀ x, InRange (u - 8#64) (max K 1 + 8) x → x ≠ ea8 := fun x hx e => (kbF x hx).1 (e ▸ ea8L)
  refine h _ ⟨h6, fun b => hZ.sp b, fun b => rws _ _ _, fun b => ?_, fun b i i1 i2 a23 a24 => ?_,
    fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_,
    fun b => (hZ.ek b).1, fun b => ?_, fun b => hZ.stdin b, fun b => hZ.entries b, fun b => hZ.fds b,
    fun b => hZ.fd0 b, fun b => hZ.osk b⟩ (fun _ => rfl)
  · show (R4 b).read 24#5 = u
    simp only [R4, R3, R2]; rw [rwn _ _ (by decide), rwn _ _ (by decide), rws]
  · show (R4 b).read i = _
    have n8 : i ≠ 8#5 := fun e => by rw [e] at i1; simp at i1
    simp only [R4, R3, R2, R1]
    rw [rwn _ _ a23, rwn _ _ n8, rwn _ _ a24, rwn _ _ n8]
    exact hZ.keep b i i1 i2
  · exact hH.frame env _ _ _ _ _ (Z b) _ (hZ.inv b) ⟨fun x => hYp b x,
      fun x hx _ _ => hYb b x (fun e => hx (e ▸ ⟨_, List.mem_append_left _ ht.tabL, ht.entT _ hea8⟩)),
      rfl, rfl, rfl, rfl⟩
  · obtain ⟨-, -, dH, dE, dB, -⟩ := hd b
    have hl := hH.live env p1.L p1.R p1.b p1.n p1.t (W b) dH
    refine hE.frame env p1.O p1.Q (W b) _ dE ⟨fun x hx => ?_, (hZ.ek b).1⟩
    have hscr : ∀ x, stackBelow p.stackLo (W b).sp x → env.others x := fun x h1 => by
      have : DrvScratch p1 x := by unfold DrvScratch; rw [hsp', hlo', ← hW.sp b]; exact h1
      exact ((hd b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x (Or.inr this)).1
    have hz : ¬ HeapCallFp env p1.L p.stackLo (W b) (fun _ => False) x := fun hc => by
      rcases hx with hs | ⟨e, he, hxe⟩
      · have hi := errStatic_image hs
        rcases hc with ⟨-, -, h3⟩ | h1 | h1 | h1 | h1
        · exact h3 hi
        · exact (errS_not hs).1 h1
        · exact env.others_offImage x (hscr x h1) hi
        · exact (errS_not hs).2 h1
        · exact h1
      · have hL : InLive p1.L x := ⟨e, dB.2.2.1 e he, hxe⟩
        obtain ⟨e', he', hx'⟩ := hL
        have hlo := ((hl.2 e' he').2 x hx')
        rcases hc with ⟨h1, -, -⟩ | h1 | h1 | h1 | h1
        · exact h1 ⟨e', he', hx'⟩
        · exact hlo.2.2 (heapStatic_image h1)
        · exact hlo.2.1 (hscr x h1)
        · exact hlo.2.2 (errno_image h1)
        · exact h1
    have hne : x ≠ ea8 := fun e => by
      rcases hx with hs | hO
      · exact ni8 (e ▸ errStatic_image hs)
      · exact notInO dB hl.1 ht.tabL ht.tabO (ht.entT _ hea8) (e ▸ hO)
    have hzz := hZ.mf b x hz
    exact ⟨(hYp b x).1.trans hzz.1, (hYp b x).2.trans hzz.2.1, (hYb b x hne).trans hzz.2.2⟩
  · obtain ⟨f1, f2, f3, f4, f5⟩ := hZ.fresh b
    exact ⟨f1, f2, f3, f4, fun x hx => ⟨isRw_of_pv (hYp b x).1 (hYp b x).2 (f5 x hx).1, (f5 x hx).2⟩⟩
  · rw [← hZ.pre b]
    exact readLe_congr fun i hi => hYb b _ (kne _ (inRange_off _ _ _ (by omega)
      (by have := hfr.2.2.2.1; omega)))
  · rw [← hZ.bytes b]
    unfold readBytes
    refine List.map_congr_left fun i hi => ?_
    have hi' := List.mem_range.1 hi
    refine hYb b _ (kne _ ?_)
    have hb := hfr.2.2.2.1
    have hm : K ≤ max K 1 := Nat.le_max_left K 1
    unfold InRange
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  · intro x hx
    have hz := hZ.mf b x (fun h => hx (hcfp b x h))
    have hne : x ≠ ea8 := fun e => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (e ▸ hea8)))))))
    exact ⟨(hYp b x).1.trans hz.1, (hYp b x).2.trans hz.2.1, (hYb b x hne).trans hz.2.2⟩
  · intro x hx
    have hz : (Z b).mem.perm x = (W b).mem.perm x ∧ (Z b).mem.vmMeta x = (W b).mem.vmMeta x := by
      rcases hx with h | h | h
      · exact hZ.pk b x (Or.inl h)
      · exact (hZ.ek b).2.1 x h
      · exact hZ.pk b x (Or.inr h)
    exact ⟨(hYp b x).1.trans hz.1, (hYp b x).2.trans hz.2⟩
  · show ((Z b).mem.write8 ea8 v8).read8 ea8 = _
    rw [read8_write8, if_pos rfl]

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

theorem apiPre_key {s : State} {pp : ApiArgs} {sh : Shape}
    (hins : sh.ins = [pp.key]) (houts : sh.outs = []) (hcells : sh.cells = []) (harr : sh.arrays = [])
    (hfree : sh.free = []) (hneed : sh.need = ctxStackNeed) (hlen : sh.args.length ≤ 8)
    (h1 : H env pp.L pp.R pp.b pp.n pp.t s) (h2 : E env pp.O pp.Q s) (h3 : ∀ e ∈ pp.O, e ∈ pp.L)
    (h4 : apiPhys pp sh ≤ pp.b) (h5 : apiCount pp sh ≤ pp.n) (h6 : apiBytes pp sh ≤ pp.t)
    (h7 : 400 ≤ pp.R) (h8 : ∀ r ∈ sh.allocs, r ≤ pp.R) (h9 : OsslHooksOff s)
    (hargs : ∀ (i : Nat) (h : i < sh.args.length), s.regs.read (BitVec.ofNat 5 i) = sh.args[i]'h)
    (hk48 : pp.key.1.toNat + pp.key.2 ≤ 2 ^ 48)
    (hkr : ∀ a, InBuf pp.key a → IsReadable s.mem a)
    (hkc : ∀ a, InBuf pp.key a →
      CallerMem env pp.L pp.O a ∧ ¬ stackBelow pp.stackLo s.sp a ∧ ¬ CtxObj pp.q a)
    (hsec : ∀ a, pp.sec.mem a → CallerMem env pp.L pp.O a)
    (hregs : ∀ i : BitVec 5, i.toNat < sh.args.length → ¬ pp.sec.regs i)
    (h30 : ¬ pp.sec.regs 30)
    (hstk : StackOk pp.stackLo ctxStackNeed s)
    (hstko : ∀ a, stackBelow pp.stackLo s.sp a → env.others a) :
    ApiPre H E env pp sh s := by
  have hsab : ∀ a, ¬ StackArgBytes s (sh.args.length - 8) a := fun a h => by
    unfold StackArgBytes InRange at h
    have : sh.args.length - 8 = 0 := by omega
    rw [this] at h; omega
  unfold ApiPre Shape.all
  rw [hins, houts, hcells, harr, hfree, hneed]
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ⟨fun i hi _ _ => hargs i hi, fun j hj => by omega⟩,
    fun x hx => ?_, fun x hx => ?_, by simp, fun x hx a ha => ?_, List.Pairwise.nil,
    fun j hj => by simp at hj, by simp, by simp, by simp, hsec, by simp,
    fun a ha => absurd ha (hsab a), fun i hi _ => hregs i (by omega), h30, hstk, hstko⟩
  · simp at hx; subst hx; exact hk48
  · simp at hx; subst hx; exact hkr
  · simp at hx; subst hx
    obtain ⟨c1, c2, c3⟩ := hkc a ha
    exact ⟨c1, c2, hsab a, c3⟩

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
variable {prog : Program} (hH : HeapOk_v2 prog H)
  {s : Bool → State} {kind : Nat} {a : Aead} {K T : Nat} {dir : Bool} {W : Bool → State}
  {p1 : DrvArgs} (hW : SAt H E C env p s W kind a K T dir p1) {u : BitVec 64} {Y : Bool → State}
  (hY : CAt H E env p s W Y K p1 u kind)
include hH hW hY

theorem cat_hooks (b : Bool) : OsslHooksOff (Y b) := by
  intro x hx
  have hd := hW.dm b
  have hdk := hd.2.2.2.2.2.2.1 x hx
  obtain ⟨-, -, nKI, -, -⟩ := afp_not hH hd (tabF_of hH hd hW.e_slots)
  have hm := hY.mf b x (nKI x (kept_in _ _ (by decide) x hx))
  exact ⟨isReadable_of_pv hm.1 hm.2.1 hdk.1, hm.2.2.trans hdk.2⟩

theorem cat_stack (b : Bool) :
    StackOk p.stackLo ctxStackNeed (Y b) ∧ (∀ x, stackBelow p.stackLo (Y b).sp x → env.others x) := by
  obtain ⟨hs1, hs2, hs3, -⟩ := stack_facts (hW.dm b)
  rw [hW.e_sp, hW.e_lo] at hs2; rw [hW.e_sp] at hs3
  have hscr : ∀ x, stackBelow p.stackLo (Y b).sp x → DrvScratch p1 x := fun x hx => by
    unfold DrvScratch; rw [hW.e_sp, hW.e_lo, ← hY.sp b]; exact hx
  have hScr : ∀ x, DrvScratch p1 x → env.others x := fun x hx =>
    ((hW.dm b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x (Or.inr hx)).1
  refine ⟨⟨by rw [hY.sp b]; simp only [ctxStackNeed, drvStackNeed] at hs2 ⊢; omega,
    by rw [hY.sp b]; exact hs3, fun x hx => ?_⟩, fun x hx => hScr x (hscr x hx)⟩
  have hpk := hY.pk b x (Or.inl (hScr x (hscr x hx)))
  exact ⟨isRw_of_pv hpk.1 hpk.2 (hs1 x (hscr x hx)).1, (hs1 x (hscr x hx)).2⟩

/-- The key block. -/
theorem cat_key :
    (u - 8#64).toNat + 8 = u.toNat ∧ u.toNat + max K 1 ≤ 2 ^ 48 ∧ K ≤ max K 1 ∧
    (∀ x, InRange u K x → InRange (u - 8#64) (max K 1 + 8) x) ∧
    (∀ b x, InRange (u - 8#64) (max K 1 + 8) x →
      IsRw (Y b).mem x ∧ ¬ InLive p1.L x ∧ ¬ env.others x ∧ ¬ InImage x) := by
  have hfr := hY.fresh false
  have hku : (u - 8#64).toNat + 8 = u.toNat := sub8_toNat (by have := hfr.2.2.2.1; omega)
  have hm : K ≤ max K 1 := Nat.le_max_left K 1
  refine ⟨hku, by have := hfr.2.2.2.1; omega, hm, fun x hx => ?_, fun b x hx => (hY.fresh b).2.2.2.2 x hx⟩
  unfold InRange at hx ⊢; omega

/-- The secrets at `CAt`. -/
theorem cat_sec {x : BitVec 64} (hx : (addMem (drvSec p false) (InRange u K)).mem x) :
    (InLive p1.L x ∧ ¬ InLive p1.O x ∧ ¬ env.others x ∧ ¬ InImage x) ∨
      (env.others x ∧ DrvScratch p x) ∨ InRange (u - 8#64) (max K 1 + 8) x := by
  have hcx := ctxs_eq (p := p) hW.e_slots
  rcases hx with (⟨y, hy, hq⟩ | hs) | hu
  · rw [← hcx] at hy
    have h1 := ctxObj_live hH (hW.dm false) hy hq
    obtain ⟨e, he, hxe⟩ := h1.1
    obtain ⟨-, -, dH, -⟩ := hW.dm false
    have hl := (hH.live env p1.L p1.R p1.b p1.n p1.t (W false) dH).2 e he
    exact Or.inl ⟨h1.1, h1.2, (hl.2 x hxe).2.1, (hl.2 x hxe).2.2⟩
  · have hs' : DrvScratch p1 x := by unfold DrvScratch at *; rw [hW.e_sp, hW.e_lo]; exact hs
    exact Or.inr (Or.inl ⟨((hW.dm false).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x (Or.inr hs')).1, hs⟩)
  · exact Or.inr (Or.inr ((cat_key hH hW hY).2.2.2.1 x hu))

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

theorem eq_cmp0 (x : BitVec 64) : ConditionHolds .EQ (cmp64 x 0#64) = decide (x = 0#64) := by
  have := cmp64_z' x 0#64
  simp only [ConditionHolds] at *
  exact this

theorem entOf_off {p p1 : DrvArgs} (ht : TabF env p p1) {x : BitVec 64}
    (hx : ¬ InRange (entOf p p1) 16 x) : Off x (entOf p p1) 8 := by
  refine off_of_ne fun i hi e => hx ?_
  rw [e, entI' p p1 i]
  have := ht.ent i (by omega)
  exact this
where
  entI' (p p1 : DrvArgs) (i : Nat) :
      entOf p p1 + BitVec.ofNat 64 i = p1.tab + BitVec.ofNat 64 (16 * lowestFreePub p.slots + i) := by
    unfold entOf; rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- The `new:` call's parameter. -/
def newPP (p p1 : DrvArgs) (u : BitVec 64) (K T : Nat) (a : Aead) : ApiArgs :=
  { sec := { addMem (drvSec p false) (InRange u K) with regs := fun i => (addMem (drvSec p false) (InRange u K)).regs i ∧ ¬ i.toNat < 4 }, L := p1.L ++ [(u - 8#64, max K 1 + 8)], R := p1.R, b := p1.b - mallocPhysCost (max K 1 + 8), n := p1.n - mapCountCost (max K 1 + 8), t := p1.t - mapByteCost (max K 1 + 8), O := p1.O, Q := p1.Q, q := 0#64, ae := a, tagLen := 0, zeroed := false, key := (u, K), nonce := (0#64, 0), ad := (0#64, 0), inp := (0#64, 0), out := (0#64, 0), tag := (0#64, 0), extra := (0#64, 0), cell := 0#64, cell2 := 0#64, iov := [], adv := [], iovAt := 0#64, advAt := 0#64, k1 := T, k2 := 0, ok := false, idx := 0, stackLo := p.stackLo }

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

theorem cx_new0_path {k : State → State} {Q : (Bool → State) → Prop}
    (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    (hC : CtxOk (kernelProgram k) H E C)
    {s : Bool → State} {kind : Nat} {a : Aead} {K T : Nat} {dir : Bool} {W : Bool → State}
    {p1 : DrvArgs} (hW : SAt H E C env p s W kind a K T dir p1) {u : BitVec 64} {Y : Bool → State}
    (hY : CAt H E env p s W Y K p1 u kind) (hk0 : kind = 0)
    (hsp : ∀ b, StdinPos p (s b))
    (hpc : ∀ b, (Y b).pc = 0x1001bb8#64)
    (h : ∀ (Z' : Bool → State) (ok : Bool) (q : BitVec 64) (X N : Live) (Q2 : List (BitVec 32))
      (b2 n2 t2 : Nat), FAt H E C env p s W Z' kind a K T p1 u ok q X N Q2 b2 n2 t2 →
      TReach k (fun b => TokStop (s b)) Z' Q) :
    TReach k (fun b => TokStop (s b)) Y Q := by
  have htl := tokLike_tokStop s
  let S := addMem (drvSec p false) (InRange u K)
  have pub : ∀ (R : Bool → RegFile), (∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R false).read i = (R true).read i) →
      ∀ i : BitVec 5, ¬ S.regs i → (R false).read i = (R true).read i :=
    fun R hR i hi => hR i (by simpa [S, addMem, drvSec] using hi)
  have pY : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (Y false).regs.read i = (Y true).regs.read i :=
    fun i hi => hY.xi.low.1 i (by simpa [addMem, drvSec] using hi)
  have hd := hW.dm
  have ht := tabF_of hH (hd false) hW.e_slots
  have hK64 : K < 2 ^ 64 := by have := hW.kle; unfold maxLen at this; omega
  have hT64 : T < 2 ^ 64 := by have := hW.tle; unfold maxLen at this; omega
  obtain ⟨hku, hu48, hKm, huK, hkb⟩ := cat_key hH hW hY
  -- the arguments
  have r27 : ∀ b, (Y b).regs.read 27#5 = aeadAddr a := fun b => by
    rw [hY.keep b 27#5 (by decide) (by decide) (by decide) (by decide)]; exact hW.x27 b
  have r28 : ∀ b, (Y b).regs.read 28#5 = BitVec.ofNat 64 K := fun b => by
    rw [hY.keep b 28#5 (by decide) (by decide) (by decide) (by decide)]; exact hW.x28 b
  have r26 : ∀ b, (Y b).regs.read 26#5 = BitVec.ofNat 64 T := fun b => by
    rw [hY.keep b 26#5 (by decide) (by decide) (by decide) (by decide)]; exact hW.x26 b
  let R1 : Bool → RegFile := fun b => (Y b).regs.write 0#5 (aeadAddr a)
  have pR1 := pubw_any (R := fun b => (Y b).regs) pY 0#5 (aeadAddr a)
  refine xstepR' htl 0xbb8 (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 27#5) .LSL 0) R1
    (BitVec.ofNat 64 (0x1001000 + (0xbb8 + 4))) rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (by decide) hY.xi (fun b => hpc b)
    (fun b => by rw [exec_movx _ _ _ rfl rfl, hpc b, pc_add4 _ 0xbb8 rfl]; dsimp only; rw [r27 b])
    (pub R1 pR1) ?_
  intro h1
  let R2 : Bool → RegFile := fun b => (R1 b).write 1#5 u
  have pR2 := pubw_any (R := R1) pR1 1#5 u
  refine xstepR' htl 0xbbc (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 24#5) .LSL 0) R2
    (BitVec.ofNat 64 (0x1001000 + (0xbbc + 4))) rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (by decide) h1 (fun _ => rfl)
    (fun b => by
      rw [exec_movx _ _ _ rfl rfl, pc_add4 _ 0xbbc rfl]
      have e : (R1 b).read 24#5 = u := by rw [rwn _ _ (by decide)]; exact hY.x24 b
      dsimp only; rw [e]) (pub R2 pR2) ?_
  intro h2
  let R3 : Bool → RegFile := fun b => (R2 b).write 2#5 (BitVec.ofNat 64 K)
  have pR3 := pubw_any (R := R2) pR2 2#5 (BitVec.ofNat 64 K)
  refine xstepR' htl 0xbc0 (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 28#5) .LSL 0) R3
    (BitVec.ofNat 64 (0x1001000 + (0xbc0 + 4))) rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (by decide) h2 (fun _ => rfl)
    (fun b => by
      rw [exec_movx _ _ _ rfl rfl, pc_add4 _ 0xbc0 rfl]
      have e : (R2 b).read 28#5 = BitVec.ofNat 64 K := by
        simp only [R2, R1]; rw [rwn _ _ (by decide), rwn _ _ (by decide)]; exact r28 b
      dsimp only; rw [e]) (pub R3 pR3) ?_
  intro h3
  let R4 : Bool → RegFile := fun b => (R3 b).write 3#5 (BitVec.ofNat 64 T)
  have pR4 := pubw_any (R := R3) pR3 3#5 (BitVec.ofNat 64 T)
  refine xstepR' htl 0xbc4 (.logicalShift .W64 .ORR (.gpr 3#5) .xzr (.gpr 26#5) .LSL 0) R4
    (BitVec.ofNat 64 (0x1001000 + (0xbc4 + 4))) rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (by decide) h3 (fun _ => rfl)
    (fun b => by
      rw [exec_movx _ _ _ rfl rfl, pc_add4 _ 0xbc4 rfl]
      have e : (R3 b).read 26#5 = BitVec.ofNat 64 T := by
        simp only [R3, R2, R1]; rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]
        exact r26 b
      dsimp only; rw [e]) (pub R4 pR4) ?_
  intro h4
  -- bl EVP_AEAD_CTX_new
  let r : BitVec 64 := BitVec.ofNat 64 (0x1001000 + 0xbc8 + 4)
  refine bl_step htl 0xbc8 0x35ac#64 ctxNewAddr rfl (by decide) (by decide) (by decide) (by decide)
    h4.good (fun _ => rfl) ?_
  let Y4 : Bool → State := fun b => { Y b with regs := R4 b, pc := BitVec.ofNat 64 (0x1001000 + (0xbc4 + 4)) }
  have hX : XI S (fun b => blS r ctxNewAddr (Y4 b)) :=
    xi_regs' h4 (fun b => (R4 b).write 30#5 r) ctxNewAddr (fun i hi => by
      simp only [rd_write]; split
      · rfl
      · exact pR4 i (by simpa [S, addMem, drvSec] using hi))
  let pp := newPP p p1 u K T a
  have hargs : ∀ b (i : Nat) (hi : i < (newShape pp).args.length),
      (blS r ctxNewAddr (Y4 b)).regs.read (BitVec.ofNat 5 i) = (newShape pp).args[i]'hi := by
    intro b i hi
    have h4' : i < 4 := hi
    show ((R4 b).write 30#5 r).read (BitVec.ofNat 5 i) = _
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · simp only [R4, R3, R2, R1]
      rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rws]; rfl
    · simp only [R4, R3, R2]
      rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rws]; rfl
    · simp only [R4, R3]
      rw [rwn _ _ (by decide), rwn _ _ (by decide), rws]; rfl
    · simp only [R4]
      rw [rwn _ _ (by decide), rws]; rfl
  have hlow : LowEq pp.sec (blS r ctxNewAddr (Y4 false)) (blS r ctxNewAddr (Y4 true)) :=
    lowEq_pubRegs (fun i => i.toNat < 4) (fun i hi => by
      have e : BitVec.ofNat 5 i.toNat = i := by simp
      have h1 := hargs false i.toNat hi
      have h2 := hargs true i.toNat hi
      rw [e] at h1 h2
      exact h1.trans h2.symm) hX.low
  have hOL : ∀ e ∈ p1.O, e ∈ p1.L := fun e he => (hd false).2.2.2.2.1.2.2.1 e he
  obtain ⟨-, -, -, hal0⟩ := stack_facts (hd false)
  rw [hW.e_sp] at hal0
  refine xcallOut (hC.new env) pp htl hX (fun _ => rfl)
    (fun b => by show (Y b).sp.toNat % 16 = 0; rw [hY.sp b]; exact hal0) r
    (fun b => by show ((R4 b).write 30#5 r).read 30#5 = r; rw [rws]) (by decide) (by decide)
    (fun b => ⟨?_, rfl, hT64⟩) hlow ?_
  · have hst := cat_stack hH hW hY b
    refine apiPre_key rfl rfl rfl rfl rfl rfl (by simp [newShape])
      (hH.frame env _ _ _ _ _ (Y b) _ (hY.inv b) ⟨fun x => ⟨rfl, rfl⟩, fun x _ _ _ => rfl, rfl, rfl, rfl, rfl⟩)
      (hE.frame env _ _ (Y b) _ (hY.einv b) ⟨fun x _ => ⟨rfl, rfl, rfl⟩, rfl⟩)
      (fun e he => List.mem_append_left _ (hOL e he)) ?_ ?_ ?_ hW.r_R.1
      (fun x hx => by simp [newShape] at hx; subst hx; exact hW.r_R.2.2)
      (cat_hooks hH hW hY b) (hargs b) (by show u.toNat + K ≤ 2 ^ 48; omega)
      (fun x hx => isReadable_of_rw (hkb b x (huK x hx)).1)
      (fun x hx => ⟨Or.inl ⟨⟨_, List.mem_append_right _ (List.mem_singleton.2 rfl), huK x hx⟩,
        fun ⟨e, he, hxe⟩ => (hkb b x (huK x hx)).2.1 ⟨e, hOL e he, hxe⟩⟩,
        fun hs => (hkb b x (huK x hx)).2.2.1 (hst.2 x hs), fun hq => hq.1 rfl⟩)
      (fun x hx => ?_) (fun i hi hr => hr.2 hi) (fun hr => absurd hr.1.1 (by decide)) hst.1 hst.2
    · have := hW.r_phys
      simp only [apiPhys, apiFirst, newShape, errIfFirst, pp, newPP, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil] at this ⊢
      split <;> split at this <;> omega
    · have := hW.r_count
      simp only [apiCount, apiFirst, newShape, errIfFirst, pp, newPP, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil] at this ⊢
      split <;> split at this <;> omega
    · have := hW.r_bytes
      simp only [apiBytes, apiFirst, newShape, errIfFirst, pp, newPP, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil] at this ⊢
      split <;> split at this <;> omega
    · rcases cat_sec hH hW hY hx with h1 | h1 | h1
      · obtain ⟨e, he, hxe⟩ := h1.1
        exact Or.inl ⟨⟨e, List.mem_append_left _ he, hxe⟩, h1.2.1⟩
      · exact Or.inr h1.1
      · exact Or.inl ⟨⟨_, List.mem_append_right _ (List.mem_singleton.2 rfl), h1⟩,
          fun ⟨e, he, hxe⟩ => (hkb false x h1).2.1 ⟨e, hOL e he, hxe⟩⟩
  intro w U hcs hil hlowU hpost
  let T0 : Bool → State := fun b => blS r ctxNewAddr (Y4 b)
  let q : BitVec 64 := (U false).regs.read 0#5
  have hq : ∀ b, (U b).regs.read 0#5 = q := fun b => by
    cases b
    · rfl
    · exact (hlowU.1 0#5 (by simp [apiSecOut, Secrets.afterCall, pp, newPP, addMem, drvSec])).symm
  let ok : Bool := decide (K = 32 ∧ T ≤ 16)
  have hiff : q ≠ 0#64 ↔ ok = true := by
    have := (hpost false).2.2.1
    exact this
  let Kl : Live := if q = 0#64 then [] else [(q - 8#64, ctxSize + 8)]
  have hap : ∀ b, ApiPost H E env pp (newShape pp) Kl w (T0 b) (U b) := fun b => by
    have := (hpost b).2.2.2.1
    have e : (U b).regs.read 0 = q := hq b
    rw [e] at this
    exact this
  have hctx : ∀ b, q ≠ 0#64 → readLe (U b).mem (q - 8#64) 8 = ctxSize ∧
      C env q ⟨a, bufBytes (T0 b).mem (u, K), effTagLen T, false⟩ (U b) := fun b => by
    have := (hpost b).2.2.2.2
    have e : (U b).regs.read 0 = q := hq b
    rw [e] at this
    exact this
  have hab : ∀ b, AbiReturn (T0 b) (U b) := fun b => (hap b).1.1
  let S' := addMem S (fun x => ok = true ∧ CtxObj q x)
  have hXU : XI S' U := by
    refine xi_after (xi_mono hX ⟨fun i h => h, fun i h => h, fun i h => h, fun h => h,
      fun x h => Or.inl h⟩) hil hlowU ?_ (fun b => ⟨(hpost b).1, (hpost b).2.1⟩) (fun b => (hab b).1)
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i _ => trivial, fun _ => trivial, fun x hx => ?_⟩
    · rcases hi with h | ⟨h18, -⟩
      · exact h.1
      · exact ⟨h18, by simp⟩
    · rcases hi with h | h
      · exact h
      · exact h
    · rcases hx with h | h | h | h | ⟨hq0, hobj⟩
      · exact Or.inl h
      · obtain ⟨x', hx', -⟩ := h; simp [newShape] at hx'
      · refine Or.inl (Or.inl (Or.inr ?_))
        unfold DrvScratch
        have e : (T0 false).sp = p.sp := hY.sp false
        rw [e] at h; exact h
      · exact absurd rfl h.1
      · exact Or.inr ⟨hiff.1 hq0, hobj⟩
  have hpcU : ∀ b, (U b).pc = BitVec.ofNat 64 (0x1001000 + 0xbcc) := fun b => by
    rw [(hab b).2.1]; show ((R4 b).write 30#5 r).read 30#5 = _; rw [rws]
  have hspU : ∀ b, (U b).sp = p.sp := fun b => (hab b).2.2.1.trans (hY.sp b)
  have csU : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (U b).regs.read i = (Y b).regs.read i :=
    fun b i i1 i2 => by
      rw [(hab b).2.2.2.1 i i1 i2]
      show ((R4 b).write 30#5 r).read i = _
      have n30 : i ≠ 30#5 := fun e => by rw [e] at i2; simp at i2
      have n3 : i ≠ 3#5 := fun e => by rw [e] at i1; simp at i1
      have n2 : i ≠ 2#5 := fun e => by rw [e] at i1; simp at i1
      have n1 : i ≠ 1#5 := fun e => by rw [e] at i1; simp at i1
      have n0 : i ≠ 0#5 := fun e => by rw [e] at i1; simp at i1
      simp only [R4, R3, R2, R1]; rw [rwn _ _ n30, rwn _ _ n3, rwn _ _ n2, rwn _ _ n1, rwn _ _ n0]
  have pU : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (U false).regs.read i = (U true).regs.read i :=
    fun i hi => hXU.low.1 i (by simpa [S', S, addMem, drvSec] using hi)
  have pub' : ∀ (R : Bool → RegFile), (∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R false).read i = (R true).read i) →
      ∀ i : BitVec 5, ¬ S'.regs i → (R false).read i = (R true).read i :=
    fun R hR i hi => hR i (by simpa [S', S, addMem, drvSec] using hi)
  -- cmp x0, #0
  let fl := cmp64 q 0#64
  refine xstepR htl 0xbcc (.addSubImm .W64 .SUBS .xzr (.gpr 0#5) 0#12 false) (fun b => (U b).regs)
    p.sp (BitVec.ofNat 64 (0x1001000 + (0xbcc + 4))) (fun _ => fl) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) hXU hpcU
    (fun b => by rw [exec_cmpi _ _ _ rfl, hq b, hpcU b, pc_add4 _ 0xbcc rfl, ← hspU b]; try rfl)
    (pub' (fun b => (U b).regs) pU) (fun _ => rfl) ?_
  intro hA1
  -- str x0, [x23]
  have x23U : ∀ b, (U b).regs.read 23#5 = entOf p p1 := fun b => by
    rw [csU b 23#5 (by decide) (by decide)]; exact hY.x23 b
  have hlY := fun b => hH.live env _ _ _ _ _ (Y b) (hY.inv b)
  have entL : ∀ i, i < 16 → InLive p1.L (entOf p p1 + BitVec.ofNat 64 i) := fun i hi => by
    rw [entOf_off.entI' p p1 i]; exact ⟨_, ht.tabL, ht.entT _ (ht.ent i hi)⟩
  have entF : ∀ b x, InLive p1.L x → IsRw (Y b).mem x ∧ ¬ env.others x ∧ ¬ InImage x :=
    fun b x ⟨e, he, hxe⟩ => ((hlY b).2 e (List.mem_append_left _ he)).2 x hxe
  have pkU : ∀ b x, env.others x ∨ (InLive pp.L x ∧ ¬ False) →
      (U b).mem.perm x = (Y b).mem.perm x ∧ (U b).mem.vmMeta x = (Y b).mem.vmMeta x :=
    fun b x hx => (hap b).1.2.2.1 x hx
  have inLp : ∀ x, InLive p1.L x → InLive pp.L x := fun x ⟨e, he, hxe⟩ =>
    ⟨e, List.mem_append_left _ he, hxe⟩
  have rwE : ∀ b, RwN (U b).mem (entOf p p1) 8 := fun b i hi => by
    have hL := entL i (by omega)
    have := pkU b _ (Or.inr ⟨inLp _ hL, id⟩)
    exact isRw_of_pv this.1 this.2 (entF b _ hL).1
  refine xstepStr htl 0xbd0 .X64 (.gpr 0#5) (.Offset (.gpr 23#5) 0#64) (entOf p p1) (fun _ => q) rfl
    (by decide) (by decide) (by decide) hA1 (fun _ => rfl)
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((23#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      show ((U b).regs.read 23#5 + _, _) = _
      rw [x23U b, BitVec.add_zero])
    rwE
    (fun b => by
      simp only [CpuState.readReg64, show ((0#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      exact hq b) ?_
  have hA2 := xi_store64 hA1 (entOf p p1) (fun _ => q) (BitVec.ofNat 64 (0x1001000 + 0xbd0) + 4#64)
    (fun b => storeOk_of_off (rwE b) (fun i hi => (entF false _ (entL i (by omega))).2.2)) (Or.inl rfl)
  -- cset w25, ne
  let v25 : BitVec 64 := if ok then 1#64 else 0#64
  let R6 : Bool → RegFile := fun b => (U b).regs.write 25#5 v25
  have pR6 := pubw_any (R := fun b => (U b).regs) pU 25#5 v25
  have hv25 : (if ConditionHolds .EQ fl = true then 0#64 else 1#64) = v25 := by
    simp only [fl, eq_cmp0, v25]
    by_cases hq0 : q = 0#64
    · have hok : ok = false := by
        cases hh : ok
        · rfl
        · exact absurd hq0 (hiff.2 hh)
      simp [hq0, hok]
    · have hok : ok = true := hiff.1 hq0
      simp [hq0, hok]
  refine xstepR' htl 0xbd4 (.condSelect .W32 .CSINC (.gpr 25#5) .xzr .xzr .EQ) R6
    (BitVec.ofNat 64 (0x1001000 + (0xbd4 + 4))) rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (by decide) hA2 (fun _ => pc_add4 _ 0xbd0 rfl)
    (fun b => by
      rw [exec_csinczz _ _ _ rfl, pc_add4 _ 0xbd0 rfl, pc_add4 _ 0xbd4 rfl]
      dsimp only; rw [hv25]) (pub' R6 pR6) ?_
  intro hA3
  -- b 0x1001bf8
  refine xstepR' htl 0xbd8 (.b 0x20#64) R6 0x1001bf8#64 rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (by decide) hA3 (fun _ => rfl)
    (fun b => by
      rw [Q786.exec_b, show BitVec.ofNat 64 (0x1001000 + (0xbd4 + 4)) + 0x20#64 = 0x1001bf8#64 by decide])
    (pub' R6 pR6) ?_
  intro hA4
  let Zf : Bool → State := fun b => { U b with regs := R6 b, sp := p.sp, pc := 0x1001bf8#64, pstate := fl, mem := (U b).mem.write64 (entOf p p1) q }
  show TReach k (fun b => TokStop (s b)) Zf Q
  -- facts for the record
  have wpv : ∀ b x, (Zf b).mem.perm x = (U b).mem.perm x ∧ (Zf b).mem.vmMeta x = (U b).mem.vmMeta x :=
    fun b x => write64_pv q (rwE b) x
  have wrd : ∀ b x, ¬ InRange (entOf p p1) 16 x → (Zf b).mem.read8 x = (U b).mem.read8 x :=
    fun b x hx => read8_write64_off _ _ _ _ (entOf_off ht hx)
  obtain ⟨-, -, -, -, dB, -⟩ := hd false
  have hlW := hH.live env p1.L p1.R p1.b p1.n p1.t (W false) (hd false).2.2.1
  have entP : ∀ x, InRange (entOf p p1) 16 x → InLive p1.L x ∧ ¬ InLive p1.O x ∧ ¬ InImage x :=
    fun x hx => ⟨⟨_, ht.tabL, ht.entT _ hx⟩, notInO dB hlW.1 ht.tabL ht.tabO (ht.entT _ hx),
      (entF false x ⟨_, ht.tabL, ht.entT _ hx⟩).2.2⟩
  have liveP : ∀ b x, InLive pp.L x → IsRw (Y b).mem x ∧ ¬ env.others x ∧ ¬ InImage x :=
    fun b x ⟨e, he, hxe⟩ => ((hlY b).2 e he).2 x hxe
  have hstkO : ∀ b x, stackBelow p.stackLo (T0 b).sp x → env.others x := fun b x hx =>
    (cat_stack hH hW hY b).2 x hx
  have notFp : ∀ b x, InLive pp.L x → ¬ InLive p1.O x →
      ¬ HeapCallFp env pp.L pp.stackLo (T0 b) (fun a => ErrStatic a ∨ InLive pp.O a ∨ CtxObj pp.q a ∨
        ∃ x ∈ (newShape pp).outs ++ (newShape pp).cells.map cellBuf, InBuf x a) x := fun b x hL hO hc => by
    have hl := liveP b x hL
    rcases hc with ⟨h1, -, -⟩ | h1 | h1 | h1 | h1 | h1 | h1 | h1
    · exact h1 hL
    · exact hl.2.2 (heapStatic_image h1)
    · exact hl.2.1 (hstkO b x h1)
    · exact hl.2.2 (errno_image h1)
    · exact hl.2.2 (errStatic_image h1)
    · exact hO h1
    · exact h1.1 rfl
    · obtain ⟨y, hy, -⟩ := h1; simp [newShape] at hy
  have callK : ∀ b x, InLive pp.L x → ¬ InLive p1.O x →
      (U b).mem.perm x = (Y b).mem.perm x ∧ (U b).mem.vmMeta x = (Y b).mem.vmMeta x ∧
        (U b).mem.read8 x = (Y b).mem.read8 x := fun b x hL hO => (hap b).1.2.1 x (notFp b x hL hO)
  have kbL : ∀ x, InRange (u - 8#64) (max K 1 + 8) x → InLive pp.L x := fun x hx =>
    ⟨_, List.mem_append_right _ (List.mem_singleton.2 rfl), hx⟩
  have keyK : ∀ b x, InRange (u - 8#64) (max K 1 + 8) x →
      (Zf b).mem.perm x = (Y b).mem.perm x ∧ (Zf b).mem.vmMeta x = (Y b).mem.vmMeta x ∧
        (Zf b).mem.read8 x = (Y b).mem.read8 x := fun b x hx => by
    have hk := hkb b x hx
    have hO : ¬ InLive p1.O x := fun ⟨e, he, hxe⟩ => hk.2.1 ⟨e, hOL e he, hxe⟩
    have hc := callK b x (kbL x hx) hO
    have hne : ¬ InRange (entOf p p1) 16 x := fun h => hk.2.1 (entP x h).1
    exact ⟨(wpv b x).1.trans hc.1, (wpv b x).2.trans hc.2.1, (wrd b x hne).trans hc.2.2⟩
  have hKl : Kl = if ok then [ctxB q] else [] := by
    by_cases hq0 : q = 0#64
    · have hok : ok = false := by
        cases hh : ok
        · rfl
        · exact absurd hq0 (hiff.2 hh)
      simp only [Kl, hq0, hok, if_true]; rfl
    · have hok : ok = true := hiff.1 hq0
      simp only [Kl, hq0, hok, if_false, if_true]; rfl
  have hfs : ∀ b, (U b).os.fs = (Y b).os.fs := fun b => (hap b).1.2.2.2.2.1
  have hfrK : ∀ b, ∀ e ∈ w.1 ++ Kl, FreshBlock env.others pp.L (U b).mem e.1 e.2 := fun b => (hap b).2.2.1
  have freshE : ∀ b e x, e ∈ w.1 ++ Kl → InRange e.1 e.2 x → ¬ InRange (entOf p p1) 16 x := fun b e x he hx h =>
    ((hfrK b e he).2.2.2.2 x hx).2.1 (inLp x (entP x h).1)
  refine h _ ok q (w.1 ++ Kl) w.1 w.2 (pp.b - apiKeptPhys w.1 Kl) (pp.n - apiKeptCount w.1 Kl)
    (pp.t - apiKeptBytes w.1 Kl) {
      xi := hA4
      pc := fun _ => rfl
      sp := fun _ => rfl
      x23 := fun b => by
        show (R6 b).read 23#5 = _
        simp only [R6]; rw [rwn _ _ (by decide)]; exact x23U b
      x24 := fun b => by
        show (R6 b).read 24#5 = _
        simp only [R6]; rw [rwn _ _ (by decide), csU b 24#5 (by decide) (by decide)]; exact hY.x24 b
      x25 := fun b => by
        show (R6 b).read 25#5 = _
        simp only [R6]; rw [rws]
      keep := fun b i i1 i2 a23 a24 a25 => by
        show (R6 b).read i = _
        simp only [R6]; rw [rwn _ _ a25, csU b i i1 i2]; exact hY.keep b i i1 i2 a23 a24
      inv := fun b => by
        have h0 := (hap b).2.2.2.1
        have e : pp.L ++ w.1 ++ Kl = p1.L ++ [(u - 8#64, max K 1 + 8)] ++ (w.1 ++ Kl) := by
          simp only [pp, newPP, List.append_assoc]
        rw [e] at h0
        refine hH.frame env _ _ _ _ _ (U b) (Zf b) h0
          ⟨wpv b, fun x hx _ _ => wrd b x (fun hr => hx ?_), rfl, rfl, rfl, rfl⟩
        obtain ⟨e', he', hxe⟩ := (entP x hr).1
        exact ⟨e', List.mem_append_left _ (List.mem_append_left _ he'), hxe⟩
      xmem := fun e => by
        rw [hKl]
        by_cases hok : ok = true <;> simp [hok]
      npos := fun e he => ((hfrK false e (List.mem_append_left _ he)).2.1)
      cbN := fun hok hN => by
        have hl := (hH.live env _ _ _ _ _ (U false) (hap false).2.2.2.1).1
        rw [hKl, if_pos hok] at hl
        have := (List.pairwise_append.1 hl).2.2 (ctxB q) (List.mem_append_right _ hN) (ctxB q)
          (List.mem_singleton.2 rfl) (ctxB q).1 (by unfold InRange; simp [ctxB])
        exact this (by unfold InRange; simp [ctxB])
      einv := fun b => by
        refine hE.frame env _ _ (U b) (Zf b) (hap b).2.2.2.2 ⟨fun x hx => ?_, rfl⟩
        refine ⟨(wpv b x).1, (wpv b x).2, wrd b x fun hr => ?_⟩
        have hP := entP x hr
        rcases hx with hs | ⟨e, he, hxe⟩
        · exact hP.2.2 (errStatic_image hs)
        · rcases List.mem_append.1 he with he | he
          · exact hP.2.1 ⟨e, he, hxe⟩
          · exact freshE b e x (List.mem_append_left _ he) hxe hr
      nO := fun hne => (hap false).2.1 hne
      cphys := by
        have := hW.r_phys
        simp only [pp, newPP, apiKeptPhys, apiNFirst, hKl]
        by_cases hok : ok = true <;> by_cases hw : w.1 = [] <;> simp [hok, hw, ctxB] <;> omega
      ccount := by
        simp only [pp, newPP, apiKeptCount, apiNFirst, hKl]
        by_cases hok : ok = true <;> by_cases hw : w.1 = [] <;> simp [hok, hw, ctxB] <;> omega
      cbytes := by
        simp only [pp, newPP, apiKeptBytes, apiNFirst, hKl]
        by_cases hok : ok = true <;> by_cases hw : w.1 = [] <;> simp [hok, hw, ctxB] <;> omega
      kfresh := fun b => by
        obtain ⟨f1, f2, f3, f4, f5⟩ := hY.fresh b
        refine ⟨f1, f2, f3, f4, fun x hx => ⟨?_, (f5 x hx).2⟩⟩
        have hk := keyK b x hx
        exact isRw_of_pv hk.1 hk.2.1 (f5 x hx).1
      kpre := fun b => by
        rw [← hY.pre b]
        exact readLe_congr fun i hi => (keyK b _ (inRange_off _ _ _ (by omega) (by omega))).2.2
      klen := fun b => by
        rcases Nat.eq_zero_or_pos K with hK0 | hK0
        · have := hsp b; unfold StdinPos at this; omega
        · have hb := congrArg List.length (hY.bytes b)
          simp only [readBytes, List.length_map, List.length_range, List.length_take,
            List.length_drop] at hb
          omega
      okspec := by simp [ok]
      ctx := fun b hok => by
        have hq0 : q ≠ 0#64 := hiff.2 hok
        obtain ⟨hpre, hc⟩ := hctx b hq0
        have hKe : ctxB q ∈ w.1 ++ Kl := by rw [hKl, if_pos hok]; simp
        have hfr := hfrK b _ hKe
        have hq8 : (q - 8#64).toNat + 8 = q.toNat := sub8_toNat (by have := hfr.2.2.2.1; simp only [ctxB] at this; omega)
        have nE : ∀ x, InRange (q - 8#64) (ctxSize + 8) x → ¬ InRange (entOf p p1) 16 x :=
          fun x hx => freshE b _ x hKe hx
        refine ⟨hq0, ?_, ?_⟩
        · rw [← hpre]
          exact readLe_congr fun i hi => wrd b _ (nE _ (inRange_off _ _ _ (by omega)
            (by have := hfr.2.2.2.1; simp only [ctxB] at this; omega)))
        · have hbb : bufBytes (T0 b).mem (u, K) = ((s b).os.fs.stdin.drop p.pos).take K := hY.bytes b
          rw [hbb] at hc
          refine hC.frame env q _ (U b) (Zf b) hc fun x hx => ⟨(wpv b x).1, (wpv b x).2, wrd b x (nE x ?_)⟩
          obtain ⟨-, h1, h2⟩ := hx
          unfold InRange; omega
      e0 := fun b _ => by
        rw [← readLe_read64]
        exact congrArg BitVec.toNat (read64_write64_same _ _ _)
      e8 := fun b => by
        have e := entOf_off.entI' p p1 8
        have hy := hY.e8 b
        rw [← e] at hy ⊢
        have hin := entP _ (ht.ent 8 (by omega))
        rw [← e] at hin
        have hc := callK b _ (inLp _ hin.1) hin.2.1
        rw [← hy, ← hc.2.2]
        exact read8_write64_off _ _ _ _ (by unfold Off; have := (entOf p p1).isLt; simp; omega)
      mf := fun b x hx => by
        have hz := hY.mf b x hx
        have hne : ¬ InRange (entOf p p1) 16 x := fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
        have hu : (U b).mem.perm x = (Y b).mem.perm x ∧ (U b).mem.vmMeta x = (Y b).mem.vmMeta x ∧
            (U b).mem.read8 x = (Y b).mem.read8 x := (hap b).1.2.1 x (fun hc => by
          rcases hc with ⟨h1, h2, h3⟩ | h1 | h1 | h1 | h1 | h1 | h1 | h1
          · exact hx (Or.inl ⟨fun h => h1 (inLp x h), h2, h3⟩)
          · exact hx (Or.inr (Or.inl h1))
          · refine hx (Or.inr (Or.inr (Or.inl ?_)))
            unfold DrvScratch; rw [hW.e_sp, hW.e_lo, ← hY.sp b]; exact h1
          · exact hx (Or.inr (Or.inr (Or.inr (Or.inl h1))))
          · exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1)))))
          · exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))))
          · exact h1.1 rfl
          · obtain ⟨y, hy, -⟩ := h1; simp [newShape] at hy)
        exact ⟨(wpv b x).1.trans (hu.1.trans hz.1), (wpv b x).2.trans (hu.2.1.trans hz.2.1),
          (wrd b x hne).trans (hu.2.2.trans hz.2.2)⟩
      pk := fun b x hx => by
        have hz := hY.pk b x hx
        have hu : (U b).mem.perm x = (Y b).mem.perm x ∧ (U b).mem.vmMeta x = (Y b).mem.vmMeta x := by
          rcases hx with h1 | h1 | h1
          · exact pkU b x (Or.inl h1)
          · exact (hpost b).1.2.1 x h1
          · exact pkU b x (Or.inr ⟨inLp x h1, id⟩)
        exact ⟨(wpv b x).1.trans (hu.1.trans hz.1), (wpv b x).2.trans (hu.2.trans hz.2)⟩
      tp := fun b => (hpost b).1.1.trans (hY.tp b)
      stdin := fun b => (congrArg (fun f => f.stdin) (hfs b)).trans (hY.stdin b)
      entries := fun b => (congrArg (fun f => f.entries) (hfs b)).trans (hY.entries b)
      fds := fun b fd hfd => (congrArg (fun f => f.fds fd) (hfs b)).trans (hY.fds b fd hfd)
      fd0 := fun b => by
        obtain ⟨e, h1, h2⟩ := hY.fd0 b
        exact ⟨e, h1, (congrArg (fun f => f.fds 0#64) (hfs b)).trans h2⟩
      osk := fun b => by
        obtain ⟨-, -, -, o1, -, o2, o3, o4, o5, o6⟩ := (hap b).1
        obtain ⟨k1, k2, k3, k4, k5, k6⟩ := hY.osk b
        exact ⟨o1.trans k1, o2.trans k2, o3.trans k3, o4.trans k4, o5.trans k5, o6.trans k6⟩ }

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

theorem cx_hnl (o : Nat) (h1 : 0x2000 ≤ o) (h2 : o < 0x3000) :
    BitVec.ofNat 64 (0x1001000 + o) ≠ loopHead ∧ BitVec.ofNat 64 (0x1001000 + o) ≠ mainEpilogue := by
  constructor <;> intro e <;> have := congrArg BitVec.toNat e <;>
    simp [loopHead, mainEpilogue] at this <;> omega

/-- **`xalloc(576)`** (`0x10038a8`) as a call lemma: `OPENSSL_malloc(576)`, `cbz` (not taken), the
restores and `ret`; an allocator call (`HeapCallPost`) from the entry. -/
theorem cx_xalloc {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    (hH : HeapOk_v2 (kernelProgram k) HInv) (hO : OsslOk (kernelProgram k) HInv) (htl : TokLike St)
    {S : Secrets} {T : Bool → State} (env : HeapEnv) (L : Live) (R bb nn tt : Nat)
    (lo sp0 r : BitVec 64) (hX : XI S T) (hcl : AfterClosed S)
    (hpc : ∀ b, (T b).pc = 0x10038a8#64) (hsp : ∀ b, (T b).sp = sp0)
    (h0 : ∀ b, (T b).regs.read 0#5 = BitVec.ofNat 64 ctxSize) (hr30 : ∀ b, (T b).regs.read 30#5 = r)
    (hal : sp0.toNat % 16 = 0) (hlo : lo.toNat + 16 + osslStackNeed ≤ sp0.toNat)
    (hsp48 : sp0.toNat ≤ 2 ^ 48)
    (hstk : ∀ b a, stackBelow lo sp0 a → IsRw (T b).mem a ∧ ¬ InImage a ∧ env.others a)
    (hstkS : ∀ a, stackBelow lo sp0 a → S.mem a)
    (hinv : ∀ b, HInv env L R bb nn tt (T b))
    (hsecL : ∀ a, S.mem a → InLive L a ∨ env.others a)
    (hhooks : ∀ b, OsslHooksOff (T b)) (hhs : ∀ a, OsslHookBytes a → ¬ S.mem a)
    (hreq : ctxSize + 8 ≤ R ∧ mallocPhysCost (ctxSize + 8) ≤ bb ∧
      mapCountCost (ctxSize + 8) ≤ nn ∧ mapByteCost (ctxSize + 8) ≤ tt)
    (h : ∀ U : Bool → State, XI S U →
      (∀ b, HeapCallPost env L lo (fun _ => False) (fun _ => False) (T b) (U b) ∧
        FreshBlock env.others L (U b).mem ((U b).regs.read 0 - 8#64) (ctxSize + 8) ∧
        readLe (U b).mem ((U b).regs.read 0 - 8#64) 8 = ctxSize ∧
        HInv env (L ++ [((U b).regs.read 0 - 8#64, ctxSize + 8)]) R (bb - mallocPhysCost (ctxSize + 8))
          (nn - mapCountCost (ctxSize + 8)) (tt - mapByteCost (ctxSize + 8)) (U b)) →
      (∀ b, EnvKept (T b) (U b) ∧ (U b).dit = (T b).dit) →
      (U false).regs.read 0#5 = (U true).regs.read 0#5 →
      TReach k St U Q) :
    TReach k St T Q := by
  let q := sp0 - 0x10#64
  have hqn : q.toNat = sp0.toNat - 16 := by
    show (sp0 - 0x10#64).toNat = _
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat, osslStackNeed, heapStackNeed] at hlo ⊢; omega
  have hqal : q.toNat % 16 = 0 := by rw [hqn]; omega
  have hinq : ∀ i, i < 16 → stackBelow lo sp0 (q + BitVec.ofNat 64 i) := fun i hi => by
    unfold stackBelow
    rw [toNat_add_ofNat _ _ (by omega), hqn]
    simp only [osslStackNeed, heapStackNeed] at hlo; omega
  have hst : ∀ b, StoreOk (T b).mem q 16 := fun b =>
    storeOk_of_off (fun i hi => (hstk b _ (hinq i hi)).1) (fun i hi => (hstk b _ (hinq i hi)).2.1)
  have hq0 : ∀ b, StoreOk (T b).mem q 8 := fun b => by
    have := storeOk_sub (hst b) 0 8 (by decide); simpa using this
  have hq8 : ∀ b, StoreOk (T b).mem (q + 8#64) 8 := fun b => storeOk_sub (hst b) 8 8 (by decide)
  have hsa : ∀ b, (T b).spAligned = true := fun b => by
    show (((T b).sp &&& 0b1111#64) == 0#64) = true
    rw [hsp b]; exact spAligned_of hal
  -- 1. stp x29, x30, [sp, #-16]!
  let M1 : Bool → Memory := fun b =>
    ((T b).mem.write64 q ((T b).regs.read 29#5)).write64 (q + 8#64) ((T b).regs.read 30#5)
  let U1 : Bool → State := fun b => { T b with mem := M1 b, sp := q, pc := 0x10038ac#64 }
  have hX1 : XI S U1 := by
    have a1 := xi_store64 hX q (fun b => (T b).regs.read 29#5) (T false).pc hq0
      (Or.inr fun i hi => by have := hstkS _ (hinq i (by omega)); exact this)
    have a2 := xi_store64 a1 (q + 8#64) (fun b => (T b).regs.read 30#5) (T false).pc
      (fun b => storeOk_pv (hq8 b) (write64_pv _ (hq0 b).1))
      (Or.inr fun i hi => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hstkS _ (hinq _ (by omega)))
    have a3 := xi_regs a2 (fun b => (T b).regs) q 0x10038ac#64 (fun b => (T b).pstate)
      (fun i hi => hX.low.1 i hi) (fun hf => absurd hcl.flags hf)
    exact xi_congr (fun b => rfl) a3
  have hea1 : ∀ b, (T b).sp + 0xfffffffffffffff0#64 = q := fun b => by
    rw [hsp b]; show sp0 + 0xfffffffffffffff0#64 = sp0 - 0x10#64; bv_omega
  refine xstep htl 0x28a8 (.stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp 0xfffffffffffffff0#64))
    [.memWrite q 8, .memWrite (q + 8#64) 8] U1 rfl (by decide) (by decide)
    (by simp) (cx_hnl _ (by decide) (by decide)) hX (fun b => hpc b)
    (fun b => by
      rw [exec_stpPre _ _ _ _ q rfl rfl (hsa b) (hea1 b) (hq0 b).1 (hq8 b).1, hpc b]; rfl)
    (fun b => eff_stpPre _ _ _ _ _ q (hX.good b).2.2 (hsa b) (hea1 b) (hq0 b).1 (hq8 b).1)
    (clean_write2 _ _ _ _) ?_
  have pv1 : ∀ b, PV (M1 b) (T b).mem := fun b =>
    pv_w64 (pv_w64 (pv_refl _) (hq0 b) _) (hq8 b) _
  have off1 : ∀ b a, (∀ i, i < 16 → a ≠ q + BitVec.ofNat 64 i) → (M1 b).read8 a = (T b).mem.read8 a :=
    fun b a ha => by
      show (((T b).mem.write64 q _).write64 (q + 8#64) _).read8 a = _
      rw [read8_write64_off _ _ _ _ (off_of_ne fun i hi e => ha (8 + i) (by omega)
          (by rw [e, BitVec.add_assoc, ← BitVec.ofNat_add])),
        read8_write64_off _ _ _ _ (off_of_ne fun i hi e => ha i (by omega) e)]
  have pT : ∀ i : BitVec 5, ¬ S.regs i → (T false).regs.read i = (T true).regs.read i :=
    fun i hi => hX.low.1 i hi
  -- 2. cmp x0, #1
  let P2 : PState := cmp64 (BitVec.ofNat 64 ctxSize) 1#64
  refine xstepR htl 0x28ac (.addSubImm .W64 .SUBS .xzr (.gpr 0#5) 1#12 false)
    (fun b => (T b).regs) q 0x10038b0#64 (fun _ => P2)
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (cx_hnl _ (by decide) (by decide)) hX1
    (fun _ => rfl) (fun b => by
      have e : (U1 b).regs.read 0#5 = BitVec.ofNat 64 ctxSize := h0 b
      rw [exec_cmpi _ _ _ rfl, e]; rfl)
    pT (fun _ => rfl) ?_
  intro hX2
  -- 3. mov x29, sp
  let R3 : Bool → RegFile := fun b => (T b).regs.write 29#5 q
  have pR3 := pubw (R := fun b => (T b).regs) pT 29#5 (fun _ => q) (fun _ => rfl)
  refine xstepR' htl 0x28b0 (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false) R3
    0x10038b4#64 rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (cx_hnl _ (by decide) (by decide)) hX2 (fun _ => rfl)
    (fun b => by
      rw [exec_addspr _ _ _ rfl, show (0#12 : BitVec 12).setWidth 64 = 0#64 from rfl, BitVec.add_zero]
      rfl)
    pR3 ?_
  intro hX3
  -- 4. csinc x0, x0, xzr, hi
  let R4 : Bool → RegFile := fun b => (R3 b).write 0#5 (BitVec.ofNat 64 ctxSize)
  have pR4 := pubw (R := R3) pR3 0#5 (fun _ => BitVec.ofNat 64 ctxSize) (fun _ => rfl)
  refine xstepR' htl 0x28b4 (.condSelect .W64 .CSINC (.gpr 0#5) (.gpr 0#5) .xzr .HI) R4
    0x10038b8#64 rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl)
    (cx_hnl _ (by decide) (by decide)) hX3 (fun _ => rfl)
    (fun b => by
      rw [exec_csincz _ _ _ _ rfl rfl]
      have hci : ConditionHolds CondCode.HI P2 = true := by rw [cond_hi']; decide
      have e0 : (R3 b).read 0#5 = BitVec.ofNat 64 ctxSize := by
        simp only [R3]; rw [rwn _ _ (by decide)]; exact h0 b
      dsimp only
      rw [hci, if_pos rfl, e0]; rfl)
    pR4 ?_
  intro hX4
  -- 5. bl OPENSSL_malloc
  let R5 : Bool → RegFile := fun b => (R4 b).write 30#5 0x10038bc#64
  have pR5 := pubw (R := R4) pR4 30#5 (fun _ => 0x10038bc#64) (fun _ => rfl)
  refine xstepR' htl 0x28b8 (.bl 0x2868#64) R5 osslMallocAddr rfl (by decide) (by decide) (by simp)
    rfl (fun _ _ => rfl) (cx_hnl _ (by decide) (by decide)) hX4 (fun _ => rfl)
    (fun b => by
      rw [exec_bl]; dsimp only
      rw [show (0x10038b8#64 : BitVec 64) + 4#64 = 0x10038bc#64 by decide,
        show (0x10038b8#64 : BitVec 64) + 0x2868#64 = osslMallocAddr by decide]) pR5 ?_
  intro hX5
  let T5 : Bool → State := fun b => { T b with regs := R5 b, mem := M1 b, sp := q, pc := osslMallocAddr, pstate := P2 }
  refine treach_congr (U' := T5) (fun b => rfl) ?_
  replace hX5 : XI S T5 := xi_congr (fun b => rfl) hX5
  have hbq : ∀ a, stackBelow lo q a → stackBelow lo sp0 a := fun a ha => by
    unfold stackBelow at *; rw [hqn] at ha; omega
  have hnq : ∀ b a, stackBelow lo sp0 a → ¬ (∃ i, i < 16 ∧ a = q + BitVec.ofNat 64 i) →
      (M1 b).read8 a = (T b).mem.read8 a := fun b a _ hn =>
    off1 b a fun i hi e => hn ⟨i, hi, e⟩
  refine xcall_malloc hO htl env L R bb nn tt ctxSize lo hX5 hcl (fun _ => rfl)
    (fun b => hqal) 0x10038bc#64 (fun b => rws _ _ _) (by decide) (by decide)
    (fun b => by
      show (R5 b).read 0#5 = _
      simp only [R5, R4]; rw [rwn _ _ (by decide), rws])
    (fun b => hH.frame _ _ _ _ _ _ _ _ (hinv b)
      ⟨fun a => pv1 b a, fun a _ ho _ => off1 b a fun i hi e => ho (e ▸ (hstk b _ (hinq i hi)).2.2),
        rfl, rfl, rfl, rfl⟩)
    hsecL
    (fun b => ⟨by show _ ≤ q.toNat; rw [hqn]; simp only [osslStackNeed, heapStackNeed] at hlo ⊢; omega,
      by show q.toNat ≤ _; rw [hqn]; omega,
      fun a ha => ⟨isRw_of_pv (pv1 b a).1 (pv1 b a).2 (hstk b a (hbq a ha)).1, (hstk b a (hbq a ha)).2.1⟩⟩)
    (fun b a ha => (hstk b a (hbq a ha)).2.2)
    (fun a ha => hstkS a (hbq a ha))
    (fun b a ha => by
      obtain ⟨h1, h2⟩ := hhooks b a ha
      have hi : InImage a := hooks_image ha
      refine ⟨isReadable_of_pv (pv1 b a).1 (pv1 b a).2 h1, ?_⟩
      show (M1 b).read8 a = _
      rw [off1 b a fun i hi' e => (hstk b _ (hinq i hi')).2.1 (e ▸ hi)]; exact h2)
    hhs ⟨by unfold ctxSize; omega, hreq⟩ ?_
  intro U hXU hpost hek hx0
  let v := (U false).regs.read 0#5
  have hv : ∀ b, (U b).regs.read 0#5 = v := fun b => by cases b; rfl; exact hx0.symm
  have hab := fun b => (hpost b).1.1
  have hpcU : ∀ b, (U b).pc = 0x10038bc#64 := fun b => (hab b).2.1.trans (rws _ _ _)
  have hvn : v ≠ 0#64 := by
    intro e
    have hf : FreshBlock env.others L (U false).mem (v - 8#64) (ctxSize + 8) := (hpost false).2.1
    rw [e] at hf
    have := hf.2.2.2.1
    rw [show (0#64 - 8#64 : BitVec 64).toNat = 2 ^ 64 - 8 from rfl] at this
    omega
  have pU : ∀ i : BitVec 5, ¬ S.regs i → (U false).regs.read i = (U true).regs.read i :=
    fun i hi => hXU.low.1 i hi
  -- cbz x0 (not taken)
  refine xstepR' htl 0x28bc (.cbz .W64 false (.gpr 0#5) 0xc#64) (fun b => (U b).regs) 0x10038c0#64
    rfl (by decide) (by decide) (by simp) rfl (fun _ _ => rfl) (cx_hnl _ (by decide) (by decide)) hXU
    (fun b => hpcU b)
    (fun b => by rw [exec_cbz64 _ _ _ rfl, if_neg (by rw [hv b]; exact hvn), hpcU b]; rfl) pU ?_
  intro hX6
  -- the saved pair is intact
  have hUq : ∀ b i, i < 16 → (U b).mem.read8 (q + BitVec.ofNat 64 i) = (M1 b).read8 (q + BitVec.ofNat 64 i) :=
    fun b i hi => by
      have hs := hstk b _ (hinq i hi)
      refine ((hpost b).1.2.1 _ fun hc => ?_).2.2
      rcases hc with ⟨-, h2, -⟩ | h1 | h1 | h1 | h1
      · exact h2 hs.2.2
      · exact hs.2.1 (heapStatic_image h1)
      · unfold stackBelow at h1
        have e : (T5 b).sp = q := rfl
        rw [e, toNat_add_ofNat _ _ (by omega)] at h1; omega
      · exact hs.2.1 (errno_image h1)
      · exact h1
  have hPq : ∀ c, c + 8 ≤ 16 → ∀ i, i < 8 → (fun a => ∃ j, j < 16 ∧ a = q + BitVec.ofNat 64 j)
      (q + BitVec.ofNat 64 c + BitVec.ofNat 64 i) := fun c hc i hi =>
    ⟨c + i, by omega, by rw [BitVec.add_assoc, ← BitVec.ofNat_add]⟩
  have hUr : ∀ b c, c + 8 ≤ 16 → (U b).mem.read64 (q + BitVec.ofNat 64 c) = (M1 b).read64 (q + BitVec.ofNat 64 c) :=
    fun b c hc => read64_congr (P := fun a => ∃ j, j < 16 ∧ a = q + BitVec.ofNat 64 j)
      (fun a ⟨j, hj, e⟩ => e ▸ hUq b j hj) _ (hPq c hc)
  have hrwq : ∀ b c, c + 8 ≤ 16 → RwN (U b).mem (q + BitVec.ofNat 64 c) 8 := fun b c hc i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hs := hstk b _ (hinq (c + i) (by omega))
    have hp := (hpost b).1.2.2.1 _ (Or.inl hs.2.2)
    exact isRw_of_pv (hp.1.trans (pv1 b _).1) (hp.2.trans (pv1 b _).2) hs.1
  have hq0' : q = q + BitVec.ofNat 64 0 := by simp
  have hM29 : ∀ b, (M1 b).read64 q = (T b).regs.read 29#5 := fun b => by
    show (((T b).mem.write64 q _).write64 (q + BitVec.ofNat 64 8) _).read64 q = _
    conv => lhs; arg 2; rw [hq0']
    rw [read64_write64_apart _ _ _ _ (apart_q q 0 8 (by decide) (by decide) (by decide)), ← hq0',
      read64_write64_same]
  have hM30 : ∀ b, (M1 b).read64 (q + 8#64) = r := fun b => by
    show (((T b).mem.write64 q _).write64 (q + 8#64) _).read64 (q + 8#64) = _
    rw [read64_write64_same]; exact hr30 b
  -- ldp x29, x30, [sp], #16
  let R9 : Bool → RegFile := fun b => ((U b).regs.write 29#5 ((T b).regs.read 29#5)).write 30#5 r
  have pR9 := pubw (R := fun b => (U b).regs.write 29#5 ((T b).regs.read 29#5))
    (pubw (R := fun b => (U b).regs) pU 29#5 (fun b => (T b).regs.read 29#5) (pT 29#5)) 30#5
    (fun _ => r) (fun _ => rfl)
  refine tstepLdpPost (BitVec.ofNat 64 (0x1001000 + 0x28c0)) 0x28c0 29#5 30#5 0x10#64 q sp0
    (fun b => (T b).regs.read 29#5) (fun _ => r) rfl rfl (by decide) (by decide)
    rfl rfl hX6.good (fun _ => rfl)
    (fun b => not_stop htl (hX6.good b).2.1 (cx_hnl 0x28c0 (by decide) (by decide)).1
      (cx_hnl 0x28c0 (by decide) (by decide)).2)
    (fun b => (hab b).2.2.1)
    (fun b => by show (((U b).sp &&& 0b1111#64) == 0#64) = true; rw [(hab b).2.2.1]; exact spAligned_of hqal)
    (fun b => by rw [hq0']; exact hrwq b 0 (by decide))
    (fun b => hrwq b 8 (by decide))
    (fun b => by
      show (U b).mem.read64 q = _
      rw [hq0', hUr b 0 (by decide), ← hq0']; exact hM29 b)
    (fun b => by
      show (U b).mem.read64 (q + BitVec.ofNat 64 8) = _
      rw [hUr b 8 (by decide)]; exact hM30 b)
    (by show sp0 - 0x10#64 + 0x10#64 = sp0; exact BitVec.sub_add_cancel _ _) ?_
  have hX7 : XI S (fun b => { U b with regs := R9 b, sp := sp0, pc := BitVec.ofNat 64 (0x1001000 + 0x28c0) + 4#64 }) :=
    xi_congr (fun b => rfl) (xi_regs hX6 R9 sp0 (BitVec.ofNat 64 (0x1001000 + 0x28c0) + 4#64)
      (fun b => (U b).pstate) pR9 (fun hf => hX6.low.2.2.2.1 hf))
  -- ret
  refine xstepR' htl 0x28c4 (.ret (.gpr 30#5)) R9 r rfl (by decide)
    (by decide) (by simp) rfl (fun _ _ => rfl) (cx_hnl _ (by decide) (by decide)) hX7
    (fun _ => show (BitVec.ofNat 64 (0x1001000 + 0x28c0) + 4#64 : BitVec 64) = BitVec.ofNat 64 (0x1001000 + 0x28c4) by decide)
    (fun b => exec_ret_regs _ (R9 b) rfl _ (rws _ _ _))
    pR9 ?_
  intro hX8
  have hZ0 : ∀ b, (R9 b).read 0 = (U b).regs.read 0 := fun b => by
    simp only [R9]; rw [rwn _ _ (by decide), rwn _ _ (by decide)]
  have ekT : ∀ b, EnvKept (T b) (T5 b) := fun b =>
    ⟨rfl, fun a _ => pv1 b a, fun a ha => off1 b a fun i hi e =>
      (hstk b _ (hinq i hi)).2.1 (e ▸ frozen_image ha)⟩
  refine h _ hX8 (fun b => ⟨⟨⟨(hab b).1, (hr30 b).symm, (hsp b).symm, fun i i1 i2 => ?_, (hab b).2.2.2.2⟩,
      fun a ha => ?_, fun a ha => ?_, (hpost b).1.2.2.2.1, (hpost b).1.2.2.2.2⟩,
      by show FreshBlock _ _ _ ((R9 b).read 0 - 8#64) _; rw [hZ0 b]; exact (hpost b).2.1,
      by show readLe _ ((R9 b).read 0 - 8#64) _ = _; rw [hZ0 b]; exact (hpost b).2.2.1,
      (by show HInv _ (L ++ [((R9 b).read 0 - 8#64, _)]) _ _ _ _ _; rw [hZ0 b]; exact hH.frame _ _ _ _ _ _ (U b) _ (hpost b).2.2.2 ⟨fun _ => ⟨rfl, rfl⟩, fun _ _ _ _ => rfl, rfl, rfl, rfl, rfl⟩)⟩)
    (fun b => ⟨envKept_trans (ekT b) (hek b).1, (hek b).2⟩)
    ((hZ0 false).trans (hx0.trans (hZ0 true).symm))
  · show (R9 b).read i = _
    by_cases e29 : i = 29#5
    · subst e29; simp only [R9]; rw [rwn _ _ (by decide), rws]
    · have n30 : i ≠ 30#5 := fun e => by subst e; simp at i2
      simp only [R9]; rw [rwn _ _ n30, rwn _ _ e29, (hab b).2.2.2.1 i i1 i2]
      have n0 : i ≠ 0#5 := fun e => by subst e; simp at i1
      show (R5 b).read i = _
      simp only [R5, R4, R3]; rw [rwn _ _ n30, rwn _ _ n0, rwn _ _ e29]
  · have hu := (hpost b).1.2.1 a fun hc => ha (by
      rcases hc with h1 | h1 | h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · refine Or.inr (Or.inr (Or.inl ?_))
        rw [hsp b]; exact hbq a h1
      · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
      · exact h1.elim)
    have hne : ∀ i, i < 16 → a ≠ q + BitVec.ofNat 64 i := fun i hi e =>
      ha (Or.inr (Or.inr (Or.inl (by rw [hsp b, e]; exact hinq i hi))))
    exact ⟨hu.1.trans (pv1 b a).1, hu.2.1.trans (pv1 b a).2, hu.2.2.trans (off1 b a hne)⟩
  · have hu := (hpost b).1.2.2.1 a ha
    exact ⟨hu.1.trans (pv1 b a).1, hu.2.trans (pv1 b a).2⟩

end

/-- The state at `b.ne` (`0x1001b90`) of the `init:`/`initd:` branch: the context block `v`
allocated by `xalloc` and stored in the entry, the call's arguments in `x0`-`x4`. -/
structure CxB (H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (E : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (env : HeapEnv) (p : DrvArgs) (s W Z : Bool → State) (kind : Nat) (a : Aead) (K T : Nat)
    (p1 : DrvArgs) (u v : BitVec 64) : Prop where
  xi : XI (addMem (drvSec p false) (InRange u K)) Z
  pc : ∀ b, (Z b).pc = 0x1001b90#64
  sp : ∀ b, (Z b).sp = p.sp
  x0 : ∀ b, (Z b).regs.read 0#5 = v
  x1 : ∀ b, (Z b).regs.read 1#5 = aeadAddr a
  x2 : ∀ b, (Z b).regs.read 2#5 = u
  x3 : ∀ b, (Z b).regs.read 3#5 = BitVec.ofNat 64 K
  x4 : ∀ b, (Z b).regs.read 4#5 = BitVec.ofNat 64 T
  x23 : ∀ b, (Z b).regs.read 23#5 = entOf p p1
  x24 : ∀ b, (Z b).regs.read 24#5 = u
  keep : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 23#5 → i ≠ 24#5 →
    (Z b).regs.read i = (W b).regs.read i
  cnd : ∀ b, ConditionHolds .NE (Z b).pstate = decide (kind ≠ 1)
  inv : ∀ b, H env (p1.L ++ [(u - 8#64, max K 1 + 8)] ++ [(v - 8#64, ctxSize + 8)]) p1.R
    (p1.b - mallocPhysCost (max K 1 + 8) - mallocPhysCost (ctxSize + 8))
    (p1.n - mapCountCost (max K 1 + 8) - mapCountCost (ctxSize + 8))
    (p1.t - mapByteCost (max K 1 + 8) - mapByteCost (ctxSize + 8)) (Z b)
  einv : ∀ b, E env p1.O p1.Q (Z b)
  vfresh : ∀ b, FreshBlock env.others (p1.L ++ [(u - 8#64, max K 1 + 8)]) (Z b).mem (v - 8#64) (ctxSize + 8)
  vpre : ∀ b, readLe (Z b).mem (v - 8#64) 8 = ctxSize
  kfresh : ∀ b, FreshBlock env.others p1.L (Z b).mem (u - 8#64) (max K 1 + 8)
  kpre : ∀ b, readLe (Z b).mem (u - 8#64) 8 = max K 1
  bytes : ∀ b, readBytes (Z b).mem u K = ((s b).os.fs.stdin.drop p.pos).take K
  e0 : ∀ b, readLe (Z b).mem (entOf p p1) 8 = v.toNat
  e8 : ∀ b, (Z b).mem.read8 (p1.tab + BitVec.ofNat 64 (16 * lowestFreePub p.slots + 8)) = 0#8
  mf : ∀ b, MemFrame (AFp env p1 (entOf p p1)) (W b) (Z b)
  pk : ∀ b, PermKept (fun x => env.others x ∨ InImage x ∨ InLive p1.L x) (W b) (Z b)
  tp : ∀ b, (Z b).tpidrEl0 = (W b).tpidrEl0
  stdin : ∀ b, (Z b).os.fs.stdin = (W b).os.fs.stdin
  entries : ∀ b, (Z b).os.fs.entries = (W b).os.fs.entries
  fds : ∀ b fd, fd ≠ 0#64 → (Z b).os.fs.fds fd = (W b).os.fs.fds fd
  fd0 : ∀ b, ∃ e, (W b).os.fs.fds 0#64 = some e ∧ (Z b).os.fs.fds 0#64 = some { e with offset := p.pos + K }
  osk : ∀ b, (Z b).os.brkStart = (W b).os.brkStart ∧ (Z b).os.trace = (W b).os.trace ∧
    (Z b).os.sigActions = (W b).os.sigActions ∧ (Z b).os.sigAltStack = (W b).os.sigAltStack ∧
    (Z b).os.sigMask = (W b).os.sigMask ∧ (Z b).os.sigPending = (W b).os.sigPending

/-- The state at `0x1001be4` (after `EVP_AEAD_CTX_init` or `_init_with_direction`): the context
block `v` still allocated, the call's verdict `ok` in `w0`, the queue's first-use blocks `N`. -/
structure CxI (H : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop)
    (E : HeapEnv → Live → List (BitVec 32) → State → Prop)
    (C : HeapEnv → BitVec 64 → Ctx → State → Prop) (env : HeapEnv)
    (p : DrvArgs) (s W Z : Bool → State) (a : Aead) (K T : Nat)
    (p1 : DrvArgs) (u v : BitVec 64) (ok : Bool) (N : Live) (Q2 : List (BitVec 32))
    (b1 n1 t1 : Nat) : Prop where
  xi : XI (addMem (addMem (drvSec p false) (InRange u K)) (CtxObj v)) Z
  pc : ∀ b, (Z b).pc = 0x1001be4#64
  sp : ∀ b, (Z b).sp = p.sp
  x0 : ∀ b, retInt (Z b) = boolInt ok
  x23 : ∀ b, (Z b).regs.read 23#5 = entOf p p1
  x24 : ∀ b, (Z b).regs.read 24#5 = u
  keep : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 23#5 → i ≠ 24#5 →
    (Z b).regs.read i = (W b).regs.read i
  inv : ∀ b, H env (p1.L ++ [(u - 8#64, max K 1 + 8)] ++ ([ctxB v] ++ N)) p1.R b1 n1 t1 (Z b)
  npos : ∀ e ∈ N, 0 < e.2
  cbN : ctxB v ∉ N
  einv : ∀ b, E env (p1.O ++ N) Q2 (Z b)
  nO : p1.O ≠ [] → N = []
  cphys : p1.b ≤ b1 + mallocPhysCost (max K 1 + 8) + (if N = [] then 0 else errFirstPhys) +
    mallocPhysCost (ctxSize + 8)
  ccount : p1.n ≤ n1 + mapCountCost (max K 1 + 8) + (if N = [] then 0 else errFirstCount) +
    mapCountCost (ctxSize + 8)
  cbytes : p1.t ≤ t1 + mapByteCost (max K 1 + 8) + (if N = [] then 0 else errFirstBytes) +
    mapByteCost (ctxSize + 8)
  vnz : v ≠ 0#64
  vblk : ∀ x, InRange (v - 8#64) (ctxSize + 8) x →
    ¬ InLive (p1.L ++ [(u - 8#64, max K 1 + 8)]) x ∧ ¬ env.others x ∧ ¬ InImage x
  vpre : ∀ b, readLe (Z b).mem (v - 8#64) 8 = ctxSize
  kfresh : ∀ b, FreshBlock env.others p1.L (Z b).mem (u - 8#64) (max K 1 + 8)
  kpre : ∀ b, readLe (Z b).mem (u - 8#64) 8 = max K 1
  klen : ∀ b, p.pos + K ≤ (s b).os.fs.stdin.length
  okspec : ok = true ↔ (K = 32 ∧ T ≤ 16)
  ctx : ∀ b, ok = true → C env v ⟨a, ((s b).os.fs.stdin.drop p.pos).take K, effTagLen T, false⟩ (Z b)
  e0 : ∀ b, readLe (Z b).mem (entOf p p1) 8 = v.toNat
  e8 : ∀ b, (Z b).mem.read8 (p1.tab + BitVec.ofNat 64 (16 * lowestFreePub p.slots + 8)) = 0#8
  mf : ∀ b, MemFrame (AFp env p1 (entOf p p1)) (W b) (Z b)
  pk : ∀ b, PermKept (fun x => env.others x ∨ InImage x ∨ InLive p1.L x) (W b) (Z b)
  tp : ∀ b, (Z b).tpidrEl0 = (W b).tpidrEl0
  stdin : ∀ b, (Z b).os.fs.stdin = (W b).os.fs.stdin
  entries : ∀ b, (Z b).os.fs.entries = (W b).os.fs.entries
  fds : ∀ b fd, fd ≠ 0#64 → (Z b).os.fs.fds fd = (W b).os.fs.fds fd
  fd0 : ∀ b, ∃ e, (W b).os.fs.fds 0#64 = some e ∧ (Z b).os.fs.fds 0#64 = some { e with offset := p.pos + K }
  osk : ∀ b, (Z b).os.brkStart = (W b).os.brkStart ∧ (Z b).os.trace = (W b).os.trace ∧
    (Z b).os.sigActions = (W b).os.sigActions ∧ (Z b).os.sigAltStack = (W b).os.sigAltStack ∧
    (Z b).os.sigMask = (W b).os.sigMask ∧ (Z b).os.sigPending = (W b).os.sigPending

/-- The `init:`/`initd:` call's parameter (`k2` the direction). -/
def initPP (p p1 : DrvArgs) (u v : BitVec 64) (K T k2 : Nat) (a : Aead) : ApiArgs :=
  { sec := { addMem (drvSec p false) (InRange u K) with
      regs := fun i => (addMem (drvSec p false) (InRange u K)).regs i ∧ ¬ i.toNat < 6 },
    L := p1.L ++ [(u - 8#64, max K 1 + 8)] ++ [ctxB v], R := p1.R,
    b := p1.b - mallocPhysCost (max K 1 + 8) - mallocPhysCost (ctxSize + 8),
    n := p1.n - mapCountCost (max K 1 + 8) - mapCountCost (ctxSize + 8),
    t := p1.t - mapByteCost (max K 1 + 8) - mapByteCost (ctxSize + 8),
    O := p1.O, Q := p1.Q, q := v, ae := a, tagLen := 0, zeroed := false, key := (u, K),
    nonce := (0#64, 0), ad := (0#64, 0), inp := (0#64, 0), out := (0#64, 0), tag := (0#64, 0),
    extra := (0#64, 0), cell := 0#64, cell2 := 0#64, iov := [], adv := [], iovAt := 0#64,
    advAt := 0#64, k1 := T, k2 := k2, ok := false, idx := 0, stackLo := p.stackLo }

section
variable {prog : Program} (hH : HeapOk_v2 prog H)
  {s : Bool → State} {kind : Nat} {a : Aead} {K T : Nat} {dir : Bool} {W : Bool → State}
  {p1 : DrvArgs} (hW : SAt H E C env p s W kind a K T dir p1) {u v : BitVec 64} {Z : Bool → State}
  (hZ : CxB H E env p s W Z kind a K T p1 u v)
include hZ in
/-- Block facts at `CxB`. -/
theorem cxb_blocks :
    (u - 8#64).toNat + 8 = u.toNat ∧ u.toNat + max K 1 ≤ 2 ^ 48 ∧
    (∀ x, InRange u K x → InRange (u - 8#64) (max K 1 + 8) x) ∧
    (v - 8#64).toNat + 8 = v.toNat ∧ v.toNat + ctxSize ≤ 2 ^ 48 ∧ v ≠ 0#64 ∧
    (∀ x, CtxObj v x → InRange (v - 8#64) (ctxSize + 8) x) ∧
    (∀ x, InRange (v - 8#64) (ctxSize + 8) x →
      ¬ InLive (p1.L ++ [(u - 8#64, max K 1 + 8)]) x ∧ ¬ env.others x ∧ ¬ InImage x) ∧
    (∀ x, InRange (u - 8#64) (max K 1 + 8) x → ¬ InRange (v - 8#64) (ctxSize + 8) x) := by
  have kfr := hZ.kfresh false
  have vfr := hZ.vfresh false
  have hku : (u - 8#64).toNat + 8 = u.toNat := sub8_toNat (by have := kfr.2.2.2.1; omega)
  have hv8 : (v - 8#64).toNat + 8 = v.toNat := sub8_toNat (by have := vfr.2.2.2.1; omega)
  refine ⟨hku, by have := kfr.2.2.2.1; omega, fun x hx => ?_, hv8,
    by have := vfr.2.2.2.1; omega, fun e => ?_, fun x ⟨_, h1, h2⟩ => ?_,
    fun x hx => (vfr.2.2.2.2 x hx).2, fun x hx hv => ?_⟩
  · unfold InRange at hx ⊢; have := Nat.le_max_left K 1; omega
  · have := vfr.2.2.2.1; rw [e] at this
    rw [show (0#64 - 8#64 : BitVec 64).toNat = 2 ^ 64 - 8 from rfl] at this; omega
  · unfold InRange; omega
  · exact (vfr.2.2.2.2 x hv).2.1 ⟨_, List.mem_append_right _ (List.mem_singleton.2 rfl), hx⟩

include hH hW hZ

omit hH in
/-- The stack at `CxB`. -/
theorem cxb_stack (b : Bool) {T0 : State} (hm : T0.mem = (Z b).mem) (hs : T0.sp = p.sp) :
    StackOk p.stackLo ctxStackNeed T0 ∧ (∀ x, stackBelow p.stackLo T0.sp x → env.others x) := by
  obtain ⟨hs1, hs2, hs3, -⟩ := stack_facts (hW.dm b)
  rw [hW.e_sp, hW.e_lo] at hs2; rw [hW.e_sp] at hs3
  have hscr : ∀ x, stackBelow p.stackLo T0.sp x → DrvScratch p1 x := fun x hx => by
    unfold DrvScratch; rw [hW.e_sp, hW.e_lo, ← hs]; exact hx
  have hScr : ∀ x, DrvScratch p1 x → env.others x := fun x hx =>
    ((hW.dm b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x (Or.inr hx)).1
  refine ⟨⟨by rw [hs]; simp only [ctxStackNeed, drvStackNeed] at hs2 ⊢; omega,
    by rw [hs]; exact hs3, fun x hx => ?_⟩, fun x hx => hScr x (hscr x hx)⟩
  have hpk := hZ.pk b x (Or.inl (hScr x (hscr x hx)))
  rw [hm]
  exact ⟨isRw_of_pv hpk.1 hpk.2 (hs1 x (hscr x hx)).1, (hs1 x (hscr x hx)).2⟩

/-- The hooks at `CxB`. -/
theorem cxb_hooks (b : Bool) : OsslHooksOff (Z b) := by
  intro x hx
  have hd := hW.dm b
  have hdk := hd.2.2.2.2.2.2.1 x hx
  obtain ⟨-, -, nKI, -, -⟩ := afp_not hH hd (tabF_of hH hd hW.e_slots)
  have hm := hZ.mf b x (nKI x (kept_in _ _ (by decide) x hx))
  exact ⟨isReadable_of_pv hm.1 hm.2.1 hdk.1, hm.2.2.trans hdk.2⟩

/-- The secrets at `CxB`. -/
theorem cxb_sec {x : BitVec 64} (hx : (addMem (drvSec p false) (InRange u K)).mem x) :
    (InLive p1.L x ∧ ¬ InLive p1.O x) ∨ env.others x ∨ InRange (u - 8#64) (max K 1 + 8) x := by
  have hcx := ctxs_eq (p := p) hW.e_slots
  rcases hx with (⟨y, hy, hq⟩ | hs) | hu
  · rw [← hcx] at hy
    exact Or.inl (ctxObj_live hH (hW.dm false) hy hq)
  · have hs' : DrvScratch p1 x := by unfold DrvScratch at *; rw [hW.e_sp, hW.e_lo]; exact hs
    exact Or.inr (Or.inl ((hW.dm false).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x (Or.inr hs')).1)
  · exact Or.inr (Or.inr ((cxb_blocks hZ).2.2.1 x hu))

/-- `ApiPre` and `ObjOk` of the `init`/`init_with_direction` call. -/
theorem cx_apiPre {k2 : Nat} {sh : Shape} (hins : sh.ins = [(u, K)]) (houts : sh.outs = [])
    (hcells : sh.cells = []) (harr : sh.arrays = []) (hfree : sh.free = [])
    (hneed : sh.need = ctxStackNeed) (hal : sh.allocs = []) (hlen : sh.args.length = 6)
    (b : Bool) {T0 : State} (hm : T0.mem = (Z b).mem) (hs : T0.sp = p.sp)
    (hargs : ∀ (i : Nat) (h : i < sh.args.length), T0.regs.read (BitVec.ofNat 5 i) = sh.args[i]'h)
    (hinv : H env (initPP p p1 u v K T k2 a).L p1.R (initPP p p1 u v K T k2 a).b
      (initPP p p1 u v K T k2 a).n (initPP p p1 u v K T k2 a).t T0)
    (heinv : E env p1.O p1.Q T0) :
    ApiPre H E env (initPP p p1 u v K T k2 a) sh T0 ∧ ObjOk (initPP p p1 u v K T k2 a) := by
  have hOL : ∀ e ∈ p1.O, e ∈ p1.L := fun e he => (hW.dm false).2.2.2.2.1.2.2.1 e he
  obtain ⟨hku, hu48, huK, hv8, hv48, hvn, hvin, hvb, hkv⟩ := cxb_blocks hZ
  have kfr := hZ.kfresh b
  have hst := cxb_stack hW hZ b hm hs
  have inKb : ∀ x, InRange (u - 8#64) (max K 1 + 8) x → InLive (initPP p p1 u v K T k2 a).L x :=
    fun x hx => ⟨_, List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.2 rfl)), hx⟩
  have notO : ∀ x, InRange (u - 8#64) (max K 1 + 8) x → ¬ InLive p1.O x := fun x hx ⟨e, he, hxe⟩ =>
    (kfr.2.2.2.2 x hx).2.1 ⟨e, hOL e he, hxe⟩
  refine ⟨apiPre_key hins houts hcells harr hfree hneed (by omega) hinv heinv
    (fun e he => List.mem_append_left _ (List.mem_append_left _ (hOL e he))) ?_ ?_ ?_ hW.r_R.1
    (fun r hr => by rw [hal] at hr; simp at hr) ?_ hargs (by show u.toNat + K ≤ 2 ^ 48; have := Nat.le_max_left K 1; omega)
    (fun x hx => by rw [hm]; exact isReadable_of_rw (kfr.2.2.2.2 x (huK x hx)).1)
    (fun x hx => ⟨Or.inl ⟨inKb x (huK x hx), notO x (huK x hx)⟩,
      fun hsb => (kfr.2.2.2.2 x (huK x hx)).2.2.1 (hst.2 x hsb),
      fun hq => hkv x (huK x hx) (hvin x hq)⟩)
    (fun x hx => ?_) (fun i hi hr => hr.2 (by omega)) (fun hr => absurd hr.1.1 (by decide)) hst.1 hst.2, hvn,
    ctxB v, List.mem_append_right _ (List.mem_singleton.2 rfl), fun hO => ?_, hvin⟩
  · have := hW.r_phys
    simp only [apiPhys, apiFirst, hal, errIfFirst, initPP, List.map_nil, List.sum_nil] at this ⊢
    by_cases hO : p1.O = [] <;> simp only [hO, if_true, if_false] at this ⊢ <;> omega
  · have := hW.r_count
    simp only [apiCount, apiFirst, hal, errIfFirst, initPP, List.map_nil, List.sum_nil] at this ⊢
    by_cases hO : p1.O = [] <;> simp only [hO, if_true, if_false] at this ⊢ <;> omega
  · have := hW.r_bytes
    simp only [apiBytes, apiFirst, hal, errIfFirst, initPP, List.map_nil, List.sum_nil] at this ⊢
    by_cases hO : p1.O = [] <;> simp only [hO, if_true, if_false] at this ⊢ <;> omega
  · intro x hx; unfold OsslHooksOff at *; rw [hm]; exact cxb_hooks hH hW hZ b x hx
  · rcases cxb_sec hH hW hZ hx with h1 | h1 | h1
    · obtain ⟨⟨e, he, hxe⟩, hO⟩ := h1
      exact Or.inl ⟨⟨e, List.mem_append_left _ (List.mem_append_left _ he), hxe⟩, hO⟩
    · exact Or.inr h1
    · exact Or.inl ⟨inKb x h1, notO x h1⟩
  · have hx : InRange (v - 8#64) (ctxSize + 8) (v - 8#64) := by unfold InRange; simp [ctxSize]
    exact (hvb _ hx).1 ⟨ctxB v, List.mem_append_left _ (hOL _ hO), by unfold ctxB; exact hx⟩

omit hH hW hZ in
/-- `XI` after the call. -/
theorem cx_xiU {k2 : Nat} {sh : Shape} (houts : sh.outs = []) {T0 U : Bool → State}
    (hX : XI (addMem (drvSec p false) (InRange u K)) T0) (hs : ∀ b, (T0 b).sp = p.sp)
    (hil : ∀ b, ImageLoaded (U b))
    (hlowU : LowEq (apiSecOut (initPP p p1 u v K T k2 a) sh (fun _ => False) (T0 false)) (U false) (U true))
    (hk : ∀ b, EnvKept (T0 b) (U b) ∧ (U b).dit = (T0 b).dit) (hrun : ∀ b, (U b).status = .Running) :
    XI (addMem (addMem (drvSec p false) (InRange u K)) (CtxObj v)) U := by
  refine xi_after (xi_mono hX ⟨fun i h => h, fun i h => h, fun i h => h, fun h => h,
    fun x h => Or.inl h⟩) hil hlowU ?_ hk hrun
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i _ => trivial, fun _ => trivial, fun x hx => ?_⟩
  · rcases hi with h | ⟨h18, -⟩
    · exact h.1
    · exact ⟨h18, by simp⟩
  · rcases hi with h | h
    · exact h
    · exact h
  · rcases hx with h | h | h | h | h
    · exact Or.inl h
    · obtain ⟨x', hx', -⟩ := h; rw [houts] at hx'; simp at hx'
    · refine Or.inl (Or.inl (Or.inr ?_))
      unfold DrvScratch
      rw [hs false] at h; exact h
    · exact Or.inr h
    · exact h.elim

/-- After `EVP_AEAD_CTX_init` / `_init_with_direction` (entered at `T0`, returned at `U`): the
`CxI` record at `U` with the `pc` at `0x1001be4`. -/
theorem cx_after (hE : ErrOk prog H E) (hC : CtxOk prog H E C) (hsp : ∀ b, StdinPos p (s b))
    {k2 : Nat} {sh : Shape} (houts : sh.outs = []) (hcells : sh.cells = [])
    {T0 U : Bool → State} (hm : ∀ b, (T0 b).mem = (Z b).mem) (hs : ∀ b, (T0 b).sp = p.sp)
    (hr : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (T0 b).regs.read i = (Z b).regs.read i)
    (hos : ∀ b, (T0 b).os = (Z b).os) (htp : ∀ b, (T0 b).tpidrEl0 = (Z b).tpidrEl0)
    (w : Live × List (BitVec 32))
    (hpost : ∀ b, EnvKept (T0 b) (U b) ∧
      ApiPost H E env (initPP p p1 u v K T k2 a) sh [] w (T0 b) (U b) ∧
      retInt (U b) = boolInt (decide (K = 32 ∧ T ≤ 16)) ∧
      (decide (K = 32 ∧ T ≤ 16) = true →
        C env v ⟨a, bufBytes (T0 b).mem (u, K), effTagLen T, false⟩ (U b)))
    (hX : XI (addMem (addMem (drvSec p false) (InRange u K)) (CtxObj v))
      (fun b => { U b with pc := 0x1001be4#64 })) :
    CxI H E C env p s W (fun b => { U b with pc := 0x1001be4#64 }) a K T p1 u v
      (decide (K = 32 ∧ T ≤ 16)) w.1 w.2
      ((initPP p p1 u v K T k2 a).b - apiKeptPhys w.1 [])
      ((initPP p p1 u v K T k2 a).n - apiKeptCount w.1 [])
      ((initPP p p1 u v K T k2 a).t - apiKeptBytes w.1 []) := by
  let pp := initPP p p1 u v K T k2 a
  let V : Bool → State := fun b => { U b with pc := 0x1001be4#64 }
  have hd := hW.dm
  have ht := tabF_of hH (hd false) hW.e_slots
  have hOL : ∀ e ∈ p1.O, e ∈ p1.L := fun e he => (hd false).2.2.2.2.1.2.2.1 e he
  obtain ⟨hku, hu48, huK, hv8, hv48, hvn, hvin, hvb, hkv⟩ := cxb_blocks hZ
  let kb : BitVec 64 × Nat := (u - 8#64, max K 1 + 8)
  have hap := fun b => (hpost b).2.1
  have hab : ∀ b, AbiReturn (T0 b) (U b) := fun b => (hap b).1.1
  have inLp : ∀ x, InLive p1.L x → InLive pp.L x := fun x ⟨e, he, hxe⟩ =>
    ⟨e, List.mem_append_left _ (List.mem_append_left _ he), hxe⟩
  have inLk : ∀ x, InLive (p1.L ++ [kb]) x → InLive pp.L x := fun x ⟨e, he, hxe⟩ =>
    ⟨e, List.mem_append_left _ he, hxe⟩
  have kbL : ∀ x, InRange kb.1 kb.2 x → InLive pp.L x := fun x hx =>
    ⟨kb, List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.2 rfl)), hx⟩
  have vbL : ∀ x, InRange (v - 8#64) (ctxSize + 8) x → InLive pp.L x := fun x hx =>
    ⟨ctxB v, List.mem_append_right _ (List.mem_singleton.2 rfl), hx⟩
  have hlZ := fun b => hH.live env _ _ _ _ _ (Z b) (hZ.inv b)
  have liveZ : ∀ b x, InLive pp.L x → IsRw (Z b).mem x ∧ ¬ env.others x ∧ ¬ InImage x :=
    fun b x ⟨e, he, hxe⟩ => ((hlZ b).2 e he).2 x hxe
  have hstO : ∀ b x, stackBelow p.stackLo (T0 b).sp x → env.others x := fun b x hx =>
    (cxb_stack hW hZ b (hm b) (hs b)).2 x hx
  have notFp : ∀ b x, InLive pp.L x → ¬ InLive p1.O x → ¬ CtxObj v x →
      ¬ HeapCallFp env pp.L pp.stackLo (T0 b) (fun a => ErrStatic a ∨ InLive pp.O a ∨ CtxObj pp.q a ∨
        ∃ x ∈ sh.outs ++ sh.cells.map cellBuf, InBuf x a) x := fun b x hL hO hQ hc => by
    have hl := liveZ b x hL
    rcases hc with ⟨h1, -, -⟩ | h1 | h1 | h1 | h1 | h1 | h1 | h1
    · exact h1 hL
    · exact hl.2.2 (heapStatic_image h1)
    · exact hl.2.1 (hstO b x h1)
    · exact hl.2.2 (errno_image h1)
    · exact hl.2.2 (errStatic_image h1)
    · exact hO h1
    · exact hQ h1
    · obtain ⟨y, hy, -⟩ := h1; rw [houts, hcells] at hy; simp at hy
  have callK : ∀ b x, InLive pp.L x → ¬ InLive p1.O x → ¬ CtxObj v x →
      (U b).mem.perm x = (Z b).mem.perm x ∧ (U b).mem.vmMeta x = (Z b).mem.vmMeta x ∧
        (U b).mem.read8 x = (Z b).mem.read8 x := fun b x hL hO hQ => by
    rw [← hm b]; exact (hap b).1.2.1 x (notFp b x hL hO hQ)
  have pkU : ∀ b x, env.others x ∨ InLive pp.L x →
      (U b).mem.perm x = (Z b).mem.perm x ∧ (U b).mem.vmMeta x = (Z b).mem.vmMeta x := fun b x hx => by
    rw [← hm b]
    rcases hx with h | h
    · exact (hap b).1.2.2.1 x (Or.inl h)
    · exact (hap b).1.2.2.1 x (Or.inr ⟨h, id⟩)
  have kO : ∀ x, InRange kb.1 kb.2 x → ¬ InLive p1.O x := fun x hx ⟨e, he, hxe⟩ =>
    ((hZ.kfresh false).2.2.2.2 x hx).2.1 ⟨e, hOL e he, hxe⟩
  have kQ : ∀ x, InRange kb.1 kb.2 x → ¬ CtxObj v x := fun x hx hq => hkv x hx (hvin x hq)
  have keyK : ∀ b x, InRange kb.1 kb.2 x →
      (U b).mem.perm x = (Z b).mem.perm x ∧ (U b).mem.vmMeta x = (Z b).mem.vmMeta x ∧
        (U b).mem.read8 x = (Z b).mem.read8 x := fun b x hx => callK b x (kbL x hx) (kO x hx) (kQ x hx)
  have entP : ∀ x, InRange (entOf p p1) 16 x → InLive p1.L x ∧ ¬ InLive p1.O x ∧ ¬ CtxObj v x :=
    fun x hx => by
      have h1 := (afp_not hH (hd false) ht).1 x hx
      exact ⟨h1.1, h1.2.1, fun hq => (hvb x (hvin x hq)).1 (let ⟨e, he, hxe⟩ := h1.1;
        ⟨e, List.mem_append_left _ he, hxe⟩)⟩
  have hfs : ∀ b, (U b).os.fs = (Z b).os.fs := fun b => by rw [← hos b]; exact (hap b).1.2.2.2.2.1
  have hN : ∀ b, ∀ e ∈ w.1, FreshBlock env.others pp.L (U b).mem e.1 e.2 := fun b e he =>
    (hap b).2.2.1 e (by simp [he])
  have entI : ∀ i, i < 16 → InRange (entOf p p1) 16 (entOf p p1 + BitVec.ofNat 64 i) := fun i hi => by
    rw [entOf_off.entI']; exact ht.ent i hi
  have vO : ∀ x, InRange (v - 8#64) (ctxSize + 8) x → ¬ InLive p1.O x := fun x hx ⟨e, he, hxe⟩ =>
    (hvb x hx).1 ⟨e, List.mem_append_left _ (hOL e he), hxe⟩
  exact {
    xi := hX
    pc := fun _ => rfl
    sp := fun b => (hab b).2.2.1.trans (hs b)
    x0 := fun b => (hpost b).2.2.1
    x23 := fun b => by
      show (U b).regs.read 23#5 = _
      rw [(hab b).2.2.2.1 23#5 (by decide) (by decide), hr b 23#5 (by decide) (by decide)]; exact hZ.x23 b
    x24 := fun b => by
      show (U b).regs.read 24#5 = _
      rw [(hab b).2.2.2.1 24#5 (by decide) (by decide), hr b 24#5 (by decide) (by decide)]; exact hZ.x24 b
    keep := fun b i i1 i2 a23 a24 => by
      show (U b).regs.read i = _
      rw [(hab b).2.2.2.1 i i1 i2, hr b i i1 i2]; exact hZ.keep b i i1 i2 a23 a24
    inv := fun b => by
      have h0 := (hap b).2.2.2.1
      have e : pp.L ++ w.1 ++ [] = p1.L ++ [kb] ++ ([ctxB v] ++ w.1) := by
        simp only [pp, initPP, kb, List.append_assoc, List.append_nil, List.cons_append, List.nil_append]
      rw [e] at h0
      exact hH.frame env _ _ _ _ _ (U b) (V b) h0 ⟨fun x => ⟨rfl, rfl⟩, fun x _ _ _ => rfl, rfl, rfl, rfl, rfl⟩
    npos := fun e he => (hN false e he).2.1
    cbN := fun hc => by
      have hx : InRange (v - 8#64) (ctxSize + 8) (v - 8#64) := by unfold InRange; simp [ctxSize]
      exact ((hN false (ctxB v) hc).2.2.2.2 (v - 8#64) hx).2.1 (vbL _ hx)
    einv := fun b => hE.frame env _ _ (U b) _ (hap b).2.2.2.2 ⟨fun x _ => ⟨rfl, rfl, rfl⟩, rfl⟩
    nO := (hap false).2.1
    cphys := by
      have := hW.r_phys
      have hn := (hap false).2.1
      simp only [initPP, apiKeptPhys, apiNFirst, errIfFirst, List.map_nil, List.sum_nil] at this hn ⊢
      by_cases hw : w.1 = []
      · simp only [hw, if_true] at this ⊢; omega
      · have hO : p1.O = [] := Classical.byContradiction fun hO => hw (hn hO)
        simp only [hw, hO, if_true, if_false] at this ⊢; omega
    ccount := by
      have := hW.r_count
      have hn := (hap false).2.1
      simp only [initPP, apiKeptCount, apiNFirst, errIfFirst, List.map_nil, List.sum_nil] at this hn ⊢
      by_cases hw : w.1 = []
      · simp only [hw, if_true] at this ⊢; omega
      · have hO : p1.O = [] := Classical.byContradiction fun hO => hw (hn hO)
        simp only [hw, hO, if_true, if_false] at this ⊢; omega
    cbytes := by
      have := hW.r_bytes
      have hn := (hap false).2.1
      simp only [initPP, apiKeptBytes, apiNFirst, errIfFirst, List.map_nil, List.sum_nil] at this hn ⊢
      by_cases hw : w.1 = []
      · simp only [hw, if_true] at this ⊢; omega
      · have hO : p1.O = [] := Classical.byContradiction fun hO => hw (hn hO)
        simp only [hw, hO, if_true, if_false] at this ⊢; omega
    vnz := hvn
    vblk := hvb
    vpre := fun b => by
      rw [← hZ.vpre b]
      refine readLe_congr fun i hi => ?_
      have hx : InRange (v - 8#64) (ctxSize + 8) (v - 8#64 + BitVec.ofNat 64 i) :=
        inRange_off _ _ _ (by unfold ctxSize; omega) (by omega)
      refine (callK b _ (vbL _ hx) (vO _ hx) fun hq => ?_).2.2
      obtain ⟨-, h1, -⟩ := hq
      rw [toNat_add_ofNat _ _ (by omega)] at h1; omega
    kfresh := fun b => by
      obtain ⟨f1, f2, f3, f4, f5⟩ := hZ.kfresh b
      refine ⟨f1, f2, f3, f4, fun x hx => ⟨?_, (f5 x hx).2⟩⟩
      have hk := keyK b x hx
      exact isRw_of_pv hk.1 hk.2.1 (f5 x hx).1
    kpre := fun b => by
      rw [← hZ.kpre b]
      exact readLe_congr fun i hi => (keyK b _ (show InRange (u - 8#64) (max K 1 + 8) _ from
        inRange_off _ _ _ (by omega) (by omega))).2.2
    klen := fun b => by
      rcases Nat.eq_zero_or_pos K with hK0 | hK0
      · have := hsp b; unfold StdinPos at this; omega
      · have hb := congrArg List.length (hZ.bytes b)
        simp only [readBytes, List.length_map, List.length_range, List.length_take,
          List.length_drop] at hb
        omega
    okspec := by simp
    ctx := fun b hok => by
      have hc := (hpost b).2.2.2 hok
      have hbb : bufBytes (T0 b).mem (u, K) = ((s b).os.fs.stdin.drop p.pos).take K := by
        show readBytes (T0 b).mem u K = _; rw [hm b]; exact hZ.bytes b
      rw [hbb] at hc
      exact hC.frame env v _ (U b) (V b) hc fun x _ => ⟨rfl, rfl, rfl⟩
    e0 := fun b => by
      rw [← hZ.e0 b]
      exact readLe_congr fun i hi =>
        (callK b _ (inLp _ (entP _ (entI i (by omega))).1) (entP _ (entI i (by omega))).2.1
          (entP _ (entI i (by omega))).2.2).2.2
    e8 := fun b => by
      have hin := ht.ent 8 (by omega)
      rw [← hZ.e8 b]
      exact (callK b _ (inLp _ (entP _ hin).1) (entP _ hin).2.1 (entP _ hin).2.2).2.2
    mf := fun b x hx => by
      have hz := hZ.mf b x hx
      have hu : (U b).mem.perm x = (Z b).mem.perm x ∧ (U b).mem.vmMeta x = (Z b).mem.vmMeta x ∧
          (U b).mem.read8 x = (Z b).mem.read8 x := by
        rw [← hm b]
        refine (hap b).1.2.1 x (fun hc => ?_)
        rcases hc with ⟨h1, h2, h3⟩ | h1 | h1 | h1 | h1 | h1 | h1 | h1
        · exact hx (Or.inl ⟨fun h => h1 (inLp x h), h2, h3⟩)
        · exact hx (Or.inr (Or.inl h1))
        · refine hx (Or.inr (Or.inr (Or.inl ?_)))
          have h1' : stackBelow p.stackLo (T0 b).sp x := h1
          rw [hs b] at h1'
          unfold DrvScratch; rw [hW.e_sp, hW.e_lo]; exact h1'
        · exact hx (Or.inr (Or.inr (Or.inr (Or.inl h1))))
        · exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1)))))
        · exact hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))))
        · have hv := hvb x (hvin x h1)
          exact hx (Or.inl ⟨fun ⟨e, he, hxe⟩ => hv.1 ⟨e, List.mem_append_left _ he, hxe⟩, hv.2.1, hv.2.2⟩)
        · obtain ⟨y, hy, -⟩ := h1; rw [houts, hcells] at hy; simp at hy
      exact ⟨hu.1.trans hz.1, hu.2.1.trans hz.2.1, hu.2.2.trans hz.2.2⟩
    pk := fun b x hx => by
      have hz := hZ.pk b x hx
      have hu : (U b).mem.perm x = (Z b).mem.perm x ∧ (U b).mem.vmMeta x = (Z b).mem.vmMeta x := by
        rcases hx with h1 | h1 | h1
        · exact pkU b x (Or.inl h1)
        · rw [← hm b]; exact (hpost b).1.2.1 x h1
        · exact pkU b x (Or.inr (inLp x h1))
      exact ⟨hu.1.trans hz.1, hu.2.trans hz.2⟩
    tp := fun b => (hpost b).1.1.trans ((htp b).trans (hZ.tp b))
    stdin := fun b => (congrArg (fun f => f.stdin) (hfs b)).trans (hZ.stdin b)
    entries := fun b => (congrArg (fun f => f.entries) (hfs b)).trans (hZ.entries b)
    fds := fun b fd hfd => (congrArg (fun f => f.fds fd) (hfs b)).trans (hZ.fds b fd hfd)
    fd0 := fun b => by
      obtain ⟨e, h1, h2⟩ := hZ.fd0 b
      exact ⟨e, h1, (congrArg (fun f => f.fds 0#64) (hfs b)).trans h2⟩
    osk := fun b => by
      obtain ⟨-, -, -, o1, -, o2, o3, o4, o5, o6⟩ := (hap b).1
      obtain ⟨k1, k2, k3, k4, k5, k6⟩ := hZ.osk b
      have e := hos b
      exact ⟨o1.trans ((congrArg (fun o => o.brkStart) e).trans k1),
        o2.trans ((congrArg (fun o => o.trace) e).trans k2),
        o3.trans ((congrArg (fun o => o.sigActions) e).trans k3),
        o4.trans ((congrArg (fun o => o.sigAltStack) e).trans k4),
        o5.trans ((congrArg (fun o => o.sigMask) e).trans k5),
        o6.trans ((congrArg (fun o => o.sigPending) e).trans k6)⟩ }

end

/-- `init:` (`kind = 1`), `0x1001b90`-`0x1001b9c`: `b.ne` (not taken), `mov x5, xzr`,
`bl EVP_AEAD_CTX_init`, `b 0x1001be4`, from `CxB` to `CxI`. -/
theorem cx_init1 {k : State → State} {Q : (Bool → State) → Prop}
    (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    (hC : CtxOk (kernelProgram k) H E C)
    {s : Bool → State} {kind : Nat} {a : Aead} {K T : Nat} {dir : Bool} {W : Bool → State}
    {p1 : DrvArgs} (hW : SAt H E C env p s W kind a K T dir p1) {u v : BitVec 64} {Z : Bool → State}
    (hZ : CxB H E env p s W Z kind a K T p1 u v) (hk1 : kind = 1)
    (hsp : ∀ b, StdinPos p (s b))
    (h : ∀ (Z' : Bool → State) (ok : Bool) (N : Live) (Q2 : List (BitVec 32)) (b1 n1 t1 : Nat),
      CxI H E C env p s W Z' a K T p1 u v ok N Q2 b1 n1 t1 → TReach k (fun b => TokStop (s b)) Z' Q) :
    TReach k (fun b => TokStop (s b)) Z Q := by
  have htl := tokLike_tokStop s
  let S := addMem (drvSec p false) (InRange u K)
  have pub : ∀ (R : Bool → RegFile), (∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R false).read i = (R true).read i) →
      ∀ i : BitVec 5, ¬ S.regs i → (R false).read i = (R true).read i :=
    fun R hR i hi => hR i (by simpa [S, addMem, drvSec] using hi)
  have pZ : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (Z false).regs.read i = (Z true).regs.read i :=
    fun i hi => hZ.xi.low.1 i (by simpa [addMem, drvSec] using hi)
  have hT64 : T < 2 ^ 64 := by have := hW.tle; unfold maxLen at this; omega
  -- b.ne 0x1001bdc (not taken)
  refine xstepR' htl 0xb90 (.bCond .NE 0x4c#64) (fun b => (Z b).regs)
    (BitVec.ofNat 64 (0x1001000 + (0xb90 + 4))) rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (by decide) hZ.xi (fun b => hZ.pc b)
    (fun b => by
      rw [exec_bcond, hZ.cnd b, hk1, hZ.pc b]
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false]
      rfl) (pub (fun b => (Z b).regs) pZ) ?_
  intro h1
  -- mov x5, xzr
  let R1 : Bool → RegFile := fun b => (Z b).regs.write 5#5 0#64
  have pR1 := pubw_any (R := fun b => (Z b).regs) pZ 5#5 0#64
  refine xstepR' htl 0xb94 (.logicalShift .W64 .ORR (.gpr 5#5) .xzr .xzr .LSL 0) R1
    (BitVec.ofNat 64 (0x1001000 + (0xb94 + 4))) rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (by decide) h1 (fun _ => rfl)
    (fun b => by rw [exec_movxzr _ _ rfl, pc_add4 _ 0xb94 rfl]) (pub R1 pR1) ?_
  intro h2
  -- bl EVP_AEAD_CTX_init
  let r : BitVec 64 := BitVec.ofNat 64 (0x1001000 + 0xb98 + 4)
  refine bl_step htl 0xb98 0x36b0#64 ctxInitAddr rfl (by decide) (by decide) (by decide) (by decide)
    h2.good (fun _ => rfl) ?_
  let Z2 : Bool → State := fun b => { Z b with regs := R1 b, pc := BitVec.ofNat 64 (0x1001000 + (0xb94 + 4)) }
  let T0 : Bool → State := fun b => blS r ctxInitAddr (Z2 b)
  have hX : XI S T0 :=
    xi_regs' h2 (fun b => (R1 b).write 30#5 r) ctxInitAddr (fun i hi => by
      simp only [rd_write]; split
      · rfl
      · exact pR1 i (by simpa [S, addMem, drvSec] using hi))
  let pp := initPP p p1 u v K T 0 a
  have hargs : ∀ b (i : Nat) (hi : i < (initShape pp).args.length),
      (T0 b).regs.read (BitVec.ofNat 5 i) = (initShape pp).args[i]'hi := by
    intro b i hi
    have h6 : i < 6 := hi
    show ((R1 b).write 30#5 r).read (BitVec.ofNat 5 i) = _
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [R1]; rw [rwn _ _ (by decide), rwn _ _ (by decide)]; exact hZ.x0 b
    · simp only [R1]; rw [rwn _ _ (by decide), rwn _ _ (by decide)]; exact hZ.x1 b
    · simp only [R1]; rw [rwn _ _ (by decide), rwn _ _ (by decide)]; exact hZ.x2 b
    · simp only [R1]; rw [rwn _ _ (by decide), rwn _ _ (by decide)]; exact hZ.x3 b
    · simp only [R1]; rw [rwn _ _ (by decide), rwn _ _ (by decide)]; exact hZ.x4 b
    · simp only [R1]; rw [rwn _ _ (by decide)]; exact rws _ _ _
  have hlow : LowEq pp.sec (T0 false) (T0 true) :=
    lowEq_pubRegs (fun i => i.toNat < 6) (fun i hi => by
      have e : BitVec.ofNat 5 i.toNat = i := by simp
      have h1 := hargs false i.toNat hi
      have h2 := hargs true i.toNat hi
      rw [e] at h1 h2
      exact h1.trans h2.symm) hX.low
  obtain ⟨-, -, -, hal0⟩ := stack_facts (hW.dm false)
  rw [hW.e_sp] at hal0
  have hr : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (T0 b).regs.read i = (Z b).regs.read i :=
    fun b i i1 i2 => by
      show ((R1 b).write 30#5 r).read i = _
      have n30 : i ≠ 30#5 := fun e => by rw [e] at i2; simp at i2
      have n5 : i ≠ 5#5 := fun e => by rw [e] at i1; simp at i1
      simp only [R1]; rw [rwn _ _ n30, rwn _ _ n5]
  refine xcallOut (hC.init env) pp htl hX (fun _ => rfl)
    (fun b => by show (Z b).sp.toNat % 16 = 0; rw [hZ.sp b]; exact hal0) r
    (fun b => by show ((R1 b).write 30#5 r).read 30#5 = r; rw [rws]) (by decide) (by decide)
    (fun b => by
      have hpre := cx_apiPre (k2 := 0) (sh := initShape pp) hH hW hZ rfl rfl rfl rfl rfl rfl rfl rfl b
        (T0 := T0 b) rfl (hZ.sp b) (hargs b)
        (hH.frame env _ _ _ _ _ (Z b) _ (hZ.inv b) ⟨fun x => ⟨rfl, rfl⟩, fun x _ _ _ => rfl, rfl, rfl, rfl, rfl⟩)
        (hE.frame env _ _ (Z b) _ (hZ.einv b) ⟨fun x _ => ⟨rfl, rfl, rfl⟩, rfl⟩)
      exact ⟨hpre.1, hpre.2, hT64⟩) hlow ?_
  intro w U hcs hil hlowU hpost
  have hab : ∀ b, AbiReturn (T0 b) (U b) := fun b => (hpost b).2.2.1.1.1
  have hXU := cx_xiU (k2 := 0) (sh := initShape pp) rfl hX (fun b => hZ.sp b) hil hlowU
    (fun b => ⟨(hpost b).1, (hpost b).2.1⟩) (fun b => (hab b).1)
  have hpcU : ∀ b, (U b).pc = BitVec.ofNat 64 (0x1001000 + 0xb9c) := fun b => by
    rw [(hab b).2.1]; show ((R1 b).write 30#5 r).read 30#5 = _; rw [rws]
  have pU : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (U false).regs.read i = (U true).regs.read i :=
    fun i hi => hXU.low.1 i (by simpa [addMem, drvSec] using hi)
  -- b 0x1001be4
  refine xstepR' htl 0xb9c (.b 0x48#64) (fun b => (U b).regs) 0x1001be4#64 rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) hXU hpcU
    (fun b => by
      rw [Q786.exec_b, hpcU b, show BitVec.ofNat 64 (0x1001000 + 0xb9c) + 0x48#64 = 0x1001be4#64 by decide])
    (fun i hi => pU i (by simpa [addMem, drvSec] using hi)) ?_
  intro hXV
  exact h _ _ _ _ _ _ _ (cx_after hH hW hZ hE hC hsp (k2 := 0) (sh := initShape pp) rfl rfl
    (T0 := T0) (U := U) (fun _ => rfl) (fun b => hZ.sp b) hr (fun _ => rfl) (fun _ => rfl) w
    (fun b => ⟨(hpost b).1, (hpost b).2.2⟩) hXV)

/-- `initd:` (`kind = 2`), `0x1001b90`, `0x1001bdc`-`0x1001be0`: `b.ne` (taken),
`ldur w5, [x29, #-64]` (the direction), `bl EVP_AEAD_CTX_init_with_direction`, from `CxB` to `CxI`.
Needs `main`'s frame pointer (`x29 = sp + 0xa0`, from `DrvAt` at the token's entry), which `SAt`
and `CxB` do not record. -/
theorem cx_init2 {k : State → State} {Q : (Bool → State) → Prop}
    (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    (hC : CtxOk (kernelProgram k) H E C)
    {s : Bool → State} {kind : Nat} {a : Aead} {K T : Nat} {dir : Bool} {W : Bool → State}
    {p1 : DrvArgs} (hW : SAt H E C env p s W kind a K T dir p1) {u v : BitVec 64} {Z : Bool → State}
    (hZ : CxB H E env p s W Z kind a K T p1 u v) (hk2 : kind = 2)
    (hsp : ∀ b, StdinPos p (s b)) (h29 : ∀ b, (s b).regs.read 29#5 = p.sp + 0xa0#64)
    (h : ∀ (Z' : Bool → State) (ok : Bool) (N : Live) (Q2 : List (BitVec 32)) (b1 n1 t1 : Nat),
      CxI H E C env p s W Z' a K T p1 u v ok N Q2 b1 n1 t1 → TReach k (fun b => TokStop (s b)) Z' Q) :
    TReach k (fun b => TokStop (s b)) Z Q := by
  have htl := tokLike_tokStop s
  let S := addMem (drvSec p false) (InRange u K)
  have pub : ∀ (R : Bool → RegFile), (∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R false).read i = (R true).read i) →
      ∀ i : BitVec 5, ¬ S.regs i → (R false).read i = (R true).read i :=
    fun R hR i hi => hR i (by simpa [S, addMem, drvSec] using hi)
  have pZ : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (Z false).regs.read i = (Z true).regs.read i :=
    fun i hi => hZ.xi.low.1 i (by simpa [addMem, drvSec] using hi)
  have hT64 : T < 2 ^ 64 := by have := hW.tle; unfold maxLen at this; omega
  have hd := hW.dm
  have ht := tabF_of hH (hd false) hW.e_slots
  have z29 : ∀ b, (Z b).regs.read 29#5 = p.sp + 0xa0#64 := fun b => by
    rw [hZ.keep b 29#5 (by decide) (by decide) (by decide) (by decide),
      hW.cs b 29#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)]
    exact h29 b
  -- b.ne 0x1001bdc (taken)
  refine xstepR' htl 0xb90 (.bCond .NE 0x4c#64) (fun b => (Z b).regs)
    (BitVec.ofNat 64 (0x1001000 + 0xbdc)) rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (by decide) hZ.xi (fun b => hZ.pc b)
    (fun b => by
      rw [exec_bcond, hZ.cnd b, hk2, hZ.pc b]
      simp only [show decide ((2 : Nat) ≠ 1) = true from rfl, if_true]
      rfl) (pub (fun b => (Z b).regs) pZ) ?_
  intro h1
  -- ldur w5, [x29, #-64]
  have h48 : p.sp.toNat + mainFrameSize ≤ 2 ^ 48 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h48⟩ := hd false
    rw [hW.e_sp] at h48; exact h48
  have hmf : ∀ i, i < 8 → MainFrame p1 (p.sp + 0x60#64 + BitVec.ofNat 64 i) := fun i hi => by
    unfold MainFrame InRange
    rw [hW.e_sp, BitVec.toNat_add, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]
    simp only [mainFrameSize] at h48 ⊢; omega
  have mfO : ∀ b x, MainFrame p1 x → env.others x ∧ IsRw (W b).mem x := fun b x hx =>
    (hd b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x (Or.inl hx)
  have mfK : ∀ b x, MainFrame p1 x → (Z b).mem.perm x = (W b).mem.perm x ∧
      (Z b).mem.vmMeta x = (W b).mem.vmMeta x ∧ (Z b).mem.read8 x = (W b).mem.read8 x := fun b x hx =>
    hZ.mf b x ((afp_not hH (hd b) ht).2.1 x (mfO b x hx).1 (mainFrame_not_scratch hx))
  let k2 : Nat := if dir then 1 else 0
  let v5 : BitVec 64 := BitVec.ofNat 64 k2
  refine tstepLdr (BitVec.ofNat 64 (0x1001000 + 0xbdc)) 0xbdc .W32 .W32 5#5
    (.UnscaledOffset (.gpr 29#5) 0xffffffffffffffc0#64) (p.sp + 0x60#64) (fun _ => v5) rfl rfl
    (by decide) (by decide) rfl h1.good (fun _ => rfl)
    (fun b => not_stop htl (h1.good b).2.1
      (by show BitVec.ofNat 64 (0x1001000 + 0xbdc) ≠ loopHead; decide)
      (by show BitVec.ofNat 64 (0x1001000 + 0xbdc) ≠ mainEpilogue; decide))
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((29#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      show ((Z b).regs.read 29#5 + _, _) = _
      rw [z29 b, BitVec.add_assoc]; rfl)
    (fun b => canRead_rw fun i hi => by
      have hx := hmf i (by simp [MemWidth.bytes] at hi; omega)
      exact isRw_of_pv (mfK b _ hx).1 (mfK b _ hx).2.1 (mfO b _ hx).2)
    (fun b => by
      have e : (Z b).mem.read32 (p.sp + 0x60#64) = if dir then 1#32 else 0#32 := by
        rw [read32_congr (P := MainFrame p1) (fun x hx => (mfK b x hx).2.2) _
          (fun i hi => hmf i (by omega))]
        exact hW.l60 b
      show ldVal .W32 ((Z b).mem.readSized .W32 false (p.sp + 0x60#64)) = v5
      simp only [ldVal, Mem.readSized]
      rw [e]; cases dir <;> rfl) ?_
  let R1 : Bool → RegFile := fun b => (Z b).regs.write 5#5 v5
  have pR1 := pubw_any (R := fun b => (Z b).regs) pZ 5#5 v5
  have h2 := xi_regs' h1 R1 (BitVec.ofNat 64 (0x1001000 + 0xbdc) + 4#64) (pub R1 pR1)
  -- bl EVP_AEAD_CTX_init_with_direction
  let r : BitVec 64 := BitVec.ofNat 64 (0x1001000 + 0xbe0 + 4)
  refine bl_step htl 0xbe0 0x3790#64 ctxInitDirAddr rfl (by decide) (by decide) (by decide) (by decide)
    h2.good (fun _ => pc_add4 _ 0xbdc rfl) ?_
  let Z2 : Bool → State := fun b => { Z b with regs := R1 b, pc := BitVec.ofNat 64 (0x1001000 + 0xbdc) + 4#64 }
  let T0 : Bool → State := fun b => blS r ctxInitDirAddr (Z2 b)
  have hX : XI S T0 :=
    xi_regs' h2 (fun b => (R1 b).write 30#5 r) ctxInitDirAddr (fun i hi => by
      simp only [rd_write]; split
      · rfl
      · exact pR1 i (by simpa [S, addMem, drvSec] using hi))
  let pp := initPP p p1 u v K T k2 a
  have hargs : ∀ b (i : Nat) (hi : i < (initDirShape pp).args.length),
      (T0 b).regs.read (BitVec.ofNat 5 i) = (initDirShape pp).args[i]'hi := by
    intro b i hi
    have h6 : i < 6 := hi
    show ((R1 b).write 30#5 r).read (BitVec.ofNat 5 i) = _
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [R1]; rw [rwn _ _ (by decide), rwn _ _ (by decide)]; exact hZ.x0 b
    · simp only [R1]; rw [rwn _ _ (by decide), rwn _ _ (by decide)]; exact hZ.x1 b
    · simp only [R1]; rw [rwn _ _ (by decide), rwn _ _ (by decide)]; exact hZ.x2 b
    · simp only [R1]; rw [rwn _ _ (by decide), rwn _ _ (by decide)]; exact hZ.x3 b
    · simp only [R1]; rw [rwn _ _ (by decide), rwn _ _ (by decide)]; exact hZ.x4 b
    · simp only [R1]; rw [rwn _ _ (by decide)]; exact rws _ _ _
  have hlow : LowEq pp.sec (T0 false) (T0 true) :=
    lowEq_pubRegs (fun i => i.toNat < 6) (fun i hi => by
      have e : BitVec.ofNat 5 i.toNat = i := by simp
      have h1 := hargs false i.toNat hi
      have h2 := hargs true i.toNat hi
      rw [e] at h1 h2
      exact h1.trans h2.symm) hX.low
  obtain ⟨-, -, -, hal0⟩ := stack_facts (hW.dm false)
  rw [hW.e_sp] at hal0
  have hr : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (T0 b).regs.read i = (Z b).regs.read i :=
    fun b i i1 i2 => by
      show ((R1 b).write 30#5 r).read i = _
      have n30 : i ≠ 30#5 := fun e => by rw [e] at i2; simp at i2
      have n5 : i ≠ 5#5 := fun e => by rw [e] at i1; simp at i1
      simp only [R1]; rw [rwn _ _ n30, rwn _ _ n5]
  refine xcallOut (hC.initDir env) pp htl hX (fun _ => rfl)
    (fun b => by show (Z b).sp.toNat % 16 = 0; rw [hZ.sp b]; exact hal0) r
    (fun b => by show ((R1 b).write 30#5 r).read 30#5 = r; rw [rws]) (by decide) (by decide)
    (fun b => by
      have hpre := cx_apiPre (k2 := k2) (sh := initDirShape pp) hH hW hZ rfl rfl rfl rfl rfl rfl rfl rfl b
        (T0 := T0 b) rfl (hZ.sp b) (hargs b)
        (hH.frame env _ _ _ _ _ (Z b) _ (hZ.inv b) ⟨fun x => ⟨rfl, rfl⟩, fun x _ _ _ => rfl, rfl, rfl, rfl, rfl⟩)
        (hE.frame env _ _ (Z b) _ (hZ.einv b) ⟨fun x _ => ⟨rfl, rfl, rfl⟩, rfl⟩)
      exact ⟨hpre.1, hpre.2, hT64, by show k2 ≤ 1; cases dir <;> decide⟩) hlow ?_
  intro w U hcs hil hlowU hpost
  have hab : ∀ b, AbiReturn (T0 b) (U b) := fun b => (hpost b).2.2.1.1.1
  have hXU := cx_xiU (k2 := k2) (sh := initDirShape pp) rfl hX (fun b => hZ.sp b) hil hlowU
    (fun b => ⟨(hpost b).1, (hpost b).2.1⟩) (fun b => (hab b).1)
  have hpcU : ∀ b, (U b).pc = 0x1001be4#64 := fun b => by
    rw [(hab b).2.1]; show ((R1 b).write 30#5 r).read 30#5 = _; rw [rws]
  have eU : ∀ b, U b = { U b with pc := 0x1001be4#64 } := fun b => by rw [← hpcU b]
  refine treach_congr eU ?_
  exact h _ _ _ _ _ _ _ (cx_after hH hW hZ hE hC hsp (k2 := k2) (sh := initDirShape pp) rfl rfl
    (T0 := T0) (U := U) (fun _ => rfl) (fun b => hZ.sp b) hr (fun _ => rfl) (fun _ => rfl) w
    (fun b => ⟨(hpost b).1, (hpost b).2.2⟩) (xi_congr eU hXU))

/-- GAP: `0x1001be4`-`0x1001bf4`: `mov w25, w0`, `cbnz w0`; on failure `ldr x0, [x23]`,
`OPENSSL_free` of the context block, `str xzr, [x23]`; from `CxI` to `FAt`. -/
theorem cx_join {k : State → State} {Q : (Bool → State) → Prop}
    (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    (hO : OsslOk (kernelProgram k) H) (hC : CtxOk (kernelProgram k) H E C)
    {s : Bool → State} {kind : Nat} {a : Aead} {K T : Nat} {dir : Bool} {W : Bool → State}
    {p1 : DrvArgs} (hW : SAt H E C env p s W kind a K T dir p1) {u v : BitVec 64} {Z : Bool → State}
    {ok : Bool} {N : Live} {Q2 : List (BitVec 32)} {b1 n1 t1 : Nat}
    (hZ : CxI H E C env p s W Z a K T p1 u v ok N Q2 b1 n1 t1) (hk0 : kind ≠ 0)
    (h : ∀ (Z' : Bool → State) (ok : Bool) (q : BitVec 64) (X N : Live) (Q2 : List (BitVec 32))
      (b2 n2 t2 : Nat), FAt H E C env p s W Z' kind a K T p1 u ok q X N Q2 b2 n2 t2 →
      TReach k (fun b => TokStop (s b)) Z' Q) :
    TReach k (fun b => TokStop (s b)) Z Q := by
  have htl := tokLike_tokStop s
  let S := addMem (addMem (drvSec p false) (InRange u K)) (CtxObj v)
  have pub : ∀ (R : Bool → RegFile), (∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R false).read i = (R true).read i) →
      ∀ i : BitVec 5, ¬ S.regs i → (R false).read i = (R true).read i :=
    fun R hR i hi => hR i (by simpa [S, addMem, drvSec] using hi)
  have pZ : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (Z false).regs.read i = (Z true).regs.read i :=
    fun i hi => hZ.xi.low.1 i (by simpa [S, addMem, drvSec] using hi)
  -- mov w25, w0
  let v25 : BitVec 64 := if ok then 1#64 else 0#64
  let R1 : Bool → RegFile := fun b => (Z b).regs.write 25#5 v25
  have pR1 := pubw_any (R := fun b => (Z b).regs) pZ 25#5 v25
  have hw0 : ∀ b, ((Z b).regs.read 0#5).setWidth 32 = boolInt ok := fun b => hZ.x0 b
  refine xstepR' htl 0xbe4 (.logicalShift .W32 .ORR (.gpr 25#5) .xzr (.gpr 0#5) .LSL 0) R1
    (BitVec.ofNat 64 (0x1001000 + (0xbe4 + 4))) rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (by decide) hZ.xi (fun b => hZ.pc b)
    (fun b => by
      rw [exec_movw _ _ _ rfl rfl, hZ.pc b]
      have e : (((Z b).regs.read 0#5).truncate 32).zeroExtend 64 = v25 := by
        rw [show ((Z b).regs.read 0#5).truncate 32 = ((Z b).regs.read 0#5).setWidth 32 from rfl, hw0 b]
        cases ok <;> rfl
      rw [e]; rfl) (pub R1 pR1) ?_
  intro h1
  -- cbnz w0
  let pcJ : BitVec 64 := if ok then 0x1001bf8#64 else 0x1001bec#64
  refine xstepR' htl 0xbe8 (.cbz .W32 true (.gpr 0#5) 0x10#64) R1 pcJ rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) h1 (fun _ => rfl)
    (fun b => by
      rw [Q788.exec_cbnz32]
      have e : (R1 b).read 0#5 = (Z b).regs.read 0#5 := by simp only [R1]; rw [rwn _ _ (by decide)]
      rw [w32_zero ({ Z b with regs := R1 b, pc := BitVec.ofNat 64 (0x1001000 + (0xbe4 + 4)) }) 0#5
        ((Z b).regs.read 0#5) e rfl, hw0 b]
      cases ok <;> rfl) (pub R1 pR1) ?_
  intro h2
  cases ok
  · -- failure: `ldr x0, [x23]`, `OPENSSL_free`, `str xzr, [x23]`
    have hd := hW.dm
    have ht := tabF_of hH (hd false) hW.e_slots
    let kb : BitVec 64 × Nat := (u - 8#64, max K 1 + 8)
    let L' : Live := p1.L ++ [kb] ++ ([ctxB v] ++ N)
    have hlZ := fun b => hH.live env _ _ _ _ _ (Z b) (hZ.inv b)
    have liveZ : ∀ b x, InLive L' x → IsRw (Z b).mem x ∧ ¬ env.others x ∧ ¬ InImage x :=
      fun b x ⟨e, he, hxe⟩ => ((hlZ b).2 e he).2 x hxe
    have inL : ∀ x, InLive p1.L x → InLive L' x := fun x ⟨e, he, hxe⟩ =>
      ⟨e, List.mem_append_left _ (List.mem_append_left _ he), hxe⟩
    have inK : ∀ x, InRange kb.1 kb.2 x → InLive L' x := fun x hx =>
      ⟨kb, List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.2 rfl)), hx⟩
    have inN : ∀ e ∈ N, ∀ x, InRange e.1 e.2 x → InLive L' x := fun e he x hx =>
      ⟨e, List.mem_append_right _ (List.mem_append_right _ he), hx⟩
    have cbL : ctxB v ∈ L' := List.mem_append_right _ (List.mem_append_left _ (List.mem_singleton.2 rfl))
    have hv48 : (v - 8#64).toNat + (ctxSize + 8) ≤ 2 ^ 48 := ((hlZ false).2 _ cbL).1
    have hv8 : (v - 8#64).toNat + 8 = v.toNat := sub8_toNat (by unfold ctxSize at hv48; omega)
    have ctxIn : ∀ x, CtxObj v x → InRange (v - 8#64) (ctxSize + 8) x := fun x ⟨_, h1, h2⟩ => by
      unfold InRange; omega
    have kfr := hZ.kfresh false
    have hu8 : (u - 8#64).toNat + 8 = u.toNat := sub8_toNat (by have := kfr.2.2.2.1; omega)
    have pwN : ∀ e ∈ N, ∀ x, InRange e.1 e.2 x → ¬ InRange (v - 8#64) (ctxSize + 8) x := by
      intro e he x hx hc
      have hpw := (hlZ false).1
      rw [← List.append_assoc] at hpw
      exact (List.pairwise_append.1 hpw).2.2 (ctxB v) (List.mem_append_right _ (List.mem_singleton.2 rfl))
        e he x hc hx
    have pwT : ∀ e ∈ N, ∀ x, InRange e.1 e.2 x → ¬ InLive p1.L x := by
      intro e he x hx ⟨f, hf, hfx⟩
      have hpw := (hlZ false).1
      rw [List.append_assoc] at hpw
      exact (List.pairwise_append.1 hpw).2.2 f hf e
        (List.mem_append_right _ (List.mem_append_right _ he)) x hfx hx
    have entP : ∀ x, InRange (entOf p p1) 16 x → InLive p1.L x ∧ ¬ InLive p1.O x ∧ ¬ InImage x :=
      fun x hx => ⟨(afp_not hH (hd false) ht).1 x hx |>.1, (afp_not hH (hd false) ht).1 x hx |>.2.1,
        (afp_not hH (hd false) ht).1 x hx |>.2.2.2⟩
    have hSm0 : ∀ x, (addMem (drvSec p false) (InRange u K)).mem x → (InLive p1.L x ∧ ¬ InImage x) ∨
        (env.others x ∧ DrvScratch p x) ∨ InRange kb.1 kb.2 x := fun x hx => by
      have hcx := ctxs_eq (p := p) hW.e_slots
      rcases hx with (⟨y, hy, hq⟩ | hs) | hu
      · rw [← hcx] at hy
        have h1 := ctxObj_live hH (hW.dm false) hy hq
        exact Or.inl ⟨h1.1, ((afp_not hH (hd false) ht).2.2.2.2 x h1.1).2⟩
      · have hs' : DrvScratch p1 x := by unfold DrvScratch at *; rw [hW.e_sp, hW.e_lo]; exact hs
        exact Or.inr (Or.inl ⟨((hW.dm false).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x (Or.inr hs')).1, hs⟩)
      · refine Or.inr (Or.inr ?_)
        show InRange (u - 8#64) (max K 1 + 8) x
        unfold InRange at hu ⊢; omega
    have hSm : ∀ x, S.mem x → (InLive p1.L x ∧ ¬ InImage x) ∨ (env.others x ∧ DrvScratch p x) ∨
        InRange kb.1 kb.2 x ∨ InRange (v - 8#64) (ctxSize + 8) x := fun x hx => by
      rcases hx with h0 | hc
      · rcases hSm0 x h0 with g | g | g
        · exact Or.inl g
        · exact Or.inr (Or.inl g)
        · exact Or.inr (Or.inr (Or.inl g))
      · exact Or.inr (Or.inr (Or.inr (ctxIn x hc)))
    have hSimg : ∀ x, S.mem x → ¬ InImage x := fun x hx => by
      rcases hSm x hx with h1 | h1 | h1 | h1
      · exact h1.2
      · exact env.others_offImage x h1.1
      · exact (kfr.2.2.2.2 x h1).2.2.2
      · exact (hZ.vblk x h1).2.2
    -- ldr x0, [x23]
    have entRw : ∀ b, RwN (Z b).mem (entOf p p1) 8 := fun b i hi => by
      have hin := ht.ent i (by omega)
      rw [← entOf_off.entI' p p1 i] at hin
      exact (liveZ b _ (inL _ (entP _ hin).1)).1
    have hR1 : ∀ b (i : BitVec 5), i ≠ 25#5 → (R1 b).read i = (Z b).regs.read i := fun b i hi => by
      simp only [R1]; rw [rwn _ _ hi]
    refine tstepLdr (BitVec.ofNat 64 (0x1001000 + 0xbec)) 0xbec .W64 .X64 0#5 (.Offset (.gpr 23#5) 0#64)
      (entOf p p1) (fun _ => v) rfl rfl (by decide) (by decide) rfl h2.good (fun _ => rfl)
      (fun b => not_stop htl (h2.good b).2.1 (by show (0x1001bec#64 : BitVec 64) ≠ loopHead; decide)
        (by show (0x1001bec#64 : BitVec 64) ≠ mainEpilogue; decide))
      (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
      (fun b => by
        simp only [evalAddrMode, CpuState.readReg64, show ((23#5 : BitVec 5) == 31#5) = false from rfl,
          Bool.false_eq_true, if_false]
        show ((R1 b).read 23#5 + _, _) = _
        rw [hR1 b _ (by decide), hZ.x23 b, BitVec.add_zero])
      (fun b => canRead_rw (entRw b))
      (fun b => by
        simp only [ldVal, Mem.readSized]
        apply BitVec.eq_of_toNat_eq
        show ((Z b).mem.read64 (entOf p p1)).toNat = _
        rw [readLe_read64]; exact hZ.e0 b) ?_
    let R2 : Bool → RegFile := fun b => (R1 b).write 0#5 v
    have pR2 := pubw_any (R := R1) pR1 0#5 v
    have h3 := xi_regs' h2 R2 (BitVec.ofNat 64 (0x1001000 + 0xbec) + 4#64) (pub R2 pR2)
    -- bl OPENSSL_free
    let rB : BitVec 64 := BitVec.ofNat 64 (0x1001000 + 0xbf0 + 4)
    refine bl_step htl 0xbf0 0x45a8#64 osslFreeAddr rfl (by decide) (by decide) (by decide) (by decide)
      h3.good (fun _ => show (BitVec.ofNat 64 (0x1001000 + 0xbec) + 4#64 : BitVec 64) = _ by decide) ?_
    let T3 : Bool → State := fun b => { Z b with regs := R2 b, pc := BitVec.ofNat 64 (0x1001000 + 0xbec) + 4#64 }
    have hX4 : XI S (fun b => blS rB osslFreeAddr (T3 b)) :=
      xi_regs' h3 (fun b => (R2 b).write 30#5 rB) osslFreeAddr (fun i hi => by
        simp only [rd_write]; split
        · rfl
        · exact pR2 i (by simpa [S, addMem, drvSec] using hi))
    obtain ⟨-, -, -, hal0⟩ := stack_facts (hd false)
    rw [hW.e_sp] at hal0
    have hScr : ∀ b x, DrvScratch p1 x → env.others x := fun b x hx =>
      ((hd b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 x (Or.inr hx)).1
    refine xcall_free hO htl env L' p1.R b1 n1 t1 ctxSize (p1.L ++ [kb]).length p.stackLo v hX4
      (afterClosed_addMem (afterClosed_addMem (afterClosed_drvSec p) _) _) (fun _ => rfl)
      (fun b => by show (Z b).sp.toNat % 16 = 0; rw [hZ.sp b]; exact hal0) rB
      (fun b => rws _ _ _) (by decide) (by decide)
      (fun b => by show ((R2 b).write 30#5 rB).read 0#5 = v; simp only [R2]; rw [rwn _ _ (by decide), rws])
      (fun b => hH.frame env _ _ _ _ _ (Z b) _ (hZ.inv b)
        ⟨fun x => ⟨rfl, rfl⟩, fun x _ _ _ => rfl, rfl, rfl, rfl, rfl⟩)
      (fun x hx => ?_) (fun b => ?_) (fun b x hx => ?_)
      (fun x hx => Or.inl (Or.inl (Or.inr (by unfold DrvScratch; rw [← hZ.sp false]; exact hx))))
      (fun b => ?_) (fun x hx hs => hSimg x hs (hooks_image hx))
      (by simp [blockAt, L', ctxB]) (fun b => hZ.vpre b) (fun x hx hs => ?_) ?_
    · rcases hSm x hx with h1 | h1 | h1 | h1
      · exact Or.inl (inL x h1.1)
      · exact Or.inr h1.1
      · exact Or.inl (inK x h1)
      · exact Or.inl ⟨_, cbL, h1⟩
    · obtain ⟨hs1, hs2, hs3, -⟩ := stack_facts (hd b)
      rw [hW.e_sp, hW.e_lo] at hs2; rw [hW.e_sp] at hs3
      refine ⟨by show _ ≤ (Z b).sp.toNat; rw [hZ.sp b]; simp only [osslStackNeed, heapStackNeed, drvStackNeed] at hs2 ⊢; omega,
        by show (Z b).sp.toNat ≤ _; rw [hZ.sp b]; exact hs3, fun x hx => ?_⟩
      have hx2 : stackBelow p.stackLo (Z b).sp x := hx
      have hx' : DrvScratch p1 x := by unfold DrvScratch; rw [hW.e_sp, hW.e_lo, ← hZ.sp b]; exact hx2
      have hpk := hZ.pk b x (Or.inl (hScr b x hx'))
      exact ⟨isRw_of_pv hpk.1 hpk.2 (hs1 x hx').1, (hs1 x hx').2⟩
    · have hx2 : stackBelow p.stackLo (Z b).sp x := hx
      have hx' : DrvScratch p1 x := by unfold DrvScratch; rw [hW.e_sp, hW.e_lo, ← hZ.sp b]; exact hx2
      exact hScr b x hx'
    · intro x hx
      have hdk := ((hd b).2.2.2.2.2.2.1) x hx
      have hT := tabF_of hH (hd b) hW.e_slots
      obtain ⟨-, -, nKI, -, -⟩ := afp_not hH (hd b) hT
      have hm := hZ.mf b x (nKI x (kept_in _ _ (by decide) x hx))
      exact ⟨isReadable_of_pv hm.1 hm.2.1 hdk.1, hm.2.2.trans hdk.2⟩
    · have hc : InRange (v - 8#64) (ctxSize + 8) x := by
        unfold OsslPrefix InRange at hx; unfold InRange; unfold ctxSize; omega
      have hvb := hZ.vblk x hc
      rcases hs with h2 | ⟨-, h3, -⟩
      · rcases hSm0 x h2 with g | g | g
        · exact hvb.1 (let ⟨e, he, hxe⟩ := g.1; ⟨e, List.mem_append_left _ he, hxe⟩)
        · exact hvb.2.1 g.1
        · exact hvb.1 ⟨kb, List.mem_append_right _ (List.mem_singleton.2 rfl), g⟩
      · unfold OsslPrefix InRange at hx; omega
    intro U hXU hpost hek
    let T4 : Bool → State := fun b => blS rB osslFreeAddr (T3 b)
    let blk : BitVec 64 → Prop := InRange (v - 8#64) (ctxSize + 8)
    have hab := fun b => (hpost b).1.1
    have hpcU : ∀ b, (U b).pc = BitVec.ofNat 64 (0x1001000 + 0xbf4) := fun b => by
      rw [(hab b).2.1]; show ((R2 b).write 30#5 rB).read 30#5 = _; rw [rws]
    have csU : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → i ≠ 25#5 →
        (U b).regs.read i = (Z b).regs.read i := fun b i i1 i2 i25 => by
      rw [(hab b).2.2.2.1 i i1 i2]
      show ((R2 b).write 30#5 rB).read i = _
      have n30 : i ≠ 30#5 := fun e => by rw [e] at i2; simp at i2
      have n0 : i ≠ 0#5 := fun e => by rw [e] at i1; simp at i1
      simp only [R2]; rw [rwn _ _ n30, rwn _ _ n0, hR1 b _ i25]
    have nblk : ∀ x, InLive (p1.L ++ [kb]) x → ¬ blk x := fun x hL hb => (hZ.vblk x hb).1 hL
    have inLk : ∀ x, InLive p1.L x → InLive (p1.L ++ [kb]) x := fun x ⟨e, he, hxe⟩ =>
      ⟨e, List.mem_append_left _ he, hxe⟩
    have hspT : ∀ b, (T4 b).sp = p.sp := fun b => hZ.sp b
    have notFp : ∀ b x, InLive L' x → ¬ blk x →
        ¬ HeapCallFp env L' p.stackLo (T4 b) blk x := fun b x hL hb hc => by
      have hl := liveZ b x hL
      rcases hc with ⟨h1, -, -⟩ | h1 | h1 | h1 | h1
      · exact h1 hL
      · exact hl.2.2 (heapStatic_image h1)
      · rw [hspT b] at h1
        have : DrvScratch p1 x := by unfold DrvScratch; rw [hW.e_sp, hW.e_lo]; exact h1
        exact hl.2.1 (hScr b x this)
      · exact hl.2.2 (errno_image h1)
      · exact hb h1
    have callK : ∀ b x, InLive L' x → ¬ blk x →
        (U b).mem.perm x = (Z b).mem.perm x ∧ (U b).mem.vmMeta x = (Z b).mem.vmMeta x ∧
          (U b).mem.read8 x = (Z b).mem.read8 x := fun b x hL hb => (hpost b).1.2.1 x (notFp b x hL hb)
    have pkU : ∀ b x, InLive p1.L x → (U b).mem.perm x = (Z b).mem.perm x ∧ (U b).mem.vmMeta x = (Z b).mem.vmMeta x :=
      fun b x hL => (hpost b).1.2.2.1 x (Or.inr ⟨inL x hL, nblk x (inLk x hL)⟩)
    have rwE : ∀ b, RwN (U b).mem (entOf p p1) 8 := fun b i hi => by
      have hin := ht.ent i (by omega)
      rw [← entOf_off.entI' p p1 i] at hin
      have hL := (entP _ hin).1
      exact isRw_of_pv (pkU b _ hL).1 (pkU b _ hL).2 (liveZ b _ (inL _ hL)).1
    have x23U : ∀ b, (U b).regs.read 23#5 = entOf p p1 := fun b => by
      rw [csU b 23#5 (by decide) (by decide) (by decide)]; exact hZ.x23 b
    -- str xzr, [x23]
    refine xstepStr htl 0xbf4 .X64 .xzr (.Offset (.gpr 23#5) 0#64) (entOf p p1) (fun _ => 0#64) rfl
      (by decide) (by decide) (by decide) hXU hpcU
      (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
      (fun b => by
        simp only [evalAddrMode, CpuState.readReg64, show ((23#5 : BitVec 5) == 31#5) = false from rfl,
          Bool.false_eq_true, if_false]
        show ((U b).regs.read 23#5 + _, _) = _
        rw [x23U b, BitVec.add_zero])
      rwE (fun b => rfl) ?_
    have hA := xi_store64 hXU (entOf p p1) (fun _ => 0#64) (BitVec.ofNat 64 (0x1001000 + 0xbf4) + 4#64)
      (fun b => storeOk_of_off (rwE b) (fun i hi => by
        have hin := ht.ent i (by omega)
        rw [← entOf_off.entI' p p1 i] at hin
        exact (entP _ hin).2.2)) (Or.inl rfl)
    let F : Bool → State := fun b => { U b with mem := (U b).mem.write64 (entOf p p1) 0#64, pc := BitVec.ofNat 64 (0x1001000 + 0xbf4) + 4#64 }
    show TReach k (fun b => TokStop (s b)) F Q
    have wpv : ∀ b x, (F b).mem.perm x = (U b).mem.perm x ∧ (F b).mem.vmMeta x = (U b).mem.vmMeta x :=
      fun b x => write64_pv 0#64 (rwE b) x
    have wrd : ∀ b x, ¬ InRange (entOf p p1) 16 x → (F b).mem.read8 x = (U b).mem.read8 x :=
      fun b x hx => read8_write64_off _ _ _ _ (entOf_off ht hx)
    have kK : ∀ b x, InRange kb.1 kb.2 x →
        (F b).mem.perm x = (Z b).mem.perm x ∧ (F b).mem.vmMeta x = (Z b).mem.vmMeta x ∧
          (F b).mem.read8 x = (Z b).mem.read8 x := fun b x hx => by
      have hkL : InLive (p1.L ++ [kb]) x := ⟨kb, List.mem_append_right _ (List.mem_singleton.2 rfl), hx⟩
      have hc := callK b x (inK x hx) (nblk x hkL)
      have hne : ¬ InRange (entOf p p1) 16 x := fun h => (kfr.2.2.2.2 x hx).2.1 (entP x h).1
      exact ⟨(wpv b x).1.trans hc.1, (wpv b x).2.trans hc.2.1, (wrd b x hne).trans hc.2.2⟩
    have hfs : ∀ b, (U b).os.fs = (Z b).os.fs := fun b => (hpost b).1.2.2.2.2.1
    refine h F false v N N Q2 (b1 + mallocPhysCost (ctxSize + 8)) (n1 + mapCountCost (ctxSize + 8))
      (t1 + mapByteCost (ctxSize + 8)) {
        xi := xi_mono hA ⟨fun i h => h, fun i h => h, fun i h => h, fun h => h, fun x hx => by
          obtain ⟨hs, hnb⟩ := hx
          rcases hs with h0 | hc
          · exact Or.inl h0
          · exact absurd (ctxIn x hc) hnb⟩
        pc := fun _ => rfl
        sp := fun b => (hab b).2.2.1.trans (hZ.sp b)
        x23 := x23U
        x24 := fun b => by rw [csU b 24#5 (by decide) (by decide) (by decide)]; exact hZ.x24 b
        x25 := fun b => by
          show (U b).regs.read 25#5 = _
          rw [(hab b).2.2.2.1 25#5 (by decide) (by decide)]
          show ((R2 b).write 30#5 rB).read 25#5 = _
          simp only [R2, R1]; rw [rwn _ _ (by decide), rwn _ _ (by decide), rws]
        keep := fun b i i1 i2 a23 a24 a25 => by
          show (U b).regs.read i = _
          rw [csU b i i1 i2 a25]; exact hZ.keep b i i1 i2 a23 a24
        inv := fun b => by
          have h0 := (hpost b).2
          have e1 : L' = (p1.L ++ [kb]) ++ [ctxB v] ++ N := by simp only [L', List.append_assoc]
          rw [e1, eraseIdx_mid] at h0
          refine hH.frame env _ _ _ _ _ (U b) (F b) h0
            ⟨wpv b, fun x hx _ _ => wrd b x (fun hr => hx ?_), rfl, rfl, rfl, rfl⟩
          obtain ⟨e', he', hxe⟩ := (entP x hr).1
          exact ⟨e', List.mem_append_left _ (List.mem_append_left _ he'), hxe⟩
        xmem := fun e => by simp
        npos := hZ.npos
        cbN := fun h => absurd h Bool.false_ne_true
        einv := fun b => by
          refine hE.frame env _ _ (Z b) (F b) (hZ.einv b) ⟨fun x hx => ?_, (hek b).1.1⟩
          have hne : ¬ InRange (entOf p p1) 16 x := fun hr => by
            rcases hx with hs | ⟨e, he, hxe⟩
            · exact (entP x hr).2.2 (errStatic_image hs)
            · rcases List.mem_append.1 he with he | he
              · exact (entP x hr).2.1 ⟨e, he, hxe⟩
              · exact pwT e he x hxe (entP x hr).1
          have hu : (U b).mem.perm x = (Z b).mem.perm x ∧ (U b).mem.vmMeta x = (Z b).mem.vmMeta x ∧
              (U b).mem.read8 x = (Z b).mem.read8 x := by
            rcases hx with hs | ⟨e, he, hxe⟩
            · have hi := errStatic_image hs
              refine (hpost b).1.2.1 x fun hc => ?_
              rcases hc with ⟨-, -, h3⟩ | h1 | h1 | h1 | h1
              · exact h3 hi
              · exact (errS_not hs).1 h1
              · rw [hspT b] at h1
                have : DrvScratch p1 x := by unfold DrvScratch; rw [hW.e_sp, hW.e_lo]; exact h1
                exact env.others_offImage x (hScr b x this) hi
              · exact (errS_not hs).2 h1
              · exact (hZ.vblk x h1).2.2 hi
            · rcases List.mem_append.1 he with he | he
              · have hL : InLive p1.L x := ⟨e, (hd false).2.2.2.2.1.2.2.1 e he, hxe⟩
                exact callK b x (inL x hL) (nblk x (inLk x hL))
              · exact callK b x (inN e he x hxe) (pwN e he x hxe)
          exact ⟨(wpv b x).1.trans hu.1, (wpv b x).2.trans hu.2.1, (wrd b x hne).trans hu.2.2⟩
        nO := hZ.nO
        cphys := by have := hZ.cphys; simp only [Bool.false_eq_true, if_false]; omega
        ccount := by have := hZ.ccount; simp only [Bool.false_eq_true, if_false]; omega
        cbytes := by have := hZ.cbytes; simp only [Bool.false_eq_true, if_false]; omega
        kfresh := fun b => by
          obtain ⟨f1, f2, f3, f4, f5⟩ := hZ.kfresh b
          refine ⟨f1, f2, f3, f4, fun x hx => ⟨?_, (f5 x hx).2⟩⟩
          have hk := kK b x hx
          exact isRw_of_pv hk.1 hk.2.1 (f5 x hx).1
        kpre := fun b => by
          rw [← hZ.kpre b]
          exact readLe_congr fun i hi => (kK b _ (show InRange (u - 8#64) (max K 1 + 8) _ from
            inRange_off _ _ _ (by omega) (by have := kfr.2.2.2.1; omega))).2.2
        klen := hZ.klen
        okspec := hZ.okspec
        ctx := fun b h => absurd h Bool.false_ne_true
        e0 := fun b h => absurd h Bool.false_ne_true
        e8 := fun b => by
          rw [if_neg hk0]
          have e := entOf_off.entI' p p1 8
          have hy := hZ.e8 b
          rw [← e] at hy ⊢
          have hin := entP _ (ht.ent 8 (by omega))
          rw [← e] at hin
          have hc := callK b _ (inL _ hin.1) (nblk _ (inLk _ hin.1))
          rw [← hy, ← hc.2.2]
          exact read8_write64_off _ _ _ _ (by unfold Off; have := (entOf p p1).isLt; simp; omega)
        mf := fun b x hx => by
          have hz := hZ.mf b x hx
          have hne : ¬ InRange (entOf p p1) 16 x := fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
          have hu : (U b).mem.perm x = (Z b).mem.perm x ∧ (U b).mem.vmMeta x = (Z b).mem.vmMeta x ∧
              (U b).mem.read8 x = (Z b).mem.read8 x := (hpost b).1.2.1 x (fun hc => by
            rcases hc with ⟨h1, h2, h3⟩ | h1 | h1 | h1 | h1
            · exact hx (Or.inl ⟨fun h => h1 (inL x h), h2, h3⟩)
            · exact hx (Or.inr (Or.inl h1))
            · refine hx (Or.inr (Or.inr (Or.inl ?_)))
              rw [hspT b] at h1
              unfold DrvScratch; rw [hW.e_sp, hW.e_lo]; exact h1
            · exact hx (Or.inr (Or.inr (Or.inr (Or.inl h1))))
            · have hv := hZ.vblk x h1
              exact hx (Or.inl ⟨fun h => hv.1 (inLk x h), hv.2.1, hv.2.2⟩))
          exact ⟨(wpv b x).1.trans (hu.1.trans hz.1), (wpv b x).2.trans (hu.2.1.trans hz.2.1),
            (wrd b x hne).trans (hu.2.2.trans hz.2.2)⟩
        pk := fun b x hx => by
          have hz := hZ.pk b x hx
          have hu : (U b).mem.perm x = (Z b).mem.perm x ∧ (U b).mem.vmMeta x = (Z b).mem.vmMeta x := by
            rcases hx with h1 | h1 | h1
            · exact (hpost b).1.2.2.1 x (Or.inl h1)
            · exact (hek b).1.2.1 x h1
            · exact pkU b x h1
          exact ⟨(wpv b x).1.trans (hu.1.trans hz.1), (wpv b x).2.trans (hu.2.trans hz.2)⟩
        tp := fun b => (hek b).1.1.trans (hZ.tp b)
        stdin := fun b => (congrArg (fun f => f.stdin) (hfs b)).trans (hZ.stdin b)
        entries := fun b => (congrArg (fun f => f.entries) (hfs b)).trans (hZ.entries b)
        fds := fun b fd hfd => (congrArg (fun f => f.fds fd) (hfs b)).trans (hZ.fds b fd hfd)
        fd0 := fun b => by
          obtain ⟨e, h1, h2⟩ := hZ.fd0 b
          exact ⟨e, h1, (congrArg (fun f => f.fds 0#64) (hfs b)).trans h2⟩
        osk := fun b => by
          obtain ⟨-, -, -, o1, -, o2, o3, o4, o5, o6⟩ := (hpost b).1
          obtain ⟨k1, k2, k3, k4, k5, k6⟩ := hZ.osk b
          exact ⟨o1.trans k1, o2.trans k2, o3.trans k3, o4.trans k4, o5.trans k5, o6.trans k6⟩ }
  · -- success: at 0x1001bf8
    refine h _ true v ([ctxB v] ++ N) N Q2 b1 n1 t1 {
      xi := xi_mono h2 ⟨fun i h => h, fun i h => h, fun i h => h, fun h => h, fun x hx => by
        rcases hx with h | h
        · exact Or.inl h
        · exact Or.inr ⟨rfl, h⟩⟩
      pc := fun _ => rfl
      sp := fun b => hZ.sp b
      x23 := fun b => by show (R1 b).read 23#5 = _; simp only [R1]; rw [rwn _ _ (by decide)]; exact hZ.x23 b
      x24 := fun b => by show (R1 b).read 24#5 = _; simp only [R1]; rw [rwn _ _ (by decide)]; exact hZ.x24 b
      x25 := fun b => by show (R1 b).read 25#5 = _; simp only [R1]; rw [rws]; rfl
      keep := fun b i i1 i2 a23 a24 a25 => by
        show (R1 b).read i = _; simp only [R1]; rw [rwn _ _ a25]; exact hZ.keep b i i1 i2 a23 a24
      inv := fun b => hH.frame env _ _ _ _ _ (Z b) _ (hZ.inv b)
        ⟨fun x => ⟨rfl, rfl⟩, fun x _ _ _ => rfl, rfl, rfl, rfl, rfl⟩
      xmem := fun e => by simp only [List.mem_append, List.mem_singleton, true_and]; exact Or.comm
      npos := hZ.npos
      cbN := fun _ => hZ.cbN
      einv := fun b => hE.frame env _ _ (Z b) _ (hZ.einv b) ⟨fun x _ => ⟨rfl, rfl, rfl⟩, rfl⟩
      nO := hZ.nO
      cphys := by have := hZ.cphys; simp only [if_true]; omega
      ccount := by have := hZ.ccount; simp only [if_true]; omega
      cbytes := by have := hZ.cbytes; simp only [if_true]; omega
      kfresh := hZ.kfresh
      kpre := hZ.kpre
      klen := hZ.klen
      okspec := hZ.okspec
      ctx := fun b _ => ⟨hZ.vnz, hZ.vpre b, hC.frame env v _ (Z b) _ (hZ.ctx b rfl)
        fun x _ => ⟨rfl, rfl, rfl⟩⟩
      e0 := fun b _ => hZ.e0 b
      e8 := fun b => by rw [if_neg hk0]; exact hZ.e8 b
      mf := hZ.mf
      pk := hZ.pk
      tp := hZ.tp
      stdin := hZ.stdin
      entries := hZ.entries
      fds := hZ.fds
      fd0 := hZ.fd0
      osk := hZ.osk }

/-- `0x1001b90`-`0x1001bf8` of `init:`/`initd:`, from `CxB` to `FAt`: `b.ne`, then `cx_init1` or
`cx_init2`, then `cx_join`. -/
theorem cx_branch {k : State → State} {Q : (Bool → State) → Prop}
    (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    (hO : OsslOk (kernelProgram k) H) (hC : CtxOk (kernelProgram k) H E C)
    {s : Bool → State} {kind : Nat} {a : Aead} {K T : Nat} {dir : Bool} {W : Bool → State}
    {p1 : DrvArgs} (hW : SAt H E C env p s W kind a K T dir p1) {u v : BitVec 64} {Z : Bool → State}
    (hZ : CxB H E env p s W Z kind a K T p1 u v) (hk0 : kind ≠ 0)
    (hsp : ∀ b, StdinPos p (s b)) (h29 : ∀ b, (s b).regs.read 29#5 = p.sp + 0xa0#64)
    (h : ∀ (Z' : Bool → State) (ok : Bool) (q : BitVec 64) (X N : Live) (Q2 : List (BitVec 32))
      (b2 n2 t2 : Nat), FAt H E C env p s W Z' kind a K T p1 u ok q X N Q2 b2 n2 t2 →
      TReach k (fun b => TokStop (s b)) Z' Q) :
    TReach k (fun b => TokStop (s b)) Z Q := by
  have hk12 : kind = 1 ∨ kind = 2 := by have := hW.kle2; omega
  rcases hk12 with hk | hk
  · exact cx_init1 hH hE hC hW hZ hk hsp fun Z' ok N Q2 b1 n1 t1 hI => cx_join hH hE hO hC hW hI hk0 h
  · exact cx_init2 hH hE hC hW hZ hk hsp h29 fun Z' ok N Q2 b1 n1 t1 hI => cx_join hH hE hO hC hW hI hk0 h

/-- `0x1001b70`-`0x1001bf8` (`init:`, `initd:`), from `CAt` to `FAt`, given `main`'s frame pointer. -/
theorem cx_newK_path' {k : State → State} {Q : (Bool → State) → Prop}
    (hH : HeapOk_v2 (kernelProgram k) H) (hE : ErrOk (kernelProgram k) H E)
    (hO : OsslOk (kernelProgram k) H) (hC : CtxOk (kernelProgram k) H E C)
    {s : Bool → State} {kind : Nat} {a : Aead} {K T : Nat} {dir : Bool} {W : Bool → State}
    {p1 : DrvArgs} (hW : SAt H E C env p s W kind a K T dir p1) {u : BitVec 64} {Y : Bool → State}
    (hY : CAt H E env p s W Y K p1 u kind) (hk0 : kind ≠ 0)
    (hsp : ∀ b, StdinPos p (s b)) (h29 : ∀ b, (s b).regs.read 29#5 = p.sp + 0xa0#64)
    (hpc : ∀ b, (Y b).pc = 0x1001b70#64)
    (h : ∀ (Z' : Bool → State) (ok : Bool) (q : BitVec 64) (X N : Live) (Q2 : List (BitVec 32))
      (b2 n2 t2 : Nat), FAt H E C env p s W Z' kind a K T p1 u ok q X N Q2 b2 n2 t2 →
      TReach k (fun b => TokStop (s b)) Z' Q) :
    TReach k (fun b => TokStop (s b)) Y Q := by
  have htl := tokLike_tokStop s
  let S := addMem (drvSec p false) (InRange u K)
  have pub : ∀ (R : Bool → RegFile), (∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (R false).read i = (R true).read i) →
      ∀ i : BitVec 5, ¬ S.regs i → (R false).read i = (R true).read i :=
    fun R hR i hi => hR i (by simpa [S, addMem, drvSec] using hi)
  have pY : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (Y false).regs.read i = (Y true).regs.read i :=
    fun i hi => hY.xi.low.1 i (by simpa [addMem, drvSec] using hi)
  have hd := hW.dm
  have ht := tabF_of hH (hd false) hW.e_slots
  obtain ⟨hku, hu48, hKm, huK, hkb⟩ := cat_key hH hW hY
  have hOL : ∀ e ∈ p1.O, e ∈ p1.L := fun e he => (hd false).2.2.2.2.1.2.2.1 e he
  obtain ⟨-, -, -, hal0⟩ := stack_facts (hd false)
  rw [hW.e_sp] at hal0
  have hk12 : kind = 1 ∨ kind = 2 := by have := hW.kle2; omega
  let kb : BitVec 64 × Nat := (u - 8#64, max K 1 + 8)
  -- mov w0, #0x240
  let R1 : Bool → RegFile := fun b => (Y b).regs.write 0#5 (BitVec.ofNat 64 ctxSize)
  have pR1 := pubw_any (R := fun b => (Y b).regs) pY 0#5 (BitVec.ofNat 64 ctxSize)
  refine xstepR' htl 0xb70 (.moveWide .W32 .MOVZ (.gpr 0#5) 0x240#16 0) R1
    (BitVec.ofNat 64 (0x1001000 + (0xb70 + 4))) rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (by decide) hY.xi (fun b => hpc b)
    (fun b => by rw [exec_movz32 _ _ _ rfl, hpc b]; rfl) (pub R1 pR1) ?_
  intro h1
  -- bl xalloc
  let rX : BitVec 64 := BitVec.ofNat 64 (0x1001000 + 0xb74 + 4)
  refine bl_step htl 0xb74 0x1d34#64 0x10038a8#64 rfl (by decide) (by decide) (by decide) (by decide)
    h1.good (fun _ => rfl) ?_
  let Y1 : Bool → State := fun b => { Y b with regs := R1 b, pc := BitVec.ofNat 64 (0x1001000 + (0xb70 + 4)) }
  have hX1 : XI S (fun b => blS rX 0x10038a8#64 (Y1 b)) :=
    xi_regs' h1 (fun b => (R1 b).write 30#5 rX) 0x10038a8#64 (fun i hi => by
      simp only [rd_write]; split
      · rfl
      · exact pR1 i (by simpa [S, addMem, drvSec] using hi))
  have hst := fun b => cat_stack hH hW hY b
  have hsecS : ∀ x, S.mem x → InLive (p1.L ++ [kb]) x ∨ env.others x := fun x hx => by
    rcases cat_sec hH hW hY hx with h1 | h1 | h1
    · obtain ⟨e, he, hxe⟩ := h1.1
      exact Or.inl ⟨e, List.mem_append_left _ he, hxe⟩
    · exact Or.inr h1.1
    · exact Or.inl ⟨_, List.mem_append_right _ (List.mem_singleton.2 rfl), h1⟩
  refine cx_xalloc hH hO htl env (p1.L ++ [kb]) p1.R
    (p1.b - mallocPhysCost (max K 1 + 8)) (p1.n - mapCountCost (max K 1 + 8))
    (p1.t - mapByteCost (max K 1 + 8))
    p.stackLo p.sp rX hX1 (afterClosed_addMem (afterClosed_drvSec p) _) (fun _ => rfl)
    (fun b => hY.sp b)
    (fun b => by show ((R1 b).write 30#5 rX).read 0#5 = _; rw [rwn _ _ (by decide), rws])
    (fun b => rws _ _ _) hal0
    (by have := (hst false).1.1; rw [hY.sp false] at this; simp only [ctxStackNeed, osslStackNeed, heapStackNeed] at this ⊢; omega)
    (by have := (hst false).1.2.1; rw [hY.sp false] at this; exact this)
    (fun b a ha => by
      have ha' : stackBelow p.stackLo (Y b).sp a := by rw [hY.sp b]; exact ha
      exact ⟨((hst b).1.2.2 a ha').1, ((hst b).1.2.2 a ha').2, (hst b).2 a ha'⟩)
    (fun a ha => Or.inl (Or.inr ha))
    (fun b => hH.frame env _ _ _ _ _ (Y b) _ (hY.inv b) ⟨fun x => ⟨rfl, rfl⟩, fun x _ _ _ => rfl, rfl, rfl, rfl, rfl⟩)
    hsecS (fun b => cat_hooks hH hW hY b)
    (fun a ha hs => by
      rcases cat_sec hH hW hY hs with h1 | h1 | h1
      · exact h1.2.2.2 (hooks_image ha)
      · exact env.others_offImage a h1.1 (hooks_image ha)
      · exact (hkb false a h1).2.2.2 (hooks_image ha))
    ⟨hW.r_R.2.2, by have := hW.r_phys; omega, by have := hW.r_count; omega, by have := hW.r_bytes; omega⟩ ?_
  intro U hXU hpost hek hx0
  let T1 : Bool → State := fun b => blS rX 0x10038a8#64 (Y1 b)
  let v := (U false).regs.read 0#5
  have hv : ∀ b, (U b).regs.read 0#5 = v := fun b => by cases b; rfl; exact hx0.symm
  have hab := fun b => (hpost b).1.1
  have hpcU : ∀ b, (U b).pc = BitVec.ofNat 64 (0x1001000 + 0xb78) := fun b => by
    rw [(hab b).2.1]; show ((R1 b).write 30#5 rX).read 30#5 = _; rw [rws]
  have hspU : ∀ b, (U b).sp = p.sp := fun b => (hab b).2.2.1.trans (hY.sp b)
  have csU : ∀ b (i : BitVec 5), 19 ≤ i.toNat → i.toNat ≤ 29 → (U b).regs.read i = (Y b).regs.read i :=
    fun b i i1 i2 => by
      rw [(hab b).2.2.2.1 i i1 i2]
      show ((R1 b).write 30#5 rX).read i = _
      have n30 : i ≠ 30#5 := fun e => by rw [e] at i2; simp at i2
      have n0 : i ≠ 0#5 := fun e => by rw [e] at i1; simp at i1
      simp only [R1]; rw [rwn _ _ n30, rwn _ _ n0]
  have pU : ∀ i : BitVec 5, ¬ i.toNat ≤ 18 → (U false).regs.read i = (U true).regs.read i :=
    fun i hi => hXU.low.1 i (by simpa [S, addMem, drvSec] using hi)
  -- cmp w19, #1
  have x19U : ∀ b, (U b).regs.read 19#5 = BitVec.ofNat 64 kind := fun b => by
    rw [csU b 19#5 (by decide) (by decide), hY.keep b 19#5 (by decide) (by decide) (by decide) (by decide)]
    exact hW.x19 b
  let fl : PState := (AddWithCarry32 ((BitVec.ofNat 64 kind).setWidth 32) (~~~((1#12 : BitVec 12).setWidth 32)) true).2
  have hcnd : ConditionHolds .NE fl = decide (kind ≠ 1) := by
    rcases hk12 with e | e <;> subst e <;> decide
  refine xstepR htl 0xb78 (.addSubImm .W32 .SUBS .xzr (.gpr 19#5) 1#12 false) (fun b => (U b).regs)
    p.sp (BitVec.ofNat 64 (0x1001000 + (0xb78 + 4))) (fun _ => fl) rfl (by decide) (by decide)
    (by simp) rfl (fun _ _ => rfl) (by decide) hXU hpcU
    (fun b => by rw [exec_cmp32 _ _ _ rfl, x19U b, hpcU b, pc_add4 _ 0xb78 rfl, ← hspU b])
    (pub (fun b => (U b).regs) pU) (fun _ => rfl) ?_
  intro hA1
  -- mov x1, x27; mov x2, x24; mov x3, x28; mov x4, x26
  have r27 : ∀ b, (U b).regs.read 27#5 = aeadAddr a := fun b => by
    rw [csU b 27#5 (by decide) (by decide), hY.keep b 27#5 (by decide) (by decide) (by decide) (by decide)]
    exact hW.x27 b
  have r24 : ∀ b, (U b).regs.read 24#5 = u := fun b => by
    rw [csU b 24#5 (by decide) (by decide)]; exact hY.x24 b
  have r28 : ∀ b, (U b).regs.read 28#5 = BitVec.ofNat 64 K := fun b => by
    rw [csU b 28#5 (by decide) (by decide), hY.keep b 28#5 (by decide) (by decide) (by decide) (by decide)]
    exact hW.x28 b
  have r26 : ∀ b, (U b).regs.read 26#5 = BitVec.ofNat 64 T := fun b => by
    rw [csU b 26#5 (by decide) (by decide), hY.keep b 26#5 (by decide) (by decide) (by decide) (by decide)]
    exact hW.x26 b
  let R2 : Bool → RegFile := fun b => (U b).regs.write 1#5 (aeadAddr a)
  have pR2 := pubw_any (R := fun b => (U b).regs) pU 1#5 (aeadAddr a)
  refine xstepR' htl 0xb7c (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 27#5) .LSL 0) R2
    (BitVec.ofNat 64 (0x1001000 + (0xb7c + 4))) rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (by decide) hA1 (fun _ => rfl)
    (fun b => by
      rw [exec_movx _ _ _ rfl rfl, pc_add4 _ 0xb7c rfl]
      have e : (U b).regs.read 27#5 = aeadAddr a := r27 b
      dsimp only; rw [e]) (pub R2 pR2) ?_
  intro h2
  let R3 : Bool → RegFile := fun b => (R2 b).write 2#5 u
  have pR3 := pubw_any (R := R2) pR2 2#5 u
  refine xstepR' htl 0xb80 (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 24#5) .LSL 0) R3
    (BitVec.ofNat 64 (0x1001000 + (0xb80 + 4))) rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (by decide) h2 (fun _ => rfl)
    (fun b => by
      rw [exec_movx _ _ _ rfl rfl, pc_add4 _ 0xb80 rfl]
      have e : (R2 b).read 24#5 = u := by simp only [R2]; rw [rwn _ _ (by decide)]; exact r24 b
      dsimp only; rw [e]) (pub R3 pR3) ?_
  intro h3
  let R4 : Bool → RegFile := fun b => (R3 b).write 3#5 (BitVec.ofNat 64 K)
  have pR4 := pubw_any (R := R3) pR3 3#5 (BitVec.ofNat 64 K)
  refine xstepR' htl 0xb84 (.logicalShift .W64 .ORR (.gpr 3#5) .xzr (.gpr 28#5) .LSL 0) R4
    (BitVec.ofNat 64 (0x1001000 + (0xb84 + 4))) rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (by decide) h3 (fun _ => rfl)
    (fun b => by
      rw [exec_movx _ _ _ rfl rfl, pc_add4 _ 0xb84 rfl]
      have e : (R3 b).read 28#5 = BitVec.ofNat 64 K := by
        simp only [R3, R2]; rw [rwn _ _ (by decide), rwn _ _ (by decide)]; exact r28 b
      dsimp only; rw [e]) (pub R4 pR4) ?_
  intro h4
  let R5 : Bool → RegFile := fun b => (R4 b).write 4#5 (BitVec.ofNat 64 T)
  have pR5 := pubw_any (R := R4) pR4 4#5 (BitVec.ofNat 64 T)
  refine xstepR' htl 0xb88 (.logicalShift .W64 .ORR (.gpr 4#5) .xzr (.gpr 26#5) .LSL 0) R5
    (BitVec.ofNat 64 (0x1001000 + (0xb88 + 4))) rfl (by decide) (by decide) (by simp) rfl
    (fun _ _ => rfl) (by decide) h4 (fun _ => rfl)
    (fun b => by
      rw [exec_movx _ _ _ rfl rfl, pc_add4 _ 0xb88 rfl]
      have e : (R4 b).read 26#5 = BitVec.ofNat 64 T := by
        simp only [R4, R3, R2]; rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]
        exact r26 b
      dsimp only; rw [e]) (pub R5 pR5) ?_
  intro h5
  -- str x0, [x23]
  have x23U : ∀ b, (U b).regs.read 23#5 = entOf p p1 := fun b => by
    rw [csU b 23#5 (by decide) (by decide)]; exact hY.x23 b
  have hlY := fun b => hH.live env _ _ _ _ _ (Y b) (hY.inv b)
  have entL : ∀ i, i < 16 → InLive p1.L (entOf p p1 + BitVec.ofNat 64 i) := fun i hi => by
    rw [entOf_off.entI' p p1 i]; exact ⟨_, ht.tabL, ht.entT _ (ht.ent i hi)⟩
  have entF : ∀ b x, InLive p1.L x → IsRw (Y b).mem x ∧ ¬ env.others x ∧ ¬ InImage x :=
    fun b x ⟨e, he, hxe⟩ => ((hlY b).2 e (List.mem_append_left _ he)).2 x hxe
  have inLp : ∀ x, InLive p1.L x → InLive (p1.L ++ [kb]) x := fun x ⟨e, he, hxe⟩ =>
    ⟨e, List.mem_append_left _ he, hxe⟩
  have pkU : ∀ b x, env.others x ∨ (InLive (p1.L ++ [kb]) x ∧ ¬ False) →
      (U b).mem.perm x = (Y b).mem.perm x ∧ (U b).mem.vmMeta x = (Y b).mem.vmMeta x :=
    fun b x hx => (hpost b).1.2.2.1 x hx
  have rwE : ∀ b, RwN (U b).mem (entOf p p1) 8 := fun b i hi => by
    have hL := entL i (by omega)
    have := pkU b _ (Or.inr ⟨inLp _ hL, id⟩)
    exact isRw_of_pv this.1 this.2 (entF b _ hL).1
  refine xstepStr htl 0xb8c .X64 (.gpr 0#5) (.Offset (.gpr 23#5) 0#64) (entOf p p1) (fun _ => v) rfl
    (by decide) (by decide) (by decide) h5 (fun _ => rfl)
    (fun b => by simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg])
    (fun b => by
      simp only [evalAddrMode, CpuState.readReg64, show ((23#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      show ((R5 b).read 23#5 + _, _) = _
      simp only [R5, R4, R3, R2]
      rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), x23U b,
        BitVec.add_zero])
    rwE
    (fun b => by
      simp only [CpuState.readReg64, show ((0#5 : BitVec 5) == 31#5) = false from rfl,
        Bool.false_eq_true, if_false]
      show (R5 b).read 0#5 = v
      simp only [R5, R4, R3, R2]
      rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]
      exact hv b) ?_
  have hA6 := xi_store64 h5 (entOf p p1) (fun _ => v) (BitVec.ofNat 64 (0x1001000 + 0xb8c) + 4#64)
    (fun b => storeOk_of_off (rwE b) (fun i hi => (entF false _ (entL i (by omega))).2.2)) (Or.inl rfl)
  let Zf : Bool → State := fun b => { U b with regs := R5 b, sp := p.sp, pc := 0x1001b90#64, pstate := fl, mem := (U b).mem.write64 (entOf p p1) v }
  show TReach k (fun b => TokStop (s b)) Zf Q
  refine cx_branch hH hE hO hC hW (v := v) (Z := Zf) ?_ hk0 hsp h29 h
  have hv0 : ∀ b, (U b).regs.read 0 = v := hv
  have wpv : ∀ b x, (Zf b).mem.perm x = (U b).mem.perm x ∧ (Zf b).mem.vmMeta x = (U b).mem.vmMeta x :=
    fun b x => write64_pv v (rwE b) x
  have wrd : ∀ b x, ¬ InRange (entOf p p1) 16 x → (Zf b).mem.read8 x = (U b).mem.read8 x :=
    fun b x hx => read8_write64_off _ _ _ _ (entOf_off ht hx)
  obtain ⟨-, -, -, -, dB, -⟩ := hd false
  have hlW := hH.live env p1.L p1.R p1.b p1.n p1.t (W false) (hd false).2.2.1
  have entP : ∀ x, InRange (entOf p p1) 16 x → InLive p1.L x ∧ ¬ InLive p1.O x ∧ ¬ InImage x :=
    fun x hx => ⟨⟨_, ht.tabL, ht.entT _ hx⟩, notInO dB hlW.1 ht.tabL ht.tabO (ht.entT _ hx),
      (entF false x ⟨_, ht.tabL, ht.entT _ hx⟩).2.2⟩
  have liveP : ∀ b x, InLive (p1.L ++ [kb]) x → IsRw (Y b).mem x ∧ ¬ env.others x ∧ ¬ InImage x :=
    fun b x ⟨e, he, hxe⟩ => ((hlY b).2 e he).2 x hxe
  have notFp : ∀ b x, InLive (p1.L ++ [kb]) x →
      ¬ HeapCallFp env (p1.L ++ [kb]) p.stackLo (T1 b) (fun _ => False) x := fun b x hL hc => by
    have hl := liveP b x hL
    rcases hc with ⟨h1, -, -⟩ | h1 | h1 | h1 | h1
    · exact h1 hL
    · exact hl.2.2 (heapStatic_image h1)
    · exact hl.2.1 ((hst b).2 x h1)
    · exact hl.2.2 (errno_image h1)
    · exact h1
  have callK : ∀ b x, InLive (p1.L ++ [kb]) x →
      (U b).mem.perm x = (Y b).mem.perm x ∧ (U b).mem.vmMeta x = (Y b).mem.vmMeta x ∧
        (U b).mem.read8 x = (Y b).mem.read8 x := fun b x hL => (hpost b).1.2.1 x (notFp b x hL)
  have kbL : ∀ x, InRange (u - 8#64) (max K 1 + 8) x → InLive (p1.L ++ [kb]) x := fun x hx =>
    ⟨_, List.mem_append_right _ (List.mem_singleton.2 rfl), hx⟩
  have keyK : ∀ b x, InRange (u - 8#64) (max K 1 + 8) x →
      (Zf b).mem.perm x = (Y b).mem.perm x ∧ (Zf b).mem.vmMeta x = (Y b).mem.vmMeta x ∧
        (Zf b).mem.read8 x = (Y b).mem.read8 x := fun b x hx => by
    have hk := hkb b x hx
    have hc := callK b x (kbL x hx)
    have hne : ¬ InRange (entOf p p1) 16 x := fun h => hk.2.1 (entP x h).1
    exact ⟨(wpv b x).1.trans hc.1, (wpv b x).2.trans hc.2.1, (wrd b x hne).trans hc.2.2⟩
  have hfs : ∀ b, (U b).os.fs = (Y b).os.fs := fun b => (hpost b).1.2.2.2.2.1
  have vfr : ∀ b, FreshBlock env.others (p1.L ++ [kb]) (U b).mem (v - 8#64) (ctxSize + 8) := fun b => by
    have := (hpost b).2.1; rw [hv0 b] at this; exact this
  have vE : ∀ b x, InRange (v - 8#64) (ctxSize + 8) x → ¬ InRange (entOf p p1) 16 x := fun b x hx h =>
    ((vfr b).2.2.2.2 x hx).2.1 (inLp x (entP x h).1)
  exact {
    xi := hA6
    pc := fun _ => rfl
    sp := fun _ => rfl
    x0 := fun b => by
      show (R5 b).read 0#5 = v
      simp only [R5, R4, R3, R2]
      rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]
      exact hv b
    x1 := fun b => by
      show (R5 b).read 1#5 = _
      simp only [R5, R4, R3, R2]
      rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rws]
    x2 := fun b => by
      show (R5 b).read 2#5 = _
      simp only [R5, R4, R3]
      rw [rwn _ _ (by decide), rwn _ _ (by decide), rws]
    x3 := fun b => by
      show (R5 b).read 3#5 = _
      simp only [R5, R4]
      rw [rwn _ _ (by decide), rws]
    x4 := fun b => by
      show (R5 b).read 4#5 = _
      simp only [R5]; rw [rws]
    x23 := fun b => by
      show (R5 b).read 23#5 = _
      simp only [R5, R4, R3, R2]
      rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]
      exact x23U b
    x24 := fun b => by
      show (R5 b).read 24#5 = _
      simp only [R5, R4, R3, R2]
      rw [rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide), rwn _ _ (by decide)]
      exact r24 b
    keep := fun b i i1 i2 a23 a24 => by
      show (R5 b).read i = _
      have n4 : i ≠ 4#5 := fun e => by rw [e] at i1; simp at i1
      have n3 : i ≠ 3#5 := fun e => by rw [e] at i1; simp at i1
      have n2 : i ≠ 2#5 := fun e => by rw [e] at i1; simp at i1
      have n1 : i ≠ 1#5 := fun e => by rw [e] at i1; simp at i1
      simp only [R5, R4, R3, R2]
      rw [rwn _ _ n4, rwn _ _ n3, rwn _ _ n2, rwn _ _ n1, csU b i i1 i2]
      exact hY.keep b i i1 i2 a23 a24
    cnd := fun _ => hcnd
    inv := fun b => by
      have h0 := (hpost b).2.2.2
      rw [hv0 b] at h0
      refine hH.frame env _ _ _ _ _ (U b) (Zf b) h0
        ⟨wpv b, fun x hx _ _ => wrd b x (fun hr => hx ?_), rfl, rfl, rfl, rfl⟩
      obtain ⟨e', he', hxe⟩ := (entP x hr).1
      exact ⟨e', List.mem_append_left _ (List.mem_append_left _ he'), hxe⟩
    einv := fun b => by
      refine hE.frame env _ _ (Y b) (Zf b) (hY.einv b) ⟨fun x hx => ?_, (hek b).1.1⟩
      have hne : ¬ InRange (entOf p p1) 16 x := fun hr => by
        rcases hx with hs | hO'
        · exact (entP x hr).2.2 (errStatic_image hs)
        · exact (entP x hr).2.1 hO'
      have hu : (U b).mem.perm x = (Y b).mem.perm x ∧ (U b).mem.vmMeta x = (Y b).mem.vmMeta x ∧
          (U b).mem.read8 x = (Y b).mem.read8 x := by
        rcases hx with hs | ⟨e, he, hxe⟩
        · have hi := errStatic_image hs
          refine (hpost b).1.2.1 x fun hc => ?_
          rcases hc with ⟨-, -, h3⟩ | h1 | h1 | h1 | h1
          · exact h3 hi
          · exact (errS_not hs).1 h1
          · exact env.others_offImage x ((hst b).2 x h1) hi
          · exact (errS_not hs).2 h1
          · exact h1
        · exact callK b x (inLp x ⟨e, hOL e he, hxe⟩)
      exact ⟨(wpv b x).1.trans hu.1, (wpv b x).2.trans hu.2.1, (wrd b x hne).trans hu.2.2⟩
    vfresh := fun b => by
      obtain ⟨f1, f2, f3, f4, f5⟩ := vfr b
      exact ⟨f1, f2, f3, f4, fun x hx => ⟨isRw_of_pv (wpv b x).1 (wpv b x).2 (f5 x hx).1, (f5 x hx).2⟩⟩
    vpre := fun b => by
      have h0 := (hpost b).2.2.1
      rw [hv0 b] at h0
      rw [← h0]
      have hb := (vfr false).2.2.2.1
      exact readLe_congr fun i hi => wrd b _ (vE b _ (inRange_off _ _ _ (by unfold ctxSize; omega) (by omega)))
    kfresh := fun b => by
      obtain ⟨f1, f2, f3, f4, f5⟩ := hY.fresh b
      refine ⟨f1, f2, f3, f4, fun x hx => ⟨?_, (f5 x hx).2⟩⟩
      have hk := keyK b x hx
      exact isRw_of_pv hk.1 hk.2.1 (f5 x hx).1
    kpre := fun b => by
      rw [← hY.pre b]
      exact readLe_congr fun i hi => (keyK b _ (inRange_off _ _ _ (by omega) (by omega))).2.2
    bytes := fun b => by
      rw [← hY.bytes b]
      unfold readBytes
      refine List.map_congr_left fun i hi => ?_
      have hi' := List.mem_range.1 hi
      refine (keyK b _ (huK _ ?_)).2.2
      unfold InRange
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
    e0 := fun b => by
      rw [← readLe_read64]
      exact congrArg BitVec.toNat (read64_write64_same _ _ _)
    e8 := fun b => by
      have e := entOf_off.entI' p p1 8
      have hy := hY.e8 b
      rw [if_neg hk0] at hy
      rw [← e] at hy ⊢
      have hin := entP _ (ht.ent 8 (by omega))
      rw [← e] at hin
      have hc := callK b _ (inLp _ hin.1)
      rw [← hy, ← hc.2.2]
      exact read8_write64_off _ _ _ _ (by unfold Off; have := (entOf p p1).isLt; simp; omega)
    mf := fun b x hx => by
      have hz := hY.mf b x hx
      have hne : ¬ InRange (entOf p p1) 16 x := fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
      have hu : (U b).mem.perm x = (Y b).mem.perm x ∧ (U b).mem.vmMeta x = (Y b).mem.vmMeta x ∧
          (U b).mem.read8 x = (Y b).mem.read8 x := (hpost b).1.2.1 x (fun hc => by
        rcases hc with ⟨h1, h2, h3⟩ | h1 | h1 | h1 | h1
        · exact hx (Or.inl ⟨fun h => h1 (inLp x h), h2, h3⟩)
        · exact hx (Or.inr (Or.inl h1))
        · refine hx (Or.inr (Or.inr (Or.inl ?_)))
          unfold DrvScratch; rw [hW.e_sp, hW.e_lo, ← hY.sp b]; exact h1
        · exact hx (Or.inr (Or.inr (Or.inr (Or.inl h1))))
        · exact h1)
      exact ⟨(wpv b x).1.trans (hu.1.trans hz.1), (wpv b x).2.trans (hu.2.1.trans hz.2.1),
        (wrd b x hne).trans (hu.2.2.trans hz.2.2)⟩
    pk := fun b x hx => by
      have hz := hY.pk b x hx
      have hu : (U b).mem.perm x = (Y b).mem.perm x ∧ (U b).mem.vmMeta x = (Y b).mem.vmMeta x := by
        rcases hx with h1 | h1 | h1
        · exact pkU b x (Or.inl h1)
        · exact (hek b).1.2.1 x h1
        · exact pkU b x (Or.inr ⟨inLp x h1, id⟩)
      exact ⟨(wpv b x).1.trans (hu.1.trans hz.1), (wpv b x).2.trans (hu.2.trans hz.2)⟩
    tp := fun b => (hek b).1.1.trans (hY.tp b)
    stdin := fun b => (congrArg (fun f => f.stdin) (hfs b)).trans (hY.stdin b)
    entries := fun b => (congrArg (fun f => f.entries) (hfs b)).trans (hY.entries b)
    fds := fun b fd hfd => (congrArg (fun f => f.fds fd) (hfs b)).trans (hY.fds b fd hfd)
    fd0 := fun b => by
      obtain ⟨e, h1, h2⟩ := hY.fd0 b
      exact ⟨e, h1, (congrArg (fun f => f.fds 0#64) (hfs b)).trans h2⟩
    osk := fun b => by
      obtain ⟨-, -, -, o1, -, o2, o3, o4, o5, o6⟩ := (hpost b).1
      obtain ⟨k1, k2, k3, k4, k5, k6⟩ := hY.osk b
      exact ⟨o1.trans k1, o2.trans k2, o3.trans k3, o4.trans k4, o5.trans k5, o6.trans k6⟩ }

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

/-- `0x1001b58`-`0x1001bf8`, from `KAt` to `FAt`. -/
theorem ctx_part' {k : State → State}
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    {CInv : HeapEnv → BitVec 64 → Ctx → State → Prop}
    (hH : HeapOk_v2 (kernelProgram k) HInv) (hE : ErrOk (kernelProgram k) HInv EInv)
    (hO : OsslOk (kernelProgram k) HInv) (hC : CtxOk (kernelProgram k) HInv EInv CInv)
    {env : HeapEnv} {p : DrvArgs} {s : Bool → State} (he : TokEntry HInv EInv CInv env p s)
    (hsp : ∀ b, StdinPos p (s b))
    {kind : Nat} {a : Aead} {K T : Nat} {dir : Bool} {W : Bool → State} {p1 : DrvArgs}
    (hW : SAt HInv EInv CInv env p s W kind a K T dir p1) {u : BitVec 64} {Z : Bool → State}
    (hZ : KAt HInv env p s W Z K p1 u)
    (h : ∀ (Z' : Bool → State) (ok : Bool) (q : BitVec 64) (X N : Live) (Q2 : List (BitVec 32))
      (b2 n2 t2 : Nat), FAt HInv EInv CInv env p s W Z' kind a K T p1 u ok q X N Q2 b2 n2 t2 →
      TReach k (fun b => TokStop (s b)) Z' (Q810D.TokGoalX HInv EInv CInv env p s)) :
    TReach k (fun b => TokStop (s b)) Z (Q810D.TokGoalX HInv EInv CInv env p s) := by
  have htl := tokLike_tokStop s
  refine ctx_pre hH hE htl hW hZ fun Y hY hpc => ?_
  by_cases hk : kind = 0
  · exact cx_new0_path hH hE hC hW hY hk hsp (fun b => by rw [hpc b, if_pos hk]) h
  · exact cx_newK_path' hH hE hO hC hW hY hk hsp
      (fun b => by have := (tokEntry_drvAt he b).2.2.2.2.2.2.2.2.1; exact this)
      (fun b => by rw [hpc b, if_neg hk]) h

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

/-- `0x1001bf8` to the token's goal: `OPENSSL_free` of the key, the `live` byte (`mid_part`),
`status`, `0x1001c14`-`0x1001c20` and `next_tail'` with the new parameter (`stat_part`). -/
theorem fin_part {k : State → State} (hio : IoOk (kernelProgram k))
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    {CInv : HeapEnv → BitVec 64 → Ctx → State → Prop}
    (hH : HeapOk_v2 (kernelProgram k) HInv) (hE : ErrOk (kernelProgram k) HInv EInv)
    (hO : OsslOk (kernelProgram k) HInv) (hC : CtxOk (kernelProgram k) HInv EInv CInv)
    {env : HeapEnv} {p : DrvArgs} {s : Bool → State} (he : TokEntry HInv EInv CInv env p s)
    {kind : Nat} {a : Aead} {K T : Nat} {dir : Bool} {W : Bool → State} {p1 : DrvArgs}
    (hW : SAt HInv EInv CInv env p s W kind a K T dir p1) {u : BitVec 64}
    {Z : Bool → State} {ok : Bool} {q : BitVec 64} {X N : Live} {Q2 : List (BitVec 32)}
    {b2 n2 t2 : Nat} (hZ : FAt HInv EInv CInv env p s W Z kind a K T p1 u ok q X N Q2 b2 n2 t2) :
    TReach k (fun b => TokStop (s b)) Z (Q810D.TokGoalX HInv EInv CInv env p s) := by
  exact mid_part hH hE hO hC he hW hZ fun _ hF hX hpc hcs h0 => stat_part hio hH hE hC he hW hZ hF hX hpc hcs h0

theorem new_from_secret {k : State → State} (hio : IoOk (kernelProgram k))
    (hex : ExitOk (kernelProgram k))
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    {CInv : HeapEnv → BitVec 64 → Ctx → State → Prop}
    (hH : HeapOk_v2 (kernelProgram k) HInv) (hE : ErrOk (kernelProgram k) HInv EInv)
    (hO : OsslOk (kernelProgram k) HInv) (hC : CtxOk (kernelProgram k) HInv EInv CInv)
    {env : HeapEnv} {p : DrvArgs} {s : Bool → State} (he : TokEntry HInv EInv CInv env p s)
    (hsp : ∀ b, StdinPos p (s b))
    {kind : Nat} {a : Aead} {K T : Nat} {dir : Bool} (W : Bool → State) (p1 : DrvArgs)
    (hW : SAt HInv EInv CInv env p s W kind a K T dir p1) :
    TReach k (fun b => TokStop (s b)) W (Q810D.TokGoalX HInv EInv CInv env p s) :=
  sec_call (prog := kernelProgram k) hH hO hio hex he hW fun _ _ hZ =>
    ctx_part' hH hE hO hC he hsp hW hZ fun _ _ _ _ _ _ _ _ _ hF => fin_part hio hH hE hO hC he hW hF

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

/-- From the parsed state `PAt` at `0x1001a9c` to the token's goal: `new_slot` then
`new_from_secret`. -/
theorem new_after_parse {k : State → State} (hk : KernelOk k)
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    {CInv : HeapEnv → BitVec 64 → Ctx → State → Prop}
    (hH : HeapOk_v2 (kernelProgram k) HInv) (hE : ErrOk (kernelProgram k) HInv EInv)
    (hO : OsslOk (kernelProgram k) HInv) (hC : CtxOk (kernelProgram k) HInv EInv CInv)
    {env : HeapEnv} {p : DrvArgs} {s : Bool → State} (he : TokEntry HInv EInv CInv env p s)
    (hsp : ∀ b, StdinPos p (s b)) :
    ∀ (kind : Nat) (a : Aead) (K T : Nat) (dir : Bool) (Y : Bool → State), PAt p s Y kind a K T dir →
      TReach k (fun b => TokStop (s b)) Y (Q810D.TokGoalX HInv EInv CInv env p s) :=
  fun _ _ _ _ _ _ hY => new_slot hH hE hC he (tokLike_tokStop s) hY
    (fun W p1 hW => new_from_secret (ioOk k hk) (startOk_and_exitOk_v2 k hk).2 hH hE hO hC he hsp W p1 hW)

theorem cmd_new_main {k : State → State} (hk : KernelOk k)
    {HInv : HeapEnv → Live → Nat → Nat → Nat → Nat → State → Prop}
    {EInv : HeapEnv → Live → List (BitVec 32) → State → Prop}
    {CInv : HeapEnv → BitVec 64 → Ctx → State → Prop}
    (hH : HeapOk_v2 (kernelProgram k) HInv) (hE : ErrOk (kernelProgram k) HInv EInv)
    (hO : OsslOk (kernelProgram k) HInv) (hC : CtxOk (kernelProgram k) HInv EInv CInv)
    {env : HeapEnv} {p : DrvArgs} {s : Bool → State} (he : TokEntry HInv EInv CInv env p s)
    (hsp : ∀ b, StdinPos p (s b)) :
    Q810D.CmdX k HInv EInv CInv env p s 0x100190c#64 (Pre p 4 litNew ∨ Pre p 5 litInit ∨ Pre p 6 litInitd) :=
  fun V hV hpre => new_parse hH hE hC he V hV hpre (new_after_parse hk hH hE hO hC he hsp)

end Q804.New

end
end

section
section
open Arm64 ChachaPolyCt ChachaPolyCt.DrvTok Q786 Q788 Q796

/-- `cmd_new_v3` from the first-form proof with the goal `TokGoalX` and the position bound. -/
theorem ChachaPolyCt.DrvTok.cmd_new_v2_dev :
    ∀ k, KernelOk k →
      ∀ HInv EInv CInv,
        HeapOk_v2 (kernelProgram k) HInv → ErrOk (kernelProgram k) HInv EInv →
        OsslOk (kernelProgram k) HInv → CtxOk (kernelProgram k) HInv EInv CInv →
        ∀ env p s, TokEntry_v2 HInv EInv CInv env p s →
          Cmd_v2 k HInv EInv CInv env p s 0x100190c#64 (Pre p 4 litNew ∨ Pre p 5 litInit ∨ Pre p 6 litInitd) :=
  fun _ hk _ _ _ hH hE hO hC _ _ _ he =>
    Q810D.cmd_v2_of_X he (Q804.New.cmd_new_main hk hH hE hO hC (Q810D.toV1 he) (fun b => (he.2.2.2.2.1 b).2))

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
          Cmd_v2 k HInv EInv CInv env p s 0x100190c#64 (Pre p 4 litNew ∨ Pre p 5 litInit ∨ Pre p 6 litInitd) := by
  apply ChachaPolyCt.DrvTok.cmd_new_v2_dev <;> assumption

end
