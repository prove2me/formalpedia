-- Prove2me | solution 1 for ChachaPolyCt.memOk
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T19:43:17.451108+00:00
-- url     : https://prove2.me/submissions/7aee8503-4325-4040-894a-893a12b2788f

import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_bc.hex_7f.Def_Poly1305Boringssl_Rfc8439
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

section
/-!
# q771: determinism, runs, instruction fetch (copied from q770)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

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

/-- The code segment as `m` holds it. -/
def Code (m : Memory) : Prop :=
  ∀ i, i < 0xe000 → m.perm (0x1001000#64 + BitVec.ofNat 64 i) = some ⟨true, false, true⟩ ∧
    m.read8 (0x1001000#64 + BitVec.ofNat 64 i) = scriptElfAt i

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

end Q772
end

section
/-!
# q771: reads over writes, and what writes keep
-/

open Arm64 ChachaPolyCt

namespace Q772

theorem toNat_add_of (x : BitVec 64) (i : Nat) (h : x.toNat + i < 2 ^ 64) :
    (x + BitVec.ofNat 64 i).toNat = x.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega),
    Nat.mod_eq_of_lt h]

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

theorem canWrite_rw {m : Memory} {a : BitVec 64} {n : Nat} (h : RwN m a n) :
    m.canWrite a n = true := by
  unfold Mem.canWrite
  exact allPerm_rw m _ (by decide) n a h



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

end Q772

namespace Q772

theorem rwN_sub {m : Memory} {x : BitVec 64} {n : Nat} (h : RwN m x n) (o k : Nat)
    (hk : o + k ≤ n) : RwN m (x + BitVec.ofNat 64 o) k := fun i hi => by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact h _ (by omega)

end Q772
end

section
/-!
# q771: lockstep symbolic execution of two runs

`Reach k s₀ S Q`: the two states `S false`, `S true` run, with the same effect trace `tr` (free of
`.varTime`), to states satisfying `Q`, passing through no stop state of the calls entered at `s₀`.
Both relational and functional clauses of a `CtRun` follow (`ctTraceEquiv_of_clean`).
-/

open Arm64 ChachaPolyCt

namespace Q772

def Clean (tr : List Effect) : Prop := ∀ e ∈ tr, ctEffect? e = some e

theorem ctTraceEquiv_of_clean {tr : List Effect} (h : Clean tr) : ctTraceEquiv tr tr := by
  refine ⟨tr, ?_, ?_⟩ <;>
  · unfold ctTrace?
    induction tr with
    | nil => rfl
    | cons a l ih =>
      rw [List.mapM_cons, h a (by simp), ih (fun e he => h e (by simp [he]))]
      rfl

def Good (S : Bool → State) : Prop :=
  ∀ b, Code (S b).mem ∧ (S b).status = .Running ∧ (S b).dit = true

/-- `StaysNested`'s stop: a return, a stack pointer above the entry one, or a pc in `main`. -/
def NStop (t u : State) : Prop := CallStop t u ∨ t.sp.toNat < u.sp.toNat ∨ InMain u.pc

/-- A run to the call's stop that is also a run to `NStop`. -/
def Runs (k : State → State) (t s s' : State) (tr : List Effect) : Prop :=
  RunTo (kernelProgram k) (CallStop t) s s' tr ∧ RunTo (kernelProgram k) (NStop t) s s' tr

/-- Given that the current stack pointers are at most the entry ones, both runs reach `Q`. -/
def Reach (k : State → State) (s₀ S : Bool → State) (Q : (Bool → State) → Prop) : Prop :=
  (∀ b, (S b).sp.toNat ≤ (s₀ b).sp.toNat) →
  ∃ tr S', (∀ b, Runs k (s₀ b) (S b) (S' b) tr) ∧ Clean tr ∧ Q S'

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

theorem Reach.done (hs : ∀ b, CallStop (s₀ b) (S b)) (h : Q S) : Reach k s₀ S Q :=
  fun _ => ⟨[], S, fun b => ⟨.here (hs b), .here (Or.inl (hs b))⟩,
    fun _ h => (List.not_mem_nil h).elim, h⟩

theorem not_inMain_of (o : Nat) (pcv : BitVec 64) (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o)) : ¬ InMain pcv := by
  subst ha
  unfold InMain
  rw [BitVec.toNat_ofNat]
  omega

/-- One instruction, the same in both runs, with the same effects. -/
theorem step (pcv : BitVec 64) (o : Nat) (i : Instr) (eff : List Effect) (f : Bool → State → State)
    (hdec : decode (word o) = some i) (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o)) (h4 : o % 4 = 0) (hi : i ≠ .system false 0#16)
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hx : ∀ b, execInstPure i (S b) = f b (S b))
    (he : ∀ b, instEffects (S b) (f b (S b)) i = eff) (hc : Clean eff)
    (h : Reach k s₀ (fun b => f b (S b)) Q)
    (hspf : ∀ b, (S b).sp.toNat ≤ (s₀ b).sp.toNat → (f b (S b)).sp.toNat ≤ (s₀ b).sp.toNat := by
      intro b h; exact h) : Reach k s₀ S Q := by
  intro hS
  obtain ⟨tr, S', hr, hcl, hq⟩ := h (fun b => hspf b (hS b))
  have hf : ∀ b, (kernelProgram k).fetchMem (S b).mem (S b).pc = some i := by
    intro b
    rw [hpc b, fetch _ (hg b).1 pcv o ha ho.1 h4, hdec]
  refine ⟨(.pc pcv :: eff) ++ tr, S', fun b => ?_, ?_, hq⟩
  · have hstep : Step (kernelProgram k) (S b) (f b (S b)) := by
      rw [← hx b]; exact Step.exec (hg b).2.1 (hf b) hi
    have e : stepEffects (kernelProgram k) (S b) (f b (S b)) = .pc pcv :: eff := by
      unfold stepEffects
      rw [hf b]
      simp only [he b, hpc b]
    rw [← e]
    have ncs : ¬ CallStop (s₀ b) (S b) := by
      rintro (⟨-, h1, -⟩ | ⟨c, h1⟩ | ⟨c, h1⟩)
      · rw [hpc b] at h1; exact hra b h1
      · rw [(hg b).2.1] at h1; cases h1
      · rw [(hg b).2.1] at h1; cases h1
    refine ⟨.step ncs hstep (hr b).1, .step ?_ hstep (hr b).2⟩
    rintro (h1 | h1 | h1)
    · exact ncs h1
    · exact absurd (hS b) (Nat.not_le.mpr h1)
    · rw [hpc b] at h1; exact not_inMain_of o pcv ha ho h1
  · intro e he'
    rw [List.cons_append, List.mem_cons, List.mem_append] at he'
    rcases he' with rfl | h | h
    · rfl
    · exact hc e h
    · exact hcl e h

theorem clean_nil : Clean [] := fun _ h => (List.not_mem_nil h).elim

theorem clean_read (a : BitVec 64) (n : Nat) : Clean [.memRead a n] := by
  intro e h; simp at h; subst h; rfl

theorem clean_write (a : BitVec 64) (n : Nat) : Clean [.memWrite a n] := by
  intro e h; simp at h; subst h; rfl

theorem clean_read2 (a b : BitVec 64) (n m : Nat) : Clean [.memRead a n, .memRead b m] := by
  intro e h; simp at h; rcases h with rfl | rfl <;> rfl

theorem clean_write2 (a b : BitVec 64) (n m : Nat) : Clean [.memWrite a n, .memWrite b m] := by
  intro e h; simp at h; rcases h with rfl | rfl <;> rfl

theorem clean_nonDit (l : List (BitVec 64)) : Clean [.nonDit l] := by
  intro e h; simp at h; subst h; rfl

/-! ## Register-only and control-flow instructions -/

/-- A DIT-covered instruction without effects of its own. -/
theorem stepA (pcv : BitVec 64) (o : Nat) (i : Instr) (f : Bool → State → State)
    (hdec : decode (word o) = some i) (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o)) (h4 : o % 4 = 0) (hi : i ≠ .system false 0#16)
    (hcov : isDitCovered i = true) (hbase : ∀ s s' : State, instEffectsBase s s' i = [])
    (hg : Good S) (hpc : ∀ b, (S b).pc = pcv) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hx : ∀ b, execInstPure i (S b) = f b (S b))
    (h : Reach k s₀ (fun b => f b (S b)) Q)
    (hspf : ∀ b, (S b).sp.toNat ≤ (s₀ b).sp.toNat → (f b (S b)).sp.toNat ≤ (s₀ b).sp.toNat := by
      intro b h; exact h) : Reach k s₀ S Q := by
  refine step pcv o i [] f hdec ha ho h4 hi hg hpc hra hx (fun b => ?_) clean_nil h hspf
  unfold instEffects
  rw [(hg b).2.2, hcov]
  exact hbase _ _

/-! ## Loads and stores -/

/-- The value a load of width `w` writes to its register. -/
def ldVal (w : Width) (x : BitVec 64) : BitVec 64 :=
  match w with
  | .W32 => (x.truncate 32).zeroExtend 64
  | .W64 => x

theorem eff_ldr (s s' : State) (w : Width) (sz : MemWidth) (rt : Reg) (addr : AddrMode)
    (ea : BitVec 64) (hdit : s.dit = true) (hal : checkAddrSPAligned s addr = true)
    (hea : (evalAddrMode s addr).1 = ea) (hr : s.mem.canRead ea sz.bytes = true) :
    instEffects s s' (.ldr w sz false rt addr) = [.memRead ea sz.bytes] := by
  simp only [instEffects, hdit, isDitCovered, Bool.and_true, if_true, instEffectsBase, hal, hea,
    hr, Bool.not_true, Bool.false_eq_true, if_false]

theorem lowEq_refl (S : Secrets) (s : State) : LowEq S s s := by
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Both conjuncts of `CtCallOut` from lockstep runs that are also runs to `NStop`. -/
theorem ctCall_of_runs (k : State → State) {entry : BitVec 64}
    {P W : Type} {Pre : P → State → Prop} {secIn : P → Secrets}
    {secOut : P → W → State → State → Secrets} {Post : P → W → State → State → Prop}
    (H : ∀ p s₁ s₂, s₁.pc = entry → s₁.status = .Running → ImageLoaded s₁ → ImageLoaded s₂ →
      ¬ CallStop s₁ s₁ → ¬ CallStop s₂ s₂ → Pre p s₁ → Pre p s₂ → LowEq (secIn p) s₁ s₂ →
      ∃ s₁' s₂' tr₁ tr₂, Runs k s₁ s₁ s₁' tr₁ ∧ Runs k s₂ s₂ s₂' tr₂ ∧ ctTraceEquiv tr₁ tr₂ ∧
        ImageLoaded s₁' ∧ ImageLoaded s₂' ∧
        ∃ w, LowEq (secOut p w s₁ s₁') s₁' s₂' ∧ Post p w s₁ s₁' ∧ Post p w s₂ s₂') :
    CtRun (kernelProgram k) entry CallStop Pre secIn secOut Post ∧
    ∀ p s, s.pc = entry → s.status = .Running → ImageLoaded s → ¬ CallStop s s → Pre p s →
      StaysNested (kernelProgram k) s := by
  refine ⟨ctRun_of_runs k (fun p s₁ s₂ h1 h2 h3 h4 h5 h6 h7 h8 h9 => ?_), ?_⟩
  · obtain ⟨s₁', s₂', tr₁, tr₂, r1, r2, rest⟩ := H p s₁ s₂ h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact ⟨s₁', s₂', tr₁, tr₂, r1.1, r2.1, rest⟩
  · intro p s h1 h2 h3 h5 h7 v tr hv
    obtain ⟨s', -, tr', -, r1, -⟩ :=
      H p s s h1 h2 h3 h3 h5 h5 h7 h7 (lowEq_refl _ s)
    obtain ⟨e1, e2⟩ := runTo_det k r1.1 hv
    subst e1; subst e2
    exact r1.2

end Q772
end

section
/-!
# q794: leaf contracts on the session-13 bundles

`plainCall_of_runs`: a leaf contract (`PlainCall`) from lockstep runs of the two entry states, with
the session-12 hypothesis shape (no `EnvOk` at entry) and postcondition (no `EnvKept`). `EnvKept`
follows from `PlainPre` at entry and `PlainPost` at the stop: the thread pointer and every permission
are kept, and the bytes a leaf call may write (its outputs and the stack below `sp`) are no
`FrozenStatic` byte (outputs by `PlainPre`, the stack because it is off the image).
-/

open Arm64 ChachaPolyCt

namespace Q794

theorem frozen_img : ∀ a, FrozenStatic a → InImage a := by
  intro a h; simp only [InRange, FrozenStatic, InGot, InThreadDesc, InErrno, InImage,
    InVmlock, vmlockAddr,
    gotAddr, gotLen, libcAddr, threadDescAddr, errnoAddr, tdTsdAddr, tdTsdUsedAddr,
    BitVec.toNat_ofNat] at *; omega

theorem got_frozen : ∀ a, InGot a → FrozenStatic a := fun a h => Or.inl h

/-- `EnvKept` of a leaf call. -/
theorem envKept_of_plain {sec : Secrets} {lo : BitVec 64} {sh : PlainShape} {s₀ s : State}
    (hpre : PlainPre sec lo sh s₀) (hpost : PlainPost lo sh s₀ s) : EnvKept s₀ s := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hfz, hst⟩ := hpre
  obtain ⟨-, hfr, hpk, -, htp, -⟩ := hpost
  refine ⟨htp, fun a _ => hpk a trivial, fun a ha => (hfr a ?_).2.2⟩
  rintro (⟨y, hy, hx⟩ | hx)
  · exact hfz y hy a hx ha
  · exact (hst.2.2 a hx).2 (frozen_img a ha)

/-- A leaf contract from lockstep runs, in the session-12 shape. -/
theorem plainCall_of_runs (k : State → State) {α : Type} {entry : BitVec 64}
    {sh : PlainArgs α → PlainShape} {pre : PlainArgs α → State → Prop}
    {secOut : PlainArgs α → State → Secrets} {post : PlainArgs α → State → State → Prop}
    (H : ∀ (p : PlainArgs α) s₁ s₂, s₁.pc = entry → s₁.status = .Running → ImageLoaded s₁ →
      ImageLoaded s₂ → ¬ CallStop s₁ s₁ → ¬ CallStop s₂ s₂ →
      (s₁.dit = true ∧ s₁.sp.toNat % 16 = 0 ∧ s₁.regs.read 30 ∈ returnSites entry ∧
        (PlainPre p.sec p.stackLo (sh p) s₁ ∧ pre p s₁)) →
      (s₂.dit = true ∧ s₂.sp.toNat % 16 = 0 ∧ s₂.regs.read 30 ∈ returnSites entry ∧
        (PlainPre p.sec p.stackLo (sh p) s₂ ∧ pre p s₂)) →
      LowEq p.sec s₁ s₂ →
      ∃ s₁' s₂' tr₁ tr₂, Q772.Runs k s₁ s₁ s₁' tr₁ ∧ Q772.Runs k s₂ s₂ s₂' tr₂ ∧
        ctTraceEquiv tr₁ tr₂ ∧ ImageLoaded s₁' ∧ ImageLoaded s₂' ∧
        ∃ _w : Unit, LowEq (secOut p s₁) s₁' s₂' ∧
          (s₁'.dit = s₁.dit ∧ (PlainPost p.stackLo (sh p) s₁ s₁' ∧ post p s₁ s₁')) ∧
          (s₂'.dit = s₂.dit ∧ (PlainPost p.stackLo (sh p) s₂ s₂' ∧ post p s₂ s₂'))) :
    PlainCall (kernelProgram k) entry sh pre secOut post := by
  unfold PlainCall CtCall
  refine Q772.ctCall_of_runs k ?_
  intro p s₁ s₂ h1 h2 h3 h4 h5 h6 h7 h8 h9
  obtain ⟨-, a7⟩ := h7
  obtain ⟨-, a8⟩ := h8
  obtain ⟨s₁', s₂', tr₁, tr₂, r1, r2, te, i1, i2, w, hl, ⟨d1, q1⟩, ⟨d2, q2⟩⟩ :=
    H p s₁ s₂ h1 h2 h3 h4 h5 h6 a7 a8 h9
  exact ⟨s₁', s₂', tr₁, tr₂, r1, r2, te, i1, i2, w, hl,
    ⟨envKept_of_plain a7.2.2.2.1 q1.1, d1, q1⟩, ⟨envKept_of_plain a8.2.2.2.1 q2.1, d2, q2⟩⟩

end Q794
end

section
/-!
# q772: common tools for the leaf contracts
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

/-! ## What a leaf call keeps -/

/-- `T` differs from `E` at most in `x0`–`x18`, the flags and the program counter (and memory,
which is said separately). -/
structure Fr (E T : State) : Prop where
  regs : ∀ i : BitVec 5, 18 < i.toNat → T.regs.read i = E.regs.read i
  sp : T.sp = E.sp
  vregs : T.vregs = E.vregs
  status : T.status = E.status
  tp : T.tpidrEl0 = E.tpidrEl0
  fpsr : T.fpsr = E.fpsr
  dit : T.dit = E.dit
  excl : T.exclFails = E.exclFails
  os : T.os = E.os

theorem read_write (rf : RegFile) (i j : BitVec 5) (v : BitVec 64) :
    (rf.write i v).read j = if j = i then v else rf.read j := rfl

theorem hi_write (rf : RegFile) (i : BitVec 5) (v : BitVec 64) (j : BitVec 5) (hj : 18 < j.toNat)
    (hi : i.toNat ≤ 18) : (rf.write i v).read j = rf.read j := by
  rw [read_write, if_neg (by rintro rfl; omega)]

end Q772

namespace Q772

/-- The closing step of a leaf call that writes no memory. -/
theorem close_pure {sec : Secrets} {stackLo : BitVec 64} {sh : PlainShape} {pubRet : BitVec 5 → Prop}
    {E T : Bool → State} (hl : LowEq sec (E false) (E true)) (ra : BitVec 64)
    (hra : ∀ b, (E b).regs.read 30 = ra) (hrun : ∀ b, (E b).status = .Running)
    (hf : ∀ b, Fr (E b) (T b)) (hm : ∀ b, (T b).mem = (E b).mem) (hpc : ∀ b, (T b).pc = ra)
    (hpub : ∀ i : BitVec 5, i.toNat ≤ 18 → pubRet i → (T false).regs.read i = (T true).regs.read i) :
    LowEq (plainSecOut sec stackLo sh pubRet (E false)) (T false) (T true) ∧
      ∀ b, PlainPost stackLo sh (E b) (T b) ∧ (T b).dit = (E b).dit := by
  obtain ⟨lreg, lvl, lvh, -, lperm, lvm, lmem, lsp, -, ltp, lfpsr, ldit, lexcl, lst, los⟩ := hl
  refine ⟨⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun h => ?_, fun a => ?_, fun a => ?_,
    fun a ha => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun b => ⟨?_, (hf b).dit⟩⟩
  · simp only [plainSecOut, Secrets.afterCall] at hi
    by_cases h18 : i.toNat ≤ 18
    · have hp : pubRet i := Classical.byContradiction fun h => hi (Or.inr ⟨h18, h⟩)
      exact hpub i h18 hp
    · rw [(hf false).regs i (by omega), (hf true).regs i (by omega)]
      exact lreg i (fun h => hi (Or.inl h))
  · simp only [plainSecOut, Secrets.afterCall] at hi
    rw [(hf false).vregs, (hf true).vregs]
    exact lvl i (fun h => hi (Or.inl h))
  · exact (hi trivial).elim
  · exact (h trivial).elim
  · rw [hm, hm]; exact lperm a
  · rw [hm, hm]; exact lvm a
  · rw [hm, hm]; exact lmem a (fun h => ha (Or.inl h))
  · rw [(hf false).sp, (hf true).sp]; exact lsp
  · rw [hpc, hpc]
  · rw [(hf false).tp, (hf true).tp]; exact ltp
  · rw [(hf false).fpsr, (hf true).fpsr]; exact lfpsr
  · rw [(hf false).dit, (hf true).dit]; exact ldit
  · rw [(hf false).excl, (hf true).excl]; exact lexcl
  · rw [(hf false).status, (hf true).status]; exact lst
  · rw [(hf false).os, (hf true).os]; exact los
  · refine ⟨⟨(hf b).status.trans (hrun b), by rw [hpc, hra], (hf b).sp,
        fun i h _ => (hf b).regs i (by omega), fun i _ _ => by rw [(hf b).vregs]⟩,
      fun a _ => by rw [hm]; exact ⟨rfl, rfl, rfl⟩, fun a _ => by rw [hm]; exact ⟨rfl, rfl⟩,
      (hf b).os, (hf b).tp, (hf b).dit⟩

end Q772
end

section
/-!
# q772: straight-line 32-bit ALU blocks
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

end Q772
end

section
open Arm64 ChachaPolyCt
namespace Q772

end Q772
end

section
open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Q772

end Q772
end

section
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


def InSet (A : BitVec 64 → Prop) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i, i < n → A (a + BitVec.ofNat 64 i)


/-- `m'` is `m` with some writable bytes of `A` overwritten. -/
structure Wrote (A : BitVec 64 → Prop) (m m' : Memory) : Prop where
  perm : ∀ x, m'.perm x = m.perm x
  vm : ∀ x, m'.vmMeta x = m.vmMeta x
  rd : ∀ x, ¬ A x → m'.read8 x = m.read8 x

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
/-!
# q772: `CRYPTO_hchacha20` (M10)
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl

set_option maxRecDepth 100000

namespace Q772

variable {k : State → State} {s₀ S : Bool → State} {Q : (Bool → State) → Prop}

/-! ## Blocks that never touch `x8` -/

/-! ## The carry of `cmp x8, #18` -/

/-! ## Reading a word of bytes -/

/-- The image stays loaded: only writable bytes outside the GOT change. -/
theorem imageLoaded_wrote {A : BitVec 64 → Prop} {s s' : State} (h : ImageLoaded s)
    (w : Wrote A s.mem s'.mem) (hA : ∀ x, A x → ¬ InGot x)
    (hf : ∀ r ∈ scriptImg.segments, r.perm.frozen = true → ∀ i, i < r.bytes.length →
      ¬ A (r.start + BitVec.ofNat 64 i)) : ImageLoaded s' := by
  have mr : ∀ x, s.mem.metaReadable x = true → s'.mem.metaReadable x = true := by
    intro x hx
    have hp := w.perm x
    have hv := w.vm x
    unfold Mem.metaReadable at hx ⊢
    unfold Mem.perm at hp
    unfold Mem.vmMeta at hv
    rcases h1 : s.mem.cells x with _ | ⟨_ | ⟨p, v⟩, b⟩ <;>
      rcases h2 : s'.mem.cells x with _ | ⟨_ | ⟨p', v'⟩, b'⟩ <;>
      rw [h1] at hx hp hv <;> rw [h2] at hp hv <;> simp at hp hv ⊢
    simp only [] at hx
    rw [hv]; exact hx
  refine ⟨fun r hr hfr i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨a, b, c⟩ := h.1 r hr hfr i hi
    exact ⟨(w.perm _).trans a, mr _ b, (w.rd _ (hf r hr hfr i hi)).trans c⟩
  · obtain ⟨a, b, c⟩ := h.2 i hi
    refine ⟨(w.perm _).trans a, mr _ b, (w.rd _ fun ha => hA _ ha ?_).trans c⟩
    have hi' : i < 0x68 := hi
    unfold InGot
    rw [toNat_add_of gotAddr i (by show 0x100fe10 + i < 2 ^ 64; omega)]
    exact ⟨Nat.le_add_right _ _, by show 0x100fe10 + i < 0x100fe10 + 0x68; omega⟩

theorem imageLoaded_of {A : BitVec 64 → Prop} {s s' : State} (h : ImageLoaded s)
    (w : Wrote A s.mem s'.mem) (hg : ∀ x, A x → ¬ InGot x) (hrw : ∀ x, A x → IsRw s.mem x) :
    ImageLoaded s' := by
  refine imageLoaded_wrote h w hg (fun r hr hfr i hi ha => ?_)
  have hp := (h.1 r hr hfr i hi).1
  rw [(hrw _ ha).1] at hp
  have e : r.perm = Perm.rw := (Option.some.inj hp).symm
  rw [e] at hfr
  exact absurd hfr (by decide)

theorem readable_congr {m m' : Memory} {a : BitVec 64}
    (hp : m'.perm a = m.perm a) (hv : m'.vmMeta a = m.vmMeta a) (h : IsReadable m a) :
    IsReadable m' a := by
  obtain ⟨⟨q, hq, hr⟩, hx⟩ := h
  refine ⟨⟨q, hp.trans hq, hr⟩, ?_⟩
  unfold Mem.metaReadable at hx ⊢
  unfold Mem.perm at hp hq
  unfold Mem.vmMeta at hv
  rcases h1 : m.cells a with _ | ⟨_ | ⟨p1, v1⟩, b1⟩ <;>
    rcases h2 : m'.cells a with _ | ⟨_ | ⟨p2, v2⟩, b2⟩ <;>
    rw [h1] at hx hp hv hq <;> rw [h2] at hp hv <;> simp at hp hv hq ⊢
  all_goals simp_all

end Q772
end

section
/-!
# q772: stepping on explicit states, for musl's string functions
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

variable {k : State → State} {E : Bool → State} {Q : (Bool → State) → Prop}

/-- The state `E` with the registers, vector registers, memory, `pc` and flags given. -/
def st (E : State) (R : RegFile) (V : VRegFile) (M : Memory) (pc : BitVec 64) (ps : PState) : State :=
  { E with regs := R, vregs := V, mem := M, pc := pc, pstate := ps }

/-- The two runs. -/
def sts (E : Bool → State) (R : Bool → RegFile) (V : Bool → VRegFile) (M : Bool → Memory)
    (pc : BitVec 64) (ps : Bool → PState) : Bool → State :=
  fun b => st (E b) (R b) (V b) (M b) pc (ps b)

/-- What holds at entry: code, running, `DIT`, and a return address below the functions. -/
structure Env (E : Bool → State) : Prop where
  run : ∀ b, (E b).status = .Running
  dit : ∀ b, (E b).dit = true
  lo : ∀ b, ((E b).regs.read 30).toNat < 0x100d670 ∨ 0x100daa0 ≤ ((E b).regs.read 30).toNat

variable {R R' : Bool → RegFile} {V V' : Bool → VRegFile} {M M' : Bool → Memory}
  {pc pc' : BitVec 64} {ps ps' : Bool → PState}

theorem Env.good (h : Env E) (hc : ∀ b, Code (M b)) : Good (sts E R V M pc ps) :=
  fun b => ⟨hc b, h.run b, h.dit b⟩

theorem Env.ne (h : Env E) (o : Nat) (hpc : pc = BitVec.ofNat 64 (0x1001000 + o))
    (ho : 0xc670 ≤ o) (ho' : o < 0xcaa0) : ∀ b, pc ≠ (E b).regs.read 30 := by
  intro b e
  have := h.lo b
  rw [← e, hpc, BitVec.toNat_ofNat] at this
  omega

/-- A `DIT`-covered instruction without effects. -/
theorem sA (hE : Env E) (hc : ∀ b, Code (M b)) (o : Nat) (i : Instr)
    (pc' : BitVec 64) (R' : Bool → RegFile) (ps' : Bool → PState) (V' : Bool → VRegFile)
    (hdec : decode (word o) = some i)
    (hx : ∀ b, execInstPure i (st (E b) (R b) (V b) (M b) pc (ps b))
      = st (E b) (R' b) (V' b) (M b) pc' (ps' b))
    (h : Reach k E (sts E R' V' M pc' ps') Q)
    (ha : pc = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide)
    (ho' : 0xc670 ≤ o ∧ o < 0xcaa0 := by decide)
    (hi : i ≠ .system false 0#16 := by decide)
    (hcov : isDitCovered i = true := by rfl)
    (hbase : ∀ s s' : State, instEffectsBase s s' i = [] := by intros; rfl) :
    Reach k E (sts E R V M pc ps) Q :=
  stepA pc o i (fun b _ => st (E b) (R' b) (V' b) (M b) pc' (ps' b)) hdec ha ho h4 hi hcov hbase
    (hE.good hc) (fun _ => rfl) (hE.ne o ha ho'.1 ho'.2) hx h

/-- A memory instruction. -/
theorem sM (hE : Env E) (hc : ∀ b, Code (M b)) (o : Nat) (i : Instr)
    (eff : List Effect) (pc' : BitVec 64) (R' : Bool → RegFile) (ps' : Bool → PState)
    (V' : Bool → VRegFile) (M' : Bool → Memory)
    (hdec : decode (word o) = some i)
    (hx : ∀ b, execInstPure i (st (E b) (R b) (V b) (M b) pc (ps b))
      = st (E b) (R' b) (V' b) (M' b) pc' (ps' b))
    (he : ∀ b, instEffects (st (E b) (R b) (V b) (M b) pc (ps b))
      (st (E b) (R' b) (V' b) (M' b) pc' (ps' b)) i = eff)
    (hcl : Clean eff)
    (h : Reach k E (sts E R' V' M' pc' ps') Q)
    (ha : pc = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide)
    (ho' : 0xc670 ≤ o ∧ o < 0xcaa0 := by decide)
    (hi : i ≠ .system false 0#16 := by decide) :
    Reach k E (sts E R V M pc ps) Q :=
  step pc o i eff (fun b _ => st (E b) (R' b) (V' b) (M' b) pc' (ps' b)) hdec ha ho h4 hi
    (hE.good hc) (fun _ => rfl) (hE.ne o ha ho'.1 ho'.2) hx he hcl h

/-! ## Loads and stores -/

def wbR (R : RegFile) : Option (BitVec 5 × BitVec 64) → RegFile
  | none => R
  | some (n, v) => R.write n v

def wbO : Option (BitVec 5 × BitVec 64) → Option (Reg × BitVec 64)
  | none => none
  | some (n, v) => some (.gpr n, v)

def okWb : Option (BitVec 5 × BitVec 64) → Bool
  | none => true
  | some (n, _) => n != 31#5

theorem evalAddrMode_st (e : State) (R : RegFile) (V : VRegFile) (M : Memory) (pc : BitVec 64)
    (ps : PState) (n : BitVec 5) (hn : (n == 31#5) = false) :
    (st e R V M pc ps).readReg64 (.gpr n) = R.read n := by
  simp [CpuState.readReg64, st, hn]

theorem al_gpr (s : State) (addr : AddrMode) (h : ∃ n, addr.baseReg = .gpr n) :
    checkAddrSPAligned s addr = true := by
  obtain ⟨n, h⟩ := h
  unfold checkAddrSPAligned checkRegSPAligned
  rw [h]

theorem writeReg64_st (e : State) (R : RegFile) (V : VRegFile) (M : Memory) (pc : BitVec 64)
    (ps : PState) (d : BitVec 5) (hd : (d == 31#5) = false) (v : BitVec 64) :
    (st e R V M pc ps).writeReg64 (.gpr d) v = st e (R.write d v) V M pc ps := by
  simp [CpuState.writeReg64, st, hd]

/-- A single load. -/
theorem sLd (hE : Env E) (hc : ∀ b, Code (M b)) (o : Nat) (w : Width) (sz : MemWidth)
    (d : BitVec 5) (addr : AddrMode) (ea : BitVec 64) (wb : Option (BitVec 5 × BitVec 64))
    (R' : Bool → RegFile) (pc' : BitVec 64)
    (hdec : decode (word o) = some (.ldr w sz false (.gpr d) addr))
    (hal : ∃ n, addr.baseReg = .gpr n)
    (hea : ∀ b, evalAddrMode (st (E b) (R b) (V b) (M b) pc (ps b)) addr = (ea, wbO wb))
    (hr : ∀ b, (M b).canRead ea sz.bytes = true)
    (hR : ∀ b, R' b = (wbR (R b) wb).write d (ldVal w ((M b).readSized sz false ea)))
    (hpc' : pc' = pc + 4#64)
    (h : Reach k E (sts E R' V M pc' ps) Q)
    (hd : (d == 31#5) = false := by decide) (hwb : okWb wb = true := by rfl)
    (ha : pc = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide)
    (ho' : 0xc670 ≤ o ∧ o < 0xcaa0 := by decide) :
    Reach k E (sts E R V M pc ps) Q := by
  refine sM hE hc o _ [.memRead ea sz.bytes] pc' R' ps V M hdec (fun b => ?_) (fun b => ?_)
    (clean_read _ _) h ha ho h4 ho' (by simp)
  · simp only [execInstPure, execLdr, al_gpr _ _ hal, hea b, Bool.not_true, Bool.false_eq_true,
      if_false]
    have e : (st (E b) (R b) (V b) (M b) pc (ps b)).mem = M b := rfl
    rw [e, hr b, hR b, hpc']
    simp only [Bool.not_true, Bool.false_eq_true, if_false]
    rcases wb with _ | ⟨n, v⟩
    · simp only [wbO, wbR, CpuState.writeReg, writeReg64_st _ _ _ _ _ _ _ hd]
      cases w <;> rfl
    · have hn : (n == 31#5) = false := by simpa [okWb] using hwb
      simp only [wbO, wbR, CpuState.writeReg, writeReg64_st _ _ _ _ _ _ _ hd,
        writeReg64_st _ _ _ _ _ _ _ hn]
      cases w <;> rfl
  · exact eff_ldr _ _ w sz _ addr ea (hE.dit b) (al_gpr _ _ hal) (by rw [hea b]) (hr b)

theorem sSt (hE : Env E) (hc : ∀ b, Code (M b)) (o : Nat) (sz : MemWidth)
    (t : BitVec 5) (addr : AddrMode) (ea : BitVec 64) (wb : Option (BitVec 5 × BitVec 64))
    (R' : Bool → RegFile) (M' : Bool → Memory) (pc' : BitVec 64)
    (hdec : decode (word o) = some (.str sz (.gpr t) addr))
    (hal : ∃ n, addr.baseReg = .gpr n)
    (hea : ∀ b, evalAddrMode (st (E b) (R b) (V b) (M b) pc (ps b)) addr = (ea, wbO wb))
    (hw : ∀ b, RwN (M b) ea sz.bytes)
    (hR : ∀ b, R' b = wbR (R b) wb)
    (hM : ∀ b, M' b = (M b).writeSized sz ea ((R b).read t))
    (hpc' : pc' = pc + 4#64)
    (h : Reach k E (sts E R' V M' pc' ps) Q)
    (ht : (t == 31#5) = false := by decide) (hwb : okWb wb = true := by rfl)
    (ha : pc = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide)
    (ho' : 0xc670 ≤ o ∧ o < 0xcaa0 := by decide) :
    Reach k E (sts E R V M pc ps) Q := by
  have cw : ∀ b, (M b).canWrite ea sz.bytes = true := fun b => canWrite_rw (hw b)
  refine sM hE hc o _ [.memWrite ea sz.bytes] pc' R' ps V M' hdec (fun b => ?_) (fun b => ?_)
    (clean_write _ _) h ha ho h4 ho' (by simp)
  · have e : (st (E b) (R b) (V b) (M b) pc (ps b)).mem = M b := rfl
    have v : (st (E b) (R b) (V b) (M b) pc (ps b)).readReg64 (.gpr t) = (R b).read t :=
      evalAddrMode_st _ _ _ _ _ _ _ ht
    simp only [execInstPure, execStr, al_gpr _ _ hal, hea b, Bool.not_true, Bool.false_eq_true,
      if_false, v]
    rw [e, cw b]
    have s : (st (E b) (R b) (V b) (M b) pc (ps b)).setMem ((M b).writeSized sz ea ((R b).read t))
        = st (E b) (R b) (V b) (M' b) pc (ps b) := by rw [hM b]; rfl
    simp only [Bool.not_true, Bool.false_eq_true, if_false, s]
    rw [hR b, hpc']
    rcases wb with _ | ⟨n, v⟩
    · rfl
    · have hn : (n == 31#5) = false := by simpa [okWb] using hwb
      simp only [wbO, wbR, writeReg64_st _ _ _ _ _ _ _ hn]
      rfl
  · have e : (st (E b) (R b) (V b) (M b) pc (ps b)).mem = M b := rfl
    have d : (st (E b) (R b) (V b) (M b) pc (ps b)).dit = true := hE.dit b
    simp only [instEffects, d, isDitCovered, Bool.and_true, if_true, instEffectsBase,
      al_gpr _ _ hal, hea b, e, cw b, Bool.not_true, Bool.false_eq_true, if_false]

theorem sLdp (hE : Env E) (hc : ∀ b, Code (M b)) (o : Nat) (d1 d2 : BitVec 5)
    (addr : AddrMode) (ea : BitVec 64) (wb : Option (BitVec 5 × BitVec 64))
    (R' : Bool → RegFile) (pc' : BitVec 64)
    (hdec : decode (word o) = some (.ldp .W64 false (.gpr d1) (.gpr d2) addr))
    (hal : ∃ n, addr.baseReg = .gpr n)
    (hea : ∀ b, evalAddrMode (st (E b) (R b) (V b) (M b) pc (ps b)) addr = (ea, wbO wb))
    (hr1 : ∀ b, (M b).canRead ea 8 = true) (hr2 : ∀ b, (M b).canRead (ea + 8#64) 8 = true)
    (hR : ∀ b, R' b = ((wbR (R b) wb).write d1 ((M b).read64 ea)).write d2 ((M b).read64 (ea + 8#64)))
    (hpc' : pc' = pc + 4#64)
    (h : Reach k E (sts E R' V M pc' ps) Q)
    (h1 : (d1 == 31#5) = false := by decide) (h2 : (d2 == 31#5) = false := by decide)
    (hwb : okWb wb = true := by rfl)
    (ha : pc = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide)
    (ho' : 0xc670 ≤ o ∧ o < 0xcaa0 := by decide) :
    Reach k E (sts E R V M pc ps) Q := by
  refine sM hE hc o _ [.memRead ea 8, .memRead (ea + 8#64) 8] pc' R' ps V M hdec (fun b => ?_)
    (fun b => ?_) (clean_read2 _ _ _ _) h ha ho h4 ho' (by simp)
  · have e : (st (E b) (R b) (V b) (M b) pc (ps b)).mem = M b := rfl
    simp only [execInstPure, execLdp, al_gpr _ _ hal, hea b, Bool.not_true, Bool.false_eq_true,
      if_false, MemWidth.bytes, e, hr1 b, hr2 b, Bool.and_self]
    rw [hR b, hpc']
    rcases wb with _ | ⟨n, v⟩
    · simp only [wbO, wbR, Mem.readSized, CpuState.writeReg, writeReg64_st _ _ _ _ _ _ _ h1,
        writeReg64_st _ _ _ _ _ _ _ h2]
      rfl
    · have hn : (n == 31#5) = false := by simpa [okWb] using hwb
      simp only [wbO, wbR, Mem.readSized, CpuState.writeReg, writeReg64_st _ _ _ _ _ _ _ h1,
        writeReg64_st _ _ _ _ _ _ _ h2, writeReg64_st _ _ _ _ _ _ _ hn]
      rfl
  · have e : (st (E b) (R b) (V b) (M b) pc (ps b)).mem = M b := rfl
    have d : (st (E b) (R b) (V b) (M b) pc (ps b)).dit = true := hE.dit b
    simp only [instEffects, d, isDitCovered, Bool.and_true, if_true, instEffectsBase,
      al_gpr _ _ hal, hea b, e, pairMemWidth, MemWidth.bytes, hr1 b, hr2 b, Bool.and_self,
      Bool.not_true, Bool.false_eq_true, if_false]

theorem sStp (hE : Env E) (hc : ∀ b, Code (M b)) (o : Nat) (t1 t2 : BitVec 5)
    (addr : AddrMode) (ea : BitVec 64) (wb : Option (BitVec 5 × BitVec 64))
    (R' : Bool → RegFile) (M' : Bool → Memory) (pc' : BitVec 64)
    (hdec : decode (word o) = some (.stp .W64 (.gpr t1) (.gpr t2) addr))
    (hal : ∃ n, addr.baseReg = .gpr n)
    (hea : ∀ b, evalAddrMode (st (E b) (R b) (V b) (M b) pc (ps b)) addr = (ea, wbO wb))
    (hw1 : ∀ b, RwN (M b) ea 8) (hw2 : ∀ b, RwN (M b) (ea + 8#64) 8)
    (hR : ∀ b, R' b = wbR (R b) wb)
    (hM : ∀ b, M' b = ((M b).write64 ea ((R b).read t1)).write64 (ea + 8#64) ((R b).read t2))
    (hpc' : pc' = pc + 4#64)
    (h : Reach k E (sts E R' V M' pc' ps) Q)
    (h1 : (t1 == 31#5) = false := by decide) (h2 : (t2 == 31#5) = false := by decide)
    (hwb : okWb wb = true := by rfl)
    (ha : pc = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide)
    (ho' : 0xc670 ≤ o ∧ o < 0xcaa0 := by decide) :
    Reach k E (sts E R V M pc ps) Q := by
  have c1 : ∀ b, (M b).canWrite ea 8 = true := fun b => canWrite_rw (hw1 b)
  have c2 : ∀ b, (M b).canWrite (ea + 8#64) 8 = true := fun b => canWrite_rw (hw2 b)
  refine sM hE hc o _ [.memWrite ea 8, .memWrite (ea + 8#64) 8] pc' R' ps V M' hdec (fun b => ?_)
    (fun b => ?_) (clean_write2 _ _ _ _) h ha ho h4 ho' (by simp)
  · have e : (st (E b) (R b) (V b) (M b) pc (ps b)).mem = M b := rfl
    have v1 : (st (E b) (R b) (V b) (M b) pc (ps b)).readReg64 (.gpr t1) = (R b).read t1 :=
      evalAddrMode_st _ _ _ _ _ _ _ h1
    have v2 : (st (E b) (R b) (V b) (M b) pc (ps b)).readReg64 (.gpr t2) = (R b).read t2 :=
      evalAddrMode_st _ _ _ _ _ _ _ h2
    simp only [execInstPure, execStp, al_gpr _ _ hal, hea b, Bool.not_true, Bool.false_eq_true,
      if_false, MemWidth.bytes, e, c1 b, c2 b, Bool.and_self, v1, v2, Mem.writeSized]
    have s : (st (E b) (R b) (V b) (M b) pc (ps b)).setMem
        (((M b).write64 ea ((R b).read t1)).write64 (ea + 8#64) ((R b).read t2))
        = st (E b) (R b) (V b) (M' b) pc (ps b) := by rw [hM b]; rfl
    rw [s, hR b, hpc']
    rcases wb with _ | ⟨n, v⟩
    · rfl
    · have hn : (n == 31#5) = false := by simpa [okWb] using hwb
      simp only [wbO, wbR, writeReg64_st _ _ _ _ _ _ _ hn]
      rfl
  · have e : (st (E b) (R b) (V b) (M b) pc (ps b)).mem = M b := rfl
    have d : (st (E b) (R b) (V b) (M b) pc (ps b)).dit = true := hE.dit b
    simp only [instEffects, d, isDitCovered, Bool.and_true, if_true, instEffectsBase,
      al_gpr _ _ hal, hea b, e, pairMemWidth, MemWidth.bytes, c1 b, c2 b, Bool.and_self,
      Bool.not_true, Bool.false_eq_true, if_false]

/-! ## Address modes -/

variable {e : State} {Rr : RegFile} {Vv : VRegFile} {Mm : Memory} {p : BitVec 64} {q : PState}

theorem am_off (n : BitVec 5) (off : BitVec 64) (hn : (n == 31#5) = false) :
    evalAddrMode (st e Rr Vv Mm p q) (.Offset (.gpr n) off) = (Rr.read n + off, wbO none) := by
  simp only [evalAddrMode, evalAddrMode_st _ _ _ _ _ _ _ hn, wbO]

theorem am_un (n : BitVec 5) (off : BitVec 64) (hn : (n == 31#5) = false) :
    evalAddrMode (st e Rr Vv Mm p q) (.UnscaledOffset (.gpr n) off) = (Rr.read n + off, wbO none) := by
  simp only [evalAddrMode, evalAddrMode_st _ _ _ _ _ _ _ hn, wbO]

theorem am_pre (n : BitVec 5) (off : BitVec 64) (hn : (n == 31#5) = false) :
    evalAddrMode (st e Rr Vv Mm p q) (.PreIndex (.gpr n) off)
      = (Rr.read n + off, wbO (some (n, Rr.read n + off))) := by
  simp only [evalAddrMode, evalAddrMode_st _ _ _ _ _ _ _ hn, wbO]

theorem am_post (n : BitVec 5) (off : BitVec 64) (hn : (n == 31#5) = false) :
    evalAddrMode (st e Rr Vv Mm p q) (.PostIndex (.gpr n) off)
      = (Rr.read n, wbO (some (n, Rr.read n + off))) := by
  simp only [evalAddrMode, evalAddrMode_st _ _ _ _ _ _ _ hn, wbO]

theorem am_reg (n m : BitVec 5) (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    evalAddrMode (st e Rr Vv Mm p q) (.RegOffset (.gpr n) (.gpr m) .UXTX 0)
      = (Rr.read n + Rr.read m, wbO none) := by
  have : extendVal .W64 (Rr.read m) .UXTX 0 = Rr.read m := by
    simp [extendVal]
  simp only [evalAddrMode, evalAddrMode_st _ _ _ _ _ _ _ hn, evalAddrMode_st _ _ _ _ _ _ _ hm, this, wbO]

/-! ## Reading permissions -/

theorem canReadN {m : Memory} : ∀ (n : Nat) (a : BitVec 64),
    (∀ i, i < n → IsReadable m (a + BitVec.ofNat 64 i)) → m.canRead a n = true := by
  intro n a h
  unfold Mem.canRead
  have : m.allPerm (·.r) a n = true ∧ m.allMetaReadable a n = true := by
    induction n generalizing a with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih =>
      have h0 : IsReadable m a := by simpa using h 0 (by omega)
      obtain ⟨⟨q, hq, hr⟩, hm⟩ := h0
      have := ih (a + 1#64) (fun i hi => by
        have := h (i + 1) (by omega)
        rwa [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
          ← BitVec.ofNat_add, Nat.add_comm 1 i])
      unfold Mem.allPerm Mem.allMetaReadable
      rw [hq, this.1, this.2, hm]
      simp [hr]
  rw [this.1, this.2]; rfl

/-! ## Flags and arithmetic -/

theorem awc_add (x y : BitVec 64) : (AddWithCarry64 x y false).1 = x + y := by
  unfold AddWithCarry64
  apply BitVec.eq_of_toNat_eq
  simp only [Bool.false_eq_true, if_false, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.toNat_ofNat]
  have := x.isLt; have := y.isLt
  omega

theorem awc_sub (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).1 = x - y := by
  unfold AddWithCarry64
  apply BitVec.eq_of_toNat_eq
  simp only [if_true, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_sub, BitVec.toNat_not, BitVec.toNat_ofNat]
  have := x.isLt; have := y.isLt
  omega

def cmp64 (x y : BitVec 64) : PState := (AddWithCarry64 x (~~~y) true).2

theorem cmp64_z (x y : BitVec 64) : (cmp64 x y).z = decide (x = y) := by
  have : (cmp64 x y).z = ((AddWithCarry64 x (~~~y) true).1 == 0#64) := rfl
  rw [this, awc_sub]
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq]
  exact BitVec.sub_eq_iff_eq_add.trans (by rw [BitVec.zero_add])

theorem cmp64_c (x y : BitVec 64) : (cmp64 x y).c = decide (y.toNat ≤ x.toNat) := by
  have : (cmp64 x y).c
      = ((1#65 : BitVec 65) + ((~~~y).zeroExtend 65 + x.zeroExtend 65)).msb := rfl
  rw [this, BitVec.msb_eq_decide, decide_eq_decide]
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_not, BitVec.toNat_ofNat]
  have := x.isLt; have := y.isLt
  omega

def cmp32 (x y : BitVec 32) : PState := (AddWithCarry32 x (~~~y) true).2

theorem awc_sub32 (x y : BitVec 32) : (AddWithCarry32 x (~~~y) true).1 = x - y := by
  unfold AddWithCarry32
  apply BitVec.eq_of_toNat_eq
  simp only [if_true, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_sub, BitVec.toNat_not, BitVec.toNat_ofNat]
  have := x.isLt; have := y.isLt
  omega

theorem cmp32_z (x y : BitVec 32) : (cmp32 x y).z = decide (x = y) := by
  have : (cmp32 x y).z = ((AddWithCarry32 x (~~~y) true).1 == 0#32) := rfl
  rw [this, awc_sub32]
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq]
  exact BitVec.sub_eq_iff_eq_add.trans (by rw [BitVec.zero_add])

/-! ## Memory written -/

theorem code_of_wrote {A : BitVec 64 → Prop} {m m' : Memory} (hc : Code m)
    (ha : ∀ a, A a → IsRw m a) (w : Wrote A m m') : Code m' := by
  intro i hi
  have h := hc i hi
  have nA : ¬ A (0x1001000#64 + BitVec.ofNat 64 i) := by
    intro hA
    have := (ha _ hA).1
    rw [h.1] at this
    exact absurd this (by decide)
  rw [w.perm, w.rd _ nA]
  exact h

end Q772
end

section
/-!
# q772: the two entry states, and C strings
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

/-- The two runs' entry states, from the hypotheses of a leaf contract. -/
theorem mkRun {s1 s2 : State} {sec : Secrets} {entry : BitVec 64}
    (hrun1 : s1.status = .Running) (hlow : LowEq sec s1 s2) (hpc1 : s1.pc = entry)
    (hdit1 : s1.dit = true) (hdit2 : s2.dit = true)
    (hra1 : s1.regs.read 30 ∈ returnSites entry) (h30 : ¬ sec.regs 30)
    (hlo : ∀ r ∈ returnSites entry, r.toNat < 0x100d670 ∨ 0x100daa0 ≤ r.toNat) (hi1 : ImageLoaded s1) (hi2 : ImageLoaded s2) :
    ∃ E : Bool → State, E false = s1 ∧ E true = s2 ∧ Env E ∧ (∀ b, Code (E b).mem) ∧
      (∀ b, ImageLoaded (E b)) ∧ (∀ b, (E b).pc = entry) ∧
      (E false).regs.read 30 = (E true).regs.read 30 := by
  obtain ⟨E, hE⟩ : ∃ E : Bool → State, E = fun b => bif b then s2 else s1 := ⟨_, rfl⟩
  have E1 : E false = s1 := by rw [hE]; rfl
  have E2 : E true = s2 := by rw [hE]; rfl
  have both : ∀ {P : State → Prop}, P s1 → P s2 → ∀ b, P (E b) := by
    intro P a c b; cases b
    · rw [E1]; exact a
    · rw [E2]; exact c
  have hrun2 : s2.status = .Running := by
    have := hlow.2.2.2.2.2.2.2.2.2.2.2.2.2.1; rw [← this]; exact hrun1
  have hr : s2.regs.read 30 = s1.regs.read 30 := (hlow.1 30 h30).symm
  have hpc2 : s2.pc = entry := by
    have := hlow.2.2.2.2.2.2.2.2.1; rw [← this]; exact hpc1
  have lo1 := hlo _ hra1
  refine ⟨E, E1, E2, ⟨@both (fun s => s.status = .Running) hrun1 hrun2,
      @both (fun s => s.dit = true) hdit1 hdit2,
      @both (fun s => (s.regs.read 30).toNat < 0x100d670 ∨ 0x100daa0 ≤ (s.regs.read 30).toNat) lo1 (by rw [hr]; exact lo1)⟩,
    @both (fun s => Code s.mem) (code_of_loaded hi1) (code_of_loaded hi2),
    @both (fun s => ImageLoaded s) hi1 hi2,
    @both (fun s => s.pc = entry) hpc1 hpc2, by rw [E1, E2, hr]⟩

/-! ## C strings -/

theorem getD_readBytes (m : Memory) (a : BitVec 64) (n j : Nat) (h : j < n) :
    (readBytes m a n).getD j 0#8 = m.read8 (a + BitVec.ofNat 64 j) := by
  unfold readBytes
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
  rfl

/-- Byte `j` of the string `u` with its terminator. -/
def sb (u : List (BitVec 8)) (j : Nat) : BitVec 8 := (u ++ [0#8]).getD j 0#8

theorem sb_len (u : List (BitVec 8)) : sb u u.length = 0#8 := by
  simp [sb]

theorem sb_ne {u : List (BitVec 8)} (h : ∀ b ∈ u, b ≠ 0#8) {j : Nat} (hj : j < u.length) :
    sb u j ≠ 0#8 := by
  unfold sb
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
  exact h _ (List.getElem_mem hj)

theorem cstr_byte {m : Memory} {a : BitVec 64} {u : List (BitVec 8)} (h : CStrAt m a u) :
    ∀ j ≤ u.length, m.read8 (a + BitVec.ofNat 64 j) = sb u j := by
  intro j hj
  rw [← getD_readBytes m a (u.length + 1) j (by omega), h.2.2.1]
  rfl

/-- A string is determined by its bytes. -/
theorem str_ext {u v : List (BitVec 8)} (hu : ∀ b ∈ u, b ≠ 0#8) (hv : ∀ b ∈ v, b ≠ 0#8)
    (h : ∀ j, j ≤ u.length → sb v j = sb u j) : u = v := by
  have h1 : v.length ≤ u.length := by
    refine Nat.le_of_not_lt fun hc => ?_
    exact sb_ne hv hc ((h u.length (Nat.le_refl _)).trans (sb_len u))
  have h2 : u.length ≤ v.length := by
    refine Nat.le_of_not_lt fun hc => ?_
    have := h v.length (by omega)
    rw [sb_len] at this
    exact sb_ne hu hc this.symm
  have hl : u.length = v.length := by omega
  refine List.ext_getElem hl (fun i hi hi' => ?_)
  have := h i (by omega)
  unfold sb at this
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi,
    List.getElem?_append_left hi', List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi'] at this
  exact this.symm

theorem cstr_unique {m : Memory} {a : BitVec 64} {u v : List (BitVec 8)} (hu : CStrAt m a u)
    (hv : CStrAt m a v) : u = v := by
  have hl : v.length ≤ u.length := by
    refine Nat.le_of_not_lt fun hc => ?_
    have e := cstr_byte hv u.length (by omega)
    rw [cstr_byte hu _ (Nat.le_refl _), sb_len] at e
    exact sb_ne hv.2.1 hc e.symm
  have hl' : u.length ≤ v.length := by
    refine Nat.le_of_not_lt fun hc => ?_
    have e := cstr_byte hu v.length (by omega)
    rw [cstr_byte hv _ (Nat.le_refl _), sb_len] at e
    exact sb_ne hu.2.1 hc e.symm
  refine str_ext hu.2.1 hv.2.1 (fun j hj => ?_)
  rw [← cstr_byte hu j hj, ← cstr_byte hv j (by omega)]

/-- The two runs' strings at a public address are the same. -/
theorem cstr_pair {sec : Secrets} {s1 s2 : State} {a : BitVec 64} {u u2 : List (BitVec 8)}
    (hlow : LowEq sec s1 s2) (h1 : CStrAt s1.mem a u) (hp : BufPublic sec (a, u.length + 1))
    (h2 : CStrAt s2.mem a u2) : CStrAt s2.mem a u := by
  have he : ∀ j ≤ u.length, s2.mem.read8 (a + BitVec.ofNat 64 j) = sb u j := by
    intro j hj
    have ha := h1.1
    have hin : InBuf (a, u.length + 1) (a + BitVec.ofNat 64 j) := by
      show a.toNat ≤ _ ∧ _ < a.toNat + (u.length + 1)
      rw [toNat_add_of _ _ (by omega)]
      omega
    rw [← hlow.2.2.2.2.2.2.1 _ (hp _ hin)]
    exact cstr_byte h1 j hj
  have e : u2 = u := by
    have hl : u2.length ≤ u.length := by
      refine Nat.le_of_not_lt fun hc => ?_
      have e := cstr_byte h2 u.length (by omega)
      rw [he _ (Nat.le_refl _), sb_len] at e
      exact sb_ne h2.2.1 hc e.symm
    have hl' : u.length ≤ u2.length := by
      refine Nat.le_of_not_lt fun hc => ?_
      have e := he u2.length (by omega)
      rw [cstr_byte h2 _ (Nat.le_refl _), sb_len] at e
      exact sb_ne h1.2.1 hc e.symm
    refine str_ext h2.2.1 h1.2.1 (fun j hj => ?_)
    rw [← cstr_byte h2 j hj, he j (by omega)]
  exact e ▸ h2

/-! ## Byte values in registers -/

def zb (v : BitVec 8) : BitVec 64 := v.zeroExtend 64

theorem ld_b (m : Memory) (a : BitVec 64) :
    ldVal .W32 (m.readSized .B8 false a) = zb (m.read8 a) := by
  show (((m.read8 a).zeroExtend 64).truncate 32).zeroExtend 64 = _
  apply BitVec.eq_of_toNat_eq
  simp only [zb, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
  have := (m.read8 a).isLt; omega

theorem tr_zb (v : BitVec 8) : (zb v).truncate 32 = v.zeroExtend 32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [zb, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
  have := v.isLt; omega

theorem zx32_inj (x y : BitVec 8) : (x.zeroExtend 32 = y.zeroExtend 32) ↔ x = y := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth] at this
    have := x.isLt; have := y.isLt
    exact BitVec.eq_of_toNat_eq (by omega)
  · rintro rfl; rfl

theorem zx32_sub_eq_zero (x y : BitVec 8) :
    (x.zeroExtend 32 - y.zeroExtend 32 = 0#32) ↔ x = y := by
  rw [BitVec.sub_eq_iff_eq_add, BitVec.zero_add, zx32_inj]

end Q772
end

section
/-!
# q772: register and control-flow instructions on explicit states
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

variable {e : State} {R : RegFile} {V : VRegFile} {M : Memory} {pc : BitVec 64} {ps : PState}
  {d n m : BitVec 5}

theorem rr64 (h : (n == 31#5) = false) :
    (st e R V M pc ps).readReg .W64 (.gpr n) = R.read n :=
  evalAddrMode_st _ _ _ _ _ _ _ h

theorem rr32 (h : (n == 31#5) = false) :
    (st e R V M pc ps).readReg .W32 (.gpr n) = ((R.read n).truncate 32).zeroExtend 64 := by
  show (((st e R V M pc ps).readReg64 (.gpr n)).truncate 32).zeroExtend 64 = _
  rw [evalAddrMode_st _ _ _ _ _ _ _ h]

theorem rr64z : (st e R V M pc ps).readReg .W64 .xzr = 0#64 := rfl
theorem rr32z : (st e R V M pc ps).readReg .W32 .xzr = 0#64 := rfl

theorem wr64 (h : (d == 31#5) = false) (v : BitVec 64) :
    (st e R V M pc ps).writeReg .W64 (.gpr d) v = st e (R.write d v) V M pc ps :=
  writeReg64_st _ _ _ _ _ _ _ h _

theorem wr32 (h : (d == 31#5) = false) (v : BitVec 64) :
    (st e R V M pc ps).writeReg .W32 (.gpr d) v
      = st e (R.write d ((v.truncate 32).zeroExtend 64)) V M pc ps :=
  writeReg64_st _ _ _ _ _ _ _ h _

theorem wr64z (w : Width) (v : BitVec 64) :
    (st e R V M pc ps).writeReg w .xzr v = st e R V M pc ps := rfl

theorem adv : (st e R V M pc ps).advancePC = st e R V M (pc + 4#64) ps := rfl
theorem setps (q : PState) : (st e R V M pc ps).setPState q = st e R V M pc q := rfl
theorem setpc (q : BitVec 64) : (st e R V M pc ps).setPC q = st e R V M q ps := rfl

theorem sh0 (v : BitVec 64) : shiftVal .W64 v .LSL 0 = v := by
  show v <<< (0 % 64) = v
  simp

theorem tz32 (x : BitVec 32) : (x.zeroExtend 64).truncate 32 = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
  have := x.isLt; omega

theorem sh0w (x : BitVec 32) : shiftVal .W32 (x.zeroExtend 64) .LSL 0 = x.zeroExtend 64 := by
  show (shift32 ((x.zeroExtend 64).truncate 32) .LSL 0).zeroExtend 64 = _
  rw [tz32]
  simp [shift32]

/-! ## 64-bit arithmetic -/

theorem x_addImm (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) (imm : BitVec 12) :
    execInstPure (.addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false) (st e R V M pc ps)
      = st e (R.write d (R.read n + imm.zeroExtend 64)) V M (pc + 4#64) ps := by
  simp only [execInstPure, execAddSubImm, rr64 hn, evalAddSub, awc_add, Bool.false_eq_true,
    if_false, wr64 hd, adv]

theorem x_subImm (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) (imm : BitVec 12) :
    execInstPure (.addSubImm .W64 .SUB (.gpr d) (.gpr n) imm false) (st e R V M pc ps)
      = st e (R.write d (R.read n - imm.zeroExtend 64)) V M (pc + 4#64) ps := by
  simp only [execInstPure, execAddSubImm, rr64 hn, evalAddSub, awc_sub, Bool.false_eq_true,
    if_false, if_true, wr64 hd, adv]

theorem x_subsImm (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) (imm : BitVec 12) :
    execInstPure (.addSubImm .W64 .SUBS (.gpr d) (.gpr n) imm false) (st e R V M pc ps)
      = st e (R.write d (R.read n - imm.zeroExtend 64)) V M (pc + 4#64)
          (cmp64 (R.read n) (imm.zeroExtend 64)) := by
  simp only [execInstPure, execAddSubImm, rr64 hn, evalAddSub, awc_sub, Bool.false_eq_true,
    if_false, if_true, wr64 hd, adv, setps]
  rfl

theorem x_cmpImm (hn : (n == 31#5) = false) (imm : BitVec 12) :
    execInstPure (.addSubImm .W64 .SUBS .xzr (.gpr n) imm false) (st e R V M pc ps)
      = st e R V M (pc + 4#64) (cmp64 (R.read n) (imm.zeroExtend 64)) := by
  simp only [execInstPure, execAddSubImm, rr64 hn, evalAddSub, Bool.false_eq_true,
    if_false, if_true, wr64z, adv, setps]
  rfl

theorem x_addReg (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr m) .LSL 0) (st e R V M pc ps)
      = st e (R.write d (R.read n + R.read m)) V M (pc + 4#64) ps := by
  simp only [execInstPure, execAddSubShift, rr64 hn, rr64 hm, sh0, evalAddSub, awc_add,
    Bool.false_eq_true, if_false, wr64 hd, adv]

theorem x_subReg (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .SUB (.gpr d) (.gpr n) (.gpr m) .LSL 0) (st e R V M pc ps)
      = st e (R.write d (R.read n - R.read m)) V M (pc + 4#64) ps := by
  simp only [execInstPure, execAddSubShift, rr64 hn, rr64 hm, sh0, evalAddSub, awc_sub,
    Bool.false_eq_true, if_false, if_true, wr64 hd, adv]

theorem x_cmpReg (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr m) .LSL 0) (st e R V M pc ps)
      = st e R V M (pc + 4#64) (cmp64 (R.read n) (R.read m)) := by
  simp only [execInstPure, execAddSubShift, rr64 hn, rr64 hm, sh0, evalAddSub,
    Bool.false_eq_true, if_false, if_true, wr64z, adv, setps]
  rfl

/-! ## 32-bit -/

theorem x_cmpReg32 (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W32 .SUBS .xzr (.gpr n) (.gpr m) .LSL 0) (st e R V M pc ps)
      = st e R V M (pc + 4#64) (cmp32 ((R.read n).truncate 32) ((R.read m).truncate 32)) := by
  simp only [execInstPure, execAddSubShift, rr32 hn, rr32 hm, sh0w, evalAddSub, tz32,
    Bool.false_eq_true, if_false, if_true, wr64z, adv, setps]
  rfl

theorem x_subReg32 (hd : (d == 31#5) = false) (hn : (n == 31#5) = false)
    (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W32 .SUB (.gpr d) (.gpr n) (.gpr m) .LSL 0) (st e R V M pc ps)
      = st e (R.write d (((R.read n).truncate 32 - (R.read m).truncate 32).zeroExtend 64)) V M
          (pc + 4#64) ps := by
  simp only [execInstPure, execAddSubShift, rr32 hn, rr32 hm, sh0w, evalAddSub, tz32, awc_sub32,
    Bool.false_eq_true, if_false, if_true, wr32 hd, adv]

theorem x_movz0 (w : Width) (hd : (d == 31#5) = false) :
    execInstPure (.moveWide w .MOVZ (.gpr d) 0#16 0) (st e R V M pc ps)
      = st e (R.write d 0#64) V M (pc + 4#64) ps := by
  cases w
  · simp only [execInstPure, execMoveWide, wr32 hd, adv]; rfl
  · simp only [execInstPure, execMoveWide, wr64 hd, adv]; rfl

theorem x_mov (hd : (d == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.logicalShift .W64 .ORR (.gpr d) .xzr (.gpr m) .LSL 0) (st e R V M pc ps)
      = st e (R.write d (R.read m)) V M (pc + 4#64) ps := by
  simp only [execInstPure, execLogicalShift, rr64z, rr64 hm, sh0, evalLogical,
    Bool.false_eq_true, if_false, BitVec.zero_or, wr64 hd, adv]

/-! ## Control flow -/

theorem x_b (off : BitVec 64) :
    execInstPure (.b off) (st e R V M pc ps) = st e R V M (pc + off) ps := rfl

theorem x_ret (hn : (n == 31#5) = false) :
    execInstPure (.ret (.gpr n)) (st e R V M pc ps) = st e R V M (R.read n) ps := by
  simp only [execInstPure, evalAddrMode_st _ _ _ _ _ _ _ hn, setpc]

theorem x_bcond (c : CondCode) (off t : BitVec 64)
    (h : (if ConditionHolds c ps then pc + off else pc + 4#64) = t) :
    execInstPure (.bCond c off) (st e R V M pc ps) = st e R V M t ps := by
  subst h
  have : (st e R V M pc ps).pstate = ps := rfl
  simp only [execInstPure, this]
  split <;> rfl

theorem x_cbz32 (hn : (n == 31#5) = false) (nz : Bool) (off t : BitVec 64)
    (h : (if ((R.read n).truncate 32 == 0#32) != nz then pc + off else pc + 4#64) = t) :
    execInstPure (.cbz .W32 nz (.gpr n) off) (st e R V M pc ps) = st e R V M t ps := by
  subst h
  have z : (((R.read n).truncate 32).zeroExtend 64 == 0#64) = ((R.read n).truncate 32 == 0#32) := by
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq]
    constructor
    · intro h
      have := congrArg (fun x => x.truncate 32) h
      simp only [tz32] at this
      exact this.trans rfl
    · intro h; rw [h]; rfl
  simp only [execInstPure, rr32 hn, z]
  cases nz <;> cases ((R.read n).truncate 32 == 0#32) <;> rfl

theorem x_cbz64 (hn : (n == 31#5) = false) (nz : Bool) (off t : BitVec 64)
    (h : (if (R.read n == 0#64) != nz then pc + off else pc + 4#64) = t) :
    execInstPure (.cbz .W64 nz (.gpr n) off) (st e R V M pc ps) = st e R V M t ps := by
  subst h
  simp only [execInstPure, rr64 hn]
  cases nz <;> cases (R.read n == 0#64) <;> rfl

theorem x_tbz (w : Width) (hn : (n == 31#5) = false) (nz : Bool) (bit : Nat) (off t : BitVec 64)
    (h : (if (R.read n).getLsbD bit == nz then pc + off else pc + 4#64) = t) :
    execInstPure (.tbz w nz (.gpr n) bit off) (st e R V M pc ps) = st e R V M t ps := by
  subst h
  simp only [execInstPure, evalAddrMode_st _ _ _ _ _ _ _ hn]
  split <;> rfl

theorem x_cmpImm32 (hn : (n == 31#5) = false) (imm : BitVec 12) :
    execInstPure (.addSubImm .W32 .SUBS .xzr (.gpr n) imm false) (st e R V M pc ps)
      = st e R V M (pc + 4#64) (cmp32 ((R.read n).truncate 32) ((imm.zeroExtend 64).truncate 32)) := by
  simp only [execInstPure, execAddSubImm, rr32 hn, evalAddSub, tz32,
    Bool.false_eq_true, if_false, if_true, wr64z, adv, setps]
  rfl

theorem x_ccmp32 (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) (nzcv : BitVec 4)
    (c : CondCode) (q : PState)
    (h : (if ConditionHolds c ps then cmp32 ((R.read n).truncate 32) ((R.read m).truncate 32)
      else PState.ofBits4 nzcv) = q) :
    execInstPure (.condCompareReg .W32 true (.gpr n) (.gpr m) nzcv c) (st e R V M pc ps)
      = st e R V M (pc + 4#64) q := by
  subst h
  have p : (st e R V M pc ps).pstate = ps := rfl
  simp only [execInstPure, execCondCompare, p, rr32 hn, rr32 hm, evalAddSub, tz32,
    Bool.false_eq_true, if_false, if_true]
  split <;> rfl

/-- `cset w_d, cond` (`csinc w_d, wzr, wzr, !cond`). -/
theorem x_csinc32 (hd : (d == 31#5) = false) (c : CondCode) (v : BitVec 64)
    (h : (if ConditionHolds c ps then 0#64 else 1#64) = v) :
    execInstPure (.condSelect .W32 .CSINC (.gpr d) .xzr .xzr c) (st e R V M pc ps)
      = st e (R.write d v) V M (pc + 4#64) ps := by
  subst h
  have p : (st e R V M pc ps).pstate = ps := rfl
  simp only [execInstPure, execCondSelect, p, rr32z]
  rw [wr32 hd, adv]
  split <;> rfl

theorem x_csel32 (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) (c : CondCode) (v : BitVec 64)
    (h : (if ConditionHolds c ps then ((R.read n).truncate 32).zeroExtend 64 else 0#64) = v) :
    execInstPure (.condSelect .W32 .CSEL (.gpr d) (.gpr n) .xzr c) (st e R V M pc ps)
      = st e (R.write d v) V M (pc + 4#64) ps := by
  subst h
  have p : (st e R V M pc ps).pstate = ps := rfl
  simp only [execInstPure, execCondSelect, p, rr32z, rr32 hn]
  rw [wr32 hd, adv]
  split
  · rw [tz32]
  · rfl

end Q772
end

section
/-!
# q772: musl's `strcmp`
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

variable {k : State → State} {E : Bool → State} {Q : (Bool → State) → Prop}

/-- Registers above `x18` are as at entry. -/
def Hi (E : Bool → State) (R : Bool → RegFile) : Prop :=
  ∀ b (j : BitVec 5), 18 < j.toNat → (R b).read j = (E b).regs.read j

theorem Hi.write {E : Bool → State} {R : Bool → RegFile} (h : Hi E R) (d : BitVec 5)
    (v : Bool → BitVec 64) (hd : d.toNat ≤ 18) : Hi E (fun b => (R b).write d (v b)) :=
  fun b j hj => (hi_write _ _ _ _ hj hd).trans (h b j hj)

theorem rw_same (R : RegFile) (d : BitVec 5) (v : BitVec 64) : (R.write d v).read d = v := by
  rw [read_write, if_pos rfl]

theorem rw_ne (R : RegFile) {d j : BitVec 5} (v : BitVec 64) (h : (j == d) = false) :
    (R.write d v).read j = R.read j := by
  rw [read_write, if_neg (by simpa using h)]

theorem fr_st (e : State) (R : RegFile) (pc : BitVec 64) (ps : PState)
    (h : ∀ j : BitVec 5, 18 < j.toNat → R.read j = e.regs.read j) :
    Fr e (st e R e.vregs e.mem pc ps) :=
  ⟨h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The final states of a pure string comparison: the return, the result in `x0`. -/
def CmpPost (E : Bool → State) (res : BitVec 64) (T : Bool → State) : Prop :=
  (∀ b, Fr (E b) (T b)) ∧ (∀ b, (T b).mem = (E b).mem) ∧
    (∀ b, (T b).pc = (E false).regs.read 30) ∧ (∀ b, (T b).regs.read 0#5 = res)

/-- The return, from the `ret` instruction. -/
theorem cmp_ret (hE : Env E) (hc : ∀ b, Code (E b).mem) (h30 : ∀ b, (E b).regs.read 30 = (E false).regs.read 30)
    (o : Nat) (R : Bool → RegFile) (ps : Bool → PState) (res : BitVec 64) (pc : BitVec 64)
    (hdec : decode (word o) = some (.ret (.gpr 30#5))) (hHi : Hi E R)
    (h0 : ∀ b, (R b).read 0#5 = res)
    (hQ : ∀ T, CmpPost E res T → Q T)
    (ha : pc = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide)
    (ho' : 0xc670 ≤ o ∧ o < 0xcaa0 := by decide) :
    Reach k E (sts E R (fun b => (E b).vregs) (fun b => (E b).mem) pc ps) Q := by
  refine sA hE hc o (.ret (.gpr 30#5)) ((E false).regs.read 30) R ps (fun b => (E b).vregs) hdec
    (fun b => ?_) ?_ ha ho h4 ho'
  · rw [x_ret (by decide), hHi b 30#5 (by decide)]
    exact congrArg (fun t => st _ _ _ _ t _) (h30 b)
  · refine Reach.done (fun b => Or.inl ⟨hE.run b, (h30 b).symm, rfl⟩) (hQ _ ?_)
    exact ⟨fun b => fr_st _ _ _ _ (hHi b), fun _ => rfl, fun _ => rfl, h0⟩

theorem strcmp_loop (hE : Env E) (hc : ∀ b, Code (E b).mem)
    (h30 : ∀ b, (E b).regs.read 30 = (E false).regs.read 30)
    (a c : BitVec 64) (u v : List (BitVec 8))
    (hu : ∀ b, CStrAt (E b).mem a u) (hv : ∀ b, CStrAt (E b).mem c v)
    (hQ : ∀ T res, CmpPost E res T → (res.setWidth 32 = 0#32 ↔ u = v) → Q T) :
    ∀ m i, i + m = u.length + 1 → i ≤ v.length → i ≤ u.length →
      (∀ j < i, sb u j = sb v j) →
      ∀ (R : Bool → RegFile) (ps : Bool → PState), Hi E R →
        (∀ b, (R b).read 0#5 = a) → (∀ b, (R b).read 1#5 = c) →
        (∀ b, (R b).read 2#5 = BitVec.ofNat 64 i) →
        Reach k E (sts E R (fun b => (E b).vregs) (fun b => (E b).mem) 0x100da30#64 ps) Q := by
  intro m
  induction m with
  | zero => intro i h _ h'; omega
  | succ m ih =>
    intro i hmi hiv hiu heq R ps hHi h0 h1 h2
    have ra : ∀ b, (E b).mem.read8 (a + BitVec.ofNat 64 i) = sb u i := fun b => cstr_byte (hu b) i hiu
    have rc : ∀ b, (E b).mem.read8 (c + BitVec.ofNat 64 i) = sb v i := fun b => cstr_byte (hv b) i hiv
    -- ldrb w4, [x0, x2]
    obtain ⟨R1, hR1⟩ : ∃ R1 : Bool → RegFile, R1 = fun b => (R b).write 4#5 (zb (sb u i)) := ⟨_, rfl⟩
    refine sLd hE hc 0xca30 .W32 .B8 4#5 (.RegOffset (.gpr 0#5) (.gpr 2#5) .UXTX 0)
      (a + BitVec.ofNat 64 i) none R1 0x100da34#64 rfl ⟨_, rfl⟩
      (fun b => by rw [am_reg _ _ (by decide) (by decide), h0 b, h2 b])
      (fun b => canReadN 1 _ (fun j hj => by
        have : j = 0 := by omega
        subst this
        rw [show a + BitVec.ofNat 64 i + BitVec.ofNat 64 0 = a + BitVec.ofNat 64 i from BitVec.add_zero _]
        exact (hu b).2.2.2 i hiu))
      (fun b => by simp only [hR1, wbR, ld_b, ra b]) (by decide) ?_
    have hHi1 : Hi E R1 := hR1 ▸ hHi.write _ _ (by decide)
    -- ldrb w3, [x1, x2]
    obtain ⟨R2, hR2⟩ : ∃ R2 : Bool → RegFile, R2 = fun b => (R1 b).write 3#5 (zb (sb v i)) := ⟨_, rfl⟩
    refine sLd hE hc 0xca34 .W32 .B8 3#5 (.RegOffset (.gpr 1#5) (.gpr 2#5) .UXTX 0)
      (c + BitVec.ofNat 64 i) none R2 0x100da38#64 rfl ⟨_, rfl⟩
      (fun b => by
        rw [am_reg _ _ (by decide) (by decide), hR1]
        simp only [rw_ne _ _ (show (1#5 == 4#5) = false by decide),
          rw_ne _ _ (show (2#5 == 4#5) = false by decide), h1 b, h2 b])
      (fun b => canReadN 1 _ (fun j hj => by
        have : j = 0 := by omega
        subst this
        rw [show c + BitVec.ofNat 64 i + BitVec.ofNat 64 0 = c + BitVec.ofNat 64 i from BitVec.add_zero _]
        exact (hv b).2.2.2 i hiv))
      (fun b => by simp only [hR2, wbR, ld_b, rc b]) (by decide) ?_
    have hHi2 : Hi E R2 := hR2 ▸ hHi1.write _ _ (by decide)
    -- add x2, x2, #1
    obtain ⟨R3, hR3⟩ : ∃ R3 : Bool → RegFile,
        R3 = fun b => (R2 b).write 2#5 (BitVec.ofNat 64 (i + 1)) := ⟨_, rfl⟩
    refine sA hE hc 0xca38 (.addSubImm .W64 .ADD (.gpr 2#5) (.gpr 2#5) 1#12 false) 0x100da3c#64 R3 ps
      (fun b => (E b).vregs) rfl (fun b => ?_) ?_
    · rw [x_addImm (by decide) (by decide)]
      have e2 : (R2 b).read 2#5 = BitVec.ofNat 64 i := by
        rw [hR2, hR1]
        simp only [rw_ne _ _ (show (2#5 == 3#5) = false by decide),
          rw_ne _ _ (show (2#5 == 4#5) = false by decide), h2 b]
      rw [e2, hR3, show (BitVec.zeroExtend 64 (1#12)) = BitVec.ofNat 64 1 from rfl,
        ← BitVec.ofNat_add]
      rfl
    have hHi3 : Hi E R3 := hR3 ▸ hHi2.write _ _ (by decide)
    have v4 : ∀ b, (R3 b).read 4#5 = zb (sb u i) := fun b => by
      rw [hR3, hR2, hR1]
      simp only [rw_ne _ _ (show (4#5 == 2#5) = false by decide),
        rw_ne _ _ (show (4#5 == 3#5) = false by decide), rw_same]
    have v3 : ∀ b, (R3 b).read 3#5 = zb (sb v i) := fun b => by
      rw [hR3, hR2]
      simp only [rw_ne _ _ (show (3#5 == 2#5) = false by decide), rw_same]
    have v2 : ∀ b, (R3 b).read 2#5 = BitVec.ofNat 64 (i + 1) := fun b => by
      rw [hR3]; exact rw_same _ _ _
    have v0 : ∀ b, (R3 b).read 0#5 = a := fun b => by
      rw [hR3, hR2, hR1]
      simp only [rw_ne _ _ (show (0#5 == 2#5) = false by decide),
        rw_ne _ _ (show (0#5 == 3#5) = false by decide),
        rw_ne _ _ (show (0#5 == 4#5) = false by decide), h0 b]
    have v1 : ∀ b, (R3 b).read 1#5 = c := fun b => by
      rw [hR3, hR2, hR1]
      simp only [rw_ne _ _ (show (1#5 == 2#5) = false by decide),
        rw_ne _ _ (show (1#5 == 3#5) = false by decide),
        rw_ne _ _ (show (1#5 == 4#5) = false by decide), h1 b]
    -- cmp w4, w3
    obtain ⟨ps1, hps1⟩ : ∃ ps1 : Bool → PState,
        ps1 = fun _ => cmp32 ((sb u i).zeroExtend 32) ((sb v i).zeroExtend 32) := ⟨_, rfl⟩
    refine sA hE hc 0xca3c (.addSubShift .W32 .SUBS .xzr (.gpr 4#5) (.gpr 3#5) .LSL 0) 0x100da40#64 R3 ps1
      (fun b => (E b).vregs) rfl (fun b => ?_) ?_
    · rw [x_cmpReg32 (by decide) (by decide), v4 b, v3 b, tr_zb, tr_zb, hps1]
      rfl
    have zf : ∀ b, (ps1 b).z = decide (sb u i = sb v i) := fun b => by
      rw [hps1, cmp32_z]
      exact decide_eq_decide.mpr (zx32_inj _ _)
    -- the exit through `sub w0, w4, w3; ret`
    have exit : ∀ (R : Bool → RegFile) (ps : Bool → PState) (x y : BitVec 8), Hi E R →
        (∀ b, (R b).read 4#5 = zb x) → (∀ b, (R b).read 3#5 = zb y) → (x = y ↔ u = v) →
        Reach k E (sts E R (fun b => (E b).vregs) (fun b => (E b).mem) 0x100da4c#64 ps) Q := by
      intro R ps x y hHi h4 h3 hxy
      obtain ⟨res, hres⟩ : ∃ res : BitVec 64, res = (x.zeroExtend 32 - y.zeroExtend 32).zeroExtend 64 :=
        ⟨_, rfl⟩
      obtain ⟨R', hR'⟩ : ∃ R' : Bool → RegFile, R' = fun b => (R b).write 0#5 res := ⟨_, rfl⟩
      refine sA hE hc 0xca4c (.addSubShift .W32 .SUB (.gpr 0#5) (.gpr 4#5) (.gpr 3#5) .LSL 0)
        0x100da50#64 R' ps (fun b => (E b).vregs) rfl (fun b => ?_) ?_
      · rw [x_subReg32 (by decide) (by decide) (by decide), h4 b, h3 b, tr_zb, tr_zb, hR', hres]
        rfl
      have hHi' : Hi E R' := hR' ▸ hHi.write _ _ (by decide)
      refine cmp_ret hE hc h30 0xca50 R' ps res 0x100da50#64 rfl hHi'
        (fun b => by rw [hR']; exact rw_same _ _ _) (fun T hT => hQ T res hT ?_)
      have e : res.setWidth 32 = x.zeroExtend 32 - y.zeroExtend 32 := by rw [hres]; exact tz32 _
      rw [e, zx32_sub_eq_zero]
      exact hxy
    -- b.ne
    by_cases hne : sb u i = sb v i
    rotate_left
    · refine sA hE hc 0xca40 (.bCond .NE 0xc#64) 0x100da4c#64 R3 ps1 (fun b => (E b).vregs) rfl
        (fun b => x_bcond _ _ _ (by
          have : ConditionHolds .NE (ps1 b) = true := by
            show (!(ps1 b).z) = true
            rw [zf b]; simp [hne]
          rw [this]; rfl)) ?_
      refine exit R3 ps1 (sb u i) (sb v i) hHi3 v4 v3 ⟨fun h => absurd h hne, fun h => ?_⟩
      rw [h]
    refine sA hE hc 0xca40 (.bCond .NE 0xc#64) 0x100da44#64 R3 ps1 (fun b => (E b).vregs) rfl
      (fun b => x_bcond _ _ _ (by
        have : ConditionHolds .NE (ps1 b) = false := by
          show (!(ps1 b).z) = false
          rw [zf b]; simp [hne]
        rw [this]; rfl)) ?_
    have w3 : ∀ b, ((R3 b).read 3#5).truncate 32 = (sb v i).zeroExtend 32 := fun b => by
      rw [v3 b, tr_zb]
    -- cbnz w3
    by_cases hz : sb v i = 0#8
    · refine sA hE hc 0xca44 (.cbz .W32 true (.gpr 3#5) 0xffffffffffffffec#64) 0x100da48#64 R3 ps1
        (fun b => (E b).vregs) rfl
        (fun b => x_cbz32 (by decide) _ _ _ (by
          have : (((R3 b).read 3#5).truncate 32 == 0#32) = true := by
            rw [w3 b, hz]; rfl
          rw [this]; rfl)) ?_
      -- mov w4, #0
      obtain ⟨R4, hR4⟩ : ∃ R4 : Bool → RegFile, R4 = fun b => (R3 b).write 4#5 0#64 := ⟨_, rfl⟩
      refine sA hE hc 0xca48 (.moveWide .W32 .MOVZ (.gpr 4#5) 0#16 0) 0x100da4c#64 R4 ps1
        (fun b => (E b).vregs) rfl (fun b => by rw [x_movz0 _ (by decide), hR4]; rfl) ?_
      have hHi4 : Hi E R4 := hR4 ▸ hHi3.write _ _ (by decide)
      refine exit R4 ps1 0#8 (sb v i) hHi4 (fun b => by rw [hR4]; exact rw_same _ _ _)
        (fun b => by
          rw [hR4]
          simp only [rw_ne _ _ (show (3#5 == 4#5) = false by decide), v3 b])
        (iff_of_true hz.symm ?_)
      have hu0 : sb u i = 0#8 := hne.trans hz
      have e1 : i = u.length := by
        refine Nat.le_antisymm hiu (Nat.le_of_not_lt fun h => ?_)
        exact sb_ne (hu false).2.1 h hu0
      have e2 : i = v.length := by
        refine Nat.le_antisymm hiv (Nat.le_of_not_lt fun h => ?_)
        exact sb_ne (hv false).2.1 h hz
      refine str_ext (hu false).2.1 (hv false).2.1 (fun j hj => ?_)
      rcases Nat.lt_or_ge j i with h | h
      · exact (heq j h).symm
      · have : j = i := by omega
        rw [this]; exact hne.symm
    · refine sA hE hc 0xca44 (.cbz .W32 true (.gpr 3#5) 0xffffffffffffffec#64) 0x100da30#64 R3 ps1
        (fun b => (E b).vregs) rfl
        (fun b => x_cbz32 (by decide) _ _ _ (by
          have : (((R3 b).read 3#5).truncate 32 == 0#32) = false := by
            rw [w3 b, beq_eq_false_iff_ne]
            intro h
            exact hz ((zx32_inj _ 0#8).mp h)
          rw [this]; rfl)) ?_
      have hiv' : i < v.length := by
        refine Nat.lt_of_le_of_ne hiv (fun h => hz ?_)
        rw [h]; exact sb_len v
      have hiu' : i < u.length := by
        refine Nat.lt_of_le_of_ne hiu (fun h => hz ?_)
        rw [← hne, h]; exact sb_len u
      exact ih (i + 1) (by omega) hiv' hiu' (fun j hj => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
        · exact heq j h
        · exact hne) R3 ps1 hHi3 v0 v1 v2

theorem returnSites_strcmp : returnSites strcmpAddr
    = [0x10018ec#64, 0x1001900#64, 0x100ecec#64, 0x100ed58#64] := by decide +kernel

theorem strcmp_lo : ∀ r ∈ returnSites strcmpAddr, r.toNat < 0x100d670 ∨ 0x100daa0 ≤ r.toNat := by
  rw [returnSites_strcmp]; simp

theorem strcmpOk (k : State → State) :
    PlainCall (kernelProgram k) strcmpAddr (strShape 2) StrPre (strSecOut 2)
      (fun p s₀ s => ∀ u v, CStrAt s₀.mem p.arg.a u → CStrAt s₀.mem p.arg.b v →
        (retInt s = 0#32 ↔ u = v)) := by
  refine Q794.plainCall_of_runs k ?_
  intro p s1 s2 hpc1 hrun1 hi1 hi2 _ _ h1 h2 hlow
  obtain ⟨hdit1, -, hra1, ⟨hpre1, hs1⟩⟩ := h1
  obtain ⟨hdit2, -, -, ⟨hpre2, hs2⟩⟩ := h2
  have h30s : ¬ p.sec.regs 30 := hpre1.2.2.2.2.2.1
  obtain ⟨E, E1, E2, hE, hcode, himg, hpc, h30⟩ :=
    mkRun hrun1 hlow hpc1 hdit1 hdit2 hra1 h30s strcmp_lo hi1 hi2
  have args : ∀ s : State, PlainPre p.sec p.stackLo (strShape 2 p) s →
      s.regs.read 0#5 = p.arg.a ∧ s.regs.read 1#5 = p.arg.b := by
    intro s h
    obtain ⟨ha, -⟩ := h
    have x : ∀ i : Nat, (hi : i < 2) → s.regs.read (BitVec.ofNat 5 i) = (strShape 2 p).args[i]'hi :=
      fun i hi => ha.1 i hi (by omega)
    exact ⟨x 0 (by omega), x 1 (by omega)⟩
  obtain ⟨⟨u, hu, hup⟩, ⟨v, hv, hvp⟩⟩ := hs1
  obtain ⟨⟨u2, hu2, -⟩, ⟨v2, hv2, -⟩⟩ := hs2
  have hu' : ∀ b, CStrAt (E b).mem p.arg.a u := by
    intro b; cases b
    · rw [E1]; exact hu
    · rw [E2]; exact cstr_pair hlow hu hup hu2
  have hv' : ∀ b, CStrAt (E b).mem p.arg.b v := by
    intro b; cases b
    · rw [E1]; exact hv
    · rw [E2]; exact cstr_pair hlow hv hvp hv2
  have hx0 : ∀ b, (E b).regs.read 0#5 = p.arg.a := by
    intro b; cases b
    · rw [E1]; exact (args _ hpre1).1
    · rw [E2]; exact (args _ hpre2).1
  have hx1 : ∀ b, (E b).regs.read 1#5 = p.arg.b := by
    intro b; cases b
    · rw [E1]; exact (args _ hpre1).2
    · rw [E2]; exact (args _ hpre2).2
  have h30' : ∀ b, (E b).regs.read 30 = (E false).regs.read 30 := by
    intro b; cases b
    · rfl
    · exact h30.symm
  have main : Reach k E E (fun T => ∃ res, CmpPost E res T ∧ (res.setWidth 32 = 0#32 ↔ u = v)) := by
    have e0 : E = sts E (fun b => (E b).regs) (fun b => (E b).vregs) (fun b => (E b).mem)
        0x100da2c#64 (fun b => (E b).pstate) := by
      funext b
      simp only [sts, st]
      rw [show (0x100da2c#64 : BitVec 64) = (E b).pc from (hpc b).symm]
    refine Eq.subst (motive := fun S => Reach k E S _) e0.symm ?_
    obtain ⟨R1, hR1⟩ : ∃ R1 : Bool → RegFile, R1 = fun b => (E b).regs.write 2#5 0#64 := ⟨_, rfl⟩
    refine sA hE hcode 0xca2c (.moveWide .W64 .MOVZ (.gpr 2#5) 0#16 0) 0x100da30#64 R1
      (fun b => (E b).pstate) (fun b => (E b).vregs) rfl
      (fun b => by rw [x_movz0 _ (by decide), hR1]; rfl) ?_
    have hHi : Hi E R1 := hR1 ▸ Hi.write (R := fun b => (E b).regs) (fun _ _ _ => rfl) _ _ (by decide)
    refine strcmp_loop hE hcode h30' p.arg.a p.arg.b u v hu' hv'
      (fun T res h1 h2 => ⟨res, h1, h2⟩) (u.length + 1) 0 (by omega) (by omega) (by omega)
      (fun j hj => absurd hj (by omega)) R1 (fun b => (E b).pstate) hHi
      (fun b => by rw [hR1]; simp only [rw_ne _ _ (show (0#5 == 2#5) = false by decide), hx0 b])
      (fun b => by rw [hR1]; simp only [rw_ne _ _ (show (1#5 == 2#5) = false by decide), hx1 b])
      (fun b => by rw [hR1]; exact rw_same _ _ _)
  obtain ⟨tr, T, hr, hcl, res, ⟨hf, hm, hp, h0⟩, hres⟩ := main (fun _ => Nat.le_refl _)
  have c := close_pure (sec := p.sec) (stackLo := p.stackLo) (sh := strShape 2 p)
    (pubRet := fun i => i = 0#5) (E := E) (T := T) (by rw [E1, E2]; exact hlow) _ h30' hE.run hf hm hp
    (fun i _ hi => by rw [hi, h0, h0])
  have r1 := hr false
  have r2 := hr true
  have post : ∀ b, ∀ u' v', CStrAt (E b).mem p.arg.a u' → CStrAt (E b).mem p.arg.b v' →
      (retInt (T b) = 0#32 ↔ u' = v') := by
    intro b u' v' a1 a2
    rw [cstr_unique a1 (hu' b), cstr_unique a2 (hv' b)]
    have : retInt (T b) = res.setWidth 32 := by
      show ((T b).regs.read 0).setWidth 32 = _
      rw [show (0 : BitVec 5) = 0#5 from rfl, h0 b]
    rw [this]; exact hres
  have img : ∀ w, ImageLoaded (T w) := fun w => by
    have h := himg w
    unfold ImageLoaded at h ⊢
    rw [hm w]; exact h
  have c1 := c.2 false
  have c2 := c.2 true
  have p1 := post false
  have p2 := post true
  have l := c.1
  rw [E1] at r1 c1 p1 l
  rw [E2] at r2 c2 p2
  exact ⟨T false, T true, tr, tr, r1, r2, ctTraceEquiv_of_clean hcl, img false, img true,
    (), l, ⟨c1.2, c1.1, p1⟩, ⟨c2.2, c2.1, p2⟩⟩

end Q772
end

section
/-!
# q772: copies between disjoint buffers
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

variable {k : State → State} {E : Bool → State} {Q : (Bool → State) → Prop}

theorem inbuf_off {d : BitVec 64} {n j : Nat} (h : d.toNat + n ≤ 2 ^ 64) (hj : j < n) :
    InBuf (d, n) (d + BitVec.ofNat 64 j) := by
  show d.toNat ≤ _ ∧ _ < d.toNat + n
  rw [toNat_add_of _ _ (by omega)]
  omega

theorem inbuf_iff {d a : BitVec 64} {n : Nat} (ha : InBuf (d, n) a) :
    ∃ j, j < n ∧ a = d + BitVec.ofNat 64 j := by
  have h : d.toNat ≤ a.toNat ∧ a.toNat < d.toNat + n := ha
  refine ⟨a.toNat - d.toNat, by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have := a.isLt
  omega

theorem add_add (a : BitVec 64) (i j : Nat) :
    a + BitVec.ofNat 64 i + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (i + j) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- The bytes of the destination of a copy. -/
structure Cp (M0 M : Memory) (d s : BitVec 64) (n : Nat) (C : Nat → Prop) : Prop where
  w : Wrote (InBuf (d, n)) M0 M
  c : ∀ j, j < n → C j → M.read8 (d + BitVec.ofNat 64 j) = M0.read8 (s + BitVec.ofNat 64 j)

structure CCtx (E : Bool → State) (d s : BitVec 64) (n : Nat) : Prop where
  env : Env E
  code : ∀ b, Code (E b).mem
  dn : d.toNat + n ≤ 2 ^ 64
  sn : s.toNat + n ≤ 2 ^ 64
  hn : n < 2 ^ 64
  dis : ∀ i, i < n → ¬ InBuf (d, n) (s + BitVec.ofNat 64 i)
  rd : ∀ b j, j < n → IsReadable (E b).mem (s + BitVec.ofNat 64 j)
  wr : ∀ b, RwN (E b).mem d n

variable {d s : BitVec 64} {n : Nat} {M0 M : Memory} {C : Nat → Prop}

theorem Cp.init (M0 : Memory) (d s : BitVec 64) (n : Nat) : Cp M0 M0 d s n (fun _ => False) :=
  ⟨Wrote.refl _ _, fun _ _ h => h.elim⟩

theorem CCtx.codeM (X : CCtx E d s n) {b : Bool} {M : Memory} {C : Nat → Prop}
    (h : Cp (E b).mem M d s n C) : Code M := by
  refine code_of_wrote (X.code b) (fun a ha => ?_) h.w
  obtain ⟨j, hj, rfl⟩ := inbuf_iff ha
  exact X.wr b j hj

theorem CCtx.canR (X : CCtx E d s n) {b : Bool} {M : Memory} {C : Nat → Prop}
    (h : Cp (E b).mem M d s n C) (o k : Nat) (hk : o + k ≤ n) :
    M.canRead (s + BitVec.ofNat 64 o) k = true := by
  refine canReadN k _ (fun i hi => ?_)
  rw [add_add]
  exact readable_congr (h.w.perm _) (h.w.vm _) (X.rd b _ (by omega))

theorem CCtx.rwD (X : CCtx E d s n) {b : Bool} {M : Memory} {C : Nat → Prop}
    (h : Cp (E b).mem M d s n C) (o k : Nat) (hk : o + k ≤ n) :
    RwN M (d + BitVec.ofNat 64 o) k :=
  h.w.rwN (rwN_sub (X.wr b) o k hk)

theorem CCtx.src8 (X : CCtx E d s n) {b : Bool} {M : Memory} {C : Nat → Prop}
    (h : Cp (E b).mem M d s n C) (i : Nat) (hi : i < n) :
    M.read8 (s + BitVec.ofNat 64 i) = (E b).mem.read8 (s + BitVec.ofNat 64 i) :=
  h.w.rd _ (X.dis i hi)

theorem CCtx.src64 (X : CCtx E d s n) {b : Bool} {M : Memory} {C : Nat → Prop}
    (h : Cp (E b).mem M d s n C) (o : Nat) (ho : o + 8 ≤ n) :
    M.read64 (s + BitVec.ofNat 64 o) = (E b).mem.read64 (s + BitVec.ofNat 64 o) :=
  read64_congr (P := fun a => ¬ InBuf (d, n) a) (fun a ha => h.w.rd a ha) _
    (fun i hi => by rw [add_add]; exact X.dis _ (by omega))

theorem CCtx.src32 (X : CCtx E d s n) {b : Bool} {M : Memory} {C : Nat → Prop}
    (h : Cp (E b).mem M d s n C) (o : Nat) (ho : o + 4 ≤ n) :
    M.read32 (s + BitVec.ofNat 64 o) = (E b).mem.read32 (s + BitVec.ofNat 64 o) :=
  read32_congr (P := fun a => ¬ InBuf (d, n) a) (fun a ha => h.w.rd a ha) _
    (fun i hi => by rw [add_add]; exact X.dis _ (by omega))

/-! ## Bytes of words -/

theorem read8_write64_in (m : Memory) (a v : BitVec 64) (i : Nat) (hi : i < 8) :
    (m.write64 a v).read8 (a + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8 := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  unfold Mem.write64
  rcases h with h | h | h | h | h | h | h | h <;> subst h <;>
    simp (config := { decide := true }) only [read8_write8, BitVec.add_right_inj, if_true, if_false]

theorem read8_write32_in (m : Memory) (a : BitVec 64) (v : BitVec 32) (i : Nat) (hi : i < 4) :
    (m.write32 a v).read8 (a + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8 := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  unfold Mem.write32
  rcases h with h | h | h | h <;> subst h <;>
    simp (config := { decide := true }) only [read8_write8, BitVec.add_right_inj, if_true, if_false]

theorem ext_read64 (m : Memory) (a : BitVec 64) (i : Nat) (hi : i < 8) :
    (m.read64 a).extractLsb' (8 * i) 8 = m.read8 (a + BitVec.ofNat 64 i) := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  unfold Mem.read64
  rcases h with h | h | h | h | h | h | h | h <;> subst h <;>
    (simp (disch := omega) only [BitVec.extractLsb'_append_eq_of_add_le,
      BitVec.extractLsb'_append_eq_of_le]) <;>
    simp only [Nat.reduceMul, Nat.reduceSub, BitVec.extractLsb'_eq_self] <;> rfl

theorem ext_read32 (m : Memory) (a : BitVec 64) (i : Nat) (hi : i < 4) :
    (m.read32 a).extractLsb' (8 * i) 8 = m.read8 (a + BitVec.ofNat 64 i) := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  unfold Mem.read32
  rcases h with h | h | h | h <;> subst h <;>
    (simp (disch := omega) only [BitVec.extractLsb'_append_eq_of_add_le,
      BitVec.extractLsb'_append_eq_of_le]) <;>
    simp only [Nat.reduceMul, Nat.reduceSub, BitVec.extractLsb'_eq_self] <;> rfl

/-! ## Stores of loaded source bytes -/

theorem off_gen (d : BitVec 64) (o k j n : Nat) (h : j < o ∨ o + k ≤ j) (ho : o + k ≤ n)
    (hj : j < n) (hn : n < 2 ^ 64) : Off (d + BitVec.ofNat 64 j) (d + BitVec.ofNat 64 o) k := by
  unfold Off
  have e : d + BitVec.ofNat 64 j - (d + BitVec.ofNat 64 o)
      = BitVec.ofNat 64 j - BitVec.ofNat 64 o := by bv_omega
  rw [e, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem inSet_sub {d : BitVec 64} {n o k : Nat} (h : d.toNat + n ≤ 2 ^ 64) (hk : o + k ≤ n) :
    InSet (InBuf (d, n)) (d + BitVec.ofNat 64 o) k := by
  intro i hi
  rw [add_add]
  exact inbuf_off h (by omega)

theorem Cp.st64 (X : CCtx E d s n) {b : Bool} {M : Memory} {C : Nat → Prop}
    (h : Cp (E b).mem M d s n C) (o : Nat) (ho : o + 8 ≤ n) :
    Cp (E b).mem (M.write64 (d + BitVec.ofNat 64 o) ((E b).mem.read64 (s + BitVec.ofNat 64 o))) d s n
      (fun j => C j ∨ (o ≤ j ∧ j < o + 8)) := by
  have hn := X.hn
  refine ⟨h.w.trans (Wrote.w64 _ (inSet_sub X.dn ho) (X.rwD h o 8 ho)), fun j hj hc => ?_⟩
  by_cases hr : o ≤ j ∧ j < o + 8
  · have e : d + BitVec.ofNat 64 j = d + BitVec.ofNat 64 o + BitVec.ofNat 64 (j - o) := by
      rw [add_add]; congr 2; omega
    rw [e, read8_write64_in _ _ _ _ (by omega), ext_read64 _ _ _ (by omega), add_add]
    congr 2; congr 1; omega
  · rw [read8_write64_off _ _ _ _ (off_gen d o 8 j n (by omega) ho hj hn)]
    exact h.c j hj (hc.resolve_right hr)

theorem Cp.st32 (X : CCtx E d s n) {b : Bool} {M : Memory} {C : Nat → Prop}
    (h : Cp (E b).mem M d s n C) (o : Nat) (ho : o + 4 ≤ n) :
    Cp (E b).mem (M.write32 (d + BitVec.ofNat 64 o) ((E b).mem.read32 (s + BitVec.ofNat 64 o))) d s n
      (fun j => C j ∨ (o ≤ j ∧ j < o + 4)) := by
  have hn := X.hn
  refine ⟨h.w.trans (Wrote.w32 _ (inSet_sub X.dn ho) (X.rwD h o 4 ho)), fun j hj hc => ?_⟩
  by_cases hr : o ≤ j ∧ j < o + 4
  · have e : d + BitVec.ofNat 64 j = d + BitVec.ofNat 64 o + BitVec.ofNat 64 (j - o) := by
      rw [add_add]; congr 2; omega
    rw [e, read8_write32_in _ _ _ _ (by omega), ext_read32 _ _ _ (by omega), add_add]
    congr 2; congr 1; omega
  · rw [read8_write32_off _ _ _ _ (off_gen d o 4 j n (by omega) ho hj hn)]
    exact h.c j hj (hc.resolve_right hr)

theorem Cp.st8 (X : CCtx E d s n) {b : Bool} {M : Memory} {C : Nat → Prop}
    (h : Cp (E b).mem M d s n C) (o : Nat) (ho : o < n) :
    Cp (E b).mem (M.write8 (d + BitVec.ofNat 64 o) ((E b).mem.read8 (s + BitVec.ofNat 64 o))) d s n
      (fun j => C j ∨ j = o) := by
  have hn := X.hn
  have dn := X.dn
  refine ⟨h.w.trans (Wrote.w8 _ (inbuf_off X.dn ho) (h.w.isRw (X.wr b o ho))), fun j hj hc => ?_⟩
  rw [read8_write8]
  split
  · rename_i e
    have : j = o := by
      have := congrArg BitVec.toNat e
      rw [toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega)] at this
      omega
    rw [this]
  · rename_i e
    refine h.c j hj (hc.resolve_right (fun c => e ?_))
    rw [c]

end Q772
end

section
/-!
# q772: load, store, branch and return steps for copies
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

variable {k : State → State} {E : Bool → State} {Q : (Bool → State) → Prop}
  {d s : BitVec 64} {n : Nat} {R : Bool → RegFile} {M : Bool → Memory} {ps : Bool → PState}
  {C : Nat → Prop}

abbrev S (E : Bool → State) (R : Bool → RegFile) (M : Bool → Memory) (pc : BitVec 64)
    (ps : Bool → PState) : Bool → State :=
  sts E R (fun b => (E b).vregs) M pc ps

def Cps (E : Bool → State) (M : Bool → Memory) (d s : BitVec 64) (n : Nat) (C : Nat → Prop) : Prop :=
  ∀ b, Cp (E b).mem (M b) d s n C

theorem Cps.mono (h : Cps E M d s n C) {C' : Nat → Prop} (hc : ∀ j, j < n → C' j → C j) :
    Cps E M d s n C' :=
  fun b => ⟨(h b).w, fun j hj c => (h b).c j hj (hc j hj c)⟩

theorem CCtx.codes (X : CCtx E d s n) (h : Cps E M d s n C) : ∀ b, Code (M b) :=
  fun b => X.codeM (h b)

/-- The entry source word at offset `o`. -/
abbrev w64 (E : Bool → State) (s : BitVec 64) (b : Bool) (o : Nat) : BitVec 64 :=
  (E b).mem.read64 (s + BitVec.ofNat 64 o)

theorem back (a : BitVec 64) (n k : Nat) (c : BitVec 64) (h : k ≤ n)
    (hc : c + BitVec.ofNat 64 k = 0#64) : a + BitVec.ofNat 64 n + c = a + BitVec.ofNat 64 (n - k) := by
  have e : BitVec.ofNat 64 n = BitVec.ofNat 64 (n - k) + BitVec.ofNat 64 k := by
    rw [← BitVec.ofNat_add]; congr 1; omega
  rw [e, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 k) c, hc,
    BitVec.add_zero]

/-! ## Pair loads and stores -/

theorem cpLdp (X : CCtx E d s n) (hC : Cps E M d s n C) (o : Nat) (d1 d2 r : BitVec 5)
    (c : BitVec 64) (off : Nat) {pc pc' : BitVec 64} (R' : Bool → RegFile)
    (hdec : decode (word o) = some (.ldp .W64 false (.gpr d1) (.gpr d2) (.Offset (.gpr r) c)))
    (hoff : off + 16 ≤ n) (hea : ∀ b, (R b).read r + c = s + BitVec.ofNat 64 off)
    (hR : ∀ b, R' b = ((R b).write d1 (w64 E s b off)).write d2 (w64 E s b (off + 8)))
    (hpc' : pc' = pc + 4#64)
    (h : Reach k E (S E R' M pc' ps) Q)
    (hr : (r == 31#5) = false := by decide)
    (h1 : (d1 == 31#5) = false := by decide) (h2 : (d2 == 31#5) = false := by decide)
    (ha : pc = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide)
    (ho' : 0xc670 ≤ o ∧ o < 0xcaa0 := by decide) :
    Reach k E (S E R M pc ps) Q := by
  have e8 : s + BitVec.ofNat 64 off + 8#64 = s + BitVec.ofNat 64 (off + 8) := add_add _ _ _
  refine sLdp X.env (X.codes hC) o d1 d2 (.Offset (.gpr r) c) (s + BitVec.ofNat 64 off) none R' pc'
    hdec ⟨r, rfl⟩ (fun b => by rw [am_off _ _ hr, hea b])
    (fun b => X.canR (hC b) off 8 (by omega))
    (fun b => by rw [e8]; exact X.canR (hC b) (off + 8) 8 (by omega))
    (fun b => ?_) hpc' h h1 h2 rfl ha ho h4 ho'
  rw [hR b, e8, X.src64 (hC b) off (by omega), X.src64 (hC b) (off + 8) (by omega)]
  rfl

theorem cpLdpPre (X : CCtx E d s n) (hC : Cps E M d s n C) (o : Nat) (d1 d2 r : BitVec 5)
    (c : BitVec 64) (off : Nat) {pc pc' : BitVec 64} (R' : Bool → RegFile)
    (hdec : decode (word o) = some (.ldp .W64 false (.gpr d1) (.gpr d2) (.PreIndex (.gpr r) c)))
    (hoff : off + 16 ≤ n) (hea : ∀ b, (R b).read r + c = s + BitVec.ofNat 64 off)
    (hR : ∀ b, R' b = (((R b).write r (s + BitVec.ofNat 64 off)).write d1 (w64 E s b off)).write d2
      (w64 E s b (off + 8)))
    (hpc' : pc' = pc + 4#64)
    (h : Reach k E (S E R' M pc' ps) Q)
    (hr : (r == 31#5) = false := by decide)
    (h1 : (d1 == 31#5) = false := by decide) (h2 : (d2 == 31#5) = false := by decide)
    (ha : pc = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide)
    (ho' : 0xc670 ≤ o ∧ o < 0xcaa0 := by decide) :
    Reach k E (S E R M pc ps) Q := by
  have e8 : s + BitVec.ofNat 64 off + 8#64 = s + BitVec.ofNat 64 (off + 8) := add_add _ _ _
  refine sLdp X.env (X.codes hC) o d1 d2 (.PreIndex (.gpr r) c) (s + BitVec.ofNat 64 off)
    (some (r, s + BitVec.ofNat 64 off)) R' pc'
    hdec ⟨r, rfl⟩ (fun b => by rw [am_pre _ _ hr, hea b])
    (fun b => X.canR (hC b) off 8 (by omega))
    (fun b => by rw [e8]; exact X.canR (hC b) (off + 8) 8 (by omega))
    (fun b => ?_) hpc' h h1 h2 (by simpa [okWb] using hr) ha ho h4 ho'
  rw [hR b, e8, X.src64 (hC b) off (by omega), X.src64 (hC b) (off + 8) (by omega)]
  rfl

theorem Cp.stp (X : CCtx E d s n) {b : Bool} {M : Memory} (h : Cp (E b).mem M d s n C) (off : Nat)
    (hoff : off + 16 ≤ n) (v1 v2 : BitVec 64) (h1 : v1 = w64 E s b off) (h2 : v2 = w64 E s b (off + 8)) :
    Cp (E b).mem ((M.write64 (d + BitVec.ofNat 64 off) v1).write64
      (d + BitVec.ofNat 64 off + 8#64) v2) d s n (fun j => C j ∨ (off ≤ j ∧ j < off + 16)) := by
  have e8 : d + BitVec.ofNat 64 off + 8#64 = d + BitVec.ofNat 64 (off + 8) := add_add _ _ _
  rw [e8, h1, h2]
  have a := Cp.st64 X h off (by omega)
  have b' := Cp.st64 X a (off + 8) (by omega)
  refine ⟨b'.w, fun j hj c => b'.c j hj ?_⟩
  rcases c with c | c
  · exact Or.inl (Or.inl c)
  · rcases Nat.lt_or_ge j (off + 8) with l | l
    · exact Or.inl (Or.inr ⟨c.1, l⟩)
    · exact Or.inr ⟨l, by omega⟩

theorem cpStp (X : CCtx E d s n) (hC : Cps E M d s n C) (o : Nat) (t1 t2 r : BitVec 5)
    (c : BitVec 64) (off : Nat) {pc pc' : BitVec 64}
    (hdec : decode (word o) = some (.stp .W64 (.gpr t1) (.gpr t2) (.Offset (.gpr r) c)))
    (hoff : off + 16 ≤ n) (hea : ∀ b, (R b).read r + c = d + BitVec.ofNat 64 off)
    (v1 : ∀ b, (R b).read t1 = w64 E s b off) (v2 : ∀ b, (R b).read t2 = w64 E s b (off + 8))
    (hpc' : pc' = pc + 4#64)
    (h : ∀ M', Cps E M' d s n (fun j => C j ∨ (off ≤ j ∧ j < off + 16)) →
      Reach k E (S E R M' pc' ps) Q)
    (hr : (r == 31#5) = false := by decide)
    (h1 : (t1 == 31#5) = false := by decide) (h2 : (t2 == 31#5) = false := by decide)
    (ha : pc = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide)
    (ho' : 0xc670 ≤ o ∧ o < 0xcaa0 := by decide) :
    Reach k E (S E R M pc ps) Q := by
  have hn := X.hn
  refine sStp X.env (X.codes hC) o t1 t2 (.Offset (.gpr r) c) (d + BitVec.ofNat 64 off) none R
    (fun b => ((M b).write64 (d + BitVec.ofNat 64 off) ((R b).read t1)).write64
      (d + BitVec.ofNat 64 off + 8#64) ((R b).read t2)) pc'
    hdec ⟨r, rfl⟩ (fun b => by rw [am_off _ _ hr, hea b])
    (fun b => X.rwD (hC b) off 8 (by omega))
    (fun b => by
      have := X.rwD (hC b) (off + 8) 8 (by omega)
      rwa [show d + BitVec.ofNat 64 off + 8#64 = d + BitVec.ofNat 64 (off + 8) from add_add _ _ _])
    (fun _ => rfl) (fun _ => rfl) hpc'
    (h _ (fun b => Cp.stp X (hC b) off hoff _ _ (v1 b) (v2 b))) h1 h2 rfl ha ho h4 ho'

theorem cpStpPre (X : CCtx E d s n) (hC : Cps E M d s n C) (o : Nat) (t1 t2 r : BitVec 5)
    (c : BitVec 64) (off : Nat) {pc pc' : BitVec 64} (R' : Bool → RegFile)
    (hdec : decode (word o) = some (.stp .W64 (.gpr t1) (.gpr t2) (.PreIndex (.gpr r) c)))
    (hoff : off + 16 ≤ n) (hea : ∀ b, (R b).read r + c = d + BitVec.ofNat 64 off)
    (v1 : ∀ b, (R b).read t1 = w64 E s b off) (v2 : ∀ b, (R b).read t2 = w64 E s b (off + 8))
    (hR : ∀ b, R' b = (R b).write r (d + BitVec.ofNat 64 off))
    (hpc' : pc' = pc + 4#64)
    (h : ∀ M', Cps E M' d s n (fun j => C j ∨ (off ≤ j ∧ j < off + 16)) →
      Reach k E (S E R' M' pc' ps) Q)
    (hr : (r == 31#5) = false := by decide)
    (h1 : (t1 == 31#5) = false := by decide) (h2 : (t2 == 31#5) = false := by decide)
    (ha : pc = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide)
    (ho' : 0xc670 ≤ o ∧ o < 0xcaa0 := by decide) :
    Reach k E (S E R M pc ps) Q := by
  have hn := X.hn
  refine sStp X.env (X.codes hC) o t1 t2 (.PreIndex (.gpr r) c) (d + BitVec.ofNat 64 off)
    (some (r, d + BitVec.ofNat 64 off)) R'
    (fun b => ((M b).write64 (d + BitVec.ofNat 64 off) ((R b).read t1)).write64
      (d + BitVec.ofNat 64 off + 8#64) ((R b).read t2)) pc'
    hdec ⟨r, rfl⟩ (fun b => by rw [am_pre _ _ hr, hea b])
    (fun b => X.rwD (hC b) off 8 (by omega))
    (fun b => by
      have := X.rwD (hC b) (off + 8) 8 (by omega)
      rwa [show d + BitVec.ofNat 64 off + 8#64 = d + BitVec.ofNat 64 (off + 8) from add_add _ _ _])
    hR (fun _ => rfl) hpc'
    (h _ (fun b => Cp.stp X (hC b) off hoff _ _ (v1 b) (v2 b))) h1 h2 (by simpa [okWb] using hr)
    ha ho h4 ho'

/-! ## Single loads and stores -/

theorem cpLd64 (X : CCtx E d s n) (hC : Cps E M d s n C) (o : Nat) (t : BitVec 5) (addr : AddrMode)
    (off : Nat) {pc pc' : BitVec 64} (R' : Bool → RegFile)
    (hdec : decode (word o) = some (.ldr .W64 .X64 false (.gpr t) addr))
    (hal : ∃ r, addr.baseReg = .gpr r)
    (hoff : off + 8 ≤ n)
    (hea : ∀ b, evalAddrMode (st (E b) (R b) (E b).vregs (M b) pc (ps b)) addr
      = (s + BitVec.ofNat 64 off, wbO none))
    (hR : ∀ b, R' b = (R b).write t (w64 E s b off))
    (hpc' : pc' = pc + 4#64)
    (h : Reach k E (S E R' M pc' ps) Q)
    (ht : (t == 31#5) = false := by decide)
    (ha : pc = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide)
    (ho' : 0xc670 ≤ o ∧ o < 0xcaa0 := by decide) :
    Reach k E (S E R M pc ps) Q := by
  refine sLd X.env (X.codes hC) o .W64 .X64 t addr (s + BitVec.ofNat 64 off) none R' pc' hdec hal hea
    (fun b => X.canR (hC b) off 8 hoff) (fun b => ?_) hpc' h ht rfl ha ho h4 ho'
  rw [hR b]
  show _ = (R b).write t (Mem.read64 (M b) (s + BitVec.ofNat 64 off))
  rw [X.src64 (hC b) off hoff]

theorem cpLd32 (X : CCtx E d s n) (hC : Cps E M d s n C) (o : Nat) (t : BitVec 5) (addr : AddrMode)
    (off : Nat) {pc pc' : BitVec 64} (R' : Bool → RegFile)
    (hdec : decode (word o) = some (.ldr .W32 .W32 false (.gpr t) addr))
    (hal : ∃ r, addr.baseReg = .gpr r)
    (hoff : off + 4 ≤ n)
    (hea : ∀ b, evalAddrMode (st (E b) (R b) (E b).vregs (M b) pc (ps b)) addr
      = (s + BitVec.ofNat 64 off, wbO none))
    (hR : ∀ b, R' b = (R b).write t (((E b).mem.read32 (s + BitVec.ofNat 64 off)).zeroExtend 64))
    (hpc' : pc' = pc + 4#64)
    (h : Reach k E (S E R' M pc' ps) Q)
    (ht : (t == 31#5) = false := by decide)
    (ha : pc = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide)
    (ho' : 0xc670 ≤ o ∧ o < 0xcaa0 := by decide) :
    Reach k E (S E R M pc ps) Q := by
  refine sLd X.env (X.codes hC) o .W32 .W32 t addr (s + BitVec.ofNat 64 off) none R' pc' hdec hal hea
    (fun b => X.canR (hC b) off 4 hoff) (fun b => ?_) hpc' h ht rfl ha ho h4 ho'
  rw [hR b]
  have : ldVal .W32 (Mem.readSized (M b) .W32 false (s + BitVec.ofNat 64 off))
      = ((E b).mem.read32 (s + BitVec.ofNat 64 off)).zeroExtend 64 := by
    show ((((M b).read32 (s + BitVec.ofNat 64 off)).zeroExtend 64).truncate 32).zeroExtend 64 = _
    rw [tz32, X.src32 (hC b) off hoff]
  rw [this]
  rfl

theorem cpLd8 (X : CCtx E d s n) (hC : Cps E M d s n C) (o : Nat) (t : BitVec 5) (addr : AddrMode)
    (off : Nat) (wb : Option (BitVec 5 × BitVec 64)) {pc pc' : BitVec 64} (R' : Bool → RegFile)
    (hdec : decode (word o) = some (.ldr .W32 .B8 false (.gpr t) addr))
    (hal : ∃ r, addr.baseReg = .gpr r)
    (hoff : off < n)
    (hea : ∀ b, evalAddrMode (st (E b) (R b) (E b).vregs (M b) pc (ps b)) addr
      = (s + BitVec.ofNat 64 off, wbO wb))
    (hR : ∀ b, R' b = (wbR (R b) wb).write t (zb ((E b).mem.read8 (s + BitVec.ofNat 64 off))))
    (hpc' : pc' = pc + 4#64)
    (h : Reach k E (S E R' M pc' ps) Q)
    (ht : (t == 31#5) = false := by decide) (hwb : okWb wb = true := by rfl)
    (ha : pc = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide)
    (ho' : 0xc670 ≤ o ∧ o < 0xcaa0 := by decide) :
    Reach k E (S E R M pc ps) Q := by
  refine sLd X.env (X.codes hC) o .W32 .B8 t addr (s + BitVec.ofNat 64 off) wb R' pc' hdec hal hea
    (fun b => X.canR (hC b) off 1 (by omega)) (fun b => ?_) hpc' h ht hwb ha ho h4 ho'
  rw [hR b, ld_b, X.src8 (hC b) off hoff]

theorem cpSt64 (X : CCtx E d s n) (hC : Cps E M d s n C) (o : Nat) (t : BitVec 5) (addr : AddrMode)
    (off : Nat) {pc pc' : BitVec 64}
    (hdec : decode (word o) = some (.str .X64 (.gpr t) addr))
    (hal : ∃ r, addr.baseReg = .gpr r)
    (hoff : off + 8 ≤ n)
    (hea : ∀ b, evalAddrMode (st (E b) (R b) (E b).vregs (M b) pc (ps b)) addr
      = (d + BitVec.ofNat 64 off, wbO none))
    (v : ∀ b, (R b).read t = w64 E s b off)
    (hpc' : pc' = pc + 4#64)
    (h : ∀ M', Cps E M' d s n (fun j => C j ∨ (off ≤ j ∧ j < off + 8)) →
      Reach k E (S E R M' pc' ps) Q)
    (ht : (t == 31#5) = false := by decide)
    (ha : pc = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide)
    (ho' : 0xc670 ≤ o ∧ o < 0xcaa0 := by decide) :
    Reach k E (S E R M pc ps) Q := by
  refine sSt X.env (X.codes hC) o .X64 t addr (d + BitVec.ofNat 64 off) none R
    (fun b => (M b).write64 (d + BitVec.ofNat 64 off) ((R b).read t)) pc' hdec hal hea
    (fun b => X.rwD (hC b) off 8 hoff) (fun _ => rfl) (fun _ => rfl) hpc'
    (h _ (fun b => by rw [v b]; exact Cp.st64 X (hC b) off hoff)) ht rfl ha ho h4 ho'

theorem cpSt32 (X : CCtx E d s n) (hC : Cps E M d s n C) (o : Nat) (t : BitVec 5) (addr : AddrMode)
    (off : Nat) {pc pc' : BitVec 64}
    (hdec : decode (word o) = some (.str .W32 (.gpr t) addr))
    (hal : ∃ r, addr.baseReg = .gpr r)
    (hoff : off + 4 ≤ n)
    (hea : ∀ b, evalAddrMode (st (E b) (R b) (E b).vregs (M b) pc (ps b)) addr
      = (d + BitVec.ofNat 64 off, wbO none))
    (v : ∀ b, (R b).read t = ((E b).mem.read32 (s + BitVec.ofNat 64 off)).zeroExtend 64)
    (hpc' : pc' = pc + 4#64)
    (h : ∀ M', Cps E M' d s n (fun j => C j ∨ (off ≤ j ∧ j < off + 4)) →
      Reach k E (S E R M' pc' ps) Q)
    (ht : (t == 31#5) = false := by decide)
    (ha : pc = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide)
    (ho' : 0xc670 ≤ o ∧ o < 0xcaa0 := by decide) :
    Reach k E (S E R M pc ps) Q := by
  refine sSt X.env (X.codes hC) o .W32 t addr (d + BitVec.ofNat 64 off) none R
    (fun b => (M b).write32 (d + BitVec.ofNat 64 off) (((R b).read t).truncate 32)) pc' hdec hal hea
    (fun b => X.rwD (hC b) off 4 hoff) (fun _ => rfl) (fun _ => rfl) hpc'
    (h _ (fun b => by rw [v b, tz32]; exact Cp.st32 X (hC b) off hoff)) ht rfl ha ho h4 ho'

theorem cpSt8 (X : CCtx E d s n) (hC : Cps E M d s n C) (o : Nat) (t : BitVec 5) (addr : AddrMode)
    (off : Nat) (wb : Option (BitVec 5 × BitVec 64)) {pc pc' : BitVec 64} (R' : Bool → RegFile)
    (hdec : decode (word o) = some (.str .B8 (.gpr t) addr))
    (hal : ∃ r, addr.baseReg = .gpr r)
    (hoff : off < n)
    (hea : ∀ b, evalAddrMode (st (E b) (R b) (E b).vregs (M b) pc (ps b)) addr
      = (d + BitVec.ofNat 64 off, wbO wb))
    (v : ∀ b, (R b).read t = zb ((E b).mem.read8 (s + BitVec.ofNat 64 off)))
    (hR : ∀ b, R' b = wbR (R b) wb)
    (hpc' : pc' = pc + 4#64)
    (h : ∀ M', Cps E M' d s n (fun j => C j ∨ j = off) → Reach k E (S E R' M' pc' ps) Q)
    (ht : (t == 31#5) = false := by decide) (hwb : okWb wb = true := by rfl)
    (ha : pc = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide)
    (ho' : 0xc670 ≤ o ∧ o < 0xcaa0 := by decide) :
    Reach k E (S E R M pc ps) Q := by
  refine sSt X.env (X.codes hC) o .B8 t addr (d + BitVec.ofNat 64 off) wb R'
    (fun b => (M b).write8 (d + BitVec.ofNat 64 off) (((R b).read t).truncate 8)) pc' hdec hal hea
    (fun b => X.rwD (hC b) off 1 (by omega)) hR (fun _ => rfl) hpc'
    (h _ (fun b => by
      have e : (zb ((E b).mem.read8 (s + BitVec.ofNat 64 off))).truncate 8
          = (E b).mem.read8 (s + BitVec.ofNat 64 off) := by
        apply BitVec.eq_of_toNat_eq
        have := ((E b).mem.read8 (s + BitVec.ofNat 64 off)).isLt
        simp only [zb, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
        omega
      rw [v b, e]; exact Cp.st8 X (hC b) off hoff)) ht hwb ha ho h4 ho'

/-! ## Flags -/

theorem cond_hi (x y : BitVec 64) : ConditionHolds .HI (cmp64 x y) = decide (y.toNat < x.toNat) := by
  show ((cmp64 x y).c && !(cmp64 x y).z) = _
  rw [cmp64_c, cmp64_z, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro ⟨h1, h2⟩
    exact Nat.lt_of_le_of_ne h1 (fun e => h2 (BitVec.eq_of_toNat_eq e.symm))
  · intro h
    exact ⟨by omega, fun e => by rw [e] at h; omega⟩

theorem cond_ls (x y : BitVec 64) : ConditionHolds .LS (cmp64 x y) = decide (x.toNat ≤ y.toNat) := by
  have : ConditionHolds .LS (cmp64 x y) = !ConditionHolds .HI (cmp64 x y) := rfl
  rw [this, cond_hi, ← decide_not]
  exact decide_eq_decide.mpr (by omega)

theorem cond_cc (x y : BitVec 64) : ConditionHolds .CC (cmp64 x y) = decide (x.toNat < y.toNat) := by
  show (!(cmp64 x y).c) = _
  rw [cmp64_c, ← decide_not]
  exact decide_eq_decide.mpr (by omega)

theorem cond_cs (x y : BitVec 64) : ConditionHolds .CS (cmp64 x y) = decide (y.toNat ≤ x.toNat) :=
  cmp64_c x y

theorem cond_eq (x y : BitVec 64) : ConditionHolds .EQ (cmp64 x y) = decide (x = y) := cmp64_z x y

theorem cond_ne (x y : BitVec 64) : ConditionHolds .NE (cmp64 x y) = decide (x ≠ y) := by
  show (!(cmp64 x y).z) = _
  rw [cmp64_z, ← decide_not]

theorem toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

end Q772
end

section
/-!
# q772: more register instructions
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

variable {e : State} {R : RegFile} {V : VRegFile} {M : Memory} {pc : BitVec 64} {ps : PState}
  {d n m : BitVec 5}

theorem x_and (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) (mask : BitVec 64) :
    execInstPure (.logicalImm .W64 .AND (.gpr d) (.gpr n) mask) (st e R V M pc ps)
      = st e (R.write d (R.read n &&& mask)) V M (pc + 4#64) ps := by
  simp only [execInstPure, execLogicalImm, rr64 hn, evalLogical, Bool.false_eq_true, if_false,
    wr64 hd, adv]

theorem x_lsr (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) (sh : Nat) (h : sh < 64) :
    execInstPure (.bitfield .W64 .UBFM (.gpr d) (.gpr n) sh 63) (st e R V M pc ps)
      = st e (R.write d (R.read n >>> sh)) V M (pc + 4#64) ps := by
  have e1 : evalBitfield .W64 .UBFM ((st e R V M pc ps).readReg .W64 (.gpr d))
      ((st e R V M pc ps).readReg .W64 (.gpr n)) sh 63 = R.read n >>> sh := by
    rw [rr64 hn]
    simp only [evalBitfield]
    have : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
    rw [if_pos (by simp [this]), Nat.mod_eq_of_lt h]
  simp only [execInstPure, execBitfield, e1, wr64 hd, adv]

theorem x_subShift (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) (hm : (m == 31#5) = false)
    (a : Nat) :
    execInstPure (.addSubShift .W64 .SUB (.gpr d) (.gpr n) (.gpr m) .LSL a) (st e R V M pc ps)
      = st e (R.write d (R.read n - R.read m <<< (a % 64))) V M (pc + 4#64) ps := by
  have s : shiftVal .W64 (R.read m) .LSL a = R.read m <<< (a % 64) := rfl
  simp only [execInstPure, execAddSubShift, rr64 hn, rr64 hm, s, evalAddSub, awc_sub,
    Bool.false_eq_true, if_false, if_true, wr64 hd, adv]

theorem x_addShift (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) (hm : (m == 31#5) = false)
    (a : Nat) :
    execInstPure (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr m) .LSL a) (st e R V M pc ps)
      = st e (R.write d (R.read n + R.read m <<< (a % 64))) V M (pc + 4#64) ps := by
  have s : shiftVal .W64 (R.read m) .LSL a = R.read m <<< (a % 64) := rfl
  simp only [execInstPure, execAddSubShift, rr64 hn, rr64 hm, s, evalAddSub, awc_add,
    Bool.false_eq_true, if_false, wr64 hd, adv]

theorem x_negShift (hd : (d == 31#5) = false) (hm : (m == 31#5) = false) (a : Nat) :
    execInstPure (.addSubShift .W64 .SUB (.gpr d) .xzr (.gpr m) .LSL a) (st e R V M pc ps)
      = st e (R.write d (0#64 - R.read m <<< (a % 64))) V M (pc + 4#64) ps := by
  have s : shiftVal .W64 (R.read m) .LSL a = R.read m <<< (a % 64) := rfl
  simp only [execInstPure, execAddSubShift, rr64z, rr64 hm, s, evalAddSub, awc_sub,
    Bool.false_eq_true, if_false, if_true, wr64 hd, adv]

theorem x_eor (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.logicalShift .W64 .EOR (.gpr d) (.gpr n) (.gpr m) .LSL 0) (st e R V M pc ps)
      = st e (R.write d (R.read n ^^^ R.read m)) V M (pc + 4#64) ps := by
  simp only [execInstPure, execLogicalShift, rr64 hn, rr64 hm, sh0, evalLogical,
    Bool.false_eq_true, if_false, wr64 hd, adv]

def tstPS (x : BitVec 64) : PState := { n := x.msb, z := x == 0#64, c := false, v := false }

theorem x_ands (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) (mask : BitVec 64) :
    execInstPure (.logicalImm .W64 .ANDS (.gpr d) (.gpr n) mask) (st e R V M pc ps)
      = st e (R.write d (R.read n &&& mask)) V M (pc + 4#64) (tstPS (R.read n &&& mask)) := by
  simp only [execInstPure, execLogicalImm, rr64 hn, evalLogical, Bool.false_eq_true, if_false,
    if_true, wr64 hd, adv, setps, tstPS]

theorem x_tst (hn : (n == 31#5) = false) (mask : BitVec 64) :
    execInstPure (.logicalImm .W64 .ANDS .xzr (.gpr n) mask) (st e R V M pc ps)
      = st e R V M (pc + 4#64) (tstPS (R.read n &&& mask)) := by
  simp only [execInstPure, execLogicalImm, rr64 hn, evalLogical, Bool.false_eq_true, if_false,
    if_true, wr64z, adv, setps, tstPS]

/-! ## Alignment arithmetic -/

theorem and15 (d : BitVec 64) : d &&& 0xf#64 = BitVec.ofNat 64 (d.toNat % 16) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat]
  show d.toNat &&& (2 ^ 4 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact (toNat_ofNat_lt (n := d.toNat % 16) (by omega)).symm

theorem andm16 (d : BitVec 64) :
    d &&& 0xfffffffffffffff0#64 = d - BitVec.ofNat 64 (d.toNat % 16) := by
  have h : d &&& 0xfffffffffffffff0#64 = (d >>> 4) <<< 4 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have m : (0xfffffffffffffff0#64).getLsbD i = decide (4 ≤ i) := by
      have : ∀ j : Fin 64, (0xfffffffffffffff0#64).getLsbD j.val = decide (4 ≤ j.val) := by decide
      exact this ⟨i, hi⟩
    rw [BitVec.getLsbD_and, m, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    by_cases c : i < 4
    · simp [c, show ¬ 4 ≤ i by omega]
    · simp [c, hi, show 4 ≤ i by omega, show 4 + (i - 4) = i by omega]
  rw [h]
  apply BitVec.eq_of_toNat_eq
  have := d.isLt
  have e : (BitVec.ofNat 64 (d.toNat % 16)).toNat = d.toNat % 16 := toNat_ofNat_lt (by omega)
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_sub, e,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

theorem subk (a : BitVec 64) (k j : Nat) (c : BitVec 64) (hc : c = BitVec.ofNat 64 (j + k)) :
    a - BitVec.ofNat 64 k + c = a + BitVec.ofNat 64 j := by
  subst hc
  rw [BitVec.ofNat_add]
  bv_omega

end Q772
end

section
/-!
# q772: musl's `memcpy`
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

variable {k : State → State} {E : Bool → State} {Q : (Bool → State) → Prop}
  {d s : BitVec 64} {n : Nat}

/-- The final states of a copy: the return with `x0 = d`, and the destination holding the source. -/
def CopyPost (E : Bool → State) (d s : BitVec 64) (n : Nat) (T : Bool → State) : Prop :=
  (∀ b, Fr (E b) (T b)) ∧ (∀ b, (T b).pc = (E false).regs.read 30) ∧
    (∀ b, (T b).regs.read 0#5 = d) ∧ Cps E (fun b => (T b).mem) d s n (fun _ => True)

theorem cp_ret (X : CCtx E d s n) (h30 : ∀ b, (E b).regs.read 30 = (E false).regs.read 30)
    (o : Nat) (R : Bool → RegFile) (M : Bool → Memory) (ps : Bool → PState) (C : Nat → Prop)
    (pc : BitVec 64) (hC : Cps E M d s n C) (hall : ∀ j, j < n → C j)
    (hdec : decode (word o) = some (.ret (.gpr 30#5))) (hHi : Hi E R)
    (h0 : ∀ b, (R b).read 0#5 = d)
    (hQ : ∀ T, CopyPost E d s n T → Q T)
    (ha : pc = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide)
    (ho' : 0xc670 ≤ o ∧ o < 0xcaa0 := by decide) :
    Reach k E (S E R M pc ps) Q := by
  refine sA X.env (X.codes hC) o (.ret (.gpr 30#5)) ((E false).regs.read 30) R ps
    (fun b => (E b).vregs) hdec (fun b => ?_) ?_ ha ho h4 ho'
  · rw [x_ret (by decide), hHi b 30#5 (by decide)]
    exact congrArg (fun t => st _ _ _ _ t _) (h30 b)
  · refine Reach.done (fun b => Or.inl ⟨X.env.run b, (h30 b).symm, rfl⟩) (hQ _ ?_)
    refine ⟨fun b => ⟨hHi b, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ => rfl, h0, ?_⟩
    exact hC.mono (fun j hj _ => hall j hj)

end Q772
end

section
/-!
# q772: `memcpy`, up to 128 bytes
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

variable {k : State → State} {E : Bool → State} {Q : (Bool → State) → Prop}
  {d s : BitVec 64} {n : Nat}

theorem a0 (x : BitVec 64) : x + 0#64 = x + BitVec.ofNat 64 0 := rfl

theorem bit_of {n i : Nat} (h : n < 2 ^ 64) (hi : i < 64) :
    (BitVec.ofNat 64 n).getLsbD i = n.testBit i := by
  rw [BitVec.getLsbD_ofNat]; simp [hi]

/-- `16 ≤ n ≤ 32`. -/
theorem cp_16_32 (X : CCtx E d s n) (h30 : ∀ b, (E b).regs.read 30 = (E false).regs.read 30)
    (hQ : ∀ T, CopyPost E d s n T → Q T) (h16 : 16 ≤ n) (h32 : n ≤ 32)
    (R : Bool → RegFile) (ps : Bool → PState) (hHi : Hi E R)
    (h0 : ∀ b, (R b).read 0#5 = d) (h1 : ∀ b, (R b).read 1#5 = s)
    (h4 : ∀ b, (R b).read 4#5 = s + BitVec.ofNat 64 n)
    (h5 : ∀ b, (R b).read 5#5 = d + BitVec.ofNat 64 n) :
    Reach k E (S E R (fun b => (E b).mem) 0x100d690#64 ps) Q := by
  have C0 : Cps E (fun b => (E b).mem) d s n (fun _ => False) := fun b => Cp.init _ _ _ _
  obtain ⟨R1, hR1⟩ : ∃ R1 : Bool → RegFile,
      R1 = fun b => ((R b).write 6#5 (w64 E s b 0)).write 7#5 (w64 E s b (0 + 8)) := ⟨_, rfl⟩
  refine cpLdp X C0 0xc690 6#5 7#5 1#5 0#64 0 R1 (pc' := 0x100d694#64) rfl (by omega)
    (fun b => by rw [h1 b, a0]) (fun b => by rw [hR1]) rfl ?_
  obtain ⟨R2, hR2⟩ : ∃ R2 : Bool → RegFile, R2 = fun b =>
      ((R1 b).write 12#5 (w64 E s b (n - 16))).write 13#5 (w64 E s b (n - 16 + 8)) := ⟨_, rfl⟩
  refine cpLdp X C0 0xc694 12#5 13#5 4#5 0xfffffffffffffff0#64 (n - 16) R2 (pc' := 0x100d698#64) rfl
    (by omega)
    (fun b => by
      rw [show (R1 b).read 4#5 = s + BitVec.ofNat 64 n by rw [hR1]; simp [read_write, h4 b]]
      exact back s n 16 _ h16 (by decide))
    (fun b => by rw [hR2]) rfl ?_
  have f0 : ∀ b, (R2 b).read 0#5 = d := fun b => by rw [hR2, hR1]; simp [read_write, h0 b]
  have f5 : ∀ b, (R2 b).read 5#5 = d + BitVec.ofNat 64 n := fun b => by
    rw [hR2, hR1]; simp [read_write, h5 b]
  have f6 : ∀ b, (R2 b).read 6#5 = w64 E s b 0 := fun b => by rw [hR2, hR1]; simp [read_write]
  have f7 : ∀ b, (R2 b).read 7#5 = w64 E s b (0 + 8) := fun b => by
    rw [hR2, hR1]; simp [read_write]
  have f12 : ∀ b, (R2 b).read 12#5 = w64 E s b (n - 16) := fun b => by
    rw [hR2]; simp [read_write]
  have f13 : ∀ b, (R2 b).read 13#5 = w64 E s b (n - 16 + 8) := fun b => by
    rw [hR2]; simp [read_write]
  have hHi2 : Hi E R2 := by
    rw [hR2, hR1]
    exact (((hHi.write _ _ (by decide)).write _ _ (by decide)).write _ _ (by decide)).write _ _
      (by decide)
  refine cpStp X C0 0xc698 6#5 7#5 0#5 0#64 0 (pc' := 0x100d69c#64) rfl (by omega)
    (fun b => by rw [f0 b, a0]) f6 f7 rfl (fun M1 C1 => ?_)
  refine cpStp X C1 0xc69c 12#5 13#5 5#5 0xfffffffffffffff0#64 (n - 16) (pc' := 0x100d6a0#64) rfl
    (by omega) (fun b => by rw [f5 b]; exact back d n 16 _ h16 (by decide)) f12 f13 rfl
    (fun M2 C2 => ?_)
  exact cp_ret X h30 0xc6a0 R2 M2 ps _ _ C2 (fun j hj => by omega) rfl hHi2 f0 hQ

/-- `8 ≤ n < 16`, `4 ≤ n < 8`, `0 < n < 4` and `n = 0`. -/
theorem cp_lt16 (X : CCtx E d s n) (h30 : ∀ b, (E b).regs.read 30 = (E false).regs.read 30)
    (hQ : ∀ T, CopyPost E d s n T → Q T) (h16 : n < 16)
    (R : Bool → RegFile) (ps : Bool → PState) (hHi : Hi E R)
    (h0 : ∀ b, (R b).read 0#5 = d) (h1 : ∀ b, (R b).read 1#5 = s)
    (h2 : ∀ b, (R b).read 2#5 = BitVec.ofNat 64 n)
    (h4 : ∀ b, (R b).read 4#5 = s + BitVec.ofNat 64 n)
    (h5 : ∀ b, (R b).read 5#5 = d + BitVec.ofNat 64 n) :
    Reach k E (S E R (fun b => (E b).mem) 0x100d6a4#64 ps) Q := by
  have C0 : Cps E (fun b => (E b).mem) d s n (fun _ => False) := fun b => Cp.init _ _ _ _
  have t3 : ∀ b, ((R b).read 2#5).getLsbD 3 = decide (8 ≤ n) := fun b => by
    rw [h2 b, bit_of (by omega) (by omega), Nat.testBit_eq_decide_div_mod_eq]
    exact decide_eq_decide.mpr (by omega)
  by_cases h8 : 8 ≤ n
  · refine sA X.env (X.codes C0) 0xc6a4 (.tbz .W32 false (.gpr 2#5) 3 0x1c#64) 0x100d6a8#64 R ps
      (fun b => (E b).vregs) rfl
      (fun b => x_tbz _ (by decide) _ _ _ _ (by rw [t3 b, decide_eq_true h8]; rfl)) ?_
    obtain ⟨R1, hR1⟩ : ∃ R1 : Bool → RegFile, R1 = fun b => (R b).write 6#5 (w64 E s b 0) := ⟨_, rfl⟩
    refine cpLd64 X C0 0xc6a8 6#5 (.Offset (.gpr 1#5) 0#64) 0 R1 (pc' := 0x100d6ac#64) rfl ⟨_, rfl⟩
      (by omega) (fun b => by rw [am_off _ _ (by decide), h1 b, a0]) (fun b => by rw [hR1]) rfl ?_
    obtain ⟨R2, hR2⟩ : ∃ R2 : Bool → RegFile, R2 = fun b => (R1 b).write 7#5 (w64 E s b (n - 8)) :=
      ⟨_, rfl⟩
    refine cpLd64 X C0 0xc6ac 7#5 (.UnscaledOffset (.gpr 4#5) 0xfffffffffffffff8#64) (n - 8) R2
      (pc' := 0x100d6b0#64) rfl ⟨_, rfl⟩ (by omega)
      (fun b => by
        rw [am_un _ _ (by decide),
          show (R1 b).read 4#5 = s + BitVec.ofNat 64 n by rw [hR1]; simp [read_write, h4 b]]
        rw [back s n 8 _ h8 (by decide)])
      (fun b => by rw [hR2]) rfl ?_
    have f0 : ∀ b, (R2 b).read 0#5 = d := fun b => by rw [hR2, hR1]; simp [read_write, h0 b]
    have f5 : ∀ b, (R2 b).read 5#5 = d + BitVec.ofNat 64 n := fun b => by
      rw [hR2, hR1]; simp [read_write, h5 b]
    have f6 : ∀ b, (R2 b).read 6#5 = w64 E s b 0 := fun b => by rw [hR2, hR1]; simp [read_write]
    have f7 : ∀ b, (R2 b).read 7#5 = w64 E s b (n - 8) := fun b => by rw [hR2]; simp [read_write]
    have hHi2 : Hi E R2 := by
      rw [hR2, hR1]
      exact (hHi.write _ _ (by decide)).write _ _ (by decide)
    refine cpSt64 X C0 0xc6b0 6#5 (.Offset (.gpr 0#5) 0#64) 0 (pc' := 0x100d6b4#64) rfl ⟨_, rfl⟩
      (by omega) (fun b => by rw [am_off _ _ (by decide), f0 b, a0]) f6 rfl (fun M1 C1 => ?_)
    refine cpSt64 X C1 0xc6b4 7#5 (.UnscaledOffset (.gpr 5#5) 0xfffffffffffffff8#64) (n - 8)
      (pc' := 0x100d6b8#64) rfl ⟨_, rfl⟩ (by omega)
      (fun b => by rw [am_un _ _ (by decide), f5 b, back d n 8 _ h8 (by decide)]) f7 rfl
      (fun M2 C2 => ?_)
    exact cp_ret X h30 0xc6b8 R2 M2 ps _ _ C2 (fun j hj => by omega) rfl hHi2 f0 hQ
  refine sA X.env (X.codes C0) 0xc6a4 (.tbz .W32 false (.gpr 2#5) 3 0x1c#64) 0x100d6c0#64 R ps
    (fun b => (E b).vregs) rfl
    (fun b => x_tbz _ (by decide) _ _ _ _ (by rw [t3 b, decide_eq_false h8]; rfl)) ?_
  have t2 : ∀ b, ((R b).read 2#5).getLsbD 2 = decide (4 ≤ n) := fun b => by
    rw [h2 b, bit_of (by omega) (by omega), Nat.testBit_eq_decide_div_mod_eq]
    exact decide_eq_decide.mpr (by omega)
  by_cases h4' : 4 ≤ n
  · refine sA X.env (X.codes C0) 0xc6c0 (.tbz .W32 false (.gpr 2#5) 2 0x18#64) 0x100d6c4#64 R ps
      (fun b => (E b).vregs) rfl
      (fun b => x_tbz _ (by decide) _ _ _ _ (by rw [t2 b, decide_eq_true h4']; rfl)) ?_
    obtain ⟨R1, hR1⟩ : ∃ R1 : Bool → RegFile, R1 = fun b => (R b).write 6#5
        (((E b).mem.read32 (s + BitVec.ofNat 64 0)).zeroExtend 64) := ⟨_, rfl⟩
    refine cpLd32 X C0 0xc6c4 6#5 (.Offset (.gpr 1#5) 0#64) 0 R1 (pc' := 0x100d6c8#64) rfl ⟨_, rfl⟩
      (by omega) (fun b => by rw [am_off _ _ (by decide), h1 b, a0]) (fun b => by rw [hR1]) rfl ?_
    obtain ⟨R2, hR2⟩ : ∃ R2 : Bool → RegFile, R2 = fun b => (R1 b).write 8#5
        (((E b).mem.read32 (s + BitVec.ofNat 64 (n - 4))).zeroExtend 64) := ⟨_, rfl⟩
    refine cpLd32 X C0 0xc6c8 8#5 (.UnscaledOffset (.gpr 4#5) 0xfffffffffffffffc#64) (n - 4) R2
      (pc' := 0x100d6cc#64) rfl ⟨_, rfl⟩ (by omega)
      (fun b => by
        rw [am_un _ _ (by decide),
          show (R1 b).read 4#5 = s + BitVec.ofNat 64 n by rw [hR1]; simp [read_write, h4 b]]
        rw [back s n 4 _ h4' (by decide)])
      (fun b => by rw [hR2]) rfl ?_
    have f0 : ∀ b, (R2 b).read 0#5 = d := fun b => by rw [hR2, hR1]; simp [read_write, h0 b]
    have f5 : ∀ b, (R2 b).read 5#5 = d + BitVec.ofNat 64 n := fun b => by
      rw [hR2, hR1]; simp [read_write, h5 b]
    have f6 : ∀ b, (R2 b).read 6#5
        = ((E b).mem.read32 (s + BitVec.ofNat 64 0)).zeroExtend 64 := fun b => by
      rw [hR2, hR1]; simp [read_write]
    have f8 : ∀ b, (R2 b).read 8#5
        = ((E b).mem.read32 (s + BitVec.ofNat 64 (n - 4))).zeroExtend 64 := fun b => by
      rw [hR2]; simp [read_write]
    have hHi2 : Hi E R2 := by
      rw [hR2, hR1]
      exact (hHi.write _ _ (by decide)).write _ _ (by decide)
    refine cpSt32 X C0 0xc6cc 6#5 (.Offset (.gpr 0#5) 0#64) 0 (pc' := 0x100d6d0#64) rfl ⟨_, rfl⟩
      (by omega) (fun b => by rw [am_off _ _ (by decide), f0 b, a0]) f6 rfl (fun M1 C1 => ?_)
    refine cpSt32 X C1 0xc6d0 8#5 (.UnscaledOffset (.gpr 5#5) 0xfffffffffffffffc#64) (n - 4)
      (pc' := 0x100d6d4#64) rfl ⟨_, rfl⟩ (by omega)
      (fun b => by rw [am_un _ _ (by decide), f5 b, back d n 4 _ h4' (by decide)]) f8 rfl
      (fun M2 C2 => ?_)
    exact cp_ret X h30 0xc6d4 R2 M2 ps _ _ C2 (fun j hj => by omega) rfl hHi2 f0 hQ
  refine sA X.env (X.codes C0) 0xc6c0 (.tbz .W32 false (.gpr 2#5) 2 0x18#64) 0x100d6d8#64 R ps
    (fun b => (E b).vregs) rfl
    (fun b => x_tbz _ (by decide) _ _ _ _ (by rw [t2 b, decide_eq_false h4']; rfl)) ?_
  by_cases hz : n = 0
  · refine sA X.env (X.codes C0) 0xc6d8 (.cbz .W64 false (.gpr 2#5) 0x20#64) 0x100d6f8#64 R ps
      (fun b => (E b).vregs) rfl
      (fun b => x_cbz64 (by decide) _ _ _ (by rw [h2 b, hz]; rfl)) ?_
    exact cp_ret X h30 0xc6f8 R _ ps _ _ C0 (fun j hj => by omega) rfl hHi h0 hQ
  refine sA X.env (X.codes C0) 0xc6d8 (.cbz .W64 false (.gpr 2#5) 0x20#64) 0x100d6dc#64 R ps
    (fun b => (E b).vregs) rfl
    (fun b => x_cbz64 (by decide) _ _ _ (by
      have : ((R b).read 2#5 == 0#64) = false := by
        rw [h2 b, beq_eq_false_iff_ne]
        intro h
        have := congrArg BitVec.toNat h
        rw [toNat_ofNat_lt (by omega)] at this
        exact hz this
      rw [this]; rfl)) ?_
  -- lsr x14, x2, #1
  obtain ⟨R1, hR1⟩ : ∃ R1 : Bool → RegFile, R1 = fun b => (R b).write 14#5 (BitVec.ofNat 64 (n / 2)) :=
    ⟨_, rfl⟩
  refine sA X.env (X.codes C0) 0xc6dc (.bitfield .W64 .UBFM (.gpr 14#5) (.gpr 2#5) 1 63)
    0x100d6e0#64 R1 ps (fun b => (E b).vregs) rfl
    (fun b => by
      rw [x_lsr (by decide) (by decide) 1 (by omega), h2 b, hR1]
      have : BitVec.ofNat 64 n >>> 1 = BitVec.ofNat 64 (n / 2) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ushiftRight, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega),
          Nat.shiftRight_eq_div_pow]
      rw [this]; rfl) ?_
  have g1 : ∀ b, (R1 b).read 1#5 = s := fun b => by rw [hR1]; simp [read_write, h1 b]
  have g4 : ∀ b, (R1 b).read 4#5 = s + BitVec.ofNat 64 n := fun b => by
    rw [hR1]; simp [read_write, h4 b]
  have g14 : ∀ b, (R1 b).read 14#5 = BitVec.ofNat 64 (n / 2) := fun b => by
    rw [hR1]; simp [read_write]
  obtain ⟨R2, hR2⟩ : ∃ R2 : Bool → RegFile, R2 = fun b => (R1 b).write 6#5
      (zb ((E b).mem.read8 (s + BitVec.ofNat 64 0))) := ⟨_, rfl⟩
  refine cpLd8 X C0 0xc6e0 6#5 (.Offset (.gpr 1#5) 0#64) 0 none R2 (pc' := 0x100d6e4#64) rfl ⟨_, rfl⟩
    (by omega) (fun b => by rw [am_off _ _ (by decide), g1 b, a0]) (fun b => by rw [hR2]; rfl) rfl ?_
  obtain ⟨R3, hR3⟩ : ∃ R3 : Bool → RegFile, R3 = fun b => (R2 b).write 10#5
      (zb ((E b).mem.read8 (s + BitVec.ofNat 64 (n - 1)))) := ⟨_, rfl⟩
  refine cpLd8 X C0 0xc6e4 10#5 (.UnscaledOffset (.gpr 4#5) 0xffffffffffffffff#64) (n - 1) none R3
    (pc' := 0x100d6e8#64) rfl ⟨_, rfl⟩ (by omega)
    (fun b => by
      rw [am_un _ _ (by decide),
        show (R2 b).read 4#5 = s + BitVec.ofNat 64 n by rw [hR2]; simp [read_write, g4 b]]
      rw [back s n 1 _ (by omega) (by decide)])
    (fun b => by rw [hR3]; rfl) rfl ?_
  obtain ⟨R4, hR4⟩ : ∃ R4 : Bool → RegFile, R4 = fun b => (R3 b).write 8#5
      (zb ((E b).mem.read8 (s + BitVec.ofNat 64 (n / 2)))) := ⟨_, rfl⟩
  refine cpLd8 X C0 0xc6e8 8#5 (.RegOffset (.gpr 1#5) (.gpr 14#5) .UXTX 0) (n / 2) none R4
    (pc' := 0x100d6ec#64) rfl ⟨_, rfl⟩ (by omega)
    (fun b => by
      rw [am_reg _ _ (by decide) (by decide),
        show (R3 b).read 1#5 = s by rw [hR3, hR2]; simp [read_write, g1 b],
        show (R3 b).read 14#5 = BitVec.ofNat 64 (n / 2) by
          rw [hR3, hR2]; simp [read_write, g14 b]])
    (fun b => by rw [hR4]; rfl) rfl ?_
  have f0 : ∀ b, (R4 b).read 0#5 = d := fun b => by
    rw [hR4, hR3, hR2, hR1]; simp [read_write, h0 b]
  have f5 : ∀ b, (R4 b).read 5#5 = d + BitVec.ofNat 64 n := fun b => by
    rw [hR4, hR3, hR2, hR1]; simp [read_write, h5 b]
  have f6 : ∀ b, (R4 b).read 6#5 = zb ((E b).mem.read8 (s + BitVec.ofNat 64 0)) := fun b => by
    rw [hR4, hR3, hR2]; simp [read_write]
  have f8 : ∀ b, (R4 b).read 8#5 = zb ((E b).mem.read8 (s + BitVec.ofNat 64 (n / 2))) := fun b => by
    rw [hR4]; simp [read_write]
  have f10 : ∀ b, (R4 b).read 10#5 = zb ((E b).mem.read8 (s + BitVec.ofNat 64 (n - 1))) :=
    fun b => by rw [hR4, hR3]; simp [read_write]
  have f14 : ∀ b, (R4 b).read 14#5 = BitVec.ofNat 64 (n / 2) := fun b => by
    rw [hR4, hR3, hR2]; simp [read_write, g14 b]
  have hHi4 : Hi E R4 := by
    rw [hR4, hR3, hR2, hR1]
    exact (((hHi.write 14#5 _ (by decide)).write 6#5 _ (by decide)).write 10#5 _
      (by decide)).write 8#5 _ (by decide)
  refine cpSt8 X C0 0xc6ec 6#5 (.Offset (.gpr 0#5) 0#64) 0 none R4 (pc' := 0x100d6f0#64) rfl ⟨_, rfl⟩
    (by omega) (fun b => by rw [am_off _ _ (by decide), f0 b, a0]) f6 (fun _ => rfl) rfl
    (fun M1 C1 => ?_)
  refine cpSt8 X C1 0xc6f0 8#5 (.RegOffset (.gpr 0#5) (.gpr 14#5) .UXTX 0) (n / 2) none R4
    (pc' := 0x100d6f4#64) rfl ⟨_, rfl⟩ (by omega)
    (fun b => by rw [am_reg _ _ (by decide) (by decide), f0 b, f14 b]) f8 (fun _ => rfl) rfl
    (fun M2 C2 => ?_)
  refine cpSt8 X C2 0xc6f4 10#5 (.UnscaledOffset (.gpr 5#5) 0xffffffffffffffff#64) (n - 1) none R4
    (pc' := 0x100d6f8#64) rfl ⟨_, rfl⟩ (by omega)
    (fun b => by rw [am_un _ _ (by decide), f5 b, back d n 1 _ (by omega) (by decide)]) f10
    (fun _ => rfl) rfl (fun M3 C3 => ?_)
  exact cp_ret X h30 0xc6f8 R4 M3 ps _ _ C3 (fun j hj => by omega) rfl hHi4 f0 hQ

end Q772
end

section
/-!
# q772: `memcpy`, 33 to 128 bytes
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

variable {k : State → State} {E : Bool → State} {Q : (Bool → State) → Prop}
  {d s : BitVec 64} {n : Nat}

/-- The common tail at `d750`: `[0, 64)` and `[n - 32, n)`. -/
theorem cp_tail (X : CCtx E d s n) (h30 : ∀ b, (E b).regs.read 30 = (E false).regs.read 30)
    (hQ : ∀ T, CopyPost E d s n T → Q T) (h64 : 64 < n) (h128 : n ≤ 128)
    (R : Bool → RegFile) (ps : Bool → PState) (M : Bool → Memory) (C : Nat → Prop)
    (hC : Cps E M d s n C) (hmid : n ≤ 96 ∨ ∀ j, n - 64 ≤ j → j < n - 32 → C j) (hHi : Hi E R)
    (h0 : ∀ b, (R b).read 0#5 = d) (h5 : ∀ b, (R b).read 5#5 = d + BitVec.ofNat 64 n)
    (f6 : ∀ b, (R b).read 6#5 = w64 E s b 0) (f7 : ∀ b, (R b).read 7#5 = w64 E s b (0 + 8))
    (f8 : ∀ b, (R b).read 8#5 = w64 E s b 16) (f9 : ∀ b, (R b).read 9#5 = w64 E s b (16 + 8))
    (f14 : ∀ b, (R b).read 14#5 = w64 E s b 32) (f15 : ∀ b, (R b).read 15#5 = w64 E s b (32 + 8))
    (f16 : ∀ b, (R b).read 16#5 = w64 E s b 48) (f17 : ∀ b, (R b).read 17#5 = w64 E s b (48 + 8))
    (f10 : ∀ b, (R b).read 10#5 = w64 E s b (n - 32))
    (f11 : ∀ b, (R b).read 11#5 = w64 E s b (n - 32 + 8))
    (f12 : ∀ b, (R b).read 12#5 = w64 E s b (n - 16))
    (f13 : ∀ b, (R b).read 13#5 = w64 E s b (n - 16 + 8)) :
    Reach k E (S E R M 0x100d750#64 ps) Q := by
  refine cpStp X hC 0xc750 6#5 7#5 0#5 0#64 0 (pc' := 0x100d754#64) rfl (by omega)
    (fun b => by rw [h0 b, a0]) f6 f7 rfl (fun M1 C1 => ?_)
  refine cpStp X C1 0xc754 8#5 9#5 0#5 16#64 16 (pc' := 0x100d758#64) rfl (by omega)
    (fun b => by rw [h0 b]) f8 f9 rfl (fun M2 C2 => ?_)
  refine cpStp X C2 0xc758 14#5 15#5 0#5 32#64 32 (pc' := 0x100d75c#64) rfl (by omega)
    (fun b => by rw [h0 b]) f14 f15 rfl (fun M3 C3 => ?_)
  refine cpStp X C3 0xc75c 16#5 17#5 0#5 48#64 48 (pc' := 0x100d760#64) rfl (by omega)
    (fun b => by rw [h0 b]) f16 f17 rfl (fun M4 C4 => ?_)
  refine cpStp X C4 0xc760 10#5 11#5 5#5 0xffffffffffffffe0#64 (n - 32) (pc' := 0x100d764#64) rfl
    (by omega) (fun b => by rw [h5 b]; exact back d n 32 _ (by omega) (by decide)) f10 f11 rfl
    (fun M5 C5 => ?_)
  refine cpStp X C5 0xc764 12#5 13#5 5#5 0xfffffffffffffff0#64 (n - 16) (pc' := 0x100d768#64) rfl
    (by omega) (fun b => by rw [h5 b]; exact back d n 16 _ (by omega) (by decide)) f12 f13 rfl
    (fun M6 C6 => ?_)
  refine cp_ret X h30 0xc768 R M6 ps _ _ C6 (fun j hj => ?_) rfl hHi h0 hQ
  by_cases a : j < 64
  · omega
  by_cases b : n - 32 ≤ j
  · omega
  rcases hmid with c | c
  · omega
  · have := c j (by omega) (by omega)
    simp only [this, true_or]

theorem cp_33_128 (X : CCtx E d s n) (h30 : ∀ b, (E b).regs.read 30 = (E false).regs.read 30)
    (hQ : ∀ T, CopyPost E d s n T → Q T) (h32 : 32 < n) (h128 : n ≤ 128)
    (R : Bool → RegFile) (ps : Bool → PState) (hHi : Hi E R)
    (h0 : ∀ b, (R b).read 0#5 = d) (h1 : ∀ b, (R b).read 1#5 = s)
    (h2 : ∀ b, (R b).read 2#5 = BitVec.ofNat 64 n)
    (h4 : ∀ b, (R b).read 4#5 = s + BitVec.ofNat 64 n)
    (h5 : ∀ b, (R b).read 5#5 = d + BitVec.ofNat 64 n) :
    Reach k E (S E R (fun b => (E b).mem) 0x100d700#64 ps) Q := by
  have C0 : Cps E (fun b => (E b).mem) d s n (fun _ => False) := fun b => Cp.init _ _ _ _
  have hn := X.hn
  obtain ⟨R1, hR1⟩ : ∃ R1 : Bool → RegFile,
      R1 = fun b => ((R b).write 6#5 (w64 E s b 0)).write 7#5 (w64 E s b (0 + 8)) := ⟨_, rfl⟩
  refine cpLdp X C0 0xc700 6#5 7#5 1#5 0#64 0 R1 (pc' := 0x100d704#64) rfl (by omega)
    (fun b => by rw [h1 b, a0]) (fun b => by rw [hR1]) rfl ?_
  obtain ⟨R2, hR2⟩ : ∃ R2 : Bool → RegFile,
      R2 = fun b => ((R1 b).write 8#5 (w64 E s b 16)).write 9#5 (w64 E s b (16 + 8)) := ⟨_, rfl⟩
  refine cpLdp X C0 0xc704 8#5 9#5 1#5 16#64 16 R2 (pc' := 0x100d708#64) rfl (by omega)
    (fun b => by
      rw [show (R1 b).read 1#5 = s by rw [hR1]; simp [read_write, h1 b]])
    (fun b => by rw [hR2]) rfl ?_
  obtain ⟨R3, hR3⟩ : ∃ R3 : Bool → RegFile, R3 = fun b =>
      ((R2 b).write 10#5 (w64 E s b (n - 32))).write 11#5 (w64 E s b (n - 32 + 8)) := ⟨_, rfl⟩
  refine cpLdp X C0 0xc708 10#5 11#5 4#5 0xffffffffffffffe0#64 (n - 32) R3 (pc' := 0x100d70c#64) rfl
    (by omega)
    (fun b => by
      rw [show (R2 b).read 4#5 = s + BitVec.ofNat 64 n by rw [hR2, hR1]; simp [read_write, h4 b]]
      exact back s n 32 _ (by omega) (by decide))
    (fun b => by rw [hR3]) rfl ?_
  obtain ⟨R4, hR4⟩ : ∃ R4 : Bool → RegFile, R4 = fun b =>
      ((R3 b).write 12#5 (w64 E s b (n - 16))).write 13#5 (w64 E s b (n - 16 + 8)) := ⟨_, rfl⟩
  refine cpLdp X C0 0xc70c 12#5 13#5 4#5 0xfffffffffffffff0#64 (n - 16) R4 (pc' := 0x100d710#64) rfl
    (by omega)
    (fun b => by
      rw [show (R3 b).read 4#5 = s + BitVec.ofNat 64 n by
        rw [hR3, hR2, hR1]; simp [read_write, h4 b]]
      exact back s n 16 _ (by omega) (by decide))
    (fun b => by rw [hR4]) rfl ?_
  have g0 : ∀ b, (R4 b).read 0#5 = d := fun b => by
    rw [hR4, hR3, hR2, hR1]; simp [read_write, h0 b]
  have g1 : ∀ b, (R4 b).read 1#5 = s := fun b => by
    rw [hR4, hR3, hR2, hR1]; simp [read_write, h1 b]
  have g2 : ∀ b, (R4 b).read 2#5 = BitVec.ofNat 64 n := fun b => by
    rw [hR4, hR3, hR2, hR1]; simp [read_write, h2 b]
  have g4 : ∀ b, (R4 b).read 4#5 = s + BitVec.ofNat 64 n := fun b => by
    rw [hR4, hR3, hR2, hR1]; simp [read_write, h4 b]
  have g5 : ∀ b, (R4 b).read 5#5 = d + BitVec.ofNat 64 n := fun b => by
    rw [hR4, hR3, hR2, hR1]; simp [read_write, h5 b]
  have f6 : ∀ b, (R4 b).read 6#5 = w64 E s b 0 := fun b => by
    rw [hR4, hR3, hR2, hR1]; simp [read_write]
  have f7 : ∀ b, (R4 b).read 7#5 = w64 E s b (0 + 8) := fun b => by
    rw [hR4, hR3, hR2, hR1]; simp [read_write]
  have f8 : ∀ b, (R4 b).read 8#5 = w64 E s b 16 := fun b => by
    rw [hR4, hR3, hR2]; simp [read_write]
  have f9 : ∀ b, (R4 b).read 9#5 = w64 E s b (16 + 8) := fun b => by
    rw [hR4, hR3, hR2]; simp [read_write]
  have f10 : ∀ b, (R4 b).read 10#5 = w64 E s b (n - 32) := fun b => by
    rw [hR4, hR3]; simp [read_write]
  have f11 : ∀ b, (R4 b).read 11#5 = w64 E s b (n - 32 + 8) := fun b => by
    rw [hR4, hR3]; simp [read_write]
  have f12 : ∀ b, (R4 b).read 12#5 = w64 E s b (n - 16) := fun b => by
    rw [hR4]; simp [read_write]
  have f13 : ∀ b, (R4 b).read 13#5 = w64 E s b (n - 16 + 8) := fun b => by
    rw [hR4]; simp [read_write]
  have hHi4 : Hi E R4 := by
    rw [hR4, hR3, hR2, hR1]
    exact (((((((hHi.write 6#5 _ (by decide)).write 7#5 _ (by decide)).write 8#5 _
      (by decide)).write 9#5 _ (by decide)).write 10#5 _ (by decide)).write 11#5 _
      (by decide)).write 12#5 _ (by decide)).write 13#5 _ (by decide)
  -- cmp x2, #0x40 ; b.hi
  obtain ⟨ps1, hps1⟩ : ∃ ps1 : Bool → PState,
      ps1 = fun _ => cmp64 (BitVec.ofNat 64 n) 64#64 := ⟨_, rfl⟩
  refine sA X.env (X.codes C0) 0xc710 (.addSubImm .W64 .SUBS .xzr (.gpr 2#5) 64#12 false)
    0x100d714#64 R4 ps1 (fun b => (E b).vregs) rfl
    (fun b => by rw [x_cmpImm (by decide), g2 b, hps1]; rfl) ?_
  have hi1 : ∀ b, ConditionHolds .HI (ps1 b) = decide (64 < n) := fun b => by
    rw [hps1, cond_hi, toNat_ofNat_lt hn]; rfl
  by_cases h64 : 64 < n
  rotate_left
  · refine sA X.env (X.codes C0) 0xc714 (.bCond .HI 0x1c#64) 0x100d718#64 R4 ps1
      (fun b => (E b).vregs) rfl
      (fun b => x_bcond _ _ _ (by rw [hi1 b, decide_eq_false h64]; rfl)) ?_
    refine cpStp X C0 0xc718 6#5 7#5 0#5 0#64 0 (pc' := 0x100d71c#64) rfl (by omega)
      (fun b => by rw [g0 b, a0]) f6 f7 rfl (fun M1 C1 => ?_)
    refine cpStp X C1 0xc71c 8#5 9#5 0#5 16#64 16 (pc' := 0x100d720#64) rfl (by omega)
      (fun b => by rw [g0 b]) f8 f9 rfl (fun M2 C2 => ?_)
    refine cpStp X C2 0xc720 10#5 11#5 5#5 0xffffffffffffffe0#64 (n - 32) (pc' := 0x100d724#64) rfl
      (by omega) (fun b => by rw [g5 b]; exact back d n 32 _ (by omega) (by decide)) f10 f11 rfl
      (fun M3 C3 => ?_)
    refine cpStp X C3 0xc724 12#5 13#5 5#5 0xfffffffffffffff0#64 (n - 16) (pc' := 0x100d728#64) rfl
      (by omega) (fun b => by rw [g5 b]; exact back d n 16 _ (by omega) (by decide)) f12 f13 rfl
      (fun M4 C4 => ?_)
    exact cp_ret X h30 0xc728 R4 M4 ps1 _ _ C4 (fun j hj => by omega) rfl hHi4 g0 hQ
  refine sA X.env (X.codes C0) 0xc714 (.bCond .HI 0x1c#64) 0x100d730#64 R4 ps1
    (fun b => (E b).vregs) rfl
    (fun b => x_bcond _ _ _ (by rw [hi1 b, decide_eq_true h64]; rfl)) ?_
  obtain ⟨R5, hR5⟩ : ∃ R5 : Bool → RegFile,
      R5 = fun b => ((R4 b).write 14#5 (w64 E s b 32)).write 15#5 (w64 E s b (32 + 8)) := ⟨_, rfl⟩
  refine cpLdp X C0 0xc730 14#5 15#5 1#5 32#64 32 R5 (pc' := 0x100d734#64) rfl (by omega)
    (fun b => by rw [g1 b]) (fun b => by rw [hR5]) rfl ?_
  obtain ⟨R6, hR6⟩ : ∃ R6 : Bool → RegFile,
      R6 = fun b => ((R5 b).write 16#5 (w64 E s b 48)).write 17#5 (w64 E s b (48 + 8)) := ⟨_, rfl⟩
  refine cpLdp X C0 0xc734 16#5 17#5 1#5 48#64 48 R6 (pc' := 0x100d738#64) rfl (by omega)
    (fun b => by rw [show (R5 b).read 1#5 = s by rw [hR5]; simp [read_write, g1 b]])
    (fun b => by rw [hR6]) rfl ?_
  have hHi6 : Hi E R6 := by
    rw [hR6, hR5]
    exact (((hHi4.write 14#5 _ (by decide)).write 15#5 _ (by decide)).write 16#5 _
      (by decide)).write 17#5 _ (by decide)
  have keep : ∀ j : BitVec 5, j ≠ 14#5 → j ≠ 15#5 → j ≠ 16#5 → j ≠ 17#5 →
      ∀ b, (R6 b).read j = (R4 b).read j := fun j a1 a2 a3 a4 b => by
    rw [hR6, hR5]; simp [read_write, a1, a2, a3, a4]
  have q0 : ∀ b, (R6 b).read 0#5 = d := fun b => by
    rw [keep _ (by decide) (by decide) (by decide) (by decide), g0 b]
  have q2 : ∀ b, (R6 b).read 2#5 = BitVec.ofNat 64 n := fun b => by
    rw [keep _ (by decide) (by decide) (by decide) (by decide), g2 b]
  have q4 : ∀ b, (R6 b).read 4#5 = s + BitVec.ofNat 64 n := fun b => by
    rw [keep _ (by decide) (by decide) (by decide) (by decide), g4 b]
  have q5 : ∀ b, (R6 b).read 5#5 = d + BitVec.ofNat 64 n := fun b => by
    rw [keep _ (by decide) (by decide) (by decide) (by decide), g5 b]
  have q14 : ∀ b, (R6 b).read 14#5 = w64 E s b 32 := fun b => by
    rw [hR6, hR5]; simp [read_write]
  have q15 : ∀ b, (R6 b).read 15#5 = w64 E s b (32 + 8) := fun b => by
    rw [hR6, hR5]; simp [read_write]
  have q16 : ∀ b, (R6 b).read 16#5 = w64 E s b 48 := fun b => by rw [hR6]; simp [read_write]
  have q17 : ∀ b, (R6 b).read 17#5 = w64 E s b (48 + 8) := fun b => by
    rw [hR6]; simp [read_write]
  have q : ∀ j : BitVec 5, j ≠ 14#5 → j ≠ 15#5 → j ≠ 16#5 → j ≠ 17#5 →
      ∀ v : Bool → BitVec 64, (∀ b, (R4 b).read j = v b) → ∀ b, (R6 b).read j = v b :=
    fun j a1 a2 a3 a4 v h b => (keep j a1 a2 a3 a4 b).trans (h b)
  have q6 := q 6#5 (by decide) (by decide) (by decide) (by decide) _ f6
  have q7 := q 7#5 (by decide) (by decide) (by decide) (by decide) _ f7
  have q8 := q 8#5 (by decide) (by decide) (by decide) (by decide) _ f8
  have q9 := q 9#5 (by decide) (by decide) (by decide) (by decide) _ f9
  have q10 := q 10#5 (by decide) (by decide) (by decide) (by decide) _ f10
  have q11 := q 11#5 (by decide) (by decide) (by decide) (by decide) _ f11
  have q12 := q 12#5 (by decide) (by decide) (by decide) (by decide) _ f12
  have q13 := q 13#5 (by decide) (by decide) (by decide) (by decide) _ f13
  obtain ⟨ps2, hps2⟩ : ∃ ps2 : Bool → PState,
      ps2 = fun _ => cmp64 (BitVec.ofNat 64 n) 96#64 := ⟨_, rfl⟩
  refine sA X.env (X.codes C0) 0xc738 (.addSubImm .W64 .SUBS .xzr (.gpr 2#5) 96#12 false)
    0x100d73c#64 R6 ps2 (fun b => (E b).vregs) rfl
    (fun b => by rw [x_cmpImm (by decide), q2 b, hps2]; rfl) ?_
  have ls : ∀ b, ConditionHolds .LS (ps2 b) = decide (n ≤ 96) := fun b => by
    rw [hps2, cond_ls, toNat_ofNat_lt hn]; rfl
  by_cases h96 : n ≤ 96
  · refine sA X.env (X.codes C0) 0xc73c (.bCond .LS 0x14#64) 0x100d750#64 R6 ps2
      (fun b => (E b).vregs) rfl
      (fun b => x_bcond _ _ _ (by rw [ls b, decide_eq_true h96]; rfl)) ?_
    exact cp_tail X h30 hQ h64 h128 R6 ps2 _ _ C0 (Or.inl h96) hHi6 q0 q5 q6 q7 q8 q9 q14 q15
      q16 q17 q10 q11 q12 q13
  refine sA X.env (X.codes C0) 0xc73c (.bCond .LS 0x14#64) 0x100d740#64 R6 ps2
    (fun b => (E b).vregs) rfl
    (fun b => x_bcond _ _ _ (by rw [ls b, decide_eq_false h96]; rfl)) ?_
  obtain ⟨R7, hR7⟩ : ∃ R7 : Bool → RegFile, R7 = fun b =>
      ((R6 b).write 2#5 (w64 E s b (n - 64))).write 3#5 (w64 E s b (n - 64 + 8)) := ⟨_, rfl⟩
  refine cpLdp X C0 0xc740 2#5 3#5 4#5 0xffffffffffffffc0#64 (n - 64) R7 (pc' := 0x100d744#64) rfl
    (by omega) (fun b => by rw [q4 b]; exact back s n 64 _ (by omega) (by decide))
    (fun b => by rw [hR7]) rfl ?_
  obtain ⟨R8, hR8⟩ : ∃ R8 : Bool → RegFile, R8 = fun b =>
      ((R7 b).write 1#5 (w64 E s b (n - 48))).write 4#5 (w64 E s b (n - 48 + 8)) := ⟨_, rfl⟩
  refine cpLdp X C0 0xc744 1#5 4#5 4#5 0xffffffffffffffd0#64 (n - 48) R8 (pc' := 0x100d748#64) rfl
    (by omega)
    (fun b => by
      rw [show (R7 b).read 4#5 = s + BitVec.ofNat 64 n by rw [hR7]; simp [read_write, q4 b]]
      exact back s n 48 _ (by omega) (by decide))
    (fun b => by rw [hR8]) rfl ?_
  have keep8 : ∀ j : BitVec 5, j ≠ 1#5 → j ≠ 2#5 → j ≠ 3#5 → j ≠ 4#5 →
      ∀ v : Bool → BitVec 64, (∀ b, (R6 b).read j = v b) → ∀ b, (R8 b).read j = v b :=
    fun j a1 a2 a3 a4 v h b => by
      rw [hR8, hR7]; simp [read_write, a1, a2, a3, a4, h b]
  have k0 := keep8 0#5 (by decide) (by decide) (by decide) (by decide) _ q0
  have k5 := keep8 5#5 (by decide) (by decide) (by decide) (by decide) _ q5
  have u2 : ∀ b, (R8 b).read 2#5 = w64 E s b (n - 64) := fun b => by
    rw [hR8, hR7]; simp [read_write]
  have u3 : ∀ b, (R8 b).read 3#5 = w64 E s b (n - 64 + 8) := fun b => by
    rw [hR8, hR7]; simp [read_write]
  have u1 : ∀ b, (R8 b).read 1#5 = w64 E s b (n - 48) := fun b => by rw [hR8]; simp [read_write]
  have u4 : ∀ b, (R8 b).read 4#5 = w64 E s b (n - 48 + 8) := fun b => by
    rw [hR8]; simp [read_write]
  have hHi8 : Hi E R8 := by
    rw [hR8, hR7]
    exact (((hHi6.write 2#5 _ (by decide)).write 3#5 _ (by decide)).write 1#5 _
      (by decide)).write 4#5 _ (by decide)
  refine cpStp X C0 0xc748 2#5 3#5 5#5 0xffffffffffffffc0#64 (n - 64) (pc' := 0x100d74c#64) rfl
    (by omega) (fun b => by rw [k5 b]; exact back d n 64 _ (by omega) (by decide)) u2 u3 rfl
    (fun M1 C1 => ?_)
  refine cpStp X C1 0xc74c 1#5 4#5 5#5 0xffffffffffffffd0#64 (n - 48) (pc' := 0x100d750#64) rfl
    (by omega) (fun b => by rw [k5 b]; exact back d n 48 _ (by omega) (by decide)) u1 u4 rfl
    (fun M2 C2 => ?_)
  exact cp_tail X h30 hQ h64 h128 R8 ps2 M2 _ C2 (Or.inr (fun j a b => by omega)) hHi8 k0 k5
    (keep8 6#5 (by decide) (by decide) (by decide) (by decide) _ q6)
    (keep8 7#5 (by decide) (by decide) (by decide) (by decide) _ q7)
    (keep8 8#5 (by decide) (by decide) (by decide) (by decide) _ q8)
    (keep8 9#5 (by decide) (by decide) (by decide) (by decide) _ q9)
    (keep8 14#5 (by decide) (by decide) (by decide) (by decide) _ q14)
    (keep8 15#5 (by decide) (by decide) (by decide) (by decide) _ q15)
    (keep8 16#5 (by decide) (by decide) (by decide) (by decide) _ q16)
    (keep8 17#5 (by decide) (by decide) (by decide) (by decide) _ q17)
    (keep8 10#5 (by decide) (by decide) (by decide) (by decide) _ q10)
    (keep8 11#5 (by decide) (by decide) (by decide) (by decide) _ q11)
    (keep8 12#5 (by decide) (by decide) (by decide) (by decide) _ q12)
    (keep8 13#5 (by decide) (by decide) (by decide) (by decide) _ q13)

end Q772
end

section
/-!
# q772: `memcpy`, more than 128 bytes, and its dispatch
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

variable {k : State → State} {E : Bool → State} {Q : (Bool → State) → Prop}
  {d s : BitVec 64} {n : Nat}

/-- The registers at the head of the loop (`d7a0`) and at its exit (`d7c8`): the bytes below `o`
are copied, and the next 64 are in `x6`–`x13`. -/
structure BigR (E : Bool → State) (d s : BitVec 64) (n o : Nat) (R : Bool → RegFile) : Prop where
  hi : Hi E R
  x0 : ∀ b, (R b).read 0#5 = d
  x1 : ∀ b, (R b).read 1#5 = s + BitVec.ofNat 64 (o + 48)
  x3 : ∀ b, (R b).read 3#5 = d + BitVec.ofNat 64 o - 16#64
  x4 : ∀ b, (R b).read 4#5 = s + BitVec.ofNat 64 n
  x5 : ∀ b, (R b).read 5#5 = d + BitVec.ofNat 64 n
  x6 : ∀ b, (R b).read 6#5 = w64 E s b o
  x7 : ∀ b, (R b).read 7#5 = w64 E s b (o + 8)
  x8 : ∀ b, (R b).read 8#5 = w64 E s b (o + 16)
  x9 : ∀ b, (R b).read 9#5 = w64 E s b (o + 16 + 8)
  x10 : ∀ b, (R b).read 10#5 = w64 E s b (o + 32)
  x11 : ∀ b, (R b).read 11#5 = w64 E s b (o + 32 + 8)
  x12 : ∀ b, (R b).read 12#5 = w64 E s b (o + 48)
  x13 : ∀ b, (R b).read 13#5 = w64 E s b (o + 48 + 8)

theorem x3off (d : BitVec 64) (o m : Nat) (c : BitVec 64) (hc : c = BitVec.ofNat 64 (m + 16)) :
    d + BitVec.ofNat 64 o - 16#64 + c = d + BitVec.ofNat 64 (o + m) := by
  rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, subk _ 16 m c hc, add_add]

/-- The tail at `d7c8`. -/
theorem cp_bigtail (X : CCtx E d s n) (h30 : ∀ b, (E b).regs.read 30 = (E false).regs.read 30)
    (hQ : ∀ T, CopyPost E d s n T → Q T) (o : Nat) (hlo : o + 64 ≤ n) (hhi : n ≤ o + 128)
    (R : Bool → RegFile) (ps : Bool → PState) (M : Bool → Memory)
    (hC : Cps E M d s n (fun j => j < o)) (r : BigR E d s n o R) :
    Reach k E (S E R M 0x100d7c8#64 ps) Q := by
  have hn := X.hn
  obtain ⟨R1, hR1⟩ : ∃ R1 : Bool → RegFile, R1 = fun b =>
      ((R b).write 14#5 (w64 E s b (n - 64))).write 15#5 (w64 E s b (n - 64 + 8)) := ⟨_, rfl⟩
  refine cpLdp X hC 0xc7c8 14#5 15#5 4#5 0xffffffffffffffc0#64 (n - 64) R1 (pc' := 0x100d7cc#64) rfl
    (by omega) (fun b => by rw [r.x4 b]; exact back s n 64 _ (by omega) (by decide))
    (fun b => by rw [hR1]) rfl ?_
  have k1 : ∀ j : BitVec 5, j ≠ 14#5 → j ≠ 15#5 → ∀ v : Bool → BitVec 64,
      (∀ b, (R b).read j = v b) → ∀ b, (R1 b).read j = v b := fun j a1 a2 v h b => by
    rw [hR1]; simp [read_write, a1, a2, h b]
  have z3 := k1 3#5 (by decide) (by decide) _ r.x3
  have z4 := k1 4#5 (by decide) (by decide) _ r.x4
  refine cpStp X hC 0xc7cc 6#5 7#5 3#5 16#64 o (pc' := 0x100d7d0#64) rfl (by omega)
    (fun b => by rw [z3 b]; exact x3off d o 0 _ (by rfl))
    (k1 6#5 (by decide) (by decide) _ r.x6) (k1 7#5 (by decide) (by decide) _ r.x7) rfl
    (fun M1 C1 => ?_)
  obtain ⟨R2, hR2⟩ : ∃ R2 : Bool → RegFile, R2 = fun b =>
      ((R1 b).write 6#5 (w64 E s b (n - 48))).write 7#5 (w64 E s b (n - 48 + 8)) := ⟨_, rfl⟩
  refine cpLdp X C1 0xc7d0 6#5 7#5 4#5 0xffffffffffffffd0#64 (n - 48) R2 (pc' := 0x100d7d4#64) rfl
    (by omega) (fun b => by rw [z4 b]; exact back s n 48 _ (by omega) (by decide))
    (fun b => by rw [hR2]) rfl ?_
  have k2 : ∀ j : BitVec 5, j ≠ 6#5 → j ≠ 7#5 → ∀ v : Bool → BitVec 64,
      (∀ b, (R1 b).read j = v b) → ∀ b, (R2 b).read j = v b := fun j a1 a2 v h b => by
    rw [hR2]; simp [read_write, a1, a2, h b]
  refine cpStp X C1 0xc7d4 8#5 9#5 3#5 32#64 (o + 16) (pc' := 0x100d7d8#64) rfl (by omega)
    (fun b => by
      rw [k2 3#5 (by decide) (by decide) _ z3 b]; exact x3off d o 16 _ (by rfl))
    (k2 8#5 (by decide) (by decide) _ (k1 8#5 (by decide) (by decide) _ r.x8))
    (k2 9#5 (by decide) (by decide) _ (k1 9#5 (by decide) (by decide) _ r.x9)) rfl
    (fun M2 C2 => ?_)
  obtain ⟨R3, hR3⟩ : ∃ R3 : Bool → RegFile, R3 = fun b =>
      ((R2 b).write 8#5 (w64 E s b (n - 32))).write 9#5 (w64 E s b (n - 32 + 8)) := ⟨_, rfl⟩
  refine cpLdp X C2 0xc7d8 8#5 9#5 4#5 0xffffffffffffffe0#64 (n - 32) R3 (pc' := 0x100d7dc#64) rfl
    (by omega)
    (fun b => by
      rw [k2 4#5 (by decide) (by decide) _ z4 b]; exact back s n 32 _ (by omega) (by decide))
    (fun b => by rw [hR3]) rfl ?_
  have k3 : ∀ j : BitVec 5, j ≠ 8#5 → j ≠ 9#5 → ∀ v : Bool → BitVec 64,
      (∀ b, (R2 b).read j = v b) → ∀ b, (R3 b).read j = v b := fun j a1 a2 v h b => by
    rw [hR3]; simp [read_write, a1, a2, h b]
  refine cpStp X C2 0xc7dc 10#5 11#5 3#5 48#64 (o + 32) (pc' := 0x100d7e0#64) rfl (by omega)
    (fun b => by
      rw [k3 3#5 (by decide) (by decide) _ (k2 3#5 (by decide) (by decide) _ z3) b]
      exact x3off d o 32 _ (by rfl))
    (k3 10#5 (by decide) (by decide) _ (k2 10#5 (by decide) (by decide) _
      (k1 10#5 (by decide) (by decide) _ r.x10)))
    (k3 11#5 (by decide) (by decide) _ (k2 11#5 (by decide) (by decide) _
      (k1 11#5 (by decide) (by decide) _ r.x11))) rfl
    (fun M3 C3 => ?_)
  obtain ⟨R4, hR4⟩ : ∃ R4 : Bool → RegFile, R4 = fun b =>
      ((R3 b).write 10#5 (w64 E s b (n - 16))).write 11#5 (w64 E s b (n - 16 + 8)) := ⟨_, rfl⟩
  refine cpLdp X C3 0xc7e0 10#5 11#5 4#5 0xfffffffffffffff0#64 (n - 16) R4 (pc' := 0x100d7e4#64) rfl
    (by omega)
    (fun b => by
      rw [k3 4#5 (by decide) (by decide) _ (k2 4#5 (by decide) (by decide) _ z4) b]
      exact back s n 16 _ (by omega) (by decide))
    (fun b => by rw [hR4]) rfl ?_
  have k4 : ∀ j : BitVec 5, j ≠ 10#5 → j ≠ 11#5 → ∀ v : Bool → BitVec 64,
      (∀ b, (R3 b).read j = v b) → ∀ b, (R4 b).read j = v b := fun j a1 a2 v h b => by
    rw [hR4]; simp [read_write, a1, a2, h b]
  have all4 : ∀ j : BitVec 5, j ≠ 14#5 → j ≠ 15#5 → j ≠ 6#5 → j ≠ 7#5 → j ≠ 8#5 → j ≠ 9#5 →
      j ≠ 10#5 → j ≠ 11#5 → ∀ v : Bool → BitVec 64,
      (∀ b, (R b).read j = v b) → ∀ b, (R4 b).read j = v b :=
    fun j a1 a2 a3 a4 a5 a6 a7 a8 v h =>
      k4 j a7 a8 v (k3 j a5 a6 v (k2 j a3 a4 v (k1 j a1 a2 v h)))
  have v14 : ∀ b, (R4 b).read 14#5 = w64 E s b (n - 64) := fun b => by
    rw [hR4, hR3, hR2, hR1]; simp [read_write]
  have v15 : ∀ b, (R4 b).read 15#5 = w64 E s b (n - 64 + 8) := fun b => by
    rw [hR4, hR3, hR2, hR1]; simp [read_write]
  have v6 : ∀ b, (R4 b).read 6#5 = w64 E s b (n - 48) := fun b => by
    rw [hR4, hR3, hR2]; simp [read_write]
  have v7 : ∀ b, (R4 b).read 7#5 = w64 E s b (n - 48 + 8) := fun b => by
    rw [hR4, hR3, hR2]; simp [read_write]
  have v8 : ∀ b, (R4 b).read 8#5 = w64 E s b (n - 32) := fun b => by
    rw [hR4, hR3]; simp [read_write]
  have v9 : ∀ b, (R4 b).read 9#5 = w64 E s b (n - 32 + 8) := fun b => by
    rw [hR4, hR3]; simp [read_write]
  have v10 : ∀ b, (R4 b).read 10#5 = w64 E s b (n - 16) := fun b => by rw [hR4]; simp [read_write]
  have v11 : ∀ b, (R4 b).read 11#5 = w64 E s b (n - 16 + 8) := fun b => by
    rw [hR4]; simp [read_write]
  have w0 := all4 0#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) _ r.x0
  have w3 := all4 3#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) _ r.x3
  have w5 := all4 5#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) _ r.x5
  have w12 := all4 12#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) _ r.x12
  have w13 := all4 13#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) _ r.x13
  have hHi4 : Hi E R4 := by
    rw [hR4, hR3, hR2, hR1]
    exact (((((((r.hi.write 14#5 _ (by decide)).write 15#5 _ (by decide)).write 6#5 _
      (by decide)).write 7#5 _ (by decide)).write 8#5 _ (by decide)).write 9#5 _
      (by decide)).write 10#5 _ (by decide)).write 11#5 _ (by decide)
  refine cpStp X C3 0xc7e4 12#5 13#5 3#5 64#64 (o + 48) (pc' := 0x100d7e8#64) rfl (by omega)
    (fun b => by rw [w3 b]; exact x3off d o 48 _ (by rfl)) w12 w13 rfl (fun M4 C4 => ?_)
  refine cpStp X C4 0xc7e8 14#5 15#5 5#5 0xffffffffffffffc0#64 (n - 64) (pc' := 0x100d7ec#64) rfl
    (by omega) (fun b => by rw [w5 b]; exact back d n 64 _ (by omega) (by decide)) v14 v15 rfl
    (fun M5 C5 => ?_)
  refine cpStp X C5 0xc7ec 6#5 7#5 5#5 0xffffffffffffffd0#64 (n - 48) (pc' := 0x100d7f0#64) rfl
    (by omega) (fun b => by rw [w5 b]; exact back d n 48 _ (by omega) (by decide)) v6 v7 rfl
    (fun M6 C6 => ?_)
  refine cpStp X C6 0xc7f0 8#5 9#5 5#5 0xffffffffffffffe0#64 (n - 32) (pc' := 0x100d7f4#64) rfl
    (by omega) (fun b => by rw [w5 b]; exact back d n 32 _ (by omega) (by decide)) v8 v9 rfl
    (fun M7 C7 => ?_)
  refine cpStp X C7 0xc7f4 10#5 11#5 5#5 0xfffffffffffffff0#64 (n - 16) (pc' := 0x100d7f8#64) rfl
    (by omega) (fun b => by rw [w5 b]; exact back d n 16 _ (by omega) (by decide)) v10 v11 rfl
    (fun M8 C8 => ?_)
  refine cp_ret X h30 0xc7f8 R4 M8 ps _ _ C8 (fun j hj => ?_) rfl hHi4 w0 hQ
  by_cases a : j < o
  · simp only [a, true_or]
  omega

/-- The loop at `d7a0`. -/
theorem cp_loop (X : CCtx E d s n) (h30 : ∀ b, (E b).regs.read 30 = (E false).regs.read 30)
    (hQ : ∀ T, CopyPost E d s n T → Q T) :
    ∀ m o (R : Bool → RegFile) (ps : Bool → PState) (M : Bool → Memory), n ≤ o + m →
      o + 128 < n → Cps E M d s n (fun j => j < o) → BigR E d s n o R →
      (∀ b, (R b).read 2#5 = BitVec.ofNat 64 (n - 128 - o)) →
      Reach k E (S E R M 0x100d7a0#64 ps) Q := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro o R ps M hm hlt hC r h2
    have hn := X.hn
    -- stp x6, x7, [x3, #16]
    refine cpStp X hC 0xc7a0 6#5 7#5 3#5 16#64 o (pc' := 0x100d7a4#64) rfl (by omega)
      (fun b => by rw [r.x3 b]; exact x3off d o 0 _ (by rfl)) r.x6 r.x7 rfl (fun M1 C1 => ?_)
    obtain ⟨R1, hR1⟩ : ∃ R1 : Bool → RegFile, R1 = fun b =>
        ((R b).write 6#5 (w64 E s b (o + 64))).write 7#5 (w64 E s b (o + 64 + 8)) := ⟨_, rfl⟩
    refine cpLdp X C1 0xc7a4 6#5 7#5 1#5 16#64 (o + 64) R1 (pc' := 0x100d7a8#64) rfl (by omega)
      (fun b => by
        rw [r.x1 b, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_add])
      (fun b => by rw [hR1]) rfl ?_
    have k1 : ∀ j : BitVec 5, j ≠ 6#5 → j ≠ 7#5 → ∀ v : Bool → BitVec 64,
        (∀ b, (R b).read j = v b) → ∀ b, (R1 b).read j = v b := fun j a1 a2 v h b => by
      rw [hR1]; simp [read_write, a1, a2, h b]
    refine cpStp X C1 0xc7a8 8#5 9#5 3#5 32#64 (o + 16) (pc' := 0x100d7ac#64) rfl (by omega)
      (fun b => by
        rw [k1 3#5 (by decide) (by decide) _ r.x3 b]; exact x3off d o 16 _ (by rfl))
      (k1 8#5 (by decide) (by decide) _ r.x8) (k1 9#5 (by decide) (by decide) _ r.x9) rfl
      (fun M2 C2 => ?_)
    obtain ⟨R2, hR2⟩ : ∃ R2 : Bool → RegFile, R2 = fun b =>
        ((R1 b).write 8#5 (w64 E s b (o + 80))).write 9#5 (w64 E s b (o + 80 + 8)) := ⟨_, rfl⟩
    refine cpLdp X C2 0xc7ac 8#5 9#5 1#5 32#64 (o + 80) R2 (pc' := 0x100d7b0#64) rfl (by omega)
      (fun b => by
        rw [k1 1#5 (by decide) (by decide) _ r.x1 b,
          show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, add_add])
      (fun b => by rw [hR2]) rfl ?_
    have k2 : ∀ j : BitVec 5, j ≠ 8#5 → j ≠ 9#5 → ∀ v : Bool → BitVec 64,
        (∀ b, (R1 b).read j = v b) → ∀ b, (R2 b).read j = v b := fun j a1 a2 v h b => by
      rw [hR2]; simp [read_write, a1, a2, h b]
    refine cpStp X C2 0xc7b0 10#5 11#5 3#5 48#64 (o + 32) (pc' := 0x100d7b4#64) rfl (by omega)
      (fun b => by
        rw [k2 3#5 (by decide) (by decide) _ (k1 3#5 (by decide) (by decide) _ r.x3) b]
        exact x3off d o 32 _ (by rfl))
      (k2 10#5 (by decide) (by decide) _ (k1 10#5 (by decide) (by decide) _ r.x10))
      (k2 11#5 (by decide) (by decide) _ (k1 11#5 (by decide) (by decide) _ r.x11)) rfl
      (fun M3 C3 => ?_)
    obtain ⟨R3, hR3⟩ : ∃ R3 : Bool → RegFile, R3 = fun b =>
        ((R2 b).write 10#5 (w64 E s b (o + 96))).write 11#5 (w64 E s b (o + 96 + 8)) := ⟨_, rfl⟩
    refine cpLdp X C3 0xc7b4 10#5 11#5 1#5 48#64 (o + 96) R3 (pc' := 0x100d7b8#64) rfl (by omega)
      (fun b => by
        rw [k2 1#5 (by decide) (by decide) _ (k1 1#5 (by decide) (by decide) _ r.x1) b,
          show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, add_add])
      (fun b => by rw [hR3]) rfl ?_
    have k3 : ∀ j : BitVec 5, j ≠ 10#5 → j ≠ 11#5 → ∀ v : Bool → BitVec 64,
        (∀ b, (R2 b).read j = v b) → ∀ b, (R3 b).read j = v b := fun j a1 a2 v h b => by
      rw [hR3]; simp [read_write, a1, a2, h b]
    obtain ⟨R4, hR4⟩ : ∃ R4 : Bool → RegFile, R4 = fun b =>
        (R3 b).write 3#5 (d + BitVec.ofNat 64 (o + 48)) := ⟨_, rfl⟩
    refine cpStpPre X C3 0xc7b8 12#5 13#5 3#5 64#64 (o + 48) (pc' := 0x100d7bc#64) R4 rfl (by omega)
      (fun b => by
        rw [k3 3#5 (by decide) (by decide) _ (k2 3#5 (by decide) (by decide) _
          (k1 3#5 (by decide) (by decide) _ r.x3)) b]
        exact x3off d o 48 _ (by rfl))
      (k3 12#5 (by decide) (by decide) _ (k2 12#5 (by decide) (by decide) _
        (k1 12#5 (by decide) (by decide) _ r.x12)))
      (k3 13#5 (by decide) (by decide) _ (k2 13#5 (by decide) (by decide) _
        (k1 13#5 (by decide) (by decide) _ r.x13)))
      (fun b => by rw [hR4]) rfl (fun M4 C4 => ?_)
    have k4 : ∀ j : BitVec 5, j ≠ 3#5 → ∀ v : Bool → BitVec 64,
        (∀ b, (R3 b).read j = v b) → ∀ b, (R4 b).read j = v b := fun j a1 v h b => by
      rw [hR4]; simp [read_write, a1, h b]
    obtain ⟨R5, hR5⟩ : ∃ R5 : Bool → RegFile, R5 = fun b =>
        (((R4 b).write 1#5 (s + BitVec.ofNat 64 (o + 112))).write 12#5
          (w64 E s b (o + 112))).write 13#5 (w64 E s b (o + 112 + 8)) := ⟨_, rfl⟩
    refine cpLdpPre X C4 0xc7bc 12#5 13#5 1#5 64#64 (o + 112) R5 (pc' := 0x100d7c0#64) rfl (by omega)
      (fun b => by
        rw [k4 1#5 (by decide) _ (k3 1#5 (by decide) (by decide) _ (k2 1#5 (by decide) (by decide) _
          (k1 1#5 (by decide) (by decide) _ r.x1))) b,
          show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, add_add])
      (fun b => by rw [hR5]) rfl ?_
    have k5 : ∀ j : BitVec 5, j ≠ 1#5 → j ≠ 12#5 → j ≠ 13#5 → ∀ v : Bool → BitVec 64,
        (∀ b, (R4 b).read j = v b) → ∀ b, (R5 b).read j = v b := fun j a1 a2 a3 v h b => by
      rw [hR5]; simp [read_write, a1, a2, a3, h b]
    have all5 : ∀ j : BitVec 5, j ≠ 6#5 → j ≠ 7#5 → j ≠ 8#5 → j ≠ 9#5 → j ≠ 10#5 → j ≠ 11#5 →
        j ≠ 3#5 → j ≠ 1#5 → j ≠ 12#5 → j ≠ 13#5 → ∀ v : Bool → BitVec 64,
        (∀ b, (R b).read j = v b) → ∀ b, (R5 b).read j = v b :=
      fun j a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 v h =>
        k5 j a8 a9 a10 v (k4 j a7 v (k3 j a5 a6 v (k2 j a3 a4 v (k1 j a1 a2 v h))))
    have u2 := all5 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) _ h2
    -- subs x2, x2, #0x40
    obtain ⟨R6, hR6⟩ : ∃ R6 : Bool → RegFile, R6 = fun b =>
        (R5 b).write 2#5 (BitVec.ofNat 64 (n - 128 - o) - 64#64) := ⟨_, rfl⟩
    obtain ⟨ps1, hps1⟩ : ∃ ps1 : Bool → PState,
        ps1 = fun _ => cmp64 (BitVec.ofNat 64 (n - 128 - o)) 64#64 := ⟨_, rfl⟩
    refine sA X.env (X.codes C4) 0xc7c0 (.addSubImm .W64 .SUBS (.gpr 2#5) (.gpr 2#5) 64#12 false)
      0x100d7c4#64 R6 ps1 (fun b => (E b).vregs) rfl
      (fun b => by rw [x_subsImm (by decide) (by decide), u2 b, hR6, hps1]; rfl) ?_
    have k6 : ∀ j : BitVec 5, j ≠ 2#5 → ∀ v : Bool → BitVec 64,
        (∀ b, (R5 b).read j = v b) → ∀ b, (R6 b).read j = v b := fun j a1 v h b => by
      rw [hR6]; simp [read_write, a1, h b]
    have C5 : Cps E M4 d s n (fun j => j < o + 64) :=
      C4.mono (fun j hj h => by omega)
    have hHi6 : Hi E R6 := by
      rw [hR6, hR5, hR4, hR3, hR2, hR1]
      exact ((((((((((((r.hi.write 6#5 _ (by decide)).write 7#5 _ (by decide)).write 8#5 _
        (by decide)).write 9#5 _ (by decide)).write 10#5 _ (by decide)).write 11#5 _
        (by decide)).write 3#5 _ (by decide)).write 1#5 _ (by decide)).write 12#5 _
        (by decide)).write 13#5 _ (by decide)).write 2#5 _ (by decide)))
    have big : BigR E d s n (o + 64) R6 := by
      refine ⟨hHi6, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact k6 0#5 (by decide) _ (all5 0#5 (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _ r.x0)
      · intro b
        rw [hR6, hR5, show o + 64 + 48 = o + 112 by omega]; simp [read_write]
      · intro b
        rw [hR6, hR5, hR4]; simp [read_write]
        rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
          show o + 64 = o + 48 + 16 by omega, ← add_add d (o + 48), BitVec.add_sub_cancel]
      · exact k6 4#5 (by decide) _ (all5 4#5 (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _ r.x4)
      · exact k6 5#5 (by decide) _ (all5 5#5 (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _ r.x5)
      · intro b
        rw [hR6, hR5, hR4, hR3, hR2, hR1]; simp [read_write]
      · intro b
        rw [hR6, hR5, hR4, hR3, hR2, hR1]; simp [read_write]
      · intro b
        rw [hR6, hR5, hR4, hR3, hR2, show o + 64 + 16 = o + 80 by omega]; simp [read_write]
      · intro b
        rw [hR6, hR5, hR4, hR3, hR2, show o + 64 + 16 = o + 80 by omega]; simp [read_write]
      · intro b
        rw [hR6, hR5, hR4, hR3, show o + 64 + 32 = o + 96 by omega]; simp [read_write]
      · intro b
        rw [hR6, hR5, hR4, hR3, show o + 64 + 32 = o + 96 by omega]; simp [read_write]
      · intro b
        rw [hR6, hR5, show o + 64 + 48 = o + 112 by omega]; simp [read_write]
      · intro b
        rw [hR6, hR5, show o + 64 + 48 = o + 112 by omega]; simp [read_write]
    have hi : ∀ b, ConditionHolds .HI (ps1 b) = decide (o + 64 + 128 < n) := fun b => by
      rw [hps1, cond_hi, toNat_ofNat_lt (n := n - 128 - o) (by omega),
        toNat_ofNat_lt (n := 64) (by omega)]
      exact decide_eq_decide.mpr (by omega)
    by_cases c : o + 64 + 128 < n
    · refine sA X.env (X.codes C5) 0xc7c4 (.bCond .HI 0xffffffffffffffdc#64) 0x100d7a0#64 R6 ps1
        (fun b => (E b).vregs) rfl
        (fun b => x_bcond _ _ _ (by rw [hi b, decide_eq_true c]; rfl)) ?_
      refine ih (m - 64) (by omega) (o + 64) R6 ps1 M4 (by omega) c C5 big (fun b => ?_)
      have : BitVec.ofNat 64 (n - 128 - o) - 64#64 = BitVec.ofNat 64 (n - 128 - (o + 64)) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      rw [hR6, ← this]; simp [read_write]
    · refine sA X.env (X.codes C5) 0xc7c4 (.bCond .HI 0xffffffffffffffdc#64) 0x100d7c8#64 R6 ps1
        (fun b => (E b).vregs) rfl
        (fun b => x_bcond _ _ _ (by rw [hi b, decide_eq_false c]; rfl)) ?_
      exact cp_bigtail X h30 hQ (o + 64) (by omega) (by omega) R6 ps1 M4 C5 big

/-- `n + (d % 16)` does not wrap: the destination holds no code. -/
theorem nk_lt (X : CCtx E d s n) (h128 : 128 < n) : n + d.toNat % 16 < 2 ^ 64 := by
  have hn := X.hn
  have dn := X.dn
  refine Nat.lt_of_le_of_ne (by omega) (fun h => ?_)
  have hd : d.toNat < 16 := by omega
  have : InBuf (d, n) (0x1001000#64) := by
    show d.toNat ≤ _ ∧ _ < d.toNat + n
    rw [show (0x1001000#64 : BitVec 64).toNat = 0x1001000 from rfl]
    omega
  obtain ⟨j, hj, e⟩ := inbuf_iff this
  have rw1 := (X.wr false j hj).1
  rw [← e] at rw1
  have c := (X.code false 0 (by omega)).1
  rw [show (0x1001000#64 + BitVec.ofNat 64 0 : BitVec 64) = 0x1001000#64 from rfl, rw1] at c
  exact absurd c (by decide)

theorem cp_big (X : CCtx E d s n) (h30 : ∀ b, (E b).regs.read 30 = (E false).regs.read 30)
    (hQ : ∀ T, CopyPost E d s n T → Q T) (h128 : 128 < n)
    (R : Bool → RegFile) (ps : Bool → PState) (hHi : Hi E R)
    (h0 : ∀ b, (R b).read 0#5 = d) (h1 : ∀ b, (R b).read 1#5 = s)
    (h2 : ∀ b, (R b).read 2#5 = BitVec.ofNat 64 n)
    (h4 : ∀ b, (R b).read 4#5 = s + BitVec.ofNat 64 n)
    (h5 : ∀ b, (R b).read 5#5 = d + BitVec.ofNat 64 n) :
    Reach k E (S E R (fun b => (E b).mem) 0x100d770#64 ps) Q := by
  have C0 : Cps E (fun b => (E b).mem) d s n (fun _ => False) := fun b => Cp.init _ _ _ _
  have hn := X.hn
  have hnk := nk_lt X h128
  obtain ⟨kk, hkk⟩ : ∃ kk, kk = d.toNat % 16 := ⟨_, rfl⟩
  rw [← hkk] at hnk
  have hk15 : kk ≤ 15 := by omega
  obtain ⟨R1, hR1⟩ : ∃ R1 : Bool → RegFile,
      R1 = fun b => ((R b).write 12#5 (w64 E s b 0)).write 13#5 (w64 E s b (0 + 8)) := ⟨_, rfl⟩
  refine cpLdp X C0 0xc770 12#5 13#5 1#5 0#64 0 R1 (pc' := 0x100d774#64) rfl (by omega)
    (fun b => by rw [h1 b, a0]) (fun b => by rw [hR1]) rfl ?_
  have k1 : ∀ j : BitVec 5, j ≠ 12#5 → j ≠ 13#5 → ∀ v : Bool → BitVec 64,
      (∀ b, (R b).read j = v b) → ∀ b, (R1 b).read j = v b := fun j a1 a2 v h b => by
    rw [hR1]; simp [read_write, a1, a2, h b]
  obtain ⟨R2, hR2⟩ : ∃ R2 : Bool → RegFile,
      R2 = fun b => (R1 b).write 14#5 (BitVec.ofNat 64 kk) := ⟨_, rfl⟩
  refine sA X.env (X.codes C0) 0xc774 (.logicalImm .W64 .AND (.gpr 14#5) (.gpr 0#5) 0xf#64)
    0x100d778#64 R2 ps (fun b => (E b).vregs) rfl
    (fun b => by
      rw [x_and (by decide) (by decide), k1 0#5 (by decide) (by decide) _ h0 b, and15, ← hkk, hR2] <;> rfl)
    ?_
  have k2 : ∀ j : BitVec 5, j ≠ 14#5 → ∀ v : Bool → BitVec 64,
      (∀ b, (R1 b).read j = v b) → ∀ b, (R2 b).read j = v b := fun j a1 v h b => by
    rw [hR2]; simp [read_write, a1, h b]
  obtain ⟨R3, hR3⟩ : ∃ R3 : Bool → RegFile,
      R3 = fun b => (R2 b).write 3#5 (d - BitVec.ofNat 64 kk) := ⟨_, rfl⟩
  refine sA X.env (X.codes C0) 0xc778
    (.logicalImm .W64 .AND (.gpr 3#5) (.gpr 0#5) 0xfffffffffffffff0#64) 0x100d77c#64 R3 ps
    (fun b => (E b).vregs) rfl
    (fun b => by
      rw [x_and (by decide) (by decide),
        k2 0#5 (by decide) _ (k1 0#5 (by decide) (by decide) _ h0) b, andm16, ← hkk, hR3] <;> rfl) ?_
  have k3 : ∀ j : BitVec 5, j ≠ 3#5 → ∀ v : Bool → BitVec 64,
      (∀ b, (R2 b).read j = v b) → ∀ b, (R3 b).read j = v b := fun j a1 v h b => by
    rw [hR3]; simp [read_write, a1, h b]
  have x14 : ∀ b, (R3 b).read 14#5 = BitVec.ofNat 64 kk := fun b => by
    rw [hR3, hR2]; simp [read_write]
  obtain ⟨R4, hR4⟩ : ∃ R4 : Bool → RegFile,
      R4 = fun b => (R3 b).write 1#5 (s - BitVec.ofNat 64 kk) := ⟨_, rfl⟩
  refine sA X.env (X.codes C0) 0xc77c (.addSubShift .W64 .SUB (.gpr 1#5) (.gpr 1#5) (.gpr 14#5) .LSL 0)
    0x100d780#64 R4 ps (fun b => (E b).vregs) rfl
    (fun b => by
      rw [x_subReg (by decide) (by decide) (by decide),
        k3 1#5 (by decide) _ (k2 1#5 (by decide) _ (k1 1#5 (by decide) (by decide) _ h1)) b,
        x14 b, hR4] <;> rfl) ?_
  have k4 : ∀ j : BitVec 5, j ≠ 1#5 → ∀ v : Bool → BitVec 64,
      (∀ b, (R3 b).read j = v b) → ∀ b, (R4 b).read j = v b := fun j a1 v h b => by
    rw [hR4]; simp [read_write, a1, h b]
  obtain ⟨R5, hR5⟩ : ∃ R5 : Bool → RegFile,
      R5 = fun b => (R4 b).write 2#5 (BitVec.ofNat 64 (n + kk)) := ⟨_, rfl⟩
  refine sA X.env (X.codes C0) 0xc780 (.addSubShift .W64 .ADD (.gpr 2#5) (.gpr 2#5) (.gpr 14#5) .LSL 0)
    0x100d784#64 R5 ps (fun b => (E b).vregs) rfl
    (fun b => by
      rw [x_addReg (by decide) (by decide) (by decide),
        k4 2#5 (by decide) _ (k3 2#5 (by decide) _ (k2 2#5 (by decide) _
          (k1 2#5 (by decide) (by decide) _ h2))) b,
        k4 14#5 (by decide) _ x14 b, ← BitVec.ofNat_add, hR5] <;> rfl) ?_
  have k5 : ∀ j : BitVec 5, j ≠ 2#5 → ∀ v : Bool → BitVec 64,
      (∀ b, (R4 b).read j = v b) → ∀ b, (R5 b).read j = v b := fun j a1 v h b => by
    rw [hR5]; simp [read_write, a1, h b]
  have y1 : ∀ b, (R5 b).read 1#5 = s - BitVec.ofNat 64 kk := fun b => by
    rw [hR5, hR4]; simp [read_write]
  -- ldp x6, x7, [x1, #16]
  obtain ⟨o, ho⟩ : ∃ o, o = 16 - kk := ⟨_, rfl⟩
  have eo : ∀ (c : BitVec 64) (m : Nat), c = BitVec.ofNat 64 (o + m + kk) →
      s - BitVec.ofNat 64 kk + c = s + BitVec.ofNat 64 (o + m) := fun c m h => subk _ _ _ _ h
  obtain ⟨R6, hR6⟩ : ∃ R6 : Bool → RegFile,
      R6 = fun b => ((R5 b).write 6#5 (w64 E s b o)).write 7#5 (w64 E s b (o + 8)) := ⟨_, rfl⟩
  refine cpLdp X C0 0xc784 6#5 7#5 1#5 16#64 o R6 (pc' := 0x100d788#64) rfl (by omega)
    (fun b => by
      rw [y1 b]; exact eo _ 0 (by rw [show o + 0 + kk = 16 by omega]))
    (fun b => by rw [hR6]) rfl ?_
  have k6 : ∀ j : BitVec 5, j ≠ 6#5 → j ≠ 7#5 → ∀ v : Bool → BitVec 64,
      (∀ b, (R5 b).read j = v b) → ∀ b, (R6 b).read j = v b := fun j a1 a2 v h b => by
    rw [hR6]; simp [read_write, a1, a2, h b]
  have all6 : ∀ j : BitVec 5, j ≠ 12#5 → j ≠ 13#5 → j ≠ 14#5 → j ≠ 3#5 → j ≠ 1#5 → j ≠ 2#5 →
      j ≠ 6#5 → j ≠ 7#5 → ∀ v : Bool → BitVec 64,
      (∀ b, (R b).read j = v b) → ∀ b, (R6 b).read j = v b :=
    fun j a1 a2 a3 a4 a5 a6 a7 a8 v h =>
      k6 j a7 a8 v (k5 j a6 v (k4 j a5 v (k3 j a4 v (k2 j a3 v (k1 j a1 a2 v h)))))
  have z0 := all6 0#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) _ h0
  have z12 : ∀ b, (R6 b).read 12#5 = w64 E s b 0 := fun b => by
    rw [hR6, hR5, hR4, hR3, hR2, hR1]; simp [read_write]
  have z13 : ∀ b, (R6 b).read 13#5 = w64 E s b (0 + 8) := fun b => by
    rw [hR6, hR5, hR4, hR3, hR2, hR1]; simp [read_write]
  refine cpStp X C0 0xc788 12#5 13#5 0#5 0#64 0 (pc' := 0x100d78c#64) rfl (by omega)
    (fun b => by rw [z0 b, a0]) z12 z13 rfl (fun M1 C1 => ?_)
  have z1 : ∀ b, (R6 b).read 1#5 = s - BitVec.ofNat 64 kk :=
    k6 1#5 (by decide) (by decide) _ y1
  obtain ⟨R7, hR7⟩ : ∃ R7 : Bool → RegFile,
      R7 = fun b => ((R6 b).write 8#5 (w64 E s b (o + 16))).write 9#5 (w64 E s b (o + 16 + 8)) :=
    ⟨_, rfl⟩
  refine cpLdp X C1 0xc78c 8#5 9#5 1#5 32#64 (o + 16) R7 (pc' := 0x100d790#64) rfl (by omega)
    (fun b => by rw [z1 b]; exact eo _ 16 (by rw [show o + 16 + kk = 32 by omega]))
    (fun b => by rw [hR7]) rfl ?_
  have k7 : ∀ j : BitVec 5, j ≠ 8#5 → j ≠ 9#5 → ∀ v : Bool → BitVec 64,
      (∀ b, (R6 b).read j = v b) → ∀ b, (R7 b).read j = v b := fun j a1 a2 v h b => by
    rw [hR7]; simp [read_write, a1, a2, h b]
  obtain ⟨R8, hR8⟩ : ∃ R8 : Bool → RegFile,
      R8 = fun b => ((R7 b).write 10#5 (w64 E s b (o + 32))).write 11#5 (w64 E s b (o + 32 + 8)) :=
    ⟨_, rfl⟩
  refine cpLdp X C1 0xc790 10#5 11#5 1#5 48#64 (o + 32) R8 (pc' := 0x100d794#64) rfl (by omega)
    (fun b => by
      rw [k7 1#5 (by decide) (by decide) _ z1 b]
      exact eo _ 32 (by rw [show o + 32 + kk = 48 by omega]))
    (fun b => by rw [hR8]) rfl ?_
  have k8 : ∀ j : BitVec 5, j ≠ 10#5 → j ≠ 11#5 → ∀ v : Bool → BitVec 64,
      (∀ b, (R7 b).read j = v b) → ∀ b, (R8 b).read j = v b := fun j a1 a2 v h b => by
    rw [hR8]; simp [read_write, a1, a2, h b]
  obtain ⟨R9, hR9⟩ : ∃ R9 : Bool → RegFile,
      R9 = fun b => (((R8 b).write 1#5 (s + BitVec.ofNat 64 (o + 48))).write 12#5
        (w64 E s b (o + 48))).write 13#5 (w64 E s b (o + 48 + 8)) := ⟨_, rfl⟩
  refine cpLdpPre X C1 0xc794 12#5 13#5 1#5 64#64 (o + 48) R9 (pc' := 0x100d798#64) rfl (by omega)
    (fun b => by
      rw [k8 1#5 (by decide) (by decide) _ (k7 1#5 (by decide) (by decide) _ z1) b]
      exact eo _ 48 (by rw [show o + 48 + kk = 64 by omega]))
    (fun b => by rw [hR9]) rfl ?_
  have k9 : ∀ j : BitVec 5, j ≠ 1#5 → j ≠ 12#5 → j ≠ 13#5 → ∀ v : Bool → BitVec 64,
      (∀ b, (R8 b).read j = v b) → ∀ b, (R9 b).read j = v b := fun j a1 a2 a3 v h b => by
    rw [hR9]; simp [read_write, a1, a2, a3, h b]
  have t2 : ∀ b, (R9 b).read 2#5 = BitVec.ofNat 64 (n + kk) := fun b => by
    rw [hR9, hR8, hR7, hR6, hR5]; simp [read_write]
  obtain ⟨R10, hR10⟩ : ∃ R10 : Bool → RegFile, R10 = fun b =>
      (R9 b).write 2#5 (BitVec.ofNat 64 (n + kk) - 144#64) := ⟨_, rfl⟩
  obtain ⟨ps1, hps1⟩ : ∃ ps1 : Bool → PState,
      ps1 = fun _ => cmp64 (BitVec.ofNat 64 (n + kk)) 144#64 := ⟨_, rfl⟩
  refine sA X.env (X.codes C1) 0xc798 (.addSubImm .W64 .SUBS (.gpr 2#5) (.gpr 2#5) 144#12 false)
    0x100d79c#64 R10 ps1 (fun b => (E b).vregs) rfl
    (fun b => by rw [x_subsImm (by decide) (by decide), t2 b, hR10, hps1]; rfl) ?_
  have C2 : Cps E M1 d s n (fun j => j < o) := C1.mono (fun j hj h => by omega)
  have hHi10 : Hi E R10 := by
    rw [hR10, hR9, hR8, hR7, hR6, hR5, hR4, hR3, hR2, hR1]
    exact ((((((((((((((((((hHi.write 12#5 _ (by decide)).write 13#5 _ (by decide)).write 14#5 _
      (by decide)).write 3#5 _ (by decide)).write 1#5 _ (by decide)).write 2#5 _
      (by decide)).write 6#5 _ (by decide)).write 7#5 _ (by decide)).write 8#5 _
      (by decide)).write 9#5 _ (by decide)).write 10#5 _ (by decide)).write 11#5 _
      (by decide)).write 1#5 _ (by decide)).write 12#5 _ (by decide)).write 13#5 _
      (by decide)).write 2#5 _ (by decide))))
  have big : BigR E d s n o R10 := by
    have all10 : ∀ j : BitVec 5, j ≠ 12#5 → j ≠ 13#5 → j ≠ 14#5 → j ≠ 3#5 → j ≠ 1#5 → j ≠ 2#5 →
        j ≠ 6#5 → j ≠ 7#5 → j ≠ 8#5 → j ≠ 9#5 → j ≠ 10#5 → j ≠ 11#5 → ∀ v : Bool → BitVec 64,
        (∀ b, (R b).read j = v b) → ∀ b, (R10 b).read j = v b := by
      intro j a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 v h b
      have := k9 j a5 a1 a2 v (k8 j a11 a12 v (k7 j a9 a10 v
        (all6 j a1 a2 a3 a4 a5 a6 a7 a8 v h))) b
      rw [hR10]; simp [read_write, a6, this]
    refine ⟨hHi10, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact all10 0#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _ h0
    · intro b; rw [hR10, hR9]; simp [read_write]
    · intro b
      rw [hR10, hR9, hR8, hR7, hR6, hR5, hR4, hR3]; simp [read_write]
      rw [show o = 16 - kk from ho, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl]
      have : BitVec.ofNat 64 16 = BitVec.ofNat 64 (16 - kk) + BitVec.ofNat 64 kk := by
        rw [← BitVec.ofNat_add]; congr 1; omega
      rw [this]
      bv_omega
    · exact all10 4#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _ h4
    · exact all10 5#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _ h5
    · intro b; rw [hR10, hR9, hR8, hR7, hR6]; simp [read_write]
    · intro b; rw [hR10, hR9, hR8, hR7, hR6]; simp [read_write]
    · intro b; rw [hR10, hR9, hR8, hR7]; simp [read_write]
    · intro b; rw [hR10, hR9, hR8, hR7]; simp [read_write]
    · intro b; rw [hR10, hR9, hR8]; simp [read_write]
    · intro b; rw [hR10, hR9, hR8]; simp [read_write]
    · intro b; rw [hR10, hR9]; simp [read_write]
    · intro b; rw [hR10, hR9]; simp [read_write]
  have ls : ∀ b, ConditionHolds .LS (ps1 b) = decide (n + kk ≤ 144) := fun b => by
    rw [hps1, cond_ls, toNat_ofNat_lt (n := n + kk) hnk, toNat_ofNat_lt (n := 144) (by omega)]
  by_cases c : n + kk ≤ 144
  · refine sA X.env (X.codes C2) 0xc79c (.bCond .LS 0x2c#64) 0x100d7c8#64 R10 ps1
      (fun b => (E b).vregs) rfl
      (fun b => x_bcond _ _ _ (by rw [ls b, decide_eq_true c]; rfl)) ?_
    exact cp_bigtail X h30 hQ o (by omega) (by omega) R10 ps1 M1 C2 big
  · refine sA X.env (X.codes C2) 0xc79c (.bCond .LS 0x2c#64) 0x100d7a0#64 R10 ps1
      (fun b => (E b).vregs) rfl
      (fun b => x_bcond _ _ _ (by rw [ls b, decide_eq_false c]; rfl)) ?_
    refine cp_loop X h30 hQ n o R10 ps1 M1 (by omega) (by omega) C2 big (fun b => ?_)
    have : BitVec.ofNat 64 (n + kk) - 144#64 = BitVec.ofNat 64 (n - 128 - o) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    rw [hR10, ← this]; simp [read_write]

/-- `memcpy` from its entry. -/
theorem cp_all (X : CCtx E d s n) (h30 : ∀ b, (E b).regs.read 30 = (E false).regs.read 30)
    (hQ : ∀ T, CopyPost E d s n T → Q T) (R : Bool → RegFile) (ps : Bool → PState) (hHi : Hi E R)
    (h0 : ∀ b, (R b).read 0#5 = d) (h1 : ∀ b, (R b).read 1#5 = s)
    (h2 : ∀ b, (R b).read 2#5 = BitVec.ofNat 64 n) :
    Reach k E (S E R (fun b => (E b).mem) 0x100d670#64 ps) Q := by
  have C0 : Cps E (fun b => (E b).mem) d s n (fun _ => False) := fun b => Cp.init _ _ _ _
  have hn := X.hn
  obtain ⟨R1, hR1⟩ : ∃ R1 : Bool → RegFile,
      R1 = fun b => (R b).write 4#5 (s + BitVec.ofNat 64 n) := ⟨_, rfl⟩
  refine sA X.env (X.codes C0) 0xc670 (.addSubShift .W64 .ADD (.gpr 4#5) (.gpr 1#5) (.gpr 2#5) .LSL 0)
    0x100d674#64 R1 ps (fun b => (E b).vregs) rfl
    (fun b => by rw [x_addReg (by decide) (by decide) (by decide), h1 b, h2 b, hR1] <;> rfl) ?_
  obtain ⟨R2, hR2⟩ : ∃ R2 : Bool → RegFile,
      R2 = fun b => (R1 b).write 5#5 (d + BitVec.ofNat 64 n) := ⟨_, rfl⟩
  refine sA X.env (X.codes C0) 0xc674 (.addSubShift .W64 .ADD (.gpr 5#5) (.gpr 0#5) (.gpr 2#5) .LSL 0)
    0x100d678#64 R2 ps (fun b => (E b).vregs) rfl
    (fun b => by
      rw [x_addReg (by decide) (by decide) (by decide),
        show (R1 b).read 0#5 = d by rw [hR1]; simp [read_write, h0 b],
        show (R1 b).read 2#5 = BitVec.ofNat 64 n by rw [hR1]; simp [read_write, h2 b], hR2] <;> rfl) ?_
  have g0 : ∀ b, (R2 b).read 0#5 = d := fun b => by rw [hR2, hR1]; simp [read_write, h0 b]
  have g1 : ∀ b, (R2 b).read 1#5 = s := fun b => by rw [hR2, hR1]; simp [read_write, h1 b]
  have g2 : ∀ b, (R2 b).read 2#5 = BitVec.ofNat 64 n := fun b => by
    rw [hR2, hR1]; simp [read_write, h2 b]
  have g4 : ∀ b, (R2 b).read 4#5 = s + BitVec.ofNat 64 n := fun b => by
    rw [hR2, hR1]; simp [read_write]
  have g5 : ∀ b, (R2 b).read 5#5 = d + BitVec.ofNat 64 n := fun b => by rw [hR2]; simp [read_write]
  have hHi2 : Hi E R2 := by
    rw [hR2, hR1]
    exact (hHi.write 4#5 _ (by decide)).write 5#5 _ (by decide)
  obtain ⟨p1, hp1⟩ : ∃ p1 : Bool → PState, p1 = fun _ => cmp64 (BitVec.ofNat 64 n) 128#64 := ⟨_, rfl⟩
  refine sA X.env (X.codes C0) 0xc678 (.addSubImm .W64 .SUBS .xzr (.gpr 2#5) 128#12 false)
    0x100d67c#64 R2 p1 (fun b => (E b).vregs) rfl
    (fun b => by rw [x_cmpImm (by decide), g2 b, hp1]; rfl) ?_
  have c1 : ∀ b, ConditionHolds .HI (p1 b) = decide (128 < n) := fun b => by
    rw [hp1, cond_hi, toNat_ofNat_lt (n := n) hn, toNat_ofNat_lt (n := 128) (by omega)]
  by_cases h128 : 128 < n
  · refine sA X.env (X.codes C0) 0xc67c (.bCond .HI 0xf4#64) 0x100d770#64 R2 p1
      (fun b => (E b).vregs) rfl
      (fun b => x_bcond _ _ _ (by rw [c1 b, decide_eq_true h128]; rfl)) ?_
    exact cp_big X h30 hQ h128 R2 p1 hHi2 g0 g1 g2 g4 g5
  refine sA X.env (X.codes C0) 0xc67c (.bCond .HI 0xf4#64) 0x100d680#64 R2 p1
    (fun b => (E b).vregs) rfl
    (fun b => x_bcond _ _ _ (by rw [c1 b, decide_eq_false h128]; rfl)) ?_
  obtain ⟨p2, hp2⟩ : ∃ p2 : Bool → PState, p2 = fun _ => cmp64 (BitVec.ofNat 64 n) 32#64 := ⟨_, rfl⟩
  refine sA X.env (X.codes C0) 0xc680 (.addSubImm .W64 .SUBS .xzr (.gpr 2#5) 32#12 false)
    0x100d684#64 R2 p2 (fun b => (E b).vregs) rfl
    (fun b => by rw [x_cmpImm (by decide), g2 b, hp2]; rfl) ?_
  have c2 : ∀ b, ConditionHolds .HI (p2 b) = decide (32 < n) := fun b => by
    rw [hp2, cond_hi, toNat_ofNat_lt (n := n) hn, toNat_ofNat_lt (n := 32) (by omega)]
  by_cases h32 : 32 < n
  · refine sA X.env (X.codes C0) 0xc684 (.bCond .HI 0x7c#64) 0x100d700#64 R2 p2
      (fun b => (E b).vregs) rfl
      (fun b => x_bcond _ _ _ (by rw [c2 b, decide_eq_true h32]; rfl)) ?_
    exact cp_33_128 X h30 hQ h32 (by omega) R2 p2 hHi2 g0 g1 g2 g4 g5
  refine sA X.env (X.codes C0) 0xc684 (.bCond .HI 0x7c#64) 0x100d688#64 R2 p2
    (fun b => (E b).vregs) rfl
    (fun b => x_bcond _ _ _ (by rw [c2 b, decide_eq_false h32]; rfl)) ?_
  obtain ⟨p3, hp3⟩ : ∃ p3 : Bool → PState, p3 = fun _ => cmp64 (BitVec.ofNat 64 n) 16#64 := ⟨_, rfl⟩
  refine sA X.env (X.codes C0) 0xc688 (.addSubImm .W64 .SUBS .xzr (.gpr 2#5) 16#12 false)
    0x100d68c#64 R2 p3 (fun b => (E b).vregs) rfl
    (fun b => by rw [x_cmpImm (by decide), g2 b, hp3]; rfl) ?_
  have c3 : ∀ b, ConditionHolds .CC (p3 b) = decide (n < 16) := fun b => by
    rw [hp3, cond_cc, toNat_ofNat_lt (n := n) hn, toNat_ofNat_lt (n := 16) (by omega)]
  by_cases h16 : n < 16
  · refine sA X.env (X.codes C0) 0xc68c (.bCond .CC 0x18#64) 0x100d6a4#64 R2 p3
      (fun b => (E b).vregs) rfl
      (fun b => x_bcond _ _ _ (by rw [c3 b, decide_eq_true h16]; rfl)) ?_
    exact cp_lt16 X h30 hQ h16 R2 p3 hHi2 g0 g1 g2 g4 g5
  refine sA X.env (X.codes C0) 0xc68c (.bCond .CC 0x18#64) 0x100d690#64 R2 p3
    (fun b => (E b).vregs) rfl
    (fun b => x_bcond _ _ _ (by rw [c3 b, decide_eq_false h16]; rfl)) ?_
  exact cp_16_32 X h30 hQ (by omega) (by omega) R2 p3 hHi2 g0 g1 g4 g5

end Q772
end

section
/-!
# q772: closing a leaf call that writes one buffer, and `memcpy`
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

/-- What a call that may use the caller-saved vector registers keeps of the entry state. -/
structure Fr' (E T : State) : Prop where
  regs : ∀ i : BitVec 5, 18 < i.toNat → T.regs.read i = E.regs.read i
  sp : T.sp = E.sp
  vlo : ∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat ≤ 15 →
    (T.vregs.read i).extractLsb' 0 64 = (E.vregs.read i).extractLsb' 0 64
  status : T.status = E.status
  tp : T.tpidrEl0 = E.tpidrEl0
  fpsr : T.fpsr = E.fpsr
  dit : T.dit = E.dit
  excl : T.exclFails = E.exclFails
  os : T.os = E.os

theorem Fr.weak {E T : State} (h : Fr E T) : Fr' E T :=
  ⟨h.regs, h.sp, fun i _ _ => by rw [h.vregs], h.status, h.tp, h.fpsr, h.dit, h.excl, h.os⟩

/-- The closing step of a leaf call that writes the buffer `x`. -/
theorem close_wr {sec : Secrets} {stackLo : BitVec 64} {sh : PlainShape} {x : Buf}
    {extra : BitVec 64 → Prop} {E T : Bool → State} (hl : LowEq sec (E false) (E true))
    (hout : ∀ a, InBuf x a → PlainOut sh a)
    (ra : BitVec 64) (hra : ∀ b, (E b).regs.read 30 = ra) (hrun : ∀ b, (E b).status = .Running)
    (hf : ∀ b, Fr' (E b) (T b)) (w : ∀ b, Wrote (InBuf x) (E b).mem (T b).mem)
    (hpc : ∀ b, (T b).pc = ra)
    (h0 : (T false).regs.read 0#5 = (T true).regs.read 0#5)
    (hmem : ∀ a, InBuf x a → ¬ extra a → (T false).mem.read8 a = (T true).mem.read8 a) :
    LowEq (Secrets.afterCall (sec.minusMem (InBuf x)) (fun i => i = 0#5) extra) (T false) (T true) ∧
      ∀ b, PlainPost stackLo sh (E b) (T b) ∧ (T b).dit = (E b).dit := by
  obtain ⟨lreg, lvl, lvh, -, lperm, lvm, lmem, lsp, -, ltp, lfpsr, ldit, lexcl, lst, los⟩ := hl
  refine ⟨⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun h => ?_, fun a => ?_, fun a => ?_,
    fun a ha => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun b => ⟨?_, (hf b).dit⟩⟩
  · simp only [Secrets.afterCall, Secrets.minusMem] at hi
    by_cases h18 : i.toNat ≤ 18
    · have hp : i = 0#5 := Classical.byContradiction fun h => hi (Or.inr ⟨h18, h⟩)
      rw [hp]; exact h0
    · rw [(hf false).regs i (by omega), (hf true).regs i (by omega)]
      exact lreg i (fun h => hi (Or.inl h))
  · simp only [Secrets.afterCall, Secrets.minusMem] at hi
    have c : 8 ≤ i.toNat ∧ i.toNat ≤ 15 := Classical.byContradiction fun h => hi (Or.inr h)
    rw [(hf false).vlo i c.1 c.2, (hf true).vlo i c.1 c.2]
    exact lvl i (fun h => hi (Or.inl h))
  · exact (hi trivial).elim
  · exact (h trivial).elim
  · rw [(w false).perm, (w true).perm]; exact lperm a
  · rw [(w false).vm, (w true).vm]; exact lvm a
  · by_cases hx : InBuf x a
    · exact hmem a hx (fun h => ha (Or.inr h))
    · rw [(w false).rd a hx, (w true).rd a hx]
      exact lmem a (fun h => ha (Or.inl ⟨h, hx⟩))
  · rw [(hf false).sp, (hf true).sp]; exact lsp
  · rw [hpc, hpc]
  · rw [(hf false).tp, (hf true).tp]; exact ltp
  · rw [(hf false).fpsr, (hf true).fpsr]; exact lfpsr
  · rw [(hf false).dit, (hf true).dit]; exact ldit
  · rw [(hf false).excl, (hf true).excl]; exact lexcl
  · rw [(hf false).status, (hf true).status]; exact lst
  · rw [(hf false).os, (hf true).os]; exact los
  · refine ⟨⟨(hf b).status.trans (hrun b), by rw [hpc, hra], (hf b).sp,
        fun i h _ => (hf b).regs i (by omega), (hf b).vlo⟩,
      fun a ha => ⟨(w b).perm a, (w b).vm a, (w b).rd a (fun h => ha (Or.inl (hout a h)))⟩,
      fun a _ => ⟨(w b).perm a, (w b).vm a⟩, (hf b).os, (hf b).tp, (hf b).dit⟩

theorem returnSites_memcpy : returnSites memcpyAddr =
    [0x1003ca4#64, 0x1004064#64, 0x1004160#64, 0x10041f4#64, 0x100438c#64, 0x10043dc#64,
     0x10046f8#64, 0x1004790#64, 0x1005f28#64, 0x1005f58#64, 0x100af0c#64, 0x100bbd0#64,
     0x100cfa8#64] := by
  decide +kernel

theorem memcpy_lo : ∀ r ∈ returnSites memcpyAddr, r.toNat < 0x100d670 ∨ 0x100daa0 ≤ r.toNat := by
  rw [returnSites_memcpy]; simp

/-- The entry states of a copy: the argument registers and the buffers. -/
structure CopyEntry (E : Bool → State) (d s : BitVec 64) (n : Nat) : Prop where
  env : Env E
  code : ∀ b, Code (E b).mem
  dn : d.toNat + n ≤ 2 ^ 64
  sn : s.toNat + n ≤ 2 ^ 64
  hn : n < 2 ^ 64
  rd : ∀ b j, j < n → IsReadable (E b).mem (s + BitVec.ofNat 64 j)
  wr : ∀ b, RwN (E b).mem d n
  x0 : ∀ b, (E b).regs.read 0#5 = d
  x1 : ∀ b, (E b).regs.read 1#5 = s
  x2 : ∀ b, (E b).regs.read 2#5 = BitVec.ofNat 64 n

/-- A copy contract, from the run of the code. -/
theorem copy_wrap (k : State → State) (entry : BitVec 64)
    (pre : PlainArgs CopyArgs → State → Prop)
    (hlo : ∀ r ∈ returnSites entry, r.toNat < 0x100d670 ∨ 0x100daa0 ≤ r.toNat)
    (main : ∀ (p : PlainArgs CopyArgs) (s₀ : State) (E : Bool → State), pre p s₀ → E false = s₀ →
      CopyEntry E p.arg.dst p.arg.src p.arg.n → (∀ b, (E b).pc = entry) →
      (∀ b, (E b).regs.read 30 = (E false).regs.read 30) →
      Reach k E E (fun T => CopyPost E p.arg.dst p.arg.src p.arg.n T)) :
    PlainCall (kernelProgram k) entry copyShape pre copySecOut
      (fun p s₀ s => s.regs.read 0 = p.arg.dst ∧
        readBytes s.mem p.arg.dst p.arg.n = readBytes s₀.mem p.arg.src p.arg.n) := by
  refine Q794.plainCall_of_runs k ?_
  intro p s1 s2 hpc1 hrun1 hi1 hi2 _ _ h1 h2 hlow
  obtain ⟨hdit1, -, hra1, ⟨hpre1, hs1⟩⟩ := h1
  obtain ⟨hdit2, -, -, ⟨hpre2, -⟩⟩ := h2
  have h30s : ¬ p.sec.regs 30 := hpre1.2.2.2.2.2.1
  obtain ⟨E, E1, E2, hE, hcode, himg, hpc, h30⟩ :=
    mkRun hrun1 hlow hpc1 hdit1 hdit2 hra1 h30s hlo hi1 hi2
  have pres : ∀ b, PlainPre p.sec p.stackLo (copyShape p) (E b) := by
    intro b; cases b
    · rw [E1]; exact hpre1
    · rw [E2]; exact hpre2
  obtain ⟨n, hnd⟩ : ∃ n, n = p.arg.n := ⟨_, rfl⟩
  have mo : (p.arg.dst, p.arg.n) ∈ (copyShape p).outs := List.mem_singleton.mpr rfl
  have mi : (p.arg.src, p.arg.n) ∈ (copyShape p).ins := List.mem_singleton.mpr rfl
  have md : (p.arg.dst, p.arg.n) ∈ (copyShape p).ins ++ (copyShape p).outs :=
    List.mem_append_right _ mo
  have ms : (p.arg.src, p.arg.n) ∈ (copyShape p).ins ++ (copyShape p).outs :=
    List.mem_append_left _ mi
  have bd := hpre1.2.2.2.2.2.2.1 _ md
  have bs := hpre1.2.2.2.2.2.2.1 _ ms
  have dn : p.arg.dst.toNat + p.arg.n ≤ 2 ^ 64 := bd.2
  have sn : p.arg.src.toNat + p.arg.n ≤ 2 ^ 64 := bs.2
  have ce : CopyEntry E p.arg.dst p.arg.src p.arg.n := by
    have args : ∀ b, (E b).regs.read 0#5 = p.arg.dst ∧ (E b).regs.read 1#5 = p.arg.src ∧
        (E b).regs.read 2#5 = BitVec.ofNat 64 p.arg.n := by
      intro b
      obtain ⟨ha, -⟩ := pres b
      have x : ∀ i : Nat, (hi : i < 3) →
          (E b).regs.read (BitVec.ofNat 5 i) = (copyShape p).args[i]'hi :=
        fun i hi => ha.1 i hi (by omega)
      exact ⟨x 0 (by omega), x 1 (by omega), x 2 (by omega)⟩
    refine ⟨hE, hcode, dn, sn, bd.1, fun b j hj => ?_, fun b j hj => ?_, fun b => (args b).1,
      fun b => (args b).2.1, fun b => (args b).2.2⟩
    · exact (pres b).2.2.2.2.2.2.2.1 _ mi _ (inbuf_off sn hj)
    · exact (pres b).2.2.2.2.2.2.2.2.1 _ mo _ (inbuf_off dn hj)
  have h30' : ∀ b, (E b).regs.read 30 = (E false).regs.read 30 := by
    intro b; cases b
    · rfl
    · exact h30.symm
  obtain ⟨tr, T, hr, hcl, hf, hp, h0, hC⟩ := main p s1 E hs1 E1 ce hpc h30' (fun _ => Nat.le_refl _)
  have w : ∀ b, Wrote (InBuf (p.arg.dst, p.arg.n)) (E b).mem (T b).mem := fun b => (hC b).w
  have lmem : ∀ a, ¬ p.sec.mem a → (E false).mem.read8 a = (E true).mem.read8 a := by
    intro a ha
    rw [E1, E2]
    exact hlow.2.2.2.2.2.2.1 a ha
  have c := close_wr (sec := p.sec) (stackLo := p.stackLo) (sh := copyShape p)
    (x := (p.arg.dst, p.arg.n))
    (extra := fun a => stackBelow p.stackLo (E false).sp a ∨
      (InBuf (p.arg.dst, p.arg.n) a ∧ p.sec.mem (p.arg.src + (a - p.arg.dst))))
    (E := E) (T := T) (by rw [E1, E2]; exact hlow) (fun a ha => ⟨_, mo, ha⟩) _ h30' hE.run
    (fun b => (hf b).weak) w hp (by rw [h0, h0])
    (fun a ha hx => by
      obtain ⟨j, hj, rfl⟩ := inbuf_iff ha
      rw [(hC false).c j hj trivial, (hC true).c j hj trivial]
      refine lmem _ (fun h => hx (Or.inr ⟨ha, ?_⟩))
      rw [show p.arg.dst + BitVec.ofNat 64 j - p.arg.dst = BitVec.ofNat 64 j by bv_omega]
      exact h)
  have post : ∀ b, (T b).regs.read 0 = p.arg.dst ∧
      readBytes (T b).mem p.arg.dst p.arg.n = readBytes (E b).mem p.arg.src p.arg.n := by
    intro b
    refine ⟨h0 b, ?_⟩
    unfold ChachaPolyCt.readBytes
    refine List.map_congr_left (fun j hj => ?_)
    exact (hC b).c j (List.mem_range.mp hj) trivial
  have img : ∀ b, ImageLoaded (T b) := fun b =>
    imageLoaded_of (himg b) (w b) (fun a ha hg => (pres b).2.2.2.2.2.2.2.2.2.2.1 _ mo a ha (Q794.got_frozen a hg))
      (fun a ha => (pres b).2.2.2.2.2.2.2.2.1 _ mo a ha)
  have r1 := hr false
  have r2 := hr true
  have c1 := c.2 false
  have c2 := c.2 true
  have p1 := post false
  have p2 := post true
  have l := c.1
  rw [E1] at r1 c1 p1 l
  rw [E2] at r2 c2 p2
  exact ⟨T false, T true, tr, tr, r1, r2, ctTraceEquiv_of_clean hcl, img false, img true,
    (), l, ⟨c1.2, c1.1, p1⟩, ⟨c2.2, c2.1, p2⟩⟩

theorem entry_eq {E : Bool → State} (pc : BitVec 64) (hpc : ∀ b, (E b).pc = pc) :
    E = S E (fun b => (E b).regs) (fun b => (E b).mem) pc (fun b => (E b).pstate) := by
  funext b
  simp only [S, sts, st]
  rw [← hpc b]

theorem memcpyOk (k : State → State) :
    PlainCall (kernelProgram k) memcpyAddr copyShape
      (fun p _ => BufDisjoint (p.arg.dst, p.arg.n) (p.arg.src, p.arg.n)) copySecOut
      (fun p s₀ s => s.regs.read 0 = p.arg.dst ∧
        readBytes s.mem p.arg.dst p.arg.n = readBytes s₀.mem p.arg.src p.arg.n) := by
  refine copy_wrap k memcpyAddr _ memcpy_lo (fun p s₀ E hdis _ ce hpc h30 => ?_)
  have X : CCtx E p.arg.dst p.arg.src p.arg.n :=
    ⟨ce.env, ce.code, ce.dn, ce.sn, ce.hn,
      fun i hi h => hdis _ h (inbuf_off ce.sn hi), ce.rd, ce.wr⟩
  refine Eq.subst (motive := fun S => Reach k E S _) (entry_eq 0x100d670#64 hpc).symm ?_
  exact cp_all X h30 (fun T h => h) _ _ (fun _ _ _ => rfl) ce.x0 ce.x1 ce.x2

end Q772
end

section
/-!
# q783: `memmove`, the memory invariant of a copy between overlapping buffers

`Mv M0 M d s n C U`: `M` is `M0` with only bytes of the destination written, the bytes `C` of the
destination hold the entry source bytes, and the bytes `U` of the source are as at entry.
-/

open Arm64 ChachaPolyCt Q772

set_option maxRecDepth 100000

namespace Q783

variable {k : State → State} {E : Bool → State} {Q : (Bool → State) → Prop}
  {d s : BitVec 64} {n : Nat} {R : Bool → RegFile} {M : Bool → Memory} {ps : Bool → PState}
  {C U : Nat → Prop}

structure Mv (M0 M : Memory) (d s : BitVec 64) (n : Nat) (C U : Nat → Prop) : Prop where
  w : Wrote (InBuf (d, n)) M0 M
  c : ∀ j, j < n → C j → M.read8 (d + BitVec.ofNat 64 j) = M0.read8 (s + BitVec.ofNat 64 j)
  u : ∀ j, j < n → U j → M.read8 (s + BitVec.ofNat 64 j) = M0.read8 (s + BitVec.ofNat 64 j)

def Mvs (E : Bool → State) (M : Bool → Memory) (d s : BitVec 64) (n : Nat) (C U : Nat → Prop) :
    Prop :=
  ∀ b, Mv (E b).mem (M b) d s n C U

theorem Mvs.init (E : Bool → State) (d s : BitVec 64) (n : Nat) :
    Mvs E (fun b => (E b).mem) d s n (fun _ => False) (fun _ => True) :=
  fun _ => ⟨Wrote.refl _ _, fun _ _ h => h.elim, fun _ _ _ => rfl⟩

theorem Mvs.mono (h : Mvs E M d s n C U) {C' U' : Nat → Prop} (hc : ∀ j, j < n → C' j → C j)
    (hu : ∀ j, j < n → U' j → U j) : Mvs E M d s n C' U' :=
  fun b => ⟨(h b).w, fun j hj c => (h b).c j hj (hc j hj c), fun j hj c => (h b).u j hj (hu j hj c)⟩

theorem Mvs.cps (h : Mvs E M d s n C U) (hc : ∀ j, j < n → C j) :
    Cps E M d s n (fun _ => True) :=
  fun b => ⟨(h b).w, fun j hj _ => (h b).c j hj (hc j hj)⟩

theorem mmCodes (X : CopyEntry E d s n) (h : Mvs E M d s n C U) : ∀ b, Code (M b) := by
  intro b
  refine code_of_wrote (X.code b) (fun a ha => ?_) (h b).w
  obtain ⟨j, hj, rfl⟩ := inbuf_iff ha
  exact X.wr b j hj

theorem mmCanR (X : CopyEntry E d s n) {b : Bool} {M : Memory}
    (h : Mv (E b).mem M d s n C U) (o k : Nat) (hk : o + k ≤ n) :
    M.canRead (s + BitVec.ofNat 64 o) k = true := by
  refine canReadN k _ (fun i hi => ?_)
  rw [add_add]
  exact readable_congr (h.w.perm _) (h.w.vm _) (X.rd b _ (by omega))

theorem mmRwD (X : CopyEntry E d s n) {b : Bool} {M : Memory}
    (h : Mv (E b).mem M d s n C U) (o k : Nat) (hk : o + k ≤ n) :
    RwN M (d + BitVec.ofNat 64 o) k :=
  h.w.rwN (rwN_sub (X.wr b) o k hk)

theorem Mv.src64 {M0 M : Memory} (h : Mv M0 M d s n C U) (o : Nat) (ho : o + 8 ≤ n)
    (hu : ∀ t, t < 8 → U (o + t)) :
    M.read64 (s + BitVec.ofNat 64 o) = M0.read64 (s + BitVec.ofNat 64 o) := by
  refine read64_congr (P := fun a => ∃ t, t < 8 ∧ a = s + BitVec.ofNat 64 (o + t))
    (fun a ⟨t, ht, e⟩ => by rw [e]; exact h.u _ (by omega) (hu t ht)) _
    (fun i hi => ⟨i, hi, by rw [add_add]⟩)

/-! ## Stores of entry source bytes -/

theorem Mv.st8 (X : CopyEntry E d s n) {b : Bool} {M : Memory} (h : Mv (E b).mem M d s n C U)
    (o : Nat) (ho : o < n) (U' : Nat → Prop)
    (hU : ∀ j, j < n → U' j → U j ∧ s.toNat + j ≠ d.toNat + o) :
    Mv (E b).mem (M.write8 (d + BitVec.ofNat 64 o) ((E b).mem.read8 (s + BitVec.ofNat 64 o))) d s n
      (fun j => C j ∨ j = o) U' := by
  have hn := X.hn
  have dn := X.dn
  have sn := X.sn
  refine ⟨h.w.trans (Wrote.w8 _ (inbuf_off X.dn ho) (h.w.isRw (X.wr b o ho))), fun j hj hc => ?_,
    fun j hj hu => ?_⟩
  · rw [read8_write8]
    split
    · rename_i e
      have : j = o := by
        have := congrArg BitVec.toNat e
        rw [toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega)] at this
        omega
      rw [this]
    · rename_i e
      refine h.c j hj (hc.resolve_right (fun c => e ?_))
      rw [c]
  · obtain ⟨u1, u2⟩ := hU j hj hu
    rw [read8_write8, if_neg (fun e => u2 ?_)]
    · exact h.u j hj u1
    · have := congrArg BitVec.toNat e
      rwa [toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega)] at this

theorem Mv.st64 (X : CopyEntry E d s n) {b : Bool} {M : Memory} (h : Mv (E b).mem M d s n C U)
    (o : Nat) (ho : o + 8 ≤ n) (U' : Nat → Prop)
    (hU : ∀ j, j < n → U' j → U j ∧ ∀ t, t < 8 → s.toNat + j ≠ d.toNat + o + t) :
    Mv (E b).mem (M.write64 (d + BitVec.ofNat 64 o) ((E b).mem.read64 (s + BitVec.ofNat 64 o)))
      d s n (fun j => C j ∨ (o ≤ j ∧ j < o + 8)) U' := by
  have hn := X.hn
  have dn := X.dn
  have sn := X.sn
  refine ⟨h.w.trans (Wrote.w64 _ (inSet_sub X.dn ho) (mmRwD X h o 8 ho)), fun j hj hc => ?_,
    fun j hj hu => ?_⟩
  · by_cases hr : o ≤ j ∧ j < o + 8
    · have e : d + BitVec.ofNat 64 j = d + BitVec.ofNat 64 o + BitVec.ofNat 64 (j - o) := by
        rw [add_add]; congr 2; omega
      rw [e, read8_write64_in _ _ _ _ (by omega), ext_read64 _ _ _ (by omega), add_add]
      congr 2; congr 1; omega
    · rw [read8_write64_off _ _ _ _ (off_gen d o 8 j n (by omega) ho hj (by omega))]
      exact h.c j hj (hc.resolve_right hr)
  · obtain ⟨u1, u2⟩ := hU j hj hu
    rw [read8_write64_off]
    · exact h.u j hj u1
    · unfold Off
      rw [BitVec.toNat_sub, toNat_add_of _ _ (by omega), toNat_add_of _ _ (by omega)]
      have := u2 0 (by omega); have := u2 1 (by omega); have := u2 2 (by omega)
      have := u2 3 (by omega); have := u2 4 (by omega); have := u2 5 (by omega)
      have := u2 6 (by omega); have := u2 7 (by omega)
      omega

/-! ## Step lemmas -/

abbrev ldOK (o : Nat) : Prop := o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o)

theorem mvLd8 (X : CopyEntry E d s n) (hC : Mvs E M d s n C U) (o : Nat) (t : BitVec 5)
    (addr : AddrMode) (off : Nat) (wb : Option (BitVec 5 × BitVec 64)) {pc pc' : BitVec 64}
    (R' : Bool → RegFile)
    (hdec : decode (word o) = some (.ldr .W32 .B8 false (.gpr t) addr))
    (hal : ∃ r, addr.baseReg = .gpr r)
    (hoff : off < n) (hu : U off)
    (hea : ∀ b, evalAddrMode (st (E b) (R b) (E b).vregs (M b) pc (ps b)) addr
      = (s + BitVec.ofNat 64 off, wbO wb))
    (hR : ∀ b, R' b = (wbR (R b) wb).write t (zb ((E b).mem.read8 (s + BitVec.ofNat 64 off))))
    (hpc' : pc' = pc + 4#64)
    (h : Reach k E (S E R' M pc' ps) Q)
    (ht : (t == 31#5) = false := by decide) (hwb : okWb wb = true := by rfl)
    (ha : pc = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (ho : ldOK o := by decide) (h4 : o % 4 = 0 := by decide)
    (ho' : 0xc670 ≤ o ∧ o < 0xcaa0 := by decide) :
    Reach k E (S E R M pc ps) Q := by
  refine sLd X.env (mmCodes X hC) o .W32 .B8 t addr (s + BitVec.ofNat 64 off) wb R' pc' hdec hal hea
    (fun b => mmCanR X (hC b) off 1 (by omega)) (fun b => ?_) hpc' h ht hwb ha ho h4 ho'
  rw [hR b, ld_b, (hC b).u off hoff hu]

theorem mvLd64 (X : CopyEntry E d s n) (hC : Mvs E M d s n C U) (o : Nat) (t : BitVec 5)
    (addr : AddrMode) (off : Nat) {pc pc' : BitVec 64} (R' : Bool → RegFile)
    (hdec : decode (word o) = some (.ldr .W64 .X64 false (.gpr t) addr))
    (hal : ∃ r, addr.baseReg = .gpr r)
    (hoff : off + 8 ≤ n) (hu : ∀ t, t < 8 → U (off + t))
    (hea : ∀ b, evalAddrMode (st (E b) (R b) (E b).vregs (M b) pc (ps b)) addr
      = (s + BitVec.ofNat 64 off, wbO none))
    (hR : ∀ b, R' b = (R b).write t (w64 E s b off))
    (hpc' : pc' = pc + 4#64)
    (h : Reach k E (S E R' M pc' ps) Q)
    (ht : (t == 31#5) = false := by decide)
    (ha : pc = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (ho : ldOK o := by decide) (h4 : o % 4 = 0 := by decide)
    (ho' : 0xc670 ≤ o ∧ o < 0xcaa0 := by decide) :
    Reach k E (S E R M pc ps) Q := by
  refine sLd X.env (mmCodes X hC) o .W64 .X64 t addr (s + BitVec.ofNat 64 off) none R' pc' hdec hal
    hea (fun b => mmCanR X (hC b) off 8 hoff) (fun b => ?_) hpc' h ht rfl ha ho h4 ho'
  rw [hR b]
  show _ = (R b).write t (Mem.read64 (M b) (s + BitVec.ofNat 64 off))
  rw [(hC b).src64 off hoff hu]

theorem mvSt8 (X : CopyEntry E d s n) (hC : Mvs E M d s n C U) (o : Nat) (t : BitVec 5)
    (addr : AddrMode) (off : Nat) (wb : Option (BitVec 5 × BitVec 64)) {pc pc' : BitVec 64}
    (R' : Bool → RegFile) (U' : Nat → Prop)
    (hdec : decode (word o) = some (.str .B8 (.gpr t) addr))
    (hal : ∃ r, addr.baseReg = .gpr r)
    (hoff : off < n)
    (hU : ∀ j, j < n → U' j → U j ∧ s.toNat + j ≠ d.toNat + off)
    (hea : ∀ b, evalAddrMode (st (E b) (R b) (E b).vregs (M b) pc (ps b)) addr
      = (d + BitVec.ofNat 64 off, wbO wb))
    (v : ∀ b, (R b).read t = zb ((E b).mem.read8 (s + BitVec.ofNat 64 off)))
    (hR : ∀ b, R' b = wbR (R b) wb)
    (hpc' : pc' = pc + 4#64)
    (h : ∀ M', Mvs E M' d s n (fun j => C j ∨ j = off) U' → Reach k E (S E R' M' pc' ps) Q)
    (ht : (t == 31#5) = false := by decide) (hwb : okWb wb = true := by rfl)
    (ha : pc = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (ho : ldOK o := by decide) (h4 : o % 4 = 0 := by decide)
    (ho' : 0xc670 ≤ o ∧ o < 0xcaa0 := by decide) :
    Reach k E (S E R M pc ps) Q := by
  refine sSt X.env (mmCodes X hC) o .B8 t addr (d + BitVec.ofNat 64 off) wb R'
    (fun b => (M b).write8 (d + BitVec.ofNat 64 off) (((R b).read t).truncate 8)) pc' hdec hal hea
    (fun b => mmRwD X (hC b) off 1 (by omega)) hR (fun _ => rfl) hpc'
    (h _ (fun b => by
      have e : (zb ((E b).mem.read8 (s + BitVec.ofNat 64 off))).truncate 8
          = (E b).mem.read8 (s + BitVec.ofNat 64 off) := by
        apply BitVec.eq_of_toNat_eq
        have := ((E b).mem.read8 (s + BitVec.ofNat 64 off)).isLt
        simp only [zb, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
        omega
      rw [v b, e]; exact Mv.st8 X (hC b) off hoff U' hU)) ht hwb ha ho h4 ho'

theorem mvSt64 (X : CopyEntry E d s n) (hC : Mvs E M d s n C U) (o : Nat) (t : BitVec 5)
    (addr : AddrMode) (off : Nat) {pc pc' : BitVec 64} (U' : Nat → Prop)
    (hdec : decode (word o) = some (.str .X64 (.gpr t) addr))
    (hal : ∃ r, addr.baseReg = .gpr r)
    (hoff : off + 8 ≤ n)
    (hU : ∀ j, j < n → U' j → U j ∧ ∀ t, t < 8 → s.toNat + j ≠ d.toNat + off + t)
    (hea : ∀ b, evalAddrMode (st (E b) (R b) (E b).vregs (M b) pc (ps b)) addr
      = (d + BitVec.ofNat 64 off, wbO none))
    (v : ∀ b, (R b).read t = w64 E s b off)
    (hpc' : pc' = pc + 4#64)
    (h : ∀ M', Mvs E M' d s n (fun j => C j ∨ (off ≤ j ∧ j < off + 8)) U' →
      Reach k E (S E R M' pc' ps) Q)
    (ht : (t == 31#5) = false := by decide)
    (ha : pc = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (ho : ldOK o := by decide) (h4 : o % 4 = 0 := by decide)
    (ho' : 0xc670 ≤ o ∧ o < 0xcaa0 := by decide) :
    Reach k E (S E R M pc ps) Q := by
  refine sSt X.env (mmCodes X hC) o .X64 t addr (d + BitVec.ofNat 64 off) none R
    (fun b => (M b).write64 (d + BitVec.ofNat 64 off) ((R b).read t)) pc' hdec hal hea
    (fun b => mmRwD X (hC b) off 8 hoff) (fun _ => rfl) (fun _ => rfl) hpc'
    (h _ (fun b => by rw [v b]; exact Mv.st64 X (hC b) off hoff U' hU)) ht rfl ha ho h4 ho'

/-- A register-only step. -/
theorem mvA (X : CopyEntry E d s n) (hC : Mvs E M d s n C U) (o : Nat) (i : Instr) {pc : BitVec 64}
    (pc' : BitVec 64) (R' : Bool → RegFile) (ps' : Bool → PState)
    (hdec : decode (word o) = some i)
    (hx : ∀ b, execInstPure i (st (E b) (R b) (E b).vregs (M b) pc (ps b))
      = st (E b) (R' b) (E b).vregs (M b) pc' (ps' b))
    (h : Reach k E (S E R' M pc' ps') Q)
    (ha : pc = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (ho : ldOK o := by decide) (h4 : o % 4 = 0 := by decide)
    (ho' : 0xc670 ≤ o ∧ o < 0xcaa0 := by decide)
    (hi : i ≠ .system false 0#16 := by decide)
    (hcov : isDitCovered i = true := by rfl)
    (hbase : ∀ s s' : State, instEffectsBase s s' i = [] := by intros; rfl) :
    Reach k E (S E R M pc ps) Q :=
  sA X.env (mmCodes X hC) o i pc' R' ps' (fun b => (E b).vregs) hdec hx h ha ho h4 ho' hi hcov hbase

/-- `mov x0, x7; ret` at `da24`. -/
theorem mv_ret (X : CopyEntry E d s n) (h30 : ∀ b, (E b).regs.read 30 = (E false).regs.read 30)
    (hQ : ∀ T, CopyPost E d s n T → Q T) (hC : Mvs E M d s n C U) (hall : ∀ j, j < n → C j)
    (hHi : Hi E R) (h7 : ∀ b, (R b).read 7#5 = d) :
    Reach k E (S E R M 0x100da24#64 ps) Q := by
  refine mvA X hC 0xca24 (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 7#5) .LSL 0) 0x100da28#64
    (fun b => (R b).write 0#5 d) ps (by decide +kernel)
    (fun b => by rw [x_mov (by decide) (by decide), h7 b]; rfl) ?_
  refine mvA X hC 0xca28 (.ret (.gpr 30#5)) ((E false).regs.read 30) (fun b => (R b).write 0#5 d) ps
    (by decide +kernel) (fun b => ?_) ?_
  · rw [x_ret (by decide), (hHi.write 0#5 (fun _ => d) (by decide)) b 30#5 (by decide)]
    exact congrArg (fun t => st _ _ _ _ t _) (h30 b)
  · refine Reach.done (fun b => Or.inl ⟨X.env.run b, (h30 b).symm, rfl⟩) (hQ _ ?_)
    refine ⟨fun b => ⟨(hHi.write 0#5 (fun _ => d) (by decide)) b, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl⟩, fun _ => rfl, fun b => rw_same _ _ _, ?_⟩
    exact hC.cps hall

end Q783
end

section
/-!
# q783: `memmove`, forward copy (`d < s`)
-/

open Arm64 ChachaPolyCt Q772

set_option maxRecDepth 100000

namespace Q783

variable {k : State → State} {E : Bool → State} {Q : (Bool → State) → Prop}
  {d s : BitVec 64} {n : Nat}

theorem mm_ofNat_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a = BitVec.ofNat 64 b) ↔ a = b := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rwa [toNat_ofNat_lt ha, toNat_ofNat_lt hb] at this
  · intro h; rw [h]

theorem mm_succ (t : Nat) :
    BitVec.ofNat 64 t + (1#12).zeroExtend 64 = BitVec.ofNat 64 (t + 1) := by
  rw [show ((1#12).zeroExtend 64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]

theorem mm_add8 (t : Nat) :
    BitVec.ofNat 64 t + (8#12).zeroExtend 64 = BitVec.ofNat 64 (t + 8) := by
  rw [show ((8#12).zeroExtend 64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]

theorem mm_add1 (a : BitVec 64) (t : Nat) :
    a + BitVec.ofNat 64 t + 1#64 = a + BitVec.ofNat 64 (t + 1) := add_add a t 1

theorem mm_sub_off (s : BitVec 64) (i n : Nat) (h : i ≤ n) (hn : n < 2 ^ 64) :
    s + BitVec.ofNat 64 n - (s + BitVec.ofNat 64 i) = BitVec.ofNat 64 (n - i) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  have := s.isLt
  rw [Nat.mod_eq_of_lt (a := i) (by omega), Nat.mod_eq_of_lt (a := n) (by omega),
    Nat.mod_eq_of_lt (a := n - i) (by omega)]
  omega

theorem mm_and8 (x : BitVec 64) :
    x &&& 0xfffffffffffffff8#64 = BitVec.ofNat 64 (x.toNat / 8 * 8) := by
  have h : x &&& 0xfffffffffffffff8#64 = (x >>> 3) <<< 3 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have m : (0xfffffffffffffff8#64).getLsbD i = decide (3 ≤ i) := by
      have : ∀ j : Fin 64, (0xfffffffffffffff8#64).getLsbD j.val = decide (3 ≤ j.val) := by decide
      exact this ⟨i, hi⟩
    rw [BitVec.getLsbD_and, m, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    by_cases c : i < 3
    · simp [c, show ¬ 3 ≤ i by omega]
    · simp [c, hi, show 3 ≤ i by omega, show 3 + (i - 3) = i by omega]
  rw [h]
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  all_goals omega

theorem mm_and7 (x : BitVec 64) : x &&& 7#64 = BitVec.ofNat 64 (x.toNat % 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat]
  show x.toNat &&& (2 ^ 3 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact (toNat_ofNat_lt (n := x.toNat % 8) (by omega)).symm

theorem mm_mod8 (L : Nat) (hL : L < 2 ^ 64) :
    BitVec.ofNat 64 L - (BitVec.ofNat 64 L >>> 3) <<< (3 % 64) = BitVec.ofNat 64 (L % 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, toNat_ofNat_lt hL,
    toNat_ofNat_lt (by omega), Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  show (2 ^ 64 - L / 2 ^ 3 * 2 ^ 3 % 2 ^ 64 + L) % 2 ^ 64 = L % 8
  omega

theorem tst_eq (v : BitVec 64) : ConditionHolds .EQ (tstPS v) = (v == 0#64) := rfl

/-! ## The byte loop at `d9a8` -/

structure FwB (E : Bool → State) (d s : BitVec 64) (n o c t : Nat) (R : Bool → RegFile)
    (M : Bool → Memory) : Prop where
  hi : Hi E R
  x1 : ∀ b, (R b).read 1#5 = BitVec.ofNat 64 t
  x2 : ∀ b, (R b).read 2#5 = d + BitVec.ofNat 64 o
  x3 : ∀ b, (R b).read 3#5 = BitVec.ofNat 64 c
  x4 : ∀ b, (R b).read 4#5 = s + BitVec.ofNat 64 o
  x7 : ∀ b, (R b).read 7#5 = d
  mv : Mvs E M d s n (fun j => j < o + t) (fun j => o + t ≤ j)

theorem fw_bytes_iter (X : CopyEntry E d s n)
    (h30 : ∀ b, (E b).regs.read 30 = (E false).regs.read 30)
    (hQ : ∀ T, CopyPost E d s n T → Q T) (hfw : d.toNat < s.toNat) (o c : Nat) (hoc : o + c = n)
    (t : Nat) (ht : t ≤ c)
    (next : t < c → ∀ (R : Bool → RegFile) (ps : Bool → PState) (M : Bool → Memory),
      FwB E d s n o c (t + 1) R M → Reach k E (S E R M 0x100d9a8#64 ps) Q)
    (R : Bool → RegFile) (ps : Bool → PState) (M : Bool → Memory) (hR : FwB E d s n o c t R M) :
    Reach k E (S E R M 0x100d9a8#64 ps) Q := by
  have hn := X.hn
  refine mvA X hR.mv 0xc9a8 (.addSubShift .W64 .SUBS .xzr (.gpr 3#5) (.gpr 1#5) .LSL 0)
    0x100d9ac#64 R (fun _ => cmp64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 t)) (by decide +kernel)
    (fun b => by rw [x_cmpReg (by decide) (by decide), hR.x3 b, hR.x1 b] <;> rfl) ?_
  have ce : ConditionHolds .EQ (cmp64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 t)) = decide (t = c) := by
    rw [cond_eq]; exact decide_eq_decide.mpr ((mm_ofNat_inj (by omega) (by omega)).trans eq_comm)
  by_cases htc : t = c
  · refine mvA X hR.mv 0xc9ac (.bCond .EQ 0x78#64) 0x100da24#64 R _ (by decide +kernel)
      (fun b => x_bcond _ _ _ (by rw [ce, decide_eq_true htc]; rfl)) ?_
    exact mv_ret X h30 hQ hR.mv (fun j hj => by omega) hR.hi hR.x7
  refine mvA X hR.mv 0xc9ac (.bCond .EQ 0x78#64) 0x100d9b0#64 R _ (by decide +kernel)
    (fun b => x_bcond _ _ _ (by rw [ce, decide_eq_false htc]; rfl)) ?_
  have hu : o + t < n := by omega
  refine mvLd8 X hR.mv 0xc9b0 5#5 (.RegOffset (.gpr 4#5) (.gpr 1#5) .UXTX 0) (o + t) none
    (pc' := 0x100d9b4#64)
    (fun b => (R b).write 5#5 (zb ((E b).mem.read8 (s + BitVec.ofNat 64 (o + t)))))
    (by decide +kernel) ⟨_, rfl⟩ hu (Nat.le_refl _)
    (fun b => by rw [am_reg _ _ (by decide) (by decide), hR.x4 b, hR.x1 b, add_add]) (fun b => rfl)
    rfl ?_
  refine mvSt8 X hR.mv 0xc9b4 5#5 (.RegOffset (.gpr 2#5) (.gpr 1#5) .UXTX 0) (o + t) none
    (pc' := 0x100d9b8#64)
    (fun b => (R b).write 5#5 (zb ((E b).mem.read8 (s + BitVec.ofNat 64 (o + t)))))
    (fun j => o + t + 1 ≤ j) (by decide +kernel) ⟨_, rfl⟩ hu
    (fun j hj hu => ⟨by omega, by omega⟩)
    (fun b => by
      rw [am_reg _ _ (by decide) (by decide), rw_ne _ _ (by decide), rw_ne _ _ (by decide),
        hR.x2 b, hR.x1 b, add_add])
    (fun b => rw_same _ _ _) (fun b => rfl) rfl (fun M1 C1 => ?_)
  refine mvA X C1 0xc9b8 (.addSubImm .W64 .ADD (.gpr 1#5) (.gpr 1#5) 1#12 false) 0x100d9bc#64
    (fun b => ((R b).write 5#5 (zb ((E b).mem.read8 (s + BitVec.ofNat 64 (o + t))))).write 1#5
      (BitVec.ofNat 64 (t + 1))) _ (by decide +kernel)
    (fun b => by
      rw [x_addImm (by decide) (by decide), rw_ne _ _ (by decide), hR.x1 b, mm_succ] <;> rfl) ?_
  refine mvA X C1 0xc9bc (.b 0xffffffffffffffec#64) 0x100d9a8#64 _ _ (by decide +kernel)
    (fun b => x_b _) ?_
  refine next (by omega) _ _ _ ⟨?_, fun b => rw_same _ _ _, fun b => ?_, fun b => ?_, fun b => ?_,
    fun b => ?_, C1.mono (fun j _ h => by omega) (fun j _ h => h)⟩
  · exact (hR.hi.write 5#5 _ (by decide)).write 1#5 _ (by decide)
  · rw [rw_ne _ _ (by decide), rw_ne _ _ (by decide), hR.x2 b]
  · rw [rw_ne _ _ (by decide), rw_ne _ _ (by decide), hR.x3 b]
  · rw [rw_ne _ _ (by decide), rw_ne _ _ (by decide), hR.x4 b]
  · rw [rw_ne _ _ (by decide), rw_ne _ _ (by decide), hR.x7 b]

theorem fw_bytes (X : CopyEntry E d s n)
    (h30 : ∀ b, (E b).regs.read 30 = (E false).regs.read 30)
    (hQ : ∀ T, CopyPost E d s n T → Q T) (hfw : d.toNat < s.toNat) (o c : Nat) (hoc : o + c = n) :
    ∀ m t, m = c - t → t ≤ c → ∀ (R : Bool → RegFile) (ps : Bool → PState) (M : Bool → Memory),
      FwB E d s n o c t R M → Reach k E (S E R M 0x100d9a8#64 ps) Q := by
  intro m
  induction m with
  | zero =>
    intro t hm ht
    exact fw_bytes_iter X h30 hQ hfw o c hoc t ht (fun h => absurd h (by omega))
  | succ m ih =>
    intro t hm ht
    exact fw_bytes_iter X h30 hQ hfw o c hoc t ht
      (fun h => ih (t + 1) (by omega) (by omega))

/-- `mov x1, #0` at `d9a4`, then the byte loop. -/
theorem fw_bytes0 (X : CopyEntry E d s n)
    (h30 : ∀ b, (E b).regs.read 30 = (E false).regs.read 30)
    (hQ : ∀ T, CopyPost E d s n T → Q T) (hfw : d.toNat < s.toNat) (o c : Nat) (hoc : o + c = n)
    (R : Bool → RegFile) (ps : Bool → PState) (M : Bool → Memory) (hHi : Hi E R)
    (h2 : ∀ b, (R b).read 2#5 = d + BitVec.ofNat 64 o)
    (h3 : ∀ b, (R b).read 3#5 = BitVec.ofNat 64 c)
    (h4 : ∀ b, (R b).read 4#5 = s + BitVec.ofNat 64 o)
    (h7 : ∀ b, (R b).read 7#5 = d)
    (hM : Mvs E M d s n (fun j => j < o) (fun j => o ≤ j)) :
    Reach k E (S E R M 0x100d9a4#64 ps) Q := by
  refine mvA X hM 0xc9a4 (.moveWide .W64 .MOVZ (.gpr 1#5) 0#16 0) 0x100d9a8#64
    (fun b => (R b).write 1#5 (BitVec.ofNat 64 0)) ps (by decide +kernel)
    (fun b => by rw [x_movz0 _ (by decide)] <;> rfl) ?_
  refine fw_bytes X h30 hQ hfw o c hoc _ 0 rfl (Nat.zero_le _) _ ps M
    ⟨hHi.write 1#5 _ (by decide), fun b => rw_same _ _ _, fun b => ?_, fun b => ?_, fun b => ?_,
      fun b => ?_, hM⟩
  · rw [rw_ne _ _ (by decide), h2 b]
  · rw [rw_ne _ _ (by decide), h3 b]
  · rw [rw_ne _ _ (by decide), h4 b]
  · rw [rw_ne _ _ (by decide), h7 b]

/-! ## The word loop at `d988` -/

structure FwW (E : Bool → State) (d s : BitVec 64) (n i j : Nat) (R : Bool → RegFile)
    (M : Bool → Memory) : Prop where
  hi : Hi E R
  x0 : ∀ b, (R b).read 0#5 = BitVec.ofNat 64 (n - i)
  x1 : ∀ b, (R b).read 1#5 = d + BitVec.ofNat 64 i
  x3 : ∀ b, (R b).read 3#5 = BitVec.ofNat 64 (n - i) >>> 3
  x4 : ∀ b, (R b).read 4#5 = s + BitVec.ofNat 64 i
  x5 : ∀ b, (R b).read 5#5 = BitVec.ofNat 64 j
  x6 : ∀ b, (R b).read 6#5 = BitVec.ofNat 64 ((n - i) / 8 * 8)
  x7 : ∀ b, (R b).read 7#5 = d
  mv : Mvs E M d s n (fun j' => j' < i + j) (fun j' => i + j ≤ j')

theorem fw_words_iter (X : CopyEntry E d s n)
    (h30 : ∀ b, (E b).regs.read 30 = (E false).regs.read 30)
    (hQ : ∀ T, CopyPost E d s n T → Q T) (hfw : d.toNat < s.toNat) (i : Nat) (hi : i ≤ n)
    (j : Nat) (hj : j ≤ (n - i) / 8 * 8) (hj8 : j % 8 = 0)
    (next : j < (n - i) / 8 * 8 → ∀ (R : Bool → RegFile) (ps : Bool → PState) (M : Bool → Memory),
      FwW E d s n i (j + 8) R M → Reach k E (S E R M 0x100d988#64 ps) Q)
    (R : Bool → RegFile) (ps : Bool → PState) (M : Bool → Memory) (hR : FwW E d s n i j R M) :
    Reach k E (S E R M 0x100d988#64 ps) Q := by
  have hn := X.hn
  refine mvA X hR.mv 0xc988 (.addSubShift .W64 .SUBS .xzr (.gpr 5#5) (.gpr 6#5) .LSL 0)
    0x100d98c#64 R (fun _ => cmp64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 ((n - i) / 8 * 8)))
    (by decide +kernel) (fun b => by rw [x_cmpReg (by decide) (by decide), hR.x5 b, hR.x6 b] <;> rfl) ?_
  have ce : ConditionHolds .NE (cmp64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 ((n - i) / 8 * 8)))
      = decide (j ≠ (n - i) / 8 * 8) := by
    rw [cond_ne]; exact decide_eq_decide.mpr (not_congr (mm_ofNat_inj (by omega) (by omega)))
  by_cases hjm : j = (n - i) / 8 * 8
  · -- exit: the tail bytes
    refine mvA X hR.mv 0xc98c (.bCond .NE 0xfffffffffffffff0#64) 0x100d990#64 R _ (by decide +kernel)
      (fun b => x_bcond _ _ _ (by rw [ce, decide_eq_false (fun h => h hjm)]; rfl)) ?_
    refine mvA X hR.mv 0xc990 (.addSubShift .W64 .SUB (.gpr 3#5) (.gpr 0#5) (.gpr 3#5) .LSL 3)
      0x100d994#64 (fun b => (R b).write 3#5 (BitVec.ofNat 64 ((n - i) % 8))) _ (by decide +kernel)
      (fun b => by
        rw [x_subShift (by decide) (by decide) (by decide), hR.x0 b, hR.x3 b,
          mm_mod8 _ (by omega)] <;> rfl) ?_
    refine mvA X hR.mv 0xc994 (.addSubShift .W64 .ADD (.gpr 2#5) (.gpr 1#5) (.gpr 5#5) .LSL 0)
      0x100d998#64 (fun b => ((R b).write 3#5 (BitVec.ofNat 64 ((n - i) % 8))).write 2#5
        (d + BitVec.ofNat 64 (i + j))) _ (by decide +kernel)
      (fun b => by
        rw [x_addReg (by decide) (by decide) (by decide), rw_ne _ _ (by decide),
          rw_ne _ _ (by decide), hR.x1 b, hR.x5 b, add_add] <;> rfl) ?_
    refine mvA X hR.mv 0xc998 (.addSubShift .W64 .ADD (.gpr 4#5) (.gpr 4#5) (.gpr 5#5) .LSL 0)
      0x100d99c#64 (fun b => (((R b).write 3#5 (BitVec.ofNat 64 ((n - i) % 8))).write 2#5
        (d + BitVec.ofNat 64 (i + j))).write 4#5 (s + BitVec.ofNat 64 (i + j))) _ (by decide +kernel)
      (fun b => by
        rw [x_addReg (by decide) (by decide) (by decide), rw_ne _ _ (by decide),
          rw_ne _ _ (by decide), rw_ne _ _ (by decide), rw_ne _ _ (by decide), hR.x4 b, hR.x5 b,
          add_add] <;> rfl) ?_
    refine mvA X hR.mv 0xc99c (.b 0x8#64) 0x100d9a4#64 _ _ (by decide +kernel) (fun b => x_b _) ?_
    refine fw_bytes0 X h30 hQ hfw (i + j) ((n - i) % 8) (by omega) _ _ _
      (((hR.hi.write 3#5 _ (by decide)).write 2#5 _ (by decide)).write 4#5 _ (by decide))
      (fun b => by rw [rw_ne _ _ (by decide), rw_same])
      (fun b => by rw [rw_ne _ _ (by decide), rw_ne _ _ (by decide), rw_same])
      (fun b => rw_same _ _ _)
      (fun b => by
        rw [rw_ne _ _ (by decide), rw_ne _ _ (by decide), rw_ne _ _ (by decide), hR.x7 b])
      hR.mv
  have hjm' : j + 8 ≤ (n - i) / 8 * 8 := by omega
  refine mvA X hR.mv 0xc98c (.bCond .NE 0xfffffffffffffff0#64) 0x100d97c#64 R _ (by decide +kernel)
    (fun b => x_bcond _ _ _ (by rw [ce, decide_eq_true hjm]; rfl)) ?_
  refine mvLd64 X hR.mv 0xc97c 2#5 (.RegOffset (.gpr 4#5) (.gpr 5#5) .UXTX 0) (i + j)
    (pc' := 0x100d980#64) (fun b => (R b).write 2#5 (w64 E s b (i + j))) (by decide +kernel)
    ⟨_, rfl⟩ (by omega) (fun t _ => by omega)
    (fun b => by rw [am_reg _ _ (by decide) (by decide), hR.x4 b, hR.x5 b, add_add]) (fun b => rfl)
    rfl ?_
  refine mvSt64 X hR.mv 0xc980 2#5 (.RegOffset (.gpr 1#5) (.gpr 5#5) .UXTX 0) (i + j)
    (pc' := 0x100d984#64) (fun j' => i + j + 8 ≤ j') (by decide +kernel) ⟨_, rfl⟩ (by omega)
    (fun j' hj' hu => ⟨by omega, fun t ht => by omega⟩)
    (fun b => by
      rw [am_reg _ _ (by decide) (by decide), rw_ne _ _ (by decide), rw_ne _ _ (by decide),
        hR.x1 b, hR.x5 b, add_add])
    (fun b => rw_same _ _ _) rfl (fun M1 C1 => ?_)
  refine mvA X C1 0xc984 (.addSubImm .W64 .ADD (.gpr 5#5) (.gpr 5#5) 8#12 false) 0x100d988#64
    (fun b => ((R b).write 2#5 (w64 E s b (i + j))).write 5#5 (BitVec.ofNat 64 (j + 8))) _
    (by decide +kernel)
    (fun b => by rw [x_addImm (by decide) (by decide), rw_ne _ _ (by decide), hR.x5 b, mm_add8] <;> rfl) ?_
  refine next (by omega) _ _ _ ⟨(hR.hi.write 2#5 _ (by decide)).write 5#5 _ (by decide), fun b => ?_,
    fun b => ?_, fun b => ?_, fun b => ?_, fun b => rw_same _ _ _, fun b => ?_, fun b => ?_,
    C1.mono (fun j' _ h => by omega) (fun j' _ h => h)⟩
  · rw [rw_ne _ _ (by decide), rw_ne _ _ (by decide), hR.x0 b]
  · rw [rw_ne _ _ (by decide), rw_ne _ _ (by decide), hR.x1 b]
  · rw [rw_ne _ _ (by decide), rw_ne _ _ (by decide), hR.x3 b]
  · rw [rw_ne _ _ (by decide), rw_ne _ _ (by decide), hR.x4 b]
  · rw [rw_ne _ _ (by decide), rw_ne _ _ (by decide), hR.x6 b]
  · rw [rw_ne _ _ (by decide), rw_ne _ _ (by decide), hR.x7 b]

theorem fw_words (X : CopyEntry E d s n)
    (h30 : ∀ b, (E b).regs.read 30 = (E false).regs.read 30)
    (hQ : ∀ T, CopyPost E d s n T → Q T) (hfw : d.toNat < s.toNat) (i : Nat) (hi : i ≤ n) :
    ∀ m j, 8 * m = (n - i) / 8 * 8 - j → j ≤ (n - i) / 8 * 8 → j % 8 = 0 →
      ∀ (R : Bool → RegFile) (ps : Bool → PState) (M : Bool → Memory),
      FwW E d s n i j R M → Reach k E (S E R M 0x100d988#64 ps) Q := by
  intro m
  induction m with
  | zero =>
    intro j hm hj hj8
    exact fw_words_iter X h30 hQ hfw i hi j hj hj8 (fun h => absurd h (by omega))
  | succ m ih =>
    intro j hm hj hj8
    exact fw_words_iter X h30 hQ hfw i hi j hj hj8
      (fun h => ih (j + 8) (by omega) (by omega) (by omega))

/-- `d970`: entry of the word loop, `x5 = 0`. -/
theorem fw_words0 (X : CopyEntry E d s n)
    (h30 : ∀ b, (E b).regs.read 30 = (E false).regs.read 30)
    (hQ : ∀ T, CopyPost E d s n T → Q T) (hfw : d.toNat < s.toNat) (i : Nat) (hi : i ≤ n)
    (R : Bool → RegFile) (ps : Bool → PState) (M : Bool → Memory) (hHi : Hi E R)
    (h0 : ∀ b, (R b).read 0#5 = BitVec.ofNat 64 (n - i))
    (h1 : ∀ b, (R b).read 1#5 = d + BitVec.ofNat 64 i)
    (h4 : ∀ b, (R b).read 4#5 = s + BitVec.ofNat 64 i)
    (h5 : ∀ b, (R b).read 5#5 = 0#64)
    (h7 : ∀ b, (R b).read 7#5 = d)
    (hM : Mvs E M d s n (fun j => j < i) (fun j => i ≤ j)) :
    Reach k E (S E R M 0x100d970#64 ps) Q := by
  have hn := X.hn
  refine mvA X hM 0xc970 (.bitfield .W64 .UBFM (.gpr 3#5) (.gpr 0#5) 3 63) 0x100d974#64
    (fun b => (R b).write 3#5 (BitVec.ofNat 64 (n - i) >>> 3)) ps (by decide +kernel)
    (fun b => by rw [x_lsr (by decide) (by decide) _ (by omega), h0 b] <;> rfl) ?_
  refine mvA X hM 0xc974 (.logicalImm .W64 .AND (.gpr 6#5) (.gpr 0#5) 0xfffffffffffffff8#64)
    0x100d978#64 (fun b => ((R b).write 3#5 (BitVec.ofNat 64 (n - i) >>> 3)).write 6#5
      (BitVec.ofNat 64 ((n - i) / 8 * 8))) ps (by decide +kernel)
    (fun b => by
      rw [x_and (by decide) (by decide), rw_ne _ _ (by decide), h0 b, mm_and8,
        toNat_ofNat_lt (by omega)] <;> rfl) ?_
  refine mvA X hM 0xc978 (.b 0x10#64) 0x100d988#64 _ ps (by decide +kernel) (fun b => x_b _) ?_
  refine fw_words X h30 hQ hfw i hi ((n - i) / 8) 0 (by omega) (Nat.zero_le _) rfl _ ps M
    ⟨(hHi.write 3#5 _ (by decide)).write 6#5 _ (by decide), fun b => ?_, fun b => ?_,
      fun b => ?_, fun b => ?_, fun b => ?_, fun b => rw_same _ _ _, fun b => ?_,
      hM.mono (fun j _ h => by omega) (fun j _ h => by omega)⟩
  · rw [rw_ne _ _ (by decide), rw_ne _ _ (by decide), h0 b]
  · rw [rw_ne _ _ (by decide), rw_ne _ _ (by decide), h1 b]
  · rw [rw_ne _ _ (by decide), rw_same]
  · rw [rw_ne _ _ (by decide), rw_ne _ _ (by decide), h4 b]
  · rw [rw_ne _ _ (by decide), rw_ne _ _ (by decide), h5 b]
  · rw [rw_ne _ _ (by decide), rw_ne _ _ (by decide), h7 b]

/-! ## The alignment loop at `d94c` -/

structure FwA (E : Bool → State) (d s : BitVec 64) (n i : Nat) (R : Bool → RegFile)
    (M : Bool → Memory) : Prop where
  hi : Hi E R
  x1 : ∀ b, (R b).read 1#5 = d + BitVec.ofNat 64 i
  x2 : ∀ b, (R b).read 2#5 = s + BitVec.ofNat 64 n
  x3 : ∀ b, (R b).read 3#5 = s + BitVec.ofNat 64 n
  x4 : ∀ b, (R b).read 4#5 = s + BitVec.ofNat 64 i
  x7 : ∀ b, (R b).read 7#5 = d
  mv : Mvs E M d s n (fun j => j < i) (fun j => i ≤ j)

theorem fw_align_iter (X : CopyEntry E d s n)
    (h30 : ∀ b, (E b).regs.read 30 = (E false).regs.read 30)
    (hQ : ∀ T, CopyPost E d s n T → Q T) (hfw : d.toNat < s.toNat) (i : Nat) (hi : i ≤ n)
    (next : i < n → ∀ (R : Bool → RegFile) (ps : Bool → PState) (M : Bool → Memory),
      FwA E d s n (i + 1) R M → Reach k E (S E R M 0x100d94c#64 ps) Q)
    (R : Bool → RegFile) (ps : Bool → PState) (M : Bool → Memory) (hR : FwA E d s n i R M) :
    Reach k E (S E R M 0x100d94c#64 ps) Q := by
  have hn := X.hn
  have sn := X.sn
  refine mvA X hR.mv 0xc94c (.addSubShift .W64 .SUB (.gpr 0#5) (.gpr 2#5) (.gpr 4#5) .LSL 0)
    0x100d950#64 (fun b => (R b).write 0#5 (BitVec.ofNat 64 (n - i))) ps (by decide +kernel)
    (fun b => by
      rw [x_subReg (by decide) (by decide) (by decide), hR.x2 b, hR.x4 b, mm_sub_off s i n hi hn] <;> rfl)
    ?_
  obtain ⟨R1, hR1⟩ : ∃ R1 : Bool → RegFile, R1 = fun b => ((R b).write 0#5
      (BitVec.ofNat 64 (n - i))).write 5#5 ((d + BitVec.ofNat 64 i) &&& 7#64) := ⟨_, rfl⟩
  refine mvA X hR.mv 0xc950 (.logicalImm .W64 .ANDS (.gpr 5#5) (.gpr 1#5) 7#64) 0x100d954#64 R1
    (fun _ => tstPS ((d + BitVec.ofNat 64 i) &&& 7#64)) (by decide +kernel)
    (fun b => by rw [x_ands (by decide) (by decide), rw_ne _ _ (by decide), hR.x1 b, hR1] <;> rfl) ?_
  have hHi1 : Hi E R1 := by
    rw [hR1]; exact (hR.hi.write 0#5 _ (by decide)).write 5#5 _ (by decide)
  have g : ∀ j : BitVec 5, (j == 0#5) = false → (j == 5#5) = false → ∀ b,
      (R1 b).read j = (R b).read j := fun j a1 a2 b => by
    rw [hR1]; simp only []; rw [rw_ne _ _ a2, rw_ne _ _ a1]
  by_cases hal : (d + BitVec.ofNat 64 i) &&& 7#64 = 0#64
  · refine mvA X hR.mv 0xc954 (.bCond .EQ 0x1c#64) 0x100d970#64 R1 _ (by decide +kernel)
      (fun b => x_bcond _ _ _ (by rw [tst_eq, hal]; rfl)) ?_
    refine fw_words0 X h30 hQ hfw i hi R1 _ M hHi1 (fun b => ?_) (fun b => ?_) (fun b => ?_)
      (fun b => ?_) (fun b => ?_) hR.mv
    · rw [hR1]; simp only []; rw [rw_ne _ _ (by decide), rw_same]
    · rw [g _ (by decide) (by decide), hR.x1 b]
    · rw [g _ (by decide) (by decide), hR.x4 b]
    · rw [hR1]; simp only []; rw [rw_same, hal]
    · rw [g _ (by decide) (by decide), hR.x7 b]
  refine mvA X hR.mv 0xc954 (.bCond .EQ 0x1c#64) 0x100d958#64 R1 _ (by decide +kernel)
    (fun b => x_bcond _ _ _ (by
      rw [tst_eq, show (((d + BitVec.ofNat 64 i) &&& 7#64) == 0#64) = false by simpa using hal]
      rfl)) ?_
  refine mvA X hR.mv 0xc958 (.addSubShift .W64 .SUBS .xzr (.gpr 4#5) (.gpr 3#5) .LSL 0)
    0x100d95c#64 R1 (fun _ => cmp64 (s + BitVec.ofNat 64 i) (s + BitVec.ofNat 64 n))
    (by decide +kernel)
    (fun b => by
      rw [x_cmpReg (by decide) (by decide), g _ (by decide) (by decide),
        g _ (by decide) (by decide), hR.x4 b, hR.x3 b] <;> rfl) ?_
  have ce : ConditionHolds .EQ (cmp64 (s + BitVec.ofNat 64 i) (s + BitVec.ofNat 64 n))
      = decide (i = n) := by
    rw [cond_eq]
    exact decide_eq_decide.mpr ((BitVec.add_right_inj s).trans (mm_ofNat_inj (by omega) (by omega)))
  by_cases hin : i = n
  · refine mvA X hR.mv 0xc95c (.bCond .EQ 0xc8#64) 0x100da24#64 R1 _ (by decide +kernel)
      (fun b => x_bcond _ _ _ (by rw [ce, decide_eq_true hin]; rfl)) ?_
    exact mv_ret X h30 hQ hR.mv (fun j hj => by omega) hHi1
      (fun b => by rw [g _ (by decide) (by decide), hR.x7 b])
  refine mvA X hR.mv 0xc95c (.bCond .EQ 0xc8#64) 0x100d960#64 R1 _ (by decide +kernel)
    (fun b => x_bcond _ _ _ (by rw [ce, decide_eq_false hin]; rfl)) ?_
  have hlt : i < n := by omega
  obtain ⟨R2, hR2⟩ : ∃ R2 : Bool → RegFile, R2 = fun b => ((R1 b).write 4#5
      (s + BitVec.ofNat 64 (i + 1))).write 5#5 (zb ((E b).mem.read8 (s + BitVec.ofNat 64 i))) :=
    ⟨_, rfl⟩
  refine mvLd8 X hR.mv 0xc960 5#5 (.PostIndex (.gpr 4#5) 1#64) i
    (some (4#5, s + BitVec.ofNat 64 (i + 1))) (pc' := 0x100d964#64) R2 (by decide +kernel)
    ⟨_, rfl⟩ hlt (Nat.le_refl _)
    (fun b => by
      rw [am_post _ _ (by decide), g _ (by decide) (by decide), hR.x4 b, mm_add1])
    (fun b => by rw [hR2]; rfl) rfl ?_
  obtain ⟨R3, hR3⟩ : ∃ R3 : Bool → RegFile, R3 = fun b =>
      (R2 b).write 1#5 (d + BitVec.ofNat 64 (i + 1)) := ⟨_, rfl⟩
  refine mvSt8 X hR.mv 0xc964 5#5 (.PostIndex (.gpr 1#5) 1#64) i
    (some (1#5, d + BitVec.ofNat 64 (i + 1))) (pc' := 0x100d968#64) R3 (fun j => i + 1 ≤ j)
    (by decide +kernel) ⟨_, rfl⟩ hlt (fun j hj hu => ⟨by omega, by omega⟩)
    (fun b => by
      rw [am_post _ _ (by decide), hR2]; simp only []
      rw [rw_ne _ _ (by decide), rw_ne _ _ (by decide), g _ (by decide) (by decide), hR.x1 b,
        mm_add1])
    (fun b => by rw [hR2]; exact rw_same _ _ _) (fun b => by rw [hR3]; rfl) rfl (fun M1 C1 => ?_)
  refine mvA X C1 0xc968 (.b 0xffffffffffffffe4#64) 0x100d94c#64 R3 _ (by decide +kernel)
    (fun b => x_b _) ?_
  have k3 : ∀ j : BitVec 5, (j == 0#5) = false → (j == 5#5) = false → (j == 4#5) = false →
      (j == 1#5) = false → ∀ b, (R3 b).read j = (R b).read j := fun j a1 a2 a3 a4 b => by
    rw [hR3, hR2]; simp only []
    rw [rw_ne _ _ a4, rw_ne _ _ a2, rw_ne _ _ a3, g _ a1 a2]
  refine next hlt R3 _ M1 ⟨?_, fun b => by rw [hR3]; exact rw_same _ _ _, fun b => ?_, fun b => ?_,
    fun b => ?_, fun b => ?_, C1.mono (fun j _ h => by omega) (fun j _ h => h)⟩
  · rw [hR3, hR2]
    exact ((hHi1.write 4#5 _ (by decide)).write 5#5 _ (by decide)).write 1#5 _ (by decide)
  · rw [k3 _ (by decide) (by decide) (by decide) (by decide), hR.x2 b]
  · rw [k3 _ (by decide) (by decide) (by decide) (by decide), hR.x3 b]
  · rw [hR3, hR2]; simp only []; rw [rw_ne _ _ (by decide), rw_ne _ _ (by decide), rw_same]
  · rw [k3 _ (by decide) (by decide) (by decide) (by decide), hR.x7 b]

theorem fw_align (X : CopyEntry E d s n)
    (h30 : ∀ b, (E b).regs.read 30 = (E false).regs.read 30)
    (hQ : ∀ T, CopyPost E d s n T → Q T) (hfw : d.toNat < s.toNat) :
    ∀ m i, m = n - i → i ≤ n → ∀ (R : Bool → RegFile) (ps : Bool → PState) (M : Bool → Memory),
      FwA E d s n i R M → Reach k E (S E R M 0x100d94c#64 ps) Q := by
  intro m
  induction m with
  | zero =>
    intro i hm hi
    exact fw_align_iter X h30 hQ hfw i hi (fun h => absurd h (by omega))
  | succ m ih =>
    intro i hm hi
    exact fw_align_iter X h30 hQ hfw i hi (fun h => ih (i + 1) (by omega) (by omega))

end Q783
end

section
/-!
# q783: `memmove`, backward copy (`s < d`)
-/

open Arm64 ChachaPolyCt Q772

set_option maxRecDepth 100000

namespace Q783

variable {k : State → State} {E : Bool → State} {Q : (Bool → State) → Prop}
  {d s : BitVec 64} {n : Nat}

theorem mm_pred (c : Nat) :
    BitVec.ofNat 64 (c + 1) - (1#12).zeroExtend 64 = BitVec.ofNat 64 c := by
  rw [show ((1#12).zeroExtend 64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, BitVec.ofNat_add,
    BitVec.add_sub_cancel]

theorem mm_sub8 (c : Nat) :
    BitVec.ofNat 64 (c + 8) - (8#12).zeroExtend 64 = BitVec.ofNat 64 c := by
  rw [show ((8#12).zeroExtend 64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, BitVec.ofNat_add,
    BitVec.add_sub_cancel]

theorem mm_ne0 (c : Nat) (hc : c + 1 < 2 ^ 64) : (BitVec.ofNat 64 (c + 1) == 0#64) = false := by
  rw [beq_eq_false_iff_ne]
  intro h
  have := congrArg BitVec.toNat h
  rw [toNat_ofNat_lt hc] at this
  simp at this

structure BwB (E : Bool → State) (d s : BitVec 64) (n c : Nat) (R : Bool → RegFile)
    (M : Bool → Memory) : Prop where
  hi : Hi E R
  x3 : ∀ b, (R b).read 3#5 = BitVec.ofNat 64 c
  x4 : ∀ b, (R b).read 4#5 = s
  x7 : ∀ b, (R b).read 7#5 = d
  mv : Mvs E M d s n (fun j => c ≤ j) (fun j => j < c)

/-! ## The byte loop at `d9c4` -/

theorem bw_bytes_iter (X : CopyEntry E d s n)
    (h30 : ∀ b, (E b).regs.read 30 = (E false).regs.read 30)
    (hQ : ∀ T, CopyPost E d s n T → Q T) (hbw : s.toNat < d.toNat) (c : Nat) (hc : c ≤ n)
    (next : ∀ c', c' + 1 = c → ∀ (R : Bool → RegFile) (ps : Bool → PState) (M : Bool → Memory),
      BwB E d s n c' R M → Reach k E (S E R M 0x100d9c4#64 ps) Q)
    (R : Bool → RegFile) (ps : Bool → PState) (M : Bool → Memory) (hR : BwB E d s n c R M) :
    Reach k E (S E R M 0x100d9c4#64 ps) Q := by
  have hn := X.hn
  by_cases hc0 : c = 0
  · refine mvA X hR.mv 0xc9c4 (.cbz .W64 false (.gpr 3#5) 0x60#64) 0x100da24#64 R ps
      (by decide +kernel) (fun b => x_cbz64 (by decide) _ _ _ (by rw [hR.x3 b, hc0]; rfl)) ?_
    exact mv_ret X h30 hQ hR.mv (fun j hj => by omega) hR.hi hR.x7
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  refine mvA X hR.mv 0xc9c4 (.cbz .W64 false (.gpr 3#5) 0x60#64) 0x100d9c8#64 R ps
    (by decide +kernel)
    (fun b => x_cbz64 (by decide) _ _ _ (by rw [hR.x3 b, mm_ne0 c' (by omega)]; rfl)) ?_
  refine mvA X hR.mv 0xc9c8 (.addSubImm .W64 .SUB (.gpr 3#5) (.gpr 3#5) 1#12 false) 0x100d9cc#64
    (fun b => (R b).write 3#5 (BitVec.ofNat 64 c')) ps (by decide +kernel)
    (fun b => by rw [x_subImm (by decide) (by decide), hR.x3 b, mm_pred] <;> rfl) ?_
  refine mvLd8 X hR.mv 0xc9cc 1#5 (.RegOffset (.gpr 4#5) (.gpr 3#5) .UXTX 0) c' none
    (pc' := 0x100d9d0#64)
    (fun b => ((R b).write 3#5 (BitVec.ofNat 64 c')).write 1#5
      (zb ((E b).mem.read8 (s + BitVec.ofNat 64 c'))))
    (by decide +kernel) ⟨_, rfl⟩ (by omega) (by omega)
    (fun b => by rw [am_reg _ _ (by decide) (by decide), rw_ne _ _ (by decide), hR.x4 b, rw_same])
    (fun b => rfl) rfl ?_
  refine mvSt8 X hR.mv 0xc9d0 1#5 (.RegOffset (.gpr 7#5) (.gpr 3#5) .UXTX 0) c' none
    (pc' := 0x100d9d4#64)
    (fun b => ((R b).write 3#5 (BitVec.ofNat 64 c')).write 1#5
      (zb ((E b).mem.read8 (s + BitVec.ofNat 64 c'))))
    (fun j => j < c') (by decide +kernel) ⟨_, rfl⟩ (by omega)
    (fun j hj hu => ⟨by omega, by omega⟩)
    (fun b => by
      rw [am_reg _ _ (by decide) (by decide), rw_ne _ _ (by decide), rw_ne _ _ (by decide),
        hR.x7 b, rw_ne _ _ (by decide), rw_same])
    (fun b => rw_same _ _ _) (fun b => rfl) rfl (fun M1 C1 => ?_)
  refine mvA X C1 0xc9d4 (.b 0xfffffffffffffff0#64) 0x100d9c4#64 _ ps (by decide +kernel)
    (fun b => x_b _) ?_
  refine next c' rfl _ ps M1 ⟨(hR.hi.write 3#5 _ (by decide)).write 1#5 _ (by decide), fun b => ?_,
    fun b => ?_, fun b => ?_, C1.mono (fun j _ h => by omega) (fun j _ h => h)⟩
  · rw [rw_ne _ _ (by decide), rw_same]
  · rw [rw_ne _ _ (by decide), rw_ne _ _ (by decide), hR.x4 b]
  · rw [rw_ne _ _ (by decide), rw_ne _ _ (by decide), hR.x7 b]

theorem bw_bytes (X : CopyEntry E d s n)
    (h30 : ∀ b, (E b).regs.read 30 = (E false).regs.read 30)
    (hQ : ∀ T, CopyPost E d s n T → Q T) (hbw : s.toNat < d.toNat) :
    ∀ c, c ≤ n → ∀ (R : Bool → RegFile) (ps : Bool → PState) (M : Bool → Memory),
      BwB E d s n c R M → Reach k E (S E R M 0x100d9c4#64 ps) Q := by
  intro c
  induction c with
  | zero => intro hc; exact bw_bytes_iter X h30 hQ hbw 0 hc (fun c' h => absurd h (by omega))
  | succ c ih =>
    intro hc
    exact bw_bytes_iter X h30 hQ hbw (c + 1) hc (fun c' h => by
      obtain rfl : c' = c := by omega
      exact ih (by omega))

/-! ## The word loop at `da10` -/

structure BwW (E : Bool → State) (d s : BitVec 64) (n c c' : Nat) (R : Bool → RegFile)
    (M : Bool → Memory) : Prop where
  hi : Hi E R
  x1 : ∀ b, (R b).read 1#5 = BitVec.ofNat 64 c'
  x2 : ∀ b, (R b).read 2#5 = BitVec.ofNat 64 (c % 8)
  x3 : ∀ b, (R b).read 3#5 = BitVec.ofNat 64 c
  x4 : ∀ b, (R b).read 4#5 = s
  x7 : ∀ b, (R b).read 7#5 = d
  mv : Mvs E M d s n (fun j => c' ≤ j) (fun j => j < c')

theorem bw_words_iter (X : CopyEntry E d s n)
    (h30 : ∀ b, (E b).regs.read 30 = (E false).regs.read 30)
    (hQ : ∀ T, CopyPost E d s n T → Q T) (hbw : s.toNat < d.toNat) (c c' : Nat) (hc : c ≤ n)
    (hc' : c' ≤ c) (hmod : c' % 8 = c % 8)
    (next : ∀ c'', c'' + 8 = c' → ∀ (R : Bool → RegFile) (ps : Bool → PState) (M : Bool → Memory),
      BwW E d s n c c'' R M → Reach k E (S E R M 0x100da10#64 ps) Q)
    (R : Bool → RegFile) (ps : Bool → PState) (M : Bool → Memory) (hR : BwW E d s n c c' R M) :
    Reach k E (S E R M 0x100da10#64 ps) Q := by
  have hn := X.hn
  refine mvA X hR.mv 0xca10 (.addSubShift .W64 .SUBS .xzr (.gpr 1#5) (.gpr 2#5) .LSL 0)
    0x100da14#64 R (fun _ => cmp64 (BitVec.ofNat 64 c') (BitVec.ofNat 64 (c % 8)))
    (by decide +kernel) (fun b => by rw [x_cmpReg (by decide) (by decide), hR.x1 b, hR.x2 b] <;> rfl)
    ?_
  refine mvA X hR.mv 0xca14 (.addSubImm .W64 .SUB (.gpr 1#5) (.gpr 1#5) 8#12 false) 0x100da18#64
    (fun b => (R b).write 1#5 (BitVec.ofNat 64 c' - (8#12).zeroExtend 64)) _ (by decide +kernel)
    (fun b => by rw [x_subImm (by decide) (by decide), hR.x1 b] <;> rfl) ?_
  have ce : ConditionHolds .NE (cmp64 (BitVec.ofNat 64 c') (BitVec.ofNat 64 (c % 8)))
      = decide (c' ≠ c % 8) := by
    rw [cond_ne]; exact decide_eq_decide.mpr (not_congr (mm_ofNat_inj (by omega) (by omega)))
  by_cases he : c' = c % 8
  · refine mvA X hR.mv 0xca18 (.bCond .NE 0xfffffffffffffff0#64) 0x100da1c#64 _ _
      (by decide +kernel) (fun b => x_bcond _ _ _ (by rw [ce, decide_eq_false (fun h => h he)]; rfl))
      ?_
    refine mvA X hR.mv 0xca1c (.logicalImm .W64 .AND (.gpr 3#5) (.gpr 3#5) 7#64) 0x100da20#64
      (fun b => ((R b).write 1#5 (BitVec.ofNat 64 c' - (8#12).zeroExtend 64)).write 3#5
        (BitVec.ofNat 64 (c % 8))) _ (by decide +kernel)
      (fun b => by
        rw [x_and (by decide) (by decide), rw_ne _ _ (by decide), hR.x3 b, mm_and7,
          toNat_ofNat_lt (by omega)] <;> rfl) ?_
    refine mvA X hR.mv 0xca20 (.b 0xffffffffffffffa4#64) 0x100d9c4#64 _ _ (by decide +kernel)
      (fun b => x_b _) ?_
    refine bw_bytes X h30 hQ hbw (c % 8) (by omega) _ _ _
      ⟨(hR.hi.write 1#5 _ (by decide)).write 3#5 _ (by decide), fun b => rw_same _ _ _,
        fun b => ?_, fun b => ?_, hR.mv.mono (fun j _ h => by omega) (fun j _ h => by omega)⟩
    · rw [rw_ne _ _ (by decide), rw_ne _ _ (by decide), hR.x4 b]
    · rw [rw_ne _ _ (by decide), rw_ne _ _ (by decide), hR.x7 b]
  obtain ⟨c'', rfl⟩ : ∃ c'', c' = c'' + 8 := ⟨c' - 8, by omega⟩
  refine mvA X hR.mv 0xca18 (.bCond .NE 0xfffffffffffffff0#64) 0x100da08#64 _ _
    (by decide +kernel) (fun b => x_bcond _ _ _ (by rw [ce, decide_eq_true he]; rfl)) ?_
  refine mvLd64 X hR.mv 0xca08 0#5 (.RegOffset (.gpr 4#5) (.gpr 1#5) .UXTX 0) c''
    (pc' := 0x100da0c#64)
    (fun b => ((R b).write 1#5 (BitVec.ofNat 64 c'')).write 0#5 (w64 E s b c''))
    (by decide +kernel) ⟨_, rfl⟩ (by omega) (fun t ht => by omega)
    (fun b => by
      rw [am_reg _ _ (by decide) (by decide), rw_ne _ _ (by decide), hR.x4 b, rw_same, mm_sub8])
    (fun b => by rw [mm_sub8]) rfl ?_
  refine mvSt64 X hR.mv 0xca0c 0#5 (.RegOffset (.gpr 7#5) (.gpr 1#5) .UXTX 0) c''
    (pc' := 0x100da10#64) (fun j => j < c'') (by decide +kernel) ⟨_, rfl⟩ (by omega)
    (fun j hj hu => ⟨by omega, fun t ht => by omega⟩)
    (fun b => by
      rw [am_reg _ _ (by decide) (by decide), rw_ne _ _ (by decide), rw_ne _ _ (by decide),
        hR.x7 b, rw_ne _ _ (by decide), rw_same])
    (fun b => rw_same _ _ _) rfl (fun M1 C1 => ?_)
  refine next c'' rfl _ _ M1 ⟨((hR.hi.write 1#5 _ (by decide)).write 0#5 _ (by decide)),
    fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_,
    C1.mono (fun j _ h => by omega) (fun j _ h => h)⟩
  · rw [rw_ne _ _ (by decide), rw_same]
  · rw [rw_ne _ _ (by decide), rw_ne _ _ (by decide), hR.x2 b]
  · rw [rw_ne _ _ (by decide), rw_ne _ _ (by decide), hR.x3 b]
  · rw [rw_ne _ _ (by decide), rw_ne _ _ (by decide), hR.x4 b]
  · rw [rw_ne _ _ (by decide), rw_ne _ _ (by decide), hR.x7 b]

theorem bw_words (X : CopyEntry E d s n)
    (h30 : ∀ b, (E b).regs.read 30 = (E false).regs.read 30)
    (hQ : ∀ T, CopyPost E d s n T → Q T) (hbw : s.toNat < d.toNat) (c : Nat) (hc : c ≤ n) :
    ∀ q c', c' = c % 8 + 8 * q → c' ≤ c → ∀ (R : Bool → RegFile) (ps : Bool → PState)
      (M : Bool → Memory), BwW E d s n c c' R M → Reach k E (S E R M 0x100da10#64 ps) Q := by
  intro q
  induction q with
  | zero =>
    intro c' hq hc'
    exact bw_words_iter X h30 hQ hbw c c' hc hc' (by omega) (fun c'' h => absurd h (by omega))
  | succ q ih =>
    intro c' hq hc'
    exact bw_words_iter X h30 hQ hbw c c' hc hc' (by omega) (fun c'' h =>
      ih c'' (by omega) (by omega))

/-- `d9fc`: entry of the word loop. -/
theorem bw_words0 (X : CopyEntry E d s n)
    (h30 : ∀ b, (E b).regs.read 30 = (E false).regs.read 30)
    (hQ : ∀ T, CopyPost E d s n T → Q T) (hbw : s.toNat < d.toNat) (c : Nat) (hc : c ≤ n)
    (R : Bool → RegFile) (ps : Bool → PState) (M : Bool → Memory) (hR : BwB E d s n c R M) :
    Reach k E (S E R M 0x100d9fc#64 ps) Q := by
  have hn := X.hn
  refine mvA X hR.mv 0xc9fc (.logicalImm .W64 .AND (.gpr 2#5) (.gpr 3#5) 7#64) 0x100da00#64
    (fun b => (R b).write 2#5 (BitVec.ofNat 64 (c % 8))) ps (by decide +kernel)
    (fun b => by
      rw [x_and (by decide) (by decide), hR.x3 b, mm_and7, toNat_ofNat_lt (by omega)] <;> rfl) ?_
  refine mvA X hR.mv 0xca00 (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 3#5) .LSL 0) 0x100da04#64
    (fun b => ((R b).write 2#5 (BitVec.ofNat 64 (c % 8))).write 1#5 (BitVec.ofNat 64 c)) ps
    (by decide +kernel)
    (fun b => by rw [x_mov (by decide) (by decide), rw_ne _ _ (by decide), hR.x3 b] <;> rfl) ?_
  refine mvA X hR.mv 0xca04 (.b 0xc#64) 0x100da10#64 _ ps (by decide +kernel) (fun b => x_b _) ?_
  refine bw_words X h30 hQ hbw c hc (c / 8) c (by omega) (Nat.le_refl _) _ ps M
    ⟨(hR.hi.write 2#5 _ (by decide)).write 1#5 _ (by decide), fun b => rw_same _ _ _,
      fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, hR.mv⟩
  · rw [rw_ne _ _ (by decide), rw_same]
  · rw [rw_ne _ _ (by decide), rw_ne _ _ (by decide), hR.x3 b]
  · rw [rw_ne _ _ (by decide), rw_ne _ _ (by decide), hR.x4 b]
  · rw [rw_ne _ _ (by decide), rw_ne _ _ (by decide), hR.x7 b]

/-! ## The alignment loop at `d9d8` -/

theorem bw_align_iter (X : CopyEntry E d s n)
    (h30 : ∀ b, (E b).regs.read 30 = (E false).regs.read 30)
    (hQ : ∀ T, CopyPost E d s n T → Q T) (hbw : s.toNat < d.toNat) (c : Nat) (hc : c ≤ n)
    (next : ∀ c', c' + 1 = c → ∀ (R : Bool → RegFile) (ps : Bool → PState) (M : Bool → Memory),
      BwB E d s n c' R M → Reach k E (S E R M 0x100d9d8#64 ps) Q)
    (R : Bool → RegFile) (ps : Bool → PState) (M : Bool → Memory) (hR : BwB E d s n c R M) :
    Reach k E (S E R M 0x100d9d8#64 ps) Q := by
  have hn := X.hn
  obtain ⟨R2, hR2⟩ : ∃ R2 : Bool → RegFile, R2 = fun b => ((R b).write 1#5
      (d + BitVec.ofNat 64 c)).write 2#5 (BitVec.ofNat 64 c - (1#12).zeroExtend 64) := ⟨_, rfl⟩
  refine mvA X hR.mv 0xc9d8 (.addSubShift .W64 .ADD (.gpr 1#5) (.gpr 7#5) (.gpr 3#5) .LSL 0)
    0x100d9dc#64 (fun b => (R b).write 1#5 (d + BitVec.ofNat 64 c)) ps (by decide +kernel)
    (fun b => by rw [x_addReg (by decide) (by decide) (by decide), hR.x7 b, hR.x3 b] <;> rfl) ?_
  refine mvA X hR.mv 0xc9dc (.addSubImm .W64 .SUB (.gpr 2#5) (.gpr 3#5) 1#12 false) 0x100d9e0#64
    R2 ps (by decide +kernel)
    (fun b => by rw [x_subImm (by decide) (by decide), rw_ne _ _ (by decide), hR.x3 b, hR2] <;> rfl)
    ?_
  have g : ∀ j : BitVec 5, (j == 1#5) = false → (j == 2#5) = false → ∀ b,
      (R2 b).read j = (R b).read j := fun j a1 a2 b => by
    rw [hR2]; simp only []; rw [rw_ne _ _ a2, rw_ne _ _ a1]
  have hHi2 : Hi E R2 := by
    rw [hR2]; exact (hR.hi.write 1#5 _ (by decide)).write 2#5 _ (by decide)
  refine mvA X hR.mv 0xc9e0 (.logicalImm .W64 .ANDS .xzr (.gpr 1#5) 7#64) 0x100d9e4#64 R2
    (fun _ => tstPS ((d + BitVec.ofNat 64 c) &&& 7#64)) (by decide +kernel)
    (fun b => by
      rw [x_tst (by decide), hR2]; simp only []
      rw [rw_ne _ _ (by decide), rw_same] <;> rfl) ?_
  have hB2 : BwB E d s n c R2 M :=
    ⟨hHi2, fun b => by rw [g _ (by decide) (by decide), hR.x3 b],
      fun b => by rw [g _ (by decide) (by decide), hR.x4 b],
      fun b => by rw [g _ (by decide) (by decide), hR.x7 b], hR.mv⟩
  by_cases hal : (d + BitVec.ofNat 64 c) &&& 7#64 = 0#64
  · refine mvA X hR.mv 0xc9e4 (.bCond .EQ 0x18#64) 0x100d9fc#64 R2 _ (by decide +kernel)
      (fun b => x_bcond _ _ _ (by rw [tst_eq, hal]; rfl)) ?_
    exact bw_words0 X h30 hQ hbw c hc R2 _ M hB2
  refine mvA X hR.mv 0xc9e4 (.bCond .EQ 0x18#64) 0x100d9e8#64 R2 _ (by decide +kernel)
    (fun b => x_bcond _ _ _ (by
      rw [tst_eq, show (((d + BitVec.ofNat 64 c) &&& 7#64) == 0#64) = false by simpa using hal]
      rfl)) ?_
  by_cases hc0 : c = 0
  · refine mvA X hR.mv 0xc9e8 (.cbz .W64 false (.gpr 3#5) 0x3c#64) 0x100da24#64 R2 _
      (by decide +kernel) (fun b => x_cbz64 (by decide) _ _ _ (by rw [hB2.x3 b, hc0]; rfl)) ?_
    exact mv_ret X h30 hQ hR.mv (fun j hj => by omega) hHi2 hB2.x7
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  refine mvA X hR.mv 0xc9e8 (.cbz .W64 false (.gpr 3#5) 0x3c#64) 0x100d9ec#64 R2 _
    (by decide +kernel)
    (fun b => x_cbz64 (by decide) _ _ _ (by rw [hB2.x3 b, mm_ne0 c' (by omega)]; rfl)) ?_
  have x2 : ∀ b, (R2 b).read 2#5 = BitVec.ofNat 64 c' := fun b => by
    rw [hR2]; simp only []; rw [rw_same, mm_pred]
  refine mvLd8 X hR.mv 0xc9ec 1#5 (.RegOffset (.gpr 4#5) (.gpr 2#5) .UXTX 0) c' none
    (pc' := 0x100d9f0#64)
    (fun b => (R2 b).write 1#5 (zb ((E b).mem.read8 (s + BitVec.ofNat 64 c'))))
    (by decide +kernel) ⟨_, rfl⟩ (by omega) (by omega)
    (fun b => by rw [am_reg _ _ (by decide) (by decide), hB2.x4 b, x2 b])
    (fun b => rfl) rfl ?_
  refine mvA X hR.mv 0xc9f0 (.logicalShift .W64 .ORR (.gpr 3#5) .xzr (.gpr 2#5) .LSL 0) 0x100d9f4#64
    (fun b => ((R2 b).write 1#5 (zb ((E b).mem.read8 (s + BitVec.ofNat 64 c')))).write 3#5
      (BitVec.ofNat 64 c')) _ (by decide +kernel)
    (fun b => by rw [x_mov (by decide) (by decide), rw_ne _ _ (by decide), x2 b] <;> rfl) ?_
  refine mvSt8 X hR.mv 0xc9f4 1#5 (.RegOffset (.gpr 7#5) (.gpr 2#5) .UXTX 0) c' none
    (pc' := 0x100d9f8#64)
    (fun b => ((R2 b).write 1#5 (zb ((E b).mem.read8 (s + BitVec.ofNat 64 c')))).write 3#5
      (BitVec.ofNat 64 c'))
    (fun j => j < c') (by decide +kernel) ⟨_, rfl⟩ (by omega)
    (fun j hj hu => ⟨by omega, by omega⟩)
    (fun b => by
      rw [am_reg _ _ (by decide) (by decide), rw_ne _ _ (by decide), rw_ne _ _ (by decide),
        hB2.x7 b, rw_ne _ _ (by decide), rw_ne _ _ (by decide), x2 b])
    (fun b => by rw [rw_ne _ _ (by decide), rw_same]) (fun b => rfl) rfl (fun M1 C1 => ?_)
  refine mvA X C1 0xc9f8 (.b 0xffffffffffffffe0#64) 0x100d9d8#64 _ _ (by decide +kernel)
    (fun b => x_b _) ?_
  refine next c' rfl _ _ M1 ⟨(hHi2.write 1#5 _ (by decide)).write 3#5 _ (by decide),
    fun b => rw_same _ _ _, fun b => ?_, fun b => ?_, C1.mono (fun j _ h => by omega) (fun j _ h => h)⟩
  · rw [rw_ne _ _ (by decide), rw_ne _ _ (by decide), hB2.x4 b]
  · rw [rw_ne _ _ (by decide), rw_ne _ _ (by decide), hB2.x7 b]

theorem bw_align (X : CopyEntry E d s n)
    (h30 : ∀ b, (E b).regs.read 30 = (E false).regs.read 30)
    (hQ : ∀ T, CopyPost E d s n T → Q T) (hbw : s.toNat < d.toNat) :
    ∀ c, c ≤ n → ∀ (R : Bool → RegFile) (ps : Bool → PState) (M : Bool → Memory),
      BwB E d s n c R M → Reach k E (S E R M 0x100d9d8#64 ps) Q := by
  intro c
  induction c with
  | zero => intro hc; exact bw_align_iter X h30 hQ hbw 0 hc (fun c' h => absurd h (by omega))
  | succ c ih =>
    intro hc
    exact bw_align_iter X h30 hQ hbw (c + 1) hc (fun c' h => by
      obtain rfl : c' = c := by omega
      exact ih (by omega))

end Q783
end

section
/-!
# q783: musl's `memmove` (`0x100d904`)

`d = s` returns at once; when the buffers are apart (`(s - n - d) mod 2^64 ≤ (-2n) mod 2^64`, which
for `n ≤ 2^63` and non-wrapping buffers means they are disjoint) it tail-calls `memcpy`; otherwise
it copies forward (`d < s`) or backward (`s < d`), by words when `d ≡ s (mod 8)`.
-/

open Arm64 ChachaPolyCt Q772

set_option maxRecDepth 100000

namespace Q783

variable {k : State → State} {E : Bool → State} {Q : (Bool → State) → Prop}
  {d s : BitVec 64} {n : Nat}

theorem returnSites_memmove : returnSites memmoveAddr =
    [0x1003ca4#64, 0x1004064#64, 0x1004160#64, 0x10041f4#64, 0x100438c#64, 0x10043dc#64,
     0x10046f8#64, 0x1004790#64, 0x1005f28#64, 0x1005f58#64] := by
  decide +kernel

theorem memmove_lo : ∀ r ∈ returnSites memmoveAddr, r.toNat < 0x100d670 ∨ 0x100daa0 ≤ r.toNat := by
  rw [returnSites_memmove]; simp

/-- `memmove`'s test for calling `memcpy`, with `n ≤ 2^63` and non-wrapping buffers, means the
buffers are disjoint. -/
theorem mm_disj (d s : BitVec 64) (n : Nat) (hn : n ≤ 2 ^ 63) (dn : d.toNat + n ≤ 2 ^ 64)
    (sn : s.toNat + n ≤ 2 ^ 64)
    (h : (s - BitVec.ofNat 64 n - d).toNat ≤ (0#64 - BitVec.ofNat 64 n <<< (1 % 64)).toNat) :
    s.toNat + n ≤ d.toNat ∨ d.toNat + n ≤ s.toNat := by
  have hd := d.isLt
  have hs := s.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.reduceMod, Nat.pow_one, Nat.zero_mod] at h
  rw [Nat.mod_eq_of_lt (a := n) (by omega)] at h
  omega

theorem mm_addsh (s : BitVec 64) (n : Nat) :
    s - BitVec.ofNat 64 n + BitVec.ofNat 64 n <<< (1 % 64) = s + BitVec.ofNat 64 n := by
  have e : BitVec.ofNat 64 n <<< (1 % 64) = BitVec.ofNat 64 n + BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
      Nat.reduceMod, Nat.pow_one]
    omega
  rw [e, ← BitVec.add_assoc, BitVec.sub_add_cancel]

theorem mm_main (X : CopyEntry E d s n) (hn63 : n ≤ 2 ^ 63)
    (h30 : ∀ b, (E b).regs.read 30 = (E false).regs.read 30)
    (hQ : ∀ T, CopyPost E d s n T → Q T) (R : Bool → RegFile) (ps : Bool → PState) (hHi : Hi E R)
    (h0 : ∀ b, (R b).read 0#5 = d) (h1 : ∀ b, (R b).read 1#5 = s)
    (h2 : ∀ b, (R b).read 2#5 = BitVec.ofNat 64 n) :
    Reach k E (S E R (fun b => (E b).mem) 0x100d904#64 ps) Q := by
  have hn := X.hn
  have C0 := Mvs.init E d s n
  -- mov x7, x0; mov x4, x1; cmp x0, x1; mov x3, x2
  obtain ⟨R3, hR3⟩ : ∃ R3 : Bool → RegFile, R3 = fun b =>
      (((R b).write 7#5 d).write 4#5 s).write 3#5 (BitVec.ofNat 64 n) := ⟨_, rfl⟩
  refine mvA X C0 0xc904 (.logicalShift .W64 .ORR (.gpr 7#5) .xzr (.gpr 0#5) .LSL 0) 0x100d908#64
    (fun b => (R b).write 7#5 d) ps (by decide +kernel)
    (fun b => by rw [x_mov (by decide) (by decide), h0 b] <;> rfl) ?_
  refine mvA X C0 0xc908 (.logicalShift .W64 .ORR (.gpr 4#5) .xzr (.gpr 1#5) .LSL 0) 0x100d90c#64
    (fun b => ((R b).write 7#5 d).write 4#5 s) ps (by decide +kernel)
    (fun b => by rw [x_mov (by decide) (by decide), rw_ne _ _ (by decide), h1 b] <;> rfl) ?_
  refine mvA X C0 0xc90c (.addSubShift .W64 .SUBS .xzr (.gpr 0#5) (.gpr 1#5) .LSL 0) 0x100d910#64
    (fun b => ((R b).write 7#5 d).write 4#5 s) (fun _ => cmp64 d s) (by decide +kernel)
    (fun b => by
      rw [x_cmpReg (by decide) (by decide), rw_ne _ _ (by decide), rw_ne _ _ (by decide), h0 b,
        rw_ne _ _ (by decide), rw_ne _ _ (by decide), h1 b] <;> rfl) ?_
  refine mvA X C0 0xc910 (.logicalShift .W64 .ORR (.gpr 3#5) .xzr (.gpr 2#5) .LSL 0) 0x100d914#64
    R3 _ (by decide +kernel)
    (fun b => by
      rw [x_mov (by decide) (by decide), rw_ne _ _ (by decide), rw_ne _ _ (by decide), h2 b, hR3]
      <;> rfl) ?_
  have hHi3 : Hi E R3 := by
    rw [hR3]
    exact ((hHi.write 7#5 _ (by decide)).write 4#5 _ (by decide)).write 3#5 _ (by decide)
  have r3 : ∀ j : BitVec 5, (j == 7#5) = false → (j == 4#5) = false → (j == 3#5) = false →
      ∀ b, (R3 b).read j = (R b).read j := fun j a1 a2 a3 b => by
    rw [hR3]; simp only []; rw [rw_ne _ _ a3, rw_ne _ _ a2, rw_ne _ _ a1]
  have g7 : ∀ b, (R3 b).read 7#5 = d := fun b => by
    rw [hR3]; simp only []; rw [rw_ne _ _ (by decide), rw_ne _ _ (by decide), rw_same]
  have g4 : ∀ b, (R3 b).read 4#5 = s := fun b => by
    rw [hR3]; simp only []; rw [rw_ne _ _ (by decide), rw_same]
  have g3 : ∀ b, (R3 b).read 3#5 = BitVec.ofNat 64 n := fun b => by
    rw [hR3]; simp only []; rw [rw_same]
  have g0 : ∀ b, (R3 b).read 0#5 = d := fun b => by
    rw [r3 _ (by decide) (by decide) (by decide), h0 b]
  have g1 : ∀ b, (R3 b).read 1#5 = s := fun b => by
    rw [r3 _ (by decide) (by decide) (by decide), h1 b]
  have g2 : ∀ b, (R3 b).read 2#5 = BitVec.ofNat 64 n := fun b => by
    rw [r3 _ (by decide) (by decide) (by decide), h2 b]
  -- b.eq: d = s
  by_cases hds : d = s
  · refine mvA X C0 0xc914 (.bCond .EQ 0x110#64) 0x100da24#64 R3 _ (by decide +kernel)
      (fun b => x_bcond _ _ _ (by rw [cond_eq, decide_eq_true hds]; rfl)) ?_
    have Ceq : Mvs E (fun b => (E b).mem) d s n (fun _ => True) (fun _ => True) :=
      fun b => ⟨Wrote.refl _ _, fun j _ _ => by rw [hds], fun _ _ _ => rfl⟩
    exact mv_ret X h30 hQ Ceq (fun _ _ => trivial) hHi3 g7
  refine mvA X C0 0xc914 (.bCond .EQ 0x110#64) 0x100d918#64 R3 _ (by decide +kernel)
    (fun b => x_bcond _ _ _ (by rw [cond_eq, decide_eq_false hds]; rfl)) ?_
  -- sub x5, x1, x2; neg x6, x2, lsl #1; sub x8, x5, x0; cmp x8, x6
  obtain ⟨R6, hR6⟩ : ∃ R6 : Bool → RegFile, R6 = fun b =>
      (((R3 b).write 5#5 (s - BitVec.ofNat 64 n)).write 6#5
        (0#64 - BitVec.ofNat 64 n <<< (1 % 64))).write 8#5 (s - BitVec.ofNat 64 n - d) := ⟨_, rfl⟩
  refine mvA X C0 0xc918 (.addSubShift .W64 .SUB (.gpr 5#5) (.gpr 1#5) (.gpr 2#5) .LSL 0)
    0x100d91c#64 (fun b => (R3 b).write 5#5 (s - BitVec.ofNat 64 n)) _ (by decide +kernel)
    (fun b => by rw [x_subReg (by decide) (by decide) (by decide), g1 b, g2 b] <;> rfl) ?_
  refine mvA X C0 0xc91c (.addSubShift .W64 .SUB (.gpr 6#5) .xzr (.gpr 2#5) .LSL 1)
    0x100d920#64 (fun b => ((R3 b).write 5#5 (s - BitVec.ofNat 64 n)).write 6#5
      (0#64 - BitVec.ofNat 64 n <<< (1 % 64))) _ (by decide +kernel)
    (fun b => by rw [x_negShift (by decide) (by decide), rw_ne _ _ (by decide), g2 b] <;> rfl) ?_
  refine mvA X C0 0xc920 (.addSubShift .W64 .SUB (.gpr 8#5) (.gpr 5#5) (.gpr 0#5) .LSL 0)
    0x100d924#64 R6 _ (by decide +kernel)
    (fun b => by
      rw [x_subReg (by decide) (by decide) (by decide), rw_ne _ _ (by decide), rw_same,
        rw_ne _ _ (by decide), rw_ne _ _ (by decide), g0 b, hR6] <;> rfl) ?_
  have r6 : ∀ j : BitVec 5, (j == 5#5) = false → (j == 6#5) = false → (j == 8#5) = false →
      ∀ b, (R6 b).read j = (R3 b).read j := fun j a1 a2 a3 b => by
    rw [hR6]; simp only []; rw [rw_ne _ _ a3, rw_ne _ _ a2, rw_ne _ _ a1]
  have hHi6 : Hi E R6 := by
    rw [hR6]
    exact ((hHi3.write 5#5 _ (by decide)).write 6#5 _ (by decide)).write 8#5 _ (by decide)
  refine mvA X C0 0xc924 (.addSubShift .W64 .SUBS .xzr (.gpr 8#5) (.gpr 6#5) .LSL 0) 0x100d928#64
    R6 (fun _ => cmp64 (s - BitVec.ofNat 64 n - d) (0#64 - BitVec.ofNat 64 n <<< (1 % 64)))
    (by decide +kernel)
    (fun b => by
      rw [x_cmpReg (by decide) (by decide), hR6]; simp only []
      rw [rw_same, rw_ne _ _ (by decide), rw_same] <;> rfl) ?_
  by_cases hcp : (s - BitVec.ofNat 64 n - d).toNat ≤ (0#64 - BitVec.ofNat 64 n <<< (1 % 64)).toNat
  · -- the tail call of `memcpy`
    refine mvA X C0 0xc928 (.bCond .LS 0x44#64) 0x100d96c#64 R6 _ (by decide +kernel)
      (fun b => x_bcond _ _ _ (by rw [cond_ls, decide_eq_true hcp]; rfl)) ?_
    refine mvA X C0 0xc96c (.b 0xfffffffffffffd04#64) 0x100d670#64 R6 _ (by decide +kernel)
      (fun b => x_b _) ?_
    have dj := mm_disj d s n hn63 X.dn X.sn hcp
    have dn := X.dn
    have sn := X.sn
    have Y : CCtx E d s n := ⟨X.env, X.code, X.dn, X.sn, X.hn, fun i hi h => by
      have h' : d.toNat ≤ (s + BitVec.ofNat 64 i).toNat ∧
          (s + BitVec.ofNat 64 i).toNat < d.toNat + n := h
      rw [toNat_add_of _ _ (by omega)] at h'
      omega, X.rd, X.wr⟩
    exact cp_all Y h30 hQ R6 _ hHi6
      (fun b => by rw [r6 _ (by decide) (by decide) (by decide), g0 b])
      (fun b => by rw [r6 _ (by decide) (by decide) (by decide), g1 b])
      (fun b => by rw [r6 _ (by decide) (by decide) (by decide), g2 b])
  refine mvA X C0 0xc928 (.bCond .LS 0x44#64) 0x100d92c#64 R6 _ (by decide +kernel)
    (fun b => x_bcond _ _ _ (by rw [cond_ls, decide_eq_false hcp]; rfl)) ?_
  -- eor x1, x1, x0; cmp x0, x4; and x1, x1, #7
  obtain ⟨R8, hR8⟩ : ∃ R8 : Bool → RegFile, R8 = fun b =>
      ((R6 b).write 1#5 (s ^^^ d)).write 1#5 ((s ^^^ d) &&& 7#64) := ⟨_, rfl⟩
  refine mvA X C0 0xc92c (.logicalShift .W64 .EOR (.gpr 1#5) (.gpr 1#5) (.gpr 0#5) .LSL 0)
    0x100d930#64 (fun b => (R6 b).write 1#5 (s ^^^ d)) _ (by decide +kernel)
    (fun b => by
      rw [x_eor (by decide) (by decide) (by decide), r6 _ (by decide) (by decide) (by decide),
        r6 _ (by decide) (by decide) (by decide), g0 b, g1 b] <;> rfl) ?_
  refine mvA X C0 0xc930 (.addSubShift .W64 .SUBS .xzr (.gpr 0#5) (.gpr 4#5) .LSL 0) 0x100d934#64
    (fun b => (R6 b).write 1#5 (s ^^^ d)) (fun _ => cmp64 d s) (by decide +kernel)
    (fun b => by
      rw [x_cmpReg (by decide) (by decide), rw_ne _ _ (by decide), rw_ne _ _ (by decide),
        r6 _ (by decide) (by decide) (by decide), r6 _ (by decide) (by decide) (by decide), g0 b,
        g4 b] <;> rfl) ?_
  refine mvA X C0 0xc934 (.logicalImm .W64 .AND (.gpr 1#5) (.gpr 1#5) 7#64) 0x100d938#64
    R8 _ (by decide +kernel)
    (fun b => by rw [x_and (by decide) (by decide), rw_same, hR8] <;> rfl) ?_
  have r8 : ∀ j : BitVec 5, (j == 1#5) = false → (j == 5#5) = false → (j == 6#5) = false →
      (j == 8#5) = false → (j == 7#5) = false → (j == 4#5) = false → (j == 3#5) = false →
      ∀ b, (R8 b).read j = (R b).read j := fun j a1 a2 a3 a4 a5 a6 a7 b => by
    rw [hR8]; simp only []; rw [rw_ne _ _ a1, rw_ne _ _ a1, r6 _ a2 a3 a4, r3 _ a5 a6 a7]
  have hHi8 : Hi E R8 := by
    rw [hR8]; exact (hHi6.write 1#5 _ (by decide)).write 1#5 _ (by decide)
  have f7 : ∀ b, (R8 b).read 7#5 = d := fun b => by
    rw [hR8]; simp only []
    rw [rw_ne _ _ (by decide), rw_ne _ _ (by decide), r6 _ (by decide) (by decide) (by decide),
      g7 b]
  have f4 : ∀ b, (R8 b).read 4#5 = s := fun b => by
    rw [hR8]; simp only []
    rw [rw_ne _ _ (by decide), rw_ne _ _ (by decide), r6 _ (by decide) (by decide) (by decide),
      g4 b]
  have f3 : ∀ b, (R8 b).read 3#5 = BitVec.ofNat 64 n := fun b => by
    rw [hR8]; simp only []
    rw [rw_ne _ _ (by decide), rw_ne _ _ (by decide), r6 _ (by decide) (by decide) (by decide),
      g3 b]
  have f1 : ∀ b, (R8 b).read 1#5 = (s ^^^ d) &&& 7#64 := fun b => by
    rw [hR8]; simp only []; rw [rw_same]
  have f5 : ∀ b, (R8 b).read 5#5 = s - BitVec.ofNat 64 n := fun b => by
    rw [hR8]; simp only []
    rw [rw_ne _ _ (by decide), rw_ne _ _ (by decide), hR6]; simp only []
    rw [rw_ne _ _ (by decide), rw_ne _ _ (by decide), rw_same]
  have f2 : ∀ b, (R8 b).read 2#5 = BitVec.ofNat 64 n := fun b => by
    rw [r8 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      h2 b]
  by_cases hsd : s.toNat ≤ d.toNat
  · -- backward
    have hbw : s.toNat < d.toNat := by
      rcases Nat.lt_or_ge s.toNat d.toNat with h | h
      · exact h
      · exact absurd (BitVec.eq_of_toNat_eq (by omega)) hds
    refine mvA X C0 0xc938 (.bCond .CS 0x88#64) 0x100d9c0#64 R8 _ (by decide +kernel)
      (fun b => x_bcond _ _ _ (by rw [cond_cs, decide_eq_true hsd]; rfl)) ?_
    have B : BwB E d s n n R8 (fun b => (E b).mem) :=
      ⟨hHi8, f3, f4, f7, C0.mono (fun j hj h => by omega) (fun j hj h => trivial)⟩
    by_cases hz : (s ^^^ d) &&& 7#64 = 0#64
    · refine mvA X C0 0xc9c0 (.cbz .W64 false (.gpr 1#5) 0x18#64) 0x100d9d8#64 R8 _
        (by decide +kernel) (fun b => x_cbz64 (by decide) _ _ _ (by rw [f1 b, hz]; rfl)) ?_
      exact bw_align X h30 hQ hbw n (Nat.le_refl _) R8 _ _ B
    refine mvA X C0 0xc9c0 (.cbz .W64 false (.gpr 1#5) 0x18#64) 0x100d9c4#64 R8 _
      (by decide +kernel)
      (fun b => x_cbz64 (by decide) _ _ _ (by
        rw [f1 b, show (((s ^^^ d) &&& 7#64) == 0#64) = false by simpa using hz]; rfl)) ?_
    exact bw_bytes X h30 hQ hbw n (Nat.le_refl _) R8 _ _ B
  -- forward
  have hfw : d.toNat < s.toNat := by omega
  refine mvA X C0 0xc938 (.bCond .CS 0x88#64) 0x100d93c#64 R8 _ (by decide +kernel)
    (fun b => x_bcond _ _ _ (by rw [cond_cs, decide_eq_false hsd]; rfl)) ?_
  have C0' : Mvs E (fun b => (E b).mem) d s n (fun j => j < 0) (fun j => 0 ≤ j) :=
    C0.mono (fun j hj h => by omega) (fun j hj h => trivial)
  have a0 : ∀ x : BitVec 64, x = x + BitVec.ofNat 64 0 := fun x => by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  by_cases hz : (s ^^^ d) &&& 7#64 = 0#64
  · refine mvA X C0 0xc93c (.cbz .W64 true (.gpr 1#5) 0x64#64) 0x100d940#64 R8 _
      (by decide +kernel) (fun b => x_cbz64 (by decide) _ _ _ (by rw [f1 b, hz]; rfl)) ?_
    obtain ⟨R11, hR11⟩ : ∃ R11 : Bool → RegFile, R11 = fun b =>
        (((R8 b).write 2#5 (s + BitVec.ofNat 64 n)).write 3#5 (s + BitVec.ofNat 64 n)).write 1#5 d :=
      ⟨_, rfl⟩
    refine mvA X C0 0xc940 (.addSubShift .W64 .ADD (.gpr 2#5) (.gpr 5#5) (.gpr 2#5) .LSL 1)
      0x100d944#64 (fun b => (R8 b).write 2#5 (s + BitVec.ofNat 64 n)) _ (by decide +kernel)
      (fun b => by rw [x_addShift (by decide) (by decide) (by decide), f5 b, f2 b, mm_addsh] <;> rfl)
      ?_
    refine mvA X C0 0xc944 (.addSubShift .W64 .ADD (.gpr 3#5) (.gpr 4#5) (.gpr 3#5) .LSL 0)
      0x100d948#64 (fun b => ((R8 b).write 2#5 (s + BitVec.ofNat 64 n)).write 3#5
        (s + BitVec.ofNat 64 n)) _ (by decide +kernel)
      (fun b => by
        rw [x_addReg (by decide) (by decide) (by decide), rw_ne _ _ (by decide),
          rw_ne _ _ (by decide), f4 b, f3 b] <;> rfl) ?_
    refine mvA X C0 0xc948 (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 0#5) .LSL 0)
      0x100d94c#64 R11 _ (by decide +kernel)
      (fun b => by
        rw [x_mov (by decide) (by decide), rw_ne _ _ (by decide), rw_ne _ _ (by decide),
          r8 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          h0 b, hR11] <;> rfl) ?_
    refine fw_align X h30 hQ hfw (n - 0) 0 rfl (Nat.zero_le _) R11 _ _
      ⟨?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b => ?_, C0'⟩
    · rw [hR11]
      exact ((hHi8.write 2#5 _ (by decide)).write 3#5 _ (by decide)).write 1#5 _ (by decide)
    · rw [hR11]; simp only []; rw [rw_same]; exact a0 d
    · rw [hR11]; simp only []; rw [rw_ne _ _ (by decide), rw_ne _ _ (by decide), rw_same]
    · rw [hR11]; simp only []; rw [rw_ne _ _ (by decide), rw_same]
    · rw [hR11]; simp only []
      rw [rw_ne _ _ (by decide), rw_ne _ _ (by decide), rw_ne _ _ (by decide), f4 b]; exact a0 s
    · rw [hR11]; simp only []
      rw [rw_ne _ _ (by decide), rw_ne _ _ (by decide), rw_ne _ _ (by decide), f7 b]
  refine mvA X C0 0xc93c (.cbz .W64 true (.gpr 1#5) 0x64#64) 0x100d9a0#64 R8 _
    (by decide +kernel)
    (fun b => x_cbz64 (by decide) _ _ _ (by
      rw [f1 b, show (((s ^^^ d) &&& 7#64) == 0#64) = false by simpa using hz]; rfl)) ?_
  refine mvA X C0 0xc9a0 (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 0#5) .LSL 0) 0x100d9a4#64
    (fun b => (R8 b).write 2#5 d) _ (by decide +kernel)
    (fun b => by
      rw [x_mov (by decide) (by decide),
        r8 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        h0 b] <;> rfl) ?_
  refine fw_bytes0 X h30 hQ hfw 0 n (Nat.zero_add _) _ _ _ (hHi8.write 2#5 _ (by decide))
    (fun b => by rw [rw_same]; exact a0 d) (fun b => by rw [rw_ne _ _ (by decide), f3 b])
    (fun b => by rw [rw_ne _ _ (by decide), f4 b]; exact a0 s)
    (fun b => by rw [rw_ne _ _ (by decide), f7 b]) C0'

/-- The `memmove` field of `ChachaPolyCt.MemOk`. -/
theorem memmoveOk (k : State → State) :
    PlainCall (kernelProgram k) memmoveAddr copyShape (fun p _ => p.arg.n ≤ 2 ^ 63) copySecOut
      (fun p s₀ s => s.regs.read 0 = p.arg.dst ∧
        readBytes s.mem p.arg.dst p.arg.n = readBytes s₀.mem p.arg.src p.arg.n) := by
  refine copy_wrap k memmoveAddr _ memmove_lo (fun p s₀ E hpre _ ce hpc h30 => ?_)
  refine Eq.subst (motive := fun S => Reach k E S _) (entry_eq 0x100d904#64 hpc).symm ?_
  exact mm_main ce hpre h30 (fun T h => h) _ _ (fun _ _ _ => rfl) ce.x0 ce.x1 ce.x2

end Q783
end

section
/-!
# q772 Poly1305: symbolic execution in a canonical state form
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

/-- The parts of the machine state the Poly1305 code changes (besides the program counter). -/
structure Vw where
  r : BitVec 5 → BitVec 64
  sp : BitVec 64
  ps : PState
  m : Memory
  v : BitVec 5 → BitVec 128

def mk (E : State) (V : Vw) (pc : BitVec 64) : State :=
  { E with regs := ⟨V.r⟩, sp := V.sp, pc := pc, pstate := V.ps, mem := V.m, vregs := ⟨V.v⟩ }

def setR (V : Vw) (d : BitVec 5) (x : BitVec 64) : Vw :=
  ⟨fun i => if i = d then x else V.r i, V.sp, V.ps, V.m, V.v⟩
def setM (V : Vw) (m : Memory) : Vw := ⟨V.r, V.sp, V.ps, m, V.v⟩
def setVr (V : Vw) (d : BitVec 5) (x : BitVec 128) : Vw :=
  ⟨V.r, V.sp, V.ps, V.m, fun i => if i = d then x else V.v i⟩

def ofState (s : State) : Vw := ⟨s.regs.regs, s.sp, s.pstate, s.mem, s.vregs.regs⟩

def set (r : BitVec 5 → BitVec 64) (d : BitVec 5) (x : BitVec 64) : BitVec 5 → BitVec 64 :=
  fun i => if i = d then x else r i

theorem set_same (r : BitVec 5 → BitVec 64) (d : BitVec 5) (x : BitVec 64) : set r d x d = x := by
  simp [set]

theorem set_ne (r : BitVec 5 → BitVec 64) {d i : BitVec 5} (x : BitVec 64) (h : i ≠ d) :
    set r d x i = r i := by simp [set, h]

/-- The facts about the fixed part of the two states that every step needs. -/
structure Run (E : Bool → State) (s₀ : Bool → State) : Prop where
  status : ∀ b, (E b).status = .Running
  dit : ∀ b, (E b).dit = true

theorem good_mk {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw} (hc : ∀ b, Code (V b).m)
    (pc : BitVec 64) : Good (fun b => mk (E b) (V b) pc) :=
  fun b => ⟨hc b, hR.status b, hR.dit b⟩

theorem kstep {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw} (W : Bool → Vw)
    (pcv pc' : BitVec 64) (o : Nat) (i : Instr) (eff : List Effect)
    (hdec : decode (word o) = some i) (hc : ∀ b, Code (V b).m)
    (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hx : ∀ b, execInstPure i (mk (E b) (V b) pcv) = mk (E b) (W b) pc')
    (he : ∀ b, instEffects (mk (E b) (V b) pcv) (mk (E b) (W b) pc') i = eff)
    (hcl : Clean eff)
    (h : Reach k s₀ (fun b => mk (E b) (W b) pc') Q)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o)) (h4 : o % 4 = 0)
    (hi : i ≠ .system false 0#16)
    (hspf : ∀ b, (V b).sp.toNat ≤ (s₀ b).sp.toNat → (W b).sp.toNat ≤ (s₀ b).sp.toNat := by
      intro b h; first | exact h | (subst_vars; exact h)) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q :=
  step (S := fun b => mk (E b) (V b) pcv) pcv o i eff (fun b _ => mk (E b) (W b) pc') hdec ha ho
    h4 hi (good_mk hR hc pcv) (fun _ => rfl) hra hx he hcl h hspf

/-- An instruction without effects of its own (registers, flags, control flow). -/
theorem kpure {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw} (W : Bool → Vw)
    (pcv pc' : BitVec 64) (o : Nat) (i : Instr)
    (hdec : decode (word o) = some i) (hc : ∀ b, Code (V b).m)
    (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hx : ∀ b, execInstPure i (mk (E b) (V b) pcv) = mk (E b) (W b) pc')
    (h : Reach k s₀ (fun b => mk (E b) (W b) pc') Q)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide)
    (hi : i ≠ .system false 0#16 := by decide)
    (hcov : isDitCovered i = true := by rfl)
    (hbase : ∀ s s' : State, instEffectsBase s s' i = [] := by intros; rfl)
    (hspf : ∀ b, (V b).sp.toNat ≤ (s₀ b).sp.toNat → (W b).sp.toNat ≤ (s₀ b).sp.toNat := by
      intro b h; first | exact h | (subst_vars; exact h)) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  refine kstep hR W pcv pc' o i [] hdec hc hra hx (fun b => ?_) clean_nil h ha ho h4 hi hspf
  unfold instEffects
  rw [show (mk (E b) (V b) pcv).dit = true from hR.dit b, hcov]
  exact hbase _ _

/-! ## Register instructions

Each is stated as a new value of one register. -/

def lo32 (x : BitVec 64) : BitVec 32 := x.truncate 32
def zx (x : BitVec 32) : BitVec 64 := x.zeroExtend 64

theorem lo32_zx (x : BitVec 32) : lo32 (zx x) = x := by
  unfold lo32 zx
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
  have := x.isLt
  omega

theorem toNat_lo32 (x : BitVec 64) : (lo32 x).toNat = x.toNat % 2 ^ 32 := by
  unfold lo32
  rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]

theorem addc64 (a b : BitVec 64) : (AddWithCarry64 a b false).1 = a + b := by
  unfold AddWithCarry64
  apply BitVec.eq_of_toNat_eq
  simp only [Bool.false_eq_true, if_false, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.toNat_ofNat]
  have := a.isLt; have := b.isLt
  omega

theorem subc64 (a b : BitVec 64) : (AddWithCarry64 a (~~~b) true).1 = a - b := by
  unfold AddWithCarry64
  apply BitVec.eq_of_toNat_eq
  simp only [if_true, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_not, BitVec.toNat_sub]
  have := a.isLt; have := b.isLt
  omega

section
variable (E : State) (V : Vw) (pc pc' : BitVec 64) (d n m : BitVec 5)

theorem r32 (h : (n == 31#5) = false) :
    (mk E V pc).readReg .W32 (.gpr n) = zx (lo32 (V.r n)) := by
  simp only [CpuState.readReg, CpuState.readReg32, CpuState.readReg64, h, Bool.false_eq_true,
    if_false]
  rfl

theorem r64 (h : (n == 31#5) = false) : (mk E V pc).readReg .W64 (.gpr n) = V.r n := by
  simp only [CpuState.readReg, CpuState.readReg64, h, Bool.false_eq_true, if_false]
  rfl

theorem w32 (x : BitVec 64) (h : (d == 31#5) = false) (hpc : pc' = pc + 4#64) :
    ((mk E V pc).writeReg .W32 (.gpr d) x).advancePC
      = mk E (setR V d (zx (lo32 x))) pc' := by
  subst hpc
  simp only [CpuState.writeReg, CpuState.writeReg64, h, Bool.false_eq_true, if_false]
  rfl

theorem w64 (x : BitVec 64) (h : (d == 31#5) = false) (hpc : pc' = pc + 4#64) :
    ((mk E V pc).writeReg .W64 (.gpr d) x).advancePC = mk E (setR V d x) pc' := by
  subst hpc
  simp only [CpuState.writeReg, CpuState.writeReg64, h, Bool.false_eq_true, if_false]
  rfl

variable (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) (hm : (m == 31#5) = false)
  (hpc : pc' = pc + 4#64)
include hd hn hpc

theorem ex_andi32 (mask : BitVec 64) :
    execInstPure (.logicalImm .W32 .AND (.gpr d) (.gpr n) mask) (mk E V pc)
      = mk E (setR V d (zx (lo32 (V.r n) &&& lo32 mask))) pc' := by
  simp only [execInstPure, execLogicalImm, r32 E V pc n hn, evalLogical, Bool.false_eq_true, if_false]
  rw [w32 E V pc pc' d _ hd hpc]
  refine congrArg (fun x => mk E (setR V d (zx x)) pc') ?_
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [lo32, zx, hi, BitVec.getLsbD_setWidth]

theorem ex_andi64 (mask : BitVec 64) :
    execInstPure (.logicalImm .W64 .AND (.gpr d) (.gpr n) mask) (mk E V pc)
      = mk E (setR V d (V.r n &&& mask)) pc' := by
  simp only [execInstPure, execLogicalImm, r64 E V pc n hn, evalLogical, Bool.false_eq_true, if_false]
  exact w64 E V pc pc' d _ hd hpc

theorem ex_addi64 (imm : BitVec 12) :
    execInstPure (.addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false) (mk E V pc)
      = mk E (setR V d (V.r n + imm.zeroExtend 64)) pc' := by
  simp only [execInstPure, execAddSubImm, r64 E V pc n hn, evalAddSub, Bool.false_eq_true,
    if_false, addc64]
  exact w64 E V pc pc' d _ hd hpc

theorem ex_subi64 (imm : BitVec 12) :
    execInstPure (.addSubImm .W64 .SUB (.gpr d) (.gpr n) imm false) (mk E V pc)
      = mk E (setR V d (V.r n - imm.zeroExtend 64)) pc' := by
  simp only [execInstPure, execAddSubImm, r64 E V pc n hn, evalAddSub, Bool.false_eq_true,
    if_false, if_true, subc64]
  exact w64 E V pc pc' d _ hd hpc

include hm

theorem ex_add64 :
    execInstPure (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr m) .LSL 0) (mk E V pc)
      = mk E (setR V d (V.r n + V.r m)) pc' := by
  have s : shiftVal .W64 (V.r m) .LSL 0 = V.r m := by
    show V.r m <<< (0 % 64) = V.r m
    simp
  simp only [execInstPure, execAddSubShift, r64 E V pc n hn, r64 E V pc m hm, s, evalAddSub,
    Bool.false_eq_true, if_false, addc64]
  exact w64 E V pc pc' d _ hd hpc

omit hn

end

/-! ## Memory instructions with a general-purpose base register (not `sp`) -/

theorem kstr {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw}
    (pcv pc' : BitVec 64) (o : Nat) (sz : MemWidth) (rt : Reg) (n : BitVec 5) (off ea : BitVec 64)
    (addr : AddrMode) (haddr : addr = .Offset (.gpr n) off ∨ addr = .UnscaledOffset (.gpr n) off)
    (v : Bool → BitVec 64) (m' : Bool → Memory)
    (hdec : decode (word o) = some (.str sz rt addr)) (hc : ∀ b, Code (V b).m)
    (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30) (hn : (n == 31#5) = false)
    (hea : ∀ b, (V b).r n + off = ea)
    (hv : ∀ b, (mk (E b) (V b) pcv).readReg64 rt = v b)
    (hw : ∀ b, RwN (V b).m ea sz.bytes)
    (hm : ∀ b, m' b = (V b).m.writeSized sz ea (v b))
    (h : Reach k s₀ (fun b => mk (E b) (setM (V b) (m' b)) pc') Q)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (hpc : pc' = pcv + 4#64 := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  have hev : ∀ b, evalAddrMode (mk (E b) (V b) pcv) addr = (ea, none) := by
    intro b
    have hr : (mk (E b) (V b) pcv).readReg64 (.gpr n) = (V b).r n := r64 _ _ _ n hn
    rcases haddr with rfl | rfl <;> simp only [evalAddrMode, hr, hea b]
  have hal : ∀ b, checkAddrSPAligned (mk (E b) (V b) pcv) addr = true := by
    intro b; rcases haddr with rfl | rfl <;> rfl
  have hcw : ∀ b, (mk (E b) (V b) pcv).mem.canWrite ea sz.bytes = true :=
    fun b => canWrite_rw (hw b)
  refine kstep hR _ pcv pc' o _ [.memWrite ea sz.bytes] hdec hc hra (fun b => ?_) (fun b => ?_)
    (clean_write _ _) h ha ho h4 (by simp)
  · simp only [execInstPure, execStr, hal b, hev b, hcw b, Bool.not_true, Bool.false_eq_true,
      if_false, hv b, hm b, hpc]
    rfl
  · simp only [instEffects, show (mk (E b) (V b) pcv).dit = true from hR.dit b, isDitCovered,
      Bool.and_true, if_true, instEffectsBase, hal b, hev b, hcw b, Bool.not_true,
      Bool.false_eq_true, if_false]

@[simp] theorem setR_r (V : Vw) (d x) : (setR V d x).r = set V.r d x := rfl
@[simp] theorem setR_m (V : Vw) (d x) : (setR V d x).m = V.m := rfl
@[simp] theorem setR_v (V : Vw) (d x) : (setR V d x).v = V.v := rfl
@[simp] theorem setR_sp (V : Vw) (d x) : (setR V d x).sp = V.sp := rfl
@[simp] theorem setM_r (V : Vw) (m) : (setM V m).r = V.r := rfl
@[simp] theorem setM_m (V : Vw) (m) : (setM V m).m = m := rfl
@[simp] theorem setM_v (V : Vw) (m) : (setM V m).v = V.v := rfl
@[simp] theorem setM_sp (V : Vw) (m) : (setM V m).sp = V.sp := rfl
@[simp] theorem setVr_r (V : Vw) (d x) : (setVr V d x).r = V.r := rfl
@[simp] theorem setVr_m (V : Vw) (d x) : (setVr V d x).m = V.m := rfl

end Q772.Poly
end

section
/-!
# q772 Poly1305: straight-line runs of register instructions

`sem i V` is what the semantics itself does to the registers, `sp` and flags for a register
instruction `i`; `kblk` runs a whole list of them in one step.
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

end Q772.Poly
end

section
/-!
# q772 Poly1305: the closing step shared by the three contracts
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

end Q772.Poly
end

section
/-!
# q772 Poly1305: the representation predicate

The layout of BoringSSL's `poly1305_state_st` at the first 64-byte-aligned address of the 512-byte
buffer: limbs `r` (bytes 0–19), `s = 5r` (20–35), `h` (36–55), `buf` (56–71), `buf_used` (72–79)
and the last 16 key bytes (80–95). (The same predicate as the earlier `Poly1305BoringsslV2.Rep`.)
-/

open Arm64 ChachaPolyCt Poly1305Boringssl

namespace Q772.Poly

/-! ## Slices of memory -/

end Q772.Poly
end

section
/-!
# q772 Poly1305: reads over writes at offsets from one base, and word values
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

section
variable (m : Memory) (B : BitVec 64) (j o : Nat)

end

/-! ## Word values -/

end Q772.Poly
end

section
/-! # q772 Poly1305: the multiply-and-reduce arithmetic (copied from `Poly1305BoringsslV2.Arith`) -/

namespace Q772.Poly

open Poly1305Boringssl

section
variable (a0 a1 a2 a3 a4 r0 r1 r2 r3 r4 s1 s2 s3 s4 : Nat)

end

end Q772.Poly
end

section
/-!
# q772 Poly1305: the multiply-and-reduce segment `0x1006410 … 0x10064d4` of `poly1305_update`
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

/-! ## Register values -/

/-! ## Loads -/

/-! ## The segment -/

end Q772.Poly
end

section
/-! # q772 Poly1305: the five masked limbs of `init` are the clamped `r` (copied from q679) -/

namespace Q772.Poly

open Poly1305Boringssl

end Q772.Poly
end

section
/-!
# q772: `CRYPTO_poly1305_init` meets its contract with the representation `Q772.Poly.Rep`
-/

open Arm64 ChachaPolyCt Poly1305Boringssl

set_option maxRecDepth 100000

namespace Q772.Poly

theorem ex_ret (E : State) (V : Vw) (pc : BitVec 64) (n : BitVec 5) (h : (n == 31#5) = false) :
    execInstPure (.ret (.gpr n)) (mk E V pc) = mk E V (V.r n) := by
  exact congrArg (mk E V) (r64 E V pc n h)

end Q772.Poly
end

section
/-!
# q772 Poly1305: the full-block loop `0x10063bc … 0x10064d4` of `poly1305_update`
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

/-! ## Limb arithmetic -/

/-! ## Instructions -/

/-! ## Memory -/

/-! ## The loop -/

end Q772.Poly
end

section
/-!
# q772 Poly1305: a call of the internal `poly1305_update` (`0x1006390`) on whole blocks
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

def setSp (V : Vw) (x : BitVec 64) : Vw := ⟨V.r, x, V.ps, V.m, V.v⟩

@[simp] theorem setSp_r (V : Vw) (x : BitVec 64) : (setSp V x).r = V.r := rfl
@[simp] theorem setSp_sp (V : Vw) (x : BitVec 64) : (setSp V x).sp = x := rfl
@[simp] theorem setSp_m (V : Vw) (x : BitVec 64) : (setSp V x).m = V.m := rfl
@[simp] theorem setSp_v (V : Vw) (x : BitVec 64) : (setSp V x).v = V.v := rfl

theorem ex_cbz (E : State) (V : Vw) (pc off : BitVec 64) (n : BitVec 5) (h : (n == 31#5) = false)
    (z : V.r n = 0#64) :
    execInstPure (.cbz .W64 false (.gpr n) off) (mk E V pc) = mk E V (pc + off) := by
  have e : (mk E V pc).readReg .W64 (.gpr n) = 0#64 := (r64 E V pc n h).trans z
  simp only [execInstPure, e, Bool.false_eq_true, if_false]
  rfl

end Q772.Poly
end

section
/-!
# q772 Poly1305: more step lemmas (byte loads and stores, `ldr x`, pre/post-indexed pairs, `bl`)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

end Q772.Poly
end

section
/-!
# q772 Poly1305: the two byte-copy loops of `CRYPTO_poly1305_update`
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

def setPs (V : Vw) (x : PState) : Vw := ⟨V.r, V.sp, x, V.m, V.v⟩

@[simp] theorem setPs_r (V : Vw) (x : PState) : (setPs V x).r = V.r := rfl
@[simp] theorem setPs_sp (V : Vw) (x : PState) : (setPs V x).sp = V.sp := rfl
@[simp] theorem setPs_m (V : Vw) (x : PState) : (setPs V x).m = V.m := rfl
@[simp] theorem setPs_v (V : Vw) (x : PState) : (setPs V x).v = V.v := rfl
@[simp] theorem setPs_ps (V : Vw) (x : PState) : (setPs V x).ps = x := rfl

/-- The flags of `cmp a, b`. -/
def cmpf (a b : BitVec 64) : PState := (AddWithCarry64 a (~~~b) true).2

theorem sub_res (a b : BitVec 64) : (AddWithCarry64 a (~~~b) true).1 = a - b := subc64 a b

theorem ex_subsi (E : State) (V : Vw) (pc : BitVec 64) (d n : BitVec 5) (imm : BitVec 12)
    (hd : (d == 31#5) = false) (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .SUBS (.gpr d) (.gpr n) imm false) (mk E V pc)
      = mk E (setPs (setR V d (V.r n - imm.zeroExtend 64)) (cmpf (V.r n) (imm.zeroExtend 64)))
        (pc + 4#64) := by
  simp only [execInstPure, execAddSubImm, r64 E V pc n hn, evalAddSub, Bool.false_eq_true,
    if_false, if_true, CpuState.writeReg, CpuState.writeReg64, hd, sub_res]
  rfl

theorem ex_cmpi (E : State) (V : Vw) (pc : BitVec 64) (n : BitVec 5) (imm : BitVec 12)
    (hn : (n == 31#5) = false) :
    execInstPure (.addSubImm .W64 .SUBS .xzr (.gpr n) imm false) (mk E V pc)
      = mk E (setPs V (cmpf (V.r n) (imm.zeroExtend 64))) (pc + 4#64) := by
  simp only [execInstPure, execAddSubImm, r64 E V pc n hn, evalAddSub, Bool.false_eq_true,
    if_false, if_true]
  rfl

theorem ex_bcond (E : State) (V : Vw) (pc off tgt : BitVec 64) (c : CondCode) (h : Bool)
    (hc : ConditionHolds c V.ps = h) (ht : tgt = if h then pc + off else pc + 4#64) :
    execInstPure (.bCond c off) (mk E V pc) = mk E V tgt := by
  have hc' : ConditionHolds c (mk E V pc).pstate = h := hc
  cases h
  · simp only [execInstPure, hc', Bool.false_eq_true, if_false] at ht ⊢; rw [ht]; rfl
  · simp only [execInstPure, hc', if_true] at ht ⊢; rw [ht]; rfl

/-! ## Copies into the buffer -/

section
variable {m0 m : Memory} {B src : BitVec 64} {u c i : Nat}

end

/-! ## Loop 2: `ldrb w10, [x20, x8]; strb w10, [x9, x8]` -/

/-! ## Loop 1: through `x10`, with `buf_used` reloaded each time -/

end Q772.Poly
end

section
/-!
# q772 Poly1305: `memset(D, 0, L)` for `1 ≤ L ≤ 14`
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem ex_cbz_no (E : State) (V : Vw) (pc off : BitVec 64) (n : BitVec 5) (h : (n == 31#5) = false)
    (z : V.r n ≠ 0#64) :
    execInstPure (.cbz .W64 false (.gpr n) off) (mk E V pc) = mk E V (pc + 4#64) := by
  have e : (mk E V pc).readReg .W64 (.gpr n) = V.r n := r64 E V pc n h
  simp only [execInstPure, e]
  have : (V.r n == 0#64) = false := by simpa using z
  simp only [this, Bool.false_eq_true, if_false]
  rfl

end Q772.Poly
end

section
open Arm64 ChachaPolyCt Q772 Q772.Poly

namespace Q783

def rep64 (c : BitVec 8) : BitVec 64 := c ++ c ++ c ++ c ++ c ++ c ++ c ++ c
def q16 (c : BitVec 8) : BitVec 128 := rep64 c ++ rep64 c

theorem dup_val_fin : ∀ c : Fin 256,
    mapSimdLanes true 8 0#128 (fun _ => (BitVec.ofNat 8 c.val).zeroExtend 128) = q16 (BitVec.ofNat 8 c.val) := by
  decide +kernel

theorem dup_val (c : BitVec 8) :
    mapSimdLanes true 8 0#128 (fun _ => c.zeroExtend 128) = q16 c := by
  have := dup_val_fin ⟨c.toNat, c.isLt⟩
  simpa using this

theorem mask8 (x : BitVec 64) :
    x.zeroExtend 128 &&& ((1#128 <<< 8) - 1#128) = (x.setWidth 8).zeroExtend 128 := by
  have e : ((1#128 <<< 8) - 1#128 : BitVec 128) = 255#128 := by decide
  rw [e]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have := x.isLt
  rw [Nat.mod_eq_of_lt (show x.toNat < 2 ^ 128 by omega)]
  show x.toNat &&& (2 ^ 8 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem ex_dupG (E : State) (V : Vw) (pc : BitVec 64) :
    execInstPure (.simdInsDup true false 0x01#5 0x1#4 0x01#5 0x00#5) (mk E V pc)
      = mk E (setVr V 0#5 (q16 ((V.r 1#5).setWidth 8))) (pc + 4#64) := by
  have r : (mk E V pc).readReg64 (Reg.fromZRBits 0x01#5) = V.r 1#5 := by
    show (mk E V pc).readReg .W64 (.gpr 1#5) = _
    exact r64 E V pc 1#5 (by decide)
  simp (config := { decide := true }) only [execInstPure, r, if_false, if_true]
  rw [mask8, dup_val]
  rfl

theorem q16_lo (c : BitVec 8) : getSimdLane (q16 c) 64 0 = (rep64 c).zeroExtend 128 := by
  have : ∀ c : Fin 256, getSimdLane (q16 (BitVec.ofNat 8 c.val)) 64 0
      = (rep64 (BitVec.ofNat 8 c.val)).zeroExtend 128 := by decide +kernel
  simpa using this ⟨c.toNat, c.isLt⟩

theorem ex_umovG (E : State) (V : Vw) (pc : BitVec 64) (c : BitVec 8) (h : V.v 0#5 = q16 c) :
    execInstPure (.simdInsDup true false 0x08#5 0x7#4 0x00#5 0x01#5) (mk E V pc)
      = mk E (setR V 1#5 (rep64 c)) (pc + 4#64) := by
  have r : (mk E V pc).readVReg128 0x00#5 = q16 c := h
  simp (config := { decide := true }) only [execInstPure, r, if_false, if_true]
  rw [show (8#5 : BitVec 5).toNat >>> 4 = 0 from rfl, q16_lo]
  have : ((rep64 c).zeroExtend 128).truncate 64 = rep64 c := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [this]
  rfl

end Q783

namespace Q783

theorem rep64_byte : ∀ c : Fin 256, ∀ i : Fin 8,
    (rep64 (BitVec.ofNat 8 c.val)).extractLsb' (8 * i.val) 8 = BitVec.ofNat 8 c.val := by
  decide +kernel

theorem rep64_b (c : BitVec 8) (i : Nat) (hi : i < 8) : (rep64 c).extractLsb' (8 * i) 8 = c := by
  simpa using rep64_byte ⟨c.toNat, c.isLt⟩ ⟨i, hi⟩

theorem rep32_byte : ∀ c : Fin 256, ∀ i : Fin 4,
    ((rep64 (BitVec.ofNat 8 c.val)).truncate 32).extractLsb' (8 * i.val) 8 = BitVec.ofNat 8 c.val := by
  decide +kernel

theorem rep32_b (c : BitVec 8) (i : Nat) (hi : i < 4) :
    ((rep64 c).truncate 32).extractLsb' (8 * i) 8 = c := by
  simpa using rep32_byte ⟨c.toNat, c.isLt⟩ ⟨i, hi⟩

theorem rep16_byte : ∀ c : Fin 256,
    ((rep64 (BitVec.ofNat 8 c.val)).truncate 16).extractLsb' 0 8 = BitVec.ofNat 8 c.val ∧
    ((rep64 (BitVec.ofNat 8 c.val)).truncate 16).extractLsb' 8 8 = BitVec.ofNat 8 c.val ∧
    (rep64 (BitVec.ofNat 8 c.val)).truncate 8 = BitVec.ofNat 8 c.val := by
  decide +kernel

theorem rep16_b (c : BitVec 8) :
    ((rep64 c).truncate 16).extractLsb' 0 8 = c ∧ ((rep64 c).truncate 16).extractLsb' 8 8 = c ∧
    (rep64 c).truncate 8 = c := by
  simpa using rep16_byte ⟨c.toNat, c.isLt⟩

theorem q16_halves : ∀ c : Fin 256,
    (q16 (BitVec.ofNat 8 c.val)).extractLsb' 0 64 = rep64 (BitVec.ofNat 8 c.val) ∧
    (q16 (BitVec.ofNat 8 c.val)).extractLsb' 64 64 = rep64 (BitVec.ofNat 8 c.val) := by
  decide +kernel

theorem q16_h (c : BitVec 8) :
    (q16 c).extractLsb' 0 64 = rep64 c ∧ (q16 c).extractLsb' 64 64 = rep64 c := by
  simpa using q16_halves ⟨c.toNat, c.isLt⟩

/-- `M` is `M0` with bytes of the buffer `(d, n)` overwritten, those at the offsets `C` with `c`. -/
structure Fill (M0 M : Memory) (d : BitVec 64) (n : Nat) (c : BitVec 8) (C : Nat → Prop) : Prop where
  w : Wrote (InBuf (d, n)) M0 M
  f : ∀ j, j < n → C j → M.read8 (d + BitVec.ofNat 64 j) = c

/-- The buffer. -/
structure Buf' (M0 : Memory) (d : BitVec 64) (n : Nat) : Prop where
  dn : d.toNat + n ≤ 2 ^ 64
  hn : n < 2 ^ 64
  rw : RwN M0 d n

variable {M0 M : Memory} {d : BitVec 64} {n : Nat} {c : BitVec 8} {C : Nat → Prop}

theorem Fill.init (M0 : Memory) (d : BitVec 64) (n : Nat) (c : BitVec 8) :
    Fill M0 M0 d n c (fun _ => False) :=
  ⟨Wrote.refl _ _, fun _ _ h => h.elim⟩

theorem Fill.mono (h : Fill M0 M d n c C) {C' : Nat → Prop} (hc : ∀ j, j < n → C' j → C j) :
    Fill M0 M d n c C' :=
  ⟨h.w, fun j hj h' => h.f j hj (hc j hj h')⟩

theorem Fill.rwN (B : Buf' M0 d n) (h : Fill M0 M d n c C) (o k : Nat) (hk : o + k ≤ n) :
    RwN M (d + BitVec.ofNat 64 o) k :=
  h.w.rwN (rwN_sub B.rw o k hk)

theorem Fill.code (B : Buf' M0 d n) (hc : Code M0) (h : Fill M0 M d n c C) : Code M := by
  refine code_of_wrote hc (fun a ha => ?_) h.w
  obtain ⟨j, hj, rfl⟩ := inbuf_iff ha
  have := B.rw j hj
  simpa using this

theorem Fill.w8 (B : Buf' M0 d n) (h : Fill M0 M d n c C) (o : Nat) (ho : o < n) (a : BitVec 64)
    (ha : a = d + BitVec.ofNat 64 o) :
    Fill M0 (M.write8 a c) d n c (fun j => C j ∨ j = o) := by
  subst ha
  have hn := B.hn
  have dn := B.dn
  refine ⟨h.w.trans (Wrote.w8 _ (inbuf_off B.dn ho) (h.w.isRw (B.rw o ho))), fun j hj hc => ?_⟩
  rw [read8_write8]
  split
  · rfl
  · rename_i e
    refine h.f j hj (hc.resolve_right (fun c => e ?_))
    rw [c]

theorem Fill.w64 (B : Buf' M0 d n) (h : Fill M0 M d n c C) (o : Nat) (ho : o + 8 ≤ n) (a : BitVec 64)
    (ha : a = d + BitVec.ofNat 64 o) (v : BitVec 64) (hv : ∀ i, i < 8 → v.extractLsb' (8 * i) 8 = c) :
    Fill M0 (M.write64 a v) d n c (fun j => C j ∨ (o ≤ j ∧ j < o + 8)) := by
  subst ha
  have hn := B.hn
  refine ⟨h.w.trans (Wrote.w64 _ (inSet_sub B.dn ho) (h.rwN B o 8 ho)), fun j hj hc => ?_⟩
  by_cases hr : o ≤ j ∧ j < o + 8
  · have e : d + BitVec.ofNat 64 j = d + BitVec.ofNat 64 o + BitVec.ofNat 64 (j - o) := by
      rw [add_add]; congr 2; omega
    rw [e, read8_write64_in _ _ _ _ (by omega), hv _ (by omega)]
  · rw [read8_write64_off _ _ _ _ (off_gen d o 8 j n (by omega) ho hj hn)]
    exact h.f j hj (hc.resolve_right hr)

theorem Fill.w32 (B : Buf' M0 d n) (h : Fill M0 M d n c C) (o : Nat) (ho : o + 4 ≤ n) (a : BitVec 64)
    (ha : a = d + BitVec.ofNat 64 o) (v : BitVec 32) (hv : ∀ i, i < 4 → v.extractLsb' (8 * i) 8 = c) :
    Fill M0 (M.write32 a v) d n c (fun j => C j ∨ (o ≤ j ∧ j < o + 4)) := by
  subst ha
  have hn := B.hn
  refine ⟨h.w.trans (Wrote.w32 _ (inSet_sub B.dn ho) (h.rwN B o 4 ho)), fun j hj hc => ?_⟩
  by_cases hr : o ≤ j ∧ j < o + 4
  · have e : d + BitVec.ofNat 64 j = d + BitVec.ofNat 64 o + BitVec.ofNat 64 (j - o) := by
      rw [add_add]; congr 2; omega
    rw [e, read8_write32_in _ _ _ _ (by omega), hv _ (by omega)]
  · rw [read8_write32_off _ _ _ _ (off_gen d o 4 j n (by omega) ho hj hn)]
    exact h.f j hj (hc.resolve_right hr)

theorem Fill.w16 (B : Buf' M0 d n) (h : Fill M0 M d n c C) (o : Nat) (ho : o + 2 ≤ n) (a : BitVec 64)
    (ha : a = d + BitVec.ofNat 64 o) (v : BitVec 16) (h0 : v.extractLsb' 0 8 = c)
    (h1 : v.extractLsb' 8 8 = c) :
    Fill M0 (M.write16 a v) d n c (fun j => C j ∨ (o ≤ j ∧ j < o + 2)) := by
  unfold Mem.write16
  simp only []
  rw [h0, h1]
  have a0 : a + 0#64 = d + BitVec.ofNat 64 o := by rw [ha]; exact BitVec.add_zero _
  have a1 : a + 1#64 = d + BitVec.ofNat 64 (o + 1) := by rw [ha]; exact add_add _ _ _
  have f1 := h.w8 B o (by omega) _ a0
  have f2 := f1.w8 B (o + 1) (by omega) _ a1
  refine f2.mono (fun j _ hj => ?_)
  rcases hj with hj | hj
  · exact Or.inl (Or.inl hj)
  · rcases (show j = o ∨ j = o + 1 by omega) with e | e
    · exact Or.inl (Or.inr e)
    · exact Or.inr e

theorem Fill.w128 (B : Buf' M0 d n) (h : Fill M0 M d n c C) (o : Nat) (ho : o + 16 ≤ n) (a : BitVec 64)
    (ha : a = d + BitVec.ofNat 64 o) (v : BitVec 128)
    (hv : ∀ i, i < 8 → (v.extractLsb' 0 64).extractLsb' (8 * i) 8 = c)
    (hv' : ∀ i, i < 8 → (v.extractLsb' 64 64).extractLsb' (8 * i) 8 = c) :
    Fill M0 (M.write128 a v) d n c (fun j => C j ∨ (o ≤ j ∧ j < o + 16)) := by
  unfold Mem.write128
  simp only []
  have f1 := h.w64 B o (by omega) a ha _ hv
  have a8 : a + 8#64 = d + BitVec.ofNat 64 (o + 8) := by rw [ha]; exact add_add _ _ _
  have f2 := f1.w64 B (o + 8) (by omega) _ a8 _ hv'
  refine f2.mono (fun j _ hj => ?_)
  rcases hj with hj | hj
  · exact Or.inl (Or.inl hj)
  · by_cases e : j < o + 8
    · exact Or.inl (Or.inr ⟨hj.1, e⟩)
    · exact Or.inr ⟨by omega, by omega⟩

theorem Fill.q (B : Buf' M0 d n) (h : Fill M0 M d n c C) (o : Nat) (ho : o + 16 ≤ n) (a : BitVec 64)
    (ha : a = d + BitVec.ofNat 64 o) :
    Fill M0 (M.write128 a (q16 c)) d n c (fun j => C j ∨ (o ≤ j ∧ j < o + 16)) :=
  h.w128 B o ho a ha _ (fun i hi => by rw [(q16_h c).1]; exact rep64_b c i hi)
    (fun i hi => by rw [(q16_h c).2]; exact rep64_b c i hi)

theorem Fill.z (B : Buf' M0 d n) (h : Fill M0 M d n 0#8 C) (o : Nat) (ho : o + 16 ≤ n) (a : BitVec 64)
    (ha : a = d + BitVec.ofNat 64 o) :
    Fill M0 (M.write128 a 0#128) d n 0#8 (fun j => C j ∨ (o ≤ j ∧ j < o + 16)) := by
  have e : (0#128 : BitVec 128) = q16 0#8 := by decide
  rw [e]; exact h.q B o ho a ha

theorem zva_eq (M : Memory) (a : BitVec 64) :
    simdStoreRegs .Q128 (fun _ => 0#128) 4 0#5 a M
      = (((M.write128 a 0#128).write128 (a + 16#64) 0#128).write128 (a + 16#64 + 16#64) 0#128).write128
          (a + 16#64 + 16#64 + 16#64) 0#128 := rfl

theorem Fill.zva (B : Buf' M0 d n) (h : Fill M0 M d n 0#8 C) (o : Nat) (ho : o + 64 ≤ n) (a : BitVec 64)
    (ha : a = d + BitVec.ofNat 64 o) :
    Fill M0 (simdStoreRegs .Q128 (fun _ => 0#128) 4 0#5 a M) d n 0#8
      (fun j => C j ∨ (o ≤ j ∧ j < o + 64)) := by
  rw [zva_eq]
  have a1 : a + 16#64 = d + BitVec.ofNat 64 (o + 16) := by rw [ha]; exact add_add _ _ _
  have a2 : a + 16#64 + 16#64 = d + BitVec.ofNat 64 (o + 32) := by rw [a1]; exact add_add _ _ _
  have a3 : a + 16#64 + 16#64 + 16#64 = d + BitVec.ofNat 64 (o + 48) := by rw [a2]; exact add_add _ _ _
  have f := (((h.z B o (by omega) a ha).z B (o + 16) (by omega) _ a1).z B (o + 32) (by omega) _ a2).z B
    (o + 48) (by omega) _ a3
  refine f.mono (fun j _ hj => ?_)
  rcases hj with hj | hj
  · exact Or.inl (Or.inl (Or.inl (Or.inl hj)))
  · by_cases e1 : j < o + 16
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hj.1, e1⟩)))
    by_cases e2 : j < o + 32
    · exact Or.inl (Or.inl (Or.inr ⟨by omega, e2⟩))
    by_cases e3 : j < o + 48
    · exact Or.inl (Or.inr ⟨by omega, e3⟩)
    exact Or.inr ⟨by omega, by omega⟩

end Q783

namespace Q783

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem ex_tbzG (E : State) (V : Vw) (pc off tgt : BitVec 64) (r : BitVec 5) (op : Bool) (bit : Nat)
    (c : Bool) (hr : (r == 31#5) = false)
    (h : (V.r r).getLsbD bit = c) (ht : tgt = if c = op then pc + off else pc + 4#64) :
    execInstPure (.tbz .W32 op (.gpr r) bit off) (mk E V pc) = mk E V tgt := by
  have e : (mk E V pc).readReg64 (.gpr r) = V.r r := r64 E V pc r hr
  simp only [execInstPure, e, h]
  by_cases hc : c = op
  · subst hc; simp only [beq_self_eq_true, if_true] at ht ⊢; rw [ht]; rfl
  · have : (c == op) = false := by simpa using hc
    simp only [this, Bool.false_eq_true, if_false, hc] at ht ⊢; rw [ht]; rfl

theorem ex_nop (E : State) (V : Vw) (pc : BitVec 64) :
    execInstPure .nop (mk E V pc) = mk E V (pc + 4#64) := rfl

/-- The flags of `ccmp w1, #0, #0, cs`. -/
def ccf (V : Vw) : PState :=
  if ConditionHolds .CS V.ps then cmp32 (lo32 (V.r 1#5)) 0#32 else PState.ofBits4 0#4

theorem ex_ccmp (E : State) (V : Vw) (pc : BitVec 64) :
    execInstPure (.condCompareImm .W32 true (.gpr 1#5) 0#5 0#4 .CS) (mk E V pc)
      = mk E (setPs V (ccf V)) (pc + 4#64) := by
  have hc : ConditionHolds .CS (mk E V pc).pstate = ConditionHolds .CS V.ps := rfl
  unfold ccf
  by_cases h : ConditionHolds .CS V.ps = true
  · simp only [execInstPure, execCondCompare, hc, h, if_true, r32 E V pc 1#5 (by decide),
      evalAddSub]
    have e1 : BitVec.truncate 32 (zx (lo32 (V.r 1#5))) = lo32 (V.r 1#5) := lo32_zx _
    have e2 : BitVec.truncate 32 (BitVec.zeroExtend 64 0#5) = 0#32 := by decide
    rw [e1, e2]
    rfl
  · simp only [Bool.not_eq_true] at h
    simp only [execInstPure, execCondCompare, hc, h, Bool.false_eq_true, if_false]
    rfl

end Q783

namespace Q783

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

theorem kstrQ' {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw}
    (pcv pc' : BitVec 64) (o : Nat) (n : BitVec 5) (off ea : BitVec 64) (addr : AddrMode)
    (haddr : addr = .Offset (.gpr n) off ∨ addr = .UnscaledOffset (.gpr n) off)
    (m' : Bool → Memory)
    (hdec : decode (word o) = some (.strSimd .Q128 0#5 addr))
    (hc : ∀ b, Code (V b).m) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hn : (n == 31#5) = false) (hea : ∀ b, (V b).r n + off = ea)
    (hw : ∀ b, RwN (V b).m ea 16) (hm : ∀ b, m' b = (V b).m.write128 ea ((V b).v 0#5))
    (h : Reach k s₀ (fun b => mk (E b) (setM (V b) (m' b)) pc') Q)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (hpc : pc' = pcv + 4#64 := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  have hev : ∀ b, evalAddrMode (mk (E b) (V b) pcv) addr = (ea, none) := by
    intro b
    have hr : (mk (E b) (V b) pcv).readReg64 (.gpr n) = (V b).r n := r64 _ _ _ n hn
    rcases haddr with rfl | rfl <;> simp only [evalAddrMode, hr, hea b]
  have hal : ∀ b, checkAddrSPAligned (mk (E b) (V b) pcv) addr = true := by
    intro b; rcases haddr with rfl | rfl <;> rfl
  have c : ∀ b, (mk (E b) (V b) pcv).mem.canWrite ea 16 = true := fun b => canWrite_rw (hw b)
  refine kstep hR _ pcv pc' o _ [.memWrite ea 16] hdec hc hra (fun b => ?_) (fun b => ?_)
    (clean_write _ _) h ha ho h4 (by simp)
  · simp only [execInstPure, hal b, hev b, SimdMemSize.bytes, c b, Bool.not_true,
      Bool.false_eq_true, if_false, hm b, hpc]
    rfl
  · simp only [instEffects, show (mk (E b) (V b) pcv).dit = true from hR.dit b, isDitCovered,
      Bool.and_true, if_true, instEffectsBase, hal b, hev b, SimdMemSize.bytes, c b,
      Bool.not_true, Bool.false_eq_true, if_false]

theorem kstpQ {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw}
    (pcv pc' : BitVec 64) (o : Nat) (n : BitVec 5) (off ea : BitVec 64)
    (m' : Bool → Memory)
    (hdec : decode (word o) = some (.stpSimd .Q128 0#5 0#5 (.Offset (.gpr n) off)))
    (hc : ∀ b, Code (V b).m) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hn : (n == 31#5) = false) (hea : ∀ b, (V b).r n + off = ea)
    (hw1 : ∀ b, RwN (V b).m ea 16) (hw2 : ∀ b, RwN (V b).m (ea + 16#64) 16)
    (hm : ∀ b, m' b = ((V b).m.write128 ea ((V b).v 0#5)).write128 (ea + 16#64) ((V b).v 0#5))
    (h : Reach k s₀ (fun b => mk (E b) (setM (V b) (m' b)) pc') Q)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (hpc : pc' = pcv + 4#64 := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  have hev : ∀ b, evalAddrMode (mk (E b) (V b) pcv) (.Offset (.gpr n) off) = (ea, none) := by
    intro b
    have hr : (mk (E b) (V b) pcv).readReg64 (.gpr n) = (V b).r n := r64 _ _ _ n hn
    simp only [evalAddrMode, hr, hea b]
  have hal : ∀ b, checkAddrSPAligned (mk (E b) (V b) pcv) (.Offset (.gpr n) off) = true :=
    fun _ => rfl
  have c1 : ∀ b, (mk (E b) (V b) pcv).mem.canWrite ea 16 = true := fun b => canWrite_rw (hw1 b)
  have c2 : ∀ b, (mk (E b) (V b) pcv).mem.canWrite (ea + 16#64) 16 = true :=
    fun b => canWrite_rw (hw2 b)
  refine kstep hR _ pcv pc' o _ [.memWrite ea 16, .memWrite (ea + 16#64) 16] hdec hc hra
    (fun b => ?_) (fun b => ?_) (clean_write2 _ _ _ _) h ha ho h4 (by simp)
  · simp only [execInstPure, hal b, hev b, SimdMemSize.bytes, c1 b, c2 b, Bool.not_true,
      Bool.false_eq_true, if_false, Bool.and_self, hm b, hpc]
    rfl
  · simp only [instEffects, show (mk (E b) (V b) pcv).dit = true from hR.dit b, isDitCovered,
      Bool.and_true, if_true, instEffectsBase, hal b, hev b, SimdMemSize.bytes, c1 b,
      Bool.not_true, Bool.false_eq_true, if_false]
    rw [show BitVec.ofNat 64 16 = 16#64 from rfl, c2 b]
    rfl

theorem kstpQPre {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw}
    (pcv pc' : BitVec 64) (o : Nat) (n : BitVec 5) (off ea : BitVec 64)
    (m' : Bool → Memory)
    (hdec : decode (word o) = some (.stpSimd .Q128 0#5 0#5 (.PreIndex (.gpr n) off)))
    (hc : ∀ b, Code (V b).m) (hra : ∀ b, pcv ≠ (s₀ b).regs.read 30)
    (hn : (n == 31#5) = false) (hea : ∀ b, (V b).r n + off = ea)
    (hw1 : ∀ b, RwN (V b).m ea 16) (hw2 : ∀ b, RwN (V b).m (ea + 16#64) 16)
    (hm : ∀ b, m' b = ((V b).m.write128 ea ((V b).v 0#5)).write128 (ea + 16#64) ((V b).v 0#5))
    (h : Reach k s₀ (fun b => mk (E b) (setR (setM (V b) (m' b)) n ea) pc') Q)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (hpc : pc' = pcv + 4#64 := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide) :
    Reach k s₀ (fun b => mk (E b) (V b) pcv) Q := by
  have hev : ∀ b, evalAddrMode (mk (E b) (V b) pcv) (.PreIndex (.gpr n) off)
      = (ea, some (.gpr n, ea)) := by
    intro b
    have hr : (mk (E b) (V b) pcv).readReg64 (.gpr n) = (V b).r n := r64 _ _ _ n hn
    simp only [evalAddrMode, hr, hea b]
  have hal : ∀ b, checkAddrSPAligned (mk (E b) (V b) pcv) (.PreIndex (.gpr n) off) = true :=
    fun _ => rfl
  have c1 : ∀ b, (mk (E b) (V b) pcv).mem.canWrite ea 16 = true := fun b => canWrite_rw (hw1 b)
  have c2 : ∀ b, (mk (E b) (V b) pcv).mem.canWrite (ea + 16#64) 16 = true :=
    fun b => canWrite_rw (hw2 b)
  refine kstep hR _ pcv pc' o _ [.memWrite ea 16, .memWrite (ea + 16#64) 16] hdec hc hra
    (fun b => ?_) (fun b => ?_) (clean_write2 _ _ _ _) h ha ho h4 (by simp)
  · simp only [execInstPure, hal b, hev b, SimdMemSize.bytes, c1 b, c2 b, Bool.not_true,
      Bool.false_eq_true, if_false, Bool.and_self, hm b, hpc]
    simp only [CpuState.writeReg64, hn, Bool.false_eq_true, if_false]
    rfl
  · simp only [instEffects, show (mk (E b) (V b) pcv).dit = true from hR.dit b, isDitCovered,
      Bool.and_true, if_true, instEffectsBase, hal b, hev b, SimdMemSize.bytes, c1 b,
      Bool.not_true, Bool.false_eq_true, if_false]
    rw [show BitVec.ofNat 64 16 = 16#64 from rfl, c2 b]
    rfl

theorem kmrs {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw}
    (hc : ∀ b, Code (V b).m) (hra : ∀ b, (0x100d898#64 : BitVec 64) ≠ (s₀ b).regs.read 30)
    (h : Reach k s₀ (fun b => mk (E b) (setR (V b) 5#5 4#64) 0x100d89c#64) Q) :
    Reach k s₀ (fun b => mk (E b) (V b) 0x100d898#64) Q := by
  refine kstep hR _ 0x100d898#64 0x100d89c#64 0xc898 (.sysReg true 0x5807#15 (.gpr 5#5)) [.nonDit [4#64]] (by decide +kernel) hc hra
    (fun b => ?_) (fun b => ?_) (clean_nonDit _) h (by decide) (by decide) (by decide) (by decide)
  · simp only [execInstPure, CpuState.writeReg64]
    rfl
  · simp only [instEffects, isDitCovered, Bool.and_false, Bool.false_eq_true, if_false,
      instEffectsBase, nonDitDataVals, if_true]
    rfl

theorem kzva {E : Bool → State} (hR : Run E s₀) {V : Bool → Vw}
    (x : BitVec 64) (hx : ∀ b, (V b).r 3#5 = x) (hal : x &&& ~~~63#64 = x)
    (hc : ∀ b, Code (V b).m) (hra : ∀ b, (0x100d8c4#64 : BitVec 64) ≠ (s₀ b).regs.read 30)
    (hw : ∀ b, RwN (V b).m x 64)
    (h : Reach k s₀ (fun b => mk (E b)
      (setM (V b) (simdStoreRegs .Q128 (fun _ => 0#128) 4 0#5 x (V b).m)) 0x100d8c8#64) Q) :
    Reach k s₀ (fun b => mk (E b) (V b) 0x100d8c4#64) Q := by
  have hr : ∀ b, (mk (E b) (V b) 0x100d8c4#64).readReg64 (.gpr 3#5) = x :=
    fun b => (r64 _ _ _ 3#5 (by decide)).trans (hx b)
  have cw : ∀ b, (mk (E b) (V b) 0x100d8c4#64).mem.canWrite x 64 = true :=
    fun b => canWrite_rw (hw b)
  refine kstep hR _ 0x100d8c4#64 0x100d8c8#64 0xc8c4 (.dcZva (.gpr 3#5)) [.memWrite x 64, .nonDit [x]]
    (by decide +kernel) hc hra (fun b => ?_) (fun b => ?_) ?_ h (by decide) (by decide)
    (by decide) (by decide)
  · have e : Reg.fromZRBits 3#5 = .gpr 3#5 := rfl
    simp only [execInstPure, hr b, hal, cw b, Bool.not_true, Bool.false_eq_true, if_false]
    rfl
  · simp only [instEffects, isDitCovered, Bool.and_false, Bool.false_eq_true, if_false,
      instEffectsBase, hr b, hal, cw b, if_true, nonDitDataVals]
    rfl
  · intro e he
    simp at he
    rcases he with rfl | rfl <;> rfl

end Q783
end

section
/-!
# q783 `memset`: the state invariant and its steps
-/

open Arm64 ChachaPolyCt Q772 Q772.Poly

set_option maxRecDepth 100000

namespace Q783

variable {k : State → State} {Q : (Bool → State) → Prop}

/-- The final states: a return, `x0 = d`, the buffer filled with `c`. -/
def SetPost (E : Bool → State) (d : BitVec 64) (n : Nat) (c : BitVec 8) (T : Bool → State) : Prop :=
  ∀ b, Fr' (E b) (T b) ∧ (T b).pc = (E b).regs.read 30 ∧ (T b).regs.read 0#5 = d ∧
    Fill (E b).mem (T b).mem d n c (fun _ => True)

/-- The facts every state of the run keeps. -/
structure St (V0 V : Vw) (d : BitVec 64) (n : Nat) (c : BitVec 8) (C : Nat → Prop) : Prop where
  hi : ∀ i : BitVec 5, 18 < i.toNat → V.r i = V0.r i
  sp : V.sp = V0.sp
  v : ∀ i : BitVec 5, i ≠ 0#5 → V.v i = V0.v i
  v0 : V.v 0#5 = q16 c
  x0 : V.r 0#5 = d
  x4 : V.r 4#5 = d + BitVec.ofNat 64 n
  fill : Fill V0.m V.m d n c C

/-- The two entry states. -/
structure Ctx (E : Bool → State) (d : BitVec 64) (n : Nat) : Prop where
  run : Run E E
  code : ∀ b, Code (E b).mem
  buf : ∀ b, Buf' (E b).mem d n
  hra : ∀ b (pc : BitVec 64), 0x100d800 ≤ pc.toNat → pc.toNat < 0x100d904 → pc ≠ (E b).regs.read 30
  r30 : ∀ b, (E b).regs.read 30 = (E false).regs.read 30

variable {E : Bool → State} {d : BitVec 64} {n : Nat} {c : BitVec 8} {C : Nat → Prop}
  {V0 V : Vw}

theorem St.setR (h : St V0 V d n c C) (j : BitVec 5) (hj : j.toNat ≤ 18) (h0 : j ≠ 0#5)
    (h4 : j ≠ 4#5) (x : BitVec 64) : St V0 (Q772.Poly.setR V j x) d n c C := by
  refine ⟨fun i hi => ?_, h.sp, h.v, h.v0, ?_, ?_, h.fill⟩
  · rw [setR_r, set_ne _ _ (by rintro rfl; omega)]
    exact h.hi i hi
  · rw [setR_r, set_ne _ _ (Ne.symm h0)]; exact h.x0
  · rw [setR_r, set_ne _ _ (Ne.symm h4)]; exact h.x4

theorem St.setPs (h : St V0 V d n c C) (ps : PState) : St V0 (Q772.Poly.setPs V ps) d n c C :=
  ⟨h.hi, h.sp, h.v, h.v0, h.x0, h.x4, h.fill⟩

theorem St.setM (h : St V0 V d n c C) {m : Memory} {C' : Nat → Prop} (f : Fill V0.m m d n c C') :
    St V0 (Q772.Poly.setM V m) d n c C' :=
  ⟨h.hi, h.sp, h.v, h.v0, h.x0, h.x4, f⟩

theorem St.mono (h : St V0 V d n c C) {C' : Nat → Prop} (hc : ∀ j, j < n → C' j → C j) :
    St V0 V d n c C' :=
  ⟨h.hi, h.sp, h.v, h.v0, h.x0, h.x4, h.fill.mono hc⟩

theorem Ctx.codeV (X : Ctx E d n) {V : Bool → Vw}
    (hS : ∀ b, St (ofState (E b)) (V b) d n c C) : ∀ b, Code (V b).m :=
  fun b => (hS b).fill.code (X.buf b) (X.code b)

theorem Ctx.ra (X : Ctx E d n) (o : Nat) (pc : BitVec 64) (hpc : pc = BitVec.ofNat 64 (0x1001000 + o))
    (h1 : 0xc800 ≤ o) (h2 : o < 0xc904) : ∀ b, pc ≠ (E b).regs.read 30 := by
  intro b
  refine X.hra b pc ?_ ?_ <;> rw [hpc, BitVec.toNat_ofNat] <;> omega

/-- The return. -/
theorem sret (X : Ctx E d n) {V : Bool → Vw} (hS : ∀ b, St (ofState (E b)) (V b) d n c C)
    (hall : ∀ j, j < n → C j) (o : Nat) (pc : BitVec 64)
    (hdec : decode (word o) = some (.ret (.gpr 30#5)))
    (ha : pc = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide)
    (hr : 0xc800 ≤ o ∧ o < 0xc904 := by decide) :
    Reach k E (fun b => mk (E b) (V b) pc) (SetPost E d n c) := by
  have r30 : ∀ b, (V b).r 30#5 = (E b).regs.read 30 := fun b => (hS b).hi 30#5 (by decide)
  refine kpure X.run (V := V) V pc ((E false).regs.read 30) o (.ret (.gpr 30#5)) hdec (X.codeV hS)
    (X.ra o pc ha hr.1 hr.2) (fun b => ?_) ?_ ha ho h4 (by decide) rfl (fun _ _ => rfl)
  · rw [ex_ret (E b) (V b) pc 30#5 (by decide), r30 b, X.r30 b]
  · refine Reach.done (fun b => Or.inl ⟨X.run.status b, (X.r30 b).symm, (hS b).sp⟩) (fun b => ?_)
    refine ⟨⟨fun i hi => (hS b).hi i hi, (hS b).sp, fun i h1 h2 => ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      (X.r30 b).symm, (hS b).x0, (hS b).fill.mono (fun j hj _ => hall j hj)⟩
    show ((V b).v i).extractLsb' 0 64 = ((E b).vregs.read i).extractLsb' 0 64
    rw [(hS b).v i (by rintro rfl; simp at h1)]
    rfl


variable {M0 : Memory}

theorem fill_sized (B : Buf' M0 d n) {M : Memory} (h : Fill M0 M d n c C) (sz : MemWidth) (o : Nat)
    (ho : o + sz.bytes ≤ n) :
    Fill M0 (M.writeSized sz (d + BitVec.ofNat 64 o) (rep64 c)) d n c
      (fun j => C j ∨ (o ≤ j ∧ j < o + sz.bytes)) := by
  cases sz
  · simp only [MemWidth.bytes] at ho ⊢
    show Fill M0 (M.write8 _ ((rep64 c).truncate 8)) d n c _
    rw [(rep16_b c).2.2]
    refine (h.w8 B o (by omega) _ rfl).mono (fun j _ hj => ?_)
    rcases hj with hj | hj
    · exact Or.inl hj
    · exact Or.inr (by omega)
  · exact h.w16 B o ho _ rfl _ (rep16_b c).1 (rep16_b c).2.1
  · exact h.w32 B o ho _ rfl _ (fun i hi => rep32_b c i hi)
  · exact h.w64 B o ho _ rfl _ (fun i hi => rep64_b c i hi)


/-- A store of `x1 = c c c c c c c c`. -/
theorem sStr (X : Ctx E d n) {V : Bool → Vw} (hS : ∀ b, St (ofState (E b)) (V b) d n c C)
    (h1 : ∀ b, (V b).r 1#5 = rep64 c) (pcv pc' : BitVec 64) (o : Nat) (sz : MemWidth) (r : BitVec 5)
    (off : BitVec 64) (addr : AddrMode)
    (haddr : addr = .Offset (.gpr r) off ∨ addr = .UnscaledOffset (.gpr r) off)
    (hdec : decode (word o) = some (.str sz (.gpr 1#5) addr)) (oo : Nat) (hoo : oo + sz.bytes ≤ n)
    (hea : ∀ b, (V b).r r + off = d + BitVec.ofNat 64 oo)
    (h : ∀ M' : Bool → Memory,
      (∀ b, St (ofState (E b)) (Q772.Poly.setM (V b) (M' b)) d n c
        (fun j => C j ∨ (oo ≤ j ∧ j < oo + sz.bytes))) →
      Reach k E (fun b => mk (E b) (Q772.Poly.setM (V b) (M' b)) pc') Q)
    (hr : (r == 31#5) = false := by decide)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (hpc : pc' = pcv + 4#64 := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide)
    (hra : 0xc800 ≤ o ∧ o < 0xc904 := by decide) :
    Reach k E (fun b => mk (E b) (V b) pcv) Q :=
  kstr X.run pcv pc' o sz (.gpr 1#5) r off (d + BitVec.ofNat 64 oo) addr haddr (fun _ => rep64 c)
    (fun b => (V b).m.writeSized sz (d + BitVec.ofNat 64 oo) (rep64 c)) hdec (X.codeV hS)
    (X.ra o pcv ha hra.1 hra.2) hr hea
    (fun b => (r64 (E b) (V b) pcv 1#5 (by decide)).trans (h1 b))
    (fun b => (hS b).fill.rwN (X.buf b) oo _ hoo) (fun _ => rfl)
    (h _ (fun b => (hS b).setM (fill_sized (X.buf b) (hS b).fill sz oo hoo))) ha hpc ho h4

/-- `str q0` / `stur q0`. -/
theorem sStrQ (X : Ctx E d n) {V : Bool → Vw} (hS : ∀ b, St (ofState (E b)) (V b) d n c C)
    (pcv pc' : BitVec 64) (o : Nat) (r : BitVec 5) (off : BitVec 64) (addr : AddrMode)
    (haddr : addr = .Offset (.gpr r) off ∨ addr = .UnscaledOffset (.gpr r) off)
    (hdec : decode (word o) = some (.strSimd .Q128 0#5 addr)) (oo : Nat) (hoo : oo + 16 ≤ n)
    (hea : ∀ b, (V b).r r + off = d + BitVec.ofNat 64 oo)
    (h : ∀ M' : Bool → Memory,
      (∀ b, St (ofState (E b)) (Q772.Poly.setM (V b) (M' b)) d n c
        (fun j => C j ∨ (oo ≤ j ∧ j < oo + 16))) →
      Reach k E (fun b => mk (E b) (Q772.Poly.setM (V b) (M' b)) pc') Q)
    (hr : (r == 31#5) = false := by decide)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (hpc : pc' = pcv + 4#64 := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide)
    (hra : 0xc800 ≤ o ∧ o < 0xc904 := by decide) :
    Reach k E (fun b => mk (E b) (V b) pcv) Q :=
  kstrQ' X.run pcv pc' o r off (d + BitVec.ofNat 64 oo) addr haddr
    (fun b => (V b).m.write128 (d + BitVec.ofNat 64 oo) (q16 c)) hdec (X.codeV hS)
    (X.ra o pcv ha hra.1 hra.2) hr hea
    (fun b => (hS b).fill.rwN (X.buf b) oo _ hoo) (fun b => by rw [(hS b).v0])
    (h _ (fun b => (hS b).setM ((hS b).fill.q (X.buf b) oo hoo _ rfl))) ha hpc ho h4

theorem fill_pair (B : Buf' M0 d n) {M : Memory} (h : Fill M0 M d n c C) (oo : Nat) (hoo : oo + 32 ≤ n) :
    Fill M0 ((M.write128 (d + BitVec.ofNat 64 oo) (q16 c)).write128
      (d + BitVec.ofNat 64 oo + 16#64) (q16 c)) d n c (fun j => C j ∨ (oo ≤ j ∧ j < oo + 32)) := by
  have f := (h.q B oo (by omega) _ rfl).q B (oo + 16) hoo _ (add_add _ _ _)
  refine f.mono (fun j _ hj => ?_)
  rcases hj with hj | hj
  · exact Or.inl (Or.inl hj)
  · by_cases e : j < oo + 16
    · exact Or.inl (Or.inr ⟨hj.1, e⟩)
    · exact Or.inr ⟨by omega, by omega⟩

/-- `stp q0, q0`. -/
theorem sStpQ (X : Ctx E d n) {V : Bool → Vw} (hS : ∀ b, St (ofState (E b)) (V b) d n c C)
    (pcv pc' : BitVec 64) (o : Nat) (r : BitVec 5) (off : BitVec 64)
    (hdec : decode (word o) = some (.stpSimd .Q128 0#5 0#5 (.Offset (.gpr r) off)))
    (oo : Nat) (hoo : oo + 32 ≤ n)
    (hea : ∀ b, (V b).r r + off = d + BitVec.ofNat 64 oo)
    (h : ∀ M' : Bool → Memory,
      (∀ b, St (ofState (E b)) (Q772.Poly.setM (V b) (M' b)) d n c
        (fun j => C j ∨ (oo ≤ j ∧ j < oo + 32))) →
      Reach k E (fun b => mk (E b) (Q772.Poly.setM (V b) (M' b)) pc') Q)
    (hr : (r == 31#5) = false := by decide)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (hpc : pc' = pcv + 4#64 := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide)
    (hra : 0xc800 ≤ o ∧ o < 0xc904 := by decide) :
    Reach k E (fun b => mk (E b) (V b) pcv) Q :=
  kstpQ X.run pcv pc' o r off (d + BitVec.ofNat 64 oo)
    (fun b => ((V b).m.write128 (d + BitVec.ofNat 64 oo) (q16 c)).write128
      (d + BitVec.ofNat 64 oo + 16#64) (q16 c)) hdec (X.codeV hS)
    (X.ra o pcv ha hra.1 hra.2) hr hea
    (fun b => (hS b).fill.rwN (X.buf b) oo _ (by omega))
    (fun b => by rw [add_add]; exact (hS b).fill.rwN (X.buf b) (oo + 16) _ (by omega))
    (fun b => by rw [(hS b).v0])
    (h _ (fun b => (hS b).setM (fill_pair (X.buf b) (hS b).fill oo hoo))) ha hpc ho h4

/-- `stp q0, q0, [x3, #off]!`. -/
theorem sStpQPre (X : Ctx E d n) {V : Bool → Vw} (hS : ∀ b, St (ofState (E b)) (V b) d n c C)
    (pcv pc' : BitVec 64) (o : Nat) (r : BitVec 5) (off : BitVec 64)
    (hdec : decode (word o) = some (.stpSimd .Q128 0#5 0#5 (.PreIndex (.gpr r) off)))
    (oo : Nat) (hoo : oo + 32 ≤ n)
    (hea : ∀ b, (V b).r r + off = d + BitVec.ofNat 64 oo)
    (h : ∀ M' : Bool → Memory,
      (∀ b, St (ofState (E b)) (Q772.Poly.setR (Q772.Poly.setM (V b) (M' b)) r
          (d + BitVec.ofNat 64 oo)) d n c (fun j => C j ∨ (oo ≤ j ∧ j < oo + 32))) →
      Reach k E (fun b => mk (E b) (Q772.Poly.setR (Q772.Poly.setM (V b) (M' b)) r
          (d + BitVec.ofNat 64 oo)) pc') Q)
    (hr : (r == 31#5) = false := by decide) (hr18 : r.toNat ≤ 18 := by decide)
    (hr0 : r ≠ 0#5 := by decide) (hr4 : r ≠ 4#5 := by decide)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (hpc : pc' = pcv + 4#64 := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide)
    (hra : 0xc800 ≤ o ∧ o < 0xc904 := by decide) :
    Reach k E (fun b => mk (E b) (V b) pcv) Q :=
  kstpQPre X.run pcv pc' o r off (d + BitVec.ofNat 64 oo)
    (fun b => ((V b).m.write128 (d + BitVec.ofNat 64 oo) (q16 c)).write128
      (d + BitVec.ofNat 64 oo + 16#64) (q16 c)) hdec (X.codeV hS)
    (X.ra o pcv ha hra.1 hra.2) hr hea
    (fun b => (hS b).fill.rwN (X.buf b) oo _ (by omega))
    (fun b => by rw [add_add]; exact (hS b).fill.rwN (X.buf b) (oo + 16) _ (by omega))
    (fun b => by rw [(hS b).v0])
    (h _ (fun b => ((hS b).setM (fill_pair (X.buf b) (hS b).fill oo hoo)).setR r hr18 hr0 hr4 _))
    ha hpc ho h4

end Q783
end

section
/-!
# q783 `memset`: up to 96 bytes
-/

open Arm64 ChachaPolyCt Q772 Q772.Poly

set_option maxRecDepth 100000

namespace Q783

variable {k : State → State} {Q : (Bool → State) → Prop}
variable {E : Bool → State} {d : BitVec 64} {n : Nat} {c : BitVec 8} {C : Nat → Prop}

/-- A register instruction. -/
theorem spure (X : Ctx E d n) {V W : Bool → Vw} (hS : ∀ b, St (ofState (E b)) (V b) d n c C)
    (pcv pc' : BitVec 64) (o : Nat) (i : Instr) (hdec : decode (word o) = some i)
    (hx : ∀ b, execInstPure i (mk (E b) (V b) pcv) = mk (E b) (W b) pc')
    (hsp : ∀ b, (W b).sp = (V b).sp)
    (h : Reach k E (fun b => mk (E b) (W b) pc') Q)
    (ha : pcv = BitVec.ofNat 64 (0x1001000 + o) := by decide)
    (ho : o + 4 ≤ 0xe000 ∧ (o + 4 ≤ 0x704 ∨ 0x197c ≤ o) := by decide) (h4 : o % 4 = 0 := by decide)
    (hra : 0xc800 ≤ o ∧ o < 0xc904 := by decide)
    (hi : i ≠ .system false 0#16 := by decide)
    (hcov : isDitCovered i = true := by rfl)
    (hbase : ∀ s s' : State, instEffectsBase s s' i = [] := by intros; rfl) :
    Reach k E (fun b => mk (E b) (V b) pcv) Q :=
  kpure X.run W pcv pc' o i hdec (X.codeV hS) (X.ra o pcv ha hra.1 hra.2) hx h ha ho h4 hi hcov hbase
    (fun b hb => by rw [hsp b]; exact hb)

theorem hi_of (a m : Nat) (ha : a < 2 ^ 64) (hm : m < 2 ^ 64) :
    ConditionHolds .HI (cmpf (BitVec.ofNat 64 a) (BitVec.ofNat 64 m)) = decide (m < a) := by
  have := cond_hi (BitVec.ofNat 64 a) (BitVec.ofNat 64 m)
  rw [toNat_ofNat_lt ha, toNat_ofNat_lt hm] at this
  exact this

theorem cs_of (a m : Nat) (ha : a < 2 ^ 64) (hm : m < 2 ^ 64) :
    ConditionHolds .CS (cmpf (BitVec.ofNat 64 a) (BitVec.ofNat 64 m)) = decide (m ≤ a) := by
  have := cond_cs (BitVec.ofNat 64 a) (BitVec.ofNat 64 m)
  rw [toNat_ofNat_lt ha, toNat_ofNat_lt hm] at this
  exact this

theorem bitn (n i : Nat) (hn : n < 2 ^ 64) (hi : i < 64) :
    (BitVec.ofNat 64 n).getLsbD i = decide (n / 2 ^ i % 2 = 1) := by
  rw [bit_of hn hi, Nat.testBit_eq_decide_div_mod_eq]

/-- `n < 16`: the general-register stores. -/
theorem set_lt16 (X : Ctx E d n) {V : Bool → Vw} (hS : ∀ b, St (ofState (E b)) (V b) d n c C)
    (h2 : ∀ b, (V b).r 2#5 = BitVec.ofNat 64 n) (hn : n < 16) :
    Reach k E (fun b => mk (E b) (V b) 0x100d818#64) (SetPost E d n c) := by
  have hb : ∀ b i, i < 64 → ((V b).r 2#5).getLsbD i = decide (n / 2 ^ i % 2 = 1) :=
    fun b i hi => by rw [h2 b]; exact bitn n i (by omega) hi
  -- mov x1, v0.d[0]
  refine spure X hS 0x100d818#64 0x100d81c#64 0xc818 (.simdInsDup true false 0x08#5 0x7#4 0x00#5 0x01#5) (by decide +kernel)
    (W := fun b => Q772.Poly.setR (V b) 1#5 (rep64 c)) (fun b => ex_umovG _ _ _ c (hS b).v0)
    (fun _ => rfl) ?_
  have hS1 := fun b => (hS b).setR 1#5 (by decide) (by decide) (by decide) (rep64 c)
  have h1 : ∀ b, (Q772.Poly.setR (V b) 1#5 (rep64 c)).r 1#5 = rep64 c := fun b => by rw [setR_r]; exact set_same _ _ _
  have hb1 : ∀ b i, i < 64 → ((Q772.Poly.setR (V b) 1#5 (rep64 c)).r 2#5).getLsbD i
      = decide (n / 2 ^ i % 2 = 1) := fun b i hi => by
    rw [setR_r, set_ne _ _ (by decide)]; exact hb b i hi
  have x4 : ∀ b, (Q772.Poly.setR (V b) 1#5 (rep64 c)).r 4#5 = d + BitVec.ofNat 64 n :=
    fun b => (hS1 b).x4
  have x0 : ∀ b, (Q772.Poly.setR (V b) 1#5 (rep64 c)).r 0#5 = d := fun b => (hS1 b).x0
  by_cases c8 : 8 ≤ n
  · refine spure X hS1 0x100d81c#64 0x100d820#64 0xc81c (.tbz .W32 false (.gpr 2#5) 3 0x14#64) (by decide +kernel)
      (fun b => ex_tbzG _ _ _ _ _ 2#5 false 3 true (by decide) (by
        rw [hb1 b 3 (by omega)]; exact decide_eq_true (by omega)) (by decide)) (fun _ => rfl) ?_
    refine sStr X hS1 h1 0x100d820#64 0x100d824#64 0xc820 .X64 0#5 0#64 _ (.inl rfl)
      (by decide +kernel) 0 (by simp only [MemWidth.bytes]; omega) (fun b => by rw [x0 b])
      (fun M1 hM1 => ?_)
    refine sStr X hM1 h1 0x100d824#64 0x100d828#64 0xc824 .X64 4#5 0xfffffffffffffff8#64 _ (.inr rfl)
      (by decide +kernel) (n - 8) (by simp only [MemWidth.bytes]; omega)
      (fun b => by rw [(hM1 b).x4]; exact back d n 8 _ c8 (by decide))
      (fun M2 hM2 => ?_)
    exact sret X hM2 (fun j hj => by simp only [MemWidth.bytes]; omega) 0xc828 _ (by decide +kernel)
  refine spure X hS1 0x100d81c#64 0x100d830#64 0xc81c (.tbz .W32 false (.gpr 2#5) 3 0x14#64) (by decide +kernel)
    (fun b => ex_tbzG _ _ _ _ _ 2#5 false 3 false (by decide) (by
      rw [hb1 b 3 (by omega)]; exact decide_eq_false (by omega)) (by decide)) (fun _ => rfl) ?_
  by_cases c4 : 4 ≤ n
  · refine spure X hS1 0x100d830#64 0x100d834#64 0xc830 (.tbz .W32 false (.gpr 2#5) 2 0x10#64) (by decide +kernel)
      (fun b => ex_tbzG _ _ _ _ _ 2#5 false 2 true (by decide) (by
        rw [hb1 b 2 (by omega)]; exact decide_eq_true (by omega)) (by decide)) (fun _ => rfl) ?_
    refine sStr X hS1 h1 0x100d834#64 0x100d838#64 0xc834 .W32 0#5 0#64 _ (.inl rfl)
      (by decide +kernel) 0 (by simp only [MemWidth.bytes]; omega) (fun b => by rw [x0 b])
      (fun M1 hM1 => ?_)
    refine sStr X hM1 h1 0x100d838#64 0x100d83c#64 0xc838 .W32 4#5 0xfffffffffffffffc#64 _ (.inr rfl)
      (by decide +kernel) (n - 4) (by simp only [MemWidth.bytes]; omega)
      (fun b => by rw [(hM1 b).x4]; exact back d n 4 _ c4 (by decide))
      (fun M2 hM2 => ?_)
    exact sret X hM2 (fun j hj => by simp only [MemWidth.bytes]; omega) 0xc83c _ (by decide +kernel)
  refine spure X hS1 0x100d830#64 0x100d840#64 0xc830 (.tbz .W32 false (.gpr 2#5) 2 0x10#64) (by decide +kernel)
    (fun b => ex_tbzG _ _ _ _ _ 2#5 false 2 false (by decide) (by
      rw [hb1 b 2 (by omega)]; exact decide_eq_false (by omega)) (by decide)) (fun _ => rfl) ?_
  have x2' : ∀ b, (Q772.Poly.setR (V b) 1#5 (rep64 c)).r 2#5 = BitVec.ofNat 64 n := fun b => by
    rw [setR_r, set_ne _ _ (by decide)]; exact h2 b
  by_cases hz : n = 0
  · refine spure X hS1 0x100d840#64 0x100d850#64 0xc840 (.cbz .W64 false (.gpr 2#5) 0x10#64) (by decide +kernel)
      (fun b => ex_cbz _ _ _ _ 2#5 (by decide) (by rw [x2' b, hz])) (fun _ => rfl) ?_
    exact sret X hS1 (fun j hj => by omega) 0xc850 _ (by decide +kernel)
  refine spure X hS1 0x100d840#64 0x100d844#64 0xc840 (.cbz .W64 false (.gpr 2#5) 0x10#64) (by decide +kernel)
    (fun b => ex_cbz_no _ _ _ _ 2#5 (by decide) (by
      rw [x2' b]; intro h
      have := congrArg BitVec.toNat h
      rw [toNat_ofNat_lt (by omega)] at this
      exact hz this)) (fun _ => rfl) ?_
  refine sStr X hS1 h1 0x100d844#64 0x100d848#64 0xc844 .B8 0#5 0#64 _ (.inl rfl)
    (by decide +kernel) 0 (by simp only [MemWidth.bytes]; omega) (fun b => by rw [x0 b])
    (fun M1 hM1 => ?_)
  have hb2 : ∀ b i, i < 64 → ((Q772.Poly.setM (Q772.Poly.setR (V b) 1#5 (rep64 c)) (M1 b)).r 2#5).getLsbD i
      = decide (n / 2 ^ i % 2 = 1) := fun b i hi => hb1 b i hi
  by_cases c2 : 2 ≤ n
  · refine spure X hM1 0x100d848#64 0x100d84c#64 0xc848 (.tbz .W32 false (.gpr 2#5) 1 0x8#64) (by decide +kernel)
      (fun b => ex_tbzG _ _ _ _ _ 2#5 false 1 true (by decide) (by
        rw [hb2 b 1 (by omega)]; exact decide_eq_true (by omega)) (by decide)) (fun _ => rfl) ?_
    refine sStr X hM1 h1 0x100d84c#64 0x100d850#64 0xc84c .H16 4#5 0xfffffffffffffffe#64 _ (.inr rfl)
      (by decide +kernel) (n - 2) (by simp only [MemWidth.bytes]; omega)
      (fun b => by
        rw [(hM1 b).x4]
        exact back d n 2 _ c2 (by decide))
      (fun M2 hM2 => ?_)
    exact sret X hM2 (fun j hj => by simp only [MemWidth.bytes]; omega) 0xc850 _ (by decide +kernel)
  refine spure X hM1 0x100d848#64 0x100d850#64 0xc848 (.tbz .W32 false (.gpr 2#5) 1 0x8#64) (by decide +kernel)
    (fun b => ex_tbzG _ _ _ _ _ 2#5 false 1 false (by decide) (by
      rw [hb2 b 1 (by omega)]; exact decide_eq_false (by omega)) (by decide)) (fun _ => rfl) ?_
  exact sret X hM1 (fun j hj => by simp only [MemWidth.bytes]; omega) 0xc850 _ (by decide +kernel)

/-- `16 ≤ n ≤ 96`: the vector stores. -/
theorem set_16_96 (X : Ctx E d n) {V : Bool → Vw} (hS : ∀ b, St (ofState (E b)) (V b) d n c C)
    (h2 : ∀ b, (V b).r 2#5 = BitVec.ofNat 64 n) (h16 : 16 ≤ n) (h96 : n ≤ 96) :
    Reach k E (fun b => mk (E b) (V b) 0x100d854#64) (SetPost E d n c) := by
  have hb : ∀ b i, i < 64 → ((V b).r 2#5).getLsbD i = decide (n / 2 ^ i % 2 = 1) :=
    fun b i hi => by rw [h2 b]; exact bitn n i (by omega) hi
  refine sStrQ X hS 0x100d854#64 0x100d858#64 0xc854 0#5 0#64 _ (.inl rfl) (by decide +kernel) 0
    (by omega) (fun b => by rw [(hS b).x0]) (fun M1 hM1 => ?_)
  have hb1 : ∀ b i, i < 64 → ((Q772.Poly.setM (V b) (M1 b)).r 2#5).getLsbD i
      = decide (n / 2 ^ i % 2 = 1) := fun b i hi => hb b i hi
  by_cases c64 : 64 ≤ n
  · refine spure X hM1 0x100d858#64 0x100d870#64 0xc858 (.tbz .W32 true (.gpr 2#5) 6 0x18#64)
      (by decide +kernel)
      (fun b => ex_tbzG _ _ _ _ _ 2#5 true 6 true (by decide) (by
        rw [hb1 b 6 (by omega)]; exact decide_eq_true (by omega)) (by decide)) (fun _ => rfl) ?_
    refine sStrQ X hM1 0x100d870#64 0x100d874#64 0xc870 0#5 0x10#64 _ (.inl rfl) (by decide +kernel)
      16 (by omega) (fun b => by rw [(hM1 b).x0]) (fun M2 hM2 => ?_)
    refine sStpQ X hM2 0x100d874#64 0x100d878#64 0xc874 0#5 0x20#64 (by decide +kernel)
      32 (by omega) (fun b => by rw [(hM2 b).x0]) (fun M3 hM3 => ?_)
    refine sStpQ X hM3 0x100d878#64 0x100d87c#64 0xc878 4#5 0xffffffffffffffe0#64 (by decide +kernel)
      (n - 32) (by omega) (fun b => by rw [(hM3 b).x4]; exact back d n 32 _ (by omega) (by decide))
      (fun M4 hM4 => ?_)
    exact sret X hM4 (fun j hj => by omega) 0xc87c _ (by decide +kernel)
  refine spure X hM1 0x100d858#64 0x100d85c#64 0xc858 (.tbz .W32 true (.gpr 2#5) 6 0x18#64)
    (by decide +kernel)
    (fun b => ex_tbzG _ _ _ _ _ 2#5 true 6 false (by decide) (by
      rw [hb1 b 6 (by omega)]; exact decide_eq_false (by omega)) (by decide)) (fun _ => rfl) ?_
  refine sStrQ X hM1 0x100d85c#64 0x100d860#64 0xc85c 4#5 0xfffffffffffffff0#64 _ (.inr rfl)
    (by decide +kernel) (n - 16) (by omega)
    (fun b => by rw [(hM1 b).x4]; exact back d n 16 _ (by omega) (by decide)) (fun M2 hM2 => ?_)
  have hb2 : ∀ b i, i < 64 → ((Q772.Poly.setM (Q772.Poly.setM (V b) (M1 b)) (M2 b)).r 2#5).getLsbD i
      = decide (n / 2 ^ i % 2 = 1) := fun b i hi => hb b i hi
  by_cases c32 : 32 ≤ n
  · refine spure X hM2 0x100d860#64 0x100d864#64 0xc860 (.tbz .W32 false (.gpr 2#5) 5 0xc#64)
      (by decide +kernel)
      (fun b => ex_tbzG _ _ _ _ _ 2#5 false 5 true (by decide) (by
        rw [hb2 b 5 (by omega)]; exact decide_eq_true (by omega)) (by decide)) (fun _ => rfl) ?_
    refine sStrQ X hM2 0x100d864#64 0x100d868#64 0xc864 0#5 0x10#64 _ (.inl rfl) (by decide +kernel)
      16 (by omega) (fun b => by rw [(hM2 b).x0]) (fun M3 hM3 => ?_)
    refine sStrQ X hM3 0x100d868#64 0x100d86c#64 0xc868 4#5 0xffffffffffffffe0#64 _ (.inr rfl)
      (by decide +kernel) (n - 32) (by omega)
      (fun b => by rw [(hM3 b).x4]; exact back d n 32 _ (by omega) (by decide)) (fun M4 hM4 => ?_)
    exact sret X hM4 (fun j hj => by omega) 0xc86c _ (by decide +kernel)
  refine spure X hM2 0x100d860#64 0x100d86c#64 0xc860 (.tbz .W32 false (.gpr 2#5) 5 0xc#64)
    (by decide +kernel)
    (fun b => ex_tbzG _ _ _ _ _ 2#5 false 5 false (by decide) (by
      rw [hb2 b 5 (by omega)]; exact decide_eq_false (by omega)) (by decide)) (fun _ => rfl) ?_
  exact sret X hM2 (fun j hj => by omega) 0xc86c _ (by decide +kernel)

end Q783
end

section
/-!
# q783 `memset`: more than 96 bytes
-/

open Arm64 ChachaPolyCt Q772 Q772.Poly

set_option maxRecDepth 100000

namespace Q783

variable {k : State → State} {Q : (Bool → State) → Prop}
variable {E : Bool → State} {d : BitVec 64} {n : Nat} {c : BitVec 8} {C : Nat → Prop}

theorem ex_sub64 (E : State) (V : Vw) (pc : BitVec 64) (d n m : BitVec 5) (hd : (d == 31#5) = false)
    (hn : (n == 31#5) = false) (hm : (m == 31#5) = false) :
    execInstPure (.addSubShift .W64 .SUB (.gpr d) (.gpr n) (.gpr m) .LSL 0) (mk E V pc)
      = mk E (Q772.Poly.setR V d (V.r n - V.r m)) (pc + 4#64) := by
  have s : shiftVal .W64 (V.r m) .LSL 0 = V.r m := by
    show V.r m <<< (0 % 64) = V.r m
    simp
  simp only [execInstPure, execAddSubShift, r64 E V pc n hn, r64 E V pc m hm, s, evalAddSub,
    Bool.false_eq_true, if_false, if_true, subc64]
  exact w64 E V pc (pc + 4#64) d _ hd rfl

theorem andm64 (d : BitVec 64) :
    d &&& 0xffffffffffffffc0#64 = d - BitVec.ofNat 64 (d.toNat % 64) := by
  have h : d &&& 0xffffffffffffffc0#64 = (d >>> 6) <<< 6 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have m : (0xffffffffffffffc0#64).getLsbD i = decide (6 ≤ i) := by
      have : ∀ j : Fin 64, (0xffffffffffffffc0#64).getLsbD j.val = decide (6 ≤ j.val) := by decide
      exact this ⟨i, hi⟩
    rw [BitVec.getLsbD_and, m, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    by_cases c : i < 6
    · simp [c, show ¬ 6 ≤ i by omega]
    · simp [c, hi, show 6 ≤ i by omega, show 6 + (i - 6) = i by omega]
  rw [h]
  apply BitVec.eq_of_toNat_eq
  have := d.isLt
  have e : (BitVec.ofNat 64 (d.toNat % 64)).toNat = d.toNat % 64 := toNat_ofNat_lt (by omega)
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_sub, e,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

theorem al64 (x : BitVec 64) (h : x.toNat % 64 = 0) : x &&& ~~~63#64 = x := by
  have e : (~~~63#64 : BitVec 64) = 0xffffffffffffffc0#64 := by decide
  rw [e, andm64, h]
  simp

theorem lo32ff (x : BitVec 64) :
    lo32 (zx (lo32 x &&& lo32 0x000000ff000000ff#64)) = 0#32 ↔ x.setWidth 8 = 0#8 := by
  rw [lo32_zx]
  have e : lo32 0x000000ff000000ff#64 = 0xff#32 := by decide
  rw [e]
  have key : (lo32 x &&& 0xff#32).toNat = x.toNat % 2 ^ 8 := by
    rw [BitVec.toNat_and, toNat_lo32]
    show x.toNat % 2 ^ 32 &&& (2 ^ 8 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod]
    omega
  have k2 : (x.setWidth 8).toNat = x.toNat % 2 ^ 8 := BitVec.toNat_setWidth _ _
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat h
    rw [key] at this
    rw [k2, this]; rfl
  · intro h
    apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat h
    rw [k2] at this
    rw [key, this]; rfl

theorem sub_off (d : BitVec 64) (n δ : Nat) :
    d + BitVec.ofNat 64 n - (d - BitVec.ofNat 64 δ) = BitVec.ofNat 64 (n + δ) := by
  rw [BitVec.ofNat_add]
  bv_omega

theorem z64 : (0x040#12).zeroExtend 64 = BitVec.ofNat 64 64 := by decide

theorem sub64 (r : Nat) (h : 64 ≤ r) (hr : r < 2 ^ 64) :
    BitVec.ofNat 64 r - BitVec.ofNat 64 64 = BitVec.ofNat 64 (r - 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, toNat_ofNat_lt hr, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
  omega

theorem addk (d : BitVec 64) (a b k : Nat) (h : a + k = b) :
    d + BitVec.ofNat 64 a + BitVec.ofNat 64 k = d + BitVec.ofNat 64 b := by
  rw [add_add, h]

/-- The 64-byte loop at `0x100d8e8`. -/
theorem loopA (X : Ctx E d n) (δ : Nat) (hδ : δ ≤ 15) (hn64 : 64 ≤ n) : ∀ (r i : Nat) (V : Bool → Vw),
    (∀ b, St (ofState (E b)) (V b) d n c (fun j => j < 16 + 64 * i - δ)) →
    (∀ b, (V b).r 3#5 + 32#64 = d + BitVec.ofNat 64 (16 + 64 * i - δ)) →
    (∀ b, (V b).r 2#5 = BitVec.ofNat 64 r) → r + 80 + 64 * i = n + δ → r < 2 ^ 64 →
    Reach k E (fun b => mk (E b) (V b) 0x100d8e8#64) (SetPost E d n c) := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro i V hS h3 h2 hr hr64
  refine sStpQ X hS 0x100d8e8#64 0x100d8ec#64 0xc8e8 3#5 0x20#64 (by decide +kernel)
    (16 + 64 * i - δ) (by omega) h3 (fun M1 hM1 => ?_)
  refine sStpQPre X hM1 0x100d8ec#64 0x100d8f0#64 0xc8ec 3#5 0x40#64 (by decide +kernel)
    (48 + 64 * i - δ) (by omega)
    (fun b => by
      show (V b).r 3#5 + 64#64 = _
      rw [show (64#64 : BitVec 64) = 32#64 + 32#64 from rfl, ← BitVec.add_assoc, h3 b]
      exact addk d _ _ 32 (by omega))
    (fun M2 hM2 => ?_)
  let W2 := fun b => Q772.Poly.setR (Q772.Poly.setM (Q772.Poly.setM (V b) (M1 b)) (M2 b)) 3#5
    (d + BitVec.ofNat 64 (48 + 64 * i - δ))
  have w2 : ∀ b, (W2 b).r 2#5 = BitVec.ofNat 64 r := fun b => by
    simp only [W2, setR_r, setM_r]
    rw [set_ne _ _ (by decide)]; exact h2 b
  have w3 : ∀ b, (W2 b).r 3#5 = d + BitVec.ofNat 64 (48 + 64 * i - δ) := fun b => by
    simp only [W2, setR_r]
    rw [set_same]
  refine spure X hM2 0x100d8f0#64 0x100d8f4#64 0xc8f0 (.addSubImm .W64 .SUBS (.gpr 2#5) (.gpr 2#5) 0x040#12 false)
    (by decide +kernel)
    (W := fun b => Q772.Poly.setPs (Q772.Poly.setR (W2 b) 2#5 ((W2 b).r 2#5 - (0x040#12).zeroExtend 64))
      (cmpf ((W2 b).r 2#5) ((0x040#12).zeroExtend 64)))
    (fun b => ex_subsi (E b) (W2 b) _ 2#5 2#5 0x040#12 (by decide) (by decide))
    (fun _ => rfl) ?_
  have hS3 := fun b => ((hM2 b).setR 2#5 (by decide) (by decide) (by decide)
    ((W2 b).r 2#5 - (0x040#12).zeroExtend 64)).setPs (cmpf ((W2 b).r 2#5) ((0x040#12).zeroExtend 64))
  have hc : ∀ b, ConditionHolds .HI (cmpf ((W2 b).r 2#5) ((0x040#12).zeroExtend 64)) = decide (64 < r) :=
    fun b => by rw [w2 b, z64]; exact hi_of r 64 hr64 (by omega)
  by_cases hgo : 64 < r
  · refine spure X hS3 0x100d8f4#64 0x100d8e8#64 0xc8f4 (.bCond .HI 0xfffffffffffffff4#64)
      (by decide +kernel) (fun b => ex_bcond _ _ _ _ _ .HI true
        (by rw [setPs_ps, hc b]; exact decide_eq_true hgo) (by decide)) (fun _ => rfl) ?_
    refine ih (r - 64) (by omega) (i + 1) _ (fun b => (hS3 b).mono (fun j _ hj => by omega))
      (fun b => ?_) (fun b => ?_) (by omega) (by omega)
    · rw [setPs_r, setR_r, set_ne _ _ (by decide), w3 b]
      exact addk d _ _ 32 (by omega)
    · rw [setPs_r, setR_r, set_same, w2 b, z64, sub64 r (by omega) hr64]
  refine spure X hS3 0x100d8f4#64 0x100d8f8#64 0xc8f4 (.bCond .HI 0xfffffffffffffff4#64)
    (by decide +kernel) (fun b => ex_bcond _ _ _ _ _ .HI false
      (by rw [setPs_ps, hc b]; exact decide_eq_false hgo) (by decide)) (fun _ => rfl) ?_
  refine sStpQ X hS3 0x100d8f8#64 0x100d8fc#64 0xc8f8 4#5 0xffffffffffffffc0#64 (by decide +kernel)
    (n - 64) (by omega) (fun b => by rw [(hS3 b).x4]; exact back d n 64 _ hn64 (by decide))
    (fun M3 hM3 => ?_)
  refine sStpQ X hM3 0x100d8fc#64 0x100d900#64 0xc8fc 4#5 0xffffffffffffffe0#64 (by decide +kernel)
    (n - 32) (by omega) (fun b => by rw [(hM3 b).x4]; exact back d n 32 _ (by omega) (by decide))
    (fun M4 hM4 => ?_)
  exact sret X hM4 (fun j hj => by omega) 0xc900 _ (by decide +kernel)

theorem al_at (d : BitVec 64) (m α : Nat) (hα : α = d.toNat % 64) (hm : m % 64 = 0) (hαm : α ≤ m)
    (hlt : m < 2 ^ 64) : (d + BitVec.ofNat 64 (m - α)).toNat % 64 = 0 := by
  rw [BitVec.toNat_add, toNat_ofNat_lt (by omega)]
  have := d.isLt
  omega

/-- The `dc zva` loop at `0x100d8c0` (`c = 0`). -/
theorem loopZ (X : Ctx E d n) (α : Nat) (hα : α = d.toNat % 64) (hn64 : 64 ≤ n) :
    ∀ (r i : Nat) (V : Bool → Vw),
    (∀ b, St (ofState (E b)) (V b) d n 0#8 (fun j => j < 64 * (i + 1) - α)) →
    (∀ b, (V b).r 3#5 + BitVec.ofNat 64 64 = d + BitVec.ofNat 64 (64 * (i + 1) - α)) →
    (∀ b, (V b).r 2#5 = BitVec.ofNat 64 r) → r + 128 + 64 * i = n + α → r < 2 ^ 64 →
    Reach k E (fun b => mk (E b) (V b) 0x100d8c0#64) (SetPost E d n 0#8) := by
  have hn := (X.buf false).hn
  have hα64 : α < 64 := by rw [hα]; omega
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro i V hS h3 h2 hr hr64
  let a := d + BitVec.ofNat 64 (64 * (i + 1) - α)
  refine spure X hS 0x100d8c0#64 0x100d8c4#64 0xc8c0
    (.addSubImm .W64 .ADD (.gpr 3#5) (.gpr 3#5) 0x040#12 false) (by decide +kernel)
    (W := fun b => Q772.Poly.setR (V b) 3#5 a)
    (fun b => by
      rw [ex_addi64 (E b) (V b) _ _ 3#5 3#5 (by decide) (by decide) rfl, z64, h3 b]; rfl) (fun _ => rfl) ?_
  have hS1 := fun b => (hS b).setR 3#5 (by decide) (by decide) (by decide) a
  have hx : ∀ b, (Q772.Poly.setR (V b) 3#5 a).r 3#5 = a := fun b => by rw [setR_r, set_same]
  refine kzva X.run a hx (al64 a (al_at d _ α hα (by omega) (by omega) (by omega))) (X.codeV hS1)
    (X.ra 0xc8c4 _ (by decide) (by decide) (by decide))
    (fun b => (hS1 b).fill.rwN (X.buf b) (64 * (i + 1) - α) 64 (by omega)) ?_
  have hS2 := fun b => (hS1 b).setM ((hS1 b).fill.zva (X.buf b) (64 * (i + 1) - α) (by omega) a rfl)
  let W2 := fun b => Q772.Poly.setM (Q772.Poly.setR (V b) 3#5 a)
    (simdStoreRegs .Q128 (fun _ => 0#128) 4 0#5 a (Q772.Poly.setR (V b) 3#5 a).m)
  have w2 : ∀ b, (W2 b).r 2#5 = BitVec.ofNat 64 r := fun b => by
    simp only [W2, setM_r, setR_r]
    rw [set_ne _ _ (by decide)]; exact h2 b
  have w3 : ∀ b, (W2 b).r 3#5 = a := fun b => by
    simp only [W2, setM_r, setR_r]
    rw [set_same]
  refine spure X hS2 0x100d8c8#64 0x100d8cc#64 0xc8c8 (.addSubImm .W64 .SUBS (.gpr 2#5) (.gpr 2#5) 0x040#12 false)
    (by decide +kernel)
    (W := fun b => Q772.Poly.setPs (Q772.Poly.setR (W2 b) 2#5 ((W2 b).r 2#5 - (0x040#12).zeroExtend 64))
      (cmpf ((W2 b).r 2#5) ((0x040#12).zeroExtend 64)))
    (fun b => ex_subsi (E b) (W2 b) _ 2#5 2#5 0x040#12 (by decide) (by decide))
    (fun _ => rfl) ?_
  have hS3 := fun b => ((hS2 b).setR 2#5 (by decide) (by decide) (by decide)
    ((W2 b).r 2#5 - (0x040#12).zeroExtend 64)).setPs (cmpf ((W2 b).r 2#5) ((0x040#12).zeroExtend 64))
  have hc : ∀ b, ConditionHolds .HI (cmpf ((W2 b).r 2#5) ((0x040#12).zeroExtend 64)) = decide (64 < r) :=
    fun b => by rw [w2 b, z64]; exact hi_of r 64 hr64 (by omega)
  by_cases hgo : 64 < r
  · refine spure X hS3 0x100d8cc#64 0x100d8c0#64 0xc8cc (.bCond .HI 0xfffffffffffffff4#64)
      (by decide +kernel) (fun b => ex_bcond _ _ _ _ _ .HI true
        (by rw [setPs_ps, hc b]; exact decide_eq_true hgo) (by decide)) (fun _ => rfl) ?_
    refine ih (r - 64) (by omega) (i + 1) _ (fun b => (hS3 b).mono (fun j _ hj => by omega))
      (fun b => ?_) (fun b => ?_) (by omega) (by omega)
    · rw [setPs_r, setR_r, set_ne _ _ (by decide), w3 b]
      exact addk d _ _ 64 (by omega)
    · rw [setPs_r, setR_r, set_same, w2 b, z64, sub64 r (by omega) hr64]
  refine spure X hS3 0x100d8cc#64 0x100d8d0#64 0xc8cc (.bCond .HI 0xfffffffffffffff4#64)
    (by decide +kernel) (fun b => ex_bcond _ _ _ _ _ .HI false
      (by rw [setPs_ps, hc b]; exact decide_eq_false hgo) (by decide)) (fun _ => rfl) ?_
  refine sStpQ X hS3 0x100d8d0#64 0x100d8d4#64 0xc8d0 4#5 0xffffffffffffffc0#64 (by decide +kernel)
    (n - 64) (by omega) (fun b => by rw [(hS3 b).x4]; exact back d n 64 _ hn64 (by decide))
    (fun M3 hM3 => ?_)
  refine sStpQ X hM3 0x100d8d4#64 0x100d8d8#64 0xc8d4 4#5 0xffffffffffffffe0#64 (by decide +kernel)
    (n - 32) (by omega) (fun b => by rw [(hM3 b).x4]; exact back d n 32 _ (by omega) (by decide))
    (fun M4 hM4 => ?_)
  exact sret X hM4 (fun j hj => by omega) 0xc8d8 _ (by decide +kernel)

theorem subN (a b : Nat) (h : b ≤ a) (_ha : a ≤ 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem andA (d : BitVec 64) :
    (d - BitVec.ofNat 64 (d.toNat % 16)) &&& 0xffffffffffffffc0#64
      = d - BitVec.ofNat 64 (d.toNat % 64) := by
  have := d.isLt
  have e1 : (d - BitVec.ofNat 64 (d.toNat % 16)).toNat = d.toNat - d.toNat % 16 := by
    rw [BitVec.toNat_sub, toNat_ofNat_lt (by omega)]; omega
  generalize d - BitVec.ofNat 64 (d.toNat % 16) = y at e1
  rw [andm64]
  apply BitVec.eq_of_toNat_eq
  have := y.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_sub, e1, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
  omega

/-- The `dc zva` path from `0x100d8b0`. -/
theorem zva_tail (X : Ctx E d n) {V : Bool → Vw} {δ : Nat}
    (hS : ∀ b, St (ofState (E b)) (V b) d n 0#8 (fun j => j < 64 - δ))
    (h3 : ∀ b, (V b).r 3#5 = d - BitVec.ofNat 64 δ) (hδ : δ = d.toNat % 16) (h160 : 160 ≤ n) :
    Reach k E (fun b => mk (E b) (V b) 0x100d8b0#64) (SetPost E d n 0#8) := by
  have hn := (X.buf false).hn
  have dn := (X.buf false).dn
  obtain ⟨α, hα⟩ : ∃ α, α = d.toNat % 64 := ⟨_, rfl⟩
  have hδα : δ ≤ α := by omega
  have hαd : α ≤ d.toNat := by omega
  let A := d - BitVec.ofNat 64 α
  -- and x3, x3, #~63
  refine spure X hS 0x100d8b0#64 0x100d8b4#64 0xc8b0
    (.logicalImm .W64 .AND (.gpr 3#5) (.gpr 3#5) 0xffffffffffffffc0#64) (by decide +kernel)
    (W := fun b => Q772.Poly.setR (V b) 3#5 A)
    (fun b => by
      rw [ex_andi64 (E b) _ _ _ 3#5 3#5 (by decide) (by decide) rfl, h3 b, hδ, andA, ← hα]; rfl)
    (fun _ => rfl) ?_
  have hS1 := fun b => (hS b).setR 3#5 (by decide) (by decide) (by decide) A
  -- sub x2, x4, x3
  refine spure X hS1 0x100d8b4#64 0x100d8b8#64 0xc8b4
    (.addSubShift .W64 .SUB (.gpr 2#5) (.gpr 4#5) (.gpr 3#5) .LSL 0) (by decide +kernel)
    (W := fun b => Q772.Poly.setR (Q772.Poly.setR (V b) 3#5 A) 2#5 (BitVec.ofNat 64 (n + α)))
    (fun b => by
      rw [ex_sub64 (E b) _ _ 2#5 4#5 3#5 (by decide) (by decide) (by decide), (hS1 b).x4, setR_r,
        set_same, sub_off]; rfl)
    (fun _ => rfl) ?_
  have hS2 := fun b => (hS1 b).setR 2#5 (by decide) (by decide) (by decide) (BitVec.ofNat 64 (n + α))
  -- sub x2, x2, #0x80
  refine spure X hS2 0x100d8b8#64 0x100d8bc#64 0xc8b8
    (.addSubImm .W64 .SUB (.gpr 2#5) (.gpr 2#5) 0x080#12 false) (by decide +kernel)
    (W := fun b => Q772.Poly.setR (Q772.Poly.setR (Q772.Poly.setR (V b) 3#5 A) 2#5
      (BitVec.ofNat 64 (n + α))) 2#5 (BitVec.ofNat 64 (n + α - 128)))
    (fun b => by
      rw [ex_subi64 (E b) _ _ _ 2#5 2#5 (by decide) (by decide) rfl, setR_r, set_same,
        show (0x080#12 : BitVec 12).zeroExtend 64 = BitVec.ofNat 64 128 by decide,
        subN _ _ (by omega) (by omega) (by omega)]; rfl)
    (fun _ => rfl) ?_
  have hS3 := fun b => (hS2 b).setR 2#5 (by decide) (by decide) (by decide)
    (BitVec.ofNat 64 (n + α - 128))
  -- nop
  refine spure X hS3 0x100d8bc#64 0x100d8c0#64 0xc8bc .nop (by decide +kernel)
    (fun b => ex_nop _ _ _) (fun _ => rfl) ?_
  refine loopZ X α hα (by omega) (n + α - 128) 0 _ (fun b => (hS3 b).mono (fun j _ hj => by omega))
    (fun b => ?_) (fun b => ?_) (by omega) (by omega)
  · simp (config := { decide := true }) only [setR_r, Q772.Poly.set, if_true, if_false]
    exact subk d α (64 - α) _ (by congr 1; omega)
  · simp (config := { decide := true }) only [setR_r, Q772.Poly.set, if_true, if_false]

/-- More than 96 bytes, from `0x100d880`. -/
theorem set_big (X : Ctx E d n) {V : Bool → Vw} (hS : ∀ b, St (ofState (E b)) (V b) d n c C)
    (h2 : ∀ b, (V b).r 2#5 = BitVec.ofNat 64 n) (h1 : ∀ b, ((V b).r 1#5).setWidth 8 = c)
    (h96 : 96 < n) :
    Reach k E (fun b => mk (E b) (V b) 0x100d880#64) (SetPost E d n c) := by
  have hn := (X.buf false).hn
  have dn := (X.buf false).dn
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = d.toNat % 16 := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ α, α = d.toNat % 64 := ⟨_, rfl⟩
  have hδα : δ ≤ α := by omega
  have hδd : δ ≤ d.toNat := by omega
  have hαd : α ≤ d.toNat := by omega
  let x1 := fun b => zx (lo32 ((V b).r 1#5) &&& lo32 0x000000ff000000ff#64)
  let B := d - BitVec.ofNat 64 δ
  -- and w1, w1, #0xff
  refine spure X hS 0x100d880#64 0x100d884#64 0xc880
    (.logicalImm .W32 .AND (.gpr 1#5) (.gpr 1#5) 0x000000ff000000ff#64) (by decide +kernel)
    (W := fun b => Q772.Poly.setR (V b) 1#5 (x1 b))
    (fun b => ex_andi32 (E b) (V b) _ _ 1#5 1#5 (by decide) (by decide) rfl _) (fun _ => rfl) ?_
  have hS1 := fun b => (hS b).setR 1#5 (by decide) (by decide) (by decide) (x1 b)
  -- and x3, x0, #~15
  refine spure X hS1 0x100d884#64 0x100d888#64 0xc884
    (.logicalImm .W64 .AND (.gpr 3#5) (.gpr 0#5) 0xfffffffffffffff0#64) (by decide +kernel)
    (W := fun b => Q772.Poly.setR (Q772.Poly.setR (V b) 1#5 (x1 b)) 3#5 B)
    (fun b => by
      rw [ex_andi64 (E b) _ _ _ 3#5 0#5 (by decide) (by decide) rfl, (hS1 b).x0, andm16, ← hδ]; rfl)
    (fun _ => rfl) ?_
  have hS2 := fun b => (hS1 b).setR 3#5 (by decide) (by decide) (by decide) B
  let V2 := fun b => Q772.Poly.setR (Q772.Poly.setR (V b) 1#5 (x1 b)) 3#5 B
  have v2r : ∀ b, (V2 b).r 2#5 = BitVec.ofNat 64 n := fun b => by
    simp only [V2, setR_r]; rw [set_ne _ _ (by decide), set_ne _ _ (by decide)]; exact h2 b
  have v1r : ∀ b, (V2 b).r 1#5 = x1 b := fun b => by
    simp only [V2, setR_r]; rw [set_ne _ _ (by decide), set_same]
  have v3r : ∀ b, (V2 b).r 3#5 = B := fun b => by
    simp only [V2, setR_r]; rw [set_same]
  -- str q0, [x0]
  refine sStrQ X hS2 0x100d888#64 0x100d88c#64 0xc888 0#5 0#64 _ (.inl rfl) (by decide +kernel) 0
    (by omega) (fun b => by rw [(hS2 b).x0]) (fun M1 hM1 => ?_)
  -- cmp x2, #0xa0
  refine spure X hM1 0x100d88c#64 0x100d890#64 0xc88c
    (.addSubImm .W64 .SUBS .xzr (.gpr 2#5) 0x0a0#12 false) (by decide +kernel)
    (fun b => ex_cmpi (E b) _ _ 2#5 0x0a0#12 (by decide)) (fun _ => rfl) ?_
  have hS3 := fun b => (hM1 b).setPs (cmpf ((Q772.Poly.setM (V2 b) (M1 b)).r 2#5) ((0x0a0#12).zeroExtend 64))
  -- ccmp w1, #0, #0, cs
  refine spure X hS3 0x100d890#64 0x100d894#64 0xc890
    (.condCompareImm .W32 true (.gpr 1#5) 0#5 0#4 .CS) (by decide +kernel)
    (fun b => ex_ccmp (E b) _ _) (fun _ => rfl) ?_
  have hS4 := fun b => (hS3 b).setPs (ccf (Q772.Poly.setPs (Q772.Poly.setM (V2 b) (M1 b))
    (cmpf ((Q772.Poly.setM (V2 b) (M1 b)).r 2#5) ((0x0a0#12).zeroExtend 64))))
  have hz : ∀ b, (ccf (Q772.Poly.setPs (Q772.Poly.setM (V2 b) (M1 b))
      (cmpf ((Q772.Poly.setM (V2 b) (M1 b)).r 2#5) ((0x0a0#12).zeroExtend 64)))).z
      = decide (160 ≤ n ∧ c = 0#8) := fun b => by
    unfold ccf
    rw [setPs_ps, setM_r, v2r b, show (0x0a0#12 : BitVec 12).zeroExtend 64 = BitVec.ofNat 64 160 by decide,
      cs_of n 160 (by omega) (by omega)]
    by_cases h160 : 160 ≤ n
    · rw [decide_eq_true h160, if_pos rfl, cmp32_z]
      simp only [setPs_r, setM_r, v1r b, x1]
      rw [decide_eq_decide, lo32ff, h1 b]
      exact ⟨fun h => ⟨h160, h⟩, fun h => h.2⟩
    · rw [decide_eq_false h160, if_neg (by simp)]
      exact (decide_eq_false (fun h => h160 h.1)).symm
  let V4 := fun b => Q772.Poly.setPs (Q772.Poly.setPs (Q772.Poly.setM (V2 b) (M1 b))
    (cmpf ((Q772.Poly.setM (V2 b) (M1 b)).r 2#5) ((0x0a0#12).zeroExtend 64)))
    (ccf (Q772.Poly.setPs (Q772.Poly.setM (V2 b) (M1 b))
      (cmpf ((Q772.Poly.setM (V2 b) (M1 b)).r 2#5) ((0x0a0#12).zeroExtend 64))))
  have v4r : ∀ b, (V4 b).r = (V2 b).r := fun _ => rfl
  have hne : ∀ b, ConditionHolds .NE (V4 b).ps = decide ¬ (160 ≤ n ∧ c = 0#8) := fun b => by
    show (!(ccf _).z) = _
    rw [hz b, ← decide_not]
  by_cases hZ : 160 ≤ n ∧ c = 0#8
  · obtain ⟨h160, rfl⟩ := hZ
    refine spure X hS4 0x100d894#64 0x100d898#64 0xc894 (.bCond .NE 0x48#64) (by decide +kernel)
      (fun b => ex_bcond _ _ _ _ _ .NE false
        (by rw [hne b]; exact decide_eq_false (fun h => h ⟨h160, rfl⟩)) (by decide))
      (fun _ => rfl) ?_
    -- mrs x5, dczid_el0
    refine kmrs X.run (X.codeV hS4) (X.ra 0xc898 _ (by decide) (by decide) (by decide)) ?_
    have hS5 := fun b => (hS4 b).setR 5#5 (by decide) (by decide) (by decide) 4#64
    -- and x5, x5, #0x1f
    refine spure X hS5 0x100d89c#64 0x100d8a0#64 0xc89c
      (.logicalImm .W64 .AND (.gpr 5#5) (.gpr 5#5) 0x1f#64) (by decide +kernel)
      (fun b => ex_andi64 (E b) _ _ _ 5#5 5#5 (by decide) (by decide) rfl _) (fun _ => rfl) ?_
    have hS6 := fun b => (hS5 b).setR 5#5 (by decide) (by decide) (by decide)
      ((Q772.Poly.setR (V4 b) 5#5 4#64).r 5#5 &&& 0x1f#64)
    -- cmp x5, #4
    refine spure X hS6 0x100d8a0#64 0x100d8a4#64 0xc8a0
      (.addSubImm .W64 .SUBS .xzr (.gpr 5#5) 0x004#12 false) (by decide +kernel)
      (fun b => ex_cmpi (E b) _ _ 5#5 0x004#12 (by decide)) (fun _ => rfl) ?_
    have hS7 := fun b => (hS6 b).setPs (cmpf ((Q772.Poly.setR (Q772.Poly.setR (V4 b) 5#5 4#64) 5#5
      ((Q772.Poly.setR (V4 b) 5#5 4#64).r 5#5 &&& 0x1f#64)).r 5#5) ((0x004#12).zeroExtend 64))
    refine spure X hS7 0x100d8a4#64 0x100d8a8#64 0xc8a4 (.bCond .NE 0x38#64) (by decide +kernel)
      (fun b => ex_bcond _ _ _ _ _ .NE false (by
        rw [setPs_ps, setR_r, set_same, setR_r, set_same]; decide) (by decide))
      (fun _ => rfl) ?_
    have r3 : ∀ b, (V4 b).r 3#5 = B := fun b => by rw [v4r, v3r b]
    -- str q0, [x3, #16]
    refine sStrQ X hS7 0x100d8a8#64 0x100d8ac#64 0xc8a8 3#5 0x10#64 _ (.inl rfl) (by decide +kernel)
      (16 - δ) (by omega)
      (fun b => by
        simp (config := { decide := true }) only [V4, V2, setPs_r, setR_r, setM_r, Q772.Poly.set,
          if_true, if_false]
        exact subk d δ (16 - δ) _ (by congr 1; omega))
      (fun M5 hM5 => ?_)
    -- stp q0, q0, [x3, #32]
    refine sStpQ X hM5 0x100d8ac#64 0x100d8b0#64 0xc8ac 3#5 0x20#64 (by decide +kernel)
      (32 - δ) (by omega)
      (fun b => by
        simp (config := { decide := true }) only [V4, V2, setPs_r, setR_r, setM_r, Q772.Poly.set,
          if_true, if_false]
        exact subk d δ (32 - δ) _ (by congr 1; omega))
      (fun M6 hM6 => ?_)
    refine zva_tail X (fun b => (hM6 b).mono (fun j _ hj => by omega)) (fun b => ?_) hδ h160
    simp (config := { decide := true }) only [V4, V2, setPs_r, setR_r, setM_r, Q772.Poly.set,
      if_true, if_false]
    rfl
  · refine spure X hS4 0x100d894#64 0x100d8dc#64 0xc894 (.bCond .NE 0x48#64) (by decide +kernel)
      (fun b => ex_bcond _ _ _ _ _ .NE true (by rw [hne b]; exact decide_eq_true hZ) (by decide))
      (fun _ => rfl) ?_
    -- sub x2, x4, x3
    refine spure X hS4 0x100d8dc#64 0x100d8e0#64 0xc8dc
      (.addSubShift .W64 .SUB (.gpr 2#5) (.gpr 4#5) (.gpr 3#5) .LSL 0) (by decide +kernel)
      (fun b => ex_sub64 (E b) (V4 b) _ 2#5 4#5 3#5 (by decide) (by decide) (by decide))
      (fun _ => rfl) ?_
    have hS5 := fun b => (hS4 b).setR 2#5 (by decide) (by decide) (by decide) ((V4 b).r 4#5 - (V4 b).r 3#5)
    have e5 : ∀ b, (V4 b).r 4#5 - (V4 b).r 3#5 = BitVec.ofNat 64 (n + δ) := fun b => by
      rw [(hS4 b).x4, v4r, v3r b]; exact sub_off d n δ
    -- sub x3, x3, #0x10
    refine spure X hS5 0x100d8e0#64 0x100d8e4#64 0xc8e0
      (.addSubImm .W64 .SUB (.gpr 3#5) (.gpr 3#5) 0x010#12 false) (by decide +kernel)
      (fun b => ex_subi64 (E b) _ _ _ 3#5 3#5 (by decide) (by decide) rfl _) (fun _ => rfl) ?_
    have hS6 := fun b => (hS5 b).setR 3#5 (by decide) (by decide) (by decide)
      ((Q772.Poly.setR (V4 b) 2#5 ((V4 b).r 4#5 - (V4 b).r 3#5)).r 3#5 - (0x010#12).zeroExtend 64)
    -- sub x2, x2, #0x50
    refine spure X hS6 0x100d8e4#64 0x100d8e8#64 0xc8e4
      (.addSubImm .W64 .SUB (.gpr 2#5) (.gpr 2#5) 0x050#12 false) (by decide +kernel)
      (fun b => ex_subi64 (E b) _ _ _ 2#5 2#5 (by decide) (by decide) rfl _) (fun _ => rfl) ?_
    have hS7 := fun b => (hS6 b).setR 2#5 (by decide) (by decide) (by decide)
      ((Q772.Poly.setR (Q772.Poly.setR (V4 b) 2#5 ((V4 b).r 4#5 - (V4 b).r 3#5)) 3#5
        ((Q772.Poly.setR (V4 b) 2#5 ((V4 b).r 4#5 - (V4 b).r 3#5)).r 3#5
          - (0x010#12).zeroExtend 64)).r 2#5 - (0x050#12).zeroExtend 64)
    refine loopA X δ (by omega) (by omega) (n + δ - 80) 0 _
      (fun b => (hS7 b).mono (fun j _ hj => by omega)) (fun b => ?_) (fun b => ?_) (by omega) (by omega)
    · rw [setR_r, set_ne _ _ (by decide), setR_r, set_same, setR_r, set_ne _ _ (by decide), v4r, v3r b,
        show (0x010#12 : BitVec 12).zeroExtend 64 = 16#64 by decide]
      rw [show d - BitVec.ofNat 64 δ - 16#64 + 32#64 = d - BitVec.ofNat 64 δ + 16#64 by bv_omega]
      exact subk d δ (16 - δ) _ (by congr 1; omega)
    · rw [setR_r, set_same, setR_r, set_ne _ _ (by decide), setR_r, set_same, e5 b,
        show (0x050#12 : BitVec 12).zeroExtend 64 = BitVec.ofNat 64 80 by decide,
        subN _ _ (by omega) (by omega) (by omega)]

end Q783
end

section
/-!
# q783: musl's `memset` (AArch64 assembly), the `memset` field of `ChachaPolyCt.MemOk`
-/

open Arm64 ChachaPolyCt Q772 Q772.Poly

set_option maxRecDepth 100000

namespace Q783

variable {k : State → State}
variable {E : Bool → State} {d : BitVec 64} {n : Nat} {c : BitVec 8}

/-- The whole run, from the entry. -/
theorem set_run (X : Ctx E d n) (hpc : ∀ b, (E b).pc = 0x100d800#64)
    (h0 : ∀ b, (E b).regs.read 0#5 = d) (h1 : ∀ b, ((E b).regs.read 1#5).setWidth 8 = c)
    (h2 : ∀ b, (E b).regs.read 2#5 = BitVec.ofNat 64 n) :
    Reach k E E (SetPost E d n c) := by
  have hn := (X.buf false).hn
  have eE : E = fun b => mk (E b) (ofState (E b)) 0x100d800#64 := by
    funext b
    rw [← hpc b]; rfl
  conv => lhs; rw [eE]
  let V1 := fun b => Q772.Poly.setVr (ofState (E b)) 0#5 (q16 c)
  refine kpure X.run (V := fun b => ofState (E b)) V1 0x100d800#64 0x100d804#64 0xc800
    (.simdInsDup true false 0x01#5 0x1#4 0x01#5 0x00#5) (by decide +kernel) (fun b => X.code b)
    (X.ra 0xc800 _ (by decide) (by decide) (by decide))
    (fun b => by rw [ex_dupG]; congr 3; exact h1 b) ?_
  let V2 := fun b => Q772.Poly.setR (V1 b) 4#5 (d + BitVec.ofNat 64 n)
  refine kpure X.run (V := V1) V2 0x100d804#64 0x100d808#64 0xc804
    (.addSubShift .W64 .ADD (.gpr 4#5) (.gpr 0#5) (.gpr 2#5) .LSL 0) (by decide +kernel)
    (fun b => X.code b) (X.ra 0xc804 _ (by decide) (by decide) (by decide))
    (fun b => by
      rw [ex_add64 (E b) (V1 b) _ _ 4#5 0#5 2#5 (by decide) (by decide) (by decide) rfl]
      show mk (E b) (Q772.Poly.setR (V1 b) 4#5 ((E b).regs.read 0#5 + (E b).regs.read 2#5)) _ = _
      rw [h0 b, h2 b]; rfl) ?_
  have hS : ∀ b, St (ofState (E b)) (V2 b) d n c (fun _ => False) := fun b => by
    refine ⟨fun i hi => ?_, rfl, fun i hi => ?_, ?_, ?_, ?_, Fill.init _ _ _ _⟩
    · simp only [V2, setR_r]
      rw [set_ne _ _ (by rintro rfl; simp at hi)]; rfl
    · simp only [V2, V1, setR_v, Q772.Poly.setVr, if_neg hi]
    · simp only [V2, V1, setR_v, Q772.Poly.setVr, if_pos]
    · simp only [V2, setR_r]
      rw [set_ne _ _ (by decide)]; exact h0 b
    · simp only [V2, setR_r]
      rw [set_same]
  have x2 : ∀ b, (V2 b).r 2#5 = BitVec.ofNat 64 n := fun b => by
    simp only [V2, setR_r]
    rw [set_ne _ _ (by decide)]; exact h2 b
  -- cmp x2, #0x60
  refine spure X hS 0x100d808#64 0x100d80c#64 0xc808
    (.addSubImm .W64 .SUBS .xzr (.gpr 2#5) 0x060#12 false) (by decide +kernel)
    (fun b => ex_cmpi (E b) _ _ 2#5 0x060#12 (by decide)) (fun _ => rfl) ?_
  have hS3 := fun b => (hS b).setPs (cmpf ((V2 b).r 2#5) ((0x060#12).zeroExtend 64))
  have hc : ∀ b, ConditionHolds .HI (cmpf ((V2 b).r 2#5) ((0x060#12).zeroExtend 64)) = decide (96 < n) :=
    fun b => by
      rw [x2 b, show (0x060#12 : BitVec 12).zeroExtend 64 = BitVec.ofNat 64 96 by decide]
      exact hi_of n 96 hn (by omega)
  by_cases hbig : 96 < n
  · refine spure X hS3 0x100d80c#64 0x100d880#64 0xc80c (.bCond .HI 0x74#64) (by decide +kernel)
      (fun b => ex_bcond _ _ _ _ _ .HI true (by rw [setPs_ps, hc b]; exact decide_eq_true hbig)
        (by decide)) (fun _ => rfl) ?_
    refine set_big X hS3 (fun b => x2 b) (fun b => ?_) hbig
    show ((ofState (E b)).r 1#5).setWidth 8 = c
    exact h1 b
  refine spure X hS3 0x100d80c#64 0x100d810#64 0xc80c (.bCond .HI 0x74#64) (by decide +kernel)
    (fun b => ex_bcond _ _ _ _ _ .HI false (by rw [setPs_ps, hc b]; exact decide_eq_false hbig)
      (by decide)) (fun _ => rfl) ?_
  -- cmp x2, #0x10
  refine spure X hS3 0x100d810#64 0x100d814#64 0xc810
    (.addSubImm .W64 .SUBS .xzr (.gpr 2#5) 0x010#12 false) (by decide +kernel)
    (fun b => ex_cmpi (E b) _ _ 2#5 0x010#12 (by decide)) (fun _ => rfl) ?_
  have hS4 := fun b => (hS3 b).setPs (cmpf ((V2 b).r 2#5) ((0x010#12).zeroExtend 64))
  have hc' : ∀ b, ConditionHolds .CS (cmpf ((V2 b).r 2#5) ((0x010#12).zeroExtend 64)) = decide (16 ≤ n) :=
    fun b => by
      rw [x2 b, show (0x010#12 : BitVec 12).zeroExtend 64 = BitVec.ofNat 64 16 by decide]
      exact cs_of n 16 hn (by omega)
  by_cases h16 : 16 ≤ n
  · refine spure X hS4 0x100d814#64 0x100d854#64 0xc814 (.bCond .CS 0x40#64) (by decide +kernel)
      (fun b => ex_bcond _ _ _ _ _ .CS true (by rw [setPs_ps, hc' b]; exact decide_eq_true h16)
        (by decide)) (fun _ => rfl) ?_
    exact set_16_96 X hS4 (fun b => x2 b) h16 (by omega)
  refine spure X hS4 0x100d814#64 0x100d818#64 0xc814 (.bCond .CS 0x40#64) (by decide +kernel)
    (fun b => ex_bcond _ _ _ _ _ .CS false (by rw [setPs_ps, hc' b]; exact decide_eq_false h16)
      (by decide)) (fun _ => rfl) ?_
  exact set_lt16 X hS4 (fun b => x2 b) (by omega)

theorem returnSites_memset : returnSites memsetAddr =
    [0x1002248#64, 0x1004d9c#64, 0x1004f14#64, 0x1004ff0#64, 0x10051b4#64, 0x10054bc#64,
     0x1005600#64, 0x1005618#64, 0x1005758#64, 0x100576c#64, 0x10058bc#64, 0x10059b8#64,
     0x1005bac#64, 0x1005dc8#64, 0x10061dc#64, 0x1006530#64, 0x10067f0#64, 0x100ab88#64,
     0x100b294#64] := by
  decide +kernel

theorem memset_lo : ∀ r ∈ returnSites memsetAddr, r.toNat < 0x100d670 ∨ 0x100daa0 ≤ r.toNat := by
  rw [returnSites_memset]; simp

theorem memsetOk (k : State → State) :
    PlainCall (kernelProgram k) memsetAddr setShape
      (fun p s => (s.regs.read 1).setWidth 8 = p.arg.c ∧ s.regs.read 2 = len64 p.arg.n)
      (fun p s₀ => Secrets.afterCall (p.sec.minusMem (InBuf (p.arg.dst, p.arg.n))) (fun i => i = 0#5)
        (stackBelow p.stackLo s₀.sp))
      (fun p _ s => s.regs.read 0 = p.arg.dst ∧
        readBytes s.mem p.arg.dst p.arg.n = List.replicate p.arg.n p.arg.c) := by
  refine Q794.plainCall_of_runs k ?_
  intro p s1 s2 hpc1 hrun1 hi1 hi2 _ _ h1 h2 hlow
  obtain ⟨hdit1, -, hra1, ⟨hpre1, hs1⟩⟩ := h1
  obtain ⟨hdit2, -, -, ⟨hpre2, hs2⟩⟩ := h2
  have h30s : ¬ p.sec.regs 30 := hpre1.2.2.2.2.2.1
  obtain ⟨E, E1, E2, hE, hcode, himg, hpc, h30⟩ :=
    mkRun hrun1 hlow hpc1 hdit1 hdit2 hra1 h30s memset_lo hi1 hi2
  have pres : ∀ b, PlainPre p.sec p.stackLo (setShape p) (E b) := by
    intro b; cases b
    · rw [E1]; exact hpre1
    · rw [E2]; exact hpre2
  have hsb : ∀ b, ((E b).regs.read 1).setWidth 8 = p.arg.c ∧ (E b).regs.read 2 = len64 p.arg.n := by
    intro b; cases b
    · rw [E1]; exact hs1
    · rw [E2]; exact hs2
  have mo : (p.arg.dst, p.arg.n) ∈ (setShape p).outs := List.mem_singleton.mpr rfl
  have md : (p.arg.dst, p.arg.n) ∈ (setShape p).ins ++ (setShape p).outs :=
    List.mem_append_right _ mo
  have bd := hpre1.2.2.2.2.2.2.1 _ md
  have dn : p.arg.dst.toNat + p.arg.n ≤ 2 ^ 64 := bd.2
  have h0 : ∀ b, (E b).regs.read 0#5 = p.arg.dst := by
    intro b
    exact (pres b).1.1 0 (by simp [setShape]) (by omega)
  have h30' : ∀ b, (E b).regs.read 30 = (E false).regs.read 30 := by
    intro b; cases b
    · rfl
    · exact h30.symm
  have X : Ctx E p.arg.dst p.arg.n := by
    refine ⟨⟨hE.run, hE.dit⟩, hcode, fun b => ⟨dn, bd.1, fun j hj => ?_⟩, fun b pc l1 l2 e => ?_, h30'⟩
    · exact (pres b).2.2.2.2.2.2.2.2.1 _ mo _ (inbuf_off dn hj)
    · have := hE.lo b
      rw [← e] at this
      omega
  obtain ⟨tr, T, hr, hcl, hpost⟩ := set_run (k := k) X (fun b => hpc b) h0 (fun b => (hsb b).1)
    (fun b => (hsb b).2) (fun _ => Nat.le_refl _)
  have w : ∀ b, Wrote (InBuf (p.arg.dst, p.arg.n)) (E b).mem (T b).mem := fun b => (hpost b).2.2.2.w
  have c := close_wr (sec := p.sec) (stackLo := p.stackLo) (sh := setShape p)
    (x := (p.arg.dst, p.arg.n)) (extra := stackBelow p.stackLo (E false).sp)
    (E := E) (T := T) (by rw [E1, E2]; exact hlow) (fun a ha => ⟨_, mo, ha⟩) _ h30' hE.run
    (fun b => (hpost b).1) w (fun b => ((hpost b).2.1).trans (h30' b)) (by rw [(hpost false).2.2.1, (hpost true).2.2.1])
    (fun a ha _ => by
      obtain ⟨j, hj, rfl⟩ := inbuf_iff ha
      rw [(hpost false).2.2.2.f j hj trivial, (hpost true).2.2.2.f j hj trivial])
  have post : ∀ b, (T b).regs.read 0 = p.arg.dst ∧
      readBytes (T b).mem p.arg.dst p.arg.n = List.replicate p.arg.n p.arg.c := by
    intro b
    refine ⟨(hpost b).2.2.1, ?_⟩
    unfold ChachaPolyCt.readBytes
    rw [show List.replicate p.arg.n p.arg.c = (List.range p.arg.n).map (fun _ => p.arg.c) by rw [List.map_const', List.length_range]]
    refine List.map_congr_left (fun j hj => ?_)
    exact (hpost b).2.2.2.f j (List.mem_range.mp hj) trivial
  have img : ∀ b, ImageLoaded (T b) := fun b =>
    imageLoaded_of (himg b) (w b) (fun a ha hg => (pres b).2.2.2.2.2.2.2.2.2.2.1 _ mo a ha (Q794.got_frozen a hg))
      (fun a ha => (pres b).2.2.2.2.2.2.2.2.1 _ mo a ha)
  have r1 := hr false
  have r2 := hr true
  have c1 := c.2 false
  have c2 := c.2 true
  have p1 := post false
  have p2 := post true
  have l := c.1
  rw [E1] at r1 c1 l
  rw [E2] at r2 c2
  exact ⟨T false, T true, tr, tr, r1, r2, ctTraceEquiv_of_clean hcl, img false, img true,
    (), l, ⟨c1.2, c1.1, p1⟩, ⟨c2.2, c2.1, p2⟩⟩

end Q783
end

section
/-!
# q772: musl's `strncmp`
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772

variable {k : State → State} {E : Bool → State} {Q : (Bool → State) → Prop}

/-- What the first `n` bytes of the two strings (with terminator) look like, from the first
index where the loop stops. -/
theorem take_iff (u v : List (BitVec 8)) (hu : ∀ b ∈ u, b ≠ 0#8) (hv : ∀ b ∈ v, b ≠ 0#8)
    (n i : Nat) (hin : i < n) (hiu : i ≤ u.length) (hiv : i ≤ v.length)
    (heq : ∀ j < i, sb u j = sb v j) (hstop : sb u i = sb v i → sb u i = 0#8 ∨ i + 1 = n) :
    sb u i = sb v i ↔ (u ++ [0#8]).take n = (v ++ [0#8]).take n := by
  have get : ∀ (w : List (BitVec 8)) j, j < n → j ≤ w.length →
      ((w ++ [0#8]).take n)[j]? = some (sb w j) := by
    intro w j hj hw
    rw [List.getElem?_take_of_lt hj]
    unfold sb
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega)]
    rfl
  constructor
  · intro h
    rcases hstop h with h0 | h1
    · have e1 : i = u.length := by
        refine Nat.le_antisymm hiu (Nat.le_of_not_lt fun c => sb_ne hu c h0)
      have e2 : i = v.length := by
        refine Nat.le_antisymm hiv (Nat.le_of_not_lt fun c => sb_ne hv c (h ▸ h0))
      have : u = v := by
        refine str_ext hu hv (fun j hj => ?_)
        rcases Nat.lt_or_ge j i with c | c
        · exact (heq j c).symm
        · have : j = i := by omega
          rw [this]; exact h.symm
      rw [this]
    · refine List.ext_getElem? (fun j => ?_)
      rcases Nat.lt_or_ge j n with c | c
      · rw [get u j c (by omega), get v j c (by omega)]
        rcases Nat.lt_or_ge j i with c' | c'
        · rw [heq j c']
        · have : j = i := by omega
          rw [this, h]
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  · intro h
    have := congrArg (fun l => l[i]?) h
    simp only [get u i hin hiu, get v i hin hiv] at this
    exact Option.some.inj this

theorem strncmp_loop (hE : Env E) (hc : ∀ b, Code (E b).mem)
    (h30 : ∀ b, (E b).regs.read 30 = (E false).regs.read 30)
    (a c : BitVec 64) (u v : List (BitVec 8)) (n : Nat) (hn : n < 2 ^ 64)
    (hu : ∀ b, CStrAt (E b).mem a u) (hv : ∀ b, CStrAt (E b).mem c v)
    (hQ : ∀ T res, CmpPost E res T →
      (res.setWidth 32 = 0#32 ↔ (u ++ [0#8]).take n = (v ++ [0#8]).take n) → Q T) :
    ∀ m i, i + m = u.length + 1 → i ≤ v.length → i ≤ u.length → i < n →
      (∀ j < i, sb u j = sb v j) →
      ∀ (R : Bool → RegFile) (ps : Bool → PState), Hi E R →
        (∀ b, (R b).read 0#5 = a) → (∀ b, (R b).read 1#5 = c) →
        (∀ b, (R b).read 2#5 = BitVec.ofNat 64 i) →
        (∀ b, (R b).read 6#5 = BitVec.ofNat 64 (n - 1)) →
        Reach k E (sts E R (fun b => (E b).vregs) (fun b => (E b).mem) 0x100da60#64 ps) Q := by
  intro m
  induction m with
  | zero => intro i h _ h'; omega
  | succ m ih =>
    intro i hmi hiv hiu hin heq R ps hHi h0 h1 h2 h6
    have ra : ∀ b, (E b).mem.read8 (a + BitVec.ofNat 64 i) = sb u i := fun b => cstr_byte (hu b) i hiu
    have rc : ∀ b, (E b).mem.read8 (c + BitVec.ofNat 64 i) = sb v i := fun b => cstr_byte (hv b) i hiv
    -- ldrb w4, [x0, x2]
    obtain ⟨R1, hR1⟩ : ∃ R1 : Bool → RegFile, R1 = fun b => (R b).write 4#5 (zb (sb u i)) := ⟨_, rfl⟩
    refine sLd hE hc 0xca60 .W32 .B8 4#5 (.RegOffset (.gpr 0#5) (.gpr 2#5) .UXTX 0)
      (a + BitVec.ofNat 64 i) none R1 0x100da64#64 rfl ⟨_, rfl⟩
      (fun b => by rw [am_reg _ _ (by decide) (by decide), h0 b, h2 b])
      (fun b => canReadN 1 _ (fun j hj => by
        have : j = 0 := by omega
        subst this
        rw [show a + BitVec.ofNat 64 i + BitVec.ofNat 64 0 = a + BitVec.ofNat 64 i from BitVec.add_zero _]
        exact (hu b).2.2.2 i hiu))
      (fun b => by simp only [hR1, wbR, ld_b, ra b]) (by decide) ?_
    have hHi1 : Hi E R1 := hR1 ▸ hHi.write _ _ (by decide)
    -- ldrb w5, [x1, x2]
    obtain ⟨R2, hR2⟩ : ∃ R2 : Bool → RegFile, R2 = fun b => (R1 b).write 5#5 (zb (sb v i)) := ⟨_, rfl⟩
    refine sLd hE hc 0xca64 .W32 .B8 5#5 (.RegOffset (.gpr 1#5) (.gpr 2#5) .UXTX 0)
      (c + BitVec.ofNat 64 i) none R2 0x100da68#64 rfl ⟨_, rfl⟩
      (fun b => by
        rw [am_reg _ _ (by decide) (by decide), hR1]
        simp only [rw_ne _ _ (show (1#5 == 4#5) = false by decide),
          rw_ne _ _ (show (2#5 == 4#5) = false by decide), h1 b, h2 b])
      (fun b => canReadN 1 _ (fun j hj => by
        have : j = 0 := by omega
        subst this
        rw [show c + BitVec.ofNat 64 i + BitVec.ofNat 64 0 = c + BitVec.ofNat 64 i from BitVec.add_zero _]
        exact (hv b).2.2.2 i hiv))
      (fun b => by simp only [hR2, wbR, ld_b, rc b]) (by decide) ?_
    have hHi2 : Hi E R2 := hR2 ▸ hHi1.write _ _ (by decide)
    have g4 : ∀ b, (R2 b).read 4#5 = zb (sb u i) := fun b => by
      rw [hR2, hR1]
      simp only [rw_ne _ _ (show (4#5 == 5#5) = false by decide), rw_same]
    have g5 : ∀ b, (R2 b).read 5#5 = zb (sb v i) := fun b => by rw [hR2]; exact rw_same _ _ _
    have g0 : ∀ b, (R2 b).read 0#5 = a := fun b => by
      rw [hR2, hR1]
      simp only [rw_ne _ _ (show (0#5 == 4#5) = false by decide),
        rw_ne _ _ (show (0#5 == 5#5) = false by decide), h0 b]
    have g1 : ∀ b, (R2 b).read 1#5 = c := fun b => by
      rw [hR2, hR1]
      simp only [rw_ne _ _ (show (1#5 == 4#5) = false by decide),
        rw_ne _ _ (show (1#5 == 5#5) = false by decide), h1 b]
    have g2 : ∀ b, (R2 b).read 2#5 = BitVec.ofNat 64 i := fun b => by
      rw [hR2, hR1]
      simp only [rw_ne _ _ (show (2#5 == 4#5) = false by decide),
        rw_ne _ _ (show (2#5 == 5#5) = false by decide), h2 b]
    have g6 : ∀ b, (R2 b).read 6#5 = BitVec.ofNat 64 (n - 1) := fun b => by
      rw [hR2, hR1]
      simp only [rw_ne _ _ (show (6#5 == 4#5) = false by decide),
        rw_ne _ _ (show (6#5 == 5#5) = false by decide), h6 b]
    -- cmp w5, #0
    obtain ⟨ps1, hps1⟩ : ∃ ps1 : Bool → PState,
        ps1 = fun _ => cmp32 ((sb v i).zeroExtend 32) 0#32 := ⟨_, rfl⟩
    refine sA hE hc 0xca68 (.addSubImm .W32 .SUBS .xzr (.gpr 5#5) 0#12 false) 0x100da6c#64 R2 ps1
      (fun b => (E b).vregs) rfl
      (fun b => by rw [x_cmpImm32 (by decide), g5 b, tr_zb, hps1]; rfl) ?_
    -- ccmp w4, w5, #0, ne
    obtain ⟨ps2, hps2⟩ : ∃ ps2 : Bool → PState, ps2 = fun _ =>
        if sb v i = 0#8 then PState.ofBits4 0#4
        else cmp32 ((sb u i).zeroExtend 32) ((sb v i).zeroExtend 32) := ⟨_, rfl⟩
    refine sA hE hc 0xca6c (.condCompareReg .W32 true (.gpr 4#5) (.gpr 5#5) 0#4 .NE) 0x100da70#64
      R2 ps2 (fun b => (E b).vregs) rfl
      (fun b => by
        refine (x_ccmp32 (by decide) (by decide) _ _ (ps2 b) ?_).trans rfl
        have : ConditionHolds .NE (ps1 b) = !decide (sb v i = 0#8) := by
          show (!(ps1 b).z) = _
          rw [hps1, cmp32_z]
          congr 1
          exact decide_eq_decide.mpr (zx32_inj _ 0#8)
        rw [this, g4 b, g5 b, tr_zb, tr_zb, hps2]
        by_cases h : sb v i = 0#8 <;> simp [h]) ?_
    -- the common exit `sub w0, w4, w5; ret`
    have exit : ∀ (R : Bool → RegFile) (ps : Bool → PState) (x y : BitVec 8), Hi E R →
        (∀ b, (R b).read 4#5 = zb x) → (∀ b, (R b).read 5#5 = zb y) →
        (x = y ↔ (u ++ [0#8]).take n = (v ++ [0#8]).take n) →
        Reach k E (sts E R (fun b => (E b).vregs) (fun b => (E b).mem) 0x100da88#64 ps) Q := by
      intro R ps x y hHi h4 h5 hxy
      obtain ⟨res, hres⟩ : ∃ res : BitVec 64, res = (x.zeroExtend 32 - y.zeroExtend 32).zeroExtend 64 :=
        ⟨_, rfl⟩
      obtain ⟨R', hR'⟩ : ∃ R' : Bool → RegFile, R' = fun b => (R b).write 0#5 res := ⟨_, rfl⟩
      refine sA hE hc 0xca88 (.addSubShift .W32 .SUB (.gpr 0#5) (.gpr 4#5) (.gpr 5#5) .LSL 0)
        0x100da8c#64 R' ps (fun b => (E b).vregs) rfl (fun b => ?_) ?_
      · rw [x_subReg32 (by decide) (by decide) (by decide), h4 b, h5 b, tr_zb, tr_zb, hR', hres]
        rfl
      have hHi' : Hi E R' := hR' ▸ hHi.write _ _ (by decide)
      refine cmp_ret hE hc h30 0xca8c R' ps res 0x100da8c#64 rfl hHi'
        (fun b => by rw [hR']; exact rw_same _ _ _) (fun T hT => hQ T res hT ?_)
      have e : res.setWidth 32 = x.zeroExtend 32 - y.zeroExtend 32 := by rw [hres]; exact tz32 _
      rw [e, zx32_sub_eq_zero]
      exact hxy
    have w4 : ∀ b, ((R2 b).read 4#5).truncate 32 = (sb u i).zeroExtend 32 := fun b => by
      rw [g4 b, tr_zb]
    -- cbz w4
    by_cases hz : sb u i = 0#8
    · refine sA hE hc 0xca70 (.cbz .W32 false (.gpr 4#5) 0x20#64) 0x100da90#64 R2 ps2
        (fun b => (E b).vregs) rfl
        (fun b => x_cbz32 (by decide) _ _ _ (by
          have : (((R2 b).read 4#5).truncate 32 == 0#32) = true := by rw [w4 b, hz]; rfl
          rw [this]; rfl)) ?_
      obtain ⟨R3, hR3⟩ : ∃ R3 : Bool → RegFile, R3 = fun b => (R2 b).write 4#5 0#64 := ⟨_, rfl⟩
      refine sA hE hc 0xca90 (.moveWide .W32 .MOVZ (.gpr 4#5) 0#16 0) 0x100da94#64 R3 ps2
        (fun b => (E b).vregs) rfl (fun b => by rw [x_movz0 _ (by decide), hR3]; rfl) ?_
      refine sA hE hc 0xca94 (.b 0xfffffffffffffff4#64) 0x100da88#64 R3 ps2
        (fun b => (E b).vregs) rfl (fun b => x_b _) ?_
      have hHi3 : Hi E R3 := hR3 ▸ hHi2.write _ _ (by decide)
      refine exit R3 ps2 0#8 (sb v i) hHi3 (fun b => by rw [hR3]; exact rw_same _ _ _)
        (fun b => by
          rw [hR3]
          simp only [rw_ne _ _ (show (5#5 == 4#5) = false by decide), g5 b]) ?_
      have := take_iff u v (hu false).2.1 (hv false).2.1 n i hin hiu hiv heq (fun _ => Or.inl hz)
      rwa [hz] at this
    refine sA hE hc 0xca70 (.cbz .W32 false (.gpr 4#5) 0x20#64) 0x100da74#64 R2 ps2
      (fun b => (E b).vregs) rfl
      (fun b => x_cbz32 (by decide) _ _ _ (by
        have : (((R2 b).read 4#5).truncate 32 == 0#32) = false := by
          rw [w4 b, beq_eq_false_iff_ne]
          intro h
          exact hz ((zx32_inj _ 0#8).mp h)
        rw [this]; rfl)) ?_
    -- cset w3, eq
    have zf : ∀ b, (ps2 b).z = decide (sb u i = sb v i) := fun b => by
      rw [hps2]
      show (if sb v i = 0#8 then PState.ofBits4 0#4 else _).z = _
      split
      · rename_i h
        have : sb u i ≠ sb v i := by rw [h]; exact hz
        simp only [this, decide_false]
        rfl
      · rw [cmp32_z]; exact decide_eq_decide.mpr (zx32_inj _ _)
    obtain ⟨R3, hR3⟩ : ∃ R3 : Bool → RegFile,
        R3 = fun b => (R2 b).write 3#5 (if sb u i = sb v i then 1#64 else 0#64) := ⟨_, rfl⟩
    refine sA hE hc 0xca74 (.condSelect .W32 .CSINC (.gpr 3#5) .xzr .xzr .NE) 0x100da78#64 R3 ps2
      (fun b => (E b).vregs) rfl
      (fun b => by
        refine (x_csinc32 (by decide) _ (if sb u i = sb v i then 1#64 else 0#64) ?_).trans
          (by rw [hR3]; rfl)
        have : ConditionHolds .NE (ps2 b) = !decide (sb u i = sb v i) := by
          show (!(ps2 b).z) = _
          rw [zf b]
        rw [this]
        by_cases h : sb u i = sb v i <;> simp [h]) ?_
    -- cmp x6, x2
    obtain ⟨ps3, hps3⟩ : ∃ ps3 : Bool → PState,
        ps3 = fun _ => cmp64 (BitVec.ofNat 64 (n - 1)) (BitVec.ofNat 64 i) := ⟨_, rfl⟩
    refine sA hE hc 0xca78 (.addSubShift .W64 .SUBS .xzr (.gpr 6#5) (.gpr 2#5) .LSL 0) 0x100da7c#64
      R3 ps3 (fun b => (E b).vregs) rfl
      (fun b => by
        rw [x_cmpReg (by decide) (by decide), hps3, hR3]
        simp only [rw_ne _ _ (show (6#5 == 3#5) = false by decide),
          rw_ne _ _ (show (2#5 == 3#5) = false by decide), g2 b, g6 b]
        rfl) ?_
    -- csel w3, w3, wzr, ne
    have ne1 : ∀ b, ConditionHolds .NE (ps3 b) = !decide (i + 1 = n) := fun b => by
      show (!(ps3 b).z) = _
      rw [hps3, cmp64_z]
      congr 1
      refine decide_eq_decide.mpr ⟨fun h => ?_, fun h => ?_⟩
      · have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at this
        omega
      · congr 1; omega
    obtain ⟨R4, hR4⟩ : ∃ R4 : Bool → RegFile, R4 = fun b => (R3 b).write 3#5
        (if sb u i = sb v i ∧ i + 1 ≠ n then 1#64 else 0#64) := ⟨_, rfl⟩
    refine sA hE hc 0xca7c (.condSelect .W32 .CSEL (.gpr 3#5) (.gpr 3#5) .xzr .NE) 0x100da80#64
      R4 ps3 (fun b => (E b).vregs) rfl
      (fun b => by
        refine (x_csel32 (by decide) (by decide) _
          (if sb u i = sb v i ∧ i + 1 ≠ n then 1#64 else 0#64) ?_).trans (by rw [hR4]; rfl)
        have : (R3 b).read 3#5 = (if sb u i = sb v i then 1#64 else 0#64) := by
          rw [hR3]; exact rw_same _ _ _
        rw [ne1 b, this]
        by_cases h : sb u i = sb v i <;> by_cases h' : i + 1 = n <;> simp [h, h']) ?_
    -- add x2, x2, #1
    obtain ⟨R5, hR5⟩ : ∃ R5 : Bool → RegFile,
        R5 = fun b => (R4 b).write 2#5 (BitVec.ofNat 64 (i + 1)) := ⟨_, rfl⟩
    refine sA hE hc 0xca80 (.addSubImm .W64 .ADD (.gpr 2#5) (.gpr 2#5) 1#12 false) 0x100da84#64
      R5 ps3 (fun b => (E b).vregs) rfl (fun b => ?_) ?_
    · rw [x_addImm (by decide) (by decide)]
      have e2 : (R4 b).read 2#5 = BitVec.ofNat 64 i := by
        rw [hR4, hR3]
        simp only [rw_ne _ _ (show (2#5 == 3#5) = false by decide), g2 b]
      rw [e2, hR5, show (BitVec.zeroExtend 64 (1#12)) = BitVec.ofNat 64 1 from rfl,
        ← BitVec.ofNat_add]
      rfl
    have hHi5 : Hi E R5 :=
      hR5 ▸ (hR4 ▸ (hR3 ▸ hHi2.write _ _ (by decide) : Hi E R3).write _ _ (by decide)
        : Hi E R4).write _ _ (by decide)
    have keep : ∀ (j : BitVec 5), (j == 2#5) = false → (j == 3#5) = false →
        ∀ b, (R5 b).read j = (R2 b).read j := fun j h2' h3' b => by
      rw [hR5, hR4, hR3]
      simp only [rw_ne _ _ h2', rw_ne _ _ h3']
    have k4 : ∀ b, (R5 b).read 4#5 = zb (sb u i) := fun b => by
      rw [keep _ (by decide) (by decide), g4 b]
    have k5 : ∀ b, (R5 b).read 5#5 = zb (sb v i) := fun b => by
      rw [keep _ (by decide) (by decide), g5 b]
    have w3 : ∀ b, ((R5 b).read 3#5).truncate 32
        = (if sb u i = sb v i ∧ i + 1 ≠ n then 1#32 else 0#32) := fun b => by
      have : (R5 b).read 3#5 = (if sb u i = sb v i ∧ i + 1 ≠ n then 1#64 else 0#64) := by
        rw [hR5, hR4]
        simp only [rw_ne _ _ (show (3#5 == 2#5) = false by decide), rw_same]
      rw [this]
      split <;> rfl
    -- cbnz w3
    by_cases hcont : sb u i = sb v i ∧ i + 1 ≠ n
    · refine sA hE hc 0xca84 (.cbz .W32 true (.gpr 3#5) 0xffffffffffffffdc#64) 0x100da60#64 R5 ps3
        (fun b => (E b).vregs) rfl
        (fun b => x_cbz32 (by decide) _ _ _ (by
          have : (((R5 b).read 3#5).truncate 32 == 0#32) = false := by
            rw [w3 b, if_pos hcont]; rfl
          rw [this]; rfl)) ?_
      obtain ⟨he, hne⟩ := hcont
      have hiv' : i < v.length := by
        refine Nat.lt_of_le_of_ne hiv (fun h => hz ?_)
        rw [he, h]; exact sb_len v
      have hiu' : i < u.length := by
        refine Nat.lt_of_le_of_ne hiu (fun h => hz ?_)
        rw [h]; exact sb_len u
      exact ih (i + 1) (by omega) hiv' hiu' (by omega) (fun j hj => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
        · exact heq j h
        · exact he) R5 ps3 hHi5
        (fun b => by rw [keep _ (by decide) (by decide), g0 b])
        (fun b => by rw [keep _ (by decide) (by decide), g1 b])
        (fun b => by rw [hR5]; exact rw_same _ _ _)
        (fun b => by rw [keep _ (by decide) (by decide), g6 b])
    · refine sA hE hc 0xca84 (.cbz .W32 true (.gpr 3#5) 0xffffffffffffffdc#64) 0x100da88#64 R5 ps3
        (fun b => (E b).vregs) rfl
        (fun b => x_cbz32 (by decide) _ _ _ (by
          have : (((R5 b).read 3#5).truncate 32 == 0#32) = true := by
            rw [w3 b, if_neg hcont]; rfl
          rw [this]; rfl)) ?_
      refine exit R5 ps3 (sb u i) (sb v i) hHi5 k4 k5 ?_
      refine take_iff u v (hu false).2.1 (hv false).2.1 n i hin hiu hiv heq (fun he => Or.inr ?_)
      exact Classical.byContradiction fun h => hcont ⟨he, h⟩

theorem returnSites_strncmp : returnSites strncmpAddr
    = [0x100176c#64, 0x1001784#64, 0x100179c#64, 0x10017b4#64, 0x10017cc#64, 0x10017e4#64,
      0x10017fc#64, 0x1001814#64, 0x100182c#64, 0x1001844#64, 0x100185c#64, 0x1001874#64,
      0x100188c#64, 0x10018a4#64, 0x10018bc#64, 0x10018d8#64] := by decide +kernel

theorem strncmp_lo : ∀ r ∈ returnSites strncmpAddr, r.toNat < 0x100d670 ∨ 0x100daa0 ≤ r.toNat := by
  rw [returnSites_strncmp]; simp

theorem strncmpOk (k : State → State) :
    PlainCall (kernelProgram k) strncmpAddr (strShape 3)
      (fun p s => StrPre p s ∧ p.arg.n < 2 ^ 64) (strSecOut 3)
      (fun p s₀ s => ∀ u v, CStrAt s₀.mem p.arg.a u → CStrAt s₀.mem p.arg.b v →
        (retInt s = 0#32 ↔ (u ++ [0#8]).take p.arg.n = (v ++ [0#8]).take p.arg.n)) := by
  refine Q794.plainCall_of_runs k ?_
  intro p s1 s2 hpc1 hrun1 hi1 hi2 _ _ h1 h2 hlow
  obtain ⟨hdit1, -, hra1, ⟨hpre1, hs1, hn⟩⟩ := h1
  obtain ⟨hdit2, -, -, ⟨hpre2, hs2, -⟩⟩ := h2
  have h30s : ¬ p.sec.regs 30 := hpre1.2.2.2.2.2.1
  obtain ⟨E, E1, E2, hE, hcode, himg, hpc, h30⟩ :=
    mkRun hrun1 hlow hpc1 hdit1 hdit2 hra1 h30s strncmp_lo hi1 hi2
  have args : ∀ s : State, PlainPre p.sec p.stackLo (strShape 3 p) s →
      s.regs.read 0#5 = p.arg.a ∧ s.regs.read 1#5 = p.arg.b ∧
        s.regs.read 2#5 = BitVec.ofNat 64 p.arg.n := by
    intro s h
    obtain ⟨ha, -⟩ := h
    have x : ∀ i : Nat, (hi : i < 3) → s.regs.read (BitVec.ofNat 5 i) = (strShape 3 p).args[i]'hi :=
      fun i hi => ha.1 i hi (by omega)
    exact ⟨x 0 (by omega), x 1 (by omega), x 2 (by omega)⟩
  obtain ⟨⟨u, hu, hup⟩, ⟨v, hv, hvp⟩⟩ := hs1
  obtain ⟨⟨u2, hu2, -⟩, ⟨v2, hv2, -⟩⟩ := hs2
  have hu' : ∀ b, CStrAt (E b).mem p.arg.a u := by
    intro b; cases b
    · rw [E1]; exact hu
    · rw [E2]; exact cstr_pair hlow hu hup hu2
  have hv' : ∀ b, CStrAt (E b).mem p.arg.b v := by
    intro b; cases b
    · rw [E1]; exact hv
    · rw [E2]; exact cstr_pair hlow hv hvp hv2
  have hx : ∀ b, (E b).regs.read 0#5 = p.arg.a ∧ (E b).regs.read 1#5 = p.arg.b ∧
      (E b).regs.read 2#5 = BitVec.ofNat 64 p.arg.n := by
    intro b; cases b
    · rw [E1]; exact args _ hpre1
    · rw [E2]; exact args _ hpre2
  have h30' : ∀ b, (E b).regs.read 30 = (E false).regs.read 30 := by
    intro b; cases b
    · rfl
    · exact h30.symm
  have main : Reach k E E (fun T => ∃ res, CmpPost E res T ∧
      (res.setWidth 32 = 0#32 ↔ (u ++ [0#8]).take p.arg.n = (v ++ [0#8]).take p.arg.n)) := by
    have e0 : E = sts E (fun b => (E b).regs) (fun b => (E b).vregs) (fun b => (E b).mem)
        0x100da54#64 (fun b => (E b).pstate) := by
      funext b
      simp only [sts, st]
      rw [show (0x100da54#64 : BitVec 64) = (E b).pc from (hpc b).symm]
    refine Eq.subst (motive := fun S => Reach k E S _) e0.symm ?_
    have hHi0 : Hi E (fun b => (E b).regs) := fun _ _ _ => rfl
    by_cases hz : p.arg.n = 0
    · refine sA hE hcode 0xca54 (.cbz .W64 false (.gpr 2#5) 0x44#64) 0x100da98#64
        (fun b => (E b).regs) (fun b => (E b).pstate) (fun b => (E b).vregs) rfl
        (fun b => x_cbz64 (by decide) _ _ _ (by rw [(hx b).2.2, hz]; rfl)) ?_
      obtain ⟨R1, hR1⟩ : ∃ R1 : Bool → RegFile, R1 = fun b => (E b).regs.write 0#5 0#64 := ⟨_, rfl⟩
      refine sA hE hcode 0xca98 (.moveWide .W32 .MOVZ (.gpr 0#5) 0#16 0) 0x100da9c#64 R1
        (fun b => (E b).pstate) (fun b => (E b).vregs) rfl
        (fun b => by rw [x_movz0 _ (by decide), hR1]; rfl) ?_
      refine sA hE hcode 0xca9c (.b 0xfffffffffffffff0#64) 0x100da8c#64 R1
        (fun b => (E b).pstate) (fun b => (E b).vregs) rfl (fun b => x_b _) ?_
      have hHi1 : Hi E R1 := hR1 ▸ Hi.write hHi0 _ _ (by decide)
      refine cmp_ret hE hcode h30' 0xca8c R1 (fun b => (E b).pstate) 0#64 0x100da8c#64 rfl hHi1
        (fun b => by rw [hR1]; exact rw_same _ _ _) (fun T hT => ⟨0#64, hT, ?_⟩)
      rw [hz]
      exact iff_of_true rfl rfl
    · refine sA hE hcode 0xca54 (.cbz .W64 false (.gpr 2#5) 0x44#64) 0x100da58#64
        (fun b => (E b).regs) (fun b => (E b).pstate) (fun b => (E b).vregs) rfl
        (fun b => x_cbz64 (by decide) _ _ _ (by
          have : ((E b).regs.read 2#5 == 0#64) = false := by
            rw [(hx b).2.2, beq_eq_false_iff_ne]
            intro h
            have := congrArg BitVec.toNat h
            simp only [BitVec.toNat_ofNat] at this
            omega
          rw [this]; rfl)) ?_
      obtain ⟨R1, hR1⟩ : ∃ R1 : Bool → RegFile,
          R1 = fun b => (E b).regs.write 6#5 (BitVec.ofNat 64 (p.arg.n - 1)) := ⟨_, rfl⟩
      refine sA hE hcode 0xca58 (.addSubImm .W64 .SUB (.gpr 6#5) (.gpr 2#5) 1#12 false)
        0x100da5c#64 R1 (fun b => (E b).pstate) (fun b => (E b).vregs) rfl
        (fun b => by
          rw [x_subImm (by decide) (by decide), (hx b).2.2, hR1]
          have : BitVec.ofNat 64 p.arg.n - BitVec.zeroExtend 64 (1#12)
              = BitVec.ofNat 64 (p.arg.n - 1) := by
            rw [show BitVec.zeroExtend 64 (1#12) = BitVec.ofNat 64 1 from rfl]
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
            omega
          rw [this]
          rfl) ?_
      obtain ⟨R2, hR2⟩ : ∃ R2 : Bool → RegFile, R2 = fun b => (R1 b).write 2#5 0#64 := ⟨_, rfl⟩
      refine sA hE hcode 0xca5c (.moveWide .W64 .MOVZ (.gpr 2#5) 0#16 0) 0x100da60#64 R2
        (fun b => (E b).pstate) (fun b => (E b).vregs) rfl
        (fun b => by rw [x_movz0 _ (by decide), hR2]; rfl) ?_
      have hHi2 : Hi E R2 :=
        hR2 ▸ (hR1 ▸ Hi.write hHi0 _ _ (by decide) : Hi E R1).write _ _ (by decide)
      refine strncmp_loop hE hcode h30' p.arg.a p.arg.b u v p.arg.n hn hu' hv'
        (fun T res h1 h2 => ⟨res, h1, h2⟩) (u.length + 1) 0 (by omega) (by omega) (by omega)
        (by omega) (fun j hj => absurd hj (by omega)) R2 (fun b => (E b).pstate) hHi2
        (fun b => by
          rw [hR2, hR1]
          simp only [rw_ne _ _ (show (0#5 == 2#5) = false by decide),
            rw_ne _ _ (show (0#5 == 6#5) = false by decide), (hx b).1])
        (fun b => by
          rw [hR2, hR1]
          simp only [rw_ne _ _ (show (1#5 == 2#5) = false by decide),
            rw_ne _ _ (show (1#5 == 6#5) = false by decide), (hx b).2.1])
        (fun b => by rw [hR2]; exact rw_same _ _ _)
        (fun b => by
          rw [hR2, hR1]
          simp only [rw_ne _ _ (show (6#5 == 2#5) = false by decide), rw_same])
  obtain ⟨tr, T, hr, hcl, res, ⟨hf, hm, hp, h0⟩, hres⟩ := main (fun _ => Nat.le_refl _)
  have c := close_pure (sec := p.sec) (stackLo := p.stackLo) (sh := strShape 3 p)
    (pubRet := fun i => i = 0#5) (E := E) (T := T) (by rw [E1, E2]; exact hlow) _ h30' hE.run hf hm hp
    (fun i _ hi => by rw [hi, h0, h0])
  have r1 := hr false
  have r2 := hr true
  have post : ∀ b, ∀ u' v', CStrAt (E b).mem p.arg.a u' → CStrAt (E b).mem p.arg.b v' →
      (retInt (T b) = 0#32 ↔ (u' ++ [0#8]).take p.arg.n = (v' ++ [0#8]).take p.arg.n) := by
    intro b u' v' a1 a2
    rw [cstr_unique a1 (hu' b), cstr_unique a2 (hv' b)]
    have : retInt (T b) = res.setWidth 32 := by
      show ((T b).regs.read 0).setWidth 32 = _
      rw [show (0 : BitVec 5) = 0#5 from rfl, h0 b]
    rw [this]; exact hres
  have img : ∀ w, ImageLoaded (T w) := fun w => by
    have h := himg w
    unfold ImageLoaded at h ⊢
    rw [hm w]; exact h
  have c1 := c.2 false
  have c2 := c.2 true
  have p1 := post false
  have p2 := post true
  have l := c.1
  rw [E1] at r1 c1 p1 l
  rw [E2] at r2 c2 p2
  exact ⟨T false, T true, tr, tr, r1, r2, ctTraceEquiv_of_clean hcl, img false, img true,
    (), l, ⟨c1.2, c1.1, p1⟩, ⟨c2.2, c2.1, p2⟩⟩

end Q772
end

section
open Arm64 ChachaPolyCt

namespace Q783

theorem memOk : ∀ k, KernelOk k → MemOk (kernelProgram k) := fun k _ =>
  ⟨Q772.memcpyOk k, Q783.memmoveOk k, Q783.memsetOk k, Q772.strcmpOk k, Q772.strncmpOk k⟩

end Q783
end

open ChachaPolyCt in
theorem solution :
    ∀ k, KernelOk k → MemOk (kernelProgram k) :=
  @Q783.memOk
