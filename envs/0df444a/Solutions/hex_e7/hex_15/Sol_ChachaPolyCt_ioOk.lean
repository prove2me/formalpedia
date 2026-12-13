-- Prove2me | solution 1 for ChachaPolyCt.ioOk
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T18:19:21.497797+00:00
-- url     : https://prove2.me/submissions/863db832-dec0-48ef-883f-ccf902ccbdd1

import Definitions.hex_44.hex_4c.Def_ChachaPolyCt_Sys

section
section
/-!
# Shared lemmas for M3 and M5 (q770): determinism, runs, instruction fetch
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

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

/-- To prove a `CtRun` over `kernelProgram k` it is enough to exhibit, for the two entry states, one
run each, and prove the relational and functional clauses of those two runs. -/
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

theorem toNat_add_ofNat (x : BitVec 64) (i : Nat) (h : x.toNat + i < 2 ^ 64) :
    (x + BitVec.ofNat 64 i).toNat = x.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega),
    Nat.mod_eq_of_lt h]

/-- The code segment as `m` holds it. Preserved by every write outside `[0x1001000, 0x100f000)`. -/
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

/-- Fetch from a memory holding the code: `a = 0x1001000 + o`. -/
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

end Q770

end
end

section
section
/-!
# Symbolic execution lemmas for the system-call and exit paths (q770)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q770

/-! ## Memory -/

theorem read8_write8 (m : Memory) (a b : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).read8 b = if b = a then v else m.read8 b := by
  unfold Mem.write8 Mem.read8
  by_cases h : b = a <;> simp [h]

theorem perm_write8 (m : Memory) (a b : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).perm b = m.perm b := by
  unfold Mem.write8 Mem.perm
  by_cases h : b = a
  · subst h
    simp only [if_true]
    cases hc : m.cells b with
    | none => rfl
    | some x =>
      obtain ⟨y, z⟩ := x
      cases y <;> rfl
  · simp [h]

theorem vmMeta_write8 (m : Memory) (a b : BitVec 64) (v : BitVec 8) (h : m.metaReadable a = true) :
    (m.write8 a v).vmMeta b = m.vmMeta b := by
  unfold Mem.write8 Mem.vmMeta
  by_cases hb : b = a
  · subst hb
    simp only [if_true]
    unfold Mem.metaReadable at h
    cases hc : m.cells b with
    | none => rfl
    | some x =>
      obtain ⟨y, z⟩ := x
      cases y with
      | none => rfl
      | some pv =>
        obtain ⟨p, ⟨lf, an⟩⟩ := pv
        rw [hc] at h
        have : lf = false := by
          cases lf
          · rfl
          · exact absurd h (by simp [VmMeta.readable])
        subst this
        rfl
  · simp [hb]

theorem metaReadable_eq (m m' : Memory) (a : BitVec 64) (h : m'.vmMeta a = m.vmMeta a) :
    m'.metaReadable a = m.metaReadable a := by
  unfold Mem.vmMeta at h
  unfold Mem.metaReadable
  revert h
  rcases m'.cells a with _ | ⟨_ | ⟨p1, v1⟩, b1⟩ <;>
  rcases m.cells a with _ | ⟨_ | ⟨p2, v2⟩, b2⟩ <;> intro h <;>
  first
    | rfl
    | (cases h; rfl)
    | exact absurd h (by simp)

/-- `m` differs from `m₀` only in bytes of `F`; permissions and metadata are those of `m₀`. -/
def Inv (F : BitVec 64 → Prop) (m₀ m : Memory) : Prop :=
  (∀ a, m.perm a = m₀.perm a) ∧ (∀ a, m.vmMeta a = m₀.vmMeta a) ∧
  (∀ a, ¬ F a → m.read8 a = m₀.read8 a)

theorem Inv.refl (F : BitVec 64 → Prop) (m : Memory) : Inv F m m :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

theorem Inv.write8 {F : BitVec 64 → Prop} {m₀ m : Memory} (h : Inv F m₀ m)
    (hF : ∀ a, F a → IsRw m₀ a) (a : BitVec 64) (v : BitVec 8) (ha : F a) :
    Inv F m₀ (m.write8 a v) := by
  have hr : m.metaReadable a = true := by
    rw [metaReadable_eq m₀ m a (h.2.1 a)]; exact (hF a ha).2
  refine ⟨fun b => ?_, fun b => ?_, fun b hb => ?_⟩
  · rw [perm_write8]; exact h.1 b
  · rw [vmMeta_write8 _ _ _ _ hr]; exact h.2.1 b
  · rw [read8_write8, if_neg (fun e => hb (by rw [e]; exact ha))]; exact h.2.2 b hb

theorem Inv.write64 {F : BitVec 64 → Prop} {m₀ m : Memory} (h : Inv F m₀ m)
    (hF : ∀ a, F a → IsRw m₀ a) (a : BitVec 64) (v : BitVec 64)
    (ha : ∀ i, i < 8 → F (a + BitVec.ofNat 64 i)) :
    Inv F m₀ (m.write64 a v) := by
  unfold Mem.write64
  exact ((((((((h.write8 hF _ _ (ha 0 (by omega))).write8 hF _ _ (ha 1 (by omega))).write8 hF _ _
    (ha 2 (by omega))).write8 hF _ _ (ha 3 (by omega))).write8 hF _ _ (ha 4 (by omega))).write8 hF _ _
    (ha 5 (by omega))).write8 hF _ _ (ha 6 (by omega))).write8 hF _ _ (ha 7 (by omega)))

theorem add_one_ofNat (a : BitVec 64) (j : Nat) :
    a + 1#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (j + 1) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add, BitVec.add_comm (1#64)]

theorem Inv.writeBytes {F : BitVec 64 → Prop} {m₀ m : Memory} (h : Inv F m₀ m)
    (hF : ∀ a, F a → IsRw m₀ a) (a : BitVec 64) (l : List (BitVec 8))
    (ha : ∀ i, i < l.length → F (a + BitVec.ofNat 64 i)) :
    Inv F m₀ (m.writeBytes a l) := by
  induction l generalizing a m with
  | nil => exact h
  | cons x l ih =>
    refine ih (h.write8 hF a x ?_) (a + 1#64) (fun i hi => ?_)
    · have := ha 0 (by simp)
      simpa using this
    · rw [add_one_ofNat]; exact ha (i + 1) (by simpa using hi)

theorem allPerm_of (m : Memory) (p : Option Perm → Bool) (a : BitVec 64) (n : Nat)
    (h : ∀ i, i < n → p (m.perm (a + BitVec.ofNat 64 i)) = true) : m.allPerm p a n = true := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    unfold Mem.allPerm
    have h0 := h 0 (by omega)
    rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero _] at h0
    rw [h0, ih (a + 1#64) (fun i hi => by rw [add_one_ofNat]; exact h (i + 1) (by omega))]
    rfl

theorem allMeta_of (m : Memory) (a : BitVec 64) (n : Nat)
    (h : ∀ i, i < n → m.metaReadable (a + BitVec.ofNat 64 i) = true) :
    m.allMetaReadable a n = true := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    unfold Mem.allMetaReadable
    have h0 := h 0 (by omega)
    rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero _] at h0
    rw [h0, ih (a + 1#64) (fun i hi => by rw [add_one_ofNat]; exact h (i + 1) (by omega))]
    rfl

theorem Inv.canWrite {F : BitVec 64 → Prop} {m₀ m : Memory} (h : Inv F m₀ m) (a : BitVec 64)
    (n : Nat) (ha : ∀ i, i < n → IsRw m₀ (a + BitVec.ofNat 64 i)) : m.canWrite a n = true := by
  refine allPerm_of _ _ _ _ (fun i hi => ?_)
  rw [h.1, (ha i hi).1]; rfl

theorem Inv.canRead {F : BitVec 64 → Prop} {m₀ m : Memory} (h : Inv F m₀ m) (a : BitVec 64)
    (n : Nat) (ha : ∀ i, i < n → IsReadable m₀ (a + BitVec.ofNat 64 i)) : m.canRead a n = true := by
  unfold Mem.canRead
  rw [allPerm_of _ _ _ _ (fun i hi => ?_), allMeta_of _ _ _ (fun i hi => ?_)]
  · rfl
  · rw [metaReadable_eq m₀ m _ (h.2.1 _)]; exact (ha i hi).2
  · obtain ⟨⟨p, hp, hr⟩, _⟩ := ha i hi
    rw [h.1, hp]; exact hr

theorem IsRw.readable {m : Memory} {a : BitVec 64} (h : IsRw m a) : IsReadable m a :=
  ⟨⟨Perm.rw, h.1, rfl⟩, h.2⟩

theorem Inv.code {F : BitVec 64 → Prop} {m₀ m : Memory} (h : Inv F m₀ m)
    (hF : ∀ a, F a → IsRw m₀ a) (hc : Code m₀) : Code m := by
  intro i hi
  have c := hc i hi
  refine ⟨by rw [h.1]; exact c.1, ?_⟩
  rw [h.2.2 _ (fun f => ?_)]
  · exact c.2
  · have := (hF _ f).1
    rw [c.1] at this
    exact absurd this (by decide)

theorem Inv.image {F : BitVec 64 → Prop} {m₀ : Memory} {s s' : State} (h : Inv F m₀ s'.mem)
    (hF : ∀ a, F a → IsRw m₀ a) (hG : ∀ a, F a → ¬ InGot a) (hs : s.mem = m₀)
    (hI : ImageLoaded s) : ImageLoaded s' := by
  subst hs
  refine ⟨fun r hr hfr i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨p, mr, rd⟩ := hI.1 r hr hfr i hi
    refine ⟨by rw [h.1]; exact p, by rw [metaReadable_eq s.mem _ _ (h.2.1 _)]; exact mr, ?_⟩
    rw [h.2.2 _ (fun f => ?_)]
    · exact rd
    · have := (hF _ f).1
      rw [p] at this
      rw [Option.some.inj this] at hfr
      exact absurd hfr (by decide)
  · obtain ⟨p, mr, rd⟩ := hI.2 i hi
    refine ⟨by rw [h.1]; exact p, by rw [metaReadable_eq s.mem _ _ (h.2.1 _)]; exact mr, ?_⟩
    rw [h.2.2 _ (fun f => hG _ f ?_)]
    · exact rd
    · have hg : gotLen = 0x68 := rfl
      have hga : gotAddr.toNat = 0x100fe10 := rfl
      unfold InGot
      rw [toNat_add_ofNat _ _ (by omega)]
      omega

/-! ## 64-bit loads after stores -/

theorem add_ofNat_inj (a : BitVec 64) (i j : Nat) (hi : i < 2 ^ 64) (hj : j < 2 ^ 64) :
    a + BitVec.ofNat 64 i = a + BitVec.ofNat 64 j ↔ i = j := by
  rw [BitVec.add_right_inj]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simpa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using this
  · intro h; rw [h]

theorem concat_extract (v : BitVec 64) :
    v.extractLsb' 56 8 ++ v.extractLsb' 48 8 ++ v.extractLsb' 40 8 ++ v.extractLsb' 32 8 ++
    v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  rcases (by omega : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨
      (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ (56 ≤ i ∧ i < 64)) with
    h | h | h | h | h | h | h | h
  all_goals
    repeat' (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])
    rw [decide_eq_true (by omega), Bool.true_and]
    congr 1
    omega

theorem read64_write64_same (m : Memory) (a v : BitVec 64) : (m.write64 a v).read64 a = v := by
  have key : ∀ i, i < 8 → (m.write64 a v).read8 (a + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8 := by
    intro i hi
    unfold Mem.write64
    simp (disch := omega) only [read8_write8, add_ofNat_inj,
      show ∀ n : Nat, (a + (n : BitVec 64)) = a + BitVec.ofNat 64 n from fun _ => rfl]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
      h | h | h | h | h | h | h | h <;> subst h <;> simp
  unfold Mem.read64
  simp only []
  rw [show (0#64) = BitVec.ofNat 64 0 from rfl, show (1#64) = BitVec.ofNat 64 1 from rfl,
    show (2#64) = BitVec.ofNat 64 2 from rfl, show (3#64) = BitVec.ofNat 64 3 from rfl,
    show (4#64) = BitVec.ofNat 64 4 from rfl, show (5#64) = BitVec.ofNat 64 5 from rfl,
    show (6#64) = BitVec.ofNat 64 6 from rfl, show (7#64) = BitVec.ofNat 64 7 from rfl,
    key 0 (by omega), key 1 (by omega), key 2 (by omega), key 3 (by omega), key 4 (by omega),
    key 5 (by omega), key 6 (by omega), key 7 (by omega)]
  exact concat_extract v

theorem read8_write64_other (m : Memory) (b w x : BitVec 64)
    (h : ∀ j, j < 8 → x ≠ b + BitVec.ofNat 64 j) : (m.write64 b w).read8 x = m.read8 x := by
  unfold Mem.write64
  simp only [read8_write8]
  rw [if_neg (h 7 (by omega)), if_neg (h 6 (by omega)), if_neg (h 5 (by omega)),
    if_neg (h 4 (by omega)), if_neg (h 3 (by omega)), if_neg (h 2 (by omega)),
    if_neg (h 1 (by omega)), if_neg (h 0 (by omega))]

theorem read64_congr (m m' : Memory) (a : BitVec 64)
    (h : ∀ i, i < 8 → m'.read8 (a + BitVec.ofNat 64 i) = m.read8 (a + BitVec.ofNat 64 i)) :
    m'.read64 a = m.read64 a := by
  unfold Mem.read64
  simp only []
  rw [show (0#64) = BitVec.ofNat 64 0 from rfl, show (1#64) = BitVec.ofNat 64 1 from rfl,
    show (2#64) = BitVec.ofNat 64 2 from rfl, show (3#64) = BitVec.ofNat 64 3 from rfl,
    show (4#64) = BitVec.ofNat 64 4 from rfl, show (5#64) = BitVec.ofNat 64 5 from rfl,
    show (6#64) = BitVec.ofNat 64 6 from rfl, show (7#64) = BitVec.ofNat 64 7 from rfl,
    h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega),
    h 5 (by omega), h 6 (by omega), h 7 (by omega)]

theorem read64_write64_disj (m : Memory) (a b w : BitVec 64)
    (h : ∀ i, i < 8 → ∀ j, j < 8 → a + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j) :
    (m.write64 b w).read64 a = m.read64 a :=
  read64_congr _ _ _ (fun i hi => read8_write64_other _ _ _ _ (h i hi))

/-- Distinct 8-byte slots at offsets `p`, `q` from `sp` (offsets as 64-bit words). -/
theorem slot_ne (sp p q : BitVec 64)
    (h : p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat)
    (hp : p.toNat + 8 ≤ 2 ^ 64) (hq : q.toNat + 8 ≤ 2 ^ 64) :
    ∀ i, i < 8 → ∀ j, j < 8 → sp + p + BitVec.ofNat 64 i ≠ sp + q + BitVec.ofNat 64 j := by
  intro i hi j hj e
  rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_right_inj] at e
  have := congrArg BitVec.toNat e
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at *
  omega

/-! ## States -/

def mk (e : State) (r : BitVec 5 → BitVec 64) (sp pc : BitVec 64) (ps : PState) (m : Memory) :
    State :=
  { e with regs := ⟨r⟩, sp := sp, pc := pc, pstate := ps, mem := m }

def upd (r : BitVec 5 → BitVec 64) (i : BitVec 5) (v : BitVec 64) : BitVec 5 → BitVec 64 :=
  fun j => if j = i then v else r j

variable (k : State → State) (e : State)

/-- The stop of a nested run: the call's return, or a state above the entry stack pointer or in
`main` (`StaysNested`); the runs built here never meet the last two. -/
def NStop (e u : State) : Prop := CallStop e u ∨ e.sp.toNat < u.sp.toNat ∨ InMain u.pc

/-- The run from `s`, stopping at the call's return (or at a non-nested state). -/
abbrev Run (s s' : State) (tr : List Effect) : Prop :=
  RunTo (kernelProgram k) (NStop e) s s' tr

/-- A nested run that ends at the call's return is the call's run. -/
theorem Run.call {s v : State} {tr : List Effect} (h : Run k e s v tr) (hv : CallStop e v) :
    RunTo (kernelProgram k) (CallStop e) s v tr := by
  induction h with
  | here _ => exact .here hv
  | step hc hs _ ih => exact .step (fun h => hc (Or.inl h)) hs (ih hv)

/-- A nested run from the entry state to the call's return gives `StaysNested`. -/
theorem Run.nested {v : State} {tr : List Effect} (h : Run k e e v tr) (hv : CallStop e v) :
    StaysNested (kernelProgram k) e := by
  intro v' tr' h'
  obtain ⟨rfl, rfl⟩ := runTo_det k (Run.call k e h hv) h'
  exact h

/-- The stack pointer `sp` is at or below the entry one (a structure, so that `assumption` finds it
without unfolding). -/
structure SpLe (e : State) (sp : BitVec 64) : Prop where
  le : sp.toNat ≤ e.sp.toNat

/-- Stack pointers below the entry one. -/
theorem nb_sub (sp0 c : BitVec 64) (n : Nat) (hlo : n ≤ sp0.toNat) (hc : 2 ^ 64 - n ≤ c.toNat) :
    (sp0 + c).toNat ≤ sp0.toNat := by
  rw [BitVec.toNat_add]
  have := c.isLt
  omega

/-- The facts about the entry state every path uses. -/
structure Entry : Prop where
  run : e.status = .Running
  dit : e.dit = true
  ret : (e.regs.read 30).toNat < 0x100b000

variable {k e}

theorem go {r r' : BitVec 5 → BitVec 64} {sp sp' pc pc' : BitVec 64} {ps ps' : PState}
    {m m' : Memory} {s' : State} {tr eff : List Effect} (he : Entry e) (o : Nat) (inst : Instr)
    (hc : Code m) (hpc : pc = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000 ∧ o % 4 = 0 ∧ 0xa000 ≤ o)
    (hdec : decode (word o) = some inst) (hns : inst ≠ .system false 0#16)
    (hex : execInstPure inst (mk e r sp pc ps m) = mk e r' sp' pc' ps' m')
    (heff : instEffects (mk e r sp pc ps m) (mk e r' sp' pc' ps' m') inst = eff)
    (hrest : Run k e (mk e r' sp' pc' ps' m') s' tr) (hspn : SpLe e sp := by assumption) :
    Run k e (mk e r sp pc ps m) s' (.pc pc :: eff ++ tr) := by
  have hf : (kernelProgram k).fetchMem m pc = some inst := by
    rw [fetch _ hc pc o hpc ho.1 ho.2.1, hdec]
  have hstop : ¬ NStop e (mk e r sp pc ps m) := by
    rintro ((⟨_, h, _⟩ | ⟨c, h⟩ | ⟨c, h⟩) | h | h)
    · have h' : pc = e.regs.read 30 := h
      have := he.ret
      rw [← h', hpc, BitVec.toNat_ofNat] at this
      omega
    · have h' : e.status = .Exited c := h
      rw [he.run] at h'; cases h'
    · have h' : e.status = .Signaled c := h
      rw [he.run] at h'; cases h'
    · exact absurd h (Nat.not_lt.2 hspn.le)
    · have h' : InMain pc := h
      unfold InMain at h'
      rw [hpc, BitVec.toNat_ofNat] at h'
      omega
  have hstep : Step (kernelProgram k) (mk e r sp pc ps m) (mk e r' sp' pc' ps' m') := by
    rw [← hex]
    exact Step.exec (prog := kernelProgram k) (s := mk e r sp pc ps m) he.run hf hns
  have := RunTo.step (stop := NStop e) hstop hstep hrest
  have eq : stepEffects (kernelProgram k) (mk e r sp pc ps m) (mk e r' sp' pc' ps' m')
      = .pc pc :: eff := by
    unfold stepEffects
    have hf' : (kernelProgram k).fetchMem (mk e r sp pc ps m).mem (mk e r sp pc ps m).pc
        = some inst := hf
    rw [hf', ← heff]
    rfl
  rw [eq] at this
  exact this

/-- The supervisor call. -/
theorem go_svc {r : BitVec 5 → BitVec 64} {sp pc : BitVec 64} {ps : PState}
    {m : Memory} {s' t : State} {tr eff : List Effect} (he : Entry e) (hk : KernelOk k) (o : Nat)
    (hc : Code m) (hpc : pc = BitVec.ofNat 64 (0x1001000 + o))
    (ho : o + 4 ≤ 0xe000 ∧ o % 4 = 0 ∧ 0xa000 ≤ o)
    (hdec : decode (word o) = some (.system false 0#16))
    (hsys : ∀ x, Syscall.standard (mk e r sp pc ps m) x → x = t)
    (heff : linuxSvcEffects (mk e r sp pc ps m) (wrapSvcState (mk e r sp pc ps m) t) = eff)
    (hrest : Run k e (wrapSvcState (mk e r sp pc ps m) t) s' tr) (hspn : SpLe e sp := by assumption) :
    Run k e (mk e r sp pc ps m) s' (.pc pc :: eff ++ tr) := by
  have hf : (kernelProgram k).fetchMem m pc = some (.system false 0#16) := by
    rw [fetch _ hc pc o hpc ho.1 ho.2.1, hdec]
  have hstop : ¬ NStop e (mk e r sp pc ps m) := by
    rintro ((⟨_, h, _⟩ | ⟨c, h⟩ | ⟨c, h⟩) | h | h)
    · have h' : pc = e.regs.read 30 := h
      have := he.ret
      rw [← h', hpc, BitVec.toNat_ofNat] at this
      omega
    · have h' : e.status = .Exited c := h
      rw [he.run] at h'; cases h'
    · have h' : e.status = .Signaled c := h
      rw [he.run] at h'; cases h'
    · exact absurd h (Nat.not_lt.2 hspn.le)
    · have h' : InMain pc := h
      unfold InMain at h'
      rw [hpc, BitVec.toNat_ofNat] at h'
      omega
  have hstep : Step (kernelProgram k) (mk e r sp pc ps m) (wrapSvcState (mk e r sp pc ps m) t) := by
    refine Step.exec_svc (prog := kernelProgram k) (s := mk e r sp pc ps m) he.run hf
      ⟨k (mk e r sp pc ps m), rfl, ?_⟩
    rw [hsys _ (hk.1 _)]
  have := RunTo.step (stop := NStop e) hstop hstep hrest
  have eq : stepEffects (kernelProgram k) (mk e r sp pc ps m) (wrapSvcState (mk e r sp pc ps m) t)
      = .pc pc :: eff := by
    unfold stepEffects
    have hf' : (kernelProgram k).fetchMem (mk e r sp pc ps m).mem (mk e r sp pc ps m).pc
        = some (.system false 0#16) := hf
    have hd : (mk e r sp pc ps m).dit = true := he.dit
    rw [hf', ← heff]
    simp only [instEffects, hd, isDitCovered, instEffectsBase, Bool.and_self, if_true]
    rfl
  rw [eq] at this
  exact this

/-! ## Instruction forms -/

section Forms

variable {r : BitVec 5 → BitVec 64} {sp pc : BitVec 64} {ps : PState} {m : Memory}

theorem dit_mk (he : Entry e) : (mk e r sp pc ps m).dit = true := he.dit

theorem spal (h : sp.toNat % 16 = 0) : (mk e r sp pc ps m).spAligned = true := by
  have : sp &&& 15#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    show sp.toNat &&& (2 ^ 4 - 1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact h
  unfold CpuState.spAligned
  simpa [mk] using this

theorem instEffects_cov (s s' : State) (inst : Instr) (h : s.dit = true)
    (c : isDitCovered inst = true) : instEffects s s' inst = instEffectsBase s s' inst := by
  simp only [instEffects, h, c, Bool.and_self, if_true]

theorem rd_gpr (n : BitVec 5) (h : (n == 31#5) = false) :
    (mk e r sp pc ps m).readReg64 (.gpr n) = r n := by
  show (if n == 31#5 then 0#64 else r n) = r n
  rw [h]; rfl

theorem wr_gpr (d : BitVec 5) (h : (d == 31#5) = false) (v : BitVec 64) :
    (mk e r sp pc ps m).writeReg64 (.gpr d) v = mk e (upd r d v) sp pc ps m := by
  unfold CpuState.writeReg64 mk
  simp only [h]
  rfl

theorem rd_sp : (mk e r sp pc ps m).readReg64 .sp = sp := rfl
theorem rd_xzr : (mk e r sp pc ps m).readReg64 .xzr = 0#64 := rfl

variable {s' : State} {tr : List Effect}

/-- `mov xd, xn` -/
theorem i_mov (he : Entry e) (o : Nat) (d n : BitVec 5) (hc : Code m)
    (hpc : pc = BitVec.ofNat 64 (0x1001000 + o)) (ho : o + 4 ≤ 0xe000 ∧ o % 4 = 0 ∧ 0xa000 ≤ o)
    (hdec : decode (word o) = some (.logicalShift .W64 .ORR (.gpr d) .xzr (.gpr n) .LSL 0))
    (hd : (d == 31#5) = false) (hn : (n == 31#5) = false)
    (hrest : Run k e (mk e (upd r d (r n)) sp (pc + 4#64) ps m) s' tr) (hspn : SpLe e sp := by assumption) :
    Run k e (mk e r sp pc ps m) s' (.pc pc :: [] ++ tr) := by
  refine go he o _ hc hpc ho hdec (by exact Instr.noConfusion) ?_ ?_ hrest
  · simp only [execInstPure, execLogicalShift, CpuState.readReg, rd_xzr, rd_gpr n hn,
      shiftVal, shift64, evalLogical]
    simp only [Nat.zero_mod, BitVec.shiftLeft_zero, BitVec.zero_or, CpuState.writeReg, wr_gpr d hd]
    rfl
  · rw [instEffects_cov _ _ _ (dit_mk he) (by rfl)]; rfl

/-- `mov xd, #imm` -/
theorem i_movz (he : Entry e) (o : Nat) (d : BitVec 5) (imm : BitVec 16) (v : BitVec 64)
    (hc : Code m)
    (hpc : pc = BitVec.ofNat 64 (0x1001000 + o)) (ho : o + 4 ≤ 0xe000 ∧ o % 4 = 0 ∧ 0xa000 ≤ o)
    (hdec : decode (word o) = some (.moveWide .W64 .MOVZ (.gpr d) imm 0))
    (hd : (d == 31#5) = false) (hv : imm.zeroExtend 64 = v)
    (hrest : Run k e (mk e (upd r d v) sp (pc + 4#64) ps m) s' tr) (hspn : SpLe e sp := by assumption) :
    Run k e (mk e r sp pc ps m) s' (.pc pc :: [] ++ tr) := by
  refine go he o _ hc hpc ho hdec (by exact Instr.noConfusion) ?_ ?_ hrest
  · simp only [execInstPure, execMoveWide, BitVec.shiftLeft_zero, CpuState.writeReg, wr_gpr d hd, hv]
    rfl
  · rw [instEffects_cov _ _ _ (dit_mk he) (by rfl)]; rfl

theorem add_eval (x y : BitVec 64) : evalAddSub .W64 .ADD x y none = (x + y, none) := by
  unfold evalAddSub AddWithCarry64
  refine Prod.ext ?_ rfl
  show BitVec.truncate 64 (0#65 + (y.zeroExtend 65 + x.zeroExtend 65)) = x + y
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add]
  omega

/-- `mov xd, sp` -/
theorem i_movsp (he : Entry e) (o : Nat) (d : BitVec 5) (hc : Code m)
    (hpc : pc = BitVec.ofNat 64 (0x1001000 + o)) (ho : o + 4 ≤ 0xe000 ∧ o % 4 = 0 ∧ 0xa000 ≤ o)
    (hdec : decode (word o) = some (.addSubImm .W64 .ADD (.gpr d) .sp 0#12 false))
    (hd : (d == 31#5) = false)
    (hrest : Run k e (mk e (upd r d sp) sp (pc + 4#64) ps m) s' tr) (hspn : SpLe e sp := by assumption) :
    Run k e (mk e r sp pc ps m) s' (.pc pc :: [] ++ tr) := by
  refine go he o _ hc hpc ho hdec (by exact Instr.noConfusion) ?_ ?_ hrest
  · have : (evalAddSub .W64 .ADD sp (BitVec.zeroExtend 64 0#12) none) = (sp, none) := by
      rw [add_eval]; exact Prod.ext (BitVec.add_zero _) rfl
    simp only [execInstPure, execAddSubImm, CpuState.readReg, rd_sp, Bool.false_eq_true, if_false,
      this, CpuState.writeReg, wr_gpr d hd]
    rfl
  · rw [instEffects_cov _ _ _ (dit_mk he) (by rfl)]; rfl

/-- `cmn xn, #imm, lsl 12` -/
theorem i_cmn (he : Entry e) (o : Nat) (n : BitVec 5) (imm : BitVec 12) (hc : Code m)
    (hpc : pc = BitVec.ofNat 64 (0x1001000 + o)) (ho : o + 4 ≤ 0xe000 ∧ o % 4 = 0 ∧ 0xa000 ≤ o)
    (hdec : decode (word o) = some (.addSubImm .W64 .ADDS .xzr (.gpr n) imm true))
    (hn : (n == 31#5) = false)
    (hrest : Run k e (mk e r sp (pc + 4#64)
      (AddWithCarry64 (r n) (imm.zeroExtend 64 <<< 12) false).2 m) s' tr) (hspn : SpLe e sp := by assumption) :
    Run k e (mk e r sp pc ps m) s' (.pc pc :: [] ++ tr) := by
  refine go he o _ hc hpc ho hdec (by exact Instr.noConfusion) ?_ ?_ hrest
  · simp only [execInstPure, execAddSubImm, CpuState.readReg, rd_gpr n hn, if_true]
    rfl
  · rw [instEffects_cov _ _ _ (dit_mk he) (by rfl)]; rfl

/-- `sbfm xd/wd` -/
theorem i_sbfm (he : Entry e) (o : Nat) (w : RegWidth) (d n : BitVec 5) (immr imms : Nat)
    (v : BitVec 64) (hc : Code m)
    (hpc : pc = BitVec.ofNat 64 (0x1001000 + o)) (ho : o + 4 ≤ 0xe000 ∧ o % 4 = 0 ∧ 0xa000 ≤ o)
    (hdec : decode (word o) = some (.bitfield w .SBFM (.gpr d) (.gpr n) immr imms))
    (hd : (d == 31#5) = false)
    (hv : (mk e r sp pc ps m).writeReg w (.gpr d) (evalBitfield w .SBFM
        ((mk e r sp pc ps m).readReg w (.gpr d)) ((mk e r sp pc ps m).readReg w (.gpr n)) immr imms)
      = mk e (upd r d v) sp pc ps m)
    (hrest : Run k e (mk e (upd r d v) sp (pc + 4#64) ps m) s' tr) (hspn : SpLe e sp := by assumption) :
    Run k e (mk e r sp pc ps m) s' (.pc pc :: [] ++ tr) := by
  refine go he o _ hc hpc ho hdec (by exact Instr.noConfusion) ?_ ?_ hrest
  · simp only [execInstPure, execBitfield, hv]
    rfl
  · rw [instEffects_cov _ _ _ (dit_mk he) (by rfl)]; rfl

theorem i_b (he : Entry e) (o : Nat) (off npc : BitVec 64) (hc : Code m)
    (hpc : pc = BitVec.ofNat 64 (0x1001000 + o)) (ho : o + 4 ≤ 0xe000 ∧ o % 4 = 0 ∧ 0xa000 ≤ o)
    (hdec : decode (word o) = some (.b off)) (hn : pc + off = npc)
    (hrest : Run k e (mk e r sp npc ps m) s' tr) (hspn : SpLe e sp := by assumption) :
    Run k e (mk e r sp pc ps m) s' (.pc pc :: [] ++ tr) := by
  refine go he o _ hc hpc ho hdec (by exact Instr.noConfusion) (by subst hn; rfl) ?_ hrest
  rw [instEffects_cov _ _ _ (dit_mk he) (by rfl)]; rfl

theorem i_bl (he : Entry e) (o : Nat) (off npc lr : BitVec 64) (hc : Code m)
    (hpc : pc = BitVec.ofNat 64 (0x1001000 + o)) (ho : o + 4 ≤ 0xe000 ∧ o % 4 = 0 ∧ 0xa000 ≤ o)
    (hdec : decode (word o) = some (.bl off)) (hn : pc + off = npc) (hl : pc + 4#64 = lr)
    (hrest : Run k e (mk e (upd r 30#5 lr) sp npc ps m) s' tr) (hspn : SpLe e sp := by assumption) :
    Run k e (mk e r sp pc ps m) s' (.pc pc :: [] ++ tr) := by
  refine go he o _ hc hpc ho hdec (by exact Instr.noConfusion) (by subst hn hl; rfl) ?_ hrest
  rw [instEffects_cov _ _ _ (dit_mk he) (by rfl)]; rfl

theorem i_ret (he : Entry e) (o : Nat) (n : BitVec 5) (npc : BitVec 64) (hc : Code m)
    (hpc : pc = BitVec.ofNat 64 (0x1001000 + o)) (ho : o + 4 ≤ 0xe000 ∧ o % 4 = 0 ∧ 0xa000 ≤ o)
    (hdec : decode (word o) = some (.ret (.gpr n))) (hn : (n == 31#5) = false) (hv : r n = npc)
    (hrest : Run k e (mk e r sp npc ps m) s' tr) (hspn : SpLe e sp := by assumption) :
    Run k e (mk e r sp pc ps m) s' (.pc pc :: [] ++ tr) := by
  refine go he o _ hc hpc ho hdec (by exact Instr.noConfusion) ?_ ?_ hrest
  · simp only [execInstPure, rd_gpr n hn, hv]
    rfl
  · rw [instEffects_cov _ _ _ (dit_mk he) (by rfl)]; rfl

theorem i_bcond (he : Entry e) (o : Nat) (cond : CondCode) (off npc : BitVec 64) (hc : Code m)
    (hpc : pc = BitVec.ofNat 64 (0x1001000 + o)) (ho : o + 4 ≤ 0xe000 ∧ o % 4 = 0 ∧ 0xa000 ≤ o)
    (hdec : decode (word o) = some (.bCond cond off))
    (hv : (if ConditionHolds cond ps then pc + off else pc + 4#64) = npc)
    (hrest : Run k e (mk e r sp npc ps m) s' tr) (hspn : SpLe e sp := by assumption) :
    Run k e (mk e r sp pc ps m) s' (.pc pc :: [] ++ tr) := by
  refine go he o _ hc hpc ho hdec (by exact Instr.noConfusion) ?_ ?_ hrest
  · subst hv
    show (if ConditionHolds cond ps then _ else _) = _
    cases ConditionHolds cond ps <;> rfl
  · rw [instEffects_cov _ _ _ (dit_mk he) (by rfl)]; rfl

/-! Loads and stores -/

theorem al_sp (h : sp.toNat % 16 = 0) (a : AddrMode) (ha : a.baseReg = .sp) :
    checkAddrSPAligned (mk e r sp pc ps m) a = true := by
  unfold checkAddrSPAligned
  rw [ha]
  exact spal h

/-- `ldr xt, [base, #off]` (no write-back) -/
theorem i_ldr (he : Entry e) (o : Nat) (t : BitVec 5) (base : Reg) (off ea v : BitVec 64)
    (hc : Code m)
    (hpc : pc = BitVec.ofNat 64 (0x1001000 + o)) (ho : o + 4 ≤ 0xe000 ∧ o % 4 = 0 ∧ 0xa000 ≤ o)
    (hdec : decode (word o) = some (.ldr .W64 .X64 false (.gpr t) (.Offset base off)))
    (ht : (t == 31#5) = false)
    (hal : checkAddrSPAligned (mk e r sp pc ps m) (.Offset base off) = true)
    (hea : (mk e r sp pc ps m).readReg64 base + off = ea)
    (hr : m.canRead ea 8 = true) (hv : m.read64 ea = v)
    (hrest : Run k e (mk e (upd r t v) sp (pc + 4#64) ps m) s' tr) (hspn : SpLe e sp := by assumption) :
    Run k e (mk e r sp pc ps m) s' (.pc pc :: [.memRead ea 8] ++ tr) := by
  have hr' : (mk e r sp pc ps m).mem.canRead ea 8 = true := hr
  refine go he o _ hc hpc ho hdec (by exact Instr.noConfusion) ?_ ?_ hrest
  · simp only [execInstPure, execLdr, hal, evalAddrMode, hea, MemWidth.bytes, hr', Bool.not_true,
      Bool.false_eq_true, if_false]
    show ((mk e r sp pc ps m).writeReg .W64 (.gpr t) (m.read64 ea)).advancePC = _
    rw [hv]
    unfold CpuState.writeReg
    simp only [wr_gpr t ht]
    rfl
  · rw [instEffects_cov _ _ _ (dit_mk he) (by rfl)]
    simp only [instEffectsBase, hal, evalAddrMode, hea, MemWidth.bytes, hr', Bool.not_true,
      Bool.false_eq_true, if_false, if_true]

/-- `str xt, [sp, #off]` -/
theorem i_str (he : Entry e) (o : Nat) (t : BitVec 5) (off ea va : BitVec 64) (hc : Code m)
    (hpc : pc = BitVec.ofNat 64 (0x1001000 + o)) (ho : o + 4 ≤ 0xe000 ∧ o % 4 = 0 ∧ 0xa000 ≤ o)
    (hdec : decode (word o) = some (.str .X64 (.gpr t) (.Offset .sp off)))
    (ht : (t == 31#5) = false) (hva : r t = va) (hsp : sp.toNat % 16 = 0) (hea : sp + off = ea)
    (hw : m.canWrite ea 8 = true)
    (hrest : Run k e (mk e r sp (pc + 4#64) ps (m.write64 ea va)) s' tr) (hspn : SpLe e sp := by assumption) :
    Run k e (mk e r sp pc ps m) s' (.pc pc :: [.memWrite ea 8] ++ tr) := by
  subst hva
  have hw' : (mk e r sp pc ps m).mem.canWrite ea 8 = true := hw
  have hal : checkAddrSPAligned (mk e r sp pc ps m) (.Offset .sp off) = true := al_sp hsp _ rfl
  have hea' : (mk e r sp pc ps m).readReg64 .sp + off = ea := hea
  refine go he o _ hc hpc ho hdec (by exact Instr.noConfusion) ?_ ?_ hrest
  · simp only [execInstPure, execStr, hal, evalAddrMode, hea', MemWidth.bytes, hw', Bool.not_true,
      Bool.false_eq_true, if_false, rd_gpr t ht]
    rfl
  · rw [instEffects_cov _ _ _ (dit_mk he) (by rfl)]
    simp only [instEffectsBase, hal, evalAddrMode, hea', MemWidth.bytes, hw', Bool.not_true,
      Bool.false_eq_true, if_false, if_true]

/-- `stp xa, xb, [sp, #off]!` -/
theorem i_stp_pre (he : Entry e) (o : Nat) (a b : BitVec 5) (off ea eb va vb : BitVec 64) (hc : Code m)
    (hpc : pc = BitVec.ofNat 64 (0x1001000 + o)) (ho : o + 4 ≤ 0xe000 ∧ o % 4 = 0 ∧ 0xa000 ≤ o)
    (hdec : decode (word o) = some (.stp .W64 (.gpr a) (.gpr b) (.PreIndex .sp off)))
    (ha : (a == 31#5) = false) (hb : (b == 31#5) = false) (hva : r a = va) (hvb : r b = vb) (hsp : sp.toNat % 16 = 0)
    (hea : sp + off = ea) (heb : ea + 8#64 = eb)
    (hw : m.canWrite ea 8 = true) (hw2 : m.canWrite eb 8 = true)
    (hrest : Run k e (mk e r ea (pc + 4#64) ps ((m.write64 ea va).write64 eb vb)) s' tr) (hspn : SpLe e sp := by assumption) :
    Run k e (mk e r sp pc ps m) s' (.pc pc :: [.memWrite ea 8, .memWrite eb 8] ++ tr) := by
  subst hva hvb
  have hw' : (mk e r sp pc ps m).mem.canWrite ea 8 = true := hw
  have hw2' : (mk e r sp pc ps m).mem.canWrite eb 8 = true := hw2
  have hal : checkAddrSPAligned (mk e r sp pc ps m) (.PreIndex .sp off) = true := al_sp hsp _ rfl
  have hea' : (mk e r sp pc ps m).readReg64 .sp + off = ea := hea
  refine go he o _ hc hpc ho hdec (by exact Instr.noConfusion) ?_ ?_ hrest
  · simp only [execInstPure, execStp, hal, evalAddrMode, hea', MemWidth.bytes, heb, hw', hw2',
      Bool.and_self, Bool.not_true, Bool.false_eq_true, if_false, rd_gpr a ha, rd_gpr b hb]
    rfl
  · rw [instEffects_cov _ _ _ (dit_mk he) (by rfl)]
    simp only [instEffectsBase, pairMemWidth, hal, evalAddrMode, hea', MemWidth.bytes, heb, hw',
      hw2', Bool.and_self, Bool.not_true, Bool.false_eq_true, if_false, if_true]

/-- `ldp xa, xb, [sp], #off` -/
theorem i_ldp_post (he : Entry e) (o : Nat) (a b : BitVec 5) (off eb nsp va vb : BitVec 64)
    (hc : Code m)
    (hpc : pc = BitVec.ofNat 64 (0x1001000 + o)) (ho : o + 4 ≤ 0xe000 ∧ o % 4 = 0 ∧ 0xa000 ≤ o)
    (hdec : decode (word o) = some (.ldp .W64 false (.gpr a) (.gpr b) (.PostIndex .sp off)))
    (ha : (a == 31#5) = false) (hb : (b == 31#5) = false) (hsp : sp.toNat % 16 = 0)
    (hnsp : sp + off = nsp) (heb : sp + 8#64 = eb)
    (hw : m.canRead sp 8 = true) (hw2 : m.canRead eb 8 = true)
    (hva : m.read64 sp = va) (hvb : m.read64 eb = vb)
    (hrest : Run k e (mk e (upd (upd r a va) b vb) nsp (pc + 4#64) ps m) s' tr) (hspn : SpLe e sp := by assumption) :
    Run k e (mk e r sp pc ps m) s' (.pc pc :: [.memRead sp 8, .memRead eb 8] ++ tr) := by
  have hw' : (mk e r sp pc ps m).mem.canRead sp 8 = true := hw
  have hw2' : (mk e r sp pc ps m).mem.canRead eb 8 = true := hw2
  have hal : checkAddrSPAligned (mk e r sp pc ps m) (.PostIndex .sp off) = true := al_sp hsp _ rfl
  have hea' : (mk e r sp pc ps m).readReg64 .sp = sp := rfl
  refine go he o _ hc hpc ho hdec (by exact Instr.noConfusion) ?_ ?_ hrest
  · simp only [execInstPure, execLdp, hal, evalAddrMode, hea', MemWidth.bytes, heb, hw', hw2',
      Bool.and_self, Bool.not_true, Bool.false_eq_true, if_false, hnsp]
    show ((((mk e r sp pc ps m).writeReg64 .sp nsp).writeReg .W64 (.gpr a) (m.read64 sp)).writeReg
      .W64 (.gpr b) (m.read64 eb)).advancePC = _
    rw [hva, hvb]
    have : (mk e r sp pc ps m).writeReg64 .sp nsp = mk e r nsp pc ps m := rfl
    unfold CpuState.writeReg
    simp only [this, wr_gpr a ha, wr_gpr b hb]
    rfl
  · rw [instEffects_cov _ _ _ (dit_mk he) (by rfl)]
    simp only [instEffectsBase, pairMemWidth, hal, evalAddrMode, hea', MemWidth.bytes, heb, hw',
      hw2', Bool.and_self, Bool.not_true, Bool.false_eq_true, if_false, if_true]

end Forms

end Q770

end
end

section
section
/-! # Fixed static regions are in the image (q785; cf. the repo's checks/EnvLayout.lean, no macros) -/

open ChachaPolyCt

namespace Q785

open Arm64

theorem frozen_img : ∀ a, FrozenStatic a → InImage a := by
  intro a h; simp only [InRange, FrozenStatic, InGot, InVmlock, vmlockAddr, InThreadDesc, InErrno, InImage,
    gotAddr, gotLen, libcAddr, threadDescAddr, errnoAddr, tdTsdAddr, tdTsdUsedAddr,
    BitVec.toNat_ofNat] at *; omega

theorem got_frozen : ∀ a, InGot a → FrozenStatic a := fun _ h => Or.inl h

theorem got_img : ∀ a, InGot a → InImage a := fun a h => frozen_img a (got_frozen a h)

/-- `EnvKept` from a run that kept every permission and VM metadata, the thread pointer, and
every byte outside `F`, where `F` holds no frozen byte. -/
theorem envKept_of {s₀ s : State} {F : BitVec 64 → Prop}
    (hp : ∀ a, s.mem.perm a = s₀.mem.perm a) (hv : ∀ a, s.mem.vmMeta a = s₀.mem.vmMeta a)
    (hb : ∀ a, ¬ F a → s.mem.read8 a = s₀.mem.read8 a) (htp : s.tpidrEl0 = s₀.tpidrEl0)
    (hF : ∀ a, F a → ¬ FrozenStatic a) : EnvKept s₀ s :=
  ⟨htp, fun a _ => ⟨hp a, hv a⟩, fun a ha => hb a (fun h => hF a h ha)⟩

end Q785

end
end

section
section
/-!
# M3: musl's `read` and `write` on the driver binary (q770)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Q770

/-! ## Helpers -/

theorem sysStk (sp0 lo c : BitVec 64) (hlo : lo.toNat + 256 ≤ sp0.toNat)
    (h1 : 2 ^ 64 - 256 ≤ c.toNat) (h2 : c.toNat + 8 ≤ 2 ^ 64) :
    ∀ i, i < 8 → stackBelow lo sp0 (sp0 + c + BitVec.ofNat 64 i) := by
  intro i hi
  have := sp0.isLt
  unfold stackBelow
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem al16 (sp0 c : BitVec 64) (h : sp0.toNat % 16 = 0) (hc : c.toNat % 16 = 0) :
    (sp0 + c).toNat % 16 = 0 := by
  rw [BitVec.toNat_add]; omega

theorem getD_writeBytes (m : Memory) (a : BitVec 64) (l : List (BitVec 8))
    (hl : l.length ≤ 2 ^ 64) :
    (∀ i, i < l.length → (m.writeBytes a l).read8 (a + BitVec.ofNat 64 i) = l.getD i 0#8) := by
  have other : ∀ (l : List (BitVec 8)) (m : Memory) (b x : BitVec 64),
      (∀ i, i < l.length → x ≠ b + BitVec.ofNat 64 i) → (m.writeBytes b l).read8 x = m.read8 x := by
    intro l
    induction l with
    | nil => intros; rfl
    | cons y l ih =>
      intro m b x h
      unfold Mem.writeBytes
      rw [ih _ _ _ (fun i hi => by rw [add_one_ofNat]; exact h (i + 1) (by simpa using hi))]
      rw [read8_write8, if_neg]
      simpa using h 0 (by simp)
  induction l generalizing m a with
  | nil => intro i hi; simp at hi
  | cons y l ih =>
    intro i hi
    unfold Mem.writeBytes
    cases i with
    | zero =>
      rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero _]
      rw [other l _ (a + 1#64) a (fun j hj => ?_), read8_write8, if_pos rfl]
      · rfl
      · rw [add_one_ofNat]
        intro e
        have e' : a + BitVec.ofNat 64 0 = a + BitVec.ofNat 64 (j + 1) := by
          rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero _]; exact e
        have hl' : l.length + 1 ≤ 2 ^ 64 := by simpa using hl
        rw [add_ofNat_inj _ _ _ (by omega) (by omega)] at e'
        omega
    | succ i =>
      have hl' : l.length + 1 ≤ 2 ^ 64 := by simpa using hl
      have := ih (m.write8 a y) (a + 1#64) (by omega) i (by simpa using hi)
      rw [add_one_ofNat] at this
      exact this

theorem cells_writeBytes (m : Memory) (b x : BitVec 64) (l : List (BitVec 8))
    (h : ∀ i, i < l.length → x ≠ b + BitVec.ofNat 64 i) :
    (m.writeBytes b l).cells x = m.cells x := by
  induction l generalizing m b with
  | nil => rfl
  | cons y l ih =>
    unfold Mem.writeBytes
    rw [ih _ _ (fun i hi => by rw [add_one_ofNat]; exact h (i + 1) (by simpa using hi))]
    have : x ≠ b := by simpa using h 0 (by simp)
    show (if x = b then _ else m.cells x) = m.cells x
    rw [if_neg this]

theorem memReadBytes_eq (m : Memory) (a : BitVec 64) (n : Nat) :
    m.readBytes a n = readBytes m a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    unfold Mem.readBytes readBytes
    rw [ih, List.range_succ_eq_map, List.map_cons, List.map_map]
    refine congr (congrArg _ (by rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero _])) ?_
    unfold readBytes
    refine List.map_congr_left (fun i _ => ?_)
    show _ = m.read8 (a + BitVec.ofNat 64 (i + 1))
    rw [add_one_ofNat]


theorem length_readBytes (m : Memory) (a : BitVec 64) (n : Nat) :
    (readBytes m a n).length = n := by
  simp [readBytes]

theorem getElem_readBytes (m : Memory) (a : BitVec 64) (n i : Nat)
    (h : i < (readBytes m a n).length) : (readBytes m a n)[i] = m.read8 (a + BitVec.ofNat 64 i) := by
  simp [readBytes]

theorem sites_read : ∀ x ∈ returnSites readAddr, x.toNat < 0x100b000 := by
  intro x hx
  have h : (returnSites readAddr).all (fun x => Nat.ble (x.toNat + 1) 0x100b000) = true := by
    decide +kernel
  exact Nat.le_of_ble_eq_true (List.all_eq_true.1 h x hx)
theorem sites_write : ∀ x ∈ returnSites writeAddr, x.toNat < 0x100b000 := by
  intro x hx
  have h : (returnSites writeAddr).all (fun x => Nat.ble (x.toNat + 1) 0x100b000) = true := by
    decide +kernel
  exact Nat.le_of_ble_eq_true (List.all_eq_true.1 h x hx)

theorem run_done {k : State → State} {e s : State} (h1 : s.status = .Running)
    (h2 : s.pc = e.regs.read 30) (h3 : s.sp = e.sp) : Run k e s s [] :=
  RunTo.here (Or.inl (Or.inl ⟨h1, h2, h3⟩))

theorem flag_hi (x : BitVec 64) (h : x.toNat < 2 ^ 63) :
    ConditionHolds .HI (AddWithCarry64 x ((0x001#12).zeroExtend 64 <<< 12) false).2 = false := by
  have e : ((0x001#12).zeroExtend 64 <<< 12 : BitVec 64) = 4096#64 := by decide
  rw [e]
  unfold ConditionHolds AddWithCarry64
  have : (0#65 + ((4096#64).zeroExtend 65 + x.zeroExtend 65)).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt]
    simp [BitVec.toNat_add, BitVec.toNat_setWidth]
    omega
  show ((0#65 + ((4096#64).zeroExtend 65 + x.zeroExtend 65)).msb && _) = false
  rw [this]; rfl

/-! ## The kernel's `read` and `write` -/

theorem sys_read (S : State) (x : State) (h8 : S.readReg64 Reg.x8 = 63#64)
    (h : Syscall.standard S x) : x = execRead S := by
  unfold Syscall.standard Syscall.dispatch at h
  rw [h8] at h
  exact h

theorem sys_write (S : State) (x : State) (h8 : S.readReg64 Reg.x8 = 64#64)
    (h : Syscall.standard S x) : x = execWrite S := by
  unfold Syscall.standard Syscall.dispatch at h
  rw [h8] at h
  exact h

theorem execRead_stdin (S : State) (buf : BitVec 64) (n : Nat) (d : FdEntry)
    (h0 : S.readReg64 Reg.x0 = 0#64) (h1 : S.readReg64 Reg.x1 = buf)
    (h2 : S.readReg64 Reg.x2 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64)
    (hfd : S.os.fs.fds 0#64 = some d) (hk : d.kind = .stdio) (hr : d.accMode.canRead = true)
    (hbuf : buf.toNat + n ≤ 2 ^ 48)
    (hw : S.mem.canWrite buf ((S.os.fs.stdin.drop d.offset).take (min n MAX_RW_COUNT)).length = true) :
    execRead S =
      ((((S.setMem (S.mem.writeBytes buf ((S.os.fs.stdin.drop d.offset).take (min n MAX_RW_COUNT)))).setFs
        (S.os.fs.setFd 0#64 (some { d with
          offset := d.offset + ((S.os.fs.stdin.drop d.offset).take (min n MAX_RW_COUNT)).length }))).writeReg64
        Reg.x0 (BitVec.ofNat 64 ((S.os.fs.stdin.drop d.offset).take (min n MAX_RW_COUNT)).length)).advancePC) := by
  unfold execRead execReadCommon
  have hfd0 : (S.readReg32 Reg.x0).zeroExtend 64 = 0#64 := by
    unfold CpuState.readReg32; rw [h0]; rfl
  have hslt : (S.readReg32 Reg.x0).slt 0#32 = false := by
    unfold CpuState.readReg32; rw [h0]; rfl
  have hcnt : (S.readReg64 Reg.x2).toNat = n := by
    rw [h2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  have hfd' : S.fs.fds 0#64 = some d := hfd
  have hb : S.fs.fdBytes d = S.os.fs.stdin := by
    unfold FsState.fdBytes; rw [hk]; rfl
  have hk1 : (d.kind == FdKind.localDir) = false := by rw [hk]; rfl
  have hk2 : (d.kind == FdKind.localFile) = false := by rw [hk]; rfl
  have hk3 : (d.kind == FdKind.stdio) = true := by rw [hk]; rfl
  have hva : (decide (buf.toNat + n > USER_VA_LIMIT)) = false := by
    have : USER_VA_LIMIT = 2 ^ 48 := rfl
    exact decide_eq_false (by omega)
  simp only [Bool.false_and, Bool.false_eq_true, if_false, hslt, hfd0, hfd', Bool.not_false,
    Bool.true_and, hk1, hk2, hk3, Bool.false_or, Bool.not_true, hr, hcnt, h1, hva, hb,
    Bool.and_false, hw, if_true]
  rfl

/-- The raw `write` result on standard output. -/
theorem execWrite_stdout (S : State) (buf : BitVec 64) (n : Nat)
    (h0 : S.readReg64 Reg.x0 = 1#64) (h1 : S.readReg64 Reg.x1 = buf)
    (h2 : S.readReg64 Reg.x2 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64)
    (hbuf : buf.toNat + n ≤ 2 ^ 48)
    (hr : S.mem.canRead buf (min n MAX_RW_COUNT) = true) :
    execWrite S =
      ((S.appendTrace (TraceEvent.ofBytes .stdout (S.mem.readBytes buf (min n MAX_RW_COUNT)))).writeReg64
        Reg.x0 (BitVec.ofNat 64 (min n MAX_RW_COUNT))).advancePC := by
  unfold execWrite
  have hfd0 : (S.readReg32 Reg.x0).zeroExtend 64 = 1#64 := by
    unfold CpuState.readReg32; rw [h0]; rfl
  have hslt : (S.readReg32 Reg.x0).slt 0#32 = false := by
    unfold CpuState.readReg32; rw [h0]; rfl
  have hcnt : (S.readReg64 Reg.x2).toNat = n := by
    rw [h2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  have hva : (decide (buf.toNat + n > USER_VA_LIMIT)) = false := by
    have : USER_VA_LIMIT = 2 ^ 48 := rfl
    exact decide_eq_false (by omega)
  simp only [hslt, Bool.false_eq_true, if_false, hfd0, h1, hcnt, hva]
  rw [if_pos (by rfl)]
  by_cases hz : n = 0
  · subst hz
    rw [if_pos (by rw [h2]; rfl)]
    have : S.appendTrace [] = S := by
      unfold CpuState.appendTrace; rw [List.append_nil]
    show _ = ((S.appendTrace []).writeReg64 Reg.x0 0#64).advancePC
    rw [this]
  · have : (S.readReg64 Reg.x2 == 0#64) = false := by
      rw [beq_eq_false_iff_ne]
      intro e
      rw [e] at hcnt
      exact hz hcnt.symm
    rw [this, if_neg Bool.false_ne_true, if_pos hr]
    rfl

theorem wrap_eq (S t : State) (htp : t.tpidrEl0 = S.tpidrEl0)
    (h : ∀ a, (S.mem.perm a).frozen = true → t.mem.cells a = S.mem.cells a) :
    wrapSvcState S t = t := by
  unfold wrapSvcState
  have e : (⟨fun a => if (S.mem.perm a).frozen = true then S.mem.cells a else t.mem.cells a⟩ : Memory)
      = t.mem := by
    refine Mem.ext (funext fun a => ?_)
    show (if (S.mem.perm a).frozen = true then S.mem.cells a else t.mem.cells a) = t.mem.cells a
    by_cases hf : (S.mem.perm a).frozen = true
    · rw [if_pos hf, h a hf]
    · rw [if_neg hf]
  rw [e, ← htp]

/-! ## The supervisor-call steps -/

variable {k : State → State} {e : State} {r : BitVec 5 → BitVec 64} {sp pc : BitVec 64}
  {ps : PState} {m : Memory} {s' : State} {tr : List Effect}

theorem i_read (he : Entry e) (hk : KernelOk k) (o : Nat) (buf : BitVec 64) (n : Nat) (d : FdEntry)
    (chunk : List (BitVec 8)) (hc : Code m)
    (hpc : pc = BitVec.ofNat 64 (0x1001000 + o)) (ho : o + 4 ≤ 0xe000 ∧ o % 4 = 0 ∧ 0xa000 ≤ o)
    (hdec : decode (word o) = some (.system false 0#16))
    (h8 : r 8 = 63#64) (h0 : r 0 = 0#64) (h1 : r 1 = buf) (h2 : r 2 = BitVec.ofNat 64 n)
    (hn : n < 2 ^ 64) (hva : buf.toNat + n ≤ 2 ^ 48)
    (hfd : e.os.fs.fds 0#64 = some d) (hk1 : d.kind = .stdio) (hacc : d.accMode.canRead = true)
    (hchunk : chunk = (e.os.fs.stdin.drop d.offset).take (min n MAX_RW_COUNT))
    (hw : m.canWrite buf chunk.length = true)
    (hfroz : ∀ a, (m.perm a).frozen = true → (m.writeBytes buf chunk).cells a = m.cells a)
    (hrest : Run k e (mk { e with os := { e.os with
        fs := (e.os.fs.setFd 0#64 (some { d with offset := d.offset + chunk.length })) } }
      (upd r 0 (BitVec.ofNat 64 chunk.length)) sp (pc + 4#64) ps (m.writeBytes buf chunk)) s' tr) (hspn : SpLe e sp := by assumption) :
    Run k e (mk e r sp pc ps m) s' (.pc pc ::
      (.svcObs 63#64 [0#64, buf, BitVec.ofNat 64 n] ::
        (if !(BitVec.ofNat 64 chunk.length).slt 0#64 && (BitVec.ofNat 64 chunk.length).toNat > 0
          then [.memWrite buf (BitVec.ofNat 64 chunk.length).toNat] else []) ++
        [.syscall (.read 0#32 (BitVec.ofNat 64 n).toNat (BitVec.ofNat 64 chunk.length))]) ++ tr) := by
  subst hchunk
  generalize hW : (mk { e with os := { e.os with
        fs := (e.os.fs.setFd 0#64 (some { d with offset := d.offset +
          ((e.os.fs.stdin.drop d.offset).take (min n MAX_RW_COUNT)).length })) } }
      (upd r 0 (BitVec.ofNat 64 ((e.os.fs.stdin.drop d.offset).take (min n MAX_RW_COUNT)).length)) sp
      (pc + 4#64) ps (m.writeBytes buf ((e.os.fs.stdin.drop d.offset).take (min n MAX_RW_COUNT)))) = W at hrest
  have hwrap : wrapSvcState (mk e r sp pc ps m) W = W := by
    subst hW
    exact wrap_eq _ _ rfl hfroz
  have hsys : ∀ x, Syscall.standard (mk e r sp pc ps m) x → x = W := by
    intro x hx
    rw [sys_read (mk e r sp pc ps m) x h8 hx, execRead_stdin (mk e r sp pc ps m) buf n d h0 h1 h2 hn hfd hk1 hacc hva hw,
      ← hW]
    rfl
  refine go_svc he hk o hc hpc ho hdec hsys ?_ (by rw [hwrap]; exact hrest)
  rw [hwrap]
  subst hW
  have a8 : (mk e r sp pc ps m).readReg64 Reg.x8 = 63#64 := h8
  have a0 : (mk e r sp pc ps m).readReg64 Reg.x0 = 0#64 := h0
  have a1 : (mk e r sp pc ps m).readReg64 Reg.x1 = buf := h1
  have a2 : (mk e r sp pc ps m).readReg64 Reg.x2 = BitVec.ofNat 64 n := h2
  have w0 : (mk e r sp pc ps m).readReg32 Reg.x0 = 0#32 := by
    unfold CpuState.readReg32; rw [a0]; rfl
  unfold linuxSvcEffects
  simp only [a8, a0, a1, a2, w0]
  have hs : (mk e r sp pc ps m).status = .Running := he.run
  simp only [mk, hs, he.run]
  rfl

theorem i_write (he : Entry e) (hk : KernelOk k) (o : Nat) (buf : BitVec 64) (n w : Nat)
    (hc : Code m)
    (hpc : pc = BitVec.ofNat 64 (0x1001000 + o)) (ho : o + 4 ≤ 0xe000 ∧ o % 4 = 0 ∧ 0xa000 ≤ o)
    (hdec : decode (word o) = some (.system false 0#16))
    (h8 : r 8 = 64#64) (h0 : r 0 = 1#64) (h1 : r 1 = buf) (h2 : r 2 = BitVec.ofNat 64 n)
    (hn : n < 2 ^ 64) (hva : buf.toNat + n ≤ 2 ^ 48) (hw : w = min n MAX_RW_COUNT)
    (hr : m.canRead buf w = true)
    (hrest : Run k e (mk { e with os := { e.os with
        trace := e.os.trace ++ TraceEvent.ofBytes .stdout (m.readBytes buf w) } }
      (upd r 0 (BitVec.ofNat 64 w)) sp (pc + 4#64) ps m) s' tr) (hspn : SpLe e sp := by assumption) :
    Run k e (mk e r sp pc ps m) s' (.pc pc ::
      (.svcObs 64#64 [1#64, buf, BitVec.ofNat 64 n] ::
        (if !(BitVec.ofNat 64 w).slt 0#64 && (BitVec.ofNat 64 w).toNat > 0
          then [.memRead buf (BitVec.ofNat 64 w).toNat] else []) ++
        [.syscall (.write 1#32 (some (m.readBytes buf w)) (BitVec.ofNat 64 w))]) ++ tr) := by
  subst hw
  generalize hW : (mk { e with os := { e.os with
        trace := e.os.trace ++ TraceEvent.ofBytes .stdout (m.readBytes buf (min n MAX_RW_COUNT)) } }
      (upd r 0 (BitVec.ofNat 64 (min n MAX_RW_COUNT))) sp (pc + 4#64) ps m) = W at hrest
  have hwrap : wrapSvcState (mk e r sp pc ps m) W = W := by
    subst hW
    exact wrap_eq _ _ rfl (fun _ _ => rfl)
  have hsys : ∀ x, Syscall.standard (mk e r sp pc ps m) x → x = W := by
    intro x hx
    rw [sys_write (mk e r sp pc ps m) x h8 hx, execWrite_stdout (mk e r sp pc ps m) buf n h0 h1 h2 hn hva hr, ← hW]
    rfl
  refine go_svc he hk o hc hpc ho hdec hsys ?_ (by rw [hwrap]; exact hrest)
  rw [hwrap]
  subst hW
  have a8 : (mk e r sp pc ps m).readReg64 Reg.x8 = 64#64 := h8
  have a0 : (mk e r sp pc ps m).readReg64 Reg.x0 = 1#64 := h0
  have a1 : (mk e r sp pc ps m).readReg64 Reg.x1 = buf := h1
  have a2 : (mk e r sp pc ps m).readReg64 Reg.x2 = BitVec.ofNat 64 n := h2
  have w0 : (mk e r sp pc ps m).readReg32 Reg.x0 = 1#32 := by
    unfold CpuState.readReg32; rw [a0]; rfl
  have rd : readLogicalWriteBuf (mk e r sp pc ps m).mem buf (BitVec.ofNat 64 n)
      = some (m.readBytes buf (min n MAX_RW_COUNT)) := by
    unfold readLogicalWriteBuf
    have c : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
    have l : USER_VA_LIMIT = 2 ^ 48 := rfl
    rw [c, if_neg (by simp only [decide_eq_true_eq]; omega)]
    exact if_pos hr
  unfold linuxSvcEffects
  simp only [a8, a0, a1, a2, w0, rd]
  have hs : (mk e r sp pc ps m).status = .Running := he.run
  simp only [mk, hs, he.run]
  rfl

/-! ## The two paths

For both, the run is computed for any entry state with the given public values; the effect trace
is an explicit function of those values and the system call's effects. -/

section Path

variable (k : State → State) (e : State) (r0 : BitVec 5 → BitVec 64) (sp0 buf lo : BitVec 64)

def readTrace (sp0 ret0 : BitVec 64) (eff : List Effect) : List Effect :=
    let _ := ret0
    .pc 0x100ed88#64 :: [.memWrite (sp0 + 0xfffffffffffffff0#64) 8, .memWrite (sp0 + 0xfffffffffffffff0#64 + 8#64) 8] ++
    (.pc 0x100ed8c#64 :: [] ++
    (.pc 0x100ed90#64 :: [] ++
    (.pc 0x100ed94#64 :: [] ++
    (.pc 0x100ed98#64 :: [] ++
    (.pc 0x100ed9c#64 :: [] ++
    (.pc 0x100eda0#64 :: [] ++
    (.pc 0x100eda4#64 :: [] ++
    (.pc 0x100eda8#64 :: [] ++
    (.pc 0x100edac#64 :: [] ++
    (.pc 0x100edb0#64 :: [] ++
    (.pc 0x100dc38#64 :: [] ++
    (.pc 0x100dc14#64 :: [] ++
    (.pc 0x100dc18#64 :: [] ++
    (.pc 0x100dc1c#64 :: [] ++
    (.pc 0x100dc20#64 :: [] ++
    (.pc 0x100dc24#64 :: [] ++
    (.pc 0x100dc28#64 :: [] ++
    (.pc 0x100dc2c#64 :: [] ++
    (.pc 0x100dc30#64 :: eff ++
    (.pc 0x100dc34#64 :: [] ++
    (.pc 0x100edb4#64 :: [.memRead (sp0 + 0xfffffffffffffff0#64) 8, .memRead (sp0 + 0xfffffffffffffff0#64 + 8#64) 8] ++
    (.pc 0x100edb8#64 :: [] ++
    (.pc 0x100b1fc#64 :: [.memWrite (sp0 + 0xffffffffffffffe0#64) 8, .memWrite (sp0 + 0xffffffffffffffe0#64 + 8#64) 8] ++
    (.pc 0x100b200#64 :: [] ++
    (.pc 0x100b204#64 :: [] ++
    (.pc 0x100b208#64 :: [.memWrite (sp0 + 0xfffffffffffffff0#64) 8] ++
    (.pc 0x100b20c#64 :: [] ++
    (.pc 0x100b210#64 :: [] ++
    (.pc 0x100b214#64 :: [.memRead (sp0 + 0xfffffffffffffff0#64) 8] ++
    (.pc 0x100b218#64 :: [.memRead (sp0 + 0xffffffffffffffe0#64) 8, .memRead (sp0 + 0xffffffffffffffe0#64 + 8#64) 8] ++
    (.pc 0x100b21c#64 :: [] ++
    ([]))))))))))))))))))))))))))))))))

def writeTrace (sp0 ret0 : BitVec 64) (eff : List Effect) : List Effect :=
    let _ := ret0
    .pc 0x100edbc#64 :: [.memWrite (sp0 + 0xfffffffffffffff0#64) 8, .memWrite (sp0 + 0xfffffffffffffff0#64 + 8#64) 8] ++
    (.pc 0x100edc0#64 :: [] ++
    (.pc 0x100edc4#64 :: [] ++
    (.pc 0x100edc8#64 :: [] ++
    (.pc 0x100edcc#64 :: [] ++
    (.pc 0x100edd0#64 :: [] ++
    (.pc 0x100edd4#64 :: [] ++
    (.pc 0x100edd8#64 :: [] ++
    (.pc 0x100eddc#64 :: [] ++
    (.pc 0x100ede0#64 :: [] ++
    (.pc 0x100ede4#64 :: [] ++
    (.pc 0x100dc38#64 :: [] ++
    (.pc 0x100dc14#64 :: [] ++
    (.pc 0x100dc18#64 :: [] ++
    (.pc 0x100dc1c#64 :: [] ++
    (.pc 0x100dc20#64 :: [] ++
    (.pc 0x100dc24#64 :: [] ++
    (.pc 0x100dc28#64 :: [] ++
    (.pc 0x100dc2c#64 :: [] ++
    (.pc 0x100dc30#64 :: eff ++
    (.pc 0x100dc34#64 :: [] ++
    (.pc 0x100ede8#64 :: [.memRead (sp0 + 0xfffffffffffffff0#64) 8, .memRead (sp0 + 0xfffffffffffffff0#64 + 8#64) 8] ++
    (.pc 0x100edec#64 :: [] ++
    (.pc 0x100b1fc#64 :: [.memWrite (sp0 + 0xffffffffffffffe0#64) 8, .memWrite (sp0 + 0xffffffffffffffe0#64 + 8#64) 8] ++
    (.pc 0x100b200#64 :: [] ++
    (.pc 0x100b204#64 :: [] ++
    (.pc 0x100b208#64 :: [.memWrite (sp0 + 0xfffffffffffffff0#64) 8] ++
    (.pc 0x100b20c#64 :: [] ++
    (.pc 0x100b210#64 :: [] ++
    (.pc 0x100b214#64 :: [.memRead (sp0 + 0xfffffffffffffff0#64) 8] ++
    (.pc 0x100b218#64 :: [.memRead (sp0 + 0xffffffffffffffe0#64) 8, .memRead (sp0 + 0xffffffffffffffe0#64 + 8#64) 8] ++
    (.pc 0x100b21c#64 :: [] ++
    ([]))))))))))))))))))))))))))))))))

end Path

/-- What the paths need of the entry state. -/
structure IoEntry (e : State) (entry : BitVec 64) (lo buf : BitVec 64) (n : Nat) : Prop where
  he : Entry e
  pc : e.pc = entry
  code : Code e.mem
  sp16 : e.sp.toNat % 16 = 0
  room : lo.toNat + 256 ≤ e.sp.toNat
  stack : ∀ a, stackBelow lo e.sp a → IsRw e.mem a ∧ ¬ InImage a
  a1 : e.regs.read 1 = buf
  a2 : e.regs.read 2 = BitVec.ofNat 64 n
  n64 : n < 2 ^ 64
  va : buf.toNat + n ≤ 2 ^ 48
  disj : ∀ a, InRange buf n a → ¬ stackBelow lo e.sp a

/-- The final state of either path. -/
structure IoFinal (e : State) (s' : State) (v : BitVec 64) : Prop where
  rf0 : s'.regs.read 0 = v
  saved : ∀ i : BitVec 5, 19 ≤ i.toNat → s'.regs.read i = e.regs.read i
  status : s'.status = .Running
  sp : s'.sp = e.sp
  pc : s'.pc = e.regs.read 30
  vregs : s'.vregs = e.vregs
  tpidr : s'.tpidrEl0 = e.tpidrEl0
  fpsr : s'.fpsr = e.fpsr
  dit : s'.dit = e.dit
  excl : s'.exclFails = e.exclFails

theorem saved_of (rf r0 : BitVec 5 → BitVec 64) (h19 : rf 19 = r0 19) (h29 : rf 29 = r0 29)
    (h30 : rf 30 = r0 30)
    (h : ∀ i : BitVec 5, 19 ≤ i.toNat → i ≠ 19 → i ≠ 29 → i ≠ 30 → rf i = r0 i) :
    ∀ i : BitVec 5, 19 ≤ i.toNat → rf i = r0 i := by
  intro i hi
  by_cases a : i = 19
  · rw [a]; exact h19
  by_cases b : i = 29
  · rw [b]; exact h29
  by_cases c : i = 30
  · rw [c]; exact h30
  exact h i hi a b c

theorem upd_ne' (r : BitVec 5 → BitVec 64) (i j : BitVec 5) (v : BitVec 64) (h : i ≠ j) :
    upd r j v i = r i := if_neg h

/-- `rf` agrees with `r0` on the callee-saved registers other than `x19`, `x29`, `x30`. -/
def ioOthers (rf r0 : BitVec 5 → BitVec 64) : Prop :=
  ∀ i : BitVec 5, 19 ≤ i.toNat → i ≠ 19 → i ≠ 29 → i ≠ 30 → rf i = r0 i

theorem others_refl (r0 : BitVec 5 → BitVec 64) : ioOthers r0 r0 := fun _ _ _ _ _ => rfl

theorem others_upd (rf r0 : BitVec 5 → BitVec 64) (j : BitVec 5) (v : BitVec 64)
    (hj : j.toNat < 19 ∨ j = 19 ∨ j = 29 ∨ j = 30) (h : ioOthers rf r0) : ioOthers (upd rf j v) r0 := by
  intro i hi a b c
  rw [upd_ne' _ _ _ _ (fun e => ?_)]
  · exact h i hi a b c
  · subst e
    rcases hj with hj | hj | hj | hj
    · omega
    · exact a hj
    · exact b hj
    · exact c hj

theorem canRead_inv {F : BitVec 64 → Prop} {m₀ m : Memory} (h : Inv F m₀ m) (a : BitVec 64)
    (n : Nat) (hc : m₀.canRead a n = true) : m.canRead a n = true := by
  have e1 : ∀ p (b : BitVec 64) (j : Nat), m.allPerm p b j = m₀.allPerm p b j := by
    intro p b j
    induction j generalizing b with
    | zero => rfl
    | succ j ih => unfold Mem.allPerm; rw [h.1, ih]
  have e2 : ∀ (b : BitVec 64) (j : Nat), m.allMetaReadable b j = m₀.allMetaReadable b j := by
    intro b j
    induction j generalizing b with
    | zero => rfl
    | succ j ih => unfold Mem.allMetaReadable; rw [metaReadable_eq m₀ m _ (h.2.1 _), ih]
  unfold Mem.canRead at *
  rw [e1, e2]; exact hc

theorem read_run (k : State → State) (hk : KernelOk k) (e : State) (lo buf : BitVec 64) (n : Nat)
    (H : IoEntry e readAddr lo buf n) (h0 : e.regs.read 0 = 0#64) (d : FdEntry)
    (hfd : e.os.fs.fds 0#64 = some d) (hkind : d.kind = .stdio) (hacc : d.accMode.canRead = true)
    (hbufrw : ∀ a, InRange buf n a → IsRw e.mem a)
    (chunk : List (BitVec 8))
    (hchunk : chunk = (e.os.fs.stdin.drop d.offset).take (min n MAX_RW_COUNT)) :
    ∃ s' eff, Run k e e s' (readTrace e.sp (e.regs.read 30) eff) ∧
      eff = (.svcObs 63#64 [0#64, buf, BitVec.ofNat 64 n] ::
        (if !(BitVec.ofNat 64 chunk.length).slt 0#64 && (BitVec.ofNat 64 chunk.length).toNat > 0
          then [.memWrite buf (BitVec.ofNat 64 chunk.length).toNat] else []) ++
        [.syscall (.read 0#32 (BitVec.ofNat 64 n).toNat (BitVec.ofNat 64 chunk.length))]) ∧
      IoFinal e s' (BitVec.ofNat 64 chunk.length) ∧
      Inv (fun a => InRange buf chunk.length a ∨ stackBelow lo e.sp a) e.mem s'.mem ∧
      readBytes s'.mem buf chunk.length = chunk ∧
      s'.os = { e.os with fs := (e.os.fs.setFd 0#64 (some { d with offset := d.offset + chunk.length })) } := by
  obtain ⟨he, hpc, hcode, hsp0, hlo, hstack, h1, h2, hn, hva, hdisj⟩ := H
  generalize hS : e.sp = sp0 at *
  have nb0 : SpLe e sp0 := ⟨by rw [hS]; exact Nat.le_refl _⟩
  have nb16 : SpLe e (sp0 + 0xfffffffffffffff0#64) :=
    ⟨by rw [hS]; exact nb_sub _ _ 256 (by omega) (by decide)⟩
  have nb32 : SpLe e (sp0 + 0xffffffffffffffe0#64) :=
    ⟨by rw [hS]; exact nb_sub _ _ 256 (by omega) (by decide)⟩
  generalize hR : e.regs.regs = r0
  have hr1 : r0 1 = buf := by rw [← hR]; exact h1
  have hr2 : r0 2 = BitVec.ofNat 64 n := by rw [← hR]; exact h2
  have hr0 : r0 0 = 0#64 := by rw [← hR]; exact h0
  have hr30 : e.regs.read 30 = r0 30 := by rw [← hR]; rfl
  have hlen : chunk.length ≤ n := by
    rw [hchunk, List.length_take]; omega
  have hlen' : chunk.length ≤ MAX_RW_COUNT := by
    rw [hchunk, List.length_take]; omega
  have hmax : MAX_RW_COUNT = 0x7ffff000 := rfl
  let F : BitVec 64 → Prop := fun a => InRange buf chunk.length a ∨ stackBelow lo sp0 a
  have inbuf : ∀ i, i < chunk.length → InRange buf chunk.length (buf + BitVec.ofNat 64 i) := by
    intro i hi
    unfold InRange
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  have mono : ∀ a, InRange buf chunk.length a → InRange buf n a := by
    intro a h; unfold InRange at *; omega
  have hF : ∀ a, F a → IsRw e.mem a := by
    rintro a (h | h)
    · exact hbufrw a (mono a h)
    · exact (hstack a h).1
  have s16 := sysStk sp0 lo 0xfffffffffffffff0#64 hlo (by decide) (by decide)
  have s8 : ∀ i, i < 8 → stackBelow lo sp0 (sp0 + 0xfffffffffffffff0#64 + 8#64 + BitVec.ofNat 64 i) := by
    rw [BitVec.add_assoc]; exact sysStk sp0 lo _ hlo (by decide) (by decide)
  have s32 := sysStk sp0 lo 0xffffffffffffffe0#64 hlo (by decide) (by decide)
  have s24 : ∀ i, i < 8 → stackBelow lo sp0 (sp0 + 0xffffffffffffffe0#64 + 8#64 + BitVec.ofNat 64 i) := by
    rw [BitVec.add_assoc]; exact sysStk sp0 lo _ hlo (by decide) (by decide)
  have rwS : ∀ a, (∀ i, i < 8 → stackBelow lo sp0 (a + BitVec.ofNat 64 i)) →
      ∀ i, i < 8 → IsRw e.mem (a + BitVec.ofNat 64 i) := fun a h i hi => (hstack _ (h i hi)).1
  have fS : ∀ a, (∀ i, i < 8 → stackBelow lo sp0 (a + BitVec.ofNat 64 i)) →
      ∀ i, i < 8 → F (a + BitVec.ofNat 64 i) := fun a h i hi => Or.inr (h i hi)
  let m1 : Memory := (e.mem.write64 (sp0 + 0xfffffffffffffff0#64) (r0 29)).write64
    (sp0 + 0xfffffffffffffff0#64 + 8#64) (r0 30)
  let m2 : Memory := m1.writeBytes buf chunk
  let m3 : Memory := (m2.write64 (sp0 + 0xffffffffffffffe0#64) (r0 29)).write64
    (sp0 + 0xffffffffffffffe0#64 + 8#64) (r0 30)
  let m4 : Memory := m3.write64 (sp0 + 0xfffffffffffffff0#64) (r0 19)
  have I0 : Inv F e.mem e.mem := Inv.refl _ _
  have I1 : Inv F e.mem m1 := (I0.write64 hF _ _ (fS _ s16)).write64 hF _ _ (fS _ s8)
  have I2 : Inv F e.mem m2 := I1.writeBytes hF _ _ (fun i hi => Or.inl (inbuf i hi))
  have I3 : Inv F e.mem m3 := (I2.write64 hF _ _ (fS _ s32)).write64 hF _ _ (fS _ s24)
  have I4 : Inv F e.mem m4 := I3.write64 hF _ _ (fS _ s16)
  have hc0 : Code e.mem := hcode
  have hc1 : Code m1 := I1.code hF hcode
  have hc2 : Code m2 := I2.code hF hcode
  have hc3 : Code m3 := I3.code hF hcode
  have hc4 : Code m4 := I4.code hF hcode
  have w1 : e.mem.canWrite (sp0 + 0xfffffffffffffff0#64) 8 = true := I0.canWrite _ _ (rwS _ s16)
  have w2 : e.mem.canWrite (sp0 + 0xfffffffffffffff0#64 + 8#64) 8 = true := I0.canWrite _ _ (rwS _ s8)
  have r1 : m2.canRead (sp0 + 0xfffffffffffffff0#64) 8 = true :=
    I2.canRead _ _ (fun i hi => IsRw.readable (rwS _ s16 i hi))
  have r2 : m2.canRead (sp0 + 0xfffffffffffffff0#64 + 8#64) 8 = true :=
    I2.canRead _ _ (fun i hi => IsRw.readable (rwS _ s8 i hi))
  have w3 : m2.canWrite (sp0 + 0xffffffffffffffe0#64) 8 = true := I2.canWrite _ _ (rwS _ s32)
  have w4 : m2.canWrite (sp0 + 0xffffffffffffffe0#64 + 8#64) 8 = true := I2.canWrite _ _ (rwS _ s24)
  have w5 : m3.canWrite (sp0 + 0xfffffffffffffff0#64) 8 = true := I3.canWrite _ _ (rwS _ s16)
  have r3 : m4.canRead (sp0 + 0xffffffffffffffe0#64) 8 = true :=
    I4.canRead _ _ (fun i hi => IsRw.readable (rwS _ s32 i hi))
  have r4 : m4.canRead (sp0 + 0xffffffffffffffe0#64 + 8#64) 8 = true :=
    I4.canRead _ _ (fun i hi => IsRw.readable (rwS _ s24 i hi))
  have r5 : m4.canRead (sp0 + 0xfffffffffffffff0#64) 8 = true :=
    I4.canRead _ _ (fun i hi => IsRw.readable (rwS _ s16 i hi))
  -- distinct slots
  have d1 : ∀ i, i < 8 → ∀ j, j < 8 → sp0 + 0xfffffffffffffff0#64 + BitVec.ofNat 64 i ≠
      sp0 + 0xfffffffffffffff0#64 + 8#64 + BitVec.ofNat 64 j := by
    rw [BitVec.add_assoc]; exact slot_ne _ _ _ (by decide) (by decide) (by decide)
  have d2 : ∀ i, i < 8 → ∀ j, j < 8 → sp0 + 0xffffffffffffffe0#64 + BitVec.ofNat 64 i ≠
      sp0 + 0xffffffffffffffe0#64 + 8#64 + BitVec.ofNat 64 j := by
    rw [BitVec.add_assoc]; exact slot_ne _ _ _ (by decide) (by decide) (by decide)
  have d3 : ∀ i, i < 8 → ∀ j, j < 8 → sp0 + 0xffffffffffffffe0#64 + BitVec.ofNat 64 i ≠
      sp0 + 0xfffffffffffffff0#64 + BitVec.ofNat 64 j :=
    slot_ne _ _ _ (by decide) (by decide) (by decide)
  have d4 : ∀ i, i < 8 → ∀ j, j < 8 → sp0 + 0xffffffffffffffe0#64 + 8#64 + BitVec.ofNat 64 i ≠
      sp0 + 0xfffffffffffffff0#64 + BitVec.ofNat 64 j := by
    rw [BitVec.add_assoc sp0]; exact slot_ne _ _ _ (by decide) (by decide) (by decide)
  -- stack bytes are not in the buffer
  have m2eq : ∀ a, (∀ i, i < 8 → stackBelow lo sp0 (a + BitVec.ofNat 64 i)) →
      m2.read64 a = m1.read64 a := by
    intro a h
    refine read64_congr _ _ _ (fun i hi => ?_)
    have : Inv (InRange buf chunk.length) m1 m2 := by
      refine (Inv.refl _ _).writeBytes (fun b hb => ?_) _ _ inbuf
      have f : F b := Or.inl hb
      have r := hF b f
      exact ⟨by rw [I1.1]; exact r.1, by rw [metaReadable_eq e.mem _ _ (I1.2.1 _)]; exact r.2⟩
    exact this.2.2 _ (fun hb => hdisj _ (mono _ hb) (h i hi))
  have v1 : m2.read64 (sp0 + 0xfffffffffffffff0#64) = r0 29 := by
    rw [m2eq _ s16]
    show ((e.mem.write64 _ _).write64 _ _).read64 _ = _
    rw [read64_write64_disj _ _ _ _ d1, read64_write64_same]
  have v2 : m2.read64 (sp0 + 0xfffffffffffffff0#64 + 8#64) = r0 30 := by
    rw [m2eq _ s8]; exact read64_write64_same _ _ _
  have v3 : m4.read64 (sp0 + 0xffffffffffffffe0#64) = r0 29 := by
    show ((((m2.write64 _ _).write64 _ _).write64 _ _)).read64 _ = _
    rw [read64_write64_disj _ _ _ _ d3, read64_write64_disj _ _ _ _ d2, read64_write64_same]
  have v4 : m4.read64 (sp0 + 0xffffffffffffffe0#64 + 8#64) = r0 30 := by
    show ((((m2.write64 _ _).write64 _ _).write64 _ _)).read64 _ = _
    rw [read64_write64_disj _ _ _ _ d4, read64_write64_same]
  have v5 : m4.read64 (sp0 + 0xfffffffffffffff0#64) = r0 19 := read64_write64_same _ _ _
  have hspA : (sp0 + 0xfffffffffffffff0#64).toNat % 16 = 0 := al16 _ _ hsp0 (by decide)
  have hspB : (sp0 + 0xffffffffffffffe0#64).toNat % 16 = 0 := al16 _ _ hsp0 (by decide)
  have sx : ∀ (r : BitVec 5 → BitVec 64) (sp pc : BitVec 64) (ps : PState) (m : Memory),
      r 0 = 0#64 → (mk e r sp pc ps m).writeReg .W64 (.gpr 1) (evalBitfield .W64 .SBFM
        ((mk e r sp pc ps m).readReg .W64 (.gpr 1)) ((mk e r sp pc ps m).readReg .W64 (.gpr 0)) 0 31)
      = mk e (upd r 1 0#64) sp pc ps m := by
    intro r sp pc ps m h
    have a : (mk e r sp pc ps m).readReg .W64 (.gpr 0) = 0#64 := h
    rw [a]
    have b : ∀ x : BitVec 64, evalBitfield .W64 .SBFM x 0#64 0 31 = 0#64 := fun _ => rfl
    rw [b]
    rfl
  have flag : ∀ x : Nat, x ≤ n → x ≤ MAX_RW_COUNT →
      ConditionHolds .HI (AddWithCarry64 (BitVec.ofNat 64 x) ((0x001#12).zeroExtend 64 <<< 12) false).2
        = false := by
    intro x _ hx
    refine flag_hi _ ?_
    rw [BitVec.toNat_ofNat]; omega
  have hflag := flag chunk.length hlen hlen'
  -- the state after the supervisor call
  let e' : State := { e with os := { e.os with
    fs := (e.os.fs.setFd 0#64 (some { d with offset := d.offset + chunk.length })) } }
  have he' : Entry e' := ⟨he.run, he.dit, he.ret⟩
  refine ⟨?s, ?eff, ?run, ?eq, ?fin, ?inv, ?bytes, ?os⟩
  case eq => exact rfl
  case run =>
    have start : e = mk e r0 sp0 0x100ed88#64 e.pstate e.mem := by
      rw [← hR, ← hS, show (0x100ed88#64 : BitVec 64) = e.pc from hpc.symm]; rfl
    unfold readTrace
    refine Eq.mpr (congrArg (fun s => Run k e s _ _) start) ?_
    refine i_stp_pre he 0xdd88 29 30 0xfffffffffffffff0#64 (sp0 + 0xfffffffffffffff0#64) (sp0 + 0xfffffffffffffff0#64 + 8#64) (r0 29) (r0 30) hc0 rfl (by omega) (by decide +kernel) rfl rfl rfl rfl hsp0 rfl rfl w1 w2 (hspn := ⟨nb0.le⟩) ?_
    refine i_mov he 0xdd8c 4 1 hc1 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb16.le⟩) ?_
    refine i_mov he 0xdd90 3 2 hc1 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb16.le⟩) ?_
    refine i_movsp he 0xdd94 29 hc1 rfl (by omega) (by decide +kernel) rfl (hspn := ⟨nb16.le⟩) ?_
    refine i_sbfm he 0xdd98 .W64 1 0 0 31 0#64 hc1 rfl (by omega) (by decide +kernel) rfl (sx _ _ _ _ _ hr0) (hspn := ⟨nb16.le⟩) ?_
    refine i_mov he 0xdd9c 2 4 hc1 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb16.le⟩) ?_
    refine i_movz he 0xdda0 6 0x0#16 0x0#64 hc1 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb16.le⟩) ?_
    refine i_movz he 0xdda4 5 0x0#16 0x0#64 hc1 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb16.le⟩) ?_
    refine i_movz he 0xdda8 4 0x0#16 0x0#64 hc1 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb16.le⟩) ?_
    refine i_movz he 0xddac 0 0x3f#16 0x3f#64 hc1 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb16.le⟩) ?_
    refine i_bl he 0xddb0 0xffffffffffffee88#64 0x100dc38#64 0x100edb4#64 hc1 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb16.le⟩) ?_
    refine i_b he 0xcc38 0xffffffffffffffdc#64 0x100dc14#64 hc1 rfl (by omega) (by decide +kernel) rfl (hspn := ⟨nb16.le⟩) ?_
    refine i_mov he 0xcc14 8 0 hc1 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb16.le⟩) ?_
    refine i_mov he 0xcc18 0 1 hc1 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb16.le⟩) ?_
    refine i_mov he 0xcc1c 1 2 hc1 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb16.le⟩) ?_
    refine i_mov he 0xcc20 2 3 hc1 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb16.le⟩) ?_
    refine i_mov he 0xcc24 3 4 hc1 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb16.le⟩) ?_
    refine i_mov he 0xcc28 4 5 hc1 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb16.le⟩) ?_
    refine i_mov he 0xcc2c 5 6 hc1 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb16.le⟩) ?_

    refine i_read he hk 0xcc30 buf n d chunk hc1 rfl (by omega) (by decide +kernel) rfl rfl hr1
      hr2 hn hva hfd hkind hacc hchunk ?hw ?hfroz (hspn := ⟨nb16.le⟩) ?_
    case hw => exact I1.canWrite _ _ (fun i hi => hbufrw _ (mono _ (inbuf i hi)))
    case hfroz =>
      intro a hf
      refine cells_writeBytes _ _ _ _ (fun i hi e1 => ?_)
      have r := (hbufrw _ (mono _ (inbuf i hi))).1
      rw [← e1, ← I1.1, ] at r
      rw [r] at hf
      exact Bool.noConfusion hf
    have he'' := he'
    refine i_ret he' 0xcc34 30 0x100edb4#64 hc2 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb16.le⟩) ?_
    refine i_ldp_post he' 0xddb4 29 30 0x10#64 (sp0 + 0xfffffffffffffff0#64 + 8#64) sp0 (r0 29) (r0 30) hc2 rfl (by omega) (by decide +kernel) rfl rfl hspA (by rw [BitVec.add_assoc]; exact BitVec.add_zero sp0) rfl r1 r2 v1 v2 (hspn := ⟨nb16.le⟩) ?_
    refine i_b he' 0xddb8 0xffffffffffffc444#64 0x100b1fc#64 hc2 rfl (by omega) (by decide +kernel) rfl (hspn := ⟨nb0.le⟩) ?_
    refine i_stp_pre he' 0xa1fc 29 30 0xffffffffffffffe0#64 (sp0 + 0xffffffffffffffe0#64) (sp0 + 0xffffffffffffffe0#64 + 8#64) (r0 29) (r0 30) hc2 rfl (by omega) (by decide +kernel) rfl rfl rfl rfl hsp0 rfl rfl w3 w4 (hspn := ⟨nb0.le⟩) ?_
    refine i_cmn he' 0xa200 0 0x001#12 hc3 rfl (by omega) (by decide +kernel) rfl (hspn := ⟨nb32.le⟩) ?_
    refine i_movsp he' 0xa204 29 hc3 rfl (by omega) (by decide +kernel) rfl (hspn := ⟨nb32.le⟩) ?_
    refine i_str he' 0xa208 19 0x10#64 (sp0 + 0xfffffffffffffff0#64) (r0 19) hc3 rfl (by omega) (by decide +kernel) rfl rfl hspB (by rw [BitVec.add_assoc]; rfl) w5 (hspn := ⟨nb32.le⟩) ?_
    refine i_mov he' 0xa20c 19 0 hc4 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb32.le⟩) ?_
    refine i_bcond he' 0xa210 .HI 0x10#64 0x100b214#64 hc4 rfl (by omega) (by decide +kernel) ((if_neg (fun h => Bool.false_ne_true (hflag.symm.trans h))).trans rfl) (hspn := ⟨nb32.le⟩) ?_
    refine i_ldr he' 0xa214 19 .sp 0x10#64 (sp0 + 0xfffffffffffffff0#64) (r0 19) hc4 rfl (by omega) (by decide +kernel) rfl (al_sp hspB _ rfl) (by rw [rd_sp, BitVec.add_assoc]; rfl) r5 v5 (hspn := ⟨nb32.le⟩) ?_
    refine i_ldp_post he' 0xa218 29 30 0x20#64 (sp0 + 0xffffffffffffffe0#64 + 8#64) sp0 (r0 29) (r0 30) hc4 rfl (by omega) (by decide +kernel) rfl rfl hspB (by rw [BitVec.add_assoc]; exact BitVec.add_zero sp0) rfl r3 r4 v3 v4 (hspn := ⟨nb32.le⟩) ?_
    refine i_ret he' 0xa21c 30 (r0 30) hc4 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb0.le⟩) ?_

    refine run_done ?_ ?_ ?_
    exact he.run
    exact hr30.symm
    exact hS.symm
  case fin =>
    exact
      { rf0 := rfl
        saved := fun i hi => by
          rw [show e.regs.read i = r0 i by rw [← hR]; rfl]
          refine saved_of _ r0 ?_ ?_ ?_ ?_ i hi
          · rfl
          · rfl
          · rfl
          · show ioOthers _ r0
            repeat' (first | exact others_refl _ | refine others_upd _ _ _ _ (by decide) ?_)
        status := he.run
        sp := hS.symm
        pc := hr30.symm
        vregs := rfl
        tpidr := rfl
        fpsr := rfl
        dit := rfl
        excl := rfl }
  case inv =>
    dsimp only [mk]
    exact I4
  case bytes =>
    have hl : chunk.length ≤ 2 ^ 64 := by omega
    dsimp only [mk]
    show readBytes m4 buf chunk.length = chunk
    apply List.ext_getElem
    · exact length_readBytes _ _ _
    · intro i h1' h2'
      rw [getElem_readBytes]
      have keep : m4.read8 (buf + BitVec.ofNat 64 i) = m2.read8 (buf + BitVec.ofNat 64 i) := by
        have nb := hdisj _ (mono _ (inbuf i h2'))
        have o : ∀ a, (∀ j, j < 8 → stackBelow lo sp0 (a + BitVec.ofNat 64 j)) →
            ∀ j, j < 8 → buf + BitVec.ofNat 64 i ≠ a + BitVec.ofNat 64 j :=
          fun a h j hj c => nb (c ▸ h j hj)
        show ((((m2.write64 _ _).write64 _ _).write64 _ _)).read8 _ = _
        rw [read8_write64_other _ _ _ _ (o _ s16), read8_write64_other _ _ _ _ (o _ s24),
          read8_write64_other _ _ _ _ (o _ s32)]
      rw [keep, getD_writeBytes m1 buf chunk hl i h2', List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem h2']
      rfl
  case os => rfl

theorem write_run (k : State → State) (hk : KernelOk k) (e : State) (lo buf : BitVec 64) (n : Nat)
    (H : IoEntry e writeAddr lo buf n) (h0 : e.regs.read 0 = 1#64) (cnt : Nat)
    (hcnt : cnt = min n MAX_RW_COUNT) (hcr : e.mem.canRead buf cnt = true) :
    ∃ s' eff, Run k e e s' (writeTrace e.sp (e.regs.read 30) eff) ∧
      eff = (.svcObs 64#64 [1#64, buf, BitVec.ofNat 64 n] ::
        (if !(BitVec.ofNat 64 cnt).slt 0#64 && (BitVec.ofNat 64 cnt).toNat > 0
          then [.memRead buf (BitVec.ofNat 64 cnt).toNat] else []) ++
        [.syscall (.write 1#32 (some (readBytes e.mem buf cnt)) (BitVec.ofNat 64 cnt))]) ∧
      IoFinal e s' (BitVec.ofNat 64 cnt) ∧
      Inv (stackBelow lo e.sp) e.mem s'.mem ∧
      s'.os = { e.os with trace := e.os.trace ++ TraceEvent.ofBytes .stdout (readBytes e.mem buf cnt) } := by
  obtain ⟨he, hpc, hcode, hsp0, hlo, hstack, h1, h2, hn, hva, hdisj⟩ := H
  generalize hS : e.sp = sp0 at *
  have nb0 : SpLe e sp0 := ⟨by rw [hS]; exact Nat.le_refl _⟩
  have nb16 : SpLe e (sp0 + 0xfffffffffffffff0#64) :=
    ⟨by rw [hS]; exact nb_sub _ _ 256 (by omega) (by decide)⟩
  have nb32 : SpLe e (sp0 + 0xffffffffffffffe0#64) :=
    ⟨by rw [hS]; exact nb_sub _ _ 256 (by omega) (by decide)⟩
  generalize hR : e.regs.regs = r0
  have hr1 : r0 1 = buf := by rw [← hR]; exact h1
  have hr2 : r0 2 = BitVec.ofNat 64 n := by rw [← hR]; exact h2
  have hr0 : r0 0 = 1#64 := by rw [← hR]; exact h0
  have hr30 : e.regs.read 30 = r0 30 := by rw [← hR]; rfl
  have hlen : cnt ≤ n := by rw [hcnt]; omega
  have hlen' : cnt ≤ MAX_RW_COUNT := by rw [hcnt]; omega
  have hmax : MAX_RW_COUNT = 0x7ffff000 := rfl
  let F : BitVec 64 → Prop := stackBelow lo sp0
  have inbuf : ∀ i, i < cnt → InRange buf n (buf + BitVec.ofNat 64 i) := by
    intro i hi
    unfold InRange
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  have hF : ∀ a, F a → IsRw e.mem a := fun a h => (hstack a h).1
  have s16 := sysStk sp0 lo 0xfffffffffffffff0#64 hlo (by decide) (by decide)
  have s8 : ∀ i, i < 8 → stackBelow lo sp0 (sp0 + 0xfffffffffffffff0#64 + 8#64 + BitVec.ofNat 64 i) := by
    rw [BitVec.add_assoc]; exact sysStk sp0 lo _ hlo (by decide) (by decide)
  have s32 := sysStk sp0 lo 0xffffffffffffffe0#64 hlo (by decide) (by decide)
  have s24 : ∀ i, i < 8 → stackBelow lo sp0 (sp0 + 0xffffffffffffffe0#64 + 8#64 + BitVec.ofNat 64 i) := by
    rw [BitVec.add_assoc]; exact sysStk sp0 lo _ hlo (by decide) (by decide)
  have rwS : ∀ a, (∀ i, i < 8 → stackBelow lo sp0 (a + BitVec.ofNat 64 i)) →
      ∀ i, i < 8 → IsRw e.mem (a + BitVec.ofNat 64 i) := fun a h i hi => (hstack _ (h i hi)).1
  have fS : ∀ a, (∀ i, i < 8 → stackBelow lo sp0 (a + BitVec.ofNat 64 i)) →
      ∀ i, i < 8 → F (a + BitVec.ofNat 64 i) := fun a h i hi => h i hi
  let m1 : Memory := (e.mem.write64 (sp0 + 0xfffffffffffffff0#64) (r0 29)).write64
    (sp0 + 0xfffffffffffffff0#64 + 8#64) (r0 30)
  let m2 : Memory := m1
  let m3 : Memory := (m2.write64 (sp0 + 0xffffffffffffffe0#64) (r0 29)).write64
    (sp0 + 0xffffffffffffffe0#64 + 8#64) (r0 30)
  let m4 : Memory := m3.write64 (sp0 + 0xfffffffffffffff0#64) (r0 19)
  have I0 : Inv F e.mem e.mem := Inv.refl _ _
  have I1 : Inv F e.mem m1 := (I0.write64 hF _ _ (fS _ s16)).write64 hF _ _ (fS _ s8)
  have I2 : Inv F e.mem m2 := I1
  have I3 : Inv F e.mem m3 := (I2.write64 hF _ _ (fS _ s32)).write64 hF _ _ (fS _ s24)
  have I4 : Inv F e.mem m4 := I3.write64 hF _ _ (fS _ s16)
  have hc0 : Code e.mem := hcode
  have hc1 : Code m1 := I1.code hF hcode
  have hc2 : Code m2 := I2.code hF hcode
  have hc3 : Code m3 := I3.code hF hcode
  have hc4 : Code m4 := I4.code hF hcode
  have w1 : e.mem.canWrite (sp0 + 0xfffffffffffffff0#64) 8 = true := I0.canWrite _ _ (rwS _ s16)
  have w2 : e.mem.canWrite (sp0 + 0xfffffffffffffff0#64 + 8#64) 8 = true := I0.canWrite _ _ (rwS _ s8)
  have r1 : m2.canRead (sp0 + 0xfffffffffffffff0#64) 8 = true :=
    I2.canRead _ _ (fun i hi => IsRw.readable (rwS _ s16 i hi))
  have r2 : m2.canRead (sp0 + 0xfffffffffffffff0#64 + 8#64) 8 = true :=
    I2.canRead _ _ (fun i hi => IsRw.readable (rwS _ s8 i hi))
  have w3 : m2.canWrite (sp0 + 0xffffffffffffffe0#64) 8 = true := I2.canWrite _ _ (rwS _ s32)
  have w4 : m2.canWrite (sp0 + 0xffffffffffffffe0#64 + 8#64) 8 = true := I2.canWrite _ _ (rwS _ s24)
  have w5 : m3.canWrite (sp0 + 0xfffffffffffffff0#64) 8 = true := I3.canWrite _ _ (rwS _ s16)
  have r3 : m4.canRead (sp0 + 0xffffffffffffffe0#64) 8 = true :=
    I4.canRead _ _ (fun i hi => IsRw.readable (rwS _ s32 i hi))
  have r4 : m4.canRead (sp0 + 0xffffffffffffffe0#64 + 8#64) 8 = true :=
    I4.canRead _ _ (fun i hi => IsRw.readable (rwS _ s24 i hi))
  have r5 : m4.canRead (sp0 + 0xfffffffffffffff0#64) 8 = true :=
    I4.canRead _ _ (fun i hi => IsRw.readable (rwS _ s16 i hi))
  -- distinct slots
  have d1 : ∀ i, i < 8 → ∀ j, j < 8 → sp0 + 0xfffffffffffffff0#64 + BitVec.ofNat 64 i ≠
      sp0 + 0xfffffffffffffff0#64 + 8#64 + BitVec.ofNat 64 j := by
    rw [BitVec.add_assoc]; exact slot_ne _ _ _ (by decide) (by decide) (by decide)
  have d2 : ∀ i, i < 8 → ∀ j, j < 8 → sp0 + 0xffffffffffffffe0#64 + BitVec.ofNat 64 i ≠
      sp0 + 0xffffffffffffffe0#64 + 8#64 + BitVec.ofNat 64 j := by
    rw [BitVec.add_assoc]; exact slot_ne _ _ _ (by decide) (by decide) (by decide)
  have d3 : ∀ i, i < 8 → ∀ j, j < 8 → sp0 + 0xffffffffffffffe0#64 + BitVec.ofNat 64 i ≠
      sp0 + 0xfffffffffffffff0#64 + BitVec.ofNat 64 j :=
    slot_ne _ _ _ (by decide) (by decide) (by decide)
  have d4 : ∀ i, i < 8 → ∀ j, j < 8 → sp0 + 0xffffffffffffffe0#64 + 8#64 + BitVec.ofNat 64 i ≠
      sp0 + 0xfffffffffffffff0#64 + BitVec.ofNat 64 j := by
    rw [BitVec.add_assoc sp0]; exact slot_ne _ _ _ (by decide) (by decide) (by decide)
  have v1 : m2.read64 (sp0 + 0xfffffffffffffff0#64) = r0 29 := by
    show ((e.mem.write64 _ _).write64 _ _).read64 _ = _
    rw [read64_write64_disj _ _ _ _ d1, read64_write64_same]
  have v2 : m2.read64 (sp0 + 0xfffffffffffffff0#64 + 8#64) = r0 30 := by
    exact read64_write64_same _ _ _
  have v3 : m4.read64 (sp0 + 0xffffffffffffffe0#64) = r0 29 := by
    show ((((m2.write64 _ _).write64 _ _).write64 _ _)).read64 _ = _
    rw [read64_write64_disj _ _ _ _ d3, read64_write64_disj _ _ _ _ d2, read64_write64_same]
  have v4 : m4.read64 (sp0 + 0xffffffffffffffe0#64 + 8#64) = r0 30 := by
    show ((((m2.write64 _ _).write64 _ _).write64 _ _)).read64 _ = _
    rw [read64_write64_disj _ _ _ _ d4, read64_write64_same]
  have v5 : m4.read64 (sp0 + 0xfffffffffffffff0#64) = r0 19 := read64_write64_same _ _ _
  have hspA : (sp0 + 0xfffffffffffffff0#64).toNat % 16 = 0 := al16 _ _ hsp0 (by decide)
  have hspB : (sp0 + 0xffffffffffffffe0#64).toNat % 16 = 0 := al16 _ _ hsp0 (by decide)
  have sx : ∀ (r : BitVec 5 → BitVec 64) (sp pc : BitVec 64) (ps : PState) (m : Memory),
      r 0 = 1#64 → (mk e r sp pc ps m).writeReg .W64 (.gpr 1) (evalBitfield .W64 .SBFM
        ((mk e r sp pc ps m).readReg .W64 (.gpr 1)) ((mk e r sp pc ps m).readReg .W64 (.gpr 0)) 0 31)
      = mk e (upd r 1 1#64) sp pc ps m := by
    intro r sp pc ps m h
    have a : (mk e r sp pc ps m).readReg .W64 (.gpr 0) = 1#64 := h
    rw [a]
    have b : ∀ x : BitVec 64, evalBitfield .W64 .SBFM x 1#64 0 31 = 1#64 := fun _ => rfl
    rw [b]
    rfl
  have flag : ∀ x : Nat, x ≤ n → x ≤ MAX_RW_COUNT →
      ConditionHolds .HI (AddWithCarry64 (BitVec.ofNat 64 x) ((0x001#12).zeroExtend 64 <<< 12) false).2
        = false := by
    intro x _ hx
    refine flag_hi _ ?_
    rw [BitVec.toNat_ofNat]; omega
  have hflag := flag cnt hlen hlen'
  -- the state after the supervisor call
  let e' : State := { e with os := { e.os with
    trace := e.os.trace ++ TraceEvent.ofBytes .stdout (m1.readBytes buf cnt) } }
  have he' : Entry e' := ⟨he.run, he.dit, he.ret⟩
  refine ⟨?s, ?eff, ?run, ?eq, ?fin, ?inv, ?os⟩
  case eq =>
    have rb : m1.readBytes buf cnt = readBytes e.mem buf cnt := by
      rw [memReadBytes_eq]
      refine List.map_congr_left (fun i hi => I1.2.2 _ (fun hs => ?_))
      exact hdisj _ (inbuf i (List.mem_range.1 hi)) hs
    rw [← rb]
  case run =>
    have start : e = mk e r0 sp0 0x100edbc#64 e.pstate e.mem := by
      rw [← hR, ← hS, show (0x100edbc#64 : BitVec 64) = e.pc from hpc.symm]; rfl
    unfold writeTrace
    refine Eq.mpr (congrArg (fun s => Run k e s _ _) start) ?_
    refine i_stp_pre he 0xddbc 29 30 0xfffffffffffffff0#64 (sp0 + 0xfffffffffffffff0#64) (sp0 + 0xfffffffffffffff0#64 + 8#64) (r0 29) (r0 30) hc0 rfl (by omega) (by decide +kernel) rfl rfl rfl rfl hsp0 rfl rfl w1 w2 (hspn := ⟨nb0.le⟩) ?_
    refine i_mov he 0xddc0 4 1 hc1 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb16.le⟩) ?_
    refine i_mov he 0xddc4 3 2 hc1 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb16.le⟩) ?_
    refine i_movsp he 0xddc8 29 hc1 rfl (by omega) (by decide +kernel) rfl (hspn := ⟨nb16.le⟩) ?_
    refine i_sbfm he 0xddcc .W64 1 0 0 31 1#64 hc1 rfl (by omega) (by decide +kernel) rfl (sx _ _ _ _ _ hr0) (hspn := ⟨nb16.le⟩) ?_
    refine i_mov he 0xddd0 2 4 hc1 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb16.le⟩) ?_
    refine i_movz he 0xddd4 6 0x0#16 0x0#64 hc1 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb16.le⟩) ?_
    refine i_movz he 0xddd8 5 0x0#16 0x0#64 hc1 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb16.le⟩) ?_
    refine i_movz he 0xdddc 4 0x0#16 0x0#64 hc1 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb16.le⟩) ?_
    refine i_movz he 0xdde0 0 0x40#16 0x40#64 hc1 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb16.le⟩) ?_
    refine i_bl he 0xdde4 0xffffffffffffee54#64 0x100dc38#64 0x100ede8#64 hc1 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb16.le⟩) ?_
    refine i_b he 0xcc38 0xffffffffffffffdc#64 0x100dc14#64 hc1 rfl (by omega) (by decide +kernel) rfl (hspn := ⟨nb16.le⟩) ?_
    refine i_mov he 0xcc14 8 0 hc1 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb16.le⟩) ?_
    refine i_mov he 0xcc18 0 1 hc1 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb16.le⟩) ?_
    refine i_mov he 0xcc1c 1 2 hc1 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb16.le⟩) ?_
    refine i_mov he 0xcc20 2 3 hc1 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb16.le⟩) ?_
    refine i_mov he 0xcc24 3 4 hc1 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb16.le⟩) ?_
    refine i_mov he 0xcc28 4 5 hc1 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb16.le⟩) ?_
    refine i_mov he 0xcc2c 5 6 hc1 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb16.le⟩) ?_

    have rb : m1.readBytes buf cnt = readBytes e.mem buf cnt := by
      rw [memReadBytes_eq]
      refine List.map_congr_left (fun i hi => I1.2.2 _ (fun hs => ?_))
      exact hdisj _ (inbuf i (List.mem_range.1 hi)) hs
    have hrd : m1.canRead buf cnt = true := canRead_inv I1 _ _ hcr
    refine i_write he hk 0xcc30 buf n cnt hc1 rfl (by omega) (by decide +kernel) rfl rfl hr1
      hr2 hn hva hcnt hrd (hspn := ⟨nb16.le⟩) ?_
    have he'' := he'
    refine i_ret he' 0xcc34 30 0x100ede8#64 hc2 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb16.le⟩) ?_
    refine i_ldp_post he' 0xdde8 29 30 0x10#64 (sp0 + 0xfffffffffffffff0#64 + 8#64) sp0 (r0 29) (r0 30) hc2 rfl (by omega) (by decide +kernel) rfl rfl hspA (by rw [BitVec.add_assoc]; exact BitVec.add_zero sp0) rfl r1 r2 v1 v2 (hspn := ⟨nb16.le⟩) ?_
    refine i_b he' 0xddec 0xffffffffffffc410#64 0x100b1fc#64 hc2 rfl (by omega) (by decide +kernel) rfl (hspn := ⟨nb0.le⟩) ?_
    refine i_stp_pre he' 0xa1fc 29 30 0xffffffffffffffe0#64 (sp0 + 0xffffffffffffffe0#64) (sp0 + 0xffffffffffffffe0#64 + 8#64) (r0 29) (r0 30) hc2 rfl (by omega) (by decide +kernel) rfl rfl rfl rfl hsp0 rfl rfl w3 w4 (hspn := ⟨nb0.le⟩) ?_
    refine i_cmn he' 0xa200 0 0x001#12 hc3 rfl (by omega) (by decide +kernel) rfl (hspn := ⟨nb32.le⟩) ?_
    refine i_movsp he' 0xa204 29 hc3 rfl (by omega) (by decide +kernel) rfl (hspn := ⟨nb32.le⟩) ?_
    refine i_str he' 0xa208 19 0x10#64 (sp0 + 0xfffffffffffffff0#64) (r0 19) hc3 rfl (by omega) (by decide +kernel) rfl rfl hspB (by rw [BitVec.add_assoc]; rfl) w5 (hspn := ⟨nb32.le⟩) ?_
    refine i_mov he' 0xa20c 19 0 hc4 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb32.le⟩) ?_
    refine i_bcond he' 0xa210 .HI 0x10#64 0x100b214#64 hc4 rfl (by omega) (by decide +kernel) ((if_neg (fun h => Bool.false_ne_true (hflag.symm.trans h))).trans rfl) (hspn := ⟨nb32.le⟩) ?_
    refine i_ldr he' 0xa214 19 .sp 0x10#64 (sp0 + 0xfffffffffffffff0#64) (r0 19) hc4 rfl (by omega) (by decide +kernel) rfl (al_sp hspB _ rfl) (by rw [rd_sp, BitVec.add_assoc]; rfl) r5 v5 (hspn := ⟨nb32.le⟩) ?_
    refine i_ldp_post he' 0xa218 29 30 0x20#64 (sp0 + 0xffffffffffffffe0#64 + 8#64) sp0 (r0 29) (r0 30) hc4 rfl (by omega) (by decide +kernel) rfl rfl hspB (by rw [BitVec.add_assoc]; exact BitVec.add_zero sp0) rfl r3 r4 v3 v4 (hspn := ⟨nb32.le⟩) ?_
    refine i_ret he' 0xa21c 30 (r0 30) hc4 rfl (by omega) (by decide +kernel) rfl rfl (hspn := ⟨nb0.le⟩) ?_

    refine run_done ?_ ?_ ?_
    exact he.run
    exact hr30.symm
    exact hS.symm
  case fin =>
    exact
      { rf0 := rfl
        saved := fun i hi => by
          rw [show e.regs.read i = r0 i by rw [← hR]; rfl]
          refine saved_of _ r0 ?_ ?_ ?_ ?_ i hi
          · rfl
          · rfl
          · rfl
          · show ioOthers _ r0
            repeat' (first | exact others_refl _ | refine others_upd _ _ _ _ (by decide) ?_)
        status := he.run
        sp := hS.symm
        pc := hr30.symm
        vregs := rfl
        tpidr := rfl
        fpsr := rfl
        dit := rfl
        excl := rfl }
  case inv =>
    dsimp only [mk]
    exact I4
  case os =>
    have rb : m1.readBytes buf cnt = readBytes e.mem buf cnt := by
      rw [memReadBytes_eq]
      refine List.map_congr_left (fun i hi => I1.2.2 _ (fun hs => ?_))
      exact hdisj _ (inbuf i (List.mem_range.1 hi)) hs
    rw [← rb]
    rfl

/-! ## The contracts -/

theorem erase_ofBytes (l : List (BitVec 8)) :
    (TraceEvent.ofBytes .stdout l).map eraseEvent =
      List.replicate l.length (TraceEvent.writeByte .stdout 0#8) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    show TraceEvent.writeByte .stdout 0#8 :: (TraceEvent.ofBytes .stdout l).map eraseEvent = _
    rw [ih]; rfl

theorem entry_of {s : State} {entry buf lo : BitVec 64} {n : Nat} {sec : Secrets}
    {sh : PlainShape} (hargs : sh.need = 256) (hpc : s.pc = entry) (hrun : s.status = .Running)
    (hdit : s.dit = true) (hsp : s.sp.toNat % 16 = 0) (hret : (s.regs.read 30).toNat < 0x100b000)
    (himg : ImageLoaded s) (h : PlainPre sec lo sh s)
    (h1 : s.regs.read 1 = buf) (h2 : s.regs.read 2 = BitVec.ofNat 64 n)
    (hn : n < 2 ^ 64) (hva : buf.toNat + n ≤ 2 ^ 48)
    (hd : ∀ a, InRange buf n a → ¬ stackBelow lo s.sp a) : IoEntry s entry lo buf n := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hroom, _, hst⟩ := h
  exact ⟨⟨hrun, hdit, hret⟩, hpc, code_of_loaded himg, hsp, by omega, hst, h1, h2, hn, hva, hd⟩

theorem not_got_of_stack {s : State} {lo : BitVec 64}
    (h : ∀ a, stackBelow lo s.sp a → IsRw s.mem a ∧ ¬ InImage a) :
    ∀ a, stackBelow lo s.sp a → ¬ InGot a := fun a ha hg => (h a ha).2 (Q785.got_img a hg)

theorem not_frozen_of_stack {s : State} {lo : BitVec 64}
    (h : ∀ a, stackBelow lo s.sp a → IsRw s.mem a ∧ ¬ InImage a) :
    ∀ a, stackBelow lo s.sp a → ¬ FrozenStatic a := fun a ha hg => (h a ha).2 (Q785.frozen_img a hg)

theorem callStop_of {e s : State} {v : BitVec 64} (F : IoFinal e s v) : CallStop e s :=
  Or.inl ⟨F.status, F.pc, F.sp⟩

theorem ioOk (k : State → State) (hk : KernelOk k) : IoOk (kernelProgram k) := by
  constructor
  · refine ⟨ctRun_of_runs k ?_, ?nest⟩
    intro p s1 s2 hpc1 hrun1 img1 img2 _ _ pre1 pre2 low
    obtain ⟨-, dit1, al1, ret1, plain1, ⟨d1, fd1, kd1, acc1, off1⟩, bnd1⟩ := pre1
    have hpc2 : s2.pc = readAddr := by
      rw [← low.2.2.2.2.2.2.2.2.1]; exact hpc1
    have hrun2 : s2.status = .Running := by
      rw [← low.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hrun1
    obtain ⟨-, dit2, al2, ret2, plain2, ⟨d2, fd2, kd2, acc2, off2⟩, bnd2⟩ := pre2
    have os := low.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have fds : s1.os.fs.fds = s2.os.fs.fds := os.2.2.2.1
    have slen : s1.os.fs.stdin.length = s2.os.fs.stdin.length := os.2.2.2.2.1
    have dd : d2 = d1 := by
      rw [← fds, fd1] at fd2; exact (Option.some.inj fd2).symm
    subst dd
    have sp12 : s2.sp = s1.sp := (low.2.2.2.2.2.2.2.1).symm
    have r30 : s2.regs.read 30 = s1.regs.read 30 :=
      (low.1 30 plain1.2.2.2.2.2.1).symm
    -- the arguments
    have args : ∀ s : State, PlainPre p.sec p.stackLo (readShape p) s →
        s.regs.read 0 = 0#64 ∧ s.regs.read 1 = p.arg.buf ∧ s.regs.read 2 = BitVec.ofNat 64 p.arg.n ∧
        p.arg.n < 2 ^ 64 ∧ (∀ a, InRange p.arg.buf p.arg.n a → IsRw s.mem a) ∧
        (∀ a, InRange p.arg.buf p.arg.n a → ¬ stackBelow p.stackLo s.sp a) ∧
        (∀ a, InRange p.arg.buf p.arg.n a → ¬ FrozenStatic a) := by
      intro s h
      obtain ⟨ha, _, _, _, _, _, hlen, _, hrw, hdis, hgot, _, _⟩ := h
      have mem1 : (p.arg.buf, p.arg.n) ∈ (readShape p).outs := List.mem_singleton.2 rfl
      have mem2 : (p.arg.buf, p.arg.n) ∈ (readShape p).ins ++ (readShape p).outs :=
        List.mem_append_right _ mem1
      exact ⟨ha.1 0 (by decide : 0 < 3) (by omega), ha.1 1 (by decide : 1 < 3) (by omega),
        ha.1 2 (by decide : 2 < 3) (by omega), (hlen _ mem2).1, hrw _ mem1, hdis _ mem2, hgot _ mem1⟩
    obtain ⟨a10, a11, a12, n64, rw1, dj1, ng1⟩ := args s1 plain1
    obtain ⟨a20, a21, a22, _, rw2, dj2, ng2⟩ := args s2 plain2
    have E1 : IoEntry s1 readAddr p.stackLo p.arg.buf p.arg.n :=
      entry_of rfl hpc1 hrun1 dit1 al1 (sites_read _ ret1) img1 plain1 a11 a12 n64 bnd1 dj1
    have E2 : IoEntry s2 readAddr p.stackLo p.arg.buf p.arg.n :=
      entry_of rfl hpc2 hrun2 dit2 al2 (sites_read _ ret2) img2 plain2 a21 a22 n64 bnd2 dj2
    obtain ⟨t1, f1, R1, q1, F1, I1, B1, O1⟩ := read_run k hk s1 _ _ _ E1 a10 d2 fd1 kd1 acc1 rw1 _ rfl
    obtain ⟨t2, f2, R2, q2, F2, I2, B2, O2⟩ := read_run k hk s2 _ _ _ E2 a20 d2 fd2 kd2 acc2 rw2 _ rfl
    have cnt : ∀ (l : List (BitVec 8)), ((l.drop d2.offset).take (min p.arg.n MAX_RW_COUNT)).length
        = readCount l p.arg.off p.arg.n := by
      intro l
      have : maxRwCount = MAX_RW_COUNT := rfl
      rw [List.length_take, List.length_drop, off1]
      unfold readCount
      rw [this]
    have c2 : readCount s2.os.fs.stdin p.arg.off p.arg.n
        = readCount s1.os.fs.stdin p.arg.off p.arg.n := by
      unfold readCount; rw [slen]
    rw [cnt] at q1 q2
    rw [cnt] at F1 F2 I1 I2 O1 O2
    rw [c2] at q2 F2 I2 O2
    have lenc1 := cnt s1.os.fs.stdin
    have lenc2 := (cnt s2.os.fs.stdin).trans c2
    generalize hrc : readCount s1.os.fs.stdin p.arg.off p.arg.n = rc at *
    have rcle : rc ≤ p.arg.n := by rw [← hrc]; unfold readCount; omega
    have sub : ∀ a, InRange p.arg.buf rc a → InRange p.arg.buf p.arg.n a := by
      intro a h; unfold InRange at *; omega
    have bytes : ∀ (s : State),
        ((s.os.fs.stdin.drop d2.offset).take (min p.arg.n MAX_RW_COUNT)).length = rc →
        (s.os.fs.stdin.drop d2.offset).take (min p.arg.n MAX_RW_COUNT)
          = (s.os.fs.stdin.drop p.arg.off).take rc := by
      intro s h
      rw [off1] at h ⊢
      rw [← h, List.length_take, List.take_eq_take_iff]
      omega
    have P1 := B1; have P2 := B2
    rw [lenc1] at P1
    rw [lenc2] at P2
    rw [bytes s1 lenc1] at P1
    rw [bytes s2 lenc2] at P2
    have rw1' : ∀ a, InRange p.arg.buf rc a ∨ stackBelow p.stackLo s1.sp a → IsRw s1.mem a := by
      rintro a (h | h)
      · exact rw1 a (sub a h)
      · exact (E1.stack a h).1
    have rw2' : ∀ a, InRange p.arg.buf rc a ∨ stackBelow p.stackLo s2.sp a → IsRw s2.mem a := by
      rintro a (h | h)
      · exact rw2 a (sub a h)
      · exact (E2.stack a h).1
    have img1' : ImageLoaded t1 := I1.image rw1' (by
      rintro a (h | h)
      · exact fun g => ng1 a (sub a h) (Q785.got_frozen a g)
      · exact not_got_of_stack E1.stack a h) rfl img1
    have img2' : ImageLoaded t2 := I2.image rw2' (by
      rintro a (h | h)
      · exact fun g => ng2 a (sub a h) (Q785.got_frozen a g)
      · exact not_got_of_stack E2.stack a h) rfl img2
    refine ⟨t1, t2, _, _, Run.call k _ R1 (callStop_of F1), Run.call k _ R2 (callStop_of F2), ?_, img1', img2', (), ?_, ?_, ?_⟩
    · have : readTrace s2.sp (s2.regs.read 30) f2 = readTrace s1.sp (s1.regs.read 30) f1 := by
        rw [sp12, r30, q1, q2]
      rw [this, q1]
      unfold readTrace ctTraceEquiv
      split <;> exact ⟨_, rfl, rfl⟩
    · refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun h => absurd trivial h,
        fun a => ?_, fun a => ?_, fun a ha => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · by_cases h0 : i = 0#5
        · subst h0; exact F1.rf0.trans F2.rf0.symm
        · have : 19 ≤ i.toNat := by
            have : ¬ (i.toNat ≤ 18) := fun h => hi (Or.inr ⟨h, h0⟩)
            omega
          rw [F1.saved i this, F2.saved i this]
          exact low.1 i (fun h => hi (Or.inl h))
      · rw [F1.vregs, F2.vregs]
        exact low.2.1 i (fun h => hi (Or.inl h))
      · exact absurd trivial hi
      · rw [I1.1, I2.1]; exact low.2.2.2.2.1 a
      · rw [I1.2.1, I2.2.1]; exact low.2.2.2.2.2.1 a
      · have n1 : ¬ (InRange p.arg.buf rc a ∨ stackBelow p.stackLo s1.sp a) := by
          intro h
          apply ha
          refine Or.inr ?_
          show InBuf (p.arg.buf, readCount s1.os.fs.stdin p.arg.off p.arg.n) a ∨ _
          rw [hrc]; exact h
        rw [I1.2.2 a n1, I2.2.2 a (by rw [sp12]; exact n1)]
        exact low.2.2.2.2.2.2.1 a (fun h => ha (Or.inl h))
      · rw [F1.sp, F2.sp]; exact low.2.2.2.2.2.2.2.1
      · rw [F1.pc, F2.pc, r30]
      · rw [F1.tpidr, F2.tpidr]; exact low.2.2.2.2.2.2.2.2.2.1
      · rw [F1.fpsr, F2.fpsr]; exact low.2.2.2.2.2.2.2.2.2.2.1
      · rw [F1.dit, F2.dit]; exact low.2.2.2.2.2.2.2.2.2.2.2.1
      · rw [F1.excl, F2.excl]; exact low.2.2.2.2.2.2.2.2.2.2.2.2.1
      · rw [F1.status, F2.status]
      · rw [O1, O2]
        obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11⟩ := os
        refine ⟨o1, o2, o3, ?_, o5, o6, o7, o8, o9, o10, o11⟩
        show (s1.os.fs.setFd _ _).fds = (s2.os.fs.setFd _ _).fds
        unfold FsState.setFd
        simp only [fds]
    · have hrcs : readCount s1.os.fs.stdin p.arg.off p.arg.n = rc := by
        exact hrc
      refine ⟨Q785.envKept_of I1.1 I1.2.1 I1.2.2 F1.tpidr (by
          rintro a (h | h)
          · exact ng1 a (sub a h)
          · exact not_frozen_of_stack E1.stack a h), F1.dit, ⟨⟨F1.status, F1.pc, F1.sp, fun j h _ => F1.saved j h, fun j _ _ => by rw [F1.vregs]⟩,
        ?_, fun a _ => ⟨I1.1 a, I1.2.1 a⟩, F1.tpidr, F1.dit, F1.excl⟩, ?_⟩
      · intro a ha
        have n1 : ¬ (InRange p.arg.buf rc a ∨ stackBelow p.stackLo s1.sp a) := by
          intro h
          apply ha
          show InBuf (p.arg.buf, readCount s1.os.fs.stdin p.arg.off p.arg.n) a ∨ _
          rw [hrcs]; exact h
        exact ⟨I1.1 a, I1.2.1 a, I1.2.2 a n1⟩
      · show t1.regs.read 0 = len64 (readCount s1.os.fs.stdin p.arg.off p.arg.n) ∧
          readBytes t1.mem p.arg.buf (readCount s1.os.fs.stdin p.arg.off p.arg.n)
            = (s1.os.fs.stdin.drop p.arg.off).take (readCount s1.os.fs.stdin p.arg.off p.arg.n) ∧
          ∃ e, s1.os.fs.fds 0#64 = some e ∧ t1.os = { s1.os with
            fs := s1.os.fs.setFd 0#64 (some { e with
              offset := p.arg.off + readCount s1.os.fs.stdin p.arg.off p.arg.n }) }
        rw [hrcs]
        refine ⟨F1.rf0, P1, d2, fd1, ?_⟩
        rw [O1, off1]
    · have hrcs : readCount s2.os.fs.stdin p.arg.off p.arg.n = rc := by
        exact c2
      refine ⟨Q785.envKept_of I2.1 I2.2.1 I2.2.2 F2.tpidr (by
          rintro a (h | h)
          · exact ng2 a (sub a h)
          · exact not_frozen_of_stack E2.stack a h), F2.dit, ⟨⟨F2.status, F2.pc, F2.sp, fun j h _ => F2.saved j h, fun j _ _ => by rw [F2.vregs]⟩,
        ?_, fun a _ => ⟨I2.1 a, I2.2.1 a⟩, F2.tpidr, F2.dit, F2.excl⟩, ?_⟩
      · intro a ha
        have n1 : ¬ (InRange p.arg.buf rc a ∨ stackBelow p.stackLo s2.sp a) := by
          intro h
          apply ha
          show InBuf (p.arg.buf, readCount s2.os.fs.stdin p.arg.off p.arg.n) a ∨ _
          rw [hrcs]; exact h
        exact ⟨I2.1 a, I2.2.1 a, I2.2.2 a n1⟩
      · show t2.regs.read 0 = len64 (readCount s2.os.fs.stdin p.arg.off p.arg.n) ∧
          readBytes t2.mem p.arg.buf (readCount s2.os.fs.stdin p.arg.off p.arg.n)
            = (s2.os.fs.stdin.drop p.arg.off).take (readCount s2.os.fs.stdin p.arg.off p.arg.n) ∧
          ∃ e, s2.os.fs.fds 0#64 = some e ∧ t2.os = { s2.os with
            fs := s2.os.fs.setFd 0#64 (some { e with
              offset := p.arg.off + readCount s2.os.fs.stdin p.arg.off p.arg.n }) }
        rw [hrcs]
        refine ⟨F2.rf0, P2, d2, fd2, ?_⟩
        rw [O2, off1]
    case nest =>
      intro p s hpc hrun img _ pre
      obtain ⟨-, dit1, al1, ret1, plain1, ⟨d1, fd1, kd1, acc1, off1⟩, bnd1⟩ := pre
      obtain ⟨ha, _, _, _, _, _, hlen, _, hrw, hdis, _, _, _⟩ := id plain1
      have mem1 : (p.arg.buf, p.arg.n) ∈ (readShape p).outs := List.mem_singleton.2 rfl
      have mem2 : (p.arg.buf, p.arg.n) ∈ (readShape p).ins ++ (readShape p).outs :=
        List.mem_append_right _ mem1
      have E1 : IoEntry s readAddr p.stackLo p.arg.buf p.arg.n :=
        entry_of rfl hpc hrun dit1 al1 (sites_read _ ret1) img plain1
          (ha.1 1 (by decide : 1 < 3) (by omega)) (ha.1 2 (by decide : 2 < 3) (by omega))
          (hlen _ mem2).1 bnd1 (hdis _ mem2)
      obtain ⟨t1, f1, R1, -, F1, -⟩ := read_run k hk s _ _ _ E1
        (ha.1 0 (by decide : 0 < 3) (by omega)) d1 fd1 kd1 acc1 (hrw _ mem1) _ rfl
      exact Run.nested k s R1 (callStop_of F1)
  · refine ⟨ctRun_of_runs k ?_, ?nest⟩
    intro p s1 s2 hpc1 hrun1 img1 img2 _ _ pre1 pre2 low
    obtain ⟨-, dit1, al1, ret1, plain1, _, cr1, bnd1⟩ := pre1
    obtain ⟨-, dit2, al2, ret2, plain2, _, cr2, bnd2⟩ := pre2
    have hpc2 : s2.pc = writeAddr := by
      rw [← low.2.2.2.2.2.2.2.2.1]; exact hpc1
    have hrun2 : s2.status = .Running := by
      rw [← low.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hrun1
    have os := low.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have sp12 : s2.sp = s1.sp := (low.2.2.2.2.2.2.2.1).symm
    have r30 : s2.regs.read 30 = s1.regs.read 30 :=
      (low.1 30 plain1.2.2.2.2.2.1).symm
    have args : ∀ s : State, PlainPre p.sec p.stackLo (writeShape p) s →
        s.regs.read 0 = 1#64 ∧ s.regs.read 1 = p.arg.buf ∧ s.regs.read 2 = BitVec.ofNat 64 p.arg.n ∧
        p.arg.n < 2 ^ 64 ∧
        (∀ a, InRange p.arg.buf p.arg.n a → ¬ stackBelow p.stackLo s.sp a) := by
      intro s h
      obtain ⟨ha, _, _, _, _, _, hlen, _, _, hdis, _, _, _⟩ := h
      have mem2 : (p.arg.buf, p.arg.n) ∈ (writeShape p).ins ++ (writeShape p).outs :=
        List.mem_append_left _ (List.mem_singleton.2 rfl)
      exact ⟨ha.1 0 (by decide : 0 < 3) (by omega), ha.1 1 (by decide : 1 < 3) (by omega),
        ha.1 2 (by decide : 2 < 3) (by omega), (hlen _ mem2).1, hdis _ mem2⟩
    obtain ⟨a10, a11, a12, n64, dj1⟩ := args s1 plain1
    obtain ⟨a20, a21, a22, _, dj2⟩ := args s2 plain2
    have E1 : IoEntry s1 writeAddr p.stackLo p.arg.buf p.arg.n :=
      entry_of rfl hpc1 hrun1 dit1 al1 (sites_write _ ret1) img1 plain1 a11 a12 n64 bnd1 dj1
    have E2 : IoEntry s2 writeAddr p.stackLo p.arg.buf p.arg.n :=
      entry_of rfl hpc2 hrun2 dit2 al2 (sites_write _ ret2) img2 plain2 a21 a22 n64 bnd2 dj2
    obtain ⟨t1, f1, R1, q1, F1, I1, O1⟩ := write_run k hk s1 _ _ _ E1 a10 _ rfl cr1
    obtain ⟨t2, f2, R2, q2, F2, I2, O2⟩ := write_run k hk s2 _ _ _ E2 a20 _ rfl cr2
    have rw1 : ∀ a, stackBelow p.stackLo s1.sp a → IsRw s1.mem a := fun a h => (E1.stack a h).1
    have rw2 : ∀ a, stackBelow p.stackLo s2.sp a → IsRw s2.mem a := fun a h => (E2.stack a h).1
    have img1' : ImageLoaded t1 := I1.image rw1 (not_got_of_stack E1.stack) rfl img1
    have img2' : ImageLoaded t2 := I2.image rw2 (not_got_of_stack E2.stack) rfl img2
    have lenb : ∀ (m : Memory), (readBytes m p.arg.buf (min p.arg.n MAX_RW_COUNT)).length
        = min p.arg.n MAX_RW_COUNT := fun m => length_readBytes _ _ _
    refine ⟨t1, t2, _, _, Run.call k _ R1 (callStop_of F1), Run.call k _ R2 (callStop_of F2), ?_, img1', img2', (), ?_, ?_, ?_⟩
    · rw [sp12, r30, q1, q2]
      unfold writeTrace ctTraceEquiv
      have l1 := lenb s1.mem
      have l2 := lenb s2.mem
      generalize readBytes s1.mem p.arg.buf (min p.arg.n MAX_RW_COUNT) = b1 at l1 ⊢
      generalize readBytes s2.mem p.arg.buf (min p.arg.n MAX_RW_COUNT) = b2 at l2 ⊢
      have lb : List.replicate b2.length 0#8 = List.replicate b1.length 0#8 := by rw [l1, l2]
      split
      all_goals
        refine ⟨_, rfl, ?_⟩
        show some _ = some _
        rw [lb]
    · refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun h => absurd trivial h,
        fun a => ?_, fun a => ?_, fun a ha => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · by_cases h0 : i = 0#5
        · subst h0; exact F1.rf0.trans F2.rf0.symm
        · have : 19 ≤ i.toNat := by
            have : ¬ (i.toNat ≤ 18) := fun h => hi (Or.inr ⟨h, h0⟩)
            omega
          rw [F1.saved i this, F2.saved i this]
          exact low.1 i (fun h => hi (Or.inl h))
      · rw [F1.vregs, F2.vregs]
        exact low.2.1 i (fun h => hi (Or.inl h))
      · exact absurd trivial hi
      · rw [I1.1, I2.1]; exact low.2.2.2.2.1 a
      · rw [I1.2.1, I2.2.1]; exact low.2.2.2.2.2.1 a
      · have n1 : ¬ stackBelow p.stackLo s1.sp a := fun h => ha (Or.inr h)
        rw [I1.2.2 a n1, I2.2.2 a (by rw [sp12]; exact n1)]
        exact low.2.2.2.2.2.2.1 a (fun h => ha (Or.inl h))
      · rw [F1.sp, F2.sp]; exact low.2.2.2.2.2.2.2.1
      · rw [F1.pc, F2.pc, r30]
      · rw [F1.tpidr, F2.tpidr]; exact low.2.2.2.2.2.2.2.2.2.1
      · rw [F1.fpsr, F2.fpsr]; exact low.2.2.2.2.2.2.2.2.2.2.1
      · rw [F1.dit, F2.dit]; exact low.2.2.2.2.2.2.2.2.2.2.2.1
      · rw [F1.excl, F2.excl]; exact low.2.2.2.2.2.2.2.2.2.2.2.2.1
      · rw [F1.status, F2.status]
      · rw [O1, O2]
        obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11⟩ := os
        refine ⟨o1, o2, o3, o4, o5, ?_, o7, o8, o9, o10, o11⟩
        show (s1.os.trace ++ _).map eraseEvent = (s2.os.trace ++ _).map eraseEvent
        rw [List.map_append, List.map_append, o6, erase_ofBytes, erase_ofBytes, lenb, lenb]
    · refine ⟨Q785.envKept_of I1.1 I1.2.1 I1.2.2 F1.tpidr
          (not_frozen_of_stack E1.stack), F1.dit, ⟨⟨F1.status, F1.pc, F1.sp, fun j h _ => F1.saved j h, fun j _ _ => by rw [F1.vregs]⟩,
        ?_, fun a _ => ⟨I1.1 a, I1.2.1 a⟩, F1.tpidr, F1.dit, F1.excl⟩, F1.rf0, O1⟩
      intro a ha
      exact ⟨I1.1 a, I1.2.1 a, I1.2.2 a (fun h => ha (Or.inr h))⟩
    · refine ⟨Q785.envKept_of I2.1 I2.2.1 I2.2.2 F2.tpidr
          (not_frozen_of_stack E2.stack), F2.dit, ⟨⟨F2.status, F2.pc, F2.sp, fun j h _ => F2.saved j h, fun j _ _ => by rw [F2.vregs]⟩,
        ?_, fun a _ => ⟨I2.1 a, I2.2.1 a⟩, F2.tpidr, F2.dit, F2.excl⟩, F2.rf0, O2⟩
      intro a ha
      exact ⟨I2.1 a, I2.2.1 a, I2.2.2 a (fun h => ha (Or.inr h))⟩

    case nest =>
      intro p s hpc hrun img _ pre
      obtain ⟨-, dit1, al1, ret1, plain1, _, cr1, bnd1⟩ := pre
      obtain ⟨ha, _, _, _, _, _, hlen, _, _, hdis, _, _, _⟩ := id plain1
      have mem2 : (p.arg.buf, p.arg.n) ∈ (writeShape p).ins ++ (writeShape p).outs :=
        List.mem_append_left _ (List.mem_singleton.2 rfl)
      have E1 : IoEntry s writeAddr p.stackLo p.arg.buf p.arg.n :=
        entry_of rfl hpc hrun dit1 al1 (sites_write _ ret1) img plain1
          (ha.1 1 (by decide : 1 < 3) (by omega)) (ha.1 2 (by decide : 2 < 3) (by omega))
          (hlen _ mem2).1 bnd1 (hdis _ mem2)
      obtain ⟨t1, f1, R1, -, F1, -⟩ := write_run k hk s _ _ _ E1
        (ha.1 0 (by decide : 0 < 3) (by omega)) _ rfl cr1
      exact Run.nested k s R1 (callStop_of F1)
end Q770

end
end

section
section
open ChachaPolyCt

theorem ChachaPolyCt.ioOk_dev : ∀ k, KernelOk k → IoOk (kernelProgram k) := Q770.ioOk

end
end

section
open ChachaPolyCt
open ChachaPolyCt

theorem solution :
    ∀ k, KernelOk k → IoOk (kernelProgram k) := by
  apply ChachaPolyCt.ioOk_dev <;> assumption

end
