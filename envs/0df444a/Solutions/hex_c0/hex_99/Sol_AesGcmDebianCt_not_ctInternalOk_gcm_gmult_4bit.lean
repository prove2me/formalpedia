-- Prove2me | solution 1 for AesGcmDebianCt.not_ctInternalOk_gcm_gmult_4bit
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T01:29:58.578593+00:00
-- url     : https://prove2.me/submissions/f9274934-18e4-4f1f-b999-37b4ec39d75c

import Definitions.hex_ff.hex_d5.Def_AesGcmDebianCt_Spec
import Mathlib.Tactic.IntervalCases
import Definitions.hex_51.hex_35.Def_Musl_ExternHooks
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics

section
/-! # Separation-logic heap algebra

Ported from google-deepmind/code-verification @ 8c8d371f (Apache-2.0),
`arm64-semantics/ProofLib/CoreLemmas.lean` and `ProofLib/SepLogic/Model.lean`: the plain lemmas
about `Heap.Disjoint`, `Heap.union`, `Heap.Matches` and `sepConj`, with ProofLib's custom simp
attributes removed. -/

set_option autoImplicit false

namespace Arm64

namespace SepProp
theorem holds_emp_iff {h : Heap} : (emp : SepProp).holds h ↔ h = Heap.empty := Iff.rfl
theorem holds_sepConj_iff {P Q : SepProp} {h : Heap} :
    (P ∗ Q).holds h ↔
      ∃ h₁ h₂ : Heap, h₁.Disjoint h₂ ∧ h = h₁.union h₂ ∧ P.holds h₁ ∧ Q.holds h₂ := Iff.rfl
end SepProp

namespace Heap

theorem Disjoint.symm {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) : h₂.Disjoint h₁ := by
  refine ⟨fun a => ?_, fun γ k => (hd.2.1 γ k).symm, fun γ k => (hd.2.2.1 γ k).symm,
    fun γ k oa v h => hd.2.2.2.1 γ k oa v h.symm, fun a => (hd.2.2.2.2 a).symm⟩
  rcases hd.1 a with h1 | h2 | ⟨b, h1, h2⟩
  · exact Or.inr (Or.inl h1)
  · exact Or.inl h2
  · exact Or.inr (Or.inr ⟨b, h2, h1⟩)

theorem Disjoint.of_phys_left {h₁ h₂ : Heap}
    (ha : h₁.auth = fun _ _ => none := by rfl)
    (hf : h₁.frag = fun _ _ => none := by rfl)
    (hp : ∀ a, h₁.phys a = none ∨ h₂.phys a = none ∨
      ∃ b, h₁.phys a = some (.ro b) ∧ h₂.phys a = some (.ro b))
    (hm : h₁.mapped = fun _ => false := by rfl) :
    h₁.Disjoint h₂ := by
  refine ⟨hp, fun γ k => Or.inl (congrFun (congrFun ha γ) k),
    fun γ k => Or.inl (congrFun (congrFun hf γ) k), fun γ k oa v h => ?_,
    fun a => Or.inl (congrFun hm a)⟩
  rcases h with ⟨h1, _⟩ | ⟨_, h1⟩
  · rw [congrFun (congrFun ha γ) k] at h1; contradiction
  · rw [congrFun (congrFun hf γ) k] at h1; contradiction

@[simp]
theorem disjoint_empty_left (h : Heap) : Heap.empty.Disjoint h :=
  Disjoint.of_phys_left rfl rfl (fun _ => Or.inl rfl)

@[simp]
theorem disjoint_empty_right (h : Heap) : h.Disjoint Heap.empty :=
  (disjoint_empty_left h).symm

@[simp]
theorem union_empty_left (h : Heap) : Heap.empty.union h = h := by
  cases h; rfl

@[simp]
theorem union_empty_right (h : Heap) : h.union Heap.empty = h := by
  apply Heap.ext
  · funext a; dsimp [union, empty]; cases h.phys a <;> rfl
  · funext γ k; dsimp [union, empty]; cases h.auth γ k <;> rfl
  · funext γ k; dsimp [union, empty]; cases h.frag γ k <;> rfl
  · funext a; dsimp [union, empty]; cases h.mapped a <;> rfl

theorem union_comm_of_disjoint {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) :
    h₁.union h₂ = h₂.union h₁ := by
  apply Heap.ext
  · funext a; dsimp [union]
    rcases hd.1 a with h1 | h2 | ⟨b, h1, h2⟩
    · rw [h1]; cases h₂.phys a <;> rfl
    · rw [h2]; cases h₁.phys a <;> rfl
    · rw [h1, h2]
  · funext γ k; dsimp [union]
    rcases hd.2.1 γ k with h1 | h2
    · rw [h1]; cases h₂.auth γ k <;> rfl
    · rw [h2]; cases h₁.auth γ k <;> rfl
  · funext γ k; dsimp [union]
    rcases hd.2.2.1 γ k with h1 | h2
    · rw [h1]; cases h₂.frag γ k <;> rfl
    · rw [h2]; cases h₁.frag γ k <;> rfl
  · funext a; dsimp [union]
    rcases hd.2.2.2.2 a with h1 | h2
    · rw [h1]; cases h₂.mapped a <;> rfl
    · rw [h2]; cases h₁.mapped a <;> rfl

theorem union_assoc (h₁ h₂ h₃ : Heap) :
    (h₁.union h₂).union h₃ = h₁.union (h₂.union h₃) := by
  apply Heap.ext
  · funext a; dsimp [union]; cases h₁.phys a <;> rfl
  · funext γ k; dsimp [union]; cases h₁.auth γ k <;> rfl
  · funext γ k; dsimp [union]; cases h₁.frag γ k <;> rfl
  · funext a; dsimp [union]; cases h₁.mapped a <;> rfl

theorem disjoint_union_left {h₁ h₂ h₃ : Heap} (hd12 : h₁.Disjoint h₂) :
    (h₁.union h₂).Disjoint h₃ ↔ h₁.Disjoint h₃ ∧ h₂.Disjoint h₃ := by
  constructor
  · intro hd
    have hphys1 : ∀ a, h₁.phys a = none ∨ h₃.phys a = none ∨
        ∃ b, h₁.phys a = some (.ro b) ∧ h₃.phys a = some (.ro b) := by
      intro a
      rcases hd.1 a with hu | h3 | ⟨b, hu, h3⟩
      · dsimp [union] at hu; cases h : h₁.phys a <;> simp_all
      · exact Or.inr (Or.inl h3)
      · dsimp [union] at hu
        cases h : h₁.phys a with
        | none => exact Or.inl rfl
        | some c => rw [h] at hu; exact Or.inr (Or.inr ⟨b, hu, h3⟩)
    have hphys2 : ∀ a, h₂.phys a = none ∨ h₃.phys a = none ∨
        ∃ b, h₂.phys a = some (.ro b) ∧ h₃.phys a = some (.ro b) := by
      intro a
      rcases hd.1 a with hu | h3 | ⟨b, hu, h3⟩
      · dsimp [union] at hu; cases h : h₁.phys a <;> simp_all
      · exact Or.inr (Or.inl h3)
      · dsimp [union] at hu
        cases h : h₁.phys a with
        | none => rw [h] at hu; exact Or.inr (Or.inr ⟨b, hu, h3⟩)
        | some c =>
          rw [h] at hu
          rcases hd12.1 a with h1 | h2 | ⟨b', h1, h2⟩
          · rw [h] at h1; contradiction
          · exact Or.inl h2
          · rw [h1] at h; cases h; cases hu; exact Or.inr (Or.inr ⟨b, h2, h3⟩)
    have hauth1 : ∀ γ k, h₁.auth γ k = none ∨ h₃.auth γ k = none := by
      intro γ k
      rcases hd.2.1 γ k with hu | h3
      · dsimp [union] at hu; cases h : h₁.auth γ k <;> simp_all
      · exact Or.inr h3
    have hauth2 : ∀ γ k, h₂.auth γ k = none ∨ h₃.auth γ k = none := by
      intro γ k
      rcases hd.2.1 γ k with hu | h3
      · dsimp [union] at hu; cases h : h₁.auth γ k <;> simp_all
      · exact Or.inr h3
    have hfrag1 : ∀ γ k, h₁.frag γ k = none ∨ h₃.frag γ k = none := by
      intro γ k
      rcases hd.2.2.1 γ k with hu | h3
      · dsimp [union] at hu; cases h : h₁.frag γ k <;> simp_all
      · exact Or.inr h3
    have hfrag2 : ∀ γ k, h₂.frag γ k = none ∨ h₃.frag γ k = none := by
      intro γ k
      rcases hd.2.2.1 γ k with hu | h3
      · dsimp [union] at hu; cases h : h₁.frag γ k <;> simp_all
      · exact Or.inr h3
    have hcompat1 : ∀ γ k oa v,
        ((h₁.auth γ k = some oa ∧ h₃.frag γ k = some v) ∨
         (h₃.auth γ k = some oa ∧ h₁.frag γ k = some v)) → oa = some v := by
      intro γ k oa v h
      apply hd.2.2.2.1 γ k oa v
      rcases h with ⟨ha, hf⟩ | ⟨ha, hf⟩
      ·exact Or.inl ⟨by dsimp [union]; rw [ha], hf⟩
      · exact Or.inr ⟨ha, by dsimp [union]; rw [hf]⟩
    have hcompat2 : ∀ γ k oa v,
        ((h₂.auth γ k = some oa ∧ h₃.frag γ k = some v) ∨
         (h₃.auth γ k = some oa ∧ h₂.frag γ k = some v)) → oa = some v := by
      intro γ k oa v h
      apply hd.2.2.2.1 γ k oa v
      rcases h with ⟨ha, hf⟩ | ⟨ha, hf⟩
      · rcases hd12.2.1 γ k with h1 | h2
        · exact Or.inl ⟨by dsimp [union]; rw [h1, ha], hf⟩
        · rw [ha] at h2; contradiction
      · rcases hd12.2.2.1 γ k with h1 | h2
        · exact Or.inr ⟨ha, by dsimp [union]; rw [h1, hf]⟩
        · rw [hf] at h2; contradiction
    have hmapped1 : ∀ a, h₁.mapped a = false ∨ h₃.mapped a = false := by
      intro a
      rcases hd.2.2.2.2 a with hu | h3
      · dsimp [union] at hu; cases h : h₁.mapped a <;> simp_all
      · exact Or.inr h3
    have hmapped2 : ∀ a, h₂.mapped a = false ∨ h₃.mapped a = false := by
      intro a
      rcases hd.2.2.2.2 a with hu | h3
      · dsimp [union] at hu; cases h : h₁.mapped a <;> simp_all
      · exact Or.inr h3
    exact ⟨⟨hphys1, hauth1, hfrag1, hcompat1, hmapped1⟩, ⟨hphys2, hauth2, hfrag2, hcompat2, hmapped2⟩⟩
  · rintro ⟨hd1, hd2⟩
    refine ⟨fun a => ?_, fun γ k => ?_, fun γ k => ?_, fun γ k oa v h => ?_, fun a => ?_⟩
    · dsimp [union]
      cases h : h₁.phys a with
      | none => exact hd2.1 a
      | some c =>
        rcases hd1.1 a with h1 | h3 | ⟨b, h1, h3⟩
        · rw [h] at h1; contradiction
        · exact Or.inr (Or.inl h3)
        · rw [h] at h1; exact Or.inr (Or.inr ⟨b, h1, h3⟩)
    · dsimp [union]
      cases h : h₁.auth γ k with
      | none => exact hd2.2.1 γ k
      | some oa =>
        rcases hd1.2.1 γ k with h1 | h3
        · rw [h] at h1; contradiction
        · exact Or.inr h3
    · dsimp [union]
      cases h : h₁.frag γ k with
      | none => exact hd2.2.2.1 γ k
      | some v =>
        rcases hd1.2.2.1 γ k with h1 | h3
        · rw [h] at h1; contradiction
        · exact Or.inr h3
    · rcases h with ⟨ha, hf⟩ | ⟨ha, hf⟩
      · dsimp [union] at ha
        cases h1 : h₁.auth γ k with
        | none =>
          rw [h1] at ha
          exact hd2.2.2.2.1 γ k oa v (Or.inl ⟨ha, hf⟩)
        | some oa' =>
          rw [h1] at ha; cases ha
          exact hd1.2.2.2.1 γ k oa v (Or.inl ⟨h1, hf⟩)
      · dsimp [union] at hf
        cases h1 : h₁.frag γ k with
        | none =>
          rw [h1] at hf
          exact hd2.2.2.2.1 γ k oa v (Or.inr ⟨ha, hf⟩)
        | some v' =>
          rw [h1] at hf; cases hf
          exact hd1.2.2.2.1 γ k oa v (Or.inr ⟨ha, h1⟩)
    · dsimp [union]
      cases h : h₁.mapped a with
      | false => exact hd2.2.2.2.2 a
      | true =>
        rcases hd1.2.2.2.2 a with h1 | h3
        · rw [h] at h1; contradiction
        · exact Or.inr h3

theorem disjoint_union_right {h₁ h₂ h₃ : Heap} (hd23 : h₂.Disjoint h₃) :
    h₁.Disjoint (h₂.union h₃) ↔ h₁.Disjoint h₂ ∧ h₁.Disjoint h₃ := by
  constructor
  · intro hd
    have hd' := (disjoint_union_left hd23).mp hd.symm
    exact ⟨hd'.1.symm, hd'.2.symm⟩
  · rintro ⟨hd1, hd2⟩
    exact ((disjoint_union_left hd23).mpr ⟨hd1.symm, hd2.symm⟩).symm

end Heap











theorem sepConj_comm (P Q : SepProp) : (P ∗ Q) = (Q ∗ P) := by
  ext h
  simp only [SepProp.holds_sepConj_iff]
  constructor
  · rintro ⟨h₁, h₂, hd, rfl, hp, hq⟩
    exact ⟨h₂, h₁, hd.symm, Heap.union_comm_of_disjoint hd, hq, hp⟩
  · rintro ⟨h₁, h₂, hd, rfl, hq, hp⟩
    exact ⟨h₂, h₁, hd.symm, Heap.union_comm_of_disjoint hd, hp, hq⟩



@[simp]
theorem sepConj_assoc (P Q R : SepProp) : ((P ∗ Q) ∗ R) = (P ∗ (Q ∗ R)) := by
  ext h
  simp only [SepProp.holds_sepConj_iff]
  constructor
  · rintro ⟨h₁₂, h₃, hd12_3, rfl, ⟨h₁, h₂, hd1_2, rfl, hp, hq⟩, hr⟩
    have ⟨hd1_3, hd2_3⟩ := (Heap.disjoint_union_left hd1_2).mp hd12_3
    exact ⟨h₁, h₂.union h₃, (Heap.disjoint_union_right hd2_3).mpr ⟨hd1_2, hd1_3⟩,
      Heap.union_assoc h₁ h₂ h₃, hp, ⟨h₂, h₃, hd2_3, rfl, hq, hr⟩⟩
  · rintro ⟨h₁, h₂₃, hd1_23, rfl, hp, ⟨h₂, h₃, hd2_3, rfl, hq, hr⟩⟩
    have ⟨hd1_2, hd1_3⟩ := (Heap.disjoint_union_right hd2_3).mp hd1_23
    exact ⟨h₁.union h₂, h₃, (Heap.disjoint_union_left hd1_2).mpr ⟨hd1_3, hd2_3⟩,
      (Heap.union_assoc h₁ h₂ h₃).symm, ⟨h₁, h₂, hd1_2, rfl, hp, hq⟩, hr⟩

instance instAssociativeSepConj : Std.Associative SepProp.sepConj where
  assoc := sepConj_assoc

instance instCommutativeSepConj : Std.Commutative SepProp.sepConj where
  comm := sepConj_comm

@[simp]
theorem emp_sepConj (P : SepProp) : (SepProp.emp ∗ P) = P := by
  ext h
  simp only [SepProp.holds_sepConj_iff, SepProp.holds_emp_iff]
  constructor
  · rintro ⟨h₁, h₂, _, rfl, rfl, hp⟩
    simpa using hp
  · intro hp
    exact ⟨Heap.empty, h, Heap.disjoint_empty_left h, (Heap.union_empty_left h).symm, rfl, hp⟩

@[simp]
theorem sepConj_emp (P : SepProp) : (P ∗ SepProp.emp) = P := by
  rw [sepConj_comm, emp_sepConj]


end Arm64
end

section
/-! # Byte-slice ownership: reads, writes, splits

Plain-Lean replacements for the parts of DeepMind's ProofLib (google-deepmind/code-verification
@ 8c8d371f, Apache-2.0, `ProofLib/SepLogic/Bytes.lean`) that the x25519 ladder proofs use:
`a ↦ₛ bs` owns `bs` at `a`; a store to an owned byte updates the list; `pointsTo64` and `memRegion`
are byte slices. -/

set_option autoImplicit false

namespace Arm64

namespace Heap

end Heap

/-! ## Memory facts about `write8` -/

namespace Memory

end Memory

namespace Heap

end Heap

/-! ## Byte slices as heaps -/

/-! ## Satisfaction-level reads and writes -/

/-! ## Splitting byte slices -/

/-- Unpack a 64-bit word into its 8 little-endian bytes. -/
def unpack64 (v : BitVec 64) : List (BitVec 8) :=
  [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8,
   v.extractLsb' 32 8, v.extractLsb' 40 8, v.extractLsb' 48 8, v.extractLsb' 56 8]

@[simp] theorem unpack64_length (v : BitVec 64) : (unpack64 v).length = 8 := rfl

end Arm64
end

section
/-! # Regions, existentials and pure facts

`memRegion a n` (a stack frame) is a byte slice of length `n` with unknown contents; pure
assertions and separating existentials move in and out of `⊨`. -/

set_option autoImplicit false

namespace Arm64

/-! ## Byte-slice heaps carry no ghost state and nothing outside the slice -/

end Arm64
end

section
/-! # 64-bit cells and byte reads: values and permissions from ownership -/

set_option autoImplicit false

namespace Arm64

end Arm64
end

section
/-! # Abstract machine states

Every state inside a block proof is `mkS s0 pc r sp ps m v`: the state `s0` with the program
counter, the general registers, the stack pointer, the flags, the memory and the vector registers
replaced. The instruction evaluators map such states to such states, and these lemmas let `simp`
compute the result without unfolding `State`. -/

set_option autoImplicit false

namespace AesGcmCtFw


open Arm64

def upd {α : Type} (r : BitVec 5 → α) (i : BitVec 5) (v : α) : BitVec 5 → α :=
  fun j => if j = i then v else r j

@[simp] theorem upd_same {α : Type} (r : BitVec 5 → α) (i : BitVec 5) (v : α) : upd r i v i = v := by
  simp [upd]

/-- `upd` at literal indices: `simp` decides the index comparison. -/
@[simp] theorem upd_apply {α : Type} (r : BitVec 5 → α) (i j : BitVec 5) (v : α) :
    upd r i v j = if j = i then v else r j := rfl

def mkS (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64) (sp : BitVec 64) (ps : PState)
    (m : Memory) (v : BitVec 5 → BitVec 128) : State :=
  { s0 with pc := pc, regs := ⟨r⟩, sp := sp, pstate := ps, mem := m, vregs := ⟨v⟩ }

section
variable (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64) (sp : BitVec 64) (ps : PState)
  (m : Memory) (v : BitVec 5 → BitVec 128)

@[simp] theorem mkS_pc : (mkS s0 pc r sp ps m v).pc = pc := rfl
@[simp] theorem mkS_sp : (mkS s0 pc r sp ps m v).sp = sp := rfl
@[simp] theorem mkS_mem : (mkS s0 pc r sp ps m v).mem = m := rfl
@[simp] theorem mkS_pstate : (mkS s0 pc r sp ps m v).pstate = ps := rfl
@[simp] theorem mkS_status : (mkS s0 pc r sp ps m v).status = s0.status := rfl
@[simp] theorem mkS_spAligned : (mkS s0 pc r sp ps m v).spAligned = ((sp &&& 0b1111#64) == 0#64) := rfl

@[simp] theorem mkS_readGpr (i : BitVec 5) :
    (mkS s0 pc r sp ps m v).readReg64 (.gpr i) = if i = 31#5 then 0#64 else r i := by
  simp [mkS, State.readReg64, RegFile.read]
@[simp] theorem mkS_readSp : (mkS s0 pc r sp ps m v).readReg64 .sp = sp := rfl
@[simp] theorem mkS_readXzr : (mkS s0 pc r sp ps m v).readReg64 .xzr = 0#64 := rfl

@[simp] theorem mkS_writeGpr (i : BitVec 5) (x : BitVec 64) :
    (mkS s0 pc r sp ps m v).writeReg64 (.gpr i) x =
      mkS s0 pc (if i = 31#5 then r else upd r i x) sp ps m v := by
  by_cases h : i = 31#5
  · simp [mkS, State.writeReg64, h]
  · simp [mkS, State.writeReg64, h, RegFile.write]; rfl
@[simp] theorem mkS_writeSp (x : BitVec 64) :
    (mkS s0 pc r sp ps m v).writeReg64 .sp x = mkS s0 pc r x ps m v := rfl
@[simp] theorem mkS_writeXzr (x : BitVec 64) :
    (mkS s0 pc r sp ps m v).writeReg64 .xzr x = mkS s0 pc r sp ps m v := rfl

@[simp] theorem mkS_advancePC : (mkS s0 pc r sp ps m v).advancePC = mkS s0 (pc + 4#64) r sp ps m v := rfl
@[simp] theorem mkS_setPC (q : BitVec 64) : (mkS s0 pc r sp ps m v).setPC q = mkS s0 q r sp ps m v := rfl
@[simp] theorem mkS_setPState (q : PState) :
    (mkS s0 pc r sp ps m v).setPState q = mkS s0 pc r sp q m v := rfl
@[simp] theorem mkS_setMem (q : Memory) : (mkS s0 pc r sp ps m v).setMem q = mkS s0 pc r sp ps q v := rfl

@[simp] theorem mkS_readV (i : BitVec 5) : (mkS s0 pc r sp ps m v).readVReg128 i = v i := rfl
@[simp] theorem mkS_writeV (i : BitVec 5) (x : BitVec 128) :
    (mkS s0 pc r sp ps m v).writeVReg128 i x = mkS s0 pc r sp ps m (upd v i x) := by
  simp only [mkS, State.writeVReg128, VRegFile.write]; rfl

end

end AesGcmCtFw
end

section
/-! # Execution by backward chaining, and the loop rules

`Reach p s Q`: from `s` the program `p` reaches a state satisfying `Q`. `Reach.mk` runs one fetched
instruction on an abstract state `mkS …`; `Reach.mkC` also keeps track of the loaded code.
`Reach.loop` and `Reach.loop_from` are induction on the number of iterations left. -/

set_option autoImplicit false

namespace AesGcmCtFw

open Arm64 Arm64.Obj

theorem pc_add (b : BitVec 64) (k j : Nat) :
    b + BitVec.ofNat 64 k + BitVec.ofNat 64 j = b + BitVec.ofNat 64 (k + j) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-! ## Loops -/

end AesGcmCtFw
end

section
/-! # The placed program: environment, hooks, and instruction fetch through code slices

`P pl ex` is `opensslDebianAesGcmCtLib.program pl ex`. No hook has its entry point inside the text
block (`hook_none_in`); at an external function's address the hook is that function's
(`hook_extern`).

Instructions are fetched **through a code slice**, so that the 66,656-byte code list is traversed
once per function and never evaluated again:

```
theorem sl_foo : Slice 0x2a0 [0xd503245f#32, 0xb940f043#32, …] := by
  unfold Slice; decide +kernel
theorem f_2a4 (hP : …Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x2a4) = some (…) :=
  fetch_slice hP hCL sl_foo 1 0x2a4 (by rfl) (by decide) (by decide +kernel) (by rfl)
```
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj AesGcmDebianCt
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

abbrev P (pl : Placement) (ex : String → Option (State → State)) : Program :=
  opensslDebianAesGcmCtLib.program pl ex

theorem lib_text : opensslDebianAesGcmCtLib.text = opensslDebianAesGcmCtText := by
  unfold opensslDebianAesGcmCtLib; rfl

theorem text_code : opensslDebianAesGcmCtText.code = opensslDebianAesGcmCtPlacedCode := by
  unfold opensslDebianAesGcmCtText; rfl

theorem code_length : opensslDebianAesGcmCtPlacedCode.length = 67272 := by decide +kernel

theorem text_length : opensslDebianAesGcmCtLib.text.code.length = 67272 := by
  rw [lib_text, text_code, code_length]

theorem text_align : opensslDebianAesGcmCtText.align = 32 := by unfold opensslDebianAesGcmCtText; rfl

theorem patched_length_gen (blk : CodeBlock) (pl : Placement) :
    (blk.patched pl).length = 4 * (blk.code.length / 4) := by
  unfold CodeBlock.patched
  rw [List.length_flatMap]
  have : ∀ n, (List.map (fun j => (bytesOfWordLE (blk.patchedWord pl (4 * j))).length)
      (List.range n)).sum = 4 * n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      simp [bytesOfWordLE, bytesLE]; omega
  exact this _

theorem patched_length (pl : Placement) :
    (opensslDebianAesGcmCtLib.text.patched pl).length = 67272 := by
  rw [patched_length_gen, text_length]

theorem prog_code (pl : Placement) (ex : String → Option (State → State)) :
    (P pl ex).code = opensslDebianAesGcmCtLib.text.patched pl := by
  rw [P, PlacedLib.program]

theorem prog_base (pl : Placement) (ex : String → Option (State → State)) :
    (P pl ex).base = pl.base := by
  rw [P, PlacedLib.program]

/-! ## The environment -/

theorem placeable {pl : Placement} {ex : String → Option (State → State)} (h : EnvOk pl ex) :
    opensslDebianAesGcmCtLib.Placeable pl := h.1

theorem textPlaceable {pl : Placement} (hP : opensslDebianAesGcmCtLib.Placeable pl) :
    opensslDebianAesGcmCtText.Placeable pl := lib_text ▸ hP.text

theorem base_mod4 {pl : Placement} (hP : opensslDebianAesGcmCtLib.Placeable pl) :
    pl.base.toNat % 4 = 0 := by
  have := (textPlaceable hP).base_aligned
  rw [text_align] at this; omega

theorem base_nowrap {pl : Placement} (hP : opensslDebianAesGcmCtLib.Placeable pl) :
    pl.base.toNat + 67272 ≤ 2 ^ 64 := by
  have := (textPlaceable hP).no_wrap
  rwa [text_code, code_length] at this

/-! ## Hooks -/

theorem stub_far {pl : Placement} (hP : opensslDebianAesGcmCtLib.Placeable pl) (e : String)
    (he : e ∈ opensslDebianAesGcmCtText.externs) : 67272 ≤ (pl.ρ e - pl.base).toNat := by
  have := ((textPlaceable hP).externs_ok e he).2
  rwa [text_code, code_length] at this

theorem prog_externAt (pl : Placement) (ex : String → Option (State → State)) (a : BitVec 64) :
    (P pl ex).externAt? a =
      ((opensslDebianAesGcmCtText.externs.map fun e' => (e', (pl.ρ e' - pl.base).toNat)).findSome?
        (fun (n, o) => if o == (a - pl.base).toNat then ex n else none)).or
      (opensslDebianAesGcmCtText.symbols.findSome?
        (fun (n, o) => if o == (a - pl.base).toNat then (none : Option (State → State)) else none)) := by
  simp only [Program.externAt?, Program.hookAtOff?, P, PlacedLib.program, lib_text]

theorem findSome_none {α β : Type} (L : List α) (f : α → Option β) (h : ∀ x ∈ L, f x = none) :
    L.findSome? f = none := by
  rw [List.findSome?_eq_none_iff]; exact h

/-- No hook has its entry point inside the text block. -/
theorem hook_none_in {pl : Placement} (hP : opensslDebianAesGcmCtLib.Placeable pl)
    (ex : String → Option (State → State)) {off : Nat} (hoff : off < 67272) :
    (P pl ex).externAt? (pl.base + BitVec.ofNat 64 off) = none := by
  have e : (pl.base + BitVec.ofNat 64 off - pl.base).toNat = off := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega
  rw [prog_externAt, e]
  rw [findSome_none, findSome_none]
  · rfl
  · intro x _; exact ite_self _
  · intro x hx
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp hx
    have := stub_far hP e' he'
    have hne : ((pl.ρ e' - pl.base).toNat == off) = false := by
      simp only [beq_eq_false_iff_ne]; omega
    simp only [hne, Bool.false_eq_true, ite_false]

/-! ## Fetch -/

theorem length_bytesOfWordLE (w : BitVec 32) : (bytesOfWordLE w).length = 4 := by
  simp [bytesOfWordLE, bytesLE]

theorem drop_take_flatMap_bytesOfWordLE {α : Type} (g : α → BitVec 32) :
    ∀ (L : List α) (j : Nat) (hj : j < L.length),
      ((L.flatMap fun a => bytesOfWordLE (g a)).drop (4 * j)).take 4 =
        bytesOfWordLE (g (L[j]'hj))
  | [], _, hj => by simp at hj
  | a :: L, 0, _ => by
    simp only [List.flatMap_cons, Nat.mul_zero, List.drop_zero, List.getElem_cons_zero]
    rw [List.take_append_of_le_length (by simp [length_bytesOfWordLE])]
    exact List.take_of_length_le (by simp [length_bytesOfWordLE])
  | a :: L, j + 1, hj => by
    simp only [List.flatMap_cons, List.getElem_cons_succ]
    rw [show 4 * (j + 1) = (bytesOfWordLE (g a)).length + 4 * j by
          simp [length_bytesOfWordLE]; omega,
      ← List.drop_drop, List.drop_left]
    exact drop_take_flatMap_bytesOfWordLE g L j (by simp at hj; omega)

theorem take4_drop_patched {blk : CodeBlock} {pl : Placement} {off : Nat}
    (hal : off % 4 = 0) (hlen : off + 4 ≤ blk.code.length) :
    ((blk.patched pl).drop off).take 4 = bytesOfWordLE (blk.patchedWord pl off) := by
  have hj : off / 4 < (List.range (blk.code.length / 4)).length := by
    simp only [List.length_range]; omega
  have h := drop_take_flatMap_bytesOfWordLE (fun j => blk.patchedWord pl (4 * j))
    (List.range (blk.code.length / 4)) (off / 4) hj
  rw [List.getElem_range, show 4 * (off / 4) = off by omega] at h
  exact h

theorem codeLoaded_cell {p : Program} {m : Memory} (h : p.CodeLoaded m) (i : Nat)
    (hi : i < p.code.length) :
    m.read8 (p.base + BitVec.ofNat 64 i) = p.code[i] ∧
    m.perm (p.base + BitVec.ofNat 64 i) = some Perm.rx := by
  unfold Program.CodeLoaded at h
  exact ⟨(h.2.2 i hi).1, (h.2.2 i hi).2.1⟩

/-- Byte `k < 4` of the word at aligned offset `off` of the placed code. -/
theorem read8_code {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) {off k : Nat}
    (hal : off % 4 = 0) (hlen : off + 4 ≤ 67272) (hk : k < 4) :
    m.read8 (pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) =
      (opensslDebianAesGcmCtLib.text.patchedWord pl off).extractLsb' (8 * k) 8 ∧
    m.perm (pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) = some Perm.rx := by
  have hl : (P pl ex).code.length = 67272 := by rw [prog_code]; exact patched_length pl
  have h := codeLoaded_cell hCL (off + k) (by omega)
  have ha : pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k =
      (P pl ex).base + BitVec.ofNat 64 (off + k) := by
    rw [prog_base, pc_add]
  rw [ha]
  refine ⟨?_, h.2⟩
  rw [h.1]
  have ht := take4_drop_patched (blk := opensslDebianAesGcmCtLib.text) (pl := pl) hal
    (by rw [text_length]; exact hlen)
  have e1 : (P pl ex).code[off + k]'(by omega) =
      (((opensslDebianAesGcmCtLib.text.patched pl).drop off).take 4)[k]'(by
        simp [List.length_take, List.length_drop, patched_length]; omega) := by
    simp only [List.getElem_take, List.getElem_drop, prog_code]
  rw [e1]
  simp only [ht, bytesOfWordLE, bytesLE, List.getElem_map, List.getElem_range]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]
  have : 8 * k + i < 32 := by omega
  simp [hi, this]; omega

/-- Fetch at an aligned offset of the block: decode of the relocated word. -/
theorem fetch_word {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl)
    (hCL : (P pl ex).CodeLoaded m) {off : Nat} (hal : off % 4 = 0) (hlen : off + 4 ≤ 67272) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      decode (opensslDebianAesGcmCtText.patchedWord pl off) := by
  rw [← lib_text]
  have hb4 := base_mod4 hP
  have hnw := base_nowrap hP
  have hpc : (pl.base + BitVec.ofNat 64 off).toNat % 4 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have h1 : off % 2 ^ 64 = off := Nat.mod_eq_of_lt (by omega)
    have h2 : (pl.base.toNat + off) % 2 ^ 64 = pl.base.toNat + off := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2]; omega
  have r0 := read8_code hCL hal hlen (k := 0) (by omega)
  have r1 := read8_code hCL hal hlen (k := 1) (by omega)
  have r2 := read8_code hCL hal hlen (k := 2) (by omega)
  have r3 := read8_code hCL hal hlen (k := 3) (by omega)
  simp only [Program.fetchMem, hook_none_in hP ex (show off < 67272 by omega), Option.isSome_none,
    Bool.false_eq_true, if_false, hpc, ne_eq, not_true_eq_false]
  generalize ha : pl.base + BitVec.ofNat 64 off = a at *
  simp only [Nat.mul_zero, Nat.mul_one, Nat.reduceMul] at r0 r1 r2 r3
  have hx : m.canExec a 4 = true := by
    simp only [Memory.canExec, Memory.allPerm, BitVec.add_assoc, BitVec.reduceAdd]
    simp only [BitVec.add_zero] at r0
    simp [r0.2, r1.2, r2.2, r3.2, Perm.rx]
  simp only [hx, Bool.not_true, Bool.false_eq_true, if_false]
  congr 1
  simp only [Memory.read32]
  rw [r0.1, r1.1, r2.1, r3.1]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

theorem patchedWord_plain (pl : Placement) {off : Nat}
    (h : opensslDebianAesGcmCtText.relocAt? off = none) :
    opensslDebianAesGcmCtText.patchedWord pl off = opensslDebianAesGcmCtText.wordAt off := by
  simp [CodeBlock.patchedWord, h]

/-! ## Code slices -/

/-- The bytes of the code at offset `F` are the little-endian words `W`. Prove it once per
function (or per segment) by `unfold Slice; decide +kernel`. -/
def Slice (F : Nat) (W : List (BitVec 32)) : Prop :=
  (opensslDebianAesGcmCtPlacedCode.drop F).take (4 * W.length) = W.flatMap bytesOfWordLE

theorem wordOfBytesLE_flatMap (W : List (BitVec 32)) (i : Nat) (hi : i < W.length)
    (code : List (BitVec 8)) (F : Nat)
    (h : (code.drop F).take (4 * W.length) = W.flatMap bytesOfWordLE) :
    wordOfBytesLE code (F + 4 * i) = W[i] := by
  have h4 := drop_take_flatMap_bytesOfWordLE (fun w => w) W i hi
  rw [← h] at h4
  have hbyte : ∀ k, k < 4 → code.getD (F + 4 * i + k) 0#8 = (W[i]).extractLsb' (8 * k) 8 := by
    intro k hk
    have := congrArg (fun l : List (BitVec 8) => l[k]?) h4
    simp only [List.getElem?_take, List.getElem?_drop, if_pos hk,
      if_pos (show 4 * i + k < 4 * W.length by omega)] at this
    rw [List.getD_eq_getElem?_getD, Nat.add_assoc, this]
    have e : (bytesOfWordLE W[i])[k]? = some ((W[i]).extractLsb' (8 * k) 8) := by
      rw [List.getElem?_eq_getElem (by rw [length_bytesOfWordLE]; exact hk)]
      simp only [bytesOfWordLE, bytesLE, List.getElem_map, List.getElem_range, Option.some.injEq]
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]
      have : 8 * k + j < 32 := by omega
      simp [hj, this]; omega
    rw [e]; rfl
  have b0 := hbyte 0 (by omega)
  have b1 := hbyte 1 (by omega)
  have b2 := hbyte 2 (by omega)
  have b3 := hbyte 3 (by omega)
  rw [Nat.add_zero] at b0
  unfold wordOfBytesLE
  rw [b0, b1, b2, b3]
  generalize W[i] = w
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  interval_cases j <;> simp

theorem wordAt_of_slice {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (i : Nat)
    (hi : i < W.length) : opensslDebianAesGcmCtText.wordAt (F + 4 * i) = W[i] := by
  unfold CodeBlock.wordAt
  rw [text_code]
  exact wordOfBytesLE_flatMap W i hi _ F S

/-- Fetch of the unrelocated instruction `i` of a slice, at offset `off = F + 4 i`. -/
theorem fetch_slice {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m)
    {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (i off : Nat) {w : BitVec 32} {ins : Instr}
    (hw : W[i]? = some w) (hoff : off = F + 4 * i ∧ off % 4 = 0 ∧ off + 4 ≤ 67272)
    (hr : opensslDebianAesGcmCtText.relocAt? off = none) (hd : decode w = some ins) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some ins := by
  obtain ⟨hi, hw'⟩ := List.getElem?_eq_some_iff.mp hw
  rw [fetch_word hP hCL hoff.2.1 hoff.2.2, patchedWord_plain pl hr, hoff.1,
    wordAt_of_slice S i hi, hw', hd]

/-! ## Function addresses -/

theorem fnAddr_of {pl : Placement} {name : String} {off : Nat}
    (h : lookup name opensslDebianAesGcmCtText.symbols = some off) :
    opensslDebianAesGcmCtLib.fnAddr pl name = pl.base + BitVec.ofNat 64 off := by
  simp only [PlacedLib.fnAddr, lib_text, h, Option.getD_some]

end AesGcmCtFw
end

section
/-! # One lemma per integer instruction shape, on abstract states `mkS` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj

theorem awc_false_fst (x y : BitVec 64) : (AddWithCarry64 x y false).1 = x + y := by
  apply BitVec.eq_of_toNat_eq
  simp [AddWithCarry64, BitVec.toNat_setWidth]
  omega

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_add_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n + imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_false_fst, hd, hn]

theorem ex_and_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (mask : BitVec 64) :
    execInstWithSvc svc (.logicalImm .W64 .AND (.gpr d) (.gpr n) mask) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n &&& mask)) sp ps m v := by
  simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, hd, hn]

theorem ex_bitfield (op : BitfieldOp) (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5)
    (immr imms : Nat) :
    execInstWithSvc svc (.bitfield .W64 op (.gpr d) (.gpr n) immr imms) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (evalBitfield .W64 op (r d) (r n) immr imms)) sp ps m v := by
  simp [execInstWithSvc, State.readReg, State.writeReg, hd, hn]

theorem ex_hint (k : BitVec 7) :
    execInstWithSvc svc (.hint k) (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) r sp ps m v := by
  simp [execInstWithSvc]

theorem ex_add_shift0 (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n + r k)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64,
    awc_false_fst, hd, hn, hk]

end exec

/-! ## Flags of `cmp` -/

end AesGcmCtFw
end

section
/-! # Relocated instructions: GOT accesses, `ADRP`+`ADD`, and direct branches

* `got_direct`, `got_load`: the two instructions `adrp xN, :got:sym; ldr xN, [xN, :got_lo12:sym]`,
  relaxed (`gotDirect`) or not, leave in `xN` the symbol's address, respectively the word of the GOT
  slot.
* `adrp_add`: an adjacent `adrp xN, sym; add xN, xN, :lo12:sym` pair, relaxed or not, leaves
  `sym + addend` in `xN`.
* `fetch_adrp`, `fetch_addlo`: the same two relocations when not adjacent.
* `fetch_bl`, `fetch_b`: a relocated `bl sym` / `b sym` branches to `sym`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj AesGcmDebianCt
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

/-! ## Decoding by masks -/

/-! ## Page arithmetic -/

/-! ## The patched words decode -/

/-! ## Relocation entries of the block -/

/-! ## Branches -/

/-! ## `ADRP` and `ADD :lo12:`, not adjacent -/

/-! ## The adjacent `ADRP`+`ADD` pair -/

theorem pageOf_pc (x : BitVec 64) : x &&& 0xfffffffffffff000#64 = pageOf x := rfl

theorem ex_adr (svc : State → State) (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64)
    (sp : BitVec 64) (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128) (page : Bool)
    (d : BitVec 5) (hd : d ≠ 31#5) (off : BitVec 64) :
    execInstWithSvc svc (.adr page (.gpr d) off) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d ((if page then pageOf pc else pc) + off)) sp ps m v := by
  cases page <;> simp [execInstWithSvc, hd, pageOf_pc]

/-! ## GOT accesses -/

end AesGcmCtFw
end

section
/-! # Loads and stores inside owned or read-only byte lists; stack regions

* `memRegion_split`, `memRegion_merge`: stack frames.
* `Readable m a bs`: the bytes of `bs` at `a` are readable and hold `bs` (from `a ↦ₛ bs` or
  `a ↦ᵣ bs`), with `read128_of`, `read64_of`, `read32_of`, `canRead_slice`.
* `sat_write128`, `sat_write64'`: a store inside owned bytes. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj
open AesGcmDebian (leBytes)

/-! ## Reading -/

/-! ## Writing -/

end AesGcmCtFw
end

section
/-! # Entering a contract, calls, and returning

* `internalOk_of` / `publicOk_of`: reduce a judgment to a run from an entry state, with `EnvOk`
  unpacked and the library's data objects (`dataInit`) held beside the frame.
* `done_of_mkS`: the final state of a run satisfies the judgment.
* `call_entry` / `call_internal`: a call (`bl`, `blr`, or a tail `b`) to a function through its
  contract is one step of the caller.
* `hook_entry`, `call_memcpy`/`call_memset`/`call_memcmp` specs: the same for a hooked external
  function. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj AesGcmDebianCt VerifiedLibraries.Musl
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

end AesGcmCtFw
end

section
/-! # The three input/output modes of the contracts (`ioPre`, `ioPost`) -/

set_option autoImplicit false

namespace AesGcmCtFw

open Arm64 Arm64.Obj AesGcmDebianCt
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

end AesGcmCtFw
end

section
/-! # One lemma per vector instruction shape, on abstract states `mkS`

Vector results are stated through `lo`, `hi` (the 64-bit halves), `pm` (the 64 × 64 carry-less
product) and `rev64`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

/-! ## Loads and stores of vector registers

`LD1`/`ST1` of 1–4 `Q` registers, without and with post-increment by the transfer size
(`rm = 31`), and `LDR`/`STR`/`LDP`/`STP` of `Q` registers. -/

end exec

end AesGcmCtFw
end

section
/-! # Shared lemmas of the provider-function proofs

Stack frames as byte slices, reads of words inside owned bytes, the provider table in the data
object, and the instruction shapes the C code of the provider uses that `AesGcmDebianFw` lacks. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj AesGcmDebianCt AesGcmCtFw
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

/-! ## Stack frames -/

/-! ## Stores and loads of single cells -/

/-! ## Words inside readable bytes -/

/-! ## Instructions -/

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_ldrb (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hr : m.canRead (r n + off) 1 = true) :
    execInstWithSvc svc (.ldr .W32 .B8 false (.gpr t) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r t ((m.read8 (r n + off)).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ht, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

end exec

end AesGcmCtFw

namespace AesGcmCtFw

open Arm64 Arm64.Obj AesGcmDebianCt AesGcmCtFw
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

end exec

/-! ## Relocation pairs, through the words -/

/-! ## The engine of the provider context -/

/-! ## The provider table in the data object -/

end AesGcmCtFw
end

section
section
/-! A concrete placement of `AesGcmDebian.opensslDebianAesGcmCtLib`: text at `0x100000`, data objects
from `0x120000`, `OPENSSL_armcap_P` at `0x121000`, external functions from `0x130000`; every GOT
access (`adrGotPage` site) relaxed to `NOP + ADR`. Kernel-checked proofs that it is `Placeable`,
`GotLocalRelaxed` and `ArmcapUniform`. -/

namespace AesGcmDebianCtNonvac

open Arm64 Arm64.Obj AesGcmDebianCt

/-! ## Decidability of the range conditions -/

instance (p t : BitVec 64) : Decidable (BranchInRange p t) := by
  unfold BranchInRange; infer_instance
instance (p t : BitVec 64) : Decidable (AdrpInRange p t) := by
  unfold AdrpInRange; infer_instance
instance (p t : BitVec 64) : Decidable (AdrInRange p t) := by
  unfold AdrInRange; infer_instance
instance (s : Nat) (t : BitVec 64) : Decidable (Lo12Aligned s t) := by
  unfold Lo12Aligned; infer_instance
instance (p t : BitVec 64) : Decidable (Imm19InRange p t) := by
  unfold Imm19InRange; infer_instance
instance (p t : BitVec 64) : Decidable (TstBr14InRange p t) := by
  unfold TstBr14InRange; infer_instance
instance (p t : BitVec 64) : Decidable (Prel32InRange p t) := by
  unfold Prel32InRange; infer_instance
instance (t : BitVec 64) : Decidable (Abs32InRange t) := by
  unfold Abs32InRange; infer_instance
instance (t : BitVec 64) : Decidable (TlsUInt32InRange t) := by
  unfold TlsUInt32InRange; infer_instance
instance (t : BitVec 64) : Decidable (TprelHi12InRange t) := by
  unfold TprelHi12InRange; infer_instance
instance (t : BitVec 64) : Decidable (TprelLo12InRange t) := by
  unfold TprelLo12InRange; infer_instance
instance (t : BitVec 64) : Decidable (TprelG1InRange t) := by
  unfold TprelG1InRange; infer_instance
instance (t : BitVec 64) : Decidable (TprelG0InRange t) := by
  unfold TprelG0InRange; infer_instance
instance (t : BitVec 64) : Decidable (TlsIeInRange t) := by
  unfold TlsIeInRange; infer_instance

instance (k : RelocKind) (p t : BitVec 64) : Decidable (CodeRelocInRange k p t) := by
  cases k <;> unfold CodeRelocInRange <;> infer_instance

instance (blk : CodeBlock) (pl : Placement) (k : RelocKind) (off : Nat) (p t : BitVec 64) :
    Decidable (blk.relocInRange pl k off p t) := by
  unfold CodeBlock.relocInRange
  split <;> infer_instance

/-! ## The placement -/

/-- Addresses of the non-block symbols. -/
def rhoTable : List (String × Nat) := [
  ("libcrypto_lib_aesv8_armx:.rodata", 0x120000),
  ("libcrypto_lib_gcm128:.rodata.str1.8+0x0", 0x120100),
  ("rem_4bit [libcrypto_lib_gcm128]", 0x120200),
  ("libdefault_lib_cipher_aes_gcm_hw:.data.rel.ro", 0x120300),
  ("OPENSSL_armcap_P", 0x121000),
  ("memcpy", 0x130000),
  ("memset", 0x130100),
  ("AES_set_encrypt_key", 0x130300),
  ("CRYPTO_clear_free", 0x130400),
  ("CRYPTO_malloc", 0x130500),
  ("AES_encrypt", 0x130600),
  ("ossl_bsaes_ctr32_encrypt_blocks", 0x130700)]

/-- The byte offsets of the GOT accesses (`adrGotPage` relocations) of the text block. -/
def gotOffs : List Nat :=
  (opensslDebianAesGcmCtText.relocs.filter fun r => r.kind == .adrGotPage).map (·.off)

def pl0 : Placement where
  base := 0x100000#64
  ρ := fun s => BitVec.ofNat 64 ((lookup s rhoTable).getD 0)
  relax := fun off => decide (off ∈ gotOffs)
  b2b := fun _ => false

set_option maxRecDepth 100000

/-! ## Range conditions that hold whether or not a pair is relaxed

`relocInRange` branches on `gotPairAt`, which reads the code bytes; `Strong` is the conjunction of
the branches, so it can be checked without reading the (67272-byte) code list. -/

def Strong (kind : RelocKind) (place target : BitVec 64) : Prop :=
  match kind with
  | .adrGotPage => AdrpInRange place target
  | .ld64GotLo12Nc => AdrInRange place target ∧ Lo12Aligned 3 target
  | .tlsieAdrGottprelPage21 => TlsIeInRange target ∧ AdrpInRange place target
  | .tlsieLd64GottprelLo12Nc => TlsIeInRange target ∧ Lo12Aligned 3 target
  | k => CodeRelocInRange k place target

instance (k : RelocKind) (p t : BitVec 64) : Decidable (Strong k p t) := by
  cases k <;> unfold Strong <;> infer_instance

theorem relocInRange_of_strong (blk : CodeBlock) (pl : Placement) (k : RelocKind) (off : Nat)
    (p t : BitVec 64) (h : Strong k p t) : blk.relocInRange pl k off p t := by
  cases k <;> unfold Strong at h <;> unfold CodeBlock.relocInRange <;>
    (repeat' split) <;> first | trivial | exact h | exact h.1 | exact h.2

theorem code_len : opensslDebianAesGcmCtText.code.length = 67272 := by decide +kernel

theorem text_relocs_strong : ∀ r ∈ opensslDebianAesGcmCtText.relocs,
    r.off % 4 = 0 ∧ r.off + 4 ≤ 67272 ∧
    Strong r.kind (pl0.base + BitVec.ofNat 64 r.off)
      (opensslDebianAesGcmCtText.relocTarget pl0 r.off r) := by
  decide +kernel

theorem text_relocs_ok : ∀ r ∈ opensslDebianAesGcmCtLib.text.relocs,
    r.off % 4 = 0 ∧ r.off + 4 ≤ opensslDebianAesGcmCtLib.text.code.length ∧
    opensslDebianAesGcmCtLib.text.relocInRange pl0 r.kind r.off
      (pl0.base + BitVec.ofNat 64 r.off)
      (opensslDebianAesGcmCtLib.text.relocTarget pl0 r.off r) := by
  intro r hr
  obtain ⟨h1, h2, h3⟩ := text_relocs_strong r hr
  refine ⟨h1, ?_, relocInRange_of_strong _ _ _ _ _ _ h3⟩
  show r.off + 4 ≤ opensslDebianAesGcmCtText.code.length
  rw [code_len]; exact h2

theorem got_not_relaxable : ∀ off ∈ gotOffs, opensslDebianAesGcmCtText.relaxableAt off = false := by
  decide +kernel

theorem symbols_ok' : ∀ s ∈ opensslDebianAesGcmCtText.symbols, s.2 % 4 = 0 ∧ s.2 ≤ 67272 := by
  decide +kernel

theorem externs_ok' : ∀ e ∈ opensslDebianAesGcmCtText.externs,
    lookup e opensslDebianAesGcmCtText.symbols = none ∧ 67272 ≤ (pl0.ρ e - pl0.base).toNat := by
  decide +kernel

theorem text_placeable : opensslDebianAesGcmCtLib.text.Placeable pl0 where
  align_pos := by decide +kernel
  base_aligned := by decide +kernel
  no_wrap := by decide +kernel
  len_aligned := by decide +kernel
  relocs_nodup := by decide +kernel
  relocs_ok := text_relocs_ok
  relaxed_ok := by
    intro off r h
    exfalso
    simp only [CodeBlock.relaxedAt, Bool.and_eq_true] at h
    have hm : off ∈ gotOffs := of_decide_eq_true h.2
    have h1 : opensslDebianAesGcmCtText.relaxableAt off = true := h.1
    rw [got_not_relaxable off hm] at h1
    exact Bool.false_ne_true h1
  symbols_ok := by
    intro s hs
    show s.2 % 4 = 0 ∧ s.2 ≤ opensslDebianAesGcmCtText.code.length
    rw [code_len]; exact symbols_ok' s hs
  externs_ok := by
    intro e he
    show lookup e opensslDebianAesGcmCtText.symbols = none ∧
      opensslDebianAesGcmCtText.code.length ≤ (pl0.ρ e - pl0.base).toNat
    rw [code_len]; exact externs_ok' e he

theorem placeable : opensslDebianAesGcmCtLib.Placeable pl0 where
  text := text_placeable
  data_nodup := by decide +kernel
  data_ok := by decide +kernel
  data_relocs_ok := by decide +kernel

theorem gotLocalRelaxed : GotLocalRelaxed pl0 := by
  intro r hr hk _
  have : r.off ∈ gotOffs := List.mem_map.2 ⟨r, List.mem_filter.2 ⟨hr, by simp [hk]⟩, rfl⟩
  simp [gotDirect, pl0, this]

theorem armcapUniform : ArmcapUniform pl0 := by
  unfold ArmcapUniform gotDirect
  decide +kernel

end AesGcmDebianCtNonvac
end

section
/-! Shared lemmas for the `memcpy` and `CRYPTO_memcmp` hooks: writing bytes given by a function of
the address (`writeFn`), the heaps `fHeap` it produces, reading a byte string out of `↦ₛ`/`↦ᵣ`. -/

open Arm64

namespace AesGcmDebianCtNonvac.Hk

/-! ## Single-byte writes -/

theorem read8_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).read8 x = if x = a then v else m.read8 x := by
  unfold Memory.read8 Memory.write8
  by_cases h : x = a <;> simp [h]

theorem perm_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).perm x = m.perm x := by
  unfold Memory.perm Memory.write8 Memory.rawPerm
  by_cases h : x = a
  · subst h
    cases hc : m.cells x with
    | none => simp
    | some c =>
      obtain ⟨p, b⟩ := c
      cases p <;> simp [Perm.rwx]
  · simp [h]

theorem isLazyFree_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).isLazyFree x = if x = a then false else m.isLazyFree x := by
  unfold Memory.isLazyFree Memory.write8 Memory.rawPerm
  by_cases h : x = a
  · subst h
    cases hc : m.cells x with
    | none => simp
    | some c =>
      obtain ⟨p, b⟩ := c
      cases p <;> simp
  · simp [h]

theorem isAnon_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).isAnon x = m.isAnon x := by
  unfold Memory.isAnon Memory.write8 Memory.rawPerm
  by_cases h : x = a
  · subst h
    cases hc : m.cells x with
    | none => simp
    | some c =>
      obtain ⟨p, b⟩ := c
      cases p <;> simp
  · simp [h]

/-! ## Writing `f x` at each address `x` of a region -/

/-- Writes `f x` at each `x` of `[a, a + n)`. -/
def writeFn (f : BitVec 64 → BitVec 8) : Memory → BitVec 64 → Nat → Memory
  | m, _, 0 => m
  | m, a, n + 1 => writeFn f (m.write8 a (f a)) (a + 1#64) n

theorem inRegion_succ (a x : BitVec 64) (n : Nat) :
    InRegion a (n + 1) x ↔ x = a ∨ InRegion (a + 1#64) n x := by
  unfold InRegion
  bv_omega

theorem wf_read8 (f : BitVec 64 → BitVec 8) (n : Nat) : ∀ (m : Memory) (a x : BitVec 64),
    (writeFn f m a n).read8 x = if InRegion a n x then f x else m.read8 x := by
  induction n with
  | zero => intro m a x; simp [writeFn, InRegion]
  | succ n ih =>
    intro m a x
    rw [writeFn, ih, read8_write8]
    by_cases h1 : InRegion (a + 1#64) n x
    · simp [h1, (inRegion_succ a x n).2 (Or.inr h1)]
    · by_cases h2 : x = a
      · subst h2
        simp [(inRegion_succ x x n).2 (Or.inl rfl)]
      · have h3 : ¬ InRegion a (n + 1) x := fun h => by
          rcases (inRegion_succ a x n).1 h with h | h
          · exact h2 h
          · exact h1 h
        simp [h1, h2, h3]

theorem wf_perm (f : BitVec 64 → BitVec 8) (n : Nat) : ∀ (m : Memory) (a x : BitVec 64),
    (writeFn f m a n).perm x = m.perm x := by
  induction n with
  | zero => intro m a x; rfl
  | succ n ih =>
    intro m a x
    rw [writeFn, ih, perm_write8]

theorem wf_isAnon (f : BitVec 64 → BitVec 8) (n : Nat) : ∀ (m : Memory) (a x : BitVec 64),
    (writeFn f m a n).isAnon x = m.isAnon x := by
  induction n with
  | zero => intro m a x; rfl
  | succ n ih =>
    intro m a x
    rw [writeFn, ih, isAnon_write8]

theorem wf_isLazyFree (f : BitVec 64 → BitVec 8) (n : Nat) : ∀ (m : Memory) (a x : BitVec 64),
    (writeFn f m a n).isLazyFree x = if InRegion a n x then false else m.isLazyFree x := by
  induction n with
  | zero => intro m a x; simp [writeFn, InRegion]
  | succ n ih =>
    intro m a x
    rw [writeFn, ih, isLazyFree_write8]
    by_cases h1 : InRegion (a + 1#64) n x
    · simp [h1, (inRegion_succ a x n).2 (Or.inr h1)]
    · by_cases h2 : x = a
      · simp [h2, (inRegion_succ a a n).2 (Or.inl rfl)]
      · have h3 : ¬ InRegion a (n + 1) x := fun h => by
          rcases (inRegion_succ a x n).1 h with h | h
          · exact h2 h
          · exact h1 h
        simp [h1, h2, h3]

/-! ## Heaps -/

/-- The heap owning `[a, a + n)` read-write with byte `f x` at `x`. -/
def fHeap (f : BitVec 64 → BitVec 8) (a : BitVec 64) (n : Nat) : Heap :=
  { phys := fun x => if InRegion a n x then some (.rw (f x)) else none }

theorem empty_union (h : Heap) : Heap.empty.union h = h := rfl

theorem empty_disjoint (h : Heap) : Heap.empty.Disjoint h := by
  refine ⟨fun _ => Or.inl rfl, fun _ _ => Or.inl rfl, fun _ _ => Or.inl rfl, ?_,
    fun _ => Or.inl rfl⟩
  intro γ k oa v h
  rcases h with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h

theorem ofNat_succ (a : BitVec 64) (i : Nat) :
    a + 1#64 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (i + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem fHeap_holds (f : BitVec 64 → BitVec 8) : ∀ (bs : List (BitVec 8)) (a : BitVec 64),
    bs.length ≤ 2 ^ 64 →
    (∀ (i : Nat) (hi : i < bs.length), f (a + BitVec.ofNat 64 i) = bs[i]) →
    (pointsToBytes a bs).holds (fHeap f a bs.length) := by
  intro bs
  induction bs with
  | nil =>
    intro a _ _
    show fHeap f a 0 = Heap.empty
    unfold fHeap Heap.empty
    congr
  | cons b bs ih =>
    intro a hn hf
    have hb : f a = b := by
      have := hf 0 (by simp)
      simpa using this
    refine ⟨Heap.singleton a b, fHeap f (a + 1#64) bs.length, ?_, ?_, rfl,
      ih (a + 1#64) (by simp at hn; omega) (fun i hi => by
        rw [ofNat_succ]
        exact hf (i + 1) (by simp; omega))⟩
    · have ha : ¬ InRegion (a + 1#64) bs.length a := by
        simp at hn
        unfold InRegion
        bv_omega
      refine ⟨fun x => ?_, fun _ _ => Or.inl rfl, fun _ _ => Or.inl rfl, ?_, fun _ => Or.inl rfl⟩
      · by_cases hx : x = a
        · subst hx
          exact Or.inr (Or.inl (by simp [fHeap, ha]))
        · exact Or.inl (by simp [Heap.singleton, hx])
      · intro γ k oa v h
        rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    · unfold fHeap Heap.singleton Heap.union
      congr
      funext x
      by_cases hx : x = a
      · subst hx
        simp [(inRegion_succ x x bs.length).2 (Or.inl rfl), hb]
      · by_cases h1 : InRegion (a + 1#64) bs.length x
        · simp [hx, h1, (inRegion_succ a x bs.length).2 (Or.inr h1)]
        · have h3 : ¬ InRegion a (bs.length + 1) x := fun h => by
            rcases (inRegion_succ a x bs.length).1 h with h | h
            · exact hx h
            · exact h1 h
          simp [hx, h1, h3]

/-- `h'` is `h` with the values of some read-write cells changed. -/
def Rew (h h' : Heap) : Prop :=
  (∀ a, h'.phys a = h.phys a ∨
    ∃ b b', h.phys a = some (.rw b) ∧ h'.phys a = some (.rw b')) ∧
  h'.auth = h.auth ∧ h'.frag = h.frag ∧ h'.mapped = h.mapped

theorem Rew.disjoint {h h' g : Heap} (r : Rew h h') (d : h.Disjoint g) : h'.Disjoint g := by
  obtain ⟨r1, ra, rf, rm⟩ := r
  obtain ⟨d1, d2, d3, d4, d5⟩ := d
  refine ⟨fun a => ?_, ?_, ?_, ?_, ?_⟩
  · rcases r1 a with e | ⟨b, b', e1, e2⟩
    · rw [e]; exact d1 a
    · rcases d1 a with h0 | h0 | ⟨c, c1, _⟩
      · rw [e1] at h0; cases h0
      · exact Or.inr (Or.inl h0)
      · rw [e1] at c1; cases c1
  · rw [ra]; exact d2
  · rw [rf]; exact d3
  · rw [ra, rf]; exact d4
  · rw [rm]; exact d5

theorem Rew.union_left {h h' : Heap} (g : Heap) (r : Rew h h') : Rew (h.union g) (h'.union g) := by
  obtain ⟨r1, ra, rf, rm⟩ := r
  refine ⟨fun a => ?_, ?_, ?_, ?_⟩
  · rcases r1 a with e | ⟨b, b', e1, e2⟩
    · left; simp only [Heap.union, e]
    · right; exact ⟨b, b', by simp [Heap.union, e1], by simp [Heap.union, e2]⟩
  · simp only [Heap.union, ra]
  · simp only [Heap.union, rf]
  · simp only [Heap.union, rm]

theorem matches_fn {H H' : Heap} {m : Memory} {p : BitVec 64} {n : Nat}
    {f : BitVec 64 → BitVec 8}
    (hM : H.Matches m) (r : Rew H H')
    (hin : ∀ a, InRegion p n a → H'.phys a = some (.rw (f a)) ∧ ∃ b, H.phys a = some (.rw b))
    (hout : ∀ a, ¬ InRegion p n a → H'.phys a = H.phys a) :
    H'.Matches (writeFn f m p n) := by
  obtain ⟨_, ra, rf, rm⟩ := r
  obtain ⟨hM1, ⟨B, hB⟩, hM3⟩ := hM
  refine ⟨fun a c hc => ?_, ⟨B, fun γ hγ k => by rw [ra, rf]; exact hB γ hγ k⟩, fun a ha => ?_⟩
  · by_cases h : InRegion p n a
    · obtain ⟨h1, b, h2⟩ := hin a h
      rw [h1] at hc
      cases hc
      have := hM1 a _ h2
      simp only at this
      simp [wf_read8, wf_perm, wf_isLazyFree, h, this.2.1]
    · rw [hout a h] at hc
      have := hM1 a c hc
      cases c <;> simpa [wf_read8, wf_perm, wf_isLazyFree, h] using this
  · rw [rm] at ha
    rw [wf_perm, wf_isAnon]
    exact hM3 a ha

/-! ## Reading byte strings out of a matched heap -/

theorem union_phys_left {h₁ h₂ : Heap} {x : BitVec 64} {c : HeapCell}
    (hc : h₁.phys x = some c) : (h₁.union h₂).phys x = some c := by
  show (match h₁.phys x with | some b => some b | none => h₂.phys x) = some c
  rw [hc]

theorem union_phys_right {h₁ h₂ : Heap} (d : h₁.Disjoint h₂) {x : BitVec 64} {c : HeapCell}
    (hc : h₂.phys x = some c) : (h₁.union h₂).phys x = some c := by
  show (match h₁.phys x with | some b => some b | none => h₂.phys x) = some c
  rcases d.1 x with e | e | ⟨b, e1, e2⟩
  · rw [e]; exact hc
  · rw [e] at hc; cases hc
  · rw [e1]; rw [e2] at hc; exact hc

/-- Every cell of `h` is a cell of `H`. -/
def Sub (h H : Heap) : Prop := ∀ x c, h.phys x = some c → H.phys x = some c

theorem Sub.refl (h : Heap) : Sub h h := fun _ _ hc => hc

theorem Sub.left {h H : Heap} (g : Heap) (s : Sub h H) : Sub h (H.union g) :=
  fun x c hc => union_phys_left (s x c hc)

theorem Sub.right {h H g : Heap} (d : g.Disjoint H) (s : Sub h H) : Sub h (g.union H) :=
  fun x c hc => union_phys_right d (s x c hc)

theorem pts_phys : ∀ (bs : List (BitVec 8)) (a : BitVec 64) (h : Heap),
    (pointsToBytes a bs).holds h → ∀ (i : Nat) (hi : i < bs.length),
      h.phys (a + BitVec.ofNat 64 i) = some (.rw bs[i]) := by
  intro bs
  induction bs with
  | nil => intro a h _ i hi; simp at hi
  | cons b bs ih =>
    intro a h hh i hi
    obtain ⟨h₁, h₂, d, rfl, rfl, h2h⟩ := hh
    cases i with
    | zero =>
      apply union_phys_left
      simp [Heap.singleton]
    | succ i =>
      apply union_phys_right d
      rw [← ofNat_succ]
      exact ih (a + 1#64) h₂ h2h i (by simp at hi; omega)

theorem pts_phys_ro : ∀ (bs : List (BitVec 8)) (a : BitVec 64) (h : Heap),
    (pointsToBytesRO a bs).holds h → ∀ (i : Nat) (hi : i < bs.length),
      h.phys (a + BitVec.ofNat 64 i) = some (.ro bs[i]) := by
  intro bs
  induction bs with
  | nil => intro a h _ i hi; simp at hi
  | cons b bs ih =>
    intro a h hh i hi
    obtain ⟨h₁, h₂, d, rfl, rfl, h2h⟩ := hh
    cases i with
    | zero =>
      apply union_phys_left
      simp [Heap.singletonRO]
    | succ i =>
      apply union_phys_right d
      rw [← ofNat_succ]
      exact ih (a + 1#64) h₂ h2h i (by simp at hi; omega)

theorem matches_read {H : Heap} {m : Memory} (hM : H.Matches m) {x : BitVec 64} {b : BitVec 8}
    (h : H.phys x = some (.rw b) ∨ H.phys x = some (.ro b)) : m.read8 x = b := by
  rcases h with h | h
  · exact (hM.1 x _ h).1
  · exact (hM.1 x _ h).1

/-- A `rw` cell of `h` at `x` and a `rw` cell of `g` at `x` contradict `h.Disjoint g`. -/
theorem disjoint_rw {h g : Heap} (d : h.Disjoint g) {x : BitVec 64} {b c : BitVec 8}
    (hb : h.phys x = some (.rw b)) (hc : g.phys x = some (.rw c)) : False := by
  rcases d.1 x with e | e | ⟨b', e1, _⟩
  · rw [e] at hb; cases hb
  · rw [e] at hc; cases hc
  · rw [e1] at hb; cases hb

/-- A heap with a `rw` cell at every address `a + i`, `i < n`, disjoint from a heap with a `rw` cell
at some address, has `n < 2 ^ 64`. -/
theorem lt_of_cover {h g : Heap} (d : h.Disjoint g) {a x : BitVec 64} {c : BitVec 8} {n : Nat}
    (hh : ∀ (i : Nat), i < n → ∃ b, h.phys (a + BitVec.ofNat 64 i) = some (.rw b))
    (hg : g.phys x = some (.rw c)) : n < 2 ^ 64 := by
  refine Nat.lt_of_not_le fun hle => ?_
  obtain ⟨b, hb⟩ := hh (x - a).toNat (Nat.lt_of_lt_of_le (BitVec.isLt _) hle)
  have hx : a + BitVec.ofNat 64 (x - a).toNat = x := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm]
    exact BitVec.sub_add_cancel x a
  rw [hx] at hb
  exact disjoint_rw d hb hg

theorem stack_phys (sp : BitVec 64) (m : Memory) :
    (regionHeap (sp - BitVec.ofNat 64 VerifiedLibraries.Musl.externStack)
      VerifiedLibraries.Musl.externStack m).phys
        (sp - BitVec.ofNat 64 VerifiedLibraries.Musl.externStack) =
      some (.rw (m.read8 (sp - BitVec.ofNat 64 VerifiedLibraries.Musl.externStack))) := by
  simp [regionHeap, InRegion, VerifiedLibraries.Musl.externStack]

theorem inRegion_add (a : BitVec 64) {i n : Nat} (h : i < n) :
    InRegion a n (a + BitVec.ofNat 64 i) := by
  unfold InRegion
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) h

/-! ## Register writes -/

end AesGcmDebianCtNonvac.Hk
end

section
/-! Non-vacuity of `VerifiedLibraries.Musl.cryptoMemcpySpec` and `cryptoMemcpyROSpec`: a hook that
copies the `x2` bytes at `x1` to `x0` and returns to `x30`, leaving `x0`, meets both contracts. -/

open Arm64

namespace AesGcmDebianCtNonvac.Copy

open AesGcmDebianCtNonvac.Hk

/-- Writes, at each address `x` of `[x0, x0 + x2)`, the byte that was at `x - x0 + x1` on entry,
and returns to `x30`, leaving `x0`. -/
def hookMemcpy (s : State) : State :=
  (s.setMem (writeFn (fun x => s.mem.read8 (x - s.readReg64 .x0 + s.readReg64 .x1)) s.mem
    (s.readReg64 .x0) (s.readReg64 .x2).toNat)).setPC (s.readReg64 .lr)

/-- The two `memcpy` contracts, with the source assertion `P src bs` abstracted. -/
def cpySpec (P : BitVec 64 → List (BitVec 8) → SepProp) :
    Spec (BitVec 64 × BitVec 64 × List (BitVec 8)) :=
  VerifiedLibraries.Musl.cExtern
    (fun (dst, src, bs) s =>
      s.readReg64 .x0 = dst ∧ s.readReg64 .x1 = src ∧
      s.readReg64 .x2 = BitVec.ofNat 64 bs.length)
    (fun (dst, src, bs) => memRegion dst bs.length ∗ P src bs)
    (fun (dst, src, bs) sf => ⌜sf.readReg64 .x0 = dst⌝ ∗ (dst ↦ₛ bs) ∗ P src bs)

theorem hookMemcpy_ok (P : BitVec 64 → List (BitVec 8) → SepProp)
    (hP : ∀ src bs h, (P src bs).holds h → ∀ (i : Nat) (hi : i < bs.length),
      h.phys (src + BitVec.ofNat 64 i) = some (.rw bs[i]) ∨
      h.phys (src + BitVec.ofNat 64 i) = some (.ro bs[i])) :
    HookOk hookMemcpy (cpySpec P) := by
  rintro ⟨dst, src, bs⟩ R s0 hrun ⟨H, hH, hM⟩ _
  obtain ⟨H1, hR, d1, rfl, ⟨hP0, H2, -, rfl, ⟨rfl, hx0, hx1, hx2⟩,
    ⟨hPre, hS, d2, rfl, ⟨hD, hSrc, d3, rfl, ⟨mm, rfl⟩, hSrcH⟩, ⟨mS, hSh⟩⟩⟩, hRh⟩ := hH
  rw [empty_union] at d1 hM
  have hS_eq : hS = regionHeap (s0.sp - BitVec.ofNat 64 VerifiedLibraries.Musl.externStack)
      VerifiedLibraries.Musl.externStack mS := hSh
  have hn : bs.length < 2 ^ 64 :=
    lt_of_cover (h := (regionHeap dst bs.length mm).union hSrc) (a := dst) d2
      (fun i hi => ⟨mm.read8 (dst + BitVec.ofNat 64 i),
        union_phys_left (by simp [regionHeap, inRegion_add dst hi])⟩)
      (by rw [hS_eq]; exact stack_phys _ _)
  have hsub : Sub hSrc ((((regionHeap dst bs.length mm).union hSrc).union hS).union hR) :=
    Sub.left _ (Sub.left _ (Sub.right d3 (Sub.refl _)))
  have hsrc : ∀ (i : Nat) (hi : i < bs.length),
      s0.mem.read8 (src + BitVec.ofNat 64 i) = bs[i] := fun i hi => by
    apply matches_read hM
    rcases hP src bs hSrc hSrcH i hi with h | h
    · exact Or.inl (hsub _ _ h)
    · exact Or.inr (hsub _ _ h)
  let f : BitVec 64 → BitVec 8 := fun x => s0.mem.read8 (x - dst + src)
  have hf : ∀ (i : Nat) (hi : i < bs.length), f (dst + BitVec.ofNat 64 i) = bs[i] := by
    intro i hi
    show s0.mem.read8 (dst + BitVec.ofNat 64 i - dst + src) = bs[i]
    rw [BitVec.add_comm dst, BitVec.add_sub_cancel, BitVec.add_comm]
    exact hsrc i hi
  have r0 : Rew (regionHeap dst bs.length mm) (fHeap f dst bs.length) := by
    refine ⟨fun a => ?_, rfl, rfl, rfl⟩
    by_cases h : InRegion dst bs.length a
    · exact Or.inr ⟨mm.read8 a, f a, by simp [regionHeap, h], by simp [fHeap, h]⟩
    · left; simp [regionHeap, fHeap, h]
  have r0' := Rew.union_left hSrc r0
  have r1 := Rew.union_left hS r0'
  have r2 := Rew.union_left hR r1
  have hmem : (hookMemcpy s0).mem = writeFn f s0.mem dst bs.length := by
    show writeFn (fun x => s0.mem.read8 (x - s0.readReg64 .x0 + s0.readReg64 .x1)) s0.mem
      (s0.readReg64 .x0) (s0.readReg64 .x2).toNat = _
    rw [hx0, hx1, hx2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  refine ⟨?_, rfl, Or.inl ⟨⟨rfl, rfl, hrun⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl⟩, ?_⟩⟩
  · intro a hfr
    rw [hmem]
    have hout : ¬ InRegion dst bs.length a := by
      intro h
      have := hM.1 a (.rw (mm.read8 a)) (by simp [Heap.union, regionHeap, h])
      simp only at this
      simp [Memory.Frozen, this.2.1, Perm.rw, Perm.frozen] at hfr
    simp [wf_read8, wf_perm, wf_isLazyFree, wf_isAnon, hout]
  · rw [hmem]
    refine ⟨(((fHeap f dst bs.length).union hSrc).union hS).union hR,
      ⟨((fHeap f dst bs.length).union hSrc).union hS, hR, r1.disjoint d1, rfl,
        ⟨(fHeap f dst bs.length).union hSrc, hS, r0'.disjoint d2, rfl,
          ⟨Heap.empty, (fHeap f dst bs.length).union hSrc, empty_disjoint _,
            (empty_union _).symm, ⟨rfl, hx0⟩,
            ⟨fHeap f dst bs.length, hSrc, r0.disjoint d3, rfl,
              fHeap_holds f bs dst (Nat.le_of_lt hn) hf, hSrcH⟩⟩, ⟨mS, hSh⟩⟩, hRh⟩,
      matches_fn hM r2 (fun a h => ⟨by simp [Heap.union, fHeap, h],
        mm.read8 a, by simp [Heap.union, regionHeap, h]⟩) (fun a h => by
          simp [Heap.union, fHeap, regionHeap, h])⟩

theorem hookMemcpy_ok_owned : HookOk hookMemcpy VerifiedLibraries.Musl.cryptoMemcpySpec :=
  hookMemcpy_ok pointsToBytes (fun src bs h hh i hi => Or.inl (pts_phys bs src h hh i hi))

theorem hookMemcpy_ok_ro : HookOk hookMemcpy VerifiedLibraries.Musl.cryptoMemcpyROSpec :=
  hookMemcpy_ok pointsToBytesRO (fun src bs h hh i hi => Or.inr (pts_phys_ro bs src h hh i hi))

end AesGcmDebianCtNonvac.Copy
end

section
/-! Non-vacuity of `VerifiedLibraries.Musl.cryptoMemsetSpec`: a hook that writes `x2` copies of
the low byte of `x1` at `x0` and returns to `x30` meets the contract. Copied from the
Poly1305 (Debian libsodium) non-vacuity proof, `poly1305-debian-ct-readings/proofs/Memset.lean`,
under a new namespace. Self-contained against the published bundles. -/

open Arm64

namespace AesGcmDebianCtNonvac.Fill

/-! ## Single-byte writes -/

theorem read8_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).read8 x = if x = a then v else m.read8 x := by
  unfold Memory.read8 Memory.write8
  by_cases h : x = a <;> simp [h]

theorem perm_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).perm x = m.perm x := by
  unfold Memory.perm Memory.write8 Memory.rawPerm
  by_cases h : x = a
  · subst h
    cases hc : m.cells x with
    | none => simp
    | some c =>
      obtain ⟨p, b⟩ := c
      cases p <;> simp [Perm.rwx]
  · simp [h]

theorem isLazyFree_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).isLazyFree x = if x = a then false else m.isLazyFree x := by
  unfold Memory.isLazyFree Memory.write8 Memory.rawPerm
  by_cases h : x = a
  · subst h
    cases hc : m.cells x with
    | none => simp
    | some c =>
      obtain ⟨p, b⟩ := c
      cases p <;> simp
  · simp [h]

theorem isAnon_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).isAnon x = m.isAnon x := by
  unfold Memory.isAnon Memory.write8 Memory.rawPerm
  by_cases h : x = a
  · subst h
    cases hc : m.cells x with
    | none => simp
    | some c =>
      obtain ⟨p, b⟩ := c
      cases p <;> simp
  · simp [h]

/-! ## Writing `n` copies of a byte -/

theorem inRegion_succ (a x : BitVec 64) (n : Nat) :
    InRegion a (n + 1) x ↔ x = a ∨ InRegion (a + 1#64) n x := by
  unfold InRegion
  bv_omega

theorem zeros_read8 (c : BitVec 8) (n : Nat) : ∀ (m : Memory) (a x : BitVec 64),
    (m.writeBytes a (List.replicate n c)).read8 x = if InRegion a n x then c else m.read8 x := by
  induction n with
  | zero => intro m a x; simp [Memory.writeBytes, InRegion]
  | succ n ih =>
    intro m a x
    rw [List.replicate_succ, Memory.writeBytes, ih, read8_write8]
    by_cases h1 : InRegion (a + 1#64) n x
    · simp [h1, (inRegion_succ a x n).2 (Or.inr h1)]
    · by_cases h2 : x = a
      · simp [h2, (inRegion_succ a a n).2 (Or.inl rfl)]
      · have h3 : ¬ InRegion a (n + 1) x := fun h => by
          rcases (inRegion_succ a x n).1 h with h | h
          · exact h2 h
          · exact h1 h
        simp [h1, h2, h3]

theorem zeros_perm (c : BitVec 8) (n : Nat) : ∀ (m : Memory) (a x : BitVec 64),
    (m.writeBytes a (List.replicate n c)).perm x = m.perm x := by
  induction n with
  | zero => intro m a x; rfl
  | succ n ih =>
    intro m a x
    rw [List.replicate_succ, Memory.writeBytes, ih, perm_write8]

theorem zeros_isAnon (c : BitVec 8) (n : Nat) : ∀ (m : Memory) (a x : BitVec 64),
    (m.writeBytes a (List.replicate n c)).isAnon x = m.isAnon x := by
  induction n with
  | zero => intro m a x; rfl
  | succ n ih =>
    intro m a x
    rw [List.replicate_succ, Memory.writeBytes, ih, isAnon_write8]

theorem zeros_isLazyFree (c : BitVec 8) (n : Nat) : ∀ (m : Memory) (a x : BitVec 64),
    (m.writeBytes a (List.replicate n c)).isLazyFree x =
      if InRegion a n x then false else m.isLazyFree x := by
  induction n with
  | zero => intro m a x; simp [Memory.writeBytes, InRegion]
  | succ n ih =>
    intro m a x
    rw [List.replicate_succ, Memory.writeBytes, ih, isLazyFree_write8]
    by_cases h1 : InRegion (a + 1#64) n x
    · simp [h1, (inRegion_succ a x n).2 (Or.inr h1)]
    · by_cases h2 : x = a
      · simp [h2, (inRegion_succ a a n).2 (Or.inl rfl)]
      · have h3 : ¬ InRegion a (n + 1) x := fun h => by
          rcases (inRegion_succ a x n).1 h with h | h
          · exact h2 h
          · exact h1 h
        simp [h1, h2, h3]

/-! ## Heaps -/

/-- The heap owning `[a, a + n)` read-write with every byte zero. -/
def zHeap (c : BitVec 8) (a : BitVec 64) (n : Nat) : Heap :=
  { phys := fun x => if InRegion a n x then some (.rw c) else none }

theorem empty_union (h : Heap) : Heap.empty.union h = h := rfl

theorem zHeap_holds (c : BitVec 8) (n : Nat) : ∀ (a : BitVec 64), n ≤ 2 ^ 64 →
    (pointsToBytes a (List.replicate n c)).holds (zHeap c a n) := by
  induction n with
  | zero =>
    intro a _
    show zHeap c a 0 = Heap.empty
    unfold zHeap Heap.empty
    congr
  | succ n ih =>
    intro a hn
    refine ⟨Heap.singleton a c, zHeap c (a + 1#64) n, ?_, ?_, rfl, ih (a + 1#64) (by omega)⟩
    · have ha : ¬ InRegion (a + 1#64) n a := by
        unfold InRegion
        bv_omega
      refine ⟨fun x => ?_, fun _ _ => Or.inl rfl, fun _ _ => Or.inl rfl, ?_, fun _ => Or.inl rfl⟩
      · by_cases hx : x = a
        · subst hx
          exact Or.inr (Or.inl (by simp [zHeap, ha]))
        · exact Or.inl (by simp [Heap.singleton, hx])
      · intro γ k oa v h
        rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    · unfold zHeap Heap.singleton Heap.union
      congr
      funext x
      by_cases hx : x = a
      · subst hx
        simp [(inRegion_succ x x n).2 (Or.inl rfl)]
      · by_cases h1 : InRegion (a + 1#64) n x
        · simp [hx, h1, (inRegion_succ a x n).2 (Or.inr h1)]
        · have h3 : ¬ InRegion a (n + 1) x := fun h => by
            rcases (inRegion_succ a x n).1 h with h | h
            · exact hx h
            · exact h1 h
          simp [hx, h1, h3]

/-- `h'` is `h` with the values of some read-write cells changed. -/
def Rew (h h' : Heap) : Prop :=
  (∀ a, h'.phys a = h.phys a ∨
    ∃ b b', h.phys a = some (.rw b) ∧ h'.phys a = some (.rw b')) ∧
  h'.auth = h.auth ∧ h'.frag = h.frag ∧ h'.mapped = h.mapped

theorem Rew.disjoint {h h' g : Heap} (r : Rew h h') (d : h.Disjoint g) : h'.Disjoint g := by
  obtain ⟨r1, ra, rf, rm⟩ := r
  obtain ⟨d1, d2, d3, d4, d5⟩ := d
  refine ⟨fun a => ?_, ?_, ?_, ?_, ?_⟩
  · rcases r1 a with e | ⟨b, b', e1, e2⟩
    · rw [e]; exact d1 a
    · rcases d1 a with h0 | h0 | ⟨c, c1, _⟩
      · rw [e1] at h0; cases h0
      · exact Or.inr (Or.inl h0)
      · rw [e1] at c1; cases c1
  · rw [ra]; exact d2
  · rw [rf]; exact d3
  · rw [ra, rf]; exact d4
  · rw [rm]; exact d5

theorem Rew.union_left {h h' : Heap} (g : Heap) (r : Rew h h') : Rew (h.union g) (h'.union g) := by
  obtain ⟨r1, ra, rf, rm⟩ := r
  refine ⟨fun a => ?_, ?_, ?_, ?_⟩
  · rcases r1 a with e | ⟨b, b', e1, e2⟩
    · left; simp only [Heap.union, e]
    · right; exact ⟨b, b', by simp [Heap.union, e1], by simp [Heap.union, e2]⟩
  · simp only [Heap.union, ra]
  · simp only [Heap.union, rf]
  · simp only [Heap.union, rm]

theorem matches_zeros {H H' : Heap} {m : Memory} {p : BitVec 64} {n : Nat} {c : BitVec 8}
    (hM : H.Matches m) (r : Rew H H')
    (hin : ∀ a, InRegion p n a → H'.phys a = some (.rw c) ∧ ∃ b, H.phys a = some (.rw b))
    (hout : ∀ a, ¬ InRegion p n a → H'.phys a = H.phys a) :
    H'.Matches (m.writeBytes p (List.replicate n c)) := by
  obtain ⟨_, ra, rf, rm⟩ := r
  obtain ⟨hM1, ⟨B, hB⟩, hM3⟩ := hM
  refine ⟨fun a c hc => ?_, ⟨B, fun γ hγ k => by rw [ra, rf]; exact hB γ hγ k⟩, fun a ha => ?_⟩
  · by_cases h : InRegion p n a
    · obtain ⟨h1, b, h2⟩ := hin a h
      rw [h1] at hc
      cases hc
      have := hM1 a _ h2
      simp only at this
      simp [zeros_read8, zeros_perm, zeros_isLazyFree, h, this.2.1]
    · rw [hout a h] at hc
      have := hM1 a c hc
      cases c <;> simpa [zeros_read8, zeros_perm, zeros_isLazyFree, h] using this
  · rw [rm] at ha
    rw [zeros_perm, zeros_isAnon]
    exact hM3 a ha

/-! ## The hook -/

/-- Writes `x2` copies of the low byte of `x1` at `x0` and returns to `x30`, leaving `x0`. -/
def hookMemset (s : State) : State :=
  (s.setMem (s.mem.writeBytes (s.readReg64 .x0)
    (List.replicate (s.readReg64 .x2).toNat ((s.readReg32 .x1).truncate 8)))).setPC (s.readReg64 .lr)

theorem hookMemset_ok : HookOk hookMemset VerifiedLibraries.Musl.cryptoMemsetSpec := by
  rintro ⟨p, c, n⟩ R s0 hrun ⟨H, hH, hM⟩ _
  obtain ⟨H1, hR, d1, rfl, ⟨hP, H2, -, rfl, ⟨rfl, hx0, hx1, hx2⟩,
    ⟨hReg, hS, d2, rfl, ⟨mm, rfl⟩, ⟨mS, hSh⟩⟩⟩, hRh⟩ := hH
  rw [empty_union] at d1 hM
  have hS_eq : hS = regionHeap (s0.sp - BitVec.ofNat 64 VerifiedLibraries.Musl.externStack)
      VerifiedLibraries.Musl.externStack mS := hSh
  have hn : n < 2 ^ 64 := by
    refine Nat.lt_of_not_le fun hle => ?_
    have hin : InRegion p n (s0.sp - BitVec.ofNat 64 VerifiedLibraries.Musl.externStack) := by
      unfold InRegion
      exact Nat.lt_of_lt_of_le (BitVec.isLt _) hle
    rcases d2.1 (s0.sp - BitVec.ofNat 64 VerifiedLibraries.Musl.externStack) with h | h | ⟨c, h, _⟩
    · simp [regionHeap, hin] at h
    · simp [hS_eq, regionHeap, InRegion, VerifiedLibraries.Musl.externStack] at h
    · simp [regionHeap, hin] at h
  have r0 : Rew (regionHeap p n mm) (zHeap c p n) := by
    refine ⟨fun a => ?_, rfl, rfl, rfl⟩
    by_cases h : InRegion p n a
    · exact Or.inr ⟨mm.read8 a, c, by simp [regionHeap, h], by simp [zHeap, h]⟩
    · left; simp [regionHeap, zHeap, h]
  have r1 := Rew.union_left hS r0
  have r2 := Rew.union_left hR r1
  have hmem : (hookMemset s0).mem = s0.mem.writeBytes p (List.replicate n c) := by
    simp only [hookMemset, hx0, hx1, hx2]; rfl
  have hd0 : Heap.empty.Disjoint (zHeap c p n) := by
    refine ⟨fun _ => Or.inl rfl, fun _ _ => Or.inl rfl, fun _ _ => Or.inl rfl, ?_,
      fun _ => Or.inl rfl⟩
    intro γ k oa v h
    rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  refine ⟨?_, rfl, Or.inl ⟨⟨rfl, rfl, hrun⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl⟩, ?_⟩⟩
  · intro a hfr
    rw [hmem]
    have hout : ¬ InRegion p n a := by
      intro h
      have := hM.1 a (.rw (mm.read8 a)) (by simp [Heap.union, regionHeap, h])
      simp only at this
      simp [Memory.Frozen, this.2.1, Perm.rw, Perm.frozen] at hfr
    simp [zeros_read8, zeros_perm, zeros_isLazyFree, zeros_isAnon, hout]
  · rw [hmem]
    refine ⟨((zHeap c p n).union hS).union hR,
      ⟨(zHeap c p n).union hS, hR, r1.disjoint d1, rfl,
        ⟨zHeap c p n, hS, r0.disjoint d2, rfl,
          ⟨Heap.empty, zHeap c p n, hd0, (empty_union _).symm, ⟨rfl, hx0⟩,
            zHeap_holds c n p (Nat.le_of_lt hn)⟩, ⟨mS, hSh⟩⟩, hRh⟩,
      matches_zeros hM r2 (fun a h => ⟨by simp [Heap.union, zHeap, h],
        mm.read8 a, by simp [Heap.union, regionHeap, h]⟩) (fun a h => by
          simp [Heap.union, zHeap, regionHeap, h])⟩

end AesGcmDebianCtNonvac.Fill
end

section
/-! # Non-vacuity of the Debian OpenSSL AES-GCM constant-time judgments

The placement `pl0`, the hook table `hooks0` (`memcpy` and `memset` hooks, everything else none) and
the capability word `0x1024` (bits 2, 5, 12) satisfy `EnvOk` and `CapOk`. -/

namespace AesGcmDebianCtNonvac

open Arm64 Arm64.Obj AesGcmDebianCt

/-- The hook table. -/
def hooks0 (name : String) : Option (State → State) :=
  if name = "memcpy" then some Copy.hookMemcpy
  else if name = "memset" then some Fill.hookMemset
  else none

theorem memcpyOk : AesGcmDebian.MemcpyOk hooks0 :=
  ⟨⟨Copy.hookMemcpy, by simp [hooks0], Copy.hookMemcpy_ok_owned⟩,
    ⟨Copy.hookMemcpy, by simp [hooks0], Copy.hookMemcpy_ok_ro⟩⟩

theorem memsetOk : AesGcmDebian.MemsetOk hooks0 :=
  ⟨Fill.hookMemset, by simp [hooks0], Fill.hookMemset_ok⟩

instance (a b : BitVec 64) (n : Nat) : Decidable (Link.InRange a b n) := by
  unfold Link.InRange; infer_instance

instance (b1 n1 b2 n2 : Nat) : Decidable (RangesDisjoint b1 n1 b2 n2) := by
  unfold RangesDisjoint; infer_instance

theorem externFns_inj : ∀ e₁ ∈ Link.PlacedLib.externFns opensslDebianAesGcmCtLib,
    ∀ e₂ ∈ Link.PlacedLib.externFns opensslDebianAesGcmCtLib, pl0.ρ e₁ = pl0.ρ e₂ → e₁ = e₂ := by
  decide +kernel

theorem linkOk : Link.PlacedLib.LinkOk opensslDebianAesGcmCtLib pl0 hooks0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e₁ h₁ e₂ h₂ h
    rw [externFns_inj e₁ h₁ e₂ h₂ h]
  · decide +kernel
  · decide +kernel
  · unfold Link.DataDisjoint; decide +kernel
  · decide +kernel

theorem envOk : EnvOk pl0 hooks0 :=
  ⟨placeable, gotLocalRelaxed, armcapUniform, memcpyOk, memsetOk, linkOk⟩

end AesGcmDebianCtNonvac

end
end

section
/-! # `gcm_gmult_4bit` is not constant-time: two runs differing in one secret byte

The placement `pl0` and hooks `hooks0`; two memories that agree except at `Xi[15]` (`0x00` and
`0x10`); the first ten instructions end with the load `ldr x7, [x1, x3]`, `x3 = Xi[15] & 0xf0`,
whose address differs. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtGm4

open Arm64 Arm64.Obj AesGcmDebianCt AesGcmDebianCtNonvac AesGcmCtFw Leakage

abbrev prog : Program := AesGcmCtFw.P pl0 hooks0

/-- Entry offset of `gcm_gmult_4bit`. -/
abbrev F : Nat := 0xe340

def xiA : BitVec 64 := 0x200000#64
def htA : BitVec 64 := 0x210000#64
def spA : BitVec 64 := 0x300000#64
def lrA : BitVec 64 := 0x400000#64

def dataSyms : List SymDataInfo := opensslDebianAesGcmCtData

def d0 : SymDataInfo := dataSyms[0]
def d1 : SymDataInfo := dataSyms[1]
def d2 : SymDataInfo := dataSyms[2]
def d3 : SymDataInfo := dataSyms[3]

def a0 : BitVec 64 := 0x120000#64
def a1 : BitVec 64 := 0x120100#64
def a2 : BitVec 64 := 0x120200#64
def a3 : BitVec 64 := 0x120300#64

theorem data_eq : lib.data = [d0, d1, d2, d3] := rfl
theorem rho0 : pl0.ρ d0.sym = a0 := by decide +kernel
theorem rho1 : pl0.ρ d1.sym = a1 := by decide +kernel
theorem rho2 : pl0.ρ d2.sym = a2 := by decide +kernel
theorem rho3 : pl0.ρ d3.sym = a3 := by decide +kernel

def b0 : List (BitVec 8) := lib.patchedData pl0 d0
def b1 : List (BitVec 8) := lib.patchedData pl0 d1
def b2 : List (BitVec 8) := lib.patchedData pl0 d2
def b3 : List (BitVec 8) := lib.patchedData pl0 d3

theorem len0 : b0.length = 48 := by decide +kernel
theorem len1 : b1.length = 25 := by decide +kernel
theorem len2 : b2.length = 128 := by decide +kernel
theorem len3 : b3.length = 96 := by decide +kernel

theorem ro0 : d0.readOnly = true := rfl
theorem ro1 : d1.readOnly = true := rfl
theorem ro2 : d2.readOnly = true := rfl
theorem ro3 : d3.readOnly = true := rfl

/-- The byte string `Xi`: zero but for the last byte. -/
def xi (v : BitVec 8) : List (BitVec 8) := List.replicate 15 0#8 ++ [v]
def ht : List (BitVec 8) := List.replicate 256 0#8

def codeF (a : BitVec 64) : BitVec 8 := prog.code.getD (a - 0x100000#64).toNat 0#8
def f0 (a : BitVec 64) : BitVec 8 := b0.getD (a - a0).toNat 0#8
def f1 (a : BitVec 64) : BitVec 8 := b1.getD (a - a1).toNat 0#8
def f2 (a : BitVec 64) : BitVec 8 := b2.getD (a - a2).toNat 0#8
def f3 (a : BitVec 64) : BitVec 8 := b3.getD (a - a3).toNat 0#8
def fx (v : BitVec 8) (a : BitVec 64) : BitVec 8 := (xi v).getD (a - xiA).toNat 0#8
def fh (a : BitVec 64) : BitVec 8 := ht.getD (a - htA).toNat 0#8

def bytesF (v : BitVec 8) (a : BitVec 64) : BitVec 8 :=
  if InRegion 0x100000#64 67272 a then codeF a
  else if InRegion a0 48 a then f0 a
  else if InRegion a1 25 a then f1 a
  else if InRegion a2 128 a then f2 a
  else if InRegion a3 96 a then f3 a
  else if InRegion xiA 16 a then fx v a
  else fh a

def permF (a : BitVec 64) : Option Perm :=
  if InRegion 0x100000#64 67272 a then some Perm.rx
  else if InRegion a0 48 a ∨ InRegion a1 25 a ∨ InRegion a2 128 a ∨ InRegion a3 96 a then
    some Perm.ro
  else if InRegion xiA 16 a ∨ InRegion htA 256 a then some Perm.rw
  else none

def mem (v : BitVec 8) : Memory := Memory.ofFn (bytesF v) permF

theorem read8_mem (v : BitVec 8) (a : BitVec 64) : (mem v).read8 a = bytesF v a := rfl
theorem perm_mem (v : BitVec 8) (a : BitVec 64) : (mem v).perm a = (permF a).map Perm.rwx := by
  unfold mem Memory.ofFn Memory.perm
  cases h : permF a <;> simp [h]

theorem prog_len : prog.code.length = 67272 := by
  rw [AesGcmCtFw.prog_code]; exact AesGcmCtFw.patched_length pl0
theorem prog_base : prog.base = 0x100000#64 := by
  rw [AesGcmCtFw.prog_base]; rfl

theorem inreg_add (a : BitVec 64) {i n : Nat} (h : i < n) (hn : n ≤ 2 ^ 64) :
    InRegion a n (a + BitVec.ofNat 64 i) ∧ (a + BitVec.ofNat 64 i - a).toNat = i := by
  have e : (a + BitVec.ofNat 64 i - a).toNat = i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact ⟨by unfold InRegion; omega, e⟩

theorem lazy_mem (v : BitVec 8) (a : BitVec 64) : (mem v).isLazyFree a = false := by
  have hp : ∀ p, permF a = some p → p.lazyFree = false := by
    unfold permF
    intro p h
    split_ifs at h <;> cases h <;> rfl
  show (match some (permF a, bytesF v a) with | some (some p, _) => p.lazyFree | _ => false) = false
  cases h : permF a with
  | none => rfl
  | some p => exact hp p h

theorem codeLoaded (v : BitVec 8) : prog.CodeLoaded (mem v) := by
  unfold Program.CodeLoaded
  refine ⟨by rw [prog_base]; decide, by rw [prog_base, prog_len]; decide, fun i hi => ?_⟩
  have hi' : i < 67272 := by rw [prog_len] at hi; exact hi
  obtain ⟨h1, h2⟩ := inreg_add 0x100000#64 hi' (by omega)
  rw [prog_base]
  refine ⟨?_, ?_, lazy_mem _ _⟩
  · rw [read8_mem, bytesF, if_pos h1, codeF, h2, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi]
    rfl
  · rw [perm_mem, permF, if_pos h1]; rfl

/-! ## The heap -/

/-- Read-only heap over `[a, a + n)` with byte `f x` at `x`. -/
def rHeap (f : BitVec 64 → BitVec 8) (a : BitVec 64) (n : Nat) : Heap :=
  { phys := fun x => if InRegion a n x then some (.ro (f x)) else none }

/-- A heap that only has physical cells. -/
def Phys (h : Heap) : Prop :=
  (∀ γ k, h.auth γ k = none) ∧ (∀ γ k, h.frag γ k = none) ∧ ∀ a, h.mapped a = false

theorem phys_empty : Phys Heap.empty := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
theorem phys_union {h g : Heap} (a : Phys h) (b : Phys g) : Phys (h.union g) := by
  refine ⟨fun γ k => ?_, fun γ k => ?_, fun x => ?_⟩
  · simp [Heap.union, a.1, b.1]
  · simp [Heap.union, a.2.1, b.2.1]
  · simp [Heap.union, a.2.2, b.2.2]
theorem phys_rHeap (f : BitVec 64 → BitVec 8) (a : BitVec 64) (n : Nat) : Phys (rHeap f a n) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
theorem phys_fHeap (f : BitVec 64 → BitVec 8) (a : BitVec 64) (n : Nat) :
    Phys (Hk.fHeap f a n) := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

/-- Heaps with only physical cells at disjoint addresses are disjoint. -/
theorem disj {h g : Heap} (a : Phys h) (b : Phys g)
    (d : ∀ x, h.phys x = none ∨ g.phys x = none) : h.Disjoint g := by
  refine ⟨fun x => ?_, fun γ k => Or.inl (a.1 γ k), fun γ k => Or.inl (a.2.1 γ k), ?_,
    fun x => Or.inl (a.2.2 x)⟩
  · rcases d x with e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
  · intro γ k oa v e
    rcases e with ⟨e, _⟩ | ⟨e, _⟩
    · rw [a.1] at e; cases e
    · rw [b.1] at e; cases e

theorem rHeap_holds (f : BitVec 64 → BitVec 8) : ∀ (bs : List (BitVec 8)) (a : BitVec 64),
    bs.length ≤ 2 ^ 64 →
    (∀ (i : Nat) (hi : i < bs.length), f (a + BitVec.ofNat 64 i) = bs[i]) →
    (pointsToBytesRO a bs).holds (rHeap f a bs.length) := by
  intro bs
  induction bs with
  | nil =>
    intro a _ _
    show rHeap f a 0 = Heap.empty
    unfold rHeap Heap.empty
    congr
  | cons b bs ih =>
    intro a hn hf
    have hb : f a = b := by
      have := hf 0 (by simp)
      simpa using this
    have ha : ¬ InRegion (a + 1#64) bs.length a := by
      simp at hn
      unfold InRegion
      bv_omega
    refine ⟨Heap.singletonRO a b, rHeap f (a + 1#64) bs.length, ?_, ?_, rfl,
      ih (a + 1#64) (by simp at hn; omega) (fun i hi => by
        rw [Hk.ofNat_succ]
        exact hf (i + 1) (by simp; omega))⟩
    · refine disj ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩ (phys_rHeap _ _ _) (fun x => ?_)
      by_cases hx : x = a
      · subst hx; exact Or.inr (by simp [rHeap, ha])
      · exact Or.inl (by simp [Heap.singletonRO, hx])
    · unfold rHeap Heap.singletonRO Heap.union
      congr
      funext x
      by_cases hx : x = a
      · subst hx
        simp [(Hk.inRegion_succ x x bs.length).2 (Or.inl rfl), hb]
      · by_cases h1 : InRegion (a + 1#64) bs.length x
        · simp [hx, h1, (Hk.inRegion_succ a x bs.length).2 (Or.inr h1)]
        · have h3 : ¬ InRegion a (bs.length + 1) x := fun h => by
            rcases (Hk.inRegion_succ a x bs.length).1 h with h | h
            · exact hx h
            · exact h1 h
          simp [hx, h1, h3]

theorem getD_of (bs : List (BitVec 8)) (a : BitVec 64) (hn : bs.length ≤ 2 ^ 64)
    (i : Nat) (hi : i < bs.length) :
    bs.getD (a + BitVec.ofNat 64 i - a).toNat 0#8 = bs[i] := by
  rw [(inreg_add a hi hn).2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

def h0 : Heap := rHeap f0 a0 48
def h1 : Heap := rHeap f1 a1 25
def h2 : Heap := rHeap f2 a2 128
def h3 : Heap := rHeap f3 a3 96
def hx (v : BitVec 8) : Heap := Hk.fHeap (fx v) xiA 16
def hh : Heap := Hk.fHeap fh htA 256

theorem holds0 : (pointsToBytesRO a0 b0).holds h0 := by
  have := rHeap_holds f0 b0 a0 (by rw [len0]; omega) (getD_of b0 a0 (by rw [len0]; omega))
  rwa [len0] at this
theorem holds1 : (pointsToBytesRO a1 b1).holds h1 := by
  have := rHeap_holds f1 b1 a1 (by rw [len1]; omega) (getD_of b1 a1 (by rw [len1]; omega))
  rwa [len1] at this
theorem holds2 : (pointsToBytesRO a2 b2).holds h2 := by
  have := rHeap_holds f2 b2 a2 (by rw [len2]; omega) (getD_of b2 a2 (by rw [len2]; omega))
  rwa [len2] at this
theorem holds3 : (pointsToBytesRO a3 b3).holds h3 := by
  have := rHeap_holds f3 b3 a3 (by rw [len3]; omega) (getD_of b3 a3 (by rw [len3]; omega))
  rwa [len3] at this

theorem xi_len (v : BitVec 8) : (xi v).length = 16 := by simp [xi]
theorem ht_len : ht.length = 256 := by simp [ht]

theorem holdsX (v : BitVec 8) : (pointsToBytes xiA (xi v)).holds (hx v) := by
  have := Hk.fHeap_holds (fx v) (xi v) xiA (by rw [xi_len]; omega)
    (getD_of (xi v) xiA (by rw [xi_len]; omega))
  rwa [xi_len] at this
theorem holdsH : (pointsToBytes htA ht).holds hh := by
  have := Hk.fHeap_holds fh ht htA (by rw [ht_len]; omega) (getD_of ht htA (by rw [ht_len]; omega))
  rwa [ht_len] at this

/-- `[a, a+n)` and `[b, b+k)` do not meet. -/
theorem nomeet {a b x : BitVec 64} {n k : Nat} (h : a.toNat + n ≤ b.toNat ∨ b.toNat + k ≤ a.toNat)
    (ha : a.toNat + n ≤ 2 ^ 64) (hb : b.toNat + k ≤ 2 ^ 64)
    (h1 : InRegion a n x) (h2 : InRegion b k x) : False := by
  unfold InRegion at h1 h2
  rw [BitVec.toNat_sub] at h1 h2
  have := x.isLt
  have := a.isLt
  have := b.isLt
  omega

/-- The heap of the precondition and the data objects. -/
def dataHeap : Heap := h0.union (h1.union (h2.union h3))
def preHeap (v : BitVec 8) : Heap := (hx v).union hh
def allHeap (v : BitVec 8) : Heap := (preHeap v).union dataHeap

/-- Where a cell of a one-region heap lies. -/
theorem rcell {f : BitVec 64 → BitVec 8} {a x : BitVec 64} {n : Nat} {c : HeapCell}
    (h : (rHeap f a n).phys x = some c) : InRegion a n x ∧ c = .ro (f x) := by
  simp only [rHeap] at h
  split at h
  · rename_i hr; cases h; exact ⟨hr, rfl⟩
  · cases h
theorem wcell {f : BitVec 64 → BitVec 8} {a x : BitVec 64} {n : Nat} {c : HeapCell}
    (h : (Hk.fHeap f a n).phys x = some c) : InRegion a n x ∧ c = .rw (f x) := by
  simp only [Hk.fHeap] at h
  split at h
  · rename_i hr; cases h; exact ⟨hr, rfl⟩
  · cases h

theorem ucell {h g : Heap} {x : BitVec 64} {c : HeapCell} (e : (h.union g).phys x = some c) :
    h.phys x = some c ∨ g.phys x = some c := by
  have e' : (match h.phys x with | some b => some b | none => g.phys x) = some c := e
  cases hc : h.phys x with
  | some b => rw [hc] at e'; exact Or.inl e'
  | none => rw [hc] at e'; exact Or.inr e'

theorem disj_reg {h g : Heap} (a : Phys h) (b : Phys g) {p q : BitVec 64} {n k : Nat}
    (hr : ∀ x c, h.phys x = some c → InRegion p n x)
    (gr : ∀ x c, g.phys x = some c → InRegion q k x)
    (s : p.toNat + n ≤ q.toNat ∨ q.toNat + k ≤ p.toNat)
    (hp : p.toNat + n ≤ 2 ^ 64) (hq : q.toNat + k ≤ 2 ^ 64) : h.Disjoint g := by
  refine disj a b (fun x => ?_)
  cases e : h.phys x with
  | none => exact Or.inl rfl
  | some c =>
    cases e' : g.phys x with
    | none => exact Or.inr rfl
    | some c' => exact (nomeet s hp hq (hr x c e) (gr x c' e')).elim

theorem in0 : ∀ x c, h0.phys x = some c → InRegion a0 48 x := fun _ _ h => (rcell h).1
theorem in1 : ∀ x c, h1.phys x = some c → InRegion a1 25 x := fun _ _ h => (rcell h).1
theorem in2 : ∀ x c, h2.phys x = some c → InRegion a2 128 x := fun _ _ h => (rcell h).1
theorem in3 : ∀ x c, h3.phys x = some c → InRegion a3 96 x := fun _ _ h => (rcell h).1
theorem inX (v : BitVec 8) : ∀ x c, (hx v).phys x = some c → InRegion xiA 16 x :=
  fun _ _ h => (wcell h).1
theorem inH : ∀ x c, hh.phys x = some c → InRegion htA 256 x := fun _ _ h => (wcell h).1

theorem grow {a b x : BitVec 64} {n k : Nat} (h : a.toNat ≤ b.toNat ∧ b.toNat + k ≤ a.toNat + n)
    (hn : a.toNat + n ≤ 2 ^ 64) (r : InRegion b k x) : InRegion a n x := by
  unfold InRegion at r ⊢
  rw [BitVec.toNat_sub] at r ⊢
  have := x.isLt
  have := a.isLt
  have := b.isLt
  omega

theorem in23 : ∀ x c, (h2.union h3).phys x = some c → InRegion a2 352 x := by
  intro x c h
  rcases ucell h with h | h
  · exact grow (by decide) (by decide) (in2 x c h)
  · exact grow (by decide) (by decide) (in3 x c h)
theorem in123 : ∀ x c, (h1.union (h2.union h3)).phys x = some c → InRegion a1 608 x := by
  intro x c h
  rcases ucell h with h | h
  · exact grow (by decide) (by decide) (in1 x c h)
  · exact grow (by decide) (by decide) (in23 x c h)
theorem inData : ∀ x c, dataHeap.phys x = some c → InRegion a0 864 x := by
  intro x c h
  rcases ucell h with h | h
  · exact grow (by decide) (by decide) (in0 x c h)
  · exact grow (by decide) (by decide) (in123 x c h)
theorem inPre (v : BitVec 8) : ∀ x c, (preHeap v).phys x = some c → InRegion xiA 65792 x := by
  intro x c h
  rcases ucell h with h | h
  · exact grow (by decide) (by decide) (inX v x c h)
  · exact grow (by decide) (by decide) (inH x c h)

theorem dataHolds : (lib.dataInit pl0).holds dataHeap := by
  have e : lib.dataInit pl0 = (pointsToBytesRO a0 b0) ∗ (pointsToBytesRO a1 b1) ∗
      (pointsToBytesRO a2 b2) ∗ (pointsToBytesRO a3 b3) := by
    unfold PlacedLib.dataInit
    rw [data_eq]
    simp only [List.map_cons, List.map_nil, sepAll, ro0, ro1, ro2, ro3, if_true, rho0, rho1,
      rho2, rho3, b0, b1, b2, b3]
  rw [e]
  have p23 : Phys (h2.union h3) := phys_union (phys_rHeap _ _ _) (phys_rHeap _ _ _)
  have p123 : Phys (h1.union (h2.union h3)) := phys_union (phys_rHeap _ _ _) p23
  refine ⟨h0, _, ?_, rfl, holds0, h1, _, ?_, rfl, holds1, h2, h3, ?_, rfl, holds2, holds3⟩
  · exact disj_reg (phys_rHeap _ _ _) p123 in0 in123 (by decide) (by decide) (by decide)
  · exact disj_reg (phys_rHeap _ _ _) p23 in1 in23 (by decide) (by decide) (by decide)
  · exact disj_reg (phys_rHeap _ _ _) (phys_rHeap _ _ _) in2 in3 (by decide) (by decide)
      (by decide)

theorem phys_pre (v : BitVec 8) : Phys (preHeap v) :=
  phys_union (phys_fHeap _ _ _) (phys_fHeap _ _ _)
theorem phys_data : Phys dataHeap :=
  phys_union (phys_rHeap _ _ _)
    (phys_union (phys_rHeap _ _ _) (phys_union (phys_rHeap _ _ _) (phys_rHeap _ _ _)))

def CellOk (v : BitVec 8) (x : BitVec 64) : HeapCell → Prop
  | .rw b => (mem v).read8 x = b ∧ (mem v).perm x = some Perm.rw ∧ (mem v).isLazyFree x = false
  | .ro b => (mem v).read8 x = b ∧ ((mem v).perm x).r = true ∧ (mem v).isLazyFree x = false
  | .protNone b => (mem v).read8 x = b ∧ (mem v).perm x = some Perm.protNone ∧
      (mem v).isLazyFree x = false
  | .lazy => (mem v).perm x = some Perm.rw
  | .protNoneLazy => (mem v).perm x = some Perm.protNone

theorem matches_all (v : BitVec 8) : (allHeap v).Matches (mem v) := by
  have p : Phys (allHeap v) := phys_union (phys_pre v) phys_data
  refine ⟨fun x c h => ?_, ⟨0, fun γ _ k => ⟨p.1 γ k, p.2.1 γ k⟩⟩, fun x h => ?_⟩
  swap
  · rw [p.2.2] at h; cases h
  suffices CellOk v x c by
    cases c <;> exact this
  have ro : ∀ (a : BitVec 64) (n : Nat) (f : BitVec 64 → BitVec 8),
      InRegion a n x → c = .ro (f x) → bytesF v x = f x → permF x = some Perm.ro →
      CellOk v x c := by
    intro a n f _ hc hb hp
    subst hc
    refine ⟨hb, ?_, lazy_mem _ _⟩
    rw [perm_mem, hp]; rfl
  have rw' : ∀ (f : BitVec 64 → BitVec 8),
      c = .rw (f x) → bytesF v x = f x → permF x = some Perm.rw → CellOk v x c := by
    intro f hc hb hp
    subst hc
    refine ⟨hb, ?_, lazy_mem _ _⟩
    rw [perm_mem, hp]; rfl
  -- the regions are pairwise disjoint
  have X : ∀ (a b : BitVec 64) (n k : Nat), InRegion a n x →
      a.toNat + n ≤ b.toNat ∨ b.toNat + k ≤ a.toNat → a.toNat + n ≤ 2 ^ 64 →
      b.toNat + k ≤ 2 ^ 64 → ¬ InRegion b k x :=
    fun a b n k r s ha hb r' => nomeet s ha hb r r'
  rcases ucell h with h | h
  · rcases ucell h with h | h
    · obtain ⟨r, hc⟩ := wcell h
      have n0 := X _ 0x100000#64 _ 67272 r (by decide) (by decide) (by decide)
      have n1 := X _ a0 _ 48 r (by decide) (by decide) (by decide)
      have n2 := X _ a1 _ 25 r (by decide) (by decide) (by decide)
      have n3 := X _ a2 _ 128 r (by decide) (by decide) (by decide)
      have n4 := X _ a3 _ 96 r (by decide) (by decide) (by decide)
      refine rw' (fx v) hc ?_ ?_
      · simp only [bytesF, if_neg n0, if_neg n1, if_neg n2, if_neg n3, if_neg n4, if_pos r]
      · simp only [permF, n0, n1, n2, n3, n4, r, or_self, if_false, true_or, if_true]
    · obtain ⟨r, hc⟩ := wcell h
      have n0 := X _ 0x100000#64 _ 67272 r (by decide) (by decide) (by decide)
      have n1 := X _ a0 _ 48 r (by decide) (by decide) (by decide)
      have n2 := X _ a1 _ 25 r (by decide) (by decide) (by decide)
      have n3 := X _ a2 _ 128 r (by decide) (by decide) (by decide)
      have n4 := X _ a3 _ 96 r (by decide) (by decide) (by decide)
      have n5 := X _ xiA _ 16 r (by decide) (by decide) (by decide)
      refine rw' fh hc ?_ ?_
      · simp only [bytesF, if_neg n0, if_neg n1, if_neg n2, if_neg n3, if_neg n4, if_neg n5]
      · simp only [permF, n0, n1, n2, n3, n4, n5, r, or_self, if_false, or_true, if_true]
  · rcases ucell h with h | h
    · obtain ⟨r, hc⟩ := rcell h
      have n0 := X _ 0x100000#64 _ 67272 r (by decide) (by decide) (by decide)
      refine ro _ _ f0 r hc ?_ ?_
      · simp only [bytesF, if_neg n0, if_pos r]
      · simp only [permF, n0, r, if_false, true_or, if_true]
    rcases ucell h with h | h
    · obtain ⟨r, hc⟩ := rcell h
      have n0 := X _ 0x100000#64 _ 67272 r (by decide) (by decide) (by decide)
      have n1 := X _ a0 _ 48 r (by decide) (by decide) (by decide)
      refine ro _ _ f1 r hc ?_ ?_
      · simp only [bytesF, if_neg n0, if_neg n1, if_pos r]
      · simp only [permF, n0, r, if_false, true_or, or_true, if_true]
    rcases ucell h with h | h
    · obtain ⟨r, hc⟩ := rcell h
      have n0 := X _ 0x100000#64 _ 67272 r (by decide) (by decide) (by decide)
      have n1 := X _ a0 _ 48 r (by decide) (by decide) (by decide)
      have n2 := X _ a1 _ 25 r (by decide) (by decide) (by decide)
      refine ro _ _ f2 r hc ?_ ?_
      · simp only [bytesF, if_neg n0, if_neg n1, if_neg n2, if_pos r]
      · simp only [permF, n0, r, if_false, true_or, or_true, if_true]
    · obtain ⟨r, hc⟩ := rcell h
      have n0 := X _ 0x100000#64 _ 67272 r (by decide) (by decide) (by decide)
      have n1 := X _ a0 _ 48 r (by decide) (by decide) (by decide)
      have n2 := X _ a1 _ 25 r (by decide) (by decide) (by decide)
      have n3 := X _ a2 _ 128 r (by decide) (by decide) (by decide)
      refine ro _ _ f3 r hc ?_ ?_
      · simp only [bytesF, if_neg n0, if_neg n1, if_neg n2, if_neg n3, if_pos r]
      · simp only [permF, n0, r, if_false, or_true, if_true]

/-! ## The two entry states -/

def regs0 : RegFile :=
  ⟨fun i => if i = 0#5 then xiA else if i = 1#5 then htA else if i = 30#5 then lrA else 0#64⟩

def entry (v : BitVec 8) : State :=
  { regs := regs0, sp := spA, pc := prog.base + BitVec.ofNat 64 F, mem := mem v }

/-- The ten instructions. -/
def ins : List Instr :=
  [.hint 0x22#7,
   .ldr .W32 .B8 false (.gpr 2#5) (.Offset (.gpr 0#5) 0xf#64),
   .adr true (.gpr 8#5) 0x12000#64,
   .addSubImm .W64 .ADD (.gpr 8#5) (.gpr 8#5) 0x200#12 false,
   .addSubImm .W64 .ADD (.gpr 5#5) (.gpr 0#5) 0x00e#12 false,
   .logicalImm .W64 .AND (.gpr 3#5) (.gpr 2#5) 0xf0#64,
   .bitfield .W64 .UBFM (.gpr 2#5) (.gpr 2#5) 60 3,
   .addSubShift .W64 .ADD (.gpr 6#5) (.gpr 1#5) (.gpr 3#5) .LSL 0,
   .addSubShift .W64 .ADD (.gpr 4#5) (.gpr 1#5) (.gpr 2#5) .LSL 0,
   .ldr .W64 .X64 false (.gpr 7#5) (.RegOffset (.gpr 1#5) (.gpr 3#5) .UXTX 0)]

/-! ## Execution -/

def pcK (k : Nat) : BitVec 64 := 0x100000#64 + BitVec.ofNat 64 (F + 4 * k)

theorem hookNone : ∀ k, k < 10 → hookName? prog (pcK k) = none ∧
    (prog.externAt? (pcK k)).isNone = true := by decide +kernel

theorem externNone (k : Nat) (hk : k < 10) : prog.externAt? (pcK k) = none :=
  Option.isNone_iff_eq_none.mp (hookNone k hk).2

/-- The unrelocated words of the first ten instructions. -/
def words : List (BitVec 32) :=
  [0xd503245f#32, 0x39403c02#32, 0x90000008#32, 0x91000108#32, 0x91003805#32, 0x927c0c43#32,
   0xd37c0c42#32, 0x8b030026#32, 0x8b020024#32, 0xf8636827#32]

theorem sl : Slice F words := by
  unfold Slice words F
  decide +kernel

/-- Fetch of the two relocated instructions (`ADRP`/`ADD` of `rem_4bit`). -/
theorem reloc_word (k : Nat) (hk : k = 2 ∨ k = 3) (i : Instr) (hi : ins[k]? = some i) :
    decode (opensslDebianAesGcmCtText.patchedWord pl0 (F + 4 * k)) = some i := by
  have hw : opensslDebianAesGcmCtText.wordAt (F + 4 * k) = words[k]'(by simp [words]; omega) :=
    wordAt_of_slice sl k (by simp [words]; omega)
  have r1 : pl0.relax (F + 4 * k) = false := by
    rcases hk with rfl | rfl <;> decide +kernel
  have r2 : pl0.relax (F + 4 * k - 4) = false := by
    rcases hk with rfl | rfl <;> decide +kernel
  unfold CodeBlock.patchedWord
  rw [hw]
  simp only [CodeBlock.relaxedAt, r1, r2, Bool.and_false, Bool.false_eq_true, if_false]
  rcases hk with rfl | rfl <;>
    simp only [ins, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hi <;>
    subst hi <;> decide +kernel

theorem fetch_at (v : BitVec 8) (k : Nat) (hk : k < 10) (i : Instr) (hi : ins[k]? = some i) :
    prog.fetchMem (mem v) (pcK k) = some i := by
  have hP : opensslDebianAesGcmCtLib.Placeable pl0 := AesGcmCtFw.placeable envOk
  by_cases h : k = 2 ∨ k = 3
  · have h' := AesGcmCtFw.fetch_word (pl := pl0) (ex := hooks0) (m := mem v) hP (codeLoaded v)
      (off := F + 4 * k) (by unfold F; omega) (by unfold F; omega)
    rw [reloc_word k h i hi] at h'
    exact h'
  · have hr : opensslDebianAesGcmCtText.relocAt? (F + 4 * k) = none := by
      have : ∀ j, j < 10 → ¬ (j = 2 ∨ j = 3) →
          opensslDebianAesGcmCtText.relocAt? (F + 4 * j) = none := by decide +kernel
      exact this k hk h
    have hd : ∀ j, j < 10 → ¬ (j = 2 ∨ j = 3) → words[j]?.bind decode = ins[j]? := by
      decide +kernel
    have hw : words[k]? = some (words[k]'(by simp [words]; omega)) :=
      List.getElem?_eq_getElem _
    have hd' := hd k hk h
    rw [hw, hi] at hd'
    exact fetch_slice (pl := pl0) (ex := hooks0) hP (codeLoaded v) sl k (F + 4 * k) hw
      ⟨rfl, by unfold F; omega, by unfold F; omega⟩ hr hd'

def R0 : BitVec 5 → BitVec 64 := regs0.regs
def R1 (v : BitVec 8) := upd R0 2#5 (v.zeroExtend 64)
def R2 (v : BitVec 8) := upd (R1 v) 8#5 (pageOf (pcK 2) + 0x12000#64)
def R3 (v : BitVec 8) := upd (R2 v) 8#5 (R2 v 8#5 + (0x200#12).zeroExtend 64)
def R4 (v : BitVec 8) := upd (R3 v) 5#5 (R3 v 0#5 + (0x00e#12).zeroExtend 64)
def R5 (v : BitVec 8) := upd (R4 v) 3#5 (R4 v 2#5 &&& 0xf0#64)
def R6 (v : BitVec 8) := upd (R5 v) 2#5 (evalBitfield .W64 .UBFM (R5 v 2#5) (R5 v 2#5) 60 3)
def R7 (v : BitVec 8) := upd (R6 v) 6#5 (R6 v 1#5 + R6 v 3#5)
def R8 (v : BitVec 8) := upd (R7 v) 4#5 (R7 v 1#5 + R7 v 2#5)

def RK (v : BitVec 8) : Nat → BitVec 5 → BitVec 64
  | 0 => R0 | 1 => R0 | 2 => R1 v | 3 => R2 v | 4 => R3 v | 5 => R4 v | 6 => R5 v
  | 7 => R6 v | 8 => R7 v | _ => R8 v

/-- The state after `k` instructions. -/
def S (v : BitVec 8) (k : Nat) : State :=
  mkS (entry v) (pcK k) (RK v k) spA (entry v).pstate (mem v) (entry v).vregs.regs

theorem S0 (v : BitVec 8) : S v 0 = entry v := by
  show mkS (entry v) (pcK 0) R0 spA (entry v).pstate (mem v) (entry v).vregs.regs = entry v
  have : pcK 0 = (entry v).pc := by
    show _ = prog.base + BitVec.ofNat 64 F
    rw [prog_base]; rfl
  rw [this]; rfl

theorem pc_next (k : Nat) : pcK k + 4#64 = pcK (k + 1) := by
  unfold pcK
  rw [show F + 4 * (k + 1) = F + 4 * k + 4 by omega, BitVec.ofNat_add (F + 4 * k) 4,
    BitVec.add_assoc]

theorem canRead_xi (v : BitVec 8) : (mem v).canRead (xiA + 0xf#64) 1 = true := by
  have h : permF (xiA + 0xf#64) = some Perm.rw := by decide +kernel
  have : (mem v).perm (xiA + 0xf#64) = some Perm.rw := by rw [perm_mem, h]; rfl
  simp [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree, this, Perm.rw, lazy_mem]

theorem read_xi (v : BitVec 8) : (mem v).read8 (xiA + 0xf#64) = v := by
  rw [read8_mem]
  have n0 : ¬ InRegion 0x100000#64 67272 (xiA + 0xf#64) := by decide +kernel
  have n1 : ¬ InRegion a0 48 (xiA + 0xf#64) := by decide +kernel
  have n2 : ¬ InRegion a1 25 (xiA + 0xf#64) := by decide +kernel
  have n3 : ¬ InRegion a2 128 (xiA + 0xf#64) := by decide +kernel
  have n4 : ¬ InRegion a3 96 (xiA + 0xf#64) := by decide +kernel
  have n5 : InRegion xiA 16 (xiA + 0xf#64) := by decide +kernel
  simp only [bytesF, if_neg n0, if_neg n1, if_neg n2, if_neg n3, if_neg n4, if_pos n5, fx]
  rfl

theorem step (v : BitVec 8) (k : Nat) (hk : k < 9) (i : Instr) (hi : ins[k]? = some i) :
    prog.evalInst i (S v k) = S v (k + 1) := by
  unfold Program.evalInst S
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8)
    with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [ins, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hi <;>
    subst hi
  · rw [ex_hint, pc_next]; rfl
  · have hr : (mem v).canRead (R0 0#5 + 0xf#64) 1 = true := canRead_xi v
    rw [show RK v 1 = R0 from rfl, ex_ldrb 2#5 0#5 (by decide) (by decide) _ hr, pc_next,
      show R0 0#5 = xiA from rfl, read_xi]
    rfl
  · rw [ex_adr _ _ _ _ _ _ _ _ true 8#5 (by decide), pc_next]; rfl
  · rw [ex_add_imm 8#5 8#5 (by decide) (by decide), pc_next]; rfl
  · rw [ex_add_imm 5#5 0#5 (by decide) (by decide), pc_next]; rfl
  · rw [ex_and_imm 3#5 2#5 (by decide) (by decide), pc_next]; rfl
  · rw [ex_bitfield _ 2#5 2#5 (by decide) (by decide), pc_next]; rfl
  · rw [ex_add_shift0 6#5 1#5 3#5 (by decide) (by decide) (by decide), pc_next]; rfl
  · rw [ex_add_shift0 4#5 1#5 2#5 (by decide) (by decide) (by decide), pc_next]; rfl

theorem get_ins (k : Nat) (hk : k < 10) : ∃ i, ins[k]? = some i :=
  ⟨ins[k]'(by simpa [ins] using hk), List.getElem?_eq_getElem _⟩

/-- The observation of step `k`. -/
def O (ar : String → Nat) (v : BitVec 8) (k : Nat) : Obs := stepObs prog ar (S v k)

theorem running (v : BitVec 8) (k : Nat) : (S v k).status = .Running := rfl

theorem not_stop (v : BitVec 8) (k : Nat) (hk : k < 10) :
    ¬ SubroutineStop (entry v) (S v k) := by
  intro h
  rcases h with h | h | ⟨c, h⟩ | h
  · have e : (S v k).pc = (entry v).readReg64 .lr := h.1
    have e' : pcK k = lrA := e
    have : ∀ j, j < 10 → pcK j ≠ lrA := by decide +kernel
    exact this k hk e'
  · rw [running] at h; cases h
  · rw [running] at h; cases h
  · rw [running] at h; cases h

theorem go (ar : String → Nat) (v : BitVec 8) (k : Nat) (hk : k < 9) (t : List Obs) (f : State)
    (h : ObsUntil prog ar (SubroutineStop (entry v)) (S v (k + 1)) t f) :
    ObsUntil prog ar (SubroutineStop (entry v)) (S v k) (O ar v k :: t) f := by
  obtain ⟨i, hi⟩ := get_ins k (by omega)
  refine ObsUntil.step (not_stop v k (by omega))
    (Step.exec (inst := i) (running v k) (fetch_at v k (by omega) i hi)) ?_
  rw [step v k hk i hi]; exact h

theorem back (ar : String → Nat) (v : BitVec 8) (k : Nat) (hk : k < 9)
    (stop : State → Prop) (o : Obs) (t : List Obs) (f : State)
    (h : ObsUntil prog ar stop (S v k) (o :: t) f) :
    o = O ar v k ∧ ObsUntil prog ar stop (S v (k + 1)) t f := by
  obtain ⟨i, hi⟩ := get_ins k (by omega)
  have hf : prog.fetchMem (S v k).mem (S v k).pc = some i := fetch_at v k (by omega) i hi
  have he : prog.externAt? (S v k).pc = none := externNone k (by omega)
  cases h with
  | step _ hs hr =>
    refine ⟨rfl, ?_⟩
    cases hs with
    | exec _ h2 =>
      rw [hf] at h2; cases h2
      rwa [step v k hk i hi] at hr
    | halt_unmapped _ h2 _ => rw [hf] at h2; cases h2
    | externHook _ h2 _ _ => rw [he] at h2; cases h2
    | extern_fault _ h2 _ => rw [he] at h2; cases h2

theorem stepObs_instr (p : Program) (ar : String → Nat) (s : State) (i : Instr)
    (hn : hookName? p s.pc = none) (hf : p.fetchMem s.mem s.pc = some i) :
    stepObs p ar s = (s.pc, leakedValues i s) := by
  simp only [stepObs, hn, hf]

theorem leaked_ldr (s : State) :
    leakedValues (.ldr .W64 .X64 false (.gpr 7#5) (.RegOffset (.gpr 1#5) (.gpr 3#5) .UXTX 0)) s =
      [s.readReg64 (.gpr 1#5) + s.readReg64 (.gpr 3#5)] := by
  simp [leakedValues, evalAddrMode, extendVal]

theorem reg1 (v : BitVec 8) : (S v 9).readReg64 (.gpr 1#5) = htA := by
  rw [S, mkS_readGpr]
  rfl

theorem reg3 (v : BitVec 8) :
    (S v 9).readReg64 (.gpr 3#5) = v.zeroExtend 64 &&& 0xf0#64 := by
  rw [S, mkS_readGpr]
  show R8 v 3#5 = _
  simp [R8, R7, R6, R5, R4, R3, R2, R1, upd]

theorem obs9 (ar : String → Nat) (v : BitVec 8) :
    O ar v 9 = (pcK 9, [htA + (v.zeroExtend 64 &&& 0xf0#64)]) := by
  have hf : prog.fetchMem (S v 9).mem (S v 9).pc =
      some (.ldr .W64 .X64 false (.gpr 7#5) (.RegOffset (.gpr 1#5) (.gpr 3#5) .UXTX 0)) :=
    fetch_at v 9 (by omega) _ rfl
  have hn : hookName? prog (S v 9).pc = none := (hookNone 9 (by omega)).1
  have h := stepObs_instr prog ar (S v 9) _ hn hf
  rw [leaked_ldr, reg1, reg3] at h
  exact h

theorem head_obs {ar : String → Nat} {stop : State → Prop} {s f : State} {o : Obs}
    {t : List Obs} (h : ObsUntil prog ar stop s (o :: t) f) : o = stepObs prog ar s := by
  cases h; rfl

theorem differ (ar : String → Nat) : O ar 0x00#8 9 ≠ O ar 0x10#8 9 := by
  rw [obs9, obs9]
  intro h
  have h := (Prod.mk.inj h).2
  revert h
  decide

theorem last (ar : String → Nat) (v : BitVec 8) :
    ∃ f, ObsUntil prog ar (SubroutineStop (entry v)) (S v 9) [O ar v 9] f := by
  obtain ⟨i, hi⟩ := get_ins 9 (by omega)
  exact ⟨_, ObsUntil.step (not_stop v 9 (by omega))
    (Step.exec (inst := i) (running v 9) (fetch_at v 9 (by omega) i hi)) (ObsUntil.refl _)⟩

theorem O_def (ar : String → Nat) (v : BitVec 8) (k : Nat) : O ar v k = stepObs prog ar (S v k) :=
  rfl

attribute [irreducible] O S

end AesGcmCtGm4
end

set_option maxRecDepth 100000 in
open AesGcmCtGm4 AesGcmCtFw Arm64 Arm64.Obj AesGcmDebianCt AesGcmDebianCtNonvac Leakage in
theorem solution :
    ¬ AesGcmDebianCt.ctInternalOk "gcm_gmult_4bit [libcrypto_lib_gcm128]"
      (fun (_ : Arm64.Obj.Placement) (g : Bool × List (BitVec 8) × List (BitVec 8)) (s0 : Arm64.State) =>
        match g with
        | (ro, xi, ht) =>
          ⌜xi.length = 16 ∧ ht.length = 256⌝ ∗ (s0.readReg64 .x0 ↦ₛ xi) ∗
            AesGcmDebian.bytesIn ro (s0.readReg64 .x1) ht)
      AesGcmDebianCt.roPub := by
  rintro ⟨_, h⟩
  have hct := h pl0 hooks0 envOk
  have aapcs : ∀ v, AapcsEntry (entry v)
      (opensslDebianAesGcmCtLib.fnAddr pl0 "gcm_gmult_4bit [libcrypto_lib_gcm128]") := by
    intro v
    refine ⟨?_, rfl, by
      change ((spA &&& 0xf#64) == 0#64) = true
      decide⟩
    have hl : lookup "gcm_gmult_4bit [libcrypto_lib_gcm128]"
        opensslDebianAesGcmCtText.symbols = some F := by decide +kernel
    rw [fnAddr_of hl]
    show prog.base + BitVec.ofNat 64 F = _
    rw [AesGcmCtGm4.prog_base]; rfl
  have sat : ∀ v, (entry v).mem ⊨
      (((⌜(xi v).length = 16 ∧ ht.length = 256⌝ ∗ ((entry v).readReg64 .x0 ↦ₛ xi v) ∗
          AesGcmDebian.bytesIn false ((entry v).readReg64 .x1) ht) ∗
        opensslDebianAesGcmCtLib.dataInit pl0) ∗ emp) := by
    intro v
    have e0 : (entry v).readReg64 .x0 = xiA := rfl
    have e1 : (entry v).readReg64 .x1 = htA := rfl
    rw [e0, e1]
    have dXH : (hx v).Disjoint hh :=
      disj_reg (phys_fHeap _ _ _) (phys_fHeap _ _ _) (inX v) inH (by decide) (by decide)
        (by decide)
    have dPD : (preHeap v).Disjoint dataHeap :=
      disj_reg (phys_pre v) phys_data (inPre v) inData (by decide) (by decide) (by decide)
    have dE : ∀ g : Heap, Phys g → Heap.empty.Disjoint g := fun g p =>
      disj phys_empty p (fun _ => Or.inl rfl)
    have pa : Phys (allHeap v) := phys_union (phys_pre v) phys_data
    have dA : (allHeap v).Disjoint Heap.empty :=
      disj pa phys_empty (fun _ => Or.inr rfl)
    have uA : allHeap v = (allHeap v).union Heap.empty := by
      refine Heap.ext ?_ ?_ ?_ ?_
      · funext x
        show _ = (match (allHeap v).phys x with | some b => some b | none => none)
        cases (allHeap v).phys x <;> rfl
      · funext γ k; simp [Heap.union, Heap.empty, pa.1]
      · funext γ k; simp [Heap.union, Heap.empty, pa.2.1]
      · funext x; simp [Heap.union, Heap.empty]
    refine ⟨allHeap v, ⟨allHeap v, Heap.empty, dA, uA, ?_, rfl⟩, matches_all v⟩
    refine ⟨preHeap v, dataHeap, dPD, rfl, ?_, dataHolds⟩
    refine ⟨Heap.empty, preHeap v, dE _ (phys_pre v), rfl, ⟨rfl, xi_len v, ht_len⟩, ?_⟩
    exact ⟨hx v, hh, dXH, rfl, holdsX v, holdsH⟩
  have eq := hct (false, xi 0x00#8, ht) (false, xi 0x10#8, ht) emp emp (entry 0x00#8)
    (entry 0x10#8) (aapcs _) (aapcs _) (codeLoaded _) (codeLoaded _) (sat _) (sat _) rfl rfl
  have inc := eq.1
  generalize arity = ar at inc
  obtain ⟨f1, hl⟩ := last ar 0x00#8
  have run1 : ObsUntil prog ar (SubroutineStop (entry 0x00#8)) (S 0x00#8 0)
      [O ar 0x00#8 0, O ar 0x00#8 1, O ar 0x00#8 2, O ar 0x00#8 3, O ar 0x00#8 4,
       O ar 0x00#8 5, O ar 0x00#8 6, O ar 0x00#8 7, O ar 0x00#8 8, O ar 0x00#8 9] f1 := by
    exact go ar _ 0 (by omega) _ _ (go ar _ 1 (by omega) _ _ (go ar _ 2 (by omega) _ _
      (go ar _ 3 (by omega) _ _ (go ar _ 4 (by omega) _ _ (go ar _ 5 (by omega) _ _
      (go ar _ 6 (by omega) _ _ (go ar _ 7 (by omega) _ _ (go ar _ 8 (by omega) _ _ hl))))))))
  rw [S0] at run1
  obtain ⟨f2, run2, _⟩ := inc _ _ run1
  rw [← S0 0x10#8] at run2
  have h0 := (back ar _ 0 (by omega) _ _ _ _ run2).2
  have h1 := (back ar _ 1 (by omega) _ _ _ _ h0).2
  have h2 := (back ar _ 2 (by omega) _ _ _ _ h1).2
  have h3 := (back ar _ 3 (by omega) _ _ _ _ h2).2
  have h4 := (back ar _ 4 (by omega) _ _ _ _ h3).2
  have h5 := (back ar _ 5 (by omega) _ _ _ _ h4).2
  have h6 := (back ar _ 6 (by omega) _ _ _ _ h5).2
  have h7 := (back ar _ 7 (by omega) _ _ _ _ h6).2
  have h8 := (back ar _ 8 (by omega) _ _ _ _ h7).2
  have h9 : O ar 0x00#8 9 = stepObs prog ar (S 0x10#8 9) := head_obs h8
  exact differ ar (h9.trans (O_def ar _ 9).symm)
