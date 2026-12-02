-- Prove2me | solution 1 for AesGcmDebianAll.startupOk
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T05:32:45.814254+00:00
-- url     : https://prove2.me/submissions/7feb8b1d-a257-42ba-a52b-e4817c2978a9

import Definitions.hex_43.hex_6e.Def_AesGcmDebianAll_Cpu
import Definitions.hex_6f.hex_9e.Def_AesGcmDebianAll_Math
import Definitions.hex_20.hex_68.Def_AesGcmDebianAll_PlacedObj
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Mathlib.Tactic.IntervalCases
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Mathlib.Data.List.Induction
import Definitions.hex_63.hex_11.Def_Arm64V2_Isa
import Theorems.hex_02.hex_22.Thm_UserSpace_range_of_owns
import Theorems.hex_2c.hex_75.Thm_AesGcmDebianAll_publicOk_armv8_cpuid_probe

section
section
/-! # Separation-logic heap algebra

Ported from google-deepmind/code-verification @ 8c8d371f (Apache-2.0),
`arm64-semantics/ProofLib/CoreLemmas.lean` and `ProofLib/SepLogic/Model.lean`: the plain lemmas
about `Heap.Disjoint`, `Heap.union`, `Heap.Matches` and `sepConj`, with ProofLib's custom simp
attributes removed. -/

set_option autoImplicit false

namespace Arm64

namespace SepProp
theorem satisfies_iff {P : SepProp} {m : Memory} :
    (m ⊨ P) ↔ ∃ h : Heap, P.holds h ∧ h.Matches m := Iff.rfl
theorem entails_iff {P Q : SepProp} : (P ⊢ Q) ↔ ∀ h : Heap, P.holds h → Q.holds h := Iff.rfl
theorem holds_emp_iff {h : Heap} : (emp : SepProp).holds h ↔ h = Heap.empty := Iff.rfl
theorem holds_sepConj_iff {P Q : SepProp} {h : Heap} :
    (P ∗ Q).holds h ↔
      ∃ h₁ h₂ : Heap, h₁.Disjoint h₂ ∧ h = h₁.union h₂ ∧ P.holds h₁ ∧ Q.holds h₂ := Iff.rfl
theorem holds_sepExists_iff {α : Sort _} {P : α → SepProp} {h : Heap} :
    (sepExists P).holds h ↔ ∃ x, (P x).holds h := Iff.rfl
end SepProp

theorem holds_pointsTo8_iff {a : BitVec 64} {v : BitVec 8} {h : Heap} :
    (pointsTo8 a v).holds h ↔ h = Heap.singleton a v := Iff.rfl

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

theorem GhostValid.of_union_left {h₁ h₂ : Heap} (hv : (h₁.union h₂).GhostValid) :
    h₁.GhostValid := by
  rcases hv with ⟨b, hb⟩
  refine ⟨b, fun γ hγ k => ?_⟩
  have ⟨hau, hfu⟩ := hb γ hγ k
  dsimp [Heap.union] at hau hfu
  constructor
  · cases h : h₁.auth γ k with
    | none => rfl
    | some _ => rw [h] at hau; contradiction
  · cases h : h₁.frag γ k with
    | none => rfl
    | some _ => rw [h] at hfu; contradiction

theorem Matches.of_union_left {h₁ h₂ : Heap} {m : Memory}
    (hm : (h₁.union h₂).Matches m) :
    h₁.Matches m :=
  ⟨fun a c h1 => hm.1 a c (by dsimp [Heap.union]; rw [h1]),
    GhostValid.of_union_left hm.2.1,
    fun a h1 => hm.2.2 a (by dsimp [Heap.union]; rw [h1, Bool.true_or])⟩

end Heap

theorem Entails.refl (P : SepProp) : P ⊢ P := SepProp.entails_iff.mpr fun _ h => h

theorem Entails.trans {P Q R : SepProp} (h1 : P ⊢ Q) (h2 : Q ⊢ R) : P ⊢ R :=
  SepProp.entails_iff.mpr fun h hp => SepProp.entails_iff.mp h2 h (SepProp.entails_iff.mp h1 h hp)

theorem Satisfies.mono {P Q : SepProp} (h : P ⊢ Q) {m : Memory} (hm : m ⊨ P) : m ⊨ Q := by
  rcases SepProp.satisfies_iff.mp hm with ⟨hp, hP, hM⟩
  exact SepProp.satisfies_iff.mpr ⟨hp, SepProp.entails_iff.mp h hp hP, hM⟩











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

theorem Entails.of_eq {P Q : SepProp} (heq : P = Q := by ac_rfl) : P ⊢ Q :=
  heq ▸ Entails.refl P

theorem Satisfies.of_eq {P Q : SepProp} {m : Memory}
    (h : m ⊨ P) (heq : P = Q := by ac_rfl) : m ⊨ Q :=
  heq ▸ h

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
end

section
section
/-! # Byte-slice ownership: reads, writes, splits

Plain-Lean replacements for the parts of DeepMind's ProofLib (google-deepmind/code-verification
@ 8c8d371f, Apache-2.0, `ProofLib/SepLogic/Bytes.lean`) that the x25519 ladder proofs use:
`a ↦ₛ bs` owns `bs` at `a`; a store to an owned byte updates the list; `pointsTo64` and `memRegion`
are byte slices. -/

set_option autoImplicit false

namespace Arm64

theorem pointsToBytes_cons (a : BitVec 64) (b : BitVec 8) (bs : List (BitVec 8)) :
    (a ↦ₛ (b :: bs)) = (a ↦₈ b) ∗ ((a + 1#64) ↦ₛ bs) := rfl
theorem pointsToBytes_nil (a : BitVec 64) : (a ↦ₛ ([] : List (BitVec 8))) = emp := rfl

namespace Heap

/-- `h` with the cell at `x` replaced by `c`. -/
def upd (h : Heap) (x : BitVec 64) (c : HeapCell) : Heap :=
  { h with phys := fun y => if y = x then some c else h.phys y }

theorem upd_union_left (h₁ h₂ : Heap) (x : BitVec 64) (c : HeapCell) :
    (h₁.union h₂).upd x c = (h₁.upd x c).union h₂ := by
  apply Heap.ext
  · funext y; by_cases hy : y = x <;> simp [upd, union, hy]
  · rfl
  · rfl
  · rfl

theorem upd_union_right (h₁ h₂ : Heap) (x : BitVec 64) (c : HeapCell) (hx : h₁.phys x = none) :
    (h₁.union h₂).upd x c = h₁.union (h₂.upd x c) := by
  apply Heap.ext
  · funext y; by_cases hy : y = x
    · subst hy; simp [upd, union, hx]
    · simp [upd, union, hy]
  · rfl
  · rfl
  · rfl

theorem Disjoint.upd_left {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) {x : BitVec 64} (c : HeapCell)
    (hx : h₂.phys x = none) : (h₁.upd x c).Disjoint h₂ := by
  refine ⟨fun y => ?_, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2⟩
  by_cases hy : y = x
  · subst hy; exact Or.inr (Or.inl hx)
  · simp only [upd, hy, if_false]; exact hd.1 y

theorem Disjoint.upd_right {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) {x : BitVec 64} (c : HeapCell)
    (hx : h₁.phys x = none) : h₁.Disjoint (h₂.upd x c) :=
  (hd.symm.upd_left c hx).symm

theorem rw_phys_right_none {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) {x : BitVec 64} {b : BitVec 8}
    (hx : h₁.phys x = some (.rw b)) : h₂.phys x = none := by
  rcases hd.1 x with h | h | ⟨b', h1, _⟩
  · rw [hx] at h; cases h
  · exact h
  · rw [hx] at h1; cases h1

theorem rw_phys_left_none {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) {x : BitVec 64} {b : BitVec 8}
    (hx : h₂.phys x = some (.rw b)) : h₁.phys x = none :=
  rw_phys_right_none hd.symm hx

end Heap

/-! ## Memory facts about `write8` -/

namespace Memory

theorem read8_write8_same' (m : Memory) (x : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).read8 x = v := by
  simp [write8, read8]

theorem read8_write8_ne' (m : Memory) {x y : BitVec 64} (v : BitVec 8) (h : y ≠ x) :
    (m.write8 x v).read8 y = m.read8 y := by
  simp [write8, read8, h]

theorem perm_write8' (m : Memory) (x y : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).perm y = m.perm y := by
  by_cases h : y = x
  · subst h; simp only [write8, perm, rawPerm, if_true]
    cases hc : m.cells y with
    | none => rfl
    | some c => obtain ⟨p, b⟩ := c; cases p <;> rfl
  · simp [write8, perm, h]

theorem isAnon_write8' (m : Memory) (x y : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).isAnon y = m.isAnon y := by
  by_cases h : y = x
  · subst h; simp only [write8, isAnon, rawPerm, if_true]
    cases hc : m.cells y with
    | none => rfl
    | some c => obtain ⟨p, b⟩ := c; cases p <;> rfl
  · simp [write8, isAnon, h]

theorem isLazyFree_write8_same' (m : Memory) (x : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).isLazyFree x = false := by
  simp only [write8, isLazyFree, rawPerm, if_true]
  cases hc : m.cells x with
  | none => rfl
  | some c => obtain ⟨p, b⟩ := c; cases p <;> rfl

theorem isLazyFree_write8_ne' (m : Memory) {x y : BitVec 64} (v : BitVec 8) (h : y ≠ x) :
    (m.write8 x v).isLazyFree y = m.isLazyFree y := by
  simp [write8, isLazyFree, h]

end Memory

namespace Heap

theorem Matches.upd_write {h : Heap} {m : Memory} (hm : h.Matches m) {x : BitVec 64} {b : BitVec 8}
    (hx : h.phys x = some (.rw b)) (v : BitVec 8) :
    (h.upd x (.rw v)).Matches (m.write8 x v) := by
  refine ⟨fun y c hy => ?_, hm.2.1, fun y hy => ?_⟩
  · by_cases hyx : y = x
    · subst hyx
      simp only [upd, if_true, Option.some.injEq] at hy
      subst hy
      have h0 := hm.1 y _ hx
      simp only at h0
      refine ⟨Memory.read8_write8_same' _ _ _, ?_, Memory.isLazyFree_write8_same' _ _ _⟩
      rw [Memory.perm_write8']; exact h0.2.1
    · simp only [upd, hyx, if_false] at hy
      have h0 := hm.1 y c hy
      rw [Memory.read8_write8_ne' _ _ hyx, Memory.perm_write8', Memory.isLazyFree_write8_ne' _ _ hyx]
      exact h0
  · have h0 := hm.2.2 y hy
    rw [Memory.perm_write8', Memory.isAnon_write8']; exact h0

end Heap

/-! ## Byte slices as heaps -/

theorem bytes_phys : ∀ {a : BitVec 64} {bs : List (BitVec 8)} {h : Heap},
    (a ↦ₛ bs).holds h → ∀ (j : Nat) (hj : j < bs.length),
      h.phys (a + BitVec.ofNat 64 j) = some (.rw bs[j])
  | _, [], _, _, j, hj => by simp at hj
  | a, b :: bs, h, hh, j, hj => by
    obtain ⟨h1, h2, hd, rfl, h1e, h2h⟩ := SepProp.holds_sepConj_iff.mp hh
    rw [holds_pointsTo8_iff] at h1e; subst h1e
    cases j with
    | zero => simp [Heap.union, Heap.singleton]
    | succ j =>
      have ih := bytes_phys h2h j (by simp at hj; omega)
      have ha : a + BitVec.ofNat 64 (j + 1) = a + 1#64 + BitVec.ofNat 64 j := by
        rw [BitVec.add_assoc]; congr 1; bv_omega
      have hne : a + 1#64 + BitVec.ofNat 64 j ≠ a := by
        intro he
        have := Heap.rw_phys_left_none hd ih
        rw [he] at this; simp [Heap.singleton] at this
      rw [ha]
      simp only [Heap.union, Heap.singleton, hne, if_false, ih, List.getElem_cons_succ]

theorem bytes_upd : ∀ {a : BitVec 64} {bs : List (BitVec 8)} {h : Heap},
    (a ↦ₛ bs).holds h → ∀ (j : Nat) (hj : j < bs.length) (v : BitVec 8),
      (a ↦ₛ bs.set j v).holds (h.upd (a + BitVec.ofNat 64 j) (.rw v))
  | _, [], _, _, j, hj, _ => by simp at hj
  | a, b :: bs, h, hh, j, hj, v => by
    obtain ⟨h1, h2, hd, rfl, h1e, h2h⟩ := SepProp.holds_sepConj_iff.mp hh
    rw [holds_pointsTo8_iff] at h1e; subst h1e
    have h2a : h2.phys a = none :=
      Heap.rw_phys_right_none hd (b := b) (by simp [Heap.singleton])
    cases j with
    | zero =>
      simp only [List.set_cons_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
      rw [Heap.upd_union_left]
      refine SepProp.holds_sepConj_iff.mpr ⟨Heap.singleton a v, h2, ?_, ?_, rfl, h2h⟩
      · exact Heap.Disjoint.of_phys_left rfl rfl (fun y => by
          by_cases hy : y = a
          · subst hy; exact Or.inr (Or.inl h2a)
          · exact Or.inl (by simp [Heap.singleton, hy])) rfl
      · apply Heap.ext
        · funext y; by_cases hy : y = a <;> simp [Heap.upd, Heap.union, Heap.singleton, hy]
        · rfl
        · rfl
        · rfl
    | succ j =>
      have hj' : j < bs.length := by simp at hj; omega
      have ih := bytes_upd h2h j hj' v
      have ha : a + BitVec.ofNat 64 (j + 1) = a + 1#64 + BitVec.ofNat 64 j := by
        rw [BitVec.add_assoc]; congr 1; bv_omega
      have hph := bytes_phys h2h j hj'
      have hne : a + 1#64 + BitVec.ofNat 64 j ≠ a := by
        intro he; rw [he] at hph; rw [h2a] at hph; cases hph
      have h1x : (Heap.singleton a b).phys (a + 1#64 + BitVec.ofNat 64 j) = none := by
        simp [Heap.singleton, hne]
      rw [ha, Heap.upd_union_right _ _ _ _ h1x, List.set_cons_succ]
      exact SepProp.holds_sepConj_iff.mpr ⟨_, _, hd.upd_right _ h1x, rfl, rfl, ih⟩

/-! ## Satisfaction-level reads and writes -/

theorem sat_bytes_read {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) (j : Nat) (hj : j < bs.length) :
    m.read8 (a + BitVec.ofNat 64 j) = bs[j] ∧ m.perm (a + BitVec.ofNat 64 j) = some Perm.rw ∧
      m.isLazyFree (a + BitVec.ofNat 64 j) = false := by
  obtain ⟨h, hh, hm⟩ := SepProp.satisfies_iff.mp hs
  obtain ⟨h1, h2, hd, rfl, h1h, _⟩ := SepProp.holds_sepConj_iff.mp hh
  have hp := bytes_phys h1h j hj
  have := (Heap.Matches.of_union_left hm).1 _ _ hp
  exact this

theorem sat_bytes_write {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) (j : Nat) (hj : j < bs.length) (v : BitVec 8) :
    (m.write8 (a + BitVec.ofNat 64 j) v) ⊨ (a ↦ₛ bs.set j v) ∗ F := by
  obtain ⟨h, hh, hm⟩ := SepProp.satisfies_iff.mp hs
  obtain ⟨h1, h2, hd, rfl, h1h, h2h⟩ := SepProp.holds_sepConj_iff.mp hh
  have hp := bytes_phys h1h j hj
  refine SepProp.satisfies_iff.mpr ⟨(h1.upd (a + BitVec.ofNat 64 j) (.rw v)).union h2, ?_, ?_⟩
  · exact SepProp.holds_sepConj_iff.mpr ⟨_, _, hd.upd_left _ (Heap.rw_phys_right_none hd hp), rfl,
      bytes_upd h1h j hj v, h2h⟩
  · rw [← Heap.upd_union_left]
    exact hm.upd_write (b := bs[j]) (by simp [Heap.union, hp]) v

/-! ## Splitting byte slices -/

theorem pointsToBytes_append (a : BitVec 64) (xs ys : List (BitVec 8)) :
    (a ↦ₛ (xs ++ ys)) = (a ↦ₛ xs) ∗ ((a + BitVec.ofNat 64 xs.length) ↦ₛ ys) := by
  induction xs generalizing a with
  | nil => simp [pointsToBytes_nil]
  | cons x xs ih =>
    rw [List.cons_append, pointsToBytes_cons, pointsToBytes_cons, ih, sepConj_assoc]
    have e : a + 1#64 + BitVec.ofNat 64 xs.length = a + BitVec.ofNat 64 (x :: xs).length := by
      simp only [List.length_cons]; rw [BitVec.add_assoc]; congr 1; bv_omega
    rw [e]

theorem pointsToBytes_split (a : BitVec 64) (bs : List (BitVec 8)) (n : Nat) (hn : n ≤ bs.length) :
    (a ↦ₛ bs) = (a ↦ₛ bs.take n) ∗ ((a + BitVec.ofNat 64 n) ↦ₛ bs.drop n) := by
  have h := pointsToBytes_append a (bs.take n) (bs.drop n)
  rw [List.take_append_drop, List.length_take_of_le hn] at h
  exact h

/-- Unpack a 64-bit word into its 8 little-endian bytes. -/
def unpack64 (v : BitVec 64) : List (BitVec 8) :=
  [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8,
   v.extractLsb' 32 8, v.extractLsb' 40 8, v.extractLsb' 48 8, v.extractLsb' 56 8]

@[simp] theorem unpack64_length (v : BitVec 64) : (unpack64 v).length = 8 := rfl

theorem pointsTo64_eq_bytes (a : BitVec 64) (v : BitVec 64) :
    (a ↦₆₄ v) = (a ↦ₛ unpack64 v) := by
  simp only [pointsTo64, unpack64, pointsToBytes_cons, pointsToBytes_nil, sepConj_emp,
    BitVec.add_zero]
  have h2 : a + 1#64 + 1#64 = a + 2#64 := by bv_omega
  have h3 : a + 2#64 + 1#64 = a + 3#64 := by bv_omega
  have h4 : a + 3#64 + 1#64 = a + 4#64 := by bv_omega
  have h5 : a + 4#64 + 1#64 = a + 5#64 := by bv_omega
  have h6 : a + 5#64 + 1#64 = a + 6#64 := by bv_omega
  have h7 : a + 6#64 + 1#64 = a + 7#64 := by bv_omega
  rw [h2, h3, h4, h5, h6, h7]

end Arm64

end
end

section
section
/-! # Regions, existentials and pure facts

`memRegion a n` (a stack frame) is a byte slice of length `n` with unknown contents; pure
assertions and separating existentials move in and out of `⊨`. -/

set_option autoImplicit false

namespace Arm64

theorem sepConj_mono {P P' Q Q' : SepProp} (h1 : P ⊢ P') (h2 : Q ⊢ Q') : (P ∗ Q) ⊢ (P' ∗ Q') := by
  intro h hh
  obtain ⟨h₁, h₂, hd, rfl, hp, hq⟩ := SepProp.holds_sepConj_iff.mp hh
  exact SepProp.holds_sepConj_iff.mpr ⟨h₁, h₂, hd, rfl, h1 _ hp, h2 _ hq⟩

theorem sat_sep_mono {m : Memory} {P P' Q : SepProp} (hs : m ⊨ P ∗ Q) (h1 : P ⊢ P') :
    m ⊨ P' ∗ Q :=
  Satisfies.mono (sepConj_mono h1 (Entails.refl Q)) hs

theorem pure_sepConj_holds {φ : Prop} {P : SepProp} {h : Heap} :
    (⌜φ⌝ ∗ P).holds h ↔ φ ∧ P.holds h := by
  constructor
  · intro hh
    obtain ⟨h₁, h₂, _, rfl, ⟨rfl, hφ⟩, hp⟩ := SepProp.holds_sepConj_iff.mp hh
    exact ⟨hφ, by rw [Heap.union_empty_left]; exact hp⟩
  · rintro ⟨hφ, hp⟩
    exact SepProp.holds_sepConj_iff.mpr ⟨Heap.empty, h, Heap.disjoint_empty_left h,
      (Heap.union_empty_left h).symm, ⟨rfl, hφ⟩, hp⟩

theorem sat_pure_sep {m : Memory} {φ : Prop} {P : SepProp} : (m ⊨ ⌜φ⌝ ∗ P) ↔ φ ∧ (m ⊨ P) := by
  constructor
  · intro hs
    obtain ⟨h, hh, hm⟩ := SepProp.satisfies_iff.mp hs
    have := pure_sepConj_holds.mp hh
    exact ⟨this.1, SepProp.satisfies_iff.mpr ⟨h, this.2, hm⟩⟩
  · rintro ⟨hφ, hs⟩
    obtain ⟨h, hh, hm⟩ := SepProp.satisfies_iff.mp hs
    exact SepProp.satisfies_iff.mpr ⟨h, pure_sepConj_holds.mpr ⟨hφ, hh⟩, hm⟩

theorem sepExists_sepConj {α : Sort _} (P : α → SepProp) (Q : SepProp) :
    ((∃∗ x, P x) ∗ Q) = ∃∗ x, (P x ∗ Q) := by
  ext h
  simp only [SepProp.holds_sepConj_iff, SepProp.holds_sepExists_iff]
  constructor
  · rintro ⟨h₁, h₂, hd, rfl, ⟨x, hp⟩, hq⟩; exact ⟨x, h₁, h₂, hd, rfl, hp, hq⟩
  · rintro ⟨x, h₁, h₂, hd, rfl, hp, hq⟩; exact ⟨h₁, h₂, hd, rfl, ⟨x, hp⟩, hq⟩

theorem sat_sepExists {m : Memory} {α : Sort _} {P : α → SepProp} :
    (m ⊨ ∃∗ x, P x) ↔ ∃ x, m ⊨ P x := by
  constructor
  · intro hs
    obtain ⟨h, ⟨x, hp⟩, hm⟩ := SepProp.satisfies_iff.mp hs
    exact ⟨x, SepProp.satisfies_iff.mpr ⟨h, hp, hm⟩⟩
  · rintro ⟨x, hs⟩
    obtain ⟨h, hp, hm⟩ := SepProp.satisfies_iff.mp hs
    exact SepProp.satisfies_iff.mpr ⟨h, ⟨x, hp⟩, hm⟩

theorem regionHeap_phys (base : BitVec 64) (len : Nat) (m : Memory) (y : BitVec 64) :
    (regionHeap base len m).phys y =
      if (y - base).toNat < len then some (.rw (m.read8 y)) else none := by
  unfold regionHeap InRegion; exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

/-! ## Byte-slice heaps carry no ghost state and nothing outside the slice -/

theorem bytes_shape : ∀ {a : BitVec 64} {bs : List (BitVec 8)} {h : Heap},
    (a ↦ₛ bs).holds h →
      h.auth = (fun _ _ => none) ∧ h.frag = (fun _ _ => none) ∧ h.mapped = (fun _ => false) ∧
      ∀ y, bs.length ≤ (y - a).toNat → h.phys y = none
  | a, [], h, hh => by
    rw [pointsToBytes_nil, SepProp.holds_emp_iff] at hh; subst hh
    exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
  | a, b :: bs, h, hh => by
    obtain ⟨h1, h2, _, rfl, h1e, h2h⟩ := SepProp.holds_sepConj_iff.mp hh
    rw [holds_pointsTo8_iff] at h1e; subst h1e
    obtain ⟨ha, hf, hm, hp⟩ := bytes_shape h2h
    refine ⟨?_, ?_, ?_, fun y hy => ?_⟩
    · funext γ k; simp [Heap.union, Heap.singleton, ha]
    · funext γ k; simp [Heap.union, Heap.singleton, hf]
    · funext y; simp [Heap.union, Heap.singleton, hm]
    · have hya : y ≠ a := by
        intro he; subst he; simp at hy
      have : bs.length ≤ (y - (a + 1#64)).toNat := by
        simp only [List.length_cons] at hy; bv_omega
      simp [Heap.union, Heap.singleton, hya, hp y this]

theorem bytes_entails_memRegion (a : BitVec 64) (bs : List (BitVec 8)) :
    (a ↦ₛ bs) ⊢ memRegion a bs.length := by
  intro h hh
  obtain ⟨ha, hf, hm, hp⟩ := bytes_shape hh
  refine ⟨Memory.ofFn (fun y => bs.getD (y - a).toNat 0), ?_⟩
  show h = regionHeap a bs.length _
  apply Heap.ext
  · funext y
    rw [regionHeap_phys]
    split
    · rename_i hy
      have := bytes_phys hh (y - a).toNat hy
      rw [show a + BitVec.ofNat 64 (y - a).toNat = y by bv_omega] at this
      rw [this]
      simp only [Memory.read8, Memory.ofFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hy,
        Option.getD_some]
    · rename_i hy; exact hp y (by omega)
  · exact ha
  · exact hf
  · exact hm

theorem regionHeap_holds_bytes : ∀ (n : Nat) (a : BitVec 64) (m : Memory), n < 2 ^ 64 →
    (a ↦ₛ m.readBytes a n).holds (regionHeap a n m)
  | 0, a, m, _ => by
    show _ = _
    apply Heap.ext
    · funext y; simp [regionHeap, InRegion, Heap.empty]
    · rfl
    · rfl
    · rfl
  | n + 1, a, m, hn => by
    have ih := regionHeap_holds_bytes n (a + 1#64) m (by omega)
    refine SepProp.holds_sepConj_iff.mpr ⟨Heap.singleton a (m.read8 a), regionHeap (a + 1#64) n m,
      ?_, ?_, rfl, ih⟩
    · exact Heap.Disjoint.of_phys_left rfl rfl (fun y => by
        by_cases hy : y = a
        · subst hy; right; left
          rw [regionHeap_phys, if_neg]; bv_omega
        · left; simp [Heap.singleton, hy]) rfl
    · apply Heap.ext
      · funext y
        by_cases hy : y = a
        · subst hy
          simp only [Heap.union, Heap.singleton, if_true, regionHeap_phys]
          rw [if_pos (by bv_omega)]
        · simp only [Heap.union, Heap.singleton, hy, if_false, regionHeap_phys]
          have e : ((y - a).toNat < n + 1) ↔ ((y - (a + 1#64)).toNat < n) := by
            constructor <;> intro h <;> bv_omega
          by_cases hc : (y - (a + 1#64)).toNat < n
          · rw [if_pos (e.mpr hc), if_pos hc]
          · rw [if_neg (fun h => hc (e.mp h)), if_neg hc]
      · rfl
      · rfl
      · rfl

theorem readBytes_length (m : Memory) : ∀ (a : BitVec 64) (n : Nat), (m.readBytes a n).length = n
  | _, 0 => rfl
  | a, n + 1 => by simp [Memory.readBytes, readBytes_length m (a + 1#64) n]

theorem memRegion_entails_bytes (a : BitVec 64) (n : Nat) (hn : n < 2 ^ 64) :
    memRegion a n ⊢ ∃∗ bs, ⌜bs.length = n⌝ ∗ (a ↦ₛ bs) := by
  intro h hh
  obtain ⟨m, hm⟩ := hh
  change h = regionHeap a n m at hm
  subst hm
  exact ⟨m.readBytes a n, pure_sepConj_holds.mpr ⟨readBytes_length m a n,
    regionHeap_holds_bytes n a m hn⟩⟩

end Arm64

end
end

section
section
/-! # 64-bit cells and byte reads: values and permissions from ownership -/

set_option autoImplicit false

namespace Arm64

theorem concat8_extract (v : BitVec 64) :
    v.extractLsb' 56 8 ++ v.extractLsb' 48 8 ++ v.extractLsb' 40 8 ++ v.extractLsb' 32 8 ++
      v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

theorem canRead_of {m : Memory} : ∀ {x : BitVec 64} {n : Nat},
    (∀ i < n, (m.perm (x + BitVec.ofNat 64 i)).r = true ∧
      m.isLazyFree (x + BitVec.ofNat 64 i) = false) → m.canRead x n = true
  | _, 0, _ => rfl
  | x, n + 1, h => by
    have h0 := h 0 (by omega)
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at h0
    have ih := canRead_of (x := x + 1#64) (n := n) (fun i hi => by
      have := h (i + 1) (by omega)
      rwa [show x + BitVec.ofNat 64 (i + 1) = x + 1#64 + BitVec.ofNat 64 i by
        rw [BitVec.add_assoc]; congr 1; bv_omega] at this)
    simp only [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree] at ih ⊢
    simp only [Bool.and_eq_true] at ih
    simp [h0.1, h0.2, ih.1, ih.2]

theorem canWrite_of {m : Memory} : ∀ {x : BitVec 64} {n : Nat},
    (∀ i < n, m.perm (x + BitVec.ofNat 64 i) = some Perm.rw) → m.canWrite x n = true
  | _, 0, _ => rfl
  | x, n + 1, h => by
    have h0 := h 0 (by omega)
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at h0
    have ih := canWrite_of (x := x + 1#64) (n := n) (fun i hi => by
      have := h (i + 1) (by omega)
      rwa [show x + BitVec.ofNat 64 (i + 1) = x + 1#64 + BitVec.ofNat 64 i by
        rw [BitVec.add_assoc]; congr 1; bv_omega] at this)
    simp only [Memory.canWrite, Memory.allPerm] at ih ⊢
    simp [h0, ih, Perm.rw]

/-- Byte `i` of `unpack64 v`. -/
theorem unpack64_getElem (v : BitVec 64) (i : Nat) (hi : i < 8) :
    (unpack64 v)[i]'(by simp; omega) = v.extractLsb' (8 * i) 8 := by
  interval_cases i <;> rfl

theorem sat64_byte {m : Memory} {a v : BitVec 64} {F : SepProp} (hs : m ⊨ (a ↦₆₄ v) ∗ F)
    (i : Nat) (hi : i < 8) :
    m.read8 (a + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8 ∧
      m.perm (a + BitVec.ofNat 64 i) = some Perm.rw ∧
      m.isLazyFree (a + BitVec.ofNat 64 i) = false := by
  rw [pointsTo64_eq_bytes] at hs
  have := sat_bytes_read hs i (by simp; omega)
  rwa [unpack64_getElem v i hi] at this

theorem sat64_read {m : Memory} {a v : BitVec 64} {F : SepProp} (hs : m ⊨ (a ↦₆₄ v) ∗ F) :
    m.read64 a = v ∧ m.canRead a 8 = true ∧ m.canWrite a 8 = true := by
  refine ⟨?_, canRead_of (fun i hi => ?_), canWrite_of (fun i hi => (sat64_byte hs i hi).2.1)⟩
  · have h0 := (sat64_byte hs 0 (by omega)).1
    have h1 := (sat64_byte hs 1 (by omega)).1
    have h2 := (sat64_byte hs 2 (by omega)).1
    have h3 := (sat64_byte hs 3 (by omega)).1
    have h4 := (sat64_byte hs 4 (by omega)).1
    have h5 := (sat64_byte hs 5 (by omega)).1
    have h6 := (sat64_byte hs 6 (by omega)).1
    have h7 := (sat64_byte hs 7 (by omega)).1
    simp only [BitVec.ofNat_eq_ofNat, Nat.reduceMul] at h0 h1 h2 h3 h4 h5 h6 h7
    simp only [Memory.read64]
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
    exact concat8_extract v
  · have := sat64_byte hs i hi
    rw [this.2.1]; exact ⟨rfl, this.2.2⟩

theorem sat64_write {m : Memory} {a v : BitVec 64} {F : SepProp} (hs : m ⊨ (a ↦₆₄ v) ∗ F)
    (w : BitVec 64) : m.write64 a w ⊨ (a ↦₆₄ w) ∗ F := by
  rw [pointsTo64_eq_bytes] at hs ⊢
  have e : ∀ i : Nat, a + BitVec.ofNat 64 i = a + BitVec.ofNat 64 i := fun _ => rfl
  have s0 := sat_bytes_write hs 0 (by simp) (w.extractLsb' 0 8)
  have s1 := sat_bytes_write s0 1 (by simp) (w.extractLsb' 8 8)
  have s2 := sat_bytes_write s1 2 (by simp) (w.extractLsb' 16 8)
  have s3 := sat_bytes_write s2 3 (by simp) (w.extractLsb' 24 8)
  have s4 := sat_bytes_write s3 4 (by simp) (w.extractLsb' 32 8)
  have s5 := sat_bytes_write s4 5 (by simp) (w.extractLsb' 40 8)
  have s6 := sat_bytes_write s5 6 (by simp) (w.extractLsb' 48 8)
  have s7 := sat_bytes_write s6 7 (by simp) (w.extractLsb' 56 8)
  clear e
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at s7
  simp only [Memory.write64, BitVec.add_zero]
  convert s7 using 3
  simp [unpack64]

end Arm64

end
end

section
section
/-! # Abstract machine states

Every state inside a block proof is `mkS s0 pc r sp ps m v`: the state `s0` with the program
counter, the general registers, the stack pointer, the flags, the memory and the vector registers
replaced. The instruction evaluators map such states to such states, and these lemmas let `simp`
compute the result without unfolding `State`. -/

set_option autoImplicit false

namespace AesGcmAllFw


open Arm64

def upd {α : Type} (r : BitVec 5 → α) (i : BitVec 5) (v : α) : BitVec 5 → α :=
  fun j => if j = i then v else r j

@[simp] theorem upd_same {α : Type} (r : BitVec 5 → α) (i : BitVec 5) (v : α) : upd r i v i = v := by
  simp [upd]

theorem upd_ne {α : Type} (r : BitVec 5 → α) {i j : BitVec 5} (v : α) (h : j ≠ i) :
    upd r i v j = r j := by
  simp [upd, h]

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

theorem mkS_self (s : State) : mkS s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs = s := rfl

/-- Register reads of the entry state, as `mkS` sees them. -/
theorem readGpr_eq (s : State) (i : BitVec 5) (h : i ≠ 31#5) :
    s.readReg64 (.gpr i) = s.regs.regs i := by
  simp [State.readReg64, RegFile.read, h]

end AesGcmAllFw

end
end

section
section
/-! # Execution by backward chaining, and the loop rules

`Reach cpu p s Q`: from `s` the program `p` reaches a state satisfying `Q` on `cpu`. `Reach.mk` runs one fetched
instruction on an abstract state `mkS …`; `Reach.mkC` also keeps track of the loaded code.
`Reach.loop` and `Reach.loop_from` are induction on the number of iterations left. -/

set_option autoImplicit false

namespace AesGcmAllFw

open Arm64 Arm64.Obj

/-! ## The CPU and the gate of an instruction

`Reach cpu p s Q`: from `s` the program `p` reaches a state satisfying `Q` by a v2 run
(`Arm64.V2.Steps Arm64.V2.isa cpu`). Every
instruction executed through `Reach.mk` carries a `Gate`: the CPU has every capability bit
`V2.baseReqs` demands and the instruction is not the `MIDR_EL1` read; then the v2 step is the v1
step. The gate of a concrete instruction is discharged by `decide +kernel` against the list of bits
`CpuHas bits cpu` the proof assumes (once per proof, not per instruction). -/

/-- `cpu` reports every bit of `bits`. -/
def CpuHas (bits : List V2.HwcapBit) (cpu : V2.Cpu) : Prop := ∀ b ∈ bits, cpu.has b = true

theorem cpuHas_nil (cpu : V2.Cpu) : CpuHas [] cpu := fun _ h => nomatch h

/-- The v2 step of `i` on `cpu` is v1's. -/
def Gate (cpu : V2.Cpu) (i : Instr) : Prop :=
  cpu.hasAll (V2.baseReqs i) = true ∧ ∀ rt, i ≠ Instr.sysReg true V2.midrSysReg rt

theorem Gate.of_has {bits : List V2.HwcapBit} {cpu : V2.Cpu} {i : Instr} (h : CpuHas bits cpu)
    (hs : ∀ b ∈ V2.baseReqs i, b ∈ bits) (hm : ∀ rt, i ≠ Instr.sysReg true V2.midrSysReg rt) :
    Gate cpu i := by
  refine ⟨?_, hm⟩
  simp only [V2.Cpu.hasAll, List.all_eq_true]
  exact fun b hb => h b (hs b hb)

theorem fetchMem_of_v1' {prog : Program} {m : Memory} {pc : BitVec 64} {i : Instr}
    (h : prog.fetchMem m pc = some i) : V2.fetchMem V2.isa prog m pc = some (.base i) := by
  unfold Program.fetchMem at h
  unfold V2.fetchMem V2.decode
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · simp at h
      · rename_i h1 h2 h3
        simp [h1, h2, h3, h]

theorem v2_step_of_gate {cpu : V2.Cpu} {p : Program} {s : State} {i : Instr}
    (hrun : s.status = .Running) (hf : p.fetchMem s.mem s.pc = some i) (hg : Gate cpu i) :
    V2.Step V2.isa cpu p s (p.evalInst i s) := by
  have hx : V2.execDecoded cpu p (V2.Decoded.base (E := V2.isa) i) s = p.evalInst i s := by
    have hall : cpu.hasAll (V2.Decoded.base (E := V2.isa) i).reqs = true := hg.1
    simp only [V2.execDecoded, hall, if_true, V2.execBase]
    split
    · rename_i sysreg rt
      split
      · rename_i hm
        subst hm
        exact absurd rfl (hg.2 rt)
      · rfl
    · rfl
  rw [← hx]
  exact V2.Step.exec hrun (fetchMem_of_v1' hf)

def Reach (cpu : V2.Cpu) (p : Program) (s : State) (Q : State → Prop) : Prop :=
  ∃ sf, V2.Steps V2.isa cpu p s sf ∧ Q sf

theorem V2steps_trans' {cpu : V2.Cpu} {p : Program} {a b c : State}
    (h1 : V2.Steps V2.isa cpu p a b) (h2 : V2.Steps V2.isa cpu p b c) : V2.Steps V2.isa cpu p a c := by
  induction h1 with
  | refl => exact h2
  | step h _ ih => exact V2.Steps.step h (ih h2)

theorem Reach.done {cpu : V2.Cpu} {p : Program} {s : State} {Q : State → Prop} (h : Q s) :
    Reach cpu p s Q :=
  ⟨s, V2.Steps.refl s, h⟩

theorem Reach.exec {cpu : V2.Cpu} {p : Program} {s : State} {Q : State → Prop} {i : Instr}
    (hrun : s.status = .Running) (hf : p.fetchMem s.mem s.pc = some i) (hg : Gate cpu i)
    (h : Reach cpu p (execInstWithSvc (evalSvc p.svc) i s) Q) : Reach cpu p s Q := by
  obtain ⟨sf, hst2, hq⟩ := h
  exact ⟨sf, V2.Steps.step (v2_step_of_gate hrun hf hg) hst2, hq⟩

theorem Reach.steps {cpu : V2.Cpu} {p : Program} {s s' : State} {Q : State → Prop}
    (h2 : V2.Steps V2.isa cpu p s s')
    (h : Reach cpu p s' Q) : Reach cpu p s Q := by
  obtain ⟨sf, hst2, hq⟩ := h
  exact ⟨sf, V2steps_trans' h2 hst2, hq⟩

theorem Reach.mono {cpu : V2.Cpu} {p : Program} {s : State} {Q Q' : State → Prop}
    (h : Reach cpu p s Q) (hq : ∀ s, Q s → Q' s) : Reach cpu p s Q' := by
  obtain ⟨sf, hst2, h⟩ := h; exact ⟨sf, hst2, hq _ h⟩

theorem Reach.trans {cpu : V2.Cpu} {p : Program} {s : State} {M Q : State → Prop}
    (h : Reach cpu p s M) (hq : ∀ s, M s → Reach cpu p s Q) : Reach cpu p s Q := by
  obtain ⟨sf, hst2, h⟩ := h; exact Reach.steps hst2 (hq _ h)

/-- One instruction on an abstract state: fetch `i`, compute `execInstWithSvc` (rewrite it with
the `ex_*` lemmas). The gate is discharged from the proof's `CpuHas` hypothesis (or, for an
instruction that needs no capability, from `cpuHas_nil`). -/
theorem Reach.mk {cpu : V2.Cpu} {p : Program} {s0 : State} {pc : BitVec 64}
    {r : BitVec 5 → BitVec 64}
    {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    {Q : State → Prop} {i : Instr} (hrun : s0.status = .Running)
    (hf : p.fetchMem m pc = some i)
    (h : Reach cpu p (execInstWithSvc (evalSvc p.svc) i (mkS s0 pc r sp ps m v)) Q)
    (hg : Gate cpu i := by
      first
        | exact Gate.of_has ‹CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu p (mkS s0 pc r sp ps m v) Q :=
  Reach.exec hrun hf hg h

/-- One step, keeping track of the loaded code. -/
theorem Reach.mkC {cpu : V2.Cpu} {p : Program} {s0 : State} {pc : BitVec 64}
    {r : BitVec 5 → BitVec 64}
    {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    {Q : State → Prop} {i : Instr} (hrun : s0.status = .Running) (hCL : p.CodeLoaded m)
    (hf : p.fetchMem m pc = some i)
    (h : p.CodeLoaded (execInstWithSvc (evalSvc p.svc) i (mkS s0 pc r sp ps m v)).mem →
      Reach cpu p (execInstWithSvc (evalSvc p.svc) i (mkS s0 pc r sp ps m v)) Q)
    (hg : Gate cpu i := by
      first
        | exact Gate.of_has ‹CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu p (mkS s0 pc r sp ps m v) Q := by
  have hst : Step p (mkS s0 pc r sp ps m v) (execInstWithSvc (evalSvc p.svc) i (mkS s0 pc r sp ps m v)) :=
    Step.exec hrun hf
  exact Reach.exec hrun hf hg (h (Arm64Facts.steps_codeLoaded_v2 (Steps.step hst (Steps.refl _)) hCL))

/-- Code loaded before stays loaded after any run. -/
theorem codeLoaded_steps {p : Program} {s s' : State} (h : Steps p s s') (hL : p.CodeLoaded s.mem) :
    p.CodeLoaded s'.mem := Arm64Facts.steps_codeLoaded_v2 h hL

theorem pc_add (b : BitVec 64) (k j : Nat) :
    b + BitVec.ofNat 64 k + BitVec.ofNat 64 j = b + BitVec.ofNat 64 (k + j) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-- `pc + 4` at an address `base + k`. -/
theorem pc4 (b : BitVec 64) (k : Nat) :
    b + BitVec.ofNat 64 k + 4#64 = b + BitVec.ofNat 64 (k + 4) :=
  pc_add b k 4

/-! ## Loops -/

end AesGcmAllFw

end
end

section
section
/-! # The placed program: environment, hooks, and instruction fetch through code slices

`P pl ex` is `opensslDebianAesGcmAllLib.program pl ex`. No hook has its entry point inside the text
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

namespace AesGcmAllFw

open Arm64 Arm64.Obj AesGcmDebianAll

abbrev P (pl : Placement) (ex : String → Option (State → State)) : Program :=
  opensslDebianAesGcmAllLib.program pl ex

abbrev T : CodeBlock := opensslDebianAesGcmAllText

theorem lib_text : opensslDebianAesGcmAllLib.text = opensslDebianAesGcmAllText := by
  unfold opensslDebianAesGcmAllLib; rfl

theorem text_code : opensslDebianAesGcmAllText.code = opensslDebianAesGcmAllPlacedCode := by
  unfold opensslDebianAesGcmAllText; rfl

theorem code_length : opensslDebianAesGcmAllPlacedCode.length = 79792 := by decide +kernel

theorem text_length : opensslDebianAesGcmAllLib.text.code.length = 79792 := by
  rw [lib_text, text_code, code_length]

theorem text_externs : opensslDebianAesGcmAllText.externs =
    ["AES_cbc_encrypt", "CRYPTO_clear_free", "CRYPTO_malloc", "getauxval", "getenv", "memcpy",
      "memset", "strtoul", "usleep"] := by unfold opensslDebianAesGcmAllText; rfl

theorem text_align : opensslDebianAesGcmAllText.align = 32 := by unfold opensslDebianAesGcmAllText; rfl

theorem text_weak : opensslDebianAesGcmAllText.weakRefs = [] := by unfold opensslDebianAesGcmAllText; rfl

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
    (opensslDebianAesGcmAllLib.text.patched pl).length = 79792 := by
  rw [patched_length_gen, text_length]

theorem prog_code (pl : Placement) (ex : String → Option (State → State)) :
    (P pl ex).code = opensslDebianAesGcmAllLib.text.patched pl := by
  rw [P, PlacedLib.program]

theorem prog_base (pl : Placement) (ex : String → Option (State → State)) :
    (P pl ex).base = pl.base := by
  rw [P, PlacedLib.program]

/-! ## The environment -/

theorem placeable {pl : Placement} {ex : String → Option (State → State)} (h : EnvOk pl ex) :
    opensslDebianAesGcmAllLib.Placeable pl := h.1
theorem gotRelaxed {pl : Placement} {ex : String → Option (State → State)} (h : EnvOk pl ex) :
    GotRelaxed pl := h.2.1
theorem linkOk {pl : Placement} {ex : String → Option (State → State)} (h : EnvOk pl ex) :
    Link.PlacedLib.LinkOk opensslDebianAesGcmAllLib pl ex := h.2.2.2

theorem textPlaceable {pl : Placement} (hP : opensslDebianAesGcmAllLib.Placeable pl) :
    opensslDebianAesGcmAllText.Placeable pl := lib_text ▸ hP.text

theorem base_mod4 {pl : Placement} (hP : opensslDebianAesGcmAllLib.Placeable pl) :
    pl.base.toNat % 4 = 0 := by
  have := (textPlaceable hP).base_aligned
  rw [text_align] at this; omega

theorem base_nowrap {pl : Placement} (hP : opensslDebianAesGcmAllLib.Placeable pl) :
    pl.base.toNat + 79792 ≤ 2 ^ 64 := by
  have := (textPlaceable hP).no_wrap
  rwa [text_code, code_length] at this

/-! ## Hooks -/

theorem stub_far {pl : Placement} (hP : opensslDebianAesGcmAllLib.Placeable pl) (e : String)
    (he : e ∈ opensslDebianAesGcmAllText.externs) : 79792 ≤ (pl.ρ e - pl.base).toNat := by
  have := ((textPlaceable hP).externs_ok e he).2
  rwa [text_code, code_length] at this

theorem prog_externAt (pl : Placement) (ex : String → Option (State → State)) (a : BitVec 64) :
    (P pl ex).externAt? a =
      ((opensslDebianAesGcmAllText.externs.map fun e' => (e', (pl.ρ e' - pl.base).toNat)).findSome?
        (fun (n, o) => if o == (a - pl.base).toNat then ex n else none)).or
      (opensslDebianAesGcmAllText.symbols.findSome?
        (fun (n, o) => if o == (a - pl.base).toNat then (none : Option (State → State)) else none)) := by
  simp only [Program.externAt?, Program.hookAtOff?, P, PlacedLib.program, lib_text]

theorem findSome_none {α β : Type} (L : List α) (f : α → Option β) (h : ∀ x ∈ L, f x = none) :
    L.findSome? f = none := by
  rw [List.findSome?_eq_none_iff]; exact h

/-- No hook has its entry point inside the text block. -/
theorem hook_none_in {pl : Placement} (hP : opensslDebianAesGcmAllLib.Placeable pl)
    (ex : String → Option (State → State)) {off : Nat} (hoff : off < 79792) :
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

/-- The stub lookup returns the hook of `e` when hooks agree at equal addresses. -/
theorem findSome_stub {pl : Placement} {ex : String → Option (State → State)} {fns : List String}
    (hag : Link.HooksAgree fns pl.ρ ex) (e : String) (he : e ∈ fns) :
    ∀ L : List String, (∀ x ∈ L, x ∈ fns) →
      (L.map fun e' => (e', (pl.ρ e' - pl.base).toNat)).findSome?
        (fun (n, o) => if o == (pl.ρ e - pl.base).toNat then ex n else none) =
      if L.any (fun e' => (pl.ρ e' - pl.base).toNat == (pl.ρ e - pl.base).toNat) then ex e else none
  | [], _ => by simp
  | a :: L, hL => by
    have ih := findSome_stub hag e he L (fun x hx => hL x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.findSome?_cons, List.any_cons]
    by_cases hc : (pl.ρ a - pl.base).toNat = (pl.ρ e - pl.base).toNat
    · have hρ : pl.ρ a = pl.ρ e := by
        have := BitVec.eq_of_toNat_eq hc
        simpa using this
      have hx : ex a = ex e := hag a (hL a (by simp)) e he hρ
      simp only [hc, beq_self_eq_true, if_true, Bool.true_or, hx]
      cases h : ex e with
      | none => simp only [ih]; split <;> simp [h]
      | some f => rfl
    · have hc' : ((pl.ρ a - pl.base).toNat == (pl.ρ e - pl.base).toNat) = false := by
        simpa using hc
      simp only [hc', Bool.false_eq_true, if_false, Bool.false_or, ih]

theorem externFns_eq : Link.PlacedLib.externFns opensslDebianAesGcmAllLib =
    opensslDebianAesGcmAllText.externs := by
  unfold Link.PlacedLib.externFns
  rw [lib_text, text_externs]
  unfold opensslDebianAesGcmAllLib opensslDebianAesGcmAllData
  decide

/-- Under `LinkOk`, the hook found at an external function's address is its own. -/
theorem hook_extern {pl : Placement} {ex : String → Option (State → State)}
    (hL : Link.PlacedLib.LinkOk opensslDebianAesGcmAllLib pl ex) (e : String)
    (he : e ∈ opensslDebianAesGcmAllText.externs) :
    (P pl ex).externAt? (pl.ρ e) = ex e := by
  have h := findSome_stub hL.1 e (externFns_eq ▸ he) opensslDebianAesGcmAllText.externs
    (fun x hx => externFns_eq ▸ hx)
  have hany : opensslDebianAesGcmAllText.externs.any
      (fun e' => (pl.ρ e' - pl.base).toNat == (pl.ρ e - pl.base).toNat) = true := by
    rw [List.any_eq_true]; exact ⟨e, he, by simp⟩
  rw [hany, if_pos rfl] at h
  rw [prog_externAt, h]
  cases ex e with
  | some f => rfl
  | none =>
    rw [Option.none_or, findSome_none]; intro x _; exact ite_self _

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
    (hal : off % 4 = 0) (hlen : off + 4 ≤ 79792) (hk : k < 4) :
    m.read8 (pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) =
      (opensslDebianAesGcmAllLib.text.patchedWord pl off).extractLsb' (8 * k) 8 ∧
    m.perm (pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) = some Perm.rx := by
  have hl : (P pl ex).code.length = 79792 := by rw [prog_code]; exact patched_length pl
  have h := codeLoaded_cell hCL (off + k) (by omega)
  have ha : pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k =
      (P pl ex).base + BitVec.ofNat 64 (off + k) := by
    rw [prog_base, pc_add]
  rw [ha]
  refine ⟨?_, h.2⟩
  rw [h.1]
  have ht := take4_drop_patched (blk := opensslDebianAesGcmAllLib.text) (pl := pl) hal
    (by rw [text_length]; exact hlen)
  have e1 : (P pl ex).code[off + k]'(by omega) =
      (((opensslDebianAesGcmAllLib.text.patched pl).drop off).take 4)[k]'(by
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
    (hP : opensslDebianAesGcmAllLib.Placeable pl)
    (hCL : (P pl ex).CodeLoaded m) {off : Nat} (hal : off % 4 = 0) (hlen : off + 4 ≤ 79792) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      decode (opensslDebianAesGcmAllText.patchedWord pl off) := by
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
  simp only [Program.fetchMem, hook_none_in hP ex (show off < 79792 by omega), Option.isSome_none,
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
    (h : opensslDebianAesGcmAllText.relocAt? off = none) :
    opensslDebianAesGcmAllText.patchedWord pl off = opensslDebianAesGcmAllText.wordAt off := by
  simp [CodeBlock.patchedWord, h]

/-! ## Code slices -/

/-- The bytes of the code at offset `F` are the little-endian words `W`. Prove it once per
function (or per segment) by `unfold Slice; decide +kernel`. -/
def Slice (F : Nat) (W : List (BitVec 32)) : Prop :=
  (opensslDebianAesGcmAllPlacedCode.drop F).take (4 * W.length) = W.flatMap bytesOfWordLE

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
    (hi : i < W.length) : opensslDebianAesGcmAllText.wordAt (F + 4 * i) = W[i] := by
  unfold CodeBlock.wordAt
  rw [text_code]
  exact wordOfBytesLE_flatMap W i hi _ F S

/-- Fetch of the unrelocated instruction `i` of a slice, at offset `off = F + 4 i`. -/
theorem fetch_slice {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m)
    {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (i off : Nat) {w : BitVec 32} {ins : Instr}
    (hw : W[i]? = some w) (hoff : off = F + 4 * i ∧ off % 4 = 0 ∧ off + 4 ≤ 79792)
    (hr : opensslDebianAesGcmAllText.relocAt? off = none) (hd : decode w = some ins) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some ins := by
  obtain ⟨hi, hw'⟩ := List.getElem?_eq_some_iff.mp hw
  rw [fetch_word hP hCL hoff.2.1 hoff.2.2, patchedWord_plain pl hr, hoff.1,
    wordAt_of_slice S i hi, hw', hd]

/-! ## Function addresses -/

theorem fnAddr_of {pl : Placement} {name : String} {off : Nat}
    (h : lookup name opensslDebianAesGcmAllText.symbols = some off) :
    opensslDebianAesGcmAllLib.fnAddr pl name = pl.base + BitVec.ofNat 64 off := by
  simp only [PlacedLib.fnAddr, lib_text, h, Option.getD_some]

end AesGcmAllFw

end
end

section
section
/-! # One lemma per integer instruction shape, on abstract states `mkS` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllFw

open Arm64 Arm64.Obj

theorem awc_false_fst (x y : BitVec 64) : (AddWithCarry64 x y false).1 = x + y := by
  apply BitVec.eq_of_toNat_eq
  simp [AddWithCarry64, BitVec.toNat_setWidth]
  omega

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_stp64_pre_sp (a b : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) (hw1 : m.canWrite (sp + off) 8 = true)
    (hw2 : m.canWrite (sp + off + 8#64) 8 = true) :
    execInstWithSvc svc (.stp .W64 (.gpr a) (.gpr b) (.PreIndex .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r (sp + off) ps
        ((m.write64 (sp + off) (r a)).write64 (sp + off + 8#64) (r b)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hw1, hw2, ha, hb,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_ldp64_post_sp (a b : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) (hr1 : m.canRead sp 8 = true)
    (hr2 : m.canRead (sp + 8#64) 8 = true) :
    execInstWithSvc svc (.ldp .W64 false (.gpr a) (.gpr b) (.PostIndex .sp off))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd (upd r a (m.read64 sp)) b (m.read64 (sp + 8#64)))
        (sp + off) ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hr1, hr2, ha, hb,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_add_gpr_sp (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .ADD (.gpr d) .sp imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (sp + imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_false_fst, hd]

theorem ex_add_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n + imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_false_fst, hd, hn]

theorem ex_movz32 (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 16) :
    execInstWithSvc svc (.moveWide .W32 .MOVZ (.gpr d) imm 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d ((imm.zeroExtend 64).truncate 32 |>.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, State.writeReg, hd]

theorem ex_cbz (t : BitVec 5) (ht : t ≠ 31#5) (off : BitVec 64) :
    execInstWithSvc svc (.cbz .W64 false (.gpr t) off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if r t = 0#64 then pc + off else pc + 4#64) r sp ps m v := by
  by_cases h : r t = 0#64 <;> simp [execInstWithSvc, State.readReg, ht, h]

theorem ex_bcond (c : CondCode) (off : BitVec 64) :
    execInstWithSvc svc (.bCond c off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if ConditionHolds c ps then pc + off else pc + 4#64) r sp ps m v := by
  by_cases h : ConditionHolds c ps <;> simp [execInstWithSvc, h]

theorem ex_bl (off : BitVec 64) :
    execInstWithSvc svc (.bl off) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + off) (upd r 30#5 (pc + 4#64)) sp ps m v := by
  simp [execInstWithSvc]

theorem ex_b (off : BitVec 64) :
    execInstWithSvc svc (.b off) (mkS s0 pc r sp ps m v) = mkS s0 (pc + off) r sp ps m v := by
  simp [execInstWithSvc]

theorem ex_hint (k : BitVec 7) :
    execInstWithSvc svc (.hint k) (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) r sp ps m v := by
  simp [execInstWithSvc]

theorem ex_nop :
    execInstWithSvc svc .nop (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) r sp ps m v := by
  simp [execInstWithSvc]

theorem ex_ret :
    execInstWithSvc svc (.ret (.gpr 30#5)) (mkS s0 pc r sp ps m v) =
      mkS s0 (r 30#5) r sp ps m v := by
  simp [execInstWithSvc]

theorem ex_movz64 (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 16) :
    execInstWithSvc svc (.moveWide .W64 .MOVZ (.gpr d) imm 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, execMoveWide, State.writeReg, hd]

theorem ex_str64_sp (a : BitVec 5) (ha : a ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) (hw : m.canWrite (sp + off) 8 = true) :
    execInstWithSvc svc (.str .X64 (.gpr a) (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write64 (sp + off) (r a)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hw, ha,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_ldr64_sp (a : BitVec 5) (ha : a ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) (hr : m.canRead (sp + off) 8 = true) :
    execInstWithSvc svc (.ldr .W64 .X64 false (.gpr a) (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r a (m.read64 (sp + off))) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hr, ha,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

end exec

/-! ## Flags of `cmp` -/

theorem al16_iff (x : BitVec 64) : (x &&& 0b1111#64 = 0#64) ↔ x.toNat % 16 = 0 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_and]
  have : (0b1111#64 : BitVec 64).toNat = 2 ^ 4 - 1 := rfl
  rw [this, Nat.and_two_pow_sub_one_eq_mod]
  simp

theorem al16_sub (x : BitVec 64) (k : Nat) (hk : k % 16 = 0) (hk2 : k < 2 ^ 64)
    (h : x &&& 0b1111#64 = 0#64) : (x - BitVec.ofNat 64 k) &&& 0b1111#64 = 0#64 := by
  rw [al16_iff] at h ⊢
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk2]
  have := x.isLt
  omega

theorem sat_false {m : Memory} {F : SepProp} (h : m ⊨ ⌜False⌝ ∗ F) : False :=
  (sat_pure_sep.mp h).1

end AesGcmAllFw

end
end

section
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

namespace AesGcmAllFw

variable {cpu : Arm64.V2.Cpu}

open Arm64 Arm64.Obj AesGcmDebianAll

/-! ## Decoding by masks -/

theorem beq_false_of_mask {w K A M C : BitVec 32} (hK : w &&& K = A) (h : C &&& K ≠ A &&& M) :
    (w &&& M == C) = false := by
  simp only [beq_eq_false_iff_ne]
  intro he; apply h; rw [← he, ← hK, BitVec.and_assoc, BitVec.and_comm M K, ← BitVec.and_assoc]

theorem beq_false_of_mask' {w K A C : BitVec 32} (hK : w &&& K = A) (h : C &&& K ≠ A) :
    (w == C) = false := by
  simp only [beq_eq_false_iff_ne]
  intro he; apply h; rw [← he, hK]

theorem decode_adr_class (w : BitVec 32) (hK : w &&& 0x1f000000#32 = 0x10000000#32) :
    decode w = some (.adr (w.getLsbD 31) (Reg.fromZRBits (w.extractLsb' 0 5))
      (if w.getLsbD 31 then ((w.extractLsb' 5 19 ++ w.extractLsb' 29 2).signExtend 64) <<< 12
       else (w.extractLsb' 5 19 ++ w.extractLsb' 29 2).signExtend 64)) := by
  rw [decode]
  simp only [beq_false_of_mask' hK (C := 0xd503201f#32) (by decide),
    beq_false_of_mask hK (C := 0xd4000001#32) (M := 0xffe0001f#32) (by decide),
    beq_false_of_mask hK (C := 0xd4200000#32) (M := 0xffe0001f#32) (by decide),
    beq_false_of_mask hK (C := 0xd503201f#32) (M := 0xfffff01f#32) (by decide),
    beq_false_of_mask hK (C := 0#32) (M := 0xffff0000#32) (by decide),
    beq_false_of_mask hK (C := 0xd50b7420#32) (M := 0xffffffe0#32) (by decide), hK]
  simp

theorem decode_addimm_class (w : BitVec 32) (hK : w &&& 0x1f800000#32 = 0x11000000#32) :
    decode w = some (
      let op := AddSubOp.ofBits (w.getLsbD 30) (w.getLsbD 29)
      .addSubImm (RegWidth.ofBool (w.getLsbD 31)) op
        (if op.setsFlags then Reg.fromZRBits (w.extractLsb' 0 5) else Reg.fromSPBits (w.extractLsb' 0 5))
        (Reg.fromSPBits (w.extractLsb' 5 5)) (w.extractLsb' 10 12) (w.getLsbD 22)) := by
  rw [decode]
  simp only [beq_false_of_mask' hK (C := 0xd503201f#32) (by decide),
    beq_false_of_mask hK (C := 0xd4000001#32) (M := 0xffe0001f#32) (by decide),
    beq_false_of_mask hK (C := 0xd4200000#32) (M := 0xffe0001f#32) (by decide),
    beq_false_of_mask hK (C := 0xd503201f#32) (M := 0xfffff01f#32) (by decide),
    beq_false_of_mask hK (C := 0#32) (M := 0xffff0000#32) (by decide),
    beq_false_of_mask hK (C := 0xd50b7420#32) (M := 0xffffffe0#32) (by decide),
    beq_false_of_mask hK (C := 0x10000000#32) (M := 0x1f000000#32) (by decide), hK]
  simp

theorem decode_ldr64 (w : BitVec 32) (hK : w &&& 0xffc00000#32 = 0xf9400000#32) :
    decode w = some (.ldr .W64 .X64 false (Reg.fromZRBits (w.extractLsb' 0 5))
      (.Offset (Reg.fromSPBits (w.extractLsb' 5 5))
        (((w.extractLsb' 10 12).zeroExtend 64) <<< 3))) := by
  rw [decode]
  simp (config := {maxSteps := 4000000}) (disch := decide) only [beq_false_of_mask hK,
    beq_false_of_mask' hK, Bool.false_and, Bool.or_false, if_false, Bool.false_eq_true]
  have hb := fun i => (show (w.getLsbD i && (0xffc00000#32 : BitVec 32).getLsbD i) = _ by
    rw [← BitVec.getLsbD_and, hK])
  have hc : (w &&& 0x3f000000#32 == 0x39000000#32) = true := by
    simp only [beq_iff_eq]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have := hb i
    simp only [BitVec.getLsbD_and] at this ⊢
    interval_cases i <;> simp_all
  have e30 : BitVec.extractLsb' 30 2 w = 3#2 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have := hb (30 + i)
    simp only [BitVec.getLsbD_extractLsb'] at this ⊢
    interval_cases i <;> simp_all
  have e22 : BitVec.extractLsb' 22 2 w = 1#2 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have := hb (22 + i)
    simp only [BitVec.getLsbD_extractLsb'] at this ⊢
    interval_cases i <;> simp_all
  rw [if_pos hc, e30, e22]
  rfl

theorem decode_branch (w : BitVec 32) (hK : w &&& 0x7c000000#32 = 0x14000000#32) :
    decode w = some (if w.getLsbD 31 then .bl (((w.extractLsb' 0 26).signExtend 64) <<< 2)
      else .b (((w.extractLsb' 0 26).signExtend 64) <<< 2)) := by
  rw [decode]
  simp (config := {maxSteps := 4000000}) (disch := decide) only [beq_false_of_mask hK,
    beq_false_of_mask' hK, Bool.false_and, Bool.or_false, if_false, Bool.false_eq_true]
  rw [if_pos (by simpa using hK)]
  split <;> rfl

/-! ## Page arithmetic -/

theorem hi_bits32 (D : BitVec 64) (h1 : -(2^32:Int) ≤ D.toInt) (h2 : D.toInt < 2^32) :
    ∀ i, 32 ≤ i → i < 64 → D.getLsbD i = D.getLsbD 32 := by
  intro i hi1 hi2
  rw [BitVec.toInt_eq_toNat_cond] at h1 h2
  have hlt := D.isLt
  simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  interval_cases i <;> (try simp only [decide_eq_decide]) <;> (try split at h1) <;> omega

theorem hi_bits20 (D : BitVec 64) (h1 : -(2^20:Int) ≤ D.toInt) (h2 : D.toInt < 2^20) :
    ∀ i, 20 ≤ i → i < 64 → D.getLsbD i = D.getLsbD 20 := by
  intro i hi1 hi2
  rw [BitVec.toInt_eq_toNat_cond] at h1 h2
  have hlt := D.isLt
  simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  interval_cases i <;> (try simp only [decide_eq_decide]) <;> (try split at h1) <;> omega

theorem hi_bits27 (D : BitVec 64) (h1 : -(2^27:Int) ≤ D.toInt) (h2 : D.toInt < 2^27) :
    ∀ i, 27 ≤ i → i < 64 → D.getLsbD i = D.getLsbD 27 := by
  intro i hi1 hi2
  rw [BitVec.toInt_eq_toNat_cond] at h1 h2
  have hlt := D.isLt
  simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  interval_cases i <;> (try simp only [decide_eq_decide]) <;> (try split at h1) <;> omega

theorem pageOf_eq (x : BitVec 64) : pageOf x = (x >>> 12) <<< 12 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [pageOf, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  interval_cases i <;> simp

theorem pageOf_toNat (x : BitVec 64) : (pageOf x).toNat = x.toNat / 4096 * 4096 := by
  rw [pageOf_eq]; simp [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]; omega

theorem lo_bits (a b : BitVec 64) : ∀ i, i < 12 → (pageOf a - pageOf b).getLsbD i = false := by
  intro i hi
  have h : (pageOf a - pageOf b).toNat % 4096 = 0 := by
    rw [BitVec.toNat_sub, pageOf_toNat, pageOf_toNat]
    have := a.isLt; have := b.isLt; omega
  simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  generalize (pageOf a - pageOf b).toNat = n at h ⊢
  interval_cases i <;> simp <;> omega

theorem pageOf_add_lo (T : BitVec 64) : pageOf T + (T &&& 0xfff#64) = T := by
  apply BitVec.eq_of_toNat_eq
  have h2 : (T &&& 0xfff#64).toNat = T.toNat % 4096 := by
    rw [BitVec.toNat_and]
    have : (0xfff#64 : BitVec 64).toNat = 2 ^ 12 - 1 := rfl
    rw [this, Nat.and_two_pow_sub_one_eq_mod]
  rw [BitVec.toNat_add, pageOf_toNat, h2]
  have := T.isLt; omega

theorem page_add_lo (T : BitVec 64) : pageOf T + (T.extractLsb' 0 12).setWidth 64 = T := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, pageOf_toNat]
  simp [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat]
  have := T.isLt; omega

/-! ## The patched words decode -/

theorem decode_adrp {W : BitVec 32} (hW : W &&& 0x9f000000#32 = 0x90000000#32) {Pl Tg : BitVec 64}
    (hr : AdrpInRange Pl Tg) :
    decode (adrpWord W Pl Tg) =
      some (.adr true (Reg.fromZRBits (W.extractLsb' 0 5)) (pageOf Tg - pageOf Pl)) := by
  unfold adrpWord
  have hlo := lo_bits Tg Pl
  have hhi := hi_bits32 _ hr.1 hr.2
  generalize pageOf Tg - pageOf Pl = D at hlo hhi
  have hb := fun i => (show (W.getLsbD i && (0x9f000000#32 : BitVec 32).getLsbD i) = _ by
    rw [← BitVec.getLsbD_and, hW])
  have hm : adrpWordOff W D &&& 0x1f000000#32 = 0x10000000#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have := hb i
    simp only [adrpWordOff, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp_all
  have b31 : (adrpWordOff W D).getLsbD 31 = true := by
    have := hb 31
    simp only [adrpWordOff, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    simp_all
  have rd : (adrpWordOff W D).extractLsb' 0 5 = W.extractLsb' 0 5 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [adrpWordOff, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp
  have off : ((adrpWordOff W D).extractLsb' 5 19 ++
      (adrpWordOff W D).extractLsb' 29 2).signExtend 64 <<< 12 = D := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [adrpWordOff, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_signExtend,
      BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, BitVec.msb_append, BitVec.getMsbD]
    interval_cases i <;> simp <;> (try simp only [← BitVec.getLsbD_eq_getElem]) <;>
      first | exact hlo _ (by omega) | exact hhi _ (by omega) (by omega) |
        exact (hhi _ (by omega) (by omega)).symm
  rw [decode_adr_class _ hm, b31, rd, if_pos rfl, off]

theorem decode_adrRelaxed (A : BitVec 32) {Pl Tg : BitVec 64} (hr : AdrInRange Pl Tg) :
    decode (adrWord (adrTemplate A) Pl Tg) =
      some (.adr false (Reg.fromZRBits (A.extractLsb' 0 5)) (Tg - Pl)) := by
  have hhi := hi_bits20 _ hr.1 hr.2
  unfold adrWord
  generalize Tg - Pl = D at hhi
  have hm : adrWordOff (adrTemplate A) D &&& 0x1f000000#32 = 0x10000000#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [adrWordOff, adrTemplate, BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp
  have b31 : (adrWordOff (adrTemplate A) D).getLsbD 31 = false := by
    simp [adrWordOff, adrTemplate]
  have rd : (adrWordOff (adrTemplate A) D).extractLsb' 0 5 = A.extractLsb' 0 5 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [adrWordOff, adrTemplate, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and,
      BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp
  have hoff : ((adrWordOff (adrTemplate A) D).extractLsb' 5 19 ++
      (adrWordOff (adrTemplate A) D).extractLsb' 29 2).signExtend 64 = D := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [adrWordOff, adrTemplate, BitVec.getLsbD_signExtend, BitVec.getLsbD_append,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_setWidth, BitVec.msb_append, BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp <;> (try simp only [← BitVec.getLsbD_eq_getElem]) <;>
      first | rfl | exact hhi _ (by omega) (by omega) |
        exact (hhi _ (by omega) (by omega)).symm
  rw [decode_adr_class _ hm, b31, rd, if_neg (by decide), hoff]

theorem decode_addLo12 {W : BitVec 32} (hW : W &&& 0xffc00000#32 = 0x91000000#32) (Tg : BitVec 64) :
    decode (lo12Word 0 W Tg) =
      some (.addSubImm .W64 .ADD (Reg.fromSPBits (W.extractLsb' 0 5))
        (Reg.fromSPBits (W.extractLsb' 5 5)) (Tg.extractLsb' 0 12) false) := by
  have hb := fun i => (show (W.getLsbD i && (0xffc00000#32 : BitVec 32).getLsbD i) = _ by
    rw [← BitVec.getLsbD_and, hW])
  have hm : lo12Word 0 W Tg &&& 0x1f800000#32 = 0x11000000#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have := hb i
    simp only [lo12Word, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp_all
  have b : ∀ i, 22 ≤ i → i < 32 → (lo12Word 0 W Tg).getLsbD i =
      (0x91000000#32 : BitVec 32).getLsbD i := by
    intro i h1 h2
    have := hb i
    simp only [lo12Word, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp_all
  have imm : (lo12Word 0 W Tg).extractLsb' 10 12 = Tg.extractLsb' 0 12 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lo12Word, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]
    interval_cases i <;> simp
  have r0 : (lo12Word 0 W Tg).extractLsb' 0 5 = W.extractLsb' 0 5 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lo12Word, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp
  have r5 : (lo12Word 0 W Tg).extractLsb' 5 5 = W.extractLsb' 5 5 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lo12Word, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp
  rw [decode_addimm_class _ hm, b 31 (by omega) (by omega), b 30 (by omega) (by omega),
    b 29 (by omega) (by omega), b 22 (by omega) (by omega), imm, r0, r5]
  rfl

theorem ldrToAdd_class (A : BitVec 32) :
    ldrToAddWord A &&& 0xffc00000#32 = 0x91000000#32 ∧
      (ldrToAddWord A).extractLsb' 0 5 = A.extractLsb' 0 5 ∧
      (ldrToAddWord A).extractLsb' 5 5 = A.extractLsb' 5 5 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [ldrToAddWord, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or]
    interval_cases i <;> simp

theorem decode_ldrLo12 {A : BitVec 32} (hA : A &&& 0xffc00000#32 = 0xf9400000#32) (Tg : BitVec 64)
    (hal : Lo12Aligned 3 Tg) :
    decode (lo12Word 3 A Tg) =
      some (.ldr .W64 .X64 false (Reg.fromZRBits (A.extractLsb' 0 5))
        (.Offset (Reg.fromSPBits (A.extractLsb' 5 5)) (Tg &&& 0xfff#64))) := by
  have hb := fun i => (show (A.getLsbD i && (0xffc00000#32 : BitVec 32).getLsbD i) = _ by
    rw [← BitVec.getLsbD_and, hA])
  have hm : lo12Word 3 A Tg &&& 0xffc00000#32 = 0xf9400000#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have := hb i
    simp only [lo12Word, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp_all
  have r0 : (lo12Word 3 A Tg).extractLsb' 0 5 = A.extractLsb' 0 5 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lo12Word, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp
  have r5 : (lo12Word 3 A Tg).extractLsb' 5 5 = A.extractLsb' 5 5 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lo12Word, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp
  have himm : ((lo12Word 3 A Tg).extractLsb' 10 12).zeroExtend 64 <<< 3 = Tg &&& 0xfff#64 := by
    have hz : ∀ i, i < 3 → Tg.getLsbD i = false := by
      intro i hi
      have := congrArg (fun x => x.getLsbD i) hal
      simp only [lo12AlignMask, BitVec.getLsbD_and, BitVec.getLsbD_zero] at this
      interval_cases i <;> simp_all
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lo12Word, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight]
    interval_cases i <;> simp <;> (try simp only [← BitVec.getLsbD_eq_getElem]) <;>
      exact hz _ (by omega)
  rw [decode_ldr64 _ hm, r0, r5, himm]

theorem decode_nopWord : decode nopWord = some .nop := by decide

theorem decode_branchWord (W : BitVec 32) (hW : W &&& 0x7c000000#32 = 0x14000000#32)
    {Pl Tg : BitVec 64} (hr : BranchInRange Pl Tg) :
    decode (branchWord W Pl Tg) =
      some (if W.getLsbD 31 then .bl (Tg - Pl) else .b (Tg - Pl)) := by
  have hhi := hi_bits27 _ hr.2.1 hr.2.2
  have hal := hr.1
  unfold branchWord
  have hlo : ∀ i, i < 2 → (Tg - Pl).getLsbD i = false := by
    intro i hi
    simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
    generalize (Tg - Pl).toNat = n at hal ⊢
    interval_cases i <;> simp <;> omega
  generalize Tg - Pl = D at hhi hlo
  have hb := fun i => (show (W.getLsbD i && (0x7c000000#32 : BitVec 32).getLsbD i) = _ by
    rw [← BitVec.getLsbD_and, hW])
  generalize hX : (W &&& 0xfc000000#32) ||| (((D >>> 2).setWidth 32) &&& 0x03ffffff#32) = X
  have hm : X &&& 0x7c000000#32 = 0x14000000#32 := by
    subst hX
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have := hb i
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight]
    interval_cases i <;> simp_all
  have b31 : X.getLsbD 31 = W.getLsbD 31 := by subst hX; simp
  have off : ((X.extractLsb' 0 26).signExtend 64) <<< 2 = D := by
    subst hX
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_signExtend, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
      BitVec.msb_eq_getLsbD_last]
    interval_cases i <;> simp <;> (try simp only [← BitVec.getLsbD_eq_getElem]) <;>
      first | exact (hlo _ (by omega)).symm | exact hlo _ (by omega) | rfl |
        exact hhi _ (by omega) (by omega) | exact (hhi _ (by omega) (by omega)).symm
  rw [decode_branch _ hm, b31, off]

/-! ## Relocation entries of the block -/

theorem reloc_mem {off : Nat} {r : RelocEntry} (h : T.relocAt? off = some r) : r ∈ T.relocs :=
  List.mem_of_find?_eq_some h

theorem reloc_off {off : Nat} {r : RelocEntry} (h : T.relocAt? off = some r) : r.off = off := by
  have := List.find?_some h
  simpa using this

theorem reloc_range {pl : Placement} (hP : opensslDebianAesGcmAllLib.Placeable pl) {off : Nat}
    {r : RelocEntry} (h : T.relocAt? off = some r) :
    off % 4 = 0 ∧ off + 4 ≤ 79792 ∧
      T.relocInRange pl r.kind off (pl.base + BitVec.ofNat 64 off) (T.relocTarget pl off r) := by
  have := (textPlaceable hP).relocs_ok r (reloc_mem h)
  rw [reloc_off h, show T.code = opensslDebianAesGcmAllPlacedCode from text_code, code_length] at this
  exact this

theorem relocTarget_nonbranch (pl : Placement) (off : Nat) (r : RelocEntry)
    (h1 : r.kind ≠ .call26) (h2 : r.kind ≠ .jump26) : T.relocTarget pl off r = T.target pl r := by
  have : T.b2bNext? r = none := by
    unfold CodeBlock.b2bNext?
    rw [if_neg (by simp [h1, h2])]
  unfold CodeBlock.relocTarget
  rw [this]; split <;> simp_all

/-! ## Branches -/

theorem fetch_branch {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) {off : Nat}
    {r : RelocEntry} (h : T.relocAt? off = some r) (hk : r.kind = .call26 ∨ r.kind = .jump26)
    (hb : T.b2bNext? r = none) {w : BitVec 32} (hw : T.wordAt off = w)
    (hW : w &&& 0x7c000000#32 = 0x14000000#32) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      some (if w.getLsbD 31 then .bl (T.target pl r - (pl.base + BitVec.ofNat 64 off))
        else .b (T.target pl r - (pl.base + BitVec.ofNat 64 off))) := by
  obtain ⟨hal, hlen, hr⟩ := reloc_range hP h
  have ht : T.relocTarget pl off r = T.target pl r := by
    unfold CodeBlock.relocTarget; rw [hb]; split <;> simp_all
  have hnu : T.undefWeakBranch pl r = false := by
    unfold CodeBlock.undefWeakBranch; rw [text_weak]; rfl
  have hrel : ∀ o, T.relocAt? o = some r → T.relaxedAt pl o = false := by
    intro o ho
    unfold CodeBlock.relaxedAt CodeBlock.relaxableAt
    rw [ho]
    split
    · rename_i r1 r2 e1 e2
      cases e1
      rcases hk with hk | hk <;> simp [hk]
    · rfl
  have hprev : (decide (4 ≤ off) && T.relaxedAt pl (off - 4)) = false := by
    by_cases h4 : 4 ≤ off
    · unfold CodeBlock.relaxedAt CodeBlock.relaxableAt
      rw [show off - 4 + 4 = off by omega, h]
      split
      · rename_i r1 r2 e1 e2
        cases e2
        rcases hk with hk | hk <;> simp [hk]
      · simp
    · simp [h4]
  have hgot : r.kind.isGotOrTlsIe = false := by rcases hk with hk | hk <;> rw [hk] <;> rfl
  have hpw : T.patchedWord pl off =
      branchWord w (pl.base + BitVec.ofNat 64 off) (T.target pl r) := by
    unfold CodeBlock.patchedWord
    rw [h]
    simp only [hrel off h, hprev, hgot, hnu, ht, hw, Bool.false_and, Bool.false_eq_true, if_false]
    rcases hk with hk | hk <;> rw [hk] <;> rfl
  have hrg : BranchInRange (pl.base + BitVec.ofNat 64 off) (T.target pl r) := by
    rw [ht] at hr
    rcases hk with hk | hk <;> rw [hk] at hr <;> exact hr
  rw [fetch_word hP hCL hal hlen, hpw, decode_branchWord w hW hrg]

/-- `bl sym` (`call26`): `off` the relocated word, `r` its relocation. -/
theorem fetch_bl {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) {off : Nat}
    {r : RelocEntry} (h : T.relocAt? off = some r) (hk : r.kind = .call26)
    (hb : T.b2bNext? r = none) (hw : T.wordAt off = 0x94000000#32) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      some (.bl (T.target pl r - (pl.base + BitVec.ofNat 64 off))) := by
  rw [fetch_branch hP hCL h (Or.inl hk) hb hw (by decide)]; rfl

/-- The target of a relocation against an external symbol with addend `0`. -/
theorem target_extern {pl : Placement} {r : RelocEntry} {sym : String} (hs : r.sym = sym)
    (ha : r.addend = 0) (hx : lookup sym T.symbols = none) : T.target pl r = pl.ρ sym := by
  unfold CodeBlock.target addSignedAddr CodeBlock.resolve
  rw [hs, ha, hx]; rfl

/-- The target of a relocation against a function of the block with addend `0`. -/
theorem target_symbol {pl : Placement} {r : RelocEntry} {sym : String} {o : Nat} (hs : r.sym = sym)
    (ha : r.addend = 0) (hx : lookup sym T.symbols = some o) :
    T.target pl r = pl.base + BitVec.ofNat 64 o := by
  unfold CodeBlock.target addSignedAddr CodeBlock.resolve
  rw [hs, ha, hx]; rfl

/-! ## `ADRP` and `ADD :lo12:`, not adjacent -/

theorem fetch_adrp {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) {off : Nat}
    {r : RelocEntry} (h : T.relocAt? off = some r) (hk : r.kind = .adrpHi21)
    (hnr : T.relaxableAt off = false) {w : BitVec 32} (hw : T.wordAt off = w)
    (hW : w &&& 0x9f000000#32 = 0x90000000#32) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      some (.adr true (Reg.fromZRBits (w.extractLsb' 0 5))
        (pageOf (T.target pl r) - pageOf (pl.base + BitVec.ofNat 64 off))) := by
  obtain ⟨hal, hlen, hr⟩ := reloc_range hP h
  have ht := relocTarget_nonbranch pl off r (by rw [hk]; decide) (by rw [hk]; decide)
  have hnu : T.undefWeakBranch pl r = false := by
    unfold CodeBlock.undefWeakBranch; rw [text_weak]; rfl
  have h1 : T.relaxedAt pl off = false := by unfold CodeBlock.relaxedAt; rw [hnr]; rfl
  have hprev : (decide (4 ≤ off) && T.relaxedAt pl (off - 4)) = false := by
    by_cases h4 : 4 ≤ off
    · unfold CodeBlock.relaxedAt CodeBlock.relaxableAt
      rw [show off - 4 + 4 = off by omega, h]
      split
      · rename_i r1 r2 e1 e2
        cases e2
        simp [hk]
      · simp
    · simp [h4]
  have hgot : r.kind.isGotOrTlsIe = false := by rw [hk]; rfl
  have hpw : T.patchedWord pl off = adrpWord w (pl.base + BitVec.ofNat 64 off) (T.target pl r) := by
    unfold CodeBlock.patchedWord
    rw [h]
    simp only [h1, hprev, hgot, hnu, ht, hw, Bool.false_and, Bool.false_eq_true, if_false]
    rw [hk]; rfl
  rw [ht, hk] at hr
  rw [fetch_word hP hCL hal hlen, hpw, decode_adrp hW hr]

theorem fetch_addlo {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) {off : Nat}
    {r : RelocEntry} (h : T.relocAt? off = some r) (hk : r.kind = .addLo12)
    (hnr : (decide (4 ≤ off) && T.relaxableAt (off - 4)) = false) {w : BitVec 32}
    (hw : T.wordAt off = w) (hW : w &&& 0xffc00000#32 = 0x91000000#32) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      some (.addSubImm .W64 .ADD (Reg.fromSPBits (w.extractLsb' 0 5))
        (Reg.fromSPBits (w.extractLsb' 5 5)) ((T.target pl r).extractLsb' 0 12) false) := by
  obtain ⟨hal, hlen, _⟩ := reloc_range hP h
  have ht := relocTarget_nonbranch pl off r (by rw [hk]; decide) (by rw [hk]; decide)
  have hnu : T.undefWeakBranch pl r = false := by
    unfold CodeBlock.undefWeakBranch; rw [text_weak]; rfl
  have h1 : T.relaxedAt pl off = false := by
    unfold CodeBlock.relaxedAt CodeBlock.relaxableAt
    rw [h]
    split
    · rename_i r1 r2 e1 e2
      cases e1
      simp [hk]
    · rfl
  have hprev : (decide (4 ≤ off) && T.relaxedAt pl (off - 4)) = false := by
    unfold CodeBlock.relaxedAt
    rw [← Bool.and_assoc, hnr]; rfl
  have hgot : r.kind.isGotOrTlsIe = false := by rw [hk]; rfl
  have hpw : T.patchedWord pl off = lo12Word 0 w (T.target pl r) := by
    unfold CodeBlock.patchedWord
    rw [h]
    simp only [h1, hprev, hgot, hnu, ht, hw, Bool.false_and, Bool.false_eq_true, if_false]
    rw [hk]; rfl
  rw [fetch_word hP hCL hal hlen, hpw, decode_addLo12 hW]

/-! ## The adjacent `ADRP`+`ADD` pair -/

theorem fromZR_ne {n : BitVec 5} (hn : n ≠ 31#5) : Reg.fromZRBits n = .gpr n := by
  simp [Reg.fromZRBits, hn]

theorem fromSP_ne {n : BitVec 5} (hn : n ≠ 31#5) : Reg.fromSPBits n = .gpr n := by
  simp [Reg.fromSPBits, hn]

theorem upd_upd {α : Type} (r : BitVec 5 → α) (i : BitVec 5) (x y : α) :
    upd (upd r i x) i y = upd r i y := by
  funext j; simp only [upd]; split <;> rfl

theorem pageOf_pc (x : BitVec 64) : x &&& 0xfffffffffffff000#64 = pageOf x := rfl

theorem ex_adr (svc : State → State) (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64)
    (sp : BitVec 64) (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128) (page : Bool)
    (d : BitVec 5) (hd : d ≠ 31#5) (off : BitVec 64) :
    execInstWithSvc svc (.adr page (.gpr d) off) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d ((if page then pageOf pc else pc) + off)) sp ps m v := by
  cases page <;> simp [execInstWithSvc, hd, pageOf_pc]

theorem and_1f (w : BitVec 32) : w &&& 0x1f#32 = (w.extractLsb' 0 5).setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

theorem shr5_and_1f (w : BitVec 32) :
    (w >>> 5) &&& 0x1f#32 = (w.extractLsb' 5 5).setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_ushiftRight]
  interval_cases i <;> simp

theorem setWidth5_inj {a b : BitVec 5} (h : a.setWidth 32 = b.setWidth 32) : a = b := by
  have := congrArg (BitVec.setWidth 5) h
  simpa using this

theorem adrp_regs {w1 w2 : BitVec 32} {n : BitVec 5} (e12 : w1 &&& 0x1f#32 = w2 &&& 0x1f#32)
    (e51 : (w2 >>> 5) &&& 0x1f#32 = w1 &&& 0x1f#32) (ne31 : ¬ w1 &&& 0x1f#32 = 0x1f#32)
    (hrd : w1.extractLsb' 0 5 = n) :
    n ≠ 31#5 ∧ w2.extractLsb' 0 5 = n ∧ w2.extractLsb' 5 5 = n := by
  rw [and_1f, and_1f] at e12
  rw [shr5_and_1f, and_1f] at e51
  rw [and_1f, hrd] at ne31
  refine ⟨fun e => ne31 (by rw [e]; rfl), ?_, ?_⟩
  · rw [← hrd]; exact (setWidth5_inj e12).symm
  · rw [← hrd]; exact setWidth5_inj e51

/-! ## GOT accesses -/

/-- The two relocated instructions of a GOT access, in the linker's three shapes. -/
theorem got_site {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) {off : Nat}
    {r1 r2 : RelocEntry} (h1 : T.relocAt? off = some r1) (h2 : T.relocAt? (off + 4) = some r2)
    (hg : T.gotPairAt off = true) {n : BitVec 5} {w1 w2 : BitVec 32}
    (hw1 : T.wordAt off = w1) (hw2 : T.wordAt (off + 4) = w2) (hrd : w1.extractLsb' 0 5 = n) :
    n ≠ 31#5 ∧
    (pl.relax off = true →
      (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some .nop ∧
      (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 (off + 4)) =
        some (.adr false (.gpr n) (T.target pl r1 - (pl.base + BitVec.ofNat 64 (off + 4))))) ∧
    (pl.relax off = false →
      (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
        some (.adr true (.gpr n)
          (pageOf (T.target pl r1) - pageOf (pl.base + BitVec.ofNat 64 off)))) ∧
    (pl.relax off = false → pl.relax (off + 4) = true →
      (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 (off + 4)) =
        some (.addSubImm .W64 .ADD (.gpr n) (.gpr n) ((T.target pl r1).extractLsb' 0 12) false)) ∧
    (pl.relax off = false → pl.relax (off + 4) = false →
      (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 (off + 4)) =
        some (.ldr .W64 .X64 false (.gpr n)
          (.Offset (.gpr n) (T.target pl r1 &&& 0xfff#64)))) := by
  have hg' := hg
  unfold CodeBlock.gotPairAt at hg'
  rw [h1, h2] at hg'
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, hw1, hw2] at hg'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, es⟩, a1⟩, a2⟩, hA⟩, hB⟩, e12⟩, e51⟩, ne31⟩ := hg'
  obtain ⟨hn, rd2, rn2⟩ := adrp_regs e12 e51 ne31 hrd
  have cA : w1 &&& 0x9f000000#32 = 0x90000000#32 := by simpa [isAdrpWord] using hA
  have cB : w2 &&& 0xffc00000#32 = 0xf9400000#32 := by simpa [isLdr64UnsignedWord] using hB
  obtain ⟨hal1, hlen1, hr1⟩ := reloc_range hP h1
  obtain ⟨hal2, hlen2, hr2⟩ := reloc_range hP h2
  have ht1 := relocTarget_nonbranch pl off r1 (by rw [k1]; decide) (by rw [k1]; decide)
  have ht2 := relocTarget_nonbranch pl (off + 4) r2 (by rw [k2]; decide) (by rw [k2]; decide)
  have tt : T.target pl r2 = T.target pl r1 := by unfold CodeBlock.target; rw [es, a1, a2]
  have hnu : ∀ r', T.undefWeakBranch pl r' = false := by
    intro r'; unfold CodeBlock.undefWeakBranch; rw [text_weak]; rfl
  have nr1 : T.relaxableAt off = false := by
    unfold CodeBlock.relaxableAt; rw [h1, h2]; simp [k1]
  have x1 : T.relaxedAt pl off = false := by unfold CodeBlock.relaxedAt; rw [nr1]; rfl
  have x2 : T.relaxedAt pl (off + 4) = false := by
    unfold CodeBlock.relaxedAt CodeBlock.relaxableAt
    rw [h2]
    split
    · rename_i q1 q2 e1 e2
      cases e1
      simp [k2]
    · rfl
  have hprev : (decide (4 ≤ off) && T.relaxedAt pl (off - 4)) = false := by
    by_cases h4 : 4 ≤ off
    · unfold CodeBlock.relaxedAt CodeBlock.relaxableAt
      rw [show off - 4 + 4 = off by omega, h1]
      split
      · rename_i q1 q2 e1 e2
        cases e2
        simp [k1]
      · simp
    · simp [h4]
  have gprev : (decide (4 ≤ off) && (T.gotPairAt (off - 4) && pl.relax (off - 4))) = false := by
    by_cases h4 : 4 ≤ off
    · have : T.gotPairAt (off - 4) = false := by
        unfold CodeBlock.gotPairAt
        rw [show off - 4 + 4 = off by omega, h1]
        split
        · rename_i q1 q2 e1 e2
          cases e2
          simp [k1]
        · rfl
      simp [this]
    · simp [h4]
  have gprev' : (decide (4 ≤ off) && T.gotPairAt (off - 4)) = false := by
    by_cases h4 : 4 ≤ off
    · have : T.gotPairAt (off - 4) = false := by
        unfold CodeBlock.gotPairAt
        rw [show off - 4 + 4 = off by omega, h1]
        split
        · rename_i q1 q2 e1 e2
          cases e2
          simp [k1]
        · rfl
      simp [this]
    · simp [h4]
  have g1 : r1.kind.isGotOrTlsIe = true := by rw [k1]; rfl
  have g2 : r2.kind.isGotOrTlsIe = true := by rw [k2]; rfl
  have pw1 : T.patchedWord pl off = if pl.relax off then nopWord
      else adrpWord w1 (pl.base + BitVec.ofNat 64 off) (T.target pl r1) := by
    unfold CodeBlock.patchedWord
    rw [h1]
    simp only [x1, hprev, g1, hnu, ht1, hw1, hg, Bool.and_assoc, gprev, gprev', Bool.true_and,
      Bool.false_eq_true, if_false, Bool.true_or, Bool.or_false]
    cases pl.relax off
    · simp only [Bool.false_eq_true, if_false]; rw [k1]; rfl
    · simp only [if_true]; rw [k1]; rfl
  have pw2 : T.patchedWord pl (off + 4) =
      if pl.relax off then
        adrWord (adrTemplate w2) (pl.base + BitVec.ofNat 64 (off + 4)) (T.target pl r1)
      else if pl.relax (off + 4) then lo12Word 0 (ldrToAddWord w2) (T.target pl r1)
      else lo12Word 3 w2 (T.target pl r1) := by
    unfold CodeBlock.patchedWord
    rw [h2]
    have e4 : off + 4 - 4 = off := by omega
    have d4 : decide (4 ≤ off + 4) = true := by simp
    simp only [x2, e4, d4, x1, g2, hnu, ht2, tt, hw2, hg, Bool.false_and, Bool.true_and,
      Bool.and_false, Bool.false_eq_true, if_false, Bool.or_true]
    cases pl.relax off
    · cases pl.relax (off + 4)
      · simp only [Bool.false_eq_true, if_false]; rw [k2]; rfl
      · simp only [Bool.false_eq_true, if_false, if_true]; rw [k2]; rfl
    · simp only [if_true]
  have f1 := fetch_word hP hCL hal1 hlen1
  have f2 := fetch_word hP hCL hal2 hlen2
  rw [pw1] at f1
  rw [pw2] at f2
  refine ⟨hn, fun c1 => ?_, fun c1 => ?_, fun c1 c2 => ?_, fun c1 c2 => ?_⟩
  · simp only [c1, if_true] at f1 f2
    rw [decode_nopWord] at f1
    have hrg : AdrInRange (pl.base + BitVec.ofNat 64 (off + 4)) (T.target pl r1) := by
      rw [ht2, k2, tt] at hr2
      simp only [CodeBlock.relocInRange, show off + 4 - 4 = off by omega, show decide (4 ≤ off + 4) = true by simp, hg, c1, Bool.and_self, if_true] at hr2
      exact hr2
    rw [decode_adrRelaxed _ hrg, rd2, fromZR_ne hn] at f2
    exact ⟨f1, f2⟩
  · simp only [c1, Bool.false_eq_true, if_false] at f1
    have hrg : AdrpInRange (pl.base + BitVec.ofNat 64 off) (T.target pl r1) := by
      rw [ht1, k1] at hr1
      simp only [CodeBlock.relocInRange, c1, Bool.and_false, Bool.false_eq_true, if_false] at hr1
      exact hr1
    rw [f1, decode_adrp cA hrg, hrd, fromZR_ne hn]
  · simp only [c1, c2, Bool.false_eq_true, if_false, if_true] at f2
    obtain ⟨q1, q2, q3⟩ := ldrToAdd_class w2
    rw [f2, decode_addLo12 q1, q2, q3, rd2, rn2, fromSP_ne hn]
  · simp only [c1, c2, Bool.false_eq_true, if_false] at f2
    have hrg : Lo12Aligned 3 (T.target pl r1) := by
      rw [ht2, k2, tt] at hr2
      simp only [CodeBlock.relocInRange, show off + 4 - 4 = off by omega, show decide (4 ≤ off + 4) = true by simp, hg, c1, c2, Bool.and_false,
        Bool.false_eq_true, if_false] at hr2
      exact hr2
    rw [f2, decode_ldrLo12 cB _ hrg, rd2, rn2, fromZR_ne hn, fromSP_ne hn]

/-- A GOT access that the linker relaxed (`gotDirect`, for a function of the block always, by
`GotLocalRelaxed`) puts the symbol's address into `xN`. -/
theorem got_direct {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) {off : Nat}
    {r1 r2 : RelocEntry} (h1 : T.relocAt? off = some r1) (h2 : T.relocAt? (off + 4) = some r2)
    (hg : T.gotPairAt off = true) (hd : gotDirect pl off = true) {n : BitVec 5} {w1 w2 : BitVec 32}
    (hw1 : T.wordAt off = w1) (hw2 : T.wordAt (off + 4) = w2) (hrd : w1.extractLsb' 0 5 = n)
    {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
    (hCL : (P pl ex).CodeLoaded m)
    (h : Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 (off + 8))
      (upd r n (T.target pl r1)) sp ps m v) Q) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 off) r sp ps m v) Q := by
  obtain ⟨hn, s1, s2, s3, _⟩ := got_site hP hCL h1 h2 hg hw1 hw2 hrd
  cases c1 : pl.relax off
  · have c2 : pl.relax (off + 4) = true := by
      simpa [gotDirect, c1] using hd
    refine Reach.mk hrun (s2 c1) ?_
    rw [ex_adr _ _ _ _ _ _ _ _ _ _ hn, if_pos rfl, pc4]
    refine Reach.mk hrun (s3 c1 c2) ?_
    rw [ex_add_imm _ _ hn hn, upd_upd, upd_same, pc4]
    have e : pageOf (pl.base + BitVec.ofNat 64 off) +
        (pageOf (T.target pl r1) - pageOf (pl.base + BitVec.ofNat 64 off)) +
        ((T.target pl r1).extractLsb' 0 12).zeroExtend 64 = T.target pl r1 := by
      rw [BitVec.add_comm (pageOf _), BitVec.sub_add_cancel]
      exact page_add_lo _
    rw [e]
    exact h
  · obtain ⟨f1, f2⟩ := s1 c1
    refine Reach.mk hrun f1 ?_
    rw [ex_nop, pc4]
    refine Reach.mk hrun f2 ?_
    rw [ex_adr _ _ _ _ _ _ _ _ _ _ hn, if_neg (by decide), pc4,
      BitVec.add_comm (pl.base + _), BitVec.sub_add_cancel]
    exact h

end AesGcmAllFw

end
end

section
section
/-! # Loads and stores inside owned or read-only byte lists; stack regions

* `memRegion_split`, `memRegion_merge`: stack frames.
* `Readable m a bs`: the bytes of `bs` at `a` are readable and hold `bs` (from `a ↦ₛ bs` or
  `a ↦ᵣ bs`), with `read128_of`, `read64_of`, `read32_of`, `canRead_slice`.
* `sat_write128`, `sat_write64'`: a store inside owned bytes. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllFw

open Arm64 Arm64.Obj
open AesGcmDebian (leBytes)

theorem memRegion_split (a : BitVec 64) (n k : Nat) (hnk : n + k < 2 ^ 64) :
    memRegion a (n + k) ⊢ memRegion a n ∗ memRegion (a + BitVec.ofNat 64 n) k := by
  intro h hh
  obtain ⟨bs, hb⟩ := memRegion_entails_bytes a (n + k) hnk h hh
  obtain ⟨hl, hb⟩ := pure_sepConj_holds.mp hb
  rw [pointsToBytes_split a bs n (by omega)] at hb
  have e1 : (bs.take n).length = n := by simp [hl]
  have e2 : (bs.drop n).length = k := by simp [hl]
  have m1 := bytes_entails_memRegion a (bs.take n)
  have m2 := bytes_entails_memRegion (a + BitVec.ofNat 64 n) (bs.drop n)
  rw [e1] at m1
  rw [e2] at m2
  exact sepConj_mono m1 m2 h hb

theorem memRegion_merge (a b : BitVec 64) (n k : Nat) (hb : b = a + BitVec.ofNat 64 n)
    (hn : n < 2 ^ 64) (hk : k < 2 ^ 64) :
    memRegion a n ∗ memRegion b k ⊢ memRegion a (n + k) := by
  subst hb
  intro h hh
  have h2 := sepConj_mono (memRegion_entails_bytes a n hn)
    (memRegion_entails_bytes (a + BitVec.ofNat 64 n) k hk) h hh
  rw [sepExists_sepConj] at h2
  obtain ⟨bs1, h2⟩ := h2
  dsimp only at h2
  rw [sepConj_comm, sepExists_sepConj] at h2
  obtain ⟨bs2, h2⟩ := h2
  dsimp only at h2
  have h3 : (⌜bs1.length = n⌝ ∗ ⌜bs2.length = k⌝ ∗ (a ↦ₛ bs1) ∗
      ((a + BitVec.ofNat 64 n) ↦ₛ bs2)).holds h := by
    have := Entails.of_eq (P := (⌜bs2.length = k⌝ ∗ ((a + BitVec.ofNat 64 n) ↦ₛ bs2)) ∗
      (⌜bs1.length = n⌝ ∗ (a ↦ₛ bs1)))
      (Q := ⌜bs1.length = n⌝ ∗ ⌜bs2.length = k⌝ ∗ (a ↦ₛ bs1) ∗
      ((a + BitVec.ofNat 64 n) ↦ₛ bs2))
    exact this h h2
  obtain ⟨hl1, h3⟩ := pure_sepConj_holds.mp h3
  obtain ⟨hl2, h3⟩ := pure_sepConj_holds.mp h3
  have := bytes_entails_memRegion a (bs1 ++ bs2)
  rw [pointsToBytes_append, hl1, List.length_append, hl1, hl2] at this
  exact this h h3

/-! ## Reading -/

/-- The bytes at `a` are `bs`, readable and not lazily freed. -/
def Readable (m : Memory) (a : BitVec 64) (bs : List (BitVec 8)) : Prop :=
  ∀ (j : Nat) (hj : j < bs.length), m.read8 (a + BitVec.ofNat 64 j) = bs[j] ∧
    (m.perm (a + BitVec.ofNat 64 j)).r = true ∧ m.isLazyFree (a + BitVec.ofNat 64 j) = false

theorem readable_of_rw {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) : Readable m a bs := by
  intro j hj
  obtain ⟨h1, h2, h3⟩ := sat_bytes_read hs j hj
  exact ⟨h1, by rw [h2]; rfl, h3⟩

theorem add_add_ofNat (a : BitVec 64) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem canRead_slice {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off n : Nat) (hn : off + n ≤ bs.length) : m.canRead (a + BitVec.ofNat 64 off) n = true := by
  refine canRead_of fun i hi => ?_
  rw [add_add_ofNat]
  exact (h (off + i) (by omega)).2

theorem read32_of {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 4 ≤ bs.length) (j : Nat) (hj : j < 4) :
    (m.read32 (a + BitVec.ofNat 64 off)).extractLsb' (8 * j) 8 = bs[off + j]'(by omega) := by
  have e : (m.read32 (a + BitVec.ofNat 64 off)).extractLsb' (8 * j) 8 =
      m.read8 (a + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
    simp only [Memory.read32]
    rw [show ∀ b : BitVec 64, b + 0#64 = b + BitVec.ofNat 64 0 by intro b; rfl]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb']
    interval_cases j <;> interval_cases i <;> simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_append] <;> simp
  rw [e, add_add_ofNat]
  exact (h (off + j) (by omega)).1

/-! ## Writing -/

/-- `bs` with `new` written over it at offset `off`. -/
def splice (bs : List (BitVec 8)) (off : Nat) (new : List (BitVec 8)) : List (BitVec 8) :=
  bs.take off ++ new ++ bs.drop (off + new.length)

theorem leBytes_length {w : Nat} (n : Nat) (v : BitVec w) : (leBytes n v).length = n := by
  simp [leBytes]

theorem leBytes_getElem {w : Nat} (n : Nat) (v : BitVec w) (j : Nat)
    (hj : j < (leBytes n v).length) : (leBytes n v)[j] = v.extractLsb' (8 * j) 8 := by
  simp [leBytes]

end AesGcmAllFw

end
end

section
section
/-! # Entering a contract, calls, and returning

* `internalOk_of` / `publicOk_of`: reduce a judgment to a run from an entry state, with `EnvOk`
  unpacked and the library's read-only data objects (`roData`) held beside the frame.
* `done_of_mkS`: the final state of a run satisfies the judgment.
* `call_entry` / `call_internal`: a call (`bl`, `blr`, or a tail `b`) to a function through its
  contract is one step of the caller.
* `hook_entry`, `call_memcpy`/`call_memset`/`call_memcmp` specs: the same for a hooked external
  function. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllFw

variable {cpu : Arm64.V2.Cpu}

open Arm64 Arm64.Obj AesGcmDebianAll VerifiedLibraries.Musl

/-! ## Judgments -/

/-- The goal of a run: the final state of the subroutine entered at `s0`. -/
def Done {α : Type} (pl : Placement) (spec : Spec α) (x : α) (R : SepProp) (s0 sf : State) : Prop :=
  Returned s0 sf ∧ CallingConventionPreserved s0 sf ∧
    (sf.mem ⊨ spec.post x s0 sf ∗ roData pl ∗ R)

theorem internalOk_of {α : Type} {name : String} {spec : V2.Cpu → Placement → Spec α} (off : Nat)
    (hsym : lookup name opensslDebianAesGcmAllText.symbols = some off)
    (hmem : name ∈ opensslDebianAesGcmAllText.symbols.map Prod.fst)
    (h : ∀ (cpu : V2.Cpu) (pl : Placement) (ex : String → Option (State → State)), EnvOk pl ex →
      ∀ (x : α) (R : SepProp) (s0 : State), s0.pc = pl.base + BitVec.ofNat 64 off →
        s0.status = .Running →
        (s0.mem ⊨ (spec cpu pl).pre x s0 ∗ roData pl ∗ R) →
        (s0.sp &&& 0b1111#64) = 0#64 → (P pl ex).CodeLoaded s0.mem →
        Reach cpu (P pl ex) s0 (Done pl (spec cpu pl) x R s0)) :
    internalOk name spec := by
  refine ⟨hmem, fun cpu pl ex hE => ?_⟩
  unfold V2.subroutine_ok
  intro x R s0 hpc hrun hpre hal
  unfold V2.reaches_outcome
  intro hCL
  have hpre' : s0.mem ⊨ (spec cpu pl).pre x s0 ∗ roData pl ∗ R := by
    have h1 : s0.mem ⊨ (UserSpace.within ((spec cpu pl).pre x s0 ∗ roData pl)) ∗ R := hpre
    have h2 := sat_sep_mono h1 (show UserSpace.within ((spec cpu pl).pre x s0 ∗ roData pl) ⊢
      ((spec cpu pl).pre x s0 ∗ roData pl) from
        SepProp.entails_iff.mpr fun _ hh => hh.1)
    exact Satisfies.of_eq h2 (by simp only [sepConj_assoc])
  obtain ⟨sf, hst, hr, hcc, hpost⟩ := h cpu pl ex hE x R s0 (by rw [hpc, fnAddr_of hsym]) hrun hpre'
    (by simpa [State.spAligned] using hal) hCL
  exact ⟨sf, hst, Or.inl ⟨hr, hcc, Satisfies.of_eq hpost (by simp only [UserSpace.Spec.within, withData, sepConj_assoc])⟩⟩

/-- A return from an abstract state: `pc` the entry `x30`, `sp` and the callee-saved registers
those of entry, and the postcondition in memory. -/
theorem done_of_mkS {α : Type} {pl : Placement} {spec : Spec α} {x : α} {R : SepProp}
    {s0 s1 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} (hrun : s1.status = .Running)
    (hpc : pc = s0.regs.regs 30#5) (hsp : sp = s0.sp)
    (hr : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → r k = s0.regs.regs k)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (v k).truncate 64 = (s0.vregs.regs k).truncate 64)
    (hpost : m ⊨ spec.post x s0 (mkS s1 pc r sp ps m v) ∗ roData pl ∗ R) :
    Done pl spec x R s0 (mkS s1 pc r sp ps m v) := by
  refine ⟨⟨?_, hsp, hrun⟩, ⟨hsp, ?_⟩, hpost⟩
  · rw [mkS_pc, hpc]; rfl
  · have g : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 →
        (mkS s1 pc r sp ps m v).readReg64 (.gpr k) = s0.readReg64 (.gpr k) := by
      intro k h1 h2
      have hk : k ≠ 31#5 := by intro e; subst e; simp at h2
      rw [mkS_readGpr, if_neg hk, readGpr_eq s0 k hk, hr k h1 h2]
    have w : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
        ((mkS s1 pc r sp ps m v).vregs.read k).truncate 64 = (s0.vregs.read k).truncate 64 :=
      fun k h1 h2 => hv k h1 h2
    refine ⟨g _ (by decide) (by decide), g _ (by decide) (by decide), g _ (by decide) (by decide),
      g _ (by decide) (by decide), g _ (by decide) (by decide), g _ (by decide) (by decide),
      g _ (by decide) (by decide), g _ (by decide) (by decide), g _ (by decide) (by decide),
      g _ (by decide) (by decide), g 29#5 (by decide) (by decide), ?_⟩
    simp only [calleeSavedVRegs, VRegFile.calleeSaved]
    rw [w 8#5 (by decide) (by decide), w 9#5 (by decide) (by decide),
      w 10#5 (by decide) (by decide), w 11#5 (by decide) (by decide),
      w 12#5 (by decide) (by decide), w 13#5 (by decide) (by decide),
      w 14#5 (by decide) (by decide), w 15#5 (by decide) (by decide)]

/-! ## Calls -/

/-- The callee-saved registers `x19`–`x29` of `sf` are those of `r`. -/
def KeptRegs (sf : State) (r : BitVec 5 → BitVec 64) : Prop :=
  ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → sf.regs.regs k = r k

theorem kept_of_cs {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64}
    {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128} {sf : State}
    (h : CalleeSavedPreserved (mkS s0 pc r sp ps m v) sf) : KeptRegs sf r := by
  intro k hk1 hk2
  obtain ⟨a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, -⟩ := h
  have g : ∀ j : BitVec 5, j ≠ 31#5 → sf.readReg64 (.gpr j) =
      (mkS s0 pc r sp ps m v).readReg64 (.gpr j) → sf.regs.regs j = r j := by
    intro j hj e
    rw [readGpr_eq sf j hj, mkS_readGpr, if_neg hj] at e
    exact e
  have hk : k = BitVec.ofNat 5 k.toNat := by simp
  generalize hj : k.toNat = j at hk hk1 hk2
  subst hk
  interval_cases j
  · exact g _ (by decide) a19
  · exact g _ (by decide) a20
  · exact g _ (by decide) a21
  · exact g _ (by decide) a22
  · exact g _ (by decide) a23
  · exact g _ (by decide) a24
  · exact g _ (by decide) a25
  · exact g _ (by decide) a26
  · exact g _ (by decide) a27
  · exact g _ (by decide) a28
  · exact g 29#5 (by decide) a29

/-- What a caller knows after a call from the registers `r`, `sp`, `v` with return address
`r 30`: the state `sf` is running at the return address with the callee-saved state restored,
the code still loaded. -/
structure Ret (p : Program) (r : BitVec 5 → BitVec 64) (sp : BitVec 64)
    (v : BitVec 5 → BitVec 128) (sf : State) : Prop where
  running : sf.status = .Running
  pc : sf.pc = r 30#5
  sp : sf.sp = sp
  kept : KeptRegs sf r
  vkept : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
    (sf.vregs.regs k).truncate 64 = (v k).truncate 64
  code : p.CodeLoaded sf.mem

theorem ret_of_outcome {p : Program} {α : Type} {spec : Spec α} {x : α} {F : SepProp}
    {sb : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {sf : State}
    (hpan : ∀ x s s', spec.onPanic x s s' = ⌜False⌝)
    (hexit : ∀ x c s s', spec.onExit x c s s' = ⌜False⌝)
    (hoom : ∀ x s s', spec.onOom x s s' = ⌜False⌝)
    (hout : SubroutineOutcome spec x F (mkS sb pc r sp ps m v) sf)
    (hCL : p.CodeLoaded sf.mem) :
    Ret p r sp v sf ∧ (sf.mem ⊨ spec.post x (mkS sb pc r sp ps m v) sf ∗ F) := by
  rcases hout with ⟨⟨hpcf, hspf, hrunf⟩, ⟨_, hcs⟩, hpost⟩ | ⟨_, hpanc⟩ | ⟨code, _, hex⟩ | ⟨_, hoomc⟩
  rotate_left
  · rw [hpan] at hpanc; exact (sat_false hpanc).elim
  · rw [hexit] at hex; exact (sat_false hex).elim
  · rw [hoom] at hoomc; exact (sat_false hoomc).elim
  refine ⟨⟨hrunf, ?_, hspf, kept_of_cs hcs, ?_, hCL⟩, hpost⟩
  · rw [hpcf]
    show (mkS sb pc r sp ps m v).readReg64 (.gpr 30#5) = r 30#5
    rw [mkS_readGpr, if_neg (by decide)]
  · intro k h1 h2
    have hv := hcs.2.2.2.2.2.2.2.2.2.2.2
    simp only [calleeSavedVRegs, VRegFile.calleeSaved, Prod.mk.injEq] at hv
    obtain ⟨a8, a9, a10, a11, a12, a13, a14, a15⟩ := hv
    have hk : k = BitVec.ofNat 5 k.toNat := by simp
    generalize hj : k.toNat = j at hk h1 h2
    subst hk
    interval_cases j
    · exact a8
    · exact a9
    · exact a10
    · exact a11
    · exact a12
    · exact a13
    · exact a14
    · exact a15

/-- At the entry `tgt` of a function with contract `spec`, with the return address in `r 30` and
caller frame `F`: the callee runs and returns. `hpres` says the callee's run keeps the code loaded
(known for a run of base instructions, v1's `Arm64Facts.steps_codeLoaded_v2`; not proved here for the
v2 extension's instructions). -/
theorem call_entry {α : Type} {cpu : V2.Cpu} {p : Program} (spec : Spec α) {tgt : BitVec 64} (x : α)
    (hOk : V2.subroutine_ok V2.isa cpu p tgt spec)
    (hpan : ∀ x s s', spec.onPanic x s s' = ⌜False⌝)
    (hexit : ∀ x c s s', spec.onExit x c s s' = ⌜False⌝)
    (hoom : ∀ x s s', spec.onOom x s s' = ⌜False⌝)
    {sb : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop} (F : SepProp)
    (hrun : sb.status = .Running) (hal : sp &&& 0b1111#64 = 0#64) (hCL : p.CodeLoaded m)
    (hpres : ∀ sf, V2.Steps V2.isa cpu p (mkS sb tgt r sp ps m v) sf → p.CodeLoaded sf.mem)
    (hpre : m ⊨ spec.pre x (mkS sb tgt r sp ps m v) ∗ F)
    (hcont : ∀ sf : State, Ret p r sp v sf →
      (sf.mem ⊨ spec.post x (mkS sb tgt r sp ps m v) sf ∗ F) → Reach cpu p sf Q) :
    Reach cpu p (mkS sb tgt r sp ps m v) Q := by
  unfold V2.subroutine_ok at hOk
  have h := hOk x F (mkS sb tgt r sp ps m v) rfl hrun hpre
    (by simpa [State.spAligned] using hal)
  unfold V2.reaches_outcome at h
  obtain ⟨sf, hsteps, hout⟩ := h hCL
  refine Reach.steps hsteps ?_
  obtain ⟨h1, h2⟩ := ret_of_outcome hpan hexit hoom hout (hpres sf hsteps)
  exact hcont sf h1 h2

/-- A call to a function of the library through its `internalOk` judgment, at its entry: the
callee's precondition (with `UserSpace.within`) and the read-only data objects, with caller frame
`F`. -/
theorem call_internal {α : Type} {cpu : V2.Cpu} {name : String} {spec : V2.Cpu → Placement → Spec α}
    (x : α)
    (hI : internalOk name spec) {pl : Placement} {ex : String → Option (State → State)}
    (hE : EnvOk pl ex) {off : Nat} (hsym : lookup name opensslDebianAesGcmAllText.symbols = some off)
    (hpan : ∀ x s s', (spec cpu pl).onPanic x s s' = ⌜False⌝)
    (hexit : ∀ x c s s', (spec cpu pl).onExit x c s s' = ⌜False⌝)
    (hoom : ∀ x s s', (spec cpu pl).onOom x s s' = ⌜False⌝)
    {sb : State} {tgt : BitVec 64} (htgt : tgt = pl.base + BitVec.ofNat 64 off)
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop} (F : SepProp)
    (hrun : sb.status = .Running) (hal : sp &&& 0b1111#64 = 0#64)
    (hCL : (P pl ex).CodeLoaded m)
    (hpres : ∀ sf, V2.Steps V2.isa cpu (P pl ex) (mkS sb tgt r sp ps m v) sf →
      (P pl ex).CodeLoaded sf.mem)
    (hpre : m ⊨ UserSpace.within ((spec cpu pl).pre x (mkS sb tgt r sp ps m v) ∗ roData pl) ∗ F)
    (hcont : ∀ sf : State, Ret (P pl ex) r sp v sf →
      (sf.mem ⊨ (spec cpu pl).post x (mkS sb tgt r sp ps m v) sf ∗
        roData pl ∗ F) → Reach cpu (P pl ex) sf Q) :
    Reach cpu (P pl ex) (mkS sb tgt r sp ps m v) Q := by
  have hOk := hI.2 cpu pl ex hE
  rw [fnAddr_of hsym, ← htgt] at hOk
  refine call_entry (UserSpace.Spec.within (withData pl (spec cpu pl))) x hOk hpan hexit hoom F hrun
    hal hCL hpres hpre fun sf h1 h2 => ?_
  exact hcont sf h1 (Satisfies.of_eq h2 (by simp only [UserSpace.Spec.within, withData, sepConj_assoc]))

/-! ## Hooks -/

/-- At the address of the external function `e`, with the return address in `r 30`: the hook runs
and returns through its contract `spec`. -/
theorem hook_entry {α : Type} {pl : Placement} {ex : String → Option (State → State)}
    (hE : EnvOk pl ex) {e : String} (he : e ∈ opensslDebianAesGcmAllText.externs)
    (spec : Spec α) (x : α) (hs : HookSat ex e spec)
    (hpan : ∀ x s s', spec.onPanic x s s' = ⌜False⌝)
    (hexit : ∀ x c s s', spec.onExit x c s s' = ⌜False⌝)
    (hoom : ∀ x s s', spec.onOom x s s' = ⌜False⌝)
    {sb : State} {tgt : BitVec 64} (htgt : tgt = pl.ρ e)
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop} (F : SepProp)
    (hrun : sb.status = .Running) (hal : sp &&& 0b1111#64 = 0#64)
    (hCL : (P pl ex).CodeLoaded m)
    (hpre : m ⊨ spec.pre x (mkS sb tgt r sp ps m v) ∗ F)
    (hcont : ∀ sf : State, Ret (P pl ex) r sp v sf →
      (sf.mem ⊨ spec.post x (mkS sb tgt r sp ps m v) sf ∗ F) → Reach cpu (P pl ex) sf Q) :
    Reach cpu (P pl ex) (mkS sb tgt r sp ps m v) Q := by
  obtain ⟨f, hf, hok⟩ := hs
  obtain ⟨hkf, hsym, hout⟩ := hok x F (mkS sb tgt r sp ps m v) hrun hpre
    (by simpa [State.spAligned] using hal)
  have hat : (P pl ex).externAt? (mkS sb tgt r sp ps m v).pc = some f := by
    rw [mkS_pc, htgt, hook_extern (linkOk hE) e he, hf]
  have hst1 : Steps (P pl ex) (mkS sb tgt r sp ps m v) (f (mkS sb tgt r sp ps m v)) :=
    Steps.step (Step.externHook (by simpa using hrun) hat hkf hsym) (Steps.refl _)
  have hst : V2.Steps V2.isa cpu (P pl ex) (mkS sb tgt r sp ps m v) (f (mkS sb tgt r sp ps m v)) :=
    V2.Steps.step (V2.Step.externHook (by simpa using hrun) hat hkf hsym) (V2.Steps.refl _)
  refine Reach.steps hst ?_
  obtain ⟨h1, h2⟩ := ret_of_outcome hpan hexit hoom hout (codeLoaded_steps hst1 hCL)
  exact hcont _ h1 h2

end AesGcmAllFw

end
end

section
section
/-! # One lemma per vector instruction shape, on abstract states `mkS`

Vector results are stated through `lo`, `hi` (the 64-bit halves), `pm` (the 64 × 64 carry-less
product) and `rev64`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllFw

open Arm64 Arm64.Obj

/-- Low 64 bits. -/
def lo (v : BitVec 128) : BitVec 64 := v.extractLsb' 0 64
/-- High 64 bits. -/
def hi (v : BitVec 128) : BitVec 64 := v.extractLsb' 64 64
/-- The `PMULL` product. -/
def pm (a b : BitVec 64) : BitVec 128 := polyMul 64 a b

/-- `REV64` on one doubleword, 8-bit elements (as the semantics computes it). -/
def revD (d : BitVec 64) : BitVec 64 := Id.run do
  let mut acc : BitVec 64 := 0#64
  let m64 : BitVec 64 := (1#64 <<< 8) - 1#64
  for i in [0:8] do
    let elem := (d >>> (i * 8)) &&& m64
    acc := acc ||| (elem <<< ((8 - 1 - i) * 8))
  return acc

theorem lo_append (a b : BitVec 64) : lo (a ++ b) = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [lo, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi']

theorem hi_append (a b : BitVec 64) : hi (a ++ b) = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [hi, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi']

theorem hi_lo_self (y : BitVec 128) : hi y ++ lo y = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [lo, hi, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h : i < 64
  · simp [h]
  · simp [h, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega]

theorem trunc64_eq_lo (v : BitVec 128) : v.truncate 64 = lo v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [lo, hi]

theorem ext8_eq (vm vn : BitVec 128) : ((vm ++ vn) >>> (8 * 8)).truncate 128 = lo vm ++ hi vn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, lo, hi, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

/-! ## Loads and stores of vector registers

`LD1`/`ST1` of 1–4 `Q` registers, without and with post-increment by the transfer size
(`rm = 31`), and `LDR`/`STR`/`LDP`/`STP` of `Q` registers. -/

end exec

end AesGcmAllFw

end
end

section
section
/-! # The three input/output modes of the contracts (`ioPre`, `ioPost`) -/

set_option autoImplicit false

namespace AesGcmAllFw

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmDebian

end AesGcmAllFw

end
end

section
section
/-! # Abstract states with `RegFile` / `VRegFile` (the pilot's style), over the framework

`mkS s0 pc m ps rf vf` is the entry state `s0` with `pc`, memory, flags, general and vector
registers replaced; `Reach cpu pl ex Q s`: from `s` the placed program reaches a state satisfying `Q`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmPort

variable {cpu : Arm64.V2.Cpu}

open Arm64 Arm64.Obj AesGcmDebian
open AesGcmAllFw (P)

/-! ## Abstract states -/

/-- The abstract state: `s0` with `pc`, memory, flags and both register files replaced. -/
def mkS (s0 : State) (pc : BitVec 64) (m : Memory) (ps : PState) (rf : RegFile) (vf : VRegFile) :
    State :=
  { s0 with pc := pc, mem := m, pstate := ps, regs := rf, vregs := vf }

section
variable (s0 : State) (pc : BitVec 64) (m : Memory) (ps : PState) (rf : RegFile) (vf : VRegFile)

@[simp] theorem mkS_mem : (mkS s0 pc m ps rf vf).mem = m := rfl
@[simp] theorem mkS_pc : (mkS s0 pc m ps rf vf).pc = pc := rfl
@[simp] theorem mkS_sp : (mkS s0 pc m ps rf vf).sp = s0.sp := rfl
@[simp] theorem mkS_status : (mkS s0 pc m ps rf vf).status = s0.status := rfl
@[simp] theorem mkS_pstate : (mkS s0 pc m ps rf vf).pstate = ps := rfl
@[simp] theorem mkS_vregs : (mkS s0 pc m ps rf vf).vregs = vf := rfl
@[simp] theorem mkS_regs : (mkS s0 pc m ps rf vf).regs = rf := rfl

end

end AesGcmPort

end
end

section
section
/-! # One `Reach` transformer per instruction shape

Each `r_*` lemma reduces `Reach` at an abstract state to `Reach` at its successor, with the new
register value in a clean form (vector results through `Ghash.lo`/`hi`/`pm`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmPort

open Arm64 Arm64.Obj
open AesGcmAllFw (P lo hi pm revD trunc64_eq_lo ext8_eq)

variable {cpu : Arm64.V2.Cpu} {pl : Placement} {ex : String → Option (State → State)} {Q : State → Prop} {s0 : State} {pc : BitVec 64} {m : Memory}
  {ps : PState} {rf : RegFile} {vf : VRegFile}


/-! ## Vector moves -/


/-! ## General-register steps of `aes_v8_encrypt` -/

/-! ## Naming values and reading register files -/

@[simp] theorem vread_write_same (vf : VRegFile) (i : BitVec 5) (v : BitVec 128) :
    (vf.write i v).read i = v := by simp [VRegFile.read, VRegFile.write]

@[simp] theorem vread_write_ne (vf : VRegFile) {i j : BitVec 5} (v : BitVec 128) (h : j ≠ i) :
    (vf.write i v).read j = vf.read j := by simp [VRegFile.read, VRegFile.write, h]

@[simp] theorem gread_write_same (rf : RegFile) (i : BitVec 5) (v : BitVec 64) :
    (rf.write i v).read i = v := by simp [RegFile.read, RegFile.write]

@[simp] theorem gread_write_ne (rf : RegFile) {i j : BitVec 5} (v : BitVec 64) (h : j ≠ i) :
    (rf.write i v).read j = rf.read j := by simp [RegFile.read, RegFile.write, h]

/-- Keeps the names that the `open … (…)` lines list reachable when a solution is pruned. -/
instance portKeep : Inhabited Unit :=
  have _ := (@AesGcmAllFw.lo, @AesGcmAllFw.hi, @AesGcmAllFw.pm, @AesGcmAllFw.revD)
  have _ := @AesGcmAllFw.trunc64_eq_lo
  have _ := @AesGcmAllFw.ext8_eq
  have _ := @AesGcmAllFw.lo_append
  have _ := @AesGcmAllFw.hi_append
  have _ := @AesGcmAllFw.hi_lo_self
  ⟨()⟩

end AesGcmPort

end
end

section
section
/-! # Bytes of 128-bit values: memory loads, byte reversal, SP 800-38D block conversion -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmPort

open Arm64 Arm64.Obj AesGcmDebian
open AesGcmAllFw (lo hi revD lo_append hi_append)

end AesGcmPort

end
end

section
section
/-! # The shared stepping library for Debian's AArch64 AES-GCM (everything)

Import this module, or the parts: `MkS` (abstract states), `Exec` (`Reach`, loop rules),
`Program` (environment, hooks, fetch through code slices), `Int` / `Vec` (instruction lemmas),
`Reloc` (relocated instructions), `Mem` (loads and stores in owned bytes), `Call` (judgments,
calls, hooks). Namespace `AesGcmAllFw` (heap and separation-logic lemmas are in `Arm64`). -/

end
end

section
section
/-! # The code of `OPENSSL_cpuid_setup` (text offset `0x10800`, 194 words) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllStartup

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw

def WS : List (BitVec 32) := [
  0xd503245f#32, 0x90000001#32, 0xb9400020#32, 0x34000160#32, 0xd2800000#32, 0xd2800001#32, 0xd2800002#32, 0xd2800003#32,
  0xd2800004#32, 0xd2800005#32, 0xd2800006#32, 0xd2800010#32, 0xd2800011#32, 0xd65f03c0#32, 0xd503233f#32, 0xa9be7bfd#32,
  0x52800022#32, 0x90000000#32, 0x910003fd#32, 0x91000000#32, 0xf9000bf3#32, 0x90000013#32, 0xf9400273#32, 0xb9000022#32,
  0xb900027f#32, 0x94000000#32, 0xb4000240#32, 0x52800002#32, 0xd2800001#32, 0x94000000#32, 0xb9000260#32, 0xf9400bf3#32,
  0xa8c27bfd#32, 0xd50323bf#32, 0xd2800000#32, 0xd2800001#32, 0xd2800002#32, 0xd2800003#32, 0xd2800004#32, 0xd2800005#32,
  0xd2800006#32, 0xd2800010#32, 0xd2800011#32, 0xd65f03c0#32, 0xd2800200#32, 0x94000000#32, 0x370808e0#32, 0xd2800200#32,
  0x94000000#32, 0x36b00080#32, 0xb9400260#32, 0x32130000#32, 0xb9000260#32, 0xd2800340#32, 0x94000000#32, 0x36080080#32,
  0xb9400260#32, 0x32120000#32, 0xb9000260#32, 0xd2800340#32, 0x94000000#32, 0x36800080#32, 0xb9400260#32, 0x32180000#32,
  0xb9000260#32, 0xb9400260#32, 0x373805c0#32, 0xb9400260#32, 0x360001e0#32, 0x90000001#32, 0xf9400021#32, 0x529ff603#32,
  0x72bfe1e3#32, 0x529a1002#32, 0x72a821e2#32, 0xb9400021#32, 0x0a030021#32, 0x6b02003f#32, 0x540000a1#32, 0x90000001#32,
  0xf9400021#32, 0x52800022#32, 0xb9000022#32, 0x365ff980#32, 0x90000001#32, 0xf9400021#32, 0x529a8003#32, 0x72a821e3#32,
  0x1103c062#32, 0x51018046#32, 0x529a9205#32, 0xb9400024#32, 0x72ada1e5#32, 0x121c6c81#32, 0x12086c21#32, 0x6b03003f#32,
  0x1a9f17e3#32, 0x6b02003f#32, 0x1a9f17e2#32, 0x7100007f#32, 0x7a460024#32, 0x7a451024#32, 0x7a401840#32, 0x54000940#32,
  0x7100007f#32, 0x7a400840#32, 0x54000660#32, 0x52820001#32, 0x72a00021#32, 0x2a010000#32, 0xb9000260#32, 0x17ffffb0#32,
  0x94000000#32, 0x90000001#32, 0xf9400021#32, 0xb9000020#32, 0x17ffffcf#32, 0xd2800200#32, 0x94000000#32, 0xb9400261#32,
  0xf27d001f#32, 0x528000a3#32, 0x32000022#32, 0x2a030021#32, 0x1a821021#32, 0xf27c001f#32, 0x321b0022#32, 0x1a811041#32,
  0xb9000261#32, 0x36280060#32, 0x321d0021#32, 0xb9000261#32, 0x36300080#32, 0xb9400261#32, 0x321c0021#32, 0xb9000261#32,
  0x36980080#32, 0xb9400261#32, 0x32160021#32, 0xb9000261#32, 0x36a80080#32, 0xb9400261#32, 0x321a0021#32, 0xb9000261#32,
  0x36580080#32, 0xb9400261#32, 0x32190021#32, 0xb9000261#32, 0x36900080#32, 0xb9400261#32, 0x32170021#32, 0xb9000261#32,
  0x368ff2e0#32, 0xb9400260#32, 0x32150000#32, 0xb9000260#32, 0x17ffff93#32, 0x53187c82#32, 0x7103005f#32, 0x54fff980#32,
  0x32140000#32, 0xb9000260#32, 0x52805200#32, 0xb9400262#32, 0x72ac21e0#32, 0x6b00003f#32, 0x54000100#32, 0x540001c9#32,
  0x11030000#32, 0x6b00003f#32, 0x54000248#32, 0x5100c400#32, 0x6b00003f#32, 0x54ffee49#32, 0x32110042#32, 0xb9000262#32,
  0x17ffff6f#32, 0x53187c85#32, 0x710300bf#32, 0x54fffde1#32, 0x17ffffb4#32, 0x51010000#32, 0x6b00003f#32, 0x54fffe89#32,
  0x1100c000#32, 0x6b00003f#32, 0x54fffe80#32, 0x17ffff64#32, 0x121b6884#32, 0x1100c000#32, 0x12086c84#32, 0x6b00009f#32,
  0x54fffdc0#32, 0x17ffff5e#32]

theorem slS : Slice 67584 WS := by unfold Slice WS; decide +kernel

end AesGcmAllStartup

end
end

section
section
/-! # 32-bit loads and stores with a `:lo12:` relocation (`R_AARCH64_LDST32_ABS_LO12_NC`) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllStartup

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw

theorem decode_ldst32 (w : BitVec 32) (opc : BitVec 2) (A : BitVec 32)
    (hK : w &&& 0xffc00000#32 = A) (hA : A = 0xb9000000#32 ∨ A = 0xb9400000#32)
    (hopc : w.extractLsb' 22 2 = opc) :
    decode w = mkLoadStoreInst 2 opc.toNat (Reg.fromZRBits (w.extractLsb' 0 5))
      (.Offset (Reg.fromSPBits (w.extractLsb' 5 5)) (((w.extractLsb' 10 12).zeroExtend 64) <<< 2)) := by
  have hK' : w &&& 0xff800000#32 = 0xb9000000#32 := by
    have : w &&& 0xff800000#32 = (w &&& 0xffc00000#32) &&& 0xff800000#32 := by
      rw [BitVec.and_assoc]; rfl
    rw [this, hK]; rcases hA with rfl | rfl <;> decide
  rw [decode]
  simp (config := {maxSteps := 4000000}) (disch := decide) only [beq_false_of_mask hK',
    beq_false_of_mask' hK', Bool.false_and, Bool.or_false, if_false, Bool.false_eq_true]
  have hb := fun i => (show (w.getLsbD i && (0xff800000#32 : BitVec 32).getLsbD i) = _ by
    rw [← BitVec.getLsbD_and, hK'])
  have hc : (w &&& 0x3f000000#32 == 0x39000000#32) = true := by
    simp only [beq_iff_eq]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have := hb i
    simp only [BitVec.getLsbD_and] at this ⊢
    interval_cases i <;> simp_all
  have e30 : BitVec.extractLsb' 30 2 w = 2#2 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have := hb (30 + i)
    simp only [BitVec.getLsbD_extractLsb'] at this ⊢
    interval_cases i <;> simp_all
  rw [if_pos hc, e30, hopc]
  rfl

/-- The patched word of a `:lo12:` 32-bit access decodes to the access at offset `Tg &&& 0xfff`. -/
theorem decode_lo12w (W : BitVec 32) (opc : BitVec 2) (A : BitVec 32)
    (hK : W &&& 0xffc00000#32 = A) (hA : A = 0xb9000000#32 ∨ A = 0xb9400000#32)
    (hopc : W.extractLsb' 22 2 = opc) (Tg : BitVec 64) (hal : Lo12Aligned 2 Tg) :
    decode (lo12Word 2 W Tg) = mkLoadStoreInst 2 opc.toNat (Reg.fromZRBits (W.extractLsb' 0 5))
      (.Offset (Reg.fromSPBits (W.extractLsb' 5 5)) (Tg &&& 0xfff#64)) := by
  have hm : lo12Word 2 W Tg &&& 0xffc00000#32 = A := by
    rw [← hK]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lo12Word, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp
  have r0 : (lo12Word 2 W Tg).extractLsb' 0 5 = W.extractLsb' 0 5 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lo12Word, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp
  have r5 : (lo12Word 2 W Tg).extractLsb' 5 5 = W.extractLsb' 5 5 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lo12Word, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp
  have r22 : (lo12Word 2 W Tg).extractLsb' 22 2 = opc := by
    rw [← hopc]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lo12Word, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp
  have himm : ((lo12Word 2 W Tg).extractLsb' 10 12).zeroExtend 64 <<< 2 = Tg &&& 0xfff#64 := by
    have hz : ∀ i, i < 2 → Tg.getLsbD i = false := by
      intro i hi
      have := congrArg (fun x => x.getLsbD i) hal
      simp only [lo12AlignMask, BitVec.getLsbD_and, BitVec.getLsbD_zero] at this
      interval_cases i <;> simp_all
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lo12Word, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight]
    interval_cases i <;> simp <;> (try simp only [← BitVec.getLsbD_eq_getElem]) <;>
      exact hz _ (by omega)
  rw [decode_ldst32 _ opc A hm hA r22, r0, r5, himm]

/-- Fetch of a 32-bit load or store with a `:lo12:` relocation (no preceding relaxable pair). -/
theorem fetch_lo12w {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) {off : Nat}
    {r : RelocEntry} (h : T.relocAt? off = some r) (hk : r.kind = .ldst32Lo12)
    (hnr : (decide (4 ≤ off) && T.relaxableAt (off - 4)) = false) {w : BitVec 32}
    (hw : T.wordAt off = w) (opc : BitVec 2) (A : BitVec 32)
    (hK : w &&& 0xffc00000#32 = A) (hA : A = 0xb9000000#32 ∨ A = 0xb9400000#32)
    (hopc : w.extractLsb' 22 2 = opc) {ins : Instr}
    (hins : mkLoadStoreInst 2 opc.toNat (Reg.fromZRBits (w.extractLsb' 0 5))
      (.Offset (Reg.fromSPBits (w.extractLsb' 5 5)) (T.target pl r &&& 0xfff#64)) = some ins) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some ins := by
  obtain ⟨hal, hlen, hr⟩ := reloc_range hP h
  have ht := relocTarget_nonbranch pl off r (by rw [hk]; decide) (by rw [hk]; decide)
  have hnu : T.undefWeakBranch pl r = false := by
    unfold CodeBlock.undefWeakBranch; rw [text_weak]; rfl
  have h1 : T.relaxedAt pl off = false := by
    unfold CodeBlock.relaxedAt CodeBlock.relaxableAt
    rw [h]
    split
    · rename_i r1 r2 e1 e2
      cases e1
      simp [hk]
    · rfl
  have hprev : (decide (4 ≤ off) && T.relaxedAt pl (off - 4)) = false := by
    unfold CodeBlock.relaxedAt
    rw [← Bool.and_assoc, hnr]; rfl
  have hgot : r.kind.isGotOrTlsIe = false := by rw [hk]; rfl
  have hpw : T.patchedWord pl off = lo12Word 2 w (T.target pl r) := by
    unfold CodeBlock.patchedWord
    rw [h]
    simp only [h1, hprev, hgot, hnu, ht, hw, Bool.false_and, Bool.false_eq_true, if_false]
    rw [hk]; rfl
  rw [ht, hk] at hr
  rw [fetch_word hP hCL hal hlen, hpw, decode_lo12w w opc A hK hA hopc _ hr, hins]

end AesGcmAllStartup

end
end

section
section
/-! # `OPENSSL_cpuid_setup`: the states between segments

Inside the function (after the prologue at `0x38`–`0x60`) the frame is `T = sp0 - 32` with the frame
record at `T`, `x19` saved at `T + 16` and `x19 = &OPENSSL_armcap_P`. `At … k rr mm c e s` says that `s`
runs at text offset `0x10800 + k` in that frame with the four `armcap.c` words `(1, rr, mm, c)`, the
4096 bytes of stack below `T` (`memRegion (sp0 - 4128) 4096`), `errno = e` at `ea`, and the rest `H`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllStartup

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw

/-- The function's text offset. -/
abbrev F0 : Nat := 67584

/-- The saved registers of the frame: `x29`, `x30` at `sp0 - 32`, `x19` at `sp0 - 16`, and the
unused slot at `sp0 - 8`. -/
def Sav (s0 : State) : SepProp :=
  ((s0.sp - 32#64) ↦₆₄ s0.regs.regs 29#5) ∗ ((s0.sp - 24#64) ↦₆₄ s0.regs.regs 30#5) ∗
    ((s0.sp - 16#64) ↦₆₄ s0.regs.regs 19#5) ∗ memRegion (s0.sp - 8#64) 8

/-- The state at offset `k` of `OPENSSL_cpuid_setup` inside its frame (see the module doc). -/
structure At (pl : Placement) (ex : String → Option (State → State)) (s0 : State) (ea : BitVec 64)
    (H : SepProp) (k : Nat) (rr mm c e : BitVec 32) (s : State) : Prop where
  run : s.status = .Running
  pc : s.pc = pl.base + BitVec.ofNat 64 (F0 + k)
  sp : s.sp = s0.sp - 32#64
  x19 : s.regs.regs 19#5 = pl.ρ "OPENSSL_armcap_P"
  x29 : s.regs.regs 29#5 = s0.sp - 32#64
  kept : ∀ j : BitVec 5, 20 ≤ j.toNat → j.toNat < 29 → s.regs.regs j = s0.regs.regs j
  vk : ∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat < 16 →
    (s.vregs.regs j).truncate 64 = (s0.vregs.regs j).truncate 64
  al : (s0.sp &&& 0b1111#64) = 0#64
  code : (P pl ex).CodeLoaded s.mem
  mem : s.mem ⊨ armcapWords pl 1#32 rr mm c ∗ memRegion (s0.sp - 4128#64) 4096 ∗
    Glibc.errnoAt ea e ∗ H

/-! ## What the code computes -/

/-- The capability bits of the `HWCAP_ASIMD` block (`0x1d4`–`0x270`) on the `AT_HWCAP` word `h`:
`0` when bit 1 of `h` is clear. -/
def capA (h : BitVec 64) : BitVec 32 :=
  if h.getLsbD 1 then
    bitIf true 0 ||| bitIf (h.getLsbD 3) 2 ||| bitIf (h.getLsbD 4) 5 ||| bitIf (h.getLsbD 5) 3 |||
      bitIf (h.getLsbD 6) 4 ||| bitIf (h.getLsbD 19) 10 ||| bitIf (h.getLsbD 21) 6 |||
      bitIf (h.getLsbD 11) 7 ||| bitIf (h.getLsbD 18) 9 ||| bitIf (h.getLsbD 17) 11
  else 0#32

/-- The value of `OPENSSL_arm_midr` after `0x104`–`0x108`: the low 32 bits of `MIDR_EL1` when `c`
has bit 7. -/
def midrVal (cpu : V2.Cpu) (c : BitVec 32) : BitVec 32 :=
  if c.getLsbD 7 then cpu.midr.truncate 32 else 0#32

/-- The value of `OPENSSL_armv8_rsa_neonized` after `0x10c`–`0x148`. -/
def rsaVal (m c : BitVec 32) : BitVec 32 :=
  if c.getLsbD 0 && (isModel m 0x41 0xd08 || isModel m 0x41 0xd0c) then 1#32 else 0#32

end AesGcmAllStartup

end
end

section
section
/-! # Helpers for the `gcm128.c` proofs (prover A): stack cells, fields, extra instructions -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcm128.A

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebianAll AesGcmDebian
variable {cpu : Arm64.V2.Cpu}

/-! ## Stack cells (copied from `AesGcmDebianUpdate/Sep`) -/

theorem eight_bytes (l : List (BitVec 8)) (hl : l.length = 8) : ∃ v : BitVec 64, unpack64 v = l := by
  match l, hl with
  | [b0, b1, b2, b3, b4, b5, b6, b7], _ =>
    refine ⟨b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0, ?_⟩
    simp only [unpack64, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
      interval_cases i <;> simp

theorem region_cell (a : BitVec 64) : memRegion a 8 ⊢ ∃∗ v : BitVec 64, a ↦₆₄ v := by
  intro h hh
  obtain ⟨bs, hb⟩ := memRegion_entails_bytes a 8 (by omega) h hh
  obtain ⟨hl, hb⟩ := pure_sepConj_holds.mp hb
  obtain ⟨v, hv⟩ := eight_bytes bs hl
  refine ⟨v, ?_⟩
  show (a ↦₆₄ v).holds h
  rw [pointsTo64_eq_bytes, hv]; exact hb

theorem cell_region (a v : BitVec 64) : (a ↦₆₄ v) ⊢ memRegion a 8 := by
  rw [pointsTo64_eq_bytes]
  have := bytes_entails_memRegion a (unpack64 v)
  rwa [unpack64_length] at this

/-- Take the first 8 bytes of a region as a cell. -/
theorem sat_cell {m : Memory} {a b : BitVec 64} {n k : Nat} {F : SepProp}
    (h : m ⊨ memRegion a n ∗ F) (hn : n = 8 + k) (hk : n < 2 ^ 64) (hb : b = a + 8#64) :
    ∃ v : BitVec 64, m ⊨ memRegion b k ∗ (a ↦₆₄ v) ∗ F := by
  subst hn hb
  have h1 := sat_sep_mono h (memRegion_split a 8 k hk)
  have h2 := sat_sep_mono (Satisfies.of_eq h1
    (Q := memRegion a 8 ∗ (memRegion (a + BitVec.ofNat 64 8) k ∗ F)) (by ac_rfl)) (region_cell a)
  rw [sepExists_sepConj, sat_sepExists] at h2
  obtain ⟨v, h2⟩ := h2
  exact ⟨v, Satisfies.of_eq h2 (by ac_rfl)⟩


/-! ## Stores to pairs of cells -/


/-! ## Little-endian fields and slices -/

/-! ## Carving a slice out of owned bytes -/


/-! ## Narrow stores -/

theorem sat_write8 {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) (off : Nat) (h : off < bs.length) (b : BitVec 8) :
    m.canWrite (a + BitVec.ofNat 64 off) 1 = true ∧
    m.write8 (a + BitVec.ofNat 64 off) b ⊨ (a ↦ₛ bs.set off b) ∗ F := by
  refine ⟨canWrite_of fun i hi => ?_, sat_bytes_write hs off h b⟩
  have := (sat_bytes_read hs off h).2.1
  have e : i = 0 := by omega
  subst e
  simpa using this

theorem set4_eq_splice (bs : List (BitVec 8)) (off : Nat) (h : off + 4 ≤ bs.length)
    (a b c d : BitVec 8) :
    (((bs.set off a).set (off + 1) b).set (off + 2) c).set (off + 3) d =
      splice bs off [a, b, c, d] := by
  apply List.ext_getElem
  · simp [splice]; omega
  · intro i h1 h2
    simp only [splice, List.getElem_set, List.getElem_append, List.getElem_take, List.getElem_drop,
      List.length_append, List.length_take, List.length_cons, List.length_nil,
      Nat.min_eq_left (show off ≤ bs.length by omega)]
    by_cases h3 : i < off
    · simp [h3, show i < off + 4 by omega, show off + 3 ≠ i by omega, show off + 2 ≠ i by omega,
        show off + 1 ≠ i by omega, show off ≠ i by omega]
    · by_cases h4 : i < off + 4
      · have : i = off ∨ i = off + 1 ∨ i = off + 2 ∨ i = off + 3 := by omega
        rcases this with e | e | e | e <;> subst e <;> simp
      · simp [h3, h4, show off + 3 ≠ i by omega, show off + 2 ≠ i by omega,
          show off + 1 ≠ i by omega, show off ≠ i by omega,
          show off + (0 + 1 + 1 + 1 + 1) + (i - (off + (0 + 1 + 1 + 1 + 1))) = i by omega]

theorem sat_write32 {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) (off : Nat) (h : off + 4 ≤ bs.length) (w : BitVec 32) :
    m.canWrite (a + BitVec.ofNat 64 off) 4 = true ∧
    m.write32 (a + BitVec.ofNat 64 off) w ⊨ (a ↦ₛ splice bs off (leBytes 4 w)) ∗ F := by
  have e : leBytes 4 w = [w.extractLsb' 0 8, w.extractLsb' 8 8, w.extractLsb' 16 8,
      w.extractLsb' 24 8] := by simp [leBytes, List.range_succ]
  refine ⟨canWrite_of fun i hi => ?_, ?_⟩
  · rw [add_add_ofNat]; exact (sat_bytes_read hs (off + i) (by omega)).2.1
  have s0 := (sat_write8 hs off (by omega) (w.extractLsb' 0 8)).2
  have s1 := (sat_write8 s0 (off + 1) (by simp; omega) (w.extractLsb' 8 8)).2
  have s2 := (sat_write8 s1 (off + 2) (by simp; omega) (w.extractLsb' 16 8)).2
  have s3 := (sat_write8 s2 (off + 3) (by simp; omega) (w.extractLsb' 24 8)).2
  rw [set4_eq_splice _ _ h, ← e] at s3
  simp only [Memory.write32, show a + BitVec.ofNat 64 off + 0#64 = a + BitVec.ofNat 64 off from
      BitVec.add_zero _,
    show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
    show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl,
    show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, add_add_ofNat]
  exact s3

/-! ## Extra instructions -/

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_cbzW (nz : Bool) (t : BitVec 5) (ht : t ≠ 31#5) (off : BitVec 64) :
    execInstWithSvc svc (.cbz .W32 nz (.gpr t) off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if (decide ((r t).truncate 32 = 0#32) != nz) = true then pc + off else pc + 4#64)
        r sp ps m v := by
  have e : (BitVec.setWidth 64 (BitVec.setWidth 32 (r t)) = 0#64) ↔ (r t).truncate 32 = 0#32 := by
    simp only [← BitVec.toNat_inj, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat]
    omega
  by_cases h : (r t).truncate 32 = 0#32 <;> cases nz <;>
    simp [execInstWithSvc, State.readReg, State.readReg32, ht, e, h]

theorem ex_ldrw (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hr : m.canRead (r n + off) 4 = true) :
    execInstWithSvc svc (.ldr .W32 .W32 false (.gpr t) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r t ((m.read32 (r n + off)).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ht, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_strw (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hw : m.canWrite (r n + off) 4 = true) :
    execInstWithSvc svc (.str .W32 (.gpr t) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write32 (r n + off) ((r t).truncate 32)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw, ht, hn,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_add_imm32 (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W32 .ADD (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64)
        (upd r d (((r n).truncate 32 + imm.zeroExtend 32).zeroExtend 64)) sp ps m v := by
  have e : ∀ x y : BitVec 32, (AddWithCarry32 x y false).1 = x + y := by
    intro x y
    apply BitVec.eq_of_toNat_eq
    simp [AddWithCarry32, BitVec.toNat_setWidth]
    omega
  have e2 : (imm.zeroExtend 64).truncate 32 = imm.zeroExtend 32 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth]
  simp [execInstWithSvc, evalAddSub, State.readReg, State.readReg32, State.writeReg, e, hd, hn]
  try rw [← e2]; rfl

theorem ex_tbz32 (t : BitVec 5) (ht : t ≠ 31#5) (bit : Nat) (off : BitVec 64) :
    execInstWithSvc svc (.tbz .W32 false (.gpr t) bit off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if (r t).getLsbD bit = false then pc + off else pc + 4#64) r sp ps m v := by
  cases h : (r t).getLsbD bit <;> simp [execInstWithSvc, ht, h]

end exec

/-! ## Runs of `mov xk, #0` -/

theorem zero_run {pl : Placement} {ex : String → Option (State → State)} {s0 : State}
    {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop}
    (hrun : s0.status = .Running) (ks : List (BitVec 5)) :
    ∀ (off : Nat) (r : BitVec 5 → BitVec 64),
      (∀ j (h : j < ks.length), ks[j] ≠ 31#5 ∧
        (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 (off + 4 * j)) =
          some (.moveWide .W64 .MOVZ (.gpr ks[j]) 0x0000#16 0)) →
      (∀ r' : BitVec 5 → BitVec 64, (∀ k, k ∉ ks → r' k = r k) →
        Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 (off + 4 * ks.length)) r' sp ps m v) Q) →
      Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 off) r sp ps m v) Q := by
  induction ks with
  | nil =>
    intro off r _ h
    exact h r (fun _ _ => rfl)
  | cons k ks ih =>
    intro off r hf h
    have h0 := hf 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.mul_zero, Nat.add_zero] at h0
    refine Reach.mk hrun h0.2 ?_
    rw [ex_movz64 _ h0.1, pc4]
    refine ih (off + 4) _ (fun j hj => ?_) (fun r' hr' => ?_)
    · have := hf (j + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at this
      rwa [show off + 4 + 4 * j = off + 4 * (j + 1) by omega]
    · rw [show off + 4 + 4 * ks.length = off + 4 * (k :: ks).length by simp; omega]
      refine h r' (fun j hj => ?_)
      simp only [List.mem_cons, not_or] at hj
      rw [hr' j hj.2, upd_ne _ _ hj.1]

/-! ## Saved register pairs in a stack region -/

theorem carve_pair {m : Memory} {a : BitVec 64} {n : Nat} {F : SepProp}
    (h : m ⊨ memRegion a n ∗ F) (off k : Nat) (hn : n = off + 16 + k) (hk : n < 2 ^ 64) :
    ∃ u w : BitVec 64, m ⊨ ((a + BitVec.ofNat 64 off) ↦₆₄ u) ∗
      ((a + BitVec.ofNat 64 (off + 8)) ↦₆₄ w) ∗ memRegion a off ∗
      memRegion (a + BitVec.ofNat 64 (off + 16)) k ∗ F := by
  subst hn
  have h1 := sat_sep_mono h (show memRegion a (off + 16 + k) ⊢ _ from by
    rw [show off + 16 + k = off + (16 + k) by omega]
    exact memRegion_split a off (16 + k) (by omega))
  have h2 : m ⊨ memRegion (a + BitVec.ofNat 64 off) (16 + k) ∗ (memRegion a off ∗ F) :=
    Satisfies.of_eq h1 (by ac_rfl)
  obtain ⟨u, h3⟩ := sat_cell (b := a + BitVec.ofNat 64 (off + 8)) (k := 8 + k) h2
    (by omega) (by omega) (by rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
      add_add_ofNat])
  obtain ⟨w, h4⟩ := sat_cell (b := a + BitVec.ofNat 64 (off + 16)) (k := k) h3
    (by omega) (by omega) (by rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
      add_add_ofNat])
  exact ⟨u, w, Satisfies.of_eq h4 (by ac_rfl)⟩

theorem uncarve_pair (a u w : BitVec 64) (off k n : Nat) (hn : n = off + 16 + k)
    (hk : n < 2 ^ 64) :
    ((a + BitVec.ofNat 64 off) ↦₆₄ u) ∗ ((a + BitVec.ofNat 64 (off + 8)) ↦₆₄ w) ∗
      memRegion a off ∗ memRegion (a + BitVec.ofNat 64 (off + 16)) k ⊢ memRegion a n := by
  subst hn
  have s1 : memRegion a off ∗ ((a + BitVec.ofNat 64 off) ↦₆₄ u) ⊢ memRegion a (off + 8) :=
    Entails.trans (sepConj_mono (Entails.refl _) (cell_region _ u))
      (memRegion_merge _ _ off 8 rfl (by omega) (by omega))
  have s2 : memRegion a (off + 8) ∗ ((a + BitVec.ofNat 64 (off + 8)) ↦₆₄ w) ⊢
      memRegion a (off + 16) :=
    Entails.trans (sepConj_mono (Entails.refl _) (cell_region _ w))
      (memRegion_merge _ _ (off + 8) 8 rfl (by omega) (by omega))
  have s3 := memRegion_merge a (a + BitVec.ofNat 64 (off + 16)) (off + 16) k rfl (by omega)
    (by omega)
  refine Entails.trans (Entails.of_eq (Q := (((memRegion a off ∗ ((a + BitVec.ofNat 64 off) ↦₆₄ u)) ∗
      ((a + BitVec.ofNat 64 (off + 8)) ↦₆₄ w)) ∗
      memRegion (a + BitVec.ofNat 64 (off + 16)) k)) (by ac_rfl)) ?_
  exact Entails.trans (sepConj_mono (Entails.trans (sepConj_mono s1 (Entails.refl _)) s2)
    (Entails.refl _)) s3

/-! ## Callee-saved registers -/

/-! ## The carry chain `adds; ccmp …, #2, lo; b.hi` -/

/-! ## Fetch inside a relocation-free slice -/

/-! ## Fetch from a decoded segment -/

end AesGcm128.A

end
end

section
section
/-! # Reading and writing one 32-bit word owned as `a ↦ₛ leBytes 4 w` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllStartup

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw
open AesGcmDebian (leBytes)

theorem w32_read {m : Memory} {a : BitVec 64} {w : BitVec 32} {F : SepProp}
    (h : m ⊨ (a ↦ₛ leBytes 4 w) ∗ F) : m.canRead a 4 = true ∧ m.read32 a = w := by
  have hR : Readable m a (leBytes 4 w) := readable_of_rw h
  have l4 : (leBytes 4 w).length = 4 := leBytes_length _ _
  refine ⟨?_, ?_⟩
  · have := canRead_slice hR 0 4 (by omega)
    simpa using this
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hj : i / 8 < 4 := by omega
    have e := read32_of hR 0 (by omega) (i / 8) hj
    rw [show a + BitVec.ofNat 64 0 = a from by simp] at e
    rw [leBytes_getElem _ _ _ (by rw [l4]; omega)] at e
    have := congrArg (fun x : BitVec 8 => x.getLsbD (i % 8)) e
    simp only [BitVec.getLsbD_extractLsb'] at this
    have hi8 : i % 8 < 8 := Nat.mod_lt _ (by omega)
    simp only [hi8, decide_true, Bool.true_and, zero_add] at this
    rw [show 8 * (i / 8) + i % 8 = i by omega] at this
    simpa [hi] using this

theorem w32_write {m : Memory} {a : BitVec 64} {w : BitVec 32} {F : SepProp}
    (h : m ⊨ (a ↦ₛ leBytes 4 w) ∗ F) (w' : BitVec 32) :
    m.canWrite a 4 = true ∧ m.write32 a w' ⊨ (a ↦ₛ leBytes 4 w') ∗ F := by
  have l4 : (leBytes 4 w).length = 4 := leBytes_length _ _
  have := AesGcm128.A.sat_write32 h 0 (by omega) w'
  rw [show a + BitVec.ofNat 64 0 = a from by simp] at this
  refine ⟨this.1, ?_⟩
  have e : splice (leBytes 4 w) 0 (leBytes 4 w') = leBytes 4 w' := by
    simp [splice, l4, leBytes_length]
  rw [e] at this
  exact this.2

end AesGcmAllStartup

end
end

section
section
set_option autoImplicit false
namespace AesGcmAllInitFrozen
open Arm64


/-! ## The other extension groups write no memory -/


/-! ## One v2 step keeps the code loaded -/

end AesGcmAllInitFrozen

end
end

section
section
/-! # Shared lemmas of the `initkey` proofs

Stack frames as byte slices and cells, the instruction shapes the C code of the provider uses that
the framework lacks, fetch through a slice at a variable base, the capability word, and the engine of
the provider context. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllProvInit

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw
open AesGcmDebian (leBytes uAt bytesIn KeySchedOk GcmAbs setKeySet)
open AesGcmDebian.Fips197 (KeyLenOk)

variable {cpu : V2.Cpu}

/-! ## Stack frames -/

theorem memRegion_zero (a : BitVec 64) : memRegion a 0 = emp := by
  have h1 : memRegion a 0 ⊢ emp := by
    intro h hh
    obtain ⟨bs, hb⟩ := memRegion_entails_bytes a 0 (by omega) h hh
    obtain ⟨hl, hb⟩ := pure_sepConj_holds.mp hb
    obtain rfl := List.eq_nil_of_length_eq_zero hl
    exact hb
  have h2 : emp ⊢ memRegion a 0 := fun h hh => bytes_entails_memRegion a [] h hh
  ext h
  exact ⟨h1 h, h2 h⟩

theorem two_write {m : Memory} {a b x y : BitVec 64} {F : SepProp}
    (hs : m ⊨ (a ↦₆₄ x) ∗ (b ↦₆₄ y) ∗ F) (x' y' : BitVec 64) :
    m.canWrite a 8 = true ∧ m.canWrite b 8 = true ∧
      ((m.write64 a x').write64 b y' ⊨ (a ↦₆₄ x') ∗ (b ↦₆₄ y') ∗ F) := by
  have h1 := sat64_read hs
  have hb : m ⊨ (b ↦₆₄ y) ∗ ((a ↦₆₄ x) ∗ F) := Satisfies.of_eq hs (by ac_rfl)
  have h2 := sat64_read hb
  have w1 := sat64_write hs x'
  have w1' : m.write64 a x' ⊨ (b ↦₆₄ y) ∗ ((a ↦₆₄ x') ∗ F) := Satisfies.of_eq w1 (by ac_rfl)
  have w2 := sat64_write w1' y'
  exact ⟨h1.2.2, h2.2.2, Satisfies.of_eq w2 (by ac_rfl)⟩

/-! ## Instructions -/

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_ldrw (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hr : m.canRead (r n + off) 4 = true) :
    execInstWithSvc svc (.ldr .W32 .W32 false (.gpr t) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r t ((m.read32 (r n + off)).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ht, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

end exec

/-! ## The capability word -/

/-! ## The engine of the provider context -/

theorem add_sub_self' (a t : BitVec 64) : a + (t - a) = t := by
  rw [BitVec.add_comm, BitVec.sub_add_cancel]

end AesGcmAllProvInit

end
end

section
section
/-! # The code of the two `initkey` functions, fetched through slices at a variable base

`WA` is the 44-word `armv8_aes_gcm_initkey` (text offset `0xf9a0`), `WB` the 53-word `aes_gcm_initkey`
(`0xfa50`). The lemmas are generic in the base `F` and the words `W` of a function (with a slice of
the code, `Slice F W`); facts about relocations are hypotheses, decided for each function. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllProvInit

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw

variable {cpu : V2.Cpu}

/-! ## Fetch, one instruction -/

theorem wordAt_i {F : Nat} {W : List (BitVec 32)} (sl : Slice F W) {i off : Nat} {w : BitVec 32}
    (hw : W[i]? = some w) (hoff : off = F + 4 * i) : T.wordAt off = w := by
  obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.mp hw
  rw [hoff]
  show opensslDebianAesGcmAllText.wordAt (F + 4 * i) = w
  rw [wordAt_of_slice sl i hi, e]

/-- An unrelocated instruction of the function: one step. -/
theorem stepI {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m)
    {F : Nat} {W : List (BitVec 32)} (sl : Slice F W) (hF4 : F % 4 = 0) (hFl : F + 4 * W.length ≤ 79792)
    {i off : Nat} {w : BitVec 32} {ins : Instr}
    (hw : W[i]? = some w) (hoff : off = F + 4 * i) (hr : T.relocAt? off = none)
    (hd : decode w = some ins)
    (h : Reach cpu (P pl ex) (execInstWithSvc (evalSvc (P pl ex).svc) ins
      (mkS s0 (pl.base + BitVec.ofNat 64 off) r sp ps m v)) Q)
    (hg : Gate cpu ins := by
      first
        | exact Gate.of_has ‹CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 off) r sp ps m v) Q := by
  have hi := (List.getElem?_eq_some_iff.mp hw).1
  exact Reach.mk hrun (fetch_slice hP hCL sl i off hw ⟨hoff, by omega, by omega⟩ hr hd) h hg

/-- As `stepI`, for an instruction that may store: the code stays loaded. -/
theorem stepCI {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m)
    {F : Nat} {W : List (BitVec 32)} (sl : Slice F W) (hF4 : F % 4 = 0) (hFl : F + 4 * W.length ≤ 79792)
    {i off : Nat} {w : BitVec 32} {ins : Instr}
    (hw : W[i]? = some w) (hoff : off = F + 4 * i) (hr : T.relocAt? off = none)
    (hd : decode w = some ins)
    (h : (P pl ex).CodeLoaded (execInstWithSvc (evalSvc (P pl ex).svc) ins
        (mkS s0 (pl.base + BitVec.ofNat 64 off) r sp ps m v)).mem →
      Reach cpu (P pl ex) (execInstWithSvc (evalSvc (P pl ex).svc) ins
        (mkS s0 (pl.base + BitVec.ofNat 64 off) r sp ps m v)) Q)
    (hg : Gate cpu ins := by
      first
        | exact Gate.of_has ‹CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 off) r sp ps m v) Q := by
  have hi := (List.getElem?_eq_some_iff.mp hw).1
  exact Reach.mkC hrun hCL (fetch_slice hP hCL sl i off hw ⟨hoff, by omega, by omega⟩ hr hd) h hg

/-! ## GOT accesses to functions of the block, and calls -/

/-- The relocations of a GOT access to `sym` at `off`. -/
def gotChk (off : Nat) (sym : String) : Bool :=
  match T.relocAt? off, T.relocAt? (off + 4) with
  | some r1, some _ => (r1.kind == .adrGotPage) && (r1.sym == sym) && (r1.addend == 0)
  | _, _ => false

/-- The relocation half of `gotPairAt` at `off`. -/
def gotRel (off : Nat) : Bool :=
  match T.relocAt? off, T.relocAt? (off + 4) with
  | some r1, some r2 => (r1.kind == .adrGotPage) && (r2.kind == .ld64GotLo12Nc) &&
      (r1.sym == r2.sym) && (r1.addend == 0) && (r2.addend == 0)
  | _, _ => false

/-- The word half of `gotPairAt`. -/
def gotWords (w1 w2 : BitVec 32) : Bool :=
  isAdrpWord w1 && isLdr64UnsignedWord w2 && ((w1 &&& 0x1f#32) == (w2 &&& 0x1f#32)) &&
    (((w2 >>> 5) &&& 0x1f#32) == (w1 &&& 0x1f#32)) && ((w1 &&& 0x1f#32) != 0x1f#32)

theorem gotPair_of {F : Nat} {W : List (BitVec 32)} (sl : Slice F W) {off i : Nat} {w1 w2 : BitVec 32}
    (hr : gotRel off = true) (hw1 : W[i]? = some w1) (hw2 : W[i + 1]? = some w2)
    (hoff : off = F + 4 * i) (h : gotWords w1 w2 = true) : T.gotPairAt off = true := by
  have e1 := wordAt_i sl hw1 hoff
  have e2 := wordAt_i sl hw2 (off := off + 4) (by omega)
  unfold gotRel at hr
  unfold CodeBlock.gotPairAt
  unfold gotWords at h
  split at hr
  · rename_i r1 r2 h1 h2
    rw [h1, h2]
    simp only [Bool.and_eq_true] at hr h ⊢
    obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ := hr
    obtain ⟨⟨⟨⟨f, g⟩, i'⟩, j⟩, k⟩ := h
    rw [e1, e2]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, i'⟩, j⟩, k⟩
  · cases hr

theorem gp_sl {F : Nat} {W : List (BitVec 32)} (sl : Slice F W) {i : Nat} {w1 w2 : BitVec 32}
    (hw1 : W[i]? = some w1) (hw2 : W[i + 1]? = some w2) (hr : gotRel (F + 4 * i) = true)
    (hg : gotWords w1 w2 = true) : T.gotPairAt (F + 4 * i) = true :=
  gotPair_of sl hr hw1 hw2 rfl hg

/-- The relocation of a `bl sym` at `off`. -/
def blChk (off : Nat) (sym : String) : Bool :=
  match T.relocAt? off with
  | some r => (r.kind == .call26) && (r.sym == sym) && (r.addend == 0) && (T.b2bNext? r).isNone
  | none => false

/-- `bl sym` at `off`, for a function `sym` of the block at offset `o`. -/
theorem bl_fn {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) {F : Nat} {W : List (BitVec 32)} (sl : Slice F W)
    {off o i : Nat} {sym : String}
    (hc : blChk off sym = true) (hsym : lookup sym opensslDebianAesGcmAllText.symbols = some o)
    (hw : W[i]? = some 0x94000000#32) (hoff : off = F + 4 * i)
    {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
    (hCL : (P pl ex).CodeLoaded m)
    (h : Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 o)
      (upd r 30#5 (pl.base + BitVec.ofNat 64 (off + 4))) sp ps m v) Q) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 off) r sp ps m v) Q := by
  unfold blChk at hc
  split at hc
  · rename_i r1 h1
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hc
    obtain ⟨⟨⟨k, es⟩, ea⟩, hb⟩ := hc
    have f := fetch_bl hP hCL h1 k hb (wordAt_i sl hw hoff)
    refine Reach.mk hrun f ?_
    rw [ex_bl, target_symbol es ea hsym, pc4,
      show pl.base + BitVec.ofNat 64 off + (pl.base + BitVec.ofNat 64 o -
        (pl.base + BitVec.ofNat 64 off)) = pl.base + BitVec.ofNat 64 o by
        rw [BitVec.add_comm, BitVec.sub_add_cancel]]
    exact h
  · cases hc

end AesGcmAllProvInit

end
end

section
section
/-! # The bound `UserSpace.within` through separating conjunctions and the stack region

A callee's precondition is stated under `UserSpace.within`, which bounds the heap of the
precondition below `2^48`. A caller that owns the buffers inside its own `within` assertion keeps the
bound by splitting it with the conjunction (`within_split`, `within_merge`), and recovers it for a
region it has written to from the region's range (`memRegion_within`). -/

set_option autoImplicit false

namespace AesGcmAllArm

open Arm64

theorem heapOk_empty : UserSpace.HeapOk Heap.empty := by
  intro a h
  rcases h with h | h <;> simp [Heap.empty] at h

theorem heapOk_union {h₁ h₂ : Heap} :
    UserSpace.HeapOk (h₁.union h₂) ↔ UserSpace.HeapOk h₁ ∧ UserSpace.HeapOk h₂ := by
  unfold UserSpace.HeapOk
  constructor
  · intro h
    refine ⟨fun a ha => h a ?_, fun a ha => h a ?_⟩
    · rcases ha with ha | ha
      · left; simp only [Heap.union]; rcases e : h₁.phys a with _ | b <;> simp_all
      · right; simp [Heap.union, ha]
    · rcases ha with ha | ha
      · left; simp only [Heap.union]; rcases e : h₁.phys a with _ | b <;> simp_all
      · right; simp [Heap.union, ha]
  · rintro ⟨h1, h2⟩ a ha
    rcases ha with ha | ha
    · simp only [Heap.union] at ha
      rcases e : h₁.phys a with _ | b
      · rw [e] at ha; exact h2 a (Or.inl ha)
      · exact h1 a (Or.inl (by simp [e]))
    · simp only [Heap.union, Bool.or_eq_true] at ha
      rcases ha with ha | ha
      · exact h1 a (Or.inr ha)
      · exact h2 a (Or.inr ha)

theorem within_split (P Q : SepProp) :
    UserSpace.within (P ∗ Q) ⊢ UserSpace.within P ∗ UserSpace.within Q := by
  intro h ⟨hh, hok⟩
  obtain ⟨h₁, h₂, hd, rfl, hp, hq⟩ := SepProp.holds_sepConj_iff.mp hh
  obtain ⟨o1, o2⟩ := heapOk_union.mp hok
  exact SepProp.holds_sepConj_iff.mpr ⟨h₁, h₂, hd, rfl, ⟨hp, o1⟩, ⟨hq, o2⟩⟩

end AesGcmAllArm

end
end

section
section
/-! # Bounded assertions: the `UserSpace.within` side of a call

A callee's precondition is stated under `UserSpace.within`. `Bnd P` says every heap satisfying `P` has
all its bytes below `2^48`; it is closed under `∗` and holds for owned bytes in a `UserSpace.Range`.
`within_pre` turns `P ∗ F` and `Bnd P` into `within P ∗ F`. At a function entry, `Rng_of_within`
recovers the `Range` of an owned block from `within`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAll128.B

open AesGcmDebian hiding publicOk internalOk withData EnvOk armv8GcmSpec CryptGhost gcmAadLateSpec gcmAadLongSpec gcmAadSpec gcmCryptLongSpec gcmCryptSpec gcmCtx gcmCtxV gcmFinishBadSpec gcmFinishSpec gcmInitSpec GcmOk GcmRep gcmSetivSpec gcmTagSpec GcmView gotDirect HooksOk hwGcmSpec MresOk ViewStep
open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw

open AesGcmAllArm in
/-- Every heap satisfying `P` is below `2^48`. -/
def Bnd (P : SepProp) : Prop := ∀ h : Heap, P.holds h → UserSpace.HeapOk h

theorem Bnd_sep {P Q : SepProp} (hp : Bnd P) (hq : Bnd Q) : Bnd (P ∗ Q) := by
  intro h hh
  obtain ⟨h₁, h₂, hd, rfl, hp', hq'⟩ := SepProp.holds_sepConj_iff.mp hh
  exact AesGcmAllArm.heapOk_union.mpr ⟨hp _ hp', hq _ hq'⟩

theorem Bnd_pure (p : Prop) : Bnd ⌜p⌝ := by
  intro h hh
  rw [hh.1]; exact AesGcmAllArm.heapOk_empty

theorem Bnd_emp : Bnd emp := by
  intro h hh
  rw [hh]; exact AesGcmAllArm.heapOk_empty

theorem Range_add_ofNat {a : BitVec 64} {n o k : Nat} (h : UserSpace.Range a n) (hk : o + k ≤ n) :
    UserSpace.Range (a + BitVec.ofNat 64 o) k := by
  unfold UserSpace.Range at *
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have h1 := a.isLt
  have : o % 2 ^ 64 = o := Nat.mod_eq_of_lt (by omega)
  rw [this, Nat.mod_eq_of_lt (by omega)]
  omega

theorem Addr_of_range {a : BitVec 64} {n : Nat} (h : UserSpace.Range a n) (hn : 0 < n) :
    UserSpace.Addr a := by
  unfold UserSpace.Range at h; unfold UserSpace.Addr; omega

theorem heapOk_singletonRO (a : BitVec 64) (b : BitVec 8) (h : UserSpace.Addr a) :
    UserSpace.HeapOk (Heap.singletonRO a b) := by
  intro x hx
  simp only [Heap.singletonRO] at hx
  by_cases e : x = a
  · rw [e]; exact h
  · simp [e] at hx

theorem Bnd_bytesRO : ∀ (bs : List (BitVec 8)) (a : BitVec 64), UserSpace.Range a bs.length →
    Bnd (a ↦ᵣ bs)
  | [], a, _ => by
    unfold pointsToBytesRO; exact Bnd_emp
  | b :: bs, a, h => by
    unfold pointsToBytesRO
    refine Bnd_sep ?_ (Bnd_bytesRO bs (a + 1#64) ?_)
    · intro x hx
      have : x = Heap.singletonRO a b := hx
      rw [this]
      exact heapOk_singletonRO _ _ (Addr_of_range h (by simp))
    · have := Range_add_ofNat h (o := 1) (k := bs.length) (by simp only [List.length_cons]; omega)
      simpa using this

theorem within_pre {P F : SepProp} {m : Memory} (hb : Bnd P) (h : m ⊨ P ∗ F) :
    m ⊨ UserSpace.within P ∗ F := by
  obtain ⟨h0, hh, hm⟩ := h
  obtain ⟨h₁, h₂, hd, rfl, hp, hf⟩ := SepProp.holds_sepConj_iff.mp hh
  exact ⟨_, SepProp.holds_sepConj_iff.mpr ⟨h₁, h₂, hd, rfl, ⟨hp, hb _ hp⟩, hf⟩, hm⟩

theorem within_split' {P Q R : SepProp} {m : Memory} (h : m ⊨ UserSpace.within (P ∗ Q) ∗ R) :
    m ⊨ UserSpace.within P ∗ UserSpace.within Q ∗ R := by
  have := sat_sep_mono h (AesGcmAllArm.within_split P Q)
  exact Satisfies.of_eq this (by ac_rfl)

theorem bytesRO_phys : ∀ (bs : List (BitVec 8)) (a : BitVec 64) (h : Heap), (a ↦ᵣ bs).holds h →
    ∀ i < bs.length, (h.phys (a + BitVec.ofNat 64 i)).isSome = true
  | [], a, h, _, i, hi => by simp at hi
  | b :: bs, a, h, hh, i, hi => by
    unfold pointsToBytesRO at hh
    obtain ⟨h₁, h₂, hd, rfl, hp, hq⟩ := SepProp.holds_sepConj_iff.mp hh
    have e1 : h₁ = Heap.singletonRO a b := hp
    rcases i with _ | i
    · simp [Heap.union, e1, Heap.singletonRO]
    · have := bytesRO_phys bs (a + 1#64) h₂ hq i (by simp at hi; omega)
      have e : a + BitVec.ofNat 64 (i + 1) = a + 1#64 + BitVec.ofNat 64 i := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
      rw [e]
      simp only [Heap.union]
      rcases hs : h₁.phys (a + 1#64 + BitVec.ofNat 64 i) with _ | c
      · simpa using this
      · simp


theorem sepAll_cons (p : SepProp) (ps : List SepProp) : sepAll (p :: ps) = p ∗ sepAll ps := by
  cases ps with
  | nil => simp only [sepAll]; rw [sepConj_emp]
  | cons q qs => rfl

theorem Bnd_sepAll_map {β : Type} (l : List β) (g : β → BitVec 64) (f : β → List (BitVec 8))
    (h : ∀ d ∈ l, 0 < (f d).length → UserSpace.Range (g d) (f d).length) :
    Bnd (sepAll (l.map fun d => g d ↦ᵣ f d)) := by
  induction l with
  | nil => simp only [List.map_nil, sepAll]; exact Bnd_emp
  | cons d l ih =>
    simp only [List.map_cons, sepAll_cons]
    refine Bnd_sep ?_ (ih fun e he => h e (List.mem_cons_of_mem _ he))
    cases hf : f d with
    | nil => simp only [pointsToBytesRO]; exact Bnd_emp
    | cons b bs =>
      refine Bnd_bytesRO _ _ ?_
      have := h d (List.mem_cons_self) (by rw [hf]; simp)
      rwa [hf] at this

theorem rng_bytesRO {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp} {m : Memory}
    (h : m ⊨ UserSpace.within (a ↦ᵣ bs) ∗ F) (hn : 0 < bs.length) :
    UserSpace.Range a bs.length := by
  obtain ⟨h0, hh, hm⟩ := h
  obtain ⟨h₁, h₂, hd, rfl, ⟨hp, hok⟩, hf⟩ := SepProp.holds_sepConj_iff.mp hh
  exact UserSpace.range_of_owns hok hn (bytesRO_phys bs a h₁ hp)

theorem rng_sepAll_map {β : Type} (l : List β) (g : β → BitVec 64) (f : β → List (BitVec 8))
    {F : SepProp} {m : Memory}
    (h : m ⊨ UserSpace.within (sepAll (l.map fun d => g d ↦ᵣ f d)) ∗ F) :
    ∀ d ∈ l, 0 < (f d).length → UserSpace.Range (g d) (f d).length := by
  induction l generalizing F with
  | nil => intro d hd; simp at hd
  | cons d l ih =>
    simp only [List.map_cons, sepAll_cons] at h
    have h2 := within_split' h
    intro e he hl
    rcases List.mem_cons.mp he with rfl | he
    · exact rng_bytesRO (Satisfies.of_eq h2 rfl) hl
    · exact ih (F := (UserSpace.within (g d ↦ᵣ f d)) ∗ F)
        (Satisfies.of_eq h2 (by ac_rfl)) e he hl

/-- The read-only data of the library is below `2^48`, from `within` at an entry. -/
theorem bnd_roData {pl : Placement} {F : SepProp} {m : Memory}
    (h : m ⊨ UserSpace.within (roData pl) ∗ F) : Bnd (roData pl) := by
  unfold roData at *
  exact Bnd_sepAll_map _ _ _ (rng_sepAll_map _ _ _ h)


end AesGcmAll128.B

end
end

section
section
set_option autoImplicit false
namespace AesGcmAllArm
open Arm64

theorem write8_cells_ne (m : Memory) (b a : BitVec 64) (v : BitVec 8) (h : a ≠ b) :
    (m.write8 b v).cells a = m.cells a := by
  unfold Memory.write8; simp [h]

theorem perm_write8 (m : Memory) (b a : BitVec 64) (v : BitVec 8) :
    (m.write8 b v).perm a = m.perm a := by
  unfold Memory.write8 Memory.rawPerm Memory.perm
  by_cases h : a = b
  · subst h
    dsimp only
    simp only [↓reduceIte]
    rcases m.cells a with _ | ⟨_ | p, _⟩ <;> rfl
  · simp [h]

theorem allPerm_iff (m : Memory) (p : Option Perm → Bool) (a : BitVec 64) (n : Nat) :
    m.allPerm p a n = true ↔ ∀ i < n, p (m.perm (a + BitVec.ofNat 64 i)) = true := by
  induction n generalizing a with
  | zero => simp [Memory.allPerm]
  | succ n ih =>
    simp only [Memory.allPerm, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h0, hs⟩ i hi
      rcases i with _ | i
      · simpa using h0
      · have := hs i (by omega)
        have e : a + 1#64 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (i + 1) := by
          apply BitVec.eq_of_toNat_eq; simp; omega
        rw [e] at this
        exact this
    · intro h
      refine ⟨by simpa using h 0 (by omega), fun i hi => ?_⟩
      have := h (i + 1) (by omega)
      have e : a + 1#64 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (i + 1) := by
        apply BitVec.eq_of_toNat_eq; simp; omega
      rw [e]
      exact this


/-- Keeping the cells of every read-execute byte. -/
def KeepRx (m m' : Memory) : Prop := ∀ a, m.perm a = some Perm.rx → m'.cells a = m.cells a

theorem KeepRx.refl (m : Memory) : KeepRx m m := fun _ _ => rfl

theorem perm_eq_of_cells {m m' : Memory} {a : BitVec 64} (h : m'.cells a = m.cells a) :
    m'.perm a = m.perm a := by
  unfold Memory.perm; rw [h]

theorem KeepRx.trans {m₁ m₂ m₃ : Memory} (h₁ : KeepRx m₁ m₂) (h₂ : KeepRx m₂ m₃) : KeepRx m₁ m₃ := by
  intro a ha
  have e1 := h₁ a ha
  have hp : m₂.perm a = some Perm.rx := by rw [perm_eq_of_cells e1]; exact ha
  rw [h₂ a hp, e1]

theorem ne_of_writable {m : Memory} {a b : BitVec 64} (ha : m.perm a = some Perm.rx)
    (hb : ((fun p : Option Perm => p.w && !p.x) (m.perm b)) = true) : a ≠ b := by
  rintro rfl
  rw [ha] at hb
  simp [Option.w, Option.x, Perm.rx] at hb

theorem keep_write8 {m : Memory} {b : BitVec 64} (hb : ((fun p : Option Perm => p.w && !p.x) (m.perm b)) = true)
    (v : BitVec 8) : KeepRx m (m.write8 b v) :=
  fun a ha => write8_cells_ne m b a v (ne_of_writable ha hb)

abbrev Wr (m : Memory) (b : BitVec 64) : Prop :=
  ((fun p : Option Perm => p.w && !p.x) (m.perm b)) = true

theorem wr_at {m : Memory} {b : BitVec 64} {n : Nat} (h : m.canWrite b n = true) {i : Nat}
    (hi : i < n) : Wr m (b + BitVec.ofNat 64 i) := (allPerm_iff m _ b n).1 h i hi

theorem keep_write16 {m : Memory} {b : BitVec 64} (h : m.canWrite b 2 = true) (v : BitVec 16) :
    KeepRx m (m.write16 b v) := by
  have h0 : Wr m (b + 0#64) := wr_at h (i := 0) (by omega)
  have h1 : Wr m (b + 1#64) := wr_at h (i := 1) (by omega)
  simp only [Memory.write16]
  refine (keep_write8 h0 _).trans (keep_write8 ?_ _)
  simp only [Wr, perm_write8] at h1 ⊢; exact h1

theorem keep_write32 {m : Memory} {b : BitVec 64} (h : m.canWrite b 4 = true) (v : BitVec 32) :
    KeepRx m (m.write32 b v) := by
  have h0 : Wr m (b + 0#64) := wr_at h (i := 0) (by omega)
  have h1 : Wr m (b + 1#64) := wr_at h (i := 1) (by omega)
  have h2 : Wr m (b + 2#64) := wr_at h (i := 2) (by omega)
  have h3 : Wr m (b + 3#64) := wr_at h (i := 3) (by omega)
  simp only [Memory.write32]
  refine (keep_write8 h0 _).trans ((keep_write8 ?_ _).trans ((keep_write8 ?_ _).trans (keep_write8 ?_ _)))
  all_goals simp only [Wr, perm_write8] at *
  all_goals assumption

theorem keep_write64 {m : Memory} {b : BitVec 64} (h : m.canWrite b 8 = true) (v : BitVec 64) :
    KeepRx m (m.write64 b v) := by
  have h0 : Wr m (b + 0#64) := wr_at h (i := 0) (by omega)
  have h1 : Wr m (b + 1#64) := wr_at h (i := 1) (by omega)
  have h2 : Wr m (b + 2#64) := wr_at h (i := 2) (by omega)
  have h3 : Wr m (b + 3#64) := wr_at h (i := 3) (by omega)
  have h4 : Wr m (b + 4#64) := wr_at h (i := 4) (by omega)
  have h5 : Wr m (b + 5#64) := wr_at h (i := 5) (by omega)
  have h6 : Wr m (b + 6#64) := wr_at h (i := 6) (by omega)
  have h7 : Wr m (b + 7#64) := wr_at h (i := 7) (by omega)
  simp only [Memory.write64]
  refine (keep_write8 h0 _).trans ((keep_write8 ?_ _).trans ((keep_write8 ?_ _).trans
    ((keep_write8 ?_ _).trans ((keep_write8 ?_ _).trans ((keep_write8 ?_ _).trans
    ((keep_write8 ?_ _).trans (keep_write8 ?_ _)))))))
  all_goals simp only [Wr, perm_write8] at *
  all_goals assumption

theorem perm_writeSized (m : Memory) (sz : MemWidth) (b v : BitVec 64) :
    (m.writeSized sz b v).perm = m.perm := by
  funext a
  cases sz <;> simp only [Memory.writeSized, Memory.write16, Memory.write32, Memory.write64, perm_write8]

theorem keep_writeSized {m : Memory} {sz : MemWidth} {b : BitVec 64} (h : m.canWrite b sz.bytes = true)
    (v : BitVec 64) : KeepRx m (m.writeSized sz b v) := by
  cases sz
  · exact keep_write8 (by simpa [Memory.canWrite, Memory.allPerm] using h) _
  · exact keep_write16 h _
  · exact keep_write32 h _
  · exact keep_write64 h _


theorem allPerm_congr {m m' : Memory} (h : m'.perm = m.perm) (p : Option Perm → Bool) (a : BitVec 64)
    (n : Nat) : m'.allPerm p a n = m.allPerm p a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [Memory.allPerm, h, ih]

theorem foldl_write_keep (sz : MemWidth) (addr : Nat → BitVec 64) (val : Nat → BitVec 64) (l : List Nat) :
    ∀ (m : Memory), (∀ k ∈ l, m.canWrite (addr k) sz.bytes = true) →
      KeepRx m (l.foldl (fun m k => m.writeSized sz (addr k) (val k)) m) := by
  induction l with
  | nil => intro m _; exact KeepRx.refl _
  | cons k l ih =>
    intro m hl
    simp only [List.foldl_cons]
    refine (keep_writeSized (hl k (by simp)) _).trans (ih _ fun k' hk' => ?_)
    have e : (m.writeSized sz (addr k) (val k)).canWrite (addr k') sz.bytes = m.canWrite (addr k') sz.bytes :=
      allPerm_congr (perm_writeSized m sz _ _) _ _ _
    rw [e]; exact hl k' (by simp [hk'])

theorem canWrite_sub {m : Memory} {ea : BitVec 64} {e n : Nat} (h : m.canWrite ea (n * e) = true)
    {k : Nat} (hk : k < n) : m.canWrite (ea + BitVec.ofNat 64 (k * e)) e = true := by
  refine (allPerm_iff m _ _ e).2 fun i hi => ?_
  have := wr_at h (i := k * e + i) (by
    have : (k + 1) * e ≤ n * e := Nat.mul_le_mul_right e hk
    rw [Nat.add_mul] at this; omega)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact this

theorem foldl_mem (F : State → Nat → State) (hF : ∀ acc k, (F acc k).mem = acc.mem) (l : List Nat) :
    ∀ s : State, (l.foldl F s).mem = s.mem := by
  induction l with
  | nil => intro s; rfl
  | cons k l ih => intro s; simp only [List.foldl_cons]; rw [ih, hF]

theorem advancePC_mem (s : State) : s.advancePC.mem = s.mem := rfl
theorem writeReg64_mem (s : State) (r : Reg) (v : BitVec 64) : (s.writeReg64 r v).mem = s.mem := by
  cases r <;> rfl
theorem setMem_mem (s : State) (m : Memory) : (s.setMem m).mem = m := rfl

theorem lane_keep (i : V2.SimdLaneInstr) (s : State) : KeepRx s.mem (V2.execSimdLane i s).mem := by
  unfold V2.execSimdLane
  dsimp only
  repeat' split
  all_goals first | exact KeepRx.refl _ | skip
  all_goals
    first
    | (repeat rw [advancePC_mem]
       repeat rw [writeReg64_mem]
       rw [foldl_mem _ ?_]
       · exact KeepRx.refl _
       · intro acc k; rfl)
    | (repeat rw [advancePC_mem]
       repeat rw [writeReg64_mem]
       rw [setMem_mem]
       refine foldl_write_keep _ _ _ _ _ fun k hk => ?_
       exact canWrite_sub (by simpa using ‹¬(!s.mem.canWrite _ _) = true›) (List.mem_range.1 hk))
    | skip


/-! ## The other extension groups write no memory -/

theorem fin_mem (s : State) (rd : BitVec 5) (res : BitVec 128) (f : BitVec 32) :
    (V2.SimdScalar.finish s rd res f).mem = s.mem := rfl
theorem undef_mem (s : State) (w : String) : (V2.SimdScalar.undefinedFields s w).mem = s.mem := rfl
theorem finEx_mem (s : State) (rd : BitVec 5) (e : Nat) (r : Except String (BitVec 128))
    (f : Option (BitVec 32)) : (V2.SimdScalar.finishExcept s rd e r f).mem = s.mem := by
  unfold V2.SimdScalar.finishExcept; split <;> rfl

theorem shiftImm_mem (u : Bool) (immh : BitVec 4) (immb : BitVec 3) (op : BitVec 5) (rn rd : BitVec 5)
    (s : State) : (V2.SimdScalar.execShiftImm u immh immb op rn rd s).mem = s.mem := by
  unfold V2.SimdScalar.execShiftImm
  repeat' (first | exact fin_mem _ _ _ _ | exact finEx_mem _ _ _ _ _ | exact undef_mem _ _ | rfl | split | dsimp only)

theorem threeSame_mem (u : Bool) (size : BitVec 2) (rm op rn rd : BitVec 5) (s : State) :
    (V2.SimdScalar.execThreeSame u size rm op rn rd s).mem = s.mem := by
  unfold V2.SimdScalar.execThreeSame
  repeat' (first | exact fin_mem _ _ _ _ | exact finEx_mem _ _ _ _ _ | exact undef_mem _ _ | rfl | split | dsimp only)

theorem threeDiff_mem (size : BitVec 2) (rm : BitVec 5) (op : BitVec 4) (rn rd : BitVec 5) (s : State) :
    (V2.SimdScalar.execThreeDiff size rm op rn rd s).mem = s.mem := by
  unfold V2.SimdScalar.execThreeDiff
  repeat' (first | exact fin_mem _ _ _ _ | exact finEx_mem _ _ _ _ _ | exact undef_mem _ _ | rfl | split | dsimp only)

theorem twoReg_mem (u : Bool) (size : BitVec 2) (op rn rd : BitVec 5) (s : State) :
    (V2.SimdScalar.execTwoRegMisc u size op rn rd s).mem = s.mem := by
  unfold V2.SimdScalar.execTwoRegMisc
  repeat' (first | exact fin_mem _ _ _ _ | exact finEx_mem _ _ _ _ _ | exact undef_mem _ _ | rfl | split | dsimp only)

theorem pairwise_mem (size : BitVec 2) (op rn rd : BitVec 5) (s : State) :
    (V2.SimdScalar.execPairwise size op rn rd s).mem = s.mem := by
  unfold V2.SimdScalar.execPairwise
  repeat' (first | exact fin_mem _ _ _ _ | exact finEx_mem _ _ _ _ _ | exact undef_mem _ _ | rfl | split | dsimp only)

theorem scalar_mem (i : V2.SimdScalar.Instr) (s : State) : (V2.SimdScalar.exec i s).mem = s.mem := by
  cases i <;> simp only [V2.SimdScalar.exec] <;> split
  all_goals first
    | exact shiftImm_mem _ _ _ _ _ _ _ | exact threeSame_mem _ _ _ _ _ _ _
    | exact threeDiff_mem _ _ _ _ _ _ | exact twoReg_mem _ _ _ _ _ _ | exact pairwise_mem _ _ _ _ _
    | rfl

theorem elem_mem (i : V2.SimdElem.Instr) (s : State) : (V2.SimdElem.exec i s).mem = s.mem := by
  unfold V2.SimdElem.exec
  dsimp only
  split <;> rfl

theorem sm_mem (i : V2.CryptoSm.Instr) (s : State) : (V2.CryptoSm.exec i s).mem = s.mem := by
  unfold V2.CryptoSm.exec
  cases i <;> rfl

theorem keep_of_eq {m m' : Memory} (h : m' = m) : KeepRx m m' := by subst h; exact KeepRx.refl _

theorem isa_keep (i : V2.isa.Instr) (s : State) : KeepRx s.mem (V2.isa.exec i s).mem := by
  rcases i with (i | i) | (i | i)
  · exact keep_of_eq (scalar_mem i s)
  · exact keep_of_eq (elem_mem i s)
  · exact lane_keep i s
  · exact keep_of_eq (sm_mem i s)


/-! ## One v2 step keeps the code loaded -/

theorem cl_of_keepRx {p : Program} {m m' : Memory} (h : p.CodeLoaded m) (hk : KeepRx m m') :
    p.CodeLoaded m' := by
  unfold Program.CodeLoaded at h ⊢
  refine ⟨h.1, h.2.1, fun i hi => ?_⟩
  obtain ⟨e1, e2, e3⟩ := h.2.2 i hi
  have hcl := hk _ e2
  simp only [Memory.read8, Memory.perm, Memory.isLazyFree, hcl] at e1 e2 e3 ⊢
  exact ⟨e1, e2, e3⟩

theorem cl_of_keepsFrozen {p : Program} {m m' : Memory} (h : p.CodeLoaded m)
    (hk : m.KeepsFrozen m') : p.CodeLoaded m' := by
  unfold Program.CodeLoaded at h ⊢
  refine ⟨h.1, h.2.1, fun i hi => ?_⟩
  obtain ⟨hb, hp, hlf⟩ := h.2.2 i hi
  have hf : m.Frozen (p.base + BitVec.ofNat 64 i) := by
    unfold Memory.Frozen; rw [hp]; rfl
  obtain ⟨hb', hp', hlf', _⟩ := hk _ hf
  exact ⟨hb'.trans hb, hp'.trans hp, hlf'.trans hlf⟩

theorem fetch_base {p : Program} {m : Memory} {pc : BitVec 64} {i : Instr}
    (h : V2.fetchMem V2.isa p m pc = some (.base i)) : p.fetchMem m pc = some i := by
  unfold V2.fetchMem at h
  unfold Program.fetchMem
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · simp at h
      · unfold V2.decode at h
        rename_i h1 h2 h3
        simp only [h1, h2, h3, if_false, Bool.false_eq_true, Bool.not_eq_true] at *
        revert h
        cases hd : Arm64.decode (m.read32 pc) with
        | none => simp
        | some j => intro h; simp at h; simp [h]

theorem execBase_cases (cpu : V2.Cpu) (p : Program) (i : Instr) (s : State) :
    (V2.execBase cpu p i s).mem = s.mem ∨ V2.execBase cpu p i s = p.evalInst i s := by
  unfold V2.execBase
  split
  · split
    · split
      · left; show ((s.writeReg64 _ cpu.midr).advancePC).mem = s.mem
        rw [advancePC_mem, writeReg64_mem]
      · left; rfl
    · right; rfl
  · right; rfl

theorem step_cl {cpu : V2.Cpu} {p : Program} {s s' : State} (h : V2.Step V2.isa cpu p s s')
    (p' : Program) (hL : p'.CodeLoaded s.mem) : p'.CodeLoaded s'.mem := by
  cases h with
  | exec hr hf =>
    rename_i d
    unfold V2.execDecoded
    split
    · cases d with
      | base i =>
        have hst : Step p s (p.evalInst i s) := Step.exec hr (fetch_base hf)
        show p'.CodeLoaded (V2.execBase cpu p i s).mem
        rcases execBase_cases cpu p i s with h | h
        · rw [h]; exact hL
        · rw [h]; exact Arm64Facts.steps_codeLoaded_v2 (Steps.step hst (Steps.refl _)) hL
      | ext i => exact cl_of_keepRx hL (isa_keep i s)
    · exact hL
  | halt_unmapped hr hf he => exact hL
  | externHook hr he hk hs => exact cl_of_keepsFrozen hL hk
  | extern_fault hr he hn => exact hL

theorem steps_cl {cpu : V2.Cpu} {p : Program} {s s' : State} (h : V2.Steps V2.isa cpu p s s')
    (p' : Program) (hL : p'.CodeLoaded s.mem) : p'.CodeLoaded s'.mem := by
  induction h with
  | refl _ => exact hL
  | step h1 _ ih => exact ih (step_cl h1 p' hL)

end AesGcmAllArm

end
end

section
section
/-! # `OPENSSL_cpuid_setup`, mission D `startupOk`: segments `segU1`–`segU3` (Part A)

`segU1`: `0xb0`–`0xb8` and the `HWCAP_ASIMD` block `0x1d4`–`0x270`; `segU2`: `0xbc`–`0x100`;
`segU3`: `0x104`–`0x108` and `0x1c0`–`0x1d0`, the call of `_armv8_cpuid_probe` (through its
proved contract `publicOk_armv8_cpuid_probe`) and the store of `MIDR_EL1`. The statements are those
of `Blueprint.lean`. Every step goes from an `At` state to an `At` state (`At_of`); the hooked
`getauxval` calls go through `call_aux`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmAllStartup.PartA

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmAllProvInit AesGcmAllStartup
open AesGcmDebian (leBytes)
open AesGcm128.A (ex_strw)

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_orr32i (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (mask : BitVec 64) :
    execInstWithSvc svc (.logicalImm .W32 .ORR (.gpr d) (.gpr n) mask) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64)
        (upd r d (((r n).truncate 32 ||| mask.truncate 32).zeroExtend 64)) sp ps m v := by
  have e : ∀ x : BitVec 64,
      BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 x) ||| mask) =
        BitVec.setWidth 32 x ||| BitVec.setWidth 32 mask := by
    intro x; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show i < 64 by omega]
  simp [execInstWithSvc, evalLogical, State.readReg, State.readReg32, State.writeReg, hd, hn, e]

theorem ex_orr32 (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W32 .ORR (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (((r n).truncate 32 ||| (r k).truncate 32).zeroExtend 64))
        sp ps m v := by
  simp [execInstWithSvc, evalLogical, State.readReg, State.readReg32, State.writeReg, shiftVal,
    shift32, hd, hn, hk]

theorem ex_tst64 (n : BitVec 5) (hn : n ≠ 31#5) (mask : BitVec 64) :
    execInstWithSvc svc (.logicalImm .W64 .ANDS .xzr (.gpr n) mask) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp
        { n := (r n &&& mask).msb, z := r n &&& mask == 0#64, c := false, v := false } m v := by
  simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, hn,
    State.setPState, mkS, State.advancePC, State.readReg64, State.writeReg64, RegFile.read]
  try rfl

theorem ex_csel32 (c : CondCode) (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5)
    (hk : k ≠ 31#5) :
    execInstWithSvc svc (.condSelect .W32 .CSEL (.gpr d) (.gpr n) (.gpr k) c)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d ((if ConditionHolds c ps = true then (r n).truncate 32
        else (r k).truncate 32).zeroExtend 64)) sp ps m v := by
  by_cases h : ConditionHolds c ps = true <;>
    simp [execInstWithSvc, State.readReg, State.readReg32, State.writeReg, hd, hn, hk, h]

theorem ex_tb32 (nz : Bool) (t : BitVec 5) (ht : t ≠ 31#5) (bit : Nat) (off : BitVec 64) :
    execInstWithSvc svc (.tbz .W32 nz (.gpr t) bit off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if (r t).getLsbD bit = nz then pc + off else pc + 4#64) r sp ps m v := by
  cases nz <;> cases h : (r t).getLsbD bit <;> simp [execInstWithSvc, ht, h]

end exec


section
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)} {s0 : State}
  {ea : BitVec 64} {H : SepProp}

/-- Rebuild `At` for a state `mkS s …` derived from an `At` state `s`. -/
theorem At_of {k : Nat} {rr mm c e : BitVec 32} {s : State}
    (h : At pl ex s0 ea H k rr mm c e s) {k' : Nat} {rr' mm' c' e' : BitVec 32}
    {pc : BitVec 64} {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128}
    (hpc : pc = pl.base + BitVec.ofNat 64 (F0 + k'))
    (hr : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → r j = s.regs.regs j)
    (hv : ∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat < 16 →
      (v j).truncate 64 = (s.vregs.regs j).truncate 64)
    (hCL : (P pl ex).CodeLoaded m)
    (hm : m ⊨ armcapWords pl 1#32 rr' mm' c' ∗ memRegion (s0.sp - 4128#64) 4096 ∗
      Glibc.errnoAt ea e' ∗ H) :
    At pl ex s0 ea H k' rr' mm' c' e' (mkS s pc r s.sp ps m v) := by
  refine ⟨h.run, hpc, h.sp, ?_, ?_, ?_, ?_, h.al, hCL, hm⟩
  · show r 19#5 = _; rw [hr 19#5 (by decide) (by decide)]; exact h.x19
  · show r 29#5 = _; rw [hr 29#5 (by decide) (by decide)]; exact h.x29
  · intro j h1 h2; show r j = _; rw [hr j (by omega) (by omega)]; exact h.kept j h1 h2
  · intro j h1 h2; show (v j).truncate 64 = _; rw [hv j h1 h2]; exact h.vk j h1 h2

theorem cap_rd {m : Memory} {t rr mm c : BitVec 32} {R : SepProp}
    (h : m ⊨ armcapWords pl t rr mm c ∗ R) :
    m.canRead (pl.ρ "OPENSSL_armcap_P") 4 = true ∧ m.read32 (pl.ρ "OPENSSL_armcap_P") = c :=
  w32_read (F := (pl.ρ "trigger.0 [libcrypto_lib_armcap]" ↦ₛ leBytes 4 t) ∗
    (pl.ρ "OPENSSL_armv8_rsa_neonized" ↦ₛ leBytes 4 rr) ∗
    (pl.ρ "OPENSSL_arm_midr" ↦ₛ leBytes 4 mm) ∗ R)
    (Satisfies.of_eq h (by simp only [armcapWords, sepConj_assoc]; ac_rfl))

theorem cap_wr {m : Memory} {t rr mm c : BitVec 32} {R : SepProp}
    (h : m ⊨ armcapWords pl t rr mm c ∗ R) (c' : BitVec 32) :
    m.canWrite (pl.ρ "OPENSSL_armcap_P") 4 = true ∧
      m.write32 (pl.ρ "OPENSSL_armcap_P") c' ⊨ armcapWords pl t rr mm c' ∗ R := by
  have := w32_write (a := pl.ρ "OPENSSL_armcap_P") (w := c)
    (F := (pl.ρ "trigger.0 [libcrypto_lib_armcap]" ↦ₛ leBytes 4 t) ∗
    (pl.ρ "OPENSSL_armv8_rsa_neonized" ↦ₛ leBytes 4 rr) ∗
    (pl.ρ "OPENSSL_arm_midr" ↦ₛ leBytes 4 mm) ∗ R)
    (Satisfies.of_eq h (by simp only [armcapWords, sepConj_assoc]; ac_rfl)) c'
  exact ⟨this.1, Satisfies.of_eq this.2 (by simp only [armcapWords, sepConj_assoc]; ac_rfl)⟩

theorem midr_wr {m : Memory} {t rr mm c : BitVec 32} {R : SepProp}
    (h : m ⊨ armcapWords pl t rr mm c ∗ R) (mm' : BitVec 32) :
    m.canWrite (pl.ρ "OPENSSL_arm_midr") 4 = true ∧
      m.write32 (pl.ρ "OPENSSL_arm_midr") mm' ⊨ armcapWords pl t rr mm' c ∗ R := by
  have := w32_write (a := pl.ρ "OPENSSL_arm_midr") (w := mm)
    (F := (pl.ρ "trigger.0 [libcrypto_lib_armcap]" ↦ₛ leBytes 4 t) ∗
    (pl.ρ "OPENSSL_armv8_rsa_neonized" ↦ₛ leBytes 4 rr) ∗
    (pl.ρ "OPENSSL_armcap_P" ↦ₛ leBytes 4 c) ∗ R)
    (Satisfies.of_eq h (by simp only [armcapWords, sepConj_assoc]; ac_rfl)) mm'
  exact ⟨this.1, Satisfies.of_eq this.2 (by simp only [armcapWords, sepConj_assoc]; ac_rfl)⟩

theorem getauxval_mem : "getauxval" ∈ opensslDebianAesGcmAllText.externs := by
  rw [text_externs]; decide

theorem getauxval_none : lookup "getauxval" T.symbols = none := by decide +kernel

/-- `bl getauxval` at offset `k` with `x0 = t` and `aux t = some w`: the state after the
return, with `x0 = w` and everything of `At` kept. -/
theorem call_aux (hE : EnvOk pl ex) {aux : BitVec 64 → Option (BitVec 64)}
    (hA : HookSat ex "getauxval" (Glibc.getauxvalSpec aux ea)) {t w : BitVec 64}
    (hw : aux t = some w) {k i : Nat} (hc : blChk (F0 + k) "getauxval" = true)
    (hwi : WS[i]? = some 0x94000000#32) (hoff : k = 4 * i)
    {rr mm c e : BitVec 32} {s : State} (h : At pl ex s0 ea H k rr mm c e s)
    (h0 : s.regs.regs 0#5 = t) {Q : State → Prop}
    (hcont : ∀ s', At pl ex s0 ea H (k + 4) rr mm c e s' → s'.regs.regs 0#5 = w →
      Reach cpu (P pl ex) s' Q) :
    Reach cpu (P pl ex) s Q := by
  have hP := placeable hE
  rw [← mkS_self s, h.pc]
  unfold blChk at hc
  split at hc
  · rename_i r1 h1
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hc
    obtain ⟨⟨⟨k1, es⟩, ea1⟩, hb⟩ := hc
    have f := fetch_bl hP h.code h1 k1 hb (wordAt_i slS hwi (by simp only [F0]; omega))
    refine Reach.mk h.run f ?_
    rw [ex_bl, target_extern es ea1 getauxval_none, BitVec.add_comm, BitVec.sub_add_cancel]
    have hal : s.sp &&& 0b1111#64 = 0#64 := by
      rw [h.sp]; exact al16_sub s0.sp 32 rfl (by decide) h.al
    have estk : s.sp - BitVec.ofNat 64 4096 = s0.sp - 4128#64 := by rw [h.sp]; bv_omega
    refine hook_entry hE getauxval_mem (Glibc.getauxvalSpec aux ea) (t, e) hA
      (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) rfl
      (armcapWords pl 1#32 rr mm c ∗ H) h.run hal h.code ?_ ?_
    · simp only [Glibc.getauxvalSpec, VerifiedLibraries.Musl.cExtern, sepConj_assoc]
      rw [sat_pure_sep]
      refine ⟨?_, ?_⟩
      · simp [State.readReg64, mkS, RegFile.read, h0]
      · simp only [VerifiedLibraries.Musl.externStack, ProofLib.stackAt, mkS_sp, estk]
        exact Satisfies.of_eq h.mem (by ac_rfl)
    intro sf ret hp
    simp only [Glibc.getauxvalSpec, VerifiedLibraries.Musl.cExtern,
      VerifiedLibraries.Musl.externStack, ProofLib.stackAt, mkS_sp, estk, sepConj_assoc] at hp
    rw [sat_pure_sep] at hp
    obtain ⟨hx0, hp⟩ := hp
    have he : Glibc.auxErrno aux t e = e := by simp [Glibc.auxErrno, hw]
    rw [he] at hp
    have kk : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 29 → sf.regs.regs j = s.regs.regs j := by
      intro j h1 h2
      rw [ret.kept j h1 (by omega)]
      have : j ≠ 30#5 := by intro e; subst e; simp at h2
      simp [upd_apply, this]
    refine hcont sf ⟨ret.running, ?_, ?_, ?_, ?_, ?_, ?_, h.al, ret.code, ?_⟩ ?_
    · rw [ret.pc, upd_same, pc4, Nat.add_assoc]
    · rw [ret.sp, h.sp]
    · rw [kk 19#5 (by decide) (by decide)]; exact h.x19
    · rw [ret.kept 29#5 (by decide) (by decide)]
      simp only [upd_apply, show (29#5 : BitVec 5) ≠ 30#5 by decide, if_false]; exact h.x29
    · intro j h1 h2; rw [kk j (by omega) h2]; exact h.kept j h1 h2
    · intro j h1 h2; rw [ret.vkept j h1 h2]; exact h.vk j h1 h2
    · exact Satisfies.of_eq hp (by ac_rfl)
    · simpa [State.readReg64, Reg.x0, RegFile.read, hw] using hx0
  · cases hc

theorem pcs (b : BitVec 64) (k : Nat) : b + BitVec.ofNat 64 (F0 + k) + 4#64 =
    b + BitVec.ofNat 64 (F0 + (k + 4)) := by rw [pc4, Nat.add_assoc]

/-- `mov x0, #imm` at `k`. -/
theorem mov0_at {k i : Nat} (hP : opensslDebianAesGcmAllLib.Placeable pl) {w : BitVec 32}
    {imm : BitVec 16} (hw : WS[i]? = some w) (hoff : k = 4 * i)
    (hr : T.relocAt? (F0 + k) = none)
    (hd : decode w = some (.moveWide .W64 .MOVZ (.gpr 0#5) imm 0))
    {rr mm c e : BitVec 32} {s : State} (h : At pl ex s0 ea H k rr mm c e s) {Q : State → Prop}
    (hcont : ∀ s', At pl ex s0 ea H (k + 4) rr mm c e s' →
      s'.regs.regs = upd s.regs.regs 0#5 (imm.zeroExtend 64) → Reach cpu (P pl ex) s' Q) :
    Reach cpu (P pl ex) s Q := by
  have h' := h
  rw [← mkS_self s, h.pc]
  refine stepI h.run hP h.code slS (by decide) (by decide) hw (by simp only [F0]; omega) hr hd ?_
  rw [ex_movz64 _ (by decide), pcs]
  refine hcont _ (At_of h rfl (fun j h1 h2 => ?_) (fun _ _ _ => rfl) h.code h.mem) rfl
  have : j ≠ 0#5 := by intro e; subst e; simp at h1
  simp [upd_apply, this]

/-- `tbz`/`tbnz w0, #b` at `k`, to `k1`. -/
theorem tb_at {k i k1 : Nat} (hP : opensslDebianAesGcmAllLib.Placeable pl) {w : BitVec 32}
    {nz : Bool} {b : Nat} {off : BitVec 64} (hw : WS[i]? = some w) (hoff : k = 4 * i)
    (hr : T.relocAt? (F0 + k) = none)
    (hd : decode w = some (.tbz .W32 nz (.gpr 0#5) b off))
    (hk1 : BitVec.ofNat 64 (F0 + k) + off = BitVec.ofNat 64 (F0 + k1))
    {rr mm c e : BitVec 32} {s : State} (h : At pl ex s0 ea H k rr mm c e s) {Q : State → Prop}
    (htk : (s.regs.regs 0#5).getLsbD b = nz → ∀ s', At pl ex s0 ea H k1 rr mm c e s' →
      s'.regs.regs = s.regs.regs → Reach cpu (P pl ex) s' Q)
    (hnt : (s.regs.regs 0#5).getLsbD b = !nz → ∀ s', At pl ex s0 ea H (k + 4) rr mm c e s' →
      s'.regs.regs = s.regs.regs → Reach cpu (P pl ex) s' Q) :
    Reach cpu (P pl ex) s Q := by
  rw [← mkS_self s, h.pc]
  refine stepI h.run hP h.code slS (by decide) (by decide) hw (by simp only [F0]; omega) hr hd ?_
  rw [ex_tb32 _ _ (by decide)]
  by_cases hb : (s.regs.regs 0#5).getLsbD b = nz
  · rw [if_pos hb]
    refine htk hb _ (At_of h (by rw [BitVec.add_assoc, hk1]) (fun _ _ _ => rfl)
      (fun _ _ _ => rfl) h.code h.mem) rfl
  · rw [if_neg hb, pcs]
    refine hnt (by cases nz <;> simpa using hb) _
      (At_of h rfl (fun _ _ _ => rfl) (fun _ _ _ => rfl) h.code h.mem) rfl

/-- `b` at `k`, to `k1`. -/
theorem b_at {k i k1 : Nat} (hP : opensslDebianAesGcmAllLib.Placeable pl) {w : BitVec 32}
    {off : BitVec 64} (hw : WS[i]? = some w) (hoff : k = 4 * i)
    (hr : T.relocAt? (F0 + k) = none) (hd : decode w = some (.b off))
    (hk1 : BitVec.ofNat 64 (F0 + k) + off = BitVec.ofNat 64 (F0 + k1))
    {rr mm c e : BitVec 32} {s : State} (h : At pl ex s0 ea H k rr mm c e s) {Q : State → Prop}
    (hcont : ∀ s', At pl ex s0 ea H k1 rr mm c e s' → s'.regs.regs = s.regs.regs →
      Reach cpu (P pl ex) s' Q) :
    Reach cpu (P pl ex) s Q := by
  rw [← mkS_self s, h.pc]
  refine stepI h.run hP h.code slS (by decide) (by decide) hw (by simp only [F0]; omega) hr hd ?_
  rw [ex_b]
  exact hcont _ (At_of h (by rw [BitVec.add_assoc, hk1]) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) h.code h.mem) rfl

/-- `ldr wt, [x19]; orr wt, wt, #M; str wt, [x19]` at `k`. -/
theorem rmw_at {k i : Nat} (hP : opensslDebianAesGcmAllLib.Placeable pl) {t : BitVec 5}
    (ht : t ≠ 31#5) (ht19 : t.toNat < 19) {M : BitVec 64} {wl wo ws : BitVec 32}
    (h1 : WS[i]? = some wl) (h2 : WS[i + 1]? = some wo) (h3 : WS[i + 2]? = some ws)
    (hoff : k = 4 * i)
    (r1 : T.relocAt? (F0 + k) = none) (r2 : T.relocAt? (F0 + (k + 4)) = none)
    (r3 : T.relocAt? (F0 + (k + 4 + 4)) = none)
    (d1 : decode wl = some (.ldr .W32 .W32 false (.gpr t) (.Offset (.gpr 19#5) 0#64)))
    (d2 : decode wo = some (.logicalImm .W32 .ORR (.gpr t) (.gpr t) M))
    (d3 : decode ws = some (.str .W32 (.gpr t) (.Offset (.gpr 19#5) 0#64)))
    {rr mm c e : BitVec 32} {s : State} (h : At pl ex s0 ea H k rr mm c e s) {Q : State → Prop}
    (hcont : ∀ s', At pl ex s0 ea H (k + 12) rr mm (c ||| M.truncate 32) e s' →
      (∀ j, j ≠ t → s'.regs.regs j = s.regs.regs j) → Reach cpu (P pl ex) s' Q) :
    Reach cpu (P pl ex) s Q := by
  have hrd := cap_rd h.mem
  rw [← mkS_self s, h.pc]
  refine stepI h.run hP h.code slS (by decide) (by decide) h1 (by simp only [F0]; omega) r1 d1 ?_
  rw [ex_ldrw _ _ ht (by decide) _ (by rw [BitVec.add_zero, h.x19]; exact hrd.1), pcs,
    BitVec.add_zero, h.x19, hrd.2]
  refine stepI h.run hP h.code slS (by decide) (by decide) h2 (by simp only [F0]; omega) r2 d2 ?_
  rw [ex_orr32i _ _ ht ht, pcs]
  have hwr := cap_wr h.mem (c ||| M.truncate 32)
  refine stepCI h.run hP h.code slS (by decide) (by decide) h3 (by simp only [F0]; omega) r3 d3 ?_
  have e19 : upd (upd s.regs.regs t (BitVec.zeroExtend 64 c)) t
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (upd s.regs.regs t (BitVec.zeroExtend 64 c) t) |||
        BitVec.truncate 32 M)) 19#5 = pl.ρ "OPENSSL_armcap_P" := by
    have : (19#5 : BitVec 5) ≠ t := by intro e; subst e; simp at ht19
    simp only [upd_apply, if_neg this]; exact h.x19
  rw [ex_strw _ _ ht (by decide) _ (by rw [BitVec.add_zero, e19]; exact hwr.1), pcs,
    BitVec.add_zero, e19]
  intro hCL
  simp only [upd_same, mkS_mem] at hCL ⊢
  have ec : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 c : BitVec 64) ||| BitVec.truncate 32 M) : BitVec 64) =
      c ||| M.truncate 32 := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [hj]
  rw [ec] at hCL ⊢
  refine hcont _ (At_of h (by rw [show k + 12 = k + 4 + 4 + 4 by omega]) (fun j h1 h2 => ?_)
    (fun _ _ _ => rfl) hCL hwr.2) (fun j hj => ?_)
  · have : j ≠ t := by intro e; subst e; omega
    simp [upd_apply, this]
  · simp [mkS, upd_apply, hj]

theorem ofs16 (k : Nat) : BitVec.ofNat 64 (F0 + k) + 16#64 = BitVec.ofNat 64 (F0 + (k + 16)) := by
  rw [show F0 + (k + 16) = (F0 + k) + 16 by omega, BitVec.ofNat_add (F0 + k) 16]

/-- `tbz w0, #b, k+16; ldr wt, [x19]; orr wt, wt, #(1 << n); str wt, [x19]` at `k`. -/
theorem tbrmw_at {k i : Nat} (hP : opensslDebianAesGcmAllLib.Placeable pl) {t : BitVec 5}
    (ht : t ≠ 31#5) (ht19 : t.toNat < 19) {b n : Nat} {M : BitVec 64} (hM : M.truncate 32 = 1#32 <<< n)
    {w0 wl wo ws : BitVec 32} (h0 : WS[i]? = some w0)
    (h1 : WS[i + 1]? = some wl) (h2 : WS[i + 1 + 1]? = some wo) (h3 : WS[i + 1 + 2]? = some ws)
    (hoff : k = 4 * i) (r0 : T.relocAt? (F0 + k) = none)
    (r1 : T.relocAt? (F0 + (k + 4)) = none) (r2 : T.relocAt? (F0 + (k + 4 + 4)) = none)
    (r3 : T.relocAt? (F0 + (k + 4 + 4 + 4)) = none)
    (d0 : decode w0 = some (.tbz .W32 false (.gpr 0#5) b 16#64))
    (d1 : decode wl = some (.ldr .W32 .W32 false (.gpr t) (.Offset (.gpr 19#5) 0#64)))
    (d2 : decode wo = some (.logicalImm .W32 .ORR (.gpr t) (.gpr t) M))
    (d3 : decode ws = some (.str .W32 (.gpr t) (.Offset (.gpr 19#5) 0#64)))
    {rr mm c e : BitVec 32} {s : State} (h : At pl ex s0 ea H k rr mm c e s) {X : BitVec 64}
    (hX : s.regs.regs 0#5 = X) {Q : State → Prop}
    (hcont : ∀ s', At pl ex s0 ea H (k + 16) rr mm (c ||| bitIf (X.getLsbD b) n) e s' →
      (∀ j, j ≠ t → s'.regs.regs j = s.regs.regs j) → Reach cpu (P pl ex) s' Q) :
    Reach cpu (P pl ex) s Q := by
  refine tb_at hP h0 hoff r0 d0 (ofs16 k) h (fun hb s' h' hr => ?_) (fun hb s' h' hr => ?_)
  · rw [hX] at hb
    have e0 : c ||| bitIf (X.getLsbD b) n = c := by simp [bitIf, hb]
    exact hcont s' (by rw [e0]; exact h') (fun j _ => by rw [hr])
  · rw [hX] at hb
    refine rmw_at hP ht ht19 h1 h2 h3 (by omega) r1 r2 r3 d1 d2 d3 h' fun s'' h'' hr'' => ?_
    have e1 : c ||| bitIf (X.getLsbD b) n = c ||| M.truncate 32 := by simp [bitIf, hb, hM]
    refine hcont s'' (by rw [e1, show k + 16 = k + 4 + 12 by omega]; exact h'') (fun j hj => ?_)
    rw [hr'' j hj, hr]

end

section
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)} {s0 : State}
  {ea : BitVec 64} {H : SepProp} {e : BitVec 32}

/-- A GOT access (`adrp xn; ldr xn, [xn]`) to a data object `sym` (not a symbol of the block). -/
theorem got_data (hE : EnvOk pl ex) {off i : Nat} {sym : String} {n : BitVec 5} {w1 w2 : BitVec 32}
    (hc : gotChk off sym = true) (hg : T.gotPairAt off = true)
    (hsym : lookup sym T.symbols = none)
    (hw1 : WS[i]? = some w1) (hw2 : WS[i + 1]? = some w2) (hoff : off = F0 + 4 * i)
    (hrd : w1.extractLsb' 0 5 = n)
    {sb : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : sb.status = .Running)
    (hCL : (P pl ex).CodeLoaded m)
    (h : Reach cpu (P pl ex) (mkS sb (pl.base + BitVec.ofNat 64 (off + 8))
      (upd r n (pl.ρ sym)) sp ps m v) Q) :
    Reach cpu (P pl ex) (mkS sb (pl.base + BitVec.ofNat 64 off) r sp ps m v) Q := by
  unfold gotChk at hc
  split at hc
  · rename_i r1 r2 h1 h2
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨k, es⟩, ea⟩ := hc
    have hd : AesGcmDebianAll.gotDirect pl off = true := by
      have := gotRelaxed hE r1 (reloc_mem h1) k
      rwa [reloc_off h1] at this
    refine got_direct (placeable hE) h1 h2 hg hd (wordAt_i slS hw1 hoff)
      (wordAt_i slS hw2 (off := off + 4) (by simp only [F0] at hoff; omega)) hrd hrun hCL ?_
    rw [target_extern es ea hsym]
    exact h
  · cases hc

theorem midr_none : lookup "OPENSSL_arm_midr" T.symbols = none := by decide +kernel

/-- `0x210`–`0x270` of the `HWCAP_ASIMD` block, ending at `0xbc`. -/
theorem asimd_tail (hE : EnvOk pl ex) {C : BitVec 32} {X : BitVec 64}
    {s : State} (h : At pl ex s0 ea H 0x210 0#32 0#32 C e s) (hX : s.regs.regs 0#5 = X) :
    Reach cpu (P pl ex) s (At pl ex s0 ea H 0xbc 0#32 0#32
      (C ||| bitIf (X.getLsbD 6) 4 ||| bitIf (X.getLsbD 19) 10 ||| bitIf (X.getLsbD 21) 6 |||
        bitIf (X.getLsbD 11) 7 ||| bitIf (X.getLsbD 18) 9 ||| bitIf (X.getLsbD 17) 11) e) := by
  have hP := placeable hE
  refine tbrmw_at hP (t := 1#5) (by decide) (by decide) (b := 6) (n := 4) rfl (i := 132) rfl rfl rfl
    rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl rfl rfl h hX fun s1 h1 r1 => ?_
  have x1 : s1.regs.regs 0#5 = X := by rw [r1 0#5 (by decide), hX]
  refine tbrmw_at hP (t := 1#5) (by decide) (by decide) (b := 19) (n := 10) rfl (i := 136) rfl rfl
    rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl rfl rfl h1 x1 fun s2 h2 r2 => ?_
  have x2 : s2.regs.regs 0#5 = X := by rw [r2 0#5 (by decide), x1]
  refine tbrmw_at hP (t := 1#5) (by decide) (by decide) (b := 21) (n := 6) rfl (i := 140) rfl rfl
    rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl rfl rfl h2 x2 fun s3 h3 r3 => ?_
  have x3 : s3.regs.regs 0#5 = X := by rw [r3 0#5 (by decide), x2]
  refine tbrmw_at hP (t := 1#5) (by decide) (by decide) (b := 11) (n := 7) rfl (i := 144) rfl rfl
    rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl rfl rfl h3 x3 fun s4 h4 r4 => ?_
  have x4 : s4.regs.regs 0#5 = X := by rw [r4 0#5 (by decide), x3]
  refine tbrmw_at hP (t := 1#5) (by decide) (by decide) (b := 18) (n := 9) rfl (i := 148) rfl rfl
    rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl rfl rfl h4 x4 fun s5 h5 r5 => ?_
  have x5 : s5.regs.regs 0#5 = X := by rw [r5 0#5 (by decide), x4]
  refine tb_at hP (i := 152) (k1 := 0xbc) (nz := false) (b := 17) (off := 0xfffffffffffffe5c#64)
    rfl rfl (by decide +kernel) rfl (by decide) h5 (fun hb s6 h6 _ => ?_) (fun hb s6 h6 _ => ?_)
  · rw [x5] at hb
    refine Reach.done ?_
    have e0 : ∀ D : BitVec 32, D ||| bitIf (X.getLsbD 17) 11 = D := by
      intro D; simp only [bitIf, hb, Bool.false_eq_true, if_false, BitVec.or_zero]
    rw [e0]; exact h6
  · rw [x5] at hb
    refine rmw_at hP (t := 0#5) (by decide) (by decide) (i := 153) rfl rfl rfl rfl
      (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl h6 fun s7 h7 _ => ?_
    refine b_at hP (i := 156) (k1 := 0xbc) rfl rfl (by decide +kernel) rfl (by decide) h7
      fun s8 h8 _ => Reach.done ?_
    have e1 : bitIf (X.getLsbD 17) 11 = (0x0000080000000800#64 : BitVec 64).truncate 32 := by
      simp [bitIf, hb]
    rw [e1]; exact h8

theorem tst_bit (x : BitVec 64) (n : Nat) (hn : n < 64) :
    (x &&& 1#64 <<< n == 0#64) = !x.getLsbD n := by
  cases hb : x.getLsbD n
  · simp only [Bool.not_false, beq_iff_eq]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one, BitVec.getLsbD_zero]
    by_cases e : i = n
    · subst e; simp [hb]
    · have : i - n ≠ 0 ∨ i < n := by omega
      rcases this with h | h <;> simp [h]
  · simp only [Bool.not_true, beq_eq_false_iff_ne, ne_eq]
    intro e
    have := congrArg (fun y => y.getLsbD n) e
    simp [hn] at this
    simp [BitVec.getLsbD_eq_getElem hn, this] at hb

/-- `0x200`–`0x270`: the first store of the `HWCAP_ASIMD` block (`w1 = V`) and the rest. -/
theorem asimd_200 (hE : EnvOk pl ex) {s2 : State} (h2 : At pl ex s0 ea H 0x1dc 0#32 0#32 0#32 e s2)
    {X : BitVec 64} {V : BitVec 32} {R : BitVec 5 → BitVec 64} {ps : PState}
    (hR1 : R 1#5 = V.zeroExtend 64) (hR0 : R 0#5 = X)
    (hRk : ∀ j : BitVec 5, 19 ≤ j.toNat → R j = s2.regs.regs j) :
    Reach cpu (P pl ex) (mkS s2 (pl.base + BitVec.ofNat 64 (F0 + 0x200)) R s2.sp ps s2.mem
      s2.vregs.regs) (At pl ex s0 ea H 0xbc 0#32 0#32
      (V ||| bitIf (X.getLsbD 5) 3 ||| bitIf (X.getLsbD 6) 4 ||| bitIf (X.getLsbD 19) 10 |||
        bitIf (X.getLsbD 21) 6 ||| bitIf (X.getLsbD 11) 7 ||| bitIf (X.getLsbD 18) 9 |||
        bitIf (X.getLsbD 17) 11) e) := by
  have hP := placeable hE
  have hR19 : R 19#5 = pl.ρ "OPENSSL_armcap_P" := by rw [hRk 19#5 (by decide)]; exact h2.x19
  have tz : ∀ y : BitVec 32, (y.zeroExtend 64).truncate 32 = y := by
    intro y; apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [hj]
  have hwr := cap_wr h2.mem V
  -- str w1, [x19]
  refine stepCI h2.run hP h2.code slS (by decide) (by decide) (i := 128) rfl rfl (by decide +kernel)
    (ins := .str .W32 (.gpr 1#5) (.Offset (.gpr 19#5) 0#64)) rfl ?_
  rw [ex_strw _ _ (by decide) (by decide) _ (by rw [BitVec.add_zero, hR19]; exact hwr.1), pcs,
    BitVec.add_zero, hR19, hR1, tz]
  intro hCL
  rw [mkS_mem] at hCL
  -- tbz w0, #5, 0x210
  refine stepI h2.run hP hCL slS (by decide) (by decide) (i := 129) rfl rfl (by decide +kernel)
    (ins := .tbz .W32 false (.gpr 0#5) 5 0xc#64) rfl ?_
  rw [ex_tb32 _ _ (by decide), hR0]
  have hk : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → R j = s2.regs.regs j :=
    fun j h1 _ => hRk j h1
  by_cases hb : X.getLsbD 5 = false
  · rw [if_pos hb]
    have e0 : V ||| bitIf (X.getLsbD 5) 3 = V := by simp only [bitIf, hb]; simp
    rw [e0]
    exact asimd_tail hE (At_of h2 (k' := 0x210) (by rw [BitVec.add_assoc]; rfl) hk
      (fun _ _ _ => rfl) hCL hwr.2) (by simp [mkS, hR0])
  · rw [if_neg hb, pcs]
    have hb' : X.getLsbD 5 = true := by simpa using hb
    -- orr w1, w1, #8
    refine stepI h2.run hP hCL slS (by decide) (by decide) (i := 130) rfl rfl (by decide +kernel)
      (ins := .logicalImm .W32 .ORR (.gpr 1#5) (.gpr 1#5) 0x0000000800000008#64) rfl ?_
    rw [ex_orr32i _ _ (by decide) (by decide), pcs]
    have hwr2 := cap_wr hwr.2 (V ||| bitIf (X.getLsbD 5) 3)
    -- str w1, [x19]
    refine stepCI h2.run hP hCL slS (by decide) (by decide) (i := 131) rfl rfl (by decide +kernel)
      (ins := .str .W32 (.gpr 1#5) (.Offset (.gpr 19#5) 0#64)) rfl ?_
    have e8 : (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (R 1#5) |||
        BitVec.truncate 32 0x0000000800000008#64) : BitVec 64)) = V ||| bitIf (X.getLsbD 5) 3 := by
      rw [tz, hR1, tz, hb']; rfl
    rw [ex_strw _ _ (by decide) (by decide) _ (by simpa [upd_apply, hR19] using hwr2.1), pcs]
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false, BitVec.add_zero, hR19, e8]
    intro hCL2
    rw [mkS_mem] at hCL2
    refine asimd_tail hE (At_of h2 (k' := 0x210) rfl (fun j h1 h2 => ?_)
      (fun _ _ _ => rfl) hCL2 hwr2.2) (by simp [mkS, hR0])
    have : j ≠ 1#5 := by intro e; subst e; simp at h1
    simp [upd_apply, this, hRk j h1]

/-- The `HWCAP_ASIMD` block `0x1d4`–`0x270`. -/
theorem asimd (hE : EnvOk pl ex) {aux : BitVec 64 → Option (BitVec 64)}
    (hA : HookSat ex "getauxval" (Glibc.getauxvalSpec aux ea)) (h16 : aux 16#64 = some cpu.hwcap)
    {s : State} (h : At pl ex s0 ea H 0x1d4 0#32 0#32 0#32 e s) :
    Reach cpu (P pl ex) s (At pl ex s0 ea H 0xbc 0#32 0#32
      ((bitIf true 0 ||| bitIf (cpu.hwcap.getLsbD 3) 2 ||| bitIf (cpu.hwcap.getLsbD 4) 5) |||
        bitIf (cpu.hwcap.getLsbD 5) 3 |||
        bitIf (cpu.hwcap.getLsbD 6) 4 ||| bitIf (cpu.hwcap.getLsbD 19) 10 |||
        bitIf (cpu.hwcap.getLsbD 21) 6 ||| bitIf (cpu.hwcap.getLsbD 11) 7 |||
        bitIf (cpu.hwcap.getLsbD 18) 9 ||| bitIf (cpu.hwcap.getLsbD 17) 11) e) := by
  have hP := placeable hE
  refine mov0_at hP (i := 117) rfl rfl (by decide +kernel) rfl h fun s1 h1 r1 => ?_
  refine call_aux hE hA h16 (i := 118) (by decide +kernel) rfl rfl h1 (by rw [r1]; rfl)
    fun s2 h2 x2 => ?_
  have hrd := cap_rd h2.mem
  rw [← mkS_self s2, h2.pc]
  -- ldr w1, [x19]
  refine stepI h2.run hP h2.code slS (by decide) (by decide) (i := 119) rfl rfl (by decide +kernel)
    (ins := .ldr .W32 .W32 false (.gpr 1#5) (.Offset (.gpr 19#5) 0#64)) rfl ?_
  rw [ex_ldrw _ _ (by decide) (by decide) _ (by rw [BitVec.add_zero, h2.x19]; exact hrd.1), pcs,
    BitVec.add_zero, h2.x19, hrd.2]
  -- tst x0, #8
  refine stepI h2.run hP h2.code slS (by decide) (by decide) (i := 120) rfl rfl (by decide +kernel)
    (ins := .logicalImm .W64 .ANDS .xzr (.gpr 0#5) 8#64) rfl ?_
  rw [ex_tst64 _ (by decide), pcs]
  -- mov w3, #5
  refine stepI h2.run hP h2.code slS (by decide) (by decide) (i := 121) rfl rfl (by decide +kernel)
    (ins := .moveWide .W32 .MOVZ (.gpr 3#5) 5#16 0) rfl ?_
  rw [ex_movz32 _ (by decide), pcs]
  -- orr w2, w1, #1
  refine stepI h2.run hP h2.code slS (by decide) (by decide) (i := 122) rfl rfl (by decide +kernel)
    (ins := .logicalImm .W32 .ORR (.gpr 2#5) (.gpr 1#5) 0x0000000100000001#64) rfl ?_
  rw [ex_orr32i _ _ (by decide) (by decide), pcs]
  -- orr w1, w1, w3
  refine stepI h2.run hP h2.code slS (by decide) (by decide) (i := 123) rfl rfl (by decide +kernel)
    (ins := .logicalShift .W32 .ORR (.gpr 1#5) (.gpr 1#5) (.gpr 3#5) .LSL 0) rfl ?_
  rw [ex_orr32 _ _ _ (by decide) (by decide) (by decide), pcs]
  -- csel w1, w1, w2, ne
  refine stepI h2.run hP h2.code slS (by decide) (by decide) (i := 124) rfl rfl (by decide +kernel)
    (ins := .condSelect .W32 .CSEL (.gpr 1#5) (.gpr 1#5) (.gpr 2#5) .NE) rfl ?_
  rw [ex_csel32 _ _ _ _ (by decide) (by decide) (by decide), pcs]
  -- tst x0, #0x10
  refine stepI h2.run hP h2.code slS (by decide) (by decide) (i := 125) rfl rfl (by decide +kernel)
    (ins := .logicalImm .W64 .ANDS .xzr (.gpr 0#5) 0x10#64) rfl ?_
  rw [ex_tst64 _ (by decide), pcs]
  -- orr w2, w1, #0x20
  refine stepI h2.run hP h2.code slS (by decide) (by decide) (i := 126) rfl rfl (by decide +kernel)
    (ins := .logicalImm .W32 .ORR (.gpr 2#5) (.gpr 1#5) 0x0000002000000020#64) rfl ?_
  rw [ex_orr32i _ _ (by decide) (by decide), pcs]
  -- csel w1, w2, w1, ne
  refine stepI h2.run hP h2.code slS (by decide) (by decide) (i := 127) rfl rfl (by decide +kernel)
    (ins := .condSelect .W32 .CSEL (.gpr 1#5) (.gpr 2#5) (.gpr 1#5) .NE) rfl ?_
  rw [ex_csel32 _ _ _ _ (by decide) (by decide) (by decide), pcs]
  have tz : ∀ y : BitVec 32, (y.zeroExtend 64).truncate 32 = y := by
    intro y; apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [hj]
  have t3 : (cpu.hwcap &&& 8#64 == 0#64) = !cpu.hwcap.getLsbD 3 := tst_bit _ 3 (by decide)
  have t4 : (cpu.hwcap &&& 16#64 == 0#64) = !cpu.hwcap.getLsbD 4 := tst_bit _ 4 (by decide)
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, x2, tz, ConditionHolds, t3, t4,
    Bool.not_not, BitVec.zero_or]
  refine asimd_200 hE h2 ?_ ?_ ?_
  · simp only [upd_apply, BitVec.reduceEq, if_true]
    cases cpu.hwcap.getLsbD 3 <;> cases cpu.hwcap.getLsbD 4 <;> decide
  · simp only [upd_apply, BitVec.reduceEq, if_false, x2]
  · intro j hj
    have n1 : j ≠ 1#5 := by intro e; subst e; simp at hj
    have n2 : j ≠ 2#5 := by intro e; subst e; simp at hj
    have n3 : j ≠ 3#5 := by intro e; subst e; simp at hj
    simp [upd_apply, n1, n2, n3]

end

section
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)} {s0 : State}
  {ea : BitVec 64} {H : SepProp} {e : BitVec 32}

/-- `0xb0`–`0xb8`, and the `HWCAP_ASIMD` block `0x1d4`–`0x270` when bit 1 of `AT_HWCAP` is set. -/
theorem segU1 (hE : EnvOk pl ex) {aux : BitVec 64 → Option (BitVec 64)}
    (hA : HookSat ex "getauxval" (Glibc.getauxvalSpec aux ea)) (h16 : aux 16#64 = some cpu.hwcap)
    {s : State} (h : At pl ex s0 ea H 0xb0 0#32 0#32 0#32 e s) :
    Reach cpu (P pl ex) s (At pl ex s0 ea H 0xbc 0#32 0#32 (capA cpu.hwcap) e) := by
  have hP := placeable hE
  refine mov0_at hP (i := 44) rfl rfl (by decide +kernel) rfl h fun s1 h1 r1 => ?_
  refine call_aux hE hA h16 (i := 45) (by decide +kernel) rfl rfl h1 (by rw [r1]; rfl)
    fun s2 h2 x2 => ?_
  refine tb_at hP (i := 46) (k1 := 0x1d4) (nz := true) (b := 1) (off := 0x11c#64)
    rfl rfl (by decide +kernel) rfl (by decide) h2 (fun hb s3 h3 _ => ?_) (fun hb s3 h3 _ => ?_)
  · rw [x2] at hb
    rw [capA, if_pos hb]
    exact asimd hE hA h16 h3
  · rw [x2] at hb
    rw [capA, if_neg (by rw [hb]; decide)]
    exact Reach.done h3

/-- `0xbc`–`0x100`: `HWCAP_SVE`, `HWCAP2_SVE2`, `HWCAP2_RNG`. -/
theorem segU2 (hE : EnvOk pl ex) {aux : BitVec 64 → Option (BitVec 64)}
    (hA : HookSat ex "getauxval" (Glibc.getauxvalSpec aux ea)) (h16 : aux 16#64 = some cpu.hwcap)
    (h26 : aux 26#64 = some cpu.hwcap2) {c : BitVec 32}
    {s : State} (h : At pl ex s0 ea H 0xbc 0#32 0#32 c e s) :
    Reach cpu (P pl ex) s (At pl ex s0 ea H 0x104 0#32 0#32
      (c ||| bitIf (cpu.hwcap.getLsbD 22) 13 ||| bitIf (cpu.hwcap2.getLsbD 1) 14 |||
        bitIf (cpu.hwcap2.getLsbD 16) 8) e) := by
  have hP := placeable hE
  refine mov0_at hP (i := 47) rfl rfl (by decide +kernel) rfl h fun s1 h1 r1 => ?_
  refine call_aux hE hA h16 (i := 48) (by decide +kernel) rfl rfl h1 (by rw [r1]; rfl)
    fun s2 h2 x2 => ?_
  refine tbrmw_at hP (t := 0#5) (by decide) (by decide) (n := 13) rfl (i := 49) rfl rfl rfl rfl rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl rfl rfl h2 x2 fun s3 h3 _ => ?_
  refine mov0_at hP (i := 53) rfl rfl (by decide +kernel) rfl h3 fun s4 h4 r4 => ?_
  refine call_aux hE hA h26 (i := 54) (by decide +kernel) rfl rfl h4 (by rw [r4]; rfl)
    fun s5 h5 x5 => ?_
  refine tbrmw_at hP (t := 0#5) (by decide) (by decide) (n := 14) rfl (i := 55) rfl rfl rfl rfl rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl rfl rfl h5 x5 fun s6 h6 _ => ?_
  refine mov0_at hP (i := 59) rfl rfl (by decide +kernel) rfl h6 fun s7 h7 r7 => ?_
  refine call_aux hE hA h26 (i := 60) (by decide +kernel) rfl rfl h7 (by rw [r7]; rfl)
    fun s8 h8 x8 => ?_
  refine tbrmw_at hP (t := 0#5) (by decide) (by decide) (n := 8) rfl (i := 61) rfl rfl rfl rfl rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl rfl rfl h8 x8 fun s9 h9 _ => ?_
  exact Reach.done h9

/-- `0x104`–`0x108`, and `0x1c0`–`0x1d0` (the call of `_armv8_cpuid_probe` and the store of its
result into `OPENSSL_arm_midr`) when `c` has bit 7. -/
theorem segU3 (hE : EnvOk pl ex) {c : BitVec 32} {A B C : SepProp}
    (hB : AesGcmAll128.B.Bnd (roData pl))
    (hc7 : c.getLsbD 7 = true → cpu.has V2.Hwcap.CPUID = true)
    {s : State} (h : At pl ex s0 ea (A ∗ B ∗ roData pl ∗ C) 0x104 0#32 0#32 c e s) :
    Reach cpu (P pl ex) s (At pl ex s0 ea (A ∗ B ∗ roData pl ∗ C) 0x10c 0#32 (midrVal cpu c) c e) := by
  have hP := placeable hE
  have hrd := cap_rd h.mem
  have h' := h
  rw [← mkS_self s, h.pc]
  -- ldr w0, [x19]
  refine stepI h.run hP h.code slS (by decide) (by decide) (i := 65) rfl rfl (by decide +kernel)
    (ins := .ldr .W32 .W32 false (.gpr 0#5) (.Offset (.gpr 19#5) 0#64)) rfl ?_
  rw [ex_ldrw _ _ (by decide) (by decide) _ (by rw [BitVec.add_zero, h.x19]; exact hrd.1), pcs,
    BitVec.add_zero, h.x19, hrd.2]
  have h1 := At_of (k' := 0x108) (ps := s.pstate) h rfl (r := upd s.regs.regs 0#5 (c.zeroExtend 64))
    (fun j h1 h2 => by
      have : j ≠ 0#5 := by intro e; subst e; simp at h1
      simp [upd_apply, this]) (fun _ _ _ => rfl) h.code h.mem
  refine tb_at hP (i := 66) (k1 := 0x1c0) (nz := true) (b := 7) (off := 0xb8#64) rfl rfl (by decide +kernel) rfl (by decide) h1
    (fun hb s2 h2 r2 => ?_) (fun hb s2 h2 _ => ?_)
  · -- bit 7 set: the call of `_armv8_cpuid_probe` and the store of MIDR_EL1
    have hb7 : c.getLsbD 7 = true := by simpa [mkS, upd_apply] using hb
    have hcpu := hc7 hb7
    have hm : midrVal cpu c = cpu.midr.truncate 32 := by simp only [midrVal, hb7]; rfl
    rw [hm]
    rw [← mkS_self s2, h2.pc]
    refine bl_fn hP slS (i := 112) (o := 0x104e4) (sym := "_armv8_cpuid_probe") (by decide +kernel) (by decide +kernel) rfl rfl
      h2.run h2.code ?_
    have hal : s2.sp &&& 0b1111#64 = 0#64 := by
      rw [h2.sp]; exact al16_sub s0.sp 32 rfl (by decide) h2.al
    refine call_internal () AesGcmDebianAll.publicOk_armv8_cpuid_probe.2 hE (off := 0x104e4)
      (by decide +kernel) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) rfl
      (armcapWords pl 1#32 0#32 0#32 c ∗ memRegion (s0.sp - 4128#64) 4096 ∗ Glibc.errnoAt ea e ∗
        A ∗ B ∗ C) h2.run hal h2.code (fun sf hst => AesGcmAllArm.steps_cl hst _ h2.code) ?_
      fun sf ret hp => ?_
    · refine AesGcmAll128.B.within_pre (AesGcmAll128.B.Bnd_sep (AesGcmAll128.B.Bnd_pure _) hB) ?_
      simp only [cpuidProbeSpec, sepConj_assoc]
      rw [sat_pure_sep]
      exact ⟨hcpu, Satisfies.of_eq h2.mem (by ac_rfl)⟩
    simp only [cpuidProbeSpec] at hp
    rw [sat_pure_sep] at hp
    obtain ⟨hx0, hp⟩ := hp
    have kk : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 29 → sf.regs.regs j = s2.regs.regs j := by
      intro j h1 h2
      rw [ret.kept j h1 (by omega)]
      have : j ≠ 30#5 := by intro e; subst e; simp at h2
      simp [upd_apply, this]
    have h3 : At pl ex s0 ea (A ∗ B ∗ roData pl ∗ C) 0x1c4 0#32 0#32 c e sf := by
      refine ⟨ret.running, ?_, ?_, ?_, ?_, ?_, ?_, h2.al, ret.code, ?_⟩
      · rw [ret.pc, upd_same]
      · rw [ret.sp, h2.sp]
      · rw [kk 19#5 (by decide) (by decide)]; exact h2.x19
      · rw [ret.kept 29#5 (by decide) (by decide)]
        simp only [upd_apply, show (29#5 : BitVec 5) ≠ 30#5 by decide, if_false]; exact h2.x29
      · intro j h1 h2'; rw [kk j (by omega) h2']; exact h2.kept j h1 h2'
      · intro j h1 h2'; rw [ret.vkept j h1 h2']; exact h2.vk j h1 h2'
      · exact Satisfies.of_eq hp (by ac_rfl)
    have hx0' : sf.regs.regs 0#5 = cpu.midr := by
      simpa [State.readReg64, Reg.x0, RegFile.read] using hx0
    rw [← mkS_self sf, h3.pc]
    refine got_data hE (i := 113) (n := 1#5) (sym := "OPENSSL_arm_midr") (by decide +kernel)
      (gp_sl slS (i := 113) (w1 := 0x90000001#32) (w2 := 0xf9400021#32) rfl rfl (by decide +kernel)
        (by decide +kernel)) midr_none rfl rfl rfl (by decide) h3.run h3.code ?_
    have hwr := midr_wr h3.mem (cpu.midr.truncate 32)
    refine stepCI h3.run hP h3.code slS (by decide) (by decide) (i := 115) rfl rfl
      (by decide +kernel) (ins := .str .W32 (.gpr 0#5) (.Offset (.gpr 1#5) 0#64)) rfl ?_
    rw [ex_strw _ _ (by decide) (by decide) _ (by simpa using hwr.1)]
    simp only [upd_apply, BitVec.add_zero, show (0#5 : BitVec 5) ≠ 1#5 by decide,
      if_true, if_false, pc4, hx0']
    intro hCL
    rw [mkS_mem] at hCL
    refine stepI h3.run hP hCL slS (by decide) (by decide) (i := 116) rfl rfl
      (by decide +kernel) (ins := .b 0xffffffffffffff3c#64) rfl ?_
    rw [ex_b]
    refine Reach.done (At_of h3 (by rw [BitVec.add_assoc]; rfl) (fun j h1 h2 => ?_)
      (fun _ _ _ => rfl) hCL hwr.2)
    have n1 : j ≠ 1#5 := by intro e; subst e; simp at h1
    simp [n1]
  · have hb7 : c.getLsbD 7 = false := by simpa [mkS, upd_apply] using hb
    have hm : midrVal cpu c = 0#32 := by simp only [midrVal, hb7]; rfl
    rw [hm]
    exact Reach.done h2

end

end AesGcmAllStartup.PartA

end
end

section
section
/-! # `OPENSSL_cpuid_setup`, segments `0x10c`–`0x148` and `0x14c`–`0x304` (Part B)

`capHw_bit7`, `segU4` (the `rsa_neonized` test) and `segU5` (the model comparisons), with the
statements of `Blueprint.lean`.

The paths of `segU5` (`u = m &&& 0xff0ffff0`, `w3 = [u = 0x410fd400]` (V1, part `0xd40`),
`w2 = [u = 0x410fd4f0]` (V2, `0xd4f`); the flags after `0x18c`–`0x198` give `Z` iff `u` is none of
V1, N2 `0x410fd490`, Cobalt `0x6d0fd490`, V2):

| case                          | path                                      | stored word            |
|-------------------------------|-------------------------------------------|------------------------|
| bit 11 of `c` clear           | `0x14c` → `0x7c`                          | `c`                    |
| V1 (`A`) or V2 (`D`)          | `0x19c` → `0x1a0` (`Z` clear) → `0x1ac`   | `c ||| 0x11000`        |
| N2 or Cobalt                  | `0x1a0` (`Z`) → `0x274` (not Ampere) → `0x280` (`|= 0x1000`) → Apple test (fails) | `c ||| 0x1000` |
| none, implementer `0xc0`      | `0x2c4` → `0x2d0` → `0x1a0` (`Z`) → `0x274` (Ampere) → `0x1ac` | `c ||| 0x11000` |
| none, other implementer       | `0x2c4` → `0x288` (Apple test)            | `c ||| bitIf apple 15` |

The Apple test (`j288`) is a binary search on `u` (unsigned compares, `b.ls`/`b.hi` read `C` and
`Z`): `u = 0x610f0290` → bit 15; `u < 0x610f0290`: `u ≤ 0x610f0250` → bit 15 iff `u > 0x610f021f`
(parts `0x022`–`0x025`), else bit 15 iff `u = 0x610f0280`; `0x610f0290 < u ≤ 0x610f0350` → bit 15 iff
`u > 0x610f031f` (`0x032`–`0x035`); `u > 0x610f0350` → bit 15 iff `m &&& 0xff0fffe0 = 0x610f0380`
(`0x038`, `0x039`). `u` is a multiple of 16, which rules out the other values in each range. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllStartup.PartB
open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmAllStartup

theorem bitIf_getElem (b : Bool) (i j : Nat) (hj : j < 32) :
    (bitIf b i)[j] = (b && decide (j = i)) := by
  unfold bitIf
  cases b
  · simp
  · simp only [Bool.true_and]
    by_cases h : j < i
    · simp [h]; omega
    · simp [h]
      by_cases h2 : j = i
      · subst h2; simp
      · simp [h2]; omega

theorem awc32_usum (x y : BitVec 32) :
    ((1#33 + ((~~~y).zeroExtend 33 + x.zeroExtend 33)) : BitVec 33).toNat =
      (1 + (2 ^ 32 - 1 - y.toNat) + x.toNat) % 2 ^ 33 := by
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
  have := x.isLt; have := y.isLt
  omega

theorem cmp_z (x y : BitVec 32) : (AddWithCarry32 x (~~~y) true).2.z = decide (x = y) := by
  simp only [AddWithCarry32, if_true]
  have h := awc32_usum x y
  have := x.isLt; have := y.isLt
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, h, BitVec.toNat_ofNat]
  omega

theorem cmp_c (x y : BitVec 32) : (AddWithCarry32 x (~~~y) true).2.c = decide (y.toNat ≤ x.toNat) := by
  simp only [AddWithCarry32, if_true]
  have h := awc32_usum x y
  have := x.isLt; have := y.isLt
  rw [BitVec.msb_eq_decide, h]
  simp only [decide_eq_decide]
  omega

theorem awc32_sub (x y : BitVec 32) : (AddWithCarry32 x (~~~y) true).1 = x - y := by
  simp only [AddWithCarry32, if_true]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, awc32_usum, BitVec.toNat_sub]
  have := x.isLt; have := y.isLt
  omega

@[simp] theorem mkS_regs (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64) (sp : BitVec 64)
    (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128) : (mkS s0 pc r sp ps m v).regs.regs = r := rfl

theorem gz (c : BitVec 32) (i : Nat) (hi : i < 32) : (c.zeroExtend 64).getLsbD i = c.getLsbD i := by
  simp [BitVec.getLsbD_setWidth]; omega

abbrev cmpW (x y : BitVec 32) : PState := (AddWithCarry32 x (~~~y) true).2

theorem holds_eq (x y : BitVec 32) : ConditionHolds .EQ (cmpW x y) = decide (x = y) := by
  simp only [ConditionHolds, cmpW, cmp_z]
theorem holds_ne (x y : BitVec 32) : ConditionHolds .NE (cmpW x y) = !decide (x = y) := by
  simp only [ConditionHolds, cmpW, cmp_z]
theorem holds_ls (x y : BitVec 32) : ConditionHolds .LS (cmpW x y) = decide (x.toNat ≤ y.toNat) := by
  simp only [ConditionHolds, cmpW, cmp_z, cmp_c]
  rw [Bool.eq_iff_iff]; simp only [← BitVec.toNat_inj]; simp; omega
theorem holds_hi (x y : BitVec 32) : ConditionHolds .HI (cmpW x y) = decide (y.toNat < x.toNat) := by
  simp only [ConditionHolds, cmpW, cmp_z, cmp_c]
  rw [Bool.eq_iff_iff]; simp only [← BitVec.toNat_inj]; simp; omega

@[simp] theorem tz (x : BitVec 32) : (x.zeroExtend 64).truncate 32 = x := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_movzW (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 16) (x : BitVec 32)
    (hx : imm.zeroExtend 32 = x) :
    execInstWithSvc svc (.moveWide .W32 .MOVZ (.gpr d) imm 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (x.zeroExtend 64)) sp ps m v := by
  rw [ex_movz32 d hd imm, ← hx]; congr 2
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]

theorem ex_movkW (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 16) (x : BitVec 32)
    (hx : ((r d).truncate 32 &&& 0xffff#32) ||| (imm.zeroExtend 32 <<< 16) = x) :
    execInstWithSvc svc (.moveWide .W32 .MOVK (.gpr d) imm 16) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (x.zeroExtend 64)) sp ps m v := by
  rw [← hx]
  simp [execInstWithSvc, State.writeReg, State.readReg, State.readReg32, hd]

theorem ex_andW (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W32 .AND (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (((r n).truncate 32 &&& (r k).truncate 32).zeroExtend 64))
        sp ps m v := by
  simp [execInstWithSvc, evalLogical, State.readReg, State.readReg32, State.writeReg, shiftVal,
    shift32, hd, hn, hk]

theorem ex_orrW (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W32 .ORR (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (((r n).truncate 32 ||| (r k).truncate 32).zeroExtend 64))
        sp ps m v := by
  simp [execInstWithSvc, evalLogical, State.readReg, State.readReg32, State.writeReg, shiftVal,
    shift32, hd, hn, hk]

theorem ex_andWi (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (mask : BitVec 64) (k : BitVec 32)
    (hk : mask.truncate 32 = k) :
    execInstWithSvc svc (.logicalImm .W32 .AND (.gpr d) (.gpr n) mask) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (((r n).truncate 32 &&& k).zeroExtend 64))
        sp ps m v := by
  rw [← hk]
  simp [execInstWithSvc, evalLogical, State.readReg, State.readReg32, State.writeReg, hd, hn]

theorem ex_orrWi (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (mask : BitVec 64) (k : BitVec 32)
    (hk : mask.truncate 32 = k) :
    execInstWithSvc svc (.logicalImm .W32 .ORR (.gpr d) (.gpr n) mask) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (((r n).truncate 32 ||| k).zeroExtend 64))
        sp ps m v := by
  rw [← hk]
  simp [execInstWithSvc, evalLogical, State.readReg, State.readReg32, State.writeReg, hd, hn]

theorem ex_subWi (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W32 .SUB (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64)
        (upd r d (((r n).truncate 32 - imm.zeroExtend 32).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.readReg32, State.writeReg, hd, hn, awc32_sub]

theorem ex_cmpW (n k : BitVec 5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W32 .SUBS .xzr (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp (cmpW ((r n).truncate 32) ((r k).truncate 32)) m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.readReg32, State.writeReg, shiftVal,
    shift32, hn, hk]

theorem ex_cmpWi (n : BitVec 5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W32 .SUBS .xzr (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp (cmpW ((r n).truncate 32) (imm.zeroExtend 32)) m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.readReg32, State.writeReg, hn]

theorem ex_csetW (d : BitVec 5) (hd : d ≠ 31#5) (c : CondCode) :
    execInstWithSvc svc (.condSelect .W32 .CSINC (.gpr d) .xzr .xzr c) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d ((if ConditionHolds c ps then 0#32 else 1#32).zeroExtend 64)) sp ps m v := by
  by_cases h : ConditionHolds c ps = true <;>
    simp [execInstWithSvc, State.readReg, State.readReg32, State.writeReg, hd, h]

theorem ex_ccmpW (n k : BitVec 5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) (f : BitVec 4) (c : CondCode) :
    execInstWithSvc svc (.condCompareReg .W32 true (.gpr n) (.gpr k) f c) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp
        (if ConditionHolds c ps then cmpW ((r n).truncate 32) ((r k).truncate 32)
          else PState.ofBits4 f) m v := by
  cases h : ConditionHolds c ps <;>
    simp [execInstWithSvc, h, evalAddSub, State.readReg, State.readReg32, hn, hk, State.setPState, mkS,
      State.advancePC, State.readReg64, RegFile.read]

theorem ex_ccmpW0 (n : BitVec 5) (hn : n ≠ 31#5) (f : BitVec 4) (c : CondCode) :
    execInstWithSvc svc (.condCompareImm .W32 true (.gpr n) 0x00#5 f c) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp
        (if ConditionHolds c ps then cmpW ((r n).truncate 32) 0#32
          else PState.ofBits4 f) m v := by
  cases h : ConditionHolds c ps <;>
    simp [execInstWithSvc, h, evalAddSub, State.readReg, State.readReg32, hn, State.setPState, mkS,
      State.advancePC, State.readReg64, RegFile.read]
  all_goals rfl

theorem ex_lsrW24 (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.bitfield .W32 .UBFM (.gpr d) (.gpr n) 24 31) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (((r n).truncate 32 >>> 24).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, State.readReg, State.readReg32, State.writeReg, evalBitfield, hd, hn]
  simp only [show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl, if_true]
  congr 2
  generalize BitVec.setWidth 32 (r n) = x
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]
  have := x.isLt
  rw [Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 64)]
  simp only [Nat.shiftRight_eq_div_pow]
  omega

end exec

theorem and_lowclear4 (x : BitVec 32) : (x &&& 0xfffffff0#32).toNat = x.toNat / 16 * 16 := by
  have e : x &&& 0xfffffff0#32 = (x >>> 4) <<< 4 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    interval_cases i <;> simp
  rw [e, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have := x.isLt
  omega

theorem and_lowclear5 (x : BitVec 32) : (x &&& 0xffffffe0#32).toNat = x.toNat / 32 * 32 := by
  have e : x &&& 0xffffffe0#32 = (x >>> 5) <<< 5 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    interval_cases i <;> simp
  rw [e, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have := x.isLt
  omega

/-- `u = m &&& 0xff0ffff0` is a multiple of 16. -/
theorem u_mod16 (m : BitVec 32) : (m &&& 0xff0ffff0#32).toNat % 16 = 0 := by
  have e : m &&& 0xff0ffff0#32 = (m &&& 0xff0ffff0#32) &&& 0xfffffff0#32 := by
    rw [BitVec.and_assoc]; rfl
  rw [e, and_lowclear4]; omega

theorem shr24_u (m : BitVec 32) : (m &&& 0xff0ffff0#32) >>> 24 = m >>> 24 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
  interval_cases i <;> simp

theorem implementer_eq (m : BitVec 32) : implementer m = (m &&& 0xff0ffff0#32).toNat / 2 ^ 24 := by
  unfold implementer
  rw [← shr24_u, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have := (m &&& 0xff0ffff0#32).isLt
  omega

theorem shr24_c0 (m : BitVec 32) : (m >>> 24 = 0x0c0#32) ↔ implementer m = 0xc0 := by
  unfold implementer
  rw [← BitVec.toNat_inj, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have := m.isLt
  simp only [BitVec.toNat_ofNat]
  omega

theorem isModel_eq (m : BitVec 32) (imp part : Nat) :
    isModel m imp part = decide ((m &&& 0xff0ffff0#32).toNat = (imp * 2 ^ 24 + 0xf * 2 ^ 16 + part * 16) % 2 ^ 32) := by
  unfold isModel
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]

theorem rsa_iff (m : BitVec 32) : (m &&& 0xff0fffb0#32 = 0x410fd080#32) ↔
    (isModel m 0x41 0xd08 || isModel m 0x41 0xd0c) = true := by
  simp only [isModel, Bool.or_eq_true, beq_iff_eq]
  constructor
  · intro h
    by_cases b6 : m.getLsbD 6
    · right
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have := congrArg (fun x => x.getLsbD i) h
      simp only [BitVec.getLsbD_and] at this ⊢
      interval_cases i <;> simp_all
    · left
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have := congrArg (fun x => x.getLsbD i) h
      simp only [BitVec.getLsbD_and] at this ⊢
      interval_cases i <;> simp_all
  · have e : m &&& 0xff0fffb0#32 = (m &&& 0xff0ffff0#32) &&& 0xffffffbf#32 := by
      rw [BitVec.and_assoc]; rfl
    rintro (h | h) <;> rw [e, h] <;> decide


/-- The Apple test of `capModel`. -/
abbrev appleB (m : BitVec 32) : Bool :=
  [0x022, 0x023, 0x024, 0x025, 0x028, 0x029, 0x032, 0x033, 0x034, 0x035, 0x038, 0x039].any
    (isModel m 0x61 ·)

theorem apple_iff (m : BitVec 32) : appleB m = true ↔
    ((m &&& 0xff0ffff0#32).toNat = 0x610f0220 ∨ (m &&& 0xff0ffff0#32).toNat = 0x610f0230 ∨
     (m &&& 0xff0ffff0#32).toNat = 0x610f0240 ∨ (m &&& 0xff0ffff0#32).toNat = 0x610f0250 ∨
     (m &&& 0xff0ffff0#32).toNat = 0x610f0280 ∨ (m &&& 0xff0ffff0#32).toNat = 0x610f0290 ∨
     (m &&& 0xff0ffff0#32).toNat = 0x610f0320 ∨ (m &&& 0xff0ffff0#32).toNat = 0x610f0330 ∨
     (m &&& 0xff0ffff0#32).toNat = 0x610f0340 ∨ (m &&& 0xff0ffff0#32).toNat = 0x610f0350 ∨
     (m &&& 0xff0ffff0#32).toNat = 0x610f0380 ∨ (m &&& 0xff0ffff0#32).toNat = 0x610f0390) := by
  simp only [appleB, isModel_eq, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    decide_eq_true_eq]
  norm_num

theorem capModel_off (m c : BitVec 32) (h : c.getLsbD 11 = false) : capModel m c = 0#32 := by
  simp only [capModel, h, Bool.false_and, bitIf, Bool.false_eq_true, if_false]
  rfl

theorem capModel_a (m c : BitVec 32) (h : c.getLsbD 11 = true)
    (hU : (m &&& 0xff0ffff0#32).toNat = 0x410fd400 ∨ (m &&& 0xff0ffff0#32).toNat = 0x410fd4f0) :
    capModel m c = 0x11000#32 := by
  simp only [capModel, isModel_eq, implementer_eq, h, Bool.true_and]
  generalize (m &&& 0xff0ffff0#32).toNat = U at *
  rcases hU with hU | hU <;> subst hU <;> decide

theorem capModel_b (m c : BitVec 32) (h : c.getLsbD 11 = true)
    (hU : (m &&& 0xff0ffff0#32).toNat = 0x410fd490 ∨ (m &&& 0xff0ffff0#32).toNat = 0x6d0fd490) :
    capModel m c = 0x1000#32 := by
  simp only [capModel, isModel_eq, implementer_eq, h, Bool.true_and]
  generalize (m &&& 0xff0ffff0#32).toNat = U at *
  rcases hU with hU | hU <;> subst hU <;> decide

theorem capModel_c (m c : BitVec 32) (h : c.getLsbD 11 = true)
    (hU : (m &&& 0xff0ffff0#32).toNat / 2 ^ 24 = 0xc0) :
    capModel m c = 0x11000#32 := by
  simp only [capModel, isModel_eq, implementer_eq, h, Bool.true_and, List.any_cons, List.any_nil,
    Bool.or_false, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, Nat.reduceMod]
  generalize (m &&& 0xff0ffff0#32).toNat = U at *
  simp (disch := omega) only [decide_eq_false, Bool.false_or, Bool.or_false]
  rw [show U / 16777216 = 192 from hU]
  decide

theorem capModel_d (m c : BitVec 32) (h : c.getLsbD 11 = true)
    (h1 : (m &&& 0xff0ffff0#32).toNat ≠ 0x410fd400) (h2 : (m &&& 0xff0ffff0#32).toNat ≠ 0x410fd490)
    (h3 : (m &&& 0xff0ffff0#32).toNat ≠ 0x6d0fd490) (h4 : (m &&& 0xff0ffff0#32).toNat ≠ 0x410fd4f0)
    (hU : (m &&& 0xff0ffff0#32).toNat / 2 ^ 24 ≠ 0xc0) :
    capModel m c = bitIf (appleB m) 15 := by
  have e : capModel m c = bitIf false 12 ||| bitIf false 16 ||| bitIf (appleB m) 15 := by
    simp only [capModel, h, Bool.true_and]
    congr 2 <;> simp only [isModel_eq, implementer_eq, Nat.reducePow, Nat.reduceMul,
      Nat.reduceAdd, Nat.reduceMod] <;> generalize (m &&& 0xff0ffff0#32).toNat = U at * <;>
      simp (disch := omega) only [decide_eq_false, Bool.false_or, Bool.or_false] <;>
      rw [show (U / 16777216 == 192) = false from by simp only [beq_eq_false_iff_ne]; omega]
  rw [e]
  simp only [bitIf, Bool.false_eq_true, if_false, BitVec.zero_or]


/-! ## Stepping through `WS` -/

open AesGcm128.A (ex_ldrw ex_strw ex_tbz32 ex_add_imm32)
open AesGcmAllProvInit (gotChk gotRel gotWords gp_sl wordAt_i stepI stepCI)
open AesGcmDebian (leBytes)

section step
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}

theorem stp {m : Memory} {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) (k : Nat)
    {w : BitVec 32} {ins : Instr} (hw : WS[k / 4]? = some w) (hk : k % 4 = 0)
    (hr : T.relocAt? (F0 + k) = none) (hd : decode w = some ins)
    (h : Reach cpu (P pl ex) (execInstWithSvc (evalSvc (P pl ex).svc) ins
      (mkS s0 (pl.base + BitVec.ofNat 64 (F0 + k)) r sp ps m v)) Q)
    (hg : Gate cpu ins := by
      exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 (F0 + k)) r sp ps m v) Q :=
  stepI hrun hP hCL slS (by decide) (by decide) hw (by simp only [F0]; omega) hr hd h hg

theorem stpC {m : Memory} {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) (k : Nat)
    {w : BitVec 32} {ins : Instr} (hw : WS[k / 4]? = some w) (hk : k % 4 = 0)
    (hr : T.relocAt? (F0 + k) = none) (hd : decode w = some ins)
    (h : (P pl ex).CodeLoaded (execInstWithSvc (evalSvc (P pl ex).svc) ins
        (mkS s0 (pl.base + BitVec.ofNat 64 (F0 + k)) r sp ps m v)).mem →
      Reach cpu (P pl ex) (execInstWithSvc (evalSvc (P pl ex).svc) ins
      (mkS s0 (pl.base + BitVec.ofNat 64 (F0 + k)) r sp ps m v)) Q)
    (hg : Gate cpu ins := by
      exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 (F0 + k)) r sp ps m v) Q :=
  stepCI hrun hP hCL slS (by decide) (by decide) hw (by simp only [F0]; omega) hr hd h hg

theorem pcS (b : BitVec 64) (k k' : Nat) (h : k + 4 = k') :
    b + BitVec.ofNat 64 (F0 + k) + 4#64 = b + BitVec.ofNat 64 (F0 + k') := by
  rw [← h, BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem pcJ (b : BitVec 64) (k k' : Nat) (o : BitVec 64)
    (h : BitVec.ofNat 64 (F0 + k) + o = BitVec.ofNat 64 (F0 + k')) :
    b + BitVec.ofNat 64 (F0 + k) + o = b + BitVec.ofNat 64 (F0 + k') := by
  rw [BitVec.add_assoc, h]

/-- A GOT load of the data object `sym` (not a symbol of the block) at function offset `k`. -/
theorem got_data (hE : EnvOk pl ex) {k : Nat} {sym : String} {n : BitVec 5} {w1 w2 : BitVec 32}
    (hc : gotChk (F0 + k) sym = true) (hgr : gotRel (F0 + k) = true)
    (hx : lookup sym T.symbols = none)
    (hw1 : WS[k / 4]? = some w1) (hw2 : WS[k / 4 + 1]? = some w2) (hk : k % 4 = 0)
    (hgw : gotWords w1 w2 = true)
    (hrd : w1.extractLsb' 0 5 = n)
    {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
    (hCL : (P pl ex).CodeLoaded m)
    (h : Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 (F0 + (k + 8)))
      (upd r n (pl.ρ sym)) sp ps m v) Q) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 (F0 + k)) r sp ps m v) Q := by
  have hg : T.gotPairAt (F0 + k) = true := by
    have e : F0 + k = 67584 + 4 * (k / 4) := by simp only [F0]; omega
    rw [e] at hgr ⊢
    exact gp_sl slS hw1 hw2 hgr hgw
  unfold gotChk at hc
  split at hc
  · rename_i r1 r2 h1 h2
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨kk, es⟩, ea⟩ := hc
    have hd : AesGcmDebianAll.gotDirect pl (F0 + k) = true := by
      have := gotRelaxed hE r1 (reloc_mem h1) kk
      rwa [reloc_off h1] at this
    refine got_direct (placeable hE) h1 h2 hg hd (wordAt_i slS hw1 (by simp only [F0]; omega))
      (wordAt_i slS hw2 (off := F0 + k + 4) (by simp only [F0]; omega)) hrd hrun hCL ?_
    rw [target_extern es ea hx]
    exact h
  · cases hc

end step

/-! ## The four words -/

section words
variable {pl : Placement}

theorem cap_rd {M : Memory} {t r mm c : BitVec 32} {R : SepProp}
    (h : M ⊨ armcapWords pl t r mm c ∗ R) :
    M.canRead (pl.ρ "OPENSSL_armcap_P") 4 = true ∧ M.read32 (pl.ρ "OPENSSL_armcap_P") = c :=
  w32_read (Satisfies.of_eq h (by simp only [armcapWords]; ac_rfl) :
    M ⊨ (pl.ρ "OPENSSL_armcap_P" ↦ₛ leBytes 4 c) ∗ ((pl.ρ "trigger.0 [libcrypto_lib_armcap]" ↦ₛ leBytes 4 t) ∗
      (pl.ρ "OPENSSL_armv8_rsa_neonized" ↦ₛ leBytes 4 r) ∗ (pl.ρ "OPENSSL_arm_midr" ↦ₛ leBytes 4 mm) ∗ R))

theorem midr_rd {M : Memory} {t r mm c : BitVec 32} {R : SepProp}
    (h : M ⊨ armcapWords pl t r mm c ∗ R) :
    M.canRead (pl.ρ "OPENSSL_arm_midr") 4 = true ∧ M.read32 (pl.ρ "OPENSSL_arm_midr") = mm :=
  w32_read (Satisfies.of_eq h (by simp only [armcapWords]; ac_rfl) :
    M ⊨ (pl.ρ "OPENSSL_arm_midr" ↦ₛ leBytes 4 mm) ∗ ((pl.ρ "trigger.0 [libcrypto_lib_armcap]" ↦ₛ leBytes 4 t) ∗
      (pl.ρ "OPENSSL_armv8_rsa_neonized" ↦ₛ leBytes 4 r) ∗ (pl.ρ "OPENSSL_armcap_P" ↦ₛ leBytes 4 c) ∗ R))

theorem cap_wr {M : Memory} {t r mm c : BitVec 32} {R : SepProp}
    (h : M ⊨ armcapWords pl t r mm c ∗ R) (c' : BitVec 32) :
    M.canWrite (pl.ρ "OPENSSL_armcap_P") 4 = true ∧
      M.write32 (pl.ρ "OPENSSL_armcap_P") c' ⊨ armcapWords pl t r mm c' ∗ R := by
  have := w32_write (Satisfies.of_eq h (by simp only [armcapWords]; ac_rfl) :
    M ⊨ (pl.ρ "OPENSSL_armcap_P" ↦ₛ leBytes 4 c) ∗ ((pl.ρ "trigger.0 [libcrypto_lib_armcap]" ↦ₛ leBytes 4 t) ∗
      (pl.ρ "OPENSSL_armv8_rsa_neonized" ↦ₛ leBytes 4 r) ∗ (pl.ρ "OPENSSL_arm_midr" ↦ₛ leBytes 4 mm) ∗ R)) c'
  exact ⟨this.1, Satisfies.of_eq this.2 (by simp only [armcapWords]; ac_rfl)⟩

theorem rsa_wr {M : Memory} {t r mm c : BitVec 32} {R : SepProp}
    (h : M ⊨ armcapWords pl t r mm c ∗ R) (r' : BitVec 32) :
    M.canWrite (pl.ρ "OPENSSL_armv8_rsa_neonized") 4 = true ∧
      M.write32 (pl.ρ "OPENSSL_armv8_rsa_neonized") r' ⊨ armcapWords pl t r' mm c ∗ R := by
  have := w32_write (Satisfies.of_eq h (by simp only [armcapWords]; ac_rfl) :
    M ⊨ (pl.ρ "OPENSSL_armv8_rsa_neonized" ↦ₛ leBytes 4 r) ∗ ((pl.ρ "trigger.0 [libcrypto_lib_armcap]" ↦ₛ leBytes 4 t) ∗
      (pl.ρ "OPENSSL_arm_midr" ↦ₛ leBytes 4 mm) ∗ (pl.ρ "OPENSSL_armcap_P" ↦ₛ leBytes 4 c) ∗ R)) r'
  exact ⟨this.1, Satisfies.of_eq this.2 (by simp only [armcapWords]; ac_rfl)⟩

end words

/-! ## Moving an `At` -/

section atS
variable {pl : Placement} {ex : String → Option (State → State)} {s0 : State}
  {ea : BitVec 64} {H : SepProp} {e : BitVec 32}

theorem upd_hi {α : Type} (r : BitVec 5 → α) (d j : BitVec 5) (x : α) (hd : d.toNat < 7)
    (hj : 7 ≤ j.toNat) : upd r d x j = r j := by
  apply upd_ne; intro h; subst h; omega

theorem At.to {k k' : Nat} {rr mm c rr' c' : BitVec 32} {s : State}
    (h : At pl ex s0 ea H k rr mm c e s) {r' : BitVec 5 → BitVec 64} {ps' : PState} {M : Memory}
    (hr : ∀ j : BitVec 5, 7 ≤ j.toNat → r' j = s.regs.regs j)
    (hcode : (P pl ex).CodeLoaded M)
    (hmem : M ⊨ armcapWords pl 1#32 rr' mm c' ∗ memRegion (s0.sp - 4128#64) 4096 ∗
      Glibc.errnoAt ea e ∗ H) :
    At pl ex s0 ea H k' rr' mm c' e
      (mkS s (pl.base + BitVec.ofNat 64 (F0 + k')) r' s.sp ps' M s.vregs.regs) := by
  obtain ⟨run, _, sp, x19, x29, kept, vk, al, _, _⟩ := h
  refine ⟨run, rfl, sp, ?_, ?_, ?_, vk, al, hcode, hmem⟩
  · show r' 19#5 = _; rw [hr _ (by decide)]; exact x19
  · show r' 29#5 = _; rw [hr _ (by decide)]; exact x29
  · intro j h1 h2; show r' j = _; rw [hr _ (by omega)]; exact kept j h1 h2

end atS




/-! ## The model comparisons: join points -/

section
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)} {s0 : State}
  {ea : BitVec 64} {H : SepProp} {e : BitVec 32}

theorem bitIf15 (W : BitVec 32) (b : Bool) : W ||| bitIf b 15 = if b then W ||| 0x8000#32 else W := by
  cases b <;> simp [bitIf]

/-- `0x2b8`: `orr w2, w2, #0x8000; str w2, [x19]; b 0x7c`. -/
theorem j2b8 (hE : EnvOk pl ex) {rr m W : BitVec 32} {s : State} (b : Bool) (hb : b = true)
    (h : At pl ex s0 ea H 0x2b8 rr m W e s) (h2 : (s.regs.regs 2#5).truncate 32 = W) :
    Reach cpu (P pl ex) s (At pl ex s0 ea H 0x7c rr m (W ||| bitIf b 15) e) := by
  have hP := placeable hE
  have hrun := h.run
  have hCL := h.code
  have hmem := h.mem
  have hx19 := h.x19
  rw [bitIf15, if_pos hb]
  rw [← mkS_self s, h.pc]
  refine stp hrun hP hCL 0x2b8 rfl rfl (by decide +kernel)
    (ins := .logicalImm .W32 .ORR (.gpr 2#5) (.gpr 2#5) 0x0000800000008000#64) rfl ?_
  rw [ex_orrWi 2#5 2#5 (by decide) (by decide) _ 0x8000#32 (by decide), pcS _ _ 0x2bc rfl, h2]
  have hw := cap_wr hmem (W ||| 0x8000#32)
  refine stpC hrun hP hCL 0x2bc rfl rfl (by decide +kernel)
    (ins := .str .W32 (.gpr 2#5) (.Offset (.gpr 19#5) 0#64)) rfl ?_
  rw [ex_strw 2#5 19#5 (by decide) (by decide) _
    (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, BitVec.add_zero, hx19]; exact hw.1),
    pcS _ _ 0x2c0 rfl]
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, BitVec.add_zero, tz, mkS_mem, hx19]
  intro hCL'
  refine stp hrun hP hCL' 0x2c0 rfl rfl (by decide +kernel) (ins := .b 0xfffffffffffffdbc#64) rfl ?_
  rw [ex_b, pcJ _ _ 0x7c _ (by decide)]
  refine Reach.done (At.to h ?_ hCL' hw.2)
  intro j hj
  repeat rw [upd_hi _ _ _ _ (by decide) hj]

/-- `0x2ac`: `sub w0, w0, #0x31; cmp w1, w0; b.ls 0x7c`, then `0x2b8`. -/
theorem j2ac (hE : EnvOk pl ex) {rr m W K u : BitVec 32} {s : State} (b : Bool)
    (hb : b = true ↔ (K - 0x31#32).toNat < u.toNat)
    (h : At pl ex s0 ea H 0x2ac rr m W e s) (h0 : (s.regs.regs 0#5).truncate 32 = K)
    (h1 : (s.regs.regs 1#5).truncate 32 = u) (h2 : (s.regs.regs 2#5).truncate 32 = W) :
    Reach cpu (P pl ex) s (At pl ex s0 ea H 0x7c rr m (W ||| bitIf b 15) e) := by
  have hP := placeable hE
  have hrun := h.run
  have hCL := h.code
  have hmem := h.mem
  rw [← mkS_self s, h.pc]
  refine stp hrun hP hCL 0x2ac rfl rfl (by decide +kernel)
    (ins := .addSubImm .W32 .SUB (.gpr 0#5) (.gpr 0#5) 0x031#12 false) rfl ?_
  rw [ex_subWi 0#5 0#5 (by decide) (by decide), pcS _ _ 0x2b0 rfl, h0]
  refine stp hrun hP hCL 0x2b0 rfl rfl (by decide +kernel)
    (ins := .addSubShift .W32 .SUBS .xzr (.gpr 1#5) (.gpr 0#5) .LSL 0) rfl ?_
  rw [ex_cmpW 1#5 0#5 (by decide) (by decide), pcS _ _ 0x2b4 rfl]
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, tz, h1,
    show BitVec.zeroExtend 32 (0x031#12) = 0x31#32 from rfl]
  refine stp hrun hP hCL 0x2b4 rfl rfl (by decide +kernel)
    (ins := .bCond .LS 0xfffffffffffffdc8#64) rfl ?_
  rw [ex_bcond, holds_ls]
  by_cases hq : u.toNat ≤ (K - 0x31#32).toNat
  · rw [if_pos (by rw [decide_eq_true_eq]; exact hq), pcJ _ _ 0x7c _ (by decide)]
    have hb' : b = false := by
      cases b
      · rfl
      · exact absurd (hb.1 rfl) (by omega)
    rw [hb']
    simp only [bitIf, Bool.false_eq_true, if_false, BitVec.or_zero]
    refine Reach.done (At.to h ?_ hCL hmem)
    intro j hj
    repeat rw [upd_hi _ _ _ _ (by decide) hj]
  · rw [if_neg (by rw [decide_eq_true_eq]; exact hq), pcS _ _ 0x2b8 rfl]
    refine j2b8 hE b (hb.2 (by omega)) (At.to h ?_ hCL hmem) (by simp [h2])
    intro j hj
    repeat rw [upd_hi _ _ _ _ (by decide) hj]

theorem m_and_e0 (m : BitVec 32) :
    m &&& 0xffffffe0#32 &&& 0xff0fffff#32 = (m &&& 0xff0ffff0#32) &&& 0xffffffe0#32 := by
  rw [BitVec.and_assoc, BitVec.and_assoc]; rfl

theorem apple_false (W : BitVec 32) (m : BitVec 32) (h : appleB m = false) :
    W = W ||| bitIf (appleB m) 15 := by
  rw [h]; simp [bitIf]

/-- `0x288`: the Apple test on `w1 = m &&& 0xff0ffff0` (a binary search), ending at `0x7c`. -/
theorem j288 (hE : EnvOk pl ex) {rr m W : BitVec 32} {s : State}
    (h : At pl ex s0 ea H 0x288 rr m W e s) (h1 : (s.regs.regs 1#5).truncate 32 = m &&& 0xff0ffff0#32)
    (h4 : (s.regs.regs 4#5).truncate 32 = m) :
    Reach cpu (P pl ex) s (At pl ex s0 ea H 0x7c rr m (W ||| bitIf (appleB m) 15) e) := by
  have hP := placeable hE
  have hrun := h.run
  have hCL := h.code
  have hmem := h.mem
  have hx19 := h.x19
  have h16 := u_mod16 m
  have hcr := cap_rd hmem
  rw [← mkS_self s, h.pc]
  -- mov w0, #0x290; ldr w2, [x19]; movk w0, #0x610f, lsl #16
  refine stp hrun hP hCL 0x288 rfl rfl (by decide +kernel)
    (ins := .moveWide .W32 .MOVZ (.gpr 0#5) 0x0290#16 0) rfl ?_
  rw [ex_movzW 0#5 (by decide) _ 0x290#32 (by decide), pcS _ _ 0x28c rfl]
  refine stp hrun hP hCL 0x28c rfl rfl (by decide +kernel)
    (ins := .ldr .W32 .W32 false (.gpr 2#5) (.Offset (.gpr 19#5) 0#64)) rfl ?_
  rw [ex_ldrw 2#5 19#5 (by decide) (by decide) _
    (by simp only [upd_apply, BitVec.reduceEq, if_false, BitVec.add_zero, hx19]; exact hcr.1),
    pcS _ _ 0x290 rfl]
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, BitVec.add_zero, hx19, hcr.2]
  refine stp hrun hP hCL 0x290 rfl rfl (by decide +kernel)
    (ins := .moveWide .W32 .MOVK (.gpr 0#5) 0x610f#16 16) rfl ?_
  rw [ex_movkW 0#5 (by decide) _ 0x610f0290#32
    (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, tz]; decide), pcS _ _ 0x294 rfl]
  -- cmp w1, w0; b.eq 0x2b8
  refine stp hrun hP hCL 0x294 rfl rfl (by decide +kernel)
    (ins := .addSubShift .W32 .SUBS .xzr (.gpr 1#5) (.gpr 0#5) .LSL 0) rfl ?_
  rw [ex_cmpW 1#5 0#5 (by decide) (by decide), pcS _ _ 0x298 rfl]
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, tz, h1]
  refine stp hrun hP hCL 0x298 rfl rfl (by decide +kernel)
    (ins := .bCond .EQ 0x20#64) rfl ?_
  rw [ex_bcond, holds_eq]
  by_cases q1 : m &&& 0xff0ffff0#32 = 0x610f0290#32
  · rw [if_pos (by rw [decide_eq_true_eq]; exact q1), pcJ _ _ 0x2b8 _ (by decide)]
    have := congrArg BitVec.toNat q1
    simp only [BitVec.toNat_ofNat, Nat.reduceMod] at this
    refine j2b8 hE _ ((apple_iff m).2 (by omega)) (At.to h ?_ hCL hmem) (by simp)
    intro j hj
    repeat rw [upd_hi _ _ _ _ (by decide) hj]
  rw [if_neg (by rw [decide_eq_true_eq]; exact q1), pcS _ _ 0x29c rfl]
  have q1' : (m &&& 0xff0ffff0#32).toNat ≠ 0x610f0290 := fun e => q1 (BitVec.eq_of_toNat_eq e)
  -- b.ls 0x2d4
  refine stp hrun hP hCL 0x29c rfl rfl (by decide +kernel)
    (ins := .bCond .LS 0x38#64) rfl ?_
  rw [ex_bcond, holds_ls]
  by_cases q2 : (m &&& 0xff0ffff0#32).toNat ≤ (0x610f0290#32 : BitVec 32).toNat
  · rw [if_pos (by rw [decide_eq_true_eq]; exact q2), pcJ _ _ 0x2d4 _ (by decide)]
    simp only [BitVec.toNat_ofNat, Nat.reduceMod] at q2
    -- sub w0, w0, #0x40; cmp w1, w0; b.ls 0x2ac
    refine stp hrun hP hCL 0x2d4 rfl rfl (by decide +kernel)
      (ins := .addSubImm .W32 .SUB (.gpr 0#5) (.gpr 0#5) 0x040#12 false) rfl ?_
    rw [ex_subWi 0#5 0#5 (by decide) (by decide), pcS _ _ 0x2d8 rfl]
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false, tz,
      show BitVec.zeroExtend 32 (0x040#12) = 0x40#32 from rfl, BitVec.reduceSub]
    refine stp hrun hP hCL 0x2d8 rfl rfl (by decide +kernel)
      (ins := .addSubShift .W32 .SUBS .xzr (.gpr 1#5) (.gpr 0#5) .LSL 0) rfl ?_
    rw [ex_cmpW 1#5 0#5 (by decide) (by decide), pcS _ _ 0x2dc rfl]
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false, tz, h1]
    refine stp hrun hP hCL 0x2dc rfl rfl (by decide +kernel)
      (ins := .bCond .LS 0xffffffffffffffd0#64) rfl ?_
    rw [ex_bcond, holds_ls]
    by_cases q3 : (m &&& 0xff0ffff0#32).toNat ≤ (0x610f0250#32 : BitVec 32).toNat
    · rw [if_pos (by rw [decide_eq_true_eq]; exact q3), pcJ _ _ 0x2ac _ (by decide)]
      simp only [BitVec.toNat_ofNat, Nat.reduceMod] at q3
      refine j2ac hE (K := 0x610f0250#32) (u := m &&& 0xff0ffff0#32) _ ?_ (At.to h ?_ hCL hmem)
        (by simp) (by simp [h1]) (by simp)
      · rw [apple_iff, show (0x610f0250#32 - 0x31#32 : BitVec 32).toNat = 0x610f021f from rfl]
        omega
      · intro j hj
        repeat rw [upd_hi _ _ _ _ (by decide) hj]
    rw [if_neg (by rw [decide_eq_true_eq]; exact q3), pcS _ _ 0x2e0 rfl]
    simp only [BitVec.toNat_ofNat, Nat.reduceMod] at q3
    -- add w0, w0, #0x30; cmp w1, w0; b.eq 0x2b8; b 0x7c
    refine stp hrun hP hCL 0x2e0 rfl rfl (by decide +kernel)
      (ins := .addSubImm .W32 .ADD (.gpr 0#5) (.gpr 0#5) 0x030#12 false) rfl ?_
    rw [ex_add_imm32 0#5 0#5 (by decide) (by decide), pcS _ _ 0x2e4 rfl]
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false, tz,
      show BitVec.zeroExtend 32 (0x030#12) = 0x30#32 from rfl, BitVec.reduceAdd]
    refine stp hrun hP hCL 0x2e4 rfl rfl (by decide +kernel)
      (ins := .addSubShift .W32 .SUBS .xzr (.gpr 1#5) (.gpr 0#5) .LSL 0) rfl ?_
    rw [ex_cmpW 1#5 0#5 (by decide) (by decide), pcS _ _ 0x2e8 rfl]
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false, tz, h1]
    refine stp hrun hP hCL 0x2e8 rfl rfl (by decide +kernel)
      (ins := .bCond .EQ 0xffffffffffffffd0#64) rfl ?_
    rw [ex_bcond, holds_eq]
    by_cases q4 : m &&& 0xff0ffff0#32 = 0x610f0280#32
    · rw [if_pos (by rw [decide_eq_true_eq]; exact q4), pcJ _ _ 0x2b8 _ (by decide)]
      have := congrArg BitVec.toNat q4
      simp only [BitVec.toNat_ofNat, Nat.reduceMod] at this
      refine j2b8 hE _ ((apple_iff m).2 (by omega)) (At.to h ?_ hCL hmem) (by simp)
      intro j hj
      repeat rw [upd_hi _ _ _ _ (by decide) hj]
    rw [if_neg (by rw [decide_eq_true_eq]; exact q4), pcS _ _ 0x2ec rfl]
    have q4' : (m &&& 0xff0ffff0#32).toNat ≠ 0x610f0280 := fun e => q4 (BitVec.eq_of_toNat_eq e)
    refine stp hrun hP hCL 0x2ec rfl rfl (by decide +kernel) (ins := .b 0xfffffffffffffd90#64) rfl ?_
    rw [ex_b, pcJ _ _ 0x7c _ (by decide)]
    rw [← apple_false W m (by rw [← Bool.not_eq_true, apple_iff]; omega)]
    refine Reach.done (At.to h ?_ hCL hmem)
    intro j hj
    repeat rw [upd_hi _ _ _ _ (by decide) hj]
  rw [if_neg (by rw [decide_eq_true_eq]; exact q2), pcS _ _ 0x2a0 rfl]
  simp only [BitVec.toNat_ofNat, Nat.reduceMod] at q2
  -- add w0, w0, #0xc0; cmp w1, w0; b.hi 0x2f0
  refine stp hrun hP hCL 0x2a0 rfl rfl (by decide +kernel)
    (ins := .addSubImm .W32 .ADD (.gpr 0#5) (.gpr 0#5) 0x0c0#12 false) rfl ?_
  rw [ex_add_imm32 0#5 0#5 (by decide) (by decide), pcS _ _ 0x2a4 rfl]
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, tz,
    show BitVec.zeroExtend 32 (0x0c0#12) = 0xc0#32 from rfl, BitVec.reduceAdd]
  refine stp hrun hP hCL 0x2a4 rfl rfl (by decide +kernel)
    (ins := .addSubShift .W32 .SUBS .xzr (.gpr 1#5) (.gpr 0#5) .LSL 0) rfl ?_
  rw [ex_cmpW 1#5 0#5 (by decide) (by decide), pcS _ _ 0x2a8 rfl]
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, tz, h1]
  refine stp hrun hP hCL 0x2a8 rfl rfl (by decide +kernel)
    (ins := .bCond .HI 0x48#64) rfl ?_
  rw [ex_bcond, holds_hi]
  by_cases q5 : (0x610f0350#32 : BitVec 32).toNat < (m &&& 0xff0ffff0#32).toNat
  · rw [if_pos (by rw [decide_eq_true_eq]; exact q5), pcJ _ _ 0x2f0 _ (by decide)]
    simp only [BitVec.toNat_ofNat, Nat.reduceMod] at q5
    -- and w4, w4, #0xffffffe0; add w0, w0, #0x30; and w4, w4, #0xff0fffff; cmp w4, w0; b.eq 0x2b8
    refine stp hrun hP hCL 0x2f0 rfl rfl (by decide +kernel)
      (ins := .logicalImm .W32 .AND (.gpr 4#5) (.gpr 4#5) 0xffffffe0ffffffe0#64) rfl ?_
    rw [ex_andWi 4#5 4#5 (by decide) (by decide) _ 0xffffffe0#32 (by decide), pcS _ _ 0x2f4 rfl]
    refine stp hrun hP hCL 0x2f4 rfl rfl (by decide +kernel)
      (ins := .addSubImm .W32 .ADD (.gpr 0#5) (.gpr 0#5) 0x030#12 false) rfl ?_
    rw [ex_add_imm32 0#5 0#5 (by decide) (by decide), pcS _ _ 0x2f8 rfl]
    refine stp hrun hP hCL 0x2f8 rfl rfl (by decide +kernel)
      (ins := .logicalImm .W32 .AND (.gpr 4#5) (.gpr 4#5) 0xff0fffffff0fffff#64) rfl ?_
    rw [ex_andWi 4#5 4#5 (by decide) (by decide) _ 0xff0fffff#32 (by decide), pcS _ _ 0x2fc rfl]
    refine stp hrun hP hCL 0x2fc rfl rfl (by decide +kernel)
      (ins := .addSubShift .W32 .SUBS .xzr (.gpr 4#5) (.gpr 0#5) .LSL 0) rfl ?_
    rw [ex_cmpW 4#5 0#5 (by decide) (by decide), pcS _ _ 0x300 rfl]
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false, tz, h4,
      show BitVec.zeroExtend 32 (0x030#12) = 0x30#32 from rfl, BitVec.reduceAdd, m_and_e0]
    refine stp hrun hP hCL 0x300 rfl rfl (by decide +kernel)
      (ins := .bCond .EQ 0xffffffffffffffb8#64) rfl ?_
    rw [ex_bcond, holds_eq]
    have e5 := and_lowclear5 (m &&& 0xff0ffff0#32)
    by_cases q6 : (m &&& 0xff0ffff0#32) &&& 0xffffffe0#32 = 0x610f0380#32
    · rw [if_pos (by rw [decide_eq_true_eq]; exact q6), pcJ _ _ 0x2b8 _ (by decide)]
      have := congrArg BitVec.toNat q6
      simp only [BitVec.toNat_ofNat, Nat.reduceMod] at this
      refine j2b8 hE _ ((apple_iff m).2 (by omega)) (At.to h ?_ hCL hmem) (by simp)
      intro j hj
      repeat rw [upd_hi _ _ _ _ (by decide) hj]
    rw [if_neg (by rw [decide_eq_true_eq]; exact q6), pcS _ _ 0x304 rfl]
    have q6' : ((m &&& 0xff0ffff0#32) &&& 0xffffffe0#32).toNat ≠ 0x610f0380 :=
      fun e => q6 (BitVec.eq_of_toNat_eq e)
    refine stp hrun hP hCL 0x304 rfl rfl (by decide +kernel) (ins := .b 0xfffffffffffffd78#64) rfl ?_
    rw [ex_b, pcJ _ _ 0x7c _ (by decide)]
    rw [← apple_false W m (by rw [← Bool.not_eq_true, apple_iff]; omega)]
    refine Reach.done (At.to h ?_ hCL hmem)
    intro j hj
    repeat rw [upd_hi _ _ _ _ (by decide) hj]
  rw [if_neg (by rw [decide_eq_true_eq]; exact q5), pcS _ _ 0x2ac rfl]
  simp only [BitVec.toNat_ofNat, Nat.reduceMod] at q5
  refine j2ac hE (K := 0x610f0350#32) (u := m &&& 0xff0ffff0#32) _ ?_ (At.to h ?_ hCL hmem)
    (by simp) (by simp [h1]) (by simp)
  · rw [apple_iff, show (0x610f0350#32 - 0x31#32 : BitVec 32).toNat = 0x610f031f from rfl]
    omega
  · intro j hj
    repeat rw [upd_hi _ _ _ _ (by decide) hj]

/-- `0x1ac`: `mov w1, #0x11000; orr w0, w0, w1; str w0, [x19]; b 0x7c`. -/
theorem j1ac (hE : EnvOk pl ex) {rr m c : BitVec 32} {s : State}
    (h : At pl ex s0 ea H 0x1ac rr m c e s) (h0 : (s.regs.regs 0#5).truncate 32 = c) :
    Reach cpu (P pl ex) s (At pl ex s0 ea H 0x7c rr m (c ||| 0x11000#32) e) := by
  have hP := placeable hE
  have hrun := h.run
  have hCL := h.code
  have hmem := h.mem
  have hx19 := h.x19
  rw [← mkS_self s, h.pc]
  refine stp hrun hP hCL 0x1ac rfl rfl (by decide +kernel)
    (ins := .moveWide .W32 .MOVZ (.gpr 1#5) 0x1000#16 0) rfl ?_
  rw [ex_movzW 1#5 (by decide) _ 0x1000#32 (by decide), pcS _ _ 0x1b0 rfl]
  refine stp hrun hP hCL 0x1b0 rfl rfl (by decide +kernel)
    (ins := .moveWide .W32 .MOVK (.gpr 1#5) 0x0001#16 16) rfl ?_
  rw [ex_movkW 1#5 (by decide) _ 0x11000#32 (by simp only [upd_same, tz]; decide),
    pcS _ _ 0x1b4 rfl]
  refine stp hrun hP hCL 0x1b4 rfl rfl (by decide +kernel)
    (ins := .logicalShift .W32 .ORR (.gpr 0#5) (.gpr 0#5) (.gpr 1#5) .LSL 0) rfl ?_
  rw [ex_orrW 0#5 0#5 1#5 (by decide) (by decide) (by decide), pcS _ _ 0x1b8 rfl]
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, tz, h0]
  have hw := cap_wr hmem (c ||| 0x11000#32)
  refine stpC hrun hP hCL 0x1b8 rfl rfl (by decide +kernel)
    (ins := .str .W32 (.gpr 0#5) (.Offset (.gpr 19#5) 0#64)) rfl ?_
  rw [ex_strw 0#5 19#5 (by decide) (by decide) _
    (by simp only [upd_apply, BitVec.reduceEq, if_false, BitVec.add_zero, hx19]; exact hw.1),
    pcS _ _ 0x1bc rfl]
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, BitVec.add_zero, tz, mkS_mem, hx19]
  intro hCL'
  refine stp hrun hP hCL' 0x1bc rfl rfl (by decide +kernel) (ins := .b 0xfffffffffffffec0#64) rfl ?_
  rw [ex_b, pcJ _ _ 0x7c _ (by decide)]
  refine Reach.done (At.to h ?_ hCL' hw.2)
  intro j hj
  repeat rw [upd_hi _ _ _ _ (by decide) hj]

/-- `0x274`: the Ampere test `lsr w2, w4, #24; cmp w2, #0xc0; b.eq 0x1ac`, else bit 12 and the
Apple test. -/
theorem j274 (hE : EnvOk pl ex) {rr m c T : BitVec 32} {s : State}
    (h : At pl ex s0 ea H 0x274 rr m c e s) (h0 : (s.regs.regs 0#5).truncate 32 = c)
    (h1 : (s.regs.regs 1#5).truncate 32 = m &&& 0xff0ffff0#32)
    (h4 : (s.regs.regs 4#5).truncate 32 = m)
    (hT1 : implementer m = 0xc0 → T = c ||| 0x11000#32)
    (hT2 : implementer m ≠ 0xc0 → T = c ||| 0x1000#32 ||| bitIf (appleB m) 15) :
    Reach cpu (P pl ex) s (At pl ex s0 ea H 0x7c rr m T e) := by
  have hP := placeable hE
  have hrun := h.run
  have hCL := h.code
  have hmem := h.mem
  have hx19 := h.x19
  rw [← mkS_self s, h.pc]
  refine stp hrun hP hCL 0x274 rfl rfl (by decide +kernel)
    (ins := .bitfield .W32 .UBFM (.gpr 2#5) (.gpr 4#5) 24 31) rfl ?_
  rw [ex_lsrW24 2#5 4#5 (by decide) (by decide), pcS _ _ 0x278 rfl, h4]
  refine stp hrun hP hCL 0x278 rfl rfl (by decide +kernel)
    (ins := .addSubImm .W32 .SUBS .xzr (.gpr 2#5) 0x0c0#12 false) rfl ?_
  rw [ex_cmpWi 2#5 (by decide), pcS _ _ 0x27c rfl]
  simp only [upd_same, tz, show BitVec.zeroExtend 32 (0x0c0#12) = 0x0c0#32 from rfl]
  refine stp hrun hP hCL 0x27c rfl rfl (by decide +kernel)
    (ins := .bCond .EQ 0xffffffffffffff30#64) rfl ?_
  rw [ex_bcond, holds_eq]
  by_cases q : m >>> 24 = 0x0c0#32
  · rw [if_pos (by rw [decide_eq_true_eq]; exact q), pcJ _ _ 0x1ac _ (by decide)]
    rw [hT1 ((shr24_c0 m).1 q)]
    refine j1ac hE (At.to h ?_ hCL hmem) (by simp [h0])
    intro j hj
    repeat rw [upd_hi _ _ _ _ (by decide) hj]
  rw [if_neg (by rw [decide_eq_true_eq]; exact q), pcS _ _ 0x280 rfl]
  rw [hT2 (fun e => q ((shr24_c0 m).2 e))]
  refine stp hrun hP hCL 0x280 rfl rfl (by decide +kernel)
    (ins := .logicalImm .W32 .ORR (.gpr 0#5) (.gpr 0#5) 0x0000100000001000#64) rfl ?_
  rw [ex_orrWi 0#5 0#5 (by decide) (by decide) _ 0x1000#32 (by decide), pcS _ _ 0x284 rfl]
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, tz, h0]
  have hw := cap_wr hmem (c ||| 0x1000#32)
  refine stpC hrun hP hCL 0x284 rfl rfl (by decide +kernel)
    (ins := .str .W32 (.gpr 0#5) (.Offset (.gpr 19#5) 0#64)) rfl ?_
  rw [ex_strw 0#5 19#5 (by decide) (by decide) _
    (by simp only [upd_apply, BitVec.reduceEq, if_false, BitVec.add_zero, hx19]; exact hw.1),
    pcS _ _ 0x288 rfl]
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, BitVec.add_zero, tz, mkS_mem, hx19]
  intro hCL'
  refine j288 hE (At.to h ?_ hCL' hw.2) (by simp [h1]) (by simp [h4])
  intro j hj
  repeat rw [upd_hi _ _ _ _ (by decide) hj]

/-- `0x1a0`: `cmp w3, #0; ccmp w2, #0, #0, eq; b.eq 0x274`, else `0x1ac`; `w3`, `w2` are the
flags `A` (part `0xd40`) and `D` (part `0xd4f`). -/
theorem j1a0 (hE : EnvOk pl ex) {rr m c T : BitVec 32} {s : State} (A D : Bool)
    (h : At pl ex s0 ea H 0x1a0 rr m c e s) (h0 : (s.regs.regs 0#5).truncate 32 = c)
    (h1 : (s.regs.regs 1#5).truncate 32 = m &&& 0xff0ffff0#32)
    (h4 : (s.regs.regs 4#5).truncate 32 = m)
    (h3 : (s.regs.regs 3#5).truncate 32 = if A then 1#32 else 0#32)
    (h2 : (s.regs.regs 2#5).truncate 32 = if D then 1#32 else 0#32)
    (hTa : (A || D) = true → T = c ||| 0x11000#32)
    (hTb : A = false → D = false → implementer m = 0xc0 → T = c ||| 0x11000#32)
    (hTc : A = false → D = false → implementer m ≠ 0xc0 →
      T = c ||| 0x1000#32 ||| bitIf (appleB m) 15) :
    Reach cpu (P pl ex) s (At pl ex s0 ea H 0x7c rr m T e) := by
  have hP := placeable hE
  have hrun := h.run
  have hCL := h.code
  have hmem := h.mem
  rw [← mkS_self s, h.pc]
  refine stp hrun hP hCL 0x1a0 rfl rfl (by decide +kernel)
    (ins := .addSubImm .W32 .SUBS .xzr (.gpr 3#5) 0x000#12 false) rfl ?_
  rw [ex_cmpWi 3#5 (by decide), pcS _ _ 0x1a4 rfl, h3]
  refine stp hrun hP hCL 0x1a4 rfl rfl (by decide +kernel)
    (ins := .condCompareImm .W32 true (.gpr 2#5) 0x00#5 0x0#4 .EQ) rfl ?_
  rw [ex_ccmpW0 2#5 (by decide), pcS _ _ 0x1a8 rfl, h2]
  refine stp hrun hP hCL 0x1a8 rfl rfl (by decide +kernel)
    (ins := .bCond .EQ 0xcc#64) rfl ?_
  rw [ex_bcond]
  have hr : ∀ j : BitVec 5, 7 ≤ j.toNat → s.regs.regs j = s.regs.regs j := fun _ _ => rfl
  cases A <;> cases D <;> simp only [Bool.false_eq_true, if_true, if_false]
  · rw [if_pos (by decide), pcJ _ _ 0x274 _ (by decide)]
    exact j274 hE (At.to h hr hCL hmem) h0 h1 h4 (hTb rfl rfl) (hTc rfl rfl)
  · rw [if_neg (by decide), pcS _ _ 0x1ac rfl]
    rw [hTa rfl]
    exact j1ac hE (At.to h hr hCL hmem) h0
  · rw [if_neg (by decide), pcS _ _ 0x1ac rfl]
    rw [hTa rfl]
    exact j1ac hE (At.to h hr hCL hmem) h0
  · rw [if_neg (by decide), pcS _ _ 0x1ac rfl]
    rw [hTa rfl]
    exact j1ac hE (At.to h hr hCL hmem) h0

theorem m_and_f0 (m : BitVec 32) : m &&& 0xfffffff0#32 &&& 0xff0fffff#32 = m &&& 0xff0ffff0#32 := by
  rw [BitVec.and_assoc]; rfl

end

/-! ## The three statements of the Part (verbatim from `Blueprint.lean`) -/

section
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)} {s0 : State}
  {ea : BitVec 64} {H : SepProp} {e : BitVec 32}

/-- `0x10c`–`0x148`: the `rsa_neonized` test. -/
theorem segU4 (hE : EnvOk pl ex) {m c : BitVec 32}
    {s : State} (h : At pl ex s0 ea H 0x10c 0#32 m c e s) :
    Reach cpu (P pl ex) s (fun s' => At pl ex s0 ea H 0x14c (rsaVal m c) m c e s' ∧
      (s'.regs.regs 0#5).truncate 32 = c) := by
  have hP := placeable hE
  have hrun := h.run
  have hCL := h.code
  have hmem := h.mem
  have hx19 := h.x19
  rw [← mkS_self s, h.pc]
  -- ldr w0, [x19]
  refine stp hrun hP hCL 0x10c rfl rfl (by decide +kernel)
    (ins := .ldr .W32 .W32 false (.gpr 0#5) (.Offset (.gpr 19#5) 0#64)) rfl ?_
  rw [ex_ldrw 0#5 19#5 (by decide) (by decide) _
    (by rw [hx19, BitVec.add_zero]; exact (cap_rd hmem).1), pcS _ _ 0x110 rfl]
  simp only [hx19, BitVec.add_zero, (cap_rd hmem).2]
  -- tbz w0, #0, 0x14c
  refine stp hrun hP hCL 0x110 rfl rfl (by decide +kernel)
    (ins := .tbz .W32 false (.gpr 0#5) 0 0x3c#64) rfl ?_
  rw [ex_tbz32 0#5 (by decide), upd_same, gz c 0 (by decide)]
  by_cases hc0 : c.getLsbD 0 = true
  · rw [if_neg (by simp [hc0]), pcS _ _ 0x114 rfl]
    -- the GOT load of `OPENSSL_arm_midr`
    refine got_data hE (k := 0x114) (sym := "OPENSSL_arm_midr") (n := 1#5) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) rfl rfl rfl (by decide +kernel) (by decide) hrun hCL ?_
    -- mov w3, #0xffb0; movk w3, #0xff0f, lsl #16
    refine stp hrun hP hCL 0x11c rfl rfl (by decide +kernel)
      (ins := .moveWide .W32 .MOVZ (.gpr 3#5) 0xffb0#16 0) rfl ?_
    rw [ex_movzW 3#5 (by decide) _ 0xffb0#32 (by decide), pcS _ _ 0x120 rfl]
    refine stp hrun hP hCL 0x120 rfl rfl (by decide +kernel)
      (ins := .moveWide .W32 .MOVK (.gpr 3#5) 0xff0f#16 16) rfl ?_
    rw [ex_movkW 3#5 (by decide) _ 0xff0fffb0#32 (by simp only [upd_same, tz]; decide),
      pcS _ _ 0x124 rfl]
    -- mov w2, #0xd080; movk w2, #0x410f, lsl #16
    refine stp hrun hP hCL 0x124 rfl rfl (by decide +kernel)
      (ins := .moveWide .W32 .MOVZ (.gpr 2#5) 0xd080#16 0) rfl ?_
    rw [ex_movzW 2#5 (by decide) _ 0xd080#32 (by decide), pcS _ _ 0x128 rfl]
    refine stp hrun hP hCL 0x128 rfl rfl (by decide +kernel)
      (ins := .moveWide .W32 .MOVK (.gpr 2#5) 0x410f#16 16) rfl ?_
    rw [ex_movkW 2#5 (by decide) _ 0x410fd080#32 (by simp only [upd_same, tz]; decide),
      pcS _ _ 0x12c rfl]
    -- ldr w1, [x1]
    have hm := midr_rd hmem
    refine stp hrun hP hCL 0x12c rfl rfl (by decide +kernel)
      (ins := .ldr .W32 .W32 false (.gpr 1#5) (.Offset (.gpr 1#5) 0#64)) rfl ?_
    rw [ex_ldrw 1#5 1#5 (by decide) (by decide) _
      (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, BitVec.add_zero]; exact hm.1),
      pcS _ _ 0x130 rfl]
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false, BitVec.add_zero, hm.2]
    -- and w1, w1, w3
    refine stp hrun hP hCL 0x130 rfl rfl (by decide +kernel)
      (ins := .logicalShift .W32 .AND (.gpr 1#5) (.gpr 1#5) (.gpr 3#5) .LSL 0) rfl ?_
    rw [ex_andW 1#5 1#5 3#5 (by decide) (by decide) (by decide), pcS _ _ 0x134 rfl]
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false, tz]
    -- cmp w1, w2
    refine stp hrun hP hCL 0x134 rfl rfl (by decide +kernel)
      (ins := .addSubShift .W32 .SUBS .xzr (.gpr 1#5) (.gpr 2#5) .LSL 0) rfl ?_
    rw [ex_cmpW 1#5 2#5 (by decide) (by decide), pcS _ _ 0x138 rfl]
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false, tz]
    -- b.ne 0x14c
    refine stp hrun hP hCL 0x138 rfl rfl (by decide +kernel)
      (ins := .bCond .NE 0x14#64) rfl ?_
    rw [ex_bcond, holds_ne]
    by_cases hq : m &&& 0xff0fffb0#32 = 0x410fd080#32
    · have hr : rsaVal m c = 1#32 := by
        simp only [rsaVal, hc0, (rsa_iff m).1 hq, Bool.and_self, if_true]
      rw [if_neg (by simp [hq]), pcS _ _ 0x13c rfl]
      -- the GOT load of `OPENSSL_armv8_rsa_neonized`
      refine got_data hE (k := 0x13c) (sym := "OPENSSL_armv8_rsa_neonized") (n := 1#5)
        (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl (by decide +kernel)
        (by decide) hrun hCL ?_
      -- mov w2, #1
      refine stp hrun hP hCL 0x144 rfl rfl (by decide +kernel)
        (ins := .moveWide .W32 .MOVZ (.gpr 2#5) 0x0001#16 0) rfl ?_
      rw [ex_movzW 2#5 (by decide) _ 1#32 (by decide), pcS _ _ 0x148 rfl]
      -- str w2, [x1]
      have hw := rsa_wr hmem 1#32
      refine stpC hrun hP hCL 0x148 rfl rfl (by decide +kernel)
        (ins := .str .W32 (.gpr 2#5) (.Offset (.gpr 1#5) 0#64)) rfl ?_
      rw [ex_strw 2#5 1#5 (by decide) (by decide) _
        (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, BitVec.add_zero]; exact hw.1),
        pcS _ _ 0x14c rfl]
      simp only [upd_apply, BitVec.reduceEq, if_true, if_false, BitVec.add_zero, tz, mkS_mem]
      intro hCL'
      refine Reach.done ⟨At.to h ?_ hCL' ?_, ?_⟩
      · intro j hj
        repeat rw [upd_hi _ _ _ _ (by decide) hj]
      · rw [hr]; exact hw.2
      · simp
    · have hr : rsaVal m c = 0#32 := by
        have := mt (rsa_iff m).2 hq
        simp only [Bool.not_eq_true] at this
        simp only [rsaVal, this, Bool.and_false, Bool.false_eq_true, if_false]
      rw [if_pos (by simp [hq]), pcJ _ _ 0x14c _ (by decide)]
      refine Reach.done ⟨At.to h ?_ hCL ?_, by simp⟩
      · intro j hj
        repeat rw [upd_hi _ _ _ _ (by decide) hj]
      · rw [hr]; exact hmem
  · rw [if_pos (by simpa using hc0), pcJ _ _ 0x14c _ (by decide)]
    have hr : rsaVal m c = 0#32 := by
      simp only [rsaVal, show c.getLsbD 0 = false from by simpa using hc0, Bool.false_and]; rfl
    refine Reach.done ⟨At.to h (fun j hj => upd_hi _ _ _ _ (by decide) hj) hCL ?_, by simp [mkS_regs]⟩
    rw [hr]; exact hmem

/-- `0x14c`–`0x304`: the model comparisons, ending at `0x7c`. -/
theorem segU5 (hE : EnvOk pl ex) {rr m c : BitVec 32}
    {s : State} (h : At pl ex s0 ea H 0x14c rr m c e s) (hw : (s.regs.regs 0#5).truncate 32 = c) :
    Reach cpu (P pl ex) s (At pl ex s0 ea H 0x7c rr m (c ||| capModel m c) e) := by
  have hP := placeable hE
  have hrun := h.run
  have hCL := h.code
  have hmem := h.mem
  rw [← mkS_self s, h.pc]
  -- tbz w0, #11, 0x7c
  refine stp hrun hP hCL 0x14c rfl rfl (by decide +kernel)
    (ins := .tbz .W32 false (.gpr 0#5) 11 0xffffffffffffff30#64) rfl ?_
  rw [ex_tbz32 0#5 (by decide)]
  have hb11 : (s.regs.regs 0#5).getLsbD 11 = c.getLsbD 11 := by
    rw [← hw]; simp [BitVec.getLsbD_setWidth]
  rw [hb11]
  by_cases h11 : c.getLsbD 11 = true
  swap
  · rw [if_pos (by simpa using h11), pcJ _ _ 0x7c _ (by decide)]
    rw [capModel_off m c (by simpa using h11), BitVec.or_zero]
    exact Reach.done (At.to h (fun _ _ => rfl) hCL hmem)
  rw [if_neg (by simp [h11]), pcS _ _ 0x150 rfl]
  -- the GOT load of `OPENSSL_arm_midr`
  refine got_data hE (k := 0x150) (sym := "OPENSSL_arm_midr") (n := 1#5) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) rfl rfl rfl (by decide +kernel) (by decide) hrun hCL ?_
  -- mov w3, #0xd400; movk w3, #0x410f, lsl #16
  refine stp hrun hP hCL 0x158 rfl rfl (by decide +kernel)
    (ins := .moveWide .W32 .MOVZ (.gpr 3#5) 0xd400#16 0) rfl ?_
  rw [ex_movzW 3#5 (by decide) _ 0xd400#32 (by decide), pcS _ _ 0x15c rfl]
  refine stp hrun hP hCL 0x15c rfl rfl (by decide +kernel)
    (ins := .moveWide .W32 .MOVK (.gpr 3#5) 0x410f#16 16) rfl ?_
  rw [ex_movkW 3#5 (by decide) _ 0x410fd400#32 (by simp only [upd_same, tz]; decide),
    pcS _ _ 0x160 rfl]
  -- add w2, w3, #0xf0; sub w6, w2, #0x60
  refine stp hrun hP hCL 0x160 rfl rfl (by decide +kernel)
    (ins := .addSubImm .W32 .ADD (.gpr 2#5) (.gpr 3#5) 0x0f0#12 false) rfl ?_
  rw [ex_add_imm32 2#5 3#5 (by decide) (by decide), pcS _ _ 0x164 rfl]
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, tz,
    show BitVec.zeroExtend 32 (0x0f0#12) = 0xf0#32 from rfl, BitVec.reduceAdd]
  refine stp hrun hP hCL 0x164 rfl rfl (by decide +kernel)
    (ins := .addSubImm .W32 .SUB (.gpr 6#5) (.gpr 2#5) 0x060#12 false) rfl ?_
  rw [ex_subWi 6#5 2#5 (by decide) (by decide), pcS _ _ 0x168 rfl]
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, tz,
    show BitVec.zeroExtend 32 (0x060#12) = 0x60#32 from rfl, BitVec.reduceSub]
  -- mov w5, #0xd490; ldr w4, [x1]; movk w5, #0x6d0f, lsl #16
  refine stp hrun hP hCL 0x168 rfl rfl (by decide +kernel)
    (ins := .moveWide .W32 .MOVZ (.gpr 5#5) 0xd490#16 0) rfl ?_
  rw [ex_movzW 5#5 (by decide) _ 0xd490#32 (by decide), pcS _ _ 0x16c rfl]
  have hm := midr_rd hmem
  refine stp hrun hP hCL 0x16c rfl rfl (by decide +kernel)
    (ins := .ldr .W32 .W32 false (.gpr 4#5) (.Offset (.gpr 1#5) 0#64)) rfl ?_
  rw [ex_ldrw 4#5 1#5 (by decide) (by decide) _
    (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, BitVec.add_zero]; exact hm.1),
    pcS _ _ 0x170 rfl]
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, BitVec.add_zero, hm.2]
  refine stp hrun hP hCL 0x170 rfl rfl (by decide +kernel)
    (ins := .moveWide .W32 .MOVK (.gpr 5#5) 0x6d0f#16 16) rfl ?_
  rw [ex_movkW 5#5 (by decide) _ 0x6d0fd490#32
    (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false, tz]; decide), pcS _ _ 0x174 rfl]
  -- and w1, w4, #0xfffffff0; and w1, w1, #0xff0fffff
  refine stp hrun hP hCL 0x174 rfl rfl (by decide +kernel)
    (ins := .logicalImm .W32 .AND (.gpr 1#5) (.gpr 4#5) 0xfffffff0fffffff0#64) rfl ?_
  rw [ex_andWi 1#5 4#5 (by decide) (by decide) _ 0xfffffff0#32 (by decide), pcS _ _ 0x178 rfl]
  refine stp hrun hP hCL 0x178 rfl rfl (by decide +kernel)
    (ins := .logicalImm .W32 .AND (.gpr 1#5) (.gpr 1#5) 0xff0fffffff0fffff#64) rfl ?_
  rw [ex_andWi 1#5 1#5 (by decide) (by decide) _ 0xff0fffff#32 (by decide), pcS _ _ 0x17c rfl]
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, tz, m_and_f0]
  -- cmp w1, w3; cset w3, eq; cmp w1, w2; cset w2, eq
  refine stp hrun hP hCL 0x17c rfl rfl (by decide +kernel)
    (ins := .addSubShift .W32 .SUBS .xzr (.gpr 1#5) (.gpr 3#5) .LSL 0) rfl ?_
  rw [ex_cmpW 1#5 3#5 (by decide) (by decide), pcS _ _ 0x180 rfl]
  refine stp hrun hP hCL 0x180 rfl rfl (by decide +kernel)
    (ins := .condSelect .W32 .CSINC (.gpr 3#5) .xzr .xzr .NE) rfl ?_
  rw [ex_csetW 3#5 (by decide), pcS _ _ 0x184 rfl]
  refine stp hrun hP hCL 0x184 rfl rfl (by decide +kernel)
    (ins := .addSubShift .W32 .SUBS .xzr (.gpr 1#5) (.gpr 2#5) .LSL 0) rfl ?_
  rw [ex_cmpW 1#5 2#5 (by decide) (by decide), pcS _ _ 0x188 rfl]
  refine stp hrun hP hCL 0x188 rfl rfl (by decide +kernel)
    (ins := .condSelect .W32 .CSINC (.gpr 2#5) .xzr .xzr .NE) rfl ?_
  rw [ex_csetW 2#5 (by decide), pcS _ _ 0x18c rfl]
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, tz, holds_ne]
  -- cmp w3, #0; ccmp w1, w6, #4, eq; ccmp w1, w5, #4, ne; ccmp w2, #0, #0, ne; b.eq 0x2c4
  refine stp hrun hP hCL 0x18c rfl rfl (by decide +kernel)
    (ins := .addSubImm .W32 .SUBS .xzr (.gpr 3#5) 0x000#12 false) rfl ?_
  rw [ex_cmpWi 3#5 (by decide), pcS _ _ 0x190 rfl]
  refine stp hrun hP hCL 0x190 rfl rfl (by decide +kernel)
    (ins := .condCompareReg .W32 true (.gpr 1#5) (.gpr 6#5) 0x4#4 .EQ) rfl ?_
  rw [ex_ccmpW 1#5 6#5 (by decide) (by decide), pcS _ _ 0x194 rfl]
  refine stp hrun hP hCL 0x194 rfl rfl (by decide +kernel)
    (ins := .condCompareReg .W32 true (.gpr 1#5) (.gpr 5#5) 0x4#4 .NE) rfl ?_
  rw [ex_ccmpW 1#5 5#5 (by decide) (by decide), pcS _ _ 0x198 rfl]
  refine stp hrun hP hCL 0x198 rfl rfl (by decide +kernel)
    (ins := .condCompareImm .W32 true (.gpr 2#5) 0x00#5 0x0#4 .NE) rfl ?_
  rw [ex_ccmpW0 2#5 (by decide), pcS _ _ 0x19c rfl]
  refine stp hrun hP hCL 0x19c rfl rfl (by decide +kernel)
    (ins := .bCond .EQ 0x128#64) rfl ?_
  rw [ex_bcond]
  have i41 : ∀ n : Nat, (m &&& 0xff0ffff0#32).toNat = n → n / 2 ^ 24 ≠ 0xc0 → implementer m ≠ 0xc0 :=
    fun n e hn => by rw [implementer_eq, e]; exact hn
  have ap : ∀ n : Nat, (m &&& 0xff0ffff0#32).toNat = n → n / 2 ^ 24 ≠ 0x61 → appleB m = false :=
    fun n e hn => by rw [← Bool.not_eq_true, apple_iff, e]; omega
  by_cases hA : m &&& 0xff0ffff0#32 = 0x410fd400#32
  · have hA' : (m &&& 0xff0ffff0#32).toNat = 0x410fd400 := by rw [hA]; rfl
    rw [if_neg (by simp (config := {decide := true}) [hA, holds_eq, holds_ne]), pcS _ _ 0x1a0 rfl]
    refine j1a0 hE true false (At.to h ?_ hCL hmem) (by simp [hw]) (by simp) (by simp)
      (by simp [hA]) (by simp [hA]) ?_ (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
    · intro j hj
      repeat rw [upd_hi _ _ _ _ (by decide) hj]
    · intro _; rw [capModel_a m c h11 (Or.inl hA')]
  by_cases hN : m &&& 0xff0ffff0#32 = 0x410fd490#32
  · have hN' : (m &&& 0xff0ffff0#32).toNat = 0x410fd490 := by rw [hN]; rfl
    rw [if_neg (by simp (config := {decide := true}) [hN, holds_eq, holds_ne]), pcS _ _ 0x1a0 rfl]
    refine j1a0 hE false false (At.to h ?_ hCL hmem) (by simp [hw]) (by simp) (by simp)
      (by simp [hN]) (by simp [hN]) (fun h => absurd h (by decide))
      (fun _ _ hi => absurd hi (i41 _ hN' (by decide))) ?_
    · intro j hj
      repeat rw [upd_hi _ _ _ _ (by decide) hj]
    · intro _ _ _
      rw [capModel_b m c h11 (Or.inl hN'), ap _ hN' (by decide)]
      simp [bitIf]
  by_cases hC : m &&& 0xff0ffff0#32 = 0x6d0fd490#32
  · have hC' : (m &&& 0xff0ffff0#32).toNat = 0x6d0fd490 := by rw [hC]; rfl
    rw [if_neg (by simp (config := {decide := true}) [hC, hA, hN, holds_eq, holds_ne]),
      pcS _ _ 0x1a0 rfl]
    refine j1a0 hE false false (At.to h ?_ hCL hmem) (by simp [hw]) (by simp) (by simp)
      (by simp [hC]) (by simp [hC]) (fun h => absurd h (by decide))
      (fun _ _ hi => absurd hi (i41 _ hC' (by decide))) ?_
    · intro j hj
      repeat rw [upd_hi _ _ _ _ (by decide) hj]
    · intro _ _ _
      rw [capModel_b m c h11 (Or.inr hC'), ap _ hC' (by decide)]
      simp [bitIf]
  by_cases hD : m &&& 0xff0ffff0#32 = 0x410fd4f0#32
  · have hD' : (m &&& 0xff0ffff0#32).toNat = 0x410fd4f0 := by rw [hD]; rfl
    rw [if_neg (by simp (config := {decide := true}) [hD, hA, hN, hC, holds_eq, holds_ne]),
      pcS _ _ 0x1a0 rfl]
    refine j1a0 hE false true (At.to h ?_ hCL hmem) (by simp [hw]) (by simp) (by simp)
      (by simp [hD]) (by simp [hD]) ?_ (fun _ h => absurd h (by decide))
      (fun _ h => absurd h (by decide))
    · intro j hj
      repeat rw [upd_hi _ _ _ _ (by decide) hj]
    · intro _; rw [capModel_a m c h11 (Or.inr hD')]
  rw [if_pos (by simp (config := {decide := true}) [hD, hA, hN, hC, holds_eq, holds_ne]),
    pcJ _ _ 0x2c4 _ (by decide)]
  have hA' : (m &&& 0xff0ffff0#32).toNat ≠ 0x410fd400 := fun e => hA (BitVec.eq_of_toNat_eq e)
  have hN' : (m &&& 0xff0ffff0#32).toNat ≠ 0x410fd490 := fun e => hN (BitVec.eq_of_toNat_eq e)
  have hC' : (m &&& 0xff0ffff0#32).toNat ≠ 0x6d0fd490 := fun e => hC (BitVec.eq_of_toNat_eq e)
  have hD' : (m &&& 0xff0ffff0#32).toNat ≠ 0x410fd4f0 := fun e => hD (BitVec.eq_of_toNat_eq e)
  -- lsr w5, w4, #24; cmp w5, #0xc0; b.ne 0x288; b 0x1a0
  refine stp hrun hP hCL 0x2c4 rfl rfl (by decide +kernel)
    (ins := .bitfield .W32 .UBFM (.gpr 5#5) (.gpr 4#5) 24 31) rfl ?_
  rw [ex_lsrW24 5#5 4#5 (by decide) (by decide), pcS _ _ 0x2c8 rfl]
  refine stp hrun hP hCL 0x2c8 rfl rfl (by decide +kernel)
    (ins := .addSubImm .W32 .SUBS .xzr (.gpr 5#5) 0x0c0#12 false) rfl ?_
  rw [ex_cmpWi 5#5 (by decide), pcS _ _ 0x2cc rfl]
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, tz,
    show BitVec.zeroExtend 32 (0x0c0#12) = 0x0c0#32 from rfl]
  refine stp hrun hP hCL 0x2cc rfl rfl (by decide +kernel)
    (ins := .bCond .NE 0xffffffffffffffbc#64) rfl ?_
  rw [ex_bcond, holds_ne]
  by_cases q : m >>> 24 = 0x0c0#32
  · rw [if_neg (by simp [q]), pcS _ _ 0x2d0 rfl]
    have hi := (shr24_c0 m).1 q
    refine stp hrun hP hCL 0x2d0 rfl rfl (by decide +kernel) (ins := .b 0xfffffffffffffed0#64) rfl ?_
    rw [ex_b, pcJ _ _ 0x1a0 _ (by decide)]
    refine j1a0 hE false false (At.to h ?_ hCL hmem) (by simp [hw]) (by simp) (by simp)
      (by simp [hA]) (by simp [hD]) (fun h => absurd h (by decide)) ?_
      (fun _ _ h => absurd hi h)
    · intro j hj
      repeat rw [upd_hi _ _ _ _ (by decide) hj]
    · intro _ _ _
      rw [capModel_c m c h11 (by rw [implementer_eq] at hi; exact hi)]
  · rw [if_pos (by simp [q]), pcJ _ _ 0x288 _ (by decide)]
    have hi : implementer m ≠ 0xc0 := fun e => q ((shr24_c0 m).2 e)
    rw [capModel_d m c h11 hA' hN' hC' hD' (by rw [implementer_eq] at hi; exact hi)]
    refine j288 hE (At.to h ?_ hCL hmem) (by simp) (by simp)
    intro j hj
    repeat rw [upd_hi _ _ _ _ (by decide) hj]

theorem capHw_bit7 (cpu : V2.Cpu) (h : (capHw cpu).getLsbD 7 = true) :
    cpu.has V2.Hwcap.CPUID = true := by
  have e : cpu.has V2.Hwcap.CPUID = cpu.hwcap.getLsbD 11 := rfl
  rw [e]
  unfold capHw at h
  by_cases h1 : cpu.hwcap.getLsbD 1 <;>
    simp_all [bitIf_getElem]

end

end AesGcmAllStartup.PartB

end
end

section
section
/-! # `OPENSSL_cpuid_setup`, the path with `OPENSSL_armcap` unset: segments (Blueprint)

`0xb0` → `0x7c`: five `getauxval` calls building `capHw`, the probe of `MIDR_EL1`, the
`rsa_neonized` test and the model comparisons. Each segment is stated over the `At` states of
`Defs.lean`, parametric in the words it reads. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllStartup

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw

section
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)} {s0 : State}
  {ea : BitVec 64} {H : SepProp} {e : BitVec 32}

/-- `0xb0`–`0xb8`, and the `HWCAP_ASIMD` block `0x1d4`–`0x270` when bit 1 of `AT_HWCAP` is set. -/
theorem segU1 (hE : EnvOk pl ex) {aux : BitVec 64 → Option (BitVec 64)}
    (hA : HookSat ex "getauxval" (Glibc.getauxvalSpec aux ea)) (h16 : aux 16#64 = some cpu.hwcap)
    {s : State} (h : At pl ex s0 ea H 0xb0 0#32 0#32 0#32 e s) :
    Reach cpu (P pl ex) s (At pl ex s0 ea H 0xbc 0#32 0#32 (capA cpu.hwcap) e) :=
  PartA.segU1 hE hA h16 h

/-- `0xbc`–`0x100`: `HWCAP_SVE`, `HWCAP2_SVE2`, `HWCAP2_RNG`. -/
theorem segU2 (hE : EnvOk pl ex) {aux : BitVec 64 → Option (BitVec 64)}
    (hA : HookSat ex "getauxval" (Glibc.getauxvalSpec aux ea)) (h16 : aux 16#64 = some cpu.hwcap)
    (h26 : aux 26#64 = some cpu.hwcap2) {c : BitVec 32}
    {s : State} (h : At pl ex s0 ea H 0xbc 0#32 0#32 c e s) :
    Reach cpu (P pl ex) s (At pl ex s0 ea H 0x104 0#32 0#32
      (c ||| bitIf (cpu.hwcap.getLsbD 22) 13 ||| bitIf (cpu.hwcap2.getLsbD 1) 14 |||
        bitIf (cpu.hwcap2.getLsbD 16) 8) e) :=
  PartA.segU2 hE hA h16 h26 h

/-- `0x104`–`0x108`, and `0x1c0`–`0x1d0` (the call of `_armv8_cpuid_probe` and the store of its
result into `OPENSSL_arm_midr`) when `c` has bit 7. -/
theorem segU3 (hE : EnvOk pl ex) {c : BitVec 32} {A B C : SepProp}
    (hB : AesGcmAll128.B.Bnd (roData pl))
    (hc7 : c.getLsbD 7 = true → cpu.has V2.Hwcap.CPUID = true)
    {s : State} (h : At pl ex s0 ea (A ∗ B ∗ roData pl ∗ C) 0x104 0#32 0#32 c e s) :
    Reach cpu (P pl ex) s (At pl ex s0 ea (A ∗ B ∗ roData pl ∗ C) 0x10c 0#32 (midrVal cpu c) c e) :=
  PartA.segU3 hE hB hc7 h

/-- `0x10c`–`0x148`: the `rsa_neonized` test. -/
theorem segU4 (hE : EnvOk pl ex) {m c : BitVec 32}
    {s : State} (h : At pl ex s0 ea H 0x10c 0#32 m c e s) :
    Reach cpu (P pl ex) s (fun s' => At pl ex s0 ea H 0x14c (rsaVal m c) m c e s' ∧
      (s'.regs.regs 0#5).truncate 32 = c) :=
  PartB.segU4 hE h

/-- `0x14c`–`0x304`: the model comparisons, ending at `0x7c`. -/
theorem segU5 (hE : EnvOk pl ex) {rr m c : BitVec 32}
    {s : State} (h : At pl ex s0 ea H 0x14c rr m c e s) (hw : (s.regs.regs 0#5).truncate 32 = c) :
    Reach cpu (P pl ex) s (At pl ex s0 ea H 0x7c rr m (c ||| capModel m c) e) :=
  PartB.segU5 hE h hw

theorem capHw_eq (cpu : V2.Cpu) : capHw cpu = capA cpu.hwcap ||| bitIf (cpu.hwcap.getLsbD 22) 13 |||
    bitIf (cpu.hwcap2.getLsbD 1) 14 ||| bitIf (cpu.hwcap2.getLsbD 16) 8 := rfl

theorem capHw_bit7 (cpu : V2.Cpu) (h : (capHw cpu).getLsbD 7 = true) :
    cpu.has V2.Hwcap.CPUID = true :=
  PartB.capHw_bit7 cpu h

/-- The whole unset path, `0xb0` → `0x7c`. -/
theorem unset_path (hE : EnvOk pl ex) {aux : BitVec 64 → Option (BitVec 64)}
    (hA : HookSat ex "getauxval" (Glibc.getauxvalSpec aux ea)) (h16 : aux 16#64 = some cpu.hwcap)
    (h26 : aux 26#64 = some cpu.hwcap2) {A B C : SepProp} (hB : AesGcmAll128.B.Bnd (roData pl))
    {s : State} (h : At pl ex s0 ea (A ∗ B ∗ roData pl ∗ C) 0xb0 0#32 0#32 0#32 e s) :
    Reach cpu (P pl ex) s
      (At pl ex s0 ea (A ∗ B ∗ roData pl ∗ C) 0x7c (rsaOf cpu) (midrOf cpu) (capOf cpu) e) := by
  refine Reach.trans (segU1 hE hA h16 h) fun s1 h1 => ?_
  refine Reach.trans (segU2 hE hA h16 h26 h1) fun s2 h2 => ?_
  rw [← capHw_eq] at h2
  refine Reach.trans (segU3 hE hB (capHw_bit7 cpu) h2) fun s3 h3 => ?_
  refine Reach.trans (segU4 hE h3) fun s4 h4 => ?_
  exact segU5 hE h4.1 h4.2

end

end AesGcmAllStartup

end
end

section
section
/-! # `OPENSSL_cpuid_setup`, mission D `startupOk`: the exit and the second call (Part C)

`exitS`: `0x7c`–`0xac` (restore `x19`, `x29`, `x30`, `autiasp`, zero `x0`–`x6`, `x16`, `x17`,
`ret`), giving the frame back as one region; `again_ok`: the whole second contract (`trigger ≠ 0`),
`0x0`–`0x34`. The statements are those of `Top.lean`. Both end with `tail` (the nine `mov xk, #0`
and the `ret` at `0x10` and at `0x88`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllStartup.PartC

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmAllStartup
open AesGcmAllProvInit (stepI wordAt_i)
open AesGcmDebian (leBytes)

section step
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}

/-- One unrelocated instruction of `WS` at function offset `k`. -/
theorem stp {m : Memory} {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) (k : Nat)
    {w : BitVec 32} {ins : Instr} (hw : WS[k / 4]? = some w) (hk : k % 4 = 0)
    (hr : T.relocAt? (F0 + k) = none) (hd : decode w = some ins)
    (h : Reach cpu (P pl ex) (execInstWithSvc (evalSvc (P pl ex).svc) ins
      (mkS s0 (pl.base + BitVec.ofNat 64 (F0 + k)) r sp ps m v)) Q)
    (hg : Gate cpu ins := by
      exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 (F0 + k)) r sp ps m v) Q :=
  stepI hrun hP hCL slS (by decide) (by decide) hw (by simp only [F0]; omega) hr hd h hg

theorem pcS (b : BitVec 64) (k k' : Nat) (h : k + 4 = k') :
    b + BitVec.ofNat 64 (F0 + k) + 4#64 = b + BitVec.ofNat 64 (F0 + k') := by
  rw [← h, BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp; omega

/-- The nine `mov xk, #0` (`x0`–`x6`, `x16`, `x17`) and the `ret` at `0x10` or `0x88`. -/
theorem tail (hP : opensslDebianAesGcmAllLib.Placeable pl) {k : Nat} (hk : k = 0x10 ∨ k = 0x88)
    {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
    (hCL : (P pl ex).CodeLoaded m)
    (h : ∀ r' : BitVec 5 → BitVec 64, (∀ j : BitVec 5, 7 ≤ j.toNat → j ≠ 16#5 → j ≠ 17#5 →
      r' j = r j) → Q (mkS s0 (r 30#5) r' sp ps m v)) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 (F0 + k)) r sp ps m v) Q := by
  refine AesGcm128.A.zero_run hrun [0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 16#5, 17#5] (F0 + k) r
    ?_ ?_
  · intro j hj
    simp only [List.length_cons, List.length_nil] at hj
    have e : F0 + k + 4 * j = 67584 + 4 * ((k + 4 * j) / 4) := by
      rcases hk with rfl | rfl <;> simp only [F0] <;> omega
    rw [e]
    refine ⟨?_, fetch_slice hP hCL slS ((k + 4 * j) / 4) _ (w := (WS[(k + 4 * j) / 4]?).getD 0)
      ?_ ⟨rfl, by omega, ?_⟩ ?_ ?_⟩
    · rcases hk with rfl | rfl <;> interval_cases j <;> simp
    all_goals rcases hk with rfl | rfl <;> interval_cases j <;> first | rfl | decide +kernel
  · intro r' hr'
    have h30 : r' 30#5 = r 30#5 := hr' _ (by decide)
    have hk' : ∀ j : BitVec 5, 7 ≤ j.toNat → j ≠ 16#5 → j ≠ 17#5 → r' j = r j := by
      intro j h7 h16 h17
      refine hr' j ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, h16, h17⟩ <;> (intro e; subst e; simp at h7)
    rcases hk with rfl | rfl
    · show Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 (F0 + 0x34)) r' sp ps m v) Q
      refine stp hrun hP hCL 0x34 rfl rfl (by decide +kernel) (ins := .ret (.gpr 30#5)) rfl ?_
      rw [ex_ret, h30]
      exact Reach.done (h r' hk')
    · show Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 (F0 + 0xac)) r' sp ps m v) Q
      refine stp hrun hP hCL 0xac rfl rfl (by decide +kernel) (ins := .ret (.gpr 30#5)) rfl ?_
      rw [ex_ret, h30]
      exact Reach.done (h r' hk')

end step

/-- `Returned` and `CallingConventionPreserved` of a final `mkS` state (as `done_of_mkS`). -/
theorem ret_of_mkS {s0 s1 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64}
    {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128} (hrun : s1.status = .Running)
    (hpc : pc = s0.regs.regs 30#5) (hsp : sp = s0.sp)
    (hr : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → r k = s0.regs.regs k)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (v k).truncate 64 = (s0.vregs.regs k).truncate 64) :
    Returned s0 (mkS s1 pc r sp ps m v) ∧ CallingConventionPreserved s0 (mkS s1 pc r sp ps m v) := by
  refine ⟨⟨?_, hsp, hrun⟩, ⟨hsp, ?_⟩⟩
  · rw [mkS_pc, hpc]; rfl
  · have g : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 →
        (mkS s1 pc r sp ps m v).readReg64 (.gpr k) = s0.readReg64 (.gpr k) := by
      intro k h1 h2
      have hk : k ≠ 31#5 := by intro e; subst e; simp at h2
      rw [mkS_readGpr, if_neg hk, readGpr_eq s0 k hk, hr k h1 h2]
    have w : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
        ((mkS s1 pc r sp ps m v).vregs.read k).truncate 64 = (s0.vregs.read k).truncate 64 :=
      fun k h1 h2 => hv k h1 h2
    refine ⟨g _ (by decide) (by decide), g _ (by decide) (by decide), g _ (by decide) (by decide),
      g _ (by decide) (by decide), g _ (by decide) (by decide), g _ (by decide) (by decide),
      g _ (by decide) (by decide), g _ (by decide) (by decide), g _ (by decide) (by decide),
      g _ (by decide) (by decide), g 29#5 (by decide) (by decide), ?_⟩
    simp only [calleeSavedVRegs, VRegFile.calleeSaved]
    rw [w 8#5 (by decide) (by decide), w 9#5 (by decide) (by decide),
      w 10#5 (by decide) (by decide), w 11#5 (by decide) (by decide),
      w 12#5 (by decide) (by decide), w 13#5 (by decide) (by decide),
      w 14#5 (by decide) (by decide), w 15#5 (by decide) (by decide)]

/-- The frame slots and the 4096 bytes below them form the 4128-byte region. -/
theorem frame_merge (sp u w x : BitVec 64) :
    ((sp - 32#64) ↦₆₄ u) ∗ ((sp - 24#64) ↦₆₄ w) ∗ ((sp - 16#64) ↦₆₄ x) ∗
      memRegion (sp - 8#64) 8 ∗ memRegion (sp - 4128#64) 4096 ⊢ memRegion (sp - 4128#64) 4128 := by
  have e1 : sp - 4128#64 + BitVec.ofNat 64 4096 = sp - 32#64 := by bv_omega
  have e2 : sp - 4128#64 + BitVec.ofNat 64 (4096 + 8) = sp - 24#64 := by bv_omega
  have e3 : sp - 4128#64 + BitVec.ofNat 64 (4096 + 16) = sp - 16#64 := by bv_omega
  have m16 : ((sp - 16#64) ↦₆₄ x) ∗ memRegion (sp - 8#64) 8 ⊢ memRegion (sp - 16#64) 16 :=
    Entails.trans (sepConj_mono (AesGcm128.A.cell_region _ x) (Entails.refl _))
      (memRegion_merge _ _ 8 8 (by bv_omega) (by omega) (by omega))
  have U := AesGcm128.A.uncarve_pair (sp - 4128#64) u w 4096 16 4128 rfl (by omega)
  rw [e1, e2, e3] at U
  refine Entails.trans (Entails.of_eq (Q := ((sp - 32#64) ↦₆₄ u) ∗ ((sp - 24#64) ↦₆₄ w) ∗
    memRegion (sp - 4128#64) 4096 ∗ (((sp - 16#64) ↦₆₄ x) ∗ memRegion (sp - 8#64) 8))
    (by ac_rfl)) ?_
  exact Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
    (sepConj_mono (Entails.refl _) m16))) U

section
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)} {s0 : State}
  {ea : BitVec 64} {e : BitVec 32}

/-- `0x7c`–`0xac`: restore `x19`, `x29`, `x30`, `autiasp`, zero `x0`–`x6`, `x16`, `x17`, `ret`. -/
theorem exitS (hE : EnvOk pl ex) {H' : SepProp} {rr mm c : BitVec 32} {s : State}
    (h : At pl ex s0 ea (Sav s0 ∗ H') 0x7c rr mm c e s) :
    Reach cpu (P pl ex) s (fun sf => Returned s0 sf ∧ CallingConventionPreserved s0 sf ∧
      (sf.mem ⊨ armcapWords pl 1#32 rr mm c ∗ memRegion (s0.sp - 4128#64) 4128 ∗
        Glibc.errnoAt ea e ∗ H')) := by
  have hP := placeable hE
  obtain ⟨hrun, hpc, hsp, hx19, hx29, hkept, hvk, hal, hCL, hmem⟩ := h
  rw [← mkS_self s, hpc, hsp]
  have hal32 : (s0.sp - 32#64) &&& 0b1111#64 = 0#64 := al16_sub s0.sp 32 rfl (by decide) hal
  generalize s.regs.regs = r at hx19 hx29 hkept
  generalize s.mem = m at hCL hmem
  have hm : m ⊨ ((s0.sp - 16#64) ↦₆₄ s0.regs.regs 19#5) ∗ ((s0.sp - 32#64) ↦₆₄ s0.regs.regs 29#5) ∗
      ((s0.sp - 24#64) ↦₆₄ s0.regs.regs 30#5) ∗ (memRegion (s0.sp - 8#64) 8 ∗
      armcapWords pl 1#32 rr mm c ∗ memRegion (s0.sp - 4128#64) 4096 ∗ Glibc.errnoAt ea e ∗ H') :=
    Satisfies.of_eq hmem (by simp only [Sav]; ac_rfl)
  have r19 := sat64_read hm
  have r29 := sat64_read (Satisfies.of_eq hm (Q := ((s0.sp - 32#64) ↦₆₄ s0.regs.regs 29#5) ∗
    ((s0.sp - 16#64) ↦₆₄ s0.regs.regs 19#5) ∗ ((s0.sp - 24#64) ↦₆₄ s0.regs.regs 30#5) ∗
    (memRegion (s0.sp - 8#64) 8 ∗ armcapWords pl 1#32 rr mm c ∗ memRegion (s0.sp - 4128#64) 4096 ∗
      Glibc.errnoAt ea e ∗ H')) (by ac_rfl))
  have r30 := sat64_read (Satisfies.of_eq hm (Q := ((s0.sp - 24#64) ↦₆₄ s0.regs.regs 30#5) ∗
    ((s0.sp - 16#64) ↦₆₄ s0.regs.regs 19#5) ∗ ((s0.sp - 32#64) ↦₆₄ s0.regs.regs 29#5) ∗
    (memRegion (s0.sp - 8#64) 8 ∗ armcapWords pl 1#32 rr mm c ∗ memRegion (s0.sp - 4128#64) 4096 ∗
      Glibc.errnoAt ea e ∗ H')) (by ac_rfl))
  have e16 : s0.sp - 32#64 + 0x10#64 = s0.sp - 16#64 := by bv_omega
  have e8 : s0.sp - 32#64 + 8#64 = s0.sp - 24#64 := by bv_omega
  -- ldr x19, [sp, #16]
  refine stp hrun hP hCL 0x7c rfl rfl (by decide +kernel)
    (ins := .ldr .W64 .X64 false (.gpr 19#5) (.Offset .sp 0x10#64)) rfl ?_
  rw [ex_ldr64_sp _ (by decide) _ hal32 (by rw [e16]; exact r19.2.1), pcS _ _ 0x80 rfl, e16, r19.1]
  -- ldp x29, x30, [sp], #32
  refine stp hrun hP hCL 0x80 rfl rfl (by decide +kernel)
    (ins := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 0x20#64)) rfl ?_
  rw [ex_ldp64_post_sp _ _ (by decide) (by decide) _ hal32 r29.2.1 (by rw [e8]; exact r30.2.1),
    pcS _ _ 0x84 rfl, e8, r29.1, r30.1, show s0.sp - 32#64 + 0x20#64 = s0.sp by bv_omega]
  -- autiasp
  refine stp hrun hP hCL 0x84 rfl rfl (by decide +kernel) (ins := .hint 0x1d#7) rfl ?_
  rw [ex_hint, pcS _ _ 0x88 rfl]
  refine tail hP (Or.inr rfl) hrun hCL fun r' hr' => ?_
  refine ⟨?_, ?_⟩
  · refine (ret_of_mkS hrun ?_ rfl ?_ ?_).1
    · simp
    · intro k h1 h2
      have hk : 7 ≤ k.toNat := by omega
      have h16 : k ≠ 16#5 := by intro e; subst e; simp at h1
      have h17 : k ≠ 17#5 := by intro e; subst e; simp at h1
      rw [hr' k hk h16 h17]
      by_cases a29 : k = 29#5
      · subst a29; simp
      by_cases a19 : k = 19#5
      · subst a19; simp
      have a30 : k ≠ 30#5 := by intro e; subst e; simp at h2
      simp only [upd_apply, if_neg a30, if_neg a29, if_neg a19]
      refine hkept k ?_ ?_
      · have : k.toNat ≠ 19 := fun e => a19 (BitVec.eq_of_toNat_eq (by simpa using e))
        omega
      · have : k.toNat ≠ 29 := fun e => a29 (BitVec.eq_of_toNat_eq (by simpa using e))
        omega
    · exact hvk
  refine ⟨?_, ?_⟩
  · refine (ret_of_mkS hrun ?_ rfl ?_ ?_).2
    · simp
    · intro k h1 h2
      have hk : 7 ≤ k.toNat := by omega
      have h16 : k ≠ 16#5 := by intro e; subst e; simp at h1
      have h17 : k ≠ 17#5 := by intro e; subst e; simp at h1
      rw [hr' k hk h16 h17]
      by_cases a29 : k = 29#5
      · subst a29; simp
      by_cases a19 : k = 19#5
      · subst a19; simp
      have a30 : k ≠ 30#5 := by intro e; subst e; simp at h2
      simp only [upd_apply, if_neg a30, if_neg a29, if_neg a19]
      refine hkept k ?_ ?_
      · have : k.toNat ≠ 19 := fun e => a19 (BitVec.eq_of_toNat_eq (by simpa using e))
        omega
      · have : k.toNat ≠ 29 := fun e => a29 (BitVec.eq_of_toNat_eq (by simpa using e))
        omega
    · exact hvk
  · simp only [mkS_mem]
    have hm2 : m ⊨ (((s0.sp - 32#64) ↦₆₄ s0.regs.regs 29#5) ∗ ((s0.sp - 24#64) ↦₆₄ s0.regs.regs 30#5) ∗
        ((s0.sp - 16#64) ↦₆₄ s0.regs.regs 19#5) ∗ memRegion (s0.sp - 8#64) 8 ∗
        memRegion (s0.sp - 4128#64) 4096) ∗ (armcapWords pl 1#32 rr mm c ∗ Glibc.errnoAt ea e ∗ H') :=
      Satisfies.of_eq hm (by ac_rfl)
    exact Satisfies.of_eq (sat_sep_mono hm2 (frame_merge _ _ _ _)) (by ac_rfl)


theorem trig_none : lookup "trigger.0 [libcrypto_lib_armcap]" T.symbols = none := by decide +kernel

@[simp] theorem tz (x : BitVec 32) : (x.zeroExtend 64).truncate 32 = x := by
  apply BitVec.eq_of_toNat_eq; simp

/-- The relocations of `adrp x1, trigger` and `ldr w0, [x1, :lo12:trigger]`. -/
abbrev trR4 : RelocEntry := ⟨67588, .adrpHi21, "trigger.0 [libcrypto_lib_armcap]", 0, false⟩
abbrev trR8 : RelocEntry := ⟨67592, .ldst32Lo12, "trigger.0 [libcrypto_lib_armcap]", 0, false⟩

/-- The second contract: with `trigger ≠ 0`, `0x0`–`0x34`. -/
theorem again_ok : internalOk "OPENSSL_cpuid_setup" (fun _ pl => setupAgainSpec pl) := by
  refine internalOk_of 67584 (by decide +kernel) (by decide +kernel)
    fun cpu pl ex hE x R s0 hpc hrun hpre hal hCL => ?_
  obtain ⟨t, rr, mm, c⟩ := x
  have hP := placeable hE
  simp only [setupAgainSpec, sepConj_assoc] at hpre
  obtain ⟨ht, hw⟩ := sat_pure_sep.mp hpre
  have hw' : s0.mem ⊨ (pl.ρ "trigger.0 [libcrypto_lib_armcap]" ↦ₛ leBytes 4 t) ∗
      ((pl.ρ "OPENSSL_armv8_rsa_neonized" ↦ₛ leBytes 4 rr) ∗ (pl.ρ "OPENSSL_arm_midr" ↦ₛ leBytes 4 mm) ∗
        (pl.ρ "OPENSSL_armcap_P" ↦ₛ leBytes 4 c) ∗ roData pl ∗ R) :=
    Satisfies.of_eq hw (by simp only [armcapWords, sepConj_assoc])
  have hrd := w32_read hw'
  show Reach cpu (P pl ex) (mkS s0 s0.pc s0.regs.regs s0.sp s0.pstate s0.mem s0.vregs.regs) _
  rw [hpc]
  -- bti c
  refine stp hrun hP hCL 0 rfl rfl (by decide +kernel) (ins := .hint 0x22#7) rfl ?_
  rw [ex_hint, pcS _ _ 4 rfl]
  -- adrp x1, trigger
  have hrel4 : T.relocAt? (F0 + 4) = some trR4 := by decide +kernel
  refine Reach.mk hrun (fetch_adrp hP hCL hrel4 rfl (by decide +kernel)
    (wordAt_i slS (i := 1) rfl rfl) (by decide)) ?_
  rw [show Reg.fromZRBits ((0x90000001#32).extractLsb' 0 5) = .gpr 1#5 by decide,
    ex_adr _ _ _ _ _ _ _ _ _ _ (by decide), if_pos rfl, target_extern rfl rfl trig_none,
    BitVec.add_comm (pageOf _), BitVec.sub_add_cancel, pcS _ _ 8 rfl]
  -- ldr w0, [x1, :lo12:trigger]
  have hrel8 : T.relocAt? (F0 + 8) = some trR8 := by decide +kernel
  refine Reach.mk hrun (fetch_lo12w hP hCL hrel8 rfl (by decide +kernel)
    (wordAt_i slS (i := 2) rfl rfl) 1#2 0xb9400000#32 (by decide) (Or.inr rfl) (by decide)
    (ins := .ldr .W32 .W32 false (.gpr 0#5) (.Offset (.gpr 1#5)
      (T.target pl trR8 &&& 0xfff#64))) rfl) ?_
  rw [target_extern rfl rfl trig_none]
  rw [AesGcm128.A.ex_ldrw 0#5 1#5 (by decide) (by decide) _ (by
      simp only [upd_apply, ite_true, pageOf_add_lo]; exact hrd.1),
    pcS _ _ 0xc rfl]
  simp only [upd_apply, ite_true, pageOf_add_lo, hrd.2]
  -- cbz w0 (not taken)
  refine stp hrun hP hCL 0xc rfl rfl (by decide +kernel)
    (ins := .cbz .W32 false (.gpr 0#5) 0x2c#64) rfl ?_
  rw [AesGcm128.A.ex_cbzW false 0#5 (by decide), if_neg (by simp; exact ht), pcS _ _ 0x10 rfl]
  refine tail hP (Or.inl rfl) hrun hCL fun r' hr' => ?_
  refine done_of_mkS hrun (by simp) rfl ?_ (fun _ _ _ => rfl) ?_
  · intro k h1 h2
    have h0 : k ≠ 0#5 := by intro e; subst e; simp at h1
    have h1' : k ≠ 1#5 := by intro e; subst e; simp at h1
    have h16 : k ≠ 16#5 := by intro e; subst e; simp at h1
    have h17 : k ≠ 17#5 := by intro e; subst e; simp at h1
    rw [hr' k (by omega) h16 h17]
    simp only [upd_apply, if_neg h0, if_neg h1']
  · simp only [setupAgainSpec]
    exact hw

end

end AesGcmAllStartup.PartC

end
end

section
section
/-! # `OPENSSL_cpuid_setup`, mission D `startupOk`: the entry segment `entryS` (Part D)

From the entry with `trigger = 0`: `0x0`–`0xc` (read `trigger`, `cbz` taken), the prologue
`0x38`–`0x60` (frame record, `x0 = "OPENSSL_armcap"`, `x19` saved, `x19 = &OPENSSL_armcap_P`,
`trigger = 1`, `OPENSSL_armcap_P = 0`), `bl getenv` (`call_getenv`), then either the unset branch
(`cbz x0` to `0xb0`) or the set branch (`bl strtoul`, `str w0, [x19]`, ending at `0x7c`).
The string object `"OPENSSL_armcap"` is split out of `roData` (`roData_eq`) for the `getenv` call. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

namespace AesGcmAllStartup.PartD

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmAllProvInit AesGcmAllStartup
open AesGcmDebian (leBytes)
open AesGcm128.A (ex_strw ex_ldrw ex_cbzW carve_pair cell_region)

/-! ## The string object `"OPENSSL_armcap"` in `roData` -/

/-- The symbol of the string object. -/
abbrev strSym : String := "libcrypto_lib_armcap:.rodata.str1.8+0x0"

/-- The other read-only data objects. -/
def roRest (pl : Placement) : SepProp :=
  sepAll (((opensslDebianAesGcmAllData.take 8 ++ opensslDebianAesGcmAllData.drop 9).filter
      (·.readOnly)).map fun d => pl.ρ d.sym ↦ᵣ opensslDebianAesGcmAllLib.patchedData pl d)

theorem sepAll_cons' (p : SepProp) (l : List SepProp) (h : l ≠ []) : sepAll (p :: l) = p ∗ sepAll l := by
  cases l with
  | nil => exact absurd rfl h
  | cons y ys => rfl

theorem sepAll_ins : ∀ (l1 l2 : List SepProp) (x : SepProp), l2 ≠ [] →
    sepAll (l1 ++ x :: l2) = x ∗ sepAll (l1 ++ l2)
  | [], l2, x, h => by simpa using sepAll_cons' x l2 h
  | a :: t, l2, x, h => by
    have h1 : t ++ x :: l2 ≠ [] := by simp
    have h2 : t ++ l2 ≠ [] := by
      intro e
      simp only [List.append_eq_nil_iff] at e
      exact h e.2
    rw [List.cons_append, List.cons_append, sepAll_cons' a _ h1, sepAll_cons' a _ h2,
      sepAll_ins t l2 x h]
    ac_rfl

theorem rest_ne : (((opensslDebianAesGcmAllData.drop 9).filter (·.readOnly)).map fun d =>
    d.sym) ≠ [] := by decide +kernel

theorem data8_eq : opensslDebianAesGcmAllPlacedData8 = armcapName ++ [0#8] := by decide +kernel

theorem roData_eq (pl : Placement) :
    roData pl = (pl.ρ strSym ↦ᵣ (armcapName ++ [0#8])) ∗ roRest pl := by
  have h : opensslDebianAesGcmAllLib.data = opensslDebianAesGcmAllData := by
    unfold opensslDebianAesGcmAllLib; rfl
  have hd : opensslDebianAesGcmAllData = opensslDebianAesGcmAllData.take 8 ++
      opensslDebianAesGcmAllData[8] :: opensslDebianAesGcmAllData.drop 9 := by
    decide +kernel
  have hro : opensslDebianAesGcmAllData[8].readOnly = true := by decide +kernel
  have hne : (((opensslDebianAesGcmAllData.drop 9).filter (·.readOnly)).map fun d =>
      pl.ρ d.sym ↦ᵣ opensslDebianAesGcmAllLib.patchedData pl d) ≠ [] := by
    intro e
    apply rest_ne
    have := congrArg List.length e
    simp only [List.length_map] at this
    exact List.length_eq_zero_iff.mp (by simpa using this)
  unfold roData roRest
  rw [h]
  conv_lhs => rw [hd]
  simp only [List.filter_append, List.map_append, List.filter_cons, hro, if_true, List.map_cons]
  rw [sepAll_ins _ _ _ hne, ← data8_eq]
  rfl

theorem name_nz : 0#8 ∉ armcapName := by decide +kernel

/-! ## `getenv` returns a nonzero address when the variable is set -/

theorem lookup_ne {env : Glibc.Environ} (henv : Glibc.EnvironOk env) {n : List (BitVec 8)}
    {a : BitVec 64} {sv : List (BitVec 8)} (h : Glibc.envLookup env n = some (a, sv)) :
    a ≠ 0#64 := by
  unfold Glibc.envLookup at h
  split at h
  · cases h
  · obtain ⟨⟨e0, eb⟩, hmem, hf⟩ := List.exists_of_findSome?_eq_some h
    simp only at hf
    split at hf
    · rename_i hp
      cases hf
      obtain ⟨h1, _, h3⟩ := henv _ hmem
      simp only at h1 h3
      have hl : (n ++ [61#8]).length ≤ eb.length :=
        (List.isPrefixOf_iff_prefix.mp hp).length_le
      simp only [List.length_append, List.length_singleton] at hl
      have h0 : e0.toNat ≠ 0 := by
        intro hz; apply h1; exact BitVec.eq_of_toNat_eq (by simp [hz])
      intro hz
      have := congrArg BitVec.toNat hz
      rw [BitVec.toNat_add, BitVec.toNat_ofNat] at this
      simp only [BitVec.toNat_ofNat, Nat.zero_mod] at this
      have := e0.isLt
      rw [Nat.mod_eq_of_lt (a := n.length + 1) (by omega), Nat.mod_eq_of_lt (by omega)] at *
      omega
    · cases hf

/-! ## One-instruction lemmas -/

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_strwz (n : BitVec 5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hw : m.canWrite (r n + off) 4 = true) :
    execInstWithSvc svc (.str .W32 .xzr (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write32 (r n + off) 0#32) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw, hn,
    Memory.writeSized, AddrMode.baseReg]

end exec

/-! ## Stepping through `WS` (from Part B) -/

section step
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}

theorem stp {m : Memory} {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) (k : Nat)
    {w : BitVec 32} {ins : Instr} (hw : WS[k / 4]? = some w) (hk : k % 4 = 0)
    (hr : T.relocAt? (F0 + k) = none) (hd : decode w = some ins)
    (h : Reach cpu (P pl ex) (execInstWithSvc (evalSvc (P pl ex).svc) ins
      (mkS s0 (pl.base + BitVec.ofNat 64 (F0 + k)) r sp ps m v)) Q)
    (hg : Gate cpu ins := by
      exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 (F0 + k)) r sp ps m v) Q :=
  stepI hrun hP hCL slS (by decide) (by decide) hw (by simp only [F0]; omega) hr hd h hg

theorem stpC {m : Memory} {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) (k : Nat)
    {w : BitVec 32} {ins : Instr} (hw : WS[k / 4]? = some w) (hk : k % 4 = 0)
    (hr : T.relocAt? (F0 + k) = none) (hd : decode w = some ins)
    (h : (P pl ex).CodeLoaded (execInstWithSvc (evalSvc (P pl ex).svc) ins
        (mkS s0 (pl.base + BitVec.ofNat 64 (F0 + k)) r sp ps m v)).mem →
      Reach cpu (P pl ex) (execInstWithSvc (evalSvc (P pl ex).svc) ins
      (mkS s0 (pl.base + BitVec.ofNat 64 (F0 + k)) r sp ps m v)) Q)
    (hg : Gate cpu ins := by
      exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 (F0 + k)) r sp ps m v) Q :=
  stepCI hrun hP hCL slS (by decide) (by decide) hw (by simp only [F0]; omega) hr hd h hg

theorem pcS (b : BitVec 64) (k k' : Nat) (h : k + 4 = k') :
    b + BitVec.ofNat 64 (F0 + k) + 4#64 = b + BitVec.ofNat 64 (F0 + k') := by
  rw [← h, BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem pcJ (b : BitVec 64) (k k' : Nat) (o : BitVec 64)
    (h : BitVec.ofNat 64 (F0 + k) + o = BitVec.ofNat 64 (F0 + k')) :
    b + BitVec.ofNat 64 (F0 + k) + o = b + BitVec.ofNat 64 (F0 + k') := by
  rw [BitVec.add_assoc, h]

/-- A GOT load of the data object `sym` (not a symbol of the block) at function offset `k`. -/
theorem got_data (hE : EnvOk pl ex) {k : Nat} {sym : String} {n : BitVec 5} {w1 w2 : BitVec 32}
    (hc : gotChk (F0 + k) sym = true) (hgr : gotRel (F0 + k) = true)
    (hx : lookup sym T.symbols = none)
    (hw1 : WS[k / 4]? = some w1) (hw2 : WS[k / 4 + 1]? = some w2) (hk : k % 4 = 0)
    (hgw : gotWords w1 w2 = true)
    (hrd : w1.extractLsb' 0 5 = n)
    {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
    (hCL : (P pl ex).CodeLoaded m)
    (h : Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 (F0 + (k + 8)))
      (upd r n (pl.ρ sym)) sp ps m v) Q) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 (F0 + k)) r sp ps m v) Q := by
  have hg : T.gotPairAt (F0 + k) = true := by
    have e : F0 + k = 67584 + 4 * (k / 4) := by simp only [F0]; omega
    rw [e] at hgr ⊢
    exact gp_sl slS hw1 hw2 hgr hgw
  unfold gotChk at hc
  split at hc
  · rename_i r1 r2 h1 h2
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨kk, es⟩, ea⟩ := hc
    have hd : AesGcmDebianAll.gotDirect pl (F0 + k) = true := by
      have := gotRelaxed hE r1 (reloc_mem h1) kk
      rwa [reloc_off h1] at this
    refine got_direct (placeable hE) h1 h2 hg hd (wordAt_i slS hw1 (by simp only [F0]; omega))
      (wordAt_i slS hw2 (off := F0 + k + 4) (by simp only [F0]; omega)) hrd hrun hCL ?_
    rw [target_extern es ea hx, show F0 + k + 8 = F0 + (k + 8) by omega]
    exact h
  · cases hc

/-! ## The relocated instructions of the prologue -/

/-- The symbol of `trigger`. -/
abbrev trig : String := "trigger.0 [libcrypto_lib_armcap]"

theorem trig_none : lookup trig T.symbols = none := by decide +kernel
theorem str_none : lookup strSym T.symbols = none := by decide +kernel
theorem cap_none : lookup "OPENSSL_armcap_P" T.symbols = none := by decide +kernel

variable {m : Memory}

/-- `0x4`: `adrp x1, trigger`. -/
theorem f04 (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 (F0 + 4)) =
      some (.adr true (.gpr 1#5) (pageOf (pl.ρ trig) - pageOf (pl.base + BitVec.ofNat 64 (F0 + 4)))) := by
  rw [fetch_adrp hP hCL (off := F0 + 4) (r := { off := 67588, kind := .adrpHi21, sym := trig })
    (by decide +kernel) rfl (by decide +kernel) (wordAt_i slS (i := 1) (w := 0x90000001#32) rfl rfl)
    (by decide), target_extern rfl rfl trig_none]
  rfl

/-- `0x8`: `ldr w0, [x1, :lo12:trigger]`. -/
theorem f08 (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 (F0 + 8)) =
      some (.ldr .W32 .W32 false (.gpr 0#5) (.Offset (.gpr 1#5) (pl.ρ trig &&& 0xfff#64))) :=
  fetch_lo12w hP hCL (off := F0 + 8) (r := { off := 67592, kind := .ldst32Lo12, sym := trig })
    (by decide +kernel) rfl (by decide +kernel) (wordAt_i slS (i := 2) (w := 0xb9400020#32) rfl rfl)
    1#2 0xb9400000#32 (by decide) (Or.inr rfl) (by decide)
    (by rw [target_extern rfl rfl trig_none]; rfl)

/-- `0x44`: `adrp x0, .rodata.str1.8`. -/
theorem f44 (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 (F0 + 0x44)) =
      some (.adr true (.gpr 0#5) (pageOf (pl.ρ strSym) -
        pageOf (pl.base + BitVec.ofNat 64 (F0 + 0x44)))) := by
  rw [fetch_adrp hP hCL (off := F0 + 0x44) (r := { off := 67652, kind := .adrpHi21, sym := strSym })
    (by decide +kernel) rfl (by decide +kernel) (wordAt_i slS (i := 17) (w := 0x90000000#32) rfl rfl)
    (by decide), target_extern rfl rfl str_none]
  rfl

/-- `0x4c`: `add x0, x0, :lo12:.rodata.str1.8`. -/
theorem f4c (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 (F0 + 0x4c)) =
      some (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 0#5) ((pl.ρ strSym).extractLsb' 0 12) false) := by
  rw [fetch_addlo hP hCL (off := F0 + 0x4c) (r := { off := 67660, kind := .addLo12, sym := strSym })
    (by decide +kernel) rfl (by decide +kernel) (wordAt_i slS (i := 19) (w := 0x91000000#32) rfl rfl)
    (by decide), target_extern rfl rfl str_none]
  rfl

/-- `0x5c`: `str w2, [x1, :lo12:trigger]`. -/
theorem f5c (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 (F0 + 0x5c)) =
      some (.str .W32 (.gpr 2#5) (.Offset (.gpr 1#5) (pl.ρ trig &&& 0xfff#64))) :=
  fetch_lo12w hP hCL (off := F0 + 0x5c) (r := { off := 67676, kind := .ldst32Lo12, sym := trig })
    (by decide +kernel) rfl (by decide +kernel) (wordAt_i slS (i := 23) (w := 0xb9000022#32) rfl rfl)
    0#2 0xb9000000#32 (by decide) (Or.inl rfl) (by decide)
    (by rw [target_extern rfl rfl trig_none]; rfl)

end step

/-! ## The four words -/

section words
variable {pl : Placement}

theorem trig_rd {M : Memory} {t r mm c : BitVec 32} {R : SepProp}
    (h : M ⊨ armcapWords pl t r mm c ∗ R) :
    M.canRead (pl.ρ trig) 4 = true ∧ M.read32 (pl.ρ trig) = t :=
  w32_read (Satisfies.of_eq h (by simp only [armcapWords, sepConj_assoc]) :
    M ⊨ (pl.ρ trig ↦ₛ leBytes 4 t) ∗ ((pl.ρ "OPENSSL_armv8_rsa_neonized" ↦ₛ leBytes 4 r) ∗
      (pl.ρ "OPENSSL_arm_midr" ↦ₛ leBytes 4 mm) ∗ (pl.ρ "OPENSSL_armcap_P" ↦ₛ leBytes 4 c) ∗ R))

theorem trig_wr {M : Memory} {t r mm c : BitVec 32} {R : SepProp}
    (h : M ⊨ armcapWords pl t r mm c ∗ R) (t' : BitVec 32) :
    M.canWrite (pl.ρ trig) 4 = true ∧
      M.write32 (pl.ρ trig) t' ⊨ armcapWords pl t' r mm c ∗ R := by
  have := w32_write (Satisfies.of_eq h (by simp only [armcapWords, sepConj_assoc]) :
    M ⊨ (pl.ρ trig ↦ₛ leBytes 4 t) ∗ ((pl.ρ "OPENSSL_armv8_rsa_neonized" ↦ₛ leBytes 4 r) ∗
      (pl.ρ "OPENSSL_arm_midr" ↦ₛ leBytes 4 mm) ∗ (pl.ρ "OPENSSL_armcap_P" ↦ₛ leBytes 4 c) ∗ R)) t'
  exact ⟨this.1, Satisfies.of_eq this.2 (by simp only [armcapWords, sepConj_assoc])⟩

theorem cap_wr {M : Memory} {t r mm c : BitVec 32} {R : SepProp}
    (h : M ⊨ armcapWords pl t r mm c ∗ R) (c' : BitVec 32) :
    M.canWrite (pl.ρ "OPENSSL_armcap_P") 4 = true ∧
      M.write32 (pl.ρ "OPENSSL_armcap_P") c' ⊨ armcapWords pl t r mm c' ∗ R := by
  have := w32_write (Satisfies.of_eq h (by simp only [armcapWords, trig]; ac_rfl) :
    M ⊨ (pl.ρ "OPENSSL_armcap_P" ↦ₛ leBytes 4 c) ∗ ((pl.ρ trig ↦ₛ leBytes 4 t) ∗
      (pl.ρ "OPENSSL_armv8_rsa_neonized" ↦ₛ leBytes 4 r) ∗ (pl.ρ "OPENSSL_arm_midr" ↦ₛ leBytes 4 mm) ∗ R)) c'
  exact ⟨this.1, Satisfies.of_eq this.2 (by simp only [armcapWords, trig]; ac_rfl)⟩

end words

/-! ## The prologue: `0x0`–`0x60` -/

section
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)} {s0 : State}
  {ea : BitVec 64} {e : BitVec 32}

theorem pro (hE : EnvOk pl ex) {G : SepProp}
    (hrun : s0.status = .Running) (hpc : s0.pc = pl.base + BitVec.ofNat 64 F0)
    (hal : (s0.sp &&& 0b1111#64) = 0#64) (hCL : (P pl ex).CodeLoaded s0.mem)
    (hm : s0.mem ⊨ armcapWords pl 0#32 0#32 0#32 0#32 ∗ Glibc.errnoAt ea e ∗
      memRegion (s0.sp - 4128#64) 4128 ∗ G) {Q : State → Prop}
    (hcont : ∀ s, At pl ex s0 ea (Sav s0 ∗ G) 0x64 0#32 0#32 0#32 e s →
      s.regs.regs 0#5 = pl.ρ strSym → Reach cpu (P pl ex) s Q) :
    Reach cpu (P pl ex) s0 Q := by
  have hP := placeable hE
  have htr := trig_rd hm
  -- the frame
  have hm0 : s0.mem ⊨ memRegion (s0.sp - 4128#64) 4128 ∗
      (armcapWords pl 0#32 0#32 0#32 0#32 ∗ Glibc.errnoAt ea e ∗ G) :=
    Satisfies.of_eq hm (by ac_rfl)
  have hm1 := sat_sep_mono hm0 (memRegion_split (s0.sp - 4128#64) 4096 32 (by omega))
  have eT : s0.sp - 4128#64 + BitVec.ofNat 64 4096 = s0.sp - 32#64 := by bv_omega
  rw [eT, sepConj_assoc] at hm1
  generalize hF : memRegion (s0.sp - 4128#64) 4096 ∗
      (armcapWords pl 0#32 0#32 0#32 0#32 ∗ Glibc.errnoAt ea e ∗ G) = F
  have hm2 : s0.mem ⊨ memRegion (s0.sp - 32#64) 32 ∗ F :=
    Satisfies.of_eq hm1 (by rw [← hF]; ac_rfl)
  obtain ⟨u1, w1, h1⟩ := carve_pair hm2 16 0 rfl (by omega)
  rw [memRegion_zero, emp_sepConj] at h1
  obtain ⟨u0, w0, h2⟩ := carve_pair (a := s0.sp - 32#64) (n := 16)
    (F := ((s0.sp - 32#64 + BitVec.ofNat 64 16) ↦₆₄ u1) ∗
      ((s0.sp - 32#64 + BitVec.ofNat 64 (16 + 8)) ↦₆₄ w1) ∗ F)
    (Satisfies.of_eq h1 (by ac_rfl)) 0 0 rfl (by omega)
  rw [memRegion_zero, emp_sepConj, memRegion_zero, emp_sepConj] at h2
  have a0 : s0.sp - 32#64 + BitVec.ofNat 64 0 = s0.sp - 32#64 := by bv_omega
  have a8 : s0.sp - 32#64 + BitVec.ofNat 64 (0 + 8) = s0.sp - 24#64 := by bv_omega
  have a16 : s0.sp - 32#64 + BitVec.ofNat 64 16 = s0.sp - 16#64 := by bv_omega
  have a24 : s0.sp - 32#64 + BitVec.ofNat 64 (16 + 8) = s0.sp - 8#64 := by bv_omega
  rw [a0, a8, a16, a24] at h2
  have h3 := sat_sep_mono (Satisfies.of_eq h2 (Q := ((s0.sp - 8#64) ↦₆₄ w1) ∗
    (((s0.sp - 32#64) ↦₆₄ u0) ∗ ((s0.sp - 24#64) ↦₆₄ w0) ∗ ((s0.sp - 16#64) ↦₆₄ u1) ∗ F))
    (by ac_rfl)) (cell_region _ w1)
  have hal' : (s0.sp - 32#64) &&& 0b1111#64 = 0#64 := al16_sub s0.sp 32 rfl (by decide) hal
  rw [← mkS_self s0, hpc]
  show Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 (F0 + 0)) _ _ _ _ _) Q
  -- 0x0 bti c
  refine stp hrun hP hCL 0 (w := 0xd503245f#32) rfl rfl (by decide +kernel) (ins := .hint 0x22#7) rfl ?_
  rw [ex_hint, pcS _ 0 4 rfl]
  -- 0x4 adrp x1, trigger
  refine Reach.mk hrun (f04 hP hCL) ?_
  rw [ex_adr _ _ _ _ _ _ _ _ true 1#5 (by decide), if_pos rfl, add_sub_self', pcS _ 4 8 rfl]
  -- 0x8 ldr w0, [x1, :lo12:trigger]
  refine Reach.mk hrun (f08 hP hCL) ?_
  rw [AesGcm128.A.ex_ldrw 0#5 1#5 (by decide) (by decide) _
    (by rw [upd_same, pageOf_add_lo]; exact htr.1), pcS _ 8 12 rfl, upd_same, pageOf_add_lo, htr.2]
  -- 0xc cbz w0, 0x38
  refine stp hrun hP hCL 12 (w := 0x34000160#32) rfl rfl (by decide +kernel)
    (ins := .cbz .W32 false (.gpr 0#5) 0x2c#64) rfl ?_
  rw [ex_cbzW false 0#5 (by decide), upd_same, if_pos (by decide), pcJ _ 12 0x38 _ (by decide)]
  -- 0x38 paciasp
  refine stp hrun hP hCL 0x38 (w := 0xd503233f#32) rfl rfl (by decide +kernel) (ins := .hint 0x19#7) rfl ?_
  rw [ex_hint, pcS _ 0x38 0x3c rfl]
  -- 0x3c stp x29, x30, [sp, #-32]!
  obtain ⟨cw0, cw1, hm4⟩ := two_write (show s0.mem ⊨ ((s0.sp - 32#64) ↦₆₄ u0) ∗
      ((s0.sp - 24#64) ↦₆₄ w0) ∗ (((s0.sp - 16#64) ↦₆₄ u1) ∗ memRegion (s0.sp - 8#64) 8 ∗ F)
      from Satisfies.of_eq h3 (by ac_rfl)) (s0.regs.regs 29#5) (s0.regs.regs 30#5)
  have aneg : s0.sp + 0xffffffffffffffe0#64 = s0.sp - 32#64 := by bv_omega
  have a8' : s0.sp - 32#64 + 8#64 = s0.sp - 24#64 := by bv_omega
  refine stpC hrun hP hCL 0x3c (w := 0xa9be7bfd#32) rfl rfl (by decide +kernel)
    (ins := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp 0xffffffffffffffe0#64)) rfl ?_
  rw [ex_stp64_pre_sp 29#5 30#5 (by decide) (by decide) _ hal (by rw [aneg]; exact cw0)
    (by rw [aneg, a8']; exact cw1), pcS _ 0x3c 0x40 rfl, aneg, a8']
  simp only [upd_apply, BitVec.reduceEq, if_false]
  intro hCL1
  rw [mkS_mem] at hCL1
  generalize (s0.mem.write64 (s0.sp - 32#64) (s0.regs.regs 29#5)).write64 (s0.sp - 24#64)
    (s0.regs.regs 30#5) = m1 at hm4 hCL1 ⊢
  -- 0x40 mov w2, #1
  refine stp hrun hP hCL1 0x40 (w := 0x52800022#32) rfl rfl (by decide +kernel)
    (ins := .moveWide .W32 .MOVZ (.gpr 2#5) 0x0001#16 0) rfl ?_
  rw [ex_movz32 _ (by decide), pcS _ 0x40 0x44 rfl]
  -- 0x44 adrp x0, .rodata.str1.8
  refine Reach.mk hrun (f44 hP hCL1) ?_
  rw [ex_adr _ _ _ _ _ _ _ _ true 0#5 (by decide), if_pos rfl, add_sub_self', pcS _ 0x44 0x48 rfl]
  -- 0x48 mov x29, sp
  refine stp hrun hP hCL1 0x48 (w := 0x910003fd#32) rfl rfl (by decide +kernel)
    (ins := .addSubImm .W64 .ADD (.gpr 29#5) .sp 0x000#12 false) rfl ?_
  rw [ex_add_gpr_sp _ (by decide), pcS _ 0x48 0x4c rfl]
  -- 0x4c add x0, x0, :lo12:.rodata.str1.8
  refine Reach.mk hrun (f4c hP hCL1) ?_
  rw [ex_add_imm 0#5 0#5 (by decide) (by decide), pcS _ 0x4c 0x50 rfl]
  simp only [upd_apply, BitVec.reduceEq, if_false, if_true]
  rw [page_add_lo]
  -- 0x50 str x19, [sp, #16]
  have hm5 : m1 ⊨ ((s0.sp - 16#64) ↦₆₄ u1) ∗ (((s0.sp - 32#64) ↦₆₄ s0.regs.regs 29#5) ∗
      ((s0.sp - 24#64) ↦₆₄ s0.regs.regs 30#5) ∗ memRegion (s0.sp - 8#64) 8 ∗ F) :=
    Satisfies.of_eq hm4 (by ac_rfl)
  have a16' : s0.sp - 32#64 + 16#64 = s0.sp - 16#64 := by bv_omega
  refine stpC hrun hP hCL1 0x50 (w := 0xf9000bf3#32) rfl rfl (by decide +kernel)
    (ins := .str .X64 (.gpr 19#5) (.Offset .sp 0x10#64)) rfl ?_
  rw [ex_str64_sp 19#5 (by decide) _ hal' (by rw [a16']; exact (sat64_read hm5).2.2),
    pcS _ 0x50 0x54 rfl, a16']
  simp only [upd_apply, BitVec.reduceEq, if_false]
  intro hCL2
  rw [mkS_mem] at hCL2
  have hm6 := sat64_write hm5 (s0.regs.regs 19#5)
  generalize m1.write64 (s0.sp - 16#64) (s0.regs.regs 19#5) = m2 at hm6 hCL2 ⊢
  -- 0x54 adrp x19, :got:OPENSSL_armcap_P; 0x58 ldr x19, [x19, :got_lo12:]
  refine got_data hE (k := 0x54) (sym := "OPENSSL_armcap_P") (n := 19#5) (w1 := 0x90000013#32)
    (w2 := 0xf9400273#32) (by decide +kernel) (by decide +kernel) cap_none rfl rfl rfl
    (by decide +kernel) (by decide) hrun hCL2 ?_
  -- 0x5c str w2, [x1, :lo12:trigger]
  subst hF
  have ht := trig_wr (Satisfies.of_eq hm6 (Q := armcapWords pl 0#32 0#32 0#32 0#32 ∗
    (((s0.sp - 16#64) ↦₆₄ s0.regs.regs 19#5) ∗ ((s0.sp - 32#64) ↦₆₄ s0.regs.regs 29#5) ∗
      ((s0.sp - 24#64) ↦₆₄ s0.regs.regs 30#5) ∗ memRegion (s0.sp - 8#64) 8 ∗
      memRegion (s0.sp - 4128#64) 4096 ∗ Glibc.errnoAt ea e ∗ G)) (by ac_rfl)) 1#32
  refine Reach.mkC hrun hCL2 (f5c hP hCL2) ?_
  rw [ex_strw 2#5 1#5 (by decide) (by decide) _
    (by simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte]; rw [pageOf_add_lo]; exact ht.1),
    pcS _ 0x5c 0x60 rfl]
  simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte, pageOf_add_lo]
  have e1 : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (1#16 : BitVec 16)))) = 1#32 := by decide
  rw [e1]
  intro hCL3
  rw [mkS_mem] at hCL3
  have hm7 := ht.2
  generalize m2.write32 (pl.ρ trig) 1#32 = m3 at hm7 hCL3 ⊢
  -- 0x60 str wzr, [x19]
  have hc := cap_wr hm7 0#32
  refine stpC hrun hP hCL3 0x60 (w := 0xb900027f#32) rfl rfl (by decide +kernel)
    (ins := .str .W32 .xzr (.Offset (.gpr 19#5) 0#64)) rfl ?_
  rw [ex_strwz 19#5 (by decide) _
    (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, BitVec.add_zero]; exact hc.1),
    pcS _ 0x60 0x64 rfl]
  simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, BitVec.add_zero]
  intro hCL4
  rw [mkS_mem] at hCL4
  have ne : ∀ j i : BitVec 5, (i.toNat < 20 ∨ 29 ≤ i.toNat) → 20 ≤ j.toNat → j.toNat < 29 → j ≠ i :=
    fun j i hi h1 h2 e => by subst e; omega
  refine hcont _ ⟨hrun, rfl, rfl, ?_, ?_, ?_, fun _ _ _ => rfl, hal, hCL4, ?_⟩ ?_
  · simp [mkS, upd_apply]
  · simp [mkS, upd_apply]
  · intro j h1 h2
    simp [mkS, upd_apply, ne j 0#5 (by decide) h1 h2, ne j 1#5 (by decide) h1 h2,
      ne j 2#5 (by decide) h1 h2, ne j 19#5 (by decide) h1 h2, ne j 29#5 (by decide) h1 h2]
  · exact Satisfies.of_eq hc.2 (by simp only [Sav]; ac_rfl)
  · simp [mkS, upd_apply]


theorem getenv_mem : "getenv" ∈ opensslDebianAesGcmAllText.externs := by rw [text_externs]; decide
theorem getenv_none : lookup "getenv" T.symbols = none := by decide +kernel
theorem strtoul_mem : "strtoul" ∈ opensslDebianAesGcmAllText.externs := by rw [text_externs]; decide
theorem strtoul_none : lookup "strtoul" T.symbols = none := by decide +kernel

/-- Move an `At` state to offset `k'` with registers `r'` (agreeing from `x7` up) and memory `M`
(from Part B). -/
theorem At.to {H : SepProp} {k k' : Nat} {rr mm c rr' c' : BitVec 32} {s : State}
    (h : At pl ex s0 ea H k rr mm c e s) {r' : BitVec 5 → BitVec 64} {ps' : PState} {M : Memory}
    (hr : ∀ j : BitVec 5, 7 ≤ j.toNat → r' j = s.regs.regs j)
    (hcode : (P pl ex).CodeLoaded M)
    (hmem : M ⊨ armcapWords pl 1#32 rr' mm c' ∗ memRegion (s0.sp - 4128#64) 4096 ∗
      Glibc.errnoAt ea e ∗ H) :
    At pl ex s0 ea H k' rr' mm c' e
      (mkS s (pl.base + BitVec.ofNat 64 (F0 + k')) r' s.sp ps' M s.vregs.regs) := by
  obtain ⟨run, _, sp, x19, x29, kept, vk, al, _, _⟩ := h
  refine ⟨run, rfl, sp, ?_, ?_, ?_, vk, al, hcode, hmem⟩
  · show r' 19#5 = _; rw [hr _ (by decide)]; exact x19
  · show r' 29#5 = _; rw [hr _ (by decide)]; exact x29
  · intro j h1 h2; show r' j = _; rw [hr _ (by omega)]; exact kept j h1 h2

/-- `0x64`: `bl getenv` with `x0 = "OPENSSL_armcap"`; returns at `0x68` with `x0` the address of
the value (or `0`). -/
theorem call_getenv (hE : EnvOk pl ex) {env : Glibc.Environ}
    (hG : HookSat ex "getenv" (Glibc.getenvSpec env)) {R : SepProp} {rr mm c : BitVec 32}
    {s : State}
    (h : At pl ex s0 ea (Sav s0 ∗ Glibc.envValue env armcapName ∗ roData pl ∗ R) 0x64 rr mm c e s)
    (h0 : s.regs.regs 0#5 = pl.ρ strSym) {Q : State → Prop}
    (hcont : ∀ s', At pl ex s0 ea (Sav s0 ∗ Glibc.envValue env armcapName ∗ roData pl ∗ R) 0x68
        rr mm c e s' →
      s'.regs.regs 0#5 = ((Glibc.envLookup env armcapName).map Prod.fst).getD 0 →
      Reach cpu (P pl ex) s' Q) :
    Reach cpu (P pl ex) s Q := by
  have hP := placeable hE
  rw [← mkS_self s, h.pc]
  have hc : blChk (F0 + 0x64) "getenv" = true := by decide +kernel
  unfold blChk at hc
  split at hc
  · rename_i r1 h1
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hc
    obtain ⟨⟨⟨k1, es⟩, ea1⟩, hb⟩ := hc
    have f := fetch_bl hP h.code h1 k1 hb
      (wordAt_i slS (i := 25) (w := 0x94000000#32) rfl (by simp only [F0]))
    refine Reach.mk h.run f ?_
    rw [ex_bl, target_extern es ea1 getenv_none, BitVec.add_comm, BitVec.sub_add_cancel]
    have hal : s.sp &&& 0b1111#64 = 0#64 := by
      rw [h.sp]; exact al16_sub s0.sp 32 rfl (by decide) h.al
    have estk : s.sp - BitVec.ofNat 64 4096 = s0.sp - 4128#64 := by rw [h.sp]; bv_omega
    have hmem := h.mem
    rw [roData_eq pl] at hmem
    refine hook_entry hE getenv_mem (Glibc.getenvSpec env) (pl.ρ strSym, armcapName) hG
      (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) rfl
      (armcapWords pl 1#32 rr mm c ∗ Glibc.errnoAt ea e ∗ Sav s0 ∗ roRest pl ∗ R)
      h.run hal h.code ?_ ?_
    · simp only [Glibc.getenvSpec, VerifiedLibraries.Musl.cExtern, Glibc.cStringRO, sepConj_assoc]
      rw [sat_pure_sep]
      refine ⟨?_, ?_⟩
      · simp [State.readReg64, mkS, RegFile.read, h0]
      · rw [sat_pure_sep]
        refine ⟨name_nz, ?_⟩
        simp only [VerifiedLibraries.Musl.externStack, ProofLib.stackAt, mkS_sp, estk]
        exact Satisfies.of_eq hmem (by ac_rfl)
    intro sf ret hp
    simp only [Glibc.getenvSpec, VerifiedLibraries.Musl.cExtern, Glibc.cStringRO,
      VerifiedLibraries.Musl.externStack, ProofLib.stackAt, mkS_sp, estk, sepConj_assoc] at hp
    rw [sat_pure_sep] at hp
    obtain ⟨hx0, hp⟩ := hp
    rw [sat_pure_sep] at hp
    obtain ⟨_, hp⟩ := hp
    have kk : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 29 → sf.regs.regs j = s.regs.regs j := by
      intro j h1 h2
      rw [ret.kept j h1 (by omega)]
      have : j ≠ 30#5 := by intro e; subst e; simp at h2
      simp [upd_apply, this]
    refine hcont sf ⟨ret.running, ?_, ?_, ?_, ?_, ?_, ?_, h.al, ret.code, ?_⟩ ?_
    · rw [ret.pc, upd_same, pc4, Nat.add_assoc]
    · rw [ret.sp, h.sp]
    · rw [kk 19#5 (by decide) (by decide)]; exact h.x19
    · rw [ret.kept 29#5 (by decide) (by decide)]
      simp only [upd_apply, show (29#5 : BitVec 5) ≠ 30#5 by decide, if_false]; exact h.x29
    · intro j h1 h2; rw [kk j (by omega) h2]; exact h.kept j h1 h2
    · intro j h1 h2; rw [ret.vkept j h1 h2]; exact h.vk j h1 h2
    · rw [roData_eq pl]
      exact Satisfies.of_eq hp (by ac_rfl)
    · simpa [State.readReg64, Reg.x0, RegFile.read] using hx0
  · cases hc

/-- `0x68`, variable unset (`x0 = 0`): `cbz x0` to `0xb0`. -/
theorem unsetB (hE : EnvOk pl ex) {H : SepProp} {rr mm c : BitVec 32} {s : State}
    (h : At pl ex s0 ea H 0x68 rr mm c e s) (h0 : s.regs.regs 0#5 = 0#64) :
    Reach cpu (P pl ex) s (At pl ex s0 ea H 0xb0 rr mm c e) := by
  have hP := placeable hE
  have h' := h
  rw [← mkS_self s, h.pc]
  refine stp h.run hP h.code 0x68 (w := 0xb4000240#32) rfl rfl (by decide +kernel)
    (ins := .cbz .W64 false (.gpr 0#5) 0x48#64) rfl ?_
  rw [ex_cbz _ (by decide), if_pos h0, pcJ _ 0x68 0xb0 _ (by decide)]
  exact Reach.done (At.to h' (fun _ _ => rfl) h'.code h'.mem)


theorem endCell0 (w : BitVec 64) : Glibc.endCell 0#64 w = emp := if_pos rfl

/-- `0x68`–`0x78`, variable set (`x0 = a ≠ 0`): `cbz x0` not taken, `mov w2, #0; mov x1, #0;
bl strtoul; str w0, [x19]`, ending at `0x7c`. -/
theorem setB (hE : EnvOk pl ex) {isSpace : BitVec 8 → Bool}
    (hS : HookSat ex "strtoul" (Glibc.strtoulSpec isSpace ea)) {env : Glibc.Environ} {R : SepProp}
    {a : BitVec 64} {sv : List (BitVec 8)} (hl : Glibc.envLookup env armcapName = some (a, sv))
    (ha : a ≠ 0#64) {rr mm c : BitVec 32} {s : State}
    (h : At pl ex s0 ea (Sav s0 ∗ Glibc.envValue env armcapName ∗ roData pl ∗ R) 0x68 rr mm c e s)
    (h0 : s.regs.regs 0#5 = a) :
    Reach cpu (P pl ex) s (At pl ex s0 ea (Sav s0 ∗ Glibc.envValue env armcapName ∗ roData pl ∗ R)
      0x7c rr mm ((Glibc.strtoulRun isSpace sv 0#32).value.truncate 32)
      ((Glibc.strtoulRun isSpace sv 0#32).errno.getD e)) := by
  have hP := placeable hE
  have ev : Glibc.envValue env armcapName = Glibc.cStringRO a sv := by
    simp only [Glibc.envValue, hl]
  rw [← mkS_self s, h.pc]
  -- 0x68 cbz x0, 0xb0 (not taken)
  refine stp h.run hP h.code 0x68 (w := 0xb4000240#32) rfl rfl (by decide +kernel)
    (ins := .cbz .W64 false (.gpr 0#5) 0x48#64) rfl ?_
  rw [ex_cbz _ (by decide), if_neg (by rw [h0]; exact ha), pcS _ 0x68 0x6c rfl]
  -- 0x6c mov w2, #0
  refine stp h.run hP h.code 0x6c (w := 0x52800002#32) rfl rfl (by decide +kernel)
    (ins := .moveWide .W32 .MOVZ (.gpr 2#5) 0x0000#16 0) rfl ?_
  rw [ex_movz32 _ (by decide), pcS _ 0x6c 0x70 rfl]
  -- 0x70 mov x1, #0
  refine stp h.run hP h.code 0x70 (w := 0xd2800001#32) rfl rfl (by decide +kernel)
    (ins := .moveWide .W64 .MOVZ (.gpr 1#5) 0x0000#16 0) rfl ?_
  rw [ex_movz64 _ (by decide), pcS _ 0x70 0x74 rfl]
  -- 0x74 bl strtoul
  have hc : blChk (F0 + 0x74) "strtoul" = true := by decide +kernel
  unfold blChk at hc
  split at hc
  · rename_i r1 h1
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hc
    obtain ⟨⟨⟨k1, es⟩, ea1⟩, hb⟩ := hc
    have f := fetch_bl hP h.code h1 k1 hb
      (wordAt_i slS (i := 29) (w := 0x94000000#32) rfl (by simp only [F0]))
    refine Reach.mk h.run f ?_
    rw [ex_bl, target_extern es ea1 strtoul_none, BitVec.add_comm, BitVec.sub_add_cancel]
    have hal : s.sp &&& 0b1111#64 = 0#64 := by
      rw [h.sp]; exact al16_sub s0.sp 32 rfl (by decide) h.al
    have estk : s.sp - BitVec.ofNat 64 4096 = s0.sp - 4128#64 := by rw [h.sp]; bv_omega
    have hmem := h.mem
    rw [ev] at hmem
    refine hook_entry hE strtoul_mem (Glibc.strtoulSpec isSpace ea) (a, sv, 0#64, 0#64, 0#32, e) hS
      (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) rfl
      (armcapWords pl 1#32 rr mm c ∗ Sav s0 ∗ roData pl ∗ R) h.run hal h.code ?_ ?_
    · simp only [Glibc.strtoulSpec, VerifiedLibraries.Musl.cExtern, endCell0,
        emp_sepConj, sepConj_assoc]
      rw [sat_pure_sep]
      refine ⟨?_, ?_⟩
      · simp (config := { decide := true }) [State.readReg64, State.readReg32, Reg.x0, Reg.x1,
          Reg.x2, mkS, RegFile.read, upd_apply, h0]
      · simp only [VerifiedLibraries.Musl.externStack, ProofLib.stackAt, mkS_sp, estk]
        exact Satisfies.of_eq hmem (by ac_rfl)
    intro sf ret hp
    simp only [Glibc.strtoulSpec, VerifiedLibraries.Musl.cExtern, endCell0,
      emp_sepConj, VerifiedLibraries.Musl.externStack, ProofLib.stackAt, mkS_sp, estk,
      sepConj_assoc] at hp
    rw [sat_pure_sep] at hp
    obtain ⟨hx0, hp⟩ := hp
    have hx : sf.regs.regs 0#5 = (Glibc.strtoulRun isSpace sv 0#32).value := by
      simpa [State.readReg64, Reg.x0, RegFile.read] using hx0
    have kk : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → sf.regs.regs j = s.regs.regs j := by
      intro j h1 h2
      rw [ret.kept j h1 (by omega)]
      have n30 : j ≠ 30#5 := by intro e; subst e; simp at h2
      have n1 : j ≠ 1#5 := by intro e; subst e; simp at h1
      have n2 : j ≠ 2#5 := by intro e; subst e; simp at h1
      simp [upd_apply, n30, n1, n2]
    have x19 : sf.regs.regs 19#5 = pl.ρ "OPENSSL_armcap_P" := by
      rw [kk 19#5 (by decide) (by decide)]; exact h.x19
    have hm2 : sf.mem ⊨ armcapWords pl 1#32 rr mm c ∗ (memRegion (s0.sp - 4128#64) 4096 ∗
        Glibc.errnoAt ea ((Glibc.strtoulRun isSpace sv 0#32).errno.getD e) ∗
        (Sav s0 ∗ Glibc.envValue env armcapName ∗ roData pl ∗ R)) := by
      rw [ev]; exact Satisfies.of_eq hp (by ac_rfl)
    have hcw := cap_wr hm2 ((Glibc.strtoulRun isSpace sv 0#32).value.truncate 32)
    rw [← mkS_self sf, ret.pc, upd_same, pcS _ 0x74 0x78 rfl]
    -- 0x78 str w0, [x19]
    refine stpC ret.running hP ret.code 0x78 (w := 0xb9000260#32) rfl rfl (by decide +kernel)
      (ins := .str .W32 (.gpr 0#5) (.Offset (.gpr 19#5) 0#64)) rfl ?_
    rw [ex_strw 0#5 19#5 (by decide) (by decide) _ (by rw [BitVec.add_zero, x19]; exact hcw.1),
      pcS _ 0x78 0x7c rfl, BitVec.add_zero, x19, hx]
    intro hCL'
    rw [mkS_mem] at hCL'
    refine Reach.done ⟨ret.running, rfl, ?_, ?_, ?_, ?_, ?_, h.al, hCL', ?_⟩
    · show sf.sp = _; rw [ret.sp, h.sp]
    · show sf.regs.regs 19#5 = _; exact x19
    · show sf.regs.regs 29#5 = _
      rw [kk 29#5 (by decide) (by decide)]
      exact h.x29
    · intro j h1 h2; show sf.regs.regs j = _; rw [kk j (by omega) (by omega)]; exact h.kept j h1 h2
    · intro j h1 h2; show (sf.vregs.regs j).truncate 64 = _
      rw [ret.vkept j h1 h2]; exact h.vk j h1 h2
    · exact Satisfies.of_eq hcw.2 (by ac_rfl)
  · cases hc

end

/-! ## `entryS` -/

section
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)} {s0 : State}
  {ea : BitVec 64} {e : BitVec 32}

/-- From the entry (`trigger = 0`): `0x0`–`0xc`, the prologue `0x38`–`0x60`, `bl getenv`, and
either (variable set) `bl strtoul` and the store, ending at `0x7c`, or (unset) the branch to `0xb0`. -/
theorem entryS (hE : EnvOk pl ex) {aux : BitVec 64 → Option (BitVec 64)} {env : Glibc.Environ}
    {isSpace : BitVec 8 → Bool} (hH : StartupHooks aux env isSpace ea ex)
    (henv : Glibc.EnvironOk env) {R : SepProp}
    (hrun : s0.status = .Running) (hpc : s0.pc = pl.base + BitVec.ofNat 64 F0)
    (hal : (s0.sp &&& 0b1111#64) = 0#64) (hCL : (P pl ex).CodeLoaded s0.mem)
    (hm : s0.mem ⊨ armcapWords pl 0#32 0#32 0#32 0#32 ∗ Glibc.envValue env armcapName ∗
      Glibc.errnoAt ea e ∗ memRegion (s0.sp - 4128#64) 4128 ∗ roData pl ∗ R) :
    Reach cpu (P pl ex) s0 (fun s =>
      match Glibc.envLookup env armcapName with
      | some (_, sv) => At pl ex s0 ea (Sav s0 ∗ Glibc.envValue env armcapName ∗ roData pl ∗ R) 0x7c
          0#32 0#32 ((Glibc.strtoulRun isSpace sv 0#32).value.truncate 32)
          ((Glibc.strtoulRun isSpace sv 0#32).errno.getD e) s
      | none => At pl ex s0 ea (Sav s0 ∗ Glibc.envValue env armcapName ∗ roData pl ∗ R) 0xb0
          0#32 0#32 0#32 e s) := by
  refine pro hE (G := Glibc.envValue env armcapName ∗ roData pl ∗ R) hrun hpc hal hCL
    (Satisfies.of_eq hm (by ac_rfl)) fun s h h0 => ?_
  refine call_getenv hE hH.2.1 h h0 fun s' h' h0' => ?_
  rcases hl : Glibc.envLookup env armcapName with _ | ⟨a, sv⟩
  · rw [hl] at h0'
    exact unsetB hE h' h0'
  · rw [hl] at h0'
    exact setB hE hH.2.2 hl (lookup_ne henv hl) h' h0'

end

end AesGcmAllStartup.PartD

end
end

section
section
/-! # `OPENSSL_cpuid_setup`: entry, exit, the second call, and `StartupOk` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllStartup

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw

section
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)} {s0 : State}
  {ea : BitVec 64} {e : BitVec 32}

/-- `0x7c`–`0xac`: restore `x19`, `x29`, `x30`, `autiasp`, zero `x0`–`x6`, `x16`, `x17`, `ret`. -/
theorem exitS (hE : EnvOk pl ex) {H' : SepProp} {rr mm c : BitVec 32} {s : State}
    (h : At pl ex s0 ea (Sav s0 ∗ H') 0x7c rr mm c e s) :
    Reach cpu (P pl ex) s (fun sf => Returned s0 sf ∧ CallingConventionPreserved s0 sf ∧
      (sf.mem ⊨ armcapWords pl 1#32 rr mm c ∗ memRegion (s0.sp - 4128#64) 4128 ∗
        Glibc.errnoAt ea e ∗ H')) :=
  PartC.exitS hE h

/-- From the entry (`trigger = 0`): `0x0`–`0xc`, the prologue `0x38`–`0x60`, `bl getenv`, and
either (variable set) `bl strtoul` and the store, ending at `0x7c`, or (unset) the branch to `0xb0`. -/
theorem entryS (hE : EnvOk pl ex) {aux : BitVec 64 → Option (BitVec 64)} {env : Glibc.Environ}
    {isSpace : BitVec 8 → Bool} (hH : StartupHooks aux env isSpace ea ex)
    (henv : Glibc.EnvironOk env) {R : SepProp}
    (hrun : s0.status = .Running) (hpc : s0.pc = pl.base + BitVec.ofNat 64 F0)
    (hal : (s0.sp &&& 0b1111#64) = 0#64) (hCL : (P pl ex).CodeLoaded s0.mem)
    (hm : s0.mem ⊨ armcapWords pl 0#32 0#32 0#32 0#32 ∗ Glibc.envValue env armcapName ∗
      Glibc.errnoAt ea e ∗ memRegion (s0.sp - 4128#64) 4128 ∗ roData pl ∗ R) :
    Reach cpu (P pl ex) s0 (fun s =>
      match Glibc.envLookup env armcapName with
      | some (_, sv) => At pl ex s0 ea (Sav s0 ∗ Glibc.envValue env armcapName ∗ roData pl ∗ R) 0x7c
          0#32 0#32 ((Glibc.strtoulRun isSpace sv 0#32).value.truncate 32)
          ((Glibc.strtoulRun isSpace sv 0#32).errno.getD e) s
      | none => At pl ex s0 ea (Sav s0 ∗ Glibc.envValue env armcapName ∗ roData pl ∗ R) 0xb0
          0#32 0#32 0#32 e s) :=
  PartD.entryS hE hH henv hrun hpc hal hCL hm

/-- The second contract: with `trigger ≠ 0`, `0x0`–`0x34`. -/
theorem again_ok : internalOk "OPENSSL_cpuid_setup" (fun _ pl => setupAgainSpec pl) :=
  PartC.again_ok

end

end AesGcmAllStartup

end
end

section
section
/-! # `StartupOk` from the segments -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllStartup

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw

theorem startupOk_dev : StartupOk := by
  refine ⟨by decide +kernel, ?_⟩
  intro cpu aux env isSpace ea pl ex h16 h26 henv hE hH
  refine ⟨?_, again_ok.2 cpu pl ex hE⟩
  have hsym : lookup "OPENSSL_cpuid_setup" opensslDebianAesGcmAllText.symbols = some 67584 := by
    decide +kernel
  unfold V2.subroutine_ok
  intro x R s0 hpc hrun hpre hal
  unfold V2.reaches_outcome
  intro hCL
  rw [fnAddr_of hsym] at hpc
  have hB : AesGcmAll128.B.Bnd (roData pl) := by
    have h1 := AesGcmAll128.B.within_split' (m := s0.mem) hpre
    exact AesGcmAll128.B.bnd_roData (F := UserSpace.within
      ((setupSpec env isSpace ea cpu pl).pre x s0) ∗ R) (Satisfies.of_eq h1 (by ac_rfl))
  have hpre' : s0.mem ⊨ (setupSpec env isSpace ea cpu pl).pre x s0 ∗ roData pl ∗ R := by
    have h1 : s0.mem ⊨ (UserSpace.within ((setupSpec env isSpace ea cpu pl).pre x s0 ∗ roData pl)) ∗ R :=
      hpre
    have h2 := sat_sep_mono h1 (show UserSpace.within ((setupSpec env isSpace ea cpu pl).pre x s0 ∗
        roData pl) ⊢ ((setupSpec env isSpace ea cpu pl).pre x s0 ∗ roData pl) from
          SepProp.entails_iff.mpr fun _ hh => hh.1)
    exact Satisfies.of_eq h2 (by simp only [sepConj_assoc])
  have hm : s0.mem ⊨ armcapWords pl 0#32 0#32 0#32 0#32 ∗ Glibc.envValue env armcapName ∗
      Glibc.errnoAt ea x ∗ memRegion (s0.sp - 4128#64) 4128 ∗ roData pl ∗ R := by
    simp only [setupSpec, stackFrame, sepConj_assoc] at hpre'
    exact hpre'
  have hR := entryS (cpu := cpu) hE hH henv hrun hpc (by simpa [State.spAligned] using hal) hCL hm
  have hfin : Reach cpu (P pl ex) s0 (fun sf => Returned s0 sf ∧ CallingConventionPreserved s0 sf ∧
      (sf.mem ⊨ (setupSpec env isSpace ea cpu pl).post x s0 sf ∗ roData pl ∗ R)) := by
    refine Reach.trans hR fun s h => ?_
    simp only [setupSpec, setupWords, setupErrno, stackFrame]
    cases hl : Glibc.envLookup env armcapName with
    | none =>
      rw [hl] at h
      refine Reach.trans (unset_path hE hH.1 h16 h26 hB h) fun s' h' => ?_
      refine Reach.mono (exitS hE h') fun sf ⟨a, b, c⟩ => ⟨a, b, ?_⟩
      simp only [Option.map_none]
      exact Satisfies.of_eq c (by ac_rfl)
    | some p =>
      obtain ⟨pa, sv⟩ := p
      rw [hl] at h
      refine Reach.mono (exitS hE h) fun sf ⟨a, b, c⟩ => ⟨a, b, ?_⟩
      simp only [Option.map_some]
      exact Satisfies.of_eq c (by ac_rfl)
  obtain ⟨sf, hst, hr, hcc, hpost⟩ := hfin
  exact ⟨sf, hst, Or.inl ⟨hr, hcc, Satisfies.of_eq hpost
    (by simp only [UserSpace.Spec.within, withData, sepConj_assoc])⟩⟩

end AesGcmAllStartup

theorem AesGcmDebianAll.startupOk_dev : AesGcmDebianAll.StartupOk := AesGcmAllStartup.startupOk_dev

end
end

section
open AesGcmDebianAll

theorem solution :
    StartupOk := by
  apply AesGcmDebianAll.startupOk_dev <;> assumption

end
