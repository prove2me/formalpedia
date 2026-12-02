-- Prove2me | solution 1 for AesGcmDebianAll.gcm_refusals_ok
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T05:43:42.83516+00:00
-- url     : https://prove2.me/submissions/c55b4cdb-6f60-4b21-8468-7e7c09057829

import Definitions.hex_43.hex_6e.Def_AesGcmDebianAll_Cpu
import Definitions.hex_19.hex_05.Def_AesGcmDebianAll_GcmRep
import Definitions.hex_6f.hex_9e.Def_AesGcmDebianAll_Math
import Definitions.hex_20.hex_68.Def_AesGcmDebianAll_PlacedObj
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Mathlib.Tactic.IntervalCases
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Mathlib.Data.List.Induction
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

theorem Reach.done {cpu : V2.Cpu} {p : Program} {s : State} {Q : State → Prop} (h : Q s) :
    Reach cpu p s Q :=
  ⟨s, V2.Steps.refl s, h⟩

theorem Reach.exec {cpu : V2.Cpu} {p : Program} {s : State} {Q : State → Prop} {i : Instr}
    (hrun : s.status = .Running) (hf : p.fetchMem s.mem s.pc = some i) (hg : Gate cpu i)
    (h : Reach cpu p (execInstWithSvc (evalSvc p.svc) i s) Q) : Reach cpu p s Q := by
  obtain ⟨sf, hst2, hq⟩ := h
  exact ⟨sf, V2.Steps.step (v2_step_of_gate hrun hf hg) hst2, hq⟩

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

theorem lib_text : opensslDebianAesGcmAllLib.text = opensslDebianAesGcmAllText := by
  unfold opensslDebianAesGcmAllLib; rfl

theorem text_code : opensslDebianAesGcmAllText.code = opensslDebianAesGcmAllPlacedCode := by
  unfold opensslDebianAesGcmAllText; rfl

theorem code_length : opensslDebianAesGcmAllPlacedCode.length = 79792 := by decide +kernel

theorem text_length : opensslDebianAesGcmAllLib.text.code.length = 79792 := by
  rw [lib_text, text_code, code_length]

theorem text_align : opensslDebianAesGcmAllText.align = 32 := by unfold opensslDebianAesGcmAllText; rfl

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

/-- No relocation lies in `[F, F + len)`: then `relocAt?` is `none` there. -/
theorem relocAt_none_of_range {F len off : Nat}
    (h : (opensslDebianAesGcmAllText.relocs.all fun r => decide (r.off < F ∨ F + len ≤ r.off)) = true)
    (h1 : F ≤ off) (h2 : off < F + len) : opensslDebianAesGcmAllText.relocAt? off = none := by
  unfold CodeBlock.relocAt?
  rw [List.find?_eq_none]
  intro r hr
  have := of_decide_eq_true (List.all_eq_true.mp h r hr)
  simp only [beq_iff_eq]; omega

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

theorem ex_stp64_sp (a b : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) (hw1 : m.canWrite (sp + off) 8 = true)
    (hw2 : m.canWrite (sp + off + 8#64) 8 = true) :
    execInstWithSvc svc (.stp .W64 (.gpr a) (.gpr b) (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps ((m.write64 (sp + off) (r a)).write64 (sp + off + 8#64) (r b)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hw1, hw2, ha, hb,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_ldp64_sp (a b : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) (hr1 : m.canRead (sp + off) 8 = true)
    (hr2 : m.canRead (sp + off + 8#64) 8 = true) :
    execInstWithSvc svc (.ldp .W64 false (.gpr a) (.gpr b) (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd (upd r a (m.read64 (sp + off))) b (m.read64 (sp + off + 8#64)))
        sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hr1, hr2, ha, hb,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_ldp64_post_sp (a b : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) (hr1 : m.canRead sp 8 = true)
    (hr2 : m.canRead (sp + 8#64) 8 = true) :
    execInstWithSvc svc (.ldp .W64 false (.gpr a) (.gpr b) (.PostIndex .sp off))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd (upd r a (m.read64 sp)) b (m.read64 (sp + 8#64)))
        (sp + off) ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hr1, hr2, ha, hb,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_ldp64_gpr (a b n : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (hn : n ≠ 31#5)
    (off : BitVec 64) (hr1 : m.canRead (r n + off) 8 = true)
    (hr2 : m.canRead (r n + off + 8#64) 8 = true) :
    execInstWithSvc svc (.ldp .W64 false (.gpr a) (.gpr b) (.Offset (.gpr n) off))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd (upd r a (m.read64 (r n + off))) b (m.read64 (r n + off + 8#64)))
        sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr1, hr2, ha, hb, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_ldr64_gpr (a n : BitVec 5) (ha : a ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hr : m.canRead (r n + off) 8 = true) :
    execInstWithSvc svc (.ldr .W64 .X64 false (.gpr a) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r a (m.read64 (r n + off))) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ha, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_mov (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W64 .ORR (.gpr d) .xzr (.gpr n) .LSL 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n)) sp ps m v := by
  simp [execInstWithSvc, execLogicalShift, evalLogical, State.readReg, State.writeReg, shiftVal,
    shift64, hd, hn]

theorem ex_add_gpr_sp (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .ADD (.gpr d) .sp imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (sp + imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_false_fst, hd]

theorem ex_orr_imm_xzr (d : BitVec 5) (hd : d ≠ 31#5) (mask : BitVec 64) :
    execInstWithSvc svc (.logicalImm .W64 .ORR (.gpr d) .xzr mask) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d mask) sp ps m v := by
  simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, hd]

theorem ex_bcond (c : CondCode) (off : BitVec 64) :
    execInstWithSvc svc (.bCond c off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if ConditionHolds c ps then pc + off else pc + 4#64) r sp ps m v := by
  by_cases h : ConditionHolds c ps <;> simp [execInstWithSvc, h]

theorem ex_b (off : BitVec 64) :
    execInstWithSvc svc (.b off) (mkS s0 pc r sp ps m v) = mkS s0 (pc + off) r sp ps m v := by
  simp [execInstWithSvc]

theorem ex_hint (k : BitVec 7) :
    execInstWithSvc svc (.hint k) (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) r sp ps m v := by
  simp [execInstWithSvc]

theorem ex_ret :
    execInstWithSvc svc (.ret (.gpr 30#5)) (mkS s0 pc r sp ps m v) =
      mkS s0 (r 30#5) r sp ps m v := by
  simp [execInstWithSvc]

theorem ex_movz64 (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 16) :
    execInstWithSvc svc (.moveWide .W64 .MOVZ (.gpr d) imm 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, execMoveWide, State.writeReg, hd]

end exec

/-! ## Flags of `cmp` -/

theorem res_eq (x y : BitVec 64) : ((AddWithCarry64 x (~~~y) true).2.z) = decide (x = y) := by
  simp only [AddWithCarry64, if_true]
  have hx := x.isLt; have hy := y.isLt
  by_cases h : x = y
  · subst h; simp; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_not]; omega
  · simp only [h, decide_false, beq_eq_false_iff_ne]
    intro e; apply h; apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat e
    simp [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_not] at this
    omega
theorem c_eq (x y : BitVec 64) : ((AddWithCarry64 x (~~~y) true).2.c) = decide (y.toNat ≤ x.toNat) := by
  simp only [AddWithCarry64, if_true]
  have hx := x.isLt; have hy := y.isLt
  simp only [BitVec.msb_eq_decide]
  simp [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_not]
  omega
theorem hi_cmp (x y : BitVec 64) :
    ConditionHolds .HI (AddWithCarry64 x (~~~y) true).2 = decide (y.toNat < x.toNat) := by
  simp only [ConditionHolds, c_eq, res_eq]
  by_cases h : x = y
  · subst h; simp
  · have : x.toNat ≠ y.toNat := fun e => h (BitVec.eq_of_toNat_eq e)
    simp [h]; omega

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

/-! ## Page arithmetic -/

/-! ## The patched words decode -/

/-! ## Relocation entries of the block -/

/-! ## Branches -/

/-! ## `ADRP` and `ADD :lo12:`, not adjacent -/

/-! ## The adjacent `ADRP`+`ADD` pair -/

/-! ## GOT accesses -/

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

/-- Byte `j` of a `read64` is the memory byte at `a + j`. -/
theorem read64_byte (m : Memory) (a : BitVec 64) (j : Nat) (hj : j < 8) :
    (m.read64 a).extractLsb' (8 * j) 8 = m.read8 (a + BitVec.ofNat 64 j) := by
  simp only [Memory.read64]
  rw [show a + 0#64 = a + BitVec.ofNat 64 0 by rfl]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb']
  interval_cases j <;> interval_cases i <;> simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_append] <;> simp

theorem read64_of {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 8 ≤ bs.length) (j : Nat) (hj : j < 8) :
    (m.read64 (a + BitVec.ofNat 64 off)).extractLsb' (8 * j) 8 = bs[off + j]'(by omega) := by
  rw [read64_byte _ _ _ hj, add_add_ofNat]
  exact (h (off + j) (by omega)).1

/-! ## Writing -/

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

theorem publicOk_of {α : Type} {name : String} {spec : V2.Cpu → Placement → Spec α} (off : Nat)
    (hexp : name ∈ opensslDebianAesGcmAllLib.exports)
    (hsym : lookup name opensslDebianAesGcmAllText.symbols = some off)
    (hmem : name ∈ opensslDebianAesGcmAllText.symbols.map Prod.fst)
    (h : ∀ (cpu : V2.Cpu) (pl : Placement) (ex : String → Option (State → State)), EnvOk pl ex →
      ∀ (x : α) (R : SepProp) (s0 : State), s0.pc = pl.base + BitVec.ofNat 64 off →
        s0.status = .Running →
        (s0.mem ⊨ (spec cpu pl).pre x s0 ∗ roData pl ∗ R) →
        (s0.sp &&& 0b1111#64) = 0#64 → (P pl ex).CodeLoaded s0.mem →
        Reach cpu (P pl ex) s0 (Done pl (spec cpu pl) x R s0)) :
    publicOk name spec :=
  ⟨hexp, internalOk_of off hsym hmem h⟩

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

/-! ## Hooks -/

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

theorem sat_stp {m : Memory} {a b u w : BitVec 64} {F : SepProp}
    (h : m ⊨ (a ↦₆₄ u) ∗ (b ↦₆₄ w) ∗ F) (x y : BitVec 64) :
    m.canWrite a 8 = true ∧ m.canWrite b 8 = true ∧
      (m.write64 a x).write64 b y ⊨ (a ↦₆₄ x) ∗ (b ↦₆₄ y) ∗ F := by
  have h2 : m ⊨ (b ↦₆₄ w) ∗ ((a ↦₆₄ u) ∗ F) := Satisfies.of_eq h (by ac_rfl)
  refine ⟨(sat64_read h).2.2, (sat64_read h2).2.2, ?_⟩
  have h3 := sat64_write h x
  have h4 := sat64_write (Satisfies.of_eq h3 (Q := (b ↦₆₄ w) ∗ ((a ↦₆₄ x) ∗ F)) (by ac_rfl)) y
  exact Satisfies.of_eq h4 (by ac_rfl)

theorem sat_ldp {m : Memory} {a b u w : BitVec 64} {F : SepProp}
    (h : m ⊨ (a ↦₆₄ u) ∗ (b ↦₆₄ w) ∗ F) :
    m.canRead a 8 = true ∧ m.canRead b 8 = true ∧ m.read64 a = u ∧ m.read64 b = w := by
  have h2 : m ⊨ (b ↦₆₄ w) ∗ ((a ↦₆₄ u) ∗ F) := Satisfies.of_eq h (by ac_rfl)
  exact ⟨(sat64_read h).2.1, (sat64_read h2).2.1, (sat64_read h).1, (sat64_read h2).1⟩


/-! ## Little-endian fields and slices -/

theorem read64_uAt {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 8 ≤ bs.length) :
    (m.read64 (a + BitVec.ofNat 64 off)).toNat = uAt 8 bs off := by
  have e : ∀ j < 8, (bs.getD (off + j) 0).toNat =
      (m.read64 (a + BitVec.ofNat 64 off)).toNat / 2 ^ (8 * j) % 256 := by
    intro j hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
      ← read64_of h off hn j hj, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have hlt := (m.read64 (a + BitVec.ofNat 64 off)).isLt
  simp only [uAt, List.range, List.range.loop, List.foldr_cons, List.foldr_nil]
  rw [e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega), e 4 (by omega),
    e 5 (by omega), e 6 (by omega), e 7 (by omega)]
  simp only [Nat.reduceMul, Nat.reducePow]
  omega

/-! ## Carving a slice out of owned bytes -/


/-! ## Narrow stores -/

/-! ## Extra instructions -/

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_cbnz64 (t : BitVec 5) (ht : t ≠ 31#5) (off : BitVec 64) :
    execInstWithSvc svc (.cbz .W64 true (.gpr t) off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if r t = 0#64 then pc + 4#64 else pc + off) r sp ps m v := by
  by_cases h : r t = 0#64 <;> simp [execInstWithSvc, State.readReg, ht, h]

theorem ex_adds (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .ADDS (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n + r k)) sp (AddWithCarry64 (r n) (r k) false).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64,
    hd, hn, hk, awc_false_fst]

theorem ex_ccmpR (n k : BitVec 5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) (f : BitVec 4) (c : CondCode) :
    execInstWithSvc svc (.condCompareReg .W64 true (.gpr n) (.gpr k) f c) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp
        (if ConditionHolds c ps then (AddWithCarry64 (r n) (~~~(r k)) true).2
          else PState.ofBits4 f) m v := by
  cases h : ConditionHolds c ps <;>
    simp [execInstWithSvc, h, evalAddSub, State.readReg, hn, hk, State.setPState, mkS,
      State.advancePC, State.readReg64, RegFile.read]

theorem ex_movz64hw (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 16) (hw : Nat) :
    execInstWithSvc svc (.moveWide .W64 .MOVZ (.gpr d) imm hw) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (imm.zeroExtend 64 <<< hw)) sp ps m v := by
  simp [execInstWithSvc, State.writeReg, hd]

theorem ex_movn32 (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 16) :
    execInstWithSvc svc (.moveWide .W32 .MOVN (.gpr d) imm 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64)
        (upd r d (((~~~(imm.zeroExtend 64)).truncate 32).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, State.writeReg, hd]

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

/-- `sat_stp` at a pair `a`, `a + 8`. -/
theorem stp_pair {m : Memory} {a b u w : BitVec 64} {F : SepProp}
    (h : m ⊨ (a ↦₆₄ u) ∗ (b ↦₆₄ w) ∗ F) (hb : b = a + 8#64) (x y : BitVec 64) :
    m.canWrite a 8 = true ∧ m.canWrite (a + 8#64) 8 = true ∧
      (m.write64 a x).write64 (a + 8#64) y ⊨ (a ↦₆₄ x) ∗ (b ↦₆₄ y) ∗ F := by
  subst hb; exact sat_stp h x y

theorem ldp_pair {m : Memory} {a b u w : BitVec 64} {F : SepProp}
    (h : m ⊨ (a ↦₆₄ u) ∗ (b ↦₆₄ w) ∗ F) (hb : b = a + 8#64) :
    m.canRead a 8 = true ∧ m.canRead (a + 8#64) 8 = true ∧ m.read64 a = u ∧
      m.read64 (a + 8#64) = w := by
  subst hb; exact sat_ldp h

/-! ## Callee-saved registers -/

theorem cs_regs {r r0 : BitVec 5 → BitVec 64}
    (h : r 19#5 = r0 19#5 ∧ r 20#5 = r0 20#5 ∧ r 21#5 = r0 21#5 ∧ r 22#5 = r0 22#5 ∧
      r 23#5 = r0 23#5 ∧ r 24#5 = r0 24#5 ∧ r 25#5 = r0 25#5 ∧ r 26#5 = r0 26#5 ∧
      r 27#5 = r0 27#5 ∧ r 28#5 = r0 28#5 ∧ r 29#5 = r0 29#5) :
    ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → r k = r0 k := by
  intro k h1 h2
  have hk : k = BitVec.ofNat 5 k.toNat := by simp
  generalize hj : k.toNat = j at hk h1 h2
  subst hk
  obtain ⟨a, b, c, d, e, f, g, h, i, j', l⟩ := h
  interval_cases j <;> assumption

/-! ## The carry chain `adds; ccmp …, #2, lo; b.hi` -/

theorem hi_limit (a b lim : BitVec 64) :
    ConditionHolds .HI (if ConditionHolds .CC (AddWithCarry64 a b false).2 = true then
        (AddWithCarry64 (a + b) (~~~lim) true).2 else PState.ofBits4 0x2#4) =
      decide (lim.toNat < a.toNat + b.toNat) := by
  have ec : (AddWithCarry64 a b false).2.c = decide (2 ^ 64 ≤ a.toNat + b.toNat) := by
    have ha := a.isLt; have hb := b.isLt
    simp only [AddWithCarry64, BitVec.msb_eq_decide]
    simp [BitVec.toNat_setWidth, BitVec.toNat_add]
    omega
  have el := lim.isLt
  simp only [ConditionHolds.eq_def .CC, ec]
  by_cases h : 2 ^ 64 ≤ a.toNat + b.toNat
  · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, if_false]
    rw [show ConditionHolds .HI (PState.ofBits4 0x2#4) = true by decide]
    symm; rw [decide_eq_true_eq]; omega
  · simp only [h, decide_false, Bool.not_false, if_true, hi_cmp]
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]

/-! ## Fetch inside a relocation-free slice -/

def noRel (F len : Nat) : Bool :=
  opensslDebianAesGcmAllText.relocs.all fun r => decide (r.off < F ∨ F + len ≤ r.off)

theorem fseg {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m)
    {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (hr : noRel F (4 * W.length) = true)
    (i off : Nat) (w : BitVec 32) (ins : Instr) (hw : W[i]? = some w)
    (hoff : off = F + 4 * i ∧ off % 4 = 0 ∧ off + 4 ≤ 79792) (hd : decode w = some ins) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some ins := by
  have hi := (List.getElem?_eq_some_iff.mp hw).1
  exact fetch_slice hP hCL S i off hw hoff
    (relocAt_none_of_range hr (by omega) (by omega)) hd

/-! ## Fetch from a decoded segment -/

theorem fetch_list {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m)
    {F : Nat} {W : List (BitVec 32)} {I : List Instr} (S : Slice F W)
    (hr : noRel F (4 * W.length) = true) (hd : W.map decode = I.map some)
    (hF : F % 4 = 0 ∧ F + 4 * W.length ≤ 79792)
    (i off : Nat) (ins : Instr) (hi : I[i]? = some ins) (hoff : off = F + 4 * i) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some ins := by
  have hl : W.length = I.length := by simpa using congrArg List.length hd
  obtain ⟨hiI, hi'⟩ := List.getElem?_eq_some_iff.mp hi
  have hiW : i < W.length := by omega
  have hdi : decode W[i] = some ins := by
    have := congrArg (fun l : List (Option Instr) => l[i]?) hd
    simp only [List.getElem?_map, List.getElem?_eq_getElem hiW, hi, Option.map_some,
      Option.some.injEq] at this
    exact this
  exact fseg hP hCL S hr i off W[i] ins (List.getElem?_eq_getElem hiW) (by omega) hdi

/-- `pc + off` for a branch to the block offset `t`. -/
theorem br_to (b off : BitVec 64) (k t : Nat) (h : BitVec.ofNat 64 k + off = BitVec.ofNat 64 t) :
    b + BitVec.ofNat 64 k + off = b + BitVec.ofNat 64 t := by
  rw [BitVec.add_assoc, h]

theorem mem_of_lookup {n : String} {o : Nat}
    (h : lookup n opensslDebianAesGcmAllText.symbols = some o) :
    n ∈ opensslDebianAesGcmAllText.symbols.map Prod.fst := by
  have : ∀ l : List (String × Nat), lookup n l = some o → n ∈ l.map Prod.fst := by
    intro l
    induction l with
    | nil => intro h; cases h
    | cons a l ih =>
      obtain ⟨k, v⟩ := a
      intro h
      unfold lookup at h
      rw [List.find?_cons] at h
      split at h
      · rename_i e; simp only [beq_iff_eq] at e; simp [e]
      · exact List.mem_cons_of_mem _ (ih h)
  exact this _ h

/-- Start a run from the entry state as an abstract state. -/
theorem reach_entry {p : Program} {s0 : State} {Q : State → Prop} {a : BitVec 64} (h : s0.pc = a)
    (hr : Reach cpu p (mkS s0 a s0.regs.regs s0.sp s0.pstate s0.mem s0.vregs.regs) Q) : Reach cpu p s0 Q := by
  subst h; exact hr

end AesGcm128.A

end
end

section
section
/-! # Code words of the functions proved by prover A -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcm128.A

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebianAll AesGcmDebian
variable {cpu : Arm64.V2.Cpu}

def W_aad : List (BitVec 32) :=
  [0xd503233f, 0xa9bc7bfd, 0x910003fd, 0xa90153f3, 0xa9025bf5, 0xaa0003f6, 0xa9435000, 0xb5000854,
   0xab020000, 0xaa0103f5, 0xaa0203f3, 0xd2e40001, 0xfa413002, 0x54000748, 0xb9417ec3, 0xf9001ac0,
   0x350004a3, 0xf9001bf7, 0xf27cee77, 0x54000120, 0xf940b6c4, 0xaa1503e2, 0xaa1703e3, 0x910182c1,
   0x910102c0, 0x8b1702b5, 0xcb170273, 0xd63f0080, 0x52800003, 0xb4000153, 0x2a1303e3, 0x910102c1,
   0x38746820, 0x38746aa2, 0x4a020000, 0x38346820, 0x91000694, 0xeb14027f, 0x54ffff41, 0xf9401bf7,
   0x52800000, 0xb9017ec3, 0xa94153f3, 0xa9425bf5, 0xa8c47bfd, 0xd50323bf, 0xd2800001, 0xd2800002,
   0xd2800003, 0xd2800004, 0xd2800010, 0xd2800011, 0xd65f03c0, 0xb4fffe62, 0x8b2342c0, 0x384016a1,
   0x11000463, 0xd1000673, 0x72000c63, 0x39410004, 0xfa401a64, 0x4a010084, 0x39010004, 0x54fffee1,
   0x35fffd03, 0xf940bac2, 0xf9001bf7, 0x910182c1, 0x910102c0, 0xd63f0040, 0x17ffffcc, 0x12800000,
   0x17ffffe2, 0x12800020, 0x17ffffe0, 0xd503201f, 0xd503201f, 0xd503201f]

theorem sl_aad : Slice 59528 W_aad := by unfold Slice W_aad; decide +kernel

def W_enc0 : List (BitVec 32) :=
  [0xd503233f, 0xa9b57bfd, 0x910003fd, 0xa90153f3, 0xa9025bf5, 0xa90573fb, 0xaa0003fb, 0xaa0103fc,
   0xa9585414, 0xb27b7be1, 0xf9401c00, 0xab030000, 0xfa413002, 0x54001c48, 0xa90363f7]

theorem sl_enc0 : Slice 59840 W_enc0 := by unfold Slice W_enc0; decide +kernel

def W_encT : List (BitVec 32) :=
  [0x12800000, 0x17ffff2e]

theorem sl_encT : Slice 60796 W_encT := by unfold Slice W_encT; decide +kernel

def W_encE : List (BitVec 32) :=
  [0xa94153f3, 0xa9425bf5, 0xa94573fb, 0xa8cb7bfd, 0xd50323bf, 0xd2800001, 0xd2800002, 0xd2800003,
   0xd2800004, 0xd2800006, 0xd2800007, 0xd2800008, 0xd2800009, 0xd280000a, 0xd2800010, 0xd2800011,
   0xd65f03c0]

theorem sl_encE : Slice 59960 W_encE := by unfold Slice W_encE; decide +kernel

def W_dec0 : List (BitVec 32) :=
  [0xd503233f, 0xa9b77bfd, 0xaa0103e7, 0xb27b7be1, 0x910003fd, 0xa90153f3, 0xa9025bf5, 0xa90573fb,
   0xaa0003fb, 0xa9585414, 0xf9401c00, 0xab030000, 0xfa413002, 0x54001d28]

theorem sl_dec0 : Slice 60804 W_dec0 := by unfold Slice W_dec0; decide +kernel

def W_decT : List (BitVec 32) :=
  [0x12800000, 0x17ffff27]

theorem sl_decT : Slice 61788 W_decT := by unfold Slice W_decT; decide +kernel

def W_decE : List (BitVec 32) :=
  [0xa94153f3, 0xa9425bf5, 0xa94573fb, 0xa8c97bfd, 0xd50323bf, 0xd2800001, 0xd2800002, 0xd2800003,
   0xd2800004, 0xd2800005, 0xd2800006, 0xd2800007, 0xd2800010, 0xd2800011, 0xd65f03c0]

theorem sl_decE : Slice 60924 W_decE := by unfold Slice W_decE; decide +kernel

def W_ectr0 : List (BitVec 32) :=
  [0xd503233f, 0xa9b97bfd, 0x910003fd, 0xa90153f3, 0xaa0003f3, 0xa9025bf5, 0xaa0103f6, 0xb27b7be1,
   0xa9046bf9, 0xf9401c00, 0xf940c67a, 0xab030000, 0xfa413002, 0x54001568]

theorem sl_ectr0 : Slice 61796 W_ectr0 := by unfold Slice W_ectr0; decide +kernel

def W_ectrT : List (BitVec 32) :=
  [0x12800000, 0x17ffff66]

theorem sl_ectrT : Slice 62532 W_ectrT := by unfold Slice W_ectrT; decide +kernel

def W_ectrE : List (BitVec 32) :=
  [0xa94153f3, 0xa9425bf5, 0xa9446bf9, 0xa8c77bfd, 0xd50323bf, 0xd2800001, 0xd2800002, 0xd2800003,
   0xd2800004, 0xd2800005, 0xd2800010, 0xd2800011, 0xd65f03c0]

theorem sl_ectrE : Slice 61920 W_ectrE := by unfold Slice W_ectrE; decide +kernel

def W_dctr0 : List (BitVec 32) :=
  [0xd503233f, 0xa9b97bfd, 0x910003fd, 0xa90153f3, 0xaa0003f3, 0xa9025bf5, 0xaa0103f5, 0xb27b7be1,
   0xa9046bf9, 0xf9401c00, 0xf940c67a, 0xab030000, 0xfa413002, 0x54001528]

theorem sl_dctr0 : Slice 62540 W_dctr0 := by unfold Slice W_dctr0; decide +kernel

def W_dctrT : List (BitVec 32) :=
  [0x12800000, 0x17ffff68]

theorem sl_dctrT : Slice 63268 W_dctrT := by unfold Slice W_dctrT; decide +kernel

def W_dctrE : List (BitVec 32) :=
  [0xa94153f3, 0xa9425bf5, 0xa9446bf9, 0xa8c77bfd, 0xd50323bf, 0xd2800001, 0xd2800002, 0xd2800003, 0xd2800004, 0xd2800005, 0xd2800010, 0xd2800011, 0xd65f03c0]

theorem sl_dctrE : Slice 62664 W_dctrE := by unfold Slice W_dctrE; decide +kernel

end AesGcm128.A

end
end

section
section
/-! # `CRYPTO_gcm128_aad`: prologue and epilogue -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcm128.A

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebianAll AesGcmDebian
variable {cpu : Arm64.V2.Cpu}

theorem nr_aad : noRel 59528 (4 * W_aad.length) = true := by unfold noRel; decide +kernel

/-- The six saved cells of the frame at `T`. -/
def SavA (T : BitVec 64) (r : BitVec 5 → BitVec 64) : SepProp :=
  (T ↦₆₄ r 29#5) ∗ ((T + 8#64) ↦₆₄ r 30#5) ∗ ((T + 16#64) ↦₆₄ r 19#5) ∗
  ((T + 24#64) ↦₆₄ r 20#5) ∗ ((T + 32#64) ↦₆₄ r 21#5) ∗ ((T + 40#64) ↦₆₄ r 22#5)

theorem savA_region (T : BitVec 64) (r : BitVec 5 → BitVec 64) :
    SavA T r ∗ memRegion (T + 48#64) 16 ⊢ memRegion T 64 := by
  have e8 : T + 8#64 = T + BitVec.ofNat 64 (0 + 8) := rfl
  have h1 := uncarve_pair T (r 29#5) (r 30#5) 0 48 64 rfl (by omega)
  have h2 := uncarve_pair (T + 16#64) (r 19#5) (r 20#5) 0 32 48 rfl (by omega)
  have h3 := uncarve_pair (T + 32#64) (r 21#5) (r 22#5) 0 16 32 rfl (by omega)
  simp only [memRegion_zero, emp_sepConj, show ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a from
    fun a => BitVec.add_zero a, Nat.zero_add, BitVec.add_assoc, BitVec.reduceAdd,
    BitVec.reduceOfNat] at h1 h2 h3
  unfold SavA
  refine Entails.trans (Entails.of_eq (Q := (T ↦₆₄ r 29#5) ∗ ((T + 8#64) ↦₆₄ r 30#5) ∗
    (((T + 16#64) ↦₆₄ r 19#5) ∗ ((T + 24#64) ↦₆₄ r 20#5) ∗
    (((T + 32#64) ↦₆₄ r 21#5) ∗ ((T + 40#64) ↦₆₄ r 22#5) ∗ memRegion (T + 48#64) 16)))
    (by simp only [sepConj_assoc])) ?_
  exact Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
    (Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) h3)) h2))) h1

section
variable {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
  (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m)
include hP hCL

/-- Fetch of instruction `i` of `CRYPTO_gcm128_aad`. -/
theorem fa (i off : Nat) (w : BitVec 32) (ins : Instr) (hw : W_aad[i]? = some w)
    (hoff : off = 59528 + 4 * i ∧ off % 4 = 0 ∧ off + 4 ≤ 79792) (hd : decode w = some ins) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some ins :=
  fseg hP hCL sl_aad nr_aad i off w ins hw hoff hd

end

/-- Instructions 0–6: the frame, `x22 = ctx`, `x0 = len.aad`, `x20 = len.msg`. -/
theorem aad_prologue {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {r : BitVec 5 → BitVec 64} {sp T : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} {cb : List (BitVec 8)} {F : SepProp}
    (hT : T = sp - 64#64) (hal : sp &&& 0b1111#64 = 0#64) (hCL : (P pl ex).CodeLoaded m)
    (hcb : cb.length = 448)
    (hm : m ⊨ memRegion T 64 ∗ (r 0#5 ↦ₛ cb) ∗ F)
    (hcont : ∀ (m' : Memory) (x0 x20 : BitVec 64), (P pl ex).CodeLoaded m' →
      x0.toNat = uAt 8 cb 48 → x20.toNat = uAt 8 cb 56 →
      (m' ⊨ SavA T r ∗ memRegion (T + 48#64) 16 ∗ (r 0#5 ↦ₛ cb) ∗ F) →
      Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 59556)
        (upd (upd (upd (upd r 29#5 T) 22#5 (r 0#5)) 0#5 x0) 20#5 x20) T ps m' v) Q) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 59528) r sp ps m v) Q := by
  have hTal : T &&& 0b1111#64 = 0#64 := by rw [hT]; exact al16_sub _ 64 (by decide) (by decide) hal
  -- the three pairs
  obtain ⟨a, b, h1⟩ := carve_pair hm 0 48 rfl (by omega)
  rw [memRegion_zero, emp_sepConj] at h1
  obtain ⟨c, d, h2⟩ := carve_pair (a := T + BitVec.ofNat 64 (0 + 16)) (n := 48)
    (F := ((T + BitVec.ofNat 64 0) ↦₆₄ a) ∗ ((T + BitVec.ofNat 64 (0 + 8)) ↦₆₄ b) ∗
      ((r 0#5) ↦ₛ cb) ∗ F)
    (Satisfies.of_eq h1 (by ac_rfl)) 0 32 rfl (by omega)
  rw [memRegion_zero, emp_sepConj] at h2
  obtain ⟨e, f, h3⟩ := carve_pair
    (a := T + BitVec.ofNat 64 (0 + 16) + BitVec.ofNat 64 (0 + 16)) (n := 32)
    (F := ((T + BitVec.ofNat 64 (0 + 16) + BitVec.ofNat 64 0) ↦₆₄ c) ∗
      ((T + BitVec.ofNat 64 (0 + 16) + BitVec.ofNat 64 (0 + 8)) ↦₆₄ d) ∗
      ((T + BitVec.ofNat 64 0) ↦₆₄ a) ∗ ((T + BitVec.ofNat 64 (0 + 8)) ↦₆₄ b) ∗ ((r 0#5) ↦ₛ cb) ∗ F)
    (Satisfies.of_eq h2 (by ac_rfl)) 0 16 rfl (by omega)
  rw [memRegion_zero, emp_sepConj] at h3
  simp only [show ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a from
    fun a => BitVec.add_zero a, Nat.zero_add, BitVec.add_assoc, BitVec.reduceAdd,
    BitVec.reduceOfNat] at h3
  -- paciasp
  refine Reach.mk hrun (fa hP hCL 0 59528 _ (.hint 0x19#7) rfl (by decide) rfl) ?_
  rw [ex_hint, pc4]
  -- stp x29, x30, [sp, #-64]!
  have eT : sp + 0xffffffffffffffc0#64 = T := by rw [hT]; bv_omega
  have s1 := stp_pair (a := T) (b := T + 8#64) (u := a) (w := b)
    (F := memRegion (T + 48#64) 16 ∗ ((T + 32#64) ↦₆₄ e) ∗ ((T + 40#64) ↦₆₄ f) ∗
      ((T + 16#64) ↦₆₄ c) ∗ ((T + 24#64) ↦₆₄ d) ∗ ((r 0#5) ↦ₛ cb) ∗ F)
    (Satisfies.of_eq h3 (by ac_rfl)) rfl (r 29#5) (r 30#5)
  refine Reach.mkC hrun hCL (fa hP hCL 1 _ _
    (.stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp 0xffffffffffffffc0#64)) rfl (by decide) rfl) ?_
  rw [ex_stp64_pre_sp _ _ (by decide) (by decide) _ hal (by rw [eT]; exact s1.1)
    (by rw [eT]; exact s1.2.1), eT, pc4]
  intro hCL1
  simp only [mkS_mem] at hCL1
  have h4 := s1.2.2
  -- add x29, sp, #0
  refine Reach.mk hrun (fa hP hCL1 2 _ _ (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0x000#12 false) rfl
    (by decide) rfl) ?_
  rw [ex_add_gpr_sp _ (by decide), show T + (0x000#12).zeroExtend 64 = T from BitVec.add_zero _, pc4]
  -- stp x19, x20, [sp, #16]
  have s2 := stp_pair (a := T + 16#64) (b := T + 24#64) (u := c) (w := d)
    (F := (T ↦₆₄ r 29#5) ∗ ((T + 8#64) ↦₆₄ r 30#5) ∗ memRegion (T + 48#64) 16 ∗
      ((T + 32#64) ↦₆₄ e) ∗ ((T + 40#64) ↦₆₄ f) ∗ ((r 0#5) ↦ₛ cb) ∗ F)
    (Satisfies.of_eq h4 (by ac_rfl)) (by rw [BitVec.add_assoc]; rfl) (r 19#5) (r 20#5)
  refine Reach.mkC hrun hCL1 (fa hP hCL1 3 _ _
    (.stp .W64 (.gpr 19#5) (.gpr 20#5) (.Offset .sp 0x10#64)) rfl (by decide) rfl) ?_
  rw [ex_stp64_sp _ _ (by decide) (by decide) _ hTal s2.1 s2.2.1]
  simp (config := { decide := true }) only [pc4, upd_apply, if_false]
  intro hCL2
  simp only [mkS_mem] at hCL2
  have h5 := s2.2.2
  -- stp x21, x22, [sp, #32]
  have s3 := stp_pair (a := T + 32#64) (b := T + 40#64) (u := e) (w := f)
    (F := (T ↦₆₄ r 29#5) ∗ ((T + 8#64) ↦₆₄ r 30#5) ∗ memRegion (T + 48#64) 16 ∗
      ((T + 16#64) ↦₆₄ r 19#5) ∗ ((T + 24#64) ↦₆₄ r 20#5) ∗ ((r 0#5) ↦ₛ cb) ∗ F)
    (Satisfies.of_eq h5 (by ac_rfl)) (by rw [BitVec.add_assoc]; rfl) (r 21#5) (r 22#5)
  refine Reach.mkC hrun hCL2 (fa hP hCL2 4 _ _
    (.stp .W64 (.gpr 21#5) (.gpr 22#5) (.Offset .sp 0x20#64)) rfl (by decide) rfl) ?_
  rw [ex_stp64_sp _ _ (by decide) (by decide) _ hTal s3.1 s3.2.1]
  simp (config := { decide := true }) only [pc4, upd_apply, if_false]
  intro hCL3
  simp only [mkS_mem] at hCL3
  have h6 := s3.2.2
  generalize hm3 : (((((m.write64 T (r 29#5)).write64 (T + 8#64) (r 30#5)).write64 (T + 16#64)
    (r 19#5)).write64 (T + 16#64 + 8#64) (r 20#5)).write64 (T + 32#64) (r 21#5)).write64
    (T + 32#64 + 8#64) (r 22#5) = m3 at h6 hCL3 ⊢
  -- mov x22, x0
  refine Reach.mk hrun (fa hP hCL3 5 _ _
    (.logicalShift .W64 .ORR (.gpr 22#5) .xzr (.gpr 0#5) .LSL 0) rfl (by decide) rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide)]
  simp (config := { decide := true }) only [pc4, upd_apply, if_false]
  -- ldp x0, x20, [x0, #48]
  have hc : m3 ⊨ ((r 0#5) ↦ₛ cb) ∗ (SavA T r ∗ memRegion (T + 48#64) 16 ∗ F) :=
    Satisfies.of_eq h6 (by unfold SavA; simp only [sepConj_assoc]; ac_rfl)
  have rd := readable_of_rw hc
  have e48 : r 0#5 + 48#64 = r 0#5 + BitVec.ofNat 64 48 := rfl
  have e56 : r 0#5 + 48#64 + 8#64 = r 0#5 + BitVec.ofNat 64 56 := by rw [BitVec.add_assoc]; rfl
  refine Reach.mk hrun (fa hP hCL3 6 _ _
    (.ldp .W64 false (.gpr 0#5) (.gpr 20#5) (.Offset (.gpr 0#5) 0x30#64)) rfl (by decide) rfl) ?_
  rw [ex_ldp64_gpr _ _ _ (by decide) (by decide) (by decide) _
    (by simp (config := { decide := true }) only [upd_apply, if_false]
        rw [e48]; exact canRead_slice rd 48 8 (by omega))
    (by simp (config := { decide := true }) only [upd_apply, if_false]
        rw [e56]; exact canRead_slice rd 56 8 (by omega))]
  simp (config := { decide := true }) only [pc4, upd_apply, if_false]
  rw [e56, e48]
  exact hcont m3 _ _ hCL3 (read64_uAt rd 48 (by omega)) (read64_uAt rd 56 (by omega))
    (Satisfies.of_eq hc (by ac_rfl))

/-- Instructions 42–52: restore and return; `x0` is kept. -/
theorem aad_epilogue {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {r0 r : BitVec 5 → BitVec 64} {sp T : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} {G : SepProp}
    (hT : T = sp - 64#64) (hal : sp &&& 0b1111#64 = 0#64) (hCL : (P pl ex).CodeLoaded m)
    (hm : m ⊨ SavA T r0 ∗ G)
    (h2328 : r 23#5 = r0 23#5 ∧ r 24#5 = r0 24#5 ∧ r 25#5 = r0 25#5 ∧ r 26#5 = r0 26#5 ∧
      r 27#5 = r0 27#5 ∧ r 28#5 = r0 28#5)
    (hcont : ∀ r' : BitVec 5 → BitVec 64, r' 0#5 = r 0#5 →
      (∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → r' k = r0 k) →
      Reach cpu (P pl ex) (mkS s0 (r0 30#5) r' sp ps m v) Q) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 59696) r T ps m v) Q := by
  have hTal : T &&& 0b1111#64 = 0#64 := by rw [hT]; exact al16_sub _ 64 (by decide) (by decide) hal
  unfold SavA at hm
  simp only [sepConj_assoc] at hm
  have p1 := ldp_pair (a := T + 16#64) (b := T + 24#64) (u := r0 19#5) (w := r0 20#5)
    (F := (T ↦₆₄ r0 29#5) ∗ ((T + 8#64) ↦₆₄ r0 30#5) ∗ ((T + 32#64) ↦₆₄ r0 21#5) ∗
      ((T + 40#64) ↦₆₄ r0 22#5) ∗ G) (Satisfies.of_eq hm (by ac_rfl)) (by rw [BitVec.add_assoc]; rfl)
  have p2 := ldp_pair (a := T + 32#64) (b := T + 40#64) (u := r0 21#5) (w := r0 22#5)
    (F := (T ↦₆₄ r0 29#5) ∗ ((T + 8#64) ↦₆₄ r0 30#5) ∗ ((T + 16#64) ↦₆₄ r0 19#5) ∗
      ((T + 24#64) ↦₆₄ r0 20#5) ∗ G) (Satisfies.of_eq hm (by ac_rfl)) (by rw [BitVec.add_assoc]; rfl)
  have p3 := ldp_pair (a := T) (b := T + 8#64) (u := r0 29#5) (w := r0 30#5)
    (F := ((T + 16#64) ↦₆₄ r0 19#5) ∗ ((T + 24#64) ↦₆₄ r0 20#5) ∗ ((T + 32#64) ↦₆₄ r0 21#5) ∗
      ((T + 40#64) ↦₆₄ r0 22#5) ∗ G) (Satisfies.of_eq hm (by ac_rfl)) rfl
  refine Reach.mk hrun (fa hP hCL 42 59696 _
    (.ldp .W64 false (.gpr 19#5) (.gpr 20#5) (.Offset .sp 0x10#64)) rfl (by decide) rfl) ?_
  rw [ex_ldp64_sp _ _ (by decide) (by decide) _ hTal p1.1 p1.2.1, p1.2.2.1, p1.2.2.2, pc4]
  refine Reach.mk hrun (fa hP hCL 43 _ _
    (.ldp .W64 false (.gpr 21#5) (.gpr 22#5) (.Offset .sp 0x20#64)) rfl (by decide) rfl) ?_
  rw [ex_ldp64_sp _ _ (by decide) (by decide) _ hTal p2.1 p2.2.1, p2.2.2.1, p2.2.2.2, pc4]
  refine Reach.mk hrun (fa hP hCL 44 _ _
    (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 0x40#64)) rfl (by decide) rfl) ?_
  rw [ex_ldp64_post_sp _ _ (by decide) (by decide) _ hTal p3.1 p3.2.1, p3.2.2.1, p3.2.2.2, pc4,
    show T + 0x40#64 = sp by rw [hT]; exact BitVec.sub_add_cancel _ _]
  refine Reach.mk hrun (fa hP hCL 45 _ _ (.hint 0x1d#7) rfl (by decide) rfl) ?_
  rw [ex_hint, pc4]
  refine zero_run hrun [1#5, 2#5, 3#5, 4#5, 16#5, 17#5] _ _ (fun j hj => ?_) (fun r' hr' => ?_)
  · have hj' : j < 6 := hj
    interval_cases j
    · exact ⟨by simp, fa hP hCL 46 _ _ _ rfl (by decide) rfl⟩
    · exact ⟨by simp, fa hP hCL 47 _ _ _ rfl (by decide) rfl⟩
    · exact ⟨by simp, fa hP hCL 48 _ _ _ rfl (by decide) rfl⟩
    · exact ⟨by simp, fa hP hCL 49 _ _ _ rfl (by decide) rfl⟩
    · exact ⟨by simp, fa hP hCL 50 _ _ _ rfl (by decide) rfl⟩
    · exact ⟨by simp, fa hP hCL 51 _ _ _ rfl (by decide) rfl⟩
  refine Reach.mk hrun (fa hP hCL 52 _ _ (.ret (.gpr 30#5)) rfl (by decide) rfl) ?_
  rw [ex_ret]
  have e30 : r' 30#5 = r0 30#5 := by
    rw [hr' 30#5 (by decide)]; simp (config := { decide := true }) [upd_apply]
  rw [e30]
  refine hcont r' ?_ (cs_regs ?_)
  · rw [hr' 0#5 (by decide)]; simp (config := { decide := true }) [upd_apply]
  obtain ⟨a, b, c, d, e, f⟩ := h2328
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [hr' _ (by decide)]; simp (config := { decide := true }) [upd_apply, a, b, c, d, e, f])

end AesGcm128.A

end
end

section
section
/-! # The frame of the `gcm128` encryption functions on their refusal path -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcm128.A

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebianAll AesGcmDebian
variable {cpu : Arm64.V2.Cpu}

/-- Four saved pairs at offsets `0`, `16`, `32` and `o` of the frame at `T`. -/
def Cells4 (T : BitVec 64) (o : Nat) (a b c d e f g h : BitVec 64) : SepProp :=
  (T ↦₆₄ a) ∗ ((T + 8#64) ↦₆₄ b) ∗ ((T + 16#64) ↦₆₄ c) ∗ ((T + 24#64) ↦₆₄ d) ∗
  ((T + 32#64) ↦₆₄ e) ∗ ((T + 40#64) ↦₆₄ f) ∗ ((T + BitVec.ofNat 64 o) ↦₆₄ g) ∗
  ((T + BitVec.ofNat 64 o + 8#64) ↦₆₄ h)

def Rest4 (T : BitVec 64) (o P : Nat) : SepProp :=
  memRegion (T + 48#64) (o - 48) ∗ memRegion (T + BitVec.ofNat 64 (o + 16)) (P - o - 16)

theorem frame4 {m : Memory} {T : BitVec 64} {o P : Nat} {F : SepProp}
    (h : m ⊨ memRegion T P ∗ F) (h1 : 48 ≤ o) (h2 : o + 16 ≤ P) (hP : P < 2 ^ 32) :
    ∃ a b c d e f g i : BitVec 64, m ⊨ Cells4 T o a b c d e f g i ∗ Rest4 T o P ∗ F := by
  obtain ⟨g, i, h3⟩ := carve_pair h o (P - o - 16) (by omega) (by omega)
  have h4 := sat_sep_mono (Satisfies.of_eq h3 (Q := memRegion T o ∗
    (((T + BitVec.ofNat 64 o) ↦₆₄ g) ∗ ((T + BitVec.ofNat 64 (o + 8)) ↦₆₄ i) ∗
      memRegion (T + BitVec.ofNat 64 (o + 16)) (P - o - 16) ∗ F)) (by ac_rfl))
    (show memRegion T o ⊢ memRegion T 48 ∗ memRegion (T + BitVec.ofNat 64 48) (o - 48) from by
      have := memRegion_split T 48 (o - 48) (by omega)
      rwa [show 48 + (o - 48) = o by omega] at this)
  rw [sepConj_assoc] at h4
  obtain ⟨e, f, h5⟩ := carve_pair h4 32 0 (by omega) (by omega)
  rw [memRegion_zero, emp_sepConj] at h5
  obtain ⟨c, d, h6⟩ := carve_pair (a := T) (n := 32) (Satisfies.of_eq h5
    (Q := memRegion T 32 ∗ (((T + BitVec.ofNat 64 32) ↦₆₄ e) ∗
      ((T + BitVec.ofNat 64 (32 + 8)) ↦₆₄ f) ∗ memRegion (T + BitVec.ofNat 64 48) (o - 48) ∗
      ((T + BitVec.ofNat 64 o) ↦₆₄ g) ∗ ((T + BitVec.ofNat 64 (o + 8)) ↦₆₄ i) ∗
      memRegion (T + BitVec.ofNat 64 (o + 16)) (P - o - 16) ∗ F)) (by ac_rfl)) 16 0 (by omega)
    (by omega)
  rw [memRegion_zero, emp_sepConj] at h6
  obtain ⟨a, b, h7⟩ := carve_pair (a := T) (n := 16) (Satisfies.of_eq h6
    (Q := memRegion T 16 ∗ (((T + BitVec.ofNat 64 16) ↦₆₄ c) ∗
      ((T + BitVec.ofNat 64 (16 + 8)) ↦₆₄ d) ∗ ((T + BitVec.ofNat 64 32) ↦₆₄ e) ∗
      ((T + BitVec.ofNat 64 (32 + 8)) ↦₆₄ f) ∗ memRegion (T + BitVec.ofNat 64 48) (o - 48) ∗
      ((T + BitVec.ofNat 64 o) ↦₆₄ g) ∗ ((T + BitVec.ofNat 64 (o + 8)) ↦₆₄ i) ∗
      memRegion (T + BitVec.ofNat 64 (o + 16)) (P - o - 16) ∗ F)) (by ac_rfl)) 0 0 (by omega)
    (by omega)
  rw [memRegion_zero, emp_sepConj, memRegion_zero, emp_sepConj] at h7
  refine ⟨a, b, c, d, e, f, g, i, Satisfies.of_eq h7 ?_⟩
  have e8 : T + BitVec.ofNat 64 o + 8#64 = T + BitVec.ofNat 64 (o + 8) := add_add_ofNat _ _ _
  unfold Cells4 Rest4
  rw [e8]
  simp only [show T + BitVec.ofNat 64 0 = T from BitVec.add_zero T, Nat.zero_add, Nat.reduceAdd,
    BitVec.reduceOfNat, sepConj_assoc]
  ac_rfl

theorem unframe4 (T a b c d e f g i : BitVec 64) (o P : Nat) (h1 : 48 ≤ o) (h2 : o + 16 ≤ P)
    (hP : P < 2 ^ 32) : Cells4 T o a b c d e f g i ∗ Rest4 T o P ⊢ memRegion T P := by
  have p0 := uncarve_pair T a b 0 0 16 rfl (by omega)
  have p1 := uncarve_pair T c d 16 0 32 rfl (by omega)
  have p2 := uncarve_pair T e f 32 0 48 rfl (by omega)
  have p3 := uncarve_pair T g i o (P - o - 16) P (by omega) (by omega)
  have sp := memRegion_merge T (T + BitVec.ofNat 64 48) 48 (o - 48) rfl (by omega) (by omega)
  rw [show 48 + (o - 48) = o by omega] at sp
  simp only [memRegion_zero, emp_sepConj, sepConj_emp,
    show T + BitVec.ofNat 64 0 = T from BitVec.add_zero T, Nat.zero_add, Nat.reduceAdd] at p0 p1 p2
  have e8 : T + BitVec.ofNat 64 o + 8#64 = T + BitVec.ofNat 64 (o + 8) := add_add_ofNat _ _ _
  unfold Cells4 Rest4
  rw [e8]
  have q1 : (T ↦₆₄ a) ∗ ((T + 8#64) ↦₆₄ b) ∗ ((T + 16#64) ↦₆₄ c) ∗ ((T + 24#64) ↦₆₄ d) ∗
      ((T + 32#64) ↦₆₄ e) ∗ ((T + 40#64) ↦₆₄ f) ⊢ memRegion T 48 := by
    refine Entails.trans (Entails.of_eq (Q := (((T + 32#64) ↦₆₄ e) ∗ ((T + 40#64) ↦₆₄ f) ∗
      (((T + 16#64) ↦₆₄ c) ∗ ((T + 24#64) ↦₆₄ d) ∗ ((T ↦₆₄ a) ∗ ((T + 8#64) ↦₆₄ b)))))
      (by ac_rfl)) ?_
    exact Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
      (Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) p0)) p1))) p2
  refine Entails.trans (Entails.of_eq (Q := (((T + BitVec.ofNat 64 o) ↦₆₄ g) ∗
    ((T + BitVec.ofNat 64 (o + 8)) ↦₆₄ i) ∗
    ((((T ↦₆₄ a) ∗ ((T + 8#64) ↦₆₄ b) ∗ ((T + 16#64) ↦₆₄ c) ∗ ((T + 24#64) ↦₆₄ d) ∗
      ((T + 32#64) ↦₆₄ e) ∗ ((T + 40#64) ↦₆₄ f)) ∗ memRegion (T + 48#64) (o - 48))) ∗
    memRegion (T + BitVec.ofNat 64 (o + 16)) (P - o - 16))) (by simp only [sepConj_assoc]; ac_rfl)) ?_
  exact Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
    (sepConj_mono (Entails.trans (sepConj_mono q1 (Entails.refl _)) sp) (Entails.refl _)))) p3

/-- The refusal epilogue: three pairs and the frame record, `autiasp`, zeroed registers, `ret`. -/
def epiI (o4 : BitVec 64) (ra rb : BitVec 5) (P : BitVec 64) (ks : List (BitVec 5)) : List Instr :=
  [.ldp .W64 false (.gpr 19#5) (.gpr 20#5) (.Offset .sp 0x10#64),
   .ldp .W64 false (.gpr 21#5) (.gpr 22#5) (.Offset .sp 0x20#64),
   .ldp .W64 false (.gpr ra) (.gpr rb) (.Offset .sp o4),
   .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp P),
   .hint 0x1d#7] ++ ks.map (fun k => .moveWide .W64 .MOVZ (.gpr k) 0x0000#16 0) ++
  [.ret (.gpr 30#5)]

theorem refuse_epilogue {pl : Placement} {ex : String → Option (State → State)}
    {s0 : State} (hrun : s0.status = .Running)
    {r0 r : BitVec 5 → BitVec 64} {T : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} {G : SepProp}
    (E o : Nat) (P : BitVec 64) (ra rb : BitVec 5) (ks : List (BitVec 5))
    (hra : ra ≠ 31#5) (hrb : rb ≠ 31#5)
    (hks : ∀ k ∈ ks, k ≠ 31#5 ∧ k ≠ 30#5 ∧ k ≠ 0#5 ∧ k.toNat < 19)
    (hf : ∀ i off ins, (epiI (BitVec.ofNat 64 o) ra rb P ks)[i]? = some ins → off = E + 4 * i →
      (AesGcmAllFw.P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some ins)
    (hal : T &&& 0b1111#64 = 0#64)
    (hm : m ⊨ Cells4 T o (r0 29#5) (r0 30#5) (r0 19#5) (r0 20#5) (r0 21#5) (r0 22#5) (r0 ra)
      (r0 rb) ∗ G)
    (hcont : ∀ r' : BitVec 5 → BitVec 64, r' 0#5 = r 0#5 →
      (∀ k : BitVec 5, k = 19#5 ∨ k = 20#5 ∨ k = 21#5 ∨ k = 22#5 ∨ k = 29#5 ∨ k = ra ∨ k = rb →
        r' k = r0 k) →
      (∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 29 → ¬(k = 19#5 ∨ k = 20#5 ∨ k = 21#5 ∨
        k = 22#5 ∨ k = ra ∨ k = rb) → r' k = r k) →
      Reach cpu (AesGcmAllFw.P pl ex) (mkS s0 (r0 30#5) r' (T + P) ps m v) Q)
    (hrab : (ra = 25#5 ∧ rb = 26#5) ∨ (ra = 27#5 ∧ rb = 28#5)) :
    Reach cpu (AesGcmAllFw.P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 E) r T ps m v) Q := by
  have e8 : ∀ k : Nat, T + BitVec.ofNat 64 k + 8#64 = T + BitVec.ofNat 64 (k + 8) :=
    fun k => add_add_ofNat _ _ _
  unfold Cells4 at hm
  simp only [sepConj_assoc] at hm
  have p1 := ldp_pair (a := T + 16#64) (b := T + 24#64) (u := r0 19#5) (w := r0 20#5)
    (F := (T ↦₆₄ r0 29#5) ∗ ((T + 8#64) ↦₆₄ r0 30#5) ∗ ((T + 32#64) ↦₆₄ r0 21#5) ∗
      ((T + 40#64) ↦₆₄ r0 22#5) ∗ ((T + BitVec.ofNat 64 o) ↦₆₄ r0 ra) ∗
      ((T + BitVec.ofNat 64 o + 8#64) ↦₆₄ r0 rb) ∗ G)
    (Satisfies.of_eq hm (by ac_rfl)) (by rw [BitVec.add_assoc]; rfl)
  have p2 := ldp_pair (a := T + 32#64) (b := T + 40#64) (u := r0 21#5) (w := r0 22#5)
    (F := (T ↦₆₄ r0 29#5) ∗ ((T + 8#64) ↦₆₄ r0 30#5) ∗ ((T + 16#64) ↦₆₄ r0 19#5) ∗
      ((T + 24#64) ↦₆₄ r0 20#5) ∗ ((T + BitVec.ofNat 64 o) ↦₆₄ r0 ra) ∗
      ((T + BitVec.ofNat 64 o + 8#64) ↦₆₄ r0 rb) ∗ G)
    (Satisfies.of_eq hm (by ac_rfl)) (by rw [BitVec.add_assoc]; rfl)
  have p3 := ldp_pair (a := T + BitVec.ofNat 64 o) (b := T + BitVec.ofNat 64 o + 8#64)
    (u := r0 ra) (w := r0 rb)
    (F := (T ↦₆₄ r0 29#5) ∗ ((T + 8#64) ↦₆₄ r0 30#5) ∗ ((T + 16#64) ↦₆₄ r0 19#5) ∗
      ((T + 24#64) ↦₆₄ r0 20#5) ∗ ((T + 32#64) ↦₆₄ r0 21#5) ∗ ((T + 40#64) ↦₆₄ r0 22#5) ∗ G)
    (Satisfies.of_eq hm (by ac_rfl)) rfl
  have p4 := ldp_pair (a := T) (b := T + 8#64) (u := r0 29#5) (w := r0 30#5)
    (F := ((T + 16#64) ↦₆₄ r0 19#5) ∗ ((T + 24#64) ↦₆₄ r0 20#5) ∗ ((T + 32#64) ↦₆₄ r0 21#5) ∗
      ((T + 40#64) ↦₆₄ r0 22#5) ∗ ((T + BitVec.ofNat 64 o) ↦₆₄ r0 ra) ∗
      ((T + BitVec.ofNat 64 o + 8#64) ↦₆₄ r0 rb) ∗ G)
    (Satisfies.of_eq hm (by ac_rfl)) rfl
  refine Reach.mk hrun (hf 0 E _ rfl (by omega)) ?_
  rw [ex_ldp64_sp _ _ (by decide) (by decide) _ hal p1.1 p1.2.1, p1.2.2.1, p1.2.2.2, pc4]
  refine Reach.mk hrun (hf 1 (E + 4) _ rfl (by omega)) ?_
  rw [ex_ldp64_sp _ _ (by decide) (by decide) _ hal p2.1 p2.2.1, p2.2.2.1, p2.2.2.2, pc4]
  refine Reach.mk hrun (hf 2 (E + 4 + 4) _ rfl (by omega)) ?_
  rw [ex_ldp64_sp _ _ hra hrb _ hal p3.1 p3.2.1, p3.2.2.1, p3.2.2.2, pc4]
  refine Reach.mk hrun (hf 3 (E + 4 + 4 + 4) _ rfl (by omega)) ?_
  rw [ex_ldp64_post_sp _ _ (by decide) (by decide) _ hal p4.1 p4.2.1, p4.2.2.1, p4.2.2.2, pc4]
  refine Reach.mk hrun (hf 4 (E + 4 + 4 + 4 + 4) _ rfl (by omega)) ?_
  rw [ex_hint, pc4]
  refine zero_run hrun ks _ _ (fun j hj => ?_) (fun r' hr' => ?_)
  · refine ⟨(hks _ (List.getElem_mem hj)).1, hf (5 + j) _ _ ?_ (by omega)⟩
    unfold epiI
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp)]
    simp [hj]
  refine Reach.mk hrun (hf (5 + ks.length) (E + 4 + 4 + 4 + 4 + 4 + 4 * ks.length)
    (.ret (.gpr 30#5)) ?_ (by omega)) ?_
  · unfold epiI
    have hl : ∀ l : List Instr, l.length = 5 + ks.length →
        (l ++ [Instr.ret (.gpr 30#5)])[5 + ks.length]? = some (.ret (.gpr 30#5)) := by
      intro l hl
      rw [List.getElem?_append_right (by omega), hl, Nat.sub_self]; rfl
    exact hl _ (by simp; omega)
  rw [ex_ret]
  have nk : ∀ k : BitVec 5, (k = 30#5 ∨ k = 0#5 ∨ 19 ≤ k.toNat) → k ∉ ks := by
    intro k hk hmem
    obtain ⟨_, h30, h0, hlt⟩ := hks k hmem
    rcases hk with h | h | h
    · exact h30 h
    · exact h0 h
    · omega
  have e30 : r' 30#5 = r0 30#5 := by
    rw [hr' 30#5 (nk _ (Or.inl rfl))]; simp (config := { decide := true }) [upd_apply]
  rw [e30]
  refine hcont r' ?_ ?_ ?_
  · rw [hr' 0#5 (nk _ (Or.inr (Or.inl rfl)))]
    rcases hrab with ⟨a, b⟩ | ⟨a, b⟩ <;> subst a b <;>
      simp (config := { decide := true }) [upd_apply]
  · intro k hk
    rcases hrab with ⟨a, b⟩ | ⟨a, b⟩ <;> subst a b <;>
      rcases hk with h | h | h | h | h | h | h <;> subst h <;>
      (rw [hr' _ (nk _ (Or.inr (Or.inr (by decide))))]; simp (config := { decide := true }) [upd_apply])
  · intro k h1 h2 hne
    simp only [not_or] at hne
    obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hne
    rw [hr' k (nk _ (Or.inr (Or.inr h1)))]
    have n29 : k ≠ 29#5 := by intro e; subst e; simp at h2
    have n30 : k ≠ 30#5 := by intro e; subst e; simp at h2
    simp only [upd_apply, if_neg n1, if_neg n2, if_neg n3, if_neg n4, if_neg n5, if_neg n6,
      if_neg n29, if_neg n30]

end AesGcm128.A

end
end

section
section
/-! # The message-limit refusals of the four encryption and decryption functions (generated) -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcm128.A

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebianAll AesGcmDebian
variable {cpu : Arm64.V2.Cpu}

theorem rep_len56 {cfg : GcmCfg} {pl : Placement} {ctx ks : BitVec 64} {cb : List (BitVec 8)}
    {key iv A : List (BitVec 8)} {ct : Option (List (BitVec 8))}
    (h : gcmRepAll cfg pl ctx ks cb ⟨key, some iv, A, ct⟩) : uAt 8 cb 56 = (ct.getD []).length := by
  unfold gcmRepAll at h
  exact h.2.2.2.2.2.1


def I_enc0 : List Instr :=
  [.hint 0x19#7,
   .stp .W64 (.gpr 0x1d#5) (.gpr 0x1e#5) (.PreIndex .sp 0xffffffffffffff50#64),
   .addSubImm .W64 .ADD (.gpr 0x1d#5) .sp 0x000#12 false,
   .stp .W64 (.gpr 0x13#5) (.gpr 0x14#5) (.Offset .sp 0x0000000000000010#64),
   .stp .W64 (.gpr 0x15#5) (.gpr 0x16#5) (.Offset .sp 0x0000000000000020#64),
   .stp .W64 (.gpr 0x1b#5) (.gpr 0x1c#5) (.Offset .sp 0x0000000000000050#64),
   .logicalShift .W64 .ORR (.gpr 0x1b#5) .xzr (.gpr 0x00#5) .LSL 0,
   .logicalShift .W64 .ORR (.gpr 0x1c#5) .xzr (.gpr 0x01#5) .LSL 0,
   .ldp .W64 false (.gpr 0x14#5) (.gpr 0x15#5) (.Offset (.gpr 0x00#5) 0x0000000000000180#64),
   .logicalImm .W64 .ORR (.gpr 0x01#5) .xzr 0x0000000fffffffe0#64,
   .ldr .W64 .X64 false (.gpr 0x00#5) (.Offset (.gpr 0x00#5) 0x0000000000000038#64),
   .addSubShift .W64 .ADDS (.gpr 0x00#5) (.gpr 0x00#5) (.gpr 0x03#5) .LSL 0,
   .condCompareReg .W64 true (.gpr 0x00#5) (.gpr 0x01#5) 0x2#4 .CC,
   .bCond .HI 0x0000000000000388#64,
   .stp .W64 (.gpr 0x17#5) (.gpr 0x18#5) (.Offset .sp 0x0000000000000030#64)]


theorem nr_enc0 : noRel 59840 (4 * W_enc0.length) = true := by unfold noRel; decide +kernel
theorem nr_encT : noRel 60796 (4 * W_encT.length) = true := by unfold noRel; decide +kernel
theorem nr_encE : noRel 59960 (4 * W_encE.length) = true := by unfold noRel; decide +kernel

theorem dc_enc0 : W_enc0.map decode = I_enc0.map some := by rfl
def I_encT : List Instr := [.moveWide .W32 .MOVN (.gpr 0#5) 0x0000#16 0, .b 0xfffffffffffffcb8#64]
theorem dc_encT : W_encT.map decode = I_encT.map some := by rfl
theorem dc_encE : W_encE.map decode =
    (epiI 0x50#64 27#5 28#5 0xb0#64 [1#5, 2#5, 3#5, 4#5, 6#5, 7#5, 8#5, 9#5, 10#5, 16#5, 17#5]).map some := by rfl

theorem enc_refuse :
    publicOk "CRYPTO_gcm128_encrypt" (AesGcmDebianAll.gcmCryptLongSpec 256 gcmRepAll) := by
  have hsym : lookup "CRYPTO_gcm128_encrypt" opensslDebianAesGcmAllText.symbols = some 59840 := by
    decide +kernel
  refine publicOk_of 59840 (by unfold opensslDebianAesGcmAllLib; decide +kernel) hsym (mem_of_lookup hsym) ?_
  intro cpu pl ex hE x R s0 hpc hrun hpre hal hCL
  obtain ⟨cfg, kp, cb, key, iv, A, ct⟩ := x
  have e0 : s0.readReg64 .x0 = s0.regs.regs 0#5 := rfl
  have e3 : s0.readReg64 .x3 = s0.regs.regs 3#5 := rfl
  simp only [AesGcmDebianAll.gcmCryptLongSpec, e0, e3, sepConj_assoc] at hpre
  rw [sat_pure_sep] at hpre
  obtain ⟨⟨hcb, hR, hlim⟩, hpre⟩ := hpre
  have hP := placeable hE
  have hlen : uAt 8 cb 56 = (ct.getD []).length := rep_len56 hR
  refine reach_entry hpc ?_
  generalize hr : s0.regs.regs = r at *
  generalize hsp : s0.sp = sp at *
  generalize hvr : s0.vregs.regs = v0 at *
  generalize s0.pstate = ps0
  -- the frame
  have hT : ∃ T : BitVec 64, T = sp - BitVec.ofNat 64 176 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ := hT
  have hTal : T &&& 0b1111#64 = 0#64 := by
    rw [hT]; exact al16_sub _ 176 (by decide) (by decide) hal
  have hm0 : s0.mem ⊨ memRegion (sp - BitVec.ofNat 64 256) 256 ∗ ((r 0#5 ↦ₛ cb) ∗
      roData pl ∗ R) :=
    Satisfies.of_eq hpre (by simp only [stackFrame, hsp]; ac_rfl)
  have eT : sp - BitVec.ofNat 64 256 + BitVec.ofNat 64 80 = T := by rw [hT]; bv_omega
  have hm1 := sat_sep_mono hm0 (memRegion_split (sp - BitVec.ofNat 64 256) 80 176 (by omega))
  rw [eT, sepConj_assoc] at hm1
  have hm2 : s0.mem ⊨ memRegion T 176 ∗ (memRegion (sp - BitVec.ofNat 64 256) 80 ∗
      (r 0#5 ↦ₛ cb) ∗ roData pl ∗ R) :=
    Satisfies.of_eq hm1 (by ac_rfl)
  obtain ⟨a, b, c, d, e, f, g, h, h0⟩ := frame4 (o := 80) hm2 (by omega) (by omega) (by omega)
  generalize hG : Rest4 T 80 176 ∗ memRegion (sp - BitVec.ofNat 64 256) 80 ∗
      (r 0#5 ↦ₛ cb) ∗ roData pl ∗ R = G at h0
  unfold Cells4 at h0
  simp only [sepConj_assoc, BitVec.reduceOfNat] at h0

  -- 0
  refine Reach.mk hrun (fetch_list hP hCL sl_enc0 nr_enc0 dc_enc0 (by decide) 0 59840 _ rfl (by rfl)) ?_
  rw [ex_hint, pc4]
  -- 1
  have s1 := stp_pair (a := T) (b := (T + 8#64)) (u := a) (w := b)
    (F := ((T + 16#64) ↦₆₄ c) ∗ ((T + 24#64) ↦₆₄ d) ∗ ((T + 32#64) ↦₆₄ e) ∗ ((T + 40#64) ↦₆₄ f) ∗ ((T + 80#64) ↦₆₄ g) ∗ ((T + 80#64 + 8#64) ↦₆₄ h) ∗ G)
    (Satisfies.of_eq h0 (by ac_rfl)) (by first | rfl | (rw [BitVec.add_assoc]; rfl)) (r 29#5) (r 30#5)
  refine Reach.mkC hrun hCL (fetch_list hP hCL sl_enc0 nr_enc0 dc_enc0 (by decide) 1 59844 _ rfl (by rfl)) ?_
  have eP : sp + 0xffffffffffffff50#64 = T := by rw [hT]; bv_omega
  rw [ex_stp64_pre_sp _ _ (by decide) (by decide) _ hal (by rw [eP]; exact s1.1)
    (by rw [eP]; exact s1.2.1), eP, pc4]
  intro hCL1
  simp only [mkS_mem] at hCL1
  have h101 := s1.2.2
  generalize (Memory.write64 (Memory.write64 _ T _) (T + 8#64) _) = m1 at h101 hCL1 ⊢
  -- 2
  refine Reach.mk hrun (fetch_list hP hCL1 sl_enc0 nr_enc0 dc_enc0 (by decide) 2 59848 _ rfl (by rfl)) ?_
  rw [ex_add_gpr_sp _ (by decide), pc4]
  -- 3
  have s3 := stp_pair (a := (T + 16#64)) (b := (T + 24#64)) (u := c) (w := d)
    (F := (T ↦₆₄ (r 29#5)) ∗ ((T + 8#64) ↦₆₄ (r 30#5)) ∗ ((T + 32#64) ↦₆₄ e) ∗ ((T + 40#64) ↦₆₄ f) ∗ ((T + 80#64) ↦₆₄ g) ∗ ((T + 80#64 + 8#64) ↦₆₄ h) ∗ G)
    (Satisfies.of_eq h101 (by ac_rfl)) (by first | rfl | (rw [BitVec.add_assoc]; rfl)) (r 19#5) (r 20#5)
  refine Reach.mkC hrun hCL1 (fetch_list hP hCL1 sl_enc0 nr_enc0 dc_enc0 (by decide) 3 59852 _ rfl (by rfl)) ?_
  rw [ex_stp64_sp _ _ (by decide) (by decide) _ hTal s3.1 s3.2.1]
  simp (config := { decide := true }) only [pc4, upd_apply, if_false, if_true]
  intro hCL3
  simp only [mkS_mem] at hCL3
  have h103 := s3.2.2
  generalize (Memory.write64 (Memory.write64 _ (T + 16#64) _) ((T + 16#64) + 8#64) _) = m3 at h103 hCL3 ⊢
  -- 4
  have s4 := stp_pair (a := (T + 32#64)) (b := (T + 40#64)) (u := e) (w := f)
    (F := (T ↦₆₄ (r 29#5)) ∗ ((T + 8#64) ↦₆₄ (r 30#5)) ∗ ((T + 16#64) ↦₆₄ (r 19#5)) ∗ ((T + 24#64) ↦₆₄ (r 20#5)) ∗ ((T + 80#64) ↦₆₄ g) ∗ ((T + 80#64 + 8#64) ↦₆₄ h) ∗ G)
    (Satisfies.of_eq h103 (by ac_rfl)) (by first | rfl | (rw [BitVec.add_assoc]; rfl)) (r 21#5) (r 22#5)
  refine Reach.mkC hrun hCL3 (fetch_list hP hCL3 sl_enc0 nr_enc0 dc_enc0 (by decide) 4 59856 _ rfl (by rfl)) ?_
  rw [ex_stp64_sp _ _ (by decide) (by decide) _ hTal s4.1 s4.2.1]
  simp (config := { decide := true }) only [pc4, upd_apply, if_false, if_true]
  intro hCL4
  simp only [mkS_mem] at hCL4
  have h104 := s4.2.2
  generalize (Memory.write64 (Memory.write64 _ (T + 32#64) _) ((T + 32#64) + 8#64) _) = m4 at h104 hCL4 ⊢
  -- 5
  have s5 := stp_pair (a := (T + 80#64)) (b := (T + 80#64 + 8#64)) (u := g) (w := h)
    (F := (T ↦₆₄ (r 29#5)) ∗ ((T + 8#64) ↦₆₄ (r 30#5)) ∗ ((T + 16#64) ↦₆₄ (r 19#5)) ∗ ((T + 24#64) ↦₆₄ (r 20#5)) ∗ ((T + 32#64) ↦₆₄ (r 21#5)) ∗ ((T + 40#64) ↦₆₄ (r 22#5)) ∗ G)
    (Satisfies.of_eq h104 (by ac_rfl)) (by first | rfl | (rw [BitVec.add_assoc]; rfl)) (r 27#5) (r 28#5)
  refine Reach.mkC hrun hCL4 (fetch_list hP hCL4 sl_enc0 nr_enc0 dc_enc0 (by decide) 5 59860 _ rfl (by rfl)) ?_
  rw [ex_stp64_sp _ _ (by decide) (by decide) _ hTal s5.1 s5.2.1]
  simp (config := { decide := true }) only [pc4, upd_apply, if_false, if_true]
  intro hCL5
  simp only [mkS_mem] at hCL5
  have h105 := s5.2.2
  generalize (Memory.write64 (Memory.write64 _ (T + 80#64) _) ((T + 80#64) + 8#64) _) = m5 at h105 hCL5 ⊢
  -- 6
  refine Reach.mk hrun (fetch_list hP hCL5 sl_enc0 nr_enc0 dc_enc0 (by decide) 6 59864 _ rfl (by rfl)) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  -- 7
  refine Reach.mk hrun (fetch_list hP hCL5 sl_enc0 nr_enc0 dc_enc0 (by decide) 7 59868 _ rfl (by rfl)) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  -- 8
  have rd8 := readable_of_rw (Satisfies.of_eq h105 (Q := (r 0#5 ↦ₛ cb) ∗ ((T ↦₆₄ (r 29#5)) ∗ ((T + 8#64) ↦₆₄ (r 30#5)) ∗ ((T + 16#64) ↦₆₄ (r 19#5)) ∗ ((T + 24#64) ↦₆₄ (r 20#5)) ∗ ((T + 32#64) ↦₆₄ (r 21#5)) ∗ ((T + 40#64) ↦₆₄ (r 22#5)) ∗ ((T + 80#64) ↦₆₄ (r 27#5)) ∗ ((T + 80#64 + 8#64) ↦₆₄ (r 28#5)) ∗ Rest4 T 80 176 ∗
      memRegion (sp - BitVec.ofNat 64 256) 80 ∗ roData pl ∗ R))
      (by rw [← hG]; ac_rfl))
  have c1 := canRead_slice rd8 384 8 (by omega)
  have c2 := canRead_slice rd8 392 8 (by omega)
  refine Reach.mk hrun (fetch_list hP hCL5 sl_enc0 nr_enc0 dc_enc0 (by decide) 8 59872 _ rfl (by rfl)) ?_
  rw [ex_ldp64_gpr _ _ _ (by decide) (by decide) (by decide) _
    (by simp (config := { decide := true }) only [upd_apply, if_false, if_true]; exact c1)
    (by simp (config := { decide := true }) only [upd_apply, if_false, if_true, BitVec.add_assoc, BitVec.reduceAdd]; exact c2), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  generalize Memory.read64 _ (r 0#5 + 0x180#64) = u8
  generalize Memory.read64 _ (r 0#5 + 0x180#64 + 8#64) = w8
  -- 9
  refine Reach.mk hrun (fetch_list hP hCL5 sl_enc0 nr_enc0 dc_enc0 (by decide) 9 59876 _ rfl (by rfl)) ?_
  rw [ex_orr_imm_xzr _ (by decide), pc4]
  -- 10
  have rd10 := readable_of_rw (Satisfies.of_eq h105 (Q := (r 0#5 ↦ₛ cb) ∗ ((T ↦₆₄ (r 29#5)) ∗ ((T + 8#64) ↦₆₄ (r 30#5)) ∗ ((T + 16#64) ↦₆₄ (r 19#5)) ∗ ((T + 24#64) ↦₆₄ (r 20#5)) ∗ ((T + 32#64) ↦₆₄ (r 21#5)) ∗ ((T + 40#64) ↦₆₄ (r 22#5)) ∗ ((T + 80#64) ↦₆₄ (r 27#5)) ∗ ((T + 80#64 + 8#64) ↦₆₄ (r 28#5)) ∗ Rest4 T 80 176 ∗
      memRegion (sp - BitVec.ofNat 64 256) 80 ∗ roData pl ∗ R))
      (by rw [← hG]; ac_rfl))
  have c1 := canRead_slice rd10 56 8 (by omega)
  have hv := read64_uAt rd10 56 (by omega)
  refine Reach.mk hrun (fetch_list hP hCL5 sl_enc0 nr_enc0 dc_enc0 (by decide) 10 59880 _ rfl (by rfl)) ?_
  rw [ex_ldr64_gpr _ _ (by decide) (by decide) _
    (by simp (config := { decide := true }) only [upd_apply, if_false, if_true]; exact c1), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  rw [show (0x38#64 : BitVec 64) = BitVec.ofNat 64 56 from rfl]
  generalize Memory.read64 _ (r 0#5 + BitVec.ofNat 64 56) = len at hv ⊢
  -- 11
  refine Reach.mk hrun (fetch_list hP hCL5 sl_enc0 nr_enc0 dc_enc0 (by decide) 11 59884 _ rfl (by rfl)) ?_
  rw [ex_adds _ _ _ (by decide) (by decide) (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  -- 12
  refine Reach.mk hrun (fetch_list hP hCL5 sl_enc0 nr_enc0 dc_enc0 (by decide) 12 59888 _ rfl (by rfl)) ?_
  rw [ex_ccmpR _ _ (by decide) (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  -- 13
  refine Reach.mk hrun (fetch_list hP hCL5 sl_enc0 nr_enc0 dc_enc0 (by decide) 13 59892 _ rfl (by rfl)) ?_
  rw [ex_bcond, hi_limit, if_pos (by
      rw [decide_eq_true_eq, hv, hlen]
      show 68719476704 < _
      simpa using hlim),
    br_to _ _ _ 60796 (by rfl)]
  -- mov w0, #-1; b
  refine Reach.mk hrun (fetch_list hP hCL5 sl_encT nr_encT dc_encT (by decide) 0 60796 _ rfl (by rfl)) ?_
  rw [ex_movn32 _ (by decide), pc4]
  refine Reach.mk hrun (fetch_list hP hCL5 sl_encT nr_encT dc_encT (by decide) 1 _ _ rfl (by rfl)) ?_
  rw [ex_b, br_to _ _ _ 59960 (by rfl)]
  refine refuse_epilogue hrun (r0 := r) (G := G) 59960 80 0xb0#64 27#5 28#5 [1#5, 2#5, 3#5, 4#5, 6#5, 7#5, 8#5, 9#5, 10#5, 16#5, 17#5]
    (by decide) (by decide) (by decide)
    (fun i off ins hi ho => fetch_list hP hCL5 sl_encE nr_encE dc_encE (by decide) i off ins hi ho)
    hTal (Satisfies.of_eq h105 (by unfold Cells4; simp only [BitVec.reduceOfNat, sepConj_assoc]; try ac_rfl))
    (fun r' h0' hsav hrest => ?_) (by decide)
  have esp : T + 0xb0#64 = sp := by rw [hT]; exact BitVec.sub_add_cancel _ _
  rw [esp]
  refine Reach.done (done_of_mkS hrun (by rw [hr]) hsp.symm ?_ ?_ ?_)
  · intro k h1 h2
    rw [hr]
    by_cases hk : k = 19#5 ∨ k = 20#5 ∨ k = 21#5 ∨ k = 22#5 ∨ k = 29#5 ∨ k = 27#5 ∨ k = 28#5
    · exact hsav k hk
    · have n29 : k ≠ 29#5 := fun e => hk (by tauto)
      have : k.toNat < 29 := by
        have : k.toNat ≠ 29 := fun e => n29 (BitVec.eq_of_toNat_eq e)
        omega
      rw [hrest k h1 this (fun h => hk (by tauto))]
      have ne : ∀ j : BitVec 5, (j = 0#5 ∨ j = 1#5 ∨ j = 7#5 ∨ j = 19#5 ∨ j = 20#5 ∨ j = 21#5 ∨
          j = 22#5 ∨ j = 29#5 ∨ j = 27#5 ∨ j = 28#5) → k ≠ j := by
        intro j hj e
        subst e
        rcases hj with h | h | h | h | h | h | h | h | h | h
        · subst h; simp at h1
        · subst h; simp at h1
        · subst h; simp at h1
        all_goals exact hk (by tauto)
      simp only [upd_apply, if_neg (ne 0#5 (by decide)), if_neg (ne 1#5 (by decide)),
        if_neg (ne 7#5 (by decide)), if_neg (ne 19#5 (by decide)), if_neg (ne 20#5 (by decide)),
        if_neg (ne 21#5 (by decide)), if_neg (ne 22#5 (by decide)), if_neg (ne 29#5 (by decide)),
        if_neg (ne 27#5 (by decide)), if_neg (ne 28#5 (by decide))]
  · intro k _ _; rw [hvr]
  simp only [AesGcmDebianAll.gcmCryptLongSpec, e0, sepConj_assoc]
  rw [sat_pure_sep]
  refine ⟨?_, ?_⟩
  · simp [State.readReg32, Reg.x0, h0', upd_apply]
  have hback : Cells4 T 80 (r 29#5) (r 30#5) (r 19#5) (r 20#5) (r 21#5) (r 22#5) (r 27#5) (r 28#5) ∗ Rest4 T 80 176 ∗
      memRegion (sp - BitVec.ofNat 64 256) 80 ⊢ memRegion (sp - BitVec.ofNat 64 256) 256 := by
    rw [← sepConj_assoc]
    refine Entails.trans (sepConj_mono (unframe4 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega))
      (Entails.refl _)) ?_
    rw [sepConj_comm]
    exact memRegion_merge _ _ 80 176 eT.symm (by omega) (by omega)
  have hfin := sat_sep_mono (Satisfies.of_eq h105 (Q := (Cells4 T 80 (r 29#5) (r 30#5) (r 19#5) (r 20#5) (r 21#5) (r 22#5) (r 27#5) (r 28#5) ∗ Rest4 T 80 176 ∗
      memRegion (sp - BitVec.ofNat 64 256) 80) ∗ ((r 0#5 ↦ₛ cb) ∗
      roData pl ∗ R))
    (by rw [← hG]; unfold Cells4; simp only [BitVec.reduceOfNat, sepConj_assoc]; try ac_rfl)) hback
  exact Satisfies.of_eq hfin (by simp only [stackFrame, hsp, mkS_mem]; ac_rfl)

def I_dec0 : List Instr :=
  [.hint 0x19#7,
   .stp .W64 (.gpr 0x1d#5) (.gpr 0x1e#5) (.PreIndex .sp 0xffffffffffffff70#64),
   .logicalShift .W64 .ORR (.gpr 0x07#5) .xzr (.gpr 0x01#5) .LSL 0,
   .logicalImm .W64 .ORR (.gpr 0x01#5) .xzr 0x0000000fffffffe0#64,
   .addSubImm .W64 .ADD (.gpr 0x1d#5) .sp 0x000#12 false,
   .stp .W64 (.gpr 0x13#5) (.gpr 0x14#5) (.Offset .sp 0x0000000000000010#64),
   .stp .W64 (.gpr 0x15#5) (.gpr 0x16#5) (.Offset .sp 0x0000000000000020#64),
   .stp .W64 (.gpr 0x1b#5) (.gpr 0x1c#5) (.Offset .sp 0x0000000000000050#64),
   .logicalShift .W64 .ORR (.gpr 0x1b#5) .xzr (.gpr 0x00#5) .LSL 0,
   .ldp .W64 false (.gpr 0x14#5) (.gpr 0x15#5) (.Offset (.gpr 0x00#5) 0x0000000000000180#64),
   .ldr .W64 .X64 false (.gpr 0x00#5) (.Offset (.gpr 0x00#5) 0x0000000000000038#64),
   .addSubShift .W64 .ADDS (.gpr 0x00#5) (.gpr 0x00#5) (.gpr 0x03#5) .LSL 0,
   .condCompareReg .W64 true (.gpr 0x00#5) (.gpr 0x01#5) 0x2#4 .CC,
   .bCond .HI 0x00000000000003a4#64]


theorem nr_dec0 : noRel 60804 (4 * W_dec0.length) = true := by unfold noRel; decide +kernel
theorem nr_decT : noRel 61788 (4 * W_decT.length) = true := by unfold noRel; decide +kernel
theorem nr_decE : noRel 60924 (4 * W_decE.length) = true := by unfold noRel; decide +kernel

theorem dc_dec0 : W_dec0.map decode = I_dec0.map some := by rfl
def I_decT : List Instr := [.moveWide .W32 .MOVN (.gpr 0#5) 0x0000#16 0, .b 0xfffffffffffffc9c#64]
theorem dc_decT : W_decT.map decode = I_decT.map some := by rfl
theorem dc_decE : W_decE.map decode =
    (epiI 0x50#64 27#5 28#5 0x90#64 [1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 16#5, 17#5]).map some := by rfl

theorem dec_refuse :
    publicOk "CRYPTO_gcm128_decrypt" (AesGcmDebianAll.gcmCryptLongSpec 224 gcmRepAll) := by
  have hsym : lookup "CRYPTO_gcm128_decrypt" opensslDebianAesGcmAllText.symbols = some 60804 := by
    decide +kernel
  refine publicOk_of 60804 (by unfold opensslDebianAesGcmAllLib; decide +kernel) hsym (mem_of_lookup hsym) ?_
  intro cpu pl ex hE x R s0 hpc hrun hpre hal hCL
  obtain ⟨cfg, kp, cb, key, iv, A, ct⟩ := x
  have e0 : s0.readReg64 .x0 = s0.regs.regs 0#5 := rfl
  have e3 : s0.readReg64 .x3 = s0.regs.regs 3#5 := rfl
  simp only [AesGcmDebianAll.gcmCryptLongSpec, e0, e3, sepConj_assoc] at hpre
  rw [sat_pure_sep] at hpre
  obtain ⟨⟨hcb, hR, hlim⟩, hpre⟩ := hpre
  have hP := placeable hE
  have hlen : uAt 8 cb 56 = (ct.getD []).length := rep_len56 hR
  refine reach_entry hpc ?_
  generalize hr : s0.regs.regs = r at *
  generalize hsp : s0.sp = sp at *
  generalize hvr : s0.vregs.regs = v0 at *
  generalize s0.pstate = ps0
  -- the frame
  have hT : ∃ T : BitVec 64, T = sp - BitVec.ofNat 64 144 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ := hT
  have hTal : T &&& 0b1111#64 = 0#64 := by
    rw [hT]; exact al16_sub _ 144 (by decide) (by decide) hal
  have hm0 : s0.mem ⊨ memRegion (sp - BitVec.ofNat 64 224) 224 ∗ ((r 0#5 ↦ₛ cb) ∗
      roData pl ∗ R) :=
    Satisfies.of_eq hpre (by simp only [stackFrame, hsp]; ac_rfl)
  have eT : sp - BitVec.ofNat 64 224 + BitVec.ofNat 64 80 = T := by rw [hT]; bv_omega
  have hm1 := sat_sep_mono hm0 (memRegion_split (sp - BitVec.ofNat 64 224) 80 144 (by omega))
  rw [eT, sepConj_assoc] at hm1
  have hm2 : s0.mem ⊨ memRegion T 144 ∗ (memRegion (sp - BitVec.ofNat 64 224) 80 ∗
      (r 0#5 ↦ₛ cb) ∗ roData pl ∗ R) :=
    Satisfies.of_eq hm1 (by ac_rfl)
  obtain ⟨a, b, c, d, e, f, g, h, h0⟩ := frame4 (o := 80) hm2 (by omega) (by omega) (by omega)
  generalize hG : Rest4 T 80 144 ∗ memRegion (sp - BitVec.ofNat 64 224) 80 ∗
      (r 0#5 ↦ₛ cb) ∗ roData pl ∗ R = G at h0
  unfold Cells4 at h0
  simp only [sepConj_assoc, BitVec.reduceOfNat] at h0

  -- 0
  refine Reach.mk hrun (fetch_list hP hCL sl_dec0 nr_dec0 dc_dec0 (by decide) 0 60804 _ rfl (by rfl)) ?_
  rw [ex_hint, pc4]
  -- 1
  have s1 := stp_pair (a := T) (b := (T + 8#64)) (u := a) (w := b)
    (F := ((T + 16#64) ↦₆₄ c) ∗ ((T + 24#64) ↦₆₄ d) ∗ ((T + 32#64) ↦₆₄ e) ∗ ((T + 40#64) ↦₆₄ f) ∗ ((T + 80#64) ↦₆₄ g) ∗ ((T + 80#64 + 8#64) ↦₆₄ h) ∗ G)
    (Satisfies.of_eq h0 (by ac_rfl)) (by first | rfl | (rw [BitVec.add_assoc]; rfl)) (r 29#5) (r 30#5)
  refine Reach.mkC hrun hCL (fetch_list hP hCL sl_dec0 nr_dec0 dc_dec0 (by decide) 1 60808 _ rfl (by rfl)) ?_
  have eP : sp + 0xffffffffffffff70#64 = T := by rw [hT]; bv_omega
  rw [ex_stp64_pre_sp _ _ (by decide) (by decide) _ hal (by rw [eP]; exact s1.1)
    (by rw [eP]; exact s1.2.1), eP, pc4]
  intro hCL1
  simp only [mkS_mem] at hCL1
  have h101 := s1.2.2
  generalize (Memory.write64 (Memory.write64 _ T _) (T + 8#64) _) = m1 at h101 hCL1 ⊢
  -- 2
  refine Reach.mk hrun (fetch_list hP hCL1 sl_dec0 nr_dec0 dc_dec0 (by decide) 2 60812 _ rfl (by rfl)) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  -- 3
  refine Reach.mk hrun (fetch_list hP hCL1 sl_dec0 nr_dec0 dc_dec0 (by decide) 3 60816 _ rfl (by rfl)) ?_
  rw [ex_orr_imm_xzr _ (by decide), pc4]
  -- 4
  refine Reach.mk hrun (fetch_list hP hCL1 sl_dec0 nr_dec0 dc_dec0 (by decide) 4 60820 _ rfl (by rfl)) ?_
  rw [ex_add_gpr_sp _ (by decide), pc4]
  -- 5
  have s5 := stp_pair (a := (T + 16#64)) (b := (T + 24#64)) (u := c) (w := d)
    (F := (T ↦₆₄ (r 29#5)) ∗ ((T + 8#64) ↦₆₄ (r 30#5)) ∗ ((T + 32#64) ↦₆₄ e) ∗ ((T + 40#64) ↦₆₄ f) ∗ ((T + 80#64) ↦₆₄ g) ∗ ((T + 80#64 + 8#64) ↦₆₄ h) ∗ G)
    (Satisfies.of_eq h101 (by ac_rfl)) (by first | rfl | (rw [BitVec.add_assoc]; rfl)) (r 19#5) (r 20#5)
  refine Reach.mkC hrun hCL1 (fetch_list hP hCL1 sl_dec0 nr_dec0 dc_dec0 (by decide) 5 60824 _ rfl (by rfl)) ?_
  rw [ex_stp64_sp _ _ (by decide) (by decide) _ hTal s5.1 s5.2.1]
  simp (config := { decide := true }) only [pc4, upd_apply, if_false, if_true]
  intro hCL5
  simp only [mkS_mem] at hCL5
  have h105 := s5.2.2
  generalize (Memory.write64 (Memory.write64 _ (T + 16#64) _) ((T + 16#64) + 8#64) _) = m5 at h105 hCL5 ⊢
  -- 6
  have s6 := stp_pair (a := (T + 32#64)) (b := (T + 40#64)) (u := e) (w := f)
    (F := (T ↦₆₄ (r 29#5)) ∗ ((T + 8#64) ↦₆₄ (r 30#5)) ∗ ((T + 16#64) ↦₆₄ (r 19#5)) ∗ ((T + 24#64) ↦₆₄ (r 20#5)) ∗ ((T + 80#64) ↦₆₄ g) ∗ ((T + 80#64 + 8#64) ↦₆₄ h) ∗ G)
    (Satisfies.of_eq h105 (by ac_rfl)) (by first | rfl | (rw [BitVec.add_assoc]; rfl)) (r 21#5) (r 22#5)
  refine Reach.mkC hrun hCL5 (fetch_list hP hCL5 sl_dec0 nr_dec0 dc_dec0 (by decide) 6 60828 _ rfl (by rfl)) ?_
  rw [ex_stp64_sp _ _ (by decide) (by decide) _ hTal s6.1 s6.2.1]
  simp (config := { decide := true }) only [pc4, upd_apply, if_false, if_true]
  intro hCL6
  simp only [mkS_mem] at hCL6
  have h106 := s6.2.2
  generalize (Memory.write64 (Memory.write64 _ (T + 32#64) _) ((T + 32#64) + 8#64) _) = m6 at h106 hCL6 ⊢
  -- 7
  have s7 := stp_pair (a := (T + 80#64)) (b := (T + 80#64 + 8#64)) (u := g) (w := h)
    (F := (T ↦₆₄ (r 29#5)) ∗ ((T + 8#64) ↦₆₄ (r 30#5)) ∗ ((T + 16#64) ↦₆₄ (r 19#5)) ∗ ((T + 24#64) ↦₆₄ (r 20#5)) ∗ ((T + 32#64) ↦₆₄ (r 21#5)) ∗ ((T + 40#64) ↦₆₄ (r 22#5)) ∗ G)
    (Satisfies.of_eq h106 (by ac_rfl)) (by first | rfl | (rw [BitVec.add_assoc]; rfl)) (r 27#5) (r 28#5)
  refine Reach.mkC hrun hCL6 (fetch_list hP hCL6 sl_dec0 nr_dec0 dc_dec0 (by decide) 7 60832 _ rfl (by rfl)) ?_
  rw [ex_stp64_sp _ _ (by decide) (by decide) _ hTal s7.1 s7.2.1]
  simp (config := { decide := true }) only [pc4, upd_apply, if_false, if_true]
  intro hCL7
  simp only [mkS_mem] at hCL7
  have h107 := s7.2.2
  generalize (Memory.write64 (Memory.write64 _ (T + 80#64) _) ((T + 80#64) + 8#64) _) = m7 at h107 hCL7 ⊢
  -- 8
  refine Reach.mk hrun (fetch_list hP hCL7 sl_dec0 nr_dec0 dc_dec0 (by decide) 8 60836 _ rfl (by rfl)) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  -- 9
  have rd9 := readable_of_rw (Satisfies.of_eq h107 (Q := (r 0#5 ↦ₛ cb) ∗ ((T ↦₆₄ (r 29#5)) ∗ ((T + 8#64) ↦₆₄ (r 30#5)) ∗ ((T + 16#64) ↦₆₄ (r 19#5)) ∗ ((T + 24#64) ↦₆₄ (r 20#5)) ∗ ((T + 32#64) ↦₆₄ (r 21#5)) ∗ ((T + 40#64) ↦₆₄ (r 22#5)) ∗ ((T + 80#64) ↦₆₄ (r 27#5)) ∗ ((T + 80#64 + 8#64) ↦₆₄ (r 28#5)) ∗ Rest4 T 80 144 ∗
      memRegion (sp - BitVec.ofNat 64 224) 80 ∗ roData pl ∗ R))
      (by rw [← hG]; ac_rfl))
  have c1 := canRead_slice rd9 384 8 (by omega)
  have c2 := canRead_slice rd9 392 8 (by omega)
  refine Reach.mk hrun (fetch_list hP hCL7 sl_dec0 nr_dec0 dc_dec0 (by decide) 9 60840 _ rfl (by rfl)) ?_
  rw [ex_ldp64_gpr _ _ _ (by decide) (by decide) (by decide) _
    (by simp (config := { decide := true }) only [upd_apply, if_false, if_true]; exact c1)
    (by simp (config := { decide := true }) only [upd_apply, if_false, if_true, BitVec.add_assoc, BitVec.reduceAdd]; exact c2), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  generalize Memory.read64 _ (r 0#5 + 0x180#64) = u9
  generalize Memory.read64 _ (r 0#5 + 0x180#64 + 8#64) = w9
  -- 10
  have rd10 := readable_of_rw (Satisfies.of_eq h107 (Q := (r 0#5 ↦ₛ cb) ∗ ((T ↦₆₄ (r 29#5)) ∗ ((T + 8#64) ↦₆₄ (r 30#5)) ∗ ((T + 16#64) ↦₆₄ (r 19#5)) ∗ ((T + 24#64) ↦₆₄ (r 20#5)) ∗ ((T + 32#64) ↦₆₄ (r 21#5)) ∗ ((T + 40#64) ↦₆₄ (r 22#5)) ∗ ((T + 80#64) ↦₆₄ (r 27#5)) ∗ ((T + 80#64 + 8#64) ↦₆₄ (r 28#5)) ∗ Rest4 T 80 144 ∗
      memRegion (sp - BitVec.ofNat 64 224) 80 ∗ roData pl ∗ R))
      (by rw [← hG]; ac_rfl))
  have c1 := canRead_slice rd10 56 8 (by omega)
  have hv := read64_uAt rd10 56 (by omega)
  refine Reach.mk hrun (fetch_list hP hCL7 sl_dec0 nr_dec0 dc_dec0 (by decide) 10 60844 _ rfl (by rfl)) ?_
  rw [ex_ldr64_gpr _ _ (by decide) (by decide) _
    (by simp (config := { decide := true }) only [upd_apply, if_false, if_true]; exact c1), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  rw [show (0x38#64 : BitVec 64) = BitVec.ofNat 64 56 from rfl]
  generalize Memory.read64 _ (r 0#5 + BitVec.ofNat 64 56) = len at hv ⊢
  -- 11
  refine Reach.mk hrun (fetch_list hP hCL7 sl_dec0 nr_dec0 dc_dec0 (by decide) 11 60848 _ rfl (by rfl)) ?_
  rw [ex_adds _ _ _ (by decide) (by decide) (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  -- 12
  refine Reach.mk hrun (fetch_list hP hCL7 sl_dec0 nr_dec0 dc_dec0 (by decide) 12 60852 _ rfl (by rfl)) ?_
  rw [ex_ccmpR _ _ (by decide) (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  -- 13
  refine Reach.mk hrun (fetch_list hP hCL7 sl_dec0 nr_dec0 dc_dec0 (by decide) 13 60856 _ rfl (by rfl)) ?_
  rw [ex_bcond, hi_limit, if_pos (by
      rw [decide_eq_true_eq, hv, hlen]
      show 68719476704 < _
      simpa using hlim),
    br_to _ _ _ 61788 (by rfl)]
  -- mov w0, #-1; b
  refine Reach.mk hrun (fetch_list hP hCL7 sl_decT nr_decT dc_decT (by decide) 0 61788 _ rfl (by rfl)) ?_
  rw [ex_movn32 _ (by decide), pc4]
  refine Reach.mk hrun (fetch_list hP hCL7 sl_decT nr_decT dc_decT (by decide) 1 _ _ rfl (by rfl)) ?_
  rw [ex_b, br_to _ _ _ 60924 (by rfl)]
  refine refuse_epilogue hrun (r0 := r) (G := G) 60924 80 0x90#64 27#5 28#5 [1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 16#5, 17#5]
    (by decide) (by decide) (by decide)
    (fun i off ins hi ho => fetch_list hP hCL7 sl_decE nr_decE dc_decE (by decide) i off ins hi ho)
    hTal (Satisfies.of_eq h107 (by unfold Cells4; simp only [BitVec.reduceOfNat, sepConj_assoc]; try ac_rfl))
    (fun r' h0' hsav hrest => ?_) (by decide)
  have esp : T + 0x90#64 = sp := by rw [hT]; exact BitVec.sub_add_cancel _ _
  rw [esp]
  refine Reach.done (done_of_mkS hrun (by rw [hr]) hsp.symm ?_ ?_ ?_)
  · intro k h1 h2
    rw [hr]
    by_cases hk : k = 19#5 ∨ k = 20#5 ∨ k = 21#5 ∨ k = 22#5 ∨ k = 29#5 ∨ k = 27#5 ∨ k = 28#5
    · exact hsav k hk
    · have n29 : k ≠ 29#5 := fun e => hk (by tauto)
      have : k.toNat < 29 := by
        have : k.toNat ≠ 29 := fun e => n29 (BitVec.eq_of_toNat_eq e)
        omega
      rw [hrest k h1 this (fun h => hk (by tauto))]
      have ne : ∀ j : BitVec 5, (j = 0#5 ∨ j = 1#5 ∨ j = 7#5 ∨ j = 19#5 ∨ j = 20#5 ∨ j = 21#5 ∨
          j = 22#5 ∨ j = 29#5 ∨ j = 27#5 ∨ j = 28#5) → k ≠ j := by
        intro j hj e
        subst e
        rcases hj with h | h | h | h | h | h | h | h | h | h
        · subst h; simp at h1
        · subst h; simp at h1
        · subst h; simp at h1
        all_goals exact hk (by tauto)
      simp only [upd_apply, if_neg (ne 0#5 (by decide)), if_neg (ne 1#5 (by decide)),
        if_neg (ne 7#5 (by decide)), if_neg (ne 19#5 (by decide)), if_neg (ne 20#5 (by decide)),
        if_neg (ne 21#5 (by decide)), if_neg (ne 22#5 (by decide)), if_neg (ne 29#5 (by decide)),
        if_neg (ne 27#5 (by decide)), if_neg (ne 28#5 (by decide))]
  · intro k _ _; rw [hvr]
  simp only [AesGcmDebianAll.gcmCryptLongSpec, e0, sepConj_assoc]
  rw [sat_pure_sep]
  refine ⟨?_, ?_⟩
  · simp [State.readReg32, Reg.x0, h0', upd_apply]
  have hback : Cells4 T 80 (r 29#5) (r 30#5) (r 19#5) (r 20#5) (r 21#5) (r 22#5) (r 27#5) (r 28#5) ∗ Rest4 T 80 144 ∗
      memRegion (sp - BitVec.ofNat 64 224) 80 ⊢ memRegion (sp - BitVec.ofNat 64 224) 224 := by
    rw [← sepConj_assoc]
    refine Entails.trans (sepConj_mono (unframe4 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega))
      (Entails.refl _)) ?_
    rw [sepConj_comm]
    exact memRegion_merge _ _ 80 144 eT.symm (by omega) (by omega)
  have hfin := sat_sep_mono (Satisfies.of_eq h107 (Q := (Cells4 T 80 (r 29#5) (r 30#5) (r 19#5) (r 20#5) (r 21#5) (r 22#5) (r 27#5) (r 28#5) ∗ Rest4 T 80 144 ∗
      memRegion (sp - BitVec.ofNat 64 224) 80) ∗ ((r 0#5 ↦ₛ cb) ∗
      roData pl ∗ R))
    (by rw [← hG]; unfold Cells4; simp only [BitVec.reduceOfNat, sepConj_assoc]; try ac_rfl)) hback
  exact Satisfies.of_eq hfin (by simp only [stackFrame, hsp, mkS_mem]; ac_rfl)

def I_ectr0 : List Instr :=
  [.hint 0x19#7,
   .stp .W64 (.gpr 0x1d#5) (.gpr 0x1e#5) (.PreIndex .sp 0xffffffffffffff90#64),
   .addSubImm .W64 .ADD (.gpr 0x1d#5) .sp 0x000#12 false,
   .stp .W64 (.gpr 0x13#5) (.gpr 0x14#5) (.Offset .sp 0x0000000000000010#64),
   .logicalShift .W64 .ORR (.gpr 0x13#5) .xzr (.gpr 0x00#5) .LSL 0,
   .stp .W64 (.gpr 0x15#5) (.gpr 0x16#5) (.Offset .sp 0x0000000000000020#64),
   .logicalShift .W64 .ORR (.gpr 0x16#5) .xzr (.gpr 0x01#5) .LSL 0,
   .logicalImm .W64 .ORR (.gpr 0x01#5) .xzr 0x0000000fffffffe0#64,
   .stp .W64 (.gpr 0x19#5) (.gpr 0x1a#5) (.Offset .sp 0x0000000000000040#64),
   .ldr .W64 .X64 false (.gpr 0x00#5) (.Offset (.gpr 0x00#5) 0x0000000000000038#64),
   .ldr .W64 .X64 false (.gpr 0x1a#5) (.Offset (.gpr 0x13#5) 0x0000000000000188#64),
   .addSubShift .W64 .ADDS (.gpr 0x00#5) (.gpr 0x00#5) (.gpr 0x03#5) .LSL 0,
   .condCompareReg .W64 true (.gpr 0x00#5) (.gpr 0x01#5) 0x2#4 .CC,
   .bCond .HI 0x00000000000002ac#64]


theorem nr_ectr0 : noRel 61796 (4 * W_ectr0.length) = true := by unfold noRel; decide +kernel
theorem nr_ectrT : noRel 62532 (4 * W_ectrT.length) = true := by unfold noRel; decide +kernel
theorem nr_ectrE : noRel 61920 (4 * W_ectrE.length) = true := by unfold noRel; decide +kernel

theorem dc_ectr0 : W_ectr0.map decode = I_ectr0.map some := by rfl
def I_ectrT : List Instr := [.moveWide .W32 .MOVN (.gpr 0#5) 0x0000#16 0, .b 0xfffffffffffffd98#64]
theorem dc_ectrT : W_ectrT.map decode = I_ectrT.map some := by rfl
theorem dc_ectrE : W_ectrE.map decode =
    (epiI 0x40#64 25#5 26#5 0x70#64 [1#5, 2#5, 3#5, 4#5, 5#5, 16#5, 17#5]).map some := by rfl

theorem ectr_refuse :
    publicOk "CRYPTO_gcm128_encrypt_ctr32" (AesGcmDebianAll.gcmCryptLongSpec 1888 gcmRepAll) := by
  have hsym : lookup "CRYPTO_gcm128_encrypt_ctr32" opensslDebianAesGcmAllText.symbols = some 61796 := by
    decide +kernel
  refine publicOk_of 61796 (by unfold opensslDebianAesGcmAllLib; decide +kernel) hsym (mem_of_lookup hsym) ?_
  intro cpu pl ex hE x R s0 hpc hrun hpre hal hCL
  obtain ⟨cfg, kp, cb, key, iv, A, ct⟩ := x
  have e0 : s0.readReg64 .x0 = s0.regs.regs 0#5 := rfl
  have e3 : s0.readReg64 .x3 = s0.regs.regs 3#5 := rfl
  simp only [AesGcmDebianAll.gcmCryptLongSpec, e0, e3, sepConj_assoc] at hpre
  rw [sat_pure_sep] at hpre
  obtain ⟨⟨hcb, hR, hlim⟩, hpre⟩ := hpre
  have hP := placeable hE
  have hlen : uAt 8 cb 56 = (ct.getD []).length := rep_len56 hR
  refine reach_entry hpc ?_
  generalize hr : s0.regs.regs = r at *
  generalize hsp : s0.sp = sp at *
  generalize hvr : s0.vregs.regs = v0 at *
  generalize s0.pstate = ps0
  -- the frame
  have hT : ∃ T : BitVec 64, T = sp - BitVec.ofNat 64 112 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ := hT
  have hTal : T &&& 0b1111#64 = 0#64 := by
    rw [hT]; exact al16_sub _ 112 (by decide) (by decide) hal
  have hm0 : s0.mem ⊨ memRegion (sp - BitVec.ofNat 64 1888) 1888 ∗ ((r 0#5 ↦ₛ cb) ∗
      roData pl ∗ R) :=
    Satisfies.of_eq hpre (by simp only [stackFrame, hsp]; ac_rfl)
  have eT : sp - BitVec.ofNat 64 1888 + BitVec.ofNat 64 1776 = T := by rw [hT]; bv_omega
  have hm1 := sat_sep_mono hm0 (memRegion_split (sp - BitVec.ofNat 64 1888) 1776 112 (by omega))
  rw [eT, sepConj_assoc] at hm1
  have hm2 : s0.mem ⊨ memRegion T 112 ∗ (memRegion (sp - BitVec.ofNat 64 1888) 1776 ∗
      (r 0#5 ↦ₛ cb) ∗ roData pl ∗ R) :=
    Satisfies.of_eq hm1 (by ac_rfl)
  obtain ⟨a, b, c, d, e, f, g, h, h0⟩ := frame4 (o := 64) hm2 (by omega) (by omega) (by omega)
  generalize hG : Rest4 T 64 112 ∗ memRegion (sp - BitVec.ofNat 64 1888) 1776 ∗
      (r 0#5 ↦ₛ cb) ∗ roData pl ∗ R = G at h0
  unfold Cells4 at h0
  simp only [sepConj_assoc, BitVec.reduceOfNat] at h0

  -- 0
  refine Reach.mk hrun (fetch_list hP hCL sl_ectr0 nr_ectr0 dc_ectr0 (by decide) 0 61796 _ rfl (by rfl)) ?_
  rw [ex_hint, pc4]
  -- 1
  have s1 := stp_pair (a := T) (b := (T + 8#64)) (u := a) (w := b)
    (F := ((T + 16#64) ↦₆₄ c) ∗ ((T + 24#64) ↦₆₄ d) ∗ ((T + 32#64) ↦₆₄ e) ∗ ((T + 40#64) ↦₆₄ f) ∗ ((T + 64#64) ↦₆₄ g) ∗ ((T + 64#64 + 8#64) ↦₆₄ h) ∗ G)
    (Satisfies.of_eq h0 (by ac_rfl)) (by first | rfl | (rw [BitVec.add_assoc]; rfl)) (r 29#5) (r 30#5)
  refine Reach.mkC hrun hCL (fetch_list hP hCL sl_ectr0 nr_ectr0 dc_ectr0 (by decide) 1 61800 _ rfl (by rfl)) ?_
  have eP : sp + 0xffffffffffffff90#64 = T := by rw [hT]; bv_omega
  rw [ex_stp64_pre_sp _ _ (by decide) (by decide) _ hal (by rw [eP]; exact s1.1)
    (by rw [eP]; exact s1.2.1), eP, pc4]
  intro hCL1
  simp only [mkS_mem] at hCL1
  have h101 := s1.2.2
  generalize (Memory.write64 (Memory.write64 _ T _) (T + 8#64) _) = m1 at h101 hCL1 ⊢
  -- 2
  refine Reach.mk hrun (fetch_list hP hCL1 sl_ectr0 nr_ectr0 dc_ectr0 (by decide) 2 61804 _ rfl (by rfl)) ?_
  rw [ex_add_gpr_sp _ (by decide), pc4]
  -- 3
  have s3 := stp_pair (a := (T + 16#64)) (b := (T + 24#64)) (u := c) (w := d)
    (F := (T ↦₆₄ (r 29#5)) ∗ ((T + 8#64) ↦₆₄ (r 30#5)) ∗ ((T + 32#64) ↦₆₄ e) ∗ ((T + 40#64) ↦₆₄ f) ∗ ((T + 64#64) ↦₆₄ g) ∗ ((T + 64#64 + 8#64) ↦₆₄ h) ∗ G)
    (Satisfies.of_eq h101 (by ac_rfl)) (by first | rfl | (rw [BitVec.add_assoc]; rfl)) (r 19#5) (r 20#5)
  refine Reach.mkC hrun hCL1 (fetch_list hP hCL1 sl_ectr0 nr_ectr0 dc_ectr0 (by decide) 3 61808 _ rfl (by rfl)) ?_
  rw [ex_stp64_sp _ _ (by decide) (by decide) _ hTal s3.1 s3.2.1]
  simp (config := { decide := true }) only [pc4, upd_apply, if_false, if_true]
  intro hCL3
  simp only [mkS_mem] at hCL3
  have h103 := s3.2.2
  generalize (Memory.write64 (Memory.write64 _ (T + 16#64) _) ((T + 16#64) + 8#64) _) = m3 at h103 hCL3 ⊢
  -- 4
  refine Reach.mk hrun (fetch_list hP hCL3 sl_ectr0 nr_ectr0 dc_ectr0 (by decide) 4 61812 _ rfl (by rfl)) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  -- 5
  have s5 := stp_pair (a := (T + 32#64)) (b := (T + 40#64)) (u := e) (w := f)
    (F := (T ↦₆₄ (r 29#5)) ∗ ((T + 8#64) ↦₆₄ (r 30#5)) ∗ ((T + 16#64) ↦₆₄ (r 19#5)) ∗ ((T + 24#64) ↦₆₄ (r 20#5)) ∗ ((T + 64#64) ↦₆₄ g) ∗ ((T + 64#64 + 8#64) ↦₆₄ h) ∗ G)
    (Satisfies.of_eq h103 (by ac_rfl)) (by first | rfl | (rw [BitVec.add_assoc]; rfl)) (r 21#5) (r 22#5)
  refine Reach.mkC hrun hCL3 (fetch_list hP hCL3 sl_ectr0 nr_ectr0 dc_ectr0 (by decide) 5 61816 _ rfl (by rfl)) ?_
  rw [ex_stp64_sp _ _ (by decide) (by decide) _ hTal s5.1 s5.2.1]
  simp (config := { decide := true }) only [pc4, upd_apply, if_false, if_true]
  intro hCL5
  simp only [mkS_mem] at hCL5
  have h105 := s5.2.2
  generalize (Memory.write64 (Memory.write64 _ (T + 32#64) _) ((T + 32#64) + 8#64) _) = m5 at h105 hCL5 ⊢
  -- 6
  refine Reach.mk hrun (fetch_list hP hCL5 sl_ectr0 nr_ectr0 dc_ectr0 (by decide) 6 61820 _ rfl (by rfl)) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  -- 7
  refine Reach.mk hrun (fetch_list hP hCL5 sl_ectr0 nr_ectr0 dc_ectr0 (by decide) 7 61824 _ rfl (by rfl)) ?_
  rw [ex_orr_imm_xzr _ (by decide), pc4]
  -- 8
  have s8 := stp_pair (a := (T + 64#64)) (b := (T + 64#64 + 8#64)) (u := g) (w := h)
    (F := (T ↦₆₄ (r 29#5)) ∗ ((T + 8#64) ↦₆₄ (r 30#5)) ∗ ((T + 16#64) ↦₆₄ (r 19#5)) ∗ ((T + 24#64) ↦₆₄ (r 20#5)) ∗ ((T + 32#64) ↦₆₄ (r 21#5)) ∗ ((T + 40#64) ↦₆₄ (r 22#5)) ∗ G)
    (Satisfies.of_eq h105 (by ac_rfl)) (by first | rfl | (rw [BitVec.add_assoc]; rfl)) (r 25#5) (r 26#5)
  refine Reach.mkC hrun hCL5 (fetch_list hP hCL5 sl_ectr0 nr_ectr0 dc_ectr0 (by decide) 8 61828 _ rfl (by rfl)) ?_
  rw [ex_stp64_sp _ _ (by decide) (by decide) _ hTal s8.1 s8.2.1]
  simp (config := { decide := true }) only [pc4, upd_apply, if_false, if_true]
  intro hCL8
  simp only [mkS_mem] at hCL8
  have h108 := s8.2.2
  generalize (Memory.write64 (Memory.write64 _ (T + 64#64) _) ((T + 64#64) + 8#64) _) = m8 at h108 hCL8 ⊢
  -- 9
  have rd9 := readable_of_rw (Satisfies.of_eq h108 (Q := (r 0#5 ↦ₛ cb) ∗ ((T ↦₆₄ (r 29#5)) ∗ ((T + 8#64) ↦₆₄ (r 30#5)) ∗ ((T + 16#64) ↦₆₄ (r 19#5)) ∗ ((T + 24#64) ↦₆₄ (r 20#5)) ∗ ((T + 32#64) ↦₆₄ (r 21#5)) ∗ ((T + 40#64) ↦₆₄ (r 22#5)) ∗ ((T + 64#64) ↦₆₄ (r 25#5)) ∗ ((T + 64#64 + 8#64) ↦₆₄ (r 26#5)) ∗ Rest4 T 64 112 ∗
      memRegion (sp - BitVec.ofNat 64 1888) 1776 ∗ roData pl ∗ R))
      (by rw [← hG]; ac_rfl))
  have c1 := canRead_slice rd9 56 8 (by omega)
  have hv := read64_uAt rd9 56 (by omega)
  refine Reach.mk hrun (fetch_list hP hCL8 sl_ectr0 nr_ectr0 dc_ectr0 (by decide) 9 61832 _ rfl (by rfl)) ?_
  rw [ex_ldr64_gpr _ _ (by decide) (by decide) _
    (by simp (config := { decide := true }) only [upd_apply, if_false, if_true]; exact c1), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  rw [show (0x38#64 : BitVec 64) = BitVec.ofNat 64 56 from rfl]
  generalize Memory.read64 _ (r 0#5 + BitVec.ofNat 64 56) = len at hv ⊢
  -- 10
  have rd10 := readable_of_rw (Satisfies.of_eq h108 (Q := (r 0#5 ↦ₛ cb) ∗ ((T ↦₆₄ (r 29#5)) ∗ ((T + 8#64) ↦₆₄ (r 30#5)) ∗ ((T + 16#64) ↦₆₄ (r 19#5)) ∗ ((T + 24#64) ↦₆₄ (r 20#5)) ∗ ((T + 32#64) ↦₆₄ (r 21#5)) ∗ ((T + 40#64) ↦₆₄ (r 22#5)) ∗ ((T + 64#64) ↦₆₄ (r 25#5)) ∗ ((T + 64#64 + 8#64) ↦₆₄ (r 26#5)) ∗ Rest4 T 64 112 ∗
      memRegion (sp - BitVec.ofNat 64 1888) 1776 ∗ roData pl ∗ R))
      (by rw [← hG]; ac_rfl))
  have c1 := canRead_slice rd10 392 8 (by omega)
  refine Reach.mk hrun (fetch_list hP hCL8 sl_ectr0 nr_ectr0 dc_ectr0 (by decide) 10 61836 _ rfl (by rfl)) ?_
  rw [ex_ldr64_gpr _ _ (by decide) (by decide) _
    (by simp (config := { decide := true }) only [upd_apply, if_false, if_true]; exact c1), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  generalize Memory.read64 _ (r 0#5 + 0x188#64) = u10
  -- 11
  refine Reach.mk hrun (fetch_list hP hCL8 sl_ectr0 nr_ectr0 dc_ectr0 (by decide) 11 61840 _ rfl (by rfl)) ?_
  rw [ex_adds _ _ _ (by decide) (by decide) (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  -- 12
  refine Reach.mk hrun (fetch_list hP hCL8 sl_ectr0 nr_ectr0 dc_ectr0 (by decide) 12 61844 _ rfl (by rfl)) ?_
  rw [ex_ccmpR _ _ (by decide) (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  -- 13
  refine Reach.mk hrun (fetch_list hP hCL8 sl_ectr0 nr_ectr0 dc_ectr0 (by decide) 13 61848 _ rfl (by rfl)) ?_
  rw [ex_bcond, hi_limit, if_pos (by
      rw [decide_eq_true_eq, hv, hlen]
      show 68719476704 < _
      simpa using hlim),
    br_to _ _ _ 62532 (by rfl)]
  -- mov w0, #-1; b
  refine Reach.mk hrun (fetch_list hP hCL8 sl_ectrT nr_ectrT dc_ectrT (by decide) 0 62532 _ rfl (by rfl)) ?_
  rw [ex_movn32 _ (by decide), pc4]
  refine Reach.mk hrun (fetch_list hP hCL8 sl_ectrT nr_ectrT dc_ectrT (by decide) 1 _ _ rfl (by rfl)) ?_
  rw [ex_b, br_to _ _ _ 61920 (by rfl)]
  refine refuse_epilogue hrun (r0 := r) (G := G) 61920 64 0x70#64 25#5 26#5 [1#5, 2#5, 3#5, 4#5, 5#5, 16#5, 17#5]
    (by decide) (by decide) (by decide)
    (fun i off ins hi ho => fetch_list hP hCL8 sl_ectrE nr_ectrE dc_ectrE (by decide) i off ins hi ho)
    hTal (Satisfies.of_eq h108 (by unfold Cells4; simp only [BitVec.reduceOfNat, sepConj_assoc]; try ac_rfl))
    (fun r' h0' hsav hrest => ?_) (by decide)
  have esp : T + 0x70#64 = sp := by rw [hT]; exact BitVec.sub_add_cancel _ _
  rw [esp]
  refine Reach.done (done_of_mkS hrun (by rw [hr]) hsp.symm ?_ ?_ ?_)
  · intro k h1 h2
    rw [hr]
    by_cases hk : k = 19#5 ∨ k = 20#5 ∨ k = 21#5 ∨ k = 22#5 ∨ k = 29#5 ∨ k = 25#5 ∨ k = 26#5
    · exact hsav k hk
    · have n29 : k ≠ 29#5 := fun e => hk (by tauto)
      have : k.toNat < 29 := by
        have : k.toNat ≠ 29 := fun e => n29 (BitVec.eq_of_toNat_eq e)
        omega
      rw [hrest k h1 this (fun h => hk (by tauto))]
      have ne : ∀ j : BitVec 5, (j = 0#5 ∨ j = 1#5 ∨ j = 7#5 ∨ j = 19#5 ∨ j = 20#5 ∨ j = 21#5 ∨
          j = 22#5 ∨ j = 29#5 ∨ j = 25#5 ∨ j = 26#5) → k ≠ j := by
        intro j hj e
        subst e
        rcases hj with h | h | h | h | h | h | h | h | h | h
        · subst h; simp at h1
        · subst h; simp at h1
        · subst h; simp at h1
        all_goals exact hk (by tauto)
      simp only [upd_apply, if_neg (ne 0#5 (by decide)), if_neg (ne 1#5 (by decide)),
        if_neg (ne 7#5 (by decide)), if_neg (ne 19#5 (by decide)), if_neg (ne 20#5 (by decide)),
        if_neg (ne 21#5 (by decide)), if_neg (ne 22#5 (by decide)), if_neg (ne 29#5 (by decide)),
        if_neg (ne 25#5 (by decide)), if_neg (ne 26#5 (by decide))]
  · intro k _ _; rw [hvr]
  simp only [AesGcmDebianAll.gcmCryptLongSpec, e0, sepConj_assoc]
  rw [sat_pure_sep]
  refine ⟨?_, ?_⟩
  · simp [State.readReg32, Reg.x0, h0', upd_apply]
  have hback : Cells4 T 64 (r 29#5) (r 30#5) (r 19#5) (r 20#5) (r 21#5) (r 22#5) (r 25#5) (r 26#5) ∗ Rest4 T 64 112 ∗
      memRegion (sp - BitVec.ofNat 64 1888) 1776 ⊢ memRegion (sp - BitVec.ofNat 64 1888) 1888 := by
    rw [← sepConj_assoc]
    refine Entails.trans (sepConj_mono (unframe4 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega))
      (Entails.refl _)) ?_
    rw [sepConj_comm]
    exact memRegion_merge _ _ 1776 112 eT.symm (by omega) (by omega)
  have hfin := sat_sep_mono (Satisfies.of_eq h108 (Q := (Cells4 T 64 (r 29#5) (r 30#5) (r 19#5) (r 20#5) (r 21#5) (r 22#5) (r 25#5) (r 26#5) ∗ Rest4 T 64 112 ∗
      memRegion (sp - BitVec.ofNat 64 1888) 1776) ∗ ((r 0#5 ↦ₛ cb) ∗
      roData pl ∗ R))
    (by rw [← hG]; unfold Cells4; simp only [BitVec.reduceOfNat, sepConj_assoc]; try ac_rfl)) hback
  exact Satisfies.of_eq hfin (by simp only [stackFrame, hsp, mkS_mem]; ac_rfl)

def I_dctr0 : List Instr :=
  [.hint 0x19#7,
   .stp .W64 (.gpr 0x1d#5) (.gpr 0x1e#5) (.PreIndex .sp 0xffffffffffffff90#64),
   .addSubImm .W64 .ADD (.gpr 0x1d#5) .sp 0x000#12 false,
   .stp .W64 (.gpr 0x13#5) (.gpr 0x14#5) (.Offset .sp 0x0000000000000010#64),
   .logicalShift .W64 .ORR (.gpr 0x13#5) .xzr (.gpr 0x00#5) .LSL 0,
   .stp .W64 (.gpr 0x15#5) (.gpr 0x16#5) (.Offset .sp 0x0000000000000020#64),
   .logicalShift .W64 .ORR (.gpr 0x15#5) .xzr (.gpr 0x01#5) .LSL 0,
   .logicalImm .W64 .ORR (.gpr 0x01#5) .xzr 0x0000000fffffffe0#64,
   .stp .W64 (.gpr 0x19#5) (.gpr 0x1a#5) (.Offset .sp 0x0000000000000040#64),
   .ldr .W64 .X64 false (.gpr 0x00#5) (.Offset (.gpr 0x00#5) 0x0000000000000038#64),
   .ldr .W64 .X64 false (.gpr 0x1a#5) (.Offset (.gpr 0x13#5) 0x0000000000000188#64),
   .addSubShift .W64 .ADDS (.gpr 0x00#5) (.gpr 0x00#5) (.gpr 0x03#5) .LSL 0,
   .condCompareReg .W64 true (.gpr 0x00#5) (.gpr 0x01#5) 0x2#4 .CC,
   .bCond .HI 0x00000000000002a4#64]


theorem nr_dctr0 : noRel 62540 (4 * W_dctr0.length) = true := by unfold noRel; decide +kernel
theorem nr_dctrT : noRel 63268 (4 * W_dctrT.length) = true := by unfold noRel; decide +kernel
theorem nr_dctrE : noRel 62664 (4 * W_dctrE.length) = true := by unfold noRel; decide +kernel

theorem dc_dctr0 : W_dctr0.map decode = I_dctr0.map some := by rfl
def I_dctrT : List Instr := [.moveWide .W32 .MOVN (.gpr 0#5) 0x0000#16 0, .b 0xfffffffffffffda0#64]
theorem dc_dctrT : W_dctrT.map decode = I_dctrT.map some := by rfl
theorem dc_dctrE : W_dctrE.map decode =
    (epiI 0x40#64 25#5 26#5 0x70#64 [1#5, 2#5, 3#5, 4#5, 5#5, 16#5, 17#5]).map some := by rfl

theorem dctr_refuse :
    publicOk "CRYPTO_gcm128_decrypt_ctr32" (AesGcmDebianAll.gcmCryptLongSpec 1888 gcmRepAll) := by
  have hsym : lookup "CRYPTO_gcm128_decrypt_ctr32" opensslDebianAesGcmAllText.symbols = some 62540 := by
    decide +kernel
  refine publicOk_of 62540 (by unfold opensslDebianAesGcmAllLib; decide +kernel) hsym (mem_of_lookup hsym) ?_
  intro cpu pl ex hE x R s0 hpc hrun hpre hal hCL
  obtain ⟨cfg, kp, cb, key, iv, A, ct⟩ := x
  have e0 : s0.readReg64 .x0 = s0.regs.regs 0#5 := rfl
  have e3 : s0.readReg64 .x3 = s0.regs.regs 3#5 := rfl
  simp only [AesGcmDebianAll.gcmCryptLongSpec, e0, e3, sepConj_assoc] at hpre
  rw [sat_pure_sep] at hpre
  obtain ⟨⟨hcb, hR, hlim⟩, hpre⟩ := hpre
  have hP := placeable hE
  have hlen : uAt 8 cb 56 = (ct.getD []).length := rep_len56 hR
  refine reach_entry hpc ?_
  generalize hr : s0.regs.regs = r at *
  generalize hsp : s0.sp = sp at *
  generalize hvr : s0.vregs.regs = v0 at *
  generalize s0.pstate = ps0
  -- the frame
  have hT : ∃ T : BitVec 64, T = sp - BitVec.ofNat 64 112 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ := hT
  have hTal : T &&& 0b1111#64 = 0#64 := by
    rw [hT]; exact al16_sub _ 112 (by decide) (by decide) hal
  have hm0 : s0.mem ⊨ memRegion (sp - BitVec.ofNat 64 1888) 1888 ∗ ((r 0#5 ↦ₛ cb) ∗
      roData pl ∗ R) :=
    Satisfies.of_eq hpre (by simp only [stackFrame, hsp]; ac_rfl)
  have eT : sp - BitVec.ofNat 64 1888 + BitVec.ofNat 64 1776 = T := by rw [hT]; bv_omega
  have hm1 := sat_sep_mono hm0 (memRegion_split (sp - BitVec.ofNat 64 1888) 1776 112 (by omega))
  rw [eT, sepConj_assoc] at hm1
  have hm2 : s0.mem ⊨ memRegion T 112 ∗ (memRegion (sp - BitVec.ofNat 64 1888) 1776 ∗
      (r 0#5 ↦ₛ cb) ∗ roData pl ∗ R) :=
    Satisfies.of_eq hm1 (by ac_rfl)
  obtain ⟨a, b, c, d, e, f, g, h, h0⟩ := frame4 (o := 64) hm2 (by omega) (by omega) (by omega)
  generalize hG : Rest4 T 64 112 ∗ memRegion (sp - BitVec.ofNat 64 1888) 1776 ∗
      (r 0#5 ↦ₛ cb) ∗ roData pl ∗ R = G at h0
  unfold Cells4 at h0
  simp only [sepConj_assoc, BitVec.reduceOfNat] at h0

  -- 0
  refine Reach.mk hrun (fetch_list hP hCL sl_dctr0 nr_dctr0 dc_dctr0 (by decide) 0 62540 _ rfl (by rfl)) ?_
  rw [ex_hint, pc4]
  -- 1
  have s1 := stp_pair (a := T) (b := (T + 8#64)) (u := a) (w := b)
    (F := ((T + 16#64) ↦₆₄ c) ∗ ((T + 24#64) ↦₆₄ d) ∗ ((T + 32#64) ↦₆₄ e) ∗ ((T + 40#64) ↦₆₄ f) ∗ ((T + 64#64) ↦₆₄ g) ∗ ((T + 64#64 + 8#64) ↦₆₄ h) ∗ G)
    (Satisfies.of_eq h0 (by ac_rfl)) (by first | rfl | (rw [BitVec.add_assoc]; rfl)) (r 29#5) (r 30#5)
  refine Reach.mkC hrun hCL (fetch_list hP hCL sl_dctr0 nr_dctr0 dc_dctr0 (by decide) 1 62544 _ rfl (by rfl)) ?_
  have eP : sp + 0xffffffffffffff90#64 = T := by rw [hT]; bv_omega
  rw [ex_stp64_pre_sp _ _ (by decide) (by decide) _ hal (by rw [eP]; exact s1.1)
    (by rw [eP]; exact s1.2.1), eP, pc4]
  intro hCL1
  simp only [mkS_mem] at hCL1
  have h101 := s1.2.2
  generalize (Memory.write64 (Memory.write64 _ T _) (T + 8#64) _) = m1 at h101 hCL1 ⊢
  -- 2
  refine Reach.mk hrun (fetch_list hP hCL1 sl_dctr0 nr_dctr0 dc_dctr0 (by decide) 2 62548 _ rfl (by rfl)) ?_
  rw [ex_add_gpr_sp _ (by decide), pc4]
  -- 3
  have s3 := stp_pair (a := (T + 16#64)) (b := (T + 24#64)) (u := c) (w := d)
    (F := (T ↦₆₄ (r 29#5)) ∗ ((T + 8#64) ↦₆₄ (r 30#5)) ∗ ((T + 32#64) ↦₆₄ e) ∗ ((T + 40#64) ↦₆₄ f) ∗ ((T + 64#64) ↦₆₄ g) ∗ ((T + 64#64 + 8#64) ↦₆₄ h) ∗ G)
    (Satisfies.of_eq h101 (by ac_rfl)) (by first | rfl | (rw [BitVec.add_assoc]; rfl)) (r 19#5) (r 20#5)
  refine Reach.mkC hrun hCL1 (fetch_list hP hCL1 sl_dctr0 nr_dctr0 dc_dctr0 (by decide) 3 62552 _ rfl (by rfl)) ?_
  rw [ex_stp64_sp _ _ (by decide) (by decide) _ hTal s3.1 s3.2.1]
  simp (config := { decide := true }) only [pc4, upd_apply, if_false, if_true]
  intro hCL3
  simp only [mkS_mem] at hCL3
  have h103 := s3.2.2
  generalize (Memory.write64 (Memory.write64 _ (T + 16#64) _) ((T + 16#64) + 8#64) _) = m3 at h103 hCL3 ⊢
  -- 4
  refine Reach.mk hrun (fetch_list hP hCL3 sl_dctr0 nr_dctr0 dc_dctr0 (by decide) 4 62556 _ rfl (by rfl)) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  -- 5
  have s5 := stp_pair (a := (T + 32#64)) (b := (T + 40#64)) (u := e) (w := f)
    (F := (T ↦₆₄ (r 29#5)) ∗ ((T + 8#64) ↦₆₄ (r 30#5)) ∗ ((T + 16#64) ↦₆₄ (r 19#5)) ∗ ((T + 24#64) ↦₆₄ (r 20#5)) ∗ ((T + 64#64) ↦₆₄ g) ∗ ((T + 64#64 + 8#64) ↦₆₄ h) ∗ G)
    (Satisfies.of_eq h103 (by ac_rfl)) (by first | rfl | (rw [BitVec.add_assoc]; rfl)) (r 21#5) (r 22#5)
  refine Reach.mkC hrun hCL3 (fetch_list hP hCL3 sl_dctr0 nr_dctr0 dc_dctr0 (by decide) 5 62560 _ rfl (by rfl)) ?_
  rw [ex_stp64_sp _ _ (by decide) (by decide) _ hTal s5.1 s5.2.1]
  simp (config := { decide := true }) only [pc4, upd_apply, if_false, if_true]
  intro hCL5
  simp only [mkS_mem] at hCL5
  have h105 := s5.2.2
  generalize (Memory.write64 (Memory.write64 _ (T + 32#64) _) ((T + 32#64) + 8#64) _) = m5 at h105 hCL5 ⊢
  -- 6
  refine Reach.mk hrun (fetch_list hP hCL5 sl_dctr0 nr_dctr0 dc_dctr0 (by decide) 6 62564 _ rfl (by rfl)) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  -- 7
  refine Reach.mk hrun (fetch_list hP hCL5 sl_dctr0 nr_dctr0 dc_dctr0 (by decide) 7 62568 _ rfl (by rfl)) ?_
  rw [ex_orr_imm_xzr _ (by decide), pc4]
  -- 8
  have s8 := stp_pair (a := (T + 64#64)) (b := (T + 64#64 + 8#64)) (u := g) (w := h)
    (F := (T ↦₆₄ (r 29#5)) ∗ ((T + 8#64) ↦₆₄ (r 30#5)) ∗ ((T + 16#64) ↦₆₄ (r 19#5)) ∗ ((T + 24#64) ↦₆₄ (r 20#5)) ∗ ((T + 32#64) ↦₆₄ (r 21#5)) ∗ ((T + 40#64) ↦₆₄ (r 22#5)) ∗ G)
    (Satisfies.of_eq h105 (by ac_rfl)) (by first | rfl | (rw [BitVec.add_assoc]; rfl)) (r 25#5) (r 26#5)
  refine Reach.mkC hrun hCL5 (fetch_list hP hCL5 sl_dctr0 nr_dctr0 dc_dctr0 (by decide) 8 62572 _ rfl (by rfl)) ?_
  rw [ex_stp64_sp _ _ (by decide) (by decide) _ hTal s8.1 s8.2.1]
  simp (config := { decide := true }) only [pc4, upd_apply, if_false, if_true]
  intro hCL8
  simp only [mkS_mem] at hCL8
  have h108 := s8.2.2
  generalize (Memory.write64 (Memory.write64 _ (T + 64#64) _) ((T + 64#64) + 8#64) _) = m8 at h108 hCL8 ⊢
  -- 9
  have rd9 := readable_of_rw (Satisfies.of_eq h108 (Q := (r 0#5 ↦ₛ cb) ∗ ((T ↦₆₄ (r 29#5)) ∗ ((T + 8#64) ↦₆₄ (r 30#5)) ∗ ((T + 16#64) ↦₆₄ (r 19#5)) ∗ ((T + 24#64) ↦₆₄ (r 20#5)) ∗ ((T + 32#64) ↦₆₄ (r 21#5)) ∗ ((T + 40#64) ↦₆₄ (r 22#5)) ∗ ((T + 64#64) ↦₆₄ (r 25#5)) ∗ ((T + 64#64 + 8#64) ↦₆₄ (r 26#5)) ∗ Rest4 T 64 112 ∗
      memRegion (sp - BitVec.ofNat 64 1888) 1776 ∗ roData pl ∗ R))
      (by rw [← hG]; ac_rfl))
  have c1 := canRead_slice rd9 56 8 (by omega)
  have hv := read64_uAt rd9 56 (by omega)
  refine Reach.mk hrun (fetch_list hP hCL8 sl_dctr0 nr_dctr0 dc_dctr0 (by decide) 9 62576 _ rfl (by rfl)) ?_
  rw [ex_ldr64_gpr _ _ (by decide) (by decide) _
    (by simp (config := { decide := true }) only [upd_apply, if_false, if_true]; exact c1), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  rw [show (0x38#64 : BitVec 64) = BitVec.ofNat 64 56 from rfl]
  generalize Memory.read64 _ (r 0#5 + BitVec.ofNat 64 56) = len at hv ⊢
  -- 10
  have rd10 := readable_of_rw (Satisfies.of_eq h108 (Q := (r 0#5 ↦ₛ cb) ∗ ((T ↦₆₄ (r 29#5)) ∗ ((T + 8#64) ↦₆₄ (r 30#5)) ∗ ((T + 16#64) ↦₆₄ (r 19#5)) ∗ ((T + 24#64) ↦₆₄ (r 20#5)) ∗ ((T + 32#64) ↦₆₄ (r 21#5)) ∗ ((T + 40#64) ↦₆₄ (r 22#5)) ∗ ((T + 64#64) ↦₆₄ (r 25#5)) ∗ ((T + 64#64 + 8#64) ↦₆₄ (r 26#5)) ∗ Rest4 T 64 112 ∗
      memRegion (sp - BitVec.ofNat 64 1888) 1776 ∗ roData pl ∗ R))
      (by rw [← hG]; ac_rfl))
  have c1 := canRead_slice rd10 392 8 (by omega)
  refine Reach.mk hrun (fetch_list hP hCL8 sl_dctr0 nr_dctr0 dc_dctr0 (by decide) 10 62580 _ rfl (by rfl)) ?_
  rw [ex_ldr64_gpr _ _ (by decide) (by decide) _
    (by simp (config := { decide := true }) only [upd_apply, if_false, if_true]; exact c1), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  generalize Memory.read64 _ (r 0#5 + 0x188#64) = u10
  -- 11
  refine Reach.mk hrun (fetch_list hP hCL8 sl_dctr0 nr_dctr0 dc_dctr0 (by decide) 11 62584 _ rfl (by rfl)) ?_
  rw [ex_adds _ _ _ (by decide) (by decide) (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  -- 12
  refine Reach.mk hrun (fetch_list hP hCL8 sl_dctr0 nr_dctr0 dc_dctr0 (by decide) 12 62588 _ rfl (by rfl)) ?_
  rw [ex_ccmpR _ _ (by decide) (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  -- 13
  refine Reach.mk hrun (fetch_list hP hCL8 sl_dctr0 nr_dctr0 dc_dctr0 (by decide) 13 62592 _ rfl (by rfl)) ?_
  rw [ex_bcond, hi_limit, if_pos (by
      rw [decide_eq_true_eq, hv, hlen]
      show 68719476704 < _
      simpa using hlim),
    br_to _ _ _ 63268 (by rfl)]
  -- mov w0, #-1; b
  refine Reach.mk hrun (fetch_list hP hCL8 sl_dctrT nr_dctrT dc_dctrT (by decide) 0 63268 _ rfl (by rfl)) ?_
  rw [ex_movn32 _ (by decide), pc4]
  refine Reach.mk hrun (fetch_list hP hCL8 sl_dctrT nr_dctrT dc_dctrT (by decide) 1 _ _ rfl (by rfl)) ?_
  rw [ex_b, br_to _ _ _ 62664 (by rfl)]
  refine refuse_epilogue hrun (r0 := r) (G := G) 62664 64 0x70#64 25#5 26#5 [1#5, 2#5, 3#5, 4#5, 5#5, 16#5, 17#5]
    (by decide) (by decide) (by decide)
    (fun i off ins hi ho => fetch_list hP hCL8 sl_dctrE nr_dctrE dc_dctrE (by decide) i off ins hi ho)
    hTal (Satisfies.of_eq h108 (by unfold Cells4; simp only [BitVec.reduceOfNat, sepConj_assoc]; try ac_rfl))
    (fun r' h0' hsav hrest => ?_) (by decide)
  have esp : T + 0x70#64 = sp := by rw [hT]; exact BitVec.sub_add_cancel _ _
  rw [esp]
  refine Reach.done (done_of_mkS hrun (by rw [hr]) hsp.symm ?_ ?_ ?_)
  · intro k h1 h2
    rw [hr]
    by_cases hk : k = 19#5 ∨ k = 20#5 ∨ k = 21#5 ∨ k = 22#5 ∨ k = 29#5 ∨ k = 25#5 ∨ k = 26#5
    · exact hsav k hk
    · have n29 : k ≠ 29#5 := fun e => hk (by tauto)
      have : k.toNat < 29 := by
        have : k.toNat ≠ 29 := fun e => n29 (BitVec.eq_of_toNat_eq e)
        omega
      rw [hrest k h1 this (fun h => hk (by tauto))]
      have ne : ∀ j : BitVec 5, (j = 0#5 ∨ j = 1#5 ∨ j = 7#5 ∨ j = 19#5 ∨ j = 20#5 ∨ j = 21#5 ∨
          j = 22#5 ∨ j = 29#5 ∨ j = 25#5 ∨ j = 26#5) → k ≠ j := by
        intro j hj e
        subst e
        rcases hj with h | h | h | h | h | h | h | h | h | h
        · subst h; simp at h1
        · subst h; simp at h1
        · subst h; simp at h1
        all_goals exact hk (by tauto)
      simp only [upd_apply, if_neg (ne 0#5 (by decide)), if_neg (ne 1#5 (by decide)),
        if_neg (ne 7#5 (by decide)), if_neg (ne 19#5 (by decide)), if_neg (ne 20#5 (by decide)),
        if_neg (ne 21#5 (by decide)), if_neg (ne 22#5 (by decide)), if_neg (ne 29#5 (by decide)),
        if_neg (ne 25#5 (by decide)), if_neg (ne 26#5 (by decide))]
  · intro k _ _; rw [hvr]
  simp only [AesGcmDebianAll.gcmCryptLongSpec, e0, sepConj_assoc]
  rw [sat_pure_sep]
  refine ⟨?_, ?_⟩
  · simp [State.readReg32, Reg.x0, h0', upd_apply]
  have hback : Cells4 T 64 (r 29#5) (r 30#5) (r 19#5) (r 20#5) (r 21#5) (r 22#5) (r 25#5) (r 26#5) ∗ Rest4 T 64 112 ∗
      memRegion (sp - BitVec.ofNat 64 1888) 1776 ⊢ memRegion (sp - BitVec.ofNat 64 1888) 1888 := by
    rw [← sepConj_assoc]
    refine Entails.trans (sepConj_mono (unframe4 _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega))
      (Entails.refl _)) ?_
    rw [sepConj_comm]
    exact memRegion_merge _ _ 1776 112 eT.symm (by omega) (by omega)
  have hfin := sat_sep_mono (Satisfies.of_eq h108 (Q := (Cells4 T 64 (r 29#5) (r 30#5) (r 19#5) (r 20#5) (r 21#5) (r 22#5) (r 25#5) (r 26#5) ∗ Rest4 T 64 112 ∗
      memRegion (sp - BitVec.ofNat 64 1888) 1776) ∗ ((r 0#5 ↦ₛ cb) ∗
      roData pl ∗ R))
    (by rw [← hG]; unfold Cells4; simp only [BitVec.reduceOfNat, sepConj_assoc]; try ac_rfl)) hback
  exact Satisfies.of_eq hfin (by simp only [stackFrame, hsp, mkS_mem]; ac_rfl)

end AesGcm128.A

end
end

section
section
/-! # The refusals of `CRYPTO_gcm128_aad` and of the encryption and decryption functions -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcm128.A

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebianAll AesGcmDebian
variable {cpu : Arm64.V2.Cpu}

theorem sym_aad : lookup "CRYPTO_gcm128_aad" opensslDebianAesGcmAllText.symbols = some 59528 := by
  decide +kernel

theorem exp_aad : "CRYPTO_gcm128_aad" ∈ opensslDebianAesGcmAllLib.exports := by
  unfold opensslDebianAesGcmAllLib; decide +kernel

theorem aad_late : publicOk "CRYPTO_gcm128_aad" (AesGcmDebianAll.gcmAadLateSpec 64 gcmRepAll) := by
  refine publicOk_of 59528 exp_aad sym_aad (mem_of_lookup sym_aad) ?_
  intro cpu pl ex hE x R s0 hpc hrun hpre hal hCL
  obtain ⟨cfg, kp, cb, st⟩ := x
  have e0 : s0.readReg64 .x0 = s0.regs.regs 0#5 := rfl
  simp only [AesGcmDebianAll.gcmAadLateSpec, e0, sepConj_assoc] at hpre
  rw [sat_pure_sep] at hpre
  obtain ⟨⟨hcb, hR, hne⟩, hpre⟩ := hpre
  have hP := placeable hE
  have hlen : uAt 8 cb 56 ≠ 0 := by
    obtain ⟨key, iv, A, ct⟩ := st
    cases iv with
    | none =>
      have h : ct = none := by unfold gcmRepAll at hR; exact hR.2.2.2
      subst h
      simp at hne
    | some iv =>
      rw [rep_len56 hR]
      simpa using hne
  refine reach_entry hpc ?_
  have hm : s0.mem ⊨ memRegion (s0.sp - 64#64) 64 ∗ (s0.regs.regs 0#5 ↦ₛ cb) ∗
      (roData pl ∗ R) :=
    Satisfies.of_eq hpre (by
      simp only [stackFrame, show (BitVec.ofNat 64 64 : BitVec 64) = 64#64 from rfl]; ac_rfl)
  refine aad_prologue hP hrun rfl hal hCL hcb hm ?_
  intro m' x0 x20 hCL' _ h20 hm'
  have h20' : x20 ≠ 0#64 := by
    intro e; apply hlen; rw [← h20, e]; rfl
  -- cbnz x20
  refine Reach.mk hrun (fa hP hCL' 7 59556 _ (.cbz .W64 true (.gpr 20#5) 0x108#64) rfl (by decide)
    rfl) ?_
  rw [ex_cbnz64 _ (by decide)]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  rw [if_neg h20', br_to _ _ _ 59820 (by rfl)]
  refine Reach.mk hrun (fa hP hCL' 73 59820 _ (.moveWide .W32 .MOVN (.gpr 0#5) 0x0001#16 0) rfl
    (by decide) rfl) ?_
  rw [ex_movn32 _ (by decide), pc4]
  refine Reach.mk hrun (fa hP hCL' 74 _ _ (.b 0xffffffffffffff80#64) rfl (by decide) rfl) ?_
  rw [ex_b, br_to _ _ _ 59696 (by rfl)]
  refine aad_epilogue hP hrun (r0 := s0.regs.regs) rfl hal hCL' hm' ?_ (fun r' h0 hcs => ?_)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp (config := { decide := true }) [upd_apply]
  refine Reach.done (done_of_mkS hrun rfl rfl hcs (fun _ _ _ => rfl) ?_)
  simp only [AesGcmDebianAll.gcmAadLateSpec, e0, sepConj_assoc]
  rw [sat_pure_sep]
  refine ⟨?_, ?_⟩
  · simp (config := { decide := true }) [State.readReg32, Reg.x0, h0, upd_apply]
  have hf := sat_sep_mono (Satisfies.of_eq hm' (Q := (SavA (s0.sp - 64#64) s0.regs.regs ∗
      memRegion (s0.sp - 64#64 + 48#64) 16) ∗ ((s0.regs.regs 0#5 ↦ₛ cb) ∗
      roData pl ∗ R)) (by ac_rfl)) (savA_region _ _)
  exact Satisfies.of_eq hf (by
    simp only [stackFrame, show (BitVec.ofNat 64 64 : BitVec 64) = 64#64 from rfl, mkS_mem]; ac_rfl)

theorem aad_long : publicOk "CRYPTO_gcm128_aad" (AesGcmDebianAll.gcmAadLongSpec 64 gcmRepAll) := by
  refine publicOk_of 59528 exp_aad sym_aad (mem_of_lookup sym_aad) ?_
  intro cpu pl ex hE x R s0 hpc hrun hpre hal hCL
  obtain ⟨cfg, kp, cb, key, iv, A⟩ := x
  have e0 : s0.readReg64 .x0 = s0.regs.regs 0#5 := rfl
  have e2 : s0.readReg64 .x2 = s0.regs.regs 2#5 := rfl
  simp only [AesGcmDebianAll.gcmAadLongSpec, e0, e2, sepConj_assoc] at hpre
  rw [sat_pure_sep] at hpre
  obtain ⟨⟨hcb, hR, hlim⟩, hpre⟩ := hpre
  have hP := placeable hE
  have hmsg : MsgRep cb key iv A none := by unfold gcmRepAll at hR; exact hR.2.2.2
  have h48 : uAt 8 cb 48 = A.length := hmsg.2.1
  have h56 : uAt 8 cb 56 = 0 := hmsg.2.2.1
  refine reach_entry hpc ?_
  have hm : s0.mem ⊨ memRegion (s0.sp - 64#64) 64 ∗ (s0.regs.regs 0#5 ↦ₛ cb) ∗
      (roData pl ∗ R) :=
    Satisfies.of_eq hpre (by
      simp only [stackFrame, show (BitVec.ofNat 64 64 : BitVec 64) = 64#64 from rfl]; ac_rfl)
  refine aad_prologue hP hrun rfl hal hCL hcb hm ?_
  intro m' x0 x20 hCL' h0v h20 hm'
  have h20' : x20 = 0#64 := by
    apply BitVec.eq_of_toNat_eq; rw [h20, h56]; rfl
  refine Reach.mk hrun (fa hP hCL' 7 59556 _ (.cbz .W64 true (.gpr 20#5) 0x108#64) rfl (by decide)
    rfl) ?_
  rw [ex_cbnz64 _ (by decide)]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  rw [if_pos h20', pc4]
  refine Reach.mk hrun (fa hP hCL' 8 _ _
    (.addSubShift .W64 .ADDS (.gpr 0#5) (.gpr 0#5) (.gpr 2#5) .LSL 0) rfl (by decide) rfl) ?_
  rw [ex_adds _ _ _ (by decide) (by decide) (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  refine Reach.mk hrun (fa hP hCL' 9 _ _
    (.logicalShift .W64 .ORR (.gpr 21#5) .xzr (.gpr 1#5) .LSL 0) rfl (by decide) rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrun (fa hP hCL' 10 _ _
    (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 2#5) .LSL 0) rfl (by decide) rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrun (fa hP hCL' 11 _ _ (.moveWide .W64 .MOVZ (.gpr 1#5) 0x2000#16 48) rfl
    (by decide) rfl) ?_
  rw [ex_movz64hw _ (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  refine Reach.mk hrun (fa hP hCL' 12 _ _
    (.condCompareReg .W64 true (.gpr 0#5) (.gpr 1#5) 0x2#4 .CC) rfl (by decide) rfl) ?_
  rw [ex_ccmpR _ _ (by decide) (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  refine Reach.mk hrun (fa hP hCL' 13 _ _ (.bCond .HI 0xe8#64) rfl (by decide) rfl) ?_
  rw [ex_bcond, hi_limit, if_pos (by
      rw [decide_eq_true_eq, h0v, h48]
      show 2 ^ 61 < _
      exact hlim),
    br_to _ _ _ 59812 (by rfl)]
  refine Reach.mk hrun (fa hP hCL' 71 59812 _ (.moveWide .W32 .MOVN (.gpr 0#5) 0x0000#16 0) rfl
    (by decide) rfl) ?_
  rw [ex_movn32 _ (by decide), pc4]
  refine Reach.mk hrun (fa hP hCL' 72 _ _ (.b 0xffffffffffffff88#64) rfl (by decide) rfl) ?_
  rw [ex_b, br_to _ _ _ 59696 (by rfl)]
  refine aad_epilogue hP hrun (r0 := s0.regs.regs) rfl hal hCL' hm' ?_ (fun r' h0 hcs => ?_)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp (config := { decide := true }) [upd_apply]
  refine Reach.done (done_of_mkS hrun rfl rfl hcs (fun _ _ _ => rfl) ?_)
  simp only [AesGcmDebianAll.gcmAadLongSpec, e0, sepConj_assoc]
  rw [sat_pure_sep]
  refine ⟨?_, ?_⟩
  · simp (config := { decide := true }) [State.readReg32, Reg.x0, h0, upd_apply]
  have hf := sat_sep_mono (Satisfies.of_eq hm' (Q := (SavA (s0.sp - 64#64) s0.regs.regs ∗
      memRegion (s0.sp - 64#64 + 48#64) 16) ∗ ((s0.regs.regs 0#5 ↦ₛ cb) ∗
      roData pl ∗ R)) (by ac_rfl)) (savA_region _ _)
  exact Satisfies.of_eq hf (by
    simp only [stackFrame, show (BitVec.ofNat 64 64 : BitVec 64) = 64#64 from rfl, mkS_mem]; ac_rfl)

end AesGcm128.A

end
end

section
section
open AesGcmDebianAll

theorem AesGcmDebianAll.gcm_refusals_ok_dev :
    publicOk "CRYPTO_gcm128_aad" (gcmAadLateSpec 64 gcmRepAll) ∧
    publicOk "CRYPTO_gcm128_aad" (gcmAadLongSpec 64 gcmRepAll) ∧
    publicOk "CRYPTO_gcm128_encrypt" (gcmCryptLongSpec 256 gcmRepAll) ∧
    publicOk "CRYPTO_gcm128_decrypt" (gcmCryptLongSpec 224 gcmRepAll) ∧
    publicOk "CRYPTO_gcm128_encrypt_ctr32" (gcmCryptLongSpec 1888 gcmRepAll) ∧
    publicOk "CRYPTO_gcm128_decrypt_ctr32" (gcmCryptLongSpec 1888 gcmRepAll) :=
  ⟨AesGcm128.A.aad_late, AesGcm128.A.aad_long, AesGcm128.A.enc_refuse, AesGcm128.A.dec_refuse,
    AesGcm128.A.ectr_refuse, AesGcm128.A.dctr_refuse⟩

end
end

section
open AesGcmDebianAll

theorem solution :
    publicOk "CRYPTO_gcm128_aad" (gcmAadLateSpec 64 gcmRepAll) ∧
    publicOk "CRYPTO_gcm128_aad" (gcmAadLongSpec 64 gcmRepAll) ∧
    publicOk "CRYPTO_gcm128_encrypt" (gcmCryptLongSpec 256 gcmRepAll) ∧
    publicOk "CRYPTO_gcm128_decrypt" (gcmCryptLongSpec 224 gcmRepAll) ∧
    publicOk "CRYPTO_gcm128_encrypt_ctr32" (gcmCryptLongSpec 1888 gcmRepAll) ∧
    publicOk "CRYPTO_gcm128_decrypt_ctr32" (gcmCryptLongSpec 1888 gcmRepAll) := by
  apply AesGcmDebianAll.gcm_refusals_ok_dev <;> assumption

end
