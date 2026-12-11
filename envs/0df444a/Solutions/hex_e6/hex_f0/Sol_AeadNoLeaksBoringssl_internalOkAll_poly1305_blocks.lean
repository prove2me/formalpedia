-- Prove2me | solution 1 for AeadNoLeaksBoringssl.internalOkAll_poly1305_blocks
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-11T01:22:46.634134+00:00
-- url     : https://prove2.me/submissions/f73f23d3-b37a-48bb-9406-f03bc486cf2a

import Definitions.hex_46.hex_11.Def_AeadNoLeaksBoringssl_Spec
import Mathlib.Tactic.IntervalCases
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Mathlib.Data.List.Induction
import Definitions.hex_2e.hex_e4.Def_ChachaPolyBoringssl_AeadSpecV2
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Definitions.hex_88.hex_d4.Def_ChachaPolyBoringssl_PolyRepV2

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
theorem holds_pointsTo8RO_iff {a : BitVec 64} {v : BitVec 8} {h : Heap} :
    (pointsTo8RO a v).holds h ↔ h = Heap.singletonRO a v := Iff.rfl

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

/-- Left commutativity of separating conjunction: `P ∗ (Q ∗ R) = Q ∗ (P ∗ R)`. -/
theorem sepConj_left_comm (P Q R : SepProp) : (P ∗ (Q ∗ R)) = (Q ∗ (P ∗ R)) := by
  rw [← sepConj_assoc, sepConj_comm P Q, sepConj_assoc]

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

theorem bytesRO_phys : ∀ {a : BitVec 64} {bs : List (BitVec 8)} {h : Heap},
    (a ↦ᵣ bs).holds h → ∀ (j : Nat) (hj : j < bs.length),
      h.phys (a + BitVec.ofNat 64 j) = some (.ro bs[j])
  | _, [], _, _, j, hj => by simp at hj
  | a, b :: bs, h, hh, j, hj => by
    obtain ⟨h1, h2, hd, rfl, h1e, h2h⟩ := SepProp.holds_sepConj_iff.mp hh
    rw [holds_pointsTo8RO_iff] at h1e; subst h1e
    cases j with
    | zero => simp [Heap.union, Heap.singletonRO]
    | succ j =>
      have ih := bytesRO_phys h2h j (by simp at hj; omega)
      have ha : a + BitVec.ofNat 64 (j + 1) = a + 1#64 + BitVec.ofNat 64 j := by
        rw [BitVec.add_assoc]; congr 1; bv_omega
      rw [ha]
      by_cases hne : a + 1#64 + BitVec.ofNat 64 j = a
      · -- both sides own the same read-only cell: the values agree by disjointness
        rcases hd.1 a with h0 | h0 | ⟨c, h1c, h2c⟩
        · simp [Heap.singletonRO] at h0
        · rw [← hne] at h0; rw [ih] at h0; cases h0
        · simp only [Heap.singletonRO, if_true, Option.some.injEq, HeapCell.ro.injEq] at h1c
          rw [← hne] at h2c; rw [ih] at h2c
          simp only [Option.some.injEq, HeapCell.ro.injEq] at h2c
          simp only [Heap.union, Heap.singletonRO, hne, if_true, List.getElem_cons_succ]
          rw [h1c, h2c]
      · simp only [Heap.union, Heap.singletonRO, hne, if_false, ih, List.getElem_cons_succ]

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

theorem sat_bytesRO_read {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ᵣ bs) ∗ F) (j : Nat) (hj : j < bs.length) :
    m.read8 (a + BitVec.ofNat 64 j) = bs[j] ∧ (m.perm (a + BitVec.ofNat 64 j)).r = true ∧
      m.isLazyFree (a + BitVec.ofNat 64 j) = false := by
  obtain ⟨h, hh, hm⟩ := SepProp.satisfies_iff.mp hs
  obtain ⟨h1, h2, hd, rfl, h1h, _⟩ := SepProp.holds_sepConj_iff.mp hh
  have hp := bytesRO_phys h1h j hj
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

end Arm64
end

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

namespace AeadNoLeaksFw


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

theorem mkS_self (s : State) : mkS s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs = s := rfl

/-- Register reads of the entry state, as `mkS` sees them. -/
theorem readGpr_eq (s : State) (i : BitVec 5) (h : i ≠ 31#5) :
    s.readReg64 (.gpr i) = s.regs.regs i := by
  simp [State.readReg64, RegFile.read, h]

end AeadNoLeaksFw
end

section
/-! # Execution by backward chaining, and the loop rules

`Reach cpu p s Q`: from `s` the program `p` reaches a state satisfying `Q` on `cpu`. `Reach.mk` runs one fetched
instruction on an abstract state `mkS …`; `Reach.mkC` also keeps track of the loaded code.
`Reach.loop` and `Reach.loop_from` are induction on the number of iterations left. -/

set_option autoImplicit false

namespace AeadNoLeaksFw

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

end AeadNoLeaksFw
end

section
/-! # The placed program: environment, hooks, and instruction fetch through code slices

`P pl ex` is `bsslAeadLib.program pl ex`. No hook has its entry point inside the text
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

namespace AeadNoLeaksFw

open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState 
open AeadNoLeaksBoringssl

abbrev P (pl : Placement) (ex : String → Option (State → State)) : Program :=
  bsslAeadLib.program pl ex

abbrev T : CodeBlock := bsslAeadText

theorem lib_text : bsslAeadLib.text = bsslAeadText := by
  unfold bsslAeadLib; rfl

theorem text_code : bsslAeadText.code = bsslAeadPlacedCode := by
  unfold bsslAeadText; rfl

theorem code_length : bsslAeadPlacedCode.length = 28888 := by decide +kernel

theorem text_length : bsslAeadLib.text.code.length = 28888 := by
  rw [lib_text, text_code, code_length]

theorem text_externs : bsslAeadText.externs =
    ["OPENSSL_memory_alloc", "OPENSSL_memory_free", "__errno_location", "abort", "calloc", "free",
      "malloc", "memmove", "memset", "pthread_getspecific", "pthread_key_create", "pthread_mutex_lock",
      "pthread_mutex_unlock", "pthread_once", "pthread_setspecific"] := by unfold bsslAeadText; rfl

theorem text_align : bsslAeadText.align = 64 := by unfold bsslAeadText; rfl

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
    (bsslAeadLib.text.patched pl).length = 28888 := by
  rw [patched_length_gen, text_length]

theorem prog_code (pl : Placement) (ex : String → Option (State → State)) :
    (P pl ex).code = bsslAeadLib.text.patched pl := by
  rw [P, PlacedLib.program]

theorem prog_base (pl : Placement) (ex : String → Option (State → State)) :
    (P pl ex).base = pl.base := by
  rw [P, PlacedLib.program]

/-! ## The environment -/

section
variable {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}

theorem placeable (h : EnvOk cpu env ex) : bsslAeadLib.Placeable env.pl := h.2.1
theorem linkOk (h : EnvOk cpu env ex) : Link.PlacedLib.LinkOk bsslAeadLib env.pl ex := h.2.2.1
theorem hooksOk (h : EnvOk cpu env ex) : HooksOk env ex := h.2.2.2.2.2.2.1

end

theorem textPlaceable {pl : Placement} (hP : bsslAeadLib.Placeable pl) :
    bsslAeadText.Placeable pl := lib_text ▸ hP.text

theorem base_mod4 {pl : Placement} (hP : bsslAeadLib.Placeable pl) :
    pl.base.toNat % 4 = 0 := by
  have := (textPlaceable hP).base_aligned
  rw [text_align] at this; omega

theorem base_nowrap {pl : Placement} (hP : bsslAeadLib.Placeable pl) :
    pl.base.toNat + 28888 ≤ 2 ^ 64 := by
  have := (textPlaceable hP).no_wrap
  rwa [text_code, code_length] at this

/-! ## Hooks -/

theorem stub_far {pl : Placement} (hP : bsslAeadLib.Placeable pl) (e : String)
    (he : e ∈ bsslAeadText.externs) : 28888 ≤ (pl.ρ e - pl.base).toNat := by
  have := ((textPlaceable hP).externs_ok e he).2
  rwa [text_code, code_length] at this

theorem prog_externAt (pl : Placement) (ex : String → Option (State → State)) (a : BitVec 64) :
    (P pl ex).externAt? a =
      ((bsslAeadText.externs.map fun e' => (e', (pl.ρ e' - pl.base).toNat)).findSome?
        (fun (n, o) => if o == (a - pl.base).toNat then ex n else none)).or
      (bsslAeadText.symbols.findSome?
        (fun (n, o) => if o == (a - pl.base).toNat then (none : Option (State → State)) else none)) := by
  simp only [Program.externAt?, Program.hookAtOff?, P, PlacedLib.program, lib_text]

theorem findSome_none {α β : Type} (L : List α) (f : α → Option β) (h : ∀ x ∈ L, f x = none) :
    L.findSome? f = none := by
  rw [List.findSome?_eq_none_iff]; exact h

/-- No hook has its entry point inside the text block. -/
theorem hook_none_in {pl : Placement} (hP : bsslAeadLib.Placeable pl)
    (ex : String → Option (State → State)) {off : Nat} (hoff : off < 28888) :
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

theorem externFns_eq : Link.PlacedLib.externFns bsslAeadLib =
    bsslAeadText.externs := by
  unfold Link.PlacedLib.externFns
  rw [lib_text, text_externs]
  unfold bsslAeadLib bsslAeadData
  decide

/-- Under `LinkOk`, the hook found at an external function's address is its own. -/
theorem hook_extern {pl : Placement} {ex : String → Option (State → State)}
    (hL : Link.PlacedLib.LinkOk bsslAeadLib pl ex) (e : String)
    (he : e ∈ bsslAeadText.externs) :
    (P pl ex).externAt? (pl.ρ e) = ex e := by
  have h := findSome_stub hL.1 e (externFns_eq ▸ he) bsslAeadText.externs
    (fun x hx => externFns_eq ▸ hx)
  have hany : bsslAeadText.externs.any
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
    (hal : off % 4 = 0) (hlen : off + 4 ≤ 28888) (hk : k < 4) :
    m.read8 (pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) =
      (bsslAeadLib.text.patchedWord pl off).extractLsb' (8 * k) 8 ∧
    m.perm (pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) = some Perm.rx := by
  have hl : (P pl ex).code.length = 28888 := by rw [prog_code]; exact patched_length pl
  have h := codeLoaded_cell hCL (off + k) (by omega)
  have ha : pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k =
      (P pl ex).base + BitVec.ofNat 64 (off + k) := by
    rw [prog_base, pc_add]
  rw [ha]
  refine ⟨?_, h.2⟩
  rw [h.1]
  have ht := take4_drop_patched (blk := bsslAeadLib.text) (pl := pl) hal
    (by rw [text_length]; exact hlen)
  have e1 : (P pl ex).code[off + k]'(by omega) =
      (((bsslAeadLib.text.patched pl).drop off).take 4)[k]'(by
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
    (hP : bsslAeadLib.Placeable pl)
    (hCL : (P pl ex).CodeLoaded m) {off : Nat} (hal : off % 4 = 0) (hlen : off + 4 ≤ 28888) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      decode (bsslAeadText.patchedWord pl off) := by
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
  simp only [Program.fetchMem, hook_none_in hP ex (show off < 28888 by omega), Option.isSome_none,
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
    (h : bsslAeadText.relocAt? off = none) :
    bsslAeadText.patchedWord pl off = bsslAeadText.wordAt off := by
  simp [CodeBlock.patchedWord, h]

/-! ## Code slices -/

/-- The bytes of the code at offset `F` are the little-endian words `W`. Prove it once per
function (or per segment) by `unfold Slice; decide +kernel`. -/
def Slice (F : Nat) (W : List (BitVec 32)) : Prop :=
  (bsslAeadPlacedCode.drop F).take (4 * W.length) = W.flatMap bytesOfWordLE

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
    (hi : i < W.length) : bsslAeadText.wordAt (F + 4 * i) = W[i] := by
  unfold CodeBlock.wordAt
  rw [text_code]
  exact wordOfBytesLE_flatMap W i hi _ F S

/-- Fetch of the unrelocated instruction `i` of a slice, at offset `off = F + 4 i`. -/
theorem fetch_slice {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : bsslAeadLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m)
    {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (i off : Nat) {w : BitVec 32} {ins : Instr}
    (hw : W[i]? = some w) (hoff : off = F + 4 * i ∧ off % 4 = 0 ∧ off + 4 ≤ 28888)
    (hr : bsslAeadText.relocAt? off = none) (hd : decode w = some ins) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some ins := by
  obtain ⟨hi, hw'⟩ := List.getElem?_eq_some_iff.mp hw
  rw [fetch_word hP hCL hoff.2.1 hoff.2.2, patchedWord_plain pl hr, hoff.1,
    wordAt_of_slice S i hi, hw', hd]

/-- No relocation lies in `[F, F + len)`: then `relocAt?` is `none` there. -/
theorem relocAt_none_of_range {F len off : Nat}
    (h : (bsslAeadText.relocs.all fun r => decide (r.off < F ∨ F + len ≤ r.off)) = true)
    (h1 : F ≤ off) (h2 : off < F + len) : bsslAeadText.relocAt? off = none := by
  unfold CodeBlock.relocAt?
  rw [List.find?_eq_none]
  intro r hr
  have := of_decide_eq_true (List.all_eq_true.mp h r hr)
  simp only [beq_iff_eq]; omega

/-! ## Function addresses -/

theorem fnAddr_of {pl : Placement} {name : String} {off : Nat}
    (h : lookup name bsslAeadText.symbols = some off) :
    bsslAeadLib.fnAddr pl name = pl.base + BitVec.ofNat 64 off := by
  simp only [PlacedLib.fnAddr, lib_text, h, Option.getD_some]

end AeadNoLeaksFw
end

section
/-! # One lemma per integer instruction shape, on abstract states `mkS` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksFw

open Arm64 Arm64.Obj

theorem awc_false_fst (x y : BitVec 64) : (AddWithCarry64 x y false).1 = x + y := by
  apply BitVec.eq_of_toNat_eq
  simp [AddWithCarry64, BitVec.toNat_setWidth]
  omega

theorem awc_sub (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).1 = x - y := by
  simp only [AddWithCarry64, if_true]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have hx := x.isLt; have hy := y.isLt
  omega

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_strb_reg (t n k : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    (hw : m.canWrite (r n + r k) 1 = true) :
    execInstWithSvc svc (.str .B8 (.gpr t) (.RegOffset (.gpr n) (.gpr k) .UXTX 0))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write8 (r n + r k) ((r t).truncate 8)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, extendVal, hw, ht, hn,
    hk, Memory.writeSized, AddrMode.baseReg]

theorem ex_add_gpr_sp (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .ADD (.gpr d) .sp imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (sp + imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_false_fst, hd]

theorem ex_sub_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUB (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n - imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_sub, hd, hn]

theorem ex_cmp_imm (n : BitVec 5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUBS .xzr (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp (AddWithCarry64 (r n) (~~~(imm.zeroExtend 64)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, hn]

theorem ex_orr_shift (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    (sh : ShiftType) (amt : Nat) :
    execInstWithSvc svc (.logicalShift .W64 .ORR (.gpr d) (.gpr n) (.gpr k) sh amt)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n ||| shift64 (r k) sh amt)) sp ps m v := by
  simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, shiftVal, hd, hn, hk]

theorem ex_bitfield (op : BitfieldOp) (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5)
    (immr imms : Nat) :
    execInstWithSvc svc (.bitfield .W64 op (.gpr d) (.gpr n) immr imms) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (evalBitfield .W64 op (r d) (r n) immr imms)) sp ps m v := by
  simp [execInstWithSvc, State.readReg, State.writeReg, hd, hn]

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

theorem ex_ldrb_reg (t n k : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    (hr : m.canRead (r n + r k) 1 = true) :
    execInstWithSvc svc (.ldr .W32 .B8 false (.gpr t) (.RegOffset (.gpr n) (.gpr k) .UXTX 0))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r t ((m.read8 (r n + r k)).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, extendVal, hr, ht,
    hn, hk, Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_cmp_reg (n k : BitVec 5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp (AddWithCarry64 (r n) (~~~(r k)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64, hn, hk]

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
theorem ne_cmp (x y : BitVec 64) :
    ConditionHolds .NE (AddWithCarry64 x (~~~y) true).2 = decide (x ≠ y) := by
  simp only [ConditionHolds, res_eq]; simp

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

end AeadNoLeaksFw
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

namespace AeadNoLeaksFw

variable {cpu : Arm64.V2.Cpu}

open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState 
open AeadNoLeaksBoringssl

/-! ## Decoding by masks -/

theorem beq_false_of_mask {w K A M C : BitVec 32} (hK : w &&& K = A) (h : C &&& K ≠ A &&& M) :
    (w &&& M == C) = false := by
  simp only [beq_eq_false_iff_ne]
  intro he; apply h; rw [← he, ← hK, BitVec.and_assoc, BitVec.and_comm M K, ← BitVec.and_assoc]

theorem beq_false_of_mask' {w K A C : BitVec 32} (hK : w &&& K = A) (h : C &&& K ≠ A) :
    (w == C) = false := by
  simp only [beq_eq_false_iff_ne]
  intro he; apply h; rw [← he, hK]

theorem decode_branch (w : BitVec 32) (hK : w &&& 0x7c000000#32 = 0x14000000#32) :
    decode w = some (if w.getLsbD 31 then .bl (((w.extractLsb' 0 26).signExtend 64) <<< 2)
      else .b (((w.extractLsb' 0 26).signExtend 64) <<< 2)) := by
  rw [decode]
  simp (config := {maxSteps := 4000000}) (disch := decide) only [beq_false_of_mask hK,
    beq_false_of_mask' hK, Bool.false_and, Bool.or_false, if_false, Bool.false_eq_true]
  rw [if_pos (by simpa using hK)]
  split <;> rfl

/-! ## Page arithmetic -/

theorem hi_bits27 (D : BitVec 64) (h1 : -(2^27:Int) ≤ D.toInt) (h2 : D.toInt < 2^27) :
    ∀ i, 27 ≤ i → i < 64 → D.getLsbD i = D.getLsbD 27 := by
  intro i hi1 hi2
  rw [BitVec.toInt_eq_toNat_cond] at h1 h2
  have hlt := D.isLt
  simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  interval_cases i <;> (try simp only [decide_eq_decide]) <;> (try split at h1) <;> omega

/-! ## The patched words decode -/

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

theorem reloc_range {pl : Placement} (hP : bsslAeadLib.Placeable pl) {off : Nat}
    {r : RelocEntry} (h : T.relocAt? off = some r) :
    off % 4 = 0 ∧ off + 4 ≤ 28888 ∧
      T.relocInRange pl r.kind off (pl.base + BitVec.ofNat 64 off) (T.relocTarget pl off r) := by
  have := (textPlaceable hP).relocs_ok r (reloc_mem h)
  rw [reloc_off h, show T.code = bsslAeadPlacedCode from text_code, code_length] at this
  exact this

/-! ## Branches -/

theorem fetch_branch {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : bsslAeadLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) {off : Nat}
    {r : RelocEntry} (h : T.relocAt? off = some r) (hk : r.kind = .call26 ∨ r.kind = .jump26)
    (hb : T.b2bNext? r = none) (hnw : T.weakRefs.contains r.sym = false) {w : BitVec 32}
    (hw : T.wordAt off = w) (hW : w &&& 0x7c000000#32 = 0x14000000#32) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      some (if w.getLsbD 31 then .bl (T.target pl r - (pl.base + BitVec.ofNat 64 off))
        else .b (T.target pl r - (pl.base + BitVec.ofNat 64 off))) := by
  obtain ⟨hal, hlen, hr⟩ := reloc_range hP h
  have ht : T.relocTarget pl off r = T.target pl r := by
    unfold CodeBlock.relocTarget; rw [hb]; split <;> simp_all
  have hnu : T.undefWeakBranch pl r = false := by
    unfold CodeBlock.undefWeakBranch; rw [hnw]; rfl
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
    (hP : bsslAeadLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) {off : Nat}
    {r : RelocEntry} (h : T.relocAt? off = some r) (hk : r.kind = .call26)
    (hb : T.b2bNext? r = none) (hnw : T.weakRefs.contains r.sym = false)
    (hw : T.wordAt off = 0x94000000#32) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      some (.bl (T.target pl r - (pl.base + BitVec.ofNat 64 off))) := by
  rw [fetch_branch hP hCL h (Or.inl hk) hb hnw hw (by decide)]; rfl

/-- The target of a relocation against an external symbol with addend `0`. -/
theorem target_extern {pl : Placement} {r : RelocEntry} {sym : String} (hs : r.sym = sym)
    (ha : r.addend = 0) (hx : lookup sym T.symbols = none) : T.target pl r = pl.ρ sym := by
  unfold CodeBlock.target addSignedAddr CodeBlock.resolve
  rw [hs, ha, hx]; rfl

/-! ## `ADRP` and `ADD :lo12:`, not adjacent -/

/-! ## The adjacent `ADRP`+`ADD` pair -/

/-! ## GOT accesses -/

end AeadNoLeaksFw
end

section
/-! # Loads and stores inside owned or read-only byte lists; stack regions

* `memRegion_split`, `memRegion_merge`: stack frames.
* `Readable m a bs`: the bytes of `bs` at `a` are readable and hold `bs` (from `a ↦ₛ bs` or
  `a ↦ᵣ bs`), with `read128_of`, `read64_of`, `read32_of`, `canRead_slice`.
* `sat_write128`, `sat_write64'`: a store inside owned bytes. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksFw

open Arm64 Arm64.Obj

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

theorem readable_of_ro {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ᵣ bs) ∗ F) : Readable m a bs :=
  fun j hj => sat_bytesRO_read hs j hj

theorem readable_of_bytesIn {m : Memory} {ro : Bool} {a : BitVec 64} {bs : List (BitVec 8)}
    {F : SepProp} (hs : m ⊨ ChachaPolyBoringsslV2.bytesIn ro a bs ∗ F) : Readable m a bs := by
  cases ro
  · exact readable_of_rw hs
  · exact readable_of_ro hs

theorem add_add_ofNat (a : BitVec 64) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-! ## Writing -/

/-- The memory bytes `readBytes` returns are `bs` when they are readable as `bs`. -/
theorem readable_take_drop {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off n : Nat) : Readable m (a + BitVec.ofNat 64 off) ((bs.drop off).take n) := by
  intro j hj
  simp only [List.length_take, List.length_drop] at hj
  have := h (off + j) (by omega)
  rw [add_add_ofNat]
  simpa using this

end AeadNoLeaksFw
end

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

namespace AeadNoLeaksFw

variable {cpu : Arm64.V2.Cpu}

open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState 
open AeadNoLeaksBoringssl
open VerifiedLibraries.Musl

/-! ## Judgments -/

/-- What the library lends every call beside the precondition: the read-only data objects and the
two weak GOT slots (`withData`). -/
def Lent (pl : Placement) : SepProp := roData pl ∗ weakGot pl

/-- The goal of a run: the final state of the subroutine entered at `s0` (a normal return). -/
def Done {α : Type} (pl : Placement) (spec : Spec α) (x : α) (R : SepProp) (s0 sf : State) : Prop :=
  Returned s0 sf ∧ CallingConventionPreserved s0 sf ∧
    (sf.mem ⊨ spec.post x s0 sf ∗ Lent pl ∗ R)

/-- The general goal of a run: any outcome the spec (with the lent data) allows. -/
def Outcome {α : Type} (pl : Placement) (spec : Spec α) (x : α) (R : SepProp) (s0 sf : State) : Prop :=
  SubroutineOutcome (withData pl spec) x R s0 sf

theorem outcome_of_done {α : Type} {pl : Placement} {spec : Spec α} {x : α} {R : SepProp}
    {s0 sf : State} (h : Done pl spec x R s0 sf) : Outcome pl spec x R s0 sf :=
  Or.inl ⟨h.1, h.2.1, Satisfies.of_eq h.2.2 (by simp only [withData, Lent, sepConj_assoc])⟩

/-- The hypotheses of a run from the entry of a judgment: `EnvOk` unpacked by the caller (see
`Program`), the entry state running at `entry`, the precondition with `Lent` and the frame, the stack
aligned, the code loaded. -/
def EntryOk {α : Type} (cpu : V2.Cpu) (env : LibEnv) (ex : String → Option (State → State))
    (entry : BitVec 64) (spec : Spec α) (x : α) (R : SepProp) (s0 : State) : Prop :=
  EnvOk cpu env ex ∧ s0.pc = entry ∧ s0.status = .Running ∧
    (s0.mem ⊨ spec.pre x s0 ∗ Lent env.pl ∗ R) ∧ (s0.sp &&& 0b1111#64) = 0#64 ∧
    (P env.pl ex).CodeLoaded s0.mem

/-- `codeOkAll` from runs reaching any allowed outcome. -/
theorem codeOkAll_of' {α : Type} {entry : Placement → BitVec 64} {spec : V2.Cpu → LibEnv → Spec α}
    (h : ∀ (cpu : V2.Cpu) (env : LibEnv) (ex : String → Option (State → State)) (x : α) (R : SepProp)
      (s0 : State), EntryOk cpu env ex (entry env.pl) (spec cpu env) x R s0 →
        Reach cpu (P env.pl ex) s0 (Outcome env.pl (spec cpu env) x R s0)) :
    codeOkAll entry spec := by
  intro cpu env ex hE x R s0 hpc hrun hpre hal hCL
  obtain ⟨sf, hst, ho⟩ := h cpu env ex x R s0 ⟨hE, hpc, hrun,
    Satisfies.of_eq hpre (by simp only [withData, Lent, sepConj_assoc]),
    by simpa [State.spAligned] using hal, hCL⟩
  exact ⟨sf, hst, ho⟩

/-- `codeOkAll` from runs reaching a normal return. -/
theorem codeOkAll_of {α : Type} {entry : Placement → BitVec 64} {spec : V2.Cpu → LibEnv → Spec α}
    (h : ∀ (cpu : V2.Cpu) (env : LibEnv) (ex : String → Option (State → State)) (x : α) (R : SepProp)
      (s0 : State), EntryOk cpu env ex (entry env.pl) (spec cpu env) x R s0 →
        Reach cpu (P env.pl ex) s0 (Done env.pl (spec cpu env) x R s0)) :
    codeOkAll entry spec :=
  codeOkAll_of' fun cpu env ex x R s0 he =>
    Reach.mono (h cpu env ex x R s0 he) fun _ hd => outcome_of_done hd

/-- The entry address of a symbol of the block. -/
theorem fnAddr_entry {name : String} {off : Nat} (hsym : lookup name bsslAeadText.symbols = some off) :
    (fun pl => bsslAeadLib.fnAddr pl name) = fun pl => pl.base + BitVec.ofNat 64 off := by
  funext pl; exact fnAddr_of hsym

theorem internalOkAll_of {α : Type} {name : String} {spec : V2.Cpu → LibEnv → Spec α} (off : Nat)
    (hsym : lookup name bsslAeadText.symbols = some off)
    (hmem : name ∈ bsslAeadText.symbols.map Prod.fst)
    (h : codeOkAll (fun pl => pl.base + BitVec.ofNat 64 off) spec) :
    internalOkAll name spec :=
  ⟨hmem, by rw [show (fun pl => lib.fnAddr pl name) = _ from fnAddr_entry hsym]; exact h⟩

/-- A return from an abstract state: `pc` the entry `x30`, `sp` and the callee-saved registers
those of entry, and the postcondition in memory. -/
theorem done_of_mkS {α : Type} {pl : Placement} {spec : Spec α} {x : α} {R : SepProp}
    {s0 s1 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} (hrun : s1.status = .Running)
    (hpc : pc = s0.regs.regs 30#5) (hsp : sp = s0.sp)
    (hr : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → r k = s0.regs.regs k)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (v k).truncate 64 = (s0.vregs.regs k).truncate 64)
    (hpost : m ⊨ spec.post x s0 (mkS s1 pc r sp ps m v) ∗ Lent pl ∗ R) :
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

/-! ## Hooks -/

/-- At the address of the external function `e`, with the return address in `r 30`: the hook runs
and returns through its contract `spec`. -/
theorem hook_entry {α : Type} {pl : Placement} {ex : String → Option (State → State)}
    (hL : Link.PlacedLib.LinkOk bsslAeadLib pl ex) {e : String} (he : e ∈ bsslAeadText.externs)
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
    rw [mkS_pc, htgt, hook_extern hL e he, hf]
  have hst1 : Steps (P pl ex) (mkS sb tgt r sp ps m v) (f (mkS sb tgt r sp ps m v)) :=
    Steps.step (Step.externHook (by simpa using hrun) hat hkf hsym) (Steps.refl _)
  have hst : V2.Steps V2.isa cpu (P pl ex) (mkS sb tgt r sp ps m v) (f (mkS sb tgt r sp ps m v)) :=
    V2.Steps.step (V2.Step.externHook (by simpa using hrun) hat hkf hsym) (V2.Steps.refl _)
  refine Reach.steps hst ?_
  obtain ⟨h1, h2⟩ := ret_of_outcome hpan hexit hoom hout (codeLoaded_steps hst1 hCL)
  exact hcont _ h1 h2

section
variable {env : LibEnv} {ex : String → Option (State → State)}

theorem memset_hook (h : HooksOk env ex) : HookSat ex "memset" cryptoMemsetSpec.keepsTrace := h.1

end

theorem extern_memset : "memset" ∈ bsslAeadText.externs := by rw [text_externs]; decide

end AeadNoLeaksFw
end

section
/-! # One lemma per vector instruction shape, on abstract states `mkS`

Vector results are stated through `lo`, `hi` (the 64-bit halves), `pm` (the 64 × 64 carry-less
product) and `rev64`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksFw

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

end AeadNoLeaksFw
end

section
/-! # Abstract states with `RegFile` / `VRegFile` (the pilot's style), over the framework

`mkS s0 pc m ps rf vf` is the entry state `s0` with `pc`, memory, flags, general and vector
registers replaced; `Reach cpu pl ex Q s`: from `s` the placed program reaches a state satisfying `Q`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPolyPort

variable {cpu : Arm64.V2.Cpu}

open Arm64 Arm64.Obj
open AeadNoLeaksFw (P)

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

end ChachaPolyPort
end

section
/-! # One `Reach` transformer per instruction shape

Each `r_*` lemma reduces `Reach` at an abstract state to `Reach` at its successor, with the new
register value in a clean form (vector results through `Ghash.lo`/`hi`/`pm`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPolyPort

open Arm64 Arm64.Obj
open AeadNoLeaksFw (P lo hi pm revD trunc64_eq_lo ext8_eq)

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
  have _ := (@AeadNoLeaksFw.lo, @AeadNoLeaksFw.hi, @AeadNoLeaksFw.pm, @AeadNoLeaksFw.revD)
  have _ := @AeadNoLeaksFw.trunc64_eq_lo
  have _ := @AeadNoLeaksFw.ext8_eq
  have _ := @AeadNoLeaksFw.lo_append
  have _ := @AeadNoLeaksFw.hi_append
  have _ := @AeadNoLeaksFw.hi_lo_self
  ⟨()⟩

end ChachaPolyPort
end

section
/-! # Bytes of 128-bit values: memory loads, byte reversal, SP 800-38D block conversion -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPolyPort

open Arm64 Arm64.Obj
open AeadNoLeaksFw (lo hi revD lo_append hi_append)

end ChachaPolyPort
end

section
/-! # The shared stepping library for Debian's AArch64 AES-GCM (everything)

Import this module, or the parts: `MkS` (abstract states), `Exec` (`Reach`, loop rules),
`Program` (environment, hooks, fetch through code slices), `Int` / `Vec` (instruction lemmas),
`Reloc` (relocated instructions), `Mem` (loads and stores in owned bytes), `Call` (judgments,
calls, hooks). Namespace `AeadNoLeaksFw` (heap and separation-logic lemmas are in `Arm64`). -/
end

section
set_option autoImplicit false

namespace AeadNoLeaksK7

open Poly1305Boringssl

/-- The 32-bit little-endian word at byte offset `off` of `bs`, as a natural number. -/
def u32At (bs : List (BitVec 8)) (off : Nat) : Nat :=
  leBytesToNum ((bs.drop off).take 4)

/-- Limb `r_i` (`i ≤ 4`) of the state bytes `st`. -/
def rLimb (st : List (BitVec 8)) (i : Nat) : Nat := u32At st (4 * i)

/-- Limb `s_i` (`1 ≤ i ≤ 4`) of the state bytes `st`. -/
def sLimb (st : List (BitVec 8)) (i : Nat) : Nat := u32At st (16 + 4 * i)

/-- Limb `h_i` (`i ≤ 4`) of the state bytes `st`. -/
def hLimb (st : List (BitVec 8)) (i : Nat) : Nat := u32At st (36 + 4 * i)

/-- The number with radix-`2^26` limbs `f 0, …, f 4`. -/
def limbVal (f : Nat → Nat) : Nat :=
  f 0 + 2 ^ 26 * f 1 + 2 ^ 52 * f 2 + 2 ^ 78 * f 3 + 2 ^ 104 * f 4

/-- An invariant of the first 56 bytes of the state: `r_i` at most the masks
`CRYPTO_poly1305_init` applies, `s_i = 5 r_i`, and the accumulator limbs bounded
(`h0 < 2^31 + 2^29 + 2^27`, `h1, …, h4 < 2^26`). -/
def StateOk (st : List (BitVec 8)) : Prop :=
  st.length = 56 ∧
  rLimb st 0 ≤ 0x3ffffff ∧ rLimb st 1 ≤ 0x3ffff03 ∧ rLimb st 2 ≤ 0x3ffc0ff ∧
  rLimb st 3 ≤ 0x3f03fff ∧ rLimb st 4 ≤ 0x00fffff ∧
  (∀ i, 1 ≤ i → i ≤ 4 → sLimb st i = 5 * rLimb st i) ∧
  hLimb st 0 < 2 ^ 31 + 2 ^ 29 + 2 ^ 27 ∧ (∀ i, 1 ≤ i → i ≤ 4 → hLimb st i < 2 ^ 26)


end AeadNoLeaksK7
end

section
set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK7

open Arm64 Arm64.Obj AeadNoLeaksFw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl

/-- The placed program. -/
abbrev prog (pl : Placement) (ex : String → Option (State → State)) : Program := P pl ex

/-! ## Running with the code loaded

`Run cpu pl ex s Q`: if the code is loaded in `s`, the v2 run on `cpu` reaches a state satisfying `Q`. -/

def Run (cpu : V2.Cpu) (pl : Placement) (ex : String → Option (State → State)) (s : State)
    (Q : State → Prop) : Prop :=
  (prog pl ex).CodeLoaded s.mem → Reach cpu (prog pl ex) s Q

section
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}

theorem Run.done {s : State} {Q : State → Prop} (h : Q s) : Run cpu pl ex s Q :=
  fun _ => Reach.done h

theorem Run.congr {s s' : State} {Q : State → Prop} (h : s' = s)
    (H : Run cpu pl ex s' Q) : Run cpu pl ex s Q := by subst h; exact H

/-- One instruction, with its gate. -/
theorem Run.exec {s : State} {Q : State → Prop} {i : Instr}
    (hrun : s.status = .Running)
    (hf : (prog pl ex).CodeLoaded s.mem → (prog pl ex).fetchMem s.mem s.pc = some i)
    (hg : Gate cpu i)
    (h : Run cpu pl ex (execInstWithSvc (evalSvc (prog pl ex).svc) i s) Q) : Run cpu pl ex s Q := by
  intro hCL
  have hst : Step (prog pl ex) s (execInstWithSvc (evalSvc (prog pl ex).svc) i s) := Step.exec hrun (hf hCL)
  exact Reach.exec hrun (hf hCL) hg
    (h (Arm64Facts.steps_codeLoaded_v2 (Steps.step hst (Steps.refl _)) hCL))

/-- One instruction at an abstract state; the gate is discharged as in `AeadNoLeaksFw.Reach.mk`. -/
theorem Run.mk {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
    {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    {Q : State → Prop} {i : Instr} (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc = some i)
    (h : Run cpu pl ex (execInstWithSvc (evalSvc (prog pl ex).svc) i (mkS s0 pc r sp ps m v)) Q)
    (hg : Gate cpu i := by
      first
        | exact Gate.of_has ‹CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q :=
  Run.exec hrun hf hg h

/-- A hooked external function `e` called by `bl` from `pc`: its contract `spec` runs, then the
caller continues at `pc + 4` (as `AeadNoLeaksFw.hook_entry`). -/
theorem Run.hook {α : Type} (hL : Link.PlacedLib.LinkOk bsslAeadLib pl ex) {e : String}
    (he : e ∈ bsslAeadText.externs) (spec : Spec α) (x : α) (hs : HookSat ex e spec.keepsTrace)
    (hpan : ∀ x s s', spec.onPanic x s s' = ⌜False⌝)
    (hexit : ∀ x c s s', spec.onExit x c s s' = ⌜False⌝)
    (hoom : ∀ x s s', spec.onOom x s s' = ⌜False⌝)
    {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop} (F : SepProp)
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc = some (.bl (pl.ρ e - pc)))
    (hal : sp &&& 0b1111#64 = 0#64)
    (hpre : m ⊨ spec.pre x (mkS s0 (pl.ρ e) (upd r 30#5 (pc + 4#64)) sp ps m v) ∗ F)
    (hcont : ∀ sf : State, sf.status = .Running → sf.trace = s0.trace → sf.pc = pc + 4#64 → sf.sp = sp →
      KeptRegs sf r →
      (∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 → (sf.vregs.regs k).truncate 64 = (v k).truncate 64) →
      (sf.mem ⊨ spec.post x (mkS s0 (pl.ρ e) (upd r 30#5 (pc + 4#64)) sp ps m v) sf ∗ F) →
      Run cpu pl ex sf Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  refine Run.mk hrun hf ?_
  rw [ex_bl]
  have epc : pc + (pl.ρ e - pc) = pl.ρ e := by bv_omega
  rw [epc]
  intro hCL
  refine hook_entry hL he spec.keepsTrace x hs hpan hexit hoom rfl F hrun hal hCL hpre ?_
  intro sf hret hpost
  have hpc : sf.pc = pc + 4#64 := by rw [hret.pc]; simp
  have h2 : sf.mem ⊨ ⌜sf.trace = s0.trace⌝ ∗
      (spec.post x (mkS s0 (pl.ρ e) (upd r 30#5 (pc + 4#64)) sp ps m v) sf ∗ F) :=
    Satisfies.of_eq hpost (by simp only [Arm64.Spec.keepsTrace, sepConj_assoc]; rfl)
  rw [sat_pure_sep] at h2
  refine hcont sf hret.running h2.1 hpc hret.sp ?_ hret.vkept h2.2 hret.code
  intro k hk1 hk2
  rw [hret.kept k hk1 hk2, upd_apply, if_neg]
  intro e; subst e; simp at hk2

end

end AeadNoLeaksK7
end

section
set_option autoImplicit false

namespace AeadNoLeaksK7

open Arm64 Arm64.Obj AeadNoLeaksFw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl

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

/-- Owned bytes are readable and writable. -/
theorem sat_bytes_canRW {m : Memory} {a : BitVec 64} {K : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ K) ∗ F) : m.canRead a K.length = true ∧ m.canWrite a K.length = true := by
  refine ⟨canRead_of fun i hi => ?_, canWrite_of fun i hi => (sat_bytes_read hs i hi).2.1⟩
  have := sat_bytes_read hs i hi
  rw [this.2.1]; exact ⟨rfl, this.2.2⟩

/-! ## Words as byte lists -/

/-- The 4 little-endian bytes of a 32-bit word. -/
def unpack32 (v : BitVec 32) : List (BitVec 8) :=
  [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8]

@[simp] theorem unpack32_length (v : BitVec 32) : (unpack32 v).length = 4 := rfl

theorem leBytesToNum_unpack32 (v : BitVec 32) :
    Poly1305Boringssl.leBytesToNum (unpack32 v) = v.toNat := by
  simp only [unpack32, Poly1305Boringssl.leBytesToNum, List.foldr_cons, List.foldr_nil,
    BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have := v.isLt
  omega

theorem leBytesToNum_unpack64 (v : BitVec 64) :
    Poly1305Boringssl.leBytesToNum (unpack64 v) = v.toNat := by
  simp only [unpack64, Poly1305Boringssl.leBytesToNum, List.foldr_cons, List.foldr_nil,
    BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have := v.isLt
  omega

theorem or8 (x y : Nat) (hy : y < 2 ^ 8) : x <<< 8 ||| y = x * 2 ^ 8 + y := by
  rw [← Nat.shiftLeft_add_eq_or_of_lt hy, Nat.shiftLeft_eq]

/-! ## Reads and writes of a whole small list -/

theorem list4 {K : List (BitVec 8)} (h : K.length = 4) :
    ∃ b0 b1 b2 b3, K = [b0, b1, b2, b3] := by
  match K, h with
  | [b0, b1, b2, b3], _ => exact ⟨b0, b1, b2, b3, rfl⟩

theorem list8 {K : List (BitVec 8)} (h : K.length = 8) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7, K = [b0, b1, b2, b3, b4, b5, b6, b7] := by
  match K, h with
  | [b0, b1, b2, b3, b4, b5, b6, b7], _ => exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩

theorem sat32_read {m : Memory} {p : BitVec 64} {K : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (p ↦ₛ K) ∗ F) (hK : K.length = 4) :
    (m.read32 p).toNat = Poly1305Boringssl.leBytesToNum K ∧ m.canRead p 4 = true ∧
      m.canWrite p 4 = true := by
  obtain ⟨b0, b1, b2, b3, rfl⟩ := list4 hK
  have rw4 := sat_bytes_canRW hs
  refine ⟨?_, rw4.1, rw4.2⟩
  have h0 := (sat_bytes_read hs 0 (by simp)).1
  have h1 := (sat_bytes_read hs 1 (by simp)).1
  have h2 := (sat_bytes_read hs 2 (by simp)).1
  have h3 := (sat_bytes_read hs 3 (by simp)).1
  simp only [BitVec.ofNat_eq_ofNat, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3
  simp only [Memory.read32]
  rw [h0, h1, h2, h3]
  simp only [BitVec.toNat_append, Poly1305Boringssl.leBytesToNum, List.foldr_cons, List.foldr_nil]
  have := b0.isLt; have := b1.isLt; have := b2.isLt; have := b3.isLt
  rw [or8 _ _ b0.isLt, or8 _ _ b1.isLt, or8 _ _ b2.isLt]
  omega

theorem sat32_write {m : Memory} {p : BitVec 64} {K : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (p ↦ₛ K) ∗ F) (hK : K.length = 4) (w : BitVec 32) :
    m.write32 p w ⊨ (p ↦ₛ unpack32 w) ∗ F := by
  have s0 := sat_bytes_write hs 0 (by omega) (w.extractLsb' 0 8)
  have s1 := sat_bytes_write s0 1 (by simp; omega) (w.extractLsb' 8 8)
  have s2 := sat_bytes_write s1 2 (by simp; omega) (w.extractLsb' 16 8)
  have s3 := sat_bytes_write s2 3 (by simp; omega) (w.extractLsb' 24 8)
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at s3
  simp only [Memory.write32, BitVec.add_zero]
  obtain ⟨b0, b1, b2, b3, rfl⟩ := list4 hK
  convert s3 using 3
  simp [unpack32]

theorem sat64_read' {m : Memory} {p : BitVec 64} {K : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (p ↦ₛ K) ∗ F) (hK : K.length = 8) :
    (m.read64 p).toNat = Poly1305Boringssl.leBytesToNum K ∧ m.canRead p 8 = true ∧
      m.canWrite p 8 = true := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩ := list8 hK
  have rw8 := sat_bytes_canRW hs
  refine ⟨?_, rw8.1, rw8.2⟩
  have h0 := (sat_bytes_read hs 0 (by simp)).1
  have h1 := (sat_bytes_read hs 1 (by simp)).1
  have h2 := (sat_bytes_read hs 2 (by simp)).1
  have h3 := (sat_bytes_read hs 3 (by simp)).1
  have h4 := (sat_bytes_read hs 4 (by simp)).1
  have h5 := (sat_bytes_read hs 5 (by simp)).1
  have h6 := (sat_bytes_read hs 6 (by simp)).1
  have h7 := (sat_bytes_read hs 7 (by simp)).1
  simp only [BitVec.ofNat_eq_ofNat, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3 h4 h5 h6 h7
  simp only [Memory.read64]
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  simp only [BitVec.toNat_append, Poly1305Boringssl.leBytesToNum, List.foldr_cons, List.foldr_nil]
  have := b0.isLt; have := b1.isLt; have := b2.isLt; have := b3.isLt
  have := b4.isLt; have := b5.isLt; have := b6.isLt; have := b7.isLt
  rw [or8 _ _ b0.isLt, or8 _ _ b1.isLt, or8 _ _ b2.isLt, or8 _ _ b3.isLt, or8 _ _ b4.isLt,
    or8 _ _ b5.isLt, or8 _ _ b6.isLt]
  omega

theorem sat64_write' {m : Memory} {p : BitVec 64} {K : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (p ↦ₛ K) ∗ F) (hK : K.length = 8) (w : BitVec 64) :
    m.write64 p w ⊨ (p ↦ₛ unpack64 w) ∗ F := by
  have s0 := sat_bytes_write hs 0 (by omega) (w.extractLsb' 0 8)
  have s1 := sat_bytes_write s0 1 (by simp; omega) (w.extractLsb' 8 8)
  have s2 := sat_bytes_write s1 2 (by simp; omega) (w.extractLsb' 16 8)
  have s3 := sat_bytes_write s2 3 (by simp; omega) (w.extractLsb' 24 8)
  have s4 := sat_bytes_write s3 4 (by simp; omega) (w.extractLsb' 32 8)
  have s5 := sat_bytes_write s4 5 (by simp; omega) (w.extractLsb' 40 8)
  have s6 := sat_bytes_write s5 6 (by simp; omega) (w.extractLsb' 48 8)
  have s7 := sat_bytes_write s6 7 (by simp; omega) (w.extractLsb' 56 8)
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at s7
  simp only [Memory.write64, BitVec.add_zero]
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, rfl⟩ := list8 hK
  convert s7 using 3
  simp [unpack64]

/-- Reading back a stored 64-bit word. -/
theorem sat64_read_unpack {m : Memory} {p v : BitVec 64} {F : SepProp}
    (hs : m ⊨ (p ↦ₛ unpack64 v) ∗ F) : m.read64 p = v ∧ m.canRead p 8 = true := by
  have h := sat64_read' hs (by simp)
  rw [leBytesToNum_unpack64] at h
  exact ⟨BitVec.eq_of_toNat_eq h.1, h.2.1⟩

/-! ## Focusing on a slice of an owned list -/

theorem sat_focus {m : Memory} {a : BitVec 64} {L : List (BitVec 8)} {F : SepProp} {i n : Nat}
    (hs : m ⊨ (a ↦ₛ L) ∗ F) (hi : i + n ≤ L.length) :
    m ⊨ ((a + BitVec.ofNat 64 i) ↦ₛ (L.drop i).take n) ∗
      ((a ↦ₛ L.take i) ∗ ((a + BitVec.ofNat 64 (i + n)) ↦ₛ L.drop (i + n)) ∗ F) := by
  rw [pointsToBytes_split a L i (by omega),
    pointsToBytes_split (a + BitVec.ofNat 64 i) (L.drop i) n (by simp; omega),
    List.drop_drop, pc_add] at hs
  exact Satisfies.of_eq hs

theorem sat_unfocus {m : Memory} {a : BitVec 64} {L K : List (BitVec 8)} {F : SepProp} {i n : Nat}
    (hs : m ⊨ ((a + BitVec.ofNat 64 i) ↦ₛ K) ∗
      ((a ↦ₛ L.take i) ∗ ((a + BitVec.ofNat 64 (i + n)) ↦ₛ L.drop (i + n)) ∗ F))
    (hK : K.length = n) (hi : i + n ≤ L.length) :
    m ⊨ (a ↦ₛ (L.take i ++ K ++ L.drop (i + n))) ∗ F := by
  rw [pointsToBytes_append, pointsToBytes_append, List.length_append, List.length_take, hK,
    Nat.min_eq_left (by omega)]
  exact Satisfies.of_eq hs

/-- A 32-bit word inside an owned list: its value, and that it is readable and writable. -/
theorem sat_read32_at {m : Memory} {a : BitVec 64} {L : List (BitVec 8)} {F : SepProp} {i : Nat}
    (hs : m ⊨ (a ↦ₛ L) ∗ F) (hi : i + 4 ≤ L.length) :
    (m.read32 (a + BitVec.ofNat 64 i)).toNat = AeadNoLeaksK7.u32At L i ∧
      m.canRead (a + BitVec.ofNat 64 i) 4 = true ∧ m.canWrite (a + BitVec.ofNat 64 i) 4 = true :=
  sat32_read (sat_focus hs hi) (by simp; omega)

theorem sat_write32_at {m : Memory} {a : BitVec 64} {L : List (BitVec 8)} {F : SepProp} {i : Nat}
    (hs : m ⊨ (a ↦ₛ L) ∗ F) (hi : i + 4 ≤ L.length) (w : BitVec 32) :
    m.write32 (a + BitVec.ofNat 64 i) w ⊨ (a ↦ₛ (L.take i ++ unpack32 w ++ L.drop (i + 4))) ∗ F :=
  sat_unfocus (sat32_write (sat_focus hs hi) (by simp; omega) w) (unpack32_length w) hi

theorem sat_read64_at {m : Memory} {a : BitVec 64} {L : List (BitVec 8)} {F : SepProp} {i : Nat}
    (hs : m ⊨ (a ↦ₛ L) ∗ F) (hi : i + 8 ≤ L.length) :
    (m.read64 (a + BitVec.ofNat 64 i)).toNat = Poly1305Boringssl.leBytesToNum ((L.drop i).take 8) ∧
      m.canRead (a + BitVec.ofNat 64 i) 8 = true ∧ m.canWrite (a + BitVec.ofNat 64 i) 8 = true :=
  sat64_read' (sat_focus hs hi) (by simp; omega)

theorem sat_write64_at {m : Memory} {a : BitVec 64} {L : List (BitVec 8)} {F : SepProp} {i : Nat}
    (hs : m ⊨ (a ↦ₛ L) ∗ F) (hi : i + 8 ≤ L.length) (w : BitVec 64) :
    m.write64 (a + BitVec.ofNat 64 i) w ⊨ (a ↦ₛ (L.take i ++ unpack64 w ++ L.drop (i + 8))) ∗ F :=
  sat_unfocus (sat64_write' (sat_focus hs hi) (by simp; omega) w) (unpack64_length w) hi

/-- A stored 64-bit word read back: `L` holds `unpack64 v` at `i`. -/
theorem sat_read64_unpack_at {m : Memory} {a v : BitVec 64} {L : List (BitVec 8)} {F : SepProp}
    {i : Nat} (hs : m ⊨ (a ↦ₛ L) ∗ F) (hi : i + 8 ≤ L.length) (hv : (L.drop i).take 8 = unpack64 v) :
    m.read64 (a + BitVec.ofNat 64 i) = v ∧ m.canRead (a + BitVec.ofNat 64 i) 8 = true := by
  have h := sat_focus hs hi (n := 8)
  rw [hv] at h
  exact sat64_read_unpack h

end AeadNoLeaksK7
end

section
set_option autoImplicit false

namespace AeadNoLeaksK7

open Arm64 Arm64.Obj AeadNoLeaksFw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl

section
variable {cpu : V2.Cpu} {ex : String → Option (State → State)} {pl : Placement} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop}

/-- Finish a step whose effect is `upd r d val`, naming `val`. -/
theorem r_gen {i : Instr} {d : BitVec 5} {val : BitVec 64} {E : Nat}
    (hrun : s0.status = .Running) (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc = some i)
    (hex : execInstWithSvc (evalSvc (prog pl ex).svc) i (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d val) sp ps m v)
    (hv : val.toNat = E)
    (h : ∀ w : BitVec 64, w.toNat = E → Run cpu pl ex (mkS s0 (pc + 4#64) (upd r d w) sp ps m v) Q)
    (hg : Gate cpu i := by
      first
        | exact Gate.of_has ‹CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q :=
  Run.mk hrun hf (by rw [hex]; exact h val hv) hg

section
variable (svc : State → State) (s : State)
theorem ex_addSubImm (w : RegWidth) (op : AddSubOp) (rd rn : Reg) (imm : BitVec 12) (sh : Bool) :
    execInstWithSvc svc (.addSubImm w op rd rn imm sh) s = execAddSubImm w op rd rn imm sh s := rfl
theorem ex_addSubShift (w : RegWidth) (op : AddSubOp) (rd rn rm : Reg) (sh : ShiftType) (a : Nat) :
    execInstWithSvc svc (.addSubShift w op rd rn rm sh a) s = execAddSubShift w op rd rn rm sh a s := rfl
theorem ex_logicalShift (w : RegWidth) (op : LogicalOp) (rd rn rm : Reg) (sh : ShiftType) (a : Nat) :
    execInstWithSvc svc (.logicalShift w op rd rn rm sh a) s = execLogicalShift w op rd rn rm sh a s := rfl
theorem ex_logicalImm (w : RegWidth) (op : LogicalOp) (rd rn : Reg) (mask : BitVec 64) :
    execInstWithSvc svc (.logicalImm w op rd rn mask) s = execLogicalImm w op rd rn mask s := rfl
theorem ex_bitfield (w : RegWidth) (op : BitfieldOp) (rd rn : Reg) (a b : Nat) :
    execInstWithSvc svc (.bitfield w op rd rn a b) s = execBitfield w op rd rn a b s := rfl
theorem ex_ldr (w : RegWidth) (sz : MemWidth) (sg : Bool) (rt : Reg) (a : AddrMode) :
    execInstWithSvc svc (.ldr w sz sg rt a) s = execLdr w sz sg rt a s := rfl
theorem ex_str (sz : MemWidth) (rt : Reg) (a : AddrMode) :
    execInstWithSvc svc (.str sz rt a) s = execStr sz rt a s := rfl
theorem ex_ldp (w : RegWidth) (sg : Bool) (r1 r2 : Reg) (a : AddrMode) :
    execInstWithSvc svc (.ldp w sg r1 r2 a) s = execLdp w sg r1 r2 a s := rfl
theorem ex_stp (w : RegWidth) (r1 r2 : Reg) (a : AddrMode) :
    execInstWithSvc svc (.stp w r1 r2 a) s = execStp w r1 r2 a s := rfl
theorem ex_cbz (w : RegWidth) (nz : Bool) (rt : Reg) (off : BitVec 64) :
    execInstWithSvc svc (.cbz w nz rt off) s =
      (let val := s.readReg w rt
       let cond := if nz then (val == 0#64) != true else val == 0#64
       if cond then s.setPC (s.pc + off) else s.advancePC) := rfl
theorem ex_ret (rn : Reg) : execInstWithSvc svc (.ret rn) s = s.setPC (s.readReg64 rn) := rfl
end

/-! ## Normalising nested `%` (simp set for the value proofs) -/
theorem mm_a (x : Nat) : x % 2 ^ 32 % 2 ^ 64 = x % 2 ^ 32 := Nat.mod_eq_of_lt (by omega)
theorem mm_b (x : Nat) : x % 2 ^ 32 % 2 ^ 33 = x % 2 ^ 32 := Nat.mod_eq_of_lt (by omega)
theorem mm_c (x : Nat) : x % 2 ^ 33 % 2 ^ 32 = x % 2 ^ 32 := Nat.mod_mod_of_dvd _ (by decide)
theorem mm_d (x : Nat) : x % 2 ^ 64 % 2 ^ 32 = x % 2 ^ 32 := Nat.mod_mod_of_dvd _ (by decide)
theorem mm_e (x y : Nat) : x % 2 ^ 32 / y % 2 ^ 64 = x % 2 ^ 32 / y :=
  Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))
theorem mm_f (x y : Nat) : x % 2 ^ 32 / y % 2 ^ 32 = x % 2 ^ 32 / y :=
  Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))
theorem mm_g (x y : Nat) : x % 2 ^ 32 / y % 2 ^ 33 = x % 2 ^ 32 / y :=
  Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))
theorem mm_h (x : Nat) : x % 2 ^ 64 % 2 ^ 64 = x % 2 ^ 64 := Nat.mod_mod _ _
theorem mm_i (x : Nat) : x % 2 ^ 32 % 2 ^ 32 = x % 2 ^ 32 := Nat.mod_mod _ _

theorem and_m26 (x : Nat) : (x % 2 ^ 32 &&& 288230371923853311 % 2 ^ 64) % 2 ^ 32 = x % 2 ^ 26 := by
  rw [Nat.and_mod_two_pow, Nat.mod_mod, show (288230371923853311 : Nat) % 2 ^ 64 % 2 ^ 32 = 2 ^ 26 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod]; omega

/-! ## 32-bit arithmetic and logic (results zero-extended) -/

/-- `add wd, wn, wm, lsr #sh`. -/
theorem r_add32lsr {d n k : BitVec 5} {sh : Nat}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.addSubShift .W32 .ADD (.gpr d) (.gpr n) (.gpr k) .LSR sh))
    (hsh : sh < 32 := by decide)
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide) (hk : k ≠ 31#5 := by decide)
    (h : ∀ w : BitVec 64, w.toNat = ((r n).toNat % 2 ^ 32 + (r k).toNat % 2 ^ 32 / 2 ^ sh) % 2 ^ 32 →
      Run cpu pl ex (mkS s0 (pc + 4#64) (upd r d w) sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  refine r_gen (val := ?val) hrun hf ?hex ?hv h
  case hex =>
    rw [ex_addSubShift]
    simp only [execAddSubShift, State.readReg, State.writeReg, State.readReg32, mkS_readGpr, hd, hn,
      hk, if_false, mkS_writeGpr, mkS_advancePC]
    rfl
  case hv =>
    simp only [evalAddSub, shiftVal, shift32, AddWithCarry32, Bool.false_eq_true, if_false,
      BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_add, BitVec.toNat_ushiftRight,
      BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hsh]
    have : (r k).toNat % 2 ^ 32 / 2 ^ sh ≤ (r k).toNat % 2 ^ 32 := Nat.div_le_self _ _
    try simp only [mm_a, mm_b, mm_c, mm_d, mm_e, mm_f, mm_g, mm_h, mm_i, Nat.zero_mod, Nat.zero_add,
      Nat.add_zero, Nat.reduceMod, Nat.pow_zero, Nat.mul_one, Nat.one_mod]
    omega

/-- `add wd, wn, wm, lsl #sh`. -/
theorem r_add32lsl {d n k : BitVec 5} {sh : Nat}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.addSubShift .W32 .ADD (.gpr d) (.gpr n) (.gpr k) .LSL sh))
    (hsh : sh < 32 := by decide)
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide) (hk : k ≠ 31#5 := by decide)
    (h : ∀ w : BitVec 64,
      w.toNat = ((r n).toNat % 2 ^ 32 + (r k).toNat % 2 ^ 32 * 2 ^ sh) % 2 ^ 32 →
      Run cpu pl ex (mkS s0 (pc + 4#64) (upd r d w) sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  refine r_gen (val := ?val) hrun hf ?hex ?hv h
  case hex =>
    rw [ex_addSubShift]
    simp only [execAddSubShift, State.readReg, State.writeReg, State.readReg32, mkS_readGpr, hd, hn,
      hk, if_false, mkS_writeGpr, mkS_advancePC]
    rfl
  case hv =>
    simp only [evalAddSub, shiftVal, shift32, AddWithCarry32, Bool.false_eq_true, if_false,
      BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_add, BitVec.toNat_shiftLeft,
      BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hsh]
    try simp only [mm_a, mm_b, mm_c, mm_d, mm_e, mm_f, mm_g, mm_h, mm_i, Nat.zero_mod, Nat.zero_add,
      Nat.add_zero, Nat.reduceMod, Nat.pow_zero, Nat.mul_one, Nat.one_mod]
    omega

/-- `and wd, wn, #0x3ffffff`. -/
theorem r_and32m26 {d n : BitVec 5}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.logicalImm .W32 .AND (.gpr d) (.gpr n) 0x03ffffff03ffffff#64))
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide)
    (h : ∀ w : BitVec 64, w.toNat = (r n).toNat % 2 ^ 26 →
      Run cpu pl ex (mkS s0 (pc + 4#64) (upd r d w) sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  refine r_gen (val := ?val) hrun hf ?hex ?hv h
  case hex =>
    rw [ex_logicalImm]
    simp only [execLogicalImm, State.readReg, State.writeReg, State.readReg32, mkS_readGpr,
      hd, hn, if_false, mkS_writeGpr, mkS_advancePC]
    rfl
  case hv =>
    simp only [evalLogical, BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_and,
      BitVec.toNat_ofNat]
    have := (r n).isLt
    try simp only [mm_a, mm_b, mm_c, mm_d, mm_e, mm_f, mm_g, mm_h, mm_i, Nat.zero_mod, Nat.zero_add,
      Nat.add_zero, Nat.reduceMod, Nat.pow_zero, Nat.mul_one, Nat.one_mod]
    rw [and_m26]

/-! ## 64-bit arithmetic -/

/-- `mov xd, xn` (`orr xd, xzr, xn`). -/
theorem r_mov64 {d n : BitVec 5}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.logicalShift .W64 .ORR (.gpr d) .xzr (.gpr n) .LSL 0))
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide)
    (h : Run cpu pl ex (mkS s0 (pc + 4#64) (upd r d (r n)) sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  refine Run.mk hrun hf (Run.congr ?_ h)
  rw [ex_logicalShift]
  simp [State.readReg, State.writeReg, hd, hn, evalLogical, shiftVal, shift64]

/-- `mov xd, sp` (`add xd, sp, #0`). -/
theorem r_movSp {d : BitVec 5}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.addSubImm .W64 .ADD (.gpr d) .sp 0#12 false))
    (hd : d ≠ 31#5 := by decide)
    (h : Run cpu pl ex (mkS s0 (pc + 4#64) (upd r d sp) sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  refine Run.mk hrun hf (Run.congr ?_ h)
  rw [ex_addSubImm]
  simp [State.readReg, State.writeReg, hd, evalAddSub, AddWithCarry64]

/-- `add xd, xn, #imm`. -/
theorem r_addImm64 {d n : BitVec 5} {imm : BitVec 12}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false))
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide)
    (h : Run cpu pl ex (mkS s0 (pc + 4#64) (upd r d (r n + BitVec.ofNat 64 imm.toNat)) sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  refine Run.mk hrun hf (Run.congr ?_ h)
  rw [ex_addSubImm]
  simp only [execAddSubImm, State.readReg, State.writeReg, mkS_readGpr, hd, hn, if_false,
    Bool.false_eq_true, evalAddSub, mkS_writeGpr, mkS_advancePC]
  congr 2
  apply BitVec.eq_of_toNat_eq
  simp [AddWithCarry64, BitVec.toNat_add]
  omega

/-- `add xd, xn, xm` (addresses: the result as a `BitVec` sum). -/
theorem r_add64 {d n k : BitVec 5}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr k) .LSL 0))
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide) (hk : k ≠ 31#5 := by decide)
    (h : Run cpu pl ex (mkS s0 (pc + 4#64) (upd r d (r n + r k)) sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  refine Run.mk hrun hf (Run.congr ?_ h)
  rw [ex_addSubShift]
  simp only [execAddSubShift, State.readReg, State.writeReg, mkS_readGpr, hd, hn, hk, if_false,
    Bool.false_eq_true, evalAddSub, mkS_writeGpr, mkS_advancePC, shiftVal, shift64]
  congr 2
  apply BitVec.eq_of_toNat_eq
  simp [AddWithCarry64, BitVec.toNat_add]
  omega

/-- `add xd, xn, xm, lsr #sh` (numbers). -/
theorem r_add64lsr {d n k : BitVec 5} {sh : Nat}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr k) .LSR sh))
    (hsh : sh < 64 := by decide)
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide) (hk : k ≠ 31#5 := by decide)
    (h : ∀ w : BitVec 64, w.toNat = ((r n).toNat + (r k).toNat / 2 ^ sh) % 2 ^ 64 →
      Run cpu pl ex (mkS s0 (pc + 4#64) (upd r d w) sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  refine r_gen (val := ?val) hrun hf ?hex ?hv h
  case hex =>
    rw [ex_addSubShift]
    simp only [execAddSubShift, State.readReg, State.writeReg, State.readReg32, mkS_readGpr, mkS_readXzr,
      mkS_readSp, hd, hn, hk, if_false, mkS_writeGpr, mkS_advancePC, mkS_setPState]
    rfl
  case hv =>
    simp only [evalAddSub, shiftVal, shift64, AddWithCarry64, Bool.false_eq_true, if_false,
      Nat.mod_eq_of_lt hsh, BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth, BitVec.toNat_add,
      BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    have := (r n).isLt; have := (r k).isLt
    have : (r k).toNat / 2 ^ sh ≤ (r k).toNat := Nat.div_le_self _ _
    omega

/-- `lsr xd, xn, #sh` (`ubfm xd, xn, #sh, #63`). -/
theorem r_lsr64 {d n : BitVec 5} {sh : Nat}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.bitfield .W64 .UBFM (.gpr d) (.gpr n) sh 63))
    (hsh : sh < 64 := by decide)
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide)
    (h : ∀ w : BitVec 64, w.toNat = (r n).toNat / 2 ^ sh →
      Run cpu pl ex (mkS s0 (pc + 4#64) (upd r d w) sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  refine r_gen (val := ?val) hrun hf ?hex ?hv h
  case hex =>
    rw [ex_bitfield]
    simp only [execBitfield, State.readReg, State.writeReg, State.readReg32, mkS_readGpr, mkS_readXzr,
      mkS_readSp, hd, hn, if_false, mkS_writeGpr, mkS_advancePC, mkS_setPState]
    rfl
  case hv =>
    simp only [evalBitfield, Nat.reduceMod, Nat.reduceAdd, beq_self_eq_true, Bool.and_self, if_true,
      show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl, Bool.true_and, Nat.mod_eq_of_lt hsh,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-! ## Control flow -/

theorem r_cbz_t {n : BitVec 5} {off : BitVec 64}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc = some (.cbz .W64 false (.gpr n) off))
    (hn : n ≠ 31#5 := by decide) (hz : r n = 0#64)
    (h : Run cpu pl ex (mkS s0 (pc + off) r sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  refine Run.mk hrun hf (Run.congr ?_ h)
  rw [ex_cbz]; simp [State.readReg, hn, hz]

theorem r_cbz_f {n : BitVec 5} {off : BitVec 64}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc = some (.cbz .W64 false (.gpr n) off))
    (hn : n ≠ 31#5 := by decide) (hz : r n ≠ 0#64)
    (h : Run cpu pl ex (mkS s0 (pc + 4#64) r sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  refine Run.mk hrun hf (Run.congr ?_ h)
  rw [ex_cbz]; simp [State.readReg, hn, hz]

theorem r_ret {n : BitVec 5}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc = some (.ret (.gpr n)))
    (hn : n ≠ 31#5 := by decide)
    (h : Run cpu pl ex (mkS s0 (r n) r sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  refine Run.mk hrun hf (Run.congr ?_ h)
  rw [ex_ret]; simp [hn]

end

end AeadNoLeaksK7
end

section
set_option autoImplicit false

namespace AeadNoLeaksK7

open Arm64 Arm64.Obj AeadNoLeaksFw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl

/-! ## Lists -/

theorem splice_twice {L K1 K2 : List (BitVec 8)} {i : Nat} (hi : i + K1.length + K2.length ≤ L.length) :
    (L.take i ++ K1 ++ L.drop (i + K1.length)).take (i + K1.length) ++ K2 ++
      (L.take i ++ K1 ++ L.drop (i + K1.length)).drop (i + K1.length + K2.length) =
    L.take i ++ K1 ++ K2 ++ L.drop (i + K1.length + K2.length) := by
  have hP : (L.take i).length = i := by simp; omega
  generalize L.take i = P at hP ⊢
  subst hP
  simp only [List.append_assoc, List.take_append, List.drop_append, List.length_append, List.drop_drop]
  rw [List.take_of_length_le (by omega), List.drop_of_length_le (l := P) (by omega),
    List.drop_of_length_le (l := K1) (by omega),
    show P.length + K1.length + (P.length + K1.length + K2.length - P.length - K1.length) =
      P.length + K1.length + K2.length by omega]
  simp

theorem addr_add (A : BitVec 64) (i k : Nat) :
    A + BitVec.ofNat 64 i + BitVec.ofNat 64 k = A + BitVec.ofNat 64 (i + k) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem toNat_read32_ext (x : BitVec 32) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 x))).toNat = x.toNat := by
  have := x.isLt
  simp [BitVec.toNat_setWidth]; omega

section
variable {cpu : V2.Cpu} {ex : String → Option (State → State)} {pl : Placement} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop}

/-- `ldr wt, [xb, #off]` inside an owned list. -/
theorem r_ldr32L {t b : BitVec 5} {off A : BitVec 64} {L : List (BitVec 8)} {F : SepProp} {i : Nat}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.ldr .W32 .W32 false (.gpr t) (.Offset (.gpr b) off)))
    (hs : m ⊨ (A ↦ₛ L) ∗ F) (ha : r b + off = A + BitVec.ofNat 64 i) (hi : i + 4 ≤ L.length)
    (hb : b ≠ 31#5 := by decide) (ht : t ≠ 31#5 := by decide)
    (h : ∀ w : BitVec 64, w.toNat = AeadNoLeaksK7.u32At L i →
      Run cpu pl ex (mkS s0 (pc + 4#64) (upd r t w) sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  obtain ⟨e1, r1, -⟩ := sat_read32_at hs hi
  refine Run.mk hrun hf ?_
  rw [ex_ldr]
  simp only [execLdr, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, Bool.not_true,
    Bool.false_eq_true, if_false, evalAddrMode, mkS_mem, mkS_readGpr, hb, ha, r1,
    MemWidth.bytes, Memory.readSized, State.writeReg, mkS_writeGpr, ht, mkS_advancePC]
  exact h _ (by rw [toNat_read32_ext, e1])

/-- `ldp wt1, wt2, [xb, #off]` inside an owned list. -/
theorem r_ldp32L {t1 t2 b : BitVec 5} {off A : BitVec 64} {L : List (BitVec 8)} {F : SepProp}
    {i : Nat}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.ldp .W32 false (.gpr t1) (.gpr t2) (.Offset (.gpr b) off)))
    (hs : m ⊨ (A ↦ₛ L) ∗ F) (ha : r b + off = A + BitVec.ofNat 64 i) (hi : i + 8 ≤ L.length)
    (hb : b ≠ 31#5 := by decide) (h1 : t1 ≠ 31#5 := by decide) (h2 : t2 ≠ 31#5 := by decide)
    (h : ∀ w1 w2 : BitVec 64, w1.toNat = AeadNoLeaksK7.u32At L i →
      w2.toNat = AeadNoLeaksK7.u32At L (i + 4) →
      Run cpu pl ex (mkS s0 (pc + 4#64) (upd (upd r t1 w1) t2 w2) sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  obtain ⟨e1, r1, -⟩ := sat_read32_at hs (i := i) (by omega)
  obtain ⟨e2, r2, -⟩ := sat_read32_at hs (i := i + 4) (by omega)
  rw [← addr_add] at e2 r2
  refine Run.mk hrun hf ?_
  rw [ex_ldp]
  simp only [execLdp, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, Bool.not_true,
    Bool.false_eq_true, if_false, evalAddrMode, mkS_mem, mkS_readGpr, hb, ha, r1, r2, Bool.and_self,
    MemWidth.bytes, Memory.readSized, State.writeReg, mkS_writeGpr, h1, h2, mkS_advancePC,
    show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl]
  exact h _ _ (by rw [toNat_read32_ext, e1]) (by rw [toNat_read32_ext, e2])

/-- `str wt, [xb, #off]` inside an owned list. -/
theorem r_str32L {t b : BitVec 5} {off A : BitVec 64} {L : List (BitVec 8)} {F : SepProp} {i : Nat}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.str .W32 (.gpr t) (.Offset (.gpr b) off)))
    (hs : m ⊨ (A ↦ₛ L) ∗ F) (ha : r b + off = A + BitVec.ofNat 64 i) (hi : i + 4 ≤ L.length)
    (hb : b ≠ 31#5 := by decide) (ht : t ≠ 31#5 := by decide)
    (h : ∀ m' : Memory,
      (m' ⊨ (A ↦ₛ (L.take i ++ unpack32 ((r t).setWidth 32) ++ L.drop (i + 4))) ∗ F) →
      Run cpu pl ex (mkS s0 (pc + 4#64) r sp ps m' v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  obtain ⟨-, -, w1⟩ := sat_read32_at hs hi
  refine Run.mk hrun hf ?_
  rw [ex_str]
  simp only [execStr, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, Bool.not_true,
    Bool.false_eq_true, if_false, evalAddrMode, mkS_mem, mkS_readGpr, hb, ht, ha, w1,
    MemWidth.bytes, Memory.writeSized, mkS_setMem, mkS_advancePC, BitVec.truncate_eq_setWidth]
  exact h _ (sat_write32_at hs hi _)

/-- `stp wt1, wt2, [xb, #off]` inside an owned list. -/
theorem r_stp32L {t1 t2 b : BitVec 5} {off A : BitVec 64} {L : List (BitVec 8)} {F : SepProp}
    {i : Nat}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.stp .W32 (.gpr t1) (.gpr t2) (.Offset (.gpr b) off)))
    (hs : m ⊨ (A ↦ₛ L) ∗ F) (ha : r b + off = A + BitVec.ofNat 64 i) (hi : i + 8 ≤ L.length)
    (hb : b ≠ 31#5 := by decide) (h1 : t1 ≠ 31#5 := by decide) (h2 : t2 ≠ 31#5 := by decide)
    (h : ∀ m' : Memory,
      (m' ⊨ (A ↦ₛ (L.take i ++ unpack32 ((r t1).setWidth 32) ++ unpack32 ((r t2).setWidth 32) ++
        L.drop (i + 8))) ∗ F) →
      Run cpu pl ex (mkS s0 (pc + 4#64) r sp ps m' v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  obtain ⟨-, -, w1⟩ := sat_read32_at hs (i := i) (by omega)
  obtain ⟨-, -, w2⟩ := sat_read32_at hs (i := i + 4) (by omega)
  rw [← addr_add] at w2
  refine Run.mk hrun hf ?_
  rw [ex_stp]
  simp only [execStp, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, Bool.not_true,
    Bool.false_eq_true, if_false, evalAddrMode, mkS_mem, mkS_readGpr, hb, h1, h2, ha, w1, w2,
    Bool.and_self, MemWidth.bytes, Memory.writeSized, mkS_setMem, mkS_advancePC,
    BitVec.truncate_eq_setWidth, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl]
  refine h _ ?_
  have s1 := sat_write32_at hs (i := i) (by omega) ((r t1).setWidth 32)
  have s2 := sat_write32_at s1 (i := i + 4) (by simp; omega) ((r t2).setWidth 32)
  rw [← addr_add] at s2
  have e := splice_twice (L := L) (i := i) (K1 := unpack32 ((r t1).setWidth 32))
    (K2 := unpack32 ((r t2).setWidth 32)) (by simp; omega)
  simp only [unpack32_length] at e
  rw [e] at s2
  exact s2

/-- `stp xt1, xt2, [sp, #off]` inside an owned list (the stack frame). -/
theorem r_stp64sp {t1 t2 : BitVec 5} {off A : BitVec 64} {L : List (BitVec 8)} {F : SepProp}
    {i : Nat}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.stp .W64 (.gpr t1) (.gpr t2) (.Offset .sp off)))
    (hal : sp &&& 0b1111#64 = 0#64)
    (hs : m ⊨ (A ↦ₛ L) ∗ F) (ha : sp + off = A + BitVec.ofNat 64 i) (hi : i + 16 ≤ L.length)
    (h1 : t1 ≠ 31#5 := by decide) (h2 : t2 ≠ 31#5 := by decide)
    (h : ∀ m' : Memory,
      (m' ⊨ (A ↦ₛ (L.take i ++ unpack64 (r t1) ++ unpack64 (r t2) ++ L.drop (i + 16))) ∗ F) →
      Run cpu pl ex (mkS s0 (pc + 4#64) r sp ps m' v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  obtain ⟨-, -, w1⟩ := sat_read64_at hs (i := i) (by omega)
  obtain ⟨-, -, w2⟩ := sat_read64_at hs (i := i + 8) (by omega)
  rw [← addr_add] at w2
  refine Run.mk hrun hf ?_
  rw [ex_stp]
  simp only [execStp, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, mkS_spAligned, hal,
    beq_self_eq_true, Bool.not_true,
    Bool.false_eq_true, if_false, evalAddrMode, mkS_mem, mkS_readSp, mkS_readGpr, h1, h2, ha, w1, w2,
    Bool.and_self, MemWidth.bytes, Memory.writeSized, mkS_setMem, mkS_advancePC,
    show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl]
  refine h _ ?_
  have s1 := sat_write64_at hs (i := i) (by omega) (r t1)
  have s2 := sat_write64_at s1 (i := i + 8) (by simp; omega) (r t2)
  rw [← addr_add] at s2
  have e := splice_twice (L := L) (i := i) (K1 := unpack64 (r t1)) (K2 := unpack64 (r t2))
    (by simp; omega)
  simp only [unpack64_length] at e
  rw [e] at s2
  exact s2


/-- `ldp xt1, xt2, [sp, #off]` from bytes known to be `unpack64 v1 ++ unpack64 v2`. -/
theorem r_ldp64sp {t1 t2 : BitVec 5} {off A v1 v2 : BitVec 64} {L : List (BitVec 8)} {F : SepProp}
    {i : Nat}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.ldp .W64 false (.gpr t1) (.gpr t2) (.Offset .sp off)))
    (hal : sp &&& 0b1111#64 = 0#64)
    (hs : m ⊨ (A ↦ₛ L) ∗ F) (ha : sp + off = A + BitVec.ofNat 64 i) (hi : i + 16 ≤ L.length)
    (hv1 : (L.drop i).take 8 = unpack64 v1) (hv2 : (L.drop (i + 8)).take 8 = unpack64 v2)
    (h1 : t1 ≠ 31#5 := by decide) (h2 : t2 ≠ 31#5 := by decide)
    (h : Run cpu pl ex (mkS s0 (pc + 4#64) (upd (upd r t1 v1) t2 v2) sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  obtain ⟨e1, r1⟩ := sat_read64_unpack_at hs (i := i) (by omega) hv1
  obtain ⟨e2, r2⟩ := sat_read64_unpack_at hs (i := i + 8) (by omega) hv2
  rw [← addr_add] at e2 r2
  refine Run.mk hrun hf ?_
  rw [ex_ldp]
  simp only [execLdp, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, mkS_spAligned, hal,
    beq_self_eq_true, Bool.not_true,
    Bool.false_eq_true, if_false, evalAddrMode, mkS_mem, mkS_readSp, ha, r1, r2, e1, e2, Bool.and_self,
    MemWidth.bytes, Memory.readSized, State.writeReg, mkS_writeGpr, h1, h2, mkS_advancePC]
  exact h

end


end AeadNoLeaksK7
end

section
set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK7

open Arm64 Arm64.Obj AeadNoLeaksFw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl

theorem sl_poly : Slice 10144 [0x29402428#32, 0x2941302b#32, 0x4b0003ea#32, 0x1388692d#32, 0x9240154a#32, 0x12006508#32, 0x13895169#32, 0x138b398b#32, 0x8b0a000a#32, 0x120065ad#32, 0xf900255f#32, 0x121865ad#32, 0x12006529#32, 0xf802c15f#32, 0x29003548#32, 0x12006568#32, 0x53086d8b#32, 0x0b0d09ac#32, 0x12126529#32, 0x120c6508#32, 0x29012149#32, 0x0b090929#32, 0x0b080908#32, 0x2902314b#32, 0x0b0b096b#32, 0x29032149#32, 0xb900214b#32, 0xf802415f#32, 0xb900355f#32, 0x3dc00420#32, 0x3d801540#32, 0xd65f03c0#32, 0xb4000782#32, 0xa9bd7bfd#32, 0x4b0003e8#32, 0xa90157f6#32, 0x910003fd#32, 0x92401508#32, 0xa9024ff4#32, 0xaa0203f3#32, 0x8b080015#32, 0xaa0103f4#32, 0xf94026aa#32, 0xb400038a#32, 0x52800209#32, 0xcb0a0128#32, 0xeb13011f#32, 0x9a933108#32, 0xf100415f#32, 0x54000160#32, 0x9100e2a9#32, 0xaa1403ea#32, 0xaa0803eb#32, 0xf94026ac#32, 0x3840154d#32, 0xf100056b#32, 0x382c692d#32, 0x91000529#32, 0x54ffff61#32, 0xf94026a9#32, 0x8b080129#32, 0xcb080273#32, 0x8b080294#32, 0xf100413f#32, 0xf90026a9#32, 0x540000c1#32, 0x9100e2a1#32, 0xaa1503e0#32, 0x52800202#32, 0x94000000#32, 0xf90026bf#32, 0xf100427f#32, 0x54000103#32, 0x927cee76#32, 0xaa1503e0#32, 0xaa1403e1#32, 0xaa1603e2#32, 0x94000000#32, 0x8b160294#32, 0x92400e73#32, 0xb4000133#32, 0xaa1f03e8#32, 0x9100e2a9#32, 0x38686a8a#32, 0x3828692a#32, 0x91000508#32, 0xeb08027f#32, 0x54ffff81#32, 0xf90026b3#32, 0xa9424ff4#32, 0xa94157f6#32, 0xa8c37bfd#32, 0xd65f03c0#32, 0xd100c3ff#32, 0xa9024ff4#32, 0xaa0103f3#32, 0xf100405f#32, 0xaa0003f4#32, 0xa9017bfd#32, 0x910043fd#32, 0x54000963#32, 0x2944a688#32, 0x2945ae8a#32, 0xb940368c#32, 0x29403a6d#32, 0x2941426f#32, 0x91004273#32, 0xd1004042#32, 0xaa0e81b1#32, 0x120065ad#32, 0xaa0f81ce#32, 0xaa1081ef#32, 0x0b0d0108#32, 0xd35ace31#32, 0x0b50218c#32, 0xd354b5cd#32, 0xd34e9dee#32, 0x0b090229#32, 0x0b0a01aa#32, 0x52a0200d#32, 0x0b0e016b#32, 0x0b0d018c#32, 0x2904a688#32, 0x2905ae8a#32, 0xb900368c#32, 0x29403a8f#32, 0x2943c280#32, 0x29428683#32, 0x9ba87ded#32, 0xf1003c5f#32, 0x9ba97df1#32, 0x9ba9360d#32, 0x9baa4611#32, 0x9baa340d#32, 0x9bab4411#32, 0x9bab342d#32, 0x9bac4431#32, 0xb9400a81#32, 0x9baa7df2#32, 0x9bac346d#32, 0x9ba845d1#32, 0x9bab4a12#32, 0x9bac4812#32, 0x8b4d6a31#32, 0x9ba949d2#32, 0x120065ad#32, 0x9bab7de3#32, 0x9ba84832#32, 0xd35afe25#32, 0x9bac7def#32, 0x29419280#32, 0x9bac0e0c#32, 0x8b254250#32, 0x9baa31cc#32, 0x9ba9302c#32, 0xd35afe12#32, 0x9ba8300c#32, 0x9bab3dcb#32, 0x9baa2c2a#32, 0x8b32418b#32, 0x9ba92809#32, 0x1200660a#32, 0x9ba82488#32, 0xd35afd69#32, 0x1200656b#32, 0x2905ae8a#32, 0x8b294108#32, 0xd35afd09#32, 0x1200650c#32, 0xb900368c#32, 0x0b090928#32, 0x12006629#32, 0x0b0d0108#32, 0x2904a688#32, 0x54fff748#32, 0xb4000522#32, 0xaa1f03e8#32, 0x910003e9#32, 0x38686a6a#32, 0x3828692a#32, 0x91000508#32, 0xeb08005f#32, 0x54ffff81#32, 0xd100050a#32, 0x910003e9#32, 0xf100355f#32, 0x5280002a#32, 0x3822692a#32, 0x54000128#32, 0x528001ca#32, 0x8b080128#32, 0x2a1f03e1#32, 0xeb02014a#32, 0x91000500#32, 0x9a8a33e9#32, 0x91000522#32, 0x94000000#32, 0x294027e8#32, 0x29412fea#32, 0x2944ba8d#32, 0xaa09810c#32, 0xb9402e92#32, 0x12006508#32, 0xaa0a8129#32, 0xaa0b814a#32, 0xaa1f03e2#32, 0x29463e80#32, 0xd35acd90#32, 0xd354b531#32, 0xd34e9d41#32, 0x0b0801a8#32, 0x0b4b21ec#32, 0x0b0e0209#32, 0x0b12022a#32, 0x0b01000b#32, 0x17ffffa6#32, 0xa9424ff4#32, 0xa9417bfd#32, 0x9100c3ff#32, 0xd65f03c0#32, 0xa9be7bfd#32, 0x4b0003e8#32, 0xa9014ff4#32, 0xaa0103f3#32, 0x92401508#32, 0x910003fd#32, 0x8b080014#32, 0xf9402682#32, 0xb4000082#32, 0x9100e281#32, 0xaa1403e0#32, 0x94000000#32, 0x2944a688#32, 0x2945ae8a#32, 0xb940368c#32, 0x0b486929#32, 0x12006508#32, 0x0b49694a#32, 0x12006529#32, 0x0b4a696b#32, 0x1200654a#32, 0x0b4b698c#32, 0x1200656b#32, 0x531a7d8d#32, 0x32061591#32, 0x0b0d09ad#32, 0x0b0801a8#32, 0x1200650d#32, 0x0b486928#32, 0x110015a9#32, 0x0b49690e#32, 0x0b4e694f#32, 0x0b4f6970#32, 0x0b506a31#32, 0x531f7e20#32, 0x131f7e32#32, 0x51000400#32, 0x0a080248#32, 0x0a0a024a#32, 0x12006401#32, 0x0a0d024d#32, 0x0a0b024b#32, 0x0a0e002e#32, 0x0a0f002f#32, 0x0a090029#32, 0x0a100030#32, 0x2a0f014a#32, 0x2a0e0108#32, 0x0a12018c#32, 0x2a0901a9#32, 0x530c7d4d#32, 0x294a0692#32, 0x2a10016b#32, 0x53067d10#32, 0x0a110011#32, 0x294b3e8e#32, 0x2a086920#32, 0x2a0b39ad#32, 0x2a0a5210#32, 0x2904a289#32, 0x1200658c#32, 0x2b120008#32, 0x8b0e01a9#32, 0x53127d6d#32, 0x9a01020e#32, 0x2905ae8a#32, 0x2a0c022a#32, 0x8b4e8129#32, 0xb900368a#32, 0x2a0a21aa#32, 0x29003a68#32, 0xd360fd28#32, 0x0b0f014a#32, 0x0b080148#32, 0x29012269#32, 0xa9414ff4#32, 0xa8c27bfd#32, 0xd65f03c0#32] := by
  unfold Slice; decide +kernel

theorem seg2 : (bsslAeadText.relocs.all fun r => decide (r.off < 10456 ∨ 10456 + 472 ≤ r.off)) = true := by
  decide +kernel

theorem seg3 : (bsslAeadText.relocs.all fun r => decide (r.off < 10932 ∨ 10932 + 136 ≤ r.off)) = true := by
  decide +kernel

section
variable {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
include hP

theorem c_10516 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10516) =
    some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.sp) (Arm64.Reg.sp) 0x030#12 false) :=
  fun hCL => fetch_slice hP hCL sl_poly 93 10516 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10520 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10520) =
    some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x13#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000020#64)) :=
  fun hCL => fetch_slice hP hCL sl_poly 94 10520 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10524 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10524) =
    some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x01#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_slice hP hCL sl_poly 95 10524 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10528 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10528) =
    some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x02#5) 0x010#12 false) :=
  fun hCL => fetch_slice hP hCL sl_poly 96 10528 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10532 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10532) =
    some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x00#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_slice hP hCL sl_poly 97 10532 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10536 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10536) =
    some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.gpr 0x1e#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000010#64)) :=
  fun hCL => fetch_slice hP hCL sl_poly 98 10536 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10540 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10540) =
    some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.sp) 0x010#12 false) :=
  fun hCL => fetch_slice hP hCL sl_poly 99 10540 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10544 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10544) =
    some (Arm64.Instr.bCond (Arm64.CondCode.CC) 0x000000000000012c#64) :=
  fun hCL => fetch_slice hP hCL sl_poly 100 10544 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10548 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10548) =
    some (Arm64.Instr.ldp (Arm64.RegWidth.W32) false (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x09#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x14#5) 0x0000000000000024#64)) :=
  fun hCL => fetch_slice hP hCL sl_poly 101 10548 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10552 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10552) =
    some (Arm64.Instr.ldp (Arm64.RegWidth.W32) false (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x14#5) 0x000000000000002c#64)) :=
  fun hCL => fetch_slice hP hCL sl_poly 102 10552 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10556 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10556) =
    some (Arm64.Instr.ldr (Arm64.RegWidth.W32) (Arm64.MemWidth.W32) false (Arm64.Reg.gpr 0x0c#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x14#5) 0x0000000000000034#64)) :=
  fun hCL => fetch_slice hP hCL sl_poly 103 10556 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10560 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10560) =
    some (Arm64.Instr.ldp (Arm64.RegWidth.W32) false (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000000#64)) :=
  fun hCL => fetch_slice hP hCL sl_poly 104 10560 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10564 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10564) =
    some (Arm64.Instr.ldp (Arm64.RegWidth.W32) false (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x10#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000008#64)) :=
  fun hCL => fetch_slice hP hCL sl_poly 105 10564 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10568 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10568) =
    some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x13#5) 0x010#12 false) :=
  fun hCL => fetch_slice hP hCL sl_poly 106 10568 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10572 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10572) =
    some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.gpr 0x02#5) 0x010#12 false) :=
  fun hCL => fetch_slice hP hCL sl_poly 107 10572 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10576 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10576) =
    some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSL) 32) :=
  fun hCL => fetch_slice hP hCL sl_poly 108 10576 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10580 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10580) =
    some (Arm64.Instr.logicalImm (Arm64.RegWidth.W32) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0d#5) 0x03ffffff03ffffff#64) :=
  fun hCL => fetch_slice hP hCL sl_poly 109 10580 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10584 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10584) =
    some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.ShiftType.LSL) 32) :=
  fun hCL => fetch_slice hP hCL sl_poly 110 10584 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10588 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10588) =
    some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x10#5) (Arm64.ShiftType.LSL) 32) :=
  fun hCL => fetch_slice hP hCL sl_poly 111 10588 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10592 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10592) =
    some (Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_slice hP hCL sl_poly 112 10592 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10596 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10596) =
    some (Arm64.Instr.bitfield (Arm64.RegWidth.W64) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x11#5) 26 51) :=
  fun hCL => fetch_slice hP hCL sl_poly 113 10596 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10600 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10600) =
    some (Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x10#5) (Arm64.ShiftType.LSR) 8) :=
  fun hCL => fetch_slice hP hCL sl_poly 114 10600 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10604 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10604) =
    some (Arm64.Instr.bitfield (Arm64.RegWidth.W64) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0e#5) 20 45) :=
  fun hCL => fetch_slice hP hCL sl_poly 115 10604 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10608 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10608) =
    some (Arm64.Instr.bitfield (Arm64.RegWidth.W64) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x0f#5) 14 39) :=
  fun hCL => fetch_slice hP hCL sl_poly 116 10608 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10612 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10612) =
    some (Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_slice hP hCL sl_poly 117 10612 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10616 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10616) =
    some (Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_slice hP hCL sl_poly 118 10616 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10620 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10620) =
    some (Arm64.Instr.moveWide (Arm64.RegWidth.W32) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x0d#5) 0x0100#16 16) :=
  fun hCL => fetch_slice hP hCL sl_poly 119 10620 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10624 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10624) =
    some (Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_slice hP hCL sl_poly 120 10624 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10628 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10628) =
    some (Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_slice hP hCL sl_poly 121 10628 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10632 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10632) =
    some (Arm64.Instr.stp (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x09#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x14#5) 0x0000000000000024#64)) :=
  fun hCL => fetch_slice hP hCL sl_poly 122 10632 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10636 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10636) =
    some (Arm64.Instr.stp (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x14#5) 0x000000000000002c#64)) :=
  fun hCL => fetch_slice hP hCL sl_poly 123 10636 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10640 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10640) =
    some (Arm64.Instr.str (Arm64.MemWidth.W32) (Arm64.Reg.gpr 0x0c#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x14#5) 0x0000000000000034#64)) :=
  fun hCL => fetch_slice hP hCL sl_poly 124 10640 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10644 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10644) =
    some (Arm64.Instr.ldp (Arm64.RegWidth.W32) false (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x14#5) 0x0000000000000000#64)) :=
  fun hCL => fetch_slice hP hCL sl_poly 125 10644 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10648 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10648) =
    some (Arm64.Instr.ldp (Arm64.RegWidth.W32) false (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x10#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x14#5) 0x000000000000001c#64)) :=
  fun hCL => fetch_slice hP hCL sl_poly 126 10648 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10652 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10652) =
    some (Arm64.Instr.ldp (Arm64.RegWidth.W32) false (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.gpr 0x01#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x14#5) 0x0000000000000014#64)) :=
  fun hCL => fetch_slice hP hCL sl_poly 127 10652 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10656 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10656) =
    some (Arm64.Instr.dataProc3 (Arm64.RegWidth.W64) (Arm64.DataProc3Op.UMADDL) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.xzr)) :=
  fun hCL => fetch_slice hP hCL sl_poly 128 10656 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10660 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10660) =
    some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x02#5) 0x00f#12 false) :=
  fun hCL => fetch_slice hP hCL sl_poly 129 10660 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10664 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10664) =
    some (Arm64.Instr.dataProc3 (Arm64.RegWidth.W64) (Arm64.DataProc3Op.UMADDL) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.xzr)) :=
  fun hCL => fetch_slice hP hCL sl_poly 130 10664 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10668 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10668) =
    some (Arm64.Instr.dataProc3 (Arm64.RegWidth.W64) (Arm64.DataProc3Op.UMADDL) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0d#5)) :=
  fun hCL => fetch_slice hP hCL sl_poly 131 10668 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10672 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10672) =
    some (Arm64.Instr.dataProc3 (Arm64.RegWidth.W64) (Arm64.DataProc3Op.UMADDL) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x11#5)) :=
  fun hCL => fetch_slice hP hCL sl_poly 132 10672 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10676 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10676) =
    some (Arm64.Instr.dataProc3 (Arm64.RegWidth.W64) (Arm64.DataProc3Op.UMADDL) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0d#5)) :=
  fun hCL => fetch_slice hP hCL sl_poly 133 10676 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10680 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10680) =
    some (Arm64.Instr.dataProc3 (Arm64.RegWidth.W64) (Arm64.DataProc3Op.UMADDL) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x11#5)) :=
  fun hCL => fetch_slice hP hCL sl_poly 134 10680 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10684 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10684) =
    some (Arm64.Instr.dataProc3 (Arm64.RegWidth.W64) (Arm64.DataProc3Op.UMADDL) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0d#5)) :=
  fun hCL => fetch_slice hP hCL sl_poly 135 10684 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10688 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10688) =
    some (Arm64.Instr.dataProc3 (Arm64.RegWidth.W64) (Arm64.DataProc3Op.UMADDL) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x11#5)) :=
  fun hCL => fetch_slice hP hCL sl_poly 136 10688 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10692 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10692) =
    some (Arm64.Instr.ldr (Arm64.RegWidth.W32) (Arm64.MemWidth.W32) false (Arm64.Reg.gpr 0x01#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x14#5) 0x0000000000000008#64)) :=
  fun hCL => fetch_slice hP hCL sl_poly 137 10692 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10696 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10696) =
    some (Arm64.Instr.dataProc3 (Arm64.RegWidth.W64) (Arm64.DataProc3Op.UMADDL) (Arm64.Reg.gpr 0x12#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.xzr)) :=
  fun hCL => fetch_slice hP hCL sl_poly 138 10696 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10700 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10700) =
    some (Arm64.Instr.dataProc3 (Arm64.RegWidth.W64) (Arm64.DataProc3Op.UMADDL) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0d#5)) :=
  fun hCL => fetch_slice hP hCL sl_poly 139 10700 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10704 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10704) =
    some (Arm64.Instr.dataProc3 (Arm64.RegWidth.W64) (Arm64.DataProc3Op.UMADDL) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x11#5)) :=
  fun hCL => fetch_slice hP hCL sl_poly 140 10704 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10708 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10708) =
    some (Arm64.Instr.dataProc3 (Arm64.RegWidth.W64) (Arm64.DataProc3Op.UMADDL) (Arm64.Reg.gpr 0x12#5) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x12#5)) :=
  fun hCL => fetch_slice hP hCL sl_poly 141 10708 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10712 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10712) =
    some (Arm64.Instr.dataProc3 (Arm64.RegWidth.W64) (Arm64.DataProc3Op.UMADDL) (Arm64.Reg.gpr 0x12#5) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x12#5)) :=
  fun hCL => fetch_slice hP hCL sl_poly 142 10712 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10716 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10716) =
    some (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSR) 26) :=
  fun hCL => fetch_slice hP hCL sl_poly 143 10716 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10720 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10720) =
    some (Arm64.Instr.dataProc3 (Arm64.RegWidth.W64) (Arm64.DataProc3Op.UMADDL) (Arm64.Reg.gpr 0x12#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x12#5)) :=
  fun hCL => fetch_slice hP hCL sl_poly 144 10720 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10724 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10724) =
    some (Arm64.Instr.logicalImm (Arm64.RegWidth.W32) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0d#5) 0x03ffffff03ffffff#64) :=
  fun hCL => fetch_slice hP hCL sl_poly 145 10724 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10728 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10728) =
    some (Arm64.Instr.dataProc3 (Arm64.RegWidth.W64) (Arm64.DataProc3Op.UMADDL) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.xzr)) :=
  fun hCL => fetch_slice hP hCL sl_poly 146 10728 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10732 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10732) =
    some (Arm64.Instr.dataProc3 (Arm64.RegWidth.W64) (Arm64.DataProc3Op.UMADDL) (Arm64.Reg.gpr 0x12#5) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x12#5)) :=
  fun hCL => fetch_slice hP hCL sl_poly 147 10732 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10736 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10736) =
    some (Arm64.Instr.bitfield (Arm64.RegWidth.W64) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x11#5) 26 63) :=
  fun hCL => fetch_slice hP hCL sl_poly 148 10736 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10740 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10740) =
    some (Arm64.Instr.dataProc3 (Arm64.RegWidth.W64) (Arm64.DataProc3Op.UMADDL) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.xzr)) :=
  fun hCL => fetch_slice hP hCL sl_poly 149 10740 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10744 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10744) =
    some (Arm64.Instr.ldp (Arm64.RegWidth.W32) false (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x04#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x14#5) 0x000000000000000c#64)) :=
  fun hCL => fetch_slice hP hCL sl_poly 150 10744 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10748 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10748) =
    some (Arm64.Instr.dataProc3 (Arm64.RegWidth.W64) (Arm64.DataProc3Op.UMADDL) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x03#5)) :=
  fun hCL => fetch_slice hP hCL sl_poly 151 10748 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10752 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10752) =
    some (Arm64.Instr.addSubExt (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x12#5) (Arm64.Reg.gpr 0x05#5) (Arm64.ExtendType.UXTW) 0) :=
  fun hCL => fetch_slice hP hCL sl_poly 152 10752 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10756 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10756) =
    some (Arm64.Instr.dataProc3 (Arm64.RegWidth.W64) (Arm64.DataProc3Op.UMADDL) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0c#5)) :=
  fun hCL => fetch_slice hP hCL sl_poly 153 10756 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10760 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10760) =
    some (Arm64.Instr.dataProc3 (Arm64.RegWidth.W64) (Arm64.DataProc3Op.UMADDL) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0c#5)) :=
  fun hCL => fetch_slice hP hCL sl_poly 154 10760 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10764 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10764) =
    some (Arm64.Instr.bitfield (Arm64.RegWidth.W64) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x12#5) (Arm64.Reg.gpr 0x10#5) 26 63) :=
  fun hCL => fetch_slice hP hCL sl_poly 155 10764 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10768 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10768) =
    some (Arm64.Instr.dataProc3 (Arm64.RegWidth.W64) (Arm64.DataProc3Op.UMADDL) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x0c#5)) :=
  fun hCL => fetch_slice hP hCL sl_poly 156 10768 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10772 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10772) =
    some (Arm64.Instr.dataProc3 (Arm64.RegWidth.W64) (Arm64.DataProc3Op.UMADDL) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0f#5)) :=
  fun hCL => fetch_slice hP hCL sl_poly 157 10772 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10776 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10776) =
    some (Arm64.Instr.dataProc3 (Arm64.RegWidth.W64) (Arm64.DataProc3Op.UMADDL) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0b#5)) :=
  fun hCL => fetch_slice hP hCL sl_poly 158 10776 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10780 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10780) =
    some (Arm64.Instr.addSubExt (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x12#5) (Arm64.ExtendType.UXTW) 0) :=
  fun hCL => fetch_slice hP hCL sl_poly 159 10780 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10784 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10784) =
    some (Arm64.Instr.dataProc3 (Arm64.RegWidth.W64) (Arm64.DataProc3Op.UMADDL) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0a#5)) :=
  fun hCL => fetch_slice hP hCL sl_poly 160 10784 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10788 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10788) =
    some (Arm64.Instr.logicalImm (Arm64.RegWidth.W32) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x10#5) 0x03ffffff03ffffff#64) :=
  fun hCL => fetch_slice hP hCL sl_poly 161 10788 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10792 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10792) =
    some (Arm64.Instr.dataProc3 (Arm64.RegWidth.W64) (Arm64.DataProc3Op.UMADDL) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x09#5)) :=
  fun hCL => fetch_slice hP hCL sl_poly 162 10792 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10796 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10796) =
    some (Arm64.Instr.bitfield (Arm64.RegWidth.W64) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0b#5) 26 63) :=
  fun hCL => fetch_slice hP hCL sl_poly 163 10796 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10800 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10800) =
    some (Arm64.Instr.logicalImm (Arm64.RegWidth.W32) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x0b#5) 0x03ffffff03ffffff#64) :=
  fun hCL => fetch_slice hP hCL sl_poly 164 10800 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10804 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10804) =
    some (Arm64.Instr.stp (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x14#5) 0x000000000000002c#64)) :=
  fun hCL => fetch_slice hP hCL sl_poly 165 10804 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10808 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10808) =
    some (Arm64.Instr.addSubExt (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ExtendType.UXTW) 0) :=
  fun hCL => fetch_slice hP hCL sl_poly 166 10808 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10812 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10812) =
    some (Arm64.Instr.bitfield (Arm64.RegWidth.W64) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x08#5) 26 63) :=
  fun hCL => fetch_slice hP hCL sl_poly 167 10812 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10816 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10816) =
    some (Arm64.Instr.logicalImm (Arm64.RegWidth.W32) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x08#5) 0x03ffffff03ffffff#64) :=
  fun hCL => fetch_slice hP hCL sl_poly 168 10816 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10820 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10820) =
    some (Arm64.Instr.str (Arm64.MemWidth.W32) (Arm64.Reg.gpr 0x0c#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x14#5) 0x0000000000000034#64)) :=
  fun hCL => fetch_slice hP hCL sl_poly 169 10820 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10824 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10824) =
    some (Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 2) :=
  fun hCL => fetch_slice hP hCL sl_poly 170 10824 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10828 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10828) =
    some (Arm64.Instr.logicalImm (Arm64.RegWidth.W32) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x11#5) 0x03ffffff03ffffff#64) :=
  fun hCL => fetch_slice hP hCL sl_poly 171 10828 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10832 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10832) =
    some (Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_slice hP hCL sl_poly 172 10832 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10836 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10836) =
    some (Arm64.Instr.stp (Arm64.RegWidth.W32) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x09#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x14#5) 0x0000000000000024#64)) :=
  fun hCL => fetch_slice hP hCL sl_poly 173 10836 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10840 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10840) =
    some (Arm64.Instr.bCond (Arm64.CondCode.HI) 0xfffffffffffffee8#64) :=
  fun hCL => fetch_slice hP hCL sl_poly 174 10840 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10844 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10844) =
    some (Arm64.Instr.cbz (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x02#5) 0x00000000000000a4#64) :=
  fun hCL => fetch_slice hP hCL sl_poly 175 10844 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10848 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10848) =
    some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_slice hP hCL sl_poly 176 10848 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10852 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10852) =
    some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.sp) 0x000#12 false) :=
  fun hCL => fetch_slice hP hCL sl_poly 177 10852 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10856 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10856) =
    some (Arm64.Instr.ldr (Arm64.RegWidth.W32) (Arm64.MemWidth.B8) false (Arm64.Reg.gpr 0x0a#5) (Arm64.AddrMode.RegOffset (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x08#5) (Arm64.ExtendType.UXTX) 0)) :=
  fun hCL => fetch_slice hP hCL sl_poly 178 10856 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10860 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10860) =
    some (Arm64.Instr.str (Arm64.MemWidth.B8) (Arm64.Reg.gpr 0x0a#5) (Arm64.AddrMode.RegOffset (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x08#5) (Arm64.ExtendType.UXTX) 0)) :=
  fun hCL => fetch_slice hP hCL sl_poly 179 10860 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10864 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10864) =
    some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) 0x001#12 false) :=
  fun hCL => fetch_slice hP hCL sl_poly 180 10864 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10868 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10868) =
    some (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.gpr 0x08#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_slice hP hCL sl_poly 181 10868 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10872 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10872) =
    some (Arm64.Instr.bCond (Arm64.CondCode.NE) 0xfffffffffffffff0#64) :=
  fun hCL => fetch_slice hP hCL sl_poly 182 10872 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10876 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10876) =
    some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x08#5) 0x001#12 false) :=
  fun hCL => fetch_slice hP hCL sl_poly 183 10876 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10880 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10880) =
    some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.sp) 0x000#12 false) :=
  fun hCL => fetch_slice hP hCL sl_poly 184 10880 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10884 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10884) =
    some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x0a#5) 0x00d#12 false) :=
  fun hCL => fetch_slice hP hCL sl_poly 185 10884 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10888 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10888) =
    some (Arm64.Instr.moveWide (Arm64.RegWidth.W32) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x0a#5) 0x0001#16 0) :=
  fun hCL => fetch_slice hP hCL sl_poly 186 10888 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10892 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10892) =
    some (Arm64.Instr.str (Arm64.MemWidth.B8) (Arm64.Reg.gpr 0x0a#5) (Arm64.AddrMode.RegOffset (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x02#5) (Arm64.ExtendType.UXTX) 0)) :=
  fun hCL => fetch_slice hP hCL sl_poly 187 10892 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10896 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10896) =
    some (Arm64.Instr.bCond (Arm64.CondCode.HI) 0x0000000000000024#64) :=
  fun hCL => fetch_slice hP hCL sl_poly 188 10896 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10900 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10900) =
    some (Arm64.Instr.moveWide (Arm64.RegWidth.W32) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x0a#5) 0x000e#16 0) :=
  fun hCL => fetch_slice hP hCL sl_poly 189 10900 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10904 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10904) =
    some (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x08#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_slice hP hCL sl_poly 190 10904 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10908 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10908) =
    some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_slice hP hCL sl_poly 191 10908 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10912 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10912) =
    some (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x02#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_slice hP hCL sl_poly 192 10912 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10916 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10916) =
    some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x08#5) 0x001#12 false) :=
  fun hCL => fetch_slice hP hCL sl_poly 193 10916 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10920 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10920) =
    some (Arm64.Instr.condSelect (Arm64.RegWidth.W64) (Arm64.CondSelectOp.CSEL) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x0a#5) (Arm64.CondCode.CC)) :=
  fun hCL => fetch_slice hP hCL sl_poly 194 10920 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10924 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10924) =
    some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.gpr 0x09#5) 0x001#12 false) :=
  fun hCL => fetch_slice hP hCL sl_poly 195 10924 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg2 (by decide) (by decide)) (by rfl)

theorem c_10928 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10928) =
    some (.bl (pl.ρ "memset" - (pl.base + BitVec.ofNat 64 10928))) := fun hCL => by
  rw [fetch_bl hP hCL (r := { off := 10928, kind := .call26, sym := "memset" }) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel),
    target_extern rfl rfl (by decide +kernel)]

theorem c_10932 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10932) =
    some (Arm64.Instr.ldp (Arm64.RegWidth.W32) false (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x09#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000000#64)) :=
  fun hCL => fetch_slice hP hCL sl_poly 197 10932 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg3 (by decide) (by decide)) (by rfl)

theorem c_10936 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10936) =
    some (Arm64.Instr.ldp (Arm64.RegWidth.W32) false (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000008#64)) :=
  fun hCL => fetch_slice hP hCL sl_poly 198 10936 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg3 (by decide) (by decide)) (by rfl)

theorem c_10940 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10940) =
    some (Arm64.Instr.ldp (Arm64.RegWidth.W32) false (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x14#5) 0x0000000000000024#64)) :=
  fun hCL => fetch_slice hP hCL sl_poly 199 10940 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg3 (by decide) (by decide)) (by rfl)

theorem c_10944 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10944) =
    some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 32) :=
  fun hCL => fetch_slice hP hCL sl_poly 200 10944 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg3 (by decide) (by decide)) (by rfl)

theorem c_10948 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10948) =
    some (Arm64.Instr.ldr (Arm64.RegWidth.W32) (Arm64.MemWidth.W32) false (Arm64.Reg.gpr 0x12#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x14#5) 0x000000000000002c#64)) :=
  fun hCL => fetch_slice hP hCL sl_poly 201 10948 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg3 (by decide) (by decide)) (by rfl)

theorem c_10952 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10952) =
    some (Arm64.Instr.logicalImm (Arm64.RegWidth.W32) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) 0x03ffffff03ffffff#64) :=
  fun hCL => fetch_slice hP hCL sl_poly 202 10952 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg3 (by decide) (by decide)) (by rfl)

theorem c_10956 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10956) =
    some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.ShiftType.LSL) 32) :=
  fun hCL => fetch_slice hP hCL sl_poly 203 10956 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg3 (by decide) (by decide)) (by rfl)

theorem c_10960 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10960) =
    some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.ShiftType.LSL) 32) :=
  fun hCL => fetch_slice hP hCL sl_poly 204 10960 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg3 (by decide) (by decide)) (by rfl)

theorem c_10964 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10964) =
    some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_slice hP hCL sl_poly 205 10964 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg3 (by decide) (by decide)) (by rfl)

theorem c_10968 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10968) =
    some (Arm64.Instr.ldp (Arm64.RegWidth.W32) false (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x14#5) 0x0000000000000030#64)) :=
  fun hCL => fetch_slice hP hCL sl_poly 206 10968 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg3 (by decide) (by decide)) (by rfl)

theorem c_10972 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10972) =
    some (Arm64.Instr.bitfield (Arm64.RegWidth.W64) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x0c#5) 26 51) :=
  fun hCL => fetch_slice hP hCL sl_poly 207 10972 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg3 (by decide) (by decide)) (by rfl)

theorem c_10976 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10976) =
    some (Arm64.Instr.bitfield (Arm64.RegWidth.W64) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x09#5) 20 45) :=
  fun hCL => fetch_slice hP hCL sl_poly 208 10976 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg3 (by decide) (by decide)) (by rfl)

theorem c_10980 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10980) =
    some (Arm64.Instr.bitfield (Arm64.RegWidth.W64) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x0a#5) 14 39) :=
  fun hCL => fetch_slice hP hCL sl_poly 209 10980 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg3 (by decide) (by decide)) (by rfl)

theorem c_10984 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10984) =
    some (Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x08#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_slice hP hCL sl_poly 210 10984 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg3 (by decide) (by decide)) (by rfl)

theorem c_10988 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10988) =
    some (Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0c#5) (Arm64.Reg.gpr 0x0f#5) (Arm64.Reg.gpr 0x0b#5) (Arm64.ShiftType.LSR) 8) :=
  fun hCL => fetch_slice hP hCL sl_poly 211 10988 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg3 (by decide) (by decide)) (by rfl)

theorem c_10992 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10992) =
    some (Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.gpr 0x0e#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_slice hP hCL sl_poly 212 10992 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg3 (by decide) (by decide)) (by rfl)

theorem c_10996 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 10996) =
    some (Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.gpr 0x11#5) (Arm64.Reg.gpr 0x12#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_slice hP hCL sl_poly 213 10996 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg3 (by decide) (by decide)) (by rfl)

theorem c_11000 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11000) =
    some (Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0b#5) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x01#5) (Arm64.ShiftType.LSL) 0) :=
  fun hCL => fetch_slice hP hCL sl_poly 214 11000 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg3 (by decide) (by decide)) (by rfl)

theorem c_11004 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11004) =
    some (Arm64.Instr.b 0xfffffffffffffe98#64) :=
  fun hCL => fetch_slice hP hCL sl_poly 215 11004 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg3 (by decide) (by decide)) (by rfl)

theorem c_11008 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11008) =
    some (Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x13#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000020#64)) :=
  fun hCL => fetch_slice hP hCL sl_poly 216 11008 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg3 (by decide) (by decide)) (by rfl)

theorem c_11012 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11012) =
    some (Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.gpr 0x1e#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000010#64)) :=
  fun hCL => fetch_slice hP hCL sl_poly 217 11012 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg3 (by decide) (by decide)) (by rfl)

theorem c_11016 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11016) =
    some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.sp) (Arm64.Reg.sp) 0x030#12 false) :=
  fun hCL => fetch_slice hP hCL sl_poly 218 11016 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg3 (by decide) (by decide)) (by rfl)

theorem c_11020 : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m (pl.base + BitVec.ofNat 64 11020) =
    some (Arm64.Instr.ret (Arm64.Reg.gpr 0x1e#5)) :=
  fun hCL => fetch_slice hP hCL sl_poly 219 11020 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg3 (by decide) (by decide)) (by rfl)

end

end AeadNoLeaksK7
end

section
set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK7.Blk

open Arm64 Arm64.Obj AeadNoLeaksFw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl

section
variable (svc : State → State) (s : State)
theorem ex_dataProc3' (w : RegWidth) (op : DataProc3Op) (rd rn rm ra : Reg) :
    execInstWithSvc svc (.dataProc3 w op rd rn rm ra) s = execDataProc3 w op rd rn rm ra s := rfl
theorem ex_addSubExt' (w : RegWidth) (op : AddSubOp) (rd rn rm : Reg) (e : ExtendType) (a : Nat) :
    execInstWithSvc svc (.addSubExt w op rd rn rm e a) s = execAddSubExt w op rd rn rm e a s := rfl
theorem ex_moveWide' (w : RegWidth) (op : MoveWideOp) (rd : Reg) (imm : BitVec 16) (hw : Nat) :
    execInstWithSvc svc (.moveWide w op rd imm hw) s = execMoveWide w op rd imm hw s := rfl
end

/-- The flags of `cmp x, y` (`subs xzr, x, y`). -/
def cmpF (x y : BitVec 64) : PState := (AddWithCarry64 x (~~~y) true).2

theorem cmpF_hi (x y : BitVec 64) : ConditionHolds .HI (cmpF x y) = decide (y.toNat < x.toNat) :=
  hi_cmp x y

theorem cmpF_ne (x y : BitVec 64) : ConditionHolds .NE (cmpF x y) = decide (x ≠ y) :=
  ne_cmp x y

theorem cmpF_cc (x y : BitVec 64) : ConditionHolds .CC (cmpF x y) = decide (x.toNat < y.toNat) := by
  simp only [ConditionHolds, cmpF, c_eq]
  by_cases h : y.toNat ≤ x.toNat <;> simp [h]; omega

section
variable {cpu : V2.Cpu} {ex : String → Option (State → State)} {pl : Placement} {s0 : State}
  {pc : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
  {v : BitVec 5 → BitVec 128} {Q : State → Prop}

/-- `sub sp, sp, #imm`. -/
theorem r_subSp {imm : BitVec 12}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.addSubImm .W64 .SUB .sp .sp imm false))
    (h : Run cpu pl ex (mkS s0 (pc + 4#64) r (sp - BitVec.ofNat 64 imm.toNat) ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  refine Run.mk hrun hf (Run.congr ?_ h)
  rw [ex_addSubImm]
  simp only [execAddSubImm, State.readReg, mkS_readSp, evalAddSub, State.writeReg, mkS_writeSp,
    mkS_advancePC, Bool.false_eq_true, if_false, BitVec.zeroExtend_eq_setWidth]
  congr 1
  rw [if_pos trivial, awc_sub]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_sub]

/-- `add sp, sp, #imm`. -/
theorem r_addSp {imm : BitVec 12}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.addSubImm .W64 .ADD .sp .sp imm false))
    (h : Run cpu pl ex (mkS s0 (pc + 4#64) r (sp + BitVec.ofNat 64 imm.toNat) ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  refine Run.mk hrun hf (Run.congr ?_ h)
  rw [ex_addSubImm]
  simp only [execAddSubImm, State.readReg, mkS_readSp, evalAddSub, State.writeReg, mkS_writeSp,
    mkS_advancePC, Bool.false_eq_true, if_false, awc_false_fst]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add]

/-- `add xd, sp, #imm`. -/
theorem r_addGprSp {d : BitVec 5} {imm : BitVec 12}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.addSubImm .W64 .ADD (.gpr d) .sp imm false))
    (hd : d ≠ 31#5 := by decide)
    (h : Run cpu pl ex (mkS s0 (pc + 4#64) (upd r d (sp + BitVec.ofNat 64 imm.toNat)) sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  refine Run.mk hrun hf (Run.congr ?_ h)
  rw [ex_add_gpr_sp d hd]
  congr 3
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add]

/-- `sub xd, xn, #imm`. -/
theorem r_subImm64 {d n : BitVec 5} {imm : BitVec 12}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.addSubImm .W64 .SUB (.gpr d) (.gpr n) imm false))
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide)
    (h : Run cpu pl ex (mkS s0 (pc + 4#64) (upd r d (r n - BitVec.ofNat 64 imm.toNat)) sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  refine Run.mk hrun hf (Run.congr ?_ h)
  rw [ex_sub_imm d n hd hn]
  congr 3
  apply BitVec.eq_of_toNat_eq
  simp

/-- `cmp xn, #imm`. -/
theorem r_cmpImm {n : BitVec 5} {imm : BitVec 12}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.addSubImm .W64 .SUBS .xzr (.gpr n) imm false))
    (hn : n ≠ 31#5 := by decide)
    (h : Run cpu pl ex (mkS s0 (pc + 4#64) r sp (cmpF (r n) (BitVec.ofNat 64 imm.toNat)) m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  refine Run.mk hrun hf (Run.congr ?_ h)
  rw [ex_cmp_imm n hn]
  simp only [cmpF]
  congr 4
  apply BitVec.eq_of_toNat_eq
  simp

/-- `cmp xn, xk`. -/
theorem r_cmpReg {n k : BitVec 5}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr k) .LSL 0))
    (hn : n ≠ 31#5 := by decide) (hk : k ≠ 31#5 := by decide)
    (h : Run cpu pl ex (mkS s0 (pc + 4#64) r sp (cmpF (r n) (r k)) m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  refine Run.mk hrun hf (Run.congr ?_ h)
  rw [ex_cmp_reg n k hn hk]; rfl

/-- `subs xd, xn, xk`. -/
theorem r_subsReg {d n k : BitVec 5}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.addSubShift .W64 .SUBS (.gpr d) (.gpr n) (.gpr k) .LSL 0))
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide) (hk : k ≠ 31#5 := by decide)
    (h : Run cpu pl ex (mkS s0 (pc + 4#64) (upd r d (r n - r k)) sp (cmpF (r n) (r k)) m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  refine Run.mk hrun hf (Run.congr ?_ h)
  rw [ex_addSubShift]
  simp [execAddSubShift, State.readReg, State.writeReg, evalAddSub, shiftVal, shift64, hd, hn, hk,
    awc_sub, cmpF]

/-- `b.<c>`. -/
theorem r_bcond {c : CondCode} {off : BitVec 64}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc = some (.bCond c off))
    (h : Run cpu pl ex (mkS s0 (if ConditionHolds c ps then pc + off else pc + 4#64) r sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q :=
  Run.mk hrun hf (Run.congr (ex_bcond c off).symm h)

theorem r_bcond_t {c : CondCode} {off : BitVec 64}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc = some (.bCond c off))
    (hc : ConditionHolds c ps = true)
    (h : Run cpu pl ex (mkS s0 (pc + off) r sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q :=
  r_bcond hrun hf (by rw [if_pos hc]; exact h)

theorem r_bcond_f {c : CondCode} {off : BitVec 64}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc = some (.bCond c off))
    (hc : ConditionHolds c ps = false)
    (h : Run cpu pl ex (mkS s0 (pc + 4#64) r sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q :=
  r_bcond hrun hf (by rw [if_neg (by simp [hc])]; exact h)

/-- `b`. -/
theorem r_b {off : BitVec 64}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc = some (.b off))
    (h : Run cpu pl ex (mkS s0 (pc + off) r sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q :=
  Run.mk hrun hf (Run.congr (ex_b off).symm h)

/-- `umull xd, wn, wk` (`umaddl xd, wn, wk, xzr`). -/
theorem r_umull {d n k : BitVec 5}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.dataProc3 .W64 .UMADDL (.gpr d) (.gpr n) (.gpr k) .xzr))
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide) (hk : k ≠ 31#5 := by decide)
    (h : ∀ w : BitVec 64, w.toNat = (r n).toNat % 2 ^ 32 * ((r k).toNat % 2 ^ 32) →
      Run cpu pl ex (mkS s0 (pc + 4#64) (upd r d w) sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  refine r_gen (val := ?val) hrun hf ?hex ?hv h
  case hex =>
    rw [ex_dataProc3']
    simp only [execDataProc3, State.readReg32, State.writeReg, mkS_readGpr, mkS_readXzr, hd, hn, hk,
      if_false, mkS_writeGpr, mkS_advancePC]
    rfl
  case hv =>
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth,
      BitVec.zeroExtend_eq_setWidth, BitVec.toNat_ofNat]
    have h1 := Nat.mod_lt (r n).toNat (show 0 < 2 ^ 32 by decide)
    have h2 := Nat.mod_lt (r k).toNat (show 0 < 2 ^ 32 by decide)
    have : (r n).toNat % 2 ^ 32 * ((r k).toNat % 2 ^ 32) < 2 ^ 64 := by
      calc _ < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' h1 h2
        _ = 2 ^ 64 := by norm_num
    rw [Nat.mod_eq_of_lt (a := (r n).toNat % 2 ^ 32) (by omega),
      Nat.mod_eq_of_lt (a := (r k).toNat % 2 ^ 32) (by omega)]
    omega

/-- `umaddl xd, wn, wk, xa`. -/
theorem r_umaddl {d n k a : BitVec 5}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.dataProc3 .W64 .UMADDL (.gpr d) (.gpr n) (.gpr k) (.gpr a)))
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide) (hk : k ≠ 31#5 := by decide)
    (ha : a ≠ 31#5 := by decide)
    (h : ∀ w : BitVec 64,
      w.toNat = ((r a).toNat + (r n).toNat % 2 ^ 32 * ((r k).toNat % 2 ^ 32)) % 2 ^ 64 →
      Run cpu pl ex (mkS s0 (pc + 4#64) (upd r d w) sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  refine r_gen (val := ?val) hrun hf ?hex ?hv h
  case hex =>
    rw [ex_dataProc3']
    simp only [execDataProc3, State.readReg32, State.writeReg, mkS_readGpr, hd, hn, hk, ha,
      if_false, mkS_writeGpr, mkS_advancePC]
    rfl
  case hv =>
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth,
      BitVec.zeroExtend_eq_setWidth]
    have h1 := Nat.mod_lt (r n).toNat (show 0 < 2 ^ 32 by decide)
    have h2 := Nat.mod_lt (r k).toNat (show 0 < 2 ^ 32 by decide)
    have : (r n).toNat % 2 ^ 32 * ((r k).toNat % 2 ^ 32) < 2 ^ 64 := by
      calc _ < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' h1 h2
        _ = 2 ^ 64 := by norm_num
    rw [Nat.mod_eq_of_lt (a := (r n).toNat % 2 ^ 32) (by omega),
      Nat.mod_eq_of_lt (a := (r k).toNat % 2 ^ 32) (by omega),
      Nat.mod_eq_of_lt (a := (r n).toNat % 2 ^ 32 * ((r k).toNat % 2 ^ 32)) this]

/-- `add xd, xn, wk, uxtw`. -/
theorem r_addUxtw {d n k : BitVec 5}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.addSubExt .W64 .ADD (.gpr d) (.gpr n) (.gpr k) .UXTW 0))
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide) (hk : k ≠ 31#5 := by decide)
    (h : ∀ w : BitVec 64, w.toNat = ((r n).toNat + (r k).toNat % 2 ^ 32) % 2 ^ 64 →
      Run cpu pl ex (mkS s0 (pc + 4#64) (upd r d w) sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  refine r_gen (val := ?val) hrun hf ?hex ?hv h
  case hex =>
    rw [ex_addSubExt']
    simp only [execAddSubExt, State.readReg, State.writeReg, mkS_readGpr, hd, hn, hk,
      if_false, mkS_writeGpr, mkS_advancePC, evalAddSub, Bool.false_eq_true]
    rfl
  case hv =>
    simp only [AddWithCarry64, extendVal, Bool.false_eq_true, if_false, BitVec.toNat_setWidth,
      BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_add,
      BitVec.shiftLeft_zero, BitVec.toNat_ofNat]
    have := (r n).isLt; have := (r k).isLt
    omega

theorem orr_lsl32_toNat (x y : BitVec 64) (hx : x.toNat < 2 ^ 32) :
    (x ||| y <<< 32).toNat = x.toNat + 2 ^ 32 * (y.toNat % 2 ^ 32) := by
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.or_comm]
  have e : y.toNat <<< 32 % 2 ^ 64 = (y.toNat % 2 ^ 32) <<< 32 := by
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq,
      show (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 by norm_num, Nat.mul_mod_mul_right]
  rw [e, ← Nat.shiftLeft_add_eq_or_of_lt hx, Nat.shiftLeft_eq]
  omega

/-- `orr xd, xn, xk, lsl #32` with `xn < 2^32`. -/
theorem r_orrLsl32 {d n k : BitVec 5}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.logicalShift .W64 .ORR (.gpr d) (.gpr n) (.gpr k) .LSL 32))
    (hlt : (r n).toNat < 2 ^ 32)
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide) (hk : k ≠ 31#5 := by decide)
    (h : ∀ w : BitVec 64, w.toNat = (r n).toNat + 2 ^ 32 * ((r k).toNat % 2 ^ 32) →
      Run cpu pl ex (mkS s0 (pc + 4#64) (upd r d w) sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  refine r_gen (val := ?val) hrun hf ?hex ?hv h
  case hex =>
    rw [ex_orr_shift d n k hd hn hk]
  case hv =>
    simp only [shift64, Nat.reduceMod]
    exact orr_lsl32_toNat _ _ hlt

/-- `ubfx xd, xn, #lsb, #26` (`ubfm xd, xn, #lsb, #(lsb+25)`). -/
theorem r_ubfx {d n : BitVec 5} {lsb hi : Nat}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.bitfield .W64 .UBFM (.gpr d) (.gpr n) lsb hi))
    (hl : lsb < 64 ∧ hi = lsb + 25 ∧ hi < 63 := by decide)
    (hd : d ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide)
    (h : ∀ w : BitVec 64, w.toNat = (r n).toNat / 2 ^ lsb % 2 ^ 26 →
      Run cpu pl ex (mkS s0 (pc + 4#64) (upd r d w) sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  obtain ⟨h1, rfl, h3⟩ := hl
  refine r_gen (val := ?val) hrun hf ?hex ?hv h
  case hex =>
    rw [AeadNoLeaksFw.ex_bitfield .UBFM d n hd hn]
  case hv =>
    simp only [evalBitfield]
    have e1 : (lsb + 25) % 64 = lsb + 25 := Nat.mod_eq_of_lt (by omega)
    have e2 : lsb % 64 = lsb := Nat.mod_eq_of_lt (by omega)
    have c1 : (lsb + 25 + 1 == 64) = false := by simp; omega
    have c2 : ¬ (lsb > lsb + 25) := by omega
    simp [e1, e2, c1, c2]
    simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow]
    rw [show (67108863 : Nat) = 2 ^ 26 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]

/-- `mov wd, #(imm << hw)` (`movz`, 32-bit). -/
theorem r_movz32 {d : BitVec 5} {imm : BitVec 16} {hw : Nat}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.moveWide .W32 .MOVZ (.gpr d) imm hw))
    (hd : d ≠ 31#5 := by decide)
    (h : ∀ w : BitVec 64, w.toNat = imm.toNat * 2 ^ hw % 2 ^ 64 % 2 ^ 32 →
      Run cpu pl ex (mkS s0 (pc + 4#64) (upd r d w) sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  refine r_gen (val := ?val) hrun hf ?hex ?hv h
  case hex =>
    rw [ex_moveWide']
    simp only [execMoveWide, State.writeReg, hd, if_false, mkS_writeGpr, mkS_advancePC]
    rfl
  case hv =>
    simp [BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have := imm.isLt
    omega

/-- `mov xd, xzr` (`orr xd, xzr, xzr`). -/
theorem r_movZero64 {d : BitVec 5}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.logicalShift .W64 .ORR (.gpr d) .xzr .xzr .LSL 0))
    (hd : d ≠ 31#5 := by decide)
    (h : Run cpu pl ex (mkS s0 (pc + 4#64) (upd r d 0#64) sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  refine Run.mk hrun hf (Run.congr ?_ h)
  rw [ex_logicalShift]
  simp [State.readReg, State.writeReg, hd, evalLogical, shiftVal, shift64]

/-- `mov wd, wzr` (`orr wd, wzr, wzr`). -/
theorem r_movZero32 {d : BitVec 5}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.logicalShift .W32 .ORR (.gpr d) .xzr .xzr .LSL 0))
    (hd : d ≠ 31#5 := by decide)
    (h : Run cpu pl ex (mkS s0 (pc + 4#64) (upd r d 0#64) sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  refine Run.mk hrun hf (Run.congr ?_ h)
  rw [ex_logicalShift]
  simp [State.readReg, State.writeReg, State.readReg32, hd, evalLogical, shiftVal, shift32]

/-- `csel xd, xzr, xk, <c>`. -/
theorem r_cselZ {d k : BitVec 5} {c : CondCode}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.condSelect .W64 .CSEL (.gpr d) .xzr (.gpr k) c))
    (hd : d ≠ 31#5 := by decide) (hk : k ≠ 31#5 := by decide)
    (h : Run cpu pl ex (mkS s0 (pc + 4#64) (upd r d (if ConditionHolds c ps then 0#64 else r k))
      sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  refine Run.mk hrun hf (Run.congr ?_ h)
  by_cases hc : ConditionHolds c ps = true <;>
    simp [execInstWithSvc, State.readReg, State.writeReg, hd, hk, hc]

end

end AeadNoLeaksK7.Blk
end

section
set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK7.Blk

open Arm64 Arm64.Obj AeadNoLeaksFw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl

/-- A 32-bit word inside readable bytes. -/
theorem readable32 {m : Memory} {a : BitVec 64} {K : List (BitVec 8)} (h : Readable m a K)
    (hK : K.length = 4) :
    (m.read32 a).toNat = Poly1305Boringssl.leBytesToNum K ∧ m.canRead a 4 = true := by
  obtain ⟨b0, b1, b2, b3, rfl⟩ := list4 hK
  refine ⟨?_, canRead_of fun i hi => (h i (by simpa using hi)).2⟩
  have h0 := (h 0 (by simp)).1
  have h1 := (h 1 (by simp)).1
  have h2 := (h 2 (by simp)).1
  have h3 := (h 3 (by simp)).1
  simp only [BitVec.ofNat_eq_ofNat, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h2 h3
  simp only [Memory.read32]
  rw [h0, h1, h2, h3]
  simp only [BitVec.toNat_append, Poly1305Boringssl.leBytesToNum, List.foldr_cons, List.foldr_nil]
  have := b0.isLt; have := b1.isLt; have := b2.isLt; have := b3.isLt
  rw [or8 _ _ b0.isLt, or8 _ _ b1.isLt, or8 _ _ b2.isLt]
  omega

theorem readable_read32_at {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    {i : Nat} (hi : i + 4 ≤ bs.length) :
    (m.read32 (a + BitVec.ofNat 64 i)).toNat = u32At bs i ∧
      m.canRead (a + BitVec.ofNat 64 i) 4 = true :=
  readable32 (readable_take_drop h i 4) (by simp; omega)

section
variable {cpu : V2.Cpu} {ex : String → Option (State → State)} {pl : Placement} {s0 : State}
  {pc : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
  {v : BitVec 5 → BitVec 128} {Q : State → Prop}

/-- `ldp wt1, wt2, [xb, #off]` from readable bytes. -/
theorem r_ldp32R {t1 t2 b : BitVec 5} {off B : BitVec 64} {bs : List (BitVec 8)} {i : Nat}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.ldp .W32 false (.gpr t1) (.gpr t2) (.Offset (.gpr b) off)))
    (hR : Readable m B bs) (ha : r b + off = B + BitVec.ofNat 64 i) (hi : i + 8 ≤ bs.length)
    (hb : b ≠ 31#5 := by decide) (h1 : t1 ≠ 31#5 := by decide) (h2 : t2 ≠ 31#5 := by decide)
    (h : ∀ w1 w2 : BitVec 64, w1.toNat = u32At bs i → w2.toNat = u32At bs (i + 4) →
      Run cpu pl ex (mkS s0 (pc + 4#64) (upd (upd r t1 w1) t2 w2) sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  obtain ⟨e1, r1⟩ := readable_read32_at hR (i := i) (by omega)
  obtain ⟨e2, r2⟩ := readable_read32_at hR (i := i + 4) (by omega)
  rw [← addr_add] at e2 r2
  refine Run.mk hrun hf ?_
  rw [ex_ldp]
  simp only [execLdp, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, Bool.not_true,
    Bool.false_eq_true, if_false, evalAddrMode, mkS_mem, mkS_readGpr, hb, ha, r1, r2, Bool.and_self,
    MemWidth.bytes, Memory.readSized, State.writeReg, mkS_writeGpr, h1, h2, mkS_advancePC,
    show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl]
  exact h _ _ (by rw [toNat_read32_ext, e1]) (by rw [toNat_read32_ext, e2])

/-- `ldp wt1, wt2, [sp, #off]` inside an owned list. -/
theorem r_ldp32spL {t1 t2 : BitVec 5} {off A : BitVec 64} {L : List (BitVec 8)} {F : SepProp}
    {i : Nat}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.ldp .W32 false (.gpr t1) (.gpr t2) (.Offset .sp off)))
    (hal : sp &&& 0b1111#64 = 0#64)
    (hs : m ⊨ (A ↦ₛ L) ∗ F) (ha : sp + off = A + BitVec.ofNat 64 i) (hi : i + 8 ≤ L.length)
    (h1 : t1 ≠ 31#5 := by decide) (h2 : t2 ≠ 31#5 := by decide)
    (h : ∀ w1 w2 : BitVec 64, w1.toNat = u32At L i → w2.toNat = u32At L (i + 4) →
      Run cpu pl ex (mkS s0 (pc + 4#64) (upd (upd r t1 w1) t2 w2) sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  obtain ⟨e1, r1, -⟩ := sat_read32_at hs (i := i) (by omega)
  obtain ⟨e2, r2, -⟩ := sat_read32_at hs (i := i + 4) (by omega)
  rw [← addr_add] at e2 r2
  refine Run.mk hrun hf ?_
  rw [ex_ldp]
  simp only [execLdp, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, mkS_spAligned, hal,
    beq_self_eq_true, Bool.not_true,
    Bool.false_eq_true, if_false, evalAddrMode, mkS_mem, mkS_readSp, ha, r1, r2, Bool.and_self,
    MemWidth.bytes, Memory.readSized, State.writeReg, mkS_writeGpr, h1, h2, mkS_advancePC,
    show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl]
  exact h _ _ (by rw [toNat_read32_ext, e1]) (by rw [toNat_read32_ext, e2])

/-- `ldrb wt, [xn, xk]` from readable bytes. -/
theorem r_ldrbR {t n k : BitVec 5} {B : BitVec 64} {bs : List (BitVec 8)} {i : Nat}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.ldr .W32 .B8 false (.gpr t) (.RegOffset (.gpr n) (.gpr k) .UXTX 0)))
    (hR : Readable m B bs) (ha : r n + r k = B + BitVec.ofNat 64 i) (hi : i < bs.length)
    (ht : t ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide) (hk : k ≠ 31#5 := by decide)
    (h : Run cpu pl ex (mkS s0 (pc + 4#64) (upd r t ((bs[i]'hi).zeroExtend 64)) sp ps m v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  have hc : m.canRead (r n + r k) 1 = true := by
    rw [ha]; exact canRead_of fun j hj => by
      have : j = 0 := by omega
      subst this; simpa using (hR i hi).2
  refine Run.mk hrun hf (Run.congr ?_ h)
  rw [ex_ldrb_reg t n k ht hn hk hc, ha, (hR i hi).1]

/-- `strb wt, [xn, xk]` inside an owned list. -/
theorem r_strbL {t n k : BitVec 5} {A : BitVec 64} {L : List (BitVec 8)} {F : SepProp} {i : Nat}
    (hrun : s0.status = .Running)
    (hf : (prog pl ex).CodeLoaded m → (prog pl ex).fetchMem m pc =
      some (.str .B8 (.gpr t) (.RegOffset (.gpr n) (.gpr k) .UXTX 0)))
    (hs : m ⊨ (A ↦ₛ L) ∗ F) (ha : r n + r k = A + BitVec.ofNat 64 i) (hi : i < L.length)
    (ht : t ≠ 31#5 := by decide) (hn : n ≠ 31#5 := by decide) (hk : k ≠ 31#5 := by decide)
    (h : ∀ m' : Memory, (m' ⊨ (A ↦ₛ L.set i ((r t).truncate 8)) ∗ F) →
      Run cpu pl ex (mkS s0 (pc + 4#64) r sp ps m' v) Q) :
    Run cpu pl ex (mkS s0 pc r sp ps m v) Q := by
  have hc : m.canWrite (r n + r k) 1 = true := by
    rw [ha]; exact canWrite_of fun j hj => by
      have : j = 0 := by omega
      subst this; simpa using (sat_bytes_read hs i hi).2.1
  refine Run.mk hrun hf ?_
  rw [ex_strb_reg t n k ht hn hk hc, ha]
  exact h _ (sat_bytes_write hs i hi _)

end

end AeadNoLeaksK7.Blk
end

section
set_option autoImplicit false

namespace AeadNoLeaksK7.Blk

open Poly1305Boringssl

section
variable (a0 a1 a2 a3 a4 r0 r1 r2 r3 r4 s1 s2 s3 s4 : Nat)

def dd0 : Nat := r0 * a0 + s4 * a1 + s3 * a2 + s2 * a3 + s1 * a4
def dd1 : Nat := r0 * a1 + s4 * a2 + s3 * a3 + s2 * a4 + r1 * a0
def dd2 : Nat := r0 * a2 + s4 * a3 + s3 * a4 + r1 * a1 + r2 * a0
def dd3 : Nat := r0 * a3 + s4 * a4 + r1 * a2 + r2 * a1 + r3 * a0
def dd4 : Nat := r0 * a4 + r1 * a3 + r2 * a2 + r3 * a1 + r4 * a0

def tt1 : Nat := dd1 a0 a1 a2 a3 a4 r0 r1 s2 s3 s4 + dd0 a0 a1 a2 a3 a4 r0 s1 s2 s3 s4 / 2 ^ 26
def tt2 : Nat := dd2 a0 a1 a2 a3 a4 r0 r1 r2 s3 s4 + tt1 a0 a1 a2 a3 a4 r0 r1 s1 s2 s3 s4 / 2 ^ 26
def tt3 : Nat := dd3 a0 a1 a2 a3 a4 r0 r1 r2 r3 s4 + tt2 a0 a1 a2 a3 a4 r0 r1 r2 s1 s2 s3 s4 / 2 ^ 26
def tt4 : Nat := dd4 a0 a1 a2 a3 a4 r0 r1 r2 r3 r4 + tt3 a0 a1 a2 a3 a4 r0 r1 r2 r3 s1 s2 s3 s4 / 2 ^ 26

/-- The new limb 0: `5 * carry + (dd0 mod 2^26)`. -/
def oh0 : Nat := 5 * (tt4 a0 a1 a2 a3 a4 r0 r1 r2 r3 r4 s1 s2 s3 s4 / 2 ^ 26) +
  dd0 a0 a1 a2 a3 a4 r0 s1 s2 s3 s4 % 2 ^ 26

end

/-- `A * R ≡ limbVal (new limbs) (mod 2^130 - 5)` when `s_i = 5 r_i`. -/
theorem mul_mod (a0 a1 a2 a3 a4 r0 r1 r2 r3 r4 : Nat) :
    (oh0 a0 a1 a2 a3 a4 r0 r1 r2 r3 r4 (5 * r1) (5 * r2) (5 * r3) (5 * r4) +
      2 ^ 26 * (tt1 a0 a1 a2 a3 a4 r0 r1 (5 * r1) (5 * r2) (5 * r3) (5 * r4) % 2 ^ 26) +
      2 ^ 52 * (tt2 a0 a1 a2 a3 a4 r0 r1 r2 (5 * r1) (5 * r2) (5 * r3) (5 * r4) % 2 ^ 26) +
      2 ^ 78 * (tt3 a0 a1 a2 a3 a4 r0 r1 r2 r3 (5 * r1) (5 * r2) (5 * r3) (5 * r4) % 2 ^ 26) +
      2 ^ 104 * (tt4 a0 a1 a2 a3 a4 r0 r1 r2 r3 r4 (5 * r1) (5 * r2) (5 * r3) (5 * r4) % 2 ^ 26)) %
        p1305 =
    ((a0 + 2 ^ 26 * a1 + 2 ^ 52 * a2 + 2 ^ 78 * a3 + 2 ^ 104 * a4) *
      (r0 + 2 ^ 26 * r1 + 2 ^ 52 * r2 + 2 ^ 78 * r3 + 2 ^ 104 * r4)) % p1305 := by
  -- the carry chain: new limbs + 2^130 c = D + 5 c
  generalize hD0 : dd0 a0 a1 a2 a3 a4 r0 (5 * r1) (5 * r2) (5 * r3) (5 * r4) = D0
  generalize hD1 : dd1 a0 a1 a2 a3 a4 r0 r1 (5 * r2) (5 * r3) (5 * r4) = D1
  generalize hD2 : dd2 a0 a1 a2 a3 a4 r0 r1 r2 (5 * r3) (5 * r4) = D2
  generalize hD3 : dd3 a0 a1 a2 a3 a4 r0 r1 r2 r3 (5 * r4) = D3
  generalize hD4 : dd4 a0 a1 a2 a3 a4 r0 r1 r2 r3 r4 = D4
  have hc : oh0 a0 a1 a2 a3 a4 r0 r1 r2 r3 r4 (5 * r1) (5 * r2) (5 * r3) (5 * r4) +
      2 ^ 26 * (tt1 a0 a1 a2 a3 a4 r0 r1 (5 * r1) (5 * r2) (5 * r3) (5 * r4) % 2 ^ 26) +
      2 ^ 52 * (tt2 a0 a1 a2 a3 a4 r0 r1 r2 (5 * r1) (5 * r2) (5 * r3) (5 * r4) % 2 ^ 26) +
      2 ^ 78 * (tt3 a0 a1 a2 a3 a4 r0 r1 r2 r3 (5 * r1) (5 * r2) (5 * r3) (5 * r4) % 2 ^ 26) +
      2 ^ 104 * (tt4 a0 a1 a2 a3 a4 r0 r1 r2 r3 r4 (5 * r1) (5 * r2) (5 * r3) (5 * r4) % 2 ^ 26) +
      p1305 * (tt4 a0 a1 a2 a3 a4 r0 r1 r2 r3 r4 (5 * r1) (5 * r2) (5 * r3) (5 * r4) / 2 ^ 26) =
      D0 + 2 ^ 26 * D1 + 2 ^ 52 * D2 + 2 ^ 78 * D3 + 2 ^ 104 * D4 := by
    simp only [oh0, tt4, tt3, tt2, tt1, hD0, hD1, hD2, hD3, hD4, p1305]
    omega
  -- the product: A * R = D + p * E
  have hp : (a0 + 2 ^ 26 * a1 + 2 ^ 52 * a2 + 2 ^ 78 * a3 + 2 ^ 104 * a4) *
      (r0 + 2 ^ 26 * r1 + 2 ^ 52 * r2 + 2 ^ 78 * r3 + 2 ^ 104 * r4) =
      D0 + 2 ^ 26 * D1 + 2 ^ 52 * D2 + 2 ^ 78 * D3 + 2 ^ 104 * D4 +
      p1305 * (a1 * r4 + a2 * r3 + a3 * r2 + a4 * r1 + 2 ^ 26 * (a2 * r4 + a3 * r3 + a4 * r2) +
        2 ^ 52 * (a3 * r4 + a4 * r3) + 2 ^ 78 * (a4 * r4)) := by
    subst hD0 hD1 hD2 hD3 hD4
    simp only [dd0, dd1, dd2, dd3, dd4, p1305]
    have : (2 : Nat) ^ 130 = (2 ^ 130 - 5) + 5 := by norm_num
    rw [show (2 : Nat) ^ 130 - 5 = 1361129467683753853853498429727072845819 by norm_num]
    ring
  have key : ∀ L c E : Nat, (L + p1305 * c + p1305 * E) % p1305 = L % p1305 := by
    intro L c E; rw [Nat.add_assoc, ← Nat.mul_add, Nat.add_mul_mod_self_left]
  rw [hp, ← hc, key]

/-- The bounds that keep every machine operation exact and preserve `StateOk`. -/
theorem mul_bounds (a0 a1 a2 a3 a4 r0 r1 r2 r3 r4 : Nat)
    (ha0 : a0 < 2 ^ 31 + 2 ^ 29 + 2 ^ 27 + 2 ^ 26) (ha1 : a1 < 2 ^ 27) (ha2 : a2 < 2 ^ 27)
    (ha3 : a3 < 2 ^ 27) (ha4 : a4 < 2 ^ 26 + 2 ^ 25)
    (hr0 : r0 ≤ 0x3ffffff) (hr1 : r1 ≤ 0x3ffff03) (hr2 : r2 ≤ 0x3ffc0ff) (hr3 : r3 ≤ 0x3f03fff)
    (hr4 : r4 ≤ 0x00fffff) :
    dd0 a0 a1 a2 a3 a4 r0 (5 * r1) (5 * r2) (5 * r3) (5 * r4) < 2 ^ 64 ∧
    tt1 a0 a1 a2 a3 a4 r0 r1 (5 * r1) (5 * r2) (5 * r3) (5 * r4) < 2 ^ 58 ∧
    tt2 a0 a1 a2 a3 a4 r0 r1 r2 (5 * r1) (5 * r2) (5 * r3) (5 * r4) < 2 ^ 58 ∧
    tt3 a0 a1 a2 a3 a4 r0 r1 r2 r3 (5 * r1) (5 * r2) (5 * r3) (5 * r4) < 2 ^ 58 ∧
    tt4 a0 a1 a2 a3 a4 r0 r1 r2 r3 r4 (5 * r1) (5 * r2) (5 * r3) (5 * r4) < 2 ^ 58 ∧
    oh0 a0 a1 a2 a3 a4 r0 r1 r2 r3 r4 (5 * r1) (5 * r2) (5 * r3) (5 * r4) < 2 ^ 31 + 2 ^ 29 + 2 ^ 27 := by
  have m := fun {x y X Y : Nat} (hx : x ≤ X) (hy : y ≤ Y) => Nat.mul_le_mul hx hy
  have A0 : a0 ≤ 2818572288 + 67108863 := by omega
  have A1 : a1 ≤ 134217727 := by omega
  have A2 : a2 ≤ 134217727 := by omega
  have A3 : a3 ≤ 134217727 := by omega
  have A4 : a4 ≤ 100663295 := by omega
  have S1 : 5 * r1 ≤ 5 * 0x3ffff03 := by omega
  have S2 : 5 * r2 ≤ 5 * 0x3ffc0ff := by omega
  have S3 : 5 * r3 ≤ 5 * 0x3f03fff := by omega
  have S4 : 5 * r4 ≤ 5 * 0x00fffff := by omega
  have := m hr0 A0; have := m hr0 A1; have := m hr0 A2; have := m hr0 A3; have := m hr0 A4
  have := m hr1 A0; have := m hr1 A1; have := m hr1 A2; have := m hr1 A3
  have := m hr2 A0; have := m hr2 A1; have := m hr2 A2
  have := m hr3 A0; have := m hr3 A1; have := m hr4 A0
  have := m S4 A1; have := m S4 A2; have := m S4 A3; have := m S4 A4
  have := m S3 A2; have := m S3 A3; have := m S3 A4
  have := m S2 A3; have := m S2 A4; have := m S1 A4
  simp only [oh0, tt4, tt3, tt2, tt1, dd0, dd1, dd2, dd3, dd4]
  omega


/-! ## Block limbs -/

/-- The 26-bit limbs of a 16-byte block with 32-bit little-endian words `w0..w3`. -/
def lb0 (w0 : Nat) : Nat := w0 % 2 ^ 26
def lb1 (w0 w1 : Nat) : Nat := (w0 + 2 ^ 32 * w1) / 2 ^ 26 % 2 ^ 26
def lb2 (w1 w2 : Nat) : Nat := (w1 + 2 ^ 32 * w2) / 2 ^ 20 % 2 ^ 26
def lb3 (w2 w3 : Nat) : Nat := (w2 + 2 ^ 32 * w3) / 2 ^ 14 % 2 ^ 26

theorem limbs_val (w0 w1 w2 w3 : Nat) (h0 : w0 < 2 ^ 32) (h1 : w1 < 2 ^ 32) (h2 : w2 < 2 ^ 32)
    (h3 : w3 < 2 ^ 32) :
    lb0 w0 + 2 ^ 26 * lb1 w0 w1 + 2 ^ 52 * lb2 w1 w2 + 2 ^ 78 * lb3 w2 w3 + 2 ^ 104 * (w3 / 2 ^ 8) =
      w0 + 2 ^ 32 * w1 + 2 ^ 64 * w2 + 2 ^ 96 * w3 := by
  simp only [lb0, lb1, lb2, lb3]; omega

/-! ## Bytes -/

theorem leBytesToNum_append (A B : List (BitVec 8)) :
    leBytesToNum (A ++ B) = leBytesToNum A + 256 ^ A.length * leBytesToNum B := by
  induction A with
  | nil => simp [leBytesToNum]
  | cons x A ih =>
    simp only [leBytesToNum, List.cons_append, List.foldr_cons, List.length_cons] at ih ⊢
    rw [ih, Nat.pow_succ]; ring

theorem leBytesToNum_replicate_zero (k : Nat) : leBytesToNum (List.replicate k 0#8) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [List.replicate_succ, leBytesToNum, List.foldr_cons] at ih ⊢; rw [ih]; rfl

theorem leBytesToNum_append_one (bs : List (BitVec 8)) :
    leBytesToNum (bs ++ [1#8]) = leBytesToNum bs + 256 ^ bs.length := by
  rw [leBytesToNum_append]; simp [leBytesToNum]

theorem u32At_lt (L : List (BitVec 8)) (k : Nat) : u32At L k < 2 ^ 32 := by
  unfold u32At
  generalize (L.drop k) = X
  have : ∀ Y : List (BitVec 8), leBytesToNum Y < 256 ^ Y.length := by
    intro Y; induction Y with
    | nil => simp [leBytesToNum]
    | cons y Y ih =>
      simp only [leBytesToNum, List.foldr_cons, List.length_cons] at ih ⊢
      have := y.isLt
      rw [Nat.pow_succ]; nlinarith
  have h := this (X.take 4)
  have hl : (X.take 4).length ≤ 4 := by simp
  calc leBytesToNum (X.take 4) < 256 ^ (X.take 4).length := h
    _ ≤ 256 ^ 4 := Nat.pow_le_pow_right (by decide) hl
    _ = 2 ^ 32 := by norm_num

theorem le16 (X : List (BitVec 8)) (h : 16 ≤ X.length) :
    leBytesToNum (X.take 16) = u32At X 0 + 2 ^ 32 * u32At X 4 + 2 ^ 64 * u32At X 8 + 2 ^ 96 * u32At X 12 := by
  match X, h with
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 :: rest, _ =>
    simp only [u32At, leBytesToNum, List.take, List.drop, List.foldr]
    ring

/-! ## RFC 8439's loop -/

theorem accumulate_nil (R a : Nat) : accumulate R a [] = a := rfl

theorem accumulate_short (R a : Nat) (L : List (BitVec 8)) (h0 : 0 < L.length) (h : L.length ≤ 16) :
    accumulate R a L = R * (a + leBytesToNum (L ++ [1#8])) % p1305 := by
  have : (L.length + 15) / 16 = 1 := by omega
  simp [accumulate, this, List.take_of_length_le h]

theorem accumulate_long (R a : Nat) (L : List (BitVec 8)) (h : 16 ≤ L.length) :
    accumulate R a L = accumulate R (R * (a + leBytesToNum (L.take 16 ++ [1#8])) % p1305) (L.drop 16) := by
  have e : (L.length + 15) / 16 = ((L.drop 16).length + 15) / 16 + 1 := by simp; omega
  unfold accumulate
  rw [e, List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
  simp only [Nat.mul_zero, List.drop_zero]
  congr 1
  funext x y
  rw [List.drop_drop]
  rw [show 16 * y.succ = 16 + 16 * y by omega]

theorem accumulate_append (R : Nat) : ∀ (n : Nat) (a : Nat) (m1 m2 : List (BitVec 8)),
    m1.length = 16 * n →
    accumulate R a (m1 ++ m2) = accumulate R (accumulate R a m1) m2
  | 0, a, m1, m2, h => by
    rw [List.length_eq_zero_iff.mp (show m1.length = 0 by omega)]; rfl
  | n + 1, a, m1, m2, h => by
    rw [accumulate_long R a (m1 ++ m2) (by simp; omega),
      accumulate_long R a m1 (by omega),
      List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega)]
    exact accumulate_append R n _ (m1.drop 16) m2 (by simp; omega)

end AeadNoLeaksK7.Blk
end

section
set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK7.Blk

open Arm64 Arm64.Obj AeadNoLeaksFw ChachaPolyBoringssl Poly1305Boringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl

/-- The key half of `StateOk`: the `r` limbs bounded as `CRYPTO_poly1305_init` leaves them and
`s_i = 5 r_i`. -/
def KeyOk (L : List (BitVec 8)) : Prop :=
  rLimb L 0 ≤ 0x3ffffff ∧ rLimb L 1 ≤ 0x3ffff03 ∧ rLimb L 2 ≤ 0x3ffc0ff ∧
  rLimb L 3 ≤ 0x3f03fff ∧ rLimb L 4 ≤ 0x00fffff ∧
  sLimb L 1 = 5 * rLimb L 1 ∧ sLimb L 2 = 5 * rLimb L 2 ∧ sLimb L 3 = 5 * rLimb L 3 ∧
  sLimb L 4 = 5 * rLimb L 4

theorem keyOk_of_stateOk {L : List (BitVec 8)} (h : StateOk L) : KeyOk L :=
  ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1 1 le_rfl (by decide),
    h.2.2.2.2.2.2.1 2 (by decide) (by decide), h.2.2.2.2.2.2.1 3 (by decide) (by decide),
    h.2.2.2.2.2.2.1 4 (by decide) le_rfl⟩

theorem u32At_take36 {L L' : List (BitVec 8)} (h : L'.take 36 = L.take 36) {j : Nat}
    (hj : j + 4 ≤ 36) : u32At L' j = u32At L j := by
  have e : ∀ X : List (BitVec 8), (X.drop j).take 4 = ((X.take 36).drop j).take 4 := by
    intro X; rw [List.drop_take, List.take_take]; congr 1; omega
  unfold u32At; rw [e L', e L, h]

theorem rLimb_take36 {L L' : List (BitVec 8)} (h : L'.take 36 = L.take 36) (i : Nat) (hi : i ≤ 4) :
    rLimb L' i = rLimb L i := u32At_take36 h (by omega)

theorem sLimb_take36 {L L' : List (BitVec 8)} (h : L'.take 36 = L.take 36) (i : Nat) (hi : i ≤ 4) :
    sLimb L' i = sLimb L i := u32At_take36 h (by omega)

theorem limbVal_rLimb_take36 {L L' : List (BitVec 8)} (h : L'.take 36 = L.take 36) :
    limbVal (rLimb L') = limbVal (rLimb L) := by
  simp only [limbVal, rLimb_take36 h 0 (by omega), rLimb_take36 h 1 (by omega),
    rLimb_take36 h 2 (by omega), rLimb_take36 h 3 (by omega), rLimb_take36 h 4 (by omega)]

theorem KeyOk.of_take {L L' : List (BitVec 8)} (h : L'.take 36 = L.take 36) (hk : KeyOk L) :
    KeyOk L' := by
  simp only [KeyOk, rLimb_take36 h 0 (by omega), rLimb_take36 h 1 (by omega),
    rLimb_take36 h 2 (by omega), rLimb_take36 h 3 (by omega), rLimb_take36 h 4 (by omega),
    sLimb_take36 h 1 (by omega), sLimb_take36 h 2 (by omega), sLimb_take36 h 3 (by omega),
    sLimb_take36 h 4 (by omega)]
  exact hk

/-- The state bytes `L` with the accumulator limbs (offsets 36..55) replaced by the low 32 bits
of `x0..x4`. -/
def hset (L : List (BitVec 8)) (x0 x1 x2 x3 x4 : BitVec 64) : List (BitVec 8) :=
  L.take 36 ++ unpack32 (x0.setWidth 32) ++ unpack32 (x1.setWidth 32) ++ unpack32 (x2.setWidth 32) ++
    unpack32 (x3.setWidth 32) ++ unpack32 (x4.setWidth 32)

theorem hset_length {L : List (BitVec 8)} (hL : 36 ≤ L.length) (x0 x1 x2 x3 x4 : BitVec 64) :
    (hset L x0 x1 x2 x3 x4).length = 56 := by
  simp [hset]; omega

theorem hset_take36 {L : List (BitVec 8)} (hL : 36 ≤ L.length) (x0 x1 x2 x3 x4 : BitVec 64) :
    (hset L x0 x1 x2 x3 x4).take 36 = L.take 36 := by
  simp only [hset, List.append_assoc]
  rw [List.take_append_of_le_length (by simp; omega), List.take_take]
  simp

theorem u32At_mid (P K R : List (BitVec 8)) (hK : K.length = 4) :
    u32At (P ++ K ++ R) P.length = leBytesToNum K := by
  unfold u32At
  rw [List.append_assoc, List.drop_append_of_le_length (by omega), List.drop_length, List.nil_append,
    List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

theorem toNat_sw32 (x : BitVec 64) : (x.setWidth 32).toNat = x.toNat % 2 ^ 32 := by
  simp [BitVec.toNat_setWidth]

theorem hLimb_hset {L : List (BitVec 8)} (hL : 36 ≤ L.length) (x0 x1 x2 x3 x4 : BitVec 64) :
    hLimb (hset L x0 x1 x2 x3 x4) 0 = x0.toNat % 2 ^ 32 ∧
    hLimb (hset L x0 x1 x2 x3 x4) 1 = x1.toNat % 2 ^ 32 ∧
    hLimb (hset L x0 x1 x2 x3 x4) 2 = x2.toNat % 2 ^ 32 ∧
    hLimb (hset L x0 x1 x2 x3 x4) 3 = x3.toNat % 2 ^ 32 ∧
    hLimb (hset L x0 x1 x2 x3 x4) 4 = x4.toNat % 2 ^ 32 := by
  have l36 : (L.take 36).length = 36 := by simp; omega
  simp only [hLimb, hset]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := u32At_mid (L.take 36) (unpack32 (x0.setWidth 32))
      (unpack32 (x1.setWidth 32) ++ unpack32 (x2.setWidth 32) ++ unpack32 (x3.setWidth 32) ++
        unpack32 (x4.setWidth 32)) (by simp)
    simp only [List.append_assoc, l36] at this ⊢
    rw [this, leBytesToNum_unpack32, toNat_sw32]
  · have := u32At_mid (L.take 36 ++ unpack32 (x0.setWidth 32)) (unpack32 (x1.setWidth 32))
      (unpack32 (x2.setWidth 32) ++ unpack32 (x3.setWidth 32) ++ unpack32 (x4.setWidth 32)) (by simp)
    simp only [List.append_assoc, List.length_append, l36, unpack32_length] at this ⊢
    rw [this, leBytesToNum_unpack32, toNat_sw32]
  · have := u32At_mid (L.take 36 ++ unpack32 (x0.setWidth 32) ++ unpack32 (x1.setWidth 32))
      (unpack32 (x2.setWidth 32)) (unpack32 (x3.setWidth 32) ++ unpack32 (x4.setWidth 32)) (by simp)
    simp only [List.append_assoc, List.length_append, l36, unpack32_length] at this ⊢
    rw [this, leBytesToNum_unpack32, toNat_sw32]
  · have := u32At_mid (L.take 36 ++ unpack32 (x0.setWidth 32) ++ unpack32 (x1.setWidth 32) ++
      unpack32 (x2.setWidth 32)) (unpack32 (x3.setWidth 32)) (unpack32 (x4.setWidth 32)) (by simp)
    simp only [List.append_assoc, List.length_append, l36, unpack32_length] at this ⊢
    rw [this, leBytesToNum_unpack32, toNat_sw32]
  · have := u32At_mid (L.take 36 ++ unpack32 (x0.setWidth 32) ++ unpack32 (x1.setWidth 32) ++
      unpack32 (x2.setWidth 32) ++ unpack32 (x3.setWidth 32)) (unpack32 (x4.setWidth 32)) [] (by simp)
    simp only [List.append_assoc, List.length_append, l36, unpack32_length, List.append_nil] at this ⊢
    rw [this, leBytesToNum_unpack32, toNat_sw32]

/-- The stores of the multiply segment (at 44, 52, 36). -/
theorem chain_mul (L K0 K1 K2 K3 K4 : List (BitVec 8)) (hL : L.length = 56) (h2 : K2.length = 4)
    (h3 : K3.length = 4) (h4 : K4.length = 4) :
    (((L.take 44 ++ K2 ++ K3 ++ L.drop (44 + 8)).take 52 ++ K4 ++
      (L.take 44 ++ K2 ++ K3 ++ L.drop (44 + 8)).drop (52 + 4)).take 36 ++ K0 ++ K1 ++
     ((L.take 44 ++ K2 ++ K3 ++ L.drop (44 + 8)).take 52 ++ K4 ++
      (L.take 44 ++ K2 ++ K3 ++ L.drop (44 + 8)).drop (52 + 4)).drop (36 + 8)) =
    L.take 36 ++ K0 ++ K1 ++ K2 ++ K3 ++ K4 := by
  simp [List.take_append, List.drop_append, hL, h2, h3, h4, List.take_take, List.drop_take]
  rw [List.drop_of_length_le (by omega), List.drop_of_length_le (l := K3) (by omega),
    List.drop_of_length_le (l := L) (by omega), List.take_of_length_le (l := K2) (by omega)]
  simp

/-- The stores of the full-block segment (at 36, 44, 52). -/
theorem chain_add (L K0 K1 K2 K3 K4 : List (BitVec 8)) (hL : L.length = 56) (h0 : K0.length = 4)
    (h1 : K1.length = 4) (h2 : K2.length = 4) (h3 : K3.length = 4) (h4 : K4.length = 4) :
    ((L.take 36 ++ K0 ++ K1 ++ L.drop (36 + 8)).take 44 ++ K2 ++ K3 ++
      (L.take 36 ++ K0 ++ K1 ++ L.drop (36 + 8)).drop (44 + 8)).take 52 ++ K4 ++
     ((L.take 36 ++ K0 ++ K1 ++ L.drop (36 + 8)).take 44 ++ K2 ++ K3 ++
      (L.take 36 ++ K0 ++ K1 ++ L.drop (36 + 8)).drop (44 + 8)).drop (52 + 4) =
    L.take 36 ++ K0 ++ K1 ++ K2 ++ K3 ++ K4 := by
  obtain ⟨a0, a1, a2, a3, rfl⟩ := list4 h0
  obtain ⟨b0, b1, b2, b3, rfl⟩ := list4 h1
  obtain ⟨c0, c1, c2, c3, rfl⟩ := list4 h2
  obtain ⟨d0, d1, d2, d3, rfl⟩ := list4 h3
  obtain ⟨e0, e1, e2, e3, rfl⟩ := list4 h4
  simp [List.take_append, List.drop_append, hL, List.take_take, List.drop_take]

/-- What the multiply segment computes from the unreduced limbs `a0..a4` and the key in `L`:
M1's new limbs `oh0`, `tt1..tt4 mod 2^26`. -/
def MulOut (L : List (BitVec 8)) (a0 a1 a2 a3 a4 x0 x1 x2 x3 x4 : Nat) : Prop :=
  x0 = oh0 a0 a1 a2 a3 a4 (rLimb L 0) (rLimb L 1) (rLimb L 2) (rLimb L 3) (rLimb L 4)
    (sLimb L 1) (sLimb L 2) (sLimb L 3) (sLimb L 4) ∧
  x1 = tt1 a0 a1 a2 a3 a4 (rLimb L 0) (rLimb L 1) (sLimb L 1) (sLimb L 2) (sLimb L 3)
    (sLimb L 4) % 2 ^ 26 ∧
  x2 = tt2 a0 a1 a2 a3 a4 (rLimb L 0) (rLimb L 1) (rLimb L 2) (sLimb L 1) (sLimb L 2) (sLimb L 3)
    (sLimb L 4) % 2 ^ 26 ∧
  x3 = tt3 a0 a1 a2 a3 a4 (rLimb L 0) (rLimb L 1) (rLimb L 2) (rLimb L 3) (sLimb L 1) (sLimb L 2)
    (sLimb L 3) (sLimb L 4) % 2 ^ 26 ∧
  x4 = tt4 a0 a1 a2 a3 a4 (rLimb L 0) (rLimb L 1) (rLimb L 2) (rLimb L 3) (rLimb L 4) (sLimb L 1)
    (sLimb L 2) (sLimb L 3) (sLimb L 4) % 2 ^ 26

/-- The new limbs are bounded as `StateOk` requires and represent `A * R mod p`. -/
theorem mulOut_spec {L : List (BitVec 8)} (hk : KeyOk L) {a0 a1 a2 a3 a4 x0 x1 x2 x3 x4 : Nat}
    (ha0 : a0 < 2 ^ 31 + 2 ^ 29 + 2 ^ 27 + 2 ^ 26) (ha1 : a1 < 2 ^ 27) (ha2 : a2 < 2 ^ 27)
    (ha3 : a3 < 2 ^ 27) (ha4 : a4 < 2 ^ 26 + 2 ^ 25)
    (h : MulOut L a0 a1 a2 a3 a4 x0 x1 x2 x3 x4) :
    x0 < 2 ^ 31 + 2 ^ 29 + 2 ^ 27 ∧ x1 < 2 ^ 26 ∧ x2 < 2 ^ 26 ∧ x3 < 2 ^ 26 ∧ x4 < 2 ^ 26 ∧
    (x0 + 2 ^ 26 * x1 + 2 ^ 52 * x2 + 2 ^ 78 * x3 + 2 ^ 104 * x4) % p1305 =
      ((a0 + 2 ^ 26 * a1 + 2 ^ 52 * a2 + 2 ^ 78 * a3 + 2 ^ 104 * a4) * limbVal (rLimb L)) % p1305 := by
  obtain ⟨k0, k1, k2, k3, k4, s1, s2, s3, s4⟩ := hk
  obtain ⟨e0, e1, e2, e3, e4⟩ := h
  rw [s1, s2, s3, s4] at e0 e1 e2 e3 e4
  have hb := mul_bounds a0 a1 a2 a3 a4 _ _ _ _ _ ha0 ha1 ha2 ha3 ha4 k0 k1 k2 k3 k4
  refine ⟨e0 ▸ hb.2.2.2.2.2, e1 ▸ Nat.mod_lt _ (by decide), e2 ▸ Nat.mod_lt _ (by decide),
    e3 ▸ Nat.mod_lt _ (by decide), e4 ▸ Nat.mod_lt _ (by decide), ?_⟩
  rw [e0, e1, e2, e3, e4, mul_mod]
  rfl

end AeadNoLeaksK7.Blk
end

section
set_option autoImplicit false

namespace AeadNoLeaksK7.Blk

set_option maxHeartbeats 4000000 in
theorem mul_math (a0 a1 a2 a3 a4 R0 R1 R2 R3 R4 S1 S2 S3 S4 : Nat)
    (v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25
      v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v40 : Nat)
    (ha0 : a0 < 2 ^ 31 + 2 ^ 29 + 2 ^ 27 + 2 ^ 26) (ha1 : a1 < 2 ^ 27) (ha2 : a2 < 2 ^ 27)
    (ha3 : a3 < 2 ^ 27) (ha4 : a4 < 2 ^ 26 + 2 ^ 25)
    (k0 : R0 ≤ 0x3ffffff) (k1 : R1 ≤ 0x3ffff03) (k2 : R2 ≤ 0x3ffc0ff) (k3 : R3 ≤ 0x3f03fff)
    (k4 : R4 ≤ 0x00fffff)
    (s1 : S1 = 5 * R1) (s2 : S2 = 5 * R2) (s3 : S3 = 5 * R3) (s4 : S4 = 5 * R4)
    (h1 : v1 = R0 * a0)
    (h2 : v2 = R0 * a1)
    (h3 : v3 = (v1 + S4 * a1) % 2 ^ 64)
    (h4 : v4 = (v2 + S4 * a2) % 2 ^ 64)
    (h5 : v5 = (v3 + S3 * a2) % 2 ^ 64)
    (h6 : v6 = (v4 + S3 * a3) % 2 ^ 64)
    (h7 : v7 = (v5 + S2 * a3) % 2 ^ 64)
    (h8 : v8 = (v6 + S2 * a4) % 2 ^ 64)
    (h9 : v9 = R0 * a2)
    (h10 : v10 = (v7 + S1 * a4) % 2 ^ 64)
    (h11 : v11 = (v8 + R1 * a0) % 2 ^ 64)
    (h12 : v12 = (v9 + S4 * a3) % 2 ^ 64)
    (h13 : v13 = (v12 + S3 * a4) % 2 ^ 64)
    (h14 : v14 = (v11 + v10 / 2 ^ 26) % 2 ^ 64)
    (h15 : v15 = (v13 + R1 * a1) % 2 ^ 64)
    (h16 : v16 = v10 % 2 ^ 26)
    (h17 : v17 = R0 * a3)
    (h18 : v18 = (v15 + R2 * a0) % 2 ^ 64)
    (h19 : v19 = v14 / 2 ^ 26)
    (h20 : v20 = R0 * a4)
    (h21 : v21 = (v17 + S4 * a4) % 2 ^ 64)
    (h22 : v22 = (v18 + v19 % 2 ^ 32) % 2 ^ 64)
    (h23 : v23 = (v21 + R1 * a2) % 2 ^ 64)
    (h24 : v24 = (v23 + R2 * a1) % 2 ^ 64)
    (h25 : v25 = v22 / 2 ^ 26)
    (h26 : v26 = (v24 + R3 * a0) % 2 ^ 64)
    (h27 : v27 = (v20 + R1 * a3) % 2 ^ 64)
    (h28 : v28 = (v27 + R2 * a2) % 2 ^ 64)
    (h29 : v29 = (v26 + v25 % 2 ^ 32) % 2 ^ 64)
    (h30 : v30 = (v28 + R3 * a1) % 2 ^ 64)
    (h31 : v31 = v22 % 2 ^ 26)
    (h32 : v32 = (v30 + R4 * a0) % 2 ^ 64)
    (h33 : v33 = v29 / 2 ^ 26)
    (h34 : v34 = v29 % 2 ^ 26)
    (h35 : v35 = (v32 + v33 % 2 ^ 32) % 2 ^ 64)
    (h36 : v36 = v35 / 2 ^ 26)
    (h37 : v37 = v35 % 2 ^ 26)
    (h38 : v38 = (v36 % 2 ^ 32 + v36 % 2 ^ 32 * 2 ^ 2) % 2 ^ 32)
    (h39 : v39 = v14 % 2 ^ 26)
    (h40 : v40 = (v38 % 2 ^ 32 + v16 % 2 ^ 32 * 2 ^ 0) % 2 ^ 32) :
    v40 = oh0 a0 a1 a2 a3 a4 R0 R1 R2 R3 R4 S1 S2 S3 S4 ∧
    v39 = tt1 a0 a1 a2 a3 a4 R0 R1 S1 S2 S3 S4 % 2 ^ 26 ∧
    v31 = tt2 a0 a1 a2 a3 a4 R0 R1 R2 S1 S2 S3 S4 % 2 ^ 26 ∧
    v34 = tt3 a0 a1 a2 a3 a4 R0 R1 R2 R3 S1 S2 S3 S4 % 2 ^ 26 ∧
    v37 = tt4 a0 a1 a2 a3 a4 R0 R1 R2 R3 R4 S1 S2 S3 S4 % 2 ^ 26 := by
  have A0 : a0 ≤ 2818572288 + 67108863 := by omega
  have A1 : a1 ≤ 134217727 := by omega
  have A2 : a2 ≤ 134217727 := by omega
  have A3 : a3 ≤ 134217727 := by omega
  have A4 : a4 ≤ 100663295 := by omega
  have S1' : S1 ≤ 5 * 0x3ffff03 := by omega
  have S2' : S2 ≤ 5 * 0x3ffc0ff := by omega
  have S3' : S3 ≤ 5 * 0x3f03fff := by omega
  have S4' : S4 ≤ 5 * 0x00fffff := by omega
  have := Nat.mul_le_mul k0 A0; have := Nat.mul_le_mul k0 A1; have := Nat.mul_le_mul k0 A2
  have := Nat.mul_le_mul k0 A3; have := Nat.mul_le_mul k0 A4
  have := Nat.mul_le_mul k1 A0; have := Nat.mul_le_mul k1 A1; have := Nat.mul_le_mul k1 A2
  have := Nat.mul_le_mul k1 A3
  have := Nat.mul_le_mul k2 A0; have := Nat.mul_le_mul k2 A1; have := Nat.mul_le_mul k2 A2
  have := Nat.mul_le_mul k3 A0; have := Nat.mul_le_mul k3 A1; have := Nat.mul_le_mul k4 A0
  have := Nat.mul_le_mul S4' A1; have := Nat.mul_le_mul S4' A2; have := Nat.mul_le_mul S4' A3
  have := Nat.mul_le_mul S4' A4
  have := Nat.mul_le_mul S3' A2; have := Nat.mul_le_mul S3' A3; have := Nat.mul_le_mul S3' A4
  have := Nat.mul_le_mul S2' A3; have := Nat.mul_le_mul S2' A4; have := Nat.mul_le_mul S1' A4
  have q3 : v3 = v1 + S4 * a1 := by rw [h3]; exact Nat.mod_eq_of_lt (by omega)
  have q4 : v4 = v2 + S4 * a2 := by rw [h4]; exact Nat.mod_eq_of_lt (by omega)
  have q5 : v5 = v3 + S3 * a2 := by rw [h5]; exact Nat.mod_eq_of_lt (by omega)
  have q6 : v6 = v4 + S3 * a3 := by rw [h6]; exact Nat.mod_eq_of_lt (by omega)
  have q7 : v7 = v5 + S2 * a3 := by rw [h7]; exact Nat.mod_eq_of_lt (by omega)
  have q8 : v8 = v6 + S2 * a4 := by rw [h8]; exact Nat.mod_eq_of_lt (by omega)
  have q10 : v10 = v7 + S1 * a4 := by rw [h10]; exact Nat.mod_eq_of_lt (by omega)
  have q11 : v11 = v8 + R1 * a0 := by rw [h11]; exact Nat.mod_eq_of_lt (by omega)
  have q12 : v12 = v9 + S4 * a3 := by rw [h12]; exact Nat.mod_eq_of_lt (by omega)
  have q13 : v13 = v12 + S3 * a4 := by rw [h13]; exact Nat.mod_eq_of_lt (by omega)
  have q14 : v14 = v11 + v10 / 2 ^ 26 := by
    rw [h14]; exact Nat.mod_eq_of_lt (by have := Nat.div_le_self v10 (2 ^ 26); omega)
  have q15 : v15 = v13 + R1 * a1 := by rw [h15]; exact Nat.mod_eq_of_lt (by omega)
  have q18 : v18 = v15 + R2 * a0 := by rw [h18]; exact Nat.mod_eq_of_lt (by omega)
  have b14 : v14 < 2 ^ 58 := by omega
  have b19 : v19 < 2 ^ 32 := by omega
  have b18 : v18 < 2 ^ 58 := by omega
  have q22 : v22 = v18 + v19 := by rw [h22, Nat.mod_eq_of_lt b19]; exact Nat.mod_eq_of_lt (by omega)
  have q21 : v21 = v17 + S4 * a4 := by rw [h21]; exact Nat.mod_eq_of_lt (by omega)
  have q23 : v23 = v21 + R1 * a2 := by rw [h23]; exact Nat.mod_eq_of_lt (by omega)
  have q24 : v24 = v23 + R2 * a1 := by rw [h24]; exact Nat.mod_eq_of_lt (by omega)
  have q26 : v26 = v24 + R3 * a0 := by rw [h26]; exact Nat.mod_eq_of_lt (by omega)
  have b22 : v22 < 2 ^ 58 := by omega
  have b25 : v25 < 2 ^ 32 := by omega
  have b26 : v26 < 2 ^ 58 := by omega
  have q27 : v27 = v20 + R1 * a3 := by rw [h27]; exact Nat.mod_eq_of_lt (by omega)
  have q28 : v28 = v27 + R2 * a2 := by rw [h28]; exact Nat.mod_eq_of_lt (by omega)
  have q30 : v30 = v28 + R3 * a1 := by rw [h30]; exact Nat.mod_eq_of_lt (by omega)
  have q32 : v32 = v30 + R4 * a0 := by rw [h32]; exact Nat.mod_eq_of_lt (by omega)
  have b32 : v32 < 2 ^ 58 := by omega
  have q25 : v25 = v22 / 2 ^ 26 := h25
  have q29 : v29 = v26 + v25 := by rw [h29, Nat.mod_eq_of_lt b25]; exact Nat.mod_eq_of_lt (by omega)
  have b29 : v29 < 2 ^ 58 := by omega
  have b33 : v33 < 2 ^ 32 := by omega
  have q35 : v35 = v32 + v33 := by rw [h35, Nat.mod_eq_of_lt b33]; exact Nat.mod_eq_of_lt (by omega)
  have b35 : v35 < 36662116890968066 := by omega
  have b36 : v36 < 858993459 := by omega
  have q38 : v38 = v36 + 4 * v36 := by
    rw [h38, Nat.mod_eq_of_lt (show v36 < 2 ^ 32 by omega)]; omega
  have q40 : v40 = v38 + v16 := by
    rw [h40, Nat.mod_eq_of_lt (show v38 < 2 ^ 32 by omega),
      Nat.mod_eq_of_lt (show v16 < 2 ^ 32 by omega)]; omega
  clear h3 h4 h5 h6 h7 h8 h10 h11 h12 h13 h14 h15 h18 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30
    h32 h35 h38 h40
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [oh0, tt4, tt3, tt2, tt1, dd0, dd1, dd2, dd3, dd4] <;> omega

end AeadNoLeaksK7.Blk
end

section
set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK7.Blk

open Arm64 Arm64.Obj AeadNoLeaksFw ChachaPolyBoringssl Poly1305Boringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl

theorem upd_lo {r : BitVec 5 → BitVec 64} {i j : BitVec 5} {x : BitVec 64} (hj : 19 ≤ j.toNat)
    (hi : i.toNat < 19) : upd r i x j = r j := by
  rw [upd_apply, if_neg]; intro e; subst e; omega

theorem pcs (b : BitVec 64) (k n : Nat) (h : k + 4 = n) :
    b + BitVec.ofNat 64 k + 4#64 = b + BitVec.ofNat 64 n := by subst h; exact pc4 b k

set_option maxHeartbeats 8000000 in
theorem blk_mul {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64}
    {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop}
    {A : BitVec 64} {L : List (BitVec 8)} {F : SepProp}
    (hrun : s0.status = .Running) (hs : m ⊨ (A ↦ₛ L) ∗ F) (hL : L.length = 56)
    (h20 : r 20#5 = A) (hk : KeyOk L) {a0 a1 a2 a3 a4 : Nat}
    (h8 : (r 8#5).toNat = a0) (h9 : (r 9#5).toNat = a1) (h10 : (r 10#5).toNat = a2)
    (h11 : (r 11#5).toNat = a3) (h12 : (r 12#5).toNat = a4)
    (ha0 : a0 < 2 ^ 31 + 2 ^ 29 + 2 ^ 27 + 2 ^ 26) (ha1 : a1 < 2 ^ 27) (ha2 : a2 < 2 ^ 27)
    (ha3 : a3 < 2 ^ 27) (ha4 : a4 < 2 ^ 26 + 2 ^ 25)
    (k : ∀ (r' : BitVec 5 → BitVec 64) (m' : Memory),
      (∀ j : BitVec 5, (j = 2#5 ∨ 19 ≤ j.toNat) → r' j = r j) →
      (m' ⊨ (A ↦ₛ hset L (r' 8#5) (r' 9#5) (r' 10#5) (r' 11#5) (r' 12#5)) ∗ F) →
      MulOut L a0 a1 a2 a3 a4 (r' 8#5).toNat (r' 9#5).toNat (r' 10#5).toNat (r' 11#5).toNat
        (r' 12#5).toNat →
      Run cpu pl ex (mkS s0 (pl.base + BitVec.ofNat 64 10840) r' sp
        (cmpF (r 2#5) (BitVec.ofNat 64 15)) m' v) Q) :
    Run cpu pl ex (mkS s0 (pl.base + BitVec.ofNat 64 10644) r sp ps m v) Q := by
  have m8 : (r 8#5).toNat % 2 ^ 32 = a0 := by rw [h8]; omega
  have m9 : (r 9#5).toNat % 2 ^ 32 = a1 := by rw [h9]; omega
  have m10 : (r 10#5).toNat % 2 ^ 32 = a2 := by rw [h10]; omega
  have m11 : (r 11#5).toNat % 2 ^ 32 = a3 := by rw [h11]; omega
  have m12 : (r 12#5).toNat % 2 ^ 32 = a4 := by rw [h12]; omega
  -- 10644
  refine r_ldp32L hrun (c_10644 hP) hs (i := 0) (by (try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h20]) <;> rfl) (by omega) (h := fun R0 R1 hR0 hR1 => ?_)
  rw [pcs _ 10644 10648 rfl]
  -- 10648
  refine r_ldp32L hrun (c_10648 hP) hs (i := 28) (by (try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h20]) <;> rfl) (by omega) (h := fun S3 S4 hS3 hS4 => ?_)
  rw [pcs _ 10648 10652 rfl]
  -- 10652
  refine r_ldp32L hrun (c_10652 hP) hs (i := 20) (by (try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h20]) <;> rfl) (by omega) (h := fun S1 S2 hS1 hS2 => ?_)
  rw [pcs _ 10652 10656 rfl]
  -- 10656
  refine r_umull hrun (c_10656 hP) (h := fun v1 e1 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at e1
  rw [pcs _ 10656 10660 rfl]
  -- 10660
  refine r_cmpImm hrun (c_10660 hP) (h := ?_)
  simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]
  rw [pcs _ 10660 10664 rfl]
  -- 10664
  refine r_umull hrun (c_10664 hP) (h := fun v2 e2 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at e2
  rw [pcs _ 10664 10668 rfl]
  -- 10668
  refine r_umaddl hrun (c_10668 hP) (h := fun v3 e3 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at e3
  rw [pcs _ 10668 10672 rfl]
  -- 10672
  refine r_umaddl hrun (c_10672 hP) (h := fun v4 e4 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at e4
  rw [pcs _ 10672 10676 rfl]
  -- 10676
  refine r_umaddl hrun (c_10676 hP) (h := fun v5 e5 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at e5
  rw [pcs _ 10676 10680 rfl]
  -- 10680
  refine r_umaddl hrun (c_10680 hP) (h := fun v6 e6 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at e6
  rw [pcs _ 10680 10684 rfl]
  -- 10684
  refine r_umaddl hrun (c_10684 hP) (h := fun v7 e7 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at e7
  rw [pcs _ 10684 10688 rfl]
  -- 10688
  refine r_umaddl hrun (c_10688 hP) (h := fun v8 e8 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at e8
  rw [pcs _ 10688 10692 rfl]
  -- 10692
  refine r_ldr32L hrun (c_10692 hP) hs (i := 8) (by (try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h20]) <;> rfl) (by omega) (h := fun R2 hR2 => ?_)
  rw [pcs _ 10692 10696 rfl]
  -- 10696
  refine r_umull hrun (c_10696 hP) (h := fun v9 e9 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at e9
  rw [pcs _ 10696 10700 rfl]
  -- 10700
  refine r_umaddl hrun (c_10700 hP) (h := fun v10 e10 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at e10
  rw [pcs _ 10700 10704 rfl]
  -- 10704
  refine r_umaddl hrun (c_10704 hP) (h := fun v11 e11 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at e11
  rw [pcs _ 10704 10708 rfl]
  -- 10708
  refine r_umaddl hrun (c_10708 hP) (h := fun v12 e12 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at e12
  rw [pcs _ 10708 10712 rfl]
  -- 10712
  refine r_umaddl hrun (c_10712 hP) (h := fun v13 e13 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at e13
  rw [pcs _ 10712 10716 rfl]
  -- 10716
  refine r_add64lsr hrun (c_10716 hP) (h := fun v14 e14 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at e14
  rw [pcs _ 10716 10720 rfl]
  -- 10720
  refine r_umaddl hrun (c_10720 hP) (h := fun v15 e15 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at e15
  rw [pcs _ 10720 10724 rfl]
  -- 10724
  refine r_and32m26 hrun (c_10724 hP) (h := fun v16 e16 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at e16
  rw [pcs _ 10724 10728 rfl]
  -- 10728
  refine r_umull hrun (c_10728 hP) (h := fun v17 e17 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at e17
  rw [pcs _ 10728 10732 rfl]
  -- 10732
  refine r_umaddl hrun (c_10732 hP) (h := fun v18 e18 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at e18
  rw [pcs _ 10732 10736 rfl]
  -- 10736
  refine r_lsr64 hrun (c_10736 hP) (h := fun v19 e19 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at e19
  rw [pcs _ 10736 10740 rfl]
  -- 10740
  refine r_umull hrun (c_10740 hP) (h := fun v20 e20 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at e20
  rw [pcs _ 10740 10744 rfl]
  -- 10744
  refine r_ldp32L hrun (c_10744 hP) hs (i := 12) (by (try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h20]) <;> rfl) (by omega) (h := fun R3 R4 hR3 hR4 => ?_)
  rw [pcs _ 10744 10748 rfl]
  -- 10748
  refine r_umaddl hrun (c_10748 hP) (h := fun v21 e21 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at e21
  rw [pcs _ 10748 10752 rfl]
  -- 10752
  refine r_addUxtw hrun (c_10752 hP) (h := fun v22 e22 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at e22
  rw [pcs _ 10752 10756 rfl]
  -- 10756
  refine r_umaddl hrun (c_10756 hP) (h := fun v23 e23 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at e23
  rw [pcs _ 10756 10760 rfl]
  -- 10760
  refine r_umaddl hrun (c_10760 hP) (h := fun v24 e24 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at e24
  rw [pcs _ 10760 10764 rfl]
  -- 10764
  refine r_lsr64 hrun (c_10764 hP) (h := fun v25 e25 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at e25
  rw [pcs _ 10764 10768 rfl]
  -- 10768
  refine r_umaddl hrun (c_10768 hP) (h := fun v26 e26 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at e26
  rw [pcs _ 10768 10772 rfl]
  -- 10772
  refine r_umaddl hrun (c_10772 hP) (h := fun v27 e27 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at e27
  rw [pcs _ 10772 10776 rfl]
  -- 10776
  refine r_umaddl hrun (c_10776 hP) (h := fun v28 e28 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at e28
  rw [pcs _ 10776 10780 rfl]
  -- 10780
  refine r_addUxtw hrun (c_10780 hP) (h := fun v29 e29 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at e29
  rw [pcs _ 10780 10784 rfl]
  -- 10784
  refine r_umaddl hrun (c_10784 hP) (h := fun v30 e30 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at e30
  rw [pcs _ 10784 10788 rfl]
  -- 10788
  refine r_and32m26 hrun (c_10788 hP) (h := fun v31 e31 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at e31
  rw [pcs _ 10788 10792 rfl]
  -- 10792
  refine r_umaddl hrun (c_10792 hP) (h := fun v32 e32 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at e32
  rw [pcs _ 10792 10796 rfl]
  -- 10796
  refine r_lsr64 hrun (c_10796 hP) (h := fun v33 e33 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at e33
  rw [pcs _ 10796 10800 rfl]
  -- 10800
  refine r_and32m26 hrun (c_10800 hP) (h := fun v34 e34 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at e34
  rw [pcs _ 10800 10804 rfl]
  -- 10804
  refine r_stp32L hrun (c_10804 hP) hs (i := 44) (by (try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h20]) <;> rfl) (by simp [hL]) (h := fun m1 hs1' => ?_)
  simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at hs1'
  have hs1 := hs1'
  clear hs1'
  rw [pcs _ 10804 10808 rfl]
  -- 10808
  refine r_addUxtw hrun (c_10808 hP) (h := fun v35 e35 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at e35
  rw [pcs _ 10808 10812 rfl]
  -- 10812
  refine r_lsr64 hrun (c_10812 hP) (h := fun v36 e36 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at e36
  rw [pcs _ 10812 10816 rfl]
  -- 10816
  refine r_and32m26 hrun (c_10816 hP) (h := fun v37 e37 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at e37
  rw [pcs _ 10816 10820 rfl]
  -- 10820
  refine r_str32L hrun (c_10820 hP) hs1 (i := 52) (by (try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h20]) <;> rfl) (by simp [hL]) (h := fun m2 hs2' => ?_)
  simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at hs2'
  have hs2 := hs2'
  clear hs2'
  rw [pcs _ 10820 10824 rfl]
  -- 10824
  refine r_add32lsl hrun (c_10824 hP) (h := fun v38 e38 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at e38
  rw [pcs _ 10824 10828 rfl]
  -- 10828
  refine r_and32m26 hrun (c_10828 hP) (h := fun v39 e39 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at e39
  rw [pcs _ 10828 10832 rfl]
  -- 10832
  refine r_add32lsl hrun (c_10832 hP) (h := fun v40 e40 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at e40
  rw [pcs _ 10832 10836 rfl]
  -- 10836
  refine r_stp32L hrun (c_10836 hP) hs2 (i := 36) (by (try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h20]) <;> rfl) (by simp [hL]) (h := fun m3 hs3' => ?_)
  simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at hs3'
  have hs3 := hs3'
  clear hs3'
  rw [pcs _ 10836 10840 rfl]
  -- the continuation
  rw [chain_mul L _ _ _ _ _ hL (by simp) (by simp) (by simp)] at hs3
  refine k _ m3 ?_ ?_ ?_
  · intro j hj
    rcases hj with rfl | hj
    · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]
    · repeat rw [upd_lo hj (by decide)]
  · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]
    exact hs3
  · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]
    obtain ⟨k0, k1, k2, k3, k4, s1, s2, s3, s4⟩ := hk
    have w : ∀ (x : BitVec 64) (n : Nat), x.toNat = u32At L n → x.toNat % 2 ^ 32 = u32At L n := by
      intro x n hx; rw [hx]; exact Nat.mod_eq_of_lt (u32At_lt _ _)
    have mR0 := w _ _ hR0
    have mR1 := w _ _ hR1
    have mR2 := w _ _ hR2
    have mR3 := w _ _ hR3
    have mR4 := w _ _ hR4
    have mS1 := w _ _ hS1
    have mS2 := w _ _ hS2
    have mS3 := w _ _ hS3
    have mS4 := w _ _ hS4
    simp only [m8, m9, m10, m11, m12, mR0, mR1, mR2, mR3, mR4, mS1, mS2, mS3, mS4] at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 e30 e31 e32 e33 e34 e35 e36 e37 e38 e39 e40
    exact mul_math a0 a1 a2 a3 a4 (rLimb L 0) (rLimb L 1) (rLimb L 2) (rLimb L 3) (rLimb L 4)
      (sLimb L 1) (sLimb L 2) (sLimb L 3) (sLimb L 4) v1.toNat v2.toNat v3.toNat v4.toNat v5.toNat v6.toNat v7.toNat v8.toNat v9.toNat v10.toNat v11.toNat v12.toNat v13.toNat v14.toNat v15.toNat v16.toNat v17.toNat v18.toNat v19.toNat v20.toNat v21.toNat v22.toNat v23.toNat v24.toNat v25.toNat v26.toNat v27.toNat v28.toNat v29.toNat v30.toNat v31.toNat v32.toNat v33.toNat v34.toNat v35.toNat v36.toNat v37.toNat v38.toNat v39.toNat v40.toNat
      ha0 ha1 ha2 ha3 ha4 k0 k1 k2 k3 k4 s1 s2 s3 s4 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 e30 e31 e32 e33 e34 e35 e36 e37 e38 e39 e40

end AeadNoLeaksK7.Blk
end

section
set_option autoImplicit false

namespace AeadNoLeaksK7.Blk

open Poly1305Boringssl

theorem full_math (H0 H1 H2 H3 H4 W0 W1 W2 W3 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u13 u14 : Nat)
    (hH0 : H0 < 2 ^ 31 + 2 ^ 29 + 2 ^ 27) (hH1 : H1 < 2 ^ 26) (hH2 : H2 < 2 ^ 26)
    (hH3 : H3 < 2 ^ 26) (hH4 : H4 < 2 ^ 26)
    (hW0 : W0 < 2 ^ 32) (hW1 : W1 < 2 ^ 32) (hW2 : W2 < 2 ^ 32) (hW3 : W3 < 2 ^ 32)
    (e1 : u1 = W0 + 2 ^ 32 * (W1 % 2 ^ 32))
    (e2 : u2 = W0 % 2 ^ 26)
    (e3 : u3 = W1 + 2 ^ 32 * (W2 % 2 ^ 32))
    (e4 : u4 = W2 + 2 ^ 32 * (W3 % 2 ^ 32))
    (e5 : u5 = (H0 % 2 ^ 32 + u2 % 2 ^ 32 * 2 ^ 0) % 2 ^ 32)
    (e6 : u6 = u1 / 2 ^ 26 % 2 ^ 26)
    (e7 : u7 = (H4 % 2 ^ 32 + W3 % 2 ^ 32 / 2 ^ 8) % 2 ^ 32)
    (e8 : u8 = u3 / 2 ^ 20 % 2 ^ 26)
    (e9 : u9 = u4 / 2 ^ 14 % 2 ^ 26)
    (e10 : u10 = (u6 % 2 ^ 32 + H1 % 2 ^ 32 * 2 ^ 0) % 2 ^ 32)
    (e11 : u11 = (u8 % 2 ^ 32 + H2 % 2 ^ 32 * 2 ^ 0) % 2 ^ 32)
    (e13 : u13 = (H3 % 2 ^ 32 + u9 % 2 ^ 32 * 2 ^ 0) % 2 ^ 32)
    (e14 : u14 = (u7 % 2 ^ 32 + 2 ^ 24 % 2 ^ 32 * 2 ^ 0) % 2 ^ 32) :
    u5 = H0 + lb0 W0 ∧ u10 = lb1 W0 W1 + H1 ∧ u11 = lb2 W1 W2 + H2 ∧ u13 = H3 + lb3 W2 W3 ∧
      u14 = H4 + W3 / 2 ^ 8 + 2 ^ 24 := by
  simp only [lb0, lb1, lb2, lb3]
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem pad_math (H0 H1 H2 H3 H4 B0 B1 B2 B3 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 : Nat)
    (hH0 : H0 < 2 ^ 31 + 2 ^ 29 + 2 ^ 27) (hH1 : H1 < 2 ^ 26) (hH2 : H2 < 2 ^ 26)
    (hH3 : H3 < 2 ^ 26) (hH4 : H4 < 2 ^ 26)
    (hB0 : B0 < 2 ^ 32) (hB1 : B1 < 2 ^ 32) (hB2 : B2 < 2 ^ 32) (hB3 : B3 < 2 ^ 32)
    (e1 : q1 = B0 + 2 ^ 32 * (B1 % 2 ^ 32))
    (e2 : q2 = B0 % 2 ^ 26)
    (e3 : q3 = B1 + 2 ^ 32 * (B2 % 2 ^ 32))
    (e4 : q4 = B2 + 2 ^ 32 * (B3 % 2 ^ 32))
    (e5 : q5 = q1 / 2 ^ 26 % 2 ^ 26)
    (e6 : q6 = q3 / 2 ^ 20 % 2 ^ 26)
    (e7 : q7 = q4 / 2 ^ 14 % 2 ^ 26)
    (e8 : q8 = (H0 % 2 ^ 32 + q2 % 2 ^ 32 * 2 ^ 0) % 2 ^ 32)
    (e9 : q9 = (H4 % 2 ^ 32 + B3 % 2 ^ 32 / 2 ^ 8) % 2 ^ 32)
    (e10 : q10 = (q5 % 2 ^ 32 + H1 % 2 ^ 32 * 2 ^ 0) % 2 ^ 32)
    (e11 : q11 = (q6 % 2 ^ 32 + H2 % 2 ^ 32 * 2 ^ 0) % 2 ^ 32)
    (e12 : q12 = (H3 % 2 ^ 32 + q7 % 2 ^ 32 * 2 ^ 0) % 2 ^ 32) :
    q8 = H0 + lb0 B0 ∧ q10 = lb1 B0 B1 + H1 ∧ q11 = lb2 B1 B2 + H2 ∧ q12 = H3 + lb3 B2 B3 ∧
      q9 = H4 + B3 / 2 ^ 8 := by
  simp only [lb0, lb1, lb2, lb3]
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem seg_out (X : List (BitVec 8)) (hX : 16 ≤ X.length) (H0 H1 H2 H3 H4 a0 a1 a2 a3 a4 c : Nat)
    (hH0 : H0 < 2 ^ 31 + 2 ^ 29 + 2 ^ 27) (hH1 : H1 < 2 ^ 26) (hH2 : H2 < 2 ^ 26)
    (hH3 : H3 < 2 ^ 26) (hH4 : H4 < 2 ^ 26) (hc : c ≤ 2 ^ 24)
    (f0 : a0 = H0 + lb0 (u32At X 0)) (f1 : a1 = lb1 (u32At X 0) (u32At X 4) + H1)
    (f2 : a2 = lb2 (u32At X 4) (u32At X 8) + H2) (f3 : a3 = H3 + lb3 (u32At X 8) (u32At X 12))
    (f4 : a4 = H4 + u32At X 12 / 2 ^ 8 + c) :
    (a0 < 2 ^ 31 + 2 ^ 29 + 2 ^ 27 + 2 ^ 26 ∧ a1 < 2 ^ 27 ∧ a2 < 2 ^ 27 ∧ a3 < 2 ^ 27 ∧
      a4 < 2 ^ 26 + 2 ^ 25) ∧
    a0 + 2 ^ 26 * a1 + 2 ^ 52 * a2 + 2 ^ 78 * a3 + 2 ^ 104 * a4 =
      H0 + 2 ^ 26 * H1 + 2 ^ 52 * H2 + 2 ^ 78 * H3 + 2 ^ 104 * H4 + leBytesToNum (X.take 16) +
        2 ^ 104 * c := by
  have w0 := u32At_lt X 0
  have w1 := u32At_lt X 4
  have w2 := u32At_lt X 8
  have w3 := u32At_lt X 12
  have lv := limbs_val _ _ _ _ w0 w1 w2 w3
  have l0 : lb0 (u32At X 0) < 2 ^ 26 := Nat.mod_lt _ (by norm_num)
  have l1 : lb1 (u32At X 0) (u32At X 4) < 2 ^ 26 := Nat.mod_lt _ (by norm_num)
  have l2 : lb2 (u32At X 4) (u32At X 8) < 2 ^ 26 := Nat.mod_lt _ (by norm_num)
  have l3 : lb3 (u32At X 8) (u32At X 12) < 2 ^ 26 := Nat.mod_lt _ (by norm_num)
  have l4 : u32At X 12 / 2 ^ 8 < 2 ^ 24 := by omega
  rw [le16 X hX]
  generalize lb0 (u32At X 0) = y0 at *
  generalize lb1 (u32At X 0) (u32At X 4) = y1 at *
  generalize lb2 (u32At X 4) (u32At X 8) = y2 at *
  generalize lb3 (u32At X 8) (u32At X 12) = y3 at *
  generalize u32At X 12 / 2 ^ 8 = y4 at *
  subst f0 f1 f2 f3 f4
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega⟩, by omega⟩

/-- What a block step leaves: state bytes `L'` (key kept), limb bounds, the limbs in `x8..x12`,
and the accumulator congruent to `N * r` with `N` the sum of the old accumulator and the block. -/
def SegPost (L L' : List (BitVec 8)) (N : Nat) (r' : BitVec 5 → BitVec 64) : Prop :=
  L'.length = 56 ∧ L'.take 36 = L.take 36 ∧
  hLimb L' 0 < 2 ^ 31 + 2 ^ 29 + 2 ^ 27 ∧ hLimb L' 1 < 2 ^ 26 ∧ hLimb L' 2 < 2 ^ 26 ∧
  hLimb L' 3 < 2 ^ 26 ∧ hLimb L' 4 < 2 ^ 26 ∧
  (r' 8#5).toNat = hLimb L' 0 ∧ (r' 9#5).toNat = hLimb L' 1 ∧ (r' 10#5).toNat = hLimb L' 2 ∧
  (r' 11#5).toNat = hLimb L' 3 ∧ (r' 12#5).toNat = hLimb L' 4 ∧
  limbVal (hLimb L') % p1305 = (N * limbVal (rLimb L)) % p1305

theorem segPost_of {L : List (BitVec 8)} (hL : L.length = 56) (hk : KeyOk L)
    {a0 a1 a2 a3 a4 : Nat}
    (ha0 : a0 < 2 ^ 31 + 2 ^ 29 + 2 ^ 27 + 2 ^ 26) (ha1 : a1 < 2 ^ 27) (ha2 : a2 < 2 ^ 27)
    (ha3 : a3 < 2 ^ 27) (ha4 : a4 < 2 ^ 26 + 2 ^ 25) {r' : BitVec 5 → BitVec 64}
    (h : MulOut L a0 a1 a2 a3 a4 (r' 8#5).toNat (r' 9#5).toNat (r' 10#5).toNat (r' 11#5).toNat
      (r' 12#5).toNat) :
    SegPost L (hset L (r' 8#5) (r' 9#5) (r' 10#5) (r' 11#5) (r' 12#5))
      (a0 + 2 ^ 26 * a1 + 2 ^ 52 * a2 + 2 ^ 78 * a3 + 2 ^ 104 * a4) r' := by
  obtain ⟨b0, b1, b2, b3, b4, hv⟩ := mulOut_spec hk ha0 ha1 ha2 ha3 ha4 h
  obtain ⟨g0, g1, g2, g3, g4⟩ := hLimb_hset (L := L) (by omega) (r' 8#5) (r' 9#5) (r' 10#5)
    (r' 11#5) (r' 12#5)
  rw [Nat.mod_eq_of_lt (by omega)] at g0 g1 g2 g3 g4
  refine ⟨hset_length (by omega) _ _ _ _ _, hset_take36 (by omega) _ _ _ _ _, by omega, by omega,
    by omega, by omega, by omega, g0.symm, g1.symm, g2.symm, g3.symm, g4.symm, ?_⟩
  simp only [limbVal, g0, g1, g2, g3, g4]
  exact hv

end AeadNoLeaksK7.Blk
end

section
set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK7.Blk

open Arm64 Arm64.Obj AeadNoLeaksFw ChachaPolyBoringssl Poly1305Boringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl

theorem upd_lo20 {r : BitVec 5 → BitVec 64} {i j : BitVec 5} {x : BitVec 64} (hj : 20 ≤ j.toNat)
    (hi : i.toNat < 20) : upd r i x j = r j := by
  rw [upd_apply, if_neg]; intro e; subst e; omega

theorem take36_app {L : List (BitVec 8)} (hL : L.length = 56) (K0 K1 K2 K3 K4 : List (BitVec 8)) :
    (L.take 36 ++ K0 ++ K1 ++ K2 ++ K3 ++ K4).take 36 = L.take 36 := by
  simp only [List.append_assoc]
  rw [List.take_append_of_le_length (by simp; omega), List.take_take, Nat.min_self]

theorem segPost_congr {L L1 L' : List (BitVec 8)} {N N1 : Nat} {r' : BitVec 5 → BitVec 64}
    (h : L1.take 36 = L.take 36) (hN : N1 = N) (hp : SegPost L1 L' N1 r') : SegPost L L' N r' := by
  obtain ⟨p1, p2, p3⟩ := hp
  refine ⟨p1, p2.trans h, ?_⟩
  rw [← limbVal_rLimb_take36 h, ← hN]
  exact p3

set_option maxHeartbeats 8000000 in
/-- The full-block segment 10560..10640 and the multiply: loads 16 message bytes at `x19`,
advances `x19` and `x2` by 16, adds the block (with the `2^128` bit) to the limbs in `x8..x12`,
multiplies by `r`, stores the new limbs, and arrives at 10840. -/
theorem blk_full {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64}
    {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop}
    {A : BitVec 64} {L : List (BitVec 8)} {F : SepProp} {bs : List (BitVec 8)}
    (hrun : s0.status = .Running) (hs : m ⊨ (A ↦ₛ L) ∗ F) (hL : L.length = 56)
    (h20 : r 20#5 = A) (hk : KeyOk L) (hR : Readable m (r 19#5) bs) (hbs : 16 ≤ bs.length)
    {H0 H1 H2 H3 H4 : Nat}
    (h8 : (r 8#5).toNat = H0) (h9 : (r 9#5).toNat = H1) (h10 : (r 10#5).toNat = H2)
    (h11 : (r 11#5).toNat = H3) (h12 : (r 12#5).toNat = H4)
    (hH0 : H0 < 2 ^ 31 + 2 ^ 29 + 2 ^ 27) (hH1 : H1 < 2 ^ 26) (hH2 : H2 < 2 ^ 26)
    (hH3 : H3 < 2 ^ 26) (hH4 : H4 < 2 ^ 26)
    (k : ∀ (r' : BitVec 5 → BitVec 64) (m' : Memory) (L' : List (BitVec 8)),
      (∀ j : BitVec 5, 20 ≤ j.toNat → r' j = r j) →
      r' 2#5 = r 2#5 - BitVec.ofNat 64 16 → r' 19#5 = r 19#5 + BitVec.ofNat 64 16 →
      (m' ⊨ (A ↦ₛ L') ∗ F) →
      SegPost L L' (H0 + 2 ^ 26 * H1 + 2 ^ 52 * H2 + 2 ^ 78 * H3 + 2 ^ 104 * H4 +
        leBytesToNum (bs.take 16 ++ [1#8])) r' →
      Run cpu pl ex (mkS s0 (pl.base + BitVec.ofNat 64 10840) r' sp
        (cmpF (r' 2#5) (BitVec.ofNat 64 15)) m' v) Q) :
    Run cpu pl ex (mkS s0 (pl.base + BitVec.ofNat 64 10560) r sp ps m v) Q := by
  -- 10560
  refine r_ldp32R hrun (c_10560 hP) hR (i := 0) (by (try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]) <;> rfl) (by omega) (h := fun W0 W1 hW0 hW1 => ?_)
  rw [pcs _ 10560 10564 rfl]
  -- 10564
  refine r_ldp32R hrun (c_10564 hP) hR (i := 8) (by (try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]) <;> rfl) (by omega) (h := fun W2 W3 hW2 hW3 => ?_)
  rw [pcs _ 10564 10568 rfl]
  -- 10568
  refine r_addImm64 hrun (c_10568 hP) (h := ?_)
  rw [pcs _ 10568 10572 rfl]
  -- 10572
  refine r_subImm64 hrun (c_10572 hP) (h := ?_)
  rw [pcs _ 10572 10576 rfl]
  -- 10576
  refine r_orrLsl32 hrun (c_10576 hP) (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]; rw [hW0]; exact u32At_lt _ _) (h := fun u1 eu1 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at eu1
  rw [pcs _ 10576 10580 rfl]
  -- 10580
  refine r_and32m26 hrun (c_10580 hP) (h := fun u2 eu2 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at eu2
  rw [pcs _ 10580 10584 rfl]
  -- 10584
  refine r_orrLsl32 hrun (c_10584 hP) (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]; rw [hW1]; exact u32At_lt _ _) (h := fun u3 eu3 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at eu3
  rw [pcs _ 10584 10588 rfl]
  -- 10588
  refine r_orrLsl32 hrun (c_10588 hP) (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]; rw [hW2]; exact u32At_lt _ _) (h := fun u4 eu4 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at eu4
  rw [pcs _ 10588 10592 rfl]
  -- 10592
  refine r_add32lsl hrun (c_10592 hP) (h := fun u5 eu5 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at eu5
  rw [pcs _ 10592 10596 rfl]
  -- 10596
  refine r_ubfx hrun (c_10596 hP) (h := fun u6 eu6 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at eu6
  rw [pcs _ 10596 10600 rfl]
  -- 10600
  refine r_add32lsr hrun (c_10600 hP) (h := fun u7 eu7 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at eu7
  rw [pcs _ 10600 10604 rfl]
  -- 10604
  refine r_ubfx hrun (c_10604 hP) (h := fun u8 eu8 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at eu8
  rw [pcs _ 10604 10608 rfl]
  -- 10608
  refine r_ubfx hrun (c_10608 hP) (h := fun u9 eu9 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at eu9
  rw [pcs _ 10608 10612 rfl]
  -- 10612
  refine r_add32lsl hrun (c_10612 hP) (h := fun u10 eu10 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at eu10
  rw [pcs _ 10612 10616 rfl]
  -- 10616
  refine r_add32lsl hrun (c_10616 hP) (h := fun u11 eu11 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at eu11
  rw [pcs _ 10616 10620 rfl]
  -- 10620
  refine r_movz32 hrun (c_10620 hP) (h := fun u12 eu12 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at eu12
  rw [pcs _ 10620 10624 rfl]
  -- 10624
  refine r_add32lsl hrun (c_10624 hP) (h := fun u13 eu13 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at eu13
  rw [pcs _ 10624 10628 rfl]
  -- 10628
  refine r_add32lsl hrun (c_10628 hP) (h := fun u14 eu14 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at eu14
  rw [pcs _ 10628 10632 rfl]
  -- 10632
  refine r_stp32L hrun (c_10632 hP) hs (i := 36) (by (try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h20]) <;> rfl) (by simp [hL]) (h := fun m1 hs1' => ?_)
  simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at hs1'
  have hs1 := hs1'
  clear hs1'
  rw [pcs _ 10632 10636 rfl]
  -- 10636
  refine r_stp32L hrun (c_10636 hP) hs1 (i := 44) (by (try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h20]) <;> rfl) (by simp [hL]) (h := fun m2 hs2' => ?_)
  simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at hs2'
  have hs2 := hs2'
  clear hs2'
  rw [pcs _ 10636 10640 rfl]
  -- 10640
  refine r_str32L hrun (c_10640 hP) hs2 (i := 52) (by (try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h20]) <;> rfl) (by simp [hL]) (h := fun m3 hs3' => ?_)
  simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at hs3'
  have hs3 := hs3'
  clear hs3'
  rw [pcs _ 10640 10644 rfl]
  -- the multiply
  rw [chain_add L _ _ _ _ _ hL (by simp) (by simp) (by simp) (by simp) (by simp)] at hs3
  have t36 := take36_app hL (unpack32 (u5.setWidth 32)) (unpack32 (u10.setWidth 32))
    (unpack32 (u11.setWidth 32)) (unpack32 (u13.setWidth 32)) (unpack32 (u14.setWidth 32))
  have hk1 := KeyOk.of_take t36 hk
  have hL1 : (L.take 36 ++ unpack32 (u5.setWidth 32) ++ unpack32 (u10.setWidth 32) ++
      unpack32 (u11.setWidth 32) ++ unpack32 (u13.setWidth 32) ++
      unpack32 (u14.setWidth 32)).length = 56 := by simp [hL]
  have eu12' : u12.toNat = 2 ^ 24 := by rw [eu12]; rfl
  rw [eu12'] at eu14
  simp only [h8, h9, h10, h11, h12, hW0, hW1, hW2, hW3] at eu1 eu2 eu3 eu4 eu5 eu6 eu7 eu8 eu9 eu10 eu11 eu13 eu14
  obtain ⟨f0, f1, f2, f3, f4⟩ := full_math H0 H1 H2 H3 H4 (u32At bs 0) (u32At bs 4) (u32At bs 8)
    (u32At bs 12) u1.toNat u2.toNat u3.toNat u4.toNat u5.toNat u6.toNat u7.toNat u8.toNat u9.toNat
    u10.toNat u11.toNat u13.toNat u14.toNat hH0 hH1 hH2 hH3 hH4 (u32At_lt _ _) (u32At_lt _ _)
    (u32At_lt _ _) (u32At_lt _ _) eu1 eu2 eu3 eu4 eu5 eu6 eu7 eu8 eu9 eu10 eu11 eu13 eu14
  obtain ⟨⟨b0, b1, b2, b3, b4⟩, hsum⟩ := seg_out bs hbs H0 H1 H2 H3 H4 _ _ _ _ _ (2 ^ 24)
    hH0 hH1 hH2 hH3 hH4 (le_refl _) f0 f1 f2 f3 f4
  refine blk_mul hP hrun hs3 hL1 (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h20]) hk1
    (a0 := u5.toNat) (a1 := u10.toNat) (a2 := u11.toNat) (a3 := u13.toNat) (a4 := u14.toNat)
    (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]) (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte])
    (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]) (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte])
    (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]) b0 b1 b2 b3 b4 ?_
  intro r' m' hkeep hm hout
  have e2 := hkeep 2#5 (Or.inl rfl)
  have e19 := hkeep 19#5 (Or.inr (by decide))
  rw [← e2]
  simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at e2 e19
  refine k r' m' _ ?_ (by rw [e2]; rfl) (by rw [e19]; rfl) hm ?_
  · intro j hj
    rw [hkeep j (Or.inr (Nat.le_of_succ_le hj))]
    repeat rw [upd_lo20 hj (by decide)]
  · refine segPost_congr t36 ?_ (segPost_of hL1 hk1 b0 b1 b2 b3 b4 hout)
    rw [hsum, leBytesToNum_append_one, List.length_take, Nat.min_eq_left hbs]
    ring

set_option maxHeartbeats 8000000 in
/-- The padded-block segment 10932..11004 and the multiply: loads the 16-byte buffer at `sp`
and the limbs from the state, sets `x2 = 0`, adds, multiplies by `r`, stores the new limbs, and
arrives at 10840. -/
theorem blk_pad {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64}
    {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop}
    {A : BitVec 64} {L : List (BitVec 8)} {F : SepProp} {Bf : List (BitVec 8)} {G : SepProp}
    (hrun : s0.status = .Running) (hs : m ⊨ (A ↦ₛ L) ∗ F) (hL : L.length = 56)
    (h20 : r 20#5 = A) (hk : KeyOk L)
    (hH0 : hLimb L 0 < 2 ^ 31 + 2 ^ 29 + 2 ^ 27) (hH1 : hLimb L 1 < 2 ^ 26)
    (hH2 : hLimb L 2 < 2 ^ 26) (hH3 : hLimb L 3 < 2 ^ 26) (hH4 : hLimb L 4 < 2 ^ 26)
    (hal : sp &&& 0b1111#64 = 0#64) (hb : m ⊨ (sp ↦ₛ Bf) ∗ G) (hBf : Bf.length = 16)
    (k : ∀ (r' : BitVec 5 → BitVec 64) (m' : Memory) (L' : List (BitVec 8)),
      (∀ j : BitVec 5, 20 ≤ j.toNat → r' j = r j) → r' 2#5 = 0#64 →
      (m' ⊨ (A ↦ₛ L') ∗ F) →
      SegPost L L' (limbVal (hLimb L) + leBytesToNum Bf) r' →
      Run cpu pl ex (mkS s0 (pl.base + BitVec.ofNat 64 10840) r' sp
        (cmpF (r' 2#5) (BitVec.ofNat 64 15)) m' v) Q) :
    Run cpu pl ex (mkS s0 (pl.base + BitVec.ofNat 64 10932) r sp ps m v) Q := by
  -- 10932
  refine r_ldp32spL hrun (c_10932 hP) hal hb (i := 0) (by rfl) (by omega) (h := fun B0 B1 hB0 hB1 => ?_)
  rw [pcs _ 10932 10936 rfl]
  -- 10936
  refine r_ldp32spL hrun (c_10936 hP) hal hb (i := 8) (by rfl) (by omega) (h := fun B2 B3 hB2 hB3 => ?_)
  rw [pcs _ 10936 10940 rfl]
  -- 10940
  refine r_ldp32L hrun (c_10940 hP) hs (i := 36) (by (try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h20]) <;> rfl) (by omega) (h := fun G0 G1 hG0 hG1 => ?_)
  rw [pcs _ 10940 10944 rfl]
  -- 10944
  refine r_orrLsl32 hrun (c_10944 hP) (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]; rw [hB0]; exact u32At_lt _ _) (h := fun q1 eqq1 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at eqq1
  rw [pcs _ 10944 10948 rfl]
  -- 10948
  refine r_ldr32L hrun (c_10948 hP) hs (i := 44) (by (try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h20]) <;> rfl) (by omega) (h := fun G2 hG2 => ?_)
  rw [pcs _ 10948 10952 rfl]
  -- 10952
  refine r_and32m26 hrun (c_10952 hP) (h := fun q2 eqq2 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at eqq2
  rw [pcs _ 10952 10956 rfl]
  -- 10956
  refine r_orrLsl32 hrun (c_10956 hP) (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]; rw [hB1]; exact u32At_lt _ _) (h := fun q3 eqq3 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at eqq3
  rw [pcs _ 10956 10960 rfl]
  -- 10960
  refine r_orrLsl32 hrun (c_10960 hP) (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]; rw [hB2]; exact u32At_lt _ _) (h := fun q4 eqq4 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at eqq4
  rw [pcs _ 10960 10964 rfl]
  -- 10964
  refine r_movZero64 hrun (c_10964 hP) (h := ?_)
  rw [pcs _ 10964 10968 rfl]
  -- 10968
  refine r_ldp32L hrun (c_10968 hP) hs (i := 48) (by (try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h20]) <;> rfl) (by omega) (h := fun G3 G4 hG3 hG4 => ?_)
  rw [pcs _ 10968 10972 rfl]
  -- 10972
  refine r_ubfx hrun (c_10972 hP) (h := fun q5 eqq5 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at eqq5
  rw [pcs _ 10972 10976 rfl]
  -- 10976
  refine r_ubfx hrun (c_10976 hP) (h := fun q6 eqq6 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at eqq6
  rw [pcs _ 10976 10980 rfl]
  -- 10980
  refine r_ubfx hrun (c_10980 hP) (h := fun q7 eqq7 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at eqq7
  rw [pcs _ 10980 10984 rfl]
  -- 10984
  refine r_add32lsl hrun (c_10984 hP) (h := fun q8 eqq8 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at eqq8
  rw [pcs _ 10984 10988 rfl]
  -- 10988
  refine r_add32lsr hrun (c_10988 hP) (h := fun q9 eqq9 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at eqq9
  rw [pcs _ 10988 10992 rfl]
  -- 10992
  refine r_add32lsl hrun (c_10992 hP) (h := fun q10 eqq10 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at eqq10
  rw [pcs _ 10992 10996 rfl]
  -- 10996
  refine r_add32lsl hrun (c_10996 hP) (h := fun q11 eqq11 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at eqq11
  rw [pcs _ 10996 11000 rfl]
  -- 11000
  refine r_add32lsl hrun (c_11000 hP) (h := fun q12 eqq12 => ?_)
  try simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at eqq12
  rw [pcs _ 11000 11004 rfl]
  -- 11004: b 10644
  refine r_b hrun (c_11004 hP) ?_
  rw [BitVec.add_assoc, show BitVec.ofNat 64 11004 + 0xfffffffffffffe98#64 = BitVec.ofNat 64 10644
    from rfl]
  -- the multiply
  simp only [hG0, hG1, hG2, hG3, hG4, hB0, hB1, hB2, hB3] at eqq1 eqq2 eqq3 eqq4 eqq5 eqq6 eqq7 eqq8 eqq9 eqq10 eqq11 eqq12
  obtain ⟨f0, f1, f2, f3, f4⟩ := pad_math (u32At L 36) (u32At L 40) (u32At L 44) (u32At L 48)
    (u32At L 52) (u32At Bf 0) (u32At Bf 4) (u32At Bf 8) (u32At Bf 12) q1.toNat q2.toNat q3.toNat
    q4.toNat q5.toNat q6.toNat q7.toNat q8.toNat q9.toNat q10.toNat q11.toNat q12.toNat
    hH0 hH1 hH2 hH3 hH4 (u32At_lt _ _) (u32At_lt _ _) (u32At_lt _ _) (u32At_lt _ _)
    eqq1 eqq2 eqq3 eqq4 eqq5 eqq6 eqq7 eqq8 eqq9 eqq10 eqq11 eqq12
  obtain ⟨⟨b0, b1, b2, b3, b4⟩, hsum⟩ := seg_out Bf hBf.ge (u32At L 36) (u32At L 40)
    (u32At L 44) (u32At L 48) (u32At L 52) q8.toNat q10.toNat q11.toNat q12.toNat q9.toNat 0
    hH0 hH1 hH2 hH3 hH4 (Nat.zero_le _) f0 f1 f2 f3 (f4.trans (Nat.add_zero _).symm)
  refine blk_mul hP hrun hs hL (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h20]) hk
    (a0 := q8.toNat) (a1 := q10.toNat) (a2 := q11.toNat) (a3 := q12.toNat) (a4 := q9.toNat)
    (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]) (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte])
    (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]) (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte])
    (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]) b0 b1 b2 b3 b4 ?_
  intro r' m' hkeep hm hout
  have e2 := hkeep 2#5 (Or.inl rfl)
  rw [← e2]
  simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at e2
  refine k r' m' _ ?_ (by rw [e2]) hm ?_
  · intro j hj
    rw [hkeep j (Or.inr (Nat.le_of_succ_le hj))]
    repeat rw [upd_lo20 hj (by decide)]
  · refine segPost_congr rfl ?_ (segPost_of hL hk b0 b1 b2 b3 b4 hout)
    rw [hsum, List.take_of_length_le hBf.le]
    simp only [limbVal, hLimb]
    ring

end AeadNoLeaksK7.Blk
end

section
set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK7.Blk

open Arm64 Arm64.Obj AeadNoLeaksFw ChachaPolyBoringssl Poly1305Boringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl

/-- The loop invariant: state bytes `L` (key bytes those of `L0`), bounded limbs, the limbs in
`x8..x12`, the accumulator congruent to `accumulate r h0 pre`. -/
def LInv (L0 : List (BitVec 8)) (h0 : Nat) (L pre : List (BitVec 8)) (r : BitVec 5 → BitVec 64) :
    Prop :=
  L.length = 56 ∧ L.take 36 = L0.take 36 ∧
  hLimb L 0 < 2 ^ 31 + 2 ^ 29 + 2 ^ 27 ∧ hLimb L 1 < 2 ^ 26 ∧ hLimb L 2 < 2 ^ 26 ∧
  hLimb L 3 < 2 ^ 26 ∧ hLimb L 4 < 2 ^ 26 ∧
  (r 8#5).toNat = hLimb L 0 ∧ (r 9#5).toNat = hLimb L 1 ∧ (r 10#5).toNat = hLimb L 2 ∧
  (r 11#5).toNat = hLimb L 3 ∧ (r 12#5).toNat = hLimb L 4 ∧
  limbVal (hLimb L) % p1305 = accumulate (limbVal (rLimb L0)) h0 pre % p1305

theorem linv_step {L0 L L' pre chunk : List (BitVec 8)} {h0 c j : Nat}
    {r r' : BitVec 5 → BitVec 64} (hI : LInv L0 h0 L pre r) (hpre : pre.length = 16 * j)
    (hacc : ∀ a, accumulate (limbVal (rLimb L0)) a chunk =
      limbVal (rLimb L0) * (a + c) % p1305)
    (hs : SegPost L L' (limbVal (hLimb L) + c) r') : LInv L0 h0 L' (pre ++ chunk) r' := by
  obtain ⟨-, t1, -, -, -, -, -, -, -, -, -, -, e1⟩ := hI
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13⟩ := hs
  refine ⟨p1, p2.trans t1, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, ?_⟩
  rw [p13, accumulate_append _ j _ _ _ hpre, hacc, limbVal_rLimb_take36 t1, Nat.mod_mod,
    Nat.mul_comm, Nat.mul_mod, Nat.add_mod, e1, ← Nat.add_mod, ← Nat.mul_mod]

theorem readable_drop {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) : Readable m (a + BitVec.ofNat 64 off) (bs.drop off) := by
  have := readable_take_drop h off (bs.drop off).length
  rwa [List.take_of_length_le (le_refl _)] at this

theorem sub16 (x : BitVec 64) (h : 16 ≤ x.toNat) : (x - BitVec.ofNat 64 16).toNat = x.toNat - 16 := by
  rw [BitVec.toNat_sub]
  have := x.isLt
  simp only [BitVec.toNat_ofNat]
  omega

set_option maxHeartbeats 4000000 in
theorem blk_loop {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) {s0 : State} {sp : BitVec 64} {v : BitVec 5 → BitVec 128}
    {Q : State → Prop} {A B : BitVec 64} {F : SepProp} {msg L0 : List (BitVec 8)} {h0 : Nat}
    {r0 : BitVec 5 → BitVec 64}
    (hrun : s0.status = .Running) (hk0 : KeyOk L0)
    (hRF : ∀ (m' : Memory) (L' : List (BitVec 8)), (m' ⊨ (A ↦ₛ L') ∗ F) → Readable m' B msg)
    (k : ∀ (j : Nat) (r : BitVec 5 → BitVec 64) (m : Memory) (L : List (BitVec 8)),
      (r 2#5).toNat < 16 → (r 2#5).toNat + 16 * j = msg.length →
      r 19#5 = B + BitVec.ofNat 64 (16 * j) → r 20#5 = A →
      (∀ i : BitVec 5, 20 ≤ i.toNat → r i = r0 i) →
      (m ⊨ (A ↦ₛ L) ∗ F) → LInv L0 h0 L (msg.take (16 * j)) r →
      Run cpu pl ex (mkS s0 (pl.base + BitVec.ofNat 64 10844) r sp
        (cmpF (r 2#5) (BitVec.ofNat 64 15)) m v) Q) :
    ∀ (q j : Nat) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory) (L : List (BitVec 8)),
      (r 2#5).toNat < 16 * q → 16 ≤ (r 2#5).toNat → (r 2#5).toNat + 16 * j = msg.length →
      r 19#5 = B + BitVec.ofNat 64 (16 * j) → r 20#5 = A →
      (∀ i : BitVec 5, 20 ≤ i.toNat → r i = r0 i) →
      (m ⊨ (A ↦ₛ L) ∗ F) → LInv L0 h0 L (msg.take (16 * j)) r →
      Run cpu pl ex (mkS s0 (pl.base + BitVec.ofNat 64 10560) r sp ps m v) Q := by
  intro q
  induction q with
  | zero => intro j r ps m L hq; omega
  | succ q ih =>
    intro j r ps m L hq h16 hlen h19 h20 hkeep hs hI
    have hI' := hI
    obtain ⟨hL, t36, b0, b1, b2, b3, b4, g8, g9, g10, g11, g12, -⟩ := hI'
    have hR := readable_drop (hRF m L hs) (16 * j)
    rw [← h19] at hR
    have hbs : 16 ≤ (msg.drop (16 * j)).length := by simp; omega
    refine blk_full hP hrun hs hL h20 (KeyOk.of_take t36 hk0) hR hbs g8 g9 g10 g11 g12
      b0 b1 b2 b3 b4 ?_
    intro r' m' L' hk' e2 e19 hm hseg
    have n2 : (r' 2#5).toNat = (r 2#5).toNat - 16 := by rw [e2]; exact sub16 _ h16
    have hpre : (msg.take (16 * j)).length = 16 * j := by simp; omega
    have hchunk : ((msg.drop (16 * j)).take 16).length = 16 := by simp; omega
    have hI2 := linv_step hI hpre (fun a => accumulate_short _ a _ (by omega) (by omega)) hseg
    rw [← List.take_add, show 16 * j + 16 = 16 * (j + 1) by ring] at hI2
    have e19' : r' 19#5 = B + BitVec.ofNat 64 (16 * (j + 1)) := by
      rw [e19, h19, add_add_ofNat]; congr 2
    have e20 : r' 20#5 = A := by rw [hk' _ (by decide), h20]
    have hkeep' : ∀ i : BitVec 5, 20 ≤ i.toNat → r' i = r0 i := fun i hi => by
      rw [hk' i hi, hkeep i hi]
    by_cases hc : 15 < (r' 2#5).toNat
    · refine r_bcond_t hrun (c_10840 hP) (by rw [cmpF_hi]; simpa using hc) ?_
      rw [BitVec.add_assoc, show BitVec.ofNat 64 10840 + 0xfffffffffffffee8#64 =
        BitVec.ofNat 64 10560 from rfl]
      exact ih (j + 1) r' _ m' L' (by omega) (by omega) (by omega) e19' e20 hkeep' hm hI2
    · refine r_bcond_f hrun (c_10840 hP) (by rw [cmpF_hi]; simpa using hc) ?_
      rw [pcs _ 10840 10844 rfl]
      exact k (j + 1) r' m' L' (by omega) (by omega) e19' e20 hkeep' hm hI2

end AeadNoLeaksK7.Blk
end

section
set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK7.Blk

open Arm64 Arm64.Obj AeadNoLeaksFw ChachaPolyBoringssl Poly1305Boringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl

/-- `LInv` without the registers. -/
def LOk (L0 : List (BitVec 8)) (h0 : Nat) (L pre : List (BitVec 8)) : Prop :=
  L.length = 56 ∧ L.take 36 = L0.take 36 ∧
  hLimb L 0 < 2 ^ 31 + 2 ^ 29 + 2 ^ 27 ∧ hLimb L 1 < 2 ^ 26 ∧ hLimb L 2 < 2 ^ 26 ∧
  hLimb L 3 < 2 ^ 26 ∧ hLimb L 4 < 2 ^ 26 ∧
  limbVal (hLimb L) % p1305 = accumulate (limbVal (rLimb L0)) h0 pre % p1305

theorem LInv.ok {L0 L pre : List (BitVec 8)} {h0 : Nat} {r : BitVec 5 → BitVec 64}
    (h : LInv L0 h0 L pre r) : LOk L0 h0 L pre := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, -, -, -, -, -, p13⟩ := h
  exact ⟨p1, p2, p3, p4, p5, p6, p7, p13⟩

theorem lok_step {L0 L L' pre chunk : List (BitVec 8)} {h0 c j : Nat}
    {r' : BitVec 5 → BitVec 64} (hI : LOk L0 h0 L pre) (hpre : pre.length = 16 * j)
    (hacc : ∀ a, accumulate (limbVal (rLimb L0)) a chunk =
      limbVal (rLimb L0) * (a + c) % p1305)
    (hs : SegPost L L' (limbVal (hLimb L) + c) r') : LOk L0 h0 L' (pre ++ chunk) := by
  obtain ⟨-, t1, -, -, -, -, -, e1⟩ := hI
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, -, -, -, -, -, p13⟩ := hs
  refine ⟨p1, p2.trans t1, p3, p4, p5, p6, p7, ?_⟩
  rw [p13, accumulate_append _ j _ _ _ hpre, hacc, limbVal_rLimb_take36 t1, Nat.mod_mod,
    Nat.mul_comm, Nat.mul_mod, Nat.add_mod, e1, ← Nat.add_mod, ← Nat.mul_mod]

theorem set_step (tl T : List (BitVec 8)) (i : Nat) (hi : i < tl.length) (hT : tl.length ≤ T.length) :
    (tl.take i ++ T.drop i).set i tl[i] = tl.take (i + 1) ++ T.drop (i + 1) := by
  apply List.ext_getElem
  · simp; omega
  · intro j h1 h2
    simp only [List.getElem_set, List.getElem_append, List.getElem_take, List.getElem_drop,
      List.length_take, List.length_set, List.length_append, List.length_drop] at h1 h2 ⊢
    by_cases hj : j < i
    · rw [if_neg (by omega), dif_pos (by omega), dif_pos (by omega)]
    · by_cases hji : j = i
      · subst hji; rw [if_pos rfl, dif_pos (by omega)]
      · rw [if_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
        congr 1; omega

theorem set_last (tl T : List (BitVec 8)) (b : BitVec 8) (hT : tl.length < T.length) :
    (tl ++ T.drop tl.length).set tl.length b = tl ++ b :: T.drop (tl.length + 1) := by
  rw [List.set_append_right _ _ (le_refl _), Nat.sub_self]
  congr 1
  rw [← List.drop_drop, List.drop_one]
  match h : T.drop tl.length with
  | [] => simp at h; omega
  | x :: xs => simp

theorem trunc_zext (b : BitVec 8) : (b.zeroExtend 64).truncate 8 = b := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
  have := b.isLt
  omega

section
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}

set_option maxHeartbeats 4000000 in
/-- One pass of the copy loop, 10856..10868. -/
theorem copy_step (hP : bsslAeadLib.Placeable pl) {s0 : State} {sp : BitVec 64}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} {T tl : List (BitVec 8)} {Rest : SepProp}
    {r0 r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory} {i : Nat}
    (hrun : s0.status = .Running) (hT : tl.length ≤ T.length) (hi : i < tl.length)
    (h9 : r0 9#5 = sp)
    (hRF : ∀ (m' : Memory) (T' : List (BitVec 8)), (m' ⊨ (sp ↦ₛ T') ∗ Rest) →
      Readable m' (r0 19#5) tl)
    (hr : ∀ j : BitVec 5, j ≠ 8#5 → j ≠ 10#5 → r j = r0 j) (h8 : r 8#5 = BitVec.ofNat 64 i)
    (hs : m ⊨ (sp ↦ₛ (tl.take i ++ T.drop i)) ∗ Rest)
    (k : ∀ (r' : BitVec 5 → BitVec 64) (m' : Memory),
      (∀ j : BitVec 5, j ≠ 8#5 → j ≠ 10#5 → r' j = r0 j) → r' 8#5 = BitVec.ofNat 64 (i + 1) →
      (m' ⊨ (sp ↦ₛ (tl.take (i + 1) ++ T.drop (i + 1))) ∗ Rest) →
      Run cpu pl ex (mkS s0 (pl.base + BitVec.ofNat 64 10872) r' sp
        (cmpF (r0 2#5) (BitVec.ofNat 64 (i + 1))) m' v) Q) :
    Run cpu pl ex (mkS s0 (pl.base + BitVec.ofNat 64 10856) r sp ps m v) Q := by
  have e19 := hr 19#5 (by decide) (by decide)
  have e9 := hr 9#5 (by decide) (by decide)
  have e2 := hr 2#5 (by decide) (by decide)
  refine r_ldrbR (r := r) hrun (c_10856 hP) (hRF m _ hs) (i := i) (by rw [e19, h8]) hi (h := ?_)
  rw [pcs _ 10856 10860 rfl]
  refine r_strbL hrun (c_10860 hP) hs (i := i)
    (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]; rw [e9, h9, h8])
    (by simp; omega) (h := fun m1 hs1 => ?_)
  simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, trunc_zext] at hs1
  rw [set_step tl T i hi hT] at hs1
  rw [pcs _ 10860 10864 rfl]
  refine r_addImm64 hrun (c_10864 hP) (h := ?_)
  rw [pcs _ 10864 10868 rfl]
  refine r_cmpReg hrun (c_10868 hP) (h := ?_)
  rw [pcs _ 10868 10872 rfl]
  have f8 : upd (upd r 10#5 ((tl[i]'hi).zeroExtend 64)) 8#5
      (upd r 10#5 ((tl[i]'hi).zeroExtend 64) 8#5 + BitVec.ofNat 64 (0x001#12 : BitVec 12).toNat) 8#5 =
      BitVec.ofNat 64 (i + 1) := by
    simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h8]
    rw [show (0x001#12 : BitVec 12).toNat = 1 from rfl, BitVec.ofNat_add]
  have f2 : upd (upd r 10#5 ((tl[i]'hi).zeroExtend 64)) 8#5
      (upd r 10#5 ((tl[i]'hi).zeroExtend 64) 8#5 + BitVec.ofNat 64 (0x001#12 : BitVec 12).toNat) 2#5 =
      r0 2#5 := by
    simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, e2]
  rw [f8, f2]
  refine k _ m1 ?_ f8 hs1
  intro j hj8 hj10
  simp only [upd_apply, hj8, hj10, ↓reduceIte]
  exact hr j hj8 hj10

set_option maxHeartbeats 4000000 in
/-- The copy loop 10856..10872: the `n` tail bytes at `x19` into the buffer at `sp`. -/
theorem copy_loop (hP : bsslAeadLib.Placeable pl) {s0 : State} {sp : BitVec 64}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} {T tl : List (BitVec 8)} {Rest : SepProp}
    {r0 : BitVec 5 → BitVec 64} {n : Nat}
    (hrun : s0.status = .Running) (hT : tl.length ≤ T.length) (htl : tl.length = n)
    (hn : n < 2 ^ 63)
    (h9 : r0 9#5 = sp) (h2 : r0 2#5 = BitVec.ofNat 64 n)
    (hRF : ∀ (m' : Memory) (T' : List (BitVec 8)), (m' ⊨ (sp ↦ₛ T') ∗ Rest) →
      Readable m' (r0 19#5) tl)
    (k : ∀ (r' : BitVec 5 → BitVec 64) (ps' : PState) (m' : Memory),
      (∀ j : BitVec 5, j ≠ 8#5 → j ≠ 10#5 → r' j = r0 j) → r' 8#5 = BitVec.ofNat 64 n →
      (m' ⊨ (sp ↦ₛ (tl ++ T.drop n)) ∗ Rest) →
      Run cpu pl ex (mkS s0 (pl.base + BitVec.ofNat 64 10876) r' sp ps' m' v) Q) :
    ∀ (d i : Nat) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory),
      n = i + d + 1 → (∀ j : BitVec 5, j ≠ 8#5 → j ≠ 10#5 → r j = r0 j) →
      r 8#5 = BitVec.ofNat 64 i → (m ⊨ (sp ↦ₛ (tl.take i ++ T.drop i)) ∗ Rest) →
      Run cpu pl ex (mkS s0 (pl.base + BitVec.ofNat 64 10856) r sp ps m v) Q := by
  intro d
  induction d with
  | zero =>
    intro i r ps m hni hr h8 hs
    refine copy_step hP hrun hT (by omega) h9 hRF hr h8 hs ?_
    intro r' m' hr' h8' hs'
    refine r_bcond_f hrun (c_10872 hP) (by rw [cmpF_ne, h2, show i + 1 = n by omega]; simp) ?_
    rw [pcs _ 10872 10876 rfl]
    refine k r' _ m' hr' (by rw [h8']; congr 1; omega) ?_
    rw [show i + 1 = n by omega, ← htl, List.take_length] at hs'
    rw [← htl]; exact hs'
  | succ d ih =>
    intro i r ps m hni hr h8 hs
    refine copy_step hP hrun hT (by omega) h9 hRF hr h8 hs ?_
    intro r' m' hr' h8' hs'
    refine r_bcond_t hrun (c_10872 hP) ?_ ?_
    · rw [cmpF_ne, h2]
      simp only [ne_eq, decide_eq_true_eq]
      intro e
      have := congrArg BitVec.toNat e
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      omega
    · rw [BitVec.add_assoc, show BitVec.ofNat 64 10872 + 0xfffffffffffffff0#64 =
        BitVec.ofNat 64 10856 from rfl]
      exact ih (i + 1) r' _ m' (by omega) hr' h8' hs'

end

theorem buf_split (sp : BitVec 64) (tl T : List (BitVec 8)) (n : Nat) (htl : tl.length = n)
    (hn : n ≤ 14) (hT : T.length = 48) :
    (sp ↦ₛ (tl ++ 1#8 :: T.drop (n + 1))) =
      (sp ↦ₛ (tl ++ [1#8])) ∗ ((sp + BitVec.ofNat 64 (n + 1)) ↦ₛ (T.drop (n + 1)).take (15 - n)) ∗
        ((sp + BitVec.ofNat 64 16) ↦ₛ T.drop 16) := by
  have e : tl ++ 1#8 :: T.drop (n + 1) =
      (tl ++ [1#8]) ++ ((T.drop (n + 1)).take (15 - n) ++ T.drop 16) := by
    have : (T.drop (n + 1)).drop (15 - n) = T.drop 16 := by
      rw [List.drop_drop]; congr 1; omega
    rw [← this, List.take_append_drop]; simp
  rw [e, pointsToBytes_append sp (tl ++ [1#8]),
    pointsToBytes_append _ ((T.drop (n + 1)).take (15 - n)) (T.drop 16), add_add_ofNat]
  simp only [List.length_append, List.length_singleton, List.length_take, List.length_drop, htl, hT]
  rw [show n + 1 + min (15 - n) (48 - (n + 1)) = 16 by omega]

theorem buf_merge (sp : BitVec 64) (tl T : List (BitVec 8)) (n : Nat) (htl : tl.length = n)
    (hn : n ≤ 14) :
    (sp ↦ₛ (tl ++ [1#8])) ∗ ((sp + BitVec.ofNat 64 (n + 1)) ↦ₛ List.replicate (15 - n) 0#8) ∗
        ((sp + BitVec.ofNat 64 16) ↦ₛ T.drop 16) =
      (sp ↦ₛ ((tl ++ [1#8] ++ List.replicate (15 - n) 0#8) ++ T.drop 16)) := by
  rw [pointsToBytes_append sp (tl ++ [1#8] ++ List.replicate (15 - n) 0#8) (T.drop 16),
    pointsToBytes_append sp (tl ++ [1#8]) (List.replicate (15 - n) 0#8), sepConj_assoc]
  simp only [List.length_append, List.length_singleton, List.length_replicate, htl]
  rw [show n + 1 + (15 - n) = 16 by omega]

theorem toNat_sub_ofNat (x : BitVec 64) (k : Nat) (hk : k ≤ x.toNat) :
    (x - BitVec.ofNat 64 k).toNat = x.toNat - k := by
  rw [BitVec.toNat_sub]
  have := x.isLt
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)]
  omega

theorem fifteen (w x : BitVec 64) (n : Nat) (hw : w.toNat = 14) (hx : x = BitVec.ofNat 64 n)
    (hn : n ≤ 14) : (w - x + BitVec.ofNat 64 1).toNat = 15 - n := by
  subst hx
  rw [BitVec.toNat_add, toNat_sub_ofNat _ _ (by omega), hw]
  simp only [BitVec.toNat_ofNat]
  omega

theorem trunc_one (w : BitVec 64) (h : w.toNat = 1) : w.truncate 8 = 1#8 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, h]
  rfl

section
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}

set_option maxHeartbeats 8000000 in
/-- 10876..10928: the `1` byte after the `n` tail bytes, `memset` of the rest of the buffer. -/
theorem tail_mid (hP : bsslAeadLib.Placeable pl) (hL : Link.PlacedLib.LinkOk bsslAeadLib pl ex)
    (hms : HookSat ex "memset" VerifiedLibraries.Musl.cryptoMemsetSpec.keepsTrace)
    {s0 : State} {sp : BitVec 64} {v : BitVec 5 → BitVec 128} {Q : State → Prop}
    {T tl : List (BitVec 8)} {R' : SepProp} {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory}
    {n : Nat}
    (hrun : s0.status = .Running) (hal : sp &&& 0b1111#64 = 0#64) (hT : T.length = 48)
    (htl : tl.length = n) (hn1 : 1 ≤ n) (hn : n ≤ 15)
    (h8 : r 8#5 = BitVec.ofNat 64 n) (h2 : r 2#5 = BitVec.ofNat 64 n)
    (hs : m ⊨ (sp ↦ₛ (tl ++ T.drop n)) ∗ memRegion (sp - 4096#64) 4096 ∗ R')
    (k : ∀ (s1 : State) (r' : BitVec 5 → BitVec 64) (ps' : PState) (m' : Memory)
      (v' : BitVec 5 → BitVec 128),
      s1.status = .Running → s1.trace = s0.trace → (∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → r' j = r j) →
      (∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat < 16 → (v' j).truncate 64 = (v j).truncate 64) →
      (m' ⊨ (sp ↦ₛ ((tl ++ [1#8] ++ List.replicate (15 - n) 0#8) ++ T.drop 16)) ∗
        memRegion (sp - 4096#64) 4096 ∗ R') →
      Run cpu pl ex (mkS s1 (pl.base + BitVec.ofNat 64 10932) r' sp ps' m' v') Q) :
    Run cpu pl ex (mkS s0 (pl.base + BitVec.ofNat 64 10876) r sp ps m v) Q := by
  have hn64 : n < 2 ^ 64 := by omega
  have t8 : (r 8#5).toNat = n := by rw [h8]; simp; omega
  refine r_subImm64 hrun (c_10876 hP) (h := ?_)
  rw [pcs _ 10876 10880 rfl]
  refine r_movSp hrun (c_10880 hP) (h := ?_)
  rw [pcs _ 10880 10884 rfl]
  refine r_cmpImm hrun (c_10884 hP) (h := ?_)
  rw [pcs _ 10884 10888 rfl]
  refine r_movz32 hrun (c_10888 hP) (h := fun w ew => ?_)
  rw [pcs _ 10888 10892 rfl]
  have w1 : w.truncate 8 = 1#8 := trunc_one w (by rw [ew]; rfl)
  refine r_strbL hrun (c_10892 hP) hs (i := n)
    (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h2]) (by simp; omega)
    (h := fun m1 hs1 => ?_)
  simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, w1] at hs1
  rw [← htl, set_last _ _ _ (by omega), htl] at hs1
  rw [pcs _ 10892 10896 rfl]
  have c13 : ConditionHolds .HI (cmpF (upd (upd r 10#5 (r 8#5 - BitVec.ofNat 64 (0x001#12 : BitVec 12).toNat))
      9#5 sp 10#5) (BitVec.ofNat 64 (0x00d#12 : BitVec 12).toNat)) = decide (n = 15) := by
    rw [cmpF_hi]
    simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]
    rw [show (0x001#12 : BitVec 12).toNat = 1 from rfl, show (0x00d#12 : BitVec 12).toNat = 13 from rfl,
      toNat_sub_ofNat _ _ (by omega), t8]
    simp only [BitVec.toNat_ofNat]
    by_cases h15 : n = 15 <;> simp [h15] <;> omega
  by_cases h15 : n = 15
  · refine r_bcond_t hrun (c_10896 hP) (by rw [c13, h15]; rfl) (h := ?_)
    rw [BitVec.add_assoc, show BitVec.ofNat 64 10896 + 0x0000000000000024#64 =
      BitVec.ofNat 64 10932 from rfl]
    refine k s0 _ _ m1 v hrun rfl ?_ (fun _ _ _ => rfl) ?_
    · intro j hj _
      repeat rw [upd_lo hj (by decide)]
    · subst h15
      simpa using hs1
  · refine r_bcond_f hrun (c_10896 hP) (by rw [c13]; simp [h15]) (h := ?_)
    have hn14 : n ≤ 14 := by omega
    rw [pcs _ 10896 10900 rfl]
    refine r_movz32 hrun (c_10900 hP) (h := fun w2 ew2 => ?_)
    have w14 : w2.toNat = 14 := by rw [ew2]; rfl
    rw [pcs _ 10900 10904 rfl]
    refine r_add64 hrun (c_10904 hP) (h := ?_)
    rw [pcs _ 10904 10908 rfl]
    refine r_movZero32 hrun (c_10908 hP) (h := ?_)
    rw [pcs _ 10908 10912 rfl]
    refine r_subsReg hrun (c_10912 hP) (h := ?_)
    rw [pcs _ 10912 10916 rfl]
    refine r_addImm64 hrun (c_10916 hP) (h := ?_)
    rw [pcs _ 10916 10920 rfl]
    refine r_cselZ hrun (c_10920 hP) (h := ?_)
    rw [pcs _ 10920 10924 rfl]
    refine r_addImm64 hrun (c_10924 hP) (h := ?_)
    rw [pcs _ 10924 10928 rfl]
    simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, cmpF_cc, w14, h2, h8,
      show (0x001#12 : BitVec 12).toNat = 1 from rfl]
    have cc : decide (14 < (BitVec.ofNat 64 n).toNat) = false := by simp; omega
    simp only [cc, Bool.false_eq_true, ↓reduceIte]
    generalize hR6 : (upd (upd (upd (upd (upd (upd (upd (upd (upd (upd r 10#5 (BitVec.ofNat 64 n - BitVec.ofNat 64 1)) 9#5 sp) 10#5 w) 10#5 w2) 8#5 (sp + BitVec.ofNat 64 n)) 1#5 0#64) 10#5 (w2 - BitVec.ofNat 64 n)) 0#5 (sp + BitVec.ofNat 64 n + BitVec.ofNat 64 1)) 9#5 (w2 - BitVec.ofNat 64 n)) 2#5 (w2 - BitVec.ofNat 64 n + BitVec.ofNat 64 1)) = R6
    have f0 : R6 0#5 = sp + BitVec.ofNat 64 (n + 1) := by
      rw [← hR6]; simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]; rw [add_add_ofNat]
    have f1 : R6 1#5 = 0#64 := by rw [← hR6]; simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]
    have f2 : (R6 2#5).toNat = 15 - n := by
      rw [← hR6]; simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]; exact fifteen _ _ n w14 rfl hn14
    have fk : ∀ j : BitVec 5, 19 ≤ j.toNat → R6 j = r j := by
      intro j hj; rw [← hR6]; repeat rw [upd_lo hj (by decide)]
    rw [buf_split sp tl T n htl hn14 hT] at hs1
    refine Run.hook hL extern_memset VerifiedLibraries.Musl.cryptoMemsetSpec
      (sp + BitVec.ofNat 64 (n + 1), 0#8, 15 - n) hms (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
      (fun _ _ _ => rfl) ((sp ↦ₛ (tl ++ [1#8])) ∗ ((sp + BitVec.ofNat 64 16) ↦ₛ T.drop 16) ∗ R')
      hrun (c_10928 hP) hal ?_ ?_
    · simp only [VerifiedLibraries.Musl.cryptoMemsetSpec, VerifiedLibraries.Musl.cExtern,
        ProofLib.stackAt, VerifiedLibraries.Musl.externStack, mkS_sp]
      rw [sepConj_assoc, sat_pure_sep]
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · simp only [Reg.x0, mkS_readGpr, upd_apply, BitVec.reduceEq, ↓reduceIte, f0]
      · simp only [Reg.x1, State.readReg32, mkS_readGpr, upd_apply, BitVec.reduceEq, ↓reduceIte, f1]
        rfl
      · simp only [Reg.x2, mkS_readGpr, upd_apply, BitVec.reduceEq, ↓reduceIte, f2]
      · have h3 : m1 ⊨ ((sp + BitVec.ofNat 64 (n + 1)) ↦ₛ (T.drop (n + 1)).take (15 - n)) ∗
            (memRegion (sp - 4096#64) 4096 ∗ ((sp ↦ₛ (tl ++ [1#8])) ∗
              ((sp + BitVec.ofNat 64 16) ↦ₛ T.drop 16) ∗ R')) := Satisfies.of_eq hs1
        have h4 := sat_sep_mono h3 (bytes_entails_memRegion _ _)
        rw [show ((T.drop (n + 1)).take (15 - n)).length = 15 - n by simp; omega] at h4
        exact Satisfies.of_eq h4
    · intro sf hrunf htrf hpcf hspf hkept hvf hpost
      simp only [VerifiedLibraries.Musl.cryptoMemsetSpec, VerifiedLibraries.Musl.cExtern,
        ProofLib.stackAt, VerifiedLibraries.Musl.externStack, mkS_sp] at hpost
      have h' : sf.mem ⊨ ⌜sf.readReg64 Reg.x0 = sp + BitVec.ofNat 64 (n + 1)⌝ ∗
          (((sp + BitVec.ofNat 64 (n + 1)) ↦ₛ List.replicate (15 - n) 0#8) ∗
            memRegion (sp - 4096#64) 4096 ∗ ((sp ↦ₛ (tl ++ [1#8])) ∗
              ((sp + BitVec.ofNat 64 16) ↦ₛ T.drop 16) ∗ R')) := Satisfies.of_eq hpost
      rw [sat_pure_sep] at h'
      have hrb : mkS sf (pl.base + BitVec.ofNat 64 10932) sf.regs.regs sp sf.pstate sf.mem
          sf.vregs.regs = sf := by
        rw [show pl.base + BitVec.ofNat 64 10932 = sf.pc by rw [hpcf, pcs _ 10928 10932 rfl], ← hspf]
        rfl
      refine Run.congr hrb (k sf _ _ _ _ hrunf htrf ?_ hvf ?_)
      · intro j hj1 hj2; rw [hkept j hj1 hj2, fk j hj1]
      · rw [← buf_merge sp tl T n htl hn14]
        exact Satisfies.of_eq h'.2


set_option maxHeartbeats 4000000 in
/-- 10932..11004 (the padded block and the multiply), then `b.hi` at 10840 not taken and the
`cbz` at 10844 taken: to the epilogue at 11008. -/
theorem tail_pad (hP : bsslAeadLib.Placeable pl) {s1 : State} {r : BitVec 5 → BitVec 64}
    {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop}
    {A : BitVec 64} {L0 L Bf T pre tl msg : List (BitVec 8)} {h0 j : Nat} {W : SepProp}
    (hrun : s1.status = .Running) (hal : sp &&& 0b1111#64 = 0#64) (h20 : r 20#5 = A)
    (hk0 : KeyOk L0) (hBf : Bf.length = 16)
    (hs : m ⊨ (sp ↦ₛ (Bf ++ T.drop 16)) ∗ memRegion (sp - 4096#64) 4096 ∗ (A ↦ₛ L) ∗ W)
    (hI : LOk L0 h0 L pre) (hpre : pre.length = 16 * j) (hmsg : pre ++ tl = msg)
    (hacc : ∀ a, accumulate (limbVal (rLimb L0)) a tl =
      limbVal (rLimb L0) * (a + leBytesToNum Bf) % p1305)
    (k : ∀ (r' : BitVec 5 → BitVec 64) (ps' : PState) (m' : Memory) (L' : List (BitVec 8)),
      (∀ i : BitVec 5, 20 ≤ i.toNat → r' i = r i) →
      (m' ⊨ (A ↦ₛ L') ∗ (sp ↦ₛ (Bf ++ T.drop 16)) ∗ memRegion (sp - 4096#64) 4096 ∗ W) →
      LOk L0 h0 L' msg →
      Run cpu pl ex (mkS s1 (pl.base + BitVec.ofNat 64 11008) r' sp ps' m' v) Q) :
    Run cpu pl ex (mkS s1 (pl.base + BitVec.ofNat 64 10932) r sp ps m v) Q := by
  have hI' := hI
  obtain ⟨hL, t36, b0, b1, b2, b3, b4, -⟩ := hI'
  have hb : m ⊨ (sp ↦ₛ Bf) ∗ (((sp + BitVec.ofNat 64 Bf.length) ↦ₛ T.drop 16) ∗
      memRegion (sp - 4096#64) 4096 ∗ (A ↦ₛ L) ∗ W) := by
    have h := hs
    rw [pointsToBytes_append, sepConj_assoc] at h
    exact h
  have hs' : m ⊨ (A ↦ₛ L) ∗ ((sp ↦ₛ (Bf ++ T.drop 16)) ∗ memRegion (sp - 4096#64) 4096 ∗ W) :=
    Satisfies.of_eq hs
  refine blk_pad hP hrun hs' hL h20 (KeyOk.of_take t36 hk0) b0 b1 b2 b3 b4 hal hb hBf ?_
  intro r' m' L' hkeep e2 hm hseg
  refine r_bcond_f hrun (c_10840 hP) (by rw [cmpF_hi, e2]; rfl) (h := ?_)
  rw [pcs _ 10840 10844 rfl]
  refine r_cbz_t hrun (c_10844 hP) (hz := e2) (h := ?_)
  rw [BitVec.add_assoc, show BitVec.ofNat 64 10844 + 0x00000000000000a4#64 =
    BitVec.ofNat 64 11008 from rfl]
  refine k r' _ m' L' hkeep hm ?_
  rw [← hmsg]
  exact lok_step hI hpre hacc hseg

theorem leB_pad (tl : List (BitVec 8)) (k : Nat) :
    leBytesToNum (tl ++ [1#8] ++ List.replicate k 0#8) = leBytesToNum (tl ++ [1#8]) := by
  rw [leBytesToNum_append (tl ++ [1#8]), leBytesToNum_replicate_zero, Nat.mul_zero, Nat.add_zero]

set_option maxHeartbeats 8000000 in
/-- From the `cbz` at 10844 with `n = x2 < 16` bytes left at `x19` to the epilogue at 11008. -/
theorem blk_tail (hP : bsslAeadLib.Placeable pl) (hL : Link.PlacedLib.LinkOk bsslAeadLib pl ex)
    (hms : HookSat ex "memset" VerifiedLibraries.Musl.cryptoMemsetSpec.keepsTrace)
    {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} {A B : BitVec 64} {ro : Bool} {G : SepProp}
    {L0 L T msg : List (BitVec 8)} {h0 j : Nat}
    (hrun : s0.status = .Running) (hal : sp &&& 0b1111#64 = 0#64) (hk0 : KeyOk L0)
    (hT : T.length = 48)
    (h2 : (r 2#5).toNat + 16 * j = msg.length) (h2lt : (r 2#5).toNat < 16)
    (h19 : r 19#5 = B + BitVec.ofNat 64 (16 * j)) (h20 : r 20#5 = A)
    (hs : m ⊨ (A ↦ₛ L) ∗ (sp ↦ₛ T) ∗ memRegion (sp - 4096#64) 4096 ∗ bytesIn ro B msg ∗ G)
    (hI : LOk L0 h0 L (msg.take (16 * j)))
    (k : ∀ (s1 : State) (r' : BitVec 5 → BitVec 64) (ps' : PState) (m' : Memory)
      (v' : BitVec 5 → BitVec 128) (L' T' : List (BitVec 8)),
      s1.status = .Running → s1.trace = s0.trace → (∀ i : BitVec 5, 20 ≤ i.toNat → i.toNat < 30 → r' i = r i) →
      (∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat < 16 → (v' i).truncate 64 = (v i).truncate 64) →
      T'.length = 48 → T'.drop 16 = T.drop 16 →
      (m' ⊨ (A ↦ₛ L') ∗ (sp ↦ₛ T') ∗ memRegion (sp - 4096#64) 4096 ∗ bytesIn ro B msg ∗ G) →
      LOk L0 h0 L' msg →
      Run cpu pl ex (mkS s1 (pl.base + BitVec.ofNat 64 11008) r' sp ps' m' v') Q) :
    Run cpu pl ex (mkS s0 (pl.base + BitVec.ofNat 64 10844) r sp ps m v) Q := by
  have hpre : (msg.take (16 * j)).length = 16 * j := by simp; omega
  by_cases hz : (r 2#5).toNat = 0
  · refine r_cbz_t hrun (c_10844 hP) (hz := BitVec.eq_of_toNat_eq (by simpa using hz)) (h := ?_)
    rw [BitVec.add_assoc, show BitVec.ofNat 64 10844 + 0x00000000000000a4#64 =
      BitVec.ofNat 64 11008 from rfl]
    refine k s0 r ps m v L T hrun rfl (fun _ _ _ => rfl) (fun _ _ _ => rfl) hT rfl hs ?_
    rwa [List.take_of_length_le (by omega)] at hI
  · refine r_cbz_f hrun (c_10844 hP) (hz := fun e => hz (by rw [e]; rfl)) (h := ?_)
    rw [pcs _ 10844 10848 rfl]
    refine r_movZero64 hrun (c_10848 hP) (h := ?_)
    rw [pcs _ 10848 10852 rfl]
    refine r_movSp hrun (c_10852 hP) (h := ?_)
    rw [pcs _ 10852 10856 rfl]
    have htl : (msg.drop (16 * j)).length = (r 2#5).toNat := by simp; omega
    have e2 : r 2#5 = BitVec.ofNat 64 (r 2#5).toNat := by simp
    refine copy_loop hP hrun (T := T) (tl := msg.drop (16 * j))
      (Rest := memRegion (sp - 4096#64) 4096 ∗ (A ↦ₛ L) ∗ bytesIn ro B msg ∗ G)
      (r0 := upd (upd r 8#5 0#64) 9#5 sp) (by omega) htl (by omega)
      (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte])
      (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]; exact e2) ?_ ?_
      ((r 2#5).toNat - 1) 0 _ ps m (by omega) (fun _ _ _ => rfl)
      (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte])
      (by simpa using (Satisfies.of_eq hs : m ⊨ (sp ↦ₛ T) ∗ (memRegion (sp - 4096#64) 4096 ∗
        (A ↦ₛ L) ∗ bytesIn ro B msg ∗ G)))
    · intro m' T' hm'
      have e19 : upd (upd r 8#5 0#64) 9#5 sp 19#5 = B + BitVec.ofNat 64 (16 * j) := by
        simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]; exact h19
      rw [e19]
      exact readable_drop (readable_of_bytesIn (Satisfies.of_eq hm' :
        m' ⊨ bytesIn ro B msg ∗ ((sp ↦ₛ T') ∗ memRegion (sp - 4096#64) 4096 ∗ (A ↦ₛ L) ∗ G))) _
    · intro r' ps' m' hr' h8' hm'
      have h2' : r' 2#5 = BitVec.ofNat 64 (r 2#5).toNat := by
        rw [hr' 2#5 (by decide) (by decide)]
        simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]; exact e2
      refine tail_mid hP hL hms hrun hal hT htl (by omega) (by omega) h8' h2' hm' ?_
      intro s1 r'' ps'' m'' v'' hrun1 htr1 hkeep1 hv1 hm1
      have h20' : r'' 20#5 = A := by
        rw [hkeep1 20#5 (by decide) (by decide), hr' 20#5 (by decide) (by decide)]
        simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]; exact h20
      refine tail_pad hP hrun1 hal h20' hk0 (by simp; omega) hm1 hI hpre
        (List.take_append_drop _ _) ?_ ?_
      · intro a
        rw [accumulate_short _ _ _ (by omega) (by omega), leB_pad]
      · intro r3 ps3 m3 L' hkeep3 hm3 hok
        refine k s1 r3 ps3 m3 v'' L'
          ((msg.drop (16 * j) ++ [1#8] ++ List.replicate (15 - (r 2#5).toNat) 0#8) ++ T.drop 16) hrun1 htr1 ?_ hv1 (by simp [hT]; omega)
          (List.drop_left' (by simp; omega)) (Satisfies.of_eq hm3) hok
        intro i hi1 hi2
        rw [hkeep3 i hi1, hkeep1 i (by omega) hi2, hr' i (by intro e; subst e; simp at hi1)
          (by intro e; subst e; simp at hi1)]
        simp only [upd_apply]
        rw [if_neg (by intro e; subst e; simp at hi1), if_neg (by intro e; subst e; simp at hi1)]

end

end AeadNoLeaksK7.Blk
end

section
set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK7

open Arm64 Arm64.Obj AeadNoLeaksFw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl

/-- Contract of the block routine `poly1305_update(state, in, len)` (text offset 10516), ghost
`(ro, st, msg)`: entered with `x0 = state` owning the 56 state bytes `st` with `StateOk st`,
`x1 = in` with the bytes `msg` (owned or read-only), `x2 = msg.length`, and `4144` bytes of stack
below `sp` (its own 48 and the 4096 of the `memset` hook), it returns with new state bytes `st'`
that satisfy `StateOk`, keep the first 36 bytes, and whose accumulator is congruent modulo
`2^130 - 5` to `accumulate` run on `msg`; `msg` and the stack handed back. -/
def blkSpec : Spec (Bool × List (BitVec 8) × List (BitVec 8)) where
  pre x s0 :=
    match x with
    | (ro, st, msg) =>
      ⌜StateOk st ∧ (s0.readReg64 Reg.x2).toNat = msg.length⌝ ∗
        (s0.readReg64 Reg.x0 ↦ₛ st) ∗ bytesIn ro (s0.readReg64 Reg.x1) msg ∗ stackFrame s0 4144
  post x s0 sf :=
    match x with
    | (ro, st, msg) =>
      (∃∗ st' : List (BitVec 8), (s0.readReg64 Reg.x0 ↦ₛ st') ∗
          ⌜StateOk st' ∧ st'.take 36 = st.take 36 ∧
            limbVal (hLimb st') % Poly1305Boringssl.p1305 =
              Poly1305Boringssl.accumulate (limbVal (rLimb st)) (limbVal (hLimb st)) msg %
                Poly1305Boringssl.p1305⌝) ∗
        bytesIn ro (s0.readReg64 Reg.x1) msg ∗ stackFrame sf 4144

/-- A final state with the entry trace satisfies the postcondition that keeps the trace. -/
theorem keeps_post {α : Type} {spec : Spec α} {x : α} {s0 sf : State} {m : Memory} {F : SepProp}
    (ht : sf.trace = s0.trace) (h : m ⊨ spec.post x s0 sf ∗ F) :
    m ⊨ spec.keepsTrace.post x s0 sf ∗ F := by
  show m ⊨ (⌜sf.trace = s0.trace⌝ ∗ spec.post x s0 sf) ∗ F
  rw [sepConj_assoc, sat_pure_sep]
  exact ⟨ht, h⟩

/-- The entry rule: a judgment `internalOkAll` from a `Run` of the entry state to a normal return. -/
theorem internalOkAll_of_run {α : Type} {name : String} {spec : V2.Cpu → LibEnv → Spec α} (off : Nat)
    (hsym : lookup name bsslAeadText.symbols = some off)
    (hmem : name ∈ bsslAeadText.symbols.map Prod.fst)
    (h : ∀ (cpu : V2.Cpu) (env : LibEnv) (ex : String → Option (State → State)) (x : α) (R : SepProp)
      (s0 : State), EntryOk cpu env ex (env.pl.base + BitVec.ofNat 64 off) (spec cpu env) x R s0 →
        Run cpu env.pl ex s0 (Done env.pl (spec cpu env) x R s0)) :
    internalOkAll name spec :=
  internalOkAll_of off hsym hmem (codeOkAll_of fun cpu env ex x R s0 he => h cpu env ex x R s0 he he.2.2.2.2.2)

end AeadNoLeaksK7
end

section
set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK7.Blk

open Arm64 Arm64.Obj AeadNoLeaksFw ChachaPolyBoringssl Poly1305Boringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl

theorem stateOk_of_lok {st L pre : List (BitVec 8)} {h0 : Nat} (hst : StateOk st)
    (h : LOk st h0 L pre) : StateOk L := by
  obtain ⟨hl, t36, b0, b1, b2, b3, b4, -⟩ := h
  obtain ⟨-, k0, k1, k2, k3, k4, ks, -, -⟩ := hst
  refine ⟨hl, ?_, ?_, ?_, ?_, ?_, ?_, b0, ?_⟩
  · rw [rLimb_take36 t36 0 (by omega)]; exact k0
  · rw [rLimb_take36 t36 1 (by omega)]; exact k1
  · rw [rLimb_take36 t36 2 (by omega)]; exact k2
  · rw [rLimb_take36 t36 3 (by omega)]; exact k3
  · rw [rLimb_take36 t36 4 (by omega)]; exact k4
  · intro i h1 h4
    rw [sLimb_take36 t36 i (by omega), rLimb_take36 t36 i (by omega)]
    exact ks i h1 h4
  · intro i h1 h4
    interval_cases i
    · exact b1
    · exact b2
    · exact b3
    · exact b4

theorem frame_store {m : Memory} {sp : BitVec 64} {T : List (BitVec 8)} {M : SepProp}
    (hT : T.length = 48) (a b c d : BitVec 64)
    (h : m ⊨ (sp ↦ₛ ((T.take 32 ++ unpack64 c ++ unpack64 d ++ T.drop (32 + 16)).take 16 ++
      unpack64 a ++ unpack64 b ++
      (T.take 32 ++ unpack64 c ++ unpack64 d ++ T.drop (32 + 16)).drop (16 + 16))) ∗ M) :
    ∃ X : List (BitVec 8), X.length = 48 ∧
      X.drop 16 = unpack64 a ++ unpack64 b ++ unpack64 c ++ unpack64 d ∧ m ⊨ (sp ↦ₛ X) ∗ M := by
  refine ⟨_, ?_, ?_, h⟩
  · simp [hT]
  · have e : T.drop (32 + 16) = [] := by simp [hT]
    rw [e]
    have l : (T.take 32 ++ unpack64 c ++ unpack64 d ++ []).take 16 = T.take 16 := by
      simp only [List.append_nil, List.append_assoc]
      rw [List.take_append_of_le_length (by simp [hT]), List.take_take]; rfl
    have l2 : (T.take 32 ++ unpack64 c ++ unpack64 d ++ []).drop (16 + 16) = unpack64 c ++ unpack64 d := by
      simp only [List.append_nil, List.append_assoc]
      rw [List.drop_append_of_le_length (by simp [hT])]
      simp [hT]
    rw [l, l2]
    simp only [List.append_assoc]
    rw [List.drop_append_of_le_length (by simp [hT])]
    simp [hT]

theorem readable_cf {m : Memory} {P Q R G : SepProp} {ro : Bool} {B : BitVec 64}
    {msg : List (BitVec 8)} (h : m ⊨ P ∗ Q ∗ R ∗ bytesIn ro B msg ∗ G) : Readable m B msg :=
  readable_of_bytesIn (Satisfies.of_eq h : m ⊨ bytesIn ro B msg ∗ (P ∗ Q ∗ R ∗ G))

section
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}

set_option maxHeartbeats 4000000 in
/-- 11008..11020: reload the saved registers from the 48-byte frame at `sp`, pop it, return. -/
theorem blk_epi (hP : bsslAeadLib.Placeable pl) {s1 : State} {r : BitVec 5 → BitVec 64}
    {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop}
    {T : List (BitVec 8)} {F : SepProp} {a19 a20 a29 a30 : BitVec 64}
    (hrun : s1.status = .Running) (hal : sp &&& 0b1111#64 = 0#64)
    (hs : m ⊨ (sp ↦ₛ T) ∗ F) (hT : T.length = 48)
    (hsv : T.drop 16 = unpack64 a29 ++ unpack64 a30 ++ unpack64 a20 ++ unpack64 a19)
    (k : Run cpu pl ex (mkS s1 a30 (upd (upd (upd (upd r 20#5 a20) 19#5 a19) 29#5 a29) 30#5 a30)
      (sp + BitVec.ofNat 64 48) ps m v) Q) :
    Run cpu pl ex (mkS s1 (pl.base + BitVec.ofNat 64 11008) r sp ps m v) Q := by
  have d : ∀ k : Nat, T.drop (16 + k) = (T.drop 16).drop k := fun k => by rw [List.drop_drop]
  have v20 : (T.drop 32).take 8 = unpack64 a20 := by
    rw [d 16, hsv]; simp [unpack64]
  have v19 : (T.drop (32 + 8)).take 8 = unpack64 a19 := by
    rw [d 24, hsv]; simp [unpack64]
  have v29 : (T.drop 16).take 8 = unpack64 a29 := by
    rw [hsv]; simp [unpack64]
  have v30 : (T.drop (16 + 8)).take 8 = unpack64 a30 := by
    rw [d 8, hsv]; simp [unpack64]
  refine r_ldp64sp hrun (c_11008 hP) hal hs (i := 32) rfl (by omega) v20 v19 (h := ?_)
  rw [pcs _ 11008 11012 rfl]
  refine r_ldp64sp hrun (c_11012 hP) hal hs (i := 16) rfl (by omega) v29 v30 (h := ?_)
  rw [pcs _ 11012 11016 rfl]
  refine r_addSp hrun (c_11016 hP) (h := ?_)
  rw [pcs _ 11016 11020 rfl]
  refine r_ret hrun (c_11020 hP) (h := ?_)
  rw [upd_same, show (0x030#12 : BitVec 12).toNat = 48 from rfl]
  exact k

end

end AeadNoLeaksK7.Blk
end

section
set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK7

open Arm64 Arm64.Obj AeadNoLeaksFw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl

open Blk in
set_option maxHeartbeats 8000000 in
/-- **The entry rule of the block routine.** At its entry, with return address `ra` in `x30` and the
caller's remaining heap as frame `F`: it suffices to continue from every returned state. -/
theorem Run.entryBlk {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) (hL : Link.PlacedLib.LinkOk bsslAeadLib pl ex)
    (hms : HookSat ex "memset" VerifiedLibraries.Musl.cryptoMemsetSpec.keepsTrace)
    {s0 : State} {ra : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop}
    (x : Bool × List (BitVec 8) × List (BitVec 8)) (F : SepProp)
    (hrun : s0.status = .Running)
    (hal : sp &&& 0b1111#64 = 0#64)
    (hpre : m ⊨ blkSpec.pre x (mkS s0 (pl.base + BitVec.ofNat 64 10516) (upd r 30#5 (ra)) sp ps m v) ∗ F)
    (hcont : ∀ sf : State, sf.status = .Running → sf.trace = s0.trace → sf.pc = ra → sf.sp = sp →
      KeptRegs sf r →
      (∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 → (sf.vregs.regs k).truncate 64 = (v k).truncate 64) →
      (sf.mem ⊨ blkSpec.post x (mkS s0 (pl.base + BitVec.ofNat 64 10516) (upd r 30#5 (ra)) sp ps m v) sf ∗ F) →
      Run cpu pl ex sf Q) :
    Run cpu pl ex (mkS s0 (pl.base + BitVec.ofNat 64 10516) (upd r 30#5 ra) sp ps m v) Q := by
  rcases x with ⟨ro, st, msg⟩
  have e0 : (mkS s0 (pl.base + BitVec.ofNat 64 10516) (upd r 30#5 (ra)) sp ps m v).readReg64
      Reg.x0 = r 0#5 := by simp [Reg.x0, upd_apply]
  have e1 : (mkS s0 (pl.base + BitVec.ofNat 64 10516) (upd r 30#5 (ra)) sp ps m v).readReg64
      Reg.x1 = r 1#5 := by simp [Reg.x1, upd_apply]
  have e2 : (mkS s0 (pl.base + BitVec.ofNat 64 10516) (upd r 30#5 (ra)) sp ps m v).readReg64
      Reg.x2 = r 2#5 := by simp [Reg.x2, upd_apply]
  have esf : stackFrame (mkS s0 (pl.base + BitVec.ofNat 64 10516) (upd r 30#5 (ra)) sp ps m v)
      4144 = memRegion (sp - 48#64 - 4096#64) 4144 := by
    show memRegion (sp - BitVec.ofNat 64 4144) 4144 = _
    rw [show sp - BitVec.ofNat 64 4144 = sp - 48#64 - 4096#64 by bv_omega]
  change m ⊨ (⌜StateOk st ∧ ((mkS s0 (pl.base + BitVec.ofNat 64 10516) (upd r 30#5 (ra)) sp ps m
      v).readReg64 Reg.x2).toNat = msg.length⌝ ∗
    ((mkS s0 (pl.base + BitVec.ofNat 64 10516) (upd r 30#5 (ra)) sp ps m v).readReg64 Reg.x0 ↦ₛ st) ∗
    bytesIn ro ((mkS s0 (pl.base + BitVec.ofNat 64 10516) (upd r 30#5 (ra)) sp ps m v).readReg64
      Reg.x1) msg ∗
    stackFrame (mkS s0 (pl.base + BitVec.ofNat 64 10516) (upd r 30#5 (ra)) sp ps m v) 4144) ∗ F
    at hpre
  rw [e0, e1, e2, esf, sepConj_assoc, sat_pure_sep] at hpre
  obtain ⟨⟨hst, hlen⟩, hm⟩ := hpre
  -- the frame: 4096 bytes for `memset`, 48 bytes for this routine
  have hsplit : memRegion (sp - 48#64 - 4096#64) 4144 ⊢
      memRegion (sp - 48#64 - 4096#64) 4096 ∗ memRegion (sp - 48#64) 48 := by
    have h := memRegion_split (sp - 48#64 - 4096#64) 4096 48 (by norm_num)
    rw [show sp - 48#64 - 4096#64 + BitVec.ofNat 64 4096 = sp - 48#64 by bv_omega] at h
    exact h
  have hm1 : m ⊨ memRegion (sp - 48#64 - 4096#64) 4144 ∗ ((r 0#5 ↦ₛ st) ∗ bytesIn ro (r 1#5) msg ∗ F) :=
    Satisfies.of_eq hm
  have hm2 := sat_sep_mono hm1 hsplit
  have hm3 : m ⊨ memRegion (sp - 48#64) 48 ∗ (memRegion (sp - 48#64 - 4096#64) 4096 ∗
      (r 0#5 ↦ₛ st) ∗ bytesIn ro (r 1#5) msg ∗ F) := Satisfies.of_eq hm2
  have hm4 := sat_sep_mono hm3 (memRegion_entails_bytes _ 48 (by norm_num))
  rw [sepExists_sepConj, sat_sepExists] at hm4
  obtain ⟨T, hm4⟩ := hm4
  rw [sepConj_assoc, sat_pure_sep] at hm4
  obtain ⟨hT, hsT⟩ := hm4
  have hal1 : (sp - 48#64) &&& 0b1111#64 = 0#64 := al16_sub sp 48 (by decide) (by decide) hal
  -- the call and the prologue
  refine r_subSp hrun (c_10516 hP) (h := ?_)
  rw [pcs _ 10516 10520 rfl, show (0x030#12 : BitVec 12).toNat = 48 from rfl]
  refine r_stp64sp hrun (c_10520 hP) hal1 hsT (i := 32) rfl (by omega) (h := fun m1 hs1 => ?_)
  rw [pcs _ 10520 10524 rfl]
  refine r_mov64 hrun (c_10524 hP) (h := ?_)
  rw [pcs _ 10524 10528 rfl]
  refine r_cmpImm hrun (c_10528 hP) (h := ?_)
  rw [pcs _ 10528 10532 rfl]
  refine r_mov64 hrun (c_10532 hP) (h := ?_)
  rw [pcs _ 10532 10536 rfl]
  refine r_stp64sp hrun (c_10536 hP) hal1 hs1 (i := 16) rfl (by simp [hT]) (h := fun m2 hs2 => ?_)
  rw [pcs _ 10536 10540 rfl]
  refine r_addGprSp hrun (c_10540 hP) (h := ?_)
  rw [pcs _ 10540 10544 rfl]
  simp only [upd_apply, BitVec.reduceEq, ↓reduceIte] at hs1 hs2
  obtain ⟨X, hXl, hXd, hs3⟩ := frame_store hT _ _ _ _ hs2
  rw [sepConj_left_comm _ (r 0#5 ↦ₛ st), sepConj_left_comm _ (r 0#5 ↦ₛ st)] at hs3
  have hk0 : KeyOk st := keyOk_of_stateOk hst
  -- the epilogue and the hand-back, from 11008
  have fin : ∀ (s1 : State) (r' : BitVec 5 → BitVec 64) (ps' : PState) (m' : Memory)
      (v' : BitVec 5 → BitVec 128) (L' T' : List (BitVec 8)), s1.status = .Running → s1.trace = s0.trace →
      (∀ i : BitVec 5, 21 ≤ i.toNat → i.toNat < 29 → r' i = r i) →
      (∀ i : BitVec 5, 8 ≤ i.toNat → i.toNat < 16 → (v' i).truncate 64 = (v i).truncate 64) →
      T'.length = 48 → T'.drop 16 = X.drop 16 →
      (m' ⊨ (r 0#5 ↦ₛ L') ∗ ((sp - 48#64) ↦ₛ T') ∗ memRegion (sp - 48#64 - 4096#64) 4096 ∗
        bytesIn ro (r 1#5) msg ∗ F) →
      LOk st (limbVal (hLimb st)) L' msg →
      Run cpu pl ex (mkS s1 (pl.base + BitVec.ofNat 64 11008) r' (sp - 48#64) ps' m' v') Q := by
    intro s1 r' ps' m' v' L' T' hrun1 htr1 hkeep hv hT' hdrop hm' hok
    have hs' : m' ⊨ ((sp - 48#64) ↦ₛ T') ∗ ((r 0#5 ↦ₛ L') ∗ memRegion (sp - 48#64 - 4096#64) 4096 ∗
        bytesIn ro (r 1#5) msg ∗ F) := Satisfies.of_eq hm'
    refine blk_epi hP hrun1 hal1 hs' hT' (hdrop.trans hXd) ?_
    refine hcont _ hrun1 htr1 rfl (show sp - 48#64 + BitVec.ofNat 64 48 = sp by bv_omega) ?_
      (fun i h1 h2 => hv i h1 h2) ?_
    · intro i hi1 hi2
      show (upd (upd (upd (upd r' 20#5 (r 20#5)) 19#5 (r 19#5)) 29#5 (r 29#5)) 30#5 (ra)) i =
        r i
      have n30 : i ≠ 30#5 := by intro e; subst e; simp at hi2
      rw [upd_apply, if_neg n30]
      by_cases h29 : i = 29#5
      · subst h29; simp [upd_apply]
      · rw [upd_apply, if_neg h29]
        by_cases h19 : i = 19#5
        · subst h19; simp [upd_apply]
        · rw [upd_apply, if_neg h19]
          by_cases h20 : i = 20#5
          · subst h20; simp [upd_apply]
          · rw [upd_apply, if_neg h20]
            have t19 : i.toNat ≠ 19 := fun e => h19 (BitVec.eq_of_toNat_eq (by simp [e]))
            have t20 : i.toNat ≠ 20 := fun e => h20 (BitVec.eq_of_toNat_eq (by simp [e]))
            have t29 : i.toNat ≠ 29 := fun e => h29 (BitVec.eq_of_toNat_eq (by simp [e]))
            exact hkeep i (by omega) (by omega)
    · change m' ⊨ ((∃∗ st' : List (BitVec 8),
          ((mkS s0 (pl.base + BitVec.ofNat 64 10516) (upd r 30#5 (ra)) sp ps m v).readReg64
            Reg.x0 ↦ₛ st') ∗
          ⌜StateOk st' ∧ st'.take 36 = st.take 36 ∧
            limbVal (hLimb st') % Poly1305Boringssl.p1305 =
              Poly1305Boringssl.accumulate (limbVal (rLimb st)) (limbVal (hLimb st)) msg %
                Poly1305Boringssl.p1305⌝) ∗
        bytesIn ro ((mkS s0 (pl.base + BitVec.ofNat 64 10516) (upd r 30#5 (ra)) sp ps m
          v).readReg64 Reg.x1) msg ∗
        memRegion (sp - 48#64 + BitVec.ofNat 64 48 - BitVec.ofNat 64 4144) 4144) ∗ F
      rw [e0, e1, show sp - 48#64 + BitVec.ofNat 64 48 - BitVec.ofNat 64 4144 =
        sp - 48#64 - 4096#64 by bv_omega]
      have h1 : m' ⊨ ((sp - 48#64) ↦ₛ T') ∗ (memRegion (sp - 48#64 - 4096#64) 4096 ∗
          (r 0#5 ↦ₛ L') ∗ bytesIn ro (r 1#5) msg ∗ F) := Satisfies.of_eq hm'
      have h2 := sat_sep_mono h1 (bytes_entails_memRegion _ _)
      rw [hT'] at h2
      have h3 : m' ⊨ (memRegion (sp - 48#64 - 4096#64) 4096 ∗ memRegion (sp - 48#64) 48) ∗
          ((r 0#5 ↦ₛ L') ∗ bytesIn ro (r 1#5) msg ∗ F) := Satisfies.of_eq h2
      have h4 := sat_sep_mono h3 (memRegion_merge _ _ 4096 48 (by bv_omega) (by norm_num)
        (by norm_num))
      have hok' := hok
      obtain ⟨-, t36, -, -, -, -, -, hacc⟩ := hok'
      rw [sepConj_assoc, sepExists_sepConj, sat_sepExists]
      refine ⟨L', ?_⟩
      have h5 : m' ⊨ ⌜StateOk L' ∧ L'.take 36 = st.take 36 ∧
            limbVal (hLimb L') % Poly1305Boringssl.p1305 =
              Poly1305Boringssl.accumulate (limbVal (rLimb st)) (limbVal (hLimb st)) msg %
                Poly1305Boringssl.p1305⌝ ∗
          (memRegion (sp - 48#64 - 4096#64) 4144 ∗ (r 0#5 ↦ₛ L') ∗ bytesIn ro (r 1#5) msg ∗ F) :=
        sat_pure_sep.mpr ⟨⟨stateOk_of_lok hst hok, t36, hacc⟩, h4⟩
      exact Satisfies.of_eq h5
  -- the branch on `len < 16`
  have t2 : (r 2#5).toNat = msg.length := hlen
  have cf : ConditionHolds .CC (cmpF (upd (upd r 30#5 (ra)) 19#5 (upd r 30#5 (ra) 1#5) 2#5)
      (BitVec.ofNat 64 (0x010#12 : BitVec 12).toNat)) = decide (msg.length < 16) := by
    rw [cmpF_cc]
    simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, t2]
    rfl
  have hI0 : LOk st (limbVal (hLimb st)) st (msg.take (16 * 0)) := by
    obtain ⟨hl, -, -, -, -, -, -, b0, bs⟩ := hst
    exact ⟨hl, rfl, b0, bs 1 (by omega) (by omega), bs 2 (by omega) (by omega),
      bs 3 (by omega) (by omega), bs 4 (by omega) (by omega), by simp [accumulate_nil]⟩
  by_cases hlt : msg.length < 16
  · refine r_bcond_t hrun (c_10544 hP) (by rw [cf]; simp [hlt]) (h := ?_)
    rw [BitVec.add_assoc, show BitVec.ofNat 64 10544 + 0x000000000000012c#64 =
      BitVec.ofNat 64 10844 from rfl]
    refine blk_tail hP hL hms hrun hal1 hk0 hXl (j := 0)
      (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]; omega)
      (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]; omega)
      (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]; simp)
      (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]) hs3 hI0 ?_
    intro s1 r' ps' m' v' L' T' hrun1 htr1 hkeep hv hT' hdrop hm' hok
    refine fin s1 r' ps' m' v' L' T' hrun1 htr1 ?_ hv hT' hdrop hm' hok
    intro i h1 h2
    rw [hkeep i (by omega) (by omega)]
    repeat rw [upd_apply, if_neg (by intro e; subst e; simp at h1 h2)]
  · refine r_bcond_f hrun (c_10544 hP) (by rw [cf]; simp [hlt]) (h := ?_)
    rw [pcs _ 10544 10548 rfl]
    have hstl : st.length = 56 := hst.1
    refine r_ldp32L hrun (c_10548 hP) hs3 (i := 36)
      (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]) (by omega)
      (h := fun w8 w9 e8 e9 => ?_)
    rw [pcs _ 10548 10552 rfl]
    refine r_ldp32L hrun (c_10552 hP) hs3 (i := 44)
      (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]) (by omega)
      (h := fun w10 w11 e10 e11 => ?_)
    rw [pcs _ 10552 10556 rfl]
    refine r_ldr32L hrun (c_10556 hP) hs3 (i := 52)
      (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]) (by omega)
      (h := fun w12 e12 => ?_)
    rw [pcs _ 10556 10560 rfl]
    obtain ⟨hl, -, -, -, -, -, -, b0, bs⟩ := hst
    refine blk_loop (h0 := limbVal (hLimb st)) hP hrun hk0 (fun m' L' h => readable_cf h) ?_ (msg.length + 1) 0 _ _ _ st
      (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]; omega)
      (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]; omega)
      (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]; omega)
      (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]; simp)
      (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]) (fun _ _ => rfl) hs3
      ⟨hl, rfl, b0, bs 1 (by omega) (by omega), bs 2 (by omega) (by omega),
        bs 3 (by omega) (by omega), bs 4 (by omega) (by omega),
        by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]; exact e8,
        by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]; exact e9,
        by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]; exact e10,
        by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]; exact e11,
        by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]; exact e12,
        by simp [accumulate_nil]⟩
    intro j rl ml Ll hlt2 hlen2 h19 h20 hkl hsl hIl
    refine blk_tail hP hL hms hrun hal1 hk0 hXl hlen2 hlt2 h19 h20 hsl hIl.ok ?_
    intro s1 r' ps' m' v' L' T' hrun1 htr1 hkeep hv hT' hdrop hm' hok
    refine fin s1 r' ps' m' v' L' T' hrun1 htr1 ?_ hv hT' hdrop hm' hok
    intro i h1 h2
    rw [hkeep i (by omega) (by omega), hkl i (by omega)]
    repeat rw [upd_apply, if_neg (by intro e; subst e; simp at h1 h2)]

end AeadNoLeaksK7
end

section
set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK7

open Arm64 Arm64.Obj AeadNoLeaksFw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl

theorem upd_self30 (r : BitVec 5 → BitVec 64) : upd r 30#5 (r 30#5) = r := by
  funext i; rw [upd_apply]; split <;> simp_all

set_option maxHeartbeats 4000000 in
/-- **The block routine meets `blkSpec`.** -/
theorem blocks_ok :
    internalOkAll
      "_ZN12_GLOBAL__N_115poly1305_updateEPNS_17poly1305_state_stEPKhm [crypto_poly1305_poly1305_cc]"
      (fun _ _ => blkSpec.keepsTrace) := by
  refine internalOkAll_of_run 10516 (by decide +kernel) (by decide +kernel)
    fun cpu env ex x R s0 he => ?_
  obtain ⟨hE, hpc, hrun, hpre, hal, -⟩ := he
  have es : mkS s0 (env.pl.base + BitVec.ofNat 64 10516) (upd s0.regs.regs 30#5 (s0.regs.regs 30#5))
      s0.sp s0.pstate s0.mem s0.vregs.regs = s0 := by
    rw [upd_self30, ← hpc]; rfl
  refine Run.congr es ?_
  refine Run.entryBlk (placeable hE) (linkOk hE) (memset_hook (hooksOk hE)) x (Lent env.pl ∗ R)
    hrun hal (by rw [es]; exact hpre) ?_
  intro sf hrun1 htr1 hpc1 hsp1 hk hv hpost
  rw [es] at hpost
  refine Run.done ?_
  rw [← mkS_self sf]
  refine done_of_mkS hrun1 hpc1 hsp1 (fun k h1 h2 => hk k h1 h2) hv ?_
  exact keeps_post htr1 hpost

/-- **The block routine meets `polyBlocksSpec`.** -/
theorem blocks_ok_pub :
    internalOkAll
      "_ZN12_GLOBAL__N_115poly1305_updateEPNS_17poly1305_state_stEPKhm [crypto_poly1305_poly1305_cc]"
      (fun _ _ => polyBlocksSpec.keepsTrace) := blocks_ok

end AeadNoLeaksK7
end

open AeadNoLeaksBoringssl
open ChachaPolyBoringsslV2 (polyBlocksSpec)

theorem solution :
    internalOkAll "_ZN12_GLOBAL__N_115poly1305_updateEPNS_17poly1305_state_stEPKhm [crypto_poly1305_poly1305_cc]"
      (fun _ _ => polyBlocksSpec.keepsTrace) :=
  AeadNoLeaksK7.blocks_ok_pub
