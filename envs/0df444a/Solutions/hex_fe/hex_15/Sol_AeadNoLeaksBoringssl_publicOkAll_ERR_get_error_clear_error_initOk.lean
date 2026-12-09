-- Prove2me | solution 1 for AeadNoLeaksBoringssl.publicOkAll_ERR_get_error_clear_error_initOk
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-09T16:40:47.354943+00:00
-- url     : https://prove2.me/submissions/5d92f424-f1d0-499b-83e9-ce5b9b9dd34e

import Definitions.hex_46.hex_11.Def_AeadNoLeaksBoringssl_Spec
import Mathlib.Tactic.IntervalCases
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Mathlib.Data.List.Induction
import Definitions.hex_63.hex_11.Def_Arm64V2_Isa
import Theorems.hex_02.hex_22.Thm_UserSpace_range_of_owns
import Theorems.hex_4d.hex_47.Thm_AeadNoLeaksBoringssl_internalOkAll_CRYPTO_get_set_thread_local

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

/-- Two read-write singleton heaps are disjoint if and only if their addresses are distinct. -/
theorem disjoint_singleton_iff (a₁ a₂ : BitVec 64) (v₁ v₂ : BitVec 8) :
    (Heap.singleton a₁ v₁).Disjoint (Heap.singleton a₂ v₂) ↔ a₁ ≠ a₂ := by
  constructor
  · intro hd heq
    subst heq
    have ha := hd.1 a₁
    simp [Heap.singleton] at ha
  · intro hne
    refine ⟨fun x => ?_, fun _ _ => Or.inl rfl, fun _ _ => Or.inl rfl,
      fun _ _ _ _ h => (by rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> contradiction),
      fun _ => Or.inl rfl⟩
    by_cases hx1 : x = a₁ <;> simp [Heap.singleton, hx1, hne]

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

theorem pure_sepConj_eq (φ : Prop) (hφ : φ) (P : SepProp) : (⌜φ⌝ ∗ P) = P := by
  ext h; rw [pure_sepConj_holds]; exact ⟨fun h => h.2, fun h => ⟨hφ, h⟩⟩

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

/-- Rewrite the current state (`mkS …`) into an equal one. -/
theorem Reach.congr {cpu : V2.Cpu} {p : Program} {s s' : State} {Q : State → Prop} (h : s' = s)
    (hr : Reach cpu p s' Q) : Reach cpu p s Q := h ▸ hr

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

theorem ex_nop :
    execInstWithSvc svc .nop (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) r sp ps m v := by
  simp [execInstWithSvc]

theorem ex_ret :
    execInstWithSvc svc (.ret (.gpr 30#5)) (mkS s0 pc r sp ps m v) =
      mkS s0 (r 30#5) r sp ps m v := by
  simp [execInstWithSvc]

theorem ex_str64_xzr (n : BitVec 5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hw : m.canWrite (r n + off) 8 = true) :
    execInstWithSvc svc (.str .X64 .xzr (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write64 (r n + off) 0#64) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw, hn,
    Memory.writeSized, AddrMode.baseReg]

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

theorem reloc_range {pl : Placement} (hP : bsslAeadLib.Placeable pl) {off : Nat}
    {r : RelocEntry} (h : T.relocAt? off = some r) :
    off % 4 = 0 ∧ off + 4 ≤ 28888 ∧
      T.relocInRange pl r.kind off (pl.base + BitVec.ofNat 64 off) (T.relocTarget pl off r) := by
  have := (textPlaceable hP).relocs_ok r (reloc_mem h)
  rw [reloc_off h, show T.code = bsslAeadPlacedCode from text_code, code_length] at this
  exact this

theorem relocTarget_nonbranch (pl : Placement) (off : Nat) (r : RelocEntry)
    (h1 : r.kind ≠ .call26) (h2 : r.kind ≠ .jump26) : T.relocTarget pl off r = T.target pl r := by
  have : T.b2bNext? r = none := by
    unfold CodeBlock.b2bNext?
    rw [if_neg (by simp [h1, h2])]
  unfold CodeBlock.relocTarget
  rw [this]; split <;> simp_all

/-- A relocation other than a direct branch is never an undefined weak branch. -/
theorem undefWeakBranch_nonbranch (pl : Placement) (r : RelocEntry)
    (h : (r.kind == .call26 || r.kind == .jump26) = false) : T.undefWeakBranch pl r = false := by
  unfold CodeBlock.undefWeakBranch; rw [h]; simp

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

/-- The target of a relocation against a function of the block with addend `0`. -/
theorem target_symbol {pl : Placement} {r : RelocEntry} {sym : String} {o : Nat} (hs : r.sym = sym)
    (ha : r.addend = 0) (hx : lookup sym T.symbols = some o) :
    T.target pl r = pl.base + BitVec.ofNat 64 o := by
  unfold CodeBlock.target addSignedAddr CodeBlock.resolve
  rw [hs, ha, hx]; rfl

/-! ## `ADRP` and `ADD :lo12:`, not adjacent -/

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

/-- `adrp xN, sym; add xN, xN, :lo12:sym` (adjacent, relaxed by the linker or not) puts
`sym + addend` into `xN`. -/
theorem adrp_add {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) {off : Nat} {r1 r2 : RelocEntry}
    (h1 : T.relocAt? off = some r1) (h2 : T.relocAt? (off + 4) = some r2)
    (hg : T.relaxableAt off = true) {n : BitVec 5} {w1 w2 : BitVec 32}
    (hw1 : T.wordAt off = w1) (hw2 : T.wordAt (off + 4) = w2) (hrd : w1.extractLsb' 0 5 = n)
    {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
    (hCL : (P pl ex).CodeLoaded m)
    (h : Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 (off + 8))
      (upd r n (T.target pl r1)) sp ps m v) Q) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 off) r sp ps m v) Q := by
  have hg' := hg
  unfold CodeBlock.relaxableAt at hg'
  rw [h1, h2] at hg'
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, hw1, hw2] at hg'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, es⟩, ea⟩, hA⟩, hB⟩, e12⟩, e51⟩, ne31⟩ := hg'
  obtain ⟨hn, rd2, rn2⟩ := adrp_regs e12 e51 ne31 hrd
  have cA : w1 &&& 0x9f000000#32 = 0x90000000#32 := by simpa [isAdrpWord] using hA
  have cB : w2 &&& 0xffc00000#32 = 0x91000000#32 := by simpa [isAddImm64Word] using hB
  obtain ⟨hal1, hlen1, hr1⟩ := reloc_range hP h1
  obtain ⟨hal2, hlen2, _⟩ := reloc_range hP h2
  have ht1 := relocTarget_nonbranch pl off r1 (by rw [k1]; decide) (by rw [k1]; decide)
  have ht2 := relocTarget_nonbranch pl (off + 4) r2 (by rw [k2]; decide) (by rw [k2]; decide)
  have tt : T.target pl r2 = T.target pl r1 := by unfold CodeBlock.target; rw [es, ea]
  have hnu1 : T.undefWeakBranch pl r1 = false := undefWeakBranch_nonbranch pl r1 (by rw [k1]; decide)
  have hnu2 : T.undefWeakBranch pl r2 = false := undefWeakBranch_nonbranch pl r2 (by rw [k2]; decide)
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
  have hnr2 : T.relaxedAt pl (off + 4) = false := by
    unfold CodeBlock.relaxedAt CodeBlock.relaxableAt
    rw [h2]
    split
    · rename_i q1 q2 e1 e2
      cases e1
      simp [k2]
    · rfl
  have hrx : T.relaxedAt pl off = pl.relax off := by
    unfold CodeBlock.relaxedAt; rw [hg]; rfl
  have g1 : r1.kind.isGotOrTlsIe = false := by rw [k1]; rfl
  have g2 : r2.kind.isGotOrTlsIe = false := by rw [k2]; rfl
  have pw1 : T.patchedWord pl off = if pl.relax off then nopWord
      else adrpWord w1 (pl.base + BitVec.ofNat 64 off) (T.target pl r1) := by
    unfold CodeBlock.patchedWord
    rw [h1]
    simp only [hrx, hprev, g1, hnu1, ht1, hw1, Bool.false_and, Bool.false_eq_true, if_false]
    rw [k1]; rfl
  have pw2 : T.patchedWord pl (off + 4) = if pl.relax off then
        adrWord (adrTemplate w2) (pl.base + BitVec.ofNat 64 (off + 4)) (T.target pl r1)
      else lo12Word 0 w2 (T.target pl r1) := by
    unfold CodeBlock.patchedWord
    rw [h2]
    have e4 : off + 4 - 4 = off := by omega
    have d4 : decide (4 ≤ off + 4) = true := by simp
    simp only [hnr2, e4, d4, hrx, g2, hnu2, ht2, tt, hw2, Bool.false_and, Bool.true_and,
      Bool.false_eq_true, if_false]
    rw [k2]; rfl
  have f1 := fetch_word hP hCL hal1 hlen1
  have f2 := fetch_word hP hCL hal2 hlen2
  rw [pw1] at f1
  rw [pw2] at f2
  cases hx : pl.relax off
  · simp only [hx, Bool.false_eq_true, if_false] at f1 f2
    rw [ht1, k1] at hr1
    rw [decode_adrp cA hr1, hrd, fromZR_ne hn] at f1
    rw [decode_addLo12 cB, rd2, rn2, fromSP_ne hn] at f2
    refine Reach.mk hrun f1 ?_
    rw [ex_adr _ _ _ _ _ _ _ _ _ _ hn, if_pos rfl, pc4]
    refine Reach.mk hrun f2 ?_
    rw [ex_add_imm _ _ hn hn, upd_upd, upd_same, pc4]
    have e : pageOf (pl.base + BitVec.ofNat 64 off) +
        (pageOf (T.target pl r1) - pageOf (pl.base + BitVec.ofNat 64 off)) +
        ((T.target pl r1).extractLsb' 0 12).zeroExtend 64 = T.target pl r1 := by
      rw [BitVec.add_comm (pageOf _), BitVec.sub_add_cancel]
      exact page_add_lo _
    rw [e]
    exact h
  · simp only [hx, if_true] at f1 f2
    have hr2 : AdrInRange (pl.base + BitVec.ofNat 64 (off + 4)) (T.target pl r1) := by
      have := (textPlaceable hP).relaxed_ok off r2 (by rw [← hrx] at hx; exact hx) h2
      rwa [tt] at this
    rw [decode_nopWord] at f1
    rw [decode_adrRelaxed _ hr2, rd2, fromZR_ne hn] at f2
    refine Reach.mk hrun f1 ?_
    rw [ex_nop, pc4]
    refine Reach.mk hrun f2 ?_
    rw [ex_adr _ _ _ _ _ _ _ _ _ _ hn, if_neg (by decide), pc4,
      BitVec.add_comm (pl.base + _), BitVec.sub_add_cancel]
    exact h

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

theorem add_add_ofNat (a : BitVec 64) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-! ## Writing -/

/-- `bs` with `new` written over it at offset `off`. -/
def splice (bs : List (BitVec 8)) (off : Nat) (new : List (BitVec 8)) : List (BitVec 8) :=
  bs.take off ++ new ++ bs.drop (off + new.length)

theorem splice_length (bs new : List (BitVec 8)) (off : Nat) (h : off + new.length ≤ bs.length) :
    (splice bs off new).length = bs.length := by
  simp [splice]; omega

/-- A 64-bit store at offset `off` of owned bytes. -/
theorem sat_write64' {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) (off : Nat) (h : off + 8 ≤ bs.length) (w : BitVec 64) :
    m.canWrite (a + BitVec.ofNat 64 off) 8 = true ∧
    m.write64 (a + BitVec.ofNat 64 off) w ⊨ (a ↦ₛ splice bs off (unpack64 w)) ∗ F := by
  have e1 : (a ↦ₛ bs) = (a ↦ₛ bs.take off) ∗
      (((a + BitVec.ofNat 64 off) ↦ₛ (bs.drop off).take 8) ∗
        ((a + BitVec.ofNat 64 (off + 8)) ↦ₛ bs.drop (off + 8))) := by
    rw [pointsToBytes_split a bs off (by omega),
      pointsToBytes_split _ (bs.drop off) 8 (by simp; omega), List.drop_drop, add_add_ofNat]
  have lmid : ((bs.drop off).take 8).length = 8 := by simp; omega
  have conv : ∀ l : List (BitVec 8), l.length = 8 → ∃ v : BitVec 64, unpack64 v = l := by
    intro l hl
    match l, hl with
    | [b0, b1, b2, b3, b4, b5, b6, b7], _ =>
      refine ⟨b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0, ?_⟩
      simp only [unpack64, List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      · apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
        interval_cases i <;> simp
  obtain ⟨old, hold⟩ := conv _ lmid
  rw [e1, ← hold, ← pointsTo64_eq_bytes] at hs
  have hs' : m ⊨ ((a + BitVec.ofNat 64 off) ↦₆₄ old) ∗
      ((a ↦ₛ bs.take off) ∗ ((a + BitVec.ofNat 64 (off + 8)) ↦ₛ bs.drop (off + 8)) ∗ F) :=
    Satisfies.of_eq hs (by ac_rfl)
  refine ⟨(sat64_read hs').2.2, ?_⟩
  have hw := sat64_write hs' w
  have e : splice bs off (unpack64 w) = bs.take off ++ (unpack64 w ++ bs.drop (off + 8)) := by
    simp [splice]
  rw [e, pointsToBytes_append, pointsToBytes_append, ← pointsTo64_eq_bytes]
  have l1 : (bs.take off).length = off := by simp; omega
  rw [l1, add_add_ofNat, show off + (unpack64 w).length = off + 8 by simp]
  exact Satisfies.of_eq hw (by ac_rfl)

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

theorem publicOkAll_of {α : Type} {name : String} {spec : V2.Cpu → LibEnv → Spec α} (off : Nat)
    (hexp : name ∈ bsslAeadLib.exports)
    (hsym : lookup name bsslAeadText.symbols = some off)
    (hmem : name ∈ bsslAeadText.symbols.map Prod.fst)
    (h : codeOkAll (fun pl => pl.base + BitVec.ofNat 64 off) spec) :
    publicOkAll name spec :=
  ⟨hexp, internalOkAll_of off hsym hmem h⟩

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

/-- The general call rule: as `call_entry`, for a callee whose contract allows outcomes other than
a normal return (`allowOomWhen`, panics, exits); `hother` says the caller's goal accepts each. -/
theorem call_entry_gen {α : Type} {cpu : V2.Cpu} {p : Program} (spec : Spec α) {tgt : BitVec 64} (x : α)
    (hOk : V2.subroutine_ok V2.isa cpu p tgt spec)
    {sb : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop} (F : SepProp)
    (hrun : sb.status = .Running) (hal : sp &&& 0b1111#64 = 0#64) (hCL : p.CodeLoaded m)
    (hpres : ∀ sf, V2.Steps V2.isa cpu p (mkS sb tgt r sp ps m v) sf → p.CodeLoaded sf.mem)
    (hpre : m ⊨ spec.pre x (mkS sb tgt r sp ps m v) ∗ F)
    (hcont : ∀ sf : State, Ret p r sp v sf →
      (sf.mem ⊨ spec.post x (mkS sb tgt r sp ps m v) sf ∗ F) → Reach cpu p sf Q)
    (hother : ∀ sf : State, SubroutineOutcome spec x F (mkS sb tgt r sp ps m v) sf →
      sf.status ≠ .Running → Q sf) :
    Reach cpu p (mkS sb tgt r sp ps m v) Q := by
  have h := hOk x F (mkS sb tgt r sp ps m v) rfl hrun hpre (by simpa [State.spAligned] using hal)
  obtain ⟨sf, hsteps, hout⟩ := h hCL
  refine Reach.steps hsteps ?_
  rcases hout with ⟨⟨hpcf, hspf, hrunf⟩, ⟨_, hcs⟩, hpost⟩ | ⟨hs, ho⟩ | ⟨code, hs, ho⟩ | ⟨hs, ho⟩
  · have hn : SubroutineOutcome ({ pre := spec.pre, post := spec.post } : Spec α) x F
        (mkS sb tgt r sp ps m v) sf := Or.inl ⟨⟨hpcf, hspf, hrunf⟩, ⟨hspf, hcs⟩, hpost⟩
    obtain ⟨h1, h2⟩ := ret_of_outcome (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) hn
      (hpres sf hsteps)
    exact hcont sf h1 h2
  all_goals
    refine Reach.done (hother sf ?_ (by rw [hs]; simp))
  · exact Or.inr (Or.inl ⟨hs, ho⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨code, hs, ho⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hs, ho⟩))

/-- A call through a `codeOkAll` judgment (no bound on addresses). -/
theorem call_codeOkAll {α : Type} {cpu : V2.Cpu} {entry : Placement → BitVec 64}
    {spec : V2.Cpu → LibEnv → Spec α} (x : α)
    (hI : codeOkAll entry spec) {env : LibEnv} {ex : String → Option (State → State)}
    (hE : EnvOk cpu env ex)
    (hpan : ∀ x s s', (spec cpu env).onPanic x s s' = ⌜False⌝)
    (hexit : ∀ x c s s', (spec cpu env).onExit x c s s' = ⌜False⌝)
    (hoom : ∀ x s s', (spec cpu env).onOom x s s' = ⌜False⌝)
    {sb : State} {tgt : BitVec 64} (htgt : tgt = entry env.pl)
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop} (F : SepProp)
    (hrun : sb.status = .Running) (hal : sp &&& 0b1111#64 = 0#64)
    (hCL : (P env.pl ex).CodeLoaded m)
    (hpres : ∀ sf, V2.Steps V2.isa cpu (P env.pl ex) (mkS sb tgt r sp ps m v) sf →
      (P env.pl ex).CodeLoaded sf.mem)
    (hpre : m ⊨ ((spec cpu env).pre x (mkS sb tgt r sp ps m v) ∗ Lent env.pl) ∗ F)
    (hcont : ∀ sf : State, Ret (P env.pl ex) r sp v sf →
      (sf.mem ⊨ (spec cpu env).post x (mkS sb tgt r sp ps m v) sf ∗
        Lent env.pl ∗ F) → Reach cpu (P env.pl ex) sf Q) :
    Reach cpu (P env.pl ex) (mkS sb tgt r sp ps m v) Q := by
  have hOk := hI cpu env ex hE
  rw [← htgt] at hOk
  refine call_entry (withData env.pl (spec cpu env)) x hOk hpan hexit hoom F
    hrun hal hCL hpres (by simpa only [withData, Lent] using hpre)
    fun sf h1 h2 => ?_
  exact hcont sf h1 (Satisfies.of_eq h2 (by simp only [withData, Lent, sepConj_assoc]))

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

theorem calloc_hook (h : HooksOk env ex) : HookSat ex "calloc" (Libc.AllocLog.callocSpec env.A env.ea) := h.2.2.2.2.2.1
theorem free_hook (h : HooksOk env ex) : HookSat ex "free" (Libc.AllocLog.freeSpec env.A) := h.2.2.2.2.2.2.1

end

theorem extern_calloc : "calloc" ∈ bsslAeadText.externs := by rw [text_externs]; decide
theorem extern_free : "free" ∈ bsslAeadText.externs := by rw [text_externs]; decide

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
namespace AeadNoLeaksTl.Frozen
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

end AeadNoLeaksTl.Frozen
end

section
/-! # Rules shared by the error and allocation layer proofs: 32-bit memory, `ldst32` and
non-adjacent GOT relocations, a few instructions, and calls to functions that may end the process
for lack of memory. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksTl

open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl
open AeadNoLeaksFw VerifiedLibraries.Musl

variable {cpu : V2.Cpu}

theorem steps_cl {p : Program} {s sf : State} (h : V2.Steps V2.isa cpu p s sf)
    (hL : p.CodeLoaded s.mem) : p.CodeLoaded sf.mem := Frozen.steps_cl h p hL

/-! ## 32-bit points-to -/

def unpack32 (v : BitVec 32) : List (BitVec 8) :=
  [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8]

@[simp] theorem unpack32_length (v : BitVec 32) : (unpack32 v).length = 4 := rfl

theorem pointsTo32_eq_bytes (a : BitVec 64) (v : BitVec 32) :
    (a ↦₃₂ v) = (a ↦ₛ unpack32 v) := by
  simp only [pointsTo32, unpack32, pointsToBytes_cons, pointsToBytes_nil, sepConj_emp,
    BitVec.add_zero]
  have h2 : a + 1#64 + 1#64 = a + 2#64 := by bv_omega
  have h3 : a + 2#64 + 1#64 = a + 3#64 := by bv_omega
  rw [h2, h3]

theorem concat4_extract (v : BitVec 32) :
    v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

theorem word_of_list4 (l : List (BitVec 8)) (hl : l.length = 4) : ∃ v : BitVec 32, unpack32 v = l := by
  match l, hl with
  | [b0, b1, b2, b3], _ =>
    refine ⟨b3 ++ b2 ++ b1 ++ b0, ?_⟩
    simp only [unpack32, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
      interval_cases i <;> simp

theorem sat32_byte {m : Memory} {a : BitVec 64} {v : BitVec 32} {F : SepProp}
    (hs : m ⊨ (a ↦₃₂ v) ∗ F) (i : Nat) (hi : i < 4) :
    m.read8 (a + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8 ∧
      m.perm (a + BitVec.ofNat 64 i) = some Perm.rw ∧
      m.isLazyFree (a + BitVec.ofNat 64 i) = false := by
  rw [pointsTo32_eq_bytes] at hs
  have := sat_bytes_read hs i (by simp; omega)
  have e : (unpack32 v)[i]'(by simp; omega) = v.extractLsb' (8 * i) 8 := by
    interval_cases i <;> rfl
  rwa [e] at this

theorem sat32_read {m : Memory} {a : BitVec 64} {v : BitVec 32} {F : SepProp}
    (hs : m ⊨ (a ↦₃₂ v) ∗ F) : m.read32 a = v ∧ m.canRead a 4 = true ∧ m.canWrite a 4 = true := by
  refine ⟨?_, canRead_of (fun i hi => ?_), canWrite_of (fun i hi => (sat32_byte hs i hi).2.1)⟩
  · have h0 := (sat32_byte hs 0 (by omega)).1
    have h1 := (sat32_byte hs 1 (by omega)).1
    have h2 := (sat32_byte hs 2 (by omega)).1
    have h3 := (sat32_byte hs 3 (by omega)).1
    simp only [BitVec.ofNat_eq_ofNat, Nat.reduceMul, BitVec.add_zero] at h0 h1 h2 h3
    simp only [Memory.read32, BitVec.add_zero]
    rw [h0, h1, h2, h3]
    exact concat4_extract v
  · have := sat32_byte hs i hi
    rw [this.2.1]; exact ⟨rfl, this.2.2⟩

/-! ## Regions -/

theorem sat_region_bytes {m : Memory} {a : BitVec 64} {n : Nat} {F : SepProp} (hn : n < 2 ^ 64)
    (hs : m ⊨ memRegion a n ∗ F) : ∃ bs : List (BitVec 8), bs.length = n ∧ m ⊨ (a ↦ₛ bs) ∗ F := by
  have h := sat_sep_mono hs (memRegion_entails_bytes a n hn)
  rw [sepExists_sepConj, sat_sepExists] at h
  obtain ⟨bs, h⟩ := h
  rw [sepConj_assoc, sat_pure_sep] at h
  exact ⟨bs, h.1, h.2⟩

theorem sat_bytes_region {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp} (n : Nat)
    (hn : bs.length = n) (hs : m ⊨ (a ↦ₛ bs) ∗ F) : m ⊨ memRegion a n ∗ F :=
  hn ▸ sat_sep_mono hs (bytes_entails_memRegion a bs)

/-- Split `n + k` bytes of a region. -/
theorem sat_split {m : Memory} {a : BitVec 64} (n k : Nat) (hnk : n + k < 2 ^ 64) {F : SepProp}
    (hs : m ⊨ memRegion a (n + k) ∗ F) :
    m ⊨ memRegion a n ∗ memRegion (a + BitVec.ofNat 64 n) k ∗ F :=
  Satisfies.of_eq (sat_sep_mono hs (memRegion_split a n k hnk)) (by rw [sepConj_assoc])

/-- Join two adjacent regions. -/
theorem sat_merge {m : Memory} {a b : BitVec 64} {n k : Nat} {F : SepProp}
    (hb : b = a + BitVec.ofNat 64 n) (hn : n < 2 ^ 64) (hk : k < 2 ^ 64)
    (hs : m ⊨ memRegion a n ∗ memRegion b k ∗ F) : m ⊨ memRegion a (n + k) ∗ F :=
  sat_sep_mono (Satisfies.of_eq hs (by rw [sepConj_assoc])) (memRegion_merge a b n k hb hn hk)

/-- The first 8 bytes of a region as a 64-bit cell. -/
theorem sat_cell {m : Memory} {a : BitVec 64} {F : SepProp} (hs : m ⊨ memRegion a 8 ∗ F) :
    ∃ v : BitVec 64, m ⊨ (a ↦₆₄ v) ∗ F := by
  obtain ⟨bs, hl, h⟩ := sat_region_bytes (by omega) hs
  have : ∃ v : BitVec 64, unpack64 v = bs := by
    match bs, hl with
    | [b0, b1, b2, b3, b4, b5, b6, b7], _ =>
      refine ⟨b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0, ?_⟩
      simp only [unpack64, List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      · apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
        interval_cases i <;> simp
  obtain ⟨v, rfl⟩ := this
  exact ⟨v, by rw [pointsTo64_eq_bytes]; exact h⟩

theorem sat_cell_region {m : Memory} {a v : BitVec 64} {F : SepProp} (hs : m ⊨ (a ↦₆₄ v) ∗ F) :
    m ⊨ memRegion a 8 ∗ F := by
  rw [pointsTo64_eq_bytes] at hs
  exact sat_bytes_region 8 rfl hs

/-- Two 8-byte cells at `a` and `a + 8`. -/
theorem sat_cells2 {m : Memory} {a : BitVec 64} {F : SepProp} (hs : m ⊨ memRegion a 16 ∗ F) :
    ∃ v0 v1 : BitVec 64, m ⊨ (a ↦₆₄ v0) ∗ ((a + 8#64) ↦₆₄ v1) ∗ F := by
  have h := sat_split (n := 8) (k := 8) (by omega) hs
  obtain ⟨v0, h⟩ := sat_cell h
  have h' : m ⊨ memRegion (a + 8#64) 8 ∗ ((a ↦₆₄ v0) ∗ F) := Satisfies.of_eq h (by
    rw [show BitVec.ofNat 64 8 = 8#64 from rfl]; ac_rfl)
  obtain ⟨v1, h'⟩ := sat_cell h'
  exact ⟨v0, v1, Satisfies.of_eq h' (by ac_rfl)⟩

theorem sat_cells2_region {m : Memory} {a v0 v1 : BitVec 64} {F : SepProp}
    (hs : m ⊨ (a ↦₆₄ v0) ∗ ((a + 8#64) ↦₆₄ v1) ∗ F) : m ⊨ memRegion a 16 ∗ F := by
  have h1 := sat_cell_region hs
  have h2 : m ⊨ ((a + 8#64) ↦₆₄ v1) ∗ (memRegion a 8 ∗ F) := Satisfies.of_eq h1 (by ac_rfl)
  have h3 := sat_cell_region h2
  exact sat_merge (n := 8) (k := 8) rfl (by omega) (by omega) (Satisfies.of_eq h3 (by ac_rfl))

/-! ## `ldr w` / `str w` against `:lo12:` -/

section reloc
variable {pl : Placement} {ex : String → Option (State → State)} {m : Memory}

end reloc

/-! ## Instructions -/

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_ldr32_gpr (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hr : m.canRead (r n + off) 4 = true) :
    execInstWithSvc svc (.ldr .W32 .W32 false (.gpr t) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r t ((m.read32 (r n + off)).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ht, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_str32_gpr (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hw : m.canWrite (r n + off) 4 = true) :
    execInstWithSvc svc (.str .W32 (.gpr t) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write32 (r n + off) ((r t).truncate 32)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw, ht, hn,
    Memory.writeSized, AddrMode.baseReg]

end exec

/-! ## Calls to hooks that may end the process for lack of memory -/

/-- As `hook_entry`, for a hook whose contract allows ending the process (`hother` says the caller's
goal accepts that). -/
theorem hook_entry_gen {α : Type} {pl : Placement} {ex : String → Option (State → State)}
    (hL : Link.PlacedLib.LinkOk bsslAeadLib pl ex) {e : String} (he : e ∈ bsslAeadText.externs)
    (spec : Spec α) (x : α) (hs : HookSat ex e spec)
    {sb : State} {tgt : BitVec 64} (htgt : tgt = pl.ρ e)
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop} (F : SepProp)
    (hrun : sb.status = .Running) (hal : sp &&& 0b1111#64 = 0#64)
    (hCL : (P pl ex).CodeLoaded m)
    (hpre : m ⊨ spec.pre x (mkS sb tgt r sp ps m v) ∗ F)
    (hcont : ∀ sf : State, Ret (P pl ex) r sp v sf →
      (sf.mem ⊨ spec.post x (mkS sb tgt r sp ps m v) sf ∗ F) → Reach cpu (P pl ex) sf Q)
    (hother : ∀ sf : State, SubroutineOutcome spec x F (mkS sb tgt r sp ps m v) sf →
      sf.status ≠ .Running → Q sf) :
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
  have hcl := codeLoaded_steps hst1 hCL
  rcases hout with ⟨⟨hpcf, hspf, hrunf⟩, ⟨_, hcs⟩, hpost⟩ | ⟨hs', ho⟩ | ⟨code, hs', ho⟩ | ⟨hs', ho⟩
  · have hn : SubroutineOutcome ({ pre := spec.pre, post := spec.post } : Spec α) x F
        (mkS sb tgt r sp ps m v) (f (mkS sb tgt r sp ps m v)) :=
      Or.inl ⟨⟨hpcf, hspf, hrunf⟩, ⟨hspf, hcs⟩, hpost⟩
    obtain ⟨h1, h2⟩ := ret_of_outcome (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) hn hcl
    exact hcont _ h1 h2
  all_goals
    refine Reach.done (hother _ ?_ (by rw [hs']; simp))
  · exact Or.inr (Or.inl ⟨hs', ho⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨code, hs', ho⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hs', ho⟩))

end AeadNoLeaksTl
end

section
set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksTl

open Arm64 Arm64.Obj AeadNoLeaksFw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl

theorem sl_err : Slice 4792 [0xa9bd7bfd#32, 0x2a1f03e0#32, 0xa90157f6#32, 0x910003fd#32, 0xa9024ff4#32, 0x94000000#32, 0xaa0003f3#32, 0xb4000200#32, 0xb9418668#32, 0xb9418269#32, 0x6b09011f#32, 0x540002e0#32, 0x11000508#32, 0x12000d15#32, 0x52800308#32, 0x9ba84eb6#32, 0xf94006c0#32, 0xb94012d4#32, 0x94000000#32, 0xa9007edf#32, 0xf9000adf#32, 0xb9018675#32, 0x1400000d#32, 0x52800020#32, 0x52803201#32, 0x94000000#32, 0xb4000100#32, 0xaa0003f3#32, 0x90000002#32, 0x91000042#32, 0x2a1f03e0#32, 0xaa1303e1#32, 0x94000000#32, 0x35fffce0#32, 0x2a1f03f4#32, 0x2a1403e0#32, 0xa9424ff4#32, 0xa94157f6#32, 0xa8c37bfd#32, 0xd65f03c0#32, 0xa9be7bfd#32, 0x2a1f03e0#32, 0xf9000bf3#32, 0x910003fd#32, 0x94000000#32, 0xaa0003f3#32, 0xb40008e0#32, 0xf9400660#32, 0x94000000#32, 0xf9401260#32, 0xa9007e7f#32, 0xf9000a7f#32, 0x94000000#32, 0xf9401e60#32, 0xa901fe7f#32, 0xf900167f#32, 0x94000000#32, 0xf9402a60#32, 0xa9037e7f#32, 0xf900227f#32, 0x94000000#32, 0xf9403660#32, 0xa904fe7f#32, 0xf9002e7f#32, 0x94000000#32, 0xf9404260#32, 0xa9067e7f#32, 0xf9003a7f#32, 0x94000000#32, 0xf9404e60#32, 0xa907fe7f#32, 0xf900467f#32, 0x94000000#32, 0xf9405a60#32, 0xa9097e7f#32, 0xf900527f#32, 0x94000000#32, 0xf9406660#32, 0xa90afe7f#32, 0xf9005e7f#32, 0x94000000#32, 0xf9407260#32, 0xa90c7e7f#32, 0xf9006a7f#32, 0x94000000#32, 0xf9407e60#32, 0xa90dfe7f#32, 0xf900767f#32, 0x94000000#32, 0xf9408a60#32, 0xa90f7e7f#32, 0xf900827f#32, 0x94000000#32, 0xf9409660#32, 0xa910fe7f#32, 0xf9008e7f#32, 0x94000000#32, 0xf940a260#32, 0xa9127e7f#32, 0xf9009a7f#32, 0x94000000#32, 0xf940ae60#32, 0xa913fe7f#32, 0xf900a67f#32, 0x94000000#32, 0xf940ba60#32, 0xa9157e7f#32, 0xf900b27f#32, 0x94000000#32, 0xf940c660#32, 0xa916fe7f#32, 0xf900be7f#32, 0x94000000#32, 0xa9187e7f#32, 0xf9400bf3#32, 0xa8c27bfd#32, 0xd65f03c0#32, 0x52800020#32, 0x52803201#32, 0x94000000#32, 0xb4ffff40#32, 0xaa0003f3#32, 0x90000002#32, 0x91000042#32, 0x2a1f03e0#32, 0xaa1303e1#32, 0x94000000#32, 0x35fff600#32, 0x17fffff2#32, 0xa9bc7bfd#32, 0xa90257f6#32, 0x2a0003f5#32, 0x2a1f03e0#32, 0xf9000bf7#32, 0x910003fd#32, 0x2a0203f6#32, 0xa9034ff4#32, 0x2a0403f3#32, 0xaa0303f4#32, 0x94000000#32, 0xaa0003f7#32, 0xb40003e0#32, 0x71000abf#32, 0x54000081#32, 0x35000076#32, 0x94000000#32, 0xb9400016#32, 0xb94182e8#32, 0xb94186ea#32, 0x11000509#32, 0x12000d29#32, 0x6b0a013f#32, 0xb90182e9#32, 0x54000081#32, 0x11000908#32, 0x12000d08#32, 0xb90186e8#32, 0x52800308#32, 0x9ba85d37#32, 0xf94006e0#32, 0x94000000#32, 0x12002ec8#32, 0xa900feff#32, 0x2a156108#32, 0xf90002f4#32, 0x79002af3#32, 0xb90012e8#32, 0xa9434ff4#32, 0xf9400bf7#32, 0xa94257f6#32, 0xa8c47bfd#32, 0xd65f03c0#32, 0x52800020#32, 0x52803201#32, 0x94000000#32, 0xb4ffff00#32, 0xaa0003f7#32, 0x90000002#32, 0x91000042#32, 0x2a1f03e0#32, 0xaa1703e1#32, 0x94000000#32, 0x35fffb00#32, 0x17fffff0#32, 0xb4000980#32, 0xa9be7bfd#32, 0xf9400408#32, 0xf9000bf3#32, 0xaa0003f3#32, 0x910003fd#32, 0xaa0803e0#32, 0x94000000#32, 0xf9401260#32, 0xa9007e7f#32, 0xf9000a7f#32, 0x94000000#32, 0xf9401e60#32, 0xa901fe7f#32, 0xf900167f#32, 0x94000000#32, 0xf9402a60#32, 0xa9037e7f#32, 0xf900227f#32, 0x94000000#32, 0xf9403660#32, 0xa904fe7f#32, 0xf9002e7f#32, 0x94000000#32, 0xf9404260#32, 0xa9067e7f#32, 0xf9003a7f#32, 0x94000000#32, 0xf9404e60#32, 0xa907fe7f#32, 0xf900467f#32, 0x94000000#32, 0xf9405a60#32, 0xa9097e7f#32, 0xf900527f#32, 0x94000000#32, 0xf9406660#32, 0xa90afe7f#32, 0xf9005e7f#32, 0x94000000#32, 0xf9407260#32, 0xa90c7e7f#32, 0xf9006a7f#32, 0x94000000#32, 0xf9407e60#32, 0xa90dfe7f#32, 0xf900767f#32, 0x94000000#32, 0xf9408a60#32, 0xa90f7e7f#32, 0xf900827f#32, 0x94000000#32, 0xf9409660#32, 0xa910fe7f#32, 0xf9008e7f#32, 0x94000000#32, 0xf940a260#32, 0xa9127e7f#32, 0xf9009a7f#32, 0x94000000#32, 0xf940ae60#32, 0xa913fe7f#32, 0xf900a67f#32, 0x94000000#32, 0xf940ba60#32, 0xa9157e7f#32, 0xf900b27f#32, 0x94000000#32, 0xf940c660#32, 0xa916fe7f#32, 0xf900be7f#32, 0x94000000#32, 0xaa1303e0#32, 0xf9400bf3#32, 0xa8c27bfd#32, 0x14000000#32, 0xd65f03c0#32] := by
  unfold Slice; decide +kernel

theorem word_of {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (i off : Nat) {w : BitVec 32}
    (hw : W[i]? = some w) (h : off = F + 4 * i) : T.wordAt off = w := by
  obtain ⟨hi, hw'⟩ := List.getElem?_eq_some_iff.mp hw
  rw [h, wordAt_of_slice S i hi, hw']

theorem lk_0 : lookup "_ZN4bssl23CRYPTO_get_thread_localENS_19thread_local_data_tE" bsslAeadText.symbols = some 11336 := by
  decide +kernel

theorem lk_1 : lookup "free" bsslAeadText.symbols = none := by
  decide +kernel

theorem lk_2 : lookup "calloc" bsslAeadText.symbols = none := by
  decide +kernel

theorem lk_3 : lookup "_ZL14err_state_freePv [crypto_err_err_cc]" bsslAeadText.symbols = some 5528 := by
  decide +kernel

theorem lk_4 : lookup "_ZN4bssl23CRYPTO_set_thread_localENS_19thread_local_data_tEPvPFvS1_E" bsslAeadText.symbols = some 11484 := by
  decide +kernel

theorem bb_0 (off : Nat) : T.b2bNext? ⟨off, .call26, "_ZN4bssl23CRYPTO_get_thread_localENS_19thread_local_data_tE", 0, false⟩ = none :=
  (by decide +kernel : T.b2bNext? ⟨0, .call26, "_ZN4bssl23CRYPTO_get_thread_localENS_19thread_local_data_tE", 0, false⟩ = none)

theorem wk_0 : T.weakRefs.contains "_ZN4bssl23CRYPTO_get_thread_localENS_19thread_local_data_tE" = false := by decide +kernel

theorem bb_1 (off : Nat) : T.b2bNext? ⟨off, .call26, "free", 0, false⟩ = none :=
  (by decide +kernel : T.b2bNext? ⟨0, .call26, "free", 0, false⟩ = none)

theorem wk_1 : T.weakRefs.contains "free" = false := by decide +kernel

theorem bb_2 (off : Nat) : T.b2bNext? ⟨off, .call26, "calloc", 0, false⟩ = none :=
  (by decide +kernel : T.b2bNext? ⟨0, .call26, "calloc", 0, false⟩ = none)

theorem wk_2 : T.weakRefs.contains "calloc" = false := by decide +kernel

theorem bb_3 (off : Nat) : T.b2bNext? ⟨off, .call26, "_ZN4bssl23CRYPTO_set_thread_localENS_19thread_local_data_tEPvPFvS1_E", 0, false⟩ = none :=
  (by decide +kernel : T.b2bNext? ⟨0, .call26, "_ZN4bssl23CRYPTO_set_thread_localENS_19thread_local_data_tEPvPFvS1_E", 0, false⟩ = none)

theorem wk_3 : T.weakRefs.contains "_ZN4bssl23CRYPTO_set_thread_localENS_19thread_local_data_tEPvPFvS1_E" = false := by decide +kernel

theorem seg_4792 : (bsslAeadText.relocs.all fun r => decide (r.off < 4792 ∨ 4792 + 20 ≤ r.off)) = true := by
  decide +kernel

theorem seg_4816 : (bsslAeadText.relocs.all fun r => decide (r.off < 4816 ∨ 4816 + 48 ≤ r.off)) = true := by
  decide +kernel

theorem seg_4868 : (bsslAeadText.relocs.all fun r => decide (r.off < 4868 ∨ 4868 + 24 ≤ r.off)) = true := by
  decide +kernel

theorem seg_4896 : (bsslAeadText.relocs.all fun r => decide (r.off < 4896 ∨ 4896 + 8 ≤ r.off)) = true := by
  decide +kernel

theorem seg_4912 : (bsslAeadText.relocs.all fun r => decide (r.off < 4912 ∨ 4912 + 8 ≤ r.off)) = true := by
  decide +kernel

theorem seg_4924 : (bsslAeadText.relocs.all fun r => decide (r.off < 4924 ∨ 4924 + 44 ≤ r.off)) = true := by
  decide +kernel

theorem seg_4972 : (bsslAeadText.relocs.all fun r => decide (r.off < 4972 ∨ 4972 + 12 ≤ r.off)) = true := by
  decide +kernel

theorem seg_4988 : (bsslAeadText.relocs.all fun r => decide (r.off < 4988 ∨ 4988 + 12 ≤ r.off)) = true := by
  decide +kernel

theorem seg_5004 : (bsslAeadText.relocs.all fun r => decide (r.off < 5004 ∨ 5004 + 12 ≤ r.off)) = true := by
  decide +kernel

theorem seg_5020 : (bsslAeadText.relocs.all fun r => decide (r.off < 5020 ∨ 5020 + 12 ≤ r.off)) = true := by
  decide +kernel

theorem seg_5036 : (bsslAeadText.relocs.all fun r => decide (r.off < 5036 ∨ 5036 + 12 ≤ r.off)) = true := by
  decide +kernel

theorem seg_5052 : (bsslAeadText.relocs.all fun r => decide (r.off < 5052 ∨ 5052 + 12 ≤ r.off)) = true := by
  decide +kernel

theorem seg_5068 : (bsslAeadText.relocs.all fun r => decide (r.off < 5068 ∨ 5068 + 12 ≤ r.off)) = true := by
  decide +kernel

theorem seg_5084 : (bsslAeadText.relocs.all fun r => decide (r.off < 5084 ∨ 5084 + 12 ≤ r.off)) = true := by
  decide +kernel

theorem seg_5100 : (bsslAeadText.relocs.all fun r => decide (r.off < 5100 ∨ 5100 + 12 ≤ r.off)) = true := by
  decide +kernel

theorem seg_5116 : (bsslAeadText.relocs.all fun r => decide (r.off < 5116 ∨ 5116 + 12 ≤ r.off)) = true := by
  decide +kernel

theorem seg_5132 : (bsslAeadText.relocs.all fun r => decide (r.off < 5132 ∨ 5132 + 12 ≤ r.off)) = true := by
  decide +kernel

theorem seg_5148 : (bsslAeadText.relocs.all fun r => decide (r.off < 5148 ∨ 5148 + 12 ≤ r.off)) = true := by
  decide +kernel

theorem seg_5164 : (bsslAeadText.relocs.all fun r => decide (r.off < 5164 ∨ 5164 + 12 ≤ r.off)) = true := by
  decide +kernel

theorem seg_5180 : (bsslAeadText.relocs.all fun r => decide (r.off < 5180 ∨ 5180 + 12 ≤ r.off)) = true := by
  decide +kernel

theorem seg_5196 : (bsslAeadText.relocs.all fun r => decide (r.off < 5196 ∨ 5196 + 12 ≤ r.off)) = true := by
  decide +kernel

theorem seg_5212 : (bsslAeadText.relocs.all fun r => decide (r.off < 5212 ∨ 5212 + 12 ≤ r.off)) = true := by
  decide +kernel

theorem seg_5228 : (bsslAeadText.relocs.all fun r => decide (r.off < 5228 ∨ 5228 + 12 ≤ r.off)) = true := by
  decide +kernel

theorem seg_5244 : (bsslAeadText.relocs.all fun r => decide (r.off < 5244 ∨ 5244 + 24 ≤ r.off)) = true := by
  decide +kernel

theorem seg_5272 : (bsslAeadText.relocs.all fun r => decide (r.off < 5272 ∨ 5272 + 8 ≤ r.off)) = true := by
  decide +kernel

theorem seg_5288 : (bsslAeadText.relocs.all fun r => decide (r.off < 5288 ∨ 5288 + 8 ≤ r.off)) = true := by
  decide +kernel

theorem seg_5300 : (bsslAeadText.relocs.all fun r => decide (r.off < 5300 ∨ 5300 + 48 ≤ r.off)) = true := by
  decide +kernel

theorem c_4792 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 4792) =
      some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.gpr 0x1e#5) (Arm64.AddrMode.PreIndex (Arm64.Reg.sp) 0xffffffffffffffd0#64)) := by
  exact fetch_slice hP hCL sl_err 0 4792 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_4792 (by decide) (by decide)) (by rfl)

theorem c_4796 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 4796) =
      some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.ShiftType.LSL) 0) := by
  exact fetch_slice hP hCL sl_err 1 4796 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_4792 (by decide) (by decide)) (by rfl)

theorem c_4800 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 4800) =
      some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x16#5) (Arm64.Reg.gpr 0x15#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000010#64)) := by
  exact fetch_slice hP hCL sl_err 2 4800 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_4792 (by decide) (by decide)) (by rfl)

theorem c_4804 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 4804) =
      some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.sp) 0x000#12 false) := by
  exact fetch_slice hP hCL sl_err 3 4804 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_4792 (by decide) (by decide)) (by rfl)

theorem c_4808 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 4808) =
      some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x13#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000020#64)) := by
  exact fetch_slice hP hCL sl_err 4 4808 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_4792 (by decide) (by decide)) (by rfl)

theorem c_4812 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 4812) =
      some (.bl ((pl.base + BitVec.ofNat 64 11336) - (pl.base + BitVec.ofNat 64 4812))) := by
  have h : T.relocAt? 4812 = some ⟨4812, .call26, "_ZN4bssl23CRYPTO_get_thread_localENS_19thread_local_data_tE", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨4812, .call26, "_ZN4bssl23CRYPTO_get_thread_localENS_19thread_local_data_tE", 0, false⟩ = (pl.base + BitVec.ofNat 64 11336) :=
    target_symbol (o := 11336) rfl rfl lk_0
  have hw : T.wordAt 4812 = 0x94000000#32 := word_of sl_err 5 4812 (by rfl) (by decide)
  rw [fetch_bl hP hCL h rfl (bb_0 _) (wk_0) hw, ht]

theorem c_4816 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 4816) =
      some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x00#5) (Arm64.ShiftType.LSL) 0) := by
  exact fetch_slice hP hCL sl_err 6 4816 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_4816 (by decide) (by decide)) (by rfl)

theorem c_4820 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 4820) =
      some (Arm64.Instr.cbz (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x00#5) 0x0000000000000040#64) := by
  exact fetch_slice hP hCL sl_err 7 4820 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_4816 (by decide) (by decide)) (by rfl)

theorem c_4824 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 4824) =
      some (Arm64.Instr.ldr (Arm64.RegWidth.W32) (Arm64.MemWidth.W32) false (Arm64.Reg.gpr 0x08#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000184#64)) := by
  exact fetch_slice hP hCL sl_err 8 4824 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_4816 (by decide) (by decide)) (by rfl)

theorem c_4828 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 4828) =
      some (Arm64.Instr.ldr (Arm64.RegWidth.W32) (Arm64.MemWidth.W32) false (Arm64.Reg.gpr 0x09#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000180#64)) := by
  exact fetch_slice hP hCL sl_err 9 4828 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_4816 (by decide) (by decide)) (by rfl)

theorem c_4832 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 4832) =
      some (Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 0) := by
  exact fetch_slice hP hCL sl_err 10 4832 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_4816 (by decide) (by decide)) (by rfl)

theorem c_4836 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 4836) =
      some (Arm64.Instr.bCond (Arm64.CondCode.EQ) 0x000000000000005c#64) := by
  exact fetch_slice hP hCL sl_err 11 4836 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_4816 (by decide) (by decide)) (by rfl)

theorem c_4840 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 4840) =
      some (Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x08#5) 0x001#12 false) := by
  exact fetch_slice hP hCL sl_err 12 4840 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_4816 (by decide) (by decide)) (by rfl)

theorem c_4844 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 4844) =
      some (Arm64.Instr.logicalImm (Arm64.RegWidth.W32) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x08#5) 0x0000000f0000000f#64) := by
  exact fetch_slice hP hCL sl_err 13 4844 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_4816 (by decide) (by decide)) (by rfl)

theorem c_4848 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 4848) =
      some (Arm64.Instr.moveWide (Arm64.RegWidth.W32) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x08#5) 0x0018#16 0) := by
  exact fetch_slice hP hCL sl_err 14 4848 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_4816 (by decide) (by decide)) (by rfl)

theorem c_4852 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 4852) =
      some (Arm64.Instr.dataProc3 (Arm64.RegWidth.W64) (Arm64.DataProc3Op.UMADDL) (Arm64.Reg.gpr 0x16#5) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.gpr 0x13#5)) := by
  exact fetch_slice hP hCL sl_err 15 4852 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_4816 (by decide) (by decide)) (by rfl)

theorem c_4856 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 4856) =
      some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x00#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x16#5) 0x0000000000000008#64)) := by
  exact fetch_slice hP hCL sl_err 16 4856 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_4816 (by decide) (by decide)) (by rfl)

theorem c_4860 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 4860) =
      some (Arm64.Instr.ldr (Arm64.RegWidth.W32) (Arm64.MemWidth.W32) false (Arm64.Reg.gpr 0x14#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x16#5) 0x0000000000000010#64)) := by
  exact fetch_slice hP hCL sl_err 17 4860 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_4816 (by decide) (by decide)) (by rfl)

theorem c_4864 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 4864) =
      some (.bl ((pl.ρ "free") - (pl.base + BitVec.ofNat 64 4864))) := by
  have h : T.relocAt? 4864 = some ⟨4864, .call26, "free", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨4864, .call26, "free", 0, false⟩ = (pl.ρ "free") :=
    target_extern rfl rfl lk_1
  have hw : T.wordAt 4864 = 0x94000000#32 := word_of sl_err 18 4864 (by rfl) (by decide)
  rw [fetch_bl hP hCL h rfl (bb_1 _) (wk_1) hw, ht]

theorem c_4868 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 4868) =
      some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x16#5) 0x0000000000000000#64)) := by
  exact fetch_slice hP hCL sl_err 19 4868 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_4868 (by decide) (by decide)) (by rfl)

theorem c_4872 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 4872) =
      some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x16#5) 0x0000000000000010#64)) := by
  exact fetch_slice hP hCL sl_err 20 4872 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_4868 (by decide) (by decide)) (by rfl)

theorem c_4876 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 4876) =
      some (Arm64.Instr.str (Arm64.MemWidth.W32) (Arm64.Reg.gpr 0x15#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000184#64)) := by
  exact fetch_slice hP hCL sl_err 21 4876 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_4868 (by decide) (by decide)) (by rfl)

theorem c_4880 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 4880) =
      some (Arm64.Instr.b 0x0000000000000034#64) := by
  exact fetch_slice hP hCL sl_err 22 4880 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_4868 (by decide) (by decide)) (by rfl)

theorem c_4884 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 4884) =
      some (Arm64.Instr.moveWide (Arm64.RegWidth.W32) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x00#5) 0x0001#16 0) := by
  exact fetch_slice hP hCL sl_err 23 4884 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_4868 (by decide) (by decide)) (by rfl)

theorem c_4888 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 4888) =
      some (Arm64.Instr.moveWide (Arm64.RegWidth.W32) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x01#5) 0x0190#16 0) := by
  exact fetch_slice hP hCL sl_err 24 4888 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_4868 (by decide) (by decide)) (by rfl)

theorem c_4892 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 4892) =
      some (.bl ((pl.ρ "calloc") - (pl.base + BitVec.ofNat 64 4892))) := by
  have h : T.relocAt? 4892 = some ⟨4892, .call26, "calloc", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨4892, .call26, "calloc", 0, false⟩ = (pl.ρ "calloc") :=
    target_extern rfl rfl lk_2
  have hw : T.wordAt 4892 = 0x94000000#32 := word_of sl_err 25 4892 (by rfl) (by decide)
  rw [fetch_bl hP hCL h rfl (bb_2 _) (wk_2) hw, ht]

theorem c_4896 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 4896) =
      some (Arm64.Instr.cbz (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x00#5) 0x0000000000000020#64) := by
  exact fetch_slice hP hCL sl_err 26 4896 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_4896 (by decide) (by decide)) (by rfl)

theorem c_4900 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 4900) =
      some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x00#5) (Arm64.ShiftType.LSL) 0) := by
  exact fetch_slice hP hCL sl_err 27 4900 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_4896 (by decide) (by decide)) (by rfl)

theorem a_4904 {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
    (hCL : (P pl ex).CodeLoaded m)
    (h : Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 4912) (upd r 0x02#5 (pl.base + BitVec.ofNat 64 5528)) sp ps m v) Q) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 4904) r sp ps m v) Q := by
  have h1 : T.relocAt? 4904 = some ⟨4904, .adrpHi21, "_ZL14err_state_freePv [crypto_err_err_cc]", 0, false⟩ := by decide +kernel
  have h2 : T.relocAt? (4904 + 4) = some ⟨4908, .addLo12, "_ZL14err_state_freePv [crypto_err_err_cc]", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨4904, .adrpHi21, "_ZL14err_state_freePv [crypto_err_err_cc]", 0, false⟩ = (pl.base + BitVec.ofNat 64 5528) :=
    target_symbol (o := 5528) rfl rfl lk_3
  refine adrp_add (n := 0x02#5) (w1 := 0x90000002#32) (w2 := 0x91000042#32) hP h1 h2 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) hrun hCL ?_
  rw [ht]; exact h

theorem c_4912 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 4912) =
      some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.ShiftType.LSL) 0) := by
  exact fetch_slice hP hCL sl_err 30 4912 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_4912 (by decide) (by decide)) (by rfl)

theorem c_4916 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 4916) =
      some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x13#5) (Arm64.ShiftType.LSL) 0) := by
  exact fetch_slice hP hCL sl_err 31 4916 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_4912 (by decide) (by decide)) (by rfl)

theorem c_4920 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 4920) =
      some (.bl ((pl.base + BitVec.ofNat 64 11484) - (pl.base + BitVec.ofNat 64 4920))) := by
  have h : T.relocAt? 4920 = some ⟨4920, .call26, "_ZN4bssl23CRYPTO_set_thread_localENS_19thread_local_data_tEPvPFvS1_E", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨4920, .call26, "_ZN4bssl23CRYPTO_set_thread_localENS_19thread_local_data_tEPvPFvS1_E", 0, false⟩ = (pl.base + BitVec.ofNat 64 11484) :=
    target_symbol (o := 11484) rfl rfl lk_4
  have hw : T.wordAt 4920 = 0x94000000#32 := word_of sl_err 32 4920 (by rfl) (by decide)
  rw [fetch_bl hP hCL h rfl (bb_3 _) (wk_3) hw, ht]

theorem c_4924 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 4924) =
      some (Arm64.Instr.cbz (Arm64.RegWidth.W32) true (Arm64.Reg.gpr 0x00#5) 0xffffffffffffff9c#64) := by
  exact fetch_slice hP hCL sl_err 33 4924 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_4924 (by decide) (by decide)) (by rfl)

theorem c_4928 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 4928) =
      some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.ShiftType.LSL) 0) := by
  exact fetch_slice hP hCL sl_err 34 4928 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_4924 (by decide) (by decide)) (by rfl)

theorem c_4932 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 4932) =
      some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x14#5) (Arm64.ShiftType.LSL) 0) := by
  exact fetch_slice hP hCL sl_err 35 4932 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_4924 (by decide) (by decide)) (by rfl)

theorem c_4936 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 4936) =
      some (Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x13#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000020#64)) := by
  exact fetch_slice hP hCL sl_err 36 4936 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_4924 (by decide) (by decide)) (by rfl)

theorem c_4940 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 4940) =
      some (Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x16#5) (Arm64.Reg.gpr 0x15#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000010#64)) := by
  exact fetch_slice hP hCL sl_err 37 4940 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_4924 (by decide) (by decide)) (by rfl)

theorem c_4944 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 4944) =
      some (Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.gpr 0x1e#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.sp) 0x0000000000000030#64)) := by
  exact fetch_slice hP hCL sl_err 38 4944 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_4924 (by decide) (by decide)) (by rfl)

theorem c_4948 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 4948) =
      some (Arm64.Instr.ret (Arm64.Reg.gpr 0x1e#5)) := by
  exact fetch_slice hP hCL sl_err 39 4948 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_4924 (by decide) (by decide)) (by rfl)

theorem c_4952 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 4952) =
      some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.gpr 0x1e#5) (Arm64.AddrMode.PreIndex (Arm64.Reg.sp) 0xffffffffffffffe0#64)) := by
  exact fetch_slice hP hCL sl_err 40 4952 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_4924 (by decide) (by decide)) (by rfl)

theorem c_4956 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 4956) =
      some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.ShiftType.LSL) 0) := by
  exact fetch_slice hP hCL sl_err 41 4956 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_4924 (by decide) (by decide)) (by rfl)

theorem c_4960 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 4960) =
      some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.gpr 0x13#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000010#64)) := by
  exact fetch_slice hP hCL sl_err 42 4960 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_4924 (by decide) (by decide)) (by rfl)

theorem c_4964 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 4964) =
      some (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.sp) 0x000#12 false) := by
  exact fetch_slice hP hCL sl_err 43 4964 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_4924 (by decide) (by decide)) (by rfl)

theorem c_4968 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 4968) =
      some (.bl ((pl.base + BitVec.ofNat 64 11336) - (pl.base + BitVec.ofNat 64 4968))) := by
  have h : T.relocAt? 4968 = some ⟨4968, .call26, "_ZN4bssl23CRYPTO_get_thread_localENS_19thread_local_data_tE", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨4968, .call26, "_ZN4bssl23CRYPTO_get_thread_localENS_19thread_local_data_tE", 0, false⟩ = (pl.base + BitVec.ofNat 64 11336) :=
    target_symbol (o := 11336) rfl rfl lk_0
  have hw : T.wordAt 4968 = 0x94000000#32 := word_of sl_err 44 4968 (by rfl) (by decide)
  rw [fetch_bl hP hCL h rfl (bb_0 _) (wk_0) hw, ht]

theorem c_4972 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 4972) =
      some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x00#5) (Arm64.ShiftType.LSL) 0) := by
  exact fetch_slice hP hCL sl_err 45 4972 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_4972 (by decide) (by decide)) (by rfl)

theorem c_4976 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 4976) =
      some (Arm64.Instr.cbz (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x00#5) 0x000000000000011c#64) := by
  exact fetch_slice hP hCL sl_err 46 4976 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_4972 (by decide) (by decide)) (by rfl)

theorem c_4980 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 4980) =
      some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x00#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000008#64)) := by
  exact fetch_slice hP hCL sl_err 47 4980 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_4972 (by decide) (by decide)) (by rfl)

theorem c_4984 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 4984) =
      some (.bl ((pl.ρ "free") - (pl.base + BitVec.ofNat 64 4984))) := by
  have h : T.relocAt? 4984 = some ⟨4984, .call26, "free", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨4984, .call26, "free", 0, false⟩ = (pl.ρ "free") :=
    target_extern rfl rfl lk_1
  have hw : T.wordAt 4984 = 0x94000000#32 := word_of sl_err 48 4984 (by rfl) (by decide)
  rw [fetch_bl hP hCL h rfl (bb_1 _) (wk_1) hw, ht]

theorem c_4988 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 4988) =
      some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x00#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000020#64)) := by
  exact fetch_slice hP hCL sl_err 49 4988 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_4988 (by decide) (by decide)) (by rfl)

theorem c_4992 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 4992) =
      some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000000#64)) := by
  exact fetch_slice hP hCL sl_err 50 4992 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_4988 (by decide) (by decide)) (by rfl)

theorem c_4996 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 4996) =
      some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000010#64)) := by
  exact fetch_slice hP hCL sl_err 51 4996 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_4988 (by decide) (by decide)) (by rfl)

theorem c_5000 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5000) =
      some (.bl ((pl.ρ "free") - (pl.base + BitVec.ofNat 64 5000))) := by
  have h : T.relocAt? 5000 = some ⟨5000, .call26, "free", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨5000, .call26, "free", 0, false⟩ = (pl.ρ "free") :=
    target_extern rfl rfl lk_1
  have hw : T.wordAt 5000 = 0x94000000#32 := word_of sl_err 52 5000 (by rfl) (by decide)
  rw [fetch_bl hP hCL h rfl (bb_1 _) (wk_1) hw, ht]

theorem c_5004 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5004) =
      some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x00#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000038#64)) := by
  exact fetch_slice hP hCL sl_err 53 5004 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5004 (by decide) (by decide)) (by rfl)

theorem c_5008 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5008) =
      some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000018#64)) := by
  exact fetch_slice hP hCL sl_err 54 5008 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5004 (by decide) (by decide)) (by rfl)

theorem c_5012 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5012) =
      some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000028#64)) := by
  exact fetch_slice hP hCL sl_err 55 5012 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5004 (by decide) (by decide)) (by rfl)

theorem c_5016 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5016) =
      some (.bl ((pl.ρ "free") - (pl.base + BitVec.ofNat 64 5016))) := by
  have h : T.relocAt? 5016 = some ⟨5016, .call26, "free", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨5016, .call26, "free", 0, false⟩ = (pl.ρ "free") :=
    target_extern rfl rfl lk_1
  have hw : T.wordAt 5016 = 0x94000000#32 := word_of sl_err 56 5016 (by rfl) (by decide)
  rw [fetch_bl hP hCL h rfl (bb_1 _) (wk_1) hw, ht]

theorem c_5020 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5020) =
      some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x00#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000050#64)) := by
  exact fetch_slice hP hCL sl_err 57 5020 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5020 (by decide) (by decide)) (by rfl)

theorem c_5024 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5024) =
      some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000030#64)) := by
  exact fetch_slice hP hCL sl_err 58 5024 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5020 (by decide) (by decide)) (by rfl)

theorem c_5028 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5028) =
      some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000040#64)) := by
  exact fetch_slice hP hCL sl_err 59 5028 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5020 (by decide) (by decide)) (by rfl)

theorem c_5032 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5032) =
      some (.bl ((pl.ρ "free") - (pl.base + BitVec.ofNat 64 5032))) := by
  have h : T.relocAt? 5032 = some ⟨5032, .call26, "free", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨5032, .call26, "free", 0, false⟩ = (pl.ρ "free") :=
    target_extern rfl rfl lk_1
  have hw : T.wordAt 5032 = 0x94000000#32 := word_of sl_err 60 5032 (by rfl) (by decide)
  rw [fetch_bl hP hCL h rfl (bb_1 _) (wk_1) hw, ht]

theorem c_5036 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5036) =
      some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x00#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000068#64)) := by
  exact fetch_slice hP hCL sl_err 61 5036 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5036 (by decide) (by decide)) (by rfl)

theorem c_5040 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5040) =
      some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000048#64)) := by
  exact fetch_slice hP hCL sl_err 62 5040 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5036 (by decide) (by decide)) (by rfl)

theorem c_5044 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5044) =
      some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000058#64)) := by
  exact fetch_slice hP hCL sl_err 63 5044 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5036 (by decide) (by decide)) (by rfl)

theorem c_5048 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5048) =
      some (.bl ((pl.ρ "free") - (pl.base + BitVec.ofNat 64 5048))) := by
  have h : T.relocAt? 5048 = some ⟨5048, .call26, "free", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨5048, .call26, "free", 0, false⟩ = (pl.ρ "free") :=
    target_extern rfl rfl lk_1
  have hw : T.wordAt 5048 = 0x94000000#32 := word_of sl_err 64 5048 (by rfl) (by decide)
  rw [fetch_bl hP hCL h rfl (bb_1 _) (wk_1) hw, ht]

theorem c_5052 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5052) =
      some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x00#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000080#64)) := by
  exact fetch_slice hP hCL sl_err 65 5052 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5052 (by decide) (by decide)) (by rfl)

theorem c_5056 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5056) =
      some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000060#64)) := by
  exact fetch_slice hP hCL sl_err 66 5056 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5052 (by decide) (by decide)) (by rfl)

theorem c_5060 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5060) =
      some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000070#64)) := by
  exact fetch_slice hP hCL sl_err 67 5060 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5052 (by decide) (by decide)) (by rfl)

theorem c_5064 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5064) =
      some (.bl ((pl.ρ "free") - (pl.base + BitVec.ofNat 64 5064))) := by
  have h : T.relocAt? 5064 = some ⟨5064, .call26, "free", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨5064, .call26, "free", 0, false⟩ = (pl.ρ "free") :=
    target_extern rfl rfl lk_1
  have hw : T.wordAt 5064 = 0x94000000#32 := word_of sl_err 68 5064 (by rfl) (by decide)
  rw [fetch_bl hP hCL h rfl (bb_1 _) (wk_1) hw, ht]

theorem c_5068 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5068) =
      some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x00#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000098#64)) := by
  exact fetch_slice hP hCL sl_err 69 5068 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5068 (by decide) (by decide)) (by rfl)

theorem c_5072 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5072) =
      some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000078#64)) := by
  exact fetch_slice hP hCL sl_err 70 5072 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5068 (by decide) (by decide)) (by rfl)

theorem c_5076 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5076) =
      some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000088#64)) := by
  exact fetch_slice hP hCL sl_err 71 5076 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5068 (by decide) (by decide)) (by rfl)

theorem c_5080 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5080) =
      some (.bl ((pl.ρ "free") - (pl.base + BitVec.ofNat 64 5080))) := by
  have h : T.relocAt? 5080 = some ⟨5080, .call26, "free", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨5080, .call26, "free", 0, false⟩ = (pl.ρ "free") :=
    target_extern rfl rfl lk_1
  have hw : T.wordAt 5080 = 0x94000000#32 := word_of sl_err 72 5080 (by rfl) (by decide)
  rw [fetch_bl hP hCL h rfl (bb_1 _) (wk_1) hw, ht]

theorem c_5084 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5084) =
      some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x00#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x00000000000000b0#64)) := by
  exact fetch_slice hP hCL sl_err 73 5084 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5084 (by decide) (by decide)) (by rfl)

theorem c_5088 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5088) =
      some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000090#64)) := by
  exact fetch_slice hP hCL sl_err 74 5088 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5084 (by decide) (by decide)) (by rfl)

theorem c_5092 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5092) =
      some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x00000000000000a0#64)) := by
  exact fetch_slice hP hCL sl_err 75 5092 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5084 (by decide) (by decide)) (by rfl)

theorem c_5096 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5096) =
      some (.bl ((pl.ρ "free") - (pl.base + BitVec.ofNat 64 5096))) := by
  have h : T.relocAt? 5096 = some ⟨5096, .call26, "free", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨5096, .call26, "free", 0, false⟩ = (pl.ρ "free") :=
    target_extern rfl rfl lk_1
  have hw : T.wordAt 5096 = 0x94000000#32 := word_of sl_err 76 5096 (by rfl) (by decide)
  rw [fetch_bl hP hCL h rfl (bb_1 _) (wk_1) hw, ht]

theorem c_5100 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5100) =
      some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x00#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x00000000000000c8#64)) := by
  exact fetch_slice hP hCL sl_err 77 5100 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5100 (by decide) (by decide)) (by rfl)

theorem c_5104 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5104) =
      some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x00000000000000a8#64)) := by
  exact fetch_slice hP hCL sl_err 78 5104 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5100 (by decide) (by decide)) (by rfl)

theorem c_5108 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5108) =
      some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x00000000000000b8#64)) := by
  exact fetch_slice hP hCL sl_err 79 5108 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5100 (by decide) (by decide)) (by rfl)

theorem c_5112 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5112) =
      some (.bl ((pl.ρ "free") - (pl.base + BitVec.ofNat 64 5112))) := by
  have h : T.relocAt? 5112 = some ⟨5112, .call26, "free", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨5112, .call26, "free", 0, false⟩ = (pl.ρ "free") :=
    target_extern rfl rfl lk_1
  have hw : T.wordAt 5112 = 0x94000000#32 := word_of sl_err 80 5112 (by rfl) (by decide)
  rw [fetch_bl hP hCL h rfl (bb_1 _) (wk_1) hw, ht]

theorem c_5116 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5116) =
      some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x00#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x00000000000000e0#64)) := by
  exact fetch_slice hP hCL sl_err 81 5116 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5116 (by decide) (by decide)) (by rfl)

theorem c_5120 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5120) =
      some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x00000000000000c0#64)) := by
  exact fetch_slice hP hCL sl_err 82 5120 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5116 (by decide) (by decide)) (by rfl)

theorem c_5124 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5124) =
      some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x00000000000000d0#64)) := by
  exact fetch_slice hP hCL sl_err 83 5124 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5116 (by decide) (by decide)) (by rfl)

theorem c_5128 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5128) =
      some (.bl ((pl.ρ "free") - (pl.base + BitVec.ofNat 64 5128))) := by
  have h : T.relocAt? 5128 = some ⟨5128, .call26, "free", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨5128, .call26, "free", 0, false⟩ = (pl.ρ "free") :=
    target_extern rfl rfl lk_1
  have hw : T.wordAt 5128 = 0x94000000#32 := word_of sl_err 84 5128 (by rfl) (by decide)
  rw [fetch_bl hP hCL h rfl (bb_1 _) (wk_1) hw, ht]

theorem c_5132 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5132) =
      some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x00#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x00000000000000f8#64)) := by
  exact fetch_slice hP hCL sl_err 85 5132 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5132 (by decide) (by decide)) (by rfl)

theorem c_5136 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5136) =
      some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x00000000000000d8#64)) := by
  exact fetch_slice hP hCL sl_err 86 5136 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5132 (by decide) (by decide)) (by rfl)

theorem c_5140 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5140) =
      some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x00000000000000e8#64)) := by
  exact fetch_slice hP hCL sl_err 87 5140 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5132 (by decide) (by decide)) (by rfl)

theorem c_5144 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5144) =
      some (.bl ((pl.ρ "free") - (pl.base + BitVec.ofNat 64 5144))) := by
  have h : T.relocAt? 5144 = some ⟨5144, .call26, "free", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨5144, .call26, "free", 0, false⟩ = (pl.ρ "free") :=
    target_extern rfl rfl lk_1
  have hw : T.wordAt 5144 = 0x94000000#32 := word_of sl_err 88 5144 (by rfl) (by decide)
  rw [fetch_bl hP hCL h rfl (bb_1 _) (wk_1) hw, ht]

theorem c_5148 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5148) =
      some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x00#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000110#64)) := by
  exact fetch_slice hP hCL sl_err 89 5148 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5148 (by decide) (by decide)) (by rfl)

theorem c_5152 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5152) =
      some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x00000000000000f0#64)) := by
  exact fetch_slice hP hCL sl_err 90 5152 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5148 (by decide) (by decide)) (by rfl)

theorem c_5156 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5156) =
      some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000100#64)) := by
  exact fetch_slice hP hCL sl_err 91 5156 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5148 (by decide) (by decide)) (by rfl)

theorem c_5160 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5160) =
      some (.bl ((pl.ρ "free") - (pl.base + BitVec.ofNat 64 5160))) := by
  have h : T.relocAt? 5160 = some ⟨5160, .call26, "free", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨5160, .call26, "free", 0, false⟩ = (pl.ρ "free") :=
    target_extern rfl rfl lk_1
  have hw : T.wordAt 5160 = 0x94000000#32 := word_of sl_err 92 5160 (by rfl) (by decide)
  rw [fetch_bl hP hCL h rfl (bb_1 _) (wk_1) hw, ht]

theorem c_5164 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5164) =
      some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x00#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000128#64)) := by
  exact fetch_slice hP hCL sl_err 93 5164 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5164 (by decide) (by decide)) (by rfl)

theorem c_5168 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5168) =
      some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000108#64)) := by
  exact fetch_slice hP hCL sl_err 94 5168 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5164 (by decide) (by decide)) (by rfl)

theorem c_5172 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5172) =
      some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000118#64)) := by
  exact fetch_slice hP hCL sl_err 95 5172 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5164 (by decide) (by decide)) (by rfl)

theorem c_5176 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5176) =
      some (.bl ((pl.ρ "free") - (pl.base + BitVec.ofNat 64 5176))) := by
  have h : T.relocAt? 5176 = some ⟨5176, .call26, "free", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨5176, .call26, "free", 0, false⟩ = (pl.ρ "free") :=
    target_extern rfl rfl lk_1
  have hw : T.wordAt 5176 = 0x94000000#32 := word_of sl_err 96 5176 (by rfl) (by decide)
  rw [fetch_bl hP hCL h rfl (bb_1 _) (wk_1) hw, ht]

theorem c_5180 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5180) =
      some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x00#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000140#64)) := by
  exact fetch_slice hP hCL sl_err 97 5180 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5180 (by decide) (by decide)) (by rfl)

theorem c_5184 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5184) =
      some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000120#64)) := by
  exact fetch_slice hP hCL sl_err 98 5184 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5180 (by decide) (by decide)) (by rfl)

theorem c_5188 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5188) =
      some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000130#64)) := by
  exact fetch_slice hP hCL sl_err 99 5188 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5180 (by decide) (by decide)) (by rfl)

theorem c_5192 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5192) =
      some (.bl ((pl.ρ "free") - (pl.base + BitVec.ofNat 64 5192))) := by
  have h : T.relocAt? 5192 = some ⟨5192, .call26, "free", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨5192, .call26, "free", 0, false⟩ = (pl.ρ "free") :=
    target_extern rfl rfl lk_1
  have hw : T.wordAt 5192 = 0x94000000#32 := word_of sl_err 100 5192 (by rfl) (by decide)
  rw [fetch_bl hP hCL h rfl (bb_1 _) (wk_1) hw, ht]

theorem c_5196 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5196) =
      some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x00#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000158#64)) := by
  exact fetch_slice hP hCL sl_err 101 5196 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5196 (by decide) (by decide)) (by rfl)

theorem c_5200 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5200) =
      some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000138#64)) := by
  exact fetch_slice hP hCL sl_err 102 5200 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5196 (by decide) (by decide)) (by rfl)

theorem c_5204 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5204) =
      some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000148#64)) := by
  exact fetch_slice hP hCL sl_err 103 5204 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5196 (by decide) (by decide)) (by rfl)

theorem c_5208 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5208) =
      some (.bl ((pl.ρ "free") - (pl.base + BitVec.ofNat 64 5208))) := by
  have h : T.relocAt? 5208 = some ⟨5208, .call26, "free", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨5208, .call26, "free", 0, false⟩ = (pl.ρ "free") :=
    target_extern rfl rfl lk_1
  have hw : T.wordAt 5208 = 0x94000000#32 := word_of sl_err 104 5208 (by rfl) (by decide)
  rw [fetch_bl hP hCL h rfl (bb_1 _) (wk_1) hw, ht]

theorem c_5212 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5212) =
      some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x00#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000170#64)) := by
  exact fetch_slice hP hCL sl_err 105 5212 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5212 (by decide) (by decide)) (by rfl)

theorem c_5216 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5216) =
      some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000150#64)) := by
  exact fetch_slice hP hCL sl_err 106 5216 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5212 (by decide) (by decide)) (by rfl)

theorem c_5220 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5220) =
      some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000160#64)) := by
  exact fetch_slice hP hCL sl_err 107 5220 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5212 (by decide) (by decide)) (by rfl)

theorem c_5224 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5224) =
      some (.bl ((pl.ρ "free") - (pl.base + BitVec.ofNat 64 5224))) := by
  have h : T.relocAt? 5224 = some ⟨5224, .call26, "free", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨5224, .call26, "free", 0, false⟩ = (pl.ρ "free") :=
    target_extern rfl rfl lk_1
  have hw : T.wordAt 5224 = 0x94000000#32 := word_of sl_err 108 5224 (by rfl) (by decide)
  rw [fetch_bl hP hCL h rfl (bb_1 _) (wk_1) hw, ht]

theorem c_5228 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5228) =
      some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x00#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000188#64)) := by
  exact fetch_slice hP hCL sl_err 109 5228 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5228 (by decide) (by decide)) (by rfl)

theorem c_5232 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5232) =
      some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000168#64)) := by
  exact fetch_slice hP hCL sl_err 110 5232 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5228 (by decide) (by decide)) (by rfl)

theorem c_5236 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5236) =
      some (Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000178#64)) := by
  exact fetch_slice hP hCL sl_err 111 5236 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5228 (by decide) (by decide)) (by rfl)

theorem c_5240 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5240) =
      some (.bl ((pl.ρ "free") - (pl.base + BitVec.ofNat 64 5240))) := by
  have h : T.relocAt? 5240 = some ⟨5240, .call26, "free", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨5240, .call26, "free", 0, false⟩ = (pl.ρ "free") :=
    target_extern rfl rfl lk_1
  have hw : T.wordAt 5240 = 0x94000000#32 := word_of sl_err 112 5240 (by rfl) (by decide)
  rw [fetch_bl hP hCL h rfl (bb_1 _) (wk_1) hw, ht]

theorem c_5244 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5244) =
      some (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000180#64)) := by
  exact fetch_slice hP hCL sl_err 113 5244 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5244 (by decide) (by decide)) (by rfl)

theorem c_5248 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5248) =
      some (Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x13#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000010#64)) := by
  exact fetch_slice hP hCL sl_err 114 5248 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5244 (by decide) (by decide)) (by rfl)

theorem c_5252 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5252) =
      some (Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.gpr 0x1e#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.sp) 0x0000000000000020#64)) := by
  exact fetch_slice hP hCL sl_err 115 5252 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5244 (by decide) (by decide)) (by rfl)

theorem c_5256 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5256) =
      some (Arm64.Instr.ret (Arm64.Reg.gpr 0x1e#5)) := by
  exact fetch_slice hP hCL sl_err 116 5256 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5244 (by decide) (by decide)) (by rfl)

theorem c_5260 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5260) =
      some (Arm64.Instr.moveWide (Arm64.RegWidth.W32) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x00#5) 0x0001#16 0) := by
  exact fetch_slice hP hCL sl_err 117 5260 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5244 (by decide) (by decide)) (by rfl)

theorem c_5264 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5264) =
      some (Arm64.Instr.moveWide (Arm64.RegWidth.W32) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x01#5) 0x0190#16 0) := by
  exact fetch_slice hP hCL sl_err 118 5264 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5244 (by decide) (by decide)) (by rfl)

theorem c_5268 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5268) =
      some (.bl ((pl.ρ "calloc") - (pl.base + BitVec.ofNat 64 5268))) := by
  have h : T.relocAt? 5268 = some ⟨5268, .call26, "calloc", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨5268, .call26, "calloc", 0, false⟩ = (pl.ρ "calloc") :=
    target_extern rfl rfl lk_2
  have hw : T.wordAt 5268 = 0x94000000#32 := word_of sl_err 119 5268 (by rfl) (by decide)
  rw [fetch_bl hP hCL h rfl (bb_2 _) (wk_2) hw, ht]

theorem c_5272 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5272) =
      some (Arm64.Instr.cbz (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x00#5) 0xffffffffffffffe8#64) := by
  exact fetch_slice hP hCL sl_err 120 5272 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5272 (by decide) (by decide)) (by rfl)

theorem c_5276 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5276) =
      some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x00#5) (Arm64.ShiftType.LSL) 0) := by
  exact fetch_slice hP hCL sl_err 121 5276 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5272 (by decide) (by decide)) (by rfl)

theorem a_5280 {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
    (hCL : (P pl ex).CodeLoaded m)
    (h : Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 5288) (upd r 0x02#5 (pl.base + BitVec.ofNat 64 5528)) sp ps m v) Q) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 5280) r sp ps m v) Q := by
  have h1 : T.relocAt? 5280 = some ⟨5280, .adrpHi21, "_ZL14err_state_freePv [crypto_err_err_cc]", 0, false⟩ := by decide +kernel
  have h2 : T.relocAt? (5280 + 4) = some ⟨5284, .addLo12, "_ZL14err_state_freePv [crypto_err_err_cc]", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨5280, .adrpHi21, "_ZL14err_state_freePv [crypto_err_err_cc]", 0, false⟩ = (pl.base + BitVec.ofNat 64 5528) :=
    target_symbol (o := 5528) rfl rfl lk_3
  refine adrp_add (n := 0x02#5) (w1 := 0x90000002#32) (w2 := 0x91000042#32) hP h1 h2 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) hrun hCL ?_
  rw [ht]; exact h

theorem c_5288 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5288) =
      some (Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.ShiftType.LSL) 0) := by
  exact fetch_slice hP hCL sl_err 124 5288 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5288 (by decide) (by decide)) (by rfl)

theorem c_5292 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5292) =
      some (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x13#5) (Arm64.ShiftType.LSL) 0) := by
  exact fetch_slice hP hCL sl_err 125 5292 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5288 (by decide) (by decide)) (by rfl)

theorem c_5296 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5296) =
      some (.bl ((pl.base + BitVec.ofNat 64 11484) - (pl.base + BitVec.ofNat 64 5296))) := by
  have h : T.relocAt? 5296 = some ⟨5296, .call26, "_ZN4bssl23CRYPTO_set_thread_localENS_19thread_local_data_tEPvPFvS1_E", 0, false⟩ := by decide +kernel
  have ht : T.target pl ⟨5296, .call26, "_ZN4bssl23CRYPTO_set_thread_localENS_19thread_local_data_tEPvPFvS1_E", 0, false⟩ = (pl.base + BitVec.ofNat 64 11484) :=
    target_symbol (o := 11484) rfl rfl lk_4
  have hw : T.wordAt 5296 = 0x94000000#32 := word_of sl_err 126 5296 (by rfl) (by decide)
  rw [fetch_bl hP hCL h rfl (bb_3 _) (wk_3) hw, ht]

theorem c_5300 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5300) =
      some (Arm64.Instr.cbz (Arm64.RegWidth.W32) true (Arm64.Reg.gpr 0x00#5) 0xfffffffffffffec0#64) := by
  exact fetch_slice hP hCL sl_err 127 5300 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5300 (by decide) (by decide)) (by rfl)

theorem c_5304 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl) {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 5304) =
      some (Arm64.Instr.b 0xffffffffffffffc8#64) := by
  exact fetch_slice hP hCL sl_err 128 5304 (by rfl) ⟨by decide, by decide, by decide⟩
    (relocAt_none_of_range seg_5300 (by decide) (by decide)) (by rfl)

end AeadNoLeaksTl
end

section
/-! Instruction rules the shared library lacks, and calls with a maybe-reliable C library. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksTl

open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl
open AeadNoLeaksFw VerifiedLibraries.Musl

theorem zext32_eq_zero (x : BitVec 32) : BitVec.setWidth 64 x = 0#64 ↔ x = 0#32 := by
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this ⊢
    have := x.isLt
    omega
  · intro h; rw [h]; rfl

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_cbnz32 (t : BitVec 5) (ht : t ≠ 31#5) (off : BitVec 64) :
    execInstWithSvc svc (.cbz .W32 true (.gpr t) off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if (r t).truncate 32 = 0#32 then pc + 4#64 else pc + off) r sp ps m v := by
  by_cases h : (r t).truncate 32 = 0#32 <;>
    simp [execInstWithSvc, State.readReg, State.readReg32, zext32_eq_zero, ht, h] <;>
    simp_all [zext32_eq_zero]

theorem ex_mov32 (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W32 .ORR (.gpr d) .xzr (.gpr n) .LSL 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (((r n).truncate 32).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, execLogicalShift, evalLogical, State.readReg, State.writeReg, shiftVal,
    shift32, State.readReg32, hd, hn]

theorem ex_mov32_xzr (d : BitVec 5) (hd : d ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W32 .ORR (.gpr d) .xzr .xzr .LSL 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d 0#64) sp ps m v := by
  simp [execInstWithSvc, execLogicalShift, evalLogical, State.readReg, State.writeReg, shiftVal,
    shift32, State.readReg32, hd]

theorem ex_stp64_xzr (n : BitVec 5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hw1 : m.canWrite (r n + off) 8 = true) (hw2 : m.canWrite (r n + off + 8#64) 8 = true) :
    execInstWithSvc svc (.stp .W64 .xzr .xzr (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps ((m.write64 (r n + off) 0#64).write64 (r n + off + 8#64) 0#64) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw1, hw2, hn,
    Memory.writeSized, AddrMode.baseReg]

end exec

theorem cmp32_z (x y : BitVec 32) : (AddWithCarry32 x (~~~y) true).2.z = decide (x = y) := by
  have h : (AddWithCarry32 x (~~~y) true).1 = x - y := by
    simp only [AddWithCarry32, if_true]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add,
      BitVec.toNat_not, BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := x.isLt; have := y.isLt
    omega
  show ((AddWithCarry32 x (~~~y) true).1 == 0#32) = decide (x = y)
  rw [h, Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro e
    have := BitVec.sub_add_cancel x y
    rw [e] at this
    simpa using this.symm
  · intro e; rw [e, BitVec.sub_self]

/-! ## A hook that is either the plain contract or the reliable one -/

end AeadNoLeaksTl
end

section
/-! `thread_local_init` (`crypto/thread_pthread.cc`), text offset 11432. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksTl

open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl
open AeadNoLeaksFw VerifiedLibraries.Musl ProofLib

end AeadNoLeaksTl
end

section
/-! The thread-local layer of the calling thread, unfolded into phases, and the
`pthread_once(…, thread_local_init)` call that `CRYPTO_get_thread_local` and
`CRYPTO_set_thread_local` make. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksTl

open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl
open AeadNoLeaksFw VerifiedLibraries.Musl ProofLib

/-- `g_destructors`: slot 0 `NULL` or `err_state_free`, the latter whenever the thread has an error state. -/
def tlD (env : LibEnv) (o : TlBlocks) : SepProp :=
  ∃∗ d : BitVec 64, ⌜(d = 0#64 ∨ d = addr env.pl errFreeSym) ∧ (o.hasState = true → d = addr env.pl errFreeSym)⌝ ∗
    (env.pl.ρ destructorsSym ↦ₛ (leN 8 d.toNat ++ zeros 32))

/-- `g_destructors_lock`. -/
def tlL (env : LibEnv) : SepProp :=
  ∃∗ z : Bool, if z then env.pl.ρ lockSym ↦ₛ zeros 40 else env.T.mutexUnlocked (env.pl.ρ lockSym)

/-- The array and error state blocks of `o`. -/
def tlB (env : LibEnv) : TlBlocks → SepProp
  | .none => emp
  | .array a => Libc.AllocLog.blockWith env.A a (zeros arraySize)
  | .both a e => Libc.AllocLog.blockWith env.A a (leN 8 e.toNat ++ zeros 32) ∗ errState env.A e

/-- The once flag and the thread's blocks of `tlRest`, beyond `g_destructors` and its lock. -/
def tlMid (env : LibEnv) (o : TlBlocks) (made : Bool) : SepProp :=
  match o with
  | .none =>
    if made then env.T.onceDone (env.pl.ρ onceSym)
    else
      ∃∗ fresh : Bool,
        if fresh then (env.pl.ρ onceSym ↦ₛ zeros 4) ∗ env.T.keyFree
        else ⌜env.reliable = false⌝ ∗ env.T.onceDone (env.pl.ρ onceSym) ∗ env.T.keyFree
  | .array a =>
    ⌜made = true⌝ ∗ env.T.onceDone (env.pl.ρ onceSym) ∗ Libc.AllocLog.blockWith env.A a (zeros arraySize)
  | .both a e =>
    ⌜made = true⌝ ∗ env.T.onceDone (env.pl.ρ onceSym) ∗
      Libc.AllocLog.blockWith env.A a (leN 8 e.toNat ++ zeros 32) ∗ errState env.A e

theorem tlState_eq (env : LibEnv) (o : TlBlocks) :
    tlState env o = ∃∗ made : Bool, (tlD env o ∗ tlL env ∗ tlMid env o made) ∗ tsdView env o made := by
  unfold tlState tlRest tlD tlL tlMid
  rfl

inductive TlPhase where
  | fresh
  | noKey
  | key (k : BitVec 32)

/-- The phase-dependent part of `tlState`. -/
def tlP (env : LibEnv) (o : TlBlocks) (ph : TlPhase) : SepProp :=
  match ph with
  | .fresh =>
    ⌜o = .none⌝ ∗ (env.pl.ρ onceSym ↦ₛ zeros 4) ∗ (env.pl.ρ keyCreatedSym ↦₃₂ 0#32) ∗
      memRegion (env.pl.ρ keySym) 4 ∗ env.T.keyFree
  | .noKey =>
    ⌜env.reliable = false ∧ o = .none⌝ ∗ env.T.onceDone (env.pl.ρ onceSym) ∗
      (env.pl.ρ keyCreatedSym ↦₃₂ 0#32) ∗ memRegion (env.pl.ρ keySym) 4 ∗ env.T.keyFree
  | .key k =>
    env.T.onceDone (env.pl.ρ onceSym) ∗ (env.pl.ρ keyCreatedSym ↦₃₂ 1#32) ∗ (env.pl.ρ keySym ↦₃₂ k) ∗
      env.T.tsd k (addr env.pl tldSym) o.arrayAddr ∗ tlB env o

theorem sat_ex_front {m : Memory} {α : Type} {P : α → SepProp} {Q : SepProp}
    (h : m ⊨ (∃∗ x, P x) ∗ Q) : ∃ x, m ⊨ P x ∗ Q := by
  rw [sepExists_sepConj, sat_sepExists] at h; exact h

theorem tlState_unfold {env : LibEnv} {o : TlBlocks} {m : Memory} {F : SepProp}
    (h : m ⊨ tlState env o ∗ F) :
    ∃ ph : TlPhase, m ⊨ tlD env o ∗ tlL env ∗ tlP env o ph ∗ F := by
  rw [tlState_eq] at h
  obtain ⟨made, h⟩ := sat_ex_front h
  generalize tlD env o = D at h ⊢
  generalize tlL env = L at h ⊢
  cases made <;> cases o <;> simp only [tlMid, tsdView, TlBlocks.arrayAddr, Bool.false_eq_true, if_false,
    if_true, pure_sepConj_eq True trivial] at h
  · -- not made, no blocks
    obtain ⟨fresh, h2⟩ := sat_ex_front (Satisfies.of_eq h (Q := (∃∗ fresh : Bool, if fresh = true then
        (env.pl.ρ onceSym ↦ₛ zeros 4) ∗ env.T.keyFree
        else ⌜env.reliable = false⌝ ∗ env.T.onceDone (env.pl.ρ onceSym) ∗ env.T.keyFree) ∗
        (D ∗ L ∗ ((env.pl.ρ keyCreatedSym ↦₃₂ 0#32) ∗ memRegion (env.pl.ρ keySym) 4) ∗ F)) (by ac_rfl))
    cases fresh with
    | true =>
      refine ⟨.fresh, ?_⟩
      simp only [if_true] at h2
      refine Satisfies.of_eq ((sat_pure_sep (φ := TlBlocks.none = TlBlocks.none)).mpr ⟨rfl, h2⟩) ?_
      simp only [tlP]; ac_rfl
    | false =>
      simp only [Bool.false_eq_true, if_false] at h2
      have h3 : m ⊨ ⌜env.reliable = false⌝ ∗ (D ∗ L ∗ env.T.onceDone (env.pl.ρ onceSym) ∗ env.T.keyFree ∗
          ((env.pl.ρ keyCreatedSym ↦₃₂ 0#32) ∗ memRegion (env.pl.ρ keySym) 4) ∗ F) :=
        Satisfies.of_eq h2 (by ac_rfl)
      obtain ⟨hr, h4⟩ := sat_pure_sep.mp h3
      refine ⟨.noKey, ?_⟩
      refine Satisfies.of_eq ((sat_pure_sep (φ := env.reliable = false ∧ TlBlocks.none = TlBlocks.none)).mpr
        ⟨⟨hr, rfl⟩, h4⟩) ?_
      simp only [tlP]; ac_rfl
  · -- not made, array: impossible
    exfalso
    have h3 : m ⊨ ⌜False⌝ ∗ (D ∗ L ∗ ⌜TlBlocks.array _ = TlBlocks.none⌝ ∗ (env.pl.ρ keyCreatedSym ↦₃₂ 0#32) ∗
        memRegion (env.pl.ρ keySym) 4 ∗ env.T.onceDone (env.pl.ρ onceSym) ∗
        Libc.AllocLog.blockWith env.A _ (zeros arraySize) ∗ F) := Satisfies.of_eq h (by ac_rfl)
    exact (sat_pure_sep.mp h3).1
  · exfalso
    have h3 : m ⊨ ⌜False⌝ ∗ (D ∗ L ∗ ⌜TlBlocks.both _ _ = TlBlocks.none⌝ ∗ (env.pl.ρ keyCreatedSym ↦₃₂ 0#32) ∗
        memRegion (env.pl.ρ keySym) 4 ∗ env.T.onceDone (env.pl.ρ onceSym) ∗
        Libc.AllocLog.blockWith env.A _ (leN 8 (BitVec.toNat _) ++ zeros 32) ∗ errState env.A _ ∗ F) :=
      Satisfies.of_eq h (by ac_rfl)
    exact (sat_pure_sep.mp h3).1
  · obtain ⟨k, h2⟩ := sat_ex_front (Satisfies.of_eq h (Q := (∃∗ k : BitVec 32, (env.pl.ρ keySym ↦₃₂ k) ∗
        env.T.tsd k (addr env.pl tldSym) 0#64) ∗ (D ∗ L ∗ env.T.onceDone (env.pl.ρ onceSym) ∗
        (env.pl.ρ keyCreatedSym ↦₃₂ 1#32) ∗ F)) (by ac_rfl))
    exact ⟨.key k, Satisfies.of_eq h2 (by simp only [tlP, tlB, TlBlocks.arrayAddr, sepConj_emp]; ac_rfl)⟩
  · obtain ⟨k, h2⟩ := sat_ex_front (Satisfies.of_eq h (Q := (∃∗ k : BitVec 32, (env.pl.ρ keySym ↦₃₂ k) ∗
        env.T.tsd k (addr env.pl tldSym) _) ∗ (D ∗ L ∗ env.T.onceDone (env.pl.ρ onceSym) ∗
        Libc.AllocLog.blockWith env.A _ (zeros arraySize) ∗ (env.pl.ρ keyCreatedSym ↦₃₂ 1#32) ∗ F)) (by ac_rfl))
    exact ⟨.key k, Satisfies.of_eq h2 (by simp only [tlP, tlB, TlBlocks.arrayAddr]; ac_rfl)⟩
  · obtain ⟨k, h2⟩ := sat_ex_front (Satisfies.of_eq h (Q := (∃∗ k : BitVec 32, (env.pl.ρ keySym ↦₃₂ k) ∗
        env.T.tsd k (addr env.pl tldSym) _) ∗ (D ∗ L ∗ env.T.onceDone (env.pl.ρ onceSym) ∗
        Libc.AllocLog.blockWith env.A _ (leN 8 (BitVec.toNat _) ++ zeros 32) ∗ errState env.A _ ∗
        (env.pl.ρ keyCreatedSym ↦₃₂ 1#32) ∗ F)) (by ac_rfl))
    exact ⟨.key k, Satisfies.of_eq h2 (by simp only [tlP, tlB, TlBlocks.arrayAddr]; ac_rfl)⟩

theorem tlState_fold {env : LibEnv} {o : TlBlocks} {m : Memory} {F : SepProp} {ph : TlPhase}
    (hph : ph ≠ .fresh) (h : m ⊨ tlD env o ∗ tlL env ∗ tlP env o ph ∗ F) : m ⊨ tlState env o ∗ F := by
  rw [tlState_eq, sepExists_sepConj, sat_sepExists]
  generalize tlD env o = D at h ⊢
  generalize tlL env = L at h ⊢
  cases ph with
  | fresh => exact (hph rfl).elim
  | noKey =>
    refine ⟨false, ?_⟩
    simp only [tlP] at h
    have h2 : m ⊨ ⌜env.reliable = false ∧ o = TlBlocks.none⌝ ∗ (D ∗ L ∗ env.T.onceDone (env.pl.ρ onceSym) ∗
        (env.pl.ρ keyCreatedSym ↦₃₂ 0#32) ∗ memRegion (env.pl.ρ keySym) 4 ∗ env.T.keyFree ∗ F) :=
      Satisfies.of_eq h (by ac_rfl)
    obtain ⟨⟨hr, ho⟩, h3⟩ := sat_pure_sep.mp h2
    subst ho
    simp only [tlMid, tsdView, Bool.false_eq_true, if_false, pure_sepConj_eq True trivial]
    have h4 : m ⊨ (∃∗ fresh : Bool, if fresh = true then (env.pl.ρ onceSym ↦ₛ zeros 4) ∗ env.T.keyFree
        else ⌜env.reliable = false⌝ ∗ env.T.onceDone (env.pl.ρ onceSym) ∗ env.T.keyFree) ∗
        (D ∗ L ∗ ((env.pl.ρ keyCreatedSym ↦₃₂ 0#32) ∗ memRegion (env.pl.ρ keySym) 4) ∗ F) := by
      rw [sepExists_sepConj, sat_sepExists]
      refine ⟨false, ?_⟩
      simp only [Bool.false_eq_true, if_false]
      refine Satisfies.of_eq ((sat_pure_sep (φ := env.reliable = false)).mpr ⟨hr, h3⟩) (by ac_rfl)
    exact Satisfies.of_eq h4 (by ac_rfl)
  | key k =>
    refine ⟨true, ?_⟩
    simp only [tlP] at h
    rcases o with _ | a | ⟨a, e⟩ <;> simp only [tlMid, tsdView, TlBlocks.arrayAddr, tlB, if_true,
      pure_sepConj_eq True trivial, sepConj_emp] at h ⊢
    · have h2 : m ⊨ (∃∗ k' : BitVec 32, (env.pl.ρ keySym ↦₃₂ k') ∗ env.T.tsd k' (addr env.pl tldSym) 0#64) ∗
          (D ∗ L ∗ env.T.onceDone (env.pl.ρ onceSym) ∗ (env.pl.ρ keyCreatedSym ↦₃₂ 1#32) ∗ F) := by
        rw [sepExists_sepConj, sat_sepExists]
        exact ⟨k, Satisfies.of_eq h (by ac_rfl)⟩
      exact Satisfies.of_eq h2 (by ac_rfl)
    · have h2 : m ⊨ (∃∗ k' : BitVec 32, (env.pl.ρ keySym ↦₃₂ k') ∗ env.T.tsd k' (addr env.pl tldSym) a) ∗
          (D ∗ L ∗ env.T.onceDone (env.pl.ρ onceSym) ∗ Libc.AllocLog.blockWith env.A a (zeros arraySize) ∗
            (env.pl.ρ keyCreatedSym ↦₃₂ 1#32) ∗ F) := by
        rw [sepExists_sepConj, sat_sepExists]
        exact ⟨k, Satisfies.of_eq h (by ac_rfl)⟩
      exact Satisfies.of_eq h2 (by ac_rfl)
    · have h2 : m ⊨ (∃∗ k' : BitVec 32, (env.pl.ρ keySym ↦₃₂ k') ∗ env.T.tsd k' (addr env.pl tldSym) a) ∗
          (D ∗ L ∗ env.T.onceDone (env.pl.ρ onceSym) ∗
            Libc.AllocLog.blockWith env.A a (leN 8 e.toNat ++ zeros 32) ∗ errState env.A e ∗
            (env.pl.ρ keyCreatedSym ↦₃₂ 1#32) ∗ F) := by
        rw [sepExists_sepConj, sat_sepExists]
        exact ⟨k, Satisfies.of_eq h (by ac_rfl)⟩
      exact Satisfies.of_eq h2 (by ac_rfl)

variable {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}

end AeadNoLeaksTl
end

section
/-! `CRYPTO_get_thread_local` (text offset 11336). -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AeadNoLeaksTl

open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl
open AeadNoLeaksFw VerifiedLibraries.Musl ProofLib

theorem fr_get : fr "CRYPTO_get_thread_local" = 4128 := by decide

end AeadNoLeaksTl
end

section
/-! A `bl` to a hooked external function. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksTl

open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl
open AeadNoLeaksFw VerifiedLibraries.Musl ProofLib

variable {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}

/-- As `bl_hook`, for a hook that returns normally only. -/
theorem bl_hook' {α : Type} (hE : EnvOk cpu env ex) {e : String} (he : e ∈ bsslAeadText.externs)
    (spec : Spec α) (x : α) (hs : HookSat ex e spec)
    (hpan : ∀ x s s', spec.onPanic x s s' = ⌜False⌝)
    (hexit : ∀ x c s s', spec.onExit x c s s' = ⌜False⌝)
    (hoom : ∀ x s s', spec.onOom x s s' = ⌜False⌝)
    {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop} (F : SepProp)
    (hrun : s0.status = .Running)
    (hf : (P env.pl ex).fetchMem m pc = some (.bl (env.pl.ρ e - pc)))
    (hal : sp &&& 0b1111#64 = 0#64) (hCL : (P env.pl ex).CodeLoaded m)
    (hpre : m ⊨ spec.pre x (mkS s0 (env.pl.ρ e) (upd r 30#5 (pc + 4#64)) sp ps m v) ∗ F)
    (hcont : ∀ sf : State, sf.status = .Running → sf.pc = pc + 4#64 → sf.sp = sp → KeptRegs sf r →
      (∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
        (sf.vregs.regs k).truncate 64 = (v k).truncate 64) →
      (P env.pl ex).CodeLoaded sf.mem →
      (sf.mem ⊨ spec.post x (mkS s0 (env.pl.ρ e) (upd r 30#5 (pc + 4#64)) sp ps m v) sf ∗ F) →
      Reach cpu (P env.pl ex) sf Q) :
    Reach cpu (P env.pl ex) (mkS s0 pc r sp ps m v) Q := by
  refine Reach.mk hrun hf ?_
  rw [ex_bl, show ∀ a b : BitVec 64, a + (b - a) = b from fun a b => by bv_omega]
  refine hook_entry (linkOk hE) he spec x hs hpan hexit hoom rfl F hrun hal hCL hpre
    (fun sf hret hpost => ?_)
  refine hcont sf hret.running (by rw [hret.pc]; simp) hret.sp ?_ hret.vkept hret.code hpost
  intro k k1 k2
  rw [hret.kept k k1 k2, upd_apply, if_neg]
  intro e; subst e; simp at k2

end AeadNoLeaksTl
end

section
/-! Writing a doubleword inside a block held under `UserSpace.within`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksTl.W

open Arm64 ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl
open AeadNoLeaksFw ProofLib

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

theorem within_merge (P Q : SepProp) :
    UserSpace.within P ∗ UserSpace.within Q ⊢ UserSpace.within (P ∗ Q) := by
  intro h hh
  obtain ⟨h₁, h₂, hd, rfl, ⟨hp, o1⟩, ⟨hq, o2⟩⟩ := SepProp.holds_sepConj_iff.mp hh
  exact ⟨SepProp.holds_sepConj_iff.mpr ⟨h₁, h₂, hd, rfl, hp, hq⟩, heapOk_union.mpr ⟨o1, o2⟩⟩

theorem within_elim (P : SepProp) : UserSpace.within P ⊢ P := fun _ h => h.1

def Bnd (P : SepProp) : Prop := ∀ h : Heap, P.holds h → UserSpace.HeapOk h

theorem Bnd_sep {P Q : SepProp} (hp : Bnd P) (hq : Bnd Q) : Bnd (P ∗ Q) := by
  intro h hh
  obtain ⟨h₁, h₂, hd, rfl, hp', hq'⟩ := SepProp.holds_sepConj_iff.mp hh
  exact heapOk_union.mpr ⟨hp _ hp', hq _ hq'⟩

theorem Bnd_emp : Bnd emp := by
  intro h hh
  rw [hh]; exact heapOk_empty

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

theorem heapOk_singleton (a : BitVec 64) (b : BitVec 8) (h : UserSpace.Addr a) :
    UserSpace.HeapOk (Heap.singleton a b) := by
  intro x hx
  simp only [Heap.singleton] at hx
  by_cases e : x = a
  · rw [e]; exact h
  · simp [e] at hx

theorem Bnd_bytes : ∀ (bs : List (BitVec 8)) (a : BitVec 64), UserSpace.Range a bs.length →
    Bnd (a ↦ₛ bs)
  | [], a, _ => by
    unfold pointsToBytes; exact Bnd_emp
  | b :: bs, a, h => by
    unfold pointsToBytes
    refine Bnd_sep ?_ (Bnd_bytes bs (a + 1#64) ?_)
    · intro x hx
      have : x = Heap.singleton a b := hx
      rw [this]
      exact heapOk_singleton _ _ (Addr_of_range h (by simp))
    · have := Range_add_ofNat h (o := 1) (k := bs.length) (by simp only [List.length_cons]; omega)
      simpa using this

theorem within_pre {P F : SepProp} {m : Memory} (hb : Bnd P) (h : m ⊨ P ∗ F) :
    m ⊨ UserSpace.within P ∗ F := by
  obtain ⟨h0, hh, hm⟩ := h
  obtain ⟨h₁, h₂, hd, rfl, hp, hf⟩ := SepProp.holds_sepConj_iff.mp hh
  exact ⟨_, SepProp.holds_sepConj_iff.mpr ⟨h₁, h₂, hd, rfl, ⟨hp, hb _ hp⟩, hf⟩, hm⟩

theorem bytes_phys : ∀ (bs : List (BitVec 8)) (a : BitVec 64) (h : Heap), (a ↦ₛ bs).holds h →
    ∀ i < bs.length, (h.phys (a + BitVec.ofNat 64 i)).isSome = true
  | [], a, h, _, i, hi => by simp at hi
  | b :: bs, a, h, hh, i, hi => by
    unfold pointsToBytes at hh
    obtain ⟨h₁, h₂, hd, rfl, hp, hq⟩ := SepProp.holds_sepConj_iff.mp hh
    have e1 : h₁ = Heap.singleton a b := hp
    rcases i with _ | i
    · simp [Heap.union, e1, Heap.singleton]
    · have := bytes_phys bs (a + 1#64) h₂ hq i (by simp at hi; omega)
      have e : a + BitVec.ofNat 64 (i + 1) = a + 1#64 + BitVec.ofNat 64 i := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
      rw [e]
      simp only [Heap.union]
      rcases hs : h₁.phys (a + 1#64 + BitVec.ofNat 64 i) with _ | c
      · simpa using this
      · simp

theorem rng_bytes {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp} {m : Memory}
    (h : m ⊨ UserSpace.within (a ↦ₛ bs) ∗ F) (hn : 0 < bs.length) :
    UserSpace.Range a bs.length := by
  obtain ⟨h0, hh, hm⟩ := h
  obtain ⟨h₁, h₂, hd, rfl, ⟨hp, hok⟩, hf⟩ := SepProp.holds_sepConj_iff.mp hh
  exact UserSpace.range_of_owns hok hn (bytes_phys bs a h₁ hp)

end AeadNoLeaksTl.W
end

section
section
/-! # Log arithmetic and block facts for `OPENSSL_malloc` and `OPENSSL_free`

The trace round trip of one allocator event, the net-log relation for the three shapes of call
(nothing, one free, one malloc), and the facts that the library's blocks are distinct from each other
and from a block owned beside them. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksTl

open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw VerifiedLibraries.Musl ProofLib
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl Libc.AllocLog

/-! ## Sizes of block lists -/

/-- Merge two live-maps, the first taking precedence. -/
def merge (f R : BitVec 64 → Option Nat) (q : BitVec 64) : Option Nat :=
  match f q with
  | some n => some n
  | none => R q

theorem sizeAt_append (A R : Blocks) : (A ++ R).sizeAt = merge A.sizeAt R.sizeAt := by
  funext q
  simp only [Blocks.sizeAt, merge, List.find?_append]
  cases h : A.find? (fun b => b.1 = q) <;> simp

theorem sizeAt_ne_none_iff (l : Blocks) (q : BitVec 64) :
    l.sizeAt q ≠ none ↔ q ∈ l.map Prod.fst := by
  unfold Blocks.sizeAt
  constructor
  · intro h
    cases hf : l.find? (fun b => b.1 = q) with
    | none => simp [hf] at h
    | some b =>
      have := List.find?_some hf
      have hm := List.mem_of_find?_eq_some hf
      simp at this
      exact List.mem_map.2 ⟨b, hm, this⟩
  · intro h
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
    have : (l.find? (fun x => x.1 = b.1)).isSome := by
      rw [List.find?_isSome]; exact ⟨b, hb, by simp⟩
    cases hf : l.find? (fun x => x.1 = b.1) with
    | none => simp [hf] at this
    | some _ => simp

theorem sizeAt_single (q : BitVec 64) (k : Nat) (x : BitVec 64) :
    Blocks.sizeAt [(q, k)] x = if x = q then some k else none := by
  by_cases h : x = q <;> simp [Blocks.sizeAt, h, eq_comm]

/-- Appending one block at a fresh address. -/
theorem sizeAt_snoc (B : Blocks) (q : BitVec 64) (k : Nat) (hq : B.sizeAt q = none) :
    (B ++ [(q, k)]).sizeAt = fun x => if x = q then some k else B.sizeAt x := by
  rw [sizeAt_append]
  funext x
  simp only [merge, sizeAt_single]
  by_cases h : x = q
  · subst h; simp [hq]
  · cases hb : B.sizeAt x <;> simp [h]

theorem nodup_snoc (B : Blocks) (q : BitVec 64) (k : Nat) (hnd : (B.map Prod.fst).Nodup)
    (hq : B.sizeAt q = none) : ((B ++ [(q, k)]).map Prod.fst).Nodup := by
  have : q ∉ B.map Prod.fst := fun h => (sizeAt_ne_none_iff B q).2 h hq
  rw [List.map_append, List.nodup_append]
  refine ⟨hnd, by simp, ?_⟩
  intro a ha b hb
  simp at hb
  subst hb
  intro h; subst h; exact this ha

/-! ## The trace round trip -/

theorem le64_length (v : BitVec 64) : (le64 v).length = 8 := by simp [le64]

theorem ofLe64_le64 (v : BitVec 64) : ofLe64 (le64 v) = v := by
  have hr : List.range 8 = [0,1,2,3,4,5,6,7] := by simp [List.range, List.range.loop]
  unfold ofLe64 le64
  rw [hr]
  simp only [List.map_cons, List.map_nil]
  rw [List.take_of_length_le (by simp)]
  simp only [List.zipIdx_cons, List.zipIdx_nil, List.foldl_cons]
  rw [List.foldl_nil]
  have := v.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  omega

theorem ofLe64_append (v : BitVec 64) (r : List (BitVec 8)) : ofLe64 (le64 v ++ r) = v := by
  unfold ofLe64
  rw [List.take_append_of_le_length (by simp [le64_length])]
  have := ofLe64_le64 v
  unfold ofLe64 at this
  rw [List.take_of_length_le (by simp [le64_length])] at this ⊢
  exact this

theorem ofTrace_toTrace (e : AllocEv) (h : ∀ p n, e = AllocEv.malloc p n → n < 2 ^ 64) :
    AllocEv.ofTrace e.toTrace = some e := by
  cases e with
  | malloc p n =>
    have hn := h p n rfl
    simp only [AllocEv.toTrace, AllocEv.ofTrace]
    have hl : (le64 p ++ le64 (BitVec.ofNat 64 n)).length = 16 := by simp [le64_length]
    rw [if_pos ⟨trivial, hl⟩, ofLe64_append]
    have : (le64 p ++ le64 (BitVec.ofNat 64 n)).drop 8 = le64 (BitVec.ofNat 64 n) := by
      rw [List.drop_append_of_le_length (by simp [le64_length])] <;> simp [le64_length]
    rw [this, ofLe64_le64]
    simp [BitVec.toNat_ofNat]
    omega
  | free p bs =>
    simp only [AllocEv.toTrace, AllocEv.ofTrace]
    have hne : ¬ (freeTag = mallocTag ∧ (le64 p ++ bs).length = 16) := by
      intro h; exact absurd h.1 (by decide)
    rw [if_neg hne, if_pos ⟨trivial, by simp [le64_length]⟩, ofLe64_append]
    simp [le64_length]

/-- The log after one more event. -/
theorem allocLog_snoc (tr : List Arm64.TraceEvent) (e : AllocEv)
    (h : ∀ p n, e = AllocEv.malloc p n → n < 2 ^ 64) :
    allocLog (tr ++ [e.toTrace]) = allocLog tr ++ [e] := by
  unfold allocLog
  rw [List.filterMap_append]
  simp [ofTrace_toTrace e h]

/-! ## The net log of a call -/

/-- No event: the blocks are the same. -/
theorem logsNet_nil {s0 sf : State} (B : Blocks) (hnd : (B.map Prod.fst).Nodup)
    (h : sf.trace = s0.trace) : LogsNet s0 sf B B := by
  refine ⟨[], by simp [h], by simp, ?_, hnd, hnd, ?_⟩
  · intro i p n hi; simp at hi
  · simp [Replays]

/-- One `malloc` of `k < 2^64` bytes at `q`, fresh in the log and not a block of `B`. -/
theorem logsNet_malloc {s0 sf : State} (B : Blocks) (hnd : (B.map Prod.fst).Nodup) (q : BitVec 64)
    (k : Nat) (hk : k < 2 ^ 64) (hq : B.sizeAt q = none)
    (hf : liveAfter (allocLog s0.trace) q = none)
    (h : sf.trace = s0.trace ++ [(AllocEv.malloc q k).toTrace]) :
    LogsNet s0 sf B (B ++ [(q, k)]) := by
  refine ⟨[.malloc q k], by simpa using h, ?_, ?_, hnd, nodup_snoc B q _ hnd hq, ?_⟩
  · intro p n hm
    simp at hm
    exact hm.2 ▸ hk
  · intro i p n hi
    cases i with
    | zero => simp at hi; simpa [hi.1] using hf
    | succ i => simp at hi
  · simp only [Replays]
    rw [sizeAt_snoc B q _ hq]
    exact ⟨hq, rfl⟩

/-! ## Owned bytes are at distinct addresses -/

theorem ne_of_sep_bytes {m : Memory} {a q : BitVec 64} {b c : BitVec 8} {bs cs : List (BitVec 8)}
    {F : SepProp} (h : m ⊨ (a ↦ₛ (b :: bs)) ∗ (q ↦ₛ (c :: cs)) ∗ F) : a ≠ q := by
  rw [pointsToBytes_cons, pointsToBytes_cons] at h
  obtain ⟨hh, hholds, _⟩ := h
  obtain ⟨h1, h2, hd, rfl, hP, hQ⟩ := SepProp.holds_sepConj_iff.1 hholds
  obtain ⟨h11, h12, hd1, rfl, hP1, hP2⟩ := SepProp.holds_sepConj_iff.1 hP
  obtain ⟨hq1, hq2, hdq, rfl, hQa, hQb⟩ := SepProp.holds_sepConj_iff.1 hQ
  obtain ⟨h21, h22, hd2, rfl, hQ1, hQ2⟩ := SepProp.holds_sepConj_iff.1 hQa
  rw [holds_pointsTo8_iff] at hP1 hQ1
  subst hP1; subst hQ1
  rw [Heap.disjoint_union_left hd1] at hd
  obtain ⟨hdl, _⟩ := hd
  rw [Heap.disjoint_union_right hdq] at hdl
  rw [Heap.disjoint_union_right hd2] at hdl
  exact (Heap.disjoint_singleton_iff _ _ _ _).1 hdl.1.1

/-! ## Composing two stretches of a log -/

theorem replays_append : ∀ (L1 L2 : List AllocEv) (live mid out : BitVec 64 → Option Nat),
    Replays live L1 mid → Replays mid L2 out → Replays live (L1 ++ L2) out
  | [], L2, live, mid, out, h1, h2 => by
    simp only [Replays] at h1; subst h1; simpa using h2
  | .malloc p n :: L1, L2, live, mid, out, h1, h2 => by
    simp only [Replays, List.cons_append] at h1 ⊢
    exact ⟨h1.1, replays_append L1 L2 _ mid out h1.2 h2⟩
  | .free p bs :: L1, L2, live, mid, out, h1, h2 => by
    simp only [Replays, List.cons_append] at h1 ⊢
    exact ⟨h1.1, replays_append L1 L2 _ mid out h1.2 h2⟩

theorem allocLog_events (tr : List Arm64.TraceEvent) :
    ∀ (L : List AllocEv), (∀ p n, AllocEv.malloc p n ∈ L → n < 2 ^ 64) →
      allocLog (tr ++ L.map AllocEv.toTrace) = allocLog tr ++ L
  | [], _ => by simp
  | e :: L, h => by
    have he : ∀ p n, e = AllocEv.malloc p n → n < 2 ^ 64 := fun p n h' => h p n (h' ▸ List.mem_cons_self)
    have h2 : ∀ p n, AllocEv.malloc p n ∈ L → n < 2 ^ 64 := fun p n hm => h p n (List.mem_cons_of_mem _ hm)
    have := allocLog_events (tr ++ [e.toTrace]) L h2
    rw [List.map_cons, ← List.singleton_append, ← List.append_assoc, this, allocLog_snoc tr e he]
    simp

theorem logsNet_trans {s0 s1 s2 : State} {B B' B'' : Blocks} (h1 : LogsNet s0 s1 B B')
    (h2 : LogsNet s1 s2 B' B'') : LogsNet s0 s2 B B'' := by
  obtain ⟨L1, t1, n1, f1, d0, d1, r1⟩ := h1
  obtain ⟨L2, t2, n2, f2, _, d2, r2⟩ := h2
  refine ⟨L1 ++ L2, ?_, ?_, ?_, d0, d2, replays_append L1 L2 _ _ _ r1 r2⟩
  · rw [t2, t1, List.map_append, List.append_assoc]
  · intro p n hm
    rcases List.mem_append.mp hm with hm | hm
    · exact n1 p n hm
    · exact n2 p n hm
  · have hlog : allocLog s1.trace = allocLog s0.trace ++ L1 := by rw [t1]; exact allocLog_events _ _ n1
    intro i p n hi
    by_cases hlt : i < L1.length
    · rw [List.getElem?_append_left hlt] at hi
      rw [List.take_append_of_le_length (by omega)]
      exact f1 i p n hi
    · rw [List.getElem?_append_right (by omega)] at hi
      have := f2 (i - L1.length) p n hi
      rw [hlog, List.append_assoc] at this
      rw [List.take_append, List.take_of_length_le (by omega)]
      simpa [List.append_assoc] using this

theorem logsNet_of_trace {s0 s1 s2 : State} {B B' : Blocks} (h : s2.trace = s1.trace)
    (hl : LogsNet s0 s1 B B') : LogsNet s0 s2 B B' := by
  obtain ⟨L, t, r⟩ := hl
  exact ⟨L, h.trans t, r⟩

/-! ## The same, the new block first -/

end AeadNoLeaksTl

end
end

section
/-! `err_state_free` (`crypto/err/err.cc`, text offset 5528) on an error state whose entries hold no
data: seventeen `free(NULL)` and `free` of the state. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AeadNoLeaksTl

open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl
open AeadNoLeaksFw VerifiedLibraries.Musl ProofLib

variable {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}

/-- Every data pointer of the 400 bytes (16 entries and `to_free`, at `24 i + 8`) is zero. -/
def DataNull (bs : List (BitVec 8)) : Prop :=
  bs.length = 400 ∧ ∀ i < 17, ∀ j < 8, bs[24 * i + 8 + j]? = some 0#8

theorem splice_get_zero (bs : List (BitVec 8)) (off k : Nat) (n : Nat) (h : off + n ≤ bs.length)
    (hk : bs[k]? = some 0#8) : (splice bs off (List.replicate n 0#8))[k]? = some 0#8 := by
  unfold splice
  rw [List.append_assoc, List.getElem?_append]
  split
  · rw [List.getElem?_take_of_lt (by simp at *; omega)]; exact hk
  · rw [List.getElem?_append]
    split
    · rw [List.getElem?_replicate, if_pos (by simp at *; omega)]
    · rw [List.getElem?_drop]
      rw [show off + (List.replicate n 0#8).length + (k - (List.take off bs).length -
        (List.replicate n 0#8).length) = k by simp at *; omega]
      exact hk

theorem unpack64_zero : unpack64 0#64 = List.replicate 8 0#8 := by decide

theorem DataNull.write {bs : List (BitVec 8)} (h : DataNull bs) (off : Nat) (hoff : off + 8 ≤ 400) :
    DataNull (splice bs off (unpack64 0#64)) := by
  rw [unpack64_zero]
  refine ⟨?_, fun i hi j hj => splice_get_zero _ _ _ _ (by rw [h.1]; omega) (h.2 i hi j hj)⟩
  have := h.1
  simp [splice, this]; omega

theorem DataNull.read {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (h : DataNull bs) (hm : m ⊨ (a ↦ₛ bs) ∗ F) (i : Nat) (hi : i < 17) :
    m.read64 (a + BitVec.ofNat 64 (24 * i + 8)) = 0#64 ∧
      m.canRead (a + BitVec.ofNat 64 (24 * i + 8)) 8 = true := by
  have hl : 24 * i + 8 + 8 ≤ bs.length := by rw [h.1]; omega
  have e : bs = bs.take (24 * i + 8) ++ unpack64 0#64 ++ bs.drop (24 * i + 8 + 8) := by
    apply List.ext_getElem?
    intro k
    rw [unpack64_zero, List.append_assoc, List.getElem?_append]
    split
    · rename_i hk
      rw [List.getElem?_take_of_lt (by simp at hk; omega)]
    · rename_i hk
      simp only [List.length_take, not_lt] at hk
      rw [List.getElem?_append]
      split
      · rename_i hk2
        simp only [List.length_take, List.length_replicate] at hk2 ⊢
        rw [List.getElem?_replicate, if_pos (by omega)]
        have := h.2 i hi (k - (24 * i + 8)) (by omega)
        rwa [show 24 * i + 8 + (k - (24 * i + 8)) = k by omega] at this
      · rename_i hk2
        simp only [List.length_take, List.length_replicate, not_lt] at hk2 ⊢
        rw [List.getElem?_drop]
        congr 1; omega
  rw [e, pointsToBytes_append, pointsToBytes_append, ← pointsTo64_eq_bytes] at hm
  have elen : (bs.take (24 * i + 8)).length = 24 * i + 8 := by rw [List.length_take]; omega
  rw [elen] at hm
  have hm' : m ⊨ ((a + BitVec.ofNat 64 (24 * i + 8)) ↦₆₄ 0#64) ∗
      ((a ↦ₛ bs.take (24 * i + 8)) ∗
        ((a + BitVec.ofNat 64 (bs.take (24 * i + 8) ++ unpack64 0#64).length) ↦ₛ
          bs.drop (24 * i + 8 + 8)) ∗ F) := Satisfies.of_eq hm (by ac_rfl)
  exact ⟨(sat64_read hm').1, (sat64_read hm').2.1⟩

/-- The block at `p`: its 400 bytes with the data pointers zero, beside `F`. -/
def Blk (p : BitVec 64) (F : SepProp) (m : Memory) : Prop :=
  ∃ bs : List (BitVec 8), DataNull bs ∧ m ⊨ (p ↦ₛ bs) ∗ F

theorem Blk.zero {p : BitVec 64} {F : SepProp} {m : Memory} (h : Blk p F m) (off : Nat)
    (hoff : off + 8 ≤ 400) :
    m.canWrite (p + BitVec.ofNat 64 off) 8 = true ∧
      Blk p F (m.write64 (p + BitVec.ofNat 64 off) 0#64) := by
  obtain ⟨bs, hd, hm⟩ := h
  have := sat_write64' hm off (by rw [hd.1]; omega) 0#64
  exact ⟨this.1, _, hd.write off hoff, this.2⟩

/-- The loop invariant between two of the sixteen entry blocks, at text offset `K`: `x19 = p`, the
state's data pointers zero, the pool and the callee stack. -/
def FreeInv (env : LibEnv) (ex : String → Option (State → State)) (r0 : BitVec 5 → BitVec 64)
    (v0 : BitVec 5 → BitVec 128) (p A : BitVec 64) (F : SepProp) (tr : List TraceEvent) (K : Nat)
    (st : State) : Prop :=
  st.status = .Running ∧ st.pc = env.pl.base + BitVec.ofNat 64 K ∧ st.sp = A ∧
    st.regs.regs 19#5 = p ∧ (∀ k : BitVec 5, 20 ≤ k.toNat → k.toNat < 30 → k ≠ 29#5 →
      st.regs.regs k = r0 k) ∧
    (∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (st.vregs.regs k).truncate 64 = (v0 k).truncate 64) ∧
    (P env.pl ex).CodeLoaded st.mem ∧
    st.trace = tr ∧ Blk p (env.A.pool (Libc.AllocLog.allocLog tr) ∗ memRegion (A - 4096#64) 4096 ∗ F) st.mem

/-- One entry: `ldr x0, [x19, #data i]; stp xzr, xzr, [x19, #e]; str xzr, [x19, #e + 16];
bl free`, with `e = 24 (i - 1)`. -/
theorem free_entry (hE : EnvOk cpu env ex) {r0 : BitVec 5 → BitVec 64}
    {v0 : BitVec 5 → BitVec 128} {p A : BitVec 64} {F : SepProp} {tr : List TraceEvent} {Q : State → Prop}
    (hal : A &&& 0b1111#64 = 0#64) (K i : Nat) (hi : 1 ≤ i ∧ i < 17)
    (f1 : ∀ m, (P env.pl ex).CodeLoaded m → (P env.pl ex).fetchMem m
      (env.pl.base + BitVec.ofNat 64 K) = some (.ldr .W64 .X64 false (.gpr 0#5)
        (.Offset (.gpr 19#5) (BitVec.ofNat 64 (24 * i + 8)))))
    (f2 : ∀ m, (P env.pl ex).CodeLoaded m → (P env.pl ex).fetchMem m
      (env.pl.base + BitVec.ofNat 64 (K + 4)) = some (.stp .W64 .xzr .xzr
        (.Offset (.gpr 19#5) (BitVec.ofNat 64 (24 * (i - 1))))))
    (f3 : ∀ m, (P env.pl ex).CodeLoaded m → (P env.pl ex).fetchMem m
      (env.pl.base + BitVec.ofNat 64 (K + 4 + 4)) = some (.str .X64 .xzr
        (.Offset (.gpr 19#5) (BitVec.ofNat 64 (24 * (i - 1) + 16)))))
    (f4 : ∀ m, (P env.pl ex).CodeLoaded m → (P env.pl ex).fetchMem m
      (env.pl.base + BitVec.ofNat 64 (K + 4 + 4 + 4)) = some (.bl (env.pl.ρ "free" -
        (env.pl.base + BitVec.ofNat 64 (K + 4 + 4 + 4)))))
    (st : State) (h : FreeInv env ex r0 v0 p A F tr K st)
    (hk : ∀ st', FreeInv env ex r0 v0 p A F tr (K + 16) st' → Reach cpu (P env.pl ex) st' Q) :
    Reach cpu (P env.pl ex) st Q := by
  obtain ⟨hrun, hpc, hsp, h19, hkept, hv, hCL, htr, hblk⟩ := h
  have hP := placeable hE
  refine Reach.congr (mkS_self st) ?_
  rw [hpc, hsp]
  obtain ⟨r, er⟩ : ∃ r, r = st.regs.regs := ⟨_, rfl⟩
  rw [← er]
  rw [← er] at h19 hkept
  -- ldr
  have hrd : st.mem.read64 (p + BitVec.ofNat 64 (24 * i + 8)) = 0#64 ∧
      st.mem.canRead (p + BitVec.ofNat 64 (24 * i + 8)) 8 = true := by
    obtain ⟨bs, hd, hm⟩ := hblk
    exact hd.read hm i hi.2
  refine Reach.mk hrun (f1 _ hCL) ?_
  rw [ex_ldr64_gpr _ _ (by decide) (by decide) _ (by rw [h19]; exact hrd.2), h19, hrd.1, pc4]
  have g19 : upd r 0#5 0#64 19#5 = p := by rw [upd_ne _ _ (by decide), h19]
  -- stp xzr, xzr
  have z1 := hblk.zero (24 * (i - 1)) (by omega)
  have z2 := z1.2.zero (24 * (i - 1) + 8) (by omega)
  have e8 : p + BitVec.ofNat 64 (24 * (i - 1) + 8) = p + BitVec.ofNat 64 (24 * (i - 1)) + 8#64 := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  have z1' := hblk.zero (24 * (i - 1) + 8) (by omega)
  refine Reach.mkC hrun hCL (f2 _ hCL) fun hCL2 => ?_
  rw [ex_stp64_xzr _ (by decide) _ (by rw [g19]; exact z1.1) (by rw [g19, ← e8]; exact z1'.1),
    g19, ← e8] at hCL2 ⊢
  rw [mkS_mem] at hCL2
  rw [pc4]
  have b2 := z2.2
  obtain ⟨m2, em2⟩ : ∃ m2, m2 = (st.mem.write64 (p + BitVec.ofNat 64 (24 * (i - 1))) 0#64).write64
      (p + BitVec.ofNat 64 (24 * (i - 1) + 8)) 0#64 := ⟨_, rfl⟩
  rw [← em2] at hCL2 b2 ⊢
  -- str xzr
  have z3 := b2.zero (24 * (i - 1) + 16) (by omega)
  refine Reach.mkC hrun hCL2 (f3 _ hCL2) fun hCL3 => ?_
  rw [ex_str64_xzr _ (by decide) _ (by rw [g19]; exact z3.1), g19] at hCL3 ⊢
  rw [mkS_mem] at hCL3
  rw [pc4]
  obtain ⟨m3, em3⟩ : ∃ m3, m3 = m2.write64 (p + BitVec.ofNat 64 (24 * (i - 1) + 16)) 0#64 := ⟨_, rfl⟩
  have b3 := z3.2
  rw [← em3] at hCL3 b3 ⊢
  -- bl free(NULL)
  obtain ⟨bs, hd, hm⟩ := b3
  have hpre : m3 ⊨ (env.A.pool (Libc.AllocLog.allocLog tr) ∗ memRegion (A - 4096#64) 4096) ∗ ((p ↦ₛ bs) ∗ F) :=
    Satisfies.of_eq hm (by ac_rfl)
  refine bl_hook' hE extern_free (Libc.AllocLog.freeSpec env.A) (0#64, [], tr) (free_hook (hooksOk hE))
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) ((p ↦ₛ bs) ∗ F) hrun (f4 _ hCL3) hal
    hCL3 ?_ fun sf r1 r2 r3 r4 r5 r6 hq => ?_
  · show m3 ⊨ (⌜_ ∧ _⌝ ∗ (env.A.pool (Libc.AllocLog.allocLog tr) ∗ (if (0#64 : BitVec 64) = 0#64 then emp
        else env.A.live 0#64 ([] : List (BitVec 8)).length ∗ ((0#64 : BitVec 64) ↦ₛ []))) ∗ stackAt A externStack) ∗ _
    rw [if_pos rfl, sepConj_emp, show stackAt A externStack = memRegion (A - 4096#64) 4096 from rfl,
      sepConj_assoc, sat_pure_sep]
    refine ⟨⟨?_, htr⟩, hpre⟩
    simp [Reg.x0]
  have hq0 : sf.mem ⊨ ((⌜sf.trace = tr⌝ ∗ env.A.pool (Libc.AllocLog.allocLog tr)) ∗
      memRegion (A - 4096#64) 4096) ∗ ((p ↦ₛ bs) ∗ F) := hq
  rw [sepConj_assoc, sepConj_assoc, sat_pure_sep] at hq0
  obtain ⟨htr', hq'⟩ := hq0
  refine hk sf ⟨r1, ?_, r3, ?_, ?_, ?_, r6, htr', bs, hd, Satisfies.of_eq hq' (by ac_rfl)⟩
  · rw [r2, pc4]
  · rw [r4 19#5 (by decide) (by decide), g19]
  · intro k k1 k2 k3
    have n0 : k ≠ 0#5 := by intro h; subst h; simp at k1
    rw [r4 k (by omega) k2, upd_ne _ _ n0]
    exact hkept k k1 k2 k3
  · intro k k1 k2; rw [r5 k k1 k2]; exact hv k k1 k2

theorem leVal_zero : ∀ (l : List (BitVec 8)), leVal l = 0 → l = List.replicate l.length 0#8
  | [], _ => rfl
  | b :: l, h => by
    have h' : b.toNat + 256 * leVal l = 0 := h
    have e1 : b = 0#8 := BitVec.eq_of_toNat_eq (by simp; omega)
    have e2 := leVal_zero l (by omega)
    rw [List.length_cons, List.replicate_succ, e1, ← e2]

theorem DataNull.of_ok {bs : List (BitVec 8)} {q : List (BitVec 32)} (h : ErrBytesOk bs q) :
    DataNull bs := by
  obtain ⟨hl, _, _, htf, hd, _⟩ := h
  refine ⟨hl, fun i hi j hj => ?_⟩
  have h8 : u64At bs (24 * i + 8) = 0 := by
    by_cases h16 : i < 16
    · exact hd i h16
    · have : i = 16 := by omega
      subst this; exact htf
  have e := leVal_zero _ h8
  have hlen : ((bs.drop (24 * i + 8)).take 8).length = 8 := by
    rw [List.length_take, List.length_drop, hl]; omega
  rw [hlen] at e
  have := congrArg (fun l => l[j]?) e
  simp only [List.getElem?_take_of_lt hj, List.getElem?_drop, List.getElem?_replicate, if_pos hj]
    at this
  exact this

end AeadNoLeaksTl
end

section
/-! 16 and 32-bit stores at an offset of owned bytes. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksTl

open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl
open AeadNoLeaksFw ProofLib

theorem set_eq_splice (bs : List (BitVec 8)) (off : Nat) (x : BitVec 8) (h : off < bs.length) :
    bs.set off x = splice bs off [x] := by
  rw [List.set_eq_take_append_cons_drop, if_pos h]
  simp [splice]

theorem splice_splice (bs : List (BitVec 8)) (off : Nat) (xs ys : List (BitVec 8))
    (h : off + xs.length + ys.length ≤ bs.length) :
    splice (splice bs off xs) (off + xs.length) ys = splice bs off (xs ++ ys) := by
  unfold splice
  have l1 : (bs.take off ++ xs).length = off + xs.length := by simp; omega
  rw [List.take_left' l1, List.drop_append, List.drop_of_length_le (by omega), l1, List.nil_append,
    List.drop_drop, List.length_append,
    show off + xs.length + (off + xs.length + ys.length - (off + xs.length))
      = off + (xs.length + ys.length) by omega]
  simp only [List.append_assoc]

theorem sat_write8_at {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) (off : Nat) (h : off < bs.length) (x : BitVec 8) :
    m.write8 (a + BitVec.ofNat 64 off) x ⊨ (a ↦ₛ splice bs off [x]) ∗ F := by
  rw [← set_eq_splice bs off x h]
  exact sat_bytes_write hs off h x

theorem sat_write32' {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) (off : Nat) (h : off + 4 ≤ bs.length) (w : BitVec 32) :
    m.canWrite (a + BitVec.ofNat 64 off) 4 = true ∧
      m.write32 (a + BitVec.ofNat 64 off) w ⊨ (a ↦ₛ splice bs off (unpack32 w)) ∗ F := by
  refine ⟨?_, ?_⟩
  · refine canWrite_of fun i hi => ?_
    have := sat_bytes_read hs (off + i) (by omega)
    rw [add_add_ofNat]; exact this.2.1
  have s0 := sat_write8_at hs off (by omega) (w.extractLsb' 0 8)
  have s1 := sat_write8_at s0 (off + 1) (by rw [splice_length _ _ _ (by simp; omega)]; omega)
    (w.extractLsb' 8 8)
  have e1 := splice_splice bs off [w.extractLsb' 0 8] [w.extractLsb' 8 8] (by simp; omega)
  simp only [List.length_singleton] at e1
  rw [e1] at s1
  have s2 := sat_write8_at s1 (off + 2)
    (by rw [splice_length _ _ _ (by simp; omega)]; omega) (w.extractLsb' 16 8)
  have e2 := splice_splice bs off ([w.extractLsb' 0 8] ++ [w.extractLsb' 8 8])
    [w.extractLsb' 16 8] (by simp; omega)
  simp only [List.length_append, List.length_singleton] at e2
  rw [e2] at s2
  have s3 := sat_write8_at s2 (off + 3)
    (by rw [splice_length _ _ _ (by simp; omega)]; omega) (w.extractLsb' 24 8)
  have e3 := splice_splice bs off
    ([w.extractLsb' 0 8] ++ [w.extractLsb' 8 8] ++ [w.extractLsb' 16 8]) [w.extractLsb' 24 8]
    (by simp; omega)
  simp only [List.length_append, List.length_singleton] at e3
  rw [e3] at s3
  simp only [Memory.write32, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
    show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl,
    show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, add_add_ofNat, BitVec.add_zero]
  exact s3

theorem leVal_cons (b : BitVec 8) (bs : List (BitVec 8)) :
    leVal (b :: bs) = b.toNat + 256 * leVal bs := rfl

theorem leVal_unpack32 (v : BitVec 32) : leVal (unpack32 v) = v.toNat := by
  have h := v.isLt
  simp only [unpack32, leVal_cons, show leVal [] = 0 from rfl, BitVec.extractLsb'_toNat,
    Nat.shiftRight_eq_div_pow]
  omega

/-- A 32-bit load at offset `off` of owned bytes. -/
theorem sat_read32' {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) (off : Nat) (h : off + 4 ≤ bs.length) :
    m.canRead (a + BitVec.ofNat 64 off) 4 = true ∧
      m.read32 (a + BitVec.ofNat 64 off) = BitVec.ofNat 32 (u32At bs off) := by
  have lmid : ((bs.drop off).take 4).length = 4 := by simp; omega
  obtain ⟨v, hv⟩ := word_of_list4 _ lmid
  have e1 : (a ↦ₛ bs) = (a ↦ₛ bs.take off) ∗
      (((a + BitVec.ofNat 64 off) ↦ₛ (bs.drop off).take 4) ∗
        ((a + BitVec.ofNat 64 (off + 4)) ↦ₛ bs.drop (off + 4))) := by
    rw [pointsToBytes_split a bs off (by omega),
      pointsToBytes_split _ (bs.drop off) 4 (by simp; omega), List.drop_drop, add_add_ofNat]
  rw [e1, ← hv, ← pointsTo32_eq_bytes] at hs
  have hs' : m ⊨ ((a + BitVec.ofNat 64 off) ↦₃₂ v) ∗
      ((a ↦ₛ bs.take off) ∗ ((a + BitVec.ofNat 64 (off + 4)) ↦ₛ bs.drop (off + 4)) ∗ F) :=
    Satisfies.of_eq hs (by ac_rfl)
  have r := sat32_read hs'
  refine ⟨r.2.1, ?_⟩
  rw [r.1]
  unfold u32At
  rw [← hv, leVal_unpack32, BitVec.ofNat_toNat, BitVec.setWidth_eq]

end AeadNoLeaksTl
end

section
/-! The instructions `ERR_put_error` adds. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksTl

open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl
open AeadNoLeaksFw ProofLib

variable (svc : State → State) (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64)
  (sp : BitVec 64) (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128)

theorem ex_add32_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W32 .ADD (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64)
        (upd r d (((r n).truncate 32 + (imm.zeroExtend 64).truncate 32).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, State.readReg32,
    AddWithCarry32, hd, hn]
  congr 2
  apply BitVec.eq_of_toNat_eq
  have h1 := (r n).isLt
  have h2 := imm.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add]
  omega

theorem ex_and32_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (mask : BitVec 64) :
    execInstWithSvc svc (.logicalImm .W32 .AND (.gpr d) (.gpr n) mask) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (((r n).truncate 32 &&& mask.truncate 32).zeroExtend 64)) sp ps
        m v := by
  simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, State.readReg32, hd, hn]

theorem ex_cmp32_reg (n k : BitVec 5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W32 .SUBS .xzr (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp
        (AddWithCarry32 ((r n).truncate 32) (~~~((r k).truncate 32)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, State.readReg32, shiftVal,
    shift32, hn, hk]

theorem ex_umaddl (d n k a : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    (ha : a ≠ 31#5) :
    execInstWithSvc svc (.dataProc3 .W64 .UMADDL (.gpr d) (.gpr n) (.gpr k) (.gpr a))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64)
        (upd r d (r a + ((r n).truncate 32).zeroExtend 64 * ((r k).truncate 32).zeroExtend 64)) sp
        ps m v := by
  simp [execInstWithSvc, State.readReg, State.writeReg, State.readReg32, hd, hn, hk, ha]

end AeadNoLeaksTl
end

section
/-! The error ring after one push, as bytes. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksTl

open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl
open AeadNoLeaksFw ProofLib

/-- `k` bytes at `o` of a splice that does not touch them. -/
theorem splice_slice_ne (bs xs : List (BitVec 8)) (o off k : Nat) (hx : off + xs.length ≤ bs.length)
    (hk : o + k ≤ bs.length) (h : o + k ≤ off ∨ off + xs.length ≤ o) :
    ((splice bs off xs).drop o).take k = (bs.drop o).take k := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_take, List.getElem?_take]
  split
  case isFalse => rfl
  rename_i hi
  rw [List.getElem?_drop, List.getElem?_drop]
  unfold splice
  rw [List.append_assoc, List.getElem?_append]
  have lt : (bs.take off).length = off := by simp; omega
  split
  · rename_i h1
    rw [lt] at h1
    rw [List.getElem?_take_of_lt h1]
  · rename_i h1
    rw [lt] at h1 ⊢
    rw [List.getElem?_append, if_neg (by omega), List.getElem?_drop]
    congr 1; omega

theorem splice_slice_eq (bs xs : List (BitVec 8)) (off : Nat) (hx : off + xs.length ≤ bs.length) :
    ((splice bs off xs).drop off).take xs.length = xs := by
  unfold splice
  have lt : (bs.take off).length = off := by simp; omega
  rw [List.append_assoc, List.drop_left' lt, List.take_left' rfl]

theorem u64At_ne (bs xs : List (BitVec 8)) (o off : Nat) (hx : off + xs.length ≤ bs.length)
    (hk : o + 8 ≤ bs.length) (h : o + 8 ≤ off ∨ off + xs.length ≤ o) :
    u64At (splice bs off xs) o = u64At bs o := by
  unfold u64At; rw [splice_slice_ne _ _ _ _ _ hx hk h]

theorem u32At_eq (bs : List (BitVec 8)) (off : Nat) (w : BitVec 32) (h : off + 4 ≤ bs.length) :
    u32At (splice bs off (unpack32 w)) off = w.toNat := by
  unfold u32At
  rw [show 4 = (unpack32 w).length from rfl, splice_slice_eq _ _ _ (by simpa using h),
    leVal_unpack32]

theorem u64At_zero (bs : List (BitVec 8)) (off : Nat) (h : off + 8 ≤ bs.length) :
    u64At (splice bs off (unpack64 0#64)) off = 0 := by
  unfold u64At
  have e : (unpack64 0#64).length = 8 := by simp
  have := splice_slice_eq bs (unpack64 0#64) off (by rw [e]; omega)
  rw [e] at this
  rw [this]
  decide

theorem len1 (bs : List (BitVec 8)) (off : Nat) (xs : List (BitVec 8)) (n : Nat) (hl : bs.length = n)
    (h : off + xs.length ≤ n) : (splice bs off xs).length = n := by
  rw [splice_length _ _ _ (by omega), hl]

end AeadNoLeaksTl
end

section
/-! `CRYPTO_set_thread_local` (text offset 11484). -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace AeadNoLeaksTl

open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl
open AeadNoLeaksFw VerifiedLibraries.Musl ProofLib

theorem fr_set : fr "CRYPTO_set_thread_local" = 4192 := by decide

theorem addr_errFree (pl : Placement) : addr pl errFreeSym = pl.base + BitVec.ofNat 64 5528 :=
  fnAddr_of (by decide +kernel)

variable {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}

end AeadNoLeaksTl
end

section
/-! `ERR_put_error` after the thread's error state is known: the push (text offset 5360). -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace AeadNoLeaksTl

open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl
open AeadNoLeaksFw VerifiedLibraries.Musl ProofLib

variable {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}

theorem libState_intro {env : LibEnv} {o : TlBlocks} {L : List Libc.AllocLog.AllocEv} {m : Memory} {F : SepProp}
    (h : m ⊨ tlState env o ∗ env.A.pool L ∗ Libc.errnoAny env.ea ∗ F) : m ⊨ libState repC env o L ∗ F := by
  unfold tlState at h
  rw [sepExists_sepConj, sat_sepExists] at h
  obtain ⟨made, h⟩ := h
  unfold libState
  rw [sepExists_sepConj, sat_sepExists]
  refine ⟨made, ?_⟩
  exact Satisfies.of_eq h (by unfold repC; ac_rfl)

theorem libState_elim {env : LibEnv} {o : TlBlocks} {L : List Libc.AllocLog.AllocEv} {m : Memory} {F : SepProp}
    (h : m ⊨ libState repC env o L ∗ F) : m ⊨ tlState env o ∗ env.A.pool L ∗ Libc.errnoAny env.ea ∗ F := by
  unfold libState at h
  rw [sepExists_sepConj, sat_sepExists] at h
  obtain ⟨made, h⟩ := h
  unfold tlState
  rw [sepExists_sepConj, sat_sepExists]
  refine ⟨made, ?_⟩
  exact Satisfies.of_eq h (by unfold repC; ac_rfl)

theorem logsNet_of_trace' {s0 s1 s2 : State} {B B' : Libc.AllocLog.Blocks} (h : s2.trace = s1.trace)
    (hl : Libc.AllocLog.LogsNet s0 s1 B B') : Libc.AllocLog.LogsNet s0 s2 B B' := logsNet_of_trace h hl

/-- What the call leaves besides the stack frame. -/
def PutPost (env : LibEnv) (o : TlBlocks) (s0 sf : State) : SepProp :=
  libAfter repC env .create o [] [] s0 sf

theorem putPost_intro {m : Memory} {env : LibEnv} {o o' : TlBlocks} {s0 sf : State} {F : SepProp}
    (hgr : Growth.Ok .create env (Libc.AllocLog.allocLog s0.trace) o o')
    (hln : Libc.AllocLog.LogsNet s0 sf (o.blocks ++ []) (o'.blocks ++ []))
    (hm : m ⊨ libState repC env o' (Libc.AllocLog.allocLog sf.trace) ∗ F) :
    m ⊨ PutPost env o s0 sf ∗ F := by
  unfold PutPost libAfter
  rw [sepExists_sepConj, sat_sepExists]
  refine ⟨o', ?_⟩
  rw [sepConj_assoc, sat_pure_sep]
  exact ⟨⟨hgr, hln⟩, hm⟩

/-! ## The push -/

theorem and15 (n : Nat) (h : n < 16) :
    (BitVec.ofNat 32 n + 1#32) &&& 15#32 = BitVec.ofNat 32 ((n + 1) % 16) := by
  interval_cases n <;> decide

theorem tr32 (x : BitVec 32) : (x.zeroExtend 64).truncate 32 = x := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
  omega

theorem mul24 (e : BitVec 64) (t : Nat) (h : t < 16) :
    e + (BitVec.ofNat 32 t).zeroExtend 64 * (24#32).zeroExtend 64 = e + BitVec.ofNat 64 (24 * t) := by
  congr 1
  interval_cases t <;> decide

/-! ## The push -/

theorem tlBoth_split {env : LibEnv} {a e : BitVec 64} {m : Memory} {F : SepProp}
    (h : m ⊨ tlState env (.both a e) ∗ F) :
    ∃ X : SepProp, (m ⊨ errState env.A e ∗ X ∗ F) ∧
      ∀ (m' : Memory) (F' : SepProp), (m' ⊨ errState env.A e ∗ X ∗ F') → m' ⊨ tlState env (.both a e) ∗ F' := by
  obtain ⟨ph, h1⟩ := tlState_unfold h
  cases ph with
  | fresh =>
    exfalso
    have h2 : m ⊨ ⌜TlBlocks.both a e = .none⌝ ∗ _ := Satisfies.of_eq (Q := ⌜TlBlocks.both a e = .none⌝ ∗
      (tlD env (.both a e) ∗ tlL env ∗ ((env.pl.ρ onceSym ↦ₛ zeros 4) ∗ (env.pl.ρ keyCreatedSym ↦₃₂ 0#32) ∗
        memRegion (env.pl.ρ keySym) 4 ∗ env.T.keyFree) ∗ F)) h1 (by simp only [tlP]; ac_rfl)
    have := (sat_pure_sep.mp h2).1
    cases this
  | noKey =>
    exfalso
    have h2 : m ⊨ ⌜env.reliable = false ∧ TlBlocks.both a e = .none⌝ ∗ _ := Satisfies.of_eq (Q := ⌜env.reliable = false ∧ TlBlocks.both a e = .none⌝ ∗
      (tlD env (.both a e) ∗ tlL env ∗ (env.T.onceDone (env.pl.ρ onceSym) ∗ (env.pl.ρ keyCreatedSym ↦₃₂ 0#32) ∗
        memRegion (env.pl.ρ keySym) 4 ∗ env.T.keyFree) ∗ F)) h1 (by simp only [tlP]; ac_rfl)
    have := (sat_pure_sep.mp h2).1.2
    cases this
  | key k =>
    refine ⟨tlD env (.both a e) ∗ tlL env ∗ env.T.onceDone (env.pl.ρ onceSym) ∗
      (env.pl.ρ keyCreatedSym ↦₃₂ 1#32) ∗ (env.pl.ρ keySym ↦₃₂ k) ∗
      env.T.tsd k (addr env.pl tldSym) a ∗ Libc.AllocLog.blockWith env.A a (leN 8 e.toNat ++ zeros 32), ?_, ?_⟩
    · exact Satisfies.of_eq h1 (by simp only [tlP, tlB, TlBlocks.arrayAddr]; ac_rfl)
    · intro m' F' h'
      refine tlState_fold (ph := .key k) (by simp) ?_
      exact Satisfies.of_eq h' (by simp only [tlP, tlB, TlBlocks.arrayAddr]; ac_rfl)

end AeadNoLeaksTl
end

section
section
/-! # The library's blocks are distinct from each other and from any block owned beside them -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksTl

open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksFw VerifiedLibraries.Musl ProofLib
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl Libc.AllocLog

theorem ne_of_sep {m : Memory} {a q : BitVec 64} {bs cs : List (BitVec 8)} {F : SepProp}
    (hb : bs ≠ []) (hc : cs ≠ []) (h : m ⊨ (a ↦ₛ bs) ∗ (q ↦ₛ cs) ∗ F) : a ≠ q := by
  cases bs with
  | nil => exact absurd rfl hb
  | cons b bs =>
    cases cs with
    | nil => exact absurd rfl hc
    | cons c cs => exact ne_of_sep_bytes h

/-- The cells and the token of an allocator block. -/
theorem sat_blockWith_cells {m : Memory} {A : Libc.AllocLog.Allocator} {p : BitVec 64}
    {bs : List (BitVec 8)} {F : SepProp} (h : m ⊨ Libc.AllocLog.blockWith A p bs ∗ F) :
    m ⊨ (p ↦ₛ bs) ∗ A.live p bs.length ∗ F := by
  unfold Libc.AllocLog.blockWith at h
  rw [sepConj_assoc, sat_pure_sep] at h
  have h1 := sat_sep_mono h.2 (W.within_elim _)
  exact Satisfies.of_eq h1 (by ac_rfl)

theorem sat_errState_cells {m : Memory} {A : Libc.AllocLog.Allocator} {e : BitVec 64} {F : SepProp}
    (h : m ⊨ errState A e ∗ F) :
    ∃ bs : List (BitVec 8), bs ≠ [] ∧ m ⊨ (e ↦ₛ bs) ∗ A.live e bs.length ∗ F := by
  unfold errState at h
  rw [sepExists_sepConj, sat_sepExists] at h
  obtain ⟨bs, h⟩ := h
  rw [sepConj_assoc, sat_pure_sep] at h
  obtain ⟨⟨q, hq⟩, h⟩ := h
  refine ⟨bs, ?_, sat_blockWith_cells h⟩
  intro hn; have := hq.1; rw [hn] at this; simp at this

/-- The blocks of `tlRest`, apart from the rest. -/
def tlRestOther (env : LibEnv) (o : TlBlocks) (made : Bool) : SepProp :=
  (∃∗ d : BitVec 64, ⌜(d = 0#64 ∨ d = addr env.pl errFreeSym) ∧ (o.hasState = true → d = addr env.pl errFreeSym)⌝ ∗
      (env.pl.ρ destructorsSym ↦ₛ (leN 8 d.toNat ++ zeros 32))) ∗
  (∃∗ z : Bool, if z then env.pl.ρ lockSym ↦ₛ zeros 40 else env.T.mutexUnlocked (env.pl.ρ lockSym)) ∗
    ⌜made = true⌝ ∗ env.T.onceDone (env.pl.ρ onceSym)

theorem repC_array (env : LibEnv) (a : BitVec 64) (made : Bool) :
    repC env (.array a) made =
      Libc.AllocLog.blockWith env.A a (zeros arraySize) ∗ tlRestOther env (.array a) made := by
  unfold repC tlRest tlRestOther
  simp only
  ac_rfl

theorem repC_both (env : LibEnv) (a e : BitVec 64) (made : Bool) :
    repC env (.both a e) made =
      (Libc.AllocLog.blockWith env.A a (leN 8 e.toNat ++ zeros 32) ∗ errState env.A e) ∗
        tlRestOther env (.both a e) made := by
  unfold repC tlRest tlRestOther
  simp only
  ac_rfl

/-- The two blocks of an array and an error state are at different addresses. -/
theorem repC_both_ne {m : Memory} {env : LibEnv} {a e : BitVec 64} {made : Bool} {F : SepProp}
    (h : m ⊨ repC env (.both a e) made ∗ F) : a ≠ e := by
  rw [repC_both] at h
  have h1 : m ⊨ Libc.AllocLog.blockWith env.A a (leN 8 e.toNat ++ zeros 32) ∗
      (errState env.A e ∗ (tlRestOther env (.both a e) made ∗ F)) := Satisfies.of_eq h (by ac_rfl)
  have hb := sat_blockWith_cells h1
  have h2 : m ⊨ errState env.A e ∗ ((a ↦ₛ (leN 8 e.toNat ++ zeros 32)) ∗
      env.A.live a (leN 8 e.toNat ++ zeros 32).length ∗ tlRestOther env (.both a e) made ∗ F) :=
    Satisfies.of_eq hb (by ac_rfl)
  obtain ⟨bs, hbs, h3⟩ := sat_errState_cells h2
  have h4 : m ⊨ (a ↦ₛ (leN 8 e.toNat ++ zeros 32)) ∗ (e ↦ₛ bs) ∗
      (env.A.live e bs.length ∗ env.A.live a (leN 8 e.toNat ++ zeros 32).length ∗
        tlRestOther env (.both a e) made ∗ F) := Satisfies.of_eq h3 (by ac_rfl)
  exact ne_of_sep (List.append_ne_nil_of_right_ne_nil _ (by simp [zeros])) hbs h4

/-- The distinctness of the library's blocks. -/
theorem repC_nodup {m : Memory} {env : LibEnv} {o : TlBlocks} {made : Bool} {F : SepProp}
    (h : m ⊨ repC env o made ∗ F) : (o.blocks.map Prod.fst).Nodup := by
  cases o with
  | none => simp [TlBlocks.blocks]
  | array a => simp [TlBlocks.blocks]
  | both a e => simp [TlBlocks.blocks, repC_both_ne h]

/-- A block owned beside the library's blocks is not one of them. -/
theorem repC_sizeAt_none {m : Memory} {env : LibEnv} {o : TlBlocks} {made : Bool} {F : SepProp}
    {q : BitVec 64} {cs : List (BitVec 8)} (hc : cs ≠ [])
    (h : m ⊨ repC env o made ∗ (q ↦ₛ cs) ∗ F) : o.blocks.sizeAt q = none := by
  cases o with
  | none => rfl
  | array a =>
    rw [repC_array] at h
    have h1 : m ⊨ Libc.AllocLog.blockWith env.A a (zeros arraySize) ∗ ((q ↦ₛ cs) ∗
        (tlRestOther env (.array a) made ∗ F)) := Satisfies.of_eq h (by ac_rfl)
    have hb := sat_blockWith_cells h1
    have h2 : m ⊨ (a ↦ₛ zeros arraySize) ∗ (q ↦ₛ cs) ∗ (env.A.live a (zeros arraySize).length ∗
        tlRestOther env (.array a) made ∗ F) := Satisfies.of_eq hb (by ac_rfl)
    have hne := ne_of_sep (by simp [zeros, arraySize]) hc h2
    simp [TlBlocks.blocks, Blocks.sizeAt, hne]
  | both a e =>
    have hne := repC_both_ne (F := (q ↦ₛ cs) ∗ F) h
    rw [repC_both] at h
    have h1 : m ⊨ Libc.AllocLog.blockWith env.A a (leN 8 e.toNat ++ zeros 32) ∗
        (errState env.A e ∗ ((q ↦ₛ cs) ∗ (tlRestOther env (.both a e) made ∗ F))) :=
      Satisfies.of_eq h (by ac_rfl)
    have hb := sat_blockWith_cells h1
    have h2 : m ⊨ errState env.A e ∗ ((a ↦ₛ (leN 8 e.toNat ++ zeros 32)) ∗ (q ↦ₛ cs) ∗
        (env.A.live a (leN 8 e.toNat ++ zeros 32).length ∗ tlRestOther env (.both a e) made ∗ F)) :=
      Satisfies.of_eq hb (by ac_rfl)
    obtain ⟨bs, hbs, h3⟩ := sat_errState_cells h2
    have h4 : m ⊨ (a ↦ₛ (leN 8 e.toNat ++ zeros 32)) ∗ (q ↦ₛ cs) ∗ ((e ↦ₛ bs) ∗
        env.A.live e bs.length ∗ env.A.live a (leN 8 e.toNat ++ zeros 32).length ∗
        tlRestOther env (.both a e) made ∗ F) := Satisfies.of_eq h3 (by ac_rfl)
    have h5 : m ⊨ (e ↦ₛ bs) ∗ (q ↦ₛ cs) ∗ ((a ↦ₛ (leN 8 e.toNat ++ zeros 32)) ∗
        env.A.live e bs.length ∗ env.A.live a (leN 8 e.toNat ++ zeros 32).length ∗
        tlRestOther env (.both a e) made ∗ F) := Satisfies.of_eq h3 (by ac_rfl)
    have n1 := ne_of_sep (List.append_ne_nil_of_right_ne_nil _ (by simp [zeros])) hc h4
    have n2 := ne_of_sep hbs hc h5
    simp [TlBlocks.blocks, Blocks.sizeAt, n1, n2]

end AeadNoLeaksTl

end
end

section
/-! The paths of `CRYPTO_set_thread_local` after the key is known. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace AeadNoLeaksTl

open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl
open AeadNoLeaksFw VerifiedLibraries.Musl ProofLib

variable {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}

theorem sat_drop_right {m : Memory} {P Q : SepProp} (h : m ⊨ P ∗ Q) : m ⊨ P := by
  obtain ⟨hh, hp, hm⟩ := h
  obtain ⟨h1, h2, hd, rfl, a, _⟩ := SepProp.holds_sepConj_iff.mp hp
  exact ⟨h1, a, Heap.Matches.of_union_left hm⟩

/-- `upd` at a register below `x19` keeps `x19`–`x28`. -/
theorem upd_hi (r : BitVec 5 → BitVec 64) (j : BitVec 5) (x : BitVec 64)
    (hj : j.toNat < 19 ∨ j.toNat = 30) :
    ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 29 → upd r j x k = r k := by
  intro k k1 k2
  apply upd_ne
  intro e; subst e; omega

end AeadNoLeaksTl
end

section
/-! The first call for a thread (`calloc`, `pthread_setspecific`) and the contract of
`CRYPTO_set_thread_local`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace AeadNoLeaksTl

open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl
open AeadNoLeaksFw VerifiedLibraries.Musl ProofLib

variable {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}

end AeadNoLeaksTl
end

section
/-! `ERR_put_error`: the first call for a thread (`calloc` of the error state, set). -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace AeadNoLeaksTl

open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl
open AeadNoLeaksFw VerifiedLibraries.Musl ProofLib

variable {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}

theorem addr_getTl (pl : Placement) : lib.fnAddr pl getTlSym = pl.base + BitVec.ofNat 64 11336 :=
  fnAddr_of (by decide +kernel)

theorem addr_setTl (pl : Placement) : lib.fnAddr pl setTlSym = pl.base + BitVec.ofNat 64 11484 :=
  fnAddr_of (by decide +kernel)

theorem errBytes_zero : ErrBytesOk (List.replicate 400 0#8) [] := by
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem tlState_nodup {env : LibEnv} {o : TlBlocks} {m : Memory} {F : SepProp}
    (h : m ⊨ tlState env o ∗ F) : (o.blocks.map Prod.fst).Nodup := by
  unfold tlState at h
  rw [sepExists_sepConj, sat_sepExists] at h
  obtain ⟨made, h⟩ := h
  exact repC_nodup (F := tsdView env o made ∗ F) (Satisfies.of_eq h (by unfold repC; ac_rfl))

theorem tlState_sizeAt_none {env : LibEnv} {o : TlBlocks} {m : Memory} {F : SepProp} {q : BitVec 64}
    {cs : List (BitVec 8)} (hc : cs ≠ []) (h : m ⊨ tlState env o ∗ (q ↦ₛ cs) ∗ F) :
    o.blocks.sizeAt q = none := by
  unfold tlState at h
  rw [sepExists_sepConj, sat_sepExists] at h
  obtain ⟨made, h⟩ := h
  exact repC_sizeAt_none hc (F := tsdView env o made ∗ F) (Satisfies.of_eq h (by unfold repC; ac_rfl))

theorem blockWith_range {m : Memory} {A : Libc.AllocLog.Allocator} {p : BitVec 64} {bs : List (BitVec 8)}
    {F : SepProp} (h : m ⊨ Libc.AllocLog.blockWith A p bs ∗ F) (hn : 0 < bs.length) :
    p.toNat + bs.length ≤ 2 ^ 48 := by
  unfold Libc.AllocLog.blockWith at h
  rw [sepConj_assoc, sat_pure_sep] at h
  have h1 := sat_sep_mono h.2 (W.within_split _ _)
  have h2 : m ⊨ UserSpace.within (p ↦ₛ bs) ∗ (UserSpace.within (A.live p bs.length) ∗ F) :=
    Satisfies.of_eq h1 (by ac_rfl)
  exact W.rng_bytes h2 hn

/-- The error state's block fits no allocation: `o` keeps its blocks. -/
theorem growth_nofit {env : LibEnv} {L0 : List Libc.AllocLog.AllocEv} {o : TlBlocks}
    (h : ¬ env.A.fits L0 400) (ho : o.hasState = false) : Growth.Ok .create env L0 o o := by
  cases o with
  | none => exact ⟨trivial, fun _ hF => absurd hF.1 h⟩
  | array a => exact ⟨Or.inl rfl, fun _ hF => absurd hF.1 h⟩
  | both a e => simp [TlBlocks.hasState] at ho

/-- `calloc(400)` succeeded at `p` and the set then found no room for the array: no room for the requests
`o.missing` either. -/
theorem noRoom_after_alloc {env : LibEnv} {s0 sg : State} {o : TlBlocks} {p : BitVec 64} (hp : p ≠ 0#64)
    (hal : p.toNat % Libc.mallocAlign = 0) (hrg : p.toNat + 400 ≤ 2 ^ 48)
    (hlive : Libc.AllocLog.liveAfter (Libc.AllocLog.allocLog s0.trace) p = none)
    (hlog : Libc.AllocLog.allocLog sg.trace = Libc.AllocLog.allocLog s0.trace ++ [.malloc p 400])
    (h : NoRoom env sg (if o = .none then [arraySize] else [])) (ho : o.hasState = false) :
    NoRoom env s0 o.missing := by
  cases o with
  | none =>
    simp only [if_true] at h
    intro hF
    have hF' := hF.2 p hp hal hrg hlive
    apply h
    rw [hlog]
    exact hF'
  | array a =>
    exfalso
    exact h (by simp [Libc.AllocLog.FitsSeq])
  | both a e => simp [TlBlocks.hasState] at ho

end AeadNoLeaksTl
end

section
/-! `ERR_put_error` (text offset 5308). -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace AeadNoLeaksTl

open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl
open AeadNoLeaksFw VerifiedLibraries.Musl ProofLib

theorem errState_ne_zero {m : Memory} {A : Libc.AllocLog.Allocator} {e : BitVec 64} {F : SepProp}
    (h : m ⊨ errState A e ∗ F) : e ≠ 0#64 := by
  unfold errState at h
  rw [sepExists_sepConj, sat_sepExists] at h
  obtain ⟨bs, h⟩ := h
  rw [sepConj_assoc, sat_pure_sep] at h
  obtain ⟨_, h⟩ := h
  unfold Libc.AllocLog.blockWith at h
  rw [sepConj_assoc, sat_pure_sep] at h
  exact h.1.1

end AeadNoLeaksTl
end

section
/-! `ERR_get_error` and `ERR_clear_error`: the lookup of the error state, the removal of the oldest error. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace AeadNoLeaksTl


open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl
open AeadNoLeaksFw VerifiedLibraries.Musl ProofLib

variable {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}

/-- `CRYPTO_get_thread_local(0)`: the error state's address (`NULL` without one), the layer and the trace
unchanged. -/
theorem get_call (hE : EnvOk cpu env ex)
    (hGet : internalOkAll getTlSym (getTlSpec (fr "CRYPTO_get_thread_local"))) (o : TlBlocks)
    {s0 : State} {pc : BitVec 64}
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} {F : SepProp} (hrun : s0.status = .Running)
    (hf : (P env.pl ex).fetchMem m pc = some (.bl ((env.pl.base + BitVec.ofNat 64 11336) - pc)))
    (hal : sp &&& 0b1111#64 = 0#64) (hCL : (P env.pl ex).CodeLoaded m)
    (h0 : (r 0#5).truncate 32 = 0#32)
    (hm : m ⊨ tlState env o ∗ memRegion (sp - 4128#64) 4128 ∗ Lent env.pl ∗ F)
    (hcont : ∀ sf : State, sf.status = .Running → sf.pc = pc + 4#64 → sf.sp = sp → KeptRegs sf r →
      (∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
        (sf.vregs.regs k).truncate 64 = (v k).truncate 64) →
      (P env.pl ex).CodeLoaded sf.mem → sf.regs.regs 0#5 = o.errAddr → sf.trace = s0.trace →
      (sf.mem ⊨ tlState env o ∗ memRegion (sp - 4128#64) 4128 ∗ Lent env.pl ∗ F) →
      Reach cpu (P env.pl ex) sf Q) :
    Reach cpu (P env.pl ex) (mkS s0 pc r sp ps m v) Q := by
  refine Reach.mk hrun hf ?_
  rw [ex_bl, show ∀ a b : BitVec 64, a + (b - a) = b from fun a b => by bv_omega]
  refine call_codeOkAll o hGet.2 hE (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl)
    (addr_getTl env.pl).symm F hrun hal hCL
    (fun sf h => steps_cl h (by simpa only [mkS_mem] using hCL)) ?_ fun sf hret hpost => ?_
  · rw [fr_get]
    show m ⊨ (((⌜_⌝ ∗ tlState env o ∗ memRegion (sp - 4128#64) 4128) ∗ Lent env.pl) ∗ F)
    rw [sepConj_assoc, sepConj_assoc, sat_pure_sep]
    exact ⟨by simpa [State.readReg32, Reg.x0, mkS_readGpr, upd_apply] using h0,
      Satisfies.of_eq hm (by ac_rfl)⟩
  rw [fr_get] at hpost
  have hp : sf.mem ⊨ (⌜sf.readReg64 .x0 = o.errAddr ∧ sf.trace = s0.trace⌝ ∗ tlState env o ∗
      memRegion (sp - 4128#64) 4128) ∗ Lent env.pl ∗ F := hpost
  rw [sepConj_assoc, sat_pure_sep] at hp
  obtain ⟨⟨hx, htg⟩, hp⟩ := hp
  refine hcont sf hret.running (by rw [hret.pc]; simp) hret.sp ?_ hret.vkept hret.code
    (by simpa [Reg.x0, readGpr_eq] using hx) htg (Satisfies.of_eq hp (by ac_rfl))
  intro k k1 k2
  rw [hret.kept k k1 k2, upd_apply, if_neg]
  intro h; subst h; simp at k2

/-! ## The error-state block -/

/-- The block of an error state, opened for reading and writing. -/
theorem errState_open' {m : Memory} {A : Libc.AllocLog.Allocator} {e : BitVec 64} {F : SepProp}
    (h : m ⊨ errState A e ∗ F) :
    ∃ (bs : List (BitVec 8)) (q : List (BitVec 32)), ErrBytesOk bs q ∧
      (e ≠ 0#64 ∧ e.toNat % Libc.mallocAlign = 0) ∧ UserSpace.Range e 400 ∧
      (m ⊨ (e ↦ₛ bs) ∗ (UserSpace.within (A.live e 400) ∗ F)) := by
  unfold errState at h
  rw [sepExists_sepConj, sat_sepExists] at h
  obtain ⟨bs, h⟩ := h
  unfold Libc.AllocLog.blockWith at h
  simp only [sepConj_assoc] at h
  rw [sat_pure_sep] at h
  obtain ⟨⟨q, hbs⟩, h⟩ := h
  rw [sat_pure_sep] at h
  obtain ⟨hea, h⟩ := h
  have hlen : bs.length = 400 := hbs.1
  have hm1 := sat_sep_mono h (W.within_split _ _)
  have hm2 : m ⊨ UserSpace.within (e ↦ₛ bs) ∗ (UserSpace.within (A.live e bs.length) ∗ F) :=
    Satisfies.of_eq hm1 (by ac_rfl)
  have hrng := W.rng_bytes hm2 (by omega)
  rw [hlen] at hrng hm2
  exact ⟨bs, q, hbs, hea, hrng, sat_sep_mono hm2 (W.within_elim _)⟩

/-- Close the block again. -/
theorem errState_close' {m : Memory} {A : Libc.AllocLog.Allocator} {e : BitVec 64} {F : SepProp}
    {bs : List (BitVec 8)} {q : List (BitVec 32)} (ok : ErrBytesOk bs q)
    (hea : e ≠ 0#64 ∧ e.toNat % Libc.mallocAlign = 0) (hrng : UserSpace.Range e 400)
    (h : m ⊨ (e ↦ₛ bs) ∗ (UserSpace.within (A.live e 400) ∗ F)) :
    m ⊨ errState A e ∗ F := by
  have hlen : bs.length = 400 := ok.1
  have fin2 := W.within_pre (W.Bnd_bytes bs e (by rw [hlen]; exact hrng)) h
  have fin3 := Satisfies.of_eq
    (Q := (UserSpace.within (A.live e bs.length) ∗ UserSpace.within (e ↦ₛ bs)) ∗ F)
    fin2 (by rw [hlen]; ac_rfl)
  have fin4 := sat_sep_mono fin3 (W.within_merge _ _)
  unfold errState
  rw [sepExists_sepConj, sat_sepExists]
  refine ⟨bs, ?_⟩
  unfold Libc.AllocLog.blockWith
  simp only [sepConj_assoc]
  rw [sat_pure_sep]
  refine ⟨⟨q, ok⟩, ?_⟩
  rw [sat_pure_sep]
  exact ⟨hea, fin4⟩

/-! ## The ring: removing the oldest entry -/

theorem ringQueue_length (bs : List (BitVec 8)) :
    (ringQueue bs).length = (u32At bs 384 + 16 - u32At bs 388) % 16 := by
  simp [ringQueue]

theorem ringQueue_get (bs : List (BitVec 8)) (j : Nat) (hj : j < (ringQueue bs).length) :
    (ringQueue bs)[j] = BitVec.ofNat 32 (u32At bs (24 * ((u32At bs 388 + 1 + j) % 16) + 16)) := by
  simp [ringQueue]

/-- The bytes after `ERR_get_error` removed entry `i`: entry zeroed, `bottom = i`. -/
def popEntry (bs : List (BitVec 8)) (i : Nat) : List (BitVec 8) :=
  splice (splice (splice (splice bs (24 * i) (unpack64 0#64)) (24 * i + 8) (unpack64 0#64))
    (24 * i + 16) (unpack64 0#64)) 388 (unpack32 (BitVec.ofNat 32 i))

theorem popEntry_length (bs : List (BitVec 8)) (i : Nat) (hl : bs.length = 400) (hi : i < 16) :
    (popEntry bs i).length = 400 := by
  have e64 : ∀ w : BitVec 64, (unpack64 w).length = 8 := fun w => by simp
  unfold popEntry
  have a := len1 bs (24 * i) (unpack64 0#64) 400 hl (by rw [e64]; omega)
  have b := len1 _ (24 * i + 8) (unpack64 0#64) 400 a (by rw [e64]; omega)
  have c := len1 _ (24 * i + 16) (unpack64 0#64) 400 b (by rw [e64]; omega)
  exact len1 _ 388 _ 400 c (by simp)

theorem popEntry_slice (bs : List (BitVec 8)) (i : Nat) (hl : bs.length = 400) (hi : i < 16)
    (o k : Nat) (hk : o + k ≤ 400) (h1 : o + k ≤ 24 * i ∨ 24 * i + 24 ≤ o)
    (h2 : o + k ≤ 388 ∨ 392 ≤ o) :
    ((popEntry bs i).drop o).take k = (bs.drop o).take k := by
  have e64 : ∀ w : BitVec 64, (unpack64 w).length = 8 := fun w => by simp
  have a := len1 bs (24 * i) (unpack64 0#64) 400 hl (by rw [e64]; omega)
  have b := len1 _ (24 * i + 8) (unpack64 0#64) 400 a (by rw [e64]; omega)
  have c := len1 _ (24 * i + 16) (unpack64 0#64) 400 b (by rw [e64]; omega)
  unfold popEntry
  rw [splice_slice_ne _ _ _ _ _ (by simp; omega) (by omega) (by simp; omega),
    splice_slice_ne _ _ _ _ _ (by rw [e64]; omega) (by omega) (by rw [e64]; omega),
    splice_slice_ne _ _ _ _ _ (by rw [e64]; omega) (by omega) (by rw [e64]; omega),
    splice_slice_ne _ _ _ _ _ (by rw [e64]; omega) (by omega) (by rw [e64]; omega)]

theorem popEntry_data (bs : List (BitVec 8)) (i : Nat) (hl : bs.length = 400) (hi : i < 16) :
    u64At (popEntry bs i) (24 * i + 8) = 0 := by
  have e64 : ∀ w : BitVec 64, (unpack64 w).length = 8 := fun w => by simp
  have a := len1 bs (24 * i) (unpack64 0#64) 400 hl (by rw [e64]; omega)
  have b := len1 _ (24 * i + 8) (unpack64 0#64) 400 a (by rw [e64]; omega)
  have c := len1 _ (24 * i + 16) (unpack64 0#64) 400 b (by rw [e64]; omega)
  unfold popEntry
  rw [u64At_ne _ _ _ _ (by simp; omega) (by omega) (by simp; omega),
    u64At_ne _ _ _ _ (by rw [e64]; omega) (by omega) (by rw [e64]; omega)]
  exact u64At_zero _ _ (by rw [a]; omega)

theorem popEntry_bottom (bs : List (BitVec 8)) (i : Nat) (hl : bs.length = 400) (hi : i < 16) :
    u32At (popEntry bs i) 388 = i := by
  have e64 : ∀ w : BitVec 64, (unpack64 w).length = 8 := fun w => by simp
  have a := len1 bs (24 * i) (unpack64 0#64) 400 hl (by rw [e64]; omega)
  have b := len1 _ (24 * i + 8) (unpack64 0#64) 400 a (by rw [e64]; omega)
  have c := len1 _ (24 * i + 16) (unpack64 0#64) 400 b (by rw [e64]; omega)
  unfold popEntry
  rw [u32At_eq _ _ _ (by rw [c]; omega), BitVec.toNat_ofNat]
  omega

theorem ring_pop {bs : List (BitVec 8)} {q : List (BitVec 32)} (h : ErrBytesOk bs q)
    (i : Nat) (hi : i = (u32At bs 388 + 1) % 16) (hne : u32At bs 388 ≠ u32At bs 384) :
    q.headD 0#32 = BitVec.ofNat 32 (u32At bs (24 * i + 16)) ∧
      ErrBytesOk (popEntry bs i) q.tail := by
  obtain ⟨hl, htop, hbot, hfree, hdata, hq⟩ := h
  have hi16 : i < 16 := by omega
  have hqlen : q.length = (u32At bs 384 + 16 - u32At bs 388) % 16 := by
    rw [← hq, ringQueue_length]
  have hpos : 0 < q.length := by omega
  have hget : ∀ j (hj : j < q.length),
      q[j] = BitVec.ofNat 32 (u32At bs (24 * ((u32At bs 388 + 1 + j) % 16) + 16)) := by
    intro j hj
    subst hq
    exact ringQueue_get bs j hj
  have out := fun o k hk h1 h2 => popEntry_slice bs i hl hi16 o k hk h1 h2
  have n384 : u32At (popEntry bs i) 384 = u32At bs 384 := by
    unfold u32At; rw [out 384 4 (by omega) (by omega) (by omega)]
  have n388 := popEntry_bottom bs i hl hi16
  refine ⟨?_, popEntry_length bs i hl hi16, by omega, by omega, ?_, ?_, ?_⟩
  · have h0 := hget 0 hpos
    have : q.headD 0#32 = q[0] := by
      cases q with
      | nil => simp at hpos
      | cons a l => rfl
    rw [this, h0, hi, Nat.add_zero]
  · unfold u64At
    rw [out 392 8 (by omega) (by omega) (by omega)]
    exact hfree
  · intro k hk
    by_cases hki : k = i
    · rw [hki]; exact popEntry_data bs i hl hi16
    · unfold u64At
      rw [out (24 * k + 8) 8 (by omega) (by omega) (by omega)]
      exact hdata k hk
  · have hlen : (ringQueue (popEntry bs i)).length = q.tail.length := by
      rw [ringQueue_length, n384, n388, List.length_tail]
      omega
    apply List.ext_getElem hlen
    intro j h1 h2
    rw [ringQueue_get _ j h1, n388, List.getElem_tail]
    rw [List.length_tail] at h2
    rw [hget (j + 1) (by omega)]
    have hidx : (i + 1 + j) % 16 = (u32At bs 388 + 1 + (j + 1)) % 16 := by omega
    have hne' : (u32At bs 388 + 1 + (j + 1)) % 16 ≠ i := by omega
    rw [hidx]
    have e : u32At (popEntry bs i) (24 * ((u32At bs 388 + 1 + (j + 1)) % 16) + 16) =
        u32At bs (24 * ((u32At bs 388 + 1 + (j + 1)) % 16) + 16) := by
      exact congrArg leVal (out (24 * ((u32At bs 388 + 1 + (j + 1)) % 16) + 16) 4 (by omega)
        (by omega) (by omega))
    rw [e]

/-! ## Small facts -/

theorem and15' (n : Nat) (h : n < 16) :
    (BitVec.ofNat 32 n + 1#32) &&& 15#32 = BitVec.ofNat 32 ((n + 1) % 16) := and15 n h

theorem tr32' (x : BitVec 32) : (x.zeroExtend 64).truncate 32 = x := tr32 x

theorem mul24' (e : BitVec 64) (t : Nat) (h : t < 16) :
    e + (BitVec.ofNat 32 t).zeroExtend 64 * (24#32).zeroExtend 64 = e + BitVec.ofNat 64 (24 * t) :=
  mul24 e t h

/-! ## `ERR_get_error` -/

/-- The saved registers of `ERR_get_error`'s frame. -/
def GSaved (A : BitVec 64) (r0 : BitVec 5 → BitVec 64) : SepProp :=
  (A ↦₆₄ r0 29#5) ∗ ((A + 8#64) ↦₆₄ r0 30#5) ∗ ((A + 16#64) ↦₆₄ r0 22#5) ∗
    ((A + 24#64) ↦₆₄ r0 21#5) ∗ ((A + 32#64) ↦₆₄ r0 20#5) ∗ ((A + 40#64) ↦₆₄ r0 19#5)

/-- The goal of a run of `ERR_get_error`. -/
abbrev GGoal (env : LibEnv) (cpu : V2.Cpu) (o : TlBlocks) (R : SepProp) (s0 : State) : State → Prop :=
  Outcome env.pl (putErrorSpec 4240 repC cpu env) o R s0


/-- The out-of-memory outcome the contract allows: the process ends, there being no room for what the error
state lacks. -/
theorem qq_oom {fr : Nat} {s0 sf : State} {o : TlBlocks} {R F : SepProp} (hs : sf.status = .OutOfMemory)
    (hno : NoRoom env s0 o.missing) (h : sf.mem ⊨ R ∗ F) :
    Outcome env.pl (putErrorSpec fr repC cpu env) o R s0 sf := by
  refine Or.inr (Or.inr (Or.inr ⟨hs, ?_⟩))
  show sf.mem ⊨ ⌜NoRoom env s0 o.missing⌝ ∗ R
  rw [sat_pure_sep]
  exact ⟨hno, sat_drop_right h⟩

theorem get_oom {s0 sf : State} {o : TlBlocks} {R F : SepProp} (hs : sf.status = .OutOfMemory)
    (hno : NoRoom env s0 o.missing) (h : sf.mem ⊨ R ∗ F) : GGoal env cpu o R s0 sf :=
  qq_oom hs hno h

/-- The epilogue at 4932. -/
theorem get_epilogue (hE : EnvOk cpu env ex) (s0 : State) (R : SepProp) (o o' : TlBlocks) (A : BitVec 64)
    (hal : A &&& 0b1111#64 = 0#64) (esp : s0.sp = A + 48#64)
    (hgr : Growth.Ok .create env (Libc.AllocLog.allocLog s0.trace) o o')
    (st : State) (hln : Libc.AllocLog.LogsNet s0 st (o.blocks ++ []) (o'.blocks ++ []))
    (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
    (v : BitVec 5 → BitVec 128) (hrun : st.status = .Running) (hCL : (P env.pl ex).CodeLoaded m)
    (hk : ∀ k : BitVec 5, 23 ≤ k.toNat → k.toNat < 29 → r k = s0.regs.regs k)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (v k).truncate 64 = (s0.vregs.regs k).truncate 64)
    (hm : m ⊨ libState repC env o' (Libc.AllocLog.allocLog st.trace) ∗
      memRegion (A - 4192#64) 4192 ∗ GSaved A s0.regs.regs ∗ Lent env.pl ∗ R) :
    Reach cpu (P env.pl ex) (mkS st (env.pl.base + BitVec.ofNat 64 4932) r A ps m v)
      (GGoal env cpu o R s0) := by
  have hP := placeable hE
  obtain ⟨r0, er0⟩ : ∃ r0, r0 = s0.regs.regs := ⟨_, rfl⟩
  replace hm := putPost_intro hgr hln hm
  rw [← er0] at hk hm
  obtain ⟨M, eM⟩ : ∃ M : SepProp, M = (PutPost env o s0 st ∗ memRegion (A - 4192#64) 4192 ∗ Lent env.pl ∗ R) :=
    ⟨_, rfl⟩
  have h0 : m ⊨ GSaved A r0 ∗ M := Satisfies.of_eq hm (by rw [eM]; ac_rfl)
  unfold GSaved at h0
  have g29 : m ⊨ (A ↦₆₄ r0 29#5) ∗ (((A + 8#64) ↦₆₄ r0 30#5) ∗ ((A + 16#64) ↦₆₄ r0 22#5) ∗
      ((A + 24#64) ↦₆₄ r0 21#5) ∗ ((A + 32#64) ↦₆₄ r0 20#5) ∗ ((A + 40#64) ↦₆₄ r0 19#5) ∗ M) :=
    Satisfies.of_eq h0 (by ac_rfl)
  have g30 : m ⊨ ((A + 8#64) ↦₆₄ r0 30#5) ∗ ((A ↦₆₄ r0 29#5) ∗ ((A + 16#64) ↦₆₄ r0 22#5) ∗
      ((A + 24#64) ↦₆₄ r0 21#5) ∗ ((A + 32#64) ↦₆₄ r0 20#5) ∗ ((A + 40#64) ↦₆₄ r0 19#5) ∗ M) :=
    Satisfies.of_eq h0 (by ac_rfl)
  have g22 : m ⊨ ((A + 16#64) ↦₆₄ r0 22#5) ∗ ((A ↦₆₄ r0 29#5) ∗ ((A + 8#64) ↦₆₄ r0 30#5) ∗
      ((A + 24#64) ↦₆₄ r0 21#5) ∗ ((A + 32#64) ↦₆₄ r0 20#5) ∗ ((A + 40#64) ↦₆₄ r0 19#5) ∗ M) :=
    Satisfies.of_eq h0 (by ac_rfl)
  have g21 : m ⊨ ((A + 24#64) ↦₆₄ r0 21#5) ∗ ((A ↦₆₄ r0 29#5) ∗ ((A + 8#64) ↦₆₄ r0 30#5) ∗
      ((A + 16#64) ↦₆₄ r0 22#5) ∗ ((A + 32#64) ↦₆₄ r0 20#5) ∗ ((A + 40#64) ↦₆₄ r0 19#5) ∗ M) :=
    Satisfies.of_eq h0 (by ac_rfl)
  have g20 : m ⊨ ((A + 32#64) ↦₆₄ r0 20#5) ∗ ((A ↦₆₄ r0 29#5) ∗ ((A + 8#64) ↦₆₄ r0 30#5) ∗
      ((A + 16#64) ↦₆₄ r0 22#5) ∗ ((A + 24#64) ↦₆₄ r0 21#5) ∗ ((A + 40#64) ↦₆₄ r0 19#5) ∗ M) :=
    Satisfies.of_eq h0 (by ac_rfl)
  have g19 : m ⊨ ((A + 40#64) ↦₆₄ r0 19#5) ∗ ((A ↦₆₄ r0 29#5) ∗ ((A + 8#64) ↦₆₄ r0 30#5) ∗
      ((A + 16#64) ↦₆₄ r0 22#5) ∗ ((A + 24#64) ↦₆₄ r0 21#5) ∗ ((A + 32#64) ↦₆₄ r0 20#5) ∗ M) :=
    Satisfies.of_eq h0 (by ac_rfl)
  have e40 : A + 32#64 + 8#64 = A + 40#64 := by bv_omega
  have e24 : A + 16#64 + 8#64 = A + 24#64 := by bv_omega
  refine Reach.mk hrun (c_4932 hP hCL) ?_
  rw [ex_mov32 _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrun (c_4936 hP hCL) ?_
  rw [ex_ldp64_sp _ _ (by decide) (by decide) _ hal (sat64_read g20).2.1
    (by rw [e40]; exact (sat64_read g19).2.1), e40, (sat64_read g20).1, (sat64_read g19).1, pc4]
  refine Reach.mk hrun (c_4940 hP hCL) ?_
  rw [ex_ldp64_sp _ _ (by decide) (by decide) _ hal (sat64_read g22).2.1
    (by rw [e24]; exact (sat64_read g21).2.1), e24, (sat64_read g22).1, (sat64_read g21).1, pc4]
  refine Reach.mk hrun (c_4944 hP hCL) ?_
  rw [ex_ldp64_post_sp _ _ (by decide) (by decide) _ hal (sat64_read g29).2.1
    (sat64_read g30).2.1, (sat64_read g29).1, (sat64_read g30).1, pc4]
  rw [show A + 0x30#64 = s0.sp by rw [esp]]
  refine Reach.mk hrun (c_4948 hP hCL) ?_
  rw [ex_ret]
  refine Reach.done (outcome_of_done (done_of_mkS hrun ?_ rfl ?_ hv ?_))
  · rw [upd_same, er0]
  · intro k hk1 hk2
    rw [← er0]
    by_cases h19 : k = 19#5
    · subst h19; simp (disch := decide) only [upd_ne, upd_same]
    by_cases h20 : k = 20#5
    · subst h20; simp (disch := decide) only [upd_ne, upd_same]
    by_cases h21 : k = 21#5
    · subst h21; simp (disch := decide) only [upd_ne, upd_same]
    by_cases h22 : k = 22#5
    · subst h22; simp (disch := decide) only [upd_ne, upd_same]
    by_cases h29 : k = 29#5
    · subst h29; simp (disch := decide) only [upd_ne, upd_same]
    have n30 : k ≠ 30#5 := by intro h; subst h; simp at hk2
    have n0 : k ≠ 0#5 := by intro h; subst h; simp at hk1
    simp (disch := assumption) only [upd_ne]
    have a : ∀ j : Nat, j < 32 → k ≠ BitVec.ofNat 5 j → k.toNat ≠ j := fun j hj h e =>
      h (BitVec.eq_of_toNat_eq (by simp [e, Nat.mod_eq_of_lt hj]))
    have a1 := a 19 (by omega) h19
    have a2 := a 20 (by omega) h20
    have a3 := a 21 (by omega) h21
    have a4 := a 22 (by omega) h22
    have a6 := a 29 (by omega) h29
    exact hk k (by omega) (by omega)
  · have eframe : stackFrame s0 4240 = memRegion (A - 4192#64) 4240 := by
      show memRegion (s0.sp - BitVec.ofNat 64 4240) 4240 = _
      rw [esp, show A + 48#64 - BitVec.ofNat 64 4240 = A - 4192#64 by bv_omega]
    show m ⊨ (PutPost env o s0 st ∗ stackFrame s0 4240) ∗ Lent env.pl ∗ R
    rw [eframe, sepConj_assoc]
    have a1 : m ⊨ ((A + 32#64) ↦₆₄ r0 20#5) ∗ ((A + 32#64 + 8#64) ↦₆₄ r0 19#5) ∗
        ((A ↦₆₄ r0 29#5) ∗ ((A + 8#64) ↦₆₄ r0 30#5) ∗ ((A + 16#64) ↦₆₄ r0 22#5) ∗
        ((A + 16#64 + 8#64) ↦₆₄ r0 21#5) ∗ M) :=
      Satisfies.of_eq h0 (by rw [e40, e24]; ac_rfl)
    have a2 := sat_cells2_region a1
    have a3 : m ⊨ ((A + 16#64) ↦₆₄ r0 22#5) ∗ ((A + 16#64 + 8#64) ↦₆₄ r0 21#5) ∗
        ((A ↦₆₄ r0 29#5) ∗ ((A + 8#64) ↦₆₄ r0 30#5) ∗ memRegion (A + 32#64) 16 ∗ M) :=
      Satisfies.of_eq a2 (by ac_rfl)
    have a4 := sat_cells2_region a3
    have a5 : m ⊨ (A ↦₆₄ r0 29#5) ∗ ((A + 8#64) ↦₆₄ r0 30#5) ∗ (memRegion (A + 16#64) 16 ∗
        memRegion (A + 32#64) 16 ∗ M) := Satisfies.of_eq a4 (by ac_rfl)
    have a6 := sat_cells2_region a5
    have b1 : m ⊨ memRegion (A + 16#64) 16 ∗ memRegion (A + 32#64) 16 ∗ (memRegion A 16 ∗ M) :=
      Satisfies.of_eq a6 (by ac_rfl)
    have b2 := sat_merge (n := 16) (k := 16) (by bv_omega) (by omega) (by omega) b1
    have b3 : m ⊨ memRegion A 16 ∗ memRegion (A + 16#64) (16 + 16) ∗ M :=
      Satisfies.of_eq b2 (by ac_rfl)
    have b4 := sat_merge (n := 16) (k := 32) rfl (by omega) (by omega) b3
    rw [eM] at b4
    have b5 : m ⊨ memRegion (A - 4192#64) 4192 ∗ memRegion A (16 + (16 + 16)) ∗
        (PutPost env o s0 st ∗ Lent env.pl ∗ R) :=
      Satisfies.of_eq b4 (by ac_rfl)
    have b6 := sat_merge (n := 4192) (k := 48) (by bv_omega) (by omega) (by omega) b5
    exact Satisfies.of_eq b6 (by ac_rfl)

/-- Return 0 from 4928. -/
theorem get_zero (hE : EnvOk cpu env ex) (s0 : State) (R : SepProp) (o o' : TlBlocks) (A : BitVec 64)
    (hal : A &&& 0b1111#64 = 0#64) (esp : s0.sp = A + 48#64)
    (hgr : Growth.Ok .create env (Libc.AllocLog.allocLog s0.trace) o o')
    (st : State) (hln : Libc.AllocLog.LogsNet s0 st (o.blocks ++ []) (o'.blocks ++ []))
    (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
    (v : BitVec 5 → BitVec 128) (hrun : st.status = .Running) (hCL : (P env.pl ex).CodeLoaded m)
    (hk : ∀ k : BitVec 5, 23 ≤ k.toNat → k.toNat < 29 → r k = s0.regs.regs k)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (v k).truncate 64 = (s0.vregs.regs k).truncate 64)
    (hm : m ⊨ libState repC env o' (Libc.AllocLog.allocLog st.trace) ∗
      memRegion (A - 4192#64) 4192 ∗ GSaved A s0.regs.regs ∗ Lent env.pl ∗ R) :
    Reach cpu (P env.pl ex) (mkS st (env.pl.base + BitVec.ofNat 64 4928) r A ps m v)
      (GGoal env cpu o R s0) := by
  have hP := placeable hE
  refine Reach.mk hrun (c_4928 hP hCL) ?_
  rw [ex_mov32_xzr _ (by decide), pc4]
  refine get_epilogue hE s0 R o o' A hal esp hgr st hln _ ps m v hrun hCL
    (fun k k1 k2 => ?_) hv hm
  have : k ≠ 20#5 := by intro h; subst h; simp at k1
  rw [upd_ne _ _ this]; exact hk k k1 k2

/-- From 4824 with the error state at `x19`, the blocks `.both a p`: remove the oldest error. -/
theorem get_pop (hE : EnvOk cpu env ex) (s0 : State) (R : SepProp) (o : TlBlocks) (A a p : BitVec 64)
    (hal : A &&& 0b1111#64 = 0#64) (esp : s0.sp = A + 48#64)
    (hgr : Growth.Ok .create env (Libc.AllocLog.allocLog s0.trace) o (.both a p))
    (st : State) (hln : Libc.AllocLog.LogsNet s0 st (o.blocks ++ []) ((TlBlocks.both a p).blocks ++ []))
    (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
    (v : BitVec 5 → BitVec 128) (hrun : st.status = .Running) (hCL : (P env.pl ex).CodeLoaded m)
    (h19 : r 19#5 = p)
    (hk : ∀ k : BitVec 5, 23 ≤ k.toNat → k.toNat < 29 → r k = s0.regs.regs k)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (v k).truncate 64 = (s0.vregs.regs k).truncate 64)
    (hm : m ⊨ tlState env (.both a p) ∗ env.A.pool (Libc.AllocLog.allocLog st.trace) ∗
      Libc.errnoAny env.ea ∗ memRegion (A - 4192#64) 4192 ∗ GSaved A s0.regs.regs ∗ Lent env.pl ∗ R) :
    Reach cpu (P env.pl ex) (mkS st (env.pl.base + BitVec.ofNat 64 4824) r A ps m v)
      (GGoal env cpu o R s0) := by
  have hP := placeable hE
  obtain ⟨X, hmX, hXfold⟩ := tlBoth_split hm
  clear hm
  obtain ⟨G, eG⟩ : ∃ G : SepProp, G = (X ∗ env.A.pool (Libc.AllocLog.allocLog st.trace) ∗
      Libc.errnoAny env.ea ∗ memRegion (A - 4192#64) 4192 ∗ GSaved A s0.regs.regs ∗ Lent env.pl ∗ R) :=
    ⟨_, rfl⟩
  rw [← eG] at hmX
  obtain ⟨bs, q, hbs, hea, hrng, hb⟩ := errState_open' hmX
  have hlen : bs.length = 400 := hbs.1
  obtain ⟨G1, eG1⟩ : ∃ G1 : SepProp, G1 = (UserSpace.within (env.A.live p 400) ∗ G) := ⟨_, rfl⟩
  rw [← eG1] at hb
  obtain ⟨T, eT⟩ : ∃ T, T = u32At bs 384 := ⟨_, rfl⟩
  obtain ⟨B, eB⟩ : ∃ B, B = u32At bs 388 := ⟨_, rfl⟩
  have hT : T < 16 := eT ▸ hbs.2.1
  have hB : B < 16 := eB ▸ hbs.2.2.1
  have rT := sat_read32' hb 384 (by omega)
  have rB := sat_read32' hb 388 (by omega)
  rw [← eT] at rT
  rw [← eB] at rB
  -- the state with the error state unchanged
  have back : ∀ (mm : Memory) (bs' : List (BitVec 8)) (q' : List (BitVec 32)), ErrBytesOk bs' q' →
      (mm ⊨ (p ↦ₛ bs') ∗ G1) →
      mm ⊨ libState repC env (.both a p) (Libc.AllocLog.allocLog st.trace) ∗
        memRegion (A - 4192#64) 4192 ∗ GSaved A s0.regs.regs ∗ Lent env.pl ∗ R := by
    intro mm bs' q' ok h
    rw [eG1] at h
    have h1 := errState_close' ok hea hrng h
    rw [eG] at h1
    have h2 := hXfold _ _ h1
    exact libState_intro (Satisfies.of_eq h2 (by ac_rfl))
  refine Reach.mk hrun (c_4824 hP hCL) ?_
  rw [ex_ldr32_gpr _ _ (by decide) (by decide) _ (by rw [h19]; exact rB.1), h19,
    show m.read32 (p + 0x184#64) = BitVec.ofNat 32 B from rB.2, pc4]
  refine Reach.mk hrun (c_4828 hP hCL) ?_
  rw [ex_ldr32_gpr _ _ (by decide) (by decide) _
    (by rw [upd_ne _ _ (by decide), h19]; exact rT.1), upd_ne _ _ (by decide), h19,
    show m.read32 (p + 0x180#64) = BitVec.ofNat 32 T from rT.2, pc4]
  refine Reach.mk hrun (c_4832 hP hCL) ?_
  rw [ex_cmp32_reg _ _ _ _ _ _ _ _ _ _ (by decide) (by decide), pc4]
  simp (disch := decide) only [upd_ne, upd_same, tr32']
  obtain ⟨ps2, eps2⟩ : ∃ ps2, ps2 =
      (AddWithCarry32 (BitVec.ofNat 32 B) (~~~(BitVec.ofNat 32 T)) true).2 := ⟨_, rfl⟩
  rw [← eps2]
  have hz : ps2.z = decide (B = T) := by
    rw [eps2, cmp32_z]
    have : (BitVec.ofNat 32 B = BitVec.ofNat 32 T) ↔ B = T := by
      constructor
      · intro h
        have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at this
        omega
      · intro h; rw [h]
    simp only [this]
  refine Reach.mk hrun (c_4836 hP hCL) ?_
  rw [ex_bcond]
  by_cases hemp : B = T
  · have hc : ConditionHolds .EQ ps2 = true := by simp [ConditionHolds, hz, hemp]
    rw [hc, if_pos rfl, show env.pl.base + BitVec.ofNat 64 4836 + 0x5c#64 =
      env.pl.base + BitVec.ofNat 64 4928 from pc_add _ _ 92]
    refine get_zero hE s0 R o (.both a p) A hal esp hgr st hln _ _ m v hrun hCL
      (fun k k1 k2 => ?_) hv ?_
    · have n8 : k ≠ 8#5 := by intro h; subst h; simp at k1
      have n9 : k ≠ 9#5 := by intro h; subst h; simp at k1
      rw [upd_ne _ _ n9, upd_ne _ _ n8]; exact hk k k1 k2
    exact back m bs q hbs hb
  have hc : ConditionHolds .EQ ps2 = false := by simp [ConditionHolds, hz, hemp]
  rw [hc, if_neg (by simp), pc4]
  obtain ⟨i, ei⟩ : ∃ i, i = (B + 1) % 16 := ⟨_, rfl⟩
  have hi : i < 16 := by omega
  have pop := ring_pop hbs i (by rw [← eB]; exact ei) (by rw [← eB, ← eT]; exact hemp)
  refine Reach.mk hrun (c_4840 hP hCL) ?_
  rw [ex_add32_imm _ _ _ _ _ _ _ _ _ _ (by decide) (by decide), pc4]
  simp (disch := decide) only [upd_ne, upd_same, tr32']
  refine Reach.mk hrun (c_4844 hP hCL) ?_
  rw [ex_and32_imm _ _ _ _ _ _ _ _ _ _ (by decide) (by decide), pc4]
  simp only [upd_same, tr32']
  rw [show (BitVec.ofNat 32 B + ((0x001#12 : BitVec 12).zeroExtend 64).truncate 32) &&&
    (0x0000000f0000000f#64 : BitVec 64).truncate 32 = BitVec.ofNat 32 i from by
      rw [ei]; exact and15' B hB]
  refine Reach.mk hrun (c_4848 hP hCL) ?_
  rw [ex_movz32 _ (by decide), pc4]
  refine Reach.mk hrun (c_4852 hP hCL) ?_
  rw [ex_umaddl _ _ _ _ _ _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide), pc4]
  simp (disch := decide) only [upd_ne, upd_same, h19, tr32']
  rw [show p + (BitVec.ofNat 32 i).zeroExtend 64 *
      (((0x0018#16 : BitVec 16).zeroExtend 64).truncate 32).zeroExtend 64 =
      p + BitVec.ofNat 64 (24 * i) from mul24' p i hi]
  -- ldr x0, [x22, #8]; ldr w20, [x22, #16]
  have hdn : DataNull bs := DataNull.of_ok hbs
  have hrd' : m.read64 (p + BitVec.ofNat 64 (24 * i) + 8#64) = 0#64 ∧
      m.canRead (p + BitVec.ofNat 64 (24 * i) + 8#64) 8 = true := by
    rw [show p + BitVec.ofNat 64 (24 * i) + 8#64 = p + BitVec.ofNat 64 (24 * i + 8) by
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat]]
    exact hdn.read hb i (by omega)
  refine Reach.mk hrun (c_4856 hP hCL) ?_
  rw [ex_ldr64_gpr _ _ (by decide) (by decide) _ (by rw [upd_same]; exact hrd'.2), upd_same,
    hrd'.1, pc4]
  have r16 := sat_read32' hb (24 * i + 16) (by omega)
  have e16 : p + BitVec.ofNat 64 (24 * i) + 16#64 = p + BitVec.ofNat 64 (24 * i + 16) := by
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_add_ofNat]
  obtain ⟨c, ec⟩ : ∃ c : BitVec 32, c = BitVec.ofNat 32 (u32At bs (24 * i + 16)) := ⟨_, rfl⟩
  rw [← ec] at r16
  refine Reach.mk hrun (c_4860 hP hCL) ?_
  rw [ex_ldr32_gpr _ _ (by decide) (by decide) _
    (by rw [upd_ne _ _ (by decide), upd_same]; show m.canRead (_ + 16#64) 4 = true
        rw [e16]; exact r16.1), upd_ne _ _ (by decide), upd_same,
    show m.read32 (p + BitVec.ofNat 64 (24 * i) + 0x10#64) = c from by
      show m.read32 (_ + 16#64) = c
      rw [e16]; exact r16.2, pc4]
  -- bl free(NULL)
  have hpre : m ⊨ (env.A.pool (Libc.AllocLog.allocLog st.trace) ∗ memRegion (A - 4096#64) 4096) ∗
      ((p ↦ₛ bs) ∗ (UserSpace.within (env.A.live p 400) ∗ memRegion (A - 4192#64) 96 ∗ X ∗
        Libc.errnoAny env.ea ∗ GSaved A s0.regs.regs ∗ Lent env.pl ∗ R)) := by
    have h1 : m ⊨ memRegion (A - 4192#64) (96 + 4096) ∗ ((p ↦ₛ bs) ∗
        (UserSpace.within (env.A.live p 400) ∗ env.A.pool (Libc.AllocLog.allocLog st.trace) ∗ X ∗
        Libc.errnoAny env.ea ∗ GSaved A s0.regs.regs ∗ Lent env.pl ∗ R)) :=
      Satisfies.of_eq hb (by rw [eG1, eG]; ac_rfl)
    have h2 := sat_split (n := 96) (k := 4096) (by omega) h1
    rw [show A - 4192#64 + BitVec.ofNat 64 96 = A - 4096#64 by bv_omega] at h2
    exact Satisfies.of_eq h2 (by ac_rfl)
  obtain ⟨F', eF⟩ : ∃ F' : SepProp, F' = (UserSpace.within (env.A.live p 400) ∗
      memRegion (A - 4192#64) 96 ∗ X ∗ Libc.errnoAny env.ea ∗ GSaved A s0.regs.regs ∗
      Lent env.pl ∗ R) := ⟨_, rfl⟩
  rw [← eF] at hpre
  refine bl_hook' hE extern_free (Libc.AllocLog.freeSpec env.A) (0#64, [], st.trace)
    (free_hook (hooksOk hE))
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) ((p ↦ₛ bs) ∗ F') hrun
    (c_4864 hP hCL) hal hCL ?_ fun sf r1 r2 r3 r4 r5 r6 hq => ?_
  · show m ⊨ (⌜_ ∧ _⌝ ∗ (env.A.pool (Libc.AllocLog.allocLog st.trace) ∗
        (if (0#64 : BitVec 64) = 0#64 then emp
          else env.A.live 0#64 ([] : List (BitVec 8)).length ∗ ((0#64 : BitVec 64) ↦ₛ []))) ∗
        stackAt A externStack) ∗ _
    rw [if_pos rfl, sepConj_emp, show stackAt A externStack = memRegion (A - 4096#64) 4096 from rfl,
      sepConj_assoc, sat_pure_sep]
    refine ⟨⟨?_, rfl⟩, hpre⟩
    simp [Reg.x0]
  have hq0 : sf.mem ⊨ ((⌜sf.trace = st.trace⌝ ∗ env.A.pool (Libc.AllocLog.allocLog st.trace)) ∗
      memRegion (A - 4096#64) 4096) ∗ ((p ↦ₛ bs) ∗ F') := hq
  rw [sepConj_assoc, sepConj_assoc, sat_pure_sep] at hq0
  obtain ⟨htg, hq'⟩ := hq0
  rw [← mkS_self sf, r2, r3, pc4]
  obtain ⟨rf, erf⟩ : ∃ rf, rf = sf.regs.regs := ⟨_, rfl⟩
  rw [← erf]
  have h22 : rf 22#5 = p + BitVec.ofNat 64 (24 * i) := by
    rw [erf, r4 22#5 (by decide) (by decide)]
    simp (disch := decide) only [upd_ne, upd_same]
  have h19' : rf 19#5 = p := by
    rw [erf, r4 19#5 (by decide) (by decide)]
    simp (disch := decide) only [upd_ne, upd_same, h19]
  have h20' : rf 20#5 = c.zeroExtend 64 := by
    rw [erf, r4 20#5 (by decide) (by decide)]
    simp (disch := decide) only [upd_ne, upd_same]
  have h21' : rf 21#5 = (BitVec.ofNat 32 i).zeroExtend 64 := by
    rw [erf, r4 21#5 (by decide) (by decide)]
    simp (disch := decide) only [upd_ne, upd_same]
  have hkf : ∀ k : BitVec 5, 23 ≤ k.toNat → k.toNat < 29 → rf k = s0.regs.regs k := by
    intro k k1 k2
    have a : ∀ j : BitVec 5, j.toNat < 23 → k ≠ j := fun j hj h => by subst h; omega
    have n29 : k ≠ 29#5 := by intro h; subst h; simp at k2
    have n30 : k ≠ 30#5 := by intro h; subst h; simp at k2
    rw [erf, r4 k (by omega) (by omega)]
    simp only [upd_ne _ _ n30, upd_ne _ _ (a 0#5 (by decide)), upd_ne _ _ (a 20#5 (by decide)),
      upd_ne _ _ (a 22#5 (by decide)), upd_ne _ _ (a 8#5 (by decide)),
      upd_ne _ _ (a 21#5 (by decide)), upd_ne _ _ (a 9#5 (by decide))]
    exact hk k k1 k2
  have hvf : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (sf.vregs.regs k).truncate 64 = (s0.vregs.regs k).truncate 64 := by
    intro k k1 k2; rw [r5 k k1 k2]; exact hv k k1 k2
  have e64 : ∀ w : BitVec 64, (unpack64 w).length = 8 := fun w => by simp
  have hb' : sf.mem ⊨ (p ↦ₛ bs) ∗ (env.A.pool (Libc.AllocLog.allocLog st.trace) ∗
      memRegion (A - 4096#64) 4096 ∗ F') :=
    Satisfies.of_eq hq' (by ac_rfl)
  have la := len1 bs (24 * i) (unpack64 0#64) 400 hlen (by rw [e64]; omega)
  have lb := len1 _ (24 * i + 8) (unpack64 0#64) 400 la (by rw [e64]; omega)
  have lc := len1 _ (24 * i + 16) (unpack64 0#64) 400 lb (by rw [e64]; omega)
  have wa := sat_write64' hb' (24 * i) (by omega) 0#64
  have wb := sat_write64' wa.2 (24 * i + 8) (by omega) 0#64
  have wb0 := sat_write64' hb' (24 * i + 8) (by omega) 0#64
  have wc := sat_write64' wb.2 (24 * i + 16) (by omega) 0#64
  have wd := sat_write32' wc.2 388 (by omega) (BitVec.ofNat 32 i)
  have a8 : p + BitVec.ofNat 64 (24 * i) + 8#64 = p + BitVec.ofNat 64 (24 * i + 8) := by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat]
  refine Reach.mkC r1 r6 (c_4868 hP r6) fun hC1 => ?_
  rw [ex_stp64_xzr _ (by decide) _
    (by rw [h22, show p + BitVec.ofNat 64 (24 * i) + 0x0#64 = p + BitVec.ofNat 64 (24 * i) by
          simp]; exact wa.1)
    (by rw [h22, show p + BitVec.ofNat 64 (24 * i) + 0x0#64 + 8#64 =
          p + BitVec.ofNat 64 (24 * i + 8) by rw [← a8]; simp]; exact wb0.1)] at hC1 ⊢
  rw [mkS_mem] at hC1
  rw [h22, show p + BitVec.ofNat 64 (24 * i) + 0x0#64 = p + BitVec.ofNat 64 (24 * i) by simp, a8]
    at hC1 ⊢
  rw [pc4]
  refine Reach.mkC r1 hC1 (c_4872 hP hC1) fun hC2 => ?_
  rw [ex_str64_xzr _ (by decide) _ (by rw [h22]; show Memory.canWrite _ (_ + 16#64) 8 = true
                                       rw [e16]; exact wc.1)] at hC2 ⊢
  rw [mkS_mem] at hC2
  rw [h22, show p + BitVec.ofNat 64 (24 * i) + 0x10#64 = p + BitVec.ofNat 64 (24 * i + 16) from e16]
    at hC2 ⊢
  rw [pc4]
  refine Reach.mkC r1 hC2 (c_4876 hP hC2) fun hC3 => ?_
  rw [ex_str32_gpr _ _ (by decide) (by decide) _ (by rw [h19']; exact wd.1)] at hC3 ⊢
  rw [mkS_mem] at hC3
  rw [h19', h21', tr32'] at hC3 ⊢
  rw [pc4]
  refine Reach.mk r1 (c_4880 hP hC3) ?_
  rw [ex_b, show env.pl.base + BitVec.ofNat 64 (4864 + 4 + 4 + 4 + 4) + 0x34#64 =
    env.pl.base + BitVec.ofNat 64 4932 from pc_add _ _ 52]
  refine get_epilogue hE s0 R o (.both a p) A hal esp hgr sf (logsNet_of_trace' htg hln) _ _ _ _ r1 hC3
    hkf hvf ?_
  have fin := wd.2
  have efin : splice (splice (splice (splice bs (24 * i) (unpack64 0#64)) (24 * i + 8)
      (unpack64 0#64)) (24 * i + 16) (unpack64 0#64)) 388 (unpack32 (BitVec.ofNat 32 i))
      = popEntry bs i := rfl
  rw [efin] at fin
  obtain ⟨bs', ebs'⟩ : ∃ l, l = popEntry bs i := ⟨_, rfl⟩
  rw [← ebs'] at fin
  have ok : ErrBytesOk bs' q.tail := ebs' ▸ pop.2
  have fin1 : Memory.write32 (Memory.write64 (Memory.write64 (Memory.write64 sf.mem
      (p + BitVec.ofNat 64 (24 * i)) 0#64) (p + BitVec.ofNat 64 (24 * i + 8)) 0#64)
      (p + BitVec.ofNat 64 (24 * i + 16)) 0#64) (p + BitVec.ofNat 64 388) (BitVec.ofNat 32 i) ⊨
      (p ↦ₛ bs') ∗ (UserSpace.within (env.A.live p 400) ∗ (X ∗
        env.A.pool (Libc.AllocLog.allocLog st.trace) ∗ memRegion (A - 4096#64) 4096 ∗
        memRegion (A - 4192#64) 96 ∗ Libc.errnoAny env.ea ∗ GSaved A s0.regs.regs ∗ Lent env.pl ∗ R)) :=
    Satisfies.of_eq fin (by rw [eF]; ac_rfl)
  have fin2 := errState_close' ok hea hrng fin1
  have fin3 : ∀ mm : Memory, (mm ⊨ errState env.A p ∗ (X ∗
        env.A.pool (Libc.AllocLog.allocLog st.trace) ∗ memRegion (A - 4096#64) 4096 ∗
        memRegion (A - 4192#64) 96 ∗ Libc.errnoAny env.ea ∗ GSaved A s0.regs.regs ∗ Lent env.pl ∗ R)) →
      mm ⊨ libState repC env (.both a p) (Libc.AllocLog.allocLog sf.trace) ∗
        memRegion (A - 4192#64) 4192 ∗ GSaved A s0.regs.regs ∗ Lent env.pl ∗ R := by
    intro mm h
    have h1 : mm ⊨ memRegion (A - 4192#64) 96 ∗ memRegion (A - 4096#64) 4096 ∗
        (errState env.A p ∗ X ∗ env.A.pool (Libc.AllocLog.allocLog st.trace) ∗ Libc.errnoAny env.ea ∗
        GSaved A s0.regs.regs ∗ Lent env.pl ∗ R) := Satisfies.of_eq h (by ac_rfl)
    have h2 := sat_merge (n := 96) (k := 4096) (by bv_omega) (by omega) (by omega) h1
    have h3 := hXfold _ _ (Satisfies.of_eq h2 (by ac_rfl) : mm ⊨ errState env.A p ∗ X ∗
      (memRegion (A - 4192#64) (96 + 4096) ∗ env.A.pool (Libc.AllocLog.allocLog st.trace) ∗
        Libc.errnoAny env.ea ∗ GSaved A s0.regs.regs ∗ Lent env.pl ∗ R))
    rw [htg]
    exact libState_intro (Satisfies.of_eq h3 (by ac_rfl))
  exact fin3 _ fin2

end AeadNoLeaksTl
end

section
/-! `ERR_get_error` from its entry. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace AeadNoLeaksTl


open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl
open AeadNoLeaksFw VerifiedLibraries.Musl ProofLib

variable {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}

theorem fr_geterr : fr "ERR_get_error" = 4240 := by decide

/-- The path at 4884: the thread has no error state yet (`o.hasState = false`): `calloc` one, set it, and pop. -/
theorem get_alloc (hE : EnvOk cpu env ex)
    (hSet : internalOkAll setTlSym (setTlSpec (fr "CRYPTO_set_thread_local")))
    (s0 : State) (R : SepProp) (o : TlBlocks) (A : BitVec 64)
    (hal : A &&& 0b1111#64 = 0#64) (esp : s0.sp = A + 48#64) (ho : o.hasState = false)
    (st : State) (htr0 : st.trace = s0.trace) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
    (v : BitVec 5 → BitVec 128) (hrun : st.status = .Running) (hCL : (P env.pl ex).CodeLoaded m)
    (hk : ∀ k : BitVec 5, 23 ≤ k.toNat → k.toNat < 29 → r k = s0.regs.regs k)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (v k).truncate 64 = (s0.vregs.regs k).truncate 64)
    (hm : m ⊨ tlState env o ∗ env.A.pool (Libc.AllocLog.allocLog st.trace) ∗ Libc.errnoAny env.ea ∗
      memRegion (A - 4192#64) 4192 ∗ GSaved A s0.regs.regs ∗ Lent env.pl ∗ R) :
    Reach cpu (P env.pl ex) (mkS st (env.pl.base + BitVec.ofNat 64 4884) r A ps m v)
      (GGoal env cpu o R s0) := by
  have hP := placeable hE
  have hsplit : ∀ (mm : Memory) (F : SepProp), (mm ⊨ memRegion (A - 4192#64) 4192 ∗ F) →
      mm ⊨ memRegion (A - 4096#64) 4096 ∗ memRegion (A - 4192#64) 96 ∗ F := by
    intro mm F h
    have h' := sat_split (n := 96) (k := 4096) (by omega) h
    rw [show A - 4192#64 + BitVec.ofNat 64 96 = A - 4096#64 by bv_omega] at h'
    exact Satisfies.of_eq h' (by ac_rfl)
  have hmerge : ∀ (mm : Memory) (F : SepProp), (mm ⊨ memRegion (A - 4096#64) 4096 ∗
      memRegion (A - 4192#64) 96 ∗ F) → mm ⊨ memRegion (A - 4192#64) 4192 ∗ F := by
    intro mm F h
    have h' : mm ⊨ memRegion (A - 4192#64) 96 ∗ memRegion (A - 4096#64) 4096 ∗ F :=
      Satisfies.of_eq h (by ac_rfl)
    exact sat_merge (n := 96) (k := 4096) (by bv_omega) (by omega) (by omega) h'
  -- errno
  unfold Libc.errnoAny at hm
  have hm0 : m ⊨ (∃∗ e : BitVec 32, Glibc.errnoAt env.ea e) ∗ (tlState env o ∗
      env.A.pool (Libc.AllocLog.allocLog st.trace) ∗ memRegion (A - 4192#64) 4192 ∗
      GSaved A s0.regs.regs ∗ Lent env.pl ∗ R) := Satisfies.of_eq hm (by ac_rfl)
  rw [sepExists_sepConj, sat_sepExists] at hm0
  obtain ⟨e0, hm1⟩ := hm0
  have hF1 : m ⊨ (env.A.pool (Libc.AllocLog.allocLog st.trace) ∗ Glibc.errnoAt env.ea e0) ∗
      memRegion (A - 4096#64) 4096 ∗
      (R ∗ memRegion (A - 4192#64) 96 ∗ tlState env o ∗ GSaved A s0.regs.regs ∗ Lent env.pl) := by
    have h1 : m ⊨ memRegion (A - 4192#64) 4192 ∗ (env.A.pool (Libc.AllocLog.allocLog st.trace) ∗
        Glibc.errnoAt env.ea e0 ∗ R ∗ tlState env o ∗ GSaved A s0.regs.regs ∗ Lent env.pl) :=
      Satisfies.of_eq hm1 (by ac_rfl)
    exact Satisfies.of_eq (hsplit _ _ h1) (by ac_rfl)
  refine Reach.mk hrun (c_4884 hP hCL) ?_
  rw [ex_movz32 _ (by decide), pc4]
  refine Reach.mk hrun (c_4888 hP hCL) ?_
  rw [ex_movz32 _ (by decide), pc4]
  refine Reach.mk hrun (c_4892 hP hCL) ?_
  rw [ex_bl, pc4, show ∀ a b : BitVec 64, a + (b - a) = b from fun a b => by bv_omega]
  refine hook_entry_gen (linkOk hE) extern_calloc (Libc.AllocLog.callocSpec env.A env.ea)
    (1, 400, e0, st.trace) (calloc_hook (hooksOk hE)) rfl
    (R ∗ memRegion (A - 4192#64) 96 ∗ tlState env o ∗ GSaved A s0.regs.regs ∗ Lent env.pl)
    hrun hal hCL ?_ (fun sg hret hq => ?_) (fun sf ho' hn => ?_)
  · show m ⊨ (⌜_ ∧ _ ∧ _⌝ ∗ (env.A.pool (Libc.AllocLog.allocLog st.trace) ∗ Glibc.errnoAt env.ea e0) ∗
      stackAt A externStack) ∗ _
    rw [show stackAt A externStack = memRegion (A - 4096#64) 4096 from rfl, sepConj_assoc,
      sat_pure_sep]
    exact ⟨⟨by simp [Reg.x0, mkS_readGpr, upd_apply], by simp [Reg.x1, mkS_readGpr, upd_apply], rfl⟩,
      Satisfies.of_eq hF1 (by ac_rfl)⟩
  case refine_3 =>
    rcases ho' with ⟨hr, _⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨hs', h⟩
    · exact absurd hr.2.2 hn
    · exact absurd (sat_pure_sep.mp (show sf.mem ⊨ ⌜False⌝ ∗ _ from h)).1 id
    · exact absurd (sat_pure_sep.mp (show sf.mem ⊨ ⌜False⌝ ∗ _ from h)).1 id
    · have h' := (sat_pure_sep.mp (show sf.mem ⊨ ⌜¬ env.A.fits (Libc.AllocLog.allocLog st.trace) (1 * 400)⌝ ∗ _ from h))
      refine get_oom hs' ?_ h'.2
      cases o with
      | both a e => simp [TlBlocks.hasState] at ho
      | none =>
        intro hF
        exact h'.1 (by rw [htr0] at *; exact hF.1)
      | array a =>
        intro hF
        exact h'.1 (by rw [htr0] at *; exact hF.1)
  have g1 := hret.running
  have g6 := hret.code
  have g2 : sg.pc = env.pl.base + BitVec.ofNat 64 4896 := by
    rw [hret.pc]; simp
  have g3 := hret.sp
  have g4 : KeptRegs sg (upd (upd r 0#5 ((((1#16 : BitVec 16).zeroExtend 64).truncate 32).zeroExtend 64))
      1#5 ((((0x190#16 : BitVec 16).zeroExtend 64).truncate 32).zeroExtend 64)) := by
    intro j j1 j2
    rw [hret.kept j j1 j2, upd_ne]
    intro h; subst h; simp at j2
  have g5 := hret.vkept
  rw [← mkS_self sg, g2, g3]
  have hkg : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 29 → sg.regs.regs j = r j := by
    intro j j1 j2
    rw [g4 j (by omega) (by omega), upd_hi _ _ _ (Or.inl (by decide)) j (by omega) j2,
      upd_hi _ _ _ (Or.inl (by decide)) j (by omega) j2]
  have hvg : ∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat < 16 →
      (sg.vregs.regs j).truncate 64 = (s0.vregs.regs j).truncate 64 := by
    intro j j1 j2; rw [g5 j j1 j2]; exact hv j j1 j2
  obtain ⟨p, ep⟩ : ∃ p, p = sg.readReg64 .x0 := ⟨_, rfl⟩
  have e0r : sg.regs.regs 0#5 = p := by rw [ep]; simp [Reg.x0, readGpr_eq]
  have hq' : sg.mem ⊨ ((if sg.readReg64 .x0 = 0#64 then
          ⌜sg.trace = st.trace ∧ (1 * 400 = 0 ∨ 2 ^ 64 ≤ 1 * 400 ∨ ¬ env.A.fits (Libc.AllocLog.allocLog st.trace) (1 * 400))⌝ ∗
            env.A.pool (Libc.AllocLog.allocLog st.trace) ∗
            ∃∗ e' : BitVec 32, ⌜(1 * 400 ≠ 0 → e' ≠ 0#32) ∧ (2 ^ 64 ≤ 1 * 400 → e' = Libc.ENOMEM)⌝ ∗
              Glibc.errnoAt env.ea e'
        else ⌜1 * 400 < 2 ^ 64 ∧ sg.trace = st.trace ++ [(Libc.AllocLog.AllocEv.malloc (sg.readReg64 .x0) (1 * 400)).toTrace] ∧
            Libc.AllocLog.liveAfter (Libc.AllocLog.allocLog st.trace) (sg.readReg64 .x0) = none⌝ ∗
          env.A.pool (Libc.AllocLog.allocLog st.trace ++ [.malloc (sg.readReg64 .x0) (1 * 400)]) ∗
          Libc.AllocLog.blockWith env.A (sg.readReg64 .x0) (List.replicate (1 * 400) 0#8) ∗
            Libc.errnoAny env.ea) ∗
      memRegion (A - 4096#64) 4096) ∗ (R ∗ memRegion (A - 4192#64) 96 ∗ tlState env o ∗
      GSaved A s0.regs.regs ∗ Lent env.pl) := hq
  rw [← ep] at hq'
  have hpk : ∀ j : BitVec 5, 23 ≤ j.toNat → j.toNat < 29 → sg.regs.regs j = s0.regs.regs j := by
    intro j j1 j2; rw [hkg j (by omega) j2]; exact hk j j1 j2
  refine Reach.mk g1 (c_4896 hP g6) ?_
  rw [ex_cbz _ (by decide), e0r]
  by_cases hz : p = 0#64
  · rw [if_pos hz, show env.pl.base + BitVec.ofNat 64 4896 + 0x20#64 =
      env.pl.base + BitVec.ofNat 64 4928 by bv_omega]
    rw [if_pos hz] at hq'
    have h1 : sg.mem ⊨ ⌜sg.trace = st.trace ∧ (1 * 400 = 0 ∨ 2 ^ 64 ≤ 1 * 400 ∨
        ¬ env.A.fits (Libc.AllocLog.allocLog st.trace) (1 * 400))⌝ ∗ ((∃∗ e' : BitVec 32,
          ⌜(1 * 400 ≠ 0 → e' ≠ 0#32) ∧ (2 ^ 64 ≤ 1 * 400 → e' = Libc.ENOMEM)⌝ ∗ Glibc.errnoAt env.ea e') ∗
        (env.A.pool (Libc.AllocLog.allocLog st.trace) ∗ memRegion (A - 4096#64) 4096 ∗ R ∗
        memRegion (A - 4192#64) 96 ∗ tlState env o ∗ GSaved A s0.regs.regs ∗ Lent env.pl)) :=
      Satisfies.of_eq hq' (by ac_rfl)
    rw [sat_pure_sep] at h1
    obtain ⟨⟨htg, hfit⟩, h1⟩ := h1
    rw [sepExists_sepConj, sat_sepExists] at h1
    obtain ⟨e', h1⟩ := h1
    rw [sepConj_assoc, sat_pure_sep] at h1
    obtain ⟨_, h1⟩ := h1
    have hnofit : ¬ env.A.fits (Libc.AllocLog.allocLog s0.trace) 400 := by
      rcases hfit with h | h | h
      · omega
      · omega
      · rw [← htr0]; simpa using h
    have h2 : sg.mem ⊨ Libc.errnoAny env.ea ∗ (env.A.pool (Libc.AllocLog.allocLog st.trace) ∗
        memRegion (A - 4096#64) 4096 ∗ R ∗ memRegion (A - 4192#64) 96 ∗ tlState env o ∗
        GSaved A s0.regs.regs ∗ Lent env.pl) := by
      unfold Libc.errnoAny
      rw [sepExists_sepConj, sat_sepExists]
      exact ⟨e', h1⟩
    have h3 := hmerge _ (env.A.pool (Libc.AllocLog.allocLog st.trace) ∗ Libc.errnoAny env.ea ∗ R ∗
      tlState env o ∗ GSaved A s0.regs.regs ∗ Lent env.pl) (Satisfies.of_eq h2 (by ac_rfl))
    have hnd := tlState_nodup (F := env.A.pool (Libc.AllocLog.allocLog st.trace) ∗ Libc.errnoAny env.ea ∗
      memRegion (A - 4192#64) 4192 ∗ R ∗ GSaved A s0.regs.regs ∗ Lent env.pl)
      (Satisfies.of_eq h3 (by ac_rfl))
    have h4 := libState_intro (o := o) (L := Libc.AllocLog.allocLog sg.trace)
      (F := memRegion (A - 4192#64) 4192 ∗ GSaved A s0.regs.regs ∗ Lent env.pl ∗ R) (by
        rw [htg]; exact Satisfies.of_eq h3 (by ac_rfl))
    refine get_zero hE s0 R o o A hal esp (growth_nofit hnofit ho) sg
      (by rw [List.append_nil]; exact logsNet_nil _ hnd (htg.trans htr0)) _ _ _ _ g1 g6 hpk hvg h4
  rw [if_neg hz, pc4]
  rw [if_neg hz] at hq'
  simp only [Nat.one_mul] at hq'
  have h1 : sg.mem ⊨ ⌜400 < 2 ^ 64 ∧ sg.trace = st.trace ++ [(Libc.AllocLog.AllocEv.malloc p 400).toTrace] ∧
      Libc.AllocLog.liveAfter (Libc.AllocLog.allocLog st.trace) p = none⌝ ∗
      (Libc.AllocLog.blockWith env.A p (List.replicate 400 0#8) ∗
      env.A.pool (Libc.AllocLog.allocLog st.trace ++ [.malloc p 400]) ∗
      Libc.errnoAny env.ea ∗ memRegion (A - 4096#64) 4096 ∗ R ∗
      memRegion (A - 4192#64) 96 ∗ tlState env o ∗ GSaved A s0.regs.regs ∗ Lent env.pl) :=
    Satisfies.of_eq hq' (by ac_rfl)
  rw [sat_pure_sep] at h1
  obtain ⟨⟨hlt, htg, hlive⟩, h1⟩ := h1
  have hlog : Libc.AllocLog.allocLog sg.trace =
      Libc.AllocLog.allocLog st.trace ++ [.malloc p 400] := by
    rw [htg]; exact allocLog_snoc _ _ (by intro p' n h; cases h; norm_num)
  rw [← hlog] at h1
  have hlive0 : Libc.AllocLog.liveAfter (Libc.AllocLog.allocLog s0.trace) p = none := by
    rw [← htr0]; exact hlive
  have hlog0 : Libc.AllocLog.allocLog sg.trace = Libc.AllocLog.allocLog s0.trace ++ [.malloc p 400] := by
    rw [hlog, htr0]
  have hpure : p ≠ 0#64 ∧ p.toNat % Libc.mallocAlign = 0 := by
    have h1' := h1
    unfold Libc.AllocLog.blockWith at h1'
    rw [sepConj_assoc, sat_pure_sep] at h1'
    exact h1'.1
  have hrg : p.toNat + 400 ≤ 2 ^ 48 := by
    have := blockWith_range (F := env.A.pool (Libc.AllocLog.allocLog sg.trace) ∗
      Libc.errnoAny env.ea ∗ memRegion (A - 4096#64) 4096 ∗ R ∗
      memRegion (A - 4192#64) 96 ∗ tlState env o ∗ GSaved A s0.regs.regs ∗ Lent env.pl) h1 (by simp)
    simpa using this
  have hcells := sat_blockWith_cells h1
  have hsz : o.blocks.sizeAt p = none := by
    refine tlState_sizeAt_none (env := env) (m := sg.mem) (cs := List.replicate 400 0#8) (by simp)
      (F := env.A.live p (List.replicate 400 0#8).length ∗ env.A.pool (Libc.AllocLog.allocLog sg.trace) ∗
      Libc.errnoAny env.ea ∗ memRegion (A - 4096#64) 4096 ∗ R ∗
      memRegion (A - 4192#64) 96 ∗ GSaved A s0.regs.regs ∗ Lent env.pl) ?_
    exact Satisfies.of_eq hcells (by ac_rfl)
  have hnd : (o.blocks.map Prod.fst).Nodup := by
    refine tlState_nodup (env := env) (m := sg.mem) (F := (p ↦ₛ List.replicate 400 0#8) ∗ env.A.live p (List.replicate 400 0#8).length ∗
      env.A.pool (Libc.AllocLog.allocLog sg.trace) ∗
      Libc.errnoAny env.ea ∗ memRegion (A - 4096#64) 4096 ∗ R ∗
      memRegion (A - 4192#64) 96 ∗ GSaved A s0.regs.regs ∗ Lent env.pl) ?_
    exact Satisfies.of_eq hcells (by ac_rfl)
  have hL1 : Libc.AllocLog.LogsNet s0 sg o.blocks (o.blocks ++ [(p, 400)]) :=
    logsNet_malloc o.blocks hnd p 400 (by norm_num) hsz hlive0 (by rw [htg, htr0])
  have herr : sg.mem ⊨ errState env.A p ∗ (env.A.pool (Libc.AllocLog.allocLog sg.trace) ∗
      Libc.errnoAny env.ea ∗ memRegion (A - 4096#64) 4096 ∗ R ∗ memRegion (A - 4192#64) 96 ∗
      tlState env o ∗ GSaved A s0.regs.regs ∗ Lent env.pl) := by
    unfold errState
    rw [sepExists_sepConj, sat_sepExists]
    refine ⟨List.replicate 400 0#8, ?_⟩
    rw [sepConj_assoc, sat_pure_sep]
    exact ⟨⟨_, errBytes_zero⟩, Satisfies.of_eq h1 (by ac_rfl)⟩
  have h7 := hmerge sg.mem (errState env.A p ∗ env.A.pool (Libc.AllocLog.allocLog sg.trace) ∗
      Libc.errnoAny env.ea ∗ R ∗ tlState env o ∗ GSaved A s0.regs.regs ∗ Lent env.pl)
    (Satisfies.of_eq herr (by ac_rfl))
  have hpre_set : sg.mem ⊨ (tlState env o ∗ errState env.A p ∗ env.A.pool (Libc.AllocLog.allocLog sg.trace) ∗
      Libc.errnoAny env.ea ∗ memRegion (A - 4192#64) 4192) ∗ Lent env.pl ∗ (R ∗ GSaved A s0.regs.regs) :=
    Satisfies.of_eq h7 (by ac_rfl)
  -- mov x19, x0 ; adrp+add x2 ; mov w0, wzr ; mov x1, x19 ; bl set
  refine Reach.mk g1 (c_4900 hP g6) ?_
  rw [ex_mov _ _ (by decide) (by decide), e0r, pc4]
  refine a_4904 hP g1 g6 ?_
  refine Reach.mk g1 (c_4912 hP g6) ?_
  rw [ex_mov32_xzr _ (by decide), pc4]
  refine Reach.mk g1 (c_4916 hP g6) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk g1 (c_4920 hP g6) ?_
  rw [ex_bl, pc4, show ∀ a b : BitVec 64, a + (b - a) = b from fun a b => by bv_omega]
  have hOk := hSet.2 cpu env ex hE
  simp only [addr_setTl, fr_set] at hOk
  refine call_entry_gen (cpu := cpu) _ (o, p) hOk
    (R ∗ GSaved A s0.regs.regs) g1 hal g6
    (fun sf h => steps_cl h (by simpa only [mkS_mem] using g6)) ?_ (fun sh hret2 hu => ?_)
    (fun sf ho' hn => ?_)
  · simp only [withData]
    show sg.mem ⊨ (((⌜_⌝ ∗ tlState env o ∗ errState env.A p ∗ env.A.pool (Libc.AllocLog.allocLog sg.trace) ∗
      Libc.errnoAny env.ea ∗ memRegion (A - 4192#64) 4192) ∗ Lent env.pl) ∗ _)
    rw [sepConj_assoc, sepConj_assoc, sat_pure_sep]
    refine ⟨⟨?_, ?_, ?_, ho⟩, Satisfies.of_eq hpre_set (by ac_rfl)⟩
    · simp [State.readReg32, Reg.x0, mkS_readGpr, upd_apply]
    · simp [Reg.x1, mkS_readGpr, upd_apply]
    · simp [Reg.x2, mkS_readGpr, upd_apply, addr_errFree]
  case refine_3 =>
    rcases ho' with ⟨hr, _⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨hs', h⟩
    · exact absurd hr.2.2 hn
    · exact absurd (sat_pure_sep.mp (show sf.mem ⊨ ⌜False⌝ ∗ _ from h)).1 id
    · exact absurd (sat_pure_sep.mp (show sf.mem ⊨ ⌜False⌝ ∗ _ from h)).1 id
    · have h' := (sat_pure_sep.mp (show sf.mem ⊨ ⌜NoRoom env sg (if o = .none then [arraySize] else [])⌝ ∗ _ from h))
      exact get_oom hs' (noRoom_after_alloc hpure.1 hpure.2 hrg hlive0 hlog0 h'.1 ho) h'.2
  have q1 := hret2.running
  have q6 := hret2.code
  have q2 : sh.pc = env.pl.base + BitVec.ofNat 64 4924 := by
    rw [hret2.pc]; simp
  have q3 := hret2.sp
  rw [← mkS_self sh, q2, q3]
  have q4 : ∀ j : BitVec 5, 23 ≤ j.toNat → j.toNat < 29 → sh.regs.regs j = sg.regs.regs j := by
    intro j j1 j2
    have n0 : j ≠ 0#5 := by intro h; subst h; simp at j1
    have n1 : j ≠ 1#5 := by intro h; subst h; simp at j1
    have n2 : j ≠ 2#5 := by intro h; subst h; simp at j1
    have n19 : j ≠ 19#5 := by intro h; subst h; simp at j1
    have n30 : j ≠ 30#5 := by intro h; subst h; simp at j2
    rw [hret2.kept j (by omega) (by omega)]
    simp only [upd_ne _ _ n30, upd_ne _ _ n1, upd_ne _ _ n0, upd_ne _ _ n2, upd_ne _ _ n19]
  have q19 : sh.regs.regs 19#5 = p := by
    rw [hret2.kept _ (by decide) (by decide)]
    simp (disch := decide) only [upd_ne, upd_same]
  have hkh : ∀ j : BitVec 5, 23 ≤ j.toNat → j.toNat < 29 → sh.regs.regs j = s0.regs.regs j := by
    intro j j1 j2
    rw [q4 j j1 j2, hkg j (by omega) j2]; exact hk j j1 j2
  have hvh : ∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat < 16 →
      (sh.vregs.regs j).truncate 64 = (s0.vregs.regs j).truncate 64 := by
    intro j j1 j2; rw [hret2.vkept j j1 j2]; exact hvg j j1 j2
  have hu' : sh.mem ⊨ ((∃∗ o' : TlBlocks,
      ⌜o.Le o' ∧ Libc.AllocLog.LogsNet sg sh (o.blocks ++ [(p, errStateSize)]) o'.blocks ∧
        (if sh.readReg32 .x0 = 1#32 then o'.errAddr = p ∧ o'.hasState = true
         else sh.readReg32 .x0 = 0#32 ∧ o'.hasState = false ∧
           (env.reliable = false ∨ NoRoom env sg (if o = .none then [arraySize] else [])))⌝ ∗
        tlState env o' ∗ env.A.pool (Libc.AllocLog.allocLog sh.trace) ∗ Libc.errnoAny env.ea ∗
        memRegion (A - 4192#64) 4192) ∗ Lent env.pl) ∗ (R ∗ GSaved A s0.regs.regs) := hu
  have hu1 := Satisfies.of_eq hu' (by rw [sepConj_assoc])
  obtain ⟨o', hu2⟩ := sat_ex_front hu1
  rw [sepConj_assoc, sat_pure_sep] at hu2
  obtain ⟨⟨hle, hL2, hpost⟩, hu3⟩ := hu2
  have hL12 : Libc.AllocLog.LogsNet s0 sh o.blocks o'.blocks :=
    logsNet_trans hL1 (show Libc.AllocLog.LogsNet sg sh _ _ from hL2)
  have hlent : sh.mem ⊨ tlState env o' ∗ env.A.pool (Libc.AllocLog.allocLog sh.trace) ∗
      Libc.errnoAny env.ea ∗ memRegion (A - 4192#64) 4192 ∗ GSaved A s0.regs.regs ∗ Lent env.pl ∗ R :=
    Satisfies.of_eq hu3 (by ac_rfl)
  have ew : (sh.regs.regs 0#5).truncate 32 = sh.readReg32 .x0 := rfl
  refine Reach.mk q1 (c_4924 hP q6) ?_
  rw [ex_cbnz32 _ (by decide), ew]
  by_cases hw : sh.readReg32 .x0 = 1#32
  · rw [if_neg (by rw [hw]; decide), show env.pl.base + BitVec.ofNat 64 4924 +
      0xffffffffffffff9c#64 = env.pl.base + BitVec.ofNat 64 4824 by bv_omega]
    rw [if_pos hw] at hpost
    cases o' with
    | none => simp [TlBlocks.hasState] at hpost
    | array a' => simp [TlBlocks.hasState] at hpost
    | both a' e' =>
      have he : e' = p := hpost.1
      subst he
      refine get_pop hE s0 R o A a' e' hal esp ⟨hle, fun _ _ => rfl⟩ sh ?_ _ _ sh.mem _ q1 q6 q19 hkh hvh hlent
      simpa using hL12
  · rw [if_neg hw] at hpost
    rw [if_pos hpost.1, pc4]
    have hgr : Growth.Ok .create env (Libc.AllocLog.allocLog s0.trace) o o' := by
      refine ⟨hle, fun hrel hF => ?_⟩
      rcases hpost.2.2 with h | h
      · rw [hrel] at h; exact absurd h (by decide)
      · exact absurd hF (noRoom_after_alloc hpure.1 hpure.2 hrg hlive0 hlog0 h ho)
    refine get_zero hE s0 R o o' A hal esp hgr sh (by simpa using hL12) _ _ _ _ q1 q6 hkh hvh ?_
    have h8 := Satisfies.of_eq hlent (Q := tlState env o' ∗ env.A.pool (Libc.AllocLog.allocLog sh.trace) ∗
      Libc.errnoAny env.ea ∗ (memRegion (A - 4192#64) 4192 ∗ GSaved A s0.regs.regs ∗ Lent env.pl ∗ R)) (by ac_rfl)
    exact libState_intro h8


/-! ## `ERR_get_error` from its entry -/

theorem get_dev
    (hTl : internalOkAll getTlSym (getTlSpec (fr "CRYPTO_get_thread_local")) ∧
      internalOkAll setTlSym (setTlSpec (fr "CRYPTO_set_thread_local"))) :
    publicOkAll "ERR_get_error" (errQueueSpec (fr "ERR_get_error") repC) := by
  refine publicOkAll_of 4792 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (codeOkAll_of' ?_)
  intro cpu env ex o R s0 ⟨hE, hpc, hrun, hpre, hal, hCL⟩
  have hP := placeable hE
  refine Reach.congr (mkS_self s0) ?_
  rw [hpc, fr_geterr]
  rw [fr_geterr] at hpre
  show Reach cpu _ _ (GGoal env cpu o R s0)
  obtain ⟨sp, esp⟩ : ∃ sp, sp = s0.sp := ⟨_, rfl⟩
  rw [← esp] at hal ⊢
  obtain ⟨r0, er0⟩ : ∃ r0, r0 = s0.regs.regs := ⟨_, rfl⟩
  rw [← er0]
  replace hpre : s0.mem ⊨ (libState repC env o (Libc.AllocLog.allocLog s0.trace) ∗
      memRegion (sp - 4240#64) 4240) ∗ Lent env.pl ∗ R := by
    rw [esp]; exact hpre
  rw [sepConj_assoc] at hpre
  have hpre1 := libState_elim hpre
  have h1 : s0.mem ⊨ memRegion (sp - 4240#64) (4192 + 48) ∗ (tlState env o ∗
      env.A.pool (Libc.AllocLog.allocLog s0.trace) ∗ Libc.errnoAny env.ea ∗ Lent env.pl ∗ R) :=
    Satisfies.of_eq hpre1 (by ac_rfl)
  have h2 := sat_split (n := 4192) (k := 48) (by omega) h1
  obtain ⟨A, eA⟩ : ∃ A, A = sp + 0xffffffffffffffd0#64 := ⟨_, rfl⟩
  have eA1 : sp - 4240#64 + BitVec.ofNat 64 4192 = A := by rw [eA]; bv_omega
  have eA2 : sp - 4240#64 = A - 4192#64 := by rw [eA]; bv_omega
  rw [eA1, eA2] at h2
  have hAal : A &&& 15#64 = 0#64 := by rw [al16_iff] at hal ⊢; bv_omega
  have esA : s0.sp = A + 48#64 := by rw [eA, ← esp]; bv_omega
  obtain ⟨G, eG⟩ : ∃ G : SepProp, G = (memRegion (A - 4192#64) 4192 ∗ tlState env o ∗
      env.A.pool (Libc.AllocLog.allocLog s0.trace) ∗ Libc.errnoAny env.ea ∗ Lent env.pl ∗ R) :=
    ⟨_, rfl⟩
  have h3 : s0.mem ⊨ memRegion A (16 + 32) ∗ G := by rw [eG]; exact Satisfies.of_eq h2 (by ac_rfl)
  have h4 := sat_split (n := 16) (k := 32) (by omega) h3
  rw [show BitVec.ofNat 64 16 = 16#64 from rfl] at h4
  obtain ⟨c0, c1, h5⟩ := sat_cells2 h4
  have h6 : s0.mem ⊨ memRegion (A + 16#64) (16 + 16) ∗ ((A ↦₆₄ c0) ∗ ((A + 8#64) ↦₆₄ c1) ∗ G) :=
    Satisfies.of_eq h5 (by ac_rfl)
  have h7 := sat_split (n := 16) (k := 16) (by omega) h6
  rw [show A + 16#64 + BitVec.ofNat 64 16 = A + 32#64 by bv_omega] at h7
  obtain ⟨c2, c3, h8⟩ := sat_cells2 h7
  have h9 : s0.mem ⊨ memRegion (A + 32#64) 16 ∗ (((A + 16#64) ↦₆₄ c2) ∗
      ((A + 16#64 + 8#64) ↦₆₄ c3) ∗ (A ↦₆₄ c0) ∗ ((A + 8#64) ↦₆₄ c1) ∗ G) :=
    Satisfies.of_eq h8 (by ac_rfl)
  obtain ⟨c4, c5, h10⟩ := sat_cells2 h9
  have e24 : A + 16#64 + 8#64 = A + 24#64 := by bv_omega
  have e40 : A + 32#64 + 8#64 = A + 40#64 := by bv_omega
  rw [e24, e40] at h10
  have s29 : s0.mem ⊨ (A ↦₆₄ c0) ∗ (((A + 8#64) ↦₆₄ c1) ∗ ((A + 16#64) ↦₆₄ c2) ∗
      ((A + 24#64) ↦₆₄ c3) ∗ ((A + 32#64) ↦₆₄ c4) ∗ ((A + 40#64) ↦₆₄ c5) ∗ G) :=
    Satisfies.of_eq h10 (by ac_rfl)
  have s30 : s0.mem ⊨ ((A + 8#64) ↦₆₄ c1) ∗ ((A ↦₆₄ c0) ∗ ((A + 16#64) ↦₆₄ c2) ∗
      ((A + 24#64) ↦₆₄ c3) ∗ ((A + 32#64) ↦₆₄ c4) ∗ ((A + 40#64) ↦₆₄ c5) ∗ G) :=
    Satisfies.of_eq h10 (by ac_rfl)
  have w29 := sat64_write s29 (r0 29#5)
  have w30 : s0.mem.write64 A (r0 29#5) ⊨ ((A + 8#64) ↦₆₄ c1) ∗ ((A ↦₆₄ r0 29#5) ∗
      ((A + 16#64) ↦₆₄ c2) ∗ ((A + 24#64) ↦₆₄ c3) ∗ ((A + 32#64) ↦₆₄ c4) ∗
      ((A + 40#64) ↦₆₄ c5) ∗ G) := Satisfies.of_eq w29 (by ac_rfl)
  have w30' := sat64_write w30 (r0 30#5)
  obtain ⟨m1, em1⟩ : ∃ m1, m1 = (s0.mem.write64 A (r0 29#5)).write64 (A + 8#64) (r0 30#5) := ⟨_, rfl⟩
  rw [← em1] at w30'
  have w22 : m1 ⊨ ((A + 16#64) ↦₆₄ c2) ∗ ((A ↦₆₄ r0 29#5) ∗ ((A + 8#64) ↦₆₄ r0 30#5) ∗
      ((A + 24#64) ↦₆₄ c3) ∗ ((A + 32#64) ↦₆₄ c4) ∗ ((A + 40#64) ↦₆₄ c5) ∗ G) :=
    Satisfies.of_eq w30' (by ac_rfl)
  have s21 : m1 ⊨ ((A + 24#64) ↦₆₄ c3) ∗ ((A ↦₆₄ r0 29#5) ∗ ((A + 8#64) ↦₆₄ r0 30#5) ∗
      ((A + 16#64) ↦₆₄ c2) ∗ ((A + 32#64) ↦₆₄ c4) ∗ ((A + 40#64) ↦₆₄ c5) ∗ G) :=
    Satisfies.of_eq w30' (by ac_rfl)
  have w22' := sat64_write w22 (r0 22#5)
  have w21 : m1.write64 (A + 16#64) (r0 22#5) ⊨ ((A + 24#64) ↦₆₄ c3) ∗ ((A ↦₆₄ r0 29#5) ∗
      ((A + 8#64) ↦₆₄ r0 30#5) ∗ ((A + 16#64) ↦₆₄ r0 22#5) ∗ ((A + 32#64) ↦₆₄ c4) ∗
      ((A + 40#64) ↦₆₄ c5) ∗ G) := Satisfies.of_eq w22' (by ac_rfl)
  have w21' := sat64_write w21 (r0 21#5)
  obtain ⟨m2, em2⟩ : ∃ m2, m2 = (m1.write64 (A + 16#64) (r0 22#5)).write64 (A + 24#64) (r0 21#5) :=
    ⟨_, rfl⟩
  rw [← em2] at w21'
  have w20 : m2 ⊨ ((A + 32#64) ↦₆₄ c4) ∗ ((A ↦₆₄ r0 29#5) ∗ ((A + 8#64) ↦₆₄ r0 30#5) ∗
      ((A + 16#64) ↦₆₄ r0 22#5) ∗ ((A + 24#64) ↦₆₄ r0 21#5) ∗ ((A + 40#64) ↦₆₄ c5) ∗ G) :=
    Satisfies.of_eq w21' (by ac_rfl)
  have s19 : m2 ⊨ ((A + 40#64) ↦₆₄ c5) ∗ ((A ↦₆₄ r0 29#5) ∗ ((A + 8#64) ↦₆₄ r0 30#5) ∗
      ((A + 16#64) ↦₆₄ r0 22#5) ∗ ((A + 24#64) ↦₆₄ r0 21#5) ∗ ((A + 32#64) ↦₆₄ c4) ∗ G) :=
    Satisfies.of_eq w21' (by ac_rfl)
  have w20' := sat64_write w20 (r0 20#5)
  have w19 : m2.write64 (A + 32#64) (r0 20#5) ⊨ ((A + 40#64) ↦₆₄ c5) ∗ ((A ↦₆₄ r0 29#5) ∗
      ((A + 8#64) ↦₆₄ r0 30#5) ∗ ((A + 16#64) ↦₆₄ r0 22#5) ∗ ((A + 24#64) ↦₆₄ r0 21#5) ∗
      ((A + 32#64) ↦₆₄ r0 20#5) ∗ G) := Satisfies.of_eq w20' (by ac_rfl)
  have w19' := sat64_write w19 (r0 19#5)
  obtain ⟨m3, em3⟩ : ∃ m3, m3 = (m2.write64 (A + 32#64) (r0 20#5)).write64 (A + 40#64) (r0 19#5) :=
    ⟨_, rfl⟩
  rw [← em3] at w19'
  -- stp x29, x30, [sp, #-48]!
  refine Reach.mkC hrun hCL (c_4792 hP hCL) fun hCL1 => ?_
  rw [ex_stp64_pre_sp _ _ (by decide) (by decide) _ hal
    (by rw [← eA]; exact (sat64_read s29).2.2) (by rw [← eA]; exact (sat64_read s30).2.2)] at hCL1 ⊢
  rw [mkS_mem] at hCL1
  rw [← eA] at hCL1
  rw [← eA, pc4, ← em1]
  rw [← em1] at hCL1
  refine Reach.mk hrun (c_4796 hP hCL1) ?_
  rw [ex_mov32_xzr _ (by decide), pc4]
  refine Reach.mkC hrun hCL1 (c_4800 hP hCL1) fun hCL2 => ?_
  rw [ex_stp64_sp _ _ (by decide) (by decide) _ hAal (sat64_read w22).2.2
    (by rw [e24]; exact (sat64_read s21).2.2)] at hCL2 ⊢
  rw [mkS_mem] at hCL2
  simp (disch := decide) only [upd_ne] at hCL2 ⊢
  rw [e24, ← em2] at hCL2 ⊢
  rw [pc4]
  refine Reach.mk hrun (c_4804 hP hCL2) ?_
  rw [ex_add_gpr_sp _ (by decide), pc4]
  refine Reach.mkC hrun hCL2 (c_4808 hP hCL2) fun hCL3 => ?_
  rw [ex_stp64_sp _ _ (by decide) (by decide) _ hAal (sat64_read w20).2.2
    (by rw [e40]; exact (sat64_read s19).2.2)] at hCL3 ⊢
  rw [mkS_mem] at hCL3
  simp (disch := decide) only [upd_ne] at hCL3 ⊢
  rw [e40, ← em3] at hCL3 ⊢
  rw [pc4]
  -- bl CRYPTO_get_thread_local
  have hsav : m3 ⊨ GSaved A r0 ∗ G := by
    unfold GSaved; exact Satisfies.of_eq w19' (by ac_rfl)
  have hstack : m3 ⊨ memRegion (A - 4192#64) (64 + 4128) ∗ (tlState env o ∗ Lent env.pl ∗
      (env.A.pool (Libc.AllocLog.allocLog s0.trace) ∗ Libc.errnoAny env.ea ∗ R ∗ GSaved A r0)) :=
    Satisfies.of_eq hsav (by rw [eG]; ac_rfl)
  have hs2 := sat_split (n := 64) (k := 4128) (by omega) hstack
  rw [show A - 4192#64 + BitVec.ofNat 64 64 = A - 4128#64 by bv_omega] at hs2
  have hget : m3 ⊨ tlState env o ∗ memRegion (A - 4128#64) 4128 ∗ Lent env.pl ∗
      (memRegion (A - 4192#64) 64 ∗ env.A.pool (Libc.AllocLog.allocLog s0.trace) ∗
        Libc.errnoAny env.ea ∗ R ∗ GSaved A r0) :=
    Satisfies.of_eq hs2 (by ac_rfl)
  refine get_call hE hTl.1 o hrun (c_4812 hP hCL3) hAal hCL3
    (by simp (disch := decide) only [upd_ne, upd_same]; rfl)
    hget fun sf r1 r2 r3 r4 r5 r6 r7 r8 hq => ?_
  rw [← mkS_self sf, r2, r3, pc4]
  obtain ⟨rf, erf⟩ : ∃ rf, rf = sf.regs.regs := ⟨_, rfl⟩
  rw [← erf]
  have h0 : rf 0#5 = o.errAddr := by rw [erf]; exact r7
  have hk : ∀ k : BitVec 5, 23 ≤ k.toNat → k.toNat < 29 → rf k = s0.regs.regs k := by
    intro k k1 k2
    have a : ∀ j : BitVec 5, j.toNat < 23 → k ≠ j := fun j hj h => by subst h; omega
    have n29 : k ≠ 29#5 := by intro h; subst h; simp at k2
    have n30 : k ≠ 30#5 := by intro h; subst h; simp at k2
    rw [erf, r4 k (by omega) (by omega)]
    simp only [upd_ne _ _ n29, upd_ne _ _ (a 0#5 (by decide))]
    rw [er0]
  have hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (sf.vregs.regs k).truncate 64 = (s0.vregs.regs k).truncate 64 := fun k k1 k2 => r5 k k1 k2
  have hmerge : ∀ (mm : Memory) (F : SepProp), (mm ⊨ memRegion (A - 4192#64) 64 ∗
      memRegion (A - 4128#64) 4128 ∗ F) → mm ⊨ memRegion (A - 4192#64) 4192 ∗ F := by
    intro mm F h
    exact sat_merge (n := 64) (k := 4128) (by bv_omega) (by omega) (by omega) h
  have hq1 := hmerge _ (tlState env o ∗ Lent env.pl ∗ env.A.pool (Libc.AllocLog.allocLog s0.trace) ∗
    Libc.errnoAny env.ea ∗ R ∗ GSaved A r0) (Satisfies.of_eq hq (by ac_rfl))
  -- mov x19, x0; cbz x0
  refine Reach.mk r1 (c_4816 hP r6) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4, h0]
  refine Reach.mk r1 (c_4820 hP r6) ?_
  rw [ex_cbz _ (by decide), upd_ne _ _ (by decide), h0]
  have hk' : ∀ (x : BitVec 64) (k : BitVec 5), 23 ≤ k.toNat → k.toNat < 29 →
      upd rf 19#5 x k = s0.regs.regs k := by
    intro x k k1 k2
    have n19 : k ≠ 19#5 := by intro h; subst h; simp at k1
    rw [upd_ne _ _ n19]; exact hk k k1 k2
  by_cases he : o.errAddr = 0#64
  · rw [if_pos he, show env.pl.base + BitVec.ofNat 64 (4812 + 4 + 4) + 0x40#64 =
      env.pl.base + BitVec.ofNat 64 4884 from pc_add _ _ 64]
    have ho : o.hasState = false := by
      cases o with
      | none => rfl
      | array a => rfl
      | both a' e' =>
        exfalso
        have hm1 : sf.mem ⊨ tlState env (.both a' e') ∗ (memRegion (A - 4192#64) 4192 ∗
            env.A.pool (Libc.AllocLog.allocLog s0.trace) ∗ Libc.errnoAny env.ea ∗ GSaved A r0 ∗
            Lent env.pl ∗ R) := Satisfies.of_eq hq1 (by ac_rfl)
        obtain ⟨X, hX1, _⟩ := tlBoth_split hm1
        exact errState_ne_zero hX1 he
    refine get_alloc hE hTl.2 s0 R o A hAal esA ho sf r8 _ _ sf.mem _ r1 r6 (hk' _) hv ?_
    rw [r8, ← er0]
    exact Satisfies.of_eq hq1 (by ac_rfl)
  · rw [if_neg he, pc4]
    cases o with
    | none => exact absurd rfl he
    | array a' => exact absurd rfl he
    | both a' e' =>
      have hm1 : sf.mem ⊨ tlState env (.both a' e') ∗ (memRegion (A - 4192#64) 4192 ∗
          env.A.pool (Libc.AllocLog.allocLog s0.trace) ∗ Libc.errnoAny env.ea ∗ GSaved A r0 ∗
          Lent env.pl ∗ R) := Satisfies.of_eq hq1 (by ac_rfl)
      have hnd := tlState_nodup hm1
      refine get_pop hE s0 R (.both a' e') A a' e' hAal esA ⟨rfl, fun _ _ => rfl⟩ sf
        (by rw [List.append_nil]; exact logsNet_nil _ hnd r8) _ _ sf.mem _ r1 r6 (upd_same _ _ _)
        (hk' e') hv ?_
      rw [r8, ← er0]
      exact Satisfies.of_eq hq1 (by ac_rfl)

end AeadNoLeaksTl
end

section
/-! `ERR_clear_error` from its entry. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace AeadNoLeaksTl


open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl
open AeadNoLeaksFw VerifiedLibraries.Musl ProofLib

variable {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}

/-- The saved registers of `ERR_clear_error`'s frame, and its unused cell. -/
def CSaved (A : BitVec 64) (r0 : BitVec 5 → BitVec 64) : SepProp :=
  (A ↦₆₄ r0 29#5) ∗ ((A + 8#64) ↦₆₄ r0 30#5) ∗ ((A + 16#64) ↦₆₄ r0 19#5) ∗ memRegion (A + 24#64) 8

/-- The goal of a run of `ERR_clear_error`. -/
abbrev CGoal (env : LibEnv) (cpu : V2.Cpu) (o : TlBlocks) (R : SepProp) (s0 : State) : State → Prop :=
  Outcome env.pl (putErrorSpec 4224 repC cpu env) o R s0

theorem clear_oom {s0 sf : State} {o : TlBlocks} {R F : SepProp} (hs : sf.status = .OutOfMemory)
    (hno : NoRoom env s0 o.missing) (h : sf.mem ⊨ R ∗ F) : CGoal env cpu o R s0 sf :=
  qq_oom hs hno h

/-- The epilogue at 5248. -/
theorem clear_epilogue (hE : EnvOk cpu env ex) (s0 : State) (R : SepProp) (o o' : TlBlocks) (A : BitVec 64)
    (hal : A &&& 0b1111#64 = 0#64) (esp : s0.sp = A + 32#64)
    (hgr : Growth.Ok .create env (Libc.AllocLog.allocLog s0.trace) o o')
    (st : State) (hln : Libc.AllocLog.LogsNet s0 st (o.blocks ++ []) (o'.blocks ++ []))
    (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
    (v : BitVec 5 → BitVec 128) (hrun : st.status = .Running) (hCL : (P env.pl ex).CodeLoaded m)
    (hk : ∀ k : BitVec 5, 20 ≤ k.toNat → k.toNat < 29 → r k = s0.regs.regs k)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (v k).truncate 64 = (s0.vregs.regs k).truncate 64)
    (hm : m ⊨ libState repC env o' (Libc.AllocLog.allocLog st.trace) ∗ memRegion (A - 4192#64) 4192 ∗
      CSaved A s0.regs.regs ∗ Lent env.pl ∗ R) :
    Reach cpu (P env.pl ex) (mkS st (env.pl.base + BitVec.ofNat 64 5248) r A ps m v)
      (CGoal env cpu o R s0) := by
  have hP := placeable hE
  obtain ⟨r0, er0⟩ : ∃ r0, r0 = s0.regs.regs := ⟨_, rfl⟩
  replace hm := putPost_intro hgr hln hm
  rw [← er0] at hk hm
  obtain ⟨M, eM⟩ : ∃ M : SepProp, M = (PutPost env o s0 st ∗ memRegion (A - 4192#64) 4192 ∗
      Lent env.pl ∗ R) := ⟨_, rfl⟩
  have h0 : m ⊨ CSaved A r0 ∗ M := Satisfies.of_eq hm (by rw [eM]; ac_rfl)
  unfold CSaved at h0
  have g29 : m ⊨ (A ↦₆₄ r0 29#5) ∗ (((A + 8#64) ↦₆₄ r0 30#5) ∗ ((A + 16#64) ↦₆₄ r0 19#5) ∗
      memRegion (A + 24#64) 8 ∗ M) := Satisfies.of_eq h0 (by ac_rfl)
  have g30 : m ⊨ ((A + 8#64) ↦₆₄ r0 30#5) ∗ ((A ↦₆₄ r0 29#5) ∗ ((A + 16#64) ↦₆₄ r0 19#5) ∗
      memRegion (A + 24#64) 8 ∗ M) := Satisfies.of_eq h0 (by ac_rfl)
  have g19 : m ⊨ ((A + 16#64) ↦₆₄ r0 19#5) ∗ ((A ↦₆₄ r0 29#5) ∗ ((A + 8#64) ↦₆₄ r0 30#5) ∗
      memRegion (A + 24#64) 8 ∗ M) := Satisfies.of_eq h0 (by ac_rfl)
  refine Reach.mk hrun (c_5248 hP hCL) ?_
  rw [ex_ldr64_sp _ (by decide) _ hal (sat64_read g19).2.1, (sat64_read g19).1, pc4]
  refine Reach.mk hrun (c_5252 hP hCL) ?_
  rw [ex_ldp64_post_sp _ _ (by decide) (by decide) _ hal (sat64_read g29).2.1
    (sat64_read g30).2.1, (sat64_read g29).1, (sat64_read g30).1, pc4]
  rw [show A + 0x20#64 = s0.sp by rw [esp]]
  refine Reach.mk hrun (c_5256 hP hCL) ?_
  rw [ex_ret]
  refine Reach.done (outcome_of_done (done_of_mkS hrun ?_ rfl ?_ hv ?_))
  · rw [upd_same, er0]
  · intro k hk1 hk2
    rw [← er0]
    by_cases h19 : k = 19#5
    · subst h19; simp (disch := decide) only [upd_ne, upd_same]
    by_cases h29 : k = 29#5
    · subst h29; simp (disch := decide) only [upd_ne, upd_same]
    have n30 : k ≠ 30#5 := by intro h; subst h; simp at hk2
    simp (disch := assumption) only [upd_ne]
    have a : ∀ j : Nat, j < 32 → k ≠ BitVec.ofNat 5 j → k.toNat ≠ j := fun j hj h e =>
      h (BitVec.eq_of_toNat_eq (by simp [e, Nat.mod_eq_of_lt hj]))
    have a1 := a 19 (by omega) h19
    have a6 := a 29 (by omega) h29
    exact hk k (by omega) (by omega)
  · have eframe : stackFrame s0 4224 = memRegion (A - 4192#64) 4224 := by
      show memRegion (s0.sp - BitVec.ofNat 64 4224) 4224 = _
      rw [esp, show A + 32#64 - BitVec.ofNat 64 4224 = A - 4192#64 by bv_omega]
    show m ⊨ (PutPost env o s0 st ∗ stackFrame s0 4224) ∗ Lent env.pl ∗ R
    rw [eframe, sepConj_assoc]
    have a1 : m ⊨ (A ↦₆₄ r0 29#5) ∗ ((A + 8#64) ↦₆₄ r0 30#5) ∗
        (((A + 16#64) ↦₆₄ r0 19#5) ∗ memRegion (A + 24#64) 8 ∗ M) :=
      Satisfies.of_eq h0 (by ac_rfl)
    have a2 := sat_cells2_region a1
    have a3 : m ⊨ ((A + 16#64) ↦₆₄ r0 19#5) ∗ (memRegion A 16 ∗ memRegion (A + 24#64) 8 ∗ M) :=
      Satisfies.of_eq a2 (by ac_rfl)
    have a4 := sat_cell_region a3
    have a5 : m ⊨ memRegion (A + 16#64) 8 ∗ memRegion (A + 24#64) 8 ∗ (memRegion A 16 ∗ M) :=
      Satisfies.of_eq a4 (by ac_rfl)
    have a6 := sat_merge (n := 8) (k := 8) (by bv_omega) (by omega) (by omega) a5
    have a7 : m ⊨ memRegion A 16 ∗ memRegion (A + 16#64) (8 + 8) ∗ M :=
      Satisfies.of_eq a6 (by ac_rfl)
    have a8 := sat_merge (n := 16) (k := 8 + 8) (by bv_omega) (by omega) (by omega) a7
    have a9 : m ⊨ memRegion (A - 4192#64) 4192 ∗ memRegion A (16 + (8 + 8)) ∗
        (PutPost env o s0 st ∗ Lent env.pl ∗ R) := Satisfies.of_eq a8 (by rw [eM]; ac_rfl)
    have a10 := sat_merge (n := 4192) (k := 16 + (8 + 8)) (by bv_omega) (by omega) (by omega) a9
    exact Satisfies.of_eq a10 (by ac_rfl)


/-! ## Emptying the queue -/

theorem slice_zero {bs : List (BitVec 8)} (off n : Nat)
    (h : ∀ j < n, bs[off + j]? = some 0#8) : (bs.drop off).take n = List.replicate n 0#8 := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k < n
  · rw [List.getElem?_take_of_lt hk, List.getElem?_drop, h k hk, List.getElem?_replicate, if_pos hk]
  · rw [List.getElem?_replicate, if_neg hk, List.getElem?_eq_none]
    rw [List.length_take]; omega

theorem leVal_replicate_zero (n : Nat) : leVal (List.replicate n 0#8) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    show (0#8).toNat + 256 * leVal (List.replicate n 0#8) = 0
    rw [ih]; rfl

theorem splice_zero_in (bs : List (BitVec 8)) (off k : Nat) (h : off + 8 ≤ bs.length)
    (h1 : off ≤ k) (h2 : k < off + 8) : (splice bs off (unpack64 0#64))[k]? = some 0#8 := by
  rw [unpack64_zero]
  unfold splice
  have e : (bs.take off).length = off := by rw [List.length_take]; omega
  rw [List.append_assoc, List.getElem?_append_right (by omega),
    List.getElem?_append_left (by rw [List.length_replicate]; omega),
    List.getElem?_replicate, if_pos (by omega)]

/-- The block after `stp xzr, xzr, [x19, #384]` holds the empty queue. -/
theorem ok_cleared {bs : List (BitVec 8)} (h : DataNull bs) :
    ErrBytesOk (splice (splice bs 384 (unpack64 0#64)) 392 (unpack64 0#64)) [] := by
  have hl := h.1
  have h1 := h.write 384 (by omega)
  have h2 := h1.write 392 (by omega)
  obtain ⟨b1, eb1⟩ : ∃ b1, b1 = splice bs 384 (unpack64 0#64) := ⟨_, rfl⟩
  rw [← eb1] at h1 h2 ⊢
  obtain ⟨b2, eb2⟩ : ∃ b2, b2 = splice b1 392 (unpack64 0#64) := ⟨_, rfl⟩
  rw [← eb2] at h2 ⊢
  have l1 := h1.1
  have l2 := h2.1
  have z : ∀ k, 384 ≤ k → k < 400 → b2[k]? = some 0#8 := by
    intro k k1 k2
    rw [eb2]
    by_cases h8 : k < 392
    · have : (splice b1 392 (unpack64 0#64))[k]? = b1[k]? := by
        unfold splice
        have e : (b1.take 392).length = 392 := by rw [List.length_take]; omega
        rw [List.append_assoc, List.getElem?_append_left (by omega), List.getElem?_take_of_lt h8]
      rw [this, eb1]
      exact splice_zero_in bs 384 k (by omega) k1 (by omega)
    · exact splice_zero_in b1 392 k (by omega) (by omega) (by omega)
  have z384 : u32At b2 384 = 0 := by
    unfold u32At
    rw [slice_zero 384 4 (fun j hj => z _ (by omega) (by omega)), leVal_replicate_zero]
  have z388 : u32At b2 388 = 0 := by
    unfold u32At
    rw [slice_zero 388 4 (fun j hj => z _ (by omega) (by omega)), leVal_replicate_zero]
  refine ⟨l2, by omega, by omega, ?_, ?_, ?_⟩
  · unfold u64At
    rw [slice_zero 392 8 (fun j hj => z _ (by omega) (by omega)), leVal_replicate_zero]
  · intro k hk
    unfold u64At
    rw [slice_zero (24 * k + 8) 8 (fun j hj => h2.2 k (by omega) j hj), leVal_replicate_zero]
  · apply List.eq_nil_of_length_eq_zero
    rw [ringQueue_length, z384, z388]

/-- From 4980, with `x19 = p` the error state: free the data of every entry, empty the queue and
return. -/

theorem clear_body (hE : EnvOk cpu env ex) (s0 : State) (R : SepProp) (o : TlBlocks) (A a p : BitVec 64)
    (hal : A &&& 0b1111#64 = 0#64) (esp : s0.sp = A + 32#64)
    (hgr : Growth.Ok .create env (Libc.AllocLog.allocLog s0.trace) o (.both a p))
    (st : State) (hln : Libc.AllocLog.LogsNet s0 st (o.blocks ++ []) ((TlBlocks.both a p).blocks ++ []))
    (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
    (v : BitVec 5 → BitVec 128) (hrun : st.status = .Running) (hCL : (P env.pl ex).CodeLoaded m)
    (h19 : r 19#5 = p)
    (hk : ∀ k : BitVec 5, 20 ≤ k.toNat → k.toNat < 29 → r k = s0.regs.regs k)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (v k).truncate 64 = (s0.vregs.regs k).truncate 64)
    (hm : m ⊨ tlState env (.both a p) ∗ env.A.pool (Libc.AllocLog.allocLog st.trace) ∗
      Libc.errnoAny env.ea ∗ memRegion (A - 4192#64) 4192 ∗ CSaved A s0.regs.regs ∗ Lent env.pl ∗ R) :
    Reach cpu (P env.pl ex) (mkS st (env.pl.base + BitVec.ofNat 64 4980) r A ps m v)
      (CGoal env cpu o R s0) := by
  have hP := placeable hE
  obtain ⟨X, hmX, hXfold⟩ := tlBoth_split hm
  clear hm
  obtain ⟨bs, q, ok, hea, hrng, hm1⟩ := errState_open' hmX
  have hd : DataNull bs := DataNull.of_ok ok
  obtain ⟨F, eF⟩ : ∃ F : SepProp, F = (memRegion (A - 4192#64) 96 ∗ X ∗
      Libc.errnoAny env.ea ∗ CSaved A s0.regs.regs ∗ Lent env.pl ∗ R ∗
      UserSpace.within (env.A.live p 400)) := ⟨_, rfl⟩
  have hstk : m ⊨ memRegion (A - 4192#64) (96 + 4096) ∗ ((p ↦ₛ bs) ∗ env.A.pool (Libc.AllocLog.allocLog st.trace) ∗
      X ∗ Libc.errnoAny env.ea ∗ CSaved A s0.regs.regs ∗ Lent env.pl ∗ R ∗
      UserSpace.within (env.A.live p 400)) := Satisfies.of_eq hm1 (by ac_rfl)
  have hs2 := sat_split (n := 96) (k := 4096) (by omega) hstk
  rw [show A - 4192#64 + BitVec.ofNat 64 96 = A - 4096#64 by bv_omega] at hs2
  have hblk : m ⊨ (p ↦ₛ bs) ∗ (env.A.pool (Libc.AllocLog.allocLog st.trace) ∗ memRegion (A - 4096#64) 4096 ∗ F) :=
    Satisfies.of_eq hs2 (by rw [eF]; ac_rfl)
  have hrd := hd.read hblk 0 (by omega)
  refine Reach.mk hrun (c_4980 hP hCL) ?_
  rw [show BitVec.ofNat 64 (24 * 0 + 8) = 8#64 from rfl] at hrd
  rw [ex_ldr64_gpr _ _ (by decide) (by decide) _ (by rw [h19]; exact hrd.2), h19, hrd.1, pc4]
  have hpre : m ⊨ (env.A.pool (Libc.AllocLog.allocLog st.trace) ∗ memRegion (A - 4096#64) 4096) ∗ ((p ↦ₛ bs) ∗ F) :=
    Satisfies.of_eq hblk (by ac_rfl)
  refine bl_hook' hE extern_free (Libc.AllocLog.freeSpec env.A) (0#64, [], st.trace) (free_hook (hooksOk hE))
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) ((p ↦ₛ bs) ∗ F) hrun (c_4984 hP hCL)
    hal hCL ?_ fun sf r1 r2 r3 r4 r5 r6 hq => ?_
  · show m ⊨ (⌜_ ∧ _⌝ ∗ (env.A.pool (Libc.AllocLog.allocLog st.trace) ∗
        (if (0#64 : BitVec 64) = 0#64 then emp
          else env.A.live 0#64 ([] : List (BitVec 8)).length ∗ ((0#64 : BitVec 64) ↦ₛ []))) ∗
        stackAt A externStack) ∗ _
    rw [if_pos rfl, sepConj_emp, show stackAt A externStack = memRegion (A - 4096#64) 4096 from rfl,
      sepConj_assoc, sat_pure_sep]
    refine ⟨⟨?_, rfl⟩, hpre⟩
    simp [Reg.x0]
  have hq0 : sf.mem ⊨ ((⌜sf.trace = st.trace⌝ ∗ env.A.pool (Libc.AllocLog.allocLog st.trace)) ∗
      memRegion (A - 4096#64) 4096) ∗ ((p ↦ₛ bs) ∗ F) := hq
  rw [sepConj_assoc, sepConj_assoc, sat_pure_sep] at hq0
  obtain ⟨htg, hq'⟩ := hq0
  have g19 : sf.regs.regs 19#5 = p := by
    rw [r4 19#5 (by decide) (by decide), upd_ne _ _ (by decide), h19]
  have h0st : FreeInv env ex sf.regs.regs sf.vregs.regs p A F st.trace 4988 sf :=
    ⟨r1, by rw [r2, pc4], r3, g19, fun _ _ _ _ => rfl, fun _ _ _ => rfl, r6, htg, bs, hd,
      Satisfies.of_eq hq' (by ac_rfl)⟩
  have sfk : ∀ k : BitVec 5, 20 ≤ k.toNat → k.toNat < 29 → sf.regs.regs k = s0.regs.regs k := by
    intro k k1 k2
    have n0 : k ≠ 0#5 := by intro h; subst h; simp at k1
    rw [r4 k (by omega) (by omega), upd_ne _ _ n0]
    exact hk k k1 k2
  have sfv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (sf.vregs.regs k).truncate 64 = (s0.vregs.regs k).truncate 64 := by
    intro k k1 k2; rw [r5 k k1 k2]; exact hv k k1 k2
  refine free_entry hE hal 4988 1 (by omega) (fun _ h => c_4988 hP h) (fun _ h => c_4992 hP h)
    (fun _ h => c_4996 hP h) (fun _ h => c_5000 hP h) sf h0st fun st1 h1 => ?_
  refine free_entry hE hal 5004 2 (by omega) (fun _ h => c_5004 hP h) (fun _ h => c_5008 hP h)
    (fun _ h => c_5012 hP h) (fun _ h => c_5016 hP h) st1 h1 fun st2 h2 => ?_
  refine free_entry hE hal 5020 3 (by omega) (fun _ h => c_5020 hP h) (fun _ h => c_5024 hP h)
    (fun _ h => c_5028 hP h) (fun _ h => c_5032 hP h) st2 h2 fun st3 h3 => ?_
  refine free_entry hE hal 5036 4 (by omega) (fun _ h => c_5036 hP h) (fun _ h => c_5040 hP h)
    (fun _ h => c_5044 hP h) (fun _ h => c_5048 hP h) st3 h3 fun st4 h4 => ?_
  refine free_entry hE hal 5052 5 (by omega) (fun _ h => c_5052 hP h) (fun _ h => c_5056 hP h)
    (fun _ h => c_5060 hP h) (fun _ h => c_5064 hP h) st4 h4 fun st5 h5 => ?_
  refine free_entry hE hal 5068 6 (by omega) (fun _ h => c_5068 hP h) (fun _ h => c_5072 hP h)
    (fun _ h => c_5076 hP h) (fun _ h => c_5080 hP h) st5 h5 fun st6 h6 => ?_
  refine free_entry hE hal 5084 7 (by omega) (fun _ h => c_5084 hP h) (fun _ h => c_5088 hP h)
    (fun _ h => c_5092 hP h) (fun _ h => c_5096 hP h) st6 h6 fun st7 h7 => ?_
  refine free_entry hE hal 5100 8 (by omega) (fun _ h => c_5100 hP h) (fun _ h => c_5104 hP h)
    (fun _ h => c_5108 hP h) (fun _ h => c_5112 hP h) st7 h7 fun st8 h8 => ?_
  refine free_entry hE hal 5116 9 (by omega) (fun _ h => c_5116 hP h) (fun _ h => c_5120 hP h)
    (fun _ h => c_5124 hP h) (fun _ h => c_5128 hP h) st8 h8 fun st9 h9 => ?_
  refine free_entry hE hal 5132 10 (by omega) (fun _ h => c_5132 hP h) (fun _ h => c_5136 hP h)
    (fun _ h => c_5140 hP h) (fun _ h => c_5144 hP h) st9 h9 fun st10 h10 => ?_
  refine free_entry hE hal 5148 11 (by omega) (fun _ h => c_5148 hP h) (fun _ h => c_5152 hP h)
    (fun _ h => c_5156 hP h) (fun _ h => c_5160 hP h) st10 h10 fun st11 h11 => ?_
  refine free_entry hE hal 5164 12 (by omega) (fun _ h => c_5164 hP h) (fun _ h => c_5168 hP h)
    (fun _ h => c_5172 hP h) (fun _ h => c_5176 hP h) st11 h11 fun st12 h12 => ?_
  refine free_entry hE hal 5180 13 (by omega) (fun _ h => c_5180 hP h) (fun _ h => c_5184 hP h)
    (fun _ h => c_5188 hP h) (fun _ h => c_5192 hP h) st12 h12 fun st13 h13 => ?_
  refine free_entry hE hal 5196 14 (by omega) (fun _ h => c_5196 hP h) (fun _ h => c_5200 hP h)
    (fun _ h => c_5204 hP h) (fun _ h => c_5208 hP h) st13 h13 fun st14 h14 => ?_
  refine free_entry hE hal 5212 15 (by omega) (fun _ h => c_5212 hP h) (fun _ h => c_5216 hP h)
    (fun _ h => c_5220 hP h) (fun _ h => c_5224 hP h) st14 h14 fun st15 h15 => ?_
  refine free_entry hE hal 5228 16 (by omega) (fun _ h => c_5228 hP h) (fun _ h => c_5232 hP h)
    (fun _ h => c_5236 hP h) (fun _ h => c_5240 hP h) st15 h15 fun st16 h16 => ?_
  obtain ⟨hr16, hpc16, hsp16, g19', hkept, hv16, hCL16, htr16, bs', hd', hm16⟩ := h16
  refine Reach.congr (mkS_self st16) ?_
  rw [hpc16, hsp16]
  obtain ⟨rf, erf⟩ : ∃ rf, rf = st16.regs.regs := ⟨_, rfl⟩
  rw [← erf]
  rw [← erf] at g19' hkept
  -- stp xzr, xzr, [x19, #384]
  have w1 := sat_write64' hm16 384 (by rw [hd'.1]; omega) 0#64
  have w2 := sat_write64' w1.2 392 (by
    rw [(hd'.write 384 (by omega)).1]) 0#64
  have w0 := sat_write64' hm16 392 (by rw [hd'.1]) 0#64
  have e8 : p + BitVec.ofNat 64 384 + 8#64 = p + BitVec.ofNat 64 392 := by bv_omega
  refine Reach.mkC hr16 hCL16 (c_5244 hP hCL16) fun hCL17 => ?_
  have g384 : rf 19#5 + 0x180#64 = p + BitVec.ofNat 64 384 := by rw [g19']
  rw [ex_stp64_xzr _ (by decide) _ (by rw [g384]; exact w1.1) (by rw [g384, e8]; exact w0.1),
    g384, e8] at hCL17 ⊢
  rw [mkS_mem] at hCL17
  rw [pc4]
  have b2 := w2.2
  obtain ⟨m2, em2⟩ : ∃ m2, m2 = (st16.mem.write64 (p + BitVec.ofNat 64 384) 0#64).write64
      (p + BitVec.ofNat 64 392) 0#64 := ⟨_, rfl⟩
  rw [← em2] at hCL17 b2 ⊢
  obtain ⟨bs2, ebs2⟩ : ∃ bs2, bs2 = splice (splice bs' 384 (unpack64 0#64)) 392 (unpack64 0#64) :=
    ⟨_, rfl⟩
  have ok2 : ErrBytesOk bs2 [] := by rw [ebs2]; exact ok_cleared hd'
  rw [← ebs2] at b2
  have c1 : m2 ⊨ (p ↦ₛ bs2) ∗ (UserSpace.within (env.A.live p 400) ∗ (env.A.pool (Libc.AllocLog.allocLog st.trace) ∗
      memRegion (A - 4096#64) 4096 ∗ memRegion (A - 4192#64) 96 ∗ X ∗
      Libc.errnoAny env.ea ∗ CSaved A s0.regs.regs ∗ Lent env.pl ∗ R)) :=
    Satisfies.of_eq b2 (by rw [eF]; ac_rfl)
  have c2 := errState_close' ok2 hea hrng c1
  have c3 : m2 ⊨ memRegion (A - 4192#64) 96 ∗ memRegion (A - 4096#64) 4096 ∗
      (errState env.A p ∗ X ∗ env.A.pool (Libc.AllocLog.allocLog st.trace) ∗ Libc.errnoAny env.ea ∗
        CSaved A s0.regs.regs ∗ Lent env.pl ∗ R) := Satisfies.of_eq c2 (by ac_rfl)
  have c4 := sat_merge (n := 96) (k := 4096) (by bv_omega) (by omega) (by omega) c3
  rw [show 96 + 4096 = 4192 from rfl] at c4
  have c5 := hXfold _ _ (Satisfies.of_eq c4 (by ac_rfl) : m2 ⊨ errState env.A p ∗ X ∗
    (memRegion (A - 4192#64) 4192 ∗ env.A.pool (Libc.AllocLog.allocLog st.trace) ∗
      Libc.errnoAny env.ea ∗ CSaved A s0.regs.regs ∗ Lent env.pl ∗ R))
  have c6 : m2 ⊨ libState repC env (.both a p) (Libc.AllocLog.allocLog st16.trace) ∗
      memRegion (A - 4192#64) 4192 ∗ CSaved A s0.regs.regs ∗ Lent env.pl ∗ R := by
    rw [htr16]
    exact libState_intro (Satisfies.of_eq c5 (by ac_rfl))
  refine clear_epilogue hE s0 R o (.both a p) A hal esp hgr st16
    (logsNet_of_trace' htr16 hln) rf _ m2 _ hr16 hCL17 ?_ ?_ c6
  · intro k k1 k2
    have n29 : k ≠ 29#5 := by intro h; subst h; simp at k2
    rw [hkept k k1 (by omega) n29]; exact sfk k k1 k2
  · intro k k1 k2; rw [hv16 k k1 k2]; exact sfv k k1 k2



/-- The path at 5260: the thread has no error state yet (`o.hasState = false`): `calloc` one, set it, and clear. -/
theorem clear_alloc (hE : EnvOk cpu env ex)
    (hSet : internalOkAll setTlSym (setTlSpec (fr "CRYPTO_set_thread_local")))
    (s0 : State) (R : SepProp) (o : TlBlocks) (A : BitVec 64)
    (hal : A &&& 0b1111#64 = 0#64) (esp : s0.sp = A + 32#64) (ho : o.hasState = false)
    (st : State) (htr0 : st.trace = s0.trace) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
    (v : BitVec 5 → BitVec 128) (hrun : st.status = .Running) (hCL : (P env.pl ex).CodeLoaded m)
    (hk : ∀ k : BitVec 5, 20 ≤ k.toNat → k.toNat < 29 → r k = s0.regs.regs k)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (v k).truncate 64 = (s0.vregs.regs k).truncate 64)
    (hm : m ⊨ tlState env o ∗ env.A.pool (Libc.AllocLog.allocLog st.trace) ∗ Libc.errnoAny env.ea ∗
      memRegion (A - 4192#64) 4192 ∗ CSaved A s0.regs.regs ∗ Lent env.pl ∗ R) :
    Reach cpu (P env.pl ex) (mkS st (env.pl.base + BitVec.ofNat 64 5260) r A ps m v)
      (CGoal env cpu o R s0) := by
  have hP := placeable hE
  have hsplit : ∀ (mm : Memory) (F : SepProp), (mm ⊨ memRegion (A - 4192#64) 4192 ∗ F) →
      mm ⊨ memRegion (A - 4096#64) 4096 ∗ memRegion (A - 4192#64) 96 ∗ F := by
    intro mm F h
    have h' := sat_split (n := 96) (k := 4096) (by omega) h
    rw [show A - 4192#64 + BitVec.ofNat 64 96 = A - 4096#64 by bv_omega] at h'
    exact Satisfies.of_eq h' (by ac_rfl)
  have hmerge : ∀ (mm : Memory) (F : SepProp), (mm ⊨ memRegion (A - 4096#64) 4096 ∗
      memRegion (A - 4192#64) 96 ∗ F) → mm ⊨ memRegion (A - 4192#64) 4192 ∗ F := by
    intro mm F h
    have h' : mm ⊨ memRegion (A - 4192#64) 96 ∗ memRegion (A - 4096#64) 4096 ∗ F :=
      Satisfies.of_eq h (by ac_rfl)
    exact sat_merge (n := 96) (k := 4096) (by bv_omega) (by omega) (by omega) h'
  -- errno
  unfold Libc.errnoAny at hm
  have hm0 : m ⊨ (∃∗ e : BitVec 32, Glibc.errnoAt env.ea e) ∗ (tlState env o ∗
      env.A.pool (Libc.AllocLog.allocLog st.trace) ∗ memRegion (A - 4192#64) 4192 ∗
      CSaved A s0.regs.regs ∗ Lent env.pl ∗ R) := Satisfies.of_eq hm (by ac_rfl)
  rw [sepExists_sepConj, sat_sepExists] at hm0
  obtain ⟨e0, hm1⟩ := hm0
  have hF1 : m ⊨ (env.A.pool (Libc.AllocLog.allocLog st.trace) ∗ Glibc.errnoAt env.ea e0) ∗
      memRegion (A - 4096#64) 4096 ∗
      (R ∗ memRegion (A - 4192#64) 96 ∗ tlState env o ∗ CSaved A s0.regs.regs ∗ Lent env.pl) := by
    have h1 : m ⊨ memRegion (A - 4192#64) 4192 ∗ (env.A.pool (Libc.AllocLog.allocLog st.trace) ∗
        Glibc.errnoAt env.ea e0 ∗ R ∗ tlState env o ∗ CSaved A s0.regs.regs ∗ Lent env.pl) :=
      Satisfies.of_eq hm1 (by ac_rfl)
    exact Satisfies.of_eq (hsplit _ _ h1) (by ac_rfl)
  refine Reach.mk hrun (c_5260 hP hCL) ?_
  rw [ex_movz32 _ (by decide), pc4]
  refine Reach.mk hrun (c_5264 hP hCL) ?_
  rw [ex_movz32 _ (by decide), pc4]
  refine Reach.mk hrun (c_5268 hP hCL) ?_
  rw [ex_bl, pc4, show ∀ a b : BitVec 64, a + (b - a) = b from fun a b => by bv_omega]
  refine hook_entry_gen (linkOk hE) extern_calloc (Libc.AllocLog.callocSpec env.A env.ea)
    (1, 400, e0, st.trace) (calloc_hook (hooksOk hE)) rfl
    (R ∗ memRegion (A - 4192#64) 96 ∗ tlState env o ∗ CSaved A s0.regs.regs ∗ Lent env.pl)
    hrun hal hCL ?_ (fun sg hret hq => ?_) (fun sf ho' hn => ?_)
  · show m ⊨ (⌜_ ∧ _ ∧ _⌝ ∗ (env.A.pool (Libc.AllocLog.allocLog st.trace) ∗ Glibc.errnoAt env.ea e0) ∗
      stackAt A externStack) ∗ _
    rw [show stackAt A externStack = memRegion (A - 4096#64) 4096 from rfl, sepConj_assoc,
      sat_pure_sep]
    exact ⟨⟨by simp [Reg.x0, mkS_readGpr, upd_apply], by simp [Reg.x1, mkS_readGpr, upd_apply], rfl⟩,
      Satisfies.of_eq hF1 (by ac_rfl)⟩
  case refine_3 =>
    rcases ho' with ⟨hr, _⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨hs', h⟩
    · exact absurd hr.2.2 hn
    · exact absurd (sat_pure_sep.mp (show sf.mem ⊨ ⌜False⌝ ∗ _ from h)).1 id
    · exact absurd (sat_pure_sep.mp (show sf.mem ⊨ ⌜False⌝ ∗ _ from h)).1 id
    · have h' := (sat_pure_sep.mp (show sf.mem ⊨ ⌜¬ env.A.fits (Libc.AllocLog.allocLog st.trace) (1 * 400)⌝ ∗ _ from h))
      refine clear_oom hs' ?_ h'.2
      cases o with
      | both a e => simp [TlBlocks.hasState] at ho
      | none =>
        intro hF
        exact h'.1 (by rw [htr0] at *; exact hF.1)
      | array a =>
        intro hF
        exact h'.1 (by rw [htr0] at *; exact hF.1)
  have g1 := hret.running
  have g6 := hret.code
  have g2 : sg.pc = env.pl.base + BitVec.ofNat 64 5272 := by
    rw [hret.pc]; simp
  have g3 := hret.sp
  have g4 : KeptRegs sg (upd (upd r 0#5 ((((1#16 : BitVec 16).zeroExtend 64).truncate 32).zeroExtend 64))
      1#5 ((((0x190#16 : BitVec 16).zeroExtend 64).truncate 32).zeroExtend 64)) := by
    intro j j1 j2
    rw [hret.kept j j1 j2, upd_ne]
    intro h; subst h; simp at j2
  have g5 := hret.vkept
  rw [← mkS_self sg, g2, g3]
  have hkg : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 29 → sg.regs.regs j = r j := by
    intro j j1 j2
    rw [g4 j (by omega) (by omega), upd_hi _ _ _ (Or.inl (by decide)) j (by omega) j2,
      upd_hi _ _ _ (Or.inl (by decide)) j (by omega) j2]
  have hvg : ∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat < 16 →
      (sg.vregs.regs j).truncate 64 = (s0.vregs.regs j).truncate 64 := by
    intro j j1 j2; rw [g5 j j1 j2]; exact hv j j1 j2
  obtain ⟨p, ep⟩ : ∃ p, p = sg.readReg64 .x0 := ⟨_, rfl⟩
  have e0r : sg.regs.regs 0#5 = p := by rw [ep]; simp [Reg.x0, readGpr_eq]
  have hq' : sg.mem ⊨ ((if sg.readReg64 .x0 = 0#64 then
          ⌜sg.trace = st.trace ∧ (1 * 400 = 0 ∨ 2 ^ 64 ≤ 1 * 400 ∨ ¬ env.A.fits (Libc.AllocLog.allocLog st.trace) (1 * 400))⌝ ∗
            env.A.pool (Libc.AllocLog.allocLog st.trace) ∗
            ∃∗ e' : BitVec 32, ⌜(1 * 400 ≠ 0 → e' ≠ 0#32) ∧ (2 ^ 64 ≤ 1 * 400 → e' = Libc.ENOMEM)⌝ ∗
              Glibc.errnoAt env.ea e'
        else ⌜1 * 400 < 2 ^ 64 ∧ sg.trace = st.trace ++ [(Libc.AllocLog.AllocEv.malloc (sg.readReg64 .x0) (1 * 400)).toTrace] ∧
            Libc.AllocLog.liveAfter (Libc.AllocLog.allocLog st.trace) (sg.readReg64 .x0) = none⌝ ∗
          env.A.pool (Libc.AllocLog.allocLog st.trace ++ [.malloc (sg.readReg64 .x0) (1 * 400)]) ∗
          Libc.AllocLog.blockWith env.A (sg.readReg64 .x0) (List.replicate (1 * 400) 0#8) ∗
            Libc.errnoAny env.ea) ∗
      memRegion (A - 4096#64) 4096) ∗ (R ∗ memRegion (A - 4192#64) 96 ∗ tlState env o ∗
      CSaved A s0.regs.regs ∗ Lent env.pl) := hq
  rw [← ep] at hq'
  have hpk : ∀ j : BitVec 5, 20 ≤ j.toNat → j.toNat < 29 → sg.regs.regs j = s0.regs.regs j := by
    intro j j1 j2; rw [hkg j (by omega) j2]; exact hk j j1 j2
  refine Reach.mk g1 (c_5272 hP g6) ?_
  rw [ex_cbz _ (by decide), e0r]
  by_cases hz : p = 0#64
  · rw [if_pos hz, show env.pl.base + BitVec.ofNat 64 5272 + 0xffffffffffffffe8#64 =
      env.pl.base + BitVec.ofNat 64 5248 by bv_omega]
    rw [if_pos hz] at hq'
    have h1 : sg.mem ⊨ ⌜sg.trace = st.trace ∧ (1 * 400 = 0 ∨ 2 ^ 64 ≤ 1 * 400 ∨
        ¬ env.A.fits (Libc.AllocLog.allocLog st.trace) (1 * 400))⌝ ∗ ((∃∗ e' : BitVec 32,
          ⌜(1 * 400 ≠ 0 → e' ≠ 0#32) ∧ (2 ^ 64 ≤ 1 * 400 → e' = Libc.ENOMEM)⌝ ∗ Glibc.errnoAt env.ea e') ∗
        (env.A.pool (Libc.AllocLog.allocLog st.trace) ∗ memRegion (A - 4096#64) 4096 ∗ R ∗
        memRegion (A - 4192#64) 96 ∗ tlState env o ∗ CSaved A s0.regs.regs ∗ Lent env.pl)) :=
      Satisfies.of_eq hq' (by ac_rfl)
    rw [sat_pure_sep] at h1
    obtain ⟨⟨htg, hfit⟩, h1⟩ := h1
    rw [sepExists_sepConj, sat_sepExists] at h1
    obtain ⟨e', h1⟩ := h1
    rw [sepConj_assoc, sat_pure_sep] at h1
    obtain ⟨_, h1⟩ := h1
    have hnofit : ¬ env.A.fits (Libc.AllocLog.allocLog s0.trace) 400 := by
      rcases hfit with h | h | h
      · omega
      · omega
      · rw [← htr0]; simpa using h
    have h2 : sg.mem ⊨ Libc.errnoAny env.ea ∗ (env.A.pool (Libc.AllocLog.allocLog st.trace) ∗
        memRegion (A - 4096#64) 4096 ∗ R ∗ memRegion (A - 4192#64) 96 ∗ tlState env o ∗
        CSaved A s0.regs.regs ∗ Lent env.pl) := by
      unfold Libc.errnoAny
      rw [sepExists_sepConj, sat_sepExists]
      exact ⟨e', h1⟩
    have h3 := hmerge _ (env.A.pool (Libc.AllocLog.allocLog st.trace) ∗ Libc.errnoAny env.ea ∗ R ∗
      tlState env o ∗ CSaved A s0.regs.regs ∗ Lent env.pl) (Satisfies.of_eq h2 (by ac_rfl))
    have hnd := tlState_nodup (F := env.A.pool (Libc.AllocLog.allocLog st.trace) ∗ Libc.errnoAny env.ea ∗
      memRegion (A - 4192#64) 4192 ∗ R ∗ CSaved A s0.regs.regs ∗ Lent env.pl)
      (Satisfies.of_eq h3 (by ac_rfl))
    have h4 := libState_intro (o := o) (L := Libc.AllocLog.allocLog sg.trace)
      (F := memRegion (A - 4192#64) 4192 ∗ CSaved A s0.regs.regs ∗ Lent env.pl ∗ R) (by
        rw [htg]; exact Satisfies.of_eq h3 (by ac_rfl))
    refine clear_epilogue hE s0 R o o A hal esp (growth_nofit hnofit ho) sg
      (by rw [List.append_nil]; exact logsNet_nil _ hnd (htg.trans htr0)) _ _ _ _ g1 g6 hpk hvg h4
  rw [if_neg hz, pc4]
  rw [if_neg hz] at hq'
  simp only [Nat.one_mul] at hq'
  have h1 : sg.mem ⊨ ⌜400 < 2 ^ 64 ∧ sg.trace = st.trace ++ [(Libc.AllocLog.AllocEv.malloc p 400).toTrace] ∧
      Libc.AllocLog.liveAfter (Libc.AllocLog.allocLog st.trace) p = none⌝ ∗
      (Libc.AllocLog.blockWith env.A p (List.replicate 400 0#8) ∗
      env.A.pool (Libc.AllocLog.allocLog st.trace ++ [.malloc p 400]) ∗
      Libc.errnoAny env.ea ∗ memRegion (A - 4096#64) 4096 ∗ R ∗
      memRegion (A - 4192#64) 96 ∗ tlState env o ∗ CSaved A s0.regs.regs ∗ Lent env.pl) :=
    Satisfies.of_eq hq' (by ac_rfl)
  rw [sat_pure_sep] at h1
  obtain ⟨⟨hlt, htg, hlive⟩, h1⟩ := h1
  have hlog : Libc.AllocLog.allocLog sg.trace =
      Libc.AllocLog.allocLog st.trace ++ [.malloc p 400] := by
    rw [htg]; exact allocLog_snoc _ _ (by intro p' n h; cases h; norm_num)
  rw [← hlog] at h1
  have hlive0 : Libc.AllocLog.liveAfter (Libc.AllocLog.allocLog s0.trace) p = none := by
    rw [← htr0]; exact hlive
  have hlog0 : Libc.AllocLog.allocLog sg.trace = Libc.AllocLog.allocLog s0.trace ++ [.malloc p 400] := by
    rw [hlog, htr0]
  have hpure : p ≠ 0#64 ∧ p.toNat % Libc.mallocAlign = 0 := by
    have h1' := h1
    unfold Libc.AllocLog.blockWith at h1'
    rw [sepConj_assoc, sat_pure_sep] at h1'
    exact h1'.1
  have hrg : p.toNat + 400 ≤ 2 ^ 48 := by
    have := blockWith_range (F := env.A.pool (Libc.AllocLog.allocLog sg.trace) ∗
      Libc.errnoAny env.ea ∗ memRegion (A - 4096#64) 4096 ∗ R ∗
      memRegion (A - 4192#64) 96 ∗ tlState env o ∗ CSaved A s0.regs.regs ∗ Lent env.pl) h1 (by simp)
    simpa using this
  have hcells := sat_blockWith_cells h1
  have hsz : o.blocks.sizeAt p = none := by
    refine tlState_sizeAt_none (env := env) (m := sg.mem) (cs := List.replicate 400 0#8) (by simp)
      (F := env.A.live p (List.replicate 400 0#8).length ∗ env.A.pool (Libc.AllocLog.allocLog sg.trace) ∗
      Libc.errnoAny env.ea ∗ memRegion (A - 4096#64) 4096 ∗ R ∗
      memRegion (A - 4192#64) 96 ∗ CSaved A s0.regs.regs ∗ Lent env.pl) ?_
    exact Satisfies.of_eq hcells (by ac_rfl)
  have hnd : (o.blocks.map Prod.fst).Nodup := by
    refine tlState_nodup (env := env) (m := sg.mem) (F := (p ↦ₛ List.replicate 400 0#8) ∗ env.A.live p (List.replicate 400 0#8).length ∗
      env.A.pool (Libc.AllocLog.allocLog sg.trace) ∗
      Libc.errnoAny env.ea ∗ memRegion (A - 4096#64) 4096 ∗ R ∗
      memRegion (A - 4192#64) 96 ∗ CSaved A s0.regs.regs ∗ Lent env.pl) ?_
    exact Satisfies.of_eq hcells (by ac_rfl)
  have hL1 : Libc.AllocLog.LogsNet s0 sg o.blocks (o.blocks ++ [(p, 400)]) :=
    logsNet_malloc o.blocks hnd p 400 (by norm_num) hsz hlive0 (by rw [htg, htr0])
  have herr : sg.mem ⊨ errState env.A p ∗ (env.A.pool (Libc.AllocLog.allocLog sg.trace) ∗
      Libc.errnoAny env.ea ∗ memRegion (A - 4096#64) 4096 ∗ R ∗ memRegion (A - 4192#64) 96 ∗
      tlState env o ∗ CSaved A s0.regs.regs ∗ Lent env.pl) := by
    unfold errState
    rw [sepExists_sepConj, sat_sepExists]
    refine ⟨List.replicate 400 0#8, ?_⟩
    rw [sepConj_assoc, sat_pure_sep]
    exact ⟨⟨_, errBytes_zero⟩, Satisfies.of_eq h1 (by ac_rfl)⟩
  have h7 := hmerge sg.mem (errState env.A p ∗ env.A.pool (Libc.AllocLog.allocLog sg.trace) ∗
      Libc.errnoAny env.ea ∗ R ∗ tlState env o ∗ CSaved A s0.regs.regs ∗ Lent env.pl)
    (Satisfies.of_eq herr (by ac_rfl))
  have hpre_set : sg.mem ⊨ (tlState env o ∗ errState env.A p ∗ env.A.pool (Libc.AllocLog.allocLog sg.trace) ∗
      Libc.errnoAny env.ea ∗ memRegion (A - 4192#64) 4192) ∗ Lent env.pl ∗ (R ∗ CSaved A s0.regs.regs) :=
    Satisfies.of_eq h7 (by ac_rfl)
  -- mov x19, x0 ; adrp+add x2 ; mov w0, wzr ; mov x1, x19 ; bl set
  refine Reach.mk g1 (c_5276 hP g6) ?_
  rw [ex_mov _ _ (by decide) (by decide), e0r, pc4]
  refine a_5280 hP g1 g6 ?_
  refine Reach.mk g1 (c_5288 hP g6) ?_
  rw [ex_mov32_xzr _ (by decide), pc4]
  refine Reach.mk g1 (c_5292 hP g6) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  simp (disch := decide) only [upd_ne, upd_same]
  refine Reach.mk g1 (c_5296 hP g6) ?_
  rw [ex_bl, pc4, show ∀ a b : BitVec 64, a + (b - a) = b from fun a b => by bv_omega]
  have hOk := hSet.2 cpu env ex hE
  simp only [addr_setTl, fr_set] at hOk
  refine call_entry_gen (cpu := cpu) _ (o, p) hOk
    (R ∗ CSaved A s0.regs.regs) g1 hal g6
    (fun sf h => steps_cl h (by simpa only [mkS_mem] using g6)) ?_ (fun sh hret2 hu => ?_)
    (fun sf ho' hn => ?_)
  · simp only [withData]
    show sg.mem ⊨ (((⌜_⌝ ∗ tlState env o ∗ errState env.A p ∗ env.A.pool (Libc.AllocLog.allocLog sg.trace) ∗
      Libc.errnoAny env.ea ∗ memRegion (A - 4192#64) 4192) ∗ Lent env.pl) ∗ _)
    rw [sepConj_assoc, sepConj_assoc, sat_pure_sep]
    refine ⟨⟨?_, ?_, ?_, ho⟩, Satisfies.of_eq hpre_set (by ac_rfl)⟩
    · simp [State.readReg32, Reg.x0, mkS_readGpr, upd_apply]
    · simp [Reg.x1, mkS_readGpr, upd_apply]
    · simp [Reg.x2, mkS_readGpr, upd_apply, addr_errFree]
  case refine_3 =>
    rcases ho' with ⟨hr, _⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨hs', h⟩
    · exact absurd hr.2.2 hn
    · exact absurd (sat_pure_sep.mp (show sf.mem ⊨ ⌜False⌝ ∗ _ from h)).1 id
    · exact absurd (sat_pure_sep.mp (show sf.mem ⊨ ⌜False⌝ ∗ _ from h)).1 id
    · have h' := (sat_pure_sep.mp (show sf.mem ⊨ ⌜NoRoom env sg (if o = .none then [arraySize] else [])⌝ ∗ _ from h))
      exact clear_oom hs' (noRoom_after_alloc hpure.1 hpure.2 hrg hlive0 hlog0 h'.1 ho) h'.2
  have q1 := hret2.running
  have q6 := hret2.code
  have q2 : sh.pc = env.pl.base + BitVec.ofNat 64 5300 := by
    rw [hret2.pc]; simp
  have q3 := hret2.sp
  rw [← mkS_self sh, q2, q3]
  have q4 : ∀ j : BitVec 5, 20 ≤ j.toNat → j.toNat < 29 → sh.regs.regs j = sg.regs.regs j := by
    intro j j1 j2
    have n0 : j ≠ 0#5 := by intro h; subst h; simp at j1
    have n1 : j ≠ 1#5 := by intro h; subst h; simp at j1
    have n2 : j ≠ 2#5 := by intro h; subst h; simp at j1
    have n19 : j ≠ 19#5 := by intro h; subst h; simp at j1
    have n30 : j ≠ 30#5 := by intro h; subst h; simp at j2
    rw [hret2.kept j (by omega) (by omega)]
    simp only [upd_ne _ _ n30, upd_ne _ _ n1, upd_ne _ _ n0, upd_ne _ _ n2, upd_ne _ _ n19]
  have q19 : sh.regs.regs 19#5 = p := by
    rw [hret2.kept _ (by decide) (by decide)]
    simp (disch := decide) only [upd_ne, upd_same]
  have hkh : ∀ j : BitVec 5, 20 ≤ j.toNat → j.toNat < 29 → sh.regs.regs j = s0.regs.regs j := by
    intro j j1 j2
    rw [q4 j j1 j2, hkg j (by omega) j2]; exact hk j j1 j2
  have hvh : ∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat < 16 →
      (sh.vregs.regs j).truncate 64 = (s0.vregs.regs j).truncate 64 := by
    intro j j1 j2; rw [hret2.vkept j j1 j2]; exact hvg j j1 j2
  have hu' : sh.mem ⊨ ((∃∗ o' : TlBlocks,
      ⌜o.Le o' ∧ Libc.AllocLog.LogsNet sg sh (o.blocks ++ [(p, errStateSize)]) o'.blocks ∧
        (if sh.readReg32 .x0 = 1#32 then o'.errAddr = p ∧ o'.hasState = true
         else sh.readReg32 .x0 = 0#32 ∧ o'.hasState = false ∧
           (env.reliable = false ∨ NoRoom env sg (if o = .none then [arraySize] else [])))⌝ ∗
        tlState env o' ∗ env.A.pool (Libc.AllocLog.allocLog sh.trace) ∗ Libc.errnoAny env.ea ∗
        memRegion (A - 4192#64) 4192) ∗ Lent env.pl) ∗ (R ∗ CSaved A s0.regs.regs) := hu
  have hu1 := Satisfies.of_eq hu' (by rw [sepConj_assoc])
  obtain ⟨o', hu2⟩ := sat_ex_front hu1
  rw [sepConj_assoc, sat_pure_sep] at hu2
  obtain ⟨⟨hle, hL2, hpost⟩, hu3⟩ := hu2
  have hL12 : Libc.AllocLog.LogsNet s0 sh o.blocks o'.blocks :=
    logsNet_trans hL1 (show Libc.AllocLog.LogsNet sg sh _ _ from hL2)
  have hlent : sh.mem ⊨ tlState env o' ∗ env.A.pool (Libc.AllocLog.allocLog sh.trace) ∗
      Libc.errnoAny env.ea ∗ memRegion (A - 4192#64) 4192 ∗ CSaved A s0.regs.regs ∗ Lent env.pl ∗ R :=
    Satisfies.of_eq hu3 (by ac_rfl)
  have ew : (sh.regs.regs 0#5).truncate 32 = sh.readReg32 .x0 := rfl
  refine Reach.mk q1 (c_5300 hP q6) ?_
  rw [ex_cbnz32 _ (by decide), ew]
  by_cases hw : sh.readReg32 .x0 = 1#32
  · rw [if_neg (by rw [hw]; decide), show env.pl.base + BitVec.ofNat 64 5300 +
      0xfffffffffffffec0#64 = env.pl.base + BitVec.ofNat 64 4980 by bv_omega]
    rw [if_pos hw] at hpost
    cases o' with
    | none => simp [TlBlocks.hasState] at hpost
    | array a' => simp [TlBlocks.hasState] at hpost
    | both a' e' =>
      have he : e' = p := hpost.1
      subst he
      refine clear_body hE s0 R o A a' e' hal esp ⟨hle, fun _ _ => rfl⟩ sh ?_ _ _ sh.mem _ q1 q6 q19 hkh hvh hlent
      simpa using hL12
  · rw [if_neg hw] at hpost
    rw [if_pos hpost.1, pc4]
    refine Reach.mk q1 (c_5304 hP q6) ?_
    rw [ex_b, show env.pl.base + BitVec.ofNat 64 (5300 + 4) + 0xffffffffffffffc8#64 =
      env.pl.base + BitVec.ofNat 64 5248 by bv_omega]
    have hgr : Growth.Ok .create env (Libc.AllocLog.allocLog s0.trace) o o' := by
      refine ⟨hle, fun hrel hF => ?_⟩
      rcases hpost.2.2 with h | h
      · rw [hrel] at h; exact absurd h (by decide)
      · exact absurd hF (noRoom_after_alloc hpure.1 hpure.2 hrg hlive0 hlog0 h ho)
    refine clear_epilogue hE s0 R o o' A hal esp hgr sh (by simpa using hL12) _ _ _ _ q1 q6 hkh hvh ?_
    have h8 := Satisfies.of_eq hlent (Q := tlState env o' ∗ env.A.pool (Libc.AllocLog.allocLog sh.trace) ∗
      Libc.errnoAny env.ea ∗ (memRegion (A - 4192#64) 4192 ∗ CSaved A s0.regs.regs ∗ Lent env.pl ∗ R)) (by ac_rfl)
    exact libState_intro h8




/-! ## `ERR_clear_error` from its entry -/

theorem fr_clrerr : fr "ERR_clear_error" = 4224 := by decide

theorem clear_dev
    (hTl : internalOkAll getTlSym (getTlSpec (fr "CRYPTO_get_thread_local")) ∧
      internalOkAll setTlSym (setTlSpec (fr "CRYPTO_set_thread_local"))) :
    publicOkAll "ERR_clear_error" (errQueueSpec (fr "ERR_clear_error") repC) := by
  refine publicOkAll_of 4952 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (codeOkAll_of' ?_)
  intro cpu env ex o R s0 ⟨hE, hpc, hrun, hpre, hal, hCL⟩
  have hP := placeable hE
  refine Reach.congr (mkS_self s0) ?_
  rw [hpc, fr_clrerr]
  rw [fr_clrerr] at hpre
  show Reach cpu _ _ (CGoal env cpu o R s0)
  obtain ⟨sp, esp⟩ : ∃ sp, sp = s0.sp := ⟨_, rfl⟩
  rw [← esp] at hal ⊢
  obtain ⟨r0, er0⟩ : ∃ r0, r0 = s0.regs.regs := ⟨_, rfl⟩
  rw [← er0]
  replace hpre : s0.mem ⊨ (libState repC env o (Libc.AllocLog.allocLog s0.trace) ∗
      memRegion (sp - 4224#64) 4224) ∗ Lent env.pl ∗ R := by
    rw [esp]; exact hpre
  rw [sepConj_assoc] at hpre
  have hpre1 := libState_elim hpre
  have h1 : s0.mem ⊨ memRegion (sp - 4224#64) (4192 + 32) ∗ (tlState env o ∗
      env.A.pool (Libc.AllocLog.allocLog s0.trace) ∗ Libc.errnoAny env.ea ∗ Lent env.pl ∗ R) :=
    Satisfies.of_eq hpre1 (by ac_rfl)
  have h2 := sat_split (n := 4192) (k := 32) (by omega) h1
  obtain ⟨A, eA⟩ : ∃ A, A = sp + 0xffffffffffffffe0#64 := ⟨_, rfl⟩
  have eA1 : sp - 4224#64 + BitVec.ofNat 64 4192 = A := by rw [eA]; bv_omega
  have eA2 : sp - 4224#64 = A - 4192#64 := by rw [eA]; bv_omega
  rw [eA1, eA2] at h2
  have hAal : A &&& 15#64 = 0#64 := by rw [al16_iff] at hal ⊢; bv_omega
  have esA : s0.sp = A + 32#64 := by rw [eA, ← esp]; bv_omega
  obtain ⟨G, eG⟩ : ∃ G : SepProp, G = (memRegion (A - 4192#64) 4192 ∗ tlState env o ∗
      env.A.pool (Libc.AllocLog.allocLog s0.trace) ∗ Libc.errnoAny env.ea ∗ Lent env.pl ∗ R) :=
    ⟨_, rfl⟩
  have h3 : s0.mem ⊨ memRegion A (16 + 16) ∗ G := by rw [eG]; exact Satisfies.of_eq h2 (by ac_rfl)
  have h4 := sat_split (n := 16) (k := 16) (by omega) h3
  rw [show BitVec.ofNat 64 16 = 16#64 from rfl] at h4
  obtain ⟨c0, c1, h5⟩ := sat_cells2 h4
  have h6 : s0.mem ⊨ memRegion (A + 16#64) (8 + 8) ∗ ((A ↦₆₄ c0) ∗ ((A + 8#64) ↦₆₄ c1) ∗ G) :=
    Satisfies.of_eq h5 (by ac_rfl)
  have h7 := sat_split (n := 8) (k := 8) (by omega) h6
  rw [show A + 16#64 + BitVec.ofNat 64 8 = A + 24#64 by bv_omega] at h7
  have h7' : s0.mem ⊨ memRegion (A + 16#64) (8 + 8) ∗ ((A ↦₆₄ c0) ∗ ((A + 8#64) ↦₆₄ c1) ∗ G) := h6
  obtain ⟨c2, c3, h8⟩ := sat_cells2 h7'
  obtain ⟨m0, em0⟩ : ∃ m0, m0 = s0.mem := ⟨_, rfl⟩
  have s29 : s0.mem ⊨ (A ↦₆₄ c0) ∗ (((A + 8#64) ↦₆₄ c1) ∗ ((A + 16#64) ↦₆₄ c2) ∗
      ((A + 16#64 + 8#64) ↦₆₄ c3) ∗ G) := Satisfies.of_eq h8 (by ac_rfl)
  have s30 : s0.mem ⊨ ((A + 8#64) ↦₆₄ c1) ∗ ((A ↦₆₄ c0) ∗ ((A + 16#64) ↦₆₄ c2) ∗
      ((A + 16#64 + 8#64) ↦₆₄ c3) ∗ G) := Satisfies.of_eq h8 (by ac_rfl)
  have w29 := sat64_write s29 (r0 29#5)
  have w30 : s0.mem.write64 A (r0 29#5) ⊨ ((A + 8#64) ↦₆₄ c1) ∗ ((A ↦₆₄ r0 29#5) ∗
      ((A + 16#64) ↦₆₄ c2) ∗ ((A + 16#64 + 8#64) ↦₆₄ c3) ∗ G) := Satisfies.of_eq w29 (by ac_rfl)
  have w30' := sat64_write w30 (r0 30#5)
  obtain ⟨m1, em1⟩ : ∃ m1, m1 = (s0.mem.write64 A (r0 29#5)).write64 (A + 8#64) (r0 30#5) := ⟨_, rfl⟩
  rw [← em1] at w30'
  have w19 : m1 ⊨ ((A + 16#64) ↦₆₄ c2) ∗ ((A ↦₆₄ r0 29#5) ∗ ((A + 8#64) ↦₆₄ r0 30#5) ∗
      ((A + 16#64 + 8#64) ↦₆₄ c3) ∗ G) := Satisfies.of_eq w30' (by ac_rfl)
  have w19' := sat64_write w19 (r0 19#5)
  obtain ⟨m2, em2⟩ : ∃ m2, m2 = m1.write64 (A + 16#64) (r0 19#5) := ⟨_, rfl⟩
  rw [← em2] at w19'
  -- stp x29, x30, [sp, #-32]!; mov w0, wzr; str x19, [sp, #16]; mov x29, sp
  refine Reach.mkC hrun hCL (c_4952 hP hCL) fun hCL1 => ?_
  rw [ex_stp64_pre_sp _ _ (by decide) (by decide) _ hal
    (by rw [← eA]; exact (sat64_read s29).2.2) (by rw [← eA]; exact (sat64_read s30).2.2)] at hCL1 ⊢
  rw [mkS_mem] at hCL1
  rw [← eA] at hCL1
  rw [← eA, pc4, ← em1]
  rw [← em1] at hCL1
  refine Reach.mk hrun (c_4956 hP hCL1) ?_
  rw [ex_mov32_xzr _ (by decide), pc4]
  refine Reach.mkC hrun hCL1 (c_4960 hP hCL1) fun hCL2 => ?_
  rw [ex_str64_sp _ (by decide) _ hAal (sat64_read w19).2.2] at hCL2 ⊢
  rw [mkS_mem] at hCL2
  simp (disch := decide) only [upd_ne] at hCL2 ⊢
  rw [← em2] at hCL2 ⊢
  rw [pc4]
  refine Reach.mk hrun (c_4964 hP hCL2) ?_
  rw [ex_add_gpr_sp _ (by decide), pc4]
  -- bl CRYPTO_get_thread_local
  have e24 : A + 16#64 + 8#64 = A + 24#64 := by bv_omega
  have hsav : m2 ⊨ CSaved A r0 ∗ G := by
    rw [e24] at w19'
    have a1 : m2 ⊨ ((A + 24#64) ↦₆₄ c3) ∗ ((A ↦₆₄ r0 29#5) ∗ ((A + 8#64) ↦₆₄ r0 30#5) ∗
        ((A + 16#64) ↦₆₄ r0 19#5) ∗ G) := Satisfies.of_eq w19' (by ac_rfl)
    have a2 := sat_cell_region a1
    unfold CSaved
    exact Satisfies.of_eq a2 (by ac_rfl)
  have hstack : m2 ⊨ memRegion (A - 4192#64) (64 + 4128) ∗ (tlState env o ∗ Lent env.pl ∗
      (env.A.pool (Libc.AllocLog.allocLog s0.trace) ∗ Libc.errnoAny env.ea ∗ R ∗ CSaved A r0)) :=
    Satisfies.of_eq hsav (by rw [eG]; ac_rfl)
  have hs2 := sat_split (n := 64) (k := 4128) (by omega) hstack
  rw [show A - 4192#64 + BitVec.ofNat 64 64 = A - 4128#64 by bv_omega] at hs2
  have hget : m2 ⊨ tlState env o ∗ memRegion (A - 4128#64) 4128 ∗ Lent env.pl ∗
      (memRegion (A - 4192#64) 64 ∗ env.A.pool (Libc.AllocLog.allocLog s0.trace) ∗
        Libc.errnoAny env.ea ∗ R ∗ CSaved A r0) :=
    Satisfies.of_eq hs2 (by ac_rfl)
  refine get_call hE hTl.1 o hrun (c_4968 hP hCL2) hAal hCL2
    (by simp (disch := decide) only [upd_ne, upd_same]; rfl)
    hget fun sf r1 r2 r3 r4 r5 r6 r7 r8 hq => ?_
  rw [← mkS_self sf, r2, r3, pc4]
  obtain ⟨rf, erf⟩ : ∃ rf, rf = sf.regs.regs := ⟨_, rfl⟩
  rw [← erf]
  have h0 : rf 0#5 = o.errAddr := by rw [erf]; exact r7
  have hk : ∀ k : BitVec 5, 20 ≤ k.toNat → k.toNat < 29 → rf k = s0.regs.regs k := by
    intro k k1 k2
    have a : ∀ j : BitVec 5, j.toNat < 20 → k ≠ j := fun j hj h => by subst h; omega
    have n29 : k ≠ 29#5 := by intro h; subst h; simp at k2
    have n30 : k ≠ 30#5 := by intro h; subst h; simp at k2
    rw [erf, r4 k (by omega) (by omega)]
    simp only [upd_ne _ _ n29, upd_ne _ _ (a 0#5 (by decide))]
    rw [er0]
  have hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (sf.vregs.regs k).truncate 64 = (s0.vregs.regs k).truncate 64 := fun k k1 k2 => r5 k k1 k2
  have hmerge : ∀ (mm : Memory) (F : SepProp), (mm ⊨ memRegion (A - 4192#64) 64 ∗
      memRegion (A - 4128#64) 4128 ∗ F) → mm ⊨ memRegion (A - 4192#64) 4192 ∗ F := by
    intro mm F h
    exact sat_merge (n := 64) (k := 4128) (by bv_omega) (by omega) (by omega) h
  have hq1 := hmerge _ (tlState env o ∗ Lent env.pl ∗ env.A.pool (Libc.AllocLog.allocLog s0.trace) ∗
    Libc.errnoAny env.ea ∗ R ∗ CSaved A r0) (Satisfies.of_eq hq (by ac_rfl))
  -- mov x19, x0; cbz x0
  refine Reach.mk r1 (c_4972 hP r6) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4, h0]
  refine Reach.mk r1 (c_4976 hP r6) ?_
  rw [ex_cbz _ (by decide), upd_ne _ _ (by decide), h0]
  have hk' : ∀ (x : BitVec 64) (k : BitVec 5), 20 ≤ k.toNat → k.toNat < 29 →
      upd rf 19#5 x k = s0.regs.regs k := by
    intro x k k1 k2
    have n19 : k ≠ 19#5 := by intro h; subst h; simp at k1
    rw [upd_ne _ _ n19]; exact hk k k1 k2
  by_cases he : o.errAddr = 0#64
  · rw [if_pos he, show env.pl.base + BitVec.ofNat 64 (4972 + 4) + 0x11c#64 =
      env.pl.base + BitVec.ofNat 64 5260 from pc_add _ _ 284]
    have ho : o.hasState = false := by
      cases o with
      | none => rfl
      | array a => rfl
      | both a' e' =>
        exfalso
        have hm1 : sf.mem ⊨ tlState env (.both a' e') ∗ (memRegion (A - 4192#64) 4192 ∗
            env.A.pool (Libc.AllocLog.allocLog s0.trace) ∗ Libc.errnoAny env.ea ∗ CSaved A r0 ∗
            Lent env.pl ∗ R) := Satisfies.of_eq hq1 (by ac_rfl)
        obtain ⟨X, hX1, _⟩ := tlBoth_split hm1
        exact errState_ne_zero hX1 he
    refine clear_alloc hE hTl.2 s0 R o A hAal esA ho sf r8 _ _ sf.mem _ r1 r6 (hk' _) hv ?_
    rw [r8, ← er0]
    exact Satisfies.of_eq hq1 (by ac_rfl)
  · rw [if_neg he, pc4]
    cases o with
    | none => exact absurd rfl he
    | array a' => exact absurd rfl he
    | both a' e' =>
      have hm1 : sf.mem ⊨ tlState env (.both a' e') ∗ (memRegion (A - 4192#64) 4192 ∗
          env.A.pool (Libc.AllocLog.allocLog s0.trace) ∗ Libc.errnoAny env.ea ∗ CSaved A r0 ∗
          Lent env.pl ∗ R) := Satisfies.of_eq hq1 (by ac_rfl)
      have hnd := tlState_nodup hm1
      refine clear_body hE s0 R (.both a' e') A a' e' hAal esA ⟨rfl, fun _ _ => rfl⟩ sf
        (by rw [List.append_nil]; exact logsNet_nil _ hnd r8) _ _ sf.mem _ r1 r6 (upd_same _ _ _)
        (hk' e') hv ?_
      rw [r8, ← er0]
      exact Satisfies.of_eq hq1 (by ac_rfl)

end AeadNoLeaksTl
end

section
/-! `InitOk repC` and the combined statement. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AeadNoLeaksTl


open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl
open AeadNoLeaksFw VerifiedLibraries.Musl ProofLib

variable {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}

theorem ent_mono {P P' Q Q' : SepProp} (a : P ⊢ P') (b : Q ⊢ Q') : P ∗ Q ⊢ P' ∗ Q' := by
  intro h hh
  obtain ⟨h1, h2, hd, rfl, x, y⟩ := SepProp.holds_sepConj_iff.mp hh
  exact SepProp.holds_sepConj_iff.mpr ⟨h1, h2, hd, rfl, a _ x, b _ y⟩

theorem ent_pure {φ : Prop} {P Q : SepProp} (hφ : φ) (a : P ⊢ Q) : P ⊢ ⌜φ⌝ ∗ Q := by
  intro h hh
  have e : (⌜φ⌝ ∗ Q) = Q := by
    rw [show (⌜φ⌝ : SepProp) = emp from by
      show SepProp.pure φ = emp
      unfold SepProp.pure SepProp.emp
      congr 1; funext h; simp [hφ], emp_sepConj]
  rw [e]; exact a _ hh

theorem map_zip {α β γ δ : Type} (f : β → γ → δ) (g : α → β) (k : α → γ) :
    ∀ l : List α, l.map (fun d => f (g d) (k d)) = List.zipWith f (l.map g) (l.map k)
  | [] => rfl
  | a :: l => by
    rw [List.map_cons, List.map_cons, List.map_cons, List.zipWith_cons_cons, map_zip f g k l]

theorem data_syms : (lib.data.filter (!·.readOnly)).map (·.sym) =
    [onceSym, keyCreatedSym, keySym, destructorsSym, lockSym] := by decide +kernel

theorem data_bytes (pl : Placement) : (lib.data.filter (!·.readOnly)).map (lib.patchedData pl) =
    [zeros 4, zeros 4, zeros 4, leN 8 0 ++ zeros 32, zeros 40] := by
  have e : (zeros 40 : List (BitVec 8)) = leN 8 0 ++ zeros 32 := by decide
  rw [← e]; rfl

theorem initOk_repC : InitOk repC := by
  intro env
  have e1 : bssInit env.pl = (env.pl.ρ onceSym ↦ₛ zeros 4) ∗ (env.pl.ρ keyCreatedSym ↦ₛ zeros 4) ∗
      (env.pl.ρ keySym ↦ₛ zeros 4) ∗ (env.pl.ρ destructorsSym ↦ₛ (leN 8 0 ++ zeros 32)) ∗
      (env.pl.ρ lockSym ↦ₛ zeros 40) ∗ emp := by
    unfold bssInit
    rw [map_zip (fun s b => env.pl.ρ s ↦ₛ b) (fun d => d.sym) (lib.patchedData env.pl), data_syms,
      data_bytes]
    simp only [List.zipWith_cons_cons, List.zipWith_nil_left, sepAll, sepConj_emp]
  have e2 : bssInit env.pl ∗ env.T.keyFree =
      ((env.pl.ρ destructorsSym ↦ₛ (leN 8 (0#64 : BitVec 64).toNat ++ zeros 32)) ∗
        (env.pl.ρ lockSym ↦ₛ zeros 40) ∗ ((env.pl.ρ onceSym ↦ₛ zeros 4) ∗ env.T.keyFree)) ∗
      ((env.pl.ρ keyCreatedSym ↦ₛ zeros 4) ∗ (env.pl.ρ keySym ↦ₛ zeros 4)) := by
    rw [e1, sepConj_emp, show (0#64 : BitVec 64).toNat = 0 from rfl]
    ac_rfl
  rw [e2]
  unfold repC tlRest tsdView
  refine ent_mono (ent_mono (fun h hh => ?_) (ent_mono (fun h hh => ?_) (fun h hh => ?_)))
    (ent_pure (by first | rfl | trivial) (ent_mono (fun h hh => ?_) (fun h hh => ?_)))
  · exact ⟨0#64, ent_pure ⟨Or.inl rfl, fun h => by simp [TlBlocks.hasState] at h⟩ (fun _ x => x) _ hh⟩
  · exact ⟨true, hh⟩
  · exact ⟨true, hh⟩
  · rw [pointsTo32_eq_bytes]
    exact hh
  · exact bytes_entails_memRegion _ (zeros 4) _ hh

theorem all_dev
    (hTl : internalOkAll getTlSym (getTlSpec (fr "CRYPTO_get_thread_local")) ∧
      internalOkAll setTlSym (setTlSpec (fr "CRYPTO_set_thread_local"))) :
    publicOkAll "ERR_get_error" (errQueueSpec (fr "ERR_get_error") repC) ∧
      publicOkAll "ERR_clear_error" (errQueueSpec (fr "ERR_clear_error") repC) ∧ InitOk repC :=
  ⟨get_dev hTl, clear_dev hTl, initOk_repC⟩

end AeadNoLeaksTl

theorem AeadNoLeaksBoringssl.publicOkAll_ERR_get_error_clear_error_initOk_dev :
    AeadNoLeaksBoringssl.publicOkAll "ERR_get_error"
        (AeadNoLeaksBoringssl.errQueueSpec (AeadNoLeaksBoringssl.fr "ERR_get_error")
          AeadNoLeaksBoringssl.repC) ∧
      AeadNoLeaksBoringssl.publicOkAll "ERR_clear_error"
        (AeadNoLeaksBoringssl.errQueueSpec (AeadNoLeaksBoringssl.fr "ERR_clear_error")
          AeadNoLeaksBoringssl.repC) ∧
      AeadNoLeaksBoringssl.InitOk AeadNoLeaksBoringssl.repC :=
  AeadNoLeaksTl.all_dev AeadNoLeaksBoringssl.internalOkAll_CRYPTO_get_set_thread_local
end

theorem solution : type_of% @AeadNoLeaksBoringssl.publicOkAll_ERR_get_error_clear_error_initOk_dev :=
  @AeadNoLeaksBoringssl.publicOkAll_ERR_get_error_clear_error_initOk_dev
