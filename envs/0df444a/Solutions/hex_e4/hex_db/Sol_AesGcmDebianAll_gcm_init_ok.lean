-- Prove2me | solution 1 for AesGcmDebianAll.gcm_init_ok
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T05:43:45.051497+00:00
-- url     : https://prove2.me/submissions/c39cde61-78dd-46c2-8b52-67fc01f742ca

import Definitions.hex_43.hex_6e.Def_AesGcmDebianAll_Cpu
import Definitions.hex_19.hex_05.Def_AesGcmDebianAll_GcmRep
import Definitions.hex_6f.hex_9e.Def_AesGcmDebianAll_Math
import Definitions.hex_20.hex_68.Def_AesGcmDebianAll_PlacedObj
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Mathlib.Tactic.IntervalCases
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Mathlib.Data.List.Induction
import Theorems.hex_02.hex_22.Thm_UserSpace_range_of_owns
import Definitions.hex_63.hex_11.Def_Arm64V2_Isa
import Definitions.hex_76.hex_0a.Def_AesGcmDebian_Ref
import Theorems.hex_58.hex_c1.Thm_AesGcmDebianAll_publicOk_aes_v8_encrypt
import Theorems.hex_84.hex_c2.Thm_AesGcmDebianAll_publicOk_AES_encrypt
import Theorems.hex_aa.hex_7d.Thm_AesGcmDebianAll_publicOk_gcm_init_v8
import Theorems.hex_65.hex_54.Thm_AesGcmDebianAll_internalOk_gcm_init_4bit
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
theorem hooksOk {pl : Placement} {ex : String → Option (State → State)} (h : EnvOk pl ex) :
    HooksOk ex := h.2.2.1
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

theorem ex_stp64_gpr (a b n : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (hn : n ≠ 31#5)
    (off : BitVec 64) (hw1 : m.canWrite (r n + off) 8 = true)
    (hw2 : m.canWrite (r n + off + 8#64) 8 = true) :
    execInstWithSvc svc (.stp .W64 (.gpr a) (.gpr b) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps
        ((m.write64 (r n + off) (r a)).write64 (r n + off + 8#64) (r b)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw1, hw2, ha, hb, hn,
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

theorem ex_bl (off : BitVec 64) :
    execInstWithSvc svc (.bl off) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + off) (upd r 30#5 (pc + 4#64)) sp ps m v := by
  simp [execInstWithSvc]

theorem ex_hint (k : BitVec 7) :
    execInstWithSvc svc (.hint k) (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) r sp ps m v := by
  simp [execInstWithSvc]

theorem ex_nop :
    execInstWithSvc svc .nop (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) r sp ps m v := by
  simp [execInstWithSvc]

theorem ex_movz64 (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 16) :
    execInstWithSvc svc (.moveWide .W64 .MOVZ (.gpr d) imm 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, execMoveWide, State.writeReg, hd]

theorem ex_str64_gpr (a n : BitVec 5) (ha : a ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hw : m.canWrite (r n + off) 8 = true) :
    execInstWithSvc svc (.str .X64 (.gpr a) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write64 (r n + off) (r a)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw, ha, hn,
    Memory.writeSized, AddrMode.baseReg]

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

/-- `adrp xN, sym; add xN, xN, :lo12:sym` (adjacent, relaxed by the linker or not) puts
`sym + addend` into `xN`. -/
theorem adrp_add {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) {off : Nat} {r1 r2 : RelocEntry}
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
  have hnu : ∀ r', T.undefWeakBranch pl r' = false := by
    intro r'; unfold CodeBlock.undefWeakBranch; rw [text_weak]; rfl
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
    simp only [hrx, hprev, g1, hnu, ht1, hw1, Bool.false_and, Bool.false_eq_true, if_false]
    rw [k1]; rfl
  have pw2 : T.patchedWord pl (off + 4) = if pl.relax off then
        adrWord (adrTemplate w2) (pl.base + BitVec.ofNat 64 (off + 4)) (T.target pl r1)
      else lo12Word 0 w2 (T.target pl r1) := by
    unfold CodeBlock.patchedWord
    rw [h2]
    have e4 : off + 4 - 4 = off := by omega
    have d4 : decide (4 ≤ off + 4) = true := by simp
    simp only [hnr2, e4, d4, hrx, g2, hnu, ht2, tt, hw2, Bool.false_and, Bool.true_and,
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

theorem readable_of_ro {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ᵣ bs) ∗ F) : Readable m a bs :=
  fun j hj => sat_bytesRO_read hs j hj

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

theorem unpack64_eq_leBytes (v : BitVec 64) : unpack64 v = leBytes 8 v := by
  simp [unpack64, leBytes, List.range_succ]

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

theorem ex_blr (svc : State → State) (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64)
    (sp : BitVec 64) (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128) (n : BitVec 5)
    (hn : n ≠ 31#5) :
    execInstWithSvc svc (.blr (.gpr n)) (mkS s0 pc r sp ps m v) =
      mkS s0 (r n) (upd r 30#5 (pc + 4#64)) sp ps m v := by
  simp [execInstWithSvc, hn]

theorem ex_br (svc : State → State) (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64)
    (sp : BitVec 64) (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128) (n : BitVec 5)
    (hn : n ≠ 31#5) :
    execInstWithSvc svc (.br (.gpr n)) (mkS s0 pc r sp ps m v) =
      mkS s0 (r n) r sp ps m v := by
  simp [execInstWithSvc, hn]

/-! ## Judgments -/

/-- The goal of a run: the final state of the subroutine entered at `s0`. -/
def Done {α : Type} (pl : Placement) (spec : Spec α) (x : α) (R : SepProp) (s0 sf : State) : Prop :=
  Returned s0 sf ∧ CallingConventionPreserved s0 sf ∧
    (sf.mem ⊨ spec.post x s0 sf ∗ roData pl ∗ R)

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

theorem memset_hook {ex : String → Option (State → State)} (h : HooksOk ex) :
    HookSat ex "memset" cryptoMemsetSpec := h.2.2

theorem memset_mem : "memset" ∈ opensslDebianAesGcmAllText.externs := by rw [text_externs]; decide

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

theorem uAt8_unpack (v : BitVec 64) : uAt 8 (unpack64 v) 0 = v.toNat := by
  have e : ∀ j < 8, ((unpack64 v).getD (0 + j) 0).toNat = v.toNat / 2 ^ (8 * j) % 256 := by
    intro j hj
    rw [Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hj),
      Option.getD_some, unpack64_getElem v j hj, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have hlt := v.isLt
  simp only [uAt, List.range, List.range.loop, List.foldr_cons, List.foldr_nil]
  rw [e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega), e 4 (by omega),
    e 5 (by omega), e 6 (by omega), e 7 (by omega)]
  simp only [Nat.reduceMul, Nat.reducePow]
  omega

theorem uAt_take_drop (n : Nat) (bs : List (BitVec 8)) (off k : Nat) (hk : n ≤ k) :
    uAt n ((bs.drop off).take k) 0 = uAt n bs off := by
  have : ∀ i < n, ((bs.drop off).take k).getD (0 + i) 0 = bs.getD (off + i) 0 := by
    intro i hi
    simp only [Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_take,
      if_pos (show i < k by omega), List.getElem?_drop]
  unfold uAt
  suffices ∀ l : List Nat, (∀ i ∈ l, i < n) →
      l.foldr (fun i acc => acc * 256 + (((bs.drop off).take k).getD (0 + i) 0).toNat) 0 =
      l.foldr (fun i acc => acc * 256 + (bs.getD (off + i) 0).toNat) 0 from
    this _ (fun i hi => List.mem_range.mp hi)
  intro l
  induction l with
  | nil => intro _; rfl
  | cons c l ih =>
    intro hl
    simp only [List.foldr_cons]
    rw [ih (fun i hi => hl i (List.mem_cons_of_mem _ hi)), this c (hl c (by simp))]

/-! ## Carving a slice out of owned bytes -/


/-! ## Narrow stores -/

/-! ## Extra instructions -/

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_ldrw (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hr : m.canRead (r n + off) 4 = true) :
    execInstWithSvc svc (.ldr .W32 .W32 false (.gpr t) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r t ((m.read32 (r n + off)).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ht, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_tbz32 (t : BitVec 5) (ht : t ≠ 31#5) (bit : Nat) (off : BitVec 64) :
    execInstWithSvc svc (.tbz .W32 false (.gpr t) bit off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if (r t).getLsbD bit = false then pc + off else pc + 4#64) r sp ps m v := by
  cases h : (r t).getLsbD bit <;> simp [execInstWithSvc, ht, h]

end exec

/-! ## Runs of `mov xk, #0` -/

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

/-! ## The carry chain `adds; ccmp …, #2, lo; b.hi` -/

/-! ## Fetch inside a relocation-free slice -/

def noRel (F len : Nat) : Bool :=
  opensslDebianAesGcmAllText.relocs.all fun r => decide (r.off < F ∨ F + len ≤ r.off)

/-! ## Fetch from a decoded segment -/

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

def W_init : List (BitVec 32) :=
  [0xd503233f, 0xa9bd7bfd, 0x910003fd, 0xa90153f3, 0xaa0003f3, 0xaa0203f4, 0xd2803802, 0xa9025bf5,
   0xaa0103f5, 0x52800001, 0x94000000, 0xa9185674, 0x91014276, 0xaa1503e2, 0xaa1603e1, 0xaa1603e0,
   0xd63f0280, 0x90000000, 0xf9400000, 0x91058263, 0x90000002, 0x91000042, 0xf900b262, 0xb9400004,
   0xa9450660, 0xdac00c00, 0xdac00c21, 0xa9050660, 0x90000001, 0x90000000, 0x91000021, 0x91000000,
   0xa9008460, 0x36280124, 0x90000002, 0xf9400042, 0xf900b262, 0x90000000, 0xf9400000, 0x90000001,
   0xf9400021, 0xa9008061, 0xaa1603e1, 0x91018260, 0xaa0203f0, 0xa94153f3, 0xa9425bf5, 0xa8c37bfd,
   0xd50323bf, 0xd61f0200]

theorem sl_init : Slice 58912 W_init := by unfold Slice W_init; decide +kernel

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

/-- The six saved cells of the frame at `T`. -/
def SavA (T : BitVec 64) (r : BitVec 5 → BitVec 64) : SepProp :=
  (T ↦₆₄ r 29#5) ∗ ((T + 8#64) ↦₆₄ r 30#5) ∗ ((T + 16#64) ↦₆₄ r 19#5) ∗
  ((T + 24#64) ↦₆₄ r 20#5) ∗ ((T + 32#64) ↦₆₄ r 21#5) ∗ ((T + 40#64) ↦₆₄ r 22#5)

section
variable {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
  (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m)
include hP hCL

end

end AesGcm128.A

end
end

section
section
/-! Byte-string GHASH facts used by the representation `gcmRep`. -/

namespace AesGcmAll128

open AesGcmDebian AesGcmDebianAll Sp80038D Fips197

end AesGcmAll128

end
end

section
section
/-! # `CRYPTO_gcm128_init`: helpers -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcm128.A

open AesGcmDebian hiding publicOk internalOk withData EnvOk gotDirect
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebianAll Sp80038D Fips197
variable {cpu : Arm64.V2.Cpu}

/-! ## Math: `H` in host order -/

theorem ex_rev {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
    {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.dataProc1 .W64 .REV (.gpr d) (.gpr n)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (Arm64.rev64 (r n))) sp ps m v := by
  simp [execInstWithSvc, State.readReg, State.writeReg, hd, hn]

theorem blockOfBytes_unpack (a b : BitVec 64) :
    blockOfBytes (unpack64 a ++ unpack64 b) = Arm64.rev64 a ++ Arm64.rev64 b := by
  simp only [unpack64, List.cons_append, List.nil_append]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [blockOfBytes, List.foldl_cons, List.foldl_nil, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_append, Arm64.rev64,
    BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

theorem hNative_eq (a b : BitVec 64) (e : List (BitVec 8)) (he : unpack64 a ++ unpack64 b = e) :
    unpack64 (Arm64.rev64 a) ++ unpack64 (Arm64.rev64 b) = hNative (blockOfBytes e) := by
  have h := blockOfBytes_unpack a b
  rw [he] at h
  have h1 : (blockOfBytes e).extractLsb' 64 64 = Arm64.rev64 a := by
    rw [h]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; simp [hi, -BitVec.getLsbD_eq_getElem]
  have h2 : (blockOfBytes e).extractLsb' 0 64 = Arm64.rev64 b := by
    rw [h]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; simp [hi, -BitVec.getLsbD_eq_getElem]
  unfold hNative
  rw [h1, h2, unpack64_eq_leBytes, unpack64_eq_leBytes]

/-! ## Code -/

theorem nr_init1 : noRel 58912 40 = true := by unfold noRel; decide +kernel

theorem wi (i off : Nat) (w : BitVec 32) (hw : W_init[i]? = some w) (hoff : off = 58912 + 4 * i) :
    T.wordAt off = w := by
  obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.mp hw
  rw [hoff]; show opensslDebianAesGcmAllText.wordAt (58912 + 4 * i) = w
  rw [wordAt_of_slice sl_init i hi, e]

section
variable {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
  (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m)
include hP hCL

/-- Fetch of an unrelocated instruction of the function, in the relocation-free segment
`[F, F + len)`. -/
theorem fni {F len : Nat} (h : noRel F len = true) (i off : Nat) (w : BitVec 32) (ins : Instr)
    (hw : W_init[i]? = some w)
    (hoff : off = 58912 + 4 * i ∧ off % 4 = 0 ∧ off + 4 ≤ 79792 ∧ F ≤ off ∧ off < F + len)
    (hd : decode w = some ins) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some ins :=
  fetch_slice hP hCL sl_init i off hw ⟨hoff.1, hoff.2.1, hoff.2.2.1⟩
    (relocAt_none_of_range h hoff.2.2.2.1 hoff.2.2.2.2) hd

end

theorem nr_init2 : noRel 58956 24 = true := by unfold noRel; decide +kernel
theorem nr_init3 : noRel 58988 4 = true := by unfold noRel; decide +kernel
theorem nr_init4 : noRel 59000 24 = true := by unfold noRel; decide +kernel
theorem nr_init5 : noRel 59040 8 = true := by unfold noRel; decide +kernel
theorem nr_init6 : noRel 59056 4 = true := by unfold noRel; decide +kernel
theorem nr_init7 : noRel 59076 36 = true := by unfold noRel; decide +kernel

/-! ## Relocated instructions -/

def gotChkI (off : Nat) (sym : String) : Bool :=
  match T.relocAt? off, T.relocAt? (off + 4) with
  | some r1, some _ => (r1.kind == .adrGotPage) && (r1.sym == sym) && (r1.addend == 0)
  | _, _ => false

theorem gotPair_words (off : Nat) {w1 w2 : BitVec 32} (h1 : T.wordAt off = w1)
    (h2 : T.wordAt (off + 4) = w2)
    (h : (match T.relocAt? off, T.relocAt? (off + 4) with
      | some r1, some r2 =>
        r1.kind == .adrGotPage && r2.kind == .ld64GotLo12Nc &&
        r1.sym == r2.sym && r1.addend == 0 && r2.addend == 0 &&
        isAdrpWord w1 && isLdr64UnsignedWord w2 &&
        (w1 &&& 0x1f#32) == (w2 &&& 0x1f#32) &&
        ((w2 >>> 5) &&& 0x1f#32) == (w1 &&& 0x1f#32) &&
        (w1 &&& 0x1f#32) != 0x1f#32
      | _, _ => false) = true) : T.gotPairAt off = true := by
  unfold CodeBlock.gotPairAt
  rw [h1, h2]
  exact h

theorem relaxable_words (off : Nat) {w1 w2 : BitVec 32} (h1 : T.wordAt off = w1)
    (h2 : T.wordAt (off + 4) = w2)
    (h : (match T.relocAt? off, T.relocAt? (off + 4) with
      | some r1, some r2 =>
        r1.kind == .adrpHi21 && r2.kind == .addLo12 && r1.sym == r2.sym && r1.addend == r2.addend &&
        isAdrpWord w1 && isAddImm64Word w2 &&
        (w1 &&& 0x1f#32) == (w2 &&& 0x1f#32) &&
        ((w2 >>> 5) &&& 0x1f#32) == (w1 &&& 0x1f#32) &&
        (w1 &&& 0x1f#32) != 0x1f#32
      | _, _ => false) = true) : T.relaxableAt off = true := by
  unfold CodeBlock.relaxableAt
  rw [h1, h2]
  exact h

/-- A GOT access to a function of the block. -/
theorem got_fnI {pl : Placement} {ex : String → Option (State → State)}
    (hE : EnvOk pl ex) {off o i : Nat} {sym : String} {n : BitVec 5} {w1 w2 : BitVec 32}
    (hc : gotChkI off sym = true) (hg : T.gotPairAt off = true)
    (hsym : lookup sym opensslDebianAesGcmAllText.symbols = some o)
    (hw1 : W_init[i]? = some w1) (hw2 : W_init[i + 1]? = some w2) (hoff : off = 58912 + 4 * i)
    (hrd : w1.extractLsb' 0 5 = n)
    {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
    (hCL : (P pl ex).CodeLoaded m)
    (h : Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 (off + 8))
      (upd r n (pl.base + BitVec.ofNat 64 o)) sp ps m v) Q) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 off) r sp ps m v) Q := by
  unfold gotChkI at hc
  split at hc
  · rename_i r1 r2 h1 h2
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨k, es⟩, ea⟩ := hc
    have hd : gotDirect pl off = true := by
      have := gotRelaxed hE r1 (reloc_mem h1) k
      rwa [reloc_off h1] at this
    refine got_direct (placeable hE) h1 h2 hg hd (wi i off w1 hw1 hoff)
      (wi (i + 1) (off + 4) w2 hw2 (by omega)) hrd hrun hCL ?_
    rw [target_symbol es ea hsym]
    exact h
  · cases hc

/-- The capability word read through its address `pl.ρ "OPENSSL_armcap_P"`. -/
theorem rd_cap {pl : Placement} {cap : BitVec 32} {G : SepProp} {m : Memory}
    (h : m ⊨ capRes pl cap ∗ G) :
    m.canRead (pl.ρ "OPENSSL_armcap_P") 4 = true ∧ m.read32 (pl.ρ "OPENSSL_armcap_P") = cap := by
  unfold capRes at h
  have hr := readable_of_ro h
  have e0 : pl.ρ "OPENSSL_armcap_P" + BitVec.ofNat 64 0 = pl.ρ "OPENSSL_armcap_P" :=
    BitVec.add_zero _
  refine ⟨?_, ?_⟩
  · have := canRead_slice hr 0 4 (by simp [leBytes_length])
    rwa [e0] at this
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    have := read32_of hr 0 (by simp [leBytes_length]) (i / 8) (by omega)
    rw [e0, leBytes_getElem] at this
    have := congrArg (fun b : BitVec 8 => b.getLsbD (i % 8)) this
    simp only [BitVec.getLsbD_extractLsb', Nat.zero_add,
      show i % 8 < 8 by omega, decide_true, Bool.true_and] at this
    rwa [show 8 * (i / 8) + i % 8 = i by omega] at this

/-- The GOT access to `OPENSSL_armcap_P`: `x0` gets the address of the capability word. -/
theorem got_cap {pl : Placement} {ex : String → Option (State → State)}
    (hE : EnvOk pl ex)
    {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
    (hCL : (P pl ex).CodeLoaded m)
    (h : Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 58988)
      (upd r 0#5 (pl.ρ "OPENSSL_armcap_P")) sp ps m v) Q) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 58980) r sp ps m v) Q := by
  have hc : gotChkI 58980 "OPENSSL_armcap_P" = true := by unfold gotChkI; decide +kernel
  have hg : T.gotPairAt 58980 = true := (gotPair_words 58980 (wordAt_of_slice sl_init 17 (by decide)) (wordAt_of_slice sl_init 18 (by decide)) (by decide +kernel))
  have hx : lookup "OPENSSL_armcap_P" T.symbols = none := by decide +kernel
  unfold gotChkI at hc
  split at hc
  rotate_left
  · cases hc
  rename_i r1 r2 h1 h2
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨k, es⟩, ea⟩ := hc
  have ht : T.target pl r1 = pl.ρ "OPENSSL_armcap_P" := target_extern es ea hx
  have w1 := wi 17 58980 _ (show W_init[17]? = some 0x90000000#32 from rfl) rfl
  have w2 := wi 18 58984 _ (show W_init[18]? = some 0xf9400000#32 from rfl) rfl
  have hd : gotDirect pl 58980 = true := by
    have := gotRelaxed hE r1 (reloc_mem h1) k
    rwa [reloc_off h1] at this
  refine got_direct (placeable hE) h1 h2 hg hd w1 w2 (n := 0#5) (by decide) hrun hCL ?_
  rw [ht]
  exact h

/-- The adjacent `adrp x2; add x2` pair at `58992`: the address of `gcm_init_4bit`. -/
theorem init_adrp {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl)
    {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
    (hCL : (P pl ex).CodeLoaded m)
    (hcont : Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 59000)
      (upd r 2#5 (pl.base + BitVec.ofNat 64 57856)) sp ps m v) Q) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 58992) r sp ps m v) Q := by
  have hg : T.relaxableAt 58992 = true := (relaxable_words 58992 (wordAt_of_slice sl_init 20 (by decide)) (wordAt_of_slice sl_init 21 (by decide)) (by decide +kernel))
  have h1 : T.relocAt? 58992 = some { off := 58992, kind := .adrpHi21, sym := "gcm_init_4bit [libcrypto_lib_gcm128]" } := by decide +kernel
  have h2 : T.relocAt? (58992 + 4) = some { off := 58992 + 4, kind := .addLo12, sym := "gcm_init_4bit [libcrypto_lib_gcm128]" } := by decide +kernel
  have hx : lookup "gcm_init_4bit [libcrypto_lib_gcm128]" T.symbols = some 57856 := by
    decide +kernel
  have w1 := wi 20 58992 _ (show W_init[20]? = some 0x90000002#32 from rfl) rfl
  have w2 := wi 21 58996 _ (show W_init[21]? = some 0x91000042#32 from rfl) rfl
  refine adrp_add hP h1 h2 hg w1 w2 (n := 2#5) (by decide) hrun hCL ?_
  rw [target_symbol rfl rfl hx]
  exact hcont

theorem page_fin (pc tg : BitVec 64) :
    pageOf pc + (pageOf tg - pageOf pc) + (tg.extractLsb' 0 12).zeroExtend 64 = tg := by
  rw [BitVec.add_comm (pageOf pc) (pageOf tg - pageOf pc), BitVec.sub_add_cancel]
  exact page_add_lo tg

def rGm1 : RelocEntry := { off := 59024, kind := .adrpHi21, sym := "gcm_gmult_4bit [libcrypto_lib_gcm128]" }
def rGh1 : RelocEntry := { off := 59028, kind := .adrpHi21, sym := "gcm_ghash_4bit [libcrypto_lib_gcm128]" }
def rGm2 : RelocEntry := { off := 59032, kind := .addLo12, sym := "gcm_gmult_4bit [libcrypto_lib_gcm128]" }
def rGh2 : RelocEntry := { off := 59036, kind := .addLo12, sym := "gcm_ghash_4bit [libcrypto_lib_gcm128]" }

/-- The interleaved `adrp x1; adrp x0; add x1; add x0` at `59024`: the addresses of
`gcm_gmult_4bit` (`x1`) and `gcm_ghash_4bit` (`x0`). -/
theorem init_adrp2 {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl)
    {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
    (hCL : (P pl ex).CodeLoaded m)
    (hcont : ∀ x y : BitVec 64, x = pl.base + BitVec.ofNat 64 58176 →
      y = pl.base + BitVec.ofNat 64 58432 →
      Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 59040)
        (upd (upd r 1#5 x) 0#5 y) sp ps m v) Q) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 59024) r sp ps m v) Q := by
  have h1 : T.relocAt? 59024 = some rGm1 := by unfold rGm1; decide +kernel
  have h2 : T.relocAt? 59028 = some rGh1 := by unfold rGh1; decide +kernel
  have h3 : T.relocAt? 59032 = some rGm2 := by unfold rGm2; decide +kernel
  have h4 : T.relocAt? 59036 = some rGh2 := by unfold rGh2; decide +kernel
  have nr1 : T.relaxableAt 59024 = false := by decide +kernel
  have nr2 : T.relaxableAt 59028 = false := by decide +kernel
  have nr3 : (decide (4 ≤ 59032) && T.relaxableAt (59032 - 4)) = false := by decide +kernel
  have nr4 : (decide (4 ≤ 59036) && T.relaxableAt (59036 - 4)) = false := by decide +kernel
  have hx1 : lookup "gcm_gmult_4bit [libcrypto_lib_gcm128]" T.symbols = some 58176 := by
    decide +kernel
  have hx2 : lookup "gcm_ghash_4bit [libcrypto_lib_gcm128]" T.symbols = some 58432 := by
    decide +kernel
  have t1 := target_symbol (pl := pl) (r := rGm1) rfl rfl hx1
  have t2 := target_symbol (pl := pl) (r := rGh1) rfl rfl hx2
  have t3 := target_symbol (pl := pl) (r := rGm2) rfl rfl hx1
  have t4 := target_symbol (pl := pl) (r := rGh2) rfl rfl hx2
  have w1 := wi 28 59024 _ (show W_init[28]? = some 0x90000001#32 from rfl) rfl
  have w2 := wi 29 59028 _ (show W_init[29]? = some 0x90000000#32 from rfl) rfl
  have w3 := wi 30 59032 _ (show W_init[30]? = some 0x91000021#32 from rfl) rfl
  have w4 := wi 31 59036 _ (show W_init[31]? = some 0x91000000#32 from rfl) rfl
  refine Reach.mk hrun (fetch_adrp hP hCL h1 rfl nr1 w1 (by decide)) ?_
  rw [show Reg.fromZRBits ((0x90000001#32).extractLsb' 0 5) = .gpr 1#5 by decide,
    ex_adr _ _ _ _ _ _ _ _ _ _ (by decide), if_pos rfl, pc4]
  refine Reach.mk hrun (fetch_adrp hP hCL h2 rfl nr2 w2 (by decide)) ?_
  rw [show Reg.fromZRBits ((0x90000000#32).extractLsb' 0 5) = .gpr 0#5 by decide,
    ex_adr _ _ _ _ _ _ _ _ _ _ (by decide), if_pos rfl, pc4]
  refine Reach.mk hrun (fetch_addlo hP hCL h3 rfl nr3 w3 (by decide)) ?_
  rw [show Reg.fromSPBits ((0x91000021#32).extractLsb' 0 5) = .gpr 1#5 by decide,
    show Reg.fromSPBits ((0x91000021#32).extractLsb' 5 5) = .gpr 1#5 by decide,
    ex_add_imm _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrun (fetch_addlo hP hCL h4 rfl nr4 w4 (by decide)) ?_
  rw [show Reg.fromSPBits ((0x91000000#32).extractLsb' 0 5) = .gpr 0#5 by decide,
    show Reg.fromSPBits ((0x91000000#32).extractLsb' 5 5) = .gpr 0#5 by decide,
    ex_add_imm _ _ (by decide) (by decide), pc4]
  refine Reach.congr ?_ (hcont (pageOf (pl.base + BitVec.ofNat 64 59024) +
      (pageOf (T.target pl rGm1) - pageOf (pl.base + BitVec.ofNat 64 59024)) +
      ((T.target pl rGm2).extractLsb' 0 12).zeroExtend 64)
    (pageOf (pl.base + BitVec.ofNat 64 (59024 + 4)) +
      (pageOf (T.target pl rGh1) - pageOf (pl.base + BitVec.ofNat 64 (59024 + 4))) +
      ((T.target pl rGh2).extractLsb' 0 12).zeroExtend 64)
    (by rw [t1, t3]; exact page_fin _ _) (by rw [t2, t4]; exact page_fin _ _))
  congr 1
  funext j
  by_cases h0 : j = 0#5
  · subst h0; simp (config := { decide := true }) [upd_apply]
  by_cases h1' : j = 1#5
  · subst h1'; simp (config := { decide := true }) [upd_apply]
  simp only [upd_apply, if_neg h0, if_neg h1']

/-- `bl memset`. -/
theorem init_bl {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl)
    {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
    (hCL : (P pl ex).CodeLoaded m)
    (hcont : Reach cpu (P pl ex) (mkS s0 (pl.ρ "memset")
      (upd r 30#5 (pl.base + BitVec.ofNat 64 58956)) sp ps m v) Q) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 58952) r sp ps m v) Q := by
  have hc : (match T.relocAt? 58952 with
      | some r => (r.kind == .call26) && (r.sym == "memset") && (r.addend == 0) &&
          (T.b2bNext? r).isNone
      | none => false) = true := by decide +kernel
  have hx : lookup "memset" T.symbols = none := by decide +kernel
  split at hc
  rotate_left
  · cases hc
  rename_i r1 h1
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hc
  obtain ⟨⟨⟨k, es⟩, ea⟩, hb⟩ := hc
  have f := fetch_bl hP hCL h1 k hb
    (wi 10 58952 _ (show W_init[10]? = some 0x94000000#32 from rfl) rfl)
  refine Reach.mk hrun f ?_
  rw [ex_bl, target_extern es ea hx, pc4,
    show pl.base + BitVec.ofNat 64 58952 + (pl.ρ "memset" - (pl.base + BitVec.ofNat 64 58952)) =
      pl.ρ "memset" by rw [BitVec.add_comm, BitVec.sub_add_cancel]]
  exact hcont

/-! ## The walk -/

theorem sav3_region (T : BitVec 64) (r : BitVec 5 → BitVec 64) : SavA T r ⊢ memRegion T 48 := by
  have p0 := uncarve_pair T (r 29#5) (r 30#5) 0 0 16 rfl (by omega)
  have p1 := uncarve_pair T (r 19#5) (r 20#5) 16 0 32 rfl (by omega)
  have p2 := uncarve_pair T (r 21#5) (r 22#5) 32 0 48 rfl (by omega)
  simp only [memRegion_zero, emp_sepConj, sepConj_emp,
    show T + BitVec.ofNat 64 0 = T from BitVec.add_zero T, Nat.zero_add, Nat.reduceAdd] at p0 p1 p2
  unfold SavA
  refine Entails.trans (Entails.of_eq (Q := (((T + 32#64) ↦₆₄ r 21#5) ∗ ((T + 40#64) ↦₆₄ r 22#5) ∗
    (((T + 16#64) ↦₆₄ r 19#5) ∗ ((T + 24#64) ↦₆₄ r 20#5) ∗
    ((T ↦₆₄ r 29#5) ∗ ((T + 8#64) ↦₆₄ r 30#5))))) (by ac_rfl)) ?_
  exact Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
    (Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) p0)) p1))) p2

/-- The context after `memset`, cut at the fields the code writes (`Htable` whole: 256 bytes). -/
theorem ctx_split (c : BitVec 64) :
    (c ↦ₛ List.replicate 448 (0#8)) =
      (c ↦ₛ List.replicate 80 0#8) ∗ (((c + 80#64) ↦ₛ List.replicate 16 0#8) ∗
      (((c + 96#64) ↦ₛ List.replicate 256 0#8) ∗
      (((c + 352#64) ↦₆₄ 0#64) ∗ (((c + 360#64) ↦₆₄ 0#64) ∗ (((c + 368#64) ↦₆₄ 0#64) ∗
      (((c + 376#64) ↦₆₄ 0#64) ∗ (((c + 384#64) ↦₆₄ 0#64) ∗ (((c + 392#64) ↦₆₄ 0#64) ∗
      ((c + 400#64) ↦ₛ List.replicate 48 0#8))))))))) := by
  have e : List.replicate 448 (0#8) = List.replicate 80 0#8 ++ (List.replicate 16 0#8 ++
      (List.replicate 256 0#8 ++ (unpack64 0#64 ++ (unpack64 0#64 ++
      (unpack64 0#64 ++ (unpack64 0#64 ++ (unpack64 0#64 ++ (unpack64 0#64 ++
      List.replicate 48 0#8)))))))) := by decide +kernel
  rw [e]
  simp only [pointsToBytes_append, pointsTo64_eq_bytes, List.length_replicate, unpack64_length,
    BitVec.add_assoc, BitVec.reduceOfNat, BitVec.reduceAdd]

end AesGcm128.A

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

theorem within_elim (P : SepProp) : UserSpace.within P ⊢ P := fun _ h => h.1


theorem memRegion_range (a : BitVec 64) (n : Nat) :
    UserSpace.within (memRegion a n) ⊢ ⌜0 < n → UserSpace.Range a n⌝ ∗ memRegion a n := by
  intro h ⟨hh, hok⟩
  obtain ⟨m, hm⟩ := SepProp.holds_sepExists_iff.mp hh
  have hr : h = regionHeap a n m := hm
  refine SepProp.holds_sepConj_iff.mpr ⟨Heap.empty, h, Heap.disjoint_empty_left h,
    (Heap.union_empty_left h).symm, ⟨rfl, fun hn => ?_⟩, SepProp.holds_sepExists_iff.mpr ⟨m, hm⟩⟩
  refine UserSpace.range_of_owns hok hn fun i hi => ?_
  rw [hr]
  simp only [regionHeap]
  have : InRegion a n (a + BitVec.ofNat 64 i) := by
    unfold InRegion
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact lt_of_le_of_lt (Nat.mod_le _ _) hi
  simp [this]

theorem memRegion_within (a : BitVec 64) (n : Nat) :
    ⌜UserSpace.Range a n⌝ ∗ memRegion a n ⊢ UserSpace.within (memRegion a n) := by
  intro h hh
  obtain ⟨h₁, h₂, hd, rfl, ⟨he, hr⟩, hm⟩ := SepProp.holds_sepConj_iff.mp hh
  obtain ⟨m, hm⟩ := SepProp.holds_sepExists_iff.mp hm
  have e1 : h₁ = Heap.empty := he
  subst e1
  rw [Heap.union_empty_left]
  refine ⟨SepProp.holds_sepExists_iff.mpr ⟨m, hm⟩, ?_⟩
  have hr' : h₂ = regionHeap a n m := hm
  intro x hx
  rcases hx with hx | hx
  · rw [hr'] at hx
    simp only [regionHeap] at hx
    by_cases hin : InRegion a n x
    · unfold UserSpace.Addr
      unfold InRegion at hin
      unfold UserSpace.Range at hr
      have hxa : x = a + (x - a) := by bv_omega
      have := congrArg BitVec.toNat hxa
      rw [BitVec.toNat_add] at this
      have hlt := (x - a).isLt
      have ha := a.isLt
      omega
    · simp [hin] at hx
  · rw [hr'] at hx; simp [regionHeap] at hx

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

theorem Range_mono {a : BitVec 64} {n k : Nat} (h : UserSpace.Range a n) (hk : k ≤ n) :
    UserSpace.Range a k := by
  unfold UserSpace.Range at *; omega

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

theorem heapOk_singletonRO (a : BitVec 64) (b : BitVec 8) (h : UserSpace.Addr a) :
    UserSpace.HeapOk (Heap.singletonRO a b) := by
  intro x hx
  simp only [Heap.singletonRO] at hx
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

theorem Bnd_memRegion (a : BitVec 64) (n : Nat) (h : UserSpace.Range a n) : Bnd (memRegion a n) := by
  intro x hx
  have := AesGcmAllArm.memRegion_within a n x
    (SepProp.holds_sepConj_iff.mpr ⟨Heap.empty, x, Heap.disjoint_empty_left x,
      (Heap.union_empty_left x).symm, ⟨rfl, h⟩, hx⟩)
  exact this.2


theorem Bnd_bytes' : ∀ (bs : List (BitVec 8)) (a : BitVec 64),
    (0 < bs.length → UserSpace.Range a bs.length) → Bnd (a ↦ₛ bs)
  | [], a, _ => by
    unfold pointsToBytes; exact Bnd_emp
  | b :: bs, a, h => Bnd_bytes _ a (h (by simp))

theorem Bnd_bytesIn' (ro : Bool) (a : BitVec 64) (bs : List (BitVec 8))
    (h : 0 < bs.length → UserSpace.Range a bs.length) : Bnd (bytesIn ro a bs) := by
  unfold bytesIn; cases ro
  · exact Bnd_bytes' bs a h
  · cases bs with
    | nil => unfold pointsToBytesRO; exact Bnd_emp
    | cons b bs => exact Bnd_bytesRO _ a (h (by simp))

theorem within_pre {P F : SepProp} {m : Memory} (hb : Bnd P) (h : m ⊨ P ∗ F) :
    m ⊨ UserSpace.within P ∗ F := by
  obtain ⟨h0, hh, hm⟩ := h
  obtain ⟨h₁, h₂, hd, rfl, hp, hf⟩ := SepProp.holds_sepConj_iff.mp hh
  exact ⟨_, SepProp.holds_sepConj_iff.mpr ⟨h₁, h₂, hd, rfl, ⟨hp, hb _ hp⟩, hf⟩, hm⟩

theorem unwithin {X R : SepProp} {m : Memory} (h : m ⊨ UserSpace.within X ∗ R) : m ⊨ X ∗ R :=
  sat_sep_mono h (AesGcmAllArm.within_elim X)

theorem within_split' {P Q R : SepProp} {m : Memory} (h : m ⊨ UserSpace.within (P ∗ Q) ∗ R) :
    m ⊨ UserSpace.within P ∗ UserSpace.within Q ∗ R := by
  have := sat_sep_mono h (AesGcmAllArm.within_split P Q)
  exact Satisfies.of_eq this (by ac_rfl)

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

/-- The `Range` of an owned block, from `within`. -/
theorem rng_bytes {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp} {m : Memory}
    (h : m ⊨ UserSpace.within (a ↦ₛ bs) ∗ F) (hn : 0 < bs.length) :
    UserSpace.Range a bs.length := by
  obtain ⟨h0, hh, hm⟩ := h
  obtain ⟨h₁, h₂, hd, rfl, ⟨hp, hok⟩, hf⟩ := SepProp.holds_sepConj_iff.mp hh
  exact UserSpace.range_of_owns hok hn (bytes_phys bs a h₁ hp)

theorem rng_bytesIn {ro : Bool} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp} {m : Memory}
    (h : m ⊨ UserSpace.within (bytesIn ro a bs) ∗ F) (hn : 0 < bs.length) :
    UserSpace.Range a bs.length := by
  unfold bytesIn at h
  cases ro
  · exact rng_bytes h hn
  · obtain ⟨h0, hh, hm⟩ := h
    obtain ⟨h₁, h₂, hd, rfl, ⟨hp, hok⟩, hf⟩ := SepProp.holds_sepConj_iff.mp hh
    exact UserSpace.range_of_owns hok hn (bytesRO_phys bs a h₁ hp)

theorem rng_memRegion {a : BitVec 64} {n : Nat} {F : SepProp} {m : Memory}
    (h : m ⊨ UserSpace.within (memRegion a n) ∗ F) (hn : 0 < n) : UserSpace.Range a n := by
  have := sat_sep_mono h (AesGcmAllArm.memRegion_range a n)
  rw [sepConj_assoc, sat_pure_sep] at this
  exact this.1 hn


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


/-- `publicOk_of` that keeps `UserSpace.within` in the entry hypothesis. -/
theorem publicOk_ofW {α : Type} {name : String} {spec : V2.Cpu → Placement → Spec α} (off : Nat)
    (hexp : name ∈ opensslDebianAesGcmAllLib.exports)
    (hsym : lookup name opensslDebianAesGcmAllText.symbols = some off)
    (hmem : name ∈ opensslDebianAesGcmAllText.symbols.map Prod.fst)
    (h : ∀ (cpu : V2.Cpu) (pl : Placement) (ex : String → Option (State → State)), EnvOk pl ex →
      ∀ (x : α) (R : SepProp) (s0 : State), s0.pc = pl.base + BitVec.ofNat 64 off →
        s0.status = .Running →
        (s0.mem ⊨ UserSpace.within ((spec cpu pl).pre x s0 ∗ roData pl) ∗ R) →
        (s0.sp &&& 0b1111#64) = 0#64 → (P pl ex).CodeLoaded s0.mem →
        Reach cpu (P pl ex) s0 (Done pl (spec cpu pl) x R s0)) :
    publicOk name spec := by
  refine ⟨hexp, hmem, fun cpu pl ex hE => ?_⟩
  unfold V2.subroutine_ok
  intro x R s0 hpc hrun hpre hal
  unfold V2.reaches_outcome
  intro hCL
  obtain ⟨sf, hst, hr, hcc, hpost⟩ := h cpu pl ex hE x R s0 (by rw [hpc, fnAddr_of hsym]) hrun hpre
    (by simpa [State.spAligned] using hal) hCL
  exact ⟨sf, hst, Or.inl ⟨hr, hcc, Satisfies.of_eq hpost
    (by simp only [UserSpace.Spec.within, withData, sepConj_assoc])⟩⟩


end AesGcmAll128.B

end
end

section
section
set_option autoImplicit false
namespace AesGcmAllGcm128Frozen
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

end AesGcmAllGcm128Frozen

end
end

section
section
/-! The capabilities this proof assumes of the CPU, as an instance, so that the gate of every executed
instruction is discharged from `CpuHas`. -/

set_option autoImplicit false

namespace AesGcmDebianAll.V8Key

open Arm64 AesGcmAllFw

end AesGcmDebianAll.V8Key

end
end

section
section
/-! # AES key expansion: FIPS 197 `KEYEXPANSION` word by word, and OpenSSL's register steps -/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace AesGcmDebianAll.V8Key

open AesGcmDebian.Fips197

abbrev Word := List (BitVec 8)

/-- The temporary word of Algorithm 2 for index `i`. -/
def temp (nk i : Nat) (prev : Word) : Word :=
  if i % nk = 0 then xorBytes (subWord (rotWord prev)) (rcon (i / nk))
  else if 6 < nk ∧ i % nk = 4 then subWord prev
  else prev

def kstep (nk : Nat) (w : List Word) (k : Nat) : List Word :=
  w ++ [xorBytes (w.getD (nk + k - nk) []) (temp nk (nk + k) (w.getLastD []))]

def kw0 (key : List (BitVec 8)) : List Word :=
  (List.range (key.length / 4)).map fun i => (key.drop (4 * i)).take 4

def kfold (key : List (BitVec 8)) (n : Nat) : List Word :=
  (List.range n).foldl (kstep (key.length / 4)) (kw0 key)

theorem keyExpansion_eq (key : List (BitVec 8)) :
    keyExpansion key = kfold key (4 * (key.length / 4 + 6) + 4 - key.length / 4) := rfl

theorem kfold_succ (key : List (BitVec 8)) (n : Nat) :
    kfold key (n + 1) = kstep (key.length / 4) (kfold key n) n := by
  simp [kfold, List.range_succ, List.foldl_append]

theorem kw0_length (key : List (BitVec 8)) : (kw0 key).length = key.length / 4 := by simp [kw0]

theorem kfold_length (key : List (BitVec 8)) (n : Nat) :
    (kfold key n).length = key.length / 4 + n := by
  induction n with
  | zero => simp [kfold, kw0_length]
  | succ n ih => rw [kfold_succ]; simp [kstep, ih]; omega

/-- Word `i` of the expanded key (independent of how far the fold has run). -/
def W (key : List (BitVec 8)) (i : Nat) : Word := (kfold key i).getD i []

theorem kfold_getD (key : List (BitVec 8)) (i n : Nat) (hk : 0 < key.length / 4)
    (h : i < key.length / 4 + n) :
    (kfold key n).getD i [] = W key i := by
  have stab : ∀ n m, i < key.length / 4 + n → n ≤ m →
      (kfold key m).getD i [] = (kfold key n).getD i [] := by
    intro n m hn hm
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      rw [kfold_succ, kstep, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by rw [kfold_length]; omega), ← List.getD_eq_getElem?_getD, ih]
  unfold W
  by_cases hi : n ≤ i
  · exact (stab n i h hi).symm
  · exact stab i n (by omega) (by omega)

theorem W_init (key : List (BitVec 8)) (i : Nat) (h : i < key.length / 4) :
    W key i = (key.drop (4 * i)).take 4 := by
  rw [← kfold_getD key i 0 (by omega) (by omega)]
  simp [kfold, kw0, h]

theorem W_rec (key : List (BitVec 8)) (i : Nat) (hk : 0 < key.length / 4) (h : key.length / 4 ≤ i) :
    W key i = xorBytes (W key (i - key.length / 4)) (temp (key.length / 4) i (W key (i - 1))) := by
  obtain ⟨n, rfl⟩ : ∃ n, i = key.length / 4 + n := ⟨i - key.length / 4, by omega⟩
  rw [← kfold_getD key (key.length / 4 + n) (n + 1) hk (by omega), kfold_succ, kstep,
    List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [kfold_length]),
    kfold_length]
  simp only [Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  have h1 : key.length / 4 + n - key.length / 4 = n := by omega
  rw [h1, kfold_getD key n n hk (by omega)]
  congr 2
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, kfold_length,
    ← List.getD_eq_getElem?_getD, kfold_getD key _ n hk (by omega)]

theorem keyExpansion_eq_map (key : List (BitVec 8)) (hk : 0 < key.length / 4) :
    keyExpansion key = (List.range (4 * (key.length / 4 + 7 - 1) + 4)).map (W key) ∨
      4 * (key.length / 4 + 6) + 4 < key.length / 4 := by
  by_cases h : key.length / 4 ≤ 4 * (key.length / 4 + 6) + 4
  · left
    apply List.ext_getElem
    · rw [keyExpansion_eq, kfold_length]; simp; omega
    · intro i h1 h2
      rw [List.getElem_map, List.getElem_range, ← kfold_getD key i
        (4 * (key.length / 4 + 6) + 4 - key.length / 4) hk
        (by rw [keyExpansion_eq, kfold_length] at h1; omega)]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [← keyExpansion_eq]; exact h1)]
      rfl
  · right; omega

theorem W_length (key : List (BitVec 8)) (hk : KeyLenOk key.length) (i : Nat)
    (hi : i < 4 * (key.length / 4 + 6) + 4) : (W key i).length = 4 := by
  have hk0 : 4 ≤ key.length / 4 ∧ key.length % 4 = 0 := by
    rcases hk with h | h | h <;> omega
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    by_cases h : i < key.length / 4
    · rw [W_init key i h]; simp; omega
    · rw [W_rec key i (by omega) (by omega)]
      have a := ih (i - key.length / 4) (by omega) (by omega)
      have b := ih (i - 1) (by omega) (by omega)
      have t : (temp (key.length / 4) i (W key (i - 1))).length = 4 := by
        unfold temp
        split
        · simp [xorBytes, subWord, rotWord, rcon, b]
        · split
          · simp [subWord, b]
          · exact b
      simp [xorBytes, a, t]

theorem flatten_map_range_length (f : Nat → Word) (n : Nat) (h : ∀ i < n, (f i).length = 4) :
    ((List.range n).map f).flatten.length = 4 * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, List.length_append,
      ih (fun i hi => h i (by omega))]
    simp [h n (by omega)]; omega

theorem expandedKey_eq (key : List (BitVec 8)) (hk : KeyLenOk key.length) :
    expandedKey key = ((List.range (4 * (key.length / 4 + 6) + 4)).map (W key)).flatten := by
  have hk0 : 4 ≤ key.length / 4 := by rcases hk with h | h | h <;> omega
  unfold expandedKey
  rcases keyExpansion_eq_map key (by omega) with h | h
  · rw [h, show 4 * (key.length / 4 + 7 - 1) + 4 = 4 * (key.length / 4 + 6) + 4 by omega]
  · omega

theorem expandedKey_length (key : List (BitVec 8)) (hk : KeyLenOk key.length) :
    (expandedKey key).length = 16 * (key.length / 4 + 7) := by
  rw [expandedKey_eq key hk, flatten_map_range_length _ _ (fun i hi => W_length key hk i hi)]
  omega

/-! ## Register operations on byte lists -/

end AesGcmDebianAll.V8Key

end
end

section
section
/-! # The calls of `CRYPTO_gcm128_init`: the block function and the `Htable` initialisation

`call_blk` encrypts the zero block at `ctx + 80` in place with the block function of the
configuration; `call_ginit` runs the `Htable` initialisation of the configuration. Both take the
`UserSpace.Range`s of what they pass and `Bnd (roData pl)` (from `B_Within`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcm128.A

open AesGcmDebian hiding publicOk internalOk withData EnvOk gotDirect
open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw Sp80038D Fips197
open AesGcmAll128.B

/-- The name of the `Htable` initialisation of the GHASH implementation. -/
def initName (pm : Bool) : String :=
  if pm then "gcm_init_v8" else "gcm_init_4bit [libcrypto_lib_gcm128]"

/-- The number of `Htable` bytes the implementation writes. -/
def htLenI (pm : Bool) : Nat := if pm then 192 else 256

/-- The `Htable` the implementation writes. -/
def htabI (pm : Bool) (H : BitVec 128) : List (BitVec 8) := if pm then htable H else htable4 H

theorem htabI_length (pm : Bool) (H : BitVec 128) : (htabI pm H).length = htLenI pm := by
  cases pm <;> rfl

theorem fnI_encrypt_v8 (pl : Placement) :
    opensslDebianAesGcmAllLib.fnAddr pl "aes_v8_encrypt" = pl.base + BitVec.ofNat 64 0x2a0 :=
  fnAddr_of (by unfold opensslDebianAesGcmAllText; decide +kernel)
theorem fnI_encrypt_c (pl : Placement) :
    opensslDebianAesGcmAllLib.fnAddr pl "AES_encrypt" = pl.base + BitVec.ofNat 64 0x111c0 :=
  fnAddr_of (by unfold opensslDebianAesGcmAllText; decide +kernel)
theorem fnI_init_v8 (pl : Placement) :
    opensslDebianAesGcmAllLib.fnAddr pl "gcm_init_v8" = pl.base + BitVec.ofNat 64 13648 :=
  fnAddr_of (by unfold opensslDebianAesGcmAllText; decide +kernel)
theorem fnI_init_4 (pl : Placement) :
    opensslDebianAesGcmAllLib.fnAddr pl "gcm_init_4bit [libcrypto_lib_gcm128]" =
      pl.base + BitVec.ofNat 64 57856 :=
  fnAddr_of (by unfold opensslDebianAesGcmAllText; decide +kernel)

theorem encrypt_length_k (key p : List (BitVec 8)) (hk : KeyLenOk key.length) :
    (Fips197.encrypt key p).length = 16 := by
  have el := AesGcmDebianAll.V8Key.expandedKey_length key hk
  unfold Fips197.encrypt cipher xorBytes
  simp only [List.length_zipWith, List.length_take, List.length_drop, el]
  have : (shiftRows (subBytes (List.foldl
      (fun s j => List.zipWith (· ^^^ ·) (mixColumns (shiftRows (subBytes s)))
        (List.take 16 (List.drop (16 * (j + 1)) (expandedKey key))))
      (List.zipWith (· ^^^ ·) p (List.take 16 (List.drop (16 * 0) (expandedKey key))))
      (List.range (rounds key.length - 1))))).length = 16 := by simp [shiftRows]
  rw [this]
  unfold rounds
  unfold KeyLenOk at hk
  omega

theorem keyLenOk_of (impl : AesImpl) {key ks : List (BitVec 8)} (h : KeyOk impl key ks) :
    KeyLenOk key.length := by
  cases impl
  · exact h.1
  · exact h.1

section
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)} {sb : State}
  {tgt : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
  {v : BitVec 5 → BitVec 128} {Q : State → Prop} {c : BitVec 64} {F : SepProp}

/-- `block(ctx + 80, ctx + 80, key)`: encrypts the zero block at `ctx + 80` in place with the
block function of `impl`; the stack below `sp` (80 bytes, for `AES_encrypt`) is lent. -/
theorem call_blk (hE : EnvOk pl ex) {impl : AesImpl} {key ks : List (BitVec 8)} {roK : Bool}
    {kp : BitVec 64}
    (hcpu : BaseCpu cpu ∧ (impl = .v8 → cpu.has V2.Hwcap.AES = true)) (hks : KeyOk impl key ks)
    (htgt : tgt = opensslDebianAesGcmAllLib.fnAddr pl (blockFn impl))
    (h0 : r 0#5 = c + 80#64) (h1 : r 1#5 = c + 80#64) (h2 : r 2#5 = kp)
    (hrun : sb.status = .Running) (hal : sp &&& 0b1111#64 = 0#64) (hCL : (P pl ex).CodeLoaded m)
    (hrh : UserSpace.Range (c + 80#64) 16)
    (hrk : 0 < ks.length → UserSpace.Range kp ks.length)
    {a : BitVec 64} (ha : a + BitVec.ofNat 64 4096 = sp)
    (hrs : UserSpace.Range a 4096) (hro : Bnd (roData pl))
    (hm : m ⊨ ((c + 80#64) ↦ₛ List.replicate 16 0#8) ∗ bytesIn roK kp ks ∗
      memRegion a 4096 ∗ roData pl ∗ F)
    (hc : ∀ sf : State, Ret (P pl ex) r sp v sf →
      (sf.mem ⊨ ((c + 80#64) ↦ₛ Fips197.encrypt key (List.replicate 16 0#8)) ∗ bytesIn roK kp ks ∗
        memRegion a 4096 ∗ roData pl ∗ F) → Reach cpu (P pl ex) sf Q) :
    Reach cpu (P pl ex) (mkS sb tgt r sp ps m v) Q := by
  have e0 : (mkS sb tgt r sp ps m v).readReg64 .x0 = c + 80#64 := h0
  have e1 : (mkS sb tgt r sp ps m v).readReg64 .x1 = c + 80#64 := h1
  have e2 : (mkS sb tgt r sp ps m v).readReg64 .x2 = kp := h2
  have hz : (List.replicate 16 (0#8)).length = 16 := by simp
  have hpc : ∀ sf : State, V2.Steps V2.isa cpu (P pl ex) (mkS sb tgt r sp ps m v) sf →
      (P pl ex).CodeLoaded sf.mem := fun sf h => AesGcmAllGcm128Frozen.steps_cl h _ hCL
  cases impl with
  | v8 =>
    have hrq : ReqAes cpu := ⟨hcpu.1, hcpu.2 rfl⟩
    refine call_internal (cpu := cpu) (none, roK, key, ks, List.replicate 16 0#8,
      List.replicate 16 0#8) publicOk_aes_v8_encrypt.2 hE
      (off := 0x2a0) (by unfold opensslDebianAesGcmAllText; decide +kernel) (fun _ _ _ => rfl)
      (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (htgt.trans (fnI_encrypt_v8 pl))
      (memRegion a 4096 ∗ F) hrun hal hCL hpc ?_ ?_
    · simp only [onCpu, withPure, AesGcmDebian.encryptSpec, ioPre, e0, e1, e2, sepConj_assoc]
      refine within_pre ?_ ?_
      · refine Bnd_sep (Bnd_pure _) (Bnd_sep (Bnd_pure _) (Bnd_sep (Bnd_pure _)
          (Bnd_sep (Bnd_bytes' _ _ fun _ => ?_) (Bnd_sep (Bnd_bytesIn' _ _ _ fun hn => hrk hn) hro))))
        · rw [hz]; exact hrh
      · rw [sepConj_assoc, sat_pure_sep]
        refine ⟨hrq, ?_⟩
        rw [sepConj_assoc, sat_pure_sep]
        refine ⟨⟨hks, hz, hz⟩, ?_⟩
        rw [sepConj_assoc, sat_pure_sep]
        refine ⟨trivial, ?_⟩
        exact Satisfies.of_eq hm (by ac_rfl)
    · intro sf hret hpost
      refine hc sf hret ?_
      simp only [onCpu, withPure, AesGcmDebian.encryptSpec, ioPost, e0, e1, e2,
        sepConj_assoc] at hpost
      exact Satisfies.of_eq hpost (by ac_rfl)
  | c =>
    have hsp80 : a + BitVec.ofNat 64 4016 = sp - 80#64 := by rw [← ha]; bv_omega
    have hm' : m ⊨ ((c + 80#64) ↦ₛ List.replicate 16 0#8) ∗ bytesIn roK kp ks ∗
        memRegion a 4016 ∗ memRegion (sp - 80#64) 80 ∗ roData pl ∗ F := by
      have := sat_sep_mono (Satisfies.of_eq hm (Q := memRegion a 4096 ∗
        (((c + 80#64) ↦ₛ List.replicate 16 0#8) ∗ bytesIn roK kp ks ∗ roData pl ∗ F))
        (by ac_rfl)) (memRegion_split a 4016 80 (by omega))
      rw [hsp80] at this
      exact Satisfies.of_eq this (by ac_rfl)
    have hr80 : UserSpace.Range (sp - 80#64) 80 := by
      have := Range_add_ofNat hrs (o := 4016) (k := 80) (by omega)
      rwa [hsp80] at this
    refine call_internal (cpu := cpu) (none, roK, key, ks, List.replicate 16 0#8,
      List.replicate 16 0#8) publicOk_AES_encrypt.2 hE
      (off := 0x111c0) (by unfold opensslDebianAesGcmAllText; decide +kernel) (fun _ _ _ => rfl)
      (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (htgt.trans (fnI_encrypt_c pl))
      (memRegion a 4016 ∗ F) hrun hal hCL hpc ?_ ?_
    · simp only [encryptCSpec, ioPre, e0, e1, e2, stackFrame, mkS_sp,
        show (BitVec.ofNat 64 80 : BitVec 64) = 80#64 from rfl, sepConj_assoc]
      refine within_pre ?_ ?_
      · refine Bnd_sep (Bnd_pure _) (Bnd_sep (Bnd_pure _) (Bnd_sep (Bnd_bytes' _ _ fun _ => ?_)
          (Bnd_sep (Bnd_bytesIn' _ _ _ fun hn => hrk hn) (Bnd_sep (Bnd_memRegion _ _ hr80) hro))))
        rw [hz]; exact hrh
      · rw [sepConj_assoc, sat_pure_sep]
        refine ⟨⟨hks, hz, hz⟩, ?_⟩
        rw [sepConj_assoc, sat_pure_sep]
        refine ⟨trivial, ?_⟩
        exact Satisfies.of_eq hm' (by ac_rfl)
    · intro sf hret hpost
      refine hc sf hret ?_
      simp only [encryptCSpec, ioPost, e0, e1, e2, stackFrame, mkS_sp,
        show (BitVec.ofNat 64 80 : BitVec 64) = 80#64 from rfl, sepConj_assoc] at hpost
      have := sat_sep_mono (Satisfies.of_eq hpost (Q := (memRegion a 4016 ∗ memRegion (sp - 80#64) 80) ∗
        (((c + 80#64) ↦ₛ Fips197.encrypt key (List.replicate 16 0#8)) ∗ bytesIn roK kp ks ∗
          roData pl ∗ F)) (by ac_rfl))
        (memRegion_merge a (sp - 80#64) 4016 80 hsp80.symm (by omega) (by omega))
      exact Satisfies.of_eq this (by ac_rfl)

theorem hNative_length (H : BitVec 128) : (hNative H).length = 16 := by
  simp [hNative, leBytes_length]

/-- `ginit(ctx + 96, ctx + 80)`: the `Htable` initialisation of the implementation `pm` (the tail
call of `CRYPTO_gcm128_init`); the 4144 stack bytes at `a` (ending at `sp`) are lent
(`gcm_init_4bit` uses the top 32). -/
theorem call_ginit (hE : EnvOk pl ex) {pm : Bool} (hcpu : pm = true → ReqPmull cpu)
    {H : BitVec 128}
    (htgt : tgt = opensslDebianAesGcmAllLib.fnAddr pl (initName pm))
    (h0 : r 0#5 = c + 96#64) (h1 : r 1#5 = c + 80#64)
    (hrun : sb.status = .Running) (hal : sp &&& 0b1111#64 = 0#64) (hCL : (P pl ex).CodeLoaded m)
    (hr96 : UserSpace.Range (c + 96#64) (htLenI pm)) (hr80 : UserSpace.Range (c + 80#64) 16)
    {a : BitVec 64} (ha : a + BitVec.ofNat 64 4144 = sp)
    (hrs : UserSpace.Range a 4144) (hro : Bnd (roData pl))
    (hm : m ⊨ ((c + 96#64) ↦ₛ List.replicate (htLenI pm) 0#8) ∗ ((c + 80#64) ↦ₛ hNative H) ∗
      memRegion a 4144 ∗ roData pl ∗ F)
    (hc : ∀ sf : State, Ret (P pl ex) r sp v sf →
      (sf.mem ⊨ ((c + 96#64) ↦ₛ htabI pm H) ∗ ((c + 80#64) ↦ₛ hNative H) ∗
        memRegion a 4144 ∗ roData pl ∗ F) → Reach cpu (P pl ex) sf Q) :
    Reach cpu (P pl ex) (mkS sb tgt r sp ps m v) Q := by
  have e0 : (mkS sb tgt r sp ps m v).readReg64 .x0 = c + 96#64 := h0
  have e1 : (mkS sb tgt r sp ps m v).readReg64 .x1 = c + 80#64 := h1
  have hn : (hNative H).length = 16 := hNative_length H
  have hpc : ∀ sf : State, V2.Steps V2.isa cpu (P pl ex) (mkS sb tgt r sp ps m v) sf →
      (P pl ex).CodeLoaded sf.mem := fun sf h => AesGcmAllGcm128Frozen.steps_cl h _ hCL
  cases pm with
  | true =>
    have hrq := hcpu rfl
    refine call_internal (cpu := cpu) (false, H, List.replicate 192 0#8) publicOk_gcm_init_v8.2 hE
      (off := 13648) (by unfold opensslDebianAesGcmAllText; decide +kernel) (fun _ _ _ => rfl)
      (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (htgt.trans (fnI_init_v8 pl))
      (memRegion a 4144 ∗ F) hrun hal hCL hpc ?_ ?_
    · simp only [onCpu, withPure, AesGcmDebian.initV8Spec, e0, e1, bytesIn, Bool.false_eq_true,
        if_false, sepConj_assoc]
      refine within_pre ?_ ?_
      · refine Bnd_sep (Bnd_pure _) (Bnd_sep (Bnd_pure _) (Bnd_sep (Bnd_bytes' _ _ fun _ => ?_)
          (Bnd_sep (Bnd_bytes' _ _ fun _ => ?_) hro)))
        · rw [List.length_replicate]; exact hr96
        · rw [hn]; exact hr80
      · rw [sepConj_assoc, sat_pure_sep]
        refine ⟨hrq, ?_⟩
        rw [sepConj_assoc, sat_pure_sep]
        refine ⟨by simp, ?_⟩
        exact Satisfies.of_eq hm (by ac_rfl)
    · intro sf hret hpost
      refine hc sf hret ?_
      simp only [onCpu, withPure, AesGcmDebian.initV8Spec, e0, e1, bytesIn, Bool.false_eq_true,
        if_false, sepConj_assoc] at hpost
      exact Satisfies.of_eq hpost (by simp only [htabI, if_true, sepConj_assoc] <;> try ac_rfl)
  | false =>
    have hsp32 : a + BitVec.ofNat 64 4112 = sp - 32#64 := by rw [← ha]; bv_omega
    have hm' : m ⊨ ((c + 96#64) ↦ₛ List.replicate (htLenI false) 0#8) ∗ ((c + 80#64) ↦ₛ hNative H) ∗
        memRegion a 4112 ∗ memRegion (sp - 32#64) 32 ∗ roData pl ∗ F := by
      have := sat_sep_mono (Satisfies.of_eq hm (Q := memRegion a 4144 ∗
        (((c + 96#64) ↦ₛ List.replicate (htLenI false) 0#8) ∗ ((c + 80#64) ↦ₛ hNative H) ∗
          roData pl ∗ F)) (by ac_rfl)) (memRegion_split a 4112 32 (by omega))
      rw [hsp32] at this
      exact Satisfies.of_eq this (by ac_rfl)
    have hr32 : UserSpace.Range (sp - 32#64) 32 := by
      have := Range_add_ofNat hrs (o := 4112) (k := 32) (by omega)
      rwa [hsp32] at this
    refine call_internal (cpu := cpu) (false, H, List.replicate 256 0#8) internalOk_gcm_init_4bit hE
      (off := 57856) (by unfold opensslDebianAesGcmAllText; decide +kernel) (fun _ _ _ => rfl)
      (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (htgt.trans (fnI_init_4 pl))
      (memRegion a 4112 ∗ F) hrun hal hCL hpc ?_ ?_
    · simp only [init4Spec, e0, e1, stackFrame, mkS_sp, bytesIn, Bool.false_eq_true, if_false,
        sepConj_assoc]
      refine within_pre ?_ ?_
      · refine Bnd_sep (Bnd_pure _) (Bnd_sep (Bnd_bytes' _ _ fun _ => ?_)
          (Bnd_sep (Bnd_bytes' _ _ fun _ => ?_) (Bnd_sep (Bnd_memRegion _ _ hr32) hro)))
        · rw [List.length_replicate]; exact hr96
        · rw [hn]; exact hr80
      · rw [sepConj_assoc, sat_pure_sep]
        refine ⟨by simp, ?_⟩
        exact Satisfies.of_eq hm' (by ac_rfl)
    · intro sf hret hpost
      refine hc sf hret ?_
      simp only [init4Spec, e0, e1, stackFrame, mkS_sp, bytesIn, Bool.false_eq_true, if_false,
        sepConj_assoc] at hpost
      have := sat_sep_mono (Satisfies.of_eq hpost (Q := (memRegion a 4112 ∗ memRegion (sp - 32#64) 32) ∗
        (((c + 96#64) ↦ₛ htable4 H) ∗ ((c + 80#64) ↦ₛ hNative H) ∗ roData pl ∗ F))
        (by ac_rfl)) (memRegion_merge a (sp - 32#64) 4112 32 hsp32.symm (by omega) (by omega))
      exact Satisfies.of_eq this (by simp only [htabI, Bool.false_eq_true, if_false] <;> ac_rfl)

end


def gmultNameI (pm : Bool) : String :=
  if pm then "gcm_gmult_v8" else "gcm_gmult_4bit [libcrypto_lib_gcm128]"
def ghashNameI (pm : Bool) : String :=
  if pm then "gcm_ghash_v8" else "gcm_ghash_4bit [libcrypto_lib_gcm128]"

theorem fnI_gmult_v8 (pl : Placement) :
    opensslDebianAesGcmAllLib.fnAddr pl "gcm_gmult_v8" = pl.base + BitVec.ofNat 64 14256 :=
  fnAddr_of (by unfold opensslDebianAesGcmAllText; decide +kernel)
theorem fnI_ghash_v8 (pl : Placement) :
    opensslDebianAesGcmAllLib.fnAddr pl "gcm_ghash_v8" = pl.base + BitVec.ofNat 64 14368 :=
  fnAddr_of (by unfold opensslDebianAesGcmAllText; decide +kernel)
theorem fnI_gmult_4 (pl : Placement) :
    opensslDebianAesGcmAllLib.fnAddr pl "gcm_gmult_4bit [libcrypto_lib_gcm128]" =
      pl.base + BitVec.ofNat 64 58176 :=
  fnAddr_of (by unfold opensslDebianAesGcmAllText; decide +kernel)
theorem fnI_ghash_4 (pl : Placement) :
    opensslDebianAesGcmAllLib.fnAddr pl "gcm_ghash_4bit [libcrypto_lib_gcm128]" =
      pl.base + BitVec.ofNat 64 58432 :=
  fnAddr_of (by unfold opensslDebianAesGcmAllText; decide +kernel)

/-- Split the zeroed 256-byte `Htable` at the length the implementation writes. -/
theorem ht_split (pm : Bool) (c : BitVec 64) :
    ((c + 96#64) ↦ₛ List.replicate 256 0#8) =
      ((c + 96#64) ↦ₛ List.replicate (htLenI pm) 0#8) ∗
      ((c + 96#64 + BitVec.ofNat 64 (htLenI pm)) ↦ₛ List.replicate (256 - htLenI pm) 0#8) := by
  have e : List.replicate 256 (0#8) = List.replicate (htLenI pm) 0#8 ++
      List.replicate (256 - htLenI pm) 0#8 := by
    rw [List.replicate_append_replicate]; congr 1; cases pm <;> decide
  rw [e, pointsToBytes_append, List.length_replicate]

/-- The context bytes at the end of `CRYPTO_gcm128_init`. -/
def cbInit (pm : Bool) (H : BitVec 128) (p352 p360 p368 p384 p392 : BitVec 64) : List (BitVec 8) :=
  List.replicate 80 0#8 ++ (hNative H ++ (htabI pm H ++
      (List.replicate (256 - htLenI pm) 0#8 ++ (unpack64 p352 ++ (unpack64 p360 ++
      (unpack64 p368 ++ (unpack64 0#64 ++ (unpack64 p384 ++ (unpack64 p392 ++
      List.replicate 48 0#8))))))))) 

theorem ctx_final (pm : Bool) (c : BitVec 64) (H : BitVec 128) (p352 p360 p368 p384 p392 : BitVec 64) :
    (c ↦ₛ cbInit pm H p352 p360 p368 p384 p392) =
    (c ↦ₛ List.replicate 80 0#8) ∗ (((c + 80#64) ↦ₛ hNative H) ∗
      (((c + 96#64) ↦ₛ htabI pm H) ∗
      (((c + 96#64 + BitVec.ofNat 64 (htLenI pm)) ↦ₛ List.replicate (256 - htLenI pm) 0#8) ∗
      (((c + 352#64) ↦₆₄ p352) ∗ (((c + 360#64) ↦₆₄ p360) ∗ (((c + 368#64) ↦₆₄ p368) ∗
      (((c + 376#64) ↦₆₄ 0#64) ∗ (((c + 384#64) ↦₆₄ p384) ∗ (((c + 392#64) ↦₆₄ p392) ∗
      ((c + 400#64) ↦ₛ List.replicate 48 0#8)))))))))) := by
  unfold cbInit
  have lN := hNative_length H
  have lH := htabI_length pm H
  have e0 : ∀ a : BitVec 64, (a ↦ₛ ([] : List (BitVec 8))) = emp := fun _ => rfl
  cases pm <;>
  · simp only [htLenI, if_true, if_false, Bool.false_eq_true] at lH ⊢
    simp only [pointsToBytes_append, pointsTo64_eq_bytes, List.length_replicate, unpack64_length,
      lN, lH, BitVec.add_assoc, BitVec.reduceOfNat, BitVec.reduceAdd, Nat.reduceSub,
      List.replicate_zero, e0, emp_sepConj, List.length_nil, BitVec.reduceOfNat, BitVec.add_zero, Nat.cast_zero, BitVec.ofNat_eq_ofNat]


theorem cbInit_length (pm : Bool) (H : BitVec 128) (p352 p360 p368 p384 p392 : BitVec 64) :
    (cbInit pm H p352 p360 p368 p384 p392).length = 448 := by
  have lN := hNative_length H
  have lH := htabI_length pm H
  cases pm <;> simp [cbInit, lN, lH, htLenI, unpack64_length] at lH ⊢

theorem init_rep (pl : Placement) (pm : Bool) (impl : AesImpl) (c kp p352 p384 : BitVec 64)
    (key : List (BitVec 8)) (hb : p384 = opensslDebianAesGcmAllLib.fnAddr pl (blockFn impl)) :
    gcmRepAll ⟨impl, pm⟩ pl c kp
      (cbInit pm (hashKey key) p352 (opensslDebianAesGcmAllLib.fnAddr pl (ghashNameI pm))
        (opensslDebianAesGcmAllLib.fnAddr pl (gmultNameI pm)) p384 kp) (GcmAbs.keyed key) := by
  have lN := hNative_length (hashKey key)
  have lH := htabI_length pm (hashKey key)
  have hsl : ∀ (A B C : List (BitVec 8)) (off n : Nat), A.length = off → B.length = n →
      ((A ++ (B ++ C)).drop off).take n = B := by
    intro A B C off n h1 h2
    rw [List.drop_left' h1, List.take_left' h2]
  have u8 : ∀ (A C : List (BitVec 8)) (w : BitVec 64) (off : Nat), A.length = off →
      uAt 8 (A ++ (unpack64 w ++ C)) off = w.toNat := by
    intro A C w off h
    rw [← AesGcm128.A.uAt_take_drop 8 _ off 8 (Nat.le_refl _), hsl A _ C off 8 h (unpack64_length _),
      AesGcm128.A.uAt8_unpack]
  have e360 : ∀ p360 p368 : BitVec 64, cbInit pm (hashKey key) p352 p360 p368 p384 kp =
      (List.replicate 80 0#8 ++ hNative (hashKey key) ++ htabI pm (hashKey key) ++
        List.replicate (256 - htLenI pm) 0#8 ++ unpack64 p352) ++
      (unpack64 p360 ++ (unpack64 p368 ++ (unpack64 0#64 ++ (unpack64 p384 ++ (unpack64 kp ++
        List.replicate 48 0#8))))) := by
    intro p360 p368; unfold cbInit; simp only [List.append_assoc]
  have e368 : ∀ p360 p368 : BitVec 64, cbInit pm (hashKey key) p352 p360 p368 p384 kp =
      (List.replicate 80 0#8 ++ hNative (hashKey key) ++ htabI pm (hashKey key) ++
        List.replicate (256 - htLenI pm) 0#8 ++ unpack64 p352 ++ unpack64 p360) ++
      (unpack64 p368 ++ (unpack64 0#64 ++ (unpack64 p384 ++ (unpack64 kp ++
        List.replicate 48 0#8)))) := by
    intro p360 p368; unfold cbInit; simp only [List.append_assoc]
  have e384 : ∀ p360 p368 : BitVec 64, cbInit pm (hashKey key) p352 p360 p368 p384 kp =
      (List.replicate 80 0#8 ++ hNative (hashKey key) ++ htabI pm (hashKey key) ++
        List.replicate (256 - htLenI pm) 0#8 ++ unpack64 p352 ++ unpack64 p360 ++ unpack64 p368 ++
        unpack64 0#64) ++
      (unpack64 p384 ++ (unpack64 kp ++ List.replicate 48 0#8)) := by
    intro p360 p368; unfold cbInit; simp only [List.append_assoc]
  have e392 : ∀ p360 p368 : BitVec 64, cbInit pm (hashKey key) p352 p360 p368 p384 kp =
      (List.replicate 80 0#8 ++ hNative (hashKey key) ++ htabI pm (hashKey key) ++
        List.replicate (256 - htLenI pm) 0#8 ++ unpack64 p352 ++ unpack64 p360 ++ unpack64 p368 ++
        unpack64 0#64 ++ unpack64 p384) ++
      (unpack64 kp ++ List.replicate 48 0#8) := by
    intro p360 p368; unfold cbInit; simp only [List.append_assoc]
  have eh : cbInit pm (hashKey key) p352 (opensslDebianAesGcmAllLib.fnAddr pl (ghashNameI pm))
      (opensslDebianAesGcmAllLib.fnAddr pl (gmultNameI pm)) p384 kp =
      (List.replicate 80 0#8 ++ hNative (hashKey key)) ++ (htabI pm (hashKey key) ++
        (List.replicate (256 - htLenI pm) 0#8 ++ unpack64 p352 ++ unpack64
          (opensslDebianAesGcmAllLib.fnAddr pl (ghashNameI pm)) ++ unpack64
          (opensslDebianAesGcmAllLib.fnAddr pl (gmultNameI pm)) ++ unpack64 0#64 ++
          unpack64 p384 ++ unpack64 kp ++ List.replicate 48 0#8)) := by
    unfold cbInit; simp only [List.append_assoc]
  unfold gcmRepAll
  refine ⟨?_, ?_, ?_, rfl⟩
  · cases pm
    · refine ⟨?_, ?_, ?_⟩
      · rw [eh]; exact hsl _ _ _ 96 256 (by simp [lN]) lH
      · rw [e360]; exact u8 _ _ _ 360 (by simp [lN, lH, htLenI])
      · rw [e368]; exact u8 _ _ _ 368 (by simp [lN, lH, htLenI])
    · refine ⟨?_, ?_, ?_⟩
      · rw [eh]; exact hsl _ _ _ 96 192 (by simp [lN]) lH
      · rw [e360]; exact u8 _ _ _ 360 (by simp [lN, lH, htLenI])
      · rw [e368]; exact u8 _ _ _ 368 (by simp [lN, lH, htLenI])
  · rw [e384, hb]; exact u8 _ _ _ 384 (by cases pm <;> simp [lN, lH, htLenI] at lH ⊢)
  · rw [e392]; exact u8 _ _ _ 392 (by cases pm <;> simp [lN, lH, htLenI] at lH ⊢)

end AesGcm128.A

end
end

section
section
/-! # `CRYPTO_gcm128_init` for every configuration -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace AesGcm128.A

open AesGcmDebian hiding publicOk internalOk withData EnvOk gotDirect
open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebianAll Sp80038D Fips197
open AesGcmAll128.B
variable {cpu : Arm64.V2.Cpu}

/-- The `UserSpace.Range`s of what `CRYPTO_gcm128_init` owns, from the `within` of its precondition. -/
theorem init_rng {X : SepProp} {m : Memory} {c kp : BitVec 64} {cb ks : List (BitVec 8)}
    {roK : Bool} {pl : Placement} {cap : BitVec 32} {a : BitVec 64} {R : SepProp}
    (h : m ⊨ UserSpace.within (X ∗ (c ↦ₛ cb) ∗ bytesIn roK kp ks ∗ capRes pl cap ∗
      memRegion a 4144 ∗ roData pl) ∗ R) :
    (0 < cb.length → UserSpace.Range c cb.length) ∧ (0 < ks.length → UserSpace.Range kp ks.length) ∧
      UserSpace.Range a 4144 ∧ Bnd (roData pl) := by
  have h1 := within_split' h
  have h2 := within_split' (Satisfies.of_eq h1 (Q := UserSpace.within ((c ↦ₛ cb) ∗
    (bytesIn roK kp ks ∗ capRes pl cap ∗ memRegion a 4144 ∗ roData pl)) ∗
    (UserSpace.within X ∗ R)) (by ac_rfl))
  have h3 := within_split' (Satisfies.of_eq h2 (Q := UserSpace.within (bytesIn roK kp ks ∗
    (capRes pl cap ∗ memRegion a 4144 ∗ roData pl)) ∗
    (UserSpace.within (c ↦ₛ cb) ∗ UserSpace.within X ∗ R)) (by ac_rfl))
  have h4 := within_split' (Satisfies.of_eq h3 (Q := UserSpace.within (capRes pl cap ∗
    (memRegion a 4144 ∗ roData pl)) ∗
    (UserSpace.within (bytesIn roK kp ks) ∗ UserSpace.within (c ↦ₛ cb) ∗ UserSpace.within X ∗ R))
    (by ac_rfl))
  have h5 := within_split' (Satisfies.of_eq h4 (Q := UserSpace.within (memRegion a 4144 ∗
    roData pl) ∗ (UserSpace.within (capRes pl cap) ∗ UserSpace.within (bytesIn roK kp ks) ∗
      UserSpace.within (c ↦ₛ cb) ∗ UserSpace.within X ∗ R)) (by ac_rfl))
  refine ⟨fun hn => rng_bytes (Satisfies.of_eq h2 (Q := UserSpace.within (c ↦ₛ cb) ∗
      (UserSpace.within (bytesIn roK kp ks ∗ capRes pl cap ∗ memRegion a 4144 ∗ roData pl) ∗
        UserSpace.within X ∗ R)) (by ac_rfl)) hn, fun hn => ?_, ?_, ?_⟩
  · exact rng_bytesIn (Satisfies.of_eq h3 (Q := UserSpace.within (bytesIn roK kp ks) ∗
      (UserSpace.within (capRes pl cap ∗ memRegion a 4144 ∗ roData pl) ∗
        UserSpace.within (c ↦ₛ cb) ∗ UserSpace.within X ∗ R)) (by ac_rfl)) hn
  · exact rng_memRegion (Satisfies.of_eq h5 (Q := UserSpace.within (memRegion a 4144) ∗
      (UserSpace.within (roData pl) ∗ UserSpace.within (capRes pl cap) ∗
        UserSpace.within (bytesIn roK kp ks) ∗ UserSpace.within (c ↦ₛ cb) ∗ UserSpace.within X ∗ R))
      (by ac_rfl)) (by omega)
  · exact bnd_roData (Satisfies.of_eq h5 (Q := UserSpace.within (roData pl) ∗
      (UserSpace.within (memRegion a 4144) ∗ UserSpace.within (capRes pl cap) ∗
        UserSpace.within (bytesIn roK kp ks) ∗ UserSpace.within (c ↦ₛ cb) ∗ UserSpace.within X ∗ R))
      (by ac_rfl))

theorem init_ok : publicOk "CRYPTO_gcm128_init" (AesGcmDebianAll.gcmInitSpec 4144 gcmRepAll) := by
  have hsym : lookup "CRYPTO_gcm128_init" opensslDebianAesGcmAllText.symbols = some 58912 := by
    decide +kernel
  have sinit : lookup "gcm_init_v8" opensslDebianAesGcmAllText.symbols = some 13648 := by
    decide +kernel
  have sgm : lookup "gcm_gmult_v8" opensslDebianAesGcmAllText.symbols = some 14256 := by
    decide +kernel
  have sgh : lookup "gcm_ghash_v8" opensslDebianAesGcmAllText.symbols = some 14368 := by
    decide +kernel
  refine publicOk_ofW 58912 (by unfold opensslDebianAesGcmAllLib; decide +kernel) hsym
    (mem_of_lookup hsym) ?_
  intro cpu pl ex hE x R s0 hpc hrun hpre0 hal hCL
  obtain ⟨roK, cb, key, ks, cap, impl⟩ := x
  have e0 : s0.readReg64 .x0 = s0.regs.regs 0#5 := rfl
  have e1 : s0.readReg64 .x1 = s0.regs.regs 1#5 := rfl
  have e2 : s0.readReg64 .x2 = s0.regs.regs 2#5 := rfl
  simp only [AesGcmDebianAll.gcmInitSpec, e0, e1, e2, stackFrame, sepConj_assoc] at hpre0
  obtain ⟨hrc, hrk, hrs, hro⟩ := init_rng hpre0
  have hpre := unwithin hpre0
  clear hpre0
  simp only [sepConj_assoc] at hpre
  rw [sat_pure_sep] at hpre
  obtain ⟨⟨hcb, hks, hcs, hcfg, haes⟩, hpre⟩ := hpre
  have hP := placeable hE
  refine reach_entry hpc ?_
  generalize hr : s0.regs.regs = r at *
  generalize hsp : s0.sp = sp at *
  generalize hvr : s0.vregs.regs = v0 at *
  generalize s0.pstate = ps0
  obtain ⟨T, hT⟩ : ∃ T : BitVec 64, T = sp - 48#64 := ⟨_, rfl⟩
  have hTal : T &&& 0b1111#64 = 0#64 := by rw [hT]; exact al16_sub _ 48 (by decide) (by decide) hal
  generalize hc : r 0#5 = c at *
  generalize hkp : r 1#5 = kp at *
  -- the frame
  have hm0 : s0.mem ⊨ memRegion (sp - 4144#64) 4144 ∗ ((c ↦ₛ cb) ∗ bytesIn roK kp ks ∗
      capRes pl cap ∗ roData pl ∗ R) :=
    Satisfies.of_eq hpre (by ac_rfl)
  have eT : sp - 4144#64 + BitVec.ofNat 64 4096 = T := by rw [hT]; bv_omega
  have hm1 := sat_sep_mono hm0 (memRegion_split (sp - 4144#64) 4096 48 (by omega))
  rw [eT, sepConj_assoc] at hm1
  generalize hF0 : memRegion (sp - 4144#64) 4096 ∗ (c ↦ₛ cb) ∗ bytesIn roK kp ks ∗
      capRes pl cap ∗ roData pl ∗ R = F0
  have hm2 : s0.mem ⊨ memRegion T 48 ∗ F0 := Satisfies.of_eq hm1 (by rw [← hF0]; ac_rfl)
  obtain ⟨a, b, h1⟩ := carve_pair hm2 32 0 rfl (by omega)
  rw [memRegion_zero, emp_sepConj] at h1
  obtain ⟨c', d, h2⟩ := carve_pair (a := T) (n := 32)
    (F := ((T + BitVec.ofNat 64 32) ↦₆₄ a) ∗ ((T + BitVec.ofNat 64 (32 + 8)) ↦₆₄ b) ∗ F0)
    (Satisfies.of_eq h1 (by ac_rfl)) 16 0 rfl (by omega)
  rw [memRegion_zero, emp_sepConj] at h2
  obtain ⟨e, f, h3⟩ := carve_pair (a := T) (n := 16)
    (F := ((T + BitVec.ofNat 64 16) ↦₆₄ c') ∗ ((T + BitVec.ofNat 64 (16 + 8)) ↦₆₄ d) ∗
      ((T + BitVec.ofNat 64 32) ↦₆₄ a) ∗ ((T + BitVec.ofNat 64 (32 + 8)) ↦₆₄ b) ∗ F0)
    (Satisfies.of_eq h2 (by ac_rfl)) 0 0 rfl (by omega)
  rw [memRegion_zero, emp_sepConj, memRegion_zero, emp_sepConj] at h3
  simp only [show T + BitVec.ofNat 64 0 = T from BitVec.add_zero T, Nat.zero_add,
    Nat.reduceAdd, BitVec.reduceOfNat] at h3
  -- paciasp
  refine Reach.mk hrun (fni hP hCL nr_init1 0 58912 _ (.hint 0x19#7) rfl (by decide) rfl) ?_
  rw [ex_hint, pc4]
  -- stp x29, x30, [sp, #-48]!
  have s1 := stp_pair (a := T) (b := T + 8#64) (u := e) (w := f)
    (F := ((T + 16#64) ↦₆₄ c') ∗ ((T + 24#64) ↦₆₄ d) ∗ ((T + 32#64) ↦₆₄ a) ∗
      ((T + 40#64) ↦₆₄ b) ∗ F0) (Satisfies.of_eq h3 (by ac_rfl)) rfl (r 29#5) (r 30#5)
  have eP : sp + 0xffffffffffffffd0#64 = T := by rw [hT]; bv_omega
  refine Reach.mkC hrun hCL (fni hP hCL nr_init1 1 _ _
    (.stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp 0xffffffffffffffd0#64)) rfl (by decide) rfl) ?_
  rw [ex_stp64_pre_sp _ _ (by decide) (by decide) _ hal (by rw [eP]; exact s1.1)
    (by rw [eP]; exact s1.2.1), eP, pc4]
  intro hCL1; simp only [mkS_mem] at hCL1
  have h4 := s1.2.2
  generalize (s0.mem.write64 T (r 29#5)).write64 (T + 8#64) (r 30#5) = m1 at h4 hCL1 ⊢
  refine Reach.mk hrun (fni hP hCL1 nr_init1 2 _ _
    (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0x000#12 false) rfl (by decide) rfl) ?_
  rw [ex_add_gpr_sp _ (by decide), pc4]
  -- stp x19, x20, [sp, #16]
  have s2 := stp_pair (a := T + 16#64) (b := T + 24#64) (u := c') (w := d)
    (F := (T ↦₆₄ r 29#5) ∗ ((T + 8#64) ↦₆₄ r 30#5) ∗ ((T + 32#64) ↦₆₄ a) ∗
      ((T + 40#64) ↦₆₄ b) ∗ F0) (Satisfies.of_eq h4 (by ac_rfl))
    (by rw [BitVec.add_assoc]; rfl) (r 19#5) (r 20#5)
  refine Reach.mkC hrun hCL1 (fni hP hCL1 nr_init1 3 _ _
    (.stp .W64 (.gpr 19#5) (.gpr 20#5) (.Offset .sp 0x10#64)) rfl (by decide) rfl) ?_
  rw [ex_stp64_sp _ _ (by decide) (by decide) _ hTal s2.1 s2.2.1]
  simp (config := { decide := true }) only [pc4, upd_apply, if_false, if_true]
  intro hCL2; simp only [mkS_mem] at hCL2
  have h5 := s2.2.2
  generalize (m1.write64 (T + 16#64) (r 19#5)).write64 (T + 16#64 + 8#64) (r 20#5) = m2 at h5 hCL2 ⊢
  refine Reach.mk hrun (fni hP hCL2 nr_init1 4 _ _
    (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 0#5) .LSL 0) rfl (by decide) rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrun (fni hP hCL2 nr_init1 5 _ _
    (.logicalShift .W64 .ORR (.gpr 20#5) .xzr (.gpr 2#5) .LSL 0) rfl (by decide) rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrun (fni hP hCL2 nr_init1 6 _ _
    (.moveWide .W64 .MOVZ (.gpr 2#5) 0x01c0#16 0) rfl (by decide) rfl) ?_
  rw [ex_movz64 _ (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, hc]
  -- stp x21, x22, [sp, #32]
  have s3 := stp_pair (a := T + 32#64) (b := T + 40#64) (u := a) (w := b)
    (F := (T ↦₆₄ r 29#5) ∗ ((T + 8#64) ↦₆₄ r 30#5) ∗ ((T + 16#64) ↦₆₄ r 19#5) ∗
      ((T + 24#64) ↦₆₄ r 20#5) ∗ F0) (Satisfies.of_eq h5 (by ac_rfl))
    (by rw [BitVec.add_assoc]; rfl) (r 21#5) (r 22#5)
  refine Reach.mkC hrun hCL2 (fni hP hCL2 nr_init1 7 _ _
    (.stp .W64 (.gpr 21#5) (.gpr 22#5) (.Offset .sp 0x20#64)) rfl (by decide) rfl) ?_
  rw [ex_stp64_sp _ _ (by decide) (by decide) _ hTal s3.1 s3.2.1]
  simp (config := { decide := true }) only [pc4, upd_apply, if_false, if_true]
  intro hCL3; simp only [mkS_mem] at hCL3
  have h6 := s3.2.2
  generalize (m2.write64 (T + 32#64) (r 21#5)).write64 (T + 32#64 + 8#64) (r 22#5) = m3 at h6 hCL3 ⊢
  refine Reach.mk hrun (fni hP hCL3 nr_init1 8 _ _
    (.logicalShift .W64 .ORR (.gpr 21#5) .xzr (.gpr 1#5) .LSL 0) rfl (by decide) rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrun (fni hP hCL3 nr_init1 9 _ _
    (.moveWide .W32 .MOVZ (.gpr 1#5) 0x0000#16 0) rfl (by decide) rfl) ?_
  rw [ex_movz32 _ (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, hkp]
  -- bl memset
  refine init_bl hP hrun hCL3 ?_
  have hm4 : m3 ⊨ memRegion c 448 ∗ memRegion (sp - 4144#64) 4096 ∗ (SavA T r ∗
      bytesIn roK kp ks ∗ capRes pl cap ∗ roData pl ∗ R) := by
    have h7 : m3 ⊨ (c ↦ₛ cb) ∗ (memRegion (sp - 4144#64) 4096 ∗ (SavA T r ∗
        bytesIn roK kp ks ∗ capRes pl cap ∗ roData pl ∗ R)) :=
      Satisfies.of_eq h6 (by
        rw [← hF0]
        unfold SavA; simp only [sepConj_assoc]; ac_rfl)
    have := sat_sep_mono h7 (bytes_entails_memRegion c cb)
    rwa [hcb] at this
  have estk : T - BitVec.ofNat 64 4096 = sp - 4144#64 := by rw [hT]; bv_omega
  refine hook_entry hE memset_mem VerifiedLibraries.Musl.cryptoMemsetSpec (c, 0#8, 448)
    (memset_hook (hooksOk hE)) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) rfl
    (SavA T r ∗ bytesIn roK kp ks ∗ capRes pl cap ∗ roData pl ∗ R) hrun hTal hCL3 ?_ ?_
  · simp only [VerifiedLibraries.Musl.cryptoMemsetSpec, VerifiedLibraries.Musl.cExtern,
      sepConj_assoc]
    rw [sat_pure_sep]
    refine ⟨?_, ?_⟩
    · simp (config := { decide := true }) [State.readReg64, State.readReg32, Reg.x0, Reg.x1, Reg.x2,
        mkS, RegFile.read, upd_apply, hc]
    · simp only [VerifiedLibraries.Musl.externStack, ProofLib.stackAt, mkS_sp, estk]
      exact Satisfies.of_eq hm4 (by ac_rfl)
  intro sf1 ret1 hp1
  simp only [VerifiedLibraries.Musl.cryptoMemsetSpec, VerifiedLibraries.Musl.cExtern,
    VerifiedLibraries.Musl.externStack, ProofLib.stackAt, mkS_sp, estk, sepConj_assoc] at hp1
  rw [sat_pure_sep] at hp1
  obtain ⟨_, hp1⟩ := hp1
  rw [ctx_split] at hp1
  simp only [sepConj_assoc] at hp1
  refine reach_entry (a := pl.base + BitVec.ofNat 64 58956)
    (by rw [ret1.pc]; simp only [upd_same]) ?_
  have k19 : sf1.regs.regs 19#5 = c := by
    rw [ret1.kept 19#5 (by decide) (by decide)]; simp (config := { decide := true }) [upd_apply]
  have k20 : sf1.regs.regs 20#5 = r 2#5 := by
    rw [ret1.kept 20#5 (by decide) (by decide)]; simp (config := { decide := true }) [upd_apply]
  have k21 : sf1.regs.regs 21#5 = kp := by
    rw [ret1.kept 21#5 (by decide) (by decide)]; simp (config := { decide := true }) [upd_apply]
  have kk1 : ∀ k : BitVec 5, 23 ≤ k.toNat → k.toNat < 29 → sf1.regs.regs k = r k := by
    intro k h1 h2
    rw [ret1.kept k (by omega) (by omega)]
    have ne : ∀ j : BitVec 5, j.toNat < 23 ∨ 29 ≤ j.toNat → k ≠ j := by
      intro j hj e; subst e; omega
    simp only [upd_apply, if_neg (ne 29#5 (by decide)), if_neg (ne 19#5 (by decide)),
      if_neg (ne 20#5 (by decide)), if_neg (ne 2#5 (by decide)), if_neg (ne 21#5 (by decide)),
      if_neg (ne 1#5 (by decide)), if_neg (ne 30#5 (by decide))]
  have run1 := ret1.running
  have hsp1 := ret1.sp
  have hv1 := ret1.vkept
  have hCL4 := ret1.code
  rw [hsp1]
  generalize sf1.regs.regs = r1 at *
  generalize sf1.vregs.regs = v1 at *
  generalize sf1.pstate = ps1
  generalize sf1.mem = m4 at *
  -- stp x20, x21, [x19, #0x180]
  have e392 : c + 384#64 + 8#64 = c + 392#64 := by rw [BitVec.add_assoc]; rfl
  have s4 := stp_pair (m := m4) (a := c + 384#64) (b := c + 392#64) (u := 0#64) (w := 0#64)
    (F := memRegion (sp - 4144#64) 4096 ∗ (c ↦ₛ List.replicate 80 0#8) ∗
      ((c + 80#64) ↦ₛ List.replicate 16 0#8) ∗ ((c + 96#64) ↦ₛ List.replicate 256 0#8) ∗ ((c + 352#64) ↦₆₄ 0#64) ∗
      ((c + 360#64) ↦₆₄ 0#64) ∗ ((c + 368#64) ↦₆₄ 0#64) ∗ ((c + 376#64) ↦₆₄ 0#64) ∗
      ((c + 400#64) ↦ₛ List.replicate 48 0#8) ∗ SavA T r ∗ bytesIn roK kp ks ∗
      capRes pl cap ∗ roData pl ∗ R)
    (Satisfies.of_eq hp1 (by ac_rfl)) e392.symm (r 2#5) kp
  refine Reach.mkC run1 hCL4 (fni hP hCL4 nr_init2 11 _ _
    (.stp .W64 (.gpr 20#5) (.gpr 21#5) (.Offset (.gpr 19#5) 0x180#64)) rfl (by decide) rfl) ?_
  rw [ex_stp64_gpr _ _ _ (by decide) (by decide) (by decide) _ (by rw [k19]; exact s4.1)
    (by rw [k19]; exact s4.2.1), k19, k20, k21, pc4]
  intro hCL5; simp only [mkS_mem] at hCL5
  have h8 := s4.2.2
  generalize (m4.write64 (c + 384#64) (r 2#5)).write64 (c + 384#64 + 8#64) kp = m5 at h8 hCL5 ⊢
  refine Reach.mk run1 (fni hP hCL5 nr_init2 12 _ _
    (.addSubImm .W64 .ADD (.gpr 22#5) (.gpr 19#5) 0x050#12 false) rfl (by decide) rfl) ?_
  rw [ex_add_imm _ _ (by decide) (by decide), pc4, k19,
    show (0x050#12).zeroExtend 64 = 80#64 from rfl]
  refine Reach.mk run1 (fni hP hCL5 nr_init2 13 _ _
    (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 21#5) .LSL 0) rfl (by decide) rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  refine Reach.mk run1 (fni hP hCL5 nr_init2 14 _ _
    (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 22#5) .LSL 0) rfl (by decide) rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  refine Reach.mk run1 (fni hP hCL5 nr_init2 15 _ _
    (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 22#5) .LSL 0) rfl (by decide) rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  refine Reach.mk run1 (fni hP hCL5 nr_init2 16 _ _ (.blr (.gpr 20#5)) rfl (by decide) rfl) ?_
  rw [ex_blr _ _ _ _ _ _ _ _ _ (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, k20, k21]
  -- block(H, H, key)
  rw [hcb] at hrc
  have hrc' : UserSpace.Range c 448 := hrc (by omega)
  have hrh : UserSpace.Range (c + 80#64) 16 := Range_add_ofNat (hrc (by omega)) (o := 80) (k := 16) (by omega)
  have hrs' : UserSpace.Range (sp - 4144#64) 4096 := Range_mono hrs (by omega)
  refine call_blk (cpu := cpu) hE (impl := impl) (key := key) (ks := ks) (roK := roK) (kp := kp)
    (c := c) ⟨hcfg.1, hcfg.2.1⟩ hks haes ?_ ?_ ?_ run1 hTal hCL5 hrh hrk eT hrs' hro
    (F := (c ↦ₛ List.replicate 80 0#8) ∗ ((c + 96#64) ↦ₛ List.replicate 256 0#8) ∗
      ((c + 352#64) ↦₆₄ 0#64) ∗ ((c + 360#64) ↦₆₄ 0#64) ∗ ((c + 368#64) ↦₆₄ 0#64) ∗
      ((c + 376#64) ↦₆₄ 0#64) ∗ ((c + 384#64) ↦₆₄ r 2#5) ∗ ((c + 392#64) ↦₆₄ kp) ∗
      ((c + 400#64) ↦ₛ List.replicate 48 0#8) ∗ SavA T r ∗ capRes pl cap ∗ R) ?_ ?_
  · simp (config := { decide := true }) only [upd_apply, if_false, if_true, k20, k21]
  · simp (config := { decide := true }) only [upd_apply, if_false, if_true, k20, k21]
  · simp (config := { decide := true }) only [upd_apply, if_false, if_true, k20, k21]
  · exact Satisfies.of_eq h8 (by ac_rfl)
  intro sf2 ret2 hp2
  obtain ⟨en, hen⟩ : ∃ en, en = Fips197.encrypt key (List.replicate 16 0#8) := ⟨_, rfl⟩
  rw [← hen] at hp2
  have lenl : en.length = 16 := by rw [hen]; exact encrypt_length_k key _ (keyLenOk_of impl hks)
  obtain ⟨a0, ha0⟩ := AesGcm128.A.eight_bytes (en.take 8) (by simp [lenl])
  obtain ⟨a1, ha1⟩ := AesGcm128.A.eight_bytes (en.drop 8) (by simp [lenl])
  have hen2 : unpack64 a0 ++ unpack64 a1 = en := by rw [ha0, ha1, List.take_append_drop]
  have hsplit : ((c + 80#64) ↦ₛ en) = ((c + 80#64) ↦₆₄ a0) ∗ ((c + 88#64) ↦₆₄ a1) := by
    rw [← hen2, pointsToBytes_append, pointsTo64_eq_bytes, pointsTo64_eq_bytes, unpack64_length,
      BitVec.add_assoc]
    rfl
  rw [hsplit] at hp2
  simp only [sepConj_assoc] at hp2
  refine reach_entry (a := pl.base + BitVec.ofNat 64 58980)
    (by rw [ret2.pc]; simp only [upd_same]) ?_
  have q19 : sf2.regs.regs 19#5 = c := by
    rw [ret2.kept 19#5 (by decide) (by decide)]
    simp (config := { decide := true }) [upd_apply, k19]
  have q22 : sf2.regs.regs 22#5 = c + 80#64 := by
    rw [ret2.kept 22#5 (by decide) (by decide)]; simp (config := { decide := true }) [upd_apply]
  have kk2 : ∀ k : BitVec 5, 23 ≤ k.toNat → k.toNat < 29 → sf2.regs.regs k = r k := by
    intro k h1 h2
    rw [ret2.kept k (by omega) (by omega)]
    have ne : ∀ j : BitVec 5, j.toNat < 23 ∨ 29 ≤ j.toNat → k ≠ j := by
      intro j hj e; subst e; omega
    simp only [upd_apply, if_neg (ne 22#5 (by decide)), if_neg (ne 2#5 (by decide)),
      if_neg (ne 1#5 (by decide)), if_neg (ne 0#5 (by decide)), if_neg (ne 30#5 (by decide))]
    exact kk1 k h1 h2
  have run2 := ret2.running
  have hv2 : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (sf2.vregs.regs k).truncate 64 = (v0 k).truncate 64 :=
    fun k h1 h2 => (ret2.vkept k h1 h2).trans (hv1 k h1 h2)
  have hCL6 := ret2.code
  rw [ret2.sp]
  generalize sf2.regs.regs = r2 at *
  generalize sf2.vregs.regs = v2 at *
  generalize sf2.pstate = ps2
  generalize sf2.mem = m6 at *
  -- the capability word
  have hp2c : m6 ⊨ capRes pl cap ∗ (memRegion (sp - 4144#64) 4096 ∗ (c ↦ₛ List.replicate 80 0#8) ∗
      ((c + 80#64) ↦₆₄ a0) ∗ ((c + 88#64) ↦₆₄ a1) ∗ ((c + 96#64) ↦ₛ List.replicate 256 0#8) ∗
      ((c + 352#64) ↦₆₄ 0#64) ∗
      ((c + 360#64) ↦₆₄ 0#64) ∗ ((c + 368#64) ↦₆₄ 0#64) ∗ ((c + 376#64) ↦₆₄ 0#64) ∗
      ((c + 384#64) ↦₆₄ r 2#5) ∗ ((c + 392#64) ↦₆₄ kp) ∗
      ((c + 400#64) ↦ₛ List.replicate 48 0#8) ∗ SavA T r ∗ bytesIn roK kp ks ∗ roData pl ∗ R) :=
    Satisfies.of_eq hp2 (by ac_rfl)
  refine got_cap hE run2 hCL6 ?_
  refine Reach.mk run2 (fni hP hCL6 nr_init3 19 58988 _
    (.addSubImm .W64 .ADD (.gpr 3#5) (.gpr 19#5) 0x160#12 false) rfl (by decide) rfl) ?_
  rw [ex_add_imm _ _ (by decide) (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, q19,
    show (0x160#12).zeroExtend 64 = 352#64 from rfl]
  refine init_adrp hP run2 hCL6 ?_
  generalize hy2 : pl.base + BitVec.ofNat 64 57856 = y2
  -- str x2, [x19, #0x160]
  have w1 := sat64_write (m := m6) (a := c + 352#64) (v := 0#64)
    (F := (capRes pl cap ∗
      ((c + 80#64) ↦₆₄ a0) ∗
      ((c + 88#64) ↦₆₄ a1) ∗
      ((c + 360#64) ↦₆₄ 0#64) ∗
      ((c + 368#64) ↦₆₄ 0#64) ∗
      memRegion (sp - 4144#64) 4096 ∗
      (c ↦ₛ List.replicate 80 0#8) ∗
      ((c + 96#64) ↦ₛ List.replicate 256 0#8) ∗
      ((c + 376#64) ↦₆₄ 0#64) ∗
      ((c + 384#64) ↦₆₄ r 2#5) ∗
      ((c + 392#64) ↦₆₄ kp) ∗
      ((c + 400#64) ↦ₛ List.replicate 48 0#8) ∗
      SavA T r ∗
      bytesIn roK kp ks ∗
      roData pl ∗
      R))
    (Satisfies.of_eq hp2c (by ac_rfl)) y2
  have cw0 : m6.canWrite (c + 352#64) 8 = true :=
    (sat64_read (m := m6) (a := c + 352#64) (v := 0#64)
      (F := (capRes pl cap ∗
      ((c + 80#64) ↦₆₄ a0) ∗
      ((c + 88#64) ↦₆₄ a1) ∗
      ((c + 360#64) ↦₆₄ 0#64) ∗
      ((c + 368#64) ↦₆₄ 0#64) ∗
      memRegion (sp - 4144#64) 4096 ∗
      (c ↦ₛ List.replicate 80 0#8) ∗
      ((c + 96#64) ↦ₛ List.replicate 256 0#8) ∗
      ((c + 376#64) ↦₆₄ 0#64) ∗
      ((c + 384#64) ↦₆₄ r 2#5) ∗
      ((c + 392#64) ↦₆₄ kp) ∗
      ((c + 400#64) ↦ₛ List.replicate 48 0#8) ∗
      SavA T r ∗
      bytesIn roK kp ks ∗
      roData pl ∗
      R))
      (Satisfies.of_eq hp2c (by ac_rfl))).2.2
  refine Reach.mkC run2 hCL6 (fni hP hCL6 nr_init4 22 59000 _
    (.str .X64 (.gpr 2#5) (.Offset (.gpr 19#5) 0x160#64)) rfl (by decide) rfl) ?_
  rw [ex_str64_gpr _ _ (by decide) (by decide) _ (by
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, q19]
    exact cw0), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, q19,
    show c + 0x160#64 = c + 352#64 from rfl]
  intro hCL7; simp only [mkS_mem] at hCL7
  generalize m6.write64 (c + 352#64) y2 = m7 at w1 hCL7 ⊢
  -- ldr w4, [x0]
  have rc := rd_cap (Satisfies.of_eq w1 (sepConj_left_comm _ _ _))
  refine Reach.mk run2 (fni hP hCL7 nr_init4 23 _ _
    (.ldr .W32 .W32 false (.gpr 4#5) (.Offset (.gpr 0#5) 0x0#64)) rfl (by decide) rfl) ?_
  have ea0 : pl.ρ "OPENSSL_armcap_P" + 0x0#64 = pl.ρ "OPENSSL_armcap_P" := BitVec.add_zero _
  rw [ex_ldrw _ _ (by decide) (by decide) _ (by
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, ea0]; exact rc.1), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, ea0, rc.2]
  -- ldp x0, x1, [x19, #0x50]
  have e88 : c + 80#64 + 8#64 = c + 88#64 := by rw [BitVec.add_assoc]; rfl
  have l1 := ldp_pair (m := m7) (a := c + 80#64) (b := c + 88#64) (u := a0) (w := a1)
    (F := (((c + 352#64) ↦₆₄ y2) ∗
      capRes pl cap ∗
      memRegion (sp - 4144#64) 4096 ∗
      (c ↦ₛ List.replicate 80 0#8) ∗
      ((c + 96#64) ↦ₛ List.replicate 256 0#8) ∗
      ((c + 360#64) ↦₆₄ 0#64) ∗
      ((c + 368#64) ↦₆₄ 0#64) ∗
      ((c + 376#64) ↦₆₄ 0#64) ∗
      ((c + 384#64) ↦₆₄ r 2#5) ∗
      ((c + 392#64) ↦₆₄ kp) ∗
      ((c + 400#64) ↦ₛ List.replicate 48 0#8) ∗
      SavA T r ∗
      bytesIn roK kp ks ∗
      roData pl ∗
      R))
    (Satisfies.of_eq w1 (by ac_rfl)) e88.symm
  refine Reach.mk run2 (fni hP hCL7 nr_init4 24 _ _
    (.ldp .W64 false (.gpr 0#5) (.gpr 1#5) (.Offset (.gpr 19#5) 0x50#64)) rfl (by decide) rfl) ?_
  rw [ex_ldp64_gpr _ _ _ (by decide) (by decide) (by decide) _ (by
      simp (config := { decide := true }) only [upd_apply, if_false, if_true, q19]; exact l1.1)
    (by simp (config := { decide := true }) only [upd_apply, if_false, if_true, q19]; exact l1.2.1),
    pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, q19,
    show c + 0x50#64 = c + 80#64 from rfl, l1.2.2.1, l1.2.2.2]
  refine Reach.mk run2 (fni hP hCL7 nr_init4 25 _ _
    (.dataProc1 .W64 .REV (.gpr 0#5) (.gpr 0#5)) rfl (by decide) rfl) ?_
  rw [ex_rev _ _ (by decide) (by decide), pc4]
  refine Reach.mk run2 (fni hP hCL7 nr_init4 26 _ _
    (.dataProc1 .W64 .REV (.gpr 1#5) (.gpr 1#5)) rfl (by decide) rfl) ?_
  rw [ex_rev _ _ (by decide) (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  have s5 := stp_pair (m := m7) (a := c + 80#64) (b := c + 88#64) (u := a0) (w := a1)
    (F := (((c + 352#64) ↦₆₄ y2) ∗
      capRes pl cap ∗
      memRegion (sp - 4144#64) 4096 ∗
      (c ↦ₛ List.replicate 80 0#8) ∗
      ((c + 96#64) ↦ₛ List.replicate 256 0#8) ∗
      ((c + 360#64) ↦₆₄ 0#64) ∗
      ((c + 368#64) ↦₆₄ 0#64) ∗
      ((c + 376#64) ↦₆₄ 0#64) ∗
      ((c + 384#64) ↦₆₄ r 2#5) ∗
      ((c + 392#64) ↦₆₄ kp) ∗
      ((c + 400#64) ↦ₛ List.replicate 48 0#8) ∗
      SavA T r ∗
      bytesIn roK kp ks ∗
      roData pl ∗
      R))
    (Satisfies.of_eq w1 (by ac_rfl)) e88.symm (Arm64.rev64 a0) (Arm64.rev64 a1)
  refine Reach.mkC run2 hCL7 (fni hP hCL7 nr_init4 27 _ _
    (.stp .W64 (.gpr 0#5) (.gpr 1#5) (.Offset (.gpr 19#5) 0x50#64)) rfl (by decide) rfl) ?_
  rw [ex_stp64_gpr _ _ _ (by decide) (by decide) (by decide) _ (by
      simp (config := { decide := true }) only [upd_apply, if_false, if_true, q19]; exact s5.1)
    (by simp (config := { decide := true }) only [upd_apply, if_false, if_true, q19]; exact s5.2.1),
    pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, q19,
    show c + 0x50#64 = c + 80#64 from rfl]
  intro hCL8; simp only [mkS_mem] at hCL8
  have h10 := s5.2.2
  generalize (m7.write64 (c + 80#64) (Arm64.rev64 a0)).write64 (c + 80#64 + 8#64)
    (Arm64.rev64 a1) = m8 at h10 hCL8 ⊢
  refine init_adrp2 hP run2 hCL8 (fun y1 y0 hy1 hy0 => ?_)
  have e368 : c + 360#64 + 8#64 = c + 368#64 := by rw [BitVec.add_assoc]; rfl
  have s6 := stp_pair (m := m8) (a := c + 360#64) (b := c + 368#64) (u := 0#64) (w := 0#64)
    (F := (((c + 80#64) ↦₆₄ Arm64.rev64 a0) ∗
      ((c + 88#64) ↦₆₄ Arm64.rev64 a1) ∗
      ((c + 352#64) ↦₆₄ y2) ∗
      capRes pl cap ∗
      memRegion (sp - 4144#64) 4096 ∗
      (c ↦ₛ List.replicate 80 0#8) ∗
      ((c + 96#64) ↦ₛ List.replicate 256 0#8) ∗
      ((c + 376#64) ↦₆₄ 0#64) ∗
      ((c + 384#64) ↦₆₄ r 2#5) ∗
      ((c + 392#64) ↦₆₄ kp) ∗
      ((c + 400#64) ↦ₛ List.replicate 48 0#8) ∗
      SavA T r ∗
      bytesIn roK kp ks ∗
      roData pl ∗
      R))
    (Satisfies.of_eq h10 (by ac_rfl)) e368.symm y0 y1
  have e3a : c + 352#64 + 0x8#64 = c + 360#64 := by rw [BitVec.add_assoc]; rfl
  refine Reach.mkC run2 hCL8 (fni hP hCL8 nr_init5 32 59040 _
    (.stp .W64 (.gpr 0#5) (.gpr 1#5) (.Offset (.gpr 3#5) 0x8#64)) rfl (by decide) rfl) ?_
  rw [ex_stp64_gpr _ _ _ (by decide) (by decide) (by decide) _ (by
      simp (config := { decide := true }) only [upd_apply, if_false, if_true, e3a]; exact s6.1)
    (by simp (config := { decide := true }) only [upd_apply, if_false, if_true, e3a]
        exact s6.2.1), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, e3a]
  intro hCL9; simp only [mkS_mem] at hCL9
  have h11 := s6.2.2
  generalize (m8.write64 (c + 360#64) y0).write64 (c + 360#64 + 8#64) y1 = m9 at h11 hCL9 ⊢
  have upk : ∀ (k : BitVec 5), 23 ≤ k.toNat → k.toNat < 29 → ∀ j : BitVec 5,
      (j.toNat < 23 ∨ 29 ≤ j.toNat) → k ≠ j := by
    intro k h1 h2 j hj e; subst e; omega
  obtain ⟨Rst, hRst⟩ : ∃ Rst : Bool → SepProp, ∀ pm : Bool, Rst pm = (
        ((c + 352#64) ↦₆₄ opensslDebianAesGcmAllLib.fnAddr pl (initName pm)) ∗
        ((c + 80#64) ↦₆₄ Arm64.rev64 a0) ∗
        ((c + 88#64) ↦₆₄ Arm64.rev64 a1) ∗
        memRegion (sp - 4144#64) 4096 ∗
        (c ↦ₛ List.replicate 80 0#8) ∗
        ((c + 96#64) ↦ₛ List.replicate 256 0#8) ∗
        ((c + 376#64) ↦₆₄ 0#64) ∗
        ((c + 384#64) ↦₆₄ r 2#5) ∗
        ((c + 392#64) ↦₆₄ kp) ∗
        ((c + 400#64) ↦ₛ List.replicate 48 0#8) ∗
        bytesIn roK kp ks ∗
        capRes pl cap ∗
        roData pl ∗
        R ∗
        ((c + 360#64) ↦₆₄ opensslDebianAesGcmAllLib.fnAddr pl (ghashNameI pm)) ∗
        ((c + 368#64) ↦₆₄ opensslDebianAesGcmAllLib.fnAddr pl (gmultNameI pm))) :=
    ⟨fun pm => (
        ((c + 352#64) ↦₆₄ opensslDebianAesGcmAllLib.fnAddr pl (initName pm)) ∗
        ((c + 80#64) ↦₆₄ Arm64.rev64 a0) ∗
        ((c + 88#64) ↦₆₄ Arm64.rev64 a1) ∗
        memRegion (sp - 4144#64) 4096 ∗
        (c ↦ₛ List.replicate 80 0#8) ∗
        ((c + 96#64) ↦ₛ List.replicate 256 0#8) ∗
        ((c + 376#64) ↦₆₄ 0#64) ∗
        ((c + 384#64) ↦₆₄ r 2#5) ∗
        ((c + 392#64) ↦₆₄ kp) ∗
        ((c + 400#64) ↦ₛ List.replicate 48 0#8) ∗
        bytesIn roK kp ks ∗
        capRes pl cap ∗
        roData pl ∗
        R ∗
        ((c + 360#64) ↦₆₄ opensslDebianAesGcmAllLib.fnAddr pl (ghashNameI pm)) ∗
        ((c + 368#64) ↦₆₄ opensslDebianAesGcmAllLib.fnAddr pl (gmultNameI pm))), fun _ => rfl⟩
  have hH2 : unpack64 (Arm64.rev64 a0) ++ unpack64 (Arm64.rev64 a1) = hNative (hashKey key) := by
    rw [show hashKey key = blockOfBytes en by rw [hen]; rfl]
    exact hNative_eq a0 a1 en hen2
  have hsplit2 : ((c + 80#64) ↦ₛ hNative (hashKey key)) =
      ((c + 80#64) ↦₆₄ Arm64.rev64 a0) ∗ ((c + 88#64) ↦₆₄ Arm64.rev64 a1) := by
    rw [← hH2, pointsToBytes_append, pointsTo64_eq_bytes, pointsTo64_eq_bytes, unpack64_length,
      BitVec.add_assoc]
    rfl
  have tail : ∀ (pm : Bool) (rr : BitVec 5 → BitVec 64) (m' : Memory), pm = cap.getLsbD 5 →
      rr 2#5 = opensslDebianAesGcmAllLib.fnAddr pl (initName pm) → rr 19#5 = c →
      rr 22#5 = c + 80#64 →
      (∀ k : BitVec 5, 23 ≤ k.toNat → k.toNat < 29 → rr k = r2 k) →
      (P pl ex).CodeLoaded m' → (m' ⊨ SavA T r ∗ Rst pm) →
      Reach cpu (P pl ex) (mkS sf2 (pl.base + BitVec.ofNat 64 59080) rr T ps2 m' v2)
        (Done pl (AesGcmDebianAll.gcmInitSpec 4144 gcmRepAll cpu pl) (roK, cb, key, ks, cap, impl)
          R s0) := by
    intro pm rr m' hpm h2 h19 h22 hk hCL11 h13
    refine Reach.mk run2 (fni hP hCL11 nr_init7 42 _ _
      (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 22#5) .LSL 0) rfl (by decide) rfl) ?_
    rw [ex_mov _ _ (by decide) (by decide), pc4]
    refine Reach.mk run2 (fni hP hCL11 nr_init7 43 _ _
      (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 19#5) 0x060#12 false) rfl (by decide) rfl) ?_
    rw [ex_add_imm _ _ (by decide) (by decide), pc4]
    refine Reach.mk run2 (fni hP hCL11 nr_init7 44 _ _
      (.logicalShift .W64 .ORR (.gpr 16#5) .xzr (.gpr 2#5) .LSL 0) rfl (by decide) rfl) ?_
    rw [ex_mov _ _ (by decide) (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, h19, h22,
      show (0x060#12).zeroExtend 64 = 96#64 from rfl]
    -- restore
    have hm := h13
    unfold SavA at hm
    simp only [sepConj_assoc] at hm
    have p1 := ldp_pair (a := T + 16#64) (b := T + 24#64) (u := r 19#5) (w := r 20#5)
      (F := (T ↦₆₄ r 29#5) ∗ ((T + 8#64) ↦₆₄ r 30#5) ∗ ((T + 32#64) ↦₆₄ r 21#5) ∗
        ((T + 40#64) ↦₆₄ r 22#5) ∗ Rst pm) (Satisfies.of_eq hm (by ac_rfl))
      (by rw [BitVec.add_assoc]; rfl)
    have p2 := ldp_pair (a := T + 32#64) (b := T + 40#64) (u := r 21#5) (w := r 22#5)
      (F := (T ↦₆₄ r 29#5) ∗ ((T + 8#64) ↦₆₄ r 30#5) ∗ ((T + 16#64) ↦₆₄ r 19#5) ∗
        ((T + 24#64) ↦₆₄ r 20#5) ∗ Rst pm) (Satisfies.of_eq hm (by ac_rfl))
      (by rw [BitVec.add_assoc]; rfl)
    have p3 := ldp_pair (a := T) (b := T + 8#64) (u := r 29#5) (w := r 30#5)
      (F := ((T + 16#64) ↦₆₄ r 19#5) ∗ ((T + 24#64) ↦₆₄ r 20#5) ∗ ((T + 32#64) ↦₆₄ r 21#5) ∗
        ((T + 40#64) ↦₆₄ r 22#5) ∗ Rst pm) (Satisfies.of_eq hm (by ac_rfl)) rfl
    refine Reach.mk run2 (fni hP hCL11 nr_init7 45 _ _
      (.ldp .W64 false (.gpr 19#5) (.gpr 20#5) (.Offset .sp 0x10#64)) rfl (by decide) rfl) ?_
    rw [ex_ldp64_sp _ _ (by decide) (by decide) _ hTal p1.1 p1.2.1, p1.2.2.1, p1.2.2.2, pc4]
    refine Reach.mk run2 (fni hP hCL11 nr_init7 46 _ _
      (.ldp .W64 false (.gpr 21#5) (.gpr 22#5) (.Offset .sp 0x20#64)) rfl (by decide) rfl) ?_
    rw [ex_ldp64_sp _ _ (by decide) (by decide) _ hTal p2.1 p2.2.1, p2.2.2.1, p2.2.2.2, pc4]
    refine Reach.mk run2 (fni hP hCL11 nr_init7 47 _ _
      (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 0x30#64)) rfl (by decide) rfl) ?_
    rw [ex_ldp64_post_sp _ _ (by decide) (by decide) _ hTal p3.1 p3.2.1, p3.2.2.1, p3.2.2.2, pc4,
      show T + 0x30#64 = sp by rw [hT]; exact BitVec.sub_add_cancel _ _]
    refine Reach.mk run2 (fni hP hCL11 nr_init7 48 _ _ (.hint 0x1d#7) rfl (by decide) rfl) ?_
    rw [ex_hint, pc4]
    refine Reach.mk run2 (fni hP hCL11 nr_init7 49 _ _ (.br (.gpr 16#5)) rfl (by decide) rfl) ?_
    rw [ex_br _ _ _ _ _ _ _ _ _ (by decide)]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    -- tail call ginit(Htable, H)
    have hfr : memRegion (sp - 4144#64) 4096 ∗ SavA T r ⊢ memRegion (sp - 4144#64) 4144 :=
      Entails.trans (sepConj_mono (Entails.refl _) (sav3_region T r))
        (memRegion_merge _ _ 4096 48 eT.symm (by omega) (by omega))
    have hfin : m' ⊨ (memRegion (sp - 4144#64) 4096 ∗ SavA T r) ∗
        (((c + 96#64) ↦ₛ List.replicate (htLenI pm) 0#8) ∗
          ((c + 80#64) ↦ₛ hNative (hashKey key)) ∗ roData pl ∗ (((c + 352#64) ↦₆₄ opensslDebianAesGcmAllLib.fnAddr pl (initName pm)) ∗
      (c ↦ₛ List.replicate 80 0#8) ∗
      ((c + 96#64 + BitVec.ofNat 64 (htLenI pm)) ↦ₛ List.replicate (256 - htLenI pm) 0#8) ∗
      ((c + 360#64) ↦₆₄ opensslDebianAesGcmAllLib.fnAddr pl (ghashNameI pm)) ∗
      ((c + 368#64) ↦₆₄ opensslDebianAesGcmAllLib.fnAddr pl (gmultNameI pm)) ∗
      ((c + 376#64) ↦₆₄ 0#64) ∗
      ((c + 384#64) ↦₆₄ r 2#5) ∗
      ((c + 392#64) ↦₆₄ kp) ∗
      ((c + 400#64) ↦ₛ List.replicate 48 0#8) ∗
      bytesIn roK kp ks ∗
      capRes pl cap ∗
      R)) :=
      Satisfies.of_eq h13 (by rw [hRst pm, ht_split pm c, hsplit2]; ac_rfl)
    have hfin2 := sat_sep_mono hfin hfr
    refine call_ginit hE ?_ ?_ ?_ ?_ run2 hal hCL11 ?_ ?_ (a := sp - 4144#64) ?_ hrs hro ?_ ?_
      (F := (((c + 352#64) ↦₆₄ opensslDebianAesGcmAllLib.fnAddr pl (initName pm)) ∗
      (c ↦ₛ List.replicate 80 0#8) ∗
      ((c + 96#64 + BitVec.ofNat 64 (htLenI pm)) ↦ₛ List.replicate (256 - htLenI pm) 0#8) ∗
      ((c + 360#64) ↦₆₄ opensslDebianAesGcmAllLib.fnAddr pl (ghashNameI pm)) ∗
      ((c + 368#64) ↦₆₄ opensslDebianAesGcmAllLib.fnAddr pl (gmultNameI pm)) ∗
      ((c + 376#64) ↦₆₄ 0#64) ∗
      ((c + 384#64) ↦₆₄ r 2#5) ∗
      ((c + 392#64) ↦₆₄ kp) ∗
      ((c + 400#64) ↦ₛ List.replicate 48 0#8) ∗
      bytesIn roK kp ks ∗
      capRes pl cap ∗
      R)) (H := hashKey key) (pm := pm) (c := c)
    · intro hp
      exact ⟨hcfg.1, hcfg.2.2 (by rw [← hpm]; exact hp)⟩
    · exact h2
    · simp (config := { decide := true }) only [upd_apply, if_false, if_true, h19, h22,
        show (0x060#12).zeroExtend 64 = 96#64 from rfl]
    · simp (config := { decide := true }) only [upd_apply, if_false, if_true, h19, h22,
        show (0x060#12).zeroExtend 64 = 96#64 from rfl]
    · exact Range_add_ofNat hrc' (o := 96) (k := htLenI pm) (by cases pm <;> simp [htLenI])
    · exact hrh
    · exact BitVec.sub_add_cancel _ _
    · exact Satisfies.of_eq hfin2 (by ac_rfl)
    intro sf3 ret3 hp3
    refine reach_entry (a := r 30#5)
      (by rw [ret3.pc]; simp (config := { decide := true }) [upd_apply]) ?_
    rw [ret3.sp]
    refine Reach.done (done_of_mkS ret3.running (by rw [hr]) hsp.symm ?_ ?_ ?_)
    · intro k h1 h2'
      rw [hr, ret3.kept k h1 h2']
      by_cases hk' : 23 ≤ k.toNat ∧ k.toNat < 29
      · have ne : ∀ j : BitVec 5, j.toNat < 23 ∨ 29 ≤ j.toNat → k ≠ j := upk k hk'.1 hk'.2
        simp only [upd_apply, if_neg (ne 30#5 (by decide)), if_neg (ne 29#5 (by decide)),
          if_neg (ne 22#5 (by decide)), if_neg (ne 21#5 (by decide)),
          if_neg (ne 20#5 (by decide)), if_neg (ne 19#5 (by decide)),
          if_neg (ne 16#5 (by decide)), if_neg (ne 0#5 (by decide)),
          if_neg (ne 1#5 (by decide)), if_neg (ne 2#5 (by decide)),
          if_neg (ne 3#5 (by decide)), if_neg (ne 4#5 (by decide))]
        exact (hk k hk'.1 hk'.2).trans (kk2 k hk'.1 hk'.2)
      · have : k = 19#5 ∨ k = 20#5 ∨ k = 21#5 ∨ k = 22#5 ∨ k = 29#5 := by
          simp only [← BitVec.toNat_inj, BitVec.toNat_ofNat]; omega
        rcases this with e | e | e | e | e <;> subst e <;>
          simp (config := { decide := true }) [upd_apply]
    · intro k h1 h2'
      rw [hvr]
      exact (ret3.vkept k h1 h2').trans (hv2 k h1 h2')
    · simp only [AesGcmDebianAll.gcmInitSpec, e0, e1, sepConj_assoc, mkS_mem]
      rw [← hpm]
      unfold AesGcmDebianAll.gcmCtx
      rw [sepExists_sepConj, sat_sepExists]
      refine ⟨cbInit pm (hashKey key) (opensslDebianAesGcmAllLib.fnAddr pl (initName pm))
        (opensslDebianAesGcmAllLib.fnAddr pl (ghashNameI pm))
        (opensslDebianAesGcmAllLib.fnAddr pl (gmultNameI pm)) (r 2#5) kp, ?_⟩
      simp only [sepConj_assoc]
      rw [sat_pure_sep]
      refine ⟨⟨cbInit_length _ _ _ _ _ _ _, init_rep pl pm impl c kp _ _ key haes⟩, ?_⟩
      exact Satisfies.of_eq hp3 (by
        rw [ctx_final]
        simp only [stackFrame, hsp, show (BitVec.ofNat 64 4144 : BitVec 64) = 4144#64 from rfl]
        ac_rfl)
  -- tbz w4, #5
  subst hy2 hy1 hy0
  by_cases hb : cap.getLsbD 5 = true
  · refine Reach.mk run2 (fni hP hCL9 nr_init5 33 _ _
      (.tbz .W32 false (.gpr 4#5) 5 0x24#64) rfl (by decide) rfl) ?_
    rw [ex_tbz32 _ (by decide), pc4, if_neg (by
      simp (config := { decide := true }) only [upd_apply, if_false, if_true]
      simp [BitVec.getLsbD_setWidth, hb])]
    refine got_fnI hE (off := 59048) (o := 13648) (i := 34) (sym := "gcm_init_v8") (n := 2#5)
      (by unfold gotChkI; decide +kernel) (gotPair_words 59048 (wordAt_of_slice sl_init 34 (by decide)) (wordAt_of_slice sl_init 35 (by decide)) (by decide +kernel)) sinit rfl rfl rfl (by decide) run2
      hCL9 ?_
    have w2 := sat64_write (m := m9) (a := c + 352#64) (v := pl.base + 57856#64)
      (F := (((c + 360#64) ↦₆₄ (pl.base + BitVec.ofNat 64 58432)) ∗
      ((c + 368#64) ↦₆₄ (pl.base + BitVec.ofNat 64 58176)) ∗
      ((c + 80#64) ↦₆₄ Arm64.rev64 a0) ∗
      ((c + 88#64) ↦₆₄ Arm64.rev64 a1) ∗
      capRes pl cap ∗
      memRegion (sp - 4144#64) 4096 ∗
      (c ↦ₛ List.replicate 80 0#8) ∗
      ((c + 96#64) ↦ₛ List.replicate 256 0#8) ∗
      ((c + 376#64) ↦₆₄ 0#64) ∗
      ((c + 384#64) ↦₆₄ r 2#5) ∗
      ((c + 392#64) ↦₆₄ kp) ∗
      ((c + 400#64) ↦ₛ List.replicate 48 0#8) ∗
      SavA T r ∗
      bytesIn roK kp ks ∗
      roData pl ∗
      R))
      (Satisfies.of_eq h11 (by ac_rfl)) (pl.base + BitVec.ofNat 64 13648)
    have cw2 : m9.canWrite (c + 352#64) 8 = true :=
      (sat64_read (m := m9) (a := c + 352#64) (v := pl.base + 57856#64)
        (F := (((c + 360#64) ↦₆₄ (pl.base + BitVec.ofNat 64 58432)) ∗
      ((c + 368#64) ↦₆₄ (pl.base + BitVec.ofNat 64 58176)) ∗
      ((c + 80#64) ↦₆₄ Arm64.rev64 a0) ∗
      ((c + 88#64) ↦₆₄ Arm64.rev64 a1) ∗
      capRes pl cap ∗
      memRegion (sp - 4144#64) 4096 ∗
      (c ↦ₛ List.replicate 80 0#8) ∗
      ((c + 96#64) ↦ₛ List.replicate 256 0#8) ∗
      ((c + 376#64) ↦₆₄ 0#64) ∗
      ((c + 384#64) ↦₆₄ r 2#5) ∗
      ((c + 392#64) ↦₆₄ kp) ∗
      ((c + 400#64) ↦ₛ List.replicate 48 0#8) ∗
      SavA T r ∗
      bytesIn roK kp ks ∗
      roData pl ∗
      R))
        (Satisfies.of_eq h11 (by ac_rfl))).2.2
    refine Reach.mkC run2 hCL9 (fni hP hCL9 nr_init6 36 _ _
      (.str .X64 (.gpr 2#5) (.Offset (.gpr 19#5) 0x160#64)) rfl (by decide) rfl) ?_
    rw [ex_str64_gpr _ _ (by decide) (by decide) _ (by
      simp (config := { decide := true }) only [upd_apply, if_false, if_true, q19]
      exact cw2), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, q19,
      show c + 0x160#64 = c + 352#64 from rfl]
    intro hCL10; simp only [mkS_mem] at hCL10
    generalize m9.write64 (c + 352#64) (pl.base + BitVec.ofNat 64 13648) = m10 at w2 hCL10 ⊢
    refine got_fnI hE (off := 59060) (o := 14256) (i := 37) (sym := "gcm_gmult_v8") (n := 0#5)
      (by unfold gotChkI; decide +kernel) (gotPair_words 59060 (wordAt_of_slice sl_init 37 (by decide)) (wordAt_of_slice sl_init 38 (by decide)) (by decide +kernel)) sgm rfl rfl rfl (by decide) run2
      hCL10 ?_
    refine got_fnI hE (off := 59068) (o := 14368) (i := 39) (sym := "gcm_ghash_v8") (n := 1#5)
      (by unfold gotChkI; decide +kernel) (gotPair_words 59068 (wordAt_of_slice sl_init 39 (by decide)) (wordAt_of_slice sl_init 40 (by decide)) (by decide +kernel)) sgh rfl rfl rfl (by decide) run2
      hCL10 ?_
    have s7 := stp_pair (m := m10) (a := c + 360#64) (b := c + 368#64) (u := pl.base + 58432#64)
      (w := pl.base + 58176#64)
      (F := (((c + 352#64) ↦₆₄ (pl.base + BitVec.ofNat 64 13648)) ∗
      ((c + 80#64) ↦₆₄ Arm64.rev64 a0) ∗
      ((c + 88#64) ↦₆₄ Arm64.rev64 a1) ∗
      capRes pl cap ∗
      memRegion (sp - 4144#64) 4096 ∗
      (c ↦ₛ List.replicate 80 0#8) ∗
      ((c + 96#64) ↦ₛ List.replicate 256 0#8) ∗
      ((c + 376#64) ↦₆₄ 0#64) ∗
      ((c + 384#64) ↦₆₄ r 2#5) ∗
      ((c + 392#64) ↦₆₄ kp) ∗
      ((c + 400#64) ↦ₛ List.replicate 48 0#8) ∗
      SavA T r ∗
      bytesIn roK kp ks ∗
      roData pl ∗
      R))
      (Satisfies.of_eq w2 (by ac_rfl)) e368.symm (pl.base + BitVec.ofNat 64 14368)
      (pl.base + BitVec.ofNat 64 14256)
    refine Reach.mkC run2 hCL10 (fni hP hCL10 nr_init7 41 59076 _
      (.stp .W64 (.gpr 1#5) (.gpr 0#5) (.Offset (.gpr 3#5) 0x8#64)) rfl (by decide) rfl) ?_
    rw [ex_stp64_gpr _ _ _ (by decide) (by decide) (by decide) _ (by
        simp (config := { decide := true }) only [upd_apply, if_false, if_true, e3a]; exact s7.1)
      (by simp (config := { decide := true }) only [upd_apply, if_false, if_true, e3a]
          exact s7.2.1), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, e3a]
    intro hCL11; simp only [mkS_mem] at hCL11
    have h12 := s7.2.2
    generalize (m10.write64 (c + 360#64) (pl.base + BitVec.ofNat 64 14368)).write64
      (c + 360#64 + 8#64) (pl.base + BitVec.ofNat 64 14256) = m11 at h12 hCL11 ⊢
    refine tail true _ _ hb.symm ?_ ?_ ?_ ?_ hCL11 ?_
    · simp (config := { decide := true }) only [upd_apply, if_false, if_true, initName]
      exact (fnI_init_v8 pl).symm
    · simp (config := { decide := true }) only [upd_apply, if_false, if_true, q19]
    · simp (config := { decide := true }) only [upd_apply, if_false, if_true, q22]
    · intro k h1 h2
      have ne : ∀ j : BitVec 5, j.toNat < 23 ∨ 29 ≤ j.toNat → k ≠ j := upk k h1 h2
      simp only [upd_apply, if_neg (ne 0#5 (by decide)), if_neg (ne 1#5 (by decide)),
        if_neg (ne 2#5 (by decide)), if_neg (ne 3#5 (by decide)), if_neg (ne 4#5 (by decide))]
    · refine Satisfies.of_eq h12 ?_
      rw [hRst true]
      simp only [initName, ghashNameI, gmultNameI, if_true, fnI_init_v8, fnI_ghash_v8, fnI_gmult_v8]
      ac_rfl
  · have hb' : cap.getLsbD 5 = false := Bool.eq_false_iff.mpr hb
    refine Reach.mk run2 (fni hP hCL9 nr_init5 33 _ _
      (.tbz .W32 false (.gpr 4#5) 5 0x24#64) rfl (by decide) rfl) ?_
    rw [ex_tbz32 _ (by decide), pc4, if_pos (by
      simp (config := { decide := true }) only [upd_apply, if_false, if_true]
      simpa [BitVec.getLsbD_setWidth] using hb'), br_to _ _ 59044 59080 (by rfl)]
    refine tail false _ _ hb'.symm ?_ ?_ ?_ ?_ hCL9 ?_
    · simp (config := { decide := true }) only [upd_apply, if_false, if_true, initName,
        Bool.false_eq_true]
      exact (fnI_init_4 pl).symm
    · simp (config := { decide := true }) only [upd_apply, if_false, if_true, q19]
    · simp (config := { decide := true }) only [upd_apply, if_false, if_true, q22]
    · intro k h1 h2
      have ne : ∀ j : BitVec 5, j.toNat < 23 ∨ 29 ≤ j.toNat → k ≠ j := upk k h1 h2
      simp only [upd_apply, if_neg (ne 0#5 (by decide)), if_neg (ne 1#5 (by decide)),
        if_neg (ne 2#5 (by decide)), if_neg (ne 3#5 (by decide)), if_neg (ne 4#5 (by decide))]
    · refine Satisfies.of_eq h11 ?_
      rw [hRst false]
      simp only [initName, ghashNameI, gmultNameI, Bool.false_eq_true, if_false, fnI_init_4,
        fnI_ghash_4, fnI_gmult_4]
      ac_rfl

end AesGcm128.A

end
end

section
section
open AesGcmDebianAll

theorem AesGcmDebianAll.gcm_init_ok_dev :
    publicOk "CRYPTO_gcm128_init" (gcmInitSpec 4144 gcmRepAll) :=
  AesGcm128.A.init_ok

end
end

section
open AesGcmDebianAll

theorem solution :
    publicOk "CRYPTO_gcm128_init" (gcmInitSpec 4144 gcmRepAll) := by
  apply AesGcmDebianAll.gcm_init_ok_dev <;> assumption

end
