-- Prove2me | solution 1 for AesGcmDebianAll.gcm_tag_ok
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T05:43:45.577305+00:00
-- url     : https://prove2.me/submissions/d05502d3-f294-4b5a-a9b6-0b476d82b493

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
import Theorems.hex_d0.hex_a5.Thm_AesGcmDebianAll_publicOk_gcm_gmult_v8
import Theorems.hex_55.hex_f1.Thm_AesGcmDebianAll_publicOk_gcm_ghash_v8
import Theorems.hex_ac.hex_95.Thm_AesGcmDebianAll_internalOk_gcm_gmult_4bit
import Theorems.hex_3b.hex_64.Thm_AesGcmDebianAll_internalOk_gcm_ghash_4bit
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
/-! The capabilities group B's walks assume of the CPU (FP and Advanced SIMD), as an instance, so that
the gate of every executed instruction is discharged from `CpuHas`. -/

set_option autoImplicit false

namespace AesGcmAll128.B

open Arm64 AesGcmAllFw AesGcmDebianAll

class HasBits (cpu : Arm64.V2.Cpu) : Prop where
  h : CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD] cpu

theorem hasBits_of {cpu : Arm64.V2.Cpu} {cfg : GcmCfg} (h : CfgCpu cpu cfg) : HasBits cpu := by
  refine ⟨fun b hb => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact h.1.1
  · exact h.1.2

end AesGcmAll128.B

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

theorem ex_add_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n + imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_false_fst, hd, hn]

theorem ex_cmp_imm (n : BitVec 5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUBS .xzr (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp (AddWithCarry64 (r n) (~~~(imm.zeroExtend 64)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, hn]

theorem ex_movz32 (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 16) :
    execInstWithSvc svc (.moveWide .W32 .MOVZ (.gpr d) imm 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d ((imm.zeroExtend 64).truncate 32 |>.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, State.writeReg, hd]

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

theorem ex_add_shift0 (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n + r k)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64,
    awc_false_fst, hd, hn, hk]

theorem ex_csel (c : CondCode) (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5)
    (hk : k ≠ 31#5) :
    execInstWithSvc svc (.condSelect .W64 .CSEL (.gpr d) (.gpr n) (.gpr k) c)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (if ConditionHolds c ps = true then r n else r k)) sp ps m v := by
  by_cases h : ConditionHolds c ps = true <;>
    simp [execInstWithSvc, State.readReg, State.writeReg, hd, hn, hk, h]

theorem ex_str64_gpr (a n : BitVec 5) (ha : a ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hw : m.canWrite (r n + off) 8 = true) :
    execInstWithSvc svc (.str .X64 (.gpr a) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write64 (r n + off) (r a)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw, ha, hn,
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

theorem reloc_range {pl : Placement} (hP : opensslDebianAesGcmAllLib.Placeable pl) {off : Nat}
    {r : RelocEntry} (h : T.relocAt? off = some r) :
    off % 4 = 0 ∧ off + 4 ≤ 79792 ∧
      T.relocInRange pl r.kind off (pl.base + BitVec.ofNat 64 off) (T.relocTarget pl off r) := by
  have := (textPlaceable hP).relocs_ok r (reloc_mem h)
  rw [reloc_off h, show T.code = opensslDebianAesGcmAllPlacedCode from text_code, code_length] at this
  exact this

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

/-- `b sym` (`jump26`), a tail call. -/
theorem fetch_b {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) {off : Nat}
    {r : RelocEntry} (h : T.relocAt? off = some r) (hk : r.kind = .jump26)
    (hb : T.b2bNext? r = none) (hw : T.wordAt off = 0x14000000#32) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      some (.b (T.target pl r - (pl.base + BitVec.ofNat 64 off))) := by
  rw [fetch_branch hP hCL h (Or.inr hk) hb hw (by decide)]; rfl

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

/-- Byte `j` of a `read128` is the memory byte at `a + j`. -/
theorem read128_byte (m : Memory) (a : BitVec 64) (j : Nat) (hj : j < 16) :
    (m.read128 a).extractLsb' (8 * j) 8 = m.read8 (a + BitVec.ofNat 64 j) := by
  simp only [Memory.read128]
  by_cases h : j < 8
  · have : (m.read64 (a + 8#64) ++ m.read64 a).extractLsb' (8 * j) 8 =
        (m.read64 a).extractLsb' (8 * j) 8 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      simp [show 8 * j + i < 64 by omega]
    rw [this, read64_byte m a j h]
  · have : (m.read64 (a + 8#64) ++ m.read64 a).extractLsb' (8 * j) 8 =
        (m.read64 (a + 8#64)).extractLsb' (8 * (j - 8)) 8 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      rw [show 8 * j + i - 64 = 8 * (j - 8) + i by omega]
      simp [show ¬ 8 * j + i < 64 by omega]
    rw [this, read64_byte m (a + 8#64) (j - 8) (by omega),
      show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat,
      show 8 + (j - 8) = j by omega]

/-- A `read128` inside readable bytes, byte by byte. -/
theorem read128_of {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 16 ≤ bs.length) (j : Nat) (hj : j < 16) :
    (m.read128 (a + BitVec.ofNat 64 off)).extractLsb' (8 * j) 8 = bs[off + j]'(by omega) := by
  rw [read128_byte _ _ _ hj, add_add_ofNat]
  exact (h (off + j) (by omega)).1

theorem read64_of {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 8 ≤ bs.length) (j : Nat) (hj : j < 8) :
    (m.read64 (a + BitVec.ofNat 64 off)).extractLsb' (8 * j) 8 = bs[off + j]'(by omega) := by
  rw [read64_byte _ _ _ hj, add_add_ofNat]
  exact (h (off + j) (by omega)).1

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

theorem splice_length (bs new : List (BitVec 8)) (off : Nat) (h : off + new.length ≤ bs.length) :
    (splice bs off new).length = bs.length := by
  simp [splice]; omega

theorem leBytes_length {w : Nat} (n : Nat) (v : BitVec w) : (leBytes n v).length = n := by
  simp [leBytes]

theorem leBytes_getElem {w : Nat} (n : Nat) (v : BitVec w) (j : Nat)
    (hj : j < (leBytes n v).length) : (leBytes n v)[j] = v.extractLsb' (8 * j) 8 := by
  simp [leBytes]

theorem leBytes16_split (v : BitVec 128) :
    leBytes 16 v = unpack64 (v.extractLsb' 0 64) ++ unpack64 (v.extractLsb' 64 64) := by
  apply List.ext_getElem (by simp [leBytes_length])
  intro j h1 h2
  rw [leBytes_getElem]
  rw [leBytes_length] at h1
  rw [List.getElem_append]
  split
  · rename_i h
    rw [unpack64_length] at h
    rw [unpack64_getElem _ _ h]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb']
    simp [hi, show 8 * j + i < 64 by omega]
  · rename_i h
    rw [unpack64_length] at h
    simp only [unpack64_length]
    rw [unpack64_getElem _ _ (by omega)]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb']
    simp [hi, show 8 * (j - 8) + i < 64 by omega,
      show 64 + (8 * (j - 8) + i) = 8 * j + i by omega]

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

/-- A 128-bit store at offset `off` of owned bytes. -/
theorem sat_write128 {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) (off : Nat) (h : off + 16 ≤ bs.length) (w : BitVec 128) :
    m.canWrite (a + BitVec.ofNat 64 off) 16 = true ∧
    m.write128 (a + BitVec.ofNat 64 off) w ⊨ (a ↦ₛ splice bs off (leBytes 16 w)) ∗ F := by
  have h1 := sat_write64' hs off (by omega) (w.extractLsb' 0 64)
  have l1 : (splice bs off (unpack64 (w.extractLsb' 0 64))).length = bs.length :=
    splice_length _ _ _ (by simp; omega)
  have h2 := sat_write64' h1.2 (off + 8) (by omega) (w.extractLsb' 64 64)
  have h0 := sat_write64' hs (off + 8) (by omega) (w.extractLsb' 64 64)
  refine ⟨?_, ?_⟩
  · refine canWrite_of fun i hi => ?_
    have := sat_bytes_read hs (off + i) (by omega)
    rw [add_add_ofNat]; exact this.2.1
  · have e : splice (splice bs off (unpack64 (w.extractLsb' 0 64))) (off + 8)
        (unpack64 (w.extractLsb' 64 64)) = splice bs off (leBytes 16 w) := by
      rw [leBytes16_split]
      unfold splice
      simp only [unpack64_length, List.length_append]
      have lt : (bs.take off).length = off := by simp; omega
      have l2 : (bs.take off ++ unpack64 (w.extractLsb' 0 64)).length = off + 8 := by
        rw [List.length_append, lt, unpack64_length]
      rw [List.take_left' l2, show off + 8 + 8 = off + 16 by omega, List.drop_append,
        List.drop_of_length_le (show (bs.take off ++ unpack64 (w.extractLsb' 0 64)).length ≤ off + 16
          by omega), l2, List.nil_append, List.drop_drop,
        show off + 8 + (off + 16 - (off + 8)) = off + (8 + 8) by omega]
      simp only [List.append_assoc]
    rw [← e]
    simp only [Memory.write128, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat]
    exact h2.2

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

theorem memcpy_hook {ex : String → Option (State → State)} (h : HooksOk ex) :
    HookSat ex "memcpy" cryptoMemcpySpec := h.1
theorem memset_hook {ex : String → Option (State → State)} (h : HooksOk ex) :
    HookSat ex "memset" cryptoMemsetSpec := h.2.2

theorem memcpy_mem : "memcpy" ∈ opensslDebianAesGcmAllText.externs := by rw [text_externs]; decide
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

/-- `EOR Vd.16B, Vn.16B, Vm.16B`. -/
theorem ex_veor (d n k : BitVec 5) :
    execInstWithSvc svc (.simdThreeSame true true 0#2 k 3#5 n d) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (upd v d (v n ^^^ v k)) := by
  rw [← mkS_advancePC, ← mkS_writeV]; rfl

/-! ## Loads and stores of vector registers

`LD1`/`ST1` of 1–4 `Q` registers, without and with post-increment by the transfer size
(`rm = 31`), and `LDR`/`STR`/`LDP`/`STP` of `Q` registers. -/

theorem ex_ldrq_off (t n : BitVec 5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hc : m.canRead (r n + off) 16 = true) :
    execInstWithSvc svc (.ldrSimd .Q128 t (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (upd v t (m.read128 (r n + off))) := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, AddrMode.baseReg,
    Memory.readSimdSized, hn, hc]

theorem ex_strq_off (t n : BitVec 5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hc : m.canWrite (r n + off) 16 = true) :
    execInstWithSvc svc (.strSimd .Q128 t (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write128 (r n + off) (v t)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, AddrMode.baseReg,
    Memory.writeSimdSized, hn, hc]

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
/-! Byte-string GHASH facts used by the representation `gcmRep`. -/

namespace AesGcmAll128

open AesGcmDebian AesGcmDebianAll Sp80038D Fips197

theorem chunks16_append (a b : List (BitVec 8)) (n : Nat) (ha : a.length = 16 * n) :
    chunks16 (a ++ b) = chunks16 a ++ chunks16 b := by
  unfold chunks16
  have h1 : ((a ++ b).length + 15) / 16 = n + (b.length + 15) / 16 := by
    simp [ha]; omega
  have h2 : (a.length + 15) / 16 = n := by omega
  rw [h1, h2, List.range_add, List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro i hi
    have hi : i < n := List.mem_range.mp hi
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length]
    simp [ha]; omega
  · apply List.map_congr_left
    intro i _
    simp only [Function.comp]
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
    congr 2
    omega

theorem blockOfBytes_bytesOfBlock (y : BitVec 128) : blockOfBytes (bytesOfBlock y) = y := by
  have h : bytesOfBlock y = [y.extractLsb' 120 8, y.extractLsb' 112 8, y.extractLsb' 104 8,
      y.extractLsb' 96 8, y.extractLsb' 88 8, y.extractLsb' 80 8, y.extractLsb' 72 8,
      y.extractLsb' 64 8, y.extractLsb' 56 8, y.extractLsb' 48 8, y.extractLsb' 40 8,
      y.extractLsb' 32 8, y.extractLsb' 24 8, y.extractLsb' 16 8, y.extractLsb' 8 8,
      y.extractLsb' 0 8] := rfl
  rw [h]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [blockOfBytes, List.foldl_cons, List.foldl_nil, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

/-- Continuing GHASH from the hash of whole blocks `P` over `t` is the hash of `P ++ t`. -/
theorem ghashFrom_ghashBytes (H : BitVec 128) (P t : List (BitVec 8)) (hP : P.length % 16 = 0) :
    ghashFrom H (bytesOfBlock (ghashBytes H P)) t = bytesOfBlock (ghashBytes H (P ++ t)) := by
  have e : ghashFrom H (bytesOfBlock (ghashBytes H P)) t =
      bytesOfBlock (((chunks16 t).map blockOfBytes).foldl (fun Y c => Sp80038D.mul (Y ^^^ c) H)
        (blockOfBytes (bytesOfBlock (ghashBytes H P)))) := rfl
  rw [e, blockOfBytes_bytesOfBlock]
  unfold ghashBytes ghash
  rw [chunks16_append P t (P.length / 16) (by omega), List.map_append, List.foldl_append]

theorem zeroPad16_length_mod (A : List (BitVec 8)) : (zeroPad16 A).length % 16 = 0 := by
  simp only [zeroPad16, List.length_append, List.length_replicate]; omega

end AesGcmAll128

end
end

section
section
/-! # Shared helpers: extra instruction lemmas, stack words, context fields, returning -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAll128.B

open AesGcmDebian hiding publicOk internalOk withData EnvOk armv8GcmSpec CryptGhost gcmAadLateSpec gcmAadLongSpec gcmAadSpec gcmCryptLongSpec gcmCryptSpec gcmCtx gcmCtxV gcmFinishBadSpec gcmFinishSpec gcmInitSpec GcmOk GcmRep gcmSetivSpec gcmTagSpec GcmView gotDirect HooksOk hwGcmSpec MresOk ViewStep
open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw

/-! ## Instruction lemmas -/

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_mov32 (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W32 .ORR (.gpr d) .xzr (.gpr n) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (((r n).truncate 32).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalLogical, State.readReg, State.readReg32, State.writeReg, shiftVal,
    shift32, hd, hn]

theorem ex_and32 (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (mask : BitVec 64) :
    execInstWithSvc svc (.logicalImm .W32 .AND (.gpr d) (.gpr n) mask) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64)
        (upd r d (((r n).truncate 32 &&& mask.truncate 32).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalLogical, State.readReg, State.readReg32, State.writeReg, hd, hn,
    BitVec.setWidth_and]

theorem awc32_add (x y : BitVec 32) : (AddWithCarry32 x y false).1 = x + y := by
  apply BitVec.eq_of_toNat_eq
  simp [AddWithCarry32, BitVec.toNat_setWidth]
  omega

theorem awc32_sub (x y : BitVec 32) : (AddWithCarry32 x (~~~y) true).1 = x - y := by
  simp only [AddWithCarry32, if_true]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have hx := x.isLt; have hy := y.isLt
  omega

theorem ex_add32_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W32 .ADD (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64)
        (upd r d (((r n).truncate 32 + imm.zeroExtend 32).zeroExtend 64)) sp ps m v := by
  have e : (imm.zeroExtend 64).truncate 32 = imm.zeroExtend 32 := by
    apply BitVec.eq_of_toNat_eq; have := imm.isLt; simp <;> omega
  simp [execInstWithSvc, evalAddSub, State.readReg, State.readReg32, State.writeReg, awc32_add, e,
    hd, hn]

theorem ex_cmp32_imm (n : BitVec 5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W32 .SUBS .xzr (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp
        (AddWithCarry32 ((r n).truncate 32) (~~~((imm.zeroExtend 64).truncate 32)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.readReg32, State.writeReg, hn]

theorem ex_sub32 (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W32 .SUB (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64)
        (upd r d (((r n).truncate 32 - (r k).truncate 32).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.readReg32, State.writeReg, shiftVal,
    shift32, awc32_sub, hd, hn, hk]

theorem ex_add_uxtw (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubExt .W64 .ADD (.gpr d) (.gpr n) (.gpr k) .UXTW 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n + ((r k).truncate 32).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, extendVal, awc_false_fst, hd,
    hn, hk]

theorem ex_movn32 (d : BitVec 5) (hd : d ≠ 31#5) :
    execInstWithSvc svc (.moveWide .W32 .MOVN (.gpr d) 0x0000#16 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d 0xffffffff#64) sp ps m v := by
  simp [execInstWithSvc, State.writeReg, hd]

theorem ex_cbnz32' (t : BitVec 5) (ht : t ≠ 31#5) (off : BitVec 64) :
    execInstWithSvc svc (.cbz .W32 true (.gpr t) off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if (r t).truncate 32 = 0#32 then pc + 4#64 else pc + off) r sp ps m v := by
  have e : (((r t).truncate 32).zeroExtend 64 = 0#64) ↔ (r t).truncate 32 = 0#32 := by
    constructor
    · intro h; apply BitVec.eq_of_toNat_eq
      have := congrArg BitVec.toNat h
      simp at this ⊢
      omega
    · intro h; rw [h]; rfl
  simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth] at e ⊢
  by_cases h : (r t).setWidth 32 = 0#32 <;>
    simp [execInstWithSvc, State.readReg, State.readReg32, ht, h, e]

theorem ex_ccmp_imm (n : BitVec 5) (hn : n ≠ 31#5) (imm : BitVec 5) (nzcv : BitVec 4) :
    execInstWithSvc svc (.condCompareImm .W64 true (.gpr n) imm nzcv .NE)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp
        (if ConditionHolds .NE ps then (AddWithCarry64 (r n) (~~~(imm.zeroExtend 64)) true).2
          else PState.ofBits4 nzcv) m v := by
  cases h : ConditionHolds .NE ps <;>
    simp [execInstWithSvc, h, evalAddSub, State.readReg, hn, State.setPState, mkS,
      State.advancePC, State.readReg64, RegFile.read]

theorem ex_ubfm_lsl3 (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.bitfield .W64 .UBFM (.gpr d) (.gpr n) 61 60) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n <<< 3)) sp ps m v := by
  rw [ex_bitfield _ _ _ hd hn]
  have key : (r n &&& 2305843009213693951#64) <<< 3 = r n <<< 3 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    interval_cases i <;> simp
  have : evalBitfield .W64 .UBFM (r d) (r n) 61 60 = r n <<< 3 := by
    simp [evalBitfield, key]
  rw [this]

theorem ex_rev (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.dataProc1 .W64 .REV (.gpr d) (.gpr n)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (Arm64.rev64 (r n))) sp ps m v := by
  simp [execInstWithSvc, State.readReg, State.writeReg, hd, hn]

theorem ex_ldrw (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hr : m.canRead (r n + off) 4 = true) :
    execInstWithSvc svc (.ldr .W32 .W32 false (.gpr t) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r t ((m.read32 (r n + off)).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ht, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_str_regx (t n k : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    (hw : m.canWrite (r n + r k) 8 = true) :
    execInstWithSvc svc (.str .X64 (.gpr t) (.RegOffset (.gpr n) (.gpr k) .UXTX 0))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write64 (r n + r k) (r t)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, extendVal, hw, ht, hn,
    hk, Memory.writeSized, AddrMode.baseReg]

end exec

/-! ## Words in owned memory (stack saves) -/

/-- The bytes of a list of 64-bit words. -/
def words (ws : List (BitVec 64)) : List (BitVec 8) := ws.flatMap unpack64

theorem words_cons (w : BitVec 64) (ws : List (BitVec 64)) :
    words (w :: ws) = unpack64 w ++ words ws := rfl

theorem words_length : ∀ ws : List (BitVec 64), (words ws).length = 8 * ws.length
  | [] => rfl
  | w :: ws => by
    rw [words_cons, List.length_append, unpack64_length, words_length ws, List.length_cons]; omega

theorem words_split : ∀ (ws : List (BitVec 64)) (i : Nat) (hi : i < ws.length),
    words ws = words (ws.take i) ++ (unpack64 ws[i] ++ words (ws.drop (i + 1))) := by
  intro ws i hi
  have e : ws = ws.take i ++ (ws[i] :: ws.drop (i + 1)) := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  conv => lhs; rw [e]
  simp only [words, List.flatMap_append, List.flatMap_cons]

theorem words_cell (a : BitVec 64) (ws : List (BitVec 64)) (i : Nat) (hi : i < ws.length) :
    (a ↦ₛ words ws) = ((a + BitVec.ofNat 64 (8 * i)) ↦₆₄ ws[i]) ∗
      ((a ↦ₛ words (ws.take i)) ∗
        ((a + BitVec.ofNat 64 (8 * i + 8)) ↦ₛ words (ws.drop (i + 1)))) := by
  have l : (words (ws.take i)).length = 8 * i := by
    rw [words_length, List.length_take]; omega
  conv => lhs; rw [words_split ws i hi]
  rw [pointsToBytes_append, pointsToBytes_append, l, unpack64_length, add_add_ofNat,
    pointsTo64_eq_bytes]
  ac_rfl

theorem words_read {m : Memory} {a : BitVec 64} {ws : List (BitVec 64)} {F : SepProp}
    (h : m ⊨ (a ↦ₛ words ws) ∗ F) (i : Nat) (hi : i < ws.length) :
    m.canRead (a + BitVec.ofNat 64 (8 * i)) 8 = true ∧
      m.read64 (a + BitVec.ofNat 64 (8 * i)) = ws[i] := by
  rw [words_cell a ws i hi, sepConj_assoc] at h
  exact ⟨(sat64_read h).2.1, (sat64_read h).1⟩

theorem words_write {m : Memory} {a : BitVec 64} {ws : List (BitVec 64)} {F : SepProp}
    (h : m ⊨ (a ↦ₛ words ws) ∗ F) (i : Nat) (hi : i < ws.length) (w : BitVec 64) :
    m.canWrite (a + BitVec.ofNat 64 (8 * i)) 8 = true ∧
      (m.write64 (a + BitVec.ofNat 64 (8 * i)) w ⊨ (a ↦ₛ words (ws.set i w)) ∗ F) := by
  have hi' : i < (ws.set i w).length := by simpa using hi
  rw [words_cell a ws i hi, sepConj_assoc] at h
  refine ⟨(sat64_read h).2.2, ?_⟩
  rw [words_cell a (ws.set i w) i hi', List.getElem_set_self, List.take_set_of_le (Nat.le_refl i),
    List.drop_set_of_lt (by omega), sepConj_assoc]
  exact sat64_write h w

theorem eight_bytes (l : List (BitVec 8)) (hl : l.length = 8) : ∃ v : BitVec 64, unpack64 v = l := by
  match l, hl with
  | [b0, b1, b2, b3, b4, b5, b6, b7], _ =>
    refine ⟨b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0, ?_⟩
    simp only [unpack64, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
      interval_cases i <;> simp

theorem words_of_bytes : ∀ (n : Nat) (bs : List (BitVec 8)), bs.length = 8 * n →
    ∃ ws : List (BitVec 64), ws.length = n ∧ words ws = bs
  | 0, bs, h => ⟨[], rfl, by
      have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [this]; rfl⟩
  | n + 1, bs, h => by
    obtain ⟨w, hw⟩ := eight_bytes (bs.take 8) (by simp; omega)
    obtain ⟨ws, hl, hws⟩ := words_of_bytes n (bs.drop 8) (by simp; omega)
    exact ⟨w :: ws, by simp [hl], by rw [words_cons, hw, hws, List.take_append_drop]⟩

/-- A region of `8 n` bytes is `n` words. -/
theorem sat_words {m : Memory} {a : BitVec 64} {n : Nat} {F : SepProp}
    (h : m ⊨ memRegion a (8 * n) ∗ F) (hn : 8 * n < 2 ^ 64) :
    ∃ ws : List (BitVec 64), ws.length = n ∧ (m ⊨ (a ↦ₛ words ws) ∗ F) := by
  have h2 := sat_sep_mono h (memRegion_entails_bytes a (8 * n) hn)
  rw [sepExists_sepConj, sat_sepExists] at h2
  obtain ⟨bs, h2⟩ := h2
  rw [sepConj_assoc, sat_pure_sep] at h2
  obtain ⟨ws, hl, hw⟩ := words_of_bytes n bs h2.1
  exact ⟨ws, hl, by rw [hw]; exact h2.2⟩

theorem words_region (a : BitVec 64) (ws : List (BitVec 64)) :
    (a ↦ₛ words ws) ⊢ memRegion a (8 * ws.length) := by
  have := bytes_entails_memRegion a (words ws)
  rwa [words_length] at this

/-! ## Fields of the context -/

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

theorem read32_uAt {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 4 ≤ bs.length) :
    (m.read32 (a + BitVec.ofNat 64 off)).toNat = uAt 4 bs off := by
  have e : ∀ j < 4, (bs.getD (off + j) 0).toNat =
      (m.read32 (a + BitVec.ofNat 64 off)).toNat / 2 ^ (8 * j) % 256 := by
    intro j hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
      ← read32_of h off hn j hj, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have hlt := (m.read32 (a + BitVec.ofNat 64 off)).isLt
  simp only [uAt, List.range, List.range.loop, List.foldr_cons, List.foldr_nil]
  rw [e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega)]
  simp only [Nat.reduceMul, Nat.reducePow]
  omega

theorem read64_fn {m : Memory} {a q : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 8 ≤ bs.length) (hu : uAt 8 bs off = q.toNat) :
    m.read64 (a + BitVec.ofNat 64 off) = q := by
  apply BitVec.eq_of_toNat_eq
  rw [read64_uAt h off hn, hu]

/-! ## Slices of the context -/

/-- The `n` bytes of `bs` at offset `off`. -/
abbrev sl (bs : List (BitVec 8)) (off n : Nat) : List (BitVec 8) := (bs.drop off).take n

theorem sl_length (bs : List (BitVec 8)) (off n : Nat) (h : off + n ≤ bs.length) :
    (sl bs off n).length = n := by
  simp [sl]; omega

theorem sl_getElem? (bs : List (BitVec 8)) (off n i : Nat) :
    (sl bs off n)[i]? = if i < n then bs[off + i]? else none := by
  simp [sl, List.getElem?_take, List.getElem?_drop]

theorem splice_getElem? (bs new : List (BitVec 8)) (off i : Nat) (h : off ≤ bs.length) :
    (splice bs off new)[i]? =
      if i < off then bs[i]? else if i < off + new.length then new[i - off]? else bs[i]? := by
  have l1 : (bs.take off).length = off := by simp; omega
  unfold splice
  rw [List.getElem?_append, List.getElem?_append, List.length_append, l1]
  by_cases h1 : i < off
  · rw [if_pos (show i < off + new.length by omega), if_pos h1, if_pos h1, List.getElem?_take,
      if_pos h1]
  · by_cases h2 : i < off + new.length
    · rw [if_pos h2, if_neg h1, if_neg h1, if_pos h2]
    · rw [if_neg h2, if_neg h1, if_neg h2, List.getElem?_drop]
      congr 1; omega

/-- A slice disjoint from a store is unchanged. -/
theorem sl_splice_ne (bs new : List (BitVec 8)) (off a n : Nat) (h : off + new.length ≤ bs.length)
    (hd : a + n ≤ off ∨ off + new.length ≤ a) : sl (splice bs off new) a n = sl bs a n := by
  apply List.ext_getElem?
  intro i
  rw [sl_getElem?, sl_getElem?]
  by_cases hi : i < n
  · rw [if_pos hi, if_pos hi, splice_getElem? _ _ _ _ (by omega)]
    rcases hd with hd | hd
    · rw [if_pos (by omega)]
    · rw [if_neg (by omega), if_neg (by omega)]
  · rw [if_neg hi, if_neg hi]

/-- The slice just stored. -/
theorem sl_splice_same (bs new : List (BitVec 8)) (off n : Nat) (h : off + new.length ≤ bs.length)
    (hn : new.length = n) : sl (splice bs off new) off n = new := by
  apply List.ext_getElem?
  intro i
  rw [sl_getElem?]
  by_cases hi : i < n
  · rw [if_pos hi, splice_getElem? _ _ _ _ (by omega), if_neg (by omega), if_pos (by omega)]
    congr 1; omega
  · rw [if_neg hi, List.getElem?_eq_none (by omega)]

theorem sl_sl (bs : List (BitVec 8)) (a n b k : Nat) (h : b + k ≤ n) :
    sl (sl bs a n) b k = sl bs (a + b) k := by
  apply List.ext_getElem?
  intro i
  simp only [sl_getElem?]
  by_cases hi : i < k
  · simp only [if_pos hi]
    rw [if_pos (by omega), Nat.add_assoc]
  · simp only [if_neg hi]

theorem sl_append_sl (bs : List (BitVec 8)) (a n k : Nat) :
    sl bs a (n + k) = sl bs a n ++ sl bs (a + n) k := by
  simp only [sl]
  rw [List.take_add, List.drop_drop]

theorem uAt_sl (n : Nat) (bs : List (BitVec 8)) (off k : Nat) (hk : n ≤ k) :
    uAt n (sl bs off k) 0 = uAt n bs off := by
  have : ∀ i, i < n → (sl bs off k).getD (0 + i) 0 = bs.getD (off + i) 0 := by
    intro i hi
    simp only [Nat.zero_add, List.getD_eq_getElem?_getD, sl_getElem?,
      if_pos (show i < k by omega)]
  unfold uAt
  suffices ∀ l : List Nat, (∀ i ∈ l, i < n) →
      l.foldr (fun i acc => acc * 256 + ((sl bs off k).getD (0 + i) 0).toNat) 0 =
      l.foldr (fun i acc => acc * 256 + (bs.getD (off + i) 0).toNat) 0 from
    this _ (fun i hi => List.mem_range.mp hi)
  intro l
  induction l with
  | nil => intro _; rfl
  | cons c l ih =>
    intro hl
    simp only [List.foldr_cons]
    rw [ih (fun i hi => hl i (List.mem_cons_of_mem _ hi)), this c (hl c (by simp))]

theorem uAt_of_sl (n : Nat) (a b : List (BitVec 8)) (off k : Nat) (hk : n ≤ k)
    (h : sl a off k = sl b off k) : uAt n a off = uAt n b off := by
  rw [← uAt_sl n a off k hk, h, uAt_sl n b off k hk]

/-! ## Borrowing a slice -/

/-- Owned bytes `bs` at `a` without the `n` bytes at offset `off`. -/
def hole (a : BitVec 64) (bs : List (BitVec 8)) (off n : Nat) : SepProp :=
  (a ↦ₛ bs.take off) ∗ ((a + BitVec.ofNat 64 (off + n)) ↦ₛ bs.drop (off + n))

theorem carve (a : BitVec 64) (bs : List (BitVec 8)) (off n : Nat) (h : off + n ≤ bs.length) :
    (a ↦ₛ bs) = ((a + BitVec.ofNat 64 off) ↦ₛ sl bs off n) ∗ hole a bs off n := by
  unfold hole sl
  rw [pointsToBytes_split a bs off (by omega),
    pointsToBytes_split _ (bs.drop off) n (by simp; omega), List.drop_drop, add_add_ofNat]
  ac_rfl

theorem uncarve (a : BitVec 64) (bs new : List (BitVec 8)) (off n : Nat) (h : off + n ≤ bs.length)
    (hn : new.length = n) :
    ((a + BitVec.ofNat 64 off) ↦ₛ new) ∗ hole a bs off n = (a ↦ₛ splice bs off new) := by
  have l1 : (bs.take off).length = off := by rw [List.length_take]; omega
  unfold splice hole
  rw [hn, List.append_assoc, pointsToBytes_append, pointsToBytes_append, l1, hn, add_add_ofNat]
  ac_rfl

/-- Two disjoint slices of owned bytes, the first before the second. -/
theorem carve2 (a : BitVec 64) (bs : List (BitVec 8)) (o1 n1 o2 n2 : Nat) (h12 : o1 + n1 ≤ o2)
    (h : o2 + n2 ≤ bs.length) :
    ∃ G : SepProp,
      (a ↦ₛ bs) = ((a + BitVec.ofNat 64 o1) ↦ₛ sl bs o1 n1) ∗
        ((a + BitVec.ofNat 64 o2) ↦ₛ sl bs o2 n2) ∗ G ∧
      ∀ new : List (BitVec 8), new.length = n1 →
        (a ↦ₛ splice bs o1 new) = ((a + BitVec.ofNat 64 o1) ↦ₛ new) ∗
          ((a + BitVec.ofNat 64 o2) ↦ₛ sl bs o2 n2) ∗ G := by
  refine ⟨(a ↦ₛ bs.take o1) ∗ ((a + BitVec.ofNat 64 (o1 + n1)) ↦ₛ sl bs (o1 + n1) (o2 - (o1 + n1))) ∗
    ((a + BitVec.ofNat 64 (o2 + n2)) ↦ₛ bs.drop (o2 + n2)), ?_, ?_⟩
  all_goals
    have tail : ((a + BitVec.ofNat 64 (o1 + n1)) ↦ₛ bs.drop (o1 + n1)) =
        ((a + BitVec.ofNat 64 (o1 + n1)) ↦ₛ sl bs (o1 + n1) (o2 - (o1 + n1))) ∗
        ((a + BitVec.ofNat 64 o2) ↦ₛ sl bs o2 n2) ∗
        ((a + BitVec.ofNat 64 (o2 + n2)) ↦ₛ bs.drop (o2 + n2)) := by
      rw [pointsToBytes_split _ (bs.drop (o1 + n1)) (o2 - (o1 + n1)) (by simp; omega),
        List.drop_drop, add_add_ofNat, show o1 + n1 + (o2 - (o1 + n1)) = o2 by omega,
        pointsToBytes_split _ (bs.drop o2) n2 (by simp; omega), List.drop_drop, add_add_ofNat]
  · rw [carve a bs o1 n1 (by omega)]
    unfold hole
    rw [tail]; ac_rfl
  · intro new hn
    rw [← uncarve a bs new o1 n1 (by omega) hn]
    unfold hole
    rw [tail]; ac_rfl

/-! ## Stores to the context -/

/-! ## Returning -/

/-- A tail-called function that returned to the caller's return address, with the caller's
registers restored, ends the contract. -/
theorem done_of_ret {α : Type} {pl : Placement} {spec : Spec α} {x : α} {R : SepProp}
    {s0 sf : State} {p : Program} {r : BitVec 5 → BitVec 64} {sp : BitVec 64}
    {v : BitVec 5 → BitVec 128} (h : Ret p r sp v sf) (h30 : r 30#5 = s0.regs.regs 30#5)
    (hsp : sp = s0.sp)
    (hr : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → r k = s0.regs.regs k)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (v k).truncate 64 = (s0.vregs.regs k).truncate 64)
    (hpost : sf.mem ⊨ spec.post x s0 sf ∗ roData pl ∗ R) :
    Done pl spec x R s0 sf := by
  have e : sf = mkS sf sf.pc sf.regs.regs sf.sp sf.pstate sf.mem sf.vregs.regs := rfl
  rw [e]
  refine done_of_mkS h.running (by rw [h.pc, h30]) (by rw [h.sp, hsp])
    (fun k h1 h2 => (h.kept k h1 h2).trans (hr k h1 h2))
    (fun k h1 h2 => (h.vkept k h1 h2).trans (hv k h1 h2)) ?_
  rw [← e]; exact hpost

end AesGcmAll128.B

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

theorem Bnd_exists {α : Type} {P : α → SepProp} (hp : ∀ x, Bnd (P x)) : Bnd (∃∗ x, P x) := by
  intro h hh
  obtain ⟨x, hx⟩ := SepProp.holds_sepExists_iff.mp hh
  exact hp x h hx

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


theorem Bnd_memRegion' (a : BitVec 64) (n : Nat) (h : 0 < n → UserSpace.Range a n) :
    Bnd (memRegion a n) := by
  by_cases hn : n = 0
  · subst hn
    intro x hx
    obtain ⟨m, hm⟩ := SepProp.holds_sepExists_iff.mp hx
    have hr : x = regionHeap a 0 m := hm
    intro y hy
    rcases hy with hy | hy <;> rw [hr] at hy <;> simp [regionHeap, InRegion] at hy
  · exact Bnd_memRegion a n (h (by omega))

theorem Bnd_bytes' : ∀ (bs : List (BitVec 8)) (a : BitVec 64),
    (0 < bs.length → UserSpace.Range a bs.length) → Bnd (a ↦ₛ bs)
  | [], a, _ => by
    unfold pointsToBytes; exact Bnd_emp
  | b :: bs, a, h => Bnd_bytes _ a (h (by simp))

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

theorem rng_memRegion {a : BitVec 64} {n : Nat} {F : SepProp} {m : Memory}
    (h : m ⊨ UserSpace.within (memRegion a n) ∗ F) (hn : 0 < n) : UserSpace.Range a n := by
  have := sat_sep_mono h (AesGcmAllArm.memRegion_range a n)
  rw [sepConj_assoc, sat_pure_sep] at this
  exact this.1 hn

theorem rng_stack {s : State} {n : Nat} {F : SepProp} {m : Memory}
    (h : m ⊨ UserSpace.within (stackFrame s n) ∗ F) (hn : 0 < n) :
    UserSpace.Range (s.sp - BitVec.ofNat 64 n) n := rng_memRegion h hn

theorem within_pure {p : Prop} {R : SepProp} {m : Memory} (h : m ⊨ UserSpace.within ⌜p⌝ ∗ R) :
    p ∧ m ⊨ R := by
  have := unwithin h
  rw [sat_pure_sep] at this
  exact this

theorem within_exists {α : Type} {P : α → SepProp} {R : SepProp} {m : Memory}
    (h : m ⊨ UserSpace.within (∃∗ x, P x) ∗ R) : ∃ x, m ⊨ UserSpace.within (P x) ∗ R := by
  obtain ⟨h0, hh, hm⟩ := h
  obtain ⟨h₁, h₂, hd, rfl, ⟨hp, hok⟩, hf⟩ := SepProp.holds_sepConj_iff.mp hh
  obtain ⟨x, hx⟩ := SepProp.holds_sepExists_iff.mp hp
  exact ⟨x, _, SepProp.holds_sepConj_iff.mpr ⟨h₁, h₂, hd, rfl, ⟨hx, hok⟩, hf⟩, hm⟩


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


/-- `publicOk_ofW` for an internal function. -/
theorem internalOk_ofW {α : Type} {name : String} {spec : V2.Cpu → Placement → Spec α} (off : Nat)
    (hsym : lookup name opensslDebianAesGcmAllText.symbols = some off)
    (hmem : name ∈ opensslDebianAesGcmAllText.symbols.map Prod.fst)
    (h : ∀ (cpu : V2.Cpu) (pl : Placement) (ex : String → Option (State → State)), EnvOk pl ex →
      ∀ (x : α) (R : SepProp) (s0 : State), s0.pc = pl.base + BitVec.ofNat 64 off →
        s0.status = .Running →
        (s0.mem ⊨ UserSpace.within ((spec cpu pl).pre x s0 ∗ roData pl) ∗ R) →
        (s0.sp &&& 0b1111#64) = 0#64 → (P pl ex).CodeLoaded s0.mem →
        Reach cpu (P pl ex) s0 (Done pl (spec cpu pl) x R s0)) :
    internalOk name spec := by
  refine ⟨hmem, fun cpu pl ex hE => ?_⟩
  unfold V2.subroutine_ok
  intro x R s0 hpc hrun hpre hal
  unfold V2.reaches_outcome
  intro hCL
  obtain ⟨sf, hst, hr, hcc, hpost⟩ := h cpu pl ex hE x R s0 (by rw [hpc, fnAddr_of hsym]) hrun hpre
    (by simpa [State.spAligned] using hal) hCL
  exact ⟨sf, hst, Or.inl ⟨hr, hcc, Satisfies.of_eq hpost
    (by simp only [UserSpace.Spec.within, withData, sepConj_assoc])⟩⟩


theorem Bnd_pure_sep {p : Prop} {Q : SepProp} (h : p → Bnd Q) : Bnd (⌜p⌝ ∗ Q) := by
  intro x hx
  obtain ⟨h₁, h₂, hd, rfl, hp, hq⟩ := SepProp.holds_sepConj_iff.mp hx
  have e1 : h₁ = Heap.empty := hp.1
  rw [e1, Heap.union_empty_left]
  exact h hp.2 _ hq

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

/-! ## Register operations on byte lists -/

end AesGcmDebianAll.V8Key

end
end

section
section
/-! # The calls through the context: GHASH functions and the block function, for every configuration

`call_gmult`, `call_ghash` and `call_block` call the function whose address the context holds
(`ctx->funcs.gmult`, `ctx->funcs.ghash`, `ctx->block`), given as the address `tgt` of the function the
configuration `cfg` selects (`GhashRep`, `gcmRepAll`), and return the effect on the context bytes `cb`.
Each needs the `UserSpace.Range` of the context and `Bnd (roData pl)` (`B_Within`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAll128.B

open AesGcmDebian hiding publicOk internalOk withData EnvOk armv8GcmSpec CryptGhost gcmAadLateSpec gcmAadLongSpec gcmAadSpec gcmCryptLongSpec gcmCryptSpec gcmCtx gcmCtxV gcmFinishBadSpec gcmFinishSpec gcmInitSpec GcmOk GcmRep gcmSetivSpec gcmTagSpec GcmView gotDirect HooksOk hwGcmSpec MresOk ViewStep
open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw Sp80038D Fips197

/-- The number of `Htable` bytes at offset 96 of the context for the GHASH implementation. -/
def htLen (pm : Bool) : Nat := if pm then 192 else 256

/-- The `Htable` bytes at offset 96 for the GHASH implementation. -/
def htab (pm : Bool) (H : BitVec 128) : List (BitVec 8) := if pm then htable H else htable4 H

theorem htab_length (pm : Bool) (H : BitVec 128) : (htab pm H).length = htLen pm := by
  cases pm <;> rfl

theorem bytesOfBlock_length (y : BitVec 128) : (bytesOfBlock y).length = 16 := by
  simp [bytesOfBlock]

theorem ghashFrom_length (H : BitVec 128) (a b : List (BitVec 8)) : (ghashFrom H a b).length = 16 :=
  bytesOfBlock_length _

/-- The name of the GHASH multiply for the implementation. -/
def gmultName (pm : Bool) : String :=
  if pm then "gcm_gmult_v8" else "gcm_gmult_4bit [libcrypto_lib_gcm128]"

/-- The name of the GHASH update for the implementation. -/
def ghashName (pm : Bool) : String :=
  if pm then "gcm_ghash_v8" else "gcm_ghash_4bit [libcrypto_lib_gcm128]"

theorem fn_gmult_v8 (pl : Placement) :
    opensslDebianAesGcmAllLib.fnAddr pl "gcm_gmult_v8" = pl.base + BitVec.ofNat 64 0x37b0 :=
  fnAddr_of (by unfold opensslDebianAesGcmAllText; decide +kernel)
theorem fn_ghash_v8 (pl : Placement) :
    opensslDebianAesGcmAllLib.fnAddr pl "gcm_ghash_v8" = pl.base + BitVec.ofNat 64 0x3820 :=
  fnAddr_of (by unfold opensslDebianAesGcmAllText; decide +kernel)
theorem fn_gmult_4 (pl : Placement) :
    opensslDebianAesGcmAllLib.fnAddr pl "gcm_gmult_4bit [libcrypto_lib_gcm128]" =
      pl.base + BitVec.ofNat 64 0xe340 :=
  fnAddr_of (by unfold opensslDebianAesGcmAllText; decide +kernel)
theorem fn_ghash_4 (pl : Placement) :
    opensslDebianAesGcmAllLib.fnAddr pl "gcm_ghash_4bit [libcrypto_lib_gcm128]" =
      pl.base + BitVec.ofNat 64 0xe440 :=
  fnAddr_of (by unfold opensslDebianAesGcmAllText; decide +kernel)


section
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)} {sb : State}
  {tgt : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
  {v : BitVec 5 → BitVec 128} {Q : State → Prop} {c : BitVec 64} {cb : List (BitVec 8)}
  {F : SepProp}

theorem steps_cl' {p : Program} {s : State} {sf : State} (h : V2.Steps V2.isa cpu p s sf)
    (hL : p.CodeLoaded s.mem) : p.CodeLoaded sf.mem := AesGcmAllGcm128Frozen.steps_cl h p hL

/-- `gmult(ctx + 64, ctx + 96)` through `ctx->funcs.gmult`: for the GHASH implementation `pm`. -/
theorem call_gmult (hE : EnvOk pl ex) {pm : Bool} (hcpu : pm = true → ReqPmull cpu) {H : BitVec 128}
    (htgt : tgt = opensslDebianAesGcmAllLib.fnAddr pl (gmultName pm))
    (h0 : r 0#5 = c + 64#64) (h1 : r 1#5 = c + 96#64) (hrun : sb.status = .Running)
    (hal : sp &&& 0b1111#64 = 0#64) (hCL : (P pl ex).CodeLoaded m) (hcb : cb.length = 448)
    (ht : sl cb 96 (htLen pm) = htab pm H)
    (hrc : UserSpace.Range c 448) (hro : Bnd (roData pl))
    (hm : m ⊨ (c ↦ₛ cb) ∗ roData pl ∗ F)
    (hc : ∀ sf : State, Ret (P pl ex) r sp v sf →
      (sf.mem ⊨ (c ↦ₛ splice cb 64 (bytesOfBlock (mul (blockOfBytes (sl cb 64 16)) H))) ∗
        roData pl ∗ F) → Reach cpu (P pl ex) sf Q) :
    Reach cpu (P pl ex) (mkS sb tgt r sp ps m v) Q := by
  have hL : 96 + htLen pm ≤ 448 := by cases pm <;> decide
  obtain ⟨G, e1, e2⟩ := carve2 c cb 64 16 96 (htLen pm) (by omega) (by omega)
  have hxl : (sl cb 64 16).length = 16 := sl_length _ _ _ (by omega)
  have e0 : (mkS sb tgt r sp ps m v).readReg64 .x0 = c + 64#64 := h0
  have e1' : (mkS sb tgt r sp ps m v).readReg64 .x1 = c + 96#64 := h1
  have r64 : UserSpace.Range (c + 64#64) 16 := Range_add_ofNat hrc (o := 64) (by omega)
  have r96 : UserSpace.Range (c + 96#64) (htLen pm) := Range_add_ofNat hrc (o := 96) (by omega)
  have hpc : ∀ sf : State, V2.Steps V2.isa cpu (P pl ex) (mkS sb tgt r sp ps m v) sf →
      (P pl ex).CodeLoaded sf.mem := fun sf h => steps_cl' h hCL
  cases pm with
  | true =>
    have hrq := hcpu rfl
    have ht' : sl cb 96 (htLen true) = htable H := by simpa [htab] using ht
    refine call_internal (cpu := cpu) (false, H, sl cb 64 16) publicOk_gcm_gmult_v8.2 hE
      (off := 0x37b0) (by unfold opensslDebianAesGcmAllText; decide +kernel) (fun _ _ _ => rfl)
      (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (htgt.trans (fn_gmult_v8 pl)) (G ∗ F) hrun hal hCL hpc
      ?_ ?_
    · simp only [onCpu, withPure, gmultSpec, e0, e1', bytesIn, Bool.false_eq_true, if_false,
        sepConj_assoc]
      refine within_pre ?_ ?_
      · refine Bnd_sep (Bnd_pure _) (Bnd_sep (Bnd_pure _) (Bnd_sep (Bnd_bytes' _ _ fun _ => ?_)
          (Bnd_sep (Bnd_bytes' _ _ fun _ => ?_) hro)))
        · rw [hxl]; exact r64
        · rw [show (htable H).length = 192 from rfl]; exact r96
      · rw [sepConj_assoc, sat_pure_sep]
        refine ⟨hrq, ?_⟩
        rw [sepConj_assoc, sat_pure_sep]
        refine ⟨hxl, ?_⟩
        rw [e1, ht'] at hm
        exact Satisfies.of_eq hm (by ac_rfl)
    · intro sf hret hpost
      refine hc sf hret ?_
      simp only [onCpu, withPure, gmultSpec, e0, e1', bytesIn, Bool.false_eq_true, if_false,
        sepConj_assoc] at hpost
      rw [e2 _ (bytesOfBlock_length _), ht']
      exact Satisfies.of_eq hpost (by ac_rfl)
  | false =>
    have ht' : sl cb 96 (htLen false) = htable4 H := by simpa [htab] using ht
    refine call_internal (cpu := cpu) (false, H, sl cb 64 16) internalOk_gcm_gmult_4bit hE
      (off := 0xe340) (by unfold opensslDebianAesGcmAllText; decide +kernel) (fun _ _ _ => rfl)
      (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (htgt.trans (fn_gmult_4 pl)) (G ∗ F) hrun hal hCL hpc
      ?_ ?_
    · simp only [gmult4Spec, e0, e1', bytesIn, Bool.false_eq_true, if_false, sepConj_assoc]
      refine within_pre ?_ ?_
      · refine Bnd_sep (Bnd_pure _) (Bnd_sep (Bnd_bytes' _ _ fun _ => ?_)
          (Bnd_sep (Bnd_bytes' _ _ fun _ => ?_) hro))
        · rw [hxl]; exact r64
        · rw [show (htable4 H).length = 256 from rfl]; exact r96
      · rw [sepConj_assoc, sat_pure_sep]
        refine ⟨hxl, ?_⟩
        rw [e1, ht'] at hm
        exact Satisfies.of_eq hm (by ac_rfl)
    · intro sf hret hpost
      refine hc sf hret ?_
      simp only [gmult4Spec, e0, e1', bytesIn, Bool.false_eq_true, if_false, sepConj_assoc] at hpost
      rw [e2 _ (bytesOfBlock_length _), ht']
      exact Satisfies.of_eq hpost (by ac_rfl)

theorem ghash_split (c : BitVec 64) (cb HT : List (BitVec 8)) (n L : Nat) (hn : n ≤ 48)
    (hL : L ≤ 304) (hcb : cb.length = 448) (hHT : HT.length = L) (ht : sl cb 96 L = HT) :
    ((c + BitVec.ofNat 64 96) ↦ₛ sl cb 96 (304 + n)) =
      ((c + BitVec.ofNat 64 96) ↦ₛ HT) ∗
      ((c + BitVec.ofNat 64 (96 + L)) ↦ₛ sl cb (96 + L) (304 - L)) ∗
      ((c + BitVec.ofNat 64 400) ↦ₛ sl cb 400 n) := by
  have e1 : 304 + n = L + ((304 - L) + n) := by omega
  have e400 : 96 + L + (304 - L) = 400 := by omega
  rw [e1, sl_append_sl, sl_append_sl, ht, pointsToBytes_append, pointsToBytes_append, hHT,
    sl_length _ _ _ (by omega), add_add_ofNat, add_add_ofNat, e400]

/-- `ghash(ctx + 64, ctx + 96, ctx + 400, n)` through `ctx->funcs.ghash`. -/
theorem call_ghash (hE : EnvOk pl ex) {pm : Bool} (hcpu : pm = true → ReqPmull cpu) {H : BitVec 128}
    (n : Nat) (hn : 16 ≤ n) (hn2 : n ≤ 48) (hn3 : n % 16 = 0)
    (htgt : tgt = opensslDebianAesGcmAllLib.fnAddr pl (ghashName pm))
    (h0 : r 0#5 = c + 64#64) (h1 : r 1#5 = c + 96#64) (h2 : r 2#5 = c + 400#64)
    (h3 : (r 3#5).toNat = n) (hrun : sb.status = .Running)
    (hal : sp &&& 0b1111#64 = 0#64) (hCL : (P pl ex).CodeLoaded m) (hcb : cb.length = 448)
    (ht : sl cb 96 (htLen pm) = htab pm H)
    (hrc : UserSpace.Range c 448) (hro : Bnd (roData pl))
    (hm : m ⊨ (c ↦ₛ cb) ∗ roData pl ∗ F)
    (hc : ∀ sf : State, Ret (P pl ex) r sp v sf →
      (sf.mem ⊨ (c ↦ₛ splice cb 64 (ghashFrom H (sl cb 64 16) (sl cb 400 n))) ∗
        roData pl ∗ F) → Reach cpu (P pl ex) sf Q) :
    Reach cpu (P pl ex) (mkS sb tgt r sp ps m v) Q := by
  have hL : htLen pm ≤ 304 := by cases pm <;> decide
  obtain ⟨G, e1, e2⟩ := carve2 c cb 64 16 96 (304 + n) (by omega) (by omega)
  have hxl : (sl cb 64 16).length = 16 := sl_length _ _ _ (by omega)
  have hml : (sl cb 400 n).length = n := sl_length _ _ _ (by omega)
  have split := ghash_split c cb (htab pm H) n (htLen pm) hn2 hL hcb (htab_length pm H) ht
  have e0 : (mkS sb tgt r sp ps m v).readReg64 .x0 = c + 64#64 := h0
  have e1' : (mkS sb tgt r sp ps m v).readReg64 .x1 = c + 96#64 := h1
  have e2' : (mkS sb tgt r sp ps m v).readReg64 .x2 = c + 400#64 := h2
  have e3' : (mkS sb tgt r sp ps m v).readReg64 .x3 = r 3#5 := rfl
  have r64 : UserSpace.Range (c + 64#64) 16 := Range_add_ofNat hrc (o := 64) (by omega)
  have r96 : UserSpace.Range (c + 96#64) (htLen pm) :=
    Range_add_ofNat hrc (o := 96) (by omega)
  have r400 : UserSpace.Range (c + 400#64) n := Range_add_ofNat hrc (o := 400) (by omega)
  have hpc : ∀ sf : State, V2.Steps V2.isa cpu (P pl ex) (mkS sb tgt r sp ps m v) sf →
      (P pl ex).CodeLoaded sf.mem := fun sf h => steps_cl' h hCL
  have hlen : (r 3#5).toNat = (sl cb 400 n).length := by rw [h3, hml]
  cases pm with
  | true =>
    have hrq := hcpu rfl
    have ht' : sl cb 96 (htLen true) = htable H := by simpa [htab] using ht
    have split' : ((c + BitVec.ofNat 64 96) ↦ₛ sl cb 96 (304 + n)) =
        ((c + BitVec.ofNat 64 96) ↦ₛ htable H) ∗
        ((c + BitVec.ofNat 64 (96 + htLen true)) ↦ₛ sl cb (96 + htLen true) (304 - htLen true)) ∗
        ((c + BitVec.ofNat 64 400) ↦ₛ sl cb 400 n) := by simpa [htab] using split
    refine call_internal (cpu := cpu) (false, false, H, sl cb 64 16, sl cb 400 n)
      publicOk_gcm_ghash_v8.2 hE
      (off := 0x3820) (by unfold opensslDebianAesGcmAllText; decide +kernel) (fun _ _ _ => rfl)
      (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (htgt.trans (fn_ghash_v8 pl))
      (((c + BitVec.ofNat 64 (96 + htLen true)) ↦ₛ sl cb (96 + htLen true) (304 - htLen true)) ∗
        G ∗ F) hrun hal hCL hpc ?_ ?_
    · simp only [onCpu, withPure, ghashSpec, e0, e1', e2', e3', bytesIn, Bool.false_eq_true,
        if_false, sepConj_assoc]
      refine within_pre ?_ ?_
      · refine Bnd_sep (Bnd_pure _) (Bnd_sep (Bnd_pure _) (Bnd_sep (Bnd_bytes' _ _ fun _ => ?_)
          (Bnd_sep (Bnd_bytes' _ _ fun _ => ?_) (Bnd_sep (Bnd_bytes' _ _ fun _ => ?_) hro))))
        · rw [hxl]; exact r64
        · rw [show (htable H).length = 192 from rfl]; exact r96
        · rw [hml]; exact r400
      · rw [sepConj_assoc, sat_pure_sep]
        refine ⟨hrq, ?_⟩
        rw [sepConj_assoc, sat_pure_sep]
        refine ⟨⟨hxl, hlen, by omega, by omega⟩, ?_⟩
        rw [e1, split'] at hm
        exact Satisfies.of_eq hm (by ac_rfl)
    · intro sf hret hpost
      refine hc sf hret ?_
      simp only [onCpu, withPure, ghashSpec, e0, e1', e2', bytesIn, Bool.false_eq_true,
        if_false, sepConj_assoc] at hpost
      rw [e2 _ (ghashFrom_length _ _ _), split']
      exact Satisfies.of_eq hpost (by ac_rfl)
  | false =>
    have ht' : sl cb 96 (htLen false) = htable4 H := by simpa [htab] using ht
    have split' : ((c + BitVec.ofNat 64 96) ↦ₛ sl cb 96 (304 + n)) =
        ((c + BitVec.ofNat 64 96) ↦ₛ htable4 H) ∗
        ((c + BitVec.ofNat 64 (96 + htLen false)) ↦ₛ sl cb (96 + htLen false) (304 - htLen false)) ∗
        ((c + BitVec.ofNat 64 400) ↦ₛ sl cb 400 n) := by simpa [htab] using split
    refine call_internal (cpu := cpu) (false, false, H, sl cb 64 16, sl cb 400 n)
      internalOk_gcm_ghash_4bit hE
      (off := 0xe440) (by unfold opensslDebianAesGcmAllText; decide +kernel) (fun _ _ _ => rfl)
      (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (htgt.trans (fn_ghash_4 pl))
      (((c + BitVec.ofNat 64 (96 + htLen false)) ↦ₛ sl cb (96 + htLen false) (304 - htLen false)) ∗
        G ∗ F) hrun hal hCL hpc ?_ ?_
    · simp only [ghash4Spec, e0, e1', e2', e3', bytesIn, Bool.false_eq_true,
        if_false, sepConj_assoc]
      refine within_pre ?_ ?_
      · refine Bnd_sep (Bnd_pure _) (Bnd_sep (Bnd_bytes' _ _ fun _ => ?_)
          (Bnd_sep (Bnd_bytes' _ _ fun _ => ?_) (Bnd_sep (Bnd_bytes' _ _ fun _ => ?_) hro)))
        · rw [hxl]; exact r64
        · rw [show (htable4 H).length = 256 from rfl]; exact r96
        · rw [hml]; exact r400
      · rw [sepConj_assoc, sat_pure_sep]
        refine ⟨⟨hxl, hlen, by omega, by omega⟩, ?_⟩
        rw [e1, split'] at hm
        exact Satisfies.of_eq hm (by ac_rfl)
    · intro sf hret hpost
      refine hc sf hret ?_
      simp only [ghash4Spec, e0, e1', e2', bytesIn, Bool.false_eq_true,
        if_false, sepConj_assoc] at hpost
      rw [e2 _ (ghashFrom_length _ _ _), split']
      exact Satisfies.of_eq hpost (by ac_rfl)

theorem reqPmull_of {cfg : GcmCfg} (h : CfgCpu cpu cfg) : cfg.pmull = true → ReqPmull cpu :=
  fun hp => ⟨h.1, h.2.2 hp⟩

end

theorem ghashRep_ht {pl : Placement} {pm : Bool} {H : BitVec 128} {cb : List (BitVec 8)}
    (h : GhashRep pl pm H cb) : sl cb 96 (htLen pm) = htab pm H := by
  cases pm
  · exact h.1
  · exact h.1

theorem ghashRep_360 {pl : Placement} {pm : Bool} {H : BitVec 128} {cb : List (BitVec 8)}
    (h : GhashRep pl pm H cb) :
    uAt 8 cb 360 = (opensslDebianAesGcmAllLib.fnAddr pl (ghashName pm)).toNat := by
  cases pm
  · exact h.2.1
  · exact h.2.1

theorem ghashRep_368 {pl : Placement} {pm : Bool} {H : BitVec 128} {cb : List (BitVec 8)}
    (h : GhashRep pl pm H cb) :
    uAt 8 cb 368 = (opensslDebianAesGcmAllLib.fnAddr pl (gmultName pm)).toNat := by
  cases pm
  · exact h.2.2
  · exact h.2.2

theorem ghashRep_mk {pl : Placement} {pm : Bool} {H : BitVec 128} {cb : List (BitVec 8)}
    (h1 : sl cb 96 (htLen pm) = htab pm H)
    (h2 : uAt 8 cb 360 = (opensslDebianAesGcmAllLib.fnAddr pl (ghashName pm)).toNat)
    (h3 : uAt 8 cb 368 = (opensslDebianAesGcmAllLib.fnAddr pl (gmultName pm)).toNat) :
    GhashRep pl pm H cb := by
  cases pm
  · exact ⟨h1, h2, h3⟩
  · exact ⟨h1, h2, h3⟩

/-- The `GhashRep` fields live in bytes 96–399: they survive a change elsewhere. -/
theorem ghashRep_keep {pl : Placement} {pm : Bool} {H : BitVec 128} {cb cb' : List (BitVec 8)}
    (h : GhashRep pl pm H cb) (hcb : cb.length = 448) (hcb' : cb'.length = 448)
    (hk : sl cb' 96 304 = sl cb 96 304) : GhashRep pl pm H cb' := by
  have e : ∀ off k, 96 ≤ off → off + k ≤ 400 → sl cb' off k = sl cb off k := by
    intro off k h1 h2
    have e : ∀ l : List (BitVec 8), sl l off k = sl (sl l 96 304) (off - 96) k := fun l => by
      rw [sl_sl _ _ _ _ _ (by omega), show 96 + (off - 96) = off by omega]
    rw [e cb', hk, ← e cb]
  have u : ∀ off, 96 ≤ off → off + 8 ≤ 400 → uAt 8 cb' off = uAt 8 cb off := fun off h1 h2 =>
    uAt_of_sl 8 _ _ off 8 (Nat.le_refl _) (e off 8 h1 (by omega))
  refine ghashRep_mk ?_ (by rw [u 360 (by omega) (by omega)]; exact ghashRep_360 h)
    (by rw [u 368 (by omega) (by omega)]; exact ghashRep_368 h)
  rw [e 96 (htLen pm) (by omega) (by cases pm <;> decide)]
  exact ghashRep_ht h

end AesGcmAll128.B

end
end

section
section
/-! # Byte-string facts used by `finish` and `setiv` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAll128.B

open AesGcmDebian hiding publicOk internalOk withData EnvOk armv8GcmSpec CryptGhost gcmAadLateSpec gcmAadLongSpec gcmAadSpec gcmCryptLongSpec gcmCryptSpec gcmCtx gcmCtxV gcmFinishBadSpec gcmFinishSpec gcmInitSpec GcmOk GcmRep gcmSetivSpec gcmTagSpec GcmView gotDirect HooksOk hwGcmSpec MresOk ViewStep
open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw Sp80038D Fips197
variable {cpu : Arm64.V2.Cpu} [HasBits cpu]

theorem blockFold_xor : ∀ (a b : List (BitVec 8)) (x y : BitVec 128), a.length = b.length →
    (xorBytes a b).foldl (fun (acc : BitVec 128) (b : BitVec 8) => (acc <<< 8) ||| b.setWidth 128) (x ^^^ y) =
      a.foldl (fun (acc : BitVec 128) (b : BitVec 8) => (acc <<< 8) ||| b.setWidth 128) x ^^^
      b.foldl (fun (acc : BitVec 128) (b : BitVec 8) => (acc <<< 8) ||| b.setWidth 128) y
  | [], [], _, _, _ => rfl
  | p :: a, q :: b, x, y, h => by
    have e : ((x ^^^ y) <<< 8) ||| (p ^^^ q).setWidth 128 =
        ((x <<< 8) ||| p.setWidth 128) ^^^ ((y <<< 8) ||| q.setWidth 128) := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_setWidth]
      by_cases h8 : i < 8
      · simp [h8, hi]
      · rw [BitVec.getLsbD_of_ge p i (by omega), BitVec.getLsbD_of_ge q i (by omega)]
        simp [h8, hi]
    show (xorBytes a b).foldl _ (((x ^^^ y) <<< 8) ||| (p ^^^ q).setWidth 128) = _
    rw [e]
    exact blockFold_xor a b _ _ (by simpa using h)
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h

theorem blockOfBytes_xor (a b : List (BitVec 8)) (h : a.length = b.length) :
    blockOfBytes (xorBytes a b) = blockOfBytes a ^^^ blockOfBytes b := by
  have := blockFold_xor a b 0#128 0#128 h
  simpa [blockOfBytes] using this

theorem xorBytes_comm (a b : List (BitVec 8)) : xorBytes a b = xorBytes b a := by
  unfold xorBytes
  rw [List.zipWith_comm]
  congr 1
  funext x y; exact BitVec.xor_comm _ _

theorem xorBytes_zeros (a : List (BitVec 8)) (n : Nat) (h : a.length = n) :
    xorBytes a (List.replicate n 0) = a := by
  subst h
  induction a with
  | nil => rfl
  | cons x a ih =>
    show (x ^^^ 0) :: xorBytes a (List.replicate a.length 0) = x :: a
    rw [ih]; simp

theorem chunks16_one (t : List (BitVec 8)) (h : t.length = 16) : chunks16 t = [t] := by
  unfold chunks16
  rw [h]
  simp [List.range_succ, List.take_of_length_le (show t.length ≤ 16 by omega)]

theorem ghash_snoc (H : BitVec 128) (P t : List (BitVec 8)) (hP : P.length % 16 = 0)
    (ht : t.length = 16) :
    ghashBytes H (P ++ t) = Sp80038D.mul (ghashBytes H P ^^^ blockOfBytes t) H := by
  unfold ghashBytes ghash
  rw [chunks16_append P t (P.length / 16) (by omega), List.map_append, List.foldl_append,
    chunks16_one t ht]
  rfl

theorem zeroPad16_of_mod (A : List (BitVec 8)) (h : A.length % 16 = 0) : zeroPad16 A = A := by
  simp [zeroPad16, h]

theorem aadXi_whole (H : BitVec 128) (A : List (BitVec 8)) (h : A.length % 16 = 0) :
    aadXi H A = bytesOfBlock (ghashBytes H (zeroPad16 A)) := by
  have e : 16 * (A.length / 16) = A.length := by omega
  unfold aadXi
  rw [e, List.take_length, List.drop_length, List.nil_append, h, zeroPad16_of_mod A h,
    Nat.sub_zero, xorBytes_zeros _ _ (bytesOfBlock_length _)]

theorem aadXi_part (H : BitVec 128) (A : List (BitVec 8)) (h : A.length % 16 ≠ 0) :
    Sp80038D.mul (blockOfBytes (aadXi H A)) H = ghashBytes H (zeroPad16 A) := by
  have tl : (A.drop (16 * (A.length / 16)) ++ List.replicate (16 - A.length % 16) 0).length
      = 16 := by
    simp; omega
  have wl : (A.take (16 * (A.length / 16))).length % 16 = 0 := by
    rw [List.length_take]; omega
  unfold aadXi
  rw [blockOfBytes_xor _ _ (by rw [bytesOfBlock_length, tl]), blockOfBytes_bytesOfBlock,
    ← ghash_snoc H _ _ wl tl, ← List.append_assoc, List.take_append_drop]
  unfold zeroPad16
  rw [show (16 - A.length % 16) % 16 = 16 - A.length % 16 by omega]

/-- The block of lengths that `finish` hashes last. -/
def lenBlock (a c : Nat) : List (BitVec 8) := be64 (8 * a) ++ be64 (8 * c)

theorem lenBlock_length (a c : Nat) : (lenBlock a c).length = 16 := by simp [lenBlock, be64]

theorem unpack_rev_len (x : BitVec 64) (n : Nat) (h : x.toNat = n) :
    unpack64 (Arm64.rev64 (x <<< 3)) = be64 (8 * n) := by
  have e1 : ∀ w : BitVec 64, unpack64 (Arm64.rev64 w) =
      [w.extractLsb' 56 8, w.extractLsb' 48 8, w.extractLsb' 40 8, w.extractLsb' 32 8,
       w.extractLsb' 24 8, w.extractLsb' 16 8, w.extractLsb' 8 8, w.extractLsb' 0 8] := by
    intro w
    simp only [unpack64, Arm64.rev64, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      interval_cases i <;> simp
  have e2 : ∀ k, k < 8 → (x <<< 3).extractLsb' (8 * k) 8 = BitVec.ofNat 8 (8 * n / 256 ^ k) := by
    intro k hk
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb'_toNat, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, h,
      Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    interval_cases k <;> simp only [Nat.reduceMul, Nat.reducePow] <;> omega
  rw [e1]
  have : be64 (8 * n) = [BitVec.ofNat 8 (8 * n / 256 ^ 7), BitVec.ofNat 8 (8 * n / 256 ^ 6),
      BitVec.ofNat 8 (8 * n / 256 ^ 5), BitVec.ofNat 8 (8 * n / 256 ^ 4),
      BitVec.ofNat 8 (8 * n / 256 ^ 3), BitVec.ofNat 8 (8 * n / 256 ^ 2),
      BitVec.ofNat 8 (8 * n / 256 ^ 1), BitVec.ofNat 8 (8 * n / 256 ^ 0)] := rfl
  rw [this, ← e2 7 (by omega), ← e2 6 (by omega), ← e2 5 (by omega), ← e2 4 (by omega),
    ← e2 3 (by omega), ← e2 2 (by omega), ← e2 1 (by omega), ← e2 0 (by omega)]

/-! ## Vector loads from the context -/

theorem leBytes_read128 {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 16 ≤ bs.length) :
    leBytes 16 (m.read128 (a + BitVec.ofNat 64 off)) = sl bs off 16 := by
  apply List.ext_getElem
  · rw [leBytes_length, sl_length _ _ _ hn]
  · intro j h1 h2
    rw [leBytes_length] at h1
    rw [leBytes_getElem, read128_of h off hn j h1]
    simp [sl]

theorem leBytes_xor (a b : BitVec 128) :
    leBytes 16 (a ^^^ b) = xorBytes (leBytes 16 a) (leBytes 16 b) := by
  apply List.ext_getElem
  · simp [leBytes_length, xorBytes]
  · intro j h1 h2
    simp only [xorBytes, List.getElem_zipWith, leBytes_getElem, BitVec.extractLsb'_xor]

/-! ## The tag -/

theorem tagBlock_eq (key iv A C : List (BitVec 8)) :
    tagBlock key iv A C =
      xorBytes (Fips197.encrypt key (bytesOfBlock (preCounter key iv)))
        (bytesOfBlock (ghashBytes (hashKey key)
          (zeroPad16 A ++ zeroPad16 C ++ lenBlock A.length C.length))) := by
  rw [xorBytes_comm]
  unfold tagBlock gctr
  simp only [chunks16_one _ (bytesOfBlock_length _), List.foldl_cons, List.foldl_nil,
    List.nil_append, lenBlock, List.append_assoc]

end AesGcmAll128.B

end
end

section
section
/-! # Code of `CRYPTO_gcm128_finish` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAll128.B

open AesGcmDebian hiding publicOk internalOk withData EnvOk armv8GcmSpec CryptGhost gcmAadLateSpec gcmAadLongSpec gcmAadSpec gcmCryptLongSpec gcmCryptSpec gcmCtx gcmCtxV gcmFinishBadSpec gcmFinishSpec gcmInitSpec GcmOk GcmRep gcmSetivSpec gcmTagSpec GcmView gotDirect HooksOk hwGcmSpec MresOk ViewStep
open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw
variable {cpu : Arm64.V2.Cpu} [HasBits cpu]

/-- The words of the function at text offset 63276. -/
def finW : List (BitVec 32) :=
  [0xd503233f, 0xa9bb7bfd, 0x910003fd, 0xa90153f3, 0xaa0003f3, 0xa9025bf5, 0xaa0103f6, 0xa90363f7,
   0xaa0203f7, 0xa9046bf9, 0xa9435015, 0xb9417802, 0xd37df2b5, 0xd37df294, 0x35000562, 0xb9417c00,
   0x35000420, 0x91064279, 0x9101827a, 0x91010278, 0xd2800203, 0xd2800004, 0x8b040320, 0xaa1903e2,
   0xdac00eb5, 0xf8246b35, 0xaa1a03e1, 0xdac00e94, 0xf9000414, 0xaa1803e0, 0xf940b664, 0xd63f0080,
   0x3dc00a7f, 0xf10002df, 0x3dc0127e, 0xfa501ae2, 0x6e3e1ffe, 0x3d80127e, 0x54000548, 0xa94153f3,
   0xaa1703e2, 0xa9446bf9, 0xaa1603e1, 0xaa1803e0, 0xa9425bf5, 0xa94363f7, 0xa8c57bfd, 0xd50323bf,
   0x14000000, 0xf940ba62, 0x9101827a, 0x91010278, 0xaa1a03e1, 0xaa1803e0, 0x91064279, 0xd63f0040,
   0x17ffffdc, 0x11003c44, 0x91064019, 0x121c6c98, 0x8b224320, 0x52800001, 0x4b020302, 0x94000000,
   0x7100c31f, 0x540000c0, 0x11004303, 0x2a1803e4, 0x9101827a, 0x91010278, 0x17ffffd0, 0xf940b664,
   0x9101827a, 0x91010278, 0xaa1a03e1, 0xaa1803e0, 0xaa1903e2, 0xd2800603, 0xd63f0080, 0x17ffffc5,
   0xa94153f3, 0x12800000, 0xa9425bf5, 0xa94363f7, 0xa9446bf9, 0xa8c57bfd, 0xd50323bf, 0xd2800001,
   0xd2800002, 0xd2800003, 0xd2800004, 0xd2800010, 0xd2800011, 0xd65f03c0]

theorem fin_slice : Slice 63276 finW := by unfold Slice finW; decide +kernel

theorem fin_nr0 : (T.relocs.all fun r => decide (r.off < 63276 ∨ 63276 + 192 ≤ r.off)) = true := by
  decide +kernel

theorem fin_nr1 : (T.relocs.all fun r => decide (r.off < 63472 ∨ 63472 + 56 ≤ r.off)) = true := by
  decide +kernel

theorem fin_nr2 : (T.relocs.all fun r => decide (r.off < 63532 ∨ 63532 + 120 ≤ r.off)) = true := by
  decide +kernel

/-- Fetch of the unrelocated instruction `i` of the function. -/
theorem fin_f {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) (i off : Nat)
    {w : BitVec 32} {ins : Instr} (hw : finW[i]? = some w)
    (hoff : off = 63276 + 4 * i ∧ ((63276 ≤ off ∧ off < 63468) ∨ (63472 ≤ off ∧ off < 63528) ∨ (63532 ≤ off ∧ off < 63652)))
    (hd : decode w = some ins) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some ins := by
  have hr : opensslDebianAesGcmAllText.relocAt? off = none := by
    obtain ⟨_, h⟩ := hoff
    rcases h with h | h | h
    · exact relocAt_none_of_range fin_nr0 h.1 h.2
    · exact relocAt_none_of_range fin_nr1 h.1 h.2
    · exact relocAt_none_of_range fin_nr2 h.1 h.2
  exact fetch_slice hP hCL fin_slice i off hw ⟨hoff.1, by omega, by omega⟩ hr hd

theorem fin_wordAt (i off : Nat) {w : BitVec 32} (hw : finW[i]? = some w)
    (hoff : off = 63276 + 4 * i) : T.wordAt off = w := by
  obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.mp hw
  rw [hoff]; show opensslDebianAesGcmAllText.wordAt (63276 + 4 * i) = w
  rw [wordAt_of_slice fin_slice i hi, e]

end AesGcmAll128.B

end
end

section
section
/-! # The body of `CRYPTO_gcm128_finish`, up to the final branch (text offset 63428)

`finish_body` runs the function from its entry to the `b.hi` that chooses between the tail call to
`CRYPTO_memcmp` and the `-1` exit; there `Xi` holds the tag block and the context represents the
keyed state. `finish`, its refusal and `tag` are derived from it. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmAll128.B

open AesGcmDebian hiding publicOk internalOk withData EnvOk armv8GcmSpec CryptGhost gcmAadLateSpec gcmAadLongSpec gcmAadSpec gcmCryptLongSpec gcmCryptSpec gcmCtx gcmCtxV gcmFinishBadSpec gcmFinishSpec gcmInitSpec GcmOk GcmRep gcmSetivSpec gcmTagSpec GcmView gotDirect HooksOk hwGcmSpec MresOk ViewStep
open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw Sp80038D Fips197
variable {cpu : Arm64.V2.Cpu} [HasBits cpu]

/-- The ten saved registers, in stack order. -/
def finSav (s0 : State) : List (BitVec 64) :=
  [s0.regs.regs 29#5, s0.regs.regs 30#5, s0.regs.regs 19#5, s0.regs.regs 20#5,
   s0.regs.regs 21#5, s0.regs.regs 22#5, s0.regs.regs 23#5, s0.regs.regs 24#5,
   s0.regs.regs 25#5, s0.regs.regs 26#5]

/-- The low halves of `v8`–`v15` are those of entry. -/
def VK (s0 : State) (v : BitVec 5 → BitVec 128) : Prop :=
  ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
    (v k).truncate 64 = (s0.vregs.regs k).truncate 64

theorem VK.ret {s0 : State} {v : BitVec 5 → BitVec 128} (h : VK s0 v) {sf : State}
    (hk : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (sf.vregs.regs k).truncate 64 = (v k).truncate 64) : VK s0 sf.vregs.regs :=
  fun k h1 h2 => (hk k h1 h2).trans (h k h1 h2)

theorem VK.upd {s0 : State} {v : BitVec 5 → BitVec 128} (h : VK s0 v) (j : BitVec 5)
    (y : BitVec 128) (hj : j.toNat < 8 ∨ 16 ≤ j.toNat) : VK s0 (AesGcmAllFw.upd v j y) := by
  intro k h1 h2
  rw [upd_ne]
  · exact h k h1 h2
  · intro e; subst e; omega

/-- The memory during `finish`: the context bytes `cb`, the save area, the stack below it, the data
objects and the caller's frame. -/
def FinMem (pl : Placement) (s0 : State) (F : SepProp) (m : Memory) (cb : List (BitVec 8)) : Prop :=
  m ⊨ (s0.regs.regs 0#5 ↦ₛ cb) ∗ ((s0.sp - 80#64) ↦ₛ words (finSav s0)) ∗
    memRegion (s0.sp - 4176#64) 4096 ∗ roData pl ∗ F

/-- The registers kept through the body: the context, the two bit lengths, the tag arguments. -/
structure FinRegs (s0 : State) (A C : Nat) (r : BitVec 5 → BitVec 64) : Prop where
  r19 : r 19#5 = s0.regs.regs 0#5
  r20 : ∃ y : BitVec 64, y.toNat = C ∧ r 20#5 = y <<< 3
  r21 : ∃ x : BitVec 64, x.toNat = A ∧ r 21#5 = x <<< 3
  r22 : r 22#5 = s0.regs.regs 1#5
  r23 : r 23#5 = s0.regs.regs 2#5
  r27 : r 27#5 = s0.regs.regs 27#5
  r28 : r 28#5 = s0.regs.regs 28#5

theorem FinRegs.congr {s0 : State} {A C : Nat} {r r' : BitVec 5 → BitVec 64} (h : FinRegs s0 A C r)
    (e : ∀ k : BitVec 5, k = 19#5 ∨ k = 20#5 ∨ k = 21#5 ∨ k = 22#5 ∨ k = 23#5 ∨ k = 27#5 ∨
      k = 28#5 → r' k = r k) : FinRegs s0 A C r' where
  r19 := (e _ (by simp)).trans h.r19
  r20 := by rw [e _ (by simp)]; exact h.r20
  r21 := by rw [e _ (by simp)]; exact h.r21
  r22 := (e _ (by simp)).trans h.r22
  r23 := (e _ (by simp)).trans h.r23
  r27 := (e _ (by simp)).trans h.r27
  r28 := (e _ (by simp)).trans h.r28

theorem FinRegs.upd {s0 : State} {A C : Nat} {r : BitVec 5 → BitVec 64} (h : FinRegs s0 A C r)
    (j : BitVec 5) (y : BitVec 64)
    (hj : j ≠ 19#5 ∧ j ≠ 20#5 ∧ j ≠ 21#5 ∧ j ≠ 22#5 ∧ j ≠ 23#5 ∧ j ≠ 27#5 ∧ j ≠ 28#5) :
    FinRegs s0 A C (AesGcmAllFw.upd r j y) :=
  h.congr fun k hk => by
    rw [upd_ne]
    obtain ⟨a, b, c, d, e, f, g⟩ := hj
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [a.symm, b.symm, c.symm, d.symm, e.symm, f.symm, g.symm]

theorem FinRegs.ret {s0 : State} {A C : Nat} {r : BitVec 5 → BitVec 64} (h : FinRegs s0 A C r)
    {sf : State} (hk : KeptRegs sf r) : FinRegs s0 A C sf.regs.regs :=
  h.congr fun k hk' => by
    rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact hk _ (by decide) (by decide)

/-- The state at the final `b.hi`. -/
structure FinOut (cfg : GcmCfg) (pl : Placement) (ex : String → Option (State → State)) (s0 : State)
    (F : SepProp) (kp : BitVec 64) (key tag : List (BitVec 8)) (r : BitVec 5 → BitVec 64)
    (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128) (cb : List (BitVec 8)) : Prop where
  r19 : r 19#5 = s0.regs.regs 0#5
  r22 : r 22#5 = s0.regs.regs 1#5
  r23 : r 23#5 = s0.regs.regs 2#5
  r24 : r 24#5 = s0.regs.regs 0#5 + 64#64
  r27 : r 27#5 = s0.regs.regs 27#5
  r28 : r 28#5 = s0.regs.regs 28#5
  vk : VK s0 v
  hi : ConditionHolds .HI ps =
    decide (s0.regs.regs 1#5 = 0#64 ∨ 16 < (s0.regs.regs 2#5).toNat)
  mem : FinMem pl s0 F m cb
  len : cb.length = 448
  rep : gcmRepAll cfg pl (s0.regs.regs 0#5) kp cb (GcmAbs.keyed key)
  tag : sl cb 64 16 = tag
  code : (P pl ex).CodeLoaded m

/-- The goal after the body. -/
def FinK (cpu : Arm64.V2.Cpu) (cfg : GcmCfg) (pl : Placement) (ex : String → Option (State → State)) (s0 : State) (F : SepProp)
    (kp : BitVec 64) (key tag : List (BitVec 8)) (Q : State → Prop) : Prop :=
  ∀ (sb : State) r ps m v cb, sb.status = .Running →
    FinOut cfg pl ex s0 F kp key tag r ps m v cb →
    Reach cpu (P pl ex) (mkS sb (pl.base + BitVec.ofNat 64 63428) r (s0.sp - 80#64) ps m v) Q

theorem sp80_al {s0 : State} (hal : s0.sp &&& 0b1111#64 = 0#64) :
    (s0.sp - 80#64) &&& 0b1111#64 = 0#64 :=
  al16_sub _ 80 (by decide) (by decide) hal

/-! ## The common end: lengths block, GHASH, `Xi ^= EK0` -/

/-- What holds of the context before the lengths block is hashed (`n` pending bytes in `Xn`). -/
structure PreLen (pl : Placement) (s0 : State) (F : SepProp) (m : Memory)
    (cb cb1 : List (BitVec 8)) (key : List (BitVec 8)) (A C n : Nat) (S : BitVec 128) : Prop where
  mem : FinMem pl s0 F m cb1
  len : cb1.length = 448
  keep : sl cb1 96 304 = sl cb 96 304
  ek : sl cb1 32 16 = sl cb 32 16
  hash : ghashFrom (hashKey key) (sl cb1 64 16) (sl cb1 400 n ++ lenBlock A C) = bytesOfBlock S

theorem fin_tail {pl : Placement} {ex : String → Option (State → State)} (hE : EnvOk pl ex)
    {cfg : GcmCfg} (hcfg : CfgCpu cpu cfg)
    {s0 : State} (hal : s0.sp &&& 0b1111#64 = 0#64) {F : SepProp} {kp : BitVec 64}
    {key tag : List (BitVec 8)} {Q : State → Prop} (K : FinK cpu cfg pl ex s0 F kp key tag Q)
    {cb : List (BitVec 8)} (hcb : cb.length = 448)
    (hgr : GhashRep pl cfg.pmull (hashKey key) cb)
    (h384 : uAt 8 cb 384 = (opensslDebianAesGcmAllLib.fnAddr pl (blockFn cfg.impl)).toNat)
    (h392 : uAt 8 cb 392 = kp.toNat)
    (hrc : UserSpace.Range (s0.regs.regs 0#5) 448) (hro : Bnd (roData pl))
    (sb : State) (hrun : sb.status = .Running) (r : BitVec 5 → BitVec 64) (ps : PState)
    (m : Memory) (v : BitVec 5 → BitVec 128) {cb1 : List (BitVec 8)} {A C n : Nat} {S : BitVec 128}
    (htag : tag = xorBytes (sl cb 32 16) (bytesOfBlock S))
    (hn : n = 0 ∨ n = 16 ∨ n = 32)
    (h : PreLen pl s0 F m cb cb1 key A C n S) (hreg : FinRegs s0 A C r) (hv : VK s0 v)
    (r24 : r 24#5 = s0.regs.regs 0#5 + 64#64) (r25 : r 25#5 = s0.regs.regs 0#5 + 400#64)
    (r26 : r 26#5 = s0.regs.regs 0#5 + 96#64) (r4 : r 4#5 = BitVec.ofNat 64 n)
    (r3 : r 3#5 = BitVec.ofNat 64 (n + 16)) (hCL : (P pl ex).CodeLoaded m) :
    Reach cpu (P pl ex) (mkS sb (pl.base + BitVec.ofNat 64 63364) r (s0.sp - 80#64) ps m v) Q := by
  have _hc : CpuHas [Arm64.V2.Hwcap.FP, Arm64.V2.Hwcap.ASIMD] cpu := HasBits.h
  have hP := placeable hE
  have hTal := sp80_al hal
  obtain ⟨y, hy, r20⟩ := hreg.r20
  obtain ⟨x, hx, r21⟩ := hreg.r21
  have r19 := hreg.r19
  generalize hc : s0.regs.regs 0#5 = c at r19 r24 r25 r26
  have hm := h.mem
  unfold FinMem at hm
  rw [hc] at hm
  have hl1 := h.len
  -- add x0, x25, x4
  refine Reach.mk hrun (fin_f hP hCL 22 63364
    (ins := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 25#5) (.gpr 4#5) .LSL 0) rfl (by omega) rfl) ?_
  rw [ex_add_shift0 _ _ _ (by decide) (by decide) (by decide), pc4]
  -- mov x2, x25
  refine Reach.mk hrun (fin_f hP hCL 23 63368
    (ins := .logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 25#5) .LSL 0) rfl (by omega) rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  -- rev x21, x21
  refine Reach.mk hrun (fin_f hP hCL 24 63372
    (ins := .dataProc1 .W64 .REV (.gpr 21#5) (.gpr 21#5)) rfl (by omega) rfl) ?_
  rw [ex_rev _ _ (by decide) (by decide), pc4]
  -- str x21, [x25, x4]
  have w1 := sat_write64' hm (400 + n) (by omega) (Arm64.rev64 (x <<< 3))
  have a1 : c + 400#64 + BitVec.ofNat 64 n = c + BitVec.ofNat 64 (400 + n) := add_add_ofNat c 400 n
  refine Reach.mkC hrun hCL (fin_f hP hCL 25 63376
    (ins := .str .X64 (.gpr 21#5) (.RegOffset (.gpr 25#5) (.gpr 4#5) .UXTX 0)) rfl (by omega) rfl)
    fun hCL1 => ?_
  rw [ex_str_regx _ _ _ (by decide) (by decide) (by decide)
    (by simp (config := {decide := true}) only [upd_apply, if_true, if_false, r25, r4, a1]
        exact w1.1)] at hCL1 ⊢
  simp (config := {decide := true}) only [upd_apply, if_true, if_false, r25, r4, r21, a1]
    at hCL1 ⊢
  rw [pc4]
  -- mov x1, x26
  refine Reach.mk hrun (fin_f hP hCL1 26 63380
    (ins := .logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 26#5) .LSL 0) rfl (by omega) rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  -- rev x20, x20
  refine Reach.mk hrun (fin_f hP hCL1 27 63384
    (ins := .dataProc1 .W64 .REV (.gpr 20#5) (.gpr 20#5)) rfl (by omega) rfl) ?_
  rw [ex_rev _ _ (by decide) (by decide), pc4]
  -- str x20, [x0, #8]
  have l2 : (splice cb1 (400 + n) (unpack64 (Arm64.rev64 (x <<< 3)))).length = 448 := by
    rw [splice_length _ _ _ (by simp; omega), hl1]
  have w2 := sat_write64' w1.2 (400 + n + 8) (by omega) (Arm64.rev64 (y <<< 3))
  have a2 : c + BitVec.ofNat 64 (400 + n) + 8#64 = c + BitVec.ofNat 64 (400 + n + 8) :=
    add_add_ofNat c (400 + n) 8
  refine Reach.mkC hrun hCL1 (fin_f hP hCL1 28 63388
    (ins := .str .X64 (.gpr 20#5) (.Offset (.gpr 0#5) 0x8#64)) rfl (by omega) rfl) fun hCL2 => ?_
  rw [ex_str64_gpr _ _ (by decide) (by decide) _
    (by simp (config := {decide := true}) only [upd_apply, if_true, if_false, r25, r4, a1, a2]
        exact w2.1)] at hCL2 ⊢
  simp (config := {decide := true}) only [upd_apply, if_true, if_false, r25, r4, r20, a1, a2]
    at hCL2 ⊢
  rw [pc4]
  have m2 := w2.2
  obtain ⟨cb2, hcb2⟩ : ∃ cb2, cb2 = splice (splice cb1 (400 + n) (unpack64 (Arm64.rev64 (x <<< 3))))
      (400 + n + 8) (unpack64 (Arm64.rev64 (y <<< 3))) := ⟨_, rfl⟩
  rw [← hcb2] at m2
  generalize (Memory.write64 (m.write64 (c + BitVec.ofNat 64 (400 + n)) (Arm64.rev64 (x <<< 3)))
    (c + BitVec.ofNat 64 (400 + n + 8)) (Arm64.rev64 (y <<< 3))) = m' at m2 hCL2 ⊢
  have hl2 : cb2.length = 448 := by
    rw [hcb2, splice_length _ _ _ (by simp; omega), l2]
  have keep2 : ∀ a k, a + k ≤ 400 → sl cb2 a k = sl cb1 a k := by
    intro a k hk
    rw [hcb2, sl_splice_ne _ _ _ _ _ (by simp; omega) (by omega),
      sl_splice_ne _ _ _ _ _ (by simp; omega) (by omega)]
  have data : sl cb2 400 (n + 16) = sl cb1 400 n ++ lenBlock A C := by
    rw [show n + 16 = n + (8 + 8) from rfl, sl_append_sl, sl_append_sl]
    unfold lenBlock
    rw [← unpack_rev_len x A hx, ← unpack_rev_len y C hy]
    congr 1
    · rw [hcb2, sl_splice_ne _ _ _ _ _ (by simp; omega) (by omega),
        sl_splice_ne _ _ _ _ _ (by simp; omega) (by omega)]
    congr 1
    · rw [hcb2, sl_splice_ne _ _ _ _ _ (by simp; omega) (by simp),
        sl_splice_same _ _ _ _ (by simp; omega) (unpack64_length _)]
    · rw [hcb2, sl_splice_same _ _ _ _ (by simp; omega) (unpack64_length _)]
  -- mov x0, x24
  refine Reach.mk hrun (fin_f hP hCL2 29 63392
    (ins := .logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 24#5) .LSL 0) rfl (by omega) rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  -- ldr x4, [x19, #0x168]
  have rd := readable_of_rw m2
  have f360 : m'.read64 (c + 360#64) = opensslDebianAesGcmAllLib.fnAddr pl (ghashName cfg.pmull) := by
    refine read64_fn rd 360 (by omega) ?_
    rw [← ghashRep_360 hgr]
    refine uAt_of_sl 8 _ _ 360 8 (Nat.le_refl _) ?_
    have e : ∀ l : List (BitVec 8), sl l 360 8 = sl (sl l 96 304) 264 8 := fun l => by
      rw [sl_sl _ _ _ _ _ (by omega)]
    rw [keep2 _ _ (by omega), e cb1, h.keep, ← e cb]
  refine Reach.mk hrun (fin_f hP hCL2 30 63396
    (ins := .ldr .W64 .X64 false (.gpr 4#5) (.Offset (.gpr 19#5) 0x168#64)) rfl (by omega) rfl) ?_
  rw [ex_ldr64_gpr _ _ (by decide) (by decide) _
    (by simp (config := {decide := true}) only [upd_apply, if_true, if_false, r19]
        exact canRead_slice rd 360 8 (by omega))]
  simp (config := {decide := true}) only [upd_apply, if_true, if_false, r19, f360]
  rw [pc4]
  -- blr x4
  refine Reach.mk hrun (fin_f hP hCL2 31 63400 (ins := .blr (.gpr 4#5)) rfl (by omega) rfl) ?_
  rw [ex_blr _ _ _ _ _ _ _ _ _ (by decide), pc4]
  have tab : sl cb2 96 (htLen cfg.pmull) = htab cfg.pmull (hashKey key) := by
    have hL : htLen cfg.pmull ≤ 304 := by cases cfg.pmull <;> decide
    have e : ∀ l : List (BitVec 8), sl l 96 (htLen cfg.pmull) = sl (sl l 96 304) 0 (htLen cfg.pmull) := fun l => by
      rw [sl_sl _ _ _ _ _ (by omega)]
    rw [keep2 _ _ (by omega), e cb1, h.keep, ← e cb, ghashRep_ht hgr]
  refine call_ghash (c := c) (cb := cb2) (pm := cfg.pmull) (hcpu := reqPmull_of hcfg)
    (F := ((s0.sp - 80#64) ↦ₛ words (finSav s0)) ∗ memRegion (s0.sp - 4176#64) 4096 ∗ F)
    hE (n + 16) (by omega) (by omega) (by omega)
    (by simp (config := {decide := true}) only [upd_apply, if_true, if_false])
    (by simp (config := {decide := true}) only [upd_apply, if_true, if_false, r24])
    (by simp (config := {decide := true}) only [upd_apply, if_true, if_false, r26])
    (by simp (config := {decide := true}) only [upd_apply, if_true, if_false, r25])
    (by simp (config := {decide := true}) only [upd_apply, if_true, if_false, r3]
        rw [BitVec.toNat_ofNat]; omega)
    hrun hTal hCL2 hl2 tab (hc ▸ hrc) hro (Satisfies.of_eq m2 (by ac_rfl)) fun sf hret hm3 => ?_
  have hg : ghashFrom (hashKey key) (sl cb2 64 16) (sl cb2 400 (n + 16)) = bytesOfBlock S := by
    rw [data, keep2 64 16 (by omega)]; exact h.hash
  rw [hg] at hm3
  have hpc : sf.pc = pl.base + BitVec.ofNat 64 63404 := by
    rw [hret.pc]; simp (config := {decide := true}) only [upd_apply, if_true, if_false]
  have kk : ∀ k : BitVec 5, k = 19#5 ∨ k = 22#5 ∨ k = 23#5 ∨ k = 27#5 ∨ k = 28#5 →
      sf.regs.regs k = r k := by
    intro k hk
    rcases hk with rfl | rfl | rfl | rfl | rfl <;>
    · rw [hret.kept _ (by decide) (by decide)]
      simp (config := {decide := true}) only [upd_apply, if_true, if_false]
  have e19 : sf.regs.regs 19#5 = c := (kk _ (by simp)).trans r19
  have e22 : sf.regs.regs 22#5 = s0.regs.regs 1#5 := (kk _ (by simp)).trans hreg.r22
  have e23 : sf.regs.regs 23#5 = s0.regs.regs 2#5 := (kk _ (by simp)).trans hreg.r23
  have e27 : sf.regs.regs 27#5 = s0.regs.regs 27#5 := (kk _ (by simp)).trans hreg.r27
  have e28 : sf.regs.regs 28#5 = s0.regs.regs 28#5 := (kk _ (by simp)).trans hreg.r28
  have k24 : sf.regs.regs 24#5 = c + 64#64 := by
    rw [hret.kept 24#5 (by decide) (by decide)]
    simp (config := {decide := true}) only [upd_apply, if_true, if_false, r24]
  have hv' : VK s0 sf.vregs.regs := hv.ret hret.vkept
  have hsp := hret.sp
  have hr := hret.running
  have hCL3 := hret.code
  refine Reach.congr (mkS_self sf) ?_
  rw [hpc, hsp]
  clear hret
  generalize sf.regs.regs = r' at e19 e22 e23 e27 e28 k24 ⊢
  generalize sf.vregs.regs = v' at hv' ⊢
  generalize sf.pstate = ps'
  generalize hm' : sf.mem = m3 at hm3 hCL3 ⊢
  obtain ⟨cb3, hcb3⟩ : ∃ cb3, cb3 = splice cb2 64 (bytesOfBlock S) := ⟨_, rfl⟩
  rw [← hcb3] at hm3
  have hl3 : cb3.length = 448 := by
    rw [hcb3, splice_length _ _ _ (by rw [bytesOfBlock_length]; omega), hl2]
  have rd3 := readable_of_rw hm3
  have r19' := e19
  have ek3 : sl cb3 32 16 = sl cb 32 16 := by
    rw [hcb3, sl_splice_ne _ _ _ _ _ (by rw [bytesOfBlock_length]; omega) (by omega),
      keep2 _ _ (by omega), h.ek]
  have xi3 : sl cb3 64 16 = bytesOfBlock S := by
    rw [hcb3, sl_splice_same _ _ _ _ (by rw [bytesOfBlock_length]; omega) (bytesOfBlock_length _)]
  -- ldr q31, [x19, #0x20]
  refine Reach.mk hr (fin_f hP hCL3 32 63404
    (ins := .ldrSimd .Q128 31#5 (.Offset (.gpr 19#5) 0x20#64)) rfl (by omega) rfl) ?_
  rw [ex_ldrq_off _ _ (by decide) _ (by rw [r19']; exact canRead_slice rd3 32 16 (by omega)),
    r19', pc4]
  -- cmp x22, #0
  refine Reach.mk hr (fin_f hP hCL3 33 63408
    (ins := .addSubImm .W64 .SUBS .xzr (.gpr 22#5) 0x000#12 false) rfl (by omega) rfl) ?_
  rw [ex_cmp_imm _ (by decide), pc4]
  -- ldr q30, [x19, #0x40]
  refine Reach.mk hr (fin_f hP hCL3 34 63412
    (ins := .ldrSimd .Q128 30#5 (.Offset (.gpr 19#5) 0x40#64)) rfl (by omega) rfl) ?_
  rw [ex_ldrq_off _ _ (by decide) _ (by rw [r19']; exact canRead_slice rd3 64 16 (by omega)),
    r19', pc4]
  -- ccmp x23, #0x10, #2, ne
  refine Reach.mk hr (fin_f hP hCL3 35 63416
    (ins := .condCompareImm .W64 true (.gpr 23#5) 0x10#5 0x2#4 .NE) rfl (by omega) rfl) ?_
  rw [ex_ccmp_imm _ (by decide), pc4]
  -- eor v30, v31, v30
  refine Reach.mk hr (fin_f hP hCL3 36 63420
    (ins := .simdThreeSame true true 0x0#2 0x1e#5 0x03#5 0x1f#5 0x1e#5) rfl (by omega) rfl) ?_
  rw [ex_veor, pc4]
  -- str q30, [x19, #0x40]
  have w3 := sat_write128 hm3 64 (by omega)
    (m3.read128 (c + 32#64) ^^^ m3.read128 (c + 64#64))
  refine Reach.mkC hr hCL3 (fin_f hP hCL3 37 63424
    (ins := .strSimd .Q128 30#5 (.Offset (.gpr 19#5) 0x40#64)) rfl (by omega) rfl) fun hCL4 => ?_
  rw [ex_strq_off _ _ (by decide) _ (by rw [r19']; exact w3.1)] at hCL4 ⊢
  simp (config := {decide := true}) only [upd_apply, if_true, if_false, r19'] at hCL4 ⊢
  rw [pc4]
  have val : leBytes 16 (m3.read128 (c + 32#64) ^^^ m3.read128 (c + 64#64)) = tag := by
    rw [leBytes_xor, show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl,
      show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl,
      leBytes_read128 rd3 32 (by omega), leBytes_read128 rd3 64 (by omega), ek3, xi3, htag]
  have m4 := w3.2
  rw [val] at m4
  have tl : tag.length = 16 := by rw [← val, leBytes_length]
  obtain ⟨cb4, hcb4⟩ : ∃ cb4, cb4 = splice cb3 64 tag := ⟨_, rfl⟩
  rw [← hcb4] at m4
  generalize Memory.write128 m3 (c + 64#64)
    (m3.read128 (c + 32#64) ^^^ m3.read128 (c + 64#64)) = m5 at m4 hCL4 ⊢
  have keep4 : sl cb4 96 304 = sl cb 96 304 := by
    rw [hcb4, sl_splice_ne _ _ _ _ _ (by omega) (by omega), hcb3,
      sl_splice_ne _ _ _ _ _ (by rw [bytesOfBlock_length]; omega)
        (by rw [bytesOfBlock_length]; omega), keep2 _ _ (by omega), h.keep]
  have k8 : ∀ off, 96 ≤ off → off + 8 ≤ 400 → uAt 8 cb4 off = uAt 8 cb off := by
    intro off h1 h2
    refine uAt_of_sl 8 _ _ off 8 (Nat.le_refl _) ?_
    have e : ∀ l : List (BitVec 8), sl l off 8 = sl (sl l 96 304) (off - 96) 8 := fun l => by
      rw [sl_sl _ _ _ _ _ (by omega), show 96 + (off - 96) = off by omega]
    rw [e cb4, keep4, ← e cb]
  refine K _ _ _ _ _ cb4 hr
    { r19 := by rw [hc]; exact e19
      r22 := e22
      r23 := e23
      r24 := by rw [k24, hc]
      r27 := e27
      r28 := e28
      vk := ((hv'.upd 31#5 _ (by decide)).upd 30#5 _ (by decide)).upd 30#5 _ (by decide)
      hi := ?_
      mem := by unfold FinMem; rw [hc]; exact Satisfies.of_eq m4 (by ac_rfl)
      len := by rw [hcb4, splice_length _ _ _ (by omega), hl3]
      rep := ?_
      tag := by rw [hcb4, sl_splice_same _ _ _ _ (by omega) tl]
      code := hCL4 }
  · simp only [ne_cmp, e22, e23, show (0x000#12 : BitVec 12).zeroExtend 64 = 0#64 from rfl,
      show (0x10#5 : BitVec 5).zeroExtend 64 = 16#64 from rfl]
    by_cases h1 : s0.regs.regs 1#5 = 0#64
    · simp [h1, ConditionHolds, PState.ofBits4]
      try decide
    · rw [show decide (s0.regs.regs 1#5 ≠ 0#64) = true by simp [h1], if_pos rfl, hi_cmp]
      simp [h1]
  · refine ⟨?_, ?_, ?_, rfl⟩
    · exact ghashRep_keep hgr hcb (by rw [hcb4, splice_length _ _ _ (by omega), hl3]) keep4
    · rw [k8 384 (by omega) (by omega)]; exact h384
    · rw [k8 392 (by omega) (by omega)]; exact h392

end AesGcmAll128.B

end
end

section
section
/-! # `CRYPTO_gcm128_finish`: prologue and the three ways to the lengths block -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmAll128.B

open AesGcmDebian hiding publicOk internalOk withData EnvOk armv8GcmSpec CryptGhost gcmAadLateSpec gcmAadLongSpec gcmAadSpec gcmCryptLongSpec gcmCryptSpec gcmCtx gcmCtxV gcmFinishBadSpec gcmFinishSpec gcmInitSpec GcmOk GcmRep gcmSetivSpec gcmTagSpec GcmView gotDirect HooksOk hwGcmSpec MresOk ViewStep
open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw Sp80038D Fips197
variable {cpu : Arm64.V2.Cpu} [HasBits cpu]

/-- Two stores to adjacent saved words. -/
theorem words_write2 {m : Memory} {a : BitVec 64} {ws : List (BitVec 64)} {F : SepProp}
    (h : m ⊨ (a ↦ₛ words ws) ∗ F) (i : Nat) (hi : i + 1 < ws.length) (x y : BitVec 64) :
    m.canWrite (a + BitVec.ofNat 64 (8 * i)) 8 = true ∧
      m.canWrite (a + BitVec.ofNat 64 (8 * i) + 8#64) 8 = true ∧
      ((m.write64 (a + BitVec.ofNat 64 (8 * i)) x).write64 (a + BitVec.ofNat 64 (8 * i) + 8#64) y ⊨
        (a ↦ₛ words ((ws.set i x).set (i + 1) y)) ∗ F) := by
  have e : a + BitVec.ofNat 64 (8 * i) + 8#64 = a + BitVec.ofNat 64 (8 * (i + 1)) :=
    add_add_ofNat a (8 * i) 8
  have h1 := words_write h i (by omega) x
  have h2 := words_write h (i + 1) hi y
  have h3 := words_write h1.2 (i + 1) (by simpa using hi) y
  rw [e]
  exact ⟨h1.1, h2.1, h3.2⟩

theorem ten {α : Type} (ws : List α) (h : ws.length = 10) :
    ∃ a b c d e f g i j k, ws = [a, b, c, d, e, f, g, i, j, k] := by
  match ws, h with
  | [a, b, c, d, e, f, g, i, j, k], _ => exact ⟨a, b, c, d, e, f, g, i, j, k, rfl⟩

/-- The relocation of a `bl sym` at `off`. -/
def blChk (off : Nat) (sym : String) : Bool :=
  match T.relocAt? off with
  | some r => (r.kind == .call26) && (r.sym == sym) && (r.addend == 0) && (T.b2bNext? r).isNone
  | none => false

/-- `bl sym` at `off`, for an external function `sym`. -/
theorem bl_ext {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) {off : Nat} {sym : String}
    (hc : blChk off sym = true) (hsym : lookup sym opensslDebianAesGcmAllText.symbols = none)
    (hw : T.wordAt off = 0x94000000#32)
    {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
    (hCL : (P pl ex).CodeLoaded m)
    (h : Reach cpu (P pl ex) (mkS s0 (pl.ρ sym)
      (upd r 30#5 (pl.base + BitVec.ofNat 64 (off + 4))) sp ps m v) Q) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 off) r sp ps m v) Q := by
  have _hc : CpuHas [Arm64.V2.Hwcap.FP, Arm64.V2.Hwcap.ASIMD] cpu := HasBits.h
  unfold blChk at hc
  split at hc
  · rename_i r1 h1
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hc
    obtain ⟨⟨⟨k, es⟩, ea⟩, hb⟩ := hc
    have f := fetch_bl hP hCL h1 k hb hw
    refine Reach.mk hrun f ?_
    rw [ex_bl, target_extern es ea hsym, pc4,
      show pl.base + BitVec.ofNat 64 off + (pl.ρ sym - (pl.base + BitVec.ofNat 64 off)) =
        pl.ρ sym by rw [BitVec.add_comm, BitVec.sub_add_cancel]]
    exact h
  · cases hc

theorem memset_blChk : blChk 63528 "memset" = true := by unfold blChk; decide +kernel
theorem memset_nosym : lookup "memset" opensslDebianAesGcmAllText.symbols = none := by decide +kernel

/-! ## The hash facts -/

/-- The block `S` whose encryption is the tag. -/
abbrev finS (key A C : List (BitVec 8)) : BitVec 128 :=
  ghashBytes (hashKey key) (zeroPad16 A ++ zeroPad16 C ++ lenBlock A.length C.length)

/-- With pending ciphertext bytes (`mres ≠ 0`). -/
theorem hash_mres {cb key iv A : List (BitVec 8)} {ct : Option (List (BitVec 8))}
    (h : MsgRep cb key iv A ct) (hm : uAt 4 cb 376 ≠ 0) (n : Nat)
    (hn : n = (uAt 4 cb 376 + 15) / 16 * 16) :
    ghashFrom (hashKey key) (sl cb 64 16)
      (sl cb 400 (uAt 4 cb 376) ++ (List.replicate (n - uAt 4 cb 376) 0 ++
        lenBlock A.length (ct.getD []).length)) = bytesOfBlock (finS key A (ct.getD [])) := by
  obtain ⟨_, _, _, _, _, h32, h16, h0, hct⟩ := h
  cases ct with
  | none =>
    exact absurd (h0 (by simp)) hm
  | some C =>
    simp only [Option.getD_some] at h16 h0 ⊢
    obtain ⟨_, hf⟩ := hct
    have hc : C.length % 16 ≠ 0 := fun e => hm (h0 e)
    have hz : zeroPad16 C = C ++ List.replicate (n - uAt 4 cb 376) 0 := by
      unfold zeroPad16
      rw [show (16 - C.length % 16) % 16 = n - uAt 4 cb 376 by omega]
    have := hf (List.replicate (n - uAt 4 cb 376) 0 ++ lenBlock A.length C.length) (by
      rw [List.length_append, List.length_replicate, lenBlock_length]; omega)
    rw [this]
    unfold finS
    rw [hz]
    simp only [List.append_assoc]

/-- With no pending ciphertext bytes and no pending AAD bytes. -/
theorem hash_zero {cb key iv A : List (BitVec 8)} {ct : Option (List (BitVec 8))}
    (h : MsgRep cb key iv A ct) (hm : uAt 4 cb 376 = 0) (ha : uAt 4 cb 380 = 0) :
    ghashFrom (hashKey key) (sl cb 64 16) (lenBlock A.length (ct.getD []).length) =
      bytesOfBlock (finS key A (ct.getD [])) := by
  obtain ⟨_, _, _, _, _, h32, h16, h0, hct⟩ := h
  cases ct with
  | none =>
    obtain ⟨h1, h2⟩ := hct
    have hA : A.length % 16 = 0 := by omega
    show ghashFrom _ (sl cb 64 16) _ = _
    rw [show sl cb 64 16 = aadXi (hashKey key) A from h2, aadXi_whole _ _ hA,
      ghashFrom_ghashBytes _ _ _ (zeroPad16_length_mod A)]
    unfold finS
    simp [zeroPad16]
  | some C =>
    simp only [Option.getD_some] at h16 h0 ⊢
    obtain ⟨_, hf⟩ := hct
    have hc : C.length % 16 = 0 := by omega
    have := hf (lenBlock A.length C.length) (by rw [hm, lenBlock_length])
    rw [hm, List.take_zero, List.nil_append] at this
    rw [this]
    unfold finS
    rw [zeroPad16_of_mod C hc]

/-- With pending AAD bytes, after the multiplication of `Xi`. -/
theorem hash_ares {cb key iv A : List (BitVec 8)} {ct : Option (List (BitVec 8))}
    (h : MsgRep cb key iv A ct) (ha : uAt 4 cb 380 ≠ 0) :
    ghashFrom (hashKey key)
      (bytesOfBlock (Sp80038D.mul (blockOfBytes (sl cb 64 16)) (hashKey key)))
      (lenBlock A.length (ct.getD []).length) = bytesOfBlock (finS key A (ct.getD [])) := by
  obtain ⟨_, _, _, _, _, h32, h16, h0, hct⟩ := h
  cases ct with
  | none =>
    obtain ⟨h1, h2⟩ := hct
    have hA : A.length % 16 ≠ 0 := by omega
    show ghashFrom _ (bytesOfBlock (Sp80038D.mul (blockOfBytes (sl cb 64 16)) _)) _ = _
    rw [show sl cb 64 16 = aadXi (hashKey key) A from h2, aadXi_part _ _ hA,
      ghashFrom_ghashBytes _ _ _ (zeroPad16_length_mod A)]
    unfold finS
    simp [zeroPad16]
  | some C => exact absurd hct.1 ha

theorem round16 (m : Nat) (h0 : m ≠ 0) (h : m < 32) :
    (BitVec.ofNat 32 m + (0x00f#12 : BitVec 12).zeroExtend 32) &&&
      (0xfffffff0fffffff0#64 : BitVec 64).truncate 32 = BitVec.ofNat 32 ((m + 15) / 16 * 16) := by
  have : 0 < m := by omega
  interval_cases m <;> rfl

/-! ## The body -/

theorem finish_body {pl : Placement} {ex : String → Option (State → State)} (hE : EnvOk pl ex)
    {cfg : GcmCfg} (hcfg : CfgCpu cpu cfg) {s0 : State}
    (hrc : UserSpace.Range (s0.regs.regs 0#5) 448) (hro : Bnd (roData pl)) (hrun : s0.status = .Running) (hal : s0.sp &&& 0b1111#64 = 0#64)
    (hCL : (P pl ex).CodeLoaded s0.mem) {F : SepProp} {kp : BitVec 64}
    {key iv A : List (BitVec 8)} {ct : Option (List (BitVec 8))} {cb : List (BitVec 8)}
    (hcb : cb.length = 448)
    (hR : gcmRepAll cfg pl (s0.regs.regs 0#5) kp cb ⟨key, some iv, A, ct⟩)
    (hm : s0.mem ⊨ (s0.regs.regs 0#5 ↦ₛ cb) ∗ memRegion (s0.sp - 4176#64) 4176 ∗
      roData pl ∗ F)
    {Q : State → Prop} (K : FinK cpu cfg pl ex s0 F kp key (tagBlock key iv A (ct.getD [])) Q) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 63276) s0.regs.regs s0.sp s0.pstate
      s0.mem s0.vregs.regs) Q := by
  have _hc : CpuHas [Arm64.V2.Hwcap.FP, Arm64.V2.Hwcap.ASIMD] cpu := HasBits.h
  have hP := placeable hE
  have hTal := sp80_al hal
  obtain ⟨hgr, h384, h392, hmsg⟩ := hR
  dsimp only at hgr h384 h392 hmsg
  have hA : uAt 8 cb 48 = A.length := hmsg.2.1
  have hC : uAt 8 cb 56 = (ct.getD []).length := hmsg.2.2.1
  have hm32 : uAt 4 cb 376 < 32 := hmsg.2.2.2.2.2.1
  have htag : tagBlock key iv A (ct.getD []) =
      xorBytes (sl cb 32 16) (bytesOfBlock (finS key A (ct.getD []))) := by
    rw [tagBlock_eq]
    congr 1
    exact hmsg.1.symm
  generalize hc : s0.regs.regs 0#5 = c at hm
  -- the save area
  have hm1 := sat_sep_mono (Satisfies.of_eq hm
    (Q := memRegion (s0.sp - 4176#64) 4176 ∗ ((c ↦ₛ cb) ∗
      roData pl ∗ F)) (by ac_rfl))
    (memRegion_split (s0.sp - 4176#64) 4096 80 (by omega))
  have eT : s0.sp - 4176#64 + BitVec.ofNat 64 4096 = s0.sp - 80#64 := by bv_omega
  rw [eT] at hm1
  obtain ⟨ws, hwl, hm2⟩ := sat_words (n := 10) (a := s0.sp - 80#64)
    (F := memRegion (s0.sp - 4176#64) 4096 ∗ ((c ↦ₛ cb) ∗
      roData pl ∗ F))
    (Satisfies.of_eq hm1 (by ac_rfl)) (by omega)
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, rfl⟩ := ten ws hwl
  have espT : s0.sp + 0xffffffffffffffb0#64 = s0.sp - 80#64 := by bv_omega
  -- paciasp
  refine Reach.mk hrun (fin_f hP hCL 0 63276 (ins := .hint 0x19#7) rfl (by omega) rfl) ?_
  rw [ex_hint, pc4]
  -- stp x29, x30, [sp, #-0x50]!
  have s01 := words_write2 hm2 0 (by simp) (s0.regs.regs 29#5) (s0.regs.regs 30#5)
  rw [show s0.sp - 80#64 + BitVec.ofNat 64 (8 * 0) = s0.sp - 80#64 from BitVec.add_zero _] at s01
  refine Reach.mkC hrun hCL (fin_f hP hCL 1 63280
    (ins := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp 0xffffffffffffffb0#64)) rfl
    (by omega) rfl) fun hCL1 => ?_
  rw [ex_stp64_pre_sp _ _ (by decide) (by decide) _ hal (by rw [espT]; exact s01.1)
    (by rw [espT]; exact s01.2.1), espT] at hCL1 ⊢
  rw [pc4]
  have m1 := s01.2.2
  simp only [mkS_mem] at hCL1
  generalize (Memory.write64 (s0.mem.write64 (s0.sp - 80#64) (s0.regs.regs 29#5))
    (s0.sp - 80#64 + 8#64) (s0.regs.regs 30#5)) = ma at m1 hCL1 ⊢
  -- mov x29, sp
  refine Reach.mk hrun (fin_f hP hCL1 2 63284
    (ins := .addSubImm .W64 .ADD (.gpr 29#5) .sp 0x000#12 false) rfl (by omega) rfl) ?_
  rw [ex_add_gpr_sp _ (by decide), pc4]
  -- stp x19, x20, [sp, #0x10]
  have s23 := words_write2 m1 2 (by simp) (s0.regs.regs 19#5) (s0.regs.regs 20#5)
  refine Reach.mkC hrun hCL1 (fin_f hP hCL1 3 63288
    (ins := .stp .W64 (.gpr 19#5) (.gpr 20#5) (.Offset .sp 0x10#64)) rfl (by omega) rfl)
    fun hCL2 => ?_
  rw [ex_stp64_sp _ _ (by decide) (by decide) _ hTal (by exact s23.1) (by exact s23.2.1)]
    at hCL2 ⊢
  simp (config := {decide := true}) only [upd_apply, if_true, if_false, mkS_mem] at hCL2 ⊢
  rw [pc4]
  have m2 : ((ma.write64 (s0.sp - 80#64 + 0x10#64) (s0.regs.regs 19#5)).write64
      (s0.sp - 80#64 + 0x10#64 + 8#64) (s0.regs.regs 20#5)) ⊨ _ := s23.2.2
  generalize ((ma.write64 (s0.sp - 80#64 + 0x10#64) (s0.regs.regs 19#5)).write64
      (s0.sp - 80#64 + 0x10#64 + 8#64) (s0.regs.regs 20#5)) = mb at m2 hCL2 ⊢
  -- mov x19, x0
  refine Reach.mk hrun (fin_f hP hCL2 4 63292
    (ins := .logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 0#5) .LSL 0) rfl (by omega) rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  -- stp x21, x22, [sp, #0x20]
  have s45 := words_write2 m2 4 (by simp) (s0.regs.regs 21#5) (s0.regs.regs 22#5)
  refine Reach.mkC hrun hCL2 (fin_f hP hCL2 5 63296
    (ins := .stp .W64 (.gpr 21#5) (.gpr 22#5) (.Offset .sp 0x20#64)) rfl (by omega) rfl)
    fun hCL3 => ?_
  rw [ex_stp64_sp _ _ (by decide) (by decide) _ hTal (by exact s45.1) (by exact s45.2.1)]
    at hCL3 ⊢
  simp (config := {decide := true}) only [upd_apply, if_true, if_false, mkS_mem] at hCL3 ⊢
  rw [pc4]
  have m3 : ((mb.write64 (s0.sp - 80#64 + 0x20#64) (s0.regs.regs 21#5)).write64
      (s0.sp - 80#64 + 0x20#64 + 8#64) (s0.regs.regs 22#5)) ⊨ _ := s45.2.2
  generalize ((mb.write64 (s0.sp - 80#64 + 0x20#64) (s0.regs.regs 21#5)).write64
      (s0.sp - 80#64 + 0x20#64 + 8#64) (s0.regs.regs 22#5)) = mc at m3 hCL3 ⊢
  -- mov x22, x1
  refine Reach.mk hrun (fin_f hP hCL3 6 63300
    (ins := .logicalShift .W64 .ORR (.gpr 22#5) .xzr (.gpr 1#5) .LSL 0) rfl (by omega) rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  -- stp x23, x24, [sp, #0x30]
  have s67 := words_write2 m3 6 (by simp) (s0.regs.regs 23#5) (s0.regs.regs 24#5)
  refine Reach.mkC hrun hCL3 (fin_f hP hCL3 7 63304
    (ins := .stp .W64 (.gpr 23#5) (.gpr 24#5) (.Offset .sp 0x30#64)) rfl (by omega) rfl)
    fun hCL4 => ?_
  rw [ex_stp64_sp _ _ (by decide) (by decide) _ hTal (by exact s67.1) (by exact s67.2.1)]
    at hCL4 ⊢
  simp (config := {decide := true}) only [upd_apply, if_true, if_false, mkS_mem] at hCL4 ⊢
  rw [pc4]
  have m4 : ((mc.write64 (s0.sp - 80#64 + 0x30#64) (s0.regs.regs 23#5)).write64
      (s0.sp - 80#64 + 0x30#64 + 8#64) (s0.regs.regs 24#5)) ⊨ _ := s67.2.2
  generalize ((mc.write64 (s0.sp - 80#64 + 0x30#64) (s0.regs.regs 23#5)).write64
      (s0.sp - 80#64 + 0x30#64 + 8#64) (s0.regs.regs 24#5)) = md at m4 hCL4 ⊢
  -- mov x23, x2
  refine Reach.mk hrun (fin_f hP hCL4 8 63308
    (ins := .logicalShift .W64 .ORR (.gpr 23#5) .xzr (.gpr 2#5) .LSL 0) rfl (by omega) rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  -- stp x25, x26, [sp, #0x40]
  have s89 := words_write2 m4 8 (by simp) (s0.regs.regs 25#5) (s0.regs.regs 26#5)
  refine Reach.mkC hrun hCL4 (fin_f hP hCL4 9 63312
    (ins := .stp .W64 (.gpr 25#5) (.gpr 26#5) (.Offset .sp 0x40#64)) rfl (by omega) rfl)
    fun hCL5 => ?_
  rw [ex_stp64_sp _ _ (by decide) (by decide) _ hTal (by exact s89.1) (by exact s89.2.1)]
    at hCL5 ⊢
  simp (config := {decide := true}) only [upd_apply, if_true, if_false, mkS_mem] at hCL5 ⊢
  rw [pc4]
  have m5 : ((md.write64 (s0.sp - 80#64 + 0x40#64) (s0.regs.regs 25#5)).write64
      (s0.sp - 80#64 + 0x40#64 + 8#64) (s0.regs.regs 26#5)) ⊨ _ := s89.2.2
  generalize ((md.write64 (s0.sp - 80#64 + 0x40#64) (s0.regs.regs 25#5)).write64
      (s0.sp - 80#64 + 0x40#64 + 8#64) (s0.regs.regs 26#5)) = m' at m5 hCL5 ⊢
  -- the memory from here on
  have hF : FinMem pl s0 F m' cb := by
    unfold FinMem finSav
    rw [hc]
    exact Satisfies.of_eq m5 (by
      simp only [List.set_cons_zero, List.set_cons_succ]
      ac_rfl)
  clear m1 m2 m3 m4 m5 s01 s23 s45 s67 s89 hm hm1 hm2
  have rd : Readable m' c cb := by
    have := hF
    unfold FinMem at this
    rw [hc] at this
    exact readable_of_rw this
  obtain ⟨x, hx⟩ : ∃ x, m'.read64 (c + 48#64) = x := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, m'.read64 (c + 56#64) = y := ⟨_, rfl⟩
  have hxA : x.toNat = A.length := by
    rw [← hx, ← hA]; exact read64_uAt rd 48 (by omega)
  have hyC : y.toNat = (ct.getD []).length := by
    rw [← hy, ← hC]; exact read64_uAt rd 56 (by omega)
  have h376 : m'.read32 (c + 376#64) = BitVec.ofNat 32 (uAt 4 cb 376) := by
    apply BitVec.eq_of_toNat_eq
    rw [show (376#64 : BitVec 64) = BitVec.ofNat 64 376 from rfl, read32_uAt rd 376 (by omega),
      BitVec.toNat_ofNat]
    omega
  -- ldp x21, x20, [x0, #0x30]
  refine Reach.mk hrun (fin_f hP hCL5 10 63316
    (ins := .ldp .W64 false (.gpr 21#5) (.gpr 20#5) (.Offset (.gpr 0#5) 0x30#64)) rfl
    (by omega) rfl) ?_
  have e56 : c + 48#64 + 8#64 = c + 56#64 := by rw [BitVec.add_assoc]; rfl
  rw [ex_ldp64_gpr _ _ _ (by decide) (by decide) (by decide) _
    (by simp (config := {decide := true}) only [upd_apply, if_true, if_false, hc]
        exact canRead_slice rd 48 8 (by omega))
    (by simp (config := {decide := true}) only [upd_apply, if_true, if_false, hc, e56]
        exact canRead_slice rd 56 8 (by omega))]
  simp (config := {decide := true}) only [upd_apply, if_true, if_false, hc, e56, hx, hy]
  rw [pc4]
  -- ldr w2, [x0, #0x178]
  refine Reach.mk hrun (fin_f hP hCL5 11 63320
    (ins := .ldr .W32 .W32 false (.gpr 2#5) (.Offset (.gpr 0#5) 0x178#64)) rfl (by omega) rfl) ?_
  rw [ex_ldrw _ _ (by decide) (by decide) _
    (by simp (config := {decide := true}) only [upd_apply, if_true, if_false, hc]
        exact canRead_slice rd 376 4 (by omega))]
  simp (config := {decide := true}) only [upd_apply, if_true, if_false, hc, h376]
  rw [pc4]
  -- lsl x21, x21, #3
  refine Reach.mk hrun (fin_f hP hCL5 12 63324
    (ins := .bitfield .W64 .UBFM (.gpr 21#5) (.gpr 21#5) 61 60) rfl (by omega) rfl) ?_
  rw [ex_ubfm_lsl3 _ _ (by decide) (by decide), pc4]
  -- lsl x20, x20, #3
  refine Reach.mk hrun (fin_f hP hCL5 13 63328
    (ins := .bitfield .W64 .UBFM (.gpr 20#5) (.gpr 20#5) 61 60) rfl (by omega) rfl) ?_
  rw [ex_ubfm_lsl3 _ _ (by decide) (by decide), pc4]
  simp (config := {decide := true}) only [upd_apply, if_true, if_false]
  -- the registers
  obtain ⟨r, hr⟩ : ∃ r : BitVec 5 → BitVec 64, r =
      upd (upd (upd (upd (upd (upd (upd (upd (upd s0.regs.regs 29#5
        (s0.sp - 80#64 + (0x000#12 : BitVec 12).zeroExtend 64)) 19#5 c) 22#5 (s0.regs.regs 1#5))
        23#5 (s0.regs.regs 2#5)) 21#5 x) 20#5 y)
        2#5 ((BitVec.ofNat 32 (uAt 4 cb 376)).zeroExtend 64)) 21#5 (x <<< 3)) 20#5 (y <<< 3) :=
    ⟨_, rfl⟩
  rw [← hr]
  have hreg : FinRegs s0 A.length (ct.getD []).length r := by
    constructor
    · rw [hr, hc]; simp (config := {decide := true}) only [upd_apply, if_true, if_false]
    · exact ⟨y, hyC, by rw [hr]; simp (config := {decide := true}) only [upd_apply, if_true, if_false]⟩
    · exact ⟨x, hxA, by rw [hr]; simp (config := {decide := true}) only [upd_apply, if_true, if_false]⟩
    · rw [hr]; simp (config := {decide := true}) only [upd_apply, if_true, if_false]
    · rw [hr]; simp (config := {decide := true}) only [upd_apply, if_true, if_false]
    · rw [hr]; simp (config := {decide := true}) only [upd_apply, if_true, if_false]
    · rw [hr]; simp (config := {decide := true}) only [upd_apply, if_true, if_false]
  have r0 : r 0#5 = c := by
    rw [hr]; simp (config := {decide := true}) only [upd_apply, if_true, if_false, hc]
  have r2 : r 2#5 = (BitVec.ofNat 32 (uAt 4 cb 376)).zeroExtend 64 := by
    rw [hr]; simp (config := {decide := true}) only [upd_apply, if_true, if_false]
  clear hr
  have hv : VK s0 s0.vregs.regs := fun _ _ _ => rfl
  have r2t : (r 2#5).truncate 32 = BitVec.ofNat 32 (uAt 4 cb 376) := by
    rw [r2]
    apply BitVec.eq_of_toNat_eq
    simp <;> omega
  have tail := fun (n : Nat) (hn : n = 0 ∨ n = 16 ∨ n = 32) =>
    fun (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory) (cb1 : List (BitVec 8))
      (h : PreLen pl s0 F m cb cb1 key A.length (ct.getD []).length n (finS key A (ct.getD []))) =>
    fin_tail (ex := ex) hE hcfg hal (kp := kp) (key := key)
      (tag := tagBlock key iv A (ct.getD [])) (Q := Q) K hcb hgr h384 h392 hrc hro s0 hrun r ps m
      s0.vregs.regs htag hn h
  -- cbnz w2
  refine Reach.mk hrun (fin_f hP hCL5 14 63332
    (ins := .cbz .W32 true (.gpr 2#5) 0xac#64) rfl (by omega) rfl) ?_
  rw [ex_cbnz32' _ (by decide), r2t]
  by_cases hz : uAt 4 cb 376 = 0
  · rw [if_pos (by rw [hz]), pc4]
    -- ldr w0, [x0, #0x17c]
    obtain ⟨a, ha⟩ : ∃ a, m'.read32 (c + 380#64) = a := ⟨_, rfl⟩
    have haN : a.toNat = uAt 4 cb 380 := by
      rw [← ha]; exact read32_uAt rd 380 (by omega)
    refine Reach.mk hrun (fin_f hP hCL5 15 63336
      (ins := .ldr .W32 .W32 false (.gpr 0#5) (.Offset (.gpr 0#5) 0x17c#64)) rfl (by omega) rfl) ?_
    rw [ex_ldrw _ _ (by decide) (by decide) _
      (by rw [r0]; exact canRead_slice rd 380 4 (by omega)), r0, ha, pc4]
    -- cbnz w0
    refine Reach.mk hrun (fin_f hP hCL5 16 63340
      (ins := .cbz .W32 true (.gpr 0#5) 0x84#64) rfl (by omega) rfl) ?_
    rw [ex_cbnz32' _ (by decide)]
    have at32 : (upd r 0#5 (a.zeroExtend 64) 0#5).truncate 32 = a := by
      rw [upd_same]
      apply BitVec.eq_of_toNat_eq
      have := a.isLt
      simp <;> omega
    rw [at32]
    have hreg0 := hreg.upd 0#5 (a.zeroExtend 64) (by decide)
    generalize upd r 0#5 (a.zeroExtend 64) = r1 at hreg0 ⊢
    by_cases haz : a = 0#32
    · rw [if_pos haz, pc4]
      have ha0 : uAt 4 cb 380 = 0 := by rw [← haN, haz]; rfl
      -- add x25, x19, #0x190
      refine Reach.mk hrun (fin_f hP hCL5 17 63344
        (ins := .addSubImm .W64 .ADD (.gpr 25#5) (.gpr 19#5) 0x190#12 false) rfl (by omega) rfl) ?_
      rw [ex_add_imm _ _ (by decide) (by decide), pc4]
      refine Reach.mk hrun (fin_f hP hCL5 18 63348
        (ins := .addSubImm .W64 .ADD (.gpr 26#5) (.gpr 19#5) 0x060#12 false) rfl (by omega) rfl) ?_
      rw [ex_add_imm _ _ (by decide) (by decide), pc4]
      refine Reach.mk hrun (fin_f hP hCL5 19 63352
        (ins := .addSubImm .W64 .ADD (.gpr 24#5) (.gpr 19#5) 0x040#12 false) rfl (by omega) rfl) ?_
      rw [ex_add_imm _ _ (by decide) (by decide), pc4]
      refine Reach.mk hrun (fin_f hP hCL5 20 63356
        (ins := .moveWide .W64 .MOVZ (.gpr 3#5) 0x0010#16 0) rfl (by omega) rfl) ?_
      rw [ex_movz64 _ (by decide), pc4]
      refine Reach.mk hrun (fin_f hP hCL5 21 63360
        (ins := .moveWide .W64 .MOVZ (.gpr 4#5) 0x0000#16 0) rfl (by omega) rfl) ?_
      rw [ex_movz64 _ (by decide), pc4]
      have r19 := hreg0.r19
      rw [hc] at r19
      refine tail 0 (Or.inl rfl) _ _ m' cb
        { mem := hF, len := hcb, keep := rfl, ek := rfl,
          hash := by
            show ghashFrom _ _ (sl cb 400 0 ++ _) = _
            rw [show sl cb 400 0 = [] from rfl, List.nil_append]
            exact hash_zero hmsg hz ha0 }
        (((((hreg0.upd 25#5 _ (by decide)).upd 26#5 _ (by decide)).upd 24#5 _ (by decide)).upd
          3#5 _ (by decide)).upd 4#5 _ (by decide)) hv ?_ ?_ ?_ ?_ ?_ hCL5
      all_goals simp (config := {decide := true}) only [upd_apply, if_true, if_false, r19, hc]
      all_goals rfl
    · rw [if_neg haz]
      have ha0 : uAt 4 cb 380 ≠ 0 := by
        rw [← haN]; intro e; exact haz (BitVec.eq_of_toNat_eq e)
      rw [show pl.base + BitVec.ofNat 64 63340 + 0x84#64 = pl.base + BitVec.ofNat 64 63472
        from pc_add _ 63340 132]
      have r19 := hreg0.r19
      rw [hc] at r19
      have f368 : m'.read64 (c + 368#64) =
          opensslDebianAesGcmAllLib.fnAddr pl (gmultName cfg.pmull) :=
        read64_fn rd 368 (by omega) (ghashRep_368 hgr)
      -- ldr x2, [x19, #0x170]
      refine Reach.mk hrun (fin_f hP hCL5 49 63472
        (ins := .ldr .W64 .X64 false (.gpr 2#5) (.Offset (.gpr 19#5) 0x170#64)) rfl
        (by omega) rfl) ?_
      rw [ex_ldr64_gpr _ _ (by decide) (by decide) _
        (by rw [r19]; exact canRead_slice rd 368 8 (by omega)), r19, f368, pc4]
      refine Reach.mk hrun (fin_f hP hCL5 50 63476
        (ins := .addSubImm .W64 .ADD (.gpr 26#5) (.gpr 19#5) 0x060#12 false) rfl (by omega) rfl) ?_
      rw [ex_add_imm _ _ (by decide) (by decide), pc4]
      refine Reach.mk hrun (fin_f hP hCL5 51 63480
        (ins := .addSubImm .W64 .ADD (.gpr 24#5) (.gpr 19#5) 0x040#12 false) rfl (by omega) rfl) ?_
      rw [ex_add_imm _ _ (by decide) (by decide), pc4]
      refine Reach.mk hrun (fin_f hP hCL5 52 63484
        (ins := .logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 26#5) .LSL 0) rfl (by omega) rfl) ?_
      rw [ex_mov _ _ (by decide) (by decide), pc4]
      refine Reach.mk hrun (fin_f hP hCL5 53 63488
        (ins := .logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 24#5) .LSL 0) rfl (by omega) rfl) ?_
      rw [ex_mov _ _ (by decide) (by decide), pc4]
      refine Reach.mk hrun (fin_f hP hCL5 54 63492
        (ins := .addSubImm .W64 .ADD (.gpr 25#5) (.gpr 19#5) 0x190#12 false) rfl (by omega) rfl) ?_
      rw [ex_add_imm _ _ (by decide) (by decide), pc4]
      refine Reach.mk hrun (fin_f hP hCL5 55 63496 (ins := .blr (.gpr 2#5)) rfl (by omega) rfl) ?_
      rw [ex_blr _ _ _ _ _ _ _ _ _ (by decide), pc4]
      have hF' := hF
      unfold FinMem at hF'
      rw [hc] at hF'
      refine call_gmult (c := c) (cb := cb) (H := hashKey key) (pm := cfg.pmull) (hcpu := reqPmull_of hcfg)
        (F := ((s0.sp - 80#64) ↦ₛ words (finSav s0)) ∗ memRegion (s0.sp - 4176#64) 4096 ∗ F) hE
        (by simp (config := {decide := true}) only [upd_apply, if_true, if_false])
        (by simp (config := {decide := true}) only [upd_apply, if_true, if_false, r19]; rfl)
        (by simp (config := {decide := true}) only [upd_apply, if_true, if_false, r19]; rfl)
        hrun hTal hCL5 hcb (ghashRep_ht hgr) (hc ▸ hrc) hro (Satisfies.of_eq hF' (by ac_rfl)) fun sf hret hm3 => ?_
      have hpc : sf.pc = pl.base + BitVec.ofNat 64 63500 := by
        rw [hret.pc]; simp (config := {decide := true}) only [upd_apply, if_true, if_false]
      have k19 : sf.regs.regs 19#5 = c := by
        rw [hret.kept _ (by decide) (by decide)]
        simp (config := {decide := true}) only [upd_apply, if_true, if_false, r19]
      have k24 : sf.regs.regs 24#5 = c + 64#64 := by
        rw [hret.kept _ (by decide) (by decide)]
        simp (config := {decide := true}) only [upd_apply, if_true, if_false, r19]; rfl
      have k25 : sf.regs.regs 25#5 = c + 400#64 := by
        rw [hret.kept _ (by decide) (by decide)]
        simp (config := {decide := true}) only [upd_apply, if_true, if_false, r19]; rfl
      have k26 : sf.regs.regs 26#5 = c + 96#64 := by
        rw [hret.kept _ (by decide) (by decide)]
        simp (config := {decide := true}) only [upd_apply, if_true, if_false, r19]; rfl
      have hreg' : FinRegs s0 A.length (ct.getD []).length sf.regs.regs := by
        refine FinRegs.ret ?_ hret.kept
        exact ((((((hreg0.upd 2#5 _ (by decide)).upd 26#5 _ (by decide)).upd 24#5 _
          (by decide)).upd 1#5 _ (by decide)).upd 0#5 _ (by decide)).upd 25#5 _
          (by decide)).upd 30#5 _ (by decide)
      have hv' : VK s0 sf.vregs.regs := hv.ret hret.vkept
      have hsp := hret.sp
      have hr' := hret.running
      have hCL6 := hret.code
      refine Reach.congr (mkS_self sf) ?_
      rw [hpc, hsp]
      clear hret
      generalize sf.regs.regs = r' at hreg' k19 k24 k25 k26 ⊢
      generalize sf.vregs.regs = v' at hv' ⊢
      generalize sf.pstate = ps'
      generalize sf.mem = m6 at hm3 hCL6 ⊢
      obtain ⟨cb1, hcb1⟩ : ∃ cb1, cb1 = splice cb 64
        (bytesOfBlock (Sp80038D.mul (blockOfBytes (sl cb 64 16)) (hashKey key))) := ⟨_, rfl⟩
      rw [← hcb1] at hm3
      -- b
      refine Reach.mk hr' (fin_f hP hCL6 56 63500
        (ins := .b 0xffffffffffffff70#64) rfl (by omega) rfl) ?_
      rw [ex_b, show pl.base + BitVec.ofNat 64 63500 + 0xffffffffffffff70#64 =
        pl.base + BitVec.ofNat 64 63356 by
          rw [show (63500 : Nat) = 63356 + 144 from rfl, BitVec.ofNat_add, BitVec.add_assoc,
            BitVec.add_assoc]
          congr 1]
      refine Reach.mk hr' (fin_f hP hCL6 20 63356
        (ins := .moveWide .W64 .MOVZ (.gpr 3#5) 0x0010#16 0) rfl (by omega) rfl) ?_
      rw [ex_movz64 _ (by decide), pc4]
      refine Reach.mk hr' (fin_f hP hCL6 21 63360
        (ins := .moveWide .W64 .MOVZ (.gpr 4#5) 0x0000#16 0) rfl (by omega) rfl) ?_
      rw [ex_movz64 _ (by decide), pc4]
      have bl : (bytesOfBlock (Sp80038D.mul (blockOfBytes (sl cb 64 16)) (hashKey key))).length
          = 16 := bytesOfBlock_length _
      have K' := fin_tail (ex := ex) hE hcfg hal (kp := kp) (key := key)
        (tag := tagBlock key iv A (ct.getD [])) (Q := Q) K hcb hgr h384 h392 hrc hro sf hr'
        (upd (upd r' 3#5 ((0x0010#16 : BitVec 16).zeroExtend 64)) 4#5
          ((0x0000#16 : BitVec 16).zeroExtend 64)) ps' m6 v' (cb1 := cb1) (n := 0)
        (A := A.length) (C := (ct.getD []).length) (S := finS key A (ct.getD [])) htag
        (Or.inl rfl)
        { mem := by
            unfold FinMem; rw [hc]; exact Satisfies.of_eq hm3 (by ac_rfl)
          len := by rw [hcb1, splice_length _ _ _ (by omega), hcb]
          keep := by rw [hcb1, sl_splice_ne _ _ _ _ _ (by omega) (by omega)]
          ek := by rw [hcb1, sl_splice_ne _ _ _ _ _ (by omega) (by omega)]
          hash := by
            rw [show sl cb1 400 0 = [] from rfl, List.nil_append, hcb1,
              sl_splice_same _ _ _ _ (by omega) bl]
            exact hash_ares hmsg ha0 }
        ((hreg'.upd 3#5 _ (by decide)).upd 4#5 _ (by decide)) hv'
        (by simp (config := {decide := true}) only [upd_apply, if_true, if_false, k24, hc])
        (by simp (config := {decide := true}) only [upd_apply, if_true, if_false, k25, hc])
        (by simp (config := {decide := true}) only [upd_apply, if_true, if_false, k26, hc])
        (by simp (config := {decide := true}) only [upd_apply, if_true, if_false])
        (by simp (config := {decide := true}) only [upd_apply, if_true, if_false]) hCL6
      exact K'
  · have hz32 : BitVec.ofNat 32 (uAt 4 cb 376) ≠ 0#32 := by
      intro e
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat] at this
      simp at this; omega
    rw [if_neg hz32, show pl.base + BitVec.ofNat 64 63332 + 0xac#64 =
      pl.base + BitVec.ofNat 64 63504 from pc_add _ 63332 172]
    obtain ⟨mm, hmm⟩ : ∃ mm, uAt 4 cb 376 = mm := ⟨_, rfl⟩
    rw [hmm] at r2 r2t hz hm32
    obtain ⟨n, hn⟩ : ∃ n, (mm + 15) / 16 * 16 = n := ⟨_, rfl⟩
    have hn2 : n = 16 ∨ n = 32 := by omega
    have hmn : mm ≤ n := by omega
    have r19 := hreg.r19
    rw [hc] at r19
    -- add w4, w2, #0xf
    refine Reach.mk hrun (fin_f hP hCL5 57 63504
      (ins := .addSubImm .W32 .ADD (.gpr 4#5) (.gpr 2#5) 0x00f#12 false) rfl (by omega) rfl) ?_
    rw [ex_add32_imm _ _ (by decide) (by decide), r2t, pc4]
    refine Reach.mk hrun (fin_f hP hCL5 58 63508
      (ins := .addSubImm .W64 .ADD (.gpr 25#5) (.gpr 0#5) 0x190#12 false) rfl (by omega) rfl) ?_
    rw [ex_add_imm _ _ (by decide) (by decide), pc4]
    refine Reach.mk hrun (fin_f hP hCL5 59 63512
      (ins := .logicalImm .W32 .AND (.gpr 24#5) (.gpr 4#5) 0xfffffff0fffffff0#64) rfl
      (by omega) rfl) ?_
    rw [ex_and32 _ _ (by decide) (by decide), pc4]
    have w24 : ((upd (upd r 4#5 ((BitVec.ofNat 32 mm +
          (0x00f#12 : BitVec 12).zeroExtend 32).zeroExtend 64)) 25#5
          (upd r 4#5 ((BitVec.ofNat 32 mm + (0x00f#12 : BitVec 12).zeroExtend 32).zeroExtend 64)
            0#5 + (0x190#12 : BitVec 12).zeroExtend 64) 4#5).truncate 32 &&&
          (0xfffffff0fffffff0#64 : BitVec 64).truncate 32) = BitVec.ofNat 32 n := by
      have : ∀ z : BitVec 32, (z.zeroExtend 64).truncate 32 = z := by
        intro z
        apply BitVec.eq_of_toNat_eq
        have := z.isLt
        simp <;> omega
      simp (config := {decide := true}) only [upd_apply, if_true, if_false, this]
      rw [← hn]; exact round16 mm hz hm32
    rw [w24]
    -- add x0, x25, w2, uxtw
    refine Reach.mk hrun (fin_f hP hCL5 60 63516
      (ins := .addSubExt .W64 .ADD (.gpr 0#5) (.gpr 25#5) (.gpr 2#5) .UXTW 0) rfl (by omega)
      rfl) ?_
    rw [ex_add_uxtw _ _ _ (by decide) (by decide) (by decide), pc4]
    refine Reach.mk hrun (fin_f hP hCL5 61 63520
      (ins := .moveWide .W32 .MOVZ (.gpr 1#5) 0x0000#16 0) rfl (by omega) rfl) ?_
    rw [ex_movz32 _ (by decide), pc4]
    refine Reach.mk hrun (fin_f hP hCL5 62 63524
      (ins := .addSubShift .W32 .SUB (.gpr 2#5) (.gpr 24#5) (.gpr 2#5) .LSL 0) rfl (by omega)
      rfl) ?_
    rw [ex_sub32 _ _ _ (by decide) (by decide) (by decide), pc4]
    -- bl memset
    refine bl_ext hP memset_blChk memset_nosym
      (fin_wordAt 63 63528 rfl rfl) hrun hCL5 ?_
    have z32 : ∀ z : BitVec 32, (z.zeroExtend 64).truncate 32 = z := by
      intro z
      apply BitVec.eq_of_toNat_eq
      have := z.isLt
      simp <;> omega
    have hF' := hF
    unfold FinMem at hF'
    rw [hc, carve c cb (400 + mm) (n - mm) (by omega)] at hF'
    have hsl : (sl cb (400 + mm) (n - mm)).length = n - mm := sl_length _ _ _ (by omega)
    have hF2 := sat_sep_mono (Satisfies.of_eq hF'
      (Q := ((c + BitVec.ofNat 64 (400 + mm)) ↦ₛ sl cb (400 + mm) (n - mm)) ∗
        (memRegion (s0.sp - 4176#64) 4096 ∗ (hole c cb (400 + mm) (n - mm) ∗
          ((s0.sp - 80#64) ↦ₛ words (finSav s0)) ∗ roData pl ∗ F)))
      (by ac_rfl)) (bytes_entails_memRegion _ _)
    rw [hsl] at hF2
    have eS : s0.sp - 80#64 - BitVec.ofNat 64 4096 = s0.sp - 4176#64 := by bv_omega
    refine hook_entry hE memset_mem VerifiedLibraries.Musl.cryptoMemsetSpec
      (c + BitVec.ofNat 64 (400 + mm), 0#8, n - mm) (memset_hook (hooksOk hE))
      (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) rfl
      (hole c cb (400 + mm) (n - mm) ∗ ((s0.sp - 80#64) ↦ₛ words (finSav s0)) ∗
        roData pl ∗ F) hrun hTal hCL5 ?_ ?_
    · simp only [VerifiedLibraries.Musl.cryptoMemsetSpec, VerifiedLibraries.Musl.cExtern,
        ProofLib.stackAt, VerifiedLibraries.Musl.externStack, mkS_sp, sepConj_assoc]
      rw [sat_pure_sep, eS]
      refine ⟨⟨?_, ?_, ?_⟩, Satisfies.of_eq hF2 (by ac_rfl)⟩
      · change (mkS _ _ _ _ _ _ _).readReg64 (.gpr 0#5) = _
        rw [mkS_readGpr, if_neg (by decide)]
        simp (config := {decide := true}) only [upd_apply, if_true, if_false, r0, r2, z32]
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      · simp (config := {decide := true}) only [State.readReg32, Reg.x1, mkS, RegFile.read,
          upd_apply, if_true, if_false]
        try rfl
      · change ((mkS _ _ _ _ _ _ _).readReg64 (.gpr 2#5)).toNat = _
        rw [mkS_readGpr, if_neg (by decide)]
        simp (config := {decide := true}) only [upd_apply, if_true, if_false, r2, z32]
        simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    intro sf hret hpost
    simp only [VerifiedLibraries.Musl.cryptoMemsetSpec, VerifiedLibraries.Musl.cExtern,
      ProofLib.stackAt, VerifiedLibraries.Musl.externStack, mkS_sp, sepConj_assoc] at hpost
    rw [sat_pure_sep, eS] at hpost
    obtain ⟨_, hpost⟩ := hpost
    obtain ⟨cb1, hcb1⟩ : ∃ cb1, cb1 = splice cb (400 + mm) (List.replicate (n - mm) 0#8) :=
      ⟨_, rfl⟩
    have hm7 : FinMem pl s0 F sf.mem cb1 := by
      unfold FinMem
      rw [hc, hcb1, ← uncarve c cb _ (400 + mm) (n - mm) (by omega) (by simp)]
      exact Satisfies.of_eq hpost (by ac_rfl)
    have hpc : sf.pc = pl.base + BitVec.ofNat 64 63532 := by
      rw [hret.pc]; simp (config := {decide := true}) only [upd_apply, if_true, if_false]
    have k19 : sf.regs.regs 19#5 = c := by
      rw [hret.kept _ (by decide) (by decide)]
      simp (config := {decide := true}) only [upd_apply, if_true, if_false, r19]
    have k24 : sf.regs.regs 24#5 = (BitVec.ofNat 32 n).zeroExtend 64 := by
      rw [hret.kept _ (by decide) (by decide)]
      simp (config := {decide := true}) only [upd_apply, if_true, if_false]
    have k25 : sf.regs.regs 25#5 = c + 400#64 := by
      rw [hret.kept _ (by decide) (by decide)]
      simp (config := {decide := true}) only [upd_apply, if_true, if_false, r0]; rfl
    have hreg' : FinRegs s0 A.length (ct.getD []).length sf.regs.regs := by
      refine FinRegs.ret ?_ hret.kept
      exact ((((((hreg.upd 4#5 _ (by decide)).upd 25#5 _ (by decide)).upd 24#5 _
        (by decide)).upd 0#5 _ (by decide)).upd 1#5 _ (by decide)).upd 2#5 _
        (by decide)).upd 30#5 _ (by decide)
    have hv' : VK s0 sf.vregs.regs := hv.ret hret.vkept
    have hsp := hret.sp
    have hr' := hret.running
    have hCL6 := hret.code
    refine Reach.congr (mkS_self sf) ?_
    rw [hpc, hsp]
    clear hret hpost
    generalize sf.regs.regs = r' at hreg' k19 k24 k25 ⊢
    generalize sf.vregs.regs = v' at hv' ⊢
    generalize sf.pstate = ps'
    generalize sf.mem = m6 at hm7 hCL6 ⊢
    -- cmp w24, #0x30
    refine Reach.mk hr' (fin_f hP hCL6 64 63532
      (ins := .addSubImm .W32 .SUBS .xzr (.gpr 24#5) 0x030#12 false) rfl (by omega) rfl) ?_
    rw [ex_cmp32_imm _ (by decide), k24, z32, pc4]
    -- b.eq (not taken)
    refine Reach.mk hr' (fin_f hP hCL6 65 63536
      (ins := .bCond .EQ 0x18#64) rfl (by omega) rfl) ?_
    rw [ex_bcond, show ConditionHolds .EQ (AddWithCarry32 (BitVec.ofNat 32 n)
        (~~~(((0x030#12 : BitVec 12).zeroExtend 64).truncate 32)) true).2 = false by
      rcases hn2 with h | h <;> subst h <;> decide]
    simp only [Bool.false_eq_true, if_false]
    rw [pc4]
    refine Reach.mk hr' (fin_f hP hCL6 66 63540
      (ins := .addSubImm .W32 .ADD (.gpr 3#5) (.gpr 24#5) 0x010#12 false) rfl (by omega) rfl) ?_
    rw [ex_add32_imm _ _ (by decide) (by decide), k24, z32, pc4]
    refine Reach.mk hr' (fin_f hP hCL6 67 63544
      (ins := .logicalShift .W32 .ORR (.gpr 4#5) .xzr (.gpr 24#5) .LSL 0) rfl (by omega) rfl) ?_
    rw [ex_mov32 _ _ (by decide) (by decide), pc4]
    refine Reach.mk hr' (fin_f hP hCL6 68 63548
      (ins := .addSubImm .W64 .ADD (.gpr 26#5) (.gpr 19#5) 0x060#12 false) rfl (by omega) rfl) ?_
    rw [ex_add_imm _ _ (by decide) (by decide), pc4]
    refine Reach.mk hr' (fin_f hP hCL6 69 63552
      (ins := .addSubImm .W64 .ADD (.gpr 24#5) (.gpr 19#5) 0x040#12 false) rfl (by omega) rfl) ?_
    rw [ex_add_imm _ _ (by decide) (by decide), pc4]
    refine Reach.mk hr' (fin_f hP hCL6 70 63556
      (ins := .b 0xffffffffffffff40#64) rfl (by omega) rfl) ?_
    rw [ex_b, show pl.base + BitVec.ofNat 64 63556 + 0xffffffffffffff40#64 =
      pl.base + BitVec.ofNat 64 63364 by
        rw [show (63556 : Nat) = 63364 + 192 from rfl, BitVec.ofNat_add, BitVec.add_assoc,
          BitVec.add_assoc]
        congr 1]
    have l1 : cb1.length = 448 := by
      rw [hcb1, splice_length _ _ _ (by simp; omega), hcb]
    have ks : ∀ a k, a + k ≤ 400 + mm → sl cb1 a k = sl cb a k := by
      intro a k h
      rw [hcb1, sl_splice_ne _ _ _ _ _ (by simp; omega) (by omega)]
    refine fin_tail (ex := ex) hE hcfg hal (kp := kp) (key := key)
      (tag := tagBlock key iv A (ct.getD [])) (Q := Q) K hcb hgr h384 h392 hrc hro sf hr'
      _ _ m6 v' (cb1 := cb1) (n := n) (A := A.length) (C := (ct.getD []).length)
      (S := finS key A (ct.getD [])) htag (Or.inr hn2)
      { mem := hm7
        len := l1
        keep := by
          rw [hcb1, sl_splice_ne _ _ _ _ _ (by simp; omega) (by omega)]
        ek := ks _ _ (by omega)
        hash := by
          have d : sl cb1 400 n = sl cb 400 mm ++ List.replicate (n - mm) 0#8 := by
            conv => lhs; rw [show n = mm + (n - mm) by omega]
            rw [sl_append_sl, ks _ _ (Nat.le_refl _), hcb1,
              sl_splice_same _ _ _ _ (by simp; omega) (by simp)]
          rw [d, ks _ _ (by omega), List.append_assoc]
          have := hash_mres hmsg (by rw [hmm]; exact hz) n (by rw [hmm]; exact hn.symm)
          rw [hmm] at this
          exact this }
      ((((((hreg'.upd 3#5 _ (by decide)).upd 4#5 _ (by decide)).upd 26#5 _
        (by decide)).upd 24#5 _ (by decide)))) hv' ?_ ?_ ?_ ?_ ?_ hCL6
    · simp (config := {decide := true}) only [upd_apply, if_true, if_false, k19, hc]; rfl
    · simp (config := {decide := true}) only [upd_apply, if_true, if_false, k25, hc]
    · simp (config := {decide := true}) only [upd_apply, if_true, if_false, k19, hc]; rfl
    · simp (config := {decide := true}) only [upd_apply, if_true, if_false, k24, z32]
      rcases hn2 with h | h <;> subst h <;> rfl
    · simp (config := {decide := true}) only [upd_apply, if_true, if_false]
      rcases hn2 with h | h <;> subst h <;> rfl

end AesGcmAll128.B

end
end

section
section
/-! # `gcmCtx`: the context bytes in and out, and their `Range` from `within` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAll128.B

open AesGcmDebian hiding publicOk internalOk withData EnvOk armv8GcmSpec CryptGhost gcmAadLateSpec gcmAadLongSpec gcmAadSpec gcmCryptLongSpec gcmCryptSpec gcmCtx gcmCtxV gcmFinishBadSpec gcmFinishSpec gcmInitSpec GcmOk GcmRep gcmSetivSpec gcmTagSpec GcmView gotDirect HooksOk hwGcmSpec MresOk ViewStep
open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw Sp80038D Fips197

/-- Take the context bytes out of `gcmCtx`. -/
theorem sat_gcmCtx {Rep : GcmRep} {cfg : GcmCfg} {pl : Placement} {c kp : BitVec 64} {st : GcmAbs}
    {m : Memory} {F : SepProp} (h : m ⊨ gcmCtx Rep cfg pl c kp st ∗ F) :
    ∃ cb : List (BitVec 8), cb.length = 448 ∧ Rep cfg pl c kp cb st ∧ (m ⊨ (c ↦ₛ cb) ∗ F) := by
  unfold gcmCtx at h
  rw [sepExists_sepConj, sat_sepExists] at h
  obtain ⟨cb, h⟩ := h
  rw [sepConj_assoc, sat_pure_sep] at h
  exact ⟨cb, h.1.1, h.1.2, h.2⟩

theorem gcmCtx_sat {Rep : GcmRep} {cfg : GcmCfg} {pl : Placement} {c kp : BitVec 64} {st : GcmAbs}
    {m : Memory} {F : SepProp} (cb : List (BitVec 8)) (h1 : cb.length = 448)
    (h2 : Rep cfg pl c kp cb st) (h : m ⊨ (c ↦ₛ cb) ∗ F) : m ⊨ gcmCtx Rep cfg pl c kp st ∗ F := by
  unfold gcmCtx
  rw [sepExists_sepConj, sat_sepExists]
  refine ⟨cb, ?_⟩
  rw [sepConj_assoc, sat_pure_sep]
  exact ⟨⟨h1, h2⟩, h⟩

/-- The `Range` of the context from `within`. -/
theorem rng_gcmCtx {Rep : GcmRep} {cfg : GcmCfg} {pl : Placement} {c kp : BitVec 64} {st : GcmAbs}
    {m : Memory} {F : SepProp} (h : m ⊨ UserSpace.within (gcmCtx Rep cfg pl c kp st) ∗ F) :
    UserSpace.Range c 448 := by
  unfold gcmCtx at h
  obtain ⟨cb, h⟩ := within_exists h
  have h2 := within_split' h
  obtain ⟨hp, _⟩ := within_pure (Satisfies.of_eq h2 rfl)
  have h3 := rng_bytes (F := UserSpace.within ⌜cb.length = 448 ∧ Rep cfg pl c kp cb st⌝ ∗ F) (Satisfies.of_eq h2 (by ac_rfl))
    (by rw [hp.1]; omega)
  rwa [hp.1] at h3


/-- At an entry whose precondition is `⌜p⌝ ∗ gcmCtx ∗ Y` (and `roData`): the `Range` of the context, the bound of the
read-only data, and `within Y`. -/
theorem split_ctx_pre {Rep : GcmRep} {cfg : GcmCfg} {pl : Placement} {c kp : BitVec 64} {st : GcmAbs}
    {p : Prop} {Y R : SepProp} {m : Memory}
    (h : m ⊨ UserSpace.within ((⌜p⌝ ∗ gcmCtx Rep cfg pl c kp st ∗ Y) ∗ roData pl) ∗ R) :
    UserSpace.Range c 448 ∧ Bnd (roData pl) ∧ ∃ R' : SepProp, m ⊨ UserSpace.within Y ∗ R' := by
  have s1 := within_split' h
  have s2 := within_split' (Satisfies.of_eq s1 (by ac_rfl) :
    m ⊨ UserSpace.within (⌜p⌝ ∗ gcmCtx Rep cfg pl c kp st ∗ Y) ∗
      (UserSpace.within (roData pl) ∗ R))
  have s3 := within_split' (Satisfies.of_eq s2 (by ac_rfl) :
    m ⊨ UserSpace.within (gcmCtx Rep cfg pl c kp st ∗ Y) ∗
      (UserSpace.within ⌜p⌝ ∗ UserSpace.within (roData pl) ∗ R))
  exact ⟨rng_gcmCtx (F := R ∗ UserSpace.within Y ∗ UserSpace.within (roData pl) ∗ UserSpace.within ⌜p⌝)
    (Satisfies.of_eq s3 (by ac_rfl)),
    bnd_roData (F := UserSpace.within (⌜p⌝ ∗ gcmCtx Rep cfg pl c kp st ∗ Y) ∗ R)
      (Satisfies.of_eq s1 (by ac_rfl)),
    UserSpace.within ⌜p⌝ ∗ UserSpace.within (roData pl) ∗ R ∗ UserSpace.within (gcmCtx Rep cfg pl c kp st),
    Satisfies.of_eq s3 (by ac_rfl)⟩

theorem cfgcpu_of_pre {m : Memory} {cpu : V2.Cpu} {cfg : GcmCfg} {q : Prop} {Y Z : SepProp}
    {W : SepProp} (h : m ⊨ ((⌜CfgCpu cpu cfg ∧ q⌝ ∗ Y) ∗ Z) ∗ W) : CfgCpu cpu cfg := by
  rw [sepConj_assoc, sepConj_assoc, sat_pure_sep] at h
  exact h.1.1


theorem Bnd_gcmCtx {Rep : GcmRep} {cfg : GcmCfg} {pl : Placement} {c kp : BitVec 64} {st : GcmAbs}
    (h : UserSpace.Range c 448) : Bnd (gcmCtx Rep cfg pl c kp st) := by
  unfold gcmCtx
  refine Bnd_exists fun cb => Bnd_pure_sep fun hp => Bnd_bytes' _ _ fun _ => ?_
  rw [hp.1]; exact h

end AesGcmAll128.B

end
end

section
section
/-! # `CRYPTO_gcm128_finish`: the two exits

* `finish_tag_internal`: with a null tag or `len > 16`, `finish` returns `-1` and leaves the tag
  block in `Xi` (bytes 64–79 of the context). This is what `CRYPTO_gcm128_tag` relies on.
* `finish_good`, `finish_bad`: the two contracts of the public statement. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmAll128.B

open AesGcmDebian hiding publicOk internalOk withData EnvOk armv8GcmSpec CryptGhost gcmAadLateSpec gcmAadLongSpec gcmAadSpec gcmCryptLongSpec gcmCryptSpec gcmCtx gcmCtxV gcmFinishBadSpec gcmFinishSpec gcmInitSpec GcmOk GcmRep gcmSetivSpec gcmTagSpec GcmView gotDirect HooksOk hwGcmSpec MresOk ViewStep
open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw Sp80038D Fips197
variable {cpu : Arm64.V2.Cpu} [HasBits cpu]

/-- The save area and the stack below it are the frame. -/
theorem fin_frame (s0 : State) :
    memRegion (s0.sp - 4176#64) 4096 ∗ ((s0.sp - 80#64) ↦ₛ words (finSav s0)) ⊢
      memRegion (s0.sp - 4176#64) 4176 :=
  Entails.trans (sepConj_mono (Entails.refl _) (words_region _ _))
    (memRegion_merge _ _ 4096 (8 * (finSav s0).length) (by bv_omega) (by omega) (by simp [finSav]))

/-- The saved words, read back. -/
theorem sav_reads {s0 : State} {m : Memory} {F : SepProp}
    (h : m ⊨ ((s0.sp - 80#64) ↦ₛ words (finSav s0)) ∗ F) (i : Nat) (hi : i < 10)
    (a : BitVec 64) (ha : a = s0.sp - 80#64 + BitVec.ofNat 64 (8 * i)) :
    m.canRead a 8 = true ∧ m.read64 a = (finSav s0)[i]'(by simpa [finSav] using hi) := by
  subst ha
  exact words_read h i (by simpa [finSav] using hi)

/-- The contract of `finish` with a null tag or `len > 16`, with the tag block left in `Xi`. -/
def finTagSpec (cpu : V2.Cpu) (pl : Placement) :
    Spec (GcmCfg × BitVec 64 × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) ×
      Option (List (BitVec 8))) where
  pre g s0 := (gcmFinishBadSpec 4176 gcmRepAll cpu pl).pre g s0
  post g s0 sf :=
    match g with
    | (cfg, kp, key, iv, A, ct) =>
      ⌜sf.readReg32 .x0 = 0xffffffff#32⌝ ∗
        (∃∗ cb : List (BitVec 8), ⌜cb.length = 448 ∧
            gcmRepAll cfg pl (s0.readReg64 .x0) kp cb (GcmAbs.keyed key) ∧
            sl cb 64 16 = tagBlock key iv A (ct.getD [])⌝ ∗ (s0.readReg64 .x0 ↦ₛ cb)) ∗
        stackFrame s0 4176

theorem finish_tag_run (pl : Placement) (ex : String → Option (State → State)) (hE : EnvOk pl ex)
    (x : GcmCfg × BitVec 64 × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) ×
      Option (List (BitVec 8))) (R : SepProp) (s0 : State)
    (hpc : s0.pc = pl.base + BitVec.ofNat 64 63276) (hrun : s0.status = .Running)
    (hpreW : s0.mem ⊨ UserSpace.within ((finTagSpec cpu pl).pre x s0 ∗ roData pl) ∗ R)
    (hal : s0.sp &&& 0b1111#64 = 0#64) (hCL : (P pl ex).CodeLoaded s0.mem) :
    Reach cpu (P pl ex) s0 (Done pl (finTagSpec cpu pl) x R s0) := by
  have _hc : CpuHas [Arm64.V2.Hwcap.FP, Arm64.V2.Hwcap.ASIMD] cpu := HasBits.h
  have hP := placeable hE
  have hTal := sp80_al hal
  obtain ⟨cfg, kp, key, iv, A, ct⟩ := x
  have e0 : s0.readReg64 .x0 = s0.regs.regs 0#5 := rfl
  have e1 : s0.readReg64 .x1 = s0.regs.regs 1#5 := rfl
  have e2 : s0.readReg64 .x2 = s0.regs.regs 2#5 := rfl
  obtain ⟨hrc, hro, -⟩ := split_ctx_pre (Rep := gcmRepAll) hpreW
  have hpre := unwithin hpreW
  simp only [finTagSpec, gcmFinishBadSpec, e0, e1, e2, sepConj_assoc] at hpre
  rw [sat_pure_sep] at hpre
  obtain ⟨⟨hcfg, hbad⟩, hpre⟩ := hpre
  obtain ⟨cb, hcb, hR, hm⟩ := sat_gcmCtx hpre
  have hm' : s0.mem ⊨ (s0.regs.regs 0#5 ↦ₛ cb) ∗ memRegion (s0.sp - 4176#64) 4176 ∗
      roData pl ∗ R := hm
  refine Reach.congr (s' := mkS s0 (pl.base + BitVec.ofNat 64 63276) s0.regs.regs s0.sp
    s0.pstate s0.mem s0.vregs.regs) (by rw [← hpc]; exact mkS_self s0) ?_
  refine finish_body hE hcfg hrc hro hrun hal hCL hcb hR hm' ?_
  intro sb r ps m v cb' hr h
  -- b.hi (taken)
  refine Reach.mk hr (fin_f hP h.code 38 63428
    (ins := .bCond .HI 0xa8#64) rfl (by omega) rfl) ?_
  rw [ex_bcond, h.hi, if_pos (by exact decide_eq_true hbad),
    show pl.base + BitVec.ofNat 64 63428 + 0xa8#64 = pl.base + BitVec.ofNat 64 63596
      from pc_add _ 63428 168]
  have hm2 := h.mem
  unfold FinMem at hm2
  have hs : m ⊨ ((s0.sp - 80#64) ↦ₛ words (finSav s0)) ∗ ((s0.regs.regs 0#5 ↦ₛ cb') ∗
      memRegion (s0.sp - 4176#64) 4096 ∗ roData pl ∗ R) :=
    Satisfies.of_eq hm2 (by ac_rfl)
  have rd := fun (i : Nat) (hi : i < 10) => sav_reads hs i hi _ rfl
  have a2 : s0.sp - 80#64 + 0x10#64 + 8#64 = s0.sp - 80#64 + 0x18#64 := by
    rw [BitVec.add_assoc]; rfl
  have a4 : s0.sp - 80#64 + 0x20#64 + 8#64 = s0.sp - 80#64 + 0x28#64 := by
    rw [BitVec.add_assoc]; rfl
  have a6 : s0.sp - 80#64 + 0x30#64 + 8#64 = s0.sp - 80#64 + 0x38#64 := by
    rw [BitVec.add_assoc]; rfl
  have a8 : s0.sp - 80#64 + 0x40#64 + 8#64 = s0.sp - 80#64 + 0x48#64 := by
    rw [BitVec.add_assoc]; rfl
  have b0 : m.canRead (s0.sp - 80#64) 8 = true ∧
      m.read64 (s0.sp - 80#64) = s0.regs.regs 29#5 :=
    sav_reads hs 0 (by omega) _ (BitVec.add_zero _).symm
  have b1 : m.canRead (s0.sp - 80#64 + 8#64) 8 = true ∧
      m.read64 (s0.sp - 80#64 + 8#64) = s0.regs.regs 30#5 := rd 1 (by omega)
  have b2 : m.canRead (s0.sp - 80#64 + 0x10#64) 8 = true ∧
      m.read64 (s0.sp - 80#64 + 0x10#64) = s0.regs.regs 19#5 := rd 2 (by omega)
  have b3 : m.canRead (s0.sp - 80#64 + 0x18#64) 8 = true ∧
      m.read64 (s0.sp - 80#64 + 0x18#64) = s0.regs.regs 20#5 := rd 3 (by omega)
  have b4 : m.canRead (s0.sp - 80#64 + 0x20#64) 8 = true ∧
      m.read64 (s0.sp - 80#64 + 0x20#64) = s0.regs.regs 21#5 := rd 4 (by omega)
  have b5 : m.canRead (s0.sp - 80#64 + 0x28#64) 8 = true ∧
      m.read64 (s0.sp - 80#64 + 0x28#64) = s0.regs.regs 22#5 := rd 5 (by omega)
  have b6 : m.canRead (s0.sp - 80#64 + 0x30#64) 8 = true ∧
      m.read64 (s0.sp - 80#64 + 0x30#64) = s0.regs.regs 23#5 := rd 6 (by omega)
  have b7 : m.canRead (s0.sp - 80#64 + 0x38#64) 8 = true ∧
      m.read64 (s0.sp - 80#64 + 0x38#64) = s0.regs.regs 24#5 := rd 7 (by omega)
  have b8 : m.canRead (s0.sp - 80#64 + 0x40#64) 8 = true ∧
      m.read64 (s0.sp - 80#64 + 0x40#64) = s0.regs.regs 25#5 := rd 8 (by omega)
  have b9 : m.canRead (s0.sp - 80#64 + 0x48#64) 8 = true ∧
      m.read64 (s0.sp - 80#64 + 0x48#64) = s0.regs.regs 26#5 := rd 9 (by omega)
  have hC := h.code
  -- ldp x19, x20
  refine Reach.mk hr (fin_f hP hC 80 63596
    (ins := .ldp .W64 false (.gpr 19#5) (.gpr 20#5) (.Offset .sp 0x10#64)) rfl (by omega) rfl) ?_
  rw [ex_ldp64_sp _ _ (by decide) (by decide) _ hTal b2.1 (by rw [a2]; exact b3.1), a2, b2.2,
    b3.2, pc4]
  -- mov w0, #-1
  refine Reach.mk hr (fin_f hP hC 81 63600
    (ins := .moveWide .W32 .MOVN (.gpr 0#5) 0x0000#16 0) rfl (by omega) rfl) ?_
  rw [ex_movn32 _ (by decide), pc4]
  refine Reach.mk hr (fin_f hP hC 82 63604
    (ins := .ldp .W64 false (.gpr 21#5) (.gpr 22#5) (.Offset .sp 0x20#64)) rfl (by omega) rfl) ?_
  rw [ex_ldp64_sp _ _ (by decide) (by decide) _ hTal b4.1 (by rw [a4]; exact b5.1), a4, b4.2,
    b5.2, pc4]
  refine Reach.mk hr (fin_f hP hC 83 63608
    (ins := .ldp .W64 false (.gpr 23#5) (.gpr 24#5) (.Offset .sp 0x30#64)) rfl (by omega) rfl) ?_
  rw [ex_ldp64_sp _ _ (by decide) (by decide) _ hTal b6.1 (by rw [a6]; exact b7.1), a6, b6.2,
    b7.2, pc4]
  refine Reach.mk hr (fin_f hP hC 84 63612
    (ins := .ldp .W64 false (.gpr 25#5) (.gpr 26#5) (.Offset .sp 0x40#64)) rfl (by omega) rfl) ?_
  rw [ex_ldp64_sp _ _ (by decide) (by decide) _ hTal b8.1 (by rw [a8]; exact b9.1), a8, b8.2,
    b9.2, pc4]
  refine Reach.mk hr (fin_f hP hC 85 63616
    (ins := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 0x50#64)) rfl (by omega)
    rfl) ?_
  rw [ex_ldp64_post_sp _ _ (by decide) (by decide) _ hTal b0.1 b1.1, b0.2, b1.2, pc4,
    show s0.sp - 80#64 + 0x50#64 = s0.sp from BitVec.sub_add_cancel _ _]
  refine Reach.mk hr (fin_f hP hC 86 63620 (ins := .hint 0x1d#7) rfl (by omega) rfl) ?_
  rw [ex_hint, pc4]
  refine Reach.mk hr (fin_f hP hC 87 63624
    (ins := .moveWide .W64 .MOVZ (.gpr 1#5) 0x0000#16 0) rfl (by omega) rfl) ?_
  rw [ex_movz64 _ (by decide), pc4]
  refine Reach.mk hr (fin_f hP hC 88 63628
    (ins := .moveWide .W64 .MOVZ (.gpr 2#5) 0x0000#16 0) rfl (by omega) rfl) ?_
  rw [ex_movz64 _ (by decide), pc4]
  refine Reach.mk hr (fin_f hP hC 89 63632
    (ins := .moveWide .W64 .MOVZ (.gpr 3#5) 0x0000#16 0) rfl (by omega) rfl) ?_
  rw [ex_movz64 _ (by decide), pc4]
  refine Reach.mk hr (fin_f hP hC 90 63636
    (ins := .moveWide .W64 .MOVZ (.gpr 4#5) 0x0000#16 0) rfl (by omega) rfl) ?_
  rw [ex_movz64 _ (by decide), pc4]
  refine Reach.mk hr (fin_f hP hC 91 63640
    (ins := .moveWide .W64 .MOVZ (.gpr 16#5) 0x0000#16 0) rfl (by omega) rfl) ?_
  rw [ex_movz64 _ (by decide), pc4]
  refine Reach.mk hr (fin_f hP hC 92 63644
    (ins := .moveWide .W64 .MOVZ (.gpr 17#5) 0x0000#16 0) rfl (by omega) rfl) ?_
  rw [ex_movz64 _ (by decide), pc4]
  refine Reach.mk hr (fin_f hP hC 93 63648 (ins := .ret (.gpr 30#5)) rfl (by omega) rfl) ?_
  rw [ex_ret]
  refine Reach.done (done_of_mkS hr ?_ rfl ?_ h.vk ?_)
  · simp (config := {decide := true}) only [upd_apply, if_true, if_false]
  · intro k h1 h2
    have hk : k = BitVec.ofNat 5 k.toNat := by simp
    generalize hj : k.toNat = j at hk h1 h2
    subst hk
    interval_cases j <;>
      simp (config := {decide := true}) only [upd_apply, if_true, if_false, h.r27, h.r28]
  have hm3 : m ⊨ (memRegion (s0.sp - 4176#64) 4096 ∗ ((s0.sp - 80#64) ↦ₛ words (finSav s0))) ∗
      ((s0.regs.regs 0#5 ↦ₛ cb') ∗ roData pl ∗ R) :=
    Satisfies.of_eq hm2 (by ac_rfl)
  have hm4 := sat_sep_mono hm3 (fin_frame s0)
  simp only [finTagSpec, e0, sepConj_assoc]
  rw [sat_pure_sep]
  refine ⟨?_, ?_⟩
  · change ((mkS _ _ _ _ _ _ _).readReg64 (.gpr 0#5)).truncate 32 = _
    rw [mkS_readGpr, if_neg (by decide)]
    simp (config := {decide := true}) only [upd_apply, if_true, if_false]
    try rfl
  rw [sepExists_sepConj, sat_sepExists]
  refine ⟨cb', ?_⟩
  rw [sepConj_assoc, sat_pure_sep]
  exact ⟨⟨h.len, h.rep, h.tag⟩, Satisfies.of_eq hm4 (by simp only [stackFrame]; ac_rfl)⟩

theorem finish_tag_internal : internalOk "CRYPTO_gcm128_finish" finTagSpec := by
  refine internalOk_ofW 63276 (by decide +kernel) (by decide +kernel) ?_
  intro cpu pl ex hE x R s0 hpc hrun hpreW hal hCL
  obtain ⟨cfg, kp, key, iv, A, ct⟩ := x
  have hcfg : CfgCpu cpu cfg := by
    have hpre := unwithin hpreW
    simp only [finTagSpec, gcmFinishBadSpec] at hpre
    exact cfgcpu_of_pre hpre
  haveI := hasBits_of hcfg
  exact finish_tag_run (cpu := cpu) pl ex hE (cfg, kp, key, iv, A, ct) R s0 hpc hrun hpreW hal hCL

end AesGcmAll128.B

end
end

section
section
/-! # Code of `CRYPTO_gcm128_tag` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAll128.B

open AesGcmDebian hiding publicOk internalOk withData EnvOk armv8GcmSpec CryptGhost gcmAadLateSpec gcmAadLongSpec gcmAadSpec gcmCryptLongSpec gcmCryptSpec gcmCtx gcmCtxV gcmFinishBadSpec gcmFinishSpec gcmInitSpec GcmOk GcmRep gcmSetivSpec gcmTagSpec GcmView gotDirect HooksOk hwGcmSpec MresOk ViewStep
open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw
variable {cpu : Arm64.V2.Cpu} [HasBits cpu]

/-- The words of the function at text offset 63652. -/
def tagW : List (BitVec 32) :=
  [0xd503233f, 0xa9bd7bfd, 0x910003fd, 0xa90153f3, 0xaa0203f3, 0xaa0103f4, 0xd2800002, 0xd2800001,
   0xf90013f5, 0xaa0003f5, 0x94000000, 0xf100427f, 0x910102a1, 0xf94013f5, 0xaa1403e0, 0xd2800202,
   0x9a829262, 0xa94153f3, 0xa8c37bfd, 0xd50323bf, 0x14000000, 0xd503201f]

theorem tag_slice : Slice 63652 tagW := by unfold Slice tagW; decide +kernel

theorem tag_nr0 : (T.relocs.all fun r => decide (r.off < 63652 ∨ 63652 + 40 ≤ r.off)) = true := by
  decide +kernel

theorem tag_nr1 : (T.relocs.all fun r => decide (r.off < 63696 ∨ 63696 + 36 ≤ r.off)) = true := by
  decide +kernel

theorem tag_nr2 : (T.relocs.all fun r => decide (r.off < 63736 ∨ 63736 + 4 ≤ r.off)) = true := by
  decide +kernel

/-- Fetch of the unrelocated instruction `i` of the function. -/
theorem tag_f {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) (i off : Nat)
    {w : BitVec 32} {ins : Instr} (hw : tagW[i]? = some w)
    (hoff : off = 63652 + 4 * i ∧ ((63652 ≤ off ∧ off < 63692) ∨ (63696 ≤ off ∧ off < 63732) ∨ (63736 ≤ off ∧ off < 63740)))
    (hd : decode w = some ins) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some ins := by
  have hr : opensslDebianAesGcmAllText.relocAt? off = none := by
    obtain ⟨_, h⟩ := hoff
    rcases h with h | h | h
    · exact relocAt_none_of_range tag_nr0 h.1 h.2
    · exact relocAt_none_of_range tag_nr1 h.1 h.2
    · exact relocAt_none_of_range tag_nr2 h.1 h.2
  exact fetch_slice hP hCL tag_slice i off hw ⟨hoff.1, by omega, by omega⟩ hr hd

theorem tag_wordAt (i off : Nat) {w : BitVec 32} (hw : tagW[i]? = some w)
    (hoff : off = 63652 + 4 * i) : T.wordAt off = w := by
  obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.mp hw
  rw [hoff]; show opensslDebianAesGcmAllText.wordAt (63652 + 4 * i) = w
  rw [wordAt_of_slice tag_slice i hi, e]

end AesGcmAll128.B

end
end

section
section
/-! # `CRYPTO_gcm128_tag`: `finish` with a null tag, then `memcpy` of `Xi` -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmAll128.B

open AesGcmDebian hiding publicOk internalOk withData EnvOk armv8GcmSpec CryptGhost gcmAadLateSpec gcmAadLongSpec gcmAadSpec gcmCryptLongSpec gcmCryptSpec gcmCtx gcmCtxV gcmFinishBadSpec gcmFinishSpec gcmInitSpec GcmOk GcmRep gcmSetivSpec gcmTagSpec GcmView gotDirect HooksOk hwGcmSpec MresOk ViewStep
open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw Sp80038D Fips197
variable {cpu : Arm64.V2.Cpu} [HasBits cpu]

theorem tag_finish_bl : blChk 63692 "CRYPTO_gcm128_finish" = true := by
  unfold blChk; decide +kernel

theorem tag_memcpy_bChk : (match T.relocAt? 63732 with
    | some r => (r.kind == .jump26) && (r.sym == "memcpy") && (r.addend == 0) &&
        (T.b2bNext? r).isNone
    | none => false) = true := by decide +kernel

theorem memcpy_nosym : lookup "memcpy" opensslDebianAesGcmAllText.symbols = none := by
  decide +kernel

theorem finish_sym : lookup "CRYPTO_gcm128_finish" opensslDebianAesGcmAllText.symbols =
    some 63276 := by decide +kernel

/-- The `bl` to `finish`. -/
theorem bl_finish {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl)
    {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
    (hCL : (P pl ex).CodeLoaded m)
    (h : Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 63276)
      (upd r 30#5 (pl.base + BitVec.ofNat 64 63696)) sp ps m v) Q) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 63692) r sp ps m v) Q := by
  have _hc : CpuHas [Arm64.V2.Hwcap.FP, Arm64.V2.Hwcap.ASIMD] cpu := HasBits.h
  have hc := tag_finish_bl
  unfold blChk at hc
  split at hc
  · rename_i r1 h1
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hc
    obtain ⟨⟨⟨k, es⟩, ea⟩, hb⟩ := hc
    have f := fetch_bl hP hCL h1 k hb (tag_wordAt 10 63692 (w := 0x94000000#32) rfl rfl)
    refine Reach.mk hrun f ?_
    rw [ex_bl, target_symbol es ea finish_sym, pc4,
      show pl.base + BitVec.ofNat 64 63692 + (pl.base + BitVec.ofNat 64 63276 -
        (pl.base + BitVec.ofNat 64 63692)) = pl.base + BitVec.ofNat 64 63276 by
        rw [BitVec.add_comm, BitVec.sub_add_cancel]]
    exact h
  · cases hc

theorem b_memcpy {pl : Placement} {ex : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl)
    {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
    (hCL : (P pl ex).CodeLoaded m)
    (h : Reach cpu (P pl ex) (mkS s0 (pl.ρ "memcpy") r sp ps m v) Q) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 63732) r sp ps m v) Q := by
  have _hc : CpuHas [Arm64.V2.Hwcap.FP, Arm64.V2.Hwcap.ASIMD] cpu := HasBits.h
  have hc := tag_memcpy_bChk
  split at hc
  · rename_i r1 h1
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hc
    obtain ⟨⟨⟨k, es⟩, ea⟩, hb⟩ := hc
    have f := fetch_b hP hCL h1 k hb (tag_wordAt 20 63732 (w := 0x14000000#32) rfl rfl)
    refine Reach.mk hrun f ?_
    rw [ex_b, target_extern es ea memcpy_nosym,
      show pl.base + BitVec.ofNat 64 63732 + (pl.ρ "memcpy" -
        (pl.base + BitVec.ofNat 64 63732)) = pl.ρ "memcpy" by
        rw [BitVec.add_comm, BitVec.sub_add_cancel]]
    exact h
  · cases hc

theorem csel_min (x : BitVec 64) :
    (if ConditionHolds .LS (AddWithCarry64 x (~~~((0x010#12 : BitVec 12).zeroExtend 64)) true).2
      = true then x else 16#64) = BitVec.ofNat 64 (min x.toNat 16) := by
  have e : (0x010#12 : BitVec 12).zeroExtend 64 = 16#64 := rfl
  have c : ConditionHolds .LS (AddWithCarry64 x (~~~(16#64)) true).2 =
      decide (x.toNat ≤ 16) := by
    simp only [ConditionHolds, c_eq, res_eq]
    have h16 : (16#64 : BitVec 64).toNat = 16 := rfl
    by_cases h : x = 16#64
    · subst h; decide
    · have : x.toNat ≠ 16 := fun e => h (BitVec.eq_of_toNat_eq (by rw [e, h16]))
      by_cases h2 : x.toNat ≤ 16
      · simp [h, h16, h2, show ¬ 16 ≤ x.toNat by omega]
      · simp [h, h16, h2, show 16 ≤ x.toNat by omega]
  rw [e, c]
  by_cases h : x.toNat ≤ 16
  · rw [if_pos (by simpa using h), Nat.min_eq_left h]
    simp
  · rw [if_neg (by simpa using h), Nat.min_eq_right (by omega)]

theorem tag_ok : publicOk "CRYPTO_gcm128_tag" (gcmTagSpec 4224 gcmRepAll) := by
  refine publicOk_ofW 63652 (by unfold opensslDebianAesGcmAllLib; decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_
  intro cpu pl ex hE x R s0 hpc hrun hpreW hal hCL
  have hP := placeable hE
  obtain ⟨cfg, kp, key, iv, A, ct, t⟩ := x
  have e0 : s0.readReg64 .x0 = s0.regs.regs 0#5 := rfl
  have e1 : s0.readReg64 .x1 = s0.regs.regs 1#5 := rfl
  have e2 : s0.readReg64 .x2 = s0.regs.regs 2#5 := rfl
  obtain ⟨hrc, hro, R', hY⟩ := split_ctx_pre (Rep := gcmRepAll) hpreW
  have hY2 := within_split' hY
  have hrs : UserSpace.Range (s0.sp - BitVec.ofNat 64 4224) 4224 :=
    rng_stack (F := UserSpace.within (s0.regs.regs 1#5 ↦ₛ t) ∗ R')
      (Satisfies.of_eq hY2 (by ac_rfl)) (by omega)
  have hpre := unwithin hpreW
  simp only [gcmTagSpec, e0, e1, e2, sepConj_assoc] at hpre
  rw [sat_pure_sep] at hpre
  obtain ⟨⟨hcfg, hlen⟩, hpre⟩ := hpre
  haveI := hasBits_of hcfg
  obtain ⟨cb, hcb, hR, hm⟩ := sat_gcmCtx hpre
  generalize hc : s0.regs.regs 0#5 = c at hR hm
  have ht16 : t.length ≤ 16 := by omega
  -- the stack: finish's frame below, six words above
  have hm1 := sat_sep_mono (Satisfies.of_eq hm
    (Q := memRegion (s0.sp - 4224#64) 4224 ∗ ((c ↦ₛ cb) ∗ (s0.regs.regs 1#5 ↦ₛ t) ∗
      roData pl ∗ R)) (by simp only [stackFrame]; ac_rfl))
    (memRegion_split (s0.sp - 4224#64) 4176 48 (by omega))
  have eT : s0.sp - 4224#64 + BitVec.ofNat 64 4176 = s0.sp - 48#64 := by bv_omega
  rw [eT] at hm1
  obtain ⟨ws, hwl, hm2⟩ := sat_words (n := 6) (a := s0.sp - 48#64)
    (F := memRegion (s0.sp - 4224#64) 4176 ∗ ((c ↦ₛ cb) ∗ (s0.regs.regs 1#5 ↦ₛ t) ∗
      roData pl ∗ R))
    (Satisfies.of_eq hm1 (by ac_rfl)) (by omega)
  obtain ⟨w0, w1, w2, w3, w4, w5, rfl⟩ :
      ∃ a b c d e f, ws = [a, b, c, d, e, f] := by
    match ws, hwl with
    | [a, b, c, d, e, f], _ => exact ⟨a, b, c, d, e, f, rfl⟩
  have hTal : (s0.sp - 48#64) &&& 0b1111#64 = 0#64 := al16_sub _ 48 (by decide) (by decide) hal
  have espT : s0.sp + 0xffffffffffffffd0#64 = s0.sp - 48#64 := by bv_omega
  refine Reach.congr (s' := mkS s0 (pl.base + BitVec.ofNat 64 63652) s0.regs.regs s0.sp
    s0.pstate s0.mem s0.vregs.regs) (by rw [← hpc]; exact mkS_self s0) ?_
  -- paciasp
  refine Reach.mk hrun (tag_f hP hCL 0 63652 (ins := .hint 0x19#7) rfl (by omega) rfl) ?_
  rw [ex_hint, pc4]
  -- stp x29, x30, [sp, #-0x30]!
  have s01 := words_write2 hm2 0 (by simp) (s0.regs.regs 29#5) (s0.regs.regs 30#5)
  rw [show s0.sp - 48#64 + BitVec.ofNat 64 (8 * 0) = s0.sp - 48#64 from BitVec.add_zero _] at s01
  refine Reach.mkC hrun hCL (tag_f hP hCL 1 63656
    (ins := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp 0xffffffffffffffd0#64)) rfl
    (by omega) rfl) fun hCL1 => ?_
  rw [ex_stp64_pre_sp _ _ (by decide) (by decide) _ hal (by rw [espT]; exact s01.1)
    (by rw [espT]; exact s01.2.1), espT] at hCL1 ⊢
  rw [pc4]
  have m1 := s01.2.2
  simp only [mkS_mem] at hCL1
  generalize (Memory.write64 (s0.mem.write64 (s0.sp - 48#64) (s0.regs.regs 29#5))
    (s0.sp - 48#64 + 8#64) (s0.regs.regs 30#5)) = ma at m1 hCL1 ⊢
  refine Reach.mk hrun (tag_f hP hCL1 2 63660
    (ins := .addSubImm .W64 .ADD (.gpr 29#5) .sp 0x000#12 false) rfl (by omega) rfl) ?_
  rw [ex_add_gpr_sp _ (by decide), pc4]
  have s23 := words_write2 m1 2 (by simp) (s0.regs.regs 19#5) (s0.regs.regs 20#5)
  refine Reach.mkC hrun hCL1 (tag_f hP hCL1 3 63664
    (ins := .stp .W64 (.gpr 19#5) (.gpr 20#5) (.Offset .sp 0x10#64)) rfl (by omega) rfl)
    fun hCL2 => ?_
  rw [ex_stp64_sp _ _ (by decide) (by decide) _ hTal (by exact s23.1) (by exact s23.2.1)]
    at hCL2 ⊢
  simp (config := {decide := true}) only [upd_apply, if_true, if_false, mkS_mem] at hCL2 ⊢
  rw [pc4]
  have m2 : ((ma.write64 (s0.sp - 48#64 + 0x10#64) (s0.regs.regs 19#5)).write64
      (s0.sp - 48#64 + 0x10#64 + 8#64) (s0.regs.regs 20#5)) ⊨ _ := s23.2.2
  generalize ((ma.write64 (s0.sp - 48#64 + 0x10#64) (s0.regs.regs 19#5)).write64
      (s0.sp - 48#64 + 0x10#64 + 8#64) (s0.regs.regs 20#5)) = mb at m2 hCL2 ⊢
  refine Reach.mk hrun (tag_f hP hCL2 4 63668
    (ins := .logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 2#5) .LSL 0) rfl (by omega) rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrun (tag_f hP hCL2 5 63672
    (ins := .logicalShift .W64 .ORR (.gpr 20#5) .xzr (.gpr 1#5) .LSL 0) rfl (by omega) rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrun (tag_f hP hCL2 6 63676
    (ins := .moveWide .W64 .MOVZ (.gpr 2#5) 0x0000#16 0) rfl (by omega) rfl) ?_
  rw [ex_movz64 _ (by decide), pc4]
  refine Reach.mk hrun (tag_f hP hCL2 7 63680
    (ins := .moveWide .W64 .MOVZ (.gpr 1#5) 0x0000#16 0) rfl (by omega) rfl) ?_
  rw [ex_movz64 _ (by decide), pc4]
  -- str x21, [sp, #0x20]
  have s4 := words_write m2 4 (by simp) (s0.regs.regs 21#5)
  refine Reach.mkC hrun hCL2 (tag_f hP hCL2 8 63684
    (ins := .str .X64 (.gpr 21#5) (.Offset .sp 0x20#64)) rfl (by omega) rfl) fun hCL3 => ?_
  rw [ex_str64_sp _ (by decide) _ hTal (by exact s4.1)] at hCL3 ⊢
  simp (config := {decide := true}) only [upd_apply, if_true, if_false, mkS_mem] at hCL3 ⊢
  rw [pc4]
  have m3 : (mb.write64 (s0.sp - 48#64 + 0x20#64) (s0.regs.regs 21#5)) ⊨ _ := s4.2
  generalize (mb.write64 (s0.sp - 48#64 + 0x20#64) (s0.regs.regs 21#5)) = m' at m3 hCL3 ⊢
  simp only [List.set_cons_zero, List.set_cons_succ] at m3
  refine Reach.mk hrun (tag_f hP hCL3 9 63688
    (ins := .logicalShift .W64 .ORR (.gpr 21#5) .xzr (.gpr 0#5) .LSL 0) rfl (by omega) rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  simp (config := {decide := true}) only [upd_apply, if_true, if_false, hc]
  -- bl CRYPTO_gcm128_finish
  refine bl_finish hP hrun hCL3 ?_
  have eF : s0.sp - 48#64 - 4176#64 = s0.sp - 4224#64 := by bv_omega
  refine call_internal (cpu := cpu) (cfg, kp, key, iv, A, ct) finish_tag_internal hE finish_sym
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) rfl
    (((s0.sp - 48#64) ↦ₛ words [s0.regs.regs 29#5, s0.regs.regs 30#5, s0.regs.regs 19#5,
        s0.regs.regs 20#5, s0.regs.regs 21#5, w5]) ∗ (s0.regs.regs 1#5 ↦ₛ t) ∗ R)
    hrun hTal hCL3 (fun sf hs => steps_cl' hs hCL3) ?_ ?_
  · simp only [finTagSpec, gcmFinishBadSpec, mkS_readGpr, Reg.x0, Reg.x1, Reg.x2, sepConj_assoc]
    refine within_pre ?_ ?_
    · refine Bnd_sep (Bnd_pure _) (Bnd_sep (Bnd_gcmCtx hrc) (Bnd_sep (Bnd_memRegion' _ _ fun _ => ?_) hro))
      simp (config := {decide := true}) only [upd_apply, if_true, if_false, mkS_sp]
      rw [show s0.sp - 48#64 - BitVec.ofNat 64 4176 = s0.sp - BitVec.ofNat 64 4224 by bv_omega]
      exact Range_mono hrs (by omega)
    rw [sepConj_assoc, sat_pure_sep]
    refine ⟨⟨hcfg, Or.inl (by simp (config := {decide := true}) only [upd_apply, if_true, if_false]; try rfl)⟩, ?_⟩
    rw [sepConj_assoc]
    refine gcmCtx_sat cb hcb ?_ ?_
    · simp (config := {decide := true}) only [upd_apply, if_true, if_false, hc]
      exact hR
    · simp (config := {decide := true}) only [upd_apply, if_true, if_false, hc, stackFrame,
        mkS_sp, eF]
      exact Satisfies.of_eq m3 (by ac_rfl)
  intro sf hret hpost
  simp only [finTagSpec, mkS_readGpr, Reg.x0, sepConj_assoc] at hpost
  rw [sat_pure_sep] at hpost
  obtain ⟨_, hpost⟩ := hpost
  rw [sepExists_sepConj, sat_sepExists] at hpost
  obtain ⟨cb', hpost⟩ := hpost
  rw [sepConj_assoc, sat_pure_sep] at hpost
  obtain ⟨⟨hl', hrep', htag'⟩, hpost⟩ := hpost
  simp (config := {decide := true}) only [upd_apply, if_true, if_false, hc, stackFrame,
    mkS_sp, eF] at hrep' hpost
  have hpc' : sf.pc = pl.base + BitVec.ofNat 64 63696 := by
    rw [hret.pc]; simp (config := {decide := true}) only [upd_apply, if_true, if_false]
  have k19 : sf.regs.regs 19#5 = s0.regs.regs 2#5 := by
    rw [hret.kept _ (by decide) (by decide)]
    simp (config := {decide := true}) only [upd_apply, if_true, if_false]
  have k20 : sf.regs.regs 20#5 = s0.regs.regs 1#5 := by
    rw [hret.kept _ (by decide) (by decide)]
    simp (config := {decide := true}) only [upd_apply, if_true, if_false]
  have k21 : sf.regs.regs 21#5 = c := by
    rw [hret.kept _ (by decide) (by decide)]
    simp (config := {decide := true}) only [upd_apply, if_true, if_false]
  have khi : ∀ k : BitVec 5, 22 ≤ k.toNat → k.toNat < 29 → sf.regs.regs k = s0.regs.regs k := by
    intro k h1 h2
    rw [hret.kept k (by omega) (by omega)]
    have ne : ∀ j : BitVec 5, (j.toNat < 22 ∨ 29 ≤ j.toNat) → k ≠ j := by
      intro j hj e; subst e; omega
    rw [upd_ne _ _ (ne 30#5 (by decide)), upd_ne _ _ (ne 21#5 (by decide)),
      upd_ne _ _ (ne 1#5 (by decide)), upd_ne _ _ (ne 2#5 (by decide)),
      upd_ne _ _ (ne 20#5 (by decide)), upd_ne _ _ (ne 19#5 (by decide)),
      upd_ne _ _ (ne 29#5 (by decide))]
  have hv' : VK s0 sf.vregs.regs := VK.ret (v := s0.vregs.regs) (fun _ _ _ => rfl) hret.vkept
  have hsp := hret.sp
  have hr := hret.running
  have hC := hret.code
  refine Reach.congr (mkS_self sf) ?_
  rw [hpc', hsp]
  clear hret
  generalize sf.regs.regs = r at k19 k20 k21 khi ⊢
  generalize sf.vregs.regs = v at hv' ⊢
  generalize sf.pstate = ps
  generalize sf.mem = m at hpost hC ⊢
  have hs : m ⊨ ((s0.sp - 48#64) ↦ₛ words [s0.regs.regs 29#5, s0.regs.regs 30#5,
      s0.regs.regs 19#5, s0.regs.regs 20#5, s0.regs.regs 21#5, w5]) ∗
      ((c ↦ₛ cb') ∗ memRegion (s0.sp - 4224#64) 4176 ∗
        roData pl ∗ (s0.regs.regs 1#5 ↦ₛ t) ∗ R) :=
    Satisfies.of_eq hpost (by ac_rfl)
  have b0 : m.canRead (s0.sp - 48#64) 8 = true ∧
      m.read64 (s0.sp - 48#64) = s0.regs.regs 29#5 := by
    have := words_read hs 0 (by simp)
    rwa [show s0.sp - 48#64 + BitVec.ofNat 64 (8 * 0) = s0.sp - 48#64 from BitVec.add_zero _]
      at this
  have b1 : m.canRead (s0.sp - 48#64 + 8#64) 8 = true ∧
      m.read64 (s0.sp - 48#64 + 8#64) = s0.regs.regs 30#5 := words_read hs 1 (by simp)
  have b2 : m.canRead (s0.sp - 48#64 + 0x10#64) 8 = true ∧
      m.read64 (s0.sp - 48#64 + 0x10#64) = s0.regs.regs 19#5 := words_read hs 2 (by simp)
  have b3 : m.canRead (s0.sp - 48#64 + 0x18#64) 8 = true ∧
      m.read64 (s0.sp - 48#64 + 0x18#64) = s0.regs.regs 20#5 := words_read hs 3 (by simp)
  have b4 : m.canRead (s0.sp - 48#64 + 0x20#64) 8 = true ∧
      m.read64 (s0.sp - 48#64 + 0x20#64) = s0.regs.regs 21#5 := words_read hs 4 (by simp)
  have a2 : s0.sp - 48#64 + 0x10#64 + 8#64 = s0.sp - 48#64 + 0x18#64 := by
    rw [BitVec.add_assoc]; rfl
  -- cmp x19, #0x10
  refine Reach.mk hr (tag_f hP hC 11 63696
    (ins := .addSubImm .W64 .SUBS .xzr (.gpr 19#5) 0x010#12 false) rfl (by omega) rfl) ?_
  rw [ex_cmp_imm _ (by decide), k19, pc4]
  refine Reach.mk hr (tag_f hP hC 12 63700
    (ins := .addSubImm .W64 .ADD (.gpr 1#5) (.gpr 21#5) 0x040#12 false) rfl (by omega) rfl) ?_
  rw [ex_add_imm _ _ (by decide) (by decide), k21, pc4]
  refine Reach.mk hr (tag_f hP hC 13 63704
    (ins := .ldr .W64 .X64 false (.gpr 21#5) (.Offset .sp 0x20#64)) rfl (by omega) rfl) ?_
  rw [ex_ldr64_sp _ (by decide) _ hTal b4.1, b4.2, pc4]
  refine Reach.mk hr (tag_f hP hC 14 63708
    (ins := .logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 20#5) .LSL 0) rfl (by omega) rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  refine Reach.mk hr (tag_f hP hC 15 63712
    (ins := .moveWide .W64 .MOVZ (.gpr 2#5) 0x0010#16 0) rfl (by omega) rfl) ?_
  rw [ex_movz64 _ (by decide), pc4]
  refine Reach.mk hr (tag_f hP hC 16 63716
    (ins := .condSelect .W64 .CSEL (.gpr 2#5) (.gpr 19#5) (.gpr 2#5) .LS) rfl (by omega)
    rfl) ?_
  rw [ex_csel _ _ _ _ (by decide) (by decide) (by decide), pc4]
  refine Reach.mk hr (tag_f hP hC 17 63720
    (ins := .ldp .W64 false (.gpr 19#5) (.gpr 20#5) (.Offset .sp 0x10#64)) rfl (by omega) rfl) ?_
  rw [ex_ldp64_sp _ _ (by decide) (by decide) _ hTal b2.1 (by rw [a2]; exact b3.1), a2, b2.2,
    b3.2, pc4]
  refine Reach.mk hr (tag_f hP hC 18 63724
    (ins := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 0x30#64)) rfl (by omega)
    rfl) ?_
  rw [ex_ldp64_post_sp _ _ (by decide) (by decide) _ hTal b0.1 b1.1, b0.2, b1.2, pc4,
    show s0.sp - 48#64 + 0x30#64 = s0.sp from BitVec.sub_add_cancel _ _]
  refine Reach.mk hr (tag_f hP hC 19 63728 (ins := .hint 0x1d#7) rfl (by omega) rfl) ?_
  rw [ex_hint, pc4]
  refine b_memcpy hP hr hC ?_
  -- memcpy
  have hbs : sl cb' 64 t.length = (tagBlock key iv A (ct.getD [])).take t.length := by
    rw [← htag']
    show _ = ((cb'.drop 64).take 16).take t.length
    rw [List.take_take, Nat.min_eq_left ht16]
  have hbl : (sl cb' 64 t.length).length = t.length := sl_length _ _ _ (by omega)
  have hfr : m ⊨ memRegion (s0.sp - 4224#64) 4224 ∗ ((c ↦ₛ cb') ∗
      roData pl ∗ (s0.regs.regs 1#5 ↦ₛ t) ∗ R) := by
    have h3 : m ⊨ (memRegion (s0.sp - 4224#64) 4176 ∗
        ((s0.sp - 48#64) ↦ₛ words [s0.regs.regs 29#5, s0.regs.regs 30#5, s0.regs.regs 19#5,
          s0.regs.regs 20#5, s0.regs.regs 21#5, w5])) ∗
        ((c ↦ₛ cb') ∗ roData pl ∗ (s0.regs.regs 1#5 ↦ₛ t) ∗ R) :=
      Satisfies.of_eq hs (by ac_rfl)
    refine sat_sep_mono h3 (Entails.trans (sepConj_mono (Entails.refl _) (words_region _ _)) ?_)
    exact memRegion_merge _ _ 4176 48 eT.symm (by omega) (by omega)
  have hsplit := sat_sep_mono hfr (memRegion_split (s0.sp - 4224#64) 128 4096 (by omega))
  have eS : s0.sp - 4224#64 + BitVec.ofNat 64 128 = s0.sp - 4096#64 := by bv_omega
  rw [eS, carve c cb' 64 t.length (by omega)] at hsplit
  have hdst := sat_sep_mono (Satisfies.of_eq hsplit
    (Q := (s0.regs.regs 1#5 ↦ₛ t) ∗ (memRegion (s0.sp - 4224#64) 128 ∗
      memRegion (s0.sp - 4096#64) 4096 ∗ ((c + BitVec.ofNat 64 64) ↦ₛ sl cb' 64 t.length) ∗
      hole c cb' 64 t.length ∗ roData pl ∗ R)) (by ac_rfl))
    (bytes_entails_memRegion _ _)
  refine hook_entry hE memcpy_mem VerifiedLibraries.Musl.cryptoMemcpySpec
    (s0.regs.regs 1#5, c + BitVec.ofNat 64 64, sl cb' 64 t.length)
    (memcpy_hook (hooksOk hE))
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) rfl
    (memRegion (s0.sp - 4224#64) 128 ∗ hole c cb' 64 t.length ∗
      roData pl ∗ R) hr hal hC ?_ ?_
  · simp only [VerifiedLibraries.Musl.cryptoMemcpySpec, VerifiedLibraries.Musl.cExtern,
      ProofLib.stackAt, VerifiedLibraries.Musl.externStack, mkS_sp, sepConj_assoc]
    rw [sat_pure_sep]
    refine ⟨⟨?_, ?_, ?_⟩, Satisfies.of_eq hdst (by rw [hbl]; ac_rfl)⟩
    · change (mkS _ _ _ _ _ _ _).readReg64 (.gpr 0#5) = _
      rw [mkS_readGpr, if_neg (by decide)]
      simp (config := {decide := true}) only [upd_apply, if_true, if_false, k20]
    · change (mkS _ _ _ _ _ _ _).readReg64 (.gpr 1#5) = _
      rw [mkS_readGpr, if_neg (by decide)]
      simp (config := {decide := true}) only [upd_apply, if_true, if_false]
      rfl
    · change (mkS _ _ _ _ _ _ _).readReg64 (.gpr 2#5) = _
      rw [mkS_readGpr, if_neg (by decide)]
      simp (config := {decide := true}) only [upd_apply, if_true, if_false]
      rw [show (0x0010#16 : BitVec 16).zeroExtend 64 = 16#64 from rfl, k19, csel_min, hbl, hlen]
  intro sf2 hret2 hpost2
  simp only [VerifiedLibraries.Musl.cryptoMemcpySpec, VerifiedLibraries.Musl.cExtern,
    ProofLib.stackAt, VerifiedLibraries.Musl.externStack, mkS_sp, sepConj_assoc] at hpost2
  rw [sat_pure_sep] at hpost2
  obtain ⟨_, hpost2⟩ := hpost2
  refine Reach.done (done_of_ret hret2 ?_ rfl ?_ hv' ?_)
  · simp (config := {decide := true}) only [upd_apply, if_true, if_false]
  · intro k h1 h2
    by_cases h22 : 22 ≤ k.toNat ∧ k.toNat < 29
    · have ne : ∀ j : BitVec 5, j.toNat < 22 ∨ 29 ≤ j.toNat → k ≠ j := by
        intro j hj e; subst e; omega
      rw [upd_ne _ _ (ne 30#5 (by decide)), upd_ne _ _ (ne 29#5 (by decide)),
        upd_ne _ _ (ne 20#5 (by decide)), upd_ne _ _ (ne 19#5 (by decide)),
        upd_ne _ _ (ne 2#5 (by decide)), upd_ne _ _ (ne 2#5 (by decide)),
        upd_ne _ _ (ne 0#5 (by decide)), upd_ne _ _ (ne 21#5 (by decide)),
        upd_ne _ _ (ne 1#5 (by decide))]
      exact khi k h22.1 h22.2
    · have hk : k = BitVec.ofNat 5 k.toNat := by simp
      generalize hj : k.toNat = j at hk h1 h22
      subst hk
      have : j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 29 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> simp (config := {decide := true}) only [upd_apply, if_true, if_false]
  simp only [gcmTagSpec, e0, e1, hc, sepConj_assoc]
  refine gcmCtx_sat cb' hl' (hc ▸ hrep') ?_
  have p1 : sf2.mem ⊨ (memRegion (s0.sp - 4224#64) 128 ∗ memRegion (s0.sp - 4096#64) 4096) ∗
      (((c + BitVec.ofNat 64 64) ↦ₛ sl cb' 64 t.length) ∗ hole c cb' 64 t.length ∗
        (s0.regs.regs 1#5 ↦ₛ sl cb' 64 t.length) ∗ roData pl ∗ R) :=
    Satisfies.of_eq hpost2 (by ac_rfl)
  have p2 := sat_sep_mono p1
    (memRegion_merge (s0.sp - 4224#64) (s0.sp - 4096#64) 128 4096 eS.symm (by omega) (by omega))
  rw [← hbs, carve c cb' 64 t.length (by omega)]
  exact Satisfies.of_eq p2 (by simp only [stackFrame]; ac_rfl)

end AesGcmAll128.B

end
end

section
section
theorem AesGcmDebianAll.gcm_tag_ok_dev :
    AesGcmDebianAll.publicOk "CRYPTO_gcm128_tag" (AesGcmDebianAll.gcmTagSpec 4224 AesGcmDebianAll.gcmRepAll) :=
  AesGcmAll128.B.tag_ok

end
end

section
open AesGcmDebianAll

theorem solution :
    publicOk "CRYPTO_gcm128_tag" (gcmTagSpec 4224 gcmRepAll) := by
  apply AesGcmDebianAll.gcm_tag_ok_dev <;> assumption

end
