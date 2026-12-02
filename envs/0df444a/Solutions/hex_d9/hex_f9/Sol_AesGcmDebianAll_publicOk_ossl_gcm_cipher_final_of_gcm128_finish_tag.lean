-- Prove2me | solution 1 for AesGcmDebianAll.publicOk_ossl_gcm_cipher_final_of_gcm128_finish_tag
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T09:53:26.387747+00:00
-- url     : https://prove2.me/submissions/6ede86cd-1c0f-4c20-af86-ee7776cee39d

import Definitions.hex_43.hex_6e.Def_AesGcmDebianAll_Cpu
import Definitions.hex_19.hex_05.Def_AesGcmDebianAll_GcmRep
import Definitions.hex_6f.hex_9e.Def_AesGcmDebianAll_Math
import Definitions.hex_20.hex_68.Def_AesGcmDebianAll_PlacedObj
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Mathlib.Tactic.IntervalCases
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Mathlib.Data.List.Induction
import Definitions.hex_63.hex_11.Def_Arm64V2_Isa
import Theorems.hex_02.hex_22.Thm_UserSpace_range_of_owns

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

abbrev T : CodeBlock := opensslDebianAesGcmAllText

theorem lib_text : opensslDebianAesGcmAllLib.text = opensslDebianAesGcmAllText := by
  unfold opensslDebianAesGcmAllLib; rfl

theorem text_code : opensslDebianAesGcmAllText.code = opensslDebianAesGcmAllPlacedCode := by
  unfold opensslDebianAesGcmAllText; rfl

theorem code_length : opensslDebianAesGcmAllPlacedCode.length = 79792 := by decide +kernel

theorem text_length : opensslDebianAesGcmAllLib.text.code.length = 79792 := by
  rw [lib_text, text_code, code_length]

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

theorem ex_bl (off : BitVec 64) :
    execInstWithSvc svc (.bl off) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + off) (upd r 30#5 (pc + 4#64)) sp ps m v := by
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

theorem read8_of {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (j : Nat) (hj : j < bs.length) : m.read8 (a + BitVec.ofNat 64 j) = bs[j] := (h j hj).1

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

/-- `bs` with `new` written over it at offset `off`. -/
def splice (bs : List (BitVec 8)) (off : Nat) (new : List (BitVec 8)) : List (BitVec 8) :=
  bs.take off ++ new ++ bs.drop (off + new.length)

theorem unpack64_eq_leBytes (v : BitVec 64) : unpack64 v = leBytes 8 v := by
  simp [unpack64, leBytes, List.range_succ]

theorem leBytes_length {w : Nat} (n : Nat) (v : BitVec w) : (leBytes n v).length = n := by
  simp [leBytes]

theorem leBytes_getElem {w : Nat} (n : Nat) (v : BitVec w) (j : Nat)
    (hj : j < (leBytes n v).length) : (leBytes n v)[j] = v.extractLsb' (8 * j) 8 := by
  simp [leBytes]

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
set_option autoImplicit false
namespace AesGcmAllInitFrozen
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

theorem steps_cl' {p : Program} {s sf : State} (h : V2.Steps V2.isa cpu p s sf)
    (hL : p.CodeLoaded s.mem) : p.CodeLoaded sf.mem := AesGcmAllInitFrozen.steps_cl h p hL

/-! ## Stack frames -/

theorem bytes8_word (l : List (BitVec 8)) (hl : l.length = 8) : ∃ v : BitVec 64, unpack64 v = l := by
  match l, hl with
  | [b0, b1, b2, b3, b4, b5, b6, b7], _ =>
    refine ⟨b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0, ?_⟩
    simp only [unpack64, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
      interval_cases i <;> simp

theorem sub_add8 (sp : BitVec 64) (a : Nat) :
    sp - BitVec.ofNat 64 (a + 8) + 8#64 = sp - BitVec.ofNat 64 a := by
  rw [show BitVec.ofNat 64 (a + 8) = BitVec.ofNat 64 a + 8#64 by rw [BitVec.ofNat_add]]
  generalize BitVec.ofNat 64 a = x
  bv_omega

theorem slots_eq (sp : BitVec 64) (k : Nat) : ∀ (n : Nat) (cont : SepProp → SepProp),
    stackFrameSlotsCont sp k (n + 1) cont =
      ∃∗ bs : List (BitVec 8), ⌜bs.length = 8 * (n + 1)⌝ ∗
        cont ((sp - BitVec.ofNat 64 (8 * (k + n + 1))) ↦ₛ bs) := by
  intro n
  induction n with
  | zero =>
    intro cont
    ext h
    simp only [stackFrameSlotsCont, SepProp.holds_sepExists_iff, pure_sepConj_holds]
    have e : (k + 1) * 8 = 8 * (k + 0 + 1) := by omega
    rw [e]
    constructor
    · rintro ⟨v, hv⟩
      rw [pointsTo64_eq_bytes] at hv
      exact ⟨unpack64 v, rfl, hv⟩
    · rintro ⟨bs, hl, hb⟩
      obtain ⟨v, rfl⟩ := bytes8_word bs hl
      exact ⟨v, by rw [pointsTo64_eq_bytes]; exact hb⟩
  | succ n ih =>
    intro cont
    ext h
    rw [stackFrameSlotsCont]
    simp only [SepProp.holds_sepExists_iff, ih, pure_sepConj_holds]
    have e1 : (k + n + 2) * 8 = 8 * (k + n + 1) + 8 := by omega
    have e2 : 8 * (k + (n + 1) + 1) = 8 * (k + n + 1) + 8 := by omega
    have key : ∀ (v : BitVec 64) (bs : List (BitVec 8)),
        ((sp - BitVec.ofNat 64 ((k + n + 2) * 8)) ↦₆₄ v) ∗
          ((sp - BitVec.ofNat 64 (8 * (k + n + 1))) ↦ₛ bs) =
        ((sp - BitVec.ofNat 64 (8 * (k + (n + 1) + 1))) ↦ₛ (unpack64 v ++ bs)) := by
      intro v bs
      rw [e1, e2, pointsToBytes_append, pointsTo64_eq_bytes, unpack64_length,
        show BitVec.ofNat 64 8 = 8#64 from rfl, sub_add8]
    constructor
    · rintro ⟨v, bs, hl, hb⟩
      rw [key] at hb
      exact ⟨_, by simp [hl]; omega, hb⟩
    · rintro ⟨bs, hl, hb⟩
      obtain ⟨v, hv⟩ := bytes8_word (bs.take 8) (by simp; omega)
      refine ⟨v, bs.drop 8, by simp; omega, ?_⟩
      rw [key, hv, List.take_append_drop]
      exact hb

theorem frame_eq (sp : BitVec 64) (N : Nat) (h8 : N % 8 = 0) (h0 : 0 < N) :
    stackFrameAt sp N = ∃∗ bs : List (BitVec 8), ⌜bs.length = N⌝ ∗ ((sp - BitVec.ofNat 64 N) ↦ₛ bs) := by
  obtain ⟨n, hn⟩ : ∃ n, N = 8 * (n + 1) := ⟨N / 8 - 1, by omega⟩
  unfold stackFrameAt
  rw [if_neg (by simp; omega), if_pos (by simpa using h8)]
  unfold stackFrameSlotsFrom
  rw [show N / 8 = n + 1 by omega, slots_eq]
  simp only [Nat.zero_add, ← hn]

/-- The contracts' `stackFrame s N` (a region) as stack slots. -/
theorem region_frame (s : State) (N : Nat) (h8 : N % 8 = 0) (h0 : 0 < N) (hN : N < 2 ^ 64) :
    stackFrame s N = stackFrameAt s.sp N := by
  rw [frame_eq _ N h8 h0]
  unfold stackFrame
  ext h
  constructor
  · intro hh
    obtain ⟨bs, hb⟩ := memRegion_entails_bytes _ N hN h hh
    exact ⟨bs, hb⟩
  · rintro ⟨bs, hb⟩
    obtain ⟨hl, hb⟩ := pure_sepConj_holds.mp hb
    have := bytes_entails_memRegion (s.sp - BitVec.ofNat 64 N) bs h hb
    rwa [hl] at this

/-- The top `a` bytes and the `b` bytes below them. -/
theorem frame_split (sp : BitVec 64) (a b N : Nat) (hN : N = a + b) (ha : a % 8 = 0) (ha0 : 0 < a)
    (hb : b % 8 = 0) (hb0 : 0 < b) :
    stackFrameAt sp N = stackFrameAt (sp - BitVec.ofNat 64 a) b ∗ stackFrameAt sp a := by
  subst hN
  rw [frame_eq sp (a + b) (by omega) (by omega), frame_eq _ b hb hb0, frame_eq sp a ha ha0]
  have e1 : sp - BitVec.ofNat 64 a - BitVec.ofNat 64 b = sp - BitVec.ofNat 64 (a + b) := by
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 a = x; generalize BitVec.ofNat 64 b = y
    bv_omega
  have e2 : sp - BitVec.ofNat 64 (a + b) + BitVec.ofNat 64 b = sp - BitVec.ofNat 64 a := by
    rw [BitVec.ofNat_add]; generalize BitVec.ofNat 64 a = x; generalize BitVec.ofNat 64 b = y
    bv_omega
  ext h
  simp only [sepExists_sepConj, SepProp.holds_sepExists_iff]
  constructor
  · rintro ⟨bs, hh⟩
    obtain ⟨hl, hh⟩ := pure_sepConj_holds.mp hh
    rw [pointsToBytes_split _ bs b (by omega), e2] at hh
    refine ⟨bs.take b, ?_⟩
    rw [sepConj_assoc, pure_sepConj_holds]
    refine ⟨by simp; omega, ?_⟩
    rw [e1, sepConj_comm, sepExists_sepConj, SepProp.holds_sepExists_iff]
    refine ⟨bs.drop b, ?_⟩
    rw [sepConj_assoc, pure_sepConj_holds]
    refine ⟨by simp; omega, ?_⟩
    rw [sepConj_comm]; exact hh
  · rintro ⟨l, hh⟩
    rw [sepConj_assoc, pure_sepConj_holds] at hh
    obtain ⟨hl, hh⟩ := hh
    rw [sepConj_comm, sepExists_sepConj, SepProp.holds_sepExists_iff] at hh
    obtain ⟨u, hh⟩ := hh
    rw [sepConj_assoc, pure_sepConj_holds] at hh
    obtain ⟨hu, hh⟩ := hh
    refine ⟨l ++ u, ?_⟩
    rw [pure_sepConj_holds, pointsToBytes_append, hl, e2, ← e1, sepConj_comm]
    exact ⟨by simp; omega, hh⟩

theorem frame32 (sp : BitVec 64) :
    stackFrameAt sp 32 = ∃∗ v0 : BitVec 64, ∃∗ v1 : BitVec 64, ∃∗ v2 : BitVec 64, ∃∗ v3 : BitVec 64,
      ((sp - 32#64) ↦₆₄ v0) ∗ ((sp - 24#64) ↦₆₄ v1) ∗ ((sp - 16#64) ↦₆₄ v2) ∗ ((sp - 8#64) ↦₆₄ v3) :=
  rfl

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

theorem ex_movz32' (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 16) :
    execInstWithSvc svc (.moveWide .W32 .MOVZ (.gpr d) imm 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (imm.zeroExtend 64)) sp ps m v := by
  rw [ex_movz32 _ hd]
  congr 2
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth]
  by_cases h : i < 32
  · simp [h, hi]
  · simp [h, hi, BitVec.getLsbD_of_ge imm i (by omega)]

theorem ex_tbz' (t : BitVec 5) (ht : t ≠ 31#5) (b : Nat) (off : BitVec 64) :
    execInstWithSvc svc (.tbz .W32 false (.gpr t) b off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if (r t).getLsbD b = false then pc + off else pc + 4#64) r sp ps m v := by
  cases h : (r t).getLsbD b <;> simp [execInstWithSvc, ht, h]

end exec

/-! ## The capability word -/

/-! ## The engine of the provider context -/

theorem add_ofNat_eq (ctx : BitVec 64) (a b c : Nat) (h : a + b = c) :
    ctx + BitVec.ofNat 64 a + BitVec.ofNat 64 b = ctx + BitVec.ofNat 64 c := by
  rw [add_add_ofNat, h]

theorem uAt_congr (n : Nat) (a b : List (BitVec 8)) (i j : Nat)
    (h : ∀ k, k < n → a.getD (i + k) 0 = b.getD (j + k) 0) : uAt n a i = uAt n b j := by
  unfold uAt
  suffices ∀ l : List Nat, (∀ k ∈ l, k < n) →
      l.foldr (fun i_1 acc => acc * 256 + (a.getD (i + i_1) 0).toNat) 0 =
      l.foldr (fun i_1 acc => acc * 256 + (b.getD (j + i_1) 0).toNat) 0 from
    this _ (fun k hk => List.mem_range.mp hk)
  intro l hl
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.foldr_cons]
    rw [ih (fun k hk => hl k (List.mem_cons_of_mem _ hk)), h x (hl x (by simp))]

theorem uAt_unpack (v : BitVec 64) : uAt 8 (unpack64 v) 0 = v.toNat := by
  simp only [uAt, unpack64, List.range, List.range.loop, List.foldr_cons, List.foldr_nil,
    Nat.zero_add, List.getD_cons_zero, List.getD_cons_succ, BitVec.extractLsb'_toNat,
    Nat.shiftRight_eq_div_pow]
  have := v.isLt
  omega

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

theorem Bnd_bytesIn' (ro : Bool) (a : BitVec 64) (bs : List (BitVec 8))
    (h : 0 < bs.length → UserSpace.Range a bs.length) : Bnd (bytesIn ro a bs) := by
  unfold bytesIn; cases ro
  · exact Bnd_bytes' bs a h
  · cases bs with
    | nil => unfold pointsToBytesRO; exact Bnd_emp
    | cons b bs => exact Bnd_bytesRO _ a (h (by simp))

theorem Bnd_stack (s : State) (n : Nat) (h : 0 < n → UserSpace.Range (s.sp - BitVec.ofNat 64 n) n) :
    Bnd (stackFrame s n) := Bnd_memRegion' _ n h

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
/-! # Shared lemmas of the four provider wrappers (`ossl_gcm_setiv`, `ossl_gcm_aad_update`,
`ossl_gcm_cipher_final`, `ossl_gcm_one_shot`) on semantics v2

The engine of the provider context opened at the `gcm` boundary (offset 248 + 448) with the
configuration `provRepOf` chose, and closed again; the `Range`s of the pieces from `within`; the
instruction shapes the wrappers use that the framework lacks. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllGoalW

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmAll128.B AesGcmAllProvInit
open AesGcmDebian (leBytes uAt bytesIn GcmAbs)

/-! ## The engine -/

theorem uAt_drop448 (eb : List (BitVec 8)) : uAt 8 (eb.drop 448) 0 = uAt 8 eb 448 := by
  apply uAt_congr
  intro k _
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.zero_add]

theorem uAt_append448 (cb tl : List (BitVec 8)) (h : cb.length = 448) :
    uAt 8 (cb ++ tl) 448 = uAt 8 tl 0 := by
  apply uAt_congr
  intro k _
  simp only [List.getD_eq_getElem?_getD, Nat.zero_add]
  rw [List.getElem?_append_right (by omega), h, Nat.add_sub_cancel_left]

/-- The engine opened at the end of `gcm`, with the configuration `provRepOf` chose. -/
theorem eng_open2 {Rep : GcmRep} {cpu : V2.Cpu} {pl : Placement} {ctx : BitVec 64} {st : GcmAbs}
    {m : Memory} {F : SepProp} (hs : m ⊨ provEng (provRepOf Rep) cpu pl ctx st ∗ F) :
    ∃ (cfg : GcmCfg) (cb tl : List (BitVec 8)), CfgCpu cpu cfg ∧ cb.length = 448 ∧
      tl.length = 264 ∧ Rep cfg pl (ctx + 248#64) (ctx + 704#64) cb st ∧
      KeyOk cfg.impl st.key ((tl.drop 8).take 244) ∧
      (CtrFnOk cpu pl cfg.impl (BitVec.ofNat 64 (uAt 8 tl 0)) ∨ (cfg.impl = .c ∧ uAt 8 tl 0 = 0)) ∧
      (m ⊨ ((ctx + 248#64) ↦ₛ cb) ∗ ((ctx + 696#64) ↦ₛ tl) ∗ F) := by
  unfold provEng at hs
  rw [sepExists_sepConj, sat_sepExists] at hs
  obtain ⟨eb, hs⟩ := hs
  rw [sepConj_assoc, sat_pure_sep] at hs
  obtain ⟨⟨hl, cfg, hcfg, hR, hK, hC⟩, hs⟩ := hs
  refine ⟨cfg, eb.take 448, eb.drop 448, hcfg, by simp; omega, by simp; omega, hR, ?_, ?_, ?_⟩
  · rw [List.drop_drop]; exact hK
  · rw [uAt_drop448]; exact hC
  · rw [pointsToBytes_split _ eb 448 (by omega), add_ofNat_eq ctx 248 448 696 rfl] at hs
    exact Satisfies.of_eq hs (by ac_rfl)

/-- The engine closed from its two parts. -/
theorem eng_close2 {Rep : GcmRep} {cpu : V2.Cpu} {pl : Placement} {ctx : BitVec 64} {st : GcmAbs}
    {cfg : GcmCfg} {cb tl : List (BitVec 8)} (hcfg : CfgCpu cpu cfg) (lcb : cb.length = 448)
    (ltl : tl.length = 264) (hR : Rep cfg pl (ctx + 248#64) (ctx + 704#64) cb st)
    (hK : KeyOk cfg.impl st.key ((tl.drop 8).take 244))
    (hC : CtrFnOk cpu pl cfg.impl (BitVec.ofNat 64 (uAt 8 tl 0)) ∨ (cfg.impl = .c ∧ uAt 8 tl 0 = 0))
    {m : Memory} {F : SepProp}
    (hs : m ⊨ ((ctx + 248#64) ↦ₛ cb) ∗ ((ctx + 696#64) ↦ₛ tl) ∗ F) :
    m ⊨ provEng (provRepOf Rep) cpu pl ctx st ∗ F := by
  have hl : (cb ++ tl).length = 712 := by simp [lcb, ltl]
  have t1 : (cb ++ tl).take 448 = cb := List.take_left' lcb
  have d1 : (cb ++ tl).drop 448 = tl := List.drop_left' lcb
  have d2 : (cb ++ tl).drop 456 = tl.drop 8 := by
    rw [show 456 = 448 + 8 from rfl, ← List.drop_drop, d1]
  unfold provEng
  rw [sepExists_sepConj, sat_sepExists]
  refine ⟨cb ++ tl, ?_⟩
  rw [sepConj_assoc, sat_pure_sep]
  refine ⟨⟨hl, cfg, hcfg, by rw [t1]; exact hR, by rw [d2]; exact hK, by rw [uAt_append448 _ _ lcb]; exact hC⟩, ?_⟩
  rw [pointsToBytes_split _ (cb ++ tl) 448 (by omega), add_ofNat_eq ctx 248 448 696 rfl, t1, d1]
  exact Satisfies.of_eq hs (by ac_rfl)

theorem bytesIn_false (a : BitVec 64) (bs : List (BitVec 8)) : bytesIn false a bs = (a ↦ₛ bs) := rfl

theorem gcmCtx_intro {Rep : GcmRep} {cfg : GcmCfg} {pl : Placement} {ctx kp : BitVec 64} {st : GcmAbs}
    {cb : List (BitVec 8)} {m : Memory} {F : SepProp} (lcb : cb.length = 448)
    (hR : Rep cfg pl ctx kp cb st) (hs : m ⊨ (ctx ↦ₛ cb) ∗ F) :
    m ⊨ gcmCtx Rep cfg pl ctx kp st ∗ F := by
  unfold gcmCtx
  rw [sepExists_sepConj, sat_sepExists]
  refine ⟨cb, ?_⟩
  rw [sepConj_assoc, sat_pure_sep]
  exact ⟨⟨lcb, hR⟩, hs⟩

theorem gcmCtx_elim {Rep : GcmRep} {cfg : GcmCfg} {pl : Placement} {ctx kp : BitVec 64} {st : GcmAbs}
    {m : Memory} {F : SepProp} (hs : m ⊨ gcmCtx Rep cfg pl ctx kp st ∗ F) :
    ∃ cb : List (BitVec 8), cb.length = 448 ∧ Rep cfg pl ctx kp cb st ∧ (m ⊨ (ctx ↦ₛ cb) ∗ F) := by
  unfold gcmCtx at hs
  rw [sepExists_sepConj, sat_sepExists] at hs
  obtain ⟨cb, hs⟩ := hs
  rw [sepConj_assoc, sat_pure_sep] at hs
  exact ⟨cb, hs.1.1, hs.1.2, hs.2⟩

/-! ## Words inside readable bytes -/

theorem eq_of_bytes64 {x y : BitVec 64}
    (h : ∀ j, j < 8 → x.extractLsb' (8 * j) 8 = y.extractLsb' (8 * j) 8) : x = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have := congrArg (fun b : BitVec 8 => b.getLsbD (i % 8)) (h (i / 8) (by omega))
  simpa [BitVec.getLsbD_extractLsb', show i % 8 < 8 by omega, Nat.div_add_mod] using this

theorem read64_word {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (w : BitVec 64) (hn : off + 8 ≤ bs.length) (e : (bs.drop off).take 8 = leBytes 8 w) :
    m.read64 (a + BitVec.ofNat 64 off) = w := by
  apply eq_of_bytes64; intro j hj
  rw [read64_of h off hn j hj]
  have := congrArg (fun l : List (BitVec 8) => l[j]?) e
  simp only [List.getElem?_take, if_pos hj, List.getElem?_drop] at this
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by rw [leBytes_length]; omega),
    Option.some.injEq, leBytes_getElem] at this
  exact this

theorem load64_at {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 8 ≤ bs.length) :
    (m.read64 (a + BitVec.ofNat 64 off)).toNat = uAt 8 bs off := by
  obtain ⟨v, hv⟩ := bytes8_word ((bs.drop off).take 8) (by simp; omega)
  rw [read64_word h off v hn (by rw [← hv, unpack64_eq_leBytes]), ← uAt_unpack v]
  apply uAt_congr
  intro k hk
  rw [hv]
  simp only [List.getD_eq_getElem?_getD, Nat.zero_add, List.getElem?_take, if_pos hk,
    List.getElem?_drop]

/-! ## Ranges -/

theorem within_rest {A B R : SepProp} {m : Memory} (h : m ⊨ UserSpace.within (A ∗ B) ∗ R) :
    m ⊨ UserSpace.within B ∗ (UserSpace.within A ∗ R) :=
  Satisfies.of_eq (within_split' h) (by ac_rfl)

theorem wl {A B R : SepProp} {m : Memory} (h : m ⊨ UserSpace.within (A ∗ B) ∗ R) :
    ∃ F : SepProp, m ⊨ UserSpace.within A ∗ F := ⟨_, within_split' h⟩

theorem wr {A B R : SepProp} {m : Memory} (h : m ⊨ UserSpace.within (A ∗ B) ∗ R) :
    ∃ F : SepProp, m ⊨ UserSpace.within B ∗ F := ⟨_, within_rest h⟩

theorem rng_eng {PRep : ProvRep} {cpu : V2.Cpu} {pl : Placement} {ctx : BitVec 64} {st : GcmAbs}
    {F : SepProp} {m : Memory} (h : m ⊨ UserSpace.within (provEng PRep cpu pl ctx st) ∗ F) :
    UserSpace.Range (ctx + 248#64) 712 := by
  unfold provEng at h
  obtain ⟨eb, h⟩ := within_exists h
  have h1 := within_split' h
  have h2 := within_pure h1
  have := rng_bytes h2.2 (by rw [h2.1.1]; omega)
  rwa [h2.1.1] at this

/-! ## Instructions -/

theorem cmp32_z (x y : BitVec 32) : (AddWithCarry32 x (~~~y) true).2.z = decide (x = y) := by
  have : (AddWithCarry32 x (~~~y) true).2.z =
      ((1#33 + ((~~~y).zeroExtend 33 + x.zeroExtend 33)).truncate 32 == 0#32) := rfl
  rw [this, Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, BitVec.truncate_eq_setWidth,
    BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_not,
    BitVec.toNat_ofNat]
  have hx := x.isLt; have hy := y.isLt
  omega

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_cmp32_imm0 (n : BitVec 5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.addSubImm .W32 .SUBS .xzr (.gpr n) 0#12 false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp (AddWithCarry32 ((r n).truncate 32) (~~~(0#32)) true).2 m v := by
  simp [execInstWithSvc, execAddSubImm, evalAddSub, State.readReg, State.writeReg, State.readReg32,
    hn]

theorem ex_csinc32 (d : BitVec 5) (hd : d ≠ 31#5) (c : CondCode) :
    execInstWithSvc svc (.condSelect .W32 .CSINC (.gpr d) .xzr .xzr c) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (if ConditionHolds c ps = true then 0#64 else 1#64)) sp ps m v := by
  by_cases h : ConditionHolds c ps = true <;>
    simp [execInstWithSvc, execCondSelect, State.readReg, State.writeReg, State.readReg32, hd, h]

end exec

end AesGcmAllGoalW

end
end

section
section
/-! # `ossl_gcm_cipher_final` over `provRepOf Rep`, on semantics v2

A port of mission B's accepted walk (`AesGcmGoal.final_ok`): the 34 words at text offset `0x102e4`;
when encrypting, one call to `CRYPTO_gcm128_tag` (offset `0xf8a4`), when decrypting one call to
`CRYPTO_gcm128_finish` (offset `0xf72c`), each with the context `ctx + 248` in the configuration the
engine's representation names. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllGoalW

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw AesGcmAll128.B AesGcmAllProvInit
open AesGcmDebian (leBytes uAt bytesIn GcmAbs encBit taglenOf setTaglen16)
open AesGcmDebian.Sp80038D AesGcmDebian.Fips197

def WFinal : List (BitVec 32) :=
  [0xd503233f#32, 0xa9be7bfd#32, 0x910003fd#32, 0xf9000bf3#32,
   0xaa0003f3#32, 0x39415000#32, 0x360001e0#32, 0x9103e260#32, 0xd2800202#32, 0x94000000#32,
   0xd2800201#32, 0x52800020#32, 0xf9000e61#32, 0xf9400bf3#32, 0xa8c27bfd#32, 0xd50323bf#32,
   0xd2800001#32, 0xd2800002#32, 0xd2800010#32, 0xd2800011#32, 0xd65f03c0#32, 0xf9400e62#32,
   0x9103e260#32, 0x94000000#32, 0x7100001f#32, 0xf9400bf3#32, 0x1a9f17e0#32, 0xa8c27bfd#32,
   0xd50323bf#32, 0xd2800001#32, 0xd2800002#32, 0xd2800010#32, 0xd2800011#32, 0xd65f03c0#32]

theorem sl_final : Slice 0x102e4 WFinal := by unfold Slice WFinal; decide +kernel

theorem publicOk_ossl_gcm_cipher_final_of_gcm128_finish_tag_dev (Rep : GcmRep)
    (hfin : publicOk "CRYPTO_gcm128_finish" (gcmFinishSpec 4176 Rep))
    (htag : publicOk "CRYPTO_gcm128_tag" (gcmTagSpec 4224 Rep)) :
    publicOk "ossl_gcm_cipher_final" (provFinalSpec 4256 (provRepOf Rep)) := by
  refine publicOk_ofW 0x102e4 (by unfold opensslDebianAesGcmAllLib; decide +kernel)
    (by unfold opensslDebianAesGcmAllText; decide +kernel)
    (by unfold opensslDebianAesGcmAllText; decide +kernel)
    fun cpu pl ex hE g R s0 hpc hrun hpre hal hCL => ?_
  obtain ⟨pm, key, iv, A, ct, t⟩ := g
  have hP := placeable hE
  change s0.mem ⊨ UserSpace.within ((⌜BaseCpu cpu ∧ pm.length = 88 ∧ s0.readReg64 .x1 ≠ 0 ∧
      (if encBit pm then t.length = 16 else t.length = taglenOf pm ∧ taglenOf pm ≤ 16)⌝ ∗
    (s0.readReg64 .x0 ↦ₛ pm) ∗
    provEng (provRepOf Rep) cpu pl (s0.readReg64 .x0) ⟨key, some iv, A, ct⟩ ∗
    (s0.readReg64 .x1 ↦ₛ t) ∗ stackFrame s0 4256) ∗ roData pl) ∗ R at hpre
  obtain ⟨_, hX⟩ := wl hpre
  obtain ⟨_, hRo⟩ := wr hpre
  have hro : Bnd (roData pl) := bnd_roData hRo
  obtain ⟨_, hX1⟩ := wr hX
  obtain ⟨_, hX2⟩ := wr hX1
  obtain ⟨_, hEw⟩ := wl hX2
  obtain ⟨_, hX3⟩ := wr hX2
  obtain ⟨_, hTw⟩ := wl hX3
  obtain ⟨_, hSw⟩ := wr hX3
  have rEng := rng_eng hEw
  have rT : 0 < t.length → UserSpace.Range (s0.readReg64 .x1) t.length := fun hn => rng_bytes hTw hn
  have rS : UserSpace.Range (s0.sp - BitVec.ofNat 64 4256) 4256 := rng_stack hSw (by omega)
  have hpre := unwithin hpre
  rw [sepConj_assoc] at hpre
  rw [← mkS_self s0, hpc]
  generalize hr : s0.regs.regs = r
  generalize hm : s0.mem = m
  rw [hm] at hpre hCL
  generalize hsp : s0.sp = sp at hal rS ⊢
  generalize hps : s0.pstate = ps
  generalize hvv : s0.vregs.regs = v
  rw [region_frame s0 4256 rfl (by omega) (by omega)] at hpre
  have e0 : s0.readReg64 .x0 = r 0#5 := by rw [← hr]; rfl
  have e1 : s0.readReg64 .x1 = r 1#5 := by rw [← hr]; rfl
  rw [e0] at rEng
  rw [e1] at rT
  rw [sepConj_assoc, sat_pure_sep, e0, e1, hsp] at hpre
  obtain ⟨⟨hbase, hpm, htz, hcond⟩, hpre⟩ := hpre
  have hpre1 : m ⊨ provEng (provRepOf Rep) cpu pl (r 0#5) ⟨key, some iv, A, ct⟩ ∗ (stackFrameAt sp 4256 ∗
      (r 0#5 ↦ₛ pm) ∗ (r 1#5 ↦ₛ t) ∗ roData pl ∗ R) :=
    Satisfies.of_eq hpre (by ac_rfl)
  obtain ⟨cfg, cb, tl, hcfg, lcb, ltl, hRep, hK, hC, hm1⟩ := eng_open2 hpre1
  rw [frame_split sp 32 4224 4256 rfl rfl (by omega) rfl (by omega), frame32] at hm1
  have hm2 : m ⊨ (∃∗ v0 : BitVec 64, ∃∗ v1 : BitVec 64, ∃∗ v2 : BitVec 64, ∃∗ v3 : BitVec 64,
      ((sp - 32#64) ↦₆₄ v0) ∗ ((sp - 24#64) ↦₆₄ v1) ∗ ((sp - 16#64) ↦₆₄ v2) ∗ ((sp - 8#64) ↦₆₄ v3)) ∗
      (stackFrameAt (sp - BitVec.ofNat 64 32) 4224 ∗ ((r 0#5 + 248#64) ↦ₛ cb) ∗
        ((r 0#5 + 696#64) ↦ₛ tl) ∗
        (r 0#5 ↦ₛ pm) ∗ (r 1#5 ↦ₛ t) ∗ roData pl ∗ R) :=
    Satisfies.of_eq hm1 (by ac_rfl)
  simp only [sepExists_sepConj, sat_sepExists] at hm2
  obtain ⟨o0, o1, o2, o3, hm2⟩ := hm2
  simp only [show BitVec.ofNat 64 32 = 32#64 from rfl, sepConj_assoc] at hm2
  have a8 : sp - 32#64 + 8#64 = sp - 24#64 := by bv_omega
  have a16 : sp - 32#64 + 16#64 = sp - 16#64 := by bv_omega
  have aneg : sp + 0xffffffffffffffe0#64 = sp - 32#64 := by bv_omega
  have hal' : (sp - 32#64) &&& 0b1111#64 = 0#64 := al16_sub sp 32 rfl (by decide) hal
  generalize hRst : (((sp - 8#64) ↦₆₄ o3) ∗ stackFrameAt (sp - 32#64) 4224 ∗
        ((r 0#5 + 248#64) ↦ₛ cb) ∗ ((r 0#5 + 696#64) ↦ₛ tl) ∗ (r 0#5 ↦ₛ pm) ∗ (r 1#5 ↦ₛ t) ∗
        roData pl ∗ R) = Rst at hm2
  have hm2a : m ⊨ ((sp - 32#64) ↦₆₄ o0) ∗ (((sp - 24#64) ↦₆₄ o1) ∗ ((sp - 16#64) ↦₆₄ o2) ∗ Rst) :=
    Satisfies.of_eq hm2 (by ac_rfl)
  have c0 := sat64_read hm2a
  have c1m : m.canWrite (sp - 24#64) 8 = true :=
    (sat64_read (show m ⊨ ((sp - 24#64) ↦₆₄ o1) ∗ (((sp - 32#64) ↦₆₄ o0) ∗ ((sp - 16#64) ↦₆₄ o2) ∗ Rst) from
      Satisfies.of_eq hm2a (by ac_rfl))).2.2
  have hw1 := sat64_write hm2a (r 29#5)
  have hw2 := sat64_write (show m.write64 (sp - 32#64) (r 29#5) ⊨ ((sp - 24#64) ↦₆₄ o1) ∗
    (((sp - 32#64) ↦₆₄ r 29#5) ∗ ((sp - 16#64) ↦₆₄ o2) ∗ Rst) from Satisfies.of_eq hw1 (by ac_rfl)) (r 30#5)
  refine stepI hrun hP hCL sl_final (by decide) (by decide) (i := 0) rfl rfl
    (by decide +kernel) (ins := .hint 0x19#7) (by rfl) ?_
  rw [ex_hint, pc4]
  refine stepCI hrun hP hCL sl_final (by decide) (by decide) (i := 1) rfl rfl
    (by decide +kernel) (ins := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp 0xffffffffffffffe0#64)) (by rfl) ?_
  rw [ex_stp64_pre_sp 29#5 30#5 (by decide) (by decide) _ hal (by rw [aneg]; exact c0.2.2)
    (by rw [aneg, a8]; exact c1m), pc4, aneg, a8]
  intro hCL1
  rw [mkS_mem] at hCL1
  have hw2' : (m.write64 (sp - 32#64) (r 29#5)).write64 (sp - 24#64) (r 30#5) ⊨
      ((sp - 16#64) ↦₆₄ o2) ∗ (((sp - 32#64) ↦₆₄ r 29#5) ∗ ((sp - 24#64) ↦₆₄ r 30#5) ∗ Rst) :=
    Satisfies.of_eq hw2 (by ac_rfl)
  generalize (m.write64 (sp - 32#64) (r 29#5)).write64 (sp - 24#64) (r 30#5) = m1 at hw2' hCL1 ⊢
  have c2 := sat64_read hw2'
  refine stepI hrun hP hCL1 sl_final (by decide) (by decide) (i := 2) rfl rfl
    (by decide +kernel) (ins := .addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false) (by rfl) ?_
  rw [ex_add_gpr_sp 29#5 (by decide), pc4]
  refine stepCI hrun hP hCL1 sl_final (by decide) (by decide) (i := 3) rfl rfl
    (by decide +kernel) (ins := .str .X64 (.gpr 19#5) (.Offset .sp 0x10#64)) (by rfl) ?_
  rw [ex_str64_sp 19#5 (by decide) _ hal' (by rw [a16]; exact c2.2.2), pc4, a16]
  simp only [upd_apply, BitVec.reduceEq, if_false]
  intro hCL2
  rw [mkS_mem] at hCL2
  have hw3 := sat64_write hw2' (r 19#5)
  generalize m1.write64 (sp - 16#64) (r 19#5) = m2 at hw3 hCL2 ⊢
  rw [← hRst] at hw3
  have hpmR : Readable m2 (r 0#5) pm := readable_of_rw (F :=
      ((sp - 16#64) ↦₆₄ r 19#5) ∗ ((sp - 32#64) ↦₆₄ r 29#5) ∗ ((sp - 24#64) ↦₆₄ r 30#5) ∗
      ((sp - 8#64) ↦₆₄ o3) ∗ stackFrameAt (sp - 32#64) 4224 ∗
      ((r 0#5 + 248#64) ↦ₛ cb) ∗ ((r 0#5 + 696#64) ↦ₛ tl) ∗ (r 1#5 ↦ₛ t) ∗ roData pl ∗ R)
    (Satisfies.of_eq hw3 (by ac_rfl))
  refine stepI hrun hP hCL2 sl_final (by decide) (by decide) (i := 4) rfl rfl
    (by decide +kernel) (ins := .logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 0#5) .LSL 0) (by rfl) ?_
  rw [ex_mov 19#5 0#5 (by decide) (by decide), pc4]
  refine stepI hrun hP hCL2 sl_final (by decide) (by decide) (i := 5) rfl rfl
    (by decide +kernel) (ins := .ldr .W32 .B8 false (.gpr 0#5) (.Offset (.gpr 0#5) 0x54#64)) (by rfl) ?_
  have c84 : m2.canRead (r 0#5 + 0x54#64) 1 = true := by
    have := canRead_slice hpmR 84 1 (by omega)
    simpa using this
  have v84 : m2.read8 (r 0#5 + 0x54#64) = pm.getD 84 0 := by
    have := read8_of hpmR 84 (by omega)
    rw [show (0x54#64 : BitVec 64) = BitVec.ofNat 64 84 from rfl, this,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  rw [ex_ldrb 0#5 0#5 (by decide) (by decide) _ (by simp only [upd_apply, BitVec.reduceEq, if_false]; exact c84),
    pc4]
  simp only [upd_apply, BitVec.reduceEq, if_false, v84]
  refine stepI hrun hP hCL2 sl_final (by decide) (by decide) (i := 6) rfl rfl
    (by decide +kernel) (ins := .tbz .W32 false (.gpr 0#5) 0 0x3c#64) (by rfl) ?_
  rw [ex_tbz' 0#5 (by decide)]
  have hbit : ((pm.getD 84 0).zeroExtend 64).getLsbD 0 = encBit pm := by
    simp [encBit]
  simp only [upd_apply, if_true, hbit]
  cases henc : encBit pm
  case true =>
    rw [if_neg (by simp), pc4]
    rw [henc, if_pos rfl] at hcond
    refine stepI hrun hP hCL2 sl_final (by decide) (by decide) (i := 7) rfl rfl
      (by decide +kernel) (ins := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 19#5) 0xf8#12 false) (by rfl) ?_
    rw [ex_add_imm 0#5 19#5 (by decide) (by decide), pc4]
    refine stepI hrun hP hCL2 sl_final (by decide) (by decide) (i := 8) rfl rfl
      (by decide +kernel) (ins := .moveWide .W64 .MOVZ (.gpr 2#5) 0x10#16 0) (by rfl) ?_
    rw [ex_movz64 2#5 (by decide), pc4]
    have hrel : T.relocAt? 0x10308 = some { off := 0x10308, kind := .call26, sym := "CRYPTO_gcm128_tag" } := by
      decide +kernel
    refine Reach.mk hrun (fetch_bl hP hCL2 hrel rfl (by decide +kernel)
      (wordAt_of_slice sl_final 9 (by decide))) ?_
    have htgt : T.target pl { off := 0x10308, kind := .call26, sym := "CRYPTO_gcm128_tag" } =
        pl.base + BitVec.ofNat 64 0xf8a4 := target_symbol rfl rfl (by decide +kernel)
    rw [ex_bl, htgt, add_sub_self', pc4]
    have hs4224 : sp - 32#64 - BitVec.ofNat 64 4224 = sp - BitVec.ofNat 64 4256 := by bv_omega
    refine call_internal (cpu := cpu) (cfg, r 0#5 + 704#64, key, iv, A, ct, t) htag.2 hE (off := 0xf8a4)
      (by unfold opensslDebianAesGcmAllText; decide +kernel) (fun _ _ _ => rfl)
      (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) rfl
      (((sp - 32#64) ↦₆₄ r 29#5) ∗ ((sp - 24#64) ↦₆₄ r 30#5) ∗ ((sp - 16#64) ↦₆₄ r 19#5) ∗
        ((sp - 8#64) ↦₆₄ o3) ∗ ((r 0#5 + 696#64) ↦ₛ tl) ∗ (r 0#5 ↦ₛ pm) ∗ R)
      hrun hal' hCL2 (fun sf h => steps_cl' h hCL2) ?_ ?_
    · dsimp only [gcmTagSpec]
      simp only [mkS_readGpr, upd_apply, BitVec.reduceEq, if_true, if_false,
        show BitVec.zeroExtend 64 (248#12) = 248#64 from rfl,
        show BitVec.zeroExtend 64 (16#16) = 16#64 from rfl]
      refine within_pre ?_ ?_
      · refine Bnd_sep (Bnd_sep (Bnd_pure _) (Bnd_sep ?_ (Bnd_sep (Bnd_bytes' _ _ rT)
          (Bnd_stack _ _ fun _ => ?_)))) hro
        · unfold gcmCtx
          refine Bnd_exists fun cb' => Bnd_pure_sep fun hp => Bnd_bytes' _ _ fun _ => ?_
          rw [hp.1]; unfold UserSpace.Range at rEng ⊢; omega
        · rw [mkS_sp, hs4224]; unfold UserSpace.Range at rS ⊢; omega
      · rw [region_frame _ 4224 rfl (by omega) (by omega), mkS_sp]
        rw [sepConj_assoc, sepConj_assoc, sat_pure_sep]
        refine ⟨⟨hcfg, by rw [hcond]; rfl⟩, ?_⟩
        rw [sepConj_assoc]
        refine gcmCtx_intro lcb hRep ?_
        exact Satisfies.of_eq hw3 (by ac_rfl)
    intro sf hRet hpost
    dsimp only [gcmTagSpec] at hpost
    simp only [mkS_readGpr, upd_apply, BitVec.reduceEq, if_true, if_false,
      show BitVec.zeroExtend 64 (248#12) = 248#64 from rfl] at hpost
    rw [region_frame _ 4224 rfl (by omega) (by omega), mkS_sp, sepConj_assoc] at hpost
    obtain ⟨cb', lcb', hrep', hpost⟩ := gcmCtx_elim hpost
    have hCL3 := hRet.code
    have hsrun : sf.status = .Running := hRet.running
    rw [← mkS_self sf, hRet.pc, hRet.sp]
    simp only [upd_apply, if_true]
    generalize hm6 : sf.mem = m3 at hpost hCL3 ⊢
    generalize hr2 : sf.regs.regs = r2
    have kept : ∀ k : BitVec 5, 20 ≤ k.toNat → k.toNat < 29 → r2 k = r k := by
      intro k h1 h2
      have ne : ∀ j : BitVec 5, j.toNat < 20 ∨ 29 ≤ j.toNat → k ≠ j := fun j hj e => by
        subst e; omega
      rw [← hr2, hRet.kept k (by omega) (by omega)]
      simp only [upd_apply, if_neg (ne 30#5 (by decide)), if_neg (ne 29#5 (by decide)),
        if_neg (ne 19#5 (by decide)), if_neg (ne 2#5 (by decide)), if_neg (ne 0#5 (by decide))]
    have k19 : r2 19#5 = r 0#5 := by
      rw [← hr2, hRet.kept 19#5 (by decide) (by decide)]
      simp only [upd_apply, BitVec.reduceEq, if_true, if_false]
    refine stepI hsrun hP hCL3 sl_final (by decide) (by decide) (i := 10) rfl rfl
      (by decide +kernel) (ins := .moveWide .W64 .MOVZ (.gpr 1#5) 0x10#16 0) (by rfl) ?_
    rw [ex_movz64 1#5 (by decide), pc4]
    refine stepI hsrun hP hCL3 sl_final (by decide) (by decide) (i := 11) rfl rfl
      (by decide +kernel) (ins := .moveWide .W32 .MOVZ (.gpr 0#5) 1#16 0) (by rfl) ?_
    rw [ex_movz32' 0#5 (by decide), pc4]
    have hpm3 : m3 ⊨ (r 0#5 ↦ₛ pm) ∗ (((r 0#5 + 248#64) ↦ₛ cb') ∗
        (r 1#5 ↦ₛ (tagBlock key iv A (ct.getD [])).take t.length) ∗
        stackFrameAt (sp - 32#64) 4224 ∗ roData pl ∗
        ((sp - 32#64) ↦₆₄ r 29#5) ∗ ((sp - 24#64) ↦₆₄ r 30#5) ∗ ((sp - 16#64) ↦₆₄ r 19#5) ∗
        ((sp - 8#64) ↦₆₄ o3) ∗ ((r 0#5 + 696#64) ↦ₛ tl) ∗ R) := Satisfies.of_eq hpost (by ac_rfl)
    have hs := sat_write64' hpm3 24 (by omega) 16#64
    refine stepCI hsrun hP hCL3 sl_final (by decide) (by decide) (i := 12) rfl rfl
      (by decide +kernel) (ins := .str .X64 (.gpr 1#5) (.Offset (.gpr 19#5) 0x18#64)) (by rfl) ?_
    rw [ex_str64_gpr 1#5 19#5 (by decide) (by decide) _
      (by simp only [upd_apply, BitVec.reduceEq, if_false, k19]; exact hs.1), pc4]
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false, k19,
      show BitVec.zeroExtend 64 (16#16) = 16#64 from rfl,
      show (0x18#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl]
    intro hCL4
    rw [mkS_mem] at hCL4
    have hq := hs.2
    generalize m3.write64 (r 0#5 + BitVec.ofNat 64 24) 16#64 = m4 at hq hCL4 ⊢
    have e16 : splice pm 24 (unpack64 16#64) = setTaglen16 pm := by
      unfold splice setTaglen16
      rw [unpack64_eq_leBytes, leBytes_length]
    rw [e16] at hq
    have g0 := sat64_read (show m4 ⊨ ((sp - 32#64) ↦₆₄ r 29#5) ∗ ((r 0#5 ↦ₛ setTaglen16 pm) ∗ ((r 0#5 + 248#64) ↦ₛ cb') ∗
        (r 1#5 ↦ₛ (tagBlock key iv A (ct.getD [])).take t.length) ∗
        stackFrameAt (sp - 32#64) 4224 ∗ roData pl ∗
        ((sp - 24#64) ↦₆₄ r 30#5) ∗ ((sp - 16#64) ↦₆₄ r 19#5) ∗
        ((sp - 8#64) ↦₆₄ o3) ∗ ((r 0#5 + 696#64) ↦ₛ tl) ∗ R) from Satisfies.of_eq hq (by ac_rfl))
    have g1 := sat64_read (show m4 ⊨ ((sp - 24#64) ↦₆₄ r 30#5) ∗ ((r 0#5 ↦ₛ setTaglen16 pm) ∗ ((r 0#5 + 248#64) ↦ₛ cb') ∗
        (r 1#5 ↦ₛ (tagBlock key iv A (ct.getD [])).take t.length) ∗
        stackFrameAt (sp - 32#64) 4224 ∗ roData pl ∗
        ((sp - 32#64) ↦₆₄ r 29#5) ∗ ((sp - 16#64) ↦₆₄ r 19#5) ∗
        ((sp - 8#64) ↦₆₄ o3) ∗ ((r 0#5 + 696#64) ↦ₛ tl) ∗ R) from Satisfies.of_eq hq (by ac_rfl))
    have g2 := sat64_read (show m4 ⊨ ((sp - 16#64) ↦₆₄ r 19#5) ∗ ((r 0#5 ↦ₛ setTaglen16 pm) ∗ ((r 0#5 + 248#64) ↦ₛ cb') ∗
        (r 1#5 ↦ₛ (tagBlock key iv A (ct.getD [])).take t.length) ∗
        stackFrameAt (sp - 32#64) 4224 ∗ roData pl ∗
        ((sp - 32#64) ↦₆₄ r 29#5) ∗ ((sp - 24#64) ↦₆₄ r 30#5) ∗
        ((sp - 8#64) ↦₆₄ o3) ∗ ((r 0#5 + 696#64) ↦ₛ tl) ∗ R) from Satisfies.of_eq hq (by ac_rfl))
    refine stepI hsrun hP hCL4 sl_final (by decide) (by decide) (i := 13) rfl rfl
      (by decide +kernel) (ins := .ldr .W64 .X64 false (.gpr 19#5) (.Offset .sp 0x10#64)) (by rfl) ?_
    rw [ex_ldr64_sp 19#5 (by decide) _ hal' (by rw [a16]; exact g2.2.1), pc4, a16, g2.1]
    refine stepI hsrun hP hCL4 sl_final (by decide) (by decide) (i := 14) rfl rfl
      (by decide +kernel) (ins := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 0x20#64)) (by rfl) ?_
    rw [ex_ldp64_post_sp 29#5 30#5 (by decide) (by decide) _ hal' g0.2.1 (by rw [a8]; exact g1.2.1),
      pc4, a8, g0.1, g1.1, show sp - 32#64 + 32#64 = sp by bv_omega]
    refine stepI hsrun hP hCL4 sl_final (by decide) (by decide) (i := 15) rfl rfl
      (by decide +kernel) (ins := .hint 0x1d#7) (by rfl) ?_
    rw [ex_hint, pc4]
    refine stepI hsrun hP hCL4 sl_final (by decide) (by decide) (i := 16) rfl rfl
      (by decide +kernel) (ins := .moveWide .W64 .MOVZ (.gpr 1#5) 0#16 0) (by rfl) ?_
    rw [ex_movz64 1#5 (by decide), pc4]
    refine stepI hsrun hP hCL4 sl_final (by decide) (by decide) (i := 17) rfl rfl
      (by decide +kernel) (ins := .moveWide .W64 .MOVZ (.gpr 2#5) 0#16 0) (by rfl) ?_
    rw [ex_movz64 2#5 (by decide), pc4]
    refine stepI hsrun hP hCL4 sl_final (by decide) (by decide) (i := 18) rfl rfl
      (by decide +kernel) (ins := .moveWide .W64 .MOVZ (.gpr 16#5) 0#16 0) (by rfl) ?_
    rw [ex_movz64 16#5 (by decide), pc4]
    refine stepI hsrun hP hCL4 sl_final (by decide) (by decide) (i := 19) rfl rfl
      (by decide +kernel) (ins := .moveWide .W64 .MOVZ (.gpr 17#5) 0#16 0) (by rfl) ?_
    rw [ex_movz64 17#5 (by decide), pc4]
    refine stepI hsrun hP hCL4 sl_final (by decide) (by decide) (i := 20) rfl rfl
      (by decide +kernel) (ins := .ret (.gpr 30#5)) (by rfl) ?_
    rw [ex_ret]
    refine Reach.done (done_of_mkS hsrun ?_ rfl ?_ ?_ ?_)
    · simp only [upd_apply, BitVec.reduceEq, if_true, if_false]
      rfl
    · intro k h1 h2
      have ne : ∀ j : BitVec 5, j.toNat < 19 → k ≠ j := fun j hj e => by subst e; omega
      have n30 : k ≠ 30#5 := fun e => by subst e; simp at h2
      show _ = r k
      by_cases c29 : k = 29#5
      · subst c29; simp only [upd_apply, BitVec.reduceEq, if_true, if_false]
      by_cases c19 : k = 19#5
      · subst c19; simp only [upd_apply, BitVec.reduceEq, if_true, if_false]
      have h20 : 20 ≤ k.toNat := by
        have : k.toNat ≠ 19 := fun e => c19 (BitVec.eq_of_toNat_eq e)
        omega
      have h29 : k.toNat < 29 := by
        have : k.toNat ≠ 29 := fun e => c29 (BitVec.eq_of_toNat_eq e)
        omega
      simp only [upd_apply, if_neg (ne 17#5 (by decide)), if_neg (ne 16#5 (by decide)),
        if_neg (ne 2#5 (by decide)), if_neg (ne 1#5 (by decide)), if_neg (ne 0#5 (by decide)),
        if_neg n30, if_neg c29, if_neg c19]
      exact kept k h20 h29
    · intro k h1 h2
      rw [hRet.vkept k h1 h2]; rfl
    · dsimp only [provFinalSpec]
      rw [region_frame _ 4256 rfl (by omega) (by omega), henc]
      simp only [mkS_sp, mkS_readGpr, BitVec.reduceEq, if_false, if_true]
      rw [sepConj_assoc, sepConj_assoc, sepConj_assoc, sepConj_assoc, sat_pure_sep]
      refine ⟨by simp [mkS, State.readReg32, State.readReg64, RegFile.read, upd], ?_⟩
      have htl : (tagBlock key iv A (ct.getD [])).take t.length =
          (tagBlock key iv A (ct.getD [])).take 16 := by rw [hcond]
      rw [htl] at hq
      have hfin' : m4 ⊨ provEng (provRepOf Rep) cpu pl (r 0#5) (GcmAbs.keyed key) ∗
          (stackFrameAt sp 4256 ∗ (r 0#5 ↦ₛ setTaglen16 pm) ∗
          (r 1#5 ↦ₛ (tagBlock key iv A (ct.getD [])).take 16) ∗
          roData pl ∗ R) := by
        refine eng_close2 (Rep := Rep) hcfg lcb' ltl hrep' hK hC ?_
        rw [frame_split sp 32 4224 4256 rfl rfl (by omega) rfl (by omega), frame32,
          show BitVec.ofNat 64 32 = 32#64 from rfl]
        have : m4 ⊨ (∃∗ v0 : BitVec 64, ∃∗ v1 : BitVec 64, ∃∗ v2 : BitVec 64, ∃∗ v3 : BitVec 64,
            ((sp - 32#64) ↦₆₄ v0) ∗ ((sp - 24#64) ↦₆₄ v1) ∗ ((sp - 16#64) ↦₆₄ v2) ∗
              ((sp - 8#64) ↦₆₄ v3)) ∗
            (((r 0#5 + 248#64) ↦ₛ cb') ∗ ((r 0#5 + 696#64) ↦ₛ tl) ∗ stackFrameAt (sp - 32#64) 4224 ∗
              (r 0#5 ↦ₛ setTaglen16 pm) ∗ (r 1#5 ↦ₛ (tagBlock key iv A (ct.getD [])).take 16) ∗
              roData pl ∗ R) := by
          simp only [sepExists_sepConj, sat_sepExists]
          exact ⟨r 29#5, r 30#5, r 19#5, o3, Satisfies.of_eq hq (by ac_rfl)⟩
        exact Satisfies.of_eq this (by ac_rfl)
      exact Satisfies.of_eq hfin' (by ac_rfl)
  case false =>
    rw [if_pos rfl, show pl.base + BitVec.ofNat 64 (0x102fc : Nat) + 0x3c#64 =
      pl.base + BitVec.ofNat 64 0x10338 by rw [BitVec.add_assoc]; rfl]
    rw [henc, if_neg (by decide)] at hcond
    have hpmD : m2 ⊨ (r 0#5 ↦ₛ pm) ∗ (((sp - 16#64) ↦₆₄ r 19#5) ∗ ((sp - 32#64) ↦₆₄ r 29#5) ∗
        ((sp - 24#64) ↦₆₄ r 30#5) ∗ ((sp - 8#64) ↦₆₄ o3) ∗ stackFrameAt (sp - 32#64) 4224 ∗
        ((r 0#5 + 248#64) ↦ₛ cb) ∗ ((r 0#5 + 696#64) ↦ₛ tl) ∗ (r 1#5 ↦ₛ t) ∗ roData pl ∗ R) :=
      Satisfies.of_eq hw3 (by ac_rfl)
    have hR2 := readable_of_rw hpmD
    have c24 : m2.canRead (r 0#5 + 0x18#64) 8 = true := by
      have := canRead_slice hR2 24 8 (by omega)
      simpa using this
    have v24 : (m2.read64 (r 0#5 + 0x18#64)).toNat = t.length := by
      have := load64_at hR2 24 (by omega)
      rw [show (0x18#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, this]
      exact hcond.1.symm
    refine stepI hrun hP hCL2 sl_final (by decide) (by decide) (i := 21) rfl rfl
      (by decide +kernel) (ins := .ldr .W64 .X64 false (.gpr 2#5) (.Offset (.gpr 19#5) 0x18#64)) (by rfl) ?_
    rw [ex_ldr64_gpr 2#5 19#5 (by decide) (by decide) _
      (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false]; exact c24), pc4]
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false]
    generalize hw2v : m2.read64 (r 0#5 + 0x18#64) = tag2 at v24 ⊢
    refine stepI hrun hP hCL2 sl_final (by decide) (by decide) (i := 22) rfl rfl
      (by decide +kernel) (ins := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 19#5) 0xf8#12 false) (by rfl) ?_
    rw [ex_add_imm 0#5 19#5 (by decide) (by decide), pc4]
    have hrel : T.relocAt? 0x10340 = some { off := 0x10340, kind := .call26, sym := "CRYPTO_gcm128_finish" } := by
      decide +kernel
    refine Reach.mk hrun (fetch_bl hP hCL2 hrel rfl (by decide +kernel)
      (wordAt_of_slice sl_final 23 (by decide))) ?_
    have htgt : T.target pl { off := 0x10340, kind := .call26, sym := "CRYPTO_gcm128_finish" } =
        pl.base + BitVec.ofNat 64 0xf72c := target_symbol rfl rfl (by decide +kernel)
    rw [ex_bl, htgt, add_sub_self', pc4]
    rw [frame_split (sp - 32#64) 4176 48 4224 rfl rfl (by omega) rfl (by omega)] at hw3
    refine call_internal (cpu := cpu) (cfg, r 0#5 + 704#64, key, iv, A, ct, false, t) hfin.2 hE
      (off := 0xf72c) (by unfold opensslDebianAesGcmAllText; decide +kernel) (fun _ _ _ => rfl)
      (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) rfl
      (((sp - 32#64) ↦₆₄ r 29#5) ∗ ((sp - 24#64) ↦₆₄ r 30#5) ∗ ((sp - 16#64) ↦₆₄ r 19#5) ∗
        ((sp - 8#64) ↦₆₄ o3) ∗ ((r 0#5 + 696#64) ↦ₛ tl) ∗ (r 0#5 ↦ₛ pm) ∗
        stackFrameAt (sp - 32#64 - BitVec.ofNat 64 4176) 48 ∗ R)
      hrun hal' hCL2 (fun sf h => steps_cl' h hCL2) ?_ ?_
    · dsimp only [gcmFinishSpec]
      simp only [mkS_readGpr, upd_apply, BitVec.reduceEq, if_true, if_false,
        show BitVec.zeroExtend 64 (248#12) = 248#64 from rfl]
      refine within_pre ?_ ?_
      · refine Bnd_sep (Bnd_sep (Bnd_pure _) (Bnd_sep ?_ (Bnd_sep (Bnd_bytesIn' _ _ _ rT)
          (Bnd_stack _ _ fun _ => ?_)))) hro
        · unfold gcmCtx
          refine Bnd_exists fun cb' => Bnd_pure_sep fun hp => Bnd_bytes' _ _ fun _ => ?_
          rw [hp.1]; unfold UserSpace.Range at rEng ⊢; omega
        · rw [mkS_sp]; unfold UserSpace.Range at rS ⊢; bv_omega
      · rw [region_frame _ 4176 rfl (by omega) (by omega), mkS_sp]
        rw [sepConj_assoc, sepConj_assoc, sat_pure_sep]
        refine ⟨⟨hcfg, v24, by omega, htz⟩, ?_⟩
        rw [sepConj_assoc]
        refine gcmCtx_intro lcb hRep ?_
        simp only [bytesIn_false]
        exact Satisfies.of_eq hw3 (by ac_rfl)
    intro sf hRet hpost
    dsimp only [gcmFinishSpec] at hpost
    simp only [mkS_readGpr, upd_apply, BitVec.reduceEq, if_true, if_false, bytesIn_false,
      show BitVec.zeroExtend 64 (248#12) = 248#64 from rfl] at hpost
    rw [region_frame _ 4176 rfl (by omega) (by omega), mkS_sp] at hpost
    rw [sepConj_assoc, sepConj_assoc, sat_pure_sep] at hpost
    obtain ⟨hret, hpost⟩ := hpost
    rw [sepConj_assoc] at hpost
    obtain ⟨cb', lcb', hrep', hpost⟩ := gcmCtx_elim hpost
    have hCL3 := hRet.code
    have hsrun : sf.status = .Running := hRet.running
    have hret' : (sf.regs.regs 0#5).truncate 32 = 0#32 ↔
        t = (tagBlock key iv A (ct.getD [])).take t.length := hret
    rw [← mkS_self sf, hRet.pc, hRet.sp]
    simp only [upd_apply, if_true]
    generalize hm6 : sf.mem = m3 at hpost hCL3 ⊢
    generalize hr2 : sf.regs.regs = r2 at hret' ⊢
    have kept : ∀ k : BitVec 5, 20 ≤ k.toNat → k.toNat < 29 → r2 k = r k := by
      intro k h1 h2
      have ne : ∀ j : BitVec 5, j.toNat < 20 ∨ 29 ≤ j.toNat → k ≠ j := fun j hj e => by
        subst e; omega
      rw [← hr2, hRet.kept k (by omega) (by omega)]
      simp only [upd_apply, if_neg (ne 30#5 (by decide)), if_neg (ne 29#5 (by decide)),
        if_neg (ne 19#5 (by decide)), if_neg (ne 2#5 (by decide)), if_neg (ne 0#5 (by decide))]
    have g0 := sat64_read (show m3 ⊨ ((sp - 32#64) ↦₆₄ r 29#5) ∗ (((r 0#5 + 248#64) ↦ₛ cb') ∗
        (r 1#5 ↦ₛ t) ∗ stackFrameAt (sp - 32#64) 4176 ∗ roData pl ∗
        ((sp - 24#64) ↦₆₄ r 30#5) ∗ ((sp - 16#64) ↦₆₄ r 19#5) ∗
        ((sp - 8#64) ↦₆₄ o3) ∗ ((r 0#5 + 696#64) ↦ₛ tl) ∗ (r 0#5 ↦ₛ pm) ∗
        stackFrameAt (sp - 32#64 - BitVec.ofNat 64 4176) 48 ∗ R) from Satisfies.of_eq hpost (by ac_rfl))
    have g1 := sat64_read (show m3 ⊨ ((sp - 24#64) ↦₆₄ r 30#5) ∗ (((r 0#5 + 248#64) ↦ₛ cb') ∗
        (r 1#5 ↦ₛ t) ∗ stackFrameAt (sp - 32#64) 4176 ∗ roData pl ∗
        ((sp - 32#64) ↦₆₄ r 29#5) ∗ ((sp - 16#64) ↦₆₄ r 19#5) ∗
        ((sp - 8#64) ↦₆₄ o3) ∗ ((r 0#5 + 696#64) ↦ₛ tl) ∗ (r 0#5 ↦ₛ pm) ∗
        stackFrameAt (sp - 32#64 - BitVec.ofNat 64 4176) 48 ∗ R) from Satisfies.of_eq hpost (by ac_rfl))
    have g2 := sat64_read (show m3 ⊨ ((sp - 16#64) ↦₆₄ r 19#5) ∗ (((r 0#5 + 248#64) ↦ₛ cb') ∗
        (r 1#5 ↦ₛ t) ∗ stackFrameAt (sp - 32#64) 4176 ∗ roData pl ∗
        ((sp - 32#64) ↦₆₄ r 29#5) ∗ ((sp - 24#64) ↦₆₄ r 30#5) ∗
        ((sp - 8#64) ↦₆₄ o3) ∗ ((r 0#5 + 696#64) ↦ₛ tl) ∗ (r 0#5 ↦ₛ pm) ∗
        stackFrameAt (sp - 32#64 - BitVec.ofNat 64 4176) 48 ∗ R) from Satisfies.of_eq hpost (by ac_rfl))
    refine stepI hsrun hP hCL3 sl_final (by decide) (by decide) (i := 24) rfl rfl
      (by decide +kernel) (ins := .addSubImm .W32 .SUBS .xzr (.gpr 0#5) 0#12 false) (by rfl) ?_
    rw [ex_cmp32_imm0 0#5 (by decide), pc4]
    refine stepI hsrun hP hCL3 sl_final (by decide) (by decide) (i := 25) rfl rfl
      (by decide +kernel) (ins := .ldr .W64 .X64 false (.gpr 19#5) (.Offset .sp 0x10#64)) (by rfl) ?_
    rw [ex_ldr64_sp 19#5 (by decide) _ hal' (by rw [a16]; exact g2.2.1), pc4, a16, g2.1]
    refine stepI hsrun hP hCL3 sl_final (by decide) (by decide) (i := 26) rfl rfl
      (by decide +kernel) (ins := .condSelect .W32 .CSINC (.gpr 0#5) .xzr .xzr .NE) (by rfl) ?_
    rw [ex_csinc32 0#5 (by decide), pc4]
    refine stepI hsrun hP hCL3 sl_final (by decide) (by decide) (i := 27) rfl rfl
      (by decide +kernel) (ins := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 0x20#64)) (by rfl) ?_
    rw [ex_ldp64_post_sp 29#5 30#5 (by decide) (by decide) _ hal' g0.2.1 (by rw [a8]; exact g1.2.1),
      pc4, a8, g0.1, g1.1, show sp - 32#64 + 32#64 = sp by bv_omega]
    refine stepI hsrun hP hCL3 sl_final (by decide) (by decide) (i := 28) rfl rfl
      (by decide +kernel) (ins := .hint 0x1d#7) (by rfl) ?_
    rw [ex_hint, pc4]
    refine stepI hsrun hP hCL3 sl_final (by decide) (by decide) (i := 29) rfl rfl
      (by decide +kernel) (ins := .moveWide .W64 .MOVZ (.gpr 1#5) 0#16 0) (by rfl) ?_
    rw [ex_movz64 1#5 (by decide), pc4]
    refine stepI hsrun hP hCL3 sl_final (by decide) (by decide) (i := 30) rfl rfl
      (by decide +kernel) (ins := .moveWide .W64 .MOVZ (.gpr 2#5) 0#16 0) (by rfl) ?_
    rw [ex_movz64 2#5 (by decide), pc4]
    refine stepI hsrun hP hCL3 sl_final (by decide) (by decide) (i := 31) rfl rfl
      (by decide +kernel) (ins := .moveWide .W64 .MOVZ (.gpr 16#5) 0#16 0) (by rfl) ?_
    rw [ex_movz64 16#5 (by decide), pc4]
    refine stepI hsrun hP hCL3 sl_final (by decide) (by decide) (i := 32) rfl rfl
      (by decide +kernel) (ins := .moveWide .W64 .MOVZ (.gpr 17#5) 0#16 0) (by rfl) ?_
    rw [ex_movz64 17#5 (by decide), pc4]
    refine stepI hsrun hP hCL3 sl_final (by decide) (by decide) (i := 33) rfl rfl
      (by decide +kernel) (ins := .ret (.gpr 30#5)) (by rfl) ?_
    rw [ex_ret]
    refine Reach.done (done_of_mkS hsrun ?_ rfl ?_ ?_ ?_)
    · simp only [upd_apply, BitVec.reduceEq, if_true, if_false]
      rfl
    · intro k h1 h2
      have ne : ∀ j : BitVec 5, j.toNat < 19 → k ≠ j := fun j hj e => by subst e; omega
      have n30 : k ≠ 30#5 := fun e => by subst e; simp at h2
      show _ = r k
      by_cases c29 : k = 29#5
      · subst c29; simp only [upd_apply, BitVec.reduceEq, if_true, if_false]
      by_cases c19 : k = 19#5
      · subst c19; simp only [upd_apply, BitVec.reduceEq, if_true, if_false]
      have h20 : 20 ≤ k.toNat := by
        have : k.toNat ≠ 19 := fun e => c19 (BitVec.eq_of_toNat_eq e)
        omega
      have h29 : k.toNat < 29 := by
        have : k.toNat ≠ 29 := fun e => c29 (BitVec.eq_of_toNat_eq e)
        omega
      simp only [upd_apply, if_neg (ne 17#5 (by decide)), if_neg (ne 16#5 (by decide)),
        if_neg (ne 2#5 (by decide)), if_neg (ne 1#5 (by decide)), if_neg (ne 0#5 (by decide)),
        if_neg n30, if_neg c29, if_neg c19]
      exact kept k h20 h29
    · intro k h1 h2
      rw [hRet.vkept k h1 h2]; rfl
    · dsimp only [provFinalSpec]
      rw [region_frame _ 4256 rfl (by omega) (by omega), henc]
      simp only [mkS_sp, mkS_readGpr, BitVec.reduceEq, if_false, if_true, Bool.false_eq_true]
      rw [sepConj_assoc, sepConj_assoc, sepConj_assoc, sepConj_assoc, sat_pure_sep]
      refine ⟨?_, ?_⟩
      · have hz : (AddWithCarry32 ((r2 0#5).truncate 32) (~~~(0#32)) true).2.z =
            decide (t = (tagBlock key iv A (ct.getD [])).take t.length) := by
          rw [cmp32_z]; exact decide_eq_decide.mpr hret'
        rw [show (~~~(0#32)) = 4294967295#32 from rfl] at hz
        by_cases h : t = (tagBlock key iv A (ct.getD [])).take t.length
        · rw [decide_eq_true h] at hz
          rw [if_pos h]
          simp [mkS, State.readReg32, State.readReg64, RegFile.read, upd, ConditionHolds, hz]
        · rw [decide_eq_false h] at hz
          rw [if_neg h]
          simp [mkS, State.readReg32, State.readReg64, RegFile.read, upd, ConditionHolds, hz]
      have hfin' : m3 ⊨ provEng (provRepOf Rep) cpu pl (r 0#5) (GcmAbs.keyed key) ∗
          (stackFrameAt sp 4256 ∗ (r 0#5 ↦ₛ pm) ∗ (r 1#5 ↦ₛ t) ∗
          roData pl ∗ R) := by
        refine eng_close2 (Rep := Rep) hcfg lcb' ltl hrep' hK hC ?_
        rw [frame_split sp 32 4224 4256 rfl rfl (by omega) rfl (by omega), frame32,
          show BitVec.ofNat 64 32 = 32#64 from rfl,
          frame_split (sp - 32#64) 4176 48 4224 rfl rfl (by omega) rfl (by omega)]
        have : m3 ⊨ (∃∗ v0 : BitVec 64, ∃∗ v1 : BitVec 64, ∃∗ v2 : BitVec 64, ∃∗ v3 : BitVec 64,
            ((sp - 32#64) ↦₆₄ v0) ∗ ((sp - 24#64) ↦₆₄ v1) ∗ ((sp - 16#64) ↦₆₄ v2) ∗
              ((sp - 8#64) ↦₆₄ v3)) ∗
            (((r 0#5 + 248#64) ↦ₛ cb') ∗ ((r 0#5 + 696#64) ↦ₛ tl) ∗ stackFrameAt (sp - 32#64 - BitVec.ofNat 64 4176) 48 ∗
              stackFrameAt (sp - 32#64) 4176 ∗ (r 0#5 ↦ₛ pm) ∗ (r 1#5 ↦ₛ t) ∗
              roData pl ∗ R) := by
          simp only [sepExists_sepConj, sat_sepExists]
          exact ⟨r 29#5, r 30#5, r 19#5, o3, Satisfies.of_eq hpost (by ac_rfl)⟩
        exact Satisfies.of_eq this (by ac_rfl)
      exact Satisfies.of_eq hfin' (by ac_rfl)

end AesGcmAllGoalW

end
end

section
open AesGcmDebianAll

theorem solution (Rep : GcmRep)
    (hfin : publicOk "CRYPTO_gcm128_finish" (gcmFinishSpec 4176 Rep))
    (htag : publicOk "CRYPTO_gcm128_tag" (gcmTagSpec 4224 Rep)) :
    publicOk "ossl_gcm_cipher_final" (provFinalSpec 4256 (provRepOf Rep)) := by
  apply AesGcmAllGoalW.publicOk_ossl_gcm_cipher_final_of_gcm128_finish_tag_dev <;> assumption

end
