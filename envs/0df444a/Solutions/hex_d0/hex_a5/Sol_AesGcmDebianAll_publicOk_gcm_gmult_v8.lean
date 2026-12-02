-- Prove2me | solution 1 for AesGcmDebianAll.publicOk_gcm_gmult_v8
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T01:09:33.973154+00:00
-- url     : https://prove2.me/submissions/ac4d3db5-77e1-40f0-9c40-f8daaf906752

import Definitions.hex_43.hex_6e.Def_AesGcmDebianAll_Cpu
import Definitions.hex_6f.hex_9e.Def_AesGcmDebianAll_Math
import Definitions.hex_20.hex_68.Def_AesGcmDebianAll_PlacedObj
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Mathlib.Tactic.IntervalCases
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Mathlib.Data.List.Induction
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ComputeDegree
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Theorems.hex_b7.hex_93.Thm_AesGcmDebian_montReduce_clmul_twist_eq_mul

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

/-! ## Byte-slice heaps carry no ghost state and nothing outside the slice -/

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

/-- Code loaded before stays loaded after any run. -/
theorem codeLoaded_steps {p : Program} {s s' : State} (h : Steps p s s') (hL : p.CodeLoaded s.mem) :
    p.CodeLoaded s'.mem := Arm64Facts.steps_codeLoaded_v2 h hL

theorem pc_add (b : BitVec 64) (k j : Nat) :
    b + BitVec.ofNat 64 k + BitVec.ofNat 64 j = b + BitVec.ofNat 64 (k + j) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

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

theorem prog_svc (pl : Placement) (ex : String → Option (State → State)) :
    (P pl ex).svc = Syscall.standard := by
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

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

end exec

/-! ## Flags of `cmp` -/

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
    {F : SepProp} (hs : m ⊨ AesGcmDebian.bytesIn ro a bs ∗ F) : Readable m a bs := by
  cases ro
  · exact readable_of_rw hs
  · exact readable_of_ro hs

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
/-! # The three input/output modes of the contracts (`ioPre`, `ioPost`) -/

set_option autoImplicit false

namespace AesGcmAllFw

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmDebian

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

/-- `REV64 Vd.16B`. -/
def rev64 (v : BitVec 128) : BitVec 128 := revD (v.extractLsb' 64 64) ++ revD (v.truncate 64)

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
/-! # Abstract states with `RegFile` / `VRegFile` (the pilot's style), over the framework

`mkS s0 pc m ps rf vf` is the entry state `s0` with `pc`, memory, flags, general and vector
registers replaced; `Reach cpu pl ex Q s`: from `s` the placed program reaches a state satisfying `Q`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmPort

variable {cpu : Arm64.V2.Cpu}

open Arm64 Arm64.Obj AesGcmDebian
open AesGcmAllFw (P)

/-- `REV64 Vd.16B` (the framework's; this local name avoids `Arm64.rev64`). -/
abbrev rev64 : BitVec 128 → BitVec 128 := AesGcmAllFw.rev64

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

theorem mkS_self : mkS s0 s0.pc s0.mem s0.pstate s0.regs s0.vregs = s0 := rfl

end

def Reach (cpu : Arm64.V2.Cpu) (pl : Placement) (ex : String → Option (State → State)) (Q : State → Prop)
    (s : State) : Prop :=
  ∃ sf, V2.Steps V2.isa cpu (P pl ex) s sf ∧ Q sf

theorem reach_done {pl : Placement} {ex : String → Option (State → State)} {Q : State → Prop} {s : State} (h : Q s) : Reach cpu pl ex Q s :=
  ⟨s, V2.Steps.refl _, h⟩

theorem reach_of_eq {pl : Placement} {ex : String → Option (State → State)} {Q : State → Prop} {s s' : State} (e : s' = s)
    (h : Reach cpu pl ex Q s') : Reach cpu pl ex Q s := e ▸ h

/-- One instruction: from `mkS …` at `pc`, if the fetched instruction maps the state to `s'`. The gate
(`AesGcmAllFw.Gate`) is discharged from the proof's `AesGcmAllFw.CpuHas` hypothesis. -/
theorem reach_exec {pl : Placement} {ex : String → Option (State → State)} {Q : State → Prop} {s0 : State} {pc : BitVec 64} {m : Memory}
    {ps : PState} {rf : RegFile} {vf : VRegFile} {inst : Instr} {s' : State}
    (hrun : s0.status = .Running) (hf : (P pl ex).fetchMem m pc = some inst)
    (he : execInstWithSvc (evalSvc Syscall.standard) inst (mkS s0 pc m ps rf vf) = s')
    (h : Reach cpu pl ex Q s') (hg : AesGcmAllFw.Gate cpu inst) :
    Reach cpu pl ex Q (mkS s0 pc m ps rf vf) := by
  obtain ⟨sf, h1, h2⟩ := h
  have hs := AesGcmAllFw.v2_step_of_gate (cpu := cpu) (p := P pl ex) (s := mkS s0 pc m ps rf vf) hrun hf hg
  rw [Program.evalInst] at hs
  rw [AesGcmAllFw.prog_svc, he] at hs
  exact ⟨sf, V2.Steps.step hs h1, h2⟩

theorem pc_add (b : BitVec 64) (x y : Nat) :
    b + BitVec.ofNat 64 x + BitVec.ofNat 64 y = b + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem nx {pl : Placement} {ex : String → Option (State → State)} {Q : State → Prop} {s0 : State} {m : Memory} {ps : PState}
    {rf : RegFile} {vf : VRegFile} (b : BitVec 64) (x y : Nat) (hxy : x + 4 = y := by decide)
    (h : Reach cpu pl ex Q (mkS s0 (b + BitVec.ofNat 64 y) m ps rf vf)) :
    Reach cpu pl ex Q (mkS s0 (b + BitVec.ofNat 64 x + 4#64) m ps rf vf) := by
  rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, pc_add, hxy]; exact h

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

theorem r_hint {i : BitVec 7} (hrun : s0.status = .Running)
    (hf : (P pl ex).fetchMem m pc = some (.hint i))
    (h : Reach cpu pl ex Q (mkS s0 (pc + 4#64) m ps rf vf)) (hg : AesGcmAllFw.Gate cpu (.hint i) := by
      first
        | exact AesGcmAllFw.Gate.of_has ‹AesGcmAllFw.CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact AesGcmAllFw.Gate.of_has (AesGcmAllFw.cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)) : Reach cpu pl ex Q (mkS s0 pc m ps rf vf) :=
  reach_exec (hg := hg) hrun hf rfl h

theorem r_eor {rd rn rm : BitVec 5} (hrun : s0.status = .Running)
    (hf : (P pl ex).fetchMem m pc = some (.simdThreeSame true true 0x0#2 rm 0x03#5 rn rd))
    (h : Reach cpu pl ex Q (mkS s0 (pc + 4#64) m ps rf (vf.write rd (vf.read rn ^^^ vf.read rm)))) (hg : AesGcmAllFw.Gate cpu (.simdThreeSame true true 0x0#2 rm 0x03#5 rn rd) := by
      first
        | exact AesGcmAllFw.Gate.of_has ‹AesGcmAllFw.CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact AesGcmAllFw.Gate.of_has (AesGcmAllFw.cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu pl ex Q (mkS s0 pc m ps rf vf) :=
  reach_exec (hg := hg) hrun hf rfl h

theorem r_pmull {rd rn rm : BitVec 5} (hrun : s0.status = .Running)
    (hf : (P pl ex).fetchMem m pc = some (.simdPmull false true rm rn rd))
    (h : Reach cpu pl ex Q (mkS s0 (pc + 4#64) m ps rf (vf.write rd (pm (lo (vf.read rn)) (lo (vf.read rm)))))) (hg : AesGcmAllFw.Gate cpu (.simdPmull false true rm rn rd) := by
      first
        | exact AesGcmAllFw.Gate.of_has ‹AesGcmAllFw.CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact AesGcmAllFw.Gate.of_has (AesGcmAllFw.cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu pl ex Q (mkS s0 pc m ps rf vf) :=
  reach_exec (hg := hg) hrun hf (by
    simp only [execInstWithSvc, evalPmull, trunc64_eq_lo, pm]; rfl) h

theorem r_pmull2 {rd rn rm : BitVec 5} (hrun : s0.status = .Running)
    (hf : (P pl ex).fetchMem m pc = some (.simdPmull true true rm rn rd))
    (h : Reach cpu pl ex Q (mkS s0 (pc + 4#64) m ps rf (vf.write rd (pm (hi (vf.read rn)) (hi (vf.read rm)))))) (hg : AesGcmAllFw.Gate cpu (.simdPmull true true rm rn rd) := by
      first
        | exact AesGcmAllFw.Gate.of_has ‹AesGcmAllFw.CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact AesGcmAllFw.Gate.of_has (AesGcmAllFw.cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu pl ex Q (mkS s0 pc m ps rf vf) :=
  reach_exec (hg := hg) hrun hf (by simp only [execInstWithSvc, evalPmull, pm, hi]; rfl) h

theorem r_ext8 {rd rn rm : BitVec 5} (hrun : s0.status = .Running)
    (hf : (P pl ex).fetchMem m pc = some (.simdExt true rm 0x8#4 rn rd))
    (h : Reach cpu pl ex Q (mkS s0 (pc + 4#64) m ps rf (vf.write rd (lo (vf.read rm) ++ hi (vf.read rn))))) (hg : AesGcmAllFw.Gate cpu (.simdExt true rm 0x8#4 rn rd) := by
      first
        | exact AesGcmAllFw.Gate.of_has ‹AesGcmAllFw.CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact AesGcmAllFw.Gate.of_has (AesGcmAllFw.cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu pl ex Q (mkS s0 pc m ps rf vf) :=
  reach_exec (hg := hg) hrun hf (by
    simp only [execInstWithSvc]
    rw [← ext8_eq]; rfl) h


theorem rd_gpr (n : BitVec 5) (hn : (n == 31#5) = false) :
    (mkS s0 pc m ps rf vf).readReg64 (.gpr n) = rf.read n := by
  simp [State.readReg64, hn]

theorem r_ld1 {sz : BitVec 2} {n rm vt : BitVec 5} (hrun : s0.status = .Running)
    (hf : (P pl ex).fetchMem m pc = some (.simdLdSt1Multi true true sz 1 (.gpr n) false rm vt))
    (hn : (n == 31#5) = false) (hc : m.canRead (rf.read n) 16 = true)
    (h : Reach cpu pl ex Q (mkS s0 (pc + 4#64) m ps rf (vf.write vt (m.read128 (rf.read n))))) (hg : AesGcmAllFw.Gate cpu (.simdLdSt1Multi true true sz 1 (.gpr n) false rm vt) := by
      first
        | exact AesGcmAllFw.Gate.of_has ‹AesGcmAllFw.CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact AesGcmAllFw.Gate.of_has (AesGcmAllFw.cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu pl ex Q (mkS s0 pc m ps rf vf) :=
  reach_exec (hg := hg) hrun hf (by
    simp only [execInstWithSvc, checkRegSPAligned, rd_gpr n hn, mkS_mem, SimdMemSize.ofQ, if_true,
      SimdMemSize.bytes, Nat.one_mul, hc, Bool.not_true, Bool.false_eq_true, if_false]
    rfl) h

theorem r_ld1x2 {sz : BitVec 2} {n rm vt : BitVec 5} (hrun : s0.status = .Running)
    (hf : (P pl ex).fetchMem m pc = some (.simdLdSt1Multi true true sz 2 (.gpr n) false rm vt))
    (hn : (n == 31#5) = false) (hc : m.canRead (rf.read n) 32 = true)
    (h : Reach cpu pl ex Q (mkS s0 (pc + 4#64) m ps rf ((vf.write vt (m.read128 (rf.read n))).write (vt + 1#5)
      (m.read128 (rf.read n + 16#64))))) (hg : AesGcmAllFw.Gate cpu (.simdLdSt1Multi true true sz 2 (.gpr n) false rm vt) := by
      first
        | exact AesGcmAllFw.Gate.of_has ‹AesGcmAllFw.CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact AesGcmAllFw.Gate.of_has (AesGcmAllFw.cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu pl ex Q (mkS s0 pc m ps rf vf) :=
  reach_exec (hg := hg) hrun hf (by
    simp only [execInstWithSvc, checkRegSPAligned, rd_gpr n hn, mkS_mem, SimdMemSize.ofQ, if_true,
      SimdMemSize.bytes, hc, Bool.not_true, Bool.false_eq_true, if_false, Nat.reduceMul]
    rfl) h

theorem r_st1 {sz : BitVec 2} {n rm vt : BitVec 5} (hrun : s0.status = .Running)
    (hf : (P pl ex).fetchMem m pc = some (.simdLdSt1Multi false true sz 1 (.gpr n) false rm vt))
    (hn : (n == 31#5) = false) (hc : m.canWrite (rf.read n) 16 = true)
    (hCL : (P pl ex).CodeLoaded m)
    (h : (P pl ex).CodeLoaded (m.write128 (rf.read n) (vf.read vt)) →
      Reach cpu pl ex Q (mkS s0 (pc + 4#64) (m.write128 (rf.read n) (vf.read vt)) ps rf vf)) (hg : AesGcmAllFw.Gate cpu (.simdLdSt1Multi false true sz 1 (.gpr n) false rm vt) := by
      first
        | exact AesGcmAllFw.Gate.of_has ‹AesGcmAllFw.CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact AesGcmAllFw.Gate.of_has (AesGcmAllFw.cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu pl ex Q (mkS s0 pc m ps rf vf) := by
  have e : execInstWithSvc (evalSvc Syscall.standard)
      (.simdLdSt1Multi false true sz 1 (.gpr n) false rm vt) (mkS s0 pc m ps rf vf) =
      mkS s0 (pc + 4#64) (m.write128 (rf.read n) (vf.read vt)) ps rf vf := by
    simp only [execInstWithSvc, checkRegSPAligned, rd_gpr n hn, mkS_mem, SimdMemSize.ofQ, if_true,
      SimdMemSize.bytes, Nat.one_mul, hc, Bool.not_true, Bool.false_eq_true, if_false]
    rfl
  refine reach_exec (hg := hg) hrun hf e (h ?_)
  have hs : Step (P pl ex) (mkS s0 pc m ps rf vf)
      ((P pl ex).evalInst (.simdLdSt1Multi false true sz 1 (.gpr n) false rm vt)
        (mkS s0 pc m ps rf vf)) := Step.exec (by simpa using hrun) hf
  rw [Program.evalInst, AesGcmAllFw.prog_svc, e] at hs
  exact AesGcmAllFw.codeLoaded_steps (Steps.step hs (Steps.refl _)) hCL

theorem r_ret (hrun : s0.status = .Running)
    (hf : (P pl ex).fetchMem m pc = some (.ret (.gpr 0x1e#5)))
    (h : Reach cpu pl ex Q (mkS s0 (rf.read 0x1e#5) m ps rf vf)) (hg : AesGcmAllFw.Gate cpu (.ret (.gpr 0x1e#5)) := by
      first
        | exact AesGcmAllFw.Gate.of_has ‹AesGcmAllFw.CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact AesGcmAllFw.Gate.of_has (AesGcmAllFw.cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)) : Reach cpu pl ex Q (mkS s0 pc m ps rf vf) :=
  reach_exec (hg := hg) hrun hf rfl h


/-! ## Vector moves -/

theorem r_rev64 {rd rn : BitVec 5} (hrun : s0.status = .Running)
    (hf : (P pl ex).fetchMem m pc = some (.simdTwoRegMisc true false 0x0#2 0x00#5 rn rd))
    (h : Reach cpu pl ex Q (mkS s0 (pc + 4#64) m ps rf (vf.write rd (rev64 (vf.read rn))))) (hg : AesGcmAllFw.Gate cpu (.simdTwoRegMisc true false 0x0#2 0x00#5 rn rd) := by
      first
        | exact AesGcmAllFw.Gate.of_has ‹AesGcmAllFw.CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact AesGcmAllFw.Gate.of_has (AesGcmAllFw.cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu pl ex Q (mkS s0 pc m ps rf vf) :=
  reach_exec (hg := hg) hrun hf rfl h

def eE1 : BitVec 128 := 0xe1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1#128
def eC2 : BitVec 128 := 0xc200000000000000c200000000000000#128

theorem r_movi (hrun : s0.status = .Running)
    (hf : (P pl ex).fetchMem m pc = some (.simdImmShift true false 0x0#4 0x7#3 0x1c#5 0x01#5 0x13#5))
    (h : Reach cpu pl ex Q (mkS s0 (pc + 4#64) m ps rf (vf.write 0x13#5 eE1))) (hg : AesGcmAllFw.Gate cpu (.simdImmShift true false 0x0#4 0x7#3 0x1c#5 0x01#5 0x13#5) := by
      first
        | exact AesGcmAllFw.Gate.of_has ‹AesGcmAllFw.CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact AesGcmAllFw.Gate.of_has (AesGcmAllFw.cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu pl ex Q (mkS s0 pc m ps rf vf) :=
  reach_exec (hg := hg) hrun hf rfl h

theorem r_shl57 (hrun : s0.status = .Running)
    (hf : (P pl ex).fetchMem m pc = some (.simdImmShift true false 0xf#4 0x1#3 0x0a#5 0x13#5 0x13#5))
    (hv : vf.read 0x13#5 = eE1)
    (h : Reach cpu pl ex Q (mkS s0 (pc + 4#64) m ps rf (vf.write 0x13#5 eC2))) (hg : AesGcmAllFw.Gate cpu (.simdImmShift true false 0xf#4 0x1#3 0x0a#5 0x13#5 0x13#5) := by
      first
        | exact AesGcmAllFw.Gate.of_has ‹AesGcmAllFw.CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact AesGcmAllFw.Gate.of_has (AesGcmAllFw.cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu pl ex Q (mkS s0 pc m ps rf vf) :=
  reach_exec (hg := hg) hrun hf (by
    rw [show eC2 = mapSimdLanes true 64 eE1 (fun lane => lane <<< 57) by decide +kernel, ← hv]
    rfl) h

theorem ins01_eq (old vn : BitVec 128) :
    (old &&& ~~~(((1#128 <<< 64) - 1#128) <<< (0 * 64))) |||
      ((vn >>> (1 * 64)) &&& ((1#128 <<< 64) - 1#128)) <<< (0 * 64) = hi old ++ hi vn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [lo, hi, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

theorem ins10_eq (old vn : BitVec 128) :
    (old &&& ~~~(((1#128 <<< 64) - 1#128) <<< (1 * 64))) |||
      ((vn >>> (0 * 64)) &&& ((1#128 <<< 64) - 1#128)) <<< (1 * 64) = lo vn ++ lo old := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [lo, hi, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

/-- `mov vD.d[0], vN.d[1]`. -/
theorem r_ins01 {rd rn : BitVec 5} (hrun : s0.status = .Running)
    (hf : (P pl ex).fetchMem m pc = some (.simdInsDup true true 0x08#5 0x8#4 rn rd))
    (h : Reach cpu pl ex Q (mkS s0 (pc + 4#64) m ps rf (vf.write rd (hi (vf.read rd) ++ hi (vf.read rn))))) (hg : AesGcmAllFw.Gate cpu (.simdInsDup true true 0x08#5 0x8#4 rn rd) := by
      first
        | exact AesGcmAllFw.Gate.of_has ‹AesGcmAllFw.CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact AesGcmAllFw.Gate.of_has (AesGcmAllFw.cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu pl ex Q (mkS s0 pc m ps rf vf) :=
  reach_exec (hg := hg) hrun hf (by
    rw [← ins01_eq]; rfl) h

/-- `mov vD.d[1], vN.d[0]`. -/
theorem r_ins10 {rd rn : BitVec 5} (hrun : s0.status = .Running)
    (hf : (P pl ex).fetchMem m pc = some (.simdInsDup true true 0x18#5 0x0#4 rn rd))
    (h : Reach cpu pl ex Q (mkS s0 (pc + 4#64) m ps rf (vf.write rd (lo (vf.read rn) ++ lo (vf.read rd))))) (hg : AesGcmAllFw.Gate cpu (.simdInsDup true true 0x18#5 0x0#4 rn rd) := by
      first
        | exact AesGcmAllFw.Gate.of_has ‹AesGcmAllFw.CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact AesGcmAllFw.Gate.of_has (AesGcmAllFw.cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu pl ex Q (mkS s0 pc m ps rf vf) :=
  reach_exec (hg := hg) hrun hf (by
    rw [← ins10_eq]; rfl) h


/-! ## General-register steps of `aes_v8_encrypt` -/

/-! ## Naming values and reading register files -/

theorem reach_genv {k : BitVec 5} {v : BitVec 128}
    (h : ∀ w, w = v → Reach cpu pl ex Q (mkS s0 pc m ps rf (vf.write k w))) :
    Reach cpu pl ex Q (mkS s0 pc m ps rf (vf.write k v)) := h v rfl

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

theorem extract_extract {w : Nat} (v : BitVec w) (s n t k : Nat) (h : t + k ≤ n) :
    (v.extractLsb' s n).extractLsb' t k = v.extractLsb' (s + t) k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb']
  have : i < n - t := by omega
  simp [hi, show t + i < n by omega, Nat.add_assoc]

/-- Byte `j` (little-endian) of `v`. -/
abbrev byte {w : Nat} (v : BitVec w) (j : Nat) : BitVec 8 := v.extractLsb' (8 * j) 8

theorem eq_of_bytes {w : Nat} {v u : BitVec w} (h : ∀ j, 8 * j < w → byte v j = byte u j) : v = u := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have := congrArg (fun x : BitVec 8 => x.getLsbD (i % 8)) (h (i / 8) (by omega))
  simp only [byte, BitVec.getLsbD_extractLsb'] at this
  have e : 8 * (i / 8) + i % 8 = i := by omega
  simpa [show i % 8 < 8 by omega, e] using this

theorem byte_append_lo {n k : Nat} (x : BitVec n) (y : BitVec k) (s : Nat) (h : s + 8 ≤ k) :
    (x ++ y).extractLsb' s 8 = y.extractLsb' s 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi, show s + i < k by omega]

theorem byte_append_hi {n k : Nat} (x : BitVec n) (y : BitVec k) (s : Nat) (h : k ≤ s) :
    (x ++ y).extractLsb' s 8 = x.extractLsb' (s - k) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi, show ¬ s + i < k by omega, show s + i - k = s - k + i by omega]

theorem read64_byte (m : Memory) (a : BitVec 64) (j : Nat) (hj : j < 8) :
    byte (m.read64 a) j = m.read8 (a + BitVec.ofNat 64 j) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [byte, BitVec.getLsbD_extractLsb', Memory.read64, BitVec.getLsbD_append]
  interval_cases j <;> interval_cases i <;> simp

theorem read128_byte (m : Memory) (a : BitVec 64) (j : Nat) (hj : j < 16) :
    byte (m.read128 a) j = m.read8 (a + BitVec.ofNat 64 j) := by
  simp only [byte, Memory.read128]
  by_cases h : j < 8
  · rw [byte_append_lo _ _ _ (by omega)]
    exact read64_byte m a j h
  · rw [byte_append_hi _ _ _ (by omega), show 8 * j - 64 = 8 * (j - 8) by omega]
    have := read64_byte m (a + 8#64) (j - 8) (by omega)
    simp only [byte] at this
    rw [this, BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
    congr 3; omega

theorem revD_byte (d : BitVec 64) (j : Nat) (hj : j < 8) :
    byte (revD d) j = byte d (7 - j) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [byte, BitVec.getLsbD_extractLsb', revD]
  interval_cases j <;> interval_cases i <;> simp [List.range']

theorem brev_byte (v : BitVec 128) (j : Nat) (hj : j < 16) :
    byte (lo (rev64 v) ++ hi (rev64 v)) j = byte v (15 - j) := by
  simp only [rev64, AesGcmAllFw.rev64, lo_append, hi_append]
  by_cases h : j < 8
  · rw [byte, byte_append_lo _ _ _ (by omega)]
    have := revD_byte (v.extractLsb' 64 64) j h
    simp only [byte] at this; rw [this, extract_extract _ _ _ _ _ (by omega)]
    congr 1; omega
  · rw [byte, byte_append_hi _ _ _ (by omega)]
    have := revD_byte (v.truncate 64) (j - 8) (by omega)
    simp only [byte] at this
    rw [show 8 * j - 64 = 8 * (j - 8) by omega, this, BitVec.truncate_eq_setWidth,
      BitVec.setWidth_eq_extractLsb' (by omega), extract_extract _ _ _ _ _ (by omega)]
    congr 1; omega

/-- `blockOfBytes` puts the last byte lowest. -/
theorem foldl_block_byte : ∀ (l : List (BitVec 8)) (j : Nat), j < 16 →
    byte (l.foldl (fun acc b => (acc <<< 8) ||| b.setWidth 128) 0) j = l.reverse.getD j 0 := by
  intro l
  induction l using List.reverseRecOn with
  | nil => intro j hj; simp [byte]
  | append_singleton l b ih =>
    intro j hj
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.reverse_append]
    generalize List.foldl _ _ l = acc at ih
    rcases j with _ | j
    · simp only [List.reverse_singleton, List.singleton_append, List.getD_cons_zero]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [hi, show i < 128 by omega]
    · simp only [List.reverse_singleton, List.singleton_append, List.getD_cons_succ]
      rw [← ih j (by omega)]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [byte, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_setWidth]
      have h1 : 8 * (j + 1) + i < 128 := by omega
      have h2 : ¬ 8 * (j + 1) + i < 8 := by omega
      have h3 : b.getLsbD (8 * (j + 1) + i) = false := BitVec.getLsbD_of_ge _ _ (by omega)
      simp [hi, h1, h2, h3, show 8 * (j + 1) + i - 8 = 8 * j + i by omega, show 8 * j + i < 128 by omega]

theorem blockOfBytes_byte (bs : List (BitVec 8)) (hl : bs.length = 16) (j : Nat) (hj : j < 16) :
    byte (Sp80038D.blockOfBytes bs) j = bs[15 - j]'(by omega) := by
  rw [Sp80038D.blockOfBytes, foldl_block_byte bs j hj, List.getD_eq_getElem?_getD,
    List.getElem?_reverse (by omega)]
  simp only [hl, show 16 - 1 - j = 15 - j by omega]
  rw [List.getElem?_eq_getElem (by omega), Option.getD_some]

end AesGcmPort

end
end

section
section
/-! # The instructions at offsets 0x37b0 .. 0x381c of the block -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.V8Gmult

open AesGcmDebian hiding publicOk internalOk withData EnvOk
open Arm64 Arm64.Obj
open AesGcmAllFw (P Slice fetch_slice relocAt_none_of_range)

theorem sl : Slice 0x37b0 [0xd503245f#32, 0x4c407c11#32, 0x4f07e433#32, 0x4c40ac34#32, 0x4f795673#32, 0x4e200a31#32, 0x6e114223#32, 0x0ee3e280#32, 0x6e231e31#32, 0x4ee3e282#32, 0x0ef1e2a1#32, 0x6e024011#32, 0x6e221c12#32, 0x6e311c21#32, 0x6e321c21#32, 0x0ef3e012#32, 0x6e084422#32, 0x6e180401#32, 0x6e321c20#32, 0x6e004012#32, 0x0ef3e000#32, 0x6e221e52#32, 0x6e321c00#32, 0x4e200800#32, 0x6e004000#32, 0x4c007c00#32, 0xd65f03c0#32] := by
  unfold Slice; decide +kernel

theorem nr : (opensslDebianAesGcmAllText.relocs.all
    fun r => decide (r.off < 0x37b0 ∨ 0x37b0 + 108 ≤ r.off)) = true := by
  decide +kernel

section
variable {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
  (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m)
include hP hCL

theorem f_37b0 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x37b0) =
    some (Arm64.Instr.hint 0x22#7) :=
  fetch_slice hP hCL sl 0 0x37b0 (w := 0xd503245f#32) (by rfl) (by decide)
    (relocAt_none_of_range nr (by decide) (by decide)) (by rfl)

theorem f_37b4 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x37b4) =
    some (Arm64.Instr.simdLdSt1Multi true true 0x3#2 1 (Arm64.Reg.gpr 0x00#5) false 0x00#5 0x11#5) :=
  fetch_slice hP hCL sl 1 0x37b4 (w := 0x4c407c11#32) (by rfl) (by decide)
    (relocAt_none_of_range nr (by decide) (by decide)) (by rfl)

theorem f_37b8 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x37b8) =
    some (Arm64.Instr.simdImmShift true false 0x0#4 0x7#3 0x1c#5 0x01#5 0x13#5) :=
  fetch_slice hP hCL sl 2 0x37b8 (w := 0x4f07e433#32) (by rfl) (by decide)
    (relocAt_none_of_range nr (by decide) (by decide)) (by rfl)

theorem f_37bc : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x37bc) =
    some (Arm64.Instr.simdLdSt1Multi true true 0x3#2 2 (Arm64.Reg.gpr 0x01#5) false 0x00#5 0x14#5) :=
  fetch_slice hP hCL sl 3 0x37bc (w := 0x4c40ac34#32) (by rfl) (by decide)
    (relocAt_none_of_range nr (by decide) (by decide)) (by rfl)

theorem f_37c0 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x37c0) =
    some (Arm64.Instr.simdImmShift true false 0xf#4 0x1#3 0x0a#5 0x13#5 0x13#5) :=
  fetch_slice hP hCL sl 4 0x37c0 (w := 0x4f795673#32) (by rfl) (by decide)
    (relocAt_none_of_range nr (by decide) (by decide)) (by rfl)

theorem f_37c4 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x37c4) =
    some (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x11#5 0x11#5) :=
  fetch_slice hP hCL sl 5 0x37c4 (w := 0x4e200a31#32) (by rfl) (by decide)
    (relocAt_none_of_range nr (by decide) (by decide)) (by rfl)

theorem f_37c8 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x37c8) =
    some (Arm64.Instr.simdExt true 0x11#5 0x8#4 0x11#5 0x03#5) :=
  fetch_slice hP hCL sl 6 0x37c8 (w := 0x6e114223#32) (by rfl) (by decide)
    (relocAt_none_of_range nr (by decide) (by decide)) (by rfl)

theorem f_37cc : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x37cc) =
    some (Arm64.Instr.simdPmull false true 0x03#5 0x14#5 0x00#5) :=
  fetch_slice hP hCL sl 7 0x37cc (w := 0x0ee3e280#32) (by rfl) (by decide)
    (relocAt_none_of_range nr (by decide) (by decide)) (by rfl)

theorem f_37d0 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x37d0) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x03#5 0x03#5 0x11#5 0x11#5) :=
  fetch_slice hP hCL sl 8 0x37d0 (w := 0x6e231e31#32) (by rfl) (by decide)
    (relocAt_none_of_range nr (by decide) (by decide)) (by rfl)

theorem f_37d4 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x37d4) =
    some (Arm64.Instr.simdPmull true true 0x03#5 0x14#5 0x02#5) :=
  fetch_slice hP hCL sl 9 0x37d4 (w := 0x4ee3e282#32) (by rfl) (by decide)
    (relocAt_none_of_range nr (by decide) (by decide)) (by rfl)

theorem f_37d8 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x37d8) =
    some (Arm64.Instr.simdPmull false true 0x11#5 0x15#5 0x01#5) :=
  fetch_slice hP hCL sl 10 0x37d8 (w := 0x0ef1e2a1#32) (by rfl) (by decide)
    (relocAt_none_of_range nr (by decide) (by decide)) (by rfl)

theorem f_37dc : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x37dc) =
    some (Arm64.Instr.simdExt true 0x02#5 0x8#4 0x00#5 0x11#5) :=
  fetch_slice hP hCL sl 11 0x37dc (w := 0x6e024011#32) (by rfl) (by decide)
    (relocAt_none_of_range nr (by decide) (by decide)) (by rfl)

theorem f_37e0 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x37e0) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x00#5 0x12#5) :=
  fetch_slice hP hCL sl 12 0x37e0 (w := 0x6e221c12#32) (by rfl) (by decide)
    (relocAt_none_of_range nr (by decide) (by decide)) (by rfl)

theorem f_37e4 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x37e4) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x11#5 0x03#5 0x01#5 0x01#5) :=
  fetch_slice hP hCL sl 13 0x37e4 (w := 0x6e311c21#32) (by rfl) (by decide)
    (relocAt_none_of_range nr (by decide) (by decide)) (by rfl)

theorem f_37e8 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x37e8) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x01#5 0x01#5) :=
  fetch_slice hP hCL sl 14 0x37e8 (w := 0x6e321c21#32) (by rfl) (by decide)
    (relocAt_none_of_range nr (by decide) (by decide)) (by rfl)

theorem f_37ec : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x37ec) =
    some (Arm64.Instr.simdPmull false true 0x13#5 0x00#5 0x12#5) :=
  fetch_slice hP hCL sl 15 0x37ec (w := 0x0ef3e012#32) (by rfl) (by decide)
    (relocAt_none_of_range nr (by decide) (by decide)) (by rfl)

theorem f_37f0 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x37f0) =
    some (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x01#5 0x02#5) :=
  fetch_slice hP hCL sl 16 0x37f0 (w := 0x6e084422#32) (by rfl) (by decide)
    (relocAt_none_of_range nr (by decide) (by decide)) (by rfl)

theorem f_37f4 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x37f4) =
    some (Arm64.Instr.simdInsDup true true 0x18#5 0x0#4 0x00#5 0x01#5) :=
  fetch_slice hP hCL sl 17 0x37f4 (w := 0x6e180401#32) (by rfl) (by decide)
    (relocAt_none_of_range nr (by decide) (by decide)) (by rfl)

theorem f_37f8 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x37f8) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x01#5 0x00#5) :=
  fetch_slice hP hCL sl 18 0x37f8 (w := 0x6e321c20#32) (by rfl) (by decide)
    (relocAt_none_of_range nr (by decide) (by decide)) (by rfl)

theorem f_37fc : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x37fc) =
    some (Arm64.Instr.simdExt true 0x00#5 0x8#4 0x00#5 0x12#5) :=
  fetch_slice hP hCL sl 19 0x37fc (w := 0x6e004012#32) (by rfl) (by decide)
    (relocAt_none_of_range nr (by decide) (by decide)) (by rfl)

theorem f_3800 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3800) =
    some (Arm64.Instr.simdPmull false true 0x13#5 0x00#5 0x00#5) :=
  fetch_slice hP hCL sl 20 0x3800 (w := 0x0ef3e000#32) (by rfl) (by decide)
    (relocAt_none_of_range nr (by decide) (by decide)) (by rfl)

theorem f_3804 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3804) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x02#5 0x03#5 0x12#5 0x12#5) :=
  fetch_slice hP hCL sl 21 0x3804 (w := 0x6e221e52#32) (by rfl) (by decide)
    (relocAt_none_of_range nr (by decide) (by decide)) (by rfl)

theorem f_3808 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3808) =
    some (Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x00#5 0x00#5) :=
  fetch_slice hP hCL sl 22 0x3808 (w := 0x6e321c00#32) (by rfl) (by decide)
    (relocAt_none_of_range nr (by decide) (by decide)) (by rfl)

theorem f_380c : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x380c) =
    some (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x00#5 0x00#5) :=
  fetch_slice hP hCL sl 23 0x380c (w := 0x4e200800#32) (by rfl) (by decide)
    (relocAt_none_of_range nr (by decide) (by decide)) (by rfl)

theorem f_3810 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3810) =
    some (Arm64.Instr.simdExt true 0x00#5 0x8#4 0x00#5 0x00#5) :=
  fetch_slice hP hCL sl 24 0x3810 (w := 0x6e004000#32) (by rfl) (by decide)
    (relocAt_none_of_range nr (by decide) (by decide)) (by rfl)

theorem f_3814 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3814) =
    some (Arm64.Instr.simdLdSt1Multi false true 0x3#2 1 (Arm64.Reg.gpr 0x00#5) false 0x00#5 0x00#5) :=
  fetch_slice hP hCL sl 25 0x3814 (w := 0x4c007c00#32) (by rfl) (by decide)
    (relocAt_none_of_range nr (by decide) (by decide)) (by rfl)

theorem f_3818 : (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x3818) =
    some (Arm64.Instr.ret (Arm64.Reg.gpr 0x1e#5)) :=
  fetch_slice hP hCL sl 26 0x3818 (w := 0xd65f03c0#32) (by rfl) (by decide)
    (relocAt_none_of_range nr (by decide) (by decide)) (by rfl)

end

end AesGcmDebianAll.V8Gmult

end
end

section
section
/-! # `gcm_gmult_v8`: the run from entry to return -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.V8Gmult

open AesGcmDebian hiding publicOk internalOk withData EnvOk
open Arm64 Arm64.Obj AesGcmPort
open AesGcmAllFw (P lo hi pm lo_append hi_append hi_lo_self)

def c64 : BitVec 64 := 0xc200000000000000#64

/-- `gcm_gmult_v8` from the byte-reversed `Xi` (`x`), `Htable[0]` (`t`) and `Htable[1]` (`m`). -/
def core (x t m : BitVec 128) : BitVec 128 :=
  let v17 : BitVec 128 := lo x ++ hi x
  let v0 : BitVec 128 := pm (lo t) (lo x)
  let v17 : BitVec 128 := v17 ^^^ x
  let v2 : BitVec 128 := pm (hi t) (hi x)
  let v1 : BitVec 128 := pm (lo m) (lo v17)
  let v17 : BitVec 128 := lo v2 ++ hi v0
  let v18 : BitVec 128 := v0 ^^^ v2
  let v1 : BitVec 128 := v1 ^^^ v17
  let v1 : BitVec 128 := v1 ^^^ v18
  let v18 : BitVec 128 := pm (lo v0) c64
  let v2 : BitVec 128 := hi v2 ++ hi v1
  let v1 : BitVec 128 := lo v0 ++ lo v1
  let v0 : BitVec 128 := v1 ^^^ v18
  let v18 : BitVec 128 := lo v0 ++ hi v0
  let v0 : BitVec 128 := pm (lo v0) c64
  let v18 : BitVec 128 := v18 ^^^ v2
  v0 ^^^ v18

/-- Returned, having stored `V` at `A`; vector registers `v8..v15` untouched. -/
def GFin (s0 : State) (A : BitVec 64) (V : BitVec 128) (sf : State) : Prop :=
  ∃ vf : VRegFile, sf = mkS s0 (s0.regs.read 0x1e#5) (s0.mem.write128 A V) s0.pstate s0.regs vf ∧
    vf.read 8#5 = s0.vregs.read 8#5 ∧ vf.read 9#5 = s0.vregs.read 9#5 ∧
    vf.read 10#5 = s0.vregs.read 10#5 ∧ vf.read 11#5 = s0.vregs.read 11#5 ∧
    vf.read 12#5 = s0.vregs.read 12#5 ∧ vf.read 13#5 = s0.vregs.read 13#5 ∧
    vf.read 14#5 = s0.vregs.read 14#5 ∧ vf.read 15#5 = s0.vregs.read 15#5

/-- The stored value: `rev64` + `ext` of `core` on the byte-reversed `Xi`. -/
def gmultOut (L t mm : BitVec 128) : BitVec 128 :=
  let y := rev64 (core (lo (rev64 L) ++ hi (rev64 L)) t mm)
  lo y ++ hi y

theorem hi_lo_self (y : BitVec 128) : hi y ++ lo y = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [lo, hi, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h : i < 64
  · simp [h]
  · simp [h, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega]

theorem lo_eC2 : lo eC2 = c64 := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem gmult_run {cpu : Arm64.V2.Cpu}
    (hcpu : AesGcmAllFw.CpuHas [Arm64.V2.Hwcap.FP, Arm64.V2.Hwcap.ASIMD, Arm64.V2.Hwcap.PMULL] cpu)
    {pl : Placement} {ex : String → Option (State → State)} {s0 : State} (hrun : s0.status = .Running)
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl ex).CodeLoaded s0.mem)
    (hpc : s0.pc = pl.base + BitVec.ofNat 64 0x37b0)
    (hr0 : s0.mem.canRead (s0.regs.read 0#5) 16 = true)
    (hr1 : s0.mem.canRead (s0.regs.read 1#5) 32 = true)
    (hcw : s0.mem.canWrite (s0.regs.read 0#5) 16 = true) :
    Reach cpu pl ex (GFin s0 (s0.regs.read 0#5)
      (gmultOut (s0.mem.read128 (s0.regs.read 0#5)) (s0.mem.read128 (s0.regs.read 1#5))
        (s0.mem.read128 (s0.regs.read 1#5 + 16#64)))) s0 := by
  refine reach_of_eq (mkS_self s0) ?_
  rw [hpc]
  refine r_hint hrun (f_37b0 hP hCL) (nx pl.base 0x37b0 0x37b4 (h := ?_))
  refine r_ld1 hrun (f_37b4 hP hCL) rfl hr0 (nx pl.base 0x37b4 0x37b8 (h := ?_))
  refine reach_genv fun v1 e1 => ?_
  refine r_movi hrun (f_37b8 hP hCL) (nx pl.base 0x37b8 0x37bc (h := ?_))
  refine r_ld1x2 hrun (f_37bc hP hCL) rfl hr1 (nx pl.base 0x37bc 0x37c0 (h := ?_))
  refine reach_genv fun v3 e3 => ?_
  refine r_shl57 hrun (f_37c0 hP hCL) (by simp) (nx pl.base 0x37c0 0x37c4 (h := ?_))
  refine r_rev64 hrun (f_37c4 hP hCL) (nx pl.base 0x37c4 0x37c8 (h := ?_))
  refine reach_genv fun v5 e5 => ?_
  refine r_ext8 hrun (f_37c8 hP hCL) (nx pl.base 0x37c8 0x37cc (h := ?_))
  refine reach_genv fun v6 e6 => ?_
  refine r_pmull hrun (f_37cc hP hCL) (nx pl.base 0x37cc 0x37d0 (h := ?_))
  refine reach_genv fun v7 e7 => ?_
  refine r_eor hrun (f_37d0 hP hCL) (nx pl.base 0x37d0 0x37d4 (h := ?_))
  refine reach_genv fun v8 e8 => ?_
  refine r_pmull2 hrun (f_37d4 hP hCL) (nx pl.base 0x37d4 0x37d8 (h := ?_))
  refine reach_genv fun v9 e9 => ?_
  refine r_pmull hrun (f_37d8 hP hCL) (nx pl.base 0x37d8 0x37dc (h := ?_))
  refine reach_genv fun v10 e10 => ?_
  refine r_ext8 hrun (f_37dc hP hCL) (nx pl.base 0x37dc 0x37e0 (h := ?_))
  refine reach_genv fun v11 e11 => ?_
  refine r_eor hrun (f_37e0 hP hCL) (nx pl.base 0x37e0 0x37e4 (h := ?_))
  refine reach_genv fun v12 e12 => ?_
  refine r_eor hrun (f_37e4 hP hCL) (nx pl.base 0x37e4 0x37e8 (h := ?_))
  refine reach_genv fun v13 e13 => ?_
  refine r_eor hrun (f_37e8 hP hCL) (nx pl.base 0x37e8 0x37ec (h := ?_))
  refine reach_genv fun v14 e14 => ?_
  refine r_pmull hrun (f_37ec hP hCL) (nx pl.base 0x37ec 0x37f0 (h := ?_))
  refine reach_genv fun v15 e15 => ?_
  refine r_ins01 hrun (f_37f0 hP hCL) (nx pl.base 0x37f0 0x37f4 (h := ?_))
  refine reach_genv fun v16 e16 => ?_
  refine r_ins10 hrun (f_37f4 hP hCL) (nx pl.base 0x37f4 0x37f8 (h := ?_))
  refine reach_genv fun v17 e17 => ?_
  refine r_eor hrun (f_37f8 hP hCL) (nx pl.base 0x37f8 0x37fc (h := ?_))
  refine reach_genv fun v18 e18 => ?_
  refine r_ext8 hrun (f_37fc hP hCL) (nx pl.base 0x37fc 0x3800 (h := ?_))
  refine reach_genv fun v19 e19 => ?_
  refine r_pmull hrun (f_3800 hP hCL) (nx pl.base 0x3800 0x3804 (h := ?_))
  refine reach_genv fun v20 e20 => ?_
  refine r_eor hrun (f_3804 hP hCL) (nx pl.base 0x3804 0x3808 (h := ?_))
  refine reach_genv fun v21 e21 => ?_
  refine r_eor hrun (f_3808 hP hCL) (nx pl.base 0x3808 0x380c (h := ?_))
  refine reach_genv fun v22 e22 => ?_
  refine r_rev64 hrun (f_380c hP hCL) (nx pl.base 0x380c 0x3810 (h := ?_))
  refine reach_genv fun v23 e23 => ?_
  refine r_ext8 hrun (f_3810 hP hCL) (nx pl.base 0x3810 0x3814 (h := ?_))
  refine reach_genv fun v24 e24 => ?_
  refine r_st1 hrun (f_3814 hP hCL) rfl (by simpa using hcw) hCL fun hCL' =>
    nx pl.base 0x3814 0x3818 (h := ?_)
  simp only [vread_write_same]
  refine r_ret hrun (f_3818 hP hCL') ?_
  simp (disch := decide) only [vread_write_same, vread_write_ne, BitVec.reduceAdd] at e1 e3 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24
  have hV : v24 = gmultOut (s0.mem.read128 (s0.regs.read 0#5)) (s0.mem.read128 (s0.regs.read 1#5))
      (s0.mem.read128 (s0.regs.read 1#5 + 16#64)) := by
    subst e24 e23 e22 e21 e20 e19 e18 e17 e16 e15 e14 e13 e12 e11 e10 e9 e8 e7 e6 e5 e3 e1
    simp only [gmultOut, core, lo_append, hi_append, hi_lo_self, lo_eC2]
  rw [hV]
  refine reach_done ⟨_, rfl, ?_⟩
  simp (disch := decide) only [vread_write_same, vread_write_ne, BitVec.reduceAdd, and_self]

end AesGcmDebianAll.V8Gmult

end
end

section
section
/-! # The GHASH bridge: OpenSSL's Karatsuba + reflected reduction equals SP 800-38D `•`

Polynomials over GF(2): `poly v` reads the bits of `v` lsb-first (`X^i` for bit `i`), the field
element `phi v` reads them msb-first (SP 800-38D's `x_0 … x_127`). `phi v = reflect 127 (poly v)`.

* `gmul_inv` / `ι_mul`: Algorithm 1 computes `phi (X • Y) ≡ phi X * phi Y (mod P)`,
  `P = X^128 + X^7 + X^2 + X + 1` (`ι` = the quotient map to `AdjoinRoot P`).
* `twist_phi`: `X * phi (twist H) ≡ phi H (mod P)` (the twisted key is `H / α`).
* `core_identity`: the code (`core`: three PMULLs, Karatsuba recombination, two folding PMULLs by
  `0xc2 << 56`) satisfies `X^128 * poly W = poly x * poly t + Q * reflect 128 P` exactly
  (Montgomery reduction by `X^128` modulo the reflected polynomial).
* `bridge`: reflecting that identity at degree 255 gives `phi W ≡ phi x * phi H`, so
  `W = x • H` (`core_eq_mul`).
-/

namespace AesGcmDebian.M8

open Polynomial AesGcmDebian


noncomputable def polyOf (f : ℕ → Bool) (n : ℕ) : (ZMod 2)[X] :=
  ∑ i ∈ Finset.range n, if f i then X ^ i else 0

theorem polyOf_succ (f : ℕ → Bool) (n : ℕ) :
    polyOf f (n + 1) = polyOf f n + if f n then X ^ n else 0 := by
  simp [polyOf, Finset.sum_range_succ]

theorem coeff_polyOf (f : ℕ → Bool) (n j : ℕ) :
    (polyOf f n).coeff j = if j < n ∧ f j then 1 else 0 := by
  simp only [polyOf, finsetSum_coeff]
  have e : ∀ x, (if f x = true then (X ^ x : (ZMod 2)[X]).coeff j else 0) =
      if j = x then (if f j then 1 else 0) else 0 := by
    intro x; by_cases h : j = x <;> simp [h, coeff_X_pow]
  simp only [apply_ite (fun p : (ZMod 2)[X] => p.coeff j), coeff_zero, e, Finset.sum_ite_eq,
    Finset.mem_range]
  by_cases h : j < n <;> simp [h]

noncomputable def poly {n : ℕ} (v : BitVec n) : (ZMod 2)[X] := polyOf v.getLsbD n

theorem coeff_poly {n : ℕ} (v : BitVec n) (j : ℕ) : (poly v).coeff j = if v.getLsbD j then 1 else 0 := by
  rw [poly, coeff_polyOf]
  by_cases h : j < n
  · simp [h]
  · simp [h, BitVec.getLsbD_of_ge v j (by omega)]

theorem poly_xor {n : ℕ} (a b : BitVec n) : poly (a ^^^ b) = poly a + poly b := by
  ext j; simp only [coeff_poly, coeff_add, BitVec.getLsbD_xor]
  cases a.getLsbD j <;> cases b.getLsbD j <;> decide

theorem poly_zero {n : ℕ} : poly (0#n) = 0 := by
  ext j; simp [coeff_poly]

theorem poly_shift (b : BitVec 64) (i : ℕ) (hi : i < 65) :
    poly ((b.zeroExtend 128) <<< i) = X ^ i * poly b := by
  ext j
  rw [coeff_X_pow_mul', coeff_poly]
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  by_cases h1 : i ≤ j
  · rw [if_pos h1, coeff_poly]
    by_cases h2 : j < 128
    · have : ¬ j < i := by omega
      have h3 : j - i < 128 := by omega
      simp [h2, this, h3]
    · have : b.getLsbD (j - i) = false := BitVec.getLsbD_of_ge b _ (by omega)
      simp [h2, this]
  · have : j < i := by omega
    simp [h1, this]

theorem poly_polyMul (a b : BitVec 64) : poly (Arm64.polyMul 64 a b) = poly a * poly b := by
  have key : ∀ k, k ≤ 64 → poly ((List.range k).foldl (fun res i =>
      if a.getLsbD i then res ^^^ ((b.zeroExtend 128) <<< i) else res) 0#128) =
      polyOf a.getLsbD k * poly b := by
    intro k
    induction k with
    | zero => intro; simp [polyOf, poly_zero]
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, polyOf_succ]
      split
      · rename_i h; rw [poly_xor, ih (by omega), poly_shift b k (by omega)]; ring
      · rename_i h; rw [ih (by omega)]; ring
  exact key 64 le_rfl

theorem two_eq_zero' : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero

/-! ## twist -/

/-! ## reflection -/

/-! ## The code side -/

theorem poly_append {m n : ℕ} (a : BitVec m) (b : BitVec n) :
    poly (a ++ b) = poly b + X ^ n * poly a := by
  ext j
  rw [coeff_add, coeff_X_pow_mul', coeff_poly, coeff_poly, coeff_poly, BitVec.getLsbD_append]
  by_cases h : j < n
  · have : ¬ n ≤ j := by omega
    simp [h, this]
  · have h' : n ≤ j := by omega
    simp [h, h', BitVec.getLsbD_of_ge b j h']

theorem poly_split128 (v : BitVec 128) :
    poly v = poly (v.extractLsb' 0 64) + X ^ 64 * poly (v.extractLsb' 64 64) := by
  ext j
  rw [coeff_add, coeff_X_pow_mul', coeff_poly, coeff_poly, coeff_poly]
  simp only [BitVec.getLsbD_extractLsb']
  by_cases h1 : j < 64
  · have : ¬ 64 ≤ j := by omega
    simp [h1, this]
  · have h64 : 64 ≤ j := by omega
    by_cases h3 : j < 128
    · have : j - 64 < 64 := by omega
      have e : 64 + (j - 64) = j := by omega
      simp [h1, h64, this, e]
    · have : ¬ j - 64 < 64 := by omega
      simp [h1, h64, this, BitVec.getLsbD_of_ge v j (by omega)]

theorem poly_split256 (P : BitVec 256) :
    poly P = poly (P.extractLsb' 0 64) + X ^ 64 * poly (P.extractLsb' 64 64) +
      X ^ 128 * poly (P.extractLsb' 128 64) + X ^ 192 * poly (P.extractLsb' 192 64) := by
  ext j
  simp only [coeff_add, coeff_X_pow_mul', coeff_poly, BitVec.getLsbD_extractLsb']
  by_cases h1 : j < 64
  · have e1 : ¬ 64 ≤ j := by omega
    have e2 : ¬ 128 ≤ j := by omega
    have e3 : ¬ 192 ≤ j := by omega
    simp [h1, e1, e2, e3]
  by_cases h2 : j < 128
  · have e1 : 64 ≤ j := by omega
    have e2 : ¬ 128 ≤ j := by omega
    have e3 : ¬ 192 ≤ j := by omega
    simp [h1, e1, e2, e3, show j - 64 < 64 by omega, show 64 + (j - 64) = j by omega]
  by_cases h3 : j < 192
  · have e1 : 64 ≤ j := by omega
    have e2 : 128 ≤ j := by omega
    have e3 : ¬ 192 ≤ j := by omega
    simp [h1, e1, e2, e3, show ¬ j - 64 < 64 by omega, show j - 128 < 64 by omega,
      show 128 + (j - 128) = j by omega]
  by_cases h4 : j < 256
  · have e1 : 64 ≤ j := by omega
    have e2 : 128 ≤ j := by omega
    have e3 : 192 ≤ j := by omega
    simp [h1, e1, e2, e3, show ¬ j - 64 < 64 by omega, show ¬ j - 128 < 64 by omega,
      show j - 192 < 64 by omega, show 192 + (j - 192) = j by omega]
  · have e1 : 64 ≤ j := by omega
    have e2 : 128 ≤ j := by omega
    have e3 : 192 ≤ j := by omega
    simp [h1, e1, e2, e3, show ¬ j - 64 < 64 by omega, show ¬ j - 128 < 64 by omega,
      show ¬ j - 192 < 64 by omega, BitVec.getLsbD_of_ge P j (by omega)]

theorem poly_shift256 (b : BitVec 128) (i : ℕ) (hi : i < 128) :
    poly ((b.zeroExtend 256) <<< i) = X ^ i * poly b := by
  ext j
  rw [coeff_X_pow_mul', coeff_poly]
  simp only [BitVec.getLsbD_shiftLeft, BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
    BitVec.getLsbD_setWidth]
  by_cases h1 : i ≤ j
  · rw [if_pos h1, coeff_poly]
    by_cases h2 : j < 256
    · have : ¬ j < i := by omega
      have h3 : j - i < 256 := by omega
      simp [h2, this, h3]
    · have : b.getLsbD (j - i) = false := BitVec.getLsbD_of_ge b _ (by omega)
      simp [h2, this]
  · have : j < i := by omega
    simp [h1, this]

theorem poly_clmul (a b : BitVec 128) : poly (clmul a b) = poly a * poly b := by
  have key : ∀ k, k ≤ 128 → poly ((List.range k).foldl (fun acc i =>
      if a.getLsbD i then acc ^^^ (b.zeroExtend 256 <<< i) else acc) 0) =
      polyOf a.getLsbD k * poly b := by
    intro k
    induction k with
    | zero =>
      intro
      have : (0 : BitVec 256) = 0#256 := rfl
      simp [polyOf, this, poly_zero]
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, polyOf_succ]
      split
      · rename_i h; rw [poly_xor, ih (by omega), poly_shift256 b k (by omega)]; ring
      · rename_i h; rw [ih (by omega)]; ring
  exact key 128 le_rfl

end AesGcmDebian.M8

end
end

section
section
/-! # `gcm_gmult_v8`'s dataflow is `montReduce` of the carry-less product -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.V8Gmult

open AesGcmDebian hiding publicOk internalOk withData EnvOk
open Polynomial
open AesGcmAllFw (lo hi pm lo_append hi_append)
open AesGcmDebian.M8 (poly poly_xor poly_polyMul poly_clmul poly_split128 poly_split256 poly_append
  coeff_poly two_eq_zero')

theorem lo_xor' (a b : BitVec 128) : lo (a ^^^ b) = lo a ^^^ lo b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [AesGcmAllFw.lo, hi]

theorem poly_inj {n : ℕ} {a b : BitVec n} (h : poly a = poly b) : a = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  have := congrArg (fun p => p.coeff i) h
  simp only [coeff_poly] at this
  cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp_all

/-- The code's three `PMULL`s. -/
def kA (x t : BitVec 128) : BitVec 128 := pm (lo t) (lo x)
def kB (x t : BitVec 128) : BitVec 128 := pm (hi t) (hi x)
def kM (x t m : BitVec 128) : BitVec 128 := pm (lo m) (lo ((lo x ++ hi x : BitVec 128) ^^^ x))
/-- The middle two limbs of the Karatsuba product. -/
def kV (x t m : BitVec 128) : BitVec 128 :=
  (kM x t m ^^^ (lo (kB x t) ++ hi (kA x t) : BitVec 128)) ^^^ (kA x t ^^^ kB x t)
/-- The 256-bit product the code forms. -/
def kP (x t m : BitVec 128) : BitVec 256 :=
  (hi (kB x t) ++ hi (kV x t m) : BitVec 128) ++ (lo (kV x t m) ++ lo (kA x t) : BitVec 128)

theorem extract_limbs (a b c d : BitVec 64) :
    let P : BitVec 256 := (a ++ b : BitVec 128) ++ (c ++ d : BitVec 128)
    P.extractLsb' 0 64 = d ∧ P.extractLsb' 64 64 = c ∧ P.extractLsb' 128 64 = b ∧
      P.extractLsb' 192 64 = a := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi, show 64 + i < 128 by omega, show ¬ 64 + i < 64 by omega,
      show ¬ 128 + i < 128 by omega, show 128 + i - 128 = i by omega, show 64 + i - 64 = i by omega,
      show ¬ 192 + i < 128 by omega, show 192 + i - 128 = 64 + i by omega]
    try (intro h; omega)

theorem core_eq_montReduce (x t m : BitVec 128) : core x t m = montReduce (kP x t m) := by
  obtain ⟨e0, e1, e2, e3⟩ := extract_limbs (hi (kB x t)) (hi (kV x t m)) (lo (kV x t m)) (lo (kA x t))
  unfold montReduce kP
  simp only [Nat.reduceMul]
  rw [e0, e1, e2, e3]
  generalize hT : (lo (kA x t) ++ lo (kV x t m) : BitVec 128) ^^^
    Arm64.polyMul 64 (lo (kA x t)) 0xc200000000000000#64 = Tm
  have h : core x t m = Arm64.polyMul 64 (lo Tm) 0xc200000000000000#64 ^^^
      ((lo Tm ++ hi Tm : BitVec 128) ^^^ (hi (kB x t) ++ hi (kV x t m) : BitVec 128)) := by
    subst hT; rfl
  rw [h, ← BitVec.xor_assoc]
  rfl

theorem kP_eq_clmul (x t m : BitVec 128) (hm : lo m = hi t ^^^ lo t) : kP x t m = clmul x t := by
  apply poly_inj
  rw [poly_clmul]
  have hx : lo ((lo x ++ hi x : BitVec 128) ^^^ x) = hi x ^^^ lo x := by
    rw [lo_xor', lo_append]
  have eA : poly (kA x t) = poly (lo t) * poly (lo x) := poly_polyMul _ _
  have eB : poly (kB x t) = poly (hi t) * poly (hi x) := poly_polyMul _ _
  have eM : poly (kM x t m) = (poly (hi t) + poly (lo t)) * (poly (hi x) + poly (lo x)) := by
    rw [kM, hm, hx, AesGcmAllFw.pm, poly_polyMul, poly_xor, poly_xor]
  have sA : poly (kA x t) = poly (lo (kA x t)) + X ^ 64 * poly (hi (kA x t)) := poly_split128 _
  have sB : poly (kB x t) = poly (lo (kB x t)) + X ^ 64 * poly (hi (kB x t)) := poly_split128 _
  have sV : poly (kV x t m) = poly (lo (kV x t m)) + X ^ 64 * poly (hi (kV x t m)) :=
    poly_split128 _
  have eV : poly (kV x t m) = poly (kM x t m) + (poly (hi (kA x t)) + X ^ 64 * poly (lo (kB x t))) +
      (poly (kA x t) + poly (kB x t)) := by
    rw [kV, poly_xor, poly_xor, poly_xor, poly_append]
  have sx : poly x = poly (lo x) + X ^ 64 * poly (hi x) := poly_split128 _
  have st : poly t = poly (lo t) + X ^ 64 * poly (hi t) := poly_split128 _
  obtain ⟨e0, e1, e2, e3⟩ := extract_limbs (hi (kB x t)) (hi (kV x t m)) (lo (kV x t m)) (lo (kA x t))
  rw [poly_split256, show (kP x t m).extractLsb' 0 64 = _ from e0,
    show (kP x t m).extractLsb' 64 64 = _ from e1,
    show (kP x t m).extractLsb' 128 64 = _ from e2,
    show (kP x t m).extractLsb' 192 64 = _ from e3, sx, st]
  generalize poly (lo (kA x t)) = a0 at *
  generalize poly (hi (kA x t)) = a1 at *
  generalize poly (lo (kB x t)) = b0 at *
  generalize poly (hi (kB x t)) = b1 at *
  generalize poly (lo (kV x t m)) = v0 at *
  generalize poly (hi (kV x t m)) = v1 at *
  generalize poly (kA x t) = A at *
  generalize poly (kB x t) = B at *
  generalize poly (kV x t m) = V at *
  generalize poly (kM x t m) = M at *
  generalize poly (lo x) = x0 at *
  generalize poly (hi x) = x1 at *
  generalize poly (lo t) = t0 at *
  generalize poly (hi t) = t1 at *
  have h1 : v0 + X ^ 64 * v1 = M + (a1 + X ^ 64 * b0) + (A + B) := by rw [← sV, eV]
  linear_combination (norm := skip) h1 * X ^ 64 + eM * X ^ 64 + sA * (-1 : (ZMod 2)[X]) +
    sB * (-(X ^ 128) : (ZMod 2)[X]) + eA * (1 + X ^ 64) + eB * (X ^ 128 + X ^ 64)
  ring_nf
  simp only [two_eq_zero', mul_zero, neg_zero, sub_zero, add_zero, zero_add, zero_sub]

/-- The value the code computes from `Xi` and the twisted key is `Xi • H`. -/
theorem core_eq_mul (x H m : BitVec 128) (hm : lo m = hi (twist H) ^^^ lo (twist H)) :
    core x (twist H) m = Sp80038D.mul x H := by
  rw [core_eq_montReduce, kP_eq_clmul _ _ _ hm]
  exact montReduce_clmul_twist_eq_mul x H

end AesGcmDebianAll.V8Gmult

end
end

section
section
/-! # `gcm_gmult_v8` meets `gmultSpec` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmDebianAll.V8Gmult

open AesGcmDebian hiding publicOk internalOk withData EnvOk
open Arm64 Arm64.Obj AesGcmPort
open AesGcmAllFw (Readable lo hi)

theorem htable_split (H : BitVec 128) : ∃ rest : List (BitVec 8),
    htable H = leBytes 16 (twist H) ++ (leBytes 8 (kara (twist H)) ++ rest) := by
  unfold htable
  rw [show List.range 4 = 0 :: [1, 2, 3] by decide, List.flatMap_cons]
  simp only [Nat.mul_zero, Nat.zero_add, hpow, List.append_assoc]
  exact ⟨_, rfl⟩

theorem htable_length (H : BitVec 128) : (htable H).length = 192 := by
  unfold htable
  rw [show List.range 4 = [0, 1, 2, 3] by decide]
  simp [leBytes]

theorem getElem_leBytes {w : Nat} (n : Nat) (v : BitVec w) (j : Nat) (hj : j < n) :
    (leBytes n v)[j]'(by simp [leBytes]; omega) = byte v j := by
  simp [leBytes, byte]

/-- The first 24 bytes of the table: the twisted key and its Karatsuba middle term. -/
theorem htable_bytes (H : BitVec 128) :
    (∀ j (hj : j < 16), (htable H)[j]'(by rw [htable_length]; omega) = byte (twist H) j) ∧
    (∀ j (hj : j < 8), (htable H)[16 + j]'(by rw [htable_length]; omega) =
      byte (kara (twist H)) j) := by
  obtain ⟨rest, h⟩ := htable_split H
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · simp only [h]
    rw [List.getElem_append_left (by simp [leBytes]; omega), getElem_leBytes 16 _ j hj]
  · simp only [h]
    rw [List.getElem_append_right (by simp [leBytes])]
    simp only [leBytes, List.length_map, List.length_range, Nat.add_sub_cancel_left]
    rw [List.getElem_append_left (by simp; omega)]
    simp [byte]

/-- The value the run stores, from the bytes of `Xi` and of the table. -/
theorem gmult_value {m : Memory} {H : BitVec 128} {xi : List (BitVec 8)} {A B : BitVec 64}
    (hxl : xi.length = 16) (hx : Readable m A xi) (hh : Readable m B (htable H)) :
    gmultOut (m.read128 A) (m.read128 B) (m.read128 (B + 16#64)) =
      let y := rev64 (Sp80038D.mul (Sp80038D.blockOfBytes xi) H)
      lo y ++ hi y := by
  obtain ⟨h1, h2⟩ := htable_bytes H
  have hx' : lo (rev64 (m.read128 A)) ++ hi (rev64 (m.read128 A)) =
      Sp80038D.blockOfBytes xi := by
    refine eq_of_bytes fun j hj => ?_
    have hj' : j < 16 := by omega
    rw [brev_byte _ j hj', AesGcmPort.read128_byte _ _ _ (by omega),
      AesGcmAllFw.read8_of hx _ (by omega), blockOfBytes_byte xi hxl j hj']
  have ht' : m.read128 B = twist H := by
    refine eq_of_bytes fun j hj => ?_
    have hj' : j < 16 := by omega
    rw [AesGcmPort.read128_byte _ _ _ hj',
      AesGcmAllFw.read8_of hh _ (by rw [htable_length]; omega), h1 j hj']
  have hm' : lo (m.read128 (B + 16#64)) = hi (twist H) ^^^ lo (twist H) := by
    refine eq_of_bytes fun j hj => ?_
    have hj' : j < 8 := by omega
    have e1 : byte (lo (m.read128 (B + 16#64))) j = byte (m.read128 (B + 16#64)) j := by
      simp only [byte, AesGcmAllFw.lo]
      rw [extract_extract _ _ _ _ _ (by omega), Nat.zero_add]
    rw [e1, AesGcmPort.read128_byte _ _ _ (by omega),
      show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, AesGcmAllFw.add_add_ofNat,
      AesGcmAllFw.read8_of hh _ (by rw [htable_length]; omega), h2 j hj']
    rfl
  simp only [gmultOut]
  rw [hx', ht', core_eq_mul _ _ _ (by rw [hm'])]

theorem lookup_gmult : Arm64.Obj.lookup "gcm_gmult_v8" opensslDebianAesGcmAllText.symbols =
    some 0x37b0 := by
  unfold opensslDebianAesGcmAllText; decide +kernel

theorem gmult_ok : AesGcmDebianAll.publicOk "gcm_gmult_v8" (onCpu ReqPmull gmultSpec) := by
  refine AesGcmAllFw.publicOk_of 0x37b0 (by unfold opensslDebianAesGcmAllLib; decide +kernel)
    lookup_gmult (by unfold opensslDebianAesGcmAllText; decide +kernel)
    fun cpu pl ex hE x R s0 hpc hrun hpre hal hCL => ?_
  have hP := AesGcmAllFw.placeable hE
  obtain ⟨ro, H, xi⟩ := x
  simp only [onCpu, withPure, gmultSpec] at hpre
  rw [sepConj_assoc, sat_pure_sep] at hpre
  obtain ⟨hreq, hpre⟩ := hpre
  have hcpu : AesGcmAllFw.CpuHas [Arm64.V2.Hwcap.FP, Arm64.V2.Hwcap.ASIMD, Arm64.V2.Hwcap.PMULL] cpu := by
    obtain ⟨⟨hfp, hasimd⟩, hpm⟩ := hreq
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl <;> assumption
  rw [sepConj_assoc, sat_pure_sep] at hpre
  obtain ⟨hxl, hpre⟩ := hpre
  set X0 := s0.readReg64 .x0 with hX0
  set X1 := s0.readReg64 .x1 with hX1
  rw [sepConj_assoc] at hpre
  have hxi : Readable s0.mem X0 xi := AesGcmAllFw.readable_of_rw hpre
  have hT : Readable s0.mem X1 (htable H) := AesGcmAllFw.readable_of_bytesIn (ro := ro)
    (F := (X0 ↦ₛ xi) ∗ roData pl ∗ R)
    (Satisfies.of_eq hpre (by ac_rfl))
  have hr0 : s0.mem.canRead X0 16 = true := by
    have := AesGcmAllFw.canRead_slice hxi 0 16 (by omega)
    simpa using this
  have hr1 : s0.mem.canRead X1 32 = true := by
    have := AesGcmAllFw.canRead_slice hT 0 32 (by rw [htable_length]; omega)
    simpa using this
  have hcw : s0.mem.canWrite X0 16 = true := by
    have := (AesGcmAllFw.sat_write128 hpre 0 (by omega) 0#128).1
    simpa using this
  have hreach := gmult_run hcpu (pl := pl) (ex := ex) hrun hP hCL hpc hr0 hr1 hcw
  obtain ⟨sf, hsteps, vf, rfl, c8, c9, c10, c11, c12, c13, c14, c15⟩ := hreach
  refine ⟨_, hsteps, ?_⟩
  rw [show s0.regs.read 0#5 = X0 from rfl, show s0.regs.read 1#5 = X1 from rfl,
    gmult_value hxl hxi hT]
  generalize hV : (lo (rev64 (Sp80038D.mul (Sp80038D.blockOfBytes xi) H)) ++
      hi (rev64 (Sp80038D.mul (Sp80038D.blockOfBytes xi) H)) : BitVec 128) = V
  have hw := (AesGcmAllFw.sat_write128 hpre 0 (by omega) V).2
  have es : AesGcmAllFw.splice xi 0 (leBytes 16 V) =
      Sp80038D.bytesOfBlock (Sp80038D.mul (Sp80038D.blockOfBytes xi) H) := by
    have l16 : (leBytes 16 V).length = 16 := AesGcmAllFw.leBytes_length _ _
    have : AesGcmAllFw.splice xi 0 (leBytes 16 V) = leBytes 16 V := by
      simp [AesGcmAllFw.splice, l16, List.drop_of_length_le (show xi.length ≤ 16 by omega)]
    rw [this]
    apply List.ext_getElem (by simp [l16, Sp80038D.bytesOfBlock])
    intro j h1 h2
    have hj : j < 16 := by omega
    rw [getElem_leBytes 16 _ j hj, ← hV]
    simp only [Sp80038D.bytesOfBlock, List.getElem_map, List.getElem_range]
    exact brev_byte _ j hj
  rw [es, show X0 + BitVec.ofNat 64 0 = X0 by simp] at hw
  have eS : mkS s0 (s0.regs.read 0x1e#5) (s0.mem.write128 X0 V) s0.pstate s0.regs vf =
      AesGcmAllFw.mkS s0 (s0.regs.regs 30#5) s0.regs.regs s0.sp s0.pstate (s0.mem.write128 X0 V)
        vf.regs := rfl
  rw [eS]
  refine AesGcmAllFw.done_of_mkS (s1 := s0) hrun rfl rfl (fun _ _ _ => rfl) (fun k h1 h2 => ?_) ?_
  · have hk : k = BitVec.ofNat 5 k.toNat := by simp
    generalize hj : k.toNat = j at hk h1 h2
    subst hk
    have : vf.read (BitVec.ofNat 5 j) = s0.vregs.read (BitVec.ofNat 5 j) := by
      interval_cases j
      exacts [c8, c9, c10, c11, c12, c13, c14, c15]
    exact congrArg _ this
  · simp only [onCpu, withPure, gmultSpec]
    exact Satisfies.of_eq hw (by simp only [sepConj_assoc]; rfl)

end AesGcmDebianAll.V8Gmult

alias AesGcmDebianAll.publicOk_gcm_gmult_v8_dev := AesGcmDebianAll.V8Gmult.gmult_ok

end
end

section
open AesGcmDebianAll

theorem solution :
    publicOk "gcm_gmult_v8" (onCpu ReqPmull AesGcmDebian.gmultSpec) := by
  apply AesGcmDebianAll.publicOk_gcm_gmult_v8_dev <;> assumption

end
