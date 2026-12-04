-- Prove2me | solution 1 for ChachaPolyBoringssl.publicOk_open_family_openv_v2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-04T19:08:08.780801+00:00
-- url     : https://prove2.me/submissions/d6648834-f433-494a-8c49-e286b83714cc

import Definitions.hex_2e.hex_e4.Def_ChachaPolyBoringssl_AeadSpecV2
import Mathlib.Tactic.IntervalCases
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Mathlib.Data.List.Induction
import Definitions.hex_63.hex_11.Def_Arm64V2_Isa
import Theorems.hex_02.hex_22.Thm_UserSpace_range_of_owns
import Theorems.hex_de.hex_f3.Thm_ChachaPolyBoringssl_internalOkAll_chacha20_poly1305_openv_detached_readRun_v2
import Theorems.hex_b4.hex_02.Thm_ChachaPolyBoringssl_internalOkAll_aead_xchacha20_poly1305_openv_detached_readRun_v2
import Theorems.hex_b3.hex_69.Thm_ChachaPolyBoringssl_internalOkAll_ERR_put_error_v2
import Theorems.hex_ed.hex_38.Thm_ChachaPolyBoringssl_internalOkAll_OPENSSL_malloc_free_v2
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
theorem pointsToBytesRO_cons (a : BitVec 64) (b : BitVec 8) (bs : List (BitVec 8)) :
    (a ↦ᵣ (b :: bs)) = (a ↦₈ᵣ b) ∗ ((a + 1#64) ↦ᵣ bs) := rfl
theorem pointsToBytesRO_nil (a : BitVec 64) : (a ↦ᵣ ([] : List (BitVec 8))) = emp := rfl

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

theorem pointsToBytesRO_append (a : BitVec 64) (xs ys : List (BitVec 8)) :
    (a ↦ᵣ (xs ++ ys)) = (a ↦ᵣ xs) ∗ ((a + BitVec.ofNat 64 xs.length) ↦ᵣ ys) := by
  induction xs generalizing a with
  | nil => simp [pointsToBytesRO_nil]
  | cons x xs ih =>
    rw [List.cons_append, pointsToBytesRO_cons, pointsToBytesRO_cons, ih, sepConj_assoc]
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

namespace ChachaPolyFw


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

end ChachaPolyFw
end

section
/-! # Execution by backward chaining, and the loop rules

`Reach cpu p s Q`: from `s` the program `p` reaches a state satisfying `Q` on `cpu`. `Reach.mk` runs one fetched
instruction on an abstract state `mkS …`; `Reach.mkC` also keeps track of the loaded code.
`Reach.loop` and `Reach.loop_from` are induction on the number of iterations left. -/

set_option autoImplicit false

namespace ChachaPolyFw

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

theorem Reach.trans {cpu : V2.Cpu} {p : Program} {s : State} {M Q : State → Prop}
    (h : Reach cpu p s M) (hq : ∀ s, M s → Reach cpu p s Q) : Reach cpu p s Q := by
  obtain ⟨sf, hst2, h⟩ := h; exact Reach.steps hst2 (hq _ h)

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

/-- One instruction whose result is already stated as an equation. -/
theorem Reach.step {cpu : V2.Cpu} {p : Program} {s0 : State} {pc : BitVec 64}
    {r : BitVec 5 → BitVec 64}
    {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    {Q : State → Prop} {i : Instr} {s' : State} (hrun : s0.status = .Running)
    (hf : p.fetchMem m pc = some i)
    (he : execInstWithSvc (evalSvc p.svc) i (mkS s0 pc r sp ps m v) = s')
    (h : Reach cpu p s' Q)
    (hg : Gate cpu i := by
      first
        | exact Gate.of_has ‹CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu p (mkS s0 pc r sp ps m v) Q :=
  Reach.exec hrun hf hg (he ▸ h)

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

end ChachaPolyFw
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

namespace ChachaPolyFw

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2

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

theorem cpuOk (h : EnvOk cpu env ex) : CpuOk cpu := h.1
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

/-! ## Function addresses -/

theorem fnAddr_of {pl : Placement} {name : String} {off : Nat}
    (h : lookup name bsslAeadText.symbols = some off) :
    bsslAeadLib.fnAddr pl name = pl.base + BitVec.ofNat 64 off := by
  simp only [PlacedLib.fnAddr, lib_text, h, Option.getD_some]

end ChachaPolyFw
end

section
/-! # One lemma per integer instruction shape, on abstract states `mkS` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPolyFw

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

theorem ex_ldr64_gpr (a n : BitVec 5) (ha : a ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hr : m.canRead (r n + off) 8 = true) :
    execInstWithSvc svc (.ldr .W64 .X64 false (.gpr a) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r a (m.read64 (r n + off))) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ha, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_strb_off (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hw : m.canWrite (r n + off) 1 = true) :
    execInstWithSvc svc (.str .B8 (.gpr t) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write8 (r n + off) ((r t).truncate 8)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw, ht, hn,
    Memory.writeSized, AddrMode.baseReg]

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

theorem ex_sub_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUB (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n - imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_sub, hd, hn]

theorem ex_cmp_imm (n : BitVec 5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUBS .xzr (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp (AddWithCarry64 (r n) (~~~(imm.zeroExtend 64)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, hn]

theorem ex_movz32 (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 16) :
    execInstWithSvc svc (.moveWide .W32 .MOVZ (.gpr d) imm 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d ((imm.zeroExtend 64).truncate 32 |>.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, State.writeReg, hd]

theorem ex_orr_imm_xzr (d : BitVec 5) (hd : d ≠ 31#5) (mask : BitVec 64) :
    execInstWithSvc svc (.logicalImm .W64 .ORR (.gpr d) .xzr mask) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d mask) sp ps m v := by
  simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, hd]

theorem ex_add_shift (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    (sh : ShiftType) (amt : Nat) :
    execInstWithSvc svc (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr k) sh amt)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n + shift64 (r k) sh amt)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, awc_false_fst, hd, hn,
    hk]

theorem ex_bitfield (op : BitfieldOp) (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5)
    (immr imms : Nat) :
    execInstWithSvc svc (.bitfield .W64 op (.gpr d) (.gpr n) immr imms) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (evalBitfield .W64 op (r d) (r n) immr imms)) sp ps m v := by
  simp [execInstWithSvc, State.readReg, State.writeReg, hd, hn]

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

theorem ex_sub_shift0 (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .SUB (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n - r k)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64, awc_sub,
    hd, hn, hk]

theorem ex_add_shift0 (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n + r k)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64,
    awc_false_fst, hd, hn, hk]

theorem ex_cmp_reg (n k : BitVec 5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp (AddWithCarry64 (r n) (~~~(r k)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64, hn, hk]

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

theorem z12 (k : Nat) (hk : k < 2 ^ 12) :
    (BitVec.ofNat 12 k).zeroExtend 64 = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem sat_false {m : Memory} {F : SepProp} (h : m ⊨ ⌜False⌝ ∗ F) : False :=
  (sat_pure_sep.mp h).1

end ChachaPolyFw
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

namespace ChachaPolyFw

variable {cpu : Arm64.V2.Cpu}

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2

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

end ChachaPolyFw
end

section
/-! # Loads and stores inside owned or read-only byte lists; stack regions

* `memRegion_split`, `memRegion_merge`: stack frames.
* `Readable m a bs`: the bytes of `bs` at `a` are readable and hold `bs` (from `a ↦ₛ bs` or
  `a ↦ᵣ bs`), with `read128_of`, `read64_of`, `read32_of`, `canRead_slice`.
* `sat_write128`, `sat_write64'`: a store inside owned bytes. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPolyFw

open Arm64 Arm64.Obj

/-- The `n` little-endian bytes of `v`. -/
def leBytes {w : Nat} (n : Nat) (v : BitVec w) : List (BitVec 8) :=
  (List.range n).map fun i => v.extractLsb' (8 * i) 8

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

end ChachaPolyFw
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

namespace ChachaPolyFw

variable {cpu : Arm64.V2.Cpu}

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 VerifiedLibraries.Musl

theorem ex_blr (svc : State → State) (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64)
    (sp : BitVec 64) (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128) (n : BitVec 5)
    (hn : n ≠ 31#5) :
    execInstWithSvc svc (.blr (.gpr n)) (mkS s0 pc r sp ps m v) =
      mkS s0 (r n) (upd r 30#5 (pc + 4#64)) sp ps m v := by
  simp [execInstWithSvc, hn]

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

/-- `codeOk` (bytes below `2^48`) from runs reaching any allowed outcome; the run may use `HeapOk`
of the precondition and the lent data (`UserSpace.within`). -/
theorem codeOk_of' {α : Type} {entry : Placement → BitVec 64} {spec : V2.Cpu → LibEnv → Spec α}
    (h : ∀ (cpu : V2.Cpu) (env : LibEnv) (ex : String → Option (State → State)) (x : α) (R : SepProp)
      (s0 : State), EntryOk cpu env ex (entry env.pl) (spec cpu env) x R s0 →
        (s0.mem ⊨ UserSpace.within ((spec cpu env).pre x s0 ∗ Lent env.pl) ∗ R) →
        Reach cpu (P env.pl ex) s0 (Outcome env.pl (spec cpu env) x R s0)) :
    codeOk entry spec := by
  intro cpu env ex hE x R s0 hpc hrun hpre hal hCL
  have hw : s0.mem ⊨ UserSpace.within ((spec cpu env).pre x s0 ∗ Lent env.pl) ∗ R := by
    simpa only [UserSpace.Spec.within, withData, Lent, sepConj_assoc] using hpre
  have h2 := sat_sep_mono hw (show UserSpace.within ((spec cpu env).pre x s0 ∗ Lent env.pl) ⊢
      ((spec cpu env).pre x s0 ∗ Lent env.pl) from SepProp.entails_iff.mpr fun _ hh => hh.1)
  obtain ⟨sf, hst, ho⟩ := h cpu env ex x R s0 ⟨hE, hpc, hrun,
    Satisfies.of_eq h2 (by simp only [sepConj_assoc]),
    by simpa [State.spAligned] using hal, hCL⟩ hw
  refine ⟨sf, hst, ?_⟩
  simpa only [Outcome, UserSpace.Spec.within, SubroutineOutcome] using ho

/-- The entry address of a symbol of the block. -/
theorem fnAddr_entry {name : String} {off : Nat} (hsym : lookup name bsslAeadText.symbols = some off) :
    (fun pl => bsslAeadLib.fnAddr pl name) = fun pl => pl.base + BitVec.ofNat 64 off := by
  funext pl; exact fnAddr_of hsym

theorem internalOk_of {α : Type} {name : String} {spec : V2.Cpu → LibEnv → Spec α} (off : Nat)
    (hsym : lookup name bsslAeadText.symbols = some off)
    (hmem : name ∈ bsslAeadText.symbols.map Prod.fst)
    (h : codeOk (fun pl => pl.base + BitVec.ofNat 64 off) spec) :
    internalOk name spec :=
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

theorem memset_hook (h : HooksOk env ex) : HookSat ex "memset" cryptoMemsetSpec := h.1
theorem memmove_hook (h : HooksOk env ex) : HookSat ex "memmove" cryptoMemcpySpec := h.2.1
theorem memmoveRO_hook (h : HooksOk env ex) : HookSat ex "memmove" cryptoMemcpyROSpec := h.2.2.1

end

theorem extern_memmove : "memmove" ∈ bsslAeadText.externs := by rw [text_externs]; decide
theorem extern_memset : "memset" ∈ bsslAeadText.externs := by rw [text_externs]; decide

end ChachaPolyFw
end

section
/-! # One lemma per vector instruction shape, on abstract states `mkS`

Vector results are stated through `lo`, `hi` (the 64-bit halves), `pm` (the 64 × 64 carry-less
product) and `rev64`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPolyFw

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

end ChachaPolyFw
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
open ChachaPolyFw (P)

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
open ChachaPolyFw (P lo hi pm revD trunc64_eq_lo ext8_eq)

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
  have _ := (@ChachaPolyFw.lo, @ChachaPolyFw.hi, @ChachaPolyFw.pm, @ChachaPolyFw.revD)
  have _ := @ChachaPolyFw.trunc64_eq_lo
  have _ := @ChachaPolyFw.ext8_eq
  have _ := @ChachaPolyFw.lo_append
  have _ := @ChachaPolyFw.hi_append
  have _ := @ChachaPolyFw.hi_lo_self
  ⟨()⟩

end ChachaPolyPort
end

section
/-! # Bytes of 128-bit values: memory loads, byte reversal, SP 800-38D block conversion -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPolyPort

open Arm64 Arm64.Obj
open ChachaPolyFw (lo hi revD lo_append hi_append)

/-- Byte `j` (little-endian) of `v`. -/
abbrev byte {w : Nat} (v : BitVec w) (j : Nat) : BitVec 8 := v.extractLsb' (8 * j) 8

theorem eq_of_bytes {w : Nat} {v u : BitVec w} (h : ∀ j, 8 * j < w → byte v j = byte u j) : v = u := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have := congrArg (fun x : BitVec 8 => x.getLsbD (i % 8)) (h (i / 8) (by omega))
  simp only [byte, BitVec.getLsbD_extractLsb'] at this
  have e : 8 * (i / 8) + i % 8 = i := by omega
  simpa [show i % 8 < 8 by omega, e] using this

end ChachaPolyPort
end

section
/-! # The shared stepping library for Debian's AArch64 AES-GCM (everything)

Import this module, or the parts: `MkS` (abstract states), `Exec` (`Reach`, loop rules),
`Program` (environment, hooks, fetch through code slices), `Int` / `Vec` (instruction lemmas),
`Reloc` (relocated instructions), `Mem` (loads and stores in owned bytes), `Call` (judgments,
calls, hooks). Namespace `ChachaPolyFw` (heap and separation-logic lemmas are in `Arm64`). -/
end

section
set_option autoImplicit false
namespace ChachaPolyPubfam.Frozen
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

end ChachaPolyPubfam.Frozen
end

section
/-! # Rules shared by the error and allocation layer proofs: 32-bit memory, `ldst32` and
non-adjacent GOT relocations, a few instructions, and calls to functions that may end the process
for lack of memory. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPolyPubfam

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw VerifiedLibraries.Musl

variable {cpu : V2.Cpu}

theorem steps_cl {p : Program} {s sf : State} (h : V2.Steps V2.isa cpu p s sf)
    (hL : p.CodeLoaded s.mem) : p.CodeLoaded sf.mem := Frozen.steps_cl h p hL

/-! ## 32-bit points-to -/

def unpack32 (v : BitVec 32) : List (BitVec 8) :=
  [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8]

@[simp] theorem unpack32_length (v : BitVec 32) : (unpack32 v).length = 4 := rfl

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

end exec

/-! ## Calls to hooks that may end the process for lack of memory -/

end ChachaPolyPubfam
end

section
/-! # The bound `UserSpace.within` through separating conjunctions and the stack region

A callee's precondition is stated under `UserSpace.within`, which bounds the heap of the
precondition below `2^48`. A caller that owns the buffers inside its own `within` assertion keeps the
bound by splitting it with the conjunction (`within_split`, `within_merge`), and recovers it for a
region it has written to from the region's range (`memRegion_within`). -/

set_option autoImplicit false

namespace ChachaPolyPubfam.Arm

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

theorem within_merge (P Q : SepProp) :
    UserSpace.within P ∗ UserSpace.within Q ⊢ UserSpace.within (P ∗ Q) := by
  intro h hh
  obtain ⟨h₁, h₂, hd, rfl, ⟨hp, o1⟩, ⟨hq, o2⟩⟩ := SepProp.holds_sepConj_iff.mp hh
  exact ⟨SepProp.holds_sepConj_iff.mpr ⟨h₁, h₂, hd, rfl, hp, hq⟩, heapOk_union.mpr ⟨o1, o2⟩⟩

theorem within_elim (P : SepProp) : UserSpace.within P ⊢ P := fun _ h => h.1

theorem within_mono {P Q : SepProp} (h : P ⊢ Q) : UserSpace.within P ⊢ UserSpace.within Q :=
  fun x hx => ⟨h x hx.1, hx.2⟩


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

end ChachaPolyPubfam.Arm


/-! # Bounded assertions: the `UserSpace.within` side of a call

A callee's precondition is stated under `UserSpace.within`. `Bnd P` says every heap satisfying `P` has
all its bytes below `2^48`; it is closed under `∗` and holds for owned bytes in a `UserSpace.Range`.
`within_pre` turns `P ∗ F` and `Bnd P` into `within P ∗ F`. At a function entry, `Rng_of_within`
recovers the `Range` of an owned block from `within`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ChachaPolyPubfam.B

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw

open ChachaPolyPubfam.Arm in
/-- Every heap satisfying `P` is below `2^48`. -/
def Bnd (P : SepProp) : Prop := ∀ h : Heap, P.holds h → UserSpace.HeapOk h

theorem Bnd_sep {P Q : SepProp} (hp : Bnd P) (hq : Bnd Q) : Bnd (P ∗ Q) := by
  intro h hh
  obtain ⟨h₁, h₂, hd, rfl, hp', hq'⟩ := SepProp.holds_sepConj_iff.mp hh
  exact ChachaPolyPubfam.Arm.heapOk_union.mpr ⟨hp _ hp', hq _ hq'⟩

theorem Bnd_emp : Bnd emp := by
  intro h hh
  rw [hh]; exact ChachaPolyPubfam.Arm.heapOk_empty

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
  have := ChachaPolyPubfam.Arm.memRegion_within a n x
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
  sat_sep_mono h (ChachaPolyPubfam.Arm.within_elim X)

theorem within_split' {P Q R : SepProp} {m : Memory} (h : m ⊨ UserSpace.within (P ∗ Q) ∗ R) :
    m ⊨ UserSpace.within P ∗ UserSpace.within Q ∗ R := by
  have := sat_sep_mono h (ChachaPolyPubfam.Arm.within_split P Q)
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
  have := sat_sep_mono h (ChachaPolyPubfam.Arm.memRegion_range a n)
  rw [sepConj_assoc, sat_pure_sep] at this
  exact this.1 hn

theorem within_pure {p : Prop} {R : SepProp} {m : Memory} (h : m ⊨ UserSpace.within ⌜p⌝ ∗ R) :
    p ∧ m ⊨ R := by
  have := unwithin h
  rw [sat_pure_sep] at this
  exact this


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

end ChachaPolyPubfam.B
end

section
/-! # The `internalOk` forms of the two `_readRun` glue contracts

The published statements are `internalOkAll` with `UserSpace.within` on everything but the library
state and with the library's read-only data and weak GOT slots below `2^48` as hypotheses; these are
the weaker `internalOk` forms (the whole precondition, the lent data included, below `2^48`), which
the Part E proof uses. -/

set_option autoImplicit false
set_option maxRecDepth 100000

open ChachaPolyBoringssl ChachaPolyBoringsslV2 Arm64 Arm64.Obj

namespace ChachaPolyPubfam.RxB

open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyPubfam.Arm

/-- `subroutine_ok` for a stronger precondition (in every memory), the outcomes unchanged. -/
theorem sub_pre_mono' {α : Type} {E : V2.Ext} {cpu : V2.Cpu} {prog : Program} {pc : BitVec 64}
    {S1 S2 : Spec α} (h : V2.subroutine_ok E cpu prog pc S1)
    (hpre : ∀ x s0 R (m : Memory), (m ⊨ S2.pre x s0 ∗ R) → m ⊨ S1.pre x s0 ∗ R) (hpo : S1.post = S2.post)
    (hpa : S1.onPanic = S2.onPanic) (hex : S1.onExit = S2.onExit) (hoo : S1.onOom = S2.onOom) :
    V2.subroutine_ok E cpu prog pc S2 := by
  obtain ⟨p1, q1, a1, b1, c1⟩ := S1
  obtain ⟨p2, q2, a2, b2, c2⟩ := S2
  simp only at hpo hpa hex hoo
  subst hpo hpa hex hoo
  intro x R s0 hpc hrun hp hal
  exact h x R s0 hpc hrun (hpre _ _ _ _ hp) hal

/-- The lent read-only data and weak GOT slots lie below `2^48`. -/
theorem lent_rng {pl : Placement} {X R : SepProp} {m : Memory}
    (h : m ⊨ UserSpace.within (X ∗ roData pl ∗ weakGot pl) ∗ R) :
    (∀ d ∈ lib.data, d.readOnly = true → 0 < (lib.patchedData pl d).length →
      UserSpace.Range (pl.ρ d.sym) (lib.patchedData pl d).length) ∧
    UserSpace.Range (pl.ρ "OPENSSL_memory_alloc") 8 ∧ UserSpace.Range (pl.ρ "OPENSSL_memory_free") 8 := by
  have h1 := B.within_split' h
  have h2 : m ⊨ UserSpace.within (roData pl ∗ weakGot pl) ∗ (UserSpace.within X ∗ R) :=
    Satisfies.of_eq h1 (by ac_rfl)
  have h3 := B.within_split' h2
  refine ⟨?_, ?_, ?_⟩
  · intro d hd hro hl
    unfold roData at h3
    exact B.rng_sepAll_map _ _ _ h3 d (List.mem_filter.mpr ⟨hd, hro⟩) hl
  · have h4 : m ⊨ UserSpace.within (weakGot pl) ∗ (UserSpace.within (roData pl) ∗ UserSpace.within X ∗ R) :=
      Satisfies.of_eq h3 (by ac_rfl)
    unfold weakGot at h4
    exact B.rng_bytesRO (B.within_split' h4) (by decide)
  · have h4 : m ⊨ UserSpace.within (weakGot pl) ∗ (UserSpace.within (roData pl) ∗ UserSpace.within X ∗ R) :=
      Satisfies.of_eq h3 (by ac_rfl)
    unfold weakGot at h4
    have h5 := B.within_split' h4
    exact B.rng_bytesRO (Satisfies.of_eq h5 (by ac_rfl) :
      m ⊨ UserSpace.within (pl.ρ "OPENSSL_memory_free" ↦ᵣ zeros 8) ∗
        (UserSpace.within (pl.ρ "OPENSSL_memory_alloc" ↦ᵣ zeros 8) ∗
          (UserSpace.within (roData pl) ∗ UserSpace.within X ∗ R))) (by decide)

/-- The rearrangement: `within` of everything gives `within` of everything but the library state,
with the bounds of the lent data added to the pure part. -/
theorem rearr' {p q : Prop} {pl : Placement} {k ar io aad arg t ex L fr R : SepProp} {m : Memory}
    (hpq : p → (∀ d ∈ lib.data, d.readOnly = true → 0 < (lib.patchedData pl d).length →
      UserSpace.Range (pl.ρ d.sym) (lib.patchedData pl d).length) →
      UserSpace.Range (pl.ρ "OPENSSL_memory_alloc") 8 → UserSpace.Range (pl.ρ "OPENSSL_memory_free") 8 → q)
    (h : m ⊨ UserSpace.within ((⌜p⌝ ∗ k ∗ ar ∗ io ∗ aad ∗ arg ∗ t ∗ ex ∗ L ∗ fr) ∗ roData pl ∗ weakGot pl) ∗ R) :
    m ⊨ ((UserSpace.within (⌜q⌝ ∗ k ∗ ar ∗ io ∗ aad ∗ arg ∗ t ∗ ex ∗ fr) ∗ L) ∗ roData pl ∗ weakGot pl) ∗ R := by
  obtain ⟨hd, ha, hf⟩ := lent_rng h
  have e : ∀ P : SepProp, (⌜p⌝ ∗ P) ⊢ (⌜q⌝ ∗ P) := fun P =>
    sepConj_mono (fun x hx => ⟨hx.1, hpq hx.2 hd ha hf⟩) (Entails.refl _)
  refine sat_sep_mono h ?_
  refine Entails.trans (within_mono (Entails.trans (sepConj_mono (e _) (Entails.refl _)) (Entails.of_eq (Q :=
    ((⌜q⌝ ∗ k ∗ ar ∗ io ∗ aad ∗ arg ∗ t ∗ ex ∗ fr) ∗ L) ∗ roData pl ∗ weakGot pl) (by ac_rfl)))) ?_
  refine Entails.trans (within_split _ _) (sepConj_mono ?_ (within_elim _))
  exact Entails.trans (within_split _ _) (sepConj_mono (Entails.refl _) (within_elim _))

end ChachaPolyPubfam.RxB
/-- Bridge (internalOkAll with partial `within` ⇒ internalOk). -/
theorem ChachaPolyPubfam.rx_chacha20_poly1305 :
    internalOk glueOpenvSym (fun (_cpu : V2.Cpu) (env : LibEnv) =>
      Spec.allowOomWhen
      { pre := fun (((key, roK, tl, g), (tb, eb)) :
            (List (BitVec 8) × Bool × Nat × VecG) × Bool × List (BitVec 8)) s0 =>
          let t := if tb then g.tagBuf.length else 0
          let rs := match g.vs with
            | [v] => [(v.out, v.o.length + t + eb.length)]
            | _ => outRegions g.vs
          let ea := match g.vs with
            | [v] => v.out + BitVec.ofNat 64 (v.o.length + t)
            | _ => 0#64
          ⌜key.length = 32 ∧ 1 ≤ tl ∧ tl ≤ 16 ∧ (∀ v ∈ g.vs, v.NoAlias) ∧ g.InsideShape ∧ g.Sized ∧
            (s0.readReg64 .x2).toNat = g.vs.length ∧ (s0.readReg64 .x4).toNat = g.nonce.length ∧
            (s0.readReg64 .x6).toNat = g.tagBuf.length ∧
            (tb = true → g.roT = false ∧
              ∃ v, g.vs = [v] ∧ s0.readReg64 .x5 = v.out + BitVec.ofNat 64 v.o.length)⌝ ∗
          bytesIn roK (s0.readReg64 .x0) key ∗
          (∃∗ av : BitVec 64, wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 tl] ∗
            arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗
          iovecsPre g.vs ∗ aadPre s0 rs g.as ∗ argPre g.nonceAt s0 rs (s0.readReg64 .x3) g.nonce ∗
          bytesIn g.roT (s0.readReg64 .x5) g.tagBuf ∗ (ea ↦ₛ eb) ∗
          libState repC env g.q ∗ frame s0 (fr "chacha20_poly1305_openv_detached")
        post := fun ((key, roK, tl, g), (tb, eb)) s0 sf =>
          let t := if tb then g.tagBuf.length else 0
          let ea := match g.vs with
            | [v] => v.out + BitVec.ofNat 64 (v.o.length + t)
            | _ => 0#64
          let ct := inputs g.vs
          let pt := chacha20Encrypt key 1#32 g.nonce ct
          let tag := aeadTag key g.nonce (aadOf g.as) ct
          bytesIn roK (s0.readReg64 .x0) key ∗
          (let av := s0.mem.read64 s0.sp; wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 tl] ∗
            arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗
          aadPost g.as ∗ argPost g.nonceAt (s0.readReg64 .x3) g.nonce ∗
          bytesIn g.roT (s0.readReg64 .x5) g.tagBuf ∗ (ea ↦ₛ eb) ∗
          frame s0 (fr "chacha20_poly1305_openv_detached") ∗
          match openErrChacha tl g.nonce.length g.tagBuf.length ct.length with
          | some c =>
            ⌜sf.readReg32 .x0 = 0#32⌝ ∗ iovecsPost g.vs (g.vs.map (·.o)) ∗ libPushed repC env g.q c
          | none =>
            iovecsPost g.vs (cutLike g.vs pt) ∗
              if tag.take tl = g.tagBuf then ⌜sf.readReg32 .x0 = 1#32⌝ ∗ libState repC env g.q
              else ⌜sf.readReg32 .x0 = 0#32⌝ ∗ libPushed repC env g.q eBadDecrypt }
      (fun ((key, _, tl, g), _) _ _ => g.q = none ∧ gOpenvFails key tl g)) := by
  refine ⟨internalOkAll_chacha20_poly1305_openv_detached_readRun_v2.1, ?_⟩
  intro cpu env exts hE
  refine ChachaPolyPubfam.RxB.sub_pre_mono'
    (internalOkAll_chacha20_poly1305_openv_detached_readRun_v2.2 cpu env exts hE) ?_ rfl rfl rfl rfl
  intro x s0 R m h
  exact ChachaPolyPubfam.RxB.rearr' (fun ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ hd ha hf => ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, hd, ha, hf⟩) h

/-- Bridge (internalOkAll with partial `within` ⇒ internalOk). -/
theorem ChachaPolyPubfam.rx_aead_xchacha20_poly1305 :
    internalOk xOpenvSym (fun (_cpu : V2.Cpu) (env : LibEnv) =>
      Spec.allowOomWhen
      { pre := fun (((c, key, tl, roC, g), (tb, eb)) :
            (List (BitVec 8) × List (BitVec 8) × Nat × Bool × VecG) × Bool × List (BitVec 8)) s0 =>
          let t := if tb then g.tagBuf.length else 0
          let rs := match g.vs with
            | [v] => [(v.out, v.o.length + t + eb.length)]
            | _ => outRegions g.vs
          let ea := match g.vs with
            | [v] => v.out + BitVec.ofNat 64 (v.o.length + t)
            | _ => 0#64
          ⌜CtxOk env.pl .xchacha key tl c ∧ (∀ v ∈ g.vs, v.NoAlias) ∧ g.InsideShape ∧ g.Sized ∧
            (s0.readReg64 .x2).toNat = g.vs.length ∧ (s0.readReg64 .x4).toNat = g.nonce.length ∧
            (s0.readReg64 .x6).toNat = g.tagBuf.length ∧
            (tb = true → g.roT = false ∧
              ∃ v, g.vs = [v] ∧ s0.readReg64 .x5 = v.out + BitVec.ofNat 64 v.o.length)⌝ ∗
          bytesIn roC (s0.readReg64 .x0) c ∗
          (∃∗ av : BitVec 64, wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗
            arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗
          iovecsPre g.vs ∗ aadPre s0 rs g.as ∗ argPre g.nonceAt s0 rs (s0.readReg64 .x3) g.nonce ∗
          bytesIn g.roT (s0.readReg64 .x5) g.tagBuf ∗ (ea ↦ₛ eb) ∗
          libState repC env g.q ∗ frame s0 (fr "aead_xchacha20_poly1305_openv_detached")
        post := fun ((c, key, tl, roC, g), (tb, eb)) s0 sf =>
          let t := if tb then g.tagBuf.length else 0
          let ea := match g.vs with
            | [v] => v.out + BitVec.ofNat 64 (v.o.length + t)
            | _ => 0#64
          let ct := inputs g.vs
          let pt := Kind.stream .xchacha key g.nonce ct
          let tag := Kind.tag .xchacha key g.nonce (aadOf g.as) ct
          bytesIn roC (s0.readReg64 .x0) c ∗
          (let av := s0.mem.read64 s0.sp; wordsAt s0.sp [av, BitVec.ofNat 64 g.as.length] ∗
            arraysPre g.roI g.roA (s0.readReg64 .x1) av g.vs g.as) ∗
          aadPost g.as ∗ argPost g.nonceAt (s0.readReg64 .x3) g.nonce ∗
          bytesIn g.roT (s0.readReg64 .x5) g.tagBuf ∗ (ea ↦ₛ eb) ∗
          frame s0 (fr "aead_xchacha20_poly1305_openv_detached") ∗
          match openErr .xchacha tl g.nonce.length g.tagBuf.length ct.length with
          | some e =>
            ⌜sf.readReg32 .x0 = 0#32⌝ ∗ iovecsPost g.vs (g.vs.map (·.o)) ∗ libPushed repC env g.q e
          | none =>
            iovecsPost g.vs (cutLike g.vs pt) ∗
              if tag.take tl = g.tagBuf then ⌜sf.readReg32 .x0 = 1#32⌝ ∗ libState repC env g.q
              else ⌜sf.readReg32 .x0 = 0#32⌝ ∗ libPushed repC env g.q eBadDecrypt }
      (fun ((_, key, tl, _, g), _) _ _ => g.q = none ∧ xOpenvFails key tl g)) := by
  refine ⟨internalOkAll_aead_xchacha20_poly1305_openv_detached_readRun_v2.1, ?_⟩
  intro cpu env exts hE
  refine ChachaPolyPubfam.RxB.sub_pre_mono'
    (internalOkAll_aead_xchacha20_poly1305_openv_detached_readRun_v2.2 cpu env exts hE) ?_ rfl rfl rfl rfl
  intro x s0 R m h
  exact ChachaPolyPubfam.RxB.rearr' (fun ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ hd ha hf => ⟨a0, a1, a2, a3, a4, a5, a6, a7, hd, ha, hf⟩) h

end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw
/-! # Blueprint: the open family of the public `EVP_AEAD` API

`EVP_AEAD_CTX_open` and `EVP_AEAD_CTX_open_gather` call `EVP_AEAD_CTX_openv_detached` (text offset
`0x1e60`) with one iovec and one AAD chunk built on their own stacks; `EVP_AEAD_CTX_openv` copies the
iovec array (`MaybeInplaceArray::CopyFrom`, on the heap beyond 16 iovecs), takes the tag off the end
of the inputs (`GetAndRemoveSuffix`) and calls the method's `openv_detached` itself. Two internal
contracts of `EVP_AEAD_CTX_openv_detached`, proved once:

* `openvDetCoreSpec k`: the public contract `ctxOpenvDetachedSpec` generalised the way the glue
  contracts `..._readRun` are: with one iovec, the nonce and an AAD chunk may lie inside one run of
  caller-owned memory starting at the iovec's output: the output, then the tag when it is owned and
  adjacent, then extra bytes the caller owns and gets back unchanged (`EVP_AEAD_CTX_open`: an AD inside
  its output region, beyond the `in_len - tl` bytes the iovec covers).
* `openvDetOverlapSpec`: one iovec whose input and output overlap inside an owned buffer (`_open`,
  `_open_gather` with overlapping buffers). `EVP_AEAD_CTX_openv_detached` fails before reading the
  context, nonce, tag or AAD: `CIPHER_R_UNSUPPORTED_TAG_SIZE` beyond 320 tag bytes, else
  `CIPHER_R_OUTPUT_ALIASES_INPUT`, and zeroes the output.

Stubs: `openvDetCore_ok`, `openvDetOverlap_ok` (Part E); `openvDet_pub`, `open_pub`, `gather_pub`
(Part F); `openv_pub` (Part G). -/
/-- The ghost of the run after a single iovec's output, as in the `_readRun` contracts: whether the
tag follows the output, and the extra bytes after that, owned and passed through unchanged. -/
abbrev Extra : Type := Bool × List (BitVec 8)

/-- The tag's share of the run. -/
def Extra.tlen (g : VecG) (ex : Extra) : Nat := if ex.1 then g.tagBuf.length else 0

/-- The address of the extra bytes. -/
def Extra.at (g : VecG) (ex : Extra) : BitVec 64 :=
  match g.vs with
  | [v] => v.out + BitVec.ofNat 64 (v.o.length + Extra.tlen g ex)
  | _ => 0#64

/-- The extra bytes as owned memory. -/
def Extra.own (g : VecG) (ex : Extra) : SepProp := Extra.at g ex ↦ₛ ex.2

/-- The regions the nonce and the AAD may lie inside: the run, with one iovec; else the outputs. -/
def Extra.regions (g : VecG) (ex : Extra) : List (BitVec 64 × Nat) :=
  match g.vs with
  | [v] => [(v.out, v.o.length + Extra.tlen g ex + ex.2.length)]
  | _ => outRegions g.vs

/-- The tag is in the run only when it is owned and follows the output of a single iovec. -/
def Extra.Ok (g : VecG) (tag : BitVec 64) (ex : Extra) : Prop :=
  ex.1 = true → g.roT = false ∧ ∃ v, g.vs = [v] ∧ tag = v.out + BitVec.ofNat 64 v.o.length

end ChachaPolyPubfam.Open
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartE
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw
/-! # Part E: the code of `EVP_AEAD_CTX_openv_detached` and of the ChaCha20-Poly1305 method wrapper

Code slices (text offsets `0x1e60`, 106 words, and `0xb8`, 12 words), stepping helpers (copied from
Part A, after the ccp-api group's `ChachaPolyApi/Common.lean`), and instruction lemmas the framework
lacks. -/
/-! ## Words -/

def wW : List (BitVec 32) :=
  [0xd100c3ff#32, 0xa9027bfd#32, 0x910083fd#32, 0x3948e00a#32, 0xa94127a8#32, 0x91002000#32, 
   0xa900abe9#32, 0xf90003e8#32, 0x94000000#32, 0xa9427bfd#32, 0x9100c3ff#32, 0xd65f03c0#32]

theorem sl_W : Slice 0xb8 wW := by unfold Slice wW; decide +kernel

/-! ## Addresses and states -/
/-- The address of block offset `off`. -/
def A (pl : Placement) (off : Nat) : BitVec 64 := pl.base + BitVec.ofNat 64 off

theorem A4 (pl : Placement) (off : Nat) : A pl off + 4#64 = A pl (off + 4) := by
  unfold A; exact pc4 _ _

theorem Abr (pl : Placement) (off off' : Nat) (d : BitVec 64)
    (h : BitVec.ofNat 64 off + d = BitVec.ofNat 64 off') : A pl off + d = A pl off' := by
  unfold A; rw [BitVec.add_assoc, h]

/-- The state at block offset `off`. -/
abbrev St (pl : Placement) (s0 : State) (off : Nat) (r : BitVec 5 → BitVec 64) (sp : BitVec 64)
    (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128) : State :=
  mkS s0 (A pl off) r sp ps m v

end ChachaPolyPubfam.Open.PartE
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartE
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
theorem go (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {m : Memory} (hC : (P pl ex).CodeLoaded m) {F : Nat} {W : List (BitVec 32)} (S : Slice F W)
    (i : Nat) {off : Nat} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (ins : Instr)
    (hd : W[i]?.bind decode = some ins) {s' : State}
    (he : execInstWithSvc (evalSvc (P pl ex).svc) ins (St pl s0 off r sp ps m v) = s')
    (h : Reach cpu (P pl ex) s' Q)
    (hoff : off = F + 4 * i ∧ off % 4 = 0 ∧ off + 4 ≤ 28888 := by omega)
    (hr : bsslAeadText.relocAt? off = none := by decide +kernel)
    (hg : Gate cpu ins := by
      exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu (P pl ex) (St pl s0 off r sp ps m v) Q := by
  cases hw : W[i]? with
  | none => rw [hw] at hd; cases hd
  | some w =>
    rw [hw] at hd
    exact Reach.step hrun (fetch_slice hP hC S i off hw hoff hr hd) he h hg

theorem goC (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {m : Memory} (hC : (P pl ex).CodeLoaded m) {F : Nat} {W : List (BitVec 32)} (S : Slice F W)
    (i : Nat) {off : Nat} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (ins : Instr)
    (hd : W[i]?.bind decode = some ins) {pc' : BitVec 64} {r' : BitVec 5 → BitVec 64}
    {sp' : BitVec 64} {ps' : PState} {m' : Memory} {v' : BitVec 5 → BitVec 128}
    (he : execInstWithSvc (evalSvc (P pl ex).svc) ins (St pl s0 off r sp ps m v) =
      mkS s0 pc' r' sp' ps' m' v')
    (h : (P pl ex).CodeLoaded m' → Reach cpu (P pl ex) (mkS s0 pc' r' sp' ps' m' v') Q)
    (hoff : off = F + 4 * i ∧ off % 4 = 0 ∧ off + 4 ≤ 28888 := by omega)
    (hr : bsslAeadText.relocAt? off = none := by decide +kernel)
    (hg : Gate cpu ins := by
      exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu (P pl ex) (St pl s0 off r sp ps m v) Q := by
  cases hw : W[i]? with
  | none => rw [hw] at hd; cases hd
  | some w =>
    rw [hw] at hd
    have hf := fetch_slice hP hC S i off hw hoff hr hd
    refine Reach.mkC hrun hC hf (fun hc => ?_) hg
    unfold St at he
    rw [he] at hc ⊢
    exact h hc

/-- What the relocation at `off` is: its kind, symbol, addend and that it is not retargeted. -/
def relInfo (off : Nat) (k : RelocKind) : Option (Bool × String × Int × Bool) :=
  (bsslAeadText.relocAt? off).map fun r =>
    (decide (r.kind = k), r.sym, r.addend, (bsslAeadText.b2bNext? r).isNone)

theorem relInfo_elim {off : Nat} {k : RelocKind} {sym : String}
    (h : relInfo off k = some (true, sym, 0, true)) :
    ∃ r, bsslAeadText.relocAt? off = some r ∧ r.kind = k ∧ r.sym = sym ∧ r.addend = 0 ∧
      bsslAeadText.b2bNext? r = none := by
  unfold relInfo at h
  cases e : bsslAeadText.relocAt? off with
  | none => rw [e] at h; cases h
  | some r =>
    rw [e] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, decide_eq_true_eq,
      Option.isNone_iff_eq_none] at h
    exact ⟨r, rfl, h.1, h.2.1, h.2.2.1, h.2.2.2⟩

theorem go_bl (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {m : Memory} (hC : (P pl ex).CodeLoaded m) {F : Nat} {W : List (BitVec 32)} (S : Slice F W)
    (i : Nat) {off : Nat} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} {re : RelocEntry} {tgt : BitVec 64}
    (hre : bsslAeadText.relocAt? off = some re) (hk : re.kind = .call26)
    (hb : bsslAeadText.b2bNext? re = none) (hnw : bsslAeadText.weakRefs.contains re.sym = false)
    (htg : bsslAeadText.target pl re = tgt)
    (h : Reach cpu (P pl ex) (mkS s0 tgt (upd r 30#5 (A pl (off + 4))) sp ps m v) Q)
    (hw : W[i]? = some 0x94000000#32 := by rfl)
    (hoff : off = F + 4 * i := by omega) (hi : i < W.length := by decide) :
    Reach cpu (P pl ex) (St pl s0 off r sp ps m v) Q := by
  have hwa : bsslAeadText.wordAt off = 0x94000000#32 := by
    rw [hoff, wordAt_of_slice S i hi]
    exact (List.getElem?_eq_some_iff.mp hw).2
  have hf := fetch_bl (ex := ex) hP hC hre hk hb hnw hwa
  rw [htg] at hf
  refine Reach.step hrun hf (ex_bl _) ?_
    (Gate.of_has (cpuHas_nil cpu) (by intro b hb; simp [Arm64.V2.baseReqs] at hb) (fun rt h => by cases h))
  have e : pl.base + BitVec.ofNat 64 off + (tgt - (pl.base + BitVec.ofNat 64 off)) = tgt := by
    bv_omega
  have e2 : pl.base + BitVec.ofNat 64 off + 4#64 = A pl (off + 4) := A4 pl off
  show Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 off + (tgt - (pl.base + BitVec.ofNat 64 off)))
    (upd r 30#5 (pl.base + BitVec.ofNat 64 off + 4#64)) sp ps m v) Q
  rw [e, e2]; exact h

/-- `bl` to a function of the block at offset `o`. -/
theorem go_call (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {m : Memory} (hC : (P pl ex).CodeLoaded m) {F : Nat} {W : List (BitVec 32)} (S : Slice F W)
    (i : Nat) (off o : Nat) (sym : String) {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop}
    (hr : relInfo off .call26 = some (true, sym, 0, true))
    (hnw : bsslAeadText.weakRefs.contains sym = false)
    (hx : lookup sym bsslAeadText.symbols = some o)
    (h : Reach cpu (P pl ex) (mkS s0 (A pl o) (upd r 30#5 (A pl (off + 4))) sp ps m v) Q)
    (hw : W[i]? = some 0x94000000#32 := by rfl)
    (hoff : off = F + 4 * i := by omega) (hi : i < W.length := by decide) :
    Reach cpu (P pl ex) (St pl s0 off r sp ps m v) Q := by
  obtain ⟨re, e, hk, hs, ha, hb⟩ := relInfo_elim hr
  exact go_bl hP hrun hC S i e hk hb (by rw [hs]; exact hnw) (target_symbol hs ha hx) h hw hoff hi

/-- `bl` to an external function. -/
theorem go_hook (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {m : Memory} (hC : (P pl ex).CodeLoaded m) {F : Nat} {W : List (BitVec 32)} (S : Slice F W)
    (i : Nat) (off : Nat) (sym : String) {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop}
    (hr : relInfo off .call26 = some (true, sym, 0, true))
    (hnw : bsslAeadText.weakRefs.contains sym = false)
    (hx : lookup sym bsslAeadText.symbols = none)
    (h : Reach cpu (P pl ex) (mkS s0 (pl.ρ sym) (upd r 30#5 (A pl (off + 4))) sp ps m v) Q)
    (hw : W[i]? = some 0x94000000#32 := by rfl)
    (hoff : off = F + 4 * i := by omega) (hi : i < W.length := by decide) :
    Reach cpu (P pl ex) (St pl s0 off r sp ps m v) Q := by
  obtain ⟨re, e, hk, hs, ha, hb⟩ := relInfo_elim hr
  exact go_bl hP hrun hC S i e hk hb (by rw [hs]; exact hnw) (target_extern hs ha hx) h hw hoff hi

theorem reloc_some {off : Nat} (h : (bsslAeadText.relocAt? off).isSome = true) :
    ∃ r, bsslAeadText.relocAt? off = some r := Option.isSome_iff_exists.mp h

/-- An `adrp xN; add xN, :lo12:` pair whose value is not used. -/
theorem go_adrp (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {m : Memory} (hC : (P pl ex).CodeLoaded m) {F : Nat} {W : List (BitVec 32)} (S : Slice F W)
    (i : Nat) (off : Nat) (n : BitVec 5) {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} {w1 w2 : BitVec 32}
    (h1 : (bsslAeadText.relocAt? off).isSome = true)
    (h2 : (bsslAeadText.relocAt? (off + 4)).isSome = true)
    (hg : bsslAeadText.relaxableAt off = true)
    (h : ∀ t : BitVec 64, Reach cpu (P pl ex) (St pl s0 (off + 8) (upd r n t) sp ps m v) Q)
    (hw1 : W[i]? = some w1 := by rfl) (hw2 : W[i + 1]? = some w2 := by rfl)
    (hrd : w1.extractLsb' 0 5 = n := by decide)
    (hoff : off = F + 4 * i := by omega) :
    Reach cpu (P pl ex) (St pl s0 off r sp ps m v) Q := by
  obtain ⟨r1, e1⟩ := reloc_some h1
  obtain ⟨r2, e2⟩ := reloc_some h2
  obtain ⟨hi1, hv1⟩ := List.getElem?_eq_some_iff.mp hw1
  obtain ⟨hi2, hv2⟩ := List.getElem?_eq_some_iff.mp hw2
  have a1 : bsslAeadText.wordAt off = w1 := by rw [hoff, wordAt_of_slice S i hi1, hv1]
  have a2 : bsslAeadText.wordAt (off + 4) = w2 := by
    rw [show off + 4 = F + 4 * (i + 1) by omega, wordAt_of_slice S (i + 1) hi2, hv2]
  exact adrp_add hP e1 e2 hg a1 a2 hrd hrun hC (h _)

theorem start {s0 : State} {off : Nat} (h : s0.pc = pl.base + BitVec.ofNat 64 off) :
    s0 = St pl s0 off s0.regs.regs s0.sp s0.pstate s0.mem s0.vregs.regs := by
  unfold St A
  rw [← h]; exact (mkS_self s0).symm

end ChachaPolyPubfam.Open.PartE
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartE
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
/-! ## Instructions -/
theorem ex_sub_sp (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUB .sp .sp imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r (sp - imm.zeroExtend 64) ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_sub]

theorem ex_add_sp (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .ADD .sp .sp imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r (sp + imm.zeroExtend 64) ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_false_fst]

theorem ex_movn (d : BitVec 5) (hd : d ≠ 31#5) :
    execInstWithSvc svc (.moveWide .W64 .MOVN (.gpr d) 0#16 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (-1#64)) sp ps m v := by
  simp [execInstWithSvc, execMoveWide, State.writeReg, hd]

theorem ex_ldr64_post (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (_htn : t ≠ n)
    (off : BitVec 64) (hr : m.canRead (r n) 8 = true) :
    execInstWithSvc svc (.ldr .W64 .X64 false (.gpr t) (.PostIndex (.gpr n) off))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd (upd r n (r n + off)) t (m.read64 (r n))) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ht, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_ldur64 (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hr : m.canRead (r n + off) 8 = true) :
    execInstWithSvc svc (.ldr .W64 .X64 false (.gpr t) (.UnscaledOffset (.gpr n) off))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r t (m.read64 (r n + off))) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ht, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_subs_shift0 (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .SUBS (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n - r k)) sp (AddWithCarry64 (r n) (~~~(r k)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64, awc_sub,
    hd, hn, hk]

theorem ex_subs_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUBS (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n - imm.zeroExtend 64)) sp
        (AddWithCarry64 (r n) (~~~(imm.zeroExtend 64)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_sub, hd, hn]

theorem ex_mov_wzr (d : BitVec 5) (hd : d ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W32 .ORR (.gpr d) .xzr .xzr .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d 0#64) sp ps m v := by
  simp [execInstWithSvc, execLogicalShift, evalLogical, State.readReg, State.writeReg, shiftVal,
    shift32, State.readReg32, hd]

theorem ex_cbz32 (t : BitVec 5) (ht : t ≠ 31#5) (off : BitVec 64) :
    execInstWithSvc svc (.cbz .W32 false (.gpr t) off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if (r t).truncate 32 = 0#32 then pc + off else pc + 4#64) r sp ps m v := by
  by_cases h : (r t).truncate 32 = 0#32
  · simp [execInstWithSvc, State.readReg, State.readReg32, ht, h]
  · simp [execInstWithSvc, State.readReg, State.readReg32, ht, h]
    intro e; exfalso; apply h
    have := congrArg (BitVec.setWidth 32) e
    simpa using this

theorem ex_ldrb_off (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hr : m.canRead (r n + off) 1 = true) :
    execInstWithSvc svc (.ldr .W32 .B8 false (.gpr t) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r t ((m.read8 (r n + off)).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ht, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_mov32 (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W32 .ORR (.gpr d) .xzr (.gpr n) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (((r n).truncate 32).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, execLogicalShift, evalLogical, State.readReg, State.writeReg, shiftVal,
    shift32, State.readReg32, hd, hn]

theorem ex_cbnz (t : BitVec 5) (ht : t ≠ 31#5) (off : BitVec 64) :
    execInstWithSvc svc (.cbz .W64 true (.gpr t) off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if r t = 0#64 then pc + 4#64 else pc + off) r sp ps m v := by
  by_cases h : r t = 0#64 <;> simp [execInstWithSvc, State.readReg, ht, h]

end ChachaPolyPubfam.Open.PartE
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartE
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}

theorem lsl3' (y x : BitVec 64) : evalBitfield .W64 .UBFM y x 61 60 = x <<< 3 := by
  simp [evalBitfield]
  intro h; exact absurd h (by decide)

theorem lsl4' (y x : BitVec 64) : evalBitfield .W64 .UBFM y x 60 59 = x <<< 4 := by
  simp [evalBitfield]
  intro h; exact absurd h (by decide)

/-! ## Flags -/
theorem cc_sub (x y : BitVec 64) :
    ConditionHolds .CC (AddWithCarry64 x (~~~y) true).2 = decide (x.toNat < y.toNat) := by
  simp only [ConditionHolds, c_eq]
  by_cases h : y.toNat ≤ x.toNat
  · simp [h]; try omega
  · simp [h]; try omega

theorem eq_sub (x y : BitVec 64) :
    ConditionHolds .EQ (AddWithCarry64 x (~~~y) true).2 = decide (x = y) := by
  simp only [ConditionHolds, res_eq]

theorem ne_sub (x y : BitVec 64) :
    ConditionHolds .NE (AddWithCarry64 x (~~~y) true).2 = decide (x ≠ y) := ne_cmp x y

theorem ls_sub (x y : BitVec 64) :
    ConditionHolds .LS (AddWithCarry64 x (~~~y) true).2 = decide (x.toNat ≤ y.toNat) := by
  have := hi_cmp x y
  simp only [ConditionHolds] at this ⊢
  rw [this]
  by_cases h : y.toNat < x.toNat
  · simp [h]; try omega
  · simp [h]; try omega

/-! ## Symbols -/

end ChachaPolyPubfam.Open.PartE
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartE
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw
/-! # Part E: the front checks of `EVP_AEAD_CTX_openv_detached`

The two `IsValid` loops (the iovec input lengths and the AAD lengths add up to less than `2^64`) and
the alias loop over the iovecs (adapted from Part A). They only read memory. -/
/-- The registers outside `S` are those of `r0`. -/
def KeepX (S : List (BitVec 5)) (r r0 : BitVec 5 → BitVec 64) : Prop := ∀ k, k ∉ S → r k = r0 k

theorem KeepX.refl (S : List (BitVec 5)) (r : BitVec 5 → BitVec 64) : KeepX S r r := fun _ _ => rfl

theorem KeepX.upd' {S : List (BitVec 5)} {r r0 : BitVec 5 → BitVec 64} {a : BitVec 5} (x : BitVec 64)
    (ha : a ∈ S) (h : KeepX S r r0) : KeepX S (upd r a x) r0 := by
  intro k hk
  have : k ≠ a := fun e => hk (e ▸ ha)
  simp only [upd, this, if_false]
  exact h k hk

theorem sum_take_le (l : List Nat) (i : Nat) : (l.take i).sum ≤ l.sum := by
  have := congrArg List.sum (List.take_append_drop i l)
  rw [List.sum_append] at this
  omega

theorem sum_take_succ' (l : List Nat) (i : Nat) (hi : i < l.length) :
    (l.take (i + 1)).sum = (l.take i).sum + l[i] := by
  rw [List.take_succ_eq_append_getElem hi, List.sum_append]
  simp

theorem neg1_sub (S L : Nat) :
    -1#64 - BitVec.ofNat 64 S - BitVec.ofNat 64 L = -1#64 - BitVec.ofNat 64 (S + L) := by
  rw [BitVec.ofNat_add]
  generalize BitVec.ofNat 64 S = a
  generalize BitVec.ofNat 64 L = b
  bv_omega

theorem neg1_toNat (S : Nat) (h : S < 2 ^ 64) : (-1#64 - BitVec.ofNat 64 S).toNat = 2 ^ 64 - 1 - S := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  have : (-1#64 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
  rw [this]
  omega

theorem ofNat_toNat_lt (x : Nat) (h : x < 2 ^ 64) : (BitVec.ofNat 64 x).toNat = x := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem ofNat_mul_sub (j k : Nat) (h : k * (j + 1) < 2 ^ 64) (hk : k < 2 ^ 12) :
    BitVec.ofNat 64 (k * (j + 1)) - (BitVec.ofNat 12 k).zeroExtend 64 = BitVec.ofNat 64 (k * j) := by
  rw [z12 k hk]
  have e : k * (j + 1) = k * j + k := Nat.mul_succ k j
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, ofNat_toNat_lt _ h, ofNat_toNat_lt k (by omega), ofNat_toNat_lt _ (by omega)]
  omega

theorem ofNat_ne_k (j k : Nat) (h : k * (j + 1) < 2 ^ 64) (hk : k < 2 ^ 12) (hk0 : 0 < k) :
    (BitVec.ofNat 64 (k * (j + 1)) ≠ (BitVec.ofNat 12 k).zeroExtend 64) ↔ j ≠ 0 := by
  rw [z12 k hk]
  constructor
  · intro hne hj; apply hne; rw [hj]; simp
  · intro hj he
    have := congrArg BitVec.toNat he
    rw [ofNat_toNat_lt _ h, ofNat_toNat_lt _ (by omega)] at this
    rw [Nat.mul_succ] at this
    have : k * j = 0 := by omega
    rcases Nat.mul_eq_zero.mp this with h1 | h1 <;> omega

end ChachaPolyPubfam.Open.PartE
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartE
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
/-! ## `IsValid(iovecs)` (indices 9–17) -/

/-! ## `IsValid(aadvecs)` (indices 18–27) -/

/-! ## The tag length check (indices 28–29) -/

/-! ## The alias loop (indices 62–78) -/
/-- The code's alias test on one iovec `(out, in, len)`. -/
def AliasB (e : BitVec 64 × BitVec 64 × BitVec 64) : Bool :=
  decide (e.2.1 ≠ e.1 ∧ ¬ (e.2.2 + e.2.1).toNat ≤ e.1.toNat ∧ ¬ (e.2.2 + e.1).toNat ≤ e.2.1.toNat)

theorem addr_m16 (iv : BitVec 64) (a : Nat) :
    iv + BitVec.ofNat 64 (a + 16) + 0xfffffffffffffff0#64 = iv + BitVec.ofNat 64 a := by
  rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc,
    show BitVec.ofNat 64 16 + 0xfffffffffffffff0#64 = 0#64 from by decide, BitVec.add_zero]

theorem addr_p8 (iv : BitVec 64) (a : Nat) :
    iv + BitVec.ofNat 64 a + 8#64 = iv + BitVec.ofNat 64 (a + 8) := by
  rw [BitVec.ofNat_add, BitVec.add_assoc]

theorem any_false_of {es : List (BitVec 64 × BitVec 64 × BitVec 64)}
    (h : ∀ k (hk : k < es.length), AliasB es[k] = false) : es.any AliasB = false := by
  rw [List.any_eq_false]
  intro x hx
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hx
  simp [h k hk]

theorem any_true_of {es : List (BitVec 64 × BitVec 64 × BitVec 64)} (k : Nat) (hk : k < es.length)
    (h : AliasB es[k] = true) : es.any AliasB = true := by
  rw [List.any_eq_true]
  exact ⟨es[k], List.getElem_mem hk, h⟩

abbrev AHyp (m : Memory) (iv : BitVec 64) (es : List (BitVec 64 × BitVec 64 × BitVec 64)) : Prop :=
  ∀ i (hi : i < es.length),
      m.canRead (iv + BitVec.ofNat 64 (24 * i)) 8 = true ∧
      m.canRead (iv + BitVec.ofNat 64 (24 * i + 8)) 8 = true ∧
      m.canRead (iv + BitVec.ofNat 64 (24 * i + 16)) 8 = true ∧
      m.read64 (iv + BitVec.ofNat 64 (24 * i)) = es[i].1 ∧
      m.read64 (iv + BitVec.ofNat 64 (24 * i + 8)) = es[i].2.1 ∧
      m.read64 (iv + BitVec.ofNat 64 (24 * i + 16)) = es[i].2.2

end ChachaPolyPubfam.Open.PartE
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartE
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw VerifiedLibraries.Musl
/-! # Part E: shared pieces of `EVP_AEAD_CTX_openv_detached`'s proof

Separation-logic and reading helpers and the calls `ERR_put_error` and `memset` (copied from Part A),
the prologue (indices 0–8) and the epilogue (57–61). -/
/-! ## Copied helpers -/
theorem sat_left {m : Memory} {P Q : SepProp} (h : m ⊨ P ∗ Q) : m ⊨ P := by
  obtain ⟨hh, hp, hm⟩ := h
  obtain ⟨h1, h2, hd, rfl, a, _⟩ := SepProp.holds_sepConj_iff.mp hp
  exact ⟨h1, a, Heap.Matches.of_union_left hm⟩

theorem sat_right {m : Memory} {P Q : SepProp} (h : m ⊨ P ∗ Q) : m ⊨ Q :=
  sat_left (Satisfies.of_eq h (sepConj_comm _ _))

theorem leN_length (n v : Nat) : (leN n v).length = n := by simp [leN]

theorem leN8_byte (v : BitVec 64) (j : Nat) (hj : j < 8) :
    (leN 8 v.toNat)[j]'(by rw [leN_length]; exact hj) = v.extractLsb' (8 * j) 8 := by
  simp only [leN, List.getElem_map, List.getElem_range]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, pow_mul]
  norm_num

theorem read64_leN {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 8 ≤ bs.length) (v : BitVec 64)
    (hb : (bs.drop off).take 8 = leN 8 v.toNat) :
    m.read64 (a + BitVec.ofNat 64 off) = v := by
  apply ChachaPolyPort.eq_of_bytes
  intro j hj
  have hj' : j < 8 := by omega
  show (m.read64 (a + BitVec.ofNat 64 off)).extractLsb' (8 * j) 8 = v.extractLsb' (8 * j) 8
  rw [read64_of h off hn j hj', ← leN8_byte v j hj']
  have h1 : ((bs.drop off).take 8)[j]? = some (bs[off + j]'(by omega)) := by
    rw [List.getElem?_take, if_pos hj', List.getElem?_drop, List.getElem?_eq_getElem]
  rw [hb, List.getElem?_eq_getElem (by rw [leN_length]; exact hj')] at h1
  exact (Option.some.inj h1).symm

theorem canRead_at {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off n : Nat) (hn : off + n ≤ bs.length) : m.canRead (a + BitVec.ofNat 64 off) n = true :=
  canRead_slice h off n hn

theorem align_sub (x : BitVec 64) (k : Nat) (hk : 16 ∣ k) (hk2 : k < 2 ^ 64)
    (h : x &&& 0b1111#64 = 0#64) : (x - BitVec.ofNat 64 k) &&& 0b1111#64 = 0#64 := by
  have e : ∀ y : BitVec 64, y &&& 0b1111#64 = 0#64 ↔ y.toNat % 16 = 0 := by
    intro y
    rw [← BitVec.toNat_inj, BitVec.toNat_and]
    have : (0b1111#64 : BitVec 64).toNat = 2 ^ 4 - 1 := by decide
    rw [this, Nat.and_two_pow_sub_one_eq_mod]
    simp
  rw [e] at h ⊢
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk2]
  have := x.isLt
  omega

theorem mkS_of_ret {p : Program} {r : BitVec 5 → BitVec 64} {sp : BitVec 64}
    {v : BitVec 5 → BitVec 128} {sf : State} (h : Ret p r sp v sf) {pc : BitVec 64}
    (hpc : r 30#5 = pc) : mkS sf pc sf.regs.regs sp sf.pstate sf.mem sf.vregs.regs = sf := by
  conv => rhs; rw [← mkS_self sf]
  rw [h.pc, h.sp, hpc]

theorem unpack64_zero : unpack64 0#64 = zeros 8 := by decide

end ChachaPolyPubfam.Open.PartE
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartE
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw VerifiedLibraries.Musl
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
/-! ## Calls -/
/-- A call of `ERR_put_error` (at `0x14bc`) with `w0 = 30`. -/
theorem call_put {env : LibEnv} (hE : EnvOk cpu env ex) (q : ErrQ) (e : BitVec 32)
    {sb : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (F : SepProp)
    (hrun : sb.status = .Running) (hal : sp &&& 0b1111#64 = 0#64)
    (hC : (P env.pl ex).CodeLoaded m)
    (h0 : (r 0#5).truncate 32 = 30#32)
    (he : (((r 0#5).truncate 32 <<< 24) ||| ((r 2#5).truncate 32 &&& 0xfff#32)) = e)
    (hm : m ⊨ libState repC env q ∗ memRegion (sp - 4256#64) 4256 ∗ Lent env.pl ∗ F)
    (hcont : ∀ sf : State, Ret (P env.pl ex) r sp v sf →
      (sf.mem ⊨ libPushed repC env q e ∗ memRegion (sp - 4256#64) 4256 ∗ Lent env.pl ∗ F) →
      Reach cpu (P env.pl ex) sf Q)
    (hoom : q = none → ∀ sf : State, sf.status = .OutOfMemory → (sf.mem ⊨ F) → Q sf) :
    Reach cpu (P env.pl ex) (mkS sb (A env.pl 0x14bc) r sp ps m v) Q := by
  have hok := ChachaPolyBoringssl.internalOkAll_ERR_put_error_v2.2 cpu env ex hE
  have hfn : lib.fnAddr env.pl "ERR_put_error" = A env.pl 0x14bc := by
    exact fnAddr_of (by unfold bsslAeadText; decide +kernel)
  replace hok : V2.subroutine_ok V2.isa cpu (P env.pl ex) (A env.pl 0x14bc)
      (withData env.pl (putErrorSpec (fr "ERR_put_error") repC cpu env)) := by
    rw [← hfn]; exact hok
  have hr0 : (mkS sb (A env.pl 0x14bc) r sp ps m v).readReg32 .x0 = 30#32 := h0
  have hr2 : (mkS sb (A env.pl 0x14bc) r sp ps m v).readReg32 .x2 = (r 2#5).truncate 32 := rfl
  have hfr : fr "ERR_put_error" = 4256 := rfl
  refine call_entry_gen (withData env.pl (putErrorSpec (fr "ERR_put_error") repC cpu env)) q hok
    (SepProp.emp ∗ F) hrun hal hC
    (fun sf h => ChachaPolyPubfam.steps_cl h hC) ?_ ?_ ?_
  · refine Satisfies.of_eq (P := ⌜(mkS sb (A env.pl 0x14bc) r sp ps m v).readReg32 .x0 ≠ 2#32 ∨
        (mkS sb (A env.pl 0x14bc) r sp ps m v).readReg32 .x2 ≠ 0#32⌝ ∗
        (libState repC env q ∗ memRegion (sp - 4256#64) 4256 ∗ Lent env.pl ∗ F)) ?_ ?_
    · rw [sat_pure_sep]
      exact ⟨Or.inl (by rw [hr0]; decide), hm⟩
    · simp only [withData, putErrorSpec, Spec.allowOomWhen, hfr, frame, stackFrame, mkS_sp, Lent,
        sepConj_assoc, emp_sepConj]
  · intro sf hret hpost
    refine hcont sf hret (Satisfies.of_eq hpost ?_)
    have hp : packOf (mkS sb (A env.pl 0x14bc) r sp ps m v) = e := by
      unfold packOf; rw [hr0, hr2, ← he, h0]
    simp only [withData, putErrorSpec, Spec.allowOomWhen, hfr, hp, frame, stackFrame, mkS_sp, Lent,
      sepConj_assoc, emp_sepConj]
  · intro sf hout hst
    rcases hout with ⟨⟨_, _, hr⟩, _⟩ | ⟨hs, _⟩ | ⟨c, hs, _⟩ | ⟨hs, ho⟩
    · exact absurd hr hst
    · rename_i h
      exact (sat_pure_sep.mp (show sf.mem ⊨ ⌜False⌝ ∗ (SepProp.emp ∗ F) from h)).1.elim
    · rename_i h
      exact (sat_pure_sep.mp (show sf.mem ⊨ ⌜False⌝ ∗ (SepProp.emp ∗ F) from h)).1.elim
    · have ho' : sf.mem ⊨ ⌜q = none⌝ ∗ (SepProp.emp ∗ F) := ho
      rw [sat_pure_sep, emp_sepConj] at ho'
      exact hoom ho'.1 sf hs ho'.2

/-- A call of `memset(p, 0, n)` at the hook's address. -/
theorem call_memset {env : LibEnv} (hE : EnvOk cpu env ex) (p : BitVec 64) (n : Nat)
    {sb : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (F : SepProp)
    (hrun : sb.status = .Running) (hal : sp &&& 0b1111#64 = 0#64)
    (hC : (P env.pl ex).CodeLoaded m)
    (h0 : r 0#5 = p) (h1 : r 1#5 = 0#64) (h2 : (r 2#5).toNat = n)
    (hm : m ⊨ memRegion p n ∗ memRegion (sp - 4096#64) 4096 ∗ F)
    (hcont : ∀ sf : State, Ret (P env.pl ex) r sp v sf →
      (sf.mem ⊨ (p ↦ₛ zeros n) ∗ memRegion (sp - 4096#64) 4096 ∗ F) →
      Reach cpu (P env.pl ex) sf Q) :
    Reach cpu (P env.pl ex) (mkS sb (env.pl.ρ "memset") r sp ps m v) Q := by
  refine hook_entry (linkOk hE) extern_memset cryptoMemsetSpec (p, 0#8, n)
    (memset_hook (hooksOk hE)) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) rfl F
    hrun hal hC ?_ ?_
  · simp only [cryptoMemsetSpec, cExtern, ProofLib.stackAt, externStack, mkS_sp]
    rw [sepConj_assoc, sat_pure_sep]
    refine ⟨⟨?_, ?_, ?_⟩, Satisfies.of_eq hm (by simp only [sepConj_assoc])⟩
    · show r 0#5 = p; exact h0
    · show ((r 1#5).truncate 32).truncate 8 = 0#8; rw [h1]; rfl
    · show (r 2#5).toNat = n; exact h2
  · intro sf hret hpost
    refine hcont sf hret ?_
    simp only [cryptoMemsetSpec, cExtern, ProofLib.stackAt, externStack, mkS_sp] at hpost
    have h' : sf.mem ⊨ ⌜sf.readReg64 .x0 = p⌝ ∗ ((p ↦ₛ List.replicate n 0#8) ∗
        memRegion (sp - 4096#64) 4096 ∗ F) := Satisfies.of_eq hpost (by simp only [sepConj_assoc])
    rw [sat_pure_sep] at h'
    exact h'.2

/-! ## Saved registers -/
/-! ## Saved registers -/

/-- Write a pair of cells. -/
theorem stp_sat {m : Memory} {a u w x y : BitVec 64} {F : SepProp}
    (hs : m ⊨ (a ↦₆₄ u) ∗ ((a + 8#64) ↦₆₄ w) ∗ F) :
    m.canWrite a 8 = true ∧ m.canWrite (a + 8#64) 8 = true ∧
    ((m.write64 a x).write64 (a + 8#64) y ⊨ (a ↦₆₄ x) ∗ ((a + 8#64) ↦₆₄ y) ∗ F) := by
  have w1 := (sat64_read hs).2.2
  have hs' : m ⊨ ((a + 8#64) ↦₆₄ w) ∗ ((a ↦₆₄ u) ∗ F) := Satisfies.of_eq hs (by ac_rfl)
  have w2 := (sat64_read hs').2.2
  have m1 := sat64_write hs x
  have m1' : m.write64 a x ⊨ ((a + 8#64) ↦₆₄ w) ∗ ((a ↦₆₄ x) ∗ F) := Satisfies.of_eq m1 (by ac_rfl)
  have m2 := sat64_write m1' y
  exact ⟨w1, w2, Satisfies.of_eq m2 (by ac_rfl)⟩

theorem ofNat24 (x : BitVec 64) : (x + x <<< 1) <<< 3 = BitVec.ofNat 64 (24 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

theorem pop2 {m : Memory} {a v w : BitVec 64} {F : SepProp}
    (hm : m ⊨ (a ↦₆₄ v) ∗ ((a + 8#64) ↦₆₄ w) ∗ F) :
    m.read64 a = v ∧ m.canRead a 8 = true ∧ m.read64 (a + 8#64) = w ∧
      m.canRead (a + 8#64) 8 = true := by
  have h' : m ⊨ ((a + 8#64) ↦₆₄ w) ∗ ((a ↦₆₄ v) ∗ F) := Satisfies.of_eq hm (by ac_rfl)
  exact ⟨(sat64_read hm).1, (sat64_read hm).2.1, (sat64_read h').1, (sat64_read h').2.1⟩

end ChachaPolyPubfam.Open.PartE
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartE
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw VerifiedLibraries.Musl
variable {cpu : V2.Cpu} {ex : String → Option (State → State)}
/-! # Part E: the zeroing path of `EVP_AEAD_CTX_openv_detached` (indices 44–56)

For each iovec with a nonzero length, `memset(out, 0, len)`; then `w0 := 0`. The outputs are given as the
list `zs` of (address, length) and owned as regions. -/
/-- The output regions before. -/
def ZPre (zs : List (BitVec 64 × Nat)) : SepProp := sepAll (zs.map fun z => memRegion z.1 z.2)

/-- The output regions zeroed. -/
def ZPost (zs : List (BitVec 64 × Nat)) : SepProp := sepAll (zs.map fun z => z.1 ↦ₛ zeros z.2)

theorem sepAll_cons2 (p : SepProp) (ps : List SepProp) : sepAll (p :: ps) = p ∗ sepAll ps := by
  cases ps with
  | nil => simp only [sepAll]; rw [sepConj_emp]
  | cons q qs => rfl

theorem sepAll_append (l1 l2 : List SepProp) : sepAll (l1 ++ l2) = sepAll l1 ∗ sepAll l2 := by
  induction l1 with
  | nil => simp only [List.nil_append, sepAll]; rw [emp_sepConj]
  | cons p ps ih => rw [List.cons_append, sepAll_cons2, sepAll_cons2, ih, sepConj_assoc]

theorem zpre_drop (zs : List (BitVec 64 × Nat)) (i : Nat) (hi : i < zs.length) :
    ZPre (zs.drop i) = memRegion zs[i].1 zs[i].2 ∗ ZPre (zs.drop (i + 1)) := by
  unfold ZPre
  rw [List.drop_eq_getElem_cons hi, List.map_cons, sepAll_cons2]

theorem zpost_take (zs : List (BitVec 64 × Nat)) (i : Nat) (hi : i < zs.length) :
    ZPost (zs.take (i + 1)) = ZPost (zs.take i) ∗ (zs[i].1 ↦ₛ zeros zs[i].2) := by
  unfold ZPost
  rw [List.take_succ_eq_append_getElem hi, List.map_append, sepAll_append]
  simp only [List.map_cons, List.map_nil, sepAll]

theorem region0 {m : Memory} {a : BitVec 64} {F : SepProp} (h : m ⊨ memRegion a 0 ∗ F) :
    m ⊨ (a ↦ₛ zeros 0) ∗ F := by
  obtain ⟨bs, hl, h⟩ := sat_region_bytes (by omega) h
  rw [List.length_eq_zero_iff.mp hl] at h
  exact h

/-- Vector registers `8`–`15` (low halves) as in `v0`. -/
def VK (v v0 : BitVec 5 → BitVec 128) : Prop :=
  ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 → (v k).truncate 64 = (v0 k).truncate 64

theorem VK.refl (v : BitVec 5 → BitVec 128) : VK v v := fun _ _ _ => rfl

theorem VK.trans {v1 v2 v3 : BitVec 5 → BitVec 128} (h1 : VK v1 v2) (h2 : VK v2 v3) : VK v1 v3 :=
  fun k a b => (h1 k a b).trans (h2 k a b)

theorem VK.of_ret {p : Program} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {v : BitVec 5 → BitVec 128}
    {sf : State} (h : Ret p r sp v sf) : VK sf.vregs.regs v :=
  fun k a b => h.vkept k a b

/-- What the iovec array gives at every memory satisfying the frame `F`. -/
def ZReads (F : SepProp) (iv : BitVec 64) (zs : List (BitVec 64 × Nat)) : Prop :=
  ∀ (M : Memory) (X : SepProp), (M ⊨ X ∗ F) → ∀ i (hi : i < zs.length),
    M.canRead (iv + BitVec.ofNat 64 (24 * i)) 8 = true ∧
    M.read64 (iv + BitVec.ofNat 64 (24 * i)) = zs[i].1 ∧
    M.canRead (iv + BitVec.ofNat 64 (24 * i + 16)) 8 = true ∧
    M.read64 (iv + BitVec.ofNat 64 (24 * i + 16)) = BitVec.ofNat 64 zs[i].2

/-- The rest owned beside the iovec outputs: `memset`'s stack. -/
abbrev ZT (S : BitVec 64) : SepProp :=
  memRegion (S - 4096#64) 4096

/-! # Part E: the error exits of `EVP_AEAD_CTX_openv_detached`'s checks

`UNSUPPORTED_TAG_SIZE` (index 30), `TOO_LARGE` (index 37) and `OUTPUT_ALIASES_INPUT` (index 79) set
up `ERR_put_error(30, 0, reason, file, line)` and call it at index 43; the zeroing path follows at
index 44. -/

end ChachaPolyPubfam.Open.PartE
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartE
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw
/-! # Part E: facts for `openvDetOverlapSpec`

Reading the iovec, the AAD chunk and the stack word; the code's alias test on the overlapping iovec;
cutting the owned buffer into the output region and the rest, and joining it back zeroed (adapted
from Part A). -/
theorem leN8_mod (x : Nat) : leN 8 x = leN 8 (x % 2 ^ 64) := by
  simp only [leN, List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.map_append, List.cons_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega)

theorem leN8_ofNat (x : Nat) : leN 8 (BitVec.ofNat 64 x).toNat = leN 8 x := by
  rw [BitVec.toNat_ofNat, ← leN8_mod]

theorem take8_0 (a b : List (BitVec 8)) (ha : a.length = 8) : ((a ++ b).drop 0).take 8 = a := by
  rw [List.drop_zero, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

theorem take8_8 (a b c : List (BitVec 8)) (ha : a.length = 8) (hb : b.length = 8) :
    ((a ++ b ++ c).drop 8).take 8 = b := by
  rw [List.append_assoc, List.drop_left' ha, List.take_append_of_le_length (by omega),
    List.take_of_length_le (by omega)]

theorem take8_16 (a b c : List (BitVec 8)) (ha : a.length = 8) (hb : b.length = 8)
    (hc : c.length = 8) : ((a ++ b ++ c).drop 16).take 8 = c := by
  rw [List.drop_append_of_le_length (by simp; omega)]
  · simp [ha, hb, List.take_of_length_le, hc]

theorem take8_8' (a b : List (BitVec 8)) (ha : a.length = 8) (hb : b.length = 8) :
    ((a ++ b).drop 8).take 8 = b := by
  rw [List.drop_left' ha, List.take_of_length_le (by omega)]

/-- The code's alias test holds for the overlapping iovec. -/
theorem ov_alias (out inp : BitVec 64) (n : Nat) (hne : inp ≠ out) (hm : RangesMeet inp out n)
    (h1 : inp.toNat + n < 2 ^ 64) (h2 : out.toNat + n < 2 ^ 64) :
    AliasB (out, inp, BitVec.ofNat 64 n) = true := by
  unfold AliasB RangesMeet at *
  have e1 : (BitVec.ofNat 64 n + inp).toNat = n + inp.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have e2 : (BitVec.ofNat 64 n + out).toNat = n + out.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  refine decide_eq_true ⟨hne, ?_, ?_⟩
  · show ¬ (BitVec.ofNat 64 n + inp).toNat ≤ out.toNat
    rw [e1]; omega
  · show ¬ (BitVec.ofNat 64 n + out).toNat ≤ inp.toNat
    rw [e2]; omega

theorem addr_ofNat (a b : BitVec 64) (k : Nat) (h : a.toNat + k = b.toNat) :
    a + BitVec.ofNat 64 k = b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have := b.isLt
  rw [Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]; exact h

/-! # Part E: `openvDetOverlapSpec`

`EVP_AEAD_CTX_openv_detached` on one iovec whose input and output overlap: the two `IsValid` checks
pass; more than 320 tag bytes give `ERR_put_error(CIPHER_R_UNSUPPORTED_TAG_SIZE)`, else the alias
check fails and gives `ERR_put_error(CIPHER_R_OUTPUT_ALIASES_INPUT)`; then the output region (inside
the owned buffer) is zeroed and 0 returned. Adapted from Part A's `sealvOverlap_ok'`. -/

/-! # Part E: the iovec outputs cut out for the zeroing loop (adapted from Part A)

`CutL X zs Y`: the clause `X` owns the regions `zs` (as `ZPre zs`) beside a rest `R`, and the rest
with the regions zeroed (`ZPost zs`) gives `Y`. For the iovecs before the call (`iovecsPre`,
overlapping ones included) and after a failed method call (`iovecsPost` of outputs of the right
lengths), with `Y` the iovecs with zeroed outputs. -/
def CutL (X : SepProp) (zs : List (BitVec 64 × Nat)) (Y : SepProp) : Prop :=
  ∃ R : SepProp, (X ⊢ ZPre zs ∗ R) ∧ (R ∗ ZPost zs ⊢ Y)

theorem ZPre_append (a b : List (BitVec 64 × Nat)) : ZPre (a ++ b) = ZPre a ∗ ZPre b := by
  unfold ZPre; rw [List.map_append, sepAll_append]

theorem ZPost_append (a b : List (BitVec 64 × Nat)) : ZPost (a ++ b) = ZPost a ∗ ZPost b := by
  unfold ZPost; rw [List.map_append, sepAll_append]

theorem ZPre_nil : ZPre [] = emp := rfl

theorem ZPost_nil : ZPost [] = emp := rfl

theorem ZPre_one (a : BitVec 64) (n : Nat) : ZPre [(a, n)] = memRegion a n := rfl

theorem ZPost_one (a : BitVec 64) (n : Nat) : ZPost [(a, n)] = (a ↦ₛ zeros n) := rfl

theorem CutL.nil (X : SepProp) : CutL X [] X :=
  ⟨X, Entails.of_eq (by rw [ZPre_nil, emp_sepConj]), Entails.of_eq (by rw [ZPost_nil, sepConj_emp])⟩

theorem CutL.sep {X1 X2 Y1 Y2 : SepProp} {zs1 zs2 : List (BitVec 64 × Nat)}
    (h1 : CutL X1 zs1 Y1) (h2 : CutL X2 zs2 Y2) : CutL (X1 ∗ X2) (zs1 ++ zs2) (Y1 ∗ Y2) := by
  obtain ⟨R1, a1, b1⟩ := h1
  obtain ⟨R2, a2, b2⟩ := h2
  refine ⟨R1 ∗ R2, ?_, ?_⟩
  · rw [ZPre_append]
    exact Entails.trans (sepConj_mono a1 a2) (Entails.of_eq (by ac_rfl))
  · rw [ZPost_append]
    exact Entails.trans (Entails.of_eq (by ac_rfl)) (sepConj_mono b1 b2)

theorem CutL.mono {X X' Y Y' : SepProp} {zs : List (BitVec 64 × Nat)} (hx : X' ⊢ X)
    (h : CutL X zs Y) (hy : Y ⊢ Y') : CutL X' zs Y' := by
  obtain ⟨R, a, b⟩ := h
  exact ⟨R, Entails.trans hx a, Entails.trans b hy⟩

theorem CutL.one {X Y R : SepProp} {a : BitVec 64} {n : Nat} (h1 : X ⊢ memRegion a n ∗ R)
    (h2 : R ∗ (a ↦ₛ zeros n) ⊢ Y) : CutL X [(a, n)] Y :=
  ⟨R, by rw [ZPre_one]; exact h1, by rw [ZPost_one]; exact h2⟩

theorem ent_pure_l {p : Prop} {X Y : SepProp} (h : p → X ⊢ Y) : (⌜p⌝ ∗ X) ⊢ Y := by
  intro hh hx
  obtain ⟨hp, hx⟩ := pure_sepConj_holds.mp hx
  exact h hp hh hx

theorem CutL.pure {p : Prop} {X Y : SepProp} {zs : List (BitVec 64 × Nat)}
    (h : p → CutL X zs Y) : CutL (⌜p⌝ ∗ X) zs Y := by
  by_cases hp : p
  · obtain ⟨R, a, b⟩ := h hp
    exact ⟨R, ent_pure_l fun _ => a, b⟩
  · exact ⟨⌜False⌝, ent_pure_l fun h => absurd h hp, ent_pure_l fun h => h.elim⟩

theorem cutL_map {β : Type} (f h : β → SepProp) (z : β → BitVec 64 × Nat) :
    ∀ l : List β, (∀ b ∈ l, CutL (f b) [z b] (h b)) →
      CutL (sepAll (l.map f)) (l.map z) (sepAll (l.map h))
  | [], _ => CutL.nil _
  | b :: l, hc => by
    simp only [List.map_cons, sepAll_cons2]
    exact CutL.sep (zs1 := [z b]) (hc b List.mem_cons_self)
      (cutL_map f h z l fun c hc' => hc c (List.mem_cons_of_mem _ hc'))

theorem zip_map_self {β γ δ : Type} (l : List β) (f : β → γ) (F : β × γ → δ) :
    (l.zip (l.map f)).map F = l.map fun b => F (b, f b) := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [ih]

theorem mem_region_of_bytes (a : BitVec 64) (bs : List (BitVec 8)) :
    (a ↦ₛ bs) ⊢ memRegion a bs.length ∗ emp :=
  Entails.trans (bytes_entails_memRegion a bs) (Entails.of_eq (sepConj_emp _).symm)

/-- One iovec before the call. -/
theorem io_cut_pre (v : IoBuf) :
    CutL (⌜v.o.length = v.x.length ∧ v.chk = v.x.length⌝ ∗ v.pre) [(v.out, v.o.length)]
      (v.post (zeros v.o.length)) := by
  refine CutL.pure fun _ => ?_
  unfold IoBuf.pre
  refine CutL.pure fun hok => ?_
  unfold IoBuf.post IoBuf.Ok at *
  rcases hm : v.mode with _ | ro | _
  · simp only [hm]
    exact CutL.one (mem_region_of_bytes _ _) (Entails.of_eq (emp_sepConj _))
  · simp only [hm]
    refine CutL.one (R := bytesIn ro v.inp v.x) ?_ (Entails.refl _)
    exact Entails.trans (sepConj_mono (Entails.refl _) (bytes_entails_memRegion _ _))
      (Entails.of_eq (by ac_rfl))
  · simp only [hm] at hok ⊢
    obtain ⟨_, _, hb2, _, hb4, _, _, _⟩ := hok
    have hj : (v.out - v.base).toNat = v.out.toNat - v.base.toNat := by
      rw [BitVec.toNat_sub]; have := v.out.isLt; omega
    simp only [hj, zeros, List.length_replicate]
    generalize hJ : v.out.toNat - v.base.toNat = J
    have hJl : J + v.o.length ≤ v.buf.length := by omega
    refine CutL.one (R := (v.base ↦ₛ v.buf.take J) ∗
      ((v.out + BitVec.ofNat 64 v.o.length) ↦ₛ (v.buf.drop J).drop v.o.length)) ?_ ?_
    · rw [pointsToBytes_split v.base v.buf J (by omega), addr_ofNat v.base v.out J (by omega),
        pointsToBytes_split v.out (v.buf.drop J) v.o.length (by simp; omega)]
      refine Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono
        (bytes_entails_memRegion _ _) (Entails.refl _))) ?_
      rw [show ((v.buf.drop J).take v.o.length).length = v.o.length by simp; omega]
      exact Entails.of_eq (by ac_rfl)
    · rw [pointsToBytes_append, pointsToBytes_append]
      have l1 : (v.buf.take J).length = J := by simp; omega
      rw [List.length_append, l1, List.length_replicate, addr_ofNat v.base v.out J (by omega),
        show v.base + BitVec.ofNat 64 (J + v.o.length) = v.out + BitVec.ofNat 64 v.o.length by
          rw [BitVec.ofNat_add, ← BitVec.add_assoc, addr_ofNat v.base v.out J (by omega)],
        show v.buf.drop (J + v.o.length) = (v.buf.drop J).drop v.o.length by
          rw [List.drop_drop]]
      simp only [zeros]
      exact Entails.of_eq (by ac_rfl)

/-- One iovec after a failed method call, the output holding `y` of the output's length. -/
theorem io_cut_post (v : IoBuf) (hv : v.NoAlias) (y : List (BitVec 8)) (hy : y.length = v.o.length) :
    CutL (v.post y) [(v.out, v.o.length)] (v.post (zeros v.o.length)) := by
  unfold IoBuf.post
  rcases hm : v.mode with _ | ro | _
  · simp only [hm]
    rw [← hy]
    exact CutL.one (mem_region_of_bytes _ _) (Entails.of_eq (emp_sepConj _))
  · simp only [hm]
    rw [← hy]
    refine CutL.one (R := bytesIn ro v.inp v.x) ?_ (Entails.refl _)
    exact Entails.trans (sepConj_mono (Entails.refl _) (bytes_entails_memRegion _ _))
      (Entails.of_eq (by ac_rfl))
  · exact absurd hm hv

theorem cut_iovecsPre (vs : List IoBuf) :
    CutL (iovecsPre vs) (outRegions vs) (iovecsPost vs (zerosLike vs)) := by
  unfold iovecsPre iovecsPost zerosLike outRegions
  rw [zip_map_self]
  exact cutL_map _ _ _ vs (fun v _ => io_cut_pre v)

/-- After a failed method call: outputs `ys` of the outputs' lengths. -/
theorem cut_iovecsPost : ∀ (vs : List IoBuf) (ys : List (List (BitVec 8))),
    (∀ v ∈ vs, v.NoAlias) → ys.length = vs.length →
    (∀ i (h1 : i < ys.length) (h2 : i < vs.length), ys[i].length = vs[i].o.length) →
    CutL (iovecsPost vs ys) (outRegions vs) (iovecsPost vs (zerosLike vs))
  | [], [], _, _, _ => CutL.nil _
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | v :: vs, y :: ys, hv, hl, hy => by
    unfold iovecsPost zerosLike outRegions
    simp only [List.map_cons, List.zip_cons_cons, sepAll_cons2]
    refine CutL.sep (zs1 := [(v.out, v.o.length)])
      (io_cut_post v (hv v (by simp)) y (hy 0 (by simp) (by simp))) ?_
    have := cut_iovecsPost vs ys (fun w hw => hv w (by simp [hw])) (by simpa using hl)
      (fun i h1 h2 => hy (i + 1) (by simpa using h1) (by simpa using h2))
    unfold iovecsPost zerosLike outRegions at this
    exact this

/-! # Part E: what the precondition of `openvDetCoreSpec` gives (adapted from Part A)

* reading the iovec array, the AAD array and the stack word;
* `WImp X p`: every heap of `X` below `2^48` gives `p` — the lengths, the ranges, and the code's
  alias test on each iovec (`AliasB`), which fails exactly on the overlapping iovecs;
* `Det` (after the XChaCha20 wrapper proofs, widened to read-only bytes for the tag): bytes owned
  by a clause with a fixed value, read the same in two memories satisfying it (the transport of
  `ReadInside`). -/
/-! ## Reading fixed-size records -/
theorem flat_drop {β : Type} (f : β → List (BitVec 8)) (k : Nat) (hf : ∀ b, (f b).length = k) :
    ∀ (l : List β) (i : Nat), (l.flatMap f).drop (k * i) = (l.drop i).flatMap f
  | [], i => by simp
  | b :: l, 0 => by simp
  | b :: l, i + 1 => by
    rw [List.flatMap_cons, show k * (i + 1) = (f b).length + k * i by rw [hf, Nat.mul_succ]; omega,
      ← List.drop_drop, List.drop_left, flat_drop f k hf l i]
    rfl

theorem flat_len {β : Type} (f : β → List (BitVec 8)) (k : Nat) (hf : ∀ b, (f b).length = k) :
    ∀ l : List β, (l.flatMap f).length = k * l.length
  | [] => by simp
  | b :: l => by
    rw [List.flatMap_cons, List.length_append, hf, flat_len f k hf l, List.length_cons, Nat.mul_succ]; omega

/-- Word `off` of record `i`. -/
theorem rec_read {β : Type} {M : Memory} {a : BitVec 64} (f : β → List (BitVec 8)) (k : Nat)
    (hf : ∀ b, (f b).length = k) {l : List β} (h : Readable M a (l.flatMap f)) (i : Nat)
    (hi : i < l.length) (off : Nat) (hoff : off + 8 ≤ k) (v : BitVec 64)
    (hv : ((f l[i]).drop off).take 8 = leN 8 v.toNat) :
    M.canRead (a + BitVec.ofNat 64 (k * i + off)) 8 = true ∧
      M.read64 (a + BitVec.ofNat 64 (k * i + off)) = v := by
  have hl := flat_len f k hf l
  have hik : k * i + k ≤ k * l.length := by
    have := Nat.mul_le_mul_left k (show i + 1 ≤ l.length by omega); rw [Nat.mul_succ] at this; exact this
  refine ⟨canRead_at h _ 8 (by omega), read64_leN h _ (by omega) v ?_⟩
  rw [← List.drop_drop, flat_drop f k hf l i, List.drop_eq_getElem_cons hi, List.flatMap_cons,
    List.drop_append_of_le_length (by rw [hf]; omega),
    List.take_append_of_le_length (by simp [hf]; omega)]
  exact hv

theorem iovecBytes_len (v : IoBuf) : v.iovecBytes.length = 24 := by
  simp [IoBuf.iovecBytes, leN_length]

theorem ivecBytes_len (a : AadChunk) : a.ivecBytes.length = 16 := by
  simp [AadChunk.ivecBytes, leN_length]

theorem iov_read {M : Memory} {iv : BitVec 64} {vs : List IoBuf}
    (h : Readable M iv (vs.flatMap (·.iovecBytes))) (i : Nat) (hi : i < vs.length) :
    (M.canRead (iv + BitVec.ofNat 64 (24 * i)) 8 = true ∧
      M.read64 (iv + BitVec.ofNat 64 (24 * i)) = vs[i].out) ∧
    (M.canRead (iv + BitVec.ofNat 64 (24 * i + 8)) 8 = true ∧
      M.read64 (iv + BitVec.ofNat 64 (24 * i + 8)) = vs[i].inp) ∧
    (M.canRead (iv + BitVec.ofNat 64 (24 * i + 16)) 8 = true ∧
      M.read64 (iv + BitVec.ofNat 64 (24 * i + 16)) = BitVec.ofNat 64 vs[i].x.length) := by
  refine ⟨?_, rec_read _ 24 iovecBytes_len h i hi 8 (by omega) _ ?_,
    rec_read _ 24 iovecBytes_len h i hi 16 (by omega) _ ?_⟩
  · have := rec_read _ 24 iovecBytes_len h i hi 0 (by omega) vs[i].out ?_
    · simpa using this
    · unfold IoBuf.iovecBytes; rw [List.append_assoc]; exact take8_0 _ _ (leN_length _ _)
  · unfold IoBuf.iovecBytes; exact take8_8 _ _ _ (leN_length _ _) (leN_length _ _)
  · unfold IoBuf.iovecBytes
    rw [leN8_ofNat]
    have := take8_16 (leN 8 vs[i].out.toNat) (leN 8 vs[i].inp.toNat) (leN 8 vs[i].x.length)
      (leN_length _ _) (leN_length _ _) (leN_length _ _)
    simpa using this

theorem ivec_read {M : Memory} {av : BitVec 64} {as : List AadChunk}
    (h : Readable M av (as.flatMap (·.ivecBytes))) (i : Nat) (hi : i < as.length) :
    M.canRead (av + BitVec.ofNat 64 (16 * i + 8)) 8 = true ∧
      M.read64 (av + BitVec.ofNat 64 (16 * i + 8)) = BitVec.ofNat 64 as[i].bytes.length := by
  refine rec_read _ 16 ivecBytes_len h i hi 8 (by omega) _ ?_
  unfold AadChunk.ivecBytes
  rw [leN8_ofNat]; exact take8_8' _ _ (leN_length _ _) (leN_length _ _)

/-! ## Determined bytes (from the XChaCha20 wrapper proofs) -/
/-- Every heap of `X` owns `y` (read-write or read-only) with the same byte. -/
def Det (X : SepProp) (y : BitVec 64) : Prop :=
  ∃ b : BitVec 8, ∀ h : Heap, X.holds h → h.phys y = some (.rw b) ∨ h.phys y = some (.ro b)

theorem add_sub_toNat (a y : BitVec 64) : a + BitVec.ofNat 64 (y - a).toNat = y := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega

theorem det_bytes {a y : BitVec 64} {bs : List (BitVec 8)} (hy : InRegion a bs.length y) :
    Det (a ↦ₛ bs) y := by
  refine ⟨bs[(y - a).toNat]'hy, fun h hh => Or.inl ?_⟩
  have := bytes_phys hh _ hy
  rwa [add_sub_toNat] at this

theorem det_bytesRO {a y : BitVec 64} {bs : List (BitVec 8)} (hy : InRegion a bs.length y) :
    Det (a ↦ᵣ bs) y := by
  refine ⟨bs[(y - a).toNat]'hy, fun h hh => Or.inr ?_⟩
  have := bytesRO_phys hh _ hy
  rwa [add_sub_toNat] at this

theorem det_bytesIn (ro : Bool) {a y : BitVec 64} {bs : List (BitVec 8)}
    (hy : InRegion a bs.length y) : Det (bytesIn ro a bs) y := by
  unfold bytesIn; cases ro
  · exact det_bytes hy
  · exact det_bytesRO hy

theorem det_sepL {P Q : SepProp} {y : BitVec 64} (h : Det P y) : Det (P ∗ Q) y := by
  obtain ⟨b, hb⟩ := h
  refine ⟨b, fun x hx => ?_⟩
  obtain ⟨h₁, h₂, _, rfl, hp, _⟩ := SepProp.holds_sepConj_iff.mp hx
  rcases hb h₁ hp with e | e <;> simp only [Heap.union, e] <;> simp

theorem det_sepR {P Q : SepProp} {y : BitVec 64} (h : Det Q y) : Det (P ∗ Q) y := by
  obtain ⟨b, hb⟩ := h
  refine ⟨b, fun x hx => ?_⟩
  obtain ⟨h₁, h₂, hd, rfl, _, hq⟩ := SepProp.holds_sepConj_iff.mp hx
  have e2 := hb h₂ hq
  rcases hd.1 y with h1 | h2 | ⟨c, h1, h2⟩
  · simp only [Heap.union, h1]; exact e2
  · rcases e2 with e | e <;> rw [e] at h2 <;> cases h2
  · rcases e2 with e | e
    · rw [e] at h2; cases h2
    · rw [e] at h2
      cases h2
      simp [Heap.union, h1]

theorem det_read {X F : SepProp} {m : Memory} {y : BitVec 64} {b : BitVec 8}
    (hb : ∀ h : Heap, X.holds h → h.phys y = some (.rw b) ∨ h.phys y = some (.ro b))
    (hm : m ⊨ X ∗ F) : m.read8 y = b := by
  obtain ⟨h, hh, hmt⟩ := hm
  obtain ⟨h₁, h₂, _, rfl, hx, _⟩ := SepProp.holds_sepConj_iff.mp hh
  rcases hb h₁ hx with e | e
  · have e' : (h₁.union h₂).phys y = some (.rw b) := by simp only [Heap.union, e]
    exact (hmt.1 y _ e').1
  · have e' : (h₁.union h₂).phys y = some (.ro b) := by simp only [Heap.union, e]
    exact (hmt.1 y _ e').1

theorem same_read {X F0 F1 : SepProp} {m0 m1 : Memory} {y : BitVec 64} (hd : Det X y)
    (h0 : m0 ⊨ X ∗ F0) (h1 : m1 ⊨ X ∗ F1) : m0.read8 y = m1.read8 y := by
  obtain ⟨b, hb⟩ := hd
  rw [det_read hb h0, det_read hb h1]

def SameOn (m0 m1 : Memory) (rs : List (BitVec 64 × Nat)) : Prop :=
  ∀ r ∈ rs, ∀ y, InRegion r.1 r.2 y → m0.read8 y = m1.read8 y

theorem readBytes_congr {m0 m1 : Memory} : ∀ (a : BitVec 64) (n : Nat),
    (∀ i < n, m0.read8 (a + BitVec.ofNat 64 i) = m1.read8 (a + BitVec.ofNat 64 i)) →
    m0.readBytes a n = m1.readBytes a n
  | _, 0, _ => rfl
  | a, n + 1, h => by
    simp only [Memory.readBytes]
    have h0 := h 0 (by omega)
    simp only [BitVec.add_zero] at h0
    have ih := readBytes_congr (m0 := m0) (m1 := m1) (a + 1#64) n fun i hi => by
      have := h (i + 1) (by omega)
      rwa [show a + BitVec.ofNat 64 (i + 1) = a + 1#64 + BitVec.ofNat 64 i by
        rw [BitVec.add_assoc]; congr 1; bv_omega] at this
    rw [h0, ih]

theorem readInside_tr {s0 s1 : State} {a : BitVec 64} {bs : List (BitVec 8)}
    {rs : List (BitVec 64 × Nat)} (hs : SameOn s0.mem s1.mem rs) (h : ReadInside s0 a bs rs) :
    ReadInside s1 a bs rs := by
  refine ⟨?_, h.2⟩
  have e : s1.mem.readBytes a bs.length = s0.mem.readBytes a bs.length :=
    (readBytes_congr a _ fun i hi => by
      obtain ⟨r, hr, hin⟩ := h.2 i hi
      exact hs r hr _ hin).symm
  rw [e]; exact h.1

theorem pure_mono {p q : Prop} (h : p → q) : (⌜p⌝ : SepProp) ⊢ ⌜q⌝ := by
  intro x hx
  exact ⟨hx.1, h hx.2⟩

theorem argPre_tr {s0 s1 : State} {rs : List (BitVec 64 × Nat)} (hs : SameOn s0.mem s1.mem rs)
    (at_ : ArgAt) (a : BitVec 64) (bs : List (BitVec 8)) :
    argPre at_ s0 rs a bs ⊢ argPre at_ s1 rs a bs := by
  cases at_ with
  | own ro => exact Entails.refl _
  | inside => exact pure_mono (readInside_tr hs)

theorem sepAll_map_mono {β : Type} (f g : β → SepProp) (h : ∀ x, f x ⊢ g x) :
    ∀ l : List β, sepAll (l.map f) ⊢ sepAll (l.map g)
  | [] => Entails.refl _
  | x :: l => by
    simp only [List.map_cons, sepAll_cons2]
    exact sepConj_mono (h x) (sepAll_map_mono f g h l)

theorem aadPre_tr {s0 s1 : State} {rs : List (BitVec 64 × Nat)} (hs : SameOn s0.mem s1.mem rs)
    (as : List AadChunk) : aadPre s0 rs as ⊢ aadPre s1 rs as := by
  unfold aadPre
  exact sepAll_map_mono (fun a => argPre a.at_ s0 rs a.addr a.bytes)
    (fun a => argPre a.at_ s1 rs a.addr a.bytes) (fun a => argPre_tr hs a.at_ a.addr a.bytes) as

theorem det_ioPre {v : IoBuf} (hv : v.NoAlias) {y : BitVec 64} (hy : InRegion v.out v.o.length y) :
    Det v.pre y := by
  unfold IoBuf.pre
  refine det_sepR ?_
  cases h : v.mode with
  | inPlace => exact det_bytes hy
  | separate ro => exact det_sepR (det_bytes hy)
  | overlap => exact absurd h hv

theorem det_iovecsPre (vs : List IoBuf) (hv : ∀ v ∈ vs, v.NoAlias) {v : IoBuf} (hm : v ∈ vs)
    {y : BitVec 64} (hy : InRegion v.out v.o.length y) : Det (iovecsPre vs) y := by
  unfold iovecsPre
  induction vs with
  | nil => simp at hm
  | cons w vs ih =>
    simp only [List.map_cons, sepAll_cons2]
    rcases List.mem_cons.mp hm with rfl | hm
    · exact det_sepL (det_sepR (det_ioPre (hv v (by simp)) hy))
    · exact det_sepR (ih (fun u hu => hv u (by simp [hu])) hm)

theorem mem_outRegions {vs : List IoBuf} {r : BitVec 64 × Nat} (h : r ∈ outRegions vs) :
    ∃ v ∈ vs, r = (v.out, v.o.length) := by
  unfold outRegions at h
  obtain ⟨v, hv, e⟩ := List.mem_map.mp h
  exact ⟨v, hv, e.symm⟩

theorem inRegion_shift {a y : BitVec 64} {j k n : Nat} (hk : (y - a).toNat = k) (hj : j ≤ k)
    (hn : k < j + n) : InRegion (a + BitVec.ofNat 64 j) n y := by
  unfold InRegion
  have hk64 : k < 2 ^ 64 := by rw [← hk]; exact BitVec.isLt _
  have e : y - (a + BitVec.ofNat 64 j) = (y - a) - BitVec.ofNat 64 j := by bv_omega
  rw [e, BitVec.toNat_sub, hk, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega)]
  omega

/-- The regions of the openv contracts: the run after a single iovec's output, else the outputs. -/
abbrev rsOf (g : VecG) (_tag : BitVec 64) (er : Extra) : List (BitVec 64 × Nat) := Extra.regions g er

/-- Every byte of the regions is determined by the iovecs, the tag and the extra bytes. -/
theorem det_run {g : VecG} {tag : BitVec 64} {er : Extra} (hna : ∀ v ∈ g.vs, v.NoAlias)
    (hok : Extra.Ok g tag er) :
    ∀ r ∈ rsOf g tag er, ∀ y, InRegion r.1 r.2 y →
      Det (iovecsPre g.vs ∗ bytesIn g.roT tag g.tagBuf ∗ Extra.own g er) y := by
  intro r hr y hy
  unfold rsOf Extra.regions at hr
  split at hr
  · rename_i v hv
    simp only [List.mem_singleton] at hr
    subst hr
    unfold InRegion at hy
    simp only at hy
    obtain ⟨k, hk⟩ : ∃ k, (y - v.out).toNat = k := ⟨_, rfl⟩
    rw [hk] at hy
    by_cases h1 : k < v.o.length
    · refine det_sepL (det_iovecsPre g.vs hna (v := v) (by rw [hv]; simp) ?_)
      unfold InRegion; omega
    by_cases h2 : k < v.o.length + Extra.tlen g er
    · unfold Extra.tlen at h2
      cases htb : er.1
      · rw [htb] at h2; simp at h2; omega
      · rw [htb] at h2; simp only [if_true] at h2
        obtain ⟨-, v', hv', hx5⟩ := hok htb
        rw [hv, List.cons.injEq] at hv'
        rw [← hv'.1] at hx5
        refine det_sepR (det_sepL ?_)
        rw [hx5]
        exact det_bytesIn g.roT (inRegion_shift hk (by omega) (by omega))
    · refine det_sepR (det_sepR ?_)
      unfold Extra.own Extra.at; rw [hv]
      exact det_bytes (inRegion_shift hk (by omega) (by omega))
  · obtain ⟨v, hv, e⟩ := mem_outRegions hr
    subst e
    exact det_sepL (det_iovecsPre g.vs hna hv hy)

/-! ## `WImp` -/
/-- Every heap of `X` below `2^48` gives `p`. -/
def WImp (X : SepProp) (p : Prop) : Prop := ∀ h : Heap, X.holds h → UserSpace.HeapOk h → p

theorem WImp.sat {X F : SepProp} {m : Memory} {p : Prop} (hw : WImp X p)
    (h : m ⊨ UserSpace.within X ∗ F) : p := by
  obtain ⟨h0, hh, _⟩ := h
  obtain ⟨h₁, h₂, _, rfl, ⟨hx, hok⟩, _⟩ := SepProp.holds_sepConj_iff.mp hh
  exact hw h₁ hx hok

theorem WImp.sepL {X Y : SepProp} {p : Prop} (hw : WImp X p) : WImp (X ∗ Y) p := by
  intro h hh hok
  obtain ⟨h₁, h₂, _, rfl, hx, _⟩ := SepProp.holds_sepConj_iff.mp hh
  exact hw h₁ hx (ChachaPolyPubfam.Arm.heapOk_union.mp hok).1

theorem WImp.sepR {X Y : SepProp} {p : Prop} (hw : WImp Y p) : WImp (X ∗ Y) p := by
  intro h hh hok
  obtain ⟨h₁, h₂, _, rfl, _, hy⟩ := SepProp.holds_sepConj_iff.mp hh
  exact hw h₂ hy (ChachaPolyPubfam.Arm.heapOk_union.mp hok).2

theorem WImp.and {X : SepProp} {p q : Prop} (h1 : WImp X p) (h2 : WImp X q) : WImp X (p ∧ q) :=
  fun h hh hok => ⟨h1 h hh hok, h2 h hh hok⟩

theorem WImp.mono {X : SepProp} {p q : Prop} (hw : WImp X p) (h : p → q) : WImp X q :=
  fun x hh hok => h (hw x hh hok)

theorem WImp.ent {X Y : SepProp} {p : Prop} (he : X ⊢ Y) (hw : WImp Y p) : WImp X p :=
  fun h hh hok => hw h (he h hh) hok

theorem WImp.triv (X : SepProp) {p : Prop} (hp : p) : WImp X p := fun _ _ _ => hp

theorem WImp.pure_l {p : Prop} {q : Prop} {X : SepProp} (h : p → WImp X q) : WImp (⌜p⌝ ∗ X) q := by
  intro x hh hok
  obtain ⟨hp, hx⟩ := pure_sepConj_holds.mp hh
  exact h hp x hx hok

theorem WImp.pure (p : Prop) : WImp (⌜p⌝ : SepProp) p := fun _ hh _ => hh.2

theorem WImp.sepAll {β : Type} (f : β → SepProp) (P : β → Prop) (hf : ∀ b, WImp (f b) (P b)) :
    ∀ l : List β, WImp (sepAll (l.map f)) (∀ b ∈ l, P b)
  | [] => WImp.triv _ (by simp)
  | b :: l => by
    simp only [List.map_cons, sepAll_cons2]
    refine WImp.mono (WImp.and (WImp.sepL (hf b)) (WImp.sepR (WImp.sepAll f P hf l))) ?_
    rintro ⟨h1, h2⟩ c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h1
    · exact h2 c hc

theorem WImp.bytes (a : BitVec 64) (bs : List (BitVec 8)) :
    WImp (a ↦ₛ bs) (0 < bs.length → UserSpace.Range a bs.length) :=
  fun h hh hok hn => UserSpace.range_of_owns hok hn (B.bytes_phys bs a h hh)

theorem bytesIn_some (ro : Bool) (a : BitVec 64) (bs : List (BitVec 8)) (h : Heap)
    (hh : (bytesIn ro a bs).holds h) : ∀ i < bs.length, (h.phys (a + BitVec.ofNat 64 i)).isSome = true := by
  unfold bytesIn at hh
  cases ro
  · exact B.bytes_phys bs a h hh
  · exact B.bytesRO_phys bs a h hh

theorem WImp.bytesIn (ro : Bool) (a : BitVec 64) (bs : List (BitVec 8)) :
    WImp (bytesIn ro a bs) (0 < bs.length → UserSpace.Range a bs.length) :=
  fun h hh hok hn => UserSpace.range_of_owns hok hn (bytesIn_some ro a bs h hh)

/-- Every heap of `X` owns `y` read-write, with the same byte. -/
def DetRW (X : SepProp) (y : BitVec 64) : Prop :=
  ∃ b : BitVec 8, ∀ h : Heap, X.holds h → h.phys y = some (.rw b)

theorem detRW_bytes {a y : BitVec 64} {bs : List (BitVec 8)} (hy : InRegion a bs.length y) :
    DetRW (a ↦ₛ bs) y := by
  refine ⟨bs[(y - a).toNat]'hy, fun h hh => ?_⟩
  have := bytes_phys hh _ hy
  rwa [add_sub_toNat] at this

/-- Owned read-write bytes are in no other clause. -/
theorem WImp.disj {X Y : SepProp} :
    WImp (X ∗ Y) (∀ y, DetRW X y → (∀ h, Y.holds h → (h.phys y).isSome = true) → False) := by
  intro h hh _ y ⟨b, hb⟩ hy
  obtain ⟨h₁, h₂, hd, rfl, hx, hy'⟩ := SepProp.holds_sepConj_iff.mp hh
  have e1 := hb h₁ hx
  have e2 := hy h₂ hy'
  rcases hd.1 y with h1 | h2 | ⟨c, h1, _⟩
  · rw [e1] at h1; cases h1
  · rw [h2] at e2; cases e2
  · rw [e1] at h1; cases h1

theorem WImp.disj' {X Y : SepProp} :
    WImp (X ∗ Y) (∀ y, (∀ h, X.holds h → (h.phys y).isSome = true) → DetRW Y y → False) := by
  refine WImp.ent (Entails.of_eq (sepConj_comm X Y)) (WImp.mono WImp.disj ?_)
  intro h y h1 h2
  exact h y h2 h1

/-! # Part E: the code's alias test on the iovecs of `openvDetCoreSpec` (adapted from Part A)

The test `AliasB (out, in, len)` of the loop at index 62 holds exactly for the overlapping iovecs:
in place `in = out`; separate, the two owned (or read-only and owned) ranges are disjoint below
`2^48`; overlapping, both lie in the owned buffer below `2^48` and meet. Also the lengths and
ranges the rest of the proof uses. -/
/-- The iovec record the code reads. -/
def ev (v : IoBuf) : BitVec 64 × BitVec 64 × BitVec 64 := (v.out, v.inp, BitVec.ofNat 64 v.x.length)

/-- What the rest of the proof uses of one iovec. -/
def VF (v : IoBuf) : Prop := v.o.length = v.x.length ∧ (0 < v.o.length → UserSpace.Range v.out v.o.length)

theorem toNat_ofNat_max (a b : BitVec 64) :
    (BitVec.ofNat 64 (max a.toNat b.toNat)).toNat = max a.toNat b.toNat := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have := a.isLt; have := b.isLt; omega

/-- Disjoint ranges (or an empty one) pass the test. -/
theorem aliasB_false_of {out inp : BitVec 64} {n : Nat}
    (h : n = 0 ∨ ((inp.toNat + n ≤ out.toNat ∨ out.toNat + n ≤ inp.toNat) ∧
      inp.toNat + n < 2 ^ 64 ∧ out.toNat + n < 2 ^ 64)) :
    AliasB (out, inp, BitVec.ofNat 64 n) = false := by
  unfold AliasB
  apply decide_eq_false
  rintro ⟨_, h1, h2⟩
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1 h2
  have := inp.isLt; have := out.isLt
  rcases h with h | ⟨h | h, h3, h4⟩
  · subst h; simp at h1 h2; omega
  · rw [Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
  · rw [Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)] at h2; omega

/-- Two ranges below `2^48` that meet share an address. -/
theorem meet_point {a b : BitVec 64} {n : Nat} (ha : a.toNat + n ≤ 2 ^ 48) (hb : b.toNat + n ≤ 2 ^ 48)
    (hm : ¬ (a.toNat + n ≤ b.toNat ∨ b.toNat + n ≤ a.toNat)) :
    ∃ y : BitVec 64, (y - a).toNat < n ∧ (y - b).toNat < n := by
  refine ⟨BitVec.ofNat 64 (max a.toNat b.toNat), ?_, ?_⟩ <;>
  · rw [BitVec.toNat_sub, toNat_ofNat_max]; omega

theorem io_facts (v : IoBuf) : WImp (⌜v.o.length = v.x.length ∧ v.chk = v.x.length⌝ ∗ v.pre)
    (VF v ∧ AliasB (ev v) = decide (v.mode = .overlap)) := by
  refine WImp.pure_l fun ⟨hl, hc⟩ => ?_
  unfold IoBuf.pre
  refine WImp.pure_l fun hok => ?_
  unfold IoBuf.Ok at hok
  unfold ev
  rcases hm : v.mode with _ | ro | _
  · simp only [hm] at hok ⊢
    refine WImp.mono (WImp.bytes v.out v.o) fun hr => ⟨⟨hl, hr⟩, ?_⟩
    unfold AliasB; simp [hok.1]
  · simp only [hm]
    refine WImp.mono (WImp.and (WImp.and (WImp.sepL (WImp.bytesIn ro v.inp v.x))
      (WImp.sepR (WImp.bytes v.out v.o))) WImp.disj') fun ⟨⟨r1, r2⟩, hd⟩ => ⟨⟨hl, r2⟩, ?_⟩
    simp only [reduceCtorEq, decide_false]
    refine aliasB_false_of ?_
    by_cases h0 : v.x.length = 0
    · exact Or.inl h0
    right
    have q1 := r1 (by omega)
    have q2 := r2 (by omega)
    unfold UserSpace.Range at q1 q2
    rw [hl] at q2
    refine ⟨?_, by omega, by omega⟩
    by_contra hmeet
    obtain ⟨y, hy1, hy2⟩ := meet_point q1 q2 hmeet
    refine hd y (fun h hh => ?_) (detRW_bytes (by unfold InRegion; omega))
    have := bytesIn_some ro v.inp v.x h hh _ hy1
    rwa [add_sub_toNat] at this
  · simp only [hm] at hok ⊢
    obtain ⟨hne, hb1, hb2, hb3, hb4, _, _, hmeet⟩ := hok
    unfold RangesMeet at hmeet
    rw [hc] at hmeet
    refine WImp.mono (WImp.bytes v.base v.buf) fun hr => ?_
    have q := hr (by omega)
    unfold UserSpace.Range at q
    refine ⟨⟨hl, fun _ => by unfold UserSpace.Range; omega⟩, ?_⟩
    simp only [decide_true]
    exact ov_alias v.out v.inp v.x.length hne (by unfold RangesMeet; omega) (by omega) (by omega)

theorem any_ev {l : List IoBuf} (h : ∀ v ∈ l, AliasB (ev v) = decide (v.mode = .overlap)) :
    (l.map ev).any AliasB = l.any (fun v => decide (v.mode = .overlap)) := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    simp only [List.map_cons, List.any_cons]
    rw [h v (by simp), ih fun w hw => h w (by simp [hw])]

theorem iovecsPre_facts (vs : List IoBuf) :
    WImp (iovecsPre vs) ((∀ v ∈ vs, VF v) ∧
      (vs.map ev).any AliasB = vs.any (fun v => decide (v.mode = .overlap))) := by
  unfold iovecsPre
  refine WImp.mono (WImp.sepAll _ _ io_facts vs) fun h => ⟨fun v hv => (h v hv).1, ?_⟩
  exact any_ev fun v hv => (h v hv).2

/-! ## The AAD lengths -/
theorem readInside_len {s0 : State} {a : BitVec 64} {bs : List (BitVec 8)}
    {rs : List (BitVec 64 × Nat)} (h : ReadInside s0 a bs rs)
    (hrs : ∀ r ∈ rs, 0 < r.2 → UserSpace.Range r.1 r.2) : bs.length < 2 ^ 64 := by
  by_contra hc
  have hi : (BitVec.ofNat 64 (2 ^ 63) - a).toNat < bs.length :=
    Nat.lt_of_lt_of_le (BitVec.isLt _) (by omega)
  obtain ⟨r, hr, hin⟩ := h.2 _ hi
  rw [add_sub_toNat] at hin
  unfold InRegion at hin
  have q := hrs r hr (by omega)
  unfold UserSpace.Range at q
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat] at hin
  have := r.1.isLt
  rw [Nat.mod_eq_of_lt (show 2 ^ 63 < 2 ^ 64 by decide),
    show 2 ^ 64 - r.1.toNat + 2 ^ 63 = 2 ^ 64 + (2 ^ 63 - r.1.toNat) by omega,
    Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hin
  omega

theorem aad_len (s0 : State) (rs : List (BitVec 64 × Nat))
    (hrs : ∀ r ∈ rs, 0 < r.2 → UserSpace.Range r.1 r.2) (as : List AadChunk) :
    WImp (aadPre s0 rs as) (∀ a ∈ as, a.bytes.length < 2 ^ 64) := by
  unfold aadPre
  refine WImp.sepAll _ _ (fun a => ?_) as
  unfold argPre
  cases a.at_ with
  | own ro =>
    refine WImp.mono (WImp.bytesIn ro a.addr a.bytes) fun h => ?_
    by_cases h0 : a.bytes.length = 0
    · omega
    · have := h (by omega); unfold UserSpace.Range at this; omega
  | inside => exact WImp.mono (WImp.pure _) fun h => readInside_len h hrs

theorem inputs_length (vs : List IoBuf) : (inputs vs).length = (vs.map (·.x.length)).sum := by
  unfold inputs; rw [List.length_flatMap]

theorem aadOf_length (as : List AadChunk) : (aadOf as).length = (as.map (·.bytes.length)).sum := by
  unfold aadOf; rw [List.length_flatMap]

end ChachaPolyPubfam.Open.PartE
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartE
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw
variable {cpu : V2.Cpu} {ex : String → Option (State → State)}
/-! # Part E: the method call of `EVP_AEAD_CTX_openv_detached` for XChaCha20-Poly1305

`blr x9` lands on `aead_xchacha20_poly1305_openv_detached` itself, whose contract (the imported
`internalOkAll_aead_xchacha20_poly1305_openv_detached_readRun_v2`, through its `internalOk` form) takes the context bytes, the iovecs,
the AAD, the nonce, the tag, the extra regions and the two words `[av, na]` openv stored at its `sp`.
The bytes read inside written memory (`ReadInside`) are transported from openv's entry memory
(`Det`). Adapted from Part A. -/
/-- `UserSpace.within`. -/
abbrev W (X : SepProp) : SepProp := UserSpace.within X

theorem call_codeOk_gen {α : Type} {entry : Placement → BitVec 64}
    {spec : V2.Cpu → LibEnv → Spec α} (x : α)
    (hI : codeOk entry spec) {env : LibEnv}
    (hE : EnvOk cpu env ex)
    {sb : State} {tgt : BitVec 64} (htgt : tgt = entry env.pl)
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop} (F : SepProp)
    (hrun : sb.status = .Running) (hal : sp &&& 0b1111#64 = 0#64)
    (hCL : (P env.pl ex).CodeLoaded m)
    (hpre : m ⊨ UserSpace.within ((spec cpu env).pre x (mkS sb tgt r sp ps m v) ∗ Lent env.pl) ∗ F)
    (hcont : ∀ sf : State, Ret (P env.pl ex) r sp v sf →
      (sf.mem ⊨ (spec cpu env).post x (mkS sb tgt r sp ps m v) sf ∗
        Lent env.pl ∗ F) → Reach cpu (P env.pl ex) sf Q)
    (hother : ∀ sf : State, SubroutineOutcome (UserSpace.Spec.within (withData env.pl (spec cpu env)))
      x F (mkS sb tgt r sp ps m v) sf → sf.status ≠ .Running → Q sf) :
    Reach cpu (P env.pl ex) (mkS sb tgt r sp ps m v) Q := by
  have hOk := hI cpu env ex hE
  rw [← htgt] at hOk
  refine call_entry_gen (UserSpace.Spec.within (withData env.pl (spec cpu env))) x hOk F
    hrun hal hCL (fun sf hs => steps_cl hs hCL)
    (by simpa only [UserSpace.Spec.within, withData, Lent] using hpre)
    (fun sf h1 h2 => ?_) hother
  exact hcont sf h1 (Satisfies.of_eq h2 (by simp only [UserSpace.Spec.within, withData, Lent, sepConj_assoc]))

theorem within_exists_intro {α : Type} (P : α → SepProp) (a : α) :
    W (P a) ⊢ W (∃∗ x, P x) :=
  fun x hx => ⟨SepProp.holds_sepExists_iff.mpr ⟨a, hx.1⟩, hx.2⟩

theorem wbnd {X : SepProp} (hb : B.Bnd X) : X ⊢ W X := fun h hh => ⟨hh, hb h hh⟩

theorem wcons {A B X : SepProp} (h : X ⊢ W B) : W A ∗ X ⊢ W (A ∗ B) :=
  Entails.trans (sepConj_mono (Entails.refl _) h) (Arm.within_merge A B)

theorem bnd_lent {pl : Placement} {F : SepProp} {m : Memory}
    (h : m ⊨ W (Lent pl) ∗ F) : B.Bnd (Lent pl) := by
  unfold Lent at h
  have h2 := B.within_split' h
  have hro : B.Bnd (roData pl) := by
    unfold roData at *
    exact B.Bnd_sepAll_map _ _ _ (B.rng_sepAll_map _ _ _ (Satisfies.of_eq h2 rfl))
  have h3 : m ⊨ W (weakGot pl) ∗ (W (roData pl) ∗ F) :=
    Satisfies.of_eq h2 (by ac_rfl)
  unfold weakGot at h3
  have h4 := B.within_split' h3
  have r1 := B.rng_bytesRO (Satisfies.of_eq h4 rfl) (by decide)
  have h5 : m ⊨ W (pl.ρ "OPENSSL_memory_free" ↦ᵣ zeros 8) ∗
      (W (pl.ρ "OPENSSL_memory_alloc" ↦ᵣ zeros 8) ∗ W (roData pl) ∗ F) :=
    Satisfies.of_eq h4 (by ac_rfl)
  have r2 := B.rng_bytesRO h5 (by decide)
  unfold Lent weakGot
  exact B.Bnd_sep hro (B.Bnd_sep (B.Bnd_bytesRO _ _ r1) (B.Bnd_bytesRO _ _ r2))

theorem exists_intro_ent {α : Type} (P : α → SepProp) (a : α) : P a ⊢ ∃∗ x, P x :=
  fun _ hh => SepProp.holds_sepExists_iff.mpr ⟨a, hh⟩

theorem wordsAt_len (vs : List (BitVec 64)) :
    (vs.flatMap fun v => leN 8 v.toNat).length = 8 * vs.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.flatMap_cons, List.length_append, ih, List.length_cons, leN_length]; omega

theorem words_read0' {M : Memory} {a v : BitVec 64} {vs : List (BitVec 64)}
    (h : Readable M a ((v :: vs).flatMap fun w => leN 8 w.toNat)) : M.read64 a = v := by
  rw [List.flatMap_cons] at h
  have := read64_leN h 0 (by simp [leN_length]) v (take8_0 _ _ (leN_length _ _))
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this

/-- The resources the method call takes from openv's frame. -/
abbrev MPre (env : LibEnv) (x : CtxG) (g : VecG) (er : Extra) (s0 : State)
    (ctx iv av tag np : BitVec 64) : SepProp :=
  W (bytesIn x.ro ctx x.c) ∗ W (arraysPre g.roI g.roA iv av g.vs g.as) ∗ W (iovecsPre g.vs) ∗
  W (aadPre s0 (rsOf g tag er) g.as) ∗ W (bytesIn g.roT tag g.tagBuf) ∗ W (Extra.own g er) ∗
  W (argPre g.nonceAt s0 (rsOf g tag er) np g.nonce) ∗ W (libState repC env g.q)

/-- The outcome part of what the method gives back, for the return value `w0`. -/
abbrev MRes (env : LibEnv) (k : Kind) (x : CtxG) (g : VecG) (w0 : BitVec 32) : SepProp :=
  match openErr k x.tl g.nonce.length g.tagBuf.length (inputs g.vs).length with
  | some e => ⌜w0 = 0#32⌝ ∗ iovecsPost g.vs (g.vs.map (·.o)) ∗ libPushed repC env g.q e
  | none =>
    iovecsPost g.vs (cutLike g.vs (k.stream x.key g.nonce (inputs g.vs))) ∗
      if (k.tag x.key g.nonce (aadOf g.as) (inputs g.vs)).take x.tl = g.tagBuf then
        ⌜w0 = 1#32⌝ ∗ libState repC env g.q
      else ⌜w0 = 0#32⌝ ∗ libPushed repC env g.q eBadDecrypt

/-- What the method gives back. -/
abbrev MPost (env : LibEnv) (k : Kind) (x : CtxG) (g : VecG) (er : Extra)
    (ctx iv av tag np : BitVec 64) (sf : State) : SepProp :=
  bytesIn x.ro ctx x.c ∗ arraysPre g.roI g.roA iv av g.vs g.as ∗ aadPost g.as ∗
  argPost g.nonceAt np g.nonce ∗ bytesIn g.roT tag g.tagBuf ∗ (Extra.own g er) ∗
  MRes env k x g (sf.readReg32 .x0)

/-- The clauses whose bytes `ReadInside` may name. -/
abbrev DX (g : VecG) (er : Extra) (tag : BitVec 64) : SepProp :=
  iovecsPre g.vs ∗ bytesIn g.roT tag g.tagBuf ∗ (Extra.own g er)

/-- The bytes read inside written memory read the same at the call. -/
theorem sameOn_call {g : VecG} {er : Extra} {s0 : State} {tag : BitVec 64} {m : Memory}
    {F0 F1 : SepProp} (hnoal : ∀ v ∈ g.vs, v.NoAlias) (hok : Extra.Ok g tag er)
    (h0 : s0.mem ⊨ DX g er tag ∗ F0) (h1 : m ⊨ DX g er tag ∗ F1) :
    SameOn s0.mem m (rsOf g tag er) := by
  intro r hr y hy
  exact same_read (det_run hnoal hok r hr y hy) h0 h1

/-- The two clauses of openv's entry state that read inside written memory, at `s1`. -/
theorem tr2 {g : VecG} {er : Extra} {s0 s1 : State} {tag np : BitVec 64}
    (hs : SameOn s0.mem s1.mem (rsOf g tag er)) :
    W (aadPre s0 (rsOf g tag er) g.as) ∗ W (argPre g.nonceAt s0 (rsOf g tag er) np g.nonce) ⊢
    W (aadPre s1 (rsOf g tag er) g.as) ∗ W (argPre g.nonceAt s1 (rsOf g tag er) np g.nonce) :=
  sepConj_mono (Arm.within_mono (aadPre_tr hs _)) (Arm.within_mono (argPre_tr hs _ _ _))

theorem pre_pack {C Ar I T L Lib Wd Fr Le G A N A' N' Ex : SepProp} {m : Memory}
    (h : m ⊨ (W A ∗ W N) ∗ (W C ∗ W Ar ∗ W I ∗ W T ∗ W L ∗ W Lib ∗ Wd ∗ Fr ∗ Le ∗ G))
    (htr : W A ∗ W N ⊢ W A' ∗ W N')
    (bw : B.Bnd Wd) (bf : B.Bnd Fr) (bl : B.Bnd Le) (hE : W Wd ∗ W Ar ⊢ W Ex) :
    m ⊨ W ((C ∗ Ex ∗ I ∗ A' ∗ N' ∗ T ∗ L ∗ Lib ∗ Fr) ∗ Le) ∗ G := by
  have h2 := sat_sep_mono h htr
  have h3 : m ⊨ (Wd ∗ Fr ∗ Le) ∗ ((W A' ∗ W N') ∗ (W C ∗ W Ar ∗ W I ∗ W T ∗ W L ∗ W Lib ∗ G)) :=
    Satisfies.of_eq h2 (by ac_rfl)
  have h4 := sat_sep_mono h3 (sepConj_mono (wbnd bw) (sepConj_mono (wbnd bf) (wbnd bl)))
  have h5 : m ⊨ ((W C ∗ (W Wd ∗ W Ar) ∗ W I ∗ W A' ∗ W N' ∗ W T ∗ W L ∗ W Lib ∗ W Fr) ∗ W Le) ∗ G :=
    Satisfies.of_eq h4 (by ac_rfl)
  refine sat_sep_mono h5 (Entails.trans (sepConj_mono (wcons (Entails.trans (sepConj_mono hE
    (wcons (wcons (wcons (wcons (wcons (Arm.within_merge _ _))))))) (Arm.within_merge _ _)))
    (Entails.refl _)) (Arm.within_merge _ _))

/-- The call to `aead_xchacha20_poly1305_openv_detached`. -/
theorem meth_x {env : LibEnv} (hE : EnvOk cpu env ex) (x : CtxG) (g : VecG) (er : Extra)
    (s0 : State) {s1 : State} (hrun : s1.status = .Running) {m : Memory}
    (hC : (P env.pl ex).CodeLoaded m)
    {r : BitVec 5 → BitVec 64} {S : BitVec 64} {ps : PState} {v : BitVec 5 → BitVec 128}
    {ctx iv av tag np : BitVec 64} {G : SepProp} {Q : State → Prop}
    (hal : S &&& 0b1111#64 = 0#64) (hrng : (S - 5424#64).toNat + 5440 ≤ 2 ^ 48)
    (hbl : B.Bnd (Lent env.pl))
    (hctx : CtxOk env.pl .xchacha x.key x.tl x.c) (hnoal : ∀ v ∈ g.vs, v.NoAlias)
    (hsh : g.InsideShape) (hsz : g.Sized)
    (r0 : r 0#5 = ctx) (r1 : r 1#5 = iv) (r2 : (r 2#5).toNat = g.vs.length) (r3 : r 3#5 = np)
    (r4 : (r 4#5).toNat = g.nonce.length) (r5 : r 5#5 = tag) (r6 : (r 6#5).toNat = g.tagBuf.length)
    (hd0 : Extra.Ok g tag er ∧ ∃ F0 : SepProp, s0.mem ⊨ DX g er tag ∗ F0)
    (hm : m ⊨ MPre env x g er s0 ctx iv av tag np ∗ wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗
      memRegion (S - 5424#64) 5424 ∗ Lent env.pl ∗ G)
    (hk : ∀ sf : State, Ret (P env.pl ex) r S v sf →
      (sf.mem ⊨ MPost env .xchacha x g er ctx iv av tag np sf ∗
        wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗ memRegion (S - 5424#64) 5424 ∗ Lent env.pl ∗ G) →
      Reach cpu (P env.pl ex) sf Q)
    (hoom : g.q = none → xOpenvFails x.key x.tl g →
      ∀ sf : State, sf.status = .OutOfMemory → (sf.mem ⊨ G) → Q sf) :
    Reach cpu (P env.pl ex) (mkS s1 (bsslAeadLib.fnAddr env.pl xOpenvSym) r S ps m v) Q := by
  have hX := ChachaPolyPubfam.rx_aead_xchacha20_poly1305
  have hfr : fr "aead_xchacha20_poly1305_openv_detached" = 5424 := rfl
  have q0 : (mkS s1 (lib.fnAddr env.pl xOpenvSym) r S ps m v).readReg64 .x0 = ctx := r0
  have q1 : (mkS s1 (lib.fnAddr env.pl xOpenvSym) r S ps m v).readReg64 .x1 = iv := r1
  have q2 : (mkS s1 (lib.fnAddr env.pl xOpenvSym) r S ps m v).readReg64 .x2 = r 2#5 := rfl
  have q3 : (mkS s1 (lib.fnAddr env.pl xOpenvSym) r S ps m v).readReg64 .x3 = np := r3
  have q4 : (mkS s1 (lib.fnAddr env.pl xOpenvSym) r S ps m v).readReg64 .x4 = r 4#5 := rfl
  have q5 : (mkS s1 (lib.fnAddr env.pl xOpenvSym) r S ps m v).readReg64 .x5 = tag := r5
  have q6 : (mkS s1 (lib.fnAddr env.pl xOpenvSym) r S ps m v).readReg64 .x6 = r 6#5 := rfl
  -- the transport
  obtain ⟨hok, F0, hd0⟩ := hd0
  have hsame : SameOn s0.mem m (rsOf g tag er) := by
    refine sameOn_call hnoal hok hd0 (F1 := W (bytesIn x.ro ctx x.c) ∗
      W (arraysPre g.roI g.roA iv av g.vs g.as) ∗ W (aadPre s0 (rsOf g tag er) g.as) ∗
      W (argPre g.nonceAt s0 (rsOf g tag er) np g.nonce) ∗ W (libState repC env g.q) ∗
      wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗ memRegion (S - 5424#64) 5424 ∗ Lent env.pl ∗ G) ?_
    have h1 := B.unwithin (Satisfies.of_eq hm (by simp only [MPre]; ac_rfl) : m ⊨ W (iovecsPre g.vs) ∗
      (W (bytesIn g.roT tag g.tagBuf) ∗ W (Extra.own g er) ∗ W (bytesIn x.ro ctx x.c) ∗
      W (arraysPre g.roI g.roA iv av g.vs g.as) ∗ W (aadPre s0 (rsOf g tag er) g.as) ∗
      W (argPre g.nonceAt s0 (rsOf g tag er) np g.nonce) ∗ W (libState repC env g.q) ∗
      wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗ memRegion (S - 5424#64) 5424 ∗ Lent env.pl ∗ G))
    have h2 := B.unwithin (Satisfies.of_eq h1 (by ac_rfl) : m ⊨ W (bytesIn g.roT tag g.tagBuf) ∗
      (iovecsPre g.vs ∗ W (Extra.own g er) ∗ W (bytesIn x.ro ctx x.c) ∗
      W (arraysPre g.roI g.roA iv av g.vs g.as) ∗ W (aadPre s0 (rsOf g tag er) g.as) ∗
      W (argPre g.nonceAt s0 (rsOf g tag er) np g.nonce) ∗ W (libState repC env g.q) ∗
      wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗ memRegion (S - 5424#64) 5424 ∗ Lent env.pl ∗ G))
    have h3 := B.unwithin (Satisfies.of_eq h2 (by ac_rfl) : m ⊨ W (Extra.own g er) ∗
      (bytesIn g.roT tag g.tagBuf ∗ iovecsPre g.vs ∗ W (bytesIn x.ro ctx x.c) ∗
      W (arraysPre g.roI g.roA iv av g.vs g.as) ∗ W (aadPre s0 (rsOf g tag er) g.as) ∗
      W (argPre g.nonceAt s0 (rsOf g tag er) np g.nonce) ∗ W (libState repC env g.q) ∗
      wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗ memRegion (S - 5424#64) 5424 ∗ Lent env.pl ∗ G))
    exact Satisfies.of_eq h3 (by simp only [DX]; ac_rfl)
  -- `av` read back
  have hav : m.read64 S = av := by
    have := words_read0' (readable_of_rw (Satisfies.of_eq hm (by simp only [MPre]; ac_rfl) :
      m ⊨ wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗ (MPre env x g er s0 ctx iv av tag np ∗
        memRegion (S - 5424#64) 5424 ∗ Lent env.pl ∗ G)))
    exact this
  -- the bounds of the new pieces
  have bw : B.Bnd (wordsAt S [av, BitVec.ofNat 64 g.as.length]) := by
    unfold wordsAt
    refine B.Bnd_bytes _ _ ?_
    rw [wordsAt_len]; unfold UserSpace.Range; simp only [List.length_cons, List.length_nil]
    bv_omega
  have bf : B.Bnd (memRegion (S - 5424#64) 5424) := by
    refine B.Bnd_memRegion _ _ ?_
    unfold UserSpace.Range; omega
  refine call_codeOk_gen ((x.c, x.key, x.tl, x.ro, g), er) hX.2 hE rfl G hrun hal hC ?_ ?_ ?_
  · simp only [Spec.allowOomWhen, q0, q1, q2, q3, q4, q5, q6, frame, stackFrame, mkS_sp, hfr]
    rw [pure_sepConj_eq _ ⟨hctx, hnoal, hsh, hsz, r2, r4, r6, hok⟩]
    simp only [MPre] at hm
    have hp := pre_pack (C := bytesIn x.ro ctx x.c) (Ar := arraysPre g.roI g.roA iv av g.vs g.as)
      (I := iovecsPre g.vs) (T := bytesIn g.roT tag g.tagBuf) (L := (Extra.own g er))
      (Lib := libState repC env g.q) (Wd := wordsAt S [av, BitVec.ofNat 64 g.as.length])
      (Fr := memRegion (S - 5424#64) 5424) (Le := Lent env.pl) (G := G)
      (A := aadPre s0 (rsOf g tag er) g.as) (N := argPre g.nonceAt s0 (rsOf g tag er) np g.nonce)
      (Satisfies.of_eq hm (by ac_rfl)) (tr2 (s1 := mkS s1 (lib.fnAddr env.pl xOpenvSym) r S ps m v) hsame)
      bw bf hbl (Entails.trans (Arm.within_merge _ _) (within_exists_intro (fun a =>
        wordsAt S [a, BitVec.ofNat 64 g.as.length] ∗ arraysPre g.roI g.roA iv a g.vs g.as) av))
    exact Satisfies.of_eq hp (by simp only [rsOf, Extra.own]; rfl)
  · intro sf hR hpost
    simp only [Spec.allowOomWhen, q0, q1, q3, q5, frame, stackFrame, mkS_sp, mkS_mem,
      hav, hfr] at hpost
    refine hk sf hR (Satisfies.of_eq hpost (by simp only [MPost, MRes, Extra.own]; ac_rfl))
  · intro sf ho hs
    rcases ho with ⟨⟨_, _, h⟩, _⟩ | ⟨_, hp⟩ | ⟨_, _, hx⟩ | ⟨hoom', hm'⟩
    · exact absurd h hs
    · exact (sat_false hp).elim
    · exact (sat_false hx).elim
    · simp only [UserSpace.Spec.within, withData, Spec.allowOomWhen] at hm'
      obtain ⟨hq, h⟩ := sat_pure_sep.mp hm'
      exact hoom hq.1 hq.2 sf hoom' h

end ChachaPolyPubfam.Open.PartE
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartE
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw
variable {cpu : V2.Cpu} {ex : String → Option (State → State)}
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
/-! # Part E: the method call of `EVP_AEAD_CTX_openv_detached` for ChaCha20-Poly1305

`blr x9` lands on the 12-instruction wrapper `aead_chacha20_poly1305_openv_detached` at `0xb8`: it
saves `x29, x30` at `sp - 16`, reads the tag length (byte 568 of the context), the two words
`[av, na]` openv stored at its `sp`, passes the key (`ctx + 8`) and the three words `[av, na, tl]` to
the glue `chacha20_poly1305_openv_detached` at `0x820` (the imported
`internalOkAll_chacha20_poly1305_openv_detached_readRun_v2`, through its `internalOk` form), restores `x29, x30` and returns. Its 48 bytes
and the glue's 5264-byte frame lie in the 5424 bytes below openv's `sp`. Adapted from Part A. -/
/-! ## Instructions with their values named -/
theorem ex_ldrb_v (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    {b x : BitVec 64} (hb : r n = b) (hr : m.canRead (b + off) 1 = true)
    (hx : (m.read8 (b + off)).zeroExtend 64 = x) :
    execInstWithSvc svc (.ldr .W32 .B8 false (.gpr t) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r t x) sp ps m v := by
  subst hb; rw [ex_ldrb_off t n ht hn off hr, hx]

theorem ex_ldp_gpr_v (a b n : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (hn : n ≠ 31#5)
    (off : BitVec 64) {base x y : BitVec 64} (hbase : r n = base)
    (hr1 : m.canRead (base + off) 8 = true) (hr2 : m.canRead (base + off + 8#64) 8 = true)
    (hx : m.read64 (base + off) = x) (hy : m.read64 (base + off + 8#64) = y) :
    execInstWithSvc svc (.ldp .W64 false (.gpr a) (.gpr b) (.Offset (.gpr n) off))
        (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) (upd (upd r a x) b y) sp ps m v := by
  subst hbase; rw [ex_ldp64_gpr a b n ha hb hn off hr1 hr2, hx, hy]

theorem ex_ldp_sp_v (a b : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) {x y : BitVec 64}
    (hr1 : m.canRead (sp + off) 8 = true) (hr2 : m.canRead (sp + off + 8#64) 8 = true)
    (hx : m.read64 (sp + off) = x) (hy : m.read64 (sp + off + 8#64) = y) :
    execInstWithSvc svc (.ldp .W64 false (.gpr a) (.gpr b) (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd (upd r a x) b y) sp ps m v := by
  rw [ex_ldp64_sp a b ha hb off hal hr1 hr2, hx, hy]

theorem ex_add_imm_v (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) {x : BitVec 64}
    (hx : r n + imm.zeroExtend 64 = x) :
    execInstWithSvc svc (.addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d x) sp ps m v := by
  rw [ex_add_imm d n hd hn imm, hx]

theorem ex_add_gpr_sp_v (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 12) {x : BitVec 64}
    (hx : sp + imm.zeroExtend 64 = x) :
    execInstWithSvc svc (.addSubImm .W64 .ADD (.gpr d) .sp imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d x) sp ps m v := by
  rw [ex_add_gpr_sp d hd imm, hx]

theorem ex_stp_sp_v (a b : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) {x y : BitVec 64} (hx : r a = x) (hy : r b = y)
    (hw1 : m.canWrite (sp + off) 8 = true) (hw2 : m.canWrite (sp + off + 8#64) 8 = true) :
    execInstWithSvc svc (.stp .W64 (.gpr a) (.gpr b) (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps ((m.write64 (sp + off) x).write64 (sp + off + 8#64) y) v := by
  rw [ex_stp64_sp a b ha hb off hal hw1 hw2, hx, hy]

theorem ex_str_sp_v (a : BitVec 5) (ha : a ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) {x : BitVec 64} (hx : r a = x)
    (hw : m.canWrite (sp + off) 8 = true) :
    execInstWithSvc svc (.str .X64 (.gpr a) (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write64 (sp + off) x) v := by
  rw [ex_str64_sp a ha off hal hw, hx]

end ChachaPolyPubfam.Open.PartE
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartE
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw
variable {cpu : V2.Cpu} {ex : String → Option (State → State)}
/-! ## Words and the frame -/
theorem unpack64_leN (v : BitVec 64) : unpack64 v = leN 8 v.toNat := by
  simp only [unpack64, leN, List.range_succ, List.range_zero, List.nil_append, List.map_cons,
    List.map_nil, List.cons_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

theorem wordsAt_cons' (a v : BitVec 64) (vs : List (BitVec 64)) :
    wordsAt a (v :: vs) = (a ↦₆₄ v) ∗ wordsAt (a + 8#64) vs := by
  unfold wordsAt
  rw [List.flatMap_cons, pointsToBytes_append, pointsTo64_eq_bytes, unpack64_leN]
  simp [leN]

theorem words3' (a x y z : BitVec 64) :
    (a ↦₆₄ x) ∗ ((a + 8#64) ↦₆₄ y) ∗ ((a + 8#64 + 8#64) ↦₆₄ z) ⊢ wordsAt a [x, y, z] := by
  rw [wordsAt_cons', wordsAt_cons', wordsAt_cons', show wordsAt (a + 8#64 + 8#64 + 8#64) [] = emp from rfl,
    sepConj_emp]
  exact Entails.refl _

theorem words_region' (a : BitVec 64) (vs : List (BitVec 64)) :
    wordsAt a vs ⊢ memRegion a (8 * vs.length) := by
  unfold wordsAt
  have := bytes_entails_memRegion a (vs.flatMap fun v => leN 8 v.toNat)
  rwa [wordsAt_len] at this

/-- The 5424 bytes below openv's `sp` (`T = sp - 48`): 112 unused, the glue's 5264, then six cells. -/
theorem fr_split {m : Memory} {T : BitVec 64} {F : SepProp} (hm : m ⊨ memRegion (T - 5376#64) 5424 ∗ F) :
    ∃ c0 c1 c2 c3 c4 c5 : BitVec 64, m ⊨ (T ↦₆₄ c0) ∗ ((T + 8#64) ↦₆₄ c1) ∗ ((T + 8#64 + 8#64) ↦₆₄ c2) ∗
      ((T + 32#64) ↦₆₄ c4) ∗ ((T + 32#64 + 8#64) ↦₆₄ c5) ∗
      (memRegion (T - 5376#64) 112 ∗ memRegion (T - 5264#64) 5264 ∗ ((T + 24#64) ↦₆₄ c3)) ∗ F := by
  have e1 : T - 5376#64 + BitVec.ofNat 64 112 = T - 5264#64 := by bv_omega
  have e2 : T - 5264#64 + BitVec.ofNat 64 5264 = T := by bv_omega
  have e3 : T + BitVec.ofNat 64 8 + BitVec.ofNat 64 16 = T + 24#64 := by bv_omega
  have e4 : T + 24#64 + BitVec.ofNat 64 8 = T + 32#64 := by bv_omega
  have h1 := sat_split 112 5312 (by omega) hm
  rw [e1] at h1
  have h2 := sat_split 5264 48 (by omega) (Satisfies.of_eq h1 (by ac_rfl) :
    m ⊨ memRegion (T - 5264#64) 5312 ∗ (memRegion (T - 5376#64) 112 ∗ F))
  rw [e2] at h2
  have h3 := sat_split 8 40 (by omega) (Satisfies.of_eq h2 (by ac_rfl) :
    m ⊨ memRegion T 48 ∗ (memRegion (T - 5264#64) 5264 ∗ memRegion (T - 5376#64) 112 ∗ F))
  obtain ⟨c0, h4⟩ := sat_cell h3
  have h5 := sat_split 16 24 (by omega) (Satisfies.of_eq h4 (by ac_rfl) :
    m ⊨ memRegion (T + BitVec.ofNat 64 8) 40 ∗ ((T ↦₆₄ c0) ∗ memRegion (T - 5264#64) 5264 ∗
      memRegion (T - 5376#64) 112 ∗ F))
  rw [e3] at h5
  obtain ⟨c1, c2, h6⟩ := sat_cells2 h5
  have h7 := sat_split 8 16 (by omega) (Satisfies.of_eq h6 (by ac_rfl) :
    m ⊨ memRegion (T + 24#64) 24 ∗ (((T + BitVec.ofNat 64 8) ↦₆₄ c1) ∗
      ((T + BitVec.ofNat 64 8 + 8#64) ↦₆₄ c2) ∗ (T ↦₆₄ c0) ∗ memRegion (T - 5264#64) 5264 ∗
      memRegion (T - 5376#64) 112 ∗ F))
  obtain ⟨c3, h8⟩ := sat_cell h7
  rw [e4] at h8
  obtain ⟨c4, c5, h9⟩ := sat_cells2 (Satisfies.of_eq h8 (by ac_rfl) :
    m ⊨ memRegion (T + 32#64) 16 ∗ (((T + 24#64) ↦₆₄ c3) ∗ ((T + BitVec.ofNat 64 8) ↦₆₄ c1) ∗
      ((T + BitVec.ofNat 64 8 + 8#64) ↦₆₄ c2) ∗ (T ↦₆₄ c0) ∗ memRegion (T - 5264#64) 5264 ∗
      memRegion (T - 5376#64) 112 ∗ F))
  exact ⟨c0, c1, c2, c3, c4, c5, Satisfies.of_eq h9 (by ac_rfl)⟩

theorem fr_merge {m : Memory} {T a b c c3 c4 c5 : BitVec 64} {F : SepProp}
    (hm : m ⊨ (memRegion (T - 5376#64) 112 ∗ memRegion (T - 5264#64) 5264 ∗ wordsAt T [a, b, c] ∗
      ((T + 24#64) ↦₆₄ c3) ∗ ((T + 32#64) ↦₆₄ c4) ∗ ((T + 32#64 + 8#64) ↦₆₄ c5)) ∗ F) :
    m ⊨ memRegion (T - 5376#64) 5424 ∗ F := by
  have h1 := sat_cells2_region (Satisfies.of_eq hm (by ac_rfl) :
    m ⊨ ((T + 32#64) ↦₆₄ c4) ∗ ((T + 32#64 + 8#64) ↦₆₄ c5) ∗ (wordsAt T [a, b, c] ∗
      ((T + 24#64) ↦₆₄ c3) ∗ memRegion (T - 5376#64) 112 ∗ memRegion (T - 5264#64) 5264 ∗ F))
  have h2 := sat_cell_region (Satisfies.of_eq h1 (by ac_rfl) :
    m ⊨ ((T + 24#64) ↦₆₄ c3) ∗ (memRegion (T + 32#64) 16 ∗ wordsAt T [a, b, c] ∗
      memRegion (T - 5376#64) 112 ∗ memRegion (T - 5264#64) 5264 ∗ F))
  have h3 := sat_merge (n := 8) (k := 16) (by bv_omega) (by omega) (by omega) h2
  have h4 := sat_sep_mono (Satisfies.of_eq h3 (by ac_rfl) :
    m ⊨ wordsAt T [a, b, c] ∗ (memRegion (T + 24#64) (8 + 16) ∗
      memRegion (T - 5376#64) 112 ∗ memRegion (T - 5264#64) 5264 ∗ F)) (words_region' T [a, b, c])
  have h5 := sat_merge (n := 24) (k := 24) (b := T + 24#64) (by bv_omega) (by omega) (by omega) h4
  have h6 := sat_merge (n := 5264) (k := 48) (a := T - 5264#64) (b := T) (by bv_omega) (by omega)
    (by omega) (Satisfies.of_eq h5 (by ac_rfl) : m ⊨ memRegion (T - 5264#64) 5264 ∗
      (memRegion T (24 + 24) ∗ memRegion (T - 5376#64) 112 ∗ F))
  exact sat_merge (n := 112) (k := 5312) (a := T - 5376#64) (b := T - 5264#64) (by bv_omega)
    (by omega) (by omega) (Satisfies.of_eq h6 (by ac_rfl) : m ⊨ memRegion (T - 5376#64) 112 ∗
      (memRegion (T - 5264#64) (5264 + 48) ∗ F))

/-! ## Registers -/

theorem kept_wrap {r rc rg : BitVec 5 → BitVec 64}
    (hc : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 29 → rc k = r k)
    (hg : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → rg k = rc k) :
    ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → upd (upd rg 29#5 (r 29#5)) 30#5 (r 30#5) k = r k := by
  intro k h1 h2
  by_cases h29 : k = 29#5
  · subst h29; simp [upd]
  · have h29' : k.toNat ≠ 29 := fun e => h29 (BitVec.eq_of_toNat_eq (by simp [e]))
    have h30 : k ≠ 30#5 := by intro e; subst e; simp at h2
    rw [upd_ne _ _ h30, upd_ne _ _ h29, hg k h1 h2, hc k h1 (by omega)]

theorem zext_ofNat8' (tl : Nat) (h : tl < 256) :
    ((BitVec.ofNat 8 tl).zeroExtend 64 : BitVec 64) = BitVec.ofNat 64 tl := by
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem bytesIn_append' (ro : Bool) (a : BitVec 64) (xs ys : List (BitVec 8)) :
    bytesIn ro a (xs ++ ys) = bytesIn ro a xs ∗ bytesIn ro (a + BitVec.ofNat 64 xs.length) ys := by
  unfold bytesIn; cases ro
  · exact pointsToBytes_append a xs ys
  · exact pointsToBytesRO_append a xs ys

theorem bytesIn_split' (ro : Bool) (a : BitVec 64) (bs : List (BitVec 8)) (n : Nat)
    (hn : n ≤ bs.length) :
    bytesIn ro a bs = bytesIn ro a (bs.take n) ∗ bytesIn ro (a + BitVec.ofNat 64 n) (bs.drop n) := by
  have := bytesIn_append' ro a (bs.take n) (bs.drop n)
  rwa [List.take_append_drop, List.length_take_of_le hn] at this

theorem words_read0 {M : Memory} {a v : BitVec 64} {vs : List (BitVec 64)}
    (h : Readable M a ((v :: vs).flatMap fun w => leN 8 w.toNat)) : M.read64 a = v := by
  rw [List.flatMap_cons] at h
  have := read64_leN h 0 (by simp [leN_length]) v (take8_0 _ _ (leN_length _ _))
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this

theorem reach_gen_regs {p : Program} {Q : State → Prop} {s : State} {pc : BitVec 64}
    {r' : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    (h : ∀ RR : BitVec 5 → BitVec 64, RR = r' → Reach cpu p (mkS s pc RR sp ps m v) Q) :
    Reach cpu p (mkS s pc r' sp ps m v) Q := h _ rfl

theorem r32_x0_upd (s0 : State) (pc sp : BitVec 64) (r : BitVec 5 → BitVec 64) (ps : PState)
    (m : Memory) (v : BitVec 5 → BitVec 128) (a b : BitVec 64) :
    (mkS s0 pc (upd (upd r 29#5 a) 30#5 b) sp ps m v).readReg32 .x0 =
      (mkS s0 pc r sp ps m v).readReg32 .x0 := by
  show ((upd (upd r 29#5 a) 30#5 b) 0#5).truncate 32 = (r 0#5).truncate 32
  simp [upd]

/-- The two stack words. -/
theorem words2_read {M : Memory} {sp av w : BitVec 64}
    (h : Readable M sp ([av, w].flatMap fun v => leN 8 v.toNat)) :
    M.canRead (sp + BitVec.ofNat 64 0) 8 = true ∧ M.read64 (sp + BitVec.ofNat 64 0) = av ∧
    M.canRead (sp + BitVec.ofNat 64 8) 8 = true ∧ M.read64 (sp + BitVec.ofNat 64 8) = w := by
  have e : [av, w].flatMap (fun v => leN 8 v.toNat) = leN 8 av.toNat ++ leN 8 w.toNat := by
    simp
  rw [e] at h
  have hl : (leN 8 av.toNat ++ leN 8 w.toNat).length = 16 := by simp [leN_length]
  exact ⟨canRead_at h 0 8 (by omega), read64_leN h 0 (by omega) _ (take8_0 _ _ (leN_length _ _)),
    canRead_at h 8 8 (by omega),
    read64_leN h 8 (by omega) _ (take8_8' _ _ (leN_length _ _) (leN_length _ _))⟩

/-! ## Reads from openv's frame -/
theorem rd_ctx {env : LibEnv} {x : CtxG} {g : VecG} {er : Extra} {s0 : State}
    {ctx iv av tag np : BitVec 64} {M : Memory} {X Y : SepProp} {S : BitVec 64} {ws : List (BitVec 64)}
    (h : M ⊨ X ∗ (wordsAt S ws ∗ MPre env x g er s0 ctx iv av tag np ∗ Y)) : Readable M ctx x.c := by
  refine readable_of_bytesIn (B.unwithin (Satisfies.of_eq h (by simp only [MPre, W]; ac_rfl) :
    M ⊨ W (bytesIn x.ro ctx x.c) ∗ (X ∗ wordsAt S ws ∗ (W (arraysPre g.roI g.roA iv av g.vs g.as) ∗
      W (iovecsPre g.vs) ∗ W (aadPre s0 (rsOf g tag er) g.as) ∗
      W (bytesIn g.roT tag g.tagBuf) ∗ W (Extra.own g er) ∗
      W (argPre g.nonceAt s0 (rsOf g tag er) np g.nonce) ∗
      W (libState repC env g.q)) ∗ Y)))

theorem rd_words {M : Memory} {X Y : SepProp} {S a b : BitVec 64}
    (h : M ⊨ X ∗ (wordsAt S [a, b] ∗ Y)) :
    M.canRead S 8 = true ∧ M.read64 S = a ∧ M.canRead (S + 8#64) 8 = true ∧ M.read64 (S + 8#64) = b := by
  have := words2_read (readable_of_rw (Satisfies.of_eq h (by ac_rfl) : M ⊨ wordsAt S [a, b] ∗ (X ∗ Y)))
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  exact this

/-! ## The glue call -/
/-- What the glue takes: as `MPre`, with the key at `ka` for the context. -/
abbrev GPre (env : LibEnv) (x : CtxG) (g : VecG) (er : Extra) (s0 : State)
    (ka iv av tag np : BitVec 64) : SepProp :=
  W (bytesIn x.ro ka x.key) ∗ W (arraysPre g.roI g.roA iv av g.vs g.as) ∗ W (iovecsPre g.vs) ∗
  W (aadPre s0 (rsOf g tag er) g.as) ∗ W (bytesIn g.roT tag g.tagBuf) ∗ W (Extra.own g er) ∗
  W (argPre g.nonceAt s0 (rsOf g tag er) np g.nonce) ∗ W (libState repC env g.q)

/-- What the glue gives back. -/
abbrev GPost (env : LibEnv) (x : CtxG) (g : VecG) (er : Extra) (ka iv av tag np : BitVec 64)
    (sf : State) : SepProp :=
  bytesIn x.ro ka x.key ∗ arraysPre g.roI g.roA iv av g.vs g.as ∗ aadPost g.as ∗
  argPost g.nonceAt np g.nonce ∗ bytesIn g.roT tag g.tagBuf ∗ (Extra.own g er) ∗
  MRes env .chacha x g (sf.readReg32 .x0)

/-- The call to `chacha20_poly1305_openv_detached` (at `0x820`). -/
theorem glue_call {env : LibEnv} (hE : EnvOk cpu env ex) (x : CtxG) (g : VecG) (er : Extra)
    (s0 : State) {s1 : State} (hrun : s1.status = .Running) {M : Memory}
    (hC : (P env.pl ex).CodeLoaded M)
    {RR : BitVec 5 → BitVec 64} {T : BitVec 64} {ps : PState} {v : BitVec 5 → BitVec 128}
    {ka iv av tag np : BitVec 64} {Fc : SepProp} {Q : State → Prop}
    (hal : T &&& 0b1111#64 = 0#64)
    (bw : B.Bnd (wordsAt T [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 x.tl]))
    (bf : B.Bnd (memRegion (T - 5264#64) 5264)) (hbl : B.Bnd (Lent env.pl))
    (hkl : x.key.length = 32) (htl1 : 1 ≤ x.tl) (htl16 : x.tl ≤ 16)
    (hnoal : ∀ v ∈ g.vs, v.NoAlias) (hsh : g.InsideShape) (hsz : g.Sized)
    (q0 : RR 0#5 = ka) (q1 : RR 1#5 = iv) (q2 : (RR 2#5).toNat = g.vs.length) (q3 : RR 3#5 = np)
    (q4 : (RR 4#5).toNat = g.nonce.length) (q5 : RR 5#5 = tag) (q6 : (RR 6#5).toNat = g.tagBuf.length)
    (hd0 : Extra.Ok g tag er ∧ ∃ F0 : SepProp, s0.mem ⊨ DX g er tag ∗ F0)
    (hm : M ⊨ GPre env x g er s0 ka iv av tag np ∗
      wordsAt T [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 x.tl] ∗
      memRegion (T - 5264#64) 5264 ∗ Lent env.pl ∗ Fc)
    (hk : ∀ sf : State, Ret (P env.pl ex) RR T v sf →
      (sf.mem ⊨ GPost env x g er ka iv av tag np sf ∗
        wordsAt T [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 x.tl] ∗
        memRegion (T - 5264#64) 5264 ∗ Lent env.pl ∗ Fc) → Reach cpu (P env.pl ex) sf Q)
    (hoom : g.q = none → gOpenvFails x.key x.tl g →
      ∀ sf : State, sf.status = .OutOfMemory → (sf.mem ⊨ Fc) → Q sf) :
    Reach cpu (P env.pl ex) (mkS s1 (A env.pl 2080) RR T ps M v) Q := by
  have hG := ChachaPolyPubfam.rx_chacha20_poly1305
  have hfr : fr "chacha20_poly1305_openv_detached" = 5264 := rfl
  have hfn : lib.fnAddr env.pl glueOpenvSym = A env.pl 2080 :=
    fnAddr_of (by unfold glueOpenvSym bsslAeadText; decide +kernel)
  have p0 : (mkS s1 (A env.pl 2080) RR T ps M v).readReg64 .x0 = ka := q0
  have p1 : (mkS s1 (A env.pl 2080) RR T ps M v).readReg64 .x1 = iv := q1
  have p2 : (mkS s1 (A env.pl 2080) RR T ps M v).readReg64 .x2 = RR 2#5 := rfl
  have p3 : (mkS s1 (A env.pl 2080) RR T ps M v).readReg64 .x3 = np := q3
  have p4 : (mkS s1 (A env.pl 2080) RR T ps M v).readReg64 .x4 = RR 4#5 := rfl
  have p5 : (mkS s1 (A env.pl 2080) RR T ps M v).readReg64 .x5 = tag := q5
  have p6 : (mkS s1 (A env.pl 2080) RR T ps M v).readReg64 .x6 = RR 6#5 := rfl
  obtain ⟨hok, F0, hd0⟩ := hd0
  have hsame : SameOn s0.mem M (rsOf g tag er) := by
    refine sameOn_call hnoal hok hd0 (F1 := W (bytesIn x.ro ka x.key) ∗
      W (arraysPre g.roI g.roA iv av g.vs g.as) ∗ W (aadPre s0 (rsOf g tag er) g.as) ∗
      W (argPre g.nonceAt s0 (rsOf g tag er) np g.nonce) ∗ W (libState repC env g.q) ∗
      wordsAt T [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 x.tl] ∗
      memRegion (T - 5264#64) 5264 ∗ Lent env.pl ∗ Fc) ?_
    have h1 := B.unwithin (Satisfies.of_eq hm (by simp only [GPre]; ac_rfl) : M ⊨ W (iovecsPre g.vs) ∗
      (W (bytesIn g.roT tag g.tagBuf) ∗ W (Extra.own g er) ∗ W (bytesIn x.ro ka x.key) ∗
      W (arraysPre g.roI g.roA iv av g.vs g.as) ∗ W (aadPre s0 (rsOf g tag er) g.as) ∗
      W (argPre g.nonceAt s0 (rsOf g tag er) np g.nonce) ∗ W (libState repC env g.q) ∗
      wordsAt T [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 x.tl] ∗
      memRegion (T - 5264#64) 5264 ∗ Lent env.pl ∗ Fc))
    have h2 := B.unwithin (Satisfies.of_eq h1 (by ac_rfl) : M ⊨ W (bytesIn g.roT tag g.tagBuf) ∗
      (iovecsPre g.vs ∗ W (Extra.own g er) ∗ W (bytesIn x.ro ka x.key) ∗
      W (arraysPre g.roI g.roA iv av g.vs g.as) ∗ W (aadPre s0 (rsOf g tag er) g.as) ∗
      W (argPre g.nonceAt s0 (rsOf g tag er) np g.nonce) ∗ W (libState repC env g.q) ∗
      wordsAt T [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 x.tl] ∗
      memRegion (T - 5264#64) 5264 ∗ Lent env.pl ∗ Fc))
    have h3 := B.unwithin (Satisfies.of_eq h2 (by ac_rfl) : M ⊨ W (Extra.own g er) ∗
      (bytesIn g.roT tag g.tagBuf ∗ iovecsPre g.vs ∗ W (bytesIn x.ro ka x.key) ∗
      W (arraysPre g.roI g.roA iv av g.vs g.as) ∗ W (aadPre s0 (rsOf g tag er) g.as) ∗
      W (argPre g.nonceAt s0 (rsOf g tag er) np g.nonce) ∗ W (libState repC env g.q) ∗
      wordsAt T [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 x.tl] ∗
      memRegion (T - 5264#64) 5264 ∗ Lent env.pl ∗ Fc))
    exact Satisfies.of_eq h3 (by simp only [DX]; ac_rfl)
  have hav : M.read64 T = av := words_read0 (readable_of_rw (Satisfies.of_eq hm (by ac_rfl) :
    M ⊨ wordsAt T [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 x.tl] ∗
      (GPre env x g er s0 ka iv av tag np ∗ memRegion (T - 5264#64) 5264 ∗ Lent env.pl ∗ Fc)))
  refine call_codeOk_gen ((x.key, x.ro, x.tl, g), er) hG.2 hE hfn.symm Fc hrun hal hC ?_ ?_ ?_
  · simp only [Spec.allowOomWhen, p0, p1, p2, p3, p4, p5, p6, frame, stackFrame, mkS_sp, hfr]
    rw [pure_sepConj_eq _ ⟨hkl, htl1, htl16, hnoal, hsh, hsz, q2, q4, q6, hok⟩]
    simp only [GPre] at hm
    have hp := pre_pack (C := bytesIn x.ro ka x.key) (Ar := arraysPre g.roI g.roA iv av g.vs g.as)
      (I := iovecsPre g.vs) (T := bytesIn g.roT tag g.tagBuf) (L := (Extra.own g er))
      (Lib := libState repC env g.q)
      (Wd := wordsAt T [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 x.tl])
      (Fr := memRegion (T - 5264#64) 5264) (Le := Lent env.pl) (G := Fc)
      (A := aadPre s0 (rsOf g tag er) g.as) (N := argPre g.nonceAt s0 (rsOf g tag er) np g.nonce)
      (Satisfies.of_eq hm (by ac_rfl)) (tr2 (s1 := mkS s1 (A env.pl 2080) RR T ps M v) hsame)
      bw bf hbl (Entails.trans (Arm.within_merge _ _) (within_exists_intro (fun a =>
        wordsAt T [a, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 x.tl] ∗
          arraysPre g.roI g.roA iv a g.vs g.as) av))
    exact Satisfies.of_eq hp (by simp only [rsOf, Extra.own]; rfl)
  · intro sf hR hpost
    simp only [Spec.allowOomWhen, p0, p1, p3, p5, frame, stackFrame, mkS_sp, mkS_mem,
      hav, hfr] at hpost
    exact hk sf hR (Satisfies.of_eq hpost
      (by simp only [GPost, MRes, openErr, Kind.stream, Kind.tag, Extra.own]; ac_rfl))
  · intro sf ho hs
    rcases ho with ⟨⟨_, _, h⟩, _⟩ | ⟨_, hp⟩ | ⟨_, _, hx⟩ | ⟨hoom', hm'⟩
    · exact absurd h hs
    · exact (sat_false hp).elim
    · exact (sat_false hx).elim
    · simp only [UserSpace.Spec.within, withData, Spec.allowOomWhen] at hm'
      obtain ⟨hq, h⟩ := sat_pure_sep.mp hm'
      exact hoom hq.1 hq.2 sf hoom' h

/-- The call to `aead_chacha20_poly1305_openv_detached` (the wrapper at `0xb8`). -/
theorem meth_c {env : LibEnv} (hE : EnvOk cpu env ex) (x : CtxG) (g : VecG) (er : Extra)
    (s0 : State) {s1 : State} (hrun : s1.status = .Running) {m : Memory}
    (hC : (P env.pl ex).CodeLoaded m)
    {r : BitVec 5 → BitVec 64} {S : BitVec 64} {ps : PState} {v : BitVec 5 → BitVec 128}
    {ctx iv av tag np : BitVec 64} {G : SepProp} {Q : State → Prop}
    (hal : S &&& 0b1111#64 = 0#64) (hrng : (S - 5424#64).toNat + 5440 ≤ 2 ^ 48)
    (hbl : B.Bnd (Lent env.pl))
    (hctx : CtxOk env.pl .chacha x.key x.tl x.c) (hnoal : ∀ v ∈ g.vs, v.NoAlias)
    (hsh : g.InsideShape) (hsz : g.Sized)
    (r0 : r 0#5 = ctx) (r1 : r 1#5 = iv) (r2 : (r 2#5).toNat = g.vs.length) (r3 : r 3#5 = np)
    (r4 : (r 4#5).toNat = g.nonce.length) (r5 : r 5#5 = tag) (r6 : (r 6#5).toNat = g.tagBuf.length)
    (hd0 : Extra.Ok g tag er ∧ ∃ F0 : SepProp, s0.mem ⊨ DX g er tag ∗ F0)
    (hm : m ⊨ MPre env x g er s0 ctx iv av tag np ∗ wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗
      memRegion (S - 5424#64) 5424 ∗ Lent env.pl ∗ G)
    (hk : ∀ sf : State, Ret (P env.pl ex) r S v sf →
      (sf.mem ⊨ MPost env .chacha x g er ctx iv av tag np sf ∗
        wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗ memRegion (S - 5424#64) 5424 ∗ Lent env.pl ∗ G) →
      Reach cpu (P env.pl ex) sf Q)
    (hoom : g.q = none → gOpenvFails x.key x.tl g →
      ∀ sf : State, sf.status = .OutOfMemory → (sf.mem ⊨ G) → Q sf) :
    Reach cpu (P env.pl ex) (St env.pl s1 0xb8 r S ps m v) Q := by
  have hP := placeable hE
  obtain ⟨hlen0, _, hkl, hkey, htlb, htl1, htl16⟩ := hctx
  have hlen : x.c.length = 576 := hlen0
  have htl : x.c[568]'(by omega) = BitVec.ofNat 8 x.tl := by
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at htlb
  have hsplit : bytesIn x.ro ctx x.c = bytesIn x.ro ctx (x.c.take 8) ∗
      (bytesIn x.ro (ctx + 8#64) x.key ∗ bytesIn x.ro (ctx + 8#64 + 32#64) ((x.c.drop 8).drop 32)) := by
    rw [bytesIn_split' x.ro ctx x.c 8 (by omega),
      bytesIn_split' x.ro (ctx + BitVec.ofNat 64 8) (x.c.drop 8) 32 (by simp; omega), hkey]
  have halT : (S - 48#64) &&& 0b1111#64 = 0#64 := align_sub S 48 (by decide) (by decide) hal
  have hS48 : S - 5424#64 = S - 48#64 - 5376#64 := by bv_omega
  have bw : B.Bnd (wordsAt (S - 48#64) [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 x.tl]) := by
    unfold wordsAt
    refine B.Bnd_bytes _ _ ?_
    rw [wordsAt_len]; unfold UserSpace.Range; simp only [List.length_cons, List.length_nil]
    bv_omega
  have bf : B.Bnd (memRegion (S - 48#64 - 5264#64) 5264) := by
    refine B.Bnd_memRegion _ _ ?_
    unfold UserSpace.Range; bv_omega
  have eA : S - 48#64 + 32#64 + 16#64 = S := by bv_omega
  have eR : S - 48#64 + 48#64 = S := by bv_omega
  rw [hS48] at hm hk
  generalize hT : S - 48#64 = T at hm hk halT bw bf eA eR
  obtain ⟨c0, c1, c2, c3, c4, c5, hm1⟩ := fr_split (Satisfies.of_eq hm (by ac_rfl) :
    m ⊨ memRegion (T - 5376#64) 5424 ∗ (wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗
      MPre env x g er s0 ctx iv av tag np ∗ Lent env.pl ∗ G))
  -- 0: sub sp, sp, #48
  refine go hP hrun hC sl_W 0 _ (by rfl) (ex_sub_sp 0x030#12) ?_
  rw [A4, show (0x030#12 : BitVec 12).zeroExtend 64 = 48#64 from rfl, hT]
  -- 1: stp x29, x30, [sp, #32]
  obtain ⟨w1, w2, n1⟩ := stp_sat (x := r 29#5) (y := r 30#5) (Satisfies.of_eq hm1 (by ac_rfl) :
    m ⊨ ((T + 32#64) ↦₆₄ c4) ∗ ((T + 32#64 + 8#64) ↦₆₄ c5) ∗
      (((T ↦₆₄ c0) ∗ ((T + 8#64) ↦₆₄ c1) ∗ ((T + 8#64 + 8#64) ↦₆₄ c2)) ∗
      (wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗ MPre env x g er s0 ctx iv av tag np ∗
        (memRegion (T - 5376#64) 112 ∗ memRegion (T - 5264#64) 5264 ∗ ((T + 24#64) ↦₆₄ c3)) ∗
        Lent env.pl ∗ G)))
  refine goC hP hrun hC sl_W 1 _ (by rfl)
    (ex_stp64_sp 29#5 30#5 (by decide) (by decide) 32#64 halT w1 w2) (fun hC1 => ?_)
  rw [A4]
  generalize (m.write64 (T + 32#64) (r 29#5)).write64 (T + 32#64 + 8#64) (r 30#5) = M1 at n1 hC1 ⊢
  -- 2: add x29, sp, #32
  refine go hP hrun hC1 sl_W 2 _ (by rfl)
    (ex_add_gpr_sp_v 29#5 (by decide) 0x020#12 (x := T + 32#64) rfl) ?_
  rw [A4]
  -- 3: ldrb w10, [x0, #0x238]
  have n1' : M1 ⊨ (((T + 32#64) ↦₆₄ r 29#5) ∗ ((T + 32#64 + 8#64) ↦₆₄ r 30#5) ∗
      ((T ↦₆₄ c0) ∗ ((T + 8#64) ↦₆₄ c1) ∗ ((T + 8#64 + 8#64) ↦₆₄ c2))) ∗
      (wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗ MPre env x g er s0 ctx iv av tag np ∗
        ((memRegion (T - 5376#64) 112 ∗ memRegion (T - 5264#64) 5264 ∗ ((T + 24#64) ↦₆₄ c3)) ∗
        Lent env.pl ∗ G)) := Satisfies.of_eq n1 (by ac_rfl)
  have hrc := rd_ctx n1'
  have hb568 := (hrc 568 (by omega)).1
  have hcr := canRead_slice hrc 568 1 (by omega)
  refine go hP hrun hC1 sl_W 3 _ (by rfl) (ex_ldrb_v 10#5 0#5 (by decide) (by decide) 0x238#64
    (b := ctx) (x := BitVec.ofNat 64 x.tl) (by simp [upd, r0]) hcr
    (by rw [hb568, htl, zext_ofNat8' _ (by omega)])) ?_
  rw [A4]
  -- 4: ldp x8, x9, [x29, #16]
  have hw := rd_words n1'
  refine go hP hrun hC1 sl_W 4 _ (by rfl) (ex_ldp_gpr_v 8#5 9#5 29#5 (by decide) (by decide)
    (by decide) 16#64 (base := T + 32#64) (x := av) (y := BitVec.ofNat 64 g.as.length) (by simp [upd])
    (by rw [eA]; exact hw.1) (by rw [eA]; exact hw.2.2.1) (by rw [eA]; exact hw.2.1)
    (by rw [eA]; exact hw.2.2.2)) ?_
  rw [A4]
  -- 5: add x0, x0, #8
  refine go hP hrun hC1 sl_W 5 _ (by rfl) (ex_add_imm_v 0#5 0#5 (by decide) (by decide) 0x008#12
    (x := ctx + 8#64) (by simp [upd, r0])) ?_
  rw [A4]
  -- 6: stp x9, x10, [sp, #8]
  obtain ⟨w3, w4, n2⟩ := stp_sat (x := BitVec.ofNat 64 g.as.length) (y := BitVec.ofNat 64 x.tl)
    (Satisfies.of_eq n1 (by ac_rfl) : M1 ⊨ ((T + 8#64) ↦₆₄ c1) ∗ ((T + 8#64 + 8#64) ↦₆₄ c2) ∗
      (((T + 32#64) ↦₆₄ r 29#5) ∗ ((T + 32#64 + 8#64) ↦₆₄ r 30#5) ∗ (T ↦₆₄ c0) ∗
      (wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗ MPre env x g er s0 ctx iv av tag np ∗
        (memRegion (T - 5376#64) 112 ∗ memRegion (T - 5264#64) 5264 ∗ ((T + 24#64) ↦₆₄ c3)) ∗
        Lent env.pl ∗ G)))
  refine goC hP hrun hC1 sl_W 6 _ (by rfl) (ex_stp_sp_v 9#5 10#5 (by decide) (by decide) 8#64 halT
    (x := BitVec.ofNat 64 g.as.length) (y := BitVec.ofNat 64 x.tl) (by simp [upd]) (by simp [upd])
    w3 w4) (fun hC2 => ?_)
  rw [A4]
  generalize (M1.write64 (T + 8#64) (BitVec.ofNat 64 g.as.length)).write64 (T + 8#64 + 8#64)
    (BitVec.ofNat 64 x.tl) = M2 at n2 hC2 ⊢
  -- 7: str x8, [sp]
  have n2' : M2 ⊨ (T ↦₆₄ c0) ∗ ((((T + 8#64) ↦₆₄ BitVec.ofNat 64 g.as.length) ∗
      ((T + 8#64 + 8#64) ↦₆₄ BitVec.ofNat 64 x.tl)) ∗
      ((T + 32#64) ↦₆₄ r 29#5) ∗ ((T + 32#64 + 8#64) ↦₆₄ r 30#5) ∗
      (wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗ MPre env x g er s0 ctx iv av tag np ∗
        (memRegion (T - 5376#64) 112 ∗ memRegion (T - 5264#64) 5264 ∗ ((T + 24#64) ↦₆₄ c3)) ∗
        Lent env.pl ∗ G)) := Satisfies.of_eq n2 (by ac_rfl)
  have hw5 := (sat64_read n2').2.2
  have n3 := sat64_write n2' av
  refine goC hP hrun hC2 sl_W 7 _ (by rfl) (ex_str_sp_v 8#5 (by decide) 0#64 halT (x := av)
    (by simp [upd]) (by rw [BitVec.add_zero]; exact hw5)) (fun hC3 => ?_)
  rw [A4, BitVec.add_zero]
  rw [BitVec.add_zero] at hC3
  generalize M2.write64 T av = M3 at n3 hC3 ⊢
  -- 8: bl chacha20_poly1305_openv_detached
  refine go_call hP hrun hC3 sl_W 8 216 2080 glueOpenvSym (by decide +kernel) (by decide +kernel)
    (by unfold glueOpenvSym bsslAeadText; decide +kernel) ?_
  refine reach_gen_regs (fun RR hRR => ?_)
  have hne : ∀ k i : BitVec 5, 19 ≤ k.toNat → k.toNat < 29 → (i.toNat < 19 ∨ 29 ≤ i.toNat) → k ≠ i :=
    fun k i h1 h2 hi e => by subst e; omega
  have hcR : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 29 → RR k = r k := by
    intro k h1 h2
    subst hRR
    simp [upd, hne k 30#5 h1 h2 (by decide), hne k 0#5 h1 h2 (by decide),
      hne k 9#5 h1 h2 (by decide), hne k 8#5 h1 h2 (by decide), hne k 10#5 h1 h2 (by decide),
      hne k 29#5 h1 h2 (by decide)]
  have q30 : RR 30#5 = A env.pl 220 := by subst hRR; simp [upd]
  have n4 : M3 ⊨ ((T ↦₆₄ av) ∗ ((T + 8#64) ↦₆₄ BitVec.ofNat 64 g.as.length) ∗
      ((T + 8#64 + 8#64) ↦₆₄ BitVec.ofNat 64 x.tl)) ∗ (W (bytesIn x.ro ctx x.c) ∗
      ((W (arraysPre g.roI g.roA iv av g.vs g.as) ∗ W (iovecsPre g.vs) ∗
      W (aadPre s0 (rsOf g tag er) g.as) ∗ W (bytesIn g.roT tag g.tagBuf) ∗ W (Extra.own g er) ∗
      W (argPre g.nonceAt s0 (rsOf g tag er) np g.nonce) ∗ W (libState repC env g.q)) ∗
      ((T + 32#64) ↦₆₄ r 29#5) ∗ ((T + 32#64 + 8#64) ↦₆₄ r 30#5) ∗
      wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗
      (memRegion (T - 5376#64) 112 ∗ memRegion (T - 5264#64) 5264 ∗ ((T + 24#64) ↦₆₄ c3)) ∗
      Lent env.pl ∗ G)) := Satisfies.of_eq n3 (by simp only [MPre, W]; ac_rfl)
  have n5 := Satisfies.mono (sepConj_mono (words3' T _ _ _) (sepConj_mono
    (Entails.trans (Arm.within_mono (Entails.of_eq hsplit)) (Entails.trans (Arm.within_split _ _)
      (sepConj_mono (Entails.refl _) (Arm.within_split _ _)))) (Entails.refl _))) n4
  refine glue_call hE x g er s0 hrun hC3 (ka := ctx + 8#64) (iv := iv) (av := av) (tag := tag)
    (np := np)
    (Fc := ((T + 32#64) ↦₆₄ r 29#5) ∗ ((T + 32#64 + 8#64) ↦₆₄ r 30#5) ∗
      (W (bytesIn x.ro ctx (x.c.take 8)) ∗ W (bytesIn x.ro (ctx + 8#64 + 32#64) ((x.c.drop 8).drop 32))) ∗
      wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗
      (memRegion (T - 5376#64) 112 ∗ ((T + 24#64) ↦₆₄ c3)) ∗ G)
    halT bw bf hbl hkl htl1 htl16 hnoal hsh hsz
    (by subst hRR; simp [upd]) (by subst hRR; simp [upd, r1]) (by subst hRR; simp [upd, r2])
    (by subst hRR; simp [upd, r3]) (by subst hRR; simp [upd, r4]) (by subst hRR; simp [upd, r5])
    (by subst hRR; simp [upd, r6]) hd0
    (Satisfies.of_eq n5 (by simp only [GPre, W]; ac_rfl)) ?_ ?_
  · intro sf hret hpost
    refine Reach.congr (mkS_of_ret hret (pc := A env.pl 220) q30) ?_
    obtain ⟨x29, c29, x30, c30⟩ := pop2 (Satisfies.of_eq hpost (by ac_rfl) :
      sf.mem ⊨ ((T + 32#64) ↦₆₄ r 29#5) ∗ ((T + 32#64 + 8#64) ↦₆₄ r 30#5) ∗
        (GPost env x g er (ctx + 8#64) iv av tag np sf ∗
        wordsAt T [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 x.tl] ∗
        memRegion (T - 5264#64) 5264 ∗ Lent env.pl ∗
        (W (bytesIn x.ro ctx (x.c.take 8)) ∗ W (bytesIn x.ro (ctx + 8#64 + 32#64) ((x.c.drop 8).drop 32))) ∗
        wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗
        (memRegion (T - 5376#64) 112 ∗ ((T + 24#64) ↦₆₄ c3)) ∗ G))
    refine go hP hret.running hret.code sl_W 9 _ (by rfl)
      (ex_ldp_sp_v 29#5 30#5 (by decide) (by decide) 32#64 halT c29 c30 x29 x30) ?_
    rw [A4]
    refine go hP hret.running hret.code sl_W 10 _ (by rfl) (ex_add_sp 0x030#12) ?_
    rw [A4, show (0x030#12 : BitVec 12).zeroExtend 64 = 48#64 from rfl, eR]
    refine go hP hret.running hret.code sl_W 11 _ (by rfl) ex_ret ?_
    refine hk _ ⟨hret.running, by simp, rfl, kept_wrap hcR hret.kept, hret.vkept, hret.code⟩ ?_
    have e0 : (mkS sf (upd (upd sf.regs.regs 29#5 (r 29#5)) 30#5 (r 30#5) 30#5)
        (upd (upd sf.regs.regs 29#5 (r 29#5)) 30#5 (r 30#5)) S sf.pstate sf.mem
        sf.vregs.regs).readReg32 .x0 = sf.readReg32 .x0 :=
      r32_x0_upd sf _ S sf.regs.regs sf.pstate sf.mem sf.vregs.regs _ _
    have hp2 : sf.mem ⊨ (memRegion (T - 5376#64) 112 ∗ memRegion (T - 5264#64) 5264 ∗
        wordsAt T [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 x.tl] ∗ ((T + 24#64) ↦₆₄ c3) ∗
        ((T + 32#64) ↦₆₄ r 29#5) ∗ ((T + 32#64 + 8#64) ↦₆₄ r 30#5)) ∗
        ((W (bytesIn x.ro ctx (x.c.take 8)) ∗ bytesIn x.ro (ctx + 8#64) x.key ∗
          W (bytesIn x.ro (ctx + 8#64 + 32#64) ((x.c.drop 8).drop 32))) ∗
        (arraysPre g.roI g.roA iv av g.vs g.as ∗ aadPost g.as ∗ argPost g.nonceAt np g.nonce ∗
          bytesIn g.roT tag g.tagBuf ∗ (Extra.own g er) ∗ MRes env .chacha x g (sf.readReg32 .x0)) ∗
        wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗ Lent env.pl ∗ G) :=
      Satisfies.of_eq hpost (by simp only [GPost, W]; ac_rfl)
    have hp3 := fr_merge hp2
    have hp4 := Satisfies.mono (sepConj_mono (Entails.refl _) (sepConj_mono
      (Entails.trans (sepConj_mono (Arm.within_elim _) (sepConj_mono (Entails.refl _)
        (Arm.within_elim _))) (Entails.of_eq hsplit.symm)) (Entails.refl _))) hp3
    refine Satisfies.of_eq hp4 ?_
    simp only [MPost, W]
    rw [e0]
    ac_rfl
  · intro hq hs sf hst hF
    exact hoom hq hs sf hst (sat_right (sat_right (sat_right (sat_right (sat_right hF)))))

/-! # Part E: the method dispatch of `EVP_AEAD_CTX_openv_detached` (indices 86–92)

`ldr x9, [x0]` (the context's `aead` pointer, `k`'s method table), `ldr x9, [x9, #0x30]` (the
table's `openv_detached` slot, relocated to the method), `cbz x9` (never taken), `mov x1, x20`,
`mov x2, x19`, `stp x7, x8, [sp]` (the AAD array and its count for the method's stack arguments),
`blr x9`. The table facts are copied from Part A, with slot 48 named. -/
/-! ## The method tables (after Part A) -/
def tableData' : Kind → SymDataInfo
  | .chacha => bsslAeadData[0]'(by decide)
  | .xchacha => bsslAeadData[1]'(by decide)

/-- The bytes of `k`'s table under `pl`. -/
def tbytes' (k : Kind) (pl : Placement) : List (BitVec 8) := bsslAeadLib.patchedData pl (tableData' k)

theorem tableData_mem' (k : Kind) : tableData' k ∈ bsslAeadLib.data.filter (·.readOnly) := by
  cases k <;> simp [tableData', bsslAeadLib, bsslAeadData]

theorem tableData_addr' (k : Kind) (pl : Placement) : pl.ρ (tableData' k).sym = k.table pl := by
  cases k <;> rfl

theorem sat_sepAll_mem' {α : Type} (f : α → SepProp) : ∀ (L : List α) (x : α), x ∈ L →
    ∀ (m : Memory) (R : SepProp), m ⊨ sepAll (L.map f) ∗ R → m ⊨ f x
  | [], _, h, _, _, _ => by cases h
  | [a], x, h, m, R, hm => by
    have : x = a := by simpa using h
    subst this
    exact sat_left hm
  | a :: b :: L, x, h, m, R, hm => by
    have hm' : m ⊨ f a ∗ (sepAll ((b :: L).map f) ∗ R) :=
      Satisfies.of_eq hm (by simp only [List.map_cons, sepAll, sepConj_assoc])
    rcases List.mem_cons.mp h with rfl | h
    · exact sat_left hm'
    · exact sat_sepAll_mem' f (b :: L) x h m R (sat_right hm')

theorem table_readable' {m : Memory} {pl : Placement} {R : SepProp} (k : Kind)
    (h : m ⊨ Lent pl ∗ R) : Readable m (k.table pl) (tbytes' k pl) := by
  have h1 : m ⊨ roData pl ∗ (weakGot pl ∗ R) := Satisfies.of_eq h (by simp only [Lent, sepConj_assoc])
  unfold roData at h1
  have h2 := sat_sepAll_mem' (fun d => pl.ρ d.sym ↦ᵣ bsslAeadLib.patchedData pl d) _ _
    (tableData_mem' k) m _ h1
  rw [tableData_addr'] at h2
  exact readable_of_ro (F := SepProp.emp) (Satisfies.of_eq h2 (sepConj_emp _).symm)

theorem bytesLE8_leN (v : BitVec 64) : bytesLE 8 v = leN 8 v.toNat := by
  apply List.ext_getElem
  · simp [bytesLE, leN]
  · intro i h1 h2
    have hi : i < 8 := by simpa [bytesLE] using h1
    rw [leN8_byte v i hi]
    simp only [bytesLE, List.getElem_map, List.getElem_range]

theorem put8' (p x q new : List (BitVec 8)) (n k : Nat) (hp : p.length = n) (hx : x.length = 8)
    (hk : k = n + 8) : (p ++ (x ++ q)).take n ++ new ++ (p ++ (x ++ q)).drop k = p ++ (new ++ q) := by
  subst hk hp
  rw [List.take_left, ← List.drop_drop, List.drop_left, List.drop_left' hx, List.append_assoc]

/-- The four `abs64` relocations of a method table. -/
theorem patched4' (pl : Placement) (d : SymDataInfo) (s1 s2 s3 s4 : String) (h z1 z2 : List (BitVec 8))
    (x1 x2 x3 x4 tl : List (BitVec 8))
    (hr : d.relocs = [{ off := 8, kind := .abs64, sym := s1 }, { off := 24, kind := .abs64, sym := s2 },
      { off := 40, kind := .abs64, sym := s3 }, { off := 48, kind := .abs64, sym := s4 }])
    (hz : d.zeroTail = 0)
    (hb : d.bytes = h ++ (x1 ++ (z1 ++ (x2 ++ (z2 ++ (x3 ++ (x4 ++ tl)))))))
    (l0 : h.length = 8) (l1 : x1.length = 8) (l2 : z1.length = 8) (l3 : x2.length = 8)
    (l4 : z2.length = 8) (l5 : x3.length = 8) (l6 : x4.length = 8) :
    bsslAeadLib.patchedData pl d =
      h ++ (bytesLE 8 (bsslAeadLib.text.resolve pl s1) ++ (z1 ++
        (bytesLE 8 (bsslAeadLib.text.resolve pl s2) ++ (z2 ++
        (bytesLE 8 (bsslAeadLib.text.resolve pl s3) ++
        (bytesLE 8 (bsslAeadLib.text.resolve pl s4) ++ tl)))))) := by
  have lb : ∀ v : BitVec 64, (bytesLE 8 v).length = 8 := fun v => by simp [bytesLE]
  have a0 : ∀ v : BitVec 64, addSignedAddr v 0 = v := fun v => by
    simp [addSignedAddr]
  simp only [PlacedLib.patchedData, hr, hz, hb, List.foldl_cons, List.foldl_nil,
    PlacedLib.patchDataReloc, a0, List.replicate_zero, List.append_nil]
  generalize e1 : bytesLE 8 (bsslAeadLib.text.resolve pl s1) = n1
  generalize e2 : bytesLE 8 (bsslAeadLib.text.resolve pl s2) = n2
  generalize e3 : bytesLE 8 (bsslAeadLib.text.resolve pl s3) = n3
  generalize e4 : bytesLE 8 (bsslAeadLib.text.resolve pl s4) = n4
  have m1 : n1.length = 8 := by rw [← e1]; exact lb _
  have m2 : n2.length = 8 := by rw [← e2]; exact lb _
  have m3 : n3.length = 8 := by rw [← e3]; exact lb _
  rw [put8' h x1 _ n1 8 16 l0 l1 rfl]
  have q2 := put8' (h ++ (n1 ++ z1)) x2 (z2 ++ (x3 ++ (x4 ++ tl))) n2 24 32 (by simp [l0, m1, l2]) l3 rfl
  simp only [List.append_assoc] at q2 ⊢
  rw [q2]
  have q3 := put8' (h ++ (n1 ++ (z1 ++ (n2 ++ z2)))) x3 (x4 ++ tl) n3 40 48
    (by simp [l0, m1, l2, m2, l4]) l5 rfl
  simp only [List.append_assoc] at q3 ⊢
  rw [q3]
  have q4 := put8' (h ++ (n1 ++ (z1 ++ (n2 ++ (z2 ++ n3))))) x4 tl n4 48 56
    (by simp [l0, m1, l2, m2, l4, m3]) l6 rfl
  simp only [List.append_assoc] at q4 ⊢
  rw [q4]

/-- The `openv_detached` method of `k`. -/
def methSym : Kind → String
  | .chacha => "_ZL37aead_chacha20_poly1305_openv_detachedPK15evp_aead_ctx_stN4bssl4SpanIK15crypto_iovec_stLm18446744073709551615EEENS3_IKhLm18446744073709551615EEES8_NS3_IK14crypto_ivec_stLm18446744073709551615EEE [crypto_cipher_e_chacha20poly1305_cc]"
  | .xchacha => xOpenvSym

/-- Its text offset. -/
def methOff : Kind → Nat
  | .chacha => 0xb8
  | .xchacha => 0xed4

theorem look_meth (k : Kind) : lookup (methSym k) bsslAeadText.symbols = some (methOff k) := by
  cases k
  · unfold methSym methOff bsslAeadText; decide +kernel
  · unfold methSym methOff xOpenvSym bsslAeadText; decide +kernel

theorem resolve_meth (k : Kind) (pl : Placement) :
    bsslAeadLib.text.resolve pl (methSym k) = A pl (methOff k) := by
  rw [lib_text]; unfold CodeBlock.resolve; rw [look_meth]; rfl

theorem fnAddr_x (pl : Placement) : bsslAeadLib.fnAddr pl xOpenvSym = A pl 0xed4 :=
  fnAddr_of (by unfold xOpenvSym bsslAeadText; decide +kernel)

theorem slot48 (h a z1 b z2 c d tl : List (BitVec 8)) (lh : h.length = 8) (la : a.length = 8)
    (l1 : z1.length = 8) (lb : b.length = 8) (l2 : z2.length = 8) (lc : c.length = 8)
    (ld : d.length = 8) :
    ((h ++ (a ++ (z1 ++ (b ++ (z2 ++ (c ++ (d ++ tl))))))).drop 48).take 8 = d := by
  have e : h ++ (a ++ (z1 ++ (b ++ (z2 ++ (c ++ (d ++ tl)))))) =
      (h ++ a ++ z1 ++ b ++ z2 ++ c) ++ (d ++ tl) := by simp only [List.append_assoc]
  rw [e, List.drop_left' (by simp only [List.length_append, lh, la, l1, lb, l2, lc]),
    List.take_append_of_le_length (by rw [ld]), List.take_of_length_le (by rw [ld])]

theorem len72 (h a z1 b z2 c d tl : List (BitVec 8)) (lh : h.length = 8) (la : a.length = 8)
    (l1 : z1.length = 8) (lb : b.length = 8) (l2 : z2.length = 8) (lc : c.length = 8)
    (ld : d.length = 8) (lt : tl.length = 16) :
    (h ++ (a ++ (z1 ++ (b ++ (z2 ++ (c ++ (d ++ tl))))))).length = 72 := by
  simp only [List.length_append, lh, la, l1, lb, l2, lc, ld, lt]

theorem bytesLE_len (v : BitVec 64) : (bytesLE 8 v).length = 8 := by simp [bytesLE]

/-- Slot 48 of `k`'s table holds the method. -/
theorem tbytes_slot (k : Kind) (pl : Placement) :
    (tbytes' k pl).length = 72 ∧ ((tbytes' k pl).drop 48).take 8 = leN 8 (A pl (methOff k)).toNat := by
  unfold tbytes'
  cases k
  · rw [patched4' pl _ _ _ _ (methSym .chacha) [_, _, _, _, 0#8, 0#8, 0#8, 0#8] (zeros 8) (zeros 8)
      (zeros 8) (zeros 8) (zeros 8) (zeros 8) (zeros 16) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl]
    refine ⟨len72 _ _ _ _ _ _ _ _ rfl (bytesLE_len _) rfl (bytesLE_len _) rfl (bytesLE_len _)
      (bytesLE_len _) rfl, ?_⟩
    rw [slot48 _ _ _ _ _ _ _ _ rfl (bytesLE_len _) rfl (bytesLE_len _) rfl (bytesLE_len _)
      (bytesLE_len _), resolve_meth, bytesLE8_leN]
  · rw [patched4' pl _ _ _ _ (methSym .xchacha) [_, _, _, _, 0#8, 0#8, 0#8, 0#8] (zeros 8) (zeros 8)
      (zeros 8) (zeros 8) (zeros 8) (zeros 8) (zeros 16) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl]
    refine ⟨len72 _ _ _ _ _ _ _ _ rfl (bytesLE_len _) rfl (bytesLE_len _) rfl (bytesLE_len _)
      (bytesLE_len _) rfl, ?_⟩
    rw [slot48 _ _ _ _ _ _ _ _ rfl (bytesLE_len _) rfl (bytesLE_len _) rfl (bytesLE_len _)
      (bytesLE_len _), resolve_meth, bytesLE8_leN]

theorem A_ne_zero' {pl : Placement} (hP : bsslAeadLib.Placeable pl) (off : Nat) (h0 : 0 < off)
    (h : off < 28888) : A pl off ≠ 0#64 := by
  have := base_nowrap hP
  intro e
  have := congrArg BitVec.toNat e
  simp only [A, BitVec.toNat_add, BitVec.toNat_ofNat] at this
  omega

end ChachaPolyPubfam.Open.PartE
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartE
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw
variable {cpu : V2.Cpu} {ex : String → Option (State → State)}
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
theorem ex_ldr_gpr_v (a n : BitVec 5) (ha : a ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    {b x : BitVec 64} (hb : r n = b) (hr : m.canRead (b + off) 8 = true) (hx : m.read64 (b + off) = x) :
    execInstWithSvc svc (.ldr .W64 .X64 false (.gpr a) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r a x) sp ps m v := by
  subst hb; rw [ex_ldr64_gpr a n ha hn off hr, hx]

end ChachaPolyPubfam.Open.PartE
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartE
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw
variable {cpu : V2.Cpu} {ex : String → Option (State → State)}
theorem reach_gen_pc_regs {p : Program} {Q : State → Prop} {s : State} {pc' : BitVec 64}
    {r' : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    (h : ∀ (pc : BitVec 64) (RR : BitVec 5 → BitVec 64), pc = pc' → RR = r' →
      Reach cpu p (mkS s pc RR sp ps m v) Q) :
    Reach cpu p (mkS s pc' r' sp ps m v) Q := h _ _ rfl rfl

theorem words2' (a x y : BitVec 64) : (a ↦₆₄ x) ∗ ((a + 8#64) ↦₆₄ y) ⊢ wordsAt a [x, y] := by
  rw [wordsAt_cons', wordsAt_cons', show wordsAt (a + 8#64 + 8#64) [] = emp from rfl, sepConj_emp]
  exact Entails.refl _

/-- The method fails (the contracts' out-of-memory condition). -/
def MFails (k : Kind) (key : List (BitVec 8)) (tl : Nat) (g : VecG) : Prop :=
  (openErr k tl g.nonce.length g.tagBuf.length (inputs g.vs).length).isSome ∨
    (k.tag key g.nonce (aadOf g.as) (inputs g.vs)).take tl ≠ g.tagBuf

/-! # Part E: the tails of `EVP_AEAD_CTX_openv_detached`

`zk_done`: after the zeroing loop, the epilogue, the return with 0. `tail_ok` / `tail_fail`: from
index 93 (offset 8148) after the method returned, `cmp w0, #0`, `mov w8, w0`, `cset w0, ne`,
`cbnz w8` (to the epilogue, returning 1), `cbnz x19` (to the zeroing loop), `b` (to the epilogue,
returning 0). `post_err` / `post_ok` / `oom_out` / `done_err` / `done_ok`: the outcomes of
`openvDetCoreSpec`. Also the lengths of the pieces `cutLike` cuts the decryption into (the stream
length lemmas copied from `ChachaPolyGlueOpen/Body.lean`, `cutFrom` from
`ChachaPolyGlueOpenC/Math.lean`). -/
/-! ## Lengths of the decryption pieces -/
theorem qround_length' (st : List (BitVec 32)) (x y z w : Nat) :
    (qround st x y z w).length = st.length := by
  simp [qround]

theorem innerBlock_length' (st : List (BitVec 32)) : (innerBlock st).length = st.length := by
  simp [innerBlock, qround_length']

theorem foldl_innerBlock_length' (l : List Nat) (st : List (BitVec 32)) :
    (l.foldl (fun st _ => innerBlock st) st).length = st.length := by
  induction l generalizing st with
  | nil => rfl
  | cons _ l ih => simp [List.foldl_cons, ih, innerBlock_length']

theorem leWords_length' (bs : List (BitVec 8)) (n : Nat) : (leWords bs n).length = n := by
  simp [leWords]

theorem initState_length' (key : List (BitVec 8)) (c : BitVec 32) (nonce : List (BitVec 8)) :
    (initState key c nonce).length = 16 := by
  simp [initState, leWords_length', constants]

theorem serialize_length' (st : List (BitVec 32)) : (serialize st).length = 4 * st.length := by
  induction st with
  | nil => rfl
  | cons w st ih =>
    simp only [serialize, List.flatMap_cons, List.length_append, List.length_map,
      List.length_range] at *
    rw [ih]; simp only [List.length_cons]; omega

theorem chacha20Block_length' (key : List (BitVec 8)) (c : BitVec 32) (nonce : List (BitVec 8)) :
    (chacha20Block key c nonce).length = 64 := by
  simp [chacha20Block, serialize_length', foldl_innerBlock_length', initState_length']

theorem chacha20Encrypt_nil' (key : List (BitVec 8)) (c : BitVec 32) (nonce : List (BitVec 8)) :
    chacha20Encrypt key c nonce [] = [] := by
  simp [chacha20Encrypt]

theorem chacha20Encrypt_cons_block' (key : List (BitVec 8)) (c : BitVec 32)
    (nonce x : List (BitVec 8)) (hx : x ≠ []) :
    chacha20Encrypt key c nonce x =
      xorBytes (x.take 64) (chacha20Block key c nonce) ++
        chacha20Encrypt key (c + 1#32) nonce (x.drop 64) := by
  have hl : 0 < x.length := List.length_pos_iff.mpr hx
  unfold chacha20Encrypt
  have : (x.length + 63) / 64 = ((x.drop 64).length + 63) / 64 + 1 := by
    simp only [List.length_drop]; omega
  rw [this, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
  simp only [Nat.mul_zero, List.drop_zero, BitVec.add_zero]
  congr 1
  refine congrArg (fun f => List.flatMap f _) (funext fun j => ?_)
  have h1 : 64 * Nat.succ j = 64 + 64 * j := by omega
  have h2 : c + BitVec.ofNat 32 (Nat.succ j) = c + 1#32 + BitVec.ofNat 32 j := by bv_omega
  rw [h1, h2, List.drop_drop]

theorem chacha20Encrypt_length' (key : List (BitVec 8)) (c : BitVec 32) (nonce x : List (BitVec 8)) :
    (chacha20Encrypt key c nonce x).length = x.length := by
  suffices h : ∀ k (x : List (BitVec 8)) c, x.length ≤ 64 * k →
      (chacha20Encrypt key c nonce x).length = x.length from h x.length x c (by omega)
  intro k
  induction k with
  | zero =>
    intro x c h
    have : x = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [chacha20Encrypt_nil']
  | succ k ih =>
    intro x c h
    by_cases hx : x = []
    · subst hx; simp [chacha20Encrypt_nil']
    · rw [chacha20Encrypt_cons_block' key c nonce x hx, List.length_append,
        show (xorBytes (x.take 64) (chacha20Block key c nonce)).length =
          min (x.take 64).length (chacha20Block key c nonce).length by simp [xorBytes],
        chacha20Block_length', ih _ _ (by simp only [List.length_drop]; omega)]
      simp only [List.length_take, List.length_drop]; omega

theorem stream_length (k : Kind) (key nonce x : List (BitVec 8)) :
    (k.stream key nonce x).length = x.length := by
  cases k <;> simp only [Kind.stream, chacha20Encrypt_length']

/-- `cutLike`, explicitly. -/
def cutFrom : List IoBuf → List (BitVec 8) → Nat → List (List (BitVec 8))
  | [], _, _ => []
  | v :: vs, xs, o => (xs.drop o).take v.x.length :: cutFrom vs xs (o + v.x.length)

theorem cutLike_foldl (xs : List (BitVec 8)) :
    ∀ (vs : List IoBuf) (acc : List (List (BitVec 8))) (o : Nat),
      (vs.foldl (fun (acc : List (List (BitVec 8)) × Nat) v =>
        (acc.1 ++ [(xs.drop acc.2).take v.x.length], acc.2 + v.x.length)) (acc, o)).1 =
        acc ++ cutFrom vs xs o
  | [], acc, o => by simp [cutFrom]
  | v :: vs, acc, o => by
    rw [List.foldl_cons, cutLike_foldl xs vs]
    simp [cutFrom]

theorem cutLike_eq (vs : List IoBuf) (xs : List (BitVec 8)) : cutLike vs xs = cutFrom vs xs 0 := by
  unfold cutLike
  rw [cutLike_foldl]; rfl

theorem cutFrom_len (xs : List (BitVec 8)) : ∀ (vs : List IoBuf) (o : Nat),
    o + (inputs vs).length ≤ xs.length →
    (cutFrom vs xs o).length = vs.length ∧
      ∀ i (h1 : i < (cutFrom vs xs o).length) (h2 : i < vs.length),
        (cutFrom vs xs o)[i].length = vs[i].x.length
  | [], _, _ => ⟨rfl, fun i h1 _ => by simp [cutFrom] at h1⟩
  | v :: vs, o, h => by
    have hin : (inputs (v :: vs)).length = v.x.length + (inputs vs).length := by
      simp [inputs]
    obtain ⟨ih1, ih2⟩ := cutFrom_len xs vs (o + v.x.length) (by omega)
    refine ⟨by simp [cutFrom, ih1], fun i h1 h2 => ?_⟩
    cases i with
    | zero => simp [cutFrom]; omega
    | succ i =>
      simp only [cutFrom, List.getElem_cons_succ]
      exact ih2 i (by simpa [cutFrom] using h1) (by simpa using h2)

/-- The pieces of the decryption have the outputs' lengths. -/
theorem cutLike_lens (k : Kind) (key nonce : List (BitVec 8)) (vs : List IoBuf)
    (hvf : ∀ w ∈ vs, VF w) :
    (cutLike vs (k.stream key nonce (inputs vs))).length = vs.length ∧
      ∀ i (h1 : i < (cutLike vs (k.stream key nonce (inputs vs))).length) (h2 : i < vs.length),
        (cutLike vs (k.stream key nonce (inputs vs)))[i].length = vs[i].o.length := by
  rw [cutLike_eq]
  obtain ⟨l1, l2⟩ := cutFrom_len (k.stream key nonce (inputs vs)) vs 0
    (by rw [stream_length]; omega)
  exact ⟨l1, fun i h1 h2 => by rw [l2 i h1 h2, (hvf vs[i] (List.getElem_mem h2)).1]⟩

/-! ## The ends -/
theorem outRegions_length (vs : List IoBuf) : (outRegions vs).length = vs.length := by
  simp [outRegions]

/-! ## The outcomes -/

/-! # Part E: the failure and success paths of `EVP_AEAD_CTX_openv_detached`

`put_path`: after `ERR_put_error` (a failed `IsValid`, the tag length or the alias check), zero the
outputs and return 0. `meth_ret`: after the method returned, zero and return 0 on a failure, else
return 1. After Part A's `PartA_Paths`. -/
theorem ar_read {M : Memory} {X : SepProp} {roI roA : Bool} {iv av : BitVec 64} {vs : List IoBuf}
    {as : List AadChunk} (h : M ⊨ arraysPre roI roA iv av vs as ∗ X) :
    Readable M iv (vs.flatMap (·.iovecBytes)) ∧ Readable M av (as.flatMap (·.ivecBytes)) := by
  unfold arraysPre at h
  refine ⟨readable_of_bytesIn (Satisfies.of_eq h (by ac_rfl) : M ⊨ bytesIn roI iv
    (vs.flatMap (·.iovecBytes)) ∗ (bytesIn roA av (as.flatMap (·.ivecBytes)) ∗ X)), ?_⟩
  exact readable_of_bytesIn (Satisfies.of_eq h (by ac_rfl) : M ⊨ bytesIn roA av
    (as.flatMap (·.ivecBytes)) ∗ (bytesIn roI iv (vs.flatMap (·.iovecBytes)) ∗ X))

theorem zreads_of {F : SepProp} {iv : BitVec 64} {vs : List IoBuf} (hvf : ∀ w ∈ vs, VF w)
    (hr : ∀ (M : Memory) (X : SepProp), (M ⊨ X ∗ F) → Readable M iv (vs.flatMap (·.iovecBytes))) :
    ZReads F iv (outRegions vs) := by
  intro M X h i hi
  have hi' : i < vs.length := by simpa [outRegions] using hi
  obtain ⟨⟨c0, x0⟩, -, ⟨c2, x2⟩⟩ := iov_read (hr M X h) i hi'
  have hv := hvf vs[i] (List.getElem_mem hi')
  simp only [outRegions, List.getElem_map]
  refine ⟨c0, x0, c2, ?_⟩
  rw [x2, hv.1]

theorem zlen_of {vs : List IoBuf} (hvf : ∀ w ∈ vs, VF w) :
    ∀ i (hi : i < (outRegions vs).length), (outRegions vs)[i].2 < 2 ^ 64 := by
  intro i hi
  have hi' : i < vs.length := by simpa [outRegions] using hi
  have hv := hvf vs[i] (List.getElem_mem hi')
  simp only [outRegions, List.getElem_map]
  by_cases h0 : 0 < vs[i].o.length
  · have := hv.2 h0; unfold UserSpace.Range at this; omega
  · omega

theorem pull_ok {m : Memory} {p : Prop} {A1 A2 A3 A4 A5 A6 A7 A8 Z : SepProp}
    (h : m ⊨ (A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ (A7 ∗ (⌜p⌝ ∗ A8))) ∗ Z) :
    p ∧ m ⊨ (A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ (A7 ∗ A8)) ∗ Z := by
  have h' : m ⊨ ⌜p⌝ ∗ ((A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ (A7 ∗ A8)) ∗ Z) := Satisfies.of_eq h (by ac_rfl)
  exact sat_pure_sep.mp h'

theorem pull_err {m : Memory} {p : Prop} {A1 A2 A3 A4 A5 A6 A7 A8 Z : SepProp}
    (h : m ⊨ (A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ (⌜p⌝ ∗ A7 ∗ A8)) ∗ Z) :
    p ∧ m ⊨ (A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ (A7 ∗ A8)) ∗ Z := by
  have h' : m ⊨ ⌜p⌝ ∗ ((A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ (A7 ∗ A8)) ∗ Z) := Satisfies.of_eq h (by ac_rfl)
  exact sat_pure_sep.mp h'

/-! # Part E: `openvDetCoreSpec`

The prologue, the two `IsValid` loops (`CIPHER_R_TOO_LARGE` on overflow), the tag length check
(`CIPHER_R_UNSUPPORTED_TAG_SIZE` beyond 320 bytes), the alias loop (`CIPHER_R_OUTPUT_ALIASES_INPUT`),
the method dispatch, then the paths of `PartE_Paths`. After Part A's `PartA_Core`. -/
theorem nm_mid (k : BitVec 5) (L : List (BitVec 5)) (h : ∀ x ∈ L, 8 ≤ x.toNat ∧ x.toNat < 16)
    (hk : k.toNat < 8 ∨ 16 ≤ k.toNat) : k ∉ L := by
  intro hm
  have := h k hm
  omega

theorem sat_swap {m : Memory} {A B C : SepProp} (h : m ⊨ A ∗ B ∗ C) : m ⊨ B ∗ A ∗ C :=
  Satisfies.of_eq h (by ac_rfl)

theorem wsplit_back {P Q F : SepProp} {m : Memory} (h : m ⊨ W (P ∗ Q) ∗ F) :
    m ⊨ W Q ∗ (W P ∗ F) := Satisfies.of_eq (B.within_split' h) (by ac_rfl)

end ChachaPolyPubfam.Open.PartE
end

section
set_option autoImplicit false
namespace ChachaPolyPubfam.Open.PartE
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw
/-! # Part E: the two internal contracts of `EVP_AEAD_CTX_openv_detached`

`openvDetCore_ok` (from `PartE_Core`) and `openvDetOverlap_ok` (from `PartE_Ov`), restated verbatim
from `OpenBP`. -/

end ChachaPolyPubfam.Open.PartE
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw
/-! ## Stubs -/

end ChachaPolyPubfam.Open
end

section
set_option autoImplicit false
namespace ChachaPolyPubfam.Open.PartE
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw

end ChachaPolyPubfam.Open.PartE
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw

end ChachaPolyPubfam.Open
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartF
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw
/-! # Part F (1): `EVP_AEAD_CTX_openv_detached` meets its public contract

The public contract `ctxOpenvDetachedSpec` is a consequence of the internal contract
`openvDetCoreSpec` with no extra regions (`ex = []`): with no regions to lie inside (`rs = []` in the
public precondition) an argument `inside` is empty, so it may as well be `own false` (`normG`). The
consequence rule `codeOk_weaken` and the normalisation are those of the seal family's Part B. -/
/-! ## Consequence rule for `codeOk` -/

/-! ## Normalising the arguments -/

end ChachaPolyPubfam.Open.PartF
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw

end ChachaPolyPubfam.Open
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartF
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw VerifiedLibraries.Musl
/-! # Part F: tools (adapted from the seal family's `PartCLib`, `PartCIo`, `PartCMath`)

The per-instruction steps `go`, `goC`, the relocated calls `go_call`, `go_hook`, `go_adrp`, the
general call rule `call_codeOk_gen`, the calls of `ERR_put_error` and of the `memset` hook; the input
and output buffers (`ioSp`, `io_split`, `post_split`, `readBytes_transfer`); ChaCha20 lengths,
little-endian words, flags. -/
/-! ## Code -/

end ChachaPolyPubfam.Open.PartF
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartF
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw VerifiedLibraries.Musl
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}

/-! ## Instructions -/

end ChachaPolyPubfam.Open.PartF
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartF
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw VerifiedLibraries.Musl
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

end ChachaPolyPubfam.Open.PartF
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartF
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw VerifiedLibraries.Musl
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
/-! ## Separation logic -/

/-! ## Calls -/

/-! ## ChaCha20 lengths (as in `Solutions/ChachaPolyKseal/SealMath.lean`) -/

/-! ## Little-endian words -/

/-! ## Flags -/

end ChachaPolyPubfam.Open.PartF
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartF
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw VerifiedLibraries.Musl
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

end ChachaPolyPubfam.Open.PartF
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartF
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw VerifiedLibraries.Musl
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
/-! # Part F: more tools — stores into cells, the 96-byte frame as twelve cells, frames of
read arguments -/

end ChachaPolyPubfam.Open.PartF
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartF
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw VerifiedLibraries.Musl
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
/-! ## Instruction shapes with the addresses given -/

end ChachaPolyPubfam.Open.PartF
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartF
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw VerifiedLibraries.Musl
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
/-! ## Stores into cells -/

/-! ## The 96-byte frame as twelve cells -/

/-! ## Read arguments and frames -/

end ChachaPolyPubfam.Open.PartF
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartF
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw VerifiedLibraries.Musl
/-! # Part F: the code of `EVP_AEAD_CTX_open_gather` (text offset `0x22d8`)

Frame of 96 bytes below the entry `sp` (`b = sp - 96`): the AAD array length `1` at `b`, the AAD
chunk `{ad, ad_len}` at `b + 8`, the iovec `{out, in, in_len}` at `b + 0x18`; saved `x29`, `x30` at
`b + 0x30`, `x21` at `b + 0x40`, `x20`, `x19` at `b + 0x50` (8 bytes at `b + 0x48` unused). -/

end ChachaPolyPubfam.Open.PartF
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartF
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw VerifiedLibraries.Musl
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}

end ChachaPolyPubfam.Open.PartF
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartF
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw VerifiedLibraries.Musl
/-! # Part F: `EVP_AEAD_CTX_open_gather` — the entry, the outcomes, the ghosts of the calls -/
/-- Where the tag lies on its own: read-only or owned; inside nothing (then it is empty). -/
def roOf : ArgAt → Bool
  | .own ro => ro
  | .inside => false

end ChachaPolyPubfam.Open.PartF
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartF
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw VerifiedLibraries.Musl
variable {cpu : V2.Cpu} {ex : String → Option (State → State)}

/-! ## The ghosts of the calls -/
/-- The AAD chunk of a single-chunk caller. -/
def chunkOf (g : OneG) : AadChunk := ⟨g.adAt, g.adAddr, g.ad⟩

/-- The ghost of the core call of `EVP_AEAD_CTX_open_gather`. -/
def vgG (g : OneG) : VecG where
  roI := false
  roA := false
  vs := [g.io]
  as := [chunkOf g]
  nonceAt := g.nonceAt
  nonce := g.nonce
  tagBuf := g.xs
  roT := roOf g.xAt
  lenCell := g.lenCell
  q := g.q

@[simp] theorem vgG_vs (g : OneG) : (vgG g).vs = [g.io] := rfl

@[simp] theorem vgG_as (g : OneG) : (vgG g).as = [chunkOf g] := rfl

@[simp] theorem vgG_nonceAt (g : OneG) : (vgG g).nonceAt = g.nonceAt := rfl

@[simp] theorem vgG_nonce (g : OneG) : (vgG g).nonce = g.nonce := rfl

@[simp] theorem vgG_tagBuf (g : OneG) : (vgG g).tagBuf = g.xs := rfl

@[simp] theorem vgG_roT (g : OneG) : (vgG g).roT = roOf g.xAt := rfl

@[simp] theorem vgG_q (g : OneG) : (vgG g).q = g.q := rfl

@[simp] theorem vgG_roI (g : OneG) : (vgG g).roI = false := rfl

@[simp] theorem vgG_roA (g : OneG) : (vgG g).roA = false := rfl

/-! ## The locals as the callee sees them -/

/-! # Part F: `EVP_AEAD_CTX_open_gather` — the call of `EVP_AEAD_CTX_openv_detached` -/

/-! # Part F: `EVP_AEAD_CTX_open_gather` — an overlapping iovec, the call of
`EVP_AEAD_CTX_openv_detached` under `openvDetOverlapSpec` -/

end ChachaPolyPubfam.Open.PartF
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartF
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw VerifiedLibraries.Musl
/-! # Part F: `EVP_AEAD_CTX_open_gather` (text offset `0x22d8`) -/

/-! # Part F: the code of `EVP_AEAD_CTX_open` (text offset `0x1d10`)

Frame of 96 bytes below the entry `sp` (`b = sp - 96`): the AAD array length `1` at `b`, the AAD
chunk `{ad, ad_len}` at `b + 8`, the iovec `{out, in, in_len - tl}` at `b + 0x18`; saved `x29`, `x30` at
`b + 0x30`, `x22`, `x21` at `b + 0x40`, `x20`, `x19` at `b + 0x50`. -/

end ChachaPolyPubfam.Open.PartF
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartF
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw VerifiedLibraries.Musl
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}

/-! # Part F: `EVP_AEAD_CTX_open` — the prologue, the two length checks, the call setup -/

end ChachaPolyPubfam.Open.PartF
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartF
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw VerifiedLibraries.Musl
variable {cpu : V2.Cpu} {ex : String → Option (State → State)}
/-! # Part F: `EVP_AEAD_CTX_open` — the entry, the outcomes, the zeroing exit after a length check -/

end ChachaPolyPubfam.Open.PartF
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartF
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw VerifiedLibraries.Musl
/-! # Part F: `EVP_AEAD_CTX_open` — the ghost of the call of `EVP_AEAD_CTX_openv_detached`

The iovec covers the first `in_len - tl` bytes; the tag is the next `tl` bytes of the input (in place:
owned, inside the output region; separate: read-only or owned as the input); the rest of the output
region is an extra region (`Extra`) the callee gives back unchanged. -/
/-- Read-only flag of the tag: that of a separate input, else owned. -/
def tagRo (b : IoBuf) : Bool :=
  match b.mode with
  | .separate ro => ro
  | _ => false

/-- The length of the iovec: `in_len - tl`. -/
abbrev pO (g : OneG) : Nat := g.io.x.length - g.ctx.tl

/-- The iovec `EVP_AEAD_CTX_open` passes. -/
def vO (g : OneG) : IoBuf :=
  { g.io with x := g.io.x.take (pO g), o := g.io.o.take (pO g), chk := pO g }

/-- The ghost of the core call. -/
def vgO (g : OneG) : VecG where
  roI := false
  roA := false
  vs := [vO g]
  as := [chunkOf g]
  nonceAt := g.nonceAt
  nonce := g.nonce
  tagBuf := g.io.x.drop (pO g)
  roT := tagRo g.io
  lenCell := g.lenCell
  q := g.q

@[simp] theorem vgO_vs (g : OneG) : (vgO g).vs = [vO g] := rfl

@[simp] theorem vgO_as (g : OneG) : (vgO g).as = [chunkOf g] := rfl

@[simp] theorem vgO_nonceAt (g : OneG) : (vgO g).nonceAt = g.nonceAt := rfl

@[simp] theorem vgO_nonce (g : OneG) : (vgO g).nonce = g.nonce := rfl

@[simp] theorem vgO_tagBuf (g : OneG) : (vgO g).tagBuf = g.io.x.drop (pO g) := rfl

@[simp] theorem vgO_roT (g : OneG) : (vgO g).roT = tagRo g.io := rfl

@[simp] theorem vgO_q (g : OneG) : (vgO g).q = g.q := rfl

@[simp] theorem vgO_roI (g : OneG) : (vgO g).roI = false := rfl

@[simp] theorem vgO_roA (g : OneG) : (vgO g).roA = false := rfl

/-! ## Reads inside the output region -/

/-! ## The arrays on the stack -/

end ChachaPolyPubfam.Open.PartF
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartF
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw VerifiedLibraries.Musl
variable {cpu : V2.Cpu} {ex : String → Option (State → State)}
/-! # Part F: `EVP_AEAD_CTX_open` — the call of `EVP_AEAD_CTX_openv_detached` under
`openvDetCoreSpec` -/

/-! # Part F: `EVP_AEAD_CTX_open` — the core call and its two outcomes -/

/-! # Part F: `EVP_AEAD_CTX_open` — overlapping buffers, the call of `EVP_AEAD_CTX_openv_detached`
under `openvDetOverlapSpec` -/

end ChachaPolyPubfam.Open.PartF
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartF
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw VerifiedLibraries.Musl
/-! # Part F: `EVP_AEAD_CTX_open` (text offset `0x1d10`) -/

/-! # Part F of the open-family Blueprint

`ChachaPolyPubfam.Open.PartF.openvDet_pub`, `.gather_pub` and `.open_pub`: the public contracts of
`EVP_AEAD_CTX_openv_detached`, `EVP_AEAD_CTX_open_gather` and `EVP_AEAD_CTX_open`, from Part E's
`openvDetCore_ok` and `openvDetOverlap_ok`. -/

end ChachaPolyPubfam.Open.PartF
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw

end ChachaPolyPubfam.Open
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartG
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw ChachaPolyPubfam.Open.PartE
/-! # Part G: the code of `EVP_AEAD_CTX_openv` and of its internal callees

Code slices of `EVP_AEAD_CTX_openv` (text `0x2008`, 180 words),
`MaybeInplaceArray<crypto_iovec_st, 16>::CopyFrom` (`0x2368`, 41 words),
`iovec::GetAndRemoveSuffix` (`0x240c`, 64 words), `Array<crypto_iovec_st>::CopyFrom` (`0x25dc`,
50 words) and the ChaCha20-Poly1305 `openv_detached` method wrapper (`0xb8`, 12 words), and the
instruction lemmas the framework and Part E lack. The stepping helpers (`go`, `goC`, `go_call`, ...)
are Part E's (`ChachaPolyPubfam.Open.PartE`, imported). -/
/-! ## Words -/
def wO : List (BitVec 32) :=
  [0xa9ba7bfd#32, 0xa9016ffc#32, 0x910003fd#32, 0xa90267fa#32, 0xa9035ff8#32, 0xa90457f6#32,
   0xa9054ff4#32, 0xd10843ff#32, 0x8b020448#32, 0xaa0203f4#32, 0xaa0303f3#32, 0xaa0103f5#32,
   0xd37df118#32, 0xb4000122#32, 0x910042a8#32, 0x92800009#32, 0xaa1803ea#32, 0xf841850b#32,
   0xeb0b0129#32, 0x54000483#32, 0xf100614a#32, 0x54ffff81#32, 0xb4000127#32, 0xd37cece8#32,
   0x910020c9#32, 0x9280000a#32, 0xf841052b#32, 0xeb0b014a#32, 0x54000363#32, 0xf1004108#32,
   0x54ffff81#32, 0xb40006d4#32, 0x910042a8#32, 0xaa1403e9#32, 0x14000004#32, 0xf1000529#32,
   0x91006108#32, 0x54000600#32, 0xa97f290b#32, 0xeb0b015f#32, 0x54ffff60#32, 0xf940010c#32,
   0x8b0a018d#32, 0xeb0b01bf#32, 0x54fffee9#32, 0x8b0b018b#32, 0xeb0a017f#32, 0x54fffe89#32,
   0x90000003#32, 0x91000063#32, 0x528003c0#32, 0x2a1f03e1#32, 0x52800e62#32, 0x52803d04#32,
   0x14000007#32, 0x90000003#32, 0x91000063#32, 0x528003c0#32, 0x2a1f03e1#32, 0x52800ea2#32,
   0x52803be4#32, 0x94000000#32, 0x2a1f03f6#32, 0xb4000194#32, 0x910042b4#32, 0x14000004#32,
   0xf1006318#32, 0x91006294#32, 0x540000e0#32, 0xf9400282#32, 0xb4ffff82#32, 0xf85f0280#32,
   0x2a1f03e1#32, 0x94000000#32, 0x17fffff8#32, 0xf900027f#32, 0x2a1603e0#32, 0x910843ff#32,
   0xa9454ff4#32, 0xa94457f6#32, 0xa9435ff8#32, 0xa94267fa#32, 0xa9416ffc#32, 0xa8c67bfd#32,
   0xd65f03c0#32, 0xf9400009#32, 0xf9401128#32, 0xb4000108#32, 0xaa1503e1#32, 0xaa1403e2#32,
   0xaa1303e3#32, 0xd63f0100#32, 0x34fffc40#32, 0x52800036#32, 0x17ffffee#32, 0x3948e008#32,
   0x340007c8#32, 0xf9401928#32, 0xb4000788#32, 0xaa0003fc#32, 0x9101c3e0#32, 0xaa1503e1#32,
   0xaa1403e2#32, 0xaa0403f7#32, 0xaa0703fa#32, 0xaa0503f6#32, 0xaa0603f9#32, 0xa9077fff#32,
   0x390803ff#32, 0x94000000#32, 0x360007c0#32, 0x3948e381#32, 0xf101043f#32, 0x54000842#32,
   0xa94723ea#32, 0x9101c3e9#32, 0x394803eb#32, 0x9100413b#32, 0x9100c3e0#32, 0xf100011f#32,
   0x9a8a0362#32, 0x9a880163#32, 0x910063e8#32, 0x94000000#32, 0x3940a3e8#32, 0x36000508#32,
   0xa94727ea#32, 0xaa1c03e0#32, 0xf9400388#32, 0x394803eb#32, 0xaa1703e3#32, 0xa9419be5#32,
   0xaa1603e4#32, 0xf9401908#32, 0xf100013f#32, 0xa9006bf9#32, 0x9a8a0361#32, 0x9a890162#32,
   0xd63f0100#32, 0x34000420#32, 0xa94723ea#32, 0x394803e9#32, 0xf100011f#32, 0x9a880129#32,
   0x9a8a036a#32, 0xaa1f03e8#32, 0xb4000109#32, 0x8b090529#32, 0x9100414a#32, 0xd37df129#32,
   0xf841854b#32, 0xf1006129#32, 0x8b080168#32, 0x54ffffa1#32, 0xf9000268#32, 0x52800037#32,
   0x52800036#32, 0x14000011#32, 0x90000003#32, 0x91000063#32, 0x528003c0#32, 0x2a1f03e1#32,
   0x52800d02#32, 0x528040c4#32, 0x17ffff99#32, 0x90000003#32, 0x91000063#32, 0x528003c0#32,
   0x2a1f03e1#32, 0x52800ca2#32, 0x52803f24#32, 0x94000000#32, 0x2a1f03f7#32, 0x2a1f03f6#32,
   0xf9403be0#32, 0x390803ff#32, 0x94000000#32, 0x3607f1d7#32, 0x17ffff9a#32, 0x94000000#32]

theorem sl_O : Slice 0x2008 wO := by unfold Slice wO; decide +kernel

def wC : List (BitVec 32) :=
  [0xa9be7bfd#32, 0xf9000bf3#32, 0xf100405f#32, 0xaa0003f3#32, 0x910003fd#32, 0x54000328#32,
   0x8b020448#32, 0x3946426a#32, 0x5280030b#32, 0x91004269#32, 0xd37df108#32, 0x9bab254a#32,
   0x8b01010b#32, 0xeb09017f#32, 0xfa418140#32, 0x54000328#32, 0x3906427f#32, 0xb40000e2#32,
   0xf940082a#32, 0x3cc18420#32, 0xf1006108#32, 0xf900092a#32, 0x3c818520#32, 0x54ffff61#32,
   0xf9400260#32, 0x39064262#32, 0x94000000#32, 0xa9007e7f#32, 0x52800020#32, 0x14000008#32,
   0xaa1303e0#32, 0x94000000#32, 0x36000080#32, 0x52800020#32, 0x3906427f#32, 0x14000002#32,
   0x2a1f03e0#32, 0xf9400bf3#32, 0xa8c27bfd#32, 0xd65f03c0#32, 0x94000000#32]

theorem sl_C : Slice 0x2368 wC := by unfold Slice wC; decide +kernel

def wU : List (BitVec 32) :=
  [0xa9bb7bfd#32, 0xa90357f6#32, 0xaa0003f5#32, 0x910003fd#32, 0xa9044ff4#32, 0xaa0803f3#32,
   0xf9000bf9#32, 0xa9025ff8#32, 0xb40001e1#32, 0xaa0303f6#32, 0xb4000143#32, 0x52800308#32,
   0xaa0103f4#32, 0x9b080ac8#32, 0xd1002118#32, 0xf9400308#32, 0xb5000128#32, 0xd10006d6#32,
   0xd1006318#32, 0xb5ffff96#32, 0x2a1f03e8#32, 0x3900027f#32, 0x14000023#32, 0xa9007e75#32,
   0x14000020#32, 0xeb140108#32, 0x540001e2#32, 0xaa1403f7#32, 0x14000005#32, 0xf10006d6#32,
   0xaa1903f7#32, 0xf81e871f#32, 0x54fffe80#32, 0xa97f8b01#32, 0xeb0202f9#32, 0x54000169#32,
   0xb4ffff22#32, 0x8b1702a8#32, 0xcb020100#32, 0x94000000#32, 0x17fffff5#32, 0xf85f8309#32,
   0xf9000308#32, 0x8b080128#32, 0xa9005268#32, 0x1400000b#32, 0xb40000f7#32, 0x8b020028#32,
   0xaa1503e0#32, 0xaa1703e2#32, 0xcb170101#32, 0x94000000#32, 0xf9400302#32, 0xcb170048#32,
   0xa9005275#32, 0xf9000308#32, 0x52800028#32, 0x39004268#32, 0xa9444ff4#32, 0xa94357f6#32,
   0xf9400bf9#32, 0xa9425ff8#32, 0xa8c57bfd#32, 0xd65f03c0#32]

theorem sl_U : Slice 0x240c wU := by unfold Slice wU; decide +kernel

def wR : List (BitVec 32) :=
  [0xa9bd7bfd#32, 0xa90157f6#32, 0xaa0003f6#32, 0x52800308#32, 0xa9402400#32, 0x8b02044a#32,
   0xa9024ff4#32, 0x910003fd#32, 0xd37df153#32, 0x9b080128#32, 0x8b010269#32, 0xeb00013f#32,
   0xfa418100#32, 0x54000488#32, 0xaa0203f5#32, 0xaa0103f4#32, 0x94000000#32, 0xa9007edf#32,
   0xb4000355#32, 0xb201f3e8#32, 0xf2955568#32, 0xf2e15548#32, 0xeb0802bf#32, 0x54000143#32,
   0x90000003#32, 0x91000063#32, 0x528001c0#32, 0x2a1f03e1#32, 0x528008a2#32, 0x528026e4#32,
   0x94000000#32, 0x2a1f03e0#32, 0x1400000d#32, 0xaa1303e0#32, 0x94000000#32, 0xf90002c0#32,
   0xb4000120#32, 0xf90006d5#32, 0xf9400a88#32, 0x3cc18680#32, 0xf1006273#32, 0xf9000808#32,
   0x3c818400#32, 0x54ffff61#32, 0x52800020#32, 0xa9424ff4#32, 0xa94157f6#32, 0xa8c37bfd#32,
   0xd65f03c0#32, 0x94000000#32]

theorem sl_R : Slice 0x25dc wR := by unfold Slice wR; decide +kernel

end ChachaPolyPubfam.Open.PartG
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartG
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw ChachaPolyPubfam.Open.PartE
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
/-! ## Instructions -/

theorem ex_mov_xzr (d : BitVec 5) (hd : d ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W64 .ORR (.gpr d) .xzr .xzr .LSL 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d 0#64) sp ps m v := by
  simp [execInstWithSvc, execLogicalShift, evalLogical, State.readReg, State.writeReg, shiftVal,
    shift64, hd]

theorem ex_tbz0 (t : BitVec 5) (ht : t ≠ 31#5) (off : BitVec 64) :
    execInstWithSvc svc (.tbz .W32 false (.gpr t) 0 off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if (r t).getLsbD 0 = false then pc + off else pc + 4#64) r sp ps m v := by
  simp [execInstWithSvc, ht]; split <;> rfl

theorem ex_stp_xzr_sp (off : BitVec 64) (hal : (sp &&& 0b1111#64) = 0#64)
    (hw1 : m.canWrite (sp + off) 8 = true) (hw2 : m.canWrite (sp + off + 8#64) 8 = true) :
    execInstWithSvc svc (.stp .W64 .xzr .xzr (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps ((m.write64 (sp + off) 0#64).write64 (sp + off + 8#64) 0#64) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hw1, hw2,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_stp_xzr_gpr (n : BitVec 5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hw1 : m.canWrite (r n + off) 8 = true) (hw2 : m.canWrite (r n + off + 8#64) 8 = true) :
    execInstWithSvc svc (.stp .W64 .xzr .xzr (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps ((m.write64 (r n + off) 0#64).write64 (r n + off + 8#64) 0#64) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw1, hw2, hn,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_strb_xzr_sp (off : BitVec 64) (hal : (sp &&& 0b1111#64) = 0#64)
    (hw : m.canWrite (sp + off) 1 = true) :
    execInstWithSvc svc (.str .B8 .xzr (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write8 (sp + off) 0#8) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hw,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_strb_xzr_gpr (n : BitVec 5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hw : m.canWrite (r n + off) 1 = true) :
    execInstWithSvc svc (.str .B8 .xzr (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write8 (r n + off) 0#8) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw, hn,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_ldrb_sp (t : BitVec 5) (ht : t ≠ 31#5) (off : BitVec 64) (hal : (sp &&& 0b1111#64) = 0#64)
    (hr : m.canRead (sp + off) 1 = true) :
    execInstWithSvc svc (.ldr .W32 .B8 false (.gpr t) (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r t ((m.read8 (sp + off)).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ht, hal,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_str_xzr_post (n : BitVec 5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hw : m.canWrite (r n) 8 = true) :
    execInstWithSvc svc (.str .X64 .xzr (.PostIndex (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r n (r n + off)) sp ps (m.write64 (r n) 0#64) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw, hn,
    Memory.writeSized, AddrMode.baseReg, State.writeReg]

theorem ex_ldrq_post (t n : BitVec 5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hc : m.canRead (r n) 16 = true) :
    execInstWithSvc svc (.ldrSimd .Q128 t (.PostIndex (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r n (r n + off)) sp ps m (upd v t (m.read128 (r n))) := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, AddrMode.baseReg,
    Memory.readSimdSized, hn, hc, State.writeReg]

theorem ex_strq_post (t n : BitVec 5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hc : m.canWrite (r n) 16 = true) :
    execInstWithSvc svc (.strSimd .Q128 t (.PostIndex (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r n (r n + off)) sp ps (m.write128 (r n) (v t)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, AddrMode.baseReg,
    Memory.writeSimdSized, hn, hc, State.writeReg]

theorem ex_madd (d n k a : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    (ha : a ≠ 31#5) :
    execInstWithSvc svc (.dataProc3 .W64 .MADD (.gpr d) (.gpr n) (.gpr k) (.gpr a))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r a + r n * r k)) sp ps m v := by
  simp [execInstWithSvc, State.readReg, State.writeReg, hd, hn, hk, ha]

theorem ex_umaddl (d n k a : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    (ha : a ≠ 31#5) :
    execInstWithSvc svc (.dataProc3 .W64 .UMADDL (.gpr d) (.gpr n) (.gpr k) (.gpr a))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64)
        (upd r d (r a + ((r n).truncate 32).zeroExtend 64 * ((r k).truncate 32).zeroExtend 64)) sp
        ps m v := by
  simp [execInstWithSvc, State.readReg, State.writeReg, State.readReg32, hd, hn, hk, ha]

theorem ex_ccmp (n k : BitVec 5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) (c : CondCode) :
    execInstWithSvc svc (.condCompareReg .W64 true (.gpr n) (.gpr k) 0x0#4 c) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp
        (if ConditionHolds c ps = true then (AddWithCarry64 (r n) (~~~(r k)) true).2
          else PState.ofBits4 0x0#4) m v := by
  by_cases h : ConditionHolds c ps = true <;>
    simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, hn, hk, h]

theorem ex_movk (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 16) (hw : Nat) :
    execInstWithSvc svc (.moveWide .W64 .MOVK (.gpr d) imm hw) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d ((r d &&& ~~~(0xffff#64 <<< hw)) ||| ((imm.zeroExtend 64) <<< hw)))
        sp ps m v := by
  simp [execInstWithSvc, execMoveWide, State.readReg, State.writeReg, hd]

end ChachaPolyPubfam.Open.PartG
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartG
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw ChachaPolyPubfam.Open.PartE
theorem cs_sub (x y : BitVec 64) :
    ConditionHolds .CS (AddWithCarry64 x (~~~y) true).2 = decide (y.toNat ≤ x.toNat) := by
  simp only [ConditionHolds, c_eq]

theorem hi_ccmp (c : Bool) (x y : BitVec 64) :
    ConditionHolds .HI (if c = true then (AddWithCarry64 x (~~~y) true).2 else PState.ofBits4 0x0#4) =
      (c && decide (y.toNat < x.toNat)) := by
  cases c
  · simp [ConditionHolds, PState.ofBits4]
  · simp only [if_true, hi_cmp, Bool.true_and]

/-! ## Symbols -/
def copyFromSym : String :=
  "_ZN4bssl17MaybeInplaceArrayI15crypto_iovec_stLm16EE8CopyFromENS_4SpanIKS1_Lm18446744073709551615EEE"

def sufSym : String :=
  "_ZN4bssl5iovec18GetAndRemoveSuffixI15crypto_iovec_stPKhTnMT_T0_XadL_ZNS2_2inEEEEENSt3__18optionalINS_4SpanIS3_Lm18446744073709551615EEEEENSA_IhLm18446744073709551615EEENSA_IS5_Lm18446744073709551615EEE"

def arrSym : String :=
  "_ZN4bssl5ArrayI15crypto_iovec_stE8CopyFromENS_4SpanIKS1_Lm18446744073709551615EEE"

end ChachaPolyPubfam.Open.PartG
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartG
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw ChachaPolyPubfam.Open.PartE
variable {cpu : V2.Cpu} {ex : String → Option (State → State)}
/-! # Part G: shared helpers

The SIMD gate, the calls `OPENSSL_malloc(n)` / `OPENSSL_free`, a general call rule for `codeOkAll`
contracts that may run out of memory, byte-list splicing, and the 24-byte record copy loop that both
`MaybeInplaceArray::CopyFrom` (inline) and `Array::CopyFrom` (heap) run. -/
/-! ## SIMD gate -/
theorem gate_simd {env : LibEnv} (hE : EnvOk cpu env ex) (ins : Instr)
    (hb : V2.baseReqs ins = V2.fpsimd) (hm : ∀ rt, ins ≠ Instr.sysReg true V2.midrSysReg rt) :
    Gate cpu ins := by
  refine Gate.of_has (bits := V2.fpsimd) ?_ (by rw [hb]; intro b h; exact h) hm
  intro b hb'
  have hc := cpuOk hE
  simp only [V2.fpsimd, List.mem_cons, List.not_mem_nil, or_false] at hb'
  rcases hb' with rfl | rfl
  · exact hc.1
  · exact hc.2

/-! ## Library calls -/
/-- A call of `OPENSSL_malloc(n)` (at `0x26a4`). -/
theorem call_malloc {env : LibEnv} (hE : EnvOk cpu env ex) (q : ErrQ) (n : Nat)
    {sb : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (F : SepProp)
    (hrun : sb.status = .Running) (hal : sp &&& 0b1111#64 = 0#64)
    (hC : (P env.pl ex).CodeLoaded m) (h0 : (r 0#5).toNat = n)
    (hm : m ⊨ libState repC env q ∗ memRegion (sp - 4288#64) 4288 ∗ Lent env.pl ∗ F)
    (hnull : ∀ sf : State, Ret (P env.pl ex) r sp v sf → sf.regs.regs 0#5 = 0#64 →
      (env.reliable = false ∨ 2 ^ 64 ≤ n + 8) →
      (sf.mem ⊨ libPushed repC env q eMallocFailure ∗ memRegion (sp - 4288#64) 4288 ∗ Lent env.pl ∗ F) →
      Reach cpu (P env.pl ex) sf Q)
    (hok : ∀ sf : State, Ret (P env.pl ex) r sp v sf → sf.regs.regs 0#5 ≠ 0#64 →
      (sf.mem ⊨ UserSpace.within (opensslBlock env.A (sf.regs.regs 0#5) n ∗
          memRegion (sf.regs.regs 0#5) n) ∗ libState repC env q ∗
        memRegion (sp - 4288#64) 4288 ∗ Lent env.pl ∗ F) →
      Reach cpu (P env.pl ex) sf Q)
    (hoom : ∀ sf : State, sf.status = .OutOfMemory → (sf.mem ⊨ F) → Q sf) :
    Reach cpu (P env.pl ex) (mkS sb (A env.pl 0x26a4) r sp ps m v) Q := by
  have hk := ChachaPolyBoringssl.internalOkAll_OPENSSL_malloc_free_v2.1.2 cpu env ex hE
  have hfn : lib.fnAddr env.pl "OPENSSL_malloc" = A env.pl 0x26a4 := by
    exact fnAddr_of (by unfold bsslAeadText; decide +kernel)
  replace hk : V2.subroutine_ok V2.isa cpu (P env.pl ex) (A env.pl 0x26a4)
      (withData env.pl (opensslMallocSpec (fr "OPENSSL_malloc") repC cpu env)) := by
    rw [← hfn]; exact hk
  have hfr : fr "OPENSSL_malloc" = 4288 := rfl
  have hr0 : ((mkS sb (A env.pl 0x26a4) r sp ps m v).readReg64 .x0).toNat = n := h0
  refine call_entry_gen (withData env.pl (opensslMallocSpec (fr "OPENSSL_malloc") repC cpu env)) q hk
    (SepProp.emp ∗ F) hrun hal hC
    (fun sf h => ChachaPolyPubfam.steps_cl h hC) ?_ ?_ ?_
  · refine Satisfies.of_eq hm ?_
    simp only [withData, opensslMallocSpec, Spec.allowOom, hfr, frame, stackFrame, mkS_sp, Lent,
      sepConj_assoc, emp_sepConj]
  · intro sf hret hpost
    have h1 : sf.mem ⊨ (if sf.regs.regs 0#5 = 0#64 then
          ⌜env.reliable = false ∨ 2 ^ 64 ≤ n + 8⌝ ∗ libPushed repC env q eMallocFailure
        else UserSpace.within (opensslBlock env.A (sf.regs.regs 0#5) n ∗
          memRegion (sf.regs.regs 0#5) n) ∗ libState repC env q) ∗
        (memRegion (sp - 4288#64) 4288 ∗ Lent env.pl ∗ F) := by
      have x0 : sf.readReg64 .x0 = sf.regs.regs 0#5 := rfl
      refine Satisfies.of_eq hpost ?_
      simp only [withData, opensslMallocSpec, Spec.allowOom, hfr, frame, stackFrame, mkS_sp, Lent,
        x0, hr0, sepConj_assoc, emp_sepConj]
    by_cases h0' : sf.regs.regs 0#5 = 0#64
    · rw [if_pos h0', sepConj_assoc, sat_pure_sep] at h1
      exact hnull sf hret h0' h1.1 h1.2
    · rw [if_neg h0'] at h1
      exact hok sf hret h0' (Satisfies.of_eq h1 (by ac_rfl))
  · intro sf hout hst
    rcases hout with ⟨⟨_, _, hr⟩, _⟩ | ⟨hs, _⟩ | ⟨c, hs, _⟩ | ⟨hs, ho⟩
    · exact absurd hr hst
    · rename_i h
      exact (sat_pure_sep.mp (show sf.mem ⊨ ⌜False⌝ ∗ (SepProp.emp ∗ F) from h)).1.elim
    · rename_i h
      exact (sat_pure_sep.mp (show sf.mem ⊨ ⌜False⌝ ∗ (SepProp.emp ∗ F) from h)).1.elim
    · have ho' : sf.mem ⊨ ⌜True⌝ ∗ (SepProp.emp ∗ F) := ho
      rw [sat_pure_sep, emp_sepConj] at ho'
      exact hoom sf hs ho'.2

/-- A call of `OPENSSL_free(p)` (at `0x271c`). -/
theorem call_free {env : LibEnv} (hE : EnvOk cpu env ex) (p : BitVec 64) (n : Nat)
    {sb : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (F : SepProp)
    (hrun : sb.status = .Running) (hal : sp &&& 0b1111#64 = 0#64)
    (hC : (P env.pl ex).CodeLoaded m) (h0 : r 0#5 = p)
    (hm : m ⊨ env.A.pool ∗ (if p = 0#64 then SepProp.emp else opensslBlock env.A p n ∗ memRegion p n) ∗
      memRegion (sp - 4128#64) 4128 ∗ Lent env.pl ∗ F)
    (hcont : ∀ sf : State, Ret (P env.pl ex) r sp v sf →
      (sf.mem ⊨ env.A.pool ∗ memRegion (sp - 4128#64) 4128 ∗ Lent env.pl ∗ F) →
      Reach cpu (P env.pl ex) sf Q) :
    Reach cpu (P env.pl ex) (mkS sb (A env.pl 0x271c) r sp ps m v) Q := by
  have hk := ChachaPolyBoringssl.internalOkAll_OPENSSL_malloc_free_v2.2.2 cpu env ex hE
  have hfn : lib.fnAddr env.pl "OPENSSL_free" = A env.pl 0x271c := by
    exact fnAddr_of (by unfold bsslAeadText; decide +kernel)
  replace hk : V2.subroutine_ok V2.isa cpu (P env.pl ex) (A env.pl 0x271c)
      (withData env.pl (opensslFreeSpec (fr "OPENSSL_free") cpu env)) := by
    rw [← hfn]; exact hk
  have hfr : fr "OPENSSL_free" = 4128 := rfl
  have hr0 : (mkS sb (A env.pl 0x271c) r sp ps m v).readReg64 .x0 = p := h0
  refine call_entry_gen (withData env.pl (opensslFreeSpec (fr "OPENSSL_free") cpu env)) (p, n) hk
    (SepProp.emp ∗ F) hrun hal hC
    (fun sf h => ChachaPolyPubfam.steps_cl h hC) ?_ ?_ ?_
  · refine Satisfies.of_eq (P := ⌜(mkS sb (A env.pl 0x271c) r sp ps m v).readReg64 .x0 = p⌝ ∗
      (env.A.pool ∗ (if p = 0#64 then SepProp.emp else opensslBlock env.A p n ∗ memRegion p n) ∗
        memRegion (sp - 4128#64) 4128 ∗ Lent env.pl ∗ F))
      (sat_pure_sep.mpr ⟨hr0, hm⟩) ?_
    simp only [withData, opensslFreeSpec, hfr, frame, stackFrame, mkS_sp, Lent, sepConj_assoc,
      emp_sepConj]
  · intro sf hret hpost
    refine hcont sf hret (Satisfies.of_eq hpost ?_)
    simp only [withData, opensslFreeSpec, hfr, frame, stackFrame, mkS_sp, Lent, sepConj_assoc,
      emp_sepConj]
  · intro sf hout hst
    rcases hout with ⟨⟨_, _, hr⟩, _⟩ | ⟨hs, _⟩ | ⟨c, hs, _⟩ | ⟨hs, ho⟩
    · exact absurd hr hst
    · rename_i h
      exact (sat_pure_sep.mp (show sf.mem ⊨ ⌜False⌝ ∗ (SepProp.emp ∗ F) from h)).1.elim
    · rename_i h
      exact (sat_pure_sep.mp (show sf.mem ⊨ ⌜False⌝ ∗ (SepProp.emp ∗ F) from h)).1.elim
    · exact (sat_pure_sep.mp (show sf.mem ⊨ ⌜False⌝ ∗ (SepProp.emp ∗ F) from ho)).1.elim

/-- A call of a `codeOkAll` contract through the general call rule. -/
theorem call_codeOkAll_gen {α : Type} {entry : Placement → BitVec 64}
    {spec : V2.Cpu → LibEnv → Spec α} (x : α)
    (hI : codeOkAll entry spec) {env : LibEnv}
    (hE : EnvOk cpu env ex)
    {sb : State} {tgt : BitVec 64} (htgt : tgt = entry env.pl)
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop} (F : SepProp)
    (hrun : sb.status = .Running) (hal : sp &&& 0b1111#64 = 0#64)
    (hCL : (P env.pl ex).CodeLoaded m)
    (hpre : m ⊨ ((spec cpu env).pre x (mkS sb tgt r sp ps m v) ∗ Lent env.pl) ∗ F)
    (hcont : ∀ sf : State, Ret (P env.pl ex) r sp v sf →
      (sf.mem ⊨ (spec cpu env).post x (mkS sb tgt r sp ps m v) sf ∗
        Lent env.pl ∗ F) → Reach cpu (P env.pl ex) sf Q)
    (hother : ∀ sf : State, SubroutineOutcome (withData env.pl (spec cpu env))
      x F (mkS sb tgt r sp ps m v) sf → sf.status ≠ .Running → Q sf) :
    Reach cpu (P env.pl ex) (mkS sb tgt r sp ps m v) Q := by
  have hOk := hI cpu env ex hE
  rw [← htgt] at hOk
  refine call_entry_gen (withData env.pl (spec cpu env)) x hOk F
    hrun hal hCL (fun sf hs => ChachaPolyPubfam.steps_cl hs hCL)
    (by simpa only [withData, Lent] using hpre)
    (fun sf h1 h2 => ?_) hother
  exact hcont sf h1 (Satisfies.of_eq h2 (by simp only [withData, Lent, sepConj_assoc]))

/-! ## Splicing -/
theorem splice_get (bs new : List (BitVec 8)) (off j : Nat) (h : off + new.length ≤ bs.length) :
    (splice bs off new)[j]? =
      if j < off then bs[j]? else if j < off + new.length then new[j - off]? else bs[j]? := by
  unfold splice
  have lt : (bs.take off).length = off := by simp; omega
  by_cases h1 : j < off
  · rw [if_pos h1, List.getElem?_append_left (by rw [List.length_append, lt]; omega),
      List.getElem?_append_left (by rw [lt]; exact h1), List.getElem?_take, if_pos h1]
  · rw [if_neg h1]
    by_cases h2 : j < off + new.length
    · rw [if_pos h2, List.getElem?_append_left (by rw [List.length_append, lt]; omega),
        List.getElem?_append_right (by rw [lt]; omega), lt]
    · rw [if_neg h2, List.getElem?_append_right (by rw [List.length_append, lt]; omega),
        List.length_append, lt, List.getElem?_drop]
      congr 1; omega

/-! ## The record copy loop -/
/-- What the copy has written so far: `D` agrees with `bs` below `k`. -/
def Agree (D bs : List (BitVec 8)) (k : Nat) : Prop :=
  D.length = bs.length ∧ ∀ j, j < k → D[j]? = bs[j]?

theorem agree_full {D bs : List (BitVec 8)} (h : Agree D bs bs.length) : D = bs := by
  apply List.ext_getElem?
  intro j
  have hD := h.1
  by_cases hj : j < bs.length
  · exact h.2 j hj
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

theorem agree_zero (D bs : List (BitVec 8)) (h : D.length = bs.length) : Agree D bs 0 :=
  ⟨h, fun _ h => absurd h (by omega)⟩

theorem ofNat_add_neg20 (x : Nat) :
    BitVec.ofNat 64 (x + 20) + 0xffffffffffffffec#64 = BitVec.ofNat 64 x := by
  rw [BitVec.ofNat_add]; bv_omega

/-- One record: the bytes of record `k` copied. -/
theorem agree_step {D bs : List (BitVec 8)} {k : Nat} (h : Agree D bs (24 * k))
    (hk : 24 * k + 24 ≤ bs.length) (w64 : BitVec 64) (w128 : BitVec 128)
    (h64 : ∀ j (hj : j < 8), w64.extractLsb' (8 * j) 8 = bs[24 * k + 16 + j]'(by omega))
    (h128 : ∀ j (hj : j < 16), w128.extractLsb' (8 * j) 8 = bs[24 * k + j]'(by omega)) :
    Agree (splice (splice D (24 * k + 16) (unpack64 w64)) (24 * k) (leBytes 16 w128)) bs
      (24 * (k + 1)) := by
  have hD := h.1
  have l1 : (splice D (24 * k + 16) (unpack64 w64)).length = D.length :=
    splice_length _ _ _ (by simp; omega)
  have l2 : (splice (splice D (24 * k + 16) (unpack64 w64)) (24 * k) (leBytes 16 w128)).length =
      D.length := by
    rw [splice_length _ _ _ (by rw [leBytes_length, l1]; omega), l1]
  refine ⟨by rw [l2, h.1], fun j hj => ?_⟩
  rw [splice_get _ _ _ _ (by rw [leBytes_length, l1]; omega), leBytes_length]
  by_cases a : j < 24 * k
  · rw [if_pos a, splice_get _ _ _ _ (by simp; omega), if_pos (by omega)]
    exact h.2 j a
  rw [if_neg a]
  by_cases b : j < 24 * k + 16
  · rw [if_pos b, List.getElem?_eq_getElem (by rw [leBytes_length]; omega), leBytes_getElem,
      h128 (j - 24 * k) (by omega), List.getElem?_eq_getElem (by omega)]
    congr 2; omega
  rw [if_neg b, splice_get _ _ _ _ (by simp; omega), if_neg (by omega), if_pos (by simp; omega),
    List.getElem?_eq_getElem (by simp; omega), unpack64_getElem _ _ (by omega),
    h64 (j - (24 * k + 16)) (by omega), List.getElem?_eq_getElem (by omega)]
  congr 2; omega

/-! # Part G: the 24-byte record copy loop

`ldr t, [a, #16]; ldr q0, [a], #24; subs c, c, #24; str t, [d, #16]; str q0, [d], #24; b.ne`,
as compiled in both `CopyFrom`s. -/
theorem addr24 (a : BitVec 64) (k : Nat) :
    a + BitVec.ofNat 64 (24 * k) + 24#64 = a + BitVec.ofNat 64 (24 * (k + 1)) := by
  rw [BitVec.add_assoc, show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, ← BitVec.ofNat_add]
  congr 2

theorem addr16 (a : BitVec 64) (k : Nat) :
    a + BitVec.ofNat 64 (24 * k) + 16#64 = a + BitVec.ofNat 64 (24 * k + 16) := by
  rw [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]

/-- Registers other than those listed are those of `r0`. -/
def Keep4 (t a c d : BitVec 5) (r r0 : BitVec 5 → BitVec 64) : Prop :=
  ∀ x, x ≠ t → x ≠ a → x ≠ c → x ≠ d → r x = r0 x

theorem Keep4.upd {t a c d y : BitVec 5} {r r0 : BitVec 5 → BitVec 64} (w : BitVec 64)
    (hy : y = t ∨ y = a ∨ y = c ∨ y = d) (h : Keep4 t a c d r r0) :
    Keep4 t a c d (upd r y w) r0 := by
  intro x h1 h2 h3 h4
  have : x ≠ y := by rintro rfl; rcases hy with rfl | rfl | rfl | rfl <;> contradiction
  rw [upd_ne _ _ this]; exact h x h1 h2 h3 h4

/-- The SIMD registers other than `v0` are those of `v0'`. -/
def KeepV (v v0 : BitVec 5 → BitVec 128) : Prop := ∀ x, x ≠ 0#5 → v x = v0 x

theorem copy_loop {env : LibEnv} (hE : EnvOk cpu env ex) {s0 : State} (hrun : s0.status = .Running)
    {F0 : Nat} {W : List (BitVec 32)} (S : Slice F0 W) (i0 : Nat)
    (t a c d : BitVec 5) (ht : t ≠ 31#5) (ha : a ≠ 31#5) (hc : c ≠ 31#5) (hd : d ≠ 31#5)
    (hta : t ≠ a) (htc : t ≠ c) (htd : t ≠ d) (hac : a ≠ c) (had : a ≠ d) (hcd : c ≠ d)
    (d0 : W[i0]?.bind decode = some (.ldr .W64 .X64 false (.gpr t) (.Offset (.gpr a) 16#64)))
    (d1 : W[i0 + 1]?.bind decode = some (.ldrSimd .Q128 0#5 (.PostIndex (.gpr a) 24#64)))
    (d2 : W[i0 + 2]?.bind decode = some (.addSubImm .W64 .SUBS (.gpr c) (.gpr c) 0x018#12 false))
    (d3 : W[i0 + 3]?.bind decode = some (.str .X64 (.gpr t) (.Offset (.gpr d) 16#64)))
    (d4 : W[i0 + 4]?.bind decode = some (.strSimd .Q128 0#5 (.PostIndex (.gpr d) 24#64)))
    (d5 : W[i0 + 5]?.bind decode = some (.bCond .NE 0xffffffffffffffec#64))
    (hb : F0 % 4 = 0 ∧ F0 + 4 * i0 + 24 ≤ 28888)
    (hr : ∀ j, j < 6 → bsslAeadText.relocAt? (F0 + 4 * i0 + 4 * j) = none)
    {ro : Bool} {src dst : BitVec 64} {bs : List (BitVec 8)} {G : SepProp} {sp : BitVec 64}
    {Q : State → Prop} (n : Nat) (hn : bs.length = 24 * n) (hn64 : 24 * n < 2 ^ 64)
    (r0 : BitVec 5 → BitVec 64) (v0 : BitVec 5 → BitVec 128)
    (hk : ∀ (r' : BitVec 5 → BitVec 64) (ps' : PState) (m' : Memory) (v' : BitVec 5 → BitVec 128),
      (P env.pl ex).CodeLoaded m' → Keep4 t a c d r' r0 → KeepV v' v0 →
      (m' ⊨ bytesIn ro src bs ∗ (dst ↦ₛ bs) ∗ G) →
      Reach cpu (P env.pl ex) (St env.pl s0 (F0 + 4 * i0 + 24) r' sp ps' m' v') Q) :
    ∀ (j k : Nat) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
      (v : BitVec 5 → BitVec 128) (D : List (BitVec 8)),
      k + (j + 1) = n → (P env.pl ex).CodeLoaded m →
      r a = src + BitVec.ofNat 64 (24 * k) → r d = dst + BitVec.ofNat 64 (24 * k) →
      r c = BitVec.ofNat 64 (24 * (j + 1)) → Agree D bs (24 * k) →
      Keep4 t a c d r r0 → KeepV v v0 →
      (m ⊨ bytesIn ro src bs ∗ (dst ↦ₛ D) ∗ G) →
      Reach cpu (P env.pl ex) (St env.pl s0 (F0 + 4 * i0) r sp ps m v) Q := by
  have hP := placeable hE
  intro j
  induction j with
  | zero => ?_
  | succ j ih => ?_
  all_goals
    intro k r ps m v D hkn hC hA hD hCc hag hK hV hm
    have hR := readable_of_bytesIn hm
    have hDl : D.length = bs.length := hag.1
    -- 0: ldr t, [a, #16]
    refine go hP hrun hC S i0 _ d0 (ex_ldr64_gpr t a ht ha 16#64 (by
        rw [hA, addr16]; exact canRead_slice hR _ 8 (by omega))) ?_ (hr := by
          simpa using hr 0 (by omega))
    rw [A4, hA, addr16]
    -- 1: ldr q0, [a], #24
    refine go hP hrun hC S (i0 + 1) _ d1 (ex_ldrq_post 0#5 a ha 24#64 (by
        rw [upd_ne _ _ hta.symm, hA]; exact canRead_slice hR _ 16 (by omega))) ?_
      (hr := by simpa [Nat.mul_add, Nat.add_assoc] using hr 1 (by omega))
      (hg := gate_simd hE _ rfl (fun rt h => by cases h))
    rw [A4, upd_ne _ _ hta.symm, hA]
    -- 2: subs c, c, #24
    refine go hP hrun hC S (i0 + 2) _ d2 (ex_subs_imm c c hc hc 0x018#12) ?_
      (hr := by simpa [Nat.mul_add, Nat.add_assoc] using hr 2 (by omega))
    rw [A4]
    simp only [upd_apply, hac.symm, htc.symm, if_false, hCc]
    -- 3: str t, [d, #16]
    have hm1 : m ⊨ (dst ↦ₛ D) ∗ (bytesIn ro src bs ∗ G) := Satisfies.of_eq hm (by ac_rfl)
    have w1 := sat_write64' hm1 (24 * k + 16) (by omega)
      (m.read64 (src + BitVec.ofNat 64 (24 * k + 16)))
    refine goC hP hrun hC S (i0 + 3) _ d3 (ex_str64_gpr t d ht hd 16#64 (by
        simp only [upd_apply, hcd.symm, had.symm, htd.symm, if_false]
        rw [hD, addr16]; exact w1.1)) (fun hC1 => ?_)
      (hr := by simpa [Nat.mul_add, Nat.add_assoc] using hr 3 (by omega))
    rw [A4]
    simp only [upd_apply, hcd.symm, had.symm, htd.symm, htc, hta, if_false, if_true, hD, addr16]
    simp only [upd_apply, hcd.symm, had.symm, htd.symm, htc, hta, if_false, if_true, hD, addr16] at hC1
    generalize m.write64 (dst + BitVec.ofNat 64 (24 * k + 16))
      (m.read64 (src + BitVec.ofNat 64 (24 * k + 16))) = M1 at hC1 w1 ⊢
    -- 4: str q0, [d], #24
    have l1 : (splice D (24 * k + 16) (unpack64 (m.read64 (src + BitVec.ofNat 64 (24 * k + 16))))).length =
        bs.length := by rw [splice_length _ _ _ (by simp; omega), hDl]
    have w2 := sat_write128 w1.2 (24 * k) (by omega) (m.read128 (src + BitVec.ofNat 64 (24 * k)))
    refine goC hP hrun hC1 S (i0 + 4) _ d4 (ex_strq_post 0#5 d hd 24#64 (by
        simp only [upd_apply, hcd.symm, had.symm, htd.symm, if_false]
        rw [hD]; exact w2.1)) (fun hC2 => ?_)
      (hr := by simpa [Nat.mul_add, Nat.add_assoc] using hr 4 (by omega))
      (hg := gate_simd hE _ rfl (fun rt h => by cases h))
    rw [A4]
    simp only [upd_apply, hcd.symm, had.symm, htd.symm, if_false, if_true, hD] at hC2 ⊢
    generalize M1.write128 (dst + BitVec.ofNat 64 (24 * k)) (m.read128 (src + BitVec.ofNat 64 (24 * k)))
      = M2 at hC2 w2 ⊢
    have hag' := agree_step hag (by omega) (m.read64 (src + BitVec.ofNat 64 (24 * k + 16)))
      (m.read128 (src + BitVec.ofNat 64 (24 * k)))
      (fun j hj => by rw [read64_of hR _ (by omega) j hj])
      (fun j hj => by rw [read128_of hR _ (by omega) j hj])
    generalize splice (splice D (24 * k + 16) (unpack64 (m.read64 (src + BitVec.ofNat 64 (24 * k + 16)))))
      (24 * k) (leBytes 16 (m.read128 (src + BitVec.ofNat 64 (24 * k)))) = D' at hag' w2
    -- 5: b.ne
    refine go hP hrun hC2 S (i0 + 5) _ d5 (ex_bcond .NE _) ?_
      (hr := by simpa [Nat.mul_add, Nat.add_assoc] using hr 5 (by omega))
    rw [ne_sub]
  · -- last record
    rw [if_neg (by simp), A4]
    have hk1 : 24 * (k + 1) = bs.length := by omega
    rw [hk1] at hag'
    rw [agree_full hag'] at w2
    refine hk _ _ _ _ hC2 ?_ ?_ (Satisfies.of_eq w2.2 (by ac_rfl))
    · exact Keep4.upd _ (by simp) (Keep4.upd _ (by simp) (Keep4.upd _ (by simp)
        (Keep4.upd _ (by simp) hK)))
    · intro x hx; simp only [upd_apply, hx, if_false]; exact hV x hx
  · -- next record
    rw [if_pos (by
      simp only [decide_eq_true_eq, hCc]
      exact (ofNat_ne_k (j + 1) 24 (by omega) (by decide) (by decide)).2 (by omega)),
      Abr env.pl (F0 + 4 * i0 + 4 + 4 + 4 + 4 + 4) (F0 + 4 * i0) _ (by
        rw [show F0 + 4 * i0 + 4 + 4 + 4 + 4 + 4 = (F0 + 4 * i0) + 20 by omega]
        exact ofNat_add_neg20 _)]
    refine ih (k + 1) _ _ _ _ D' (by omega) hC2 ?_ ?_ ?_ hag' ?_ ?_ (Satisfies.of_eq w2.2 (by ac_rfl))
    · simp only [upd_apply, had, hac, if_false, if_true]; exact addr24 _ _
    · simp only [upd_apply, if_true]; exact addr24 _ _
    · simp only [upd_apply, hcd, if_false, if_true, hCc]
      exact ofNat_mul_sub (j + 1) 24 (by omega) (by decide)
    · exact Keep4.upd _ (by simp) (Keep4.upd _ (by simp) (Keep4.upd _ (by simp)
        (Keep4.upd _ (by simp) hK)))
    · intro x hx; simp only [upd_apply, hx, if_false]; exact hV x hx

end ChachaPolyPubfam.Open.PartG
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartG
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw ChachaPolyPubfam.Open.PartE
/-! # Part G: `bssl::Array<CRYPTO_IOVEC>::CopyFrom` (text `0x25dc`)

Called by `MaybeInplaceArray::CopyFrom` for more than 16 iovecs, on an empty array: frees the old
(NULL) data, checks the count, `OPENSSL_malloc(24 n)`; NULL → return 0 (the error pushed by
`OPENSSL_malloc`); else copy the `n` records and return 1. -/
/-- Contract of `Array<CRYPTO_IOVEC>::CopyFrom(this = x0, span = (x1, x2))` on an empty array
(`this` = two zero words), ghost `(ro, bs, q)`: the `n = x2 > 0` records `bs` at `x1`. -/
def arrSpec (_cpu : V2.Cpu) (env : LibEnv) : Spec (Bool × List (BitVec 8) × ErrQ) :=
  Spec.allowOom
  { pre := fun (ro, bs, q) s0 =>
      ⌜bs.length = 24 * (s0.readReg64 .x2).toNat ∧ 0 < (s0.readReg64 .x2).toNat ∧
        bs.length + 8 < 2 ^ 64⌝ ∗
      (s0.readReg64 .x0 ↦₆₄ 0#64) ∗ ((s0.readReg64 .x0 + 8#64) ↦₆₄ 0#64) ∗
      bytesIn ro (s0.readReg64 .x1) bs ∗ libState repC env q ∗ frame s0 4336
    post := fun (ro, bs, q) s0 sf =>
      bytesIn ro (s0.readReg64 .x1) bs ∗ frame s0 4336 ∗
      ∃∗ p : BitVec 64, (s0.readReg64 .x0 ↦₆₄ p) ∗
        if p = 0#64 then
          ⌜sf.readReg64 .x0 = 0#64 ∧ env.reliable = false⌝ ∗ ((s0.readReg64 .x0 + 8#64) ↦₆₄ 0#64) ∗
            libPushed repC env q eMallocFailure
        else
          ⌜sf.readReg64 .x0 = 1#64 ∧ UserSpace.Range p bs.length⌝ ∗
            ((s0.readReg64 .x0 + 8#64) ↦₆₄ s0.readReg64 .x2) ∗
            opensslBlock env.A p bs.length ∗ (p ↦ₛ bs) ∗ libState repC env q }

end ChachaPolyPubfam.Open.PartG
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartG
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw ChachaPolyPubfam.Open.PartE
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
/-- The saved registers of a 48-byte frame at `S` (`x29, x30, x22, x21, x20, x19`). -/
def Sv3 (S : BitVec 64) (r : BitVec 5 → BitVec 64) : SepProp :=
  (S ↦₆₄ r 29#5) ∗ ((S + 8#64) ↦₆₄ r 30#5) ∗ ((S + 16#64) ↦₆₄ r 22#5) ∗
  ((S + 16#64 + 8#64) ↦₆₄ r 21#5) ∗ ((S + 32#64) ↦₆₄ r 20#5) ∗ ((S + 32#64 + 8#64) ↦₆₄ r 19#5)

theorem sv3_region {m : Memory} {S : BitVec 64} {r : BitVec 5 → BitVec 64} {F : SepProp}
    (hm : m ⊨ Sv3 S r ∗ F) : m ⊨ memRegion S 48 ∗ F := by
  unfold Sv3 at hm
  have a1 := sat_cells2_region (Satisfies.of_eq hm (by ac_rfl) : m ⊨ (S ↦₆₄ r 29#5) ∗
    ((S + 8#64) ↦₆₄ r 30#5) ∗ (((S + 16#64) ↦₆₄ r 22#5) ∗ ((S + 16#64 + 8#64) ↦₆₄ r 21#5) ∗
    ((S + 32#64) ↦₆₄ r 20#5) ∗ ((S + 32#64 + 8#64) ↦₆₄ r 19#5) ∗ F))
  have a2 := sat_cells2_region (Satisfies.of_eq a1 (by ac_rfl) : m ⊨ ((S + 16#64) ↦₆₄ r 22#5) ∗
    ((S + 16#64 + 8#64) ↦₆₄ r 21#5) ∗ (memRegion S 16 ∗
    ((S + 32#64) ↦₆₄ r 20#5) ∗ ((S + 32#64 + 8#64) ↦₆₄ r 19#5) ∗ F))
  have a3 := sat_cells2_region (Satisfies.of_eq a2 (by ac_rfl) : m ⊨ ((S + 32#64) ↦₆₄ r 20#5) ∗
    ((S + 32#64 + 8#64) ↦₆₄ r 19#5) ∗ (memRegion (S + 16#64) 16 ∗ memRegion S 16 ∗ F))
  have e2 : S + BitVec.ofNat 64 16 = S + 16#64 := rfl
  have e3 : S + 16#64 + BitVec.ofNat 64 16 = S + 32#64 := by rw [BitVec.add_assoc]; rfl
  have b1 := sat_merge (a := S + 16#64) (b := S + 32#64) (n := 16) (k := 16) e3.symm (by omega)
    (by omega) (Satisfies.of_eq a3 (by ac_rfl) : m ⊨ memRegion (S + 16#64) 16 ∗
      memRegion (S + 32#64) 16 ∗ (memRegion S 16 ∗ F))
  exact sat_merge (a := S) (b := S + 16#64) (n := 16) (k := 32) e2.symm (by omega) (by omega)
    (Satisfies.of_eq b1 (by ac_rfl) : m ⊨ memRegion S 16 ∗ memRegion (S + 16#64) (16 + 16) ∗ F)

theorem region48 {m : Memory} {S : BitVec 64} {F : SepProp} (hm : m ⊨ memRegion S 48 ∗ F) :
    ∃ a0 a1 b0 b1 c0 c1 : BitVec 64, m ⊨ ((S ↦₆₄ a0) ∗ ((S + 8#64) ↦₆₄ a1)) ∗
      (((S + 16#64) ↦₆₄ b0) ∗ ((S + 16#64 + 8#64) ↦₆₄ b1)) ∗
      (((S + 32#64) ↦₆₄ c0) ∗ ((S + 32#64 + 8#64) ↦₆₄ c1)) ∗ F := by
  have h1 := sat_split (a := S) 16 32 (by omega) hm
  have h2 := sat_split (a := S + BitVec.ofNat 64 16) 16 16 (by omega)
    (Satisfies.of_eq h1 (by ac_rfl) : m ⊨ memRegion (S + BitVec.ofNat 64 16) (16 + 16) ∗
      (memRegion S 16 ∗ F))
  have e3 : S + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 = S + 32#64 := by rw [BitVec.add_assoc]; rfl
  rw [e3, show S + BitVec.ofNat 64 16 = S + 16#64 from rfl] at h2
  obtain ⟨a0, a1, g1⟩ := sat_cells2 (Satisfies.of_eq h2 (by ac_rfl) : m ⊨ memRegion S 16 ∗
    (memRegion (S + 16#64) 16 ∗ memRegion (S + 32#64) 16 ∗ F))
  obtain ⟨b0, b1, g2⟩ := sat_cells2 (Satisfies.of_eq g1 (by ac_rfl) : m ⊨ memRegion (S + 16#64) 16 ∗
    ((S ↦₆₄ a0) ∗ ((S + 8#64) ↦₆₄ a1) ∗ memRegion (S + 32#64) 16 ∗ F))
  obtain ⟨c0, c1, g3⟩ := sat_cells2 (Satisfies.of_eq g2 (by ac_rfl) : m ⊨ memRegion (S + 32#64) 16 ∗
    (((S + 16#64) ↦₆₄ b0) ∗ ((S + 16#64 + 8#64) ↦₆₄ b1) ∗ (S ↦₆₄ a0) ∗ ((S + 8#64) ↦₆₄ a1) ∗ F))
  exact ⟨a0, a1, b0, b1, c0, c1, Satisfies.of_eq g3 (by ac_rfl)⟩

/-- The epilogue of `Array::CopyFrom`, indices 45–48. -/
theorem arr_epi (hP : bsslAeadLib.Placeable pl) {s1 : State} (hrun : s1.status = .Running)
    {m : Memory} (hC : (P pl ex).CodeLoaded m) {r r0 : BitVec 5 → BitVec 64} {S : BitVec 64}
    {ps : PState} {v : BitVec 5 → BitVec 128} {F : SepProp} {Q : State → Prop}
    (hal : S &&& 0b1111#64 = 0#64) (hm : m ⊨ Sv3 S r0 ∗ F)
    (hQ : ∀ r' : BitVec 5 → BitVec 64, r' 0#5 = r 0#5 →
      (∀ k : BitVec 5, k ≠ 19#5 → k ≠ 20#5 → k ≠ 21#5 → k ≠ 22#5 → k ≠ 29#5 → k ≠ 30#5 →
        r' k = r k) →
      r' 19#5 = r0 19#5 → r' 20#5 = r0 20#5 → r' 21#5 = r0 21#5 → r' 22#5 = r0 22#5 →
      r' 29#5 = r0 29#5 → r' 30#5 = r0 30#5 →
      Q (mkS s1 (r0 30#5) r' (S + 48#64) ps m v)) :
    Reach cpu (P pl ex) (St pl s1 9872 r S ps m v) Q := by
  unfold Sv3 at hm
  obtain ⟨x20, c20, x19, c19⟩ := pop2 (Satisfies.of_eq hm (by ac_rfl) : m ⊨ ((S + 32#64) ↦₆₄ r0 20#5) ∗
    ((S + 32#64 + 8#64) ↦₆₄ r0 19#5) ∗ ((S ↦₆₄ r0 29#5) ∗ ((S + 8#64) ↦₆₄ r0 30#5) ∗
    ((S + 16#64) ↦₆₄ r0 22#5) ∗ ((S + 16#64 + 8#64) ↦₆₄ r0 21#5) ∗ F))
  obtain ⟨x22, c22, x21, c21⟩ := pop2 (Satisfies.of_eq hm (by ac_rfl) : m ⊨ ((S + 16#64) ↦₆₄ r0 22#5) ∗
    ((S + 16#64 + 8#64) ↦₆₄ r0 21#5) ∗ ((S ↦₆₄ r0 29#5) ∗ ((S + 8#64) ↦₆₄ r0 30#5) ∗
    ((S + 32#64) ↦₆₄ r0 20#5) ∗ ((S + 32#64 + 8#64) ↦₆₄ r0 19#5) ∗ F))
  obtain ⟨x29, c29, x30, c30⟩ := pop2 (Satisfies.of_eq hm (by ac_rfl) : m ⊨ (S ↦₆₄ r0 29#5) ∗
    ((S + 8#64) ↦₆₄ r0 30#5) ∗ (((S + 16#64) ↦₆₄ r0 22#5) ∗ ((S + 16#64 + 8#64) ↦₆₄ r0 21#5) ∗
    ((S + 32#64) ↦₆₄ r0 20#5) ∗ ((S + 32#64 + 8#64) ↦₆₄ r0 19#5) ∗ F))
  refine go hP hrun hC sl_R 45 _ (by rfl)
    (ex_ldp64_sp 20#5 19#5 (by decide) (by decide) 32#64 hal c20 c19) ?_
  rw [A4, x20, x19]
  refine go hP hrun hC sl_R 46 _ (by rfl)
    (ex_ldp64_sp 22#5 21#5 (by decide) (by decide) 16#64 hal c22 c21) ?_
  rw [A4, x22, x21]
  refine go hP hrun hC sl_R 47 _ (by rfl)
    (ex_ldp64_post_sp 29#5 30#5 (by decide) (by decide) 0x30#64 hal c29 c30) ?_
  rw [A4, x29, x30]
  refine go hP hrun hC sl_R 48 _ (by rfl) ex_ret ?_
  rw [upd_same]
  refine Reach.done (hQ _ (by simp) ?_ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
  intro k a b c d e f
  simp [a, b, c, d, e, f]

theorem gen_regs {p : Program} {Q : State → Prop} {s : State} {pc : BitVec 64}
    {r' : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    (h : ∀ RR : BitVec 5 → BitVec 64, RR = r' → Reach cpu p (mkS s pc RR sp ps m v) Q) :
    Reach cpu p (mkS s pc r' sp ps m v) Q := h _ rfl

theorem oom_outcome {α : Type} {pl : Placement} {spec : Spec α} {x : α} {R : SepProp} {s0 sf : State}
    (hs : sf.status = .OutOfMemory) (hR : sf.mem ⊨ R)
    (ho : ∀ s s', spec.onOom x s s' = ⌜True⌝) : Outcome pl spec x R s0 sf := by
  refine Or.inr (Or.inr (Or.inr ⟨hs, ?_⟩))
  show sf.mem ⊨ spec.onOom x s0 sf ∗ R
  rw [ho, sat_pure_sep]; exact ⟨trivial, hR⟩

theorem upd_upd_same {α : Type} (r : BitVec 5 → α) (i : BitVec 5) (a b : α) :
    upd (upd r i a) i b = upd r i b := by
  funext j; simp only [upd_apply]; split <;> rfl

theorem sat_post3 {α : Type} {m : Memory} {A B L R : SepProp} {X : α → SepProp} (a : α)
    (h : m ⊨ X a ∗ A ∗ B ∗ L ∗ R) : m ⊨ (A ∗ B ∗ ∃∗ p, X p) ∗ L ∗ R := by
  have h2 := sat_sep_mono h (exists_intro_ent X a)
  exact Satisfies.of_eq h2 (by ac_rfl)

theorem toNat_ne_zero {x : BitVec 64} (h : 0 < x.toNat) : x ≠ 0#64 := by
  intro e; rw [e] at h; simp at h

theorem movk_const :
    (((0xaaaaaaaaaaaaaaaa#64 &&& ~~~(0xffff#64 <<< 0)) ||| ((0xaaab#16).zeroExtend 64 <<< 0)) &&&
      ~~~(0xffff#64 <<< 48)) ||| ((0x0aaa#16).zeroExtend 64 <<< 48) = 0x0aaaaaaaaaaaaaab#64 := by
  decide

theorem ne_lit (k : BitVec 5) (c : Nat) (h : k.toNat ≠ c) (hc : c < 32 := by decide) :
    k ≠ BitVec.ofNat 5 c := by
  intro e; subst e; apply h; simp; omega

theorem regs_done {r' rE R0 : BitVec 5 → BitVec 64}
    (qo : ∀ k : BitVec 5, k ≠ 19#5 → k ≠ 20#5 → k ≠ 21#5 → k ≠ 22#5 → k ≠ 29#5 → k ≠ 30#5 →
      r' k = rE k)
    (q19 : r' 19#5 = R0 19#5) (q20 : r' 20#5 = R0 20#5) (q21 : r' 21#5 = R0 21#5)
    (q22 : r' 22#5 = R0 22#5) (q29 : r' 29#5 = R0 29#5)
    (hk : ∀ k : BitVec 5, 23 ≤ k.toNat → k.toNat < 29 → rE k = R0 k) :
    ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → r' k = R0 k := by
  intro k a b
  by_cases c19 : k = 19#5
  · subst c19; exact q19
  by_cases c20 : k = 20#5
  · subst c20; exact q20
  by_cases c21 : k = 21#5
  · subst c21; exact q21
  by_cases c22 : k = 22#5
  · subst c22; exact q22
  by_cases c29 : k = 29#5
  · subst c29; exact q29
  rw [qo k c19 c20 c21 c22 c29 (by intro e; subst e; simp at b)]
  refine hk k ?_ ?_
  · rcases Nat.lt_or_ge k.toNat 23 with h | h
    · exfalso
      have : k.toNat = 19 ∨ k.toNat = 20 ∨ k.toNat = 21 ∨ k.toNat = 22 := by omega
      rcases this with h | h | h | h
      · exact c19 (BitVec.eq_of_toNat_eq h)
      · exact c20 (BitVec.eq_of_toNat_eq h)
      · exact c21 (BitVec.eq_of_toNat_eq h)
      · exact c22 (BitVec.eq_of_toNat_eq h)
    · exact h
  · rcases Nat.lt_or_ge k.toNat 29 with h | h
    · exact h
    · exfalso; exact c29 (BitVec.eq_of_toNat_eq (show k.toNat = 29 by omega))

/-- The frame of `Array::CopyFrom` back together. -/
theorem arr_frame {m : Memory} {S sp : BitVec 64} {F : SepProp} (hS : S + 48#64 = sp)
    (hm : m ⊨ memRegion (S - 4288#64) 4288 ∗ memRegion S 48 ∗ F) :
    m ⊨ memRegion (sp - 4336#64) 4336 ∗ F := by
  have h := sat_merge (a := S - 4288#64) (b := S) (n := 4288) (k := 48) (by bv_omega) (by omega)
    (by omega) hm
  rw [show sp - 4336#64 = S - 4288#64 by rw [← hS]; bv_omega]
  exact h

/-- From index 17 (after `OPENSSL_free(NULL)`): clear, check, allocate, copy, return. -/
theorem arr_mid {env : LibEnv} (hE : EnvOk cpu env ex) {s0 s1 : State}
    (hrun : s1.status = .Running) {m : Memory} (hC : (P env.pl ex).CodeLoaded m)
    {ro : Bool} {bs : List (BitVec 8)} {q : ErrQ} {R : SepProp}
    {r : BitVec 5 → BitVec 64} {S : BitVec 64} {ps : PState} {v : BitVec 5 → BitVec 128}
    (hS : S + 48#64 = s0.sp) (halS : S &&& 0b1111#64 = 0#64)
    (h19 : r 19#5 = BitVec.ofNat 64 bs.length) (h20 : r 20#5 = s0.readReg64 .x1)
    (h21 : r 21#5 = s0.readReg64 .x2) (h22 : r 22#5 = s0.readReg64 .x0)
    (hk : ∀ k : BitVec 5, 23 ≤ k.toNat → k.toNat < 29 → r k = s0.regs.regs k)
    (hv : VK v s0.vregs.regs)
    (hlen : bs.length = 24 * (s0.readReg64 .x2).toNat) (hn0 : 0 < (s0.readReg64 .x2).toNat)
    (hn8 : bs.length + 8 < 2 ^ 64)
    (hm : m ⊨ Sv3 S s0.regs.regs ∗ ((s0.readReg64 .x0 ↦₆₄ 0#64) ∗ ((s0.readReg64 .x0 + 8#64) ↦₆₄ 0#64)) ∗
      bytesIn ro (s0.readReg64 .x1) bs ∗ libState repC env q ∗ memRegion (S - 4288#64) 4288 ∗
      Lent env.pl ∗ R) :
    Reach cpu (P env.pl ex) (St env.pl s1 9760 r S ps m v)
      (Outcome env.pl (arrSpec cpu env) (ro, bs, q) R s0) := by
  have hP := placeable hE
  generalize e0 : s0.readReg64 .x0 = th at hm h22
  generalize e1 : s0.readReg64 .x1 = src at hm h20
  -- 17: stp xzr, xzr, [x22]
  obtain ⟨w1, w2, n1⟩ := stp_sat (x := 0#64) (y := 0#64)
    (Satisfies.of_eq hm (by ac_rfl) : m ⊨ (th ↦₆₄ 0#64) ∗ ((th + 8#64) ↦₆₄ 0#64) ∗
      (Sv3 S s0.regs.regs ∗ bytesIn ro src bs ∗ libState repC env q ∗ memRegion (S - 4288#64) 4288 ∗
        Lent env.pl ∗ R))
  refine goC hP hrun hC sl_R 17 _ (by rfl)
    (ex_stp_xzr_gpr 22#5 (by decide) 0#64 (by rw [h22, BitVec.add_zero]; exact w1)
      (by rw [h22, BitVec.add_zero]; exact w2)) (fun hC1 => ?_)
  rw [A4]
  rw [h22, BitVec.add_zero] at hC1 ⊢
  generalize (m.write64 th 0#64).write64 (th + 8#64) 0#64 = M1 at n1 hC1 ⊢
  -- 18: cbz x21
  refine go hP hrun hC1 sl_R 18 _ (by rfl) (ex_cbz 21#5 (by decide) 0x68#64) ?_
  rw [if_neg (by rw [h21]; exact toNat_ne_zero hn0), A4]
  -- 19–21: x8 := 0x0aaaaaaaaaaaaaab
  refine go hP hrun hC1 sl_R 19 _ (by rfl) (ex_orr_imm_xzr 8#5 (by decide) 0xaaaaaaaaaaaaaaaa#64) ?_
  rw [A4]
  refine go hP hrun hC1 sl_R 20 _ (by rfl) (ex_movk 8#5 (by decide) 0xaaab#16 0) ?_
  rw [A4]
  refine go hP hrun hC1 sl_R 21 _ (by rfl) (ex_movk 8#5 (by decide) 0x0aaa#16 48) ?_
  rw [A4]
  simp only [upd_apply, if_true, BitVec.reduceEq, if_false]
  rw [upd_upd_same, upd_upd_same, movk_const]
  -- 22, 23: cmp x21, x8; b.cc
  refine go hP hrun hC1 sl_R 22 _ (by rfl) (ex_cmp_reg 21#5 8#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC1 sl_R 23 _ (by rfl) (ex_bcond .CC _) ?_
  simp only [upd_apply, if_true, BitVec.reduceEq, if_false]
  rw [cc_sub, h21, if_pos (by
    have : (0x0aaaaaaaaaaaaaab#64 : BitVec 64).toNat = 768614336404564651 := by decide
    simp only [this, decide_eq_true_eq]; omega), Abr env.pl 9784 9824 _ (by decide)]
  -- 33: mov x0, x19
  refine go hP hrun hC1 sl_R 33 _ (by rfl) (ex_mov 0#5 19#5 (by decide) (by decide)) ?_
  rw [A4]
  -- 34: bl OPENSSL_malloc
  refine go_call hP hrun hC1 sl_R 34 9828 0x26a4 "OPENSSL_malloc" (by decide +kernel)
    (by decide +kernel) (by unfold bsslAeadText; decide +kernel) ?_
  have hsplit : M1 ⊨ libState repC env q ∗ memRegion (S - 4288#64) 4288 ∗ Lent env.pl ∗
      (Sv3 S s0.regs.regs ∗ (th ↦₆₄ 0#64) ∗ ((th + 8#64) ↦₆₄ 0#64) ∗ bytesIn ro src bs ∗ R) :=
    Satisfies.of_eq n1 (by ac_rfl)
  refine call_malloc hE q bs.length _ hrun halS hC1 (by
      simp only [upd_apply, BitVec.reduceEq, if_false, if_true, h19]
      exact ofNat_toNat_lt _ (by omega)) hsplit ?_ ?_ ?_
  · -- NULL
    intro sf hret hx0 hrel hmf
    have hrel' : env.reliable = false := by rcases hrel with h | h; exact h; omega
    refine Reach.congr (mkS_of_ret hret (pc := A env.pl 9832) (by simp)) ?_
    have k22 : sf.regs.regs 22#5 = th := by
      rw [hret.kept 22#5 (by decide) (by decide)]; simp [h22]
    have m2 : sf.mem ⊨ (th ↦₆₄ 0#64) ∗ (libPushed repC env q eMallocFailure ∗
        memRegion (S - 4288#64) 4288 ∗ Lent env.pl ∗ Sv3 S s0.regs.regs ∗ ((th + 8#64) ↦₆₄ 0#64) ∗
        bytesIn ro src bs ∗ R) := Satisfies.of_eq hmf (by ac_rfl)
    have m3 := sat64_write m2 0#64
    refine goC hP hret.running hret.code sl_R 35 _ (by rfl)
      (ex_str64_gpr 0#5 22#5 (by decide) (by decide) 0#64 (by
        rw [k22, BitVec.add_zero]; exact (sat64_read m2).2.2)) (fun hC2 => ?_)
    rw [A4]
    rw [k22, BitVec.add_zero, hx0] at hC2 ⊢
    generalize sf.mem.write64 th 0#64 = M2 at m3 hC2 ⊢
    refine go hP hret.running hC2 sl_R 36 _ (by rfl) (ex_cbz 0#5 (by decide) 0x24#64) ?_
    rw [if_pos hx0, Abr env.pl 9836 9872 _ (by decide)]
    refine arr_epi hP hret.running hC2 halS (r0 := s0.regs.regs)
      (Satisfies.of_eq m3 (by ac_rfl) : M2 ⊨ Sv3 S s0.regs.regs ∗ ((th ↦₆₄ 0#64) ∗
        ((th + 8#64) ↦₆₄ 0#64) ∗ bytesIn ro src bs ∗ libPushed repC env q eMallocFailure ∗
        memRegion (S - 4288#64) 4288 ∗ Lent env.pl ∗ R)) ?_
    intro r' q0 qo q19 q20 q21 q22 q29 q30
    refine outcome_of_done (done_of_mkS hret.running rfl (by rw [hS]) ?_ ?_ ?_)
    · refine regs_done qo q19 q20 q21 q22 q29 (fun k a b => ?_)
      rw [hret.kept k (by omega) (by omega)]
      simp only [upd_apply, ne_lit k 0 (by omega), ne_lit k 8 (by omega), ne_lit k 30 (by omega),
        if_false]
      exact hk k a b
    · intro k a b
      rw [hret.vkept k a b]; exact hv k a b
    · simp only [arrSpec, Spec.allowOom, frame, stackFrame, e0, e1]
      have mm := sv3_region (Satisfies.of_eq m3 (by ac_rfl) : M2 ⊨ Sv3 S s0.regs.regs ∗
        (memRegion (S - 4288#64) 4288 ∗ (th ↦₆₄ 0#64) ∗ ((th + 8#64) ↦₆₄ 0#64) ∗ bytesIn ro src bs ∗
          libPushed repC env q eMallocFailure ∗ Lent env.pl ∗ R))
      have mm2 := arr_frame hS (Satisfies.of_eq mm (by ac_rfl) : M2 ⊨ memRegion (S - 4288#64) 4288 ∗
        memRegion S 48 ∗ ((th ↦₆₄ 0#64) ∗ ((th + 8#64) ↦₆₄ 0#64) ∗ bytesIn ro src bs ∗
          libPushed repC env q eMallocFailure ∗ Lent env.pl ∗ R))
      refine Satisfies.of_eq (P := (∃∗ p : BitVec 64, (th ↦₆₄ p) ∗ if p = 0#64 then
          ⌜(mkS sf (s0.regs.regs 30#5) r' (S + 48#64) sf.pstate M2 sf.vregs.regs).readReg64 .x0 = 0#64 ∧
            env.reliable = false⌝ ∗ ((th + 8#64) ↦₆₄ 0#64) ∗ libPushed repC env q eMallocFailure
          else ⌜(mkS sf (s0.regs.regs 30#5) r' (S + 48#64) sf.pstate M2 sf.vregs.regs).readReg64 .x0 = 1#64 ∧
            UserSpace.Range p bs.length⌝ ∗ ((th + 8#64) ↦₆₄ s0.readReg64 .x2) ∗
            opensslBlock env.A p bs.length ∗ (p ↦ₛ bs) ∗ libState repC env q) ∗
          (bytesIn ro src bs ∗ memRegion (s0.sp - 4336#64) 4336 ∗ Lent env.pl ∗ R)) ?_ (by ac_rfl)
      rw [sepExists_sepConj, sat_sepExists]
      refine ⟨0#64, ?_⟩
      rw [if_pos rfl]
      have hx : (mkS sf (s0.regs.regs 30#5) r' (S + 48#64) sf.pstate M2 sf.vregs.regs).readReg64 .x0 =
          0#64 := by rw [show Reg.x0 = Reg.gpr 0#5 from rfl, mkS_readGpr, if_neg (by decide), q0, hx0]
      refine Satisfies.of_eq (P := ⌜(mkS sf (s0.regs.regs 30#5) r' (S + 48#64) sf.pstate M2
          sf.vregs.regs).readReg64 .x0 = 0#64 ∧ env.reliable = false⌝ ∗ (memRegion (s0.sp - 4336#64) 4336 ∗
          (th ↦₆₄ 0#64) ∗ ((th + 8#64) ↦₆₄ 0#64) ∗ bytesIn ro src bs ∗
          libPushed repC env q eMallocFailure ∗ Lent env.pl ∗ R)) ?_ (by ac_rfl)
      rw [sat_pure_sep]
      exact ⟨⟨hx, hrel'⟩, mm2⟩
  · -- a block
    intro sf hret hx0 hmf
    generalize ep : sf.regs.regs 0#5 = p at hx0 hmf
    refine Reach.congr (mkS_of_ret hret (pc := A env.pl 9832) (by simp)) ?_
    have k22 : sf.regs.regs 22#5 = th := by
      rw [hret.kept 22#5 (by decide) (by decide)]; simp [h22]
    have k21 : sf.regs.regs 21#5 = s0.readReg64 .x2 := by
      rw [hret.kept 21#5 (by decide) (by decide)]; simp [h21]
    have k20 : sf.regs.regs 20#5 = src := by
      rw [hret.kept 20#5 (by decide) (by decide)]; simp [h20]
    have k19 : sf.regs.regs 19#5 = BitVec.ofNat 64 bs.length := by
      rw [hret.kept 19#5 (by decide) (by decide)]; simp [h19]
    have hw := B.within_split' hmf
    have hpos : 0 < bs.length := by omega
    have hrng : UserSpace.Range p bs.length := B.rng_memRegion (sat_swap hw) hpos
    have hw3 := B.unwithin (sat_swap (B.unwithin hw))
    obtain ⟨D, hDl, hD⟩ := sat_region_bytes (by omega) hw3
    -- 35: str x0, [x22]
    have m2 : sf.mem ⊨ (th ↦₆₄ 0#64) ∗ ((p ↦ₛ D) ∗ opensslBlock env.A p bs.length ∗
        libState repC env q ∗ memRegion (S - 4288#64) 4288 ∗ Lent env.pl ∗ Sv3 S s0.regs.regs ∗
        ((th + 8#64) ↦₆₄ 0#64) ∗ bytesIn ro src bs ∗ R) := Satisfies.of_eq hD (by ac_rfl)
    have m3 := sat64_write m2 p
    refine goC hP hret.running hret.code sl_R 35 _ (by rfl)
      (ex_str64_gpr 0#5 22#5 (by decide) (by decide) 0#64 (by
        rw [k22, BitVec.add_zero]; exact (sat64_read m2).2.2)) (fun hC2 => ?_)
    rw [A4]
    rw [k22, BitVec.add_zero, ep] at hC2 ⊢
    generalize sf.mem.write64 th p = M2 at m3 hC2 ⊢
    -- 36: cbz x0
    refine go hP hret.running hC2 sl_R 36 _ (by rfl) (ex_cbz 0#5 (by decide) 0x24#64) ?_
    rw [ep, if_neg hx0, A4]
    -- 37: str x21, [x22, #8]
    have m4 : M2 ⊨ ((th + 8#64) ↦₆₄ 0#64) ∗ ((th ↦₆₄ p) ∗ (p ↦ₛ D) ∗
        opensslBlock env.A p bs.length ∗ libState repC env q ∗ memRegion (S - 4288#64) 4288 ∗
        Lent env.pl ∗ Sv3 S s0.regs.regs ∗ bytesIn ro src bs ∗ R) := Satisfies.of_eq m3 (by ac_rfl)
    have m5 := sat64_write m4 (s0.readReg64 .x2)
    refine goC hP hret.running hC2 sl_R 37 _ (by rfl)
      (ex_str64_gpr 21#5 22#5 (by decide) (by decide) 8#64 (by
        rw [k22]; exact (sat64_read m4).2.2)) (fun hC3 => ?_)
    rw [A4]
    rw [k22, k21] at hC3 ⊢
    generalize M2.write64 (th + 8#64) (s0.readReg64 .x2) = M3 at m5 hC3 ⊢
    -- 38–43: the copy
    have hn1 : (s0.readReg64 .x2).toNat - 1 + 1 = (s0.readReg64 .x2).toNat := by omega
    show Reach cpu (P env.pl ex) (St env.pl sf (9692 + 4 * 38) sf.regs.regs S sf.pstate M3
      sf.vregs.regs) _
    refine copy_loop hE hret.running sl_R 38 8#5 20#5 19#5 0#5 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by decide)
      (by intro j hj; interval_cases j <;> decide +kernel) (s0.readReg64 .x2).toNat hlen (by omega)
      sf.regs.regs sf.vregs.regs (fun r' ps' m' v' hC4 hK hV hm' => ?_)
      ((s0.readReg64 .x2).toNat - 1) 0 sf.regs.regs sf.pstate M3 sf.vregs.regs D (by omega) hC3
      (by rw [k20]; simp) (by rw [ep]; simp) (by rw [k19, hlen, hn1])
      (agree_zero D bs (by omega)) (fun _ _ _ _ _ => rfl) (fun _ _ => rfl)
      (Satisfies.of_eq m5 (by ac_rfl) : M3 ⊨ bytesIn ro src bs ∗ (p ↦ₛ D) ∗
        (((th + 8#64) ↦₆₄ s0.readReg64 .x2) ∗ (th ↦₆₄ p) ∗ opensslBlock env.A p bs.length ∗
        libState repC env q ∗ memRegion (S - 4288#64) 4288 ∗ Lent env.pl ∗ Sv3 S s0.regs.regs ∗ R))
    -- 44: mov w0, #1
    refine go hP hret.running hC4 sl_R 44 _ (by rfl) (ex_movz32 0#5 (by decide) 0x0001#16) ?_
    rw [A4]
    refine arr_epi hP hret.running hC4 halS (r0 := s0.regs.regs)
      (Satisfies.of_eq hm' (by ac_rfl) : m' ⊨ Sv3 S s0.regs.regs ∗ (bytesIn ro src bs ∗ (p ↦ₛ bs) ∗
        ((th + 8#64) ↦₆₄ s0.readReg64 .x2) ∗ (th ↦₆₄ p) ∗ opensslBlock env.A p bs.length ∗
        libState repC env q ∗ memRegion (S - 4288#64) 4288 ∗ Lent env.pl ∗ R)) ?_
    intro r'' q0 qo q19 q20 q21 q22 q29 q30
    refine outcome_of_done (done_of_mkS hret.running rfl (by rw [hS]) ?_ ?_ ?_)
    · refine regs_done qo q19 q20 q21 q22 q29 (fun k a b => ?_)
      simp only [upd_apply, ne_lit k 0 (by omega), if_false]
      rw [hK k (ne_lit k 8 (by omega)) (ne_lit k 20 (by omega)) (ne_lit k 19 (by omega))
        (ne_lit k 0 (by omega)), hret.kept k (by omega) (by omega)]
      simp only [upd_apply, ne_lit k 0 (by omega), ne_lit k 8 (by omega), ne_lit k 30 (by omega),
        if_false]
      exact hk k a b
    · intro k a b
      have hk0 : k ≠ 0#5 := ne_lit k 0 (by omega)
      rw [hV k hk0, hret.vkept k a b]; exact hv k a b
    · simp only [arrSpec, Spec.allowOom, frame, stackFrame, e0, e1]
      have mm := sv3_region (Satisfies.of_eq hm' (by ac_rfl) : m' ⊨ Sv3 S s0.regs.regs ∗
        (memRegion (S - 4288#64) 4288 ∗ bytesIn ro src bs ∗ (p ↦ₛ bs) ∗
        ((th + 8#64) ↦₆₄ s0.readReg64 .x2) ∗ (th ↦₆₄ p) ∗ opensslBlock env.A p bs.length ∗
        libState repC env q ∗ Lent env.pl ∗ R))
      have mm2 := arr_frame hS (Satisfies.of_eq mm (by ac_rfl) : m' ⊨ memRegion (S - 4288#64) 4288 ∗
        memRegion S 48 ∗ (bytesIn ro src bs ∗ (p ↦ₛ bs) ∗
        ((th + 8#64) ↦₆₄ s0.readReg64 .x2) ∗ (th ↦₆₄ p) ∗ opensslBlock env.A p bs.length ∗
        libState repC env q ∗ Lent env.pl ∗ R))
      have hx : (mkS sf (s0.regs.regs 30#5) r'' (S + 48#64) ps' m' v').readReg64 .x0 = 1#64 := by
        rw [show Reg.x0 = Reg.gpr 0#5 from rfl, mkS_readGpr, if_neg (by decide), q0]
        simp only [upd_apply, if_true]; decide
      generalize mkS sf (s0.regs.regs 30#5) r'' (S + 48#64) ps' m' v' = sF at hx ⊢
      refine sat_post3 p ?_
      rw [if_neg hx0]
      refine Satisfies.of_eq (P := ⌜sF.readReg64 .x0 = 1#64 ∧ UserSpace.Range p bs.length⌝ ∗
        (memRegion (s0.sp - 4336#64) 4336 ∗ bytesIn ro src bs ∗ (p ↦ₛ bs) ∗
        ((th + 8#64) ↦₆₄ s0.readReg64 .x2) ∗ (th ↦₆₄ p) ∗ opensslBlock env.A p bs.length ∗
        libState repC env q ∗ Lent env.pl ∗ R)) ?_ (by ac_rfl)
      rw [sat_pure_sep]
      exact ⟨⟨hx, hrng⟩, mm2⟩
  · -- out of memory
    intro sf hs hF
    exact oom_outcome hs (sat_right (sat_right (sat_right (sat_right hF))))
      (fun _ _ => rfl)

theorem look_arr : lookup arrSym bsslAeadText.symbols = some 0x25dc := by
  unfold arrSym bsslAeadText; decide +kernel

/-- The contract of `Array<CRYPTO_IOVEC>::CopyFrom`. -/
theorem arr_ok : codeOkAll (fun pl => A pl 0x25dc) arrSpec := by
  refine codeOkAll_of' fun cpu env ex x R s0 hent => ?_
  obtain ⟨ro, bs, q⟩ := x
  obtain ⟨hE, hpc, hrun, hpre, hal, hC⟩ := hent
  have hP := placeable hE
  refine Reach.congr (start (off := 0x25dc) hpc).symm ?_
  simp only [arrSpec, Spec.allowOom, frame, stackFrame] at hpre
  rw [sepConj_assoc, sat_pure_sep] at hpre
  obtain ⟨⟨hlen, hn0, hn8⟩, hm⟩ := hpre
  have e0 : s0.readReg64 .x0 = s0.regs.regs 0#5 := rfl
  have e1 : s0.readReg64 .x1 = s0.regs.regs 1#5 := rfl
  have e2 : s0.readReg64 .x2 = s0.regs.regs 2#5 := rfl
  generalize hth : s0.readReg64 .x0 = th at hm
  generalize hsrc : s0.readReg64 .x1 = src at hm
  -- the frame
  have hm1 := sat_split (a := s0.sp - 4336#64) 4288 48 (by omega)
    (Satisfies.of_eq hm (by ac_rfl) : s0.mem ⊨ memRegion (s0.sp - 4336#64) (4288 + 48) ∗
      ((th ↦₆₄ 0#64) ∗ ((th + 8#64) ↦₆₄ 0#64) ∗ bytesIn ro src bs ∗ libState repC env q ∗
        Lent env.pl ∗ R))
  have e48 : s0.sp - 4336#64 + BitVec.ofNat 64 4288 = s0.sp - 48#64 := by bv_omega
  rw [e48] at hm1
  obtain ⟨a0, a1, b0, b1, c0, c1, hm2⟩ := region48 (Satisfies.of_eq hm1 (by ac_rfl) :
    s0.mem ⊨ memRegion (s0.sp - 48#64) 48 ∗ (memRegion (s0.sp - 4336#64) 4288 ∗
      (th ↦₆₄ 0#64) ∗ ((th + 8#64) ↦₆₄ 0#64) ∗ bytesIn ro src bs ∗ libState repC env q ∗
        Lent env.pl ∗ R))
  have halS : (s0.sp - 48#64) &&& 0b1111#64 = 0#64 := align_sub s0.sp 48 (by decide) (by decide) hal
  have eS : s0.sp + 0xffffffffffffffd0#64 = s0.sp - 48#64 := by bv_omega
  generalize hSg : s0.sp - 48#64 = S at hm2 halS eS
  -- 0: stp x29, x30, [sp, #-48]!
  obtain ⟨w1, w2, n1⟩ := stp_sat (x := s0.regs.regs 29#5) (y := s0.regs.regs 30#5)
    (Satisfies.of_eq hm2 (by ac_rfl) : s0.mem ⊨ (S ↦₆₄ a0) ∗ ((S + 8#64) ↦₆₄ a1) ∗
      ((((S + 16#64) ↦₆₄ b0) ∗ ((S + 16#64 + 8#64) ↦₆₄ b1)) ∗
      (((S + 32#64) ↦₆₄ c0) ∗ ((S + 32#64 + 8#64) ↦₆₄ c1)) ∗ (memRegion (s0.sp - 4336#64) 4288 ∗
      (th ↦₆₄ 0#64) ∗ ((th + 8#64) ↦₆₄ 0#64) ∗ bytesIn ro src bs ∗ libState repC env q ∗
        Lent env.pl ∗ R)))
  refine goC hP hrun hC sl_R 0 _ (by rfl)
    (ex_stp64_pre_sp 29#5 30#5 (by decide) (by decide) 0xffffffffffffffd0#64 hal
      (by rw [eS]; exact w1) (by rw [eS]; exact w2)) (fun hC1 => ?_)
  rw [A4, eS]
  rw [eS] at hC1
  generalize (s0.mem.write64 S (s0.regs.regs 29#5)).write64 (S + 8#64) (s0.regs.regs 30#5) = M1
    at n1 hC1 ⊢
  -- 1: stp x22, x21, [sp, #16]
  obtain ⟨w1, w2, n2⟩ := stp_sat (x := s0.regs.regs 22#5) (y := s0.regs.regs 21#5)
    (Satisfies.of_eq n1 (by ac_rfl) : M1 ⊨ ((S + 16#64) ↦₆₄ b0) ∗ ((S + 16#64 + 8#64) ↦₆₄ b1) ∗
      ((S ↦₆₄ s0.regs.regs 29#5) ∗ ((S + 8#64) ↦₆₄ s0.regs.regs 30#5) ∗
      (((S + 32#64) ↦₆₄ c0) ∗ ((S + 32#64 + 8#64) ↦₆₄ c1)) ∗ (memRegion (s0.sp - 4336#64) 4288 ∗
      (th ↦₆₄ 0#64) ∗ ((th + 8#64) ↦₆₄ 0#64) ∗ bytesIn ro src bs ∗ libState repC env q ∗
        Lent env.pl ∗ R)))
  refine goC hP hrun hC1 sl_R 1 _ (by rfl)
    (ex_stp64_sp 22#5 21#5 (by decide) (by decide) 16#64 halS w1 w2) (fun hC2 => ?_)
  rw [A4]
  generalize (M1.write64 (S + 16#64) (s0.regs.regs 22#5)).write64 (S + 16#64 + 8#64)
    (s0.regs.regs 21#5) = M2 at n2 hC2 ⊢
  -- 2: mov x22, x0; 3: mov w8, #24
  refine go hP hrun hC2 sl_R 2 _ (by rfl) (ex_mov 22#5 0#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC2 sl_R 3 _ (by rfl) (ex_movz32 8#5 (by decide) 0x0018#16) ?_
  rw [A4]
  -- 4: ldp x0, x9, [x0]
  have r0a := sat64_read (Satisfies.of_eq n2 (by ac_rfl) : M2 ⊨ (th ↦₆₄ 0#64) ∗
    (((S + 16#64) ↦₆₄ s0.regs.regs 22#5) ∗ ((S + 16#64 + 8#64) ↦₆₄ s0.regs.regs 21#5) ∗
      (S ↦₆₄ s0.regs.regs 29#5) ∗ ((S + 8#64) ↦₆₄ s0.regs.regs 30#5) ∗
      (((S + 32#64) ↦₆₄ c0) ∗ ((S + 32#64 + 8#64) ↦₆₄ c1)) ∗ memRegion (s0.sp - 4336#64) 4288 ∗
      ((th + 8#64) ↦₆₄ 0#64) ∗ bytesIn ro src bs ∗ libState repC env q ∗ Lent env.pl ∗ R))
  have r0b := sat64_read (Satisfies.of_eq n2 (by ac_rfl) : M2 ⊨ ((th + 8#64) ↦₆₄ 0#64) ∗
    (((S + 16#64) ↦₆₄ s0.regs.regs 22#5) ∗ ((S + 16#64 + 8#64) ↦₆₄ s0.regs.regs 21#5) ∗
      (S ↦₆₄ s0.regs.regs 29#5) ∗ ((S + 8#64) ↦₆₄ s0.regs.regs 30#5) ∗
      (((S + 32#64) ↦₆₄ c0) ∗ ((S + 32#64 + 8#64) ↦₆₄ c1)) ∗ memRegion (s0.sp - 4336#64) 4288 ∗
      (th ↦₆₄ 0#64) ∗ bytesIn ro src bs ∗ libState repC env q ∗ Lent env.pl ∗ R))
  have t0 : s0.regs.regs 0#5 = th := by rw [← e0, hth]
  refine go hP hrun hC2 sl_R 4 _ (by rfl) (ex_ldp64_gpr 0#5 9#5 0#5 (by decide) (by decide)
    (by decide) 0#64 (by simp only [upd_apply, BitVec.reduceEq, if_false, t0, BitVec.add_zero]; exact r0a.2.1)
    (by simp only [upd_apply, BitVec.reduceEq, if_false, t0, BitVec.add_zero]; exact r0b.2.1)) ?_
  rw [A4]
  simp only [upd_apply, BitVec.reduceEq, if_false, t0, BitVec.add_zero, r0a.1, r0b.1]
  -- 5: add x10, x2, x2, lsl #1
  refine go hP hrun hC2 sl_R 5 _ (by rfl)
    (ex_add_shift 10#5 2#5 2#5 (by decide) (by decide) (by decide) .LSL 1) ?_
  rw [A4]
  -- 6: stp x20, x19, [sp, #32]
  obtain ⟨w1, w2, n3⟩ := stp_sat (x := s0.regs.regs 20#5) (y := s0.regs.regs 19#5)
    (Satisfies.of_eq n2 (by ac_rfl) : M2 ⊨ ((S + 32#64) ↦₆₄ c0) ∗ ((S + 32#64 + 8#64) ↦₆₄ c1) ∗
      (((S + 16#64) ↦₆₄ s0.regs.regs 22#5) ∗ ((S + 16#64 + 8#64) ↦₆₄ s0.regs.regs 21#5) ∗
      (S ↦₆₄ s0.regs.regs 29#5) ∗ ((S + 8#64) ↦₆₄ s0.regs.regs 30#5) ∗
      memRegion (s0.sp - 4336#64) 4288 ∗
      (th ↦₆₄ 0#64) ∗ ((th + 8#64) ↦₆₄ 0#64) ∗ bytesIn ro src bs ∗ libState repC env q ∗
        Lent env.pl ∗ R))
  refine goC hP hrun hC2 sl_R 6 _ (by rfl)
    (ex_stp64_sp 20#5 19#5 (by decide) (by decide) 32#64 halS (by simpa using w1)
      (by simpa using w2)) (fun hC3 => ?_)
  rw [A4]
  simp only [upd_apply, BitVec.reduceEq, if_false] at hC3 ⊢
  generalize (M2.write64 (S + 32#64) (s0.regs.regs 20#5)).write64 (S + 32#64 + 8#64)
    (s0.regs.regs 19#5) = M3 at n3 hC3 ⊢
  -- 7: mov x29, sp; 8: lsl x19, x10, #3; 9: madd; 10: add x9, x19, x1
  refine go hP hrun hC3 sl_R 7 _ (by rfl) (ex_add_gpr_sp 29#5 (by decide) 0#12) ?_
  rw [A4]
  refine go hP hrun hC3 sl_R 8 _ (by rfl)
    (ex_bitfield .UBFM 19#5 10#5 (by decide) (by decide) 61 60) ?_
  rw [A4, lsl3']
  refine go hP hrun hC3 sl_R 9 _ (by rfl)
    (ex_madd 8#5 9#5 8#5 0#5 (by decide) (by decide) (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC3 sl_R 10 _ (by rfl)
    (ex_add_shift0 9#5 19#5 1#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  -- 11–13: cmp x9, x0; ccmp x8, x1, #0, hi; b.hi (never)
  refine go hP hrun hC3 sl_R 11 _ (by rfl) (ex_cmp_reg 9#5 0#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC3 sl_R 12 _ (by rfl) (ex_ccmp 8#5 1#5 (by decide) (by decide) .HI) ?_
  rw [A4]
  refine go hP hrun hC3 sl_R 13 _ (by rfl) (ex_bcond .HI _) ?_
  rw [hi_ccmp]
  simp only [upd_apply, BitVec.reduceEq, if_false, if_true]
  rw [if_neg (by simp), A4]
  -- 14, 15: mov x21, x2; mov x20, x1
  refine go hP hrun hC3 sl_R 14 _ (by rfl) (ex_mov 21#5 2#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC3 sl_R 15 _ (by rfl) (ex_mov 20#5 1#5 (by decide) (by decide)) ?_
  rw [A4]
  -- 16: bl OPENSSL_free (NULL)
  refine go_call hP hrun hC3 sl_R 16 9756 0x271c "OPENSSL_free" (by decide +kernel)
    (by decide +kernel) (by unfold bsslAeadText; decide +kernel) ?_
  refine gen_regs (fun RR hRR => ?_)
  have q0 : RR 0#5 = 0#64 := by subst hRR; simp
  have q19 : RR 19#5 = BitVec.ofNat 64 bs.length := by
    subst hRR; simp only [upd_apply, BitVec.reduceEq, if_false, if_true, shift64]
    rw [ofNat24, hlen, e2]
  have q20 : RR 20#5 = src := by subst hRR; simp [← hsrc, e1]
  have q21 : RR 21#5 = s0.readReg64 .x2 := by subst hRR; simp [e2]
  have q22 : RR 22#5 = th := by subst hRR; simp [t0]
  have qk : ∀ k : BitVec 5, 23 ≤ k.toNat → k.toNat < 29 → RR k = s0.regs.regs k := by
    intro k a b; subst hRR
    simp only [upd_apply, ne_lit k 30 (by omega), ne_lit k 20 (by omega), ne_lit k 21 (by omega),
      ne_lit k 9 (by omega), ne_lit k 19 (by omega), ne_lit k 8 (by omega), ne_lit k 29 (by omega),
      ne_lit k 10 (by omega), ne_lit k 0 (by omega), ne_lit k 22 (by omega), if_false]
  unfold libState at n3
  have hfr := sat_split (a := s0.sp - 4336#64) 160 4128 (by omega)
    (Satisfies.of_eq n3 (by ac_rfl) : M3 ⊨ memRegion (s0.sp - 4336#64) (160 + 4128) ∗
      (((S + 32#64) ↦₆₄ s0.regs.regs 20#5) ∗ ((S + 32#64 + 8#64) ↦₆₄ s0.regs.regs 19#5) ∗
      ((S + 16#64) ↦₆₄ s0.regs.regs 22#5) ∗ ((S + 16#64 + 8#64) ↦₆₄ s0.regs.regs 21#5) ∗
      (S ↦₆₄ s0.regs.regs 29#5) ∗ ((S + 8#64) ↦₆₄ s0.regs.regs 30#5) ∗
      (th ↦₆₄ 0#64) ∗ ((th + 8#64) ↦₆₄ 0#64) ∗ bytesIn ro src bs ∗
      (repC env q ∗ env.A.pool ∗ Libc.errnoAny env.ea) ∗ Lent env.pl ∗ R))
  have e4128 : s0.sp - 4336#64 + BitVec.ofNat 64 160 = S - 4128#64 := by rw [← hSg]; bv_omega
  rw [e4128] at hfr
  refine call_free hE 0#64 0 _ hrun halS hC3 q0
    (Satisfies.of_eq hfr (by simp only [↓reduceIte, emp_sepConj, Sv3]; ac_rfl) : M3 ⊨ env.A.pool ∗
      (if (0#64 : BitVec 64) = 0#64 then SepProp.emp else
        opensslBlock env.A 0#64 0 ∗ memRegion 0#64 0) ∗ memRegion (S - 4128#64) 4128 ∗ Lent env.pl ∗
      (memRegion (s0.sp - 4336#64) 160 ∗ Sv3 S s0.regs.regs ∗
      (th ↦₆₄ 0#64) ∗ ((th + 8#64) ↦₆₄ 0#64) ∗ bytesIn ro src bs ∗
      (repC env q ∗ Libc.errnoAny env.ea) ∗ R)) ?_
  intro sf hret hmf
  refine Reach.congr (mkS_of_ret hret (pc := A env.pl 9760) (by subst hRR; simp)) ?_
  have hS48 : S + 48#64 = s0.sp := by rw [← hSg]; bv_omega
  have hmS := sat_merge (a := s0.sp - 4336#64) (b := S - 4128#64) (n := 160) (k := 4128)
    e4128.symm (by omega) (by omega) (Satisfies.of_eq hmf (by ac_rfl) : sf.mem ⊨
      memRegion (s0.sp - 4336#64) 160 ∗ memRegion (S - 4128#64) 4128 ∗ (Sv3 S s0.regs.regs ∗
      (th ↦₆₄ 0#64) ∗ ((th + 8#64) ↦₆₄ 0#64) ∗ bytesIn ro src bs ∗
      (repC env q ∗ env.A.pool ∗ Libc.errnoAny env.ea) ∗ Lent env.pl ∗ R))
  rw [show s0.sp - 4336#64 = S - 4288#64 by rw [← hSg]; bv_omega] at hmS
  refine arr_mid hE hret.running hret.code hS48 halS (by rw [hret.kept 19#5 (by decide) (by decide), q19])
    (by rw [hret.kept 20#5 (by decide) (by decide), q20, ← hsrc])
    (by rw [hret.kept 21#5 (by decide) (by decide), q21])
    (by rw [hret.kept 22#5 (by decide) (by decide), q22, ← hth])
    (fun k a b => by rw [hret.kept k (by omega) (by omega)]; exact qk k a b)
    (fun k a b => hret.vkept k a b) hlen hn0 hn8 ?_
  rw [hth, hsrc]
  unfold libState
  exact Satisfies.of_eq hmS (by ac_rfl)

end ChachaPolyPubfam.Open.PartG
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartG
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw ChachaPolyPubfam.Open.PartE
variable {cpu : V2.Cpu} {ex : String → Option (State → State)}
/-! # Part G: `OPENSSL_free(NULL)`

`OPENSSL_free` (text `0x271c`) returns at once on `NULL` (`cbz x0`), touching only its 32-byte
frame. Stepping that path gives a contract without the allocator's pool, so that a caller keeps
the library state it owns as it was (`MaybeInplaceArray::CopyFrom`'s inline path frees its `NULL`
heap pointer). -/
/-- The saved registers of the 32-byte frame at `S` (`x29, x30, x19`, one free word). -/
def Sv2 (S : BitVec 64) (r : BitVec 5 → BitVec 64) (b : BitVec 64) : SepProp :=
  (S ↦₆₄ r 29#5) ∗ ((S + 8#64) ↦₆₄ r 30#5) ∗ ((S + 16#64) ↦₆₄ r 19#5) ∗ ((S + 16#64 + 8#64) ↦₆₄ b)

theorem sv2_region {m : Memory} {S : BitVec 64} {r : BitVec 5 → BitVec 64} {b : BitVec 64}
    {F : SepProp} (hm : m ⊨ Sv2 S r b ∗ F) : m ⊨ memRegion S 32 ∗ F := by
  unfold Sv2 at hm
  have a1 := sat_cells2_region (Satisfies.of_eq hm (by ac_rfl) : m ⊨ (S ↦₆₄ r 29#5) ∗
    ((S + 8#64) ↦₆₄ r 30#5) ∗ (((S + 16#64) ↦₆₄ r 19#5) ∗ ((S + 16#64 + 8#64) ↦₆₄ b) ∗ F))
  have a2 := sat_cells2_region (Satisfies.of_eq a1 (by ac_rfl) : m ⊨ ((S + 16#64) ↦₆₄ r 19#5) ∗
    ((S + 16#64 + 8#64) ↦₆₄ b) ∗ (memRegion S 16 ∗ F))
  exact sat_merge (a := S) (b := S + 16#64) (n := 16) (k := 16) rfl (by omega) (by omega)
    (Satisfies.of_eq a2 (by ac_rfl) : m ⊨ memRegion S 16 ∗ memRegion (S + 16#64) 16 ∗ F)

theorem region32 {m : Memory} {S : BitVec 64} {F : SepProp} (hm : m ⊨ memRegion S 32 ∗ F) :
    ∃ a0 a1 b0 b1 : BitVec 64, m ⊨ ((S ↦₆₄ a0) ∗ ((S + 8#64) ↦₆₄ a1)) ∗
      (((S + 16#64) ↦₆₄ b0) ∗ ((S + 16#64 + 8#64) ↦₆₄ b1)) ∗ F := by
  have h1 := sat_split (a := S) 16 16 (by omega) hm
  rw [show S + BitVec.ofNat 64 16 = S + 16#64 from rfl] at h1
  obtain ⟨a0, a1, g1⟩ := sat_cells2 h1
  obtain ⟨b0, b1, g2⟩ := sat_cells2 (Satisfies.of_eq g1 (by ac_rfl) : m ⊨ memRegion (S + 16#64) 16 ∗
    ((S ↦₆₄ a0) ∗ ((S + 8#64) ↦₆₄ a1) ∗ F))
  exact ⟨a0, a1, b0, b1, Satisfies.of_eq g2 (by ac_rfl)⟩

def wF : List (BitVec 32) :=
  [0xa9be7bfd#32, 0xf9000bf3#32, 0x910003fd#32, 0xb40000a0#32, 0x90000008#32, 0xf9400108#32,
   0xb40000a8#32, 0x94000000#32, 0xf9400bf3#32, 0xa8c27bfd#32, 0xd65f03c0#32]

theorem sl_F : Slice 0x271c wF := by unfold Slice wF; decide +kernel

/-- A call of `OPENSSL_free(NULL)` (at `0x271c`): only the 32-byte frame is used. -/
theorem call_free0 {env : LibEnv} (hE : EnvOk cpu env ex)
    {sb : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (F : SepProp)
    (hrun : sb.status = .Running) (hal : sp &&& 0b1111#64 = 0#64)
    (hC : (P env.pl ex).CodeLoaded m) (h0 : r 0#5 = 0#64)
    (hm : m ⊨ memRegion (sp - 32#64) 32 ∗ F)
    (hcont : ∀ sf : State, Ret (P env.pl ex) r sp v sf →
      (sf.mem ⊨ memRegion (sp - 32#64) 32 ∗ F) → Reach cpu (P env.pl ex) sf Q) :
    Reach cpu (P env.pl ex) (mkS sb (A env.pl 0x271c) r sp ps m v) Q := by
  have hP := placeable hE
  obtain ⟨a0, a1, b0, b1, hm2⟩ := region32 hm
  have halS : (sp - 32#64) &&& 0b1111#64 = 0#64 := align_sub sp 32 (by decide) (by decide) hal
  have eS : sp + 0xffffffffffffffe0#64 = sp - 32#64 := by bv_omega
  have hS32 : sp - 32#64 + 32#64 = sp := by bv_omega
  generalize hSg : sp - 32#64 = S at hm2 halS eS hS32
  -- 0: stp x29, x30, [sp, #-32]!
  obtain ⟨w1, w2, n1⟩ := stp_sat (x := r 29#5) (y := r 30#5)
    (Satisfies.of_eq hm2 (by ac_rfl) : m ⊨ (S ↦₆₄ a0) ∗ ((S + 8#64) ↦₆₄ a1) ∗
      (((S + 16#64) ↦₆₄ b0) ∗ ((S + 16#64 + 8#64) ↦₆₄ b1) ∗ F))
  refine goC hP hrun hC sl_F 0 _ (by rfl)
    (ex_stp64_pre_sp 29#5 30#5 (by decide) (by decide) 0xffffffffffffffe0#64 hal
      (by rw [eS]; exact w1) (by rw [eS]; exact w2)) (fun hC1 => ?_)
  rw [A4, eS]
  rw [eS] at hC1
  generalize (m.write64 S (r 29#5)).write64 (S + 8#64) (r 30#5) = M1 at n1 hC1 ⊢
  -- 1: str x19, [sp, #16]
  have c16 : M1 ⊨ ((S + 16#64) ↦₆₄ b0) ∗ ((S ↦₆₄ r 29#5) ∗ ((S + 8#64) ↦₆₄ r 30#5) ∗
      ((S + 16#64 + 8#64) ↦₆₄ b1) ∗ F) := Satisfies.of_eq n1 (by ac_rfl)
  have n2 := sat64_write c16 (r 19#5)
  refine goC hP hrun hC1 sl_F 1 _ (by rfl)
    (ex_str64_sp 19#5 (by decide) 16#64 halS (sat64_read c16).2.2) (fun hC2 => ?_)
  rw [A4]
  generalize M1.write64 (S + 16#64) (r 19#5) = M2 at n2 hC2 ⊢
  -- 2: mov x29, sp; 3: cbz x0
  refine go hP hrun hC2 sl_F 2 _ (by rfl) (ex_add_gpr_sp 29#5 (by decide) 0#12) ?_
  rw [A4]
  refine go hP hrun hC2 sl_F 3 _ (by rfl) (ex_cbz 0#5 (by decide) 0x14#64) ?_
  rw [if_pos (by simp only [upd_apply, BitVec.reduceEq, if_false]; exact h0),
    Abr env.pl 10024 10044 _ (by decide)]
  have hmm : M2 ⊨ Sv2 S r b1 ∗ F := by unfold Sv2; exact Satisfies.of_eq n2 (by ac_rfl)
  unfold Sv2 at hmm
  have c19 := sat64_read (Satisfies.of_eq hmm (by ac_rfl) : M2 ⊨ ((S + 16#64) ↦₆₄ r 19#5) ∗
    ((S ↦₆₄ r 29#5) ∗ ((S + 8#64) ↦₆₄ r 30#5) ∗ ((S + 16#64 + 8#64) ↦₆₄ b1) ∗ F))
  obtain ⟨x29, c29, x30, c30⟩ := pop2 (Satisfies.of_eq hmm (by ac_rfl) : M2 ⊨ (S ↦₆₄ r 29#5) ∗
    ((S + 8#64) ↦₆₄ r 30#5) ∗ (((S + 16#64) ↦₆₄ r 19#5) ∗ ((S + 16#64 + 8#64) ↦₆₄ b1) ∗ F))
  refine go hP hrun hC2 sl_F 8 _ (by rfl) (ex_ldr64_sp 19#5 (by decide) 16#64 halS c19.2.1) ?_
  rw [A4, c19.1]
  refine go hP hrun hC2 sl_F 9 _ (by rfl)
    (ex_ldp64_post_sp 29#5 30#5 (by decide) (by decide) 0x20#64 halS c29 c30) ?_
  rw [A4, x29, x30]
  refine go hP hrun hC2 sl_F 10 _ (by rfl) ex_ret ?_
  have hr : upd (upd (upd (upd r 29#5 (S + (0#12 : BitVec 12).zeroExtend 64)) 19#5 (r 19#5)) 29#5
      (r 29#5)) 30#5 (r 30#5) = r := by
    funext k
    simp only [upd_apply]
    split_ifs with h1 h2 h3 <;> subst_vars <;> try rfl
  rw [upd_same, hr, show S + 0x20#64 = sp by rw [← hS32]]
  refine hcont _ ⟨hrun, rfl, rfl, fun k _ _ => rfl, fun k _ _ => rfl, hC2⟩ ?_
  have := sv2_region (Satisfies.of_eq hmm (by unfold Sv2; ac_rfl) : M2 ⊨ Sv2 S r b1 ∗ F)
  rw [hSg]; exact this

end ChachaPolyPubfam.Open.PartG
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartG
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw ChachaPolyPubfam.Open.PartE
/-! # Part G: `bssl::MaybeInplaceArray<CRYPTO_IOVEC, 16>::CopyFrom` (text `0x2368`)

On an empty array (`this`: data and size words zero, the 16 inline records, the inline size byte
at `this + 0x190` zero): up to 16 records are copied inline (after an overlap check that aborts,
excluded by the precondition), more go through `Array::CopyFrom` (`arr_ok`). -/
/-- Contract of `MaybeInplaceArray<CRYPTO_IOVEC, 16>::CopyFrom(this = x0, span = (x1, x2))` on an
empty array, ghost `(ro, bs, q)`: the `n = x2` records `bs` at `x1`, the inline storage not
starting strictly inside them. -/
def copySpec (_cpu : V2.Cpu) (env : LibEnv) : Spec (Bool × List (BitVec 8) × ErrQ) :=
  Spec.allowOomWhen
  { pre := fun (ro, bs, q) s0 =>
      ⌜bs.length = 24 * (s0.readReg64 .x2).toNat ∧ bs.length + 8 < 2 ^ 64 ∧
        ¬ ((s0.readReg64 .x0 + 16#64).toNat < (s0.readReg64 .x1 + BitVec.ofNat 64 bs.length).toNat ∧
          (s0.readReg64 .x1).toNat < (s0.readReg64 .x0 + 16#64).toNat)⌝ ∗
      (s0.readReg64 .x0 ↦₆₄ 0#64) ∗ ((s0.readReg64 .x0 + 8#64) ↦₆₄ 0#64) ∗
      memRegion (s0.readReg64 .x0 + 16#64) 384 ∗ ((s0.readReg64 .x0 + 0x190#64) ↦ₛ [0#8]) ∗
      bytesIn ro (s0.readReg64 .x1) bs ∗
      (if (s0.readReg64 .x2).toNat ≤ 16 then emp else libState repC env q) ∗ frame s0 4368
    post := fun (ro, bs, q) s0 sf =>
      bytesIn ro (s0.readReg64 .x1) bs ∗ frame s0 4368 ∗
      if (s0.readReg64 .x2).toNat ≤ 16 then
        ⌜sf.readReg64 .x0 = 1#64⌝ ∗ (s0.readReg64 .x0 ↦₆₄ 0#64) ∗
          ((s0.readReg64 .x0 + 8#64) ↦₆₄ 0#64) ∗ ((s0.readReg64 .x0 + 16#64) ↦ₛ bs) ∗
          memRegion (s0.readReg64 .x0 + 16#64 + BitVec.ofNat 64 bs.length) (384 - bs.length) ∗
          ((s0.readReg64 .x0 + 0x190#64) ↦ₛ [(s0.readReg64 .x2).truncate 8])
      else
        memRegion (s0.readReg64 .x0 + 16#64) 384 ∗ ((s0.readReg64 .x0 + 0x190#64) ↦ₛ [0#8]) ∗
        ∃∗ p : BitVec 64, (s0.readReg64 .x0 ↦₆₄ p) ∗
          if p = 0#64 then
            ⌜sf.readReg64 .x0 = 0#64 ∧ env.reliable = false⌝ ∗
              ((s0.readReg64 .x0 + 8#64) ↦₆₄ 0#64) ∗ libPushed repC env q eMallocFailure
          else
            ⌜sf.readReg64 .x0 = 1#64 ∧ UserSpace.Range p bs.length⌝ ∗
              ((s0.readReg64 .x0 + 8#64) ↦₆₄ s0.readReg64 .x2) ∗
              opensslBlock env.A p bs.length ∗ (p ↦ₛ bs) ∗ libState repC env q }
  (fun _ s0 _ => 16 < (s0.readReg64 .x2).toNat)

end ChachaPolyPubfam.Open.PartG
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartG
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw ChachaPolyPubfam.Open.PartE
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
theorem byte_rw {m : Memory} {a : BitVec 64} {b : BitVec 8} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ [b]) ∗ F) (w : BitVec 8) :
    m.canWrite a 1 = true ∧ m.read8 a = b ∧ m.canRead a 1 = true ∧
      (m.write8 a w ⊨ (a ↦ₛ [w]) ∗ F) := by
  have h0 := sat_bytes_read hs 0 (by simp)
  have e : a + BitVec.ofNat 64 0 = a := by simp
  rw [e] at h0
  refine ⟨canWrite_of fun i hi => ?_, by simpa using h0.1, canRead_of fun i hi => ?_, ?_⟩
  · have : i = 0 := by omega
    subst this; rw [e]; exact h0.2.1
  · have : i = 0 := by omega
    subst this; rw [e, h0.2.1]; exact ⟨rfl, h0.2.2⟩
  · have := sat_bytes_write hs 0 (by simp) w
    rw [e] at this; exact this

/-- The epilogue of `MaybeInplaceArray::CopyFrom`, indices 37–39. -/
theorem copy_epi (hP : bsslAeadLib.Placeable pl) {s1 : State} (hrun : s1.status = .Running)
    {m : Memory} (hC : (P pl ex).CodeLoaded m) {r r0 : BitVec 5 → BitVec 64} {S b : BitVec 64}
    {ps : PState} {v : BitVec 5 → BitVec 128} {F : SepProp} {Q : State → Prop}
    (hal : S &&& 0b1111#64 = 0#64) (hm : m ⊨ Sv2 S r0 b ∗ F)
    (hQ : ∀ r' : BitVec 5 → BitVec 64,
      (∀ k : BitVec 5, k ≠ 19#5 → k ≠ 29#5 → k ≠ 30#5 → r' k = r k) →
      r' 19#5 = r0 19#5 → r' 29#5 = r0 29#5 → r' 30#5 = r0 30#5 →
      Q (mkS s1 (r0 30#5) r' (S + 32#64) ps m v)) :
    Reach cpu (P pl ex) (St pl s1 9212 r S ps m v) Q := by
  unfold Sv2 at hm
  have c19 := sat64_read (Satisfies.of_eq hm (by ac_rfl) : m ⊨ ((S + 16#64) ↦₆₄ r0 19#5) ∗
    ((S ↦₆₄ r0 29#5) ∗ ((S + 8#64) ↦₆₄ r0 30#5) ∗ ((S + 16#64 + 8#64) ↦₆₄ b) ∗ F))
  obtain ⟨x29, c29, x30, c30⟩ := pop2 (Satisfies.of_eq hm (by ac_rfl) : m ⊨ (S ↦₆₄ r0 29#5) ∗
    ((S + 8#64) ↦₆₄ r0 30#5) ∗ (((S + 16#64) ↦₆₄ r0 19#5) ∗ ((S + 16#64 + 8#64) ↦₆₄ b) ∗ F))
  refine go hP hrun hC sl_C 37 _ (by rfl) (ex_ldr64_sp 19#5 (by decide) 16#64 hal c19.2.1) ?_
  rw [A4, c19.1]
  refine go hP hrun hC sl_C 38 _ (by rfl)
    (ex_ldp64_post_sp 29#5 30#5 (by decide) (by decide) 0x20#64 hal c29 c30) ?_
  rw [A4, x29, x30]
  refine go hP hrun hC sl_C 39 _ (by rfl) ex_ret ?_
  rw [upd_same]
  refine Reach.done (hQ _ ?_ (by simp) (by simp) (by simp))
  intro k a b c
  simp [a, b, c]

theorem copy_frame {m : Memory} {S sp : BitVec 64} {F : SepProp} (hS : S + 32#64 = sp)
    (hm : m ⊨ memRegion (S - 4336#64) 4336 ∗ memRegion S 32 ∗ F) :
    m ⊨ memRegion (sp - 4368#64) 4368 ∗ F := by
  have h := sat_merge (a := S - 4336#64) (b := S) (n := 4336) (k := 32) (by bv_omega) (by omega)
    (by omega) hm
  rw [show sp - 4368#64 = S - 4336#64 by rw [← hS]; bv_omega]
  exact h

/-- Indices 24–29 of the inline path: clear the array words, set the size byte, free the (NULL)
data, return 1. -/
theorem copy_tail {env : LibEnv} (hE : EnvOk cpu env ex) {s0 s1 : State}
    (hrun : s1.status = .Running) {m : Memory} (hC : (P env.pl ex).CodeLoaded m)
    {ro : Bool} {bs : List (BitVec 8)} {q : ErrQ} {R : SepProp}
    {r : BitVec 5 → BitVec 64} {S b1 : BitVec 64} {ps : PState} {v : BitVec 5 → BitVec 128}
    (hS : S + 32#64 = s0.sp) (halS : S &&& 0b1111#64 = 0#64)
    (h2 : r 2#5 = s0.readReg64 .x2) (h19 : r 19#5 = s0.readReg64 .x0)
    (hk : ∀ k : BitVec 5, 20 ≤ k.toNat → k.toNat < 29 → r k = s0.regs.regs k)
    (hv : VK v s0.vregs.regs) (hn16 : (s0.readReg64 .x2).toNat ≤ 16) (hlen : bs.length ≤ 384)
    (hm : m ⊨ Sv2 S s0.regs.regs b1 ∗ ((s0.readReg64 .x0 ↦₆₄ 0#64) ∗
      ((s0.readReg64 .x0 + 8#64) ↦₆₄ 0#64)) ∗ ((s0.readReg64 .x0 + 16#64) ↦ₛ bs) ∗
      memRegion (s0.readReg64 .x0 + 16#64 + BitVec.ofNat 64 bs.length) (384 - bs.length) ∗
      ((s0.readReg64 .x0 + 0x190#64) ↦ₛ [0#8]) ∗ bytesIn ro (s0.readReg64 .x1) bs ∗
      memRegion (S - 4336#64) 4336 ∗ Lent env.pl ∗ R) :
    Reach cpu (P env.pl ex) (St env.pl s1 9160 r S ps m v)
      (Outcome env.pl (copySpec cpu env) (ro, bs, q) R s0) := by
  have hP := placeable hE
  generalize e0 : s0.readReg64 .x0 = th at hm h19
  generalize e1 : s0.readReg64 .x1 = src at hm
  generalize e2 : s0.readReg64 .x2 = nb at hn16 h2
  -- 24: ldr x0, [x19]
  have c0 := sat64_read (Satisfies.of_eq hm (by ac_rfl) : m ⊨ (th ↦₆₄ 0#64) ∗
    (Sv2 S s0.regs.regs b1 ∗ ((th + 8#64) ↦₆₄ 0#64) ∗ ((th + 16#64) ↦ₛ bs) ∗
      memRegion (th + 16#64 + BitVec.ofNat 64 bs.length) (384 - bs.length) ∗
      ((th + 0x190#64) ↦ₛ [0#8]) ∗ bytesIn ro src bs ∗
      memRegion (S - 4336#64) 4336 ∗ Lent env.pl ∗ R))
  refine go hP hrun hC sl_C 24 _ (by rfl) (ex_ldr64_gpr 0#5 19#5 (by decide) (by decide) 0#64
    (by rw [h19, BitVec.add_zero]; exact c0.2.1)) ?_
  rw [A4, h19, BitVec.add_zero, c0.1]
  -- 25: strb w2, [x19, #0x190]
  have b1' := byte_rw (Satisfies.of_eq hm (by ac_rfl) : m ⊨ ((th + 0x190#64) ↦ₛ [0#8]) ∗
    (Sv2 S s0.regs.regs b1 ∗ (th ↦₆₄ 0#64) ∗ ((th + 8#64) ↦₆₄ 0#64) ∗ ((th + 16#64) ↦ₛ bs) ∗
      memRegion (th + 16#64 + BitVec.ofNat 64 bs.length) (384 - bs.length) ∗
      bytesIn ro src bs ∗ memRegion (S - 4336#64) 4336 ∗ Lent env.pl ∗ R))
    (nb.truncate 8)
  refine goC hP hrun hC sl_C 25 _ (by rfl) (ex_strb_off 2#5 19#5 (by decide) (by decide) 0x190#64
    (by simp only [upd_apply, BitVec.reduceEq, if_false, h19]; exact b1'.1)) (fun hC1 => ?_)
  rw [A4]
  simp only [upd_apply, BitVec.reduceEq, if_false, h19, h2] at hC1 ⊢
  have n1 := b1'.2.2.2
  generalize m.write8 (th + 0x190#64) (nb.truncate 8) = M1 at n1 hC1 ⊢
  -- 26: bl OPENSSL_free (NULL)
  refine go_call hP hrun hC1 sl_C 26 9168 0x271c "OPENSSL_free" (by decide +kernel)
    (by decide +kernel) (by unfold bsslAeadText; decide +kernel) ?_
  have hfr := sat_split (a := S - 4336#64) 4304 32 (by omega)
    (Satisfies.of_eq n1 (by ac_rfl) : M1 ⊨ memRegion (S - 4336#64) (4304 + 32) ∗
      (((th + 0x190#64) ↦ₛ [nb.truncate 8]) ∗ Sv2 S s0.regs.regs b1 ∗ (th ↦₆₄ 0#64) ∗
      ((th + 8#64) ↦₆₄ 0#64) ∗ ((th + 16#64) ↦ₛ bs) ∗
      memRegion (th + 16#64 + BitVec.ofNat 64 bs.length) (384 - bs.length) ∗
      bytesIn ro src bs ∗ Lent env.pl ∗ R))
  have e4128 : S - 4336#64 + BitVec.ofNat 64 4304 = S - 32#64 := by bv_omega
  rw [e4128] at hfr
  refine call_free0 hE _ hrun halS hC1 (by simp)
    (Satisfies.of_eq hfr (by ac_rfl) : M1 ⊨ memRegion (S - 32#64) 32 ∗ (Lent env.pl ∗
      memRegion (S - 4336#64) 4304 ∗ ((th + 0x190#64) ↦ₛ [nb.truncate 8]) ∗ Sv2 S s0.regs.regs b1 ∗
      (th ↦₆₄ 0#64) ∗ ((th + 8#64) ↦₆₄ 0#64) ∗ ((th + 16#64) ↦ₛ bs) ∗
      memRegion (th + 16#64 + BitVec.ofNat 64 bs.length) (384 - bs.length) ∗
      bytesIn ro src bs ∗ R)) ?_
  intro sf hret hmf
  refine Reach.congr (mkS_of_ret hret (pc := A env.pl 9172) (by simp)) ?_
  have k19 : sf.regs.regs 19#5 = th := by
    rw [hret.kept 19#5 (by decide) (by decide)]; simp [h19]
  -- 27: stp xzr, xzr, [x19]
  obtain ⟨w1, w2, n2⟩ := stp_sat (x := 0#64) (y := 0#64)
    (Satisfies.of_eq hmf (by ac_rfl) : sf.mem ⊨ (th ↦₆₄ 0#64) ∗ ((th + 8#64) ↦₆₄ 0#64) ∗
      (memRegion (S - 32#64) 32 ∗ Lent env.pl ∗
      memRegion (S - 4336#64) 4304 ∗ ((th + 0x190#64) ↦ₛ [nb.truncate 8]) ∗ Sv2 S s0.regs.regs b1 ∗
      ((th + 16#64) ↦ₛ bs) ∗
      memRegion (th + 16#64 + BitVec.ofNat 64 bs.length) (384 - bs.length) ∗
      bytesIn ro src bs ∗ R))
  refine goC hP hret.running hret.code sl_C 27 _ (by rfl)
    (ex_stp_xzr_gpr 19#5 (by decide) 0#64 (by rw [k19, BitVec.add_zero]; exact w1)
      (by rw [k19, BitVec.add_zero]; exact w2)) (fun hC2 => ?_)
  rw [A4]
  rw [k19, BitVec.add_zero] at hC2 ⊢
  generalize (sf.mem.write64 th 0#64).write64 (th + 8#64) 0#64 = M2 at n2 hC2 ⊢
  -- 28: mov w0, #1; 29: b
  refine go hP hret.running hC2 sl_C 28 _ (by rfl) (ex_movz32 0#5 (by decide) 0x0001#16) ?_
  rw [A4]
  refine go hP hret.running hC2 sl_C 29 _ (by rfl) (ex_b _) ?_
  rw [Abr env.pl 9180 9212 _ (by decide)]
  refine copy_epi hP hret.running hC2 halS (r0 := s0.regs.regs) (b := b1)
    (Satisfies.of_eq n2 (by ac_rfl) : M2 ⊨ Sv2 S s0.regs.regs b1 ∗ ((th ↦₆₄ 0#64) ∗
      ((th + 8#64) ↦₆₄ 0#64) ∗ memRegion (S - 32#64) 32 ∗ Lent env.pl ∗
      memRegion (S - 4336#64) 4304 ∗ ((th + 0x190#64) ↦ₛ [nb.truncate 8]) ∗
      ((th + 16#64) ↦ₛ bs) ∗
      memRegion (th + 16#64 + BitVec.ofNat 64 bs.length) (384 - bs.length) ∗
      bytesIn ro src bs ∗ R)) ?_
  intro r' qo q19 q29 q30
  refine outcome_of_done (done_of_mkS hret.running rfl (by rw [hS]) ?_ ?_ ?_)
  · intro k a b
    by_cases c19 : k = 19#5
    · subst c19; exact q19
    by_cases c29 : k = 29#5
    · subst c29; exact q29
    rw [qo k c19 c29 (ne_lit k 30 (by omega))]
    simp only [upd_apply, ne_lit k 0 (by omega), if_false]
    rw [hret.kept k a b]
    simp only [upd_apply, ne_lit k 30 (by omega), ne_lit k 0 (by omega), if_false]
    refine hk k ?_ ?_
    · rcases Nat.lt_or_ge k.toNat 20 with h | h
      · exfalso; exact c19 (BitVec.eq_of_toNat_eq (show k.toNat = 19 by omega))
      · exact h
    · rcases Nat.lt_or_ge k.toNat 29 with h | h
      · exact h
      · exfalso; exact c29 (BitVec.eq_of_toNat_eq (show k.toNat = 29 by omega))
  · intro k a b
    rw [hret.vkept k a b]; exact hv k a b
  · simp only [copySpec, Spec.allowOomWhen, frame, stackFrame, e0, e1, e2, if_pos hn16]
    have hx : (mkS sf (s0.regs.regs 30#5) r' (S + 32#64) sf.pstate M2 sf.vregs.regs).readReg64 .x0 =
        1#64 := by
      rw [show Reg.x0 = Reg.gpr 0#5 from rfl, mkS_readGpr, if_neg (by decide),
        qo 0#5 (by decide) (by decide) (by decide)]
      simp only [upd_apply, if_true]; decide
    have mm := sv2_region (Satisfies.of_eq n2 (by ac_rfl) : M2 ⊨ Sv2 S s0.regs.regs b1 ∗
      (memRegion (S - 32#64) 32 ∗ memRegion (S - 4336#64) 4304 ∗ (th ↦₆₄ 0#64) ∗
      ((th + 8#64) ↦₆₄ 0#64) ∗ Lent env.pl ∗ ((th + 0x190#64) ↦ₛ [nb.truncate 8]) ∗
      ((th + 16#64) ↦ₛ bs) ∗
      memRegion (th + 16#64 + BitVec.ofNat 64 bs.length) (384 - bs.length) ∗
      bytesIn ro src bs ∗ R))
    have mm1 := sat_merge (a := S - 4336#64) (b := S - 32#64) (n := 4304) (k := 32)
      e4128.symm (by omega) (by omega) (Satisfies.of_eq mm (by ac_rfl) : M2 ⊨
        memRegion (S - 4336#64) 4304 ∗ memRegion (S - 32#64) 32 ∗ (memRegion S 32 ∗
        (th ↦₆₄ 0#64) ∗
        ((th + 8#64) ↦₆₄ 0#64) ∗ Lent env.pl ∗ ((th + 0x190#64) ↦ₛ [nb.truncate 8]) ∗
        ((th + 16#64) ↦ₛ bs) ∗
        memRegion (th + 16#64 + BitVec.ofNat 64 bs.length) (384 - bs.length) ∗
        bytesIn ro src bs ∗ R))
    simp only [Nat.reduceAdd] at mm1
    have mm2 := copy_frame hS (Satisfies.of_eq mm1 (by ac_rfl) : M2 ⊨ memRegion (S - 4336#64) 4336 ∗
      memRegion S 32 ∗ ((th ↦₆₄ 0#64) ∗
        ((th + 8#64) ↦₆₄ 0#64) ∗ Lent env.pl ∗ ((th + 0x190#64) ↦ₛ [nb.truncate 8]) ∗
        ((th + 16#64) ↦ₛ bs) ∗
        memRegion (th + 16#64 + BitVec.ofNat 64 bs.length) (384 - bs.length) ∗
        bytesIn ro src bs ∗ R))
    generalize mkS sf (s0.regs.regs 30#5) r' (S + 32#64) sf.pstate M2 sf.vregs.regs = sF at hx ⊢
    refine Satisfies.of_eq (P := ⌜sF.readReg64 .x0 = 1#64⌝ ∗ (memRegion (s0.sp - 4368#64) 4368 ∗
      (th ↦₆₄ 0#64) ∗
        ((th + 8#64) ↦₆₄ 0#64) ∗ Lent env.pl ∗ ((th + 0x190#64) ↦ₛ [nb.truncate 8]) ∗
        ((th + 16#64) ↦ₛ bs) ∗
        memRegion (th + 16#64 + BitVec.ofNat 64 bs.length) (384 - bs.length) ∗
        bytesIn ro src bs ∗ R)) ?_ (by ac_rfl)
    rw [sat_pure_sep]
    exact ⟨hx, mm2⟩

theorem umaddl0 (a b : BitVec 64) (h : (b.truncate 32).zeroExtend 64 = 0#64) (c : BitVec 64) :
    a + (b.truncate 32).zeroExtend 64 * c = a := by
  rw [h, BitVec.zero_mul, BitVec.add_zero]

/-- Indices 6–23: the inline path up to the copied records. -/
theorem copy_inline {env : LibEnv} (hE : EnvOk cpu env ex) {s0 s1 : State}
    (hrun : s1.status = .Running) {m : Memory} (hC : (P env.pl ex).CodeLoaded m)
    {ro : Bool} {bs : List (BitVec 8)} {q : ErrQ} {R : SepProp}
    {r : BitVec 5 → BitVec 64} {S b1 : BitVec 64} {ps : PState}
    (hS : S + 32#64 = s0.sp) (halS : S &&& 0b1111#64 = 0#64)
    (h1 : r 1#5 = s0.readReg64 .x1) (h2 : r 2#5 = s0.readReg64 .x2)
    (h19 : r 19#5 = s0.readReg64 .x0)
    (hk : ∀ k : BitVec 5, 20 ≤ k.toNat → k.toNat < 29 → r k = s0.regs.regs k)
    (hn16 : (s0.readReg64 .x2).toNat ≤ 16) (hlen : bs.length = 24 * (s0.readReg64 .x2).toNat)
    (hov : ¬ ((s0.readReg64 .x0 + 16#64).toNat < (s0.readReg64 .x1 + BitVec.ofNat 64 bs.length).toNat ∧
          (s0.readReg64 .x1).toNat < (s0.readReg64 .x0 + 16#64).toNat))
    (hm : m ⊨ Sv2 S s0.regs.regs b1 ∗ ((s0.readReg64 .x0 ↦₆₄ 0#64) ∗
      ((s0.readReg64 .x0 + 8#64) ↦₆₄ 0#64)) ∗ memRegion (s0.readReg64 .x0 + 16#64) 384 ∗
      ((s0.readReg64 .x0 + 0x190#64) ↦ₛ [0#8]) ∗ bytesIn ro (s0.readReg64 .x1) bs ∗
      memRegion (S - 4336#64) 4336 ∗ Lent env.pl ∗ R) :
    Reach cpu (P env.pl ex) (St env.pl s1 9088 r S ps m s0.vregs.regs)
      (Outcome env.pl (copySpec cpu env) (ro, bs, q) R s0) := by
  have hP := placeable hE
  have hm' := hm
  generalize e0 : s0.readReg64 .x0 = th at hm h19 hov
  generalize e1 : s0.readReg64 .x1 = src at hm h1 hov
  generalize e2 : s0.readReg64 .x2 = nb at hn16 h2 hlen
  -- 6: add x8, x2, x2, lsl #1
  refine go hP hrun hC sl_C 6 _ (by rfl)
    (ex_add_shift 8#5 2#5 2#5 (by decide) (by decide) (by decide) .LSL 1) ?_
  rw [A4]
  -- 7: ldrb w10, [x19, #0x190]
  have b0 := byte_rw (Satisfies.of_eq hm (by ac_rfl) : m ⊨ ((th + 0x190#64) ↦ₛ [0#8]) ∗
    (Sv2 S s0.regs.regs b1 ∗ (th ↦₆₄ 0#64) ∗ ((th + 8#64) ↦₆₄ 0#64) ∗
      memRegion (th + 16#64) 384 ∗ bytesIn ro src bs ∗
      memRegion (S - 4336#64) 4336 ∗ Lent env.pl ∗ R)) 0#8
  refine go hP hrun hC sl_C 7 _ (by rfl) (ex_ldrb_off 10#5 19#5 (by decide) (by decide) 0x190#64
    (by simp only [upd_apply, BitVec.reduceEq, if_false, h19]; exact b0.2.2.1)) ?_
  rw [A4]
  simp only [upd_apply, BitVec.reduceEq, if_false, h19, b0.2.1]
  -- 8: mov w11, #24; 9: add x9, x19, #16; 10: lsl x8, x8, #3
  refine go hP hrun hC sl_C 8 _ (by rfl) (ex_movz32 11#5 (by decide) 0x0018#16) ?_
  rw [A4]
  refine go hP hrun hC sl_C 9 _ (by rfl) (ex_add_imm 9#5 19#5 (by decide) (by decide) 0x010#12) ?_
  rw [A4]
  refine go hP hrun hC sl_C 10 _ (by rfl)
    (ex_bitfield .UBFM 8#5 8#5 (by decide) (by decide) 61 60) ?_
  rw [A4, lsl3']
  -- 11: umaddl x10, w10, w11, x9
  refine go hP hrun hC sl_C 11 _ (by rfl)
    (ex_umaddl 10#5 10#5 11#5 9#5 (by decide) (by decide) (by decide) (by decide)) ?_
  rw [A4]
  -- 12: add x11, x8, x1; 13: cmp x11, x9; 14: ccmp x10, x1, #0, hi; 15: b.hi
  refine go hP hrun hC sl_C 12 _ (by rfl)
    (ex_add_shift0 11#5 8#5 1#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC sl_C 13 _ (by rfl) (ex_cmp_reg 11#5 9#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC sl_C 14 _ (by rfl) (ex_ccmp 10#5 1#5 (by decide) (by decide) .HI) ?_
  rw [A4]
  refine go hP hrun hC sl_C 15 _ (by rfl) (ex_bcond .HI _) ?_
  rw [hi_ccmp, hi_cmp]
  have z16 : BitVec.zeroExtend 64 (0x010#12) = 16#64 := by decide
  simp only [upd_apply, BitVec.reduceEq, if_false, if_true, shift64, h19, h1, h2, z16]
  have h24 : (nb + nb <<< 1) <<< 3 = BitVec.ofNat 64 bs.length := by rw [ofNat24, hlen]
  rw [h24, umaddl0 _ _ (by decide)]
  rw [if_neg (by
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
    intro a b
    apply hov
    refine ⟨?_, b⟩
    rw [BitVec.add_comm (BitVec.ofNat 64 bs.length)] at a
    exact a), A4]
  -- 16: strb wzr, [x19, #0x190]
  refine goC hP hrun hC sl_C 16 _ (by rfl) (ex_strb_xzr_gpr 19#5 (by decide) 0x190#64
    (by simp only [upd_apply, BitVec.reduceEq, if_false, h19]; exact b0.1)) (fun hC1 => ?_)
  rw [A4]
  simp only [upd_apply, BitVec.reduceEq, if_false, h19] at hC1 ⊢
  have n1 := b0.2.2.2
  generalize m.write8 (th + 0x190#64) 0#8 = M1 at n1 hC1 ⊢
  -- 17: cbz x2
  refine go hP hrun hC1 sl_C 17 _ (by rfl) (ex_cbz 2#5 (by decide) 0x1c#64) ?_
  simp only [upd_apply, BitVec.reduceEq, if_false, h2]
  by_cases hn0 : nb = 0#64
  · -- no records
    rw [if_pos hn0, Abr env.pl 9132 9160 _ (by decide)]
    have hb0 : bs = [] := by
      apply List.eq_nil_of_length_eq_zero; rw [hlen, hn0]; rfl
    subst hb0
    refine copy_tail hE hrun hC1 hS halS (b1 := b1) ?_ ?_ ?_ (VK.refl _) (by rw [e2]; exact hn16)
      (by simp) ?_
    · simp only [upd_apply, BitVec.reduceEq, if_false, h2, e2]
    · simp only [upd_apply, BitVec.reduceEq, if_false, h19, e0]
    · intro k a b
      simp only [upd_apply, ne_lit k 8 (by omega), ne_lit k 9 (by omega), ne_lit k 10 (by omega),
        ne_lit k 11 (by omega), if_false]
      exact hk k a b
    · rw [e0, e1]
      simp only [List.length_nil, pointsToBytes_nil, Nat.sub_zero]
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact Satisfies.of_eq n1 (by simp only [emp_sepConj]; ac_rfl)
  · rw [if_neg hn0, A4]
    have hnpos : 0 < nb.toNat := by
      rcases Nat.eq_zero_or_pos nb.toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) hn0
      · exact h
    have hsp := sat_split (a := th + 16#64) bs.length (384 - bs.length) (by omega)
      (Satisfies.of_eq (show M1 ⊨ memRegion (th + 16#64) (bs.length + (384 - bs.length)) ∗
        (((th + 0x190#64) ↦ₛ [0#8]) ∗ Sv2 S s0.regs.regs b1 ∗ (th ↦₆₄ 0#64) ∗
          ((th + 8#64) ↦₆₄ 0#64) ∗ bytesIn ro src bs ∗
          memRegion (S - 4336#64) 4336 ∗ Lent env.pl ∗ R) by
        rw [show bs.length + (384 - bs.length) = 384 by omega]
        exact Satisfies.of_eq n1 (by ac_rfl)) (by rfl))
    obtain ⟨D, hDl, hD⟩ := sat_region_bytes (by omega) hsp
    refine copy_loop hE hrun sl_C 18 10#5 1#5 8#5 9#5 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by decide)
      (by intro j hj; interval_cases j <;> decide +kernel) nb.toNat hlen (by omega)
      _ s0.vregs.regs (fun r' ps' m' v' hC4 hK hV hm' => ?_)
      (nb.toNat - 1) 0 _ _ M1 s0.vregs.regs D (by omega) hC1
      (by simp only [upd_apply, BitVec.reduceEq, if_false, h1]; simp)
      (by simp only [upd_apply, BitVec.reduceEq, if_false, if_true, h19]; simp)
      (by
        simp only [upd_apply, BitVec.reduceEq, if_false, if_true]
        rw [hlen, show nb.toNat - 1 + 1 = nb.toNat by omega])
      (agree_zero D bs (by omega)) (fun _ _ _ _ _ => rfl) (fun _ _ => rfl)
      (Satisfies.of_eq hD (by ac_rfl) : M1 ⊨ bytesIn ro src bs ∗ ((th + 16#64) ↦ₛ D) ∗
        (memRegion (th + 16#64 + BitVec.ofNat 64 bs.length) (384 - bs.length) ∗
        ((th + 0x190#64) ↦ₛ [0#8]) ∗ Sv2 S s0.regs.regs b1 ∗ (th ↦₆₄ 0#64) ∗
          ((th + 8#64) ↦₆₄ 0#64) ∗
          memRegion (S - 4336#64) 4336 ∗ Lent env.pl ∗ R))
    show Reach cpu (P env.pl ex) (St env.pl s1 9160 r' S ps' m' v') _
    refine copy_tail hE hrun hC4 hS halS (b1 := b1) ?_ ?_ ?_ ?_ (by rw [e2]; exact hn16)
      (by omega) ?_
    · rw [hK 2#5 (by decide) (by decide) (by decide) (by decide)]
      simp only [upd_apply, BitVec.reduceEq, if_false, h2, e2]
    · rw [hK 19#5 (by decide) (by decide) (by decide) (by decide)]
      simp only [upd_apply, BitVec.reduceEq, if_false, h19, e0]
    · intro k a b
      rw [hK k (ne_lit k 10 (by omega)) (ne_lit k 1 (by omega)) (ne_lit k 8 (by omega))
        (ne_lit k 9 (by omega))]
      simp only [upd_apply, ne_lit k 8 (by omega), ne_lit k 9 (by omega), ne_lit k 10 (by omega),
        ne_lit k 11 (by omega), if_false]
      exact hk k a b
    · intro k a b
      rw [hV k (ne_lit k 0 (by omega))]
    · rw [e0, e1]
      exact Satisfies.of_eq hm' (by ac_rfl)

theorem oom_outcome_when {α : Type} {pl : Placement} {spec : Spec α} {φ : α → State → State → Prop}
    {x : α} {R : SepProp} {s0 sf : State}
    (hs : sf.status = .OutOfMemory) (hR : sf.mem ⊨ R) (hφ : φ x s0 sf) :
    Outcome pl (Spec.allowOomWhen spec φ) x R s0 sf := by
  refine Or.inr (Or.inr (Or.inr ⟨hs, ?_⟩))
  show sf.mem ⊨ ⌜φ x s0 sf⌝ ∗ R
  rw [sat_pure_sep]; exact ⟨hφ, hR⟩

/-- Indices 30–36: more than 16 records, through `Array::CopyFrom`. -/
theorem copy_heap {env : LibEnv} (hE : EnvOk cpu env ex) {s0 s1 : State}
    (hrun : s1.status = .Running) {m : Memory} (hC : (P env.pl ex).CodeLoaded m)
    {ro : Bool} {bs : List (BitVec 8)} {q : ErrQ} {R : SepProp}
    {r : BitVec 5 → BitVec 64} {S b1 : BitVec 64} {ps : PState}
    (hS : S + 32#64 = s0.sp) (halS : S &&& 0b1111#64 = 0#64)
    (h1 : r 1#5 = s0.readReg64 .x1) (h2 : r 2#5 = s0.readReg64 .x2)
    (h19 : r 19#5 = s0.readReg64 .x0)
    (hk : ∀ k : BitVec 5, 20 ≤ k.toNat → k.toNat < 29 → r k = s0.regs.regs k)
    (hn16 : 16 < (s0.readReg64 .x2).toNat) (hlen : bs.length = 24 * (s0.readReg64 .x2).toNat)
    (hn8 : bs.length + 8 < 2 ^ 64)
    (hm : m ⊨ Sv2 S s0.regs.regs b1 ∗ ((s0.readReg64 .x0 ↦₆₄ 0#64) ∗
      ((s0.readReg64 .x0 + 8#64) ↦₆₄ 0#64)) ∗ memRegion (s0.readReg64 .x0 + 16#64) 384 ∗
      ((s0.readReg64 .x0 + 0x190#64) ↦ₛ [0#8]) ∗ bytesIn ro (s0.readReg64 .x1) bs ∗
      libState repC env q ∗ memRegion (S - 4336#64) 4336 ∗ Lent env.pl ∗ R) :
    Reach cpu (P env.pl ex) (St env.pl s1 9184 r S ps m s0.vregs.regs)
      (Outcome env.pl (copySpec cpu env) (ro, bs, q) R s0) := by
  have hP := placeable hE
  generalize e0 : s0.readReg64 .x0 = th at hm h19
  generalize e1 : s0.readReg64 .x1 = src at hm h1
  generalize e2 : s0.readReg64 .x2 = nb at hn16 h2 hlen
  -- 30: mov x0, x19
  refine go hP hrun hC sl_C 30 _ (by rfl) (ex_mov 0#5 19#5 (by decide) (by decide)) ?_
  rw [A4]
  -- 31: bl Array::CopyFrom
  refine go_call hP hrun hC sl_C 31 9188 0x25dc arrSym (by decide +kernel) (by decide +kernel)
    look_arr ?_
  refine call_codeOkAll_gen (ro, bs, q) arr_ok hE rfl
    (Sv2 S s0.regs.regs b1 ∗ memRegion (th + 16#64) 384 ∗ ((th + 0x190#64) ↦ₛ [0#8]) ∗ R)
    hrun halS hC ?_ ?_ ?_
  · simp only [arrSpec, Spec.allowOom, frame, stackFrame, mkS_readGpr, mkS_sp, Reg.x0, Reg.x1,
      Reg.x2, upd_apply, BitVec.reduceEq, if_false, if_true, h19, h1, h2]
    rw [show S - BitVec.ofNat 64 4336 = S - 4336#64 from rfl, sepConj_assoc, sepConj_assoc,
      sat_pure_sep]
    exact ⟨⟨hlen, by omega, hn8⟩, Satisfies.of_eq hm (by ac_rfl)⟩
  · intro sf hret hpost
    simp only [arrSpec, Spec.allowOom, frame, stackFrame, mkS_readGpr, mkS_sp, Reg.x0, Reg.x1,
      Reg.x2, upd_apply, BitVec.reduceEq, if_false, if_true, h19, h1, h2] at hpost
    rw [show S - BitVec.ofNat 64 4336 = S - 4336#64 from rfl] at hpost
    have hp2 := Satisfies.of_eq hpost (by ac_rfl : _ = (∃∗ p : BitVec 64, (th ↦₆₄ p) ∗
        if p = 0#64 then ⌜sf.readReg64 .x0 = 0#64 ∧ env.reliable = false⌝ ∗
            ((th + 8#64) ↦₆₄ 0#64) ∗ libPushed repC env q eMallocFailure
          else ⌜sf.readReg64 .x0 = 1#64 ∧ UserSpace.Range p bs.length⌝ ∗
            ((th + 8#64) ↦₆₄ nb) ∗ opensslBlock env.A p bs.length ∗ (p ↦ₛ bs) ∗
            libState repC env q) ∗
        (bytesIn ro src bs ∗ memRegion (S - 4336#64) 4336 ∗ Lent env.pl ∗
          (Sv2 S s0.regs.regs b1 ∗ memRegion (th + 16#64) 384 ∗ ((th + 0x190#64) ↦ₛ [0#8]) ∗ R)))
    rw [sepExists_sepConj, sat_sepExists] at hp2
    obtain ⟨p, hp⟩ := hp2
    refine Reach.congr (mkS_of_ret hret (pc := A env.pl 9192) (by simp)) ?_
    have k19 : sf.regs.regs 19#5 = th := by
      rw [hret.kept 19#5 (by decide) (by decide)]; simp [h19]
    have hkk : ∀ k : BitVec 5, 20 ≤ k.toNat → k.toNat < 29 → sf.regs.regs k = s0.regs.regs k := by
      intro k a b
      rw [hret.kept k (by omega) (by omega)]
      simp only [upd_apply, ne_lit k 0 (by omega), ne_lit k 30 (by omega), if_false]
      exact hk k a b
    have hfinal : ∀ (M : Memory) (rr : BitVec 5 → BitVec 64) (pp : PState),
        (P env.pl ex).CodeLoaded M → (rr 0#5 = sf.regs.regs 0#5) → rr 19#5 = th →
        (∀ k : BitVec 5, 20 ≤ k.toNat → k.toNat < 29 → rr k = s0.regs.regs k) →
        (M ⊨ ((th ↦₆₄ p) ∗ if p = 0#64 then ⌜sf.readReg64 .x0 = 0#64 ∧ env.reliable = false⌝ ∗
            ((th + 8#64) ↦₆₄ 0#64) ∗ libPushed repC env q eMallocFailure
          else ⌜sf.readReg64 .x0 = 1#64 ∧ UserSpace.Range p bs.length⌝ ∗
            ((th + 8#64) ↦₆₄ nb) ∗ opensslBlock env.A p bs.length ∗ (p ↦ₛ bs) ∗
            libState repC env q) ∗
          (bytesIn ro src bs ∗ memRegion (S - 4336#64) 4336 ∗ Lent env.pl ∗
          (Sv2 S s0.regs.regs b1 ∗ memRegion (th + 16#64) 384 ∗ ((th + 0x190#64) ↦ₛ [0#8]) ∗ R))) →
        Reach cpu (P env.pl ex) (St env.pl sf 9212 rr S pp M sf.vregs.regs)
          (Outcome env.pl (copySpec cpu env) (ro, bs, q) R s0) := by
      intro M rr pp hCM q0 q19 qk hM
      refine copy_epi hP hret.running hCM halS (r0 := s0.regs.regs) (b := b1)
        (Satisfies.of_eq hM (by ac_rfl) : M ⊨ Sv2 S s0.regs.regs b1 ∗ (((th ↦₆₄ p) ∗
          if p = 0#64 then ⌜sf.readReg64 .x0 = 0#64 ∧ env.reliable = false⌝ ∗
            ((th + 8#64) ↦₆₄ 0#64) ∗ libPushed repC env q eMallocFailure
          else ⌜sf.readReg64 .x0 = 1#64 ∧ UserSpace.Range p bs.length⌝ ∗
            ((th + 8#64) ↦₆₄ nb) ∗ opensslBlock env.A p bs.length ∗ (p ↦ₛ bs) ∗
            libState repC env q) ∗
          bytesIn ro src bs ∗ memRegion (S - 4336#64) 4336 ∗ Lent env.pl ∗
          memRegion (th + 16#64) 384 ∗ ((th + 0x190#64) ↦ₛ [0#8]) ∗ R)) ?_
      intro r' qo q19' q29 q30
      refine outcome_of_done (done_of_mkS hret.running rfl (by rw [hS]) ?_ ?_ ?_)
      · intro k a b
        by_cases c19 : k = 19#5
        · subst c19; exact q19'
        by_cases c29 : k = 29#5
        · subst c29; exact q29
        rw [qo k c19 c29 (ne_lit k 30 (by omega))]
        refine qk k ?_ ?_
        · rcases Nat.lt_or_ge k.toNat 20 with h | h
          · exfalso; exact c19 (BitVec.eq_of_toNat_eq (show k.toNat = 19 by omega))
          · exact h
        · rcases Nat.lt_or_ge k.toNat 29 with h | h
          · exact h
          · exfalso; exact c29 (BitVec.eq_of_toNat_eq (show k.toNat = 29 by omega))
      · intro k a b
        rw [hret.vkept k a b]
      · simp only [copySpec, Spec.allowOomWhen, frame, stackFrame, e0, e1, e2,
          if_neg (show ¬ nb.toNat ≤ 16 by omega)]
        have hx : (mkS sf (s0.regs.regs 30#5) r' (S + 32#64) pp M sf.vregs.regs).readReg64 .x0 =
            sf.readReg64 .x0 := by
          rw [show Reg.x0 = Reg.gpr 0#5 from rfl, mkS_readGpr, if_neg (by decide),
            qo 0#5 (by decide) (by decide) (by decide), q0]; rfl
        have mm := sv2_region (Satisfies.of_eq hM (by ac_rfl) : M ⊨ Sv2 S s0.regs.regs b1 ∗
          (memRegion (S - 4336#64) 4336 ∗ (((th ↦₆₄ p) ∗
          if p = 0#64 then ⌜sf.readReg64 .x0 = 0#64 ∧ env.reliable = false⌝ ∗
            ((th + 8#64) ↦₆₄ 0#64) ∗ libPushed repC env q eMallocFailure
          else ⌜sf.readReg64 .x0 = 1#64 ∧ UserSpace.Range p bs.length⌝ ∗
            ((th + 8#64) ↦₆₄ nb) ∗ opensslBlock env.A p bs.length ∗ (p ↦ₛ bs) ∗
            libState repC env q) ∗
          bytesIn ro src bs ∗ Lent env.pl ∗
          memRegion (th + 16#64) 384 ∗ ((th + 0x190#64) ↦ₛ [0#8]) ∗ R)))
        have mm2 := copy_frame hS (sat_swap mm)
        rw [hx]
        generalize sf.readReg64 .x0 = X at mm2 ⊢
        have mm3 := sat_sep_mono (Satisfies.of_eq mm2 (by ac_rfl) : M ⊨ ((th ↦₆₄ p) ∗
          if p = 0#64 then ⌜X = 0#64 ∧ env.reliable = false⌝ ∗
            ((th + 8#64) ↦₆₄ 0#64) ∗ libPushed repC env q eMallocFailure
          else ⌜X = 1#64 ∧ UserSpace.Range p bs.length⌝ ∗
            ((th + 8#64) ↦₆₄ nb) ∗ opensslBlock env.A p bs.length ∗ (p ↦ₛ bs) ∗
            libState repC env q) ∗ (memRegion (s0.sp - 4368#64) 4368 ∗ bytesIn ro src bs ∗
            Lent env.pl ∗ memRegion (th + 16#64) 384 ∗ ((th + 0x190#64) ↦ₛ [0#8]) ∗ R))
          (exists_intro_ent (fun p => (th ↦₆₄ p) ∗
          if p = 0#64 then ⌜X = 0#64 ∧ env.reliable = false⌝ ∗
            ((th + 8#64) ↦₆₄ 0#64) ∗ libPushed repC env q eMallocFailure
          else ⌜X = 1#64 ∧ UserSpace.Range p bs.length⌝ ∗
            ((th + 8#64) ↦₆₄ nb) ∗ opensslBlock env.A p bs.length ∗ (p ↦ₛ bs) ∗
            libState repC env q) p)
        exact Satisfies.of_eq mm3 (by ac_rfl)
    -- 32: tbz w0, #0
    refine go hP hret.running hret.code sl_C 32 _ (by rfl) (ex_tbz0 0#5 (by decide) 0x10#64) ?_
    by_cases hp0 : p = 0#64
    · have hx0 : sf.regs.regs 0#5 = 0#64 := by
        rw [if_pos hp0] at hp
        have := (sat_pure_sep.mp (Satisfies.of_eq hp (by ac_rfl) : sf.mem ⊨ ⌜sf.readReg64 .x0 = 0#64 ∧
          env.reliable = false⌝ ∗ ((th ↦₆₄ p) ∗ ((th + 8#64) ↦₆₄ 0#64) ∗
          libPushed repC env q eMallocFailure ∗ bytesIn ro src bs ∗ memRegion (S - 4336#64) 4336 ∗
          Lent env.pl ∗ Sv2 S s0.regs.regs b1 ∗ memRegion (th + 16#64) 384 ∗
          ((th + 0x190#64) ↦ₛ [0#8]) ∗ R))).1.1
        exact this
      rw [if_pos (by rw [hx0]; rfl), Abr env.pl 9192 9208 _ (by decide)]
      refine go hP hret.running hret.code sl_C 36 _ (by rfl) (ex_mov_wzr 0#5 (by decide)) ?_
      rw [A4]
      refine hfinal _ _ _ hret.code (by simp [hx0]) (by simp [k19]) (fun k a b => ?_) hp
      simp only [upd_apply, ne_lit k 0 (by omega), if_false]; exact hkk k a b
    · have hx1 : sf.regs.regs 0#5 = 1#64 := by
        rw [if_neg hp0] at hp
        have := (sat_pure_sep.mp (Satisfies.of_eq hp (by ac_rfl) : sf.mem ⊨ ⌜sf.readReg64 .x0 = 1#64 ∧
          UserSpace.Range p bs.length⌝ ∗ ((th ↦₆₄ p) ∗ ((th + 8#64) ↦₆₄ nb) ∗
          opensslBlock env.A p bs.length ∗ (p ↦ₛ bs) ∗ libState repC env q ∗
          bytesIn ro src bs ∗ memRegion (S - 4336#64) 4336 ∗
          Lent env.pl ∗ Sv2 S s0.regs.regs b1 ∗ memRegion (th + 16#64) 384 ∗
          ((th + 0x190#64) ↦ₛ [0#8]) ∗ R))).1.1
        exact this
      rw [if_neg (by rw [hx1]; decide), A4]
      refine go hP hret.running hret.code sl_C 33 _ (by rfl) (ex_movz32 0#5 (by decide) 0x0001#16) ?_
      rw [A4]
      have bz := byte_rw (Satisfies.of_eq hp (by ac_rfl) : sf.mem ⊨ ((th + 0x190#64) ↦ₛ [0#8]) ∗
        (((th ↦₆₄ p) ∗ if p = 0#64 then ⌜sf.readReg64 .x0 = 0#64 ∧ env.reliable = false⌝ ∗
            ((th + 8#64) ↦₆₄ 0#64) ∗ libPushed repC env q eMallocFailure
          else ⌜sf.readReg64 .x0 = 1#64 ∧ UserSpace.Range p bs.length⌝ ∗
            ((th + 8#64) ↦₆₄ nb) ∗ opensslBlock env.A p bs.length ∗ (p ↦ₛ bs) ∗
            libState repC env q) ∗
          bytesIn ro src bs ∗ memRegion (S - 4336#64) 4336 ∗ Lent env.pl ∗
          Sv2 S s0.regs.regs b1 ∗ memRegion (th + 16#64) 384 ∗ R)) 0#8
      refine goC hP hret.running hret.code sl_C 34 _ (by rfl) (ex_strb_xzr_gpr 19#5 (by decide) 0x190#64
        (by simp only [upd_apply, BitVec.reduceEq, if_false, k19]; exact bz.1)) (fun hC2 => ?_)
      rw [A4]
      simp only [upd_apply, BitVec.reduceEq, if_false, k19] at hC2 ⊢
      refine go hP hret.running hC2 sl_C 35 _ (by rfl) (ex_b _) ?_
      rw [Abr env.pl 9204 9212 _ (by decide)]
      refine hfinal _ _ _ hC2 (by simp [hx1]) (by simp [k19]) (fun k a b => ?_)
        (Satisfies.of_eq bz.2.2.2 (by ac_rfl))
      simp only [upd_apply, ne_lit k 0 (by omega), if_false]; exact hkk k a b
  · intro sf hout hst
    rcases hout with ⟨⟨_, _, hr⟩, _⟩ | ⟨hs, ho⟩ | ⟨c, hs, ho⟩ | ⟨hs, ho⟩
    · exact absurd hr hst
    · exact (sat_pure_sep.mp (show sf.mem ⊨ ⌜False⌝ ∗ _ from ho)).1.elim
    · exact (sat_pure_sep.mp (show sf.mem ⊨ ⌜False⌝ ∗ _ from ho)).1.elim
    · have ho' : sf.mem ⊨ ⌜True⌝ ∗ (Sv2 S s0.regs.regs b1 ∗ memRegion (th + 16#64) 384 ∗
          ((th + 0x190#64) ↦ₛ [0#8]) ∗ R) := ho
      rw [sat_pure_sep] at ho'
      exact oom_outcome_when hs (sat_right (sat_right (sat_right ho'.2))) (by rw [e2]; exact hn16)

/-- The contract of `MaybeInplaceArray<CRYPTO_IOVEC, 16>::CopyFrom`. -/
theorem copy_ok : codeOkAll (fun pl => A pl 0x2368) copySpec := by
  refine codeOkAll_of' fun cpu env ex x R s0 hent => ?_
  obtain ⟨ro, bs, q⟩ := x
  obtain ⟨hE, hpc, hrun, hpre, hal, hC⟩ := hent
  have hP := placeable hE
  refine Reach.congr (start (off := 0x2368) hpc).symm ?_
  simp only [copySpec, Spec.allowOomWhen, frame, stackFrame] at hpre
  rw [sepConj_assoc, sat_pure_sep] at hpre
  obtain ⟨⟨hlen, hn8, hov⟩, hm⟩ := hpre
  have hm1 := sat_split (a := s0.sp - 4368#64) 4336 32 (by omega)
    (Satisfies.of_eq hm (by ac_rfl) : s0.mem ⊨ memRegion (s0.sp - 4368#64) (4336 + 32) ∗
      ((s0.readReg64 .x0 ↦₆₄ 0#64) ∗ ((s0.readReg64 .x0 + 8#64) ↦₆₄ 0#64) ∗
      memRegion (s0.readReg64 .x0 + 16#64) 384 ∗ ((s0.readReg64 .x0 + 0x190#64) ↦ₛ [0#8]) ∗
      bytesIn ro (s0.readReg64 .x1) bs ∗ (if (s0.readReg64 .x2).toNat ≤ 16 then emp else libState repC env q) ∗ Lent env.pl ∗ R))
  have e32 : s0.sp - 4368#64 + BitVec.ofNat 64 4336 = s0.sp - 32#64 := by bv_omega
  rw [e32] at hm1
  obtain ⟨a0, a1, b0, b1, hm2⟩ := region32 (Satisfies.of_eq hm1 (by ac_rfl) :
    s0.mem ⊨ memRegion (s0.sp - 32#64) 32 ∗ (memRegion (s0.sp - 4368#64) 4336 ∗
      ((s0.readReg64 .x0 ↦₆₄ 0#64) ∗ ((s0.readReg64 .x0 + 8#64) ↦₆₄ 0#64) ∗
      memRegion (s0.readReg64 .x0 + 16#64) 384 ∗ ((s0.readReg64 .x0 + 0x190#64) ↦ₛ [0#8]) ∗
      bytesIn ro (s0.readReg64 .x1) bs ∗ (if (s0.readReg64 .x2).toNat ≤ 16 then emp else libState repC env q) ∗ Lent env.pl ∗ R)))
  have halS : (s0.sp - 32#64) &&& 0b1111#64 = 0#64 := align_sub s0.sp 32 (by decide) (by decide) hal
  have eS : s0.sp + 0xffffffffffffffe0#64 = s0.sp - 32#64 := by bv_omega
  have hS32 : s0.sp - 32#64 + 32#64 = s0.sp := by bv_omega
  have e4336 : s0.sp - 4368#64 = s0.sp - 32#64 - 4336#64 := by bv_omega
  rw [e4336] at hm2
  generalize hSg : s0.sp - 32#64 = S at hm2 halS eS hS32
  -- 0: stp x29, x30, [sp, #-32]!
  obtain ⟨w1, w2, n1⟩ := stp_sat (x := s0.regs.regs 29#5) (y := s0.regs.regs 30#5)
    (Satisfies.of_eq hm2 (by ac_rfl) : s0.mem ⊨ (S ↦₆₄ a0) ∗ ((S + 8#64) ↦₆₄ a1) ∗
      ((((S + 16#64) ↦₆₄ b0) ∗ ((S + 16#64 + 8#64) ↦₆₄ b1)) ∗ (memRegion (S - 4336#64) 4336 ∗
      ((s0.readReg64 .x0 ↦₆₄ 0#64) ∗ ((s0.readReg64 .x0 + 8#64) ↦₆₄ 0#64) ∗
      memRegion (s0.readReg64 .x0 + 16#64) 384 ∗ ((s0.readReg64 .x0 + 0x190#64) ↦ₛ [0#8]) ∗
      bytesIn ro (s0.readReg64 .x1) bs ∗ (if (s0.readReg64 .x2).toNat ≤ 16 then emp else libState repC env q) ∗ Lent env.pl ∗ R))))
  refine goC hP hrun hC sl_C 0 _ (by rfl)
    (ex_stp64_pre_sp 29#5 30#5 (by decide) (by decide) 0xffffffffffffffe0#64 hal
      (by rw [eS]; exact w1) (by rw [eS]; exact w2)) (fun hC1 => ?_)
  rw [A4, eS]
  rw [eS] at hC1
  generalize (s0.mem.write64 S (s0.regs.regs 29#5)).write64 (S + 8#64) (s0.regs.regs 30#5) = M1
    at n1 hC1 ⊢
  -- 1: str x19, [sp, #16]
  have c16 : M1 ⊨ ((S + 16#64) ↦₆₄ b0) ∗ ((S ↦₆₄ s0.regs.regs 29#5) ∗
      ((S + 8#64) ↦₆₄ s0.regs.regs 30#5) ∗ ((S + 16#64 + 8#64) ↦₆₄ b1) ∗
      memRegion (S - 4336#64) 4336 ∗
      ((s0.readReg64 .x0 ↦₆₄ 0#64) ∗ ((s0.readReg64 .x0 + 8#64) ↦₆₄ 0#64) ∗
      memRegion (s0.readReg64 .x0 + 16#64) 384 ∗ ((s0.readReg64 .x0 + 0x190#64) ↦ₛ [0#8]) ∗
      bytesIn ro (s0.readReg64 .x1) bs ∗ (if (s0.readReg64 .x2).toNat ≤ 16 then emp else libState repC env q) ∗ Lent env.pl ∗ R)) :=
    Satisfies.of_eq n1 (by ac_rfl)
  have n2 := sat64_write c16 (s0.regs.regs 19#5)
  refine goC hP hrun hC1 sl_C 1 _ (by rfl)
    (ex_str64_sp 19#5 (by decide) 16#64 halS (sat64_read c16).2.2) (fun hC2 => ?_)
  rw [A4]
  generalize M1.write64 (S + 16#64) (s0.regs.regs 19#5) = M2 at n2 hC2 ⊢
  -- 2: cmp x2, #16; 3: mov x19, x0; 4: mov x29, sp; 5: b.hi
  refine go hP hrun hC2 sl_C 2 _ (by rfl) (ex_cmp_imm 2#5 (by decide) 0x010#12) ?_
  rw [A4]
  refine go hP hrun hC2 sl_C 3 _ (by rfl) (ex_mov 19#5 0#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC2 sl_C 4 _ (by rfl) (ex_add_gpr_sp 29#5 (by decide) 0#12) ?_
  rw [A4]
  refine go hP hrun hC2 sl_C 5 _ (by rfl) (ex_bcond .HI _) ?_
  rw [hi_cmp]
  have hmm : M2 ⊨ Sv2 S s0.regs.regs b1 ∗ ((s0.readReg64 .x0 ↦₆₄ 0#64) ∗
      ((s0.readReg64 .x0 + 8#64) ↦₆₄ 0#64)) ∗ memRegion (s0.readReg64 .x0 + 16#64) 384 ∗
      ((s0.readReg64 .x0 + 0x190#64) ↦ₛ [0#8]) ∗ bytesIn ro (s0.readReg64 .x1) bs ∗
      (if (s0.readReg64 .x2).toNat ≤ 16 then emp else libState repC env q) ∗ memRegion (S - 4336#64) 4336 ∗ Lent env.pl ∗ R := by
    unfold Sv2; exact Satisfies.of_eq n2 (by ac_rfl)
  have hS : S + 32#64 = s0.sp := hS32
  have z16 : ((0x010#12 : BitVec 12).zeroExtend 64).toNat = 16 := by decide
  have hk : ∀ k : BitVec 5, 20 ≤ k.toNat → k.toNat < 29 →
      upd (upd s0.regs.regs 19#5 (s0.regs.regs 0#5)) 29#5 (S + (0#12 : BitVec 12).zeroExtend 64) k =
        s0.regs.regs k := by
    intro k a b
    simp only [upd_apply, ne_lit k 19 (by omega), ne_lit k 29 (by omega), if_false]
  have ex2 : s0.readReg64 .x2 = s0.regs.regs 2#5 := rfl
  by_cases h16 : 16 < (s0.readReg64 .x2).toNat
  · rw [if_pos (by rw [z16, ← ex2]; simpa using h16), Abr env.pl 9084 9184 _ (by decide)]
    rw [if_neg (by omega)] at hmm
    exact copy_heap hE hrun hC2 hS halS (by simp; rfl) (by simp; rfl) (by simp; rfl) hk h16 hlen hn8 hmm
  · rw [if_neg (by rw [z16, ← ex2]; simpa using h16), A4]
    rw [if_pos (by omega), emp_sepConj] at hmm
    exact copy_inline hE hrun hC2 hS halS (by simp; rfl) (by simp; rfl) (by simp; rfl) hk (by omega)
      hlen hov hmm

end ChachaPolyPubfam.Open.PartG
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartG
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw ChachaPolyPubfam.Open.PartE
/-! # Part G: the contract of `GetAndRemoveSuffix` (text `0x240c`), definitions and facts

`GetAndRemoveSuffix(out = x0, tl = x1, iovecs = x2, n = x3)` with the result (an optional span:
pointer, length, engaged byte) at `x8`. It takes the last `tl` input bytes of the `n` iovec
records off the end of the inputs: it shortens the records' lengths (scanning from the end), and
returns a pointer to the bytes, inside the last nonempty input when they all lie there, else copied
(with `memmove`) to `out`; with fewer than `tl` input bytes it returns nothing. -/
/-- A record of the iovec array as `GetAndRemoveSuffix` sees it: its `out` and `in` words and the
input bytes at `in` (read-only or owned). -/
structure Seg where
  out : BitVec 64
  inp : BitVec 64
  ro : Bool
  x : List (BitVec 8)

/-- The 24 bytes of the record `e` with length `l`. -/
def Seg.rcd (e : Seg) (l : Nat) : List (BitVec 8) :=
  leN 8 e.out.toNat ++ leN 8 e.inp.toNat ++ leN 8 l

/-- The records `es` with the lengths `ls`. -/
def recs (es : List Seg) (ls : List Nat) : List (BitVec 8) :=
  (es.zip ls).flatMap fun p => p.1.rcd p.2

/-- The inputs. -/
def segIn (es : List Seg) : SepProp := sepAll (es.map fun e => bytesIn e.ro e.inp e.x)

/-- The input lengths. -/
def lensOf (es : List Seg) : List Nat := es.map fun e => e.x.length

/-- The concatenated inputs. -/
def segAll (es : List Seg) : List (BitVec 8) := es.flatMap fun e => e.x

/-- The lengths `ls` cut to the first `k` bytes. -/
def cutLens : List Nat → Nat → List Nat
  | [], _ => []
  | l :: ls, k => min l k :: cutLens ls (k - l)

/-- The last record with input. -/
def lastIn (es : List Seg) : Option Seg := (es.reverse.dropWhile fun e => e.x.isEmpty).head?

/-- The last `tl` input bytes all lie in the last nonempty input. -/
def noCopy (es : List Seg) (tl : Nat) : Bool :=
  match lastIn es with
  | some e => decide (tl ≤ e.x.length)
  | none => false

/-- The pointer returned: into the last nonempty input, or `out`. -/
def sufPtr (es : List Seg) (tl : Nat) (out : BitVec 64) : BitVec 64 :=
  match lastIn es with
  | some e => if tl ≤ e.x.length then e.inp + BitVec.ofNat 64 (e.x.length - tl) else out
  | none => out

/-- Contract of `GetAndRemoveSuffix`, ghost `(es, tl)`. -/
def sufSpec (_cpu : V2.Cpu) (_env : LibEnv) : Spec (List Seg × Nat) :=
  { pre := fun (es, tl) s0 =>
      ⌜0 < tl ∧ tl ≤ 64 ∧ (s0.readReg64 .x1).toNat = tl ∧ (s0.readReg64 .x3).toNat = es.length ∧
        (segAll es).length < 2 ^ 64 ∧ 24 * es.length < 2 ^ 64⌝ ∗
      (s0.readReg64 .x2 ↦ₛ recs es (lensOf es)) ∗ segIn es ∗ memRegion (s0.readReg64 .x0) tl ∗
      memRegion (s0.readReg64 .x8) 24 ∗ frame s0 4176
    post := fun (es, tl) s0 _ =>
      segIn es ∗ frame s0 4176 ∗
      if (segAll es).length < tl then
        memRegion (s0.readReg64 .x2) (24 * es.length) ∗ memRegion (s0.readReg64 .x0) tl ∗
          memRegion (s0.readReg64 .x8) 16 ∗ ((s0.readReg64 .x8 + 16#64) ↦ₛ [0#8]) ∗
          memRegion (s0.readReg64 .x8 + 17#64) 7
      else
        (s0.readReg64 .x2 ↦ₛ recs es (cutLens (lensOf es) ((segAll es).length - tl))) ∗
          (s0.readReg64 .x8 ↦₆₄ sufPtr es tl (s0.readReg64 .x0)) ∗
          ((s0.readReg64 .x8 + 8#64) ↦₆₄ BitVec.ofNat 64 tl) ∗
          ((s0.readReg64 .x8 + 16#64) ↦ₛ [1#8]) ∗ memRegion (s0.readReg64 .x8 + 17#64) 7 ∗
          if noCopy es tl then memRegion (s0.readReg64 .x0) tl
          else (s0.readReg64 .x0 ↦ₛ (segAll es).drop ((segAll es).length - tl)) }

/-! ## List facts -/
theorem rcd_len (e : Seg) (l : Nat) : (e.rcd l).length = 24 := by
  simp [Seg.rcd, leN_length]

theorem recs_len (es : List Seg) (ls : List Nat) (h : es.length = ls.length) :
    (recs es ls).length = 24 * es.length := by
  unfold recs
  rw [flat_len (fun p : Seg × Nat => p.1.rcd p.2) 24 (fun p => rcd_len p.1 p.2), List.length_zip, h,
    Nat.min_self]

theorem splice_app {A B new : List (BitVec 8)} (off : Nat) (hB : off + new.length ≤ B.length) :
    splice (A ++ B) (A.length + off) new = A ++ splice B off new := by
  unfold splice
  rw [List.take_append, List.drop_append, List.take_of_length_le (by omega),
    List.drop_of_length_le (by omega), Nat.add_sub_cancel_left, Nat.add_assoc, Nat.add_sub_cancel_left]
  simp

theorem splice_mid {A B D new : List (BitVec 8)} (hB : B.length = new.length) :
    splice (A ++ B ++ D) A.length new = A ++ new ++ D := by
  unfold splice
  rw [List.append_assoc A B D, List.take_append, List.take_of_length_le (le_refl _), Nat.sub_self,
    List.take_zero, List.drop_append, List.drop_of_length_le (by omega), Nat.add_sub_cancel_left,
    ← hB, List.drop_left]
  simp

theorem recs_cons (e : Seg) (es : List Seg) (l : Nat) (ls : List Nat) :
    recs (e :: es) (l :: ls) = e.rcd l ++ recs es ls := by
  simp [recs]

theorem recs_set : ∀ (es : List Seg) (ls : List Nat) (i : Nat) (l : Nat),
    es.length = ls.length → i < es.length → l < 2 ^ 64 →
    splice (recs es ls) (24 * i + 16) (unpack64 (BitVec.ofNat 64 l)) = recs es (ls.set i l)
  | [], _, _, _, _, hi, _ => by simp at hi
  | _ :: _, [], _, _, h, _, _ => by simp at h
  | e :: es, l0 :: ls, 0, l, _, _, hl => by
    rw [recs_cons, List.set_cons_zero, recs_cons, unpack64_leN, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hl]
    unfold Seg.rcd
    have := splice_mid (A := leN 8 e.out.toNat ++ leN 8 e.inp.toNat) (B := leN 8 l0) (D := recs es ls)
      (new := leN 8 l) (by simp [leN_length])
    rw [show (leN 8 e.out.toNat ++ leN 8 e.inp.toNat).length = 16 by simp [leN_length]] at this
    rw [show 24 * 0 + 16 = 16 from rfl, List.append_assoc (leN 8 e.out.toNat ++ leN 8 e.inp.toNat),
      ← List.append_assoc _ (leN 8 l0), this]
  | e :: es, l0 :: ls, i + 1, l, h, hi, hl => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h hi
    rw [recs_cons, List.set_cons_succ, recs_cons, show 24 * (i + 1) + 16 = (e.rcd l0).length +
      (24 * i + 16) by rw [rcd_len]; omega, splice_app _ (by
        rw [recs_len _ _ h]; simp; omega), recs_set es ls i l h (by omega) hl]

theorem zip_getElem' (es : List Seg) (ls : List Nat) (i : Nat) (h : i < (es.zip ls).length) :
    (es.zip ls)[i] = (es[i]'(by simp at h; omega), ls[i]'(by simp at h; omega)) := by
  simp

/-- The `in` word and the length word of record `i`. -/
theorem recs_read {M : Memory} {a : BitVec 64} {es : List Seg} {ls : List Nat}
    (h : Readable M a (recs es ls)) (hl : es.length = ls.length) (i : Nat) (hi : i < es.length) :
    (M.canRead (a + BitVec.ofNat 64 (24 * i + 8)) 8 = true ∧
      M.read64 (a + BitVec.ofNat 64 (24 * i + 8)) = es[i].inp) ∧
    (M.canRead (a + BitVec.ofNat 64 (24 * i + 16)) 8 = true ∧
      M.read64 (a + BitVec.ofNat 64 (24 * i + 16)) = BitVec.ofNat 64 (ls[i]'(by omega))) := by
  have hz : i < (es.zip ls).length := by simp; omega
  refine ⟨rec_read (fun p : Seg × Nat => p.1.rcd p.2) 24 (fun p => rcd_len p.1 p.2) h i hz 8
      (by omega) _ ?_, rec_read (fun p : Seg × Nat => p.1.rcd p.2) 24 (fun p => rcd_len p.1 p.2) h i hz 16
      (by omega) _ ?_⟩
  · rw [zip_getElem']; unfold Seg.rcd
    exact take8_8 _ _ _ (leN_length _ _) (leN_length _ _)
  · rw [zip_getElem']; unfold Seg.rcd
    rw [leN8_ofNat]
    have := take8_16 (leN 8 es[i].out.toNat) (leN 8 es[i].inp.toNat) (leN 8 (ls[i]'(by omega)))
      (leN_length _ _) (leN_length _ _) (leN_length _ _)
    simpa using this

theorem segIn_append (a b : List Seg) : segIn (a ++ b) = segIn a ∗ segIn b := by
  unfold segIn; rw [List.map_append, sepAll_append]

theorem segIn_one (e : Seg) : segIn [e] = bytesIn e.ro e.inp e.x := rfl

theorem segIn_nil : segIn [] = emp := rfl

theorem lensOf_append (a b : List Seg) : lensOf (a ++ b) = lensOf a ++ lensOf b := by
  simp [lensOf]

theorem segAll_append (a b : List Seg) : segAll (a ++ b) = segAll a ++ segAll b := by
  simp [segAll]

theorem segAll_len (es : List Seg) : (segAll es).length = (lensOf es).sum := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [segAll, lensOf] at ih ⊢

theorem cutLens_zero : ∀ ls : List Nat, cutLens ls 0 = List.replicate ls.length 0
  | [] => rfl
  | l :: ls => by simp [cutLens, cutLens_zero ls, List.replicate_succ]

theorem cutLens_mid : ∀ (A : List Nat) (l rem : Nat) (Z : List Nat),
    cutLens (A ++ l :: Z) (A.sum + (l - rem)) = A ++ (l - rem) :: List.replicate Z.length 0
  | [], l, rem, Z => by
    simp only [List.nil_append, List.sum_nil, Nat.zero_add, cutLens]
    rw [Nat.min_eq_right (by omega), show l - rem - l = 0 by omega, cutLens_zero]
  | a :: A, l, rem, Z => by
    simp only [List.cons_append, List.sum_cons, cutLens]
    rw [Nat.min_eq_left (by omega), show a + A.sum + (l - rem) - a = A.sum + (l - rem) by omega,
      cutLens_mid A l rem Z]

theorem dropWhile_all {α : Type} (p : α → Bool) : ∀ (l : List α), (∀ z ∈ l, p z = true) →
    l.dropWhile p = []
  | [], _ => rfl
  | a :: l, h => by
    rw [List.dropWhile_cons, if_pos (h a (by simp))]
    exact dropWhile_all p l fun z hz => h z (by simp [hz])

theorem lastIn_append_empty (P Z : List Seg) (hZ : ∀ z ∈ Z, z.x = []) :
    lastIn (P ++ Z) = lastIn P := by
  unfold lastIn
  rw [List.reverse_append, List.dropWhile_append]
  have : (Z.reverse.dropWhile fun e => e.x.isEmpty) = [] := by
    refine dropWhile_all _ _ fun z hz => ?_
    rw [hZ z (List.mem_reverse.mp hz)]; rfl
  rw [this]; rfl

theorem lastIn_snoc (P : List Seg) (e : Seg) :
    lastIn (P ++ [e]) = if e.x = [] then lastIn P else some e := by
  unfold lastIn
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.dropWhile_cons]
  by_cases h : e.x = []
  · rw [if_pos (by rw [h]; rfl), if_pos h]
  · rw [if_neg (by simpa [List.isEmpty_iff] using h), if_neg h]; rfl

/-- The tag: the last `tl` input bytes, for `es = P' ++ [e] ++ Z`. -/
theorem segAll_drop (P' Z : List Seg) (e : Seg) (L rem : Nat) (hL : e.x.length = L) (hr : rem ≤ L) :
    (segAll (P' ++ [e] ++ Z)).drop ((lensOf P').sum + (L - rem)) = e.x.drop (L - rem) ++ segAll Z := by
  rw [segAll_append, segAll_append, List.append_assoc, List.drop_append,
    List.drop_of_length_le (by rw [segAll_len]; omega), List.nil_append,
    show (lensOf P').sum + (L - rem) - (segAll P').length = L - rem by rw [segAll_len]; omega]
  have e1 : segAll [e] = e.x := by simp [segAll]
  rw [e1, List.drop_append_of_le_length (by omega)]

end ChachaPolyPubfam.Open.PartG
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartG
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw ChachaPolyPubfam.Open.PartE VerifiedLibraries.Musl
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
/-! # Part G: `GetAndRemoveSuffix`, the `memmove` call, the frame, the epilogue -/
/-- A call of `memmove(dst, src, n)` copying the `n` bytes `bs` at `src` (read-only or owned) to the
region at `dst`, at the hook's address. -/
theorem call_memmove {env : LibEnv} (hE : EnvOk cpu env ex) (ro : Bool) (dst src : BitVec 64)
    (bs : List (BitVec 8)) {sb : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop} (F : SepProp)
    (hrun : sb.status = .Running) (hal : sp &&& 0b1111#64 = 0#64) (hC : (P env.pl ex).CodeLoaded m)
    (h0 : r 0#5 = dst) (h1 : r 1#5 = src) (h2 : r 2#5 = BitVec.ofNat 64 bs.length)
    (hm : m ⊨ memRegion dst bs.length ∗ bytesIn ro src bs ∗ memRegion (sp - 4096#64) 4096 ∗ F)
    (hcont : ∀ sf : State, Ret (P env.pl ex) r sp v sf →
      (sf.mem ⊨ (dst ↦ₛ bs) ∗ bytesIn ro src bs ∗ memRegion (sp - 4096#64) 4096 ∗ F) →
      Reach cpu (P env.pl ex) sf Q) :
    Reach cpu (P env.pl ex) (mkS sb (env.pl.ρ "memmove") r sp ps m v) Q := by
  cases ro
  · refine hook_entry (linkOk hE) extern_memmove cryptoMemcpySpec (dst, src, bs)
      (memmove_hook (hooksOk hE)) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) rfl F
      hrun hal hC ?_ ?_
    · simp only [cryptoMemcpySpec, cExtern, ProofLib.stackAt, externStack, mkS_sp]
      rw [sepConj_assoc, sat_pure_sep]
      refine ⟨⟨h0, h1, h2⟩, Satisfies.of_eq hm (by simp only [bytesIn]; ac_rfl)⟩
    · intro sf hret hpost
      refine hcont sf hret ?_
      simp only [cryptoMemcpySpec, cExtern, ProofLib.stackAt, externStack, mkS_sp] at hpost
      have h' : sf.mem ⊨ ⌜sf.readReg64 .x0 = dst⌝ ∗ ((dst ↦ₛ bs) ∗ bytesIn false src bs ∗
          memRegion (sp - 4096#64) 4096 ∗ F) := Satisfies.of_eq hpost (by simp only [bytesIn]; ac_rfl)
      rw [sat_pure_sep] at h'
      exact h'.2
  · refine hook_entry (linkOk hE) extern_memmove cryptoMemcpyROSpec (dst, src, bs)
      (memmoveRO_hook (hooksOk hE)) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) rfl F
      hrun hal hC ?_ ?_
    · simp only [cryptoMemcpyROSpec, cExtern, ProofLib.stackAt, externStack, mkS_sp]
      rw [sepConj_assoc, sat_pure_sep]
      refine ⟨⟨h0, h1, h2⟩, Satisfies.of_eq hm (by simp only [bytesIn]; ac_rfl)⟩
    · intro sf hret hpost
      refine hcont sf hret ?_
      simp only [cryptoMemcpyROSpec, cExtern, ProofLib.stackAt, externStack, mkS_sp] at hpost
      have h' : sf.mem ⊨ ⌜sf.readReg64 .x0 = dst⌝ ∗ ((dst ↦ₛ bs) ∗ bytesIn true src bs ∗
          memRegion (sp - 4096#64) 4096 ∗ F) := Satisfies.of_eq hpost (by simp only [bytesIn]; ac_rfl)
      rw [sat_pure_sep] at h'
      exact h'.2

/-- The saved registers of `GetAndRemoveSuffix`'s 80-byte frame at `S` (`x29, x30, x25`, a free
word, `x24, x23, x22, x21, x20, x19`). -/
def Sv5 (S : BitVec 64) (r : BitVec 5 → BitVec 64) (b : BitVec 64) : SepProp :=
  (S ↦₆₄ r 29#5) ∗ ((S + 8#64) ↦₆₄ r 30#5) ∗ ((S + 16#64) ↦₆₄ r 25#5) ∗ ((S + 16#64 + 8#64) ↦₆₄ b) ∗
  ((S + 32#64) ↦₆₄ r 24#5) ∗ ((S + 32#64 + 8#64) ↦₆₄ r 23#5) ∗
  ((S + 48#64) ↦₆₄ r 22#5) ∗ ((S + 48#64 + 8#64) ↦₆₄ r 21#5) ∗
  ((S + 64#64) ↦₆₄ r 20#5) ∗ ((S + 64#64 + 8#64) ↦₆₄ r 19#5)

theorem region80 {m : Memory} {S : BitVec 64} {F : SepProp} (hm : m ⊨ memRegion S 80 ∗ F) :
    ∃ a0 a1 b0 b1 c0 c1 d0 d1 e0 e1 : BitVec 64, m ⊨ ((S ↦₆₄ a0) ∗ ((S + 8#64) ↦₆₄ a1)) ∗
      (((S + 16#64) ↦₆₄ b0) ∗ ((S + 16#64 + 8#64) ↦₆₄ b1)) ∗
      (((S + 32#64) ↦₆₄ c0) ∗ ((S + 32#64 + 8#64) ↦₆₄ c1)) ∗
      (((S + 48#64) ↦₆₄ d0) ∗ ((S + 48#64 + 8#64) ↦₆₄ d1)) ∗
      (((S + 64#64) ↦₆₄ e0) ∗ ((S + 64#64 + 8#64) ↦₆₄ e1)) ∗ F := by
  have h1 := sat_split (a := S) 16 64 (by omega) hm
  have h2 := sat_split (a := S + BitVec.ofNat 64 16) 16 48 (by omega)
    (Satisfies.of_eq h1 (by ac_rfl) : m ⊨ memRegion (S + BitVec.ofNat 64 16) (16 + 48) ∗
      (memRegion S 16 ∗ F))
  have h3 := sat_split (a := S + BitVec.ofNat 64 16 + BitVec.ofNat 64 16) 16 32 (by omega)
    (Satisfies.of_eq h2 (by ac_rfl) : m ⊨ memRegion (S + BitVec.ofNat 64 16 + BitVec.ofNat 64 16)
      (16 + 32) ∗ (memRegion (S + BitVec.ofNat 64 16) 16 ∗ memRegion S 16 ∗ F))
  have h4 := sat_split (a := S + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16) 16 16
    (by omega) (Satisfies.of_eq h3 (by ac_rfl) : m ⊨ memRegion (S + BitVec.ofNat 64 16 +
      BitVec.ofNat 64 16 + BitVec.ofNat 64 16) (16 + 16) ∗
      (memRegion (S + BitVec.ofNat 64 16 + BitVec.ofNat 64 16) 16 ∗
        memRegion (S + BitVec.ofNat 64 16) 16 ∗ memRegion S 16 ∗ F))
  have e1 : S + BitVec.ofNat 64 16 = S + 16#64 := rfl
  have e2 : S + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 = S + 32#64 := by bv_omega
  have e3 : S + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 = S + 48#64 := by bv_omega
  have e4 : S + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 =
    S + 64#64 := by bv_omega
  rw [e4, e3, e2, e1] at h4
  obtain ⟨a0, a1, g1⟩ := sat_cells2 (Satisfies.of_eq h4 (by ac_rfl) : m ⊨ memRegion S 16 ∗
    (memRegion (S + 16#64) 16 ∗ memRegion (S + 32#64) 16 ∗ memRegion (S + 48#64) 16 ∗
      memRegion (S + 64#64) 16 ∗ F))
  obtain ⟨b0, b1, g2⟩ := sat_cells2 (Satisfies.of_eq g1 (by ac_rfl) : m ⊨ memRegion (S + 16#64) 16 ∗
    ((S ↦₆₄ a0) ∗ ((S + 8#64) ↦₆₄ a1) ∗ memRegion (S + 32#64) 16 ∗ memRegion (S + 48#64) 16 ∗
      memRegion (S + 64#64) 16 ∗ F))
  obtain ⟨c0, c1, g3⟩ := sat_cells2 (Satisfies.of_eq g2 (by ac_rfl) : m ⊨ memRegion (S + 32#64) 16 ∗
    (((S + 16#64) ↦₆₄ b0) ∗ ((S + 16#64 + 8#64) ↦₆₄ b1) ∗ (S ↦₆₄ a0) ∗ ((S + 8#64) ↦₆₄ a1) ∗
      memRegion (S + 48#64) 16 ∗ memRegion (S + 64#64) 16 ∗ F))
  obtain ⟨d0, d1, g4⟩ := sat_cells2 (Satisfies.of_eq g3 (by ac_rfl) : m ⊨ memRegion (S + 48#64) 16 ∗
    (((S + 32#64) ↦₆₄ c0) ∗ ((S + 32#64 + 8#64) ↦₆₄ c1) ∗ ((S + 16#64) ↦₆₄ b0) ∗
      ((S + 16#64 + 8#64) ↦₆₄ b1) ∗ (S ↦₆₄ a0) ∗ ((S + 8#64) ↦₆₄ a1) ∗
      memRegion (S + 64#64) 16 ∗ F))
  obtain ⟨e0, e1', g5⟩ := sat_cells2 (Satisfies.of_eq g4 (by ac_rfl) : m ⊨ memRegion (S + 64#64) 16 ∗
    (((S + 48#64) ↦₆₄ d0) ∗ ((S + 48#64 + 8#64) ↦₆₄ d1) ∗ ((S + 32#64) ↦₆₄ c0) ∗
      ((S + 32#64 + 8#64) ↦₆₄ c1) ∗ ((S + 16#64) ↦₆₄ b0) ∗
      ((S + 16#64 + 8#64) ↦₆₄ b1) ∗ (S ↦₆₄ a0) ∗ ((S + 8#64) ↦₆₄ a1) ∗ F))
  exact ⟨a0, a1, b0, b1, c0, c1, d0, d1, e0, e1', Satisfies.of_eq g5 (by ac_rfl)⟩

theorem sv5_region {m : Memory} {S : BitVec 64} {r : BitVec 5 → BitVec 64} {b : BitVec 64}
    {F : SepProp} (hm : m ⊨ Sv5 S r b ∗ F) : m ⊨ memRegion S 80 ∗ F := by
  unfold Sv5 at hm
  have a1 := sat_cells2_region (Satisfies.of_eq hm (by ac_rfl) : m ⊨ (S ↦₆₄ r 29#5) ∗
    ((S + 8#64) ↦₆₄ r 30#5) ∗ (((S + 16#64) ↦₆₄ r 25#5) ∗ ((S + 16#64 + 8#64) ↦₆₄ b) ∗
    ((S + 32#64) ↦₆₄ r 24#5) ∗ ((S + 32#64 + 8#64) ↦₆₄ r 23#5) ∗
    ((S + 48#64) ↦₆₄ r 22#5) ∗ ((S + 48#64 + 8#64) ↦₆₄ r 21#5) ∗
    ((S + 64#64) ↦₆₄ r 20#5) ∗ ((S + 64#64 + 8#64) ↦₆₄ r 19#5) ∗ F))
  have a2 := sat_cells2_region (Satisfies.of_eq a1 (by ac_rfl) : m ⊨ ((S + 16#64) ↦₆₄ r 25#5) ∗
    ((S + 16#64 + 8#64) ↦₆₄ b) ∗ (memRegion S 16 ∗
    ((S + 32#64) ↦₆₄ r 24#5) ∗ ((S + 32#64 + 8#64) ↦₆₄ r 23#5) ∗
    ((S + 48#64) ↦₆₄ r 22#5) ∗ ((S + 48#64 + 8#64) ↦₆₄ r 21#5) ∗
    ((S + 64#64) ↦₆₄ r 20#5) ∗ ((S + 64#64 + 8#64) ↦₆₄ r 19#5) ∗ F))
  have a3 := sat_cells2_region (Satisfies.of_eq a2 (by ac_rfl) : m ⊨ ((S + 32#64) ↦₆₄ r 24#5) ∗
    ((S + 32#64 + 8#64) ↦₆₄ r 23#5) ∗ (memRegion (S + 16#64) 16 ∗ memRegion S 16 ∗
    ((S + 48#64) ↦₆₄ r 22#5) ∗ ((S + 48#64 + 8#64) ↦₆₄ r 21#5) ∗
    ((S + 64#64) ↦₆₄ r 20#5) ∗ ((S + 64#64 + 8#64) ↦₆₄ r 19#5) ∗ F))
  have a4 := sat_cells2_region (Satisfies.of_eq a3 (by ac_rfl) : m ⊨ ((S + 48#64) ↦₆₄ r 22#5) ∗
    ((S + 48#64 + 8#64) ↦₆₄ r 21#5) ∗ (memRegion (S + 32#64) 16 ∗ memRegion (S + 16#64) 16 ∗
    memRegion S 16 ∗ ((S + 64#64) ↦₆₄ r 20#5) ∗ ((S + 64#64 + 8#64) ↦₆₄ r 19#5) ∗ F))
  have a5 := sat_cells2_region (Satisfies.of_eq a4 (by ac_rfl) : m ⊨ ((S + 64#64) ↦₆₄ r 20#5) ∗
    ((S + 64#64 + 8#64) ↦₆₄ r 19#5) ∗ (memRegion (S + 48#64) 16 ∗ memRegion (S + 32#64) 16 ∗
    memRegion (S + 16#64) 16 ∗ memRegion S 16 ∗ F))
  have b1 := sat_merge (a := S + 48#64) (b := S + 64#64) (n := 16) (k := 16) (by bv_omega) (by omega)
    (by omega) (Satisfies.of_eq a5 (by ac_rfl) : m ⊨ memRegion (S + 48#64) 16 ∗
      memRegion (S + 64#64) 16 ∗ (memRegion (S + 32#64) 16 ∗ memRegion (S + 16#64) 16 ∗
      memRegion S 16 ∗ F))
  have b2 := sat_merge (a := S + 32#64) (b := S + 48#64) (n := 16) (k := 32) (by bv_omega) (by omega)
    (by omega) (Satisfies.of_eq b1 (by ac_rfl) : m ⊨ memRegion (S + 32#64) 16 ∗
      memRegion (S + 48#64) (16 + 16) ∗ (memRegion (S + 16#64) 16 ∗ memRegion S 16 ∗ F))
  have b3 := sat_merge (a := S + 16#64) (b := S + 32#64) (n := 16) (k := 48) (by bv_omega) (by omega)
    (by omega) (Satisfies.of_eq b2 (by ac_rfl) : m ⊨ memRegion (S + 16#64) 16 ∗
      memRegion (S + 32#64) (16 + 32) ∗ (memRegion S 16 ∗ F))
  exact sat_merge (a := S) (b := S + 16#64) (n := 16) (k := 64) rfl (by omega) (by omega)
    (Satisfies.of_eq b3 (by ac_rfl) : m ⊨ memRegion S 16 ∗ memRegion (S + 16#64) (16 + 48) ∗ F)

/-- The frame of `GetAndRemoveSuffix` back together. -/
theorem suf_frame {m : Memory} {S sp : BitVec 64} {F : SepProp} (hS : S + 80#64 = sp)
    (hm : m ⊨ memRegion (S - 4096#64) 4096 ∗ memRegion S 80 ∗ F) :
    m ⊨ memRegion (sp - 4176#64) 4176 ∗ F := by
  have h := sat_merge (a := S - 4096#64) (b := S) (n := 4096) (k := 80) (by bv_omega) (by omega)
    (by omega) hm
  rw [show sp - 4176#64 = S - 4096#64 by rw [← hS]; bv_omega]
  exact h

/-- The epilogue of `GetAndRemoveSuffix`, indices 58–63. -/
theorem suf_epi (hP : bsslAeadLib.Placeable pl) {s1 : State} (hrun : s1.status = .Running)
    {m : Memory} (hC : (P pl ex).CodeLoaded m) {r r0 : BitVec 5 → BitVec 64} {S b : BitVec 64}
    {ps : PState} {v : BitVec 5 → BitVec 128} {F : SepProp} {Q : State → Prop}
    (hal : S &&& 0b1111#64 = 0#64) (hm : m ⊨ Sv5 S r0 b ∗ F)
    (hQ : ∀ r' : BitVec 5 → BitVec 64,
      (∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 26 → r' k = r0 k) →
      (∀ k : BitVec 5, (k.toNat < 19 ∨ 26 ≤ k.toNat) → k ≠ 29#5 → k ≠ 30#5 → r' k = r k) →
      r' 29#5 = r0 29#5 → r' 30#5 = r0 30#5 →
      Q (mkS s1 (r0 30#5) r' (S + 80#64) ps m v)) :
    Reach cpu (P pl ex) (St pl s1 9460 r S ps m v) Q := by
  unfold Sv5 at hm
  obtain ⟨x20, c20, x19, c19⟩ := pop2 (Satisfies.of_eq hm (by ac_rfl) : m ⊨ ((S + 64#64) ↦₆₄ r0 20#5) ∗
    ((S + 64#64 + 8#64) ↦₆₄ r0 19#5) ∗ ((S ↦₆₄ r0 29#5) ∗ ((S + 8#64) ↦₆₄ r0 30#5) ∗
    ((S + 16#64) ↦₆₄ r0 25#5) ∗ ((S + 16#64 + 8#64) ↦₆₄ b) ∗
    ((S + 32#64) ↦₆₄ r0 24#5) ∗ ((S + 32#64 + 8#64) ↦₆₄ r0 23#5) ∗
    ((S + 48#64) ↦₆₄ r0 22#5) ∗ ((S + 48#64 + 8#64) ↦₆₄ r0 21#5) ∗ F))
  obtain ⟨x22, c22, x21, c21⟩ := pop2 (Satisfies.of_eq hm (by ac_rfl) : m ⊨ ((S + 48#64) ↦₆₄ r0 22#5) ∗
    ((S + 48#64 + 8#64) ↦₆₄ r0 21#5) ∗ ((S ↦₆₄ r0 29#5) ∗ ((S + 8#64) ↦₆₄ r0 30#5) ∗
    ((S + 16#64) ↦₆₄ r0 25#5) ∗ ((S + 16#64 + 8#64) ↦₆₄ b) ∗
    ((S + 32#64) ↦₆₄ r0 24#5) ∗ ((S + 32#64 + 8#64) ↦₆₄ r0 23#5) ∗
    ((S + 64#64) ↦₆₄ r0 20#5) ∗ ((S + 64#64 + 8#64) ↦₆₄ r0 19#5) ∗ F))
  obtain ⟨x24, c24, x23, c23⟩ := pop2 (Satisfies.of_eq hm (by ac_rfl) : m ⊨ ((S + 32#64) ↦₆₄ r0 24#5) ∗
    ((S + 32#64 + 8#64) ↦₆₄ r0 23#5) ∗ ((S ↦₆₄ r0 29#5) ∗ ((S + 8#64) ↦₆₄ r0 30#5) ∗
    ((S + 16#64) ↦₆₄ r0 25#5) ∗ ((S + 16#64 + 8#64) ↦₆₄ b) ∗
    ((S + 48#64) ↦₆₄ r0 22#5) ∗ ((S + 48#64 + 8#64) ↦₆₄ r0 21#5) ∗
    ((S + 64#64) ↦₆₄ r0 20#5) ∗ ((S + 64#64 + 8#64) ↦₆₄ r0 19#5) ∗ F))
  obtain ⟨x29, c29, x30, c30⟩ := pop2 (Satisfies.of_eq hm (by ac_rfl) : m ⊨ (S ↦₆₄ r0 29#5) ∗
    ((S + 8#64) ↦₆₄ r0 30#5) ∗ (((S + 16#64) ↦₆₄ r0 25#5) ∗ ((S + 16#64 + 8#64) ↦₆₄ b) ∗
    ((S + 32#64) ↦₆₄ r0 24#5) ∗ ((S + 32#64 + 8#64) ↦₆₄ r0 23#5) ∗
    ((S + 48#64) ↦₆₄ r0 22#5) ∗ ((S + 48#64 + 8#64) ↦₆₄ r0 21#5) ∗
    ((S + 64#64) ↦₆₄ r0 20#5) ∗ ((S + 64#64 + 8#64) ↦₆₄ r0 19#5) ∗ F))
  have c25 := sat64_read (Satisfies.of_eq hm (by ac_rfl) : m ⊨ ((S + 16#64) ↦₆₄ r0 25#5) ∗
    ((S ↦₆₄ r0 29#5) ∗ ((S + 8#64) ↦₆₄ r0 30#5) ∗ ((S + 16#64 + 8#64) ↦₆₄ b) ∗
    ((S + 32#64) ↦₆₄ r0 24#5) ∗ ((S + 32#64 + 8#64) ↦₆₄ r0 23#5) ∗
    ((S + 48#64) ↦₆₄ r0 22#5) ∗ ((S + 48#64 + 8#64) ↦₆₄ r0 21#5) ∗
    ((S + 64#64) ↦₆₄ r0 20#5) ∗ ((S + 64#64 + 8#64) ↦₆₄ r0 19#5) ∗ F))
  refine go hP hrun hC sl_U 58 _ (by rfl)
    (ex_ldp64_sp 20#5 19#5 (by decide) (by decide) 0x40#64 hal c20 c19) ?_
  rw [A4, x20, x19]
  refine go hP hrun hC sl_U 59 _ (by rfl)
    (ex_ldp64_sp 22#5 21#5 (by decide) (by decide) 0x30#64 hal c22 c21) ?_
  rw [A4, x22, x21]
  refine go hP hrun hC sl_U 60 _ (by rfl) (ex_ldr64_sp 25#5 (by decide) 0x10#64 hal c25.2.1) ?_
  rw [A4, c25.1]
  refine go hP hrun hC sl_U 61 _ (by rfl)
    (ex_ldp64_sp 24#5 23#5 (by decide) (by decide) 0x20#64 hal c24 c23) ?_
  rw [A4, x24, x23]
  refine go hP hrun hC sl_U 62 _ (by rfl)
    (ex_ldp64_post_sp 29#5 30#5 (by decide) (by decide) 0x50#64 hal c29 c30) ?_
  rw [A4, x29, x30]
  refine go hP hrun hC sl_U 63 _ (by rfl) ex_ret ?_
  rw [upd_same]
  refine Reach.done (hQ _ ?_ ?_ (by simp) (by simp))
  · intro k a b
    have : k.toNat = 19 ∨ k.toNat = 20 ∨ k.toNat = 21 ∨ k.toNat = 22 ∨ k.toNat = 23 ∨
      k.toNat = 24 ∨ k.toNat = 25 := by omega
    rcases this with h | h | h | h | h | h | h
    · obtain rfl : k = 19#5 := BitVec.eq_of_toNat_eq (by simpa using h)
      simp
    · obtain rfl : k = 20#5 := BitVec.eq_of_toNat_eq (by simpa using h)
      simp
    · obtain rfl : k = 21#5 := BitVec.eq_of_toNat_eq (by simpa using h)
      simp
    · obtain rfl : k = 22#5 := BitVec.eq_of_toNat_eq (by simpa using h)
      simp
    · obtain rfl : k = 23#5 := BitVec.eq_of_toNat_eq (by simpa using h)
      simp
    · obtain rfl : k = 24#5 := BitVec.eq_of_toNat_eq (by simpa using h)
      simp
    · obtain rfl : k = 25#5 := BitVec.eq_of_toNat_eq (by simpa using h)
      simp
  · intro k a b c
    simp only [upd_apply, ne_lit k 19 (by omega), ne_lit k 20 (by omega), ne_lit k 21 (by omega),
      ne_lit k 22 (by omega), ne_lit k 23 (by omega), ne_lit k 24 (by omega),
      ne_lit k 25 (by omega), b, c, if_false]

end ChachaPolyPubfam.Open.PartG
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartG
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw ChachaPolyPubfam.Open.PartE
/-! # Part G: `GetAndRemoveSuffix`, facts about the records by index -/
/-- The lengths while the records after `c` have been emptied. -/
def lensUpto (es : List Seg) (c : Nat) : List Nat :=
  (lensOf es).take (c + 1) ++ List.replicate (es.length - (c + 1)) 0

theorem lensOf_length (es : List Seg) : (lensOf es).length = es.length := by simp [lensOf]

theorem lensUpto_eq (es : List Seg) (c : Nat) (hc : c < es.length) :
    lensUpto es c = lensOf (es.take c) ++ es[c].x.length :: List.replicate (es.length - (c + 1)) 0 := by
  unfold lensUpto
  rw [List.take_succ_eq_append_getElem (by rw [lensOf_length]; exact hc)]
  simp [lensOf, List.map_take]

theorem lensUpto_length (es : List Seg) (c : Nat) (hc : c < es.length) :
    (lensUpto es c).length = es.length := by
  rw [lensUpto_eq es c hc]; simp [lensOf]; omega

theorem set_mid {α : Type} (A Z : List α) (x v : α) : (A ++ x :: Z).set A.length v = A ++ v :: Z := by
  induction A with
  | nil => rfl
  | cons a A ih => simp only [List.cons_append, List.length_cons, List.set_cons_succ, ih]

theorem get_mid {α : Type} (A Z : List α) (x : α) (h : A.length < (A ++ x :: Z).length) :
    (A ++ x :: Z)[A.length] = x := by
  simp

theorem lensUpto_get (es : List Seg) (c : Nat) (hc : c < es.length)
    (h : c < (lensUpto es c).length) : (lensUpto es c)[c] = es[c].x.length := by
  have e := lensUpto_eq es c hc
  have hl : (lensOf (es.take c)).length = c := by simp [lensOf]; omega
  simp only [e]
  have := get_mid (lensOf (es.take c)) (List.replicate (es.length - (c + 1)) 0) es[c].x.length
    (by rw [← e, hl]; exact h)
  simp only [hl] at this
  exact this

theorem lensUpto_set (es : List Seg) (c : Nat) (hc : c < es.length) (v : Nat) :
    (lensUpto es c).set c v = lensOf (es.take c) ++ v :: List.replicate (es.length - (c + 1)) 0 := by
  rw [lensUpto_eq es c hc]
  have hl : (lensOf (es.take c)).length = c := by simp [lensOf]; omega
  have := set_mid (lensOf (es.take c)) (List.replicate (es.length - (c + 1)) 0) es[c].x.length v
  rw [hl] at this
  exact this

theorem lensUpto_set0 (es : List Seg) (c : Nat) (hc : c + 1 < es.length) :
    (lensUpto es (c + 1)).set (c + 1) 0 = lensUpto es c := by
  rw [lensUpto_set es (c + 1) hc, lensUpto_eq es c (by omega)]
  have e : es.take (c + 1) = es.take c ++ [es[c]] := List.take_succ_eq_append_getElem (by omega)
  rw [e]
  have e2 : es.length - (c + 1) = (es.length - (c + 1 + 1)) + 1 := by omega
  rw [e2, List.replicate_succ, lensOf_append, List.append_assoc]
  rfl

theorem lensUpto_all (es : List Seg) (j : Nat) (hj : j < es.length)
    (hz : ∀ i (hi : i < es.length), j < i → es[i].x = []) : lensUpto es j = lensOf es := by
  unfold lensUpto
  conv_rhs => rw [← List.take_append_drop (j + 1) (lensOf es)]
  congr 1
  apply List.ext_getElem
  · simp [lensOf]
  · intro i h1 h2
    simp only [List.getElem_replicate, List.getElem_drop, lensOf, List.getElem_map]
    rw [hz (j + 1 + i) (by simp [lensOf] at h2; omega) (by omega)]
    rfl

theorem segAll_drop_cons (es : List Seg) (c : Nat) (hc : c < es.length) :
    segAll (es.drop c) = es[c].x ++ segAll (es.drop (c + 1)) := by
  rw [List.drop_eq_getElem_cons hc]; simp only [segAll, List.flatMap_cons]

theorem es_split (es : List Seg) (c : Nat) (hc : c < es.length) :
    es = es.take c ++ es[c] :: es.drop (c + 1) := by
  rw [← List.drop_eq_getElem_cons hc, List.take_append_drop]

theorem segIn_split (es : List Seg) (c : Nat) (hc : c < es.length) :
    segIn es = segIn (es.take c) ∗ bytesIn es[c].ro es[c].inp es[c].x ∗ segIn (es.drop (c + 1)) := by
  conv_lhs => rw [es_split es c hc]
  rw [segIn_append, show es[c] :: es.drop (c + 1) = [es[c]] ++ es.drop (c + 1) from rfl, segIn_append,
    segIn_one]

theorem all_len_split (es : List Seg) (c : Nat) (hc : c < es.length) :
    (segAll es).length = (lensOf (es.take c)).sum + es[c].x.length + (segAll (es.drop (c + 1))).length := by
  conv_lhs => rw [es_split es c hc]
  rw [segAll_append, List.length_append, segAll_len (es.take c)]
  simp only [segAll, List.flatMap_cons, List.length_append]; omega

theorem lastIn_at (es : List Seg) (j : Nat) (hj : j < es.length) (hne : es[j].x ≠ [])
    (hz : ∀ i (hi : i < es.length), j < i → es[i].x = []) : lastIn es = some es[j] := by
  have e1 : es = es.take (j + 1) ++ es.drop (j + 1) := (List.take_append_drop _ _).symm
  have e2 : es.take (j + 1) = es.take j ++ [es[j]] := List.take_succ_eq_append_getElem hj
  conv_lhs => rw [e1]
  rw [lastIn_append_empty, e2, lastIn_snoc, if_neg hne]
  intro z hz'
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz'
  rw [List.getElem_drop]
  exact hz _ _ (by omega)

theorem sufPtr_of_noCopy (es : List Seg) (tl : Nat) (out : BitVec 64) (h : noCopy es tl = false) :
    sufPtr es tl out = out := by
  unfold noCopy at h; unfold sufPtr
  rcases hl : lastIn es with _ | e
  · rfl
  · rw [hl] at h
    simp only [decide_eq_false_iff_not] at h
    simp [h]

/-- With the bytes after `c` copied, the remaining lengths are those `cutLens` gives. -/
theorem cut_final (es : List Seg) (c : Nat) (hc : c < es.length) (rem tl : Nat)
    (hr : rem ≤ es[c].x.length) (ht : rem + (segAll (es.drop (c + 1))).length = tl) :
    (lensUpto es c).set c (es[c].x.length - rem) = cutLens (lensOf es) ((segAll es).length - tl) := by
  rw [lensUpto_set es c hc, all_len_split es c hc]
  have e : (lensOf (es.take c)).sum + es[c].x.length + (segAll (es.drop (c + 1))).length - tl =
      (lensOf (es.take c)).sum + (es[c].x.length - rem) := by omega
  rw [e]
  have hL : lensOf es = lensOf (es.take c) ++ es[c].x.length :: lensOf (es.drop (c + 1)) := by
    conv_lhs => rw [es_split es c hc]
    rw [lensOf_append]; rfl
  rw [hL, cutLens_mid]
  simp [lensOf]

end ChachaPolyPubfam.Open.PartG
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartG
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw ChachaPolyPubfam.Open.PartE VerifiedLibraries.Musl
variable {cpu : V2.Cpu} {ex : String → Option (State → State)}
/-! # Part G: `GetAndRemoveSuffix`, the exits (indices 20–22 and 56–57) and the two postconditions -/
theorem segAll_nil_of (es : List Seg) (c : Nat)
    (hz : ∀ i (hi : i < es.length), c < i → es[i].x = []) : segAll (es.drop (c + 1)) = [] := by
  unfold segAll
  rw [List.flatMap_eq_nil_iff]
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  rw [List.getElem_drop]
  exact hz _ _ (by omega)

/-- The tag bytes, for the record `c` holding the first of the last `tl` bytes. -/
theorem tag_eq (es : List Seg) (c : Nat) (hc : c < es.length) (rem tl : Nat)
    (hr : rem ≤ es[c].x.length) (ht : rem + (segAll (es.drop (c + 1))).length = tl) :
    (segAll es).drop ((segAll es).length - tl) =
      es[c].x.drop (es[c].x.length - rem) ++ segAll (es.drop (c + 1)) := by
  have hlen := all_len_split es c hc
  have hes := es_split es c hc
  generalize es.take c = P' at hes hlen
  generalize es.drop (c + 1) = Z at hes hlen ht ⊢
  generalize es[c] = e at hes hlen hr ⊢
  subst hes
  rw [hlen, show (lensOf P').sum + e.x.length + (segAll Z).length - tl =
    (lensOf P').sum + (e.x.length - rem) by omega, show P' ++ e :: Z = P' ++ [e] ++ Z by simp]
  exact segAll_drop P' Z e e.x.length rem rfl hr

/-- The postcondition with no tag. -/
theorem null_post {env : LibEnv} {es : List Seg} {tl : Nat} {s0 sf : State} {M : Memory} {R : SepProp}
    {ls : List Nat} {res out iv : BitVec 64} (e8 : s0.readReg64 .x8 = res) (e0 : s0.readReg64 .x0 = out)
    (e2 : s0.readReg64 .x2 = iv) (hlt : (segAll es).length < tl) (hls : es.length = ls.length)
    (hM : M ⊨ memRegion res 16 ∗ ((res + 16#64) ↦ₛ [0#8]) ∗ (iv ↦ₛ recs es ls) ∗ memRegion out tl ∗
      memRegion (res + 17#64) 7 ∗ segIn es ∗ memRegion (s0.sp - 4176#64) 4176 ∗ Lent env.pl ∗ R) :
    M ⊨ (sufSpec cpu env).post (es, tl) s0 sf ∗ Lent env.pl ∗ R := by
  have h1 := sat_sep_mono (Satisfies.of_eq hM (by ac_rfl) : M ⊨ (iv ↦ₛ recs es ls) ∗
    (memRegion res 16 ∗ ((res + 16#64) ↦ₛ [0#8]) ∗ memRegion out tl ∗
      memRegion (res + 17#64) 7 ∗ segIn es ∗ memRegion (s0.sp - 4176#64) 4176 ∗ Lent env.pl ∗ R))
    (bytes_entails_memRegion iv (recs es ls))
  rw [recs_len es ls hls] at h1
  simp only [sufSpec, frame, stackFrame, if_pos hlt, e8, e0, e2]
  exact Satisfies.of_eq h1 (by ac_rfl)

/-- The postcondition with a tag. -/
theorem tag_post {env : LibEnv} {es : List Seg} {tl : Nat} {s0 sf : State} {M : Memory} {R : SepProp}
    {res out iv : BitVec 64} (e8 : s0.readReg64 .x8 = res) (e0 : s0.readReg64 .x0 = out)
    (e2 : s0.readReg64 .x2 = iv) (hge : ¬ (segAll es).length < tl)
    (hM : M ⊨ (iv ↦ₛ recs es (cutLens (lensOf es) ((segAll es).length - tl))) ∗
      (res ↦₆₄ sufPtr es tl out) ∗ ((res + 8#64) ↦₆₄ BitVec.ofNat 64 tl) ∗
      ((res + 16#64) ↦ₛ [1#8]) ∗ memRegion (res + 17#64) 7 ∗
      (if noCopy es tl then memRegion out tl else (out ↦ₛ (segAll es).drop ((segAll es).length - tl))) ∗
      segIn es ∗ memRegion (s0.sp - 4176#64) 4176 ∗ Lent env.pl ∗ R) :
    M ⊨ (sufSpec cpu env).post (es, tl) s0 sf ∗ Lent env.pl ∗ R := by
  simp only [sufSpec, frame, stackFrame, if_neg hge, e8, e0, e2]
  exact Satisfies.of_eq hM (by ac_rfl)

/-- Index 57: store the engaged byte; the epilogue; the return. -/
theorem suf_fin {env : LibEnv} (hE : EnvOk cpu env ex) {s0 s1 : State} (hrun : s1.status = .Running)
    {m : Memory} (hC : (P env.pl ex).CodeLoaded m) {x : List Seg × Nat} {R X : SepProp}
    {r : BitVec 5 → BitVec 64} {S b res : BitVec 64} {ps : PState} {v : BitVec 5 → BitVec 128}
    {old f : BitVec 8}
    (hS : S + 80#64 = s0.sp) (halS : S &&& 0b1111#64 = 0#64) (hv : VK v s0.vregs.regs)
    (hk : ∀ k : BitVec 5, 26 ≤ k.toNat → k.toNat < 29 → r k = s0.regs.regs k)
    (h19 : r 19#5 = res) (h8 : (r 8#5).truncate 8 = f)
    (hm : m ⊨ Sv5 S s0.regs.regs b ∗ ((res + 16#64) ↦ₛ [old]) ∗ X ∗ memRegion (S - 4096#64) 4096 ∗
      Lent env.pl ∗ R)
    (hX : ∀ (M : Memory) (sf : State), M ⊨ ((res + 16#64) ↦ₛ [f]) ∗ X ∗
      memRegion (s0.sp - 4176#64) 4176 ∗ Lent env.pl ∗ R →
      M ⊨ (sufSpec cpu env).post x s0 sf ∗ Lent env.pl ∗ R) :
    Reach cpu (P env.pl ex) (St env.pl s1 9456 r S ps m v) (Outcome env.pl (sufSpec cpu env) x R s0) := by
  have hP := placeable hE
  have b1 := byte_rw (Satisfies.of_eq hm (by ac_rfl) : m ⊨ ((res + 16#64) ↦ₛ [old]) ∗
    (Sv5 S s0.regs.regs b ∗ X ∗ memRegion (S - 4096#64) 4096 ∗ Lent env.pl ∗ R)) f
  refine goC hP hrun hC sl_U 57 _ (by rfl) (ex_strb_off 8#5 19#5 (by decide) (by decide) 16#64
    (by rw [h19]; exact b1.1)) (fun hC1 => ?_)
  rw [A4]
  rw [h19, h8] at hC1 ⊢
  have n1 := b1.2.2.2
  generalize m.write8 (res + 16#64) f = M1 at n1 hC1 ⊢
  refine suf_epi hP hrun hC1 halS (r0 := s0.regs.regs) (b := b)
    (Satisfies.of_eq n1 (by ac_rfl) : M1 ⊨ Sv5 S s0.regs.regs b ∗ (((res + 16#64) ↦ₛ [f]) ∗ X ∗
      memRegion (S - 4096#64) 4096 ∗ Lent env.pl ∗ R)) ?_
  intro r' q1 q2 q29 q30
  refine outcome_of_done (done_of_mkS hrun rfl (by rw [hS]) ?_ hv ?_)
  · intro k a c
    by_cases c26 : k.toNat < 26
    · exact q1 k a c26
    by_cases c29 : k = 29#5
    · subst c29; exact q29
    have : k.toNat ≠ 29 := fun e => c29 (BitVec.eq_of_toNat_eq (by simpa using e))
    rw [q2 k (Or.inr (by omega)) c29 (ne_lit k 30 (by omega))]
    exact hk k (by omega) (by omega)
  · have mm := sv5_region (Satisfies.of_eq n1 (by ac_rfl) : M1 ⊨ Sv5 S s0.regs.regs b ∗
      (memRegion (S - 4096#64) 4096 ∗ ((res + 16#64) ↦ₛ [f]) ∗ X ∗ Lent env.pl ∗ R))
    have mm2 := suf_frame hS (Satisfies.of_eq mm (by ac_rfl) : M1 ⊨ memRegion (S - 4096#64) 4096 ∗
      memRegion S 80 ∗ (((res + 16#64) ↦ₛ [f]) ∗ X ∗ Lent env.pl ∗ R))
    exact hX _ _ (Satisfies.of_eq mm2 (by ac_rfl))

/-- Index 56: `w8 := 1`, then index 57. -/
theorem suf_one {env : LibEnv} (hE : EnvOk cpu env ex) {s0 s1 : State} (hrun : s1.status = .Running)
    {m : Memory} (hC : (P env.pl ex).CodeLoaded m) {x : List Seg × Nat} {R X : SepProp}
    {r : BitVec 5 → BitVec 64} {S b res : BitVec 64} {ps : PState} {v : BitVec 5 → BitVec 128}
    {old : BitVec 8}
    (hS : S + 80#64 = s0.sp) (halS : S &&& 0b1111#64 = 0#64) (hv : VK v s0.vregs.regs)
    (hk : ∀ k : BitVec 5, 26 ≤ k.toNat → k.toNat < 29 → r k = s0.regs.regs k)
    (h19 : r 19#5 = res)
    (hm : m ⊨ Sv5 S s0.regs.regs b ∗ ((res + 16#64) ↦ₛ [old]) ∗ X ∗ memRegion (S - 4096#64) 4096 ∗
      Lent env.pl ∗ R)
    (hX : ∀ (M : Memory) (sf : State), M ⊨ ((res + 16#64) ↦ₛ [1#8]) ∗ X ∗
      memRegion (s0.sp - 4176#64) 4176 ∗ Lent env.pl ∗ R →
      M ⊨ (sufSpec cpu env).post x s0 sf ∗ Lent env.pl ∗ R) :
    Reach cpu (P env.pl ex) (St env.pl s1 9452 r S ps m v) (Outcome env.pl (sufSpec cpu env) x R s0) := by
  have hP := placeable hE
  refine go hP hrun hC sl_U 56 _ (by rfl) (ex_movz32 8#5 (by decide) 0x0001#16) ?_
  rw [A4]
  refine suf_fin hE hrun hC hS halS hv (fun k a c => ?_) (by simp [h19]) (by simp) hm hX
  simp only [upd_apply, ne_lit k 8 (by omega), if_false]; exact hk k a c

/-- Indices 20–22: no tag (`w8 := 0`, clear the first result byte), then index 57. -/
theorem suf_null {env : LibEnv} (hE : EnvOk cpu env ex) {s0 s1 : State} (hrun : s1.status = .Running)
    {m : Memory} (hC : (P env.pl ex).CodeLoaded m) {x : List Seg × Nat} {R X : SepProp}
    {r : BitVec 5 → BitVec 64} {S b res : BitVec 64} {ps : PState} {v : BitVec 5 → BitVec 128}
    {old : BitVec 8}
    (hS : S + 80#64 = s0.sp) (halS : S &&& 0b1111#64 = 0#64) (hv : VK v s0.vregs.regs)
    (hk : ∀ k : BitVec 5, 26 ≤ k.toNat → k.toNat < 29 → r k = s0.regs.regs k)
    (h19 : r 19#5 = res)
    (hm : m ⊨ Sv5 S s0.regs.regs b ∗ memRegion res 16 ∗ ((res + 16#64) ↦ₛ [old]) ∗ X ∗
      memRegion (S - 4096#64) 4096 ∗ Lent env.pl ∗ R)
    (hX : ∀ (M : Memory) (sf : State), M ⊨ memRegion res 16 ∗ ((res + 16#64) ↦ₛ [0#8]) ∗ X ∗
      memRegion (s0.sp - 4176#64) 4176 ∗ Lent env.pl ∗ R →
      M ⊨ (sufSpec cpu env).post x s0 sf ∗ Lent env.pl ∗ R) :
    Reach cpu (P env.pl ex) (St env.pl s1 9308 r S ps m v) (Outcome env.pl (sufSpec cpu env) x R s0) := by
  have hP := placeable hE
  refine go hP hrun hC sl_U 20 _ (by rfl) (ex_mov_wzr 8#5 (by decide)) ?_
  rw [A4]
  have h1 := sat_split (a := res) 1 15 (by omega) (Satisfies.of_eq hm (by ac_rfl) :
    m ⊨ memRegion res (1 + 15) ∗ (Sv5 S s0.regs.regs b ∗ ((res + 16#64) ↦ₛ [old]) ∗ X ∗
      memRegion (S - 4096#64) 4096 ∗ Lent env.pl ∗ R))
  obtain ⟨bs, hbl, h2⟩ := sat_region_bytes (by omega) h1
  obtain ⟨b0, rfl⟩ : ∃ b0, bs = [b0] := by
    match bs, hbl with
    | [b0], _ => exact ⟨b0, rfl⟩
  have b1 := byte_rw h2 0#8
  have k19 : upd r 8#5 0#64 19#5 = res := by simp [h19]
  refine goC hP hrun hC sl_U 21 _ (by rfl) (ex_strb_xzr_gpr 19#5 (by decide) 0#64
    (by rw [k19, BitVec.add_zero]; exact b1.1)) (fun hC1 => ?_)
  rw [A4]
  rw [k19, BitVec.add_zero] at hC1 ⊢
  have n1 := sat_sep_mono b1.2.2.2 (bytes_entails_memRegion res [0#8])
  have n2 := sat_merge (a := res) (b := res + BitVec.ofNat 64 1) (n := 1) (k := 15)
    (F := Sv5 S s0.regs.regs b ∗ ((res + 16#64) ↦ₛ [old]) ∗ X ∗ memRegion (S - 4096#64) 4096 ∗
      Lent env.pl ∗ R) rfl (by omega) (by omega) (Satisfies.of_eq n1 (by simp only [List.length_singleton]))
  generalize m.write8 res 0#8 = M1 at n2 hC1 ⊢
  refine go hP hrun hC1 sl_U 22 _ (by rfl) (ex_b _) ?_
  rw [Abr env.pl 9316 9456 _ (by decide)]
  refine suf_fin hE hrun hC1 hS halS hv (X := memRegion res 16 ∗ X) (fun k a c => ?_) k19 (by simp; rfl)
    (Satisfies.of_eq n2 (by ac_rfl)) (fun M sf hM => hX M sf (Satisfies.of_eq hM (by ac_rfl)))
  simp only [upd_apply, ne_lit k 8 (by omega), if_false]; exact hk k a c

/-! # Part G: `GetAndRemoveSuffix`, the tag inside the last input (indices 41–45) and the last
copy (indices 46–55) -/
theorem addr_m8 (iv : BitVec 64) (c : Nat) :
    iv + BitVec.ofNat 64 (24 * c + 16) + 0xfffffffffffffff8#64 = iv + BitVec.ofNat 64 (24 * c + 8) := by
  bv_omega

theorem addr_p8 (iv : BitVec 64) (c : Nat) :
    iv + BitVec.ofNat 64 (24 * c + 8) + 8#64 = iv + BitVec.ofNat 64 (24 * c + 16) := by
  bv_omega

theorem addr_m24 (iv : BitVec 64) (c : Nat) :
    iv + BitVec.ofNat 64 (24 * (c + 1) + 16) + 0xffffffffffffffe8#64 = iv + BitVec.ofNat 64 (24 * c + 16) := by
  bv_omega

theorem sub_ofNat (a b : Nat) (h : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64), Nat.mod_eq_of_lt (by omega : a - b < 2 ^ 64)]
  omega

theorem add_sub_ofNat (x : BitVec 64) (a b : Nat) (h : b ≤ a) (ha : a < 2 ^ 64) :
    x + BitVec.ofNat 64 a - BitVec.ofNat 64 b = x + BitVec.ofNat 64 (a - b) := by
  rw [← sub_ofNat a b h ha]; simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem ofNat_ne0 (a : Nat) (h0 : 0 < a) (ha : a < 2 ^ 64) : BitVec.ofNat 64 a ≠ 0#64 := by
  intro e
  have := congrArg BitVec.toNat e
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha] at this
  simp at this; omega

theorem len_lt (es : List Seg) (c : Nat) (hc : c < es.length) (hall : (segAll es).length < 2 ^ 64) :
    es[c].x.length < 2 ^ 64 := by
  have := all_len_split es c hc; omega

/-- Indices 41–45: the last `tl` bytes all lie in record `c`'s input: shorten it, return a pointer
into it. -/
theorem suf_nocopy {env : LibEnv} (hE : EnvOk cpu env ex) {s0 s1 : State} (hrun : s1.status = .Running)
    {m : Memory} (hC : (P env.pl ex).CodeLoaded m) {es : List Seg} {tl c : Nat} {R : SepProp}
    {r : BitVec 5 → BitVec 64} {S b res out iv a0 a1 : BitVec 64} {ps : PState}
    {v : BitVec 5 → BitVec 128} {old : BitVec 8}
    (hS : S + 80#64 = s0.sp) (halS : S &&& 0b1111#64 = 0#64) (hv : VK v s0.vregs.regs)
    (hk : ∀ k : BitVec 5, 26 ≤ k.toNat → k.toNat < 29 → r k = s0.regs.regs k)
    (e8 : s0.readReg64 .x8 = res) (e0 : s0.readReg64 .x0 = out) (e2 : s0.readReg64 .x2 = iv)
    (hc : c < es.length) (htl0 : 0 < tl) (hL : tl ≤ es[c].x.length)
    (hz : ∀ i (hi : i < es.length), c < i → es[i].x = []) (hall : (segAll es).length < 2 ^ 64)
    (h19 : r 19#5 = res) (h20 : r 20#5 = BitVec.ofNat 64 tl)
    (h8 : r 8#5 = BitVec.ofNat 64 (es[c].x.length - tl))
    (h24 : r 24#5 = iv + BitVec.ofNat 64 (24 * c + 16))
    (hm : m ⊨ Sv5 S s0.regs.regs b ∗ ((res + 16#64) ↦ₛ [old]) ∗ ((iv ↦ₛ recs es (lensOf es)) ∗
      (res ↦₆₄ a0) ∗ ((res + 8#64) ↦₆₄ a1) ∗ memRegion (res + 17#64) 7 ∗ memRegion out tl ∗ segIn es) ∗
      memRegion (S - 4096#64) 4096 ∗ Lent env.pl ∗ R) :
    Reach cpu (P env.pl ex) (St env.pl s1 9392 r S ps m v)
      (Outcome env.pl (sufSpec cpu env) (es, tl) R s0) := by
  have hP := placeable hE
  have hlen := all_len_split es c hc
  have hLt := len_lt es c hc hall
  have hn : es.length = (lensOf es).length := (lensOf_length es).symm
  have hm1 : m ⊨ (iv ↦ₛ recs es (lensOf es)) ∗ ((res ↦₆₄ a0) ∗ ((res + 8#64) ↦₆₄ a1) ∗
      (Sv5 S s0.regs.regs b ∗ ((res + 16#64) ↦ₛ [old]) ∗ (memRegion (res + 17#64) 7 ∗
        memRegion out tl ∗ segIn es) ∗ memRegion (S - 4096#64) 4096 ∗ Lent env.pl ∗ R)) :=
    Satisfies.of_eq hm (by ac_rfl)
  have rd := recs_read (readable_of_rw hm1) hn c hc
  -- 41: ldur x9, [x24, #-8]
  have a8 : r 24#5 + 0xfffffffffffffff8#64 = iv + BitVec.ofNat 64 (24 * c + 8) := by
    rw [h24]; exact addr_m8 iv c
  refine go hP hrun hC sl_U 41 _ (by rfl) (ex_ldur64 9#5 24#5 (by decide) (by decide)
    0xfffffffffffffff8#64 (by rw [a8]; exact rd.1.1)) ?_
  rw [A4, a8, rd.1.2]
  -- 42: str x8, [x24]
  have w := sat_write64' hm1 (24 * c + 16) (by rw [recs_len es _ hn]; omega)
    (BitVec.ofNat 64 (es[c].x.length - tl))
  have k24 : upd r 9#5 es[c].inp 24#5 + 0#64 = iv + BitVec.ofNat 64 (24 * c + 16) := by
    simp [h24]
  refine goC hP hrun hC sl_U 42 _ (by rfl) (ex_str64_gpr 8#5 24#5 (by decide) (by decide) 0#64
    (by rw [k24]; exact w.1)) (fun hC1 => ?_)
  rw [A4]
  have k8 : upd r 9#5 es[c].inp 8#5 = BitVec.ofNat 64 (es[c].x.length - tl) := by simp [h8]
  rw [k24, k8] at hC1 ⊢
  have n1 := w.2
  rw [recs_set es (lensOf es) c _ hn hc (by omega)] at n1
  generalize m.write64 (iv + BitVec.ofNat 64 (24 * c + 16)) (BitVec.ofNat 64 (es[c].x.length - tl)) = M1
    at n1 hC1 ⊢
  -- 43: add x8, x9, x8
  refine go hP hrun hC1 sl_U 43 _ (by rfl) (ex_add_shift0 8#5 9#5 8#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  -- 44: stp x8, x20, [x19]
  obtain ⟨w1, w2, n2⟩ := stp_sat (x := es[c].inp + BitVec.ofNat 64 (es[c].x.length - tl))
    (y := BitVec.ofNat 64 tl) (Satisfies.of_eq n1 (by ac_rfl) : M1 ⊨ (res ↦₆₄ a0) ∗
      ((res + 8#64) ↦₆₄ a1) ∗ ((iv ↦ₛ recs es ((lensOf es).set c (es[c].x.length - tl))) ∗
      Sv5 S s0.regs.regs b ∗ ((res + 16#64) ↦ₛ [old]) ∗ (memRegion (res + 17#64) 7 ∗
        memRegion out tl ∗ segIn es) ∗ memRegion (S - 4096#64) 4096 ∗ Lent env.pl ∗ R))
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, ↓reduceIte, h8]
  refine goC hP hrun hC1 sl_U 44 _ (by rfl) (ex_stp64_gpr 8#5 20#5 19#5 (by decide) (by decide)
    (by decide) 0#64
    (by simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte, h19, BitVec.add_zero]; exact w1)
    (by simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte, h19, BitVec.add_zero]; exact w2))
    (fun hC2 => ?_)
  rw [A4]
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, ↓reduceIte, h19, h20, BitVec.add_zero]
    at hC2 ⊢
  generalize (M1.write64 res (es[c].inp + BitVec.ofNat 64 (es[c].x.length - tl))).write64
    (res + 8#64) (BitVec.ofNat 64 tl) = M2 at n2 hC2 ⊢
  -- 45: b
  refine go hP hrun hC2 sl_U 45 _ (by rfl) (ex_b _) ?_
  rw [Abr env.pl 9408 9452 _ (by decide)]
  have hlast : lastIn es = some es[c] :=
    lastIn_at es c hc (by intro h; rw [h] at hL; simp at hL; omega) hz
  have hcut : (lensOf es).set c (es[c].x.length - tl) = cutLens (lensOf es) ((segAll es).length - tl) := by
    have := cut_final es c hc tl tl hL (by rw [segAll_nil_of es c hz]; simp)
    rwa [lensUpto_all es c hc hz] at this
  have hptr : sufPtr es tl out = es[c].inp + BitVec.ofNat 64 (es[c].x.length - tl) := by
    unfold sufPtr; rw [hlast]; simp [hL]
  have hnc : noCopy es tl = true := by unfold noCopy; rw [hlast]; simp [hL]
  have hge : ¬ (segAll es).length < tl := by omega
  refine suf_one hE hrun hC2 hS halS hv (fun k a c' => ?_) (by simp [h19])
    (Satisfies.of_eq n2 (by ac_rfl) : M2 ⊨ Sv5 S s0.regs.regs b ∗ ((res + 16#64) ↦ₛ [old]) ∗
      ((res ↦₆₄ (es[c].inp + BitVec.ofNat 64 (es[c].x.length - tl))) ∗
        ((res + 8#64) ↦₆₄ BitVec.ofNat 64 tl) ∗
        (iv ↦ₛ recs es ((lensOf es).set c (es[c].x.length - tl))) ∗ memRegion (res + 17#64) 7 ∗
        memRegion out tl ∗ segIn es) ∗ memRegion (S - 4096#64) 4096 ∗ Lent env.pl ∗ R) ?_
  · simp only [upd_apply, ne_lit k 8 (by omega), ne_lit k 9 (by omega), if_false]; exact hk k a c'
  · intro M sf hM
    refine tag_post e8 e0 e2 hge ?_
    rw [← hcut, hptr, hnc, if_pos rfl]
    exact Satisfies.of_eq hM (by ac_rfl)

/-- Indices 46–55: the remaining `rem ≤ L` tag bytes are the end of record `c`'s input: copy them
to the front of `out`, shorten the record, return `out`. -/
theorem suf_final {env : LibEnv} (hE : EnvOk cpu env ex) {s0 s1 : State} (hrun : s1.status = .Running)
    {m : Memory} (hC : (P env.pl ex).CodeLoaded m) {es : List Seg} {tl c rem : Nat} {R : SepProp}
    {r : BitVec 5 → BitVec 64} {S b res out iv a0 a1 : BitVec 64} {ps : PState}
    {v : BitVec 5 → BitVec 128} {old : BitVec 8}
    (hS : S + 80#64 = s0.sp) (halS : S &&& 0b1111#64 = 0#64) (hv : VK v s0.vregs.regs)
    (hk : ∀ k : BitVec 5, 26 ≤ k.toNat → k.toNat < 29 → r k = s0.regs.regs k)
    (e8 : s0.readReg64 .x8 = res) (e0 : s0.readReg64 .x0 = out) (e2 : s0.readReg64 .x2 = iv)
    (hc : c < es.length) (hr0 : 0 < rem) (hrL : rem ≤ es[c].x.length)
    (ht : rem + (segAll (es.drop (c + 1))).length = tl) (hNC : noCopy es tl = false)
    (hall : (segAll es).length < 2 ^ 64)
    (h1 : r 1#5 = es[c].inp) (h2 : r 2#5 = BitVec.ofNat 64 es[c].x.length)
    (h19 : r 19#5 = res) (h20 : r 20#5 = BitVec.ofNat 64 tl) (h21 : r 21#5 = out)
    (h23 : r 23#5 = BitVec.ofNat 64 rem) (h24 : r 24#5 = iv + BitVec.ofNat 64 (24 * c + 16))
    (hm : m ⊨ Sv5 S s0.regs.regs b ∗ ((res + 16#64) ↦ₛ [old]) ∗ ((iv ↦ₛ recs es (lensUpto es c)) ∗
      (res ↦₆₄ a0) ∗ ((res + 8#64) ↦₆₄ a1) ∗ memRegion (res + 17#64) 7 ∗ memRegion out rem ∗
      ((out + BitVec.ofNat 64 rem) ↦ₛ segAll (es.drop (c + 1))) ∗ segIn es) ∗
      memRegion (S - 4096#64) 4096 ∗ Lent env.pl ∗ R) :
    Reach cpu (P env.pl ex) (St env.pl s1 9412 r S ps m v)
      (Outcome env.pl (sufSpec cpu env) (es, tl) R s0) := by
  have hP := placeable hE
  have hlen := all_len_split es c hc
  have hLt := len_lt es c hc hall
  have hn : es.length = (lensUpto es c).length := (lensUpto_length es c hc).symm
  -- 46: cbz x23
  refine go hP hrun hC sl_U 46 _ (by rfl) (ex_cbz 23#5 (by decide) _) ?_
  rw [if_neg (by rw [h23]; exact ofNat_ne0 rem hr0 (by omega)), A4]
  -- 47–50
  refine go hP hrun hC sl_U 47 _ (by rfl) (ex_add_shift0 8#5 1#5 2#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC sl_U 48 _ (by rfl) (ex_mov 0#5 21#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC sl_U 49 _ (by rfl) (ex_mov 2#5 23#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC sl_U 50 _ (by rfl) (ex_sub_shift0 1#5 8#5 23#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  -- 51: bl memmove(out, inp + (L - rem), rem)
  refine go_hook hP hrun hC sl_U 51 9432 "memmove" (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_
  rw [segIn_split es c hc, bytesIn_split' es[c].ro es[c].inp es[c].x (es[c].x.length - rem) (by omega)] at hm
  have hdl : (es[c].x.drop (es[c].x.length - rem)).length = rem := by
    rw [List.length_drop]; omega
  refine call_memmove hE es[c].ro out (es[c].inp + BitVec.ofNat 64 (es[c].x.length - rem))
    (es[c].x.drop (es[c].x.length - rem))
    ((iv ↦ₛ recs es (lensUpto es c)) ∗ (res ↦₆₄ a0) ∗ ((res + 8#64) ↦₆₄ a1) ∗ Sv5 S s0.regs.regs b ∗
      ((res + 16#64) ↦ₛ [old]) ∗ memRegion (res + 17#64) 7 ∗
      ((out + BitVec.ofNat 64 rem) ↦ₛ segAll (es.drop (c + 1))) ∗ segIn (es.take c) ∗
      bytesIn es[c].ro es[c].inp (es[c].x.take (es[c].x.length - rem)) ∗ segIn (es.drop (c + 1)) ∗
      Lent env.pl ∗ R)
    hrun halS hC (by simp [h21]) (by simp [h1, h2, h23]; exact add_sub_ofNat _ _ _ (by omega) hLt)
    (by rw [hdl]; simp [h23]) (Satisfies.of_eq hm (by rw [hdl]; ac_rfl)) ?_
  intro sf hret hmf
  refine Reach.congr (mkS_of_ret hret (pc := A env.pl 9436) (by simp)) ?_
  have kk : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 29 → sf.regs.regs k = r k := by
    intro k a c'
    rw [hret.kept k a (by omega)]
    simp only [upd_apply, ne_lit k 30 (by omega), ne_lit k 0 (by omega), ne_lit k 1 (by omega),
      ne_lit k 2 (by omega), ne_lit k 8 (by omega), if_false]
  have k19 := (kk 19#5 (by decide) (by decide)).trans h19
  have k20 := (kk 20#5 (by decide) (by decide)).trans h20
  have k21 := (kk 21#5 (by decide) (by decide)).trans h21
  have k23 := (kk 23#5 (by decide) (by decide)).trans h23
  have k24 := (kk 24#5 (by decide) (by decide)).trans h24
  have hv' := VK.trans (VK.of_ret hret) hv
  -- 52: ldr x2, [x24]
  have hm2 : sf.mem ⊨ (res ↦₆₄ a0) ∗ ((res + 8#64) ↦₆₄ a1) ∗ ((iv ↦ₛ recs es (lensUpto es c)) ∗
      (Sv5 S s0.regs.regs b ∗ ((res + 16#64) ↦ₛ [old]) ∗ (memRegion (res + 17#64) 7 ∗
      (out ↦ₛ es[c].x.drop (es[c].x.length - rem)) ∗
      ((out + BitVec.ofNat 64 rem) ↦ₛ segAll (es.drop (c + 1))) ∗ segIn (es.take c) ∗
      bytesIn es[c].ro es[c].inp (es[c].x.take (es[c].x.length - rem)) ∗
      bytesIn es[c].ro (es[c].inp + BitVec.ofNat 64 (es[c].x.length - rem))
        (es[c].x.drop (es[c].x.length - rem)) ∗ segIn (es.drop (c + 1))) ∗
      memRegion (S - 4096#64) 4096 ∗ Lent env.pl ∗ R)) := Satisfies.of_eq hmf (by ac_rfl)
  have rd := recs_read (readable_of_rw (Satisfies.of_eq hm2 (by ac_rfl) : sf.mem ⊨
    (iv ↦ₛ recs es (lensUpto es c)) ∗ ((res ↦₆₄ a0) ∗ ((res + 8#64) ↦₆₄ a1) ∗
      (Sv5 S s0.regs.regs b ∗ ((res + 16#64) ↦ₛ [old]) ∗ (memRegion (res + 17#64) 7 ∗
      (out ↦ₛ es[c].x.drop (es[c].x.length - rem)) ∗
      ((out + BitVec.ofNat 64 rem) ↦ₛ segAll (es.drop (c + 1))) ∗ segIn (es.take c) ∗
      bytesIn es[c].ro es[c].inp (es[c].x.take (es[c].x.length - rem)) ∗
      bytesIn es[c].ro (es[c].inp + BitVec.ofNat 64 (es[c].x.length - rem))
        (es[c].x.drop (es[c].x.length - rem)) ∗ segIn (es.drop (c + 1))) ∗
      memRegion (S - 4096#64) 4096 ∗ Lent env.pl ∗ R)))) hn c hc
  have g24 : sf.regs.regs 24#5 + 0#64 = iv + BitVec.ofNat 64 (24 * c + 16) := by rw [k24, BitVec.add_zero]
  refine go hP hret.running hret.code sl_U 52 _ (by rfl) (ex_ldr64_gpr 2#5 24#5 (by decide) (by decide)
    0#64 (by rw [g24]; exact rd.2.1)) ?_
  rw [A4, g24, rd.2.2, lensUpto_get es c hc]
  -- 53: sub x8, x2, x23
  refine go hP hret.running hret.code sl_U 53 _ (by rfl)
    (ex_sub_shift0 8#5 2#5 23#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, ↓reduceIte, k23]
  rw [sub_ofNat _ _ hrL hLt]
  -- 54: stp x21, x20, [x19]
  obtain ⟨w1, w2, n2⟩ := stp_sat (x := out) (y := BitVec.ofNat 64 tl) hm2
  refine goC hP hret.running hret.code sl_U 54 _ (by rfl) (ex_stp64_gpr 21#5 20#5 19#5 (by decide)
    (by decide) (by decide) 0#64
    (by simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte, k19, BitVec.add_zero]; exact w1)
    (by simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte, k19, BitVec.add_zero]; exact w2))
    (fun hC2 => ?_)
  rw [A4]
  simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte, k19, k20, k21, BitVec.add_zero] at hC2 ⊢
  generalize (sf.mem.write64 res out).write64 (res + 8#64) (BitVec.ofNat 64 tl) = M2 at n2 hC2 ⊢
  -- 55: str x8, [x24]
  have n2' : M2 ⊨ (iv ↦ₛ recs es (lensUpto es c)) ∗ ((res ↦₆₄ out) ∗
      ((res + 8#64) ↦₆₄ BitVec.ofNat 64 tl) ∗ (Sv5 S s0.regs.regs b ∗ ((res + 16#64) ↦ₛ [old]) ∗
      (memRegion (res + 17#64) 7 ∗
      (out ↦ₛ es[c].x.drop (es[c].x.length - rem)) ∗
      ((out + BitVec.ofNat 64 rem) ↦ₛ segAll (es.drop (c + 1))) ∗ segIn (es.take c) ∗
      bytesIn es[c].ro es[c].inp (es[c].x.take (es[c].x.length - rem)) ∗
      bytesIn es[c].ro (es[c].inp + BitVec.ofNat 64 (es[c].x.length - rem))
        (es[c].x.drop (es[c].x.length - rem)) ∗ segIn (es.drop (c + 1))) ∗
      memRegion (S - 4096#64) 4096 ∗ Lent env.pl ∗ R)) := Satisfies.of_eq n2 (by ac_rfl)
  have w3 := sat_write64' n2' (24 * c + 16) (by rw [recs_len es _ hn]; omega)
    (BitVec.ofNat 64 (es[c].x.length - rem))
  refine goC hP hret.running hC2 sl_U 55 _ (by rfl) (ex_str64_gpr 8#5 24#5 (by decide) (by decide) 0#64
    (by simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte, k24, BitVec.add_zero]; exact w3.1))
    (fun hC3 => ?_)
  rw [A4]
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, ↓reduceIte, k24, BitVec.add_zero] at hC3 ⊢
  have n3 := w3.2
  rw [recs_set es (lensUpto es c) c _ hn hc (by omega)] at n3
  generalize M2.write64 (iv + BitVec.ofNat 64 (24 * c + 16)) (BitVec.ofNat 64 (es[c].x.length - rem)) = M3
    at n3 hC3 ⊢
  have hge : ¬ (segAll es).length < tl := by omega
  refine suf_one hE hret.running hC3 hS halS hv' (fun k a c' => ?_) (by simp [k19])
    (Satisfies.of_eq n3 (by ac_rfl) : M3 ⊨ Sv5 S s0.regs.regs b ∗ ((res + 16#64) ↦ₛ [old]) ∗
      ((iv ↦ₛ recs es ((lensUpto es c).set c (es[c].x.length - rem))) ∗ (res ↦₆₄ out) ∗
      ((res + 8#64) ↦₆₄ BitVec.ofNat 64 tl) ∗ memRegion (res + 17#64) 7 ∗
      (out ↦ₛ es[c].x.drop (es[c].x.length - rem)) ∗
      ((out + BitVec.ofNat 64 rem) ↦ₛ segAll (es.drop (c + 1))) ∗ segIn (es.take c) ∗
      bytesIn es[c].ro es[c].inp (es[c].x.take (es[c].x.length - rem)) ∗
      bytesIn es[c].ro (es[c].inp + BitVec.ofNat 64 (es[c].x.length - rem))
        (es[c].x.drop (es[c].x.length - rem)) ∗ segIn (es.drop (c + 1))) ∗
      memRegion (S - 4096#64) 4096 ∗ Lent env.pl ∗ R) ?_
  · simp only [upd_apply, ne_lit k 8 (by omega), ne_lit k 2 (by omega), if_false]
    rw [kk k (by omega) c']; exact hk k a c'
  · intro M sf' hM
    refine tag_post e8 e0 e2 hge ?_
    rw [← cut_final es c hc rem tl hrL ht, sufPtr_of_noCopy es tl out hNC, hNC, if_neg Bool.false_ne_true,
      tag_eq es c hc rem tl hrL ht, pointsToBytes_append, hdl, segIn_split es c hc,
      bytesIn_split' es[c].ro es[c].inp es[c].x (es[c].x.length - rem) (by omega)]
    exact Satisfies.of_eq hM (by ac_rfl)

/-! # Part G: `GetAndRemoveSuffix`, the copy loop (indices 29–40) -/
/-- The copy loop's head (index 33) at record `c`: `rem` tag bytes still to find, the later ones
already copied to `out + rem`, the later records emptied. -/
def LoopOK (cpu : V2.Cpu) (env : LibEnv) (ex : String → Option (State → State)) (s0 : State)
    (es : List Seg) (tl : Nat) (R : SepProp) (S b res out iv a0 a1 : BitVec 64) (old : BitVec 8)
    (c : Nat) : Prop :=
  ∀ (s1 : State) (m : Memory) (r : BitVec 5 → BitVec 64) (ps : PState) (v : BitVec 5 → BitVec 128)
    (rem : Nat), s1.status = .Running → (P env.pl ex).CodeLoaded m → VK v s0.vregs.regs →
    (∀ k : BitVec 5, 26 ≤ k.toNat → k.toNat < 29 → r k = s0.regs.regs k) →
    0 < rem → rem + (segAll (es.drop (c + 1))).length = tl →
    r 19#5 = res → r 20#5 = BitVec.ofNat 64 tl → r 21#5 = out → r 22#5 = BitVec.ofNat 64 (c + 1) →
    r 23#5 = BitVec.ofNat 64 rem → r 24#5 = iv + BitVec.ofNat 64 (24 * c + 16) →
    (m ⊨ Sv5 S s0.regs.regs b ∗ ((res + 16#64) ↦ₛ [old]) ∗ ((iv ↦ₛ recs es (lensUpto es c)) ∗
      (res ↦₆₄ a0) ∗ ((res + 8#64) ↦₆₄ a1) ∗ memRegion (res + 17#64) 7 ∗ memRegion out rem ∗
      ((out + BitVec.ofNat 64 rem) ↦ₛ segAll (es.drop (c + 1))) ∗ segIn es) ∗
      memRegion (S - 4096#64) 4096 ∗ Lent env.pl ∗ R) →
    Reach cpu (P env.pl ex) (St env.pl s1 9360 r S ps m v)
      (Outcome env.pl (sufSpec cpu env) (es, tl) R s0)

theorem segAll_nil_all (es : List Seg) (h : ∀ i (hi : i < es.length), es[i].x = []) : segAll es = [] := by
  unfold segAll
  rw [List.flatMap_eq_nil_iff]
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  exact h i hi

theorem ofNat_eq_one (c : Nat) (hc : c + 1 < 2 ^ 64) :
    (BitVec.ofNat 64 (c + 1) = (0x001#12 : BitVec 12).zeroExtend 64) ↔ c = 0 := by
  constructor
  · intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc] at this
    simp at this; omega
  · rintro rfl; decide

/-- Indices 29–32: record `c` done (`rem` bytes left): empty it, on to record `c - 1`, or no tag when
`c = 0`. -/
theorem suf_next {env : LibEnv} (hE : EnvOk cpu env ex) {s0 s1 : State} (hrun : s1.status = .Running)
    {m : Memory} (hC : (P env.pl ex).CodeLoaded m) {es : List Seg} {tl c rem : Nat} {R : SepProp}
    {r : BitVec 5 → BitVec 64} {S b res out iv a0 a1 : BitVec 64} {ps : PState}
    {v : BitVec 5 → BitVec 128} {old : BitVec 8}
    (hS : S + 80#64 = s0.sp) (halS : S &&& 0b1111#64 = 0#64) (hv : VK v s0.vregs.regs)
    (hk : ∀ k : BitVec 5, 26 ≤ k.toNat → k.toNat < 29 → r k = s0.regs.regs k)
    (e8 : s0.readReg64 .x8 = res) (e0 : s0.readReg64 .x0 = out) (e2 : s0.readReg64 .x2 = iv)
    (hc : c < es.length) (h24n : 24 * es.length < 2 ^ 64) (hall : (segAll es).length < 2 ^ 64)
    (hr0 : 0 < rem) (ht : rem + (segAll (es.drop c)).length = tl) (htl : tl ≤ 64)
    (hnext : ∀ c', c = c' + 1 → LoopOK cpu env ex s0 es tl R S b res out iv a0 a1 old c')
    (h19 : r 19#5 = res) (h20 : r 20#5 = BitVec.ofNat 64 tl) (h21 : r 21#5 = out)
    (h22 : r 22#5 = BitVec.ofNat 64 (c + 1)) (h24 : r 24#5 = iv + BitVec.ofNat 64 (24 * c + 16))
    (h25 : r 25#5 = BitVec.ofNat 64 rem)
    (hm : m ⊨ Sv5 S s0.regs.regs b ∗ ((res + 16#64) ↦ₛ [old]) ∗ ((iv ↦ₛ recs es (lensUpto es c)) ∗
      (res ↦₆₄ a0) ∗ ((res + 8#64) ↦₆₄ a1) ∗ memRegion (res + 17#64) 7 ∗ memRegion out rem ∗
      ((out + BitVec.ofNat 64 rem) ↦ₛ segAll (es.drop c)) ∗ segIn es) ∗
      memRegion (S - 4096#64) 4096 ∗ Lent env.pl ∗ R) :
    Reach cpu (P env.pl ex) (St env.pl s1 9344 r S ps m v)
      (Outcome env.pl (sufSpec cpu env) (es, tl) R s0) := by
  have hP := placeable hE
  have hn : es.length = (lensUpto es c).length := (lensUpto_length es c hc).symm
  -- 29: subs x22, x22, #1
  refine go hP hrun hC sl_U 29 _ (by rfl) (ex_subs_imm 22#5 22#5 (by decide) (by decide) 0x001#12) ?_
  rw [A4]
  -- 30: mov x23, x25
  refine go hP hrun hC sl_U 30 _ (by rfl) (ex_mov 23#5 25#5 (by decide) (by decide)) ?_
  rw [A4]
  -- 31: str xzr, [x24], #-24
  have hm1 : m ⊨ (iv ↦ₛ recs es (lensUpto es c)) ∗ (Sv5 S s0.regs.regs b ∗ ((res + 16#64) ↦ₛ [old]) ∗
      ((res ↦₆₄ a0) ∗ ((res + 8#64) ↦₆₄ a1) ∗ memRegion (res + 17#64) 7 ∗ memRegion out rem ∗
      ((out + BitVec.ofNat 64 rem) ↦ₛ segAll (es.drop c)) ∗ segIn es) ∗
      memRegion (S - 4096#64) 4096 ∗ Lent env.pl ∗ R) := Satisfies.of_eq hm (by ac_rfl)
  have w := sat_write64' hm1 (24 * c + 16) (by rw [recs_len es _ hn]; omega) 0#64
  refine goC hP hrun hC sl_U 31 _ (by rfl) (ex_str_xzr_post 24#5 (by decide) 0xffffffffffffffe8#64
    (by simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte, h24]; exact w.1)) (fun hC1 => ?_)
  rw [A4]
  simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte, h24, h22] at hC1 ⊢
  have n1 := w.2
  rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, recs_set es (lensUpto es c) c 0 hn hc (by omega)]
    at n1
  generalize m.write64 (iv + BitVec.ofNat 64 (24 * c + 16)) 0#64 = M1 at n1 hC1 ⊢
  -- 32: b.eq
  refine go hP hrun hC1 sl_U 32 _ (by rfl) (ex_bcond .EQ _) ?_
  rw [eq_sub]
  have hk1 : ∀ k : BitVec 5, 26 ≤ k.toNat → k.toNat < 29 →
      upd (upd (upd r 22#5 (BitVec.ofNat 64 (c + 1) - (0x001#12 : BitVec 12).zeroExtend 64)) 23#5 (r 25#5))
        24#5 (iv + BitVec.ofNat 64 (24 * c + 16) + 0xffffffffffffffe8#64) k = s0.regs.regs k := by
    intro k a c'
    simp only [upd_apply, ne_lit k 22 (by omega), ne_lit k 23 (by omega), ne_lit k 24 (by omega), if_false]
    exact hk k a c'
  rcases Nat.eq_zero_or_pos c with rfl | hpos
  · -- no tag
    rw [if_pos (by simp only [decide_eq_true_eq]; exact (ofNat_eq_one 0 (by omega)).mpr rfl),
      Abr env.pl 9356 9308 _ (by decide)]
    have hlt : (segAll es).length < tl := by
      rw [List.drop_zero] at ht; omega
    have c1 := sat_cells2_region (Satisfies.of_eq n1 (by ac_rfl) : M1 ⊨ (res ↦₆₄ a0) ∗
      ((res + 8#64) ↦₆₄ a1) ∗ ((iv ↦ₛ recs es ((lensUpto es 0).set 0 0)) ∗ Sv5 S s0.regs.regs b ∗
      ((res + 16#64) ↦ₛ [old]) ∗ memRegion (res + 17#64) 7 ∗ memRegion out rem ∗
      ((out + BitVec.ofNat 64 rem) ↦ₛ segAll (es.drop 0)) ∗ segIn es ∗
      memRegion (S - 4096#64) 4096 ∗ Lent env.pl ∗ R))
    have c2 := sat_sep_mono (Satisfies.of_eq c1 (by ac_rfl) : M1 ⊨
      ((out + BitVec.ofNat 64 rem) ↦ₛ segAll (es.drop 0)) ∗ (memRegion out rem ∗ memRegion res 16 ∗
      (iv ↦ₛ recs es ((lensUpto es 0).set 0 0)) ∗ Sv5 S s0.regs.regs b ∗
      ((res + 16#64) ↦ₛ [old]) ∗ memRegion (res + 17#64) 7 ∗ segIn es ∗
      memRegion (S - 4096#64) 4096 ∗ Lent env.pl ∗ R))
      (bytes_entails_memRegion _ _)
    have c3 := sat_merge (a := out) (b := out + BitVec.ofNat 64 rem) rfl (by omega) (by omega)
      (Satisfies.of_eq c2 (by ac_rfl) : M1 ⊨ memRegion out rem ∗
        memRegion (out + BitVec.ofNat 64 rem) (segAll (es.drop 0)).length ∗ (memRegion res 16 ∗
      (iv ↦ₛ recs es ((lensUpto es 0).set 0 0)) ∗ Sv5 S s0.regs.regs b ∗
      ((res + 16#64) ↦ₛ [old]) ∗ memRegion (res + 17#64) 7 ∗ segIn es ∗
      memRegion (S - 4096#64) 4096 ∗ Lent env.pl ∗ R))
    rw [ht] at c3
    refine suf_null hE hrun hC1 hS halS hv hk1 (res := res) (by simp [h19])
      (X := (iv ↦ₛ recs es ((lensUpto es 0).set 0 0)) ∗ memRegion out tl ∗ memRegion (res + 17#64) 7 ∗
        segIn es) (Satisfies.of_eq c3 (by ac_rfl)) ?_
    intro M sf hM
    exact null_post (ls := (lensUpto es 0).set 0 0) e8 e0 e2 hlt (by rw [List.length_set]; exact hn) (Satisfies.of_eq hM (by ac_rfl))
  · -- on to record c - 1
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    rw [if_neg (by simp only [decide_eq_true_eq]; intro e; exact absurd ((ofNat_eq_one _ (by omega)).mp e) (by omega)), A4]
    rw [lensUpto_set0 es c' hc] at n1
    refine hnext c' rfl _ _ _ _ _ rem hrun hC1 hv hk1 hr0 ht (by simp [h19]) (by simp [h20])
      (by simp [h21]) (by simp; rw [sub_ofNat _ _ (by omega) (by omega)]; rfl) (by simp [h25])
      (by simp; exact addr_m24 iv c') (Satisfies.of_eq n1 (by ac_rfl))

/-! # Part G: `GetAndRemoveSuffix`, the copy loop's body (indices 33–40) and the loop -/
theorem add_ofNat_sub (x : BitVec 64) (a b : Nat) (h : b ≤ a) :
    x + BitVec.ofNat 64 (a - b) + BitVec.ofNat 64 b = x + BitVec.ofNat 64 a := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.sub_add_cancel h]

/-- Indices 33–40: record `c` (length `L`) at the loop head: the tag ends in it (`rem ≤ L`, to
`suf_final`), or it is copied whole to `out + (rem - L)` and the loop goes on (`suf_next`). -/
theorem suf_body {env : LibEnv} (hE : EnvOk cpu env ex) {s0 : State} {es : List Seg} {tl c : Nat}
    {R : SepProp} {S b res out iv a0 a1 : BitVec 64} {old : BitVec 8}
    (hS : S + 80#64 = s0.sp) (halS : S &&& 0b1111#64 = 0#64)
    (e8 : s0.readReg64 .x8 = res) (e0 : s0.readReg64 .x0 = out) (e2 : s0.readReg64 .x2 = iv)
    (hc : c < es.length) (h24n : 24 * es.length < 2 ^ 64) (hall : (segAll es).length < 2 ^ 64)
    (htl : tl ≤ 64) (hNC : noCopy es tl = false)
    (hnext : ∀ c', c = c' + 1 → LoopOK cpu env ex s0 es tl R S b res out iv a0 a1 old c') :
    LoopOK cpu env ex s0 es tl R S b res out iv a0 a1 old c := by
  intro s1 m r ps v rem hrun hC hv hk hr0 ht h19 h20 h21 h22 h23 h24 hm
  have hP := placeable hE
  have hlen := all_len_split es c hc
  have hLt := len_lt es c hc hall
  have hn : es.length = (lensUpto es c).length := (lensUpto_length es c hc).symm
  have hm1 : m ⊨ (iv ↦ₛ recs es (lensUpto es c)) ∗ (Sv5 S s0.regs.regs b ∗ ((res + 16#64) ↦ₛ [old]) ∗
      ((res ↦₆₄ a0) ∗ ((res + 8#64) ↦₆₄ a1) ∗ memRegion (res + 17#64) 7 ∗ memRegion out rem ∗
      ((out + BitVec.ofNat 64 rem) ↦ₛ segAll (es.drop (c + 1))) ∗ segIn es) ∗
      memRegion (S - 4096#64) 4096 ∗ Lent env.pl ∗ R) := Satisfies.of_eq hm (by ac_rfl)
  have rd := recs_read (readable_of_rw hm1) hn c hc
  have a8 : r 24#5 + 0xfffffffffffffff8#64 = iv + BitVec.ofNat 64 (24 * c + 8) := by
    rw [h24]; exact addr_m8 iv c
  have a16 := addr_p8 iv c
  -- 33: ldp x1, x2, [x24, #-8]
  refine go hP hrun hC sl_U 33 _ (by rfl) (ex_ldp64_gpr 1#5 2#5 24#5 (by decide) (by decide) (by decide)
    0xfffffffffffffff8#64 (by rw [a8]; exact rd.1.1) (by rw [a8, a16]; exact rd.2.1)) ?_
  rw [A4, a8, a16, rd.1.2, rd.2.2, lensUpto_get es c hc]
  -- 34: subs x25, x23, x2
  refine go hP hrun hC sl_U 34 _ (by rfl) (ex_subs_shift0 25#5 23#5 2#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  -- 35: b.ls
  refine go hP hrun hC sl_U 35 _ (by rfl) (ex_bcond .LS _) ?_
  rw [ls_sub]
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, ↓reduceIte, h23]
  have tr : (BitVec.ofNat 64 rem).toNat = rem := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have tL : (BitVec.ofNat 64 es[c].x.length).toNat = es[c].x.length := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hLt
  rw [tr, tL]
  have hk' : ∀ k : BitVec 5, 26 ≤ k.toNat → k.toNat < 29 →
      upd (upd (upd r 1#5 es[c].inp) 2#5 (BitVec.ofNat 64 es[c].x.length)) 25#5
        (BitVec.ofNat 64 rem - BitVec.ofNat 64 es[c].x.length) k = s0.regs.regs k := by
    intro k a c'
    simp only [upd_apply, ne_lit k 1 (by omega), ne_lit k 2 (by omega), ne_lit k 25 (by omega), if_false]
    exact hk k a c'
  by_cases hle : rem ≤ es[c].x.length
  · rw [if_pos (by simpa using hle), Abr env.pl 9368 9412 _ (by decide)]
    exact suf_final hE hrun hC hS halS hv hk' e8 e0 e2 hc hr0 hle ht hNC hall (by simp) (by simp)
      (by simp [h19]) (by simp [h20]) (by simp [h21]) (by simp [h23]) (by simp [h24]) hm
  rw [if_neg (by simpa using hle), A4]
  -- 36: cbz x2
  refine go hP hrun hC sl_U 36 _ (by rfl) (ex_cbz 2#5 (by decide) _) ?_
  by_cases hL0 : es[c].x.length = 0
  · have hx : es[c].x = [] := List.eq_nil_of_length_eq_zero hL0
    have e : segAll (es.drop c) = segAll (es.drop (c + 1)) := by
      rw [segAll_drop_cons es c hc, hx, List.nil_append]
    rw [if_pos (by simp [hL0]), Abr env.pl 9372 9344 _ (by decide)]
    exact suf_next hE hrun hC hS halS hv hk' e8 e0 e2 hc h24n hall hr0 (by rw [e]; exact ht) htl hnext
      (rem := rem) (by simp [h19]) (by simp [h20]) (by simp [h21]) (by simp [h22]) (by simp [h24])
      (by simp [hL0]) (by rw [e]; exact hm)
  rw [if_neg (by simp only [upd_apply, BitVec.reduceEq, ↓reduceIte]; exact ofNat_ne0 _ (by omega) hLt), A4]
  have hle' : es[c].x.length ≤ rem := by omega
  -- 37: add x8, x21, x23; 38: sub x0, x8, x2
  refine go hP hrun hC sl_U 37 _ (by rfl) (ex_add_shift0 8#5 21#5 23#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC sl_U 38 _ (by rfl) (ex_sub_shift0 0#5 8#5 2#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  -- 39: bl memmove(out + (rem - L), inp, L)
  refine go_hook hP hrun hC sl_U 39 9384 "memmove" (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_
  rw [segIn_split es c hc] at hm
  have hsp := sat_split (a := out) (rem - es[c].x.length) es[c].x.length (by omega)
    (Satisfies.of_eq hm (by rw [Nat.sub_add_cancel hle']; ac_rfl) : m ⊨
      memRegion out (rem - es[c].x.length + es[c].x.length) ∗ ((iv ↦ₛ recs es (lensUpto es c)) ∗
      (res ↦₆₄ a0) ∗ ((res + 8#64) ↦₆₄ a1) ∗ Sv5 S s0.regs.regs b ∗ ((res + 16#64) ↦ₛ [old]) ∗
      memRegion (res + 17#64) 7 ∗ ((out + BitVec.ofNat 64 rem) ↦ₛ segAll (es.drop (c + 1))) ∗
      segIn (es.take c) ∗ bytesIn es[c].ro es[c].inp es[c].x ∗ segIn (es.drop (c + 1)) ∗
      memRegion (S - 4096#64) 4096 ∗ Lent env.pl ∗ R))
  refine call_memmove hE es[c].ro (out + BitVec.ofNat 64 (rem - es[c].x.length)) es[c].inp es[c].x
    ((iv ↦ₛ recs es (lensUpto es c)) ∗ (res ↦₆₄ a0) ∗ ((res + 8#64) ↦₆₄ a1) ∗ Sv5 S s0.regs.regs b ∗
      ((res + 16#64) ↦ₛ [old]) ∗ memRegion (res + 17#64) 7 ∗ memRegion out (rem - es[c].x.length) ∗
      ((out + BitVec.ofNat 64 rem) ↦ₛ segAll (es.drop (c + 1))) ∗ segIn (es.take c) ∗
      segIn (es.drop (c + 1)) ∗ Lent env.pl ∗ R)
    hrun halS hC (by simp [h21, h23]; exact add_sub_ofNat _ _ _ hle' (by omega)) (by simp) (by simp)
    (Satisfies.of_eq hsp (by ac_rfl)) ?_
  intro sf hret hmf
  refine Reach.congr (mkS_of_ret hret (pc := A env.pl 9388) (by simp)) ?_
  have kk : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 29 → k ≠ 25#5 → sf.regs.regs k = r k := by
    intro k a c' d
    rw [hret.kept k a (by omega)]
    simp only [upd_apply, ne_lit k 30 (by omega), ne_lit k 0 (by omega), ne_lit k 1 (by omega),
      ne_lit k 2 (by omega), ne_lit k 8 (by omega), d, if_false]
  have k25 : sf.regs.regs 25#5 = BitVec.ofNat 64 (rem - es[c].x.length) := by
    rw [hret.kept 25#5 (by decide) (by decide)]
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false, ↓reduceIte]
    exact sub_ofNat _ _ hle' (by omega)
  -- 40: b
  refine go hP hret.running hret.code sl_U 40 _ (by rfl) (ex_b _) ?_
  rw [Abr env.pl 9388 9344 _ (by decide)]
  refine suf_next hE hret.running hret.code hS halS (VK.trans (VK.of_ret hret) hv)
    (fun k a c' => (kk k (by omega) c' (by intro h; subst h; simp at a)).trans (hk k a c')) e8 e0 e2 hc
    h24n hall (rem := rem - es[c].x.length) (by omega) ?_ htl hnext
    ((kk 19#5 (by decide) (by decide) (by decide)).trans h19)
    ((kk 20#5 (by decide) (by decide) (by decide)).trans h20)
    ((kk 21#5 (by decide) (by decide) (by decide)).trans h21)
    ((kk 22#5 (by decide) (by decide) (by decide)).trans h22)
    ((kk 24#5 (by decide) (by decide) (by decide)).trans h24) k25 ?_
  · rw [segAll_drop_cons es c hc, List.length_append]; omega
  · rw [segAll_drop_cons es c hc, pointsToBytes_append, add_ofNat_sub out rem _ hle', segIn_split es c hc]
    exact Satisfies.of_eq hmf (by ac_rfl)

/-- The copy loop, by induction on the record. -/
theorem suf_loop {env : LibEnv} (hE : EnvOk cpu env ex) {s0 : State} {es : List Seg} {tl : Nat}
    {R : SepProp} {S b res out iv a0 a1 : BitVec 64} {old : BitVec 8}
    (hS : S + 80#64 = s0.sp) (halS : S &&& 0b1111#64 = 0#64)
    (e8 : s0.readReg64 .x8 = res) (e0 : s0.readReg64 .x0 = out) (e2 : s0.readReg64 .x2 = iv)
    (h24n : 24 * es.length < 2 ^ 64) (hall : (segAll es).length < 2 ^ 64)
    (htl : tl ≤ 64) (hNC : noCopy es tl = false) :
    ∀ c, c < es.length → LoopOK cpu env ex s0 es tl R S b res out iv a0 a1 old c := by
  intro c
  induction c with
  | zero =>
    intro hc
    exact suf_body hE hS halS e8 e0 e2 hc h24n hall htl hNC (fun c' h => absurd h (by omega))
  | succ c ih =>
    intro hc
    refine suf_body hE hS halS e8 e0 e2 hc h24n hall htl hNC (fun c' h => ?_)
    obtain rfl : c' = c := by omega
    exact ih (by omega)

/-! # Part G: `GetAndRemoveSuffix`, the last nonempty record (indices 25–28) and the backward scan
for it (indices 15–19) -/
/-- Indices 25–28: record `c` is the last nonempty one: the tag lies in it (`suf_nocopy`) or the
copy loop starts with `rem = tl`. -/
theorem suf_found {env : LibEnv} (hE : EnvOk cpu env ex) {s0 s1 : State} (hrun : s1.status = .Running)
    {m : Memory} (hC : (P env.pl ex).CodeLoaded m) {es : List Seg} {tl c : Nat} {R : SepProp}
    {r : BitVec 5 → BitVec 64} {S b res out iv a0 a1 : BitVec 64} {ps : PState}
    {v : BitVec 5 → BitVec 128} {old : BitVec 8}
    (hS : S + 80#64 = s0.sp) (halS : S &&& 0b1111#64 = 0#64) (hv : VK v s0.vregs.regs)
    (hk : ∀ k : BitVec 5, 26 ≤ k.toNat → k.toNat < 29 → r k = s0.regs.regs k)
    (e8 : s0.readReg64 .x8 = res) (e0 : s0.readReg64 .x0 = out) (e2 : s0.readReg64 .x2 = iv)
    (hc : c < es.length) (htl0 : 0 < tl) (htl : tl ≤ 64) (hL0 : es[c].x.length ≠ 0)
    (hz : ∀ i (hi : i < es.length), c < i → es[i].x = []) (hall : (segAll es).length < 2 ^ 64)
    (h24n : 24 * es.length < 2 ^ 64)
    (h8 : r 8#5 = BitVec.ofNat 64 es[c].x.length)
    (h19 : r 19#5 = res) (h20 : r 20#5 = BitVec.ofNat 64 tl) (h21 : r 21#5 = out)
    (h22 : r 22#5 = BitVec.ofNat 64 (c + 1)) (h24 : r 24#5 = iv + BitVec.ofNat 64 (24 * c + 16))
    (hm : m ⊨ Sv5 S s0.regs.regs b ∗ ((res + 16#64) ↦ₛ [old]) ∗ ((iv ↦ₛ recs es (lensOf es)) ∗
      (res ↦₆₄ a0) ∗ ((res + 8#64) ↦₆₄ a1) ∗ memRegion (res + 17#64) 7 ∗ memRegion out tl ∗ segIn es) ∗
      memRegion (S - 4096#64) 4096 ∗ Lent env.pl ∗ R) :
    Reach cpu (P env.pl ex) (St env.pl s1 9328 r S ps m v)
      (Outcome env.pl (sufSpec cpu env) (es, tl) R s0) := by
  have hP := placeable hE
  have hLt := len_lt es c hc hall
  -- 25: subs x8, x8, x20
  refine go hP hrun hC sl_U 25 _ (by rfl) (ex_subs_shift0 8#5 8#5 20#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  -- 26: b.cs
  refine go hP hrun hC sl_U 26 _ (by rfl) (ex_bcond .CS _) ?_
  rw [cs_sub, h8, h20, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt,
    Nat.mod_eq_of_lt (by omega : tl < 2 ^ 64)]
  have hk' : ∀ (w : BitVec 64) (k : BitVec 5), 26 ≤ k.toNat → k.toNat < 29 → upd r 8#5 w k = s0.regs.regs k := by
    intro w k a c'
    simp only [upd_apply, ne_lit k 8 (by omega), if_false]; exact hk k a c'
  by_cases hle : tl ≤ es[c].x.length
  · rw [if_pos (by simpa using hle), Abr env.pl 9332 9392 _ (by decide)]
    exact suf_nocopy hE hrun hC hS halS hv (hk' _) e8 e0 e2 hc htl0 hle hz hall (by simp [h19]) (by simp [h20])
      (by simp; exact sub_ofNat _ _ hle hLt) (by simp [h24]) hm
  rw [if_neg (by simpa using hle), A4]
  have hlast : lastIn es = some es[c] :=
    lastIn_at es c hc (by intro h; rw [h] at hL0; simp at hL0) hz
  have hNC : noCopy es tl = false := by unfold noCopy; rw [hlast]; simp [hle]
  -- 27: mov x23, x20; 28: b
  refine go hP hrun hC sl_U 27 _ (by rfl) (ex_mov 23#5 20#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC sl_U 28 _ (by rfl) (ex_b _) ?_
  rw [Abr env.pl 9340 9360 _ (by decide)]
  refine suf_loop hE hS halS e8 e0 e2 h24n hall htl hNC (b := b) (a0 := a0) (a1 := a1) (old := old)
    c hc _ _ _ _ _ tl hrun hC hv
    (fun k a c' => by simp only [upd_apply, ne_lit k 23 (by omega), ne_lit k 8 (by omega), if_false]
                      exact hk k a c')
    htl0 (by rw [segAll_nil_of es c hz]; rfl) (by simp [h19]) (by simp [h20]) (by simp [h21])
    (by simp [h22]) (by simp [h20]) (by simp [h24]) ?_
  rw [lensUpto_all es c hc hz, segAll_nil_of es c hz, pointsToBytes_nil, emp_sepConj]
  exact Satisfies.of_eq hm (by ac_rfl)

theorem addr_s24 (iv : BitVec 64) (c : Nat) :
    iv + BitVec.ofNat 64 (24 * (c + 1) + 16) - (0x018#12 : BitVec 12).zeroExtend 64 =
      iv + BitVec.ofNat 64 (24 * c + 16) := by
  bv_omega

/-- The scan's head (index 15) at record `c`, all later records empty. -/
def ScanOK (cpu : V2.Cpu) (env : LibEnv) (ex : String → Option (State → State)) (s0 : State)
    (es : List Seg) (tl : Nat) (R : SepProp) (S b res out iv a0 a1 : BitVec 64) (old : BitVec 8)
    (c : Nat) : Prop :=
  ∀ (s1 : State) (m : Memory) (r : BitVec 5 → BitVec 64) (ps : PState) (v : BitVec 5 → BitVec 128),
    s1.status = .Running → (P env.pl ex).CodeLoaded m → VK v s0.vregs.regs →
    (∀ k : BitVec 5, 26 ≤ k.toNat → k.toNat < 29 → r k = s0.regs.regs k) →
    r 19#5 = res → r 20#5 = BitVec.ofNat 64 tl → r 21#5 = out → r 22#5 = BitVec.ofNat 64 (c + 1) →
    r 24#5 = iv + BitVec.ofNat 64 (24 * c + 16) →
    (m ⊨ Sv5 S s0.regs.regs b ∗ ((res + 16#64) ↦ₛ [old]) ∗ ((iv ↦ₛ recs es (lensOf es)) ∗
      (res ↦₆₄ a0) ∗ ((res + 8#64) ↦₆₄ a1) ∗ memRegion (res + 17#64) 7 ∗ memRegion out tl ∗ segIn es) ∗
      memRegion (S - 4096#64) 4096 ∗ Lent env.pl ∗ R) →
    Reach cpu (P env.pl ex) (St env.pl s1 9288 r S ps m v)
      (Outcome env.pl (sufSpec cpu env) (es, tl) R s0)

/-- Indices 15–19: record `c` nonempty (to `suf_found`), else on to `c - 1`, or no tag. -/
theorem suf_scan_body {env : LibEnv} (hE : EnvOk cpu env ex) {s0 : State} {es : List Seg} {tl c : Nat}
    {R : SepProp} {S b res out iv a0 a1 : BitVec 64} {old : BitVec 8}
    (hS : S + 80#64 = s0.sp) (halS : S &&& 0b1111#64 = 0#64)
    (e8 : s0.readReg64 .x8 = res) (e0 : s0.readReg64 .x0 = out) (e2 : s0.readReg64 .x2 = iv)
    (htl0 : 0 < tl) (htl : tl ≤ 64) (hall : (segAll es).length < 2 ^ 64)
    (h24n : 24 * es.length < 2 ^ 64) (hc : c < es.length)
    (hz : ∀ i (hi : i < es.length), c < i → es[i].x = [])
    (hnext : ∀ c', c = c' + 1 → (∀ i (hi : i < es.length), c' < i → es[i].x = []) →
      ScanOK cpu env ex s0 es tl R S b res out iv a0 a1 old c') :
    ScanOK cpu env ex s0 es tl R S b res out iv a0 a1 old c := by
  intro s1 m r ps v hrun hC hv hk h19 h20 h21 h22 h24 hm
  have hP := placeable hE
  have hn : es.length = (lensOf es).length := (lensOf_length es).symm
  have hm1 : m ⊨ (iv ↦ₛ recs es (lensOf es)) ∗ (Sv5 S s0.regs.regs b ∗ ((res + 16#64) ↦ₛ [old]) ∗
      ((res ↦₆₄ a0) ∗ ((res + 8#64) ↦₆₄ a1) ∗ memRegion (res + 17#64) 7 ∗ memRegion out tl ∗
      segIn es) ∗ memRegion (S - 4096#64) 4096 ∗ Lent env.pl ∗ R) := Satisfies.of_eq hm (by ac_rfl)
  have rd := recs_read (readable_of_rw hm1) hn c hc
  have hLt := len_lt es c hc hall
  -- 15: ldr x8, [x24]
  refine go hP hrun hC sl_U 15 _ (by rfl) (ex_ldr64_gpr 8#5 24#5 (by decide) (by decide) 0#64
    (by rw [h24, BitVec.add_zero]; exact rd.2.1)) ?_
  rw [A4, h24, BitVec.add_zero, rd.2.2]
  simp only [lensOf, List.getElem_map]
  -- 16: cbnz x8
  refine go hP hrun hC sl_U 16 _ (by rfl) (ex_cbnz 8#5 (by decide) _) ?_
  simp only [upd_apply, BitVec.reduceEq, if_true, ↓reduceIte]
  have hk' : ∀ k : BitVec 5, 26 ≤ k.toNat → k.toNat < 29 →
      upd r 8#5 (BitVec.ofNat 64 es[c].x.length) k = s0.regs.regs k := by
    intro k a c'
    simp only [upd_apply, ne_lit k 8 (by omega), if_false]; exact hk k a c'
  by_cases hL0 : es[c].x.length = 0
  swap
  · rw [if_neg (ofNat_ne0 _ (by omega) hLt), Abr env.pl 9292 9328 _ (by decide)]
    exact suf_found hE hrun hC hS halS hv hk' e8 e0 e2 hc htl0 htl hL0 hz hall h24n (by simp)
      (by simp [h19]) (by simp [h20]) (by simp [h21]) (by simp [h22]) (by simp [h24]) hm
  rw [if_pos (by rw [hL0]), A4]
  -- 17: sub x22, x22, #1; 18: sub x24, x24, #24
  refine go hP hrun hC sl_U 17 _ (by rfl) (ex_sub_imm 22#5 22#5 (by decide) (by decide) 0x001#12) ?_
  rw [A4]
  refine go hP hrun hC sl_U 18 _ (by rfl) (ex_sub_imm 24#5 24#5 (by decide) (by decide) 0x018#12) ?_
  rw [A4]
  -- 19: cbnz x22
  refine go hP hrun hC sl_U 19 _ (by rfl) (ex_cbnz 22#5 (by decide) _) ?_
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, ↓reduceIte, h22, h24]
  have e1 : BitVec.ofNat 64 (c + 1) - (0x001#12 : BitVec 12).zeroExtend 64 = BitVec.ofNat 64 c := by
    rw [show (0x001#12 : BitVec 12).zeroExtend 64 = BitVec.ofNat 64 1 from rfl,
      sub_ofNat _ _ (by omega) (by omega)]; rfl
  have hk2 : ∀ k : BitVec 5, 26 ≤ k.toNat → k.toNat < 29 →
      upd (upd (upd r 8#5 (BitVec.ofNat 64 es[c].x.length)) 22#5
        (BitVec.ofNat 64 (c + 1) - (0x001#12 : BitVec 12).zeroExtend 64)) 24#5
        (iv + BitVec.ofNat 64 (24 * c + 16) - (0x018#12 : BitVec 12).zeroExtend 64) k = s0.regs.regs k := by
    intro k a c'
    simp only [upd_apply, ne_lit k 8 (by omega), ne_lit k 22 (by omega), ne_lit k 24 (by omega),
      if_false]; exact hk k a c'
  have hx : es[c].x = [] := List.eq_nil_of_length_eq_zero hL0
  rcases Nat.eq_zero_or_pos c with rfl | hpos
  · -- no input at all: no tag
    rw [if_pos (by rw [e1]), A4]
    have hnil : segAll es = [] := segAll_nil_all es fun i hi => by
      rcases Nat.eq_zero_or_pos i with rfl | h
      · exact hx
      · exact hz i hi h
    have hlt : (segAll es).length < tl := by rw [hnil]; simpa using htl0
    have c1 := sat_cells2_region (Satisfies.of_eq hm (by ac_rfl) : m ⊨ (res ↦₆₄ a0) ∗
      ((res + 8#64) ↦₆₄ a1) ∗ (Sv5 S s0.regs.regs b ∗ ((res + 16#64) ↦ₛ [old]) ∗
      ((iv ↦ₛ recs es (lensOf es)) ∗ memRegion out tl ∗ memRegion (res + 17#64) 7 ∗ segIn es) ∗
      memRegion (S - 4096#64) 4096 ∗ Lent env.pl ∗ R))
    refine suf_null hE hrun hC hS halS hv hk2 (res := res) (by simp [h19])
      (X := (iv ↦ₛ recs es (lensOf es)) ∗ memRegion out tl ∗ memRegion (res + 17#64) 7 ∗ segIn es)
      (Satisfies.of_eq c1 (by ac_rfl)) ?_
    intro M sf hM
    exact null_post (ls := lensOf es) e8 e0 e2 hlt hn (Satisfies.of_eq hM (by ac_rfl))
  · obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    rw [if_neg (by rw [e1]; exact ofNat_ne0 _ (by omega) (by omega)), Abr env.pl 9304 9288 _ (by decide)]
    refine hnext c' rfl (fun i hi h => ?_) _ _ _ _ _ hrun hC hv hk2 (by simp [h19]) (by simp [h20]) (by simp [h21])
      (by simp only [upd_apply, BitVec.reduceEq, if_true, ↓reduceIte]; exact e1)
      (by simp only [upd_apply, BitVec.reduceEq, if_true, ↓reduceIte]; exact addr_s24 iv c') hm
    rcases Nat.lt_or_ge (c' + 1) i with h' | h'
    · exact hz i hi h'
    · obtain rfl : i = c' + 1 := by omega
      exact hx

/-- The scan, by induction on the record. -/
theorem suf_scan {env : LibEnv} (hE : EnvOk cpu env ex) {s0 : State} {es : List Seg} {tl : Nat}
    {R : SepProp} {S b res out iv a0 a1 : BitVec 64} {old : BitVec 8}
    (hS : S + 80#64 = s0.sp) (halS : S &&& 0b1111#64 = 0#64)
    (e8 : s0.readReg64 .x8 = res) (e0 : s0.readReg64 .x0 = out) (e2 : s0.readReg64 .x2 = iv)
    (htl0 : 0 < tl) (htl : tl ≤ 64) (hall : (segAll es).length < 2 ^ 64)
    (h24n : 24 * es.length < 2 ^ 64) :
    ∀ c, c < es.length → (∀ i (hi : i < es.length), c < i → es[i].x = []) →
      ScanOK cpu env ex s0 es tl R S b res out iv a0 a1 old c := by
  intro c
  induction c with
  | zero =>
    intro hc hz
    exact suf_scan_body hE hS halS e8 e0 e2 htl0 htl hall h24n hc hz (fun c' h => absurd h (by omega))
  | succ c ih =>
    intro hc hz
    refine suf_scan_body hE hS halS e8 e0 e2 htl0 htl hall h24n hc hz (fun c' h hz' => ?_)
    obtain rfl : c' = c := by omega
    exact ih (by omega) hz'

end ChachaPolyPubfam.Open.PartG
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartG
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw ChachaPolyPubfam.Open.PartE VerifiedLibraries.Musl
/-! # Part G: the contract of `GetAndRemoveSuffix` (text `0x240c`): the prologue (indices 0–14) -/

theorem mz24 : (((0x0018#16 : BitVec 16).zeroExtend 64).truncate 32).zeroExtend 64 = 24#64 := by decide

theorem addr_init (iv : BitVec 64) (c : Nat) :
    iv + BitVec.ofNat 64 (c + 1) * 24#64 - (0x008#12 : BitVec 12).zeroExtend 64 =
      iv + BitVec.ofNat 64 (24 * c + 16) := by
  bv_omega

theorem ofNat_of_toNat {x : BitVec 64} {n : Nat} (h : x.toNat = n) : x = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, ← h, Nat.mod_eq_of_lt x.isLt]

/-- The contract of `GetAndRemoveSuffix`. -/
theorem suf_ok : codeOkAll (fun pl => A pl 0x240c) sufSpec := by
  refine codeOkAll_of' fun cpu env ex x R s0 hent => ?_
  obtain ⟨es, tl⟩ := x
  obtain ⟨hE, hpc, hrun, hpre, hal, hC⟩ := hent
  have hP := placeable hE
  refine Reach.congr (start (off := 0x240c) hpc).symm ?_
  simp only [sufSpec, frame, stackFrame] at hpre
  rw [sepConj_assoc, sat_pure_sep] at hpre
  obtain ⟨⟨htl0, htl, h1, h3, hall, h24n⟩, hm⟩ := hpre
  have hx1 : s0.regs.regs 1#5 = BitVec.ofNat 64 tl := ofNat_of_toNat h1
  have hx3 : s0.regs.regs 3#5 = BitVec.ofNat 64 es.length := ofNat_of_toNat h3
  generalize e8 : s0.readReg64 .x8 = res at hm
  generalize e0 : s0.readReg64 .x0 = out at hm
  generalize e2 : s0.readReg64 .x2 = iv at hm
  have r8 : s0.regs.regs 8#5 = res := e8
  have r0 : s0.regs.regs 0#5 = out := e0
  have r2 : s0.regs.regs 2#5 = iv := e2
  -- the frame
  have hm1 := sat_split (a := s0.sp - 4176#64) 4096 80 (by omega)
    (Satisfies.of_eq hm (by ac_rfl) : s0.mem ⊨ memRegion (s0.sp - 4176#64) (4096 + 80) ∗
      ((iv ↦ₛ recs es (lensOf es)) ∗ segIn es ∗ memRegion out tl ∗ memRegion res 24 ∗ Lent env.pl ∗ R))
  have e80 : s0.sp - 4176#64 + BitVec.ofNat 64 4096 = s0.sp - 80#64 := by bv_omega
  rw [e80] at hm1
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, hm2⟩ := region80 (Satisfies.of_eq hm1 (by ac_rfl) :
    s0.mem ⊨ memRegion (s0.sp - 80#64) 80 ∗ (memRegion (s0.sp - 4176#64) 4096 ∗
      (iv ↦ₛ recs es (lensOf es)) ∗ segIn es ∗ memRegion out tl ∗ memRegion res 24 ∗ Lent env.pl ∗ R))
  -- the result
  have hr1 := sat_split (a := res) 16 8 (by omega) (Satisfies.of_eq hm2 (by ac_rfl) : s0.mem ⊨
    memRegion res (16 + 8) ∗ ((((s0.sp - 80#64) ↦₆₄ c0) ∗ ((s0.sp - 80#64 + 8#64) ↦₆₄ c1)) ∗
      (((s0.sp - 80#64 + 16#64) ↦₆₄ c2) ∗ ((s0.sp - 80#64 + 16#64 + 8#64) ↦₆₄ c3)) ∗
      (((s0.sp - 80#64 + 32#64) ↦₆₄ c4) ∗ ((s0.sp - 80#64 + 32#64 + 8#64) ↦₆₄ c5)) ∗
      (((s0.sp - 80#64 + 48#64) ↦₆₄ c6) ∗ ((s0.sp - 80#64 + 48#64 + 8#64) ↦₆₄ c7)) ∗
      (((s0.sp - 80#64 + 64#64) ↦₆₄ c8) ∗ ((s0.sp - 80#64 + 64#64 + 8#64) ↦₆₄ c9)) ∗
      memRegion (s0.sp - 4176#64) 4096 ∗
      (iv ↦ₛ recs es (lensOf es)) ∗ segIn es ∗ memRegion out tl ∗ Lent env.pl ∗ R))
  rw [show res + BitVec.ofNat 64 16 = res + 16#64 from rfl] at hr1
  have hr2 := sat_split (a := res + 16#64) 1 7 (by omega) (Satisfies.of_eq hr1 (by ac_rfl) : s0.mem ⊨
    memRegion (res + 16#64) (1 + 7) ∗ (memRegion res 16 ∗
      ((((s0.sp - 80#64) ↦₆₄ c0) ∗ ((s0.sp - 80#64 + 8#64) ↦₆₄ c1)) ∗
      (((s0.sp - 80#64 + 16#64) ↦₆₄ c2) ∗ ((s0.sp - 80#64 + 16#64 + 8#64) ↦₆₄ c3)) ∗
      (((s0.sp - 80#64 + 32#64) ↦₆₄ c4) ∗ ((s0.sp - 80#64 + 32#64 + 8#64) ↦₆₄ c5)) ∗
      (((s0.sp - 80#64 + 48#64) ↦₆₄ c6) ∗ ((s0.sp - 80#64 + 48#64 + 8#64) ↦₆₄ c7)) ∗
      (((s0.sp - 80#64 + 64#64) ↦₆₄ c8) ∗ ((s0.sp - 80#64 + 64#64 + 8#64) ↦₆₄ c9)) ∗
      memRegion (s0.sp - 4176#64) 4096 ∗
      (iv ↦ₛ recs es (lensOf es)) ∗ segIn es ∗ memRegion out tl ∗ Lent env.pl ∗ R)))
  rw [show res + 16#64 + BitVec.ofNat 64 1 = res + 17#64 by bv_omega] at hr2
  obtain ⟨bs, hbl, hr3⟩ := sat_region_bytes (by omega) hr2
  obtain ⟨old, rfl⟩ : ∃ b0, bs = [b0] := by
    match bs, hbl with
    | [b0], _ => exact ⟨b0, rfl⟩
  obtain ⟨a0, a1, hr4⟩ := sat_cells2 (Satisfies.of_eq hr3 (by ac_rfl) : s0.mem ⊨ memRegion res 16 ∗
    (((res + 16#64) ↦ₛ [old]) ∗ memRegion (res + 17#64) 7 ∗
      ((((s0.sp - 80#64) ↦₆₄ c0) ∗ ((s0.sp - 80#64 + 8#64) ↦₆₄ c1)) ∗
      (((s0.sp - 80#64 + 16#64) ↦₆₄ c2) ∗ ((s0.sp - 80#64 + 16#64 + 8#64) ↦₆₄ c3)) ∗
      (((s0.sp - 80#64 + 32#64) ↦₆₄ c4) ∗ ((s0.sp - 80#64 + 32#64 + 8#64) ↦₆₄ c5)) ∗
      (((s0.sp - 80#64 + 48#64) ↦₆₄ c6) ∗ ((s0.sp - 80#64 + 48#64 + 8#64) ↦₆₄ c7)) ∗
      (((s0.sp - 80#64 + 64#64) ↦₆₄ c8) ∗ ((s0.sp - 80#64 + 64#64 + 8#64) ↦₆₄ c9)) ∗
      memRegion (s0.sp - 4176#64) 4096 ∗
      (iv ↦ₛ recs es (lensOf es)) ∗ segIn es ∗ memRegion out tl ∗ Lent env.pl ∗ R)))
  have halS : (s0.sp - 80#64) &&& 0b1111#64 = 0#64 := align_sub s0.sp 80 (by decide) (by decide) hal
  have eS : s0.sp + 0xffffffffffffffb0#64 = s0.sp - 80#64 := by bv_omega
  have hS : s0.sp - 80#64 + 80#64 = s0.sp := by bv_omega
  have e4176 : s0.sp - 4176#64 = s0.sp - 80#64 - 4096#64 := by bv_omega
  rw [e4176] at hr4
  generalize hSg : s0.sp - 80#64 = S at hr4 halS eS hS
  -- 0: stp x29, x30, [sp, #-80]!
  obtain ⟨w1, w2, n1⟩ := stp_sat (x := s0.regs.regs 29#5) (y := s0.regs.regs 30#5)
    (Satisfies.of_eq hr4 (by ac_rfl) : s0.mem ⊨ (S ↦₆₄ c0) ∗ ((S + 8#64) ↦₆₄ c1) ∗
      ((res ↦₆₄ a0) ∗ ((res + 8#64) ↦₆₄ a1) ∗ ((res + 16#64) ↦ₛ [old]) ∗ memRegion (res + 17#64) 7 ∗
      (((S + 16#64) ↦₆₄ c2) ∗ ((S + 16#64 + 8#64) ↦₆₄ c3)) ∗
      (((S + 32#64) ↦₆₄ c4) ∗ ((S + 32#64 + 8#64) ↦₆₄ c5)) ∗
      (((S + 48#64) ↦₆₄ c6) ∗ ((S + 48#64 + 8#64) ↦₆₄ c7)) ∗
      (((S + 64#64) ↦₆₄ c8) ∗ ((S + 64#64 + 8#64) ↦₆₄ c9)) ∗
      memRegion (S - 4096#64) 4096 ∗
      (iv ↦ₛ recs es (lensOf es)) ∗ segIn es ∗ memRegion out tl ∗ Lent env.pl ∗ R))
  refine goC hP hrun hC sl_U 0 _ (by rfl)
    (ex_stp64_pre_sp 29#5 30#5 (by decide) (by decide) 0xffffffffffffffb0#64 hal
      (by rw [eS]; exact w1) (by rw [eS]; exact w2)) (fun hC1 => ?_)
  rw [A4, eS]
  rw [eS] at hC1
  generalize (s0.mem.write64 S (s0.regs.regs 29#5)).write64 (S + 8#64) (s0.regs.regs 30#5) = M1
    at n1 hC1 ⊢
  -- 1: stp x22, x21, [sp, #48]
  obtain ⟨w3, w4, n2⟩ := stp_sat (x := s0.regs.regs 22#5) (y := s0.regs.regs 21#5)
    (Satisfies.of_eq n1 (by ac_rfl) : M1 ⊨ ((S + 48#64) ↦₆₄ c6) ∗ ((S + 48#64 + 8#64) ↦₆₄ c7) ∗
      ((S ↦₆₄ s0.regs.regs 29#5) ∗ ((S + 8#64) ↦₆₄ s0.regs.regs 30#5) ∗
      (res ↦₆₄ a0) ∗ ((res + 8#64) ↦₆₄ a1) ∗ ((res + 16#64) ↦ₛ [old]) ∗ memRegion (res + 17#64) 7 ∗
      (((S + 16#64) ↦₆₄ c2) ∗ ((S + 16#64 + 8#64) ↦₆₄ c3)) ∗
      (((S + 32#64) ↦₆₄ c4) ∗ ((S + 32#64 + 8#64) ↦₆₄ c5)) ∗
      (((S + 64#64) ↦₆₄ c8) ∗ ((S + 64#64 + 8#64) ↦₆₄ c9)) ∗
      memRegion (S - 4096#64) 4096 ∗
      (iv ↦ₛ recs es (lensOf es)) ∗ segIn es ∗ memRegion out tl ∗ Lent env.pl ∗ R))
  refine goC hP hrun hC1 sl_U 1 _ (by rfl)
    (ex_stp64_sp 22#5 21#5 (by decide) (by decide) 0x30#64 halS w3 w4) (fun hC2 => ?_)
  rw [A4]
  generalize (M1.write64 (S + 48#64) (s0.regs.regs 22#5)).write64 (S + 48#64 + 8#64)
    (s0.regs.regs 21#5) = M2 at n2 hC2 ⊢
  -- 2: mov x21, x0; 3: mov x29, sp
  refine go hP hrun hC2 sl_U 2 _ (by rfl) (ex_mov 21#5 0#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC2 sl_U 3 _ (by rfl) (ex_add_gpr_sp 29#5 (by decide) 0#12) ?_
  rw [A4]
  -- 4: stp x20, x19, [sp, #64]
  obtain ⟨w5, w6, n3⟩ := stp_sat (x := s0.regs.regs 20#5) (y := s0.regs.regs 19#5)
    (Satisfies.of_eq n2 (by ac_rfl) : M2 ⊨ ((S + 64#64) ↦₆₄ c8) ∗ ((S + 64#64 + 8#64) ↦₆₄ c9) ∗
      (((S + 48#64) ↦₆₄ s0.regs.regs 22#5) ∗ ((S + 48#64 + 8#64) ↦₆₄ s0.regs.regs 21#5) ∗
      (S ↦₆₄ s0.regs.regs 29#5) ∗ ((S + 8#64) ↦₆₄ s0.regs.regs 30#5) ∗
      (res ↦₆₄ a0) ∗ ((res + 8#64) ↦₆₄ a1) ∗ ((res + 16#64) ↦ₛ [old]) ∗ memRegion (res + 17#64) 7 ∗
      (((S + 16#64) ↦₆₄ c2) ∗ ((S + 16#64 + 8#64) ↦₆₄ c3)) ∗
      (((S + 32#64) ↦₆₄ c4) ∗ ((S + 32#64 + 8#64) ↦₆₄ c5)) ∗
      memRegion (S - 4096#64) 4096 ∗
      (iv ↦ₛ recs es (lensOf es)) ∗ segIn es ∗ memRegion out tl ∗ Lent env.pl ∗ R))
  refine goC hP hrun hC2 sl_U 4 _ (by rfl)
    (ex_stp64_sp 20#5 19#5 (by decide) (by decide) 0x40#64 halS w5 w6) (fun hC3 => ?_)
  rw [A4]
  simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte] at hC3 ⊢
  generalize (M2.write64 (S + 64#64) (s0.regs.regs 20#5)).write64 (S + 64#64 + 8#64)
    (s0.regs.regs 19#5) = M3 at n3 hC3 ⊢
  -- 5: mov x19, x8
  refine go hP hrun hC3 sl_U 5 _ (by rfl) (ex_mov 19#5 8#5 (by decide) (by decide)) ?_
  rw [A4]
  -- 6: str x25, [sp, #16]
  have c16 : M3 ⊨ ((S + 16#64) ↦₆₄ c2) ∗ (((S + 64#64) ↦₆₄ s0.regs.regs 20#5) ∗
      ((S + 64#64 + 8#64) ↦₆₄ s0.regs.regs 19#5) ∗
      ((S + 48#64) ↦₆₄ s0.regs.regs 22#5) ∗ ((S + 48#64 + 8#64) ↦₆₄ s0.regs.regs 21#5) ∗
      (S ↦₆₄ s0.regs.regs 29#5) ∗ ((S + 8#64) ↦₆₄ s0.regs.regs 30#5) ∗
      (res ↦₆₄ a0) ∗ ((res + 8#64) ↦₆₄ a1) ∗ ((res + 16#64) ↦ₛ [old]) ∗ memRegion (res + 17#64) 7 ∗
      ((S + 16#64 + 8#64) ↦₆₄ c3) ∗
      (((S + 32#64) ↦₆₄ c4) ∗ ((S + 32#64 + 8#64) ↦₆₄ c5)) ∗
      memRegion (S - 4096#64) 4096 ∗
      (iv ↦ₛ recs es (lensOf es)) ∗ segIn es ∗ memRegion out tl ∗ Lent env.pl ∗ R) :=
    Satisfies.of_eq n3 (by ac_rfl)
  have n4 := sat64_write c16 (s0.regs.regs 25#5)
  refine goC hP hrun hC3 sl_U 6 _ (by rfl)
    (ex_str64_sp 25#5 (by decide) 0x10#64 halS (sat64_read c16).2.2) (fun hC4 => ?_)
  rw [A4]
  simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte] at hC4 ⊢
  generalize M3.write64 (S + 16#64) (s0.regs.regs 25#5) = M4 at n4 hC4 ⊢
  -- 7: stp x24, x23, [sp, #32]
  obtain ⟨w7, w8, n5⟩ := stp_sat (x := s0.regs.regs 24#5) (y := s0.regs.regs 23#5)
    (Satisfies.of_eq n4 (by ac_rfl) : M4 ⊨ ((S + 32#64) ↦₆₄ c4) ∗ ((S + 32#64 + 8#64) ↦₆₄ c5) ∗
      (((S + 16#64) ↦₆₄ s0.regs.regs 25#5) ∗ ((S + 64#64) ↦₆₄ s0.regs.regs 20#5) ∗
      ((S + 64#64 + 8#64) ↦₆₄ s0.regs.regs 19#5) ∗
      ((S + 48#64) ↦₆₄ s0.regs.regs 22#5) ∗ ((S + 48#64 + 8#64) ↦₆₄ s0.regs.regs 21#5) ∗
      (S ↦₆₄ s0.regs.regs 29#5) ∗ ((S + 8#64) ↦₆₄ s0.regs.regs 30#5) ∗
      (res ↦₆₄ a0) ∗ ((res + 8#64) ↦₆₄ a1) ∗ ((res + 16#64) ↦ₛ [old]) ∗ memRegion (res + 17#64) 7 ∗
      ((S + 16#64 + 8#64) ↦₆₄ c3) ∗
      memRegion (S - 4096#64) 4096 ∗
      (iv ↦ₛ recs es (lensOf es)) ∗ segIn es ∗ memRegion out tl ∗ Lent env.pl ∗ R))
  refine goC hP hrun hC4 sl_U 7 _ (by rfl)
    (ex_stp64_sp 24#5 23#5 (by decide) (by decide) 0x20#64 halS w7 w8) (fun hC5 => ?_)
  rw [A4]
  simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte] at hC5 ⊢
  generalize (M4.write64 (S + 32#64) (s0.regs.regs 24#5)).write64 (S + 32#64 + 8#64)
    (s0.regs.regs 23#5) = M5 at n5 hC5 ⊢
  have hm5 : M5 ⊨ Sv5 S s0.regs.regs c3 ∗ ((res + 16#64) ↦ₛ [old]) ∗ ((iv ↦ₛ recs es (lensOf es)) ∗
      (res ↦₆₄ a0) ∗ ((res + 8#64) ↦₆₄ a1) ∗ memRegion (res + 17#64) 7 ∗ memRegion out tl ∗ segIn es) ∗
      memRegion (S - 4096#64) 4096 ∗ Lent env.pl ∗ R := by
    unfold Sv5; exact Satisfies.of_eq n5 (by ac_rfl)
  -- 8: cbz x1
  refine go hP hrun hC5 sl_U 8 _ (by rfl) (ex_cbz 1#5 (by decide) _) ?_
  simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte, hx1]
  rw [if_neg (ofNat_ne0 tl htl0 (by omega)), A4]
  -- 9: mov x22, x3; 10: cbz x3
  refine go hP hrun hC5 sl_U 9 _ (by rfl) (ex_mov 22#5 3#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC5 sl_U 10 _ (by rfl) (ex_cbz 3#5 (by decide) _) ?_
  simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte, hx3]
  have hS' : S + 80#64 = s0.sp := hS
  rcases Nat.eq_zero_or_pos es.length with hn0 | hpos
  · -- no records: no tag
    rw [if_pos (by rw [hn0]), Abr env.pl 9268 9308 _ (by decide)]
    have hes : es = [] := List.eq_nil_of_length_eq_zero hn0
    subst hes
    have c1' := sat_cells2_region (Satisfies.of_eq hm5 (by ac_rfl) : M5 ⊨ (res ↦₆₄ a0) ∗
      ((res + 8#64) ↦₆₄ a1) ∗ (Sv5 S s0.regs.regs c3 ∗ ((res + 16#64) ↦ₛ [old]) ∗
      ((iv ↦ₛ recs [] (lensOf [])) ∗ memRegion out tl ∗ memRegion (res + 17#64) 7 ∗ segIn []) ∗
      memRegion (S - 4096#64) 4096 ∗ Lent env.pl ∗ R))
    refine suf_null hE hrun hC5 hS' halS (VK.refl _) (fun k a c' => ?_) (res := res) (by simp [r8])
      (X := (iv ↦ₛ recs [] (lensOf [])) ∗ memRegion out tl ∗ memRegion (res + 17#64) 7 ∗ segIn [])
      (Satisfies.of_eq c1' (by ac_rfl)) ?_
    · simp only [upd_apply, ne_lit k 22 (by omega), ne_lit k 19 (by omega), ne_lit k 29 (by omega),
        ne_lit k 21 (by omega), if_false]
    · intro M sf hM
      exact null_post (ls := lensOf []) e8 e0 e2 (by simpa [segAll] using htl0) rfl (Satisfies.of_eq hM (by ac_rfl))
  obtain ⟨c, hc⟩ : ∃ c, es.length = c + 1 := ⟨es.length - 1, by omega⟩
  rw [if_neg (by rw [hc]; exact ofNat_ne0 _ (by omega) (by omega)), A4]
  -- 11: mov w8, #24; 12: mov x20, x1; 13: madd x8, x22, x8, x2; 14: sub x24, x8, #8
  refine go hP hrun hC5 sl_U 11 _ (by rfl) (ex_movz32 8#5 (by decide) 0x0018#16) ?_
  rw [A4]
  refine go hP hrun hC5 sl_U 12 _ (by rfl) (ex_mov 20#5 1#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC5 sl_U 13 _ (by rfl) (ex_madd 8#5 22#5 8#5 2#5 (by decide) (by decide) (by decide)
    (by decide)) ?_
  rw [A4]
  refine go hP hrun hC5 sl_U 14 _ (by rfl) (ex_sub_imm 24#5 8#5 (by decide) (by decide) 0x008#12) ?_
  rw [A4]
  refine suf_scan hE hS' halS e8 e0 e2 htl0 htl hall h24n c (by omega)
    (fun i hi h => absurd hi (by omega)) _ _ _ _ _ hrun hC5 (VK.refl _) (fun k a c' => ?_)
    (by simp [r8]) (by simp [hx1]) (by simp [r0]) (by simp [hx3, hc])
    (by simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte, if_true]
        rw [hc, mz24, r2]; exact addr_init iv c) hm5
  simp only [upd_apply, ne_lit k 24 (by omega), ne_lit k 8 (by omega), ne_lit k 20 (by omega),
    ne_lit k 22 (by omega), ne_lit k 19 (by omega), ne_lit k 29 (by omega), ne_lit k 21 (by omega),
    if_false]

end ChachaPolyPubfam.Open.PartG
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartG
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw ChachaPolyPubfam.Open.PartE
/-! # Part G: `EVP_AEAD_CTX_openv`, the contract and its list facts

`ovCoreSpec k` is `ctxOpenvSpec` with no argument inside written memory (`NoIn`; the public contract
reduces to it in `PartG`). The iovecs `vs` reach the method cut to their first `ls` bytes
(`cutVs`, `ls = cutLens` of the input lengths at the ciphertext length): each iovec's memory splits
into the cut iovec's and a tail (`tailP`), which after the method joins back (`joinOut`). -/
/-! ## The contract proved -/
/-- No argument inside written memory. -/
def NoIn (g : VecG) : Prop := g.nonceAt ≠ .inside ∧ ∀ a ∈ g.as, a.at_ ≠ .inside

/-- `ctxOpenvSpec` with `NoIn`. -/
def ovCoreSpec (k : Kind) (cpu : V2.Cpu) (env : LibEnv) : Spec (CtxG × VecG) :=
  { ctxOpenvSpec (fr "EVP_AEAD_CTX_openv") repC k cpu env with
    pre := fun y s0 => ⌜NoIn y.2⌝ ∗ (ctxOpenvSpec (fr "EVP_AEAD_CTX_openv") repC k cpu env).pre y s0 }

theorem argPre_noIn {at_ : ArgAt} (h : at_ ≠ .inside) (s0 : State) (rs : List (BitVec 64 × Nat))
    (a : BitVec 64) (bs : List (BitVec 8)) : argPre at_ s0 rs a bs = argPost at_ a bs := by
  cases at_ with
  | own ro => rfl
  | inside => exact absurd rfl h

theorem aadPre_noIn (s0 : State) (rs : List (BitVec 64 × Nat)) (as : List AadChunk)
    (h : ∀ a ∈ as, a.at_ ≠ .inside) : aadPre s0 rs as = aadPost as := by
  unfold aadPre aadPost
  congr 1
  exact List.map_congr_left fun a ha => argPre_noIn (h a ha) s0 rs a.addr a.bytes

/-! ## The errors -/
theorem ov_large {k : Kind} {x : CtxG} {g : VecG} (h : ¬ g.Sized) :
    ctxOpenvErr k x g = some eTooLarge := by
  simp [ctxOpenvErr, h]

theorem ov_alias {k : Kind} {x : CtxG} {g : VecG} (hsz : g.Sized)
    (ho : g.vs.any (fun w => decide (w.mode = .overlap)) = true) :
    ctxOpenvErr k x g = some eOutputAliasesInput := by
  unfold ctxOpenvErr
  rw [if_neg (not_not.mpr hsz), if_pos ho]

theorem ov_short {k : Kind} {x : CtxG} {g : VecG} (hsz : g.Sized)
    (hno : g.vs.any (fun w => decide (w.mode = .overlap)) = false)
    (hs : (inputs g.vs).length < x.tl) :
    ctxOpenvErr k x g = some eBadDecrypt := by
  unfold ctxOpenvErr
  rw [if_neg (not_not.mpr hsz), if_neg (by rw [hno]; decide)]
  simp only [hs, if_true]

theorem ov_eq {k : Kind} {x : CtxG} {g : VecG} (hsz : g.Sized)
    (hno : g.vs.any (fun w => decide (w.mode = .overlap)) = false)
    (hs : x.tl ≤ (inputs g.vs).length) :
    ctxOpenvErr k x g =
      match openErr k x.tl g.nonce.length x.tl ((inputs g.vs).length - x.tl) with
      | some e => some e
      | none =>
        if (k.tag x.key g.nonce (aadOf g.as) ((inputs g.vs).take ((inputs g.vs).length - x.tl))).take
            x.tl = (inputs g.vs).drop ((inputs g.vs).length - x.tl) then none
        else some eBadDecrypt := by
  unfold ctxOpenvErr
  rw [if_neg (not_not.mpr hsz), if_neg (by rw [hno]; decide), if_neg (by omega)]
  rfl

/-! ## Iovecs as segments -/
/-- An iovec's input as `GetAndRemoveSuffix` sees it (in place: the output region, owned). -/
def segOf (v : IoBuf) : Seg :=
  ⟨v.out, v.inp, (match v.mode with | .separate ro => ro | _ => false), v.x⟩

/-- The iovec cut to its first `l` bytes. -/
def cutV (v : IoBuf) (l : Nat) : IoBuf := { v with x := v.x.take l, o := v.o.take l, chk := l }

def cutVs : List IoBuf → List Nat → List IoBuf
  | v :: vs, l :: ls => cutV v l :: cutVs vs ls
  | _, _ => []

/-- What an iovec owns beside its input: a separate output region. -/
def outP (v : IoBuf) : SepProp :=
  match v.mode with
  | .separate _ => v.out ↦ₛ v.o
  | _ => emp

def outsP (vs : List IoBuf) : SepProp := sepAll (vs.map outP)

/-- The input and (separate) output bytes beyond the first `l`. -/
def tailP (v : IoBuf) (l : Nat) : SepProp :=
  bytesIn (segOf v).ro (v.inp + BitVec.ofNat 64 l) (v.x.drop l) ∗
    (match v.mode with
     | .separate _ => (v.out + BitVec.ofNat 64 l) ↦ₛ v.o.drop l
     | _ => emp)

def tails : List IoBuf → List Nat → SepProp
  | v :: vs, l :: ls => tailP v l ∗ tails vs ls
  | _, _ => emp

/-- The outputs after the method: its output `y` then the kept bytes. -/
def joinOut : List IoBuf → List Nat → List (List (BitVec 8)) → List (List (BitVec 8))
  | v :: vs, l :: ls, y :: ys => (y ++ v.o.drop l) :: joinOut vs ls ys
  | _, _, _ => []

/-- The facts of one iovec the precondition gives. -/
def IoF (v : IoBuf) : Prop :=
  v.o.length = v.x.length ∧ v.chk = v.x.length ∧ v.Ok ∧ v.mode ≠ .overlap

theorem io_wimp (v : IoBuf) : WImp (⌜v.o.length = v.x.length ∧ v.chk = v.x.length⌝ ∗ v.pre)
    (v.o.length = v.x.length ∧ v.chk = v.x.length ∧ v.Ok) := by
  refine WImp.pure_l fun ⟨hl, hc⟩ => ?_
  unfold IoBuf.pre
  exact WImp.pure_l fun hok => WImp.triv _ ⟨hl, hc, hok⟩

theorem iovecs_wimp (vs : List IoBuf) :
    WImp (iovecsPre vs) (∀ v ∈ vs, v.o.length = v.x.length ∧ v.chk = v.x.length ∧ v.Ok) := by
  unfold iovecsPre
  exact WImp.sepAll _ _ io_wimp vs

theorem inPlace_o {v : IoBuf} (hf : IoF v) (hm : v.mode = .inPlace) : v.inp = v.out ∧ v.o = v.x := by
  obtain ⟨hl, _, hok, _⟩ := hf
  unfold IoBuf.Ok at hok
  rw [hm] at hok
  obtain ⟨h1, _, h3⟩ := hok
  refine ⟨h1, ?_⟩
  rw [← h3, List.take_of_length_le (by omega)]

theorem segOf_ro_sep {v : IoBuf} {ro : Bool} (hm : v.mode = .separate ro) : (segOf v).ro = ro := by
  simp [segOf, hm]

theorem segOf_ro_in {v : IoBuf} (hm : v.mode = .inPlace) : (segOf v).ro = false := by
  simp [segOf, hm]

/-- One iovec, without overlap, is its input and its output. -/
theorem io_split (v : IoBuf) (hf : IoF v) :
    (⌜v.o.length = v.x.length ∧ v.chk = v.x.length⌝ ∗ v.pre) =
      bytesIn (segOf v).ro v.inp v.x ∗ outP v := by
  have hf' := hf
  obtain ⟨hl, hc, hok, hno⟩ := hf'
  rw [pure_sepConj_eq _ ⟨hl, hc⟩]
  unfold IoBuf.pre outP
  rw [pure_sepConj_eq _ hok]
  rcases hm : v.mode with _ | ro | _
  · obtain ⟨e1, e2⟩ := inPlace_o hf hm
    simp only [segOf_ro_in hm, e1, e2, bytesIn, sepConj_emp, Bool.false_eq_true, if_false]
  · simp only [segOf_ro_sep hm]
  · exact absurd hm hno

theorem segIn_cons (e : Seg) (es : List Seg) : segIn (e :: es) = bytesIn e.ro e.inp e.x ∗ segIn es := by
  unfold segIn; rw [List.map_cons, sepAll_cons2]

theorem outsP_cons (v : IoBuf) (vs : List IoBuf) : outsP (v :: vs) = outP v ∗ outsP vs := by
  unfold outsP; rw [List.map_cons, sepAll_cons2]

theorem iovecsPre_cons (v : IoBuf) (vs : List IoBuf) :
    iovecsPre (v :: vs) = (⌜v.o.length = v.x.length ∧ v.chk = v.x.length⌝ ∗ v.pre) ∗ iovecsPre vs := by
  unfold iovecsPre; rw [List.map_cons, sepAll_cons2]

theorem iovecsPost_cons (v : IoBuf) (vs : List IoBuf) (y : List (BitVec 8)) (ys : List (List (BitVec 8))) :
    iovecsPost (v :: vs) (y :: ys) = v.post y ∗ iovecsPost vs ys := by
  unfold iovecsPost; rw [List.zip_cons_cons, List.map_cons, sepAll_cons2]

theorem iovecsPre_split : ∀ (vs : List IoBuf), (∀ v ∈ vs, IoF v) →
    iovecsPre vs = segIn (vs.map segOf) ∗ outsP vs
  | [], _ => by simp [iovecsPre, segIn, outsP, sepAll]
  | v :: vs, h => by
    rw [iovecsPre_cons, List.map_cons, segIn_cons, outsP_cons, iovecsPre_split vs fun w hw => h w (by simp [hw]),
      io_split v (h v (by simp))]
    simp only [segOf]
    ac_rfl

/-- One iovec's memory, cut at `l`. -/
theorem io_cut (v : IoBuf) (hf : IoF v) (l : Nat) (hl : l ≤ v.x.length) :
    bytesIn (segOf v).ro v.inp v.x ∗ outP v =
      (⌜(cutV v l).o.length = (cutV v l).x.length ∧ (cutV v l).chk = (cutV v l).x.length⌝ ∗
        (cutV v l).pre) ∗ tailP v l := by
  have hf' := hf
  obtain ⟨hlo, hc, hok, hno⟩ := hf'
  have q1 : ((cutV v l).o.length = (cutV v l).x.length ∧ (cutV v l).chk = (cutV v l).x.length) := by
    simp only [cutV, List.length_take]; omega
  rw [pure_sepConj_eq _ q1]
  unfold IoBuf.pre tailP outP
  rcases hm : v.mode with _ | ro | _
  · obtain ⟨e1, e2⟩ := inPlace_o hf hm
    have q2 : (cutV v l).Ok := by
      unfold IoBuf.Ok
      rw [show (cutV v l).mode = .inPlace from hm]
      refine ⟨e1, ?_, ?_⟩
      · simp only [cutV, List.length_take]; omega
      · simp only [cutV, e2, List.take_take, List.length_take]
        rw [show min (min l v.x.length) l = l by omega]
    have hcm : (cutV v l).mode = .inPlace := hm
    rw [pure_sepConj_eq _ q2, hcm]
    simp only [segOf_ro_in hm, e1, e2, bytesIn, cutV, sepConj_emp, Bool.false_eq_true, if_false]
    rw [pointsToBytes_split v.out v.x l hl]
  · have q2 : (cutV v l).Ok := by unfold IoBuf.Ok; simp [cutV, hm]
    have hcm : (cutV v l).mode = .separate ro := hm
    rw [pure_sepConj_eq _ q2, hcm]
    simp only [segOf_ro_sep hm, cutV]
    rw [bytesIn_split' ro v.inp v.x l hl, pointsToBytes_split v.out v.o l (by omega)]
    ac_rfl
  · exact absurd hm hno

/-- One iovec after the method, its first `l` output bytes `y`. -/
theorem io_join (v : IoBuf) (hf : IoF v) (l : Nat) (hl : l ≤ v.x.length) (y : List (BitVec 8))
    (hy : y.length = l) :
    (cutV v l).post y ∗ tailP v l ⊢ v.post (y ++ v.o.drop l) := by
  have hf' := hf
  obtain ⟨hlo, hc, hok, hno⟩ := hf'
  unfold IoBuf.post tailP
  have hcm : (cutV v l).mode = v.mode := rfl
  rw [hcm]
  rcases hm : v.mode with _ | ro | _
  · obtain ⟨e1, e2⟩ := inPlace_o hf hm
    simp only [segOf_ro_in hm, e1, e2, bytesIn, sepConj_emp]
    rw [pointsToBytes_append, hy]
    exact Entails.refl _
  · simp only [segOf_ro_sep hm, cutV]
    rw [pointsToBytes_append, hy]
    have := bytesIn_split' ro v.inp v.x l hl
    rw [this]
    exact Entails.of_eq (by ac_rfl)
  · exact absurd hm hno

theorem cutVs_length : ∀ (vs : List IoBuf) (ls : List Nat), ls.length = vs.length →
    (cutVs vs ls).length = vs.length
  | [], _, _ => rfl
  | _ :: _, [], h => by simp at h
  | v :: vs, l :: ls, h => by
    simp only [cutVs, List.length_cons]
    rw [cutVs_length vs ls (by simpa using h)]

/-- The iovecs' memory, cut at `ls`. -/
theorem iov_cut : ∀ (vs : List IoBuf) (ls : List Nat), ls.length = vs.length →
    (∀ v ∈ vs, IoF v) → (∀ i (h1 : i < ls.length) (h2 : i < vs.length), ls[i] ≤ vs[i].x.length) →
    segIn (vs.map segOf) ∗ outsP vs = iovecsPre (cutVs vs ls) ∗ tails vs ls
  | [], [], _, _, _ => by
    simp [segIn, outsP, iovecsPre, cutVs, tails, sepAll]
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | v :: vs, l :: ls, h, hf, hl => by
    have ih := iov_cut vs ls (by simpa using h) (fun w hw => hf w (by simp [hw]))
      (fun i h1 h2 => hl (i + 1) (by simpa using h1) (by simpa using h2))
    have e := io_cut v (hf v (by simp)) l (hl 0 (by simp) (by simp))
    simp only [segOf] at e
    rw [List.map_cons, segIn_cons, outsP_cons, cutVs, iovecsPre_cons, tails]
    simp only [segOf]
    calc _ = (bytesIn (segOf v).ro v.inp v.x ∗ outP v) ∗ (segIn (vs.map segOf) ∗ outsP vs) := by
            simp only [segOf]; ac_rfl
      _ = _ := by simp only [segOf] at e ⊢; rw [e, ih]; ac_rfl

/-- The iovecs after the method, with the tails. -/
theorem iov_join : ∀ (vs : List IoBuf) (ls : List Nat) (ys : List (List (BitVec 8))),
    ls.length = vs.length → ys.length = vs.length →
    (∀ v ∈ vs, IoF v) → (∀ i (h1 : i < ls.length) (h2 : i < vs.length), ls[i] ≤ vs[i].x.length) →
    (∀ i (h1 : i < ys.length) (h2 : i < ls.length), ys[i].length = ls[i]) →
    iovecsPost (cutVs vs ls) ys ∗ tails vs ls ⊢ iovecsPost vs (joinOut vs ls ys)
  | [], [], [], _, _, _, _, _ => by
    simp only [cutVs, tails, joinOut, iovecsPost, List.zip_nil_left, List.map_nil, sepAll]
    rw [sepConj_emp]; exact Entails.refl _
  | [], _ :: _, _, h, _, _, _, _ => by simp at h
  | _ :: _, [], _, h, _, _, _, _ => by simp at h
  | [], [], _ :: _, _, h, _, _, _ => by simp at h
  | _ :: _, _ :: _, [], _, h, _, _, _ => by simp at h
  | v :: vs, l :: ls, y :: ys, h1, h2, hf, hl, hy => by
    have ih := iov_join vs ls ys (by simpa using h1) (by simpa using h2) (fun w hw => hf w (by simp [hw]))
      (fun i a b => hl (i + 1) (by simpa using a) (by simpa using b))
      (fun i a b => hy (i + 1) (by simpa using a) (by simpa using b))
    have e := io_join v (hf v (by simp)) l (hl 0 (by simp) (by simp)) y (hy 0 (by simp) (by simp))
    rw [cutVs, tails, joinOut, iovecsPost_cons, iovecsPost_cons]
    exact Entails.trans (Entails.of_eq (by ac_rfl)) (sepConj_mono e ih)

/-! # Part G: `EVP_AEAD_CTX_openv`, list facts of the cut

The records `GetAndRemoveSuffix` leaves are those of the cut iovecs, whose inputs are the ciphertext;
the method's outputs joined with the tails are `openvOuts`; when the tag lies in the last nonempty
input, it is that input's tail. -/
/-! ## Lengths -/
theorem cutLens_length : ∀ (L : List Nat) (k : Nat), (cutLens L k).length = L.length
  | [], _ => rfl
  | l :: L, k => by simp [cutLens, cutLens_length L]

theorem cutLens_le : ∀ (L : List Nat) (k : Nat) (i : Nat) (h1 : i < (cutLens L k).length)
    (h2 : i < L.length), (cutLens L k)[i] ≤ L[i]
  | [], _, _, _, h2 => by simp at h2
  | l :: L, k, 0, _, _ => by simp [cutLens]
  | l :: L, k, i + 1, h1, h2 => by
    simp only [cutLens, List.getElem_cons_succ]
    exact cutLens_le L (k - l) i (by simpa [cutLens] using h1) (by simpa using h2)

theorem lensOf_segOf (vs : List IoBuf) : lensOf (vs.map segOf) = vs.map (·.x.length) := by
  simp [lensOf, segOf, Function.comp_def]

theorem segAll_segOf (vs : List IoBuf) : segAll (vs.map segOf) = inputs vs := by
  simp [segAll, segOf, inputs, List.flatMap_map]

/-- The cut lengths, against the iovecs. -/
theorem ls_facts (vs : List IoBuf) (k : Nat) :
    (cutLens (vs.map (·.x.length)) k).length = vs.length ∧
      ∀ i (h1 : i < (cutLens (vs.map (·.x.length)) k).length) (h2 : i < vs.length),
        (cutLens (vs.map (·.x.length)) k)[i] ≤ vs[i].x.length := by
  refine ⟨by rw [cutLens_length, List.length_map], fun i h1 h2 => ?_⟩
  have := cutLens_le (vs.map (·.x.length)) k i h1 (by simpa using h2)
  simpa using this

/-! ## The records -/
theorem iovecBytes_cutV (v : IoBuf) (l : Nat) (hl : l ≤ v.x.length) :
    (cutV v l).iovecBytes = (segOf v).rcd l := by
  simp only [IoBuf.iovecBytes, Seg.rcd, cutV, segOf, List.length_take]
  rw [Nat.min_eq_left hl]

theorem recs_cut : ∀ (vs : List IoBuf) (ls : List Nat), ls.length = vs.length →
    (∀ i (h1 : i < ls.length) (h2 : i < vs.length), ls[i] ≤ vs[i].x.length) →
    recs (vs.map segOf) ls = (cutVs vs ls).flatMap (·.iovecBytes)
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | v :: vs, l :: ls, h, hl => by
    rw [List.map_cons, recs_cons, cutVs, List.flatMap_cons,
      iovecBytes_cutV v l (hl 0 (by simp) (by simp)),
      recs_cut vs ls (by simpa using h) (fun i a b => hl (i + 1) (by simpa using a) (by simpa using b))]

theorem recs_full : ∀ (vs : List IoBuf),
    recs (vs.map segOf) (lensOf (vs.map segOf)) = vs.flatMap (·.iovecBytes)
  | [] => rfl
  | v :: vs => by
    rw [List.map_cons, show lensOf (segOf v :: vs.map segOf) = v.x.length :: lensOf (vs.map segOf) from rfl,
      recs_cons, List.flatMap_cons, recs_full vs]
    simp [IoBuf.iovecBytes, Seg.rcd, segOf]

/-! ## The ciphertext -/
theorem inputs_cut : ∀ (vs : List IoBuf) (k : Nat),
    inputs (cutVs vs (cutLens (vs.map (·.x.length)) k)) = (inputs vs).take k
  | [], _ => by simp [cutVs, inputs, cutLens]
  | v :: vs, k => by
    simp only [List.map_cons, cutLens, cutVs]
    have ih := inputs_cut vs (k - v.x.length)
    simp only [inputs, List.flatMap_cons] at ih ⊢
    rw [ih, List.take_append]
    simp only [cutV]
    congr 1
    by_cases hk : k ≤ v.x.length
    · rw [Nat.min_eq_right hk]
    · rw [Nat.min_eq_left (by omega), List.take_of_length_le (le_refl _),
        List.take_of_length_le (by omega)]

/-- `openvOuts`, explicitly. -/
def ovFrom : List IoBuf → Nat → List (BitVec 8) → Nat → List (List (BitVec 8))
  | [], _, _, _ => []
  | v :: vs, keep, pt, o =>
    ((pt.drop o).take (min v.x.length (keep - o)) ++ v.o.drop (min v.x.length (keep - o))) ::
      ovFrom vs keep pt (o + v.x.length)

theorem ovOuts_foldl (keep : Nat) (pt : List (BitVec 8)) :
    ∀ (vs : List IoBuf) (acc : List (List (BitVec 8))) (o : Nat),
      (vs.foldl (fun (acc : List (List (BitVec 8)) × Nat) v =>
        let kept := min v.x.length (keep - acc.2)
        (acc.1 ++ [(pt.drop acc.2).take kept ++ v.o.drop kept], acc.2 + v.x.length)) (acc, o)).1 =
        acc ++ ovFrom vs keep pt o
  | [], acc, o => by simp [ovFrom]
  | v :: vs, acc, o => by
    rw [List.foldl_cons, ovOuts_foldl keep pt vs]
    simp [ovFrom]

theorem openvOuts_eq (vs : List IoBuf) (keep : Nat) (pt : List (BitVec 8)) :
    openvOuts vs keep pt = ovFrom vs keep pt 0 := by
  unfold openvOuts
  rw [ovOuts_foldl]; rfl

theorem join_ov (keep : Nat) (pt : List (BitVec 8)) : ∀ (vs : List IoBuf) (o : Nat),
    joinOut vs (cutLens (vs.map (·.x.length)) (keep - o))
      (cutFrom (cutVs vs (cutLens (vs.map (·.x.length)) (keep - o))) pt (min o keep)) =
      ovFrom vs keep pt o
  | [], _ => by simp [cutLens, cutVs, cutFrom, joinOut, ovFrom]
  | v :: vs, o => by
    simp only [List.map_cons, cutLens, cutVs, cutFrom, joinOut, ovFrom]
    have ih := join_ov keep pt vs (o + v.x.length)
    rw [show keep - o - v.x.length = keep - (o + v.x.length) by omega]
    have e1 : (cutV v (min v.x.length (keep - o))).x.length = min v.x.length (keep - o) := by
      simp only [cutV, List.length_take]; omega
    rw [e1, show min o keep + min v.x.length (keep - o) = min (o + v.x.length) keep by omega, ih]
    congr 2
    by_cases ho : o ≤ keep
    · rw [Nat.min_eq_left ho]
    · rw [show keep - o = 0 by omega, Nat.min_zero, List.take_zero, List.take_zero]

/-- The outputs of a successful `openv`. -/
theorem openvOuts_join (vs : List IoBuf) (keep : Nat) (pt : List (BitVec 8)) :
    joinOut vs (cutLens (vs.map (·.x.length)) keep)
      (cutLike (cutVs vs (cutLens (vs.map (·.x.length)) keep)) pt) = openvOuts vs keep pt := by
  rw [openvOuts_eq, cutLike_eq, ← join_ov keep pt vs 0, Nat.sub_zero, Nat.zero_min]

/-! ## The tag in the last nonempty input -/
theorem tails_append : ∀ (A B : List IoBuf) (la lb : List Nat), la.length = A.length →
    tails (A ++ B) (la ++ lb) = tails A la ∗ tails B lb
  | [], B, [], lb, _ => by simp [tails, emp_sepConj]
  | [], _, _ :: _, _, h => by simp at h
  | _ :: _, _, [], _, h => by simp at h
  | v :: A, B, l :: la, lb, h => by
    simp only [List.cons_append, tails]
    rw [tails_append A B la lb (by simpa using h), sepConj_assoc]

theorem lastIn_split : ∀ (R : List IoBuf) (e : Seg), lastIn (R.reverse.map segOf) = some e →
    ∃ (P : List IoBuf) (v : IoBuf) (Z : List IoBuf), R.reverse = P ++ v :: Z ∧ segOf v = e ∧
      ∀ z ∈ Z, z.x = []
  | [], e, h => by simp [lastIn] at h
  | w :: R, e, h => by
    rw [List.reverse_cons, List.map_append, List.map_singleton, lastIn_snoc] at h
    by_cases hw : (segOf w).x = []
    · rw [if_pos hw] at h
      obtain ⟨P, v, Z, e1, e2, e3⟩ := lastIn_split R e h
      refine ⟨P, v, Z ++ [w], by rw [List.reverse_cons, e1]; simp, e2, fun z hz => ?_⟩
      rcases List.mem_append.mp hz with hz | hz
      · exact e3 z hz
      · simp at hz; subst hz; exact hw
    · rw [if_neg hw] at h
      cases h
      exact ⟨R.reverse, w, [], by simp, rfl, by simp⟩

/-- When the tag lies in the last nonempty input (`noCopy`), it is that input's tail. -/
theorem tag_tail (vs : List IoBuf) (tl : Nat) (out : BitVec 64)
    (hnc : noCopy (vs.map segOf) tl = true) :
    ∃ v ∈ vs, ∃ Rest : SepProp,
      tails vs (cutLens (vs.map (·.x.length)) ((inputs vs).length - tl)) =
        tailP v (v.x.length - tl) ∗ Rest ∧
      sufPtr (vs.map segOf) tl out = v.inp + BitVec.ofNat 64 (v.x.length - tl) ∧
      (inputs vs).drop ((inputs vs).length - tl) = v.x.drop (v.x.length - tl) ∧
      tl ≤ v.x.length := by
  unfold noCopy at hnc
  rcases hl : lastIn (vs.map segOf) with _ | e
  · rw [hl] at hnc; cases hnc
  rw [hl] at hnc
  have htl : tl ≤ e.x.length := by simpa using hnc
  obtain ⟨P, v, Z, e1, e2, e3⟩ := lastIn_split vs.reverse e (by rw [List.reverse_reverse]; exact hl)
  rw [List.reverse_reverse] at e1
  subst e1 e2
  have hx : (segOf v).x = v.x := rfl
  rw [hx] at htl
  have hZ : inputs Z = [] := by
    simp only [inputs, List.flatMap_eq_nil_iff]; exact e3
  have hZl : (Z.map (·.x.length)).sum = 0 := by
    rw [← inputs_length, hZ]; rfl
  have hall : inputs (P ++ v :: Z) = segAll (P.map segOf ++ [segOf v] ++ Z.map segOf) := by
    rw [← segAll_segOf]; simp
  have hlen : (inputs (P ++ v :: Z)).length = (P.map (·.x.length)).sum + v.x.length := by
    rw [inputs_length, List.map_append, List.sum_append, List.map_cons, List.sum_cons, hZl]
    omega
  have hkeep : (inputs (P ++ v :: Z)).length - tl = (P.map (·.x.length)).sum + (v.x.length - tl) := by
    omega
  refine ⟨v, by simp, tails P (P.map (·.x.length)) ∗ tails Z (List.replicate (Z.map (·.x.length)).length 0),
    ?_, ?_, ?_, htl⟩
  · rw [hkeep, List.map_append, List.map_cons, cutLens_mid, tails_append _ _ _ _ (by simp), tails]
    ac_rfl
  · unfold sufPtr
    rw [hl]; exact if_pos htl
  · have := segAll_drop (P.map segOf) (Z.map segOf) (segOf v) v.x.length tl rfl htl
    rw [hkeep, hall, show (P.map (·.x.length)).sum = (lensOf (P.map segOf)).sum by rw [lensOf_segOf], this,
      segAll_segOf, hZ, List.append_nil]
    rfl

end ChachaPolyPubfam.Open.PartG
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartG
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw ChachaPolyPubfam.Open.PartE
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
/-! # Part G: `EVP_AEAD_CTX_openv`, prologue and epilogue

Indices 0–12 (the twelve saved registers at `T = sp - 0x60`, `sp := T - 0x210`, `x20 := n`,
`x19 := out_total_bytes`, `x21 := iovec`, `x24 := 24 n`) and 77–84. -/
theorem slO : Slice 0x2008 wO := PartG.sl_O

/-- The twelve saved registers at `T`. -/
def SavedO (T : BitVec 64) (r : BitVec 5 → BitVec 64) : SepProp :=
  ((T ↦₆₄ r 29#5) ∗ ((T + 8#64) ↦₆₄ r 30#5)) ∗
  (((T + 16#64) ↦₆₄ r 28#5) ∗ ((T + 16#64 + 8#64) ↦₆₄ r 27#5)) ∗
  (((T + 32#64) ↦₆₄ r 26#5) ∗ ((T + 32#64 + 8#64) ↦₆₄ r 25#5)) ∗
  (((T + 48#64) ↦₆₄ r 24#5) ∗ ((T + 48#64 + 8#64) ↦₆₄ r 23#5)) ∗
  (((T + 64#64) ↦₆₄ r 22#5) ∗ ((T + 64#64 + 8#64) ↦₆₄ r 21#5)) ∗
  (((T + 80#64) ↦₆₄ r 20#5) ∗ ((T + 80#64 + 8#64) ↦₆₄ r 19#5))

theorem split96 {m : Memory} {T : BitVec 64} {F : SepProp} (hm : m ⊨ memRegion T 96 ∗ F) :
    m ⊨ memRegion T 16 ∗ memRegion (T + 16#64) 16 ∗ memRegion (T + 32#64) 16 ∗
      memRegion (T + 48#64) 16 ∗ memRegion (T + 64#64) 16 ∗ memRegion (T + 80#64) 16 ∗ F := by
  have h1 := sat_split (a := T) 16 80 (by omega) hm
  rw [show T + BitVec.ofNat 64 16 = T + 16#64 from rfl] at h1
  have h2 := sat_split (a := T + 16#64) 16 64 (by omega) (Satisfies.of_eq h1 (by ac_rfl) :
    m ⊨ memRegion (T + 16#64) 80 ∗ (memRegion T 16 ∗ F))
  rw [show T + 16#64 + BitVec.ofNat 64 16 = T + 32#64 by bv_omega] at h2
  have h3 := sat_split (a := T + 32#64) 16 48 (by omega) (Satisfies.of_eq h2 (by ac_rfl) :
    m ⊨ memRegion (T + 32#64) 64 ∗ (memRegion (T + 16#64) 16 ∗ memRegion T 16 ∗ F))
  rw [show T + 32#64 + BitVec.ofNat 64 16 = T + 48#64 by bv_omega] at h3
  have h4 := sat_split (a := T + 48#64) 16 32 (by omega) (Satisfies.of_eq h3 (by ac_rfl) :
    m ⊨ memRegion (T + 48#64) 48 ∗ (memRegion (T + 32#64) 16 ∗ memRegion (T + 16#64) 16 ∗
      memRegion T 16 ∗ F))
  rw [show T + 48#64 + BitVec.ofNat 64 16 = T + 64#64 by bv_omega] at h4
  have h5 := sat_split (a := T + 64#64) 16 16 (by omega) (Satisfies.of_eq h4 (by ac_rfl) :
    m ⊨ memRegion (T + 64#64) 32 ∗ (memRegion (T + 48#64) 16 ∗ memRegion (T + 32#64) 16 ∗
      memRegion (T + 16#64) 16 ∗ memRegion T 16 ∗ F))
  rw [show T + 64#64 + BitVec.ofNat 64 16 = T + 80#64 by bv_omega] at h5
  exact Satisfies.of_eq h5 (by ac_rfl)

theorem merge96 {m : Memory} {T : BitVec 64} {F : SepProp}
    (hm : m ⊨ memRegion T 16 ∗ memRegion (T + 16#64) 16 ∗ memRegion (T + 32#64) 16 ∗
      memRegion (T + 48#64) 16 ∗ memRegion (T + 64#64) 16 ∗ memRegion (T + 80#64) 16 ∗ F) :
    m ⊨ memRegion T 96 ∗ F := by
  have h1 := sat_merge (a := T + 64#64) (b := T + 80#64) (n := 16) (k := 16) (by bv_omega) (by omega)
    (by omega) (Satisfies.of_eq hm (by ac_rfl) : m ⊨ memRegion (T + 64#64) 16 ∗
      memRegion (T + 80#64) 16 ∗ (memRegion T 16 ∗ memRegion (T + 16#64) 16 ∗ memRegion (T + 32#64) 16 ∗
      memRegion (T + 48#64) 16 ∗ F))
  have h2 := sat_merge (a := T + 48#64) (b := T + 64#64) (n := 16) (k := 32) (by bv_omega) (by omega)
    (by omega) (Satisfies.of_eq h1 (by ac_rfl) : m ⊨ memRegion (T + 48#64) 16 ∗
      memRegion (T + 64#64) (16 + 16) ∗ (memRegion T 16 ∗ memRegion (T + 16#64) 16 ∗
      memRegion (T + 32#64) 16 ∗ F))
  have h3 := sat_merge (a := T + 32#64) (b := T + 48#64) (n := 16) (k := 48) (by bv_omega) (by omega)
    (by omega) (Satisfies.of_eq h2 (by ac_rfl) : m ⊨ memRegion (T + 32#64) 16 ∗
      memRegion (T + 48#64) (16 + 32) ∗ (memRegion T 16 ∗ memRegion (T + 16#64) 16 ∗ F))
  have h4 := sat_merge (a := T + 16#64) (b := T + 32#64) (n := 16) (k := 64) (by bv_omega) (by omega)
    (by omega) (Satisfies.of_eq h3 (by ac_rfl) : m ⊨ memRegion (T + 16#64) 16 ∗
      memRegion (T + 32#64) (16 + 48) ∗ (memRegion T 16 ∗ F))
  exact sat_merge (a := T) (b := T + 16#64) (n := 16) (k := 80) rfl (by omega) (by omega)
    (Satisfies.of_eq h4 (by ac_rfl) : m ⊨ memRegion T 16 ∗ memRegion (T + 16#64) (16 + 64) ∗ F)

theorem savedO_region {m : Memory} {T : BitVec 64} {r : BitVec 5 → BitVec 64} {F : SepProp}
    (hm : m ⊨ SavedO T r ∗ F) : m ⊨ memRegion T 96 ∗ F := by
  unfold SavedO at hm
  have a1 := sat_cells2_region (Satisfies.of_eq hm (by ac_rfl) : m ⊨ (T ↦₆₄ r 29#5) ∗
    ((T + 8#64) ↦₆₄ r 30#5) ∗ ((((T + 16#64) ↦₆₄ r 28#5) ∗ ((T + 16#64 + 8#64) ↦₆₄ r 27#5)) ∗
    (((T + 32#64) ↦₆₄ r 26#5) ∗ ((T + 32#64 + 8#64) ↦₆₄ r 25#5)) ∗
    (((T + 48#64) ↦₆₄ r 24#5) ∗ ((T + 48#64 + 8#64) ↦₆₄ r 23#5)) ∗
    (((T + 64#64) ↦₆₄ r 22#5) ∗ ((T + 64#64 + 8#64) ↦₆₄ r 21#5)) ∗
    (((T + 80#64) ↦₆₄ r 20#5) ∗ ((T + 80#64 + 8#64) ↦₆₄ r 19#5)) ∗ F))
  have a2 := sat_cells2_region (Satisfies.of_eq a1 (by ac_rfl) : m ⊨ ((T + 16#64) ↦₆₄ r 28#5) ∗
    ((T + 16#64 + 8#64) ↦₆₄ r 27#5) ∗ (memRegion T 16 ∗
    (((T + 32#64) ↦₆₄ r 26#5) ∗ ((T + 32#64 + 8#64) ↦₆₄ r 25#5)) ∗
    (((T + 48#64) ↦₆₄ r 24#5) ∗ ((T + 48#64 + 8#64) ↦₆₄ r 23#5)) ∗
    (((T + 64#64) ↦₆₄ r 22#5) ∗ ((T + 64#64 + 8#64) ↦₆₄ r 21#5)) ∗
    (((T + 80#64) ↦₆₄ r 20#5) ∗ ((T + 80#64 + 8#64) ↦₆₄ r 19#5)) ∗ F))
  have a3 := sat_cells2_region (Satisfies.of_eq a2 (by ac_rfl) : m ⊨ ((T + 32#64) ↦₆₄ r 26#5) ∗
    ((T + 32#64 + 8#64) ↦₆₄ r 25#5) ∗ (memRegion (T + 16#64) 16 ∗ memRegion T 16 ∗
    (((T + 48#64) ↦₆₄ r 24#5) ∗ ((T + 48#64 + 8#64) ↦₆₄ r 23#5)) ∗
    (((T + 64#64) ↦₆₄ r 22#5) ∗ ((T + 64#64 + 8#64) ↦₆₄ r 21#5)) ∗
    (((T + 80#64) ↦₆₄ r 20#5) ∗ ((T + 80#64 + 8#64) ↦₆₄ r 19#5)) ∗ F))
  have a4 := sat_cells2_region (Satisfies.of_eq a3 (by ac_rfl) : m ⊨ ((T + 48#64) ↦₆₄ r 24#5) ∗
    ((T + 48#64 + 8#64) ↦₆₄ r 23#5) ∗ (memRegion (T + 32#64) 16 ∗ memRegion (T + 16#64) 16 ∗
    memRegion T 16 ∗
    (((T + 64#64) ↦₆₄ r 22#5) ∗ ((T + 64#64 + 8#64) ↦₆₄ r 21#5)) ∗
    (((T + 80#64) ↦₆₄ r 20#5) ∗ ((T + 80#64 + 8#64) ↦₆₄ r 19#5)) ∗ F))
  have a5 := sat_cells2_region (Satisfies.of_eq a4 (by ac_rfl) : m ⊨ ((T + 64#64) ↦₆₄ r 22#5) ∗
    ((T + 64#64 + 8#64) ↦₆₄ r 21#5) ∗ (memRegion (T + 48#64) 16 ∗ memRegion (T + 32#64) 16 ∗
    memRegion (T + 16#64) 16 ∗ memRegion T 16 ∗
    (((T + 80#64) ↦₆₄ r 20#5) ∗ ((T + 80#64 + 8#64) ↦₆₄ r 19#5)) ∗ F))
  have a6 := sat_cells2_region (Satisfies.of_eq a5 (by ac_rfl) : m ⊨ ((T + 80#64) ↦₆₄ r 20#5) ∗
    ((T + 80#64 + 8#64) ↦₆₄ r 19#5) ∗ (memRegion (T + 64#64) 16 ∗ memRegion (T + 48#64) 16 ∗
    memRegion (T + 32#64) 16 ∗ memRegion (T + 16#64) 16 ∗ memRegion T 16 ∗ F))
  exact merge96 (Satisfies.of_eq a6 (by ac_rfl))

/-- The registers after the prologue. -/
def ProO (r r' : BitVec 5 → BitVec 64) (T : BitVec 64) : Prop :=
  r' 20#5 = r 2#5 ∧ r' 19#5 = r 3#5 ∧ r' 21#5 = r 1#5 ∧
  r' 24#5 = BitVec.ofNat 64 (24 * (r 2#5).toNat) ∧ r' 29#5 = T ∧
  KeepX [8#5, 19#5, 20#5, 21#5, 24#5, 29#5] r' r

theorem stp_pair {m : Memory} {a : BitVec 64} {F : SepProp} (x y : BitVec 64)
    (hm : m ⊨ memRegion a 16 ∗ F) :
    m.canWrite a 8 = true ∧ m.canWrite (a + 8#64) 8 = true ∧
      ((m.write64 a x).write64 (a + 8#64) y ⊨ ((a ↦₆₄ x) ∗ ((a + 8#64) ↦₆₄ y)) ∗ F) := by
  obtain ⟨u, w, h1⟩ := sat_cells2 hm
  obtain ⟨c1, c2, h2⟩ := stp_sat (x := x) (y := y) h1
  exact ⟨c1, c2, Satisfies.of_eq h2 (by ac_rfl)⟩

/-- The prologue, indices 0–12. -/
theorem ov_pro (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {m : Memory} (hC : (P pl ex).CodeLoaded m) {r : BitVec 5 → BitVec 64} {sp : BitVec 64}
    {ps : PState} {v : BitVec 5 → BitVec 128} {F : SepProp} {Q : State → Prop}
    (hal : sp &&& 0b1111#64 = 0#64) (hm : m ⊨ memRegion (sp - 96#64) 96 ∗ F)
    (hk : ∀ (m' : Memory) (r' : BitVec 5 → BitVec 64), (P pl ex).CodeLoaded m' →
      (m' ⊨ SavedO (sp - 96#64) r ∗ F) → ProO r r' (sp - 96#64) →
      Reach cpu (P pl ex) (St pl s0 8252 r' (sp - 96#64 - 528#64) ps m' v) Q) :
    Reach cpu (P pl ex) (St pl s0 8200 r sp ps m v) Q := by
  have halT : (sp - 96#64) &&& 0b1111#64 = 0#64 := align_sub sp 96 (by decide) (by decide) hal
  have eT : sp + 0xffffffffffffffa0#64 = sp - 96#64 := by bv_omega
  generalize hTg : sp - 96#64 = T at hm hk halT eT
  have m1 := split96 hm
  -- 0: stp x29, x30, [sp, #-96]!
  obtain ⟨w1, w2, n0⟩ := stp_pair (r 29#5) (r 30#5) m1
  refine goC hP hrun hC slO 0 _ (by rfl)
    (ex_stp64_pre_sp 29#5 30#5 (by decide) (by decide) 0xffffffffffffffa0#64 hal
      (by rw [eT]; exact w1) (by rw [eT]; exact w2)) (fun hC0 => ?_)
  rw [A4, eT]
  rw [eT] at hC0
  generalize (m.write64 T (r 29#5)).write64 (T + 8#64) (r 30#5) = M0 at n0 hC0 ⊢
  -- 1: stp x28, x27, [sp, #16]
  obtain ⟨w1, w2, n1⟩ := stp_pair (r 28#5) (r 27#5) (Satisfies.of_eq n0 (by ac_rfl) :
    M0 ⊨ memRegion (T + 16#64) 16 ∗ (((T ↦₆₄ r 29#5) ∗ ((T + 8#64) ↦₆₄ r 30#5)) ∗
      memRegion (T + 32#64) 16 ∗ memRegion (T + 48#64) 16 ∗ memRegion (T + 64#64) 16 ∗
      memRegion (T + 80#64) 16 ∗ F))
  refine goC hP hrun hC0 slO 1 _ (by rfl)
    (ex_stp64_sp 28#5 27#5 (by decide) (by decide) 16#64 halT w1 w2) (fun hC1 => ?_)
  rw [A4]
  generalize (M0.write64 (T + 16#64) (r 28#5)).write64 (T + 16#64 + 8#64) (r 27#5) = M1 at n1 hC1 ⊢
  -- 2: mov x29, sp
  refine go hP hrun hC1 slO 2 _ (by rfl) (ex_add_gpr_sp 29#5 (by decide) 0#12) ?_
  rw [A4]
  -- 3: stp x26, x25, [sp, #32]
  obtain ⟨w1, w2, n2⟩ := stp_pair (r 26#5) (r 25#5) (Satisfies.of_eq n1 (by ac_rfl) :
    M1 ⊨ memRegion (T + 32#64) 16 ∗ ((((T + 16#64) ↦₆₄ r 28#5) ∗ ((T + 16#64 + 8#64) ↦₆₄ r 27#5)) ∗
      ((T ↦₆₄ r 29#5) ∗ ((T + 8#64) ↦₆₄ r 30#5)) ∗
      memRegion (T + 48#64) 16 ∗ memRegion (T + 64#64) 16 ∗ memRegion (T + 80#64) 16 ∗ F))
  refine goC hP hrun hC1 slO 3 _ (by rfl)
    (ex_stp_sp_v 26#5 25#5 (by decide) (by decide) 32#64 halT (x := r 26#5) (y := r 25#5)
      (by simp [upd]) (by simp [upd]) w1 w2) (fun hC3 => ?_)
  rw [A4]
  generalize (M1.write64 (T + 32#64) (r 26#5)).write64 (T + 32#64 + 8#64) (r 25#5) = M3 at n2 hC3 ⊢
  -- 4: stp x24, x23, [sp, #48]
  obtain ⟨w1, w2, n4⟩ := stp_pair (r 24#5) (r 23#5) (Satisfies.of_eq n2 (by ac_rfl) :
    M3 ⊨ memRegion (T + 48#64) 16 ∗ ((((T + 32#64) ↦₆₄ r 26#5) ∗ ((T + 32#64 + 8#64) ↦₆₄ r 25#5)) ∗
      (((T + 16#64) ↦₆₄ r 28#5) ∗ ((T + 16#64 + 8#64) ↦₆₄ r 27#5)) ∗
      ((T ↦₆₄ r 29#5) ∗ ((T + 8#64) ↦₆₄ r 30#5)) ∗
      memRegion (T + 64#64) 16 ∗ memRegion (T + 80#64) 16 ∗ F))
  refine goC hP hrun hC3 slO 4 _ (by rfl)
    (ex_stp_sp_v 24#5 23#5 (by decide) (by decide) 48#64 halT (x := r 24#5) (y := r 23#5)
      (by simp [upd]) (by simp [upd]) w1 w2) (fun hC4 => ?_)
  rw [A4]
  generalize (M3.write64 (T + 48#64) (r 24#5)).write64 (T + 48#64 + 8#64) (r 23#5) = M4 at n4 hC4 ⊢
  -- 5: stp x22, x21, [sp, #64]
  obtain ⟨w1, w2, n5⟩ := stp_pair (r 22#5) (r 21#5) (Satisfies.of_eq n4 (by ac_rfl) :
    M4 ⊨ memRegion (T + 64#64) 16 ∗ ((((T + 48#64) ↦₆₄ r 24#5) ∗ ((T + 48#64 + 8#64) ↦₆₄ r 23#5)) ∗
      (((T + 32#64) ↦₆₄ r 26#5) ∗ ((T + 32#64 + 8#64) ↦₆₄ r 25#5)) ∗
      (((T + 16#64) ↦₆₄ r 28#5) ∗ ((T + 16#64 + 8#64) ↦₆₄ r 27#5)) ∗
      ((T ↦₆₄ r 29#5) ∗ ((T + 8#64) ↦₆₄ r 30#5)) ∗ memRegion (T + 80#64) 16 ∗ F))
  refine goC hP hrun hC4 slO 5 _ (by rfl)
    (ex_stp_sp_v 22#5 21#5 (by decide) (by decide) 64#64 halT (x := r 22#5) (y := r 21#5)
      (by simp [upd]) (by simp [upd]) w1 w2) (fun hC5 => ?_)
  rw [A4]
  generalize (M4.write64 (T + 64#64) (r 22#5)).write64 (T + 64#64 + 8#64) (r 21#5) = M5 at n5 hC5 ⊢
  -- 6: stp x20, x19, [sp, #80]
  obtain ⟨w1, w2, n6⟩ := stp_pair (r 20#5) (r 19#5) (Satisfies.of_eq n5 (by ac_rfl) :
    M5 ⊨ memRegion (T + 80#64) 16 ∗ ((((T + 64#64) ↦₆₄ r 22#5) ∗ ((T + 64#64 + 8#64) ↦₆₄ r 21#5)) ∗
      (((T + 48#64) ↦₆₄ r 24#5) ∗ ((T + 48#64 + 8#64) ↦₆₄ r 23#5)) ∗
      (((T + 32#64) ↦₆₄ r 26#5) ∗ ((T + 32#64 + 8#64) ↦₆₄ r 25#5)) ∗
      (((T + 16#64) ↦₆₄ r 28#5) ∗ ((T + 16#64 + 8#64) ↦₆₄ r 27#5)) ∗
      ((T ↦₆₄ r 29#5) ∗ ((T + 8#64) ↦₆₄ r 30#5)) ∗ F))
  refine goC hP hrun hC5 slO 6 _ (by rfl)
    (ex_stp_sp_v 20#5 19#5 (by decide) (by decide) 80#64 halT (x := r 20#5) (y := r 19#5)
      (by simp [upd]) (by simp [upd]) w1 w2) (fun hC6 => ?_)
  rw [A4]
  generalize (M5.write64 (T + 80#64) (r 20#5)).write64 (T + 80#64 + 8#64) (r 19#5) = M6 at n6 hC6 ⊢
  -- 7: sub sp, sp, #0x210
  refine go hP hrun hC6 slO 7 _ (by rfl) (ex_sub_sp 0x210#12) ?_
  rw [A4, show (0x210#12 : BitVec 12).zeroExtend 64 = 528#64 from rfl]
  -- 8: add x8, x2, x2, lsl #1
  refine go hP hrun hC6 slO 8 _ (by rfl)
    (ex_add_shift 8#5 2#5 2#5 (by decide) (by decide) (by decide) .LSL 1) ?_
  rw [A4]
  -- 9-11: mov x20, x2; mov x19, x3; mov x21, x1
  refine go hP hrun hC6 slO 9 _ (by rfl) (ex_mov 20#5 2#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC6 slO 10 _ (by rfl) (ex_mov 19#5 3#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC6 slO 11 _ (by rfl) (ex_mov 21#5 1#5 (by decide) (by decide)) ?_
  rw [A4]
  -- 12: lsl x24, x8, #3
  refine go hP hrun hC6 slO 12 _ (by rfl) (ex_bitfield .UBFM 24#5 8#5 (by decide) (by decide) 61 60) ?_
  rw [A4, lsl3']
  refine hk M6 _ hC6 (by unfold SavedO; exact Satisfies.of_eq n6 (by ac_rfl)) ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [upd_apply, BitVec.reduceEq, if_false, if_true, ↓reduceIte]
  · simp only [upd_apply, BitVec.reduceEq, if_false, if_true, ↓reduceIte]
  · simp only [upd_apply, BitVec.reduceEq, if_false, if_true, ↓reduceIte]
  · simp only [upd_apply, BitVec.reduceEq, if_false, if_true, ↓reduceIte, shift64]
    exact ofNat24 _
  · simp only [upd_apply, BitVec.reduceEq, if_false, if_true, ↓reduceIte]
    rw [show ((0#12 : BitVec 12).zeroExtend 64 : BitVec 64) = 0#64 from rfl, BitVec.add_zero]
  · refine KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide)
      (KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide)
      (KeepX.refl _ _))))))

/-- The epilogue, indices 77–84. -/
theorem ov_epi (hP : bsslAeadLib.Placeable pl) {s1 : State} (hrun : s1.status = .Running)
    {m : Memory} (hC : (P pl ex).CodeLoaded m) {r r0 : BitVec 5 → BitVec 64} {T : BitVec 64}
    {ps : PState} {v : BitVec 5 → BitVec 128} {F : SepProp} {Q : State → Prop}
    (hal : T &&& 0b1111#64 = 0#64) (hm : m ⊨ SavedO T r0 ∗ F)
    (hQ : ∀ r' : BitVec 5 → BitVec 64, r' 0#5 = r 0#5 →
      (∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 31 → r' k = r0 k) →
      Q (mkS s1 (r0 30#5) r' (T + 96#64) ps m v)) :
    Reach cpu (P pl ex) (St pl s1 8508 r (T - 528#64) ps m v) Q := by
  unfold SavedO at hm
  refine go hP hrun hC slO 77 _ (by rfl) (ex_add_sp 0x210#12) ?_
  rw [A4, show T - 528#64 + (0x210#12 : BitVec 12).zeroExtend 64 = T by
    rw [show ((0x210#12 : BitVec 12).zeroExtend 64 : BitVec 64) = 528#64 from rfl]; bv_omega]
  obtain ⟨x20, c20, x19, c19⟩ := pop2 (Satisfies.of_eq hm (by ac_rfl) : m ⊨ ((T + 80#64) ↦₆₄ r0 20#5) ∗
    ((T + 80#64 + 8#64) ↦₆₄ r0 19#5) ∗ (((T ↦₆₄ r0 29#5) ∗ ((T + 8#64) ↦₆₄ r0 30#5)) ∗
    (((T + 16#64) ↦₆₄ r0 28#5) ∗ ((T + 16#64 + 8#64) ↦₆₄ r0 27#5)) ∗
    (((T + 32#64) ↦₆₄ r0 26#5) ∗ ((T + 32#64 + 8#64) ↦₆₄ r0 25#5)) ∗
    (((T + 48#64) ↦₆₄ r0 24#5) ∗ ((T + 48#64 + 8#64) ↦₆₄ r0 23#5)) ∗
    (((T + 64#64) ↦₆₄ r0 22#5) ∗ ((T + 64#64 + 8#64) ↦₆₄ r0 21#5)) ∗ F))
  obtain ⟨x22, c22, x21, c21⟩ := pop2 (Satisfies.of_eq hm (by ac_rfl) : m ⊨ ((T + 64#64) ↦₆₄ r0 22#5) ∗
    ((T + 64#64 + 8#64) ↦₆₄ r0 21#5) ∗ (((T ↦₆₄ r0 29#5) ∗ ((T + 8#64) ↦₆₄ r0 30#5)) ∗
    (((T + 16#64) ↦₆₄ r0 28#5) ∗ ((T + 16#64 + 8#64) ↦₆₄ r0 27#5)) ∗
    (((T + 32#64) ↦₆₄ r0 26#5) ∗ ((T + 32#64 + 8#64) ↦₆₄ r0 25#5)) ∗
    (((T + 48#64) ↦₆₄ r0 24#5) ∗ ((T + 48#64 + 8#64) ↦₆₄ r0 23#5)) ∗
    (((T + 80#64) ↦₆₄ r0 20#5) ∗ ((T + 80#64 + 8#64) ↦₆₄ r0 19#5)) ∗ F))
  obtain ⟨x24, c24, x23, c23⟩ := pop2 (Satisfies.of_eq hm (by ac_rfl) : m ⊨ ((T + 48#64) ↦₆₄ r0 24#5) ∗
    ((T + 48#64 + 8#64) ↦₆₄ r0 23#5) ∗ (((T ↦₆₄ r0 29#5) ∗ ((T + 8#64) ↦₆₄ r0 30#5)) ∗
    (((T + 16#64) ↦₆₄ r0 28#5) ∗ ((T + 16#64 + 8#64) ↦₆₄ r0 27#5)) ∗
    (((T + 32#64) ↦₆₄ r0 26#5) ∗ ((T + 32#64 + 8#64) ↦₆₄ r0 25#5)) ∗
    (((T + 64#64) ↦₆₄ r0 22#5) ∗ ((T + 64#64 + 8#64) ↦₆₄ r0 21#5)) ∗
    (((T + 80#64) ↦₆₄ r0 20#5) ∗ ((T + 80#64 + 8#64) ↦₆₄ r0 19#5)) ∗ F))
  obtain ⟨x26, c26, x25, c25⟩ := pop2 (Satisfies.of_eq hm (by ac_rfl) : m ⊨ ((T + 32#64) ↦₆₄ r0 26#5) ∗
    ((T + 32#64 + 8#64) ↦₆₄ r0 25#5) ∗ (((T ↦₆₄ r0 29#5) ∗ ((T + 8#64) ↦₆₄ r0 30#5)) ∗
    (((T + 16#64) ↦₆₄ r0 28#5) ∗ ((T + 16#64 + 8#64) ↦₆₄ r0 27#5)) ∗
    (((T + 48#64) ↦₆₄ r0 24#5) ∗ ((T + 48#64 + 8#64) ↦₆₄ r0 23#5)) ∗
    (((T + 64#64) ↦₆₄ r0 22#5) ∗ ((T + 64#64 + 8#64) ↦₆₄ r0 21#5)) ∗
    (((T + 80#64) ↦₆₄ r0 20#5) ∗ ((T + 80#64 + 8#64) ↦₆₄ r0 19#5)) ∗ F))
  obtain ⟨x28, c28, x27, c27⟩ := pop2 (Satisfies.of_eq hm (by ac_rfl) : m ⊨ ((T + 16#64) ↦₆₄ r0 28#5) ∗
    ((T + 16#64 + 8#64) ↦₆₄ r0 27#5) ∗ (((T ↦₆₄ r0 29#5) ∗ ((T + 8#64) ↦₆₄ r0 30#5)) ∗
    (((T + 32#64) ↦₆₄ r0 26#5) ∗ ((T + 32#64 + 8#64) ↦₆₄ r0 25#5)) ∗
    (((T + 48#64) ↦₆₄ r0 24#5) ∗ ((T + 48#64 + 8#64) ↦₆₄ r0 23#5)) ∗
    (((T + 64#64) ↦₆₄ r0 22#5) ∗ ((T + 64#64 + 8#64) ↦₆₄ r0 21#5)) ∗
    (((T + 80#64) ↦₆₄ r0 20#5) ∗ ((T + 80#64 + 8#64) ↦₆₄ r0 19#5)) ∗ F))
  obtain ⟨x29, c29, x30, c30⟩ := pop2 (Satisfies.of_eq hm (by ac_rfl) : m ⊨ (T ↦₆₄ r0 29#5) ∗
    ((T + 8#64) ↦₆₄ r0 30#5) ∗ ((((T + 16#64) ↦₆₄ r0 28#5) ∗ ((T + 16#64 + 8#64) ↦₆₄ r0 27#5)) ∗
    (((T + 32#64) ↦₆₄ r0 26#5) ∗ ((T + 32#64 + 8#64) ↦₆₄ r0 25#5)) ∗
    (((T + 48#64) ↦₆₄ r0 24#5) ∗ ((T + 48#64 + 8#64) ↦₆₄ r0 23#5)) ∗
    (((T + 64#64) ↦₆₄ r0 22#5) ∗ ((T + 64#64 + 8#64) ↦₆₄ r0 21#5)) ∗
    (((T + 80#64) ↦₆₄ r0 20#5) ∗ ((T + 80#64 + 8#64) ↦₆₄ r0 19#5)) ∗ F))
  refine go hP hrun hC slO 78 _ (by rfl)
    (ex_ldp64_sp 20#5 19#5 (by decide) (by decide) 80#64 hal c20 c19) ?_
  rw [A4, x20, x19]
  refine go hP hrun hC slO 79 _ (by rfl)
    (ex_ldp64_sp 22#5 21#5 (by decide) (by decide) 64#64 hal c22 c21) ?_
  rw [A4, x22, x21]
  refine go hP hrun hC slO 80 _ (by rfl)
    (ex_ldp64_sp 24#5 23#5 (by decide) (by decide) 48#64 hal c24 c23) ?_
  rw [A4, x24, x23]
  refine go hP hrun hC slO 81 _ (by rfl)
    (ex_ldp64_sp 26#5 25#5 (by decide) (by decide) 32#64 hal c26 c25) ?_
  rw [A4, x26, x25]
  refine go hP hrun hC slO 82 _ (by rfl)
    (ex_ldp64_sp 28#5 27#5 (by decide) (by decide) 16#64 hal c28 c27) ?_
  rw [A4, x28, x27]
  refine go hP hrun hC slO 83 _ (by rfl)
    (ex_ldp64_post_sp 29#5 30#5 (by decide) (by decide) 0x60#64 hal c29 c30) ?_
  rw [A4, x29, x30]
  refine go hP hrun hC slO 84 _ (by rfl) ex_ret ?_
  rw [upd_same]
  refine Reach.done (hQ _ (by simp [upd]) ?_)
  intro k h1 h2
  have hk : k = BitVec.ofNat 5 k.toNat := by simp
  generalize hj : k.toNat = j at hk h1 h2
  subst hk
  interval_cases j <;> simp [upd]

end ChachaPolyPubfam.Open.PartG
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartG
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw ChachaPolyPubfam.Open.PartE VerifiedLibraries.Musl
variable {cpu : V2.Cpu} {ex : String → Option (State → State)}
/-! # Part G: `EVP_AEAD_CTX_openv`, the zeroing loop and the end

Indices 63–74 (for each iovec of the caller's array with a nonzero length, `memset(out, 0, len)`;
adapted from Part E's zeroing loop: `x20` the count then the cursor, `x24` the byte counter, `x21` the
array), 75 (`*out_total_bytes = 0`), 76 (`w0 := w22`) and the epilogue. -/
/-! ## The end -/
/-- Index 76 and the epilogue. -/
theorem ov_end_ok {env : LibEnv} (hP : bsslAeadLib.Placeable env.pl) {s1 : State}
    (hrun : s1.status = .Running) {m : Memory} (hC : (P env.pl ex).CodeLoaded m)
    {r r0 : BitVec 5 → BitVec 64} {T : BitVec 64} {ps : PState} {v : BitVec 5 → BitVec 128}
    {F : SepProp} {Q : State → Prop}
    (hal : T &&& 0b1111#64 = 0#64) (hm : m ⊨ SavedO T r0 ∗ F)
    (hQ : ∀ r' : BitVec 5 → BitVec 64, r' 0#5 = ((r 22#5).truncate 32).zeroExtend 64 →
      (∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 31 → r' k = r0 k) →
      Q (mkS s1 (r0 30#5) r' (T + 96#64) ps m v)) :
    Reach cpu (P env.pl ex) (St env.pl s1 8504 r (T - 528#64) ps m v) Q := by
  refine go hP hrun hC slO 76 _ (by rfl) (PartE.ex_mov32 0#5 22#5 (by decide) (by decide)) ?_
  rw [A4]
  refine ov_epi hP hrun hC hal hm (fun r' e0 ek => hQ r' (by rw [e0]; simp [upd]) ek)

/-- Index 75 (`*out_total_bytes = 0`), 76 and the epilogue. -/
theorem ov_end_fail {env : LibEnv} (hP : bsslAeadLib.Placeable env.pl) {s1 : State}
    (hrun : s1.status = .Running) {m : Memory} (hC : (P env.pl ex).CodeLoaded m)
    {r r0 : BitVec 5 → BitVec 64} {T lenp : BitVec 64} {ps : PState} {v : BitVec 5 → BitVec 128}
    {lc : List (BitVec 8)} {F : SepProp} {Q : State → Prop}
    (hal : T &&& 0b1111#64 = 0#64) (h19 : r 19#5 = lenp) (hlc : lc.length = 8)
    (hm : m ⊨ (lenp ↦ₛ lc) ∗ SavedO T r0 ∗ F)
    (hQ : ∀ (r' : BitVec 5 → BitVec 64) (m' : Memory), r' 0#5 = ((r 22#5).truncate 32).zeroExtend 64 →
      (∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 31 → r' k = r0 k) →
      (m' ⊨ (lenp ↦ₛ zeros 8) ∗ SavedO T r0 ∗ F) → (P env.pl ex).CodeLoaded m' →
      Q (mkS s1 (r0 30#5) r' (T + 96#64) ps m' v)) :
    Reach cpu (P env.pl ex) (St env.pl s1 8500 r (T - 528#64) ps m v) Q := by
  have h1 := sat_bytes_region 8 hlc hm
  obtain ⟨w, h2⟩ := sat_cell h1
  have hw := (sat64_read h2).2.2
  have h3 := sat64_write h2 0#64
  refine goC hP hrun hC slO 75 _ (by rfl)
    (ex_str64_xzr 19#5 (by decide) 0#64 (by rw [BitVec.add_zero, h19]; exact hw)) (fun hC1 => ?_)
  rw [A4]
  rw [pointsTo64_eq_bytes, unpack64_zero] at h3
  have h3' : m.write64 (r 19#5 + 0#64) 0#64 ⊨ (lenp ↦ₛ zeros 8) ∗ SavedO T r0 ∗ F := by
    rw [BitVec.add_zero, h19]; exact h3
  exact ov_end_ok hP hrun hC1 hal (Satisfies.of_eq h3' (by ac_rfl) :
      _ ⊨ SavedO T r0 ∗ ((lenp ↦ₛ zeros 8) ∗ F))
    (fun r' e0 ek => hQ r' _ e0 ek h3' hC1)

/-! ## The zeroing loop -/
/-- Registers `19`–`29` other than `20`, `24` as in `r0`. -/
def KRo (r r0 : BitVec 5 → BitVec 64) : Prop :=
  ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → k ≠ 20#5 → k ≠ 24#5 → r k = r0 k

theorem KRo.refl (r : BitVec 5 → BitVec 64) : KRo r r := fun _ _ _ _ _ => rfl

theorem KRo.trans {r1 r2 r3 : BitVec 5 → BitVec 64} (h1 : KRo r1 r2) (h2 : KRo r2 r3) : KRo r1 r3 :=
  fun k a b c d => (h1 k a b c d).trans (h2 k a b c d)

theorem KRo.upd_low {r r0 : BitVec 5 → BitVec 64} {i : BitVec 5} (x : BitVec 64) (hi : i.toNat < 19)
    (h : KRo r r0) : KRo (upd r i x) r0 := by
  intro k a b c d
  have : k ≠ i := by rintro rfl; omega
  rw [upd_ne _ _ this]; exact h k a b c d

theorem KRo.upd_20 {r r0 : BitVec 5 → BitVec 64} (x : BitVec 64) (h : KRo r r0) : KRo (upd r 20#5 x) r0 := by
  intro k a b c d
  rw [upd_ne _ _ c]; exact h k a b c d

theorem KRo.upd_24 {r r0 : BitVec 5 → BitVec 64} (x : BitVec 64) (h : KRo r r0) : KRo (upd r 24#5 x) r0 := by
  intro k a b c d
  rw [upd_ne _ _ d]; exact h k a b c d

theorem KRo.upd_30 {r r0 : BitVec 5 → BitVec 64} (x : BitVec 64) (h : KRo r r0) : KRo (upd r 30#5 x) r0 := by
  intro k a b c d
  have : k ≠ 30#5 := by rintro rfl; simp at b
  rw [upd_ne _ _ this]; exact h k a b c d

theorem KRo.of_ret {p : Program} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {v : BitVec 5 → BitVec 128}
    {sf : State} (h : Ret p r sp v sf) : KRo sf.regs.regs r :=
  fun k a b _ _ => h.kept k a b

/-- The goal at index 75, after the zeroing loop. -/
abbrev ZKo (env : LibEnv) (S : BitVec 64) (zs : List (BitVec 64 × Nat))
    (F : SepProp) (r0 : BitVec 5 → BitVec 64) (v0 : BitVec 5 → BitVec 128) (Q : State → Prop) : Prop :=
  ∀ (s2 : State) (r' : BitVec 5 → BitVec 64) (ps' : PState) (m' : Memory)
    (v' : BitVec 5 → BitVec 128), s2.status = .Running → (P env.pl ex).CodeLoaded m' →
    (m' ⊨ ZPost zs ∗ memRegion (S - 4096#64) 4096 ∗ F) →
    KRo r' r0 → VK v' v0 → Reach cpu (P env.pl ex) (St env.pl s2 8500 r' S ps' m' v') Q

abbrev ZNo (env : LibEnv) (S iv : BitVec 64) (zs : List (BitVec 64 × Nat))
    (F : SepProp) (r0 : BitVec 5 → BitVec 64) (v0 : BitVec 5 → BitVec 128) (Q : State → Prop)
    (j i : Nat) : Prop :=
  ∀ j', j = j' + 1 → ∀ (s1 : State) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
    (v : BitVec 5 → BitVec 128), s1.status = .Running → (P env.pl ex).CodeLoaded m →
    r 20#5 = iv + BitVec.ofNat 64 (24 * (i + 1) + 16) → r 24#5 = BitVec.ofNat 64 (24 * (j' + 1)) →
    KRo r r0 → VK v v0 →
    (m ⊨ ZPost (zs.take (i + 1)) ∗ ZPre (zs.drop (i + 1)) ∗ ZT S ∗ F) →
    Reach cpu (P env.pl ex) (St env.pl s1 8476 r S ps m v) Q

theorem zo_next {env : LibEnv} (hE : EnvOk cpu env ex) {S iv : BitVec 64}
    {zs : List (BitVec 64 × Nat)} {F : SepProp} {r0 : BitVec 5 → BitVec 64}
    {v0 : BitVec 5 → BitVec 128} {Q : State → Prop}
    (hL : 24 * zs.length < 2 ^ 64)
    (hk : ZKo (ex := ex) (cpu := cpu) env S zs F r0 v0 Q)
    (j i : Nat) {s1 : State} (hrun : s1.status = .Running) {m : Memory}
    (hC : (P env.pl ex).CodeLoaded m) {r : BitVec 5 → BitVec 64} {ps : PState}
    {v : BitVec 5 → BitVec 128} (hij : i + (j + 1) = zs.length)
    (h20 : r 20#5 = iv + BitVec.ofNat 64 (24 * i + 16)) (h24 : r 24#5 = BitVec.ofNat 64 (24 * (j + 1)))
    (kr : KRo r r0) (vk : VK v v0)
    (hm : m ⊨ ZPost (zs.take (i + 1)) ∗ ZPre (zs.drop (i + 1)) ∗ ZT S ∗ F)
    (next : ZNo (ex := ex) (cpu := cpu) env S iv zs F r0 v0 Q j i) :
    Reach cpu (P env.pl ex) (St env.pl s1 8464 r S ps m v) Q := by
  have hP := placeable hE
  refine go hP hrun hC slO 66 _ (by rfl) (ex_subs_imm 24#5 24#5 (by decide) (by decide) 0x018#12) ?_
  rw [A4]
  refine go hP hrun hC slO 67 _ (by rfl) (ex_add_imm 20#5 20#5 (by decide) (by decide) 0x018#12) ?_
  rw [A4]
  refine go hP hrun hC slO 68 _ (by rfl) (ex_bcond .EQ _) ?_
  rw [eq_sub, h24]
  cases j with
  | zero =>
    rw [if_pos (by decide), Abr env.pl 8472 8500 _ (by decide)]
    have e1 : zs.take (i + 1) = zs := List.take_of_length_le (by omega)
    have e2 : zs.drop (i + 1) = [] := List.drop_of_length_le (by omega)
    rw [e1, e2] at hm
    have hm' : m ⊨ ZPost zs ∗ memRegion (S - 4096#64) 4096 ∗ F := by
      unfold ZPre at hm
      simp only [List.map_nil, sepAll] at hm
      rw [emp_sepConj] at hm
      exact Satisfies.of_eq hm (by simp only [ZT])
    exact hk s1 _ _ _ _ hrun hC hm' (KRo.upd_20 _ (KRo.upd_24 _ kr)) vk
  | succ j' =>
    rw [if_neg (by
      simp only [decide_eq_true_eq]
      exact (ofNat_ne_k (j' + 1) 24 (by omega) (by decide) (by decide)).2 (by omega)), A4]
    refine next j' rfl s1 _ _ _ v hrun hC ?_ ?_ (KRo.upd_20 _ (KRo.upd_24 _ kr)) vk hm
    · simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte]
      rw [h20, BitVec.add_assoc, show (BitVec.zeroExtend 64 0x018#12 : BitVec 64) = BitVec.ofNat 64 24
        from rfl, ← BitVec.ofNat_add]
      congr 2
    · simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte]
      rw [ofNat_mul_sub (j' + 1) 24 (by omega) (by decide)]

theorem zo_step {env : LibEnv} (hE : EnvOk cpu env ex) {S iv : BitVec 64}
    {zs : List (BitVec 64 × Nat)} {F : SepProp} {r0 : BitVec 5 → BitVec 64}
    {v0 : BitVec 5 → BitVec 128} {Q : State → Prop}
    (hal : S &&& 0b1111#64 = 0#64) (hL : 24 * zs.length < 2 ^ 64)
    (hlen : ∀ i (hi : i < zs.length), zs[i].2 < 2 ^ 64) (hrd : ZReads F iv zs)
    (hk : ZKo (ex := ex) (cpu := cpu) env S zs F r0 v0 Q)
    (j i : Nat) {s1 : State} (hrun : s1.status = .Running) {m : Memory}
    (hC : (P env.pl ex).CodeLoaded m) {r : BitVec 5 → BitVec 64} {ps : PState}
    {v : BitVec 5 → BitVec 128} (hij : i + (j + 1) = zs.length)
    (h20 : r 20#5 = iv + BitVec.ofNat 64 (24 * i + 16)) (h24 : r 24#5 = BitVec.ofNat 64 (24 * (j + 1)))
    (kr : KRo r r0) (vk : VK v v0)
    (hm : m ⊨ ZPost (zs.take i) ∗ ZPre (zs.drop i) ∗ ZT S ∗ F)
    (next : ZNo (ex := ex) (cpu := cpu) env S iv zs F r0 v0 Q j i) :
    Reach cpu (P env.pl ex) (St env.pl s1 8476 r S ps m v) Q := by
  have hP := placeable hE
  have hi : i < zs.length := by omega
  rw [zpre_drop zs i hi] at hm
  obtain ⟨c0, x0, c2, x2⟩ := hrd m _ (Satisfies.of_eq hm (by ac_rfl)) i hi
  refine go hP hrun hC slO 69 _ (by rfl)
    (ex_ldr64_gpr 2#5 20#5 (by decide) (by decide) 0#64 (by rw [BitVec.add_zero, h20]; exact c2)) ?_
  rw [A4, BitVec.add_zero, h20, x2]
  refine go hP hrun hC slO 70 _ (by rfl) (ex_cbz 2#5 (by decide) 0xfffffffffffffff0#64) ?_
  have hl := hlen i hi
  by_cases h0 : zs[i].2 = 0
  · rw [if_pos (by simp [upd, h0]), Abr env.pl 8480 8464 _ (by decide)]
    have hm1 : m ⊨ memRegion zs[i].1 0 ∗ (ZPost (zs.take i) ∗ ZPre (zs.drop (i + 1)) ∗
        ZT S ∗ F) := by
      rw [← h0]; exact Satisfies.of_eq hm (by ac_rfl)
    have hm2 := region0 hm1
    rw [← h0] at hm2
    refine zo_next hE hL hk j i (iv := iv) hrun hC hij ?_ ?_
      (KRo.upd_low _ (by decide) kr) vk ?_ next
    · simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte]; exact h20
    · simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte]; exact h24
    · rw [zpost_take zs i hi]; exact Satisfies.of_eq hm2 (by ac_rfl)
  rw [if_neg (by
    simp only [upd_apply, ↓reduceIte]; intro he
    have := congrArg BitVec.toNat he
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl] at this
    exact h0 (by simpa using this)), A4]
  have a0 : r 20#5 + 0xfffffffffffffff0#64 = iv + BitVec.ofNat 64 (24 * i) := by
    rw [h20]; exact addr_m16 iv _
  refine go hP hrun hC slO 71 _ (by rfl)
    (ex_ldur64 0#5 20#5 (by decide) (by decide) 0xfffffffffffffff0#64
      (by simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte]; rw [a0]; exact c0)) ?_
  rw [A4]
  simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte]
  rw [a0, x0]
  refine go hP hrun hC slO 72 _ (by rfl) (ex_mov_wzr 1#5 (by decide)) ?_
  rw [A4]
  refine go_hook hP hrun hC slO 73 8492 "memset" (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_
  refine call_memset hE zs[i].1 zs[i].2 (ZPost (zs.take i) ∗ ZPre (zs.drop (i + 1)) ∗
      F) hrun hal hC (by simp [upd])
    (by simp [upd]) (by simp [upd]; exact hl)
    (Satisfies.of_eq hm (by simp only [ZT]; ac_rfl)) (fun sf hret hpost => ?_)
  refine Reach.congr (mkS_of_ret hret (pc := A env.pl 8496) (by simp [upd])) ?_
  have hrun2 := hret.running
  have hC2 := hret.code
  refine go hP hrun2 hC2 slO 74 _ (by rfl) (ex_b _) ?_
  rw [Abr env.pl 8496 8464 _ (by decide)]
  refine zo_next hE hL hk j i (iv := iv) hrun2 hC2 hij ?_ ?_ ?_
    (VK.trans (VK.of_ret hret) vk) ?_ next
  · rw [hret.kept 20#5 (by decide) (by decide)]; simp [upd, h20]
  · rw [hret.kept 24#5 (by decide) (by decide)]; simp [upd, h24]
  · exact KRo.trans (KRo.of_ret hret) (KRo.upd_30 _ (KRo.upd_low _ (by decide) (KRo.upd_low _ (by decide)
      (KRo.upd_low _ (by decide) kr))))
  · rw [zpost_take zs i hi]; exact Satisfies.of_eq hpost (by simp only [ZT]; ac_rfl)

theorem zo_loop {env : LibEnv} (hE : EnvOk cpu env ex) {S iv : BitVec 64}
    {zs : List (BitVec 64 × Nat)} {F : SepProp} {r0 : BitVec 5 → BitVec 64}
    {v0 : BitVec 5 → BitVec 128} {Q : State → Prop}
    (hal : S &&& 0b1111#64 = 0#64) (hL : 24 * zs.length < 2 ^ 64)
    (hlen : ∀ i (hi : i < zs.length), zs[i].2 < 2 ^ 64) (hrd : ZReads F iv zs)
    (hk : ZKo (ex := ex) (cpu := cpu) env S zs F r0 v0 Q) :
    ∀ (j i : Nat) (s1 : State) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
      (v : BitVec 5 → BitVec 128), s1.status = .Running → (P env.pl ex).CodeLoaded m →
      i + (j + 1) = zs.length →
      r 20#5 = iv + BitVec.ofNat 64 (24 * i + 16) → r 24#5 = BitVec.ofNat 64 (24 * (j + 1)) →
      KRo r r0 → VK v v0 → (m ⊨ ZPost (zs.take i) ∗ ZPre (zs.drop i) ∗ ZT S ∗ F) →
      Reach cpu (P env.pl ex) (St env.pl s1 8476 r S ps m v) Q := by
  intro j
  induction j with
  | zero =>
    intro i s1 r ps m v hrun hC hij h20 h24 kr vk hm
    exact zo_step hE hal hL hlen hrd hk 0 i hrun hC hij h20 h24 kr vk hm
      (fun j' e => absurd e (by omega))
  | succ j ih =>
    intro i s1 r ps m v hrun hC hij h20 h24 kr vk hm
    refine zo_step hE hal hL hlen hrd hk (j + 1) i hrun hC hij h20 h24 kr vk hm ?_
    intro j' e s2 r2 ps2 m2 v2 hr2 hC2 h20' h24' kr2 vk2 hm2
    have : j' = j := by omega
    subst this
    exact ih (i + 1) s2 r2 ps2 m2 v2 hr2 hC2 (by omega) h20' h24' kr2 vk2 hm2

/-- The zeroing path from index 63: `x20` the iovec count, `x21` the array, `x24` 24 times the count. -/
theorem zo_all {env : LibEnv} (hE : EnvOk cpu env ex) {S iv : BitVec 64}
    {zs : List (BitVec 64 × Nat)} {F : SepProp} {r0 : BitVec 5 → BitVec 64}
    {v0 : BitVec 5 → BitVec 128} {Q : State → Prop}
    (hal : S &&& 0b1111#64 = 0#64) (hL : 24 * zs.length < 2 ^ 64)
    (hlen : ∀ i (hi : i < zs.length), zs[i].2 < 2 ^ 64) (hrd : ZReads F iv zs)
    (hk : ZKo (ex := ex) (cpu := cpu) env S zs F r0 v0 Q)
    {s1 : State} (hrun : s1.status = .Running) {m : Memory}
    (hC : (P env.pl ex).CodeLoaded m) {r : BitVec 5 → BitVec 64} {ps : PState}
    {v : BitVec 5 → BitVec 128}
    (h20 : r 20#5 = BitVec.ofNat 64 zs.length) (h21 : r 21#5 = iv)
    (h24 : r 24#5 = BitVec.ofNat 64 (24 * zs.length))
    (kr : KRo r r0) (vk : VK v v0) (hm : m ⊨ ZPre zs ∗ ZT S ∗ F) :
    Reach cpu (P env.pl ex) (St env.pl s1 8452 r S ps m v) Q := by
  have hP := placeable hE
  refine go hP hrun hC slO 63 _ (by rfl) (ex_cbz 20#5 (by decide) 0x30#64) ?_
  by_cases h0 : zs.length = 0
  · rw [if_pos (by simp [h20, h0]), Abr env.pl 8452 8500 _ (by decide)]
    have : zs = [] := List.eq_nil_of_length_eq_zero h0
    subst this
    have hm' : m ⊨ ZPost [] ∗ memRegion (S - 4096#64) 4096 ∗ F := by
      unfold ZPre at hm; unfold ZPost
      simp only [List.map_nil, sepAll] at hm ⊢
      rw [emp_sepConj] at hm; rw [emp_sepConj]
      exact Satisfies.of_eq hm (by simp only [ZT])
    exact hk s1 _ _ _ _ hrun hC hm' kr vk
  rw [if_neg (by
    rw [h20]; intro he
    have := congrArg BitVec.toNat he
    rw [ofNat_toNat_lt _ (by omega)] at this
    exact h0 (by simpa using this)), A4]
  refine go hP hrun hC slO 64 _ (by rfl) (ex_add_imm 20#5 21#5 (by decide) (by decide) 0x010#12) ?_
  rw [A4]
  refine go hP hrun hC slO 65 _ (by rfl) (ex_b _) ?_
  rw [Abr env.pl 8460 8476 _ (by decide)]
  refine zo_loop hE hal hL hlen hrd hk (zs.length - 1) 0 s1 _ ps m v hrun hC
    (by omega) ?_ ?_ (KRo.upd_20 _ kr) vk ?_
  · simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte, h21]; rfl
  · simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte, h24]
    congr 2; omega
  · unfold ZPost
    simp only [List.take_zero, List.drop_zero, List.map_nil, sepAll]
    rw [emp_sepConj]; exact hm

end ChachaPolyPubfam.Open.PartG
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartG
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw ChachaPolyPubfam.Open.PartE
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
/-! # Part G: `EVP_AEAD_CTX_openv`, the front checks

Indices 13–21 (`IsValid(iovecs)`: the lengths add up below `2^64`), 22–30 (`IsValid(aadvecs)`)
and 31–47 (the alias loop), adapted from Part E's loops to `openv`'s registers: the iovec array in
`x21`, its count in `x20` (and `x2`), `24 *` the count in `x24`, the AAD array in `x6` and its count
in `x7`. -/
/-! ## `IsValid(iovecs)` (indices 13–21) -/
/-- Index 22 when the lengths add up to less than `2^64`, else `TOO_LARGE` at index 55. -/
def V1o (pl : Placement) (s0 : State) (lens : List Nat) (r0 : BitVec 5 → BitVec 64)
    (sp : BitVec 64) (m : Memory) (v : BitVec 5 → BitVec 128) : State → Prop :=
  fun s => ∃ r' ps', s = St pl s0 (if lens.sum < 2 ^ 64 then 8288 else 8420) r' sp ps' m v ∧
    KeepX [8#5, 9#5, 10#5, 11#5] r' r0

theorem v1o_loop (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {m : Memory} (hC : (P pl ex).CodeLoaded m) (iv : BitVec 64) (lens : List Nat)
    (hlt : ∀ i (hi : i < lens.length), lens[i] < 2 ^ 64)
    (hrd : ∀ i (hi : i < lens.length), m.canRead (iv + BitVec.ofNat 64 (24 * i + 16)) 8 = true ∧
      m.read64 (iv + BitVec.ofNat 64 (24 * i + 16)) = BitVec.ofNat 64 lens[i])
    (hn24 : 24 * lens.length < 2 ^ 64) (r0 : BitVec 5 → BitVec 64) {sp : BitVec 64}
    {v : BitVec 5 → BitVec 128} :
    ∀ (j i : Nat) (r : BitVec 5 → BitVec 64) (ps : PState), i + (j + 1) = lens.length →
      (lens.take i).sum < 2 ^ 64 →
      r 8#5 = iv + BitVec.ofNat 64 (24 * i + 16) → r 9#5 = -1#64 - BitVec.ofNat 64 (lens.take i).sum →
      r 10#5 = BitVec.ofNat 64 (24 * (j + 1)) → KeepX [8#5, 9#5, 10#5, 11#5] r r0 →
      Reach cpu (P pl ex) (St pl s0 8268 r sp ps m v) (V1o pl s0 lens r0 sp m v) := by
  intro j
  induction j with
  | zero => ?_
  | succ j ih => ?_
  all_goals
    intro i r ps hij hS h8 h9 h10 hk
    have hi : i < lens.length := by omega
    obtain ⟨c8, x8⟩ := hrd i hi
    refine go hP hrun hC slO 17 _ (by rfl)
      (ex_ldr64_post 11#5 8#5 (by decide) (by decide) (by decide) 24#64 (by rw [h8]; exact c8)) ?_
    rw [A4]
    refine go hP hrun hC slO 18 _ (by rfl) (ex_subs_shift0 9#5 9#5 11#5 (by decide) (by decide) (by decide)) ?_
    rw [A4]
    refine go hP hrun hC slO 19 _ (by rfl) (ex_bcond .CC _) ?_
    have hS1 := sum_take_succ' lens i hi
    have hL := hlt i hi
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false]
    rw [h8, x8, h9, cc_sub, neg1_toNat _ hS, ofNat_toNat_lt _ hL]
    by_cases hc : 2 ^ 64 - 1 - (lens.take i).sum < lens[i]
    · rw [if_pos (by simpa using hc), Abr pl 8276 8420 _ (by decide)]
      have hsum : ¬ lens.sum < 2 ^ 64 := by
        have := sum_take_le lens (i + 1); omega
      refine Reach.done ⟨_, _, by rw [if_neg hsum], ?_⟩
      exact KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide) hk))
    rw [if_neg (by simpa using hc), A4]
    refine go hP hrun hC slO 20 _ (by rfl) (ex_subs_imm 10#5 10#5 (by decide) (by decide) 0x018#12) ?_
    rw [A4]
    refine go hP hrun hC slO 21 _ (by rfl) (ex_bcond .NE _) ?_
    simp only [upd_apply, BitVec.reduceEq, if_false, h10]
    rw [ne_sub]
  · rw [if_neg (by simp), A4]
    have hsum : lens.sum < 2 ^ 64 := by
      have : (lens.take (i + 1)).sum = lens.sum := by rw [List.take_of_length_le (by omega)]
      omega
    refine Reach.done ⟨_, _, by rw [if_pos hsum], ?_⟩
    exact KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide)
      (KeepX.upd' _ (by decide) hk)))
  · rw [if_pos (by
      simp only [decide_eq_true_eq]
      exact (ofNat_ne_k (j + 1) 24 (by omega) (by decide) (by decide)).2 (by omega)),
      Abr pl 8284 8268 _ (by decide)]
    refine ih (i + 1) _ _ (by omega) (by omega) ?_ ?_ ?_ ?_
    · simp only [upd_apply, BitVec.reduceEq, if_true, if_false]
      rw [BitVec.add_assoc, show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, ← BitVec.ofNat_add]
      congr 2
    · simp only [upd_apply, BitVec.reduceEq, if_true, if_false]
      rw [neg1_sub, hS1]
    · simp only [upd_apply, BitVec.reduceEq, if_true, if_false]
      rw [ofNat_mul_sub (j + 1) 24 (by omega) (by decide)]
    · exact KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide)
        (KeepX.upd' _ (by decide) hk)))

theorem valid1o (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {m : Memory} (hC : (P pl ex).CodeLoaded m) (iv : BitVec 64) (lens : List Nat)
    (hlt : ∀ i (hi : i < lens.length), lens[i] < 2 ^ 64)
    (hrd : ∀ i (hi : i < lens.length), m.canRead (iv + BitVec.ofNat 64 (24 * i + 16)) 8 = true ∧
      m.read64 (iv + BitVec.ofNat 64 (24 * i + 16)) = BitVec.ofNat 64 lens[i])
    (hn24 : 24 * lens.length < 2 ^ 64) {r : BitVec 5 → BitVec 64} {ps : PState} {sp : BitVec 64}
    {v : BitVec 5 → BitVec 128}
    (h2 : r 2#5 = BitVec.ofNat 64 lens.length) (h21 : r 21#5 = iv)
    (h24 : r 24#5 = BitVec.ofNat 64 (24 * lens.length)) :
    Reach cpu (P pl ex) (St pl s0 8252 r sp ps m v) (V1o pl s0 lens r sp m v) := by
  refine go hP hrun hC slO 13 _ (by rfl) (ex_cbz 2#5 (by decide) 0x24#64) ?_
  by_cases h0 : lens.length = 0
  · rw [if_pos (by simp [h2, h0]), Abr pl 8252 8288 _ (by decide)]
    have : lens = [] := List.eq_nil_of_length_eq_zero h0
    subst this
    exact Reach.done ⟨r, ps, by simp, KeepX.refl _ _⟩
  rw [if_neg (by
    rw [h2]; intro he
    have := congrArg BitVec.toNat he
    rw [ofNat_toNat_lt _ (by omega)] at this
    exact h0 (by simpa using this)), A4]
  refine go hP hrun hC slO 14 _ (by rfl) (ex_add_imm 8#5 21#5 (by decide) (by decide) 0x010#12) ?_
  rw [A4]
  refine go hP hrun hC slO 15 _ (by rfl) (ex_movn 9#5 (by decide)) ?_
  rw [A4]
  refine go hP hrun hC slO 16 _ (by rfl) (ex_mov 10#5 24#5 (by decide) (by decide)) ?_
  rw [A4]
  refine v1o_loop hP hrun hC iv lens hlt hrd hn24 r (lens.length - 1) 0 _ _ (by omega) (by simp)
    ?_ ?_ ?_ ?_
  · simp only [upd_apply, BitVec.reduceEq, if_true, if_false, h21]; rfl
  · simp only [upd_apply, BitVec.reduceEq, if_true, if_false]; simp
  · simp only [upd_apply, BitVec.reduceEq, if_true, if_false, h24]
    congr 2; omega
  · exact KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide)
      (KeepX.refl _ _)))

/-! ## `IsValid(aadvecs)` (indices 22–30) -/
def V2o (pl : Placement) (s0 : State) (lens : List Nat) (r0 : BitVec 5 → BitVec 64)
    (sp : BitVec 64) (m : Memory) (v : BitVec 5 → BitVec 128) : State → Prop :=
  fun s => ∃ r' ps', s = St pl s0 (if lens.sum < 2 ^ 64 then 8324 else 8420) r' sp ps' m v ∧
    KeepX [8#5, 9#5, 10#5, 11#5] r' r0

theorem v2o_loop (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {m : Memory} (hC : (P pl ex).CodeLoaded m) (av : BitVec 64) (lens : List Nat)
    (hlt : ∀ i (hi : i < lens.length), lens[i] < 2 ^ 64)
    (hrd : ∀ i (hi : i < lens.length), m.canRead (av + BitVec.ofNat 64 (16 * i + 8)) 8 = true ∧
      m.read64 (av + BitVec.ofNat 64 (16 * i + 8)) = BitVec.ofNat 64 lens[i])
    (hn16 : 16 * lens.length < 2 ^ 64) (r0 : BitVec 5 → BitVec 64) {sp : BitVec 64}
    {v : BitVec 5 → BitVec 128} :
    ∀ (j i : Nat) (r : BitVec 5 → BitVec 64) (ps : PState), i + (j + 1) = lens.length →
      (lens.take i).sum < 2 ^ 64 →
      r 9#5 = av + BitVec.ofNat 64 (16 * i + 8) → r 10#5 = -1#64 - BitVec.ofNat 64 (lens.take i).sum →
      r 8#5 = BitVec.ofNat 64 (16 * (j + 1)) → KeepX [8#5, 9#5, 10#5, 11#5] r r0 →
      Reach cpu (P pl ex) (St pl s0 8304 r sp ps m v) (V2o pl s0 lens r0 sp m v) := by
  intro j
  induction j with
  | zero => ?_
  | succ j ih => ?_
  all_goals
    intro i r ps hij hS h9 h10 h8 hk
    have hi : i < lens.length := by omega
    obtain ⟨c8, x8⟩ := hrd i hi
    refine go hP hrun hC slO 26 _ (by rfl)
      (ex_ldr64_post 11#5 9#5 (by decide) (by decide) (by decide) 16#64 (by rw [h9]; exact c8)) ?_
    rw [A4]
    refine go hP hrun hC slO 27 _ (by rfl) (ex_subs_shift0 10#5 10#5 11#5 (by decide) (by decide) (by decide)) ?_
    rw [A4]
    refine go hP hrun hC slO 28 _ (by rfl) (ex_bcond .CC _) ?_
    have hS1 := sum_take_succ' lens i hi
    have hL := hlt i hi
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false]
    rw [h9, x8, h10, cc_sub, neg1_toNat _ hS, ofNat_toNat_lt _ hL]
    by_cases hc : 2 ^ 64 - 1 - (lens.take i).sum < lens[i]
    · rw [if_pos (by simpa using hc), Abr pl 8312 8420 _ (by decide)]
      have hsum : ¬ lens.sum < 2 ^ 64 := by
        have := sum_take_le lens (i + 1); omega
      refine Reach.done ⟨_, _, by rw [if_neg hsum], ?_⟩
      exact KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide) hk))
    rw [if_neg (by simpa using hc), A4]
    refine go hP hrun hC slO 29 _ (by rfl) (ex_subs_imm 8#5 8#5 (by decide) (by decide) 0x010#12) ?_
    rw [A4]
    refine go hP hrun hC slO 30 _ (by rfl) (ex_bcond .NE _) ?_
    simp only [upd_apply, BitVec.reduceEq, if_false, h8]
    rw [ne_sub]
  · rw [if_neg (by simp), A4]
    have hsum : lens.sum < 2 ^ 64 := by
      have : (lens.take (i + 1)).sum = lens.sum := by rw [List.take_of_length_le (by omega)]
      omega
    refine Reach.done ⟨_, _, by rw [if_pos hsum], ?_⟩
    exact KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide)
      (KeepX.upd' _ (by decide) hk)))
  · rw [if_pos (by
      simp only [decide_eq_true_eq]
      exact (ofNat_ne_k (j + 1) 16 (by omega) (by decide) (by decide)).2 (by omega)),
      Abr pl 8320 8304 _ (by decide)]
    refine ih (i + 1) _ _ (by omega) (by omega) ?_ ?_ ?_ ?_
    · simp only [upd_apply, BitVec.reduceEq, if_true, if_false]
      rw [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]
      congr 2
    · simp only [upd_apply, BitVec.reduceEq, if_true, if_false]
      rw [neg1_sub, hS1]
    · simp only [upd_apply, BitVec.reduceEq, if_true, if_false]
      rw [ofNat_mul_sub (j + 1) 16 (by omega) (by decide)]
    · exact KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide)
        (KeepX.upd' _ (by decide) hk)))

theorem valid2o (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {m : Memory} (hC : (P pl ex).CodeLoaded m) (av : BitVec 64) (lens : List Nat)
    (hlt : ∀ i (hi : i < lens.length), lens[i] < 2 ^ 64)
    (hrd : ∀ i (hi : i < lens.length), m.canRead (av + BitVec.ofNat 64 (16 * i + 8)) 8 = true ∧
      m.read64 (av + BitVec.ofNat 64 (16 * i + 8)) = BitVec.ofNat 64 lens[i])
    (hn16 : 16 * lens.length < 2 ^ 64) {r : BitVec 5 → BitVec 64} {ps : PState} {sp : BitVec 64}
    {v : BitVec 5 → BitVec 128} (h6 : r 6#5 = av) (h7 : r 7#5 = BitVec.ofNat 64 lens.length) :
    Reach cpu (P pl ex) (St pl s0 8288 r sp ps m v) (V2o pl s0 lens r sp m v) := by
  refine go hP hrun hC slO 22 _ (by rfl) (ex_cbz 7#5 (by decide) 0x24#64) ?_
  by_cases h0 : lens.length = 0
  · rw [if_pos (by simp [h7, h0]), Abr pl 8288 8324 _ (by decide)]
    have : lens = [] := List.eq_nil_of_length_eq_zero h0
    subst this
    exact Reach.done ⟨_, ps, by simp, KeepX.refl _ _⟩
  rw [if_neg (by
    rw [h7]; intro he
    have := congrArg BitVec.toNat he
    rw [ofNat_toNat_lt _ (by omega)] at this
    exact h0 (by simpa using this)), A4]
  refine go hP hrun hC slO 23 _ (by rfl) (ex_bitfield .UBFM 8#5 7#5 (by decide) (by decide) 60 59) ?_
  rw [A4, lsl4']
  refine go hP hrun hC slO 24 _ (by rfl) (ex_add_imm 9#5 6#5 (by decide) (by decide) 0x008#12) ?_
  rw [A4]
  refine go hP hrun hC slO 25 _ (by rfl) (ex_movn 10#5 (by decide)) ?_
  rw [A4]
  refine v2o_loop hP hrun hC av lens hlt hrd hn16 _ (lens.length - 1) 0 _ _ (by omega) (by simp)
    ?_ ?_ ?_ ?_
  · simp only [upd_apply, BitVec.reduceEq, if_true, if_false, ↓reduceIte, h6]; rfl
  · simp only [upd_apply, BitVec.reduceEq, if_true, if_false, ↓reduceIte]; simp
  · simp only [upd_apply, BitVec.reduceEq, if_true, if_false, ↓reduceIte, h7]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, ofNat_toNat_lt _ (by omega), ofNat_toNat_lt _ (by omega),
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    omega
  · exact KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide)
      (KeepX.refl _ _)))

/-! ## The alias loop (indices 31–47) -/
def AGo (pl : Placement) (s0 : State) (es : List (BitVec 64 × BitVec 64 × BitVec 64))
    (r0 : BitVec 5 → BitVec 64) (sp : BitVec 64) (m : Memory) (v : BitVec 5 → BitVec 128) :
    State → Prop :=
  fun s => ∃ r' ps', s = St pl s0 (if es.any AliasB then 8392 else 8540) r' sp ps' m v ∧
    KeepX [8#5, 9#5, 10#5, 11#5, 12#5, 13#5] r' r0

abbrev ANo (pl : Placement) (s0 : State) (m : Memory) (iv : BitVec 64)
    (es : List (BitVec 64 × BitVec 64 × BitVec 64)) (r0 : BitVec 5 → BitVec 64) (sp : BitVec 64)
    (v : BitVec 5 → BitVec 128) (j i : Nat) : Prop :=
  ∀ j', j = j' + 1 → ∀ (r : BitVec 5 → BitVec 64) (ps : PState),
    (∀ k (hk : k < es.length), k < i + 1 → AliasB es[k] = false) →
    r 8#5 = iv + BitVec.ofNat 64 (24 * (i + 1) + 16) → r 9#5 = BitVec.ofNat 64 (1 * (j' + 1)) →
    KeepX [8#5, 9#5, 10#5, 11#5, 12#5, 13#5] r r0 →
    Reach cpu (P pl ex) (St pl s0 8352 r sp ps m v) (AGo pl s0 es r0 sp m v)

theorem ao_skip (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {m : Memory} (hC : (P pl ex).CodeLoaded m) (iv : BitVec 64)
    (es : List (BitVec 64 × BitVec 64 × BitVec 64)) (hn : es.length < 2 ^ 64)
    (r0 : BitVec 5 → BitVec 64) {sp : BitVec 64} {v : BitVec 5 → BitVec 128}
    (j i : Nat) (r : BitVec 5 → BitVec 64) (ps : PState) (hij : i + (j + 1) = es.length)
    (hpre : ∀ k (hk : k < es.length), k < i → AliasB es[k] = false)
    (hA : ∀ (hi : i < es.length), AliasB es[i] = false)
    (h8 : r 8#5 = iv + BitVec.ofNat 64 (24 * i + 16)) (h9 : r 9#5 = BitVec.ofNat 64 (1 * (j + 1)))
    (hk : KeepX [8#5, 9#5, 10#5, 11#5, 12#5, 13#5] r r0)
    (next : ANo (ex := ex) (cpu := cpu) pl s0 m iv es r0 sp v j i) :
    Reach cpu (P pl ex) (St pl s0 8340 r sp ps m v) (AGo pl s0 es r0 sp m v) := by
  have hpre' : ∀ k (hk : k < es.length), k < i + 1 → AliasB es[k] = false := by
    intro k hk hki
    by_cases e : k < i
    · exact hpre k hk e
    · have : k = i := by omega
      subst this; exact hA hk
  refine go hP hrun hC slO 35 _ (by rfl)
    (ex_subs_imm 9#5 9#5 (by decide) (by decide) 0x001#12) ?_
  rw [A4]
  refine go hP hrun hC slO 36 _ (by rfl) (ex_add_imm 8#5 8#5 (by decide) (by decide) 0x018#12) ?_
  rw [A4]
  refine go hP hrun hC slO 37 _ (by rfl) (ex_bcond .EQ _) ?_
  simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte]
  rw [eq_sub, h9]
  cases j with
  | zero =>
    rw [if_pos (by decide), Abr pl 8348 8540 _ (by decide)]
    have : es.any AliasB = false := any_false_of (fun k hk => hpre' k hk (by omega))
    refine Reach.done ⟨_, _, by rw [this]; rfl, ?_⟩
    exact KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide) hk)
  | succ j' =>
    rw [if_neg (by
      simp only [decide_eq_true_eq]
      exact (ofNat_ne_k (j' + 1) 1 (by omega) (by decide) (by decide)).2 (by omega)), A4]
    refine next j' rfl _ _ hpre' ?_ ?_ ?_
    · simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte]
      rw [h8, BitVec.add_assoc, show (BitVec.zeroExtend 64 24#12 : BitVec 64) = BitVec.ofNat 64 24
        from rfl, ← BitVec.ofNat_add]
      congr 2
    · simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte]
      rw [ofNat_mul_sub (j' + 1) 1 (by omega) (by decide)]
    · exact KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide) hk)

theorem ao_step (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {m : Memory} (hC : (P pl ex).CodeLoaded m) (iv : BitVec 64)
    (es : List (BitVec 64 × BitVec 64 × BitVec 64)) (hrd : AHyp m iv es) (hn : es.length < 2 ^ 64)
    (r0 : BitVec 5 → BitVec 64) {sp : BitVec 64} {v : BitVec 5 → BitVec 128}
    (j i : Nat) (r : BitVec 5 → BitVec 64) (ps : PState) (hij : i + (j + 1) = es.length)
    (hpre : ∀ k (hk : k < es.length), k < i → AliasB es[k] = false)
    (h8 : r 8#5 = iv + BitVec.ofNat 64 (24 * i + 16)) (h9 : r 9#5 = BitVec.ofNat 64 (1 * (j + 1)))
    (hk : KeepX [8#5, 9#5, 10#5, 11#5, 12#5, 13#5] r r0)
    (next : ANo (ex := ex) (cpu := cpu) pl s0 m iv es r0 sp v j i) :
    Reach cpu (P pl ex) (St pl s0 8352 r sp ps m v) (AGo pl s0 es r0 sp m v) := by
  have hi : i < es.length := by omega
  obtain ⟨c0, c1, c2, x0, x1, x2⟩ := hrd i hi
  have a0 : r 8#5 + 0xfffffffffffffff0#64 = iv + BitVec.ofNat 64 (24 * i) := by
    rw [h8]; exact addr_m16 iv _
  refine go hP hrun hC slO 38 _ (by rfl)
    (ex_ldp64_gpr 11#5 10#5 8#5 (by decide) (by decide) (by decide) 0xfffffffffffffff0#64
      (by rw [a0]; exact c0) (by rw [a0, PartE.addr_p8]; exact c1)) ?_
  rw [A4, a0, PartE.addr_p8, x0, x1]
  refine go hP hrun hC slO 39 _ (by rfl) (ex_cmp_reg 10#5 11#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC slO 40 _ (by rfl) (ex_bcond .EQ _) ?_
  simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte]
  rw [eq_sub]
  have sk := ao_skip (cpu := cpu) (sp := sp) (v := v) hP hrun hC iv es hn r0 j i
  by_cases e1 : es[i].2.1 = es[i].1
  · rw [if_pos (by simpa using e1), Abr pl 8360 8340 _ (by decide)]
    refine sk _ _ hij hpre (fun _ => by unfold AliasB; exact decide_eq_false (fun h => h.1 e1)) ?_ ?_ ?_ next
    · simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte]; exact h8
    · simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte]; exact h9
    · exact KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide) hk)
  rw [if_neg (by simpa using e1), A4]
  refine go hP hrun hC slO 41 _ (by rfl)
    (ex_ldr64_gpr 12#5 8#5 (by decide) (by decide) 0#64 (by simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte]; rw [BitVec.add_zero, h8]; exact c2)) ?_
  rw [A4]
  simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte]
  rw [BitVec.add_zero, h8, x2]
  refine go hP hrun hC slO 42 _ (by rfl) (ex_add_shift0 13#5 12#5 10#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC slO 43 _ (by rfl) (ex_cmp_reg 13#5 11#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC slO 44 _ (by rfl) (ex_bcond .LS _) ?_
  simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte]
  rw [ls_sub]
  by_cases e2 : (es[i].2.2 + es[i].2.1).toNat ≤ es[i].1.toNat
  · rw [if_pos (by simpa using e2), Abr pl 8376 8340 _ (by decide)]
    refine sk _ _ hij hpre (fun _ => by unfold AliasB; exact decide_eq_false (fun h => h.2.1 e2)) ?_ ?_ ?_ next
    · simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte]; exact h8
    · simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte]; exact h9
    · exact KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide)
        (KeepX.upd' _ (by decide) hk)))
  rw [if_neg (by simpa using e2), A4]
  refine go hP hrun hC slO 45 _ (by rfl) (ex_add_shift0 11#5 12#5 11#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC slO 46 _ (by rfl) (ex_cmp_reg 11#5 10#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC slO 47 _ (by rfl) (ex_bcond .LS _) ?_
  simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte]
  rw [ls_sub]
  by_cases e3 : (es[i].2.2 + es[i].1).toNat ≤ es[i].2.1.toNat
  · rw [if_pos (by simpa using e3), Abr pl 8388 8340 _ (by decide)]
    refine sk _ _ hij hpre (fun _ => by unfold AliasB; exact decide_eq_false (fun h => h.2.2 e3)) ?_ ?_ ?_ next
    · simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte]; exact h8
    · simp only [upd_apply, BitVec.reduceEq, if_false, ↓reduceIte]; exact h9
    · exact KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide)
        (KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide) hk))))
  rw [if_neg (by simpa using e3), A4]
  have : es.any AliasB = true := any_true_of i hi (by unfold AliasB; exact decide_eq_true ⟨e1, e2, e3⟩)
  refine Reach.done ⟨_, _, by rw [this]; rfl, ?_⟩
  exact KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide)
    (KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide) hk))))

theorem ao_loop (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {m : Memory} (hC : (P pl ex).CodeLoaded m) (iv : BitVec 64)
    (es : List (BitVec 64 × BitVec 64 × BitVec 64)) (hrd : AHyp m iv es) (hn : es.length < 2 ^ 64)
    (r0 : BitVec 5 → BitVec 64) {sp : BitVec 64} {v : BitVec 5 → BitVec 128} :
    ∀ (j i : Nat) (r : BitVec 5 → BitVec 64) (ps : PState), i + (j + 1) = es.length →
      (∀ k (hk : k < es.length), k < i → AliasB es[k] = false) →
      r 8#5 = iv + BitVec.ofNat 64 (24 * i + 16) → r 9#5 = BitVec.ofNat 64 (1 * (j + 1)) →
      KeepX [8#5, 9#5, 10#5, 11#5, 12#5, 13#5] r r0 →
      Reach cpu (P pl ex) (St pl s0 8352 r sp ps m v) (AGo pl s0 es r0 sp m v) := by
  intro j
  induction j with
  | zero =>
    intro i r ps hij hpre h8 h9 hk
    exact ao_step hP hrun hC iv es hrd hn r0 0 i r ps hij hpre h8 h9 hk
      (fun j' e => absurd e (by omega))
  | succ j ih =>
    intro i r ps hij hpre h8 h9 hk
    refine ao_step hP hrun hC iv es hrd hn r0 (j + 1) i r ps hij hpre h8 h9 hk ?_
    intro j' e r' ps' hpre' h8' h9' hk'
    have : j' = j := by omega
    subst this
    exact ih (i + 1) r' ps' (by omega) hpre' h8' h9' hk'

/-- From index 31: `cbz x20` on the iovec count, then the alias loop. -/
theorem aliasChko (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {m : Memory} (hC : (P pl ex).CodeLoaded m) (iv : BitVec 64)
    (es : List (BitVec 64 × BitVec 64 × BitVec 64)) (hrd : AHyp m iv es) (hn : es.length < 2 ^ 64)
    {r : BitVec 5 → BitVec 64} {ps : PState} {sp : BitVec 64} {v : BitVec 5 → BitVec 128}
    (h20 : r 20#5 = BitVec.ofNat 64 es.length) (h21 : r 21#5 = iv) :
    Reach cpu (P pl ex) (St pl s0 8324 r sp ps m v) (AGo pl s0 es r sp m v) := by
  refine go hP hrun hC slO 31 _ (by rfl) (ex_cbz 20#5 (by decide) 0xd8#64) ?_
  by_cases h0 : es.length = 0
  · rw [if_pos (by simp [h20, h0]), Abr pl 8324 8540 _ (by decide)]
    have : es = [] := List.eq_nil_of_length_eq_zero h0
    subst this
    exact Reach.done ⟨r, ps, by simp, KeepX.refl _ _⟩
  rw [if_neg (by
    rw [h20]; intro he
    have := congrArg BitVec.toNat he
    rw [ofNat_toNat_lt _ (by omega)] at this
    exact h0 (by simpa using this)), A4]
  refine go hP hrun hC slO 32 _ (by rfl) (ex_add_imm 8#5 21#5 (by decide) (by decide) 0x010#12) ?_
  rw [A4]
  refine go hP hrun hC slO 33 _ (by rfl) (ex_mov 9#5 20#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC slO 34 _ (by rfl) (ex_b _) ?_
  rw [Abr pl 8336 8352 _ (by decide)]
  refine ao_loop hP hrun hC iv es hrd hn r (es.length - 1) 0 _ _ (by omega)
    (fun k _ hk => absurd hk (by omega)) ?_ ?_ ?_
  · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h21]; rfl
  · simp only [upd_apply, BitVec.reduceEq, ↓reduceIte, h20]
    congr 1; omega
  · exact KeepX.upd' _ (by decide) (KeepX.upd' _ (by decide) (KeepX.refl _ _))

end ChachaPolyPubfam.Open.PartG
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartG
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw ChachaPolyPubfam.Open.PartE VerifiedLibraries.Musl
variable {cpu : V2.Cpu} {ex : String → Option (State → State)}
/-! # Part G: `EVP_AEAD_CTX_openv`, the outcomes

The posts of `ovCoreSpec` (a failure with an error, the copy's allocation failure, a success), the
out-of-memory outcome, the frame joined back, and the run from index 63 (the zeroing loop, index 75,
the epilogue) to the end of a failure. -/
/-- What the post keeps of the pre. -/
abbrev KeepO (x : CtxG) (g : VecG) (ctx iv av np : BitVec 64) : SepProp :=
  bytesIn x.ro ctx x.c ∗ arraysPre g.roI g.roA iv av g.vs g.as ∗ aadPost g.as ∗
  argPost g.nonceAt np g.nonce

theorem ov_fr : fr "EVP_AEAD_CTX_openv" = 6048 := rfl

theorem post_ex {A1 A2 A3 A4 A5 L R : SepProp} {α : Type} {P : α → SepProp} {m : Memory} (a : α)
    (h : m ⊨ (A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ P a) ∗ L ∗ R) :
    m ⊨ (A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ ∃∗ x, P x) ∗ L ∗ R :=
  Satisfies.mono (sepConj_mono (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
    (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
    (exists_intro_ent P a)))))) (Entails.refl _)) h

/-- The post of a failure with the error `e`. -/
theorem ov_post_err {k : Kind} {env : LibEnv} {x : CtxG} {g : VecG} {s0 sf : State}
    {R : SepProp} {m : Memory} {ctx iv av lenp np : BitVec 64} {e : BitVec 32}
    (he : ctxOpenvErr k x g = some e) (h0 : sf.readReg32 .x0 = 0#32)
    (e0 : s0.readReg64 .x0 = ctx) (e1 : s0.readReg64 .x1 = iv) (e3 : s0.readReg64 .x3 = lenp)
    (e4 : s0.readReg64 .x4 = np) (e6 : s0.readReg64 .x6 = av)
    (h : m ⊨ KeepO x g ctx iv av np ∗ memRegion (s0.sp - 6048#64) 6048 ∗
      iovecsPost g.vs (zerosLike g.vs) ∗ (lenp ↦ₛ zeros 8) ∗ libPushed repC env g.q e ∗
      Lent env.pl ∗ R) :
    m ⊨ (ovCoreSpec k cpu env).post (x, g) s0 sf ∗ Lent env.pl ∗ R := by
  simp only [ovCoreSpec, ctxOpenvSpec, Spec.allowOomWhen, ov_fr, frame, stackFrame, e0, e1, e3, e4,
    e6]
  refine post_ex true ?_
  simp only [Bool.not_true, Bool.false_eq_true, if_false, he]
  rw [pure_sepConj_eq _ (by simp), pure_sepConj_eq _ h0]
  exact Satisfies.of_eq h (by simp only [KeepO]; ac_rfl)

/-- The post of the copy's allocation failure. -/
theorem ov_post_mf {k : Kind} {env : LibEnv} {x : CtxG} {g : VecG} {s0 sf : State}
    {R : SepProp} {m : Memory} {ctx iv av lenp np : BitVec 64}
    (hrel : env.reliable = false) (hall : OpenvAllocates g) (h0 : sf.readReg32 .x0 = 0#32)
    (e0 : s0.readReg64 .x0 = ctx) (e1 : s0.readReg64 .x1 = iv) (e3 : s0.readReg64 .x3 = lenp)
    (e4 : s0.readReg64 .x4 = np) (e6 : s0.readReg64 .x6 = av)
    (h : m ⊨ KeepO x g ctx iv av np ∗ memRegion (s0.sp - 6048#64) 6048 ∗
      iovecsPost g.vs (zerosLike g.vs) ∗ (lenp ↦ₛ zeros 8) ∗ libPushed repC env g.q eMallocFailure ∗
      Lent env.pl ∗ R) :
    m ⊨ (ovCoreSpec k cpu env).post (x, g) s0 sf ∗ Lent env.pl ∗ R := by
  simp only [ovCoreSpec, ctxOpenvSpec, Spec.allowOomWhen, ov_fr, frame, stackFrame, e0, e1, e3, e4,
    e6]
  refine post_ex false ?_
  simp only [Bool.not_false, if_true]
  rw [pure_sepConj_eq _ (fun _ => ⟨hrel, hall⟩), pure_sepConj_eq _ h0]
  exact Satisfies.of_eq h (by simp only [KeepO]; ac_rfl)

/-- The post of a success. -/
theorem ov_post_ok {k : Kind} {env : LibEnv} {x : CtxG} {g : VecG} {s0 sf : State}
    {R : SepProp} {m : Memory} {ctx iv av lenp np : BitVec 64}
    (he : ctxOpenvErr k x g = none) (h1 : sf.readReg32 .x0 = 1#32)
    (e0 : s0.readReg64 .x0 = ctx) (e1 : s0.readReg64 .x1 = iv) (e3 : s0.readReg64 .x3 = lenp)
    (e4 : s0.readReg64 .x4 = np) (e6 : s0.readReg64 .x6 = av)
    (h : m ⊨ KeepO x g ctx iv av np ∗ memRegion (s0.sp - 6048#64) 6048 ∗
      iovecsPost g.vs (openvOuts g.vs ((inputs g.vs).length - x.tl)
        (k.stream x.key g.nonce ((inputs g.vs).take ((inputs g.vs).length - x.tl)))) ∗
      (lenp ↦ₛ leN 8 ((inputs g.vs).length - x.tl)) ∗ libState repC env g.q ∗
      Lent env.pl ∗ R) :
    m ⊨ (ovCoreSpec k cpu env).post (x, g) s0 sf ∗ Lent env.pl ∗ R := by
  simp only [ovCoreSpec, ctxOpenvSpec, Spec.allowOomWhen, ov_fr, frame, stackFrame, e0, e1, e3, e4,
    e6]
  refine post_ex true ?_
  simp only [Bool.not_true, Bool.false_eq_true, if_false, he]
  rw [pure_sepConj_eq _ (by simp), pure_sepConj_eq _ h1]
  exact Satisfies.of_eq h (by simp only [KeepO]; ac_rfl)

/-- The outcome `OutOfMemory`. -/
theorem ov_oom {k : Kind} {env : LibEnv} {x : CtxG} {g : VecG} {s0 sf : State}
    {R : SepProp} (hc : OpenvAllocates g ∨ (g.q = none ∧ (ctxOpenvErr k x g).isSome = true))
    (hs : sf.status = .OutOfMemory) (h : sf.mem ⊨ R) :
    Outcome env.pl (ovCoreSpec k cpu env) (x, g) R s0 sf := by
  refine Or.inr (Or.inr (Or.inr ⟨hs, ?_⟩))
  simp only [withData, ovCoreSpec, ctxOpenvSpec, Spec.allowOomWhen]
  rw [sat_pure_sep]
  exact ⟨hc, h⟩

/-- The frame joined back: saved registers, locals, the 5424 bytes below. -/
theorem ov_frame {m : Memory} {T : BitVec 64} {r : BitVec 5 → BitVec 64} {F : SepProp}
    (hm : m ⊨ SavedO T r ∗ memRegion (T - 528#64) 528 ∗ memRegion (T - 528#64 - 5424#64) 1328 ∗
      memRegion (T - 528#64 - 4096#64) 4096 ∗ F) :
    m ⊨ memRegion (T + 96#64 - 6048#64) 6048 ∗ F := by
  have h1 := savedO_region hm
  have h2 := sat_merge (a := T - 528#64 - 5424#64) (b := T - 528#64 - 4096#64) (n := 1328) (k := 4096)
    (by bv_omega) (by omega) (by omega) (Satisfies.of_eq h1 (by ac_rfl) :
      m ⊨ memRegion (T - 528#64 - 5424#64) 1328 ∗ memRegion (T - 528#64 - 4096#64) 4096 ∗
        (memRegion T 96 ∗ memRegion (T - 528#64) 528 ∗ F))
  have h3 := sat_merge (a := T - 528#64 - 5424#64) (b := T - 528#64) (n := 1328 + 4096) (k := 528)
    (by bv_omega) (by omega) (by omega) (Satisfies.of_eq h2 (by ac_rfl) :
      m ⊨ memRegion (T - 528#64 - 5424#64) (1328 + 4096) ∗ memRegion (T - 528#64) 528 ∗
        (memRegion T 96 ∗ F))
  have h4 := sat_merge (a := T - 528#64 - 5424#64) (b := T) (n := 1328 + 4096 + 528) (k := 96)
    (by bv_omega) (by omega) (by omega) (Satisfies.of_eq h3 (by ac_rfl) :
      m ⊨ memRegion (T - 528#64 - 5424#64) (1328 + 4096 + 528) ∗ memRegion T 96 ∗ F)
  rw [show T - 528#64 - 5424#64 = T + 96#64 - 6048#64 by bv_omega] at h4
  exact h4

/-- From index 63 to the end of a failure: the zeroing loop, `*out_total_bytes = 0`, `w0 := w22`
(0) and the epilogue. -/
theorem ov_zero_end {env : LibEnv} (hE : EnvOk cpu env ex) {T iv lenp : BitVec 64}
    {zs : List (BitVec 64 × Nat)} {F : SepProp} {r0 : BitVec 5 → BitVec 64} {lc : List (BitVec 8)}
    {Q : State → Prop}
    (halT : T &&& 0b1111#64 = 0#64) (hL : 24 * zs.length < 2 ^ 64)
    (hlen : ∀ i (hi : i < zs.length), zs[i].2 < 2 ^ 64)
    (hrd : ZReads ((lenp ↦ₛ lc) ∗ SavedO T r0 ∗ F) iv zs) (hlc : lc.length = 8)
    {s1 : State} {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    (hQ : ∀ (s' : State) (r' : BitVec 5 → BitVec 64) (ps' : PState) (m' : Memory)
      (v' : BitVec 5 → BitVec 128), s'.status = .Running → r' 0#5 = 0#64 →
      (∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 31 → r' k = r0 k) → VK v' v →
      (m' ⊨ ZPost zs ∗ memRegion (T - 528#64 - 4096#64) 4096 ∗ (lenp ↦ₛ zeros 8) ∗ SavedO T r0 ∗ F) →
      Q (mkS s' (r0 30#5) r' (T + 96#64) ps' m' v'))
    (hrun : s1.status = .Running) (hC : (P env.pl ex).CodeLoaded m)
    (h19 : r 19#5 = lenp) (h20 : r 20#5 = BitVec.ofNat 64 zs.length) (h21 : r 21#5 = iv)
    (h24 : r 24#5 = BitVec.ofNat 64 (24 * zs.length)) (h22 : (r 22#5).truncate 32 = 0#32)
    (hm : m ⊨ ZPre zs ∗ ZT (T - 528#64) ∗ ((lenp ↦ₛ lc) ∗ SavedO T r0 ∗ F)) :
    Reach cpu (P env.pl ex) (St env.pl s1 8452 r (T - 528#64) ps m v) Q := by
  have hP := placeable hE
  have halS : (T - 528#64) &&& 0b1111#64 = 0#64 := align_sub T 528 (by decide) (by decide) halT
  refine zo_all hE halS hL hlen hrd ?_ hrun hC h20 h21 h24 (KRo.refl r) (VK.refl v) hm
  intro s2 r2 ps2 m2 v2 hr2 hC2 hm2 kr vk
  have e19 : r2 19#5 = lenp := by rw [kr 19#5 (by decide) (by decide) (by decide) (by decide), h19]
  have e22 : r2 22#5 = r 22#5 := kr 22#5 (by decide) (by decide) (by decide) (by decide)
  refine ov_end_fail hP hr2 hC2 halT e19 hlc (F := ZPost zs ∗ memRegion (T - 528#64 - 4096#64) 4096 ∗ F)
    (Satisfies.of_eq hm2 (by ac_rfl)) ?_
  intro r' m' e0 ek hm' hC'
  refine hQ s2 r' ps2 m' v2 hr2 (by rw [e0, e22, h22]; rfl) ek vk (Satisfies.of_eq hm' (by ac_rfl))

/-! # Part G: `EVP_AEAD_CTX_openv`, the error pushes

`OUTPUT_ALIASES_INPUT` (index 48, on to 61), `TOO_LARGE` (index 55) and the call of
`ERR_put_error(30, 0, reason, file, line)` at index 61, then `w22 := 0` (index 62); `BAD_DECRYPT`
(index 165) with its call at index 171. -/
/-- Registers `19`–`29` as in `r` (the callee-saved ones). -/
def K19 (r' r : BitVec 5 → BitVec 64) : Prop :=
  ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → r' k = r k

/-- What follows `ERR_put_error`'s return, at `off`. -/
abbrev PutKo (env : LibEnv) (q : ErrQ) (e : BitVec 32) (S : BitVec 64) (G : SepProp) (off : Nat)
    (r : BitVec 5 → BitVec 64) (v : BitVec 5 → BitVec 128) (Q : State → Prop) : Prop :=
  ∀ (s2 : State) (r' : BitVec 5 → BitVec 64) (ps' : PState) (m' : Memory)
    (v' : BitVec 5 → BitVec 128), s2.status = .Running → (P env.pl ex).CodeLoaded m' →
    (m' ⊨ libPushed repC env q e ∗ memRegion (S - 4256#64) 4256 ∗ Lent env.pl ∗ G) →
    K19 r' r → VK v' v → Reach cpu (P env.pl ex) (St env.pl s2 off r' S ps' m' v') Q

/-- The call at index 61 (then `w22 := 0`). -/
theorem ov_put61 {env : LibEnv} (hE : EnvOk cpu env ex) (q : ErrQ) (e : BitVec 32) {s1 : State}
    (hrun : s1.status = .Running) {m : Memory} (hC : (P env.pl ex).CodeLoaded m)
    {r : BitVec 5 → BitVec 64} {S : BitVec 64} {ps : PState} {v : BitVec 5 → BitVec 128}
    {G : SepProp} {Q : State → Prop} (hal : S &&& 0b1111#64 = 0#64)
    (h0 : (r 0#5).truncate 32 = 30#32)
    (he : (((r 0#5).truncate 32 <<< 24) ||| ((r 2#5).truncate 32 &&& 0xfff#32)) = e)
    (hm : m ⊨ libState repC env q ∗ memRegion (S - 4256#64) 4256 ∗ Lent env.pl ∗ G)
    (hk : PutKo (ex := ex) (cpu := cpu) env q e S G 8452 (upd r 22#5 0#64) v Q)
    (hoom : q = none → ∀ sf : State, sf.status = .OutOfMemory → (sf.mem ⊨ G) → Q sf) :
    Reach cpu (P env.pl ex) (St env.pl s1 8444 r S ps m v) Q := by
  have hP := placeable hE
  refine go_call hP hrun hC slO 61 8444 0x14bc "ERR_put_error" (by decide +kernel)
    (by decide +kernel) (by unfold bsslAeadText; decide +kernel) ?_
  refine call_put hE q e G hrun hal hC (by simp [upd, h0]) (by simpa [upd] using he) hm ?_ hoom
  intro sf hret hpost
  refine Reach.congr (mkS_of_ret hret (pc := A env.pl 8448) (by simp [upd])) ?_
  refine go hP hret.running hret.code slO 62 _ (by rfl) (ex_mov_wzr 22#5 (by decide)) ?_
  rw [A4]
  refine hk sf _ _ _ _ hret.running hret.code hpost ?_ (VK.of_ret hret)
  intro j a b
  by_cases h22 : j = 22#5
  · subst h22; simp [upd]
  · rw [upd_ne _ _ h22, hret.kept j a b, upd_ne _ _ (by rintro rfl; simp at b), upd_ne _ _ h22]

/-- The call at index 171. -/
theorem ov_put171 {env : LibEnv} (hE : EnvOk cpu env ex) (q : ErrQ) (e : BitVec 32) {s1 : State}
    (hrun : s1.status = .Running) {m : Memory} (hC : (P env.pl ex).CodeLoaded m)
    {r : BitVec 5 → BitVec 64} {S : BitVec 64} {ps : PState} {v : BitVec 5 → BitVec 128}
    {G : SepProp} {Q : State → Prop} (hal : S &&& 0b1111#64 = 0#64)
    (h0 : (r 0#5).truncate 32 = 30#32)
    (he : (((r 0#5).truncate 32 <<< 24) ||| ((r 2#5).truncate 32 &&& 0xfff#32)) = e)
    (hm : m ⊨ libState repC env q ∗ memRegion (S - 4256#64) 4256 ∗ Lent env.pl ∗ G)
    (hk : PutKo (ex := ex) (cpu := cpu) env q e S G 8888 r v Q)
    (hoom : q = none → ∀ sf : State, sf.status = .OutOfMemory → (sf.mem ⊨ G) → Q sf) :
    Reach cpu (P env.pl ex) (St env.pl s1 8884 r S ps m v) Q := by
  have hP := placeable hE
  refine go_call hP hrun hC slO 171 8884 0x14bc "ERR_put_error" (by decide +kernel)
    (by decide +kernel) (by unfold bsslAeadText; decide +kernel) ?_
  refine call_put hE q e G hrun hal hC (by simp [upd, h0]) (by simpa [upd] using he) hm ?_ hoom
  intro sf hret hpost
  refine Reach.congr (mkS_of_ret hret (pc := A env.pl 8888) (by simp [upd])) ?_
  refine hk sf _ _ _ _ hret.running hret.code hpost ?_ (VK.of_ret hret)
  intro j a b
  rw [hret.kept j a b, upd_ne _ _ (by rintro rfl; simp at b)]

/-- `CIPHER_R_OUTPUT_ALIASES_INPUT`, from index 48. -/
theorem ov_alias_err {env : LibEnv} (hE : EnvOk cpu env ex) (q : ErrQ) {s1 : State}
    (hrun : s1.status = .Running) {m : Memory} (hC : (P env.pl ex).CodeLoaded m)
    {r : BitVec 5 → BitVec 64} {S : BitVec 64} {ps : PState} {v : BitVec 5 → BitVec 128}
    {G : SepProp} {Q : State → Prop} (hal : S &&& 0b1111#64 = 0#64)
    (hm : m ⊨ libState repC env q ∗ memRegion (S - 4256#64) 4256 ∗ Lent env.pl ∗ G)
    (hk : PutKo (ex := ex) (cpu := cpu) env q eOutputAliasesInput S G 8452 (upd r 22#5 0#64) v Q)
    (hoom : q = none → ∀ sf : State, sf.status = .OutOfMemory → (sf.mem ⊨ G) → Q sf) :
    Reach cpu (P env.pl ex) (St env.pl s1 8392 r S ps m v) Q := by
  have hP := placeable hE
  refine go_adrp hP hrun hC slO 48 8392 3#5 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) fun t => ?_
  refine go hP hrun hC slO 50 _ (by rfl) (ex_movz32 0#5 (by decide) 0x1e#16) ?_
  rw [A4]
  refine go hP hrun hC slO 51 _ (by rfl) (ex_mov_wzr 1#5 (by decide)) ?_
  rw [A4]
  refine go hP hrun hC slO 52 _ (by rfl) (ex_movz32 2#5 (by decide) 0x73#16) ?_
  rw [A4]
  refine go hP hrun hC slO 53 _ (by rfl) (ex_movz32 4#5 (by decide) 0x1e8#16) ?_
  rw [A4]
  refine go hP hrun hC slO 54 _ (by rfl) (ex_b _) ?_
  rw [Abr env.pl 8416 8444 _ (by decide)]
  refine ov_put61 hE q eOutputAliasesInput hrun hC hal (by simp [upd]) (by simp [upd]; decide) hm
    ?_ hoom
  intro s2 r' ps' m' v' hr2 hC2 hm2 kr vk
  refine hk s2 r' ps' m' v' hr2 hC2 hm2 ?_ vk
  intro j a b
  rw [kr j a b]
  by_cases h22 : j = 22#5
  · subst h22; simp [upd]
  · simp only [upd_apply]
    rw [if_neg h22, if_neg h22]
    repeat rw [if_neg (by rintro rfl; simp at a)]

/-- `CIPHER_R_TOO_LARGE`, from index 55. -/
theorem ov_large_err {env : LibEnv} (hE : EnvOk cpu env ex) (q : ErrQ) {s1 : State}
    (hrun : s1.status = .Running) {m : Memory} (hC : (P env.pl ex).CodeLoaded m)
    {r : BitVec 5 → BitVec 64} {S : BitVec 64} {ps : PState} {v : BitVec 5 → BitVec 128}
    {G : SepProp} {Q : State → Prop} (hal : S &&& 0b1111#64 = 0#64)
    (hm : m ⊨ libState repC env q ∗ memRegion (S - 4256#64) 4256 ∗ Lent env.pl ∗ G)
    (hk : PutKo (ex := ex) (cpu := cpu) env q eTooLarge S G 8452 (upd r 22#5 0#64) v Q)
    (hoom : q = none → ∀ sf : State, sf.status = .OutOfMemory → (sf.mem ⊨ G) → Q sf) :
    Reach cpu (P env.pl ex) (St env.pl s1 8420 r S ps m v) Q := by
  have hP := placeable hE
  refine go_adrp hP hrun hC slO 55 8420 3#5 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) fun t => ?_
  refine go hP hrun hC slO 57 _ (by rfl) (ex_movz32 0#5 (by decide) 0x1e#16) ?_
  rw [A4]
  refine go hP hrun hC slO 58 _ (by rfl) (ex_mov_wzr 1#5 (by decide)) ?_
  rw [A4]
  refine go hP hrun hC slO 59 _ (by rfl) (ex_movz32 2#5 (by decide) 0x75#16) ?_
  rw [A4]
  refine go hP hrun hC slO 60 _ (by rfl) (ex_movz32 4#5 (by decide) 0x1df#16) ?_
  rw [A4]
  refine ov_put61 hE q eTooLarge hrun hC hal (by simp [upd]) (by simp [upd]; decide) hm
    ?_ hoom
  intro s2 r' ps' m' v' hr2 hC2 hm2 kr vk
  refine hk s2 r' ps' m' v' hr2 hC2 hm2 ?_ vk
  intro j a b
  rw [kr j a b]
  by_cases h22 : j = 22#5
  · subst h22; simp [upd]
  · simp only [upd_apply]
    rw [if_neg h22, if_neg h22]
    repeat rw [if_neg (by rintro rfl; simp at a)]

/-- `CIPHER_R_BAD_DECRYPT`, from index 165, on to index 172. -/
theorem ov_bad_err {env : LibEnv} (hE : EnvOk cpu env ex) (q : ErrQ) {s1 : State}
    (hrun : s1.status = .Running) {m : Memory} (hC : (P env.pl ex).CodeLoaded m)
    {r : BitVec 5 → BitVec 64} {S : BitVec 64} {ps : PState} {v : BitVec 5 → BitVec 128}
    {G : SepProp} {Q : State → Prop} (hal : S &&& 0b1111#64 = 0#64)
    (hm : m ⊨ libState repC env q ∗ memRegion (S - 4256#64) 4256 ∗ Lent env.pl ∗ G)
    (hk : PutKo (ex := ex) (cpu := cpu) env q eBadDecrypt S G 8888 r v Q)
    (hoom : q = none → ∀ sf : State, sf.status = .OutOfMemory → (sf.mem ⊨ G) → Q sf) :
    Reach cpu (P env.pl ex) (St env.pl s1 8860 r S ps m v) Q := by
  have hP := placeable hE
  refine go_adrp hP hrun hC slO 165 8860 3#5 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) fun t => ?_
  refine go hP hrun hC slO 167 _ (by rfl) (ex_movz32 0#5 (by decide) 0x1e#16) ?_
  rw [A4]
  refine go hP hrun hC slO 168 _ (by rfl) (ex_mov_wzr 1#5 (by decide)) ?_
  rw [A4]
  refine go hP hrun hC slO 169 _ (by rfl) (ex_movz32 2#5 (by decide) 0x65#16) ?_
  rw [A4]
  refine go hP hrun hC slO 170 _ (by rfl) (ex_movz32 4#5 (by decide) 0x1f9#16) ?_
  rw [A4]
  refine ov_put171 hE q eBadDecrypt hrun hC hal (by simp [upd]) (by simp [upd]; decide) hm
    ?_ hoom
  intro s2 r' ps' m' v' hr2 hC2 hm2 kr vk
  refine hk s2 r' ps' m' v' hr2 hC2 hm2 ?_ vk
  intro j a b
  rw [kr j a b]
  simp only [upd_apply]
  repeat rw [if_neg (by rintro rfl; simp at a)]

end ChachaPolyPubfam.Open.PartG
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartG
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw ChachaPolyPubfam.Open.PartE VerifiedLibraries.Musl
variable {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
/-! # Part G: `EVP_AEAD_CTX_openv`, the success count and the free

Indices 140–157 (after the method returned nonzero: the lengths of the cut iovecs added up into
`*out_total_bytes`, `w23 = w22 = 1`) and 172–178 (`w23 = w22 = 0` on a failure; then
`OPENSSL_free` of the array's heap pointer and the branch on `w23`: index 76 on success, the zeroing
path at index 63 otherwise). -/
/-! ## The free (indices 174–178) -/
/-- From index 174: `x0 := [sp + 0x70]`, `[sp + 0x200] := 0`, `OPENSSL_free(x0)`, then index 76
when bit 0 of `w23` is set, else index 63. -/
theorem ov_free {env : LibEnv} (hE : EnvOk cpu env ex) {s1 : State}
    (hrun : s1.status = .Running) {m : Memory} (hC : (P env.pl ex).CodeLoaded m)
    {r : BitVec 5 → BitVec 64} {S p : BitVec 64} {n : Nat} {c : BitVec 8} {ps : PState}
    {v : BitVec 5 → BitVec 128} {G : SepProp} {Q : State → Prop} (hal : S &&& 0b1111#64 = 0#64)
    (hm : m ⊨ ((S + 0x70#64) ↦₆₄ p) ∗ ((S + 0x200#64) ↦ₛ [c]) ∗ env.A.pool ∗
      (if p = 0#64 then SepProp.emp else opensslBlock env.A p n ∗ memRegion p n) ∗
      memRegion (S - 4128#64) 4128 ∗ Lent env.pl ∗ G)
    (hk : ∀ (s2 : State) (r' : BitVec 5 → BitVec 64) (ps' : PState) (m' : Memory)
      (v' : BitVec 5 → BitVec 128), s2.status = .Running → (P env.pl ex).CodeLoaded m' →
      (m' ⊨ ((S + 0x70#64) ↦₆₄ p) ∗ ((S + 0x200#64) ↦ₛ [0#8]) ∗ env.A.pool ∗
        memRegion (S - 4128#64) 4128 ∗ Lent env.pl ∗ G) →
      K19 r' r → VK v' v →
      Reach cpu (P env.pl ex) (St env.pl s2 (if (r 23#5).getLsbD 0 then 8504 else 8452) r' S ps' m' v') Q) :
    Reach cpu (P env.pl ex) (St env.pl s1 8896 r S ps m v) Q := by
  have hP := placeable hE
  have c70 := sat64_read hm
  refine go hP hrun hC slO 174 _ (by rfl) (ex_ldr64_sp 0#5 (by decide) 0x70#64 hal c70.2.1) ?_
  rw [A4, c70.1]
  obtain ⟨w1, -, -, n1⟩ := byte_rw (Satisfies.of_eq hm (by ac_rfl) : m ⊨ ((S + 0x200#64) ↦ₛ [c]) ∗
    (((S + 0x70#64) ↦₆₄ p) ∗ env.A.pool ∗
      (if p = 0#64 then SepProp.emp else opensslBlock env.A p n ∗ memRegion p n) ∗
      memRegion (S - 4128#64) 4128 ∗ Lent env.pl ∗ G)) 0#8
  refine goC hP hrun hC slO 175 _ (by rfl) (ex_strb_xzr_sp 0x200#64 hal w1) (fun hC1 => ?_)
  rw [A4]
  generalize m.write8 (S + 0x200#64) 0#8 = M1 at n1 hC1 ⊢
  refine go_call hP hrun hC1 slO 176 8904 0x271c "OPENSSL_free" (by decide +kernel)
    (by decide +kernel) (by unfold bsslAeadText; decide +kernel) ?_
  refine call_free hE p n (((S + 0x70#64) ↦₆₄ p) ∗ ((S + 0x200#64) ↦ₛ [0#8]) ∗ G) hrun hal hC1
    (by simp [upd]) (Satisfies.of_eq n1 (by ac_rfl)) ?_
  intro sf hret hpost
  refine Reach.congr (mkS_of_ret hret (pc := A env.pl 8908) (by simp [upd])) ?_
  have hr2 := hret.running
  have hC2 := hret.code
  have e23 : sf.regs.regs 23#5 = r 23#5 := by
    rw [hret.kept 23#5 (by decide) (by decide)]; simp [upd]
  have kr : K19 sf.regs.regs r := by
    intro j a b
    rw [hret.kept j a b, upd_ne _ _ (by rintro rfl; simp at b), upd_ne _ _ (by rintro rfl; simp at a)]
  have hm2 : sf.mem ⊨ ((S + 0x70#64) ↦₆₄ p) ∗ ((S + 0x200#64) ↦ₛ [0#8]) ∗ env.A.pool ∗
      memRegion (S - 4128#64) 4128 ∗ Lent env.pl ∗ G := Satisfies.of_eq hpost (by ac_rfl)
  refine go hP hr2 hC2 slO 177 _ (by rfl) (ex_tbz0 23#5 (by decide) 0xfffffffffffffe38#64) ?_
  rw [e23]
  by_cases hb : (r 23#5).getLsbD 0 = true
  · rw [if_neg (by simp [hb]), A4]
    refine go hP hr2 hC2 slO 178 _ (by rfl) (ex_b _) ?_
    rw [Abr env.pl 8912 8504 _ (by decide)]
    simp only [hb, if_true] at hk
    exact hk sf _ _ _ _ hr2 hC2 hm2 kr (VK.of_ret hret)
  · rw [if_pos (by simpa using hb), Abr env.pl 8908 8452 _ (by decide)]
    simp only [hb, if_false, Bool.false_eq_true] at hk
    exact hk sf _ _ _ _ hr2 hC2 hm2 kr (VK.of_ret hret)

/-- Index 172–173 (`w23 = w22 = 0`) and the free. -/
theorem ov_fail172 {env : LibEnv} (hE : EnvOk cpu env ex) {s1 : State}
    (hrun : s1.status = .Running) {m : Memory} (hC : (P env.pl ex).CodeLoaded m)
    {r : BitVec 5 → BitVec 64} {S p : BitVec 64} {n : Nat} {c : BitVec 8} {ps : PState}
    {v : BitVec 5 → BitVec 128} {G : SepProp} {Q : State → Prop} (hal : S &&& 0b1111#64 = 0#64)
    (hm : m ⊨ ((S + 0x70#64) ↦₆₄ p) ∗ ((S + 0x200#64) ↦ₛ [c]) ∗ env.A.pool ∗
      (if p = 0#64 then SepProp.emp else opensslBlock env.A p n ∗ memRegion p n) ∗
      memRegion (S - 4128#64) 4128 ∗ Lent env.pl ∗ G)
    (hk : ∀ (s2 : State) (r' : BitVec 5 → BitVec 64) (ps' : PState) (m' : Memory)
      (v' : BitVec 5 → BitVec 128), s2.status = .Running → (P env.pl ex).CodeLoaded m' →
      (m' ⊨ ((S + 0x70#64) ↦₆₄ p) ∗ ((S + 0x200#64) ↦ₛ [0#8]) ∗ env.A.pool ∗
        memRegion (S - 4128#64) 4128 ∗ Lent env.pl ∗ G) →
      K19 r' (upd (upd r 23#5 0#64) 22#5 0#64) → VK v' v →
      Reach cpu (P env.pl ex) (St env.pl s2 8452 r' S ps' m' v') Q) :
    Reach cpu (P env.pl ex) (St env.pl s1 8888 r S ps m v) Q := by
  have hP := placeable hE
  refine go hP hrun hC slO 172 _ (by rfl) (ex_mov_wzr 23#5 (by decide)) ?_
  rw [A4]
  refine go hP hrun hC slO 173 _ (by rfl) (ex_mov_wzr 22#5 (by decide)) ?_
  rw [A4]
  refine ov_free hE hrun hC hal hm ?_
  intro s2 r' ps' m' v' hr2 hC2 hm2 kr vk
  have : (upd (upd r 23#5 0#64) 22#5 0#64 23#5).getLsbD 0 = false := by simp [upd]
  rw [this]
  exact hk s2 r' ps' m' v' hr2 hC2 hm2 kr vk

/-! ## The count (indices 140–157) -/
/-- The records at `a` with the lengths `L`. -/
abbrev LReads (m : Memory) (a : BitVec 64) (L : List Nat) : Prop :=
  ∀ i (hi : i < L.length), m.canRead (a + BitVec.ofNat 64 (24 * i + 16)) 8 = true ∧
    m.read64 (a + BitVec.ofNat 64 (24 * i + 16)) = BitVec.ofNat 64 L[i]

theorem sum_loop (hP : bsslAeadLib.Placeable pl) {s0 : State} (hrun : s0.status = .Running)
    {m : Memory} (hC : (P pl ex).CodeLoaded m) (a : BitVec 64) (L : List Nat)
    (hrd : LReads m a L) (hn24 : 24 * L.length < 2 ^ 64) {sp : BitVec 64}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} :
    ∀ (j i : Nat) (r : BitVec 5 → BitVec 64) (ps : PState), i + (j + 1) = L.length →
      r 10#5 = a + BitVec.ofNat 64 (24 * i + 16) → r 9#5 = BitVec.ofNat 64 (24 * (j + 1)) →
      r 8#5 = BitVec.ofNat 64 (L.take i).sum →
      (∀ (r' : BitVec 5 → BitVec 64) (ps' : PState), r' 8#5 = BitVec.ofNat 64 L.sum →
        (∀ k : BitVec 5, k ≠ 8#5 → k ≠ 9#5 → k ≠ 10#5 → k ≠ 11#5 → r' k = r k) →
        Reach cpu (P pl ex) (St pl s0 8816 r' sp ps' m v) Q) →
      Reach cpu (P pl ex) (St pl s0 8800 r sp ps m v) Q := by
  intro j
  induction j with
  | zero => ?_
  | succ j ih => ?_
  all_goals
    intro i r ps hij h10 h9 h8 hk'
    have hi : i < L.length := by omega
    obtain ⟨c8, x8⟩ := hrd i hi
    refine go hP hrun hC slO 150 _ (by rfl)
      (ex_ldr64_post 11#5 10#5 (by decide) (by decide) (by decide) 24#64 (by rw [h10]; exact c8)) ?_
    rw [A4]
    refine go hP hrun hC slO 151 _ (by rfl) (ex_subs_imm 9#5 9#5 (by decide) (by decide) 0x018#12) ?_
    rw [A4]
    refine go hP hrun hC slO 152 _ (by rfl) (ex_add_shift0 8#5 11#5 8#5 (by decide) (by decide) (by decide)) ?_
    rw [A4]
    refine go hP hrun hC slO 153 _ (by rfl) (ex_bcond .NE _) ?_
    have hS1 := sum_take_succ' L i hi
    simp only [upd_apply, BitVec.reduceEq, if_false, if_true, ↓reduceIte]
    rw [h9, ne_sub]
  · rw [if_neg (by simp), A4]
    refine hk' _ _ ?_ ?_
    · simp only [upd_apply, BitVec.reduceEq, if_false, if_true, ↓reduceIte]
      rw [h10, x8, h8, ← BitVec.ofNat_add]
      have : (L.take (i + 1)).sum = L.sum := by rw [List.take_of_length_le (by omega)]
      rw [← this, hS1, Nat.add_comm]
    · intro k a8 a9 a10 a11
      simp only [upd_apply, if_neg a8, if_neg a9, if_neg a10, if_neg a11]
  · rw [if_pos (by
      simp only [decide_eq_true_eq]
      exact (ofNat_ne_k (j + 1) 24 (by omega) (by decide) (by decide)).2 (by omega)),
      Abr pl 8812 8800 _ (by decide)]
    refine ih (i + 1) _ _ (by omega) ?_ ?_ ?_ ?_
    · simp only [upd_apply, BitVec.reduceEq, if_true, if_false, ↓reduceIte]
      rw [h10, BitVec.add_assoc, show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl,
        ← BitVec.ofNat_add]
      congr 2
    · simp only [upd_apply, BitVec.reduceEq, if_true, if_false, ↓reduceIte]
      rw [ofNat_mul_sub (j + 1) 24 (by omega) (by decide)]
    · simp only [upd_apply, BitVec.reduceEq, if_true, if_false, ↓reduceIte]
      rw [h10, x8, h8, ← BitVec.ofNat_add, hS1, Nat.add_comm]
    · intro r' ps' e8 ek
      refine hk' r' ps' e8 fun k a8 a9 a10 a11 => ?_
      rw [ek k a8 a9 a10 a11]
      simp only [upd_apply, if_neg a8, if_neg a9, if_neg a10, if_neg a11]

theorem eq0 (x : BitVec 64) :
    ConditionHolds .EQ (AddWithCarry64 x 18446744073709551615#64 true).2 = decide (x = 0#64) := by
  have := eq_sub x 0#64
  rwa [show (~~~(0#64) : BitVec 64) = 18446744073709551615#64 from rfl] at this

/-- Indices 140–157: the lengths of the `L.length` records at `a` (the inline storage `x27` when the
heap count `hc` is 0, else the heap pointer `p`) added up into `*out_total_bytes`, `w23 = w22 = 1`,
on to index 174. -/
theorem ov_count {env : LibEnv} {s1 : State} (hP : bsslAeadLib.Placeable env.pl)
    (hrun : s1.status = .Running) {m : Memory} (hC : (P env.pl ex).CodeLoaded m)
    {r : BitVec 5 → BitVec 64} {S p hc a lenp : BitVec 64} {cb : BitVec 8} {lc : List (BitVec 8)}
    {L : List Nat} {ps : PState} {v : BitVec 5 → BitVec 128} {G : SepProp} {Q : State → Prop}
    (hal : S &&& 0b1111#64 = 0#64) (hlc : lc.length = 8) (hL : 24 * L.length < 2 ^ 64)
    (h19 : r 19#5 = lenp) (h27 : r 27#5 = S + 0x70#64 + 16#64)
    (hsel : (if hc = 0#64 then cb.zeroExtend 64 else hc) = BitVec.ofNat 64 L.length)
    (hbase : (if hc = 0#64 then S + 0x70#64 + 16#64 else p) = a)
    (hrd : LReads m a L)
    (hm : m ⊨ ((S + 0x70#64) ↦₆₄ p) ∗ ((S + 0x70#64 + 8#64) ↦₆₄ hc) ∗ ((S + 0x200#64) ↦ₛ [cb]) ∗
      (lenp ↦ₛ lc) ∗ G)
    (hk : ∀ (r' : BitVec 5 → BitVec 64) (ps' : PState) (m' : Memory),
      (P env.pl ex).CodeLoaded m' →
      (m' ⊨ ((S + 0x70#64) ↦₆₄ p) ∗ ((S + 0x70#64 + 8#64) ↦₆₄ hc) ∗ ((S + 0x200#64) ↦ₛ [cb]) ∗
        (lenp ↦ₛ leN 8 L.sum) ∗ G) →
      (r' 23#5).getLsbD 0 = true → r' 22#5 = 1#64 →
      (∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → k ≠ 22#5 → k ≠ 23#5 → r' k = r k) →
      Reach cpu (P env.pl ex) (St env.pl s1 8896 r' S ps' m' v) Q) :
    Reach cpu (P env.pl ex) (St env.pl s1 8760 r S ps m v) Q := by
  have c70 := sat64_read hm
  have c78 := sat64_read (Satisfies.of_eq hm (by ac_rfl) : m ⊨ ((S + 0x70#64 + 8#64) ↦₆₄ hc) ∗
    (((S + 0x70#64) ↦₆₄ p) ∗ ((S + 0x200#64) ↦ₛ [cb]) ∗ (lenp ↦ₛ lc) ∗ G))
  obtain ⟨-, x200, c200, -⟩ := byte_rw (Satisfies.of_eq hm (by ac_rfl) : m ⊨ ((S + 0x200#64) ↦ₛ [cb]) ∗
    (((S + 0x70#64) ↦₆₄ p) ∗ ((S + 0x70#64 + 8#64) ↦₆₄ hc) ∗ (lenp ↦ₛ lc) ∗ G)) 0#8
  refine go hP hrun hC slO 140 _ (by rfl) (ex_ldp64_sp 10#5 8#5 (by decide) (by decide) 0x70#64 hal
    c70.2.1 c78.2.1) ?_
  rw [A4, c70.1, c78.1]
  refine go hP hrun hC slO 141 _ (by rfl) (ex_ldrb_sp 9#5 (by decide) 0x200#64 hal c200) ?_
  rw [A4, x200]
  refine go hP hrun hC slO 142 _ (by rfl) (ex_cmp_imm 8#5 (by decide) 0#12) ?_
  rw [A4]
  refine go hP hrun hC slO 143 _ (by rfl) (ex_csel .EQ 9#5 9#5 8#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC slO 144 _ (by rfl) (ex_csel .EQ 10#5 27#5 10#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC slO 145 _ (by rfl) (ex_mov_xzr 8#5 (by decide)) ?_
  rw [A4]
  have q0 : ((0#12 : BitVec 12).zeroExtend 64 : BitVec 64) = 0#64 := rfl
  refine reach_gen_regs fun R hR => ?_
  have R9 : R 9#5 = BitVec.ofNat 64 L.length := by
    rw [hR, ← hsel]
    by_cases hc0 : hc = 0#64
    · simp [upd, q0, eq0, hc0]
    · simp [upd, q0, eq0, hc0]
  have R10 : R 10#5 = a := by
    rw [hR, ← hbase]
    by_cases hc0 : hc = 0#64
    · simp [upd, q0, eq0, hc0, h27]
    · simp [upd, q0, eq0, hc0]
  have R8 : R 8#5 = 0#64 := by rw [hR]; simp [upd]
  have Rk : ∀ k : BitVec 5, k ≠ 8#5 → k ≠ 9#5 → k ≠ 10#5 → R k = r k := by
    intro k a8 a9 a10; rw [hR]; simp only [upd_apply, if_neg a8, if_neg a9, if_neg a10]
  clear hR
  -- the end, from index 154
  have tail : ∀ (r' : BitVec 5 → BitVec 64) (ps' : PState), r' 8#5 = BitVec.ofNat 64 L.sum →
      (∀ k : BitVec 5, k ≠ 8#5 → k ≠ 9#5 → k ≠ 10#5 → k ≠ 11#5 → r' k = R k) →
      Reach cpu (P env.pl ex) (St env.pl s1 8816 r' S ps' m v) Q := by
    intro r' ps' e8 ek
    have e19 : r' 19#5 = lenp := by
      rw [ek 19#5 (by decide) (by decide) (by decide) (by decide),
        Rk 19#5 (by decide) (by decide) (by decide), h19]
    have hm1 := sat_bytes_region 8 hlc (Satisfies.of_eq hm (by ac_rfl) : m ⊨ (lenp ↦ₛ lc) ∗
      (((S + 0x70#64) ↦₆₄ p) ∗ ((S + 0x70#64 + 8#64) ↦₆₄ hc) ∗ ((S + 0x200#64) ↦ₛ [cb]) ∗ G))
    obtain ⟨w, hm2⟩ := sat_cell hm1
    have hw := (sat64_read hm2).2.2
    have hm3 := sat64_write hm2 (BitVec.ofNat 64 L.sum)
    refine goC hP hrun hC slO 154 _ (by rfl)
      (ex_str64_gpr 8#5 19#5 (by decide) (by decide) 0#64 (by rw [BitVec.add_zero, e19]; exact hw))
      (fun hC1 => ?_)
    rw [A4]
    rw [BitVec.add_zero, e19, e8] at hC1
    rw [BitVec.add_zero, e19, e8]
    rw [pointsTo64_eq_bytes, unpack64_leN, leN8_ofNat] at hm3
    refine go hP hrun hC1 slO 155 _ (by rfl) (ex_movz32 23#5 (by decide) 1#16) ?_
    rw [A4]
    refine go hP hrun hC1 slO 156 _ (by rfl) (ex_movz32 22#5 (by decide) 1#16) ?_
    rw [A4]
    refine go hP hrun hC1 slO 157 _ (by rfl) (ex_b _) ?_
    rw [Abr env.pl 8828 8896 _ (by decide)]
    refine hk _ _ _ hC1 (Satisfies.of_eq hm3 (by ac_rfl)) (by simp [upd]) (by simp [upd]) ?_
    intro k a b n22 n23
    have n8 : k ≠ 8#5 := by rintro rfl; simp at a
    have n9 : k ≠ 9#5 := by rintro rfl; simp at a
    have n10 : k ≠ 10#5 := by rintro rfl; simp at a
    have n11 : k ≠ 11#5 := by rintro rfl; simp at a
    simp only [upd_apply, if_neg n22, if_neg n23]
    rw [ek k n8 n9 n10 n11, Rk k n8 n9 n10]
  refine go hP hrun hC slO 146 _ (by rfl) (ex_cbz 9#5 (by decide) 0x20#64) ?_
  rw [R9]
  by_cases h0 : L.length = 0
  · rw [if_pos (by rw [h0]), Abr env.pl 8784 8816 _ (by decide)]
    have : L = [] := List.eq_nil_of_length_eq_zero h0
    subst this
    exact tail R _ (by rw [R8]; rfl) (fun _ _ _ _ _ => rfl)
  rw [if_neg (by
    intro he
    have := congrArg BitVec.toNat he
    rw [ofNat_toNat_lt _ (by omega)] at this
    exact h0 (by simpa using this)), A4]
  refine go hP hrun hC slO 147 _ (by rfl)
    (ex_add_shift 9#5 9#5 9#5 (by decide) (by decide) (by decide) .LSL 1) ?_
  rw [A4]
  refine go hP hrun hC slO 148 _ (by rfl) (ex_add_imm 10#5 10#5 (by decide) (by decide) 0x010#12) ?_
  rw [A4]
  refine go hP hrun hC slO 149 _ (by rfl) (ex_bitfield .UBFM 9#5 9#5 (by decide) (by decide) 61 60) ?_
  rw [A4, lsl3']
  refine sum_loop hP hrun hC a L hrd hL (L.length - 1) 0 _ _ (by omega) ?_ ?_ ?_ ?_
  · simp only [upd_apply, BitVec.reduceEq, if_false, if_true, ↓reduceIte, R10]; rfl
  · simp only [upd_apply, BitVec.reduceEq, if_false, if_true, ↓reduceIte, shift64, R9]
    rw [ofNat24, ofNat_toNat_lt _ (by omega)]
    congr 2; omega
  · simp only [upd_apply, BitVec.reduceEq, if_false, if_true, ↓reduceIte, R8]; rfl
  · intro r' ps' e8 ek
    refine tail r' ps' e8 fun k a8 a9 a10 a11 => ?_
    rw [ek k a8 a9 a10 a11]
    simp only [upd_apply, if_neg a9, if_neg a10]

end ChachaPolyPubfam.Open.PartG
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartG
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw ChachaPolyPubfam.Open.PartE VerifiedLibraries.Musl
variable {cpu : V2.Cpu} {ex : String → Option (State → State)}
/-! # Part G: `EVP_AEAD_CTX_openv`, the method table and the copy of the iovec array

Indices 85–98 (the `aead` table: its slot `0x20` is `NULL`, the tag length nonzero, the
`openv_detached` slot set), 99–108 (the arguments saved, the array `{NULL, 0}` and the inline count
0 at `sp + 0x70`) and the call of `MaybeInplaceArray::CopyFrom` at index 109, through its contract
`copy_internalOkAll`. -/

theorem sat_pure_ll {p : Prop} {X Y Z : SepProp} {m : Memory} (hp : p) (h : m ⊨ (X ∗ Y) ∗ Z) :
    m ⊨ ((⌜p⌝ ∗ X) ∗ Y) ∗ Z := by
  have e : ((⌜p⌝ ∗ X) ∗ Y) ∗ Z = ⌜p⌝ ∗ ((X ∗ Y) ∗ Z) := by
    simp only [sepConj_assoc]
  rw [e, sat_pure_sep]; exact ⟨hp, h⟩

theorem slot32 (h a z1 b z2 c d tl : List (BitVec 8)) (lh : h.length = 8) (la : a.length = 8)
    (l1 : z1.length = 8) (lb : b.length = 8) (hz : z2 = zeros 8) :
    ((h ++ (a ++ (z1 ++ (b ++ (z2 ++ (c ++ (d ++ tl))))))).drop 32).take 8 = leN 8 (0#64).toNat := by
  have e : h ++ (a ++ (z1 ++ (b ++ (z2 ++ (c ++ (d ++ tl)))))) =
      (h ++ a ++ z1 ++ b) ++ (z2 ++ (c ++ (d ++ tl))) := by simp only [List.append_assoc]
  subst hz
  rw [e, List.drop_left' (by simp only [List.length_append, lh, la, l1, lb]),
    List.take_append_of_le_length (by simp [zeros]), List.take_of_length_le (by simp [zeros])]
  decide

/-- Slot `0x20` of `k`'s table is `NULL`. -/
theorem tbytes_slot32 (k : Kind) (pl : Placement) :
    ((tbytes' k pl).drop 32).take 8 = leN 8 (0#64).toNat := by
  unfold tbytes'
  cases k
  · rw [patched4' pl _ _ _ _ (methSym .chacha) [_, _, _, _, 0#8, 0#8, 0#8, 0#8] (zeros 8) (zeros 8)
      (zeros 8) (zeros 8) (zeros 8) (zeros 8) (zeros 16) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl]
    exact slot32 _ _ _ _ _ _ _ _ rfl (bytesLE_len _) rfl (bytesLE_len _) rfl
  · rw [patched4' pl _ _ _ _ (methSym .xchacha) [_, _, _, _, 0#8, 0#8, 0#8, 0#8] (zeros 8) (zeros 8)
      (zeros 8) (zeros 8) (zeros 8) (zeros 8) (zeros 16) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl]
    exact slot32 _ _ _ _ _ _ _ _ rfl (bytesLE_len _) rfl (bytesLE_len _) rfl

/-- What `CopyFrom` leaves (besides its frame), for `this = X0`, the span `(X1, X2)` and the return
value `w0`. -/
def CopyPostX (env : LibEnv) (ro : Bool) (bs : List (BitVec 8)) (q : ErrQ)
    (X0 X1 X2 w0 : BitVec 64) : SepProp :=
  bytesIn ro X1 bs ∗
    if X2.toNat ≤ 16 then
      ⌜w0 = 1#64⌝ ∗ (X0 ↦₆₄ 0#64) ∗ ((X0 + 8#64) ↦₆₄ 0#64) ∗ ((X0 + 16#64) ↦ₛ bs) ∗
        memRegion (X0 + 16#64 + BitVec.ofNat 64 bs.length) (384 - bs.length) ∗
        ((X0 + 0x190#64) ↦ₛ [X2.truncate 8])
    else
      memRegion (X0 + 16#64) 384 ∗ ((X0 + 0x190#64) ↦ₛ [0#8]) ∗
      ∃∗ p : BitVec 64, (X0 ↦₆₄ p) ∗
        if p = 0#64 then
          ⌜w0 = 0#64 ∧ env.reliable = false⌝ ∗ ((X0 + 8#64) ↦₆₄ 0#64) ∗ libPushed repC env q eMallocFailure
        else
          ⌜w0 = 1#64 ∧ UserSpace.Range p bs.length⌝ ∗ ((X0 + 8#64) ↦₆₄ X2) ∗
            opensslBlock env.A p bs.length ∗ (p ↦ₛ bs) ∗ libState repC env q

/-- The registers after the call at index 109, as far as they are kept. -/
def RCopy (r : BitVec 5 → BitVec 64) : BitVec 5 → BitVec 64 :=
  upd (upd (upd (upd (upd r 28#5 (r 0#5)) 23#5 (r 4#5)) 26#5 (r 7#5)) 22#5 (r 5#5)) 25#5 (r 6#5)

/-- From index 85 to the return of `CopyFrom` (index 110). -/
theorem ov_copy {env : LibEnv} (hE : EnvOk cpu env ex) (k : Kind) {x : CtxG} (ro : Bool)
    (bs : List (BitVec 8)) (q : ErrQ) {s1 : State} (hrun : s1.status = .Running) {m : Memory}
    (hC : (P env.pl ex).CodeLoaded m) {r : BitVec 5 → BitVec 64} {S ctx iv n64 : BitVec 64}
    {ps : PState} {v : BitVec 5 → BitVec 128} {G : SepProp} {Q : State → Prop}
    (hal : S &&& 0b1111#64 = 0#64) (hctx : CtxOk env.pl k x.key x.tl x.c)
    (e0 : r 0#5 = ctx) (hrc : Readable m ctx x.c) (hrt : Readable m (k.table env.pl) (tbytes' k env.pl))
    (e20 : r 20#5 = n64) (e21 : r 21#5 = iv)
    (hbs : bs.length = 24 * n64.toNat) (hb8 : bs.length + 8 < 2 ^ 64)
    (hno : ¬ ((S + 0x70#64 + 16#64).toNat < (iv + BitVec.ofNat 64 bs.length).toNat ∧
      iv.toNat < (S + 0x70#64 + 16#64).toNat))
    (hm : m ⊨ memRegion (S + 0x70#64) 16 ∗ memRegion (S + 0x70#64 + 16#64) 384 ∗
      memRegion (S + 0x200#64) 1 ∗ bytesIn ro iv bs ∗
      (if n64.toNat ≤ 16 then SepProp.emp else libState repC env q) ∗
      memRegion (S - 4368#64) 4368 ∗ Lent env.pl ∗ G)
    (hk : ∀ (s2 : State) (r' : BitVec 5 → BitVec 64) (ps' : PState) (m' : Memory)
      (v' : BitVec 5 → BitVec 128), s2.status = .Running → (P env.pl ex).CodeLoaded m' →
      (m' ⊨ CopyPostX env ro bs q (S + 0x70#64) iv n64 (r' 0#5) ∗ memRegion (S - 4368#64) 4368 ∗
        Lent env.pl ∗ G) →
      K19 r' (RCopy r) → VK v' v →
      Reach cpu (P env.pl ex) (St env.pl s2 8640 r' S ps' m' v') Q)
    (hoom : 16 < n64.toNat → ∀ sf : State, sf.status = .OutOfMemory → (sf.mem ⊨ G) → Q sf) :
    Reach cpu (P env.pl ex) (St env.pl s1 8540 r S ps m v) Q := by
  have hP := placeable hE
  obtain ⟨hlen0, htab, -, -, htlb, htl1, htl16⟩ := hctx
  have hlen : x.c.length = 576 := hlen0
  have htl : x.c[568]'(by omega) = BitVec.ofNat 8 x.tl := by
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at htlb
  have hr0 := read64_leN hrc 0 (by omega) (k.table env.pl) (by rw [List.drop_zero]; exact htab)
  have hc0 := canRead_at hrc 0 8 (by omega)
  obtain ⟨tl72, -⟩ := tbytes_slot k env.pl
  have hr32 := read64_leN hrt 32 (by omega) 0#64 (tbytes_slot32 k env.pl)
  have hc32 := canRead_at hrt 32 8 (by omega)
  have hr48 := read64_leN hrt 48 (by omega) (A env.pl (methOff k)) (tbytes_slot k env.pl).2
  have hc48 := canRead_at hrt 48 8 (by omega)
  -- 85: ldr x9, [x0]
  refine go hP hrun hC slO 85 _ (by rfl) (ex_ldr_gpr_v 9#5 0#5 (by decide) (by decide) 0#64
    (b := ctx) e0 hc0 hr0) ?_
  rw [A4]
  -- 86: ldr x8, [x9, #0x20]
  refine go hP hrun hC slO 86 _ (by rfl) (ex_ldr_gpr_v 8#5 9#5 (by decide) (by decide) 0x20#64
    (b := k.table env.pl) (by simp [upd]) hc32 hr32) ?_
  rw [A4]
  -- 87: cbz x8
  refine go hP hrun hC slO 87 _ (by rfl) (ex_cbz 8#5 (by decide) 0x20#64) ?_
  rw [if_pos (by simp [upd]), Abr env.pl 8548 8580 _ (by decide)]
  -- 95: ldrb w8, [x0, #0x238]
  have hb568 := (hrc 568 (by omega)).1
  have hcr := canRead_slice hrc 568 1 (by omega)
  refine go hP hrun hC slO 95 _ (by rfl) (ex_ldrb_v 8#5 0#5 (by decide) (by decide) 0x238#64
    (b := ctx) (x := BitVec.ofNat 64 x.tl) (by simp [upd, e0]) hcr
    (by rw [hb568, htl, zext_ofNat8' _ (by omega)])) ?_
  rw [A4]
  -- 96: cbz w8
  refine go hP hrun hC slO 96 _ (by rfl) (ex_cbz32 8#5 (by decide) 0xf8#64) ?_
  rw [if_neg (by
    simp only [upd_same]; intro h
    have := congrArg BitVec.toNat h
    simp at this
    rw [Nat.mod_eq_of_lt (by omega)] at this
    omega), A4]
  -- 97: ldr x8, [x9, #0x30]; 98: cbz x8
  refine go hP hrun hC slO 97 _ (by rfl) (ex_ldr_gpr_v 8#5 9#5 (by decide) (by decide) 0x30#64
    (b := k.table env.pl) (by simp [upd]) hc48 hr48) ?_
  rw [A4]
  refine go hP hrun hC slO 98 _ (by rfl) (ex_cbz 8#5 (by decide) 0xf0#64) ?_
  rw [if_neg (by
    simp only [upd_same]
    exact A_ne_zero' hP _ (by cases k <;> decide) (by cases k <;> decide)), A4]
  -- 99–106: the arguments
  refine go hP hrun hC slO 99 _ (by rfl) (ex_mov 28#5 0#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC slO 100 _ (by rfl) (ex_add_gpr_sp 0#5 (by decide) 0x070#12) ?_
  rw [A4]
  refine go hP hrun hC slO 101 _ (by rfl) (ex_mov 1#5 21#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC slO 102 _ (by rfl) (ex_mov 2#5 20#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC slO 103 _ (by rfl) (ex_mov 23#5 4#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC slO 104 _ (by rfl) (ex_mov 26#5 7#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC slO 105 _ (by rfl) (ex_mov 22#5 5#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC slO 106 _ (by rfl) (ex_mov 25#5 6#5 (by decide) (by decide)) ?_
  rw [A4]
  -- 107: stp xzr, xzr, [sp, #0x70]
  obtain ⟨a0, a1, hm1⟩ := sat_cells2 hm
  obtain ⟨w1, w2, n1⟩ := stp_sat (x := 0#64) (y := 0#64) hm1
  refine goC hP hrun hC slO 107 _ (by rfl) (ex_stp_xzr_sp 0x70#64 hal w1 w2) (fun hC1 => ?_)
  rw [A4]
  generalize ((m.write64 (S + 0x70#64) 0#64).write64 (S + 0x70#64 + 8#64) 0#64) = M1 at n1 hC1 ⊢
  -- 108: strb wzr, [sp, #0x200]
  obtain ⟨cb, hcb, n2⟩ := sat_region_bytes (by omega) (Satisfies.of_eq n1 (by ac_rfl) :
    M1 ⊨ memRegion (S + 0x200#64) 1 ∗ (((S + 0x70#64) ↦₆₄ 0#64) ∗ ((S + 0x70#64 + 8#64) ↦₆₄ 0#64) ∗
      memRegion (S + 0x70#64 + 16#64) 384 ∗ bytesIn ro iv bs ∗
      (if n64.toNat ≤ 16 then SepProp.emp else libState repC env q) ∗
      memRegion (S - 4368#64) 4368 ∗ Lent env.pl ∗ G))
  obtain ⟨b0, rfl⟩ : ∃ b0, cb = [b0] := by
    match cb, hcb with
    | [b0], _ => exact ⟨b0, rfl⟩
  obtain ⟨w3, -, -, n3⟩ := byte_rw n2 0#8
  refine goC hP hrun hC1 slO 108 _ (by rfl) (ex_strb_xzr_sp 0x200#64 hal w3) (fun hC2 => ?_)
  rw [A4]
  generalize M1.write8 (S + 0x200#64) 0#8 = M2 at n3 hC2 ⊢
  -- 109: bl CopyFrom
  refine go_call hP hrun hC2 slO 109 8636 0x2368 copyFromSym (by decide +kernel)
    (by decide +kernel) (by unfold copyFromSym bsslAeadText; decide +kernel) ?_
  have q70 : ((0x070#12 : BitVec 12).zeroExtend 64 : BitVec 64) = 0x70#64 := rfl
  have e190 : S + 0x70#64 + 0x190#64 = S + 0x200#64 := by bv_omega
  refine reach_gen_regs fun RR hRR => ?_
  have f0 : RR 0#5 = S + 0x70#64 := by rw [hRR]; simp [upd, q70]
  have f1 : RR 1#5 = iv := by rw [hRR]; simp [upd, e21]
  have f2 : RR 2#5 = n64 := by rw [hRR]; simp [upd, e20]
  have f30 : RR 30#5 = A env.pl 8640 := by rw [hRR]; simp [upd]
  have fk : K19 RR (RCopy r) := by
    intro j a b
    have n30 : j ≠ 30#5 := by rintro rfl; simp at b
    have n9 : j ≠ 9#5 := by rintro rfl; simp at a
    have n8 : j ≠ 8#5 := by rintro rfl; simp at a
    have n0 : j ≠ 0#5 := by rintro rfl; simp at a
    have n1 : j ≠ 1#5 := by rintro rfl; simp at a
    have n2 : j ≠ 2#5 := by rintro rfl; simp at a
    rw [hRR]
    unfold RCopy
    simp only [upd_apply, if_neg n30, if_neg n9, if_neg n8, if_neg n0, if_neg n1, if_neg n2,
      BitVec.reduceEq, ↓reduceIte]
  have hx0 : (mkS s1 (A env.pl 0x2368) RR S ps M2 v).readReg64 .x0 = S + 0x70#64 := f0
  have hx1 : (mkS s1 (A env.pl 0x2368) RR S ps M2 v).readReg64 .x1 = iv := f1
  have hx2 : (mkS s1 (A env.pl 0x2368) RR S ps M2 v).readReg64 .x2 = n64 := f2
  refine call_codeOkAll_gen (ro, bs, q) copy_ok hE rfl G hrun hal hC2 ?_ ?_ ?_
  · simp only [copySpec, Spec.allowOomWhen, frame, stackFrame, mkS_sp, hx0, hx1, hx2, e190]
    rw [show S - BitVec.ofNat 64 4368 = S - 4368#64 from rfl]
    refine sat_pure_ll (And.intro hbs (And.intro hb8 hno)) ?_
    exact Satisfies.of_eq n3 (by ac_rfl)
  · intro sf hret hpost
    simp only [copySpec, Spec.allowOomWhen, frame, stackFrame, mkS_sp, hx0, hx1, hx2] at hpost
    rw [show S - BitVec.ofNat 64 4368 = S - 4368#64 from rfl] at hpost
    refine Reach.congr (mkS_of_ret hret (pc := A env.pl 8640) f30) ?_
    refine hk sf _ _ _ _ hret.running hret.code ?_ (fun j a b => (hret.kept j a b).trans (fk j a b))
      (VK.of_ret hret)
    unfold CopyPostX
    exact Satisfies.of_eq hpost (by ac_rfl)
  · intro sf hout hst
    rcases hout with ⟨⟨_, _, hr⟩, _⟩ | ⟨hs, ho⟩ | ⟨c, hs, ho⟩ | ⟨hs, ho⟩
    · exact absurd hr hst
    · exact (sat_pure_sep.mp (show sf.mem ⊨ ⌜False⌝ ∗ _ from ho)).1.elim
    · exact (sat_pure_sep.mp (show sf.mem ⊨ ⌜False⌝ ∗ _ from ho)).1.elim
    · have ho' : sf.mem ⊨ ⌜16 < n64.toNat⌝ ∗ G := by
        simp only [withData, copySpec, Spec.allowOomWhen, hx2] at ho; exact ho
      rw [sat_pure_sep] at ho'
      exact hoom ho'.1 sf hs ho'.2

/-! # Part G: `EVP_AEAD_CTX_openv`, indices 110–125: the tag length and `GetAndRemoveSuffix`

After a successful copy (`w0` bit 0 set): `w1 = ctx->tag_len` (at most 16, so the `b.cs` to the
`0x41` check never branches), the array (inline at `sp + 0x80` when the heap count is 0, else the
heap block) and its count, the call `GetAndRemoveSuffix(&tag, tl, array, count)` into the 24-byte
result at `sp + 0x18`, and the test of its `has_value` byte: too few input bytes go to index 165
(`CIPHER_R_BAD_DECRYPT`), else on to index 126. -/
/-- What the suffix call leaves when there are too few input bytes. -/
abbrev SufShort (S p hc arr : BitVec 64) (cb : BitVec 8) (es : List Seg) (G : SepProp) : SepProp :=
  ((S + 0x70#64) ↦₆₄ p) ∗ ((S + 0x70#64 + 8#64) ↦₆₄ hc) ∗ ((S + 0x200#64) ↦ₛ [cb]) ∗
    memRegion arr (24 * es.length) ∗ segIn es ∗ memRegion (S + 0x18#64) 24 ∗
    memRegion (S + 0x30#64) 64 ∗ memRegion (S - 4176#64) 4176 ∗ G

/-- What the suffix call leaves otherwise. -/
abbrev SufLong (S p hc arr : BitVec 64) (cb : BitVec 8) (es : List Seg) (tl : Nat) (G : SepProp) :
    SepProp :=
  ((S + 0x70#64) ↦₆₄ p) ∗ ((S + 0x70#64 + 8#64) ↦₆₄ hc) ∗ ((S + 0x200#64) ↦ₛ [cb]) ∗
    (arr ↦ₛ recs es (cutLens (lensOf es) ((segAll es).length - tl))) ∗ segIn es ∗
    ((S + 0x18#64) ↦₆₄ sufPtr es tl (S + 0x30#64)) ∗ ((S + 0x18#64 + 8#64) ↦₆₄ BitVec.ofNat 64 tl) ∗
    ((S + 0x18#64 + 16#64) ↦ₛ [1#8]) ∗ memRegion (S + 0x18#64 + 17#64) 7 ∗
    (if noCopy es tl then memRegion (S + 0x30#64) tl
     else ((S + 0x30#64) ↦ₛ (segAll es).drop ((segAll es).length - tl))) ∗
    memRegion (S + 0x30#64 + BitVec.ofNat 64 tl) (64 - tl) ∗ memRegion (S - 4176#64) 4176 ∗ G

/-- Indices 110–125 after a successful copy. -/
theorem ov_suf {env : LibEnv} (hE : EnvOk cpu env ex) {s1 : State} (hrun : s1.status = .Running)
    {m : Memory} (hC : (P env.pl ex).CodeLoaded m) {r : BitVec 5 → BitVec 64}
    {S ctx p hc arr : BitVec 64} {cb : BitVec 8} {c : List (BitVec 8)} {es : List Seg} {tl : Nat}
    {ps : PState} {v : BitVec 5 → BitVec 128} {G : SepProp} {Q : State → Prop}
    (hal : S &&& 0b1111#64 = 0#64) (hw0 : (r 0#5).getLsbD 0 = true) (h28 : r 28#5 = ctx)
    (hrc : Readable m ctx c) (hlen : c.length = 576)
    (htl : c[568]'(by omega) = BitVec.ofNat 8 tl) (htl1 : 1 ≤ tl) (htl16 : tl ≤ 16)
    (harr : (if hc = 0#64 then S + 0x70#64 + 16#64 else p) = arr)
    (hcnt : (if hc = 0#64 then cb.zeroExtend 64 else hc) = BitVec.ofNat 64 es.length)
    (hsg : (segAll es).length < 2 ^ 64) (h24 : 24 * es.length < 2 ^ 64)
    (hm : m ⊨ ((S + 0x70#64) ↦₆₄ p) ∗ ((S + 0x70#64 + 8#64) ↦₆₄ hc) ∗ ((S + 0x200#64) ↦ₛ [cb]) ∗
      (arr ↦ₛ recs es (lensOf es)) ∗ segIn es ∗ memRegion (S + 0x30#64) 64 ∗
      memRegion (S + 0x18#64) 24 ∗ memRegion (S - 4176#64) 4176 ∗ Lent env.pl ∗ G)
    (hshort : (segAll es).length < tl → ∀ (s2 : State) (r' : BitVec 5 → BitVec 64) (ps' : PState)
      (m' : Memory) (v' : BitVec 5 → BitVec 128), s2.status = .Running →
      (P env.pl ex).CodeLoaded m' → (m' ⊨ SufShort S p hc arr cb es (Lent env.pl ∗ G)) →
      K19 r' (upd r 27#5 (S + 0x70#64 + 16#64)) → VK v' v →
      Reach cpu (P env.pl ex) (St env.pl s2 8860 r' S ps' m' v') Q)
    (hlong : tl ≤ (segAll es).length → ∀ (s2 : State) (r' : BitVec 5 → BitVec 64) (ps' : PState)
      (m' : Memory) (v' : BitVec 5 → BitVec 128), s2.status = .Running →
      (P env.pl ex).CodeLoaded m' → (m' ⊨ SufLong S p hc arr cb es tl (Lent env.pl ∗ G)) →
      K19 r' (upd r 27#5 (S + 0x70#64 + 16#64)) → VK v' v →
      Reach cpu (P env.pl ex) (St env.pl s2 8704 r' S ps' m' v') Q) :
    Reach cpu (P env.pl ex) (St env.pl s1 8640 r S ps m v) Q := by
  have hP := placeable hE
  -- 110: tbz w0, #0
  refine go hP hrun hC slO 110 _ (by rfl) (ex_tbz0 0#5 (by decide) _) ?_
  rw [if_neg (by simp [hw0]), A4]
  -- 111: ldrb w1, [x28, #0x238]
  have hb568 := (hrc 568 (by omega)).1
  have hcr := canRead_slice hrc 568 1 (by omega)
  refine go hP hrun hC slO 111 _ (by rfl) (ex_ldrb_v 1#5 28#5 (by decide) (by decide) 0x238#64
    (b := ctx) (x := BitVec.ofNat 64 tl) h28 hcr
    (by rw [hb568, htl, zext_ofNat8' _ (by omega)])) ?_
  rw [A4]
  -- 112: cmp x1, #0x41; 113: b.cs
  refine go hP hrun hC slO 112 _ (by rfl) (ex_cmp_imm 1#5 (by decide) 0x041#12) ?_
  rw [A4]
  refine go hP hrun hC slO 113 _ (by rfl) (ex_bcond .CS _) ?_
  rw [if_neg (by
    rw [cs_sub]
    simp only [upd_same, decide_eq_true_eq, not_le]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    show tl < 0x41
    omega), A4]
  -- 114: ldp x10, x8, [sp, #0x70]
  have c70 := sat64_read hm
  have c78 := sat64_read (Satisfies.of_eq hm (by ac_rfl) : m ⊨ ((S + 0x70#64 + 8#64) ↦₆₄ hc) ∗
    (((S + 0x70#64) ↦₆₄ p) ∗ ((S + 0x200#64) ↦ₛ [cb]) ∗
      (arr ↦ₛ recs es (lensOf es)) ∗ segIn es ∗ memRegion (S + 0x30#64) 64 ∗
      memRegion (S + 0x18#64) 24 ∗ memRegion (S - 4176#64) 4176 ∗ Lent env.pl ∗ G))
  obtain ⟨-, x200, c200, -⟩ := byte_rw (Satisfies.of_eq hm (by ac_rfl) : m ⊨ ((S + 0x200#64) ↦ₛ [cb]) ∗
    (((S + 0x70#64) ↦₆₄ p) ∗ ((S + 0x70#64 + 8#64) ↦₆₄ hc) ∗
      (arr ↦ₛ recs es (lensOf es)) ∗ segIn es ∗ memRegion (S + 0x30#64) 64 ∗
      memRegion (S + 0x18#64) 24 ∗ memRegion (S - 4176#64) 4176 ∗ Lent env.pl ∗ G)) 0#8
  refine go hP hrun hC slO 114 _ (by rfl) (ex_ldp64_sp 10#5 8#5 (by decide) (by decide) 0x70#64 hal
    c70.2.1 c78.2.1) ?_
  rw [A4, c70.1, c78.1]
  -- 115: add x9, sp, #0x70; 116: ldrb w11, [sp, #0x200]; 117: add x27, x9, #0x10
  refine go hP hrun hC slO 115 _ (by rfl) (ex_add_gpr_sp 9#5 (by decide) 0x070#12) ?_
  rw [A4]
  refine go hP hrun hC slO 116 _ (by rfl) (ex_ldrb_sp 11#5 (by decide) 0x200#64 hal c200) ?_
  rw [A4, x200]
  refine go hP hrun hC slO 117 _ (by rfl) (ex_add_imm 27#5 9#5 (by decide) (by decide) 0x010#12) ?_
  rw [A4]
  -- 118: add x0, sp, #0x30; 119: cmp x8, #0; 120–121: csel; 122: add x8, sp, #0x18
  refine go hP hrun hC slO 118 _ (by rfl) (ex_add_gpr_sp 0#5 (by decide) 0x030#12) ?_
  rw [A4]
  refine go hP hrun hC slO 119 _ (by rfl) (ex_cmp_imm 8#5 (by decide) 0#12) ?_
  rw [A4]
  refine go hP hrun hC slO 120 _ (by rfl) (ex_csel .EQ 2#5 27#5 10#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC slO 121 _ (by rfl) (ex_csel .EQ 3#5 11#5 8#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC slO 122 _ (by rfl) (ex_add_gpr_sp 8#5 (by decide) 0x018#12) ?_
  rw [A4]
  -- 123: bl GetAndRemoveSuffix
  refine go_call hP hrun hC slO 123 8692 0x240c sufSym (by decide +kernel)
    (by decide +kernel) (by unfold sufSym bsslAeadText; decide +kernel) ?_
  have q0 : ((0#12 : BitVec 12).zeroExtend 64 : BitVec 64) = 0#64 := rfl
  have q70 : ((0x070#12 : BitVec 12).zeroExtend 64 : BitVec 64) = 0x70#64 := rfl
  have q10 : ((0x010#12 : BitVec 12).zeroExtend 64 : BitVec 64) = 16#64 := rfl
  have q30 : ((0x030#12 : BitVec 12).zeroExtend 64 : BitVec 64) = 0x30#64 := rfl
  have q18 : ((0x018#12 : BitVec 12).zeroExtend 64 : BitVec 64) = 0x18#64 := rfl
  refine reach_gen_regs fun RR hRR => ?_
  have f0 : RR 0#5 = S + 0x30#64 := by rw [hRR]; simp [upd, q30]
  have f1 : RR 1#5 = BitVec.ofNat 64 tl := by rw [hRR]; simp [upd]
  have f2 : RR 2#5 = arr := by
    rw [hRR, ← harr]
    by_cases hc0 : hc = 0#64
    · simp [upd, q0, q70, q10, eq0, hc0]
    · simp [upd, q0, eq0, hc0]
  have f3 : RR 3#5 = BitVec.ofNat 64 es.length := by
    rw [hRR, ← hcnt]
    by_cases hc0 : hc = 0#64
    · simp [upd, q0, eq0, hc0]
    · simp [upd, q0, eq0, hc0]
  have f8 : RR 8#5 = S + 0x18#64 := by rw [hRR]; simp [upd, q18]
  have f30 : RR 30#5 = A env.pl 8696 := by rw [hRR]; simp only [upd_same]
  have fk : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → RR j = upd r 27#5 (S + 0x70#64 + 16#64) j := by
    intro j a b
    have n30 : j ≠ 30#5 := by rintro rfl; simp at b
    have n8 : j ≠ 8#5 := by rintro rfl; simp at a
    have n0 : j ≠ 0#5 := by rintro rfl; simp at a
    have n1 : j ≠ 1#5 := by rintro rfl; simp at a
    have n2 : j ≠ 2#5 := by rintro rfl; simp at a
    have n3 : j ≠ 3#5 := by rintro rfl; simp at a
    have n9 : j ≠ 9#5 := by rintro rfl; simp at a
    have n10 : j ≠ 10#5 := by rintro rfl; simp at a
    have n11 : j ≠ 11#5 := by rintro rfl; simp at a
    rw [hRR]
    by_cases h27 : j = 27#5
    · subst h27; simp [upd, q70, q10]
    simp only [upd_apply, if_neg n30, if_neg n8, if_neg n0, if_neg n1, if_neg n2, if_neg n3, if_neg n9,
      if_neg n10, if_neg n11, if_neg h27]
  have hx0 : ∀ (pc : BitVec 64) (ps' : PState) (mm : Memory),
      (mkS s1 pc RR S ps' mm v).readReg64 .x0 = S + 0x30#64 := fun _ _ _ => f0
  have hx1 : ∀ (pc : BitVec 64) (ps' : PState) (mm : Memory),
      (mkS s1 pc RR S ps' mm v).readReg64 .x1 = BitVec.ofNat 64 tl := fun _ _ _ => f1
  have hx2 : ∀ (pc : BitVec 64) (ps' : PState) (mm : Memory),
      (mkS s1 pc RR S ps' mm v).readReg64 .x2 = arr := fun _ _ _ => f2
  have hx3 : ∀ (pc : BitVec 64) (ps' : PState) (mm : Memory),
      (mkS s1 pc RR S ps' mm v).readReg64 .x3 = BitVec.ofNat 64 es.length := fun _ _ _ => f3
  have hx8 : ∀ (pc : BitVec 64) (ps' : PState) (mm : Memory),
      (mkS s1 pc RR S ps' mm v).readReg64 .x8 = S + 0x18#64 := fun _ _ _ => f8
  -- the tag buffer cut at `tl`
  have hm1 := sat_split (a := S + 0x30#64) tl (64 - tl) (by omega)
    (Satisfies.of_eq hm (by rw [show tl + (64 - tl) = 64 by omega]; ac_rfl) :
      m ⊨ memRegion (S + 0x30#64) (tl + (64 - tl)) ∗ (((S + 0x70#64) ↦₆₄ p) ∗
        ((S + 0x70#64 + 8#64) ↦₆₄ hc) ∗ ((S + 0x200#64) ↦ₛ [cb]) ∗
        (arr ↦ₛ recs es (lensOf es)) ∗ segIn es ∗
        memRegion (S + 0x18#64) 24 ∗ memRegion (S - 4176#64) 4176 ∗ Lent env.pl ∗ G))
  have htl' : (BitVec.ofNat 64 tl).toNat = tl := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hn' : (BitVec.ofNat 64 es.length).toNat = es.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine call_codeOkAll_gen (es, tl) suf_ok hE rfl
    (((S + 0x70#64) ↦₆₄ p) ∗ ((S + 0x70#64 + 8#64) ↦₆₄ hc) ∗ ((S + 0x200#64) ↦ₛ [cb]) ∗
      memRegion (S + 0x30#64 + BitVec.ofNat 64 tl) (64 - tl) ∗ G) hrun hal hC ?_ ?_ ?_
  · simp only [sufSpec, frame, stackFrame, mkS_sp, hx0, hx1, hx2, hx3, hx8]
    rw [show S - BitVec.ofNat 64 4176 = S - 4176#64 from rfl]
    refine sat_pure_ll (And.intro (show 0 < tl by omega) (And.intro (show tl ≤ 64 by omega)
      (And.intro htl' (And.intro hn' (And.intro hsg h24))))) ?_
    exact Satisfies.of_eq hm1 (by ac_rfl)
  · intro sf hret hpost
    simp only [sufSpec, frame, stackFrame, mkS_sp, hx0, hx1, hx2, hx3, hx8] at hpost
    rw [show S - BitVec.ofNat 64 4176 = S - 4176#64 from rfl] at hpost
    refine Reach.congr (mkS_of_ret hret (pc := A env.pl 8696) f30) ?_
    have kk : K19 sf.regs.regs (upd r 27#5 (S + 0x70#64 + 16#64)) :=
      fun j a b => (hret.kept j a b).trans (fk j a b)
    have e28 : S + 0x18#64 + 16#64 = S + 0x28#64 := by bv_omega
    by_cases hs : (segAll es).length < tl
    · rw [if_pos hs] at hpost
      obtain ⟨-, x28, c28, -⟩ := byte_rw (Satisfies.of_eq hpost (by ac_rfl) : sf.mem ⊨
        ((S + 0x18#64 + 16#64) ↦ₛ [0#8]) ∗ (segIn es ∗ memRegion (S - 4176#64) 4176 ∗
          memRegion arr (24 * es.length) ∗ memRegion (S + 0x30#64) tl ∗ memRegion (S + 0x18#64) 16 ∗
          memRegion (S + 0x18#64 + 17#64) 7 ∗ Lent env.pl ∗
          (((S + 0x70#64) ↦₆₄ p) ∗ ((S + 0x70#64 + 8#64) ↦₆₄ hc) ∗ ((S + 0x200#64) ↦ₛ [cb]) ∗
            memRegion (S + 0x30#64 + BitVec.ofNat 64 tl) (64 - tl) ∗ G))) 0#8
      rw [e28] at x28 c28
      refine go hP hret.running hret.code slO 124 _ (by rfl) (ex_ldrb_sp 8#5 (by decide) 0x028#64 hal c28) ?_
      rw [A4, x28]
      refine go hP hret.running hret.code slO 125 _ (by rfl) (ex_tbz0 8#5 (by decide) _) ?_
      rw [if_pos (by simp [upd]), Abr env.pl 8700 8860 _ (by decide)]
      -- the result and the tag buffer joined back
      have g1 := sat_bytes_region 1 rfl (Satisfies.of_eq hpost (by ac_rfl) : sf.mem ⊨
        ((S + 0x18#64 + 16#64) ↦ₛ [0#8]) ∗ (segIn es ∗ memRegion (S - 4176#64) 4176 ∗
          memRegion arr (24 * es.length) ∗ memRegion (S + 0x30#64) tl ∗ memRegion (S + 0x18#64) 16 ∗
          memRegion (S + 0x18#64 + 17#64) 7 ∗ Lent env.pl ∗
          (((S + 0x70#64) ↦₆₄ p) ∗ ((S + 0x70#64 + 8#64) ↦₆₄ hc) ∗ ((S + 0x200#64) ↦ₛ [cb]) ∗
            memRegion (S + 0x30#64 + BitVec.ofNat 64 tl) (64 - tl) ∗ G)))
      have g2 := sat_merge (a := S + 0x18#64) (b := S + 0x18#64 + 16#64) (n := 16) (k := 1) rfl
        (by omega) (by omega) (Satisfies.of_eq g1 (by ac_rfl) : sf.mem ⊨ memRegion (S + 0x18#64) 16 ∗
          memRegion (S + 0x18#64 + 16#64) 1 ∗ (segIn es ∗ memRegion (S - 4176#64) 4176 ∗
          memRegion arr (24 * es.length) ∗ memRegion (S + 0x30#64) tl ∗
          memRegion (S + 0x18#64 + 17#64) 7 ∗ Lent env.pl ∗
          (((S + 0x70#64) ↦₆₄ p) ∗ ((S + 0x70#64 + 8#64) ↦₆₄ hc) ∗ ((S + 0x200#64) ↦ₛ [cb]) ∗
            memRegion (S + 0x30#64 + BitVec.ofNat 64 tl) (64 - tl) ∗ G)))
      have g3 := sat_merge (a := S + 0x18#64) (b := S + 0x18#64 + 17#64) (n := 16 + 1) (k := 7)
        (by bv_omega) (by omega) (by omega) (Satisfies.of_eq g2 (by ac_rfl) : sf.mem ⊨
          memRegion (S + 0x18#64) (16 + 1) ∗ memRegion (S + 0x18#64 + 17#64) 7 ∗
          (segIn es ∗ memRegion (S - 4176#64) 4176 ∗
          memRegion arr (24 * es.length) ∗ memRegion (S + 0x30#64) tl ∗ Lent env.pl ∗
          (((S + 0x70#64) ↦₆₄ p) ∗ ((S + 0x70#64 + 8#64) ↦₆₄ hc) ∗ ((S + 0x200#64) ↦ₛ [cb]) ∗
            memRegion (S + 0x30#64 + BitVec.ofNat 64 tl) (64 - tl) ∗ G)))
      have g4 := sat_merge (a := S + 0x30#64) (b := S + 0x30#64 + BitVec.ofNat 64 tl) (n := tl)
        (k := 64 - tl) rfl (by omega) (by omega) (Satisfies.of_eq g3 (by ac_rfl) : sf.mem ⊨
          memRegion (S + 0x30#64) tl ∗ memRegion (S + 0x30#64 + BitVec.ofNat 64 tl) (64 - tl) ∗
          (memRegion (S + 0x18#64) (16 + 1 + 7) ∗ segIn es ∗ memRegion (S - 4176#64) 4176 ∗
          memRegion arr (24 * es.length) ∗ Lent env.pl ∗
          (((S + 0x70#64) ↦₆₄ p) ∗ ((S + 0x70#64 + 8#64) ↦₆₄ hc) ∗ ((S + 0x200#64) ↦ₛ [cb]) ∗ G)))
      rw [show tl + (64 - tl) = 64 by omega, show 16 + 1 + 7 = 24 from rfl] at g4
      refine hshort hs sf _ _ _ _ hret.running hret.code ?_ (fun j a b => ?_) (VK.of_ret hret)
      · exact Satisfies.of_eq g4 (by unfold SufShort; ac_rfl)
      · have n8 : j ≠ 8#5 := by rintro rfl; simp at a
        rw [upd_ne _ _ n8]; exact kk j a b
    · rw [if_neg hs] at hpost
      obtain ⟨-, x28, c28, -⟩ := byte_rw (Satisfies.of_eq hpost (by ac_rfl) : sf.mem ⊨
        ((S + 0x18#64 + 16#64) ↦ₛ [1#8]) ∗ (segIn es ∗ memRegion (S - 4176#64) 4176 ∗
          (arr ↦ₛ recs es (cutLens (lensOf es) ((segAll es).length - tl))) ∗
          ((S + 0x18#64) ↦₆₄ sufPtr es tl (S + 0x30#64)) ∗
          ((S + 0x18#64 + 8#64) ↦₆₄ BitVec.ofNat 64 tl) ∗ memRegion (S + 0x18#64 + 17#64) 7 ∗
          (if noCopy es tl = true then memRegion (S + 0x30#64) tl
           else ((S + 0x30#64) ↦ₛ (segAll es).drop ((segAll es).length - tl))) ∗ Lent env.pl ∗
          (((S + 0x70#64) ↦₆₄ p) ∗ ((S + 0x70#64 + 8#64) ↦₆₄ hc) ∗ ((S + 0x200#64) ↦ₛ [cb]) ∗
            memRegion (S + 0x30#64 + BitVec.ofNat 64 tl) (64 - tl) ∗ G))) 0#8
      rw [e28] at x28 c28
      refine go hP hret.running hret.code slO 124 _ (by rfl) (ex_ldrb_sp 8#5 (by decide) 0x028#64 hal c28) ?_
      rw [A4, x28]
      refine go hP hret.running hret.code slO 125 _ (by rfl) (ex_tbz0 8#5 (by decide) _) ?_
      rw [if_neg (by simp [upd]), A4]
      refine hlong (by omega) sf _ _ _ _ hret.running hret.code ?_ (fun j a b => ?_) (VK.of_ret hret)
      · exact Satisfies.of_eq hpost (by unfold SufLong; ac_rfl)
      · have n8 : j ≠ 8#5 := by rintro rfl; simp at a
        rw [upd_ne _ _ n8]; exact kk j a b
  · intro sf hout hst
    rcases hout with ⟨⟨_, _, hr⟩, _⟩ | ⟨hs, ho⟩ | ⟨c', hs, ho⟩ | ⟨hs, ho⟩
    · exact absurd hr hst
    · exact (sat_pure_sep.mp (show sf.mem ⊨ ⌜False⌝ ∗ _ from ho)).1.elim
    · exact (sat_pure_sep.mp (show sf.mem ⊨ ⌜False⌝ ∗ _ from ho)).1.elim
    · exact (sat_pure_sep.mp (show sf.mem ⊨ ⌜False⌝ ∗ _ from ho)).1.elim

/-! # Part G: `EVP_AEAD_CTX_openv`, indices 126–138: the method call

The arguments of `ctx->aead->open_gather`'s `openv_detached` method: the context, the cut array
(inline or on the heap) and its count, the nonce, the tag found by `GetAndRemoveSuffix` and its
length, and the AAD array with its count stored at `sp`. With no argument inside written memory
(`NoIn`), the method's precondition (Part E's `MPre`, with no extra regions) is what the caller
owns; `ov_disp` takes the library state with its `within` (`Lb := W (libState ..)`). -/
/-- What the method needs, with the library state `Lb`. -/
abbrev MPreN (x : CtxG) (g : VecG) (ctx iv av tag np : BitVec 64) (Lb : SepProp) : SepProp :=
  W (bytesIn x.ro ctx x.c) ∗ W (arraysPre g.roI g.roA iv av g.vs g.as) ∗ W (iovecsPre g.vs) ∗
  W (aadPost g.as) ∗ W (bytesIn g.roT tag g.tagBuf) ∗ W (argPost g.nonceAt np g.nonce) ∗ Lb

/-- The locals the dispatch reads. -/
abbrev LocD (S p hc tag t6 : BitVec 64) (cb : BitVec 8) : SepProp :=
  ((S + 0x70#64) ↦₆₄ p) ∗ ((S + 0x70#64 + 8#64) ↦₆₄ hc) ∗ ((S + 0x200#64) ↦ₛ [cb]) ∗
    ((S + 0x18#64) ↦₆₄ tag) ∗ ((S + 0x18#64 + 8#64) ↦₆₄ t6)

theorem extra_nil_own (g : VecG) : Extra.own g (false, []) = emp := rfl

theorem mpre_of {env : LibEnv} {x : CtxG} {g : VecG} {s0 : State} {ctx iv av tag np : BitVec 64}
    (hn : NoIn g) :
    MPreN x g ctx iv av tag np (W (libState repC env g.q)) ⊢ MPre env x g (false, []) s0 ctx iv av tag np := by
  have e1 : aadPre s0 (rsOf g tag (false, [])) g.as = aadPost g.as := aadPre_noIn s0 _ g.as hn.2
  have e2 : argPre g.nonceAt s0 (rsOf g tag (false, [])) np g.nonce = argPost g.nonceAt np g.nonce :=
    argPre_noIn hn.1 s0 _ np g.nonce
  simp only [MPre, MPreN, e1, e2, extra_nil_own]
  refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
  refine Entails.trans (sepConj_mono (Entails.refl _) (wbnd B.Bnd_emp)) ?_
  exact Entails.of_eq (by ac_rfl)

/-- Indices 126–138 and the method call (`Lb` the library state as the method needs it). -/
theorem ov_disp {env : LibEnv} (hE : EnvOk cpu env ex) (k : Kind) (x : CtxG) (g : VecG)
    {s1 : State} (hrun : s1.status = .Running) {m : Memory} (hC : (P env.pl ex).CodeLoaded m)
    {r : BitVec 5 → BitVec 64} {S : BitVec 64} {ps : PState} {v : BitVec 5 → BitVec 128}
    {ctx arr av tag np p hc t6 : BitVec 64} {cb : BitVec 8} {G : SepProp} {Q : State → Prop}
    (hal : S &&& 0b1111#64 = 0#64) (hrng : (S - 5424#64).toNat + 5440 ≤ 2 ^ 48)
    (hbl : B.Bnd (Lent env.pl)) (hn : NoIn g)
    (hctx : CtxOk env.pl k x.key x.tl x.c) (hnoal : ∀ v ∈ g.vs, v.NoAlias)
    (hsh : g.InsideShape) (hsz : g.Sized)
    (e28 : r 28#5 = ctx) (e23 : r 23#5 = np) (e22 : (r 22#5).toNat = g.nonce.length)
    (e25 : r 25#5 = av) (e26 : r 26#5 = BitVec.ofNat 64 g.as.length)
    (e27 : r 27#5 = S + 0x70#64 + 16#64)
    (harr : (if hc = 0#64 then S + 0x70#64 + 16#64 else p) = arr)
    (hcnt : (if hc = 0#64 then cb.zeroExtend 64 else hc).toNat = g.vs.length)
    (ht6 : t6.toNat = g.tagBuf.length)
    (hm : m ⊨ MPreN x g ctx arr av tag np (W (libState repC env g.q)) ∗ LocD S p hc tag t6 cb ∗
      memRegion S 16 ∗ memRegion (S - 5424#64) 5424 ∗ Lent env.pl ∗ G)
    (hk : ∀ RR : BitVec 5 → BitVec 64, K19 RR r → RR 30#5 = A env.pl 8756 →
      ∀ sf : State, Ret (P env.pl ex) RR S v sf →
      (sf.mem ⊨ MPost env k x g (false, []) ctx arr av tag np sf ∗
        wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗ memRegion (S - 5424#64) 5424 ∗ Lent env.pl ∗
        (LocD S p hc tag t6 cb ∗ G)) →
      Reach cpu (P env.pl ex) sf Q)
    (hoom : g.q = none → MFails k x.key x.tl g →
      ∀ sf : State, sf.status = .OutOfMemory → (sf.mem ⊨ LocD S p hc tag t6 cb ∗ G) → Q sf) :
    Reach cpu (P env.pl ex) (St env.pl s1 8704 r S ps m v) Q := by
  have hP := placeable hE
  have hctx' := hctx
  obtain ⟨hlen0, htab, -⟩ := hctx'
  have hlen : x.c.length = 576 := hlen0
  have hrc : Readable m ctx x.c := readable_of_bytesIn (B.unwithin (Satisfies.of_eq hm
    (by simp only [MPreN]; ac_rfl) : m ⊨ W (bytesIn x.ro ctx x.c) ∗
      ((W (arraysPre g.roI g.roA arr av g.vs g.as) ∗ W (iovecsPre g.vs) ∗
      W (aadPost g.as) ∗ W (bytesIn g.roT tag g.tagBuf) ∗ W (argPost g.nonceAt np g.nonce) ∗
      W (libState repC env g.q)) ∗ LocD S p hc tag t6 cb ∗ memRegion S 16 ∗
      memRegion (S - 5424#64) 5424 ∗ Lent env.pl ∗ G)))
  have hr0 := read64_leN hrc 0 (by omega) (k.table env.pl) (by rw [List.drop_zero]; exact htab)
  have hc0 := canRead_at hrc 0 8 (by omega)
  have hrt := table_readable' k (Satisfies.of_eq hm (by ac_rfl) : m ⊨ Lent env.pl ∗
    (MPreN x g ctx arr av tag np (W (libState repC env g.q)) ∗ LocD S p hc tag t6 cb ∗
      memRegion S 16 ∗ memRegion (S - 5424#64) 5424 ∗ G))
  obtain ⟨tl72, tslot⟩ := tbytes_slot k env.pl
  have hr1 := read64_leN hrt 48 (by omega) (A env.pl (methOff k)) tslot
  have hc1 := canRead_at hrt 48 8 (by omega)
  -- the locals
  have hL : m ⊨ ((S + 0x70#64) ↦₆₄ p) ∗ ((S + 0x70#64 + 8#64) ↦₆₄ hc) ∗ ((S + 0x200#64) ↦ₛ [cb]) ∗
      ((S + 0x18#64) ↦₆₄ tag) ∗ ((S + 0x18#64 + 8#64) ↦₆₄ t6) ∗
      (MPreN x g ctx arr av tag np (W (libState repC env g.q)) ∗ memRegion S 16 ∗
        memRegion (S - 5424#64) 5424 ∗ Lent env.pl ∗ G) :=
    Satisfies.of_eq hm (by simp only [LocD]; ac_rfl)
  have c70 := sat64_read hL
  have c78 := sat64_read (sat_right hL)
  obtain ⟨-, x200, c200, -⟩ := byte_rw (sat_right (sat_right hL)) 0#8
  have c18 := sat64_read (sat_right (sat_right (sat_right hL)))
  have c20 := sat64_read (sat_right (sat_right (sat_right (sat_right hL))))
  -- 126: ldp x10, x9, [sp, #0x70]
  refine go hP hrun hC slO 126 _ (by rfl) (ex_ldp64_sp 10#5 9#5 (by decide) (by decide) 0x70#64 hal
    c70.2.1 c78.2.1) ?_
  rw [A4, c70.1, c78.1]
  -- 127: mov x0, x28; 128: ldr x8, [x28]
  refine go hP hrun hC slO 127 _ (by rfl) (ex_mov 0#5 28#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC slO 128 _ (by rfl) (ex_ldr_gpr_v 8#5 28#5 (by decide) (by decide) 0#64
    (b := ctx) (by simp [upd, e28]) hc0 hr0) ?_
  rw [A4]
  -- 129: ldrb w11, [sp, #0x200]; 130: mov x3, x23
  refine go hP hrun hC slO 129 _ (by rfl) (ex_ldrb_sp 11#5 (by decide) 0x200#64 hal c200) ?_
  rw [A4, x200]
  refine go hP hrun hC slO 130 _ (by rfl) (ex_mov 3#5 23#5 (by decide) (by decide)) ?_
  rw [A4]
  -- 131: ldp x5, x6, [sp, #0x18]; 132: mov x4, x22
  refine go hP hrun hC slO 131 _ (by rfl) (ex_ldp64_sp 5#5 6#5 (by decide) (by decide) 0x18#64 hal
    c18.2.1 c20.2.1) ?_
  rw [A4, c18.1, c20.1]
  refine go hP hrun hC slO 132 _ (by rfl) (ex_mov 4#5 22#5 (by decide) (by decide)) ?_
  rw [A4]
  -- 133: ldr x8, [x8, #0x30]; 134: cmp x9, #0
  refine go hP hrun hC slO 133 _ (by rfl) (ex_ldr_gpr_v 8#5 8#5 (by decide) (by decide) 0x30#64
    (b := k.table env.pl) (by simp [upd]) hc1 hr1) ?_
  rw [A4]
  refine go hP hrun hC slO 134 _ (by rfl) (ex_cmp_imm 9#5 (by decide) 0#12) ?_
  rw [A4]
  -- 135: stp x25, x26, [sp]
  obtain ⟨d0, d1, hm2⟩ := sat_cells2 (Satisfies.of_eq hm (by ac_rfl) : m ⊨ memRegion S 16 ∗
    (MPreN x g ctx arr av tag np (W (libState repC env g.q)) ∗ memRegion (S - 5424#64) 5424 ∗
      Lent env.pl ∗ (LocD S p hc tag t6 cb ∗ G)))
  obtain ⟨w1, w2, hm3⟩ := stp_sat (x := av) (y := BitVec.ofNat 64 g.as.length) hm2
  refine goC hP hrun hC slO 135 _ (by rfl) (ex_stp_sp_v 25#5 26#5 (by decide) (by decide) 0#64 hal
    (x := av) (y := BitVec.ofNat 64 g.as.length) (by simp [upd, e25]) (by simp [upd, e26])
    (by rw [BitVec.add_zero]; exact w1) (by rw [BitVec.add_zero]; exact w2)) (fun hC2 => ?_)
  rw [A4, BitVec.add_zero]
  rw [BitVec.add_zero] at hC2
  generalize (m.write64 S av).write64 (S + 8#64) (BitVec.ofNat 64 g.as.length) = M at hm3 hC2 ⊢
  -- 136–137: csel
  refine go hP hrun hC2 slO 136 _ (by rfl) (ex_csel .EQ 1#5 27#5 10#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC2 slO 137 _ (by rfl) (ex_csel .EQ 2#5 11#5 9#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  -- 138: blr x8
  refine go hP hrun hC2 slO 138 _ (by rfl) (ex_blr _ _ _ _ _ _ _ _ 8#5 (by decide)) ?_
  refine reach_gen_pc_regs (fun pc RR hpc hRR => ?_)
  have q0 : ((0#12 : BitVec 12).zeroExtend 64 : BitVec 64) = 0#64 := rfl
  have hpc' : pc = A env.pl (methOff k) := by subst hpc; simp [upd]
  subst hpc'
  have hkeep : K19 RR r := by
    intro j h1 h2
    subst hRR
    have n30 : j ≠ 30#5 := by rintro rfl; simp at h2
    have n0 : j ≠ 0#5 := by rintro rfl; simp at h1
    have n1 : j ≠ 1#5 := by rintro rfl; simp at h1
    have n2 : j ≠ 2#5 := by rintro rfl; simp at h1
    have n3 : j ≠ 3#5 := by rintro rfl; simp at h1
    have n4 : j ≠ 4#5 := by rintro rfl; simp at h1
    have n5 : j ≠ 5#5 := by rintro rfl; simp at h1
    have n6 : j ≠ 6#5 := by rintro rfl; simp at h1
    have n8 : j ≠ 8#5 := by rintro rfl; simp at h1
    have n9 : j ≠ 9#5 := by rintro rfl; simp at h1
    have n10 : j ≠ 10#5 := by rintro rfl; simp at h1
    have n11 : j ≠ 11#5 := by rintro rfl; simp at h1
    simp only [upd_apply, if_neg n30, if_neg n0, if_neg n1, if_neg n2, if_neg n3, if_neg n4, if_neg n5,
      if_neg n6, if_neg n8, if_neg n9, if_neg n10, if_neg n11]
  have h30 : RR 30#5 = A env.pl 8756 := by
    subst hRR; simp only [upd_same]; rw [A4]
  have f0 : RR 0#5 = ctx := by subst hRR; simp [upd, e28]
  have f1 : RR 1#5 = arr := by
    subst hRR; rw [← harr]
    by_cases hc0 : hc = 0#64
    · simp [upd, q0, eq0, hc0, e27]
    · simp [upd, q0, eq0, hc0]
  have f2 : (RR 2#5).toNat = g.vs.length := by
    subst hRR; rw [← hcnt]
    by_cases hc0 : hc = 0#64
    · simp [upd, q0, eq0, hc0]
    · simp [upd, q0, eq0, hc0]
  have f3 : RR 3#5 = np := by subst hRR; simp [upd, e23]
  have f4 : (RR 4#5).toNat = g.nonce.length := by subst hRR; simp [upd, e22]
  have f5 : RR 5#5 = tag := by subst hRR; simp [upd]
  have f6 : (RR 6#5).toNat = g.tagBuf.length := by subst hRR; simp [upd, ht6]
  have hmM : M ⊨ MPre env x g (false, []) (mkS s1 0#64 RR S ps M v) ctx arr av tag np ∗
      wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗ memRegion (S - 5424#64) 5424 ∗ Lent env.pl ∗
      (LocD S p hc tag t6 cb ∗ G) := by
    have := sat_sep_mono (Satisfies.of_eq hm3 (by ac_rfl) : M ⊨ ((S ↦₆₄ av) ∗
      ((S + 8#64) ↦₆₄ BitVec.ofNat 64 g.as.length)) ∗ (MPreN x g ctx arr av tag np
        (W (libState repC env g.q)) ∗ memRegion (S - 5424#64) 5424 ∗ Lent env.pl ∗
        (LocD S p hc tag t6 cb ∗ G))) (words2' S _ _)
    have h2 := sat_sep_mono (Satisfies.of_eq this (by ac_rfl) : M ⊨ MPreN x g ctx arr av tag np
        (W (libState repC env g.q)) ∗ (wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗
        memRegion (S - 5424#64) 5424 ∗ Lent env.pl ∗ (LocD S p hc tag t6 cb ∗ G)))
      (mpre_of (s0 := mkS s1 0#64 RR S ps M v) hn)
    exact h2
  have h1 : M ⊨ W (iovecsPre g.vs) ∗ (W (bytesIn g.roT tag g.tagBuf) ∗
      (W (bytesIn x.ro ctx x.c) ∗ W (arraysPre g.roI g.roA arr av g.vs g.as) ∗ W (aadPost g.as) ∗
      W (argPost g.nonceAt np g.nonce) ∗ W (libState repC env g.q) ∗
      wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗ memRegion (S - 5424#64) 5424 ∗ Lent env.pl ∗
      (LocD S p hc tag t6 cb ∗ G))) := by
    have := sat_sep_mono (Satisfies.of_eq hm3 (by ac_rfl) : M ⊨ ((S ↦₆₄ av) ∗
      ((S + 8#64) ↦₆₄ BitVec.ofNat 64 g.as.length)) ∗ (MPreN x g ctx arr av tag np
        (W (libState repC env g.q)) ∗ memRegion (S - 5424#64) 5424 ∗ Lent env.pl ∗
        (LocD S p hc tag t6 cb ∗ G))) (words2' S _ _)
    exact Satisfies.of_eq this (by simp only [MPreN]; ac_rfl)
  have h3 := B.unwithin (sat_swap (B.unwithin h1))
  have hd0 : Extra.Ok g tag (false, []) ∧ ∃ F0 : SepProp, (mkS s1 0#64 RR S ps M v).mem ⊨ DX g (false, []) tag ∗ F0 :=
    ⟨fun h => absurd h (by decide), _, (Satisfies.of_eq h3 (by unfold DX; rw [extra_nil_own, sepConj_emp]; ac_rfl) :
      M ⊨ DX g (false, []) tag ∗ (W (bytesIn x.ro ctx x.c) ∗ W (arraysPre g.roI g.roA arr av g.vs g.as) ∗
      W (aadPost g.as) ∗ W (argPost g.nonceAt np g.nonce) ∗ W (libState repC env g.q) ∗
      wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗ memRegion (S - 5424#64) 5424 ∗ Lent env.pl ∗
      (LocD S p hc tag t6 cb ∗ G)))⟩
  cases k
  · exact meth_c hE x g (false, []) (mkS s1 0#64 RR S ps M v) hrun hC2 hal hrng hbl hctx hnoal hsh hsz
      f0 f1 f2 f3 f4 f5 f6 hd0 hmM (fun sf hR hpost => hk RR hkeep h30 sf hR hpost)
      (fun hq hf => hoom hq hf)
  · rw [show A env.pl (methOff .xchacha) = bsslAeadLib.fnAddr env.pl xOpenvSym from (fnAddr_x env.pl).symm]
    exact meth_x hE x g (false, []) (mkS s1 0#64 RR S ps M v) hrun hC2 hal hrng hbl hctx hnoal hsh hsz
      f0 f1 f2 f3 f4 f5 f6 hd0 hmM (fun sf hR hpost => hk RR hkeep h30 sf hR hpost)
      (fun hq hf => hoom hq hf)

/-! # Part G: `EVP_AEAD_CTX_openv`, the ends of the runs

* `ov_err_tail`: from index 63 with an error pushed: the zeroing loop, `*out_total_bytes = 0`,
  the epilogue, the post of a failure.
* `ov_fail_tail`: from index 172 (a failure after the copy): `OPENSSL_free` of the heap array (or
  of `NULL`), then `ov_err_tail`.
* `ov_ok_tail`: from index 174 after a success: `OPENSSL_free`, `w0 := 1`, the epilogue. -/
/-- The allocator's pool out of a pushed library state. -/
theorem pushed_pool {env : LibEnv} {q : ErrQ} {e : BitVec 32} {m : Memory} {F : SepProp}
    (h : m ⊨ libPushed repC env q e ∗ F) :
    ∃ L : SepProp, (L ∗ env.A.pool ⊢ libPushed repC env q e) ∧ m ⊨ env.A.pool ∗ L ∗ F := by
  unfold libPushed libStateAfter at h
  rw [sepExists_sepConj, sat_sepExists] at h
  obtain ⟨s', h⟩ := h
  refine ⟨⌜Pushed env.reliable q e s'⌝ ∗ repC env s' ∗ Libc.errnoAny env.ea, ?_, ?_⟩
  · unfold libPushed libStateAfter
    refine Entails.trans ?_ (exists_intro_ent _ s')
    unfold libState
    exact Entails.of_eq (by ac_rfl)
  · unfold libState at h
    exact Satisfies.of_eq h (by ac_rfl)

/-- The allocator's pool out of the library state. -/
theorem state_pool {env : LibEnv} {q : ErrQ} {m : Memory} {F : SepProp}
    (h : m ⊨ libState repC env q ∗ F) :
    m ⊨ env.A.pool ∗ (repC env q ∗ Libc.errnoAny env.ea) ∗ F := by
  unfold libState at h
  exact Satisfies.of_eq h (by ac_rfl)

theorem pool_state {env : LibEnv} {q : ErrQ} {m : Memory} {F : SepProp}
    (h : m ⊨ env.A.pool ∗ (repC env q ∗ Libc.errnoAny env.ea) ∗ F) :
    m ⊨ libState repC env q ∗ F := by
  unfold libState
  exact Satisfies.of_eq h (by ac_rfl)

/-- From index 63 with the error `e` pushed, to the end. -/
theorem ov_err_tail {env : LibEnv} (hE : EnvOk cpu env ex) {k : Kind} {x : CtxG} {g : VecG}
    {s0 : State} {R : SepProp} {e : BitVec 32} {T ctx iv av np lenp : BitVec 64} {K Io : SepProp}
    {lc : List (BitVec 8)}
    (hT : T + 96#64 = s0.sp) (halT : T &&& 0b1111#64 = 0#64)
    (hK : K ⊢ KeepO x g ctx iv av np)
    (hIo : CutL Io (outRegions g.vs) (iovecsPost g.vs (zerosLike g.vs)))
    (hvf : ∀ w ∈ g.vs, VF w) (hn24 : 24 * g.vs.length < 2 ^ 64) (hlc : lc.length = 8)
    (hpost : ∀ (sf : State) (m : Memory), sf.readReg32 .x0 = 0#32 →
      (m ⊨ KeepO x g ctx iv av np ∗ memRegion (s0.sp - 6048#64) 6048 ∗
        iovecsPost g.vs (zerosLike g.vs) ∗ (lenp ↦ₛ zeros 8) ∗ libPushed repC env g.q e ∗
        Lent env.pl ∗ R) →
      m ⊨ (ovCoreSpec k cpu env).post (x, g) s0 sf ∗ Lent env.pl ∗ R)
    {s1 : State} {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    (hv0 : VK v s0.vregs.regs) (hrun : s1.status = .Running) (hC : (P env.pl ex).CodeLoaded m)
    (h19 : r 19#5 = lenp) (h20 : r 20#5 = BitVec.ofNat 64 g.vs.length) (h21 : r 21#5 = iv)
    (h24 : r 24#5 = BitVec.ofNat 64 (24 * g.vs.length)) (h22 : (r 22#5).truncate 32 = 0#32)
    (hm : m ⊨ libPushed repC env g.q e ∗ memRegion (T - 528#64 - 4256#64) 4256 ∗ Lent env.pl ∗
      (SavedO T s0.regs.regs ∗ memRegion (T - 528#64) 528 ∗ memRegion (T - 528#64 - 5424#64) 1168 ∗
        K ∗ Io ∗ (lenp ↦ₛ lc) ∗ R)) :
    Reach cpu (P env.pl ex) (St env.pl s1 8452 r (T - 528#64) ps m v)
      (Outcome env.pl (ovCoreSpec k cpu env) (x, g) R s0) := by
  obtain ⟨Rc, hc1, hc2⟩ := hIo
  have hzl := outRegions_length g.vs
  have m1 := sat_split (a := T - 528#64 - 4256#64) 160 4096 (by omega)
    (Satisfies.of_eq hm (by ac_rfl) : m ⊨ memRegion (T - 528#64 - 4256#64) (160 + 4096) ∗
      (libPushed repC env g.q e ∗ Lent env.pl ∗ SavedO T s0.regs.regs ∗ memRegion (T - 528#64) 528 ∗
        memRegion (T - 528#64 - 5424#64) 1168 ∗ K ∗ Io ∗ (lenp ↦ₛ lc) ∗ R))
  rw [show T - 528#64 - 4256#64 + BitVec.ofNat 64 160 = T - 528#64 - 4096#64 by bv_omega] at m1
  have m2 := sat_merge (a := T - 528#64 - 5424#64) (b := T - 528#64 - 4256#64) (n := 1168) (k := 160)
    (by bv_omega) (by omega) (by omega) (Satisfies.of_eq m1 (by ac_rfl) : m ⊨
      memRegion (T - 528#64 - 5424#64) 1168 ∗ memRegion (T - 528#64 - 4256#64) 160 ∗
      (memRegion (T - 528#64 - 4096#64) 4096 ∗ libPushed repC env g.q e ∗ Lent env.pl ∗
        SavedO T s0.regs.regs ∗ memRegion (T - 528#64) 528 ∗ K ∗ Io ∗ (lenp ↦ₛ lc) ∗ R))
  have m3 := sat_sep_mono (Satisfies.of_eq m2 (by ac_rfl) : m ⊨ Io ∗
    (memRegion (T - 528#64 - 5424#64) (1168 + 160) ∗ memRegion (T - 528#64 - 4096#64) 4096 ∗
      libPushed repC env g.q e ∗ Lent env.pl ∗ SavedO T s0.regs.regs ∗ memRegion (T - 528#64) 528 ∗
      K ∗ (lenp ↦ₛ lc) ∗ R)) hc1
  refine ov_zero_end hE halT (by rw [hzl]; omega) (zlen_of hvf) (r0 := s0.regs.regs)
    (F := memRegion (T - 528#64) 528 ∗ memRegion (T - 528#64 - 5424#64) 1328 ∗ K ∗ Rc ∗
      libPushed repC env g.q e ∗ Lent env.pl ∗ R) ?_ hlc ?_ hrun hC h19 (by rw [h20, hzl])
    h21 (by rw [h24, hzl]) h22 (Satisfies.of_eq m3 (by unfold ZT; ac_rfl))
  · refine zreads_of hvf fun M X h => ?_
    have h1 := sat_sep_mono (Satisfies.of_eq h (by ac_rfl) :
      M ⊨ K ∗ (X ∗ (lenp ↦ₛ lc) ∗ SavedO T s0.regs.regs ∗ memRegion (T - 528#64) 528 ∗
        memRegion (T - 528#64 - 5424#64) 1328 ∗ Rc ∗ libPushed repC env g.q e ∗ Lent env.pl ∗ R)) hK
    exact (ar_read (Satisfies.of_eq h1 (by simp only [KeepO]; ac_rfl) :
      M ⊨ arraysPre g.roI g.roA iv av g.vs g.as ∗ (bytesIn x.ro ctx x.c ∗ aadPost g.as ∗
        argPost g.nonceAt np g.nonce ∗ (X ∗ (lenp ↦ₛ lc) ∗ SavedO T s0.regs.regs ∗
        memRegion (T - 528#64) 528 ∗ memRegion (T - 528#64 - 5424#64) 1328 ∗ Rc ∗
        libPushed repC env g.q e ∗ Lent env.pl ∗ R)))).1
  · intro s' r' ps' m' v' hr' e0' ek vk hm'
    rw [hT]
    refine outcome_of_done (done_of_mkS hr' rfl rfl (fun j a b => ek j a (by omega))
      (fun j a b => (vk j a b).trans (hv0 j a b)) ?_)
    have f1 := ov_frame (Satisfies.of_eq hm' (by ac_rfl) : m' ⊨ SavedO T s0.regs.regs ∗
      memRegion (T - 528#64) 528 ∗ memRegion (T - 528#64 - 5424#64) 1328 ∗
      memRegion (T - 528#64 - 4096#64) 4096 ∗ (ZPost (outRegions g.vs) ∗ (lenp ↦ₛ zeros 8) ∗ K ∗ Rc ∗
        libPushed repC env g.q e ∗ Lent env.pl ∗ R))
    rw [hT] at f1
    have f2 := sat_sep_mono (Satisfies.of_eq f1 (by ac_rfl) : m' ⊨ (Rc ∗ ZPost (outRegions g.vs)) ∗
      (memRegion (s0.sp - 6048#64) 6048 ∗ (lenp ↦ₛ zeros 8) ∗ K ∗ libPushed repC env g.q e ∗
        Lent env.pl ∗ R)) hc2
    have f3 := sat_sep_mono (Satisfies.of_eq f2 (by ac_rfl) : m' ⊨ K ∗
      (memRegion (s0.sp - 6048#64) 6048 ∗ iovecsPost g.vs (zerosLike g.vs) ∗ (lenp ↦ₛ zeros 8) ∗
        libPushed repC env g.q e ∗ Lent env.pl ∗ R)) hK
    refine hpost _ m' ?_ f3
    show (r' 0#5).truncate 32 = 0#32
    rw [e0']; rfl

/-- From index 172 with the error `e` pushed: free the array, then `ov_err_tail`. -/
theorem ov_fail_tail {env : LibEnv} (hE : EnvOk cpu env ex) {k : Kind} {x : CtxG} {g : VecG}
    {s0 : State} {R : SepProp} {e : BitVec 32} {T ctx iv av np lenp p : BitVec 64} {n : Nat}
    {c : BitVec 8} {K Io Lr : SepProp} {lc : List (BitVec 8)}
    (hT : T + 96#64 = s0.sp) (halT : T &&& 0b1111#64 = 0#64)
    (hK : K ⊢ KeepO x g ctx iv av np)
    (hIo : CutL Io (outRegions g.vs) (iovecsPost g.vs (zerosLike g.vs)))
    (hvf : ∀ w ∈ g.vs, VF w) (hn24 : 24 * g.vs.length < 2 ^ 64) (hlc : lc.length = 8)
    (hloc : ∀ (M : Memory) (F : SepProp), (M ⊨ ((T - 528#64 + 0x70#64) ↦₆₄ p) ∗
      ((T - 528#64 + 0x200#64) ↦ₛ [0#8]) ∗ Lr ∗ F) → M ⊨ memRegion (T - 528#64) 528 ∗ F)
    (hpost : ∀ (sf : State) (m : Memory), sf.readReg32 .x0 = 0#32 →
      (m ⊨ KeepO x g ctx iv av np ∗ memRegion (s0.sp - 6048#64) 6048 ∗
        iovecsPost g.vs (zerosLike g.vs) ∗ (lenp ↦ₛ zeros 8) ∗ libPushed repC env g.q e ∗
        Lent env.pl ∗ R) →
      m ⊨ (ovCoreSpec k cpu env).post (x, g) s0 sf ∗ Lent env.pl ∗ R)
    {s1 : State} {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    (hv0 : VK v s0.vregs.regs) (hrun : s1.status = .Running) (hC : (P env.pl ex).CodeLoaded m)
    (h19 : r 19#5 = lenp) (h20 : r 20#5 = BitVec.ofNat 64 g.vs.length) (h21 : r 21#5 = iv)
    (h24 : r 24#5 = BitVec.ofNat 64 (24 * g.vs.length))
    (hm : m ⊨ ((T - 528#64 + 0x70#64) ↦₆₄ p) ∗ ((T - 528#64 + 0x200#64) ↦ₛ [c]) ∗
      (if p = 0#64 then SepProp.emp else opensslBlock env.A p n ∗ memRegion p n) ∗
      libPushed repC env g.q e ∗ memRegion (T - 528#64 - 4256#64) 4256 ∗ Lent env.pl ∗
      (SavedO T s0.regs.regs ∗ Lr ∗ memRegion (T - 528#64 - 5424#64) 1168 ∗ K ∗ Io ∗
        (lenp ↦ₛ lc) ∗ R)) :
    Reach cpu (P env.pl ex) (St env.pl s1 8888 r (T - 528#64) ps m v)
      (Outcome env.pl (ovCoreSpec k cpu env) (x, g) R s0) := by
  have halS : (T - 528#64) &&& 0b1111#64 = 0#64 := align_sub T 528 (by decide) (by decide) halT
  obtain ⟨L, hL, m1⟩ := pushed_pool (Satisfies.of_eq hm (by ac_rfl) : m ⊨ libPushed repC env g.q e ∗
    (((T - 528#64 + 0x70#64) ↦₆₄ p) ∗ ((T - 528#64 + 0x200#64) ↦ₛ [c]) ∗
      (if p = 0#64 then SepProp.emp else opensslBlock env.A p n ∗ memRegion p n) ∗
      memRegion (T - 528#64 - 4256#64) 4256 ∗ Lent env.pl ∗
      (SavedO T s0.regs.regs ∗ Lr ∗ memRegion (T - 528#64 - 5424#64) 1168 ∗ K ∗ Io ∗
        (lenp ↦ₛ lc) ∗ R)))
  have m2 := sat_split (a := T - 528#64 - 4256#64) 128 4128 (by omega)
    (Satisfies.of_eq m1 (by ac_rfl) : m ⊨ memRegion (T - 528#64 - 4256#64) (128 + 4128) ∗
      (env.A.pool ∗ L ∗ ((T - 528#64 + 0x70#64) ↦₆₄ p) ∗ ((T - 528#64 + 0x200#64) ↦ₛ [c]) ∗
      (if p = 0#64 then SepProp.emp else opensslBlock env.A p n ∗ memRegion p n) ∗ Lent env.pl ∗
      (SavedO T s0.regs.regs ∗ Lr ∗ memRegion (T - 528#64 - 5424#64) 1168 ∗ K ∗ Io ∗
        (lenp ↦ₛ lc) ∗ R)))
  rw [show T - 528#64 - 4256#64 + BitVec.ofNat 64 128 = T - 528#64 - 4128#64 by bv_omega] at m2
  refine ov_fail172 hE hrun hC halS (G := L ∗ memRegion (T - 528#64 - 4256#64) 128 ∗
    (SavedO T s0.regs.regs ∗ Lr ∗ memRegion (T - 528#64 - 5424#64) 1168 ∗ K ∗ Io ∗
      (lenp ↦ₛ lc) ∗ R)) (Satisfies.of_eq m2 (by ac_rfl)) ?_
  intro s2 r' ps' m' v' hr2 hC2 hm' kr vk
  have q1 := sat_sep_mono (Satisfies.of_eq hm' (by ac_rfl) : m' ⊨ (L ∗ env.A.pool) ∗
    (((T - 528#64 + 0x70#64) ↦₆₄ p) ∗ ((T - 528#64 + 0x200#64) ↦ₛ [0#8]) ∗
      memRegion (T - 528#64 - 4256#64) 128 ∗ memRegion (T - 528#64 - 4128#64) 4128 ∗ Lent env.pl ∗
      (SavedO T s0.regs.regs ∗ Lr ∗ memRegion (T - 528#64 - 5424#64) 1168 ∗ K ∗ Io ∗
        (lenp ↦ₛ lc) ∗ R))) hL
  have q2 := sat_merge (a := T - 528#64 - 4256#64) (b := T - 528#64 - 4128#64) (n := 128) (k := 4128)
    (by bv_omega) (by omega) (by omega) (Satisfies.of_eq q1 (by ac_rfl) : m' ⊨
      memRegion (T - 528#64 - 4256#64) 128 ∗ memRegion (T - 528#64 - 4128#64) 4128 ∗
      (libPushed repC env g.q e ∗ ((T - 528#64 + 0x70#64) ↦₆₄ p) ∗
        ((T - 528#64 + 0x200#64) ↦ₛ [0#8]) ∗ Lent env.pl ∗
      (SavedO T s0.regs.regs ∗ Lr ∗ memRegion (T - 528#64 - 5424#64) 1168 ∗ K ∗ Io ∗
        (lenp ↦ₛ lc) ∗ R)))
  rw [show 128 + 4128 = 4256 from rfl] at q2
  have q3 := hloc m' _ (Satisfies.of_eq q2 (by ac_rfl) : m' ⊨ ((T - 528#64 + 0x70#64) ↦₆₄ p) ∗
      ((T - 528#64 + 0x200#64) ↦ₛ [0#8]) ∗ Lr ∗ (memRegion (T - 528#64 - 4256#64) 4256 ∗
      libPushed repC env g.q e ∗ Lent env.pl ∗ SavedO T s0.regs.regs ∗
      memRegion (T - 528#64 - 5424#64) 1168 ∗ K ∗ Io ∗ (lenp ↦ₛ lc) ∗ R))
  have kk : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → j ≠ 22#5 → j ≠ 23#5 → r' j = r j := by
    intro j a b n22 n23
    rw [kr j a b, upd_ne _ _ n22, upd_ne _ _ n23]
  refine ov_err_tail hE hT halT hK hIo hvf hn24 hlc hpost (VK.trans vk hv0) hr2 hC2
    (by rw [kk 19#5 (by decide) (by decide) (by decide) (by decide), h19])
    (by rw [kk 20#5 (by decide) (by decide) (by decide) (by decide), h20])
    (by rw [kk 21#5 (by decide) (by decide) (by decide) (by decide), h21])
    (by rw [kk 24#5 (by decide) (by decide) (by decide) (by decide), h24])
    (by rw [kr 22#5 (by decide) (by decide)]; simp [upd]) (Satisfies.of_eq q3 (by ac_rfl))

/-- From index 174 after a success (`w23` bit 0 set, `w22 = 1`): free the array, `w0 := 1`, the
epilogue. -/
theorem ov_ok_tail {env : LibEnv} (hE : EnvOk cpu env ex) {k : Kind} {x : CtxG} {g : VecG}
    {s0 : State} {R : SepProp} {T p : BitVec 64} {n : Nat} {c : BitVec 8} {K Lr : SepProp}
    (hT : T + 96#64 = s0.sp) (halT : T &&& 0b1111#64 = 0#64)
    (hloc : ∀ (M : Memory) (F : SepProp), (M ⊨ ((T - 528#64 + 0x70#64) ↦₆₄ p) ∗
      ((T - 528#64 + 0x200#64) ↦ₛ [0#8]) ∗ Lr ∗ F) → M ⊨ memRegion (T - 528#64) 528 ∗ F)
    (hpost : ∀ (sf : State) (m : Memory), sf.readReg32 .x0 = 1#32 →
      (m ⊨ K ∗ memRegion (s0.sp - 6048#64) 6048 ∗ libState repC env g.q ∗ Lent env.pl ∗ R) →
      m ⊨ (ovCoreSpec k cpu env).post (x, g) s0 sf ∗ Lent env.pl ∗ R)
    {s1 : State} {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    (hv0 : VK v s0.vregs.regs) (hrun : s1.status = .Running) (hC : (P env.pl ex).CodeLoaded m)
    (h23 : (r 23#5).getLsbD 0 = true) (h22 : r 22#5 = 1#64)
    (hm : m ⊨ ((T - 528#64 + 0x70#64) ↦₆₄ p) ∗ ((T - 528#64 + 0x200#64) ↦ₛ [c]) ∗
      (if p = 0#64 then SepProp.emp else opensslBlock env.A p n ∗ memRegion p n) ∗
      libState repC env g.q ∗ memRegion (T - 528#64 - 5424#64) 5424 ∗ Lent env.pl ∗
      (SavedO T s0.regs.regs ∗ Lr ∗ K ∗ R)) :
    Reach cpu (P env.pl ex) (St env.pl s1 8896 r (T - 528#64) ps m v)
      (Outcome env.pl (ovCoreSpec k cpu env) (x, g) R s0) := by
  have hP := placeable hE
  have halS : (T - 528#64) &&& 0b1111#64 = 0#64 := align_sub T 528 (by decide) (by decide) halT
  have m1 := state_pool (Satisfies.of_eq hm (by ac_rfl) : m ⊨ libState repC env g.q ∗
    (((T - 528#64 + 0x70#64) ↦₆₄ p) ∗ ((T - 528#64 + 0x200#64) ↦ₛ [c]) ∗
      (if p = 0#64 then SepProp.emp else opensslBlock env.A p n ∗ memRegion p n) ∗
      memRegion (T - 528#64 - 5424#64) 5424 ∗ Lent env.pl ∗ (SavedO T s0.regs.regs ∗ Lr ∗ K ∗ R)))
  have m2 := sat_split (a := T - 528#64 - 5424#64) 1296 4128 (by omega)
    (Satisfies.of_eq m1 (by ac_rfl) : m ⊨ memRegion (T - 528#64 - 5424#64) (1296 + 4128) ∗
      (env.A.pool ∗ (repC env g.q ∗ Libc.errnoAny env.ea) ∗ ((T - 528#64 + 0x70#64) ↦₆₄ p) ∗
      ((T - 528#64 + 0x200#64) ↦ₛ [c]) ∗
      (if p = 0#64 then SepProp.emp else opensslBlock env.A p n ∗ memRegion p n) ∗ Lent env.pl ∗
      (SavedO T s0.regs.regs ∗ Lr ∗ K ∗ R)))
  rw [show T - 528#64 - 5424#64 + BitVec.ofNat 64 1296 = T - 528#64 - 4128#64 by bv_omega] at m2
  refine ov_free hE hrun hC halS (G := (repC env g.q ∗ Libc.errnoAny env.ea) ∗
    memRegion (T - 528#64 - 5424#64) 1296 ∗ (SavedO T s0.regs.regs ∗ Lr ∗ K ∗ R))
    (Satisfies.of_eq m2 (by ac_rfl)) ?_
  intro s2 r' ps' m' v' hr2 hC2 hm' kr vk
  rw [if_pos h23]
  have q1 := sat_merge (a := T - 528#64 - 5424#64) (b := T - 528#64 - 4128#64) (n := 1296) (k := 4128)
    (by bv_omega) (by omega) (by omega) (Satisfies.of_eq hm' (by ac_rfl) : m' ⊨
      memRegion (T - 528#64 - 5424#64) 1296 ∗ memRegion (T - 528#64 - 4128#64) 4128 ∗
      (((T - 528#64 + 0x70#64) ↦₆₄ p) ∗ ((T - 528#64 + 0x200#64) ↦ₛ [0#8]) ∗ env.A.pool ∗
        (repC env g.q ∗ Libc.errnoAny env.ea) ∗ Lent env.pl ∗ (SavedO T s0.regs.regs ∗ Lr ∗ K ∗ R)))
  have q2 := sat_split (a := T - 528#64 - 5424#64) 1328 4096 (by omega) q1
  rw [show T - 528#64 - 5424#64 + BitVec.ofNat 64 1328 = T - 528#64 - 4096#64 by bv_omega] at q2
  have q3 := hloc m' _ (Satisfies.of_eq q2 (by ac_rfl) : m' ⊨ ((T - 528#64 + 0x70#64) ↦₆₄ p) ∗
      ((T - 528#64 + 0x200#64) ↦ₛ [0#8]) ∗ Lr ∗ (memRegion (T - 528#64 - 5424#64) 1328 ∗
      memRegion (T - 528#64 - 4096#64) 4096 ∗ env.A.pool ∗ (repC env g.q ∗ Libc.errnoAny env.ea) ∗
      Lent env.pl ∗ SavedO T s0.regs.regs ∗ K ∗ R))
  have q4 := pool_state (Satisfies.of_eq q3 (by ac_rfl) : m' ⊨ env.A.pool ∗
    (repC env g.q ∗ Libc.errnoAny env.ea) ∗ (SavedO T s0.regs.regs ∗ memRegion (T - 528#64) 528 ∗
      memRegion (T - 528#64 - 5424#64) 1328 ∗ memRegion (T - 528#64 - 4096#64) 4096 ∗ Lent env.pl ∗
      K ∗ R))
  have e22 : r' 22#5 = 1#64 := by rw [kr 22#5 (by decide) (by decide), h22]
  refine ov_end_ok hP hr2 hC2 halT (r0 := s0.regs.regs) (F := libState repC env g.q ∗
    memRegion (T - 528#64) 528 ∗ memRegion (T - 528#64 - 5424#64) 1328 ∗
    memRegion (T - 528#64 - 4096#64) 4096 ∗ Lent env.pl ∗ K ∗ R)
    (Satisfies.of_eq q4 (by ac_rfl)) ?_
  intro r'' e0 ek
  rw [hT]
  refine outcome_of_done (done_of_mkS hr2 rfl rfl (fun j a b => ek j a (by omega))
    (fun j a b => (vk j a b).trans (hv0 j a b)) ?_)
  have f1 := ov_frame (Satisfies.of_eq q4 (by ac_rfl) : m' ⊨ SavedO T s0.regs.regs ∗
    memRegion (T - 528#64) 528 ∗ memRegion (T - 528#64 - 5424#64) 1328 ∗
    memRegion (T - 528#64 - 4096#64) 4096 ∗ (libState repC env g.q ∗ Lent env.pl ∗ K ∗ R))
  rw [hT] at f1
  refine hpost _ m' ?_ (Satisfies.of_eq f1 (by ac_rfl))
  show (r'' 0#5).truncate 32 = 1#32
  rw [e0, e22]; rfl

end ChachaPolyPubfam.Open.PartG
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartG
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw ChachaPolyPubfam.Open.PartE VerifiedLibraries.Musl
/-! # Part G: `EVP_AEAD_CTX_openv`, helpers for the run

* `cutG g tl rT`: the ghost the method sees: the iovecs cut to the ciphertext (`keepOf`), the copied
  array (owned), the tag the last `tl` input bytes (at `rT`).
* the frame's locals joined back into one region;
* `within` re-established for clauses that went through a call. -/
/-! ## The ghost of the method -/
/-- The ciphertext length. -/
def keepOf (g : VecG) (tl : Nat) : Nat := (inputs g.vs).length - tl

/-- The iovecs' lengths cut to the ciphertext. -/
def lsOf (g : VecG) (tl : Nat) : List Nat := cutLens (g.vs.map (·.x.length)) (keepOf g tl)

/-- The ghost of the method call. -/
def cutG (g : VecG) (tl : Nat) (rT : Bool) : VecG :=
  { g with
    roI := false
    vs := cutVs g.vs (lsOf g tl)
    tagBuf := (inputs g.vs).drop (keepOf g tl)
    roT := rT }

theorem lsOf_facts (g : VecG) (tl : Nat) :
    (lsOf g tl).length = g.vs.length ∧
      ∀ i (h1 : i < (lsOf g tl).length) (h2 : i < g.vs.length), (lsOf g tl)[i] ≤ g.vs[i].x.length :=
  ls_facts g.vs (keepOf g tl)

theorem cutG_len (g : VecG) (tl : Nat) (rT : Bool) : (cutG g tl rT).vs.length = g.vs.length :=
  cutVs_length g.vs (lsOf g tl) (lsOf_facts g tl).1

theorem cutG_inputs (g : VecG) (tl : Nat) (rT : Bool) :
    inputs (cutG g tl rT).vs = (inputs g.vs).take (keepOf g tl) :=
  inputs_cut g.vs (keepOf g tl)

theorem cutG_inlen (g : VecG) (tl : Nat) (rT : Bool) (h : tl ≤ (inputs g.vs).length) :
    (inputs (cutG g tl rT).vs).length = keepOf g tl := by
  rw [cutG_inputs, List.length_take]; unfold keepOf; omega

theorem cutG_taglen (g : VecG) (tl : Nat) (rT : Bool) (h : tl ≤ (inputs g.vs).length) :
    (cutG g tl rT).tagBuf.length = tl := by
  simp only [cutG, List.length_drop, keepOf]; omega

theorem cutG_sized {g : VecG} (tl : Nat) (rT : Bool) (h : g.Sized) : (cutG g tl rT).Sized := by
  refine ⟨?_, h.2⟩
  rw [cutG_inputs, List.length_take]
  exact lt_of_le_of_lt (Nat.min_le_right _ _) h.1

theorem cutG_noIn {g : VecG} (tl : Nat) (rT : Bool) (h : NoIn g) : NoIn (cutG g tl rT) := h

theorem cutG_shape {g : VecG} (tl : Nat) (rT : Bool) (h : NoIn g) : (cutG g tl rT).InsideShape := by
  intro ha
  rcases ha with ha | ⟨a, ha, hi⟩
  · exact absurd ha h.1
  · exact absurd hi (h.2 a ha)

theorem mem_cutVs : ∀ (vs : List IoBuf) (ls : List Nat) (w : IoBuf), w ∈ cutVs vs ls →
    ∃ v ∈ vs, ∃ l, w = cutV v l
  | [], _, w, h => by simp [cutVs] at h
  | _ :: _, [], w, h => by simp [cutVs] at h
  | v :: vs, l :: ls, w, h => by
    simp only [cutVs, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨v, by simp, l, rfl⟩
    · obtain ⟨u, hu, l', e⟩ := mem_cutVs vs ls w h
      exact ⟨u, by simp [hu], l', e⟩

theorem cutG_noal {g : VecG} (tl : Nat) (rT : Bool) (h : ∀ v ∈ g.vs, v.NoAlias) :
    ∀ w ∈ (cutG g tl rT).vs, w.NoAlias := by
  intro w hw
  obtain ⟨v, hv, l, rfl⟩ := mem_cutVs _ _ w hw
  exact h v hv

theorem cutG_vf {g : VecG} (tl : Nat) (rT : Bool) (h : ∀ v ∈ g.vs, VF v) :
    ∀ w ∈ (cutG g tl rT).vs, VF w := by
  intro w hw
  obtain ⟨v, hv, l, rfl⟩ := mem_cutVs _ _ w hw
  obtain ⟨h1, h2⟩ := h v hv
  refine ⟨by simp [cutV, h1], fun h0 => ?_⟩
  simp only [cutV, List.length_take] at h0 ⊢
  have := h2 (by omega)
  unfold UserSpace.Range at this ⊢
  omega

/-- A failing method makes `openv` fail. -/
theorem cutG_err {k : Kind} {x : CtxG} {g : VecG} {rT : Bool} (hsz : g.Sized)
    (hno : g.vs.any (fun w => decide (w.mode = .overlap)) = false)
    (hs : x.tl ≤ (inputs g.vs).length) (hf : MFails k x.key x.tl (cutG g x.tl rT)) :
    (ctxOpenvErr k x g).isSome = true := by
  rw [ov_eq hsz hno hs]
  unfold MFails at hf
  rw [cutG_taglen g x.tl rT hs, cutG_inlen g x.tl rT hs, cutG_inputs] at hf
  have hn : (cutG g x.tl rT).nonce = g.nonce := rfl
  have ha : (cutG g x.tl rT).as = g.as := rfl
  have ht : (cutG g x.tl rT).tagBuf = (inputs g.vs).drop (keepOf g x.tl) := rfl
  rw [hn, ha, ht] at hf
  unfold keepOf at hf
  rcases hf with hf | hf
  · rcases ho : openErr k x.tl g.nonce.length x.tl ((inputs g.vs).length - x.tl) with _ | e
    · rw [ho] at hf; cases hf
    · rfl
  · rcases ho : openErr k x.tl g.nonce.length x.tl ((inputs g.vs).length - x.tl) with _ | e
    · simp only
      rw [if_neg hf]; rfl
    · rfl

/-! ## The locals -/
theorem mrg_ent {a b : BitVec 64} {n k : Nat} {X : SepProp} (hb : b = a + BitVec.ofNat 64 n)
    (hn : n < 2 ^ 64) (hk : k < 2 ^ 64) : memRegion a n ∗ memRegion b k ∗ X ⊢ memRegion a (n + k) ∗ X :=
  Entails.trans (Entails.of_eq (sepConj_assoc _ _ _).symm)
    (sepConj_mono (memRegion_merge a b n k hb hn hk) (Entails.refl _))

theorem cell_ent (a v : BitVec 64) : (a ↦₆₄ v) ⊢ memRegion a 8 := by
  rw [pointsTo64_eq_bytes]; exact bytes_entails_memRegion a _

theorem byte_ent (a : BitVec 64) (c : BitVec 8) : (a ↦ₛ [c]) ⊢ memRegion a 1 :=
  bytes_entails_memRegion a [c]

/-- The 528 bytes of locals, joined. -/
theorem loc_join {M : Memory} {S p hc : BitVec 64} {c : BitVec 8} {F : SepProp}
    (h : M ⊨ memRegion S 16 ∗ memRegion (S + 0x10#64) 8 ∗ memRegion (S + 0x18#64) 24 ∗
      memRegion (S + 0x30#64) 64 ∗ ((S + 0x70#64) ↦₆₄ p) ∗ ((S + 0x70#64 + 8#64) ↦₆₄ hc) ∗
      memRegion (S + 0x80#64) 384 ∗ ((S + 0x200#64) ↦ₛ [c]) ∗ memRegion (S + 0x201#64) 15 ∗ F) :
    M ⊨ memRegion S 528 ∗ F := by
  have e : memRegion S 16 ∗ memRegion (S + 0x10#64) 8 ∗ memRegion (S + 0x18#64) 24 ∗
      memRegion (S + 0x30#64) 64 ∗ ((S + 0x70#64) ↦₆₄ p) ∗ ((S + 0x70#64 + 8#64) ↦₆₄ hc) ∗
      memRegion (S + 0x80#64) 384 ∗ ((S + 0x200#64) ↦ₛ [c]) ∗ memRegion (S + 0x201#64) 15 ∗ F ⊢
      memRegion S 528 ∗ F := by
    refine Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
      (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (cell_ent _ _)
      (sepConj_mono (cell_ent _ _) (sepConj_mono (Entails.refl _) (sepConj_mono (byte_ent _ _)
      (Entails.refl _))))))))) ?_
    refine Entails.trans (mrg_ent (by bv_omega) (by omega) (by omega)) ?_
    refine Entails.trans (mrg_ent (n := 16 + 8) (by bv_omega) (by omega) (by omega)) ?_
    refine Entails.trans (mrg_ent (n := 16 + 8 + 24) (by bv_omega) (by omega) (by omega)) ?_
    refine Entails.trans (mrg_ent (n := 16 + 8 + 24 + 64) (by bv_omega) (by omega) (by omega)) ?_
    refine Entails.trans (mrg_ent (n := 16 + 8 + 24 + 64 + 8) (by bv_omega) (by omega) (by omega)) ?_
    refine Entails.trans (mrg_ent (n := 16 + 8 + 24 + 64 + 8 + 8) (by bv_omega) (by omega)
      (by omega)) ?_
    refine Entails.trans (mrg_ent (n := 16 + 8 + 24 + 64 + 8 + 8 + 384) (by bv_omega) (by omega)
      (by omega)) ?_
    exact mrg_ent (n := 16 + 8 + 24 + 64 + 8 + 8 + 384 + 1) (by bv_omega) (by omega) (by omega)
  exact Satisfies.mono e h

/-! # Part G: `EVP_AEAD_CTX_openv`, `within` and the tag

* the inputs' ranges, and `within` put back on clauses that went through a call;
* the tag the method reads: copied to the stack, or in place in the last nonempty input (taken out
  of that iovec's tail), with the way back;
* the copy's destination is not inside the iovec array. -/

theorem wmono {m : Memory} {P Q R : SepProp} (h : m ⊨ W P ∗ R) (e : P ⊢ Q) : m ⊨ W Q ∗ R :=
  sat_sep_mono h (ChachaPolyPubfam.Arm.within_mono e)

theorem wsplit {m : Memory} {P Q R : SepProp} (h : m ⊨ W (P ∗ Q) ∗ R) : m ⊨ W P ∗ W Q ∗ R :=
  Satisfies.of_eq (B.within_split' h) (by ac_rfl)

/-! ## Ranges -/
/-- The inputs' ranges. -/
abbrev SegR (es : List Seg) : Prop := ∀ e ∈ es, 0 < e.x.length → UserSpace.Range e.inp e.x.length

theorem seg_rng (es : List Seg) : WImp (segIn es) (SegR es) := by
  unfold segIn
  exact WImp.sepAll (fun e => bytesIn e.ro e.inp e.x)
    (fun e => 0 < e.x.length → UserSpace.Range e.inp e.x.length)
    (fun e => WImp.bytesIn e.ro e.inp e.x) es

theorem Bnd_segIn : ∀ (es : List Seg), SegR es → B.Bnd (segIn es)
  | [], _ => by rw [segIn_nil]; exact B.Bnd_emp
  | e :: es, h => by
    rw [segIn_cons]
    exact B.Bnd_sep (B.Bnd_bytesIn' _ _ _ (h e (by simp)))
      (Bnd_segIn es fun d hd => h d (by simp [hd]))

/-- `within` back on a clause with fixed bounds. -/
theorem rewrap {X F : SepProp} {m : Memory} (hb : B.Bnd X) (h : m ⊨ X ∗ F) : m ⊨ W X ∗ F :=
  B.within_pre hb h

/-! ## The tag -/
theorem sufPtr_copy {es : List Seg} {tl : Nat} {out : BitVec 64} (h : noCopy es tl = false) :
    sufPtr es tl out = out := by
  unfold noCopy at h
  unfold sufPtr
  rcases hl : lastIn es with _ | e
  · rfl
  · rw [hl] at h
    simp only [decide_eq_false_iff_not] at h
    simp only [h, if_false]

/-- The tag as the method reads it, and the way back. -/
theorem tag_split {m : Memory} {vs : List IoBuf} {tl : Nat} {out : BitVec 64} {F : SepProp}
    (hrng : UserSpace.Range out tl) (htl : tl ≤ (inputs vs).length)
    (h : m ⊨ (if noCopy (vs.map segOf) tl then memRegion out tl
        else (out ↦ₛ (inputs vs).drop ((inputs vs).length - tl))) ∗
      W (tails vs (cutLens (vs.map (·.x.length)) ((inputs vs).length - tl))) ∗ F) :
    ∃ (rT : Bool) (TB : SepProp),
      (m ⊨ W (bytesIn rT (sufPtr (vs.map segOf) tl out) ((inputs vs).drop ((inputs vs).length - tl))) ∗
        TB ∗ F) ∧
      (bytesIn rT (sufPtr (vs.map segOf) tl out) ((inputs vs).drop ((inputs vs).length - tl)) ∗ TB ⊢
        memRegion out tl ∗ tails vs (cutLens (vs.map (·.x.length)) ((inputs vs).length - tl))) := by
  have hdl : ((inputs vs).drop ((inputs vs).length - tl)).length = tl := by
    rw [List.length_drop]; omega
  by_cases hnc : noCopy (vs.map segOf) tl = true
  · rw [if_pos hnc] at h
    obtain ⟨v, -, Rest, et, ep, ed, hlv⟩ := tag_tail vs tl out hnc
    rw [ep, ed]
    rw [et] at h
    unfold tailP at h
    have h1 := wmono (Satisfies.of_eq h (by ac_rfl) : m ⊨ W ((bytesIn (segOf v).ro
      (v.inp + BitVec.ofNat 64 (v.x.length - tl)) (v.x.drop (v.x.length - tl)) ∗
      (match v.mode with
        | .separate _ => (v.out + BitVec.ofNat 64 (v.x.length - tl)) ↦ₛ v.o.drop (v.x.length - tl)
        | _ => emp)) ∗ Rest) ∗ (memRegion out tl ∗ F)) (Entails.of_eq (sepConj_assoc _ _ _))
    have h2 := wsplit h1
    refine ⟨(segOf v).ro, memRegion out tl ∗ W ((match v.mode with
        | .separate _ => (v.out + BitVec.ofNat 64 (v.x.length - tl)) ↦ₛ v.o.drop (v.x.length - tl)
        | _ => emp) ∗ Rest), Satisfies.of_eq h2 (by ac_rfl), ?_⟩
    rw [et]
    unfold tailP
    refine Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
      (ChachaPolyPubfam.Arm.within_elim _))) (Entails.of_eq (by ac_rfl))
  · have hnc' : noCopy (vs.map segOf) tl = false := by simpa using hnc
    rw [if_neg hnc] at h
    rw [sufPtr_copy hnc']
    have hb : B.Bnd (bytesIn false out ((inputs vs).drop ((inputs vs).length - tl))) :=
      B.Bnd_bytesIn' _ _ _ (fun _ => by rw [hdl]; exact hrng)
    have h1 := rewrap hb (h : m ⊨ bytesIn false out ((inputs vs).drop ((inputs vs).length - tl)) ∗ _)
    refine ⟨false, W (tails vs (cutLens (vs.map (·.x.length)) ((inputs vs).length - tl))), h1, ?_⟩
    refine sepConj_mono ?_ (ChachaPolyPubfam.Arm.within_elim _)
    have e := bytes_entails_memRegion out ((inputs vs).drop ((inputs vs).length - tl))
    rw [hdl] at e
    exact e

/-! ## The copy's destination -/
theorem sat_apart {m : Memory} {ro : Bool} {iv d : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    {F : SepProp} (h : m ⊨ bytesIn ro iv bs ∗ memRegion d n ∗ F) (hn : 0 < n) (hn2 : n < 2 ^ 64)
    (hb : bs.length < 2 ^ 64) :
    ¬ (d.toNat < (iv + BitVec.ofNat 64 bs.length).toNat ∧ iv.toNat < d.toNat) := by
  rintro ⟨h1, h2⟩
  obtain ⟨cs, hcl, h3⟩ := sat_region_bytes hn2 (Satisfies.of_eq h (by ac_rfl) :
    m ⊨ memRegion d n ∗ (bytesIn ro iv bs ∗ F))
  have h4 : m ⊨ ((d ↦ₛ cs) ∗ bytesIn ro iv bs) ∗ F := Satisfies.of_eq h3 (by ac_rfl)
  obtain ⟨h0, hh, -⟩ := h4
  obtain ⟨h12, -, -, rfl, hxy, -⟩ := SepProp.holds_sepConj_iff.mp hh
  obtain ⟨ha, hb', hd, rfl, hx, hy⟩ := SepProp.holds_sepConj_iff.mp hxy
  have hin : InRegion d cs.length d := by unfold InRegion; simp; omega
  obtain ⟨b, hdet⟩ := detRW_bytes (bs := cs) hin
  have e1 := hdet ha hx
  have hi : (d - iv).toNat < bs.length := by
    have : (iv + BitVec.ofNat 64 bs.length).toNat ≤ iv.toNat + bs.length := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
      exact Nat.mod_le _ _
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
    omega
  have e2 := bytesIn_some ro iv bs hb' hy _ hi
  rw [add_sub_toNat] at e2
  rcases hd.1 d with q | q | ⟨c, q, _⟩
  · rw [e1] at q; cases q
  · rw [q] at e2; cases e2
  · rw [e1] at q; cases q

/-! # Part G: `EVP_AEAD_CTX_openv`, the outputs joined back and the locals

* after the method, the cut iovecs' outputs and the tails make the iovecs' outputs again (`cut_join`
  for a failure, zeroed by the loop at index 63);
* the locals at the end of each path, joined back into the frame's 528 bytes. -/
/-! ## The outputs -/
theorem cutVs_o_len : ∀ (vs : List IoBuf) (ls : List Nat), (∀ v ∈ vs, v.o.length = v.x.length) →
    (∀ i (h1 : i < ls.length) (h2 : i < vs.length), ls[i] ≤ vs[i].x.length) →
    ∀ i (h1 : i < (cutVs vs ls).length) (h2 : i < ls.length), (cutVs vs ls)[i].o.length = ls[i]
  | [], _, _, _, i, h1, _ => by simp [cutVs] at h1
  | _ :: _, [], _, _, i, _, h2 => by simp at h2
  | v :: vs, l :: ls, ho, hl, i, h1, h2 => by
    cases i with
    | zero =>
      simp only [cutVs, List.getElem_cons_zero, cutV, List.length_take]
      have := hl 0 (by simp) (by simp)
      simp only [List.getElem_cons_zero] at this ⊢
      rw [ho v (by simp)]; omega
    | succ i =>
      simp only [cutVs, List.getElem_cons_succ]
      exact cutVs_o_len vs ls (fun w hw => ho w (by simp [hw]))
        (fun j a b => hl (j + 1) (by simpa using a) (by simpa using b)) i _ _

theorem joinOut_facts : ∀ (vs : List IoBuf) (ls : List Nat) (ys : List (List (BitVec 8))),
    ls.length = vs.length → ys.length = vs.length → (∀ v ∈ vs, v.o.length = v.x.length) →
    (∀ i (h1 : i < ls.length) (h2 : i < vs.length), ls[i] ≤ vs[i].x.length) →
    (∀ i (h1 : i < ys.length) (h2 : i < ls.length), ys[i].length = ls[i]) →
    (joinOut vs ls ys).length = vs.length ∧
      ∀ i (h1 : i < (joinOut vs ls ys).length) (h2 : i < vs.length),
        (joinOut vs ls ys)[i].length = vs[i].o.length
  | [], [], [], _, _, _, _, _ => ⟨rfl, fun i h1 _ => by simp [joinOut] at h1⟩
  | [], _ :: _, _, h, _, _, _, _ => by simp at h
  | _ :: _, [], _, h, _, _, _, _ => by simp at h
  | [], [], _ :: _, _, h, _, _, _ => by simp at h
  | _ :: _, _ :: _, [], _, h, _, _, _ => by simp at h
  | v :: vs, l :: ls, y :: ys, h1, h2, ho, hl, hy => by
    obtain ⟨ih1, ih2⟩ := joinOut_facts vs ls ys (by simpa using h1) (by simpa using h2)
      (fun w hw => ho w (by simp [hw])) (fun i a b => hl (i + 1) (by simpa using a) (by simpa using b))
      (fun i a b => hy (i + 1) (by simpa using a) (by simpa using b))
    refine ⟨by simp [joinOut, ih1], fun i a b => ?_⟩
    cases i with
    | zero =>
      simp only [joinOut, List.getElem_cons_zero, List.length_append, List.length_drop]
      have e1 := hy 0 (by simp) (by simp)
      have e2 := hl 0 (by simp) (by simp)
      have e3 := ho v (by simp)
      simp only [List.getElem_cons_zero] at e1 e2
      omega
    | succ i =>
      simp only [joinOut, List.getElem_cons_succ]
      exact ih2 i _ _

/-- A failure after the method: the outputs `ys` of the cut iovecs and the tails. -/
theorem cut_join (vs : List IoBuf) (ls : List Nat) (ys : List (List (BitVec 8)))
    (hl1 : ls.length = vs.length) (hy1 : ys.length = vs.length) (hf : ∀ v ∈ vs, IoF v)
    (hnoal : ∀ v ∈ vs, v.NoAlias)
    (hl : ∀ i (h1 : i < ls.length) (h2 : i < vs.length), ls[i] ≤ vs[i].x.length)
    (hy : ∀ i (h1 : i < ys.length) (h2 : i < ls.length), ys[i].length = ls[i]) :
    CutL (iovecsPost (cutVs vs ls) ys ∗ tails vs ls) (outRegions vs)
      (iovecsPost vs (zerosLike vs)) := by
  obtain ⟨j1, j2⟩ := joinOut_facts vs ls ys hl1 hy1 (fun v hv => (hf v hv).1) hl hy
  exact CutL.mono (iov_join vs ls ys hl1 hy1 hf hl hy) (cut_iovecsPost vs _ hnoal j1 j2)
    (Entails.refl _)

/-- The same, the outputs unchanged. -/
theorem cut_join_o (vs : List IoBuf) (ls : List Nat)
    (hl1 : ls.length = vs.length) (hf : ∀ v ∈ vs, IoF v) (hnoal : ∀ v ∈ vs, v.NoAlias)
    (hl : ∀ i (h1 : i < ls.length) (h2 : i < vs.length), ls[i] ≤ vs[i].x.length) :
    CutL (iovecsPost (cutVs vs ls) ((cutVs vs ls).map (·.o)) ∗ tails vs ls) (outRegions vs)
      (iovecsPost vs (zerosLike vs)) := by
  have ho : ∀ v ∈ vs, v.o.length = v.x.length := fun v hv => (hf v hv).1
  refine cut_join vs ls _ hl1 (by rw [List.length_map, cutVs_length vs ls hl1]) hf hnoal hl ?_
  intro i h1 h2
  simp only [List.getElem_map]
  exact cutVs_o_len vs ls ho hl i (by simpa using h1) h2

/-! ## The locals -/
/-- Locals no path reads after the suffix call. -/
abbrev LrX (S : BitVec 64) (tl : Nat) : SepProp :=
  memRegion (S + 0x10#64) 8 ∗ ((S + 0x18#64 + 16#64) ↦ₛ [1#8]) ∗ memRegion (S + 0x18#64 + 17#64) 7 ∗
    memRegion (S + 0x30#64 + BitVec.ofNat 64 tl) (64 - tl) ∗ memRegion (S + 0x201#64) 15

/-- The locals after the method, besides the array pointer and the count byte. -/
abbrev LrA (S hc tag t6 av na : BitVec 64) (tl : Nat) : SepProp :=
  wordsAt S [av, na] ∗ ((S + 0x18#64) ↦₆₄ tag) ∗ ((S + 0x18#64 + 8#64) ↦₆₄ t6) ∗
    ((S + 0x70#64 + 8#64) ↦₆₄ hc) ∗ LrX S tl ∗ memRegion (S + 0x30#64) tl ∗ memRegion (S + 0x80#64) 384

/-- The locals on the paths that fail before the method. -/
abbrev LrB (S hc : BitVec 64) : SepProp :=
  memRegion S 16 ∗ memRegion (S + 0x10#64) 8 ∗ memRegion (S + 0x18#64) 24 ∗ memRegion (S + 0x30#64) 64 ∗
    ((S + 0x70#64 + 8#64) ↦₆₄ hc) ∗ memRegion (S + 0x80#64) 384 ∗ memRegion (S + 0x201#64) 15

theorem loc_joinB {S p hc : BitVec 64} (M : Memory) (F : SepProp)
    (h : M ⊨ ((S + 0x70#64) ↦₆₄ p) ∗ ((S + 0x200#64) ↦ₛ [0#8]) ∗ LrB S hc ∗ F) :
    M ⊨ memRegion S 528 ∗ F :=
  loc_join (c := 0#8) (Satisfies.of_eq h (by simp only [LrB]; ac_rfl))

theorem loc_joinA {S hc tag t6 av na p : BitVec 64} {tl : Nat} (htl : tl ≤ 64) (M : Memory) (F : SepProp)
    (h : M ⊨ ((S + 0x70#64) ↦₆₄ p) ∗ ((S + 0x200#64) ↦ₛ [0#8]) ∗ LrA S hc tag t6 av na tl ∗ F) :
    M ⊨ memRegion S 528 ∗ F := by
  have e18 : ((S + 0x18#64) ↦₆₄ tag) ∗ ((S + 0x18#64 + 8#64) ↦₆₄ t6) ∗ ((S + 0x18#64 + 16#64) ↦ₛ [1#8]) ∗
      memRegion (S + 0x18#64 + 17#64) 7 ⊢ memRegion (S + 0x18#64) 24 := by
    refine Entails.trans (sepConj_mono (cell_ent _ _) (sepConj_mono (cell_ent _ _)
      (sepConj_mono (byte_ent _ _) (Entails.refl _)))) ?_
    refine Entails.trans (mrg_ent (by bv_omega) (by omega) (by omega)) ?_
    refine Entails.trans (mrg_ent (n := 8 + 8) (by bv_omega) (by omega) (by omega)) ?_
    exact memRegion_merge _ _ (8 + 8 + 1) 7 (by bv_omega) (by omega) (by omega)
  have e30 : memRegion (S + 0x30#64) tl ∗ memRegion (S + 0x30#64 + BitVec.ofNat 64 tl) (64 - tl) ⊢
      memRegion (S + 0x30#64) 64 := by
    have := memRegion_merge (S + 0x30#64) _ tl (64 - tl) rfl (by omega) (by omega)
    rwa [show tl + (64 - tl) = 64 by omega] at this
  have h1 : M ⊨ wordsAt S [av, na] ∗ memRegion (S + 0x10#64) 8 ∗
      (((S + 0x18#64) ↦₆₄ tag) ∗ ((S + 0x18#64 + 8#64) ↦₆₄ t6) ∗ ((S + 0x18#64 + 16#64) ↦ₛ [1#8]) ∗
        memRegion (S + 0x18#64 + 17#64) 7) ∗
      (memRegion (S + 0x30#64) tl ∗ memRegion (S + 0x30#64 + BitVec.ofNat 64 tl) (64 - tl)) ∗
      ((S + 0x70#64) ↦₆₄ p) ∗ ((S + 0x70#64 + 8#64) ↦₆₄ hc) ∗ memRegion (S + 0x80#64) 384 ∗
      ((S + 0x200#64) ↦ₛ [0#8]) ∗ memRegion (S + 0x201#64) 15 ∗ F :=
    Satisfies.of_eq h (by simp only [LrA, LrX]; ac_rfl)
  refine loc_join (Satisfies.mono (sepConj_mono (words_region' S [av, na]) (sepConj_mono
    (Entails.refl _) (sepConj_mono e18 (sepConj_mono e30 (Entails.refl _))))) h1)

end ChachaPolyPubfam.Open.PartG
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartG
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw ChachaPolyPubfam.Open.PartE VerifiedLibraries.Musl
variable {cpu : V2.Cpu} {ex : String → Option (State → State)}
/-! # Part G: `EVP_AEAD_CTX_openv`, after the method (index 139 on)

What the method returns for `cutG g tl rT` read as `openv`'s outcome: a failure (its error, or a
wrong tag) goes through index 172 (free, zero the outputs); a success adds the cut lengths into
`*out_total_bytes` (index 140) and frees the array (index 174). -/
/-- The method's outcome for the cut ghost, against `g`. -/
theorem mres_eq {env : LibEnv} {k : Kind} {x : CtxG} {g : VecG} {rT : Bool} {w0 : BitVec 32}
    (htl : x.tl ≤ (inputs g.vs).length) :
    MRes env k x (cutG g x.tl rT) w0 =
      match openErr k x.tl g.nonce.length x.tl ((inputs g.vs).length - x.tl) with
      | some e => ⌜w0 = 0#32⌝ ∗ iovecsPost (cutG g x.tl rT).vs ((cutG g x.tl rT).vs.map (·.o)) ∗
          libPushed repC env g.q e
      | none =>
        iovecsPost (cutG g x.tl rT).vs (cutLike (cutG g x.tl rT).vs
            (k.stream x.key g.nonce ((inputs g.vs).take ((inputs g.vs).length - x.tl)))) ∗
          if (k.tag x.key g.nonce (aadOf g.as) ((inputs g.vs).take ((inputs g.vs).length - x.tl))).take
              x.tl = (inputs g.vs).drop ((inputs g.vs).length - x.tl) then
            ⌜w0 = 1#32⌝ ∗ libState repC env g.q
          else ⌜w0 = 0#32⌝ ∗ libPushed repC env g.q eBadDecrypt := by
  unfold MRes
  rw [cutG_taglen g x.tl rT htl, cutG_inlen g x.tl rT htl, cutG_inputs]
  rfl

theorem fr_split (S : BitVec 64) :
    memRegion (S - 5424#64) 5424 ⊢ memRegion (S - 5424#64) 1168 ∗ memRegion (S - 4256#64) 4256 := by
  have := memRegion_split (S - 5424#64) 1168 4256 (by omega)
  rwa [show S - 5424#64 + BitVec.ofNat 64 1168 = S - 4256#64 by bv_omega] at this

/-- The memory of a failure after the method, rearranged for `ov_fail_tail`. -/
theorem shuffle_fail {m : Memory}
    {Cx Arr Av Ad Nc Tg Io Lib Wd Fr Le L70 L78 L200 L18 L20 Sv Lx ARR TB Iv Lp R Blk M80 M30 Tl F1 F2 :
      SepProp}
    (h : m ⊨ (Cx ∗ (Arr ∗ Av) ∗ Ad ∗ Nc ∗ Tg ∗ emp ∗ (Io ∗ Lib)) ∗ Wd ∗ Fr ∗ Le ∗
      ((L70 ∗ L78 ∗ L200 ∗ L18 ∗ L20) ∗ (Sv ∗ Lx ∗ ARR ∗ TB ∗ Iv ∗ Lp ∗ R)))
    (harr : Arr ∗ ARR ⊢ Blk ∗ M80) (htb : Tg ∗ TB ⊢ M30 ∗ Tl) (hfr : Fr ⊢ F1 ∗ F2) :
    m ⊨ L70 ∗ L200 ∗ Blk ∗ Lib ∗ F2 ∗ Le ∗
      (Sv ∗ (Wd ∗ L18 ∗ L20 ∗ L78 ∗ Lx ∗ M30 ∗ M80) ∗ F1 ∗ (Cx ∗ (Iv ∗ Av) ∗ Ad ∗ Nc) ∗ (Io ∗ Tl) ∗
        Lp ∗ R) := by
  have h1 : m ⊨ (Arr ∗ ARR) ∗ (Tg ∗ TB) ∗ Fr ∗ (Cx ∗ Av ∗ Ad ∗ Nc ∗ Io ∗ Lib ∗ Wd ∗ Le ∗ L70 ∗ L78 ∗
      L200 ∗ L18 ∗ L20 ∗ Sv ∗ Lx ∗ Iv ∗ Lp ∗ R) :=
    Satisfies.of_eq h (by rw [emp_sepConj]; ac_rfl)
  have h2 := Satisfies.mono (sepConj_mono harr (sepConj_mono htb (sepConj_mono hfr (Entails.refl _)))) h1
  exact Satisfies.of_eq h2 (by ac_rfl)

/-- The memory of a success after the method, rearranged for the count. -/
theorem shuffle_ok {m : Memory}
    {Cx Arr Av Ad Nc Tg Io Lib Wd Fr Le L70 L78 L200 L18 L20 Sv Lx ARR TB Iv Lp R : SepProp}
    (h : m ⊨ (Cx ∗ (Arr ∗ Av) ∗ Ad ∗ Nc ∗ Tg ∗ emp ∗ (Io ∗ Lib)) ∗ Wd ∗ Fr ∗ Le ∗
      ((L70 ∗ L78 ∗ L200 ∗ L18 ∗ L20) ∗ (Sv ∗ Lx ∗ ARR ∗ TB ∗ Iv ∗ Lp ∗ R))) :
    m ⊨ L70 ∗ L78 ∗ L200 ∗ Lp ∗
      (Arr ∗ (Cx ∗ Av ∗ Ad ∗ Nc ∗ Tg ∗ Io ∗ Lib ∗ Wd ∗ Fr ∗ Le ∗ L18 ∗ L20 ∗ Sv ∗ Lx ∗ ARR ∗ TB ∗ Iv ∗
        R)) :=
  Satisfies.of_eq h (by rw [emp_sepConj]; ac_rfl)

theorem shuffle_ok2 {m : Memory}
    {Cx Arr Av Ad Nc Tg Io Lib Wd Fr Le L70 L78 L200 L18 L20 Sv Lx ARR TB Iv Lp R Blk M80 M30 Tl : SepProp}
    (h : m ⊨ L70 ∗ L78 ∗ L200 ∗ Lp ∗
      (Arr ∗ (Cx ∗ Av ∗ Ad ∗ Nc ∗ Tg ∗ Io ∗ Lib ∗ Wd ∗ Fr ∗ Le ∗ L18 ∗ L20 ∗ Sv ∗ Lx ∗ ARR ∗ TB ∗ Iv ∗
        R)))
    (harr : Arr ∗ ARR ⊢ Blk ∗ M80) (htb : Tg ∗ TB ⊢ M30 ∗ Tl) :
    m ⊨ L70 ∗ L200 ∗ Blk ∗ Lib ∗ Fr ∗ Le ∗
      (Sv ∗ (Wd ∗ L18 ∗ L20 ∗ L78 ∗ Lx ∗ M30 ∗ M80) ∗ ((Cx ∗ (Iv ∗ Av) ∗ Ad ∗ Nc) ∗ (Io ∗ Tl) ∗ Lp) ∗
        R) := by
  have h1 : m ⊨ (Arr ∗ ARR) ∗ (Tg ∗ TB) ∗ (Cx ∗ Av ∗ Ad ∗ Nc ∗ Io ∗ Lib ∗ Wd ∗ Fr ∗ Le ∗ L70 ∗ L78 ∗
      L200 ∗ L18 ∗ L20 ∗ Sv ∗ Lx ∗ Iv ∗ Lp ∗ R) :=
    Satisfies.of_eq h (by ac_rfl)
  have h2 := Satisfies.mono (sepConj_mono harr (sepConj_mono htb (Entails.refl _))) h1
  exact Satisfies.of_eq h2 (by ac_rfl)

/-! # Part G: `EVP_AEAD_CTX_openv`, from the method's return (index 139) to the end -/
/-- The method's outputs on the cut iovecs. -/
theorem cut_ys (k : Kind) (x : CtxG) (g : VecG) (rT : Bool) (hvf : ∀ w ∈ g.vs, VF w)
    (hiof : ∀ w ∈ g.vs, IoF w) :
    (cutLike (cutG g x.tl rT).vs
      (k.stream x.key g.nonce ((inputs g.vs).take ((inputs g.vs).length - x.tl)))).length =
        g.vs.length ∧
      ∀ i (h1 : i < (cutLike (cutG g x.tl rT).vs
        (k.stream x.key g.nonce ((inputs g.vs).take ((inputs g.vs).length - x.tl)))).length)
        (h2 : i < (lsOf g x.tl).length),
        (cutLike (cutG g x.tl rT).vs
          (k.stream x.key g.nonce ((inputs g.vs).take ((inputs g.vs).length - x.tl))))[i].length =
          (lsOf g x.tl)[i] := by
  obtain ⟨a, b⟩ := cutLike_lens k x.key g.nonce (cutG g x.tl rT).vs (cutG_vf x.tl rT hvf)
  rw [cutG_inputs] at a b
  unfold keepOf at a b
  obtain ⟨hl1, hl⟩ := lsOf_facts g x.tl
  refine ⟨by rw [a, cutG_len], fun i h1 h2 => ?_⟩
  rw [b i h1 (by rw [cutG_len]; omega)]
  exact cutVs_o_len g.vs (lsOf g x.tl) (fun v hv => (hiof v hv).1) hl i _ h2

theorem shuffle_post {m : Memory} {Cx Iv Av Ad Nc Io Tl Lp Fr Lib Le R Y : SepProp}
    (h : m ⊨ ((Cx ∗ (Iv ∗ Av) ∗ Ad ∗ Nc) ∗ (Io ∗ Tl) ∗ Lp) ∗ Fr ∗ Lib ∗ Le ∗ R) (e : Io ∗ Tl ⊢ Y) :
    m ⊨ (Cx ∗ (Iv ∗ Av) ∗ Ad ∗ Nc) ∗ Fr ∗ Y ∗ Lp ∗ Lib ∗ Le ∗ R := by
  have h1 : m ⊨ (Io ∗ Tl) ∗ ((Cx ∗ (Iv ∗ Av) ∗ Ad ∗ Nc) ∗ Fr ∗ Lp ∗ Lib ∗ Le ∗ R) :=
    Satisfies.of_eq h (by ac_rfl)
  exact Satisfies.of_eq (sat_sep_mono h1 e) (by ac_rfl)

/-- From index 139 (the method's return) to the end. -/
theorem ov_mret {env : LibEnv} (hE : EnvOk cpu env ex) {k : Kind} {x : CtxG} {g : VecG} {rT : Bool}
    {s0 : State} {R : SepProp} {T ctx iv av np lenp arr p hc tag t6 : BitVec 64} {cb : BitVec 8}
    {n : Nat} {ARR TB : SepProp} {sw : State}
    (hT : T + 96#64 = s0.sp) (halT : T &&& 0b1111#64 = 0#64) (hsz : g.Sized)
    (hno : g.vs.any (fun w => decide (w.mode = .overlap)) = false)
    (hnoal : ∀ w ∈ g.vs, w.NoAlias) (hvf : ∀ w ∈ g.vs, VF w) (hiof : ∀ w ∈ g.vs, IoF w)
    (hn24 : 24 * g.vs.length < 2 ^ 64) (htl : x.tl ≤ (inputs g.vs).length) (htl64 : x.tl ≤ 64)
    (hlc : g.lenCell.length = 8)
    (e0 : s0.readReg64 .x0 = ctx) (e1 : s0.readReg64 .x1 = iv) (e3 : s0.readReg64 .x3 = lenp)
    (e4 : s0.readReg64 .x4 = np) (e6 : s0.readReg64 .x6 = av)
    (hsel : (if hc = 0#64 then cb.zeroExtend 64 else hc) = BitVec.ofNat 64 g.vs.length)
    (hbase : (if hc = 0#64 then T - 528#64 + 0x70#64 + 16#64 else p) = arr)
    (harr : bytesIn false arr ((cutG g x.tl rT).vs.flatMap (·.iovecBytes)) ∗ ARR ⊢
      (if p = 0#64 then SepProp.emp else opensslBlock env.A p n ∗ memRegion p n) ∗
        memRegion (T - 528#64 + 0x80#64) 384)
    (htb : bytesIn rT tag (cutG g x.tl rT).tagBuf ∗ TB ⊢
      memRegion (T - 528#64 + 0x30#64) x.tl ∗ tails g.vs (lsOf g x.tl))
    {s1 : State} {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    (hv0 : VK v s0.vregs.regs) (hrun : s1.status = .Running) (hC : (P env.pl ex).CodeLoaded m)
    (hw : sw.readReg32 .x0 = (r 0#5).truncate 32)
    (h19 : r 19#5 = lenp) (h20 : r 20#5 = BitVec.ofNat 64 g.vs.length) (h21 : r 21#5 = iv)
    (h24 : r 24#5 = BitVec.ofNat 64 (24 * g.vs.length))
    (h27 : r 27#5 = T - 528#64 + 0x70#64 + 16#64)
    (hm : m ⊨ MPost env k x (cutG g x.tl rT) (false, []) ctx arr av tag np sw ∗
      wordsAt (T - 528#64) [av, BitVec.ofNat 64 g.as.length] ∗ memRegion (T - 528#64 - 5424#64) 5424 ∗
      Lent env.pl ∗ (LocD (T - 528#64) p hc tag t6 cb ∗ (SavedO T s0.regs.regs ∗
        LrX (T - 528#64) x.tl ∗ ARR ∗ TB ∗ bytesIn g.roI iv (g.vs.flatMap (·.iovecBytes)) ∗
        (lenp ↦ₛ g.lenCell) ∗ R))) :
    Reach cpu (P env.pl ex) (St env.pl s1 8756 r (T - 528#64) ps m v)
      (Outcome env.pl (ovCoreSpec k cpu env) (x, g) R s0) := by
  have hP := placeable hE
  have halS : (T - 528#64) &&& 0b1111#64 = 0#64 := align_sub T 528 (by decide) (by decide) halT
  have hce := ov_eq (k := k) (x := x) hsz hno htl
  obtain ⟨hl1, hl⟩ := lsOf_facts g x.tl
  have hfr := fr_split (T - 528#64)
  unfold MPost at hm
  rw [hw, mres_eq htl] at hm
  rcases hoe : openErr k x.tl g.nonce.length x.tl ((inputs g.vs).length - x.tl) with _ | e
  · simp only [hoe] at hce hm
    by_cases ht : (k.tag x.key g.nonce (aadOf g.as)
        ((inputs g.vs).take ((inputs g.vs).length - x.tl))).take x.tl =
        (inputs g.vs).drop ((inputs g.vs).length - x.tl)
    · rw [if_pos ht] at hce hm
      obtain ⟨h1, hm2⟩ := pull_ok hm
      unfold arraysPre at hm2
      have hs := shuffle_ok hm2
      have hrd : Readable m arr ((cutG g x.tl rT).vs.flatMap (·.iovecBytes)) :=
        readable_of_bytesIn (sat_right (sat_right (sat_right (sat_right hs))))
      -- 139: cbz w0
      refine go hP hrun hC slO 139 _ (by rfl) (ex_cbz32 0#5 (by decide) 0x84#64) ?_
      rw [if_neg (by rw [h1]; decide), A4]
      have hLl : ((cutG g x.tl rT).vs.map (·.x.length)).length = g.vs.length := by
        rw [List.length_map, cutG_len]
      have hsum : ((cutG g x.tl rT).vs.map (·.x.length)).sum = (inputs g.vs).length - x.tl := by
        rw [← inputs_length, cutG_inlen g x.tl rT htl]; rfl
      refine ov_count hP hrun hC (L := (cutG g x.tl rT).vs.map (·.x.length)) halS hlc
        (by rw [hLl]; exact hn24) h19 h27 (by rw [hLl]; exact hsel) hbase ?_ hs ?_
      · intro i hi
        rw [List.length_map] at hi
        have := (iov_read hrd i hi).2.2
        simp only [List.getElem_map]
        exact this
      intro r' ps' m' hC' hm' h23 h22 kk
      rw [hsum] at hm'
      have hm3 := shuffle_ok2 hm' harr htb
      refine ov_ok_tail hE hT halT (loc_joinA htl64) ?_ hv0 hrun hC' h23 h22 hm3
      intro sf m1 h1' h'
      obtain ⟨y1, y2⟩ := cut_ys k x g rT hvf hiof
      refine ov_post_ok hce h1' e0 e1 e3 e4 e6 ?_
      have h'' := shuffle_post h' (Entails.trans
        (iov_join g.vs (lsOf g x.tl) _ hl1 y1 hiof hl y2)
        (Entails.of_eq (congrArg (iovecsPost g.vs) (openvOuts_join g.vs _ _))))
      exact Satisfies.of_eq h'' (by simp only [KeepO, arraysPre]; ac_rfl)
    · rw [if_neg ht] at hce hm
      obtain ⟨h0, hm2⟩ := pull_ok hm
      unfold arraysPre at hm2
      obtain ⟨y1, y2⟩ := cut_ys k x g rT hvf hiof
      refine go hP hrun hC slO 139 _ (by rfl) (ex_cbz32 0#5 (by decide) 0x84#64) ?_
      rw [if_pos h0, Abr env.pl 8756 8888 _ (by decide)]
      exact ov_fail_tail hE hT halT (Entails.refl _)
        (cut_join g.vs (lsOf g x.tl) _ hl1 y1 hiof hnoal hl y2) hvf hn24 hlc (loc_joinA htl64)
        (fun sf m1 h0' h' => ov_post_err hce h0' e0 e1 e3 e4 e6 h') hv0 hrun hC h19 h20 h21 h24
        (shuffle_fail hm2 harr htb hfr)
  · simp only [hoe] at hce hm
    obtain ⟨h0, hm2⟩ := pull_err hm
    unfold arraysPre at hm2
    refine go hP hrun hC slO 139 _ (by rfl) (ex_cbz32 0#5 (by decide) 0x84#64) ?_
    rw [if_pos h0, Abr env.pl 8756 8888 _ (by decide)]
    exact ov_fail_tail hE hT halT (Entails.refl _)
      (cut_join_o g.vs (lsOf g x.tl) hl1 hiof hnoal hl) hvf hn24 hlc (loc_joinA htl64)
      (fun sf m1 h0' h' => ov_post_err hce h0' e0 e1 e3 e4 e6 h') hv0 hrun hC h19 h20 h21 h24
      (shuffle_fail hm2 harr htb hfr)

end ChachaPolyPubfam.Open.PartG
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartG
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw ChachaPolyPubfam.Open.PartE VerifiedLibraries.Musl
/-! # Part G: `EVP_AEAD_CTX_openv`, the dispatch as a hypothesis

`DispOk … Lf`: `ov_disp`'s statement with the library state given to the method as
`Lf (libState …)`. `ov_disp` proves it for `Lf = within`; the heap path, where the state comes from
`OPENSSL_malloc`'s post without `within`, needs it for `Lf = id` (`PartG_OvSorry`). -/
/-- Indices 126–138 and the method call, the library state given as `Lf (libState …)`. -/
def DispOk (cpu : V2.Cpu) (env : LibEnv) (ex : String → Option (State → State)) (k : Kind)
    (Lf : SepProp → SepProp) : Prop :=
  ∀ (x : CtxG) (g : VecG) {s1 : State}, s1.status = .Running → ∀ {m : Memory},
    (P env.pl ex).CodeLoaded m →
    ∀ {r : BitVec 5 → BitVec 64} {S : BitVec 64} {ps : PState} {v : BitVec 5 → BitVec 128}
      {ctx arr av tag np p hc t6 : BitVec 64} {cb : BitVec 8} {G : SepProp} {Q : State → Prop},
    S &&& 0b1111#64 = 0#64 → (S - 5424#64).toNat + 5440 ≤ 2 ^ 48 → B.Bnd (Lent env.pl) → NoIn g →
    CtxOk env.pl k x.key x.tl x.c → (∀ v ∈ g.vs, v.NoAlias) → g.InsideShape → g.Sized →
    r 28#5 = ctx → r 23#5 = np → (r 22#5).toNat = g.nonce.length → r 25#5 = av →
    r 26#5 = BitVec.ofNat 64 g.as.length → r 27#5 = S + 0x70#64 + 16#64 →
    (if hc = 0#64 then S + 0x70#64 + 16#64 else p) = arr →
    (if hc = 0#64 then cb.zeroExtend 64 else hc).toNat = g.vs.length →
    t6.toNat = g.tagBuf.length →
    (m ⊨ MPreN x g ctx arr av tag np (Lf (libState repC env g.q)) ∗ LocD S p hc tag t6 cb ∗
      memRegion S 16 ∗ memRegion (S - 5424#64) 5424 ∗ Lent env.pl ∗ G) →
    (∀ RR : BitVec 5 → BitVec 64, K19 RR r → RR 30#5 = A env.pl 8756 →
      ∀ sf : State, Ret (P env.pl ex) RR S v sf →
      (sf.mem ⊨ MPost env k x g (false, []) ctx arr av tag np sf ∗
        wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗ memRegion (S - 5424#64) 5424 ∗ Lent env.pl ∗
        (LocD S p hc tag t6 cb ∗ G)) →
      Reach cpu (P env.pl ex) sf Q) →
    (g.q = none → MFails k x.key x.tl g →
      ∀ sf : State, sf.status = .OutOfMemory → (sf.mem ⊨ LocD S p hc tag t6 cb ∗ G) → Q sf) →
    Reach cpu (P env.pl ex) (St env.pl s1 8704 r S ps m v) Q

theorem ov_disp_ok {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}
    (hE : EnvOk cpu env ex) (k : Kind) : DispOk cpu env ex k (fun X => W X) := by
  intro x g s1 hrun m hC r S ps v ctx arr av tag np p hc t6 cb G Q hal hrng hbl hn hctx hnoal hsh hsz
    e28 e23 e22 e25 e26 e27 harr hcnt ht6 hm hk hoom
  exact ov_disp hE k x g hrun hC hal hrng hbl hn hctx hnoal hsh hsz e28 e23 e22 e25 e26 e27 harr hcnt
    ht6 hm hk hoom

/-! ## The callee area below the locals -/
theorem area_split1 (S : BitVec 64) :
    memRegion (S - 5424#64) 5424 ⊢ memRegion (S - 5424#64) 1056 ∗ memRegion (S - 4368#64) 4368 := by
  have := memRegion_split (S - 5424#64) 1056 4368 (by omega)
  rwa [show S - 5424#64 + BitVec.ofNat 64 1056 = S - 4368#64 by bv_omega] at this

theorem area_split2 (S : BitVec 64) :
    memRegion (S - 4368#64) 4368 ⊢ memRegion (S - 4368#64) 192 ∗ memRegion (S - 4176#64) 4176 := by
  have := memRegion_split (S - 4368#64) 192 4176 (by omega)
  rwa [show S - 4368#64 + BitVec.ofNat 64 192 = S - 4176#64 by bv_omega] at this

theorem area_merge (S : BitVec 64) :
    memRegion (S - 5424#64) 1056 ∗ memRegion (S - 4368#64) 192 ∗ memRegion (S - 4176#64) 4176 ⊢
      memRegion (S - 5424#64) 5424 := by
  refine Entails.trans (mrg_ent (by bv_omega) (by omega) (by omega)) ?_
  exact memRegion_merge _ _ (1056 + 192) 4176 (by bv_omega) (by omega) (by omega)

/-- The frame's 528 bytes of locals, split. -/
theorem loc_split (S : BitVec 64) :
    memRegion S 528 ⊢ memRegion S 16 ∗ memRegion (S + 0x10#64) 8 ∗ memRegion (S + 0x18#64) 24 ∗
      memRegion (S + 0x30#64) 64 ∗ memRegion (S + 0x70#64) 16 ∗ memRegion (S + 0x70#64 + 16#64) 384 ∗
      memRegion (S + 0x200#64) 1 ∗ memRegion (S + 0x201#64) 15 := by
  have s1 := memRegion_split S 16 512 (by omega)
  have s2 := memRegion_split (S + 0x10#64) 8 504 (by omega)
  have s3 := memRegion_split (S + 0x18#64) 24 480 (by omega)
  have s4 := memRegion_split (S + 0x30#64) 64 416 (by omega)
  have s5 := memRegion_split (S + 0x70#64) 16 400 (by omega)
  have s6 := memRegion_split (S + 0x70#64 + 16#64) 384 16 (by omega)
  have s7 := memRegion_split (S + 0x200#64) 1 15 (by omega)
  rw [show S + BitVec.ofNat 64 16 = S + 0x10#64 by bv_omega] at s1
  rw [show S + 0x10#64 + BitVec.ofNat 64 8 = S + 0x18#64 by bv_omega] at s2
  rw [show S + 0x18#64 + BitVec.ofNat 64 24 = S + 0x30#64 by bv_omega] at s3
  rw [show S + 0x30#64 + BitVec.ofNat 64 64 = S + 0x70#64 by bv_omega] at s4
  rw [show S + 0x70#64 + BitVec.ofNat 64 16 = S + 0x70#64 + 16#64 by bv_omega] at s5
  rw [show S + 0x70#64 + 16#64 + BitVec.ofNat 64 384 = S + 0x200#64 by bv_omega] at s6
  rw [show S + 0x200#64 + BitVec.ofNat 64 1 = S + 0x201#64 by bv_omega] at s7
  exact Entails.trans s1 (sepConj_mono (Entails.refl _) (Entails.trans s2 (sepConj_mono
    (Entails.refl _) (Entails.trans s3 (sepConj_mono (Entails.refl _) (Entails.trans s4
    (sepConj_mono (Entails.refl _) (Entails.trans s5 (sepConj_mono (Entails.refl _)
    (Entails.trans s6 (sepConj_mono (Entails.refl _) s7)))))))))))

/-! # Part G: `EVP_AEAD_CTX_openv`, the memory moves of the run after the copy

Rearrangements over abstract clauses, instantiated in `ov_after_copy`. -/
theorem pick_ctx {m : Memory}
    {L70 L78 L200 Arr Seg M30 M18 M4176 Le M16 M10 M201 A1 A2 ARR Lb Sv Cx Z : SepProp}
    (h : m ⊨ L70 ∗ L78 ∗ L200 ∗ Arr ∗ Seg ∗ M30 ∗ M18 ∗ M4176 ∗ Le ∗
      (M16 ∗ M10 ∗ M201 ∗ A1 ∗ A2 ∗ ARR ∗ Lb ∗ Sv ∗ Cx ∗ Z)) :
    m ⊨ Cx ∗ (L70 ∗ L78 ∗ L200 ∗ Arr ∗ Seg ∗ M30 ∗ M18 ∗ M4176 ∗ Le ∗
      (M16 ∗ M10 ∗ M201 ∗ A1 ∗ A2 ∗ ARR ∗ Lb ∗ Sv ∗ Z)) :=
  Satisfies.of_eq h (by ac_rfl)

/-- Too few input bytes: for `CIPHER_R_BAD_DECRYPT`. -/
theorem shuffle_short {m : Memory}
    {L70 L78 L200 MA Seg M18 M30 M4176 Le M16 M10 M201 A1 A2 ARR Lb Sv Cx Av Iv Outs Ad Nc Lp R Lib
      F1 F2 : SepProp}
    (h : m ⊨ L70 ∗ L78 ∗ L200 ∗ MA ∗ Seg ∗ M18 ∗ M30 ∗ M4176 ∗ (Le ∗
      (M16 ∗ M10 ∗ M201 ∗ A1 ∗ A2 ∗ ARR ∗ Lb ∗ Sv ∗ Cx ∗ Av ∗ Iv ∗ Outs ∗ Ad ∗ Nc ∗ Lp ∗ R)))
    (hlb : Lb ⊢ Lib) (har : A1 ∗ A2 ∗ M4176 ⊢ F1 ∗ F2) :
    m ⊨ Lib ∗ F2 ∗ Le ∗ (L70 ∗ L78 ∗ L200 ∗ MA ∗ ARR ∗ Seg ∗ M18 ∗ M30 ∗ M16 ∗ M10 ∗ M201 ∗ F1 ∗ Sv ∗
      Cx ∗ Av ∗ Iv ∗ Outs ∗ Ad ∗ Nc ∗ Lp ∗ R) := by
  have h1 : m ⊨ Lb ∗ (A1 ∗ A2 ∗ M4176) ∗ (Le ∗ L70 ∗ L78 ∗ L200 ∗ MA ∗ ARR ∗ Seg ∗ M18 ∗ M30 ∗ M16 ∗
      M10 ∗ M201 ∗ Sv ∗ Cx ∗ Av ∗ Iv ∗ Outs ∗ Ad ∗ Nc ∗ Lp ∗ R) := Satisfies.of_eq h (by ac_rfl)
  have h2 := Satisfies.mono (sepConj_mono hlb (sepConj_mono har (Entails.refl _))) h1
  exact Satisfies.of_eq h2 (by ac_rfl)

theorem shuffle_short2 {m : Memory}
    {Pu F2 Le L70 L78 L200 MA ARR Seg M18 M30 M16 M10 M201 F1 Sv Cx Av Iv Outs Ad Nc Lp R Blk M80 :
      SepProp}
    (h : m ⊨ Pu ∗ F2 ∗ Le ∗ (L70 ∗ L78 ∗ L200 ∗ MA ∗ ARR ∗ Seg ∗ M18 ∗ M30 ∗ M16 ∗ M10 ∗ M201 ∗ F1 ∗ Sv ∗
      Cx ∗ Av ∗ Iv ∗ Outs ∗ Ad ∗ Nc ∗ Lp ∗ R))
    (hA : MA ∗ ARR ⊢ Blk ∗ M80) :
    m ⊨ L70 ∗ L200 ∗ Blk ∗ Pu ∗ F2 ∗ Le ∗ (Sv ∗ (M16 ∗ M10 ∗ M18 ∗ M30 ∗ L78 ∗ M80 ∗ M201) ∗ F1 ∗
      (Cx ∗ (Iv ∗ Av) ∗ Ad ∗ Nc) ∗ (Seg ∗ Outs) ∗ Lp ∗ R) := by
  have h1 : m ⊨ (MA ∗ ARR) ∗ (Pu ∗ F2 ∗ Le ∗ L70 ∗ L78 ∗ L200 ∗ Seg ∗ M18 ∗ M30 ∗ M16 ∗ M10 ∗ M201 ∗ F1 ∗
      Sv ∗ Cx ∗ Av ∗ Iv ∗ Outs ∗ Ad ∗ Nc ∗ Lp ∗ R) := Satisfies.of_eq h (by ac_rfl)
  have h2 := Satisfies.mono (sepConj_mono hA (Entails.refl _)) h1
  exact Satisfies.of_eq h2 (by ac_rfl)

/-- Enough input bytes: the clauses of the method, but the tag. -/
theorem shuffle_long1 {m : Memory}
    {L70 L78 L200 ArrC Seg T18 T20 T28 T29 TagM M30r M4176 Le M16 M10 M201 A1 A2 ARR Lb Sv Cx Av Iv
      Outs Ad Nc Lp R WI WT WA Fr : SepProp}
    (h : m ⊨ L70 ∗ L78 ∗ L200 ∗ ArrC ∗ Seg ∗ T18 ∗ T20 ∗ T28 ∗ T29 ∗ TagM ∗ M30r ∗ M4176 ∗ (Le ∗
      (M16 ∗ M10 ∗ M201 ∗ A1 ∗ A2 ∗ ARR ∗ Lb ∗ Sv ∗ Cx ∗ Av ∗ Iv ∗ Outs ∗ Ad ∗ Nc ∗ Lp ∗ R)))
    (eSeg : Seg ∗ Outs ⊢ WI ∗ WT) (eArr : ArrC ∗ Av ⊢ WA) (eAr : A1 ∗ A2 ∗ M4176 ⊢ Fr) :
    m ⊨ TagM ∗ WT ∗ ((Cx ∗ WA ∗ WI ∗ Ad ∗ Nc ∗ Lb) ∗ (L70 ∗ L78 ∗ L200 ∗ T18 ∗ T20) ∗ M16 ∗ Fr ∗ Le ∗
      (Sv ∗ (M10 ∗ T28 ∗ T29 ∗ M30r ∗ M201) ∗ ARR ∗ Iv ∗ Lp ∗ R)) := by
  have h1 : m ⊨ (Seg ∗ Outs) ∗ (ArrC ∗ Av) ∗ (A1 ∗ A2 ∗ M4176) ∗ (L70 ∗ L78 ∗ L200 ∗ T18 ∗ T20 ∗ T28 ∗
      T29 ∗ TagM ∗ M30r ∗ Le ∗ M16 ∗ M10 ∗ M201 ∗ ARR ∗ Lb ∗ Sv ∗ Cx ∗ Iv ∗ Ad ∗ Nc ∗ Lp ∗ R) :=
    Satisfies.of_eq h (by ac_rfl)
  have h2 := Satisfies.mono (sepConj_mono eSeg (sepConj_mono eArr (sepConj_mono eAr
    (Entails.refl _)))) h1
  exact Satisfies.of_eq h2 (by ac_rfl)

theorem shuffle_long2 {m : Memory}
    {WTag TB Cx WA WI Ad Nc Lb LD M16 Fr Le Sv LX ARR Iv Lp R : SepProp}
    (h : m ⊨ WTag ∗ TB ∗ ((Cx ∗ WA ∗ WI ∗ Ad ∗ Nc ∗ Lb) ∗ LD ∗ M16 ∗ Fr ∗ Le ∗
      (Sv ∗ LX ∗ ARR ∗ Iv ∗ Lp ∗ R))) :
    m ⊨ (Cx ∗ WA ∗ WI ∗ Ad ∗ WTag ∗ Nc ∗ Lb) ∗ LD ∗ M16 ∗ Fr ∗ Le ∗
      (Sv ∗ LX ∗ ARR ∗ TB ∗ Iv ∗ Lp ∗ R) :=
  Satisfies.of_eq h (by ac_rfl)

/-! # Part G: `EVP_AEAD_CTX_openv`, from a successful copy (index 110) to the end

`GetAndRemoveSuffix`; too few input bytes push `CIPHER_R_BAD_DECRYPT`; else the method on the cut
ghost `cutG g tl rT` (`DispOk`), then `ov_mret`. The array is at `arr` (inline or heap), `ARR`
the rest of its storage, `Lf (libState …)` the library state as the copy leaves it. -/
theorem readReg32_x0' (s : State) : s.readReg32 .x0 = (s.regs.regs 0#5).truncate 32 := by
  simp only [State.readReg32]; rfl

/-- The pieces of `openv`'s precondition the final post keeps. -/
theorem keep_of {x : CtxG} {g : VecG} {ctx iv av np : BitVec 64} :
    W (bytesIn x.ro ctx x.c) ∗ (bytesIn g.roI iv (g.vs.flatMap (·.iovecBytes)) ∗
      W (bytesIn g.roA av (g.as.flatMap (·.ivecBytes)))) ∗ W (aadPost g.as) ∗
      W (argPost g.nonceAt np g.nonce) ⊢ KeepO x g ctx iv av np := by
  unfold KeepO arraysPre
  exact sepConj_mono (ChachaPolyPubfam.Arm.within_elim _) (sepConj_mono (sepConj_mono (Entails.refl _)
    (ChachaPolyPubfam.Arm.within_elim _)) (sepConj_mono (ChachaPolyPubfam.Arm.within_elim _)
    (ChachaPolyPubfam.Arm.within_elim _)))

theorem io_of {g : VecG} (hiof : ∀ w ∈ g.vs, IoF w) :
    CutL (segIn (g.vs.map segOf) ∗ W (outsP g.vs)) (outRegions g.vs)
      (iovecsPost g.vs (zerosLike g.vs)) :=
  CutL.mono (Entails.trans (sepConj_mono (Entails.refl _) (ChachaPolyPubfam.Arm.within_elim _))
    (Entails.of_eq (iovecsPre_split g.vs hiof).symm)) (cut_iovecsPre g.vs) (Entails.refl _)

theorem ov_after_copy {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}
    (hE : EnvOk cpu env ex) {k : Kind} {Lf : SepProp → SepProp} (hD : DispOk cpu env ex k Lf)
    (hLf : ∀ X, Lf X ⊢ X) {x : CtxG} {g : VecG} {s0 : State} {R : SepProp}
    {T ctx iv av np lenp p hc arr : BitVec 64} {cb : BitVec 8} {ARR : SepProp}
    (hT : T + 96#64 = s0.sp) (halT : T &&& 0b1111#64 = 0#64)
    (hrngF : (T - 528#64 - 5424#64).toNat + 6048 ≤ 2 ^ 48) (hbl : B.Bnd (Lent env.pl))
    (hn : NoIn g) (hctx : CtxOk env.pl k x.key x.tl x.c) (hsz : g.Sized)
    (hno : g.vs.any (fun w => decide (w.mode = .overlap)) = false)
    (hnoal : ∀ w ∈ g.vs, w.NoAlias) (hvf : ∀ w ∈ g.vs, VF w) (hiof : ∀ w ∈ g.vs, IoF w)
    (hsr : SegR (g.vs.map segOf)) (hn24 : 24 * g.vs.length < 2 ^ 64) (hlc : g.lenCell.length = 8)
    (e0 : s0.readReg64 .x0 = ctx) (e1 : s0.readReg64 .x1 = iv) (e3 : s0.readReg64 .x3 = lenp)
    (e4 : s0.readReg64 .x4 = np) (e6 : s0.readReg64 .x6 = av)
    (hsel : (if hc = 0#64 then cb.zeroExtend 64 else hc) = BitVec.ofNat 64 g.vs.length)
    (hbase : (if hc = 0#64 then T - 528#64 + 0x70#64 + 16#64 else p) = arr)
    (hA : memRegion arr (24 * g.vs.length) ∗ ARR ⊢
      (if p = 0#64 then SepProp.emp else
        opensslBlock env.A p (24 * g.vs.length) ∗ memRegion p (24 * g.vs.length)) ∗
        memRegion (T - 528#64 + 0x80#64) 384)
    (hrA : 0 < g.vs.length → UserSpace.Range arr (24 * g.vs.length))
    {s1 : State} {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    (hv0 : VK v s0.vregs.regs) (hrun : s1.status = .Running) (hC : (P env.pl ex).CodeLoaded m)
    (hw0 : (r 0#5).getLsbD 0 = true)
    (h19 : r 19#5 = lenp) (h20 : r 20#5 = BitVec.ofNat 64 g.vs.length) (h21 : r 21#5 = iv)
    (h24 : r 24#5 = BitVec.ofNat 64 (24 * g.vs.length)) (h28 : r 28#5 = ctx) (h23 : r 23#5 = np)
    (h22 : (r 22#5).toNat = g.nonce.length) (h25 : r 25#5 = av)
    (h26 : r 26#5 = BitVec.ofNat 64 g.as.length)
    (hm : m ⊨ ((T - 528#64 + 0x70#64) ↦₆₄ p) ∗ ((T - 528#64 + 0x70#64 + 8#64) ↦₆₄ hc) ∗
      ((T - 528#64 + 0x200#64) ↦ₛ [cb]) ∗
      (arr ↦ₛ recs (g.vs.map segOf) (lensOf (g.vs.map segOf))) ∗ segIn (g.vs.map segOf) ∗
      memRegion (T - 528#64 + 0x30#64) 64 ∗ memRegion (T - 528#64 + 0x18#64) 24 ∗
      memRegion (T - 528#64 - 4176#64) 4176 ∗ Lent env.pl ∗
      (memRegion (T - 528#64) 16 ∗ memRegion (T - 528#64 + 0x10#64) 8 ∗
        memRegion (T - 528#64 + 0x201#64) 15 ∗ memRegion (T - 528#64 - 5424#64) 1056 ∗
        memRegion (T - 528#64 - 4368#64) 192 ∗ ARR ∗ Lf (libState repC env g.q) ∗
        SavedO T s0.regs.regs ∗ W (bytesIn x.ro ctx x.c) ∗
        W (bytesIn g.roA av (g.as.flatMap (·.ivecBytes))) ∗
        bytesIn g.roI iv (g.vs.flatMap (·.iovecBytes)) ∗ W (outsP g.vs) ∗ W (aadPost g.as) ∗
        W (argPost g.nonceAt np g.nonce) ∗ (lenp ↦ₛ g.lenCell) ∗ R)) :
    Reach cpu (P env.pl ex) (St env.pl s1 8640 r (T - 528#64) ps m v)
      (Outcome env.pl (ovCoreSpec k cpu env) (x, g) R s0) := by
  have halS : (T - 528#64) &&& 0b1111#64 = 0#64 := align_sub T 528 (by decide) (by decide) halT
  have hctx' := hctx
  obtain ⟨hlen0, -, -, -, htlb, htl1, htl16⟩ := hctx'
  have hlen : x.c.length = 576 := hlen0
  have htlc : x.c[568]'(by omega) = BitVec.ofNat 8 x.tl := by
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at htlb
  have hrc : Readable m ctx x.c := readable_of_bytesIn (B.unwithin (pick_ctx hm))
  obtain ⟨hl1, hl⟩ := lsOf_facts g x.tl
  have hes : (g.vs.map segOf).length = g.vs.length := List.length_map _
  have hsg : (segAll (g.vs.map segOf)).length < 2 ^ 64 := by rw [segAll_segOf]; exact hsz.1
  refine ov_suf hE hrun hC halS hw0 h28 hrc hlen htlc htl1 htl16 hbase (by rw [hes]; exact hsel) hsg
    (by rw [hes]; exact hn24) hm ?_ ?_
  · -- too few input bytes
    intro hs s2 r' ps' m' v' hr2 hC2 hm2 kr vk
    rw [segAll_segOf] at hs
    have hce : ctxOpenvErr k x g = some eBadDecrypt := ov_short hsz hno hs
    unfold SufShort at hm2
    rw [hes] at hm2
    have hm3 := shuffle_short hm2 (hLf _) (Entails.trans (area_merge _) (fr_split _))
    refine ov_bad_err hE g.q hr2 hC2 halS hm3 ?_ ?_
    · intro s3 r3 ps3 m3 v3 hr3 hC3 hm4 kr3 vk3
      have hm5 := shuffle_short2 hm4 hA
      have kk : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → j ≠ 27#5 → r3 j = r j :=
        fun j a b n27 => by rw [kr3 j a b, kr j a b, upd_ne _ _ n27]
      exact ov_fail_tail hE hT halT keep_of (io_of hiof) hvf hn24 hlc (loc_joinB (S := T - 528#64))
        (fun sf m1 h0 h' => ov_post_err hce h0 e0 e1 e3 e4 e6 h') (VK.trans vk3 (VK.trans vk hv0))
        hr3 hC3 (by rw [kk 19#5 (by decide) (by decide) (by decide), h19])
        (by rw [kk 20#5 (by decide) (by decide) (by decide), h20])
        (by rw [kk 21#5 (by decide) (by decide) (by decide), h21])
        (by rw [kk 24#5 (by decide) (by decide) (by decide), h24]) hm5
    · intro hq sf hs' hG
      refine ov_oom (Or.inr ⟨hq, by rw [hce]; rfl⟩) hs' ?_
      repeat' replace hG := sat_right hG
      exact hG
  · -- the method
    intro hs s2 r' ps' m' v' hr2 hC2 hm2 kr vk
    rw [segAll_segOf] at hs
    unfold SufLong at hm2
    rw [segAll_segOf, lensOf_segOf] at hm2
    have er : recs (g.vs.map segOf) (cutLens (g.vs.map (·.x.length)) ((inputs g.vs).length - x.tl)) =
        (cutVs g.vs (lsOf g x.tl)).flatMap (·.iovecBytes) := recs_cut g.vs (lsOf g x.tl) hl1 hl
    rw [er] at hm2
    have hcl : ((cutVs g.vs (lsOf g x.tl)).flatMap (·.iovecBytes)).length = 24 * g.vs.length := by
      rw [flat_len _ 24 iovecBytes_len, cutVs_length _ _ hl1]
    have eSeg : segIn (g.vs.map segOf) ∗ W (outsP g.vs) ⊢
        W (iovecsPre (cutVs g.vs (lsOf g x.tl))) ∗ W (tails g.vs (lsOf g x.tl)) :=
      Entails.trans (sepConj_mono (wbnd (Bnd_segIn _ hsr)) (Entails.refl _))
        (Entails.trans (ChachaPolyPubfam.Arm.within_merge _ _)
        (Entails.trans (ChachaPolyPubfam.Arm.within_mono
          (Entails.of_eq (iov_cut g.vs (lsOf g x.tl) hl1 hiof hl)))
        (ChachaPolyPubfam.Arm.within_split _ _)))
    have eArr : (arr ↦ₛ (cutVs g.vs (lsOf g x.tl)).flatMap (·.iovecBytes)) ∗
        W (bytesIn g.roA av (g.as.flatMap (·.ivecBytes))) ⊢
        W (arraysPre false g.roA arr av (cutVs g.vs (lsOf g x.tl)) g.as) :=
      Entails.trans (sepConj_mono (wbnd (B.Bnd_bytes' _ _ (fun h0 => by
        rw [hcl] at h0 ⊢; exact hrA (by omega)))) (Entails.refl _))
        (ChachaPolyPubfam.Arm.within_merge _ _)
    have hm3 := shuffle_long1 hm2 eSeg eArr (area_merge _)
    have hr30 : UserSpace.Range (T - 528#64 + 0x30#64) x.tl := by
      unfold UserSpace.Range
      have : (T - 528#64 + 0x30#64).toNat = (T - 528#64 - 5424#64).toNat + 5472 := by
        rw [show T - 528#64 + 0x30#64 = T - 528#64 - 5424#64 + BitVec.ofNat 64 5472 by bv_omega,
          BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      omega
    obtain ⟨rT, TB, hm4, htb⟩ := tag_split hr30 hs hm3
    have hm5 := shuffle_long2 hm4
    have kk : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → j ≠ 27#5 → r' j = r j :=
      fun j a b n27 => by rw [kr j a b, upd_ne _ _ n27]
    have e27 : r' 27#5 = T - 528#64 + 0x70#64 + 16#64 := by
      rw [kr 27#5 (by decide) (by decide)]; simp [upd]
    refine hD x (cutG g x.tl rT) hr2 hC2 halS (by omega) hbl (cutG_noIn x.tl rT hn) hctx
      (cutG_noal x.tl rT hnoal) (cutG_shape x.tl rT hn) (cutG_sized x.tl rT hsz)
      (by rw [kk 28#5 (by decide) (by decide) (by decide), h28])
      (by rw [kk 23#5 (by decide) (by decide) (by decide), h23])
      (by rw [kk 22#5 (by decide) (by decide) (by decide), h22]; rfl)
      (by rw [kk 25#5 (by decide) (by decide) (by decide), h25])
      (by rw [kk 26#5 (by decide) (by decide) (by decide), h26]; rfl) e27 hbase
      (by rw [hsel, cutG_len, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
      (by rw [cutG_taglen g x.tl rT hs, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]) hm5 ?_ ?_
    · intro RR hkeep h30 sf hret hpost
      refine Reach.congr (mkS_of_ret hret h30) ?_
      have q : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → j ≠ 27#5 → sf.regs.regs j = r j :=
        fun j a b n27 => (hret.kept j a b).trans ((hkeep j a b).trans (kk j a b n27))
      have harr : bytesIn false arr ((cutG g x.tl rT).vs.flatMap (·.iovecBytes)) ∗ ARR ⊢
          (if p = 0#64 then SepProp.emp else
            opensslBlock env.A p (24 * g.vs.length) ∗ memRegion p (24 * g.vs.length)) ∗
            memRegion (T - 528#64 + 0x80#64) 384 := by
        refine Entails.trans (sepConj_mono ?_ (Entails.refl _)) hA
        have := bytes_entails_memRegion arr ((cutVs g.vs (lsOf g x.tl)).flatMap (·.iovecBytes))
        rw [hcl] at this
        exact this
      exact ov_mret hE hT halT hsz hno hnoal hvf hiof hn24 hs (by omega) hlc e0 e1 e3 e4 e6 hsel hbase
        harr htb (VK.trans (VK.of_ret hret) (VK.trans vk hv0)) hret.running hret.code
        (readReg32_x0' sf)
        (by rw [q 19#5 (by decide) (by decide) (by decide), h19])
        (by rw [q 20#5 (by decide) (by decide) (by decide), h20])
        (by rw [q 21#5 (by decide) (by decide) (by decide), h21])
        (by rw [q 24#5 (by decide) (by decide) (by decide), h24])
        (by rw [(hret.kept 27#5 (by decide) (by decide)).trans (hkeep 27#5 (by decide) (by decide)),
          e27]) hpost
    · intro hq hf sf hs' hG
      refine ov_oom (Or.inr ⟨hq, cutG_err hsz hno hs hf⟩) hs' ?_
      repeat' replace hG := sat_right hG
      exact hG

/-! # Part G: `EVP_AEAD_CTX_openv`, the memory moves of the run up to the copy

Rearrangements over abstract clauses, instantiated in `ov_run`. -/
/-- An error before the copy. -/
theorem shuffle_err {m : Memory} {Sv M528 M5424 Cx WAr WIo Ad Lp Nc WLib Le R Lib F1 F2 : SepProp}
    (h : m ⊨ Sv ∗ M528 ∗ M5424 ∗ Cx ∗ WAr ∗ WIo ∗ Ad ∗ Lp ∗ Nc ∗ WLib ∗ Le ∗ R)
    (eLib : WLib ⊢ Lib) (eA : M5424 ⊢ F1 ∗ F2) :
    m ⊨ Lib ∗ F2 ∗ Le ∗ (Sv ∗ M528 ∗ F1 ∗ (Cx ∗ WAr ∗ Ad ∗ Nc) ∗ WIo ∗ Lp ∗ R) := by
  have h1 : m ⊨ WLib ∗ M5424 ∗ (Sv ∗ M528 ∗ Cx ∗ WAr ∗ WIo ∗ Ad ∗ Lp ∗ Nc ∗ Le ∗ R) :=
    Satisfies.of_eq h (by ac_rfl)
  have h2 := Satisfies.mono (sepConj_mono eLib (sepConj_mono eA (Entails.refl _))) h1
  exact Satisfies.of_eq h2 (by ac_rfl)

/-- Into the copy. -/
theorem shuffle_c0 {m : Memory}
    {Sv M528 M5424 Cx WAr WIo Ad Lp Nc WLib Le R L0 L10 L18 L30 L70 L80 L200 L201 A1 A2 Iv Av LibIf
      LibW : SepProp}
    (h : m ⊨ Sv ∗ M528 ∗ M5424 ∗ Cx ∗ WAr ∗ WIo ∗ Ad ∗ Lp ∗ Nc ∗ WLib ∗ Le ∗ R)
    (e1 : M528 ⊢ L0 ∗ L10 ∗ L18 ∗ L30 ∗ L70 ∗ L80 ∗ L200 ∗ L201) (e2 : M5424 ⊢ A1 ∗ A2)
    (e3 : WAr ⊢ Iv ∗ Av) (e4 : WLib ⊢ LibIf ∗ LibW) :
    m ⊨ L70 ∗ L80 ∗ L200 ∗ Iv ∗ LibIf ∗ A2 ∗ Le ∗
      (L0 ∗ L10 ∗ L18 ∗ L30 ∗ L201 ∗ A1 ∗ LibW ∗ Sv ∗ Cx ∗ Av ∗ WIo ∗ Ad ∗ Nc ∗ Lp ∗ R) := by
  have h1 : m ⊨ M528 ∗ M5424 ∗ WAr ∗ WLib ∗ (Sv ∗ Cx ∗ WIo ∗ Ad ∗ Lp ∗ Nc ∗ Le ∗ R) :=
    Satisfies.of_eq h (by ac_rfl)
  have h2 := Satisfies.mono (sepConj_mono e1 (sepConj_mono e2 (sepConj_mono e3 (sepConj_mono e4
    (Entails.refl _))))) h1
  exact Satisfies.of_eq h2 (by ac_rfl)

/-- The copy's destination and the iovec array side by side. -/
theorem pick_apart {m : Memory} {A B C D E : SepProp} (h : m ⊨ A ∗ B ∗ C ∗ D ∗ E) :
    m ⊨ D ∗ B ∗ (A ∗ C ∗ E) :=
  Satisfies.of_eq h (by ac_rfl)

/-- Out of the inline copy. -/
theorem shuffle_inl {m : Memory} {w : Prop}
    {Iv C70 C78 ArrB ARR C200 A2 Le L0 L10 L18 L30 L201 A1 LibW Sv Cx Av WIo Ad Nc Lp R A3 A4 Seg Outs
      ArrB' C200' : SepProp}
    (h : m ⊨ (Iv ∗ (⌜w⌝ ∗ C70 ∗ C78 ∗ ArrB ∗ ARR ∗ C200)) ∗ A2 ∗ Le ∗
      (L0 ∗ L10 ∗ L18 ∗ L30 ∗ L201 ∗ A1 ∗ LibW ∗ Sv ∗ Cx ∗ Av ∗ WIo ∗ Ad ∗ Nc ∗ Lp ∗ R))
    (eA : A2 ⊢ A3 ∗ A4) (eIo : WIo ⊢ Seg ∗ Outs) (eB : ArrB ⊢ ArrB') (e200 : C200 ⊢ C200') :
    w ∧ m ⊨ C70 ∗ C78 ∗ C200' ∗ ArrB' ∗ Seg ∗ L30 ∗ L18 ∗ A4 ∗ Le ∗
      (L0 ∗ L10 ∗ L201 ∗ A1 ∗ A3 ∗ ARR ∗ LibW ∗ Sv ∗ Cx ∗ Av ∗ Iv ∗ Outs ∗ Ad ∗ Nc ∗ Lp ∗ R) := by
  have h0 : m ⊨ ⌜w⌝ ∗ (A2 ∗ WIo ∗ ArrB ∗ C200 ∗ (Iv ∗ C70 ∗ C78 ∗ ARR ∗ Le ∗ L0 ∗ L10 ∗ L18 ∗ L30 ∗
      L201 ∗ A1 ∗ LibW ∗ Sv ∗ Cx ∗ Av ∗ Ad ∗ Nc ∗ Lp ∗ R)) := Satisfies.of_eq h (by ac_rfl)
  obtain ⟨hw, h1⟩ := sat_pure_sep.mp h0
  refine ⟨hw, ?_⟩
  have h2 := Satisfies.mono (sepConj_mono eA (sepConj_mono eIo (sepConj_mono eB (sepConj_mono e200
    (Entails.refl _))))) h1
  exact Satisfies.of_eq h2 (by ac_rfl)

/-- The existential of the heap copy. -/
theorem pull_ex3 {m : Memory} {α : Type} {P : α → SepProp} {A B C F : SepProp}
    (h : m ⊨ (A ∗ (B ∗ C ∗ ∃∗ x, P x)) ∗ F) : ∃ x, m ⊨ (A ∗ (B ∗ C ∗ P x)) ∗ F := by
  have h1 : m ⊨ (∃∗ x, P x) ∗ (A ∗ B ∗ C ∗ F) := Satisfies.of_eq h (by ac_rfl)
  rw [sepExists_sepConj, sat_sepExists] at h1
  obtain ⟨x, h2⟩ := h1
  exact ⟨x, Satisfies.of_eq h2 (by ac_rfl)⟩

/-- The heap copy's allocation failed. -/
theorem shuffle_mf {m : Memory} {w : Prop}
    {Iv M80 C200 C70 C78 Pu A2 Le L0 L10 L18 L30 L201 A1 LibW Sv Cx Av WIo Ad Nc Lp R F1 F2 C200' M80'
      Blk : SepProp}
    (h : m ⊨ (Iv ∗ (M80 ∗ C200 ∗ (C70 ∗ (⌜w⌝ ∗ C78 ∗ Pu)))) ∗ A2 ∗ Le ∗
      (L0 ∗ L10 ∗ L18 ∗ L30 ∗ L201 ∗ A1 ∗ LibW ∗ Sv ∗ Cx ∗ Av ∗ WIo ∗ Ad ∗ Nc ∗ Lp ∗ R))
    (hLW : LibW = emp) (hB : Blk = emp) (eA : A1 ∗ A2 ⊢ F1 ∗ F2) (e200 : C200 ⊢ C200')
    (e80 : M80 ⊢ M80') :
    w ∧ m ⊨ C70 ∗ C200' ∗ Blk ∗ Pu ∗ F2 ∗ Le ∗
      (Sv ∗ (L0 ∗ L10 ∗ L18 ∗ L30 ∗ C78 ∗ M80' ∗ L201) ∗ F1 ∗ (Cx ∗ (Iv ∗ Av) ∗ Ad ∗ Nc) ∗ WIo ∗ Lp ∗
        R) := by
  subst hLW hB
  have h0 : m ⊨ ⌜w⌝ ∗ ((A1 ∗ A2) ∗ C200 ∗ M80 ∗ (Iv ∗ C70 ∗ C78 ∗ Pu ∗ Le ∗ L0 ∗ L10 ∗ L18 ∗ L30 ∗
      L201 ∗ Sv ∗ Cx ∗ Av ∗ WIo ∗ Ad ∗ Nc ∗ Lp ∗ R)) :=
    Satisfies.of_eq h (by rw [emp_sepConj]; ac_rfl)
  obtain ⟨hw, h1⟩ := sat_pure_sep.mp h0
  refine ⟨hw, ?_⟩
  have h2 := Satisfies.mono (sepConj_mono eA (sepConj_mono e200 (sepConj_mono e80
    (Entails.refl _)))) h1
  exact Satisfies.of_eq h2 (by rw [emp_sepConj]; ac_rfl)

/-- Out of the heap copy. -/
theorem shuffle_heap {m : Memory} {w : Prop}
    {Iv M80 C200 C70 C78 Blk PB Lib A2 Le L0 L10 L18 L30 L201 A1 LibW Sv Cx Av WIo Ad Nc Lp R A3 A4 Seg
      Outs PB' C200' : SepProp}
    (h : m ⊨ (Iv ∗ (M80 ∗ C200 ∗ (C70 ∗ (⌜w⌝ ∗ C78 ∗ Blk ∗ PB ∗ Lib)))) ∗ A2 ∗ Le ∗
      (L0 ∗ L10 ∗ L18 ∗ L30 ∗ L201 ∗ A1 ∗ LibW ∗ Sv ∗ Cx ∗ Av ∗ WIo ∗ Ad ∗ Nc ∗ Lp ∗ R))
    (hLW : LibW = emp) (eA : A2 ⊢ A3 ∗ A4) (eIo : WIo ⊢ Seg ∗ Outs) (eB : PB ⊢ PB')
    (e200 : C200 ⊢ C200') :
    w ∧ m ⊨ C70 ∗ C78 ∗ C200' ∗ PB' ∗ Seg ∗ L30 ∗ L18 ∗ A4 ∗ Le ∗
      (L0 ∗ L10 ∗ L201 ∗ A1 ∗ A3 ∗ (Blk ∗ M80) ∗ Lib ∗ Sv ∗ Cx ∗ Av ∗ Iv ∗ Outs ∗ Ad ∗ Nc ∗ Lp ∗ R) := by
  subst hLW
  have h0 : m ⊨ ⌜w⌝ ∗ (A2 ∗ WIo ∗ PB ∗ C200 ∗ (Iv ∗ M80 ∗ C70 ∗ C78 ∗ Blk ∗ Lib ∗ Le ∗ L0 ∗ L10 ∗ L18 ∗
      L30 ∗ L201 ∗ A1 ∗ Sv ∗ Cx ∗ Av ∗ Ad ∗ Nc ∗ Lp ∗ R)) :=
    Satisfies.of_eq h (by rw [emp_sepConj]; ac_rfl)
  obtain ⟨hw, h1⟩ := sat_pure_sep.mp h0
  refine ⟨hw, ?_⟩
  have h2 := Satisfies.mono (sepConj_mono eA (sepConj_mono eIo (sepConj_mono eB (sepConj_mono e200
    (Entails.refl _))))) h1
  exact Satisfies.of_eq h2 (by ac_rfl)

end ChachaPolyPubfam.Open.PartG
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartG
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw ChachaPolyPubfam.Open.PartE VerifiedLibraries.Musl
variable {cpu : V2.Cpu} {ex : String → Option (State → State)}
/-! # Part G: the method call on the heap path, XChaCha20-Poly1305

`PartE_MethX`'s `meth_x` with the library state not under `UserSpace.within` (`MPreH`): the call
goes through the `internalOkAll` statement
`internalOkAll_aead_xchacha20_poly1305_openv_detached_readRun_v2`, whose precondition bounds
everything but the library state. Adapted (copied) from Part E. -/
/-- The resources the method call takes from openv's frame, the library state without `within`. -/
abbrev MPreH (env : LibEnv) (x : CtxG) (g : VecG) (er : Extra) (s0 : State)
    (ctx iv av tag np : BitVec 64) : SepProp :=
  W (bytesIn x.ro ctx x.c) ∗ W (arraysPre g.roI g.roA iv av g.vs g.as) ∗ W (iovecsPre g.vs) ∗
  W (aadPre s0 (rsOf g tag er) g.as) ∗ W (bytesIn g.roT tag g.tagBuf) ∗ W (Extra.own g er) ∗
  W (argPre g.nonceAt s0 (rsOf g tag er) np g.nonce) ∗ libState repC env g.q

theorem pre_packH {C Ar I T L Lib Wd Fr Le G A N A' N' Ex : SepProp} {m : Memory}
    (h : m ⊨ (W A ∗ W N) ∗ (W C ∗ W Ar ∗ W I ∗ W T ∗ W L ∗ Lib ∗ Wd ∗ Fr ∗ Le ∗ G))
    (htr : W A ∗ W N ⊢ W A' ∗ W N')
    (bw : B.Bnd Wd) (bf : B.Bnd Fr) (hE : W Wd ∗ W Ar ⊢ W Ex) :
    m ⊨ ((W (C ∗ Ex ∗ I ∗ A' ∗ N' ∗ T ∗ L ∗ Fr) ∗ Lib) ∗ Le) ∗ G := by
  have h2 := sat_sep_mono h htr
  have h3 : m ⊨ (Wd ∗ Fr) ∗ ((W A' ∗ W N') ∗ (W C ∗ W Ar ∗ W I ∗ W T ∗ W L ∗ Lib ∗ Le ∗ G)) :=
    Satisfies.of_eq h2 (by ac_rfl)
  have h4 := sat_sep_mono h3 (sepConj_mono (wbnd bw) (wbnd bf))
  have h5 : m ⊨ (((W C ∗ (W Wd ∗ W Ar) ∗ W I ∗ W A' ∗ W N' ∗ W T ∗ W L ∗ W Fr) ∗ Lib) ∗ Le) ∗ G :=
    Satisfies.of_eq h4 (by ac_rfl)
  refine sat_sep_mono h5 (sepConj_mono (sepConj_mono (wcons (Entails.trans (sepConj_mono hE
    (wcons (wcons (wcons (wcons (Arm.within_merge _ _)))))) (Arm.within_merge _ _)))
    (Entails.refl _)) (Entails.refl _))

/-- The bounds the `_readRun` statements assume on the lent data, from the lent memory. -/
theorem lent_rng' {pl : Placement} {F : SepProp} {m : Memory} (h : m ⊨ Lent pl ∗ F) (hb : B.Bnd (Lent pl)) :
    (∀ d ∈ lib.data, d.readOnly = true → 0 < (lib.patchedData pl d).length →
      UserSpace.Range (pl.ρ d.sym) (lib.patchedData pl d).length) ∧
    UserSpace.Range (pl.ρ "OPENSSL_memory_alloc") 8 ∧ UserSpace.Range (pl.ρ "OPENSSL_memory_free") 8 := by
  have h1 := sat_sep_mono h (wbnd hb)
  unfold Lent at h1
  exact ChachaPolyPubfam.RxB.lent_rng (X := emp) (Satisfies.of_eq h1 (by rw [emp_sepConj]))

/-- The call to `aead_xchacha20_poly1305_openv_detached`. -/
theorem meth_xH {env : LibEnv} (hE : EnvOk cpu env ex) (x : CtxG) (g : VecG) (er : Extra)
    (s0 : State) {s1 : State} (hrun : s1.status = .Running) {m : Memory}
    (hC : (P env.pl ex).CodeLoaded m)
    {r : BitVec 5 → BitVec 64} {S : BitVec 64} {ps : PState} {v : BitVec 5 → BitVec 128}
    {ctx iv av tag np : BitVec 64} {G : SepProp} {Q : State → Prop}
    (hal : S &&& 0b1111#64 = 0#64) (hrng : (S - 5424#64).toNat + 5440 ≤ 2 ^ 48)
    (hbl : B.Bnd (Lent env.pl))
    (hctx : CtxOk env.pl .xchacha x.key x.tl x.c) (hnoal : ∀ v ∈ g.vs, v.NoAlias)
    (hsh : g.InsideShape) (hsz : g.Sized)
    (r0 : r 0#5 = ctx) (r1 : r 1#5 = iv) (r2 : (r 2#5).toNat = g.vs.length) (r3 : r 3#5 = np)
    (r4 : (r 4#5).toNat = g.nonce.length) (r5 : r 5#5 = tag) (r6 : (r 6#5).toNat = g.tagBuf.length)
    (hd0 : Extra.Ok g tag er ∧ ∃ F0 : SepProp, s0.mem ⊨ DX g er tag ∗ F0)
    (hm : m ⊨ MPreH env x g er s0 ctx iv av tag np ∗ wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗
      memRegion (S - 5424#64) 5424 ∗ Lent env.pl ∗ G)
    (hk : ∀ sf : State, Ret (P env.pl ex) r S v sf →
      (sf.mem ⊨ MPost env .xchacha x g er ctx iv av tag np sf ∗
        wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗ memRegion (S - 5424#64) 5424 ∗ Lent env.pl ∗ G) →
      Reach cpu (P env.pl ex) sf Q)
    (hoom : g.q = none → xOpenvFails x.key x.tl g →
      ∀ sf : State, sf.status = .OutOfMemory → (sf.mem ⊨ G) → Q sf) :
    Reach cpu (P env.pl ex) (mkS s1 (bsslAeadLib.fnAddr env.pl xOpenvSym) r S ps m v) Q := by
  have hX := internalOkAll_aead_xchacha20_poly1305_openv_detached_readRun_v2
  have hR := lent_rng' (Satisfies.of_eq hm (by ac_rfl) : m ⊨ Lent env.pl ∗
    (MPreH env x g er s0 ctx iv av tag np ∗ wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗
      memRegion (S - 5424#64) 5424 ∗ G)) hbl
  have hfr : fr "aead_xchacha20_poly1305_openv_detached" = 5424 := rfl
  have q0 : (mkS s1 (lib.fnAddr env.pl xOpenvSym) r S ps m v).readReg64 .x0 = ctx := r0
  have q1 : (mkS s1 (lib.fnAddr env.pl xOpenvSym) r S ps m v).readReg64 .x1 = iv := r1
  have q2 : (mkS s1 (lib.fnAddr env.pl xOpenvSym) r S ps m v).readReg64 .x2 = r 2#5 := rfl
  have q3 : (mkS s1 (lib.fnAddr env.pl xOpenvSym) r S ps m v).readReg64 .x3 = np := r3
  have q4 : (mkS s1 (lib.fnAddr env.pl xOpenvSym) r S ps m v).readReg64 .x4 = r 4#5 := rfl
  have q5 : (mkS s1 (lib.fnAddr env.pl xOpenvSym) r S ps m v).readReg64 .x5 = tag := r5
  have q6 : (mkS s1 (lib.fnAddr env.pl xOpenvSym) r S ps m v).readReg64 .x6 = r 6#5 := rfl
  -- the transport
  obtain ⟨hok, F0, hd0⟩ := hd0
  have hsame : SameOn s0.mem m (rsOf g tag er) := by
    refine sameOn_call hnoal hok hd0 (F1 := W (bytesIn x.ro ctx x.c) ∗
      W (arraysPre g.roI g.roA iv av g.vs g.as) ∗ W (aadPre s0 (rsOf g tag er) g.as) ∗
      W (argPre g.nonceAt s0 (rsOf g tag er) np g.nonce) ∗ libState repC env g.q ∗
      wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗ memRegion (S - 5424#64) 5424 ∗ Lent env.pl ∗ G) ?_
    have h1 := B.unwithin (Satisfies.of_eq hm (by simp only [MPreH]; ac_rfl) : m ⊨ W (iovecsPre g.vs) ∗
      (W (bytesIn g.roT tag g.tagBuf) ∗ W (Extra.own g er) ∗ W (bytesIn x.ro ctx x.c) ∗
      W (arraysPre g.roI g.roA iv av g.vs g.as) ∗ W (aadPre s0 (rsOf g tag er) g.as) ∗
      W (argPre g.nonceAt s0 (rsOf g tag er) np g.nonce) ∗ libState repC env g.q ∗
      wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗ memRegion (S - 5424#64) 5424 ∗ Lent env.pl ∗ G))
    have h2 := B.unwithin (Satisfies.of_eq h1 (by ac_rfl) : m ⊨ W (bytesIn g.roT tag g.tagBuf) ∗
      (iovecsPre g.vs ∗ W (Extra.own g er) ∗ W (bytesIn x.ro ctx x.c) ∗
      W (arraysPre g.roI g.roA iv av g.vs g.as) ∗ W (aadPre s0 (rsOf g tag er) g.as) ∗
      W (argPre g.nonceAt s0 (rsOf g tag er) np g.nonce) ∗ libState repC env g.q ∗
      wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗ memRegion (S - 5424#64) 5424 ∗ Lent env.pl ∗ G))
    have h3 := B.unwithin (Satisfies.of_eq h2 (by ac_rfl) : m ⊨ W (Extra.own g er) ∗
      (bytesIn g.roT tag g.tagBuf ∗ iovecsPre g.vs ∗ W (bytesIn x.ro ctx x.c) ∗
      W (arraysPre g.roI g.roA iv av g.vs g.as) ∗ W (aadPre s0 (rsOf g tag er) g.as) ∗
      W (argPre g.nonceAt s0 (rsOf g tag er) np g.nonce) ∗ libState repC env g.q ∗
      wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗ memRegion (S - 5424#64) 5424 ∗ Lent env.pl ∗ G))
    exact Satisfies.of_eq h3 (by simp only [DX]; ac_rfl)
  -- `av` read back
  have hav : m.read64 S = av := by
    have := words_read0' (readable_of_rw (Satisfies.of_eq hm (by simp only [MPreH]; ac_rfl) :
      m ⊨ wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗ (MPreH env x g er s0 ctx iv av tag np ∗
        memRegion (S - 5424#64) 5424 ∗ Lent env.pl ∗ G)))
    exact this
  -- the bounds of the new pieces
  have bw : B.Bnd (wordsAt S [av, BitVec.ofNat 64 g.as.length]) := by
    unfold wordsAt
    refine B.Bnd_bytes _ _ ?_
    rw [wordsAt_len]; unfold UserSpace.Range; simp only [List.length_cons, List.length_nil]
    bv_omega
  have bf : B.Bnd (memRegion (S - 5424#64) 5424) := by
    refine B.Bnd_memRegion _ _ ?_
    unfold UserSpace.Range; omega
  refine call_codeOkAll_gen ((x.c, x.key, x.tl, x.ro, g), er) hX.2 hE rfl G hrun hal hC ?_ ?_ ?_
  · simp only [Spec.allowOomWhen, q0, q1, q2, q3, q4, q5, q6, frame, stackFrame, mkS_sp, hfr]
    rw [pure_sepConj_eq _ ⟨hctx, hnoal, hsh, hsz, r2, r4, r6, hok, hR.1, hR.2.1, hR.2.2⟩]
    simp only [MPreH] at hm
    have hp := pre_packH (C := bytesIn x.ro ctx x.c) (Ar := arraysPre g.roI g.roA iv av g.vs g.as)
      (I := iovecsPre g.vs) (T := bytesIn g.roT tag g.tagBuf) (L := (Extra.own g er))
      (Lib := libState repC env g.q) (Wd := wordsAt S [av, BitVec.ofNat 64 g.as.length])
      (Fr := memRegion (S - 5424#64) 5424) (Le := Lent env.pl) (G := G)
      (A := aadPre s0 (rsOf g tag er) g.as) (N := argPre g.nonceAt s0 (rsOf g tag er) np g.nonce)
      (Satisfies.of_eq hm (by ac_rfl)) (tr2 (s1 := mkS s1 (lib.fnAddr env.pl xOpenvSym) r S ps m v) hsame)
      bw bf (Entails.trans (Arm.within_merge _ _) (within_exists_intro (fun a =>
        wordsAt S [a, BitVec.ofNat 64 g.as.length] ∗ arraysPre g.roI g.roA iv a g.vs g.as) av))
    exact Satisfies.of_eq hp (by simp only [rsOf, Extra.own]; rfl)
  · intro sf hR hpost
    simp only [Spec.allowOomWhen, q0, q1, q3, q5, frame, stackFrame, mkS_sp, mkS_mem,
      hav, hfr] at hpost
    refine hk sf hR (Satisfies.of_eq hpost (by simp only [MPost, MRes, Extra.own]; ac_rfl))
  · intro sf ho hs
    rcases ho with ⟨⟨_, _, h⟩, _⟩ | ⟨_, hp⟩ | ⟨_, _, hx⟩ | ⟨hoom', hm'⟩
    · exact absurd h hs
    · exact (sat_false hp).elim
    · exact (sat_false hx).elim
    · simp only [withData, Spec.allowOomWhen] at hm'
      obtain ⟨hq, h⟩ := sat_pure_sep.mp hm'
      exact hoom hq.1 hq.2 sf hoom' h

/-! # Part G: the method call on the heap path, ChaCha20-Poly1305

`PartE_MethC`'s `glue_call` / `meth_c` (the wrapper at `0xb8` and the glue call) with the library
state not under `UserSpace.within`, through
`internalOkAll_chacha20_poly1305_openv_detached_readRun_v2`. Adapted (copied) from Part E. -/
theorem rd_ctxH {env : LibEnv} {x : CtxG} {g : VecG} {er : Extra} {s0 : State}
    {ctx iv av tag np : BitVec 64} {M : Memory} {X Y : SepProp} {S : BitVec 64} {ws : List (BitVec 64)}
    (h : M ⊨ X ∗ (wordsAt S ws ∗ MPreH env x g er s0 ctx iv av tag np ∗ Y)) : Readable M ctx x.c := by
  refine readable_of_bytesIn (B.unwithin (Satisfies.of_eq h (by simp only [MPreH, W]; ac_rfl) :
    M ⊨ W (bytesIn x.ro ctx x.c) ∗ (X ∗ wordsAt S ws ∗ (W (arraysPre g.roI g.roA iv av g.vs g.as) ∗
      W (iovecsPre g.vs) ∗ W (aadPre s0 (rsOf g tag er) g.as) ∗
      W (bytesIn g.roT tag g.tagBuf) ∗ W (Extra.own g er) ∗
      W (argPre g.nonceAt s0 (rsOf g tag er) np g.nonce) ∗
      libState repC env g.q) ∗ Y)))

/-! ## The glue call -/
/-- What the glue takes: as `MPreH`, with the key at `ka` for the context. -/
abbrev GPreH (env : LibEnv) (x : CtxG) (g : VecG) (er : Extra) (s0 : State)
    (ka iv av tag np : BitVec 64) : SepProp :=
  W (bytesIn x.ro ka x.key) ∗ W (arraysPre g.roI g.roA iv av g.vs g.as) ∗ W (iovecsPre g.vs) ∗
  W (aadPre s0 (rsOf g tag er) g.as) ∗ W (bytesIn g.roT tag g.tagBuf) ∗ W (Extra.own g er) ∗
  W (argPre g.nonceAt s0 (rsOf g tag er) np g.nonce) ∗ libState repC env g.q

/-- What the glue gives back. -/
abbrev GPost (env : LibEnv) (x : CtxG) (g : VecG) (er : Extra) (ka iv av tag np : BitVec 64)
    (sf : State) : SepProp :=
  bytesIn x.ro ka x.key ∗ arraysPre g.roI g.roA iv av g.vs g.as ∗ aadPost g.as ∗
  argPost g.nonceAt np g.nonce ∗ bytesIn g.roT tag g.tagBuf ∗ (Extra.own g er) ∗
  MRes env .chacha x g (sf.readReg32 .x0)

/-- The call to `chacha20_poly1305_openv_detached` (at `0x820`). -/
theorem glue_callH {env : LibEnv} (hE : EnvOk cpu env ex) (x : CtxG) (g : VecG) (er : Extra)
    (s0 : State) {s1 : State} (hrun : s1.status = .Running) {M : Memory}
    (hC : (P env.pl ex).CodeLoaded M)
    {RR : BitVec 5 → BitVec 64} {T : BitVec 64} {ps : PState} {v : BitVec 5 → BitVec 128}
    {ka iv av tag np : BitVec 64} {Fc : SepProp} {Q : State → Prop}
    (hal : T &&& 0b1111#64 = 0#64)
    (bw : B.Bnd (wordsAt T [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 x.tl]))
    (bf : B.Bnd (memRegion (T - 5264#64) 5264)) (hbl : B.Bnd (Lent env.pl))
    (hkl : x.key.length = 32) (htl1 : 1 ≤ x.tl) (htl16 : x.tl ≤ 16)
    (hnoal : ∀ v ∈ g.vs, v.NoAlias) (hsh : g.InsideShape) (hsz : g.Sized)
    (q0 : RR 0#5 = ka) (q1 : RR 1#5 = iv) (q2 : (RR 2#5).toNat = g.vs.length) (q3 : RR 3#5 = np)
    (q4 : (RR 4#5).toNat = g.nonce.length) (q5 : RR 5#5 = tag) (q6 : (RR 6#5).toNat = g.tagBuf.length)
    (hd0 : Extra.Ok g tag er ∧ ∃ F0 : SepProp, s0.mem ⊨ DX g er tag ∗ F0)
    (hm : M ⊨ GPreH env x g er s0 ka iv av tag np ∗
      wordsAt T [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 x.tl] ∗
      memRegion (T - 5264#64) 5264 ∗ Lent env.pl ∗ Fc)
    (hk : ∀ sf : State, Ret (P env.pl ex) RR T v sf →
      (sf.mem ⊨ GPost env x g er ka iv av tag np sf ∗
        wordsAt T [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 x.tl] ∗
        memRegion (T - 5264#64) 5264 ∗ Lent env.pl ∗ Fc) → Reach cpu (P env.pl ex) sf Q)
    (hoom : g.q = none → gOpenvFails x.key x.tl g →
      ∀ sf : State, sf.status = .OutOfMemory → (sf.mem ⊨ Fc) → Q sf) :
    Reach cpu (P env.pl ex) (mkS s1 (A env.pl 2080) RR T ps M v) Q := by
  have hG := internalOkAll_chacha20_poly1305_openv_detached_readRun_v2
  have hR := lent_rng' (Satisfies.of_eq hm (by ac_rfl) : M ⊨ Lent env.pl ∗
    (GPreH env x g er s0 ka iv av tag np ∗ wordsAt T [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 x.tl] ∗
      memRegion (T - 5264#64) 5264 ∗ Fc)) hbl
  have hfr : fr "chacha20_poly1305_openv_detached" = 5264 := rfl
  have hfn : lib.fnAddr env.pl glueOpenvSym = A env.pl 2080 :=
    fnAddr_of (by unfold glueOpenvSym bsslAeadText; decide +kernel)
  have p0 : (mkS s1 (A env.pl 2080) RR T ps M v).readReg64 .x0 = ka := q0
  have p1 : (mkS s1 (A env.pl 2080) RR T ps M v).readReg64 .x1 = iv := q1
  have p2 : (mkS s1 (A env.pl 2080) RR T ps M v).readReg64 .x2 = RR 2#5 := rfl
  have p3 : (mkS s1 (A env.pl 2080) RR T ps M v).readReg64 .x3 = np := q3
  have p4 : (mkS s1 (A env.pl 2080) RR T ps M v).readReg64 .x4 = RR 4#5 := rfl
  have p5 : (mkS s1 (A env.pl 2080) RR T ps M v).readReg64 .x5 = tag := q5
  have p6 : (mkS s1 (A env.pl 2080) RR T ps M v).readReg64 .x6 = RR 6#5 := rfl
  obtain ⟨hok, F0, hd0⟩ := hd0
  have hsame : SameOn s0.mem M (rsOf g tag er) := by
    refine sameOn_call hnoal hok hd0 (F1 := W (bytesIn x.ro ka x.key) ∗
      W (arraysPre g.roI g.roA iv av g.vs g.as) ∗ W (aadPre s0 (rsOf g tag er) g.as) ∗
      W (argPre g.nonceAt s0 (rsOf g tag er) np g.nonce) ∗ libState repC env g.q ∗
      wordsAt T [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 x.tl] ∗
      memRegion (T - 5264#64) 5264 ∗ Lent env.pl ∗ Fc) ?_
    have h1 := B.unwithin (Satisfies.of_eq hm (by simp only [GPreH]; ac_rfl) : M ⊨ W (iovecsPre g.vs) ∗
      (W (bytesIn g.roT tag g.tagBuf) ∗ W (Extra.own g er) ∗ W (bytesIn x.ro ka x.key) ∗
      W (arraysPre g.roI g.roA iv av g.vs g.as) ∗ W (aadPre s0 (rsOf g tag er) g.as) ∗
      W (argPre g.nonceAt s0 (rsOf g tag er) np g.nonce) ∗ libState repC env g.q ∗
      wordsAt T [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 x.tl] ∗
      memRegion (T - 5264#64) 5264 ∗ Lent env.pl ∗ Fc))
    have h2 := B.unwithin (Satisfies.of_eq h1 (by ac_rfl) : M ⊨ W (bytesIn g.roT tag g.tagBuf) ∗
      (iovecsPre g.vs ∗ W (Extra.own g er) ∗ W (bytesIn x.ro ka x.key) ∗
      W (arraysPre g.roI g.roA iv av g.vs g.as) ∗ W (aadPre s0 (rsOf g tag er) g.as) ∗
      W (argPre g.nonceAt s0 (rsOf g tag er) np g.nonce) ∗ libState repC env g.q ∗
      wordsAt T [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 x.tl] ∗
      memRegion (T - 5264#64) 5264 ∗ Lent env.pl ∗ Fc))
    have h3 := B.unwithin (Satisfies.of_eq h2 (by ac_rfl) : M ⊨ W (Extra.own g er) ∗
      (bytesIn g.roT tag g.tagBuf ∗ iovecsPre g.vs ∗ W (bytesIn x.ro ka x.key) ∗
      W (arraysPre g.roI g.roA iv av g.vs g.as) ∗ W (aadPre s0 (rsOf g tag er) g.as) ∗
      W (argPre g.nonceAt s0 (rsOf g tag er) np g.nonce) ∗ libState repC env g.q ∗
      wordsAt T [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 x.tl] ∗
      memRegion (T - 5264#64) 5264 ∗ Lent env.pl ∗ Fc))
    exact Satisfies.of_eq h3 (by simp only [DX]; ac_rfl)
  have hav : M.read64 T = av := words_read0 (readable_of_rw (Satisfies.of_eq hm (by ac_rfl) :
    M ⊨ wordsAt T [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 x.tl] ∗
      (GPreH env x g er s0 ka iv av tag np ∗ memRegion (T - 5264#64) 5264 ∗ Lent env.pl ∗ Fc)))
  refine call_codeOkAll_gen ((x.key, x.ro, x.tl, g), er) hG.2 hE hfn.symm Fc hrun hal hC ?_ ?_ ?_
  · simp only [Spec.allowOomWhen, p0, p1, p2, p3, p4, p5, p6, frame, stackFrame, mkS_sp, hfr]
    rw [pure_sepConj_eq _ ⟨hkl, htl1, htl16, hnoal, hsh, hsz, q2, q4, q6, hok, hR.1, hR.2.1, hR.2.2⟩]
    simp only [GPreH] at hm
    have hp := pre_packH (C := bytesIn x.ro ka x.key) (Ar := arraysPre g.roI g.roA iv av g.vs g.as)
      (I := iovecsPre g.vs) (T := bytesIn g.roT tag g.tagBuf) (L := (Extra.own g er))
      (Lib := libState repC env g.q)
      (Wd := wordsAt T [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 x.tl])
      (Fr := memRegion (T - 5264#64) 5264) (Le := Lent env.pl) (G := Fc)
      (A := aadPre s0 (rsOf g tag er) g.as) (N := argPre g.nonceAt s0 (rsOf g tag er) np g.nonce)
      (Satisfies.of_eq hm (by ac_rfl)) (tr2 (s1 := mkS s1 (A env.pl 2080) RR T ps M v) hsame)
      bw bf (Entails.trans (Arm.within_merge _ _) (within_exists_intro (fun a =>
        wordsAt T [a, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 x.tl] ∗
          arraysPre g.roI g.roA iv a g.vs g.as) av))
    exact Satisfies.of_eq hp (by simp only [rsOf, Extra.own]; rfl)
  · intro sf hR hpost
    simp only [Spec.allowOomWhen, p0, p1, p3, p5, frame, stackFrame, mkS_sp, mkS_mem,
      hav, hfr] at hpost
    exact hk sf hR (Satisfies.of_eq hpost
      (by simp only [GPost, MRes, openErr, Kind.stream, Kind.tag, Extra.own]; ac_rfl))
  · intro sf ho hs
    rcases ho with ⟨⟨_, _, h⟩, _⟩ | ⟨_, hp⟩ | ⟨_, _, hx⟩ | ⟨hoom', hm'⟩
    · exact absurd h hs
    · exact (sat_false hp).elim
    · exact (sat_false hx).elim
    · simp only [withData, Spec.allowOomWhen] at hm'
      obtain ⟨hq, h⟩ := sat_pure_sep.mp hm'
      exact hoom hq.1 hq.2 sf hoom' h

/-- The call to `aead_chacha20_poly1305_openv_detached` (the wrapper at `0xb8`). -/
theorem meth_cH {env : LibEnv} (hE : EnvOk cpu env ex) (x : CtxG) (g : VecG) (er : Extra)
    (s0 : State) {s1 : State} (hrun : s1.status = .Running) {m : Memory}
    (hC : (P env.pl ex).CodeLoaded m)
    {r : BitVec 5 → BitVec 64} {S : BitVec 64} {ps : PState} {v : BitVec 5 → BitVec 128}
    {ctx iv av tag np : BitVec 64} {G : SepProp} {Q : State → Prop}
    (hal : S &&& 0b1111#64 = 0#64) (hrng : (S - 5424#64).toNat + 5440 ≤ 2 ^ 48)
    (hbl : B.Bnd (Lent env.pl))
    (hctx : CtxOk env.pl .chacha x.key x.tl x.c) (hnoal : ∀ v ∈ g.vs, v.NoAlias)
    (hsh : g.InsideShape) (hsz : g.Sized)
    (r0 : r 0#5 = ctx) (r1 : r 1#5 = iv) (r2 : (r 2#5).toNat = g.vs.length) (r3 : r 3#5 = np)
    (r4 : (r 4#5).toNat = g.nonce.length) (r5 : r 5#5 = tag) (r6 : (r 6#5).toNat = g.tagBuf.length)
    (hd0 : Extra.Ok g tag er ∧ ∃ F0 : SepProp, s0.mem ⊨ DX g er tag ∗ F0)
    (hm : m ⊨ MPreH env x g er s0 ctx iv av tag np ∗ wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗
      memRegion (S - 5424#64) 5424 ∗ Lent env.pl ∗ G)
    (hk : ∀ sf : State, Ret (P env.pl ex) r S v sf →
      (sf.mem ⊨ MPost env .chacha x g er ctx iv av tag np sf ∗
        wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗ memRegion (S - 5424#64) 5424 ∗ Lent env.pl ∗ G) →
      Reach cpu (P env.pl ex) sf Q)
    (hoom : g.q = none → gOpenvFails x.key x.tl g →
      ∀ sf : State, sf.status = .OutOfMemory → (sf.mem ⊨ G) → Q sf) :
    Reach cpu (P env.pl ex) (St env.pl s1 0xb8 r S ps m v) Q := by
  have hP := placeable hE
  obtain ⟨hlen0, _, hkl, hkey, htlb, htl1, htl16⟩ := hctx
  have hlen : x.c.length = 576 := hlen0
  have htl : x.c[568]'(by omega) = BitVec.ofNat 8 x.tl := by
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at htlb
  have hsplit : bytesIn x.ro ctx x.c = bytesIn x.ro ctx (x.c.take 8) ∗
      (bytesIn x.ro (ctx + 8#64) x.key ∗ bytesIn x.ro (ctx + 8#64 + 32#64) ((x.c.drop 8).drop 32)) := by
    rw [bytesIn_split' x.ro ctx x.c 8 (by omega),
      bytesIn_split' x.ro (ctx + BitVec.ofNat 64 8) (x.c.drop 8) 32 (by simp; omega), hkey]
  have halT : (S - 48#64) &&& 0b1111#64 = 0#64 := align_sub S 48 (by decide) (by decide) hal
  have hS48 : S - 5424#64 = S - 48#64 - 5376#64 := by bv_omega
  have bw : B.Bnd (wordsAt (S - 48#64) [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 x.tl]) := by
    unfold wordsAt
    refine B.Bnd_bytes _ _ ?_
    rw [wordsAt_len]; unfold UserSpace.Range; simp only [List.length_cons, List.length_nil]
    bv_omega
  have bf : B.Bnd (memRegion (S - 48#64 - 5264#64) 5264) := by
    refine B.Bnd_memRegion _ _ ?_
    unfold UserSpace.Range; bv_omega
  have eA : S - 48#64 + 32#64 + 16#64 = S := by bv_omega
  have eR : S - 48#64 + 48#64 = S := by bv_omega
  rw [hS48] at hm hk
  generalize hT : S - 48#64 = T at hm hk halT bw bf eA eR
  obtain ⟨c0, c1, c2, c3, c4, c5, hm1⟩ := PartE.fr_split (Satisfies.of_eq hm (by ac_rfl) :
    m ⊨ memRegion (T - 5376#64) 5424 ∗ (wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗
      MPreH env x g er s0 ctx iv av tag np ∗ Lent env.pl ∗ G))
  -- 0: sub sp, sp, #48
  refine go hP hrun hC sl_W 0 _ (by rfl) (ex_sub_sp 0x030#12) ?_
  rw [A4, show (0x030#12 : BitVec 12).zeroExtend 64 = 48#64 from rfl, hT]
  -- 1: stp x29, x30, [sp, #32]
  obtain ⟨w1, w2, n1⟩ := stp_sat (x := r 29#5) (y := r 30#5) (Satisfies.of_eq hm1 (by ac_rfl) :
    m ⊨ ((T + 32#64) ↦₆₄ c4) ∗ ((T + 32#64 + 8#64) ↦₆₄ c5) ∗
      (((T ↦₆₄ c0) ∗ ((T + 8#64) ↦₆₄ c1) ∗ ((T + 8#64 + 8#64) ↦₆₄ c2)) ∗
      (wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗ MPreH env x g er s0 ctx iv av tag np ∗
        (memRegion (T - 5376#64) 112 ∗ memRegion (T - 5264#64) 5264 ∗ ((T + 24#64) ↦₆₄ c3)) ∗
        Lent env.pl ∗ G)))
  refine goC hP hrun hC sl_W 1 _ (by rfl)
    (ex_stp64_sp 29#5 30#5 (by decide) (by decide) 32#64 halT w1 w2) (fun hC1 => ?_)
  rw [A4]
  generalize (m.write64 (T + 32#64) (r 29#5)).write64 (T + 32#64 + 8#64) (r 30#5) = M1 at n1 hC1 ⊢
  -- 2: add x29, sp, #32
  refine go hP hrun hC1 sl_W 2 _ (by rfl)
    (ex_add_gpr_sp_v 29#5 (by decide) 0x020#12 (x := T + 32#64) rfl) ?_
  rw [A4]
  -- 3: ldrb w10, [x0, #0x238]
  have n1' : M1 ⊨ (((T + 32#64) ↦₆₄ r 29#5) ∗ ((T + 32#64 + 8#64) ↦₆₄ r 30#5) ∗
      ((T ↦₆₄ c0) ∗ ((T + 8#64) ↦₆₄ c1) ∗ ((T + 8#64 + 8#64) ↦₆₄ c2))) ∗
      (wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗ MPreH env x g er s0 ctx iv av tag np ∗
        ((memRegion (T - 5376#64) 112 ∗ memRegion (T - 5264#64) 5264 ∗ ((T + 24#64) ↦₆₄ c3)) ∗
        Lent env.pl ∗ G)) := Satisfies.of_eq n1 (by ac_rfl)
  have hrc := rd_ctxH n1'
  have hb568 := (hrc 568 (by omega)).1
  have hcr := canRead_slice hrc 568 1 (by omega)
  refine go hP hrun hC1 sl_W 3 _ (by rfl) (ex_ldrb_v 10#5 0#5 (by decide) (by decide) 0x238#64
    (b := ctx) (x := BitVec.ofNat 64 x.tl) (by simp [upd, r0]) hcr
    (by rw [hb568, htl, zext_ofNat8' _ (by omega)])) ?_
  rw [A4]
  -- 4: ldp x8, x9, [x29, #16]
  have hw := rd_words n1'
  refine go hP hrun hC1 sl_W 4 _ (by rfl) (ex_ldp_gpr_v 8#5 9#5 29#5 (by decide) (by decide)
    (by decide) 16#64 (base := T + 32#64) (x := av) (y := BitVec.ofNat 64 g.as.length) (by simp [upd])
    (by rw [eA]; exact hw.1) (by rw [eA]; exact hw.2.2.1) (by rw [eA]; exact hw.2.1)
    (by rw [eA]; exact hw.2.2.2)) ?_
  rw [A4]
  -- 5: add x0, x0, #8
  refine go hP hrun hC1 sl_W 5 _ (by rfl) (ex_add_imm_v 0#5 0#5 (by decide) (by decide) 0x008#12
    (x := ctx + 8#64) (by simp [upd, r0])) ?_
  rw [A4]
  -- 6: stp x9, x10, [sp, #8]
  obtain ⟨w3, w4, n2⟩ := stp_sat (x := BitVec.ofNat 64 g.as.length) (y := BitVec.ofNat 64 x.tl)
    (Satisfies.of_eq n1 (by ac_rfl) : M1 ⊨ ((T + 8#64) ↦₆₄ c1) ∗ ((T + 8#64 + 8#64) ↦₆₄ c2) ∗
      (((T + 32#64) ↦₆₄ r 29#5) ∗ ((T + 32#64 + 8#64) ↦₆₄ r 30#5) ∗ (T ↦₆₄ c0) ∗
      (wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗ MPreH env x g er s0 ctx iv av tag np ∗
        (memRegion (T - 5376#64) 112 ∗ memRegion (T - 5264#64) 5264 ∗ ((T + 24#64) ↦₆₄ c3)) ∗
        Lent env.pl ∗ G)))
  refine goC hP hrun hC1 sl_W 6 _ (by rfl) (ex_stp_sp_v 9#5 10#5 (by decide) (by decide) 8#64 halT
    (x := BitVec.ofNat 64 g.as.length) (y := BitVec.ofNat 64 x.tl) (by simp [upd]) (by simp [upd])
    w3 w4) (fun hC2 => ?_)
  rw [A4]
  generalize (M1.write64 (T + 8#64) (BitVec.ofNat 64 g.as.length)).write64 (T + 8#64 + 8#64)
    (BitVec.ofNat 64 x.tl) = M2 at n2 hC2 ⊢
  -- 7: str x8, [sp]
  have n2' : M2 ⊨ (T ↦₆₄ c0) ∗ ((((T + 8#64) ↦₆₄ BitVec.ofNat 64 g.as.length) ∗
      ((T + 8#64 + 8#64) ↦₆₄ BitVec.ofNat 64 x.tl)) ∗
      ((T + 32#64) ↦₆₄ r 29#5) ∗ ((T + 32#64 + 8#64) ↦₆₄ r 30#5) ∗
      (wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗ MPreH env x g er s0 ctx iv av tag np ∗
        (memRegion (T - 5376#64) 112 ∗ memRegion (T - 5264#64) 5264 ∗ ((T + 24#64) ↦₆₄ c3)) ∗
        Lent env.pl ∗ G)) := Satisfies.of_eq n2 (by ac_rfl)
  have hw5 := (sat64_read n2').2.2
  have n3 := sat64_write n2' av
  refine goC hP hrun hC2 sl_W 7 _ (by rfl) (ex_str_sp_v 8#5 (by decide) 0#64 halT (x := av)
    (by simp [upd]) (by rw [BitVec.add_zero]; exact hw5)) (fun hC3 => ?_)
  rw [A4, BitVec.add_zero]
  rw [BitVec.add_zero] at hC3
  generalize M2.write64 T av = M3 at n3 hC3 ⊢
  -- 8: bl chacha20_poly1305_openv_detached
  refine go_call hP hrun hC3 sl_W 8 216 2080 glueOpenvSym (by decide +kernel) (by decide +kernel)
    (by unfold glueOpenvSym bsslAeadText; decide +kernel) ?_
  refine reach_gen_regs (fun RR hRR => ?_)
  have hne : ∀ k i : BitVec 5, 19 ≤ k.toNat → k.toNat < 29 → (i.toNat < 19 ∨ 29 ≤ i.toNat) → k ≠ i :=
    fun k i h1 h2 hi e => by subst e; omega
  have hcR : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 29 → RR k = r k := by
    intro k h1 h2
    subst hRR
    simp [upd, hne k 30#5 h1 h2 (by decide), hne k 0#5 h1 h2 (by decide),
      hne k 9#5 h1 h2 (by decide), hne k 8#5 h1 h2 (by decide), hne k 10#5 h1 h2 (by decide),
      hne k 29#5 h1 h2 (by decide)]
  have q30 : RR 30#5 = A env.pl 220 := by subst hRR; simp [upd]
  have n4 : M3 ⊨ ((T ↦₆₄ av) ∗ ((T + 8#64) ↦₆₄ BitVec.ofNat 64 g.as.length) ∗
      ((T + 8#64 + 8#64) ↦₆₄ BitVec.ofNat 64 x.tl)) ∗ (W (bytesIn x.ro ctx x.c) ∗
      ((W (arraysPre g.roI g.roA iv av g.vs g.as) ∗ W (iovecsPre g.vs) ∗
      W (aadPre s0 (rsOf g tag er) g.as) ∗ W (bytesIn g.roT tag g.tagBuf) ∗ W (Extra.own g er) ∗
      W (argPre g.nonceAt s0 (rsOf g tag er) np g.nonce) ∗ libState repC env g.q) ∗
      ((T + 32#64) ↦₆₄ r 29#5) ∗ ((T + 32#64 + 8#64) ↦₆₄ r 30#5) ∗
      wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗
      (memRegion (T - 5376#64) 112 ∗ memRegion (T - 5264#64) 5264 ∗ ((T + 24#64) ↦₆₄ c3)) ∗
      Lent env.pl ∗ G)) := Satisfies.of_eq n3 (by simp only [MPreH, W]; ac_rfl)
  have n5 := Satisfies.mono (sepConj_mono (words3' T _ _ _) (sepConj_mono
    (Entails.trans (Arm.within_mono (Entails.of_eq hsplit)) (Entails.trans (Arm.within_split _ _)
      (sepConj_mono (Entails.refl _) (Arm.within_split _ _)))) (Entails.refl _))) n4
  refine glue_callH hE x g er s0 hrun hC3 (ka := ctx + 8#64) (iv := iv) (av := av) (tag := tag)
    (np := np)
    (Fc := ((T + 32#64) ↦₆₄ r 29#5) ∗ ((T + 32#64 + 8#64) ↦₆₄ r 30#5) ∗
      (W (bytesIn x.ro ctx (x.c.take 8)) ∗ W (bytesIn x.ro (ctx + 8#64 + 32#64) ((x.c.drop 8).drop 32))) ∗
      wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗
      (memRegion (T - 5376#64) 112 ∗ ((T + 24#64) ↦₆₄ c3)) ∗ G)
    halT bw bf hbl hkl htl1 htl16 hnoal hsh hsz
    (by subst hRR; simp [upd]) (by subst hRR; simp [upd, r1]) (by subst hRR; simp [upd, r2])
    (by subst hRR; simp [upd, r3]) (by subst hRR; simp [upd, r4]) (by subst hRR; simp [upd, r5])
    (by subst hRR; simp [upd, r6]) hd0
    (Satisfies.of_eq n5 (by simp only [GPreH, W]; ac_rfl)) ?_ ?_
  · intro sf hret hpost
    refine Reach.congr (mkS_of_ret hret (pc := A env.pl 220) q30) ?_
    obtain ⟨x29, c29, x30, c30⟩ := pop2 (Satisfies.of_eq hpost (by ac_rfl) :
      sf.mem ⊨ ((T + 32#64) ↦₆₄ r 29#5) ∗ ((T + 32#64 + 8#64) ↦₆₄ r 30#5) ∗
        (GPost env x g er (ctx + 8#64) iv av tag np sf ∗
        wordsAt T [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 x.tl] ∗
        memRegion (T - 5264#64) 5264 ∗ Lent env.pl ∗
        (W (bytesIn x.ro ctx (x.c.take 8)) ∗ W (bytesIn x.ro (ctx + 8#64 + 32#64) ((x.c.drop 8).drop 32))) ∗
        wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗
        (memRegion (T - 5376#64) 112 ∗ ((T + 24#64) ↦₆₄ c3)) ∗ G))
    refine go hP hret.running hret.code sl_W 9 _ (by rfl)
      (ex_ldp_sp_v 29#5 30#5 (by decide) (by decide) 32#64 halT c29 c30 x29 x30) ?_
    rw [A4]
    refine go hP hret.running hret.code sl_W 10 _ (by rfl) (ex_add_sp 0x030#12) ?_
    rw [A4, show (0x030#12 : BitVec 12).zeroExtend 64 = 48#64 from rfl, eR]
    refine go hP hret.running hret.code sl_W 11 _ (by rfl) ex_ret ?_
    refine hk _ ⟨hret.running, by simp, rfl, kept_wrap hcR hret.kept, hret.vkept, hret.code⟩ ?_
    have e0 : (mkS sf (upd (upd sf.regs.regs 29#5 (r 29#5)) 30#5 (r 30#5) 30#5)
        (upd (upd sf.regs.regs 29#5 (r 29#5)) 30#5 (r 30#5)) S sf.pstate sf.mem
        sf.vregs.regs).readReg32 .x0 = sf.readReg32 .x0 :=
      r32_x0_upd sf _ S sf.regs.regs sf.pstate sf.mem sf.vregs.regs _ _
    have hp2 : sf.mem ⊨ (memRegion (T - 5376#64) 112 ∗ memRegion (T - 5264#64) 5264 ∗
        wordsAt T [av, BitVec.ofNat 64 g.as.length, BitVec.ofNat 64 x.tl] ∗ ((T + 24#64) ↦₆₄ c3) ∗
        ((T + 32#64) ↦₆₄ r 29#5) ∗ ((T + 32#64 + 8#64) ↦₆₄ r 30#5)) ∗
        ((W (bytesIn x.ro ctx (x.c.take 8)) ∗ bytesIn x.ro (ctx + 8#64) x.key ∗
          W (bytesIn x.ro (ctx + 8#64 + 32#64) ((x.c.drop 8).drop 32))) ∗
        (arraysPre g.roI g.roA iv av g.vs g.as ∗ aadPost g.as ∗ argPost g.nonceAt np g.nonce ∗
          bytesIn g.roT tag g.tagBuf ∗ (Extra.own g er) ∗ MRes env .chacha x g (sf.readReg32 .x0)) ∗
        wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗ Lent env.pl ∗ G) :=
      Satisfies.of_eq hpost (by simp only [GPost, W]; ac_rfl)
    have hp3 := PartE.fr_merge hp2
    have hp4 := Satisfies.mono (sepConj_mono (Entails.refl _) (sepConj_mono
      (Entails.trans (sepConj_mono (Arm.within_elim _) (sepConj_mono (Entails.refl _)
        (Arm.within_elim _))) (Entails.of_eq hsplit.symm)) (Entails.refl _))) hp3
    refine Satisfies.of_eq hp4 ?_
    simp only [MPost, W]
    rw [e0]
    ac_rfl
  · intro hq hs sf hst hF
    exact hoom hq hs sf hst (sat_right (sat_right (sat_right (sat_right (sat_right hF)))))

/-! # Part G: `EVP_AEAD_CTX_openv`, indices 126–138 on the heap path

`ov_disp` (`PartG_OvK`) with the library state as `OPENSSL_malloc` leaves it (no `within`); the
method calls are `meth_cH` / `meth_xH`. -/
theorem mpre_ofH {env : LibEnv} {x : CtxG} {g : VecG} {s0 : State} {ctx iv av tag np : BitVec 64}
    (hn : NoIn g) :
    MPreN x g ctx iv av tag np (libState repC env g.q) ⊢ MPreH env x g (false, []) s0 ctx iv av tag np := by
  have e1 : aadPre s0 (rsOf g tag (false, [])) g.as = aadPost g.as := aadPre_noIn s0 _ g.as hn.2
  have e2 : argPre g.nonceAt s0 (rsOf g tag (false, [])) np g.nonce = argPost g.nonceAt np g.nonce :=
    argPre_noIn hn.1 s0 _ np g.nonce
  simp only [MPreH, MPreN, e1, e2, extra_nil_own]
  refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
  refine Entails.trans (sepConj_mono (Entails.refl _) (wbnd B.Bnd_emp)) ?_
  exact Entails.of_eq (by ac_rfl)

/-- Indices 126–138 and the method call (`Lb` the library state as the method needs it). -/
theorem ov_dispH {env : LibEnv} (hE : EnvOk cpu env ex) (k : Kind) (x : CtxG) (g : VecG)
    {s1 : State} (hrun : s1.status = .Running) {m : Memory} (hC : (P env.pl ex).CodeLoaded m)
    {r : BitVec 5 → BitVec 64} {S : BitVec 64} {ps : PState} {v : BitVec 5 → BitVec 128}
    {ctx arr av tag np p hc t6 : BitVec 64} {cb : BitVec 8} {G : SepProp} {Q : State → Prop}
    (hal : S &&& 0b1111#64 = 0#64) (hrng : (S - 5424#64).toNat + 5440 ≤ 2 ^ 48)
    (hbl : B.Bnd (Lent env.pl)) (hn : NoIn g)
    (hctx : CtxOk env.pl k x.key x.tl x.c) (hnoal : ∀ v ∈ g.vs, v.NoAlias)
    (hsh : g.InsideShape) (hsz : g.Sized)
    (e28 : r 28#5 = ctx) (e23 : r 23#5 = np) (e22 : (r 22#5).toNat = g.nonce.length)
    (e25 : r 25#5 = av) (e26 : r 26#5 = BitVec.ofNat 64 g.as.length)
    (e27 : r 27#5 = S + 0x70#64 + 16#64)
    (harr : (if hc = 0#64 then S + 0x70#64 + 16#64 else p) = arr)
    (hcnt : (if hc = 0#64 then cb.zeroExtend 64 else hc).toNat = g.vs.length)
    (ht6 : t6.toNat = g.tagBuf.length)
    (hm : m ⊨ MPreN x g ctx arr av tag np (libState repC env g.q) ∗ LocD S p hc tag t6 cb ∗
      memRegion S 16 ∗ memRegion (S - 5424#64) 5424 ∗ Lent env.pl ∗ G)
    (hk : ∀ RR : BitVec 5 → BitVec 64, K19 RR r → RR 30#5 = A env.pl 8756 →
      ∀ sf : State, Ret (P env.pl ex) RR S v sf →
      (sf.mem ⊨ MPost env k x g (false, []) ctx arr av tag np sf ∗
        wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗ memRegion (S - 5424#64) 5424 ∗ Lent env.pl ∗
        (LocD S p hc tag t6 cb ∗ G)) →
      Reach cpu (P env.pl ex) sf Q)
    (hoom : g.q = none → MFails k x.key x.tl g →
      ∀ sf : State, sf.status = .OutOfMemory → (sf.mem ⊨ LocD S p hc tag t6 cb ∗ G) → Q sf) :
    Reach cpu (P env.pl ex) (St env.pl s1 8704 r S ps m v) Q := by
  have hP := placeable hE
  have hctx' := hctx
  obtain ⟨hlen0, htab, -⟩ := hctx'
  have hlen : x.c.length = 576 := hlen0
  have hrc : Readable m ctx x.c := readable_of_bytesIn (B.unwithin (Satisfies.of_eq hm
    (by simp only [MPreN]; ac_rfl) : m ⊨ W (bytesIn x.ro ctx x.c) ∗
      ((W (arraysPre g.roI g.roA arr av g.vs g.as) ∗ W (iovecsPre g.vs) ∗
      W (aadPost g.as) ∗ W (bytesIn g.roT tag g.tagBuf) ∗ W (argPost g.nonceAt np g.nonce) ∗
      libState repC env g.q) ∗ LocD S p hc tag t6 cb ∗ memRegion S 16 ∗
      memRegion (S - 5424#64) 5424 ∗ Lent env.pl ∗ G)))
  have hr0 := read64_leN hrc 0 (by omega) (k.table env.pl) (by rw [List.drop_zero]; exact htab)
  have hc0 := canRead_at hrc 0 8 (by omega)
  have hrt := table_readable' k (Satisfies.of_eq hm (by ac_rfl) : m ⊨ Lent env.pl ∗
    (MPreN x g ctx arr av tag np (libState repC env g.q) ∗ LocD S p hc tag t6 cb ∗
      memRegion S 16 ∗ memRegion (S - 5424#64) 5424 ∗ G))
  obtain ⟨tl72, tslot⟩ := tbytes_slot k env.pl
  have hr1 := read64_leN hrt 48 (by omega) (A env.pl (methOff k)) tslot
  have hc1 := canRead_at hrt 48 8 (by omega)
  -- the locals
  have hL : m ⊨ ((S + 0x70#64) ↦₆₄ p) ∗ ((S + 0x70#64 + 8#64) ↦₆₄ hc) ∗ ((S + 0x200#64) ↦ₛ [cb]) ∗
      ((S + 0x18#64) ↦₆₄ tag) ∗ ((S + 0x18#64 + 8#64) ↦₆₄ t6) ∗
      (MPreN x g ctx arr av tag np (libState repC env g.q) ∗ memRegion S 16 ∗
        memRegion (S - 5424#64) 5424 ∗ Lent env.pl ∗ G) :=
    Satisfies.of_eq hm (by simp only [LocD]; ac_rfl)
  have c70 := sat64_read hL
  have c78 := sat64_read (sat_right hL)
  obtain ⟨-, x200, c200, -⟩ := byte_rw (sat_right (sat_right hL)) 0#8
  have c18 := sat64_read (sat_right (sat_right (sat_right hL)))
  have c20 := sat64_read (sat_right (sat_right (sat_right (sat_right hL))))
  -- 126: ldp x10, x9, [sp, #0x70]
  refine go hP hrun hC slO 126 _ (by rfl) (ex_ldp64_sp 10#5 9#5 (by decide) (by decide) 0x70#64 hal
    c70.2.1 c78.2.1) ?_
  rw [A4, c70.1, c78.1]
  -- 127: mov x0, x28; 128: ldr x8, [x28]
  refine go hP hrun hC slO 127 _ (by rfl) (ex_mov 0#5 28#5 (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC slO 128 _ (by rfl) (ex_ldr_gpr_v 8#5 28#5 (by decide) (by decide) 0#64
    (b := ctx) (by simp [upd, e28]) hc0 hr0) ?_
  rw [A4]
  -- 129: ldrb w11, [sp, #0x200]; 130: mov x3, x23
  refine go hP hrun hC slO 129 _ (by rfl) (ex_ldrb_sp 11#5 (by decide) 0x200#64 hal c200) ?_
  rw [A4, x200]
  refine go hP hrun hC slO 130 _ (by rfl) (ex_mov 3#5 23#5 (by decide) (by decide)) ?_
  rw [A4]
  -- 131: ldp x5, x6, [sp, #0x18]; 132: mov x4, x22
  refine go hP hrun hC slO 131 _ (by rfl) (ex_ldp64_sp 5#5 6#5 (by decide) (by decide) 0x18#64 hal
    c18.2.1 c20.2.1) ?_
  rw [A4, c18.1, c20.1]
  refine go hP hrun hC slO 132 _ (by rfl) (ex_mov 4#5 22#5 (by decide) (by decide)) ?_
  rw [A4]
  -- 133: ldr x8, [x8, #0x30]; 134: cmp x9, #0
  refine go hP hrun hC slO 133 _ (by rfl) (ex_ldr_gpr_v 8#5 8#5 (by decide) (by decide) 0x30#64
    (b := k.table env.pl) (by simp [upd]) hc1 hr1) ?_
  rw [A4]
  refine go hP hrun hC slO 134 _ (by rfl) (ex_cmp_imm 9#5 (by decide) 0#12) ?_
  rw [A4]
  -- 135: stp x25, x26, [sp]
  obtain ⟨d0, d1, hm2⟩ := sat_cells2 (Satisfies.of_eq hm (by ac_rfl) : m ⊨ memRegion S 16 ∗
    (MPreN x g ctx arr av tag np (libState repC env g.q) ∗ memRegion (S - 5424#64) 5424 ∗
      Lent env.pl ∗ (LocD S p hc tag t6 cb ∗ G)))
  obtain ⟨w1, w2, hm3⟩ := stp_sat (x := av) (y := BitVec.ofNat 64 g.as.length) hm2
  refine goC hP hrun hC slO 135 _ (by rfl) (ex_stp_sp_v 25#5 26#5 (by decide) (by decide) 0#64 hal
    (x := av) (y := BitVec.ofNat 64 g.as.length) (by simp [upd, e25]) (by simp [upd, e26])
    (by rw [BitVec.add_zero]; exact w1) (by rw [BitVec.add_zero]; exact w2)) (fun hC2 => ?_)
  rw [A4, BitVec.add_zero]
  rw [BitVec.add_zero] at hC2
  generalize (m.write64 S av).write64 (S + 8#64) (BitVec.ofNat 64 g.as.length) = M at hm3 hC2 ⊢
  -- 136–137: csel
  refine go hP hrun hC2 slO 136 _ (by rfl) (ex_csel .EQ 1#5 27#5 10#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  refine go hP hrun hC2 slO 137 _ (by rfl) (ex_csel .EQ 2#5 11#5 9#5 (by decide) (by decide) (by decide)) ?_
  rw [A4]
  -- 138: blr x8
  refine go hP hrun hC2 slO 138 _ (by rfl) (ex_blr _ _ _ _ _ _ _ _ 8#5 (by decide)) ?_
  refine reach_gen_pc_regs (fun pc RR hpc hRR => ?_)
  have q0 : ((0#12 : BitVec 12).zeroExtend 64 : BitVec 64) = 0#64 := rfl
  have hpc' : pc = A env.pl (methOff k) := by subst hpc; simp [upd]
  subst hpc'
  have hkeep : K19 RR r := by
    intro j h1 h2
    subst hRR
    have n30 : j ≠ 30#5 := by rintro rfl; simp at h2
    have n0 : j ≠ 0#5 := by rintro rfl; simp at h1
    have n1 : j ≠ 1#5 := by rintro rfl; simp at h1
    have n2 : j ≠ 2#5 := by rintro rfl; simp at h1
    have n3 : j ≠ 3#5 := by rintro rfl; simp at h1
    have n4 : j ≠ 4#5 := by rintro rfl; simp at h1
    have n5 : j ≠ 5#5 := by rintro rfl; simp at h1
    have n6 : j ≠ 6#5 := by rintro rfl; simp at h1
    have n8 : j ≠ 8#5 := by rintro rfl; simp at h1
    have n9 : j ≠ 9#5 := by rintro rfl; simp at h1
    have n10 : j ≠ 10#5 := by rintro rfl; simp at h1
    have n11 : j ≠ 11#5 := by rintro rfl; simp at h1
    simp only [upd_apply, if_neg n30, if_neg n0, if_neg n1, if_neg n2, if_neg n3, if_neg n4, if_neg n5,
      if_neg n6, if_neg n8, if_neg n9, if_neg n10, if_neg n11]
  have h30 : RR 30#5 = A env.pl 8756 := by
    subst hRR; simp only [upd_same]; rw [A4]
  have f0 : RR 0#5 = ctx := by subst hRR; simp [upd, e28]
  have f1 : RR 1#5 = arr := by
    subst hRR; rw [← harr]
    by_cases hc0 : hc = 0#64
    · simp [upd, q0, eq0, hc0, e27]
    · simp [upd, q0, eq0, hc0]
  have f2 : (RR 2#5).toNat = g.vs.length := by
    subst hRR; rw [← hcnt]
    by_cases hc0 : hc = 0#64
    · simp [upd, q0, eq0, hc0]
    · simp [upd, q0, eq0, hc0]
  have f3 : RR 3#5 = np := by subst hRR; simp [upd, e23]
  have f4 : (RR 4#5).toNat = g.nonce.length := by subst hRR; simp [upd, e22]
  have f5 : RR 5#5 = tag := by subst hRR; simp [upd]
  have f6 : (RR 6#5).toNat = g.tagBuf.length := by subst hRR; simp [upd, ht6]
  have hmM : M ⊨ MPreH env x g (false, []) (mkS s1 0#64 RR S ps M v) ctx arr av tag np ∗
      wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗ memRegion (S - 5424#64) 5424 ∗ Lent env.pl ∗
      (LocD S p hc tag t6 cb ∗ G) := by
    have := sat_sep_mono (Satisfies.of_eq hm3 (by ac_rfl) : M ⊨ ((S ↦₆₄ av) ∗
      ((S + 8#64) ↦₆₄ BitVec.ofNat 64 g.as.length)) ∗ (MPreN x g ctx arr av tag np
        (libState repC env g.q) ∗ memRegion (S - 5424#64) 5424 ∗ Lent env.pl ∗
        (LocD S p hc tag t6 cb ∗ G))) (words2' S _ _)
    have h2 := sat_sep_mono (Satisfies.of_eq this (by ac_rfl) : M ⊨ MPreN x g ctx arr av tag np
        (libState repC env g.q) ∗ (wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗
        memRegion (S - 5424#64) 5424 ∗ Lent env.pl ∗ (LocD S p hc tag t6 cb ∗ G)))
      (mpre_ofH (s0 := mkS s1 0#64 RR S ps M v) hn)
    exact h2
  have h1 : M ⊨ W (iovecsPre g.vs) ∗ (W (bytesIn g.roT tag g.tagBuf) ∗
      (W (bytesIn x.ro ctx x.c) ∗ W (arraysPre g.roI g.roA arr av g.vs g.as) ∗ W (aadPost g.as) ∗
      W (argPost g.nonceAt np g.nonce) ∗ libState repC env g.q ∗
      wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗ memRegion (S - 5424#64) 5424 ∗ Lent env.pl ∗
      (LocD S p hc tag t6 cb ∗ G))) := by
    have := sat_sep_mono (Satisfies.of_eq hm3 (by ac_rfl) : M ⊨ ((S ↦₆₄ av) ∗
      ((S + 8#64) ↦₆₄ BitVec.ofNat 64 g.as.length)) ∗ (MPreN x g ctx arr av tag np
        (libState repC env g.q) ∗ memRegion (S - 5424#64) 5424 ∗ Lent env.pl ∗
        (LocD S p hc tag t6 cb ∗ G))) (words2' S _ _)
    exact Satisfies.of_eq this (by simp only [MPreN]; ac_rfl)
  have h3 := B.unwithin (sat_swap (B.unwithin h1))
  have hd0 : Extra.Ok g tag (false, []) ∧ ∃ F0 : SepProp, (mkS s1 0#64 RR S ps M v).mem ⊨ DX g (false, []) tag ∗ F0 :=
    ⟨fun h => absurd h (by decide), _, (Satisfies.of_eq h3 (by unfold DX; rw [extra_nil_own, sepConj_emp]; ac_rfl) :
      M ⊨ DX g (false, []) tag ∗ (W (bytesIn x.ro ctx x.c) ∗ W (arraysPre g.roI g.roA arr av g.vs g.as) ∗
      W (aadPost g.as) ∗ W (argPost g.nonceAt np g.nonce) ∗ libState repC env g.q ∗
      wordsAt S [av, BitVec.ofNat 64 g.as.length] ∗ memRegion (S - 5424#64) 5424 ∗ Lent env.pl ∗
      (LocD S p hc tag t6 cb ∗ G)))⟩
  cases k
  · exact meth_cH hE x g (false, []) (mkS s1 0#64 RR S ps M v) hrun hC2 hal hrng hbl hctx hnoal hsh hsz
      f0 f1 f2 f3 f4 f5 f6 hd0 hmM (fun sf hR hpost => hk RR hkeep h30 sf hR hpost)
      (fun hq hf => hoom hq hf)
  · rw [show A env.pl (methOff .xchacha) = bsslAeadLib.fnAddr env.pl xOpenvSym from (fnAddr_x env.pl).symm]
    exact meth_xH hE x g (false, []) (mkS s1 0#64 RR S ps M v) hrun hC2 hal hrng hbl hctx hnoal hsh hsz
      f0 f1 f2 f3 f4 f5 f6 hd0 hmM (fun sf hR hpost => hk RR hkeep h30 sf hR hpost)
      (fun hq hf => hoom hq hf)

end ChachaPolyPubfam.Open.PartG
end

section
set_option autoImplicit false
namespace ChachaPolyPubfam.Open.PartG
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw ChachaPolyPubfam.Open.PartE VerifiedLibraries.Musl
/-! # Part G: the dispatch on the heap path

On the heap path (more than 16 iovecs) `CopyFrom` calls `OPENSSL_malloc`, whose contract
(`opensslMallocSpec`) gives the library state back as `libState …` without `UserSpace.within`.
`ov_disp_heap` is `ov_disp` with the library state as it is (`fun X => X`): `ov_dispH`
(`PartG_HpD`), whose method calls use the `internalOkAll` statements, which bound everything but
the library state. -/
/-- Indices 126–138 and the method call of `EVP_AEAD_CTX_openv`, the library state not known
to lie below `2^48`. -/
theorem ov_disp_heap {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}
    (hE : EnvOk cpu env ex) (k : Kind) : DispOk cpu env ex k (fun X => X) := by
  intro x g s1 hrun m hC r S ps v ctx arr av tag np p hc t6 cb G Q hal hrng hbl hn hctx hnoal hsh hsz
    e28 e23 e22 e25 e26 e27 harr hcnt ht6 hm hk hoom
  exact ov_dispH hE k x g hrun hC hal hrng hbl hn hctx hnoal hsh hsz e28 e23 e22 e25 e26 e27 harr hcnt
    ht6 hm hk hoom

end ChachaPolyPubfam.Open.PartG
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartG
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw ChachaPolyPubfam.Open.PartE VerifiedLibraries.Musl
/-! # Part G: `EVP_AEAD_CTX_openv` from offset 8252, after the prologue

The two `IsValid` loops (`CIPHER_R_TOO_LARGE`), the alias loop (`CIPHER_R_OUTPUT_ALIASES_INPUT`),
`CopyFrom` (the iovec array copied inline for at most 16 iovecs, else to the heap; its allocation
failure gives `ERR_R_MALLOC_FAILURE`), then `ov_after_copy`. The heap path uses `ov_disp_heap`. -/
theorem rcopy_regs {r' r : BitVec 5 → BitVec 64} (h : K19 r' (RCopy r)) :
    r' 28#5 = r 0#5 ∧ r' 23#5 = r 4#5 ∧ r' 26#5 = r 7#5 ∧ r' 22#5 = r 5#5 ∧ r' 25#5 = r 6#5 ∧
      r' 19#5 = r 19#5 ∧ r' 20#5 = r 20#5 ∧ r' 21#5 = r 21#5 ∧ r' 24#5 = r 24#5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [h _ (by decide) (by decide)] <;>
    simp [RCopy, upd_apply]

theorem k19_upd22 {r' r : BitVec 5 → BitVec 64} (h : K19 r' (upd r 22#5 0#64)) :
    r' 22#5 = 0#64 ∧ r' 19#5 = r 19#5 ∧ r' 20#5 = r 20#5 ∧ r' 21#5 = r 21#5 ∧ r' 24#5 = r 24#5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [h _ (by decide) (by decide)] <;> simp [upd_apply]

theorem picksV {m : Memory} {A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 R : SepProp}
    (h : m ⊨ A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ A10 ∗ A11 ∗ R) :
    (∃ F, m ⊨ A4 ∗ F) ∧ (∃ F, m ⊨ A5 ∗ F) ∧ (∃ F, m ⊨ A6 ∗ F) ∧ (∃ F, m ⊨ A11 ∗ F) :=
  ⟨⟨_, Satisfies.of_eq h (by ac_rfl : _ = A4 ∗ (A1 ∗ A2 ∗ A3 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ A10 ∗ A11 ∗ R))⟩,
   ⟨_, Satisfies.of_eq h (by ac_rfl : _ = A5 ∗ (A1 ∗ A2 ∗ A3 ∗ A4 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ A10 ∗ A11 ∗ R))⟩,
   ⟨_, Satisfies.of_eq h (by ac_rfl : _ = A6 ∗ (A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A7 ∗ A8 ∗ A9 ∗ A10 ∗ A11 ∗ R))⟩,
   ⟨_, Satisfies.of_eq h (by ac_rfl : _ = A11 ∗ (A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ A10 ∗ R))⟩⟩

theorem keepO_of {x : CtxG} {g : VecG} {ctx iv av np : BitVec 64} :
    W (bytesIn x.ro ctx x.c) ∗ W (arraysPre g.roI g.roA iv av g.vs g.as) ∗ W (aadPost g.as) ∗
      W (argPost g.nonceAt np g.nonce) ⊢ KeepO x g ctx iv av np :=
  sepConj_mono (ChachaPolyPubfam.Arm.within_elim _) (sepConj_mono (ChachaPolyPubfam.Arm.within_elim _)
    (sepConj_mono (ChachaPolyPubfam.Arm.within_elim _) (ChachaPolyPubfam.Arm.within_elim _)))

theorem ar_ent (roI roA : Bool) (iv av : BitVec 64) (vs : List IoBuf) (as : List AadChunk) :
    W (arraysPre roI roA iv av vs as) ⊢
      bytesIn roI iv (vs.flatMap (·.iovecBytes)) ∗ W (bytesIn roA av (as.flatMap (·.ivecBytes))) := by
  unfold arraysPre
  exact Entails.trans (ChachaPolyPubfam.Arm.within_split _ _)
    (sepConj_mono (ChachaPolyPubfam.Arm.within_elim _) (Entails.refl _))

theorem io_ent {vs : List IoBuf} (hf : ∀ v ∈ vs, IoF v) :
    W (iovecsPre vs) ⊢ segIn (vs.map segOf) ∗ W (outsP vs) := by
  rw [iovecsPre_split vs hf]
  exact Entails.trans (ChachaPolyPubfam.Arm.within_split _ _)
    (sepConj_mono (ChachaPolyPubfam.Arm.within_elim _) (Entails.refl _))

theorem frA (S : BitVec 64) :
    memRegion (S - 5424#64) 1056 ∗ memRegion (S - 4368#64) 4368 ⊢
      memRegion (S - 5424#64) 1168 ∗ memRegion (S - 4256#64) 4256 :=
  Entails.trans (memRegion_merge _ _ 1056 4368 (by bv_omega) (by omega) (by omega)) (fr_split S)

theorem cell_mv {a b : BitVec 64} {bs : List (BitVec 8)} (h : a = b) : (a ↦ₛ bs) ⊢ (b ↦ₛ bs) := by
  subst h; exact Entails.refl _

theorem reg_mv {a b : BitVec 64} {n : Nat} (h : a = b) : memRegion a n ⊢ memRegion b n := by
  subst h; exact Entails.refl _

/-- From offset 8252 (index 13), after the prologue. -/
theorem ov_run {cpu : V2.Cpu} {env : LibEnv} {ex : String → Option (State → State)}
    (hE : EnvOk cpu env ex) (k : Kind) {x : CtxG} {g : VecG} {s0 : State} {R : SepProp}
    {T ctx iv av np lenp : BitVec 64}
    (hT : T + 96#64 = s0.sp) (halT : T &&& 0b1111#64 = 0#64)
    (hrngF : (T - 528#64 - 5424#64).toNat + 6048 ≤ 2 ^ 48) (hbl : B.Bnd (Lent env.pl))
    (hn : NoIn g) (hctx : CtxOk env.pl k x.key x.tl x.c) (hvf : ∀ w ∈ g.vs, VF w)
    (hal2 : (g.vs.map ev).any AliasB = g.vs.any (fun w => decide (w.mode = .overlap)))
    (haad : ∀ a ∈ g.as, a.bytes.length < 2 ^ 64)
    (hn48 : 24 * g.vs.length ≤ 2 ^ 48) (hn16 : 16 * g.as.length < 2 ^ 64)
    (hlc : g.lenCell.length = 8)
    (e0 : s0.readReg64 .x0 = ctx) (e1 : s0.readReg64 .x1 = iv) (e3 : s0.readReg64 .x3 = lenp)
    (e4 : s0.readReg64 .x4 = np) (e6 : s0.readReg64 .x6 = av)
    {s1 : State} {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    (hv0 : VK v s0.vregs.regs) (hrun : s1.status = .Running) (hC : (P env.pl ex).CodeLoaded m)
    (p0 : r 0#5 = ctx) (p2 : r 2#5 = BitVec.ofNat 64 g.vs.length) (p4 : r 4#5 = np)
    (p5 : (r 5#5).toNat = g.nonce.length) (p6 : r 6#5 = av)
    (p7 : r 7#5 = BitVec.ofNat 64 g.as.length) (p19 : r 19#5 = lenp)
    (p20 : r 20#5 = BitVec.ofNat 64 g.vs.length) (p21 : r 21#5 = iv)
    (p24 : r 24#5 = BitVec.ofNat 64 (24 * g.vs.length))
    (hm : m ⊨ SavedO T s0.regs.regs ∗ memRegion (T - 528#64) 528 ∗
      memRegion (T - 528#64 - 5424#64) 5424 ∗ W (bytesIn x.ro ctx x.c) ∗
      W (arraysPre g.roI g.roA iv av g.vs g.as) ∗ W (iovecsPre g.vs) ∗ W (aadPost g.as) ∗
      (lenp ↦ₛ g.lenCell) ∗ W (argPost g.nonceAt np g.nonce) ∗ W (libState repC env g.q) ∗
      Lent env.pl ∗ R) :
    Reach cpu (P env.pl ex) (St env.pl s1 8252 r (T - 528#64) ps m v)
      (Outcome env.pl (ovCoreSpec k cpu env) (x, g) R s0) := by
  have hP := placeable hE
  have halS : (T - 528#64) &&& 0b1111#64 = 0#64 := align_sub T 528 (by decide) (by decide) halT
  have hn24 : 24 * g.vs.length < 2 ^ 64 := by omega
  obtain ⟨⟨F1, hCx⟩, ⟨F2, hAr⟩, ⟨F3, hIo⟩, ⟨F4, hLe⟩⟩ := picksV hm
  have hrc : Readable m ctx x.c := readable_of_bytesIn (B.unwithin hCx)
  have hrt := table_readable' k hLe
  obtain ⟨hIr, hAvr⟩ := ar_read (B.unwithin hAr)
  have hio1 := WImp.sat (iovecs_wimp g.vs) hIo
  -- the errors before the copy
  have hmE := shuffle_err hm (ChachaPolyPubfam.Arm.within_elim _) (fr_split (T - 528#64))
  have hIoC : CutL (W (iovecsPre g.vs)) (outRegions g.vs) (iovecsPost g.vs (zerosLike g.vs)) :=
    CutL.mono (ChachaPolyPubfam.Arm.within_elim _) (cut_iovecsPre g.vs) (Entails.refl _)
  have hput : ∀ (r' : BitVec 5 → BitVec 64) (e : BitVec 32), ctxOpenvErr k x g = some e →
      (∀ j : BitVec 5, (j.toNat < 8 ∨ 16 ≤ j.toNat) → r' j = r j) →
      PutKo (ex := ex) (cpu := cpu) env g.q e (T - 528#64) (SavedO T s0.regs.regs ∗
        memRegion (T - 528#64) 528 ∗ memRegion (T - 528#64 - 5424#64) 1168 ∗
        (W (bytesIn x.ro ctx x.c) ∗ W (arraysPre g.roI g.roA iv av g.vs g.as) ∗ W (aadPost g.as) ∗
          W (argPost g.nonceAt np g.nonce)) ∗ W (iovecsPre g.vs) ∗ (lenp ↦ₛ g.lenCell) ∗ R)
        8452 (upd r' 22#5 0#64) v
        (Outcome env.pl (ovCoreSpec k cpu env) (x, g) R s0) := by
    intro r' e hce E s2 r2 ps2 m2 v2 hr2 hC2 hm2 kr vk
    obtain ⟨q22, q19, q20, q21, q24⟩ := k19_upd22 kr
    exact ov_err_tail hE hT halT keepO_of hIoC hvf hn24 hlc
      (fun sf m1 h0 h' => ov_post_err hce h0 e0 e1 e3 e4 e6 h') (VK.trans vk hv0) hr2 hC2
      (by rw [q19, E 19#5 (by decide), p19]) (by rw [q20, E 20#5 (by decide), p20])
      (by rw [q21, E 21#5 (by decide), p21]) (by rw [q24, E 24#5 (by decide), p24])
      (by rw [q22]; rfl) hm2
  have hoomE : ∀ e : BitVec 32, ctxOpenvErr k x g = some e → g.q = none → ∀ sf : State,
      sf.status = .OutOfMemory → (sf.mem ⊨ SavedO T s0.regs.regs ∗ memRegion (T - 528#64) 528 ∗
        memRegion (T - 528#64 - 5424#64) 1168 ∗ (W (bytesIn x.ro ctx x.c) ∗
        W (arraysPre g.roI g.roA iv av g.vs g.as) ∗ W (aadPost g.as) ∗
        W (argPost g.nonceAt np g.nonce)) ∗ W (iovecsPre g.vs) ∗ (lenp ↦ₛ g.lenCell) ∗ R) →
      Outcome env.pl (ovCoreSpec k cpu env) (x, g) R s0 sf := by
    intro e hce hq sf hs hG
    refine ov_oom (Or.inr ⟨hq, by rw [hce]; rfl⟩) hs ?_
    repeat' replace hG := sat_right hG
    exact hG
  -- `IsValid(iovecs)`
  have hlen1 : (g.vs.map (·.x.length)).length = g.vs.length := List.length_map _
  refine Reach.trans (valid1o hP hrun hC iv (g.vs.map (·.x.length)) ?_ ?_ (by rw [hlen1]; omega)
    (by rw [p2, hlen1]) p21 (by rw [p24, hlen1])) ?_
  · intro i hi
    rw [hlen1] at hi
    simp only [List.getElem_map]
    have hv := hvf g.vs[i] (List.getElem_mem hi)
    have hv1 := hv.1
    by_cases h0 : 0 < g.vs[i].o.length
    · have := hv.2 h0; unfold UserSpace.Range at this; omega
    · omega
  · intro i hi
    rw [hlen1] at hi
    simp only [List.getElem_map]
    exact (iov_read hIr i hi).2.2
  rintro _ ⟨r2, ps2, rfl, k2⟩
  have E2 : ∀ j : BitVec 5, (j.toNat < 8 ∨ 16 ≤ j.toNat) → r2 j = r j :=
    fun j hj => k2 j (nm_mid j _ (by decide) hj)
  by_cases hs1 : (g.vs.map (·.x.length)).sum < 2 ^ 64
  swap
  · rw [if_neg hs1]
    have hce : ctxOpenvErr k x g = some eTooLarge :=
      ov_large (fun h => hs1 (by rw [← inputs_length]; exact h.1))
    exact ov_large_err hE g.q hrun hC halS hmE (hput r2 _ hce E2) (hoomE _ hce)
  rw [if_pos hs1]
  -- `IsValid(aadvecs)`
  have hlen2 : (g.as.map (·.bytes.length)).length = g.as.length := List.length_map _
  refine Reach.trans (valid2o hP hrun hC av (g.as.map (·.bytes.length)) ?_ ?_ (by rw [hlen2]; omega)
    (by rw [E2 6#5 (by decide), p6]) (by rw [E2 7#5 (by decide), p7, hlen2])) ?_
  · intro i hi
    rw [hlen2] at hi
    simp only [List.getElem_map]
    exact haad _ (List.getElem_mem hi)
  · intro i hi
    rw [hlen2] at hi
    simp only [List.getElem_map]
    exact ivec_read hAvr i hi
  rintro _ ⟨r3, ps3, rfl, k3⟩
  have E3 : ∀ j : BitVec 5, (j.toNat < 8 ∨ 16 ≤ j.toNat) → r3 j = r j :=
    fun j hj => (k3 j (nm_mid j _ (by decide) hj)).trans (E2 j hj)
  by_cases hs2 : (g.as.map (·.bytes.length)).sum < 2 ^ 64
  swap
  · rw [if_neg hs2]
    have hce : ctxOpenvErr k x g = some eTooLarge :=
      ov_large (fun h => hs2 (by rw [← aadOf_length]; exact h.2))
    exact ov_large_err hE g.q hrun hC halS hmE (hput r3 _ hce E3) (hoomE _ hce)
  rw [if_pos hs2]
  have hsz : g.Sized := ⟨by rw [inputs_length]; exact hs1, by rw [aadOf_length]; exact hs2⟩
  -- the alias loop
  have hlen3 : (g.vs.map ev).length = g.vs.length := List.length_map _
  refine Reach.trans (aliasChko hP hrun hC iv (g.vs.map ev) ?_ (by rw [hlen3]; omega)
    (by rw [E3 20#5 (by decide), p20, hlen3]) (by rw [E3 21#5 (by decide), p21])) ?_
  · intro i hi
    rw [hlen3] at hi
    obtain ⟨⟨c0, x0⟩, ⟨c1, x1⟩, ⟨c2, x2⟩⟩ := iov_read hIr i hi
    simp only [List.getElem_map, ev]
    exact ⟨c0, c1, c2, x0, x1, x2⟩
  rintro _ ⟨r4, ps4, rfl, k4⟩
  have E4 : ∀ j : BitVec 5, (j.toNat < 8 ∨ 16 ≤ j.toNat) → r4 j = r j :=
    fun j hj => (k4 j (nm_mid j _ (by decide) hj)).trans (E3 j hj)
  rw [hal2]
  by_cases ho : g.vs.any (fun w => decide (w.mode = .overlap)) = true
  · rw [if_pos ho]
    have hce := ov_alias (k := k) (x := x) hsz ho
    exact ov_alias_err hE g.q hrun hC halS hmE (hput r4 _ hce E4) (hoomE _ hce)
  rw [if_neg ho]
  have hno : g.vs.any (fun w => decide (w.mode = .overlap)) = false := by simpa using ho
  have hno' : ¬ g.vs.any (fun w => decide (w.mode = .overlap)) = true := ho
  have hnoal : ∀ w ∈ g.vs, w.NoAlias := by
    intro w hw h
    have := List.any_eq_false.mp hno w hw
    simp [h] at this
  have hiof : ∀ w ∈ g.vs, IoF w := by
    intro w hw
    obtain ⟨a, b, c⟩ := hio1 w hw
    refine ⟨a, b, c, fun h => ?_⟩
    have := List.any_eq_false.mp hno w hw
    simp [h] at this
  have hsr : SegR (g.vs.map segOf) := by
    have h1 := hIo
    rw [iovecsPre_split g.vs hiof] at h1
    exact WImp.sat (seg_rng _) (B.within_split' h1)
  -- the copy
  have hbs : (g.vs.flatMap (·.iovecBytes)).length = 24 * g.vs.length := flat_len _ 24 iovecBytes_len _
  have hnn : (BitVec.ofNat 64 g.vs.length).toNat = g.vs.length := ofNat_toNat_lt _ (by omega)
  have hb8 : (g.vs.flatMap (·.iovecBytes)).length + 8 < 2 ^ 64 := by rw [hbs]; omega
  have regs : ∀ r' : BitVec 5 → BitVec 64, K19 r' (RCopy r4) →
      r' 19#5 = lenp ∧ r' 20#5 = BitVec.ofNat 64 g.vs.length ∧ r' 21#5 = iv ∧
      r' 24#5 = BitVec.ofNat 64 (24 * g.vs.length) ∧ r' 28#5 = ctx ∧ r' 23#5 = np ∧
      (r' 22#5).toNat = g.nonce.length ∧ r' 25#5 = av ∧ r' 26#5 = BitVec.ofNat 64 g.as.length := by
    intro r' kr
    obtain ⟨q28, q23, q26, q22, q25, q19, q20, q21, q24⟩ := rcopy_regs kr
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [q19, E4 19#5 (by decide), p19]
    · rw [q20, E4 20#5 (by decide), p20]
    · rw [q21, E4 21#5 (by decide), p21]
    · rw [q24, E4 24#5 (by decide), p24]
    · rw [q28, E4 0#5 (by decide), p0]
    · rw [q23, E4 4#5 (by decide), p4]
    · rw [q22, E4 5#5 (by decide)]; exact p5
    · rw [q25, E4 6#5 (by decide), p6]
    · rw [q26, E4 7#5 (by decide), p7]
  have c0 : r4 0#5 = ctx := by rw [E4 0#5 (by decide), p0]
  have c20 : r4 20#5 = BitVec.ofNat 64 g.vs.length := by rw [E4 20#5 (by decide), p20]
  have c21 : r4 21#5 = iv := by rw [E4 21#5 (by decide), p21]
  by_cases h16 : g.vs.length ≤ 16
  · -- inline
    have e4l : W (libState repC env g.q) ⊢
        (if (BitVec.ofNat 64 g.vs.length).toNat ≤ 16 then SepProp.emp else libState repC env g.q) ∗
          W (libState repC env g.q) := by
      rw [hnn, if_pos h16, emp_sepConj]; exact Entails.refl _
    have hmc := shuffle_c0 hm (loc_split _) (area_split1 _) (ar_ent _ _ _ _ _ _) e4l
    have hap : ¬ ((T - 528#64 + 0x70#64 + 16#64).toNat <
        (iv + BitVec.ofNat 64 (g.vs.flatMap (·.iovecBytes)).length).toNat ∧
        iv.toNat < (T - 528#64 + 0x70#64 + 16#64).toNat) :=
      sat_apart (pick_apart hmc) (by decide) (by decide) (by omega)
    refine ov_copy hE k g.roI (g.vs.flatMap (·.iovecBytes)) g.q hrun hC halS hctx c0 hrc hrt c20 c21
      (by rw [hbs, hnn]) hb8 ?_ hmc ?_ ?_
    · exact hap
    · intro s2 r' ps' m' v' hr2 hC2 hm2 kr vk
      unfold CopyPostX at hm2
      rw [hnn, if_pos h16] at hm2
      obtain ⟨hw, hm3⟩ := shuffle_inl hm2 (area_split2 _) (io_ent hiof)
        (Entails.of_eq (by rw [recs_full]) :
          ((T - 528#64 + 0x70#64 + 16#64) ↦ₛ g.vs.flatMap (·.iovecBytes)) ⊢
            ((T - 528#64 + 0x70#64 + 16#64) ↦ₛ recs (g.vs.map segOf) (lensOf (g.vs.map segOf))))
        (cell_mv (by bv_omega) : ((T - 528#64 + 0x70#64 + 0x190#64) ↦ₛ
            [(BitVec.ofNat 64 g.vs.length).truncate 8]) ⊢
          ((T - 528#64 + 0x200#64) ↦ₛ [(BitVec.ofNat 64 g.vs.length).truncate 8]))
      obtain ⟨h19, h20, h21, h24, h28, h23, h22, h25, h26⟩ := regs r' kr
      refine ov_after_copy hE (ov_disp_ok hE k) (fun X => ChachaPolyPubfam.Arm.within_elim X) hT halT
        hrngF hbl hn hctx hsz hno hnoal hvf hiof hsr hn24 hlc e0 e1 e3 e4 e6 ?_ (by simp) ?_ ?_
        (VK.trans vk hv0) hr2 hC2 (by rw [hw]; decide) h19 h20 h21 h24 h28 h23 h22 h25 h26 hm3
      · rw [if_pos rfl]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        omega
      · rw [if_pos rfl, emp_sepConj, hbs]
        refine Entails.trans (memRegion_merge _ _ _ _ rfl (by omega) (by omega)) ?_
        rw [show 24 * g.vs.length + (384 - 24 * g.vs.length) = 384 by omega]
        exact reg_mv (by bv_omega)
      · intro _
        unfold UserSpace.Range
        bv_omega
    · intro h' _ _ _
      exact absurd h' (by rw [hnn]; omega)
  · -- heap
    have e4h : W (libState repC env g.q) ⊢
        (if (BitVec.ofNat 64 g.vs.length).toNat ≤ 16 then SepProp.emp else libState repC env g.q) ∗
          SepProp.emp := by
      rw [hnn, if_neg h16, sepConj_emp]; exact ChachaPolyPubfam.Arm.within_elim _
    have hmc := shuffle_c0 hm (loc_split _) (area_split1 _) (ar_ent _ _ _ _ _ _) e4h
    have hap : ¬ ((T - 528#64 + 0x70#64 + 16#64).toNat <
        (iv + BitVec.ofNat 64 (g.vs.flatMap (·.iovecBytes)).length).toNat ∧
        iv.toNat < (T - 528#64 + 0x70#64 + 16#64).toNat) :=
      sat_apart (pick_apart hmc) (by decide) (by decide) (by omega)
    have hne : BitVec.ofNat 64 g.vs.length ≠ 0#64 := by
      intro h; rw [h] at hnn; simp at hnn; omega
    have hall : OpenvAllocates g := ⟨hsz, by omega, hno'⟩
    refine ov_copy hE k g.roI (g.vs.flatMap (·.iovecBytes)) g.q hrun hC halS hctx c0 hrc hrt c20 c21
      (by rw [hbs, hnn]) hb8 ?_ hmc ?_ ?_
    · exact hap
    · intro s2 r' ps' m' v' hr2 hC2 hm2 kr vk
      unfold CopyPostX at hm2
      rw [hnn, if_neg h16] at hm2
      obtain ⟨p, hm3⟩ := pull_ex3 hm2
      obtain ⟨h19, h20, h21, h24, h28, h23, h22, h25, h26⟩ := regs r' kr
      by_cases hp : p = 0#64
      · subst hp
        rw [if_pos rfl] at hm3
        obtain ⟨hw, hm4⟩ := shuffle_mf hm3 rfl
          (Blk := if (0#64 : BitVec 64) = 0#64 then SepProp.emp else
            opensslBlock env.A 0#64 0 ∗ memRegion 0#64 0) (by simp) (frA _)
          (cell_mv (by bv_omega) : ((T - 528#64 + 0x70#64 + 0x190#64) ↦ₛ [0#8]) ⊢
            ((T - 528#64 + 0x200#64) ↦ₛ [0#8]))
          (reg_mv (by bv_omega) : memRegion (T - 528#64 + 0x70#64 + 16#64) 384 ⊢
            memRegion (T - 528#64 + 0x80#64) 384)
        refine go hP hr2 hC2 slO 110 _ (by rfl) (ex_tbz0 0#5 (by decide) _) ?_
        rw [if_pos (by simp [hw.1]), Abr env.pl 8640 8888 _ (by decide)]
        exact ov_fail_tail hE hT halT keep_of hIoC hvf hn24 hlc (loc_joinB (S := T - 528#64))
          (fun sf m1 h0 h' => ov_post_mf hw.2 hall h0 e0 e1 e3 e4 e6 h') (VK.trans vk hv0) hr2 hC2
          h19 h20 h21 h24 hm4
      · rw [if_neg hp] at hm3
        obtain ⟨hw, hm4⟩ := shuffle_heap hm3 rfl (area_split2 _) (io_ent hiof)
          (Entails.of_eq (by rw [recs_full]) : (p ↦ₛ g.vs.flatMap (·.iovecBytes)) ⊢
            (p ↦ₛ recs (g.vs.map segOf) (lensOf (g.vs.map segOf))))
          (cell_mv (by bv_omega) : ((T - 528#64 + 0x70#64 + 0x190#64) ↦ₛ [0#8]) ⊢
            ((T - 528#64 + 0x200#64) ↦ₛ [0#8]))
        refine ov_after_copy hE (Lf := fun X => X) (ov_disp_heap hE k) (fun X => Entails.refl X) hT
          halT hrngF hbl hn hctx hsz hno hnoal hvf hiof hsr hn24 hlc e0 e1 e3 e4 e6 (p := p)
          (hc := BitVec.ofNat 64 g.vs.length) (cb := 0#8) (arr := p) (by rw [if_neg hne])
          (by rw [if_neg hne]) ?_ ?_ (VK.trans vk hv0) hr2 hC2 (by rw [hw.1]; decide) h19 h20 h21 h24
          h28 h23 h22 h25 h26 hm4
        · rw [if_neg hp, hbs, show T - 528#64 + 0x70#64 + 16#64 = T - 528#64 + 0x80#64 by bv_omega]
          exact Entails.of_eq (by ac_rfl)
        · intro _
          rw [← hbs]; exact hw.2
    · intro _ sf hs hG
      refine ov_oom (Or.inl hall) hs ?_
      repeat' replace hG := sat_right hG
      exact hG

/-! # Part G: `EVP_AEAD_CTX_openv` meets `ovCoreSpec`

The entry: the precondition unpacked, the frame split (the 96 bytes of saved registers, 528 bytes
of locals, 5424 bytes for the callees), the prologue (`ov_pro`), then `ov_run`. -/
theorem look_ov : lookup "EVP_AEAD_CTX_openv" bsslAeadText.symbols = some 0x2008 := by
  unfold bsslAeadText; decide +kernel

theorem mem_ov : "EVP_AEAD_CTX_openv" ∈ bsslAeadText.symbols.map Prod.fst := by
  unfold bsslAeadText; decide +kernel

/-- The pieces of the precondition, each with its `within`. -/
theorem unpackG {p1 p2 : Prop} {Cx Ar Io Ad Lp Nc Lib Fr Le R : SepProp} {m : Memory}
    (h : m ⊨ W ((⌜p1⌝ ∗ ⌜p2⌝ ∗ Cx ∗ Ar ∗ Io ∗ Ad ∗ Lp ∗ Nc ∗ Lib ∗ Fr) ∗ Le) ∗ R) :
    p1 ∧ p2 ∧ m ⊨ W Cx ∗ W Ar ∗ W Io ∗ W Ad ∗ W Lp ∗ W Nc ∗ W Lib ∗ W Fr ∗ W Le ∗ R := by
  have h1 := B.within_split' h
  have h2 := B.within_split' h1
  obtain ⟨hp1, h3⟩ := B.within_pure h2
  have h4 := B.within_split' h3
  obtain ⟨hp2, h5⟩ := B.within_pure h4
  refine ⟨hp1, hp2, ?_⟩
  have h6 := wsplit_back h5
  have h7 := wsplit_back h6
  have h8 := wsplit_back h7
  have h9 := wsplit_back h8
  have h10 := wsplit_back h9
  have h11 := wsplit_back h10
  have h12 := wsplit_back h11
  exact Satisfies.of_eq h12 (by ac_rfl)

theorem picksG {m : Memory} {A1 A2 A3 A4 A5 A6 A7 A8 A9 R : SepProp}
    (h : m ⊨ A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ R) :
    (∃ F, m ⊨ A2 ∗ F) ∧ (∃ F, m ⊨ A3 ∗ F) ∧ (∃ F, m ⊨ A4 ∗ F) ∧ (∃ F, m ⊨ A8 ∗ F) ∧
      (∃ F, m ⊨ A9 ∗ F) :=
  ⟨⟨_, Satisfies.of_eq h (by ac_rfl : _ = A2 ∗ (A1 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ R))⟩,
   ⟨_, Satisfies.of_eq h (by ac_rfl : _ = A3 ∗ (A1 ∗ A2 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ R))⟩,
   ⟨_, Satisfies.of_eq h (by ac_rfl : _ = A4 ∗ (A1 ∗ A2 ∗ A3 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ A9 ∗ R))⟩,
   ⟨_, Satisfies.of_eq h (by ac_rfl : _ = A8 ∗ (A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A9 ∗ R))⟩,
   ⟨_, Satisfies.of_eq h (by ac_rfl : _ = A9 ∗ (A1 ∗ A2 ∗ A3 ∗ A4 ∗ A5 ∗ A6 ∗ A7 ∗ A8 ∗ R))⟩⟩

/-- The frame, the lent data and the length cell out of their `within`. -/
theorem entry_mem {m : Memory} {Cx Ar Io Ad Lp Nc Lib Fr Le R : SepProp}
    (h : m ⊨ W Cx ∗ W Ar ∗ W Io ∗ W Ad ∗ W Lp ∗ W Nc ∗ W Lib ∗ W Fr ∗ W Le ∗ R) :
    m ⊨ Fr ∗ W Cx ∗ W Ar ∗ W Io ∗ W Ad ∗ Lp ∗ W Nc ∗ W Lib ∗ Le ∗ R := by
  have h1 := B.unwithin (Satisfies.of_eq h (by ac_rfl) : m ⊨ W Fr ∗ (W Cx ∗ W Ar ∗ W Io ∗ W Ad ∗
    W Lp ∗ W Nc ∗ W Lib ∗ W Le ∗ R))
  have h2 := B.unwithin (Satisfies.of_eq h1 (by ac_rfl) : m ⊨ W Le ∗ (Fr ∗ W Cx ∗ W Ar ∗ W Io ∗ W Ad ∗
    W Lp ∗ W Nc ∗ W Lib ∗ R))
  have h3 := B.unwithin (Satisfies.of_eq h2 (by ac_rfl) : m ⊨ W Lp ∗ (Le ∗ Fr ∗ W Cx ∗ W Ar ∗ W Io ∗
    W Ad ∗ W Nc ∗ W Lib ∗ R))
  exact Satisfies.of_eq h3 (by ac_rfl)

/-- The frame split: callee area, locals, saved registers. -/
theorem entry_split {m : Memory} {sp : BitVec 64} {Cx Ar Io Ad Lp Nc Lib Le R : SepProp}
    (h : m ⊨ memRegion (sp - 6048#64) 6048 ∗ Cx ∗ Ar ∗ Io ∗ Ad ∗ Lp ∗ Nc ∗ Lib ∗ Le ∗ R) :
    m ⊨ memRegion (sp - 96#64) 96 ∗ (memRegion (sp - 96#64 - 528#64) 528 ∗
      memRegion (sp - 96#64 - 528#64 - 5424#64) 5424 ∗ Cx ∗ Ar ∗ Io ∗ Ad ∗ Lp ∗ Nc ∗ Lib ∗ Le ∗ R) := by
  have h1 := sat_split (a := sp - 6048#64) 5424 624 (by omega) h
  rw [show sp - 6048#64 + BitVec.ofNat 64 5424 = sp - 96#64 - 528#64 by bv_omega,
    show sp - 6048#64 = sp - 96#64 - 528#64 - 5424#64 by bv_omega] at h1
  have h2 := sat_split (a := sp - 96#64 - 528#64) 528 96 (by omega)
    (Satisfies.of_eq h1 (by ac_rfl) : m ⊨ memRegion (sp - 96#64 - 528#64) (528 + 96) ∗
      (memRegion (sp - 96#64 - 528#64 - 5424#64) 5424 ∗ Cx ∗ Ar ∗ Io ∗ Ad ∗ Lp ∗ Nc ∗ Lib ∗ Le ∗ R))
  rw [show sp - 96#64 - 528#64 + BitVec.ofNat 64 528 = sp - 96#64 by bv_omega] at h2
  exact Satisfies.of_eq h2 (by ac_rfl)

theorem ovCore_ok (k : Kind) : internalOk "EVP_AEAD_CTX_openv" (ovCoreSpec k) := by
  refine internalOk_of 0x2008 look_ov mem_ov (codeOk_of' fun cpu env ex xg R s0 hE hw => ?_)
  obtain ⟨x, g⟩ := xg
  obtain ⟨hEnv, hpc, hrun, -, hal, hCL⟩ := hE
  have hP := placeable hEnv
  refine Reach.congr (start hpc).symm ?_
  simp only [ovCoreSpec, ctxOpenvSpec, Spec.allowOomWhen, ov_fr, frame, stackFrame] at hw
  obtain ⟨hn, ⟨hctx, hx2, hx5, hlc, hx7⟩, hm0⟩ := unpackG hw
  have haad : ∀ a ∈ g.as, a.bytes.length < 2 ^ 64 := by
    obtain ⟨-, -, ⟨F3, hAd⟩, -, -⟩ := picksG hm0
    exact WImp.sat (aad_len s0 [] (by simp) g.as) hAd
  rw [aadPre_noIn s0 [] g.as hn.2, argPre_noIn hn.1] at hm0
  generalize e0 : s0.readReg64 .x0 = ctx at hm0
  generalize e1 : s0.readReg64 .x1 = iv at hm0
  generalize e3 : s0.readReg64 .x3 = lenp at hm0
  generalize e4 : s0.readReg64 .x4 = np at hm0
  generalize e6 : s0.readReg64 .x6 = av at hm0
  obtain ⟨⟨F1, hAr⟩, ⟨F2, hIo⟩, -, ⟨F4, hFr⟩, ⟨F5, hLe⟩⟩ := picksG hm0
  obtain ⟨hvf, hal2⟩ := WImp.sat (iovecsPre_facts g.vs) hIo
  unfold arraysPre at hAr
  have hAr2 := B.within_split' hAr
  have hn48 : 24 * g.vs.length ≤ 2 ^ 48 := by
    rcases Nat.eq_zero_or_pos g.vs.length with h0 | h0
    · rw [h0]; decide
    · have := B.rng_bytesIn hAr2 (by rw [flat_len _ 24 iovecBytes_len]; omega)
      unfold UserSpace.Range at this
      rw [flat_len _ 24 iovecBytes_len] at this
      omega
  have hn16 : 16 * g.as.length < 2 ^ 64 := by
    rcases Nat.eq_zero_or_pos g.as.length with h0 | h0
    · rw [h0]; decide
    · have := B.rng_bytesIn (sat_swap hAr2) (by rw [flat_len _ 16 ivecBytes_len]; omega)
      unfold UserSpace.Range at this
      rw [flat_len _ 16 ivecBytes_len] at this
      omega
  have hrngF := B.rng_memRegion hFr (by decide)
  unfold UserSpace.Range at hrngF
  have hbl := bnd_lent hLe
  have hr2 : (s0.regs.regs 2#5).toNat = g.vs.length := hx2
  have hx2' : s0.regs.regs 2#5 = BitVec.ofNat 64 g.vs.length := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hr2
  have hx7' : s0.regs.regs 7#5 = BitVec.ofNat 64 g.as.length := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, ← (hx7 : (s0.regs.regs 7#5).toNat = g.as.length),
      Nat.mod_eq_of_lt (BitVec.isLt _)]
    rfl
  have hm1 := entry_split (entry_mem hm0)
  refine ov_pro hP hrun hCL hal hm1 (fun m1 r1 hC1 hm2 pr => ?_)
  obtain ⟨p20, p19, p21, p24, -, pk⟩ := pr
  have hT : s0.sp - 96#64 + 96#64 = s0.sp := by bv_omega
  have halT : (s0.sp - 96#64) &&& 0b1111#64 = 0#64 := align_sub s0.sp 96 (by decide) (by decide) hal
  have hrng' : (s0.sp - 96#64 - 528#64 - 5424#64).toNat + 6048 ≤ 2 ^ 48 := by
    rw [show s0.sp - 96#64 - 528#64 - 5424#64 = s0.sp - 6048#64 by bv_omega]; exact hrngF
  exact ov_run hEnv k hT halT hrng' hbl hn hctx hvf hal2 haad hn48 hn16 hlc e0 e1 e3 e4 e6 (VK.refl _)
    hrun hC1 (by rw [pk 0#5 (by decide), ← e0]; rfl) (by rw [pk 2#5 (by decide), hx2'])
    (by rw [pk 4#5 (by decide), ← e4]; rfl) (by rw [pk 5#5 (by decide)]; exact hx5)
    (by rw [pk 6#5 (by decide), ← e6]; rfl) (by rw [pk 7#5 (by decide), hx7'])
    (by rw [p19, ← e3]; rfl) (by rw [p20, hx2']) (by rw [p21, ← e1]; rfl) (by rw [p24, hr2])
    (Satisfies.of_eq hm2 (by ac_rfl))

end ChachaPolyPubfam.Open.PartG
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open.PartG
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw ChachaPolyPubfam.Open.PartE
/-! # Part G: `EVP_AEAD_CTX_openv` meets its public contract

`openv_pub`, restated verbatim from `OpenBP`. The public contract `ctxOpenvSpec` follows from
`ovCoreSpec` (`PartG_Entry`): with `rs = []` an argument `inside` written memory must be empty, so it
may as well be `own false` (`normO`), and then no argument is inside (`NoIn`). The consequence rule
and the normalisation follow Part B's (copied, not imported: Part B is of the seal family). -/
/-! ## Consequence rule for `codeOk` -/
theorem codeOk_weakenO {α β : Type} {entry : Placement → BitVec 64}
    {S1 : V2.Cpu → LibEnv → Spec α} {S2 : V2.Cpu → LibEnv → Spec β}
    (f : β → α) (G : β → State → Prop) (h : codeOk entry S1)
    (hpre : ∀ cpu env y s0 (hh : Heap), ((S2 cpu env).pre y s0).holds hh →
      ((S1 cpu env).pre (f y) s0).holds hh ∧ G y s0)
    (hpost : ∀ cpu env y s0 sf, G y s0 → (S1 cpu env).post (f y) s0 sf ⊢ (S2 cpu env).post y s0 sf)
    (hpan : ∀ cpu env y s0 sf, G y s0 →
      (S1 cpu env).onPanic (f y) s0 sf ⊢ (S2 cpu env).onPanic y s0 sf)
    (hexit : ∀ cpu env y c s0 sf, G y s0 →
      (S1 cpu env).onExit (f y) c s0 sf ⊢ (S2 cpu env).onExit y c s0 sf)
    (hoom : ∀ cpu env y s0 sf, G y s0 →
      (S1 cpu env).onOom (f y) s0 sf ⊢ (S2 cpu env).onOom y s0 sf) :
    codeOk entry S2 := by
  intro cpu env ex hE y R s0 hpc hrun hp hal
  have key : ∀ hh, ((UserSpace.Spec.within (withData env.pl (S2 cpu env))).pre y s0).holds hh →
      ((UserSpace.Spec.within (withData env.pl (S1 cpu env))).pre (f y) s0).holds hh ∧ G y s0 := by
    rintro hh ⟨⟨ha, hb, hd, hu, hpa, hpb⟩, hok⟩
    obtain ⟨h1, h2⟩ := hpre cpu env y s0 ha hpa
    exact ⟨⟨⟨ha, hb, hd, hu, h1, hpb⟩, hok⟩, h2⟩
  obtain ⟨hh, ⟨h1, h2, hd, hu, hp1, hp2⟩, hm⟩ := hp
  have hG := (key h1 hp1).2
  have hp' : s0.mem ⊨ (UserSpace.Spec.within (withData env.pl (S1 cpu env))).pre (f y) s0 ∗ R :=
    ⟨hh, ⟨h1, h2, hd, hu, (key h1 hp1).1, hp2⟩, hm⟩
  intro hCL
  obtain ⟨sf, hst, hout⟩ := h cpu env ex hE (f y) R s0 hpc hrun hp' hal hCL
  refine ⟨sf, hst, ?_⟩
  rcases hout with ⟨o1, o2, o3⟩ | ⟨o1, o3⟩ | ⟨c, o1, o3⟩ | ⟨o1, o3⟩
  · exact Or.inl ⟨o1, o2, Satisfies.mono (sepConj_mono
      (sepConj_mono (hpost cpu env y s0 sf hG) (Entails.refl _)) (Entails.refl _)) o3⟩
  · exact Or.inr (Or.inl ⟨o1, Satisfies.mono (sepConj_mono (hpan cpu env y s0 sf hG) (Entails.refl _)) o3⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨c, o1,
      Satisfies.mono (sepConj_mono (hexit cpu env y c s0 sf hG) (Entails.refl _)) o3⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨o1,
      Satisfies.mono (sepConj_mono (hoom cpu env y s0 sf hG) (Entails.refl _)) o3⟩))

/-! ## Normalising the arguments -/
/-- `inside` becomes `own false`. -/
def normAtO : ArgAt → ArgAt
  | .inside => .own false
  | a => a

def normChunkO (c : AadChunk) : AadChunk := { c with at_ := normAtO c.at_ }

/-- The ghost with every argument `normAtO`. -/
def normO (g : VecG) : VecG :=
  { g with as := g.as.map normChunkO, nonceAt := normAtO g.nonceAt }

/-- What a precondition with `rs = []` says of the arguments `inside`: they are empty. -/
def EmptyInsideO (g : VecG) : Prop :=
  (g.nonceAt = .inside → g.nonce = []) ∧ ∀ a ∈ g.as, a.at_ = .inside → a.bytes = []

theorem normAtO_ne (a : ArgAt) : normAtO a ≠ .inside := by
  cases a <;> simp [normAtO]

theorem noIn_normO (g : VecG) : NoIn (normO g) := by
  refine ⟨normAtO_ne _, fun a ha => ?_⟩
  simp only [normO, List.mem_map] at ha
  obtain ⟨c, _, rfl⟩ := ha
  exact normAtO_ne _

theorem readInside_nilO {s0 : State} {a : BitVec 64} {bs : List (BitVec 8)}
    (h : ReadInside s0 a bs []) : bs = [] := by
  rcases bs with _ | ⟨b, bs⟩
  · rfl
  · obtain ⟨r, hr, _⟩ := h.2 0 (by simp)
    simp at hr

theorem argPre_normO (at_ : ArgAt) (s0 : State) (rs : List (BitVec 64 × Nat)) (a : BitVec 64)
    (bs : List (BitVec 8)) (hh : Heap) (h : (argPre at_ s0 [] a bs).holds hh) :
    (argPre (normAtO at_) s0 rs a bs).holds hh ∧ (at_ = .inside → bs = []) := by
  cases at_ with
  | own ro => exact ⟨h, fun e => by cases e⟩
  | inside =>
    obtain ⟨he, hr⟩ := h
    have := readInside_nilO hr
    subst this
    exact ⟨he, fun _ => rfl⟩

theorem argPost_normO (at_ : ArgAt) (a : BitVec 64) (bs : List (BitVec 8))
    (h : at_ = .inside → bs = []) : argPost (normAtO at_) a bs ⊢ argPost at_ a bs := by
  cases at_ with
  | own ro => exact Entails.refl _
  | inside =>
    rw [h rfl]
    exact Entails.refl _

theorem sepAll_consO (p : SepProp) (ps : List SepProp) : sepAll (p :: ps) = p ∗ sepAll ps := by
  cases ps with
  | nil => simp only [sepAll]; rw [sepConj_emp]
  | cons q qs => rfl

theorem aadPre_normO (s0 : State) (rs : List (BitVec 64 × Nat)) :
    ∀ (as : List AadChunk) (hh : Heap), (aadPre s0 [] as).holds hh →
      (aadPre s0 rs (as.map normChunkO)).holds hh ∧ ∀ a ∈ as, a.at_ = .inside → a.bytes = []
  | [], hh, h => ⟨h, by simp⟩
  | c :: cs, hh, h => by
    simp only [aadPre, List.map_cons, sepAll_consO] at h ⊢
    obtain ⟨h1, h2, hd, hu, hp1, hp2⟩ := h
    obtain ⟨q1, e1⟩ := argPre_normO c.at_ s0 rs c.addr c.bytes h1 hp1
    obtain ⟨q2, e2⟩ := aadPre_normO s0 rs cs h2 hp2
    refine ⟨⟨h1, h2, hd, hu, q1, q2⟩, ?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact e1
    · exact e2 a ha

theorem aadPost_normO : ∀ (as : List AadChunk), (∀ a ∈ as, a.at_ = .inside → a.bytes = []) →
    aadPost (as.map normChunkO) ⊢ aadPost as
  | [], _ => Entails.refl _
  | c :: cs, h => by
    simp only [aadPost, List.map_cons, sepAll_consO]
    exact sepConj_mono (argPost_normO c.at_ c.addr c.bytes (h c (by simp)))
      (aadPost_normO cs fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem aadOf_normO (as : List AadChunk) : aadOf (as.map normChunkO) = aadOf as := by
  simp [aadOf, normChunkO, List.flatMap_map]

theorem ivec_normO (as : List AadChunk) :
    (as.map normChunkO).flatMap (·.ivecBytes) = as.flatMap (·.ivecBytes) := by
  simp [normChunkO, AadChunk.ivecBytes, List.flatMap_map]

theorem err_normO (k : Kind) (x : CtxG) (g : VecG) : ctxOpenvErr k x (normO g) = ctxOpenvErr k x g := by
  simp only [ctxOpenvErr, VecG.Sized, normO, aadOf_normO]

theorem alloc_normO (g : VecG) : OpenvAllocates (normO g) = OpenvAllocates g := by
  simp only [OpenvAllocates, VecG.Sized, normO, aadOf_normO]

theorem arr_normO (g : VecG) (iv av : BitVec 64) :
    arraysPre (normO g).roI (normO g).roA iv av (normO g).vs (normO g).as =
      arraysPre g.roI g.roA iv av g.vs g.as := by
  simp only [normO, arraysPre, ivec_normO]

theorem exports_openv : "EVP_AEAD_CTX_openv" ∈ lib.exports := by decide

theorem pre_normO (k : Kind) (cpu : V2.Cpu) (env : LibEnv) (x : CtxG) (g : VecG) (s0 : State)
    (hh : Heap) (h : ((ctxOpenvSpec (fr "EVP_AEAD_CTX_openv") repC k cpu env).pre (x, g) s0).holds hh) :
    ((ovCoreSpec k cpu env).pre (x, normO g) s0).holds hh ∧ EmptyInsideO g := by
  simp only [ctxOpenvSpec, Spec.allowOomWhen] at h
  have hG : EmptyInsideO g := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ha, _, _, _, hA,
      _, _, _, _, _, hn, _, _, _, hN, _⟩ := h
    exact ⟨fun e => (argPre_normO _ s0 [] _ _ hn hN).2 e, (aadPre_normO s0 [] g.as ha hA).2⟩
  refine ⟨?_, hG⟩
  simp only [ovCoreSpec, ctxOpenvSpec, Spec.allowOomWhen]
  rw [pure_sepConj_eq _ (noIn_normO g), arr_normO]
  have hpure : ∀ hh : Heap, (⌜CtxOk env.pl k x.key x.tl x.c ∧ (s0.readReg64 .x2).toNat = g.vs.length ∧
        (s0.readReg64 .x5).toNat = g.nonce.length ∧ g.lenCell.length = 8 ∧
        (s0.readReg64 .x7).toNat = g.as.length⌝ : SepProp).holds hh →
      (⌜CtxOk env.pl k x.key x.tl x.c ∧ (s0.readReg64 .x2).toNat = (normO g).vs.length ∧
        (s0.readReg64 .x5).toNat = (normO g).nonce.length ∧ (normO g).lenCell.length = 8 ∧
        (s0.readReg64 .x7).toNat = (normO g).as.length⌝ : SepProp).holds hh := by
    intro hh h1
    simpa [normO] using h1
  exact sepConj_mono hpure (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
    (sepConj_mono (Entails.refl _) (sepConj_mono (fun hh hp => (aadPre_normO s0 _ g.as hh hp).1)
    (sepConj_mono (Entails.refl _) (sepConj_mono (fun hh hp => (argPre_normO _ s0 _ _ _ hh hp).1)
    (Entails.refl _))))))) hh h

theorem post_normO (k : Kind) (cpu : V2.Cpu) (env : LibEnv) (x : CtxG) (g : VecG) (s0 sf : State)
    (hG : EmptyInsideO g) :
    (ovCoreSpec k cpu env).post (x, normO g) s0 sf ⊢
      (ctxOpenvSpec (fr "EVP_AEAD_CTX_openv") repC k cpu env).post (x, g) s0 sf := by
  simp only [ovCoreSpec, ctxOpenvSpec, Spec.allowOomWhen, err_normO, alloc_normO, arr_normO]
  exact sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
    (sepConj_mono (aadPost_normO g.as hG.2) (sepConj_mono (argPost_normO g.nonceAt _ g.nonce hG.1)
      (Entails.refl _))))

/-- Part G. -/
theorem openv_pub (k : Kind) :
    publicOk "EVP_AEAD_CTX_openv" (ctxOpenvSpec (fr "EVP_AEAD_CTX_openv") repC k) := by
  refine ⟨exports_openv, (ovCore_ok k).1, ?_⟩
  refine codeOk_weakenO (fun y => (y.1, normO y.2)) (fun y _ => EmptyInsideO y.2) (ovCore_ok k).2
    (fun cpu env y s0 hh h => pre_normO k cpu env y.1 y.2 s0 hh h)
    (fun cpu env y s0 sf hG => post_normO k cpu env y.1 y.2 s0 sf hG)
    (fun _ _ _ _ _ _ => Entails.refl _) (fun _ _ _ _ _ _ _ => Entails.refl _) ?_
  intro cpu env y s0 sf _
  simp only [ovCoreSpec, ctxOpenvSpec, Spec.allowOomWhen, err_normO, alloc_normO]
  exact Entails.refl _

end ChachaPolyPubfam.Open.PartG
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace ChachaPolyPubfam.Open
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw
alias openv_pub := ChachaPolyPubfam.Open.PartG.openv_pub

end ChachaPolyPubfam.Open
end

section
set_option autoImplicit false
set_option maxRecDepth 100000
open ChachaPolyPubfam
open ChachaPolyPubfam.Open
open Arm64 Arm64.Obj ChachaPolyBoringssl ChachaPolyBoringsslV2 ChachaPolyFw
theorem solution :
    ∀ k : Kind,
      publicOk "EVP_AEAD_CTX_openv" (ctxOpenvSpec (fr "EVP_AEAD_CTX_openv") repC k) := by
  exact fun k => ChachaPolyPubfam.Open.openv_pub k
end

