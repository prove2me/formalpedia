-- Prove2me | solution 1 for AesGcmDebianCt.ctPublicCallOk_CRYPTO_gcm128_aad
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T01:55:07.293853+00:00
-- url     : https://prove2.me/submissions/7b4a5092-62d9-4cb0-9118-02062d432b05

import Definitions.hex_ff.hex_d5.Def_AesGcmDebianCt_Spec
import Mathlib.Tactic.IntervalCases
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Definitions.hex_69.hex_9a.Def_AesGcmDebianCt_Calls
import Theorems.hex_35.hex_ed.Thm_AesGcmDebianCt_ctPublicCallOk_gcm_ghash_v8
import Theorems.hex_35.hex_56.Thm_AesGcmDebianCt_ctPublicCallOk_gcm_gmult_v8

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

namespace AesGcmCtFw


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

theorem ex_strb_reg (t n k : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    (hw : m.canWrite (r n + r k) 1 = true) :
    execInstWithSvc svc (.str .B8 (.gpr t) (.RegOffset (.gpr n) (.gpr k) .UXTX 0))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write8 (r n + r k) ((r t).truncate 8)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, extendVal, hw, ht, hn,
    hk, Memory.writeSized, AddrMode.baseReg]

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

theorem ex_ldrb_reg (t n k : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    (hr : m.canRead (r n + r k) 1 = true) :
    execInstWithSvc svc (.ldr .W32 .B8 false (.gpr t) (.RegOffset (.gpr n) (.gpr k) .UXTX 0))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r t ((m.read8 (r n + r k)).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, extendVal, hr, ht,
    hn, hk, Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_movz64 (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 16) :
    execInstWithSvc svc (.moveWide .W64 .MOVZ (.gpr d) imm 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, execMoveWide, State.writeReg, hd]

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

theorem ex_blr (svc : State → State) (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64)
    (sp : BitVec 64) (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128) (n : BitVec 5)
    (hn : n ≠ 31#5) :
    execInstWithSvc svc (.blr (.gpr n)) (mkS s0 pc r sp ps m v) =
      mkS s0 (r n) (upd r 30#5 (pc + 4#64)) sp ps m v := by
  simp [execInstWithSvc, hn]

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

theorem frame64 (sp : BitVec 64) :
    stackFrameAt sp 64 = ∃∗ v0 : BitVec 64, ∃∗ v1 : BitVec 64, ∃∗ v2 : BitVec 64, ∃∗ v3 : BitVec 64,
      ∃∗ v4 : BitVec 64, ∃∗ v5 : BitVec 64, ∃∗ v6 : BitVec 64, ∃∗ v7 : BitVec 64,
      ((sp - 64#64) ↦₆₄ v0) ∗ ((sp - 56#64) ↦₆₄ v1) ∗ ((sp - 48#64) ↦₆₄ v2) ∗ ((sp - 40#64) ↦₆₄ v3) ∗
      ((sp - 32#64) ↦₆₄ v4) ∗ ((sp - 24#64) ↦₆₄ v5) ∗ ((sp - 16#64) ↦₆₄ v6) ∗ ((sp - 8#64) ↦₆₄ v7) :=
  rfl

/-! ## Stores and loads of single cells -/

/-! ## Words inside readable bytes -/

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


theorem bytesIn_false (a : BitVec 64) (bs : List (BitVec 8)) : bytesIn false a bs = (a ↦ₛ bs) := rfl

theorem uAt_unpack (v : BitVec 64) : uAt 8 (unpack64 v) 0 = v.toNat := by
  simp only [uAt, unpack64, List.range, List.range.loop, List.foldr_cons, List.foldr_nil,
    Nat.zero_add, List.getD_cons_zero, List.getD_cons_succ, BitVec.extractLsb'_toNat,
    Nat.shiftRight_eq_div_pow]
  have := v.isLt
  omega

/-! ## The provider table in the data object -/

end AesGcmCtFw
end

section
/-! # Two runs in lock step: the rules behind every constant-time proof of this mission

`Leakage.ObsEquiv prog arity stop₁ stop₂ s₁ s₂` says the runs from `s₁` and `s₂` reveal the same
observations and stop together. It is proved backwards, one step of both runs at a time:

* `oe_stop`: both runs have stopped;
* `oe_exec`: both runs fetch the same instruction at the same `pc`, it reveals the same values in
  both (`leakedValues`), and the successors are again observationally equivalent;
* `oe_hook`: both runs enter the same hooked function with the same revealed arguments, and the
  hook's results are observationally equivalent;
* `ct_of_rel`: a lemma of the shape "for every pair of related entry states and every continuation
  that is fine on related return states, the pair is fine" gives `ct_subroutine_ok`.

Stop conditions only need to agree on states with equal `pc`, `sp` and status (`StopCompat`);
`SubroutineStop a₁`, `SubroutineStop a₂` do when `a₁`, `a₂` agree on `lr` and `sp`
(`stopCompat_sub`). Loops are plain induction over the iteration index, and a call to a function of
the library is the callee's relational lemma applied with the caller's continuation. -/

set_option autoImplicit false

namespace AesGcmCtFw

open Arm64 Leakage

export AesGcmDebianCt (StopCompat)

/-! ## Determinism of a step -/

theorem externAt_none_of_fetch {p : Program} {m : Memory} {pc : BitVec 64} {i : Instr}
    (h : p.fetchMem m pc = some i) : p.externAt? pc = none := by
  unfold Program.fetchMem at h
  cases hx : p.externAt? pc with
  | none => rfl
  | some f => simp [hx] at h

theorem step_exec_eq {p : Program} {s s' : State} {i : Instr}
    (hf : p.fetchMem s.mem s.pc = some i) (hs : Step p s s') : s' = p.evalInst i s := by
  cases hs with
  | exec _ h_fetch => rw [hf] at h_fetch; cases h_fetch; rfl
  | halt_unmapped _ h_fetch => rw [hf] at h_fetch; cases h_fetch
  | externHook _ h_ext => rw [externAt_none_of_fetch hf] at h_ext; cases h_ext
  | extern_fault _ h_ext => rw [externAt_none_of_fetch hf] at h_ext; cases h_ext

/-! ## The observation of one step -/

theorem hookName_none {p : Program} {pc : BitVec 64} (h : p.externAt? pc = none) :
    hookName? p pc = none := by
  unfold Program.externAt? Program.hookAtOff? at h
  rw [Option.or_eq_none_iff] at h
  obtain ⟨h1, h2⟩ := h
  rw [List.findSome?_eq_none_iff] at h1 h2
  unfold hookName?
  rw [Option.or_eq_none_iff, List.findSome?_eq_none_iff, List.findSome?_eq_none_iff]
  constructor
  · rintro ⟨n, o⟩ hx
    have := h1 ⟨n, o⟩ hx
    by_cases ho : o = (pc - p.base).toNat <;> simp_all
  · rintro ⟨n, o⟩ hx
    have := h2 ⟨n, o⟩ hx
    by_cases ho : o = (pc - p.base).toNat <;> simp_all

theorem stepObs_exec {p : Program} {ar : String → Nat} {s : State} {i : Instr}
    (hf : p.fetchMem s.mem s.pc = some i) : stepObs p ar s = (s.pc, leakedValues i s) := by
  unfold stepObs
  rw [hookName_none (externAt_none_of_fetch hf), hf]

/-! ## Stop conditions -/

/-! ## Observational equivalence, backwards -/

section rules
variable {p : Program} {ar : String → Nat} {stop₁ stop₂ : State → Prop}


/-- One step of the simulation: the stops agree, the observations agree, and each step of the
first run is matched by a step of the second to states again included. -/
theorem obsIncluded_of_step {s₁ s₂ : State} (hstop : stop₁ s₁ ↔ stop₂ s₂)
    (hobs : stepObs p ar s₁ = stepObs p ar s₂)
    (hstep : ∀ s₁', Step p s₁ s₁' → ∃ s₂', Step p s₂ s₂' ∧ ObsIncluded p ar stop₁ stop₂ s₁' s₂') :
    ObsIncluded p ar stop₁ stop₂ s₁ s₂ := by
  intro t f₁ hr
  cases hr with
  | refl => exact ⟨s₂, ObsUntil.refl s₂, hstop⟩
  | @step _ s₁' _ t' hc hs hrest =>
    obtain ⟨s₂', hs₂, hinc⟩ := hstep s₁' hs
    obtain ⟨f₂, hr₂, hiff⟩ := hinc t' f₁ hrest
    refine ⟨f₂, ?_, hiff⟩
    rw [hobs]
    exact ObsUntil.step (fun h => hc (hstop.mpr h)) hs₂ hr₂

/-- Both runs execute instruction `i`, fetched at the same `pc`, revealing the same values. -/
theorem oe_exec (hc : StopCompat stop₁ stop₂) {s₁ s₂ : State} {i : Instr}
    (hpc : s₁.pc = s₂.pc) (hsp : s₁.sp = s₂.sp)
    (hr1 : s₁.status = .Running) (hr2 : s₂.status = .Running)
    (hf1 : p.fetchMem s₁.mem s₁.pc = some i) (hf2 : p.fetchMem s₂.mem s₂.pc = some i)
    (hl : leakedValues i s₁ = leakedValues i s₂)
    (h : ObsEquiv p ar stop₁ stop₂ (p.evalInst i s₁) (p.evalInst i s₂)) :
    ObsEquiv p ar stop₁ stop₂ s₁ s₂ := by
  have hstop := hc s₁ s₂ hpc hsp (hr1.trans hr2.symm)
  have hobs : stepObs p ar s₁ = stepObs p ar s₂ := by
    rw [stepObs_exec hf1, stepObs_exec hf2, hpc, hl]
  refine ⟨obsIncluded_of_step hstop hobs ?_, obsIncluded_of_step hstop.symm hobs.symm ?_⟩
  · intro s₁' hs
    rw [step_exec_eq hf1 hs]
    exact ⟨_, Step.exec hr2 hf2, h.1⟩
  · intro s₂' hs
    rw [step_exec_eq hf2 hs]
    exact ⟨_, Step.exec hr1 hf1, h.2⟩

theorem oe_congr {s₁ s₂ t₁ t₂ : State} (e1 : s₁ = t₁) (e2 : s₂ = t₂)
    (h : ObsEquiv p ar stop₁ stop₂ t₁ t₂) : ObsEquiv p ar stop₁ stop₂ s₁ s₂ := by
  subst e1 e2; exact h

end rules

/-! ## Observation sequences compose -/

/-! ## From a relational lemma to `ct_subroutine_ok` -/

end AesGcmCtFw
end

section
/-! # Contracts, calls and hooks on two runs

The mission's judgment is `ctCallOk` / `ctPublicCallOk` (bundle `AesGcmDebianCt_Calls`).

**Proving one**: `publicCallOk_intro name off` / `callOk_intro` leave `CallCT` at the address
`pl.base + off`, with `EnvOk`; then `intro stop₁ stop₂ hc c₁ c₂ x₁ x₂ F₁ F₂ he ha hpub hp₁ hp₂ hk`,
rewrite each state as `mkS …` (`mkS_self`) and step both runs (`rstep`, `rstepS`, `rstepC`,
`oe_chain`); at the return use `ret_of` and `hk`.

**Using one** (a call site): `call_of h name off` turns the callee's published theorem into `CallCT`
at its offset; `rstep` the `bl` (or `b`, a tail call) with `fetch_bl` / `fetch_b`, and apply the
`CallCT` with the caller's frames: its continuation receives `Ret` and the callee's post.

**`memcpy` / `memset`**: `oe_extern` runs both states through the hook, which reveals only its
three arguments. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj Leakage AesGcmDebianCt VerifiedLibraries.Musl
open AesGcmDebian (MemcpyOk MemsetOk)

/-! ## Contracts -/

theorem symbol_mem {name : String} {off : Nat}
    (h : lookup name opensslDebianAesGcmCtText.symbols = some off) :
    name ∈ opensslDebianAesGcmCtText.symbols.map Prod.fst := by
  unfold lookup at h
  cases e : opensslDebianAesGcmCtText.symbols.find? (fun p => p.1 == name) with
  | none =>
    first
    | (simp [e] at h; done)
    | exact absurd h (by simp_all)
  | some p =>
    have h1 := List.mem_of_find?_eq_some e
    have h2 := List.find?_some e
    exact List.mem_map.mpr ⟨p, h1, by simpa using h2⟩

/-- To prove an internal contract: prove `CallCT` at the function's offset. -/
theorem callOk_intro {α : Type} {name : String} {n : Nat} {pre : Placement → α → State → SepProp}
    {Pub : α → α → Prop} {Post : Placement → CallPost α} (off : Nat)
    (hsym : lookup name opensslDebianAesGcmCtText.symbols = some off)
    (h : ∀ pl ex, EnvOk pl ex →
      CallCT pl ex (pl.base + BitVec.ofNat 64 off) n pre Pub (Post pl)) :
    ctCallOk name n pre Pub Post := by
  refine ⟨symbol_mem hsym, fun pl ex hE => ?_⟩
  rw [show lib.fnAddr pl name = pl.base + BitVec.ofNat 64 off from fnAddr_of hsym]
  exact h pl ex hE

/-- To prove an exported function's contract. -/
theorem publicCallOk_intro {α : Type} {name : String} {n : Nat}
    {pre : Placement → α → State → SepProp} {Pub : α → α → Prop} {Post : Placement → CallPost α}
    (off : Nat) (hx : name ∈ lib.exports)
    (hsym : lookup name opensslDebianAesGcmCtText.symbols = some off)
    (h : ∀ pl ex, EnvOk pl ex →
      CallCT pl ex (pl.base + BitVec.ofNat 64 off) n pre Pub (Post pl)) :
    ctPublicCallOk name n pre Pub Post :=
  ⟨hx, callOk_intro off hsym h⟩

/-! ## Stepping both runs -/

section step
variable {pl : Placement} {ex : String → Option (State → State)} {stop₁ stop₂ : State → Prop}

/-- Both runs execute instruction `i` at the same `pc`, revealing the same values. -/
theorem rstep (hc : StopCompat stop₁ stop₂) {s1 s2 : State} {pc sp : BitVec 64}
    {r1 r2 : BitVec 5 → BitVec 64} {ps1 ps2 : PState} {m1 m2 : Memory}
    {v1 v2 : BitVec 5 → BitVec 128} {i : Instr}
    (h1 : s1.status = .Running) (h2 : s2.status = .Running)
    (hf1 : (P pl ex).fetchMem m1 pc = some i) (hf2 : (P pl ex).fetchMem m2 pc = some i)
    (hl : leakedValues i (mkS s1 pc r1 sp ps1 m1 v1) = leakedValues i (mkS s2 pc r2 sp ps2 m2 v2))
    (h : ObsEquiv (P pl ex) arity stop₁ stop₂
      (execInstWithSvc (evalSvc (P pl ex).svc) i (mkS s1 pc r1 sp ps1 m1 v1))
      (execInstWithSvc (evalSvc (P pl ex).svc) i (mkS s2 pc r2 sp ps2 m2 v2))) :
    ObsEquiv (P pl ex) arity stop₁ stop₂ (mkS s1 pc r1 sp ps1 m1 v1) (mkS s2 pc r2 sp ps2 m2 v2) :=
  oe_exec (i := i) hc rfl rfl h1 h2 hf1 hf2 hl h

/-- `rstepS` for a store: the continuation also gets the code still loaded in both memories. -/
theorem rstepC (hc : StopCompat stop₁ stop₂) {s1 s2 : State} {sp : BitVec 64}
    {r1 r2 : BitVec 5 → BitVec 64} {ps1 ps2 : PState} {m1 m2 : Memory}
    {v1 v2 : BitVec 5 → BitVec 128} (h1 : s1.status = .Running) (h2 : s2.status = .Running)
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL1 : (P pl ex).CodeLoaded m1)
    (hCL2 : (P pl ex).CodeLoaded m2)
    {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (k off : Nat) (w : BitVec 32) (ins : Instr)
    (hw : W[k]? = some w) (hoff : off = F + 4 * k ∧ off % 4 = 0 ∧ off + 4 ≤ 67272)
    (hr : opensslDebianAesGcmCtText.relocAt? off = none) (hd : decode w = some ins)
    (hl : leakedValues ins (mkS s1 (pl.base + BitVec.ofNat 64 off) r1 sp ps1 m1 v1) =
      leakedValues ins (mkS s2 (pl.base + BitVec.ofNat 64 off) r2 sp ps2 m2 v2))
    (h : (P pl ex).CodeLoaded (execInstWithSvc (evalSvc (P pl ex).svc) ins
          (mkS s1 (pl.base + BitVec.ofNat 64 off) r1 sp ps1 m1 v1)).mem →
      (P pl ex).CodeLoaded (execInstWithSvc (evalSvc (P pl ex).svc) ins
          (mkS s2 (pl.base + BitVec.ofNat 64 off) r2 sp ps2 m2 v2)).mem →
      ObsEquiv (P pl ex) arity stop₁ stop₂
        (execInstWithSvc (evalSvc (P pl ex).svc) ins
          (mkS s1 (pl.base + BitVec.ofNat 64 off) r1 sp ps1 m1 v1))
        (execInstWithSvc (evalSvc (P pl ex).svc) ins
          (mkS s2 (pl.base + BitVec.ofNat 64 off) r2 sp ps2 m2 v2))) :
    ObsEquiv (P pl ex) arity stop₁ stop₂
      (mkS s1 (pl.base + BitVec.ofNat 64 off) r1 sp ps1 m1 v1)
      (mkS s2 (pl.base + BitVec.ofNat 64 off) r2 sp ps2 m2 v2) := by
  have f1 := fetch_slice hP hCL1 S k off hw hoff hr hd
  have f2 := fetch_slice hP hCL2 S k off hw hoff hr hd
  refine rstep hc h1 h2 f1 f2 hl (h ?_ ?_)
  · exact codeLoaded_steps (Steps.step (Step.exec (s := mkS s1 _ r1 sp ps1 m1 v1) h1 f1)
      (Steps.refl _)) hCL1
  · exact codeLoaded_steps (Steps.step (Step.exec (s := mkS s2 _ r2 sp ps2 m2 v2) h2 f2)
      (Steps.refl _)) hCL2

/-! ## Hooked external functions -/

end step

end AesGcmCtFw
end

section
/-! # A block executor

`eff i s` is the effect of the instruction `i` when its memory accesses are permitted (`Ok i s`).
`chain` runs a list of instructions by evaluation. -/

set_option autoImplicit false

namespace AesGcmCtFw

open Arm64 Arm64.Obj AesGcmCtFw AesGcmDebian

def wbk (s : State) (wb : Option (Reg × BitVec 64)) : State :=
  match wb with | some (base, newBase) => s.writeReg64 base newBase | none => s

/-! ## `Good` per instruction shape -/

@[simp] theorem wbk_status (s : State) (wb : Option (Reg × BitVec 64)) : (wbk s wb).status = s.status := by
  rcases wb with _ | ⟨r, x⟩
  · rfl
  · cases r <;> simp only [wbk, State.writeReg64] <;> (try split) <;> rfl

@[simp] theorem wbk_pc (s : State) (wb : Option (Reg × BitVec 64)) : (wbk s wb).pc = s.pc := by
  rcases wb with _ | ⟨r, x⟩
  · rfl
  · cases r <;> simp only [wbk, State.writeReg64] <;> (try split) <;> rfl


/-! ## Permissions survive stores -/

/-- `m'` permits every access that `m` permits. -/
def Mono (m m' : Memory) : Prop :=
  ∀ a n, (m.canRead a n = true → m'.canRead a n = true) ∧
    (m.canWrite a n = true → m'.canWrite a n = true)

theorem Mono.refl (m : Memory) : Mono m m := fun _ _ => ⟨id, id⟩

theorem Mono.trans {a b c : Memory} (h : Mono a b) (h' : Mono b c) : Mono a c :=
  fun x n => ⟨fun r => (h' x n).1 ((h x n).1 r), fun w => (h' x n).2 ((h x n).2 w)⟩

theorem mono_write8 (m : Memory) (x : BitVec 64) (v : BitVec 8) : Mono m (m.write8 x v) := by
  have hp : ∀ (f : Option Perm → Bool) (n : Nat) (a : BitVec 64),
      (m.write8 x v).allPerm f a n = m.allPerm f a n := by
    intro f n
    induction n with
    | zero => intro a; rfl
    | succ n ih => intro a; simp only [Memory.allPerm, Memory.perm_write8', ih]
  have hz : ∀ (n : Nat) (a : BitVec 64), m.allNoLazyFree a n = true →
      (m.write8 x v).allNoLazyFree a n = true := by
    intro n
    induction n with
    | zero => intro a _; rfl
    | succ n ih =>
      intro a h
      simp only [Memory.allNoLazyFree, Bool.and_eq_true] at h ⊢
      refine ⟨?_, ih _ h.2⟩
      by_cases hx : a = x
      · subst hx; rw [Memory.isLazyFree_write8_same']; rfl
      · rw [Memory.isLazyFree_write8_ne' _ _ hx]; exact h.1
  intro a n
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp only [Memory.canRead, Bool.and_eq_true] at h ⊢
    exact ⟨by rw [hp]; exact h.1, hz _ _ h.2⟩
  · simpa only [Memory.canWrite, hp] using h

theorem mono_write64 (m : Memory) (x : BitVec 64) (v : BitVec 64) : Mono m (m.write64 x v) := by
  unfold Memory.write64
  repeat' first
    | exact Mono.refl _
    | refine Mono.trans ?_ (mono_write8 _ _ _)

/-! ## Blocks with base registers

A block's memory accesses are addressed from base registers (or `sp`) that change only by the
post-increments of the accesses themselves. `Sim` collects the accesses relative to the entry
state. -/

end AesGcmCtFw
end

section
/-! # Running segments up to a continuation, and the branches -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj AesGcmCtFw AesGcmDebian

/-! ## The signed conditions after `cmp a, b` -/

end AesGcmCtFw
end

section
/-! # Two runs through a straight-line block

`PEq s₁ s₂`: equal `pc`, `sp`, general registers and flags. For the instructions this kernel
executes (`pubOk`), `PEq` states leak the same values and stay `PEq`: no instruction moves memory or
vector contents into a general register or the flags. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj AesGcmCtFw Leakage AesGcmCtFw

end AesGcmCtFw
end

section
/-! # The block rule

Two runs in `PEq` states, both permitted to run the block `is` (`chain`), reveal the same
observations through it and are again `PEq` after it. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj AesGcmCtFw Leakage AesGcmCtFw

section
variable {p : Program} {ar : String → Nat} {stop₁ stop₂ : State → Prop}

end
end AesGcmCtFw
end

section
/-! # Computed side conditions of the straight-line blocks

* `checkSeg`: every access of a block lies in one of the given regions, relative to the base
  registers (computed from the instruction list), so the block is permitted (`chain_fast`).
* `runI_regs`: a register no instruction writes is unchanged.
* `runI_filter`: registers, `sp` and flags after a block are those after its non-vector
  instructions.
* `slice_sub`: a part of a code slice. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj AesGcmCtFw Leakage

/-! ## Register frames -/

/-! ## Permissions of a block -/

/-! ## Slices -/

end AesGcmCtFw
end

section
/-! # Two runs agreeing on public registers

`Ag P fl s₁ s₂`: equal `sp`, equal general registers in `P`, and equal flags when `fl`. An
instruction passes `checkStep P fl` when everything it reads (the registers that decide an address
or a result, and the flags if it uses them) is public; it then leaks the same values in both runs,
and its results are public again (`ag_step`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj AesGcmCtFw Leakage AesGcmCtFw

end AesGcmCtFw
end

section
/-! # The block rule with public registers only

`oe_chainT`: two runs that agree on `pc`, `sp`, the public registers `P` (and the flags when `fl`)
run a straight-line block passing `checkRun` — every address and flag use depends on public values
only — and both permitted (`chain`, from `chain_fast` or the `ex_*` shapes). They reveal the same
observations, and afterwards agree on the registers `checkRun` computes. The block may contain
only the instructions of `pubOk` (SIMD and its loads/stores, integer ALU). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj Leakage

section
variable {p : Program} {ar : String → Nat} {stop₁ stop₂ : State → Prop}

end
end AesGcmCtFw
end

section
/-! # Shared lemmas of the `gcm128.c` constant-time proofs (`init`, `setiv`, `aad`, `finish`, `tag`) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtGcm.A

open Arm64 Arm64.Obj Leakage AesGcmDebianCt AesGcmCtFw
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

/-! ## Instructions and memory (ported from mission B) -/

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

/-! ## Carving a slice out of owned bytes -/

/-- Owned bytes `bs` at `a` without the `n` bytes at offset `off`. -/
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

variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_cbnz64 (t : BitVec 5) (ht : t ≠ 31#5) (off : BitVec 64) :
    execInstWithSvc svc (.cbz .W64 true (.gpr t) off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if r t = 0#64 then pc + 4#64 else pc + off) r sp ps m v := by
  by_cases h : r t = 0#64 <;> simp [execInstWithSvc, State.readReg, ht, h]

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

theorem ex_ccmpI0 (n : BitVec 5) (hn : n ≠ 31#5) (f : BitVec 4) (c : CondCode) :
    execInstWithSvc svc (.condCompareImm .W64 true (.gpr n) 0x00#5 f c) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp
        (if ConditionHolds c ps then (AddWithCarry64 (r n) (~~~(0#64)) true).2
          else PState.ofBits4 f) m v := by
  cases h : ConditionHolds c ps <;>
    simp [execInstWithSvc, h, evalAddSub, State.readReg, hn, State.setPState, mkS,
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

theorem ex_strw (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hw : m.canWrite (r n + off) 4 = true) :
    execInstWithSvc svc (.str .W32 (.gpr t) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write32 (r n + off) ((r t).truncate 32)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw, ht, hn,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_ldrb_off (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hr : m.canRead (r n + off) 1 = true) :
    execInstWithSvc svc (.ldr .W32 .B8 false (.gpr t) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r t ((m.read8 (r n + off)).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ht, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_ldrb_post1 (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (htn : t ≠ n)
    (off : BitVec 64) (hr : m.canRead (r n) 1 = true) :
    execInstWithSvc svc (.ldr .W32 .B8 false (.gpr t) (.PostIndex (.gpr n) off))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd (upd r t ((m.read8 (r n)).zeroExtend 64)) n (r n + off))
        sp ps m v := by
  have : upd (upd r n (r n + off)) t ((m.read8 (r n)).zeroExtend 64) =
      upd (upd r t ((m.read8 (r n)).zeroExtend 64)) n (r n + off) := by
    funext j
    simp only [upd_apply]
    by_cases h1 : j = t
    · subst h1; simp [htn]
    · by_cases h2 : j = n <;> simp [h1, h2, Ne.symm htn]
  rw [← this]
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ht, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_eor32 (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W32 .EOR (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (((r n).truncate 32 ^^^ (r k).truncate 32).zeroExtend 64))
        sp ps m v := by
  simp [execInstWithSvc, evalLogical, State.readReg, State.readReg32, State.writeReg, shiftVal,
    shift32, hd, hn, hk]

theorem ex_mov32 (d k : BitVec 5) (hd : d ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W32 .ORR (.gpr d) .xzr (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (((r k).truncate 32).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalLogical, State.readReg, State.readReg32, State.writeReg, shiftVal,
    shift32, hd, hk]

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

theorem ex_ands32 (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (mask : BitVec 64) :
    execInstWithSvc svc (.logicalImm .W32 .ANDS (.gpr d) (.gpr n) mask) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64)
        (upd r d (((r n).truncate 32 &&& mask.truncate 32).zeroExtend 64)) sp
        { n := ((r n).truncate 32 &&& mask.truncate 32).msb,
          z := (r n).truncate 32 &&& mask.truncate 32 == 0#32, c := false, v := false } m v := by
  have e : ∀ x : BitVec 64,
      BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 x) &&& mask) =
        BitVec.setWidth 32 x &&& BitVec.setWidth 32 mask := by
    intro x; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show i < 64 by omega]
  simp [execInstWithSvc, evalLogical, State.readReg, State.readReg32, State.writeReg, hd, hn,
    State.setPState, mkS, State.advancePC, State.readReg64, State.writeReg64, RegFile.read,
    RegFile.write, e]
  try rfl

theorem ex_ands64 (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (mask : BitVec 64) :
    execInstWithSvc svc (.logicalImm .W64 .ANDS (.gpr d) (.gpr n) mask) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n &&& mask)) sp
        { n := (r n &&& mask).msb, z := r n &&& mask == 0#64, c := false, v := false } m v := by
  simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, hd, hn,
    State.setPState, mkS, State.advancePC, State.readReg64, State.writeReg64, RegFile.read,
    RegFile.write]
  try rfl

theorem ex_add_uxtw (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubExt .W64 .ADD (.gpr d) (.gpr n) (.gpr k) .UXTW 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n + ((r k).truncate 32).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, extendVal, awc_false_fst, hd,
    hn, hk]

end exec

/-! ## One instruction in both runs -/

section step
variable {pl : Placement} {ex : String → Option (State → State)} {stop₁ stop₂ : State → Prop}

/-- The instruction at text offset `off` of a slice, in both runs: its two evaluations are given as
equations to abstract states. The continuation gets the code still loaded. -/
theorem st (hc : StopCompat stop₁ stop₂) {F : Nat} {W : List (BitVec 32)} (S : Slice F W)
    (off : Nat) {w : BitVec 32} {ins : Instr} {s1 s2 t1 t2 : State}
    {sp : BitVec 64} {r1 r2 : BitVec 5 → BitVec 64} {ps1 ps2 : PState} {m1 m2 : Memory}
    {v1 v2 : BitVec 5 → BitVec 128}
    (hw : W[(off - F) / 4]? = some w) (hoff : F ≤ off ∧ (off - F) % 4 = 0 ∧ off % 4 = 0 ∧
      off + 4 ≤ 67272)
    (hr : opensslDebianAesGcmCtText.relocAt? off = none) (hd : decode w = some ins)
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (h1 : s1.status = .Running)
    (h2 : s2.status = .Running) (hC1 : (P pl ex).CodeLoaded m1) (hC2 : (P pl ex).CodeLoaded m2)
    (e1 : execInstWithSvc (evalSvc (P pl ex).svc) ins
      (mkS s1 (pl.base + BitVec.ofNat 64 off) r1 sp ps1 m1 v1) = t1)
    (e2 : execInstWithSvc (evalSvc (P pl ex).svc) ins
      (mkS s2 (pl.base + BitVec.ofNat 64 off) r2 sp ps2 m2 v2) = t2)
    (hl : leakedValues ins (mkS s1 (pl.base + BitVec.ofNat 64 off) r1 sp ps1 m1 v1) =
      leakedValues ins (mkS s2 (pl.base + BitVec.ofNat 64 off) r2 sp ps2 m2 v2))
    (h : (P pl ex).CodeLoaded t1.mem → (P pl ex).CodeLoaded t2.mem →
      ObsEquiv (P pl ex) arity stop₁ stop₂ t1 t2) :
    ObsEquiv (P pl ex) arity stop₁ stop₂
      (mkS s1 (pl.base + BitVec.ofNat 64 off) r1 sp ps1 m1 v1)
      (mkS s2 (pl.base + BitVec.ofNat 64 off) r2 sp ps2 m2 v2) := by
  subst e1 e2
  exact rstepC hc h1 h2 hP hC1 hC2 S ((off - F) / 4) off w ins hw
    ⟨by omega, hoff.2.2.1, hoff.2.2.2⟩ hr hd hl h

end step


/-! ## `GCM128_CONTEXT` field by field -/

/-- The fields of a context: the words the code loads are words. -/
structure CV where
  Y : List (BitVec 8)
  EKi : List (BitVec 8)
  EK0 : List (BitVec 8)
  L : BitVec 64
  M : BitVec 64
  X : List (BitVec 8)
  H : List (BitVec 8)
  HT : List (BitVec 8)
  HR : List (BitVec 8)
  gi : List (BitVec 8)
  gh : BitVec 64
  gm : BitVec 64
  mres : List (BitVec 8)
  ares : List (BitVec 8)
  blk : BitVec 64
  key : BitVec 64
  Xn : List (BitVec 8)

structure CV.WF (v : CV) : Prop where
  Y : v.Y.length = 16
  EKi : v.EKi.length = 16
  EK0 : v.EK0.length = 16
  X : v.X.length = 16
  H : v.H.length = 16
  HT : v.HT.length = 192
  HR : v.HR.length = 64
  gi : v.gi.length = 8
  mres : v.mres.length = 4
  ares : v.ares.length = 4
  Xn : v.Xn.length = 48

def CV.list (v : CV) : List (BitVec 8) :=
  v.Y ++ (v.EKi ++ (v.EK0 ++ (unpack64 v.L ++ (unpack64 v.M ++ (v.X ++ (v.H ++ (v.HT ++
  (v.HR ++ (v.gi ++ (unpack64 v.gh ++ (unpack64 v.gm ++ (v.mres ++ (v.ares ++
  (unpack64 v.blk ++ (unpack64 v.key ++ v.Xn)))))))))))))))

def CV.mem (v : CV) (c : BitVec 64) : SepProp :=
  (c ↦ₛ v.Y) ∗ ((c + 16#64) ↦ₛ v.EKi) ∗ ((c + 32#64) ↦ₛ v.EK0) ∗ ((c + 48#64) ↦₆₄ v.L) ∗
  ((c + 56#64) ↦₆₄ v.M) ∗ ((c + 64#64) ↦ₛ v.X) ∗ ((c + 80#64) ↦ₛ v.H) ∗
  ((c + 96#64) ↦ₛ v.HT) ∗ ((c + 288#64) ↦ₛ v.HR) ∗ ((c + 352#64) ↦ₛ v.gi) ∗
  ((c + 360#64) ↦₆₄ v.gh) ∗ ((c + 368#64) ↦₆₄ v.gm) ∗ ((c + 376#64) ↦ₛ v.mres) ∗
  ((c + 380#64) ↦ₛ v.ares) ∗ ((c + 384#64) ↦₆₄ v.blk) ∗ ((c + 392#64) ↦₆₄ v.key) ∗
  ((c + 400#64) ↦ₛ v.Xn)

theorem CV.length {v : CV} (h : v.WF) : v.list.length = 448 := by
  simp only [CV.list, List.length_append, unpack64_length, h.Y, h.EKi, h.EK0, h.X, h.H, h.HT,
    h.HR, h.gi, h.mres, h.ares, h.Xn]

theorem CV.mem_eq {v : CV} (h : v.WF) (c : BitVec 64) : (c ↦ₛ v.list) = v.mem c := by
  have a : ∀ (x y : Nat), c + BitVec.ofNat 64 x + BitVec.ofNat 64 y = c + BitVec.ofNat 64 (x + y) :=
    fun x y => add_add_ofNat c x y
  simp only [CV.list, CV.mem, pointsToBytes_append, unpack64_length, h.Y, h.EKi, h.EK0, h.X, h.H,
    h.HT, h.HR, h.gi, h.mres, h.ares, pointsTo64_eq_bytes, a, Nat.reduceAdd]

theorem chunk (l : List (BitVec 8)) (k n : Nat) (h : l.length = n) (hk : k ≤ n) :
    ∃ a b : List (BitVec 8), l = a ++ b ∧ a.length = k ∧ b.length = n - k :=
  ⟨l.take k, l.drop k, (List.take_append_drop _ _).symm, by simp; omega, by simp; omega⟩

theorem CV.split (cb : List (BitVec 8)) (h : cb.length = 448) :
    ∃ v : CV, v.WF ∧ cb = v.list := by
  obtain ⟨Y, c1, rfl, hY, h1⟩ := chunk cb 16 448 h (by omega)
  obtain ⟨EKi, c2, rfl, hEKi, h2⟩ := chunk c1 16 _ h1 (by omega)
  obtain ⟨EK0, c3, rfl, hEK0, h3⟩ := chunk c2 16 _ h2 (by omega)
  obtain ⟨L, c4, rfl, hL, h4⟩ := chunk c3 8 _ h3 (by omega)
  obtain ⟨M, c5, rfl, hM, h5⟩ := chunk c4 8 _ h4 (by omega)
  obtain ⟨X, c6, rfl, hX, h6⟩ := chunk c5 16 _ h5 (by omega)
  obtain ⟨H, c7, rfl, hH, h7⟩ := chunk c6 16 _ h6 (by omega)
  obtain ⟨HT, c8, rfl, hHT, h8⟩ := chunk c7 192 _ h7 (by omega)
  obtain ⟨HR, c9, rfl, hHR, h9⟩ := chunk c8 64 _ h8 (by omega)
  obtain ⟨gi, c10, rfl, hgi, h10⟩ := chunk c9 8 _ h9 (by omega)
  obtain ⟨gh, c11, rfl, hgh, h11⟩ := chunk c10 8 _ h10 (by omega)
  obtain ⟨gm, c12, rfl, hgm, h12⟩ := chunk c11 8 _ h11 (by omega)
  obtain ⟨mres, c13, rfl, hmres, h13⟩ := chunk c12 4 _ h12 (by omega)
  obtain ⟨ares, c14, rfl, hares, h14⟩ := chunk c13 4 _ h13 (by omega)
  obtain ⟨blk, c15, rfl, hblk, h15⟩ := chunk c14 8 _ h14 (by omega)
  obtain ⟨key, Xn, rfl, hkey, h16⟩ := chunk c15 8 _ h15 (by omega)
  obtain ⟨wL, rfl⟩ := bytes8_word L hL
  obtain ⟨wM, rfl⟩ := bytes8_word M hM
  obtain ⟨wgh, rfl⟩ := bytes8_word gh hgh
  obtain ⟨wgm, rfl⟩ := bytes8_word gm hgm
  obtain ⟨wblk, rfl⟩ := bytes8_word blk hblk
  obtain ⟨wkey, rfl⟩ := bytes8_word key hkey
  exact ⟨⟨Y, EKi, EK0, wL, wM, X, H, HT, HR, gi, wgh, wgm, mres, ares, wblk, wkey, Xn⟩,
    ⟨hY, hEKi, hEK0, hX, hH, hHT, hHR, hgi, hmres, hares, by simpa using h16⟩, rfl⟩

theorem uAt_mid (n off : Nat) (pre w post : List (BitVec 8)) (h : pre.length = off)
    (hw : w.length = n) : uAt n (pre ++ (w ++ post)) off = uAt n w 0 := by
  refine uAt_congr n _ _ _ _ ?_
  intro k hk
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega), List.getElem?_append_left (by omega),
    show off + k - pre.length = 0 + k by omega]

theorem CV.at360 {v : CV} (h : v.WF) : uAt 8 v.list 360 = v.gh.toNat := by
  have := uAt_mid 8 360 (v.Y ++ v.EKi ++ v.EK0 ++ unpack64 v.L ++ unpack64 v.M ++ v.X ++ v.H ++
    v.HT ++ v.HR ++ v.gi) (unpack64 v.gh) (unpack64 v.gm ++ (v.mres ++ (v.ares ++
    (unpack64 v.blk ++ (unpack64 v.key ++ v.Xn))))) (by
      simp only [List.length_append, unpack64_length, h.Y, h.EKi, h.EK0, h.X, h.H, h.HT, h.HR,
        h.gi]) (unpack64_length _)
  rw [uAt_unpack] at this
  rw [← this]; simp only [CV.list, List.append_assoc]

theorem CV.at368 {v : CV} (h : v.WF) : uAt 8 v.list 368 = v.gm.toNat := by
  have := uAt_mid 8 368 (v.Y ++ v.EKi ++ v.EK0 ++ unpack64 v.L ++ unpack64 v.M ++ v.X ++ v.H ++
    v.HT ++ v.HR ++ v.gi ++ unpack64 v.gh) (unpack64 v.gm) (v.mres ++ (v.ares ++
    (unpack64 v.blk ++ (unpack64 v.key ++ v.Xn)))) (by
      simp only [List.length_append, unpack64_length, h.Y, h.EKi, h.EK0, h.X, h.H, h.HT, h.HR,
        h.gi]) (unpack64_length _)
  rw [uAt_unpack] at this
  rw [← this]; simp only [CV.list, List.append_assoc]

theorem CV.at376 {v : CV} (h : v.WF) : uAt 4 v.list 376 = uAt 4 v.mres 0 := by
  have := uAt_mid 4 376 (v.Y ++ v.EKi ++ v.EK0 ++ unpack64 v.L ++ unpack64 v.M ++ v.X ++ v.H ++
    v.HT ++ v.HR ++ v.gi ++ unpack64 v.gh ++ unpack64 v.gm) v.mres (v.ares ++
    (unpack64 v.blk ++ (unpack64 v.key ++ v.Xn))) (by
      simp only [List.length_append, unpack64_length, h.Y, h.EKi, h.EK0, h.X, h.H, h.HT, h.HR,
        h.gi]) h.mres
  rw [← this]; simp only [CV.list, List.append_assoc]

theorem CV.at380 {v : CV} (h : v.WF) : uAt 4 v.list 380 = uAt 4 v.ares 0 := by
  have := uAt_mid 4 380 (v.Y ++ v.EKi ++ v.EK0 ++ unpack64 v.L ++ unpack64 v.M ++ v.X ++ v.H ++
    v.HT ++ v.HR ++ v.gi ++ unpack64 v.gh ++ unpack64 v.gm ++ v.mres) v.ares
    (unpack64 v.blk ++ (unpack64 v.key ++ v.Xn)) (by
      simp only [List.length_append, unpack64_length, h.Y, h.EKi, h.EK0, h.X, h.H, h.HT, h.HR,
        h.gi, h.mres]) h.ares
  rw [← this]; simp only [CV.list, List.append_assoc]

theorem CV.at384 {v : CV} (h : v.WF) : uAt 8 v.list 384 = v.blk.toNat := by
  have := uAt_mid 8 384 (v.Y ++ v.EKi ++ v.EK0 ++ unpack64 v.L ++ unpack64 v.M ++ v.X ++ v.H ++
    v.HT ++ v.HR ++ v.gi ++ unpack64 v.gh ++ unpack64 v.gm ++ v.mres ++ v.ares) (unpack64 v.blk)
    (unpack64 v.key ++ v.Xn) (by
      simp only [List.length_append, unpack64_length, h.Y, h.EKi, h.EK0, h.X, h.H, h.HT, h.HR,
        h.gi, h.mres, h.ares]) (unpack64_length _)
  rw [uAt_unpack] at this
  rw [← this]; simp only [CV.list, List.append_assoc]

theorem CV.at392 {v : CV} (h : v.WF) : uAt 8 v.list 392 = v.key.toNat := by
  have := uAt_mid 8 392 (v.Y ++ v.EKi ++ v.EK0 ++ unpack64 v.L ++ unpack64 v.M ++ v.X ++ v.H ++
    v.HT ++ v.HR ++ v.gi ++ unpack64 v.gh ++ unpack64 v.gm ++ v.mres ++ v.ares ++ unpack64 v.blk)
    (unpack64 v.key) v.Xn (by
      simp only [List.length_append, unpack64_length, h.Y, h.EKi, h.EK0, h.X, h.H, h.HT, h.HR,
        h.gi, h.mres, h.ares]) (unpack64_length _)
  rw [uAt_unpack] at this
  rw [← this]; simp only [CV.list, List.append_assoc]

/-- The fields of a context that meets `CtxOk`. -/
structure CV.Ok (v : CV) (pl : Placement) (kp : BitVec 64) : Prop where
  wf : v.WF
  gh : v.gh = lib.fnAddr pl "gcm_ghash_v8"
  gm : v.gm = lib.fnAddr pl "gcm_gmult_v8"
  blk : v.blk = lib.fnAddr pl "aes_v8_encrypt"
  key : v.key = kp
  mres : uAt 4 v.mres 0 < 48
  ares : uAt 4 v.ares 0 < 16

theorem CV.Ok.ctx {v : CV} {pl : Placement} {kp : BitVec 64} (h : v.Ok pl kp) :
    CtxOk pl kp v.list :=
  ⟨CV.length h.wf, by rw [CV.at360 h.wf, h.gh], by rw [CV.at368 h.wf, h.gm],
    by rw [CV.at384 h.wf, h.blk], by rw [CV.at392 h.wf, h.key],
    by rw [CV.at376 h.wf]; exact h.mres, by rw [CV.at380 h.wf]; exact h.ares⟩

theorem CV.of_ctx {pl : Placement} {kp : BitVec 64} {cb : List (BitVec 8)} (h : CtxOk pl kp cb) :
    ∃ v : CV, v.Ok pl kp ∧ cb = v.list := by
  obtain ⟨v, hv, rfl⟩ := CV.split cb h.1
  obtain ⟨_, h1, h2, h3, h4, h5, h6⟩ := h
  rw [CV.at360 hv] at h1
  rw [CV.at368 hv] at h2
  rw [CV.at384 hv] at h3
  rw [CV.at392 hv] at h4
  rw [CV.at376 hv] at h5
  rw [CV.at380 hv] at h6
  exact ⟨v, ⟨hv, BitVec.eq_of_toNat_eq h1, BitVec.eq_of_toNat_eq h2, BitVec.eq_of_toNat_eq h3,
    BitVec.eq_of_toNat_eq h4, h5, h6⟩, rfl⟩

theorem CV.pub_eq {v : CV} (h : v.WF) : ctxPubBytes v.list =
    (unpack64 v.L ++ unpack64 v.M) ++ (unpack64 v.gh ++ (unpack64 v.gm ++ (v.mres ++ (v.ares ++
      (unpack64 v.blk ++ unpack64 v.key))))) := by
  have e1 : v.list = (v.Y ++ v.EKi ++ v.EK0) ++ ((unpack64 v.L ++ unpack64 v.M) ++
      ((v.X ++ v.H ++ v.HT ++ v.HR ++ v.gi) ++ ((unpack64 v.gh ++ (unpack64 v.gm ++ (v.mres ++
      (v.ares ++ (unpack64 v.blk ++ unpack64 v.key))))) ++ v.Xn))) := by
    simp only [CV.list, List.append_assoc]
  have e2 : v.list = (v.Y ++ v.EKi ++ v.EK0 ++ unpack64 v.L ++ unpack64 v.M ++ v.X ++ v.H ++
      v.HT ++ v.HR ++ v.gi) ++ ((unpack64 v.gh ++ (unpack64 v.gm ++ (v.mres ++
      (v.ares ++ (unpack64 v.blk ++ unpack64 v.key))))) ++ v.Xn) := by
    simp only [CV.list, List.append_assoc]
  unfold ctxPubBytes
  congr 1
  · rw [e1, List.drop_left' (by simp only [List.length_append, h.Y, h.EKi, h.EK0]),
      List.take_left' (by simp only [List.length_append, unpack64_length])]
  · rw [e2, List.drop_left' (by
        simp only [List.length_append, unpack64_length, h.Y, h.EKi, h.EK0, h.X, h.H, h.HT, h.HR,
          h.gi]),
      List.take_left' (by
        simp only [List.length_append, unpack64_length, h.mres, h.ares])]

/-- Equal public bytes: equal public fields. -/
theorem CV.pub_inj {v w : CV} (h : v.WF) (k : w.WF)
    (e : ctxPubBytes v.list = ctxPubBytes w.list) :
    v.L = w.L ∧ v.M = w.M ∧ v.gh = w.gh ∧ v.gm = w.gm ∧ v.mres = w.mres ∧ v.ares = w.ares ∧
      v.blk = w.blk ∧ v.key = w.key := by
  rw [CV.pub_eq h, CV.pub_eq k] at e
  have inj : ∀ x y : BitVec 64, unpack64 x = unpack64 y → x = y := fun x y h => by
    have := congrArg (fun l => uAt 8 l 0) h
    simp only [uAt_unpack] at this
    exact BitVec.eq_of_toNat_eq this
  obtain ⟨a, e⟩ := List.append_inj e (by simp only [List.length_append, unpack64_length])
  obtain ⟨a1, a2⟩ := List.append_inj a (by simp only [unpack64_length])
  obtain ⟨b1, e⟩ := List.append_inj e (by simp only [unpack64_length])
  obtain ⟨b2, e⟩ := List.append_inj e (by simp only [unpack64_length])
  obtain ⟨b3, e⟩ := List.append_inj e (by rw [h.mres, k.mres])
  obtain ⟨b4, e⟩ := List.append_inj e (by rw [h.ares, k.ares])
  obtain ⟨b5, b6⟩ := List.append_inj e (by simp only [unpack64_length])
  exact ⟨inj _ _ a1, inj _ _ a2, inj _ _ b1, inj _ _ b2, b3, b4, inj _ _ b5, inj _ _ b6⟩

theorem CV.pub_of {v w : CV} (h : v.WF) (k : w.WF) (e : v.L = w.L ∧ v.M = w.M ∧ v.gh = w.gh ∧
    v.gm = w.gm ∧ v.mres = w.mres ∧ v.ares = w.ares ∧ v.blk = w.blk ∧ v.key = w.key) :
    ctxPubBytes v.list = ctxPubBytes w.list := by
  rw [CV.pub_eq h, CV.pub_eq k]
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := e
  rw [e1, e2, e3, e4, e5, e6, e7, e8]

/-- A byte string split in three, owned or read-only. -/
theorem bytesIn_append (ro : Bool) (a : BitVec 64) (x y : List (BitVec 8)) :
    bytesIn ro a (x ++ y) = bytesIn ro a x ∗ bytesIn ro (a + BitVec.ofNat 64 x.length) y := by
  cases ro <;> simp only [bytesIn, if_true, if_false, Bool.false_eq_true, pointsToBytes_append,
    pointsToBytesRO_append]

end AesGcmCtGcm.A
end

section
/-! `CRYPTO_gcm128_aad`: text offsets `0xe888`–`0xe9c0`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj

def w_CRYPTO_gcm128_aad : List (BitVec 32) := [0xd503233f#32, 0xa9bc7bfd#32, 0x910003fd#32, 0xa90153f3#32, 0xa9025bf5#32, 0xaa0003f6#32,
  0xa9435000#32, 0xb5000854#32, 0xab020000#32, 0xaa0103f5#32, 0xaa0203f3#32, 0xd2e40001#32,
  0xfa413002#32, 0x54000748#32, 0xb9417ec3#32, 0xf9001ac0#32, 0x350004a3#32, 0xf9001bf7#32,
  0xf27cee77#32, 0x54000120#32, 0xf940b6c4#32, 0xaa1503e2#32, 0xaa1703e3#32, 0x910182c1#32,
  0x910102c0#32, 0x8b1702b5#32, 0xcb170273#32, 0xd63f0080#32, 0x52800003#32, 0xb4000153#32,
  0x2a1303e3#32, 0x910102c1#32, 0x38746820#32, 0x38746aa2#32, 0x4a020000#32, 0x38346820#32,
  0x91000694#32, 0xeb14027f#32, 0x54ffff41#32, 0xf9401bf7#32, 0x52800000#32, 0xb9017ec3#32,
  0xa94153f3#32, 0xa9425bf5#32, 0xa8c47bfd#32, 0xd50323bf#32, 0xd2800001#32, 0xd2800002#32,
  0xd2800003#32, 0xd2800004#32, 0xd2800010#32, 0xd2800011#32, 0xd65f03c0#32, 0xb4fffe62#32,
  0x8b2342c0#32, 0x384016a1#32, 0x11000463#32, 0xd1000673#32, 0x72000c63#32, 0x39410004#32,
  0xfa401a64#32, 0x4a010084#32, 0x39010004#32, 0x54fffee1#32, 0x35fffd03#32, 0xf940bac2#32,
  0xf9001bf7#32, 0x910182c1#32, 0x910102c0#32, 0xd63f0040#32, 0x17ffffcc#32, 0x12800000#32,
  0x17ffffe2#32, 0x12800020#32, 0x17ffffe0#32, 0xd503201f#32, 0xd503201f#32, 0xd503201f#32]

theorem s_CRYPTO_gcm128_aad : Slice 0xe888 w_CRYPTO_gcm128_aad := by unfold Slice w_CRYPTO_gcm128_aad; decide +kernel

end AesGcmCtFw
end

section
/-! # `CRYPTO_gcm128_aad`: the memory of one run, and the exit paths -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmCtGcm.Aad

open Arm64 Arm64.Obj Leakage AesGcmDebianCt AesGcmCtFw AesGcmCtGcm.A
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

/-- The data both runs share. -/
structure G where
  pl : Placement
  ex : String → Option (State → State)
  stop1 : State → Prop
  stop2 : State → Prop
  c : BitVec 64
  p : BitVec 64
  sp : BitVec 64
  n : Nat
  kp : BitVec 64
  roK : Bool
  ro : Bool

/-- The data of one run: the entry state, the context fields at entry, the input, the key schedule,
the caller's frame and the unused stack slot. -/
structure Q where
  c0 : State
  v : CV
  a : List (BitVec 8)
  ks : List (BitVec 8)
  F : SepProp
  s8 : BitVec 64

abbrev G.T (g : G) : BitVec 64 := g.sp - 64#64
abbrev Q.r0 (q : Q) : BitVec 5 → BitVec 64 := q.c0.regs.regs

/-- The context with `len.aad = L`, `Xi = x`, `ares = a4`. -/
abbrev Q.cv (q : Q) (L : BitVec 64) (x a4 : List (BitVec 8)) : CV :=
  { q.v with L := L, X := x, ares := a4 }

def Slots (g : G) (q : Q) (s7 : BitVec 64) : SepProp :=
  (g.T ↦₆₄ q.r0 29#5) ∗ ((g.T + 8#64) ↦₆₄ q.r0 30#5) ∗ ((g.T + 16#64) ↦₆₄ q.r0 19#5) ∗
  ((g.T + 24#64) ↦₆₄ q.r0 20#5) ∗ ((g.T + 32#64) ↦₆₄ q.r0 21#5) ∗
  ((g.T + 40#64) ↦₆₄ q.r0 22#5) ∗ ((g.T + 48#64) ↦₆₄ s7) ∗ ((g.T + 56#64) ↦₆₄ q.s8)

/-- Everything the call owns. -/
def Mem (g : G) (q : Q) (m : Memory) (L : BitVec 64) (x a4 : List (BitVec 8)) (s7 : BitVec 64) :
    Prop :=
  m ⊨ (q.cv L x a4).mem g.c ∗ Slots g q s7 ∗ lib.dataInit g.pl ∗ bytesIn g.ro g.p q.a ∗
    bytesIn g.roK g.kp q.ks ∗ q.F

/-- What holds of one run throughout. -/
structure HQ (g : G) (q : Q) : Prop where
  ok : q.v.Ok g.pl g.kp
  len : q.a.length = g.n
  ks : KsOk q.ks
  sp : q.c0.sp = g.sp
  x0 : q.c0.regs.regs 0#5 = g.c
  x1 : q.c0.regs.regs 1#5 = g.p
  x2 : q.c0.regs.regs 2#5 = BitVec.ofNat 64 g.n

/-- The continuation at the returns. -/
def Fin (g : G) (q1 q2 : Q) : Prop :=
  ∀ (f1 f2 : State) (cb1 cb2 : List (BitVec 8)),
    Ret g.pl g.ex q1.c0 f1 → Ret g.pl g.ex q2.c0 f2 → f1.regs.regs 0#5 = f2.regs.regs 0#5 →
    CtxOk g.pl g.kp cb1 → CtxOk g.pl g.kp cb2 → ctxPubBytes cb1 = ctxPubBytes cb2 →
    Returns g.pl (gcmCtx g.pl g.c (g.kp, cb1, g.roK, q1.ks) ∗ bytesIn g.ro g.p q1.a ∗
      stackFrame q1.c0 64) q1.F f1 →
    Returns g.pl (gcmCtx g.pl g.c (g.kp, cb2, g.roK, q2.ks) ∗ bytesIn g.ro g.p q2.a ∗
      stackFrame q2.c0 64) q2.F f2 →
    ObsEquiv (P g.pl g.ex) arity g.stop1 g.stop2 f1 f2

/-- The shared hypotheses. -/
structure Hyp (g : G) (q1 q2 : Q) : Prop where
  env : EnvOk g.pl g.ex
  stop : StopCompat g.stop1 g.stop2
  h1 : HQ g q1
  h2 : HQ g q2
  nlt : g.n < 2 ^ 64
  al : g.sp &&& 0b1111#64 = 0#64
  M : q1.v.M = q2.v.M
  mres : q1.v.mres = q2.v.mres
  fin : Fin g q1 q2

theorem Hyp.Tal {g : G} {q1 q2 : Q} (h : Hyp g q1 q2) : g.T &&& 0b1111#64 = 0#64 :=
  al16_sub _ 64 (by decide) (by decide) h.al

/-- The registers kept through the body. -/
structure Regs (g : G) (q : Q) (r : BitVec 5 → BitVec 64) : Prop where
  r22 : r 22#5 = g.c
  hi : ∀ j : BitVec 5, 24 ≤ j.toNat → j.toNat < 29 → r j = q.r0 j

theorem Regs.upd {g : G} {q : Q} {r : BitVec 5 → BitVec 64} (h : Regs g q r) (j : BitVec 5)
    (y : BitVec 64) (hj : j.toNat < 22 ∨ j = 23#5 ∨ j = 29#5 ∨ j = 30#5) :
    Regs g q (AesGcmCtFw.upd r j y) := by
  have ne : ∀ k : BitVec 5, 22 = k.toNat ∨ (24 ≤ k.toNat ∧ k.toNat < 29) → k ≠ j := by
    intro k hk e
    subst e
    rcases hj with h | h | h | h
    · omega
    all_goals subst h; simp at hk
  refine ⟨?_, fun k a b => ?_⟩
  · rw [upd_ne _ _ (ne _ (Or.inl rfl))]; exact h.r22
  · rw [upd_ne _ _ (ne _ (Or.inr ⟨a, b⟩))]; exact h.hi k a b

theorem Regs.kept {g : G} {q : Q} {r : BitVec 5 → BitVec 64} (h : Regs g q r) {f : BitVec 5 → BitVec 64}
    (k : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → f j = r j) : Regs g q f := by
  refine ⟨?_, fun j a b => ?_⟩
  · rw [k _ (by decide) (by decide)]; exact h.r22
  · rw [k j (by omega) (by omega)]; exact h.hi j a b

/-- One instruction of the function, in both runs. -/
theorem ga {g : G} {q1 q2 : Q} (H : Hyp g q1 q2) (off : Nat) {ins : Instr} {s1 s2 t1 t2 : State}
    {sp : BitVec 64} {r1 r2 : BitVec 5 → BitVec 64} {ps1 ps2 : PState} {m1 m2 : Memory}
    {v1 v2 : BitVec 5 → BitVec 128}
    (h1 : s1.status = .Running) (h2 : s2.status = .Running)
    (hC1 : (P g.pl g.ex).CodeLoaded m1) (hC2 : (P g.pl g.ex).CodeLoaded m2)
    (e1 : execInstWithSvc (evalSvc (P g.pl g.ex).svc) ins
      (mkS s1 (g.pl.base + BitVec.ofNat 64 off) r1 sp ps1 m1 v1) = t1)
    (e2 : execInstWithSvc (evalSvc (P g.pl g.ex).svc) ins
      (mkS s2 (g.pl.base + BitVec.ofNat 64 off) r2 sp ps2 m2 v2) = t2)
    (hl : leakedValues ins (mkS s1 (g.pl.base + BitVec.ofNat 64 off) r1 sp ps1 m1 v1) =
      leakedValues ins (mkS s2 (g.pl.base + BitVec.ofNat 64 off) r2 sp ps2 m2 v2))
    (h : (P g.pl g.ex).CodeLoaded t1.mem → (P g.pl g.ex).CodeLoaded t2.mem →
      ObsEquiv (P g.pl g.ex) arity g.stop1 g.stop2 t1 t2)
    (hd : (w_CRYPTO_gcm128_aad[(off - 0xe888) / 4]?).bind decode = some ins := by rfl)
    (hoff : 0xe888 ≤ off ∧ (off - 0xe888) % 4 = 0 ∧ off % 4 = 0 ∧ off + 4 ≤ 67272 := by decide)
    (hr : opensslDebianAesGcmCtText.relocAt? off = none := by decide +kernel) :
    ObsEquiv (P g.pl g.ex) arity g.stop1 g.stop2
      (mkS s1 (g.pl.base + BitVec.ofNat 64 off) r1 sp ps1 m1 v1)
      (mkS s2 (g.pl.base + BitVec.ofNat 64 off) r2 sp ps2 m2 v2) := by
  obtain ⟨w, hw, hd⟩ := Option.bind_eq_some_iff.mp hd
  exact st H.stop s_CRYPTO_gcm128_aad off hw hoff hr hd (placeable H.env) h1 h2 hC1 hC2 e1 e2 hl h

/-! ## Memory accesses -/

section mem
variable {g : G} {q : Q} {m : Memory} {L : BitVec 64} {x a4 : List (BitVec 8)} {s7 : BitVec 64}

/-- The saved registers. -/
theorem rd_slots (h : Mem g q m L x a4 s7) :
    (m.read64 g.T = q.r0 29#5 ∧ m.canRead g.T 8 = true) ∧
    (m.read64 (g.T + 8#64) = q.r0 30#5 ∧ m.canRead (g.T + 8#64) 8 = true) ∧
    (m.read64 (g.T + 16#64) = q.r0 19#5 ∧ m.canRead (g.T + 16#64) 8 = true) ∧
    (m.read64 (g.T + 24#64) = q.r0 20#5 ∧ m.canRead (g.T + 24#64) 8 = true) ∧
    (m.read64 (g.T + 32#64) = q.r0 21#5 ∧ m.canRead (g.T + 32#64) 8 = true) ∧
    (m.read64 (g.T + 40#64) = q.r0 22#5 ∧ m.canRead (g.T + 40#64) 8 = true) ∧
    (m.read64 (g.T + 48#64) = s7 ∧ m.canRead (g.T + 48#64) 8 = true ∧
      m.canWrite (g.T + 48#64) 8 = true) := by
  unfold Mem Slots at h
  simp only [sepConj_assoc] at h
  have r : ∀ (a v : BitVec 64) (R : SepProp), m ⊨ (a ↦₆₄ v) ∗ R →
      m.read64 a = v ∧ m.canRead a 8 = true := fun a v R h => ⟨(sat64_read h).1, (sat64_read h).2.1⟩
  refine ⟨r _ _ ((q.cv L x a4).mem g.c ∗ ((g.T + 8#64) ↦₆₄ q.r0 30#5) ∗
      ((g.T + 16#64) ↦₆₄ q.r0 19#5) ∗ ((g.T + 24#64) ↦₆₄ q.r0 20#5) ∗
      ((g.T + 32#64) ↦₆₄ q.r0 21#5) ∗ ((g.T + 40#64) ↦₆₄ q.r0 22#5) ∗ ((g.T + 48#64) ↦₆₄ s7) ∗
      ((g.T + 56#64) ↦₆₄ q.s8) ∗ lib.dataInit g.pl ∗ bytesIn g.ro g.p q.a ∗
      bytesIn g.roK g.kp q.ks ∗ q.F) (Satisfies.of_eq h (by ac_rfl)),
    r _ _ ((q.cv L x a4).mem g.c ∗ (g.T ↦₆₄ q.r0 29#5) ∗
      ((g.T + 16#64) ↦₆₄ q.r0 19#5) ∗ ((g.T + 24#64) ↦₆₄ q.r0 20#5) ∗
      ((g.T + 32#64) ↦₆₄ q.r0 21#5) ∗ ((g.T + 40#64) ↦₆₄ q.r0 22#5) ∗ ((g.T + 48#64) ↦₆₄ s7) ∗
      ((g.T + 56#64) ↦₆₄ q.s8) ∗ lib.dataInit g.pl ∗ bytesIn g.ro g.p q.a ∗
      bytesIn g.roK g.kp q.ks ∗ q.F) (Satisfies.of_eq h (by ac_rfl)),
    r _ _ ((q.cv L x a4).mem g.c ∗ (g.T ↦₆₄ q.r0 29#5) ∗
      ((g.T + 8#64) ↦₆₄ q.r0 30#5) ∗ ((g.T + 24#64) ↦₆₄ q.r0 20#5) ∗
      ((g.T + 32#64) ↦₆₄ q.r0 21#5) ∗ ((g.T + 40#64) ↦₆₄ q.r0 22#5) ∗ ((g.T + 48#64) ↦₆₄ s7) ∗
      ((g.T + 56#64) ↦₆₄ q.s8) ∗ lib.dataInit g.pl ∗ bytesIn g.ro g.p q.a ∗
      bytesIn g.roK g.kp q.ks ∗ q.F) (Satisfies.of_eq h (by ac_rfl)),
    r _ _ ((q.cv L x a4).mem g.c ∗ (g.T ↦₆₄ q.r0 29#5) ∗
      ((g.T + 8#64) ↦₆₄ q.r0 30#5) ∗ ((g.T + 16#64) ↦₆₄ q.r0 19#5) ∗
      ((g.T + 32#64) ↦₆₄ q.r0 21#5) ∗ ((g.T + 40#64) ↦₆₄ q.r0 22#5) ∗ ((g.T + 48#64) ↦₆₄ s7) ∗
      ((g.T + 56#64) ↦₆₄ q.s8) ∗ lib.dataInit g.pl ∗ bytesIn g.ro g.p q.a ∗
      bytesIn g.roK g.kp q.ks ∗ q.F) (Satisfies.of_eq h (by ac_rfl)),
    r _ _ ((q.cv L x a4).mem g.c ∗ (g.T ↦₆₄ q.r0 29#5) ∗
      ((g.T + 8#64) ↦₆₄ q.r0 30#5) ∗ ((g.T + 16#64) ↦₆₄ q.r0 19#5) ∗
      ((g.T + 24#64) ↦₆₄ q.r0 20#5) ∗ ((g.T + 40#64) ↦₆₄ q.r0 22#5) ∗ ((g.T + 48#64) ↦₆₄ s7) ∗
      ((g.T + 56#64) ↦₆₄ q.s8) ∗ lib.dataInit g.pl ∗ bytesIn g.ro g.p q.a ∗
      bytesIn g.roK g.kp q.ks ∗ q.F) (Satisfies.of_eq h (by ac_rfl)),
    r _ _ ((q.cv L x a4).mem g.c ∗ (g.T ↦₆₄ q.r0 29#5) ∗
      ((g.T + 8#64) ↦₆₄ q.r0 30#5) ∗ ((g.T + 16#64) ↦₆₄ q.r0 19#5) ∗
      ((g.T + 24#64) ↦₆₄ q.r0 20#5) ∗ ((g.T + 32#64) ↦₆₄ q.r0 21#5) ∗ ((g.T + 48#64) ↦₆₄ s7) ∗
      ((g.T + 56#64) ↦₆₄ q.s8) ∗ lib.dataInit g.pl ∗ bytesIn g.ro g.p q.a ∗
      bytesIn g.roK g.kp q.ks ∗ q.F) (Satisfies.of_eq h (by ac_rfl)), ?_⟩
  exact sat64_read (F := (q.cv L x a4).mem g.c ∗ (g.T ↦₆₄ q.r0 29#5) ∗
      ((g.T + 8#64) ↦₆₄ q.r0 30#5) ∗ ((g.T + 16#64) ↦₆₄ q.r0 19#5) ∗
      ((g.T + 24#64) ↦₆₄ q.r0 20#5) ∗ ((g.T + 32#64) ↦₆₄ q.r0 21#5) ∗
      ((g.T + 40#64) ↦₆₄ q.r0 22#5) ∗
      ((g.T + 56#64) ↦₆₄ q.s8) ∗ lib.dataInit g.pl ∗ bytesIn g.ro g.p q.a ∗
      bytesIn g.roK g.kp q.ks ∗ q.F) (Satisfies.of_eq h (by ac_rfl))

/-- Save `x23`. -/
theorem wr_s7 (h : Mem g q m L x a4 s7) (w : BitVec 64) :
    Mem g q (m.write64 (g.T + 48#64) w) L x a4 w := by
  unfold Mem Slots at h ⊢
  simp only [sepConj_assoc] at h ⊢
  have := sat64_write (show m ⊨ ((g.T + 48#64) ↦₆₄ s7) ∗ ((q.cv L x a4).mem g.c ∗
      (g.T ↦₆₄ q.r0 29#5) ∗
      ((g.T + 8#64) ↦₆₄ q.r0 30#5) ∗ ((g.T + 16#64) ↦₆₄ q.r0 19#5) ∗
      ((g.T + 24#64) ↦₆₄ q.r0 20#5) ∗ ((g.T + 32#64) ↦₆₄ q.r0 21#5) ∗
      ((g.T + 40#64) ↦₆₄ q.r0 22#5) ∗
      ((g.T + 56#64) ↦₆₄ q.s8) ∗ lib.dataInit g.pl ∗ bytesIn g.ro g.p q.a ∗
      bytesIn g.roK g.kp q.ks ∗ q.F) from Satisfies.of_eq h (by ac_rfl)) w
  exact Satisfies.of_eq this (by ac_rfl)

/-- Everything in memory but the context. -/
abbrev Out (g : G) (q : Q) (s7 : BitVec 64) : SepProp :=
  Slots g q s7 ∗ lib.dataInit g.pl ∗ bytesIn g.ro g.p q.a ∗ bytesIn g.roK g.kp q.ks ∗ q.F

/-- The two length words. -/
theorem rd_len (h : Mem g q m L x a4 s7) :
    m.read64 (g.c + 48#64) = L ∧ m.canRead (g.c + 48#64) 8 = true ∧
    m.canWrite (g.c + 48#64) 8 = true ∧
    m.read64 (g.c + 56#64) = q.v.M ∧ m.canRead (g.c + 56#64) 8 = true := by
  unfold Mem CV.mem at h
  simp only [sepConj_assoc] at h
  have a := sat64_read (m := m) (a := g.c + 48#64) (v := L)
    (F := (g.c ↦ₛ q.v.Y) ∗ ((g.c + 16#64) ↦ₛ q.v.EKi) ∗ ((g.c + 32#64) ↦ₛ q.v.EK0) ∗
      ((g.c + 56#64) ↦₆₄ q.v.M) ∗ ((g.c + 64#64) ↦ₛ x) ∗ ((g.c + 80#64) ↦ₛ q.v.H) ∗
      ((g.c + 96#64) ↦ₛ q.v.HT) ∗ ((g.c + 288#64) ↦ₛ q.v.HR) ∗ ((g.c + 352#64) ↦ₛ q.v.gi) ∗
      ((g.c + 360#64) ↦₆₄ q.v.gh) ∗ ((g.c + 368#64) ↦₆₄ q.v.gm) ∗
      ((g.c + 376#64) ↦ₛ q.v.mres) ∗ ((g.c + 380#64) ↦ₛ a4) ∗ ((g.c + 384#64) ↦₆₄ q.v.blk) ∗
      ((g.c + 392#64) ↦₆₄ q.v.key) ∗ ((g.c + 400#64) ↦ₛ q.v.Xn) ∗ Out g q s7)
    (Satisfies.of_eq h (by unfold Out; ac_rfl))
  have b := sat64_read (m := m) (a := g.c + 56#64) (v := q.v.M)
    (F := (g.c ↦ₛ q.v.Y) ∗ ((g.c + 16#64) ↦ₛ q.v.EKi) ∗ ((g.c + 32#64) ↦ₛ q.v.EK0) ∗
      ((g.c + 48#64) ↦₆₄ L) ∗ ((g.c + 64#64) ↦ₛ x) ∗ ((g.c + 80#64) ↦ₛ q.v.H) ∗
      ((g.c + 96#64) ↦ₛ q.v.HT) ∗ ((g.c + 288#64) ↦ₛ q.v.HR) ∗ ((g.c + 352#64) ↦ₛ q.v.gi) ∗
      ((g.c + 360#64) ↦₆₄ q.v.gh) ∗ ((g.c + 368#64) ↦₆₄ q.v.gm) ∗
      ((g.c + 376#64) ↦ₛ q.v.mres) ∗ ((g.c + 380#64) ↦ₛ a4) ∗ ((g.c + 384#64) ↦₆₄ q.v.blk) ∗
      ((g.c + 392#64) ↦₆₄ q.v.key) ∗ ((g.c + 400#64) ↦ₛ q.v.Xn) ∗ Out g q s7)
    (Satisfies.of_eq h (by unfold Out; ac_rfl))
  exact ⟨a.1, a.2.1, a.2.2, b.1, b.2.1⟩

theorem wr_len (h : Mem g q m L x a4 s7) (w : BitVec 64) :
    Mem g q (m.write64 (g.c + 48#64) w) w x a4 s7 := by
  unfold Mem CV.mem at h ⊢
  simp only [sepConj_assoc] at h ⊢
  have a := sat64_write (m := m) (a := g.c + 48#64) (v := L)
    (F := (g.c ↦ₛ q.v.Y) ∗ ((g.c + 16#64) ↦ₛ q.v.EKi) ∗ ((g.c + 32#64) ↦ₛ q.v.EK0) ∗
      ((g.c + 56#64) ↦₆₄ q.v.M) ∗ ((g.c + 64#64) ↦ₛ x) ∗ ((g.c + 80#64) ↦ₛ q.v.H) ∗
      ((g.c + 96#64) ↦ₛ q.v.HT) ∗ ((g.c + 288#64) ↦ₛ q.v.HR) ∗ ((g.c + 352#64) ↦ₛ q.v.gi) ∗
      ((g.c + 360#64) ↦₆₄ q.v.gh) ∗ ((g.c + 368#64) ↦₆₄ q.v.gm) ∗
      ((g.c + 376#64) ↦ₛ q.v.mres) ∗ ((g.c + 380#64) ↦ₛ a4) ∗ ((g.c + 384#64) ↦₆₄ q.v.blk) ∗
      ((g.c + 392#64) ↦₆₄ q.v.key) ∗ ((g.c + 400#64) ↦ₛ q.v.Xn) ∗ Out g q s7)
    (Satisfies.of_eq h (by unfold Out; ac_rfl)) w
  exact Satisfies.of_eq a (by unfold Out; ac_rfl)

/-- `ares`. -/
theorem rd_ares (h : Mem g q m L x a4 s7) (ha : a4.length = 4) :
    m.canRead (g.c + 380#64) 4 = true ∧ m.canWrite (g.c + 380#64) 4 = true ∧
    (m.read32 (g.c + 380#64)).toNat = uAt 4 a4 0 ∧
    ∀ w : BitVec 32, Mem g q (m.write32 (g.c + 380#64) w) L x (leBytes 4 w) s7 := by
  unfold Mem CV.mem at h
  simp only [sepConj_assoc] at h
  have a : m ⊨ ((g.c + 380#64) ↦ₛ a4) ∗ ((g.c ↦ₛ q.v.Y) ∗ ((g.c + 16#64) ↦ₛ q.v.EKi) ∗
      ((g.c + 32#64) ↦ₛ q.v.EK0) ∗ ((g.c + 48#64) ↦₆₄ L) ∗
      ((g.c + 56#64) ↦₆₄ q.v.M) ∗ ((g.c + 64#64) ↦ₛ x) ∗ ((g.c + 80#64) ↦ₛ q.v.H) ∗
      ((g.c + 96#64) ↦ₛ q.v.HT) ∗ ((g.c + 288#64) ↦ₛ q.v.HR) ∗ ((g.c + 352#64) ↦ₛ q.v.gi) ∗
      ((g.c + 360#64) ↦₆₄ q.v.gh) ∗ ((g.c + 368#64) ↦₆₄ q.v.gm) ∗
      ((g.c + 376#64) ↦ₛ q.v.mres) ∗ ((g.c + 384#64) ↦₆₄ q.v.blk) ∗
      ((g.c + 392#64) ↦₆₄ q.v.key) ∗ ((g.c + 400#64) ↦ₛ q.v.Xn) ∗ Out g q s7) :=
    Satisfies.of_eq h (by unfold Out; ac_rfl)
  have rd := readable_of_rw a
  have z : g.c + 380#64 + BitVec.ofNat 64 0 = g.c + 380#64 := BitVec.add_zero _
  have cr := canRead_slice rd 0 4 (by omega)
  have rv := read32_uAt rd 0 (by omega)
  rw [z] at cr rv
  have s := sat_write32 a 0 (by omega)
  refine ⟨cr, ?_, rv, fun w => ?_⟩
  · have := (s 0).1
    rwa [z] at this
  · have := (s w).2
    rw [z] at this
    have e : splice a4 0 (leBytes 4 w) = leBytes 4 w := by
      unfold splice
      rw [List.take_zero, List.nil_append, List.drop_eq_nil_of_le (by rw [leBytes_length]; omega),
        List.append_nil]
    rw [e] at this
    unfold Mem CV.mem
    simp only [sepConj_assoc]
    exact Satisfies.of_eq this (by unfold Out; ac_rfl)

/-- A byte of `Xi`. -/
theorem xi_byte (h : Mem g q m L x a4 s7) (j : Nat) (hj : j < x.length) :
    m.canRead (g.c + 64#64 + BitVec.ofNat 64 j) 1 = true ∧
    m.canWrite (g.c + 64#64 + BitVec.ofNat 64 j) 1 = true ∧
    ∀ b : BitVec 8, Mem g q (m.write8 (g.c + 64#64 + BitVec.ofNat 64 j) b) L (x.set j b) a4 s7 := by
  unfold Mem CV.mem at h
  simp only [sepConj_assoc] at h
  have a : m ⊨ ((g.c + 64#64) ↦ₛ x) ∗ ((g.c ↦ₛ q.v.Y) ∗ ((g.c + 16#64) ↦ₛ q.v.EKi) ∗
      ((g.c + 32#64) ↦ₛ q.v.EK0) ∗ ((g.c + 48#64) ↦₆₄ L) ∗
      ((g.c + 56#64) ↦₆₄ q.v.M) ∗ ((g.c + 80#64) ↦ₛ q.v.H) ∗
      ((g.c + 96#64) ↦ₛ q.v.HT) ∗ ((g.c + 288#64) ↦ₛ q.v.HR) ∗ ((g.c + 352#64) ↦ₛ q.v.gi) ∗
      ((g.c + 360#64) ↦₆₄ q.v.gh) ∗ ((g.c + 368#64) ↦₆₄ q.v.gm) ∗
      ((g.c + 376#64) ↦ₛ q.v.mres) ∗ ((g.c + 380#64) ↦ₛ a4) ∗ ((g.c + 384#64) ↦₆₄ q.v.blk) ∗
      ((g.c + 392#64) ↦₆₄ q.v.key) ∗ ((g.c + 400#64) ↦ₛ q.v.Xn) ∗ Out g q s7) :=
    Satisfies.of_eq h (by unfold Out; ac_rfl)
  have rd := readable_of_rw a
  refine ⟨canRead_slice rd j 1 (by omega), (sat_write8 a j hj 0).1, fun b => ?_⟩
  have := (sat_write8 a j hj b).2
  unfold Mem CV.mem
  simp only [sepConj_assoc]
  exact Satisfies.of_eq this (by unfold Out; ac_rfl)

/-- The function pointers. -/
theorem rd_fns (h : Mem g q m L x a4 s7) :
    m.read64 (g.c + 360#64) = q.v.gh ∧ m.canRead (g.c + 360#64) 8 = true ∧
    m.read64 (g.c + 368#64) = q.v.gm ∧ m.canRead (g.c + 368#64) 8 = true := by
  unfold Mem CV.mem at h
  simp only [sepConj_assoc] at h
  have a := sat64_read (m := m) (a := g.c + 360#64) (v := q.v.gh)
    (F := (g.c ↦ₛ q.v.Y) ∗ ((g.c + 16#64) ↦ₛ q.v.EKi) ∗ ((g.c + 32#64) ↦ₛ q.v.EK0) ∗
      ((g.c + 48#64) ↦₆₄ L) ∗
      ((g.c + 56#64) ↦₆₄ q.v.M) ∗ ((g.c + 64#64) ↦ₛ x) ∗ ((g.c + 80#64) ↦ₛ q.v.H) ∗
      ((g.c + 96#64) ↦ₛ q.v.HT) ∗ ((g.c + 288#64) ↦ₛ q.v.HR) ∗ ((g.c + 352#64) ↦ₛ q.v.gi) ∗
      ((g.c + 368#64) ↦₆₄ q.v.gm) ∗
      ((g.c + 376#64) ↦ₛ q.v.mres) ∗ ((g.c + 380#64) ↦ₛ a4) ∗ ((g.c + 384#64) ↦₆₄ q.v.blk) ∗
      ((g.c + 392#64) ↦₆₄ q.v.key) ∗ ((g.c + 400#64) ↦ₛ q.v.Xn) ∗ Out g q s7)
    (Satisfies.of_eq h (by unfold Out; ac_rfl))
  have b := sat64_read (m := m) (a := g.c + 368#64) (v := q.v.gm)
    (F := (g.c ↦ₛ q.v.Y) ∗ ((g.c + 16#64) ↦ₛ q.v.EKi) ∗ ((g.c + 32#64) ↦ₛ q.v.EK0) ∗
      ((g.c + 48#64) ↦₆₄ L) ∗
      ((g.c + 56#64) ↦₆₄ q.v.M) ∗ ((g.c + 64#64) ↦ₛ x) ∗ ((g.c + 80#64) ↦ₛ q.v.H) ∗
      ((g.c + 96#64) ↦ₛ q.v.HT) ∗ ((g.c + 288#64) ↦ₛ q.v.HR) ∗ ((g.c + 352#64) ↦ₛ q.v.gi) ∗
      ((g.c + 360#64) ↦₆₄ q.v.gh) ∗
      ((g.c + 376#64) ↦ₛ q.v.mres) ∗ ((g.c + 380#64) ↦ₛ a4) ∗ ((g.c + 384#64) ↦₆₄ q.v.blk) ∗
      ((g.c + 392#64) ↦₆₄ q.v.key) ∗ ((g.c + 400#64) ↦ₛ q.v.Xn) ∗ Out g q s7)
    (Satisfies.of_eq h (by unfold Out; ac_rfl))
  exact ⟨a.1, a.2.1, b.1, b.2.1⟩

/-- A byte of the input. -/
theorem in_byte (h : Mem g q m L x a4 s7) (j : Nat) (hj : j < q.a.length) :
    m.canRead (g.p + BitVec.ofNat 64 j) 1 = true := by
  unfold Mem at h
  have a : m ⊨ bytesIn g.ro g.p q.a ∗ ((q.cv L x a4).mem g.c ∗ Slots g q s7 ∗ lib.dataInit g.pl ∗
      bytesIn g.roK g.kp q.ks ∗ q.F) := Satisfies.of_eq h (by ac_rfl)
  exact canRead_slice (readable_of_bytesIn a) j 1 (by omega)

end mem

/-! ## The exits -/

variable {g : G} {q1 q2 : Q}

/-- At `0xe8b8`'s epilogue (`0xe9b8 - …`, offset `0xe930`): restore the registers and return. -/
theorem exit (H : Hyp g q1 q2) (sb1 sb2 : State) (run1 : sb1.status = .Running)
    (run2 : sb2.status = .Running) (r1 r2 : BitVec 5 → BitVec 64) (ps1 ps2 : PState)
    (m1 m2 : Memory) (v1 v2 : BitVec 5 → BitVec 128) (C1 : (P g.pl g.ex).CodeLoaded m1)
    (C2 : (P g.pl g.ex).CodeLoaded m2) (L : BitVec 64) (x1 x2 a4 : List (BitVec 8))
    (s71 s72 : BitVec 64) (M1 : Mem g q1 m1 L x1 a4 s71) (M2 : Mem g q2 m2 L x2 a4 s72)
    (lx1 : x1.length = 16) (lx2 : x2.length = 16) (ha : a4.length = 4) (hb : uAt 4 a4 0 < 16)
    (h0 : r1 0#5 = r2 0#5)
    (k1 : ∀ j : BitVec 5, 23 ≤ j.toNat → j.toNat < 29 → r1 j = q1.r0 j)
    (k2 : ∀ j : BitVec 5, 23 ≤ j.toNat → j.toNat < 29 → r2 j = q2.r0 j) :
    ObsEquiv (P g.pl g.ex) arity g.stop1 g.stop2
      (mkS sb1 (g.pl.base + BitVec.ofNat 64 0xe930) r1 g.T ps1 m1 v1)
      (mkS sb2 (g.pl.base + BitVec.ofNat 64 0xe930) r2 g.T ps2 m2 v2) := by
  have R1 := rd_slots M1
  have R2 := rd_slots M2
  have e8 : g.T + 16#64 + 8#64 = g.T + 24#64 := by rw [BitVec.add_assoc]; rfl
  have e9 : g.T + 32#64 + 8#64 = g.T + 40#64 := by rw [BitVec.add_assoc]; rfl
  -- ldp x19, x20, [sp, #0x10]
  refine ga H 0xe930 run1 run2 C1 C2
    (ex_ldp64_sp 19#5 20#5 (by decide) (by decide) 0x10#64 H.Tal R1.2.2.1.2
      (by rw [e8]; exact R1.2.2.2.1.2))
    (ex_ldp64_sp 19#5 20#5 (by decide) (by decide) 0x10#64 H.Tal R2.2.2.1.2
      (by rw [e8]; exact R2.2.2.2.1.2)) rfl fun C1 C2 => ?_
  rw [pc4, e8, R1.2.2.1.1, R1.2.2.2.1.1, R2.2.2.1.1, R2.2.2.2.1.1]
  -- ldp x21, x22, [sp, #0x20]
  refine ga H 0xe934 run1 run2 C1 C2
    (ex_ldp64_sp 21#5 22#5 (by decide) (by decide) 0x20#64 H.Tal R1.2.2.2.2.1.2
      (by rw [e9]; exact R1.2.2.2.2.2.1.2))
    (ex_ldp64_sp 21#5 22#5 (by decide) (by decide) 0x20#64 H.Tal R2.2.2.2.2.1.2
      (by rw [e9]; exact R2.2.2.2.2.2.1.2)) rfl fun C1 C2 => ?_
  rw [pc4, e9, R1.2.2.2.2.1.1, R1.2.2.2.2.2.1.1, R2.2.2.2.2.1.1, R2.2.2.2.2.2.1.1]
  -- ldp x29, x30, [sp], #0x40
  refine ga H 0xe938 run1 run2 C1 C2
    (ex_ldp64_post_sp 29#5 30#5 (by decide) (by decide) 0x40#64 H.Tal R1.1.2 R1.2.1.2)
    (ex_ldp64_post_sp 29#5 30#5 (by decide) (by decide) 0x40#64 H.Tal R2.1.2 R2.2.1.2)
    rfl fun C1 C2 => ?_
  rw [pc4, R1.1.1, R1.2.1.1, R2.1.1, R2.2.1.1,
    show g.T + 0x40#64 = g.sp from BitVec.sub_add_cancel _ _]
  refine ga H 0xe93c run1 run2 C1 C2 (ex_hint _) (ex_hint _) rfl fun C1 C2 => ?_
  rw [pc4]
  refine ga H 0xe940 run1 run2 C1 C2 (ex_movz64 1#5 (by decide) 0#16)
    (ex_movz64 1#5 (by decide) 0#16) rfl fun C1 C2 => ?_
  rw [pc4]
  refine ga H 0xe944 run1 run2 C1 C2 (ex_movz64 2#5 (by decide) 0#16)
    (ex_movz64 2#5 (by decide) 0#16) rfl fun C1 C2 => ?_
  rw [pc4]
  refine ga H 0xe948 run1 run2 C1 C2 (ex_movz64 3#5 (by decide) 0#16)
    (ex_movz64 3#5 (by decide) 0#16) rfl fun C1 C2 => ?_
  rw [pc4]
  refine ga H 0xe94c run1 run2 C1 C2 (ex_movz64 4#5 (by decide) 0#16)
    (ex_movz64 4#5 (by decide) 0#16) rfl fun C1 C2 => ?_
  rw [pc4]
  refine ga H 0xe950 run1 run2 C1 C2 (ex_movz64 16#5 (by decide) 0#16)
    (ex_movz64 16#5 (by decide) 0#16) rfl fun C1 C2 => ?_
  rw [pc4]
  refine ga H 0xe954 run1 run2 C1 C2 (ex_movz64 17#5 (by decide) 0#16)
    (ex_movz64 17#5 (by decide) 0#16) rfl fun C1 C2 => ?_
  rw [pc4]
  refine ga H 0xe958 run1 run2 C1 C2 ex_ret ex_ret rfl fun C1 C2 => ?_
  -- the return
  have W1 : (q1.cv L x1 a4).Ok g.pl g.kp :=
    ⟨⟨H.h1.ok.wf.Y, H.h1.ok.wf.EKi, H.h1.ok.wf.EK0, lx1, H.h1.ok.wf.H, H.h1.ok.wf.HT,
      H.h1.ok.wf.HR, H.h1.ok.wf.gi, H.h1.ok.wf.mres, ha, H.h1.ok.wf.Xn⟩, H.h1.ok.gh, H.h1.ok.gm,
      H.h1.ok.blk, H.h1.ok.key, H.h1.ok.mres, hb⟩
  have W2 : (q2.cv L x2 a4).Ok g.pl g.kp :=
    ⟨⟨H.h2.ok.wf.Y, H.h2.ok.wf.EKi, H.h2.ok.wf.EK0, lx2, H.h2.ok.wf.H, H.h2.ok.wf.HT,
      H.h2.ok.wf.HR, H.h2.ok.wf.gi, H.h2.ok.wf.mres, ha, H.h2.ok.wf.Xn⟩, H.h2.ok.gh, H.h2.ok.gm,
      H.h2.ok.blk, H.h2.ok.key, H.h2.ok.mres, hb⟩
  have back : ∀ (q : Q) (m : Memory) (x : List (BitVec 8)) (s7 : BitVec 64) (f : State),
      HQ g q → (q.cv L x a4).Ok g.pl g.kp → Mem g q m L x a4 s7 → f.mem = m →
      Returns g.pl (gcmCtx g.pl g.c (g.kp, (q.cv L x a4).list, g.roK, q.ks) ∗
        bytesIn g.ro g.p q.a ∗ stackFrame q.c0 64) q.F f := by
    intro q m x s7 f hq W M e
    unfold Returns gcmCtx
    rw [e]
    simp only [sepConj_assoc]
    rw [sat_pure_sep]
    refine ⟨⟨W.ctx, hq.ks⟩, ?_⟩
    rw [CV.mem_eq W.wf, region_frame q.c0 64 rfl (by omega) (by omega), hq.sp, frame64]
    unfold Mem Slots at M
    have : m ⊨ (∃∗ v0 : BitVec 64, ∃∗ v1 : BitVec 64, ∃∗ v2 : BitVec 64, ∃∗ v3 : BitVec 64,
        ∃∗ v4 : BitVec 64, ∃∗ v5 : BitVec 64, ∃∗ v6 : BitVec 64, ∃∗ v7 : BitVec 64,
        ((g.sp - 64#64) ↦₆₄ v0) ∗ ((g.sp - 56#64) ↦₆₄ v1) ∗ ((g.sp - 48#64) ↦₆₄ v2) ∗
        ((g.sp - 40#64) ↦₆₄ v3) ∗ ((g.sp - 32#64) ↦₆₄ v4) ∗ ((g.sp - 24#64) ↦₆₄ v5) ∗
        ((g.sp - 16#64) ↦₆₄ v6) ∗ ((g.sp - 8#64) ↦₆₄ v7)) ∗
        ((q.cv L x a4).mem g.c ∗ lib.dataInit g.pl ∗ bytesIn g.ro g.p q.a ∗
          bytesIn g.roK g.kp q.ks ∗ q.F) := by
      simp only [sepExists_sepConj, sat_sepExists]
      refine ⟨q.r0 29#5, q.r0 30#5, q.r0 19#5, q.r0 20#5, q.r0 21#5, q.r0 22#5, s7, q.s8,
        Satisfies.of_eq M ?_⟩
      have t : ∀ (a b : BitVec 64), g.sp - 64#64 + a = g.sp - b → g.T + a = g.sp - b :=
        fun _ _ h => h
      rw [t 8#64 56#64 (by bv_omega), t 16#64 48#64 (by bv_omega), t 24#64 40#64 (by bv_omega),
        t 32#64 32#64 (by bv_omega), t 40#64 24#64 (by bv_omega), t 48#64 16#64 (by bv_omega),
        t 56#64 8#64 (by bv_omega), show g.sp - 64#64 = g.T from rfl]
      ac_rfl
    exact Satisfies.of_eq this (by ac_rfl)
  have kept : ∀ (q : Q) (r f : BitVec 5 → BitVec 64),
      (∀ j : BitVec 5, 23 ≤ j.toNat → j.toNat < 29 → r j = q.r0 j) →
      (∀ j : BitVec 5, 23 ≤ j.toNat → j.toNat < 29 → f j = r j) → f 19#5 = q.r0 19#5 →
      f 20#5 = q.r0 20#5 → f 21#5 = q.r0 21#5 → f 22#5 = q.r0 22#5 → f 29#5 = q.r0 29#5 →
      ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → f k = q.c0.regs.regs k := by
    intro q r f kk hf h19 h20 h21 h22 h29 k a b
    by_cases h : 23 ≤ k.toNat ∧ k.toNat < 29
    · rw [hf k h.1 h.2, kk k h.1 h.2]
    · have hk : k = BitVec.ofNat 5 k.toNat := by simp
      generalize hj : k.toNat = j at hk a b h
      subst hk
      have : j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 29 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> assumption
  have lk : ∀ j : BitVec 5, 23 ≤ j.toNat → j.toNat < 29 → j ≠ 1#5 ∧ j ≠ 2#5 ∧ j ≠ 3#5 ∧
      j ≠ 4#5 ∧ j ≠ 16#5 ∧ j ≠ 17#5 ∧ j ≠ 19#5 ∧ j ≠ 20#5 ∧ j ≠ 21#5 ∧ j ≠ 22#5 ∧
      j ≠ 29#5 ∧ j ≠ 30#5 := by
    intro j a b
    have ne : ∀ i : BitVec 5, i.toNat < 23 ∨ 29 ≤ i.toNat → j ≠ i := fun i hi e => by
      subst e; omega
    exact ⟨ne _ (by decide), ne _ (by decide), ne _ (by decide), ne _ (by decide),
      ne _ (by decide), ne _ (by decide), ne _ (by decide), ne _ (by decide),
      ne _ (by decide), ne _ (by decide), ne _ (by decide), ne _ (by decide)⟩
  refine H.fin _ _ _ _ ⟨?_, H.h1.sp.symm, run1, C1, ?_⟩ ⟨?_, H.h2.sp.symm, run2, C2, ?_⟩ ?_
    W1.ctx W2.ctx ?_ (back q1 m1 x1 s71 _ H.h1 W1 M1 rfl) (back q2 m2 x2 s72 _ H.h2 W2 M2 rfl)
  · simp [mkS, upd]
  · intro k a b
    refine kept q1 r1 _ k1 (fun j c d => ?_) (by simp [mkS, upd]) (by simp [mkS, upd])
      (by simp [mkS, upd]) (by simp [mkS, upd]) (by simp [mkS, upd]) k a b
    obtain ⟨n1, n2, n3, n4, n16, n17, n19, n20, n21, n22, n29, n30⟩ := lk j c d
    simp [mkS, upd, n1, n2, n3, n4, n16, n17, n19, n20, n21, n22, n29, n30]
  · simp [mkS, upd]
  · intro k a b
    refine kept q2 r2 _ k2 (fun j c d => ?_) (by simp [mkS, upd]) (by simp [mkS, upd])
      (by simp [mkS, upd]) (by simp [mkS, upd]) (by simp [mkS, upd]) k a b
    obtain ⟨n1, n2, n3, n4, n16, n17, n19, n20, n21, n22, n29, n30⟩ := lk j c d
    simp [mkS, upd, n1, n2, n3, n4, n16, n17, n19, n20, n21, n22, n29, n30]
  · simpa [mkS, upd] using h0
  · refine CV.pub_of W1.wf W2.wf ⟨rfl, H.M, ?_, ?_, H.mres, rfl, ?_, ?_⟩
    · exact H.h1.ok.gh.trans H.h2.ok.gh.symm
    · exact H.h1.ok.gm.trans H.h2.ok.gm.symm
    · exact H.h1.ok.blk.trans H.h2.ok.blk.symm
    · exact H.h1.ok.key.trans H.h2.ok.key.symm

/-- Offset `0xe928`: `mov w0, #0`, store `ares`, return. -/
theorem at28 (H : Hyp g q1 q2) (sb1 sb2 : State) (run1 : sb1.status = .Running)
    (run2 : sb2.status = .Running) (r1 r2 : BitVec 5 → BitVec 64) (ps1 ps2 : PState)
    (m1 m2 : Memory) (v1 v2 : BitVec 5 → BitVec 128) (C1 : (P g.pl g.ex).CodeLoaded m1)
    (C2 : (P g.pl g.ex).CodeLoaded m2) (L : BitVec 64) (x1 x2 a4 : List (BitVec 8))
    (s71 s72 : BitVec 64) (M1 : Mem g q1 m1 L x1 a4 s71) (M2 : Mem g q2 m2 L x2 a4 s72)
    (lx1 : x1.length = 16) (lx2 : x2.length = 16) (ha : a4.length = 4)
    (n : Nat) (hn : n < 16) (h31 : r1 3#5 = BitVec.ofNat 64 n) (h32 : r2 3#5 = BitVec.ofNat 64 n)
    (g1 : Regs g q1 r1) (g2 : Regs g q2 r2) (k1 : r1 23#5 = q1.r0 23#5)
    (k2 : r2 23#5 = q2.r0 23#5) :
    ObsEquiv (P g.pl g.ex) arity g.stop1 g.stop2
      (mkS sb1 (g.pl.base + BitVec.ofNat 64 0xe928) r1 g.T ps1 m1 v1)
      (mkS sb2 (g.pl.base + BitVec.ofNat 64 0xe928) r2 g.T ps2 m2 v2) := by
  have R1 := rd_ares M1 ha
  have R2 := rd_ares M2 ha
  refine ga H 0xe928 run1 run2 C1 C2 (ex_movz32' 0#5 (by decide) 0#16)
    (ex_movz32' 0#5 (by decide) 0#16) rfl fun C1 C2 => ?_
  rw [pc4]
  refine ga H 0xe92c run1 run2 C1 C2
    (ex_strw 3#5 22#5 (by decide) (by decide) 0x17c#64 (by
      simp only [upd_apply, BitVec.reduceEq, if_false, g1.r22]; exact R1.2.1))
    (ex_strw 3#5 22#5 (by decide) (by decide) 0x17c#64 (by
      simp only [upd_apply, BitVec.reduceEq, if_false, g2.r22]; exact R2.2.1))
    (by simp [leakedValues, evalAddrMode, g1.r22, g2.r22]) fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, g1.r22, g2.r22, h31, h32,
    mkS_mem] at C1 C2 ⊢
  have e : (BitVec.ofNat 64 n).truncate 32 = BitVec.ofNat 32 n := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  rw [e] at C1 C2 ⊢
  have hu : uAt 4 (leBytes 4 (BitVec.ofNat 32 n)) 0 = n := by
    interval_cases n <;> decide
  refine exit H sb1 sb2 run1 run2 _ _ ps1 ps2 _ _ v1 v2 C1 C2 L x1 x2 _ s71 s72
    (R1.2.2.2 _) (R2.2.2.2 _) lx1 lx2 (leBytes_length _ _) (by omega) (by simp [upd]) ?_ ?_
  · intro j a b
    have ne : j ≠ 0#5 := fun e => by subst e; simp at a
    rw [upd_ne _ _ ne]
    by_cases h : j = 23#5
    · subst h; exact k1
    · have : 24 ≤ j.toNat := by
        have : j.toNat ≠ 23 := fun e => h (BitVec.eq_of_toNat_eq e)
        omega
      exact g1.hi j this b
  · intro j a b
    have ne : j ≠ 0#5 := fun e => by subst e; simp at a
    rw [upd_ne _ _ ne]
    by_cases h : j = 23#5
    · subst h; exact k2
    · have : 24 ≤ j.toNat := by
        have : j.toNat ≠ 23 := fun e => h (BitVec.eq_of_toNat_eq e)
        omega
      exact g2.hi j this b

end AesGcmCtGcm.Aad
end

section
/-! # `CRYPTO_gcm128_aad`: constant time

The two runs are walked together. `ares`, the length, the two stored lengths and the function
pointers are public, so both runs take the same path; the loops are inductions on the number of
bytes left. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmCtGcm.Aad

open Arm64 Arm64.Obj Leakage AesGcmDebianCt AesGcmCtFw AesGcmCtGcm.A
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

variable {g : G} {q1 q2 : Q}

theorem br_to (b off : BitVec 64) (k t : Nat) (h : BitVec.ofNat 64 k + off = BitVec.ofNat 64 t) :
    b + BitVec.ofNat 64 k + off = b + BitVec.ofNat 64 t := by
  rw [BitVec.add_assoc, h]

theorem ofNat_succ (p : BitVec 64) (i : Nat) :
    p + BitVec.ofNat 64 i + 1#64 = p + BitVec.ofNat 64 (i + 1) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem ofNat_sub1 (n i : Nat) (h : i < n) :
    BitVec.ofNat 64 (n - i) - 1#64 = BitVec.ofNat 64 (n - (i + 1)) := by
  rw [show n - i = n - (i + 1) + 1 by omega, BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

theorem ofNat_ne0 (n : Nat) (h : n < 2 ^ 64) : (BitVec.ofNat 64 n = 0#64) ↔ n = 0 := by
  constructor
  · intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat] at this
    omega
  · intro e; subst e; rfl

/-- `ldr x23, [sp, #0x30]`, then the common exit. -/
theorem at24 (H : Hyp g q1 q2) (sb1 sb2 : State) (run1 : sb1.status = .Running)
    (run2 : sb2.status = .Running) (r1 r2 : BitVec 5 → BitVec 64) (ps1 ps2 : PState)
    (m1 m2 : Memory) (v1 v2 : BitVec 5 → BitVec 128) (C1 : (P g.pl g.ex).CodeLoaded m1)
    (C2 : (P g.pl g.ex).CodeLoaded m2) (L : BitVec 64) (x1 x2 a4 : List (BitVec 8))
    (M1 : Mem g q1 m1 L x1 a4 (q1.r0 23#5)) (M2 : Mem g q2 m2 L x2 a4 (q2.r0 23#5))
    (lx1 : x1.length = 16) (lx2 : x2.length = 16) (ha : a4.length = 4)
    (n : Nat) (hn : n < 16) (h31 : r1 3#5 = BitVec.ofNat 64 n) (h32 : r2 3#5 = BitVec.ofNat 64 n)
    (g1 : Regs g q1 r1) (g2 : Regs g q2 r2) :
    ObsEquiv (P g.pl g.ex) arity g.stop1 g.stop2
      (mkS sb1 (g.pl.base + BitVec.ofNat 64 0xe924) r1 g.T ps1 m1 v1)
      (mkS sb2 (g.pl.base + BitVec.ofNat 64 0xe924) r2 g.T ps2 m2 v2) := by
  have R1 := (rd_slots M1).2.2.2.2.2.2
  have R2 := (rd_slots M2).2.2.2.2.2.2
  refine ga H 0xe924 run1 run2 C1 C2
    (ex_ldr64_sp 23#5 (by decide) 0x30#64 H.Tal R1.2.1)
    (ex_ldr64_sp 23#5 (by decide) 0x30#64 H.Tal R2.2.1) rfl fun C1 C2 => ?_
  rw [pc4, show (0x30#64 : BitVec 64) = 48#64 from rfl, R1.1, R2.1]
  exact at28 H sb1 sb2 run1 run2 _ _ ps1 ps2 m1 m2 v1 v2 C1 C2 L x1 x2 a4 _ _ M1 M2 lx1 lx2 ha
    n hn (by simp [upd, h31]) (by simp [upd, h32]) (g1.upd _ _ (Or.inr (Or.inl rfl)))
    (g2.upd _ _ (Or.inr (Or.inl rfl))) (by simp [upd]) (by simp [upd])

/-- The byte loop over the last partial block (`0xe908`), `d + 1` bytes to go. -/
theorem tail_loop (H : Hyp g q1 q2) (L : BitVec 64) (a4 : List (BitVec 8)) (ha : a4.length = 4)
    (k rem : Nat) (hk : k + rem = g.n) (hrem : rem < 16) :
    ∀ (d i : Nat), i + d + 1 = rem →
    ∀ (sb1 sb2 : State), sb1.status = .Running → sb2.status = .Running →
    ∀ (r1 r2 : BitVec 5 → BitVec 64) (ps1 ps2 : PState) (m1 m2 : Memory)
      (v1 v2 : BitVec 5 → BitVec 128), (P g.pl g.ex).CodeLoaded m1 →
      (P g.pl g.ex).CodeLoaded m2 → ∀ (x1 x2 : List (BitVec 8)),
      Mem g q1 m1 L x1 a4 (q1.r0 23#5) → Mem g q2 m2 L x2 a4 (q2.r0 23#5) →
      x1.length = 16 → x2.length = 16 → Regs g q1 r1 → Regs g q2 r2 →
      r1 1#5 = g.c + 64#64 → r2 1#5 = g.c + 64#64 →
      r1 20#5 = BitVec.ofNat 64 i → r2 20#5 = BitVec.ofNat 64 i →
      r1 19#5 = BitVec.ofNat 64 rem → r2 19#5 = BitVec.ofNat 64 rem →
      r1 21#5 = g.p + BitVec.ofNat 64 k → r2 21#5 = g.p + BitVec.ofNat 64 k →
      r1 3#5 = BitVec.ofNat 64 rem → r2 3#5 = BitVec.ofNat 64 rem →
      ObsEquiv (P g.pl g.ex) arity g.stop1 g.stop2
        (mkS sb1 (g.pl.base + BitVec.ofNat 64 0xe908) r1 g.T ps1 m1 v1)
        (mkS sb2 (g.pl.base + BitVec.ofNat 64 0xe908) r2 g.T ps2 m2 v2) := by
  intro d
  induction d with
  | zero => ?_
  | succ d ih => ?_
  all_goals
    intro i hi sb1 sb2 run1 run2 r1 r2 ps1 ps2 m1 m2 v1 v2 C1 C2 x1 x2 M1 M2 lx1 lx2 g1 g2
      e11 e12 e201 e202 e191 e192 e211 e212 e31 e32
    have B1 := xi_byte M1 i (by omega)
    have B2 := xi_byte M2 i (by omega)
    have I1 := in_byte M1 (k + i) (by rw [H.h1.len]; omega)
    have I2 := in_byte M2 (k + i) (by rw [H.h2.len]; omega)
    have ea : g.p + BitVec.ofNat 64 k + BitVec.ofNat 64 i = g.p + BitVec.ofNat 64 (k + i) := by
      rw [BitVec.add_assoc, BitVec.ofNat_add]
    -- ldrb w0, [x1, x20]
    refine ga H 0xe908 run1 run2 C1 C2
      (ex_ldrb_reg 0#5 1#5 20#5 (by decide) (by decide) (by decide)
        (by rw [e11, e201]; exact B1.1))
      (ex_ldrb_reg 0#5 1#5 20#5 (by decide) (by decide) (by decide)
        (by rw [e12, e202]; exact B2.1))
      (by simp [leakedValues, evalAddrMode, e11, e12, e201, e202]) fun C1 C2 => ?_
    simp only [pc4, e11, e12, e201, e202, mkS_mem] at C1 C2 ⊢
    -- ldrb w2, [x21, x20]
    refine ga H 0xe90c run1 run2 C1 C2
      (ex_ldrb_reg 2#5 21#5 20#5 (by decide) (by decide) (by decide) (by
        simp only [upd_apply, BitVec.reduceEq, if_false, e211, e201]; rw [ea]; exact I1))
      (ex_ldrb_reg 2#5 21#5 20#5 (by decide) (by decide) (by decide) (by
        simp only [upd_apply, BitVec.reduceEq, if_false, e212, e202]; rw [ea]; exact I2))
      (by simp [leakedValues, evalAddrMode, e211, e212, e201, e202]) fun C1 C2 => ?_
    simp only [pc4, upd_apply, BitVec.reduceEq, if_false, if_true, e201, e202, e211, e212,
      mkS_mem] at C1 C2 ⊢
    -- eor w0, w0, w2
    refine ga H 0xe910 run1 run2 C1 C2
      (ex_eor32 0#5 0#5 2#5 (by decide) (by decide) (by decide))
      (ex_eor32 0#5 0#5 2#5 (by decide) (by decide) (by decide)) rfl fun C1 C2 => ?_
    simp only [pc4, upd_apply, BitVec.reduceEq, if_false, if_true, mkS_mem] at C1 C2 ⊢
    -- strb w0, [x1, x20]
    refine ga H 0xe914 run1 run2 C1 C2
      (ex_strb_reg 0#5 1#5 20#5 (by decide) (by decide) (by decide) (by
        simp only [upd_apply, BitVec.reduceEq, if_false, e11, e201]; exact B1.2.1))
      (ex_strb_reg 0#5 1#5 20#5 (by decide) (by decide) (by decide) (by
        simp only [upd_apply, BitVec.reduceEq, if_false, e12, e202]; exact B2.2.1))
      (by simp [leakedValues, evalAddrMode, e11, e12, e201, e202]) fun C1 C2 => ?_
    simp only [pc4, upd_apply, BitVec.reduceEq, if_false, if_true, e11, e12, e201, e202,
      mkS_mem] at C1 C2 ⊢
    replace M1 := fun b => B1.2.2 b
    replace M2 := fun b => B2.2.2 b
    -- add x20, x20, #1
    refine ga H 0xe918 run1 run2 C1 C2
      (ex_add_imm 20#5 20#5 (by decide) (by decide) 0x001#12)
      (ex_add_imm 20#5 20#5 (by decide) (by decide) 0x001#12) rfl fun C1 C2 => ?_
    simp only [pc4, upd_apply, BitVec.reduceEq, if_false, if_true, e201, e202,
      show (0x001#12).zeroExtend 64 = 1#64 from rfl,
      show BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) from (BitVec.ofNat_add i 1).symm,
      mkS_mem] at C1 C2 ⊢
    -- cmp x19, x20
    refine ga H 0xe91c run1 run2 C1 C2
      (ex_cmp_reg 19#5 20#5 (by decide) (by decide))
      (ex_cmp_reg 19#5 20#5 (by decide) (by decide)) rfl fun C1 C2 => ?_
    simp only [pc4, upd_apply, BitVec.reduceEq, if_false, if_true, e191, e192, mkS_mem]
      at C1 C2 ⊢
    -- b.ne
    refine ga H 0xe920 run1 run2 C1 C2
      (ex_bcond .NE 0xffffffffffffffe8#64) (ex_bcond .NE 0xffffffffffffffe8#64) rfl
      fun C1 C2 => ?_
    have hne : (BitVec.ofNat 64 rem = BitVec.ofNat 64 (i + 1)) ↔ rem = i + 1 := by
      constructor
      · intro e
        have := congrArg BitVec.toNat e
        simp only [BitVec.toNat_ofNat] at this
        omega
      · intro e; rw [e]
    simp only [ne_cmp, ne_eq, hne, decide_eq_true_eq, mkS_mem] at C1 C2 ⊢
  · -- the last byte
    have e : rem = i + 1 := by omega
    rw [if_neg (not_not_intro e), pc4]
    exact at24 H sb1 sb2 run1 run2 _ _ _ _ _ _ v1 v2 C1 C2 L _ _ a4 (M1 _) (M2 _)
      (by simpa using lx1) (by simpa using lx2) ha rem hrem (by simp [upd, e31])
      (by simp [upd, e32])
      (by repeat' first
            | exact g1
            | refine Regs.upd ?_ _ _ (by decide))
      (by repeat' first
            | exact g2
            | refine Regs.upd ?_ _ _ (by decide))
  · have e : ¬ rem = i + 1 := by omega
    rw [if_pos e, br_to _ 0xffffffffffffffe8#64 0xe920 0xe908 (by decide)]
    exact ih (i + 1) (by omega) sb1 sb2 run1 run2 _ _ _ _ _ _ v1 v2 C1 C2 _ _ (M1 _) (M2 _)
      (by simpa using lx1) (by simpa using lx2)
      (by repeat' first
            | exact g1
            | refine Regs.upd ?_ _ _ (by decide))
      (by repeat' first
            | exact g2
            | refine Regs.upd ?_ _ _ (by decide))
      (by simp [upd, e11]) (by simp [upd, e12]) (by simp [upd]) (by simp [upd])
      (by simp [upd, e191]) (by simp [upd, e192]) (by simp [upd, e211]) (by simp [upd, e212])
      (by simp [upd, e31]) (by simp [upd, e32])

/-- Offset `0xe8f8`: fewer than 16 bytes left. -/
theorem after_bulk (H : Hyp g q1 q2) (L : BitVec 64) (a4 : List (BitVec 8)) (ha : a4.length = 4)
    (k rem : Nat) (hk : k + rem = g.n) (hrem : rem < 16)
    (sb1 sb2 : State) (run1 : sb1.status = .Running) (run2 : sb2.status = .Running)
    (r1 r2 : BitVec 5 → BitVec 64) (ps1 ps2 : PState) (m1 m2 : Memory)
    (v1 v2 : BitVec 5 → BitVec 128) (C1 : (P g.pl g.ex).CodeLoaded m1)
    (C2 : (P g.pl g.ex).CodeLoaded m2) (x1 x2 : List (BitVec 8))
    (M1 : Mem g q1 m1 L x1 a4 (q1.r0 23#5)) (M2 : Mem g q2 m2 L x2 a4 (q2.r0 23#5))
    (lx1 : x1.length = 16) (lx2 : x2.length = 16) (g1 : Regs g q1 r1) (g2 : Regs g q2 r2)
    (e201 : r1 20#5 = 0#64) (e202 : r2 20#5 = 0#64)
    (e191 : r1 19#5 = BitVec.ofNat 64 rem) (e192 : r2 19#5 = BitVec.ofNat 64 rem)
    (e211 : r1 21#5 = g.p + BitVec.ofNat 64 k) (e212 : r2 21#5 = g.p + BitVec.ofNat 64 k) :
    ObsEquiv (P g.pl g.ex) arity g.stop1 g.stop2
      (mkS sb1 (g.pl.base + BitVec.ofNat 64 0xe8f8) r1 g.T ps1 m1 v1)
      (mkS sb2 (g.pl.base + BitVec.ofNat 64 0xe8f8) r2 g.T ps2 m2 v2) := by
  refine ga H 0xe8f8 run1 run2 C1 C2 (ex_movz32' 3#5 (by decide) 0#16)
    (ex_movz32' 3#5 (by decide) 0#16) rfl fun C1 C2 => ?_
  simp only [pc4, mkS_mem] at C1 C2 ⊢
  refine ga H 0xe8fc run1 run2 C1 C2 (ex_cbz 19#5 (by decide) 0x28#64)
    (ex_cbz 19#5 (by decide) 0x28#64) rfl fun C1 C2 => ?_
  simp only [upd_apply, BitVec.reduceEq, if_false, e191, e192, ofNat_ne0 rem (by omega),
    mkS_mem] at C1 C2 ⊢
  by_cases h0 : rem = 0
  · rw [if_pos h0, br_to _ 0x28#64 0xe8fc 0xe924 (by decide)]
    exact at24 H sb1 sb2 run1 run2 _ _ _ _ _ _ v1 v2 C1 C2 L x1 x2 a4 M1 M2 lx1 lx2 ha 0
      (by omega) (by simp [upd]) (by simp [upd]) (g1.upd _ _ (Or.inl (by decide)))
      (g2.upd _ _ (Or.inl (by decide)))
  rw [if_neg h0, pc4]
  have e32 : ((BitVec.ofNat 64 rem).truncate 32).zeroExtend 64 = BitVec.ofNat 64 rem := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  refine ga H 0xe900 run1 run2 C1 C2 (ex_mov32 3#5 19#5 (by decide) (by decide))
    (ex_mov32 3#5 19#5 (by decide) (by decide)) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, e191, e192, e32, mkS_mem] at C1 C2 ⊢
  refine ga H 0xe904 run1 run2 C1 C2
    (ex_add_imm 1#5 22#5 (by decide) (by decide) 0x040#12)
    (ex_add_imm 1#5 22#5 (by decide) (by decide) 0x040#12) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, g1.r22, g2.r22,
    show (0x040#12).zeroExtend 64 = 64#64 from rfl, mkS_mem] at C1 C2 ⊢
  exact tail_loop H L a4 ha k rem hk hrem (rem - 1) 0 (by omega) sb1 sb2 run1 run2 _ _ _ _ _ _
    v1 v2 C1 C2 x1 x2 M1 M2 lx1 lx2
    (by repeat' first
          | exact g1
          | refine Regs.upd ?_ _ _ (by decide))
    (by repeat' first
          | exact g2
          | refine Regs.upd ?_ _ _ (by decide))
    (by simp [upd]) (by simp [upd]) (by simp [upd, e201]) (by simp [upd, e202])
    (by simp [upd, e191]) (by simp [upd, e192]) (by simp [upd, e211]) (by simp [upd, e212])
    (by simp [upd]) (by simp [upd])

/-! ## The calls -/

/-- What stays behind when `gcm_ghash_v8` is called on `l` input bytes at offset `k`. -/
def Frm (g : G) (q : Q) (L : BitVec 64) (a4 : List (BitVec 8)) (s7 : BitVec 64) (k l : Nat) :
    SepProp :=
  (g.c ↦ₛ q.v.Y) ∗ ((g.c + 16#64) ↦ₛ q.v.EKi) ∗ ((g.c + 32#64) ↦ₛ q.v.EK0) ∗
  ((g.c + 48#64) ↦₆₄ L) ∗ ((g.c + 56#64) ↦₆₄ q.v.M) ∗ ((g.c + 80#64) ↦ₛ q.v.H) ∗
  ((g.c + 288#64) ↦ₛ q.v.HR) ∗ ((g.c + 352#64) ↦ₛ q.v.gi) ∗ ((g.c + 360#64) ↦₆₄ q.v.gh) ∗
  ((g.c + 368#64) ↦₆₄ q.v.gm) ∗ ((g.c + 376#64) ↦ₛ q.v.mres) ∗ ((g.c + 380#64) ↦ₛ a4) ∗
  ((g.c + 384#64) ↦₆₄ q.v.blk) ∗ ((g.c + 392#64) ↦₆₄ q.v.key) ∗ ((g.c + 400#64) ↦ₛ q.v.Xn) ∗
  Slots g q s7 ∗ bytesIn g.ro g.p (q.a.take k) ∗
  bytesIn g.ro (g.p + BitVec.ofNat 64 (k + l)) (q.a.drop (k + l)) ∗
  bytesIn g.roK g.kp q.ks ∗ q.F

theorem mem_split {q : Q} {m : Memory} {L : BitVec 64} {x a4 : List (BitVec 8)} {s7 : BitVec 64}
    (k l : Nat) (h : k + l ≤ q.a.length) :
    Mem g q m L x a4 s7 ↔ m ⊨ (((g.c + 64#64) ↦ₛ x) ∗ ((g.c + 96#64) ↦ₛ q.v.HT) ∗
      bytesIn g.ro (g.p + BitVec.ofNat 64 k) ((q.a.drop k).take l)) ∗ lib.dataInit g.pl ∗
      Frm g q L a4 s7 k l := by
  have e : q.a = q.a.take k ++ ((q.a.drop k).take l ++ q.a.drop (k + l)) := by
    rw [show q.a.drop (k + l) = (q.a.drop k).drop l by rw [List.drop_drop],
      List.take_append_drop, List.take_append_drop]
  have l1 : (q.a.take k).length = k := by rw [List.length_take]; omega
  have l2 : ((q.a.drop k).take l).length = l := by
    rw [List.length_take, List.length_drop]; omega
  have eb : bytesIn g.ro g.p q.a = bytesIn g.ro g.p (q.a.take k) ∗
      bytesIn g.ro (g.p + BitVec.ofNat 64 k) ((q.a.drop k).take l) ∗
      bytesIn g.ro (g.p + BitVec.ofNat 64 (k + l)) (q.a.drop (k + l)) := by
    conv => lhs; rw [e]
    rw [bytesIn_append, bytesIn_append, l1, l2, BitVec.add_assoc, ← BitVec.ofNat_add]
  have ee : ((q.cv L x a4).mem g.c ∗ Slots g q s7 ∗ lib.dataInit g.pl ∗ bytesIn g.ro g.p q.a ∗
      bytesIn g.roK g.kp q.ks ∗ q.F) = ((((g.c + 64#64) ↦ₛ x) ∗ ((g.c + 96#64) ↦ₛ q.v.HT) ∗
      bytesIn g.ro (g.p + BitVec.ofNat 64 k) ((q.a.drop k).take l)) ∗ lib.dataInit g.pl ∗
      Frm g q L a4 s7 k l) := by
    rw [eb]
    unfold CV.mem Frm
    simp only [sepConj_assoc]
    ac_rfl
  unfold Mem
  rw [ee]

theorem pub_ro : (false : Bool) = false ∧ g.ro = g.ro := ⟨rfl, rfl⟩

/-- `blr` to `gcm_ghash_v8` from `0xe8f4`, on `l` bytes at offset `k`. -/
theorem call_ghash (H : Hyp g q1 q2) (L : BitVec 64) (a4 : List (BitVec 8)) (s71 s72 : BitVec 64)
    (k l : Nat) (hk : k + l ≤ g.n) (hl : 16 ≤ l) (hm : l % 16 = 0)
    (sb1 sb2 : State) (run1 : sb1.status = .Running) (run2 : sb2.status = .Running)
    (r1 r2 : BitVec 5 → BitVec 64) (ps1 ps2 : PState) (m1 m2 : Memory)
    (v1 v2 : BitVec 5 → BitVec 128) (C1 : (P g.pl g.ex).CodeLoaded m1)
    (C2 : (P g.pl g.ex).CodeLoaded m2) (x1 x2 : List (BitVec 8))
    (M1 : Mem g q1 m1 L x1 a4 s71) (M2 : Mem g q2 m2 L x2 a4 s72)
    (lx1 : x1.length = 16) (lx2 : x2.length = 16)
    (a01 : r1 0#5 = g.c + 64#64) (a02 : r2 0#5 = g.c + 64#64)
    (a11 : r1 1#5 = g.c + 96#64) (a12 : r2 1#5 = g.c + 96#64)
    (a21 : r1 2#5 = g.p + BitVec.ofNat 64 k) (a22 : r2 2#5 = g.p + BitVec.ofNat 64 k)
    (a31 : r1 3#5 = BitVec.ofNat 64 l) (a32 : r2 3#5 = BitVec.ofNat 64 l)
    (a41 : r1 4#5 = q1.v.gh) (a42 : r2 4#5 = q2.v.gh)
    (cont : ∀ (f1 f2 : State) (y1 y2 : List (BitVec 8)), y1.length = 16 → y2.length = 16 →
      f1.status = .Running → f2.status = .Running → (P g.pl g.ex).CodeLoaded f1.mem →
      (P g.pl g.ex).CodeLoaded f2.mem → Mem g q1 f1.mem L y1 a4 s71 →
      Mem g q2 f2.mem L y2 a4 s72 →
      (∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → f1.regs.regs j = r1 j) →
      (∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → f2.regs.regs j = r2 j) →
      ObsEquiv (P g.pl g.ex) arity g.stop1 g.stop2
        (mkS f1 (g.pl.base + BitVec.ofNat 64 0xe8f8) f1.regs.regs g.T f1.pstate f1.mem
          f1.vregs.regs)
        (mkS f2 (g.pl.base + BitVec.ofNat 64 0xe8f8) f2.regs.regs g.T f2.pstate f2.mem
          f2.vregs.regs)) :
    ObsEquiv (P g.pl g.ex) arity g.stop1 g.stop2
      (mkS sb1 (g.pl.base + BitVec.ofNat 64 0xe8f4) r1 g.T ps1 m1 v1)
      (mkS sb2 (g.pl.base + BitVec.ofNat 64 0xe8f4) r2 g.T ps2 m2 v2) := by
  refine ga H 0xe8f4 run1 run2 C1 C2 (ex_blr _ _ _ _ _ _ _ _ 4#5 (by decide))
    (ex_blr _ _ _ _ _ _ _ _ 4#5 (by decide)) rfl fun C1 C2 => ?_
  simp only [pc4, a41, a42, H.h1.ok.gh, H.h2.ok.gh, mkS_mem] at C1 C2 ⊢
  have hf := ctPublicCallOk_gcm_ghash_v8.2.2 g.pl g.ex H.env
  have s1 := (mem_split (g := g) k l (by rw [H.h1.len]; exact hk)).mp M1
  have s2 := (mem_split (g := g) k l (by rw [H.h2.len]; exact hk)).mp M2
  have len1 : ((q1.a.drop k).take l).length = l := by
    rw [List.length_take, List.length_drop, H.h1.len]; omega
  have len2 : ((q2.a.drop k).take l).length = l := by
    rw [List.length_take, List.length_drop, H.h2.len]; omega
  have nl := H.nlt
  have pre : ∀ (q : Q) (x : List (BitVec 8)) (c : State) (R : SepProp), x.length = 16 →
      q.v.HT.length = 192 → ((q.a.drop k).take l).length = l →
      c.readReg64 .x0 = g.c + 64#64 → c.readReg64 .x1 = g.c + 96#64 →
      c.readReg64 .x2 = g.p + BitVec.ofNat 64 k → c.readReg64 .x3 = BitVec.ofNat 64 l →
      (c.mem ⊨ (((g.c + 64#64) ↦ₛ x) ∗ ((g.c + 96#64) ↦ₛ q.v.HT) ∗
        bytesIn g.ro (g.p + BitVec.ofNat 64 k) ((q.a.drop k).take l)) ∗ R) →
      c.mem ⊨ ghashPre g.pl (false, g.ro, x, q.v.HT, (q.a.drop k).take l) c ∗ R := by
    intro q x c R hx hh hlen h0 h1 h2 h3 h
    simp only [ghashPre, h0, h1, h2, h3, bytesIn_false, sepConj_assoc]
    rw [sat_pure_sep]
    refine ⟨⟨hx, hh, ?_, by rw [hlen]; exact hl, by rw [hlen]; exact hm⟩,
      Satisfies.of_eq h (by simp only [sepConj_assoc])⟩
    rw [hlen, BitVec.toNat_ofNat]; omega
  refine hf g.stop1 g.stop2 H.stop _ _ (false, g.ro, x1, q1.v.HT, (q1.a.drop k).take l)
    (false, g.ro, x2, q2.v.HT, (q2.a.drop k).take l) (Frm g q1 L a4 s71 k l)
    (Frm g q2 L a4 s72 k l)
    ⟨rfl, rfl, run1, run2, C1, C2, rfl, H.Tal, by simp [mkS, upd]⟩ ?_ pub_ro
    (pre q1 x1 _ _ lx1 H.h1.ok.wf.HT len1 (by simp [mkS_readGpr, upd, a01])
      (by simp [mkS_readGpr, upd, a11]) (by simp [mkS_readGpr, upd, a21])
      (by simp [mkS_readGpr, upd, a31]) s1)
    (pre q2 x2 _ _ lx2 H.h2.ok.wf.HT len2 (by simp [mkS_readGpr, upd, a02])
      (by simp [mkS_readGpr, upd, a12]) (by simp [mkS_readGpr, upd, a22])
      (by simp [mkS_readGpr, upd, a32]) s2) ?_
  · intro j hj
    have : j = 0#5 ∨ j = 1#5 ∨ j = 2#5 ∨ j = 3#5 := by
      have : j.toNat = 0 ∨ j.toNat = 1 ∨ j.toNat = 2 ∨ j.toNat = 3 := by omega
      rcases this with h | h | h | h
      · exact Or.inl (BitVec.eq_of_toNat_eq h)
      · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))
      · exact Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq h)))
      · exact Or.inr (Or.inr (Or.inr (BitVec.eq_of_toNat_eq h)))
    rcases this with rfl | rfl | rfl | rfl <;>
      simp [mkS, upd, a01, a02, a11, a12, a21, a22, a31, a32]
  intro f1 f2 R1 R2 hpost
  simp only [ghashPost] at hpost
  obtain ⟨⟨y1, ly1, P1⟩, ⟨y2, ly2, P2⟩⟩ := hpost
  have back : ∀ (q : Q) (y : List (BitVec 8)) (c f : State) (s7 : BitVec 64),
      k + l ≤ q.a.length → c.readReg64 .x0 = g.c + 64#64 → c.readReg64 .x1 = g.c + 96#64 →
      c.readReg64 .x2 = g.p + BitVec.ofNat 64 k →
      Returns g.pl ((c.readReg64 .x0 ↦ₛ y) ∗ bytesIn false (c.readReg64 .x1) q.v.HT ∗
        bytesIn g.ro (c.readReg64 .x2) ((q.a.drop k).take l)) (Frm g q L a4 s7 k l) f →
      Mem g q f.mem L y a4 s7 := by
    intro q y c f s7 hh h0 h1 h2 h
    rw [mem_split k l hh]
    unfold Returns at h
    rwa [h0, h1, h2, bytesIn_false] at h
  have B1 := back q1 y1 _ f1 s71 (by rw [H.h1.len]; exact hk) (by simp [mkS_readGpr, upd, a01])
    (by simp [mkS_readGpr, upd, a11]) (by simp [mkS_readGpr, upd, a21]) P1
  have B2 := back q2 y2 _ f2 s72 (by rw [H.h2.len]; exact hk) (by simp [mkS_readGpr, upd, a02])
    (by simp [mkS_readGpr, upd, a12]) (by simp [mkS_readGpr, upd, a22]) P2
  have p1 : f1.pc = g.pl.base + BitVec.ofNat 64 0xe8f8 := by rw [R1.pc]; simp [mkS, upd]
  have p2 : f2.pc = g.pl.base + BitVec.ofNat 64 0xe8f8 := by rw [R2.pc]; simp [mkS, upd]
  have s1' : f1.sp = g.T := R1.sp
  have s2' : f2.sp = g.T := R2.sp
  have kk : ∀ (r : BitVec 5 → BitVec 64) (y : BitVec 64) (j : BitVec 5), 19 ≤ j.toNat →
      j.toNat < 30 → upd r 30#5 y j = r j := by
    intro r y j a b
    exact upd_ne _ _ (fun e => by subst e; simp at b)
  have K := cont f1 f2 y1 y2 ly1 ly2 R1.run R2.run R1.code R2.code B1 B2
    (fun j a b => (R1.kept j a b).trans (kk r1 _ j a b))
    (fun j a b => (R2.kept j a b).trans (kk r2 _ j a b))
  exact oe_congr (by rw [← p1, ← s1']; exact (mkS_self f1).symm)
    (by rw [← p2, ← s2']; exact (mkS_self f2).symm) K

/-- `blr` to `gcm_gmult_v8` from `0xe99c`, the branch back, and the rest from `0xe8d0`. -/
theorem call_gmult (H : Hyp g q1 q2) (L : BitVec 64) (a4 : List (BitVec 8)) (s71 s72 : BitVec 64)
    (sb1 sb2 : State) (run1 : sb1.status = .Running) (run2 : sb2.status = .Running)
    (r1 r2 : BitVec 5 → BitVec 64) (ps1 ps2 : PState) (m1 m2 : Memory)
    (v1 v2 : BitVec 5 → BitVec 128) (C1 : (P g.pl g.ex).CodeLoaded m1)
    (C2 : (P g.pl g.ex).CodeLoaded m2) (x1 x2 : List (BitVec 8))
    (M1 : Mem g q1 m1 L x1 a4 s71) (M2 : Mem g q2 m2 L x2 a4 s72)
    (lx1 : x1.length = 16) (lx2 : x2.length = 16)
    (a01 : r1 0#5 = g.c + 64#64) (a02 : r2 0#5 = g.c + 64#64)
    (a11 : r1 1#5 = g.c + 96#64) (a12 : r2 1#5 = g.c + 96#64)
    (a21 : r1 2#5 = q1.v.gm) (a22 : r2 2#5 = q2.v.gm)
    (cont : ∀ (f1 f2 : State) (y1 y2 : List (BitVec 8)), y1.length = 16 → y2.length = 16 →
      f1.status = .Running → f2.status = .Running → (P g.pl g.ex).CodeLoaded f1.mem →
      (P g.pl g.ex).CodeLoaded f2.mem → Mem g q1 f1.mem L y1 a4 s71 →
      Mem g q2 f2.mem L y2 a4 s72 →
      (∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → f1.regs.regs j = r1 j) →
      (∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → f2.regs.regs j = r2 j) →
      ObsEquiv (P g.pl g.ex) arity g.stop1 g.stop2
        (mkS f1 (g.pl.base + BitVec.ofNat 64 0xe9a0) f1.regs.regs g.T f1.pstate f1.mem
          f1.vregs.regs)
        (mkS f2 (g.pl.base + BitVec.ofNat 64 0xe9a0) f2.regs.regs g.T f2.pstate f2.mem
          f2.vregs.regs)) :
    ObsEquiv (P g.pl g.ex) arity g.stop1 g.stop2
      (mkS sb1 (g.pl.base + BitVec.ofNat 64 0xe99c) r1 g.T ps1 m1 v1)
      (mkS sb2 (g.pl.base + BitVec.ofNat 64 0xe99c) r2 g.T ps2 m2 v2) := by
  refine ga H 0xe99c run1 run2 C1 C2 (ex_blr _ _ _ _ _ _ _ _ 2#5 (by decide))
    (ex_blr _ _ _ _ _ _ _ _ 2#5 (by decide)) rfl fun C1 C2 => ?_
  simp only [pc4, a21, a22, H.h1.ok.gm, H.h2.ok.gm, mkS_mem] at C1 C2 ⊢
  have hf := ctPublicCallOk_gcm_gmult_v8.2.2 g.pl g.ex H.env
  have s1 := (mem_split (g := g) (q := q1) 0 0 (by omega)).mp M1
  have s2 := (mem_split (g := g) (q := q2) 0 0 (by omega)).mp M2
  have pre : ∀ (q : Q) (x : List (BitVec 8)) (c : State) (R : SepProp), x.length = 16 →
      q.v.HT.length = 192 → c.readReg64 .x0 = g.c + 64#64 → c.readReg64 .x1 = g.c + 96#64 →
      (c.mem ⊨ (((g.c + 64#64) ↦ₛ x) ∗ ((g.c + 96#64) ↦ₛ q.v.HT)) ∗ R) →
      c.mem ⊨ gmultPre g.pl (false, x, q.v.HT) c ∗ R := by
    intro q x c R hx hh h0 h1 h
    simp only [gmultPre, h0, h1, bytesIn_false, sepConj_assoc]
    rw [sat_pure_sep]
    exact ⟨⟨hx, hh⟩, Satisfies.of_eq h (by simp only [sepConj_assoc])⟩
  have mv : ∀ (q : Q) (m : Memory) (x : List (BitVec 8)) (s7 : BitVec 64),
      (m ⊨ (((g.c + 64#64) ↦ₛ x) ∗ ((g.c + 96#64) ↦ₛ q.v.HT) ∗
        bytesIn g.ro (g.p + BitVec.ofNat 64 0) ((q.a.drop 0).take 0)) ∗ lib.dataInit g.pl ∗
        Frm g q L a4 s7 0 0) →
      m ⊨ (((g.c + 64#64) ↦ₛ x) ∗ ((g.c + 96#64) ↦ₛ q.v.HT)) ∗ lib.dataInit g.pl ∗
        (bytesIn g.ro (g.p + BitVec.ofNat 64 0) ((q.a.drop 0).take 0) ∗
        Frm g q L a4 s7 0 0) := fun q m x s7 h => Satisfies.of_eq h (by ac_rfl)
  refine hf g.stop1 g.stop2 H.stop _ _ (false, x1, q1.v.HT) (false, x2, q2.v.HT)
    (bytesIn g.ro (g.p + BitVec.ofNat 64 0) ((q1.a.drop 0).take 0) ∗ Frm g q1 L a4 s71 0 0)
    (bytesIn g.ro (g.p + BitVec.ofNat 64 0) ((q2.a.drop 0).take 0) ∗ Frm g q2 L a4 s72 0 0)
    ⟨rfl, rfl, run1, run2, C1, C2, rfl, H.Tal, by simp [mkS, upd]⟩ ?_ rfl
    (pre q1 x1 _ _ lx1 H.h1.ok.wf.HT (by simp [mkS_readGpr, upd, a01])
      (by simp [mkS_readGpr, upd, a11]) (mv q1 _ _ _ s1))
    (pre q2 x2 _ _ lx2 H.h2.ok.wf.HT (by simp [mkS_readGpr, upd, a02])
      (by simp [mkS_readGpr, upd, a12]) (mv q2 _ _ _ s2)) ?_
  · intro j hj
    have : j = 0#5 ∨ j = 1#5 := by
      have : j.toNat = 0 ∨ j.toNat = 1 := by omega
      rcases this with h | h
      · exact Or.inl (BitVec.eq_of_toNat_eq h)
      · exact Or.inr (BitVec.eq_of_toNat_eq h)
    rcases this with rfl | rfl <;> simp [mkS, upd, a01, a02, a11, a12]
  intro f1 f2 R1 R2 hpost
  simp only [gmultPost] at hpost
  obtain ⟨⟨y1, ly1, P1⟩, ⟨y2, ly2, P2⟩⟩ := hpost
  have back : ∀ (q : Q) (y : List (BitVec 8)) (c f : State) (s7 : BitVec 64),
      c.readReg64 .x0 = g.c + 64#64 → c.readReg64 .x1 = g.c + 96#64 →
      Returns g.pl ((c.readReg64 .x0 ↦ₛ y) ∗ bytesIn false (c.readReg64 .x1) q.v.HT)
        (bytesIn g.ro (g.p + BitVec.ofNat 64 0) ((q.a.drop 0).take 0) ∗ Frm g q L a4 s7 0 0) f →
      Mem g q f.mem L y a4 s7 := by
    intro q y c f s7 h0 h1 h
    rw [mem_split 0 0 (by omega)]
    unfold Returns at h
    rw [h0, h1, bytesIn_false] at h
    exact Satisfies.of_eq h (by ac_rfl)
  have B1 := back q1 y1 _ f1 s71 (by simp [mkS_readGpr, upd, a01])
    (by simp [mkS_readGpr, upd, a11]) P1
  have B2 := back q2 y2 _ f2 s72 (by simp [mkS_readGpr, upd, a02])
    (by simp [mkS_readGpr, upd, a12]) P2
  have p1 : f1.pc = g.pl.base + BitVec.ofNat 64 0xe9a0 := by rw [R1.pc]; simp [mkS, upd]
  have p2 : f2.pc = g.pl.base + BitVec.ofNat 64 0xe9a0 := by rw [R2.pc]; simp [mkS, upd]
  have s1' : f1.sp = g.T := R1.sp
  have s2' : f2.sp = g.T := R2.sp
  have kk : ∀ (r : BitVec 5 → BitVec 64) (y : BitVec 64) (j : BitVec 5), 19 ≤ j.toNat →
      j.toNat < 30 → upd r 30#5 y j = r j := by
    intro r y j a b
    exact upd_ne _ _ (fun e => by subst e; simp at b)
  have K := cont f1 f2 y1 y2 ly1 ly2 R1.run R2.run R1.code R2.code B1 B2
    (fun j a b => (R1.kept j a b).trans (kk r1 _ j a b))
    (fun j a b => (R2.kept j a b).trans (kk r2 _ j a b))
  exact oe_congr (by rw [← p1, ← s1']; exact (mkS_self f1).symm)
    (by rw [← p2, ← s2']; exact (mkS_self f2).symm) K

/-! ## The bulk of the input -/

theorem and_f0 (x : BitVec 64) :
    (x &&& 0xfffffffffffffff0#64).toNat = x.toNat / 16 * 16 := by
  have e : x &&& 0xfffffffffffffff0#64 = (x >>> 4) <<< 4 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    interval_cases i <;> simp
  rw [e, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq]
  have := x.isLt
  omega

/-- Offset `0xe8d0`: at a block boundary, `rem` bytes remain; `x23` is saved. -/
theorem bulk (H : Hyp g q1 q2) (L : BitVec 64) (a4 : List (BitVec 8)) (ha : a4.length = 4)
    (k rem : Nat) (hk : k + rem = g.n)
    (sb1 sb2 : State) (run1 : sb1.status = .Running) (run2 : sb2.status = .Running)
    (r1 r2 : BitVec 5 → BitVec 64) (ps1 ps2 : PState) (m1 m2 : Memory)
    (v1 v2 : BitVec 5 → BitVec 128) (C1 : (P g.pl g.ex).CodeLoaded m1)
    (C2 : (P g.pl g.ex).CodeLoaded m2) (x1 x2 : List (BitVec 8))
    (M1 : Mem g q1 m1 L x1 a4 (q1.r0 23#5)) (M2 : Mem g q2 m2 L x2 a4 (q2.r0 23#5))
    (lx1 : x1.length = 16) (lx2 : x2.length = 16) (g1 : Regs g q1 r1) (g2 : Regs g q2 r2)
    (e201 : r1 20#5 = 0#64) (e202 : r2 20#5 = 0#64)
    (e191 : r1 19#5 = BitVec.ofNat 64 rem) (e192 : r2 19#5 = BitVec.ofNat 64 rem)
    (e211 : r1 21#5 = g.p + BitVec.ofNat 64 k) (e212 : r2 21#5 = g.p + BitVec.ofNat 64 k) :
    ObsEquiv (P g.pl g.ex) arity g.stop1 g.stop2
      (mkS sb1 (g.pl.base + BitVec.ofNat 64 0xe8d0) r1 g.T ps1 m1 v1)
      (mkS sb2 (g.pl.base + BitVec.ofNat 64 0xe8d0) r2 g.T ps2 m2 v2) := by
  have nl := H.nlt
  have em : BitVec.ofNat 64 rem &&& 0xfffffffffffffff0#64 = BitVec.ofNat 64 (rem / 16 * 16) := by
    apply BitVec.eq_of_toNat_eq
    rw [and_f0, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have esub : BitVec.ofNat 64 rem - BitVec.ofNat 64 (rem / 16 * 16) =
      BitVec.ofNat 64 (rem - rem / 16 * 16) := by
    rw [show BitVec.ofNat 64 rem =
      BitVec.ofNat 64 (rem - rem / 16 * 16) + BitVec.ofNat 64 (rem / 16 * 16) by
      rw [← BitVec.ofNat_add]; congr 1; omega]
    exact BitVec.add_sub_cancel _ _
  refine ga H 0xe8d0 run1 run2 C1 C2
    (ex_ands64 23#5 19#5 (by decide) (by decide) 0xfffffffffffffff0#64)
    (ex_ands64 23#5 19#5 (by decide) (by decide) 0xfffffffffffffff0#64) rfl fun C1 C2 => ?_
  simp only [pc4, e191, e192, em, mkS_mem] at C1 C2 ⊢
  refine ga H 0xe8d4 run1 run2 C1 C2 (ex_bcond .EQ 0x24#64) (ex_bcond .EQ 0x24#64) rfl
    fun C1 C2 => ?_
  have hz : (ConditionHolds .EQ
      { n := (BitVec.ofNat 64 (rem / 16 * 16)).msb, z := BitVec.ofNat 64 (rem / 16 * 16) == 0#64,
        c := false, v := false } = true) ↔ rem / 16 * 16 = 0 := by
    simp only [ConditionHolds, beq_iff_eq]
    rw [ofNat_ne0 _ (by omega)]
  simp only [hz, mkS_mem] at C1 C2 ⊢
  by_cases h0 : rem / 16 * 16 = 0
  · rw [if_pos h0, br_to _ 0x24#64 0xe8d4 0xe8f8 (by decide)]
    exact after_bulk H L a4 ha k rem hk (by omega) sb1 sb2 run1 run2 _ _ _ _ _ _ v1 v2 C1 C2
      x1 x2 M1 M2 lx1 lx2 (g1.upd _ _ (Or.inr (Or.inl rfl)))
      (g2.upd _ _ (Or.inr (Or.inl rfl))) (by simp [upd, e201]) (by simp [upd, e202])
      (by simp [upd, e191]) (by simp [upd, e192]) (by simp [upd, e211]) (by simp [upd, e212])
  rw [if_neg h0, pc4]
  have F1 := rd_fns M1
  have F2 := rd_fns M2
  -- ldr x4, [x22, #0x168]
  refine ga H 0xe8d8 run1 run2 C1 C2
    (ex_ldr64_gpr 4#5 22#5 (by decide) (by decide) 0x168#64 (by
      simp only [upd_apply, BitVec.reduceEq, if_false, g1.r22]; exact F1.2.1))
    (ex_ldr64_gpr 4#5 22#5 (by decide) (by decide) 0x168#64 (by
      simp only [upd_apply, BitVec.reduceEq, if_false, g2.r22]; exact F2.2.1))
    (by simp [leakedValues, evalAddrMode, upd, g1.r22, g2.r22]) fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, g1.r22, g2.r22, F1.1, F2.1,
    mkS_mem] at C1 C2 ⊢
  refine ga H 0xe8dc run1 run2 C1 C2 (ex_mov 2#5 21#5 (by decide) (by decide))
    (ex_mov 2#5 21#5 (by decide) (by decide)) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, e211, e212, mkS_mem] at C1 C2 ⊢
  refine ga H 0xe8e0 run1 run2 C1 C2 (ex_mov 3#5 23#5 (by decide) (by decide))
    (ex_mov 3#5 23#5 (by decide) (by decide)) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, if_true, mkS_mem] at C1 C2 ⊢
  refine ga H 0xe8e4 run1 run2 C1 C2
    (ex_add_imm 1#5 22#5 (by decide) (by decide) 0x060#12)
    (ex_add_imm 1#5 22#5 (by decide) (by decide) 0x060#12) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, g1.r22, g2.r22,
    show (0x060#12).zeroExtend 64 = 96#64 from rfl, mkS_mem] at C1 C2 ⊢
  refine ga H 0xe8e8 run1 run2 C1 C2
    (ex_add_imm 0#5 22#5 (by decide) (by decide) 0x040#12)
    (ex_add_imm 0#5 22#5 (by decide) (by decide) 0x040#12) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, g1.r22, g2.r22,
    show (0x040#12).zeroExtend 64 = 64#64 from rfl, mkS_mem] at C1 C2 ⊢
  refine ga H 0xe8ec run1 run2 C1 C2
    (ex_add_shift0 21#5 21#5 23#5 (by decide) (by decide) (by decide))
    (ex_add_shift0 21#5 21#5 23#5 (by decide) (by decide) (by decide)) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, if_true, e211, e212,
    show ∀ j : Nat, g.p + BitVec.ofNat 64 k + BitVec.ofNat 64 j = g.p + BitVec.ofNat 64 (k + j)
      from fun j => by rw [BitVec.add_assoc, ← BitVec.ofNat_add], mkS_mem] at C1 C2 ⊢
  refine ga H 0xe8f0 run1 run2 C1 C2
    (ex_sub_shift0 19#5 19#5 23#5 (by decide) (by decide) (by decide))
    (ex_sub_shift0 19#5 19#5 23#5 (by decide) (by decide) (by decide)) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, if_true, e191, e192, esub,
    mkS_mem] at C1 C2 ⊢
  refine call_ghash H L a4 (q1.r0 23#5) (q2.r0 23#5) k (rem / 16 * 16) (by omega) (by omega)
    (by omega) sb1 sb2 run1 run2 _ _ _ _ _ _ v1 v2 C1 C2 x1 x2 M1 M2 lx1 lx2
    (by simp [upd]) (by simp [upd]) (by simp [upd]) (by simp [upd]) (by simp [upd])
    (by simp [upd]) (by simp [upd]) (by simp [upd]) (by simp [upd]) (by simp [upd]) ?_
  intro f1 f2 y1 y2 ly1 ly2 h1 h2 D1 D2 N1 N2 K1 K2
  have G1 : Regs g q1 f1.regs.regs := Regs.kept (by
    repeat' first
      | exact g1
      | refine Regs.upd ?_ _ _ (by decide)) K1
  have G2 : Regs g q2 f2.regs.regs := Regs.kept (by
    repeat' first
      | exact g2
      | refine Regs.upd ?_ _ _ (by decide)) K2
  exact after_bulk H L a4 ha (k + rem / 16 * 16) (rem - rem / 16 * 16) (by omega) (by omega)
    f1 f2 h1 h2 _ _ _ _ _ _ _ _ D1 D2 y1 y2 N1 N2 ly1 ly2 G1 G2
    (by rw [K1 _ (by decide) (by decide)]; simp [upd, e201])
    (by rw [K2 _ (by decide) (by decide)]; simp [upd, e202])
    (by rw [K1 _ (by decide) (by decide)]; simp [upd])
    (by rw [K2 _ (by decide) (by decide)]; simp [upd])
    (by rw [K1 _ (by decide) (by decide)]; simp [upd])
    (by rw [K2 _ (by decide) (by decide)]; simp [upd])

/-- Offset `0xe988`: the head loop is over. -/
theorem after_head (H : Hyp g q1 q2) (L : BitVec 64) (a4 : List (BitVec 8)) (ha : a4.length = 4)
    (k rem j : Nat) (hk : k + rem = g.n) (hj : j < 16) (s71 s72 : BitVec 64)
    (sb1 sb2 : State) (run1 : sb1.status = .Running) (run2 : sb2.status = .Running)
    (r1 r2 : BitVec 5 → BitVec 64) (ps1 ps2 : PState) (m1 m2 : Memory)
    (v1 v2 : BitVec 5 → BitVec 128) (C1 : (P g.pl g.ex).CodeLoaded m1)
    (C2 : (P g.pl g.ex).CodeLoaded m2) (x1 x2 : List (BitVec 8))
    (M1 : Mem g q1 m1 L x1 a4 s71) (M2 : Mem g q2 m2 L x2 a4 s72)
    (lx1 : x1.length = 16) (lx2 : x2.length = 16) (g1 : Regs g q1 r1) (g2 : Regs g q2 r2)
    (e231 : r1 23#5 = q1.r0 23#5) (e232 : r2 23#5 = q2.r0 23#5)
    (e201 : r1 20#5 = 0#64) (e202 : r2 20#5 = 0#64)
    (e191 : r1 19#5 = BitVec.ofNat 64 rem) (e192 : r2 19#5 = BitVec.ofNat 64 rem)
    (e211 : r1 21#5 = g.p + BitVec.ofNat 64 k) (e212 : r2 21#5 = g.p + BitVec.ofNat 64 k)
    (e31 : r1 3#5 = BitVec.ofNat 64 j) (e32 : r2 3#5 = BitVec.ofNat 64 j) :
    ObsEquiv (P g.pl g.ex) arity g.stop1 g.stop2
      (mkS sb1 (g.pl.base + BitVec.ofNat 64 0xe988) r1 g.T ps1 m1 v1)
      (mkS sb2 (g.pl.base + BitVec.ofNat 64 0xe988) r2 g.T ps2 m2 v2) := by
  refine ga H 0xe988 run1 run2 C1 C2 (ex_cbzW true 3#5 (by decide) 0xffffffffffffffa0#64)
    (ex_cbzW true 3#5 (by decide) 0xffffffffffffffa0#64) rfl fun C1 C2 => ?_
  have hz : ((decide ((BitVec.ofNat 64 j).truncate 32 = 0#32) != true) = true) ↔ j ≠ 0 := by
    have et : (BitVec.ofNat 64 j).truncate 32 = BitVec.ofNat 32 j := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    have : (BitVec.ofNat 32 j = 0#32) ↔ j = 0 := by
      constructor
      · intro e
        have := congrArg BitVec.toNat e
        simp only [BitVec.toNat_ofNat] at this
        omega
      · intro e; subst e; rfl
    rw [et]
    by_cases h : j = 0
    · simp [this.mpr h, h]
    · simp [mt this.mp h, h]
  simp only [e31, e32, hz, mkS_mem] at C1 C2 ⊢
  by_cases h0 : j ≠ 0
  · rw [if_pos h0, br_to _ 0xffffffffffffffa0#64 0xe988 0xe928 (by decide)]
    exact at28 H sb1 sb2 run1 run2 _ _ ps1 ps2 m1 m2 v1 v2 C1 C2 L x1 x2 a4 s71 s72 M1 M2 lx1
      lx2 ha j hj e31 e32 g1 g2 e231 e232
  rw [if_neg h0, pc4]
  have F1 := rd_fns M1
  have F2 := rd_fns M2
  refine ga H 0xe98c run1 run2 C1 C2
    (ex_ldr64_gpr 2#5 22#5 (by decide) (by decide) 0x170#64 (by rw [g1.r22]; exact F1.2.2.2))
    (ex_ldr64_gpr 2#5 22#5 (by decide) (by decide) 0x170#64 (by rw [g2.r22]; exact F2.2.2.2))
    (by simp [leakedValues, evalAddrMode, g1.r22, g2.r22]) fun C1 C2 => ?_
  simp only [pc4, g1.r22, g2.r22, F1.2.2.1, F2.2.2.1, mkS_mem] at C1 C2 ⊢
  refine ga H 0xe990 run1 run2 C1 C2
    (ex_str64_sp 23#5 (by decide) 0x30#64 H.Tal (rd_slots M1).2.2.2.2.2.2.2.2)
    (ex_str64_sp 23#5 (by decide) 0x30#64 H.Tal (rd_slots M2).2.2.2.2.2.2.2.2)
    rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, e231, e232,
    show (0x30#64 : BitVec 64) = 48#64 from rfl, mkS_mem] at C1 C2 ⊢
  have N1 := wr_s7 M1 (q1.r0 23#5)
  have N2 := wr_s7 M2 (q2.r0 23#5)
  generalize m1.write64 (g.T + 48#64) (q1.r0 23#5) = n1 at N1 C1 ⊢
  generalize m2.write64 (g.T + 48#64) (q2.r0 23#5) = n2 at N2 C2 ⊢
  refine ga H 0xe994 run1 run2 C1 C2
    (ex_add_imm 1#5 22#5 (by decide) (by decide) 0x060#12)
    (ex_add_imm 1#5 22#5 (by decide) (by decide) 0x060#12) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, g1.r22, g2.r22,
    show (0x060#12).zeroExtend 64 = 96#64 from rfl, mkS_mem] at C1 C2 ⊢
  refine ga H 0xe998 run1 run2 C1 C2
    (ex_add_imm 0#5 22#5 (by decide) (by decide) 0x040#12)
    (ex_add_imm 0#5 22#5 (by decide) (by decide) 0x040#12) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, g1.r22, g2.r22,
    show (0x040#12).zeroExtend 64 = 64#64 from rfl, mkS_mem] at C1 C2 ⊢
  refine call_gmult H L a4 (q1.r0 23#5) (q2.r0 23#5) sb1 sb2 run1 run2 _ _ _ _ _ _ v1 v2 C1 C2
    x1 x2 N1 N2 lx1 lx2 (by simp [upd]) (by simp [upd]) (by simp [upd]) (by simp [upd])
    (by simp [upd]) (by simp [upd]) ?_
  intro f1 f2 y1 y2 ly1 ly2 h1 h2 D1 D2 O1 O2 K1 K2
  refine ga H 0xe9a0 h1 h2 D1 D2 (ex_b 0xffffffffffffff30#64) (ex_b 0xffffffffffffff30#64) rfl
    fun D1 D2 => ?_
  rw [br_to _ 0xffffffffffffff30#64 0xe9a0 0xe8d0 (by decide)]
  have G1 : Regs g q1 f1.regs.regs := Regs.kept (by
    repeat' first
      | exact g1
      | refine Regs.upd ?_ _ _ (by decide)) K1
  have G2 : Regs g q2 f2.regs.regs := Regs.kept (by
    repeat' first
      | exact g2
      | refine Regs.upd ?_ _ _ (by decide)) K2
  exact bulk H L a4 ha k rem hk f1 f2 h1 h2 _ _ _ _ _ _ _ _ D1 D2 y1 y2 O1 O2 ly1 ly2 G1 G2
    (by rw [K1 _ (by decide) (by decide)]; simp [upd, e201])
    (by rw [K2 _ (by decide) (by decide)]; simp [upd, e202])
    (by rw [K1 _ (by decide) (by decide)]; simp [upd, e191])
    (by rw [K2 _ (by decide) (by decide)]; simp [upd, e192])
    (by rw [K1 _ (by decide) (by decide)]; simp [upd, e211])
    (by rw [K2 _ (by decide) (by decide)]; simp [upd, e212])

/-! ## The head loop -/

theorem and_nibble (n : Nat) (hn : n < 16) :
    (((BitVec.ofNat 64 n).truncate 32 + (0x001#12).zeroExtend 32).zeroExtend 64).truncate 32 &&&
      (0x0000000f0000000f#64).truncate 32 = BitVec.ofNat 32 ((n + 1) % 16) := by
  interval_cases n <;> decide

/-- After `ands w3` and `ccmp x19, #0, #4, ne`: `b.ne` is taken iff both are nonzero. -/
theorem head_flags (w : BitVec 32) (x : BitVec 64) :
    ConditionHolds .NE (if ConditionHolds .NE { n := w.msb, z := w == 0#32, c := false, v := false }
        = true then (AddWithCarry64 x (~~~(0#64)) true).2 else PState.ofBits4 0x4#4) =
      decide (w ≠ 0#32 ∧ x ≠ 0#64) := by
  by_cases h : w = 0#32
  · have e : (w == 0#32) = true := by simp [h]
    have c : ¬ ConditionHolds .NE { n := w.msb, z := w == 0#32, c := false, v := false } = true := by
      simp [ConditionHolds, e]
    rw [if_neg c, show ConditionHolds .NE (PState.ofBits4 0x4#4) = false by decide]
    simp [h]
  · have e : (w == 0#32) = false := beq_eq_false_iff_ne.mpr h
    have c : ConditionHolds .NE { n := w.msb, z := w == 0#32, c := false, v := false } = true := by
      simp [ConditionHolds, e]
    rw [if_pos c, ne_cmp]
    simp [h]

/-- Offset `0xe960`: absorb bytes into the partial block, `d + 1` input bytes left. -/
theorem head_loop (H : Hyp g q1 q2) (L : BitVec 64) (a4 : List (BitVec 8)) (ha : a4.length = 4) :
    ∀ (d i j : Nat), i + d + 1 = g.n → j < 16 → ∀ (s71 s72 : BitVec 64)
    (sb1 sb2 : State), sb1.status = .Running → sb2.status = .Running →
    ∀ (r1 r2 : BitVec 5 → BitVec 64) (ps1 ps2 : PState) (m1 m2 : Memory)
      (v1 v2 : BitVec 5 → BitVec 128), (P g.pl g.ex).CodeLoaded m1 →
      (P g.pl g.ex).CodeLoaded m2 → ∀ (x1 x2 : List (BitVec 8)),
      Mem g q1 m1 L x1 a4 s71 → Mem g q2 m2 L x2 a4 s72 →
      x1.length = 16 → x2.length = 16 → Regs g q1 r1 → Regs g q2 r2 →
      r1 23#5 = q1.r0 23#5 → r2 23#5 = q2.r0 23#5 → r1 20#5 = 0#64 → r2 20#5 = 0#64 →
      r1 19#5 = BitVec.ofNat 64 (g.n - i) → r2 19#5 = BitVec.ofNat 64 (g.n - i) →
      r1 21#5 = g.p + BitVec.ofNat 64 i → r2 21#5 = g.p + BitVec.ofNat 64 i →
      r1 3#5 = BitVec.ofNat 64 j → r2 3#5 = BitVec.ofNat 64 j →
      ObsEquiv (P g.pl g.ex) arity g.stop1 g.stop2
        (mkS sb1 (g.pl.base + BitVec.ofNat 64 0xe960) r1 g.T ps1 m1 v1)
        (mkS sb2 (g.pl.base + BitVec.ofNat 64 0xe960) r2 g.T ps2 m2 v2) := by
  intro d
  induction d with
  | zero => ?_
  | succ d ih => ?_
  all_goals
    intro i j hi hj s71 s72 sb1 sb2 run1 run2 r1 r2 ps1 ps2 m1 m2 v1 v2 C1 C2 x1 x2 M1 M2 lx1
      lx2 g1 g2 e231 e232 e201 e202 e191 e192 e211 e212 e31 e32
    have nl := H.nlt
    have B1 := xi_byte M1 j (by omega)
    have B2 := xi_byte M2 j (by omega)
    have I1 := in_byte M1 i (by rw [H.h1.len]; omega)
    have I2 := in_byte M2 i (by rw [H.h2.len]; omega)
    have euxt : ((BitVec.ofNat 64 j).truncate 32).zeroExtend 64 = BitVec.ofNat 64 j := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    have eaddr : g.c + BitVec.ofNat 64 j + 64#64 = g.c + 64#64 + BitVec.ofNat 64 j := by
      rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 j), ← BitVec.add_assoc]
    -- add x0, x22, w3, uxtw
    refine ga H 0xe960 run1 run2 C1 C2
      (ex_add_uxtw 0#5 22#5 3#5 (by decide) (by decide) (by decide))
      (ex_add_uxtw 0#5 22#5 3#5 (by decide) (by decide) (by decide)) rfl fun C1 C2 => ?_
    simp only [pc4, g1.r22, g2.r22, e31, e32, euxt, mkS_mem] at C1 C2 ⊢
    -- ldrb w1, [x21], #1
    refine ga H 0xe964 run1 run2 C1 C2
      (ex_ldrb_post1 1#5 21#5 (by decide) (by decide) (by decide) 1#64 (by
        simp only [upd_apply, BitVec.reduceEq, if_false, e211]; exact I1))
      (ex_ldrb_post1 1#5 21#5 (by decide) (by decide) (by decide) 1#64 (by
        simp only [upd_apply, BitVec.reduceEq, if_false, e212]; exact I2))
      (by simp [leakedValues, evalAddrMode, upd, e211, e212]) fun C1 C2 => ?_
    simp only [pc4, upd_apply, BitVec.reduceEq, if_false, e211, e212, ofNat_succ,
      mkS_mem] at C1 C2 ⊢
    -- add w3, w3, #1
    refine ga H 0xe968 run1 run2 C1 C2
      (ex_add_imm32 3#5 3#5 (by decide) (by decide) 0x001#12)
      (ex_add_imm32 3#5 3#5 (by decide) (by decide) 0x001#12) rfl fun C1 C2 => ?_
    simp only [pc4, upd_apply, BitVec.reduceEq, if_false, e31, e32, mkS_mem] at C1 C2 ⊢
    -- sub x19, x19, #1
    refine ga H 0xe96c run1 run2 C1 C2
      (ex_sub_imm 19#5 19#5 (by decide) (by decide) 0x001#12)
      (ex_sub_imm 19#5 19#5 (by decide) (by decide) 0x001#12) rfl fun C1 C2 => ?_
    simp only [pc4, upd_apply, BitVec.reduceEq, if_false, e191, e192,
      show (0x001#12).zeroExtend 64 = 1#64 from rfl, ofNat_sub1 g.n i (by omega),
      mkS_mem] at C1 C2 ⊢
    -- ands w3, w3, #0xf
    refine ga H 0xe970 run1 run2 C1 C2
      (ex_ands32 3#5 3#5 (by decide) (by decide) 0x0000000f0000000f#64)
      (ex_ands32 3#5 3#5 (by decide) (by decide) 0x0000000f0000000f#64) rfl fun C1 C2 => ?_
    simp only [pc4, upd_apply, BitVec.reduceEq, if_false, if_true, and_nibble j hj,
      show ((BitVec.ofNat 32 ((j + 1) % 16)).zeroExtend 64) = BitVec.ofNat 64 ((j + 1) % 16) by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        omega, mkS_mem] at C1 C2 ⊢
    -- ldrb w4, [x0, #0x40]
    refine ga H 0xe974 run1 run2 C1 C2
      (ex_ldrb_off 4#5 0#5 (by decide) (by decide) 0x40#64 (by
        simp only [upd_apply, BitVec.reduceEq, if_false, if_true, eaddr]; exact B1.1))
      (ex_ldrb_off 4#5 0#5 (by decide) (by decide) 0x40#64 (by
        simp only [upd_apply, BitVec.reduceEq, if_false, if_true, eaddr]; exact B2.1))
      (by simp [leakedValues, evalAddrMode, upd]) fun C1 C2 => ?_
    simp only [pc4, upd_apply, BitVec.reduceEq, if_false, if_true, eaddr, mkS_mem] at C1 C2 ⊢
    -- ccmp x19, #0, #4, ne
    refine ga H 0xe978 run1 run2 C1 C2
      (ex_ccmpI0 19#5 (by decide) 0x4#4 .NE) (ex_ccmpI0 19#5 (by decide) 0x4#4 .NE) rfl
      fun C1 C2 => ?_
    simp only [pc4, upd_apply, BitVec.reduceEq, if_false, if_true, mkS_mem] at C1 C2 ⊢
    -- eor w4, w4, w1
    refine ga H 0xe97c run1 run2 C1 C2
      (ex_eor32 4#5 4#5 1#5 (by decide) (by decide) (by decide))
      (ex_eor32 4#5 4#5 1#5 (by decide) (by decide) (by decide)) rfl fun C1 C2 => ?_
    simp only [pc4, upd_apply, BitVec.reduceEq, if_false, if_true, mkS_mem] at C1 C2 ⊢
    -- strb w4, [x0, #0x40]
    refine ga H 0xe980 run1 run2 C1 C2
      (ex_strb_off 4#5 0#5 (by decide) (by decide) 0x40#64 (by
        simp only [upd_apply, BitVec.reduceEq, if_false, if_true, eaddr]; exact B1.2.1))
      (ex_strb_off 4#5 0#5 (by decide) (by decide) 0x40#64 (by
        simp only [upd_apply, BitVec.reduceEq, if_false, if_true, eaddr]; exact B2.2.1))
      (by simp [leakedValues, evalAddrMode, upd]) fun C1 C2 => ?_
    simp only [pc4, upd_apply, BitVec.reduceEq, if_false, if_true, eaddr, mkS_mem] at C1 C2 ⊢
    replace M1 := fun b => B1.2.2 b
    replace M2 := fun b => B2.2.2 b
    -- b.ne
    refine ga H 0xe984 run1 run2 C1 C2
      (ex_bcond .NE 0xffffffffffffffdc#64) (ex_bcond .NE 0xffffffffffffffdc#64) rfl
      fun C1 C2 => ?_
    have hc : decide (BitVec.ofNat 32 ((j + 1) % 16) ≠ 0#32 ∧
          BitVec.ofNat 64 (g.n - (i + 1)) ≠ 0#64) = true ↔
        ((j + 1) % 16 ≠ 0 ∧ g.n - (i + 1) ≠ 0) := by
      have a : BitVec.ofNat 32 ((j + 1) % 16) = 0#32 ↔ (j + 1) % 16 = 0 := by
        constructor
        · intro e
          have := congrArg BitVec.toNat e
          simp only [BitVec.toNat_ofNat] at this
          omega
        · intro e; rw [e]
      rw [decide_eq_true_eq, ne_eq, ne_eq, a, ofNat_ne0 _ (by omega)]
    simp only [head_flags, hc, mkS_mem] at C1 C2 ⊢
    by_cases hcase : (j + 1) % 16 ≠ 0 ∧ g.n - (i + 1) ≠ 0
    rotate_left
    · rw [if_neg hcase, pc4]
      exact after_head H L a4 ha (i + 1) (g.n - (i + 1)) ((j + 1) % 16) (by omega)
        (Nat.mod_lt _ (by omega)) s71 s72 sb1 sb2 run1 run2 _ _ _ _ _ _ v1 v2 C1 C2 _ _ (M1 _)
        (M2 _) (by simpa using lx1) (by simpa using lx2)
        (by repeat' first
              | exact g1
              | refine Regs.upd ?_ _ _ (by decide))
        (by repeat' first
              | exact g2
              | refine Regs.upd ?_ _ _ (by decide))
        (by simp [upd, e231]) (by simp [upd, e232]) (by simp [upd, e201])
        (by simp [upd, e202]) (by simp [upd]) (by simp [upd]) (by simp [upd]) (by simp [upd])
        (by simp [upd]) (by simp [upd])
    rw [if_pos hcase, br_to _ 0xffffffffffffffdc#64 0xe984 0xe960 (by decide)]
  · exfalso; omega
  ·
    exact ih (i + 1) ((j + 1) % 16) (by omega) (Nat.mod_lt _ (by omega)) s71 s72 sb1 sb2 run1
      run2 _ _ _ _ _ _ v1 v2 C1 C2 _ _ (M1 _) (M2 _) (by simpa using lx1) (by simpa using lx2)
      (by repeat' first
            | exact g1
            | refine Regs.upd ?_ _ _ (by decide))
      (by repeat' first
            | exact g2
            | refine Regs.upd ?_ _ _ (by decide))
      (by simp [upd, e231]) (by simp [upd, e232]) (by simp [upd, e201])
      (by simp [upd, e202]) (by simp [upd]) (by simp [upd]) (by simp [upd]) (by simp [upd])
      (by simp [upd]) (by simp [upd])

/-! ## Entry -/

/-- Offset `0xe8c0`: the length is in range. -/
theorem entry2 (H : Hyp g q1 q2) (sb1 sb2 : State) (run1 : sb1.status = .Running)
    (run2 : sb2.status = .Running) (r1 r2 : BitVec 5 → BitVec 64) (ps1 ps2 : PState)
    (m1 m2 : Memory) (v1 v2 : BitVec 5 → BitVec 128) (C1 : (P g.pl g.ex).CodeLoaded m1)
    (C2 : (P g.pl g.ex).CodeLoaded m2) (L : BitVec 64) (s7 : BitVec 64 × BitVec 64)
    (M1 : Mem g q1 m1 L q1.v.X q1.v.ares s7.1) (M2 : Mem g q2 m2 L q2.v.X q2.v.ares s7.2)
    (eL : L = q1.v.L) (ear : q2.v.ares = q1.v.ares) (g1 : Regs g q1 r1) (g2 : Regs g q2 r2)
    (e231 : r1 23#5 = q1.r0 23#5) (e232 : r2 23#5 = q2.r0 23#5)
    (e201 : r1 20#5 = 0#64) (e202 : r2 20#5 = 0#64) (L' : BitVec 64)
    (e01 : r1 0#5 = L') (e02 : r2 0#5 = L')
    (e191 : r1 19#5 = BitVec.ofNat 64 g.n) (e192 : r2 19#5 = BitVec.ofNat 64 g.n)
    (e211 : r1 21#5 = g.p) (e212 : r2 21#5 = g.p)
    (e21 : r1 2#5 = BitVec.ofNat 64 g.n) (e22 : r2 2#5 = BitVec.ofNat 64 g.n) :
    ObsEquiv (P g.pl g.ex) arity g.stop1 g.stop2
      (mkS sb1 (g.pl.base + BitVec.ofNat 64 0xe8c0) r1 g.T ps1 m1 v1)
      (mkS sb2 (g.pl.base + BitVec.ofNat 64 0xe8c0) r2 g.T ps2 m2 v2) := by
  have nl := H.nlt
  have hj : uAt 4 q1.v.ares 0 < 16 := H.h1.ok.ares
  generalize hjj : uAt 4 q1.v.ares 0 = j at hj
  have A1 := rd_ares M1 H.h1.ok.wf.ares
  have A2 := rd_ares M2 H.h2.ok.wf.ares
  have ew : ∀ m : Memory, (m.read32 (g.c + 380#64)).toNat = j →
      (m.read32 (g.c + 380#64)).zeroExtend 64 = BitVec.ofNat 64 j := by
    intro m h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, h]
  have w1 := ew m1 (A1.2.2.1.trans hjj)
  have w2 := ew m2 (A2.2.2.1.trans (by rw [ear, hjj]))
  -- ldr w3, [x22, #0x17c]
  refine ga H 0xe8c0 run1 run2 C1 C2
    (ex_ldrw 3#5 22#5 (by decide) (by decide) 0x17c#64 (by rw [g1.r22]; exact A1.1))
    (ex_ldrw 3#5 22#5 (by decide) (by decide) 0x17c#64 (by rw [g2.r22]; exact A2.1))
    (by simp [leakedValues, evalAddrMode, g1.r22, g2.r22]) fun C1 C2 => ?_
  simp only [pc4, g1.r22, g2.r22, show (0x17c#64 : BitVec 64) = 380#64 from rfl, w1, w2,
    mkS_mem] at C1 C2 ⊢
  -- str x0, [x22, #0x30]
  refine ga H 0xe8c4 run1 run2 C1 C2
    (ex_str64_gpr 0#5 22#5 (by decide) (by decide) 0x30#64 (by
      simp only [upd_apply, BitVec.reduceEq, if_false, g1.r22]; exact (rd_len M1).2.2.1))
    (ex_str64_gpr 0#5 22#5 (by decide) (by decide) 0x30#64 (by
      simp only [upd_apply, BitVec.reduceEq, if_false, g2.r22]; exact (rd_len M2).2.2.1))
    (by simp [leakedValues, evalAddrMode, upd, g1.r22, g2.r22]) fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, g1.r22, g2.r22, e01, e02,
    show (0x30#64 : BitVec 64) = 48#64 from rfl, mkS_mem] at C1 C2 ⊢
  have N1 := wr_len M1 L'
  have N2 := wr_len M2 L'
  rw [ear] at N2
  generalize m1.write64 (g.c + 48#64) L' = n1 at N1 C1 ⊢
  generalize m2.write64 (g.c + 48#64) L' = n2 at N2 C2 ⊢
  -- cbnz w3
  refine ga H 0xe8c8 run1 run2 C1 C2 (ex_cbzW true 3#5 (by decide) 0x94#64)
    (ex_cbzW true 3#5 (by decide) 0x94#64) rfl fun C1 C2 => ?_
  have hz : ((decide ((BitVec.ofNat 64 j).truncate 32 = 0#32) != true) = true) ↔ j ≠ 0 := by
    have et : (BitVec.ofNat 64 j).truncate 32 = BitVec.ofNat 32 j := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    have : (BitVec.ofNat 32 j = 0#32) ↔ j = 0 := by
      constructor
      · intro e
        have := congrArg BitVec.toNat e
        simp only [BitVec.toNat_ofNat] at this
        omega
      · intro e; subst e; rfl
    rw [et]
    by_cases h : j = 0
    · simp [this.mpr h, h]
    · simp [mt this.mp h, h]
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, hz, mkS_mem] at C1 C2 ⊢
  have a4l := H.h1.ok.wf.ares
  have x1l := H.h1.ok.wf.X
  have x2l := H.h2.ok.wf.X
  by_cases h0 : j ≠ 0
  · rw [if_pos h0, br_to _ 0x94#64 0xe8c8 0xe95c (by decide)]
    refine ga H 0xe95c run1 run2 C1 C2 (ex_cbz 2#5 (by decide) 0xffffffffffffffcc#64)
      (ex_cbz 2#5 (by decide) 0xffffffffffffffcc#64) rfl fun C1 C2 => ?_
    simp only [upd_apply, BitVec.reduceEq, if_false, e21, e22, ofNat_ne0 g.n nl,
      mkS_mem] at C1 C2 ⊢
    by_cases hn : g.n = 0
    · rw [if_pos hn, br_to _ 0xffffffffffffffcc#64 0xe95c 0xe928 (by decide)]
      exact at28 H sb1 sb2 run1 run2 _ _ ps1 ps2 n1 n2 v1 v2 C1 C2 L' _ _ _ _ _ N1 N2 x1l x2l
        a4l j hj (by simp [upd]) (by simp [upd]) (g1.upd _ _ (Or.inl (by decide)))
        (g2.upd _ _ (Or.inl (by decide))) (by simp [upd, e231]) (by simp [upd, e232])
    rw [if_neg hn, pc4]
    exact head_loop H L' _ a4l (g.n - 1) 0 j (by omega) hj _ _ sb1 sb2 run1 run2 _ _ _ _ _ _
      v1 v2 C1 C2 _ _ N1 N2 x1l x2l (g1.upd _ _ (Or.inl (by decide)))
      (g2.upd _ _ (Or.inl (by decide))) (by simp [upd, e231]) (by simp [upd, e232])
      (by simp [upd, e201]) (by simp [upd, e202]) (by simp [upd, e191])
      (by simp [upd, e192]) (by simp [upd, e211]) (by simp [upd, e212]) (by simp [upd])
      (by simp [upd])
  rw [if_neg h0, pc4]
  -- str x23, [sp, #0x30]
  refine ga H 0xe8cc run1 run2 C1 C2
    (ex_str64_sp 23#5 (by decide) 0x30#64 H.Tal (rd_slots N1).2.2.2.2.2.2.2.2)
    (ex_str64_sp 23#5 (by decide) 0x30#64 H.Tal (rd_slots N2).2.2.2.2.2.2.2.2)
    rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, e231, e232,
    show (0x30#64 : BitVec 64) = 48#64 from rfl, mkS_mem] at C1 C2 ⊢
  have O1 := wr_s7 N1 (q1.r0 23#5)
  have O2 := wr_s7 N2 (q2.r0 23#5)
  generalize n1.write64 (g.T + 48#64) (q1.r0 23#5) = o1 at O1 C1 ⊢
  generalize n2.write64 (g.T + 48#64) (q2.r0 23#5) = o2 at O2 C2 ⊢
  exact bulk H L' _ a4l 0 g.n (by omega) sb1 sb2 run1 run2 _ _ _ _ _ _ v1 v2 C1 C2 _ _ O1 O2
    x1l x2l (g1.upd _ _ (Or.inl (by decide))) (g2.upd _ _ (Or.inl (by decide)))
    (by simp [upd, e201]) (by simp [upd, e202]) (by simp [upd, e191]) (by simp [upd, e192])
    (by simp [upd, e211]) (by simp [upd, e212])

/-- Offset `0xe8a0`: the frame is built. -/
theorem entry1 (H : Hyp g q1 q2) (sb1 sb2 : State) (run1 : sb1.status = .Running)
    (run2 : sb2.status = .Running) (r1 r2 : BitVec 5 → BitVec 64) (ps1 ps2 : PState)
    (m1 m2 : Memory) (v1 v2 : BitVec 5 → BitVec 128) (C1 : (P g.pl g.ex).CodeLoaded m1)
    (C2 : (P g.pl g.ex).CodeLoaded m2) (s71 s72 : BitVec 64)
    (M1 : Mem g q1 m1 q1.v.L q1.v.X q1.v.ares s71) (M2 : Mem g q2 m2 q2.v.L q2.v.X q2.v.ares s72)
    (eL : q2.v.L = q1.v.L) (ear : q2.v.ares = q1.v.ares) (g1 : Regs g q1 r1) (g2 : Regs g q2 r2)
    (e231 : r1 23#5 = q1.r0 23#5) (e232 : r2 23#5 = q2.r0 23#5)
    (e01 : r1 0#5 = g.c) (e02 : r2 0#5 = g.c) (e11 : r1 1#5 = g.p) (e12 : r2 1#5 = g.p)
    (e21 : r1 2#5 = BitVec.ofNat 64 g.n) (e22 : r2 2#5 = BitVec.ofNat 64 g.n) :
    ObsEquiv (P g.pl g.ex) arity g.stop1 g.stop2
      (mkS sb1 (g.pl.base + BitVec.ofNat 64 0xe8a0) r1 g.T ps1 m1 v1)
      (mkS sb2 (g.pl.base + BitVec.ofNat 64 0xe8a0) r2 g.T ps2 m2 v2) := by
  have R1 := rd_len M1
  have R2 := rd_len M2
  have e8 : g.c + 48#64 + 8#64 = g.c + 56#64 := by rw [BitVec.add_assoc]; rfl
  have c48 : (0x30#64 : BitVec 64) = 48#64 := rfl
  -- ldp x0, x20, [x0, #0x30]
  refine ga H 0xe8a0 run1 run2 C1 C2
    (ex_ldp64_gpr 0#5 20#5 0#5 (by decide) (by decide) (by decide) 0x30#64
      (by rw [e01, c48]; exact R1.2.1) (by rw [e01, c48, e8]; exact R1.2.2.2.2))
    (ex_ldp64_gpr 0#5 20#5 0#5 (by decide) (by decide) (by decide) 0x30#64
      (by rw [e02, c48]; exact R2.2.1) (by rw [e02, c48, e8]; exact R2.2.2.2.2))
    (by simp [leakedValues, evalAddrMode, e01, e02]) fun C1 C2 => ?_
  simp only [pc4, e01, e02, c48, e8, R1.1, R1.2.2.2.1, R2.1, R2.2.2.2.1, eL, ← H.M,
    mkS_mem] at C1 C2 ⊢
  -- cbnz x20
  refine ga H 0xe8a4 run1 run2 C1 C2 (ex_cbnz64 20#5 (by decide) 0x108#64)
    (ex_cbnz64 20#5 (by decide) 0x108#64) rfl fun C1 C2 => ?_
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, mkS_mem] at C1 C2 ⊢
  have refuse : ∀ (imm : BitVec 16) (off : Nat) (boff : BitVec 64)
      (ins1 : (w_CRYPTO_gcm128_aad[(off - 0xe888) / 4]?).bind decode =
        some (.moveWide .W32 .MOVN (.gpr 0#5) imm 0))
      (ins2 : (w_CRYPTO_gcm128_aad[(off + 4 - 0xe888) / 4]?).bind decode = some (.b boff))
      (h1 : 0xe888 ≤ off ∧ (off - 0xe888) % 4 = 0 ∧ off % 4 = 0 ∧ off + 4 ≤ 67272)
      (h2 : 0xe888 ≤ off + 4 ∧ (off + 4 - 0xe888) % 4 = 0 ∧ (off + 4) % 4 = 0 ∧
        off + 4 + 4 ≤ 67272)
      (n1 : opensslDebianAesGcmCtText.relocAt? off = none)
      (n2 : opensslDebianAesGcmCtText.relocAt? (off + 4) = none)
      (ht : BitVec.ofNat 64 (off + 4) + boff = BitVec.ofNat 64 0xe930)
      (s1 s2 : BitVec 5 → BitVec 64) (p1 p2 : PState),
      (∀ j : BitVec 5, 23 ≤ j.toNat → j.toNat < 29 → s1 j = q1.r0 j) →
      (∀ j : BitVec 5, 23 ≤ j.toNat → j.toNat < 29 → s2 j = q2.r0 j) →
      (P g.pl g.ex).CodeLoaded m1 → (P g.pl g.ex).CodeLoaded m2 →
      ObsEquiv (P g.pl g.ex) arity g.stop1 g.stop2
        (mkS sb1 (g.pl.base + BitVec.ofNat 64 off) s1 g.T p1 m1 v1)
        (mkS sb2 (g.pl.base + BitVec.ofNat 64 off) s2 g.T p2 m2 v2) := by
    intro imm off boff ins1 ins2 h1 h2 n1 n2 ht s1 s2 p1 p2 k1 k2 C1 C2
    refine ga H off run1 run2 C1 C2 (ex_movn32 0#5 (by decide) imm)
      (ex_movn32 0#5 (by decide) imm) rfl (fun C1 C2 => ?_) ins1 h1 n1
    simp only [pc4, mkS_mem] at C1 C2 ⊢
    refine ga H (off + 4) run1 run2 C1 C2 (ex_b boff) (ex_b boff) rfl (fun C1 C2 => ?_)
      ins2 h2 n2
    rw [br_to _ boff (off + 4) 0xe930 ht]
    have ne : ∀ j : BitVec 5, 23 ≤ j.toNat → j ≠ 0#5 := fun j a e => by subst e; simp at a
    exact exit H sb1 sb2 run1 run2 _ _ _ _ m1 m2 v1 v2 C1 C2 q1.v.L q1.v.X q2.v.X q1.v.ares
      s71 s72 M1 (by rw [eL, ear] at M2; exact M2) H.h1.ok.wf.X H.h2.ok.wf.X H.h1.ok.wf.ares
      H.h1.ok.ares (by simp [upd])
      (fun j a b => by rw [upd_ne _ _ (ne j a)]; exact k1 j a b)
      (fun j a b => by rw [upd_ne _ _ (ne j a)]; exact k2 j a b)
  have keep : ∀ (q : Q) (r : BitVec 5 → BitVec 64), Regs g q r → r 23#5 = q.r0 23#5 →
      ∀ j : BitVec 5, 23 ≤ j.toNat → j.toNat < 29 → r j = q.r0 j := by
    intro q r hr h23 j a b
    by_cases h : j = 23#5
    · subst h; exact h23
    · have : 24 ≤ j.toNat := by
        have : j.toNat ≠ 23 := fun e => h (BitVec.eq_of_toNat_eq e)
        omega
      exact hr.hi j this b
  by_cases hM : q1.v.M = 0#64
  rotate_left
  · rw [if_neg hM, br_to _ 0x108#64 0xe8a4 0xe9ac (by decide)]
    exact refuse 0x0001#16 0xe9ac 0xffffffffffffff80#64 (by rfl) (by rfl) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide) _ _ _ _
      (keep q1 _ ((g1.upd _ _ (Or.inl (by decide))).upd _ _ (Or.inl (by decide)))
        (by simp [upd, e231]))
      (keep q2 _ ((g2.upd _ _ (Or.inl (by decide))).upd _ _ (Or.inl (by decide)))
        (by simp [upd, e232])) C1 C2
  rw [if_pos hM, pc4]
  -- adds x0, x0, x2
  refine ga H 0xe8a8 run1 run2 C1 C2
    (ex_adds 0#5 0#5 2#5 (by decide) (by decide) (by decide))
    (ex_adds 0#5 0#5 2#5 (by decide) (by decide) (by decide)) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_true, if_false, e21, e22, mkS_mem] at C1 C2 ⊢
  refine ga H 0xe8ac run1 run2 C1 C2 (ex_mov 21#5 1#5 (by decide) (by decide))
    (ex_mov 21#5 1#5 (by decide) (by decide)) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, e11, e12, mkS_mem] at C1 C2 ⊢
  refine ga H 0xe8b0 run1 run2 C1 C2 (ex_mov 19#5 2#5 (by decide) (by decide))
    (ex_mov 19#5 2#5 (by decide) (by decide)) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, e21, e22, mkS_mem] at C1 C2 ⊢
  refine ga H 0xe8b4 run1 run2 C1 C2 (ex_movz64hw 1#5 (by decide) 0x2000#16 48)
    (ex_movz64hw 1#5 (by decide) 0x2000#16 48) rfl fun C1 C2 => ?_
  simp only [pc4, mkS_mem] at C1 C2 ⊢
  refine ga H 0xe8b8 run1 run2 C1 C2
    (ex_ccmpR 0#5 1#5 (by decide) (by decide) 0x2#4 .CC)
    (ex_ccmpR 0#5 1#5 (by decide) (by decide) 0x2#4 .CC) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_true, if_false, mkS_mem] at C1 C2 ⊢
  refine ga H 0xe8bc run1 run2 C1 C2 (ex_bcond .HI 0xe8#64) (ex_bcond .HI 0xe8#64) rfl
    fun C1 C2 => ?_
  simp only [mkS_mem] at C1 C2 ⊢
  generalize (ConditionHolds .HI (if ConditionHolds .CC
    (AddWithCarry64 q1.v.L (BitVec.ofNat 64 g.n) false).2 = true then
      (AddWithCarry64 (q1.v.L + BitVec.ofNat 64 g.n)
        (~~~((0x2000#16).zeroExtend 64 <<< 48)) true).2 else PState.ofBits4 0x2#4)) = b
  cases b with
  | true =>
    rw [if_pos rfl, br_to _ 0xe8#64 0xe8bc 0xe9a4 (by decide)]
    exact refuse 0x0000#16 0xe9a4 0xffffffffffffff88#64 (by rfl) (by rfl) (by decide)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide) _ _ _ _
      (keep q1 _ (by
        repeat' first
          | exact g1
          | refine Regs.upd ?_ _ _ (by decide)) (by simp [upd, e231]))
      (keep q2 _ (by
        repeat' first
          | exact g2
          | refine Regs.upd ?_ _ _ (by decide)) (by simp [upd, e232])) C1 C2
  | false =>
    rw [if_neg Bool.false_ne_true, pc4]
    exact entry2 H sb1 sb2 run1 run2 _ _ _ _ m1 m2 v1 v2 C1 C2 q1.v.L (s71, s72) M1
      (by rw [eL] at M2; exact M2) rfl ear
      (by repeat' first
            | exact g1
            | refine Regs.upd ?_ _ _ (by decide))
      (by repeat' first
            | exact g2
            | refine Regs.upd ?_ _ _ (by decide))
      (by simp [upd, e231]) (by simp [upd, e232]) (by simp [upd, hM]) (by simp [upd, hM])
      (q1.v.L + BitVec.ofNat 64 g.n) (by simp [upd]) (by simp [upd]) (by simp [upd])
      (by simp [upd]) (by simp [upd]) (by simp [upd]) (by simp [upd, e21]) (by simp [upd, e22])

theorem slot_sub (x a b : BitVec 64) (h : a + b = 64#64) : x - 64#64 + a = x - b := by bv_omega

theorem sub_neg (x : BitVec 64) : x - 64#64 = x + 0xffffffffffffffc0#64 := by bv_omega

theorem sub_add_off (x a b c : BitVec 64) (h : c + b = a) : x - a + b = x - c := by
  subst h; bv_omega

/-- One run at the entry: the frame can be written, and afterwards the memory is `Mem`. -/
theorem aad_side {pl : Placement} {c : State} {kp : BitVec 64} {cb ks a : List (BitVec 8)}
    {roK ro : Bool} {F : SepProp}
    (hm : c.mem ⊨ gcmBytesPre 64 pl ((kp, cb, roK, ks), ro, a) c ∗ lib.dataInit pl ∗ F) :
    (c.readReg64 .x2).toNat = a.length ∧ KsOk ks ∧
    ∃ (v : CV) (s7 s8 : BitVec 64), v.Ok pl kp ∧ cb = v.list ∧
      c.mem.canWrite (c.sp - 64#64) 8 = true ∧ c.mem.canWrite (c.sp - 56#64) 8 = true ∧
      c.mem.canWrite (c.sp - 48#64) 8 = true ∧ c.mem.canWrite (c.sp - 40#64) 8 = true ∧
      c.mem.canWrite (c.sp - 32#64) 8 = true ∧ c.mem.canWrite (c.sp - 24#64) 8 = true ∧
      ∀ a29 a30 a19 a20 a21 a22 : BitVec 64,
      ((((((c.mem.write64 (c.sp - 64#64) a29).write64 (c.sp - 56#64) a30).write64
        (c.sp - 48#64) a19).write64 (c.sp - 40#64) a20).write64 (c.sp - 32#64) a21).write64
        (c.sp - 24#64) a22 ⊨ v.mem (c.readReg64 .x0) ∗
          (((c.sp - 64#64) ↦₆₄ a29) ∗ ((c.sp - 56#64) ↦₆₄ a30) ∗ ((c.sp - 48#64) ↦₆₄ a19) ∗
          ((c.sp - 40#64) ↦₆₄ a20) ∗ ((c.sp - 32#64) ↦₆₄ a21) ∗ ((c.sp - 24#64) ↦₆₄ a22) ∗
          ((c.sp - 16#64) ↦₆₄ s7) ∗ ((c.sp - 8#64) ↦₆₄ s8)) ∗ lib.dataInit pl ∗
          bytesIn ro (c.readReg64 .x1) a ∗ bytesIn roK kp ks ∗ F) := by
  unfold gcmBytesPre gcmCtx at hm
  simp only [sepConj_assoc] at hm
  rw [sat_pure_sep] at hm
  obtain ⟨hlen, hm⟩ := hm
  rw [sat_pure_sep] at hm
  obtain ⟨⟨hC, hK⟩, hm⟩ := hm
  obtain ⟨v, hv, rfl⟩ := CV.of_ctx hC
  rw [CV.mem_eq hv.wf, region_frame c 64 rfl (by omega) (by omega), frame64] at hm
  have hm2 : c.mem ⊨ (∃∗ v0 : BitVec 64, ∃∗ v1 : BitVec 64, ∃∗ v2 : BitVec 64, ∃∗ v3 : BitVec 64,
      ∃∗ v4 : BitVec 64, ∃∗ v5 : BitVec 64, ∃∗ v6 : BitVec 64, ∃∗ v7 : BitVec 64,
      ((c.sp - 64#64) ↦₆₄ v0) ∗ ((c.sp - 56#64) ↦₆₄ v1) ∗ ((c.sp - 48#64) ↦₆₄ v2) ∗
      ((c.sp - 40#64) ↦₆₄ v3) ∗ ((c.sp - 32#64) ↦₆₄ v4) ∗ ((c.sp - 24#64) ↦₆₄ v5) ∗
      ((c.sp - 16#64) ↦₆₄ v6) ∗ ((c.sp - 8#64) ↦₆₄ v7)) ∗
      (v.mem (c.readReg64 .x0) ∗ lib.dataInit pl ∗ bytesIn ro (c.readReg64 .x1) a ∗
        bytesIn roK kp ks ∗ F) := Satisfies.of_eq hm (by ac_rfl)
  simp only [sepExists_sepConj, sat_sepExists] at hm2
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, hm2⟩ := hm2
  simp only [sepConj_assoc] at hm2
  refine ⟨hlen, hK, v, o6, o7, hv, rfl, ?_⟩
  generalize c.mem = m at hm2 ⊢
  generalize hQ : (v.mem (c.readReg64 .x0) ∗ lib.dataInit pl ∗ bytesIn ro (c.readReg64 .x1) a ∗
    bytesIn roK kp ks ∗ F) = Q
  have hm3 : m ⊨ ((c.sp - 64#64) ↦₆₄ o0) ∗ ((c.sp - 56#64) ↦₆₄ o1) ∗ ((c.sp - 48#64) ↦₆₄ o2) ∗
      ((c.sp - 40#64) ↦₆₄ o3) ∗ ((c.sp - 32#64) ↦₆₄ o4) ∗ ((c.sp - 24#64) ↦₆₄ o5) ∗
      ((c.sp - 16#64) ↦₆₄ o6) ∗ ((c.sp - 8#64) ↦₆₄ o7) ∗ Q := by
    rw [← hQ]; exact hm2
  have cw : ∀ (x w : BitVec 64) (R : SepProp), (m ⊨ (x ↦₆₄ w) ∗ R) → m.canWrite x 8 = true :=
    fun x w R h => (sat64_read h).2.2
  refine ⟨cw _ _ _ hm3, cw (c.sp - 56#64) o1 (((c.sp - 64#64) ↦₆₄ o0) ∗
      ((c.sp - 48#64) ↦₆₄ o2) ∗ ((c.sp - 40#64) ↦₆₄ o3) ∗ ((c.sp - 32#64) ↦₆₄ o4) ∗
      ((c.sp - 24#64) ↦₆₄ o5) ∗ ((c.sp - 16#64) ↦₆₄ o6) ∗ ((c.sp - 8#64) ↦₆₄ o7) ∗ Q)
      (Satisfies.of_eq hm3 (by ac_rfl)),
    cw (c.sp - 48#64) o2 (((c.sp - 64#64) ↦₆₄ o0) ∗
      ((c.sp - 56#64) ↦₆₄ o1) ∗ ((c.sp - 40#64) ↦₆₄ o3) ∗ ((c.sp - 32#64) ↦₆₄ o4) ∗
      ((c.sp - 24#64) ↦₆₄ o5) ∗ ((c.sp - 16#64) ↦₆₄ o6) ∗ ((c.sp - 8#64) ↦₆₄ o7) ∗ Q)
      (Satisfies.of_eq hm3 (by ac_rfl)),
    cw (c.sp - 40#64) o3 (((c.sp - 64#64) ↦₆₄ o0) ∗
      ((c.sp - 56#64) ↦₆₄ o1) ∗ ((c.sp - 48#64) ↦₆₄ o2) ∗ ((c.sp - 32#64) ↦₆₄ o4) ∗
      ((c.sp - 24#64) ↦₆₄ o5) ∗ ((c.sp - 16#64) ↦₆₄ o6) ∗ ((c.sp - 8#64) ↦₆₄ o7) ∗ Q)
      (Satisfies.of_eq hm3 (by ac_rfl)),
    cw (c.sp - 32#64) o4 (((c.sp - 64#64) ↦₆₄ o0) ∗
      ((c.sp - 56#64) ↦₆₄ o1) ∗ ((c.sp - 48#64) ↦₆₄ o2) ∗ ((c.sp - 40#64) ↦₆₄ o3) ∗
      ((c.sp - 24#64) ↦₆₄ o5) ∗ ((c.sp - 16#64) ↦₆₄ o6) ∗ ((c.sp - 8#64) ↦₆₄ o7) ∗ Q)
      (Satisfies.of_eq hm3 (by ac_rfl)),
    cw (c.sp - 24#64) o5 (((c.sp - 64#64) ↦₆₄ o0) ∗
      ((c.sp - 56#64) ↦₆₄ o1) ∗ ((c.sp - 48#64) ↦₆₄ o2) ∗ ((c.sp - 40#64) ↦₆₄ o3) ∗
      ((c.sp - 32#64) ↦₆₄ o4) ∗ ((c.sp - 16#64) ↦₆₄ o6) ∗ ((c.sp - 8#64) ↦₆₄ o7) ∗ Q)
      (Satisfies.of_eq hm3 (by ac_rfl)), fun a29 a30 a19 a20 a21 a22 => ?_⟩
  have n0 := sat64_write hm3 a29
  have n1 := sat64_write (a := c.sp - 56#64) (v := o1) (F := ((c.sp - 64#64) ↦₆₄ a29) ∗
    ((c.sp - 48#64) ↦₆₄ o2) ∗ ((c.sp - 40#64) ↦₆₄ o3) ∗ ((c.sp - 32#64) ↦₆₄ o4) ∗
    ((c.sp - 24#64) ↦₆₄ o5) ∗ ((c.sp - 16#64) ↦₆₄ o6) ∗ ((c.sp - 8#64) ↦₆₄ o7) ∗ Q)
    (Satisfies.of_eq n0 (by ac_rfl)) a30
  have n2 := sat64_write (a := c.sp - 48#64) (v := o2) (F := ((c.sp - 64#64) ↦₆₄ a29) ∗
    ((c.sp - 56#64) ↦₆₄ a30) ∗ ((c.sp - 40#64) ↦₆₄ o3) ∗ ((c.sp - 32#64) ↦₆₄ o4) ∗
    ((c.sp - 24#64) ↦₆₄ o5) ∗ ((c.sp - 16#64) ↦₆₄ o6) ∗ ((c.sp - 8#64) ↦₆₄ o7) ∗ Q)
    (Satisfies.of_eq n1 (by ac_rfl)) a19
  have n3 := sat64_write (a := c.sp - 40#64) (v := o3) (F := ((c.sp - 64#64) ↦₆₄ a29) ∗
    ((c.sp - 56#64) ↦₆₄ a30) ∗ ((c.sp - 48#64) ↦₆₄ a19) ∗ ((c.sp - 32#64) ↦₆₄ o4) ∗
    ((c.sp - 24#64) ↦₆₄ o5) ∗ ((c.sp - 16#64) ↦₆₄ o6) ∗ ((c.sp - 8#64) ↦₆₄ o7) ∗ Q)
    (Satisfies.of_eq n2 (by ac_rfl)) a20
  have n4 := sat64_write (a := c.sp - 32#64) (v := o4) (F := ((c.sp - 64#64) ↦₆₄ a29) ∗
    ((c.sp - 56#64) ↦₆₄ a30) ∗ ((c.sp - 48#64) ↦₆₄ a19) ∗ ((c.sp - 40#64) ↦₆₄ a20) ∗
    ((c.sp - 24#64) ↦₆₄ o5) ∗ ((c.sp - 16#64) ↦₆₄ o6) ∗ ((c.sp - 8#64) ↦₆₄ o7) ∗ Q)
    (Satisfies.of_eq n3 (by ac_rfl)) a21
  have n5 := sat64_write (a := c.sp - 24#64) (v := o5) (F := ((c.sp - 64#64) ↦₆₄ a29) ∗
    ((c.sp - 56#64) ↦₆₄ a30) ∗ ((c.sp - 48#64) ↦₆₄ a19) ∗ ((c.sp - 40#64) ↦₆₄ a20) ∗
    ((c.sp - 32#64) ↦₆₄ a21) ∗ ((c.sp - 16#64) ↦₆₄ o6) ∗ ((c.sp - 8#64) ↦₆₄ o7) ∗ Q)
    (Satisfies.of_eq n4 (by ac_rfl)) a22
  exact Satisfies.of_eq n5 (by rw [← hQ]; ac_rfl)

theorem aad_call {pl : Placement} {ex : String → Option (State → State)} (hEnv : EnvOk pl ex) :
    CallCT pl ex (pl.base + BitVec.ofNat 64 0xe888) 3 (gcmBytesPre 64) gcmBytesPub
      (gcmAadPost pl) := by
  intro stop1 stop2 hc c1 c2 x1 x2 F1 F2 hent hargs hpub hm1 hm2 hk
  obtain ⟨⟨kp, cb1, roK, ks1⟩, ro, a1⟩ := x1
  obtain ⟨⟨kp2, cb2, roK2, ks2⟩, ro2, a2⟩ := x2
  obtain ⟨⟨hkp, hcpub, hroK, _⟩, hro⟩ := hpub
  subst hkp hroK hro
  have hP := placeable hEnv
  obtain ⟨hpc1, hpc2, hrun1, hrun2, hCL1, hCL2, hsp, hal, hlr⟩ := hent
  have S1 := aad_side hm1
  have S2 := aad_side hm2
  obtain ⟨hl1, hK1, V1, s71, s81, hv1, rfl, w10, w11, w12, w13, w14, w15, W1⟩ := S1
  obtain ⟨hl2, hK2, V2, s72, s82, hv2, rfl, w20, w21, w22, w23, w24, w25, W2⟩ := S2
  have a0 : c2.regs.regs 0#5 = c1.regs.regs 0#5 := (hargs 0#5 (by decide)).symm
  have a11 : c2.regs.regs 1#5 = c1.regs.regs 1#5 := (hargs 1#5 (by decide)).symm
  have a22 : c2.regs.regs 2#5 = c1.regs.regs 2#5 := (hargs 2#5 (by decide)).symm
  have e10 : c1.readReg64 .x0 = c1.regs.regs 0#5 := rfl
  have e20 : c2.readReg64 .x0 = c1.regs.regs 0#5 := a0
  have e11 : c1.readReg64 .x1 = c1.regs.regs 1#5 := rfl
  have e21 : c2.readReg64 .x1 = c1.regs.regs 1#5 := a11
  have e12 : c1.readReg64 .x2 = c1.regs.regs 2#5 := rfl
  have e22 : c2.readReg64 .x2 = c1.regs.regs 2#5 := a22
  have hn : a2.length = a1.length := by rw [← hl2, ← hl1, e12, e22]
  have hx2 : c1.regs.regs 2#5 = BitVec.ofNat 64 a1.length := by
    rw [← hl1, e12, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨pL, pM, _, _, pmres, pares, _, _⟩ := CV.pub_inj hv1.wf hv2.wf hcpub
  let g : G := ⟨pl, ex, stop1, stop2, c1.regs.regs 0#5, c1.regs.regs 1#5, c1.sp, a1.length, kp,
    roK, ro⟩
  let q1 : Q := ⟨c1, V1, a1, ks1, F1, s81⟩
  let q2 : Q := ⟨c2, V2, a2, ks2, F2, s82⟩
  have H : Hyp g q1 q2 := by
    refine ⟨hEnv, hc, ⟨hv1, rfl, hK1, rfl, rfl, rfl, hx2⟩,
      ⟨hv2, hn, hK2, hsp.symm, a0, a11, a22.trans hx2⟩,
      (show a1.length < 2 ^ 64 by rw [← hl1]; exact (c1.readReg64 .x2).isLt), hal, pM, pmres, ?_⟩
    intro f1 f2 cb1 cb2 R1 R2 h0 k1 k2 kp' P1 P2
    refine hk f1 f2 R1 R2 ⟨h0, cb1, cb2, k1, k2, kp', ?_, ?_⟩
    · show Returns pl (gcmCtx pl (c1.readReg64 .x0) (kp, cb1, roK, ks1) ∗
        bytesIn ro (c1.readReg64 .x1) a1 ∗ stackFrame c1 64) F1 f1
      exact P1
    · show Returns pl (gcmCtx pl (c2.readReg64 .x0) (kp, cb2, roK, ks2) ∗
        bytesIn ro (c2.readReg64 .x1) a2 ∗ stackFrame c2 64) F2 f2
      rw [e20, e21]; exact P2
  rw [← mkS_self c1, ← mkS_self c2, hpc1, hpc2, ← hsp]
  have eneg : c1.sp + 0xffffffffffffffc0#64 = g.T := (sub_neg c1.sp).symm
  have t8 : g.T + 8#64 = c1.sp - 56#64 := slot_sub _ 8#64 56#64 (by decide)
  have t16 : g.T + 16#64 = c1.sp - 48#64 := slot_sub _ 16#64 48#64 (by decide)
  have t24 : g.T + 24#64 = c1.sp - 40#64 := slot_sub _ 24#64 40#64 (by decide)
  have t32 : g.T + 32#64 = c1.sp - 32#64 := slot_sub _ 32#64 32#64 (by decide)
  have t40 : g.T + 40#64 = c1.sp - 24#64 := slot_sub _ 40#64 24#64 (by decide)
  have t48 : g.T + 48#64 = c1.sp - 16#64 := slot_sub _ 48#64 16#64 (by decide)
  have t56 : g.T + 56#64 = c1.sp - 8#64 := slot_sub _ 56#64 8#64 (by decide)
  have M1 := W1 (c1.regs.regs 29#5) (c1.regs.regs 30#5) (c1.regs.regs 19#5)
    (c1.regs.regs 20#5) (c1.regs.regs 21#5) (c1.regs.regs 22#5)
  have M2 := W2 (c2.regs.regs 29#5) (c2.regs.regs 30#5) (c2.regs.regs 19#5)
    (c2.regs.regs 20#5) (c2.regs.regs 21#5) (c2.regs.regs 22#5)
  rw [← hsp] at M2 w20 w21 w22 w23 w24 w25
  rw [e20, e21] at M2
  rw [e10, e11] at M1
  have N1 : Mem g q1 ((((((c1.mem.write64 (c1.sp - 64#64) (c1.regs.regs 29#5)).write64 (c1.sp - 56#64) (c1.regs.regs 30#5)).write64 (c1.sp - 48#64) (c1.regs.regs 19#5)).write64 (c1.sp - 40#64) (c1.regs.regs 20#5)).write64 (c1.sp - 32#64) (c1.regs.regs 21#5)).write64 (c1.sp - 24#64) (c1.regs.regs 22#5)) V1.L V1.X
      V1.ares s71 := by
    unfold Mem Slots
    rw [t8, t16, t24, t32, t40, t48, t56]
    exact M1
  have N2 : Mem g q2 ((((((c2.mem.write64 (c1.sp - 64#64) (c2.regs.regs 29#5)).write64 (c1.sp - 56#64) (c2.regs.regs 30#5)).write64 (c1.sp - 48#64) (c2.regs.regs 19#5)).write64 (c1.sp - 40#64) (c2.regs.regs 20#5)).write64 (c1.sp - 32#64) (c2.regs.regs 21#5)).write64 (c1.sp - 24#64) (c2.regs.regs 22#5)) V2.L V2.X
      V2.ares s72 := by
    unfold Mem Slots
    rw [t8, t16, t24, t32, t40, t48, t56]
    exact M2
  clear M1 M2 W1 W2
  generalize hr1 : c1.regs.regs = r1 at *
  generalize hr2 : c2.regs.regs = r2 at *
  generalize hmm1 : c1.mem = m1 at *
  generalize hmm2 : c2.mem = m2 at *
  generalize c1.pstate = ps1
  generalize c2.pstate = ps2
  generalize c1.vregs.regs = v1
  generalize c2.vregs.regs = v2
  have cw : ∀ (m : Memory) (a b x : BitVec 64), m.canWrite x 8 = true →
      (m.write64 a b).canWrite x 8 = true := fun m a b x h => (mono_write64 m a b x 8).2 h
  -- paciasp
  refine ga H 0xe888 hrun1 hrun2 hCL1 hCL2 (ex_hint _) (ex_hint _) rfl fun C1 C2 => ?_
  rw [pc4]
  -- stp x29, x30, [sp, #-0x40]!
  have e8 : g.T + 8#64 = c1.sp - 56#64 := t8
  refine ga H 0xe88c hrun1 hrun2 C1 C2
    (ex_stp64_pre_sp 29#5 30#5 (by decide) (by decide) 0xffffffffffffffc0#64 hal
      (by rw [eneg]; exact w10) (by rw [eneg, e8]; exact w11))
    (ex_stp64_pre_sp 29#5 30#5 (by decide) (by decide) 0xffffffffffffffc0#64 hal
      (by rw [eneg]; exact w20) (by rw [eneg, e8]; exact w21)) rfl fun C1 C2 => ?_
  simp only [pc4, eneg, e8, mkS_mem] at C1 C2 ⊢
  -- mov x29, sp
  refine ga H 0xe890 hrun1 hrun2 C1 C2 (ex_add_gpr_sp 29#5 (by decide) 0#12)
    (ex_add_gpr_sp 29#5 (by decide) 0#12) rfl fun C1 C2 => ?_
  simp only [pc4, mkS_mem] at C1 C2 ⊢
  have e18 : g.T + 16#64 + 8#64 = g.T + 24#64 := by rw [BitVec.add_assoc]; rfl
  have e28 : g.T + 32#64 + 8#64 = g.T + 40#64 := by rw [BitVec.add_assoc]; rfl
  -- stp x19, x20, [sp, #0x10]
  refine ga H 0xe894 hrun1 hrun2 C1 C2
    (ex_stp64_sp 19#5 20#5 (by decide) (by decide) 0x10#64 H.Tal
      (by rw [t16]; exact cw _ _ _ _ (cw _ _ _ _ w12))
      (by rw [e18, t24]; exact cw _ _ _ _ (cw _ _ _ _ w13)))
    (ex_stp64_sp 19#5 20#5 (by decide) (by decide) 0x10#64 H.Tal
      (by rw [t16]; exact cw _ _ _ _ (cw _ _ _ _ w22))
      (by rw [e18, t24]; exact cw _ _ _ _ (cw _ _ _ _ w23))) rfl fun C1 C2 => ?_
  simp only [pc4, e18, t16, t24, upd_apply, BitVec.reduceEq, if_false, mkS_mem] at C1 C2 ⊢
  -- stp x21, x22, [sp, #0x20]
  refine ga H 0xe898 hrun1 hrun2 C1 C2
    (ex_stp64_sp 21#5 22#5 (by decide) (by decide) 0x20#64 H.Tal
      (by rw [t32]; exact cw _ _ _ _ (cw _ _ _ _ (cw _ _ _ _ (cw _ _ _ _ w14))))
      (by rw [e28, t40]; exact cw _ _ _ _ (cw _ _ _ _ (cw _ _ _ _ (cw _ _ _ _ w15)))))
    (ex_stp64_sp 21#5 22#5 (by decide) (by decide) 0x20#64 H.Tal
      (by rw [t32]; exact cw _ _ _ _ (cw _ _ _ _ (cw _ _ _ _ (cw _ _ _ _ w24))))
      (by rw [e28, t40]; exact cw _ _ _ _ (cw _ _ _ _ (cw _ _ _ _ (cw _ _ _ _ w25)))))
    rfl fun C1 C2 => ?_
  simp only [pc4, e28, t32, t40, upd_apply, BitVec.reduceEq, if_false, mkS_mem] at C1 C2 ⊢
  have eT0 : g.T = c1.sp - 64#64 := rfl
  rw [eT0] at C1 C2 ⊢
  simp only [sub_add_off c1.sp 48#64 8#64 40#64 (by decide),
    sub_add_off c1.sp 32#64 8#64 24#64 (by decide)] at C1 C2 ⊢
  generalize ((((((m1.write64 (c1.sp - 64#64) (r1 29#5)).write64 (c1.sp - 56#64)
    (r1 30#5)).write64 (c1.sp - 48#64) (r1 19#5)).write64 (c1.sp - 40#64) (r1 20#5)).write64
    (c1.sp - 32#64) (r1 21#5)).write64 (c1.sp - 24#64) (r1 22#5)) = n1 at N1 C1 ⊢
  generalize ((((((m2.write64 (c1.sp - 64#64) (r2 29#5)).write64 (c1.sp - 56#64)
    (r2 30#5)).write64 (c1.sp - 48#64) (r2 19#5)).write64 (c1.sp - 40#64) (r2 20#5)).write64
    (c1.sp - 32#64) (r2 21#5)).write64 (c1.sp - 24#64) (r2 22#5)) = n2 at N2 C2 ⊢
  -- mov x22, x0
  refine ga H 0xe89c hrun1 hrun2 C1 C2 (ex_mov 22#5 0#5 (by decide) (by decide))
    (ex_mov 22#5 0#5 (by decide) (by decide)) rfl fun C1 C2 => ?_
  simp only [pc4, upd_apply, BitVec.reduceEq, if_false, a0, mkS_mem] at C1 C2 ⊢
  have R : ∀ (q : Q) (r s : BitVec 5 → BitVec 64), q.c0.regs.regs = r →
      (∀ j : BitVec 5, 23 ≤ j.toNat → j.toNat < 29 → s j = r j) → s 22#5 = g.c →
      Regs g q s ∧ s 23#5 = q.r0 23#5 := by
    intro q r s e h h22
    subst e
    exact ⟨⟨h22, fun j a b => h j (by omega) b⟩, h 23#5 (by decide) (by decide)⟩
  have lk : ∀ j : BitVec 5, 23 ≤ j.toNat → j.toNat < 29 → j ≠ 22#5 ∧ j ≠ 29#5 := by
    intro j a b
    have ne : ∀ i : BitVec 5, i.toNat < 23 ∨ 29 ≤ i.toNat → j ≠ i := fun i hi e => by
      subst e; omega
    exact ⟨ne _ (by decide), ne _ (by decide)⟩
  have R1 := R q1 r1 (upd (upd r1 29#5 (g.T + (0#12).zeroExtend 64)) 22#5 (r1 0#5)) hr1
    (fun j a b => by rw [upd_ne _ _ (lk j a b).1, upd_ne _ _ (lk j a b).2]) (by simp [upd, g, hr1])
  have R2 := R q2 r2 (upd (upd r2 29#5 (g.T + (0#12).zeroExtend 64)) 22#5 (r1 0#5)) hr2
    (fun j a b => by rw [upd_ne _ _ (lk j a b).1, upd_ne _ _ (lk j a b).2]) (by simp [upd, g, hr1])
  rw [← eT0]
  exact entry1 H c1 c2 hrun1 hrun2 _ _ _ _ n1 n2 v1 v2 C1 C2 s71 s72 N1 N2 pL.symm pares.symm
    R1.1 R2.1 R1.2 R2.2 (by simp [upd, g, hr1]) (by simp [upd, g, hr1, a0]) (by simp [upd, g, hr1])
    (by simp [upd, g, hr1, a11]) (by simp [upd, g, hr1, hx2]) (by simp [upd, g, hr1, hr2, a22, hx2])

end AesGcmCtGcm.Aad

open AesGcmDebianCt in
theorem AesGcmCtGcm.Aad.aad_proof :
    ctPublicCallOk "CRYPTO_gcm128_aad" 3 (gcmBytesPre 64) gcmBytesPub gcmAadPost :=
  AesGcmCtFw.publicCallOk_intro 0xe888
    (by unfold lib opensslDebianAesGcmCtLib; decide +kernel) (by decide +kernel)
    fun _ _ hE => AesGcmCtGcm.Aad.aad_call hE
end

open AesGcmDebianCt in
theorem solution :
    ctPublicCallOk "CRYPTO_gcm128_aad" 3 (gcmBytesPre 64) gcmBytesPub
      gcmAadPost :=
  AesGcmCtGcm.Aad.aad_proof
