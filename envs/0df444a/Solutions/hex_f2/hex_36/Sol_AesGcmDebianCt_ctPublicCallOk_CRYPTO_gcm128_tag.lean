-- Prove2me | solution 1 for AesGcmDebianCt.ctPublicCallOk_CRYPTO_gcm128_tag
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T01:32:32.348824+00:00
-- url     : https://prove2.me/submissions/33271842-2937-4ec2-99e8-e7deae88306c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_ff.hex_d5.Def_AesGcmDebianCt_Spec
import Mathlib.Tactic.IntervalCases
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Definitions.hex_69.hex_9a.Def_AesGcmDebianCt_Calls
import Theorems.hex_a4.hex_ec.Thm_AesGcmDebianCt_ctPublicCallOk_CRYPTO_gcm128_finish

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

abbrev T : CodeBlock := opensslDebianAesGcmCtText

theorem lib_text : opensslDebianAesGcmCtLib.text = opensslDebianAesGcmCtText := by
  unfold opensslDebianAesGcmCtLib; rfl

theorem text_code : opensslDebianAesGcmCtText.code = opensslDebianAesGcmCtPlacedCode := by
  unfold opensslDebianAesGcmCtText; rfl

theorem code_length : opensslDebianAesGcmCtPlacedCode.length = 67272 := by decide +kernel

theorem text_length : opensslDebianAesGcmCtLib.text.code.length = 67272 := by
  rw [lib_text, text_code, code_length]

theorem text_externs : opensslDebianAesGcmCtText.externs =
    ["AES_set_encrypt_key", "CRYPTO_clear_free", "CRYPTO_malloc", "memcpy", "memset"] := by unfold opensslDebianAesGcmCtText; rfl

theorem text_align : opensslDebianAesGcmCtText.align = 32 := by unfold opensslDebianAesGcmCtText; rfl

theorem text_weak : opensslDebianAesGcmCtText.weakRefs = [] := by unfold opensslDebianAesGcmCtText; rfl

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
theorem memcpyOk {pl : Placement} {ex : String → Option (State → State)} (h : EnvOk pl ex) :
    MemcpyOk ex := h.2.2.2.1
theorem linkOk {pl : Placement} {ex : String → Option (State → State)} (h : EnvOk pl ex) :
    Link.PlacedLib.LinkOk opensslDebianAesGcmCtLib pl ex := h.2.2.2.2.2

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

theorem externFns_eq : Link.PlacedLib.externFns opensslDebianAesGcmCtLib =
    opensslDebianAesGcmCtText.externs := by
  unfold Link.PlacedLib.externFns
  rw [lib_text, text_externs]
  unfold opensslDebianAesGcmCtLib opensslDebianAesGcmCtData
  decide

/-- Under `LinkOk`, the hook found at an external function's address is its own. -/
theorem hook_extern {pl : Placement} {ex : String → Option (State → State)}
    (hL : Link.PlacedLib.LinkOk opensslDebianAesGcmCtLib pl ex) (e : String)
    (he : e ∈ opensslDebianAesGcmCtText.externs) :
    (P pl ex).externAt? (pl.ρ e) = ex e := by
  have h := findSome_stub hL.1 e (externFns_eq ▸ he) opensslDebianAesGcmCtText.externs
    (fun x hx => externFns_eq ▸ hx)
  have hany : opensslDebianAesGcmCtText.externs.any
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

theorem ex_movz64 (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 16) :
    execInstWithSvc svc (.moveWide .W64 .MOVZ (.gpr d) imm 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, execMoveWide, State.writeReg, hd]

theorem ex_csel (c : CondCode) (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5)
    (hk : k ≠ 31#5) :
    execInstWithSvc svc (.condSelect .W64 .CSEL (.gpr d) (.gpr n) (.gpr k) c)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (if ConditionHolds c ps = true then r n else r k)) sp ps m v := by
  by_cases h : ConditionHolds c ps = true <;>
    simp [execInstWithSvc, State.readReg, State.writeReg, hd, hn, hk, h]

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

theorem reloc_range {pl : Placement} (hP : opensslDebianAesGcmCtLib.Placeable pl) {off : Nat}
    {r : RelocEntry} (h : T.relocAt? off = some r) :
    off % 4 = 0 ∧ off + 4 ≤ 67272 ∧
      T.relocInRange pl r.kind off (pl.base + BitVec.ofNat 64 off) (T.relocTarget pl off r) := by
  have := (textPlaceable hP).relocs_ok r (reloc_mem h)
  rw [reloc_off h, show T.code = opensslDebianAesGcmCtPlacedCode from text_code, code_length] at this
  exact this

/-! ## Branches -/

theorem fetch_branch {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) {off : Nat}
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
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) {off : Nat}
    {r : RelocEntry} (h : T.relocAt? off = some r) (hk : r.kind = .call26)
    (hb : T.b2bNext? r = none) (hw : T.wordAt off = 0x94000000#32) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      some (.bl (T.target pl r - (pl.base + BitVec.ofNat 64 off))) := by
  rw [fetch_branch hP hCL h (Or.inl hk) hb hw (by decide)]; rfl

/-- `b sym` (`jump26`), a tail call. -/
theorem fetch_b {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m) {off : Nat}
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

/-! ## Writing -/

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

/-! ## Stores and loads of single cells -/

theorem cell_read {m : Memory} {a v : BitVec 64} {P F : SepProp} (hs : m ⊨ P)
    (e : P = (a ↦₆₄ v) ∗ F) : m.read64 a = v ∧ m.canRead a 8 = true ∧ m.canWrite a 8 = true := by
  subst e; exact sat64_read hs

/-! ## Words inside readable bytes -/

/-! ## Instructions -/

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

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


theorem add_sub_self' (a t : BitVec 64) : a + (t - a) = t := by
  rw [BitVec.add_comm, BitVec.sub_add_cancel]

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

theorem fetch_none_of_extern {p : Program} {m : Memory} {pc : BitVec 64} {f : State → State}
    (h : p.externAt? pc = some f) : p.fetchMem m pc = none := by
  unfold Program.fetchMem; simp [h]

theorem step_exec_eq {p : Program} {s s' : State} {i : Instr}
    (hf : p.fetchMem s.mem s.pc = some i) (hs : Step p s s') : s' = p.evalInst i s := by
  cases hs with
  | exec _ h_fetch => rw [hf] at h_fetch; cases h_fetch; rfl
  | halt_unmapped _ h_fetch => rw [hf] at h_fetch; cases h_fetch
  | externHook _ h_ext => rw [externAt_none_of_fetch hf] at h_ext; cases h_ext
  | extern_fault _ h_ext => rw [externAt_none_of_fetch hf] at h_ext; cases h_ext

theorem step_hook_eq {p : Program} {s s' : State} {f : State → State}
    (he : p.externAt? s.pc = some f) (hk : s.mem.KeepsFrozen (f s).mem)
    (hy : (f s).symtab = s.symtab) (hs : Step p s s') : s' = f s := by
  cases hs with
  | exec _ h_fetch => rw [fetch_none_of_extern he] at h_fetch; cases h_fetch
  | halt_unmapped _ _ h_ext => rw [he] at h_ext; cases h_ext
  | externHook _ h_ext => rw [he] at h_ext; cases h_ext; rfl
  | extern_fault _ h_ext h_nkeep => rw [he] at h_ext; cases h_ext; exact absurd ⟨hk, hy⟩ h_nkeep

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

theorem stepObs_hook_eq {p : Program} {ar : String → Nat} {s₁ s₂ : State} {f : State → State}
    (hpc : s₁.pc = s₂.pc) (he : p.externAt? s₁.pc = some f)
    (hargs : ∀ n, args (ar n) s₁ = args (ar n) s₂) : stepObs p ar s₁ = stepObs p ar s₂ := by
  have he2 : p.externAt? s₂.pc = some f := hpc ▸ he
  unfold stepObs
  rw [← hpc]
  cases hn : hookName? p s₁.pc with
  | some n => simp only [hargs n]
  | none => simp only [fetch_none_of_extern he, fetch_none_of_extern (m := s₂.mem) he]

/-- `args k` reads `x0 … x(k-1)`; equal argument registers below `K` and arities at most `K`
give equal revealed arguments. -/
theorem args_eq_of {ar : String → Nat} {K : Nat} (hK : ∀ n, ar n ≤ K) {s₁ s₂ : State}
    (h : ∀ i < K, s₁.readReg64 (.gpr (BitVec.ofNat 5 i)) = s₂.readReg64 (.gpr (BitVec.ofNat 5 i))) :
    ∀ n, args (ar n) s₁ = args (ar n) s₂ := by
  intro n
  unfold args
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  exact h i (by have := hK n; omega)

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

/-- Both runs enter the hooked function `f` at the same `pc` with the same revealed arguments;
the hook keeps frozen memory and the symbol table in both. -/
theorem oe_hook (hc : StopCompat stop₁ stop₂) {s₁ s₂ : State} {f : State → State}
    (hpc : s₁.pc = s₂.pc) (hsp : s₁.sp = s₂.sp)
    (hr1 : s₁.status = .Running) (hr2 : s₂.status = .Running)
    (he : p.externAt? s₁.pc = some f)
    (hargs : ∀ n, args (ar n) s₁ = args (ar n) s₂)
    (hk1 : s₁.mem.KeepsFrozen (f s₁).mem) (hy1 : (f s₁).symtab = s₁.symtab)
    (hk2 : s₂.mem.KeepsFrozen (f s₂).mem) (hy2 : (f s₂).symtab = s₂.symtab)
    (h : ObsEquiv p ar stop₁ stop₂ (f s₁) (f s₂)) :
    ObsEquiv p ar stop₁ stop₂ s₁ s₂ := by
  have he2 : p.externAt? s₂.pc = some f := hpc ▸ he
  have hstop := hc s₁ s₂ hpc hsp (hr1.trans hr2.symm)
  have hobs : stepObs p ar s₁ = stepObs p ar s₂ := stepObs_hook_eq hpc he hargs
  refine ⟨obsIncluded_of_step hstop hobs ?_, obsIncluded_of_step hstop.symm hobs.symm ?_⟩
  · intro s₁' hs
    rw [step_hook_eq he hk1 hy1 hs]
    exact ⟨_, Step.externHook hr2 he2 hk2 hy2, h.1⟩
  · intro s₂' hs
    rw [step_hook_eq he2 hk2 hy2 hs]
    exact ⟨_, Step.externHook hr1 he hk1 hy1, h.2⟩

/-- A hook meeting a contract: both runs satisfy its precondition (with their own frames); the
continuation gets both outcomes. -/
theorem oe_hookOk {α : Type} {spec : Spec α} (hc : StopCompat stop₁ stop₂) {s₁ s₂ : State}
    {f : State → State} (hok : HookOk f spec)
    (hpc : s₁.pc = s₂.pc) (hsp : s₁.sp = s₂.sp)
    (hr1 : s₁.status = .Running) (hr2 : s₂.status = .Running)
    (ha1 : s₁.spAligned = true) (ha2 : s₂.spAligned = true)
    (he : p.externAt? s₁.pc = some f)
    (hargs : ∀ n, args (ar n) s₁ = args (ar n) s₂)
    (x₁ x₂ : α) (R₁ R₂ : SepProp)
    (hpre1 : s₁.mem ⊨ spec.pre x₁ s₁ ∗ R₁) (hpre2 : s₂.mem ⊨ spec.pre x₂ s₂ ∗ R₂)
    (h : SubroutineOutcome spec x₁ R₁ s₁ (f s₁) → SubroutineOutcome spec x₂ R₂ s₂ (f s₂) →
      ObsEquiv p ar stop₁ stop₂ (f s₁) (f s₂)) :
    ObsEquiv p ar stop₁ stop₂ s₁ s₂ := by
  obtain ⟨hk1, hy1, ho1⟩ := hok x₁ R₁ s₁ hr1 hpre1 ha1
  obtain ⟨hk2, hy2, ho2⟩ := hok x₂ R₂ s₂ hr2 hpre2 ha2
  exact oe_hook hc hpc hsp hr1 hr2 he hargs hk1 hy1 hk2 hy2 (h ho1 ho2)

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

/-- A published contract, as `CallCT` at the function's offset in the text block. -/
theorem call_of {α : Type} {name : String} {n : Nat} {pre : Placement → α → State → SepProp}
    {Pub : α → α → Prop} {Post : Placement → CallPost α} (h : ctCallOk name n pre Pub Post)
    (off : Nat) (hsym : lookup name opensslDebianAesGcmCtText.symbols = some off)
    {pl : Placement} {ex : String → Option (State → State)} (hE : EnvOk pl ex) :
    CallCT pl ex (pl.base + BitVec.ofNat 64 off) n pre Pub (Post pl) := by
  have := h.2 pl ex hE
  rwa [show lib.fnAddr pl name = pl.base + BitVec.ofNat 64 off from fnAddr_of hsym] at this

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

/-- `rstep` for an unrelocated instruction of a code slice. -/
theorem rstepS (hc : StopCompat stop₁ stop₂) {s1 s2 : State} {sp : BitVec 64}
    {r1 r2 : BitVec 5 → BitVec 64} {ps1 ps2 : PState} {m1 m2 : Memory}
    {v1 v2 : BitVec 5 → BitVec 128} (h1 : s1.status = .Running) (h2 : s2.status = .Running)
    (hP : opensslDebianAesGcmCtLib.Placeable pl) (hCL1 : (P pl ex).CodeLoaded m1)
    (hCL2 : (P pl ex).CodeLoaded m2)
    {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (k off : Nat) (w : BitVec 32) (ins : Instr)
    (hw : W[k]? = some w) (hoff : off = F + 4 * k ∧ off % 4 = 0 ∧ off + 4 ≤ 67272)
    (hr : opensslDebianAesGcmCtText.relocAt? off = none) (hd : decode w = some ins)
    (hl : leakedValues ins (mkS s1 (pl.base + BitVec.ofNat 64 off) r1 sp ps1 m1 v1) =
      leakedValues ins (mkS s2 (pl.base + BitVec.ofNat 64 off) r2 sp ps2 m2 v2))
    (h : ObsEquiv (P pl ex) arity stop₁ stop₂
      (execInstWithSvc (evalSvc (P pl ex).svc) ins
        (mkS s1 (pl.base + BitVec.ofNat 64 off) r1 sp ps1 m1 v1))
      (execInstWithSvc (evalSvc (P pl ex).svc) ins
        (mkS s2 (pl.base + BitVec.ofNat 64 off) r2 sp ps2 m2 v2))) :
    ObsEquiv (P pl ex) arity stop₁ stop₂
      (mkS s1 (pl.base + BitVec.ofNat 64 off) r1 sp ps1 m1 v1)
      (mkS s2 (pl.base + BitVec.ofNat 64 off) r2 sp ps2 m2 v2) :=
  rstep hc h1 h2 (fetch_slice hP hCL1 S k off hw hoff hr hd)
    (fetch_slice hP hCL2 S k off hw hoff hr hd) hl h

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

/-- Both runs are at the stub of the external function `e`, with equal `sp` and equal `x0`–`x2`
(all a hook reveals: `arity` is at most 3), each meeting the precondition of a contract the hook
satisfies. The continuation gets the hook and both outcomes. -/
theorem oe_extern {α : Type} {spec : Spec α} (hE : EnvOk pl ex) (e : String)
    (he : e ∈ opensslDebianAesGcmCtText.externs) (hs : HookSat ex e spec)
    (hc : StopCompat stop₁ stop₂) {c1 c2 : State}
    (pc1 : c1.pc = pl.ρ e) (pc2 : c2.pc = pl.ρ e)
    (run1 : c1.status = .Running) (run2 : c2.status = .Running) (sp : c1.sp = c2.sp)
    (al1 : c1.spAligned = true) (al2 : c2.spAligned = true) (args : ArgsEq 3 c1 c2)
    (x1 x2 : α) (R1 R2 : SepProp)
    (pre1 : c1.mem ⊨ spec.pre x1 c1 ∗ R1) (pre2 : c2.mem ⊨ spec.pre x2 c2 ∗ R2)
    (k : ∀ f : State → State, ex e = some f →
      SubroutineOutcome spec x1 R1 c1 (f c1) → SubroutineOutcome spec x2 R2 c2 (f c2) →
      ObsEquiv (P pl ex) arity stop₁ stop₂ (f c1) (f c2)) :
    ObsEquiv (P pl ex) arity stop₁ stop₂ c1 c2 := by
  obtain ⟨f, hf, hok⟩ := hs
  have hext : (P pl ex).externAt? c1.pc = some f := by
    rw [pc1, hook_extern (linkOk hE) e he, hf]
  refine oe_hookOk hc hok (pc1.trans pc2.symm) sp run1 run2 al1 al2 hext ?_ x1 x2 R1 R2 pre1 pre2
    (k f hf)
  refine args_eq_of (K := 3) (fun n => ?_) (fun i hi => ?_)
  · unfold arity; split <;> [omega; split <;> omega]
  · have h31 : BitVec.ofNat 5 i ≠ 31#5 := by
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> decide
    rw [readGpr_eq c1 _ h31, readGpr_eq c2 _ h31]
    exact args _ (by simp only [BitVec.toNat_ofNat]; omega)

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

/-- Three argument registers. -/
theorem argsEq3 {c₁ c₂ : State} (h0 : c₁.regs.regs 0#5 = c₂.regs.regs 0#5)
    (h1 : c₁.regs.regs 1#5 = c₂.regs.regs 1#5) (h2 : c₁.regs.regs 2#5 = c₂.regs.regs 2#5) :
    ArgsEq 3 c₁ c₂ := by
  intro k hk
  have : k = 0#5 ∨ k = 1#5 ∨ k = 2#5 := by
    have : k.toNat = 0 ∨ k.toNat = 1 ∨ k.toNat = 2 := by omega
    rcases this with h | h | h
    · exact Or.inl (BitVec.eq_of_toNat_eq h)
    · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq h))
    · exact Or.inr (Or.inr (BitVec.eq_of_toNat_eq h))
  rcases this with rfl | rfl | rfl <;> assumption

/-- What a hook with an ordinary-return contract leaves: the machine is back at `x30` with the same
stack pointer, `x19`–`x29` kept, the code loaded and the postcondition in memory. -/
theorem extern_ret {pl : Placement} {ex : String → Option (State → State)} {α : Type}
    {spec : Spec α} {x : α} {R : SepProp} {c : State} {f : State → State} {e : String}
    (hs : HookSat ex e spec) (hf : ex e = some f)
    (hat : (P pl ex).externAt? c.pc = some f)
    (hpan : ∀ x s s', spec.onPanic x s s' = ⌜False⌝)
    (hexit : ∀ x k s s', spec.onExit x k s s' = ⌜False⌝)
    (hoom : ∀ x s s', spec.onOom x s s' = ⌜False⌝)
    (hrun : c.status = .Running) (hpre : c.mem ⊨ spec.pre x c ∗ R) (hal : c.spAligned = true)
    (hCL : (P pl ex).CodeLoaded c.mem)
    (hout : SubroutineOutcome spec x R c (f c)) :
    (f c).pc = c.regs.regs 30#5 ∧ (f c).sp = c.sp ∧ (f c).status = .Running ∧
    (P pl ex).CodeLoaded (f c).mem ∧
    (∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → (f c).regs.regs k = c.regs.regs k) ∧
    ((f c).mem ⊨ spec.post x c (f c) ∗ R) := by
  obtain ⟨g, hg, hok⟩ := hs
  rw [hf] at hg
  cases hg
  obtain ⟨hkf, hsym, _⟩ := hok x R c hrun hpre hal
  have hst : Steps (P pl ex) c (f c) :=
    Steps.step (Step.externHook hrun hat hkf hsym) (Steps.refl _)
  have hC := codeLoaded_steps hst hCL
  rcases hout with ⟨⟨hpcf, hspf, hrunf⟩, ⟨_, hcs⟩, hpost⟩ | ⟨_, hp⟩ | ⟨code, _, hx⟩ | ⟨_, ho⟩
  rotate_left
  · rw [hpan] at hp; exact (sat_false hp).elim
  · rw [hexit] at hx; exact (sat_false hx).elim
  · rw [hoom] at ho; exact (sat_false ho).elim
  refine ⟨?_, hspf, hrunf, hC, ?_, hpost⟩
  · rw [hpcf]; rfl
  · intro k h1 h2
    obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, _⟩ := hcs
    have g : ∀ i : BitVec 5, i ≠ 31#5 → (f c).readReg64 (.gpr i) = c.readReg64 (.gpr i) →
        (f c).regs.regs i = c.regs.regs i := by
      intro i hi h
      rwa [readGpr_eq _ i hi, readGpr_eq _ i hi] at h
    have hk : k = BitVec.ofNat 5 k.toNat := by simp
    generalize hj : k.toNat = j at hk h1 h2
    subst hk
    have : j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 ∨ j = 27 ∨
        j = 28 ∨ j = 29 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [g _ (by decide) c19, g _ (by decide) c20, g _ (by decide) c21, g _ (by decide) c22,
      g _ (by decide) c23, g _ (by decide) c24, g _ (by decide) c25, g _ (by decide) c26,
      g _ (by decide) c27, g _ (by decide) c28, g _ (by decide) c29]

theorem frame48 (sp : BitVec 64) :
    stackFrameAt sp 48 = ∃∗ v0 : BitVec 64, ∃∗ v1 : BitVec 64, ∃∗ v2 : BitVec 64,
      ∃∗ v3 : BitVec 64, ∃∗ v4 : BitVec 64, ∃∗ v5 : BitVec 64,
      ((sp - 48#64) ↦₆₄ v0) ∗ ((sp - 40#64) ↦₆₄ v1) ∗ ((sp - 32#64) ↦₆₄ v2) ∗
      ((sp - 24#64) ↦₆₄ v3) ∗ ((sp - 16#64) ↦₆₄ v4) ∗ ((sp - 8#64) ↦₆₄ v5) := rfl

/-- A read of a cell found anywhere in memory. -/
theorem rd64 {m : Memory} {a v : BitVec 64} {Q : SepProp} (h : m ⊨ Q)
    (F : SepProp) (e : Q = ((a ↦₆₄ v) ∗ F)) :
    m.read64 a = v ∧ m.canRead a 8 = true ∧ m.canWrite a 8 = true :=
  cell_read h e

end AesGcmCtGcm.A
end

section
/-! `CRYPTO_gcm128_tag`: text offsets `0xf8a4`–`0xf900`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmCtFw

open Arm64 Arm64.Obj

def w_CRYPTO_gcm128_tag : List (BitVec 32) := [0xd503233f#32, 0xa9bd7bfd#32, 0x910003fd#32, 0xa90153f3#32, 0xaa0203f3#32, 0xaa0103f4#32,
  0xd2800002#32, 0xd2800001#32, 0xf90013f5#32, 0xaa0003f5#32, 0x94000000#32, 0xf100427f#32,
  0x910102a1#32, 0xf94013f5#32, 0xaa1403e0#32, 0xd2800202#32, 0x9a829262#32, 0xa94153f3#32,
  0xa8c37bfd#32, 0xd50323bf#32, 0x14000000#32, 0xd503201f#32, 0xd503201f#32]

theorem s_CRYPTO_gcm128_tag : Slice 0xf8a4 w_CRYPTO_gcm128_tag := by unfold Slice w_CRYPTO_gcm128_tag; decide +kernel

end AesGcmCtFw
end

section
/-! # `CRYPTO_gcm128_tag`: constant time

`finish` with a null tag (the imported contract), then a tail call to `memcpy` of `min len 16`
bytes of `Xi`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmCtGcm.Tag

open Arm64 Arm64.Obj Leakage AesGcmDebianCt AesGcmCtFw AesGcmCtGcm.A
open AesGcmDebian (leBytes uAt bytesIn ioPre ioPost CapOk MemcpyOk MemsetOk)

theorem csel_min (x : BitVec 64) :
    (if ConditionHolds .LS (AddWithCarry64 x (~~~((0x010#12 : BitVec 12).zeroExtend 64)) true).2
      = true then x else (0x0010#16 : BitVec 16).zeroExtend 64) =
      BitVec.ofNat 64 (min x.toNat 16) := by
  have e : (0x010#12 : BitVec 12).zeroExtend 64 = 16#64 := rfl
  have e' : (0x0010#16 : BitVec 16).zeroExtend 64 = 16#64 := rfl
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
  rw [e, e', c]
  by_cases h : x.toNat ≤ 16
  · rw [if_pos (by simpa using h), Nat.min_eq_left h]
    simp
  · rw [if_neg (by simpa using h), Nat.min_eq_right (by omega)]

/-- One run up to the call of `finish`: the five stores are possible, and afterwards the memory
meets `finish`'s precondition beside the saved registers, the tag bytes and the frame. -/
theorem tag_side {pl : Placement} {c : State} {kp : BitVec 64} {cb ks t : List (BitVec 8)}
    {roK : Bool} {F : SepProp}
    (hm : c.mem ⊨ gcmTagPre pl ((kp, cb, roK, ks), t) c ∗ lib.dataInit pl ∗ F)
    (a b d e f : BitVec 64) :
    t.length = min (c.readReg64 .x2).toNat 16 ∧ CtxOk pl kp cb ∧ KsOk ks ∧
    c.mem.canWrite (c.sp - 48#64) 8 = true ∧ c.mem.canWrite (c.sp - 40#64) 8 = true ∧
    c.mem.canWrite (c.sp - 32#64) 8 = true ∧ c.mem.canWrite (c.sp - 24#64) 8 = true ∧
    c.mem.canWrite (c.sp - 16#64) 8 = true ∧
    ∃ g : BitVec 64,
    (((((c.mem.write64 (c.sp - 48#64) a).write64 (c.sp - 40#64) b).write64 (c.sp - 32#64) d).write64
        (c.sp - 24#64) e).write64 (c.sp - 16#64) f ⊨
      (stackFrameAt (c.sp - 48#64) 4176 ∗ ((c.readReg64 .x0) ↦ₛ cb) ∗ bytesIn roK kp ks ∗
        lib.dataInit pl) ∗
      ((c.sp - 48#64) ↦₆₄ a) ∗ ((c.sp - 40#64) ↦₆₄ b) ∗ ((c.sp - 32#64) ↦₆₄ d) ∗
      ((c.sp - 24#64) ↦₆₄ e) ∗ ((c.sp - 16#64) ↦₆₄ f) ∗ ((c.sp - 8#64) ↦₆₄ g) ∗
      (c.readReg64 .x1 ↦ₛ t) ∗ F) := by
  unfold gcmTagPre gcmCtx at hm
  simp only [sepConj_assoc] at hm
  rw [sat_pure_sep] at hm
  obtain ⟨hlen, hm⟩ := hm
  rw [sat_pure_sep] at hm
  obtain ⟨⟨hC, hK⟩, hm⟩ := hm
  rw [region_frame c 4224 rfl (by omega) (by omega),
    frame_split c.sp 48 4176 4224 rfl rfl (by omega) rfl (by omega), frame48,
    show BitVec.ofNat 64 48 = 48#64 from rfl] at hm
  have hm2 : c.mem ⊨ (∃∗ v0 : BitVec 64, ∃∗ v1 : BitVec 64, ∃∗ v2 : BitVec 64,
      ∃∗ v3 : BitVec 64, ∃∗ v4 : BitVec 64, ∃∗ v5 : BitVec 64,
      ((c.sp - 48#64) ↦₆₄ v0) ∗ ((c.sp - 40#64) ↦₆₄ v1) ∗ ((c.sp - 32#64) ↦₆₄ v2) ∗
      ((c.sp - 24#64) ↦₆₄ v3) ∗ ((c.sp - 16#64) ↦₆₄ v4) ∗ ((c.sp - 8#64) ↦₆₄ v5)) ∗
      (stackFrameAt (c.sp - 48#64) 4176 ∗ ((c.readReg64 .x0) ↦ₛ cb) ∗ bytesIn roK kp ks ∗
        lib.dataInit pl ∗ (c.readReg64 .x1 ↦ₛ t) ∗ F) :=
    Satisfies.of_eq hm (by ac_rfl)
  simp only [sepExists_sepConj, sat_sepExists] at hm2
  obtain ⟨o0, o1, o2, o3, o4, o5, hm2⟩ := hm2
  simp only [sepConj_assoc] at hm2
  generalize c.mem = m at hm2 ⊢
  generalize hQ : stackFrameAt (c.sp - 48#64) 4176 = Q at hm2 ⊢
  have s0 := sat64_read hm2
  have n0 := sat64_write hm2 a
  have h1 := Satisfies.of_eq n0
    (Q := ((c.sp - 40#64) ↦₆₄ o1) ∗ (((c.sp - 48#64) ↦₆₄ a) ∗ ((c.sp - 32#64) ↦₆₄ o2) ∗
      ((c.sp - 24#64) ↦₆₄ o3) ∗ ((c.sp - 16#64) ↦₆₄ o4) ∗ ((c.sp - 8#64) ↦₆₄ o5) ∗ Q ∗
      ((c.readReg64 .x0) ↦ₛ cb) ∗ bytesIn roK kp ks ∗ lib.dataInit pl ∗
      (c.readReg64 .x1 ↦ₛ t) ∗ F)) (by ac_rfl)
  have n1 := sat64_write h1 b
  have h2 := Satisfies.of_eq n1
    (Q := ((c.sp - 32#64) ↦₆₄ o2) ∗ (((c.sp - 48#64) ↦₆₄ a) ∗ ((c.sp - 40#64) ↦₆₄ b) ∗
      ((c.sp - 24#64) ↦₆₄ o3) ∗ ((c.sp - 16#64) ↦₆₄ o4) ∗ ((c.sp - 8#64) ↦₆₄ o5) ∗ Q ∗
      ((c.readReg64 .x0) ↦ₛ cb) ∗ bytesIn roK kp ks ∗ lib.dataInit pl ∗
      (c.readReg64 .x1 ↦ₛ t) ∗ F)) (by ac_rfl)
  have n2 := sat64_write h2 d
  have h3 := Satisfies.of_eq n2
    (Q := ((c.sp - 24#64) ↦₆₄ o3) ∗ (((c.sp - 48#64) ↦₆₄ a) ∗ ((c.sp - 40#64) ↦₆₄ b) ∗
      ((c.sp - 32#64) ↦₆₄ d) ∗ ((c.sp - 16#64) ↦₆₄ o4) ∗ ((c.sp - 8#64) ↦₆₄ o5) ∗ Q ∗
      ((c.readReg64 .x0) ↦ₛ cb) ∗ bytesIn roK kp ks ∗ lib.dataInit pl ∗
      (c.readReg64 .x1 ↦ₛ t) ∗ F)) (by ac_rfl)
  have n3 := sat64_write h3 e
  have h4 := Satisfies.of_eq n3
    (Q := ((c.sp - 16#64) ↦₆₄ o4) ∗ (((c.sp - 48#64) ↦₆₄ a) ∗ ((c.sp - 40#64) ↦₆₄ b) ∗
      ((c.sp - 32#64) ↦₆₄ d) ∗ ((c.sp - 24#64) ↦₆₄ e) ∗ ((c.sp - 8#64) ↦₆₄ o5) ∗ Q ∗
      ((c.readReg64 .x0) ↦ₛ cb) ∗ bytesIn roK kp ks ∗ lib.dataInit pl ∗
      (c.readReg64 .x1 ↦ₛ t) ∗ F)) (by ac_rfl)
  have n4 := sat64_write h4 f
  have w0 := (rd64 hm2 _ rfl).2.2
  have w1 := (rd64 hm2 (((c.sp - 48#64) ↦₆₄ o0) ∗ ((c.sp - 32#64) ↦₆₄ o2) ∗
      ((c.sp - 24#64) ↦₆₄ o3) ∗ ((c.sp - 16#64) ↦₆₄ o4) ∗ ((c.sp - 8#64) ↦₆₄ o5) ∗ Q ∗
      ((c.readReg64 .x0) ↦ₛ cb) ∗ bytesIn roK kp ks ∗ lib.dataInit pl ∗
      (c.readReg64 .x1 ↦ₛ t) ∗ F) (a := c.sp - 40#64) (v := o1) (by ac_rfl)).2.2
  have w2 := (rd64 hm2 (((c.sp - 48#64) ↦₆₄ o0) ∗ ((c.sp - 40#64) ↦₆₄ o1) ∗
      ((c.sp - 24#64) ↦₆₄ o3) ∗ ((c.sp - 16#64) ↦₆₄ o4) ∗ ((c.sp - 8#64) ↦₆₄ o5) ∗ Q ∗
      ((c.readReg64 .x0) ↦ₛ cb) ∗ bytesIn roK kp ks ∗ lib.dataInit pl ∗
      (c.readReg64 .x1 ↦ₛ t) ∗ F) (a := c.sp - 32#64) (v := o2) (by ac_rfl)).2.2
  have w3 := (rd64 hm2 (((c.sp - 48#64) ↦₆₄ o0) ∗ ((c.sp - 40#64) ↦₆₄ o1) ∗
      ((c.sp - 32#64) ↦₆₄ o2) ∗ ((c.sp - 16#64) ↦₆₄ o4) ∗ ((c.sp - 8#64) ↦₆₄ o5) ∗ Q ∗
      ((c.readReg64 .x0) ↦ₛ cb) ∗ bytesIn roK kp ks ∗ lib.dataInit pl ∗
      (c.readReg64 .x1 ↦ₛ t) ∗ F) (a := c.sp - 24#64) (v := o3) (by ac_rfl)).2.2
  have w4 := (rd64 hm2 (((c.sp - 48#64) ↦₆₄ o0) ∗ ((c.sp - 40#64) ↦₆₄ o1) ∗
      ((c.sp - 32#64) ↦₆₄ o2) ∗ ((c.sp - 24#64) ↦₆₄ o3) ∗ ((c.sp - 8#64) ↦₆₄ o5) ∗ Q ∗
      ((c.readReg64 .x0) ↦ₛ cb) ∗ bytesIn roK kp ks ∗ lib.dataInit pl ∗
      (c.readReg64 .x1 ↦ₛ t) ∗ F) (a := c.sp - 16#64) (v := o4) (by ac_rfl)).2.2
  exact ⟨hlen, hC, hK, w0, w1, w2, w3, w4, o5, Satisfies.of_eq n4 (by ac_rfl)⟩

/-- After `finish`: the saved registers can be read, and the memory meets `memcpy`'s
precondition beside the rest, which gives the postcondition back. -/
theorem tag_back {pl : Placement} {sp ctx tp kp : BitVec 64} {cb ks t : List (BitVec 8)}
    {roK : Bool} {a b d e f g : BitVec 64} {m : Memory} {F : SepProp} {n : Nat}
    (hn : t.length = n) (hn16 : n ≤ 16) (hC : CtxOk pl kp cb) (hK : KsOk ks)
    (hm : m ⊨ (stackFrameAt (sp - 48#64) 4176 ∗ (ctx ↦ₛ cb) ∗ bytesIn roK kp ks) ∗
      lib.dataInit pl ∗
      ((sp - 48#64) ↦₆₄ a) ∗ ((sp - 40#64) ↦₆₄ b) ∗ ((sp - 32#64) ↦₆₄ d) ∗
      ((sp - 24#64) ↦₆₄ e) ∗ ((sp - 16#64) ↦₆₄ f) ∗ ((sp - 8#64) ↦₆₄ g) ∗ (tp ↦ₛ t) ∗ F) :
    (m.read64 (sp - 48#64) = a ∧ m.canRead (sp - 48#64) 8 = true) ∧
    (m.read64 (sp - 40#64) = b ∧ m.canRead (sp - 40#64) 8 = true) ∧
    (m.read64 (sp - 32#64) = d ∧ m.canRead (sp - 32#64) 8 = true) ∧
    (m.read64 (sp - 24#64) = e ∧ m.canRead (sp - 24#64) 8 = true) ∧
    (m.read64 (sp - 16#64) = f ∧ m.canRead (sp - 16#64) 8 = true) ∧
    ∃ bs : List (BitVec 8), bs.length = n ∧ ∃ R : SepProp,
      (m ⊨ (memRegion tp n ∗ ((ctx + 64#64) ↦ₛ bs) ∗ memRegion (sp - 4096#64) 4096) ∗ R) ∧
      (∀ m' : Memory,
        (m' ⊨ ((tp ↦ₛ bs) ∗ ((ctx + 64#64) ↦ₛ bs) ∗ memRegion (sp - 4096#64) 4096) ∗ R) →
        m' ⊨ (gcmCtx pl ctx (kp, cb, roK, ks) ∗ (tp ↦ₛ bs) ∗ stackFrameAt sp 4224) ∗
          lib.dataInit pl ∗ F) := by
  have r : ∀ (x v : BitVec 64) (Q : SepProp),
      ((stackFrameAt (sp - 48#64) 4176 ∗ (ctx ↦ₛ cb) ∗ bytesIn roK kp ks) ∗ lib.dataInit pl ∗
      ((sp - 48#64) ↦₆₄ a) ∗ ((sp - 40#64) ↦₆₄ b) ∗ ((sp - 32#64) ↦₆₄ d) ∗
      ((sp - 24#64) ↦₆₄ e) ∗ ((sp - 16#64) ↦₆₄ f) ∗ ((sp - 8#64) ↦₆₄ g) ∗ (tp ↦ₛ t) ∗ F) =
        ((x ↦₆₄ v) ∗ Q) → m.read64 x = v ∧ m.canRead x 8 = true := fun x v Q h =>
    ⟨(rd64 hm Q h).1, (rd64 hm Q h).2.1⟩
  refine ⟨r _ _ (stackFrameAt (sp - 48#64) 4176 ∗ (ctx ↦ₛ cb) ∗ bytesIn roK kp ks ∗
      lib.dataInit pl ∗ ((sp - 40#64) ↦₆₄ b) ∗ ((sp - 32#64) ↦₆₄ d) ∗
      ((sp - 24#64) ↦₆₄ e) ∗ ((sp - 16#64) ↦₆₄ f) ∗ ((sp - 8#64) ↦₆₄ g) ∗ (tp ↦ₛ t) ∗ F)
      (by ac_rfl),
    r _ _ (stackFrameAt (sp - 48#64) 4176 ∗ (ctx ↦ₛ cb) ∗ bytesIn roK kp ks ∗
      lib.dataInit pl ∗ ((sp - 48#64) ↦₆₄ a) ∗ ((sp - 32#64) ↦₆₄ d) ∗
      ((sp - 24#64) ↦₆₄ e) ∗ ((sp - 16#64) ↦₆₄ f) ∗ ((sp - 8#64) ↦₆₄ g) ∗ (tp ↦ₛ t) ∗ F)
      (by ac_rfl),
    r _ _ (stackFrameAt (sp - 48#64) 4176 ∗ (ctx ↦ₛ cb) ∗ bytesIn roK kp ks ∗
      lib.dataInit pl ∗ ((sp - 48#64) ↦₆₄ a) ∗ ((sp - 40#64) ↦₆₄ b) ∗
      ((sp - 24#64) ↦₆₄ e) ∗ ((sp - 16#64) ↦₆₄ f) ∗ ((sp - 8#64) ↦₆₄ g) ∗ (tp ↦ₛ t) ∗ F)
      (by ac_rfl),
    r _ _ (stackFrameAt (sp - 48#64) 4176 ∗ (ctx ↦ₛ cb) ∗ bytesIn roK kp ks ∗
      lib.dataInit pl ∗ ((sp - 48#64) ↦₆₄ a) ∗ ((sp - 40#64) ↦₆₄ b) ∗
      ((sp - 32#64) ↦₆₄ d) ∗ ((sp - 16#64) ↦₆₄ f) ∗ ((sp - 8#64) ↦₆₄ g) ∗ (tp ↦ₛ t) ∗ F)
      (by ac_rfl),
    r _ _ (stackFrameAt (sp - 48#64) 4176 ∗ (ctx ↦ₛ cb) ∗ bytesIn roK kp ks ∗
      lib.dataInit pl ∗ ((sp - 48#64) ↦₆₄ a) ∗ ((sp - 40#64) ↦₆₄ b) ∗
      ((sp - 32#64) ↦₆₄ d) ∗ ((sp - 24#64) ↦₆₄ e) ∗ ((sp - 8#64) ↦₆₄ g) ∗ (tp ↦ₛ t) ∗ F)
      (by ac_rfl), ?_⟩
  have h16 : 64 + n ≤ cb.length := by rw [hC.1]; omega
  refine ⟨(cb.drop 64).take n, by simp; omega, ?_⟩
  -- the context in three parts
  have hsplit : (ctx ↦ₛ cb) = ((ctx ↦ₛ cb.take 64) ∗ ((ctx + 64#64) ↦ₛ (cb.drop 64).take n) ∗
      ((ctx + 64#64 + BitVec.ofNat 64 n) ↦ₛ (cb.drop 64).drop n)) := by
    rw [pointsToBytes_split ctx cb 64 (by omega),
      pointsToBytes_split _ (cb.drop 64) n (by simp; omega)]
  -- the stack in two parts
  have hstk : ∀ m : Memory, ∀ Q : SepProp,
      (m ⊨ (stackFrameAt (sp - 48#64) 4176 ∗ ((sp - 48#64) ↦₆₄ a) ∗ ((sp - 40#64) ↦₆₄ b) ∗
        ((sp - 32#64) ↦₆₄ d) ∗ ((sp - 24#64) ↦₆₄ e) ∗ ((sp - 16#64) ↦₆₄ f) ∗
        ((sp - 8#64) ↦₆₄ g)) ∗ Q) →
      m ⊨ (stackFrameAt (sp - 4096#64) 128 ∗ memRegion (sp - 4096#64) 4096) ∗ Q := by
    intro m Q h
    have e4096 : stackFrameAt sp 4096 = memRegion (sp - 4096#64) 4096 :=
      (region_frame (mkS default 0 (fun _ => 0) sp default default (fun _ => 0)) 4096 rfl
        (by omega) (by omega)).symm
    rw [← e4096, show (4096#64 : BitVec 64) = BitVec.ofNat 64 4096 from rfl,
      ← frame_split sp 4096 128 4224 rfl rfl (by omega) rfl (by omega),
      frame_split sp 48 4176 4224 rfl rfl (by omega) rfl (by omega), frame48,
      show BitVec.ofNat 64 48 = 48#64 from rfl]
    have : m ⊨ (∃∗ v0 : BitVec 64, ∃∗ v1 : BitVec 64, ∃∗ v2 : BitVec 64,
        ∃∗ v3 : BitVec 64, ∃∗ v4 : BitVec 64, ∃∗ v5 : BitVec 64,
        ((sp - 48#64) ↦₆₄ v0) ∗ ((sp - 40#64) ↦₆₄ v1) ∗ ((sp - 32#64) ↦₆₄ v2) ∗
        ((sp - 24#64) ↦₆₄ v3) ∗ ((sp - 16#64) ↦₆₄ v4) ∗ ((sp - 8#64) ↦₆₄ v5)) ∗
        (stackFrameAt (sp - 48#64) 4176 ∗ Q) := by
      simp only [sepExists_sepConj, sat_sepExists]
      exact ⟨a, b, d, e, f, g, Satisfies.of_eq h (by ac_rfl)⟩
    exact Satisfies.of_eq this (by ac_rfl)
  refine ⟨stackFrameAt (sp - 4096#64) 128 ∗ (ctx ↦ₛ cb.take 64) ∗
    ((ctx + 64#64 + BitVec.ofNat 64 n) ↦ₛ (cb.drop 64).drop n) ∗ bytesIn roK kp ks ∗
    lib.dataInit pl ∗ F, ?_, ?_⟩
  · have h1 := hstk m ((ctx ↦ₛ cb) ∗ bytesIn roK kp ks ∗ lib.dataInit pl ∗ (tp ↦ₛ t) ∗ F)
      (Satisfies.of_eq hm (by ac_rfl))
    rw [hsplit] at h1
    have h2 : m ⊨ (tp ↦ₛ t) ∗ (stackFrameAt (sp - 4096#64) 128 ∗ memRegion (sp - 4096#64) 4096 ∗
        (ctx ↦ₛ cb.take 64) ∗ ((ctx + 64#64) ↦ₛ (cb.drop 64).take n) ∗
        ((ctx + 64#64 + BitVec.ofNat 64 n) ↦ₛ (cb.drop 64).drop n) ∗ bytesIn roK kp ks ∗
        lib.dataInit pl ∗ F) := Satisfies.of_eq h1 (by ac_rfl)
    have h3 := sat_sep_mono h2 (bytes_entails_memRegion tp t)
    rw [hn] at h3
    exact Satisfies.of_eq h3 (by ac_rfl)
  · intro m' h
    unfold gcmCtx
    simp only [sepConj_assoc]
    rw [sat_pure_sep]
    refine ⟨⟨hC, hK⟩, ?_⟩
    have e4096 : memRegion (sp - 4096#64) 4096 = stackFrameAt sp 4096 :=
      region_frame (mkS default 0 (fun _ => 0) sp default default (fun _ => 0)) 4096 rfl
        (by omega) (by omega)
    rw [hsplit, frame_split sp 4096 128 4224 rfl rfl (by omega) rfl (by omega),
      show BitVec.ofNat 64 4096 = 4096#64 from rfl, ← e4096]
    exact Satisfies.of_eq h (by ac_rfl)

theorem tag_call {pl : Placement} {ex : String → Option (State → State)} (hEnv : EnvOk pl ex) :
    CallCT pl ex (pl.base + BitVec.ofNat 64 0xf8a4) 3 gcmTagPre gcmTagPub
      (gcmTagPost pl) := by
  intro stop1 stop2 hc c1 c2 x1 x2 F1 F2 hent hargs hpub hm1 hm2 hk
  obtain ⟨⟨kp, cb1, roK, ks1⟩, t1⟩ := x1
  obtain ⟨⟨kp2, cb2, roK2, ks2⟩, t2⟩ := x2
  obtain ⟨hkp, hcpub, hro, hrounds⟩ := hpub
  subst hkp hro
  have hP := placeable hEnv
  obtain ⟨hpc1, hpc2, hrun1, hrun2, hCL1, hCL2, hsp, hal, hlr⟩ := hent
  have S1 := tag_side hm1 (c1.regs.regs 29#5) (c1.regs.regs 30#5) (c1.regs.regs 19#5)
    (c1.regs.regs 20#5) (c1.regs.regs 21#5)
  have S2 := tag_side hm2 (c2.regs.regs 29#5) (c2.regs.regs 30#5) (c2.regs.regs 19#5)
    (c2.regs.regs 20#5) (c2.regs.regs 21#5)
  have e10 : c1.readReg64 .x0 = c1.regs.regs 0#5 := rfl
  have e20 : c2.readReg64 .x0 = c2.regs.regs 0#5 := rfl
  have e11 : c1.readReg64 .x1 = c1.regs.regs 1#5 := rfl
  have e21 : c2.readReg64 .x1 = c2.regs.regs 1#5 := rfl
  have e12 : c1.readReg64 .x2 = c1.regs.regs 2#5 := rfl
  have e22 : c2.readReg64 .x2 = c2.regs.regs 2#5 := rfl
  have a0 : c2.regs.regs 0#5 = c1.regs.regs 0#5 := (hargs 0#5 (by decide)).symm
  have a1 : c2.regs.regs 1#5 = c1.regs.regs 1#5 := (hargs 1#5 (by decide)).symm
  have a2 : c2.regs.regs 2#5 = c1.regs.regs 2#5 := (hargs 2#5 (by decide)).symm
  rw [← mkS_self c1, ← mkS_self c2, hpc1, hpc2, ← hsp]
  rw [e10, e11, e12] at S1
  rw [e20, e21, e22, ← hsp, a0, a1, a2] at S2
  generalize hr1 : c1.regs.regs = r1 at S1 S2 a0 a1 a2 hlr ⊢
  generalize hr2 : c2.regs.regs = r2 at S2 a0 a1 a2 hlr ⊢
  generalize hmm1 : c1.mem = m1 at S1 hCL1 ⊢
  generalize hmm2 : c2.mem = m2 at S2 hCL2 ⊢
  generalize hspp : c1.sp = sp at S1 S2 hal ⊢
  generalize c1.pstate = ps1
  generalize c2.pstate = ps2
  generalize c1.vregs.regs = v1
  generalize c2.vregs.regs = v2
  obtain ⟨hlen1, hC1, hK1, w10, w11, w12, w13, w14, g1, M1⟩ := S1
  obtain ⟨hlen2, hC2, hK2, w20, w21, w22, w23, w24, g2, M2⟩ := S2
  have eneg : sp + 0xffffffffffffffd0#64 = sp - 48#64 := by bv_omega
  have e8 : sp - 48#64 + 8#64 = sp - 40#64 := by bv_omega
  have e10' : sp - 48#64 + 0x10#64 = sp - 32#64 := by bv_omega
  have e18 : sp - 32#64 + 8#64 = sp - 24#64 := by bv_omega
  have e20' : sp - 48#64 + 0x20#64 = sp - 16#64 := by bv_omega
  have hal' : (sp - 48#64) &&& 0b1111#64 = 0#64 := al16_sub sp 48 rfl (by decide) hal
  -- paciasp
  refine rstepS hc hrun1 hrun2 hP hCL1 hCL2 s_CRYPTO_gcm128_tag 0 0xf8a4 0xd503233f#32
    (.hint 0x19#7) (by rfl) (by decide) (by decide +kernel) (by rfl) rfl ?_
  rw [ex_hint, ex_hint, pc4]
  -- stp x29, x30, [sp, #-0x30]!
  refine rstepC hc hrun1 hrun2 hP hCL1 hCL2 s_CRYPTO_gcm128_tag 1 0xf8a8 0xa9bd7bfd#32
    (.stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp 0xffffffffffffffd0#64)) (by rfl)
    (by decide) (by decide +kernel) (by rfl) rfl ?_
  rw [ex_stp64_pre_sp 29#5 30#5 (by decide) (by decide) _ hal (by rw [eneg]; exact w10)
      (by rw [eneg, e8]; exact w11),
    ex_stp64_pre_sp 29#5 30#5 (by decide) (by decide) _ hal (by rw [eneg]; exact w20)
      (by rw [eneg, e8]; exact w21), pc4, eneg, e8]
  intro hD1 hD2
  rw [mkS_mem] at hD1 hD2
  -- mov x29, sp
  refine rstepS hc hrun1 hrun2 hP hD1 hD2 s_CRYPTO_gcm128_tag 2 0xf8ac 0x910003fd#32
    (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false) (by rfl) (by decide)
    (by decide +kernel) (by rfl) rfl ?_
  rw [ex_add_gpr_sp 29#5 (by decide), ex_add_gpr_sp 29#5 (by decide), pc4]
  -- stp x19, x20, [sp, #0x10]
  have cw : ∀ (m : Memory) (a b x : BitVec 64), m.canWrite x 8 = true →
      (m.write64 a b).canWrite x 8 = true := fun m a b x h => (mono_write64 m a b x 8).2 h
  have d12 := cw _ (sp - 40#64) (r1 30#5) _ (cw _ (sp - 48#64) (r1 29#5) _ w12)
  have d13 := cw _ (sp - 40#64) (r1 30#5) _ (cw _ (sp - 48#64) (r1 29#5) _ w13)
  have d22 := cw _ (sp - 40#64) (r2 30#5) _ (cw _ (sp - 48#64) (r2 29#5) _ w22)
  have d23 := cw _ (sp - 40#64) (r2 30#5) _ (cw _ (sp - 48#64) (r2 29#5) _ w23)
  have d14 := cw _ (sp - 24#64) (r1 20#5) _ (cw _ (sp - 32#64) (r1 19#5) _
    (cw _ (sp - 40#64) (r1 30#5) _ (cw _ (sp - 48#64) (r1 29#5) _ w14)))
  have d24 := cw _ (sp - 24#64) (r2 20#5) _ (cw _ (sp - 32#64) (r2 19#5) _
    (cw _ (sp - 40#64) (r2 30#5) _ (cw _ (sp - 48#64) (r2 29#5) _ w24)))
  refine rstepC hc hrun1 hrun2 hP hD1 hD2 s_CRYPTO_gcm128_tag 3 0xf8b0 0xa90153f3#32
    (.stp .W64 (.gpr 19#5) (.gpr 20#5) (.Offset .sp 0x10#64)) (by rfl)
    (by decide) (by decide +kernel) (by rfl) rfl ?_
  rw [ex_stp64_sp 19#5 20#5 (by decide) (by decide) _ hal' (by rw [e10']; exact d12)
      (by rw [e10', e18]; exact d13),
    ex_stp64_sp 19#5 20#5 (by decide) (by decide) _ hal' (by rw [e10']; exact d22)
      (by rw [e10', e18]; exact d23), pc4, e10', e18]
  intro hE1 hE2
  rw [mkS_mem] at hE1 hE2
  simp only [upd_apply, BitVec.reduceEq, if_false] at hE1 hE2 ⊢
  -- mov x19, x2
  refine rstepS hc hrun1 hrun2 hP hE1 hE2 s_CRYPTO_gcm128_tag 4 0xf8b4 0xaa0203f3#32
    (.logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 2#5) .LSL 0) (by rfl) (by decide)
    (by decide +kernel) (by rfl) rfl ?_
  rw [ex_mov 19#5 2#5 (by decide) (by decide), ex_mov 19#5 2#5 (by decide) (by decide), pc4]
  -- mov x20, x1
  refine rstepS hc hrun1 hrun2 hP hE1 hE2 s_CRYPTO_gcm128_tag 5 0xf8b8 0xaa0103f4#32
    (.logicalShift .W64 .ORR (.gpr 20#5) .xzr (.gpr 1#5) .LSL 0) (by rfl) (by decide)
    (by decide +kernel) (by rfl) rfl ?_
  rw [ex_mov 20#5 1#5 (by decide) (by decide), ex_mov 20#5 1#5 (by decide) (by decide), pc4]
  -- mov x2, #0
  refine rstepS hc hrun1 hrun2 hP hE1 hE2 s_CRYPTO_gcm128_tag 6 0xf8bc 0xd2800002#32
    (.moveWide .W64 .MOVZ (.gpr 2#5) 0#16 0) (by rfl) (by decide) (by decide +kernel) (by rfl) rfl ?_
  rw [ex_movz64 2#5 (by decide), ex_movz64 2#5 (by decide), pc4]
  -- mov x1, #0
  refine rstepS hc hrun1 hrun2 hP hE1 hE2 s_CRYPTO_gcm128_tag 7 0xf8c0 0xd2800001#32
    (.moveWide .W64 .MOVZ (.gpr 1#5) 0#16 0) (by rfl) (by decide) (by decide +kernel) (by rfl) rfl ?_
  rw [ex_movz64 1#5 (by decide), ex_movz64 1#5 (by decide), pc4]
  -- str x21, [sp, #0x20]
  refine rstepC hc hrun1 hrun2 hP hE1 hE2 s_CRYPTO_gcm128_tag 8 0xf8c4 0xf90013f5#32
    (.str .X64 (.gpr 21#5) (.Offset .sp 0x20#64)) (by rfl)
    (by decide) (by decide +kernel) (by rfl) rfl ?_
  rw [ex_str64_sp 21#5 (by decide) _ hal' (by rw [e20']; exact d14),
    ex_str64_sp 21#5 (by decide) _ hal' (by rw [e20']; exact d24), pc4, e20']
  intro hF1 hF2
  rw [mkS_mem] at hF1 hF2
  simp only [upd_apply, BitVec.reduceEq, if_false] at hF1 hF2 ⊢
  generalize ((((m1.write64 (sp - 48#64) (r1 29#5)).write64 (sp - 40#64) (r1 30#5)).write64
    (sp - 32#64) (r1 19#5)).write64 (sp - 24#64) (r1 20#5)).write64 (sp - 16#64) (r1 21#5) = n1
    at M1 hF1 ⊢
  generalize ((((m2.write64 (sp - 48#64) (r2 29#5)).write64 (sp - 40#64) (r2 30#5)).write64
    (sp - 32#64) (r2 19#5)).write64 (sp - 24#64) (r2 20#5)).write64 (sp - 16#64) (r2 21#5) = n2
    at M2 hF2 ⊢
  -- mov x21, x0
  refine rstepS hc hrun1 hrun2 hP hF1 hF2 s_CRYPTO_gcm128_tag 9 0xf8c8 0xaa0003f5#32
    (.logicalShift .W64 .ORR (.gpr 21#5) .xzr (.gpr 0#5) .LSL 0) (by rfl) (by decide)
    (by decide +kernel) (by rfl) rfl ?_
  rw [ex_mov 21#5 0#5 (by decide) (by decide), ex_mov 21#5 0#5 (by decide) (by decide), pc4]
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, a0, a1, a2]
  -- bl CRYPTO_gcm128_finish
  have hrel : T.relocAt? 0xf8cc =
      some { off := 0xf8cc, kind := .call26, sym := "CRYPTO_gcm128_finish" } := by decide +kernel
  have htgt : T.target pl { off := 0xf8cc, kind := .call26, sym := "CRYPTO_gcm128_finish" } =
      pl.base + BitVec.ofNat 64 0xf72c := target_symbol rfl rfl (by decide +kernel)
  have fb : ∀ m : Memory, (P pl ex).CodeLoaded m → (P pl ex).fetchMem m
      (pl.base + BitVec.ofNat 64 0xf8cc) = some (.bl (T.target pl
        { off := 0xf8cc, kind := .call26, sym := "CRYPTO_gcm128_finish" } -
        (pl.base + BitVec.ofNat 64 0xf8cc))) := fun m h =>
    fetch_bl hP h hrel rfl (by decide +kernel)
      (wordAt_of_slice s_CRYPTO_gcm128_tag 10 (by decide))
  refine rstep hc hrun1 hrun2 (fb _ hF1) (fb _ hF2) rfl ?_
  rw [ex_bl, ex_bl, htgt, add_sub_self', pc4]
  have hfin := call_of ctPublicCallOk_CRYPTO_gcm128_finish.2 0xf72c (by decide +kernel) hEnv
  refine hfin stop1 stop2 hc _ _
    ((kp, cb1, roK, ks1), false, []) ((kp, cb2, roK, ks2), false, [])
    (((sp - 48#64) ↦₆₄ r1 29#5) ∗ ((sp - 40#64) ↦₆₄ r1 30#5) ∗ ((sp - 32#64) ↦₆₄ r1 19#5) ∗
      ((sp - 24#64) ↦₆₄ r1 20#5) ∗ ((sp - 16#64) ↦₆₄ r1 21#5) ∗ ((sp - 8#64) ↦₆₄ g1) ∗
      (r1 1#5 ↦ₛ t1) ∗ F1)
    (((sp - 48#64) ↦₆₄ r2 29#5) ∗ ((sp - 40#64) ↦₆₄ r2 30#5) ∗ ((sp - 32#64) ↦₆₄ r2 19#5) ∗
      ((sp - 24#64) ↦₆₄ r2 20#5) ∗ ((sp - 16#64) ↦₆₄ r2 21#5) ∗ ((sp - 8#64) ↦₆₄ g2) ∗
      (r1 1#5 ↦ₛ t2) ∗ F2)
    ⟨rfl, rfl, hrun1, hrun2, hF1, hF2, rfl, hal', rfl⟩
    (argsEq3 (by simp [mkS, upd, a0]) (by simp [mkS, upd]) (by simp [mkS, upd]))
    ⟨⟨rfl, hcpub, rfl, hrounds⟩, rfl⟩ ?_ ?_ ?_
  · unfold gcmFinishPre gcmCtx
    simp only [mkS_readGpr, upd_apply, BitVec.reduceEq, if_true, if_false,
      show BitVec.zeroExtend 64 (0#16) = 0#64 from rfl, ne_eq, not_true_eq_false, false_and]
    rw [region_frame _ 4176 rfl (by omega) (by omega)]
    simp only [mkS_sp, mkS_mem, sepConj_assoc, emp_sepConj]
    rw [sat_pure_sep]
    exact ⟨⟨hC1, hK1⟩, Satisfies.of_eq M1 (by ac_rfl)⟩
  · unfold gcmFinishPre gcmCtx
    simp only [mkS_readGpr, upd_apply, BitVec.reduceEq, if_true, if_false,
      show BitVec.zeroExtend 64 (0#16) = 0#64 from rfl, ne_eq, not_true_eq_false, false_and, a0]
    rw [region_frame _ 4176 rfl (by omega) (by omega)]
    simp only [mkS_sp, mkS_mem, sepConj_assoc, emp_sepConj]
    rw [sat_pure_sep]
    exact ⟨⟨hC2, hK2⟩, Satisfies.of_eq M2 (by ac_rfl)⟩
  intro f1 f2 R1 R2 hpost
  unfold gcmFinishPost at hpost
  dsimp only at hpost
  obtain ⟨cb1', cb2', hcpub', P1, P2⟩ := hpost
  -- after the return of `finish`
  have back : ∀ (c f : State) (cb ks : List (BitVec 8)) (F : SepProp),
      c.sp = sp - 48#64 → c.readReg64 .x0 = r1 0#5 → c.readReg64 .x1 = 0#64 →
      Returns pl (gcmCtx pl (c.readReg64 .x0) (kp, cb, roK, ks) ∗
        (if c.readReg64 .x1 ≠ 0 ∧ (c.readReg64 .x2).toNat ≤ 16 then
          bytesIn false (c.readReg64 .x1) [] else emp) ∗ stackFrame c 4176) F
        f →
      CtxOk pl kp cb ∧ KsOk ks ∧ (f.mem ⊨ (stackFrameAt (sp - 48#64) 4176 ∗ (r1 0#5 ↦ₛ cb) ∗
        bytesIn roK kp ks) ∗ lib.dataInit pl ∗ F) := by
    intro c f cb ks F hs h0 h1 h
    unfold Returns gcmCtx at h
    rw [h0, h1, if_neg (by simp), region_frame c 4176 rfl (by omega) (by omega), hs] at h
    simp only [sepConj_assoc, emp_sepConj] at h
    rw [sat_pure_sep] at h
    exact ⟨h.1.1, h.1.2, Satisfies.of_eq h.2 (by ac_rfl)⟩
  have B1 := back _ f1 cb1' ks1 _ rfl (by simp [mkS_readGpr, upd])
    (by simp [mkS_readGpr, upd]) P1
  have B2 := back _ f2 cb2' ks2 _ rfl (by simp [mkS_readGpr, upd, a0])
    (by simp [mkS_readGpr, upd]) P2
  obtain ⟨hC1', hK1', Q1⟩ := B1
  obtain ⟨hC2', hK2', Q2⟩ := B2
  have hn2 : t2.length = (BitVec.toNat (r1 2#5) ⊓ 16) := hlen2
  have hn1 : t1.length = (BitVec.toNat (r1 2#5) ⊓ 16) := hlen1
  have D1 := tag_back (n := min (r1 2#5).toNat 16) hn1 (Nat.min_le_right _ _) hC1' hK1' Q1
  have D2 := tag_back (n := min (r1 2#5).toNat 16) hn2 (Nat.min_le_right _ _) hC2' hK2' Q2
  have g1r := R1.run
  have g2r := R2.run
  have G1 := R1.code
  have G2 := R2.code
  have p1 : f1.pc = pl.base + BitVec.ofNat 64 0xf8d0 := by rw [R1.pc]; simp [mkS, upd]
  have p2 : f2.pc = pl.base + BitVec.ofNat 64 0xf8d0 := by rw [R2.pc]; simp [mkS, upd]
  have s1 : f1.sp = sp - 48#64 := R1.sp
  have s2 : f2.sp = sp - 48#64 := R2.sp
  have k1 : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → f1.regs.regs k =
      (if k = 21#5 then r1 0#5 else if k = 20#5 then r1 1#5 else if k = 19#5 then r1 2#5
       else if k = 29#5 then sp - 48#64 else r1 k) := by
    intro k h1 h2
    have ne : ∀ j : BitVec 5, j.toNat < 19 ∨ 30 ≤ j.toNat → k ≠ j := fun j hj e => by subst e; omega
    rw [R1.kept k h1 h2]
    simp [mkS, upd, ne 30#5 (by decide), ne 2#5 (by decide), ne 1#5 (by decide)]
  have k2 : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → f2.regs.regs k =
      (if k = 21#5 then r1 0#5 else if k = 20#5 then r1 1#5 else if k = 19#5 then r1 2#5
       else if k = 29#5 then sp - 48#64 else r2 k) := by
    intro k h1 h2
    have ne : ∀ j : BitVec 5, j.toNat < 19 ∨ 30 ≤ j.toNat → k ≠ j := fun j hj e => by subst e; omega
    rw [R2.kept k h1 h2]
    simp [mkS, upd, ne 30#5 (by decide), ne 2#5 (by decide), ne 1#5 (by decide)]
  have t119 : f1.regs.regs 19#5 = r1 2#5 := by simpa using k1 19#5 (by decide) (by decide)
  have t120 : f1.regs.regs 20#5 = r1 1#5 := by simpa using k1 20#5 (by decide) (by decide)
  have t121 : f1.regs.regs 21#5 = r1 0#5 := by simpa using k1 21#5 (by decide) (by decide)
  have t219 : f2.regs.regs 19#5 = r1 2#5 := by simpa using k2 19#5 (by decide) (by decide)
  have t220 : f2.regs.regs 20#5 = r1 1#5 := by simpa using k2 20#5 (by decide) (by decide)
  have t221 : f2.regs.regs 21#5 = r1 0#5 := by simpa using k2 21#5 (by decide) (by decide)
  have khi1 : ∀ k : BitVec 5, 22 ≤ k.toNat → k.toNat < 29 → f1.regs.regs k = r1 k := by
    intro k h1 h2
    have ne : ∀ j : BitVec 5, j.toNat < 22 ∨ 29 ≤ j.toNat → k ≠ j := fun j hj e => by subst e; omega
    rw [k1 k (by omega) (by omega), if_neg (ne _ (by decide)), if_neg (ne _ (by decide)),
      if_neg (ne _ (by decide)), if_neg (ne _ (by decide))]
  have khi2 : ∀ k : BitVec 5, 22 ≤ k.toNat → k.toNat < 29 → f2.regs.regs k = r2 k := by
    intro k h1 h2
    have ne : ∀ j : BitVec 5, j.toNat < 22 ∨ 29 ≤ j.toNat → k ≠ j := fun j hj e => by subst e; omega
    rw [k2 k (by omega) (by omega), if_neg (ne _ (by decide)), if_neg (ne _ (by decide)),
      if_neg (ne _ (by decide)), if_neg (ne _ (by decide))]
  rw [← mkS_self f1, ← mkS_self f2, p1, p2, s1, s2]
  generalize f1.regs.regs = u1 at t119 t120 t121 khi1 ⊢
  generalize f2.regs.regs = u2 at t219 t220 t221 khi2 ⊢
  generalize f1.mem = q1 at D1 G1 ⊢
  generalize f2.mem = q2 at D2 G2 ⊢
  generalize f1.pstate = qs1
  generalize f2.pstate = qs2
  generalize f1.vregs.regs = z1
  generalize f2.vregs.regs = z2
  obtain ⟨b10, b11, b12, b13, b14, bs1, hbs1, Z1, M1', B1'⟩ := D1
  obtain ⟨b20, b21, b22, b23, b24, bs2, hbs2, Z2, M2', B2'⟩ := D2
  -- cmp x19, #0x10
  refine rstepS hc g1r g2r hP G1 G2 s_CRYPTO_gcm128_tag 11 0xf8d0 0xf100427f#32
    (.addSubImm .W64 .SUBS .xzr (.gpr 19#5) 0x010#12 false) (by rfl) (by decide)
    (by decide +kernel) (by rfl) rfl ?_
  rw [ex_cmp_imm 19#5 (by decide), ex_cmp_imm 19#5 (by decide), pc4, t119, t219]
  -- add x1, x21, #0x40
  refine rstepS hc g1r g2r hP G1 G2 s_CRYPTO_gcm128_tag 12 0xf8d4 0x910102a1#32
    (.addSubImm .W64 .ADD (.gpr 1#5) (.gpr 21#5) 0x040#12 false) (by rfl) (by decide)
    (by decide +kernel) (by rfl) rfl ?_
  rw [ex_add_imm 1#5 21#5 (by decide) (by decide), ex_add_imm 1#5 21#5 (by decide) (by decide),
    pc4, t121, t221]
  -- ldr x21, [sp, #0x20]
  refine rstepS hc g1r g2r hP G1 G2 s_CRYPTO_gcm128_tag 13 0xf8d8 0xf94013f5#32
    (.ldr .W64 .X64 false (.gpr 21#5) (.Offset .sp 0x20#64)) (by rfl) (by decide)
    (by decide +kernel) (by rfl) rfl ?_
  rw [ex_ldr64_sp 21#5 (by decide) _ hal' (by rw [e20']; exact b14.2),
    ex_ldr64_sp 21#5 (by decide) _ hal' (by rw [e20']; exact b24.2), pc4, e20', b14.1, b24.1]
  -- mov x0, x20
  refine rstepS hc g1r g2r hP G1 G2 s_CRYPTO_gcm128_tag 14 0xf8dc 0xaa1403e0#32
    (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 20#5) .LSL 0) (by rfl) (by decide)
    (by decide +kernel) (by rfl) rfl ?_
  rw [ex_mov 0#5 20#5 (by decide) (by decide), ex_mov 0#5 20#5 (by decide) (by decide), pc4]
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, t120, t220]
  -- mov x2, #0x10
  refine rstepS hc g1r g2r hP G1 G2 s_CRYPTO_gcm128_tag 15 0xf8e0 0xd2800202#32
    (.moveWide .W64 .MOVZ (.gpr 2#5) 0x0010#16 0) (by rfl) (by decide) (by decide +kernel)
    (by rfl) rfl ?_
  rw [ex_movz64 2#5 (by decide), ex_movz64 2#5 (by decide), pc4]
  -- csel x2, x19, x2, ls
  refine rstepS hc g1r g2r hP G1 G2 s_CRYPTO_gcm128_tag 16 0xf8e4 0x9a829262#32
    (.condSelect .W64 .CSEL (.gpr 2#5) (.gpr 19#5) (.gpr 2#5) .LS) (by rfl) (by decide)
    (by decide +kernel) (by rfl) rfl ?_
  rw [ex_csel _ _ _ _ (by decide) (by decide) (by decide),
    ex_csel _ _ _ _ (by decide) (by decide) (by decide), pc4]
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, t119, t219, csel_min]
  -- ldp x19, x20, [sp, #0x10]
  refine rstepS hc g1r g2r hP G1 G2 s_CRYPTO_gcm128_tag 17 0xf8e8 0xa94153f3#32
    (.ldp .W64 false (.gpr 19#5) (.gpr 20#5) (.Offset .sp 0x10#64)) (by rfl) (by decide)
    (by decide +kernel) (by rfl) rfl ?_
  rw [ex_ldp64_sp 19#5 20#5 (by decide) (by decide) _ hal' (by rw [e10']; exact b12.2)
      (by rw [e10', e18]; exact b13.2),
    ex_ldp64_sp 19#5 20#5 (by decide) (by decide) _ hal' (by rw [e10']; exact b22.2)
      (by rw [e10', e18]; exact b23.2), pc4, e10', e18, b12.1, b13.1, b22.1, b23.1]
  -- ldp x29, x30, [sp], #0x30
  refine rstepS hc g1r g2r hP G1 G2 s_CRYPTO_gcm128_tag 18 0xf8ec 0xa8c37bfd#32
    (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 0x30#64)) (by rfl) (by decide)
    (by decide +kernel) (by rfl) rfl ?_
  rw [ex_ldp64_post_sp 29#5 30#5 (by decide) (by decide) _ hal' b10.2
      (by rw [e8]; exact b11.2),
    ex_ldp64_post_sp 29#5 30#5 (by decide) (by decide) _ hal' b20.2
      (by rw [e8]; exact b21.2), pc4, e8, b10.1, b11.1, b20.1, b21.1,
    show sp - 48#64 + 0x30#64 = sp by bv_omega]
  -- autiasp
  refine rstepS hc g1r g2r hP G1 G2 s_CRYPTO_gcm128_tag 19 0xf8f0 0xd50323bf#32
    (.hint 0x1d#7) (by rfl) (by decide) (by decide +kernel) (by rfl) rfl ?_
  rw [ex_hint, ex_hint, pc4]
  -- b memcpy
  have hrelm : T.relocAt? 0xf8f4 =
      some { off := 0xf8f4, kind := .jump26, sym := "memcpy" } := by decide +kernel
  have htgtm : T.target pl { off := 0xf8f4, kind := .jump26, sym := "memcpy" } = pl.ρ "memcpy" :=
    target_extern rfl rfl (by decide +kernel)
  have fm : ∀ m : Memory, (P pl ex).CodeLoaded m → (P pl ex).fetchMem m
      (pl.base + BitVec.ofNat 64 0xf8f4) = some (.b (T.target pl
        { off := 0xf8f4, kind := .jump26, sym := "memcpy" } -
        (pl.base + BitVec.ofNat 64 0xf8f4))) := fun m h =>
    fetch_b hP h hrelm rfl (by decide +kernel)
      (wordAt_of_slice s_CRYPTO_gcm128_tag 20 (by decide))
  refine rstep hc g1r g2r (fm _ G1) (fm _ G2) rfl ?_
  rw [ex_b, ex_b, htgtm, add_sub_self']
  have hmem : "memcpy" ∈ opensslDebianAesGcmCtText.externs := by decide +kernel
  have hs : HookSat ex "memcpy" VerifiedLibraries.Musl.cryptoMemcpySpec := (memcpyOk hEnv).1
  have hbl : bs2.length = bs1.length := by rw [hbs1, hbs2]
  have pre : ∀ (c : State) (bs : List (BitVec 8)) (m : Memory) (R : SepProp),
      c.sp = sp → c.readReg64 .x0 = r1 1#5 → c.readReg64 .x1 = r1 0#5 + 64#64 →
      c.readReg64 .x2 = BitVec.ofNat 64 (min (r1 2#5).toNat 16) →
      bs.length = min (r1 2#5).toNat 16 →
      (m ⊨ (memRegion (r1 1#5) (min (r1 2#5).toNat 16) ∗ ((r1 0#5 + 64#64) ↦ₛ bs) ∗
        memRegion (sp - 4096#64) 4096) ∗ R) →
      m ⊨ VerifiedLibraries.Musl.cryptoMemcpySpec.pre (r1 1#5, r1 0#5 + 64#64, bs) c ∗ R := by
    intro c bs m R hs h0 h1 h2 hl h
    simp only [VerifiedLibraries.Musl.cryptoMemcpySpec, VerifiedLibraries.Musl.cExtern,
      ProofLib.stackAt, VerifiedLibraries.Musl.externStack, sepConj_assoc]
    rw [sat_pure_sep]
    refine ⟨⟨h0, h1, by rw [h2, hl]⟩, ?_⟩
    rw [hs, hl]
    exact Satisfies.of_eq h (by simp only [sepConj_assoc])
  have al : sp &&& 0b1111#64 = 0#64 := hal
  refine oe_extern hEnv "memcpy" hmem hs hc rfl rfl g1r g2r rfl
    (by simpa [State.spAligned] using al) (by simpa [State.spAligned] using al)
    (argsEq3 (by simp [mkS, upd]) (by simp [mkS, upd]) (by simp [mkS, upd]))
    (r1 1#5, r1 0#5 + 64#64, bs1) (r1 1#5, r1 0#5 + 64#64, bs2) Z1 Z2
    (pre _ bs1 _ Z1 rfl (by simp [mkS_readGpr, upd]) (by simp [mkS_readGpr, upd])
      (by simp [mkS_readGpr, upd]) hbs1 M1')
    (pre _ bs2 _ Z2 rfl (by simp [mkS_readGpr, upd]) (by simp [mkS_readGpr, upd])
      (by simp [mkS_readGpr, upd]) hbs2 M2') ?_
  intro f hf O1 O2
  have E1 := extern_ret hs hf (by
      rw [mkS_pc, hook_extern (linkOk hEnv) "memcpy" hmem, hf]) (fun _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (by simpa using g1r)
    (pre _ bs1 _ Z1 rfl (by simp [mkS_readGpr, upd]) (by simp [mkS_readGpr, upd])
      (by simp [mkS_readGpr, upd]) hbs1 M1') (by simpa [State.spAligned] using al)
    (by simpa using G1) O1
  have E2 := extern_ret hs hf (by
      rw [mkS_pc, hook_extern (linkOk hEnv) "memcpy" hmem, hf]) (fun _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (by simpa using g2r)
    (pre _ bs2 _ Z2 rfl (by simp [mkS_readGpr, upd]) (by simp [mkS_readGpr, upd])
      (by simp [mkS_readGpr, upd]) hbs2 M2') (by simpa [State.spAligned] using al)
    (by simpa using G2) O2
  obtain ⟨q1pc, q1sp, q1run, q1code, q1kept, q1post⟩ := E1
  obtain ⟨q2pc, q2sp, q2run, q2code, q2kept, q2post⟩ := E2
  have post : ∀ (c d : State) (bs : List (BitVec 8)) (R : SepProp), c.sp = sp →
      bs.length = min (r1 2#5).toNat 16 →
      (d.mem ⊨ VerifiedLibraries.Musl.cryptoMemcpySpec.post (r1 1#5, r1 0#5 + 64#64, bs) c d ∗ R) →
      d.mem ⊨ ((r1 1#5 ↦ₛ bs) ∗ ((r1 0#5 + 64#64) ↦ₛ bs) ∗ memRegion (sp - 4096#64) 4096) ∗ R := by
    intro c d bs R hs hl h
    simp only [VerifiedLibraries.Musl.cryptoMemcpySpec, VerifiedLibraries.Musl.cExtern,
      ProofLib.stackAt, VerifiedLibraries.Musl.externStack, sepConj_assoc] at h
    rw [sat_pure_sep] at h
    rw [hs] at h
    exact Satisfies.of_eq h.2 (by simp only [sepConj_assoc])
  have W1 := B1' _ (post _ _ bs1 Z1 rfl hbs1 q1post)
  have W2 := B2' _ (post _ _ bs2 Z2 rfl hbs2 q2post)
  have kept : ∀ (c : State) (r u : BitVec 5 → BitVec 64), c.regs.regs = r →
      (∀ k : BitVec 5, 22 ≤ k.toNat → k.toNat < 29 → u k = r k) →
      ∀ (g : BitVec 5 → BitVec 64) (k : BitVec 5), 19 ≤ k.toNat → k.toNat < 30 →
        (∀ j : BitVec 5, 22 ≤ j.toNat → j.toNat < 29 → g j = u j) → g 19#5 = r 19#5 →
        g 20#5 = r 20#5 → g 21#5 = r 21#5 → g 29#5 = r 29#5 →
        g k = c.regs.regs k := by
    intro c r u hcr hu g k h1 h2 hg h19 h20 h21 h29
    rw [hcr]
    by_cases h : 22 ≤ k.toNat ∧ k.toNat < 29
    · rw [hg k h.1 h.2, hu k h.1 h.2]
    · have hk : k = BitVec.ofNat 5 k.toNat := by simp
      generalize hj : k.toNat = j at hk h1 h2 h
      subst hk
      have : j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 29 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> assumption
  have lkeep : ∀ j : BitVec 5, 22 ≤ j.toNat → j.toNat < 29 →
      j ≠ 0#5 ∧ j ≠ 1#5 ∧ j ≠ 2#5 ∧ j ≠ 19#5 ∧ j ≠ 20#5 ∧ j ≠ 21#5 ∧ j ≠ 29#5 ∧ j ≠ 30#5 := by
    intro j h1 h2
    have ne : ∀ i : BitVec 5, i.toNat < 22 ∨ 29 ≤ i.toNat → j ≠ i := fun i hi e => by subst e; omega
    exact ⟨ne _ (by decide), ne _ (by decide), ne _ (by decide), ne _ (by decide),
      ne _ (by decide), ne _ (by decide), ne _ (by decide), ne _ (by decide)⟩
  refine hk _ _ ⟨?_, q1sp.trans hspp.symm, q1run, q1code, ?_⟩
    ⟨?_, q2sp.trans (hspp.symm.trans hsp), q2run, q2code, ?_⟩
    ⟨cb1', cb2', bs1, bs2, hcpub', hbs1.trans hn1.symm, hbs2.trans hn2.symm, ?_, ?_⟩
  · rw [q1pc]; simp [mkS, upd, hr1]
  · intro k h1 h2
    rw [q1kept k h1 h2]
    refine kept c1 r1 u1 hr1 khi1 _ k h1 h2 (fun j j1 j2 => ?_) (by simp [mkS, upd])
      (by simp [mkS, upd]) (by simp [mkS, upd]) (by simp [mkS, upd])
    obtain ⟨n0, n1', n2', n19, n20, n21, n29, n30⟩ := lkeep j j1 j2
    simp [mkS, upd, n0, n1', n2', n19, n20, n21, n29, n30]
  · rw [q2pc]; simp [mkS, upd, hr2]
  · intro k h1 h2
    rw [q2kept k h1 h2]
    refine kept c2 r2 u2 hr2 khi2 _ k h1 h2 (fun j j1 j2 => ?_) (by simp [mkS, upd])
      (by simp [mkS, upd]) (by simp [mkS, upd]) (by simp [mkS, upd])
    obtain ⟨n0, n1', n2', n19, n20, n21, n29, n30⟩ := lkeep j j1 j2
    simp [mkS, upd, n0, n1', n2', n19, n20, n21, n29, n30]
  · unfold Returns
    rw [region_frame c1 4224 rfl (by omega) (by omega), e10, e11, hr1, hspp]
    exact W1
  · unfold Returns
    rw [region_frame c2 4224 rfl (by omega) (by omega), e20, e21, hr2, ← hsp, hspp, a0, a1]
    exact W2

end AesGcmCtGcm.Tag

open AesGcmDebianCt in
theorem AesGcmCtGcm.Tag.tag_proof :
    ctPublicCallOk "CRYPTO_gcm128_tag" 3 gcmTagPre gcmTagPub gcmTagPost :=
  AesGcmCtFw.publicCallOk_intro 0xf8a4
    (by unfold lib opensslDebianAesGcmCtLib; decide +kernel) (by decide +kernel)
    fun _ _ hE => AesGcmCtGcm.Tag.tag_call hE
end

open AesGcmDebianCt in
theorem solution :
    ctPublicCallOk "CRYPTO_gcm128_tag" 3 gcmTagPre gcmTagPub
      gcmTagPost :=
  AesGcmCtGcm.Tag.tag_proof
