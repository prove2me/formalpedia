-- Prove2me | solution 1 for AesGcmDebian.publicOk_unroll8_eor3_aes_gcm_dec_256_kernel
-- status  : ACCEPTED   (disprove)
-- author  : @dbenbenn
-- created : 2026-11-28T22:53:04.186439+00:00
-- url     : https://prove2.me/submissions/991734c4-1570-448f-848a-51b26407aa66

import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Mathlib.Tactic.IntervalCases
import Definitions.hex_51.hex_35.Def_Musl_ExternHooks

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

theorem GhostValid.of_phys {h : Heap}
    (ha : h.auth = fun _ _ => none := by rfl)
    (hf : h.frag = fun _ _ => none := by rfl) :
    h.GhostValid :=
  ⟨0, fun γ _ k => ⟨congrFun (congrFun ha γ) k, congrFun (congrFun hf γ) k⟩⟩

theorem GhostValid.union {h₁ h₂ : Heap}
    (hv1 : h₁.GhostValid) (hv2 : h₂.GhostValid) :
    (h₁.union h₂).GhostValid := by
  rcases hv1 with ⟨b1, hb1⟩
  rcases hv2 with ⟨b2, hb2⟩
  refine ⟨max b1 b2, fun γ hγ k => ?_⟩
  have ⟨ha1, hf1⟩ := hb1 γ (Nat.le_trans (Nat.le_max_left b1 b2) hγ) k
  have ⟨ha2, hf2⟩ := hb2 γ (Nat.le_trans (Nat.le_max_right b1 b2) hγ) k
  dsimp [Heap.union]
  rw [ha1, ha2, hf1, hf2]
  exact ⟨rfl, rfl⟩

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

theorem Matches.of_phys {h : Heap} {m : Memory}
    (ha : h.auth = fun _ _ => none := by rfl)
    (hf : h.frag = fun _ _ => none := by rfl)
    (hp : ∀ a c, h.phys a = some c →
      match c with
      | .rw b => m.read8 a = b ∧ m.perm a = some Perm.rw ∧ m.isLazyFree a = false
      | .ro b => m.read8 a = b ∧ (m.perm a).r = true ∧ m.isLazyFree a = false
      | .protNone b => m.read8 a = b ∧ m.perm a = some Perm.protNone ∧ m.isLazyFree a = false
      | .lazy => m.perm a = some Perm.rw
      | .protNoneLazy => m.perm a = some Perm.protNone)
    (hm : h.mapped = fun _ => false := by rfl) :
    h.Matches m :=
  ⟨hp, GhostValid.of_phys ha hf, fun a hmap => by rw [congrFun hm a] at hmap; contradiction⟩

theorem Matches.empty (m : Memory) : Heap.empty.Matches m :=
  Matches.of_phys rfl rfl (fun _ _ h => by contradiction)

theorem Matches.union {h₁ h₂ : Heap} {m : Memory}
    (hm1 : h₁.Matches m) (hm2 : h₂.Matches m) :
    (h₁.union h₂).Matches m := by
  refine ⟨fun a c h => ?_, GhostValid.union hm1.2.1 hm2.2.1, fun a h => ?_⟩
  · dsimp [Heap.union] at h
    cases h1 : h₁.phys a with
    | none =>
      rw [h1] at h
      exact hm2.1 a c h
    | some c' =>
      rw [h1] at h; cases h
      exact hm1.1 a c h1
  · dsimp [Heap.union] at h
    cases h1 : h₁.mapped a with
    | false =>
      rw [h1, Bool.false_or] at h
      exact hm2.2.2 a h
    | true =>
      exact hm1.2.2 a h1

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

theorem pointsToBytes_nil (a : BitVec 64) : (a ↦ₛ ([] : List (BitVec 8))) = emp := rfl

namespace Heap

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

theorem perm_write8' (m : Memory) (x y : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).perm y = m.perm y := by
  by_cases h : y = x
  · subst h; simp only [write8, perm, rawPerm, if_true]
    cases hc : m.cells y with
    | none => rfl
    | some c => obtain ⟨p, b⟩ := c; cases p <;> rfl
  · simp [write8, perm, h]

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

/-! ## Splitting byte slices -/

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

namespace AesGcmFw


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

end AesGcmFw
end

section
/-! # The placed program: environment, hooks, and instruction fetch through code slices

`P pl ex` is `opensslDebianAesGcmLib.program pl ex`. No hook has its entry point inside the text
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

namespace AesGcmKdecDis

open Arm64 Arm64.Obj AesGcmDebian

abbrev P (pl : Placement) (ex : String → Option (State → State)) : Program :=
  opensslDebianAesGcmLib.program pl ex

theorem lib_text : opensslDebianAesGcmLib.text = opensslDebianAesGcmText := by
  unfold opensslDebianAesGcmLib; rfl

theorem text_code : opensslDebianAesGcmText.code = opensslDebianAesGcmPlacedCode := by
  unfold opensslDebianAesGcmText; rfl

theorem code_length : opensslDebianAesGcmPlacedCode.length = 66656 := by decide +kernel

theorem text_length : opensslDebianAesGcmLib.text.code.length = 66656 := by
  rw [lib_text, text_code, code_length]

theorem text_align : opensslDebianAesGcmText.align = 32 := by unfold opensslDebianAesGcmText; rfl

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
    (opensslDebianAesGcmLib.text.patched pl).length = 66656 := by
  rw [patched_length_gen, text_length]

theorem prog_code (pl : Placement) (ex : String → Option (State → State)) :
    (P pl ex).code = opensslDebianAesGcmLib.text.patched pl := by
  rw [P, PlacedLib.program]

theorem prog_base (pl : Placement) (ex : String → Option (State → State)) :
    (P pl ex).base = pl.base := by
  rw [P, PlacedLib.program]

/-! ## The environment -/

theorem textPlaceable {pl : Placement} (hP : opensslDebianAesGcmLib.Placeable pl) :
    opensslDebianAesGcmText.Placeable pl := lib_text ▸ hP.text

theorem base_mod4 {pl : Placement} (hP : opensslDebianAesGcmLib.Placeable pl) :
    pl.base.toNat % 4 = 0 := by
  have := (textPlaceable hP).base_aligned
  rw [text_align] at this; omega

theorem base_nowrap {pl : Placement} (hP : opensslDebianAesGcmLib.Placeable pl) :
    pl.base.toNat + 66656 ≤ 2 ^ 64 := by
  have := (textPlaceable hP).no_wrap
  rwa [text_code, code_length] at this

/-! ## Hooks -/

theorem stub_far {pl : Placement} (hP : opensslDebianAesGcmLib.Placeable pl) (e : String)
    (he : e ∈ opensslDebianAesGcmText.externs) : 66656 ≤ (pl.ρ e - pl.base).toNat := by
  have := ((textPlaceable hP).externs_ok e he).2
  rwa [text_code, code_length] at this

theorem prog_externAt (pl : Placement) (ex : String → Option (State → State)) (a : BitVec 64) :
    (P pl ex).externAt? a =
      ((opensslDebianAesGcmText.externs.map fun e' => (e', (pl.ρ e' - pl.base).toNat)).findSome?
        (fun (n, o) => if o == (a - pl.base).toNat then ex n else none)).or
      (opensslDebianAesGcmText.symbols.findSome?
        (fun (n, o) => if o == (a - pl.base).toNat then (none : Option (State → State)) else none)) := by
  simp only [Program.externAt?, Program.hookAtOff?, P, PlacedLib.program, lib_text]

theorem findSome_none {α β : Type} (L : List α) (f : α → Option β) (h : ∀ x ∈ L, f x = none) :
    L.findSome? f = none := by
  rw [List.findSome?_eq_none_iff]; exact h

/-- No hook has its entry point inside the text block. -/
theorem hook_none_in {pl : Placement} (hP : opensslDebianAesGcmLib.Placeable pl)
    (ex : String → Option (State → State)) {off : Nat} (hoff : off < 66656) :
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

theorem pc_add (b : BitVec 64) (k j : Nat) :
    b + BitVec.ofNat 64 k + BitVec.ofNat 64 j = b + BitVec.ofNat 64 (k + j) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-- Byte `k < 4` of the word at aligned offset `off` of the placed code. -/
theorem read8_code {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) {off k : Nat}
    (hal : off % 4 = 0) (hlen : off + 4 ≤ 66656) (hk : k < 4) :
    m.read8 (pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) =
      (opensslDebianAesGcmLib.text.patchedWord pl off).extractLsb' (8 * k) 8 ∧
    m.perm (pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) = some Perm.rx := by
  have hl : (P pl ex).code.length = 66656 := by rw [prog_code]; exact patched_length pl
  have h := codeLoaded_cell hCL (off + k) (by omega)
  have ha : pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k =
      (P pl ex).base + BitVec.ofNat 64 (off + k) := by
    rw [prog_base, pc_add]
  rw [ha]
  refine ⟨?_, h.2⟩
  rw [h.1]
  have ht := take4_drop_patched (blk := opensslDebianAesGcmLib.text) (pl := pl) hal
    (by rw [text_length]; exact hlen)
  have e1 : (P pl ex).code[off + k]'(by omega) =
      (((opensslDebianAesGcmLib.text.patched pl).drop off).take 4)[k]'(by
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
    (hP : opensslDebianAesGcmLib.Placeable pl)
    (hCL : (P pl ex).CodeLoaded m) {off : Nat} (hal : off % 4 = 0) (hlen : off + 4 ≤ 66656) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      decode (opensslDebianAesGcmText.patchedWord pl off) := by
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
  simp only [Program.fetchMem, hook_none_in hP ex (show off < 66656 by omega), Option.isSome_none,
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
    (h : opensslDebianAesGcmText.relocAt? off = none) :
    opensslDebianAesGcmText.patchedWord pl off = opensslDebianAesGcmText.wordAt off := by
  simp [CodeBlock.patchedWord, h]

/-! ## Code slices -/

/-- The bytes of the code at offset `F` are the little-endian words `W`. Prove it once per
function (or per segment) by `unfold Slice; decide +kernel`. -/
def Slice (F : Nat) (W : List (BitVec 32)) : Prop :=
  (opensslDebianAesGcmPlacedCode.drop F).take (4 * W.length) = W.flatMap bytesOfWordLE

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
    (hi : i < W.length) : opensslDebianAesGcmText.wordAt (F + 4 * i) = W[i] := by
  unfold CodeBlock.wordAt
  rw [text_code]
  exact wordOfBytesLE_flatMap W i hi _ F S

/-- Fetch of the unrelocated instruction `i` of a slice, at offset `off = F + 4 i`. -/
theorem fetch_slice {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m)
    {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (i off : Nat) {w : BitVec 32} {ins : Instr}
    (hw : W[i]? = some w) (hoff : off = F + 4 * i ∧ off % 4 = 0 ∧ off + 4 ≤ 66656)
    (hr : opensslDebianAesGcmText.relocAt? off = none) (hd : decode w = some ins) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some ins := by
  obtain ⟨hi, hw'⟩ := List.getElem?_eq_some_iff.mp hw
  rw [fetch_word hP hCL hoff.2.1 hoff.2.2, patchedWord_plain pl hr, hoff.1,
    wordAt_of_slice S i hi, hw', hd]

/-- No relocation lies in `[F, F + len)`: then `relocAt?` is `none` there. -/
theorem relocAt_none_of_range {F len off : Nat}
    (h : (opensslDebianAesGcmText.relocs.all fun r => decide (r.off < F ∨ F + len ≤ r.off)) = true)
    (h1 : F ≤ off) (h2 : off < F + len) : opensslDebianAesGcmText.relocAt? off = none := by
  unfold CodeBlock.relocAt?
  rw [List.find?_eq_none]
  intro r hr
  have := of_decide_eq_true (List.all_eq_true.mp h r hr)
  simp only [beq_iff_eq]; omega

/-! ## Function addresses -/

theorem fnAddr_of {pl : Placement} {name : String} {off : Nat}
    (h : lookup name opensslDebianAesGcmText.symbols = some off) :
    opensslDebianAesGcmLib.fnAddr pl name = pl.base + BitVec.ofNat 64 off := by
  simp only [PlacedLib.fnAddr, lib_text, h, Option.getD_some]

end AesGcmKdecDis
end

section
/-! # One lemma per integer instruction shape, on abstract states `mkS` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmFw

open Arm64 Arm64.Obj

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

end exec

/-! ## Flags of `cmp` -/

end AesGcmFw
end

section
/-! # Machinery for the disproofs of the decrypt kernel contracts

The block executor's `eff`/`Ok`/`Good` and `Mono` are from the encrypt batch (q487,
`Solutions/AesGcmDebianKenc/Run.lean`). The rest: a safety predicate along the (deterministic) run,
and one lemma per kind of instruction. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmKdecDis

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian

def stepBytes (sz : SimdMemSize) : BitVec 64 :=
  match sz with | .B8 => 1#64 | .H16 => 2#64 | .S32 => 4#64 | .D64 => 8#64 | .Q128 => 16#64

def wbk (s : State) (wb : Option (Reg × BitVec 64)) : State :=
  match wb with | some (base, newBase) => s.writeReg64 base newBase | none => s

/-- The successful branch of a memory instruction; any other instruction runs as it is. -/
def eff (i : Instr) (s : State) : State :=
  match i with
  | .ldpSimd sz vt1 vt2 addr =>
    (((wbk s (evalAddrMode s addr).2).writeVReg128 vt1
      (s.mem.readSimdSized sz (evalAddrMode s addr).1)).writeVReg128 vt2
      (s.mem.readSimdSized sz ((evalAddrMode s addr).1 + stepBytes sz))).advancePC
  | .stpSimd sz vt1 vt2 addr =>
    (wbk (s.setMem ((s.mem.writeSimdSized sz (evalAddrMode s addr).1 (s.readVReg128 vt1)).writeSimdSized sz
      ((evalAddrMode s addr).1 + stepBytes sz) (s.readVReg128 vt2))) (evalAddrMode s addr).2).advancePC
  | .ldrSimd sz vt addr =>
    ((wbk s (evalAddrMode s addr).2).writeVReg128 vt
      (s.mem.readSimdSized sz (evalAddrMode s addr).1)).advancePC
  | .strSimd sz vt addr =>
    (wbk (s.setMem (s.mem.writeSimdSized sz (evalAddrMode s addr).1 (s.readVReg128 vt)))
      (evalAddrMode s addr).2).advancePC
  | .simdLdSt1Multi isLoad q _ nregs rn postIdx rm vt =>
    let sz := SimdMemSize.ofQ q
    let ea := s.readReg64 rn
    let total := nregs * sz.bytes
    let finish (s' : State) : State :=
      if postIdx then
        let inc := if rm == 31#5 then BitVec.ofNat 64 total else s.readReg64 (Reg.fromZRBits rm)
        (s'.writeReg64 rn (ea + inc)).advancePC
      else s'.advancePC
    if isLoad then finish (simdLoadRegs sz s.mem nregs vt ea s)
    else finish (s.setMem (simdStoreRegs sz s.readVReg128 nregs vt ea s.mem))
  | i => execInstWithSvc id i s

/-- The accesses of `i` in `s` are permitted. -/
def Ok (i : Instr) (s : State) : Prop :=
  match i with
  | .ldpSimd sz _ _ addr =>
    checkAddrSPAligned s addr = true ∧ s.mem.canRead (evalAddrMode s addr).1 sz.bytes = true ∧
      s.mem.canRead ((evalAddrMode s addr).1 + stepBytes sz) sz.bytes = true
  | .stpSimd sz _ _ addr =>
    checkAddrSPAligned s addr = true ∧ s.mem.canWrite (evalAddrMode s addr).1 sz.bytes = true ∧
      s.mem.canWrite ((evalAddrMode s addr).1 + stepBytes sz) sz.bytes = true
  | .ldrSimd sz _ addr =>
    checkAddrSPAligned s addr = true ∧ s.mem.canRead (evalAddrMode s addr).1 sz.bytes = true
  | .strSimd sz _ addr =>
    checkAddrSPAligned s addr = true ∧ s.mem.canWrite (evalAddrMode s addr).1 sz.bytes = true
  | .simdLdSt1Multi isLoad q _ nregs rn _ _ _ =>
    checkRegSPAligned s rn = true ∧
      (if isLoad then s.mem.canRead (s.readReg64 rn) (nregs * (SimdMemSize.ofQ q).bytes)
       else s.mem.canWrite (s.readReg64 rn) (nregs * (SimdMemSize.ofQ q).bytes)) = true
  | _ => True

/-- What every instruction of a block satisfies. -/
def Good (i : Instr) : Prop :=
  ∀ (svc : State → State) (s : State), Ok i s →
    execInstWithSvc svc i s = eff i s ∧ (eff i s).status = s.status ∧ (eff i s).pc = s.pc + 4#64

@[simp] theorem wbk_status (s : State) (wb : Option (Reg × BitVec 64)) : (wbk s wb).status = s.status := by
  rcases wb with _ | ⟨r, x⟩
  · rfl
  · cases r <;> simp only [wbk, State.writeReg64] <;> (try split) <;> rfl

@[simp] theorem wbk_pc (s : State) (wb : Option (Reg × BitVec 64)) : (wbk s wb).pc = s.pc := by
  rcases wb with _ | ⟨r, x⟩
  · rfl
  · cases r <;> simp only [wbk, State.writeReg64] <;> (try split) <;> rfl

theorem good_ldr (sz : SimdMemSize) (vt : BitVec 5) (addr : AddrMode) : Good (.ldrSimd sz vt addr) := by
  intro svc s ⟨h1, h2⟩
  refine ⟨?_, ?_, ?_⟩
  · simp [execInstWithSvc, eff, h1, h2, wbk] <;> rfl
  · show (wbk s _).status = _; simp
  · show (wbk s _).pc + 4#64 = _; simp

theorem good_str (sz : SimdMemSize) (vt : BitVec 5) (addr : AddrMode) : Good (.strSimd sz vt addr) := by
  intro svc s ⟨h1, h2⟩
  refine ⟨?_, ?_, ?_⟩
  · simp [execInstWithSvc, eff, h1, h2, wbk] <;> rfl
  · show (wbk (s.setMem _) _).status = _; rw [wbk_status]; rfl
  · show (wbk (s.setMem _) _).pc + 4#64 = _; rw [wbk_pc]; rfl

theorem good_ldp (sz : SimdMemSize) (a b : BitVec 5) (addr : AddrMode) : Good (.ldpSimd sz a b addr) := by
  intro svc s ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩
  · cases sz <;> simp only [stepBytes, SimdMemSize.bytes] at h2 h3 <;>
      simp [execInstWithSvc, eff, stepBytes, SimdMemSize.bytes, h1, h2, h3, wbk] <;> rfl
  · show (wbk s _).status = _; simp
  · show (wbk s _).pc + 4#64 = _; simp

theorem good_stp (sz : SimdMemSize) (a b : BitVec 5) (addr : AddrMode) : Good (.stpSimd sz a b addr) := by
  intro svc s ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩
  · cases sz <;> simp only [stepBytes, SimdMemSize.bytes] at h2 h3 <;>
      simp [execInstWithSvc, eff, stepBytes, SimdMemSize.bytes, h1, h2, h3, wbk] <;> rfl
  · show (wbk (s.setMem _) _).status = _; rw [wbk_status]; rfl
  · show (wbk (s.setMem _) _).pc + 4#64 = _; rw [wbk_pc]; rfl

theorem simdLoadRegs_status_pc (sz : SimdMemSize) (m : Memory) :
    ∀ (n : Nat) (vt : BitVec 5) (ea : BitVec 64) (s : State),
      (simdLoadRegs sz m n vt ea s).status = s.status ∧ (simdLoadRegs sz m n vt ea s).pc = s.pc
  | 0, _, _, _ => ⟨rfl, rfl⟩
  | n + 1, vt, ea, s => by
    rw [simdLoadRegs]
    have := simdLoadRegs_status_pc sz m n (vt + 1#5) (ea + BitVec.ofNat 64 sz.bytes)
      (s.writeVReg128 vt (m.readSimdSized sz ea))
    exact this

theorem writeReg64_status (s : State) (r : Reg) (x : BitVec 64) : (s.writeReg64 r x).status = s.status := by
  have := wbk_status s (some (r, x)); exact this
theorem writeReg64_pc (s : State) (r : Reg) (x : BitVec 64) : (s.writeReg64 r x).pc = s.pc := by
  have := wbk_pc s (some (r, x)); exact this

theorem good_multi (l q : Bool) (size : BitVec 2) (n : Nat) (rn : Reg) (post : Bool) (rm vt : BitVec 5) :
    Good (.simdLdSt1Multi l q size n rn post rm vt) := by
  intro svc s ⟨h1, h2⟩
  refine ⟨?_, ?_, ?_⟩
  · cases l <;> simp only [Bool.false_eq_true, if_false, if_true] at h2 <;>
      simp [execInstWithSvc, eff, h1, h2]
  · have hp := simdLoadRegs_status_pc (SimdMemSize.ofQ q) s.mem n vt (s.readReg64 rn) s
    cases l <;> cases post <;>
      simp only [eff, Bool.false_eq_true, if_false, if_true, State.advancePC, writeReg64_status, hp.1] <;> rfl
  · have hp := simdLoadRegs_status_pc (SimdMemSize.ofQ q) s.mem n vt (s.readReg64 rn) s
    cases l <;> cases post <;>
      simp only [eff, Bool.false_eq_true, if_false, if_true, State.advancePC, writeReg64_pc, hp.2] <;> rfl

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


/-! ## Stores change only the bytes written -/

theorem cells_write8_ne (m : Memory) {a b : BitVec 64} (v : BitVec 8) (h : b ≠ a) :
    (m.write8 a v).cells b = m.cells b := by
  unfold Memory.write8
  simp [h]

theorem cells_write64 (m : Memory) (a b : BitVec 64) (v : BitVec 64)
    (h : ∀ k < 8, b ≠ a + BitVec.ofNat 64 k) : (m.write64 a v).cells b = m.cells b := by
  have h0 := h 0 (by omega)
  unfold Memory.write64
  simp only []
  rw [cells_write8_ne _ _ (h 7 (by omega)), cells_write8_ne _ _ (h 6 (by omega)),
    cells_write8_ne _ _ (h 5 (by omega)), cells_write8_ne _ _ (h 4 (by omega)),
    cells_write8_ne _ _ (h 3 (by omega)), cells_write8_ne _ _ (h 2 (by omega)),
    cells_write8_ne _ _ (h 1 (by omega)), cells_write8_ne _ _ (h 0 (by omega))]

/-- The memory invariant: permissions of `m0` are kept, and only bytes in `W` differ from `m0`. -/
structure Inv (W : BitVec 64 → Prop) (m0 m : Memory) : Prop where
  mono : Mono m0 m
  frame : ∀ a, ¬ W a → m.cells a = m0.cells a

theorem Inv.refl (W : BitVec 64 → Prop) (m0 : Memory) : Inv W m0 m0 := ⟨Mono.refl _, fun _ _ => rfl⟩

theorem Inv.w64 {W : BitVec 64 → Prop} {m0 m : Memory} (h : Inv W m0 m) (a v : BitVec 64)
    (hw : ∀ k < 8, W (a + BitVec.ofNat 64 k)) : Inv W m0 (m.write64 a v) := by
  refine ⟨h.mono.trans (mono_write64 _ _ _), fun b hb => ?_⟩
  show (m.write64 a v).cells b = m0.cells b
  rw [cells_write64 _ _ _ _ (fun k hk (e : b = a + BitVec.ofNat 64 k) => hb (by rw [e]; exact hw k hk)), h.frame b hb]

theorem Inv.w128 {W : BitVec 64 → Prop} {m0 m : Memory} (h : Inv W m0 m) (a : BitVec 64)
    (v : BitVec 128) (hw : ∀ k < 16, W (a + BitVec.ofNat 64 k)) : Inv W m0 (m.write128 a v) := by
  unfold Memory.write128
  refine Inv.w64 (Inv.w64 h a _ (fun k hk => hw k (by omega))) _ _ (fun k hk => ?_)
  have := hw (8 + k) (by omega)
  rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this

/-! ## Safety along the run -/

/-- Every state reached from `s` that is running at `lr` satisfies the memory invariant. -/
def Safe (p : Program) (W : BitVec 64 → Prop) (m0 : Memory) (lr : BitVec 64) (s : State) : Prop :=
  ∀ sf, Steps p s sf → sf.status = .Running → sf.pc = lr → Inv W m0 sf.mem

theorem step_det {p : Program} {s s' : State} {i : Instr} (hf : p.fetchMem s.mem s.pc = some i)
    (h : Step p s s') : s' = p.evalInst i s := by
  have he : p.externAt? s.pc = none := by
    unfold Program.fetchMem at hf
    cases h : p.externAt? s.pc with
    | none => rfl
    | some f => rw [h] at hf; simp at hf
  cases h with
  | exec _ h2 => rw [hf] at h2; cases h2; rfl
  | halt_unmapped _ h2 _ => rw [hf] at h2; cases h2
  | externHook _ h2 _ => rw [he] at h2; cases h2
  | extern_fault _ h2 _ => rw [he] at h2; cases h2

theorem step_running {p : Program} {s s' : State} (h : Step p s s') : s.status = .Running := by
  cases h <;> assumption

theorem safe_step {p : Program} {W : BitVec 64 → Prop} {m0 : Memory} {lr : BitVec 64} {s : State}
    {i : Instr} (hI : Inv W m0 s.mem) (hf : p.fetchMem s.mem s.pc = some i)
    (h : Safe p W m0 lr (p.evalInst i s)) : Safe p W m0 lr s := by
  intro sf hst hr hpc
  cases hst with
  | refl => exact hI
  | step h1 h2 =>
    have := step_det hf h1
    subst this
    exact h sf h2 hr hpc

theorem safe_end {p : Program} {W : BitVec 64 → Prop} {m0 : Memory} {lr : BitVec 64} {s : State}
    (hI : Inv W m0 s.mem) (hf : p.fetchMem s.mem s.pc = none) (he : p.externAt? s.pc = none) :
    Safe p W m0 lr s := by
  intro sf hst hr _
  cases hst with
  | refl => exact hI
  | step h1 h2 =>
    cases h1 with
    | exec _ h3 => rw [hf] at h3; cases h3
    | halt_unmapped _ _ _ =>
      cases h2 with
      | refl => cases hr
      | step h4 _ => cases step_running h4
    | externHook _ h3 _ => rw [he] at h3; cases h3
    | extern_fault _ h3 _ => rw [he] at h3; cases h3

/-! ## The register side of a step, computed on a closed state -/

/-- The result of `i` on a state with the given registers (its memory and vector registers are
irrelevant to the other fields). -/
def core (i : Instr) (pc : BitVec 64) (r : BitVec 5 → BitVec 64) (sp : BitVec 64) (ps : PState) :
    State :=
  execInstWithSvc id i (mkS default pc r sp ps default (fun _ => 0#128))

/-! ## One lemma per kind of instruction -/

section
variable {p : Program} {W : BitVec 64 → Prop} {m0 : Memory} {lr : BitVec 64} {s0 : State}
  {pc pc' : BitVec 64} {r r' : BitVec 5 → BitVec 64} {sp sp' : BitVec 64} {ps ps' : PState}
  {m : Memory} {v : BitVec 5 → BitVec 128} {i : Instr}

/-- An instruction that does not touch memory. -/
theorem pure_step (hf : p.fetchMem m pc = some i)
    (h : ∀ svc, execInstWithSvc svc i (mkS s0 pc r sp ps m v) =
      mkS s0 (core i pc r sp ps).pc (core i pc r sp ps).regs.regs (core i pc r sp ps).sp
        (core i pc r sp ps).pstate m
        (execInstWithSvc svc i (mkS s0 pc r sp ps m v)).vregs.regs)
    (e1 : (core i pc r sp ps).pc = pc') (e2 : ∀ j, (core i pc r sp ps).regs.regs j = r' j)
    (e3 : (core i pc r sp ps).sp = sp') (e4 : (core i pc r sp ps).pstate = ps')
    (hI : Inv W m0 m) (k : ∀ v', Safe p W m0 lr (mkS s0 pc' r' sp' ps' m v')) :
    Safe p W m0 lr (mkS s0 pc r sp ps m v) := by
  refine safe_step hI hf ?_
  unfold Program.evalInst
  rw [h, e1, funext e2, e3, e4]; exact k _

/-- A vector instruction: only `pc` and the vector registers change. -/
theorem vec_step (hf : p.fetchMem m pc = some i)
    (h : ∀ svc, execInstWithSvc svc i (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m (execInstWithSvc svc i (mkS s0 pc r sp ps m v)).vregs.regs)
    (hpc : pc + 4#64 = pc') (hI : Inv W m0 m)
    (k : ∀ v', Safe p W m0 lr (mkS s0 pc' r sp ps m v')) :
    Safe p W m0 lr (mkS s0 pc r sp ps m v) := by
  refine safe_step hI hf ?_
  unfold Program.evalInst
  rw [h, hpc]; exact k _

/-- `stp x5, xzr, [sp, #imm]`. -/
theorem stp_step {a : BitVec 5} {off : BitVec 64}
    (hf : p.fetchMem m pc = some (.stp .W64 (.gpr a) .xzr (.Offset .sp off)))
    (h1 : m.canWrite (sp + off) 8 = true) (h2 : m.canWrite (sp + off + 8#64) 8 = true)
    (hal : (sp &&& 0b1111#64) = 0#64) (ha : a ≠ 31#5)
    (hI : Inv W m0 m)
    (hI' : Inv W m0 ((m.write64 (sp + off) (r a)).write64 (sp + off + 8#64) 0#64))
    (hpc : pc' = pc + 4#64)
    (k : ∀ m' v', Inv W m0 m' → Safe p W m0 lr (mkS s0 pc' r sp ps m' v')) :
    Safe p W m0 lr (mkS s0 pc r sp ps m v) := by
  refine safe_step hI hf ?_
  unfold Program.evalInst
  have : execInstWithSvc (evalSvc p.svc) (.stp .W64 (.gpr a) .xzr (.Offset .sp off))
      (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) r sp ps
      ((m.write64 (sp + off) (r a)).write64 (sp + off + 8#64) 0#64) v := by
    simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, h1, h2, ha,
      Memory.writeSized, AddrMode.baseReg]
  rw [this, ← hpc]; exact k _ _ hI'

end

end AesGcmKdecDis
end

section
/-! A concrete placement of `AesGcmDebian.opensslDebianAesGcmLib`: text at `0x100000`, data objects
from `0x120000`, `OPENSSL_armcap_P` at `0x121000`, external functions from `0x130000`; every GOT
access (`adrGotPage` site) relaxed to `NOP + ADR`. Kernel-checked proofs that it is `Placeable`,
`GotLocalRelaxed` and `ArmcapUniform`. -/

namespace AesGcmDebianNonvac

open Arm64 Arm64.Obj AesGcmDebian

/-! ## Decidability of the range conditions -/

instance (p t : BitVec 64) : Decidable (BranchInRange p t) := by
  unfold BranchInRange; infer_instance
instance (p t : BitVec 64) : Decidable (AdrpInRange p t) := by
  unfold AdrpInRange; infer_instance
instance (p t : BitVec 64) : Decidable (AdrInRange p t) := by
  unfold AdrInRange; infer_instance
instance (s : Nat) (t : BitVec 64) : Decidable (Lo12Aligned s t) := by
  unfold Lo12Aligned; infer_instance
instance (p t : BitVec 64) : Decidable (Imm19InRange p t) := by
  unfold Imm19InRange; infer_instance
instance (p t : BitVec 64) : Decidable (TstBr14InRange p t) := by
  unfold TstBr14InRange; infer_instance
instance (p t : BitVec 64) : Decidable (Prel32InRange p t) := by
  unfold Prel32InRange; infer_instance
instance (t : BitVec 64) : Decidable (Abs32InRange t) := by
  unfold Abs32InRange; infer_instance
instance (t : BitVec 64) : Decidable (TlsUInt32InRange t) := by
  unfold TlsUInt32InRange; infer_instance
instance (t : BitVec 64) : Decidable (TprelHi12InRange t) := by
  unfold TprelHi12InRange; infer_instance
instance (t : BitVec 64) : Decidable (TprelLo12InRange t) := by
  unfold TprelLo12InRange; infer_instance
instance (t : BitVec 64) : Decidable (TprelG1InRange t) := by
  unfold TprelG1InRange; infer_instance
instance (t : BitVec 64) : Decidable (TprelG0InRange t) := by
  unfold TprelG0InRange; infer_instance
instance (t : BitVec 64) : Decidable (TlsIeInRange t) := by
  unfold TlsIeInRange; infer_instance

instance (k : RelocKind) (p t : BitVec 64) : Decidable (CodeRelocInRange k p t) := by
  cases k <;> unfold CodeRelocInRange <;> infer_instance

instance (blk : CodeBlock) (pl : Placement) (k : RelocKind) (off : Nat) (p t : BitVec 64) :
    Decidable (blk.relocInRange pl k off p t) := by
  unfold CodeBlock.relocInRange
  split <;> infer_instance

/-! ## The placement -/

/-- Addresses of the non-block symbols. -/
def rhoTable : List (String × Nat) := [
  ("libcrypto_lib_aesv8_armx:.rodata", 0x120000),
  ("libcrypto_lib_gcm128:.rodata.str1.8+0x0", 0x120100),
  ("rem_4bit [libcrypto_lib_gcm128]", 0x120200),
  ("libdefault_lib_cipher_aes_gcm_hw:.data.rel.ro", 0x120300),
  ("OPENSSL_armcap_P", 0x121000),
  ("memcpy", 0x130000),
  ("memset", 0x130100),
  ("CRYPTO_memcmp", 0x130200),
  ("AES_set_encrypt_key", 0x130300),
  ("CRYPTO_clear_free", 0x130400),
  ("CRYPTO_malloc", 0x130500),
  ("AES_encrypt", 0x130600),
  ("ossl_bsaes_ctr32_encrypt_blocks", 0x130700)]

/-- The byte offsets of the GOT accesses (`adrGotPage` relocations) of the text block. -/
def gotOffs : List Nat :=
  (opensslDebianAesGcmText.relocs.filter fun r => r.kind == .adrGotPage).map (·.off)

def pl0 : Placement where
  base := 0x100000#64
  ρ := fun s => BitVec.ofNat 64 ((lookup s rhoTable).getD 0)
  relax := fun off => decide (off ∈ gotOffs)
  b2b := fun _ => false

set_option maxRecDepth 100000

/-! ## Range conditions that hold whether or not a pair is relaxed

`relocInRange` branches on `gotPairAt`, which reads the code bytes; `Strong` is the conjunction of
the branches, so it can be checked without reading the (66656-byte) code list. -/

def Strong (kind : RelocKind) (place target : BitVec 64) : Prop :=
  match kind with
  | .adrGotPage => AdrpInRange place target
  | .ld64GotLo12Nc => AdrInRange place target ∧ Lo12Aligned 3 target
  | .tlsieAdrGottprelPage21 => TlsIeInRange target ∧ AdrpInRange place target
  | .tlsieLd64GottprelLo12Nc => TlsIeInRange target ∧ Lo12Aligned 3 target
  | k => CodeRelocInRange k place target

instance (k : RelocKind) (p t : BitVec 64) : Decidable (Strong k p t) := by
  cases k <;> unfold Strong <;> infer_instance

theorem relocInRange_of_strong (blk : CodeBlock) (pl : Placement) (k : RelocKind) (off : Nat)
    (p t : BitVec 64) (h : Strong k p t) : blk.relocInRange pl k off p t := by
  cases k <;> unfold Strong at h <;> unfold CodeBlock.relocInRange <;>
    (repeat' split) <;> first | trivial | exact h | exact h.1 | exact h.2

theorem code_len : opensslDebianAesGcmText.code.length = 66656 := by decide +kernel

theorem text_relocs_strong : ∀ r ∈ opensslDebianAesGcmText.relocs,
    r.off % 4 = 0 ∧ r.off + 4 ≤ 66656 ∧
    Strong r.kind (pl0.base + BitVec.ofNat 64 r.off)
      (opensslDebianAesGcmText.relocTarget pl0 r.off r) := by
  decide +kernel

theorem text_relocs_ok : ∀ r ∈ opensslDebianAesGcmLib.text.relocs,
    r.off % 4 = 0 ∧ r.off + 4 ≤ opensslDebianAesGcmLib.text.code.length ∧
    opensslDebianAesGcmLib.text.relocInRange pl0 r.kind r.off
      (pl0.base + BitVec.ofNat 64 r.off)
      (opensslDebianAesGcmLib.text.relocTarget pl0 r.off r) := by
  intro r hr
  obtain ⟨h1, h2, h3⟩ := text_relocs_strong r hr
  refine ⟨h1, ?_, relocInRange_of_strong _ _ _ _ _ _ h3⟩
  show r.off + 4 ≤ opensslDebianAesGcmText.code.length
  rw [code_len]; exact h2

theorem got_not_relaxable : ∀ off ∈ gotOffs, opensslDebianAesGcmText.relaxableAt off = false := by
  decide +kernel

theorem symbols_ok' : ∀ s ∈ opensslDebianAesGcmText.symbols, s.2 % 4 = 0 ∧ s.2 ≤ 66656 := by
  decide +kernel

theorem externs_ok' : ∀ e ∈ opensslDebianAesGcmText.externs,
    lookup e opensslDebianAesGcmText.symbols = none ∧ 66656 ≤ (pl0.ρ e - pl0.base).toNat := by
  decide +kernel

theorem text_placeable : opensslDebianAesGcmLib.text.Placeable pl0 where
  align_pos := by decide +kernel
  base_aligned := by decide +kernel
  no_wrap := by decide +kernel
  len_aligned := by decide +kernel
  relocs_nodup := by decide +kernel
  relocs_ok := text_relocs_ok
  relaxed_ok := by
    intro off r h
    exfalso
    simp only [CodeBlock.relaxedAt, Bool.and_eq_true] at h
    have hm : off ∈ gotOffs := of_decide_eq_true h.2
    have h1 : opensslDebianAesGcmText.relaxableAt off = true := h.1
    rw [got_not_relaxable off hm] at h1
    exact Bool.false_ne_true h1
  symbols_ok := by
    intro s hs
    show s.2 % 4 = 0 ∧ s.2 ≤ opensslDebianAesGcmText.code.length
    rw [code_len]; exact symbols_ok' s hs
  externs_ok := by
    intro e he
    show lookup e opensslDebianAesGcmText.symbols = none ∧
      opensslDebianAesGcmText.code.length ≤ (pl0.ρ e - pl0.base).toNat
    rw [code_len]; exact externs_ok' e he

theorem placeable : opensslDebianAesGcmLib.Placeable pl0 where
  text := text_placeable
  data_nodup := by decide +kernel
  data_ok := by decide +kernel
  data_relocs_ok := by decide +kernel

theorem gotLocalRelaxed : GotLocalRelaxed pl0 := by
  intro r hr hk _
  have : r.off ∈ gotOffs := List.mem_map.2 ⟨r, List.mem_filter.2 ⟨hr, by simp [hk]⟩, rfl⟩
  simp [gotDirect, pl0, this]

theorem armcapUniform : ArmcapUniform pl0 := by
  unfold ArmcapUniform gotDirect
  decide +kernel

end AesGcmDebianNonvac
end

section
/-! Shared lemmas for the `memcpy` and `CRYPTO_memcmp` hooks: writing bytes given by a function of
the address (`writeFn`), the heaps `fHeap` it produces, reading a byte string out of `↦ₛ`/`↦ᵣ`. -/

open Arm64

namespace AesGcmDebianNonvac.Hk

/-! ## Single-byte writes -/

theorem read8_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).read8 x = if x = a then v else m.read8 x := by
  unfold Memory.read8 Memory.write8
  by_cases h : x = a <;> simp [h]

theorem perm_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).perm x = m.perm x := by
  unfold Memory.perm Memory.write8 Memory.rawPerm
  by_cases h : x = a
  · subst h
    cases hc : m.cells x with
    | none => simp
    | some c =>
      obtain ⟨p, b⟩ := c
      cases p <;> simp [Perm.rwx]
  · simp [h]

theorem isLazyFree_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).isLazyFree x = if x = a then false else m.isLazyFree x := by
  unfold Memory.isLazyFree Memory.write8 Memory.rawPerm
  by_cases h : x = a
  · subst h
    cases hc : m.cells x with
    | none => simp
    | some c =>
      obtain ⟨p, b⟩ := c
      cases p <;> simp
  · simp [h]

theorem isAnon_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).isAnon x = m.isAnon x := by
  unfold Memory.isAnon Memory.write8 Memory.rawPerm
  by_cases h : x = a
  · subst h
    cases hc : m.cells x with
    | none => simp
    | some c =>
      obtain ⟨p, b⟩ := c
      cases p <;> simp
  · simp [h]

/-! ## Writing `f x` at each address `x` of a region -/

/-- Writes `f x` at each `x` of `[a, a + n)`. -/
def writeFn (f : BitVec 64 → BitVec 8) : Memory → BitVec 64 → Nat → Memory
  | m, _, 0 => m
  | m, a, n + 1 => writeFn f (m.write8 a (f a)) (a + 1#64) n

theorem inRegion_succ (a x : BitVec 64) (n : Nat) :
    InRegion a (n + 1) x ↔ x = a ∨ InRegion (a + 1#64) n x := by
  unfold InRegion
  bv_omega

theorem wf_read8 (f : BitVec 64 → BitVec 8) (n : Nat) : ∀ (m : Memory) (a x : BitVec 64),
    (writeFn f m a n).read8 x = if InRegion a n x then f x else m.read8 x := by
  induction n with
  | zero => intro m a x; simp [writeFn, InRegion]
  | succ n ih =>
    intro m a x
    rw [writeFn, ih, read8_write8]
    by_cases h1 : InRegion (a + 1#64) n x
    · simp [h1, (inRegion_succ a x n).2 (Or.inr h1)]
    · by_cases h2 : x = a
      · subst h2
        simp [(inRegion_succ x x n).2 (Or.inl rfl)]
      · have h3 : ¬ InRegion a (n + 1) x := fun h => by
          rcases (inRegion_succ a x n).1 h with h | h
          · exact h2 h
          · exact h1 h
        simp [h1, h2, h3]

theorem wf_perm (f : BitVec 64 → BitVec 8) (n : Nat) : ∀ (m : Memory) (a x : BitVec 64),
    (writeFn f m a n).perm x = m.perm x := by
  induction n with
  | zero => intro m a x; rfl
  | succ n ih =>
    intro m a x
    rw [writeFn, ih, perm_write8]

theorem wf_isAnon (f : BitVec 64 → BitVec 8) (n : Nat) : ∀ (m : Memory) (a x : BitVec 64),
    (writeFn f m a n).isAnon x = m.isAnon x := by
  induction n with
  | zero => intro m a x; rfl
  | succ n ih =>
    intro m a x
    rw [writeFn, ih, isAnon_write8]

theorem wf_isLazyFree (f : BitVec 64 → BitVec 8) (n : Nat) : ∀ (m : Memory) (a x : BitVec 64),
    (writeFn f m a n).isLazyFree x = if InRegion a n x then false else m.isLazyFree x := by
  induction n with
  | zero => intro m a x; simp [writeFn, InRegion]
  | succ n ih =>
    intro m a x
    rw [writeFn, ih, isLazyFree_write8]
    by_cases h1 : InRegion (a + 1#64) n x
    · simp [h1, (inRegion_succ a x n).2 (Or.inr h1)]
    · by_cases h2 : x = a
      · simp [h2, (inRegion_succ a a n).2 (Or.inl rfl)]
      · have h3 : ¬ InRegion a (n + 1) x := fun h => by
          rcases (inRegion_succ a x n).1 h with h | h
          · exact h2 h
          · exact h1 h
        simp [h1, h2, h3]

/-! ## Heaps -/

/-- The heap owning `[a, a + n)` read-write with byte `f x` at `x`. -/
def fHeap (f : BitVec 64 → BitVec 8) (a : BitVec 64) (n : Nat) : Heap :=
  { phys := fun x => if InRegion a n x then some (.rw (f x)) else none }

theorem empty_union (h : Heap) : Heap.empty.union h = h := rfl

theorem empty_disjoint (h : Heap) : Heap.empty.Disjoint h := by
  refine ⟨fun _ => Or.inl rfl, fun _ _ => Or.inl rfl, fun _ _ => Or.inl rfl, ?_,
    fun _ => Or.inl rfl⟩
  intro γ k oa v h
  rcases h with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h

theorem ofNat_succ (a : BitVec 64) (i : Nat) :
    a + 1#64 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (i + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem fHeap_holds (f : BitVec 64 → BitVec 8) : ∀ (bs : List (BitVec 8)) (a : BitVec 64),
    bs.length ≤ 2 ^ 64 →
    (∀ (i : Nat) (hi : i < bs.length), f (a + BitVec.ofNat 64 i) = bs[i]) →
    (pointsToBytes a bs).holds (fHeap f a bs.length) := by
  intro bs
  induction bs with
  | nil =>
    intro a _ _
    show fHeap f a 0 = Heap.empty
    unfold fHeap Heap.empty
    congr
  | cons b bs ih =>
    intro a hn hf
    have hb : f a = b := by
      have := hf 0 (by simp)
      simpa using this
    refine ⟨Heap.singleton a b, fHeap f (a + 1#64) bs.length, ?_, ?_, rfl,
      ih (a + 1#64) (by simp at hn; omega) (fun i hi => by
        rw [ofNat_succ]
        exact hf (i + 1) (by simp; omega))⟩
    · have ha : ¬ InRegion (a + 1#64) bs.length a := by
        simp at hn
        unfold InRegion
        bv_omega
      refine ⟨fun x => ?_, fun _ _ => Or.inl rfl, fun _ _ => Or.inl rfl, ?_, fun _ => Or.inl rfl⟩
      · by_cases hx : x = a
        · subst hx
          exact Or.inr (Or.inl (by simp [fHeap, ha]))
        · exact Or.inl (by simp [Heap.singleton, hx])
      · intro γ k oa v h
        rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    · unfold fHeap Heap.singleton Heap.union
      congr
      funext x
      by_cases hx : x = a
      · subst hx
        simp [(inRegion_succ x x bs.length).2 (Or.inl rfl), hb]
      · by_cases h1 : InRegion (a + 1#64) bs.length x
        · simp [hx, h1, (inRegion_succ a x bs.length).2 (Or.inr h1)]
        · have h3 : ¬ InRegion a (bs.length + 1) x := fun h => by
            rcases (inRegion_succ a x bs.length).1 h with h | h
            · exact hx h
            · exact h1 h
          simp [hx, h1, h3]

/-- `h'` is `h` with the values of some read-write cells changed. -/
def Rew (h h' : Heap) : Prop :=
  (∀ a, h'.phys a = h.phys a ∨
    ∃ b b', h.phys a = some (.rw b) ∧ h'.phys a = some (.rw b')) ∧
  h'.auth = h.auth ∧ h'.frag = h.frag ∧ h'.mapped = h.mapped

theorem Rew.disjoint {h h' g : Heap} (r : Rew h h') (d : h.Disjoint g) : h'.Disjoint g := by
  obtain ⟨r1, ra, rf, rm⟩ := r
  obtain ⟨d1, d2, d3, d4, d5⟩ := d
  refine ⟨fun a => ?_, ?_, ?_, ?_, ?_⟩
  · rcases r1 a with e | ⟨b, b', e1, e2⟩
    · rw [e]; exact d1 a
    · rcases d1 a with h0 | h0 | ⟨c, c1, _⟩
      · rw [e1] at h0; cases h0
      · exact Or.inr (Or.inl h0)
      · rw [e1] at c1; cases c1
  · rw [ra]; exact d2
  · rw [rf]; exact d3
  · rw [ra, rf]; exact d4
  · rw [rm]; exact d5

theorem Rew.union_left {h h' : Heap} (g : Heap) (r : Rew h h') : Rew (h.union g) (h'.union g) := by
  obtain ⟨r1, ra, rf, rm⟩ := r
  refine ⟨fun a => ?_, ?_, ?_, ?_⟩
  · rcases r1 a with e | ⟨b, b', e1, e2⟩
    · left; simp only [Heap.union, e]
    · right; exact ⟨b, b', by simp [Heap.union, e1], by simp [Heap.union, e2]⟩
  · simp only [Heap.union, ra]
  · simp only [Heap.union, rf]
  · simp only [Heap.union, rm]

theorem matches_fn {H H' : Heap} {m : Memory} {p : BitVec 64} {n : Nat}
    {f : BitVec 64 → BitVec 8}
    (hM : H.Matches m) (r : Rew H H')
    (hin : ∀ a, InRegion p n a → H'.phys a = some (.rw (f a)) ∧ ∃ b, H.phys a = some (.rw b))
    (hout : ∀ a, ¬ InRegion p n a → H'.phys a = H.phys a) :
    H'.Matches (writeFn f m p n) := by
  obtain ⟨_, ra, rf, rm⟩ := r
  obtain ⟨hM1, ⟨B, hB⟩, hM3⟩ := hM
  refine ⟨fun a c hc => ?_, ⟨B, fun γ hγ k => by rw [ra, rf]; exact hB γ hγ k⟩, fun a ha => ?_⟩
  · by_cases h : InRegion p n a
    · obtain ⟨h1, b, h2⟩ := hin a h
      rw [h1] at hc
      cases hc
      have := hM1 a _ h2
      simp only at this
      simp [wf_read8, wf_perm, wf_isLazyFree, h, this.2.1]
    · rw [hout a h] at hc
      have := hM1 a c hc
      cases c <;> simpa [wf_read8, wf_perm, wf_isLazyFree, h] using this
  · rw [rm] at ha
    rw [wf_perm, wf_isAnon]
    exact hM3 a ha

/-! ## Reading byte strings out of a matched heap -/

theorem union_phys_left {h₁ h₂ : Heap} {x : BitVec 64} {c : HeapCell}
    (hc : h₁.phys x = some c) : (h₁.union h₂).phys x = some c := by
  show (match h₁.phys x with | some b => some b | none => h₂.phys x) = some c
  rw [hc]

theorem union_phys_right {h₁ h₂ : Heap} (d : h₁.Disjoint h₂) {x : BitVec 64} {c : HeapCell}
    (hc : h₂.phys x = some c) : (h₁.union h₂).phys x = some c := by
  show (match h₁.phys x with | some b => some b | none => h₂.phys x) = some c
  rcases d.1 x with e | e | ⟨b, e1, e2⟩
  · rw [e]; exact hc
  · rw [e] at hc; cases hc
  · rw [e1]; rw [e2] at hc; exact hc

/-- Every cell of `h` is a cell of `H`. -/
def Sub (h H : Heap) : Prop := ∀ x c, h.phys x = some c → H.phys x = some c

theorem Sub.refl (h : Heap) : Sub h h := fun _ _ hc => hc

theorem Sub.left {h H : Heap} (g : Heap) (s : Sub h H) : Sub h (H.union g) :=
  fun x c hc => union_phys_left (s x c hc)

theorem Sub.right {h H g : Heap} (d : g.Disjoint H) (s : Sub h H) : Sub h (g.union H) :=
  fun x c hc => union_phys_right d (s x c hc)

theorem pts_phys : ∀ (bs : List (BitVec 8)) (a : BitVec 64) (h : Heap),
    (pointsToBytes a bs).holds h → ∀ (i : Nat) (hi : i < bs.length),
      h.phys (a + BitVec.ofNat 64 i) = some (.rw bs[i]) := by
  intro bs
  induction bs with
  | nil => intro a h _ i hi; simp at hi
  | cons b bs ih =>
    intro a h hh i hi
    obtain ⟨h₁, h₂, d, rfl, rfl, h2h⟩ := hh
    cases i with
    | zero =>
      apply union_phys_left
      simp [Heap.singleton]
    | succ i =>
      apply union_phys_right d
      rw [← ofNat_succ]
      exact ih (a + 1#64) h₂ h2h i (by simp at hi; omega)

theorem pts_phys_ro : ∀ (bs : List (BitVec 8)) (a : BitVec 64) (h : Heap),
    (pointsToBytesRO a bs).holds h → ∀ (i : Nat) (hi : i < bs.length),
      h.phys (a + BitVec.ofNat 64 i) = some (.ro bs[i]) := by
  intro bs
  induction bs with
  | nil => intro a h _ i hi; simp at hi
  | cons b bs ih =>
    intro a h hh i hi
    obtain ⟨h₁, h₂, d, rfl, rfl, h2h⟩ := hh
    cases i with
    | zero =>
      apply union_phys_left
      simp [Heap.singletonRO]
    | succ i =>
      apply union_phys_right d
      rw [← ofNat_succ]
      exact ih (a + 1#64) h₂ h2h i (by simp at hi; omega)

theorem matches_read {H : Heap} {m : Memory} (hM : H.Matches m) {x : BitVec 64} {b : BitVec 8}
    (h : H.phys x = some (.rw b) ∨ H.phys x = some (.ro b)) : m.read8 x = b := by
  rcases h with h | h
  · exact (hM.1 x _ h).1
  · exact (hM.1 x _ h).1

theorem readBytes_eq (m : Memory) : ∀ (bs : List (BitVec 8)) (a : BitVec 64),
    (∀ (i : Nat) (hi : i < bs.length), m.read8 (a + BitVec.ofNat 64 i) = bs[i]) →
    m.readBytes a bs.length = bs := by
  intro bs
  induction bs with
  | nil => intro a _; rfl
  | cons b bs ih =>
    intro a h
    show m.read8 a :: m.readBytes (a + 1#64) bs.length = b :: bs
    have h0 := h 0 (by simp)
    simp only [BitVec.add_zero, List.getElem_cons_zero] at h0
    rw [h0, ih (a + 1#64) (fun i hi => by
      rw [ofNat_succ]; exact h (i + 1) (by simp; omega))]

/-- A `rw` cell of `h` at `x` and a `rw` cell of `g` at `x` contradict `h.Disjoint g`. -/
theorem disjoint_rw {h g : Heap} (d : h.Disjoint g) {x : BitVec 64} {b c : BitVec 8}
    (hb : h.phys x = some (.rw b)) (hc : g.phys x = some (.rw c)) : False := by
  rcases d.1 x with e | e | ⟨b', e1, _⟩
  · rw [e] at hb; cases hb
  · rw [e] at hc; cases hc
  · rw [e1] at hb; cases hb

/-- A heap with a `rw` cell at every address `a + i`, `i < n`, disjoint from a heap with a `rw` cell
at some address, has `n < 2 ^ 64`. -/
theorem lt_of_cover {h g : Heap} (d : h.Disjoint g) {a x : BitVec 64} {c : BitVec 8} {n : Nat}
    (hh : ∀ (i : Nat), i < n → ∃ b, h.phys (a + BitVec.ofNat 64 i) = some (.rw b))
    (hg : g.phys x = some (.rw c)) : n < 2 ^ 64 := by
  refine Nat.lt_of_not_le fun hle => ?_
  obtain ⟨b, hb⟩ := hh (x - a).toNat (Nat.lt_of_lt_of_le (BitVec.isLt _) hle)
  have hx : a + BitVec.ofNat 64 (x - a).toNat = x := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm]
    exact BitVec.sub_add_cancel x a
  rw [hx] at hb
  exact disjoint_rw d hb hg

theorem stack_phys (sp : BitVec 64) (m : Memory) :
    (regionHeap (sp - BitVec.ofNat 64 VerifiedLibraries.Musl.externStack)
      VerifiedLibraries.Musl.externStack m).phys
        (sp - BitVec.ofNat 64 VerifiedLibraries.Musl.externStack) =
      some (.rw (m.read8 (sp - BitVec.ofNat 64 VerifiedLibraries.Musl.externStack))) := by
  simp [regionHeap, InRegion, VerifiedLibraries.Musl.externStack]

theorem inRegion_add (a : BitVec 64) {i n : Nat} (h : i < n) :
    InRegion a n (a + BitVec.ofNat 64 i) := by
  unfold InRegion
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) h

/-! ## Register writes -/

theorem rd_x0 (s : State) (v : BitVec 64) : (s.writeReg64 .x0 v).readReg64 .x0 = v := by
  simp [State.writeReg64, State.readReg64, RegFile.write, RegFile.read]

theorem rd_ne (s : State) (v : BitVec 64) (i : BitVec 5) (h : i ≠ 0#5) :
    (s.writeReg64 .x0 v).readReg64 (.gpr i) = s.readReg64 (.gpr i) := by
  simp [State.writeReg64, State.readReg64, RegFile.write, RegFile.read, h]

end AesGcmDebianNonvac.Hk
end

section
/-! Non-vacuity of `VerifiedLibraries.Musl.cryptoMemcpySpec` and `cryptoMemcpyROSpec`: a hook that
copies the `x2` bytes at `x1` to `x0` and returns to `x30`, leaving `x0`, meets both contracts. -/

open Arm64

namespace AesGcmDebianNonvac.Copy

open AesGcmDebianNonvac.Hk

/-- Writes, at each address `x` of `[x0, x0 + x2)`, the byte that was at `x - x0 + x1` on entry,
and returns to `x30`, leaving `x0`. -/
def hookMemcpy (s : State) : State :=
  (s.setMem (writeFn (fun x => s.mem.read8 (x - s.readReg64 .x0 + s.readReg64 .x1)) s.mem
    (s.readReg64 .x0) (s.readReg64 .x2).toNat)).setPC (s.readReg64 .lr)

/-- The two `memcpy` contracts, with the source assertion `P src bs` abstracted. -/
def cpySpec (P : BitVec 64 → List (BitVec 8) → SepProp) :
    Spec (BitVec 64 × BitVec 64 × List (BitVec 8)) :=
  VerifiedLibraries.Musl.cExtern
    (fun (dst, src, bs) s =>
      s.readReg64 .x0 = dst ∧ s.readReg64 .x1 = src ∧
      s.readReg64 .x2 = BitVec.ofNat 64 bs.length)
    (fun (dst, src, bs) => memRegion dst bs.length ∗ P src bs)
    (fun (dst, src, bs) sf => ⌜sf.readReg64 .x0 = dst⌝ ∗ (dst ↦ₛ bs) ∗ P src bs)

theorem hookMemcpy_ok (P : BitVec 64 → List (BitVec 8) → SepProp)
    (hP : ∀ src bs h, (P src bs).holds h → ∀ (i : Nat) (hi : i < bs.length),
      h.phys (src + BitVec.ofNat 64 i) = some (.rw bs[i]) ∨
      h.phys (src + BitVec.ofNat 64 i) = some (.ro bs[i])) :
    HookOk hookMemcpy (cpySpec P) := by
  rintro ⟨dst, src, bs⟩ R s0 hrun ⟨H, hH, hM⟩ _
  obtain ⟨H1, hR, d1, rfl, ⟨hP0, H2, -, rfl, ⟨rfl, hx0, hx1, hx2⟩,
    ⟨hPre, hS, d2, rfl, ⟨hD, hSrc, d3, rfl, ⟨mm, rfl⟩, hSrcH⟩, ⟨mS, hSh⟩⟩⟩, hRh⟩ := hH
  rw [empty_union] at d1 hM
  have hS_eq : hS = regionHeap (s0.sp - BitVec.ofNat 64 VerifiedLibraries.Musl.externStack)
      VerifiedLibraries.Musl.externStack mS := hSh
  have hn : bs.length < 2 ^ 64 :=
    lt_of_cover (h := (regionHeap dst bs.length mm).union hSrc) (a := dst) d2
      (fun i hi => ⟨mm.read8 (dst + BitVec.ofNat 64 i),
        union_phys_left (by simp [regionHeap, inRegion_add dst hi])⟩)
      (by rw [hS_eq]; exact stack_phys _ _)
  have hsub : Sub hSrc ((((regionHeap dst bs.length mm).union hSrc).union hS).union hR) :=
    Sub.left _ (Sub.left _ (Sub.right d3 (Sub.refl _)))
  have hsrc : ∀ (i : Nat) (hi : i < bs.length),
      s0.mem.read8 (src + BitVec.ofNat 64 i) = bs[i] := fun i hi => by
    apply matches_read hM
    rcases hP src bs hSrc hSrcH i hi with h | h
    · exact Or.inl (hsub _ _ h)
    · exact Or.inr (hsub _ _ h)
  let f : BitVec 64 → BitVec 8 := fun x => s0.mem.read8 (x - dst + src)
  have hf : ∀ (i : Nat) (hi : i < bs.length), f (dst + BitVec.ofNat 64 i) = bs[i] := by
    intro i hi
    show s0.mem.read8 (dst + BitVec.ofNat 64 i - dst + src) = bs[i]
    rw [BitVec.add_comm dst, BitVec.add_sub_cancel, BitVec.add_comm]
    exact hsrc i hi
  have r0 : Rew (regionHeap dst bs.length mm) (fHeap f dst bs.length) := by
    refine ⟨fun a => ?_, rfl, rfl, rfl⟩
    by_cases h : InRegion dst bs.length a
    · exact Or.inr ⟨mm.read8 a, f a, by simp [regionHeap, h], by simp [fHeap, h]⟩
    · left; simp [regionHeap, fHeap, h]
  have r0' := Rew.union_left hSrc r0
  have r1 := Rew.union_left hS r0'
  have r2 := Rew.union_left hR r1
  have hmem : (hookMemcpy s0).mem = writeFn f s0.mem dst bs.length := by
    show writeFn (fun x => s0.mem.read8 (x - s0.readReg64 .x0 + s0.readReg64 .x1)) s0.mem
      (s0.readReg64 .x0) (s0.readReg64 .x2).toNat = _
    rw [hx0, hx1, hx2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  refine ⟨?_, rfl, Or.inl ⟨⟨rfl, rfl, hrun⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl⟩, ?_⟩⟩
  · intro a hfr
    rw [hmem]
    have hout : ¬ InRegion dst bs.length a := by
      intro h
      have := hM.1 a (.rw (mm.read8 a)) (by simp [Heap.union, regionHeap, h])
      simp only at this
      simp [Memory.Frozen, this.2.1, Perm.rw, Perm.frozen] at hfr
    simp [wf_read8, wf_perm, wf_isLazyFree, wf_isAnon, hout]
  · rw [hmem]
    refine ⟨(((fHeap f dst bs.length).union hSrc).union hS).union hR,
      ⟨((fHeap f dst bs.length).union hSrc).union hS, hR, r1.disjoint d1, rfl,
        ⟨(fHeap f dst bs.length).union hSrc, hS, r0'.disjoint d2, rfl,
          ⟨Heap.empty, (fHeap f dst bs.length).union hSrc, empty_disjoint _,
            (empty_union _).symm, ⟨rfl, hx0⟩,
            ⟨fHeap f dst bs.length, hSrc, r0.disjoint d3, rfl,
              fHeap_holds f bs dst (Nat.le_of_lt hn) hf, hSrcH⟩⟩, ⟨mS, hSh⟩⟩, hRh⟩,
      matches_fn hM r2 (fun a h => ⟨by simp [Heap.union, fHeap, h],
        mm.read8 a, by simp [Heap.union, regionHeap, h]⟩) (fun a h => by
          simp [Heap.union, fHeap, regionHeap, h])⟩

theorem hookMemcpy_ok_owned : HookOk hookMemcpy VerifiedLibraries.Musl.cryptoMemcpySpec :=
  hookMemcpy_ok pointsToBytes (fun src bs h hh i hi => Or.inl (pts_phys bs src h hh i hi))

theorem hookMemcpy_ok_ro : HookOk hookMemcpy VerifiedLibraries.Musl.cryptoMemcpyROSpec :=
  hookMemcpy_ok pointsToBytesRO (fun src bs h hh i hi => Or.inr (pts_phys_ro bs src h hh i hi))

end AesGcmDebianNonvac.Copy
end

section
/-! Non-vacuity of `VerifiedLibraries.Musl.cryptoMemsetSpec`: a hook that writes `x2` copies of
the low byte of `x1` at `x0` and returns to `x30` meets the contract. Copied from the
Poly1305 (Debian libsodium) non-vacuity proof, `poly1305-debian-ct-readings/proofs/Memset.lean`,
under a new namespace. Self-contained against the published bundles. -/

open Arm64

namespace AesGcmDebianNonvac.Fill

/-! ## Single-byte writes -/

theorem read8_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).read8 x = if x = a then v else m.read8 x := by
  unfold Memory.read8 Memory.write8
  by_cases h : x = a <;> simp [h]

theorem perm_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).perm x = m.perm x := by
  unfold Memory.perm Memory.write8 Memory.rawPerm
  by_cases h : x = a
  · subst h
    cases hc : m.cells x with
    | none => simp
    | some c =>
      obtain ⟨p, b⟩ := c
      cases p <;> simp [Perm.rwx]
  · simp [h]

theorem isLazyFree_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).isLazyFree x = if x = a then false else m.isLazyFree x := by
  unfold Memory.isLazyFree Memory.write8 Memory.rawPerm
  by_cases h : x = a
  · subst h
    cases hc : m.cells x with
    | none => simp
    | some c =>
      obtain ⟨p, b⟩ := c
      cases p <;> simp
  · simp [h]

theorem isAnon_write8 (m : Memory) (a x : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).isAnon x = m.isAnon x := by
  unfold Memory.isAnon Memory.write8 Memory.rawPerm
  by_cases h : x = a
  · subst h
    cases hc : m.cells x with
    | none => simp
    | some c =>
      obtain ⟨p, b⟩ := c
      cases p <;> simp
  · simp [h]

/-! ## Writing `n` copies of a byte -/

theorem inRegion_succ (a x : BitVec 64) (n : Nat) :
    InRegion a (n + 1) x ↔ x = a ∨ InRegion (a + 1#64) n x := by
  unfold InRegion
  bv_omega

theorem zeros_read8 (c : BitVec 8) (n : Nat) : ∀ (m : Memory) (a x : BitVec 64),
    (m.writeBytes a (List.replicate n c)).read8 x = if InRegion a n x then c else m.read8 x := by
  induction n with
  | zero => intro m a x; simp [Memory.writeBytes, InRegion]
  | succ n ih =>
    intro m a x
    rw [List.replicate_succ, Memory.writeBytes, ih, read8_write8]
    by_cases h1 : InRegion (a + 1#64) n x
    · simp [h1, (inRegion_succ a x n).2 (Or.inr h1)]
    · by_cases h2 : x = a
      · simp [h2, (inRegion_succ a a n).2 (Or.inl rfl)]
      · have h3 : ¬ InRegion a (n + 1) x := fun h => by
          rcases (inRegion_succ a x n).1 h with h | h
          · exact h2 h
          · exact h1 h
        simp [h1, h2, h3]

theorem zeros_perm (c : BitVec 8) (n : Nat) : ∀ (m : Memory) (a x : BitVec 64),
    (m.writeBytes a (List.replicate n c)).perm x = m.perm x := by
  induction n with
  | zero => intro m a x; rfl
  | succ n ih =>
    intro m a x
    rw [List.replicate_succ, Memory.writeBytes, ih, perm_write8]

theorem zeros_isAnon (c : BitVec 8) (n : Nat) : ∀ (m : Memory) (a x : BitVec 64),
    (m.writeBytes a (List.replicate n c)).isAnon x = m.isAnon x := by
  induction n with
  | zero => intro m a x; rfl
  | succ n ih =>
    intro m a x
    rw [List.replicate_succ, Memory.writeBytes, ih, isAnon_write8]

theorem zeros_isLazyFree (c : BitVec 8) (n : Nat) : ∀ (m : Memory) (a x : BitVec 64),
    (m.writeBytes a (List.replicate n c)).isLazyFree x =
      if InRegion a n x then false else m.isLazyFree x := by
  induction n with
  | zero => intro m a x; simp [Memory.writeBytes, InRegion]
  | succ n ih =>
    intro m a x
    rw [List.replicate_succ, Memory.writeBytes, ih, isLazyFree_write8]
    by_cases h1 : InRegion (a + 1#64) n x
    · simp [h1, (inRegion_succ a x n).2 (Or.inr h1)]
    · by_cases h2 : x = a
      · simp [h2, (inRegion_succ a a n).2 (Or.inl rfl)]
      · have h3 : ¬ InRegion a (n + 1) x := fun h => by
          rcases (inRegion_succ a x n).1 h with h | h
          · exact h2 h
          · exact h1 h
        simp [h1, h2, h3]

/-! ## Heaps -/

/-- The heap owning `[a, a + n)` read-write with every byte zero. -/
def zHeap (c : BitVec 8) (a : BitVec 64) (n : Nat) : Heap :=
  { phys := fun x => if InRegion a n x then some (.rw c) else none }

theorem empty_union (h : Heap) : Heap.empty.union h = h := rfl

theorem zHeap_holds (c : BitVec 8) (n : Nat) : ∀ (a : BitVec 64), n ≤ 2 ^ 64 →
    (pointsToBytes a (List.replicate n c)).holds (zHeap c a n) := by
  induction n with
  | zero =>
    intro a _
    show zHeap c a 0 = Heap.empty
    unfold zHeap Heap.empty
    congr
  | succ n ih =>
    intro a hn
    refine ⟨Heap.singleton a c, zHeap c (a + 1#64) n, ?_, ?_, rfl, ih (a + 1#64) (by omega)⟩
    · have ha : ¬ InRegion (a + 1#64) n a := by
        unfold InRegion
        bv_omega
      refine ⟨fun x => ?_, fun _ _ => Or.inl rfl, fun _ _ => Or.inl rfl, ?_, fun _ => Or.inl rfl⟩
      · by_cases hx : x = a
        · subst hx
          exact Or.inr (Or.inl (by simp [zHeap, ha]))
        · exact Or.inl (by simp [Heap.singleton, hx])
      · intro γ k oa v h
        rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    · unfold zHeap Heap.singleton Heap.union
      congr
      funext x
      by_cases hx : x = a
      · subst hx
        simp [(inRegion_succ x x n).2 (Or.inl rfl)]
      · by_cases h1 : InRegion (a + 1#64) n x
        · simp [hx, h1, (inRegion_succ a x n).2 (Or.inr h1)]
        · have h3 : ¬ InRegion a (n + 1) x := fun h => by
            rcases (inRegion_succ a x n).1 h with h | h
            · exact hx h
            · exact h1 h
          simp [hx, h1, h3]

/-- `h'` is `h` with the values of some read-write cells changed. -/
def Rew (h h' : Heap) : Prop :=
  (∀ a, h'.phys a = h.phys a ∨
    ∃ b b', h.phys a = some (.rw b) ∧ h'.phys a = some (.rw b')) ∧
  h'.auth = h.auth ∧ h'.frag = h.frag ∧ h'.mapped = h.mapped

theorem Rew.disjoint {h h' g : Heap} (r : Rew h h') (d : h.Disjoint g) : h'.Disjoint g := by
  obtain ⟨r1, ra, rf, rm⟩ := r
  obtain ⟨d1, d2, d3, d4, d5⟩ := d
  refine ⟨fun a => ?_, ?_, ?_, ?_, ?_⟩
  · rcases r1 a with e | ⟨b, b', e1, e2⟩
    · rw [e]; exact d1 a
    · rcases d1 a with h0 | h0 | ⟨c, c1, _⟩
      · rw [e1] at h0; cases h0
      · exact Or.inr (Or.inl h0)
      · rw [e1] at c1; cases c1
  · rw [ra]; exact d2
  · rw [rf]; exact d3
  · rw [ra, rf]; exact d4
  · rw [rm]; exact d5

theorem Rew.union_left {h h' : Heap} (g : Heap) (r : Rew h h') : Rew (h.union g) (h'.union g) := by
  obtain ⟨r1, ra, rf, rm⟩ := r
  refine ⟨fun a => ?_, ?_, ?_, ?_⟩
  · rcases r1 a with e | ⟨b, b', e1, e2⟩
    · left; simp only [Heap.union, e]
    · right; exact ⟨b, b', by simp [Heap.union, e1], by simp [Heap.union, e2]⟩
  · simp only [Heap.union, ra]
  · simp only [Heap.union, rf]
  · simp only [Heap.union, rm]

theorem matches_zeros {H H' : Heap} {m : Memory} {p : BitVec 64} {n : Nat} {c : BitVec 8}
    (hM : H.Matches m) (r : Rew H H')
    (hin : ∀ a, InRegion p n a → H'.phys a = some (.rw c) ∧ ∃ b, H.phys a = some (.rw b))
    (hout : ∀ a, ¬ InRegion p n a → H'.phys a = H.phys a) :
    H'.Matches (m.writeBytes p (List.replicate n c)) := by
  obtain ⟨_, ra, rf, rm⟩ := r
  obtain ⟨hM1, ⟨B, hB⟩, hM3⟩ := hM
  refine ⟨fun a c hc => ?_, ⟨B, fun γ hγ k => by rw [ra, rf]; exact hB γ hγ k⟩, fun a ha => ?_⟩
  · by_cases h : InRegion p n a
    · obtain ⟨h1, b, h2⟩ := hin a h
      rw [h1] at hc
      cases hc
      have := hM1 a _ h2
      simp only at this
      simp [zeros_read8, zeros_perm, zeros_isLazyFree, h, this.2.1]
    · rw [hout a h] at hc
      have := hM1 a c hc
      cases c <;> simpa [zeros_read8, zeros_perm, zeros_isLazyFree, h] using this
  · rw [rm] at ha
    rw [zeros_perm, zeros_isAnon]
    exact hM3 a ha

/-! ## The hook -/

/-- Writes `x2` copies of the low byte of `x1` at `x0` and returns to `x30`, leaving `x0`. -/
def hookMemset (s : State) : State :=
  (s.setMem (s.mem.writeBytes (s.readReg64 .x0)
    (List.replicate (s.readReg64 .x2).toNat ((s.readReg32 .x1).truncate 8)))).setPC (s.readReg64 .lr)

theorem hookMemset_ok : HookOk hookMemset VerifiedLibraries.Musl.cryptoMemsetSpec := by
  rintro ⟨p, c, n⟩ R s0 hrun ⟨H, hH, hM⟩ _
  obtain ⟨H1, hR, d1, rfl, ⟨hP, H2, -, rfl, ⟨rfl, hx0, hx1, hx2⟩,
    ⟨hReg, hS, d2, rfl, ⟨mm, rfl⟩, ⟨mS, hSh⟩⟩⟩, hRh⟩ := hH
  rw [empty_union] at d1 hM
  have hS_eq : hS = regionHeap (s0.sp - BitVec.ofNat 64 VerifiedLibraries.Musl.externStack)
      VerifiedLibraries.Musl.externStack mS := hSh
  have hn : n < 2 ^ 64 := by
    refine Nat.lt_of_not_le fun hle => ?_
    have hin : InRegion p n (s0.sp - BitVec.ofNat 64 VerifiedLibraries.Musl.externStack) := by
      unfold InRegion
      exact Nat.lt_of_lt_of_le (BitVec.isLt _) hle
    rcases d2.1 (s0.sp - BitVec.ofNat 64 VerifiedLibraries.Musl.externStack) with h | h | ⟨c, h, _⟩
    · simp [regionHeap, hin] at h
    · simp [hS_eq, regionHeap, InRegion, VerifiedLibraries.Musl.externStack] at h
    · simp [regionHeap, hin] at h
  have r0 : Rew (regionHeap p n mm) (zHeap c p n) := by
    refine ⟨fun a => ?_, rfl, rfl, rfl⟩
    by_cases h : InRegion p n a
    · exact Or.inr ⟨mm.read8 a, c, by simp [regionHeap, h], by simp [zHeap, h]⟩
    · left; simp [regionHeap, zHeap, h]
  have r1 := Rew.union_left hS r0
  have r2 := Rew.union_left hR r1
  have hmem : (hookMemset s0).mem = s0.mem.writeBytes p (List.replicate n c) := by
    simp only [hookMemset, hx0, hx1, hx2]; rfl
  have hd0 : Heap.empty.Disjoint (zHeap c p n) := by
    refine ⟨fun _ => Or.inl rfl, fun _ _ => Or.inl rfl, fun _ _ => Or.inl rfl, ?_,
      fun _ => Or.inl rfl⟩
    intro γ k oa v h
    rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  refine ⟨?_, rfl, Or.inl ⟨⟨rfl, rfl, hrun⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl⟩, ?_⟩⟩
  · intro a hfr
    rw [hmem]
    have hout : ¬ InRegion p n a := by
      intro h
      have := hM.1 a (.rw (mm.read8 a)) (by simp [Heap.union, regionHeap, h])
      simp only at this
      simp [Memory.Frozen, this.2.1, Perm.rw, Perm.frozen] at hfr
    simp [zeros_read8, zeros_perm, zeros_isLazyFree, zeros_isAnon, hout]
  · rw [hmem]
    refine ⟨((zHeap c p n).union hS).union hR,
      ⟨(zHeap c p n).union hS, hR, r1.disjoint d1, rfl,
        ⟨zHeap c p n, hS, r0.disjoint d2, rfl,
          ⟨Heap.empty, zHeap c p n, hd0, (empty_union _).symm, ⟨rfl, hx0⟩,
            zHeap_holds c n p (Nat.le_of_lt hn)⟩, ⟨mS, hSh⟩⟩, hRh⟩,
      matches_zeros hM r2 (fun a h => ⟨by simp [Heap.union, zHeap, h],
        mm.read8 a, by simp [Heap.union, regionHeap, h]⟩) (fun a h => by
          simp [Heap.union, zHeap, regionHeap, h])⟩

end AesGcmDebianNonvac.Fill
end

section
/-! Non-vacuity of `VerifiedLibraries.Musl.cryptoBcmpSpec`: a hook that compares the `x2` bytes at
`x0` and at `x1`, writes `0` (equal) or `1` (different) to `x0` and returns to `x30` meets the
contract. -/

open Arm64

namespace AesGcmDebianNonvac.Cmp

open AesGcmDebianNonvac.Hk

/-- `x0 := 0` if the `x2` bytes at `x0` and at `x1` agree, else `1`; returns to `x30`. -/
def hookMemcmp (s : State) : State :=
  (s.writeReg64 .x0
    (if s.mem.readBytes (s.readReg64 .x0) (s.readReg64 .x2).toNat =
        s.mem.readBytes (s.readReg64 .x1) (s.readReg64 .x2).toNat then 0#64 else 1#64)).setPC
    (s.readReg64 .lr)

theorem hookMemcmp_ok : HookOk hookMemcmp VerifiedLibraries.Musl.cryptoBcmpSpec := by
  rintro ⟨p, q, bs, cs⟩ R s0 hrun ⟨H, hH, hM⟩ _
  obtain ⟨H1, hR, d1, rfl, ⟨hP0, H2, -, rfl, ⟨rfl, hx0, hx1, hx2, hlen⟩,
    ⟨hPre, hS, d2, rfl, ⟨hp, hq, d3, rfl, hpH, hqH⟩, ⟨mS, hSh⟩⟩⟩, hRh⟩ := hH
  rw [empty_union] at d1 hM
  have hS_eq : hS = regionHeap (s0.sp - BitVec.ofNat 64 VerifiedLibraries.Musl.externStack)
      VerifiedLibraries.Musl.externStack mS := hSh
  have hn : bs.length < 2 ^ 64 :=
    lt_of_cover (h := hp.union hq) (a := p) d2
      (fun i hi => ⟨bs[i], union_phys_left (pts_phys bs p hp hpH i hi)⟩)
      (by rw [hS_eq]; exact stack_phys _ _)
  have rb : s0.mem.readBytes p bs.length = bs :=
    readBytes_eq _ bs p (fun i hi => matches_read hM (Or.inl
      (Sub.left _ (Sub.left _ (Sub.left _ (Sub.refl _))) _ _ (pts_phys bs p hp hpH i hi))))
  have rc : s0.mem.readBytes q bs.length = cs := by
    rw [← hlen]
    exact readBytes_eq _ cs q (fun i hi => matches_read hM (Or.inl
      (Sub.left _ (Sub.left _ (Sub.right d3 (Sub.refl _))) _ _ (pts_phys cs q hq hqH i hi))))
  have hnat : (s0.readReg64 .x2).toNat = bs.length := by
    rw [hx2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  have hv : (hookMemcmp s0).readReg64 .x0 = (if bs = cs then 0#64 else 1#64) := by
    show (s0.writeReg64 .x0 _).readReg64 .x0 = _
    rw [rd_x0, hx0, hx1, hnat, rb, rc]
  have hres : (hookMemcmp s0).readReg32 .x0 = 0#32 ↔ bs = cs := by
    show ((hookMemcmp s0).readReg64 .x0).truncate 32 = 0#32 ↔ bs = cs
    rw [hv]
    by_cases h : bs = cs
    · simp [h]
    · simp only [h, if_false, iff_false]
      decide
  refine ⟨fun a _ => ⟨rfl, rfl, rfl, rfl⟩, rfl, Or.inl ⟨⟨rfl, rfl, hrun⟩,
    ⟨rfl, rd_ne s0 _ 19#5 (by decide), rd_ne s0 _ 20#5 (by decide), rd_ne s0 _ 21#5 (by decide),
      rd_ne s0 _ 22#5 (by decide), rd_ne s0 _ 23#5 (by decide), rd_ne s0 _ 24#5 (by decide),
      rd_ne s0 _ 25#5 (by decide), rd_ne s0 _ 26#5 (by decide), rd_ne s0 _ 27#5 (by decide),
      rd_ne s0 _ 28#5 (by decide), rd_ne s0 _ 29#5 (by decide), rfl⟩, ?_⟩⟩
  exact ⟨((hp.union hq).union hS).union hR,
    ⟨(hp.union hq).union hS, hR, d1, rfl,
      ⟨hp.union hq, hS, d2, rfl,
        ⟨Heap.empty, hp.union hq, empty_disjoint _, rfl, ⟨rfl, hres⟩,
          ⟨hp, hq, d3, rfl, hpH, hqH⟩⟩, ⟨mS, hSh⟩⟩, hRh⟩, hM⟩

end AesGcmDebianNonvac.Cmp
end

section
/-! # Non-vacuity of the Debian OpenSSL AES-GCM contracts

`AesGcmDebian.exists_placement_hooks`: the placement `pl0` (`Placement.lean`), the hook table
`hooks0` (`memcpy` ↦ `Copy.hookMemcpy`, `memset` ↦ `Fill.hookMemset`, `CRYPTO_memcmp` ↦
`Cmp.hookMemcmp`, everything else none) and the capability word `0x1024` (bits 2, 5, 12) satisfy
`EnvOk` and `CapOk`. -/

namespace AesGcmDebianNonvac

open Arm64 Arm64.Obj AesGcmDebian

/-- The hook table. -/
def hooks0 (name : String) : Option (State → State) :=
  if name = "memcpy" then some Copy.hookMemcpy
  else if name = "memset" then some Fill.hookMemset
  else if name = "CRYPTO_memcmp" then some Cmp.hookMemcmp
  else none

theorem hooksOk : HooksOk hooks0 :=
  ⟨⟨⟨Copy.hookMemcpy, by simp [hooks0], Copy.hookMemcpy_ok_owned⟩,
    ⟨Copy.hookMemcpy, by simp [hooks0], Copy.hookMemcpy_ok_ro⟩⟩,
   ⟨Fill.hookMemset, by simp [hooks0], Fill.hookMemset_ok⟩,
   ⟨Cmp.hookMemcmp, by simp [hooks0], Cmp.hookMemcmp_ok⟩⟩

instance (a b : BitVec 64) (n : Nat) : Decidable (Link.InRange a b n) := by
  unfold Link.InRange; infer_instance

instance (b1 n1 b2 n2 : Nat) : Decidable (RangesDisjoint b1 n1 b2 n2) := by
  unfold RangesDisjoint; infer_instance

theorem externFns_inj : ∀ e₁ ∈ Link.PlacedLib.externFns opensslDebianAesGcmLib,
    ∀ e₂ ∈ Link.PlacedLib.externFns opensslDebianAesGcmLib, pl0.ρ e₁ = pl0.ρ e₂ → e₁ = e₂ := by
  decide +kernel

theorem linkOk : Link.PlacedLib.LinkOk opensslDebianAesGcmLib pl0 hooks0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e₁ h₁ e₂ h₂ h
    rw [externFns_inj e₁ h₁ e₂ h₂ h]
  · decide +kernel
  · decide +kernel
  · unfold Link.DataDisjoint; decide +kernel
  · decide +kernel

theorem envOk : EnvOk pl0 hooks0 :=
  ⟨placeable, gotLocalRelaxed, armcapUniform, hooksOk, linkOk⟩

end AesGcmDebianNonvac

end

section
/-! # The counterexample state

Placement and hooks: those of the non-vacuity proof (`AesGcmDebianNonvac`). Nine blocks of input at
`2^63 - 128`, so that the input straddles address `2^63`; a separate output buffer holding bytes that
differ from the expected plaintext. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmKdecDis

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian Fips197 Sp80038D AesGcmDebianNonvac

def inA : BitVec 64 := 0x7fffffffffffff80#64
def outA : BitVec 64 := 0x400000#64
def keyA : BitVec 64 := 0x210000#64
def xiA : BitVec 64 := 0x230000#64
def htA : BitVec 64 := 0x230020#64
def ivA : BitVec 64 := 0x211000#64
def spA : BitVec 64 := 0x7fff0000#64
def lrA : BitVec 64 := 0x60000#64

def keyB (kl : Nat) : List (BitVec 8) := List.replicate kl 0
def ksB (kl : Nat) : List (BitVec 8) :=
  expandedKey (keyB kl) ++ List.replicate (240 - 16 * (kl / 4 + 7)) 0 ++
    leBytes 4 (BitVec.ofNat 32 (kl / 4 + 6))
def xB : List (BitVec 8) := List.replicate 144 0
def xiB : List (BitVec 8) := List.replicate 16 0
def ivB : List (BitVec 8) := List.replicate 16 0
def htB : List (BitVec 8) := htable 0
def yB (kl : Nat) : List (BitVec 8) := gctr (keyB kl) (blockOfBytes ivB) xB
/-- The initial output: every byte the complement of the expected one. -/
def oB (kl : Nat) : List (BitVec 8) := (List.range 144).map fun i => ~~~((yB kl).getD i 0)

def gB (kl : Nat) : BulkGhost :=
  (some false, false, false, keyB kl, ksB kl, xB, oB kl, xiB, 0, ivB)

/-- The bytes the stores may change: the stack frame, `ivec`, `Xi`, the first eight output blocks. -/
def Wset (a : BitVec 64) : Prop :=
  (a - (spA - 80#64)).toNat < 80 ∨ (a - ivA).toNat < 16 ∨ (a - xiA).toNat < 16 ∨
    (a - outA).toNat < 128

instance : DecidablePred Wset := fun a => by unfold Wset; infer_instance

def dataRegs : List (BitVec 64 × List (BitVec 8)) :=
  opensslDebianAesGcmLib.data.map fun d => (pl0.ρ d.sym, opensslDebianAesGcmLib.patchedData pl0 d)

def regs (kl : Nat) : List (BitVec 64 × List (BitVec 8)) :=
  [(inA, xB), (outA, oB kl), (keyA, ksB kl), (xiA, xiB), (htA, htB), (ivA, ivB),
    (spA - 80#64, List.replicate 80 0)] ++ dataRegs

def Pg : Program := P pl0 hooks0

def inR (b : BitVec 64) (n : Nat) (a : BitVec 64) : Bool := decide ((a - b).toNat < n)

def byteAt (rs : List (BitVec 64 × List (BitVec 8))) (a : BitVec 64) : BitVec 8 :=
  match rs.find? fun r => inR r.1 r.2.length a with
  | some r => r.2.getD (a - r.1).toNat 0
  | none => 0

/-- The memory of the counterexample, given the region lengths `ls`. -/
def memOf (code : List (BitVec 8)) (rs : List (BitVec 64 × List (BitVec 8)))
    (ls : List (BitVec 64 × Nat)) : Memory :=
  Memory.ofFn
    (fun a => if inR pl0.base 66656 a then code.getD (a - pl0.base).toNat 0 else byteAt rs a)
    (fun a => if inR pl0.base 66656 a then some Perm.rx
      else if ls.any (fun l => inR l.1 l.2 a) then some Perm.rw else none)

/-- Base address and length of every region. -/
def lens : List (BitVec 64 × Nat) :=
  [(inA, 144), (outA, 144), (keyA, 244), (xiA, 16), (htA, 192), (ivA, 16), (spA - 80#64, 80),
    (0x120000#64, 48), (0x120100#64, 25), (0x120200#64, 128), (0x120300#64, 96)]

def m0 (kl : Nat) : Memory := memOf Pg.code (regs kl) lens

def r0 (k : BitVec 5) : BitVec 64 :=
  if k = 0#5 then inA else if k = 1#5 then 1152#64 else if k = 2#5 then outA
  else if k = 3#5 then xiA else if k = 4#5 then ivA else if k = 5#5 then keyA
  else if k = 30#5 then lrA else 0#64

def ps0 : PState := { n := false, z := true, c := false, v := true }

end AesGcmKdecDis
end

section
/-! # The counterexample state satisfies the precondition, and the contradiction at the end -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmKdecDis

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian Fips197 Sp80038D AesGcmDebianNonvac

/-! ## Ranges -/

/-- The range `[a, a + n)` misses `[b, b + len)`. -/
def Disj (a : BitVec 64) (n : Nat) (b : BitVec 64) (len : Nat) : Prop :=
  len ≤ (a - b).toNat ∧ (a - b).toNat + n ≤ 2 ^ 64

instance (a : BitVec 64) (n : Nat) (b : BitVec 64) (len : Nat) : Decidable (Disj a n b len) := by
  unfold Disj; infer_instance

theorem inR_false {a b : BitVec 64} {n len : Nat} (h : Disj a n b len) {k : Nat} (hk : k < n) :
    inR b len (a + BitVec.ofNat 64 k) = false := by
  obtain ⟨h1, h2⟩ := h
  have e : (a + BitVec.ofNat 64 k - b).toNat = (a - b).toNat + k := by
    have : a + BitVec.ofNat 64 k - b = (a - b) + BitVec.ofNat 64 k := by
      rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg]; ac_rfl
    rw [this, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (by omega)]
  unfold inR
  rw [decide_eq_false_iff_not, e]; omega

theorem inR_true (a : BitVec 64) {n k : Nat} (hk : k < n) (h : k < 2 ^ 64) :
    inR a n (a + BitVec.ofNat 64 k) = true := by
  unfold inR
  have : a + BitVec.ofNat 64 k - a = BitVec.ofNat 64 k := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  rw [decide_eq_true_iff, this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]; exact hk

/-! ## Reading the memory -/

theorem byteAt_split (pre post : List (BitVec 64 × List (BitVec 8))) (a : BitVec 64)
    (bs : List (BitVec 8)) (k : Nat) (hk : k < bs.length) (h64 : bs.length < 2 ^ 64)
    (hd : ∀ r ∈ pre, Disj a bs.length r.1 r.2.length) :
    byteAt (pre ++ (a, bs) :: post) (a + BitVec.ofNat 64 k) = bs[k] := by
  have hf : (pre ++ (a, bs) :: post).find? (fun r => inR r.1 r.2.length (a + BitVec.ofNat 64 k)) =
      some (a, bs) := by
    rw [List.find?_append, List.find?_eq_none.mpr (fun r hr => by rw [inR_false (hd r hr) hk]; simp),
      Option.none_or, List.find?_cons_of_pos]
    exact inR_true a hk (by omega)
  unfold byteAt
  rw [hf]
  have : a + BitVec.ofNat 64 k - a = BitVec.ofNat 64 k := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  simp only [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl

theorem readBytes_getElem (m : Memory) : ∀ (n : Nat) (a : BitVec 64) (k : Nat)
    (h : k < (m.readBytes a n).length), (m.readBytes a n)[k] = m.read8 (a + BitVec.ofNat 64 k)
  | 0, _, _, h => by simp [Memory.readBytes] at h
  | n + 1, a, 0, _ => by simp [Memory.readBytes]
  | n + 1, a, k + 1, h => by
    simp only [Memory.readBytes, List.getElem_cons_succ]
    rw [readBytes_getElem m n (a + 1#64) k, BitVec.add_assoc,
      show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add, Nat.add_comm 1]

/-- A region of the counterexample memory. -/
structure Good_region (m : Memory) (a : BitVec 64) (bs : List (BitVec 8)) : Prop where
  len : bs.length < 2 ^ 64
  bytes : ∀ k (hk : k < bs.length), m.read8 (a + BitVec.ofNat 64 k) = bs[k]
  perm : ∀ k < bs.length, m.perm (a + BitVec.ofNat 64 k) = some Perm.rw
  lazy : ∀ k < bs.length, m.isLazyFree (a + BitVec.ofNat 64 k) = false

theorem region_of (code : List (BitVec 8)) (rs pre post : List (BitVec 64 × List (BitVec 8)))
    (ls : List (BitVec 64 × Nat)) (a : BitVec 64) (bs : List (BitVec 8)) (n : Nat)
    (e : rs = pre ++ (a, bs) :: post) (hn : bs.length = n) (h64 : n < 2 ^ 64)
    (hmem : (a, n) ∈ ls) (hcode : Disj a n pl0.base 66656)
    (hd : ∀ r ∈ pre, Disj a n r.1 r.2.length) : Good_region (memOf code rs ls) a bs := by
  subst hn
  have hany : ∀ k < bs.length, ls.any (fun l => inR l.1 l.2 (a + BitVec.ofNat 64 k)) = true :=
    fun k hk => List.any_eq_true.mpr ⟨_, hmem, inR_true a hk (by omega)⟩
  refine ⟨h64, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · show (if inR pl0.base 66656 (a + BitVec.ofNat 64 k) then _ else byteAt rs _) = _
    rw [inR_false hcode hk, e]
    exact byteAt_split pre post a bs k hk h64 hd
  · unfold Memory.perm memOf Memory.ofFn
    simp only [inR_false hcode hk, hany k hk, Bool.false_eq_true, ↓reduceIte]
    rfl
  · unfold Memory.isLazyFree memOf Memory.ofFn
    simp only [inR_false hcode hk, hany k hk, Bool.false_eq_true, ↓reduceIte]
    rfl

theorem Good_region.readBytes {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)}
    (g : Good_region m a bs) : m.readBytes a bs.length = bs := by
  apply List.ext_getElem (readBytes_length _ _ _)
  intro k h1 h2
  rw [readBytes_getElem, g.bytes k h2]

/-! ## The separation-logic heap -/

theorem regionHeapRO_holds_bytes : ∀ (n : Nat) (a : BitVec 64) (m : Memory), n < 2 ^ 64 →
    (a ↦ᵣ m.readBytes a n).holds (regionHeapRO a n m) := by
  intro n
  induction n with
  | zero =>
    intro a m _
    show _ = _
    apply Heap.ext
    · funext y; simp [regionHeapRO, InRegion, Heap.empty]
    · rfl
    · rfl
    · rfl
  | succ n ih =>
    intro a m hn
    have key : ∀ y : BitVec 64, (y - a).toNat < n + 1 ↔ y = a ∨ (y - (a + 1#64)).toNat < n := by
      intro y
      have e : y - (a + 1#64) = (y - a) - 1#64 := by
        rw [BitVec.sub_sub]
      have h0 : y = a ↔ (y - a).toNat = 0 := by
        constructor
        · intro h; subst h; simp
        · intro h
          have h' : y - a = 0#64 := BitVec.eq_of_toNat_eq (by simpa using h)
          have := congrArg (· + a) h'
          simpa [BitVec.sub_add_cancel] using this
      have hlt := (y - a).isLt
      rw [e, h0, BitVec.toNat_sub (y - a) 1#64, BitVec.toNat_ofNat]
      omega
    have hne : ∀ y : BitVec 64, y = a → ¬ (y - (a + 1#64)).toNat < n := by
      intro y h h'
      subst h
      have : y - (y + 1#64) = -1#64 := by
        rw [← BitVec.sub_sub, BitVec.sub_self, BitVec.zero_sub]
      rw [this] at h'
      have e2 : (-1#64 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
      omega
    refine SepProp.holds_sepConj_iff.mpr ⟨Heap.singletonRO a (m.read8 a),
      regionHeapRO (a + 1#64) n m, ?_, ?_, rfl, ih _ _ (by omega)⟩
    · refine Heap.Disjoint.of_phys_left rfl rfl (fun y => ?_) rfl
      by_cases h : y = a
      · right; left
        show (if (y - (a + 1#64)).toNat < n then _ else none) = none
        rw [if_neg (hne y h)]
      · left; show (if y = a then _ else none) = none; rw [if_neg h]
    · apply Heap.ext
      · funext y
        show (if (y - a).toNat < n + 1 then some (HeapCell.ro (m.read8 y)) else none) =
          (match (if y = a then some (HeapCell.ro (m.read8 a)) else none) with
            | some b => some b
            | none => if (y - (a + 1#64)).toNat < n then some (HeapCell.ro (m.read8 y)) else none)
        by_cases h : y = a
        · rw [if_pos h, if_pos ((key y).mpr (Or.inl h)), h]
        · rw [if_neg h]
          show _ = if (y - (a + 1#64)).toNat < n then _ else none
          exact ite_congr (propext ⟨fun hh => ((key y).mp hh).resolve_left h,
            fun hh => (key y).mpr (Or.inr hh)⟩) (fun _ => rfl) (fun _ => rfl)
      · rfl
      · rfl
      · rfl

structure Piece where
  P : SepProp
  a : BitVec 64
  n : Nat
  ro : Bool

def Piece.heap (m : Memory) (p : Piece) : Heap :=
  if p.ro then regionHeapRO p.a p.n m else regionHeap p.a p.n m

def Piece.Ok (m : Memory) (p : Piece) : Prop :=
  p.P.holds (p.heap m) ∧ (p.heap m).Matches m

theorem piece_rw {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (g : Good_region m a bs) :
    Piece.Ok m ⟨a ↦ₛ bs, a, bs.length, false⟩ := by
  refine ⟨?_, ?_⟩
  · have := regionHeap_holds_bytes bs.length a m g.len
    rwa [g.readBytes] at this
  · refine ⟨fun x c h => ?_, ⟨0, fun _ _ _ => ⟨rfl, rfl⟩⟩, fun x h => by cases h⟩
    change (regionHeap a bs.length m).phys x = some c at h
    rw [regionHeap_phys] at h
    split at h
    · rename_i hx
      cases h
      have e : x = a + BitVec.ofNat 64 (x - a).toNat := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      refine ⟨rfl, ?_, ?_⟩
      · rw [e]; exact g.perm _ hx
      · rw [e]; exact g.lazy _ hx
    · cases h

theorem piece_ro {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (g : Good_region m a bs) :
    Piece.Ok m ⟨a ↦ᵣ bs, a, bs.length, true⟩ := by
  refine ⟨?_, ?_⟩
  · have := regionHeapRO_holds_bytes bs.length a m g.len
    rwa [g.readBytes] at this
  · refine ⟨fun x c h => ?_, ⟨0, fun _ _ _ => ⟨rfl, rfl⟩⟩, fun x h => by cases h⟩
    change (if (x - a).toNat < bs.length then some (HeapCell.ro (m.read8 x)) else none) = some c at h
    split at h
    · rename_i hx
      cases h
      have e : x = a + BitVec.ofNat 64 (x - a).toNat := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      refine ⟨rfl, ?_, ?_⟩
      · rw [e, g.perm _ hx]; rfl
      · rw [e]; exact g.lazy _ hx
    · cases h

theorem piece_phys {m : Memory} {p : Piece} {x : BitVec 64} (h : (p.heap m).phys x ≠ none) :
    (x - p.a).toNat < p.n := by
  unfold Piece.heap at h
  split at h
  · change (if (x - p.a).toNat < p.n then _ else none) ≠ none at h
    by_contra hc; rw [if_neg hc] at h; exact h rfl
  · rw [regionHeap_phys] at h
    by_contra hc; rw [if_neg hc] at h; exact h rfl

theorem piece_ghost (m : Memory) (p : Piece) :
    (p.heap m).auth = (fun _ _ => none) ∧ (p.heap m).frag = (fun _ _ => none) ∧
      (p.heap m).mapped = (fun _ => false) := by
  unfold Piece.heap
  split <;> exact ⟨rfl, rfl, rfl⟩

def conj (L : List Piece) : SepProp := L.foldr (fun p Q => p.P ∗ Q) SepProp.emp

theorem all_sat (m : Memory) : ∀ (L : List Piece), (∀ p ∈ L, p.Ok m) →
    L.Pairwise (fun p q => Disj p.a p.n q.a q.n) →
    ∃ h : Heap, (conj L).holds h ∧ h.Matches m ∧
      (∀ x, h.phys x ≠ none → ∃ p ∈ L, (x - p.a).toNat < p.n) := by
  intro L
  induction L with
  | nil =>
    intro _ _
    exact ⟨Heap.empty, rfl, Heap.Matches.empty m, fun x h => absurd rfl h⟩
  | cons p L ih =>
    intro hok hd
    rw [List.pairwise_cons] at hd
    obtain ⟨h2, hh, hm, hdom⟩ := ih (fun q hq => hok q (List.mem_cons_of_mem _ hq)) hd.2
    obtain ⟨hp, hpm⟩ := hok p (List.mem_cons_self ..)
    have hdis : (p.heap m).Disjoint h2 := by
      obtain ⟨g1, g2, g3⟩ := piece_ghost m p
      refine Heap.Disjoint.of_phys_left g1 g2 (fun x => ?_) g3
      by_cases h1 : (p.heap m).phys x = none
      · exact Or.inl h1
      · by_cases h3 : h2.phys x = none
        · exact Or.inr (Or.inl h3)
        · exfalso
          have hx := piece_phys h1
          obtain ⟨q, hq, hxq⟩ := hdom x h3
          have e : x = p.a + BitVec.ofNat 64 (x - p.a).toNat := by
            rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
          have := inR_false (hd.1 q hq) hx
          rw [← e] at this
          unfold inR at this
          rw [decide_eq_false_iff_not] at this
          exact this hxq
    refine ⟨(p.heap m).union h2,
      SepProp.holds_sepConj_iff.mpr ⟨_, _, hdis, rfl, hp, hh⟩, Heap.Matches.union hpm hm,
      fun x h => ?_⟩
    by_cases h1 : (p.heap m).phys x = none
    · have h3 : h2.phys x ≠ none := by
        intro h3
        apply h
        show (match (p.heap m).phys x with | some b => some b | none => h2.phys x) = none
        rw [h1]; exact h3
      obtain ⟨q, hq, hxq⟩ := hdom x h3
      exact ⟨q, List.mem_cons_of_mem _ hq, hxq⟩
    · exact ⟨p, List.mem_cons_self .., piece_phys h1⟩

end AesGcmKdecDis
end

section
/-! # From a safe run to the disproof -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmKdecDis

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian Fips197 Sp80038D AesGcmDebianNonvac

/-! ## Lengths -/

theorem len_ks (kl : Nat) (hkl : kl = 16 ∨ kl = 24 ∨ kl = 32) : (ksB kl).length = 244 := by
  rcases hkl with rfl | rfl | rfl <;> decide +kernel

theorem ksOk (kl : Nat) (hkl : kl = 16 ∨ kl = 24 ∨ kl = 32) : KeySchedOk (keyB kl) (ksB kl) := by
  rcases hkl with rfl | rfl | rfl <;>
    exact ⟨by unfold KeyLenOk keyB; decide, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem encrypt_len {key ks : List (BitVec 8)} (h : KeySchedOk key ks) (p : List (BitVec 8)) :
    (encrypt key p).length = 16 := by
  obtain ⟨hk, hl, ht, _⟩ := h
  have hr : rounds key.length ≤ 14 := by rcases hk with h | h | h <;> simp [rounds, h]
  have he : (expandedKey key).length = 16 * (rounds key.length + 1) := by
    rw [← ht, List.length_take, hl]; omega
  unfold encrypt cipher
  simp only [xorBytes, List.length_zipWith, List.length_take, List.length_drop, he]
  have : ∀ l : List (BitVec 8), (shiftRows l).length = 16 := fun l => by simp [shiftRows]
  rw [this]; omega

theorem len_y (kl : Nat) (hkl : kl = 16 ∨ kl = 24 ∨ kl = 32) : (yB kl).length = 144 := by
  have h := ksOk kl hkl
  have gen : ∀ (L : List (List (BitVec 8))) (acc : List (BitVec 8)) (c : BitVec 128),
      (∀ b ∈ L, b.length = 16) →
      (L.foldl (fun (acc : List (BitVec 8) × BitVec 128) Xi =>
        (acc.1 ++ Fips197.xorBytes Xi (Fips197.encrypt (keyB kl) (bytesOfBlock acc.2)),
          inc32 acc.2)) (acc, c)).1.length = acc.length + 16 * L.length := by
    intro L
    induction L with
    | nil => intro acc c _; simp
    | cons b L ih =>
      intro acc c hb
      rw [List.foldl_cons, ih _ _ (fun x hx => hb x (List.mem_cons_of_mem _ hx))]
      simp only [List.length_append, xorBytes, List.length_zipWith, encrypt_len h,
        hb b (List.mem_cons_self ..), List.length_cons]
      omega
  have hc : chunks16 xB = List.replicate 9 (List.replicate 16 0) := by decide +kernel
  unfold yB gctr
  rw [gen _ _ _ (by rw [hc]; intro b hb; rw [(List.mem_replicate.mp hb).2]; simp), hc]
  simp

/-! ## The data objects -/

theorem data_ro : opensslDebianAesGcmLib.data.map (·.readOnly) = [true, true, true, false] := by
  decide +kernel

theorem data_places : dataRegs.map (fun r => (r.1, r.2.length)) =
    [(0x120000#64, 48), (0x120100#64, 25), (0x120200#64, 128), (0x120300#64, 96)] := by
  decide +kernel

theorem dataInit_eq : ∃ a b c d : BitVec 64 × List (BitVec 8), dataRegs = [a, b, c, d] ∧
    opensslDebianAesGcmLib.dataInit pl0 =
      ((a.1 ↦ᵣ a.2) ∗ (b.1 ↦ᵣ b.2) ∗ (c.1 ↦ᵣ c.2) ∗ (d.1 ↦ₛ d.2)) := by
  have hro := data_ro
  obtain ⟨a, b, c, d, h⟩ : ∃ a b c d, opensslDebianAesGcmLib.data = [a, b, c, d] := by
    have hl := congrArg List.length hro
    rw [List.length_map] at hl
    generalize opensslDebianAesGcmLib.data = l at hl ⊢
    match l, hl with
    | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
  rw [h] at hro
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hro
  obtain ⟨ha, hb, hc, hd⟩ := hro
  refine ⟨_, _, _, _, by unfold dataRegs; rw [h]; rfl, ?_⟩
  unfold PlacedLib.dataInit
  rw [h]
  simp only [List.map_cons, List.map_nil, ha, hb, hc, hd, if_true, Bool.false_eq_true, if_false,
    sepAll]

/-! ## Regions -/

theorem region (kl : Nat) (hkl : kl = 16 ∨ kl = 24 ∨ kl = 32) (i : Nat) (a : BitVec 64) (n : Nat)
    (bs : List (BitVec 8)) (hr : (regs kl)[i]? = some (a, bs)) (hn : bs.length = n)
    (hl : lens[i]? = some (a, n)) (h64 : n < 2 ^ 64) (hcode : Disj a n pl0.base 66656)
    (hd : ∀ r ∈ lens.take i, Disj a n r.1 r.2) : Good_region (m0 kl) a bs := by
  have hlen : (regs kl).map (fun r => (r.1, r.2.length)) = lens := by
    unfold regs lens
    rw [List.map_append, data_places]
    simp only [List.map_cons, List.map_nil, len_ks kl hkl, show (oB kl).length = 144 by simp [oB]]
    rfl
  obtain ⟨hi, hr'⟩ := List.getElem?_eq_some_iff.mp hr
  refine region_of Pg.code (regs kl) ((regs kl).take i) ((regs kl).drop (i + 1)) lens a bs n
    ?_ hn h64 (List.mem_of_getElem? hl) hcode (fun r hr2 => ?_)
  · rw [← hr', List.getElem_cons_drop, List.take_append_drop]
  · have : (r.1, r.2.length) ∈ lens.take i := by
      rw [← hlen, ← List.map_take]; exact List.mem_map_of_mem hr2
    exact hd _ this

theorem code_loaded_gen (p : Program) (hb : p.base = pl0.base) (hl : p.code.length = 66656)
    (rs : List (BitVec 64 × List (BitVec 8))) (ls : List (BitVec 64 × Nat)) :
    p.CodeLoaded (memOf p.code rs ls) := by
  unfold Program.CodeLoaded
  refine ⟨by rw [hb]; decide, by rw [hb]; rw [show pl0.base.toNat = 0x100000 from rfl]; omega,
    fun i hi => ?_⟩
  have hi' : i < 66656 := by omega
  rw [hb]
  have hin : inR pl0.base 66656 (pl0.base + BitVec.ofNat 64 i) = true := inR_true _ hi' (by omega)
  have e : pl0.base + BitVec.ofNat 64 i - pl0.base = BitVec.ofNat 64 i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  refine ⟨?_, ?_, ?_⟩
  · unfold Memory.read8 memOf Memory.ofFn
    simp only [hin, ↓reduceIte, e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  · unfold Memory.perm memOf Memory.ofFn
    simp only [hin, ↓reduceIte]
    rfl
  · unfold Memory.isLazyFree memOf Memory.ofFn
    simp only [hin, ↓reduceIte]
    rfl

theorem code_loaded (kl : Nat) : Pg.CodeLoaded (m0 kl) :=
  code_loaded_gen Pg rfl (by unfold Pg; rw [prog_code, patched_length]) (regs kl) lens

theorem stack_of (s : State) (hs : s.sp = spA) :
    ((spA - 80#64) ↦ₛ List.replicate 80 0) ⊢ stackFrame s 80 := by
  have h := bytes_entails_memRegion (spA - 80#64) (List.replicate 80 0)
  rw [List.length_replicate] at h
  unfold stackFrame
  rw [hs]
  exact h

/-! ## Fetching along the run -/

theorem code_loaded_of {p : Program} {m m' : Memory} (h : p.CodeLoaded m)
    (hc : ∀ a, m.perm a = some Perm.rx → m'.cells a = m.cells a) : p.CodeLoaded m' := by
  unfold Program.CodeLoaded at h ⊢
  refine ⟨h.1, h.2.1, fun i hi => ?_⟩
  obtain ⟨e1, e2, e3⟩ := h.2.2 i hi
  have hcl := hc _ e2
  simp only [Memory.read8, Memory.perm, Memory.isLazyFree, hcl] at e1 e2 e3 ⊢
  exact ⟨e1, e2, e3⟩

theorem cl {kl : Nat} {m : Memory} (hI : Inv Wset (m0 kl) m) : Pg.CodeLoaded m := by
  refine code_loaded_of (code_loaded kl) (fun a ha => hI.frame a (fun hw => ?_))
  have hin : inR pl0.base 66656 a = true := by
    by_contra hc
    rw [Bool.not_eq_true] at hc
    unfold Memory.perm m0 memOf Memory.ofFn at ha
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at ha
    cases h : lens.any (fun l => inR l.1 l.2 a) <;> rw [h] at ha
    · exact nomatch ha
    · have : (some Perm.rw.rwx : Option Perm) = some Perm.rx := ha
      exact absurd this (by decide)
  unfold inR at hin
  rw [decide_eq_true_iff, BitVec.toNat_sub] at hin
  unfold Wset at hw
  have e1 : pl0.base.toNat = 0x100000 := rfl
  have e2 : spA.toNat = 0x7fff0000 := rfl
  have e2' : (80#64 : BitVec 64).toNat = 80 := rfl
  have e3 : ivA.toNat = 0x211000 := rfl
  have e4 : xiA.toNat = 0x230000 := rfl
  have e5 : outA.toNat = 0x400000 := rfl
  have := a.isLt
  rw [e1] at hin
  simp only [BitVec.toNat_sub, e2, e2', e3, e4, e5] at hw
  omega

theorem fet {kl : Nat} {m : Memory} (hI : Inv Wset (m0 kl) m) {F : Nat} {W : List (BitVec 32)}
    (S : Slice F W)
    (R : (opensslDebianAesGcmText.relocs.all fun r => decide (r.off < F ∨ F + 4 * W.length ≤ r.off)) =
      true) (i off : Nat) (w : BitVec 32) (ins : Instr) (pc : BitVec 64) (hw : W[i]? = some w)
    (hoff : off = F + 4 * i ∧ off % 4 = 0 ∧ off + 4 ≤ 66656) (hd : decode w = some ins)
    (hpc : pc = pl0.base + BitVec.ofNat 64 off) : Pg.fetchMem m pc = some ins := by
  have hi : i < W.length := (List.getElem?_eq_some_iff.mp hw).1
  subst hpc
  exact fetch_slice AesGcmDebianNonvac.placeable (cl hI) S i off hw hoff
    (relocAt_none_of_range (len := 4 * W.length) R (by omega) (by omega)) hd

theorem ext_lr : Pg.externAt? lrA = none := by
  unfold Pg
  rw [prog_externAt, findSome_none, findSome_none]
  · rfl
  · have h : ∀ x ∈ opensslDebianAesGcmText.symbols,
        (x.2 == (lrA - pl0.base).toNat) = false := by decide +kernel
    intro x hx
    simp only [h x hx, Bool.false_eq_true, ↓reduceIte]
  · have h : ∀ x ∈ (opensslDebianAesGcmText.externs.map fun e' =>
        (e', (pl0.ρ e' - pl0.base).toNat)), (x.2 == (lrA - pl0.base).toNat) = false := by
      decide +kernel
    intro x hx
    simp only [h x hx, Bool.false_eq_true, ↓reduceIte]

theorem fetch_lr {kl : Nat} {m : Memory} (hI : Inv Wset (m0 kl) m) : Pg.fetchMem m lrA = none := by
  have hp : m.perm lrA = none := by
    have h1 : m.cells lrA = (m0 kl).cells lrA := hI.frame _ (by decide +kernel)
    have h2 : (m0 kl).perm lrA = none := by
      unfold Memory.perm m0 memOf Memory.ofFn
      have a : inR pl0.base 66656 lrA = false := by decide
      have b : (lens.any fun l => inR l.1 l.2 lrA) = false := by decide
      simp only [a, b, Bool.false_eq_true, ↓reduceIte]
    unfold Memory.perm at h2 ⊢
    rw [h1]; exact h2
  have hx : m.canExec lrA 4 = false := by
    simp only [Memory.canExec, Memory.allPerm, hp]
    rfl
  unfold Program.fetchMem
  simp [ext_lr, hx]

theorem finish {kl : Nat} {s : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} (hI : Inv Wset (m0 kl) m) :
    Safe Pg Wset (m0 kl) lrA (mkS s lrA r sp ps m v) :=
  safe_end hI (fetch_lr hI) ext_lr

/-! ## The disproof -/

theorem disproof_of (kl : Nat) (hkl : kl = 16 ∨ kl = 24 ∨ kl = 32) (name : String) (K : Nat)
    (hsym : lookup name opensslDebianAesGcmText.symbols = some K)
    (hsafe : ∀ s : State, s.status = .Running → Safe Pg Wset (m0 kl) lrA
      (mkS s (pl0.base + BitVec.ofNat 64 K) r0 spA ps0 (m0 kl) (fun _ => 0))) :
    ¬ publicOk name (fun _ => kernelSpec kl false) := by
  intro h
  let sb : State := { (default : State) with status := .Running }
  let s0 : State := mkS sb (pl0.base + BitVec.ofNat 64 K) r0 spA ps0 (m0 kl) (fun _ => 0)
  obtain ⟨a, b, c, d, hdr, hdi⟩ := dataInit_eq
  have gd : ∀ i x, (regs kl)[7 + i]? = some x → dataRegs[i]? = some x := by
    intro i x hx
    unfold regs at hx
    rw [List.getElem?_append_right (by simp)] at hx
    simpa using hx
  have hpl := data_places
  rw [hdr] at hpl
  simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at hpl
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩⟩ := hpl
  have reg7 : ∀ (i : Nat) (x : BitVec 64 × List (BitVec 8)), dataRegs[i]? = some x →
      (regs kl)[7 + i]? = some x := by
    intro i x hx
    unfold regs
    rw [List.getElem?_append_right (by simp)]
    simpa using hx
  have Ra : Good_region (m0 kl) a.1 a.2 :=
    region kl hkl 7 a.1 48 a.2 (reg7 0 a (by rw [hdr]; rfl)) a2 (by rw [a1]; rfl) (by omega)
      (by rw [a1]; decide +kernel) (by rw [a1]; decide +kernel)
  have Rb : Good_region (m0 kl) b.1 b.2 :=
    region kl hkl 8 b.1 25 b.2 (reg7 1 b (by rw [hdr]; rfl)) b2 (by rw [b1]; rfl) (by omega)
      (by rw [b1]; decide +kernel) (by rw [b1]; decide +kernel)
  have Rc : Good_region (m0 kl) c.1 c.2 :=
    region kl hkl 9 c.1 128 c.2 (reg7 2 c (by rw [hdr]; rfl)) c2 (by rw [c1]; rfl) (by omega)
      (by rw [c1]; decide +kernel) (by rw [c1]; decide +kernel)
  have Rd : Good_region (m0 kl) d.1 d.2 :=
    region kl hkl 10 d.1 96 d.2 (reg7 3 d (by rw [hdr]; rfl)) d2 (by rw [d1]; rfl) (by omega)
      (by rw [d1]; decide +kernel) (by rw [d1]; decide +kernel)
  have hox : (oB kl).length = 144 := by simp [oB]
  have hxx : xB.length = 144 := by simp [xB]
  have R0 : Good_region (m0 kl) inA xB :=
    region kl hkl 0 inA 144 xB rfl hxx rfl (by omega) (by decide +kernel) (by decide +kernel)
  have R1 : Good_region (m0 kl) outA (oB kl) :=
    region kl hkl 1 outA 144 (oB kl) rfl hox rfl (by omega) (by decide +kernel) (by decide +kernel)
  have R2 : Good_region (m0 kl) keyA (ksB kl) :=
    region kl hkl 2 keyA 244 (ksB kl) rfl (len_ks kl hkl) rfl (by omega) (by decide +kernel)
      (by decide +kernel)
  have R3 : Good_region (m0 kl) xiA xiB :=
    region kl hkl 3 xiA 16 xiB rfl (by decide) rfl (by omega) (by decide +kernel) (by decide +kernel)
  have R4 : Good_region (m0 kl) htA htB :=
    region kl hkl 4 htA 192 htB rfl (by decide +kernel) rfl (by omega) (by decide +kernel)
      (by decide +kernel)
  have R5 : Good_region (m0 kl) ivA ivB :=
    region kl hkl 5 ivA 16 ivB rfl (by decide) rfl (by omega) (by decide +kernel) (by decide +kernel)
  have R6 : Good_region (m0 kl) (spA - 80#64) (List.replicate 80 0) :=
    region kl hkl 6 (spA - 80#64) 80 _ rfl (by simp) rfl (by omega) (by decide +kernel)
      (by decide +kernel)
  let L : List Piece :=
    [⟨inA ↦ₛ xB, inA, 144, false⟩, ⟨outA ↦ₛ oB kl, outA, 144, false⟩,
     ⟨keyA ↦ₛ ksB kl, keyA, 244, false⟩, ⟨xiA ↦ₛ xiB, xiA, 16, false⟩,
     ⟨htA ↦ₛ htB, htA, 192, false⟩, ⟨ivA ↦ₛ ivB, ivA, 16, false⟩,
     ⟨stackFrame s0 80, spA - 80#64, 80, false⟩,
     ⟨a.1 ↦ᵣ a.2, a.1, 48, true⟩, ⟨b.1 ↦ᵣ b.2, b.1, 25, true⟩, ⟨c.1 ↦ᵣ c.2, c.1, 128, true⟩,
     ⟨d.1 ↦ₛ d.2, d.1, 96, false⟩]
  have prw : ∀ (x : BitVec 64) (bs : List (BitVec 8)) (n : Nat), Good_region (m0 kl) x bs →
      bs.length = n → Piece.Ok (m0 kl) ⟨x ↦ₛ bs, x, n, false⟩ := by
    intro x bs n g e; subst e; exact piece_rw g
  have pro : ∀ (x : BitVec 64) (bs : List (BitVec 8)) (n : Nat), Good_region (m0 kl) x bs →
      bs.length = n → Piece.Ok (m0 kl) ⟨x ↦ᵣ bs, x, n, true⟩ := by
    intro x bs n g e; subst e; exact piece_ro g
  have hstk : Piece.Ok (m0 kl) ⟨stackFrame s0 80, spA - 80#64, 80, false⟩ := by
    obtain ⟨h1, h2⟩ := prw _ _ 80 R6 (by simp)
    exact ⟨SepProp.entails_iff.mp (stack_of s0 rfl) _ h1, h2⟩
  have hok : ∀ p ∈ L, p.Ok (m0 kl) := by
    intro p hp
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prw _ _ _ R0 hxx
    · exact prw _ _ _ R1 hox
    · exact prw _ _ _ R2 (len_ks kl hkl)
    · exact prw _ _ _ R3 (by decide)
    · exact prw _ _ _ R4 (by decide +kernel)
    · exact prw _ _ _ R5 (by decide)
    · exact hstk
    · exact pro _ _ _ Ra a2
    · exact pro _ _ _ Rb b2
    · exact pro _ _ _ Rc c2
    · exact prw _ _ _ Rd d2
  have hpw : L.Pairwise (fun p q => Disj p.a p.n q.a q.n) := by
    have : (L.map fun p => (p.a, p.n)) = lens := by
      simp only [L, List.map_cons, List.map_nil, a1, b1, c1, d1, lens]
    have h2 : lens.Pairwise (fun p q => Disj p.1 p.2 q.1 q.2) := by decide +kernel
    rw [← this, List.pairwise_map] at h2
    exact h2
  obtain ⟨hp, hh, hm, _⟩ := all_sat (m0 kl) L hok hpw
  have hsat : (m0 kl) ⊨ conj L := SepProp.satisfies_iff.mpr ⟨hp, hh, hm⟩
  have hbulk : BulkOk kl (gB kl) := by
    refine ⟨ksOk kl hkl, Or.inr (by simp [keyB]), by simp [xB], by simp [xB], by simp [oB, xB],
      by simp [xiB], by simp [ivB]⟩
  have hpre : s0.mem ⊨ (withData pl0 (kernelSpec kl false)).pre (gB kl) s0 ∗ SepProp.emp := by
    have e : (withData pl0 (kernelSpec kl false)).pre (gB kl) s0 ∗ SepProp.emp =
        (⌜BulkOk kl (gB kl) ∧ (s0.readReg64 .x1).toNat = 8 * (gB kl).input.length⌝ ∗ conj L) := by
      show ((⌜_⌝ ∗ (((inA ↦ₛ xB) ∗ (outA ↦ₛ oB kl)) ∗ (xiA ↦ₛ xiB) ∗ (htA ↦ₛ htB) ∗ (ivA ↦ₛ ivB) ∗
        (keyA ↦ₛ ksB kl)) ∗ stackFrame s0 80) ∗ opensslDebianAesGcmLib.dataInit pl0) ∗
          SepProp.emp = _
      rw [hdi]
      simp only [conj, L, List.foldr_cons, List.foldr_nil, sepConj_emp, sepConj_assoc]
      ac_rfl
    rw [e]
    refine sat_pure_sep.mpr ⟨⟨hbulk, ?_⟩, hsat⟩
    show (1152#64 : BitVec 64).toNat = 8 * xB.length
    rw [hxx]; rfl
  have hrun := h.2.2 pl0 hooks0 envOk (gB kl) SepProp.emp s0
    (by rw [fnAddr_of hsym]; rfl) rfl hpre (show ((spA &&& 0b1111#64) == 0#64) = true by decide)
  obtain ⟨sf, hst, hout⟩ := hrun (code_loaded kl)
  rcases hout with ⟨hret, _, hpost⟩ | ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩
  rotate_left
  · exact (sat_pure_sep.mp hf).1
  · exact (sat_pure_sep.mp hf).1
  · exact (sat_pure_sep.mp hf).1
  obtain ⟨hpc, _, hr⟩ := hret
  have hI : Inv Wset (m0 kl) sf.mem := hsafe sb rfl sf hst hr (by rw [hpc]; rfl)
  obtain ⟨F, hF⟩ : ∃ F : SepProp, sf.mem ⊨ (outA ↦ₛ yB kl) ∗ F := by
    have e : ∃ F : SepProp, (withData pl0 (kernelSpec kl false)).post (gB kl) s0 sf ∗ SepProp.emp =
        ((outA ↦ₛ yB kl) ∗ F) := by
      refine ⟨⌜(sf.readReg64 .x0).toNat = (gB kl).input.length⌝ ∗ (inA ↦ₛ xB) ∗
        (xiA ↦ₛ ghashFrom 0 xiB xB) ∗ (htA ↦ₛ htB) ∗
        (ivA ↦ₛ bytesOfBlock (incN (xB.length / 16) (blockOfBytes ivB))) ∗ (keyA ↦ₛ ksB kl) ∗
        stackFrame s0 80 ∗ opensslDebianAesGcmLib.dataInit pl0, ?_⟩
      have ey : gctr (keyB kl) (blockOfBytes ivB) xB = yB kl := rfl
      have x0 : s0.readReg64 .x0 = inA := rfl
      have x2 : s0.readReg64 .x2 = outA := rfl
      have x3 : s0.readReg64 .x3 = xiA := rfl
      have x4 : s0.readReg64 .x4 = ivA := rfl
      have x5 : s0.readReg64 .x5 = keyA := rfl
      have x32 : xiA + 32#64 = htA := by decide
      have eh : htable 0 = htB := rfl
      simp only [withData, kernelSpec, bulkMemPost, gB, ioPost, bytesIn, Bool.false_eq_true,
        if_false, ey, sepConj_emp, sepConj_assoc, BulkGhost.input, x0, x2, x3, x4, x5, x32, eh]
      ac_rfl
    obtain ⟨F, e⟩ := e
    exact ⟨F, e ▸ hpost⟩
  have hy := len_y kl hkl
  have h1 := (sat_bytes_read hF 128 (by omega)).1
  have h2 : sf.mem.read8 (outA + BitVec.ofNat 64 128) =
      (m0 kl).read8 (outA + BitVec.ofNat 64 128) := by
    unfold Memory.read8
    rw [hI.frame _ (by decide +kernel)]
  rw [h2, R1.bytes 128 (by omega)] at h1
  have h3 : (oB kl)[128]'(by omega) = ~~~((yB kl)[128]'(by omega)) := by
    simp only [oB, List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  rw [h3] at h1
  have ne : ∀ z : BitVec 8, ~~~z ≠ z := by decide +kernel
  exact ne _ h1

end AesGcmKdecDis
end

section
/-! # One step lemma for each addressing shape of the loads and stores on the path -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmKdecDis

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian

section
variable {p : Program} {W : BitVec 64 → Prop} {m0 : Memory} {lr : BitVec 64} {s0 : State}
  {pc pc' : BitVec 64} {r r' : BitVec 5 → BitVec 64} {sp sp' : BitVec 64} {ps : PState}
  {m : Memory} {v : BitVec 5 → BitVec 128}

theorem via {i : Instr} {t : State} (hf : p.fetchMem m pc = some i) (hg : Good i)
    (hok : Ok i (mkS s0 pc r sp ps m v)) (he : eff i (mkS s0 pc r sp ps m v) = t)
    (hI : Inv W m0 m) (k : Safe p W m0 lr t) : Safe p W m0 lr (mkS s0 pc r sp ps m v) := by
  refine safe_step hI hf ?_
  unfold Program.evalInst
  rw [(hg _ _ hok).1, he]; exact k

theorem al_sp (h : (sp &&& 0b1111#64) = 0#64) (off : BitVec 64) :
    checkAddrSPAligned (mkS s0 pc r sp ps m v) (.Offset .sp off) = true ∧
    checkAddrSPAligned (mkS s0 pc r sp ps m v) (.PreIndex .sp off) = true ∧
    checkAddrSPAligned (mkS s0 pc r sp ps m v) (.PostIndex .sp off) = true := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [checkAddrSPAligned, checkRegSPAligned, State.spAligned, mkS, h, AddrMode.baseReg]

theorem al_gpr (n : BitVec 5) (off : BitVec 64) :
    checkAddrSPAligned (mkS s0 pc r sp ps m v) (.Offset (.gpr n) off) = true ∧
    checkAddrSPAligned (mkS s0 pc r sp ps m v) (.PostIndex (.gpr n) off) = true := by
  refine ⟨?_, ?_⟩ <;> simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg]

theorem ldr_off {sz : SimdMemSize} {vt n : BitVec 5} {off : BitVec 64}
    (hf : p.fetchMem m pc = some (.ldrSimd sz vt (.Offset (.gpr n) off))) (hn : n ≠ 31#5)
    (hr : m.canRead (r n + off) sz.bytes = true) (hpc : pc + 4#64 = pc') (hI : Inv W m0 m)
    (k : ∀ v', Safe p W m0 lr (mkS s0 pc' r sp ps m v')) :
    Safe p W m0 lr (mkS s0 pc r sp ps m v) := by
  have e : (evalAddrMode (mkS s0 pc r sp ps m v) (.Offset (.gpr n) off)).1 = r n + off := by
    simp [evalAddrMode, State.readReg64, State.readReg, RegFile.read, mkS, hn]
  subst hpc
  refine via hf (good_ldr _ _ _) ⟨(al_gpr n off).1, by rw [e]; exact hr⟩ (t := mkS s0 (pc + 4#64) r sp ps m
    (eff (.ldrSimd sz vt (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v)).vregs.regs) ?_ hI (k _)
  simp [eff, evalAddrMode, wbk]; rfl

theorem ldr_post {sz : SimdMemSize} {vt n : BitVec 5} {off : BitVec 64}
    (hf : p.fetchMem m pc = some (.ldrSimd sz vt (.PostIndex (.gpr n) off))) (hn : n ≠ 31#5)
    (hr : m.canRead (r n) sz.bytes = true) (hpc : pc + 4#64 = pc')
    (hr' : ∀ j, upd r n (r n + off) j = r' j) (hI : Inv W m0 m)
    (k : ∀ v', Safe p W m0 lr (mkS s0 pc' r' sp ps m v')) :
    Safe p W m0 lr (mkS s0 pc r sp ps m v) := by
  have e : (evalAddrMode (mkS s0 pc r sp ps m v) (.PostIndex (.gpr n) off)).1 = r n := by
    simp [evalAddrMode, State.readReg64, State.readReg, RegFile.read, mkS, hn]
  subst hpc
  obtain rfl := funext hr'
  refine via hf (good_ldr _ _ _) ⟨(al_gpr n off).2, by rw [e]; exact hr⟩ (t := mkS s0 (pc + 4#64)
    (upd r n (r n + off)) sp ps m
    (eff (.ldrSimd sz vt (.PostIndex (.gpr n) off)) (mkS s0 pc r sp ps m v)).vregs.regs) ?_ hI (k _)
  simp [eff, evalAddrMode, wbk, State.readReg64, State.readReg, RegFile.read, mkS, State.writeReg64, State.writeReg, hn]
  rfl

theorem ldp_off {a b n : BitVec 5} {off : BitVec 64}
    (hf : p.fetchMem m pc = some (.ldpSimd .Q128 a b (.Offset (.gpr n) off))) (hn : n ≠ 31#5)
    (h1 : m.canRead (r n + off) 16 = true) (h2 : m.canRead (r n + off + 16#64) 16 = true)
    (hpc : pc + 4#64 = pc') (hI : Inv W m0 m)
    (k : ∀ v', Safe p W m0 lr (mkS s0 pc' r sp ps m v')) :
    Safe p W m0 lr (mkS s0 pc r sp ps m v) := by
  have e : (evalAddrMode (mkS s0 pc r sp ps m v) (.Offset (.gpr n) off)).1 = r n + off := by
    simp [evalAddrMode, State.readReg64, State.readReg, RegFile.read, mkS, hn]
  subst hpc
  refine via hf (good_ldp _ _ _ _) ⟨(al_gpr n off).1, by rw [e]; exact h1, by rw [e]; exact h2⟩
    (t := mkS s0 (pc + 4#64) r sp ps m
    (eff (.ldpSimd .Q128 a b (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v)).vregs.regs) ?_ hI (k _)
  simp [eff, evalAddrMode, wbk]; rfl

theorem ldp_sp {a b : BitVec 5} {off : BitVec 64}
    (hf : p.fetchMem m pc = some (.ldpSimd .D64 a b (.Offset .sp off)))
    (hal : (sp &&& 0b1111#64) = 0#64)
    (h1 : m.canRead (sp + off) 8 = true) (h2 : m.canRead (sp + off + 8#64) 8 = true)
    (hpc : pc + 4#64 = pc') (hI : Inv W m0 m)
    (k : ∀ v', Safe p W m0 lr (mkS s0 pc' r sp ps m v')) :
    Safe p W m0 lr (mkS s0 pc r sp ps m v) := by
  have e : (evalAddrMode (mkS s0 pc r sp ps m v) (.Offset .sp off)).1 = sp + off := by
    simp [evalAddrMode, State.readReg64, State.readReg, RegFile.read, mkS]
  subst hpc
  refine via hf (good_ldp _ _ _ _) ⟨(al_sp hal off).1, by rw [e]; exact h1, by rw [e]; exact h2⟩
    (t := mkS s0 (pc + 4#64) r sp ps m
    (eff (.ldpSimd .D64 a b (.Offset .sp off)) (mkS s0 pc r sp ps m v)).vregs.regs) ?_ hI (k _)
  simp [eff, evalAddrMode, wbk]; rfl

theorem ldp_sp_post {a b : BitVec 5} {off : BitVec 64}
    (hf : p.fetchMem m pc = some (.ldpSimd .D64 a b (.PostIndex .sp off)))
    (hal : (sp &&& 0b1111#64) = 0#64)
    (h1 : m.canRead sp 8 = true) (h2 : m.canRead (sp + 8#64) 8 = true)
    (hpc : pc + 4#64 = pc') (hsp : sp + off = sp') (hI : Inv W m0 m)
    (k : ∀ v', Safe p W m0 lr (mkS s0 pc' r sp' ps m v')) :
    Safe p W m0 lr (mkS s0 pc r sp ps m v) := by
  have e : (evalAddrMode (mkS s0 pc r sp ps m v) (.PostIndex .sp off)).1 = sp := by
    simp [evalAddrMode, State.readReg64, State.readReg, RegFile.read, mkS]
  subst hpc hsp
  refine via hf (good_ldp _ _ _ _) ⟨(al_sp hal off).2.2, by rw [e]; exact h1, by rw [e]; exact h2⟩
    (t := mkS s0 (pc + 4#64) r (sp + off) ps m
    (eff (.ldpSimd .D64 a b (.PostIndex .sp off)) (mkS s0 pc r sp ps m v)).vregs.regs) ?_ hI (k _)
  simp [eff, evalAddrMode, wbk, State.readReg64, State.readReg, RegFile.read, mkS, State.writeReg64, State.writeReg]
  rfl

theorem str_off {vt n : BitVec 5} {off : BitVec 64}
    (hf : p.fetchMem m pc = some (.strSimd .Q128 vt (.Offset (.gpr n) off))) (hn : n ≠ 31#5)
    (hw : m.canWrite (r n + off) 16 = true) (hW : ∀ k < 16, W (r n + off + BitVec.ofNat 64 k))
    (hpc : pc + 4#64 = pc') (hI : Inv W m0 m)
    (k : ∀ m' v', Inv W m0 m' → Safe p W m0 lr (mkS s0 pc' r sp ps m' v')) :
    Safe p W m0 lr (mkS s0 pc r sp ps m v) := by
  have e : (evalAddrMode (mkS s0 pc r sp ps m v) (.Offset (.gpr n) off)).1 = r n + off := by
    simp [evalAddrMode, State.readReg64, State.readReg, RegFile.read, mkS, hn]
  subst hpc
  refine via hf (good_str _ _ _) ⟨(al_gpr n off).1, by rw [e]; exact hw⟩
    (t := mkS s0 (pc + 4#64) r sp ps (m.write128 (r n + off) (v vt)) v) ?_ hI
    (k _ _ (hI.w128 _ _ hW))
  simp [eff, evalAddrMode, wbk, State.readReg64, State.readReg, RegFile.read, mkS, hn]; rfl

theorem stp_sp {a b : BitVec 5} {off : BitVec 64}
    (hf : p.fetchMem m pc = some (.stpSimd .D64 a b (.Offset .sp off)))
    (hal : (sp &&& 0b1111#64) = 0#64)
    (h1 : m.canWrite (sp + off) 8 = true) (h2 : m.canWrite (sp + off + 8#64) 8 = true)
    (W1 : ∀ k < 8, W (sp + off + BitVec.ofNat 64 k))
    (W2 : ∀ k < 8, W (sp + off + 8#64 + BitVec.ofNat 64 k))
    (hpc : pc + 4#64 = pc') (hI : Inv W m0 m)
    (k : ∀ m' v', Inv W m0 m' → Safe p W m0 lr (mkS s0 pc' r sp ps m' v')) :
    Safe p W m0 lr (mkS s0 pc r sp ps m v) := by
  have e : (evalAddrMode (mkS s0 pc r sp ps m v) (.Offset .sp off)).1 = sp + off := by
    simp [evalAddrMode, State.readReg64, State.readReg, RegFile.read, mkS]
  subst hpc
  refine via hf (good_stp _ _ _ _) ⟨(al_sp hal off).1, by rw [e]; exact h1, by rw [e]; exact h2⟩
    (t := mkS s0 (pc + 4#64) r sp ps
      ((m.write64 (sp + off) ((v a).truncate 64)).write64 (sp + off + 8#64) ((v b).truncate 64)) v)
    ?_ hI (k _ _ ((hI.w64 _ _ W1).w64 _ _ W2))
  simp [eff, evalAddrMode, wbk, State.readReg64, State.readReg, RegFile.read, mkS]; rfl

theorem stp_sp_pre {a b : BitVec 5} {off : BitVec 64}
    (hf : p.fetchMem m pc = some (.stpSimd .D64 a b (.PreIndex .sp off)))
    (hal : (sp &&& 0b1111#64) = 0#64)
    (h1 : m.canWrite (sp + off) 8 = true) (h2 : m.canWrite (sp + off + 8#64) 8 = true)
    (W1 : ∀ k < 8, W (sp + off + BitVec.ofNat 64 k))
    (W2 : ∀ k < 8, W (sp + off + 8#64 + BitVec.ofNat 64 k))
    (hpc : pc + 4#64 = pc') (hsp : sp + off = sp') (hI : Inv W m0 m)
    (k : ∀ m' v', Inv W m0 m' → Safe p W m0 lr (mkS s0 pc' r sp' ps m' v')) :
    Safe p W m0 lr (mkS s0 pc r sp ps m v) := by
  have e : (evalAddrMode (mkS s0 pc r sp ps m v) (.PreIndex .sp off)).1 = sp + off := by
    simp [evalAddrMode, State.readReg64, State.readReg, RegFile.read, mkS]
  subst hpc hsp
  refine via hf (good_stp _ _ _ _) ⟨(al_sp hal off).2.1, by rw [e]; exact h1, by rw [e]; exact h2⟩
    (t := mkS s0 (pc + 4#64) r (sp + off) ps
      ((m.write64 (sp + off) ((v a).truncate 64)).write64 (sp + off + 8#64) ((v b).truncate 64)) v)
    ?_ hI (k _ _ ((hI.w64 _ _ W1).w64 _ _ W2))
  simp [eff, evalAddrMode, wbk, State.readReg64, State.readReg, RegFile.read, mkS, State.writeReg64, State.writeReg]
  rfl

theorem ld1 {sz : BitVec 2} {rm vt n : BitVec 5}
    (hf : p.fetchMem m pc = some (.simdLdSt1Multi true true sz 1 (.gpr n) false rm vt))
    (hn : n ≠ 31#5) (hr : m.canRead (r n) 16 = true) (hpc : pc + 4#64 = pc') (hI : Inv W m0 m)
    (k : ∀ v', Safe p W m0 lr (mkS s0 pc' r sp ps m v')) :
    Safe p W m0 lr (mkS s0 pc r sp ps m v) := by
  have e : (mkS s0 pc r sp ps m v).readReg64 (.gpr n) = r n := by
    simp [State.readReg64, State.readReg, RegFile.read, mkS, hn]
  subst hpc
  refine via hf (good_multi _ _ _ _ _ _ _ _)
    ⟨by simp [checkRegSPAligned], by rw [e]; exact hr⟩
    (t := mkS s0 (pc + 4#64) r sp ps m
    (eff (.simdLdSt1Multi true true sz 1 (.gpr n) false rm vt) (mkS s0 pc r sp ps m v)).vregs.regs)
    ?_ hI (k _)
  simp [eff, simdLoadRegs]; rfl

theorem st1 {sz : BitVec 2} {rm vt n : BitVec 5}
    (hf : p.fetchMem m pc = some (.simdLdSt1Multi false true sz 1 (.gpr n) false rm vt))
    (hn : n ≠ 31#5) (hw : m.canWrite (r n) 16 = true) (hW : ∀ k < 16, W (r n + BitVec.ofNat 64 k))
    (hpc : pc + 4#64 = pc') (hI : Inv W m0 m)
    (k : ∀ m' v', Inv W m0 m' → Safe p W m0 lr (mkS s0 pc' r sp ps m' v')) :
    Safe p W m0 lr (mkS s0 pc r sp ps m v) := by
  have e : (mkS s0 pc r sp ps m v).readReg64 (.gpr n) = r n := by
    simp [State.readReg64, State.readReg, RegFile.read, mkS, hn]
  subst hpc
  refine via hf (good_multi _ _ _ _ _ _ _ _)
    ⟨by simp [checkRegSPAligned], by rw [e]; exact hw⟩
    (t := mkS s0 (pc + 4#64) r sp ps (m.write128 (r n) (v vt)) v) ?_ hI
    (k _ _ (hI.w128 _ _ hW))
  simp [eff, simdStoreRegs, e]; rfl

theorem st1_post {sz : BitVec 2} {vt n : BitVec 5}
    (hf : p.fetchMem m pc = some (.simdLdSt1Multi false true sz 1 (.gpr n) true 31#5 vt))
    (hn : n ≠ 31#5) (hw : m.canWrite (r n) 16 = true) (hW : ∀ k < 16, W (r n + BitVec.ofNat 64 k))
    (hpc : pc + 4#64 = pc') (hr' : ∀ j, upd r n (r n + 16#64) j = r' j) (hI : Inv W m0 m)
    (k : ∀ m' v', Inv W m0 m' → Safe p W m0 lr (mkS s0 pc' r' sp ps m' v')) :
    Safe p W m0 lr (mkS s0 pc r sp ps m v) := by
  have e : (mkS s0 pc r sp ps m v).readReg64 (.gpr n) = r n := by
    simp [State.readReg64, State.readReg, RegFile.read, mkS, hn]
  subst hpc
  obtain rfl := funext hr'
  refine via hf (good_multi _ _ _ _ _ _ _ _)
    ⟨by simp [checkRegSPAligned], by rw [e]; exact hw⟩
    (t := mkS s0 (pc + 4#64) (upd r n (r n + 16#64)) sp ps (m.write128 (r n) (v vt)) v) ?_ hI
    (k _ _ (hI.w128 _ _ hW))
  simp [eff, simdStoreRegs, e, State.writeReg64, State.writeReg, SimdMemSize.ofQ,
    SimdMemSize.bytes, hn]
  rfl

end

end AesGcmKdecDis
end

section
/-! # `unroll8_eor3_aes_gcm_dec_256_kernel`: the contract is false (generated by `gen_dis.py` from the execution trace)

Nine blocks at `2^63 - 128`: the signed branch at `+0x31c` goes straight to the tail, which
processes eight blocks and returns. -/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000

namespace AesGcmKdecDis.K256

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmKdecDis AesGcmDebianNonvac

def w0 : List (BitVec 32) := [0xd503245f#32, 0xb40092c1#32, 0x6dbb27e8#32, 0xd343fc29#32, 0xaa0403f0#32, 0xaa0503e8#32, 0x6d012fea#32, 0x6d0237ec#32, 0x6d033fee#32, 0xd2f84005#32, 0xa9047fe5#32, 0x910103ea#32, 0x4c407200#32, 0xd2c0002f#32, 0x4f00e41f#32, 0x4e181dff#32, 0xaa0903e5#32, 0xd10004a5#32, 0x6e20081e#32, 0x4ebf87de#32, 0x6e200bc1#32, 0x4ebf87de#32, 0x6e200bc2#32, 0x4ebf87de#32, 0xad406d1a#32, 0x6e200bc3#32, 0x4ebf87de#32, 0x6e200bc4#32, 0x4ebf87de#32, 0x4e284b40#32, 0x4e286800#32, 0x6e200bc5#32, 0x4ebf87de#32, 0x4e284b41#32, 0x4e286821#32, 0x4e284b42#32, 0x4e286842#32, 0x6e200bc6#32, 0x4ebf87de#32, 0x6e200bc7#32, 0x4e284b44#32, 0x4e286884#32, 0x4e284b46#32, 0x4e2868c6#32, 0x4e284b45#32, 0x4e2868a5#32, 0x4e284b43#32, 0x4e286863#32, 0x4e284b47#32, 0x4e2868e7#32, 0xad41691c#32, 0x4e284b66#32, 0x4e2868c6#32, 0x4e284b64#32, 0x4e286884#32, 0x4e284b60#32, 0x4e286800#32, 0x4e284b65#32, 0x4e2868a5#32, 0x4e284b67#32, 0x4e2868e7#32, 0x4e284b61#32, 0x4e286821#32, 0x4e284b62#32, 0x4e286842#32, 0x4e284b63#32, 0x4e286863#32, 0x4e284b83#32, 0x4e286863#32, 0x4e284b82#32, 0x4e286842#32, 0x4e284b86#32, 0x4e2868c6#32, 0x4e284b81#32, 0x4e286821#32, 0x4e284b87#32, 0x4e2868e7#32, 0x4e284b85#32, 0x4e2868a5#32, 0x4e284b80#32]
theorem sl0 : Slice 53056 w0 := by unfold Slice w0; decide +kernel
theorem rl0 : (opensslDebianAesGcmText.relocs.all fun r =>
    decide (r.off < 53056 ∨ 53056 + 4 * w0.length ≤ r.off)) = true := by
  unfold w0; decide +kernel

def w1 : List (BitVec 32) := [0x4e286800#32, 0x4e284b84#32, 0x4e286884#32, 0xad42711b#32, 0x4e284b41#32, 0x4e286821#32, 0x4e284b42#32, 0x4e286842#32, 0x4e284b43#32, 0x4e286863#32, 0x4e284b44#32, 0x4e286884#32, 0x4e284b45#32, 0x4e2868a5#32, 0x4e284b47#32, 0x4e2868e7#32, 0x4e284b40#32, 0x4e286800#32, 0x4e284b46#32, 0x4e2868c6#32, 0x4e284b67#32, 0x4e2868e7#32, 0x4e284b63#32, 0x4e286863#32, 0x4e284b66#32, 0x4e2868c6#32, 0x4e284b62#32, 0x4e286842#32, 0x4e284b60#32, 0x4e286800#32, 0x4e284b64#32, 0x4e286884#32, 0x4e284b61#32, 0x4e286821#32, 0x4e284b65#32, 0x4e2868a5#32, 0x4e284b80#32, 0x4e286800#32, 0x4e284b86#32, 0x4e2868c6#32, 0xad436d1a#32, 0x4e284b84#32, 0x4e286884#32, 0x4e284b87#32, 0x4e2868e7#32, 0x4e284b85#32, 0x4e2868a5#32, 0x4e284b82#32, 0x4e286842#32, 0x4e284b83#32, 0x4e286863#32, 0x4e284b81#32, 0x4e286821#32, 0x4e284b44#32, 0x4e286884#32, 0x4e284b43#32, 0x4e286863#32, 0x4e284b47#32, 0x4e2868e7#32, 0x4e284b46#32, 0x4e2868c6#32, 0x4e284b40#32, 0x4e286800#32, 0x4e284b45#32, 0x4e2868a5#32, 0x4e284b42#32, 0x4e286842#32, 0x4e284b41#32, 0x4e286821#32, 0xad44691c#32, 0x4e284b65#32, 0x4e2868a5#32, 0x4e284b60#32, 0x4e286800#32, 0x4e284b63#32, 0x4e286863#32, 0x4e284b62#32, 0x4e286842#32, 0x4e284b67#32, 0x4e2868e7#32]
theorem sl1 : Slice 53376 w1 := by unfold Slice w1; decide +kernel
theorem rl1 : (opensslDebianAesGcmText.relocs.all fun r =>
    decide (r.off < 53376 ∨ 53376 + 4 * w1.length ≤ r.off)) = true := by
  unfold w1; decide +kernel

def w2 : List (BitVec 32) := [0x4e284b64#32, 0x4e286884#32, 0x4e284b61#32, 0x4e286821#32, 0x4e284b66#32, 0x4e2868c6#32, 0x9279e0a5#32, 0x4e284b87#32, 0x4e2868e7#32, 0x4e284b85#32, 0x4e2868a5#32, 0x4e284b80#32, 0x4e286800#32, 0x4e284b81#32, 0x4e286821#32, 0x4e284b82#32, 0x4e286842#32, 0x4e284b84#32, 0x4e286884#32, 0x4e284b83#32, 0x4e286863#32, 0x4e284b86#32, 0x4e2868c6#32, 0x4e284b42#32, 0x4e286842#32, 0x4c407073#32, 0x6e134273#32, 0x4e200a73#32, 0xad45711b#32, 0x8b410c04#32, 0x8b0000a5#32, 0x4e284b43#32, 0x4e286863#32, 0x4e284b46#32, 0x4e2868c6#32, 0x4e284b44#32, 0x4e286884#32, 0x4e284b45#32, 0x4e2868a5#32, 0x4e284b47#32, 0x4e2868e7#32, 0x4e284b40#32, 0x4e286800#32, 0x4e284b41#32, 0x4e286821#32, 0x4e284b64#32, 0x4e286884#32, 0x4e284b67#32, 0x4e2868e7#32, 0x4e284b65#32, 0x4e2868a5#32, 0x4e284b61#32, 0x4e286821#32, 0x4e284b62#32, 0x4e286842#32, 0x4e284b60#32, 0x4e286800#32, 0x4e284b66#32, 0x4e2868c6#32, 0x4e284b63#32, 0x4e286863#32, 0xad466d1a#32, 0x4e284b80#32, 0x4e286800#32, 0x4ebf87de#32, 0x4e284b87#32, 0x4e2868e7#32, 0x4e284b83#32, 0x4e286863#32, 0x4e284b81#32, 0x4e286821#32, 0x4e284b85#32, 0x4e2868a5#32, 0x4e284b84#32, 0x4e286884#32, 0x4e284b82#32, 0x4e286842#32, 0x4e284b86#32, 0x4e2868c6#32, 0x3dc0391c#32]
theorem sl2 : Slice 53696 w2 := by unfold Slice w2; decide +kernel
theorem rl2 : (opensslDebianAesGcmText.relocs.all fun r =>
    decide (r.off < 53696 ∨ 53696 + 4 * w2.length ≤ r.off)) = true := by
  unfold w2; decide +kernel

def w3 : List (BitVec 32) := [0x4e284b41#32, 0x4e286821#32, 0x4e284b44#32, 0x4e286884#32, 0x4e284b45#32, 0x4e2868a5#32, 0xeb05001f#32, 0x4e284b43#32, 0x4e286863#32, 0x4e284b42#32, 0x4e286842#32, 0x4e284b46#32, 0x4e2868c6#32, 0x4e284b40#32, 0x4e286800#32, 0x4e284b47#32, 0x4e2868e7#32, 0x4e284b65#32, 0x4e284b61#32, 0x4e284b62#32, 0x4e284b60#32, 0x4e284b64#32, 0x4e284b66#32, 0x4e284b63#32, 0x4e284b67#32, 0x540056aa#32]
theorem sl3 : Slice 54016 w3 := by unfold Slice w3; decide +kernel
theorem rl3 : (opensslDebianAesGcmText.relocs.all fun r =>
    decide (r.off < 54016 ∨ 54016 + 4 * w3.length ≤ r.off)) = true := by
  unfold w3; decide +kernel

def w4 : List (BitVec 32) := [0x6e134270#32, 0xcb000085#32, 0xf101c0bf#32, 0x3cc10409#32, 0xad466478#32, 0x6e194339#32, 0x4ebc1f9d#32, 0xad445474#32, 0x6e144294#32, 0xce00752c#32, 0xad455c76#32, 0x6e1642d6#32, 0x6e1742f7#32, 0x540005ec#32]
theorem sl4 : Slice 56888 w4 := by unfold Slice w4; decide +kernel
theorem rl4 : (opensslDebianAesGcmText.relocs.all fun r =>
    decide (r.off < 56888 ∨ 56888 + 4 * w4.length ≤ r.off)) = true := by
  unfold w4; decide +kernel

def w5 : List (BitVec 32) := [0x4e200928#32, 0x3cc10409#32, 0x4c9f704c#32, 0x6e084712#32, 0x6e301d08#32, 0x6e08451b#32, 0xce01752c#32, 0x4ef9e111#32, 0x2e281f7b#32, 0x0f00e410#32, 0x0ef9e113#32, 0x0ef2e372#32, 0x4e200928#32, 0x6e301d08#32, 0x3cc10409#32, 0x0f00e410#32, 0x6e08451b#32, 0x4c9f704c#32, 0x4ef7e11c#32, 0x0ef7e11a#32, 0xce02752c#32, 0x6e3a1e73#32, 0x2e281f7b#32, 0x0ef8e37b#32, 0x6e3b1e52#32, 0x6e3c1e31#32, 0x4e200928#32, 0x6e301d08#32, 0x4ef6e11c#32, 0x6e08451b#32, 0x3cc10409#32, 0x2e281f7b#32, 0x4c9f704c#32, 0x0ef6e11a#32, 0x6e18077b#32, 0x4ef5e37b#32, 0x6e3c1e31#32, 0xce03752c#32, 0x6e3a1e73#32, 0x6e3b1e52#32, 0x0f00e410#32, 0x4e200928#32, 0x6e301d08#32, 0x6e08451b#32, 0x3cc10409#32, 0x0f00e410#32, 0x0ef4e11a#32, 0x4ef4e11c#32, 0x2e281f7b#32, 0x6e3c1e31#32, 0x0ef5e37b#32, 0x6e3a1e73#32, 0x4c9f704c#32, 0x6e3b1e52#32, 0xce04752c#32, 0x3dc01c79#32, 0x6e194339#32, 0x4e200928#32, 0x6e301d08#32, 0x3cc10409#32, 0x3dc01878#32, 0x6e08451b#32, 0x4c9f704c#32, 0xce05752c#32, 0x2e281f7b#32, 0x6e18077b#32, 0x0ef9e11a#32, 0x4ef9e11c#32, 0x0f00e410#32, 0x4ef8e37b#32, 0x6e3a1e73#32, 0x6e3c1e31#32, 0x6e3b1e52#32, 0x4e200928#32, 0x3dc01477#32, 0x6e1742f7#32, 0x3cc10409#32, 0x6e301d08#32, 0x6e08451b#32, 0x0ef7e11a#32]
theorem sl5 : Slice 57128 w5 := by unfold Slice w5; decide +kernel
theorem rl5 : (opensslDebianAesGcmText.relocs.all fun r =>
    decide (r.off < 57128 ∨ 57128 + 4 * w5.length ≤ r.off)) = true := by
  unfold w5; decide +kernel

def w6 : List (BitVec 32) := [0x4c9f704c#32, 0xce06752c#32, 0x2e281f7b#32, 0x6e3a1e73#32, 0x0f00e410#32, 0x0ef8e37b#32, 0x4ef7e11c#32, 0x6e3b1e52#32, 0x6e3c1e31#32, 0x4e200928#32, 0x6e301d08#32, 0x6e08451b#32, 0x3dc01076#32, 0x6e1642d6#32, 0x2e281f7b#32, 0x3cc10409#32, 0x4c9f704c#32, 0x3dc00c75#32, 0x0ef6e11a#32, 0x6e18077b#32, 0x6e3a1e73#32, 0xce07752c#32, 0x4ef6e11c#32, 0x4ef5e37b#32, 0x0f00e410#32, 0x6e3c1e31#32, 0x6e3b1e52#32, 0x4c40705a#32, 0xaa3f03e6#32, 0x92401821#32, 0xd1020021#32, 0x6e200bde#32, 0x3d80021e#32, 0xcb0103e1#32, 0x92401821#32, 0x9ac124c6#32, 0xf101003f#32, 0xaa3f03e7#32, 0x9a9fb0ce#32, 0x9a86b0ed#32, 0x4e081da0#32, 0x4e181dc0#32, 0x4e201d29#32, 0x3dc00874#32, 0x6e144294#32, 0x6ee01f4c#32, 0x4e200928#32, 0x6e301d08#32, 0x6e084510#32, 0x4ef4e11c#32, 0x2e281e10#32, 0x0ef4e11a#32, 0x6e3c1e31#32, 0x0ef5e210#32, 0x6e301e52#32, 0xfd400150#32, 0x6e3a1e73#32, 0x0ef0e235#32, 0x6e331e2e#32, 0x6e114231#32, 0x4c00704c#32, 0x6e2e1e52#32, 0x6e351e35#32, 0x6e351e52#32, 0x0ef0e251#32, 0x6e124252#32, 0x6e311e73#32, 0x6e321e73#32, 0x6e134273#32, 0x4e200a73#32, 0x4c007073#32, 0xaa0903e0#32, 0x6d412fea#32, 0x6d4237ec#32, 0x6d433fee#32, 0x6cc527e8#32, 0xd65f03c0#32]
theorem sl6 : Slice 57448 w6 := by unfold Slice w6; decide +kernel
theorem rl6 : (opensslDebianAesGcmText.relocs.all fun r =>
    decide (r.off < 57448 ∨ 57448 + 4 * w6.length ≤ r.off)) = true := by
  unfold w6; decide +kernel

def r1 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x7fffffffffffff80#64 else if j = 1#5 then 0x480#64 else if j = 2#5 then 0x400000#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x211000#64 else if j = 5#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 30#5 then 0x60000#64 else 0#64
def r2 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x7fffffffffffff80#64 else if j = 1#5 then 0x480#64 else if j = 2#5 then 0x400000#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x211000#64 else if j = 5#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 16#5 then 0x211000#64 else if j = 30#5 then 0x60000#64 else 0#64
def r3 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x7fffffffffffff80#64 else if j = 1#5 then 0x480#64 else if j = 2#5 then 0x400000#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x211000#64 else if j = 5#5 then 0x210000#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 16#5 then 0x211000#64 else if j = 30#5 then 0x60000#64 else 0#64
def r4 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x7fffffffffffff80#64 else if j = 1#5 then 0x480#64 else if j = 2#5 then 0x400000#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x211000#64 else if j = 5#5 then 0xc200000000000000#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 16#5 then 0x211000#64 else if j = 30#5 then 0x60000#64 else 0#64
def r5 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x7fffffffffffff80#64 else if j = 1#5 then 0x480#64 else if j = 2#5 then 0x400000#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x211000#64 else if j = 5#5 then 0xc200000000000000#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffefff0#64 else if j = 16#5 then 0x211000#64 else if j = 30#5 then 0x60000#64 else 0#64
def r6 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x7fffffffffffff80#64 else if j = 1#5 then 0x480#64 else if j = 2#5 then 0x400000#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x211000#64 else if j = 5#5 then 0xc200000000000000#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffefff0#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x211000#64 else if j = 30#5 then 0x60000#64 else 0#64
def r7 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x7fffffffffffff80#64 else if j = 1#5 then 0x480#64 else if j = 2#5 then 0x400000#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x211000#64 else if j = 5#5 then 0x90#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffefff0#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x211000#64 else if j = 30#5 then 0x60000#64 else 0#64
def r8 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x7fffffffffffff80#64 else if j = 1#5 then 0x480#64 else if j = 2#5 then 0x400000#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x211000#64 else if j = 5#5 then 0x8f#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffefff0#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x211000#64 else if j = 30#5 then 0x60000#64 else 0#64
def r9 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x7fffffffffffff80#64 else if j = 1#5 then 0x480#64 else if j = 2#5 then 0x400000#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x211000#64 else if j = 5#5 then 0x80#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffefff0#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x211000#64 else if j = 30#5 then 0x60000#64 else 0#64
def r10 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x7fffffffffffff80#64 else if j = 1#5 then 0x480#64 else if j = 2#5 then 0x400000#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x8000000000000010#64 else if j = 5#5 then 0x80#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffefff0#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x211000#64 else if j = 30#5 then 0x60000#64 else 0#64
def r11 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x7fffffffffffff80#64 else if j = 1#5 then 0x480#64 else if j = 2#5 then 0x400000#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x8000000000000010#64 else if j = 5#5 then 0x8000000000000000#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffefff0#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x211000#64 else if j = 30#5 then 0x60000#64 else 0#64
def r12 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x7fffffffffffff80#64 else if j = 1#5 then 0x480#64 else if j = 2#5 then 0x400000#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x8000000000000010#64 else if j = 5#5 then 0x90#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffefff0#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x211000#64 else if j = 30#5 then 0x60000#64 else 0#64
def r13 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x7fffffffffffff90#64 else if j = 1#5 then 0x480#64 else if j = 2#5 then 0x400000#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x8000000000000010#64 else if j = 5#5 then 0x90#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffefff0#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x211000#64 else if j = 30#5 then 0x60000#64 else 0#64
def r14 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x7fffffffffffffa0#64 else if j = 1#5 then 0x480#64 else if j = 2#5 then 0x400000#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x8000000000000010#64 else if j = 5#5 then 0x90#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffefff0#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x211000#64 else if j = 30#5 then 0x60000#64 else 0#64
def r15 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x7fffffffffffffa0#64 else if j = 1#5 then 0x480#64 else if j = 2#5 then 0x400010#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x8000000000000010#64 else if j = 5#5 then 0x90#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffefff0#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x211000#64 else if j = 30#5 then 0x60000#64 else 0#64
def r16 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x7fffffffffffffb0#64 else if j = 1#5 then 0x480#64 else if j = 2#5 then 0x400010#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x8000000000000010#64 else if j = 5#5 then 0x90#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffefff0#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x211000#64 else if j = 30#5 then 0x60000#64 else 0#64
def r17 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x7fffffffffffffb0#64 else if j = 1#5 then 0x480#64 else if j = 2#5 then 0x400020#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x8000000000000010#64 else if j = 5#5 then 0x90#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffefff0#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x211000#64 else if j = 30#5 then 0x60000#64 else 0#64
def r18 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x7fffffffffffffc0#64 else if j = 1#5 then 0x480#64 else if j = 2#5 then 0x400020#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x8000000000000010#64 else if j = 5#5 then 0x90#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffefff0#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x211000#64 else if j = 30#5 then 0x60000#64 else 0#64
def r19 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x7fffffffffffffc0#64 else if j = 1#5 then 0x480#64 else if j = 2#5 then 0x400030#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x8000000000000010#64 else if j = 5#5 then 0x90#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffefff0#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x211000#64 else if j = 30#5 then 0x60000#64 else 0#64
def r20 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x7fffffffffffffd0#64 else if j = 1#5 then 0x480#64 else if j = 2#5 then 0x400030#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x8000000000000010#64 else if j = 5#5 then 0x90#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffefff0#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x211000#64 else if j = 30#5 then 0x60000#64 else 0#64
def r21 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x7fffffffffffffd0#64 else if j = 1#5 then 0x480#64 else if j = 2#5 then 0x400040#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x8000000000000010#64 else if j = 5#5 then 0x90#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffefff0#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x211000#64 else if j = 30#5 then 0x60000#64 else 0#64
def r22 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x7fffffffffffffe0#64 else if j = 1#5 then 0x480#64 else if j = 2#5 then 0x400040#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x8000000000000010#64 else if j = 5#5 then 0x90#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffefff0#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x211000#64 else if j = 30#5 then 0x60000#64 else 0#64
def r23 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x7fffffffffffffe0#64 else if j = 1#5 then 0x480#64 else if j = 2#5 then 0x400050#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x8000000000000010#64 else if j = 5#5 then 0x90#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffefff0#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x211000#64 else if j = 30#5 then 0x60000#64 else 0#64
def r24 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x7ffffffffffffff0#64 else if j = 1#5 then 0x480#64 else if j = 2#5 then 0x400050#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x8000000000000010#64 else if j = 5#5 then 0x90#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffefff0#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x211000#64 else if j = 30#5 then 0x60000#64 else 0#64
def r25 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x7ffffffffffffff0#64 else if j = 1#5 then 0x480#64 else if j = 2#5 then 0x400060#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x8000000000000010#64 else if j = 5#5 then 0x90#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffefff0#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x211000#64 else if j = 30#5 then 0x60000#64 else 0#64
def r26 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x8000000000000000#64 else if j = 1#5 then 0x480#64 else if j = 2#5 then 0x400060#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x8000000000000010#64 else if j = 5#5 then 0x90#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffefff0#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x211000#64 else if j = 30#5 then 0x60000#64 else 0#64
def r27 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x8000000000000000#64 else if j = 1#5 then 0x480#64 else if j = 2#5 then 0x400070#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x8000000000000010#64 else if j = 5#5 then 0x90#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffefff0#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x211000#64 else if j = 30#5 then 0x60000#64 else 0#64
def r28 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x8000000000000000#64 else if j = 1#5 then 0x480#64 else if j = 2#5 then 0x400070#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x8000000000000010#64 else if j = 5#5 then 0x90#64 else if j = 6#5 then 0xffffffffffffffff#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffefff0#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x211000#64 else if j = 30#5 then 0x60000#64 else 0#64
def r29 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x8000000000000000#64 else if j = 1#5 then 0x0#64 else if j = 2#5 then 0x400070#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x8000000000000010#64 else if j = 5#5 then 0x90#64 else if j = 6#5 then 0xffffffffffffffff#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffefff0#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x211000#64 else if j = 30#5 then 0x60000#64 else 0#64
def r30 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x8000000000000000#64 else if j = 1#5 then 0xffffffffffffff80#64 else if j = 2#5 then 0x400070#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x8000000000000010#64 else if j = 5#5 then 0x90#64 else if j = 6#5 then 0xffffffffffffffff#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffefff0#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x211000#64 else if j = 30#5 then 0x60000#64 else 0#64
def r31 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x8000000000000000#64 else if j = 1#5 then 0x80#64 else if j = 2#5 then 0x400070#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x8000000000000010#64 else if j = 5#5 then 0x90#64 else if j = 6#5 then 0xffffffffffffffff#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffefff0#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x211000#64 else if j = 30#5 then 0x60000#64 else 0#64
def r32 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x8000000000000000#64 else if j = 1#5 then 0x0#64 else if j = 2#5 then 0x400070#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x8000000000000010#64 else if j = 5#5 then 0x90#64 else if j = 6#5 then 0xffffffffffffffff#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffefff0#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x211000#64 else if j = 30#5 then 0x60000#64 else 0#64
def r33 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x8000000000000000#64 else if j = 1#5 then 0x0#64 else if j = 2#5 then 0x400070#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x8000000000000010#64 else if j = 5#5 then 0x90#64 else if j = 6#5 then 0xffffffffffffffff#64 else if j = 7#5 then 0xffffffffffffffff#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffefff0#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x211000#64 else if j = 30#5 then 0x60000#64 else 0#64
def r34 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x8000000000000000#64 else if j = 1#5 then 0x0#64 else if j = 2#5 then 0x400070#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x8000000000000010#64 else if j = 5#5 then 0x90#64 else if j = 6#5 then 0xffffffffffffffff#64 else if j = 7#5 then 0xffffffffffffffff#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffefff0#64 else if j = 14#5 then 0xffffffffffffffff#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x211000#64 else if j = 30#5 then 0x60000#64 else 0#64
def r35 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x8000000000000000#64 else if j = 1#5 then 0x0#64 else if j = 2#5 then 0x400070#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x8000000000000010#64 else if j = 5#5 then 0x90#64 else if j = 6#5 then 0xffffffffffffffff#64 else if j = 7#5 then 0xffffffffffffffff#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffefff0#64 else if j = 13#5 then 0xffffffffffffffff#64 else if j = 14#5 then 0xffffffffffffffff#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x211000#64 else if j = 30#5 then 0x60000#64 else 0#64
def r36 : BitVec 5 → BitVec 64 := fun j => if j = 0#5 then 0x90#64 else if j = 1#5 then 0x0#64 else if j = 2#5 then 0x400070#64 else if j = 3#5 then 0x230000#64 else if j = 4#5 then 0x8000000000000010#64 else if j = 5#5 then 0x90#64 else if j = 6#5 then 0xffffffffffffffff#64 else if j = 7#5 then 0xffffffffffffffff#64 else if j = 8#5 then 0x210000#64 else if j = 9#5 then 0x90#64 else if j = 10#5 then 0x7ffefff0#64 else if j = 13#5 then 0xffffffffffffffff#64 else if j = 14#5 then 0xffffffffffffffff#64 else if j = 15#5 then 0x100000000#64 else if j = 16#5 then 0x211000#64 else if j = 30#5 then 0x60000#64 else 0#64

theorem seg0 (s : State) (hs : s.status = .Running)
    (next : ∀ m v, Inv Wset (m0 32) m → Safe Pg Wset (m0 32) lrA
      (mkS s 0x10cfb8#64 r8 0x7ffeffb0#64 ⟨false, true, false, true⟩ m v)) :
    ∀ m v, Inv Wset (m0 32) m → Safe Pg Wset (m0 32) lrA
      (mkS s 0x10cf40#64 r0 0x7fff0000#64 ⟨false, true, false, true⟩ m v) := by
  intro m v hI
  refine vec_step (pc' := 0x10cf44#64)
    (fet (kl := 32) hI sl0 rl0 0 53056 0xd503245f#32
      (Arm64.Instr.hint 0x22#7)
      0x10cf40#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine pure_step (pc' := 0x10cf48#64) (r' := r0) (sp' := 0x7fff0000#64) (ps' := ⟨false, true, false, true⟩)
    (fet (kl := 32) hI sl0 rl0 1 53060 0xb40092c1#32
      (Arm64.Instr.cbz (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x01#5) 0x0000000000001258#64)
      0x10cf44#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine stp_sp_pre (pc' := 0x10cf4c#64) (sp' := 0x7ffeffb0#64)
    (fet (kl := 32) hI sl0 rl0 2 53064 0x6dbb27e8#32
      (Arm64.Instr.stpSimd (Arm64.SimdMemSize.D64) 0x08#5 0x09#5 (Arm64.AddrMode.PreIndex (Arm64.Reg.sp) 0xffffffffffffffb0#64))
      0x10cf48#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x7ffeffb0#64 8).2 (by decide +kernel : (m0 32).canWrite 0x7ffeffb0#64 8 = true)) ((hI.mono 0x7ffeffb8#64 8).2 (by decide +kernel : (m0 32).canWrite 0x7ffeffb8#64 8 = true)) (by decide +kernel) (by decide +kernel) (by decide) (by decide) hI (fun m v hI => ?_)
  refine pure_step (pc' := 0x10cf50#64) (r' := r1) (sp' := 0x7ffeffb0#64) (ps' := ⟨false, true, false, true⟩)
    (fet (kl := 32) hI sl0 rl0 3 53068 0xd343fc29#32
      (Arm64.Instr.bitfield (Arm64.RegWidth.W64) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x09#5) (Arm64.Reg.gpr 0x01#5) 3 63)
      0x10cf4c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine pure_step (pc' := 0x10cf54#64) (r' := r2) (sp' := 0x7ffeffb0#64) (ps' := ⟨false, true, false, true⟩)
    (fet (kl := 32) hI sl0 rl0 4 53072 0xaa0403f0#32
      (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x10#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x04#5) (Arm64.ShiftType.LSL) 0)
      0x10cf50#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine pure_step (pc' := 0x10cf58#64) (r' := r3) (sp' := 0x7ffeffb0#64) (ps' := ⟨false, true, false, true⟩)
    (fet (kl := 32) hI sl0 rl0 5 53076 0xaa0503e8#32
      (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x08#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0)
      0x10cf54#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine stp_sp (pc' := 0x10cf5c#64)
    (fet (kl := 32) hI sl0 rl0 6 53080 0x6d012fea#32
      (Arm64.Instr.stpSimd (Arm64.SimdMemSize.D64) 0x0a#5 0x0b#5 (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000010#64))
      0x10cf58#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x7ffeffc0#64 8).2 (by decide +kernel : (m0 32).canWrite 0x7ffeffc0#64 8 = true)) ((hI.mono 0x7ffeffc8#64 8).2 (by decide +kernel : (m0 32).canWrite 0x7ffeffc8#64 8 = true)) (by decide +kernel) (by decide +kernel) (by decide) hI (fun m v hI => ?_)
  refine stp_sp (pc' := 0x10cf60#64)
    (fet (kl := 32) hI sl0 rl0 7 53084 0x6d0237ec#32
      (Arm64.Instr.stpSimd (Arm64.SimdMemSize.D64) 0x0c#5 0x0d#5 (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000020#64))
      0x10cf5c#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x7ffeffd0#64 8).2 (by decide +kernel : (m0 32).canWrite 0x7ffeffd0#64 8 = true)) ((hI.mono 0x7ffeffd8#64 8).2 (by decide +kernel : (m0 32).canWrite 0x7ffeffd8#64 8 = true)) (by decide +kernel) (by decide +kernel) (by decide) hI (fun m v hI => ?_)
  refine stp_sp (pc' := 0x10cf64#64)
    (fet (kl := 32) hI sl0 rl0 8 53088 0x6d033fee#32
      (Arm64.Instr.stpSimd (Arm64.SimdMemSize.D64) 0x0e#5 0x0f#5 (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000030#64))
      0x10cf60#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x7ffeffe0#64 8).2 (by decide +kernel : (m0 32).canWrite 0x7ffeffe0#64 8 = true)) ((hI.mono 0x7ffeffe8#64 8).2 (by decide +kernel : (m0 32).canWrite 0x7ffeffe8#64 8 = true)) (by decide +kernel) (by decide +kernel) (by decide) hI (fun m v hI => ?_)
  refine pure_step (pc' := 0x10cf68#64) (r' := r4) (sp' := 0x7ffeffb0#64) (ps' := ⟨false, true, false, true⟩)
    (fet (kl := 32) hI sl0 rl0 9 53092 0xd2f84005#32
      (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x05#5) 0xc200#16 48)
      0x10cf64#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine stp_step (pc' := 0x10cf6c#64)
    (fet (kl := 32) hI sl0 rl0 10 53096 0xa9047fe5#32
      (Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000040#64))
      0x10cf68#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    ((hI.mono 0x7ffefff0#64 8).2 (by decide +kernel : (m0 32).canWrite 0x7ffefff0#64 8 = true)) ((hI.mono 0x7ffefff8#64 8).2 (by decide +kernel : (m0 32).canWrite 0x7ffefff8#64 8 = true)) (by decide) (by decide) hI
    ((hI.w64 0x7ffefff0#64 (r4 5#5) (by decide +kernel)).w64 0x7ffefff8#64 0#64 (by decide +kernel)) (by decide) (fun m v hI => ?_)
  refine pure_step (pc' := 0x10cf70#64) (r' := r5) (sp' := 0x7ffeffb0#64) (ps' := ⟨false, true, false, true⟩)
    (fet (kl := 32) hI sl0 rl0 11 53100 0x910103ea#32
      (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x0a#5) (Arm64.Reg.sp) 0x040#12 false)
      0x10cf6c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine ld1 (pc' := 0x10cf74#64)
    (fet (kl := 32) hI sl0 rl0 12 53104 0x4c407200#32
      (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x10#5) false 0x00#5 0x00#5)
      0x10cf70#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x211000#64 16).1 (by decide +kernel : (m0 32).canRead 0x211000#64 16 = true)) (by decide) hI (fun v => ?_)
  refine pure_step (pc' := 0x10cf78#64) (r' := r6) (sp' := 0x7ffeffb0#64) (ps' := ⟨false, true, false, true⟩)
    (fet (kl := 32) hI sl0 rl0 13 53108 0xd2c0002f#32
      (Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x0f#5) 0x0001#16 32)
      0x10cf74#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine vec_step (pc' := 0x10cf7c#64)
    (fet (kl := 32) hI sl0 rl0 14 53112 0x4f00e41f#32
      (Arm64.Instr.simdImmShift true false 0x0#4 0x0#3 0x1c#5 0x00#5 0x1f#5)
      0x10cf78#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10cf80#64)
    (fet (kl := 32) hI sl0 rl0 15 53116 0x4e181dff#32
      (Arm64.Instr.simdInsDup true false 0x18#5 0x3#4 0x0f#5 0x1f#5)
      0x10cf7c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine pure_step (pc' := 0x10cf84#64) (r' := r7) (sp' := 0x7ffeffb0#64) (ps' := ⟨false, true, false, true⟩)
    (fet (kl := 32) hI sl0 rl0 16 53120 0xaa0903e5#32
      (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 0)
      0x10cf80#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine pure_step (pc' := 0x10cf88#64) (r' := r8) (sp' := 0x7ffeffb0#64) (ps' := ⟨false, true, false, true⟩)
    (fet (kl := 32) hI sl0 rl0 17 53124 0xd10004a5#32
      (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) 0x001#12 false)
      0x10cf84#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine vec_step (pc' := 0x10cf8c#64)
    (fet (kl := 32) hI sl0 rl0 18 53128 0x6e20081e#32
      (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x00#5 0x1e#5)
      0x10cf88#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10cf90#64)
    (fet (kl := 32) hI sl0 rl0 19 53132 0x4ebf87de#32
      (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5)
      0x10cf8c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10cf94#64)
    (fet (kl := 32) hI sl0 rl0 20 53136 0x6e200bc1#32
      (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x01#5)
      0x10cf90#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10cf98#64)
    (fet (kl := 32) hI sl0 rl0 21 53140 0x4ebf87de#32
      (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5)
      0x10cf94#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10cf9c#64)
    (fet (kl := 32) hI sl0 rl0 22 53144 0x6e200bc2#32
      (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x02#5)
      0x10cf98#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10cfa0#64)
    (fet (kl := 32) hI sl0 rl0 23 53148 0x4ebf87de#32
      (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5)
      0x10cf9c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine ldp_off (pc' := 0x10cfa4#64)
    (fet (kl := 32) hI sl0 rl0 24 53152 0xad406d1a#32
      (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1a#5 0x1b#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000000#64))
      0x10cfa0#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x210000#64 16).1 (by decide +kernel : (m0 32).canRead 0x210000#64 16 = true)) ((hI.mono 0x210010#64 16).1 (by decide +kernel : (m0 32).canRead 0x210010#64 16 = true)) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10cfa8#64)
    (fet (kl := 32) hI sl0 rl0 25 53156 0x6e200bc3#32
      (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x03#5)
      0x10cfa4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10cfac#64)
    (fet (kl := 32) hI sl0 rl0 26 53160 0x4ebf87de#32
      (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5)
      0x10cfa8#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10cfb0#64)
    (fet (kl := 32) hI sl0 rl0 27 53164 0x6e200bc4#32
      (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x04#5)
      0x10cfac#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10cfb4#64)
    (fet (kl := 32) hI sl0 rl0 28 53168 0x4ebf87de#32
      (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5)
      0x10cfb0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10cfb8#64)
    (fet (kl := 32) hI sl0 rl0 29 53172 0x4e284b40#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5)
      0x10cfb4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  exact next _ _ hI

theorem seg1 (s : State) (hs : s.status = .Running)
    (next : ∀ m v, Inv Wset (m0 32) m → Safe Pg Wset (m0 32) lrA
      (mkS s 0x10d030#64 r8 0x7ffeffb0#64 ⟨false, true, false, true⟩ m v)) :
    ∀ m v, Inv Wset (m0 32) m → Safe Pg Wset (m0 32) lrA
      (mkS s 0x10cfb8#64 r8 0x7ffeffb0#64 ⟨false, true, false, true⟩ m v) := by
  intro m v hI
  refine vec_step (pc' := 0x10cfbc#64)
    (fet (kl := 32) hI sl0 rl0 30 53176 0x4e286800#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5)
      0x10cfb8#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10cfc0#64)
    (fet (kl := 32) hI sl0 rl0 31 53180 0x6e200bc5#32
      (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x05#5)
      0x10cfbc#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10cfc4#64)
    (fet (kl := 32) hI sl0 rl0 32 53184 0x4ebf87de#32
      (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5)
      0x10cfc0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10cfc8#64)
    (fet (kl := 32) hI sl0 rl0 33 53188 0x4e284b41#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5)
      0x10cfc4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10cfcc#64)
    (fet (kl := 32) hI sl0 rl0 34 53192 0x4e286821#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5)
      0x10cfc8#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10cfd0#64)
    (fet (kl := 32) hI sl0 rl0 35 53196 0x4e284b42#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5)
      0x10cfcc#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10cfd4#64)
    (fet (kl := 32) hI sl0 rl0 36 53200 0x4e286842#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5)
      0x10cfd0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10cfd8#64)
    (fet (kl := 32) hI sl0 rl0 37 53204 0x6e200bc6#32
      (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x06#5)
      0x10cfd4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10cfdc#64)
    (fet (kl := 32) hI sl0 rl0 38 53208 0x4ebf87de#32
      (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5)
      0x10cfd8#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10cfe0#64)
    (fet (kl := 32) hI sl0 rl0 39 53212 0x6e200bc7#32
      (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x07#5)
      0x10cfdc#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10cfe4#64)
    (fet (kl := 32) hI sl0 rl0 40 53216 0x4e284b44#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5)
      0x10cfe0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10cfe8#64)
    (fet (kl := 32) hI sl0 rl0 41 53220 0x4e286884#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5)
      0x10cfe4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10cfec#64)
    (fet (kl := 32) hI sl0 rl0 42 53224 0x4e284b46#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5)
      0x10cfe8#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10cff0#64)
    (fet (kl := 32) hI sl0 rl0 43 53228 0x4e2868c6#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5)
      0x10cfec#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10cff4#64)
    (fet (kl := 32) hI sl0 rl0 44 53232 0x4e284b45#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5)
      0x10cff0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10cff8#64)
    (fet (kl := 32) hI sl0 rl0 45 53236 0x4e2868a5#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5)
      0x10cff4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10cffc#64)
    (fet (kl := 32) hI sl0 rl0 46 53240 0x4e284b43#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5)
      0x10cff8#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d000#64)
    (fet (kl := 32) hI sl0 rl0 47 53244 0x4e286863#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5)
      0x10cffc#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d004#64)
    (fet (kl := 32) hI sl0 rl0 48 53248 0x4e284b47#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5)
      0x10d000#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d008#64)
    (fet (kl := 32) hI sl0 rl0 49 53252 0x4e2868e7#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5)
      0x10d004#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine ldp_off (pc' := 0x10d00c#64)
    (fet (kl := 32) hI sl0 rl0 50 53256 0xad41691c#32
      (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1c#5 0x1a#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000020#64))
      0x10d008#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x210020#64 16).1 (by decide +kernel : (m0 32).canRead 0x210020#64 16 = true)) ((hI.mono 0x210030#64 16).1 (by decide +kernel : (m0 32).canRead 0x210030#64 16 = true)) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d010#64)
    (fet (kl := 32) hI sl0 rl0 51 53260 0x4e284b66#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5)
      0x10d00c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d014#64)
    (fet (kl := 32) hI sl0 rl0 52 53264 0x4e2868c6#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5)
      0x10d010#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d018#64)
    (fet (kl := 32) hI sl0 rl0 53 53268 0x4e284b64#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5)
      0x10d014#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d01c#64)
    (fet (kl := 32) hI sl0 rl0 54 53272 0x4e286884#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5)
      0x10d018#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d020#64)
    (fet (kl := 32) hI sl0 rl0 55 53276 0x4e284b60#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5)
      0x10d01c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d024#64)
    (fet (kl := 32) hI sl0 rl0 56 53280 0x4e286800#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5)
      0x10d020#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d028#64)
    (fet (kl := 32) hI sl0 rl0 57 53284 0x4e284b65#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5)
      0x10d024#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d02c#64)
    (fet (kl := 32) hI sl0 rl0 58 53288 0x4e2868a5#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5)
      0x10d028#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d030#64)
    (fet (kl := 32) hI sl0 rl0 59 53292 0x4e284b67#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5)
      0x10d02c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  exact next _ _ hI

theorem seg2 (s : State) (hs : s.status = .Running)
    (next : ∀ m v, Inv Wset (m0 32) m → Safe Pg Wset (m0 32) lrA
      (mkS s 0x10d0a8#64 r8 0x7ffeffb0#64 ⟨false, true, false, true⟩ m v)) :
    ∀ m v, Inv Wset (m0 32) m → Safe Pg Wset (m0 32) lrA
      (mkS s 0x10d030#64 r8 0x7ffeffb0#64 ⟨false, true, false, true⟩ m v) := by
  intro m v hI
  refine vec_step (pc' := 0x10d034#64)
    (fet (kl := 32) hI sl0 rl0 60 53296 0x4e2868e7#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5)
      0x10d030#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d038#64)
    (fet (kl := 32) hI sl0 rl0 61 53300 0x4e284b61#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5)
      0x10d034#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d03c#64)
    (fet (kl := 32) hI sl0 rl0 62 53304 0x4e286821#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5)
      0x10d038#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d040#64)
    (fet (kl := 32) hI sl0 rl0 63 53308 0x4e284b62#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5)
      0x10d03c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d044#64)
    (fet (kl := 32) hI sl0 rl0 64 53312 0x4e286842#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5)
      0x10d040#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d048#64)
    (fet (kl := 32) hI sl0 rl0 65 53316 0x4e284b63#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5)
      0x10d044#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d04c#64)
    (fet (kl := 32) hI sl0 rl0 66 53320 0x4e286863#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5)
      0x10d048#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d050#64)
    (fet (kl := 32) hI sl0 rl0 67 53324 0x4e284b83#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5)
      0x10d04c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d054#64)
    (fet (kl := 32) hI sl0 rl0 68 53328 0x4e286863#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5)
      0x10d050#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d058#64)
    (fet (kl := 32) hI sl0 rl0 69 53332 0x4e284b82#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5)
      0x10d054#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d05c#64)
    (fet (kl := 32) hI sl0 rl0 70 53336 0x4e286842#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5)
      0x10d058#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d060#64)
    (fet (kl := 32) hI sl0 rl0 71 53340 0x4e284b86#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5)
      0x10d05c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d064#64)
    (fet (kl := 32) hI sl0 rl0 72 53344 0x4e2868c6#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5)
      0x10d060#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d068#64)
    (fet (kl := 32) hI sl0 rl0 73 53348 0x4e284b81#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5)
      0x10d064#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d06c#64)
    (fet (kl := 32) hI sl0 rl0 74 53352 0x4e286821#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5)
      0x10d068#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d070#64)
    (fet (kl := 32) hI sl0 rl0 75 53356 0x4e284b87#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5)
      0x10d06c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d074#64)
    (fet (kl := 32) hI sl0 rl0 76 53360 0x4e2868e7#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5)
      0x10d070#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d078#64)
    (fet (kl := 32) hI sl0 rl0 77 53364 0x4e284b85#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5)
      0x10d074#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d07c#64)
    (fet (kl := 32) hI sl0 rl0 78 53368 0x4e2868a5#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5)
      0x10d078#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d080#64)
    (fet (kl := 32) hI sl0 rl0 79 53372 0x4e284b80#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5)
      0x10d07c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d084#64)
    (fet (kl := 32) hI sl1 rl1 0 53376 0x4e286800#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5)
      0x10d080#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d088#64)
    (fet (kl := 32) hI sl1 rl1 1 53380 0x4e284b84#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5)
      0x10d084#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d08c#64)
    (fet (kl := 32) hI sl1 rl1 2 53384 0x4e286884#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5)
      0x10d088#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine ldp_off (pc' := 0x10d090#64)
    (fet (kl := 32) hI sl1 rl1 3 53388 0xad42711b#32
      (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1b#5 0x1c#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000040#64))
      0x10d08c#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x210040#64 16).1 (by decide +kernel : (m0 32).canRead 0x210040#64 16 = true)) ((hI.mono 0x210050#64 16).1 (by decide +kernel : (m0 32).canRead 0x210050#64 16 = true)) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d094#64)
    (fet (kl := 32) hI sl1 rl1 4 53392 0x4e284b41#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5)
      0x10d090#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d098#64)
    (fet (kl := 32) hI sl1 rl1 5 53396 0x4e286821#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5)
      0x10d094#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d09c#64)
    (fet (kl := 32) hI sl1 rl1 6 53400 0x4e284b42#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5)
      0x10d098#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d0a0#64)
    (fet (kl := 32) hI sl1 rl1 7 53404 0x4e286842#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5)
      0x10d09c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d0a4#64)
    (fet (kl := 32) hI sl1 rl1 8 53408 0x4e284b43#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5)
      0x10d0a0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d0a8#64)
    (fet (kl := 32) hI sl1 rl1 9 53412 0x4e286863#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5)
      0x10d0a4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  exact next _ _ hI

theorem seg3 (s : State) (hs : s.status = .Running)
    (next : ∀ m v, Inv Wset (m0 32) m → Safe Pg Wset (m0 32) lrA
      (mkS s 0x10d120#64 r8 0x7ffeffb0#64 ⟨false, true, false, true⟩ m v)) :
    ∀ m v, Inv Wset (m0 32) m → Safe Pg Wset (m0 32) lrA
      (mkS s 0x10d0a8#64 r8 0x7ffeffb0#64 ⟨false, true, false, true⟩ m v) := by
  intro m v hI
  refine vec_step (pc' := 0x10d0ac#64)
    (fet (kl := 32) hI sl1 rl1 10 53416 0x4e284b44#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5)
      0x10d0a8#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d0b0#64)
    (fet (kl := 32) hI sl1 rl1 11 53420 0x4e286884#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5)
      0x10d0ac#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d0b4#64)
    (fet (kl := 32) hI sl1 rl1 12 53424 0x4e284b45#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5)
      0x10d0b0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d0b8#64)
    (fet (kl := 32) hI sl1 rl1 13 53428 0x4e2868a5#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5)
      0x10d0b4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d0bc#64)
    (fet (kl := 32) hI sl1 rl1 14 53432 0x4e284b47#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5)
      0x10d0b8#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d0c0#64)
    (fet (kl := 32) hI sl1 rl1 15 53436 0x4e2868e7#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5)
      0x10d0bc#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d0c4#64)
    (fet (kl := 32) hI sl1 rl1 16 53440 0x4e284b40#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5)
      0x10d0c0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d0c8#64)
    (fet (kl := 32) hI sl1 rl1 17 53444 0x4e286800#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5)
      0x10d0c4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d0cc#64)
    (fet (kl := 32) hI sl1 rl1 18 53448 0x4e284b46#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5)
      0x10d0c8#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d0d0#64)
    (fet (kl := 32) hI sl1 rl1 19 53452 0x4e2868c6#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5)
      0x10d0cc#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d0d4#64)
    (fet (kl := 32) hI sl1 rl1 20 53456 0x4e284b67#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5)
      0x10d0d0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d0d8#64)
    (fet (kl := 32) hI sl1 rl1 21 53460 0x4e2868e7#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5)
      0x10d0d4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d0dc#64)
    (fet (kl := 32) hI sl1 rl1 22 53464 0x4e284b63#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5)
      0x10d0d8#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d0e0#64)
    (fet (kl := 32) hI sl1 rl1 23 53468 0x4e286863#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5)
      0x10d0dc#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d0e4#64)
    (fet (kl := 32) hI sl1 rl1 24 53472 0x4e284b66#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5)
      0x10d0e0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d0e8#64)
    (fet (kl := 32) hI sl1 rl1 25 53476 0x4e2868c6#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5)
      0x10d0e4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d0ec#64)
    (fet (kl := 32) hI sl1 rl1 26 53480 0x4e284b62#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5)
      0x10d0e8#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d0f0#64)
    (fet (kl := 32) hI sl1 rl1 27 53484 0x4e286842#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5)
      0x10d0ec#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d0f4#64)
    (fet (kl := 32) hI sl1 rl1 28 53488 0x4e284b60#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5)
      0x10d0f0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d0f8#64)
    (fet (kl := 32) hI sl1 rl1 29 53492 0x4e286800#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5)
      0x10d0f4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d0fc#64)
    (fet (kl := 32) hI sl1 rl1 30 53496 0x4e284b64#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5)
      0x10d0f8#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d100#64)
    (fet (kl := 32) hI sl1 rl1 31 53500 0x4e286884#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5)
      0x10d0fc#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d104#64)
    (fet (kl := 32) hI sl1 rl1 32 53504 0x4e284b61#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5)
      0x10d100#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d108#64)
    (fet (kl := 32) hI sl1 rl1 33 53508 0x4e286821#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5)
      0x10d104#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d10c#64)
    (fet (kl := 32) hI sl1 rl1 34 53512 0x4e284b65#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5)
      0x10d108#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d110#64)
    (fet (kl := 32) hI sl1 rl1 35 53516 0x4e2868a5#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5)
      0x10d10c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d114#64)
    (fet (kl := 32) hI sl1 rl1 36 53520 0x4e284b80#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5)
      0x10d110#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d118#64)
    (fet (kl := 32) hI sl1 rl1 37 53524 0x4e286800#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5)
      0x10d114#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d11c#64)
    (fet (kl := 32) hI sl1 rl1 38 53528 0x4e284b86#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5)
      0x10d118#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d120#64)
    (fet (kl := 32) hI sl1 rl1 39 53532 0x4e2868c6#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5)
      0x10d11c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  exact next _ _ hI

theorem seg4 (s : State) (hs : s.status = .Running)
    (next : ∀ m v, Inv Wset (m0 32) m → Safe Pg Wset (m0 32) lrA
      (mkS s 0x10d198#64 r8 0x7ffeffb0#64 ⟨false, true, false, true⟩ m v)) :
    ∀ m v, Inv Wset (m0 32) m → Safe Pg Wset (m0 32) lrA
      (mkS s 0x10d120#64 r8 0x7ffeffb0#64 ⟨false, true, false, true⟩ m v) := by
  intro m v hI
  refine ldp_off (pc' := 0x10d124#64)
    (fet (kl := 32) hI sl1 rl1 40 53536 0xad436d1a#32
      (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1a#5 0x1b#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000060#64))
      0x10d120#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x210060#64 16).1 (by decide +kernel : (m0 32).canRead 0x210060#64 16 = true)) ((hI.mono 0x210070#64 16).1 (by decide +kernel : (m0 32).canRead 0x210070#64 16 = true)) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d128#64)
    (fet (kl := 32) hI sl1 rl1 41 53540 0x4e284b84#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5)
      0x10d124#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d12c#64)
    (fet (kl := 32) hI sl1 rl1 42 53544 0x4e286884#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5)
      0x10d128#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d130#64)
    (fet (kl := 32) hI sl1 rl1 43 53548 0x4e284b87#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5)
      0x10d12c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d134#64)
    (fet (kl := 32) hI sl1 rl1 44 53552 0x4e2868e7#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5)
      0x10d130#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d138#64)
    (fet (kl := 32) hI sl1 rl1 45 53556 0x4e284b85#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5)
      0x10d134#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d13c#64)
    (fet (kl := 32) hI sl1 rl1 46 53560 0x4e2868a5#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5)
      0x10d138#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d140#64)
    (fet (kl := 32) hI sl1 rl1 47 53564 0x4e284b82#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5)
      0x10d13c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d144#64)
    (fet (kl := 32) hI sl1 rl1 48 53568 0x4e286842#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5)
      0x10d140#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d148#64)
    (fet (kl := 32) hI sl1 rl1 49 53572 0x4e284b83#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5)
      0x10d144#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d14c#64)
    (fet (kl := 32) hI sl1 rl1 50 53576 0x4e286863#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5)
      0x10d148#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d150#64)
    (fet (kl := 32) hI sl1 rl1 51 53580 0x4e284b81#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5)
      0x10d14c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d154#64)
    (fet (kl := 32) hI sl1 rl1 52 53584 0x4e286821#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5)
      0x10d150#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d158#64)
    (fet (kl := 32) hI sl1 rl1 53 53588 0x4e284b44#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5)
      0x10d154#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d15c#64)
    (fet (kl := 32) hI sl1 rl1 54 53592 0x4e286884#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5)
      0x10d158#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d160#64)
    (fet (kl := 32) hI sl1 rl1 55 53596 0x4e284b43#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5)
      0x10d15c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d164#64)
    (fet (kl := 32) hI sl1 rl1 56 53600 0x4e286863#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5)
      0x10d160#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d168#64)
    (fet (kl := 32) hI sl1 rl1 57 53604 0x4e284b47#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5)
      0x10d164#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d16c#64)
    (fet (kl := 32) hI sl1 rl1 58 53608 0x4e2868e7#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5)
      0x10d168#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d170#64)
    (fet (kl := 32) hI sl1 rl1 59 53612 0x4e284b46#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5)
      0x10d16c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d174#64)
    (fet (kl := 32) hI sl1 rl1 60 53616 0x4e2868c6#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5)
      0x10d170#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d178#64)
    (fet (kl := 32) hI sl1 rl1 61 53620 0x4e284b40#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5)
      0x10d174#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d17c#64)
    (fet (kl := 32) hI sl1 rl1 62 53624 0x4e286800#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5)
      0x10d178#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d180#64)
    (fet (kl := 32) hI sl1 rl1 63 53628 0x4e284b45#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5)
      0x10d17c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d184#64)
    (fet (kl := 32) hI sl1 rl1 64 53632 0x4e2868a5#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5)
      0x10d180#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d188#64)
    (fet (kl := 32) hI sl1 rl1 65 53636 0x4e284b42#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5)
      0x10d184#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d18c#64)
    (fet (kl := 32) hI sl1 rl1 66 53640 0x4e286842#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5)
      0x10d188#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d190#64)
    (fet (kl := 32) hI sl1 rl1 67 53644 0x4e284b41#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5)
      0x10d18c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d194#64)
    (fet (kl := 32) hI sl1 rl1 68 53648 0x4e286821#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5)
      0x10d190#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine ldp_off (pc' := 0x10d198#64)
    (fet (kl := 32) hI sl1 rl1 69 53652 0xad44691c#32
      (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1c#5 0x1a#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x0000000000000080#64))
      0x10d194#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x210080#64 16).1 (by decide +kernel : (m0 32).canRead 0x210080#64 16 = true)) ((hI.mono 0x210090#64 16).1 (by decide +kernel : (m0 32).canRead 0x210090#64 16 = true)) (by decide) hI (fun v => ?_)
  exact next _ _ hI

theorem seg5 (s : State) (hs : s.status = .Running)
    (next : ∀ m v, Inv Wset (m0 32) m → Safe Pg Wset (m0 32) lrA
      (mkS s 0x10d210#64 r9 0x7ffeffb0#64 ⟨false, true, false, true⟩ m v)) :
    ∀ m v, Inv Wset (m0 32) m → Safe Pg Wset (m0 32) lrA
      (mkS s 0x10d198#64 r8 0x7ffeffb0#64 ⟨false, true, false, true⟩ m v) := by
  intro m v hI
  refine vec_step (pc' := 0x10d19c#64)
    (fet (kl := 32) hI sl1 rl1 70 53656 0x4e284b65#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5)
      0x10d198#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d1a0#64)
    (fet (kl := 32) hI sl1 rl1 71 53660 0x4e2868a5#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5)
      0x10d19c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d1a4#64)
    (fet (kl := 32) hI sl1 rl1 72 53664 0x4e284b60#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5)
      0x10d1a0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d1a8#64)
    (fet (kl := 32) hI sl1 rl1 73 53668 0x4e286800#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5)
      0x10d1a4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d1ac#64)
    (fet (kl := 32) hI sl1 rl1 74 53672 0x4e284b63#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5)
      0x10d1a8#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d1b0#64)
    (fet (kl := 32) hI sl1 rl1 75 53676 0x4e286863#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5)
      0x10d1ac#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d1b4#64)
    (fet (kl := 32) hI sl1 rl1 76 53680 0x4e284b62#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5)
      0x10d1b0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d1b8#64)
    (fet (kl := 32) hI sl1 rl1 77 53684 0x4e286842#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5)
      0x10d1b4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d1bc#64)
    (fet (kl := 32) hI sl1 rl1 78 53688 0x4e284b67#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5)
      0x10d1b8#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d1c0#64)
    (fet (kl := 32) hI sl1 rl1 79 53692 0x4e2868e7#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5)
      0x10d1bc#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d1c4#64)
    (fet (kl := 32) hI sl2 rl2 0 53696 0x4e284b64#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5)
      0x10d1c0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d1c8#64)
    (fet (kl := 32) hI sl2 rl2 1 53700 0x4e286884#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5)
      0x10d1c4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d1cc#64)
    (fet (kl := 32) hI sl2 rl2 2 53704 0x4e284b61#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5)
      0x10d1c8#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d1d0#64)
    (fet (kl := 32) hI sl2 rl2 3 53708 0x4e286821#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5)
      0x10d1cc#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d1d4#64)
    (fet (kl := 32) hI sl2 rl2 4 53712 0x4e284b66#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5)
      0x10d1d0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d1d8#64)
    (fet (kl := 32) hI sl2 rl2 5 53716 0x4e2868c6#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5)
      0x10d1d4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine pure_step (pc' := 0x10d1dc#64) (r' := r9) (sp' := 0x7ffeffb0#64) (ps' := ⟨false, true, false, true⟩)
    (fet (kl := 32) hI sl2 rl2 6 53720 0x9279e0a5#32
      (Arm64.Instr.logicalImm (Arm64.RegWidth.W64) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) 0xffffffffffffff80#64)
      0x10d1d8#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d1e0#64)
    (fet (kl := 32) hI sl2 rl2 7 53724 0x4e284b87#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5)
      0x10d1dc#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d1e4#64)
    (fet (kl := 32) hI sl2 rl2 8 53728 0x4e2868e7#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5)
      0x10d1e0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d1e8#64)
    (fet (kl := 32) hI sl2 rl2 9 53732 0x4e284b85#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5)
      0x10d1e4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d1ec#64)
    (fet (kl := 32) hI sl2 rl2 10 53736 0x4e2868a5#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5)
      0x10d1e8#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d1f0#64)
    (fet (kl := 32) hI sl2 rl2 11 53740 0x4e284b80#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5)
      0x10d1ec#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d1f4#64)
    (fet (kl := 32) hI sl2 rl2 12 53744 0x4e286800#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5)
      0x10d1f0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d1f8#64)
    (fet (kl := 32) hI sl2 rl2 13 53748 0x4e284b81#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5)
      0x10d1f4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d1fc#64)
    (fet (kl := 32) hI sl2 rl2 14 53752 0x4e286821#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5)
      0x10d1f8#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d200#64)
    (fet (kl := 32) hI sl2 rl2 15 53756 0x4e284b82#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5)
      0x10d1fc#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d204#64)
    (fet (kl := 32) hI sl2 rl2 16 53760 0x4e286842#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5)
      0x10d200#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d208#64)
    (fet (kl := 32) hI sl2 rl2 17 53764 0x4e284b84#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5)
      0x10d204#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d20c#64)
    (fet (kl := 32) hI sl2 rl2 18 53768 0x4e286884#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5)
      0x10d208#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d210#64)
    (fet (kl := 32) hI sl2 rl2 19 53772 0x4e284b83#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5)
      0x10d20c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  exact next _ _ hI

theorem seg6 (s : State) (hs : s.status = .Running)
    (next : ∀ m v, Inv Wset (m0 32) m → Safe Pg Wset (m0 32) lrA
      (mkS s 0x10d288#64 r11 0x7ffeffb0#64 ⟨false, true, false, true⟩ m v)) :
    ∀ m v, Inv Wset (m0 32) m → Safe Pg Wset (m0 32) lrA
      (mkS s 0x10d210#64 r9 0x7ffeffb0#64 ⟨false, true, false, true⟩ m v) := by
  intro m v hI
  refine vec_step (pc' := 0x10d214#64)
    (fet (kl := 32) hI sl2 rl2 20 53776 0x4e286863#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5)
      0x10d210#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d218#64)
    (fet (kl := 32) hI sl2 rl2 21 53780 0x4e284b86#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5)
      0x10d214#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d21c#64)
    (fet (kl := 32) hI sl2 rl2 22 53784 0x4e2868c6#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5)
      0x10d218#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d220#64)
    (fet (kl := 32) hI sl2 rl2 23 53788 0x4e284b42#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5)
      0x10d21c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d224#64)
    (fet (kl := 32) hI sl2 rl2 24 53792 0x4e286842#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5)
      0x10d220#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine ld1 (pc' := 0x10d228#64)
    (fet (kl := 32) hI sl2 rl2 25 53796 0x4c407073#32
      (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x03#5) false 0x00#5 0x13#5)
      0x10d224#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x230000#64 16).1 (by decide +kernel : (m0 32).canRead 0x230000#64 16 = true)) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d22c#64)
    (fet (kl := 32) hI sl2 rl2 26 53800 0x6e134273#32
      (Arm64.Instr.simdExt true 0x13#5 0x8#4 0x13#5 0x13#5)
      0x10d228#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d230#64)
    (fet (kl := 32) hI sl2 rl2 27 53804 0x4e200a73#32
      (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x13#5 0x13#5)
      0x10d22c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine ldp_off (pc' := 0x10d234#64)
    (fet (kl := 32) hI sl2 rl2 28 53808 0xad45711b#32
      (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1b#5 0x1c#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x00000000000000a0#64))
      0x10d230#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x2100a0#64 16).1 (by decide +kernel : (m0 32).canRead 0x2100a0#64 16 = true)) ((hI.mono 0x2100b0#64 16).1 (by decide +kernel : (m0 32).canRead 0x2100b0#64 16 = true)) (by decide) hI (fun v => ?_)
  refine pure_step (pc' := 0x10d238#64) (r' := r10) (sp' := 0x7ffeffb0#64) (ps' := ⟨false, true, false, true⟩)
    (fet (kl := 32) hI sl2 rl2 29 53812 0x8b410c04#32
      (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x01#5) (Arm64.ShiftType.LSR) 3)
      0x10d234#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine pure_step (pc' := 0x10d23c#64) (r' := r11) (sp' := 0x7ffeffb0#64) (ps' := ⟨false, true, false, true⟩)
    (fet (kl := 32) hI sl2 rl2 30 53816 0x8b0000a5#32
      (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x00#5) (Arm64.ShiftType.LSL) 0)
      0x10d238#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d240#64)
    (fet (kl := 32) hI sl2 rl2 31 53820 0x4e284b43#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5)
      0x10d23c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d244#64)
    (fet (kl := 32) hI sl2 rl2 32 53824 0x4e286863#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5)
      0x10d240#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d248#64)
    (fet (kl := 32) hI sl2 rl2 33 53828 0x4e284b46#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5)
      0x10d244#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d24c#64)
    (fet (kl := 32) hI sl2 rl2 34 53832 0x4e2868c6#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5)
      0x10d248#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d250#64)
    (fet (kl := 32) hI sl2 rl2 35 53836 0x4e284b44#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5)
      0x10d24c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d254#64)
    (fet (kl := 32) hI sl2 rl2 36 53840 0x4e286884#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5)
      0x10d250#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d258#64)
    (fet (kl := 32) hI sl2 rl2 37 53844 0x4e284b45#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5)
      0x10d254#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d25c#64)
    (fet (kl := 32) hI sl2 rl2 38 53848 0x4e2868a5#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5)
      0x10d258#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d260#64)
    (fet (kl := 32) hI sl2 rl2 39 53852 0x4e284b47#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5)
      0x10d25c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d264#64)
    (fet (kl := 32) hI sl2 rl2 40 53856 0x4e2868e7#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5)
      0x10d260#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d268#64)
    (fet (kl := 32) hI sl2 rl2 41 53860 0x4e284b40#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5)
      0x10d264#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d26c#64)
    (fet (kl := 32) hI sl2 rl2 42 53864 0x4e286800#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5)
      0x10d268#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d270#64)
    (fet (kl := 32) hI sl2 rl2 43 53868 0x4e284b41#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5)
      0x10d26c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d274#64)
    (fet (kl := 32) hI sl2 rl2 44 53872 0x4e286821#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5)
      0x10d270#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d278#64)
    (fet (kl := 32) hI sl2 rl2 45 53876 0x4e284b64#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5)
      0x10d274#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d27c#64)
    (fet (kl := 32) hI sl2 rl2 46 53880 0x4e286884#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5)
      0x10d278#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d280#64)
    (fet (kl := 32) hI sl2 rl2 47 53884 0x4e284b67#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5)
      0x10d27c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d284#64)
    (fet (kl := 32) hI sl2 rl2 48 53888 0x4e2868e7#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5)
      0x10d280#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d288#64)
    (fet (kl := 32) hI sl2 rl2 49 53892 0x4e284b65#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5)
      0x10d284#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  exact next _ _ hI

theorem seg7 (s : State) (hs : s.status = .Running)
    (next : ∀ m v, Inv Wset (m0 32) m → Safe Pg Wset (m0 32) lrA
      (mkS s 0x10d300#64 r11 0x7ffeffb0#64 ⟨false, true, false, true⟩ m v)) :
    ∀ m v, Inv Wset (m0 32) m → Safe Pg Wset (m0 32) lrA
      (mkS s 0x10d288#64 r11 0x7ffeffb0#64 ⟨false, true, false, true⟩ m v) := by
  intro m v hI
  refine vec_step (pc' := 0x10d28c#64)
    (fet (kl := 32) hI sl2 rl2 50 53896 0x4e2868a5#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5)
      0x10d288#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d290#64)
    (fet (kl := 32) hI sl2 rl2 51 53900 0x4e284b61#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5)
      0x10d28c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d294#64)
    (fet (kl := 32) hI sl2 rl2 52 53904 0x4e286821#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5)
      0x10d290#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d298#64)
    (fet (kl := 32) hI sl2 rl2 53 53908 0x4e284b62#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5)
      0x10d294#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d29c#64)
    (fet (kl := 32) hI sl2 rl2 54 53912 0x4e286842#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5)
      0x10d298#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d2a0#64)
    (fet (kl := 32) hI sl2 rl2 55 53916 0x4e284b60#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5)
      0x10d29c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d2a4#64)
    (fet (kl := 32) hI sl2 rl2 56 53920 0x4e286800#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5)
      0x10d2a0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d2a8#64)
    (fet (kl := 32) hI sl2 rl2 57 53924 0x4e284b66#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5)
      0x10d2a4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d2ac#64)
    (fet (kl := 32) hI sl2 rl2 58 53928 0x4e2868c6#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5)
      0x10d2a8#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d2b0#64)
    (fet (kl := 32) hI sl2 rl2 59 53932 0x4e284b63#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5)
      0x10d2ac#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d2b4#64)
    (fet (kl := 32) hI sl2 rl2 60 53936 0x4e286863#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5)
      0x10d2b0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine ldp_off (pc' := 0x10d2b8#64)
    (fet (kl := 32) hI sl2 rl2 61 53940 0xad466d1a#32
      (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x1a#5 0x1b#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x00000000000000c0#64))
      0x10d2b4#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x2100c0#64 16).1 (by decide +kernel : (m0 32).canRead 0x2100c0#64 16 = true)) ((hI.mono 0x2100d0#64 16).1 (by decide +kernel : (m0 32).canRead 0x2100d0#64 16 = true)) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d2bc#64)
    (fet (kl := 32) hI sl2 rl2 62 53944 0x4e284b80#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1c#5)
      0x10d2b8#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d2c0#64)
    (fet (kl := 32) hI sl2 rl2 63 53948 0x4e286800#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5)
      0x10d2bc#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d2c4#64)
    (fet (kl := 32) hI sl2 rl2 64 53952 0x4ebf87de#32
      (Arm64.Instr.simdThreeSame true false 0x2#2 0x1f#5 0x10#5 0x1e#5 0x1e#5)
      0x10d2c0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d2c8#64)
    (fet (kl := 32) hI sl2 rl2 65 53956 0x4e284b87#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1c#5)
      0x10d2c4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d2cc#64)
    (fet (kl := 32) hI sl2 rl2 66 53960 0x4e2868e7#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5)
      0x10d2c8#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d2d0#64)
    (fet (kl := 32) hI sl2 rl2 67 53964 0x4e284b83#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1c#5)
      0x10d2cc#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d2d4#64)
    (fet (kl := 32) hI sl2 rl2 68 53968 0x4e286863#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5)
      0x10d2d0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d2d8#64)
    (fet (kl := 32) hI sl2 rl2 69 53972 0x4e284b81#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1c#5)
      0x10d2d4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d2dc#64)
    (fet (kl := 32) hI sl2 rl2 70 53976 0x4e286821#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5)
      0x10d2d8#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d2e0#64)
    (fet (kl := 32) hI sl2 rl2 71 53980 0x4e284b85#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1c#5)
      0x10d2dc#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d2e4#64)
    (fet (kl := 32) hI sl2 rl2 72 53984 0x4e2868a5#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5)
      0x10d2e0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d2e8#64)
    (fet (kl := 32) hI sl2 rl2 73 53988 0x4e284b84#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1c#5)
      0x10d2e4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d2ec#64)
    (fet (kl := 32) hI sl2 rl2 74 53992 0x4e286884#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5)
      0x10d2e8#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d2f0#64)
    (fet (kl := 32) hI sl2 rl2 75 53996 0x4e284b82#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1c#5)
      0x10d2ec#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d2f4#64)
    (fet (kl := 32) hI sl2 rl2 76 54000 0x4e286842#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5)
      0x10d2f0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d2f8#64)
    (fet (kl := 32) hI sl2 rl2 77 54004 0x4e284b86#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1c#5)
      0x10d2f4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d2fc#64)
    (fet (kl := 32) hI sl2 rl2 78 54008 0x4e2868c6#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5)
      0x10d2f8#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine ldr_off (pc' := 0x10d300#64)
    (fet (kl := 32) hI sl2 rl2 79 54012 0x3dc0391c#32
      (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x1c#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x08#5) 0x00000000000000e0#64))
      0x10d2fc#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x2100e0#64 16).1 (by decide +kernel : (m0 32).canRead 0x2100e0#64 16 = true)) (by decide) hI (fun v => ?_)
  exact next _ _ hI

theorem seg8 (s : State) (hs : s.status = .Running)
    (next : ∀ m v, Inv Wset (m0 32) m → Safe Pg Wset (m0 32) lrA
      (mkS s 0x10de48#64 r13 0x7ffeffb0#64 ⟨false, false, true, false⟩ m v)) :
    ∀ m v, Inv Wset (m0 32) m → Safe Pg Wset (m0 32) lrA
      (mkS s 0x10d300#64 r11 0x7ffeffb0#64 ⟨false, true, false, true⟩ m v) := by
  intro m v hI
  refine vec_step (pc' := 0x10d304#64)
    (fet (kl := 32) hI sl3 rl3 0 54016 0x4e284b41#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1a#5)
      0x10d300#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d308#64)
    (fet (kl := 32) hI sl3 rl3 1 54020 0x4e286821#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x01#5 0x01#5)
      0x10d304#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d30c#64)
    (fet (kl := 32) hI sl3 rl3 2 54024 0x4e284b44#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1a#5)
      0x10d308#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d310#64)
    (fet (kl := 32) hI sl3 rl3 3 54028 0x4e286884#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x04#5 0x04#5)
      0x10d30c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d314#64)
    (fet (kl := 32) hI sl3 rl3 4 54032 0x4e284b45#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1a#5)
      0x10d310#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d318#64)
    (fet (kl := 32) hI sl3 rl3 5 54036 0x4e2868a5#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x05#5 0x05#5)
      0x10d314#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine pure_step (pc' := 0x10d31c#64) (r' := r11) (sp' := 0x7ffeffb0#64) (ps' := ⟨true, false, false, true⟩)
    (fet (kl := 32) hI sl3 rl3 6 54040 0xeb05001f#32
      (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0)
      0x10d318#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d320#64)
    (fet (kl := 32) hI sl3 rl3 7 54044 0x4e284b43#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1a#5)
      0x10d31c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d324#64)
    (fet (kl := 32) hI sl3 rl3 8 54048 0x4e286863#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x03#5 0x03#5)
      0x10d320#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d328#64)
    (fet (kl := 32) hI sl3 rl3 9 54052 0x4e284b42#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1a#5)
      0x10d324#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d32c#64)
    (fet (kl := 32) hI sl3 rl3 10 54056 0x4e286842#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x02#5 0x02#5)
      0x10d328#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d330#64)
    (fet (kl := 32) hI sl3 rl3 11 54060 0x4e284b46#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1a#5)
      0x10d32c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d334#64)
    (fet (kl := 32) hI sl3 rl3 12 54064 0x4e2868c6#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x06#5 0x06#5)
      0x10d330#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d338#64)
    (fet (kl := 32) hI sl3 rl3 13 54068 0x4e284b40#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1a#5)
      0x10d334#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d33c#64)
    (fet (kl := 32) hI sl3 rl3 14 54072 0x4e286800#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x00#5 0x00#5)
      0x10d338#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d340#64)
    (fet (kl := 32) hI sl3 rl3 15 54076 0x4e284b47#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1a#5)
      0x10d33c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d344#64)
    (fet (kl := 32) hI sl3 rl3 16 54080 0x4e2868e7#32
      (Arm64.Instr.aes (Arm64.AesOp.AESMC) 0x07#5 0x07#5)
      0x10d340#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d348#64)
    (fet (kl := 32) hI sl3 rl3 17 54084 0x4e284b65#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x05#5 0x1b#5)
      0x10d344#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d34c#64)
    (fet (kl := 32) hI sl3 rl3 18 54088 0x4e284b61#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x01#5 0x1b#5)
      0x10d348#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d350#64)
    (fet (kl := 32) hI sl3 rl3 19 54092 0x4e284b62#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x02#5 0x1b#5)
      0x10d34c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d354#64)
    (fet (kl := 32) hI sl3 rl3 20 54096 0x4e284b60#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x00#5 0x1b#5)
      0x10d350#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d358#64)
    (fet (kl := 32) hI sl3 rl3 21 54100 0x4e284b64#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x04#5 0x1b#5)
      0x10d354#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d35c#64)
    (fet (kl := 32) hI sl3 rl3 22 54104 0x4e284b66#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x06#5 0x1b#5)
      0x10d358#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d360#64)
    (fet (kl := 32) hI sl3 rl3 23 54108 0x4e284b63#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x03#5 0x1b#5)
      0x10d35c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10d364#64)
    (fet (kl := 32) hI sl3 rl3 24 54112 0x4e284b67#32
      (Arm64.Instr.aes (Arm64.AesOp.AESE) 0x07#5 0x1b#5)
      0x10d360#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine pure_step (pc' := 0x10de38#64) (r' := r11) (sp' := 0x7ffeffb0#64) (ps' := ⟨true, false, false, true⟩)
    (fet (kl := 32) hI sl3 rl3 25 54116 0x540056aa#32
      (Arm64.Instr.bCond (Arm64.CondCode.GE) 0x0000000000000ad4#64)
      0x10d364#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine vec_step (pc' := 0x10de3c#64)
    (fet (kl := 32) hI sl4 rl4 0 56888 0x6e134270#32
      (Arm64.Instr.simdExt true 0x13#5 0x8#4 0x13#5 0x10#5)
      0x10de38#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine pure_step (pc' := 0x10de40#64) (r' := r12) (sp' := 0x7ffeffb0#64) (ps' := ⟨true, false, false, true⟩)
    (fet (kl := 32) hI sl4 rl4 1 56892 0xcb000085#32
      (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x00#5) (Arm64.ShiftType.LSL) 0)
      0x10de3c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine pure_step (pc' := 0x10de44#64) (r' := r12) (sp' := 0x7ffeffb0#64) (ps' := ⟨false, false, true, false⟩)
    (fet (kl := 32) hI sl4 rl4 2 56896 0xf101c0bf#32
      (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) 0x070#12 false)
      0x10de40#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine ldr_post (pc' := 0x10de48#64) (r' := r13)
    (fet (kl := 32) hI sl4 rl4 3 56900 0x3cc10409#32
      (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64))
      0x10de44#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x7fffffffffffff80#64 16).1 (by decide +kernel : (m0 32).canRead 0x7fffffffffffff80#64 16 = true)) (by decide) (by decide +kernel) hI (fun v => ?_)
  exact next _ _ hI

theorem seg9 (s : State) (hs : s.status = .Running)
    (next : ∀ m v, Inv Wset (m0 32) m → Safe Pg Wset (m0 32) lrA
      (mkS s 0x10df78#64 r17 0x7ffeffb0#64 ⟨false, false, true, false⟩ m v)) :
    ∀ m v, Inv Wset (m0 32) m → Safe Pg Wset (m0 32) lrA
      (mkS s 0x10de48#64 r13 0x7ffeffb0#64 ⟨false, false, true, false⟩ m v) := by
  intro m v hI
  refine ldp_off (pc' := 0x10de4c#64)
    (fet (kl := 32) hI sl4 rl4 4 56904 0xad466478#32
      (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x18#5 0x19#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000c0#64))
      0x10de48#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x2300c0#64 16).1 (by decide +kernel : (m0 32).canRead 0x2300c0#64 16 = true)) ((hI.mono 0x2300d0#64 16).1 (by decide +kernel : (m0 32).canRead 0x2300d0#64 16 = true)) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10de50#64)
    (fet (kl := 32) hI sl4 rl4 5 56908 0x6e194339#32
      (Arm64.Instr.simdExt true 0x19#5 0x8#4 0x19#5 0x19#5)
      0x10de4c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10de54#64)
    (fet (kl := 32) hI sl4 rl4 6 56912 0x4ebc1f9d#32
      (Arm64.Instr.simdThreeSame true false 0x2#2 0x1c#5 0x03#5 0x1c#5 0x1d#5)
      0x10de50#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine ldp_off (pc' := 0x10de58#64)
    (fet (kl := 32) hI sl4 rl4 7 56916 0xad445474#32
      (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x14#5 0x15#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000080#64))
      0x10de54#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x230080#64 16).1 (by decide +kernel : (m0 32).canRead 0x230080#64 16 = true)) ((hI.mono 0x230090#64 16).1 (by decide +kernel : (m0 32).canRead 0x230090#64 16 = true)) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10de5c#64)
    (fet (kl := 32) hI sl4 rl4 8 56920 0x6e144294#32
      (Arm64.Instr.simdExt true 0x14#5 0x8#4 0x14#5 0x14#5)
      0x10de58#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10de60#64)
    (fet (kl := 32) hI sl4 rl4 9 56924 0xce00752c#32
      (Arm64.Instr.cryptoSha3FourReg false 0x00#5 0x1d#5 0x09#5 0x0c#5)
      0x10de5c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine ldp_off (pc' := 0x10de64#64)
    (fet (kl := 32) hI sl4 rl4 10 56928 0xad455c76#32
      (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.Q128) 0x16#5 0x17#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x00000000000000a0#64))
      0x10de60#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x2300a0#64 16).1 (by decide +kernel : (m0 32).canRead 0x2300a0#64 16 = true)) ((hI.mono 0x2300b0#64 16).1 (by decide +kernel : (m0 32).canRead 0x2300b0#64 16 = true)) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10de68#64)
    (fet (kl := 32) hI sl4 rl4 11 56932 0x6e1642d6#32
      (Arm64.Instr.simdExt true 0x16#5 0x8#4 0x16#5 0x16#5)
      0x10de64#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10de6c#64)
    (fet (kl := 32) hI sl4 rl4 12 56936 0x6e1742f7#32
      (Arm64.Instr.simdExt true 0x17#5 0x8#4 0x17#5 0x17#5)
      0x10de68#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine pure_step (pc' := 0x10df28#64) (r' := r13) (sp' := 0x7ffeffb0#64) (ps' := ⟨false, false, true, false⟩)
    (fet (kl := 32) hI sl4 rl4 13 56940 0x540005ec#32
      (Arm64.Instr.bCond (Arm64.CondCode.GT) 0x00000000000000bc#64)
      0x10de6c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine vec_step (pc' := 0x10df2c#64)
    (fet (kl := 32) hI sl5 rl5 0 57128 0x4e200928#32
      (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5)
      0x10df28#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine ldr_post (pc' := 0x10df30#64) (r' := r14)
    (fet (kl := 32) hI sl5 rl5 1 57132 0x3cc10409#32
      (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64))
      0x10df2c#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x7fffffffffffff90#64 16).1 (by decide +kernel : (m0 32).canRead 0x7fffffffffffff90#64 16 = true)) (by decide) (by decide +kernel) hI (fun v => ?_)
  refine st1_post (pc' := 0x10df34#64) (r' := r15)
    (fet (kl := 32) hI sl5 rl5 2 57136 0x4c9f704c#32
      (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x0c#5)
      0x10df30#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x400000#64 16).2 (by decide +kernel : (m0 32).canWrite 0x400000#64 16 = true)) (by decide +kernel) (by decide) (by decide +kernel) hI (fun m v hI => ?_)
  refine vec_step (pc' := 0x10df38#64)
    (fet (kl := 32) hI sl5 rl5 3 57140 0x6e084712#32
      (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x18#5 0x12#5)
      0x10df34#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10df3c#64)
    (fet (kl := 32) hI sl5 rl5 4 57144 0x6e301d08#32
      (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5)
      0x10df38#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10df40#64)
    (fet (kl := 32) hI sl5 rl5 5 57148 0x6e08451b#32
      (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5)
      0x10df3c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10df44#64)
    (fet (kl := 32) hI sl5 rl5 6 57152 0xce01752c#32
      (Arm64.Instr.cryptoSha3FourReg false 0x01#5 0x1d#5 0x09#5 0x0c#5)
      0x10df40#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10df48#64)
    (fet (kl := 32) hI sl5 rl5 7 57156 0x4ef9e111#32
      (Arm64.Instr.simdPmull true true 0x19#5 0x08#5 0x11#5)
      0x10df44#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10df4c#64)
    (fet (kl := 32) hI sl5 rl5 8 57160 0x2e281f7b#32
      (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5)
      0x10df48#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10df50#64)
    (fet (kl := 32) hI sl5 rl5 9 57164 0x0f00e410#32
      (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5)
      0x10df4c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10df54#64)
    (fet (kl := 32) hI sl5 rl5 10 57168 0x0ef9e113#32
      (Arm64.Instr.simdPmull false true 0x19#5 0x08#5 0x13#5)
      0x10df50#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10df58#64)
    (fet (kl := 32) hI sl5 rl5 11 57172 0x0ef2e372#32
      (Arm64.Instr.simdPmull false true 0x12#5 0x1b#5 0x12#5)
      0x10df54#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10df5c#64)
    (fet (kl := 32) hI sl5 rl5 12 57176 0x4e200928#32
      (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5)
      0x10df58#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10df60#64)
    (fet (kl := 32) hI sl5 rl5 13 57180 0x6e301d08#32
      (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5)
      0x10df5c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine ldr_post (pc' := 0x10df64#64) (r' := r16)
    (fet (kl := 32) hI sl5 rl5 14 57184 0x3cc10409#32
      (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64))
      0x10df60#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x7fffffffffffffa0#64 16).1 (by decide +kernel : (m0 32).canRead 0x7fffffffffffffa0#64 16 = true)) (by decide) (by decide +kernel) hI (fun v => ?_)
  refine vec_step (pc' := 0x10df68#64)
    (fet (kl := 32) hI sl5 rl5 15 57188 0x0f00e410#32
      (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5)
      0x10df64#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10df6c#64)
    (fet (kl := 32) hI sl5 rl5 16 57192 0x6e08451b#32
      (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5)
      0x10df68#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine st1_post (pc' := 0x10df70#64) (r' := r17)
    (fet (kl := 32) hI sl5 rl5 17 57196 0x4c9f704c#32
      (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x0c#5)
      0x10df6c#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x400010#64 16).2 (by decide +kernel : (m0 32).canWrite 0x400010#64 16 = true)) (by decide +kernel) (by decide) (by decide +kernel) hI (fun m v hI => ?_)
  refine vec_step (pc' := 0x10df74#64)
    (fet (kl := 32) hI sl5 rl5 18 57200 0x4ef7e11c#32
      (Arm64.Instr.simdPmull true true 0x17#5 0x08#5 0x1c#5)
      0x10df70#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10df78#64)
    (fet (kl := 32) hI sl5 rl5 19 57204 0x0ef7e11a#32
      (Arm64.Instr.simdPmull false true 0x17#5 0x08#5 0x1a#5)
      0x10df74#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  exact next _ _ hI

theorem seg10 (s : State) (hs : s.status = .Running)
    (next : ∀ m v, Inv Wset (m0 32) m → Safe Pg Wset (m0 32) lrA
      (mkS s 0x10dff0#64 r20 0x7ffeffb0#64 ⟨false, false, true, false⟩ m v)) :
    ∀ m v, Inv Wset (m0 32) m → Safe Pg Wset (m0 32) lrA
      (mkS s 0x10df78#64 r17 0x7ffeffb0#64 ⟨false, false, true, false⟩ m v) := by
  intro m v hI
  refine vec_step (pc' := 0x10df7c#64)
    (fet (kl := 32) hI sl5 rl5 20 57208 0xce02752c#32
      (Arm64.Instr.cryptoSha3FourReg false 0x02#5 0x1d#5 0x09#5 0x0c#5)
      0x10df78#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10df80#64)
    (fet (kl := 32) hI sl5 rl5 21 57212 0x6e3a1e73#32
      (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5)
      0x10df7c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10df84#64)
    (fet (kl := 32) hI sl5 rl5 22 57216 0x2e281f7b#32
      (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5)
      0x10df80#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10df88#64)
    (fet (kl := 32) hI sl5 rl5 23 57220 0x0ef8e37b#32
      (Arm64.Instr.simdPmull false true 0x18#5 0x1b#5 0x1b#5)
      0x10df84#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10df8c#64)
    (fet (kl := 32) hI sl5 rl5 24 57224 0x6e3b1e52#32
      (Arm64.Instr.simdThreeSame true true 0x0#2 0x1b#5 0x03#5 0x12#5 0x12#5)
      0x10df88#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10df90#64)
    (fet (kl := 32) hI sl5 rl5 25 57228 0x6e3c1e31#32
      (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5)
      0x10df8c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10df94#64)
    (fet (kl := 32) hI sl5 rl5 26 57232 0x4e200928#32
      (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5)
      0x10df90#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10df98#64)
    (fet (kl := 32) hI sl5 rl5 27 57236 0x6e301d08#32
      (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5)
      0x10df94#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10df9c#64)
    (fet (kl := 32) hI sl5 rl5 28 57240 0x4ef6e11c#32
      (Arm64.Instr.simdPmull true true 0x16#5 0x08#5 0x1c#5)
      0x10df98#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10dfa0#64)
    (fet (kl := 32) hI sl5 rl5 29 57244 0x6e08451b#32
      (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5)
      0x10df9c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine ldr_post (pc' := 0x10dfa4#64) (r' := r18)
    (fet (kl := 32) hI sl5 rl5 30 57248 0x3cc10409#32
      (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64))
      0x10dfa0#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x7fffffffffffffb0#64 16).1 (by decide +kernel : (m0 32).canRead 0x7fffffffffffffb0#64 16 = true)) (by decide) (by decide +kernel) hI (fun v => ?_)
  refine vec_step (pc' := 0x10dfa8#64)
    (fet (kl := 32) hI sl5 rl5 31 57252 0x2e281f7b#32
      (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5)
      0x10dfa4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine st1_post (pc' := 0x10dfac#64) (r' := r19)
    (fet (kl := 32) hI sl5 rl5 32 57256 0x4c9f704c#32
      (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x0c#5)
      0x10dfa8#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x400020#64 16).2 (by decide +kernel : (m0 32).canWrite 0x400020#64 16 = true)) (by decide +kernel) (by decide) (by decide +kernel) hI (fun m v hI => ?_)
  refine vec_step (pc' := 0x10dfb0#64)
    (fet (kl := 32) hI sl5 rl5 33 57260 0x0ef6e11a#32
      (Arm64.Instr.simdPmull false true 0x16#5 0x08#5 0x1a#5)
      0x10dfac#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10dfb4#64)
    (fet (kl := 32) hI sl5 rl5 34 57264 0x6e18077b#32
      (Arm64.Instr.simdInsDup true true 0x18#5 0x0#4 0x1b#5 0x1b#5)
      0x10dfb0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10dfb8#64)
    (fet (kl := 32) hI sl5 rl5 35 57268 0x4ef5e37b#32
      (Arm64.Instr.simdPmull true true 0x15#5 0x1b#5 0x1b#5)
      0x10dfb4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10dfbc#64)
    (fet (kl := 32) hI sl5 rl5 36 57272 0x6e3c1e31#32
      (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5)
      0x10dfb8#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10dfc0#64)
    (fet (kl := 32) hI sl5 rl5 37 57276 0xce03752c#32
      (Arm64.Instr.cryptoSha3FourReg false 0x03#5 0x1d#5 0x09#5 0x0c#5)
      0x10dfbc#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10dfc4#64)
    (fet (kl := 32) hI sl5 rl5 38 57280 0x6e3a1e73#32
      (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5)
      0x10dfc0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10dfc8#64)
    (fet (kl := 32) hI sl5 rl5 39 57284 0x6e3b1e52#32
      (Arm64.Instr.simdThreeSame true true 0x0#2 0x1b#5 0x03#5 0x12#5 0x12#5)
      0x10dfc4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10dfcc#64)
    (fet (kl := 32) hI sl5 rl5 40 57288 0x0f00e410#32
      (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5)
      0x10dfc8#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10dfd0#64)
    (fet (kl := 32) hI sl5 rl5 41 57292 0x4e200928#32
      (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5)
      0x10dfcc#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10dfd4#64)
    (fet (kl := 32) hI sl5 rl5 42 57296 0x6e301d08#32
      (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5)
      0x10dfd0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10dfd8#64)
    (fet (kl := 32) hI sl5 rl5 43 57300 0x6e08451b#32
      (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5)
      0x10dfd4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine ldr_post (pc' := 0x10dfdc#64) (r' := r20)
    (fet (kl := 32) hI sl5 rl5 44 57304 0x3cc10409#32
      (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64))
      0x10dfd8#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x7fffffffffffffc0#64 16).1 (by decide +kernel : (m0 32).canRead 0x7fffffffffffffc0#64 16 = true)) (by decide) (by decide +kernel) hI (fun v => ?_)
  refine vec_step (pc' := 0x10dfe0#64)
    (fet (kl := 32) hI sl5 rl5 45 57308 0x0f00e410#32
      (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5)
      0x10dfdc#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10dfe4#64)
    (fet (kl := 32) hI sl5 rl5 46 57312 0x0ef4e11a#32
      (Arm64.Instr.simdPmull false true 0x14#5 0x08#5 0x1a#5)
      0x10dfe0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10dfe8#64)
    (fet (kl := 32) hI sl5 rl5 47 57316 0x4ef4e11c#32
      (Arm64.Instr.simdPmull true true 0x14#5 0x08#5 0x1c#5)
      0x10dfe4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10dfec#64)
    (fet (kl := 32) hI sl5 rl5 48 57320 0x2e281f7b#32
      (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5)
      0x10dfe8#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10dff0#64)
    (fet (kl := 32) hI sl5 rl5 49 57324 0x6e3c1e31#32
      (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5)
      0x10dfec#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  exact next _ _ hI

theorem seg11 (s : State) (hs : s.status = .Running)
    (next : ∀ m v, Inv Wset (m0 32) m → Safe Pg Wset (m0 32) lrA
      (mkS s 0x10e068#64 r24 0x7ffeffb0#64 ⟨false, false, true, false⟩ m v)) :
    ∀ m v, Inv Wset (m0 32) m → Safe Pg Wset (m0 32) lrA
      (mkS s 0x10dff0#64 r20 0x7ffeffb0#64 ⟨false, false, true, false⟩ m v) := by
  intro m v hI
  refine vec_step (pc' := 0x10dff4#64)
    (fet (kl := 32) hI sl5 rl5 50 57328 0x0ef5e37b#32
      (Arm64.Instr.simdPmull false true 0x15#5 0x1b#5 0x1b#5)
      0x10dff0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10dff8#64)
    (fet (kl := 32) hI sl5 rl5 51 57332 0x6e3a1e73#32
      (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5)
      0x10dff4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine st1_post (pc' := 0x10dffc#64) (r' := r21)
    (fet (kl := 32) hI sl5 rl5 52 57336 0x4c9f704c#32
      (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x0c#5)
      0x10dff8#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x400030#64 16).2 (by decide +kernel : (m0 32).canWrite 0x400030#64 16 = true)) (by decide +kernel) (by decide) (by decide +kernel) hI (fun m v hI => ?_)
  refine vec_step (pc' := 0x10e000#64)
    (fet (kl := 32) hI sl5 rl5 53 57340 0x6e3b1e52#32
      (Arm64.Instr.simdThreeSame true true 0x0#2 0x1b#5 0x03#5 0x12#5 0x12#5)
      0x10dffc#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10e004#64)
    (fet (kl := 32) hI sl5 rl5 54 57344 0xce04752c#32
      (Arm64.Instr.cryptoSha3FourReg false 0x04#5 0x1d#5 0x09#5 0x0c#5)
      0x10e000#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine ldr_off (pc' := 0x10e008#64)
    (fet (kl := 32) hI sl5 rl5 55 57348 0x3dc01c79#32
      (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x19#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000070#64))
      0x10e004#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x230070#64 16).1 (by decide +kernel : (m0 32).canRead 0x230070#64 16 = true)) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10e00c#64)
    (fet (kl := 32) hI sl5 rl5 56 57352 0x6e194339#32
      (Arm64.Instr.simdExt true 0x19#5 0x8#4 0x19#5 0x19#5)
      0x10e008#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10e010#64)
    (fet (kl := 32) hI sl5 rl5 57 57356 0x4e200928#32
      (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5)
      0x10e00c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10e014#64)
    (fet (kl := 32) hI sl5 rl5 58 57360 0x6e301d08#32
      (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5)
      0x10e010#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine ldr_post (pc' := 0x10e018#64) (r' := r22)
    (fet (kl := 32) hI sl5 rl5 59 57364 0x3cc10409#32
      (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64))
      0x10e014#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x7fffffffffffffd0#64 16).1 (by decide +kernel : (m0 32).canRead 0x7fffffffffffffd0#64 16 = true)) (by decide) (by decide +kernel) hI (fun v => ?_)
  refine ldr_off (pc' := 0x10e01c#64)
    (fet (kl := 32) hI sl5 rl5 60 57368 0x3dc01878#32
      (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x18#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000060#64))
      0x10e018#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x230060#64 16).1 (by decide +kernel : (m0 32).canRead 0x230060#64 16 = true)) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10e020#64)
    (fet (kl := 32) hI sl5 rl5 61 57372 0x6e08451b#32
      (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5)
      0x10e01c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine st1_post (pc' := 0x10e024#64) (r' := r23)
    (fet (kl := 32) hI sl5 rl5 62 57376 0x4c9f704c#32
      (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x0c#5)
      0x10e020#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x400040#64 16).2 (by decide +kernel : (m0 32).canWrite 0x400040#64 16 = true)) (by decide +kernel) (by decide) (by decide +kernel) hI (fun m v hI => ?_)
  refine vec_step (pc' := 0x10e028#64)
    (fet (kl := 32) hI sl5 rl5 63 57380 0xce05752c#32
      (Arm64.Instr.cryptoSha3FourReg false 0x05#5 0x1d#5 0x09#5 0x0c#5)
      0x10e024#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10e02c#64)
    (fet (kl := 32) hI sl5 rl5 64 57384 0x2e281f7b#32
      (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5)
      0x10e028#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10e030#64)
    (fet (kl := 32) hI sl5 rl5 65 57388 0x6e18077b#32
      (Arm64.Instr.simdInsDup true true 0x18#5 0x0#4 0x1b#5 0x1b#5)
      0x10e02c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10e034#64)
    (fet (kl := 32) hI sl5 rl5 66 57392 0x0ef9e11a#32
      (Arm64.Instr.simdPmull false true 0x19#5 0x08#5 0x1a#5)
      0x10e030#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10e038#64)
    (fet (kl := 32) hI sl5 rl5 67 57396 0x4ef9e11c#32
      (Arm64.Instr.simdPmull true true 0x19#5 0x08#5 0x1c#5)
      0x10e034#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10e03c#64)
    (fet (kl := 32) hI sl5 rl5 68 57400 0x0f00e410#32
      (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5)
      0x10e038#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10e040#64)
    (fet (kl := 32) hI sl5 rl5 69 57404 0x4ef8e37b#32
      (Arm64.Instr.simdPmull true true 0x18#5 0x1b#5 0x1b#5)
      0x10e03c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10e044#64)
    (fet (kl := 32) hI sl5 rl5 70 57408 0x6e3a1e73#32
      (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5)
      0x10e040#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10e048#64)
    (fet (kl := 32) hI sl5 rl5 71 57412 0x6e3c1e31#32
      (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5)
      0x10e044#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10e04c#64)
    (fet (kl := 32) hI sl5 rl5 72 57416 0x6e3b1e52#32
      (Arm64.Instr.simdThreeSame true true 0x0#2 0x1b#5 0x03#5 0x12#5 0x12#5)
      0x10e048#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10e050#64)
    (fet (kl := 32) hI sl5 rl5 73 57420 0x4e200928#32
      (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5)
      0x10e04c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine ldr_off (pc' := 0x10e054#64)
    (fet (kl := 32) hI sl5 rl5 74 57424 0x3dc01477#32
      (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x17#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000050#64))
      0x10e050#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x230050#64 16).1 (by decide +kernel : (m0 32).canRead 0x230050#64 16 = true)) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10e058#64)
    (fet (kl := 32) hI sl5 rl5 75 57428 0x6e1742f7#32
      (Arm64.Instr.simdExt true 0x17#5 0x8#4 0x17#5 0x17#5)
      0x10e054#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine ldr_post (pc' := 0x10e05c#64) (r' := r24)
    (fet (kl := 32) hI sl5 rl5 76 57432 0x3cc10409#32
      (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64))
      0x10e058#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x7fffffffffffffe0#64 16).1 (by decide +kernel : (m0 32).canRead 0x7fffffffffffffe0#64 16 = true)) (by decide) (by decide +kernel) hI (fun v => ?_)
  refine vec_step (pc' := 0x10e060#64)
    (fet (kl := 32) hI sl5 rl5 77 57436 0x6e301d08#32
      (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5)
      0x10e05c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10e064#64)
    (fet (kl := 32) hI sl5 rl5 78 57440 0x6e08451b#32
      (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5)
      0x10e060#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10e068#64)
    (fet (kl := 32) hI sl5 rl5 79 57444 0x0ef7e11a#32
      (Arm64.Instr.simdPmull false true 0x17#5 0x08#5 0x1a#5)
      0x10e064#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  exact next _ _ hI

theorem seg12 (s : State) (hs : s.status = .Running)
    (next : ∀ m v, Inv Wset (m0 32) m → Safe Pg Wset (m0 32) lrA
      (mkS s 0x10e0e0#64 r29 0x7ffeffb0#64 ⟨false, false, true, false⟩ m v)) :
    ∀ m v, Inv Wset (m0 32) m → Safe Pg Wset (m0 32) lrA
      (mkS s 0x10e068#64 r24 0x7ffeffb0#64 ⟨false, false, true, false⟩ m v) := by
  intro m v hI
  refine st1_post (pc' := 0x10e06c#64) (r' := r25)
    (fet (kl := 32) hI sl6 rl6 0 57448 0x4c9f704c#32
      (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x0c#5)
      0x10e068#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x400050#64 16).2 (by decide +kernel : (m0 32).canWrite 0x400050#64 16 = true)) (by decide +kernel) (by decide) (by decide +kernel) hI (fun m v hI => ?_)
  refine vec_step (pc' := 0x10e070#64)
    (fet (kl := 32) hI sl6 rl6 1 57452 0xce06752c#32
      (Arm64.Instr.cryptoSha3FourReg false 0x06#5 0x1d#5 0x09#5 0x0c#5)
      0x10e06c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10e074#64)
    (fet (kl := 32) hI sl6 rl6 2 57456 0x2e281f7b#32
      (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5)
      0x10e070#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10e078#64)
    (fet (kl := 32) hI sl6 rl6 3 57460 0x6e3a1e73#32
      (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5)
      0x10e074#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10e07c#64)
    (fet (kl := 32) hI sl6 rl6 4 57464 0x0f00e410#32
      (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5)
      0x10e078#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10e080#64)
    (fet (kl := 32) hI sl6 rl6 5 57468 0x0ef8e37b#32
      (Arm64.Instr.simdPmull false true 0x18#5 0x1b#5 0x1b#5)
      0x10e07c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10e084#64)
    (fet (kl := 32) hI sl6 rl6 6 57472 0x4ef7e11c#32
      (Arm64.Instr.simdPmull true true 0x17#5 0x08#5 0x1c#5)
      0x10e080#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10e088#64)
    (fet (kl := 32) hI sl6 rl6 7 57476 0x6e3b1e52#32
      (Arm64.Instr.simdThreeSame true true 0x0#2 0x1b#5 0x03#5 0x12#5 0x12#5)
      0x10e084#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10e08c#64)
    (fet (kl := 32) hI sl6 rl6 8 57480 0x6e3c1e31#32
      (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5)
      0x10e088#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10e090#64)
    (fet (kl := 32) hI sl6 rl6 9 57484 0x4e200928#32
      (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5)
      0x10e08c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10e094#64)
    (fet (kl := 32) hI sl6 rl6 10 57488 0x6e301d08#32
      (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5)
      0x10e090#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10e098#64)
    (fet (kl := 32) hI sl6 rl6 11 57492 0x6e08451b#32
      (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x1b#5)
      0x10e094#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine ldr_off (pc' := 0x10e09c#64)
    (fet (kl := 32) hI sl6 rl6 12 57496 0x3dc01076#32
      (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x16#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000040#64))
      0x10e098#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x230040#64 16).1 (by decide +kernel : (m0 32).canRead 0x230040#64 16 = true)) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10e0a0#64)
    (fet (kl := 32) hI sl6 rl6 13 57500 0x6e1642d6#32
      (Arm64.Instr.simdExt true 0x16#5 0x8#4 0x16#5 0x16#5)
      0x10e09c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10e0a4#64)
    (fet (kl := 32) hI sl6 rl6 14 57504 0x2e281f7b#32
      (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x1b#5 0x1b#5)
      0x10e0a0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine ldr_post (pc' := 0x10e0a8#64) (r' := r26)
    (fet (kl := 32) hI sl6 rl6 15 57508 0x3cc10409#32
      (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x00#5) 0x0000000000000010#64))
      0x10e0a4#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x7ffffffffffffff0#64 16).1 (by decide +kernel : (m0 32).canRead 0x7ffffffffffffff0#64 16 = true)) (by decide) (by decide +kernel) hI (fun v => ?_)
  refine st1_post (pc' := 0x10e0ac#64) (r' := r27)
    (fet (kl := 32) hI sl6 rl6 16 57512 0x4c9f704c#32
      (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) true 0x1f#5 0x0c#5)
      0x10e0a8#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x400060#64 16).2 (by decide +kernel : (m0 32).canWrite 0x400060#64 16 = true)) (by decide +kernel) (by decide) (by decide +kernel) hI (fun m v hI => ?_)
  refine ldr_off (pc' := 0x10e0b0#64)
    (fet (kl := 32) hI sl6 rl6 17 57516 0x3dc00c75#32
      (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x15#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000030#64))
      0x10e0ac#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x230030#64 16).1 (by decide +kernel : (m0 32).canRead 0x230030#64 16 = true)) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10e0b4#64)
    (fet (kl := 32) hI sl6 rl6 18 57520 0x0ef6e11a#32
      (Arm64.Instr.simdPmull false true 0x16#5 0x08#5 0x1a#5)
      0x10e0b0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10e0b8#64)
    (fet (kl := 32) hI sl6 rl6 19 57524 0x6e18077b#32
      (Arm64.Instr.simdInsDup true true 0x18#5 0x0#4 0x1b#5 0x1b#5)
      0x10e0b4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10e0bc#64)
    (fet (kl := 32) hI sl6 rl6 20 57528 0x6e3a1e73#32
      (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5)
      0x10e0b8#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10e0c0#64)
    (fet (kl := 32) hI sl6 rl6 21 57532 0xce07752c#32
      (Arm64.Instr.cryptoSha3FourReg false 0x07#5 0x1d#5 0x09#5 0x0c#5)
      0x10e0bc#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10e0c4#64)
    (fet (kl := 32) hI sl6 rl6 22 57536 0x4ef6e11c#32
      (Arm64.Instr.simdPmull true true 0x16#5 0x08#5 0x1c#5)
      0x10e0c0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10e0c8#64)
    (fet (kl := 32) hI sl6 rl6 23 57540 0x4ef5e37b#32
      (Arm64.Instr.simdPmull true true 0x15#5 0x1b#5 0x1b#5)
      0x10e0c4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10e0cc#64)
    (fet (kl := 32) hI sl6 rl6 24 57544 0x0f00e410#32
      (Arm64.Instr.simdImmShift false false 0x0#4 0x0#3 0x1c#5 0x00#5 0x10#5)
      0x10e0c8#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10e0d0#64)
    (fet (kl := 32) hI sl6 rl6 25 57548 0x6e3c1e31#32
      (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5)
      0x10e0cc#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10e0d4#64)
    (fet (kl := 32) hI sl6 rl6 26 57552 0x6e3b1e52#32
      (Arm64.Instr.simdThreeSame true true 0x0#2 0x1b#5 0x03#5 0x12#5 0x12#5)
      0x10e0d0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine ld1 (pc' := 0x10e0d8#64)
    (fet (kl := 32) hI sl6 rl6 27 57556 0x4c40705a#32
      (Arm64.Instr.simdLdSt1Multi true true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) false 0x00#5 0x1a#5)
      0x10e0d4#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x400070#64 16).1 (by decide +kernel : (m0 32).canRead 0x400070#64 16 = true)) (by decide) hI (fun v => ?_)
  refine pure_step (pc' := 0x10e0dc#64) (r' := r28) (sp' := 0x7ffeffb0#64) (ps' := ⟨false, false, true, false⟩)
    (fet (kl := 32) hI sl6 rl6 28 57560 0xaa3f03e6#32
      (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORN) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.ShiftType.LSL) 0)
      0x10e0d8#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine pure_step (pc' := 0x10e0e0#64) (r' := r29) (sp' := 0x7ffeffb0#64) (ps' := ⟨false, false, true, false⟩)
    (fet (kl := 32) hI sl6 rl6 29 57564 0x92401821#32
      (Arm64.Instr.logicalImm (Arm64.RegWidth.W64) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x01#5) 0x000000000000007f#64)
      0x10e0dc#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  exact next _ _ hI

theorem seg13 (s : State) (hs : s.status = .Running)
    (next : ∀ m v, Inv Wset (m0 32) m → Safe Pg Wset (m0 32) lrA
      (mkS s 0x10e158#64 r35 0x7ffeffb0#64 ⟨true, false, false, false⟩ m v)) :
    ∀ m v, Inv Wset (m0 32) m → Safe Pg Wset (m0 32) lrA
      (mkS s 0x10e0e0#64 r29 0x7ffeffb0#64 ⟨false, false, true, false⟩ m v) := by
  intro m v hI
  refine pure_step (pc' := 0x10e0e4#64) (r' := r30) (sp' := 0x7ffeffb0#64) (ps' := ⟨false, false, true, false⟩)
    (fet (kl := 32) hI sl6 rl6 30 57568 0xd1020021#32
      (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x01#5) 0x080#12 false)
      0x10e0e0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine vec_step (pc' := 0x10e0e8#64)
    (fet (kl := 32) hI sl6 rl6 31 57572 0x6e200bde#32
      (Arm64.Instr.simdTwoRegMisc true true 0x0#2 0x00#5 0x1e#5 0x1e#5)
      0x10e0e4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine str_off (pc' := 0x10e0ec#64)
    (fet (kl := 32) hI sl6 rl6 32 57576 0x3d80021e#32
      (Arm64.Instr.strSimd (Arm64.SimdMemSize.Q128) 0x1e#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x10#5) 0x0000000000000000#64))
      0x10e0e8#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x211000#64 16).2 (by decide +kernel : (m0 32).canWrite 0x211000#64 16 = true)) (by decide +kernel) (by decide) hI (fun m v hI => ?_)
  refine pure_step (pc' := 0x10e0f0#64) (r' := r31) (sp' := 0x7ffeffb0#64) (ps' := ⟨false, false, true, false⟩)
    (fet (kl := 32) hI sl6 rl6 33 57580 0xcb0103e1#32
      (Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x01#5) (Arm64.ShiftType.LSL) 0)
      0x10e0ec#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine pure_step (pc' := 0x10e0f4#64) (r' := r32) (sp' := 0x7ffeffb0#64) (ps' := ⟨false, false, true, false⟩)
    (fet (kl := 32) hI sl6 rl6 34 57584 0x92401821#32
      (Arm64.Instr.logicalImm (Arm64.RegWidth.W64) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x01#5) 0x000000000000007f#64)
      0x10e0f0#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine pure_step (pc' := 0x10e0f8#64) (r' := r32) (sp' := 0x7ffeffb0#64) (ps' := ⟨false, false, true, false⟩)
    (fet (kl := 32) hI sl6 rl6 35 57588 0x9ac124c6#32
      (Arm64.Instr.dataProc2 (Arm64.RegWidth.W64) (Arm64.DataProc2Op.LSRV) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.gpr 0x01#5))
      0x10e0f4#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine pure_step (pc' := 0x10e0fc#64) (r' := r32) (sp' := 0x7ffeffb0#64) (ps' := ⟨true, false, false, false⟩)
    (fet (kl := 32) hI sl6 rl6 36 57592 0xf101003f#32
      (Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x01#5) 0x040#12 false)
      0x10e0f8#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine pure_step (pc' := 0x10e100#64) (r' := r33) (sp' := 0x7ffeffb0#64) (ps' := ⟨true, false, false, false⟩)
    (fet (kl := 32) hI sl6 rl6 37 57596 0xaa3f03e7#32
      (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORN) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.ShiftType.LSL) 0)
      0x10e0fc#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine pure_step (pc' := 0x10e104#64) (r' := r34) (sp' := 0x7ffeffb0#64) (ps' := ⟨true, false, false, false⟩)
    (fet (kl := 32) hI sl6 rl6 38 57600 0x9a9fb0ce#32
      (Arm64.Instr.condSelect (Arm64.RegWidth.W64) (Arm64.CondSelectOp.CSEL) (Arm64.Reg.gpr 0x0e#5) (Arm64.Reg.gpr 0x06#5) (Arm64.Reg.xzr) (Arm64.CondCode.LT))
      0x10e100#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine pure_step (pc' := 0x10e108#64) (r' := r35) (sp' := 0x7ffeffb0#64) (ps' := ⟨true, false, false, false⟩)
    (fet (kl := 32) hI sl6 rl6 39 57604 0x9a86b0ed#32
      (Arm64.Instr.condSelect (Arm64.RegWidth.W64) (Arm64.CondSelectOp.CSEL) (Arm64.Reg.gpr 0x0d#5) (Arm64.Reg.gpr 0x07#5) (Arm64.Reg.gpr 0x06#5) (Arm64.CondCode.LT))
      0x10e104#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine vec_step (pc' := 0x10e10c#64)
    (fet (kl := 32) hI sl6 rl6 40 57608 0x4e081da0#32
      (Arm64.Instr.simdInsDup true false 0x08#5 0x3#4 0x0d#5 0x00#5)
      0x10e108#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10e110#64)
    (fet (kl := 32) hI sl6 rl6 41 57612 0x4e181dc0#32
      (Arm64.Instr.simdInsDup true false 0x18#5 0x3#4 0x0e#5 0x00#5)
      0x10e10c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10e114#64)
    (fet (kl := 32) hI sl6 rl6 42 57616 0x4e201d29#32
      (Arm64.Instr.simdThreeSame true false 0x0#2 0x00#5 0x03#5 0x09#5 0x09#5)
      0x10e110#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine ldr_off (pc' := 0x10e118#64)
    (fet (kl := 32) hI sl6 rl6 43 57620 0x3dc00874#32
      (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.Q128) 0x14#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000020#64))
      0x10e114#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x230020#64 16).1 (by decide +kernel : (m0 32).canRead 0x230020#64 16 = true)) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10e11c#64)
    (fet (kl := 32) hI sl6 rl6 44 57624 0x6e144294#32
      (Arm64.Instr.simdExt true 0x14#5 0x8#4 0x14#5 0x14#5)
      0x10e118#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10e120#64)
    (fet (kl := 32) hI sl6 rl6 45 57628 0x6ee01f4c#32
      (Arm64.Instr.simdThreeSame true true 0x3#2 0x00#5 0x03#5 0x1a#5 0x0c#5)
      0x10e11c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10e124#64)
    (fet (kl := 32) hI sl6 rl6 46 57632 0x4e200928#32
      (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x09#5 0x08#5)
      0x10e120#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10e128#64)
    (fet (kl := 32) hI sl6 rl6 47 57636 0x6e301d08#32
      (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x08#5 0x08#5)
      0x10e124#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10e12c#64)
    (fet (kl := 32) hI sl6 rl6 48 57640 0x6e084510#32
      (Arm64.Instr.simdInsDup true true 0x08#5 0x8#4 0x08#5 0x10#5)
      0x10e128#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10e130#64)
    (fet (kl := 32) hI sl6 rl6 49 57644 0x4ef4e11c#32
      (Arm64.Instr.simdPmull true true 0x14#5 0x08#5 0x1c#5)
      0x10e12c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10e134#64)
    (fet (kl := 32) hI sl6 rl6 50 57648 0x2e281e10#32
      (Arm64.Instr.simdThreeSame false true 0x0#2 0x08#5 0x03#5 0x10#5 0x10#5)
      0x10e130#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10e138#64)
    (fet (kl := 32) hI sl6 rl6 51 57652 0x0ef4e11a#32
      (Arm64.Instr.simdPmull false true 0x14#5 0x08#5 0x1a#5)
      0x10e134#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10e13c#64)
    (fet (kl := 32) hI sl6 rl6 52 57656 0x6e3c1e31#32
      (Arm64.Instr.simdThreeSame true true 0x0#2 0x1c#5 0x03#5 0x11#5 0x11#5)
      0x10e138#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10e140#64)
    (fet (kl := 32) hI sl6 rl6 53 57660 0x0ef5e210#32
      (Arm64.Instr.simdPmull false true 0x15#5 0x10#5 0x10#5)
      0x10e13c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10e144#64)
    (fet (kl := 32) hI sl6 rl6 54 57664 0x6e301e52#32
      (Arm64.Instr.simdThreeSame true true 0x0#2 0x10#5 0x03#5 0x12#5 0x12#5)
      0x10e140#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine ldr_off (pc' := 0x10e148#64)
    (fet (kl := 32) hI sl6 rl6 55 57668 0xfd400150#32
      (Arm64.Instr.ldrSimd (Arm64.SimdMemSize.D64) 0x10#5 (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x0a#5) 0x0000000000000000#64))
      0x10e144#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x7ffefff0#64 8).1 (by decide +kernel : (m0 32).canRead 0x7ffefff0#64 8 = true)) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10e14c#64)
    (fet (kl := 32) hI sl6 rl6 56 57672 0x6e3a1e73#32
      (Arm64.Instr.simdThreeSame true true 0x0#2 0x1a#5 0x03#5 0x13#5 0x13#5)
      0x10e148#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10e150#64)
    (fet (kl := 32) hI sl6 rl6 57 57676 0x0ef0e235#32
      (Arm64.Instr.simdPmull false true 0x10#5 0x11#5 0x15#5)
      0x10e14c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10e154#64)
    (fet (kl := 32) hI sl6 rl6 58 57680 0x6e331e2e#32
      (Arm64.Instr.simdThreeSame true true 0x0#2 0x13#5 0x03#5 0x11#5 0x0e#5)
      0x10e150#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10e158#64)
    (fet (kl := 32) hI sl6 rl6 59 57684 0x6e114231#32
      (Arm64.Instr.simdExt true 0x11#5 0x8#4 0x11#5 0x11#5)
      0x10e154#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  exact next _ _ hI

theorem seg14 (s : State) (hs : s.status = .Running)
    (next : ∀ m v, Inv Wset (m0 32) m → Safe Pg Wset (m0 32) lrA
      (mkS s 0x60000#64 r36 0x7fff0000#64 ⟨true, false, false, false⟩ m v)) :
    ∀ m v, Inv Wset (m0 32) m → Safe Pg Wset (m0 32) lrA
      (mkS s 0x10e158#64 r35 0x7ffeffb0#64 ⟨true, false, false, false⟩ m v) := by
  intro m v hI
  refine st1 (pc' := 0x10e15c#64)
    (fet (kl := 32) hI sl6 rl6 60 57688 0x4c00704c#32
      (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x02#5) false 0x00#5 0x0c#5)
      0x10e158#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x400070#64 16).2 (by decide +kernel : (m0 32).canWrite 0x400070#64 16 = true)) (by decide +kernel) (by decide) hI (fun m v hI => ?_)
  refine vec_step (pc' := 0x10e160#64)
    (fet (kl := 32) hI sl6 rl6 61 57692 0x6e2e1e52#32
      (Arm64.Instr.simdThreeSame true true 0x0#2 0x0e#5 0x03#5 0x12#5 0x12#5)
      0x10e15c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10e164#64)
    (fet (kl := 32) hI sl6 rl6 62 57696 0x6e351e35#32
      (Arm64.Instr.simdThreeSame true true 0x0#2 0x15#5 0x03#5 0x11#5 0x15#5)
      0x10e160#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10e168#64)
    (fet (kl := 32) hI sl6 rl6 63 57700 0x6e351e52#32
      (Arm64.Instr.simdThreeSame true true 0x0#2 0x15#5 0x03#5 0x12#5 0x12#5)
      0x10e164#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10e16c#64)
    (fet (kl := 32) hI sl6 rl6 64 57704 0x0ef0e251#32
      (Arm64.Instr.simdPmull false true 0x10#5 0x12#5 0x11#5)
      0x10e168#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10e170#64)
    (fet (kl := 32) hI sl6 rl6 65 57708 0x6e124252#32
      (Arm64.Instr.simdExt true 0x12#5 0x8#4 0x12#5 0x12#5)
      0x10e16c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10e174#64)
    (fet (kl := 32) hI sl6 rl6 66 57712 0x6e311e73#32
      (Arm64.Instr.simdThreeSame true true 0x0#2 0x11#5 0x03#5 0x13#5 0x13#5)
      0x10e170#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10e178#64)
    (fet (kl := 32) hI sl6 rl6 67 57716 0x6e321e73#32
      (Arm64.Instr.simdThreeSame true true 0x0#2 0x12#5 0x03#5 0x13#5 0x13#5)
      0x10e174#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10e17c#64)
    (fet (kl := 32) hI sl6 rl6 68 57720 0x6e134273#32
      (Arm64.Instr.simdExt true 0x13#5 0x8#4 0x13#5 0x13#5)
      0x10e178#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine vec_step (pc' := 0x10e180#64)
    (fet (kl := 32) hI sl6 rl6 69 57724 0x4e200a73#32
      (Arm64.Instr.simdTwoRegMisc true false 0x0#2 0x00#5 0x13#5 0x13#5)
      0x10e17c#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide) hI (fun v => ?_)
  refine st1 (pc' := 0x10e184#64)
    (fet (kl := 32) hI sl6 rl6 70 57728 0x4c007073#32
      (Arm64.Instr.simdLdSt1Multi false true 0x0#2 1 (Arm64.Reg.gpr 0x03#5) false 0x00#5 0x13#5)
      0x10e180#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x230000#64 16).2 (by decide +kernel : (m0 32).canWrite 0x230000#64 16 = true)) (by decide +kernel) (by decide) hI (fun m v hI => ?_)
  refine pure_step (pc' := 0x10e188#64) (r' := r36) (sp' := 0x7ffeffb0#64) (ps' := ⟨true, false, false, false⟩)
    (fet (kl := 32) hI sl6 rl6 71 57732 0xaa0903e0#32
      (Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x09#5) (Arm64.ShiftType.LSL) 0)
      0x10e184#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  refine ldp_sp (pc' := 0x10e18c#64)
    (fet (kl := 32) hI sl6 rl6 72 57736 0x6d412fea#32
      (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.D64) 0x0a#5 0x0b#5 (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000010#64))
      0x10e188#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x7ffeffc0#64 8).1 (by decide +kernel : (m0 32).canRead 0x7ffeffc0#64 8 = true)) ((hI.mono 0x7ffeffc8#64 8).1 (by decide +kernel : (m0 32).canRead 0x7ffeffc8#64 8 = true)) (by decide) hI (fun v => ?_)
  refine ldp_sp (pc' := 0x10e190#64)
    (fet (kl := 32) hI sl6 rl6 73 57740 0x6d4237ec#32
      (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.D64) 0x0c#5 0x0d#5 (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000020#64))
      0x10e18c#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x7ffeffd0#64 8).1 (by decide +kernel : (m0 32).canRead 0x7ffeffd0#64 8 = true)) ((hI.mono 0x7ffeffd8#64 8).1 (by decide +kernel : (m0 32).canRead 0x7ffeffd8#64 8 = true)) (by decide) hI (fun v => ?_)
  refine ldp_sp (pc' := 0x10e194#64)
    (fet (kl := 32) hI sl6 rl6 74 57744 0x6d433fee#32
      (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.D64) 0x0e#5 0x0f#5 (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000030#64))
      0x10e190#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x7ffeffe0#64 8).1 (by decide +kernel : (m0 32).canRead 0x7ffeffe0#64 8 = true)) ((hI.mono 0x7ffeffe8#64 8).1 (by decide +kernel : (m0 32).canRead 0x7ffeffe8#64 8 = true)) (by decide) hI (fun v => ?_)
  refine ldp_sp_post (pc' := 0x10e198#64) (sp' := 0x7fff0000#64)
    (fet (kl := 32) hI sl6 rl6 75 57748 0x6cc527e8#32
      (Arm64.Instr.ldpSimd (Arm64.SimdMemSize.D64) 0x08#5 0x09#5 (Arm64.AddrMode.PostIndex (Arm64.Reg.sp) 0x0000000000000050#64))
      0x10e194#64 (by rfl) (by decide) (by decide +kernel) (by decide)) (by decide)
    ((hI.mono 0x7ffeffb0#64 8).1 (by decide +kernel : (m0 32).canRead 0x7ffeffb0#64 8 = true)) ((hI.mono 0x7ffeffb8#64 8).1 (by decide +kernel : (m0 32).canRead 0x7ffeffb8#64 8 = true)) (by decide) (by decide) hI (fun v => ?_)
  refine pure_step (pc' := 0x60000#64) (r' := r36) (sp' := 0x7fff0000#64) (ps' := ⟨true, false, false, false⟩)
    (fet (kl := 32) hI sl6 rl6 76 57752 0xd65f03c0#32
      (Arm64.Instr.ret (Arm64.Reg.gpr 0x1e#5))
      0x10e198#64 (by rfl) (by decide) (by decide +kernel) (by decide))
    (fun _ => by rfl) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hI (fun v => ?_)
  exact next _ _ hI

theorem safe (s : State) (hs : s.status = .Running) :
    Safe Pg Wset (m0 32) lrA (mkS s (pl0.base + BitVec.ofNat 64 53056) r0 spA ps0 (m0 32)
      (fun _ => 0)) :=
  seg0 s hs (seg1 s hs (seg2 s hs (seg3 s hs (seg4 s hs (seg5 s hs (seg6 s hs (seg7 s hs (seg8 s hs (seg9 s hs (seg10 s hs (seg11 s hs (seg12 s hs (seg13 s hs (seg14 s hs (fun m v hI => finish hI))))))))))))))) (m0 32) (fun _ => 0) (Inv.refl _ _)

theorem disproof : ¬ publicOk "unroll8_eor3_aes_gcm_dec_256_kernel" (fun _ => kernelSpec 32 false) :=
  disproof_of 32 (by omega) _ 53056 (by unfold opensslDebianAesGcmText; decide +kernel) safe

end AesGcmKdecDis.K256
end

open AesGcmDebian in
theorem solution :
    ¬ (publicOk "unroll8_eor3_aes_gcm_dec_256_kernel" (fun _ => kernelSpec 32 false)) :=
  AesGcmKdecDis.K256.disproof
