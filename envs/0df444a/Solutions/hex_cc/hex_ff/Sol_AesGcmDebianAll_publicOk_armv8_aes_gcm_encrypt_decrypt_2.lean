-- Prove2me | solution 2 for AesGcmDebianAll.publicOk_armv8_aes_gcm_encrypt_decrypt
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:33:53.677047+00:00
-- url     : https://prove2.me/submissions/be33c797-2337-4257-92b9-a1e708b6306d

import Definitions.hex_43.hex_6e.Def_AesGcmDebianAll_Cpu
import Definitions.hex_6f.hex_9e.Def_AesGcmDebianAll_Math
import Definitions.hex_20.hex_68.Def_AesGcmDebianAll_PlacedObj
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Mathlib.Tactic.IntervalCases
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Mathlib.Data.List.Induction
import Definitions.hex_63.hex_11.Def_Arm64V2_Isa
import Definitions.hex_41.hex_0f.Def_UserSpace_Addr
import Theorems.hex_fe.hex_ed.Thm_AesGcmDebianAll_publicOk_unroll8_eor3_aes_gcm_enc_128_kernel
import Theorems.hex_ce.hex_b6.Thm_AesGcmDebianAll_publicOk_unroll8_eor3_aes_gcm_enc_192_kernel
import Theorems.hex_c7.hex_53.Thm_AesGcmDebianAll_publicOk_unroll8_eor3_aes_gcm_enc_256_kernel
import Theorems.hex_12.hex_a8.Thm_AesGcmDebianAll_publicOk_unroll8_eor3_aes_gcm_dec_128_kernel
import Theorems.hex_69.hex_2c.Thm_AesGcmDebianAll_publicOk_unroll8_eor3_aes_gcm_dec_192_kernel
import Theorems.hex_80.hex_86.Thm_AesGcmDebianAll_publicOk_unroll8_eor3_aes_gcm_dec_256_kernel
import Theorems.hex_3e.hex_f3.Thm_AesGcmDebianAll_publicOk_aes_gcm_enc_128_kernel
import Theorems.hex_3d.hex_03.Thm_AesGcmDebianAll_publicOk_aes_gcm_enc_192_kernel
import Theorems.hex_9d.hex_c8.Thm_AesGcmDebianAll_publicOk_aes_gcm_enc_256_kernel
import Theorems.hex_c3.hex_7c.Thm_AesGcmDebianAll_publicOk_aes_gcm_dec_128_kernel
import Theorems.hex_c3.hex_ff.Thm_AesGcmDebianAll_publicOk_aes_gcm_dec_192_kernel
import Theorems.hex_13.hex_e9.Thm_AesGcmDebianAll_publicOk_aes_gcm_dec_256_kernel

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
theorem gotRelaxed {pl : Placement} {ex : String → Option (State → State)} (h : EnvOk pl ex) :
    GotRelaxed pl := h.2.1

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

theorem ex_and_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (mask : BitVec 64) :
    execInstWithSvc svc (.logicalImm .W64 .AND (.gpr d) (.gpr n) mask) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n &&& mask)) sp ps m v := by
  simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, hd, hn]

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

theorem ex_hint (k : BitVec 7) :
    execInstWithSvc svc (.hint k) (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) r sp ps m v := by
  simp [execInstWithSvc]

theorem ex_nop :
    execInstWithSvc svc .nop (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) r sp ps m v := by
  simp [execInstWithSvc]

theorem ex_ret :
    execInstWithSvc svc (.ret (.gpr 30#5)) (mkS s0 pc r sp ps m v) =
      mkS s0 (r 30#5) r sp ps m v := by
  simp [execInstWithSvc]

theorem ex_movz64 (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 16) :
    execInstWithSvc svc (.moveWide .W64 .MOVZ (.gpr d) imm 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, execMoveWide, State.writeReg, hd]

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

theorem mkS_vregs' (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64) (sp : BitVec 64)
    (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128) :
    (mkS s0 pc r sp ps m v).vregs = ⟨v⟩ := rfl

theorem mkS_regs' (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64) (sp : BitVec 64)
    (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128) :
    (mkS s0 pc r sp ps m v).regs = ⟨r⟩ := rfl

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
namespace AesGcmAllArm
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

end AesGcmAllArm

end
end

section
section
/-! # Instruction fetch for the two dispatch functions of `cipher_aes_gcm_hw`

`armv8_aes_gcm_encrypt` (text offset 64292) and `armv8_aes_gcm_decrypt` (64812): the 130 words
of the function and the facts about its calls and its GOT loads of `OPENSSL_armcap_P`, decided from
the code. Ported from the accepted proof of mission B's M15 (the same words, the same offsets). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllArm

open Arm64 Arm64.Obj AesGcmDebianAll AesGcmAllFw

def W : List (BitVec 32) := [
  0xd503245f#32, 0xaa0303e6#32, 0xd503233f#32, 0xa9be7bfd#32, 0xaa0103e7#32, 0x910003fd#32,
  0xaa0503e3#32, 0xb940f0c1#32, 0xf9000bf3#32, 0x927cec53#32, 0x7100303f#32, 0x54000620#32,
  0x7100383f#32, 0x54000320#32, 0x7100283f#32, 0x54000121#32, 0x90000002#32, 0xf9400042#32,
  0xd37df261#32, 0xaa0603e5#32, 0xb9400042#32, 0x36600ba2#32, 0xaa0703e2#32, 0x94000000#32,
  0xaa1303e0#32, 0xf9400bf3#32, 0xa8c27bfd#32, 0xd50323bf#32, 0xd2800001#32, 0xd2800002#32,
  0xd2800003#32, 0xd2800004#32, 0xd2800005#32, 0xd2800006#32, 0xd2800007#32, 0xd2800010#32,
  0xd2800011#32, 0xd65f03c0#32, 0x90000002#32, 0xf9400042#32, 0xd37df261#32, 0xaa0603e5#32,
  0xb9400042#32, 0x366006e2#32, 0xaa0703e2#32, 0x94000000#32, 0xaa1303e0#32, 0xf9400bf3#32,
  0xa8c27bfd#32, 0xd50323bf#32, 0xd2800001#32, 0xd2800002#32, 0xd2800003#32, 0xd2800004#32,
  0xd2800005#32, 0xd2800006#32, 0xd2800007#32, 0xd2800010#32, 0xd2800011#32, 0xd65f03c0#32,
  0x90000002#32, 0xf9400042#32, 0xd37df261#32, 0xaa0603e5#32, 0xb9400042#32, 0x36600222#32,
  0xaa0703e2#32, 0x94000000#32, 0xaa1303e0#32, 0xf9400bf3#32, 0xa8c27bfd#32, 0xd50323bf#32,
  0xd2800001#32, 0xd2800002#32, 0xd2800003#32, 0xd2800004#32, 0xd2800005#32, 0xd2800006#32,
  0xd2800007#32, 0xd2800010#32, 0xd2800011#32, 0xd65f03c0#32, 0xaa0703e2#32, 0x94000000#32,
  0xaa1303e0#32, 0xf9400bf3#32, 0xa8c27bfd#32, 0xd50323bf#32, 0xd2800001#32, 0xd2800002#32,
  0xd2800003#32, 0xd2800004#32, 0xd2800005#32, 0xd2800006#32, 0xd2800007#32, 0xd2800010#32,
  0xd2800011#32, 0xd65f03c0#32, 0xaa0703e2#32, 0x94000000#32, 0xaa1303e0#32, 0xf9400bf3#32,
  0xa8c27bfd#32, 0xd50323bf#32, 0xd2800001#32, 0xd2800002#32, 0xd2800003#32, 0xd2800004#32,
  0xd2800005#32, 0xd2800006#32, 0xd2800007#32, 0xd2800010#32, 0xd2800011#32, 0xd65f03c0#32,
  0xaa0703e2#32, 0x94000000#32, 0xaa1303e0#32, 0xf9400bf3#32, 0xa8c27bfd#32, 0xd50323bf#32,
  0xd2800001#32, 0xd2800002#32, 0xd2800003#32, 0xd2800004#32, 0xd2800005#32, 0xd2800006#32,
  0xd2800007#32, 0xd2800010#32, 0xd2800011#32, 0xd65f03c0#32]


/-- The text offsets of `armv8_aes_gcm_encrypt` and `armv8_aes_gcm_decrypt`. -/
def IsF (F : Nat) : Prop := F = 64292 ∨ F = 64812

theorem slice_append {F : Nat} {A B : List (BitVec 32)} (h : Slice F (A ++ B)) :
    Slice F A ∧ Slice (F + 4 * A.length) B := by
  have hA : (A.flatMap bytesOfWordLE).length = 4 * A.length := by
    clear h
    induction A with
    | nil => rfl
    | cons a A ih =>
      rw [List.flatMap_cons, List.length_append, ih, length_bytesOfWordLE, List.length_cons]; omega
  unfold Slice at h ⊢
  rw [List.flatMap_append, List.length_append, Nat.mul_add] at h
  constructor
  · have := congrArg (List.take (4 * A.length)) h
    rwa [List.take_take, Nat.min_eq_left (by omega), List.take_left' hA] at this
  · have := congrArg (List.drop (4 * A.length)) h
    rwa [List.drop_take, List.drop_drop, List.drop_left' hA, Nat.add_sub_cancel_left] at this

theorem sl_both : Slice 64292 (W ++ W) := by unfold Slice; decide +kernel

theorem sl_enc : Slice 64292 W := (slice_append sl_both).1
theorem sl_dec : Slice 64812 W := (slice_append sl_both).2

theorem sl {F : Nat} (h : IsF F) : Slice F W := by
  rcases h with rfl | rfl
  exacts [sl_enc, sl_dec]

/-- Instruction indices that carry a relocation. -/
def relIdx : List Nat := [16, 17, 23, 38, 39, 45, 60, 61, 67, 83, 99, 115]

theorem reloc_free_enc : ∀ i < 130, i ∉ relIdx → T.relocAt? (64292 + 4 * i) = none := by decide +kernel
theorem reloc_free_dec : ∀ i < 130, i ∉ relIdx → T.relocAt? (64812 + 4 * i) = none := by decide +kernel

/-- Fetch of a plain instruction `i` of either function, at text offset `off`. -/
theorem fe {pl : Placement} {X : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) (hCL : (P pl X).CodeLoaded m) {F : Nat} (hF : IsF F)
    (i off : Nat) {w : BitVec 32} {ins : Instr} (hw : W[i]? = some w)
    (hoff : off = F + 4 * i) (hr : i ∉ relIdx) (hd : decode w = some ins) :
    (P pl X).fetchMem m (pl.base + BitVec.ofNat 64 off) = some ins := by
  have hi : i < 130 := (List.getElem?_eq_some_iff.mp hw).1
  refine fetch_slice hP hCL (sl hF) i off hw ⟨hoff, ?_, ?_⟩ ?_ hd
  · rcases hF with rfl | rfl <;> omega
  · rcases hF with rfl | rfl <;> omega
  · rw [hoff]
    rcases hF with rfl | rfl
    exacts [reloc_free_enc i hi hr, reloc_free_dec i hi hr]

theorem wordAt_W {F : Nat} (hF : IsF F) (i : Nat) {w : BitVec 32} (hw : W[i]? = some w)
    (off : Nat) (hoff : off = F + 4 * i) : T.wordAt off = w := by
  obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.mp hw
  rw [hoff, wordAt_of_slice (sl hF) i hi, e]

end AesGcmAllArm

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

theorem within_mono {P Q : SepProp} (h : P ⊢ Q) : UserSpace.within P ⊢ UserSpace.within Q :=
  fun x hx => ⟨h x hx.1, hx.2⟩

end AesGcmAllArm

end
end

section
section
/-! # Basics for the dispatch functions: instruction steps, the 32 bytes pushed, the stack region -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllArm

open Arm64 Arm64.Obj AesGcmDebian AesGcmDebianAll AesGcmAllFw Fips197 Sp80038D

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_ldr32_gpr (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hr : m.canRead (r n + off) 4 = true) :
    execInstWithSvc svc (.ldr .W32 .W32 false (.gpr t) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r t ((m.read32 (r n + off)).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ht, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

end exec

/-! ## Values -/

theorem ex_cmp32 {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
    {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    (n : BitVec 5) (hn : n ≠ 31#5) (imm : BitVec 12) (x : BitVec 64) (h : r n = x) :
    execInstWithSvc svc (.addSubImm .W32 .SUBS .xzr (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp
        (AddWithCarry32 (x.truncate 32) (~~~((imm.zeroExtend 64).truncate 32)) true).2 m v := by
  have e : (mkS s0 pc r sp ps m v).readReg32 (Reg.gpr n) = x.setWidth 32 := by
    simp [State.readReg32, hn, h]
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, hn, h]
  rw [e]

theorem ex_tbz_set {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
    {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    (t : BitVec 5) (ht : t ≠ 31#5) (off : BitVec 64) (h : (r t).getLsbD 12 = true) :
    execInstWithSvc svc (.tbz .W32 false (.gpr t) 12 off) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m v := by
  simp [execInstWithSvc, State.readReg, ht, h]

theorem lsl3 (d n : BitVec 64) : evalBitfield .W64 .UBFM d n 61 60 = n <<< 3 := by
  simp [evalBitfield, show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true by decide]

theorem and_mask_toNat (x : BitVec 64) :
    (x &&& 0xfffffffffffffff0#64).toNat = 16 * (x.toNat / 16) := by
  have e : x &&& 0xfffffffffffffff0#64 = (x >>> 4) <<< 4 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    interval_cases i <;> simp
  rw [e]
  simp [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  have := x.isLt; omega

theorem read32_rounds {m : Memory} {a : BitVec 64} {ks : List (BitVec 8)} {n : BitVec 32}
    (h : Readable m a ks) (hl : ks.length = 244) (hd : ks.drop 240 = leBytes 4 n) :
    m.canRead (a + 240#64) 4 = true ∧ m.read32 (a + 240#64) = n := by
  refine ⟨canRead_slice h 240 4 (by omega), ?_⟩
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hb := read32_of h 240 (by omega) (i / 8) (by omega)
  have e : ks[240 + i / 8]'(by omega) = n.extractLsb' (8 * (i / 8)) 8 := by
    have h1 : (ks.drop 240)[i / 8]? = (leBytes 4 n)[i / 8]? := by rw [hd]
    rw [List.getElem?_drop, List.getElem?_eq_getElem (by omega),
      List.getElem?_eq_getElem (by simp [leBytes]; omega)] at h1
    rw [Option.some.inj h1]
    simp [leBytes]
  rw [e] at hb
  have := congrArg (fun x : BitVec 8 => x.getLsbD (i % 8)) hb
  simp only [BitVec.getLsbD_extractLsb', show i % 8 < 8 by omega, decide_true, Bool.true_and,
    show 8 * (i / 8) + i % 8 = i by omega] at this
  exact this

/-! ## The 32 bytes the function pushes, as four words -/

theorem eq_unpack64 : ∀ (l : List (BitVec 8)), l.length = 8 → ∃ v : BitVec 64, l = unpack64 v := by
  intro l hl
  match l, hl with
  | [b0, b1, b2, b3, b4, b5, b6, b7], _ =>
    refine ⟨b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0, ?_⟩
    simp only [unpack64, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      interval_cases i <;> simp

def Cells (a w0 w1 w2 w3 : BitVec 64) : SepProp :=
  (a ↦₆₄ w0) ∗ ((a + 8#64) ↦₆₄ w1) ∗ ((a + 16#64) ↦₆₄ w2) ∗ ((a + 24#64) ↦₆₄ w3)

theorem cells_bytes (a w0 w1 w2 w3 : BitVec 64) :
    Cells a w0 w1 w2 w3 = (a ↦ₛ (unpack64 w0 ++ (unpack64 w1 ++ (unpack64 w2 ++ unpack64 w3)))) := by
  have e1 : a + BitVec.ofNat 64 8 = a + 8#64 := rfl
  have e2 : a + 8#64 + BitVec.ofNat 64 8 = a + 16#64 := by bv_omega
  have e3 : a + 16#64 + BitVec.ofNat 64 8 = a + 24#64 := by bv_omega
  simp only [Cells, pointsTo64_eq_bytes, pointsToBytes_append, unpack64_length, e1, e2, e3]

theorem region_cells (a : BitVec 64) :
    memRegion a 32 ⊢ ∃∗ w0, ∃∗ w1, ∃∗ w2, ∃∗ w3, Cells a w0 w1 w2 w3 := by
  intro h hh
  obtain ⟨bs, hb⟩ := SepProp.holds_sepExists_iff.mp (memRegion_entails_bytes a 32 (by norm_num) h hh)
  rw [pure_sepConj_holds] at hb
  obtain ⟨hl, hb⟩ := hb
  obtain ⟨w0, e0⟩ := eq_unpack64 (bs.take 8) (by simp [hl])
  obtain ⟨w1, e1⟩ := eq_unpack64 ((bs.drop 8).take 8) (by simp [hl])
  obtain ⟨w2, e2⟩ := eq_unpack64 ((bs.drop 16).take 8) (by simp [hl])
  obtain ⟨w3, e3⟩ := eq_unpack64 (bs.drop 24) (by simp [hl])
  refine SepProp.holds_sepExists_iff.mpr ⟨w0, SepProp.holds_sepExists_iff.mpr ⟨w1,
    SepProp.holds_sepExists_iff.mpr ⟨w2, SepProp.holds_sepExists_iff.mpr ⟨w3, ?_⟩⟩⟩⟩
  have e : bs = unpack64 w0 ++ (unpack64 w1 ++ (unpack64 w2 ++ unpack64 w3)) := by
    rw [← e0, ← e1, ← e2, ← e3]
    have s1 : (bs.drop 16).take 8 ++ bs.drop 24 = bs.drop 16 := by
      rw [show bs.drop 24 = (bs.drop 16).drop 8 by rw [List.drop_drop], List.take_append_drop]
    have s2 : (bs.drop 8).take 8 ++ bs.drop 16 = bs.drop 8 := by
      rw [show bs.drop 16 = (bs.drop 8).drop 8 by rw [List.drop_drop], List.take_append_drop]
    rw [s1, s2, List.take_append_drop]
  rw [cells_bytes, ← e]
  exact hb

theorem cells_region (a w0 w1 w2 w3 : BitVec 64) : Cells a w0 w1 w2 w3 ⊢ memRegion a 32 := by
  rw [cells_bytes]
  exact bytes_entails_memRegion a _


end AesGcmAllArm

end
end

section
section
/-! # The GOT loads of `OPENSSL_armcap_P` and the kernel calls of the two dispatch functions -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllArm

open Arm64 Arm64.Obj AesGcmDebian AesGcmDebianAll AesGcmAllFw

abbrev cSym : String := "OPENSSL_armcap_P"

theorem c_lookup : lookup cSym T.symbols = none := by decide +kernel

/-- The GOT load of `OPENSSL_armcap_P` into `x2` at text offset `o`: `adrp x2, :got:`, `ldr x2, [x2, :got_lo12:]`. -/
structure Site (o : Nat) : Prop where
  r1 : T.relocAt? o = some { off := o, kind := .adrGotPage, sym := cSym }
  r2 : T.relocAt? (o + 4) = some { off := o + 4, kind := .ld64GotLo12Nc, sym := cSym }
  g : T.gotPairAt o = true
  w1 : T.wordAt o = 0x90000002#32
  w2 : T.wordAt (o + 4) = 0xf9400042#32

/-- The `bl sym` at text offset `o`, `sym` at offset `tgt`. -/
structure Call (o tgt : Nat) (sym : String) : Prop where
  r : T.relocAt? o = some { off := o, kind := .call26, sym := sym }
  b : T.b2bNext? { off := o, kind := .call26, sym := sym } = none
  w : T.wordAt o = 0x94000000#32
  lk : lookup sym T.symbols = some tgt

/-- The words and the pairing of a GOT access, from the words and the two relocations. -/
theorem got_pair {o : Nat}
    (h1 : T.relocAt? o = some { off := o, kind := .adrGotPage, sym := cSym })
    (h2 : T.relocAt? (o + 4) = some { off := o + 4, kind := .ld64GotLo12Nc, sym := cSym })
    (hw1 : T.wordAt o = 0x90000002#32) (hw2 : T.wordAt (o + 4) = 0xf9400042#32) :
    T.gotPairAt o = true := by
  unfold CodeBlock.gotPairAt
  rw [h1, h2, hw1, hw2]
  show ((RelocKind.adrGotPage == RelocKind.adrGotPage && RelocKind.ld64GotLo12Nc == RelocKind.ld64GotLo12Nc &&
    cSym == cSym && (0 : Int) == 0 && (0 : Int) == 0 && isAdrpWord 0x90000002#32 &&
    isLdr64UnsignedWord 0xf9400042#32 && (0x90000002#32 &&& 0x1f#32) == (0xf9400042#32 &&& 0x1f#32) &&
    ((0xf9400042#32 >>> 5) &&& 0x1f#32) == (0x90000002#32 &&& 0x1f#32) &&
    (0x90000002#32 &&& 0x1f#32) != 0x1f#32)) = true
  decide

theorem got_relocs : ∀ F ∈ [64292, 64812], ∀ j ∈ [16, 38, 60],
    (T.relocAt? (F + 4 * j) = some { off := F + 4 * j, kind := .adrGotPage, sym := cSym } ∧
      T.relocAt? (F + 4 * j + 4) =
        some { off := F + 4 * j + 4, kind := .ld64GotLo12Nc, sym := cSym }) := by decide +kernel

theorem got_words : ∀ j ∈ [16, 38, 60], W[j]? = some 0x90000002#32 ∧ W[j + 1]? = some 0xf9400042#32 := by
  decide

theorem site_at {F j : Nat} (hF : IsF F) (hj : j ∈ [16, 38, 60]) : Site (F + 4 * j) := by
  have hr : F = 64292 ∨ F = 64812 := hF
  have e := got_relocs F (by rcases hr with rfl | rfl <;> simp) j hj
  obtain ⟨w1, w2⟩ := got_words j hj
  have hw1 : T.wordAt (F + 4 * j) = 0x90000002#32 := wordAt_W hF j w1 _ rfl
  have hw2 : T.wordAt (F + 4 * j + 4) = 0xf9400042#32 := wordAt_W hF (j + 1) w2 _ (by omega)
  exact ⟨e.1, e.2, got_pair e.1 e.2 hw1 hw2, hw1, hw2⟩

/-- The `bl`: its index in the code, the kernel and its offset. -/
theorem calls_tab : ∀ x ∈ [(64292, 23, 31904, "unroll8_eor3_aes_gcm_enc_128_kernel"),
    (64292, 67, 39728, "unroll8_eor3_aes_gcm_enc_192_kernel"),
    (64292, 45, 48352, "unroll8_eor3_aes_gcm_enc_256_kernel"),
    (64812, 23, 35808, "unroll8_eor3_aes_gcm_dec_128_kernel"),
    (64812, 67, 44032, "unroll8_eor3_aes_gcm_dec_192_kernel"),
    (64812, 45, 53056, "unroll8_eor3_aes_gcm_dec_256_kernel"),
    (64292, 115, 15584, "aes_gcm_enc_128_kernel"),
    (64292, 83, 20624, "aes_gcm_enc_192_kernel"),
    (64292, 99, 26064, "aes_gcm_enc_256_kernel"),
    (64812, 115, 18096, "aes_gcm_dec_128_kernel"),
    (64812, 83, 23344, "aes_gcm_dec_192_kernel"),
    (64812, 99, 28976, "aes_gcm_dec_256_kernel")],
    (T.relocAt? (x.1 + 4 * x.2.1) = some { off := x.1 + 4 * x.2.1, kind := .call26, sym := x.2.2.2 } ∧
      T.b2bNext? { off := x.1 + 4 * x.2.1, kind := .call26, sym := x.2.2.2 } = none ∧
      lookup x.2.2.2 T.symbols = some x.2.2.1) := by
  decide +kernel

theorem call_at {F i tgt : Nat} {sym : String} (hF : IsF F)
    (h : (F, i, tgt, sym) ∈ [(64292, 23, 31904, "unroll8_eor3_aes_gcm_enc_128_kernel"),
    (64292, 67, 39728, "unroll8_eor3_aes_gcm_enc_192_kernel"),
    (64292, 45, 48352, "unroll8_eor3_aes_gcm_enc_256_kernel"),
    (64812, 23, 35808, "unroll8_eor3_aes_gcm_dec_128_kernel"),
    (64812, 67, 44032, "unroll8_eor3_aes_gcm_dec_192_kernel"),
    (64812, 45, 53056, "unroll8_eor3_aes_gcm_dec_256_kernel"),
    (64292, 115, 15584, "aes_gcm_enc_128_kernel"),
    (64292, 83, 20624, "aes_gcm_enc_192_kernel"),
    (64292, 99, 26064, "aes_gcm_enc_256_kernel"),
    (64812, 115, 18096, "aes_gcm_dec_128_kernel"),
    (64812, 83, 23344, "aes_gcm_dec_192_kernel"),
    (64812, 99, 28976, "aes_gcm_dec_256_kernel")])
    (hi : i ∈ [23, 45, 67, 83, 99, 115]) : Call (F + 4 * i) tgt sym := by
  have e := calls_tab _ h
  have hw : W[i]? = some 0x94000000#32 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  exact ⟨e.1, e.2.1, wordAt_W hF i hw _ rfl, e.2.2⟩

end AesGcmAllArm

end
end

section
section
/-! # The call of a kernel and the epilogue of the dispatch functions

From `mov x2, x7` (index `q` of the dispatch code): the `bl` to the kernel `sym` through its
`internalOk` judgment, then `mov x0, x19`, the restore of `x19`, `x29`, `x30`, the zeroing of the
scratch registers and `ret`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllArm

open Arm64 Arm64.Obj AesGcmDebian AesGcmDebianAll AesGcmAllFw

variable {cpu : V2.Cpu}

/-! ## The code of the tail -/

theorem tail_words : ∀ q ∈ [22, 44, 66, 82, 98, 114], ∀ k < 16, k ≠ 1 → W[q + k]? = W[22 + k]? := by
  decide

theorem tail_free : ∀ q ∈ [22, 44, 66, 82, 98, 114], ∀ k < 16, k ≠ 1 → q + k ∉ relIdx := by decide

/-! ## `bl` -/

theorem bl_step {pl : Placement} {X : String → Option (State → State)}
    (hP : opensslDebianAesGcmAllLib.Placeable pl) {off tgt : Nat} {sym : String}
    (hC : Call off tgt sym) {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
    (hCL : (P pl X).CodeLoaded m)
    (h : Reach cpu (P pl X) (mkS s0 (pl.base + BitVec.ofNat 64 tgt)
      (upd r 30#5 (pl.base + BitVec.ofNat 64 (off + 4))) sp ps m v) Q) :
    Reach cpu (P pl X) (mkS s0 (pl.base + BitVec.ofNat 64 off) r sp ps m v) Q := by
  have f := fetch_bl hP hCL hC.r rfl hC.b hC.w
  refine Reach.mk hrun f ?_
  rw [ex_bl, target_symbol rfl rfl hC.lk, pc4,
    show pl.base + BitVec.ofNat 64 off + (pl.base + BitVec.ofNat 64 tgt -
      (pl.base + BitVec.ofNat 64 off)) = pl.base + BitVec.ofNat 64 tgt by
      rw [BitVec.add_comm, BitVec.sub_add_cancel]]
  exact h

/-! ## `within` for the kernel's precondition -/

theorem within_pure (p : Prop) (hp : p) (A : SepProp) :
    UserSpace.within A ⊢ UserSpace.within (⌜p⌝ ∗ A) := by
  intro h hh
  refine ⟨SepProp.holds_sepConj_iff.mpr ⟨Heap.empty, h, Heap.disjoint_empty_left h,
    (Heap.union_empty_left h).symm, ⟨rfl, hp⟩, hh.1⟩, hh.2⟩

/-! ## The call and the epilogue -/

set_option maxHeartbeats 4000000 in
theorem tail {pl : Placement} {X : String → Option (State → State)} (hE : AesGcmDebianAll.EnvOk pl X) {enc : Bool}
    {kl q F fr tgt : Nat} {sym : String} {req : V2.Cpu → Prop} (hF : IsF F)
    (hq : q ∈ [22, 44, 66, 82, 98, 114])
    (hC : Call (F + 4 * q + 4) tgt sym)
    (hK : internalOk sym (onCpu req (kernelSpecF fr kl enc))) (hreq : req cpu)
    {s0 : State} (hrun : s0.status = .Running) {r : BitVec 5 → BitVec 64} {T : BitVec 64}
    {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128} (hCL : (P pl X).CodeLoaded m)
    (hal : T &&& 0b1111#64 = 0#64)
    {g : BulkGhost} {cap : BitVec 32} (hg : BulkOk kl g)
    (hnw : NoSignedWrap (r 0#5) g.input.length)
    (hr1 : (r 1#5).toNat = 8 * g.input.length)
    (hlen : (r 19#5).toNat = g.input.length) {R : SepProp} {x29 lr x19 d : BitVec 64}
    (hm : m ⊨ Cells T x29 lr x19 d ∗ capRes pl cap ∗
      UserSpace.within (bulkMem (r 0#5) (r 7#5) (r 3#5) (r 4#5) (r 5#5) g ∗
        memRegion (T - BitVec.ofNat 64 fr) fr ∗ roData pl) ∗ R)
    {Q : State → Prop}
    (hQ : ∀ sf : State, sf.status = .Running → sf.pc = lr → sf.sp = T + 32#64 →
      sf.regs.regs 19#5 = x19 → sf.regs.regs 29#5 = x29 → sf.regs.regs 30#5 = lr →
      (∀ k : BitVec 5, 20 ≤ k.toNat → k.toNat < 29 → sf.regs.regs k = r k) →
      (∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
        (sf.vregs.regs k).truncate 64 = (v k).truncate 64) →
      (sf.regs.regs 0#5).toNat = g.input.length →
      (sf.mem ⊨ Cells T x29 lr x19 d ∗
        bulkMemPost enc (r 0#5) (r 7#5) (r 3#5) (r 4#5) (r 5#5) g ∗ capRes pl cap ∗
        memRegion (T - BitVec.ofNat 64 fr) fr ∗ roData pl ∗ R) → Q sf) :
    Reach cpu (P pl X) (mkS s0 (pl.base + BitVec.ofNat 64 (F + 4 * q)) r T ps m v) Q := by
  have hP := placeable hE
  have fk : ∀ (m' : Memory), (P pl X).CodeLoaded m' → ∀ (k off : Nat) {w : BitVec 32} {ins : Instr},
      k < 16 → k ≠ 1 → off = F + 4 * q + 4 * k → W[22 + k]? = some w →
      decode w = some ins → (P pl X).fetchMem m' (pl.base + BitVec.ofNat 64 off) = some ins := by
    intro m' hCL' k off w ins hk hk1 hoff hw hd
    exact fe hP hCL' hF (q + k) off (by rw [tail_words q hq k hk hk1]; exact hw) (by omega)
      (tail_free q hq k hk hk1) hd
  -- mov x2, x7
  refine Reach.mk hrun (fk m hCL 0 _ (by omega) (by omega) (by omega) (by rfl)
    (show decode _ = some (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 7#5) .LSL 0) by
      decide +kernel)) ?_
  rw [ex_mov 2#5 7#5 (by decide) (by decide), pc4]
  -- bl kernel
  refine bl_step hP hC hrun hCL ?_
  refine call_internal g hK hE hC.lk (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) rfl
    (Cells T x29 lr x19 d ∗ capRes pl cap ∗ R) hrun hal hCL (fun sf hs => steps_cl hs _ hCL) ?_ ?_
  · simp only [onCpu, withPure, kernelSpecF, Reg.x0, Reg.x1, Reg.x2, Reg.x3, Reg.x4, Reg.x5,
      mkS_readGpr, mkS_sp, upd_apply, BitVec.reduceEq, if_true, if_false, stackFrame]
    have h1 := sat_sep_mono (Satisfies.of_eq hm
      (Q := UserSpace.within (bulkMem (r 0#5) (r 7#5) (r 3#5) (r 4#5) (r 5#5) g ∗
        memRegion (T - BitVec.ofNat 64 fr) fr ∗ roData pl) ∗ (Cells T x29 lr x19 d ∗ capRes pl cap ∗ R)))
      (Entails.trans (within_pure (NoSignedWrap (r 0#5) g.input.length ∧ BulkOk kl g ∧
        (r 1#5).toNat = 8 * g.input.length) ⟨hnw, hg, hr1⟩ _) (within_pure (req cpu) hreq _))
    exact Satisfies.of_eq h1
  · intro sf hret hpost
    simp only [onCpu, withPure, kernelSpecF, Reg.x0, Reg.x1, Reg.x2, Reg.x3, Reg.x4, Reg.x5,
      mkS_readGpr, mkS_sp, upd_apply, BitVec.reduceEq, if_true, if_false, stackFrame] at hpost
    obtain ⟨-, hm2⟩ := sat_pure_sep.mp (Satisfies.of_eq hpost
      (Q := ⌜(sf.readReg64 .x0).toNat = g.input.length⌝ ∗ (Cells T x29 lr x19 d ∗
        bulkMemPost enc (r 0#5) (r 7#5) (r 3#5) (r 4#5) (r 5#5) g ∗ capRes pl cap ∗
        memRegion (T - BitVec.ofNat 64 fr) fr ∗ roData pl ∗ R)))
    have hrunf : sf.status = .Running := hret.running
    have h19 : sf.regs.regs 19#5 = r 19#5 := by
      rw [hret.kept 19#5 (by decide) (by decide)]; simp [upd_apply]
    have hK20 : ∀ k : BitVec 5, 20 ≤ k.toNat → k.toNat < 29 → sf.regs.regs k = r k := by
      intro k hk1 hk2
      rw [hret.kept k (by omega) (by omega)]
      have h2 : k ≠ 2#5 := by intro e; subst e; simp at hk1
      have h30 : k ≠ 30#5 := by intro e; subst e; simp at hk2
      simp [upd_apply, h2, h30]
    have hCLf := hret.code
    have hvf := hret.vkept
    have hpcf := hret.pc
    have hspf := hret.sp
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false] at hpcf
    rw [show sf = mkS sf sf.pc sf.regs.regs sf.sp sf.pstate sf.mem sf.vregs.regs from rfl,
      hpcf, hspf]
    generalize hrf : sf.regs.regs = rf at h19 hK20 ⊢
    generalize hmf : sf.mem = mf at hm2 hCLf ⊢
    generalize hpsf : sf.pstate = psf
    generalize hvv : sf.vregs.regs = vf at hvf ⊢
    -- the saved registers
    have hc := hm2
    unfold Cells at hc
    rw [sepConj_assoc, sepConj_assoc, sepConj_assoc] at hc
    have r0 := sat64_read hc
    have c1 := hc; rw [sepConj_left_comm] at c1
    have r1 := sat64_read c1
    have c2' : mf ⊨ ((T + 16#64) ↦₆₄ x19) ∗ ((T ↦₆₄ x29) ∗ ((T + 8#64) ↦₆₄ lr) ∗
        ((T + 24#64) ↦₆₄ d) ∗ (bulkMemPost enc (r 0#5) (r 7#5) (r 3#5) (r 4#5) (r 5#5) g ∗
        capRes pl cap ∗ memRegion (T - BitVec.ofNat 64 fr) fr ∗ roData pl ∗ R)) := by
      unfold Cells at hm2
      exact Satisfies.of_eq hm2
    have r2 := sat64_read c2'
    -- mov x0, x19
    refine Reach.mk hrunf (fk mf hCLf 2 _ (by omega) (by omega) (by omega) (by rfl)
      (show decode _ = some (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 19#5) .LSL 0) by
        decide +kernel)) ?_
    rw [ex_mov 0#5 19#5 (by decide) (by decide), pc4]
    -- ldr x19, [sp, #16]
    refine Reach.mk hrunf (fk mf hCLf 3 _ (by omega) (by omega) (by omega) (by rfl)
      (show decode _ = some (.ldr .W64 .X64 false (.gpr 19#5) (.Offset .sp 16#64)) by
        decide +kernel)) ?_
    rw [ex_ldr64_sp 19#5 (by decide) 16#64 hal r2.2.1, r2.1, pc4]
    -- ldp x29, x30, [sp], #32
    refine Reach.mk hrunf (fk mf hCLf 4 _ (by omega) (by omega) (by omega) (by rfl)
      (show decode _ = some (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 32#64)) by
        decide +kernel)) ?_
    rw [ex_ldp64_post_sp 29#5 30#5 (by decide) (by decide) 32#64 hal r0.2.1 r1.2.1, r0.1, r1.1, pc4]
    -- autiasp
    refine Reach.mk hrunf (fk mf hCLf 5 _ (by omega) (by omega) (by omega) (by rfl)
      (show decode _ = some (.hint 0x1d#7) by decide +kernel)) ?_
    rw [ex_hint, pc4]
    refine Reach.mk hrunf (fk mf hCLf 6 _ (by omega) (by omega) (by omega) (by rfl)
      (show decode _ = some (.moveWide .W64 .MOVZ (.gpr 1#5) 0#16 0) by decide +kernel)) ?_
    rw [ex_movz64 1#5 (by decide), pc4]
    refine Reach.mk hrunf (fk mf hCLf 7 _ (by omega) (by omega) (by omega) (by rfl)
      (show decode _ = some (.moveWide .W64 .MOVZ (.gpr 2#5) 0#16 0) by decide +kernel)) ?_
    rw [ex_movz64 2#5 (by decide), pc4]
    refine Reach.mk hrunf (fk mf hCLf 8 _ (by omega) (by omega) (by omega) (by rfl)
      (show decode _ = some (.moveWide .W64 .MOVZ (.gpr 3#5) 0#16 0) by decide +kernel)) ?_
    rw [ex_movz64 3#5 (by decide), pc4]
    refine Reach.mk hrunf (fk mf hCLf 9 _ (by omega) (by omega) (by omega) (by rfl)
      (show decode _ = some (.moveWide .W64 .MOVZ (.gpr 4#5) 0#16 0) by decide +kernel)) ?_
    rw [ex_movz64 4#5 (by decide), pc4]
    refine Reach.mk hrunf (fk mf hCLf 10 _ (by omega) (by omega) (by omega) (by rfl)
      (show decode _ = some (.moveWide .W64 .MOVZ (.gpr 5#5) 0#16 0) by decide +kernel)) ?_
    rw [ex_movz64 5#5 (by decide), pc4]
    refine Reach.mk hrunf (fk mf hCLf 11 _ (by omega) (by omega) (by omega) (by rfl)
      (show decode _ = some (.moveWide .W64 .MOVZ (.gpr 6#5) 0#16 0) by decide +kernel)) ?_
    rw [ex_movz64 6#5 (by decide), pc4]
    refine Reach.mk hrunf (fk mf hCLf 12 _ (by omega) (by omega) (by omega) (by rfl)
      (show decode _ = some (.moveWide .W64 .MOVZ (.gpr 7#5) 0#16 0) by decide +kernel)) ?_
    rw [ex_movz64 7#5 (by decide), pc4]
    refine Reach.mk hrunf (fk mf hCLf 13 _ (by omega) (by omega) (by omega) (by rfl)
      (show decode _ = some (.moveWide .W64 .MOVZ (.gpr 16#5) 0#16 0) by decide +kernel)) ?_
    rw [ex_movz64 16#5 (by decide), pc4]
    refine Reach.mk hrunf (fk mf hCLf 14 _ (by omega) (by omega) (by omega) (by rfl)
      (show decode _ = some (.moveWide .W64 .MOVZ (.gpr 17#5) 0#16 0) by decide +kernel)) ?_
    rw [ex_movz64 17#5 (by decide), pc4]
    refine Reach.mk hrunf (fk mf hCLf 15 _ (by omega) (by omega) (by omega) (by rfl)
      (show decode _ = some (.ret (.gpr 30#5)) by decide +kernel)) ?_
    rw [ex_ret]
    refine Reach.done (hQ _ hrunf rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ hm2)
    · simp only [mkS_regs', upd_apply, BitVec.reduceEq, if_true, if_false]
    · simp only [mkS_regs', upd_apply, BitVec.reduceEq, if_true, if_false]
    · simp only [mkS_regs', upd_apply, BitVec.reduceEq, if_true, if_false]
    · intro k hk1 hk2
      have ne : ∀ i : BitVec 5, (i.toNat < 20 ∨ 29 ≤ i.toNat) → k ≠ i := by
        intro i hi e; subst e; omega
      simp only [mkS_regs', upd_apply, ne 0#5 (by decide), ne 1#5 (by decide), ne 2#5 (by decide),
        ne 3#5 (by decide), ne 4#5 (by decide), ne 5#5 (by decide), ne 6#5 (by decide),
        ne 7#5 (by decide), ne 16#5 (by decide), ne 17#5 (by decide), ne 19#5 (by decide),
        ne 29#5 (by decide), ne 30#5 (by decide), if_false]
      exact hK20 k hk1 hk2
    · intro k hk1 hk2
      simpa only [mkS_vregs'] using hvf k hk1 hk2
    · simp only [mkS_regs', upd_apply, BitVec.reduceEq, if_true, if_false]
      first
        | exact hlen
        | (rw [h19]; exact hlen)

end AesGcmAllArm

end
end

section
section
/-! # One case of the switch: the load of `OPENSSL_armcap_P`, the test of its bit 12, and the call

For the key length of the case: the GOT load of the capability word (relaxed by the linker, so a
direct address), `lsl x1, x19, #3`, `mov x5, x6`, `ldr w2, [x2]`, `tbz w2, #12`. With bit 12 set the
code falls through to the call of the `unroll8_eor3` kernel (80 bytes of stack); otherwise it
branches to the call of the plain kernel (112 bytes). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllArm

open Arm64 Arm64.Obj AesGcmDebian AesGcmDebianAll AesGcmAllFw

variable {cpu : V2.Cpu}

theorem ex_tbz_clr {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
    {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    (t : BitVec 5) (ht : t ≠ 31#5) (off : BitVec 64) (h : (r t).getLsbD 12 = false) :
    execInstWithSvc svc (.tbz .W32 false (.gpr t) 12 off) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + off) r sp ps m v := by
  have h' : (r t)[12] = false := by simpa [BitVec.getLsbD_eq_getElem] using h
  simp [execInstWithSvc, State.readReg, ht, h']

theorem read32_cap {m : Memory} {a : BitVec 64} {n : BitVec 32} (h : Readable m a (leBytes 4 n)) :
    m.canRead a 4 = true ∧ m.read32 a = n := by
  have hc := canRead_slice h 0 4 (by simp [leBytes])
  refine ⟨by simpa using hc, ?_⟩
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hb := read32_of h 0 (by simp [leBytes]) (i / 8) (by omega)
  have e : (leBytes 4 n)[0 + i / 8]'(by simp [leBytes]; omega) = n.extractLsb' (8 * (i / 8)) 8 := by
    simp [leBytes]
  rw [e] at hb
  have := congrArg (fun x : BitVec 8 => x.getLsbD (i % 8)) hb
  simp only [BitVec.getLsbD_extractLsb', show i % 8 < 8 by omega, decide_true, Bool.true_and,
    show 8 * (i / 8) + i % 8 = i by omega] at this
  simpa using this

theorem seg_words : ∀ j ∈ [16, 38, 60], ∀ k < 22, k ≠ 5 → W[j + k]? = W[16 + k]? := by decide

/-- The branch to the plain kernel differs from case to case. -/
theorem seg_tbz : ∀ j p, (j, p) ∈ [(16, 114), (38, 98), (60, 82)] → ∃ w, W[j + 5]? = some w ∧
    decode w = some (.tbz .W32 false (.gpr 2#5) 12 (BitVec.ofNat 64 (4 * (p - j - 5)))) := by
  intro j p hj
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hj
  rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨_, rfl, by decide +kernel⟩

theorem seg_free : ∀ j ∈ [16, 38, 60], ∀ k < 22, k ∉ [0, 1, 7] → j + k ∉ relIdx := by decide

/-- The stack region of the plain kernel is the region of the other kernel and 32 bytes below. -/
theorem within_unsplit (a b : BitVec 64) (hb : b = a + BitVec.ofNat 64 32) (A D : SepProp) :
    UserSpace.within (A ∗ memRegion a 112 ∗ D) ⊢
      memRegion a 32 ∗ UserSpace.within (A ∗ memRegion b 80 ∗ D) := by
  have h1 : (A ∗ memRegion a 112 ∗ D) ⊢ memRegion a 32 ∗ (A ∗ memRegion b 80 ∗ D) := by
    have := memRegion_split a 32 80 (by norm_num)
    rw [← hb] at this
    exact Entails.trans (sepConj_mono (Entails.refl A) (sepConj_mono this (Entails.refl D)))
      (Entails.of_eq (by ac_rfl))
  refine Entails.trans (within_mono h1) (Entails.trans (within_split _ _) ?_)
  exact sepConj_mono (within_elim _) (Entails.refl _)

theorem region_merge32 (a b : BitVec 64) (hb : b = a + BitVec.ofNat 64 32) :
    memRegion a 32 ∗ memRegion b 80 ⊢ memRegion a 112 :=
  memRegion_merge a b 32 80 hb (by norm_num) (by norm_num)


/-! ## The case -/

set_option maxHeartbeats 4000000 in
theorem seg {pl : Placement} {X : String → Option (State → State)}
    (hE : AesGcmDebianAll.EnvOk pl X) {enc : Bool}
    {kl F j p tgtU tgtP : Nat} {symU symP : String} (hF : IsF F)
    (hjp : (j, p) ∈ [(16, 114), (38, 98), (60, 82)])
    (hS : Site (F + 4 * j)) (hCu : Call (F + 4 * (j + 6) + 4) tgtU symU)
    (hCp : Call (F + 4 * p + 4) tgtP symP)
    (hKu : internalOk symU (onCpu ReqAesPmullSha3 (kernelSpecF 80 kl enc)))
    (hKp : internalOk symP (onCpu ReqAesPmull (kernelSpecF 112 kl enc)))
    (hreq : ReqAesPmull cpu) {cap : BitVec 32} (hcap : CapSound cpu cap)
    {s0 : State} (hrun : s0.status = .Running) {r : BitVec 5 → BitVec 64} {T : BitVec 64}
    {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128} (hCL : (P pl X).CodeLoaded m)
    (hal : T &&& 0b1111#64 = 0#64)
    {g : BulkGhost} (hg : BulkOk kl g) (hnw : NoSignedWrap (r 0#5) g.input.length)
    (hlen : (r 19#5).toNat = g.input.length) {R : SepProp} {x29 lr x19 d : BitVec 64}
    (hm : m ⊨ Cells T x29 lr x19 d ∗ capRes pl cap ∗
      UserSpace.within (bulkMem (r 0#5) (r 7#5) (r 3#5) (r 4#5) (r 6#5) g ∗
        memRegion (T - BitVec.ofNat 64 112) 112 ∗ roData pl) ∗ R)
    {Q : State → Prop}
    (hQ : ∀ sf : State, sf.status = .Running → sf.pc = lr → sf.sp = T + 32#64 →
      sf.regs.regs 19#5 = x19 → sf.regs.regs 29#5 = x29 → sf.regs.regs 30#5 = lr →
      (∀ k : BitVec 5, 20 ≤ k.toNat → k.toNat < 29 → sf.regs.regs k = r k) →
      (∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
        (sf.vregs.regs k).truncate 64 = (v k).truncate 64) →
      (sf.regs.regs 0#5).toNat = g.input.length →
      (sf.mem ⊨ Cells T x29 lr x19 d ∗
        bulkMemPost enc (r 0#5) (r 7#5) (r 3#5) (r 4#5) (r 6#5) g ∗ capRes pl cap ∗
        memRegion (T - BitVec.ofNat 64 112) 112 ∗ roData pl ∗ R) → Q sf) :
    Reach cpu (P pl X) (mkS s0 (pl.base + BitVec.ofNat 64 (F + 4 * j)) r T ps m v) Q := by
  have hP := placeable hE
  have hj : j ∈ [16, 38, 60] := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hjp ⊢
    rcases hjp with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  have fk : ∀ (m' : Memory), (P pl X).CodeLoaded m' → ∀ (k off : Nat) {w : BitVec 32} {ins : Instr},
      k < 22 → k ∉ [0, 1, 5, 7] → off = F + 4 * j + 4 * k → W[16 + k]? = some w →
      decode w = some ins → (P pl X).fetchMem m' (pl.base + BitVec.ofNat 64 off) = some ins := by
    intro m' hCL' k off w ins hk hk' hoff hw hd
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk'
    exact fe hP hCL' hF (j + k) off (by rw [seg_words j hj k hk hk'.2.2.1]; exact hw) (by omega)
      (seg_free j hj k hk (by simp [hk'])) hd
  -- the capability word is readable
  have hmA : m ⊨ capRes pl cap ∗ (Cells T x29 lr x19 d ∗
      UserSpace.within (bulkMem (r 0#5) (r 7#5) (r 3#5) (r 4#5) (r 6#5) g ∗
        memRegion (T - BitVec.ofNat 64 112) 112 ∗ roData pl) ∗ R) := Satisfies.of_eq hm
  have hcr := read32_cap (readable_of_ro (by unfold capRes at hmA; exact hmA))
  -- the GOT load
  have hd : AesGcmDebianAll.gotDirect pl (F + 4 * j) = true := by
    have := gotRelaxed hE _ (reloc_mem hS.r1) rfl
    rwa [reloc_off hS.r1] at this
  refine got_direct (n := 2#5) hP hS.r1 hS.r2 hS.g hd hS.w1 hS.w2 (by decide) hrun hCL ?_
  rw [target_extern rfl rfl c_lookup]
  -- lsl x1, x19, #3
  refine Reach.mk hrun (fk m hCL 2 _ (by omega) (by decide) (by omega) (by rfl)
    (show decode _ = some (.bitfield .W64 .UBFM (.gpr 1#5) (.gpr 19#5) 61 60) by decide +kernel)) ?_
  rw [ex_bitfield .UBFM 1#5 19#5 (by decide) (by decide), lsl3, pc4]
  -- mov x5, x6
  refine Reach.mk hrun (fk m hCL 3 _ (by omega) (by decide) (by omega) (by rfl)
    (show decode _ = some (.logicalShift .W64 .ORR (.gpr 5#5) .xzr (.gpr 6#5) .LSL 0) by
      decide +kernel)) ?_
  rw [ex_mov 5#5 6#5 (by decide) (by decide), pc4]
  -- ldr w2, [x2]
  refine Reach.mk hrun (fk m hCL 4 _ (by omega) (by decide) (by omega) (by rfl)
    (show decode _ = some (.ldr .W32 .W32 false (.gpr 2#5) (.Offset (.gpr 2#5) 0#64)) by
      decide +kernel)) ?_
  rw [ex_ldr32_gpr 2#5 2#5 (by decide) (by decide) 0#64
    (by simpa [upd_apply] using hcr.1), pc4]
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false, BitVec.add_zero]
  rw [hcr.2]
  -- tbz w2, #12
  have hshl : (r 19#5 <<< 3).toNat = 8 * g.input.length := by
    have hL : g.input.length ≤ 2 ^ 36 := by
      obtain ⟨io, roK, roH, key, ks, x, o, xi, H, ivb⟩ := g
      exact hg.2.2.2.1
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  obtain ⟨r', hr'⟩ : ∃ r', r' = upd (upd (upd (upd r (2#5) (pl.ρ cSym)) (1#5) (r 19#5 <<< 3))
      (5#5) (r 6#5)) (2#5) (BitVec.zeroExtend 64 cap) := ⟨_, rfl⟩
  rw [← hr']
  have e : ∀ k : BitVec 5, k ≠ 1#5 → k ≠ 2#5 → k ≠ 5#5 → r' k = r k := by
    intro k h1 h2 h5; rw [hr']; simp [upd_apply, h1, h2, h5]
  have e1 : r' 1#5 = r 19#5 <<< 3 := by rw [hr']; simp [upd_apply]
  have e2 : r' 2#5 = BitVec.zeroExtend 64 cap := by rw [hr']; simp [upd_apply]
  have e5 : r' 5#5 = r 6#5 := by rw [hr']; simp [upd_apply]
  have e0 := e 0#5 (by decide) (by decide) (by decide)
  have e3 := e 3#5 (by decide) (by decide) (by decide)
  have e4 := e 4#5 (by decide) (by decide) (by decide)
  have e7 := e 7#5 (by decide) (by decide) (by decide)
  have e19 := e 19#5 (by decide) (by decide) (by decide)
  have hmr : m ⊨ Cells T x29 lr x19 d ∗ capRes pl cap ∗
      UserSpace.within (bulkMem (r' 0#5) (r' 7#5) (r' 3#5) (r' 4#5) (r' 5#5) g ∗
        memRegion (T - BitVec.ofNat 64 112) 112 ∗ roData pl) ∗ R := by
    rw [e0, e7, e3, e4, e5]; exact hm
  have hnw' : NoSignedWrap (r' 0#5) g.input.length := by rw [e0]; exact hnw
  have hr1 : (r' 1#5).toNat = 8 * g.input.length := by rw [e1]; exact hshl
  have hlen' : (r' 19#5).toNat = g.input.length := by rw [e19]; exact hlen
  have hrk : ∀ k : BitVec 5, 20 ≤ k.toNat → k.toNat < 29 → r' k = r k := fun k h1 h2 =>
    e k (by intro h; subst h; simp at h1) (by intro h; subst h; simp at h1)
      (by intro h; subst h; simp at h1)
  obtain ⟨wt, hwt, hdt⟩ := seg_tbz j p hjp
  refine Reach.mk hrun (fe hP hCL hF (j + 5) _ hwt (by omega) (seg_free j hj 5 (by omega) (by decide))
    hdt) ?_
  cases hb : cap.getLsbD 12
  · -- bit 12 clear: the plain kernel
    rw [ex_tbz_clr 2#5 (by decide) _ (by rw [e2]; simpa [BitVec.getLsbD_eq_getElem] using hb),
      pc_add, show F + 4 * j + 8 + 4 + 4 + 4 + 4 * (p - j - 5) = F + 4 * p by
        simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hjp
        rcases hjp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega]
    refine tail hE hF (by simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hjp ⊢
                          rcases hjp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp) hCp hKp hreq
      hrun hCL hal hg hnw' hr1 hlen' hmr ?_
    intro sf h1 h2 h3 h4 h5 h6 h7 h8 h9 hmf
    refine hQ sf h1 h2 h3 h4 h5 h6 (fun k hk1 hk2 => by rw [h7 k hk1 hk2, hrk k hk1 hk2]) h8 h9 ?_
    rw [e0, e7, e3, e4, e5] at hmf
    exact hmf
  · -- bit 12 set: the `unroll8_eor3` kernel
    rw [ex_tbz_set 2#5 (by decide) _ (by rw [e2]; simpa [BitVec.getLsbD_eq_getElem] using hb), pc4,
      show F + 4 * j + 8 + 4 + 4 + 4 + 4 = F + 4 * (j + 6) by omega]
    have hjq : (j + 6) ∈ [22, 44, 66, 82, 98, 114] := by
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hjp ⊢
      rcases hjp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    have e80 : T - BitVec.ofNat 64 80 = (T - BitVec.ofNat 64 112) + BitVec.ofNat 64 32 := by
      bv_omega
    have hmu : m ⊨ Cells T x29 lr x19 d ∗ capRes pl cap ∗
        UserSpace.within (bulkMem (r' 0#5) (r' 7#5) (r' 3#5) (r' 4#5) (r' 5#5) g ∗
          memRegion (T - BitVec.ofNat 64 80) 80 ∗ roData pl) ∗
          (memRegion (T - BitVec.ofNat 64 112) 32 ∗ R) := by
      have h1 := sat_sep_mono (Satisfies.of_eq hmr
        (Q := UserSpace.within (bulkMem (r' 0#5) (r' 7#5) (r' 3#5) (r' 4#5) (r' 5#5) g ∗
          memRegion (T - BitVec.ofNat 64 112) 112 ∗ roData pl) ∗
          (Cells T x29 lr x19 d ∗ capRes pl cap ∗ R)))
        (within_unsplit _ _ e80 _ _)
      exact Satisfies.of_eq h1
    refine tail hE hF hjq hCu hKu ⟨hreq, hcap.2.2.2.1 hb⟩
      hrun hCL hal hg hnw' hr1 hlen' hmu ?_
    intro sf h1 h2 h3 h4 h5 h6 h7 h8 h9 hmf
    refine hQ sf h1 h2 h3 h4 h5 h6 (fun k hk1 hk2 => by rw [h7 k hk1 hk2, hrk k hk1 hk2]) h8 h9 ?_
    rw [e0, e7, e3, e4, e5] at hmf
    have h10 := sat_sep_mono (Satisfies.of_eq hmf
      (Q := (memRegion (T - BitVec.ofNat 64 112) 32 ∗ memRegion (T - BitVec.ofNat 64 80) 80) ∗
        (Cells T x29 lr x19 d ∗ bulkMemPost enc (r 0#5) (r 7#5) (r 3#5) (r 4#5) (r 6#5) g ∗
          capRes pl cap ∗ roData pl ∗ R))) (region_merge32 _ _ e80)
    exact Satisfies.of_eq h10

end AesGcmAllArm

end
end

section
section
/-! # The prologue and the switch, and the two functions -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllArm

open Arm64 Arm64.Obj AesGcmDebian AesGcmDebianAll AesGcmAllFw Fips197 Sp80038D

variable {cpu : V2.Cpu}

/-! ## Entering a judgment with the bound `within` kept -/

theorem done_of_state {α : Type} {pl : Placement} {spec : Spec α} {x : α} {R : SepProp}
    {s0 sf : State} (hrun : sf.status = .Running) (hpc : sf.pc = s0.regs.regs 30#5)
    (hsp : sf.sp = s0.sp)
    (hr : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → sf.regs.regs k = s0.regs.regs k)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (sf.vregs.regs k).truncate 64 = (s0.vregs.regs k).truncate 64)
    (hpost : sf.mem ⊨ spec.post x s0 sf ∗ roData pl ∗ R) : Done pl spec x R s0 sf :=
  done_of_mkS (s1 := sf) (pc := sf.pc) (r := sf.regs.regs) (sp := sf.sp) (ps := sf.pstate)
    (m := sf.mem) (v := sf.vregs.regs) hrun hpc hsp hr hv hpost

/-- `internalOk`, entered with the precondition under `within`. -/
theorem internalOk_of_within {α : Type} {name : String} {spec : V2.Cpu → Placement → Spec α}
    (off : Nat) (hsym : lookup name opensslDebianAesGcmAllText.symbols = some off)
    (hmem : name ∈ opensslDebianAesGcmAllText.symbols.map Prod.fst)
    (h : ∀ (cpu : V2.Cpu) (pl : Placement) (ex : String → Option (State → State)),
      AesGcmDebianAll.EnvOk pl ex →
      ∀ (x : α) (R : SepProp) (s0 : State), s0.pc = pl.base + BitVec.ofNat 64 off →
        s0.status = .Running →
        (s0.mem ⊨ UserSpace.within ((spec cpu pl).pre x s0 ∗ roData pl) ∗ R) →
        (s0.sp &&& 0b1111#64) = 0#64 → (P pl ex).CodeLoaded s0.mem →
        Reach cpu (P pl ex) s0 (Done pl (spec cpu pl) x R s0)) :
    AesGcmDebianAll.internalOk name spec := by
  refine ⟨hmem, fun cpu pl ex hE => ?_⟩
  unfold V2.subroutine_ok
  intro x R s0 hpc hrun hpre hal
  unfold V2.reaches_outcome
  intro hCL
  have hpre' : s0.mem ⊨ UserSpace.within ((spec cpu pl).pre x s0 ∗ roData pl) ∗ R := hpre
  obtain ⟨sf, hst, hr, hcc, hpost⟩ := h cpu pl ex hE x R s0 (by rw [hpc, fnAddr_of hsym]) hrun hpre'
    (by simpa [State.spAligned] using hal) hCL
  exact ⟨sf, hst, Or.inl ⟨hr, hcc,
    Satisfies.of_eq hpost (by simp only [UserSpace.Spec.within, AesGcmDebianAll.withData, sepConj_assoc])⟩⟩

theorem within_peel (P Q A : SepProp) :
    UserSpace.within (P ∗ Q ∗ A) ⊢ P ∗ Q ∗ UserSpace.within A := by
  refine Entails.trans (within_split _ _) (sepConj_mono (within_elim _) ?_)
  exact Entails.trans (within_split _ _) (sepConj_mono (within_elim _) (Entails.refl _))

theorem within_pure_elim (p : Prop) (P : SepProp) :
    UserSpace.within (⌜p⌝ ∗ P) ⊢ ⌜p⌝ ∗ UserSpace.within P :=
  Entails.trans (within_split _ _) (sepConj_mono (within_elim _) (Entails.refl _))

/-! ## The 32 bytes pushed -/

theorem cells_write01 (T : BitVec 64) (d : BitVec 64) (m : Memory) (w0 w1 w2 : BitVec 64)
    (F' : SepProp) (h : m ⊨ Cells T w0 w1 w2 d ∗ F') (u0 u1 : BitVec 64) :
    (m.write64 T u0).write64 (T + 8#64) u1 ⊨ Cells T u0 u1 w2 d ∗ F' := by
  unfold Cells at h ⊢
  have h1 : m ⊨ (T ↦₆₄ w0) ∗ (((T + 8#64) ↦₆₄ w1) ∗ ((T + 16#64) ↦₆₄ w2) ∗
      ((T + 24#64) ↦₆₄ d) ∗ F') := Satisfies.of_eq h
  have h2 := sat64_write h1 u0
  have h3 : m.write64 T u0 ⊨ ((T + 8#64) ↦₆₄ w1) ∗ ((T ↦₆₄ u0) ∗ ((T + 16#64) ↦₆₄ w2) ∗
      ((T + 24#64) ↦₆₄ d) ∗ F') := Satisfies.of_eq h2
  exact Satisfies.of_eq (sat64_write h3 u1)

theorem cells_write2 (T : BitVec 64) (d : BitVec 64) (m : Memory) (w0 w1 w2 : BitVec 64)
    (F' : SepProp) (h : m ⊨ Cells T w0 w1 w2 d ∗ F') (u2 : BitVec 64) :
    m.write64 (T + 16#64) u2 ⊨ Cells T w0 w1 u2 d ∗ F' := by
  unfold Cells at h ⊢
  have h1 : m ⊨ ((T + 16#64) ↦₆₄ w2) ∗ ((T ↦₆₄ w0) ∗ ((T + 8#64) ↦₆₄ w1) ∗
      ((T + 24#64) ↦₆₄ d) ∗ F') := Satisfies.of_eq h
  exact Satisfies.of_eq (sat64_write h1 u2)

theorem cells_canWrite (T : BitVec 64) (d : BitVec 64) (m : Memory) (w0 w1 w2 : BitVec 64)
    (F' : SepProp) (h : m ⊨ Cells T w0 w1 w2 d ∗ F') :
    m.canWrite T 8 = true ∧ m.canWrite (T + 8#64) 8 = true ∧ m.canWrite (T + 16#64) 8 = true := by
  unfold Cells at h
  have h0 : m ⊨ (T ↦₆₄ w0) ∗ (((T + 8#64) ↦₆₄ w1) ∗ ((T + 16#64) ↦₆₄ w2) ∗
      ((T + 24#64) ↦₆₄ d) ∗ F') := Satisfies.of_eq h
  have h1 : m ⊨ ((T + 8#64) ↦₆₄ w1) ∗ ((T ↦₆₄ w0) ∗ ((T + 16#64) ↦₆₄ w2) ∗
      ((T + 24#64) ↦₆₄ d) ∗ F') := Satisfies.of_eq h
  have h2 : m ⊨ ((T + 16#64) ↦₆₄ w2) ∗ ((T ↦₆₄ w0) ∗ ((T + 8#64) ↦₆₄ w1) ∗
      ((T + 24#64) ↦₆₄ d) ∗ F') := Satisfies.of_eq h
  exact ⟨(sat64_read h0).2.2, (sat64_read h1).2.2, (sat64_read h2).2.2⟩

theorem reach_pc {cpu : V2.Cpu} {p : Program} {s0 : State} {base : BitVec 64}
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} {n : Nat} (n' : Nat) (h : n = n')
    (hr : Reach cpu p (mkS s0 (base + BitVec.ofNat 64 n') r sp ps m v) Q) :
    Reach cpu p (mkS s0 (base + BitVec.ofNat 64 n) r sp ps m v) Q := by
  subst h; exact hr

/-! ## The case of the switch for a key length -/

/-- The case of the switch for a key length: its first instruction (index `j`), the index `p` of the
plain-kernel call, and the calls. -/
structure Case (F j p tU tP : Nat) (symU symP : String) : Prop where
  hjp : (j, p) ∈ [(16, 114), (38, 98), (60, 82)]
  site : Site (F + 4 * j)
  cu : Call (F + 4 * (j + 6) + 4) tU symU
  cp : Call (F + 4 * p + 4) tP symP


set_option maxHeartbeats 8000000 in
theorem dispatch (enc : Bool) (name : String) {F : Nat} (hF : IsF F)
    (hexp : name ∈ opensslDebianAesGcmAllLib.exports)
    (hsym : name ∈ opensslDebianAesGcmAllText.symbols.map Prod.fst)
    (hlk : lookup name opensslDebianAesGcmAllText.symbols = some F)
    {t16u t16p t24u t24p t32u t32p : Nat} {n16u n16p n24u n24p n32u n32p : String}
    (c16 : Case F 16 114 t16u t16p n16u n16p) (c24 : Case F 60 82 t24u t24p n24u n24p)
    (c32 : Case F 38 98 t32u t32p n32u n32p)
    (h16u : internalOk n16u (onCpu ReqAesPmullSha3 (kernelSpecF 80 16 enc)))
    (h16p : internalOk n16p (onCpu ReqAesPmull (kernelSpecF 112 16 enc)))
    (h24u : internalOk n24u (onCpu ReqAesPmullSha3 (kernelSpecF 80 24 enc)))
    (h24p : internalOk n24p (onCpu ReqAesPmull (kernelSpecF 112 24 enc)))
    (h32u : internalOk n32u (onCpu ReqAesPmullSha3 (kernelSpecF 80 32 enc)))
    (h32p : internalOk n32p (onCpu ReqAesPmull (kernelSpecF 112 32 enc))) :
    AesGcmDebianAll.publicOk name (AesGcmDebianAll.armv8GcmSpec 144 enc) := by
  refine ⟨hexp, internalOk_of_within F hlk hsym fun cpu pl X hE gc R s0 hpc hrun hpre hsp hCL => ?_⟩
  have hP := placeable hE
  obtain ⟨g, cap⟩ := gc
  simp only [AesGcmDebianAll.armv8GcmSpec, stackFrame, sepConj_assoc] at hpre
  have h1 := sat_sep_mono hpre (within_pure_elim _ _)
  rw [sepConj_assoc] at h1
  obtain ⟨⟨hnw, hg, hlen, hcap, hbase, haes, hpmull⟩, h2⟩ := sat_pure_sep.mp h1
  obtain ⟨T, hT⟩ : ∃ T, T = s0.sp - 32#64 := ⟨_, rfl⟩
  have hal0 : s0.sp &&& 0b1111#64 = 0#64 := by
    simpa [State.spAligned] using hsp
  have hal : T &&& 0b1111#64 = 0#64 := by
    rw [hT]; exact al16_sub s0.sp 32 (by decide) (by decide) hal0
  -- split the 144-byte frame into the 112 bytes below and the 32 pushed here
  have e112 : s0.sp - BitVec.ofNat 64 144 = T - BitVec.ofNat 64 112 := by rw [hT]; bv_omega
  have eT : s0.sp - BitVec.ofNat 64 144 + BitVec.ofNat 64 112 = T := by rw [hT]; bv_omega
  have hsplit : memRegion (s0.sp - BitVec.ofNat 64 144) 144 ⊢
      memRegion (T - BitVec.ofNat 64 112) 112 ∗ memRegion T 32 := by
    have := memRegion_split (s0.sp - BitVec.ofNat 64 144) 112 32 (by norm_num)
    rw [eT] at this
    rw [e112] at this ⊢
    exact this
  have hent : (bulkMem (s0.readReg64 .x0) (s0.readReg64 .x1) (s0.readReg64 .x5) (s0.readReg64 .x4)
        (s0.readReg64 .x3) g ∗ capRes pl cap ∗ memRegion (s0.sp - BitVec.ofNat 64 144) 144 ∗
        roData pl) ⊢
      capRes pl cap ∗ memRegion T 32 ∗ (bulkMem (s0.readReg64 .x0) (s0.readReg64 .x1)
        (s0.readReg64 .x5) (s0.readReg64 .x4) (s0.readReg64 .x3) g ∗
        memRegion (T - BitVec.ofNat 64 112) 112 ∗ roData pl) :=
    Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
      (sepConj_mono hsplit (Entails.refl _)))) (Entails.of_eq (by ac_rfl))
  have h3 := sat_sep_mono h2 (Entails.trans (within_mono hent) (within_peel _ _ _))
  have hm : s0.mem ⊨ memRegion T 32 ∗ (capRes pl cap ∗ UserSpace.within
      (bulkMem (s0.readReg64 .x0) (s0.readReg64 .x1) (s0.readReg64 .x5) (s0.readReg64 .x4)
        (s0.readReg64 .x3) g ∗ memRegion (T - BitVec.ofNat 64 112) 112 ∗ roData pl) ∗ R) :=
    Satisfies.of_eq h3
  have hm2 := sat_sep_mono hm (region_cells T)
  rw [sepExists_sepConj, sat_sepExists] at hm2
  obtain ⟨a0, hm2⟩ := hm2
  rw [sepExists_sepConj, sat_sepExists] at hm2
  obtain ⟨a1, hm2⟩ := hm2
  rw [sepExists_sepConj, sat_sepExists] at hm2
  obtain ⟨a2, hm2⟩ := hm2
  rw [sepExists_sepConj, sat_sepExists] at hm2
  obtain ⟨d, hm2⟩ := hm2
  clear h1 h2 h3 hm hpre hent hsplit
  obtain ⟨io, roK, roH, key, ks, x, o, xi, H, ivb⟩ := g
  have hks : KeySchedOk key ks := hg.1
  have hkl : key.length = 16 ∨ key.length = 24 ∨ key.length = 32 := hks.1
  simp only [Reg.x0, Reg.x1, Reg.x2, Reg.x3, Reg.x4, Reg.x5, readGpr_eq, ne_eq, BitVec.reduceEq,
    not_false_eq_true] at hm2 hnw hlen
  simp only [BulkGhost.input] at hnw hlen
  have hread : ∀ (m : Memory) (w0 w1 w2 : BitVec 64),
      m ⊨ Cells T w0 w1 w2 d ∗ capRes pl cap ∗ UserSpace.within
        (bulkMem (s0.regs.regs 0#5) (s0.regs.regs 1#5) (s0.regs.regs 5#5) (s0.regs.regs 4#5)
          (s0.regs.regs 3#5) (io, roK, roH, key, ks, x, o, xi, H, ivb) ∗
          memRegion (T - BitVec.ofNat 64 112) 112 ∗ roData pl) ∗ R →
      m.canRead (s0.regs.regs 3#5 + 240#64) 4 = true ∧
        m.read32 (s0.regs.regs 3#5 + 240#64) = BitVec.ofNat 32 (rounds key.length) := by
    intro m w0 w1 w2 hh
    have h' := sat_sep_mono hh (Entails.refl _)
    have h'' : m ⊨ UserSpace.within (bulkMem (s0.regs.regs 0#5) (s0.regs.regs 1#5)
          (s0.regs.regs 5#5) (s0.regs.regs 4#5) (s0.regs.regs 3#5)
          (io, roK, roH, key, ks, x, o, xi, H, ivb) ∗
          memRegion (T - BitVec.ofNat 64 112) 112 ∗ roData pl) ∗ (Cells T w0 w1 w2 d ∗ capRes pl cap ∗ R) :=
      Satisfies.of_eq hh
    have h3 := sat_sep_mono h'' (within_elim _)
    simp only [bulkMem] at h3
    have h4 : m ⊨ AesGcmDebian.bytesIn roK (s0.regs.regs 3#5) ks ∗ (Cells T w0 w1 w2 d ∗ capRes pl cap ∗ R ∗ ioPre io (s0.regs.regs 0#5) (s0.regs.regs 1#5) x o ∗ (s0.regs.regs 5#5 ↦ₛ xi) ∗ AesGcmDebian.bytesIn roH (s0.regs.regs 5#5 + 32#64) (htable H) ∗ (s0.regs.regs 4#5 ↦ₛ ivb) ∗ memRegion (T - BitVec.ofNat 64 112) 112 ∗ roData pl) := Satisfies.of_eq h3
    exact read32_rounds (readable_of_bytesIn h4) hks.2.1 hks.2.2.2
  -- the prologue
  refine Reach.congr (s' := mkS s0 (pl.base + BitVec.ofNat 64 F) s0.regs.regs s0.sp s0.pstate
    s0.mem s0.vregs.regs) (by rw [← hpc]; rfl) ?_
  have f : ∀ (m : Memory), (P pl X).CodeLoaded m → ∀ (i off : Nat) {w : BitVec 32} {ins : Instr},
      off = F + 4 * i → i ∉ relIdx → W[i]? = some w → decode w = some ins →
      (P pl X).fetchMem m (pl.base + BitVec.ofNat 64 off) = some ins :=
    fun m h i off _ _ ho hi hw hd => fe hP h hF i off hw ho hi hd
  refine Reach.mk hrun (f _ hCL 0 _ (by omega) (by decide) (by rfl)
    (show decode _ = some (.hint 0x22#7) by decide +kernel)) ?_
  rw [ex_hint, pc4]
  refine Reach.mk hrun (f _ hCL 1 _ (by omega) (by decide) (by rfl)
    (show decode _ = some (.logicalShift .W64 .ORR (.gpr 6#5) .xzr (.gpr 3#5) .LSL 0) by
      decide +kernel)) ?_
  rw [ex_mov 6#5 3#5 (by decide) (by decide), pc4]
  refine Reach.mk hrun (f _ hCL 2 _ (by omega) (by decide) (by rfl)
    (show decode _ = some (.hint 0x19#7) by decide +kernel)) ?_
  rw [ex_hint, pc4]
  obtain ⟨F', hF'⟩ : ∃ F' : SepProp, F' = capRes pl cap ∗ UserSpace.within
      (bulkMem (s0.regs.regs 0#5) (s0.regs.regs 1#5) (s0.regs.regs 5#5) (s0.regs.regs 4#5)
        (s0.regs.regs 3#5) (io, roK, roH, key, ks, x, o, xi, H, ivb) ∗
        memRegion (T - BitVec.ofNat 64 112) 112 ∗ roData pl) ∗ R := ⟨_, rfl⟩
  rw [← hF'] at hm2
  have hread' : ∀ (m : Memory) (w0 w1 w2 : BitVec 64), m ⊨ Cells T w0 w1 w2 d ∗ F' →
      m.canRead (s0.regs.regs 3#5 + 240#64) 4 = true ∧
        m.read32 (s0.regs.regs 3#5 + 240#64) = BitVec.ofNat 32 (rounds key.length) := by
    intro m w0 w1 w2 hh; rw [hF'] at hh; exact hread m w0 w1 w2 hh
  -- stp x29, x30, [sp, #-32]!
  have eTs : s0.sp + 0xffffffffffffffe0#64 = T := by rw [hT]; bv_omega
  refine Reach.mkC hrun hCL (f _ hCL 3 _ (by omega) (by decide) (by rfl)
    (show decode _ = some (.stp .W64 (.gpr 29#5) (.gpr 30#5)
      (.PreIndex .sp 0xffffffffffffffe0#64)) by decide +kernel)) ?_
  have c0 := cells_canWrite T d _ _ _ _ _ hm2
  rw [ex_stp64_pre_sp 29#5 30#5 (by decide) (by decide) _ hal0 (by rw [eTs]; exact c0.1)
    (by rw [eTs]; exact c0.2.1), eTs, pc4]
  intro hCL1
  simp only [mkS_mem] at hCL1
  have hm3 := cells_write01 T d _ _ _ _ _ hm2 (upd s0.regs.regs 6#5 (s0.regs.regs 3#5) 29#5)
    (upd s0.regs.regs 6#5 (s0.regs.regs 3#5) 30#5)
  have e29 : upd s0.regs.regs 6#5 (s0.regs.regs 3#5) 29#5 = s0.regs.regs 29#5 := by
    simp only [upd_apply, BitVec.reduceEq, if_false]
  have e30 : upd s0.regs.regs 6#5 (s0.regs.regs 3#5) 30#5 = s0.regs.regs 30#5 := by
    simp only [upd_apply, BitVec.reduceEq, if_false]
  rw [e29, e30] at hm3 hCL1 ⊢
  obtain ⟨m1, hm1d⟩ : ∃ m1, m1 = (s0.mem.write64 T (s0.regs.regs 29#5)).write64 (T + 8#64)
      (s0.regs.regs 30#5) := ⟨_, rfl⟩
  rw [← hm1d] at hm3 hCL1 ⊢
  refine Reach.mk hrun (f _ hCL1 4 _ (by omega) (by decide) (by rfl)
    (show decode _ = some (.logicalShift .W64 .ORR (.gpr 7#5) .xzr (.gpr 1#5) .LSL 0) by
      decide +kernel)) ?_
  rw [ex_mov 7#5 1#5 (by decide) (by decide), pc4]
  refine Reach.mk hrun (f _ hCL1 5 _ (by omega) (by decide) (by rfl)
    (show decode _ = some (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false) by
      decide +kernel)) ?_
  rw [ex_add_gpr_sp 29#5 (by decide), pc4]
  refine Reach.mk hrun (f _ hCL1 6 _ (by omega) (by decide) (by rfl)
    (show decode _ = some (.logicalShift .W64 .ORR (.gpr 3#5) .xzr (.gpr 5#5) .LSL 0) by
      decide +kernel)) ?_
  rw [ex_mov 3#5 5#5 (by decide) (by decide), pc4]
  -- ldr w1, [x6, #240]
  have hrd := hread' m1 _ _ _ hm3
  refine Reach.mk hrun (f _ hCL1 7 _ (by omega) (by decide) (by rfl)
    (show decode _ = some (.ldr .W32 .W32 false (.gpr 1#5) (.Offset (.gpr 6#5) 240#64)) by
      decide +kernel)) ?_
  rw [ex_ldr32_gpr 1#5 6#5 (by decide) (by decide) 240#64
    (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false]; exact hrd.1), pc4]
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false]
  rw [hrd.2]
  -- str x19, [sp, #16]
  have c1 := cells_canWrite T d _ _ _ _ _ hm3
  refine Reach.mkC hrun hCL1 (f _ hCL1 8 _ (by omega) (by decide) (by rfl)
    (show decode _ = some (.str .X64 (.gpr 19#5) (.Offset .sp 16#64)) by decide +kernel)) ?_
  rw [ex_str64_sp 19#5 (by decide) 16#64 hal c1.2.2, pc4]
  intro hCL2
  simp only [mkS_mem] at hCL2
  have hm4 := cells_write2 T d _ _ _ _ _ hm3 (s0.regs.regs 19#5)
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false] at hCL2 ⊢
  obtain ⟨m2, hm2d⟩ : ∃ m2, m2 = m1.write64 (T + 16#64) (s0.regs.regs 19#5) := ⟨_, rfl⟩
  rw [← hm2d] at hm4 hCL2 ⊢
  refine Reach.mk hrun (f _ hCL2 9 _ (by omega) (by decide) (by rfl)
    (show decode _ = some (.logicalImm .W64 .AND (.gpr 19#5) (.gpr 2#5)
      0xfffffffffffffff0#64) by decide +kernel)) ?_
  rw [ex_and_imm 19#5 2#5 (by decide) (by decide), pc4]
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false]
  -- the switch: name the registers at its end
  have hreq : ReqAesPmull cpu := ⟨⟨hbase, haes⟩, hpmull⟩
  have hsw : ∀ (j p tU tP kl : Nat) (symU symP : String), Case F j p tU tP symU symP →
      key.length = kl → internalOk symU (onCpu ReqAesPmullSha3 (kernelSpecF 80 kl enc)) →
      internalOk symP (onCpu ReqAesPmull (kernelSpecF 112 kl enc)) →
      ∀ (r : BitVec 5 → BitVec 64) (ps : PState),
      r 0#5 = s0.regs.regs 0#5 → r 7#5 = s0.regs.regs 1#5 → r 3#5 = s0.regs.regs 5#5 →
      r 4#5 = s0.regs.regs 4#5 → r 6#5 = s0.regs.regs 3#5 →
      r 19#5 = s0.regs.regs 2#5 &&& 0xfffffffffffffff0#64 →
      (∀ k : BitVec 5, 20 ≤ k.toNat → k.toNat < 29 → r k = s0.regs.regs k) →
      Reach cpu (P pl X) (mkS s0 (pl.base + BitVec.ofNat 64 (F + 4 * j)) r T ps m2 s0.vregs.regs)
        (Done pl (AesGcmDebianAll.armv8GcmSpec 144 enc cpu pl)
          ((io, roK, roH, key, ks, x, o, xi, H, ivb), cap) R s0) := by
    intro j p tU tP kl symU symP c hk hu hp r ps r0 r7 r3 r4 r6 r19 rk
    have hbk : BulkOk kl (io, roK, roH, key, ks, x, o, xi, H, ivb) :=
      (by unfold BulkOk; exact ⟨hg.1, Or.inr hk, hg.2.2⟩)
    have hl19 : (r 19#5).toNat = x.length := by
      rw [r19, and_mask_toNat]
      exact hlen.symm
    have hmS : m2 ⊨ Cells T (s0.regs.regs 29#5) (s0.regs.regs 30#5) (s0.regs.regs 19#5) d ∗
        capRes pl cap ∗ UserSpace.within (bulkMem (r 0#5) (r 7#5) (r 3#5) (r 4#5) (r 6#5)
          (io, roK, roH, key, ks, x, o, xi, H, ivb) ∗
          memRegion (T - BitVec.ofNat 64 112) 112 ∗ roData pl) ∗ R := by
      rw [r0, r7, r3, r4, r6]
      rw [hF'] at hm4
      exact hm4
    refine seg hE hF c.hjp c.site c.cu c.cp hu hp hreq hcap hrun hCL2 hal hbk
      (by rw [r0]; exact hnw) hl19 hmS ?_
    intro sf hrunf hpcf hspf h19 h29 h30 hk20 hvf h0 hmf
    refine done_of_state hrunf hpcf (by rw [hspf, hT]; bv_omega) ?_ hvf ?_
    · intro k hk1 hk2
      by_cases e19 : k.toNat = 19
      · have : k = 19#5 := BitVec.eq_of_toNat_eq e19
        subst this; exact h19
      by_cases e29 : k.toNat = 29
      · have : k = 29#5 := BitVec.eq_of_toNat_eq e29
        subst this; exact h29
      by_cases e30 : k.toNat = 30
      · omega
      rw [hk20 k (by omega) (by omega), rk k (by omega) (by omega)]
    · have hx0 : (sf.readReg64 .x0).toNat = x.length := by
        simp only [Reg.x0, readGpr_eq, ne_eq, BitVec.reduceEq, not_false_eq_true]
        exact h0
      rw [r0, r7, r3, r4, r6] at hmf
      have hm6 := sat_sep_mono (Satisfies.of_eq hmf
        (Q := (memRegion (T - BitVec.ofNat 64 112) 112 ∗
            Cells T (s0.regs.regs 29#5) (s0.regs.regs 30#5) (s0.regs.regs 19#5) d) ∗
          (bulkMemPost enc (s0.regs.regs 0#5) (s0.regs.regs 1#5) (s0.regs.regs 5#5)
            (s0.regs.regs 4#5) (s0.regs.regs 3#5) (io, roK, roH, key, ks, x, o, xi, H, ivb) ∗
            capRes pl cap ∗ roData pl ∗ R)))
        (P' := memRegion (T - BitVec.ofNat 64 112) 144)
        (Entails.trans (sepConj_mono (Entails.refl _) (cells_region _ _ _ _ _))
          (memRegion_merge (T - BitVec.ofNat 64 112) T 112 32 (by bv_omega) (by norm_num)
            (by norm_num)))
      rw [← e112] at hm6
      have hm7 : sf.mem ⊨ ⌜(sf.readReg64 .x0).toNat = x.length⌝ ∗ (
          (bulkMemPost enc (s0.regs.regs 0#5) (s0.regs.regs 1#5) (s0.regs.regs 5#5)
            (s0.regs.regs 4#5) (s0.regs.regs 3#5) (io, roK, roH, key, ks, x, o, xi, H, ivb) ∗
            capRes pl cap ∗ memRegion (s0.sp - BitVec.ofNat 64 144) 144) ∗ roData pl ∗ R) :=
        sat_pure_sep.mpr ⟨hx0, Satisfies.of_eq hm6⟩
      simp only [AesGcmDebianAll.armv8GcmSpec, stackFrame, BulkGhost.input, Reg.x0, Reg.x1, Reg.x3,
        Reg.x4, Reg.x5, readGpr_eq, ne_eq, BitVec.reduceEq, not_false_eq_true]
      simp only [Reg.x0, readGpr_eq, ne_eq, BitVec.reduceEq, not_false_eq_true] at hm7
      exact Satisfies.of_eq hm7
  have hkr : ∀ k : BitVec 5, 20 ≤ k.toNat → k.toNat < 29 → ∀ (r : BitVec 5 → BitVec 64),
      (r = upd (upd (upd (upd (upd (upd s0.regs.regs (6#5) (s0.regs.regs 3#5)) (7#5)
        (s0.regs.regs 1#5)) (29#5) (T + BitVec.zeroExtend 64 0#12)) (3#5) (s0.regs.regs 5#5))
        (1#5) (BitVec.zeroExtend 64 (BitVec.ofNat 32 (rounds key.length)))) (19#5)
        (s0.regs.regs 2#5 &&& 18446744073709551600#64)) → r k = s0.regs.regs k := by
    intro k hk1 hk2 r hr
    have ne : ∀ i : BitVec 5, (i.toNat < 20 ∨ 29 ≤ i.toNat) → k ≠ i := by
      intro i hi e; subst e; omega
    rw [hr]
    simp only [upd_apply, ne 1#5 (by decide), ne 3#5 (by decide), ne 6#5 (by decide),
      ne 7#5 (by decide), ne 19#5 (by decide), ne 29#5 (by decide), if_false]
  -- cmp w1, #12
  refine Reach.mk hrun (f _ hCL2 10 _ (by omega) (by decide) (by rfl)
    (show decode _ = some (.addSubImm .W32 .SUBS .xzr (.gpr 1#5) 12#12 false) by
      decide +kernel)) ?_
  rw [ex_cmp32 1#5 (by decide) 12#12 ((BitVec.ofNat 32 (rounds key.length)).zeroExtend 64)
    (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false]), pc4]
  refine Reach.mk hrun (f _ hCL2 11 _ (by omega) (by decide) (by rfl)
    (show decode _ = some (.bCond .EQ 0xc4#64) by decide +kernel)) ?_
  rw [ex_bcond]
  rcases hkl with hk | hk | hk
  rotate_left
  · -- 24-byte keys
    rw [if_pos (by rw [hk]; decide), show (0xc4#64 : BitVec 64) = BitVec.ofNat 64 196 from rfl,
      pc_add]
    refine reach_pc (F + 4 * 60) (by omega) ?_
    refine hsw 60 82 t24u t24p 24 n24u n24p c24 hk h24u h24p _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals try (simp only [upd_apply, BitVec.reduceEq, if_true, if_false])
    intro k hk1 hk2
    exact hkr k hk1 hk2 _ rfl
  all_goals
    rw [if_neg (by rw [hk]; decide), pc4]
    refine Reach.mk hrun (f _ hCL2 12 _ (by omega) (by decide) (by rfl)
      (show decode _ = some (.addSubImm .W32 .SUBS .xzr (.gpr 1#5) 14#12 false) by
        decide +kernel)) ?_
    rw [ex_cmp32 1#5 (by decide) 14#12 ((BitVec.ofNat 32 (rounds key.length)).zeroExtend 64)
      (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false]), pc4]
    refine Reach.mk hrun (f _ hCL2 13 _ (by omega) (by decide) (by rfl)
      (show decode _ = some (.bCond .EQ 0x64#64) by decide +kernel)) ?_
    rw [ex_bcond]
  · -- 32-byte keys
    rw [if_pos (by rw [hk]; decide), show (0x64#64 : BitVec 64) = BitVec.ofNat 64 100 from rfl,
      pc_add]
    refine reach_pc (F + 4 * 38) (by omega) ?_
    refine hsw 38 98 t32u t32p 32 n32u n32p c32 hk h32u h32p _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals try (simp only [upd_apply, BitVec.reduceEq, if_true, if_false])
    intro k hk1 hk2
    exact hkr k hk1 hk2 _ rfl
  · -- 16-byte keys
    rw [if_neg (by rw [hk]; decide), pc4]
    refine Reach.mk hrun (f _ hCL2 14 _ (by omega) (by decide) (by rfl)
      (show decode _ = some (.addSubImm .W32 .SUBS .xzr (.gpr 1#5) 10#12 false) by
        decide +kernel)) ?_
    rw [ex_cmp32 1#5 (by decide) 10#12 ((BitVec.ofNat 32 (rounds key.length)).zeroExtend 64)
      (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false]), pc4]
    refine Reach.mk hrun (f _ hCL2 15 _ (by omega) (by decide) (by rfl)
      (show decode _ = some (.bCond .NE 0x24#64) by decide +kernel)) ?_
    rw [ex_bcond, if_neg (by rw [hk]; decide), pc4]
    refine reach_pc (F + 4 * 16) (by omega) ?_
    refine hsw 16 114 t16u t16p 16 n16u n16p c16 hk h16u h16p _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals try (simp only [upd_apply, BitVec.reduceEq, if_true, if_false])
    intro k hk1 hk2
    exact hkr k hk1 hk2 _ rfl

end AesGcmAllArm

end
end

section
section
/-! # `armv8_aes_gcm_encrypt` and `armv8_aes_gcm_decrypt` on every CPU -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllArm

open Arm64 Arm64.Obj AesGcmAllFw

theorem mk_case {F j p tU tP : Nat} {symU symP : String} (hF : IsF F)
    (hjp : (j, p) ∈ [(16, 114), (38, 98), (60, 82)])
    (hj : j ∈ [16, 38, 60])
    (hu : (F, j + 7, tU, symU) ∈ [(64292, 23, 31904, "unroll8_eor3_aes_gcm_enc_128_kernel"),
    (64292, 67, 39728, "unroll8_eor3_aes_gcm_enc_192_kernel"),
    (64292, 45, 48352, "unroll8_eor3_aes_gcm_enc_256_kernel"),
    (64812, 23, 35808, "unroll8_eor3_aes_gcm_dec_128_kernel"),
    (64812, 67, 44032, "unroll8_eor3_aes_gcm_dec_192_kernel"),
    (64812, 45, 53056, "unroll8_eor3_aes_gcm_dec_256_kernel"),
    (64292, 115, 15584, "aes_gcm_enc_128_kernel"),
    (64292, 83, 20624, "aes_gcm_enc_192_kernel"),
    (64292, 99, 26064, "aes_gcm_enc_256_kernel"),
    (64812, 115, 18096, "aes_gcm_dec_128_kernel"),
    (64812, 83, 23344, "aes_gcm_dec_192_kernel"),
    (64812, 99, 28976, "aes_gcm_dec_256_kernel")])
    (hp : (F, p + 1, tP, symP) ∈ [(64292, 23, 31904, "unroll8_eor3_aes_gcm_enc_128_kernel"),
    (64292, 67, 39728, "unroll8_eor3_aes_gcm_enc_192_kernel"),
    (64292, 45, 48352, "unroll8_eor3_aes_gcm_enc_256_kernel"),
    (64812, 23, 35808, "unroll8_eor3_aes_gcm_dec_128_kernel"),
    (64812, 67, 44032, "unroll8_eor3_aes_gcm_dec_192_kernel"),
    (64812, 45, 53056, "unroll8_eor3_aes_gcm_dec_256_kernel"),
    (64292, 115, 15584, "aes_gcm_enc_128_kernel"),
    (64292, 83, 20624, "aes_gcm_enc_192_kernel"),
    (64292, 99, 26064, "aes_gcm_enc_256_kernel"),
    (64812, 115, 18096, "aes_gcm_dec_128_kernel"),
    (64812, 83, 23344, "aes_gcm_dec_192_kernel"),
    (64812, 99, 28976, "aes_gcm_dec_256_kernel")]) : Case F j p tU tP symU symP := by
  have hi : ∀ i, i ∈ [23, 45, 67] ∨ i ∈ [83, 99, 115] → i ∈ [23, 45, 67, 83, 99, 115] := by
    intro i h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; omega
  have hj' : j + 7 ∈ [23, 45, 67, 83, 99, 115] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢; omega
  have hp' : p + 1 ∈ [23, 45, 67, 83, 99, 115] := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hjp ⊢; omega
  refine ⟨hjp, site_at hF hj, ?_, ?_⟩
  · have := call_at hF hu hj'
    rwa [show F + 4 * (j + 7) = F + 4 * (j + 6) + 4 by omega] at this
  · have := call_at hF hp hp'
    rwa [show F + 4 * (p + 1) = F + 4 * p + 4 by omega] at this


theorem publicOk_armv8_aes_gcm_encrypt_decrypt_dev : AesGcmDebianAll.publicOk "armv8_aes_gcm_encrypt"
      (AesGcmDebianAll.armv8GcmSpec 144 true) ∧
    AesGcmDebianAll.publicOk "armv8_aes_gcm_decrypt" (AesGcmDebianAll.armv8GcmSpec 144 false) :=
  ⟨dispatch true "armv8_aes_gcm_encrypt" (F := 64292) (Or.inl rfl) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (mk_case (F := 64292) (j := 16) (p := 114) (tU := 31904) (tP := 15584)
      (symU := "unroll8_eor3_aes_gcm_enc_128_kernel") (symP := "aes_gcm_enc_128_kernel")
      (Or.inl rfl) (by decide) (by decide) (by decide) (by decide))
    (mk_case (F := 64292) (j := 60) (p := 82) (tU := 39728) (tP := 20624)
      (symU := "unroll8_eor3_aes_gcm_enc_192_kernel") (symP := "aes_gcm_enc_192_kernel")
      (Or.inl rfl) (by decide) (by decide) (by decide) (by decide))
    (mk_case (F := 64292) (j := 38) (p := 98) (tU := 48352) (tP := 26064)
      (symU := "unroll8_eor3_aes_gcm_enc_256_kernel") (symP := "aes_gcm_enc_256_kernel")
      (Or.inl rfl) (by decide) (by decide) (by decide) (by decide))
    (AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_128_kernel).2
    (AesGcmDebianAll.publicOk_aes_gcm_enc_128_kernel).2
    (AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_192_kernel).2
    (AesGcmDebianAll.publicOk_aes_gcm_enc_192_kernel).2
    (AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_enc_256_kernel).2
    (AesGcmDebianAll.publicOk_aes_gcm_enc_256_kernel).2,
    dispatch false "armv8_aes_gcm_decrypt" (F := 64812) (Or.inr rfl) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (mk_case (F := 64812) (j := 16) (p := 114) (tU := 35808) (tP := 18096)
      (symU := "unroll8_eor3_aes_gcm_dec_128_kernel") (symP := "aes_gcm_dec_128_kernel")
      (Or.inr rfl) (by decide) (by decide) (by decide) (by decide))
    (mk_case (F := 64812) (j := 60) (p := 82) (tU := 44032) (tP := 23344)
      (symU := "unroll8_eor3_aes_gcm_dec_192_kernel") (symP := "aes_gcm_dec_192_kernel")
      (Or.inr rfl) (by decide) (by decide) (by decide) (by decide))
    (mk_case (F := 64812) (j := 38) (p := 98) (tU := 53056) (tP := 28976)
      (symU := "unroll8_eor3_aes_gcm_dec_256_kernel") (symP := "aes_gcm_dec_256_kernel")
      (Or.inr rfl) (by decide) (by decide) (by decide) (by decide))
    (AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_128_kernel).2
    (AesGcmDebianAll.publicOk_aes_gcm_dec_128_kernel).2
    (AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_192_kernel).2
    (AesGcmDebianAll.publicOk_aes_gcm_dec_192_kernel).2
    (AesGcmDebianAll.publicOk_unroll8_eor3_aes_gcm_dec_256_kernel).2
    (AesGcmDebianAll.publicOk_aes_gcm_dec_256_kernel).2⟩

end AesGcmAllArm

end
end

section
open AesGcmDebianAll

theorem solution :
    publicOk "armv8_aes_gcm_encrypt" (armv8GcmSpec 144 true) ∧
    publicOk "armv8_aes_gcm_decrypt" (armv8GcmSpec 144 false) := by
  apply AesGcmAllArm.publicOk_armv8_aes_gcm_encrypt_decrypt_dev <;> assumption

end
