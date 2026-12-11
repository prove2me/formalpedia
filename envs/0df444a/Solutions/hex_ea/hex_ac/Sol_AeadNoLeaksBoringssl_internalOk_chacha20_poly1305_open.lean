-- Prove2me | solution 1 for AeadNoLeaksBoringssl.internalOk_chacha20_poly1305_open
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-11T03:15:43.848576+00:00
-- url     : https://prove2.me/submissions/e0163203-8fb5-4543-a2a2-3794a3a3bb23

import Mathlib.Data.List.Induction
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Definitions.hex_63.hex_11.Def_Arm64V2_Isa
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_46.hex_11.Def_AeadNoLeaksBoringssl_Spec
import Definitions.hex_39.hex_2e.Def_ChachaPolyBoringssl_Rfc8439
import Definitions.hex_dd.hex_7c.Def_AeadNoLeaksBoringssl_KopenCarve
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Theorems.hex_4d.hex_64.Thm_AeadNoLeaksBoringssl_kopen_Entry_entry_ok
import Theorems.hex_7f.hex_20.Thm_AeadNoLeaksBoringssl_kopen_Key_key_ok
import Theorems.hex_e0.hex_5c.Thm_AeadNoLeaksBoringssl_kopen_ML_loop
import Theorems.hex_30.hex_1b.Thm_AeadNoLeaksBoringssl_kopen_ML_pass_end
import Theorems.hex_ac.hex_72.Thm_AeadNoLeaksBoringssl_kopen_ML_setup
import Theorems.hex_45.hex_72.Thm_AeadNoLeaksBoringssl_kopen_O128_o128_ok
import Theorems.hex_d8.hex_9e.Thm_AeadNoLeaksBoringssl_kopen_T16_t16_ok
import Theorems.hex_52.hex_10.Thm_AeadNoLeaksBoringssl_kopen_tail_ok

section
-- module Solutions.ChachaPoly2KopenC.Err.Fw.SepCore
attribute [-simp] _root_.AeadNoLeaksK10Port.gread_write_ne _root_.AeadNoLeaksK10Port.gread_write_same _root_.AeadNoLeaksK10Port.vread_write_ne _root_.AeadNoLeaksK10Port.vread_write_same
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

noncomputable instance instAssociativeSepConj : Std.Associative SepProp.sepConj where
  assoc := sepConj_assoc

noncomputable instance instCommutativeSepConj : Std.Commutative SepProp.sepConj where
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
-- module Solutions.ChachaPoly2KopenC.Err.Fw.Pieces
attribute [-simp] _root_.AeadNoLeaksK10Port.gread_write_ne _root_.AeadNoLeaksK10Port.gread_write_same _root_.AeadNoLeaksK10Port.vread_write_ne _root_.AeadNoLeaksK10Port.vread_write_same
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
-- module Solutions.ChachaPoly2KopenC.Err.Fw.Region
attribute [-simp] _root_.AeadNoLeaksK10Port.gread_write_ne _root_.AeadNoLeaksK10Port.gread_write_same _root_.AeadNoLeaksK10Port.vread_write_ne _root_.AeadNoLeaksK10Port.vread_write_same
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

end Arm64
end

section
-- module Solutions.ChachaPoly2KopenC.Err.Fw.Mem64
attribute [-simp] _root_.AeadNoLeaksK10Port.gread_write_ne _root_.AeadNoLeaksK10Port.gread_write_same _root_.AeadNoLeaksK10Port.vread_write_ne _root_.AeadNoLeaksK10Port.vread_write_same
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
-- module Solutions.ChachaPoly2KopenC.Err.Fw.Mem
attribute [-simp] _root_.AeadNoLeaksK10Port.gread_write_ne _root_.AeadNoLeaksK10Port.gread_write_same _root_.AeadNoLeaksK10Port.vread_write_ne _root_.AeadNoLeaksK10Port.vread_write_same
/-! # Loads and stores inside owned or read-only byte lists; stack regions

* `memRegion_split`, `memRegion_merge`: stack frames.
* `Readable m a bs`: the bytes of `bs` at `a` are readable and hold `bs` (from `a ↦ₛ bs` or
  `a ↦ᵣ bs`), with `read128_of`, `read64_of`, `read32_of`, `canRead_slice`.
* `sat_write128`, `sat_write64'`: a store inside owned bytes. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK10Fw

open Arm64 Arm64.Obj

/-! ## Reading -/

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

/-! ## Writing -/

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

/-- The memory bytes `readBytes` returns are `bs` when they are readable as `bs`. -/
theorem readable_take_drop {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off n : Nat) : Readable m (a + BitVec.ofNat 64 off) ((bs.drop off).take n) := by
  intro j hj
  simp only [List.length_take, List.length_drop] at hj
  have := h (off + j) (by omega)
  rw [add_add_ofNat]
  simpa using this

end AeadNoLeaksK10Fw
end

section
-- module Solutions.ChachaPoly2KopenC.Err.Fw.MkS
attribute [-simp] _root_.AeadNoLeaksK10Port.gread_write_ne _root_.AeadNoLeaksK10Port.gread_write_same _root_.AeadNoLeaksK10Port.vread_write_ne _root_.AeadNoLeaksK10Port.vread_write_same
/-! # Abstract machine states

Every state inside a block proof is `mkS s0 pc r sp ps m v`: the state `s0` with the program
counter, the general registers, the stack pointer, the flags, the memory and the vector registers
replaced. The instruction evaluators map such states to such states, and these lemmas let `simp`
compute the result without unfolding `State`. -/

set_option autoImplicit false

namespace AeadNoLeaksK10Fw


open Arm64

theorem upd_ne {α : Type} (r : BitVec 5 → α) {i j : BitVec 5} (v : α) (h : j ≠ i) :
    upd r i v j = r j := by
  simp [upd, h]

theorem mkS_self (s : State) : mkS s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs = s := rfl

/-- Register reads of the entry state, as `mkS` sees them. -/
theorem readGpr_eq (s : State) (i : BitVec 5) (h : i ≠ 31#5) :
    s.readReg64 (.gpr i) = s.regs.regs i := by
  simp [State.readReg64, RegFile.read, h]

end AeadNoLeaksK10Fw
end

section
-- module Solutions.ChachaPoly2KopenC.Err.Fw.Int
attribute [-simp] _root_.AeadNoLeaksK10Port.gread_write_ne _root_.AeadNoLeaksK10Port.gread_write_same _root_.AeadNoLeaksK10Port.vread_write_ne _root_.AeadNoLeaksK10Port.vread_write_same
/-! # One lemma per integer instruction shape, on abstract states `mkS` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK10Fw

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

theorem ex_ldp64_post_sp (a b : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) (hr1 : m.canRead sp 8 = true)
    (hr2 : m.canRead (sp + 8#64) 8 = true) :
    execInstWithSvc svc (.ldp .W64 false (.gpr a) (.gpr b) (.PostIndex .sp off))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd (upd r a (m.read64 sp)) b (m.read64 (sp + 8#64)))
        (sp + off) ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hr1, hr2, ha, hb,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_and_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (mask : BitVec 64) :
    execInstWithSvc svc (.logicalImm .W64 .AND (.gpr d) (.gpr n) mask) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n &&& mask)) sp ps m v := by
  simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, hd, hn]

theorem ex_bitfield (op : BitfieldOp) (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5)
    (immr imms : Nat) :
    execInstWithSvc svc (.bitfield .W64 op (.gpr d) (.gpr n) immr imms) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (evalBitfield .W64 op (r d) (r n) immr imms)) sp ps m v := by
  simp [execInstWithSvc, State.readReg, State.writeReg, hd, hn]

theorem ex_extr (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) (lsb : Nat) :
    execInstWithSvc svc (.extr .W64 (.gpr d) (.gpr n) (.gpr k) lsb) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (((r n ++ r k) >>> (lsb % 64)).truncate 64)) sp ps m v := by
  simp [execInstWithSvc, State.writeReg, hd, hn, hk]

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

theorem ex_ret :
    execInstWithSvc svc (.ret (.gpr 30#5)) (mkS s0 pc r sp ps m v) =
      mkS s0 (r 30#5) r sp ps m v := by
  simp [execInstWithSvc]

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

end AeadNoLeaksK10Fw
end

section
-- module Solutions.ChachaPoly2KopenC.Err.Fw.Exec
attribute [-simp] _root_.AeadNoLeaksK10Port.gread_write_ne _root_.AeadNoLeaksK10Port.gread_write_same _root_.AeadNoLeaksK10Port.vread_write_ne _root_.AeadNoLeaksK10Port.vread_write_same
/-! # Execution by backward chaining, and the loop rules

`Reach cpu p s Q`: from `s` the program `p` reaches a state satisfying `Q` on `cpu`. `Reach.mk` runs one fetched
instruction on an abstract state `mkS …`; `Reach.mkC` also keeps track of the loaded code.
`Reach.loop` and `Reach.loop_from` are induction on the number of iterations left. -/

set_option autoImplicit false

namespace AeadNoLeaksK10Fw

open Arm64 Arm64.Obj

/-! ## The CPU and the gate of an instruction

`Reach cpu p s Q`: from `s` the program `p` reaches a state satisfying `Q` by a v2 run
(`Arm64.V2.Steps Arm64.V2.isa cpu`). Every
instruction executed through `Reach.mk` carries a `Gate`: the CPU has every capability bit
`V2.baseReqs` demands and the instruction is not the `MIDR_EL1` read; then the v2 step is the v1
step. The gate of a concrete instruction is discharged by `decide +kernel` against the list of bits
`CpuHas bits cpu` the proof assumes (once per proof, not per instruction). -/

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
        exact absurd rfl (hg.2.1 rt)
      · rfl
    · rfl
  rw [← hx]
  exact V2.Step.exec hrun (fetchMem_of_v1' hf)

theorem V2steps_trans' {cpu : V2.Cpu} {p : Program} {a b c : State}
    (h1 : V2.Steps V2.isa cpu p a b) (h2 : V2.Steps V2.isa cpu p b c) : V2.Steps V2.isa cpu p a c := by
  induction h1 with
  | refl => exact h2
  | step h _ ih => exact V2.Steps.step h (ih h2)

theorem Reach.done {cpu : V2.Cpu} {p : Program} {s : State} {Q : State → Prop} (h : Q s) :
    Reach cpu p s Q :=
  ⟨s, V2.Steps.refl s, rfl, h⟩

theorem Reach.exec {cpu : V2.Cpu} {p : Program} {s : State} {Q : State → Prop} {i : Instr}
    (hrun : s.status = .Running) (hf : p.fetchMem s.mem s.pc = some i) (hg : Gate cpu i)
    (h : Reach cpu p (execInstWithSvc (evalSvc p.svc) i s) Q) : Reach cpu p s Q := by
  obtain ⟨sf, hst2, htr, hq⟩ := h
  exact ⟨sf, V2.Steps.step (v2_step_of_gate hrun hf hg) hst2,
    htr.trans (AeadNoLeaksK10Tr.trace_exec _ _ _ hg.2.2), hq⟩

theorem Reach.steps {cpu : V2.Cpu} {p : Program} {s s' : State} {Q : State → Prop}
    (h2 : V2.Steps V2.isa cpu p s s')
    (h : Reach cpu p s' Q) (htr' : s'.trace = s.trace) : Reach cpu p s Q := by
  obtain ⟨sf, hst2, htr, hq⟩ := h
  exact ⟨sf, V2steps_trans' h2 hst2, htr.trans htr', hq⟩

theorem Reach.mono {cpu : V2.Cpu} {p : Program} {s : State} {Q Q' : State → Prop}
    (h : Reach cpu p s Q) (hq : ∀ s, Q s → Q' s) : Reach cpu p s Q' := by
  obtain ⟨sf, hst2, htr, h⟩ := h; exact ⟨sf, hst2, htr, hq _ h⟩

theorem Reach.trans {cpu : V2.Cpu} {p : Program} {s : State} {M Q : State → Prop}
    (h : Reach cpu p s M) (hq : ∀ s, M s → Reach cpu p s Q) : Reach cpu p s Q := by
  obtain ⟨sf, hst2, htr, h⟩ := h; exact Reach.steps hst2 (hq _ h) htr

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

/-- Code loaded before stays loaded after any run. -/
theorem codeLoaded_steps {p : Program} {s s' : State} (h : Steps p s s') (hL : p.CodeLoaded s.mem) :
    p.CodeLoaded s'.mem := Arm64Facts.steps_codeLoaded_v2 h hL

theorem pc_add (b : BitVec 64) (k j : Nat) :
    b + BitVec.ofNat 64 k + BitVec.ofNat 64 j = b + BitVec.ofNat 64 (k + j) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-! ## Loops -/

end AeadNoLeaksK10Fw
end

section
-- module Solutions.ChachaPoly2KopenC.Err.Fw.Program
attribute [-simp] _root_.AeadNoLeaksK10Port.gread_write_ne _root_.AeadNoLeaksK10Port.gread_write_same _root_.AeadNoLeaksK10Port.vread_write_ne _root_.AeadNoLeaksK10Port.vread_write_same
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

namespace AeadNoLeaksK10Fw

open Arm64 Arm64.Obj ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem lib_text : bsslAeadLib.text = bsslAeadText := by
  unfold bsslAeadLib; rfl

theorem text_code : bsslAeadText.code = bsslAeadPlacedCode := by
  unfold bsslAeadText; rfl

theorem code_length : bsslAeadPlacedCode.length = 28888 := by decide +kernel

theorem text_length : bsslAeadLib.text.code.length = 28888 := by
  rw [lib_text, text_code, code_length]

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

end AeadNoLeaksK10Fw
end

section
-- module Solutions.ChachaPoly2KopenC.Err.Fw.Call
attribute [-simp] _root_.AeadNoLeaksK10Port.gread_write_ne _root_.AeadNoLeaksK10Port.gread_write_same _root_.AeadNoLeaksK10Port.vread_write_ne _root_.AeadNoLeaksK10Port.vread_write_same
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

namespace AeadNoLeaksK10Fw

variable {cpu : Arm64.V2.Cpu}

open Arm64 Arm64.Obj ChachaPolyBoringssl VerifiedLibraries.Musl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-! ## Judgments -/

theorem outcome_of_done {α : Type} {pl : Placement} {spec : Spec α} {x : α} {R : SepProp}
    {s0 sf : State} (h : Done pl spec x R s0 sf) : Outcome pl spec x R s0 sf :=
  Or.inl ⟨h.1, h.2.1, Satisfies.of_eq h.2.2 (by simp only [withData, Lent, sepConj_assoc])⟩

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
  obtain ⟨sf, hst, -, ho⟩ := h cpu env ex x R s0 ⟨hE, hpc, hrun,
    Satisfies.of_eq h2 (by simp only [sepConj_assoc]),
    by simpa [State.spAligned] using hal, hCL⟩ hw
  refine ⟨sf, hst, ?_⟩
  simpa only [Outcome, UserSpace.Spec.within, SubroutineOutcome] using ho

/-- `codeOk` from runs reaching a normal return. -/
theorem codeOk_of {α : Type} {entry : Placement → BitVec 64} {spec : V2.Cpu → LibEnv → Spec α}
    (h : ∀ (cpu : V2.Cpu) (env : LibEnv) (ex : String → Option (State → State)) (x : α) (R : SepProp)
      (s0 : State), EntryOk cpu env ex (entry env.pl) (spec cpu env) x R s0 →
        (s0.mem ⊨ UserSpace.within ((spec cpu env).pre x s0 ∗ Lent env.pl) ∗ R) →
        Reach cpu (P env.pl ex) s0 (Done env.pl (spec cpu env) x R s0)) :
    codeOk entry spec :=
  codeOk_of' fun cpu env ex x R s0 he hw =>
    Reach.mono (h cpu env ex x R s0 he hw) fun _ hd => outcome_of_done hd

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

/-! ## Hooks -/

end AeadNoLeaksK10Fw
end

section
-- module Solutions.ChachaPoly2KopenC.Err.Fw.PolyMath
attribute [-simp] _root_.AeadNoLeaksK10Port.gread_write_ne _root_.AeadNoLeaksK10Port.gread_write_same _root_.AeadNoLeaksK10Port.vread_write_ne _root_.AeadNoLeaksK10Port.vread_write_same
/-! # The Poly1305 block multiplication of `chacha20_poly1305_armv8.pl`, as arithmetic

The macro `poly_mul` (26 instructions, registers `x8`–`x14`, `r = x16 + 2^64 x17`) multiplies the
accumulator `h = x8 + 2^64 x9 + 2^128 x10` by `r` and partially reduces modulo `2^130 - 5`.
`polyMulOut h0 h1 h2 r0 r1` is the triple it leaves in `x8, x9, x10`, written instruction by
instruction with the semantics' own `AddWithCarry64`; `polyMulOut_spec` says that its value is
`h * r - (2^130 - 5) * H` for some `H` and its top limb is at most `4`, when `h2 ≤ 7` and
`r0, r1 < 2^60` (a clamped `r`). -/

set_option autoImplicit false

namespace AeadNoLeaksK10Fw

open Arm64

/-! ## Nat facts of the operations -/

theorem awc_toNat (x y : BitVec 64) (c : Bool) :
    (awc x y c).1.toNat = (x.toNat + y.toNat + c.toNat) % 2 ^ 64 ∧
    (awc x y c).2 = decide (2 ^ 64 ≤ x.toNat + y.toNat + c.toNat) := by
  have hx := x.isLt; have hy := y.isLt
  simp only [awc, AddWithCarry64]
  cases c <;> simp [BitVec.toNat_add, BitVec.msb_eq_decide, BitVec.toNat_setWidth] <;> omega

theorem mul_toNat (x y : BitVec 64) : (x * y).toNat = x.toNat * y.toNat % 2 ^ 64 := by
  rw [BitVec.toNat_mul]

theorem umulh_toNat (x y : BitVec 64) : (umulh x y).toNat = x.toNat * y.toNat / 2 ^ 64 := by
  have hx := x.isLt; have hy := y.isLt
  have hp : x.toNat * y.toNat < 2 ^ 128 := by
    calc x.toNat * y.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hx hy
      _ = 2 ^ 128 := by norm_num
  unfold umulh
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    BitVec.toNat_mul, BitVec.zeroExtend_eq_setWidth, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (a := x.toNat) (by omega), Nat.mod_eq_of_lt (a := y.toNat) (by omega),
    Nat.mod_eq_of_lt hp]
  apply Nat.mod_eq_of_lt
  rw [Nat.div_lt_iff_lt_mul (by norm_num)]
  calc x.toNat * y.toNat < 2 ^ 128 := hp
    _ = 2 ^ 64 * 2 ^ 64 := by norm_num

theorem extr64_toNat (n m : BitVec 64) :
    (extr64 n m 2).toNat = m.toNat / 4 + 2 ^ 62 * (n.toNat % 4) := by
  have hn := n.isLt; have hm := m.isLt
  unfold extr64
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    BitVec.toNat_append, Nat.shiftRight_eq_div_pow, Nat.reduceMod]
  rw [← Nat.shiftLeft_add_eq_or_of_lt hm, Nat.shiftLeft_eq]
  omega

theorem and3_toNat (x : BitVec 64) : (x &&& 3#64).toNat = x.toNat % 4 := by
  rw [BitVec.toNat_and, show (3#64).toNat = 2 ^ 2 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem andn3_toNat (x : BitVec 64) :
    (x &&& 0xfffffffffffffffc#64).toNat = x.toNat - x.toNat % 4 := by
  have h := and3_toNat x
  have hd : (x &&& 0xfffffffffffffffc#64) &&& (x &&& 3#64) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    interval_cases i <;> simp
  have ho : (x &&& 0xfffffffffffffffc#64) ||| (x &&& 3#64) = x := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
    interval_cases i <;> simp
  have e := BitVec.add_eq_or_of_and_eq_zero _ _ hd
  rw [ho] at e
  have := congrArg BitVec.toNat e
  rw [BitVec.toNat_add, h] at this
  have h1 : (x &&& 0xfffffffffffffffc#64).toNat ≤ x.toNat := by
    rw [BitVec.toNat_and]; exact Nat.and_le_left
  have hx := x.isLt
  have h4 : x.toNat % 4 ≤ x.toNat := Nat.mod_le _ _
  by_cases hc : (x &&& 0xfffffffffffffffc#64).toNat + x.toNat % 4 < 2 ^ 64
  · rw [Nat.mod_eq_of_lt hc] at this; omega
  · exfalso
    have hm : (x &&& 0xfffffffffffffffc#64).toNat % 4 = 0 := by
      rw [BitVec.toNat_and]
      have : (x.toNat &&& (0xfffffffffffffffc#64).toNat) % 2 ^ 2 = 0 := by
        rw [← Nat.and_two_pow_sub_one_eq_mod, Nat.and_assoc,
          show ((0xfffffffffffffffc#64).toNat &&& 2 ^ 2 - 1) = 0 by decide, Nat.and_zero]
      simpa using this
    omega

theorem lsr2_toNat (x : BitVec 64) : (x >>> 2).toNat = x.toNat / 4 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

end AeadNoLeaksK10Fw

namespace AeadNoLeaksK10Fw

/-! ## The arithmetic, with the products as atoms -/

/-- Stage 1: the four limbs `x11, x12, x13, x14` hold `h * r` exactly. -/
theorem polyMul_limbs (P00 P01 P10 P11 P20 P21 : Nat)
    (b00 : P00 < 2 ^ 124) (b10 : P10 < 2 ^ 124) (b01 : P01 < 2 ^ 124) (b11 : P11 < 2 ^ 124)
    (b20 : P20 ≤ 7 * 2 ^ 60) (b21 : P21 ≤ 7 * 2 ^ 60)
    (x11 x12 x13 x14 x12b c1 x13b x13c x14b x8 x12c c2 x14c x9 x14d c3 x10 x10b x13d c4 x14e : Nat)
    (e1 : x11 = P00 % 2 ^ 64) (e2 : x12 = P00 / 2 ^ 64) (e3 : x13 = P10 % 2 ^ 64)
    (e4 : x14 = P10 / 2 ^ 64)
    (e5 : x12b = (x12 + x13) % 2 ^ 64) (e5c : c1 = (x12 + x13) / 2 ^ 64)
    (e6 : x13b = P20 % 2 ^ 64) (e7 : x13c = (x13b + x14 + c1) % 2 ^ 64)
    (e8 : x14b = P01 % 2 ^ 64) (e9 : x8 = P01 / 2 ^ 64)
    (e10 : x12c = (x12b + x14b) % 2 ^ 64) (e10c : c2 = (x12b + x14b) / 2 ^ 64)
    (e11 : x14c = P11 % 2 ^ 64) (e12 : x9 = P11 / 2 ^ 64)
    (e13 : x14d = (x14c + x8 + c2) % 2 ^ 64) (e13c : c3 = (x14c + x8 + c2) / 2 ^ 64)
    (e14 : x10 = P21 % 2 ^ 64) (e15 : x10b = (x10 + x9 + c3) % 2 ^ 64)
    (e16 : x13d = (x13c + x14d) % 2 ^ 64) (e16c : c4 = (x13c + x14d) / 2 ^ 64)
    (e17 : x14e = (x10b + 0 + c4) % 2 ^ 64) :
    x11 + 2 ^ 64 * x12c + 2 ^ 128 * x13d + 2 ^ 192 * x14e =
      P00 + 2 ^ 64 * (P10 + P01) + 2 ^ 128 * (P20 + P11) + 2 ^ 192 * P21 := by
  subst e1 e2 e3 e4 e5 e5c e6 e7 e8 e9 e10 e10c e11 e12 e13 e13c e14 e15 e16 e16c e17
  omega

/-- Stage 2: the partial reduction. `D = x11 + 2^64 x12 + 2^128 x13 + 2^192 x14` becomes
`x8 + 2^64 x9 + 2^128 x10 = D - (2^130 - 5) H` with `H = D / 2^130`, and `x10 ≤ 4` when `D` is
small enough. -/
theorem polyMul_reduce (x11 x12 x13 x14 : Nat) (b11 : x11 < 2 ^ 64) (b12 : x12 < 2 ^ 64)
    (b13 : x13 < 2 ^ 64) (b14 : x14 < 2 ^ 63 + 2 ^ 62)
    (x10 x8 x13b x8b c5 x11b x9 x8c c6 x9b c7 x10b : Nat)
    (f1 : x10 = x13 % 4) (f2 : x8 = x13 - x13 % 4) (f3 : x13b = x13 / 4 + 2 ^ 62 * (x14 % 4))
    (f4 : x8b = (x8 + x11) % 2 ^ 64) (f4c : c5 = (x8 + x11) / 2 ^ 64)
    (f5 : x11b = x14 / 4) (f6 : x9 = (x14 + x11b + c5) % 2 ^ 64)
    (f7 : x8c = (x8b + x13b) % 2 ^ 64) (f7c : c6 = (x8b + x13b) / 2 ^ 64)
    (f8 : x9b = (x9 + x12 + c6) % 2 ^ 64) (f8c : c7 = (x9 + x12 + c6) / 2 ^ 64)
    (f9 : x10b = (x10 + 0 + c7) % 2 ^ 64) :
    x10b ≤ 4 ∧
    x8c + 2 ^ 64 * x9b + 2 ^ 128 * x10b + (2 ^ 130 - 5) * (x13 / 4 + 2 ^ 62 * x14) =
      x11 + 2 ^ 64 * x12 + 2 ^ 128 * x13 + 2 ^ 192 * x14 := by
  have q4 := Nat.div_add_mod (x8 + x11) (2 ^ 64)
  have q7 := Nat.div_add_mod (x8b + x13b) (2 ^ 64)
  have q8 := Nat.div_add_mod (x9 + x12 + c6) (2 ^ 64)
  have m4 : (x8 + x11) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by norm_num)
  have m7 : (x8b + x13b) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by norm_num)
  have m8 : (x9 + x12 + c6) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by norm_num)
  rw [← f4] at q4 m4; rw [← f4c] at q4
  rw [← f7] at q7 m7; rw [← f7c] at q7
  rw [← f8] at q8 m8; rw [← f8c] at q8
  have k13 := Nat.div_add_mod x13 4
  have k14 := Nat.div_add_mod x14 4
  have r13 : x13 % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have r14 : x14 % 4 < 4 := Nat.mod_lt _ (by norm_num)
  rw [← f5] at k14
  have c5b : c5 ≤ 1 := by omega
  have e9 : x9 = x14 + x11b + c5 := by rw [f6]; exact Nat.mod_eq_of_lt (by omega)
  have c6b : c6 ≤ 1 := by omega
  have c7b : c7 ≤ 1 := by omega
  have e10 : x10b = x10 + c7 := by rw [f9]; exact Nat.mod_eq_of_lt (by omega)
  subst f1 f2 f3
  constructor
  · omega
  · omega

end AeadNoLeaksK10Fw

namespace AeadNoLeaksK10Fw

theorem awc_fst (x y : BitVec 64) (c : Bool) :
    (awc x y c).1.toNat = (x.toNat + y.toNat + c.toNat) % 2 ^ 64 := (awc_toNat x y c).1

theorem awc_snd (x y : BitVec 64) (c : Bool) :
    (awc x y c).2.toNat = (x.toNat + y.toNat + c.toNat) / 2 ^ 64 := by
  rw [(awc_toNat x y c).2]
  have hx := x.isLt; have hy := y.isLt
  have hc : c.toNat ≤ 1 := Bool.toNat_le c
  by_cases h : 2 ^ 64 ≤ x.toNat + y.toNat + c.toNat
  · simp only [h, decide_true, Bool.toNat_true]; omega
  · simp only [h, decide_false, Bool.toNat_false]; omega

/-- `poly_mul` on `h = (h0, h1, h2)` with `h2 ≤ 7` and a clamped `r = (r0, r1)` (both halves below
`2^60`): the result `(x8, x9, x10)` has `x10 ≤ 4` and differs from `h * r` by a multiple of
`2^130 - 5`. -/
theorem polyMulRegs_spec (h0 h1 h2 r0 r1 : BitVec 64) (hh2 : h2.toNat ≤ 7) (hr0 : r0.toNat < 2 ^ 60)
    (hr1 : r1.toNat < 2 ^ 60) :
    (polyMulRegs h0 h1 h2 r0 r1).2.2.1.toNat ≤ 4 ∧ ∃ H : Nat,
      (polyMulRegs h0 h1 h2 r0 r1).1.toNat + 2 ^ 64 * (polyMulRegs h0 h1 h2 r0 r1).2.1.toNat +
        2 ^ 128 * (polyMulRegs h0 h1 h2 r0 r1).2.2.1.toNat + (2 ^ 130 - 5) * H =
      (h0.toNat + 2 ^ 64 * h1.toNat + 2 ^ 128 * h2.toNat) * (r0.toNat + 2 ^ 64 * r1.toNat) := by
  have b0 := h0.isLt; have b1 := h1.isLt
  have P00 : h0.toNat * r0.toNat < 2 ^ 124 :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_le_of_lt (Nat.le_of_lt b0) hr0 (by omega)) (by norm_num)
  have P10 : h1.toNat * r0.toNat < 2 ^ 124 :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_le_of_lt (Nat.le_of_lt b1) hr0 (by omega)) (by norm_num)
  have P01 : h0.toNat * r1.toNat < 2 ^ 124 :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_le_of_lt (Nat.le_of_lt b0) hr1 (by omega)) (by norm_num)
  have P11 : h1.toNat * r1.toNat < 2 ^ 124 :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_le_of_lt (Nat.le_of_lt b1) hr1 (by omega)) (by norm_num)
  have P20 : h2.toNat * r0.toNat ≤ 7 * 2 ^ 60 := Nat.mul_le_mul hh2 (Nat.le_of_lt hr0)
  have P21 : h2.toNat * r1.toNat ≤ 7 * 2 ^ 60 := Nat.mul_le_mul hh2 (Nat.le_of_lt hr1)
  have p20 : (h2 * r0).toNat = h2.toNat * r0.toNat := by
    rw [mul_toNat]; exact Nat.mod_eq_of_lt (by omega)
  have p21 : (h2 * r1).toNat = h2.toNat * r1.toNat := by
    rw [mul_toNat]; exact Nat.mod_eq_of_lt (by omega)
  simp only [polyMulRegs]
  generalize ha1 : awc (umulh h0 r0) (h1 * r0) false = a1
  generalize ha2 : awc a1.1 (h0 * r1) false = a2
  generalize ha3 : awc (h1 * r1) (umulh h0 r1) a2.2 = a3
  generalize ha4 : awc (awc (h2 * r0) (umulh h1 r0) a1.2).1 a3.1 false = a4
  generalize hx14 : (awc (awc (h2 * r1) (umulh h1 r1) a3.2).1 0#64 a4.2).1 = x14
  generalize ha5 : awc (a4.1 &&& 0xfffffffffffffffc#64) (h0 * r0) false = a5
  generalize ha6 : awc a5.1 (extr64 x14 a4.1 2) false = a6
  generalize ha7 : awc (awc x14 (x14 >>> 2) a5.2).1 a2.1 a6.2 = a7
  -- stage 1
  have L := polyMul_limbs (h0.toNat * r0.toNat) (h0.toNat * r1.toNat) (h1.toNat * r0.toNat)
    (h1.toNat * r1.toNat) (h2.toNat * r0.toNat) (h2.toNat * r1.toNat) P00 P10 P01 P11 P20 P21
    (h0 * r0).toNat (umulh h0 r0).toNat (h1 * r0).toNat (umulh h1 r0).toNat a1.1.toNat a1.2.toNat
    (h2 * r0).toNat (awc (h2 * r0) (umulh h1 r0) a1.2).1.toNat (h0 * r1).toNat (umulh h0 r1).toNat
    a2.1.toNat a2.2.toNat (h1 * r1).toNat (umulh h1 r1).toNat a3.1.toNat a3.2.toNat
    (h2 * r1).toNat (awc (h2 * r1) (umulh h1 r1) a3.2).1.toNat a4.1.toNat a4.2.toNat x14.toNat
    (mul_toNat _ _) (umulh_toNat _ _) (mul_toNat _ _) (umulh_toNat _ _)
    (by rw [← ha1, awc_fst]; simp) (by rw [← ha1, awc_snd]; simp)
    (by rw [p20]; exact (Nat.mod_eq_of_lt (by omega)).symm) (awc_fst _ _ _)
    (mul_toNat _ _) (umulh_toNat _ _)
    (by rw [← ha2, awc_fst]; simp) (by rw [← ha2, awc_snd]; simp)
    (mul_toNat _ _) (umulh_toNat _ _)
    (by rw [← ha3, awc_fst]) (by rw [← ha3, awc_snd])
    (by rw [p21]; exact (Nat.mod_eq_of_lt (by omega)).symm) (awc_fst _ _ _)
    (by rw [← ha4, awc_fst]; simp) (by rw [← ha4, awc_snd]; simp)
    (by rw [← hx14, awc_fst]; simp)
  -- stage 2
  have b14 : x14.toNat < 2 ^ 63 + 2 ^ 62 := by omega
  have R := polyMul_reduce (h0 * r0).toNat a2.1.toNat a4.1.toNat x14.toNat (BitVec.isLt _)
    (BitVec.isLt _) (BitVec.isLt _) b14
    (a4.1 &&& 3#64).toNat (a4.1 &&& 0xfffffffffffffffc#64).toNat (extr64 x14 a4.1 2).toNat
    a5.1.toNat a5.2.toNat (x14 >>> 2).toNat (awc x14 (x14 >>> 2) a5.2).1.toNat a6.1.toNat a6.2.toNat
    a7.1.toNat a7.2.toNat (awc (a4.1 &&& 3#64) 0#64 a7.2).1.toNat
    (and3_toNat _) (andn3_toNat _) (extr64_toNat _ _)
    (by rw [← ha5, awc_fst]; simp) (by rw [← ha5, awc_snd]; simp)
    (lsr2_toNat _) (awc_fst _ _ _)
    (by rw [← ha6, awc_fst]; simp) (by rw [← ha6, awc_snd]; simp)
    (by rw [← ha7, awc_fst]) (by rw [← ha7, awc_snd])
    (by rw [awc_fst]; simp)
  refine ⟨R.1, a4.1.toNat / 4 + 2 ^ 62 * x14.toNat, ?_⟩
  rw [R.2, L]
  ring

end AeadNoLeaksK10Fw
end

section
-- module Solutions.ChachaPoly2KopenC.Err.Fw.Vec
attribute [-simp] _root_.AeadNoLeaksK10Port.gread_write_ne _root_.AeadNoLeaksK10Port.gread_write_same _root_.AeadNoLeaksK10Port.vread_write_ne _root_.AeadNoLeaksK10Port.vread_write_same
/-! # One lemma per vector instruction shape, on abstract states `mkS`

Vector results are stated through `lo`, `hi` (the 64-bit halves), `pm` (the 64 × 64 carry-less
product) and `rev64`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK10Fw

open Arm64 Arm64.Obj

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

/-! ## Loads and stores of vector registers

`LD1`/`ST1` of 1–4 `Q` registers, without and with post-increment by the transfer size
(`rm = 31`), and `LDR`/`STR`/`LDP`/`STP` of `Q` registers. -/

theorem ex_ldpd_sp (a b : BitVec 5) (off : BitVec 64) (hal : (sp &&& 0b1111#64) = 0#64)
    (h1 : m.canRead (sp + off) 8 = true) (h2 : m.canRead (sp + off + 8#64) 8 = true) :
    execInstWithSvc svc (.ldpSimd .D64 a b (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m
        (upd (upd v a ((m.read64 (sp + off)).zeroExtend 128)) b
          ((m.read64 (sp + off + 8#64)).zeroExtend 128)) := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, AddrMode.baseReg,
    Memory.readSimdSized, hal, h1, h2]

end exec

end AeadNoLeaksK10Fw
end

section
-- module Solutions.ChachaPoly2KopenC.Fw.PolyStep
attribute [-instance] _root_.AeadNoLeaksK10Kern.T.decEqFlags _root_.AeadNoLeaksK10Kern.T.decEqSnapO
attribute [-simp] _root_.AeadNoLeaksK10Port.gread_write_ne _root_.AeadNoLeaksK10Port.gread_write_same _root_.AeadNoLeaksK10Port.vread_write_ne _root_.AeadNoLeaksK10Port.vread_write_same
/-! # `poly_mul` as one step of a run

The 26 instructions of the `poly_mul` macro of `chacha20_poly1305_armv8.pl` (`polyMulWords`;
`mul`/`umulh`/`adds`/`adcs`/`adc`/`and`/`extr`/`lsr` on `x8`–`x14`, `r` in `x16`, `x17`), wherever
they are fetched (`hf`), take the registers `r` to `polyMulR r`: `x8, x9, x10` the reduced product
(`polyMulRegs`, whose arithmetic is `polyMulRegs_spec`), `x11`–`x14` scratch, every other register
unchanged (`polyMulR_other`). `reach_polyMul` is the step; `polyMul_acc` the value it leaves. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK10Fw

open Arm64

/-- What `poly_mul` leaves: `x10 ≤ 4` and `acc' ≡ acc * r (mod 2^130 - 5)`. -/
theorem polyMul_acc {r r' : BitVec 5 → BitVec 64} (ho : PolyMulOut r r') (h10 : (r 10#5).toNat ≤ 7)
    (h16 : (r 16#5).toNat < 2 ^ 60) (h17 : (r 17#5).toNat < 2 ^ 60) :
    (r' 10#5).toNat ≤ 4 ∧ ∃ H : Nat, accR r' + (2 ^ 130 - 5) * H = accR r * keyR r := by
  obtain ⟨h1, H, h2⟩ := polyMulRegs_spec (r 8#5) (r 9#5) (r 10#5) (r 16#5) (r 17#5) h10 h16 h17
  obtain ⟨e8, e9, e10, -⟩ := ho
  refine ⟨by rw [e10]; exact h1, H, ?_⟩
  unfold accR keyR
  rw [e8, e9, e10]
  exact h2

/-! ## Instruction lemmas -/

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_mul (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.dataProc3 .W64 .MADD (.gpr d) (.gpr n) (.gpr k) .xzr)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n * r k)) sp ps m v := by
  simp [execInstWithSvc, State.readReg, State.writeReg, hd, hn, hk]

theorem ex_umulh (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.dataProc3 .W64 .UMULH (.gpr d) (.gpr n) (.gpr k) .xzr)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (umulh (r n) (r k))) sp ps m v := by
  simp [execInstWithSvc, State.readReg, State.writeReg, umulh, hd, hn, hk]

theorem ex_adds (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .ADDS (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (awc (r n) (r k) false).1) sp
        (AddWithCarry64 (r n) (r k) false).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64, awc, hd, hn, hk]

theorem ex_adcs (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubCarry .W64 .ADDS (.gpr d) (.gpr n) (.gpr k))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (awc (r n) (r k) ps.c).1) sp
        (AddWithCarry64 (r n) (r k) ps.c).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc, hd, hn, hk]

theorem ex_adc (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubCarry .W64 .ADD (.gpr d) (.gpr n) (.gpr k))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (awc (r n) (r k) ps.c).1) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc, hd, hn, hk]

theorem ex_adc_xzr (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.addSubCarry .W64 .ADD (.gpr d) (.gpr n) .xzr)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (awc (r n) 0#64 ps.c).1) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc, hd, hn]

theorem ex_extr2 (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.extr .W64 (.gpr d) (.gpr n) (.gpr k) 2) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (extr64 (r n) (r k) 2)) sp ps m v := by
  rw [ex_extr d n k hd hn hk]; rfl

theorem ex_lsr2 (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.bitfield .W64 .UBFM (.gpr d) (.gpr n) 2 63) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n >>> 2)) sp ps m v := by
  rw [ex_bitfield .UBFM d n hd hn 2 63]
  rfl

theorem ex_mul_v (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    {x y : BitVec 64} (hx : r n = x) (hy : r k = y) :
    execInstWithSvc svc (.dataProc3 .W64 .MADD (.gpr d) (.gpr n) (.gpr k) .xzr)
        (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) (upd r d (x * y)) sp ps m v := by
  rw [ex_mul d n k hd hn hk, hx, hy]

theorem ex_umulh_v (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    {x y : BitVec 64} (hx : r n = x) (hy : r k = y) :
    execInstWithSvc svc (.dataProc3 .W64 .UMULH (.gpr d) (.gpr n) (.gpr k) .xzr)
        (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) (upd r d (umulh x y)) sp ps m v := by
  rw [ex_umulh d n k hd hn hk, hx, hy]

theorem ex_adds_v (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    {x y : BitVec 64} (hx : r n = x) (hy : r k = y) :
    execInstWithSvc svc (.addSubShift .W64 .ADDS (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (awc x y false).1) sp (AddWithCarry64 x y false).2 m v := by
  rw [ex_adds d n k hd hn hk, hx, hy]

theorem ex_adcs_v (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    {x y : BitVec 64} {c : Bool} (hx : r n = x) (hy : r k = y) (hc : ps.c = c) :
    execInstWithSvc svc (.addSubCarry .W64 .ADDS (.gpr d) (.gpr n) (.gpr k))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (awc x y c).1) sp (AddWithCarry64 x y c).2 m v := by
  rw [ex_adcs d n k hd hn hk, hx, hy, hc]

theorem ex_adc_v (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    {x y : BitVec 64} {c : Bool} (hx : r n = x) (hy : r k = y) (hc : ps.c = c) :
    execInstWithSvc svc (.addSubCarry .W64 .ADD (.gpr d) (.gpr n) (.gpr k))
        (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) (upd r d (awc x y c).1) sp ps m v := by
  rw [ex_adc d n k hd hn hk, hx, hy, hc]

theorem ex_adc_xzr_v (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5)
    {x : BitVec 64} {c : Bool} (hx : r n = x) (hc : ps.c = c) :
    execInstWithSvc svc (.addSubCarry .W64 .ADD (.gpr d) (.gpr n) .xzr)
        (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) (upd r d (awc x 0#64 c).1) sp ps m v := by
  rw [ex_adc_xzr d n hd hn, hx, hc]

theorem ex_and_v (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (mask : BitVec 64)
    {x : BitVec 64} (hx : r n = x) :
    execInstWithSvc svc (.logicalImm .W64 .AND (.gpr d) (.gpr n) mask) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (x &&& mask)) sp ps m v := by
  rw [ex_and_imm d n hd hn mask, hx]

theorem ex_extr2_v (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    {x y : BitVec 64} (hx : r n = x) (hy : r k = y) :
    execInstWithSvc svc (.extr .W64 (.gpr d) (.gpr n) (.gpr k) 2) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (extr64 x y 2)) sp ps m v := by
  rw [ex_extr2 d n k hd hn hk, hx, hy]

theorem ex_lsr2_v (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) {x : BitVec 64} (hx : r n = x) :
    execInstWithSvc svc (.bitfield .W64 .UBFM (.gpr d) (.gpr n) 2 63) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (x >>> 2)) sp ps m v := by
  rw [ex_lsr2 d n hd hn, hx]

end exec

/-! ## The step -/

theorem pc4k (pc : BitVec 64) (k : Nat) :
    pc + BitVec.ofNat 64 (4 * k) + 4#64 = pc + BitVec.ofNat 64 (4 * (k + 1)) := by
  rw [BitVec.add_assoc, show 4 * (k + 1) = 4 * k + 4 by omega, BitVec.ofNat_add]

section run
variable {cpu : V2.Cpu} {p : Program} {s0 : State} {pc : BitVec 64} {sp : BitVec 64}
  {m : Memory} {v : BitVec 5 → BitVec 128}

theorem pm_go (hrun : s0.status = .Running)
    (hf : ∀ k, k < 26 → p.fetchMem m (pc + BitVec.ofNat 64 (4 * k)) = (polyMulWords[k]?).bind decode)
    {k : Nat} (hk : k < 26) {r : BitVec 5 → BitVec 64} {ps : PState} {Q : State → Prop}
    (ins : Instr) (hd : (polyMulWords[k]?).bind decode = some ins) {s' : State}
    (he : execInstWithSvc (evalSvc p.svc) ins (mkS s0 (pc + BitVec.ofNat 64 (4 * k)) r sp ps m v) = s')
    (h : Reach cpu p s' Q)
    (hg : Gate cpu ins := by
      exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [Arm64.V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu p (mkS s0 (pc + BitVec.ofNat 64 (4 * k)) r sp ps m v) Q :=
  Reach.step hrun ((hf k hk).trans hd) he h hg

/-- `poly_mul`, fetched at `pc`, takes `r` to registers `r'` with `PolyMulOut r r'` and leaves at
`pc + 104`. -/
theorem reach_polyMul (hrun : s0.status = .Running)
    (hf : ∀ k, k < 26 → p.fetchMem m (pc + BitVec.ofNat 64 (4 * k)) = (polyMulWords[k]?).bind decode)
    (r : BitVec 5 → BitVec 64) (ps : PState) {Q : State → Prop}
    (hQ : ∀ r' ps', PolyMulOut r r' → Q (mkS s0 (pc + 104#64) r' sp ps' m v)) :
    Reach cpu p (mkS s0 pc r sp ps m v) Q := by
  have e0 : pc = pc + BitVec.ofNat 64 (4 * 0) := by simp
  rw [e0]
  generalize h0e : r 8#5 = h0
  generalize h1e : r 9#5 = h1
  generalize h2e : r 10#5 = h2
  generalize r0e : r 16#5 = r0
  generalize r1e : r 17#5 = r1
  obtain ⟨T0, hT0⟩ : ∃ t, h0 * r0 = t := ⟨_, rfl⟩
  obtain ⟨T1, hT1⟩ : ∃ t, umulh h0 r0 = t := ⟨_, rfl⟩
  obtain ⟨T2, hT2⟩ : ∃ t, h1 * r0 = t := ⟨_, rfl⟩
  obtain ⟨T3, hT3⟩ : ∃ t, umulh h1 r0 = t := ⟨_, rfl⟩
  obtain ⟨A1, hA1⟩ : ∃ t, awc T1 T2 false = t := ⟨_, rfl⟩
  obtain ⟨T4, hT4⟩ : ∃ t, h2 * r0 = t := ⟨_, rfl⟩
  obtain ⟨T5, hT5⟩ : ∃ t, (awc T4 T3 A1.2).1 = t := ⟨_, rfl⟩
  obtain ⟨T6, hT6⟩ : ∃ t, h0 * r1 = t := ⟨_, rfl⟩
  obtain ⟨T7, hT7⟩ : ∃ t, umulh h0 r1 = t := ⟨_, rfl⟩
  obtain ⟨A2, hA2⟩ : ∃ t, awc A1.1 T6 false = t := ⟨_, rfl⟩
  obtain ⟨T8, hT8⟩ : ∃ t, h1 * r1 = t := ⟨_, rfl⟩
  obtain ⟨T9, hT9⟩ : ∃ t, umulh h1 r1 = t := ⟨_, rfl⟩
  obtain ⟨A3, hA3⟩ : ∃ t, awc T8 T7 A2.2 = t := ⟨_, rfl⟩
  obtain ⟨T10, hT10⟩ : ∃ t, h2 * r1 = t := ⟨_, rfl⟩
  obtain ⟨T11, hT11⟩ : ∃ t, (awc T10 T9 A3.2).1 = t := ⟨_, rfl⟩
  obtain ⟨A4, hA4⟩ : ∃ t, awc T5 A3.1 false = t := ⟨_, rfl⟩
  obtain ⟨T12, hT12⟩ : ∃ t, (awc T11 0#64 A4.2).1 = t := ⟨_, rfl⟩
  obtain ⟨T13, hT13⟩ : ∃ t, A4.1 &&& 3#64 = t := ⟨_, rfl⟩
  obtain ⟨T14, hT14⟩ : ∃ t, A4.1 &&& 0xfffffffffffffffc#64 = t := ⟨_, rfl⟩
  obtain ⟨T15, hT15⟩ : ∃ t, extr64 T12 A4.1 2 = t := ⟨_, rfl⟩
  obtain ⟨A5, hA5⟩ : ∃ t, awc T14 T0 false = t := ⟨_, rfl⟩
  obtain ⟨T16, hT16⟩ : ∃ t, T12 >>> 2 = t := ⟨_, rfl⟩
  obtain ⟨T17, hT17⟩ : ∃ t, (awc T12 T16 A5.2).1 = t := ⟨_, rfl⟩
  obtain ⟨A6, hA6⟩ : ∃ t, awc A5.1 T15 false = t := ⟨_, rfl⟩
  obtain ⟨A7, hA7⟩ : ∃ t, awc T17 A2.1 A6.2 = t := ⟨_, rfl⟩
  obtain ⟨T18, hT18⟩ : ∃ t, (awc T13 0#64 A7.2).1 = t := ⟨_, rfl⟩
  have fc : ∀ (x y : BitVec 64) (c : Bool) (A : BitVec 64 × Bool), awc x y c = A →
      (AddWithCarry64 x y c).2.c = A.2 := by
    intro x y c A h; rw [← h]; rfl
  have f1 : ∀ (x y : BitVec 64) (c : Bool) (A : BitVec 64 × Bool), awc x y c = A →
      (awc x y c).1 = A.1 := by
    intro x y c A h; rw [h]
  refine pm_go hrun hf (k := 0) (by omega) _ (by decide)
    (ex_mul_v 11#5 8#5 16#5 (by decide) (by decide) (by decide) (x := h0) (y := r0) (by simp [upd_apply, h0e]) (by simp [upd_apply, r0e])) ?_
  rw [pc4k, hT0]
  refine pm_go hrun hf (k := 1) (by omega) _ (by decide)
    (ex_umulh_v 12#5 8#5 16#5 (by decide) (by decide) (by decide) (x := h0) (y := r0) (by simp [upd_apply, h0e]) (by simp [upd_apply, r0e])) ?_
  rw [pc4k, hT1]
  refine pm_go hrun hf (k := 2) (by omega) _ (by decide)
    (ex_mul_v 13#5 9#5 16#5 (by decide) (by decide) (by decide) (x := h1) (y := r0) (by simp [upd_apply, h1e]) (by simp [upd_apply, r0e])) ?_
  rw [pc4k, hT2]
  refine pm_go hrun hf (k := 3) (by omega) _ (by decide)
    (ex_umulh_v 14#5 9#5 16#5 (by decide) (by decide) (by decide) (x := h1) (y := r0) (by simp [upd_apply, h1e]) (by simp [upd_apply, r0e])) ?_
  rw [pc4k, hT3]
  refine pm_go hrun hf (k := 4) (by omega) _ (by decide)
    (ex_adds_v 12#5 12#5 13#5 (by decide) (by decide) (by decide) (x := T1) (y := T2) (by simp [upd_apply]) (by simp [upd_apply])) ?_
  rw [pc4k, hA1]
  refine pm_go hrun hf (k := 5) (by omega) _ (by decide)
    (ex_mul_v 13#5 10#5 16#5 (by decide) (by decide) (by decide) (x := h2) (y := r0) (by simp [upd_apply, h2e]) (by simp [upd_apply, r0e])) ?_
  rw [pc4k, hT4]
  refine pm_go hrun hf (k := 6) (by omega) _ (by decide)
    (ex_adc_v 13#5 13#5 14#5 (by decide) (by decide) (by decide) (x := T4) (y := T3) (c := A1.2) (by simp [upd_apply]) (by simp [upd_apply]) (fc _ _ _ _ hA1)) ?_
  rw [pc4k, hT5]
  refine pm_go hrun hf (k := 7) (by omega) _ (by decide)
    (ex_mul_v 14#5 8#5 17#5 (by decide) (by decide) (by decide) (x := h0) (y := r1) (by simp [upd_apply, h0e]) (by simp [upd_apply, r1e])) ?_
  rw [pc4k, hT6]
  refine pm_go hrun hf (k := 8) (by omega) _ (by decide)
    (ex_umulh_v 8#5 8#5 17#5 (by decide) (by decide) (by decide) (x := h0) (y := r1) (by simp [upd_apply, h0e]) (by simp [upd_apply, r1e])) ?_
  rw [pc4k, hT7]
  refine pm_go hrun hf (k := 9) (by omega) _ (by decide)
    (ex_adds_v 12#5 12#5 14#5 (by decide) (by decide) (by decide) (x := A1.1) (y := T6) (by simp [upd_apply]) (by simp [upd_apply])) ?_
  rw [pc4k, hA2]
  refine pm_go hrun hf (k := 10) (by omega) _ (by decide)
    (ex_mul_v 14#5 9#5 17#5 (by decide) (by decide) (by decide) (x := h1) (y := r1) (by simp [upd_apply, h1e]) (by simp [upd_apply, r1e])) ?_
  rw [pc4k, hT8]
  refine pm_go hrun hf (k := 11) (by omega) _ (by decide)
    (ex_umulh_v 9#5 9#5 17#5 (by decide) (by decide) (by decide) (x := h1) (y := r1) (by simp [upd_apply, h1e]) (by simp [upd_apply, r1e])) ?_
  rw [pc4k, hT9]
  refine pm_go hrun hf (k := 12) (by omega) _ (by decide)
    (ex_adcs_v 14#5 14#5 8#5 (by decide) (by decide) (by decide) (x := T8) (y := T7) (c := A2.2) (by simp [upd_apply]) (by simp [upd_apply]) (fc _ _ _ _ hA2)) ?_
  rw [pc4k, hA3]
  refine pm_go hrun hf (k := 13) (by omega) _ (by decide)
    (ex_mul_v 10#5 10#5 17#5 (by decide) (by decide) (by decide) (x := h2) (y := r1) (by simp [upd_apply, h2e]) (by simp [upd_apply, r1e])) ?_
  rw [pc4k, hT10]
  refine pm_go hrun hf (k := 14) (by omega) _ (by decide)
    (ex_adc_v 10#5 10#5 9#5 (by decide) (by decide) (by decide) (x := T10) (y := T9) (c := A3.2) (by simp [upd_apply]) (by simp [upd_apply]) (fc _ _ _ _ hA3)) ?_
  rw [pc4k, hT11]
  refine pm_go hrun hf (k := 15) (by omega) _ (by decide)
    (ex_adds_v 13#5 13#5 14#5 (by decide) (by decide) (by decide) (x := T5) (y := A3.1) (by simp [upd_apply]) (by simp [upd_apply])) ?_
  rw [pc4k, hA4]
  refine pm_go hrun hf (k := 16) (by omega) _ (by decide)
    (ex_adc_xzr_v 14#5 10#5 (by decide) (by decide) (x := T11) (c := A4.2) (by simp [upd_apply]) (fc _ _ _ _ hA4)) ?_
  rw [pc4k, hT12]
  refine pm_go hrun hf (k := 17) (by omega) _ (by decide)
    (ex_and_v 10#5 13#5 (by decide) (by decide) 3#64 (x := A4.1) (by simp [upd_apply])) ?_
  rw [pc4k, hT13]
  refine pm_go hrun hf (k := 18) (by omega) _ (by decide)
    (ex_and_v 8#5 13#5 (by decide) (by decide) 0xfffffffffffffffc#64 (x := A4.1) (by simp [upd_apply])) ?_
  rw [pc4k, hT14]
  refine pm_go hrun hf (k := 19) (by omega) _ (by decide)
    (ex_extr2_v 13#5 14#5 13#5 (by decide) (by decide) (by decide) (x := T12) (y := A4.1) (by simp [upd_apply]) (by simp [upd_apply])) ?_
  rw [pc4k, hT15]
  refine pm_go hrun hf (k := 20) (by omega) _ (by decide)
    (ex_adds_v 8#5 8#5 11#5 (by decide) (by decide) (by decide) (x := T14) (y := T0) (by simp [upd_apply]) (by simp [upd_apply])) ?_
  rw [pc4k, hA5]
  refine pm_go hrun hf (k := 21) (by omega) _ (by decide)
    (ex_lsr2_v 11#5 14#5 (by decide) (by decide) (x := T12) (by simp [upd_apply])) ?_
  rw [pc4k, hT16]
  refine pm_go hrun hf (k := 22) (by omega) _ (by decide)
    (ex_adc_v 9#5 14#5 11#5 (by decide) (by decide) (by decide) (x := T12) (y := T16) (c := A5.2) (by simp [upd_apply]) (by simp [upd_apply]) (fc _ _ _ _ hA5)) ?_
  rw [pc4k, hT17]
  refine pm_go hrun hf (k := 23) (by omega) _ (by decide)
    (ex_adds_v 8#5 8#5 13#5 (by decide) (by decide) (by decide) (x := A5.1) (y := T15) (by simp [upd_apply]) (by simp [upd_apply])) ?_
  rw [pc4k, hA6]
  refine pm_go hrun hf (k := 24) (by omega) _ (by decide)
    (ex_adcs_v 9#5 9#5 12#5 (by decide) (by decide) (by decide) (x := T17) (y := A2.1) (c := A6.2) (by simp [upd_apply]) (by simp [upd_apply]) (fc _ _ _ _ hA6)) ?_
  rw [pc4k, hA7]
  refine pm_go hrun hf (k := 25) (by omega) _ (by decide)
    (ex_adc_xzr_v 10#5 10#5 (by decide) (by decide) (x := T13) (c := A7.2) (by simp [upd_apply]) (fc _ _ _ _ hA7)) ?_
  rw [pc4k, hT18]
  refine Reach.done ?_
  have epc : pc + BitVec.ofNat 64 (4 * (25 + 1)) = pc + 104#64 := rfl
  rw [epc]
  refine hQ _ _ ⟨?_, ?_, ?_, ?_⟩
  · rw [h0e, h1e, h2e, r0e, r1e]
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false, polyMulRegs]
    subst hA6 hA5 hT15 hT14 hT12 hA4 hT11 hT10 hA3 hT9 hT8 hA2 hT7 hT6 hT5 hT4 hA1 hT3 hT2 hT1 hT0
    rfl
  · rw [h0e, h1e, h2e, r0e, r1e]
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false, polyMulRegs]
    subst hA7 hT17 hA6 hT16 hA5 hT15 hT14 hT12 hA4 hT11 hT10 hA3 hT9 hT8 hA2 hT7 hT6 hT5 hT4 hA1 hT3 hT2 hT1 hT0
    rfl
  · rw [h0e, h1e, h2e, r0e, r1e]
    simp only [upd_apply, BitVec.reduceEq, if_true, if_false, polyMulRegs]
    subst hT18 hA7 hT17 hA6 hT16 hA5 hT15 hT14 hT13 hT12 hA4 hT11 hT10 hA3 hT9 hT8 hA2 hT7 hT6 hT5 hT4 hA1 hT3 hT2 hT1 hT0
    rfl
  · intro i hi
    have : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat ≤ 14 → i ≠ k := by
      rintro k h1 h2 rfl; omega
    simp only [upd_apply, if_neg (this 8#5 (by decide) (by decide)),
      if_neg (this 9#5 (by decide) (by decide)), if_neg (this 10#5 (by decide) (by decide)),
      if_neg (this 11#5 (by decide) (by decide)), if_neg (this 12#5 (by decide) (by decide)),
      if_neg (this 13#5 (by decide) (by decide)), if_neg (this 14#5 (by decide) (by decide))]

end run

end AeadNoLeaksK10Fw
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Kern.Run
attribute [-simp] _root_.AeadNoLeaksK10Port.gread_write_ne _root_.AeadNoLeaksK10Port.gread_write_same _root_.AeadNoLeaksK10Port.vread_write_ne _root_.AeadNoLeaksK10Port.vread_write_same
/-! # A block executor

`eff i s` is the effect of the instruction `i` when its memory accesses are permitted (`Ok i s`).
`chain` runs a list of instructions by evaluation. -/

set_option autoImplicit false

namespace AeadNoLeaksK10Kern

open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem gate_of_ok {cpu : V2.Cpu} (hcpu : CpuHas kbits cpu) {is : List Instr}
    (h : gateOk is = true) : ∀ i ∈ is, Gate cpu i := by
  intro i hi
  simp only [gateOk, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h i hi
  refine Gate.of_has hcpu (fun b hb => ?_) (fun rt hrt => ?_)
  · simpa using h1 b hb
  · subst hrt; simp [noMidr] at h2

/-! ## `Good` per instruction shape -/

theorem good_pure {i : Instr}
    (h : ∀ (svc : State → State) (s : State),
      execInstWithSvc svc i s = eff i s ∧ (eff i s).status = s.status ∧ (eff i s).pc = s.pc + 4#64) :
    Good i := fun svc s _ => h svc s

theorem good_nil : ∀ i ∈ ([] : List Instr), Good i := fun _ h => absurd h (List.not_mem_nil)

theorem good_cons {a : Instr} {l : List Instr} (h : Good a) (t : ∀ i ∈ l, Good i) :
    ∀ i ∈ a :: l, Good i := List.forall_mem_cons.mpr ⟨h, t⟩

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

theorem good_ldpx (a b : Reg) (addr : AddrMode) : Good (.ldp .W64 false a b addr) := by
  intro svc s ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩
  · simp [execInstWithSvc, eff, h1, h2, h3, wbk, Memory.readSized, State.writeReg] <;> rfl
  · simp only [eff, State.advancePC, writeReg64_status, wbk_status]
  · simp only [eff, State.advancePC, writeReg64_pc, wbk_pc]

theorem good_stpx (a b : Reg) (addr : AddrMode) : Good (.stp .W64 a b addr) := by
  intro svc s ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩
  · simp [execInstWithSvc, eff, h1, h2, h3, wbk, Memory.writeSized] <;> rfl
  · show (wbk (s.setMem _) _).status = _; rw [wbk_status]; rfl
  · show (wbk (s.setMem _) _).pc + 4#64 = _; rw [wbk_pc]; rfl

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

/-- A block: the words `W` at offset `F` of the text decode to `is`, and none is relocated. -/
theorem fetch_block {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) {F : Nat} {W : List (BitVec 32)} (S : Slice F W)
    {is : List Instr} (hd : W.map decode = is.map some) (hF : F % 4 = 0)
    (hlen : F + 4 * W.length ≤ 28888)
    (hrel : (bsslAeadText.relocs.all fun r =>
      decide (r.off < F ∨ F + 4 * W.length ≤ r.off)) = true) :
    ∀ (m : Memory) (k : Nat) (h : k < is.length), (P pl ex).CodeLoaded m →
      (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 F + BitVec.ofNat 64 (4 * k)) = some is[k] := by
  intro m k hk hCL
  have hl : W.length = is.length := by simpa using congrArg List.length hd
  have hkW : k < W.length := by omega
  have hdk : decode W[k] = some is[k] := by
    have := congrArg (fun l => l[k]?) hd
    simpa [List.getElem?_map, hkW, hk] using this
  have hb : F + 4 * k + 4 ≤ 28888 := by omega
  have h1 : F ≤ F + 4 * k := by omega
  have h2 : F + 4 * k < F + 4 * W.length := by omega
  have hn : bsslAeadText.relocAt? (F + 4 * k) = none :=
    relocAt_none_of_range (len := 4 * W.length) hrel h1 h2
  rw [pc_add]
  exact fetch_slice hP hCL S k (F + 4 * k) (List.getElem?_eq_getElem hkW) ⟨rfl, by omega, hb⟩ hn hdk


/-! ## Permissions survive stores -/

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

theorem mono_write128 (m : Memory) (x : BitVec 64) (v : BitVec 128) : Mono m (m.write128 x v) :=
  Mono.trans (mono_write64 m x _) (mono_write64 _ _ _)

/-! ## Blocks with base registers

A block's memory accesses are addressed from base registers (or `sp`) that change only by the
post-increments of the accesses themselves. `Sim` collects the accesses relative to the entry
state. -/

theorem Sim.nil (B : List (BitVec 5)) (d : BitVec 5 → Nat) : Sim B [] d d [] := ⟨rfl, rfl⟩

theorem Sim.cons {B : List (BitVec 5)} {i : Instr} {is : List Instr} {d d1 d' : BitVec 5 → Nat}
    {a1 a2 : List Acc} (h : One B i d d1 a1) (t : Sim B is d1 d' a2) :
    Sim B (i :: is) d d' (a1 ++ a2) := ⟨d1, a1, a2, h, t, rfl⟩

theorem sim_chain {B : List (BitVec 5)} {Q : State → Prop} {s0 : State} :
    ∀ (is : List Instr) (d d' : BitVec 5 → Nat) (acc : List Acc) (s : State),
      Sim B is d d' acc → (∀ a ∈ acc, Perm0 s0 a) → Rel B s0 d s →
      (Rel B s0 d' (runI is s) → Q (runI is s)) → chain Q is s
  | [], d, d', acc, s, h, _, hr, hq => by
    obtain ⟨rfl, -⟩ := h; exact hq hr
  | i :: is, d, d', acc, s, h, hp, hr, hq => by
    obtain ⟨d1, a1, a2, h1, h2, rfl⟩ := h
    obtain ⟨hok, hr1⟩ := h1 s0 s hr (fun a ha => hp a (List.mem_append_left _ ha))
    exact ⟨hok, sim_chain is d1 d' a2 (eff i s) h2 (fun a ha => hp a (List.mem_append_right _ ha))
      hr1 hq⟩

/-- A pure instruction keeps memory, `sp` and the base registers. -/
theorem one_pure {B : List (BitVec 5)} {i : Instr} {d : BitVec 5 → Nat}
    (hok : ∀ s : State, Ok i s)
    (h : ∀ s : State, (eff i s).sp = s.sp ∧ (eff i s).mem = s.mem)
    (hr : ∀ s : State, ∀ n ∈ B, (eff i s).regs.regs n = s.regs.regs n) : One B i d d [] := by
  intro s0 s r _
  refine ⟨hok s, ⟨fun n hn => by rw [hr s n hn]; exact r.regs n hn, ?_, ?_, ?_⟩⟩
  · rw [(h s).1]; exact r.sp
  · have := r.al; unfold State.spAligned at this ⊢; rw [(h s).1]; exact this
  · rw [(h s).2]; exact r.mono

theorem addr_off {B : List (BitVec 5)} {s0 s : State} {d : BitVec 5 → Nat} (r : Rel B s0 d s)
    {n : BitVec 5} (hn : n ∈ B) (hn31 : n ≠ 31#5) (off : BitVec 64) :
    s.readReg64 (.gpr n) + off = baseVal s0 (some n) + BitVec.ofNat 64 (d n + off.toNat) := by
  rw [AeadNoLeaksK10Fw.readGpr_eq s n hn31, r.regs n hn, BitVec.add_assoc, BitVec.ofNat_add,
    BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rfl

theorem readGpr_base {B : List (BitVec 5)} {s0 s : State} {d : BitVec 5 → Nat} (r : Rel B s0 d s)
    {n : BitVec 5} (hn : n ∈ B) (hn31 : n ≠ 31#5) :
    s.readReg64 (.gpr n) = baseVal s0 (some n) + BitVec.ofNat 64 (d n) := by
  rw [AeadNoLeaksK10Fw.readGpr_eq s n hn31, r.regs n hn]; rfl

/-- Writing a base register `n` with its old value plus `inc`. -/
theorem rel_write {B : List (BitVec 5)} {s0 s : State} {d : BitVec 5 → Nat} (r : Rel B s0 d s)
    {n : BitVec 5} (hn : n ∈ B) (hn31 : n ≠ 31#5) (inc : BitVec 64) :
    Rel B s0 (upd d n (d n + inc.toNat)) (s.writeReg64 (.gpr n) (s.readReg64 (.gpr n) + inc)) := by
  have e : s.writeReg64 (.gpr n) (s.readReg64 (.gpr n) + inc) =
      { s with regs := ⟨upd s.regs.regs n (s.readReg64 (.gpr n) + inc)⟩ } := by
    have := AeadNoLeaksK10Fw.mkS_writeGpr s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs n
      (s.readReg64 (.gpr n) + inc)
    rw [AeadNoLeaksK10Fw.mkS_self, if_neg hn31] at this
    exact this
  rw [e]
  refine ⟨fun k hk => ?_, r.sp, r.al, r.mono⟩
  show upd s.regs.regs n _ k = s0.regs.regs k + BitVec.ofNat 64 (upd d n _ k)
  by_cases h : k = n
  · subst h
    simp only [upd_same]
    rw [AeadNoLeaksK10Fw.readGpr_eq s k hn31, r.regs k hk, BitVec.add_assoc, BitVec.ofNat_add,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [upd_ne _ _ h, upd_ne _ _ h]; exact r.regs k hk

/-- Changing only vector registers, `pc` and memory (monotonically). -/
theorem rel_of {B : List (BitVec 5)} {s0 s s' : State} {d : BitVec 5 → Nat} (r : Rel B s0 d s)
    (hr : s'.regs = s.regs) (hs : s'.sp = s.sp) (hm : Mono s.mem s'.mem) : Rel B s0 d s' := by
  refine ⟨fun n hn => by rw [hr]; exact r.regs n hn, hs.trans r.sp, ?_, r.mono.trans hm⟩
  have := r.al; unfold State.spAligned at this ⊢; rw [hs]; exact this

theorem perm_rd {s0 s : State} {B : List (BitVec 5)} {d : BitVec 5 → Nat} (r : Rel B s0 d s)
    {a : BitVec 64} {b : Option (BitVec 5)} {o len : Nat} (h : Perm0 s0 ⟨b, o, len, false⟩)
    (e : a = baseVal s0 b + BitVec.ofNat 64 o) : s.mem.canRead a len = true := by
  subst e; exact (r.mono _ _).1 h

theorem perm_wr {s0 s : State} {B : List (BitVec 5)} {d : BitVec 5 → Nat} (r : Rel B s0 d s)
    {a : BitVec 64} {b : Option (BitVec 5)} {o len : Nat} (h : Perm0 s0 ⟨b, o, len, true⟩)
    (e : a = baseVal s0 b + BitVec.ofNat 64 o) : s.mem.canWrite a len = true := by
  subst e; exact (r.mono _ _).2 h

theorem Rd.perm {s : State} {b : Option (BitVec 5)} {o len n : Nat} (h : Rd s.mem (baseVal s b) n)
    (hl : o + len ≤ n) : Perm0 s ⟨b, o, len, false⟩ := h o len hl

theorem Wr.perm {s : State} {b : Option (BitVec 5)} {o len n : Nat} (h : Wr s.mem (baseVal s b) n)
    (hl : o + len ≤ n) : Perm0 s ⟨b, o, len, true⟩ := h o len hl

theorem rel_self (B : List (BitVec 5)) (s : State) (h : s.spAligned = true) :
    Rel B s (fun _ => 0) s :=
  ⟨fun _ _ => by simp, rfl, h, Mono.refl _⟩

/-! ## The plain kernels' extra shapes -/

/-- Writing a general register outside `B`. -/
theorem rel_wgpr {B : List (BitVec 5)} {s0 s : State} {d : BitVec 5 → Nat} (r : Rel B s0 d s)
    {a : BitVec 5} (ha : a ∉ B) (x : BitVec 64) : Rel B s0 d (s.writeReg64 (.gpr a) x) := by
  refine ⟨fun n hn => ?_, r.sp, r.al, r.mono⟩
  have hne : n ≠ a := fun e => ha (e ▸ hn)
  by_cases h : a = 31#5
  · subst h; simp only [State.writeReg64, beq_self_eq_true, if_true]; exact r.regs n hn
  · simp only [State.writeReg64, beq_iff_eq, h, if_false, RegFile.write, hne]
    exact r.regs n hn

theorem simdLoadRegs_rest (sz : SimdMemSize) (m : Memory) :
    ∀ (n : Nat) (vt : BitVec 5) (ea : BitVec 64) (s : State),
      (simdLoadRegs sz m n vt ea s).regs = s.regs ∧ (simdLoadRegs sz m n vt ea s).sp = s.sp ∧
        (simdLoadRegs sz m n vt ea s).mem = s.mem
  | 0, _, _, _ => ⟨rfl, rfl, rfl⟩
  | n + 1, vt, ea, s => by
    rw [simdLoadRegs]
    exact simdLoadRegs_rest sz m n (vt + 1#5) (ea + BitVec.ofNat 64 sz.bytes)
      (s.writeVReg128 vt (m.readSimdSized sz ea))

theorem one_ldpx_post {B : List (BitVec 5)} {d : BitVec 5 → Nat} (a b n : BitVec 5) (off : BitVec 64)
    (hn : n ∈ B) (h31 : n ≠ 31#5) (ha : a ∉ B) (hb : b ∉ B) :
    One B (.ldp .W64 false (.gpr a) (.gpr b) (.PostIndex (.gpr n) off)) d (upd d n (d n + off.toNat))
      [⟨some n, d n, 8, false⟩, ⟨some n, d n + 8, 8, false⟩] := by
  intro s0 s r hp
  refine ⟨⟨rfl, perm_rd r (hp _ (List.mem_cons_self ..)) (readGpr_base r hn h31),
    perm_rd r (hp _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))) ?_⟩, ?_⟩
  · show s.readReg64 (.gpr n) + 8#64 = _
    rw [readGpr_base r hn h31, BitVec.add_assoc, BitVec.ofNat_add (d n) 8]
  · exact rel_of (rel_wgpr (rel_wgpr (rel_write r hn h31 off) ha _) hb _) rfl rfl (Mono.refl _)

theorem one_stpx_off {B : List (BitVec 5)} {d : BitVec 5 → Nat} (a b n : BitVec 5) (off : BitVec 64)
    (hn : n ∈ B) (h31 : n ≠ 31#5) :
    One B (.stp .W64 (.gpr a) (.gpr b) (.Offset (.gpr n) off)) d d
      [⟨some n, d n + off.toNat, 8, true⟩, ⟨some n, d n + off.toNat + 8, 8, true⟩] := by
  intro s0 s r hp
  refine ⟨⟨rfl, perm_wr r (hp _ (List.mem_cons_self ..)) (addr_off r hn h31 off),
    perm_wr r (hp _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))) ?_⟩, ?_⟩
  · show s.readReg64 (.gpr n) + off + 8#64 = _
    rw [addr_off r hn h31 off, BitVec.add_assoc, BitVec.ofNat_add (d n + off.toNat) 8]
  · exact rel_of r rfl rfl (Mono.trans (mono_write64 _ _ _) (mono_write64 _ _ _))

/-! ## The ChaCha20-Poly1305 kernels' extra shapes

Base-register offsets are natural numbers read modulo `2^64` (`BitVec.ofNat 64`): a decrement
(`sub xn, xn, #imm`, `ldrb wt, [xn, #-1]!`) adds `2^64 - imm` and reduces modulo `2^64`. -/

theorem mono_storeRegs (rd : BitVec 5 → BitVec 128) :
    ∀ (k : Nat) (vt : BitVec 5) (ea : BitVec 64) (m : Memory),
      Mono m (simdStoreRegs .Q128 rd k vt ea m)
  | 0, _, _, m => Mono.refl m
  | k + 1, vt, ea, m => by
    rw [simdStoreRegs]
    exact Mono.trans (mono_write128 m ea (rd vt)) (mono_storeRegs rd k _ _ _)

/-- `ld1 {vt.16b, …}, [xn], #16k`. -/
theorem one_ld1n_post {B : List (BitVec 5)} {d : BitVec 5 → Nat} (sz : BitVec 2) (k : Nat) (vt n : BitVec 5)
    (hn : n ∈ B) (h31 : n ≠ 31#5) :
    One B (.simdLdSt1Multi true true sz k (.gpr n) true 31#5 vt) d
      (upd d n (d n + (BitVec.ofNat 64 (k * 16)).toNat)) [⟨some n, d n, k * 16, false⟩] := by
  intro s0 s r hp
  refine ⟨⟨rfl, perm_rd r (hp _ (List.mem_singleton_self _)) (readGpr_base r hn h31)⟩, ?_⟩
  have hl := simdLoadRegs_rest (SimdMemSize.ofQ true) s.mem k vt (s.readReg64 (.gpr n)) s
  have r1 := rel_of r hl.1 hl.2.1 (by rw [hl.2.2]; exact Mono.refl _)
  have r2 := rel_write r1 hn h31 (BitVec.ofNat 64 (k * 16))
  have e2 : ∀ ea : BitVec 64, (simdLoadRegs (SimdMemSize.ofQ true) s.mem k vt ea s).readReg64 (.gpr n) =
      s.readReg64 (.gpr n) := fun ea => by
    have := (simdLoadRegs_rest (SimdMemSize.ofQ true) s.mem k vt ea s).1
    rw [AeadNoLeaksK10Fw.readGpr_eq _ n h31, AeadNoLeaksK10Fw.readGpr_eq _ n h31, this]
  rw [e2] at r2
  exact rel_of r2 rfl rfl (Mono.refl _)

/-- `st1 {vt.16b, …}, [xn], #16k`. -/
theorem one_st1n_post {B : List (BitVec 5)} {d : BitVec 5 → Nat} (sz : BitVec 2) (k : Nat) (vt n : BitVec 5)
    (hn : n ∈ B) (h31 : n ≠ 31#5) :
    One B (.simdLdSt1Multi false true sz k (.gpr n) true 31#5 vt) d
      (upd d n (d n + (BitVec.ofNat 64 (k * 16)).toNat)) [⟨some n, d n, k * 16, true⟩] := by
  intro s0 s r hp
  refine ⟨⟨rfl, perm_wr r (hp _ (List.mem_singleton_self _)) (readGpr_base r hn h31)⟩, ?_⟩
  have r1 : Rel B s0 d (s.setMem (simdStoreRegs .Q128 s.readVReg128 k vt (s.readReg64 (.gpr n)) s.mem)) :=
    rel_of r rfl rfl (mono_storeRegs _ _ _ _ _)
  exact rel_of (rel_write r1 hn h31 (BitVec.ofNat 64 (k * 16))) rfl rfl (Mono.refl _)

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Kern.Run2
attribute [-simp] _root_.AeadNoLeaksK10Port.gread_write_ne _root_.AeadNoLeaksK10Port.gread_write_same _root_.AeadNoLeaksK10Port.vread_write_ne _root_.AeadNoLeaksK10Port.vread_write_same
/-! # Running segments up to a continuation, and the branches -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK10Kern

open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-- `reach_chain`, handing the continuation the status, `pc` and the loaded code. -/
theorem reach_chain' {cpu : V2.Cpu} {p : Program} {Q : State → Prop} :
    ∀ (is : List Instr) (s : State), (∀ i ∈ is, Good i) → (∀ i ∈ is, Gate cpu i) →
      s.status = .Running →
      p.CodeLoaded s.mem →
      (∀ (m : Memory) (k : Nat) (h : k < is.length), p.CodeLoaded m →
        p.fetchMem m (s.pc + BitVec.ofNat 64 (4 * k)) = some is[k]) →
      chain (fun s' => s'.status = .Running → s'.pc = s.pc + BitVec.ofNat 64 (4 * is.length) →
        p.CodeLoaded s'.mem → Reach cpu p s' Q) is s → Reach cpu p s Q
  | [], s, _, _, hrun, hCL, _, hc => hc hrun (by simp) hCL
  | i :: is, s, hg, hgt, hrun, hCL, hf, hc => by
    obtain ⟨hok, hc⟩ := hc
    obtain ⟨he, hst, hpc⟩ := hg i (List.mem_cons_self ..) (evalSvc p.svc) s hok
    have h0 : p.fetchMem s.mem s.pc = some i := by
      have := hf s.mem 0 (by simp) hCL
      simpa using this
    have hstep : Step p s (eff i s) := he ▸ Step.exec hrun h0
    have hCL' : p.CodeLoaded (eff i s).mem :=
      codeLoaded_steps (Steps.step hstep (Steps.refl _)) hCL
    refine Reach.exec hrun h0 (hgt i (List.mem_cons_self ..)) ?_
    rw [he]
    have e : ∀ k, s.pc + 4#64 + BitVec.ofNat 64 (4 * k) = s.pc + BitVec.ofNat 64 (4 * (k + 1)) := by
      intro k
      rw [BitVec.add_assoc, show 4 * (k + 1) = 4 + 4 * k by omega, BitVec.ofNat_add]
    refine reach_chain' is (eff i s) (fun j hj => hg j (List.mem_cons_of_mem _ hj))
      (fun j hj => hgt j (List.mem_cons_of_mem _ hj))
      (by rw [hst]; exact hrun) hCL' (fun m k hk hm => ?_) ?_
    · have := hf m (k + 1) (by simpa using hk) hm
      rw [hpc, e]
      simpa using this
    · rw [hpc, e]
      exact hc

/-- Run the block at offset `F` and continue. -/
theorem reach_block' {cpu : V2.Cpu} (hcpu : CpuHas kbits cpu) {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) {F : Nat} {W : List (BitVec 32)} (S : Slice F W)
    {is : List Instr} (hd : W.map decode = is.map some) (hg : ∀ i ∈ is, Good i) (hF : F % 4 = 0)
    (hlen : F + 4 * W.length ≤ 28888)
    (hrel : (bsslAeadText.relocs.all fun r =>
      decide (r.off < F ∨ F + 4 * W.length ≤ r.off)) = true)
    {s : State} {Q : State → Prop} (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 F)
    (hc : chain (fun s' => s'.status = .Running →
      s'.pc = pl.base + BitVec.ofNat 64 (F + 4 * is.length) →
      (P pl ex).CodeLoaded s'.mem → Reach cpu (P pl ex) s' Q) is s)
    (hgk : gateOk is = true := by decide +kernel) : Reach cpu (P pl ex) s Q := by
  refine reach_chain' is s hg (gate_of_ok hcpu hgk) hrun hCL
    (fun m k h hm => hpc ▸ fetch_block hP S hd hF hlen hrel m k h hm) ?_
  have e : s.pc + BitVec.ofNat 64 (4 * is.length) =
      pl.base + BitVec.ofNat 64 (F + 4 * is.length) := by rw [hpc, pc_add]
  rw [e]
  exact hc

/-- One instruction fetched from the text at offset `F`. -/
theorem fetch1 {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) {F : Nat} {w : BitVec 32} (S : Slice F [w])
    {i : Instr} (hd : decode w = some i) (hF : F % 4 = 0) (hlen : F + 4 ≤ 28888)
    (hrel : (bsslAeadText.relocs.all fun r =>
      decide (r.off < F ∨ F + 4 ≤ r.off)) = true) {m : Memory} (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 F) = some i := by
  have := fetch_block (ex := ex) hP S (is := [i]) (by simp [hd]) hF hlen hrel m 0 (by simp) hCL
  simpa using this

/-- A conditional branch. -/
theorem reach_bcond {cpu : V2.Cpu} {p : Program} {s : State} {Q : State → Prop} {c : CondCode} {off : BitVec 64}
    (hrun : s.status = .Running) (f : p.fetchMem s.mem s.pc = some (.bCond c off))
    (k : Reach cpu p { s with pc := if ConditionHolds c s.pstate then s.pc + off else s.pc + 4#64 } Q) :
    Reach cpu p s Q := by
  rw [← mkS_self s]
  refine Reach.mk hrun f ?_
  rw [ex_bcond]
  exact k

/-- An unconditional branch. -/
theorem reach_b {cpu : V2.Cpu} {p : Program} {s : State} {Q : State → Prop} {off : BitVec 64}
    (hrun : s.status = .Running) (f : p.fetchMem s.mem s.pc = some (.b off))
    (k : Reach cpu p { s with pc := s.pc + off } Q) : Reach cpu p s Q := by
  rw [← mkS_self s]
  refine Reach.mk hrun f ?_
  rw [ex_b]
  exact k

/-! ## The signed conditions after `cmp a, b` -/

theorem cond_ge (a b : BitVec 64) :
    ConditionHolds .GE (AddWithCarry64 a (~~~b) true).2 = decide (b.toInt ≤ a.toInt) := by
  have h : (AddWithCarry64 a (~~~b) true).2.n = (a - b).msb := by
    show (AddWithCarry64 a (~~~b) true).1.msb = _
    rw [awc_sub]
  have hv : (AddWithCarry64 a (~~~b) true).2.v =
      ((1#65 + ((~~~b).signExtend 65 + a.signExtend 65)).msb != (a - b).msb) := by
    show (_ != (AddWithCarry64 a (~~~b) true).1.msb) = _
    rw [awc_sub]; rfl
  have hs : (1#65 + ((~~~b).signExtend 65 + a.signExtend 65)) =
      a.signExtend 65 - b.signExtend 65 := by
    rw [BitVec.signExtend_not (by omega : 0 < 64), BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
    ac_rfl
  have hw : (a.signExtend 65 - b.signExtend 65).toInt = a.toInt - b.toInt := by
    have ha := BitVec.le_toInt a; have ha' := BitVec.toInt_lt (x := a)
    have hb := BitVec.le_toInt b; have hb' := BitVec.toInt_lt (x := b)
    rw [BitVec.toInt_sub, BitVec.toInt_signExtend_of_le (by omega),
      BitVec.toInt_signExtend_of_le (by omega)]
    apply Int.bmod_eq_of_le <;> omega
  show ((AddWithCarry64 a (~~~b) true).2.n == (AddWithCarry64 a (~~~b) true).2.v) = _
  rw [h, hv, hs]
  have m65 : (a.signExtend 65 - b.signExtend 65).msb = decide (a.toInt - b.toInt < 0) := by
    rw [BitVec.msb_eq_toInt, hw]
  have m64 : (a - b).msb = decide ((a - b).toInt < 0) := BitVec.msb_eq_toInt
  rw [m65, m64, BitVec.toInt_sub]
  have ha := BitVec.le_toInt a; have ha' := BitVec.toInt_lt (x := a)
  have hb := BitVec.le_toInt b; have hb' := BitVec.toInt_lt (x := b)
  have key : (decide ((a.toInt - b.toInt).bmod (2 ^ 64) < 0) ==
      (decide (a.toInt - b.toInt < 0) != decide ((a.toInt - b.toInt).bmod (2 ^ 64) < 0))) =
      !(decide (a.toInt - b.toInt < 0)) := by
    cases decide ((a.toInt - b.toInt).bmod (2 ^ 64) < 0) <;>
      cases decide (a.toInt - b.toInt < 0) <;> rfl
  rw [key, ← decide_not, decide_eq_decide]
  omega

theorem cond_lt (a b : BitVec 64) :
    ConditionHolds .LT (AddWithCarry64 a (~~~b) true).2 = decide (a.toInt < b.toInt) := by
  have e : ∀ ps : PState, ConditionHolds .LT ps = !(ConditionHolds .GE ps) := fun _ => rfl
  rw [e, cond_ge, ← decide_not, decide_eq_decide]
  omega

theorem cond_gt (a b : BitVec 64) :
    ConditionHolds .GT (AddWithCarry64 a (~~~b) true).2 = decide (b.toInt < a.toInt) := by
  have e : ∀ ps : PState, ConditionHolds .GT ps = (!ps.z && ConditionHolds .GE ps) := fun _ => rfl
  rw [e, cond_ge, res_eq]
  by_cases h : a = b
  · subst h; simp
  · have : a.toInt ≠ b.toInt := fun e => h (BitVec.toInt_inj.mp e)
    simp only [h, decide_false, Bool.not_false, Bool.true_and, decide_eq_decide]
    omega

/-- Signed and natural order agree below `2^63`. -/
theorem toInt_small (a : BitVec 64) (h : a.toNat < 2 ^ 63) : a.toInt = a.toNat := by
  rw [BitVec.toInt_eq_toNat_cond, if_pos (by omega)]

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.FinAChain
/-! Generated by `gen.py`: segment `FinA`, function offsets 0xe70 to 0xe84 of
`chacha20_poly1305_open` (text offsets 0x4fb0 to 0x4fc4). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem sFinA : Slice 20400 wFinA := by unfold Slice wFinA; decide +kernel
theorem dFinA : wFinA.map decode = iFinA.map some := by decide +kernel
theorem gFinA : ∀ i ∈ iFinA, Good i := by
  unfold iFinA
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_multi _ _ _ _ _ _ _ _
    | exact good_ldpx _ _ _
    | exact good_stpx _ _ _
    | exact good_ldrx _ _ _ _
    | exact good_strx _ _ _
theorem chainFinA (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (h : ∀ d : BitVec 5 → Nat, Rel [] s d (runI iFinA s) → Q (runI iFinA s)) :
    chain Q iFinA s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [] iFinA (fun _ => 0) d acc ∧ (True) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iFinA
      exact
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      Sim.nil _ _)))))), ?val, ?perm⟩
    case val => exact trivial
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | skip
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r )

theorem reachFinA {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 20400) (hal : s.spAligned = true)
    (h : (runI iFinA s).status = .Running →
      (runI iFinA s).pc = pl.base + BitVec.ofNat 64 20420 →
      (P pl ex).CodeLoaded (runI iFinA s).mem → (runI iFinA s).sp = s.sp →
      Mono s.mem (runI iFinA s).mem → Reach cpu (P pl ex) (runI iFinA s) Q)
    (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  refine reach_block' hcpu hP sFinA dFinA gFinA (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainFinA s _ hal  (fun _ r  => fun a b c => h a b c r.sp r.mono)

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Kern.Sym
/-! # The symbolic executor of the ChaCha20-Poly1305 kernels

`T.run is T.init` executes the instruction list `is` symbolically (by evaluation, `decide +kernel`):
the result `σ` holds, for each register, an expression (`T.E` for vector, `T.A` for general
registers) over the entry state, the memory as a chain of stores (`T.M`), and the flags.
`T.run_agree` (soundness): `T.Agree s (runI is s) σ`, i.e. every register of the state after the
block (`runI`, the success branch of every memory access) is the denotation of its expression.

The denotations use the named operations of `Ops.lean` (`add4s`, `rev32h`, `sli4s`, `tbl1`,
`mulLo`, `umulh`, `adcV`, `adcC`, ...) and BitVec `^^^ &&& ||| ~~~ + - >>>`, plus the few
operations below that `Ops.lean` lacks (`extr64`, `cselF`, `ldb`, `umovW`, `insE`).

**Flags and carries.** `σ.f = some (x, y, c)` means the flags are those of
`AddWithCarry64 x y c` (`ADDS x, y`: `(x, y, false)`; `SUBS x, y`: `(x, ~~~y, true)`;
`ADCS x, y`: `(x, y, carry-in)`; `SBCS x, y`: `(x, ~~~y, carry-in)`); `none`: the entry flags.
A carry-in is a `T.C`: a literal, the entry carry, or `carry x y c` (the carry out of
`AddWithCarry64 x y c`, denoted `adcC`). -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

namespace AeadNoLeaksK10Kern

open Arm64 AeadNoLeaksK10Fw

/-! ## Operations not in `Ops.lean` -/

theorem cselF_cs (x y : BitVec 64) (c : Bool) (a b : BitVec 64) :
    cselF .CS x y c a b = if adcC x y c = true then a else b := rfl

namespace T

theorem agree_init (s : State) : Agree s s init :=
  ⟨fun _ => rfl, fun _ => rfl, rfl, rfl, rfl⟩

section
variable {s0 s : State} {σ : SSt}

theorem cin_ok (h : Agree s0 s σ) : s.pstate.c = σ.cin.den s0 := by
  rw [h.f]
  unfold SSt.cin flagsDen
  rcases σ.f with _ | ⟨x, y, c⟩ <;> rfl

theorem rdX_ok (h : Agree s0 s σ) {r : Reg} {a : A} (e : rdX σ r = some a) : s.readReg64 r = a.den s0 := by
  cases r with
  | gpr n =>
    simp only [rdX] at e
    split at e
    · cases e
    · rename_i hn
      cases e
      rw [AeadNoLeaksK10Fw.readGpr_eq s n hn]; exact h.x n
  | xzr => cases e; rfl
  | sp => cases e; exact h.sp

theorem ag_adv (h : Agree s0 s σ) : Agree s0 s.advancePC σ := ⟨h.v, h.x, h.m, h.f, h.sp⟩

theorem ag_wv (h : Agree s0 s σ) (d : BitVec 5) (e : E) {x : BitVec 128} (hx : x = e.den s0) :
    Agree s0 (s.writeVReg128 d x) (σ.setV d e) := by
  refine ⟨fun j => ?_, h.x, h.m, h.f, h.sp⟩
  show (if j = d then x else s.vregs.regs j) = (upd σ.v d e j).den s0
  unfold upd
  split
  · exact hx
  · exact h.v j

theorem ag_wx (h : Agree s0 s σ) {r : Reg} {a : A} {σ' : SSt} (e : wrX σ r a = some σ') {x : BitVec 64}
    (hx : x = a.den s0) : Agree s0 (s.writeReg64 r x) σ' := by
  cases r with
  | gpr n =>
    simp only [wrX] at e
    split at e
    · cases e
    · rename_i hn
      cases e
      have hw : s.writeReg64 (.gpr n) x = { s with regs := ⟨upd s.regs.regs n x⟩ } := by
        have := AeadNoLeaksK10Fw.mkS_writeGpr s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs n x
        rw [AeadNoLeaksK10Fw.mkS_self, if_neg hn] at this
        exact this
      rw [hw]
      refine ⟨h.v, fun k => ?_, h.m, h.f, h.sp⟩
      show upd s.regs.regs n x k = (upd σ.x n a k).den s0
      unfold upd
      split
      · exact hx
      · exact h.x k
  | xzr => cases e; exact ⟨h.v, h.x, h.m, h.f, h.sp⟩
  | sp => cases e

theorem ag_ps (h : Agree s0 s σ) (t : A × A × C) {ps : PState} (hp : ps = flagsDen s0 (some t)) :
    Agree s0 (s.setPState ps) (σ.setF t) := ⟨h.v, h.x, h.m, hp, h.sp⟩

theorem ag_mem (h : Agree s0 s σ) (me : M) {mm : Memory} (hm : mm = me.den s0) :
    Agree s0 (s.setMem mm) (σ.setM me) := ⟨h.v, h.x, hm, h.f, h.sp⟩

theorem addOff_den (b : A) (off : BitVec 64) : (addOff b off).den s0 = b.den s0 + off := by
  unfold addOff
  split
  · rename_i h; subst h; simp
  · rfl

/-- A vector instruction writing `d`. -/
theorem ag_v1 (h : Agree s0 s σ) {i : Instr} {d : BitVec 5} {e : E} (x : BitVec 128)
    (he : eff i s = (s.writeVReg128 d x).advancePC) (hx : x = e.den s0) : Agree s0 (eff i s) (σ.setV d e) := by
  rw [he]; exact ag_adv (ag_wv h d e hx)

/-- An integer instruction writing `r`. -/
theorem ag_x1 (h : Agree s0 s σ) {i : Instr} {r : Reg} {a : A} {σ' : SSt} (e : wrX σ r a = some σ')
    (x : BitVec 64) (he : eff i s = (s.writeReg64 r x).advancePC) (hx : x = a.den s0) :
    Agree s0 (eff i s) σ' := by
  rw [he]; exact ag_adv (ag_wx h e hx)

/-- An integer instruction writing `r` and the flags. -/
theorem ag_xf (h : Agree s0 s σ) {i : Instr} {r : Reg} {a : A} {σ' : SSt} (e : wrX σ r a = some σ')
    (t : A × A × C) (x : BitVec 64) (ps : PState)
    (he : eff i s = ((s.writeReg64 r x).setPState ps).advancePC) (hx : x = a.den s0)
    (hp : ps = flagsDen s0 (some t)) : Agree s0 (eff i s) (σ'.setF t) := by
  rw [he]; exact ag_adv (ag_ps (ag_wx h e hx) t hp)

end

/-! ## Vector instructions -/

theorem snd_three {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {q u : Bool} {size : BitVec 2}
    {rm opc rn rd : BitVec 5} (hs : sThree q u size rm opc rn rd σ = some σ') :
    Agree s0 (eff (.simdThreeSame q u size rm opc rn rd) s) σ' := by
  unfold sThree at hs
  split at hs
  all_goals (first | (cases hs; done) | (simp only [Option.some.injEq] at hs; subst hs))
  · refine ag_v1 h (s.readVReg128 rn ^^^ s.readVReg128 rm) rfl ?_
    split
    · rename_i he; subst he; simp only [BitVec.xor_self]; rfl
    · simp only [E.den, ← h.v]; rfl
  · exact ag_v1 h (s.readVReg128 rn &&& s.readVReg128 rm) rfl (by simp only [E.den, ← h.v]; rfl)
  · refine ag_v1 h (s.readVReg128 rn ||| s.readVReg128 rm) rfl ?_
    split
    · rename_i he; subst he; rw [BitVec.or_self]; exact h.v rn
    · simp only [E.den, ← h.v]; rfl
  · exact ag_v1 h (add4s (s.readVReg128 rn) (s.readVReg128 rm)) rfl (by simp only [E.den, ← h.v]; rfl)
  · exact ag_v1 h (sub4s (s.readVReg128 rn) (s.readVReg128 rm)) rfl (by simp only [E.den, ← h.v]; rfl)

theorem snd_two {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {q u : Bool} {size : BitVec 2}
    {opc rn rd : BitVec 5} (hs : sTwo q u size opc rn rd σ = some σ') :
    Agree s0 (eff (.simdTwoRegMisc q u size opc rn rd) s) σ' := by
  unfold sTwo at hs
  split at hs
  all_goals (first | (cases hs; done) | (simp only [Option.some.injEq] at hs; subst hs))
  · exact ag_v1 h (~~~(s.readVReg128 rn)) rfl (by simp only [E.den, ← h.v]; rfl)
  · exact ag_v1 h (rev32h (s.readVReg128 rn)) rfl (by simp only [E.den, ← h.v]; rfl)

theorem snd_shift {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {q op : Bool} {immh : BitVec 4}
    {immb : BitVec 3} {opc rn rd : BitVec 5} (hs : sShift q op immh immb opc rn rd σ = some σ') :
    Agree s0 (eff (.simdImmShift q op immh immb opc rn rd) s) σ' := by
  unfold sShift at hs
  split at hs
  all_goals (first | (cases hs; done) | (simp only [Option.some.injEq] at hs; subst hs))
  · exact ag_v1 h (ushr4s 20 (s.readVReg128 rn)) rfl (by simp only [E.den, ← h.v]; rfl)
  · exact ag_v1 h (ushr4s 25 (s.readVReg128 rn)) rfl (by simp only [E.den, ← h.v]; rfl)
  · exact ag_v1 h (sli4s 12 (s.readVReg128 rn) (s.readVReg128 rd)) rfl (by simp only [E.den, ← h.v]; rfl)
  · exact ag_v1 h (sli4s 7 (s.readVReg128 rn) (s.readVReg128 rd)) rfl (by simp only [E.den, ← h.v]; rfl)

theorem snd_ext {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {q : Bool} {rm : BitVec 5}
    {imm4 : BitVec 4} {rn rd : BitVec 5} (hs : sExt q rm imm4 rn rd σ = some σ') :
    Agree s0 (eff (.simdExt q rm imm4 rn rd) s) σ' := by
  unfold sExt at hs
  cases q
  · cases hs
  · simp only [if_true, Option.some.injEq] at hs; subst hs
    exact ag_v1 h (ext16 (s.readVReg128 rn) (s.readVReg128 rm) imm4.toNat) rfl
      (by simp only [E.den, ← h.v]; rfl)

theorem snd_perm {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {q : Bool} {size : BitVec 2}
    {rm : BitVec 5} {opc : BitVec 3} {rn rd : BitVec 5} (hs : sPerm q size rm opc rn rd σ = some σ') :
    Agree s0 (eff (.simdPermute q size rm opc rn rd) s) σ' := by
  unfold sPerm at hs
  split at hs
  all_goals (first | (cases hs; done) | (simp only [Option.some.injEq] at hs; subst hs))
  · exact ag_v1 h (zipE 32 false (s.readVReg128 rn) (s.readVReg128 rm)) rfl (by simp only [E.den, ← h.v]; rfl)
  · exact ag_v1 h (zipE 32 true (s.readVReg128 rn) (s.readVReg128 rm)) rfl (by simp only [E.den, ← h.v]; rfl)
  · exact ag_v1 h (zipE 64 false (s.readVReg128 rn) (s.readVReg128 rm)) rfl (by simp only [E.den, ← h.v]; rfl)
  · exact ag_v1 h (zipE 64 true (s.readVReg128 rn) (s.readVReg128 rm)) rfl (by simp only [E.den, ← h.v]; rfl)

theorem tbl_eq (s : State) (rm rn rd : BitVec 5) :
    eff (.simdTbl true rm 0#2 false rn rd) s =
      (s.writeVReg128 rd (tbl1 (s.readVReg128 rn) (s.readVReg128 rm))).advancePC := by
  show (s.writeVReg128 rd _).advancePC = _
  congr 2
  have key : ∀ (i ix : Nat), (if ix < 16 * ((0#2).toNat + 1) then
      s.readVReg128 (rn + BitVec.ofNat 5 (ix / 16)) >>> (ix % 16 * 8) &&& 255#128
      else if false = true then s.readVReg128 rd >>> (i * 8) &&& 255#128 else 0#128) =
      (if ix < 16 * 1 then (s.readVReg128 rn >>> ((ix % 16) * 8)) &&& 0xff#128 else 0#128) := by
    intro i ix
    by_cases hlt : ix < 16
    · rw [if_pos (by simpa using hlt), if_pos (by simpa using hlt), Nat.div_eq_of_lt hlt]
      simp
    · have h1 : ¬ ix < 16 * ((0#2).toNat + 1) := by simpa using hlt
      have h2 : ¬ ix < 16 * 1 := by simpa using hlt
      simp only [h1, h2, if_false, Bool.false_eq_true]
  simp only [key]
  rfl

theorem snd_tbl {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {q : Bool} {rm : BitVec 5} {len : BitVec 2}
    {isTbx : Bool} {rn rd : BitVec 5} (hs : sTbl q rm len isTbx rn rd σ = some σ') :
    Agree s0 (eff (.simdTbl q rm len isTbx rn rd) s) σ' := by
  unfold sTbl at hs
  split at hs
  all_goals (first | (cases hs; done) | (simp only [Option.some.injEq] at hs; subst hs))
  exact ag_v1 h _ (tbl_eq s rm rn rd) (by simp only [E.den, ← h.v]; rfl)

theorem snd_ins {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {q op : Bool} {imm5 : BitVec 5}
    {imm4 : BitVec 4} {rn rd : BitVec 5} (hs : sIns q op imm5 imm4 rn rd σ = some σ') :
    Agree s0 (eff (.simdInsDup q op imm5 imm4 rn rd) s) σ' := by
  unfold sIns at hs
  split at hs
  · exact ag_x1 h hs (umovW 8 0 (s.readVReg128 rn)) rfl (by simp only [A.den, E.den, ← h.v]; rfl)
  · exact ag_x1 h hs (umovL 64 0 (s.readVReg128 rn)) rfl (by simp only [A.den, E.den, ← h.v]; rfl)
  · exact ag_x1 h hs (umovL 64 1 (s.readVReg128 rn)) rfl (by simp only [A.den, E.den, ← h.v]; rfl)
  all_goals first
    | (obtain ⟨a, ha, hs⟩ := Option.map_eq_some_iff.mp hs
       subst hs
       have hx := rdX_ok h ha
       first
         | exact ag_v1 h (insX 8 0 (s.readReg64 (Reg.fromZRBits rn)) (s.readVReg128 rd)) rfl
             (by simp only [E.den, ← h.v, ← hx]; rfl)
         | exact ag_v1 h (insX 32 0 (s.readReg64 (Reg.fromZRBits rn)) (s.readVReg128 rd)) rfl
             (by simp only [E.den, ← h.v, ← hx]; rfl)
         | exact ag_v1 h (insX 64 0 (s.readReg64 (Reg.fromZRBits rn)) (s.readVReg128 rd)) rfl
             (by simp only [E.den, ← h.v, ← hx]; rfl)
         | exact ag_v1 h (insX 64 1 (s.readReg64 (Reg.fromZRBits rn)) (s.readVReg128 rd)) rfl
             (by simp only [E.den, ← h.v, ← hx]; rfl)
         | skip)
    | (simp only [Option.some.injEq] at hs; subst hs
       exact ag_v1 h (insE 32 0 0 (s.readVReg128 rn) (s.readVReg128 rd)) rfl
         (by simp only [E.den, ← h.v]; rfl))
    | cases hs
  · refine ag_v1 h (dup4s (s.readReg64 (Reg.fromZRBits rn))) rfl ?_
    simp only [E.den, ← hx]

/-! ## Integer instructions -/

theorem snd_carry {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {op : AddSubOp}
    {rd rn rm : Reg} (hs : sCarry w op rd rn rm σ = some σ') :
    Agree s0 (eff (.addSubCarry w op rd rn rm) s) σ' := by
  cases w
  · cases hs
  obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨b, hb, hs⟩ := Option.bind_eq_some_iff.mp hs
  have hx := rdX_ok h ha
  have hy := rdX_ok h hb
  have hc := cin_ok h
  cases op
  · exact ag_x1 h hs (AddWithCarry64 (s.readReg64 rn) (s.readReg64 rm) s.pstate.c).1 rfl
      (by rw [hx, hy, hc]; rfl)
  · obtain ⟨σ1, h1, rfl⟩ := Option.map_eq_some_iff.mp hs
    exact ag_xf h h1 _ (AddWithCarry64 (s.readReg64 rn) (s.readReg64 rm) s.pstate.c).1
      (AddWithCarry64 (s.readReg64 rn) (s.readReg64 rm) s.pstate.c).2 rfl
      (by rw [hx, hy, hc]; rfl) (by rw [hx, hy, hc]; rfl)
  · exact ag_x1 h hs (AddWithCarry64 (s.readReg64 rn) (~~~(s.readReg64 rm)) s.pstate.c).1 rfl
      (by rw [hx, hy, hc]; rfl)
  · obtain ⟨σ1, h1, rfl⟩ := Option.map_eq_some_iff.mp hs
    exact ag_xf h h1 _ (AddWithCarry64 (s.readReg64 rn) (~~~(s.readReg64 rm)) s.pstate.c).1
      (AddWithCarry64 (s.readReg64 rn) (~~~(s.readReg64 rm)) s.pstate.c).2 rfl
      (by rw [hx, hy, hc]; rfl) (by rw [hx, hy, hc]; rfl)

theorem snd_addShift {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {op : AddSubOp}
    {rd rn rm : Reg} {sh : ShiftType} {amt : Nat} (hs : sAddShift w op rd rn rm sh amt σ = some σ') :
    Agree s0 (eff (.addSubShift w op rd rn rm sh amt) s) σ' := by
  unfold sAddShift at hs
  split at hs
  · obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨b, hb, hs⟩ := Option.bind_eq_some_iff.mp hs
    have hx := rdX_ok h ha
    have hy := rdX_ok h hb
    cases op
    · exact ag_x1 h hs (AddWithCarry64 (s.readReg64 rn) (s.readReg64 rm <<< 0) false).1 rfl
        (by rw [BitVec.shiftLeft_zero, awc_false_fst, hx, hy]; rfl)
    · obtain ⟨σ1, h1, rfl⟩ := Option.map_eq_some_iff.mp hs
      exact ag_xf h h1 _ (AddWithCarry64 (s.readReg64 rn) (s.readReg64 rm <<< 0) false).1
        (AddWithCarry64 (s.readReg64 rn) (s.readReg64 rm <<< 0) false).2 rfl
        (by rw [BitVec.shiftLeft_zero, hx, hy]; rfl) (by rw [BitVec.shiftLeft_zero, hx, hy]; rfl)
    · exact ag_x1 h hs (AddWithCarry64 (s.readReg64 rn) (~~~(s.readReg64 rm <<< 0)) true).1 rfl
        (by rw [BitVec.shiftLeft_zero, awc_sub, hx, hy]; rfl)
    · obtain ⟨σ1, h1, rfl⟩ := Option.map_eq_some_iff.mp hs
      exact ag_xf h h1 _ (AddWithCarry64 (s.readReg64 rn) (~~~(s.readReg64 rm <<< 0)) true).1
        (AddWithCarry64 (s.readReg64 rn) (~~~(s.readReg64 rm <<< 0)) true).2 rfl
        (by rw [BitVec.shiftLeft_zero, awc_sub, hx, hy]; rfl) (by rw [BitVec.shiftLeft_zero, hx, hy]; rfl)
  · cases hs

theorem snd_imm {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {op : AddSubOp}
    {rd rn : Reg} {imm : BitVec 12} {sh : Bool} (hs : sImm w op rd rn imm sh σ = some σ') :
    Agree s0 (eff (.addSubImm w op rd rn imm sh) s) σ' := by
  unfold sImm at hs
  split at hs
  · obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
    have hx := rdX_ok h ha
    cases op
    · exact ag_x1 h hs (AddWithCarry64 (s.readReg64 rn) (imm.zeroExtend 64) false).1 rfl
        (by rw [awc_false_fst, hx]; rfl)
    · obtain ⟨σ1, h1, rfl⟩ := Option.map_eq_some_iff.mp hs
      exact ag_xf h h1 _ (AddWithCarry64 (s.readReg64 rn) (imm.zeroExtend 64) false).1
        (AddWithCarry64 (s.readReg64 rn) (imm.zeroExtend 64) false).2 rfl
        (by rw [hx]; rfl) (by rw [hx]; rfl)
    · exact ag_x1 h hs (AddWithCarry64 (s.readReg64 rn) (~~~(imm.zeroExtend 64)) true).1 rfl
        (by rw [awc_sub, hx]; rfl)
    · obtain ⟨σ1, h1, rfl⟩ := Option.map_eq_some_iff.mp hs
      exact ag_xf h h1 _ (AddWithCarry64 (s.readReg64 rn) (~~~(imm.zeroExtend 64)) true).1
        (AddWithCarry64 (s.readReg64 rn) (~~~(imm.zeroExtend 64)) true).2 rfl
        (by rw [awc_sub, hx]; rfl) (by rw [hx]; rfl)
  · cases hs

theorem snd_logImm {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {op : LogicalOp}
    {rd rn : Reg} {mask : BitVec 64} (hs : sLogImm w op rd rn mask σ = some σ') :
    Agree s0 (eff (.logicalImm w op rd rn mask) s) σ' := by
  unfold sLogImm at hs
  split at hs
  · obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
    have hx := rdX_ok h ha
    exact ag_x1 h hs (s.readReg64 rn &&& mask) rfl (by rw [hx]; rfl)
  · exact ag_x1 h hs (0#64 ||| mask) rfl (by rw [BitVec.zero_or]; rfl)
  · cases hs

theorem snd_logShift {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {op : LogicalOp}
    {rd rn rm : Reg} {sh : ShiftType} {amt : Nat} (hs : sLogShift w op rd rn rm sh amt σ = some σ') :
    Agree s0 (eff (.logicalShift w op rd rn rm sh amt) s) σ' := by
  unfold sLogShift at hs
  split at hs
  · obtain ⟨b, hb, hs⟩ := Option.bind_eq_some_iff.mp hs
    have hy := rdX_ok h hb
    exact ag_x1 h hs (0#64 ||| (s.readReg64 rm <<< 0)) rfl
      (by rw [BitVec.shiftLeft_zero, BitVec.zero_or, hy])
  · cases hs

theorem snd_movz {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {op : MoveWideOp}
    {rd : Reg} {imm : BitVec 16} {hw : Nat} (hs : sMovz w op rd imm hw σ = some σ') :
    Agree s0 (eff (.moveWide w op rd imm hw) s) σ' := by
  unfold sMovz at hs
  split at hs
  · exact ag_x1 h hs ((imm.zeroExtend 64) <<< hw) rfl rfl
  · cases hs

theorem ubfm_lsr (dst src : BitVec 64) (r : Nat) (hr : r < 64) :
    evalBitfield .W64 .UBFM dst src r 63 = src >>> r := by
  simp +decide [evalBitfield, Nat.mod_eq_of_lt hr]

theorem snd_bf {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {op : BitfieldOp}
    {rd rn : Reg} {immr imms : Nat} (hs : sBf w op rd rn immr imms σ = some σ') :
    Agree s0 (eff (.bitfield w op rd rn immr imms) s) σ' := by
  unfold sBf at hs
  split at hs
  · split at hs
    · rename_i hr
      obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
      have hx := rdX_ok h ha
      exact ag_x1 h hs (evalBitfield .W64 .UBFM (s.readReg64 rd) (s.readReg64 rn) immr 63) rfl
        (by rw [ubfm_lsr _ _ _ hr, hx]; rfl)
    · cases hs
  · cases hs

theorem snd_extr {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {rd rn rm : Reg} {lsb : Nat}
    (hs : sExtr w rd rn rm lsb σ = some σ') : Agree s0 (eff (.extr w rd rn rm lsb) s) σ' := by
  cases w
  · cases hs
  obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨b, hb, hs⟩ := Option.bind_eq_some_iff.mp hs
  have hx := rdX_ok h ha
  have hy := rdX_ok h hb
  exact ag_x1 h hs (extr64 (s.readReg64 rn) (s.readReg64 rm) lsb) rfl (by rw [hx, hy]; rfl)

theorem snd_dp3 {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {op : DataProc3Op}
    {rd rn rm ra : Reg} (hs : sDp3 w op rd rn rm ra σ = some σ') :
    Agree s0 (eff (.dataProc3 w op rd rn rm ra) s) σ' := by
  unfold sDp3 at hs
  split at hs
  · obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨b, hb, hs⟩ := Option.bind_eq_some_iff.mp hs
    have hx := rdX_ok h ha
    have hy := rdX_ok h hb
    exact ag_x1 h hs (mulLo (s.readReg64 rn) (s.readReg64 rm)) rfl (by rw [hx, hy]; rfl)
  · obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨b, hb, hs⟩ := Option.bind_eq_some_iff.mp hs
    have hx := rdX_ok h ha
    have hy := rdX_ok h hb
    exact ag_x1 h hs (umulh (s.readReg64 rn) (s.readReg64 rm)) rfl (by rw [hx, hy]; rfl)
  · cases hs

theorem snd_csel {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {op : CondSelectOp}
    {rd rn rm : Reg} {cc : CondCode} (hs : sCsel w op rd rn rm cc σ = some σ') :
    Agree s0 (eff (.condSelect w op rd rn rm cc) s) σ' := by
  unfold sCsel at hs
  split at hs
  · rename_i x y c hf
    obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨b, hb, hs⟩ := Option.bind_eq_some_iff.mp hs
    have hx := rdX_ok h ha
    have hy := rdX_ok h hb
    have hp : s.pstate = (AddWithCarry64 (x.den s0) (y.den s0) (c.den s0)).2 := by rw [h.f, hf]; rfl
    exact ag_x1 h hs (if ConditionHolds cc s.pstate = true then s.readReg64 rn else s.readReg64 rm) rfl
      (by rw [hx, hy, hp]; rfl)
  · cases hs

/-! ## Memory instructions -/

theorem snd_ldp {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {signed : Bool}
    {rt1 rt2 : Reg} {addr : AddrMode} (hs : sLdp w signed rt1 rt2 addr σ = some σ') :
    Agree s0 (eff (.ldp w signed rt1 rt2 addr) s) σ' := by
  unfold sLdp at hs
  split at hs
  · rename_i n off
    split at hs
    · cases hs
    rename_i hn
    have hb : s.readReg64 (.gpr n) = (σ.x n).den s0 := rdX_ok h (r := .gpr n) (by simp [rdX, hn])
    obtain ⟨σ1, h1, hs⟩ := Option.bind_eq_some_iff.mp hs
    have e : eff (.ldp .W64 false rt1 rt2 (.Offset (.gpr n) off)) s =
        ((s.writeReg64 rt1 (s.mem.read64 (s.readReg64 (.gpr n) + off))).writeReg64 rt2
          (s.mem.read64 (s.readReg64 (.gpr n) + off + 8#64))).advancePC := rfl
    rw [e]
    exact ag_adv (ag_wx (ag_wx h h1 (by simp only [A.den, M.den, addOff_den, ← h.m, hb])) hs
      (by simp only [A.den, M.den, addOff_den, ← h.m, hb]))
  · rename_i n off
    split at hs
    · cases hs
    rename_i hn
    have hb : s.readReg64 (.gpr n) = (σ.x n).den s0 := rdX_ok h (r := .gpr n) (by simp [rdX, hn])
    obtain ⟨σ0, h0, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨σ1, h1, hs⟩ := Option.bind_eq_some_iff.mp hs
    have e : eff (.ldp .W64 false rt1 rt2 (.PostIndex (.gpr n) off)) s =
        (((s.writeReg64 (.gpr n) (s.readReg64 (.gpr n) + off)).writeReg64 rt1
          (s.mem.read64 (s.readReg64 (.gpr n)))).writeReg64 rt2
          (s.mem.read64 (s.readReg64 (.gpr n) + 8#64))).advancePC := rfl
    rw [e]
    exact ag_adv (ag_wx (ag_wx (ag_wx h h0 (by simp only [A.den, hb])) h1
      (by simp only [A.den, M.den, ← h.m, hb])) hs (by simp only [A.den, M.den, ← h.m, hb]))
  · cases hs

theorem snd_stp {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth}
    {rt1 rt2 : Reg} {addr : AddrMode} (hs : sStp w rt1 rt2 addr σ = some σ') :
    Agree s0 (eff (.stp w rt1 rt2 addr) s) σ' := by
  unfold sStp at hs
  split at hs
  · rename_i n off
    split at hs
    · cases hs
    rename_i hn
    have hb : s.readReg64 (.gpr n) = (σ.x n).den s0 := rdX_ok h (r := .gpr n) (by simp [rdX, hn])
    obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨b, hb', hs⟩ := Option.bind_eq_some_iff.mp hs
    cases hs
    have e : eff (.stp .W64 rt1 rt2 (.Offset (.gpr n) off)) s =
        (s.setMem ((s.mem.write64 (s.readReg64 (.gpr n) + off) (s.readReg64 rt1)).write64
          (s.readReg64 (.gpr n) + off + 8#64) (s.readReg64 rt2))).advancePC := rfl
    rw [e]
    exact ag_adv (ag_mem h _ (by simp only [A.den, M.den, addOff_den, ← h.m, hb, rdX_ok h ha, rdX_ok h hb']))
  · rename_i n off
    split at hs
    · cases hs
    rename_i hn
    have hb : s.readReg64 (.gpr n) = (σ.x n).den s0 := rdX_ok h (r := .gpr n) (by simp [rdX, hn])
    obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
    obtain ⟨b, hb', hs⟩ := Option.bind_eq_some_iff.mp hs
    have e : eff (.stp .W64 rt1 rt2 (.PostIndex (.gpr n) off)) s =
        ((s.setMem ((s.mem.write64 (s.readReg64 (.gpr n)) (s.readReg64 rt1)).write64
          (s.readReg64 (.gpr n) + 8#64) (s.readReg64 rt2))).writeReg64 (.gpr n)
          (s.readReg64 (.gpr n) + off)).advancePC := rfl
    rw [e]
    exact ag_adv (ag_wx (ag_mem h _ (by simp only [A.den, M.den, ← h.m, hb, rdX_ok h ha, rdX_ok h hb']))
      hs (by simp only [A.den, hb]))
  · cases hs

theorem snd_ldr {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {w : RegWidth} {sz : MemWidth}
    {signed : Bool} {rt : Reg} {addr : AddrMode} (hs : sLdr w sz signed rt addr σ = some σ') :
    Agree s0 (eff (.ldr w sz signed rt addr) s) σ' := by
  unfold sLdr at hs
  split at hs
  · rename_i n off
    split at hs
    · cases hs
    rename_i hn
    have hb : s.readReg64 (.gpr n) = (σ.x n).den s0 := rdX_ok h (r := .gpr n) (by simp [rdX, hn])
    have e : eff (.ldr .W64 .X64 false rt (.Offset (.gpr n) off)) s =
        (s.writeReg64 rt (s.mem.read64 (s.readReg64 (.gpr n) + off))).advancePC := rfl
    rw [e]
    exact ag_adv (ag_wx h hs (by simp only [A.den, M.den, addOff_den, ← h.m, hb]))
  · rename_i n off
    split at hs
    · cases hs
    rename_i hn
    have hb : s.readReg64 (.gpr n) = (σ.x n).den s0 := rdX_ok h (r := .gpr n) (by simp [rdX, hn])
    obtain ⟨σ0, h0, hs⟩ := Option.bind_eq_some_iff.mp hs
    have e : eff (.ldr .W32 .B8 false rt (.PreIndex (.gpr n) off)) s =
        ((s.writeReg64 (.gpr n) (s.readReg64 (.gpr n) + off)).writeReg64 rt
          (ldb s.mem (s.readReg64 (.gpr n) + off))).advancePC := rfl
    rw [e]
    exact ag_adv (ag_wx (ag_wx h h0 (by simp only [A.den, hb])) hs (by simp only [A.den, M.den, ← h.m, hb]))
  · cases hs

theorem snd_str {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {sz : MemWidth} {rt : Reg} {addr : AddrMode}
    (hs : sStr sz rt addr σ = some σ') : Agree s0 (eff (.str sz rt addr) s) σ' := by
  unfold sStr at hs
  split at hs
  · rename_i n off
    split at hs
    · cases hs
    rename_i hn
    have hb : s.readReg64 (.gpr n) = (σ.x n).den s0 := rdX_ok h (r := .gpr n) (by simp [rdX, hn])
    obtain ⟨a, ha, hs⟩ := Option.bind_eq_some_iff.mp hs
    have e : eff (.str .B8 rt (.PostIndex (.gpr n) off)) s =
        ((s.setMem (s.mem.writeSized .B8 (s.readReg64 (.gpr n)) (s.readReg64 rt))).writeReg64 (.gpr n)
          (s.readReg64 (.gpr n) + off)).advancePC := rfl
    rw [e]
    exact ag_adv (ag_wx (ag_mem h _ (by simp only [A.den, M.den, ← h.m, hb, rdX_ok h ha])) hs
      (by simp only [A.den, hb]))
  · cases hs

theorem ldRegs_ok {s0 : State} (m : M) (mem : Memory) (hm : mem = m.den s0) (b : A) :
    ∀ (k : Nat) (vt : BitVec 5) (off : BitVec 64) (s : State) (σ : SSt) (ea : BitVec 64),
      Agree s0 s σ → ea = b.den s0 + off →
      Agree s0 (simdLoadRegs .Q128 mem k vt ea s) (ldRegs m k vt b off σ)
  | 0, _, _, _, _, _, h, _ => h
  | k + 1, vt, off, s, σ, ea, h, he => by
    rw [simdLoadRegs, ldRegs]
    refine ldRegs_ok m mem hm b k (vt + 1#5) (off + 16#64) _ _ _ (ag_wv h vt _ ?_) ?_
    · simp only [E.den, addOff_den, ← hm, ← he]; rfl
    · rw [he, BitVec.add_assoc]

theorem stRegs_ok {s0 : State} (rd : BitVec 5 → BitVec 128) (vals : BitVec 5 → E)
    (hv : ∀ j, rd j = (vals j).den s0) (b : A) :
    ∀ (k : Nat) (vt : BitVec 5) (off : BitVec 64) (mem : Memory) (me : M) (ea : BitVec 64),
      mem = me.den s0 → ea = b.den s0 + off →
      simdStoreRegs .Q128 rd k vt ea mem = (stRegs vals k vt b off me).den s0
  | 0, _, _, _, _, _, hm, _ => hm
  | k + 1, vt, off, mem, me, ea, hm, he => by
    rw [simdStoreRegs, stRegs]
    refine stRegs_ok rd vals hv b k (vt + 1#5) (off + 16#64) _ _ _ ?_ ?_
    · simp only [M.den, addOff_den, ← hm, ← he, ← hv]; rfl
    · rw [he, BitVec.add_assoc]

theorem snd_multi {s0 s : State} {σ σ' : SSt} (h : Agree s0 s σ) {isLoad q : Bool} {size : BitVec 2}
    {nregs : Nat} {rn : Reg} {postIdx : Bool} {rm vt : BitVec 5}
    (hs : sMulti isLoad q nregs rn postIdx rm vt σ = some σ') :
    Agree s0 (eff (.simdLdSt1Multi isLoad q size nregs rn postIdx rm vt) s) σ' := by
  unfold sMulti at hs
  split at hs
  · rename_i n
    split at hs
    · cases hs
    rename_i hn
    have hb : s.readReg64 (.gpr n) = (σ.x n).den s0 := rdX_ok h (r := .gpr n) (by simp [rdX, hn])
    cases hs
    have e : eff (.simdLdSt1Multi true true size nregs (.gpr n) false rm vt) s =
        (simdLoadRegs .Q128 s.mem nregs vt (s.readReg64 (.gpr n)) s).advancePC := rfl
    rw [e]
    exact ag_adv (ldRegs_ok _ _ h.m _ _ _ _ _ _ _ h (by rw [hb, BitVec.add_zero]))
  · rename_i n
    split at hs
    · cases hs
    rename_i hn
    simp only [not_or, not_not] at hn
    obtain ⟨hn, hrm⟩ := hn
    subst hrm
    have hb : s.readReg64 (.gpr n) = (σ.x n).den s0 := rdX_ok h (r := .gpr n) (by simp [rdX, hn])
    have e : eff (.simdLdSt1Multi true true size nregs (.gpr n) true 31#5 vt) s =
        ((simdLoadRegs .Q128 s.mem nregs vt (s.readReg64 (.gpr n)) s).writeReg64 (.gpr n)
          (s.readReg64 (.gpr n) + BitVec.ofNat 64 (nregs * 16))).advancePC := rfl
    rw [e]
    refine ag_adv (ag_wx (ldRegs_ok _ _ h.m _ _ _ _ _ _ _ h (by rw [hb, BitVec.add_zero])) hs ?_)
    simp only [A.den, hb]
  · rename_i n
    split at hs
    · cases hs
    rename_i hn
    simp only [not_or, not_not] at hn
    obtain ⟨hn, hrm⟩ := hn
    subst hrm
    have hb : s.readReg64 (.gpr n) = (σ.x n).den s0 := rdX_ok h (r := .gpr n) (by simp [rdX, hn])
    have e : eff (.simdLdSt1Multi false true size nregs (.gpr n) true 31#5 vt) s =
        ((s.setMem (simdStoreRegs .Q128 s.readVReg128 nregs vt (s.readReg64 (.gpr n)) s.mem)).writeReg64
          (.gpr n) (s.readReg64 (.gpr n) + BitVec.ofNat 64 (nregs * 16))).advancePC := rfl
    rw [e]
    refine ag_adv (ag_wx (ag_mem h _ ?_) hs ?_)
    · exact stRegs_ok _ _ h.v _ _ _ _ _ _ _ h.m (by rw [hb, BitVec.add_zero])
    · simp only [A.den, hb]
  · cases hs

/-! ## One instruction, a block -/

theorem sound1 {i : Instr} {s0 s : State} {σ σ' : SSt} (hs : sstep i σ = some σ')
    (h : Agree s0 s σ) : Agree s0 (eff i s) σ' := by
  cases i
  case simdThreeSame => exact snd_three h hs
  case simdTwoRegMisc => exact snd_two h hs
  case simdImmShift => exact snd_shift h hs
  case simdExt => exact snd_ext h hs
  case simdPermute => exact snd_perm h hs
  case simdTbl => exact snd_tbl h hs
  case simdInsDup => exact snd_ins h hs
  case simdLdSt1Multi => exact snd_multi h hs
  case addSubCarry => exact snd_carry h hs
  case addSubShift => exact snd_addShift h hs
  case addSubImm => exact snd_imm h hs
  case logicalImm => exact snd_logImm h hs
  case logicalShift => exact snd_logShift h hs
  case moveWide => exact snd_movz h hs
  case bitfield => exact snd_bf h hs
  case extr => exact snd_extr h hs
  case dataProc3 => exact snd_dp3 h hs
  case condSelect => exact snd_csel h hs
  case nop => cases hs; exact ag_adv h
  case ldp => exact snd_ldp h hs
  case stp => exact snd_stp h hs
  case ldr => exact snd_ldr h hs
  case str => exact snd_str h hs
  all_goals cases hs

theorem run_sound {s0 : State} : ∀ (is : List Instr) (s : State) (σ σ' : SSt),
    run is σ = some σ' → Agree s0 s σ → Agree s0 (runI is s) σ'
  | [], s, σ, σ', hr, h => by cases hr; exact h
  | i :: is, s, σ, σ', hr, h => by
    obtain ⟨σ1, h1, h2⟩ := Option.bind_eq_some_iff.mp hr
    exact run_sound is (eff i s) σ1 σ' h2 (sound1 h1 h)

theorem run_agree {is : List Instr} {σ : SSt} (hr : run is init = some σ) (s : State) :
    Agree s (runI is s) σ := run_sound is s init σ hr (agree_init s)

/-! ## Snapshots (for the generated files)

`snap σ` lists the 32 vector expressions, the 32 general-register expressions, the memory and the
flags; one `decide +kernel` evaluates `run` once and compares the whole snapshot. -/

theorem snap_v {σ : SSt} {V : List E} {X : List A} {m : M} {f : Option (A × A × C)}
    (h : snap σ = (V, X, m, f)) (j : Nat) (hj : j < 32) : σ.v (BitVec.ofNat 5 j) = V.getD j (.lit 0#128) := by
  have := congrArg (fun t => t.1.getD j (.lit 0#128)) h
  simp only [snap] at this
  rw [← this, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
  rfl

theorem snap_x {σ : SSt} {V : List E} {X : List A} {m : M} {f : Option (A × A × C)}
    (h : snap σ = (V, X, m, f)) (j : Nat) (hj : j < 32) : σ.x (BitVec.ofNat 5 j) = X.getD j (.lit 0#64) := by
  have := congrArg (fun t => t.2.1.getD j (.lit 0#64)) h
  simp only [snap] at this
  rw [← this, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
  rfl

theorem snap_m {σ : SSt} {V : List E} {X : List A} {m : M} {f : Option (A × A × C)}
    (h : snap σ = (V, X, m, f)) : σ.m = m := congrArg (fun t => t.2.2.1) h

theorem snap_f {σ : SSt} {V : List E} {X : List A} {m : M} {f : Option (A × A × C)}
    (h : snap σ = (V, X, m, f)) : σ.f = f := congrArg (fun t => t.2.2.2) h

/-- From one evaluation: the block runs symbolically, with snapshot `t`. -/
theorem of_snap {is : List Instr} {t : List E × List A × M × Option (A × A × C)}
    (h : (run is init).map snap = some t) :
    ∃ σ, run is init = some σ ∧ snap σ = t := by
  cases e : run is init with
  | none => rw [e] at h; cases h
  | some σ => rw [e] at h; exact ⟨σ, rfl, Option.some.inj h⟩

end T
end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.FinARegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `FinA`
(function offsets 0xe70 to 0xe84 of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.FinASeg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

theorem run_eq : T.run iFinA T.init = some sym ∧ T.snap sym = (V, X, Mm, F) := by
  obtain ⟨σ, h1, h2⟩ := T.of_snap (is := iFinA) (t := (V, X, Mm, F)) (by decide +kernel)
  unfold sym; rw [h1]; exact ⟨rfl, h2⟩

theorem agree (s : State) : T.Agree s (runI iFinA s) sym := T.run_agree run_eq.1 s

theorem out_x8 (s : State) : (runI iFinA s).regs.regs 8#5 =
    (adcV (s.regs.regs 8#5) (umovL 64 0 (s.vregs.regs 31#5)) false) := by
  rw [(agree s).x, T.snap_x run_eq.2 8 (by decide)]
  show T.A.den s (.adc (.reg 8#5) (.lane 64 0 (.v 31#5)) (.lit false)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_x9 (s : State) : (runI iFinA s).regs.regs 9#5 =
    (adcV (s.regs.regs 9#5) (umovL 64 1 (s.vregs.regs 31#5)) (adcC (s.regs.regs 8#5) (umovL 64 0 (s.vregs.regs 31#5)) false)) := by
  rw [(agree s).x, T.snap_x run_eq.2 9 (by decide)]
  show T.A.den s (.adc (.reg 9#5) (.lane 64 1 (.v 31#5)) (.carry (.reg 8#5) (.lane 64 0 (.v 31#5)) (.lit false))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_x10 (s : State) : (runI iFinA s).regs.regs 10#5 =
    (adcV (s.regs.regs 10#5) (s.regs.regs 15#5) (adcC (s.regs.regs 9#5) (umovL 64 1 (s.vregs.regs 31#5)) (adcC (s.regs.regs 8#5) (umovL 64 0 (s.vregs.regs 31#5)) false))) := by
  rw [(agree s).x, T.snap_x run_eq.2 10 (by decide)]
  show T.A.den s (.adc (.reg 10#5) (.reg 15#5) (.carry (.reg 9#5) (.lane 64 1 (.v 31#5)) (.carry (.reg 8#5) (.lane 64 0 (.v 31#5)) (.lit false)))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

/-- The general registers the part writes are among `[8#5, 9#5, 10#5, 11#5, 12#5]`. -/
theorem x_keep (s : State) (r : BitVec 5) (h : r ∉ ([8#5, 9#5, 10#5, 11#5, 12#5] : List (BitVec 5))) :
    (runI iFinA s).regs.regs r = s.regs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([8#5, 9#5, 10#5, 11#5, 12#5] : List (BitVec 5)) →
      X.getD k.val (.lit 0#64) = .reg (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).x, e, T.snap_x run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

/-- The vector registers the part writes are among `[]`. -/
theorem v_keep (s : State) (r : BitVec 5) (h : r ∉ ([] : List (BitVec 5))) :
    (runI iFinA s).vregs.regs r = s.vregs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([] : List (BitVec 5)) →
      V.getD k.val (.lit 0#128) = .v (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).v, e, T.snap_v run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

theorem out_mem (s : State) : (runI iFinA s).mem =
    s.mem := by
  rw [(agree s).m, T.snap_m run_eq.2]
  show T.M.den s .init = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

end AeadNoLeaksK10Kern.FinASeg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.FinCChain
/-! Generated by `gen.py`: segment `FinC`, function offsets 0xeec to 0xf24 of
`chacha20_poly1305_open` (text offsets 0x502c to 0x5064). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem sFinC : Slice 20524 wFinC := by unfold Slice wFinC; decide +kernel
theorem dFinC : wFinC.map decode = iFinC.map some := by decide +kernel
theorem gFinC : ∀ i ∈ iFinC, Good i := by
  unfold iFinC
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_multi _ _ _ _ _ _ _ _
    | exact good_ldpx _ _ _
    | exact good_stpx _ _ _
    | exact good_ldrx _ _ _ _
    | exact good_strx _ _ _
theorem chainFinC (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hT : Wr s.mem (baseVal s (some 5#5)) 16)
    (h : ∀ d : BitVec 5 → Nat, Rel [5#5] s d (runI iFinC s) → d 5#5 = 0 → Q (runI iFinC s)) :
    chain Q iFinC s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [5#5] iFinC (fun _ => 0) d acc ∧ (d 5#5 = 0) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iFinC
      exact
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_stpx_off 0x08#5 0x09#5 0x05#5 0x0000000000000000#64 (by decide) (by decide)) <|
      Sim.nil _ _))))))))))))))), ?val, ?perm⟩
    case val => exact rfl
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | exact hT.perm (by decide)
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r hd)

theorem reachFinC {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 20524) (hal : s.spAligned = true)
    (hT : Wr s.mem (baseVal s (some 5#5)) 16)
    (h : (runI iFinC s).status = .Running →
      (runI iFinC s).pc = pl.base + BitVec.ofNat 64 20580 →
      (P pl ex).CodeLoaded (runI iFinC s).mem → (runI iFinC s).sp = s.sp →
      Mono s.mem (runI iFinC s).mem → Reach cpu (P pl ex) (runI iFinC s) Q)
    (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  refine reach_block' hcpu hP sFinC dFinC gFinC (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainFinC s _ hal hT (fun _ r _ => fun a b c => h a b c r.sp r.mono)

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.FinCRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `FinC`
(function offsets 0xeec to 0xf24 of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.FinCSeg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

theorem run_eq : T.run iFinC T.init = some sym ∧ T.snap sym = (V, X, Mm, F) := by
  obtain ⟨σ, h1, h2⟩ := T.of_snap (is := iFinC) (t := (V, X, Mm, F)) (by decide +kernel)
  unfold sym; rw [h1]; exact ⟨rfl, h2⟩

theorem agree (s : State) : T.Agree s (runI iFinC s) sym := T.run_agree run_eq.1 s

/-- The general registers the part writes are among `[8#5, 9#5, 10#5, 11#5, 12#5, 13#5]`. -/
theorem x_keep (s : State) (r : BitVec 5) (h : r ∉ ([8#5, 9#5, 10#5, 11#5, 12#5, 13#5] : List (BitVec 5))) :
    (runI iFinC s).regs.regs r = s.regs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([8#5, 9#5, 10#5, 11#5, 12#5, 13#5] : List (BitVec 5)) →
      X.getD k.val (.lit 0#64) = .reg (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).x, e, T.snap_x run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

theorem out_mem (s : State) : (runI iFinC s).mem =
    (Memory.write64 (Memory.write64 s.mem (s.regs.regs 5#5) (adcV (cselF .CS (s.regs.regs 10#5) (~~~0x0000000000000003#64) (adcC (s.regs.regs 9#5) (~~~(0#64 - (s.regs.regs 15#5))) (adcC (s.regs.regs 8#5) ((0x005#12).zeroExtend 64) false)) (adcV (s.regs.regs 8#5) ((0x005#12).zeroExtend 64) false) (s.regs.regs 8#5)) (umovL 64 0 (s.vregs.regs 27#5)) false)) ((s.regs.regs 5#5) + 8#64) (adcV (cselF .CS (s.regs.regs 10#5) (~~~0x0000000000000003#64) (adcC (s.regs.regs 9#5) (~~~(0#64 - (s.regs.regs 15#5))) (adcC (s.regs.regs 8#5) ((0x005#12).zeroExtend 64) false)) (adcV (s.regs.regs 9#5) (~~~(0#64 - (s.regs.regs 15#5))) (adcC (s.regs.regs 8#5) ((0x005#12).zeroExtend 64) false)) (s.regs.regs 9#5)) (umovL 64 1 (s.vregs.regs 27#5)) (adcC (cselF .CS (s.regs.regs 10#5) (~~~0x0000000000000003#64) (adcC (s.regs.regs 9#5) (~~~(0#64 - (s.regs.regs 15#5))) (adcC (s.regs.regs 8#5) ((0x005#12).zeroExtend 64) false)) (adcV (s.regs.regs 8#5) ((0x005#12).zeroExtend 64) false) (s.regs.regs 8#5)) (umovL 64 0 (s.vregs.regs 27#5)) false))) := by
  rw [(agree s).m, T.snap_m run_eq.2]
  show T.M.den s (.w64 (.w64 .init (.reg 5#5) (.adc (.csel .CS (.reg 10#5) (.not (.lit 0x0000000000000003#64)) (.carry (.reg 9#5) (.not (.sub (.lit 0#64) (.reg 15#5))) (.carry (.reg 8#5) (.lit ((0x005#12).zeroExtend 64)) (.lit false))) (.adc (.reg 8#5) (.lit ((0x005#12).zeroExtend 64)) (.lit false)) (.reg 8#5)) (.lane 64 0 (.v 27#5)) (.lit false))) (.add (.reg 5#5) 8#64) (.adc (.csel .CS (.reg 10#5) (.not (.lit 0x0000000000000003#64)) (.carry (.reg 9#5) (.not (.sub (.lit 0#64) (.reg 15#5))) (.carry (.reg 8#5) (.lit ((0x005#12).zeroExtend 64)) (.lit false))) (.adc (.reg 9#5) (.not (.sub (.lit 0#64) (.reg 15#5))) (.carry (.reg 8#5) (.lit ((0x005#12).zeroExtend 64)) (.lit false))) (.reg 9#5)) (.lane 64 1 (.v 27#5)) (.carry (.csel .CS (.reg 10#5) (.not (.lit 0x0000000000000003#64)) (.carry (.reg 9#5) (.not (.sub (.lit 0#64) (.reg 15#5))) (.carry (.reg 8#5) (.lit ((0x005#12).zeroExtend 64)) (.lit false))) (.adc (.reg 8#5) (.lit ((0x005#12).zeroExtend 64)) (.lit false)) (.reg 8#5)) (.lane 64 0 (.v 27#5)) (.lit false)))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

end AeadNoLeaksK10Kern.FinCSeg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Kern.ChachaMath
/-! # ChaCha20 (RFC 8439) facts for the AArch64 AEAD kernels

The double round on sixteen named words, the block function as rows of four lanes, the bytes of a
vector register, and how `chacha20_encrypt` splits into 64-byte blocks and 16-byte rows. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace AeadNoLeaksK10Kern

open Arm64 ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-! ## The double round -/

/-! ## Bytes of a vector register (little-endian, as `ST1`/`STR Q` store it) -/

theorem vbytes_length (v : BitVec 128) : (vbytes v).length = 16 := by simp [vbytes]

theorem vbytes_xor (x y : BitVec 128) : vbytes (x ^^^ y) = xorBytes (vbytes x) (vbytes y) := by
  unfold vbytes xorBytes
  rw [List.zipWith_map]
  simp only [List.zipWith_self]
  congr 1; funext i
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp [hj]

/-! ## `chacha20_encrypt` by blocks -/

/-! ## The NEON rounds

`qrH`: one quarter round on rows `A B C D` of one block held horizontally (one row per register),
then the `ext` rotations of the source (`sb`, `sd`: 4/12 for the column half, 12/4 for the diagonal
half). `qr4`: one quarter round on four blocks held vertically (lane `j` of every register is block
`j`); `vdbl`: a double round on sixteen such registers. -/

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Kern.PolyMath
/-! # Poly1305 message accounting for the AEAD kernels

`accumulate` (RFC 8439's loop) over a message cut into 16-byte blocks, the AEAD's padded message,
and the final reduction modulo `2^130 - 5`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK10Kern

open ChachaPolyBoringssl Poly1305Boringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem leBytesToNum_lt (x : List (BitVec 8)) : leBytesToNum x < 256 ^ x.length := by
  induction x with
  | nil => simp [leBytesToNum]
  | cons b x ih =>
    simp only [leBytesToNum, List.foldr_cons, List.length_cons] at *
    have := b.isLt
    rw [Nat.pow_succ]
    have h2 : (List.foldr (fun b acc => b.toNat + 256 * acc) 0 x + 1) * 256 ≤ 256 ^ x.length * 256 :=
      Nat.mul_le_mul_right _ ih
    simp only [Nat.add_mul] at h2
    simp at this
    omega

/-- `accumulate` of a nonempty message depends on the start only modulo `p`. -/
theorem accumulate_mod (r a a' : Nat) (m : List (BitVec 8)) (hm : m ≠ []) (h : a % p1305 = a' % p1305) :
    accumulate r a m = accumulate r a' m := by
  unfold accumulate
  have hpos : 0 < (m.length + 15) / 16 := by
    have : 0 < m.length := List.length_pos_iff.mpr hm
    omega
  obtain ⟨n, hn⟩ : ∃ n, (m.length + 15) / 16 = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
  rw [hn, List.range_succ_eq_map, List.foldl_cons, List.foldl_cons]
  congr 1
  simp only [Nat.mul_zero, List.drop_zero]
  rw [Nat.mul_mod, Nat.add_mod, h, ← Nat.add_mod, ← Nat.mul_mod]

theorem accumulate_mod_p (r a : Nat) (m : List (BitVec 8)) (hm : m ≠ []) :
    accumulate r a m = accumulate r (a % p1305) m :=
  accumulate_mod r a _ m hm (Nat.mod_mod _ _).symm

theorem numTo8LeBytes_length (n : Nat) : (numTo8LeBytes n).length = 8 := by simp [numTo8LeBytes]

/-- The accumulator after all blocks: `accumulate` of a nonempty message is reduced. -/
theorem accumulate_lt (r a : Nat) (M : List (BitVec 8)) (hM : M ≠ []) : accumulate r a M < p1305 := by
  rw [accumulate_mod_p r a M hM]
  unfold accumulate
  have hpos : 0 < (M.length + 15) / 16 := by
    have : 0 < M.length := List.length_pos_iff.mpr hM
    omega
  obtain ⟨n, hn⟩ : ∃ n, (M.length + 15) / 16 = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
  rw [hn, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  exact Nat.mod_lt _ (by unfold p1305; decide)

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Kern.PolyRegs
/-! # Poly1305 register arithmetic of the AEAD kernels around `poly_mul`

`poly_add` (`adds x8, x8, m0; adcs x9, x9, m1; adc x10, x10, x15` with `x15 = 1`) adds a 16-byte
block and `2^128` exactly; the final reduction (`adds x11, x8, #5; sbcs x12, x9, -1; sbcs x13, x10, 3;
csel .. hs`) leaves `acc mod p` in its low 128 bits; `adds/adcs` with `s` gives the tag. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK10Kern

open Arm64 AeadNoLeaksK10Fw Poly1305Boringssl

theorem adcV_toNat (x y : BitVec 64) (c : Bool) :
    (adcV x y c).toNat = (x.toNat + y.toNat + c.toNat) % 2 ^ 64 := awc_fst x y c

theorem adcC_toNat (x y : BitVec 64) (c : Bool) :
    (adcC x y c).toNat = (x.toNat + y.toNat + c.toNat) / 2 ^ 64 := awc_snd x y c

/-- `poly_add` of the block `m0 + 2^64 m1` (with the `2^128` bit through `x15 = 1`). -/
theorem polyAdd_val (a0 a1 a2 m0 m1 one : BitVec 64) (h2 : a2.toNat ≤ 4) (h1 : one.toNat = 1) :
    (adcV a2 one (adcC a1 m1 (adcC a0 m0 false))).toNat ≤ 6 ∧
    acc3 (adcV a0 m0 false) (adcV a1 m1 (adcC a0 m0 false)) (adcV a2 one (adcC a1 m1 (adcC a0 m0 false))) =
      acc3 a0 a1 a2 + (m0.toNat + 2 ^ 64 * m1.toNat) + 2 ^ 128 := by
  unfold acc3
  have e0 := adcV_toNat a0 m0 false
  have c0 := adcC_toNat a0 m0 false
  have e1 := adcV_toNat a1 m1 (adcC a0 m0 false)
  have c1 := adcC_toNat a1 m1 (adcC a0 m0 false)
  have e2 := adcV_toNat a2 one (adcC a1 m1 (adcC a0 m0 false))
  have b0 := a0.isLt; have b1 := a1.isLt; have b3 := m0.isLt; have b4 := m1.isLt
  generalize adcC a0 m0 false = k0 at *
  generalize adcC a1 m1 k0 = k1 at *
  have hk0 : k0.toNat ≤ 1 := Bool.toNat_le k0
  have hk1 : k1.toNat ≤ 1 := Bool.toNat_le k1
  simp only [Bool.toNat_false, Nat.add_zero, Nat.reducePow] at *
  omega

/-- The final reduction: with `x10 ≤ 4` (so `acc < 2 p`), the selected low limbs are those of
`acc mod p`. `y1` and `y2` are the subtrahends' complements (`~(-1) = 0`, `~3 = 2^64 - 4`). -/
theorem finalReduce_val (a0 a1 a2 y1 y2 : BitVec 64) (h2 : a2.toNat ≤ 4) (hy1 : y1.toNat = 0)
    (hy2 : y2.toNat = 2 ^ 64 - 4) (five : BitVec 64) (h5 : five.toNat = 5) :
    let c0 := adcC a0 five false
    let c1 := adcC a1 y1 c0
    let c2 := adcC a2 y2 c1
    (if c2 = true then adcV a0 five false else a0).toNat +
      2 ^ 64 * (if c2 = true then adcV a1 y1 c0 else a1).toNat =
      acc3 a0 a1 a2 % p1305 % 2 ^ 128 := by
  intro c0 c1 c2
  unfold acc3 p1305
  have e0 := adcV_toNat a0 five false
  have k0 := adcC_toNat a0 five false
  have e1 := adcV_toNat a1 y1 c0
  have k1 := adcC_toNat a1 y1 c0
  have k2 := adcC_toNat a2 y2 c1
  have b0 := a0.isLt; have b1 := a1.isLt
  have hc0 : c0.toNat ≤ 1 := Bool.toNat_le c0
  have hc1 : c1.toNat ≤ 1 := Bool.toNat_le c1
  have hc2 : c2.toNat ≤ 1 := Bool.toNat_le c2
  simp only [Bool.toNat_false, Nat.add_zero, Nat.reducePow] at *
  rw [h5] at e0 k0; rw [hy1] at e1 k1; rw [hy2] at k2
  simp only [Nat.reducePow, Nat.reduceSub] at *
  change c0.toNat = _ at k0; change c1.toNat = _ at k1; change c2.toNat = _ at k2
  cases hc : c2
  · rw [hc] at k2; simp only [Bool.toNat_false, Bool.false_eq_true, ↓reduceIte] at k2 ⊢
    have hlt : a0.toNat + 18446744073709551616 * a1.toNat + 340282366920938463463374607431768211456 * a2.toNat <
        1361129467683753853853498429727072845819 := by
      rcases Nat.lt_or_ge a2.toNat 3 with h | h
      · omega
      · have : c1.toNat = 0 := by omega
        have : a2.toNat = 3 := by omega
        rcases Nat.lt_or_ge c0.toNat 1 with h' | h'
        · omega
        · omega
    rw [Nat.mod_eq_of_lt hlt]; omega
  · rw [hc] at k2; simp only [Bool.toNat_true, ↓reduceIte] at k2 ⊢
    have hge : 1361129467683753853853498429727072845819 ≤
        a0.toNat + 18446744073709551616 * a1.toNat + 340282366920938463463374607431768211456 * a2.toNat := by
      rcases Nat.lt_or_ge a2.toNat 4 with h | h
      · have : c1.toNat = 1 := by omega
        have : a2.toNat = 3 := by omega
        have : c0.toNat = 1 := by omega
        omega
      · omega
    have hlt : a0.toNat + 18446744073709551616 * a1.toNat + 340282366920938463463374607431768211456 * a2.toNat <
        2 * 1361129467683753853853498429727072845819 := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (Nat.sub_lt_left_of_lt_add hge (by omega))]
    have hD0 := hge
    generalize hD : a0.toNat + 18446744073709551616 * a1.toNat + 340282366920938463463374607431768211456 * a2.toNat
      - 1361129467683753853853498429727072845819 = D at hge hlt ⊢
    have := Nat.div_add_mod D 340282366920938463463374607431768211456
    have := Nat.mod_lt D (show 0 < 340282366920938463463374607431768211456 by decide)
    omega

/-- Adding `s`: the two low limbs of `f + s`. -/
theorem addS_val (f0 f1 s0 s1 : BitVec 64) :
    (adcV f0 s0 false).toNat + 2 ^ 64 * (adcV f1 s1 (adcC f0 s0 false)).toNat =
      (f0.toNat + 2 ^ 64 * f1.toNat + (s0.toNat + 2 ^ 64 * s1.toNat)) % 2 ^ 128 := by
  have e0 := adcV_toNat f0 s0 false
  have k0 := adcC_toNat f0 s0 false
  have e1 := adcV_toNat f1 s1 (adcC f0 s0 false)
  have b0 := f0.isLt; have b1 := f1.isLt; have b2 := s0.isLt; have b3 := s1.isLt
  generalize adcC f0 s0 false = k at *
  have hk : k.toNat ≤ 1 := Bool.toNat_le k
  simp only [Bool.toNat_false, Nat.add_zero, Nat.reducePow] at *
  omega

/-- `num_to_16_le_bytes` sees only the value modulo `2^128`. -/
theorem numTo16LeBytes_mod (a : Nat) : numTo16LeBytes (a % 2 ^ 128) = numTo16LeBytes a := by
  simp only [numTo16LeBytes, List.map_inj_left, List.mem_range]
  intro i hi
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  have h : 2 ^ 128 = 256 ^ i * (256 * 256 ^ (15 - i)) := by
    rw [← Nat.pow_succ', ← Nat.pow_add]
    rw [show (256 : Nat) = 2 ^ 8 by rfl, ← Nat.pow_mul]; congr 1; omega
  rw [h, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]

/-- The tag the kernels store: from `A ≡ accumulate r 0 msg`, the reduced limbs `f` of `A`, and
`s = s0 + 2^64 s1`. -/
theorem tag_bytes (A r : Nat) (msg : List (BitVec 8)) (hm : msg ≠ [])
    (hA : A % p1305 = accumulate r 0 msg % p1305) (f0 f1 s0 s1 : BitVec 64)
    (hf : f0.toNat + 2 ^ 64 * f1.toNat = A % p1305 % 2 ^ 128) :
    numTo16LeBytes ((adcV f0 s0 false).toNat + 2 ^ 64 * (adcV f1 s1 (adcC f0 s0 false)).toNat) =
      numTo16LeBytes (accumulate r 0 msg + (s0.toNat + 2 ^ 64 * s1.toNat)) := by
  have hA' : A % p1305 = accumulate r 0 msg := by rw [hA, Nat.mod_eq_of_lt (accumulate_lt r 0 msg hm)]
  rw [addS_val, hf, hA', ← numTo16LeBytes_mod (accumulate r 0 msg + _)]
  congr 1
  generalize accumulate r 0 msg = X
  generalize s0.toNat + 2 ^ 64 * s1.toNat = S
  omega

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Kern.FinMath
/-! # The finalize block of both kernels, as values

`poly_add_vec LEN_STORE; poly_mul` is a Poly1305 block of the lengths block; then the final
reduction (`neg x12, x15; orr x13, xzr, #3; adds x11, x8, #5; sbcs x12, x9, x12; sbcs x13, x10, x13;
csel .. hs`) and `+ S` (`v27`), stored by `stp x8, x9, [x5]`: the two stored words are the 16 tag
bytes. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK10Kern

open Arm64 AeadNoLeaksK10Fw Poly1305Boringssl

/-- The lengths vector `ofNat a ‖ ofNat b` (`v31.d[1] = a`, `v31.d[0] = b`). -/
theorem append64_toNat (a b : Nat) :
    (BitVec.ofNat 64 a ++ BitVec.ofNat 64 b).toNat = b % 2 ^ 64 + 2 ^ 64 * (a % 2 ^ 64) := by
  rw [BitVec.toNat_append, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have hb : b % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  rw [Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hb]
  omega

theorem extract8_toNat {w : Nat} (v : BitVec w) (i : Nat) :
    v.extractLsb' (8 * i) 8 = BitVec.ofNat 8 (v.toNat / 256 ^ i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [show (256 : Nat) ^ i = 2 ^ (8 * i) by rw [Nat.pow_mul]]

/-- The two stored words are the 16 little-endian bytes of `lo + 2^64 hi`. -/
theorem unpack64_pair (lo hi : BitVec 64) :
    unpack64 lo ++ unpack64 hi = numTo16LeBytes (lo.toNat + 2 ^ 64 * hi.toNat) := by
  have hl := lo.isLt; have hh := hi.isLt
  apply List.ext_getElem
  · simp [numTo16LeBytes]
  · intro i h1 h2
    simp only [unpack64_length, List.length_append] at h1
    simp only [numTo16LeBytes, List.getElem_map, List.getElem_range]
    rw [List.getElem_append]
    split
    · rename_i hi8
      have hi8' : i < 8 := by simpa using hi8
      rw [unpack64_getElem lo i hi8', extract8_toNat]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat]
      clear h1 h2 hi8
      interval_cases i <;> omega
    · rename_i hi8
      have hi16 : i < 16 := by simpa [numTo16LeBytes] using h2
      have hi8' : 8 ≤ i := by simpa using hi8
      simp only [unpack64_length]
      rw [unpack64_getElem hi (i - 8) (by omega), extract8_toNat]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat]
      clear h1 h2 hi8
      interval_cases i <;> omega

theorem umovL_pair (w : BitVec 128) :
    (umovL 64 0 w).toNat + 2 ^ 64 * (umovL 64 1 w).toNat = w.toNat := by
  simp only [umovL, getSimdLane, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hm : ((1#128 <<< 64) - 1#128).toNat = 2 ^ 64 - 1 := by decide
  rw [hm, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
  have := w.isLt
  simp only [Nat.zero_mul, Nat.pow_zero, Nat.div_one, Nat.one_mul]
  omega

/-- The finalize after `poly_mul`: from `x8–x10 ≡ accumulate r 0 msg` (`x10 ≤ 4`), `x15 = 1` and
`v27 = s`, the two words `stp` stores are the bytes of `accumulate r 0 msg + s` (the tag). -/
theorem fin_words (a0 a1 a2 one : BitVec 64) (v27 : BitVec 128) (rN sN : Nat) (msg : List (BitVec 8))
    (hm : msg ≠ []) (h10 : a2.toNat ≤ 4) (h15 : one = 1#64)
    (hacc : acc3 a0 a1 a2 % p1305 = accumulate rN 0 msg % p1305)
    (hv : v27 = BitVec.ofNat 128 sN) (hs : sN < 2 ^ 128) :
    unpack64 (adcV (cselF .CS a2 (~~~0x0000000000000003#64) (adcC a1 (~~~(0#64 - one)) (adcC a0 ((0x005#12).zeroExtend 64) false)) (adcV a0 ((0x005#12).zeroExtend 64) false) a0) (umovL 64 0 v27) false) ++
    unpack64 (adcV (cselF .CS a2 (~~~0x0000000000000003#64) (adcC a1 (~~~(0#64 - one)) (adcC a0 ((0x005#12).zeroExtend 64) false)) (adcV a1 (~~~(0#64 - one)) (adcC a0 ((0x005#12).zeroExtend 64) false)) a1) (umovL 64 1 v27) (adcC (cselF .CS a2 (~~~0x0000000000000003#64) (adcC a1 (~~~(0#64 - one)) (adcC a0 ((0x005#12).zeroExtend 64) false)) (adcV a0 ((0x005#12).zeroExtend 64) false) a0) (umovL 64 0 v27) false)) =
      numTo16LeBytes (accumulate rN 0 msg + sN) := by
  subst h15
  rw [cselF_cs, cselF_cs, unpack64_pair]
  have hf := finalReduce_val a0 a1 a2 (~~~(0#64 - 1#64)) (~~~0x0000000000000003#64) h10 (by decide) (by decide)
    ((0x005#12).zeroExtend 64) (by decide)
  rw [tag_bytes (acc3 a0 a1 a2) rN msg hm hacc _ _ _ _ hf, umovL_pair, hv, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hs]

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Kern.Frame
/-! # The kernels' shared frame: constants, prologue, epilogue

`kconst`: the 64 bytes of `.rodata` the kernels load first (`CONSTS`, `INC`, `ROL8`, `CLAMP`), readable
from the lent data; the `adrp`/`add` pairs that address it. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK10Kern

open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-! ## One instruction, carrying `CodeLoaded` -/

theorem reach_stepCL {cpu : V2.Cpu} {p : Program} {s0 : State} {pc : BitVec 64}
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    {Q : State → Prop} {i : Instr} {s' : State} (hrun : s0.status = .Running) (hCL : p.CodeLoaded m)
    (hf : p.fetchMem m pc = some i)
    (he : execInstWithSvc (evalSvc p.svc) i (mkS s0 pc r sp ps m v) = s')
    (h : p.CodeLoaded s'.mem → Reach cpu p s' Q)
    (hg : Gate cpu i := by
      first
        | exact Gate.of_has ‹CpuHas _ cpu› (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)
        | exact Gate.of_has (cpuHas_nil cpu) (by first | decide +kernel | (intro b hb; simp [V2.baseReqs] at hb)) (fun rt h => by cases h)) :
    Reach cpu p (mkS s0 pc r sp ps m v) Q := by
  have hst : Step p (mkS s0 pc r sp ps m v) s' := he ▸ Step.exec (by simpa using hrun) (by simpa using hf)
  exact Reach.step hrun hf he (h (codeLoaded_steps (Steps.step hst (Steps.refl _)) hCL)) hg

/-! ## Prologue: `stp x29, x30, [sp, #-80]!; mov x29, sp; stp d8, d9, [sp, #16]; …; stp d14, d15, [sp, #64]` -/

theorem saved_length (r : BitVec 5 → BitVec 64) (v : BitVec 5 → BitVec 128) : (saved r v).length = 80 := by
  simp [saved, unpack64_length]

/-- Two 64-bit stores at offsets `8k` and `8k + 8` of owned bytes. -/
theorem frame_pair {m : Memory} {a : BitVec 64} {fb : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ fb) ∗ F) (k : Nat) (hk : 8 * k + 16 ≤ fb.length) (w1 w2 : BitVec 64) (b : BitVec 64)
    (hb : a + BitVec.ofNat 64 (8 * k) = b) :
    m.canWrite b 8 = true ∧
    m.canWrite (b + 8#64) 8 = true ∧
    (splice (splice fb (8 * k) (unpack64 w1)) (8 * k + 8) (unpack64 w2)).length = fb.length ∧
    ((m.write64 b w1).write64 (b + 8#64) w2 ⊨
      (a ↦ₛ splice (splice fb (8 * k) (unpack64 w1)) (8 * k + 8) (unpack64 w2)) ∗ F) := by
  obtain ⟨c1, h1⟩ := sat_write64' hs (8 * k) (by omega) w1
  have l1 : (splice fb (8 * k) (unpack64 w1)).length = fb.length := splice_length _ _ _ (by simp; omega)
  obtain ⟨c2, h2⟩ := sat_write64' h1 (8 * k + 8) (by omega) w2
  have e : a + BitVec.ofNat 64 (8 * k) + 8#64 = a + BitVec.ofNat 64 (8 * k + 8) := by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat]
  have c2' := (sat_write64' hs (8 * k + 8) (by omega) w2).1
  have l2 := splice_length (splice fb (8 * k) (unpack64 w1)) (unpack64 w2) (8 * k + 8) (by simp; omega)
  subst hb
  rw [e]
  exact ⟨c1, c2', by rw [l2, l1], h2⟩

theorem saved_cells (a : BitVec 64) (r : BitVec 5 → BitVec 64) (v : BitVec 5 → BitVec 128) :
    (a ↦ₛ saved r v) = ((a ↦₆₄ r 29#5) ∗ ((a + 8#64) ↦₆₄ r 30#5) ∗
      ((a + 16#64) ↦₆₄ (v 8#5).truncate 64) ∗ ((a + 24#64) ↦₆₄ (v 9#5).truncate 64) ∗
      ((a + 32#64) ↦₆₄ (v 10#5).truncate 64) ∗ ((a + 40#64) ↦₆₄ (v 11#5).truncate 64) ∗
      ((a + 48#64) ↦₆₄ (v 12#5).truncate 64) ∗ ((a + 56#64) ↦₆₄ (v 13#5).truncate 64) ∗
      ((a + 64#64) ↦₆₄ (v 14#5).truncate 64) ∗ ((a + 72#64) ↦₆₄ (v 15#5).truncate 64)) := by
  simp only [saved, List.append_assoc, pointsToBytes_append, unpack64_length, ← pointsTo64_eq_bytes,
    BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]

theorem epiWords_decode :
    epiWords.map decode = [some (.ldpSimd .D64 8#5 9#5 (.Offset .sp 0x10#64)),
      some (.ldpSimd .D64 10#5 11#5 (.Offset .sp 0x20#64)), some (.ldpSimd .D64 12#5 13#5 (.Offset .sp 0x30#64)),
      some (.ldpSimd .D64 14#5 15#5 (.Offset .sp 0x40#64)),
      some (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 0x50#64)), some (.ret (.gpr 30#5))] := by
  decide +kernel

/-- The epilogue at function offset `Fo`: from the frame `saved r0 v0` at `sp`, restores `d8`–`d15`
and `x29, x30`, pops the frame and returns to `r0 30`. -/
theorem epilogue {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) (hcpu : CpuHas [V2.Hwcap.FP, V2.Hwcap.ASIMD] cpu) {Fo : Nat}
    (S : Slice Fo epiWords)
    (hr : ∀ k, k < 6 → bsslAeadText.relocAt? (Fo + 4 * k) = none) (hFo : Fo % 4 = 0 ∧ Fo + 24 ≤ 28888)
    {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
    {v : BitVec 5 → BitVec 128} {Q : State → Prop} (hrun : s0.status = .Running)
    (hCL : (P pl ex).CodeLoaded m) (hal : sp &&& 0b1111#64 = 0#64)
    (r0 : BitVec 5 → BitVec 64) (v0 : BitVec 5 → BitVec 128) {Rst : SepProp}
    (hm : m ⊨ (sp ↦ₛ saved r0 v0) ∗ Rst)
    (h : (P pl ex).CodeLoaded m →
      Reach cpu (P pl ex) (mkS s0 (r0 30#5) (upd (upd r 29#5 (r0 29#5)) 30#5 (r0 30#5)) (sp + 80#64) ps m
        (restV v v0)) Q) :
    Reach cpu (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 Fo) r sp ps m v) Q := by
  have dec := epiWords_decode
  simp only [epiWords, List.map_cons, List.map_nil, List.cons.injEq] at dec
  obtain ⟨d0, d1, d2, d3, d4, d5, -⟩ := dec
  have fe : ∀ (m' : Memory) (k : Nat) (w : BitVec 32) (ins : Instr), (P pl ex).CodeLoaded m' → k < 6 →
      epiWords[k]? = some w → decode w = some ins →
      (P pl ex).fetchMem m' (pl.base + BitVec.ofNat 64 (Fo + 4 * k)) = some ins :=
    fun m' k w ins hc hk hw hd => fetch_slice hP hc S k _ hw ⟨rfl, by omega, by omega⟩ (hr k hk) hd
  have pcs : ∀ k : Nat, pl.base + BitVec.ofNat 64 (Fo + 4 * k) + 4#64 = pl.base + BitVec.ofNat 64 (Fo + 4 * (k + 1)) := by
    intro k; rw [BitVec.add_assoc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]
    congr 2
  rw [saved_cells] at hm
  have g : ∀ (b w : BitVec 64) (F : SepProp), (m ⊨ (b ↦₆₄ w) ∗ F) → m.read64 b = w ∧ m.canRead b 8 = true :=
    fun b w F hh => ⟨(sat64_read hh).1, (sat64_read hh).2.1⟩
  obtain ⟨e0, r0'⟩ := g sp (r0 29#5) (((sp + 8#64) ↦₆₄ r0 30#5) ∗ ((sp + 16#64) ↦₆₄ (v0 8#5).truncate 64) ∗ ((sp + 24#64) ↦₆₄ (v0 9#5).truncate 64) ∗ ((sp + 32#64) ↦₆₄ (v0 10#5).truncate 64) ∗ ((sp + 40#64) ↦₆₄ (v0 11#5).truncate 64) ∗ ((sp + 48#64) ↦₆₄ (v0 12#5).truncate 64) ∗ ((sp + 56#64) ↦₆₄ (v0 13#5).truncate 64) ∗ ((sp + 64#64) ↦₆₄ (v0 14#5).truncate 64) ∗ ((sp + 72#64) ↦₆₄ (v0 15#5).truncate 64) ∗ Rst) (Satisfies.of_eq hm (by ac_rfl))
  obtain ⟨e1, r1⟩ := g (sp + 8#64) (r0 30#5) ((sp ↦₆₄ r0 29#5) ∗ ((sp + 16#64) ↦₆₄ (v0 8#5).truncate 64) ∗ ((sp + 24#64) ↦₆₄ (v0 9#5).truncate 64) ∗ ((sp + 32#64) ↦₆₄ (v0 10#5).truncate 64) ∗ ((sp + 40#64) ↦₆₄ (v0 11#5).truncate 64) ∗ ((sp + 48#64) ↦₆₄ (v0 12#5).truncate 64) ∗ ((sp + 56#64) ↦₆₄ (v0 13#5).truncate 64) ∗ ((sp + 64#64) ↦₆₄ (v0 14#5).truncate 64) ∗ ((sp + 72#64) ↦₆₄ (v0 15#5).truncate 64) ∗ Rst) (Satisfies.of_eq hm (by ac_rfl))
  obtain ⟨e2, r2⟩ := g (sp + 16#64) ((v0 8#5).truncate 64) ((sp ↦₆₄ r0 29#5) ∗ ((sp + 8#64) ↦₆₄ r0 30#5) ∗ ((sp + 24#64) ↦₆₄ (v0 9#5).truncate 64) ∗ ((sp + 32#64) ↦₆₄ (v0 10#5).truncate 64) ∗ ((sp + 40#64) ↦₆₄ (v0 11#5).truncate 64) ∗ ((sp + 48#64) ↦₆₄ (v0 12#5).truncate 64) ∗ ((sp + 56#64) ↦₆₄ (v0 13#5).truncate 64) ∗ ((sp + 64#64) ↦₆₄ (v0 14#5).truncate 64) ∗ ((sp + 72#64) ↦₆₄ (v0 15#5).truncate 64) ∗ Rst) (Satisfies.of_eq hm (by ac_rfl))
  obtain ⟨e3, r3⟩ := g (sp + 24#64) ((v0 9#5).truncate 64) ((sp ↦₆₄ r0 29#5) ∗ ((sp + 8#64) ↦₆₄ r0 30#5) ∗ ((sp + 16#64) ↦₆₄ (v0 8#5).truncate 64) ∗ ((sp + 32#64) ↦₆₄ (v0 10#5).truncate 64) ∗ ((sp + 40#64) ↦₆₄ (v0 11#5).truncate 64) ∗ ((sp + 48#64) ↦₆₄ (v0 12#5).truncate 64) ∗ ((sp + 56#64) ↦₆₄ (v0 13#5).truncate 64) ∗ ((sp + 64#64) ↦₆₄ (v0 14#5).truncate 64) ∗ ((sp + 72#64) ↦₆₄ (v0 15#5).truncate 64) ∗ Rst) (Satisfies.of_eq hm (by ac_rfl))
  obtain ⟨e4, r4⟩ := g (sp + 32#64) ((v0 10#5).truncate 64) ((sp ↦₆₄ r0 29#5) ∗ ((sp + 8#64) ↦₆₄ r0 30#5) ∗ ((sp + 16#64) ↦₆₄ (v0 8#5).truncate 64) ∗ ((sp + 24#64) ↦₆₄ (v0 9#5).truncate 64) ∗ ((sp + 40#64) ↦₆₄ (v0 11#5).truncate 64) ∗ ((sp + 48#64) ↦₆₄ (v0 12#5).truncate 64) ∗ ((sp + 56#64) ↦₆₄ (v0 13#5).truncate 64) ∗ ((sp + 64#64) ↦₆₄ (v0 14#5).truncate 64) ∗ ((sp + 72#64) ↦₆₄ (v0 15#5).truncate 64) ∗ Rst) (Satisfies.of_eq hm (by ac_rfl))
  obtain ⟨e5, r5⟩ := g (sp + 40#64) ((v0 11#5).truncate 64) ((sp ↦₆₄ r0 29#5) ∗ ((sp + 8#64) ↦₆₄ r0 30#5) ∗ ((sp + 16#64) ↦₆₄ (v0 8#5).truncate 64) ∗ ((sp + 24#64) ↦₆₄ (v0 9#5).truncate 64) ∗ ((sp + 32#64) ↦₆₄ (v0 10#5).truncate 64) ∗ ((sp + 48#64) ↦₆₄ (v0 12#5).truncate 64) ∗ ((sp + 56#64) ↦₆₄ (v0 13#5).truncate 64) ∗ ((sp + 64#64) ↦₆₄ (v0 14#5).truncate 64) ∗ ((sp + 72#64) ↦₆₄ (v0 15#5).truncate 64) ∗ Rst) (Satisfies.of_eq hm (by ac_rfl))
  obtain ⟨e6, r6⟩ := g (sp + 48#64) ((v0 12#5).truncate 64) ((sp ↦₆₄ r0 29#5) ∗ ((sp + 8#64) ↦₆₄ r0 30#5) ∗ ((sp + 16#64) ↦₆₄ (v0 8#5).truncate 64) ∗ ((sp + 24#64) ↦₆₄ (v0 9#5).truncate 64) ∗ ((sp + 32#64) ↦₆₄ (v0 10#5).truncate 64) ∗ ((sp + 40#64) ↦₆₄ (v0 11#5).truncate 64) ∗ ((sp + 56#64) ↦₆₄ (v0 13#5).truncate 64) ∗ ((sp + 64#64) ↦₆₄ (v0 14#5).truncate 64) ∗ ((sp + 72#64) ↦₆₄ (v0 15#5).truncate 64) ∗ Rst) (Satisfies.of_eq hm (by ac_rfl))
  obtain ⟨e7, r7⟩ := g (sp + 56#64) ((v0 13#5).truncate 64) ((sp ↦₆₄ r0 29#5) ∗ ((sp + 8#64) ↦₆₄ r0 30#5) ∗ ((sp + 16#64) ↦₆₄ (v0 8#5).truncate 64) ∗ ((sp + 24#64) ↦₆₄ (v0 9#5).truncate 64) ∗ ((sp + 32#64) ↦₆₄ (v0 10#5).truncate 64) ∗ ((sp + 40#64) ↦₆₄ (v0 11#5).truncate 64) ∗ ((sp + 48#64) ↦₆₄ (v0 12#5).truncate 64) ∗ ((sp + 64#64) ↦₆₄ (v0 14#5).truncate 64) ∗ ((sp + 72#64) ↦₆₄ (v0 15#5).truncate 64) ∗ Rst) (Satisfies.of_eq hm (by ac_rfl))
  obtain ⟨e8, r8⟩ := g (sp + 64#64) ((v0 14#5).truncate 64) ((sp ↦₆₄ r0 29#5) ∗ ((sp + 8#64) ↦₆₄ r0 30#5) ∗ ((sp + 16#64) ↦₆₄ (v0 8#5).truncate 64) ∗ ((sp + 24#64) ↦₆₄ (v0 9#5).truncate 64) ∗ ((sp + 32#64) ↦₆₄ (v0 10#5).truncate 64) ∗ ((sp + 40#64) ↦₆₄ (v0 11#5).truncate 64) ∗ ((sp + 48#64) ↦₆₄ (v0 12#5).truncate 64) ∗ ((sp + 56#64) ↦₆₄ (v0 13#5).truncate 64) ∗ ((sp + 72#64) ↦₆₄ (v0 15#5).truncate 64) ∗ Rst) (Satisfies.of_eq hm (by ac_rfl))
  obtain ⟨e9, r9⟩ := g (sp + 72#64) ((v0 15#5).truncate 64) ((sp ↦₆₄ r0 29#5) ∗ ((sp + 8#64) ↦₆₄ r0 30#5) ∗ ((sp + 16#64) ↦₆₄ (v0 8#5).truncate 64) ∗ ((sp + 24#64) ↦₆₄ (v0 9#5).truncate 64) ∗ ((sp + 32#64) ↦₆₄ (v0 10#5).truncate 64) ∗ ((sp + 40#64) ↦₆₄ (v0 11#5).truncate 64) ∗ ((sp + 48#64) ↦₆₄ (v0 12#5).truncate 64) ∗ ((sp + 56#64) ↦₆₄ (v0 13#5).truncate 64) ∗ ((sp + 64#64) ↦₆₄ (v0 14#5).truncate 64) ∗ Rst) (Satisfies.of_eq hm (by ac_rfl))
  have a24 : sp + 0x10#64 + 8#64 = sp + 24#64 := by rw [BitVec.add_assoc]; rfl
  have a40 : sp + 0x20#64 + 8#64 = sp + 40#64 := by rw [BitVec.add_assoc]; rfl
  have a56 : sp + 0x30#64 + 8#64 = sp + 56#64 := by rw [BitVec.add_assoc]; rfl
  have a72 : sp + 0x40#64 + 8#64 = sp + 72#64 := by rw [BitVec.add_assoc]; rfl
  rw [show pl.base + BitVec.ofNat 64 Fo = pl.base + BitVec.ofNat 64 (Fo + 4 * 0) by simp]
  refine reach_stepCL hrun hCL (fe m 0 _ _ hCL (by omega) rfl d0)
    (ex_ldpd_sp 8#5 9#5 _ hal (by exact r2) (by rw [a24]; exact r3)) ?_
  intro _; rw [pcs, a24, e2, e3]
  refine reach_stepCL hrun hCL (fe m 1 _ _ hCL (by omega) rfl d1)
    (ex_ldpd_sp 10#5 11#5 _ hal (by exact r4) (by rw [a40]; exact r5)) ?_
  intro _; rw [pcs, a40, e4, e5]
  refine reach_stepCL hrun hCL (fe m 2 _ _ hCL (by omega) rfl d2)
    (ex_ldpd_sp 12#5 13#5 _ hal (by exact r6) (by rw [a56]; exact r7)) ?_
  intro _; rw [pcs, a56, e6, e7]
  refine reach_stepCL hrun hCL (fe m 3 _ _ hCL (by omega) rfl d3)
    (ex_ldpd_sp 14#5 15#5 _ hal (by exact r8) (by rw [a72]; exact r9)) ?_
  intro _; rw [pcs, a72, e8, e9]
  refine reach_stepCL hrun hCL (fe m 4 _ _ hCL (by omega) rfl d4)
    (ex_ldp64_post_sp 29#5 30#5 (by decide) (by decide) _ hal r0' r1) ?_
  intro _; rw [pcs, e0, e1]
  refine reach_stepCL hrun hCL (fe m 5 _ _ hCL (by omega) rfl d5) ex_ret ?_
  intro _
  simp only [upd_apply]
  exact h hCL

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Kern.IoMem
/-! # The input and output buffers of the AEAD kernels mid-run

`ioMid b y j`: the buffers of `b` (in place or separate) after the kernel has written the first `j`
bytes of its output `y`. From `IoBuf.pre` (`j = 0`) to `IoBuf.post` (`j = n`), with the input still
readable from offset `j` (in place, the unwritten output bytes are the input's), and one 16-byte or
one 1-byte store advancing `j`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK10Kern

open Arm64 AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem ioMid_end {b : IoBuf} (y : List (BitVec 8)) (n : Nat) (hy : y.length = n) :
    ioMid b y n = match b.mode with
      | .overlap => ⌜False⌝
      | _ => b.post (y ++ b.o.drop n) := by
  unfold ioMid IoBuf.post
  cases b.mode <;> simp [← hy]

/-- The input from offset `j` is readable, in place as the output bytes not yet written. -/
theorem ioMid_readable {b : IoBuf} {y : List (BitVec 8)} {j : Nat} {m : Memory} {F : SepProp}
    (hok : b.Ok) (hj : j ≤ y.length) (hs : m ⊨ ioMid b y j ∗ F) :
    Readable m (b.inp + BitVec.ofNat 64 j) (b.x.drop j) := by
  unfold ioMid at hs
  unfold IoBuf.Ok at hok
  cases hm : b.mode with
  | overlap => rw [hm] at hs; exact (sat_pure_sep.mp hs).1.elim
  | inPlace =>
    rw [hm] at hs hok
    obtain ⟨hio, hlen, htake⟩ := hok
    have hr := readable_take_drop (readable_of_rw hs) j (b.x.length - j)
    rw [hio]
    have e : ((y.take j ++ b.o.drop j).drop j).take (b.x.length - j) = b.x.drop j := by
      rw [List.drop_left' (by simp; omega), ← List.drop_take, htake]
    rw [e] at hr; exact hr
  | separate ro =>
    rw [hm] at hs
    have hr := readable_take_drop (readable_of_bytesIn (Satisfies.of_eq hs (by ac_rfl) :
      m ⊨ bytesIn ro b.inp b.x ∗ ((b.out ↦ₛ (y.take j ++ b.o.drop j)) ∗ F))) j b.x.length
    have e : (b.x.drop j).take b.x.length = b.x.drop j := List.take_of_length_le (by simp)
    rw [e] at hr; exact hr

theorem splice_take_drop (y o new : List (BitVec 8)) (j k : Nat) (hjy : j + k ≤ y.length)
    (hjo : j + k ≤ o.length) (hnew : new = (y.drop j).take k) :
    splice (y.take j ++ o.drop j) j new = y.take (j + k) ++ o.drop (j + k) := by
  subst hnew
  have l1 : (y.take j).length = j := by simp; omega
  have l2 : ((y.drop j).take k).length = k := by simp; omega
  unfold splice
  rw [List.take_left' l1, l2, List.drop_append, l1,
    show (y.take j).drop (j + k) = [] from List.drop_eq_nil_of_le (by rw [l1]; omega), List.nil_append,
    List.drop_drop, show j + (j + k - j) = j + k by omega, List.take_add, List.append_assoc]

theorem ioMid_len (b : IoBuf) (y : List (BitVec 8)) (j : Nat) (hj : j ≤ y.length) (hjo : j ≤ b.o.length) :
    (y.take j ++ b.o.drop j).length = b.o.length := by
  simp; omega

/-- A 16-byte store of the next output bytes. -/
theorem ioMid_write128 {b : IoBuf} {y : List (BitVec 8)} {j : Nat} {m : Memory} {F : SepProp}
    (hj : j + 16 ≤ y.length) (hjo : j + 16 ≤ b.o.length) (hs : m ⊨ ioMid b y j ∗ F) (w : BitVec 128)
    (hw : leBytes 16 w = (y.drop j).take 16) :
    m.canWrite (b.out + BitVec.ofNat 64 j) 16 = true ∧
      (m.write128 (b.out + BitVec.ofNat 64 j) w ⊨ ioMid b y (j + 16) ∗ F) := by
  have hl := ioMid_len b y j (by omega) (by omega)
  unfold ioMid at hs ⊢
  cases hm : b.mode with
  | overlap => rw [hm] at hs; exact (sat_pure_sep.mp hs).1.elim
  | inPlace =>
    rw [hm] at hs
    have h := sat_write128 hs j (by omega) w
    rw [splice_take_drop y b.o _ j 16 hj hjo hw] at h
    exact h
  | separate ro =>
    rw [hm] at hs
    have h := sat_write128 (Satisfies.of_eq hs (by ac_rfl) :
      m ⊨ (b.out ↦ₛ (y.take j ++ b.o.drop j)) ∗ (bytesIn ro b.inp b.x ∗ F)) j (by omega) w
    rw [splice_take_drop y b.o _ j 16 hj hjo hw] at h
    exact ⟨h.1, Satisfies.of_eq h.2 (by ac_rfl)⟩

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Kern.Within
set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK10Kern.W

open Arm64 Arm64.Obj ChachaPolyBoringssl AeadNoLeaksK10Fw
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem within_elim (P : SepProp) : UserSpace.within P ⊢ P := fun _ h => h.1


theorem unwithin {X R : SepProp} {m : Memory} (h : m ⊨ UserSpace.within X ∗ R) : m ⊨ X ∗ R :=
  sat_sep_mono h (within_elim X)

end AeadNoLeaksK10Kern.W
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Kern.Frozen
attribute [-instance] _root_.Arm64.instAssociativeSepConj _root_.Arm64.instCommutativeSepConj
attribute [-simp] _root_.Arm64.Heap.disjoint_empty_left _root_.Arm64.Heap.disjoint_empty_right _root_.Arm64.Heap.union_empty_left _root_.Arm64.Heap.union_empty_right _root_.Arm64.emp_sepConj _root_.Arm64.sepConj_assoc _root_.Arm64.sepConj_emp _root_.AeadNoLeaksK10Port.gread_write_ne _root_.AeadNoLeaksK10Port.gread_write_same _root_.AeadNoLeaksK10Port.vread_write_ne _root_.AeadNoLeaksK10Port.vread_write_same
set_option autoImplicit false
namespace AeadNoLeaksK10Kern.Frozen
open Arm64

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


/-! ## The other extension groups write no memory -/


/-! ## One v2 step keeps the code loaded -/

end AeadNoLeaksK10Kern.Frozen
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.SealMath
attribute [-instance] _root_.Arm64.instAssociativeSepConj _root_.Arm64.instCommutativeSepConj
attribute [-simp] _root_.Arm64.Heap.disjoint_empty_left _root_.Arm64.Heap.disjoint_empty_right _root_.Arm64.Heap.union_empty_left _root_.Arm64.Heap.union_empty_right _root_.Arm64.emp_sepConj _root_.Arm64.sepConj_assoc _root_.Arm64.sepConj_emp _root_.AeadNoLeaksK10Port.gread_write_ne _root_.AeadNoLeaksK10Port.gread_write_same _root_.AeadNoLeaksK10Port.vread_write_ne _root_.AeadNoLeaksK10Port.vread_write_same
/-!
# Pure-math facts about the RFC 8439 reference functions, for the seal kernel

Lengths, the block structure of `chacha20Encrypt`, the Poly1305 loop `accumulate` on 16-aligned
pieces, the AEAD message `macData`, and the order in which the seal kernel hashes
`ct ++ ex ++ pad16 (ct ++ ex)`. `List.replicate n 0#8` plays the role of `zeros n`.
-/

namespace AeadNoLeaksK10OS

open ChachaPolyBoringssl Poly1305Boringssl

/-! ## ChaCha20 block length -/

theorem qround_length (st : List (BitVec 32)) (x y z w : Nat) :
    (qround st x y z w).length = st.length := by
  simp [qround]

theorem innerBlock_length (st : List (BitVec 32)) : (innerBlock st).length = st.length := by
  simp [innerBlock, qround_length]

theorem foldl_innerBlock_length (l : List Nat) (st : List (BitVec 32)) :
    (l.foldl (fun st _ => innerBlock st) st).length = st.length := by
  induction l generalizing st with
  | nil => rfl
  | cons _ l ih => simp [List.foldl_cons, ih, innerBlock_length]

theorem leWords_length (bs : List (BitVec 8)) (n : Nat) : (leWords bs n).length = n := by
  simp [leWords]

theorem initState_length (key : List (BitVec 8)) (c : BitVec 32) (nonce : List (BitVec 8)) :
    (initState key c nonce).length = 16 := by
  simp [initState, leWords_length, constants]

theorem serialize_length (st : List (BitVec 32)) : (serialize st).length = 4 * st.length := by
  induction st with
  | nil => rfl
  | cons w st ih =>
    simp only [serialize, List.flatMap_cons, List.length_append, List.length_map,
      List.length_range] at *
    rw [ih]; simp only [List.length_cons]; omega

theorem chacha20Block_length (key : List (BitVec 8)) (c : BitVec 32) (nonce : List (BitVec 8)) :
    (chacha20Block key c nonce).length = 64 := by
  simp [chacha20Block, serialize_length, foldl_innerBlock_length, initState_length]

/-! ## xorBytes -/

theorem xorBytes_length (xs ks : List (BitVec 8)) :
    (xorBytes xs ks).length = min xs.length ks.length := by
  simp [xorBytes]

theorem xorBytes_nil (ks : List (BitVec 8)) : xorBytes [] ks = [] := rfl

theorem xorBytes_chunk (y ks : List (BitVec 8)) (n m : Nat) :
    ((xorBytes y ks).drop n).take m = xorBytes ((y.drop n).take m) ((ks.drop n).take m) := by
  simp [xorBytes, List.drop_zipWith, List.take_zipWith]

/-! ## ChaCha20 encryption: block structure -/

theorem chacha20Encrypt_nil (key : List (BitVec 8)) (c : BitVec 32) (nonce : List (BitVec 8)) :
    chacha20Encrypt key c nonce [] = [] := by
  simp [chacha20Encrypt]

/-- One block off the front. -/
theorem chacha20Encrypt_cons_block (key : List (BitVec 8)) (c : BitVec 32)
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

theorem chacha20Encrypt_length (key : List (BitVec 8)) (c : BitVec 32) (nonce x : List (BitVec 8)) :
    (chacha20Encrypt key c nonce x).length = x.length := by
  suffices h : ∀ k (x : List (BitVec 8)) c, x.length ≤ 64 * k →
      (chacha20Encrypt key c nonce x).length = x.length from h x.length x c (by omega)
  intro k
  induction k with
  | zero =>
    intro x c h
    have : x = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [chacha20Encrypt_nil]
  | succ k ih =>
    intro x c h
    by_cases hx : x = []
    · subst hx; simp [chacha20Encrypt_nil]
    · rw [chacha20Encrypt_cons_block key c nonce x hx, List.length_append, xorBytes_length,
        chacha20Block_length, ih _ _ (by simp only [List.length_drop]; omega)]
      simp only [List.length_take, List.length_drop]; omega

/-- A message of at most one block. -/
theorem chacha20Encrypt_short (key : List (BitVec 8)) (c : BitVec 32) (nonce y : List (BitVec 8))
    (hy : y.length ≤ 64) :
    chacha20Encrypt key c nonce y = xorBytes y (chacha20Block key c nonce) := by
  by_cases h : y = []
  · subst h; simp [chacha20Encrypt_nil, xorBytes_nil]
  · rw [chacha20Encrypt_cons_block key c nonce y h, List.take_of_length_le hy,
      List.drop_eq_nil_of_le hy, chacha20Encrypt_nil, List.append_nil]

/-- Splitting the message at a block boundary. -/
theorem chacha20Encrypt_split (key : List (BitVec 8)) (c : BitVec 32) (nonce x : List (BitVec 8))
    (j : Nat) (hj : 64 * j ≤ x.length) :
    chacha20Encrypt key c nonce x =
      chacha20Encrypt key c nonce (x.take (64 * j)) ++
        chacha20Encrypt key (c + BitVec.ofNat 32 j) nonce (x.drop (64 * j)) := by
  induction j generalizing c x with
  | zero => simp [chacha20Encrypt_nil]
  | succ j ih =>
    have hx : x ≠ [] := by
      intro h; subst h; simp at hj
    have hx' : x.take (64 * (j + 1)) ≠ [] := by
      intro h; rw [List.take_eq_nil_iff] at h; rcases h with h | h
      · omega
      · exact hx h
    rw [chacha20Encrypt_cons_block key c nonce x hx,
      chacha20Encrypt_cons_block key c nonce _ hx', List.take_take,
      List.drop_take, ih (c + 1#32) (x.drop 64) (by simp only [List.length_drop]; omega),
      List.drop_drop]
    have h1 : min 64 (64 * (j + 1)) = 64 := by omega
    have h2 : 64 * (j + 1) - 64 = 64 * j := by omega
    have h3 : 64 + 64 * j = 64 * (j + 1) := by omega
    have h4 : c + 1#32 + BitVec.ofNat 32 j = c + BitVec.ofNat 32 (j + 1) := by bv_omega
    rw [h1, h2, h3, h4, List.append_assoc]

/-- Block `j` of the ciphertext. -/
theorem chacha20Encrypt_block (key : List (BitVec 8)) (c : BitVec 32) (nonce x : List (BitVec 8))
    (j : Nat) (hj : 64 * j ≤ x.length) :
    ((chacha20Encrypt key c nonce x).drop (64 * j)).take 64 =
      xorBytes ((x.drop (64 * j)).take 64) (chacha20Block key (c + BitVec.ofNat 32 j) nonce) := by
  rw [chacha20Encrypt_split key c nonce x j hj, List.drop_left' (by
    rw [chacha20Encrypt_length, List.length_take]; omega)]
  generalize x.drop (64 * j) = x'
  generalize c + BitVec.ofNat 32 j = c'
  by_cases h : 64 ≤ x'.length
  · rw [chacha20Encrypt_split key c' nonce x' 1 (by omega), List.take_left' (by
      rw [chacha20Encrypt_length, List.length_take]; omega)]
    exact chacha20Encrypt_short key c' nonce _ (by simp only [List.length_take]; omega)
  · rw [List.take_of_length_le (by rw [chacha20Encrypt_length]; omega),
      List.take_of_length_le (by omega)]
    exact chacha20Encrypt_short key c' nonce _ (by omega)

/-! ## pad16 and the AEAD message -/

theorem pad16_length (x : List (BitVec 8)) : (pad16 x).length = (16 - x.length % 16) % 16 := by
  unfold pad16
  split <;> simp_all <;> omega

theorem append_pad16_length (x : List (BitVec 8)) :
    (x ++ pad16 x).length = 16 * ((x.length + 15) / 16) := by
  rw [List.length_append, pad16_length]; omega

theorem append_pad16_length_mod (x : List (BitVec 8)) : (x ++ pad16 x).length % 16 = 0 := by
  rw [append_pad16_length]; omega

theorem numTo8LeBytes_length (n : Nat) : (numTo8LeBytes n).length = 8 := by
  simp [numTo8LeBytes]

theorem macData_eq (ad ct : List (BitVec 8)) :
    macData ad ct = (ad ++ pad16 ad) ++ ((ct ++ pad16 ct) ++
      (numTo8LeBytes ad.length ++ numTo8LeBytes ct.length)) := by
  simp [macData, List.append_assoc]

/-! ## Little-endian values -/

theorem leBytesToNum_nil : leBytesToNum [] = 0 := rfl

theorem leBytesToNum_cons (b : BitVec 8) (bs : List (BitVec 8)) :
    leBytesToNum (b :: bs) = b.toNat + 256 * leBytesToNum bs := rfl

theorem leBytesToNum_append (xs ys : List (BitVec 8)) :
    leBytesToNum (xs ++ ys) = leBytesToNum xs + 256 ^ xs.length * leBytesToNum ys := by
  induction xs with
  | nil => simp [leBytesToNum_nil]
  | cons x xs ih =>
    rw [List.cons_append, leBytesToNum_cons, leBytesToNum_cons, ih, List.length_cons,
      Nat.pow_succ, Nat.mul_add, Nat.add_assoc, Nat.mul_comm (256 ^ xs.length) 256,
      Nat.mul_assoc]

theorem leBytesToNum_append_one (b : List (BitVec 8)) :
    leBytesToNum (b ++ [1#8]) = leBytesToNum b + 256 ^ b.length := by
  rw [leBytesToNum_append, show leBytesToNum [1#8] = 1 from rfl, Nat.mul_one]

theorem leBytesToNum_append_one16 (b : List (BitVec 8)) (hb : b.length = 16) :
    leBytesToNum (b ++ [1#8]) = leBytesToNum b + 2 ^ 128 := by
  rw [leBytesToNum_append_one, hb]
  all_goals exact rfl

theorem leBytesToNum_leBytes (a n : Nat) :
    leBytesToNum ((List.range n).map fun i => BitVec.ofNat 8 (a / 256 ^ i)) = a % 256 ^ n := by
  induction n with
  | zero => simp [leBytesToNum_nil, Nat.mod_one]
  | succ n ih =>
    rw [List.range_succ, List.map_append, leBytesToNum_append, ih, List.length_map,
      List.length_range, Nat.pow_succ, Nat.mod_mul]
    simp [leBytesToNum_cons, leBytesToNum_nil, BitVec.toNat_ofNat]

theorem leBytesToNum_numTo8LeBytes (a : Nat) : leBytesToNum (numTo8LeBytes a) = a % 2 ^ 64 := by
  rw [numTo8LeBytes, leBytesToNum_leBytes]
  all_goals exact rfl

/-- The lengths block of the AEAD message. -/
theorem leBytesToNum_lengths (a b : Nat) :
    leBytesToNum (numTo8LeBytes a ++ numTo8LeBytes b) = a % 2 ^ 64 + 2 ^ 64 * (b % 2 ^ 64) := by
  rw [leBytesToNum_append, leBytesToNum_numTo8LeBytes, leBytesToNum_numTo8LeBytes,
    numTo8LeBytes_length]
  all_goals exact rfl

/-! ## The Poly1305 loop -/

theorem accumulate_nil (r a : Nat) : accumulate r a [] = a := by
  simp [accumulate]

/-- A full 16-byte block off the front. -/
theorem accumulate_block_append (r a : Nat) (b ys : List (BitVec 8)) (hb : b.length = 16) :
    accumulate r a (b ++ ys) = accumulate r (r * (a + leBytesToNum (b ++ [1#8])) % p1305) ys := by
  unfold accumulate
  have : ((b ++ ys).length + 15) / 16 = (ys.length + 15) / 16 + 1 := by
    simp only [List.length_append, hb]; omega
  rw [this, List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
  simp only [Nat.mul_zero, List.drop_zero, List.take_left' hb]
  congr 1
  funext a i
  have : 16 * Nat.succ i = 16 + 16 * i := by omega
  rw [this, ← List.drop_drop, List.drop_left' hb]

/-- A message of one (possibly short) block. -/
theorem accumulate_single (r a : Nat) (b : List (BitVec 8)) (h0 : 0 < b.length)
    (h16 : b.length ≤ 16) :
    accumulate r a b = r * (a + leBytesToNum (b ++ [1#8])) % p1305 := by
  unfold accumulate
  have : (b.length + 15) / 16 = 1 := by omega
  rw [this]
  simp [List.take_of_length_le h16]

theorem accumulate_block (r a : Nat) (b : List (BitVec 8)) (hb : b.length = 16) :
    accumulate r a b = r * (a + leBytesToNum b + 2 ^ 128) % p1305 := by
  rw [accumulate_single r a b (by omega) (by omega), leBytesToNum_append_one16 b hb,
    Nat.add_assoc]

/-- Splitting the message after a 16-aligned prefix. -/
theorem accumulate_append (r a : Nat) (xs ys : List (BitVec 8)) (h : xs.length % 16 = 0) :
    accumulate r a (xs ++ ys) = accumulate r (accumulate r a xs) ys := by
  obtain ⟨k, hk⟩ : ∃ k, xs.length = 16 * k := ⟨xs.length / 16, by omega⟩
  induction k generalizing a xs with
  | zero =>
    have : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [accumulate_nil]
  | succ k ih =>
    have e : xs = xs.take 16 ++ xs.drop 16 := (List.take_append_drop 16 xs).symm
    have ht : (xs.take 16).length = 16 := by simp; omega
    rw [e, List.append_assoc, accumulate_block_append r a _ _ ht,
      accumulate_block_append r a _ _ ht,
      ih _ _ (by simp; omega) (by simp; omega)]

/-! ## The AEAD tag -/

theorem aeadTag_eq (key nonce ad ct : List (BitVec 8)) :
    aeadTag key nonce ad ct =
      numTo16LeBytes
        (accumulate (clamp (leBytesToNum ((chacha20Block key 0#32 nonce).take 16))) 0
            (macData ad ct) +
          leBytesToNum (((chacha20Block key 0#32 nonce).drop 16).take 16)) := by
  simp only [aeadTag, poly1305Mac, poly1305KeyGen, List.take_take, List.drop_take]
  rfl

/-! ## The order in which the seal kernel hashes `ct ++ ex` -/

end AeadNoLeaksK10OS
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Lib
/-! # Shared pieces of the 64-byte and 16-byte tail loops of the open kernel (copied from q724's seal TailLib)

Facts from `Hyp` (placement, CPU bits, `KernelPre`, the buffers' layout, `sp` alignment), memory
permissions in the form the generated segments take (`Rd`, `Wr`), the values of loaded blocks
(`vbytes`, `umovL`), the ciphertext 16 bytes at a time, one Poly1305 block on the registers, and
the fetch of `poly_mul` at a text offset. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK10O.L

open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK10Kern AeadNoLeaksK10OS
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-! ## From `Hyp` -/

section hyp
variable {c : Ctx}

theorem hP (hc : Hyp c) : bsslAeadLib.Placeable c.env.pl := placeable hc.entry.1

theorem hcpu (hc : Hyp c) : CpuHas kbits c.cpu := by
  intro b hb
  simp only [kbits, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact (cpuOk hc.entry.1).1
  · exact (cpuOk hc.entry.1).2

theorem pre (hc : Hyp c) : KernelPre c.g c.s0 ∧ c.g.io.Ok := by
  have h := W.unwithin hc.within
  simp only [kernelOpenSpec] at h
  rw [sepConj_assoc, sepConj_assoc, sat_pure_sep] at h
  refine ⟨h.1.1, ?_⟩
  have h2 := h.2
  unfold IoBuf.pre at h2
  rw [sepConj_assoc, sepConj_assoc, sat_pure_sep] at h2
  exact h2.1

theorem n_le_o (hc : Hyp c) : c.n ≤ c.g.io.o.length := (pre hc).1.2.2.2.1

theorem n_lt (hc : Hyp c) : c.n < 2 ^ 38 := by
  have := (pre hc).1.2.2.2.2.2.2.1
  unfold Ctx.n; omega

theorem pt_length (c : Ctx) : c.pt.length = c.n := by
  unfold Ctx.pt Ctx.n; exact AeadNoLeaksK10OS.chacha20Encrypt_length _ _ _ _

theorem al (hc : Hyp c) {s : State} (h : s.sp = c.sp1) : s.spAligned = true := by
  have h0 : (c.s0.sp &&& 0b1111#64) = 0#64 := hc.entry.2.2.2.2.1
  unfold State.spAligned
  rw [h]
  unfold Ctx.sp1
  have e : ∀ x : BitVec 64, (x &&& 0b1111#64).toNat = x.toNat % 16 := by
    intro x
    rw [BitVec.toNat_and, show (0b1111#64 : BitVec 64).toNat = 2 ^ 4 - 1 by rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have h1 : c.s0.sp.toNat % 16 = 0 := by
    have := congrArg BitVec.toNat h0; rw [e] at this; simpa using this
  simp only [beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  rw [e, BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat]
  omega

end hyp

/-! ## Permissions -/

theorem rd_of {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs) (off n : Nat)
    (hn : off + n ≤ bs.length) : Rd m (a + BitVec.ofNat 64 off) n := by
  intro k len hk
  rw [add_add_ofNat]
  exact canRead_slice h _ _ (by omega)

theorem wr_of {m : Memory} {b : BitVec 64} {n : Nat}
    (h : ∀ i < n, ((fun p : Option Perm => p.w && !p.x) (m.perm (b + BitVec.ofNat 64 i))) = true) :
    Wr m b n := by
  intro k len hk
  refine (Frozen.allPerm_iff m _ _ len).2 fun i hi => ?_
  rw [add_add_ofNat]
  exact h (k + i) (by omega)

theorem wr_of_canWrite {m : Memory} {b : BitVec 64} {n : Nat} (h : m.canWrite b n = true) : Wr m b n :=
  wr_of fun _ hi => (Frozen.allPerm_iff m _ b n).1 h _ hi

/-! ## Values -/

theorem vbytes_read128 {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 16 ≤ bs.length) :
    vbytes (m.read128 (a + BitVec.ofNat 64 off)) = (bs.drop off).take 16 := by
  apply List.ext_getElem
  · simp [vbytes_length]; omega
  · intro j h1 h2
    simp only [vbytes, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
    rw [read128_of h off hn j (by simpa [vbytes_length] using h1)]

theorem extract8_eq (w : BitVec 128) (i : Nat) :
    w.extractLsb' (8 * i) 8 = BitVec.ofNat 8 (w.toNat / 256 ^ i) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [show (256 : Nat) ^ i = 2 ^ (8 * i) by rw [Nat.pow_mul]]

theorem leBytesToNum_vbytes (w : BitVec 128) : leBytesToNum (vbytes w) = w.toNat := by
  have e : vbytes w = (List.range 16).map fun i => BitVec.ofNat 8 (w.toNat / 256 ^ i) := by
    simp only [vbytes, extract8_eq]
  rw [e, leBytesToNum_leBytes]
  exact Nat.mod_eq_of_lt (by have := w.isLt; simpa using this)

/-! ## The ciphertext 16 bytes at a time -/

theorem take16_of_take64 (l : List (BitVec 8)) (a b : Nat) (hb : b + 16 ≤ 64) :
    (((l.drop a).take 64).drop b).take 16 = (l.drop (a + b)).take 16 := by
  rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega)]

theorem kb_succ (c : Ctx) (j : Nat) :
    chacha20Block c.g.key (1#32 + BitVec.ofNat 32 j) c.g.nonce = c.kb (1 + j) := by
  unfold Ctx.kb
  congr 1
  rw [show (1#32 : BitVec 32) = BitVec.ofNat 32 1 from rfl, ← BitVec.ofNat_add]

/-- Bytes `[k, k + 16)` of the ciphertext: the input's, xored with bytes `k % 64 …` of block `1 + k / 64`. -/
theorem pt_chunk (c : Ctx) (k : Nat) (hk16 : k % 16 = 0) (hk : k + 16 ≤ c.n) :
    (c.pt.drop k).take 16 =
      xorBytes ((c.g.io.x.drop k).take 16) (((c.kb (1 + k / 64)).drop (k % 64)).take 16) := by
  have hb : k % 64 + 16 ≤ 64 := by omega
  have hk' : k = 64 * (k / 64) + k % 64 := by omega
  have h1 := AeadNoLeaksK10OS.chacha20Encrypt_block c.g.key 1#32 c.g.nonce c.g.io.x (k / 64)
    (by unfold Ctx.n at hk; omega)
  rw [kb_succ] at h1
  have e1 : (c.pt.drop k).take 16 = (((c.pt.drop (64 * (k / 64))).take 64).drop (k % 64)).take 16 := by
    rw [take16_of_take64 _ _ _ hb, ← hk']
  have e2 : (c.g.io.x.drop k).take 16 =
      (((c.g.io.x.drop (64 * (k / 64))).take 64).drop (k % 64)).take 16 := by
    rw [take16_of_take64 _ _ _ hb, ← hk']
  rw [e1, e2]
  unfold Ctx.pt
  rw [h1, AeadNoLeaksK10OS.xorBytes_chunk]

/-! ## One Poly1305 block on the registers -/

theorem accR_eq (r : BitVec 5 → BitVec 64) : accR r = acc3 (r 8#5) (r 9#5) (r 10#5) := rfl

theorem modstep (A Ac n R A' H : Nat) (hA : A % p1305 = Ac % p1305)
    (h : A' + (2 ^ 130 - 5) * H = (A + n) * R) : A' % p1305 = R * (Ac + n) % p1305 := by
  have h1 : A' % p1305 = ((A + n) * R) % p1305 := by
    rw [← h]; unfold p1305; simp [Nat.add_mul_mod_self_left]
  rw [h1, Nat.mul_comm, Nat.mul_mod, Nat.add_mod, hA, ← Nat.add_mod, ← Nat.mul_mod]

/-- `poly_add` of `m0 + 2^64 m1` (the 16 bytes `blk`) from `r` to `r1`, then `poly_mul` to `r'`:
the accumulator of `adP ++ msg` becomes that of `adP ++ (msg ++ blk)`. -/
theorem poly_blk (c : Ctx) {msg blk : List (BitVec 8)} (hmsg : msg.length % 16 = 0)
    (hblk : blk.length = 16) {r r1 r' : BitVec 5 → BitVec 64} {m0 m1 : BitVec 64}
    (hacc : accR r % p1305 = accumulate c.rN 0 (c.adP ++ msg) % p1305) (hkey : keyR r = c.rN)
    (h16 : (r 16#5).toNat < 2 ^ 60) (h17 : (r 17#5).toNat < 2 ^ 60) (h10 : (r 10#5).toNat ≤ 4)
    (h15 : r 15#5 = 1#64)
    (e8 : r1 8#5 = adcV (r 8#5) m0 false) (e9 : r1 9#5 = adcV (r 9#5) m1 (adcC (r 8#5) m0 false))
    (e10 : r1 10#5 = adcV (r 10#5) (r 15#5) (adcC (r 9#5) m1 (adcC (r 8#5) m0 false)))
    (e16 : r1 16#5 = r 16#5) (e17 : r1 17#5 = r 17#5)
    (hm : m0.toNat + 2 ^ 64 * m1.toNat = leBytesToNum blk) (ho : PolyMulOut r1 r') :
    (r' 10#5).toNat ≤ 4 ∧ accR r' % p1305 = accumulate c.rN 0 (c.adP ++ (msg ++ blk)) % p1305 ∧
      r' 16#5 = r 16#5 ∧ r' 17#5 = r 17#5 := by
  have h15' : (r 15#5).toNat = 1 := by rw [h15]; rfl
  obtain ⟨b10, hsum⟩ := polyAdd_val (r 8#5) (r 9#5) (r 10#5) m0 m1 (r 15#5) h10 h15'
  have a1 : accR r1 = accR r + leBytesToNum blk + 2 ^ 128 := by
    rw [accR_eq, accR_eq, e8, e9, e10, hsum, hm]
  have k1 : keyR r1 = c.rN := by unfold keyR; rw [e16, e17]; exact hkey
  obtain ⟨b10', H, hH⟩ := polyMul_acc ho (by rw [e10]; omega) (by rw [e16]; exact h16)
    (by rw [e17]; exact h17)
  have o16 : r' 16#5 = r 16#5 := by rw [ho.2.2.2 16#5 (by decide), e16]
  have o17 : r' 17#5 = r 17#5 := by rw [ho.2.2.2 17#5 (by decide), e17]
  refine ⟨b10', ?_, o16, o17⟩
  have hl : (c.adP ++ msg).length % 16 = 0 := by
    unfold Ctx.adP
    rw [List.length_append, Nat.add_mod, AeadNoLeaksK10OS.append_pad16_length_mod, hmsg]
  rw [← List.append_assoc, AeadNoLeaksK10OS.accumulate_append _ _ _ _ hl,
    AeadNoLeaksK10OS.accumulate_block _ _ _ hblk, Nat.mod_mod]
  have := modstep (accR r) (accumulate c.rN 0 (c.adP ++ msg)) (leBytesToNum blk + 2 ^ 128) c.rN
    (accR r') H hacc (by rw [hH, a1, k1, Nat.add_assoc])
  rw [this, Nat.add_assoc]

/-! ## `poly_mul` fetched at a text offset -/

theorem pm_dec : polyMulWords.map decode = pmIs.map some := by decide +kernel
theorem pm_get : ∀ k, k < 26 → (polyMulWords[k]?).bind decode = pmIs[k]? := by decide +kernel
theorem pm_len : pmIs.length = 26 := by decide +kernel

theorem pm_fetch {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl)
    {F : Nat} (S : Slice F polyMulWords) (hF : F % 4 = 0) (hlen : F + 4 * polyMulWords.length ≤ 28888)
    (hrel : (bsslAeadText.relocs.all fun r =>
      decide (r.off < F ∨ F + 4 * polyMulWords.length ≤ r.off)) = true)
    {m : Memory} (hCL : (P pl ex).CodeLoaded m) :
    ∀ k, k < 26 → (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 F + BitVec.ofNat 64 (4 * k)) =
      (polyMulWords[k]?).bind decode := by
  intro k hk
  rw [pm_get k hk, List.getElem?_eq_getElem (by rw [pm_len]; exact hk)]
  exact fetch_block hP S pm_dec hF hlen hrel m k _ hCL

/-! ## Memory at the labels -/

section memk
variable {c : Ctx}

/-- The input from byte `k` on. -/
theorem inp_readable (hc : Hyp c) {m : Memory} {k : Nat} (hk : k ≤ c.n) (hm : m ⊨ c.memK k) :
    Readable m (c.g.io.inp + BitVec.ofNat 64 k) (c.g.io.x.drop k) :=
  ioMid_readable (pre hc).2 (by rw [pt_length]; exact hk) hm

theorem rd_inp (hc : Hyp c) {m : Memory} {k : Nat} (hk : k ≤ c.n) (hm : m ⊨ c.memK k) (len : Nat)
    (hl : k + len ≤ c.n) : Rd m (c.g.io.inp + BitVec.ofNat 64 k) len := by
  have := rd_of (inp_readable hc hk hm) 0 len (by simp; unfold Ctx.n at hl; omega)
  simpa using this

theorem read_inp (hc : Hyp c) {m : Memory} {k : Nat} (hk : k ≤ c.n) (hm : m ⊨ c.memK k) (off : Nat)
    (hl : k + off + 16 ≤ c.n) :
    vbytes (m.read128 (c.g.io.inp + BitVec.ofNat 64 k + BitVec.ofNat 64 off)) =
      (c.g.io.x.drop (k + off)).take 16 := by
  rw [vbytes_read128 (inp_readable hc hk hm) off (by simp; unfold Ctx.n at hl; omega), List.drop_drop]

/-- Storing the 16 ciphertext bytes `[k, k + 16)`. -/
theorem store16 (hc : Hyp c) {m : Memory} {k : Nat} (hk : k + 16 ≤ c.n) (hm : m ⊨ c.memK k)
    (w : BitVec 128) (hw : vbytes w = (c.pt.drop k).take 16) :
    m.canWrite (c.g.io.out + BitVec.ofNat 64 k) 16 = true ∧
      (m.write128 (c.g.io.out + BitVec.ofNat 64 k) w ⊨ c.memK (k + 16)) :=
  ioMid_write128 (by rw [pt_length]; exact hk) (by have := n_le_o hc; omega) hm w hw

end memk

end AeadNoLeaksK10O.L
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Fin
/-! # Open kernel: finalize (`0xe70–0xf38`)

`FinA` (`umov x11/x12` of `v31`, `poly_add`), `poly_mul` at `0xe84`, `FinC` (final reduction, `+ S`,
`stp x8, x9, [x5]`) and the epilogue at `0xf24`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK10O

open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK10Kern AeadNoLeaksK10OS
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem fin_pmSlice : Slice 20420 polyMulWords := by unfold Slice polyMulWords; decide +kernel
theorem fin_pmRel : (bsslAeadText.relocs.all fun r =>
    decide (r.off < 20420 ∨ 20420 + 4 * polyMulWords.length ≤ r.off)) = true := by decide +kernel
theorem fin_epiSlice : Slice 20580 epiWords := by unfold Slice epiWords; decide +kernel
theorem fin_epiRel : (bsslAeadText.relocs.all fun r =>
    decide (r.off < 20580 ∨ 20580 + 24 ≤ r.off)) = true := by decide +kernel

theorem restV_trunc (v v0 : BitVec 5 → BitVec 128) :
    ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 → (restV v v0 k).truncate 64 = (v0 k).truncate 64 := by
  intro k h1 h2
  have hk : k ∈ [8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5] := by
    revert h1 h2; revert k; decide
  have e : ∀ x : BitVec 128, ((x.truncate 64).zeroExtend 128).truncate 64 = x.truncate 64 := by
    intro x; apply BitVec.eq_of_toNat_eq; simp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [restV, upd, e]

theorem splice_tag (fb A B : List (BitVec 8)) (hA : A.length = 8) (hB : B.length = 8) (hfb : 16 ≤ fb.length) :
    splice (splice fb (8 * 0) A) (8 * 0 + 8) B = A ++ B ++ fb.drop 16 := by
  simp only [splice, Nat.mul_zero, Nat.zero_add, List.take_zero, List.nil_append, hA, hB]
  rw [List.take_left' hA, List.drop_append, hA, List.drop_drop]
  simp only [Nat.sub_self, List.drop_zero, List.drop_eq_nil_of_le (show A.length ≤ 16 by omega),
    List.nil_append, List.append_assoc]

section
variable {c : Ctx}

theorem dataBytes_length (hc : Hyp c) : c.dataBytes.length = 48 := by
  have h := (L.pre hc).1
  unfold Ctx.dataBytes
  simp [h.2.1, h.2.2.1, zeros]

theorem s0x5 (c : Ctx) : c.s0.readReg64 .x5 = c.data := readGpr_eq c.s0 5#5 (by decide)

/-- The memory of `memK n` with the tag in `data` is the contract's postcondition. -/
theorem fin_post (hc : Hyp c) {m : Memory} (rest : List (BitVec 8)) (hr : rest.length = 32)
    (hm : m ⊨ (c.data ↦ₛ (aeadTag c.g.key c.g.nonce c.g.ad c.g.io.x ++ rest)) ∗
      (ioMid c.g.io c.pt c.n ∗ argPost c.g.adAt c.adPtr c.g.ad ∗
        (c.sp1 ↦ₛ saved c.s0.regs.regs c.s0.vregs.regs) ∗ Lent c.env.pl ∗ c.R)) (sf : State) :
    m ⊨ (kernelOpenSpec 80).post c.g c.s0 sf ∗ Lent c.env.pl ∗ c.R := by
  have hna := (L.pre hc).1.1
  have he := ioMid_end (b := c.g.io) c.pt c.n (L.pt_length c)
  have hio : ioMid c.g.io c.pt c.n =
      c.g.io.post (chacha20Encrypt c.g.key 1#32 c.g.nonce c.g.io.x ++ c.g.io.o.drop c.g.io.x.length) := by
    rw [he]; unfold IoBuf.NoAlias at hna
    rcases hmode : c.g.io.mode with _ | _ | _
    · rfl
    · rfl
    · exact absurd hmode hna
  rw [hio] at hm
  have hfr : (c.sp1 ↦ₛ saved c.s0.regs.regs c.s0.vregs.regs) ⊢ frame c.s0 80 := by
    have := bytes_entails_memRegion c.sp1 (saved c.s0.regs.regs c.s0.vregs.regs)
    rwa [saved_length] at this
  have hex : (c.data ↦ₛ (aeadTag c.g.key c.g.nonce c.g.ad c.g.io.x ++ rest)) ⊢
      ∃∗ rest' : List (BitVec 8), ⌜rest'.length = 32⌝ ∗
        (c.data ↦ₛ (aeadTag c.g.key c.g.nonce c.g.ad c.g.io.x ++ rest')) :=
    SepProp.entails_iff.mpr fun h hh => SepProp.holds_sepExists_iff.mpr ⟨rest, pure_sepConj_holds.mpr ⟨hr, hh⟩⟩
  simp only [kernelOpenSpec, s0x5]
  refine Satisfies.mono ?_ hm
  refine Entails.trans (sepConj_mono hex (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
    (sepConj_mono hfr (Entails.refl _))))) (Entails.of_eq ?_)
  ac_rfl

end

theorem fin_ok (c : Ctx) (hc : Hyp c) : KFin c := by
  intro s hs
  have hP := L.hP hc
  have hcpu := L.hcpu hc
  have hfx := hs.fix
  have hpo := hs.poly
  refine reachFinA hP s _ hfx.run hfx.cl (by rw [hs.pc]; rfl) (L.al hc hfx.sp) ?_
  intro r1 pc1 cl1 sp1 _
  have m1 : (runI iFinA s).mem = s.mem := FinASeg.out_mem s
  refine Reach.congr (mkS_self (runI iFinA s)) ?_
  rw [pc1]
  refine Reach.trans (reach_polyMul r1 (L.pm_fetch hP fin_pmSlice (by decide) (by decide) fin_pmRel cl1)
    (runI iFinA s).regs.regs _
    (Q := fun t => ∃ r' ps', t = mkS (runI iFinA s) (c.env.pl.base + BitVec.ofNat 64 20524) r'
      (runI iFinA s).sp ps' (runI iFinA s).mem (runI iFinA s).vregs.regs ∧
      PolyMulOut (runI iFinA s).regs.regs r')
    (fun r' ps' ho => ⟨r', ps', by rw [BitVec.add_assoc]; rfl, ho⟩)) ?_
  rintro _ ⟨r2, ps2, rfl, ho⟩
  -- the length block
  have hlen : (umovL 64 0 (s.vregs.regs 31#5)).toNat + 2 ^ 64 * (umovL 64 1 (s.vregs.regs 31#5)).toNat =
      leBytesToNum (numTo8LeBytes c.g.ad.length ++ numTo8LeBytes c.n) := by
    rw [umovL_pair, hfx.v31, lenV, append64_toNat, AeadNoLeaksK10OS.leBytesToNum_lengths]
  obtain ⟨b10, hacc, k16, k17⟩ := L.poly_blk c (msg := c.x ++ pad16 c.x)
    (blk := numTo8LeBytes c.g.ad.length ++ numTo8LeBytes c.n) (append_pad16_length_mod _)
    (by simp [AeadNoLeaksK10Kern.numTo8LeBytes_length]) hpo.acc hpo.key hpo.k16 hpo.k17 hpo.a10 hfx.x15
    (FinASeg.out_x8 s) (FinASeg.out_x9 s) (FinASeg.out_x10 s) (FinASeg.x_keep s 16#5 (by decide))
    (FinASeg.x_keep s 17#5 (by decide)) hlen ho
  have hacc' : accR r2 % p1305 = accumulate c.rN 0 (macData c.g.ad c.x) % p1305 := by
    rw [hacc, AeadNoLeaksK10OS.macData_eq]; rfl
  -- registers of interest after poly_mul
  have kp : ∀ i : BitVec 5, (i.toNat < 8 ∨ 14 < i.toNat) → r2 i = s.regs.regs i := by
    intro i hi
    rw [ho.2.2.2 i hi, FinASeg.x_keep s i (by revert hi; revert i; decide)]
  have k5 : r2 5#5 = c.data := by rw [kp 5#5 (by decide), hfx.x5]
  have k15 : r2 15#5 = 1#64 := by rw [kp 15#5 (by decide), hfx.x15]
  -- memory: `data` in front
  have hD : s.mem ⊨ (c.data ↦ₛ c.dataBytes) ∗ (ioMid c.g.io c.pt c.n ∗ argPost c.g.adAt c.adPtr c.g.ad ∗
      (c.sp1 ↦ₛ saved c.s0.regs.regs c.s0.vregs.regs) ∗ Lent c.env.pl ∗ c.R) :=
    Satisfies.of_eq hs.mem (by unfold Ctx.memK Ctx.rest; ac_rfl)
  have hdl := dataBytes_length hc
  set t := mkS (runI iFinA s) (c.env.pl.base + BitVec.ofNat 64 20524) r2 (runI iFinA s).sp ps2
    (runI iFinA s).mem (runI iFinA s).vregs.regs with ht
  have tsp : t.sp = c.sp1 := by rw [ht, mkS_sp, sp1, hfx.sp]
  refine reachFinC hP t _ r1 cl1 rfl (L.al hc tsp) ?_ ?_
  · show Wr (runI iFinA s).mem (r2 5#5) 16
    rw [m1, k5]
    exact L.wr_of fun i hi => by rw [(sat_bytes_read hD i (by omega)).2.1]; rfl
  intro r3 pc3 cl3 sp3 _
  have et : t.regs.regs = r2 := rfl
  have ev : t.vregs.regs 27#5 = BitVec.ofNat 128 c.sN := by
    show (runI iFinA s).vregs.regs 27#5 = _
    rw [FinASeg.v_keep s 27#5 (by decide), hpo.v27]
  -- the stored tag
  have hsN : c.sN < 2 ^ 128 := by
    unfold Ctx.sN
    have := AeadNoLeaksK10Kern.leBytesToNum_lt (((c.kb 0).drop 16).take 16)
    have hl : (((c.kb 0).drop 16).take 16).length ≤ 16 := by simp
    exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) hl |>.trans (by decide))
  have hne : macData c.g.ad c.x ≠ [] := by
    intro h; have := congrArg List.length h; simp [macData, AeadNoLeaksK10Kern.numTo8LeBytes_length] at this
  have htag := fin_words (r2 8#5) (r2 9#5) (r2 10#5) (r2 15#5) (t.vregs.regs 27#5) c.rN c.sN
    (macData c.g.ad c.x) hne b10 k15 hacc' ev hsN
  have hT : numTo16LeBytes (accumulate c.rN 0 (macData c.g.ad c.x) + c.sN) =
      aeadTag c.g.key c.g.nonce c.g.ad c.g.io.x := by
    rw [AeadNoLeaksK10OS.aeadTag_eq]; rfl
  set u := runI iFinC t with hu
  have key : ∀ w1 w2 : BitVec 64, unpack64 w1 ++ unpack64 w2 = aeadTag c.g.key c.g.nonce c.g.ad c.g.io.x →
      ((s.mem.write64 c.data w1).write64 (c.data + 8#64) w2) ⊨
        (c.data ↦ₛ (aeadTag c.g.key c.g.nonce c.g.ad c.g.io.x ++ c.dataBytes.drop 16)) ∗
        (ioMid c.g.io c.pt c.n ∗ argPost c.g.adAt c.adPtr c.g.ad ∗
          (c.sp1 ↦ₛ saved c.s0.regs.regs c.s0.vregs.regs) ∗ Lent c.env.pl ∗ c.R) := by
    intro w1 w2 hw
    obtain ⟨-, -, -, h⟩ := frame_pair hD 0 (by omega) w1 w2 c.data (by simp)
    rwa [splice_tag _ _ _ (by simp) (by simp) (by omega), hw] at h
  have tm : t.mem = s.mem := m1
  have um := FinCSeg.out_mem t
  rw [et, k5, tm] at um
  have hW := key _ _ (htag.trans hT)
  rw [← um] at hW
  -- the epilogue
  refine Reach.congr (mkS_self u) ?_
  rw [pc3]
  have usp : u.sp = c.sp1 := by rw [sp3, tsp]
  have hal : u.sp &&& 0b1111#64 = 0#64 := by
    have := L.al hc usp; simpa [State.spAligned] using this
  have hM : u.mem ⊨ (u.sp ↦ₛ saved c.s0.regs.regs c.s0.vregs.regs) ∗
      ((c.data ↦ₛ (aeadTag c.g.key c.g.nonce c.g.ad c.g.io.x ++ c.dataBytes.drop 16)) ∗
        ioMid c.g.io c.pt c.n ∗ argPost c.g.adAt c.adPtr c.g.ad ∗ Lent c.env.pl ∗ c.R) := by
    rw [usp]; exact Satisfies.of_eq hW (by ac_rfl)
  refine epilogue hP hcpu fin_epiSlice (fun k hk => relocAt_none_of_range fin_epiRel (by omega) (by omega))
    ⟨by decide, by decide⟩ r3 cl3 hal c.s0.regs.regs c.s0.vregs.regs hM ?_
  intro _
  have nk : ∀ k : BitVec 5, 19 ≤ k.toNat → k ∉ ([8#5, 9#5, 10#5, 11#5, 12#5, 13#5] : List (BitVec 5)) := by
    decide
  refine Reach.done (done_of_mkS r3 rfl ?_ ?_ (restV_trunc _ _) ?_)
  · rw [usp]; unfold Ctx.sp1; bv_omega
  · intro k h1 h2
    by_cases e29 : k = 29#5
    · subst e29; simp [upd]
    · have e30 : k ≠ 30#5 := by intro e; subst e; simp at h2
      rw [upd_ne _ _ e30, upd_ne _ _ e29, FinCSeg.x_keep t k (nk k h1), et, kp k (Or.inr (by omega))]
      exact hfx.cs k h1 (by have : k.toNat ≠ 29 := fun h => e29 (BitVec.eq_of_toNat_eq h); omega)
  · exact fin_post hc (c.dataBytes.drop 16) (by simp [hdl]) (Satisfies.of_eq hW (by ac_rfl)) _

end AeadNoLeaksK10O
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.MainCmpChain
/-! Generated by `gen.py`: segment `MainCmp`, function offsets 0x110 to 0x114 of
`chacha20_poly1305_open` (text offsets 0x4250 to 0x4254). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem sMainCmp : Slice 16976 wMainCmp := by unfold Slice wMainCmp; decide +kernel
theorem dMainCmp : wMainCmp.map decode = iMainCmp.map some := by decide +kernel
theorem gMainCmp : ∀ i ∈ iMainCmp, Good i := by
  unfold iMainCmp
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_multi _ _ _ _ _ _ _ _
    | exact good_ldpx _ _ _
    | exact good_stpx _ _ _
    | exact good_ldrx _ _ _ _
    | exact good_strx _ _ _
theorem chainMainCmp (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (h : ∀ d : BitVec 5 → Nat, Rel [] s d (runI iMainCmp s) → Q (runI iMainCmp s)) :
    chain Q iMainCmp s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [] iMainCmp (fun _ => 0) d acc ∧ (True) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iMainCmp
      exact
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      Sim.nil _ _)), ?val, ?perm⟩
    case val => exact trivial
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | skip
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r )

theorem reachMainCmp {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 16976) (hal : s.spAligned = true)
    (h : (runI iMainCmp s).status = .Running →
      (runI iMainCmp s).pc = pl.base + BitVec.ofNat 64 16980 →
      (P pl ex).CodeLoaded (runI iMainCmp s).mem → (runI iMainCmp s).sp = s.sp →
      Mono s.mem (runI iMainCmp s).mem → Reach cpu (P pl ex) (runI iMainCmp s) Q)
    (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  refine reach_block' hcpu hP sMainCmp dMainCmp gMainCmp (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainMainCmp s _ hal  (fun _ r  => fun a b c => h a b c r.sp r.mono)

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.MainCmpRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `MainCmp`
(function offsets 0x110 to 0x114 of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.MainCmpSeg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

theorem run_eq : T.run iMainCmp T.init = some sym ∧ T.snap sym = (V, X, Mm, F) := by
  obtain ⟨σ, h1, h2⟩ := T.of_snap (is := iMainCmp) (t := (V, X, Mm, F)) (by decide +kernel)
  unfold sym; rw [h1]; exact ⟨rfl, h2⟩

theorem agree (s : State) : T.Agree s (runI iMainCmp s) sym := T.run_agree run_eq.1 s

/-- The general registers the part writes are among `[]`. -/
theorem x_keep (s : State) (r : BitVec 5) (h : r ∉ ([] : List (BitVec 5))) :
    (runI iMainCmp s).regs.regs r = s.regs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([] : List (BitVec 5)) →
      X.getD k.val (.lit 0#64) = .reg (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).x, e, T.snap_x run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

/-- The vector registers the part writes are among `[]`. -/
theorem v_keep (s : State) (r : BitVec 5) (h : r ∉ ([] : List (BitVec 5))) :
    (runI iMainCmp s).vregs.regs r = s.vregs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([] : List (BitVec 5)) →
      V.getD k.val (.lit 0#128) = .v (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).v, e, T.snap_v run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

theorem out_mem (s : State) : (runI iMainCmp s).mem =
    s.mem := by
  rw [(agree s).m, T.snap_m run_eq.2]
  show T.M.den s .init = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_flags (s : State) : (runI iMainCmp s).pstate =
    (AddWithCarry64 (s.regs.regs 2#5) (~~~((0x0c0#12).zeroExtend 64)) true).2 := by
  rw [(agree s).f, T.snap_f run_eq.2]
  show T.flagsDen s (some ((.reg 2#5), (.not (.lit ((0x0c0#12).zeroExtend 64))), (.lit true))) = _
  simp only [T.flagsDen, T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

end AeadNoLeaksK10Kern.MainCmpSeg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.MainCntChain
/-! Generated by `gen.py`: segment `MainCnt`, function offsets 0x15c to 0x170 of
`chacha20_poly1305_open` (text offsets 0x429c to 0x42b0). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem sMainCnt : Slice 17052 wMainCnt := by unfold Slice wMainCnt; decide +kernel
theorem dMainCnt : wMainCnt.map decode = iMainCnt.map some := by decide +kernel
theorem gMainCnt : ∀ i ∈ iMainCnt, Good i := by
  unfold iMainCnt
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_multi _ _ _ _ _ _ _ _
    | exact good_ldpx _ _ _
    | exact good_stpx _ _ _
    | exact good_ldrx _ _ _ _
    | exact good_strx _ _ _
theorem chainMainCnt (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (h : ∀ d : BitVec 5 → Nat, Rel [] s d (runI iMainCnt s) → Q (runI iMainCnt s)) :
    chain Q iMainCnt s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [] iMainCnt (fun _ => 0) d acc ∧ (True) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iMainCnt
      exact
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      Sim.nil _ _)))))), ?val, ?perm⟩
    case val => exact trivial
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | skip
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r )

theorem reachMainCnt {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 17052) (hal : s.spAligned = true)
    (h : (runI iMainCnt s).status = .Running →
      (runI iMainCnt s).pc = pl.base + BitVec.ofNat 64 17072 →
      (P pl ex).CodeLoaded (runI iMainCnt s).mem → (runI iMainCnt s).sp = s.sp →
      Mono s.mem (runI iMainCnt s).mem → Reach cpu (P pl ex) (runI iMainCnt s) Q)
    (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  refine reach_block' hcpu hP sMainCnt dMainCnt gMainCnt (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainMainCnt s _ hal  (fun _ r  => fun a b c => h a b c r.sp r.mono)

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.MainCntRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `MainCnt`
(function offsets 0x15c to 0x170 of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.MainCntSeg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

theorem run_eq : T.run iMainCnt T.init = some sym ∧ T.snap sym = (V, X, Mm, F) := by
  obtain ⟨σ, h1, h2⟩ := T.of_snap (is := iMainCnt) (t := (V, X, Mm, F)) (by decide +kernel)
  unfold sym; rw [h1]; exact ⟨rfl, h2⟩

theorem agree (s : State) : T.Agree s (runI iMainCnt s) sym := T.run_agree run_eq.1 s

theorem out_x6 (s : State) : (runI iMainCnt s).regs.regs 6#5 =
    ((((0x000a#16).zeroExtend 64) <<< 0) - (((s.regs.regs 2#5) >>> 4) - ((0x00a#12).zeroExtend 64))) := by
  rw [(agree s).x, T.snap_x run_eq.2 6 (by decide)]
  show T.A.den s (.sub (.lit (((0x000a#16).zeroExtend 64) <<< 0)) (.sub (.lsr (.reg 2#5) 4) (.lit ((0x00a#12).zeroExtend 64)))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_x7 (s : State) : (runI iMainCnt s).regs.regs 7#5 =
    (cselF .LE (((0x000a#16).zeroExtend 64) <<< 0) (~~~(((s.regs.regs 2#5) >>> 4) - ((0x00a#12).zeroExtend 64))) true (((0x000a#16).zeroExtend 64) <<< 0) (((s.regs.regs 2#5) >>> 4) - ((0x00a#12).zeroExtend 64))) := by
  rw [(agree s).x, T.snap_x run_eq.2 7 (by decide)]
  show T.A.den s (.csel .LE (.lit (((0x000a#16).zeroExtend 64) <<< 0)) (.not (.sub (.lsr (.reg 2#5) 4) (.lit ((0x00a#12).zeroExtend 64)))) (.lit true) (.lit (((0x000a#16).zeroExtend 64) <<< 0)) (.sub (.lsr (.reg 2#5) 4) (.lit ((0x00a#12).zeroExtend 64)))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

/-- The general registers the part writes are among `[4#5, 6#5, 7#5]`. -/
theorem x_keep (s : State) (r : BitVec 5) (h : r ∉ ([4#5, 6#5, 7#5] : List (BitVec 5))) :
    (runI iMainCnt s).regs.regs r = s.regs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([4#5, 6#5, 7#5] : List (BitVec 5)) →
      X.getD k.val (.lit 0#64) = .reg (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).x, e, T.snap_x run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

/-- The vector registers the part writes are among `[]`. -/
theorem v_keep (s : State) (r : BitVec 5) (h : r ∉ ([] : List (BitVec 5))) :
    (runI iMainCnt s).vregs.regs r = s.vregs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([] : List (BitVec 5)) →
      V.getD k.val (.lit 0#128) = .v (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).v, e, T.snap_v run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

theorem out_mem (s : State) : (runI iMainCnt s).mem =
    s.mem := by
  rw [(agree s).m, T.snap_m run_eq.2]
  show T.M.den s .init = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

end AeadNoLeaksK10Kern.MainCntSeg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.MainHChain
/-! Generated by `gen.py`: segment `MainH`, function offsets 0x180 to 0x190 of
`chacha20_poly1305_open` (text offsets 0x42c0 to 0x42d0). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem sMainH : Slice 17088 wMainH := by unfold Slice wMainH; decide +kernel
theorem dMainH : wMainH.map decode = iMainH.map some := by decide +kernel
theorem gMainH : ∀ i ∈ iMainH, Good i := by
  unfold iMainH
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_multi _ _ _ _ _ _ _ _
    | exact good_ldpx _ _ _
    | exact good_stpx _ _ _
    | exact good_ldrx _ _ _ _
    | exact good_strx _ _ _
theorem chainMainH (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 3#5)) 16)
    (h : ∀ d : BitVec 5 → Nat, Rel [3#5] s d (runI iMainH s) → d 3#5 = 16 → Q (runI iMainH s)) :
    chain Q iMainH s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [3#5] iMainH (fun _ => 0) d acc ∧ (d 3#5 = 16) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iMainH
      exact
      (Sim.cons (one_ldpx_post 0x0b#5 0x0c#5 0x03#5 0x0000000000000010#64 (by decide) (by decide) (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩))) <|
      Sim.nil _ _))))), ?val, ?perm⟩
    case val => exact rfl
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | exact hI.perm (by decide)
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r hd)

theorem reachMainH {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 17088) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 3#5)) 16)
    (h : (runI iMainH s).status = .Running →
      (runI iMainH s).pc = pl.base + BitVec.ofNat 64 17104 →
      (P pl ex).CodeLoaded (runI iMainH s).mem → (runI iMainH s).sp = s.sp →
      Mono s.mem (runI iMainH s).mem → Reach cpu (P pl ex) (runI iMainH s) Q)
    (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  refine reach_block' hcpu hP sMainH dMainH gMainH (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainMainH s _ hal hI (fun _ r _ => fun a b c => h a b c r.sp r.mono)

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.MainHRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `MainH`
(function offsets 0x180 to 0x190 of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.MainHSeg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

theorem run_eq : T.run iMainH T.init = some sym ∧ T.snap sym = (V, X, Mm, F) := by
  obtain ⟨σ, h1, h2⟩ := T.of_snap (is := iMainH) (t := (V, X, Mm, F)) (by decide +kernel)
  unfold sym; rw [h1]; exact ⟨rfl, h2⟩

theorem agree (s : State) : T.Agree s (runI iMainH s) sym := T.run_agree run_eq.1 s

theorem out_x3 (s : State) : (runI iMainH s).regs.regs 3#5 =
    ((s.regs.regs 3#5) + 0x0000000000000010#64) := by
  rw [(agree s).x, T.snap_x run_eq.2 3 (by decide)]
  show T.A.den s (.add (.reg 3#5) 0x0000000000000010#64) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_x8 (s : State) : (runI iMainH s).regs.regs 8#5 =
    (adcV (s.regs.regs 8#5) (Memory.read64 s.mem (s.regs.regs 3#5)) false) := by
  rw [(agree s).x, T.snap_x run_eq.2 8 (by decide)]
  show T.A.den s (.adc (.reg 8#5) (.ld .init (.reg 3#5)) (.lit false)) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_x9 (s : State) : (runI iMainH s).regs.regs 9#5 =
    (adcV (s.regs.regs 9#5) (Memory.read64 s.mem ((s.regs.regs 3#5) + 8#64)) (adcC (s.regs.regs 8#5) (Memory.read64 s.mem (s.regs.regs 3#5)) false)) := by
  rw [(agree s).x, T.snap_x run_eq.2 9 (by decide)]
  show T.A.den s (.adc (.reg 9#5) (.ld .init (.add (.reg 3#5) 8#64)) (.carry (.reg 8#5) (.ld .init (.reg 3#5)) (.lit false))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_x10 (s : State) : (runI iMainH s).regs.regs 10#5 =
    (adcV (s.regs.regs 10#5) (s.regs.regs 15#5) (adcC (s.regs.regs 9#5) (Memory.read64 s.mem ((s.regs.regs 3#5) + 8#64)) (adcC (s.regs.regs 8#5) (Memory.read64 s.mem (s.regs.regs 3#5)) false))) := by
  rw [(agree s).x, T.snap_x run_eq.2 10 (by decide)]
  show T.A.den s (.adc (.reg 10#5) (.reg 15#5) (.carry (.reg 9#5) (.ld .init (.add (.reg 3#5) 8#64)) (.carry (.reg 8#5) (.ld .init (.reg 3#5)) (.lit false)))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

/-- The general registers the part writes are among `[3#5, 8#5, 9#5, 10#5, 11#5, 12#5]`. -/
theorem x_keep (s : State) (r : BitVec 5) (h : r ∉ ([3#5, 8#5, 9#5, 10#5, 11#5, 12#5] : List (BitVec 5))) :
    (runI iMainH s).regs.regs r = s.regs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([3#5, 8#5, 9#5, 10#5, 11#5, 12#5] : List (BitVec 5)) →
      X.getD k.val (.lit 0#64) = .reg (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).x, e, T.snap_x run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

/-- The vector registers the part writes are among `[]`. -/
theorem v_keep (s : State) (r : BitVec 5) (h : r ∉ ([] : List (BitVec 5))) :
    (runI iMainH s).vregs.regs r = s.vregs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([] : List (BitVec 5)) →
      V.getD k.val (.lit 0#128) = .v (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).v, e, T.snap_v run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

theorem out_mem (s : State) : (runI iMainH s).mem =
    s.mem := by
  rw [(agree s).m, T.snap_m run_eq.2]
  show T.M.den s .init = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

end AeadNoLeaksK10Kern.MainHSeg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.MainNopChain
/-! Generated by `gen.py`: segment `MainNop`, function offsets 0x174 to 0x180 of
`chacha20_poly1305_open` (text offsets 0x42b4 to 0x42c0). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem sMainNop : Slice 17076 wMainNop := by unfold Slice wMainNop; decide +kernel
theorem dMainNop : wMainNop.map decode = iMainNop.map some := by decide +kernel
theorem gMainNop : ∀ i ∈ iMainNop, Good i := by
  unfold iMainNop
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_multi _ _ _ _ _ _ _ _
    | exact good_ldpx _ _ _
    | exact good_stpx _ _ _
    | exact good_ldrx _ _ _ _
    | exact good_strx _ _ _
theorem chainMainNop (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (h : ∀ d : BitVec 5 → Nat, Rel [] s d (runI iMainNop s) → Q (runI iMainNop s)) :
    chain Q iMainNop s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [] iMainNop (fun _ => 0) d acc ∧ (True) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iMainNop
      exact
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      Sim.nil _ _)))), ?val, ?perm⟩
    case val => exact trivial
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | skip
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r )

theorem reachMainNop {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 17076) (hal : s.spAligned = true)
    (h : (runI iMainNop s).status = .Running →
      (runI iMainNop s).pc = pl.base + BitVec.ofNat 64 17088 →
      (P pl ex).CodeLoaded (runI iMainNop s).mem → (runI iMainNop s).sp = s.sp →
      Mono s.mem (runI iMainNop s).mem → Reach cpu (P pl ex) (runI iMainNop s) Q)
    (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  refine reach_block' hcpu hP sMainNop dMainNop gMainNop (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainMainNop s _ hal  (fun _ r  => fun a b c => h a b c r.sp r.mono)

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.MainNopRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `MainNop`
(function offsets 0x174 to 0x180 of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.MainNopSeg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

theorem run_eq : T.run iMainNop T.init = some sym ∧ T.snap sym = (V, X, Mm, F) := by
  obtain ⟨σ, h1, h2⟩ := T.of_snap (is := iMainNop) (t := (V, X, Mm, F)) (by decide +kernel)
  unfold sym; rw [h1]; exact ⟨rfl, h2⟩

theorem agree (s : State) : T.Agree s (runI iMainNop s) sym := T.run_agree run_eq.1 s

/-- The general registers the part writes are among `[]`. -/
theorem x_keep (s : State) (r : BitVec 5) (h : r ∉ ([] : List (BitVec 5))) :
    (runI iMainNop s).regs.regs r = s.regs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([] : List (BitVec 5)) →
      X.getD k.val (.lit 0#64) = .reg (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).x, e, T.snap_x run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

/-- The vector registers the part writes are among `[]`. -/
theorem v_keep (s : State) (r : BitVec 5) (h : r ∉ ([] : List (BitVec 5))) :
    (runI iMainNop s).vregs.regs r = s.vregs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([] : List (BitVec 5)) →
      V.getD k.val (.lit 0#128) = .v (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).v, e, T.snap_v run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

theorem out_mem (s : State) : (runI iMainNop s).mem =
    s.mem := by
  rw [(agree s).m, T.snap_m run_eq.2]
  show T.M.den s .init = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

end AeadNoLeaksK10Kern.MainNopSeg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.T64AChain
/-! Generated by `gen.py`: segment `T64A`, function offsets 0xd80 to 0xd84 of
`chacha20_poly1305_open` (text offsets 0x4ec0 to 0x4ec4). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem sT64A : Slice 20160 wT64A := by unfold Slice wT64A; decide +kernel
theorem dT64A : wT64A.map decode = iT64A.map some := by decide +kernel
theorem gT64A : ∀ i ∈ iT64A, Good i := by
  unfold iT64A
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_multi _ _ _ _ _ _ _ _
    | exact good_ldpx _ _ _
    | exact good_stpx _ _ _
    | exact good_ldrx _ _ _ _
    | exact good_strx _ _ _
theorem chainT64A (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (h : ∀ d : BitVec 5 → Nat, Rel [] s d (runI iT64A s) → Q (runI iT64A s)) :
    chain Q iT64A s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [] iT64A (fun _ => 0) d acc ∧ (True) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iT64A
      exact
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => List.forall_mem_nil _)) <|
      Sim.nil _ _)), ?val, ?perm⟩
    case val => exact trivial
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | skip
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r )

theorem reachT64A {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 20160) (hal : s.spAligned = true)
    (h : (runI iT64A s).status = .Running →
      (runI iT64A s).pc = pl.base + BitVec.ofNat 64 20164 →
      (P pl ex).CodeLoaded (runI iT64A s).mem → (runI iT64A s).sp = s.sp →
      Mono s.mem (runI iT64A s).mem → Reach cpu (P pl ex) (runI iT64A s) Q)
    (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  refine reach_block' hcpu hP sT64A dT64A gT64A (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainT64A s _ hal  (fun _ r  => fun a b c => h a b c r.sp r.mono)

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.T64ARegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `T64A`
(function offsets 0xd80 to 0xd84 of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.T64ASeg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

theorem run_eq : T.run iT64A T.init = some sym ∧ T.snap sym = (V, X, Mm, F) := by
  obtain ⟨σ, h1, h2⟩ := T.of_snap (is := iT64A) (t := (V, X, Mm, F)) (by decide +kernel)
  unfold sym; rw [h1]; exact ⟨rfl, h2⟩

theorem agree (s : State) : T.Agree s (runI iT64A s) sym := T.run_agree run_eq.1 s

/-- The general registers the part writes are among `[]`. -/
theorem x_keep (s : State) (r : BitVec 5) (h : r ∉ ([] : List (BitVec 5))) :
    (runI iT64A s).regs.regs r = s.regs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([] : List (BitVec 5)) →
      X.getD k.val (.lit 0#64) = .reg (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).x, e, T.snap_x run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

/-- The vector registers the part writes are among `[]`. -/
theorem v_keep (s : State) (r : BitVec 5) (h : r ∉ ([] : List (BitVec 5))) :
    (runI iT64A s).vregs.regs r = s.vregs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([] : List (BitVec 5)) →
      V.getD k.val (.lit 0#128) = .v (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).v, e, T.snap_v run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

theorem out_mem (s : State) : (runI iT64A s).mem =
    s.mem := by
  rw [(agree s).m, T.snap_m run_eq.2]
  show T.M.den s .init = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_flags (s : State) : (runI iT64A s).pstate =
    (AddWithCarry64 (s.regs.regs 2#5) (~~~((0x010#12).zeroExtend 64)) true).2 := by
  rw [(agree s).f, T.snap_f run_eq.2]
  show T.flagsDen s (some ((.reg 2#5), (.not (.lit ((0x010#12).zeroExtend 64))), (.lit true))) = _
  simp only [T.flagsDen, T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

end AeadNoLeaksK10Kern.T64ASeg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.T64BChain
/-! Generated by `gen.py`: segment `T64B`, function offsets 0xd88 to 0xda4 of
`chacha20_poly1305_open` (text offsets 0x4ec8 to 0x4ee4). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern
open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem sT64B : Slice 20168 wT64B := by unfold Slice wT64B; decide +kernel
theorem dT64B : wT64B.map decode = iT64B.map some := by decide +kernel
theorem gT64B : ∀ i ∈ iT64B, Good i := by
  unfold iT64B
  repeat' first
    | exact good_nil
    | refine good_cons ?_ ?_
    | exact good_pure fun _ _ => ⟨rfl, rfl, rfl⟩
    | exact good_multi _ _ _ _ _ _ _ _
    | exact good_ldpx _ _ _
    | exact good_stpx _ _ _
    | exact good_ldrx _ _ _ _
    | exact good_strx _ _ _
theorem chainT64B (s : State) (Q : State → Prop) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 1#5)) 16)
    (hO : Wr s.mem (baseVal s (some 0#5)) 16)
    (h : ∀ d : BitVec 5 → Nat, Rel [0#5, 1#5] s d (runI iT64B s) → d 0#5 = 16 → d 1#5 = 16 → Q (runI iT64B s)) :
    chain Q iT64B s := by
  obtain ⟨d, acc, hsim, hd, hperm⟩ : ∃ (d : BitVec 5 → Nat) (acc : List Acc),
      Sim [0#5, 1#5] iT64B (fun _ => 0) d acc ∧ (d 0#5 = 16 ∧ d 1#5 = 16) ∧
      (∀ a ∈ acc, Perm0 s a) := by
    refine ⟨_, _, (by
      unfold iT64B
      exact
      (Sim.cons (one_ld1n_post 0x0#2 1 0x14#5 0x01#5 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_st1n_post 0x0#2 1 0x14#5 0x00#5 (by decide) (by decide)) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      (Sim.cons (one_pure (fun _ => trivial) (fun _ => ⟨rfl, rfl⟩) (fun _ => (List.forall_mem_cons.mpr ⟨rfl, (List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩)⟩))) <|
      Sim.nil _ _)))))))), ?val, ?perm⟩
    case val => exact ⟨rfl, rfl⟩
    case perm =>
      simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
        implies_true, and_true, List.nil_append, List.cons_append]
      repeat' apply And.intro
      all_goals first | exact hI.perm (by decide) | exact hO.perm (by decide)
  exact sim_chain _ _ _ _ s hsim hperm (rel_self _ s hal)
    (fun r => h d r hd.1 hd.2)

theorem reachT64B {cpu : V2.Cpu} {pl : Placement} {ex : String → Option (State → State)}
    (hP : bsslAeadLib.Placeable pl) (s : State) (Q : State → Prop)
    (hrun : s.status = .Running) (hCL : (P pl ex).CodeLoaded s.mem)
    (hpc : s.pc = pl.base + BitVec.ofNat 64 20168) (hal : s.spAligned = true)
    (hI : Rd s.mem (baseVal s (some 1#5)) 16)
    (hO : Wr s.mem (baseVal s (some 0#5)) 16)
    (h : (runI iT64B s).status = .Running →
      (runI iT64B s).pc = pl.base + BitVec.ofNat 64 20196 →
      (P pl ex).CodeLoaded (runI iT64B s).mem → (runI iT64B s).sp = s.sp →
      Mono s.mem (runI iT64B s).mem → Reach cpu (P pl ex) (runI iT64B s) Q)
    (hcpu : CpuHas kbits cpu := by assumption) :
    Reach cpu (P pl ex) s Q := by
  refine reach_block' hcpu hP sT64B dT64B gT64B (by omega) (by decide) (by decide +kernel) hrun hCL
    hpc ?_
  exact chainT64B s _ hal hI hO (fun _ r _ _ => fun a b c => h a b c r.sp r.mono)

end AeadNoLeaksK10Kern
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Gen.T64BRegs
/-! Generated by `gen.py`: the registers, memory and flags after the segment `T64B`
(function offsets 0xd88 to 0xda4 of `chacha20_poly1305_open`) in terms of the entry state `s`:
`out_v<j>`, `out_x<n>` (registers the part writes), `x_keep`/`v_keep` (the others), `out_mem`,
`out_flags` (if the part sets flags).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

namespace AeadNoLeaksK10Kern.T64BSeg
open Arm64 Arm64.Obj AeadNoLeaksK10Fw AeadNoLeaksK10Kern

theorem run_eq : T.run iT64B T.init = some sym ∧ T.snap sym = (V, X, Mm, F) := by
  obtain ⟨σ, h1, h2⟩ := T.of_snap (is := iT64B) (t := (V, X, Mm, F)) (by decide +kernel)
  unfold sym; rw [h1]; exact ⟨rfl, h2⟩

theorem agree (s : State) : T.Agree s (runI iT64B s) sym := T.run_agree run_eq.1 s

theorem out_v0 (s : State) : (runI iT64B s).vregs.regs 0#5 =
    (s.vregs.regs 5#5) := by
  rw [(agree s).v, T.snap_v run_eq.2 0 (by decide)]
  show T.E.den s (.v 5#5) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v5 (s : State) : (runI iT64B s).vregs.regs 5#5 =
    (s.vregs.regs 10#5) := by
  rw [(agree s).v, T.snap_v run_eq.2 5 (by decide)]
  show T.E.den s (.v 10#5) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_v10 (s : State) : (runI iT64B s).vregs.regs 10#5 =
    (s.vregs.regs 15#5) := by
  rw [(agree s).v, T.snap_v run_eq.2 10 (by decide)]
  show T.E.den s (.v 15#5) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_x0 (s : State) : (runI iT64B s).regs.regs 0#5 =
    ((s.regs.regs 0#5) + 16#64) := by
  rw [(agree s).x, T.snap_x run_eq.2 0 (by decide)]
  show T.A.den s (.add (.reg 0#5) 16#64) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_x1 (s : State) : (runI iT64B s).regs.regs 1#5 =
    ((s.regs.regs 1#5) + 16#64) := by
  rw [(agree s).x, T.snap_x run_eq.2 1 (by decide)]
  show T.A.den s (.add (.reg 1#5) 16#64) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

theorem out_x2 (s : State) : (runI iT64B s).regs.regs 2#5 =
    ((s.regs.regs 2#5) - ((0x010#12).zeroExtend 64)) := by
  rw [(agree s).x, T.snap_x run_eq.2 2 (by decide)]
  show T.A.den s (.sub (.reg 2#5) (.lit ((0x010#12).zeroExtend 64))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

/-- The general registers the part writes are among `[0#5, 1#5, 2#5]`. -/
theorem x_keep (s : State) (r : BitVec 5) (h : r ∉ ([0#5, 1#5, 2#5] : List (BitVec 5))) :
    (runI iT64B s).regs.regs r = s.regs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([0#5, 1#5, 2#5] : List (BitVec 5)) →
      X.getD k.val (.lit 0#64) = .reg (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).x, e, T.snap_x run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

/-- The vector registers the part writes are among `[0#5, 5#5, 10#5, 20#5]`. -/
theorem v_keep (s : State) (r : BitVec 5) (h : r ∉ ([0#5, 5#5, 10#5, 20#5] : List (BitVec 5))) :
    (runI iT64B s).vregs.regs r = s.vregs.regs r := by
  have hk : ∀ k : Fin 32, BitVec.ofNat 5 k.val ∉ ([0#5, 5#5, 10#5, 20#5] : List (BitVec 5)) →
      V.getD k.val (.lit 0#128) = .v (BitVec.ofNat 5 k.val) := by decide +kernel
  have e : r = BitVec.ofNat 5 r.toNat := by simp
  rw [(agree s).v, e, T.snap_v run_eq.2 _ r.isLt, hk ⟨r.toNat, r.isLt⟩ (e ▸ h)]; rfl

theorem out_mem (s : State) : (runI iT64B s).mem =
    (Memory.write128 s.mem (s.regs.regs 0#5) ((Memory.read128 s.mem (s.regs.regs 1#5)) ^^^ (s.vregs.regs 0#5))) := by
  rw [(agree s).m, T.snap_m run_eq.2]
  show T.M.den s (.w128 .init (.reg 0#5) (.xor (.q .init (.reg 1#5)) (.v 0#5))) = _
  simp only [T.E.den, T.A.den, T.M.den, T.C.den]
  try rfl

end AeadNoLeaksK10Kern.T64BSeg
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.T64Ok
/-! # The 16-byte store loop of the open kernel (`0xd80–0xda4`)

`cmp x2, #16; b.lt 0xda8` (segment `T64A` and the branch), then `ld1 {v20}, [x1], #16;
eor v20, v20, v0; st1 {v20}, [x0], #16`, the rows shift `v0 ← v5 ← v10 ← v15`, `sub x2, x2, #16`
(`T64B`), `b 0xd80` (after q724's seal loop; open hashed the input before). -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AeadNoLeaksK10O

open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK10Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

namespace T64

theorem sBr1 : Slice 20164 [0x5400012b#32] := by unfold Slice; decide +kernel
theorem sBr2 : Slice 20196 [0x17fffff7#32] := by unfold Slice; decide +kernel

theorem fBr1 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl)
    {m : Memory} (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 20164) = some (.bCond .LT 0x0000000000000024#64) :=
  fetch1 hP sBr1 (by decide +kernel) (by decide) (by decide) (by decide +kernel) hCL

theorem fBr2 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl)
    {m : Memory} (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 20196) = some (.b 0xffffffffffffffdc#64) :=
  fetch1 hP sBr2 (by decide +kernel) (by decide) (by decide) (by decide +kernel) hCL

theorem notin19 (k : BitVec 5) (l : List (BitVec 5)) (hl : ∀ x ∈ l, x.toNat < 19) (hk : 19 ≤ k.toNat) :
    k ∉ l := fun h => by have := hl k h; omega

/-- `Poly` carries over when `x8–x10`, `x16`, `x17` and `v27` are kept. -/
theorem poly_keep {c : Ctx} {msg : List (BitVec 8)} {s s' : State} (h : Poly c msg s)
    (e8 : s'.regs.regs 8#5 = s.regs.regs 8#5) (e9 : s'.regs.regs 9#5 = s.regs.regs 9#5)
    (e10 : s'.regs.regs 10#5 = s.regs.regs 10#5) (e16 : s'.regs.regs 16#5 = s.regs.regs 16#5)
    (e17 : s'.regs.regs 17#5 = s.regs.regs 17#5) (e27 : s'.vregs.regs 27#5 = s.vregs.regs 27#5) :
    Poly c msg s' := by
  refine ⟨?_, by rw [e16]; exact h.k16, by rw [e17]; exact h.k17, by rw [e27]; exact h.v27,
    by rw [e10]; exact h.a10, ?_⟩
  · unfold keyR; rw [e16, e17]; exact h.key
  · unfold accR; rw [e8, e9, e10]; exact h.acc

theorem lt16_cond (n : Nat) (hn : n < 2 ^ 38) :
    ConditionHolds .LT (AddWithCarry64 (BitVec.ofNat 64 n) (~~~((0x010#12).zeroExtend 64)) true).2 =
      decide (n < 16) := by
  rw [cond_lt, toInt_small _ (by simp; omega), toInt_small _ (by decide)]
  simp only [BitVec.toNat_ofNat, Nat.reducePow]
  rw [Nat.mod_eq_of_lt (by omega)]
  simp

/-- One pass from `0xd80`. -/
theorem step (c : Ctx) (hc : Hyp c) (h16 : KT16 c) (k : Nat) (s : State) (hi : T64Inv c k s)
    (ih : 16 ≤ c.n - k → ∀ s', T64Inv c (k + 16) s' → Reach c.cpu c.p s' c.Q) :
    Reach c.cpu c.p s c.Q := by
  have hP := L.hP hc
  have hcpu := L.hcpu hc
  have hnl := L.n_lt hc
  have hF := hi.fix
  have hk := hi.k_le
  refine reachT64A hP s _ hF.run hF.cl (by rw [hi.pc]; rfl) (L.al hc hF.sp) ?_
  intro hrunA hpcA hclA hspA _
  have kA : ∀ i, (runI iT64A s).regs.regs i = s.regs.regs i := fun i => T64ASeg.x_keep s i (by simp)
  have vA : ∀ i, (runI iT64A s).vregs.regs i = s.vregs.regs i := fun i => T64ASeg.v_keep s i (by simp)
  have mA : (runI iT64A s).mem = s.mem := T64ASeg.out_mem s
  refine reach_bcond hrunA (by rw [hpcA]; exact fBr1 hP hclA) ?_
  have hcond : ConditionHolds .LT (runI iT64A s).pstate = decide (c.n - k < 16) := by
    rw [T64ASeg.out_flags, hi.x2, lt16_cond _ (by omega)]
  rw [hcond]
  by_cases hlt : c.n - k < 16
  · -- to the last partial block
    rw [decide_eq_true hlt, if_pos rfl]
    refine h16 k _ ⟨⟨hrunA, hclA, by rw [← hF.sp]; exact hspA, by rw [kA]; exact hF.x5,
      by rw [kA]; exact hF.x15, fun j h1 h2 => ?_, by rw [vA]; exact hF.v31⟩,
      ?_, hi.k16, hk, hlt, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [kA]; exact hF.cs j h1 h2
    · show (runI iT64A s).pc + 0x0000000000000024#64 = _
      rw [hpcA, BitVec.add_assoc]; rfl
    · rw [kA]; exact hi.x0
    · rw [kA]; exact hi.x1
    · rw [kA]; exact hi.x2
    · intro hkn
      show vbytes ((runI iT64A s).vregs.regs 0#5) = _
      rw [vA]
      have := hi.rows hkn 0 (by omega)
      simpa using this
    · exact poly_keep hi.poly (kA _) (kA _) (kA _) (kA _) (kA _) (vA _)
    · show (runI iT64A s).mem ⊨ _; rw [mA]; exact hi.mem
  -- one 16-byte block
  rw [decide_eq_false hlt]
  simp only [Bool.false_eq_true, if_false]
  have hge : 16 ≤ c.n - k := by omega
  have hk16 : k + 16 ≤ c.n := by omega
  have hkn : k < c.n := by omega
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = { runI iT64A s with pc := (runI iT64A s).pc + 4#64 } := ⟨_, rfl⟩
  rw [← hs2]
  have r2 : ∀ i, s2.regs.regs i = s.regs.regs i := fun i => by rw [hs2]; exact kA i
  have v2 : ∀ i, s2.vregs.regs i = s.vregs.regs i := fun i => by rw [hs2]; exact vA i
  have m2 : s2.mem = s.mem := by rw [hs2]; exact mA
  have sp2 : s2.sp = s.sp := by rw [hs2]; exact hspA
  generalize hw : s.mem.read128 (c.g.io.inp + BitVec.ofNat 64 k) ^^^ s.vregs.regs 0#5 = w
  have hwv : vbytes w = (c.pt.drop k).take 16 := by
    rw [← hw, vbytes_xor]
    have e1 := L.read_inp hc hk hi.mem 0 (by omega)
    simp only [BitVec.add_zero, Nat.add_zero] at e1
    have e2 := hi.rows hkn 0 (by omega)
    simp only [Nat.mul_zero, Nat.add_zero] at e2
    rw [e1, e2, L.pt_chunk c k hi.k16 hk16]
  have hst := L.store16 hc hk16 hi.mem w hwv
  refine reachT64B hP s2 _ (by rw [hs2]; exact hrunA) (by rw [m2]; exact hF.cl)
    (by rw [hs2]; show (runI iT64A s).pc + 4#64 = _; rw [hpcA, BitVec.add_assoc]; rfl)
    (L.al hc (by rw [sp2]; exact hF.sp)) ?_ ?_ ?_
  · simp only [baseVal]; rw [r2, hi.x1, m2]; exact L.rd_inp hc hk hi.mem 16 hk16
  · simp only [baseVal]; rw [r2, hi.x0, m2]
    exact L.wr_of_canWrite hst.1
  intro hrunB hpcB hclB hspB _
  refine reach_b hrunB (by rw [hpcB]; exact fBr2 hP hclB) ?_
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = { runI iT64B s2 with pc := (runI iT64B s2).pc + 0xffffffffffffffdc#64 } :=
    ⟨_, rfl⟩
  rw [← hs3]
  have r3 : ∀ i, s3.regs.regs i = (runI iT64B s2).regs.regs i := fun i => by rw [hs3]
  have v3 : ∀ i, s3.vregs.regs i = (runI iT64B s2).vregs.regs i := fun i => by rw [hs3]
  have keepX : ∀ i : BitVec 5, i ∉ ([0#5, 1#5, 2#5] : List (BitVec 5)) → s3.regs.regs i = s.regs.regs i := by
    intro i h1
    rw [r3, T64BSeg.x_keep s2 i h1, r2]
  have keepV : ∀ i : BitVec 5, i ∉ ([0#5, 5#5, 10#5, 20#5] : List (BitVec 5)) →
      s3.vregs.regs i = s.vregs.regs i := by
    intro i h1
    rw [v3, T64BSeg.v_keep s2 i h1, v2]
  apply ih hge
  refine ⟨⟨by rw [hs3]; exact hrunB, by rw [hs3]; exact hclB,
      by rw [hs3]; show (runI iT64B s2).sp = _; rw [hspB, sp2]; exact hF.sp,
      by rw [keepX _ (by decide)]; exact hF.x5,
      by rw [keepX _ (by decide)]; exact hF.x15,
      fun j h1 h2 => ?_, by rw [keepV _ (by decide)]; exact hF.v31⟩,
    ?_, by have := hi.k16; omega, by omega, by have := hi.lt; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [keepX _ (notin19 _ _ (by decide) h1)]
    exact hF.cs j h1 h2
  · rw [hs3]; show (runI iT64B s2).pc + 0xffffffffffffffdc#64 = _
    rw [hpcB, BitVec.add_assoc]; rfl
  · rw [r3, T64BSeg.out_x0, r2, hi.x0, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_add_ofNat]
  · rw [r3, T64BSeg.out_x1, r2, hi.x1, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_add_ofNat]
  · rw [r3, T64BSeg.out_x2, r2, hi.x2]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat, Nat.reducePow]
    rw [show ((0x010#12 : BitVec 12).zeroExtend 64).toNat = 16 by decide]
    omega
  · intro _ r hr
    have hd1 : (k + 16) / 64 = k / 64 := by have := hi.lt; have := hi.k16; omega
    have hd2 : (k + 16) % 64 = k % 64 + 16 := by have := hi.lt; have := hi.k16; omega
    rw [hd1, hd2]
    rw [hd2] at hr
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
    · have := hi.rows hkn 1 (by omega)
      show vbytes (s3.vregs.regs 0#5) = _
      rw [v3, T64BSeg.out_v0, v2]
      rw [show k % 64 + 16 + 16 * 0 = k % 64 + 16 * 1 by omega]
      exact this
    · have := hi.rows hkn 2 (by omega)
      show vbytes (s3.vregs.regs 5#5) = _
      rw [v3, T64BSeg.out_v5, v2]
      rw [show k % 64 + 16 + 16 * 1 = k % 64 + 16 * 2 by omega]
      exact this
    · have := hi.rows hkn 3 (by omega)
      show vbytes (s3.vregs.regs 10#5) = _
      rw [v3, T64BSeg.out_v10, v2]
      rw [show k % 64 + 16 + 16 * 2 = k % 64 + 16 * 3 by omega]
      exact this
  · exact poly_keep hi.poly (keepX _ (by decide)) (keepX _ (by decide)) (keepX _ (by decide))
      (keepX _ (by decide)) (keepX _ (by decide)) (keepV _ (by decide))
  · rw [hs3]; show (runI iT64B s2).mem ⊨ _
    rw [T64BSeg.out_mem, r2, r2, hi.x0, hi.x1, m2, v2, hw]
    exact hst.2

/-- The 16-byte loop. -/
theorem t64_ok (c : Ctx) (hc : Hyp c) (h16 : KT16 c) : KT64 c := by
  have main : ∀ d k s, c.n - k ≤ d → T64Inv c k s → Reach c.cpu c.p s c.Q := by
    intro d
    induction d with
    | zero => intro k s hd hi; exact step c hc h16 k s hi (fun h => absurd h (by omega))
    | succ d ih =>
      intro k s hd hi
      exact step c hc h16 k s hi (fun h s' hi' => ih (k + 16) s' (by omega) hi')
  intro k s hi
  exact main _ k s le_rfl hi

end T64

end AeadNoLeaksK10O
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.T16Ok
/-! # The last partial block of the open kernel (`0xda8–0xe6c`)

`cbz x2, finalize`; then the `m = n - k < 16` remaining input bytes are gathered into `v20`
(backwards, `ldrb` pre-index on `x7`, `ext #15` rotating up) with the mask `v21` (`0xff` per
byte gathered); `and`, hashed as one padded block (`adds/adcs/adc` with `x15 = 1`, `poly_mul`),
xored with the keystream `v0` and stored one byte at a time (`umov`, `strb` post-index on `x0`,
`ext #1` rotating down). -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AeadNoLeaksK10O

open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK10Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

namespace T16

theorem reach_cbz {cpu : V2.Cpu} {p : Program} {s : State} {Q : State → Prop} {t : BitVec 5}
    {off : BitVec 64} (ht : t ≠ 31#5) (hrun : s.status = .Running)
    (f : p.fetchMem s.mem s.pc = some (.cbz .W64 false (.gpr t) off))
    (k : Reach cpu p { s with pc := if s.regs.regs t = 0#64 then s.pc + off else s.pc + 4#64 } Q) :
    Reach cpu p s Q := by
  rw [← mkS_self s]
  refine Reach.mk hrun f ?_
  rw [ex_cbz _ ht]
  exact k

/-! ## The store loop (`0xe5c–0xe6c`) -/

/-! ## The compose loop (`0xdc0–0xdd4`) -/

/-! ## The padded block: `and`, hash, `poly_mul`, xor (`0xdd8–0xe58`) -/

end T16

end AeadNoLeaksK10O
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Hash
/-! # Shared steps: one `poly_mul` block at any text offset, 64-byte stores -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK10O.H

open Arm64 AeadNoLeaksK10Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK10Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

/-- `poly_mul` at text offset `F`, entered with `x8–x10` the `poly_add` of block `blk` onto the
accumulator of `r`: the accumulator becomes that of `adP ++ (msg ++ blk)`. -/
theorem pm_hash (c : Ctx) (hc : Hyp c) {F : Nat} (S : Slice F polyMulWords) (hF : F % 4 = 0)
    (hlen : F + 4 * polyMulWords.length ≤ 28888)
    (hrel : (bsslAeadText.relocs.all fun r =>
      decide (r.off < F ∨ F + 4 * polyMulWords.length ≤ r.off)) = true)
    (t : State) (hrun : t.status = .Running) (hcl : c.p.CodeLoaded t.mem)
    (hpc : t.pc = c.env.pl.base + BitVec.ofNat 64 F)
    {msg blk : List (BitVec 8)} (hmsg : msg.length % 16 = 0) (hblk : blk.length = 16)
    {r : BitVec 5 → BitVec 64} {m0 m1 : BitVec 64}
    (hacc : accR r % p1305 = accumulate c.rN 0 (c.adP ++ msg) % p1305) (hkey : keyR r = c.rN)
    (h16 : (r 16#5).toNat < 2 ^ 60) (h17 : (r 17#5).toNat < 2 ^ 60) (h10 : (r 10#5).toNat ≤ 4)
    (h15 : r 15#5 = 1#64)
    (e8 : t.regs.regs 8#5 = adcV (r 8#5) m0 false)
    (e9 : t.regs.regs 9#5 = adcV (r 9#5) m1 (adcC (r 8#5) m0 false))
    (e10 : t.regs.regs 10#5 = adcV (r 10#5) (r 15#5) (adcC (r 9#5) m1 (adcC (r 8#5) m0 false)))
    (e16 : t.regs.regs 16#5 = r 16#5) (e17 : t.regs.regs 17#5 = r 17#5)
    (hm : m0.toNat + 2 ^ 64 * m1.toNat = leBytesToNum blk) {Q : State → Prop}
    (k : ∀ (r' : BitVec 5 → BitVec 64) (ps' : PState),
      (∀ i : BitVec 5, (i.toNat < 8 ∨ 14 < i.toNat) → r' i = t.regs.regs i) →
      (r' 10#5).toNat ≤ 4 → accR r' % p1305 = accumulate c.rN 0 (c.adP ++ (msg ++ blk)) % p1305 →
      Reach c.cpu c.p (mkS t (c.env.pl.base + BitVec.ofNat 64 (F + 104)) r' t.sp ps' t.mem
        t.vregs.regs) Q) :
    Reach c.cpu c.p t Q := by
  have hP := L.hP hc
  refine Reach.congr (mkS_self t) ?_
  rw [hpc]
  refine Reach.trans (reach_polyMul hrun (L.pm_fetch hP S hF hlen hrel hcl) t.regs.regs t.pstate
    (Q := fun u => ∃ r' ps', u = mkS t (c.env.pl.base + BitVec.ofNat 64 (F + 104)) r' t.sp ps' t.mem
      t.vregs.regs ∧ PolyMulOut t.regs.regs r')
    (fun r' ps' ho => ⟨r', ps', by rw [add_add_ofNat], ho⟩)) ?_
  rintro _ ⟨r', ps', rfl, ho⟩
  obtain ⟨b10, hacc', -, -⟩ := L.poly_blk c hmsg hblk hacc hkey h16 h17 h10 h15 e8 e9 e10 e16 e17 hm ho
  exact k r' ps' ho.2.2.2 b10 hacc'

end AeadNoLeaksK10O.H
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.O128Hash
/-! # At most 128 bytes: the whole 16-byte blocks of the rest of the input (`0x138c–0x140c`)

`cbz x4, 0xd80`; `ldp x11, x12, [x3], #16`, `poly_add`, `poly_mul`, `sub x4, x4, #1`, `b 0x138c`.
On entry `k ∈ {0, 64}` bytes are written and hashed; the loop hashes the `⌊(n - k)/16⌋` whole blocks
after them, then goes to the 16-byte store loop with all whole blocks of `x` hashed. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AeadNoLeaksK10O.O128

open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK10Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem read_pair (m : Memory) (a : BitVec 64) :
    (m.read64 a).toNat + 2 ^ 64 * (m.read64 (a + 8#64)).toNat = (m.read128 a).toNat := by
  unfold Memory.read128
  simp only [BitVec.toNat_append]
  rw [← Nat.shiftLeft_add_eq_or_of_lt (m.read64 a).isLt, Nat.shiftLeft_eq]
  ring

theorem pcq (b : BitVec 64) (a a' : Nat) (off : BitVec 64)
    (h : BitVec.ofNat 64 (0x4140 + a) + off = BitVec.ofNat 64 (0x4140 + a')) :
    b + BitVec.ofNat 64 (0x4140 + a) + off = b + BitVec.ofNat 64 (0x4140 + a') := by
  rw [BitVec.add_assoc, h]

end AeadNoLeaksK10O.O128
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.MainInvs
/-! # Open main loop: the states inside one pass (after q724's seal `MainInvs`, `MainBlk`)

`Core c k s`: what a pass from `0x110` keeps. `Mid c k p s`: `x3` at input byte `p`, the first `p`
input bytes hashed. The rounds loop has two entries: `0x180` hashes one block and falls into
`0x1f8`, whose body (`MainA` with a block's `poly_add`, `poly_mul`, `MainB` with `subs x7`) returns to
`0x180` on `b.gt`, else `subs x6; b.ge 0x1f8`, else exits at `0x4c8`. `AInv` is the state at `0x1f8`
after `d` double rounds and `h` blocks of the pass; `Bod e6 e7` the double rounds left. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace AeadNoLeaksK10O.ML

open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK10Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem core_keep {c : Ctx} {k : Nat} {s s' : State} (h : Core c k s) (hrun : s'.status = .Running)
    (hcl : c.p.CodeLoaded s'.mem) (hsp : s'.sp = s.sp) (hx : ∀ i, KX i → s'.regs.regs i = s.regs.regs i)
    (hv : ∀ i : BitVec 5, 24 ≤ i.toNat → s'.vregs.regs i = s.vregs.regs i) (hm : s'.mem = s.mem) :
    Core c k s' := by
  have F := h.fix
  refine ⟨⟨hrun, hcl, by rw [hsp]; exact F.sp, by rw [hx _ (by unfold KX; decide)]; exact F.x5,
    by rw [hx _ (by unfold KX; decide)]; exact F.x15,
    fun j h1 h2 => by rw [hx _ (by unfold KX; omega)]; exact F.cs j h1 h2,
    by rw [hv _ (by decide)]; exact F.v31⟩,
    by rw [hx _ (by unfold KX; decide)]; exact h.x0, by rw [hx _ (by unfold KX; decide)]; exact h.x1,
    by rw [hx _ (by unfold KX; decide)]; exact h.x2,
    by rw [hv _ (by decide)]; exact h.v24, by rw [hv _ (by decide)]; exact h.v25,
    by rw [hv _ (by decide)]; exact h.v26,
    by rw [hv _ (by decide)]; exact h.v28, by rw [hv _ (by decide)]; exact h.v29,
    by rw [hv _ (by decide)]; exact h.v30, by rw [hm]; exact h.mem⟩

theorem poly_keep {c : Ctx} {msg : List (BitVec 8)} {s s' : State} (h : Poly c msg s)
    (hx : ∀ i : BitVec 5, (8 ≤ i.toNat ∧ i.toNat ≤ 10) ∨ i = 16#5 ∨ i = 17#5 → s'.regs.regs i = s.regs.regs i)
    (hv : s'.vregs.regs 27#5 = s.vregs.regs 27#5) : Poly c msg s' := by
  have e8 := hx 8#5 (by decide)
  have e9 := hx 9#5 (by decide)
  have e10 := hx 10#5 (by decide)
  have e16 := hx 16#5 (by decide)
  have e17 := hx 17#5 (by decide)
  refine ⟨?_, by rw [e16]; exact h.k16, by rw [e17]; exact h.k17, by rw [hv]; exact h.v27,
    by rw [e10]; exact h.a10, ?_⟩
  · unfold keyR; rw [e16, e17]; exact h.key
  · rw [L.accR_eq, e8, e9, e10, ← L.accR_eq]; exact h.acc

theorem notin_KP {i : BitVec 5} (h : KP i) (h3 : i ≠ 3#5) :
    i ∉ ([3#5, 8#5, 9#5, 10#5, 11#5, 12#5] : List (BitVec 5)) := by
  intro hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  unfold KP at h
  rcases hm with hm | hm | hm | hm | hm | hm <;> subst hm <;> simp at h h3

theorem KX_KP {i : BitVec 5} (h : KX i) : KP i ∧ i ≠ 3#5 := by
  unfold KX at h; unfold KP
  refine ⟨by omega, fun e => by subst e; simp at h⟩

/-- One block: the segment `is` from offset `F0` to `F` (with the `ldp` and the `poly_add` of the
block at `x3`), then `poly_mul` at `F`. -/
theorem blockM (c : Ctx) (hc : Hyp c) {is : List Instr} {F0 F : Nat} (S : Slice F polyMulWords)
    (hF : F % 4 = 0) (hlen : F + 4 * polyMulWords.length ≤ 28888)
    (hrel : (bsslAeadText.relocs.all fun r =>
      decide (r.off < F ∨ F + 4 * polyMulWords.length ≤ r.off)) = true)
    {k p : Nat} (t : State) {Q : State → Prop} (hM : Mid c k p t) (hkp : k ≤ p) (hp : p + 16 ≤ c.n)
    (hp16 : p % 16 = 0)
    (hpc : t.pc = c.env.pl.base + BitVec.ofNat 64 F0)
    (hreach : t.status = .Running → c.p.CodeLoaded t.mem → t.pc = c.env.pl.base + BitVec.ofNat 64 F0 →
      t.spAligned = true → Rd t.mem (baseVal t (some 3#5)) 16 →
      ((runI is t).status = .Running →
        (runI is t).pc = c.env.pl.base + BitVec.ofNat 64 F →
        c.p.CodeLoaded (runI is t).mem → (runI is t).sp = t.sp → Mono t.mem (runI is t).mem →
        Reach c.cpu c.p (runI is t) Q) → Reach c.cpu c.p t Q)
    (e3 : (runI is t).regs.regs 3#5 = t.regs.regs 3#5 + 0x0000000000000010#64)
    (e8 : (runI is t).regs.regs 8#5 = adcV (t.regs.regs 8#5) (t.mem.read64 (t.regs.regs 3#5)) false)
    (e9 : (runI is t).regs.regs 9#5 = adcV (t.regs.regs 9#5) (t.mem.read64 (t.regs.regs 3#5 + 8#64))
      (adcC (t.regs.regs 8#5) (t.mem.read64 (t.regs.regs 3#5)) false))
    (e10 : (runI is t).regs.regs 10#5 = adcV (t.regs.regs 10#5) (t.regs.regs 15#5)
      (adcC (t.regs.regs 9#5) (t.mem.read64 (t.regs.regs 3#5 + 8#64))
        (adcC (t.regs.regs 8#5) (t.mem.read64 (t.regs.regs 3#5)) false)))
    (xk : ∀ i, i ∉ ([3#5, 8#5, 9#5, 10#5, 11#5, 12#5] : List (BitVec 5)) →
      (runI is t).regs.regs i = t.regs.regs i)
    (vk : ∀ i : BitVec 5, 21 ≤ i.toNat → (runI is t).vregs.regs i = t.vregs.regs i)
    (mk : (runI is t).mem = t.mem)
    (K : ∀ t' : State, Mid c k (p + 16) t' →
      t'.pc = c.env.pl.base + BitVec.ofNat 64 (F + 104) → t'.vregs = (runI is t).vregs →
      (∀ i : BitVec 5, KP i → i ≠ 3#5 → t'.regs.regs i = t.regs.regs i) → Reach c.cpu c.p t' Q) :
    Reach c.cpu c.p t Q := by
  have C := hM.core
  have F1 := C.fix
  have hpo := hM.poly
  have hk : k ≤ c.n := by omega
  have hrd := L.inp_readable hc hk C.mem
  refine hreach F1.run F1.cl hpc (L.al hc F1.sp) ?_ ?_
  · simp only [baseVal]; rw [hM.x3, show p = k + (p - k) by omega, ← add_add_ofNat]
    exact L.rd_of hrd (p - k) 16 (by simp; unfold Ctx.n at hp; omega)
  intro hrun1 hpc1 hcl1 hsp1 _
  have hblk := L.read_inp hc hk C.mem (p - k) (by omega)
  have hm : (Memory.read64 t.mem (t.regs.regs 3#5)).toNat +
      2 ^ 64 * (Memory.read64 t.mem (t.regs.regs 3#5 + 8#64)).toNat =
      leBytesToNum ((c.x.drop p).take 16) := by
    rw [O128.read_pair, ← L.leBytesToNum_vbytes, hM.x3, show p = k + (p - k) by omega, ← add_add_ofNat, hblk]
    rfl
  refine H.pm_hash c hc S hF hlen hrel (runI is t) hrun1 hcl1 hpc1
    (msg := c.x.take p) (blk := (c.x.drop p).take 16) (r := t.regs.regs)
    (by rw [List.length_take]; unfold Ctx.x; unfold Ctx.n at hp; omega)
    (by rw [List.length_take, List.length_drop]; unfold Ctx.x; unfold Ctx.n at hp; omega)
    hpo.acc hpo.key hpo.k16 hpo.k17 hpo.a10 F1.x15 e8 e9 e10 (xk _ (by decide)) (xk _ (by decide)) hm ?_
  intro r' ps' kr' a10' acc'
  generalize ht : mkS (runI is t) (c.env.pl.base + BitVec.ofNat 64 (F + 104)) r'
    (runI is t).sp ps' (runI is t).mem (runI is t).vregs.regs = t'
  have tr : t'.regs.regs = r' := by rw [← ht]; rfl
  have tv : t'.vregs = (runI is t).vregs := by rw [← ht]; rfl
  have keep : ∀ i : BitVec 5, KP i → i ≠ 3#5 → t'.regs.regs i = t.regs.regs i := fun i hi h3 => by
    rw [tr, kr' i hi, xk i (notin_KP hi h3)]
  have e16 : t'.regs.regs 16#5 = t.regs.regs 16#5 := keep _ (by unfold KP; decide) (by decide)
  have e17 : t'.regs.regs 17#5 = t.regs.regs 17#5 := keep _ (by unfold KP; decide) (by decide)
  refine K t' ⟨core_keep C (by rw [← ht, mkS_status]; exact hrun1) (by rw [← ht, mkS_mem]; exact hcl1)
      (by rw [← ht, mkS_sp, hsp1]) (fun i hi => keep i (KX_KP hi).1 (KX_KP hi).2)
      (fun i hi => by rw [tv]; exact vk i (by omega)) (by rw [← ht, mkS_mem, mk]), ?_, ?_⟩
    (by rw [← ht]; rfl) tv keep
  · rw [tr, kr' 3#5 (by decide), e3, hM.x3,
      show (0x0000000000000010#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_add_ofNat]
  · refine ⟨by unfold keyR; rw [e16, e17]; exact hpo.key, by rw [e16]; exact hpo.k16,
      by rw [e17]; exact hpo.k17, by rw [tv]; rw [vk _ (by decide)]; exact hpo.v27, by rw [tr]; exact a10', ?_⟩
    rw [tr, acc', show p + 16 = p + 16 from rfl, List.take_add (i := p) (j := 16)]

/-! ## The rounds loop -/

end AeadNoLeaksK10O.ML
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.MainLoop
/-! # Open main loop: the rounds loop (`0x180–0x4c4`)

From `0x1f8`: `MainA` (column half; its tail `ldp x11, x12, [x3], #16` and the `poly_add`), `poly_mul`
at `0x32c`, `MainB` (diagonal half; `subs x7, x7, #1`), `b.gt 0x180`; at `0x180` one more block
(`MainH`, `poly_mul` at `0x190`) and back into `0x1f8`. On fall-through `subs x6, x6, #1; b.ge 0x1f8`,
else the exit `0x4c8`. By induction on the double rounds left, `Bod e6 e7`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AeadNoLeaksK10O.ML

open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK10Kern
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem sPMh : Slice 17104 polyMulWords := by unfold Slice polyMulWords; decide +kernel
theorem rPMh : (bsslAeadText.relocs.all fun r =>
    decide (r.off < 17104 ∨ 17104 + 4 * polyMulWords.length ≤ r.off)) = true := by decide +kernel

theorem toInt_ofInt_small (e : Int) (h1 : -1000000000000 ≤ e) (h2 : e ≤ 1000000000000) : (BitVec.ofInt 64 e).toInt = e := by
  rw [BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem vlist_congr {s s' : State} (h : ∀ i, s'.vregs.regs i = s.vregs.regs i) : vlist s' = vlist s := by
  simp only [vlist, h]
theorem hrow_congr {s s' : State} (h : ∀ i, s'.vregs.regs i = s.vregs.regs i) : hrow s' = hrow s := by
  simp only [hrow, h]

/-! ## `MainA` as one segment -/

end AeadNoLeaksK10O.ML
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.MainOk
/-! # The main loop of the open kernel (`0x110–0x670`)

One pass from `MainInv c k false`: `cmp x2, #192; b.lt 0x674` (to the tail with `MainInv c k true`);
the set-up (`MainSetupOk.setup`); the loop counts (`lsr x4, x2, #4; sub x4, x4, #10; mov x7, #10;
subs x6, x7, x4; csel x7, x7, x4, le`: with `B = ⌊(n - k)/16⌋` blocks left, `x7 = min (B - 10) 10`,
`x6 = 20 - B`); `cbz x7` (never taken: `B ≥ 12`); the first block at `0x180`; the rounds loop
(`MainLoop.loop`, `min B 20` blocks hashed in all); the end of the pass (`MainEnd.pass_end`). Strong
induction on `c.n - k`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AeadNoLeaksK10O.ML

open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl Poly1305Boringssl AeadNoLeaksK10Kern KM
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem sBrLT0 : Slice 16980 [0x54002b0b#32] := by unfold Slice; decide +kernel
theorem sCbz7 : Slice 17072 [0xb4000447#32] := by unfold Slice; decide +kernel

theorem fBrLT0 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl)
    {m : Memory} (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 16980) = some (.bCond .LT 0x0000000000000560#64) :=
  fetch1 hP sBrLT0 (by decide +kernel) (by decide) (by decide) (by decide +kernel) hCL

theorem fCbz7 {pl : Placement} {ex : String → Option (State → State)} (hP : bsslAeadLib.Placeable pl)
    {m : Memory} (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 17072) =
      some (.cbz .W64 false (.gpr 7#5) 0x0000000000000088#64) :=
  fetch1 hP sCbz7 (by decide +kernel) (by decide) (by decide) (by decide +kernel) hCL

theorem lt192_cond (a : Nat) (ha : a < 2 ^ 38) :
    ConditionHolds .LT (AddWithCarry64 (BitVec.ofNat 64 a) (~~~((0x0c0#12).zeroExtend 64)) true).2 =
      decide (a < 192) := by
  rw [cond_lt, toInt_small _ (by simp only [BitVec.toNat_ofNat]; omega), toInt_small _ (by decide)]
  simp only [BitVec.toNat_ofNat, Nat.reducePow]
  rw [Nat.mod_eq_of_lt (by omega), show ((0x0c0#12 : BitVec 12).zeroExtend 64).toNat = 192 by decide]
  simp only [decide_eq_decide]
  omega

theorem cnt_x4 (a : Nat) (ha : a < 2 ^ 38) (h : 192 ≤ a) :
    (BitVec.ofNat 64 a >>> 4) - (0x00a#12).zeroExtend 64 = BitVec.ofNat 64 (a / 16 - 10) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ushiftRight]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.shiftRight_eq_div_pow]
  rw [show ((0x00a#12 : BitVec 12).zeroExtend 64).toNat = 10 by decide,
    Nat.mod_eq_of_lt (show a < 18446744073709551616 by omega),
    Nat.mod_eq_of_lt (show a / 16 - 10 < 18446744073709551616 by omega)]
  omega

theorem ten64 : (((0x000a#16).zeroExtend 64) <<< 0 : BitVec 64) = BitVec.ofNat 64 10 := by decide

theorem cnt_x6 (b : Nat) (hb : b < 2 ^ 34) :
    (((0x000a#16).zeroExtend 64) <<< 0 : BitVec 64) - BitVec.ofNat 64 b = BitVec.ofInt 64 (10 - (b : Int)) := by
  rw [ten64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofInt]
  simp only [BitVec.toNat_ofNat, Nat.reducePow]
  omega

theorem cnt_x7 (b : Nat) (hb : b < 2 ^ 34) :
    cselF .LE (((0x000a#16).zeroExtend 64) <<< 0) (~~~(BitVec.ofNat 64 b)) true
      (((0x000a#16).zeroExtend 64) <<< 0) (BitVec.ofNat 64 b) = BitVec.ofInt 64 (min (b : Int) 10) := by
  have e : ∀ ps : PState, ConditionHolds .LE ps = !(ConditionHolds .GT ps) := fun _ => rfl
  unfold cselF
  rw [e, cond_gt, ten64, toInt_small _ (by simp only [BitVec.toNat_ofNat]; omega),
    toInt_small _ (by simp only [BitVec.toNat_ofNat]; omega)]
  simp only [BitVec.toNat_ofNat, Nat.reducePow]
  rw [Nat.mod_eq_of_lt (by omega), show (10 : Nat) % 18446744073709551616 = 10 from rfl]
  by_cases h : b < 10
  · rw [if_neg (by simp; omega), show min (b : Int) 10 = (b : Int) by omega]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofInt]; simp only [BitVec.toNat_ofNat, Nat.reducePow]; omega
  · rw [if_pos (by simp; omega), show min (b : Int) 10 = 10 by omega]; rfl

/-- `MainInv` at a state with the same registers, memory, `sp`. -/
theorem mainInv_congr {c : Ctx} {k : Nat} {b b' : Bool} {s s' : State} (hi : MainInv c k b s)
    (hrun : s'.status = .Running) (hr : s'.regs.regs = s.regs.regs) (hv : s'.vregs.regs = s.vregs.regs)
    (hm : s'.mem = s.mem) (hsp : s'.sp = s.sp) (hpc : s'.pc = c.pcAt (if b' then 0x674 else 0x110))
    (hrem : b' = true → c.n - k < 192) : MainInv c k b' s' := by
  have F := hi.fix
  have hp := hi.poly
  exact ⟨⟨hrun, by rw [hm]; exact F.cl, by rw [hsp]; exact F.sp, by rw [hr]; exact F.x5,
      by rw [hr]; exact F.x15, fun j h1 h2 => by rw [hr]; exact F.cs j h1 h2, by rw [hv]; exact F.v31⟩,
    hpc, hi.k320, hi.k_le, hrem, by rw [hr]; exact hi.x0, by rw [hr]; exact hi.x1, by rw [hr]; exact hi.x2,
    by rw [hr]; exact hi.x3, by rw [hv]; exact hi.v24, by rw [hv]; exact hi.v25, by rw [hv]; exact hi.v26,
    by rw [hv]; exact hi.v28, by rw [hv]; exact hi.v29, by rw [hv]; exact hi.v30,
    ⟨by unfold keyR; rw [hr]; exact hp.key, by rw [hr]; exact hp.k16, by rw [hr]; exact hp.k17,
      by rw [hv]; exact hp.v27, by rw [hr]; exact hp.a10, by rw [hr]; exact hp.acc⟩,
    by rw [hm]; exact hi.mem⟩

/-- One pass from the loop head. -/
theorem pass (c : Ctx) (hc : Hyp c) (ht : KTail c) (h64 : KT64 c) {k : Nat} (s : State)
    (hi : MainInv c k false s) (ih : ∀ s', MainInv c (k + 320) false s' → Reach c.cpu c.p s' c.Q) :
    Reach c.cpu c.p s c.Q := by
  have F := hi.fix
  have hP := L.hP hc
  have hcpu := L.hcpu hc
  have hnl := L.n_lt hc
  have hkn := hi.k_le
  refine reachMainCmp hP s _ F.run F.cl (by rw [hi.pc]; rfl) (L.al hc F.sp) ?_
  intro hrun1 hpc1 hcl1 hsp1 _
  have r1 : (runI iMainCmp s).regs.regs = s.regs.regs := funext fun i => MainCmpSeg.x_keep s i (by simp)
  have v1 : (runI iMainCmp s).vregs.regs = s.vregs.regs := funext fun i => MainCmpSeg.v_keep s i (by simp)
  have m1 : (runI iMainCmp s).mem = s.mem := MainCmpSeg.out_mem s
  have fl1 : ConditionHolds .LT (runI iMainCmp s).pstate = decide (c.n - k < 192) := by
    rw [MainCmpSeg.out_flags, hi.x2, lt192_cond _ (by omega)]
  generalize hs1 : runI iMainCmp s = s1 at hrun1 hpc1 hcl1 hsp1 r1 v1 m1 fl1
  refine reach_bcond hrun1 (by rw [hpc1]; exact fBrLT0 hP hcl1) ?_
  rw [fl1]
  by_cases hlt : c.n - k < 192
  · rw [decide_eq_true hlt, if_pos rfl]
    refine ht k _ (mainInv_congr hi hrun1 r1 v1 m1 hsp1 ?_ fun _ => hlt)
    show s1.pc + _ = _
    rw [hpc1]; simp only [if_true]; unfold Ctx.pcAt
    exact O128.pcq c.env.pl.base 0x114 0x674 _ (by decide)
  rw [decide_eq_false hlt]
  simp only [Bool.false_eq_true, if_false]
  have hge : 192 ≤ c.n - k := by omega
  generalize hu : { s1 with pc := s1.pc + 4#64 } = u
  have X0 : SF c s u 16984 s.regs.regs s.vregs.regs :=
    ⟨by rw [← hu]; exact hrun1, by rw [← hu, m1]; exact F.cl,
      by rw [← hu]; show s1.pc + 4#64 = _; rw [hpc1, BitVec.add_assoc]; rfl,
      by rw [← hu]; exact hsp1, by rw [← hu]; exact m1, by rw [← hu]; exact r1, by rw [← hu]; exact v1⟩
  refine _root_.AeadNoLeaksBoringssl.kopen_ML_setup c hc s hi u X0 ?_
  intro X C hpcX hx3 hvl hhr hpo _
  -- the loop counts
  have FX := C.fix
  refine reachMainCnt hP X _ FX.run FX.cl hpcX (L.al hc FX.sp) ?_
  intro hrun2 hpc2 hcl2 hsp2 _
  set B := (c.n - k) / 16 with hB
  have hB12 : 12 ≤ B := by omega
  have x4e : (X.regs.regs 2#5 >>> 4) - (0x00a#12).zeroExtend 64 = BitVec.ofNat 64 (B - 10) := by
    rw [C.x2, cnt_x4 _ (by omega) hge]
  have x6e : (runI iMainCnt X).regs.regs 6#5 = BitVec.ofInt 64 (20 - (B : Int)) := by
    rw [MainCntSeg.out_x6, x4e, cnt_x6 _ (by omega)]
    congr 1; omega
  have x7e : (runI iMainCnt X).regs.regs 7#5 = BitVec.ofInt 64 (min ((B : Int) - 10) 10) := by
    rw [MainCntSeg.out_x7, x4e, cnt_x7 _ (by omega)]
    congr 1; omega
  have k2 : ∀ i, i ∉ ([4#5, 6#5, 7#5] : List (BitVec 5)) → (runI iMainCnt X).regs.regs i = X.regs.regs i :=
    MainCntSeg.x_keep X
  have v2 : (runI iMainCnt X).vregs.regs = X.vregs.regs := funext fun i => MainCntSeg.v_keep X i (by simp)
  have m2 : (runI iMainCnt X).mem = X.mem := MainCntSeg.out_mem X
  generalize hs2 : runI iMainCnt X = s2 at hrun2 hpc2 hcl2 hsp2 x6e x7e k2 v2 m2
  -- `cbz x7` (not taken)
  refine T16.reach_cbz (t := 7#5) (by decide) hrun2 (by rw [hpc2]; exact fCbz7 hP hcl2) ?_
  have hx7 : ¬ s2.regs.regs 7#5 = 0#64 := by
    rw [x7e]; intro h
    have := congrArg BitVec.toInt h
    rw [toInt_ofInt_small _ (by omega) (by omega)] at this
    simp at this; omega
  rw [if_neg hx7]
  generalize hs3 : { s2 with pc := s2.pc + 4#64 } = s3
  have r3 : s3.regs.regs = s2.regs.regs := by rw [← hs3]
  have v3 : s3.vregs.regs = s2.vregs.regs := by rw [← hs3]
  have m3 : s3.mem = s2.mem := by rw [← hs3]
  have sp3 : s3.sp = X.sp := by rw [← hs3]; exact hsp2
  refine reachMainNop hP s3 _ (by rw [← hs3]; exact hrun2) (by rw [m3]; exact hcl2)
    (by rw [← hs3]; show s2.pc + 4#64 = _; rw [hpc2, BitVec.add_assoc]; rfl)
    (L.al hc (by rw [sp3]; exact FX.sp)) ?_
  intro hrun4 hpc4 hcl4 hsp4 _
  have r4 : (runI iMainNop s3).regs.regs = s2.regs.regs := by
    rw [← r3]; exact funext fun i => MainNopSeg.x_keep s3 i (by simp)
  have v4 : (runI iMainNop s3).vregs.regs = X.vregs.regs := by
    rw [← v2, ← v3]; exact funext fun i => MainNopSeg.v_keep s3 i (by simp)
  have m4 : (runI iMainNop s3).mem = X.mem := by rw [MainNopSeg.out_mem, m3, m2]
  generalize hs4 : runI iMainNop s3 = s4 at hrun4 hpc4 hcl4 hsp4 r4 v4 m4
  have kx4 : ∀ i, i ∉ ([4#5, 6#5, 7#5] : List (BitVec 5)) → s4.regs.regs i = X.regs.regs i := fun i h => by
    rw [r4, k2 i h]
  have M4 : Mid c k k s4 :=
    ⟨core_keep C hrun4 hcl4 (by rw [hsp4, sp3]) (fun i hi => kx4 i (by
        have : ∀ j : BitVec 5, KX j → j ∉ ([4#5, 6#5, 7#5] : List (BitVec 5)) := by
          intro j hj hm; unfold KX at hj; simp at hm; rcases hm with rfl | rfl | rfl <;> simp at hj
        exact this i hi)) (fun i _ => by rw [v4]) m4,
      by rw [kx4 _ (by decide)]; exact hx3,
      poly_keep hpo (fun i hi => kx4 i (by
        intro hm; simp at hm; rcases hm with rfl | rfl | rfl <;> simp at hi)) (by rw [v4])⟩
  -- the first block (`0x180`) and the rounds loop
  refine blockM c hc sPMh (F0 := 17088) (is := iMainH) (by decide) (by decide) rPMh s4 M4
    le_rfl (by omega) (by have := hi.k320; omega) (by rw [hpc4])
    (fun hrun hcl hpc hal hA h => reachMainH hP s4 _ hrun hcl hpc hal hA h hcpu)
    (MainHSeg.out_x3 s4) (MainHSeg.out_x8 s4) (MainHSeg.out_x9 s4) (MainHSeg.out_x10 s4) (MainHSeg.x_keep s4)
    (fun i _ => MainHSeg.v_keep s4 i (by simp)) (MainHSeg.out_mem s4) ?_
  intro t M5 hpc5 hv5 hk5
  have vv : ∀ i, t.vregs.regs i = X.vregs.regs i := fun i => by
    rw [hv5, MainHSeg.v_keep s4 i (by simp), v4]
  have hk16 : k % 16 = 0 := by have := hi.k320; omega
  refine _root_.AeadNoLeaksBoringssl.kopen_ML_loop c hc (H := min B 20) hk16
    (fun s' hx => _root_.AeadNoLeaksBoringssl.kopen_ML_pass_end c hc h64 (H := min B 20) hi.k320 hge hkn rfl ih s' hx)
    10 0 1 (20 - (B : Int)) (min ((B : Int) - 10) 10) t ?_
    ⟨M5.core, by rw [hpc5]; rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Bod; split <;> omega
  · rw [M5.x3]
  · rw [hk5 _ (by unfold KP; decide) (by decide), r4, x6e]
  · rw [hk5 _ (by unfold KP; decide) (by decide), r4, x7e]
  · rw [vlist_congr vv, hvl]; rfl
  · rw [hrow_congr vv, hhr]; rfl
  · exact M5.poly
  · omega
  · unfold Bod; split <;> omega
  · unfold Bod Ex; split <;> omega
  · omega
  · omega
  · omega
  · omega
  · omega

theorem main_ok (c : Ctx) (hc : Hyp c) (ht : KTail c) (h64 : KT64 c) : KMain c := by
  have main : ∀ d k s, c.n - k ≤ d → MainInv c k false s → Reach c.cpu c.p s c.Q := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro k s hd hi
      exact pass c hc ht h64 s hi fun s' hi' =>
        ih (c.n - (k + 320)) (by have := hi'.k_le; omega) (k + 320) s' le_rfl hi'
  intro k s hi
  exact main _ k s le_rfl hi

end AeadNoLeaksK10O.ML

namespace AeadNoLeaksK10O

theorem main_ok (c : Ctx) (hc : Hyp c) (ht : KTail c) (h64 : KT64 c) : KMain c := ML.main_ok c hc ht h64

end AeadNoLeaksK10O
end

section
-- module Solutions.ChachaPoly2KopenC.Kopen.Glue
/-! # `chacha20_poly1305_open` meets `kernelOpenSpec` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AeadNoLeaksK10O

open Arm64 Arm64.Obj AeadNoLeaksK10Fw ChachaPolyBoringssl
open ChachaPolyBoringsslV2 hiding aeadQuerySpec ApiOk codeOk codeOkAll ctxAeadSpec ctxCleanupSpec ctxFreeSpec ctxGetIvSpec ctxInitSpec ctxNewSpec ctxOpenGatherSpec ctxOpenSpec ctxOpenvDetachedSpec ctxOpenvSpec ctxSealScatterSpec ctxSealSpec ctxSealvSpec ctxTagLenSpec ctxZeroSpec EnvOk errState fr getAeadSpec getTlSpec GoalOk HooksOk InitOk internalOk internalOkAll LibcWorks LibEnv LibRep libState NonVacuous onceHookSpec onceP onceQ opensslBlock opensslFreeSpec opensslMallocSpec OpenvAllocates publicOk publicOkAll putErrorSpec ReliableHooks repC scatterRegions setTlSpec tliSpec tlState
open AeadNoLeaksBoringssl (LibEnv EnvOk HooksOk ReliableHooks onceHookSpec codeOk codeOkAll internalOk internalOkAll publicOk publicOkAll fr)

theorem lookup_open : lookup "chacha20_poly1305_open" bsslAeadText.symbols = some 0x4140 := by
  unfold bsslAeadText; decide +kernel

/-- `codeOk_of` for the trace-keeping form: `Reach` already says that the trace is unchanged. -/
theorem codeOk_of_keeps {α : Type} {entry : Placement → BitVec 64} {spec : V2.Cpu → LibEnv → Spec α}
    (h : ∀ (cpu : V2.Cpu) (env : LibEnv) (ex : String → Option (State → State)) (x : α) (R : SepProp)
      (s0 : State), EntryOk cpu env ex (entry env.pl) (spec cpu env) x R s0 →
        (s0.mem ⊨ UserSpace.within ((spec cpu env).pre x s0 ∗ Lent env.pl) ∗ R) →
        Reach cpu (P env.pl ex) s0 (Done env.pl (spec cpu env) x R s0)) :
    codeOk entry (fun cpu env => (spec cpu env).keepsTrace) := by
  refine codeOk_of fun cpu env ex x R s0 he hw => ?_
  obtain ⟨sf, hst, htr, hd⟩ := h cpu env ex x R s0 he hw
  refine ⟨sf, hst, htr, hd.1, hd.2.1, ?_⟩
  refine Satisfies.of_eq (P := ⌜sf.trace = s0.trace⌝ ∗ ((spec cpu env).post x s0 sf ∗ Lent env.pl ∗ R))
    ((sat_pure_sep).2 ⟨htr, hd.2.2⟩) ?_
  simp only [Spec.keepsTrace, sepConj_assoc]

theorem open_main :
    internalOk "chacha20_poly1305_open"
      (fun _ _ => (kernelOpenSpec (fr "chacha20_poly1305_open")).keepsTrace) := by
  have hfr : fr "chacha20_poly1305_open" = 80 := rfl
  rw [hfr]
  refine internalOk_of 0x4140 lookup_open (by decide +kernel) ?_
  refine codeOk_of_keeps fun cpu env ex g R s0 hE hw => ?_
  let c : Ctx := ⟨cpu, env, ex, g, R, s0⟩
  have hc : Hyp c := ⟨hE, hw⟩
  have kf := fin_ok c hc
  have k16 := _root_.AeadNoLeaksBoringssl.kopen_T16_t16_ok c hc kf
  have k64 := T64.t64_ok c hc k16
  have kt := _root_.AeadNoLeaksBoringssl.kopen_tail_ok c hc kf k64
  have km := main_ok c hc kt k64
  exact _root_.AeadNoLeaksBoringssl.kopen_Entry_entry_ok c hc (_root_.AeadNoLeaksBoringssl.kopen_Key_key_ok c hc km) (_root_.AeadNoLeaksBoringssl.kopen_O128_o128_ok c hc k64)

end AeadNoLeaksK10O
end

section

open AeadNoLeaksBoringssl
open ChachaPolyBoringsslV2 (kernelOpenSpec)

theorem solution :
    internalOk "chacha20_poly1305_open"
      (fun _ _ => (kernelOpenSpec (fr "chacha20_poly1305_open")).keepsTrace) := by
  exact AeadNoLeaksK10O.open_main

end
