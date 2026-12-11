-- Prove2me | solution 1 for Abuhlail2026.ex_4_3
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T02:13:16.200478+00:00
-- url     : https://prove2.me/submissions/75a7c01c-ea6a-4676-b81d-2449d76cb4cc

import Definitions.hex_93.hex_54.Def_Abuhlail2026_Defs
import Mathlib
namespace Abuhlail2026.Ex43

open Abuhlail2026 Demiring

set_option synthInstance.maxHeartbeats 4000000
set_option synthInstance.maxSize 100000
set_option maxHeartbeats 0
set_option maxRecDepth 100000

lemma forall_set_fin6 (P : Set (Fin 6) → Prop) :
    (∀ I : Set (Fin 6), P I) ↔ ∀ F : Finset (Fin 6), P (F : Set (Fin 6)) :=
  ⟨fun h F => h _, fun h I => by classical simpa using h I.toFinset⟩



lemma p1 : SN5.IsCommutative := by unfold Demiring.IsCommutative; decide
lemma p2 : SN5.IsUnital := by unfold Demiring.IsUnital; decide

lemma p3 : ∀ I, SN5.IsIdeal I ↔
    I = Set.univ ∨ (I ⊆ {0, 1, 2, 3, 4} ∧ 0 ∈ I ∧ ∀ x ∈ I, ∀ y ∈ I, SN5.add x y ∈ I) := by
  simp only [Demiring.IsIdeal, Demiring.IsKIdeal, Demiring.IsSubtractive, Demiring.subClosure,
    Demiring.IsMaximal, Demiring.IsIrreducible, Demiring.IsStronglyIrreducible,
    Demiring.IsKIrreducible, Demiring.IsStronglyKIrreducible, Demiring.IsBiNucleus,
    Demiring.IsKBounded, Demiring.IsMaxSubtractive,
    forall_set_fin6, Set.Nonempty, Set.subset_def, Set.mem_ofPred_eq, Set.ext_iff,
    Set.mem_inter_iff, Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff,
    Finset.mem_coe, ne_eq]
  decide +kernel

lemma p4 : ∀ I, SN5.IsKIdeal I ↔ I = {0} ∨ I = {0, 1} ∨ I = {0, 2} ∨ I = {0, 1, 3} ∨
        I = {0, 1, 2, 3, 4} ∨ I = Set.univ := by
  simp only [Demiring.IsIdeal, Demiring.IsKIdeal, Demiring.IsSubtractive, Demiring.subClosure,
    Demiring.IsMaximal, Demiring.IsIrreducible, Demiring.IsStronglyIrreducible,
    Demiring.IsKIrreducible, Demiring.IsStronglyKIrreducible, Demiring.IsBiNucleus,
    Demiring.IsKBounded, Demiring.IsMaxSubtractive,
    forall_set_fin6, Set.Nonempty, Set.subset_def, Set.mem_ofPred_eq, Set.ext_iff,
    Set.mem_inter_iff, Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff,
    Finset.mem_coe, ne_eq]
  decide +kernel

lemma p5 : ∀ m, SN5.IsMaximal m ↔ m = {0, 1, 2, 3, 4} := by
  simp only [Demiring.IsIdeal, Demiring.IsKIdeal, Demiring.IsSubtractive, Demiring.subClosure,
    Demiring.IsMaximal, Demiring.IsIrreducible, Demiring.IsStronglyIrreducible,
    Demiring.IsKIrreducible, Demiring.IsStronglyKIrreducible, Demiring.IsBiNucleus,
    Demiring.IsKBounded, Demiring.IsMaxSubtractive,
    forall_set_fin6, Set.Nonempty, Set.subset_def, Set.mem_ofPred_eq, Set.ext_iff,
    Set.mem_inter_iff, Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff,
    Finset.mem_coe, ne_eq]
  decide +kernel
lemma p6 : SN5.IsStronglyKIrreducible {0, 1, 3} := by
  simp only [Demiring.IsIdeal, Demiring.IsKIdeal, Demiring.IsSubtractive, Demiring.subClosure,
    Demiring.IsMaximal, Demiring.IsIrreducible, Demiring.IsStronglyIrreducible,
    Demiring.IsKIrreducible, Demiring.IsStronglyKIrreducible, Demiring.IsBiNucleus,
    Demiring.IsKBounded, Demiring.IsMaxSubtractive,
    forall_set_fin6, Set.Nonempty, Set.subset_def, Set.mem_ofPred_eq, Set.ext_iff,
    Set.mem_inter_iff, Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff,
    Finset.mem_coe, ne_eq]
  decide +kernel
lemma p7 : ¬ SN5.IsStronglyIrreducible {0, 1, 3} := by
  simp only [Demiring.IsIdeal, Demiring.IsKIdeal, Demiring.IsSubtractive, Demiring.subClosure,
    Demiring.IsMaximal, Demiring.IsIrreducible, Demiring.IsStronglyIrreducible,
    Demiring.IsKIrreducible, Demiring.IsStronglyKIrreducible, Demiring.IsBiNucleus,
    Demiring.IsKBounded, Demiring.IsMaxSubtractive,
    forall_set_fin6, Set.Nonempty, Set.subset_def, Set.mem_ofPred_eq, Set.ext_iff,
    Set.mem_inter_iff, Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff,
    Finset.mem_coe, ne_eq]
  decide +kernel
lemma p8 : SN5.IsKIrreducible {0, 1} := by
  simp only [Demiring.IsIdeal, Demiring.IsKIdeal, Demiring.IsSubtractive, Demiring.subClosure,
    Demiring.IsMaximal, Demiring.IsIrreducible, Demiring.IsStronglyIrreducible,
    Demiring.IsKIrreducible, Demiring.IsStronglyKIrreducible, Demiring.IsBiNucleus,
    Demiring.IsKBounded, Demiring.IsMaxSubtractive,
    forall_set_fin6, Set.Nonempty, Set.subset_def, Set.mem_ofPred_eq, Set.ext_iff,
    Set.mem_inter_iff, Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff,
    Finset.mem_coe, ne_eq]
  decide +kernel
lemma p9 : ¬ SN5.IsIrreducible {0, 1} := by
  simp only [Demiring.IsIdeal, Demiring.IsKIdeal, Demiring.IsSubtractive, Demiring.subClosure,
    Demiring.IsMaximal, Demiring.IsIrreducible, Demiring.IsStronglyIrreducible,
    Demiring.IsKIrreducible, Demiring.IsStronglyKIrreducible, Demiring.IsBiNucleus,
    Demiring.IsKBounded, Demiring.IsMaxSubtractive,
    forall_set_fin6, Set.Nonempty, Set.subset_def, Set.mem_ofPred_eq, Set.ext_iff,
    Set.mem_inter_iff, Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff,
    Finset.mem_coe, ne_eq]
  decide +kernel
lemma p10 : SN5.subClosure ({0, 2} ∩ {0, 4}) ≠ SN5.subClosure {0, 2} ∩ SN5.subClosure {0, 4} := by
  simp only [Demiring.IsIdeal, Demiring.IsKIdeal, Demiring.IsSubtractive, Demiring.subClosure,
    Demiring.IsMaximal, Demiring.IsIrreducible, Demiring.IsStronglyIrreducible,
    Demiring.IsKIrreducible, Demiring.IsStronglyKIrreducible, Demiring.IsBiNucleus,
    Demiring.IsKBounded, Demiring.IsMaxSubtractive,
    forall_set_fin6, Set.Nonempty, Set.subset_def, Set.mem_ofPred_eq, Set.ext_iff,
    Set.mem_inter_iff, Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff,
    Finset.mem_coe, ne_eq]
  decide +kernel
lemma p11 : ¬ SN5.IsBiNucleus := by
  simp only [Demiring.IsIdeal, Demiring.IsKIdeal, Demiring.IsSubtractive, Demiring.subClosure,
    Demiring.IsMaximal, Demiring.IsIrreducible, Demiring.IsStronglyIrreducible,
    Demiring.IsKIrreducible, Demiring.IsStronglyKIrreducible, Demiring.IsBiNucleus,
    Demiring.IsKBounded, Demiring.IsMaxSubtractive,
    forall_set_fin6, Set.Nonempty, Set.subset_def, Set.mem_ofPred_eq, Set.ext_iff,
    Set.mem_inter_iff, Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff,
    Finset.mem_coe, ne_eq]
  decide +kernel
lemma p12 : SN5.IsKBounded := by
  simp only [Demiring.IsIdeal, Demiring.IsKIdeal, Demiring.IsSubtractive, Demiring.subClosure,
    Demiring.IsMaximal, Demiring.IsIrreducible, Demiring.IsStronglyIrreducible,
    Demiring.IsKIrreducible, Demiring.IsStronglyKIrreducible, Demiring.IsBiNucleus,
    Demiring.IsKBounded, Demiring.IsMaxSubtractive,
    forall_set_fin6, Set.Nonempty, Set.subset_def, Set.mem_ofPred_eq, Set.ext_iff,
    Set.mem_inter_iff, Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff,
    Finset.mem_coe, ne_eq]
  decide +kernel
lemma p13 : SN5.IsMaxSubtractive := by
  simp only [Demiring.IsIdeal, Demiring.IsKIdeal, Demiring.IsSubtractive, Demiring.subClosure,
    Demiring.IsMaximal, Demiring.IsIrreducible, Demiring.IsStronglyIrreducible,
    Demiring.IsKIrreducible, Demiring.IsStronglyKIrreducible, Demiring.IsBiNucleus,
    Demiring.IsKBounded, Demiring.IsMaxSubtractive,
    forall_set_fin6, Set.Nonempty, Set.subset_def, Set.mem_ofPred_eq, Set.ext_iff,
    Set.mem_inter_iff, Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff,
    Finset.mem_coe, ne_eq]
  decide +kernel

end Abuhlail2026.Ex43

open Abuhlail2026 Abuhlail2026.Ex43

theorem solution :
    SN5.IsCommutative ∧ SN5.IsUnital ∧
      (∀ I, SN5.IsIdeal I ↔
        I = Set.univ ∨ (I ⊆ {0, 1, 2, 3, 4} ∧ 0 ∈ I ∧ ∀ x ∈ I, ∀ y ∈ I, SN5.add x y ∈ I)) ∧
      (∀ I, SN5.IsKIdeal I ↔ I = {0} ∨ I = {0, 1} ∨ I = {0, 2} ∨ I = {0, 1, 3} ∨
        I = {0, 1, 2, 3, 4} ∨ I = Set.univ) ∧
      (∀ m, SN5.IsMaximal m ↔ m = {0, 1, 2, 3, 4}) ∧
      SN5.IsStronglyKIrreducible {0, 1, 3} ∧ ¬ SN5.IsStronglyIrreducible {0, 1, 3} ∧
      SN5.IsKIrreducible {0, 1} ∧ ¬ SN5.IsIrreducible {0, 1} ∧
      SN5.subClosure ({0, 2} ∩ {0, 4}) ≠ SN5.subClosure {0, 2} ∩ SN5.subClosure {0, 4} ∧
      ¬ SN5.IsBiNucleus ∧ SN5.IsKBounded ∧ SN5.IsMaxSubtractive :=
  ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13⟩


