-- Prove2me | solution 1 for GongMSD.construction_4_8
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:06:10.19394+00:00
-- url     : https://prove2.me/submissions/e5af874d-589e-4777-b5ad-5f45a092ae46

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false
open Matrix
open scoped BigOperators
namespace GongMSD

theorem g48_xgen (α : BinField 3) (hα : α ^ 3 = α + 1) : IsXGenerator (mat48 α) 2 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have e0 := congrFun hg 0
  have e1 := congrFun hg 1
  have e7 := congrFun hg 7
  have e8 := congrFun hg 8
  have e14 := congrFun hg 14
  have e15 := congrFun hg 15
  simp [mat48, Fin.sum_univ_succ] at e0 e1 e7 e8 e14 e15
  intro i
  fin_cases i <;> simp <;> grind

theorem g48_eq41_0 (α : BinField 3) (hα : α ^ 3 = α + 1) (b c : Fin 5) :
    ∑ i, (fun _ => (1 : BinField 3)) i * mat48 α 0 i ^ 4 * mat48 α b i ^ 2 * mat48 α c i =
      if (0 : Fin 5) = b ∧ b = c ∧ (0 : Fin 5).val < 2 then (fun _ => (1 : BinField 3)) (0 : Fin 5) else 0 := by
  fin_cases b <;> fin_cases c <;> simp [mat48, Fin.sum_univ_succ] <;> grind

theorem g48_eq41_1 (α : BinField 3) (hα : α ^ 3 = α + 1) (b c : Fin 5) :
    ∑ i, (fun _ => (1 : BinField 3)) i * mat48 α 1 i ^ 4 * mat48 α b i ^ 2 * mat48 α c i =
      if (1 : Fin 5) = b ∧ b = c ∧ (1 : Fin 5).val < 2 then (fun _ => (1 : BinField 3)) (1 : Fin 5) else 0 := by
  fin_cases b <;> fin_cases c <;> simp [mat48, Fin.sum_univ_succ] <;> grind

theorem g48_eq41_2 (α : BinField 3) (hα : α ^ 3 = α + 1) (b c : Fin 5) :
    ∑ i, (fun _ => (1 : BinField 3)) i * mat48 α 2 i ^ 4 * mat48 α b i ^ 2 * mat48 α c i =
      if (2 : Fin 5) = b ∧ b = c ∧ (2 : Fin 5).val < 2 then (fun _ => (1 : BinField 3)) (2 : Fin 5) else 0 := by
  fin_cases b <;> fin_cases c <;> simp [mat48, Fin.sum_univ_succ] <;> grind

theorem g48_eq41_3 (α : BinField 3) (hα : α ^ 3 = α + 1) (b c : Fin 5) :
    ∑ i, (fun _ => (1 : BinField 3)) i * mat48 α 3 i ^ 4 * mat48 α b i ^ 2 * mat48 α c i =
      if (3 : Fin 5) = b ∧ b = c ∧ (3 : Fin 5).val < 2 then (fun _ => (1 : BinField 3)) (3 : Fin 5) else 0 := by
  fin_cases b <;> fin_cases c <;> simp [mat48, Fin.sum_univ_succ] <;> grind

theorem g48_eq41_4 (α : BinField 3) (hα : α ^ 3 = α + 1) (b c : Fin 5) :
    ∑ i, (fun _ => (1 : BinField 3)) i * mat48 α 4 i ^ 4 * mat48 α b i ^ 2 * mat48 α c i =
      if (4 : Fin 5) = b ∧ b = c ∧ (4 : Fin 5).val < 2 then (fun _ => (1 : BinField 3)) (4 : Fin 5) else 0 := by
  fin_cases b <;> fin_cases c <;> simp [mat48, Fin.sum_univ_succ] <;> grind

theorem g48_eq41 (α : BinField 3) (hα : α ^ 3 = α + 1) : Eq41 (mat48 α) 2 := by
  intro a b c
  fin_cases a
  · exact g48_eq41_0 α hα b c
  · exact g48_eq41_1 α hα b c
  · exact g48_eq41_2 α hα b c
  · exact g48_eq41_3 α hα b c
  · exact g48_eq41_4 α hα b c

theorem g48_two_supp {F : Type*} [Field F] [DecidableEq F] (v : Fin 16 → F)
    (h : hammingNorm v ≤ 2) : ∃ i j : Fin 16, ∀ k, k ≠ i → k ≠ j → v k = 0 := by
  set s := Finset.univ.filter (fun i => v i ≠ 0) with hs
  have hc : s.card ≤ 2 := h
  have key : ∀ k, k ∉ s → v k = 0 := by
    intro k hk; simpa [hs] using hk
  interval_cases hcs : s.card
  · rw [Finset.card_eq_zero] at hcs
    exact ⟨0, 0, fun k _ _ => key k (by simp [hcs])⟩
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcs
    exact ⟨a, a, fun k hk _ => key k (by simp [ha, hk])⟩
  · obtain ⟨a, b, -, hab⟩ := Finset.card_eq_two.mp hcs
    exact ⟨a, b, fun k hk hk' => key k (by simp [hab, hk, hk'])⟩

theorem g48_pair_0 (α : BinField 3) (_hα : α ^ 3 = α + 1) (v : Fin 16 → BinField 3) (j : Fin 16)
    (he : ¬ (0 : Fin 16) = j)
    (h2 : v 0 * mat48 α 2 0 + v j * mat48 α 2 j = 0) (h3 : v 0 * mat48 α 3 0 + v j * mat48 α 3 j = 0)
    (h4 : v 0 * mat48 α 4 0 + v j * mat48 α 4 j = 0) :
    v 0 * mat48 α 0 0 + v j * mat48 α 0 j = 0 ∧ v 0 * mat48 α 1 0 + v j * mat48 α 1 j = 0 := by
  fin_cases j <;> simp [mat48] at he h2 h3 h4 ⊢ <;> grind

theorem g48_pair_1 (α : BinField 3) (hα : α ^ 3 = α + 1) (v : Fin 16 → BinField 3) (j : Fin 16)
    (he : ¬ (1 : Fin 16) = j)
    (h2 : v 1 * mat48 α 2 1 + v j * mat48 α 2 j = 0) (h3 : v 1 * mat48 α 3 1 + v j * mat48 α 3 j = 0)
    (h4 : v 1 * mat48 α 4 1 + v j * mat48 α 4 j = 0) :
    v 1 * mat48 α 0 1 + v j * mat48 α 0 j = 0 ∧ v 1 * mat48 α 1 1 + v j * mat48 α 1 j = 0 := by
  fin_cases j <;> simp [mat48] at he h2 h3 h4 ⊢ <;> grind

theorem g48_pair_2 (α : BinField 3) (hα : α ^ 3 = α + 1) (v : Fin 16 → BinField 3) (j : Fin 16)
    (he : ¬ (2 : Fin 16) = j)
    (h2 : v 2 * mat48 α 2 2 + v j * mat48 α 2 j = 0) (h3 : v 2 * mat48 α 3 2 + v j * mat48 α 3 j = 0)
    (h4 : v 2 * mat48 α 4 2 + v j * mat48 α 4 j = 0) :
    v 2 * mat48 α 0 2 + v j * mat48 α 0 j = 0 ∧ v 2 * mat48 α 1 2 + v j * mat48 α 1 j = 0 := by
  fin_cases j <;> simp [mat48] at he h2 h3 h4 ⊢ <;> grind

theorem g48_pair_3 (α : BinField 3) (hα : α ^ 3 = α + 1) (v : Fin 16 → BinField 3) (j : Fin 16)
    (he : ¬ (3 : Fin 16) = j)
    (h2 : v 3 * mat48 α 2 3 + v j * mat48 α 2 j = 0) (h3 : v 3 * mat48 α 3 3 + v j * mat48 α 3 j = 0)
    (h4 : v 3 * mat48 α 4 3 + v j * mat48 α 4 j = 0) :
    v 3 * mat48 α 0 3 + v j * mat48 α 0 j = 0 ∧ v 3 * mat48 α 1 3 + v j * mat48 α 1 j = 0 := by
  fin_cases j <;> simp [mat48] at he h2 h3 h4 ⊢ <;> grind

theorem g48_pair_4 (α : BinField 3) (hα : α ^ 3 = α + 1) (v : Fin 16 → BinField 3) (j : Fin 16)
    (he : ¬ (4 : Fin 16) = j)
    (h2 : v 4 * mat48 α 2 4 + v j * mat48 α 2 j = 0) (h3 : v 4 * mat48 α 3 4 + v j * mat48 α 3 j = 0)
    (h4 : v 4 * mat48 α 4 4 + v j * mat48 α 4 j = 0) :
    v 4 * mat48 α 0 4 + v j * mat48 α 0 j = 0 ∧ v 4 * mat48 α 1 4 + v j * mat48 α 1 j = 0 := by
  fin_cases j <;> simp [mat48] at he h2 h3 h4 ⊢ <;> grind

theorem g48_pair_5 (α : BinField 3) (hα : α ^ 3 = α + 1) (v : Fin 16 → BinField 3) (j : Fin 16)
    (he : ¬ (5 : Fin 16) = j)
    (h2 : v 5 * mat48 α 2 5 + v j * mat48 α 2 j = 0) (h3 : v 5 * mat48 α 3 5 + v j * mat48 α 3 j = 0)
    (h4 : v 5 * mat48 α 4 5 + v j * mat48 α 4 j = 0) :
    v 5 * mat48 α 0 5 + v j * mat48 α 0 j = 0 ∧ v 5 * mat48 α 1 5 + v j * mat48 α 1 j = 0 := by
  fin_cases j <;> simp [mat48] at he h2 h3 h4 ⊢ <;> grind

theorem g48_pair_6 (α : BinField 3) (hα : α ^ 3 = α + 1) (v : Fin 16 → BinField 3) (j : Fin 16)
    (he : ¬ (6 : Fin 16) = j)
    (h2 : v 6 * mat48 α 2 6 + v j * mat48 α 2 j = 0) (h3 : v 6 * mat48 α 3 6 + v j * mat48 α 3 j = 0)
    (h4 : v 6 * mat48 α 4 6 + v j * mat48 α 4 j = 0) :
    v 6 * mat48 α 0 6 + v j * mat48 α 0 j = 0 ∧ v 6 * mat48 α 1 6 + v j * mat48 α 1 j = 0 := by
  fin_cases j <;> simp [mat48] at he h2 h3 h4 ⊢ <;> grind

theorem g48_pair_7 (α : BinField 3) (hα : α ^ 3 = α + 1) (v : Fin 16 → BinField 3) (j : Fin 16)
    (he : ¬ (7 : Fin 16) = j)
    (h2 : v 7 * mat48 α 2 7 + v j * mat48 α 2 j = 0) (h3 : v 7 * mat48 α 3 7 + v j * mat48 α 3 j = 0)
    (h4 : v 7 * mat48 α 4 7 + v j * mat48 α 4 j = 0) :
    v 7 * mat48 α 0 7 + v j * mat48 α 0 j = 0 ∧ v 7 * mat48 α 1 7 + v j * mat48 α 1 j = 0 := by
  fin_cases j <;> simp [mat48] at he h2 h3 h4 ⊢ <;> grind

theorem g48_pair_8 (α : BinField 3) (hα : α ^ 3 = α + 1) (v : Fin 16 → BinField 3) (j : Fin 16)
    (he : ¬ (8 : Fin 16) = j)
    (h2 : v 8 * mat48 α 2 8 + v j * mat48 α 2 j = 0) (h3 : v 8 * mat48 α 3 8 + v j * mat48 α 3 j = 0)
    (h4 : v 8 * mat48 α 4 8 + v j * mat48 α 4 j = 0) :
    v 8 * mat48 α 0 8 + v j * mat48 α 0 j = 0 ∧ v 8 * mat48 α 1 8 + v j * mat48 α 1 j = 0 := by
  fin_cases j <;> simp [mat48] at he h2 h3 h4 ⊢ <;> grind

theorem g48_pair_9 (α : BinField 3) (hα : α ^ 3 = α + 1) (v : Fin 16 → BinField 3) (j : Fin 16)
    (he : ¬ (9 : Fin 16) = j)
    (h2 : v 9 * mat48 α 2 9 + v j * mat48 α 2 j = 0) (h3 : v 9 * mat48 α 3 9 + v j * mat48 α 3 j = 0)
    (h4 : v 9 * mat48 α 4 9 + v j * mat48 α 4 j = 0) :
    v 9 * mat48 α 0 9 + v j * mat48 α 0 j = 0 ∧ v 9 * mat48 α 1 9 + v j * mat48 α 1 j = 0 := by
  fin_cases j <;> simp [mat48] at he h2 h3 h4 ⊢ <;> grind

theorem g48_pair_10 (α : BinField 3) (hα : α ^ 3 = α + 1) (v : Fin 16 → BinField 3) (j : Fin 16)
    (he : ¬ (10 : Fin 16) = j)
    (h2 : v 10 * mat48 α 2 10 + v j * mat48 α 2 j = 0) (h3 : v 10 * mat48 α 3 10 + v j * mat48 α 3 j = 0)
    (h4 : v 10 * mat48 α 4 10 + v j * mat48 α 4 j = 0) :
    v 10 * mat48 α 0 10 + v j * mat48 α 0 j = 0 ∧ v 10 * mat48 α 1 10 + v j * mat48 α 1 j = 0 := by
  fin_cases j <;> simp [mat48] at he h2 h3 h4 ⊢ <;> grind

theorem g48_pair_11 (α : BinField 3) (hα : α ^ 3 = α + 1) (v : Fin 16 → BinField 3) (j : Fin 16)
    (he : ¬ (11 : Fin 16) = j)
    (h2 : v 11 * mat48 α 2 11 + v j * mat48 α 2 j = 0) (h3 : v 11 * mat48 α 3 11 + v j * mat48 α 3 j = 0)
    (h4 : v 11 * mat48 α 4 11 + v j * mat48 α 4 j = 0) :
    v 11 * mat48 α 0 11 + v j * mat48 α 0 j = 0 ∧ v 11 * mat48 α 1 11 + v j * mat48 α 1 j = 0 := by
  fin_cases j <;> simp [mat48] at he h2 h3 h4 ⊢ <;> grind

theorem g48_pair_12 (α : BinField 3) (hα : α ^ 3 = α + 1) (v : Fin 16 → BinField 3) (j : Fin 16)
    (he : ¬ (12 : Fin 16) = j)
    (h2 : v 12 * mat48 α 2 12 + v j * mat48 α 2 j = 0) (h3 : v 12 * mat48 α 3 12 + v j * mat48 α 3 j = 0)
    (h4 : v 12 * mat48 α 4 12 + v j * mat48 α 4 j = 0) :
    v 12 * mat48 α 0 12 + v j * mat48 α 0 j = 0 ∧ v 12 * mat48 α 1 12 + v j * mat48 α 1 j = 0 := by
  fin_cases j <;> simp [mat48] at he h2 h3 h4 ⊢ <;> grind

theorem g48_pair_13 (α : BinField 3) (hα : α ^ 3 = α + 1) (v : Fin 16 → BinField 3) (j : Fin 16)
    (he : ¬ (13 : Fin 16) = j)
    (h2 : v 13 * mat48 α 2 13 + v j * mat48 α 2 j = 0) (h3 : v 13 * mat48 α 3 13 + v j * mat48 α 3 j = 0)
    (h4 : v 13 * mat48 α 4 13 + v j * mat48 α 4 j = 0) :
    v 13 * mat48 α 0 13 + v j * mat48 α 0 j = 0 ∧ v 13 * mat48 α 1 13 + v j * mat48 α 1 j = 0 := by
  fin_cases j <;> simp [mat48] at he h2 h3 h4 ⊢ <;> grind

theorem g48_pair_14 (α : BinField 3) (hα : α ^ 3 = α + 1) (v : Fin 16 → BinField 3) (j : Fin 16)
    (he : ¬ (14 : Fin 16) = j)
    (h2 : v 14 * mat48 α 2 14 + v j * mat48 α 2 j = 0) (h3 : v 14 * mat48 α 3 14 + v j * mat48 α 3 j = 0)
    (h4 : v 14 * mat48 α 4 14 + v j * mat48 α 4 j = 0) :
    v 14 * mat48 α 0 14 + v j * mat48 α 0 j = 0 ∧ v 14 * mat48 α 1 14 + v j * mat48 α 1 j = 0 := by
  fin_cases j <;> simp [mat48] at he h2 h3 h4 ⊢ <;> grind

theorem g48_pair_15 (α : BinField 3) (_hα : α ^ 3 = α + 1) (v : Fin 16 → BinField 3) (j : Fin 16)
    (he : ¬ (15 : Fin 16) = j)
    (h2 : v 15 * mat48 α 2 15 + v j * mat48 α 2 j = 0) (h3 : v 15 * mat48 α 3 15 + v j * mat48 α 3 j = 0)
    (h4 : v 15 * mat48 α 4 15 + v j * mat48 α 4 j = 0) :
    v 15 * mat48 α 0 15 + v j * mat48 α 0 j = 0 ∧ v 15 * mat48 α 1 15 + v j * mat48 α 1 j = 0 := by
  fin_cases j <;> simp [mat48] at he h2 h3 h4 ⊢ <;> grind

theorem g48_low (α : BinField 3) (hα : α ^ 3 = α + 1) (v : Fin 16 → BinField 3)
    (h2 : v ⬝ᵥ mat48 α 2 = 0) (h3 : v ⬝ᵥ mat48 α 3 = 0) (h4 : v ⬝ᵥ mat48 α 4 = 0)
    (hw : hammingNorm v ≤ 2) : v ⬝ᵥ mat48 α 0 = 0 ∧ v ⬝ᵥ mat48 α 1 = 0 := by
  obtain ⟨i, j, hij⟩ := g48_two_supp v hw
  have hsum : ∀ w : Fin 16 → BinField 3, v ⬝ᵥ w = ∑ k ∈ ({i, j} : Finset (Fin 16)), v k * w k := by
    intro w
    rw [dotProduct]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [hij k hk.1 hk.2]
  rw [hsum, hsum]
  rw [hsum] at h2 h3 h4
  clear hsum hij hw
  by_cases he : i = j
  · subst he
    simp only [Finset.mem_singleton, Finset.insert_eq_of_mem, Finset.sum_singleton] at h2 h3 h4 ⊢
    fin_cases i <;> simp [mat48] at h2 h3 h4 ⊢ <;> grind
  · rw [Finset.sum_pair he] at h2 h3 h4 ⊢
    rw [Finset.sum_pair he]
    fin_cases i
    · exact g48_pair_0 α hα v j he h2 h3 h4
    · exact g48_pair_1 α hα v j he h2 h3 h4
    · exact g48_pair_2 α hα v j he h2 h3 h4
    · exact g48_pair_3 α hα v j he h2 h3 h4
    · exact g48_pair_4 α hα v j he h2 h3 h4
    · exact g48_pair_5 α hα v j he h2 h3 h4
    · exact g48_pair_6 α hα v j he h2 h3 h4
    · exact g48_pair_7 α hα v j he h2 h3 h4
    · exact g48_pair_8 α hα v j he h2 h3 h4
    · exact g48_pair_9 α hα v j he h2 h3 h4
    · exact g48_pair_10 α hα v j he h2 h3 h4
    · exact g48_pair_11 α hα v j he h2 h3 h4
    · exact g48_pair_12 α hα v j he h2 h3 h4
    · exact g48_pair_13 α hα v j he h2 h3 h4
    · exact g48_pair_14 α hα v j he h2 h3 h4
    · exact g48_pair_15 α hα v j he h2 h3 h4

theorem g48_zdist (α : BinField 3) (hα : α ^ 3 = α + 1) : zDistance (mat48 α) 2 = 3 := by
  have hα0 : α ≠ 0 := by rintro rfl; simp at hα
  have m2 : mat48 α 2 ∈ stabSpace (mat48 α) 2 := Submodule.subset_span ⟨2, by decide, rfl⟩
  have m3 : mat48 α 3 ∈ stabSpace (mat48 α) 2 := Submodule.subset_span ⟨3, by decide, rfl⟩
  have m4 : mat48 α 4 ∈ stabSpace (mat48 α) 2 := Submodule.subset_span ⟨4, by decide, rfl⟩
  have m0 : mat48 α 0 ∈ rowSpace (mat48 α) := Submodule.subset_span ⟨0, rfl⟩
  apply le_antisymm
  · set v0 : Fin 16 → BinField 3 := ![1, α ^ 6, α ^ 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] with hv0
    have hS : IsOrthTo v0 (stabSpace (mat48 α) 2) := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a, ha, rfl⟩ := hx
        fin_cases a
        · simp at ha
        · simp at ha
        · simp [hv0, mat48, dotProduct, Fin.sum_univ_succ]; grind
        · simp [hv0, mat48, dotProduct, Fin.sum_univ_succ]
        · simp [hv0, mat48, dotProduct, Fin.sum_univ_succ]; grind
      | zero => simp
      | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
      | smul c x _ hx => rw [dotProduct_smul, hx, smul_zero]
    have hL : ¬ IsOrthTo v0 (rowSpace (mat48 α)) := by
      intro h
      have := h _ m0
      simp [hv0, mat48, dotProduct, Fin.sum_univ_succ] at this
      grind
    have hw : hammingNorm v0 = 3 := by
      have : Finset.univ.filter (fun k => v0 k ≠ 0) = ({0, 1, 2} : Finset (Fin 16)) := by
        ext k; fin_cases k <;> simp [hv0, hα0]
      rw [hammingNorm, this]; rfl
    refine (iInf_le _ v0).trans ((iInf_le _ hS).trans ((iInf_le _ hL).trans ?_))
    rw [hw]; rfl
  · refine le_iInf fun v => le_iInf fun hS => le_iInf fun hL => ?_
    by_contra hlt
    have hw : hammingNorm v ≤ 2 := by
      have : (hammingNorm v : ℕ∞) < 3 := not_le.mp hlt
      have : hammingNorm v < 3 := by exact_mod_cast this
      omega
    obtain ⟨h0, h1⟩ := g48_low α hα v (hS _ m2) (hS _ m3) (hS _ m4) hw
    apply hL
    intro w hw'
    induction hw' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      fin_cases a
      · exact h0
      · exact h1
      · exact hS _ m2
      · exact hS _ m3
      · exact hS _ m4
    | zero => simp
    | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
    | smul c x _ hx => rw [dotProduct_smul, hx, smul_zero]

end GongMSD

open GongMSD in
theorem solution (α : BinField 3) (hα : α ^ 3 = α + 1) :
    IsXGenerator (mat48 α) 2 ∧ Eq41 (mat48 α) 2 ∧ zDistance (mat48 α) 2 = 3 :=
  ⟨g48_xgen α hα, g48_eq41 α hα, g48_zdist α hα⟩
