-- Prove2me | solution 1 for BourgainUnion.Euclidean.theorem_1_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:40:49.47183+00:00
-- url     : https://prove2.me/submissions/cf11edfa-36f5-4884-99d8-e91dc5a6225c

import Mathlib
import Definitions.hex_45.hex_59.Def_BourgainUnion_Euclidean_EmbeddingModel
import Theorems.hex_d5.hex_39.Thm_BourgainUnion_Euclidean_theorem_2_7
import Theorems.hex_2f.hex_8c.Thm_BourgainUnion_Euclidean_Route_finite_extension
import Theorems.hex_31.hex_1b.Thm_BourgainUnion_Euclidean_Route_extension_compactness
import Theorems.hex_69.hex_3e.Thm_BourgainUnion_Euclidean_Route_terminal_of_extension
import Theorems.hex_5b.hex_88.Thm_BourgainUnion_Euclidean_Route_two_set_embed

set_option autoImplicit false
open scoped BigOperators ENNReal
noncomputable section
open BourgainUnion.Euclidean

/-- Terminal embedding for a member of a finite Euclidean cover, with factor `3√2 k^{141/125}`. -/
lemma main_terminal (X : Type) [MetricSpace X] (k : ℕ) (hk : 1 ≤ k)
    (U : Fin k → Set X) (hU : Covers U) (hE : ∀ i, IsEuclidean (U i))
    (i : Fin k) (hi : (U i).Nonempty) :
    ∃ g : X → H2, Terminal (U i) (3 * Real.sqrt 2 * (k:ℝ) ^ (141/125 : ℝ)) g := by
  classical
  set K : ℝ := (k:ℝ) ^ (141/125 : ℝ) with hKdef
  have hK1 : 1 ≤ K := Real.one_le_rpow (by exact_mod_cast hk) (by norm_num)
  obtain ⟨iso, hiso⟩ := hE i
  let φ : X → H2 := fun x => if h : x ∈ U i then iso ⟨x, h⟩ else 0
  have hφ : ∀ x ∈ U i, ∀ y ∈ U i, dist (φ x) (φ y) = dist x y := by
    intro x hx y hy
    simp only [φ, dif_pos hx, dif_pos hy]
    rw [hiso.dist_eq]; rfl
  obtain ⟨a0, ha0⟩ := hi
  have hfin : ∀ S : Finset X, ∃ F : X → H2, Set.EqOn F φ (U i ∩ ↑S) ∧
      ∀ x ∈ S, ∀ y ∈ S, dist (F x) (F y) ≤ K * dist x y := by
    intro S
    set S' : Finset X := insert a0 S
    let U' : Fin k → Set {x // x ∈ S'} := fun j => {y | (y : X) ∈ U j}
    have hU' : Covers U' := by
      intro y; obtain ⟨j, hj⟩ := hU y; exact ⟨j, hj⟩
    have hE' : ∀ j, IsEuclidean (U' j) := by
      intro j
      obtain ⟨isoj, hisoj⟩ := hE j
      refine ⟨fun y => isoj ⟨(y : {x // x ∈ S'}), y.2⟩, ?_⟩
      refine Isometry.of_dist_eq (fun y y' => ?_)
      rw [hisoj.dist_eq]; rfl
    have hi' : (U' i).Nonempty := ⟨⟨a0, Finset.mem_insert_self _ _⟩, ha0⟩
    have hf' : LipOn 1 (fun y : {x // x ∈ S'} => φ y) (U' i) := by
      intro y hy y' hy'
      rw [hφ _ hy _ hy', one_mul]; rfl
    obtain ⟨F', hF'eq, hF'lip⟩ :=
      Route.finite_extension {x // x ∈ S'} k hk U' hU' hE' i hi' _ hf'
    refine ⟨fun x => if h : x ∈ S' then F' ⟨x, h⟩ else 0, ?_, ?_⟩
    · intro x hx
      have hxS : x ∈ S' := Finset.mem_insert_of_mem hx.2
      simp only [dif_pos hxS]
      exact hF'eq (show (⟨x, hxS⟩ : {x // x ∈ S'}) ∈ U' i from hx.1)
    · intro x hx y hy
      have hxS : x ∈ S' := Finset.mem_insert_of_mem hx
      have hyS : y ∈ S' := Finset.mem_insert_of_mem hy
      simp only [dif_pos hxS, dif_pos hyS]
      exact hF'lip ⟨x, hxS⟩ (Set.mem_univ _) ⟨y, hyS⟩ (Set.mem_univ _)
  obtain ⟨F, hFeq, hFlip⟩ := Route.extension_compactness (U i) ⟨a0, ha0⟩ φ
    (fun x y => K * dist x y) hfin
  exact Route.terminal_of_extension (U i) ⟨a0, ha0⟩ K hK1 φ F
    (fun x hx y hy => (hφ x hx y hy).ge) hFeq (fun x _ y _ => hFlip x y)

theorem solution : ∃ C : ℝ, 0 < C ∧
    ∀ (X : Type) [MetricSpace X] (k : ℕ), 1 ≤ k →
      ∀ U : Fin k → Set X, Covers U → (∀ i, IsEuclidean (U i)) →
        (∃ D : ℝ, D ≤ C*(k:ℝ)^(141/125:ℝ)*Real.log (k+1) ∧ Embeds (X := X) D) ∧
        (k = 2 → ∃ D : ℝ, D < (3997/1000:ℝ) ∧ Embeds (X := X) D) := by
  classical
  obtain ⟨C, hC1, hComb⟩ := theorem_2_7
  refine ⟨3 * Real.sqrt 2 * C + 2, by positivity, ?_⟩
  intro X _ k hk U hU hE
  refine ⟨?_, ?_⟩
  · have hK1 : (1:ℝ) ≤ (k:ℝ) ^ (141/125 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hk) (by norm_num)
    have hlog : Real.log 2 ≤ Real.log ((k:ℝ) + 1) := by
      apply Real.log_le_log (by norm_num)
      have : (1:ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have hlog2 : (1/2 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    have hlogpos : 0 ≤ Real.log ((k:ℝ) + 1) := by linarith
    have hsq : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
    rcases isEmpty_or_nonempty X with hX | ⟨⟨x0⟩⟩
    · refine ⟨1, ?_, fun x => isEmptyElim x, le_refl _, fun x => isEmptyElim x⟩
      have h1 : (1:ℝ) ≤ 2 * Real.log ((k:ℝ) + 1) := by linarith
      have h2 : 2 * Real.log ((k:ℝ) + 1) ≤
          (3 * Real.sqrt 2 * C + 2) * (k:ℝ) ^ (141/125 : ℝ) * Real.log ((k:ℝ) + 1) := by
        have hA : 2 ≤ (3 * Real.sqrt 2 * C + 2) * (k:ℝ) ^ (141/125 : ℝ) := by
          have : 0 ≤ 3 * Real.sqrt 2 * C := by positivity
          nlinarith
        exact mul_le_mul_of_nonneg_right hA hlogpos
      linarith
    · obtain ⟨j0, hj0⟩ := hU x0
      let U' : Fin k → Set X := fun i => if (U i).Nonempty then U i else U j0
      have hU' : Covers U' := by
        intro x
        obtain ⟨i, hi⟩ := hU x
        have hne : (U i).Nonempty := ⟨x, hi⟩
        exact ⟨i, by simp only [U', if_pos hne]; exact hi⟩
      have hne : ∀ i, (U' i).Nonempty := by
        intro i
        by_cases h : (U i).Nonempty
        · simp only [U', if_pos h]; exact h
        · simp only [U', if_neg h]; exact ⟨x0, hj0⟩
      have hE' : ∀ i, IsEuclidean (U' i) := by
        intro i
        by_cases h : (U i).Nonempty
        · simp only [U', if_pos h]; exact hE i
        · simp only [U', if_neg h]; exact hE j0
      have hT : ∀ i, ∃ g : X → H2,
          Terminal (U' i) (3 * Real.sqrt 2 * (k:ℝ) ^ (141/125 : ℝ)) g :=
        fun i => main_terminal X k hk U' hU' hE' i (hne i)
      have hD1 : (1:ℝ) ≤ 3 * Real.sqrt 2 * (k:ℝ) ^ (141/125 : ℝ) := by
        have : (1:ℝ) ≤ Real.sqrt 2 := by
          rw [show (1:ℝ) = Real.sqrt 1 by simp]
          exact Real.sqrt_le_sqrt (by norm_num)
        nlinarith
      obtain ⟨d, hd, hemb⟩ := hComb X k hk U' _ hU' hD1 hT
      refine ⟨d, le_trans hd ?_, hemb⟩
      have hKpos : 0 ≤ (k:ℝ) ^ (141/125 : ℝ) * Real.log ((k:ℝ) + 1) := by positivity
      have : C * (3 * Real.sqrt 2 * (k:ℝ) ^ (141/125 : ℝ)) * Real.log ((k:ℝ) + 1) =
          (3 * Real.sqrt 2 * C) * ((k:ℝ) ^ (141/125 : ℝ) * Real.log ((k:ℝ) + 1)) := by ring
      rw [this, mul_assoc (3 * Real.sqrt 2 * C + 2)]
      exact mul_le_mul_of_nonneg_right (by linarith) hKpos
  · intro hk2
    subst hk2
    exact Route.two_set_embed X U hU hE
