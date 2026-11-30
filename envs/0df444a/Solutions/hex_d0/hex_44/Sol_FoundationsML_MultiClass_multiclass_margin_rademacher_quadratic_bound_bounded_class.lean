-- Prove2me | solution 1 for FoundationsML.MultiClass.multiclass_margin_rademacher_quadratic_bound_bounded_class
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:13:07.739487+00:00
-- url     : https://prove2.me/submissions/06f522d9-6dbc-40ab-a0a5-87069b9fcf66

import Mathlib
import Theorems.hex_64.hex_40.Thm_FoundationsML_MultiClass_multiclass_margin_rademacher_quadratic_bound

open Finset

theorem solution {n l : ℕ} {S K : Type} [Nonempty K]
    (f : K → S → Fin (l + 2) → ℝ) (x : Fin n → S) (y : Fin n → Fin (l + 2))
    (hf : ∃ B : ℝ, ∀ a x' y', |f a x' y'| ≤ B) :
    let m : K → S → Fin (l + 2) → ℝ := fun a x' y' =>
      f a x' y' - univ.sup' univ_nonempty fun r : Fin (l + 1) => f a x' (y'.succAbove r)
    (2 ^ n : ℝ)⁻¹ * ∑ s : Fin n → Bool, (⨆ a : K,
        |∑ j, (if s j then 1 else -1) * m a (x j) (y j)|) ≤
      ((l + 2) * (2 * (l + 2) - 1)) * ((2 ^ n : ℝ)⁻¹ * ∑ s : Fin n → Bool,
        (⨆ ay : K × Fin (l + 2), |∑ j, (if s j then 1 else -1) * f ay.1 (x j) ay.2|)) := by
  classical
  dsimp only
  obtain ⟨B, hB⟩ := hf
  have hsgn : ∀ (s : Fin n → Bool) j (t : ℝ), |(if s j then (1 : ℝ) else -1) * t| = |t| := by
    intro s j t; split_ifs <;> simp
  have hsum : ∀ (s : Fin n → Bool) (t : Fin n → ℝ) (C : ℝ), (∀ j, |t j| ≤ C) →
      |∑ j, (if s j then 1 else -1) * t j| ≤ ∑ _j : Fin n, C := fun s t C ht =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => by rw [hsgn]; exact ht j)
  have hm : ∀ a x' y', |f a x' y' - univ.sup' univ_nonempty
      (fun r : Fin (l + 1) => f a x' (y'.succAbove r))| ≤ B + B := by
    intro a x' y'
    obtain ⟨r, -, hr⟩ := exists_mem_eq_sup' (univ_nonempty (α := Fin (l + 1)))
      (fun r => f a x' (y'.succAbove r))
    rw [hr]; exact (abs_sub _ _).trans (add_le_add (hB _ _ _) (hB _ _ _))
  have hbA : ∀ s : Fin n → Bool, BddAbove (Set.range fun a : K =>
      |∑ j, (if s j then 1 else -1) * (f a (x j) (y j) - univ.sup' univ_nonempty
        (fun r : Fin (l + 1) => f a (x j) ((y j).succAbove r)))|) := by
    intro s; refine ⟨∑ _j : Fin n, (B + B), ?_⟩; rintro _ ⟨a, rfl⟩
    exact hsum s _ _ fun j => hm _ _ _
  have hbB : ∀ s : Fin n → Bool, BddAbove (Set.range fun ay : K × Fin (l + 2) =>
      |∑ j, (if s j then 1 else -1) * f ay.1 (x j) ay.2|) := by
    intro s; refine ⟨∑ _j : Fin n, B, ?_⟩; rintro _ ⟨ay, rfl⟩
    exact hsum s _ _ fun j => hB _ _ _
  have hK : (0 : ℝ) ≤ (l + 2) * (2 * (l + 2) - 1) := by
    have : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    nlinarith
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hex : ∀ s : Fin n → Bool, ∃ a : K, (⨆ a : K,
      |∑ j, (if s j then 1 else -1) * (f a (x j) (y j) - univ.sup' univ_nonempty
        (fun r : Fin (l + 1) => f a (x j) ((y j).succAbove r)))|) - δ <
      |∑ j, (if s j then 1 else -1) * (f a (x j) (y j) - univ.sup' univ_nonempty
        (fun r : Fin (l + 1) => f a (x j) ((y j).succAbove r)))| :=
    fun s => exists_lt_of_lt_ciSup (by linarith)
  choose as has using hex
  let F : Finset K := univ.image as
  have hmem : ∀ s, as s ∈ F := fun s => mem_image_of_mem _ (mem_univ s)
  haveI : Nonempty F := ⟨⟨_, hmem (fun _ => true)⟩⟩
  have h1 := FoundationsML.MultiClass.multiclass_margin_rademacher_quadratic_bound
    (κ := F) (fun a => f a) x y
  dsimp only at h1
  have hL : (2 ^ n : ℝ)⁻¹ * ∑ s : Fin n → Bool, ((⨆ a : K,
      |∑ j, (if s j then 1 else -1) * (f a (x j) (y j) - univ.sup' univ_nonempty
        (fun r : Fin (l + 1) => f a (x j) ((y j).succAbove r)))|) - δ) ≤
      (2 ^ n : ℝ)⁻¹ * ∑ s : Fin n → Bool, univ.sup' univ_nonempty (fun a : F =>
        |∑ j, (if s j then 1 else -1) * (f a (x j) (y j) - univ.sup' univ_nonempty
          (fun r : Fin (l + 1) => f a (x j) ((y j).succAbove r)))|) := by
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => (has s).le.trans ?_) (by positivity)
    exact le_sup' (fun a : F =>
        |∑ j, (if s j then 1 else -1) * (f a (x j) (y j) - univ.sup' univ_nonempty
          (fun r : Fin (l + 1) => f a (x j) ((y j).succAbove r)))|) (mem_univ ⟨_, hmem s⟩)
  have hR2 : (2 ^ n : ℝ)⁻¹ * ∑ s : Fin n → Bool,
        univ.sup' univ_nonempty (fun ay : F × Fin (l + 2) =>
          |∑ j, (if s j then 1 else -1) * f ay.1 (x j) ay.2|) ≤
      (2 ^ n : ℝ)⁻¹ * ∑ s : Fin n → Bool,
        (⨆ ay : K × Fin (l + 2), |∑ j, (if s j then 1 else -1) * f ay.1 (x j) ay.2|) := by
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => sup'_le _ _ fun ay _ => ?_) (by positivity)
    exact le_ciSup (f := fun ay : K × Fin (l + 2) =>
      |∑ j, (if s j then 1 else -1) * f ay.1 (x j) ay.2|) (hbB s) (ay.1.1, ay.2)
  have hsplit : (2 ^ n : ℝ)⁻¹ * ∑ s : Fin n → Bool, ((⨆ a : K,
      |∑ j, (if s j then 1 else -1) * (f a (x j) (y j) - univ.sup' univ_nonempty
        (fun r : Fin (l + 1) => f a (x j) ((y j).succAbove r)))|) - δ) =
      (2 ^ n : ℝ)⁻¹ * ∑ s : Fin n → Bool, (⨆ a : K,
      |∑ j, (if s j then 1 else -1) * (f a (x j) (y j) - univ.sup' univ_nonempty
        (fun r : Fin (l + 1) => f a (x j) ((y j).succAbove r)))|) - δ := by
    rw [sum_sub_distrib, mul_sub]; simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]; push_cast; field_simp
  have := hL.trans (h1.trans (mul_le_mul_of_nonneg_left hR2 hK))
  rw [hsplit] at this; linarith
