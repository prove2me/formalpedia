-- Prove2me | solution 1 for FeldmanNissan2026.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-11T00:16:07.882427+00:00
-- url     : https://prove2.me/submissions/35a42852-54cc-4be2-8fc7-e06dd4f92c24

import Definitions.hex_b1.hex_bd.Def_FeldmanNissan2026_Defs
import Mathlib

set_option autoImplicit false

open FeldmanNissan2026

theorem val_union_aux {m : ℕ} (v : Fin m → ℝ) (A B : Finset (Fin m))
    (h : Disjoint A B) : val v (A ∪ B) = val v A + val v B := by
  unfold val
  exact Finset.sum_union h

theorem val_diff_aux {m : ℕ} (v : Fin m → ℝ) (S A : Finset (Fin m)) (hA : A ⊆ S) :
    val v A + val v (S \ A) = val v S := by
  unfold val
  have h1 : (∑ g ∈ S \ A, v g) + (∑ g ∈ A, v g) = ∑ g ∈ S, v g :=
    Finset.sum_sdiff (f := v) hA
  linarith

theorem mu2_le_half_aux {m : ℕ} (v : Fin m → ℝ) (S : Finset (Fin m)) :
    mu2 v S ≤ val v S / 2 := by
  unfold mu2
  apply Finset.sup'_le
  intro C hC
  rw [Finset.mem_powerset] at hC
  have hsum : val v C + val v (S \ C) = val v S := val_diff_aux v S C hC
  have hmin : min (val v C) (val v (S \ C)) ≤ (val v C + val v (S \ C)) / 2 := by
    rcases le_total (val v C) (val v (S \ C)) with hle | hle
    · rw [min_eq_left hle]; linarith
    · rw [min_eq_right hle]; linarith
  linarith

theorem val_nonneg_aux {m : ℕ} {v : Fin m → ℝ} (hv : ∀ g, 0 ≤ v g)
    (S : Finset (Fin m)) : 0 ≤ val v S := by
  unfold val
  exact Finset.sum_nonneg fun g _ => hv g

theorem sqrt2_pos_aux : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)

theorem solution {m : ℕ} (v : Fin m → ℝ) (hv : ∀ g, 0 ≤ v g) (A B : Finset (Fin m))
    (h : Disjoint A B) (hAB : val v A ≤ Real.sqrt 2 * val v B) :
    γ * mu2 v (A ∪ B) ≤ val v B := by
  have hS : val v (A ∪ B) = val v A + val v B := val_union_aux v A B h
  have hvB : 0 ≤ val v B := val_nonneg_aux hv B
  have hγ : (0:ℝ) < γ := by
    unfold γ
    have h1 : (1:ℝ) < Real.sqrt 2 := by
      have hs : (1:ℝ) = Real.sqrt 1 := by simp
      rw [hs]; gcongr; norm_num
    linarith
  have hmu : mu2 v (A ∪ B) ≤ val v (A ∪ B) / 2 := mu2_le_half_aux v (A ∪ B)
  have hγle : γ * mu2 v (A ∪ B) ≤ γ * (val v (A ∪ B) / 2) :=
    mul_le_mul_of_nonneg_left hmu hγ.le
  -- γ = 2(√2-1), γ * (√2+1)/2 = 1 since (√2-1)(√2+1)=1
  have hγeq : γ * ((Real.sqrt 2 + 1) / 2) = 1 := by
    unfold γ
    have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [hsq]
  have hle : val v (A ∪ B) / 2 ≤ val v B * ((Real.sqrt 2 + 1) / 2) := by
    rw [hS]
    have hs : (0:ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    nlinarith [hAB, hvB, hs]
  have hγle2 : γ * (val v (A ∪ B) / 2) ≤ γ * (val v B * ((Real.sqrt 2 + 1) / 2)) :=
    mul_le_mul_of_nonneg_left hle hγ.le
  have hfinal : γ * (val v B * ((Real.sqrt 2 + 1) / 2)) = val v B := by
    have : γ * (val v B * ((Real.sqrt 2 + 1) / 2)) = val v B * (γ * ((Real.sqrt 2 + 1) / 2)) := by ring
    rw [this, hγeq]; ring
  linarith [hγle, hγle2, hfinal.ge]

