-- Prove2me | solution 1 for Erdos488.exists_good_T
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:42:28.725735+00:00
-- url     : https://prove2.me/submissions/40253a50-401e-497e-a5eb-791396be496b

import Mathlib
import Definitions.hex_0a.hex_2e.Def_E488_Analytic
import Theorems.hex_81.hex_b2.Thm_Erdos488_le_Psi_two_pow
import Theorems.hex_45.hex_d6.Thm_Erdos488_exists_ratio_small
import Theorems.hex_b8.hex_30.Thm_Erdos488_averaging

section
open Finset Filter Topology

open scoped Classical

namespace Erdos488

lemma two_pow_mem_S (i : ℕ) : 2 ^ i ∈ S := by
  rw [Nat.mem_smoothNumbers']
  intro p hp hpi
  rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow hpi)]
  norm_num

lemma one_mem_S : 1 ∈ S := by simpa using two_pow_mem_S 0

lemma Psi_mono {x y : ℕ} (h : x ≤ y) : Psi x ≤ Psi y := by
  unfold Psi
  exact card_le_card (filter_subset_filter _ (Icc_subset_Icc le_rfl h))

lemma one_le_Psi {x : ℕ} (hx : 1 ≤ x) : 1 ≤ Psi x := by
  unfold Psi
  exact card_pos.2 ⟨1, by simp [hx, one_mem_S]⟩

lemma le_Psi_67_pow (j : ℕ) : j + 1 ≤ Psi (67 ^ j) :=
  (le_Psi_two_pow j).trans (Psi_mono (Nat.pow_le_pow_left (by norm_num) j))

end Erdos488
end

section
open Finset

open scoped Classical

namespace Erdos488

lemma primesBelow_62 : Nat.primesBelow 62 =
    {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61} := by
  decide

lemma W_eq : W = 770527199232000 / 5855632691117327 := by
  rw [W, primesBelow_62]
  norm_num [prod_insert]

lemma W_pos : 0 < W := by rw [W_eq]; norm_num

lemma W_lower : (0.1315 : ℝ) ≤ W := by rw [W_eq]; norm_num

lemma W_le_one : W ≤ 1 := by rw [W_eq]; norm_num

section window

variable (T : ℕ)

end window

end Erdos488
end

section
open Finset Real

open scoped Classical

namespace Erdos488

lemma Psi_le_add (a Y : ℕ) : Psi Y ≤ Psi a + #{u ∈ Ioc a Y | u ∈ S} := by
  unfold Psi
  calc #{u ∈ Icc 1 Y | u ∈ S} ≤ #({u ∈ Icc 1 a | u ∈ S} ∪ {u ∈ Ioc a Y | u ∈ S}) := by
        apply card_le_card
        intro u hu
        simp only [mem_filter, mem_Icc, mem_union, mem_Ioc] at hu ⊢
        by_cases h : u ≤ a
        · exact Or.inl ⟨⟨hu.1.1, h⟩, hu.2⟩
        · exact Or.inr ⟨⟨by omega, hu.1.2⟩, hu.2⟩
    _ ≤ _ := card_union_le _ _

lemma card_le_Psi (a Y : ℕ) : #{u ∈ Ioc a Y | u ∈ S} ≤ Psi Y := by
  unfold Psi
  apply card_le_card
  intro u hu
  simp only [mem_filter, mem_Icc, mem_Ioc] at hu ⊢
  exact ⟨⟨Nat.one_le_iff_ne_zero.2 (Nat.ne_zero_of_mem_smoothNumbers hu.2), hu.1.2⟩, hu.2⟩

end Erdos488
end

open Finset Real
open scoped Classical
open Erdos488
theorem solution : ∃ T Z : ℕ, 1 ≤ T ∧ 2 * (#(Aset T) : ℝ) ≤ W * (67 * T - 1) * F T Z := by
  by_contra hcon
  push Not at hcon
  have H : ∀ T Z : ℕ, 1 ≤ T → W * (67 * T - 1) * F T Z < 2 * #(Aset T) :=
    fun T Z hT => hcon T Z hT
  set C : ℕ := Psi 6600000
  obtain ⟨j, hj, hratio⟩ := exists_ratio_small (500 * C + 4)
  set Y := 67 ^ j
  have hav := averaging H Y
  -- bounds on the counting quantities
  have h1 : (Psi Y : ℝ) ≤ C + #{u ∈ Ioc 6600000 Y | u ∈ S} := by exact_mod_cast Psi_le_add _ _
  have h2 : (#{u ∈ Ioc 66000 (67 * Y) | u ∈ S} : ℝ) ≤ Psi (67 ^ (j + 1)) := by
    have : 67 * Y = 67 ^ (j + 1) := by rw [pow_succ, mul_comm]
    rw [this]; exact_mod_cast card_le_Psi _ _
  have h3 : ((500 * C + 4 + 1 : ℕ) : ℝ) ≤ Psi Y :=
    by exact_mod_cast (Nat.succ_le_succ hj).trans (le_Psi_67_pow j)
  have hC : (1 : ℝ) ≤ C := by exact_mod_cast one_le_Psi (by norm_num)
  -- the constant on the left
  set c := W * (67 - 1 / 66000) * (99 / 100)
  have hc1 : (8.72 : ℝ) ≤ c := by
    have := W_lower
    simp only [c]; nlinarith
  have hc2 : c ≤ 67 := by
    have := W_le_one; have := W_pos
    simp only [c]; nlinarith
  have hU0 : (0 : ℝ) ≤ #{u ∈ Ioc 6600000 Y | u ∈ S} := Nat.cast_nonneg _
  -- c (Psi Y - C) ≤ c · #U' ≤ 8.5 · Psi(67Y) ≤ 8.585 Psi Y
  have h4 : c * ((Psi Y : ℝ) - C) ≤ 8.585 * Psi Y := by
    calc c * ((Psi Y : ℝ) - C) ≤ c * #{u ∈ Ioc 6600000 Y | u ∈ S} :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ ≤ 2 * 4.25 * #{u ∈ Ioc 66000 (67 * Y) | u ∈ S} := hav
      _ ≤ 2 * 4.25 * (1.01 * Psi Y) := by linarith
      _ = 8.585 * Psi Y := by ring
  push_cast at h3
  nlinarith
