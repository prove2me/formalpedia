-- Prove2me | solution 2 for Helfgott.arcMass_le_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-08T13:55:18.172793+00:00
-- url     : https://prove2.me/submissions/d8d3f207-696f-421c-9dc5-d4836557035d

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_09.hex_d3.Def_Helfgott_LargeSieveWeights
import Definitions.hex_1a.hex_0c.Def_Helfgott_LargeSieveArcs
import Theorems.hex_ce.hex_bb.Thm_Helfgott_sum_arcs_le_integral_book
import Theorems.hex_d5.hex_7f.Thm_Helfgott_sum_arcs_eq_integral_Farc_book_v2
import Theorems.hex_a9.hex_8a.Thm_Helfgott_Farc_integral_le_book_v2
import Theorems.hex_f0.hex_1e.Thm_Helfgott_expSum_continuous_book
import Theorems.hex_a0.hex_38.Thm_Helfgott_expSum_norm_sq_circle_integral_book
open MeasureTheory Set Finset
open scoped BigOperators

open Helfgott

namespace Helfgott

lemma Gq_two_eq_one_b {R : ℝ} (h1 : 1 ≤ R) (h3 : R < 3) : Gq 2 R = 1 := by
  have h0 : (0:ℝ) ≤ R := by linarith
  have hfloor : ⌊R⌋₊ ≤ 2 := by
    have hlt : ⌊R⌋₊ < 3 := by
      rw [Nat.floor_lt h0]
      exact h3
    omega
  have hset : (Finset.Icc 1 ⌊R⌋₊).filter (fun r => Nat.Coprime r 2) = {1} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1r, hr2⟩, hcop⟩
      have hr2' : r ≤ 2 := le_trans hr2 hfloor
      interval_cases r
      · rfl
      · exact absurd hcop (by decide)
    · rintro rfl
      refine ⟨⟨le_rfl, ?_⟩, Nat.coprime_one_left 2⟩
      rw [Nat.le_floor_iff h0]
      simpa using h1
  unfold Gq
  rw [hset]
  simp

end Helfgott


open Helfgott

theorem solution {x δ₀ C : ℝ} {Q₀ : ℕ} {a : ℕ → ℂ}
    (hprime : ∀ n, a n ≠ 0 → n.Prime ∧ √x < n) (hsummable : Summable fun n => ‖a n‖)
    (hδ₀ : 1 ≤ δ₀) (hQ₀ : 1 ≤ (Q₀ : ℝ)) (hx : δ₀ * (Q₀ : ℝ) ^ 2 ≤ x / 2)
    (hC : ∀ q : ℕ, 1 ≤ q → Even q → (q : ℝ) ≤ 2 * (Q₀ : ℝ) → ∀ s : ℝ, 1 ≤ s → s ≤ 2 * (Q₀ : ℝ) / q →
      Gq q (2 * (Q₀ : ℝ) / (s * q)) ≤ C * Gq q (2 * √(x / (2 * δ₀)) / (s * q))) :
    (∑ q ∈ Qset ((Q₀ : ℝ)), ∑ b ∈ Bset q,
        ∫ α in arc δ₀ ((Q₀ : ℝ)) x q b,
          ‖expSum (fun n => ((a n) : ℂ)) α‖ ^ 2 ∂AddCircle.haarAddCircle)
      ≤ C * ∑' n, ‖a n‖ ^ 2 := by
  have hx0 : 0 < x := by nlinarith
  have hδ₀0 : 0 < δ₀ := by linarith
  have hQ₀pos : (0 : ℝ) < (Q₀ : ℝ) := by linarith
  have hvol : (volume : Measure (AddCircle (1:ℝ))) = AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    norm_num
  have hconv : (∑ q ∈ Qset ((Q₀ : ℝ)), ∑ b ∈ Bset q,
        ∫ α in arc δ₀ ((Q₀ : ℝ)) x q b,
          ‖expSum (fun n => ((a n) : ℂ)) α‖ ^ 2 ∂AddCircle.haarAddCircle)
      = ∑ q ∈ Qset ((Q₀ : ℝ)), ∑ b ∈ Bset q, ∫ α in arc δ₀ ((Q₀ : ℝ)) x q b, ‖expSum a α‖ ^ 2 := by
    simp only [← hvol]
  rw [hconv]
  by_cases h4 : 4 ≤ x
  · have hQ₀_le_sq : (Q₀ : ℝ) ≤ (Q₀ : ℝ) ^ 2 := by nlinarith
    have hsmall : δ₀ * (Q₀ : ℝ) ≤ x / 2 := by
      have h1 : δ₀ * (Q₀ : ℝ) ≤ δ₀ * (Q₀ : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hQ₀_le_sq hδ₀0.le
      linarith
    have heq := sum_arcs_eq_integral_Farc_book_v2 hx0 hδ₀0 hQ₀pos hsmall hsummable
    have hv2 := Farc_integral_le_book_v2 hprime hsummable hδ₀ hQ₀ hx h4 hC
    rw [heq]
    exact hv2
  · push_neg at h4
    have hQ₀_lt2 : (Q₀ : ℝ) < 2 := by nlinarith [hx, hδ₀]
    have hQ₀_le1 : Q₀ ≤ 1 := by
      by_contra hcon
      push_neg at hcon
      have h2 : (2 : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast hcon
      linarith
    have hQ₀_eq : Q₀ = 1 := le_antisymm hQ₀_le1 (by exact_mod_cast hQ₀)
    subst hQ₀_eq
    have hratio : (1 : ℝ) ≤ x / (2 * δ₀) := by
      rw [one_le_div₀ (by positivity : (0 : ℝ) < 2 * δ₀)]
      linarith
    have hr4 : x / (2 * δ₀) < 4 := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * δ₀)]
      linarith
    have hR1 : (1 : ℝ) ≤ √(x / (2 * δ₀)) := by
      rw [Real.one_le_sqrt]
      exact hratio
    have hR3 : √(x / (2 * δ₀)) < 3 := by
      have h2 : √(x / (2 * δ₀)) < 2 := by
        have hlt := Real.sqrt_lt_sqrt (by positivity : (0:ℝ) ≤ x / (2 * δ₀)) (by linarith : x / (2 * δ₀) < 4)
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)] at hlt
        exact hlt
      linarith
    have hGq1 : Gq 2 1 = 1 := Gq_two_eq_one_b (le_refl 1) (by norm_num)
    have hGqR : Gq 2 (√(x / (2 * δ₀))) = 1 := Gq_two_eq_one_b hR1 hR3
    have hC1 : 1 ≤ C := by
      have hEven2 : Even 2 := ⟨1, by norm_num⟩
      have h2q : ((2 : ℕ) : ℝ) ≤ 2 * ((1 : ℕ) : ℝ) := by norm_num
      have hs : (1 : ℝ) ≤ 2 * ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) := by norm_num
      have hkey := hC 2 (by norm_num) hEven2 h2q (1 : ℝ) (le_refl 1) hs
      have harg1 : 2 * ((1 : ℕ) : ℝ) / ((1 : ℝ) * ((2 : ℕ) : ℝ)) = 1 := by norm_num
      have harg2 : 2 * √(x / (2 * δ₀)) / ((1 : ℝ) * ((2 : ℕ) : ℝ)) = √(x / (2 * δ₀)) := by
        rw [show (1 : ℝ) * ((2 : ℕ) : ℝ) = 2 by norm_num]
        ring
      rw [harg1, harg2, hGq1, hGqR] at hkey
      simpa using hkey
    have hg : Continuous fun α : AddCircle (1:ℝ) => ‖expSum a α‖ ^ 2 :=
      (expSum_continuous_book hsummable).norm.pow 2
    have hle := sum_arcs_le_integral_book (fun α => ‖expSum a α‖ ^ 2) hg (fun α => by positivity)
      (Q := ((1 : ℕ) : ℝ)) hx0 hδ₀0 (by norm_num : (0 : ℝ) < ((1 : ℕ) : ℝ)) hx
    have hcirc := expSum_norm_sq_circle_integral_book hsummable
    have hnn : (0 : ℝ) ≤ ∑' n, ‖a n‖ ^ 2 := by positivity
    calc ∑ q ∈ Qset ((1 : ℕ) : ℝ), ∑ b ∈ Bset q, ∫ α in arc δ₀ ((1 : ℕ) : ℝ) x q b, ‖expSum a α‖ ^ 2
        ≤ ∫ α : AddCircle (1:ℝ), ‖expSum a α‖ ^ 2 := hle
      _ = ∑' n, ‖a n‖ ^ 2 := hcirc
      _ ≤ C * ∑' n, ‖a n‖ ^ 2 := by
          simpa using mul_le_mul_of_nonneg_right hC1 hnn
