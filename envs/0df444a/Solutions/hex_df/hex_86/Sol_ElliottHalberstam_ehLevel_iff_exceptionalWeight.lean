-- Prove2me | solution 1 for ElliottHalberstam.ehLevel_iff_exceptionalWeight
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:28:00.2141+00:00
-- url     : https://prove2.me/submissions/701019f3-8861-4cc8-ba11-20407121a542

import Mathlib
import Definitions.hex_f3.hex_69.Def_EH_ExceptionalModuli
import Theorems.hex_cc.hex_fb.Thm_ElliottHalberstam_bombieriVinogradov
import Theorems.hex_46.hex_f7.Thm_ElliottHalberstam_totient_mul_E_le_four
import Theorems.hex_15.hex_a4.Thm_ElliottHalberstam_primeWindow_of_exceptional

section
open Finset Real ArithmeticFunction

namespace ElliottHalberstam

theorem E_nonneg (x q : ℕ) : 0 ≤ E x q :=
  Real.iSup_nonneg fun _ ↦ abs_nonneg _

/-- The conjecture contains the Bombieri–Vinogradov range. -/
theorem ElliottHalberstamConjecture.bombieriVinogradov (h : ElliottHalberstamConjecture) :
    BombieriVinogradovStatement :=
  fun θ hθ ↦ h θ (by linarith)

theorem ElliottHalberstamConjecturePsi.bombieriVinogradov (h : ElliottHalberstamConjecturePsi) :
    BombieriVinogradovStatementPsi :=
  fun θ hθ ↦ h θ (by linarith)

end ElliottHalberstam
end

section
open Finset
open scoped Classical

namespace ElliottHalberstam

theorem primeWindow_subset (σ θ : ℝ) (x : ℕ) :
    primeWindow σ θ x ⊆ Icc 1 ⌊(x : ℝ) ^ θ⌋₊ := by
  intro q hq
  simp only [primeWindow, mem_Ioc, mem_Icc] at hq ⊢
  omega

theorem ehLevel_iff_primeWindow {σ : ℝ} (hσ : σ < 1 / 2) (θ : ℝ) :
    EHLevel θ ↔ PrimeWindowBound σ θ := by
  constructor
  · intro h A hA
    obtain ⟨C, hC, hc⟩ := h A hA
    exact ⟨C, hC, fun x hx ↦ (sum_le_sum_of_subset_of_nonneg
      (primeWindow_subset σ θ x) (fun q _ _ ↦ E_nonneg x q)).trans (hc x hx)⟩
  · intro h A hA
    obtain ⟨C, hC, hc⟩ := h A hA
    obtain ⟨K, hK, hk⟩ := bombieriVinogradov σ hσ A hA
    refine ⟨K + C, by positivity, fun x hx ↦ ?_⟩
    let L := ⌊(x : ℝ) ^ σ⌋₊
    let U := ⌊(x : ℝ) ^ θ⌋₊
    have hd : Disjoint (Icc 1 L) (Ioc L U) := by
      rw [disjoint_left]
      exact fun q h₁ h₂ ↦ (not_lt.mpr (mem_Icc.mp h₁).2) (mem_Ioc.mp h₂).1
    have hs : Icc 1 U ⊆ Icc 1 L ∪ Ioc L U := by
      intro q hq
      simp only [mem_union, mem_Icc, mem_Ioc] at hq ⊢
      omega
    refine (sum_le_sum_of_subset_of_nonneg hs (fun q _ _ ↦ E_nonneg x q)).trans ?_
    rw [sum_union hd, add_mul, add_div]
    exact add_le_add (hk x hx) (hc x hx)

theorem primeCut_le {θ : ℝ} (hθ : θ ≤ 1) {x : ℕ} (hx : 2 < x) :
    (⌊(x : ℝ) ^ θ⌋₊ : ℝ) ≤ x := by
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
  exact (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg x) θ)).trans
    ((Real.rpow_le_rpow_of_exponent_le hx1 hθ).trans_eq (Real.rpow_one _))

theorem primeWindow_mem {σ θ : ℝ} (hθ : θ ≤ 1) {x : ℕ} (hx : 2 < x)
    {q : ℕ} (hq : q ∈ primeWindow σ θ x) : 1 ≤ q ∧ q ≤ x := by
  obtain ⟨h, h'⟩ := mem_Icc.mp (primeWindow_subset σ θ x hq)
  exact ⟨h, h'.trans (Nat.cast_le.mp (primeCut_le hθ hx))⟩

end ElliottHalberstam
end

open Finset
open scoped Classical
open ElliottHalberstam
theorem solution {σ θ : ℝ} (hσ : σ < 1 / 2) (hθ : θ ≤ 1) :
    EHLevel θ ↔ ExceptionalWeightBound σ θ := by
  rw [ehLevel_iff_primeWindow hσ]
  constructor
  · intro h A hA
    obtain ⟨C, hC, hc⟩ := h (A + (A + 2)) (by linarith)
    refine ⟨C, hC, fun x hx ↦ ?_⟩
    have hx' : (2 : ℝ) < x := by exact_mod_cast hx
    have hl : 0 < Real.log x := Real.log_pos (by linarith)
    have hx0 : (0 : ℝ) < x := by linarith
    have ht : 0 < (x : ℝ) / Real.log x ^ (A + 2) := by positivity
    apply le_of_mul_le_mul_right _ ht
    calc
      _ ≤ ∑ q ∈ exceptionalModuli σ θ A x, E x q := by
        rw [exceptionalWeight, sum_mul]
        refine sum_le_sum fun q hq ↦ ?_
        obtain ⟨hm, hb⟩ := mem_filter.mp hq
        have hp : (0 : ℝ) < q.totient := by
          exact_mod_cast Nat.totient_pos.2 (primeWindow_mem hθ hx hm).1
        rw [inv_mul_eq_div, div_le_iff₀ hp, mul_comm]
        exact hb.le
      _ ≤ ∑ q ∈ primeWindow σ θ x, E x q :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun q _ _ ↦ E_nonneg x q
      _ ≤ _ := (hc x hx).trans_eq (by rw [Real.rpow_add hl A (A + 2)]; ring)
  · intro h
    apply primeWindow_of_exceptional hθ
    intro A hA
    obtain ⟨C, hC, hc⟩ := h A hA
    refine ⟨4 * C, by positivity, fun x hx ↦ ?_⟩
    calc
      _ ≤ ∑ q ∈ exceptionalModuli σ θ A x, (q.totient : ℝ)⁻¹ * (4 * x) := by
        refine sum_le_sum fun q hq ↦ ?_
        obtain ⟨h1, h2⟩ := primeWindow_mem hθ hx (mem_filter.mp hq).1
        have hp : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 h1
        rw [inv_mul_eq_div, le_div_iff₀ hp, mul_comm]
        exact totient_mul_E_le_four h1 h2
      _ ≤ C / Real.log x ^ A * (4 * x) := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (hc x hx) (by positivity)
      _ = _ := by ring
