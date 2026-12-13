-- Prove2me | solution 1 for ThreePrimes.sum_min_Ioc_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:28:34.305314+00:00
-- url     : https://prove2.me/submissions/cf8cabaa-9683-48b3-bdef-0caabba91cf4

import Mathlib
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_be.hex_44.Def_TP_ThreePrimes_CircleMethod
import Theorems.hex_95.hex_b4.Thm_ThreePrimes_sum_min_blocks_le

open Finset ElliottHalberstam
open ThreePrimes
theorem solution {α : ℝ} {a : ℤ} {q : ℕ} (hq : 2 ≤ q) (hcop : IsCoprime a q)
    (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) {Y : ℝ} (hY : 0 ≤ Y) (g : ℤ → ℝ)
    (hg0 : ∀ h, 0 ≤ g h) (hgY : ∀ h, g h ≤ Y) (hgd : ∀ h, g h * distInt (α * h) ≤ 1)
    (A : ℤ) (K : ℕ) :
    ∑ h ∈ Ioc A (A + K), g h ≤
      (4 * K / q + 1) * (2 * Y + 4 * q * (1 + Real.log (2 * q))) := by
  set L := q / 2 with hL
  have hL1 : 1 ≤ L := by omega
  set n := K / L + 1
  have hKn : (K : ℤ) ≤ n * L := by
    have := Nat.lt_div_mul_add (a := K) (b := L) (by omega)
    push_cast [n]
    have : K ≤ (K / L + 1) * L := by nlinarith [Nat.div_add_mod K L, Nat.mod_lt K (by omega : 0 < L)]
    exact_mod_cast this
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hB : 0 ≤ 2 * Y + 4 * q * (1 + Real.log (2 * q)) := by
    have : 0 ≤ Real.log (2 * q) := Real.log_nonneg (by
      have : (2 : ℝ) ≤ q := by exact_mod_cast hq
      linarith)
    positivity
  calc ∑ h ∈ Ioc A (A + K), g h
      ≤ ∑ h ∈ Ioc A (A + n * L), g h := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun h _ _ ↦ ?_
        · intro h hh
          simp only [mem_Ioc] at hh ⊢
          constructor <;> linarith
        · exact hg0 h
    _ ≤ n * (2 * Y + 4 * q * (1 + Real.log (2 * q))) :=
        sum_min_blocks_le hq hcop hα hY g hgY hgd A n
    _ ≤ (4 * K / q + 1) * (2 * Y + 4 * q * (1 + Real.log (2 * q))) := by
        apply mul_le_mul_of_nonneg_right _ hB
        have h1 : ((K / L : ℕ) : ℝ) ≤ (K : ℝ) / L := Nat.cast_div_le
        have h2 : (q : ℝ) ≤ 4 * L := by
          have : q ≤ 4 * L := by omega
          exact_mod_cast this
        have hL0 : (0 : ℝ) < L := by exact_mod_cast hL1
        have h3 : (K : ℝ) / L ≤ 4 * K / q := by
          rw [div_le_div_iff₀ hL0 hq0]
          have : (0 : ℝ) ≤ K := by positivity
          nlinarith
        push_cast [n]
        linarith
