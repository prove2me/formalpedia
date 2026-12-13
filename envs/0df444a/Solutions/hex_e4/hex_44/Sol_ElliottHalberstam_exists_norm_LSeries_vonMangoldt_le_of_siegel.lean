-- Prove2me | solution 1 for ElliottHalberstam.exists_norm_LSeries_vonMangoldt_le_of_siegel
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:28:05.967263+00:00
-- url     : https://prove2.me/submissions/67e9d9bf-8bf4-431e-b88e-08abc995865c

import Mathlib
import Definitions.hex_e7.hex_cd.Def_EH_LFunctionLowerBounds
import Theorems.hex_d0.hex_b0.Thm_ElliottHalberstam_exists_norm_LSeries_periodic_le
import Theorems.hex_cb.hex_80.Thm_ElliottHalberstam_exists_le_norm_LSeries_of_siegel
import Theorems.hex_33.hex_68.Thm_ElliottHalberstam_exists_norm_LSeries_vonMangoldt_logPow_le

section
open Finset

namespace ElliottHalberstam

section Periodic

variable {q : ℕ} [NeZero q]

end Periodic

section Main

variable {q : ℕ} [NeZero q]

/-- The bound for a non-principal Dirichlet character. -/
theorem exists_norm_LSeries_char_le (j : ℕ) :
    ∃ C > (0 : ℝ), ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ s : ℂ, 1 ≤ s.re →
      ‖LSeries (fun n ↦ χ (n : ZMod q) * ((Real.log n : ℝ) : ℂ) ^ j) s‖
        ≤ C * (1 + Real.log (q * (j + ‖s‖))) ^ (j + 1) := by
  obtain ⟨C, hC, h⟩ := exists_norm_LSeries_periodic_le j
  exact ⟨C, hC, fun q _ χ hχ s hs ↦
    h q (fun i ↦ χ i) (MulChar.sum_eq_zero_of_ne_one hχ) (fun i ↦ χ.norm_le_one i) s hs⟩

end Main

end ElliottHalberstam
end

open Finset LSeries Filter Topology
open scoped ArithmeticFunction.vonMangoldt
open ElliottHalberstam
theorem solution (hS : SiegelStatement) (k : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ M > (0 : ℝ), ∃ c > (0 : ℝ), ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ s : ℂ, 1 < s.re → s.re ≤ 2 → s.re - 1 ≤ c * (q : ℝ) ^ (-ε) →
      ‖LSeries (fun n ↦ χ (n : ZMod q) * (Λ n : ℂ) * ((Real.log n : ℝ) : ℂ) ^ k) s‖
        ≤ M * ((1 + Real.log (q * ((k + 1 : ℕ) + ‖s‖))) ^ 3 * (s.re - 1) ^ (-(3 / 4 : ℝ))
          * (q : ℝ) ^ ε) ^ (k + 1) := by
  obtain ⟨c₀, hc₀, hlow⟩ := exists_le_norm_LSeries_of_siegel hS hε
  choose Cj hCj hj using exists_norm_LSeries_char_le
  obtain ⟨ck, hck1, hck⟩ := exists_norm_LSeries_vonMangoldt_logPow_le k
  set c₃ : ℝ := min c₀ 1 with hc₃
  have hc₃0 : 0 < c₃ := lt_min hc₀ one_pos
  have hc₃1 : c₃ ≤ 1 := min_le_right _ _
  set Cmax : ℝ := 1 + ∑ j ∈ range (k + 2), Cj j with hCmax
  have hsum0 : 0 ≤ ∑ j ∈ range (k + 2), Cj j := sum_nonneg fun j _ ↦ (hCj j).le
  have hCmax1 : 1 ≤ Cmax := by rw [hCmax]; linarith
  have hCjle : ∀ j ≤ k + 1, Cj j ≤ Cmax := fun j hj' ↦ by
    have := single_le_sum (f := Cj) (fun i _ ↦ (hCj i).le) (mem_range.2 (by omega : j < k + 2))
    rw [hCmax]; linarith
  refine ⟨ck * (Cmax ^ 2 / c₃) ^ (k + 1), by positivity, c₃, hc₃0,
    fun q _ χ hχ s hs hs2 hsc ↦ ?_⟩
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.one_le : 1 ≤ q)
  have hq0 : (0 : ℝ) < q := by linarith
  have hsn : 1 ≤ ‖s‖ := hs.le.trans ((le_abs_self _).trans (Complex.abs_re_le_norm s))
  have hqs : 1 ≤ q * ‖s‖ := one_le_mul_of_one_le_of_one_le hq1 hsn
  set T : ℝ := 1 + Real.log (q * ‖s‖) with hT
  have hT1 : 1 ≤ T := by have := Real.log_nonneg hqs; rw [hT]; linarith
  set T' : ℝ := 1 + Real.log (q * ((k + 1 : ℕ) + ‖s‖)) with hT'
  have hmono : ∀ j : ℕ, j ≤ k + 1 →
      1 + Real.log (q * (j + ‖s‖)) ≤ T' := by
    intro j hj'
    have hjk : (j : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hj'
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have : Real.log (q * (j + ‖s‖)) ≤ Real.log (q * ((k + 1 : ℕ) + ‖s‖)) :=
      Real.log_le_log (mul_pos hq0 (by linarith))
        (mul_le_mul_of_nonneg_left (by linarith) hq0.le)
    rw [hT']; linarith
  have hTT' : T ≤ T' := by
    have := hmono 0 (Nat.zero_le _)
    simpa [hT] using this
  have hT'1 : 1 ≤ T' := hT1.trans hTT'
  set X : ℝ := (s.re - 1) ^ (3 / 4 : ℝ) with hX
  have hX0 : 0 < X := Real.rpow_pos_of_pos (by linarith) _
  have hX1 : X ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) (by norm_num)
  set Q : ℝ := (q : ℝ) ^ (-ε) with hQ
  have hQ0 : 0 < Q := Real.rpow_pos_of_pos hq0 _
  have hQ1 : Q ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hq1 (by linarith)
  have hXinv : (s.re - 1) ^ (-(3 / 4 : ℝ)) = X⁻¹ := by
    rw [hX, Real.rpow_neg (by linarith)]
  have hQinv : (q : ℝ) ^ ε = Q⁻¹ := by
    rw [hQ, Real.rpow_neg hq0.le, inv_inv]
  set δ : ℝ := c₃ * X * Q / T with hδ
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδ, div_le_one (by linarith)]
    calc c₃ * X * Q ≤ 1 * 1 * 1 :=
          mul_le_mul (mul_le_mul hc₃1 hX1 hX0.le zero_le_one) hQ1 hQ0.le (by norm_num)
      _ ≤ T := by linarith
  have hδL : δ ≤ ‖LSeries (fun n : ℕ ↦ χ n) s‖ := by
    have h := hlow q χ hχ s hs hs2
      (hsc.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hQ0.le))
    refine le_trans ?_ h
    rw [hδ]
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) hX0.le) hQ0.le
  set P : ℝ := Cmax * T' with hP
  have hP1 : 1 ≤ P := one_le_mul_of_one_le_of_one_le hCmax1 hT'1
  have hW : ∀ j ≤ k + 1,
      ‖LSeries (fun n ↦ χ (n : ZMod q) * ((Real.log n : ℝ) : ℂ) ^ j) s‖ ≤ P ^ (j + 1) := by
    intro j hj'
    have h := hj j q χ hχ s hs.le
    have hbase0 : 0 ≤ 1 + Real.log (q * (j + ‖s‖)) := by
      have : 1 ≤ q * (j + ‖s‖) :=
        one_le_mul_of_one_le_of_one_le hq1 (by have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith)
      have := Real.log_nonneg this; linarith
    calc _ ≤ Cj j * (1 + Real.log (q * (j + ‖s‖))) ^ (j + 1) := h
      _ ≤ Cmax ^ (j + 1) * T' ^ (j + 1) :=
          mul_le_mul ((hCjle j hj').trans (le_self_pow₀ hCmax1 (by omega)))
            (pow_le_pow_left₀ hbase0 (hmono j hj') _) (by positivity) (by positivity)
      _ = P ^ (j + 1) := by rw [hP, mul_pow]
  have hmain := hck q χ s hs P δ hP1 hδ0 hδ1 hδL hW
  refine hmain.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  rw [← mul_pow, hXinv, hQinv]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [hP, hδ]
  have hT0 : 0 < T := by linarith
  have hT'0 : 0 < T' := by linarith
  have e : (Cmax * T') ^ 2 / (c₃ * X * Q / T) = Cmax ^ 2 / c₃ * (T' ^ 2 * T * X⁻¹ * Q⁻¹) := by
    field_simp
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have : T' ^ 2 * T ≤ T' ^ 3 := by
    calc T' ^ 2 * T ≤ T' ^ 2 * T' := mul_le_mul_of_nonneg_left hTT' (by positivity)
      _ = T' ^ 3 := by ring
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this (inv_pos.2 hX0).le)
    (inv_pos.2 hQ0).le
