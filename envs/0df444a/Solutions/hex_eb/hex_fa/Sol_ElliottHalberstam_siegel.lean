-- Prove2me | solution 1 for ElliottHalberstam.siegel
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:27:03.877183+00:00
-- url     : https://prove2.me/submissions/ec2f53a5-d422-464f-bccf-843485c4c44f

import Mathlib
import Definitions.hex_7d.hex_d5.Def_EH_SiegelTheorem
import Theorems.hex_4b.hex_a2.Thm_ElliottHalberstam_exists_polylog_le_rpow
import Theorems.hex_cc.hex_6e.Thm_ElliottHalberstam_LFunction_ofReal_im
import Theorems.hex_21.hex_5c.Thm_ElliottHalberstam_exists_zero_of_re_neg
import Theorems.hex_8a.hex_b2.Thm_ElliottHalberstam_LFunction_one_pos
import Theorems.hex_d6.hex_f6.Thm_ElliottHalberstam_exists_norm_LFunction_one_le
import Theorems.hex_28.hex_b2.Thm_ElliottHalberstam_exists_re_riemannZeta_neg
import Theorems.hex_27.hex_76.Thm_ElliottHalberstam_exists_two_bound
import Theorems.hex_90.hex_23.Thm_ElliottHalberstam_exists_four_bound
import Theorems.hex_f8.hex_c0.Thm_ElliottHalberstam_LFunction_eq_zero_of_charProd_eq_one

section
open Finset Filter Topology
open ArithmeticFunction hiding log
open scoped ComplexOrder LSeries.notation
open DirichletCharacter

namespace ElliottHalberstam

theorem charProd_apply {q1 q2 : ℕ} (χ1 : DirichletCharacter ℂ q1) (χ2 : DirichletCharacter ℂ q2)
    (n : ℕ) : charProd χ1 χ2 n = χ1 n * χ2 n := by
  by_cases hn : n.Coprime (q1 * q2)
  · have hc : IsCoprime (n : ℤ) ((q1 * q2 : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.mpr hn
    have h1 := changeLevel_eq_cast_of_dvd' χ1 (Dvd.intro q2 rfl) hc
    have h2 := changeLevel_eq_cast_of_dvd' χ2 (Dvd.intro_left q1 rfl) hc
    simp only [Int.cast_natCast] at h1 h2
    rw [charProd, MulChar.mul_apply, h1, h2]
  · rw [MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime])]
    have : ¬ n.Coprime q1 ∨ ¬ n.Coprime q2 := by
      by_contra h
      push Not at h
      exact hn (Nat.Coprime.mul_right h.1 h.2)
    rcases this with h | h
    · rw [MulChar.map_nonunit χ1 (by rwa [ZMod.isUnit_iff_coprime]), zero_mul]
    · rw [MulChar.map_nonunit χ2 (by rwa [ZMod.isUnit_iff_coprime]), mul_zero]

theorem charProd_sq {q1 q2 : ℕ} {χ1 : DirichletCharacter ℂ q1} {χ2 : DirichletCharacter ℂ q2}
    (hχ1 : χ1 ^ 2 = 1) (hχ2 : χ2 ^ 2 = 1) : charProd χ1 χ2 ^ 2 = 1 := by
  rw [charProd, mul_pow, ← map_pow, ← map_pow, hχ1, hχ2, map_one, map_one, one_mul]

end ElliottHalberstam
end

open Finset Filter Topology
open ArithmeticFunction hiding log
open scoped ComplexOrder LSeries.notation
open DirichletCharacter
open ElliottHalberstam
theorem solution : SiegelStatement := by
  intro ε hε
  obtain ⟨C2, hC2, h2⟩ := exists_two_bound
  obtain ⟨C4, hC4, h4⟩ := exists_four_bound
  obtain ⟨C9, hC9, h9⟩ := exists_norm_LFunction_one_le
  set d : ℝ := min (1 / 8) (ε / 32) with hd
  have hd0 : 0 < d := lt_min (by norm_num) (by linarith)
  have hd8 : d ≤ 1 / 8 := min_le_left _ _
  have hdε : 32 * d ≤ ε := by have := min_le_right (1 / 8 : ℝ) (ε / 32); linarith
  obtain ⟨β, hβd, hβ1, hζ⟩ := exists_re_riemannZeta_neg hd0
  have key2 : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → χ ^ 2 = 1 →
      ∀ β' : ℝ, β ≤ β' → β' < 1 → (riemannZeta β' * LFunction χ β').re ≤ 0 →
      (1 - β') / C2 * (q : ℝ) ^ (-ε) ≤ ‖LFunction χ 1‖ := by
    intro q _ χ hχ hχ2 β' hβ' hβ'1 hneg
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.one_le : 1 ≤ q)
    have hq0 : (0 : ℝ) < q := by linarith
    have h := h2 q χ hχ hχ2 β' (by linarith) hβ'1 hneg
    have hpow : (q : ℝ) ^ (8 * (1 - β')) ≤ (q : ℝ) ^ ε :=
      Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
    have hqε : 0 < (q : ℝ) ^ ε := Real.rpow_pos_of_pos hq0 _
    have e : (1 - β') / C2 * (q : ℝ) ^ (-ε) = (1 - β') / (C2 * (q : ℝ) ^ ε) := by
      rw [Real.rpow_neg hq0.le]; field_simp
    rw [e, div_le_iff₀ (by positivity)]
    have hn := norm_nonneg (LFunction χ 1)
    calc 1 - β' ≤ C2 * (q : ℝ) ^ (8 * (1 - β')) * ‖LFunction χ 1‖ := h
      _ ≤ C2 * (q : ℝ) ^ ε * ‖LFunction χ 1‖ := by gcongr
      _ = ‖LFunction χ 1‖ * (C2 * (q : ℝ) ^ ε) := by ring
  by_cases hB : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 → χ ^ 2 = 1 →
      (riemannZeta β * LFunction χ β).re ≤ 0
  · exact ⟨(1 - β) / C2, div_pos (by linarith) hC2, fun q _ χ hχ hχ2 ↦
      key2 q χ hχ hχ2 β le_rfl hβ1 (hB q χ hχ hχ2)⟩
  · push Not at hB
    obtain ⟨q1, hq1inst, χ1, hχ1, hχ1sq, hpos⟩ := hB
    obtain ⟨l1, hl1, hL1⟩ := LFunction_one_pos hχ1 hχ1sq
    have hβ0 : 0 < β := by linarith
    have him := LFunction_ofReal_im hχ1 hχ1sq hβ0
    have hreneg : (LFunction χ1 β).re < 0 := by
      rw [Complex.mul_re, him, mul_zero, sub_zero] at hpos
      by_contra hcon
      rw [not_lt] at hcon
      nlinarith
    obtain ⟨β1, hββ1, hβ11, hzero⟩ := exists_zero_of_re_neg hχ1 hχ1sq hβ0 hreneg
    have hd1 : 0 < 1 - β1 := by linarith
    obtain ⟨Kp, hKp, hpoly⟩ := exists_polylog_le_rpow (B := 2)
      (by norm_num : (0 : ℝ) < 2) (by linarith : 0 < ε / 2)
    have hq1 : (1 : ℝ) ≤ q1 := by exact_mod_cast (NeZero.one_le : 1 ≤ q1)
    have hq1ε : 0 < (q1 : ℝ) ^ ε := Real.rpow_pos_of_pos (by linarith) _
    have hC90 : 0 < C9 := by linarith
    refine ⟨min ((1 - β1) / (C4 * l1 * C9 * Kp * (q1 : ℝ) ^ ε)) ((1 - β1) / C2),
      lt_min (div_pos hd1 (by positivity)) (div_pos hd1 hC2), fun q _ χ hχ hχ2 ↦ ?_⟩
    have hq : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.one_le : 1 ≤ q)
    have hq0 : (0 : ℝ) < q := by linarith
    have hqε : 0 < (q : ℝ) ^ (-ε) := Real.rpow_pos_of_pos hq0 _
    by_cases h12 : charProd χ1 χ = 1
    · have hz2 := LFunction_eq_zero_of_charProd_eq_one hχ1 hχ1sq hχ h12
        (by linarith : 0 < β1) hzero
      have := key2 q χ hχ hχ2 β1 hββ1.le hβ11 (by rw [hz2, mul_zero]; simp)
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hqε.le).trans this
    · have hχ3sq := charProd_sq hχ1sq hχ2
      have h := h4 q1 χ1 q χ (q1 * q) (charProd χ1 χ) hχ1 hχ1sq hχ hχ2 h12 hχ3sq
        (charProd_apply χ1 χ) (by push_cast; exact le_rfl) β1 (by linarith) hβ11 hzero
      have hn1 : ‖LFunction χ1 1‖ = l1 := by
        rw [hL1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl1]
      have hn3 := h9 (q1 * q) (charProd χ1 χ) h12
      rw [Nat.cast_mul] at hn3
      set Q : ℝ := (q1 : ℝ) * q with hQ
      have hQ1 : 1 ≤ Q := one_le_mul_of_one_le_of_one_le hq1 hq
      have hQ0 : 0 < Q := by linarith
      have hlogQ : (1 + Real.log Q) ^ 2 ≤ Kp * Q ^ (ε / 2) := by
        have h1 := hpoly Q hQ1
        have h2 : (2 + Real.log Q) ^ (2 : ℝ) = (2 + Real.log Q) ^ 2 := by
          rw [← Real.rpow_natCast]; norm_num
        rw [h2] at h1
        have h3 := Real.log_nonneg hQ1
        exact (pow_le_pow_left₀ (by linarith) (by linarith) 2).trans h1
      have hQpow : Q ^ (16 * (1 - β1)) ≤ Q ^ (ε / 2) :=
        Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)
      have hn3' : ‖LFunction (charProd χ1 χ) 1‖ ≤ C9 * (Kp * Q ^ (ε / 2)) :=
        hn3.trans (mul_le_mul_of_nonneg_left hlogQ hC90.le)
      have hLχ0 := norm_nonneg (LFunction χ 1)
      have hl10 := hl1.le
      have hQε : 0 ≤ Q ^ (ε / 2) := Real.rpow_nonneg hQ0.le _
      have hstep : 1 - β1 ≤ ‖LFunction χ 1‖ * (C4 * l1 * C9 * Kp * (q1 : ℝ) ^ ε * (q : ℝ) ^ ε) := by
        calc 1 - β1 ≤ C4 * Q ^ (16 * (1 - β1))
              * (‖LFunction χ1 1‖ * ‖LFunction χ 1‖ * ‖LFunction (charProd χ1 χ) 1‖) := h
          _ ≤ C4 * Q ^ (ε / 2) * (l1 * ‖LFunction χ 1‖ * (C9 * (Kp * Q ^ (ε / 2)))) := by
              rw [hn1]; gcongr
          _ = ‖LFunction χ 1‖ * (C4 * l1 * C9 * Kp * (Q ^ (ε / 2) * Q ^ (ε / 2))) := by ring
          _ = ‖LFunction χ 1‖ * (C4 * l1 * C9 * Kp * ((q1 : ℝ) ^ ε * (q : ℝ) ^ ε)) := by
              rw [← Real.rpow_add hQ0, add_halves, hQ, Real.mul_rpow (by linarith) hq0.le]
          _ = ‖LFunction χ 1‖ * (C4 * l1 * C9 * Kp * (q1 : ℝ) ^ ε * (q : ℝ) ^ ε) := by ring
      have hqεpos : 0 < (q : ℝ) ^ ε := Real.rpow_pos_of_pos hq0 _
      have e : (1 - β1) / (C4 * l1 * C9 * Kp * (q1 : ℝ) ^ ε) * (q : ℝ) ^ (-ε)
          = (1 - β1) / (C4 * l1 * C9 * Kp * (q1 : ℝ) ^ ε * (q : ℝ) ^ ε) := by
        rw [Real.rpow_neg hq0.le]; field_simp
      refine (mul_le_mul_of_nonneg_right (min_le_left _ _) hqε.le).trans ?_
      rw [e, div_le_iff₀ (by positivity)]
      exact hstep
