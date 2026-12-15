-- Prove2me | solution 1 for ElliottHalberstam.residueRMS_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:27:13.143749+00:00
-- url     : https://prove2.me/submissions/0007b42c-d0a1-465d-9fb9-f90d7ee2e987

import Mathlib
import Definitions.hex_02.hex_3e.Def_EH_ResidueMeanSquare
import Theorems.hex_9c.hex_33.Thm_ElliottHalberstam_natLog_add_one_le
import Theorems.hex_51.hex_76.Thm_ElliottHalberstam_primitiveWave_error
import Theorems.hex_50.hex_4d.Thm_ElliottHalberstam_smallConductorWave_le
import Theorems.hex_c1.hex_ed.Thm_ElliottHalberstam_character_wave_parseval

section
open Finset ArithmeticFunction

namespace ElliottHalberstam

theorem primSum_nonneg (N d : ℕ) : 0 ≤ primSum N d :=
  sum_nonneg fun _ _ ↦ norm_nonneg _

end ElliottHalberstam
end

section
open Finset
open scoped Classical

namespace ElliottHalberstam

theorem primitiveWave_split (x : ℝ) (D : ℕ) {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) :
    primitiveWave x a = smallConductorWave x D a + largeConductorWave x D a := by
  unfold primitiveWave smallConductorWave largeConductorWave
  symm
  simpa only [not_le] using sum_filter_add_sum_filter_not
    (univ.erase (1 : DirichletCharacter ℂ q)) (fun χ ↦ χ.conductor ≤ D)
    (fun χ ↦ (starRingEnd ℂ) (χ a) * psiChar x χ.primitiveCharacter)

end ElliottHalberstam
end

section
open Finset ArithmeticFunction
open scoped Classical

namespace ElliottHalberstam

theorem characterDiagonal_nonneg (x : ℝ) (D q : ℕ) : 0 ≤ characterDiagonal x D q := by
  unfold characterDiagonal
  split
  · exact le_rfl
  · exact sum_nonneg fun _ _ ↦ sq_nonneg _

theorem diagonalRoot_nonneg (x : ℝ) (D q : ℕ) : 0 ≤ diagonalRoot x D q :=
  div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)

end ElliottHalberstam
end

section
open Finset
open scoped Classical

namespace ElliottHalberstam

theorem largeConductor_parseval (x : ℝ) (D : ℕ) {q : ℕ} [NeZero q] :
    ∑ a : (ZMod q)ˣ, ‖largeConductorWave x D a‖ ^ 2 =
      q.totient * characterDiagonal x D q := by
  rw [characterDiagonal, dif_neg (NeZero.ne q)]
  exact character_wave_parseval _ (fun χ ↦ psiChar x χ.primitiveCharacter)

theorem induction_cost_le {x : ℝ} (hx : 2 < x) {q : ℕ} [NeZero q] (hq : (q : ℝ) ≤ x) :
    (q.primeFactors.card : ℝ) * Real.log (⌊x⌋₊ : ℝ) ≤ 3 * Real.log x ^ 2 := by
  have hf : 0 < ⌊x⌋₊ := Nat.floor_pos.mpr (by linarith)
  have hp : q.primeFactors.card ≤ Nat.log 2 q := by
    refine Nat.le_log_of_pow_le (by norm_num) ?_
    calc 2 ^ #q.primeFactors ≤ ∏ p ∈ q.primeFactors, p :=
          pow_card_le_prod _ _ _ fun p h ↦ (Nat.prime_of_mem_primeFactors h).two_le
      _ ≤ q := Nat.le_of_dvd (NeZero.pos q) (Nat.prod_primeFactors_dvd q)
  have hd : (q.primeFactors.card : ℝ) ≤ 3 * Real.log x :=
    le_trans (Nat.cast_le.mpr (hp.trans (Nat.le_succ _))) (natLog_add_one_le hx hq)
  rw [sq, ← mul_assoc]
  exact mul_le_mul hd (Real.log_le_log (by positivity) (Nat.floor_le (by linarith)))
    (Real.log_natCast_nonneg _) ((Nat.cast_nonneg _).trans hd)

theorem smallConductorMass_nonneg (x : ℝ) (D q : ℕ) : 0 ≤ smallConductorMass x D q := by
  unfold smallConductorMass
  refine mul_nonneg (by positivity) (sum_nonneg fun d _ ↦ ?_)
  split
  · exact primSum_nonneg _ _
  · exact le_rfl

end ElliottHalberstam
end

open Finset
open scoped Classical
open ElliottHalberstam
theorem solution {x : ℝ} (hx : 2 < x) (D : ℕ) {q : ℕ} [NeZero q] (hq : (q : ℝ) ≤ x) :
    residueRMS x q ≤ 2 * (diagonalRoot x D q +
      (smallConductorMass x D q + 3 * Real.log x ^ 2)) := by
  let t := smallConductorMass x D q + 3 * Real.log x ^ 2
  let w := fun a : (ZMod q)ˣ ↦ ‖largeConductorWave x D a‖ / (q.totient : ℝ)
  let e := fun a : (ZMod q)ˣ ↦ psiMod x q a - Chebyshev.psi x / (q.totient : ℝ)
  have hp : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 (NeZero.pos q)
  have ht : 0 ≤ t := add_nonneg (smallConductorMass_nonneg _ _ _) (by positivity)
  have hb (a : (ZMod q)ˣ) : |e a| ≤ w a + t := by
    have hu := (abs_sub_le_iff.mp ((primitiveWave_error x a).trans (induction_cost_le hx hq))).1
    rw [primitiveWave_split x D a] at hu
    have hv := div_le_div_of_nonneg_right
      (norm_add_le (smallConductorWave x D a) (largeConductorWave x D a)) hp.le
    rw [add_div] at hv
    unfold e w t
    linarith only [hu, hv, smallConductorWave_le x D a]
  have hw : (∑ a : (ZMod q)ˣ, w a ^ 2) / (q.totient : ℝ) = diagonalRoot x D q ^ 2 := by
    unfold w diagonalRoot
    simp_rw [div_pow]
    rw [← sum_div, largeConductor_parseval, Real.sq_sqrt (characterDiagonal_nonneg _ _ _)]
    field_simp
  have hs : ∑ a : (ZMod q)ˣ, e a ^ 2 ≤
      ∑ a : (ZMod q)ˣ, (2 * w a ^ 2 + 2 * t ^ 2) := by
    refine sum_le_sum fun a _ ↦ ?_
    have h := pow_le_pow_left₀ (abs_nonneg _) (hb a) 2
    rw [sq_abs] at h
    nlinarith only [h, sq_nonneg (w a - t)]
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, ZMod.card_units_eq_totient,
    nsmul_eq_mul] at hs
  have hr := diagonalRoot_nonneg x D q
  rw [residueRMS, dif_neg (NeZero.ne q)]
  change √((∑ a, e a ^ 2) / (q.totient : ℝ)) ≤ 2 * (diagonalRoot x D q + t)
  refine (Real.sqrt_le_left (by positivity)).mpr ?_
  refine (div_le_div_of_nonneg_right hs hp.le).trans ?_
  rw [add_div, mul_div_assoc, hw, mul_div_cancel_left₀ _ hp.ne']
  nlinarith [mul_nonneg hr ht, sq_nonneg (diagonalRoot x D q), sq_nonneg t]
