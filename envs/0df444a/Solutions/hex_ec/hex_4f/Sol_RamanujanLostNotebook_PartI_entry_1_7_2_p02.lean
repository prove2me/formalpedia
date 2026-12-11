-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_1_7_2_p02
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-11T15:41:54.280034+00:00
-- url     : https://prove2.me/submissions/26112283-0656-49fe-b951-b56416108d5c

import Definitions.hex_0e.hex_f7.Def_RamanujanLostNotebook_PartI_ch01_ch1QuadraticProduct
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi
import Definitions.hex_1b.hex_27.Def_RNotes_P2M_PartI_entry_1_7_2_p01_aux
import Definitions.hex_0a.hex_af.Def_RNotes_P2M_PartI_entry_1_3_1_p02_aux
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_1_7_2_p02`

Title: Golden-ratio product refinement 2.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Entry 1.7.2, p. 30, eq. (ii).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
open RNotes

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    Multipliable (fun n : ℕ => (1 + (-(((1 - Real.sqrt 5) / 2 : ℝ) : ℂ)) * q ^ (2 + 2 * n) + q ^ (2 * (2 + 2 * n)))) ∧
    (Multipliable (fun n : ℕ => (1 + (((1 + Real.sqrt 5) / 2 : ℝ) : ℂ) * q ^ (1 + 2 * n) + q ^ (2 * (1 + 2 * n)))) ∧
    (((thetaPhi (q)) - (((Real.sqrt 5 : ℝ) : ℂ) * (thetaPhi ((q ^ 5))))) = (((1 - ((Real.sqrt 5 : ℝ) : ℂ)) * (eulerF ((q ^ 2)))) / ((ch1QuadraticProduct (q) ((-(((1 - Real.sqrt 5) / 2 : ℝ) : ℂ))) (2) (2)) * (ch1QuadraticProduct (q) ((((1 + Real.sqrt 5) / 2 : ℝ) : ℂ)) (2) (1)))))) := by
  have hq2 : ‖q‖ ^ 2 < 1 := by
    nlinarith [norm_nonneg q, hq]
  have hg : Summable (fun n : ℕ => ‖q‖ ^ (1 + 2 * n)) := by
    have hbase : Summable (fun n : ℕ => (‖q‖ ^ 2) ^ n) :=
      summable_geometric_of_lt_one (sq_nonneg _) hq2
    refine (hbase.mul_left ‖q‖).congr (fun n => ?_)
    rw [← pow_mul]
    nth_rewrite 1 [← pow_one ‖q‖]
    rw [← pow_add]
  have hmult1 : Multipliable (fun n : ℕ =>
      (1 + (-(((1 - Real.sqrt 5) / 2 : ℝ) : ℂ)) * q ^ (2 + 2 * n) + q ^ (2 * (2 + 2 * n)))) := by
    have hs : Summable (fun n : ℕ =>
        ‖(-(((1 - Real.sqrt 5) / 2 : ℝ) : ℂ)) * q ^ (2 + 2 * n) + q ^ (2 * (2 + 2 * n))‖) := by
      refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
        (hg.mul_left (‖(-(((1 - Real.sqrt 5) / 2 : ℝ) : ℂ))‖ + 1))
      have hp : ‖q‖ ^ (2 * (2 + 2 * n)) ≤ ‖q‖ ^ (1 + 2 * n) :=
        pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
      have hp2 : ‖q‖ ^ (2 + 2 * n) ≤ ‖q‖ ^ (1 + 2 * n) :=
        pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
      calc
        ‖(-(((1 - Real.sqrt 5) / 2 : ℝ) : ℂ)) * q ^ (2 + 2 * n) + q ^ (2 * (2 + 2 * n))‖
            ≤ ‖(-(((1 - Real.sqrt 5) / 2 : ℝ) : ℂ)) * q ^ (2 + 2 * n)‖ +
                ‖q ^ (2 * (2 + 2 * n))‖ := norm_add_le _ _
        _ = ‖(-(((1 - Real.sqrt 5) / 2 : ℝ) : ℂ))‖ * ‖q‖ ^ (2 + 2 * n) +
              ‖q‖ ^ (2 * (2 + 2 * n)) := by rw [norm_mul, norm_pow, norm_pow]
        _ ≤ ‖(-(((1 - Real.sqrt 5) / 2 : ℝ) : ℂ))‖ * ‖q‖ ^ (1 + 2 * n) +
              ‖q‖ ^ (1 + 2 * n) :=
            add_le_add (mul_le_mul_of_nonneg_left hp2 (norm_nonneg _)) hp
        _ = (‖(-(((1 - Real.sqrt 5) / 2 : ℝ) : ℂ))‖ + 1) * ‖q‖ ^ (1 + 2 * n) := by ring
    refine (multipliable_one_add_of_summable hs).congr (fun n => ?_)
    ring
  have hmult2 : Multipliable (fun n : ℕ =>
      (1 + (((1 + Real.sqrt 5) / 2 : ℝ) : ℂ) * q ^ (1 + 2 * n) + q ^ (2 * (1 + 2 * n)))) := by
    have hs : Summable (fun n : ℕ =>
        ‖(((1 + Real.sqrt 5) / 2 : ℝ) : ℂ) * q ^ (1 + 2 * n) + q ^ (2 * (1 + 2 * n))‖) := by
      refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
        (hg.mul_left (‖(((1 + Real.sqrt 5) / 2 : ℝ) : ℂ)‖ + 1))
      have hp : ‖q‖ ^ (2 * (1 + 2 * n)) ≤ ‖q‖ ^ (1 + 2 * n) :=
        pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
      calc
        ‖(((1 + Real.sqrt 5) / 2 : ℝ) : ℂ) * q ^ (1 + 2 * n) + q ^ (2 * (1 + 2 * n))‖
            ≤ ‖(((1 + Real.sqrt 5) / 2 : ℝ) : ℂ) * q ^ (1 + 2 * n)‖ +
                ‖q ^ (2 * (1 + 2 * n))‖ := norm_add_le _ _
        _ = ‖(((1 + Real.sqrt 5) / 2 : ℝ) : ℂ)‖ * ‖q‖ ^ (1 + 2 * n) +
              ‖q‖ ^ (2 * (1 + 2 * n)) := by rw [norm_mul, norm_pow, norm_pow]
        _ ≤ ‖(((1 + Real.sqrt 5) / 2 : ℝ) : ℂ)‖ * ‖q‖ ^ (1 + 2 * n) +
              ‖q‖ ^ (1 + 2 * n) := by linarith [hp]
        _ = (‖(((1 + Real.sqrt 5) / 2 : ℝ) : ℂ)‖ + 1) * ‖q‖ ^ (1 + 2 * n) := by ring
    refine (multipliable_one_add_of_summable hs).congr (fun n => ?_)
    ring
  refine ⟨hmult1, hmult2, ?_⟩
  rcases eq_or_ne q 0 with rfl | hq0
  · rw [show (↑((1 - Real.sqrt 5) / 2) : ℂ) = alpha from rfl,
        show (↑((1 + Real.sqrt 5) / 2) : ℂ) = beta from rfl]
    have hthetaPhi0 : thetaPhi 0 = 1 := by
      rw [p71_thetaPhi_eq, p71_theta_zero_zero]
    have hQ1 : ch1QuadraticProduct 0 (-alpha) 2 2 = 1 := by
      rw [ch1QuadraticProduct]
      have hfun : (fun k : ℕ => 1 + (-alpha) * 0 ^ (2 + 2 * k) + 0 ^ (2 * (2 + 2 * k))) =
          fun _ : ℕ => (1 : ℂ) := by
        funext k
        have h1 : (0 : ℂ) ^ (2 + 2 * k) = 0 := zero_pow (by omega)
        have h2 : (0 : ℂ) ^ (2 * (2 + 2 * k)) = 0 := zero_pow (by omega)
        rw [h1, h2]; ring
      rw [hfun]; simp
    have hQ2 : ch1QuadraticProduct 0 beta 2 1 = 1 := by
      rw [ch1QuadraticProduct]
      have hfun : (fun k : ℕ => 1 + beta * 0 ^ (1 + 2 * k) + 0 ^ (2 * (1 + 2 * k))) =
          fun _ : ℕ => (1 : ℂ) := by
        funext k
        have h1 : (0 : ℂ) ^ (1 + 2 * k) = 0 := zero_pow (by omega)
        have h2 : (0 : ℂ) ^ (2 * (1 + 2 * k)) = 0 := zero_pow (by omega)
        rw [h1, h2]; ring
      rw [hfun]; simp
    have h05 : (0 : ℂ) ^ 5 = 0 := by norm_num
    have h02 : (0 : ℂ) ^ 2 = 0 := by norm_num
    rw [h05, h02, hthetaPhi0, hQ1, hQ2, p71_eulerF_zero]
    norm_num
  · rw [show (↑((1 - Real.sqrt 5) / 2) : ℂ) = alpha from rfl,
        show (↑((1 + Real.sqrt 5) / 2) : ℂ) = beta from rfl]
    have hq2' : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact hq2
    have hD1 : ch1QuadraticProduct q (-alpha) 2 2 * ch1QuadraticProduct q beta 2 1 =
        D1q q (zeta^2) := by
      rw [Qan2_eq_step2 q hq2', Qb1_eq_step2 q hq2']
      unfold D1q
      rw [show (zeta^2)^4 = zeta^3 by
            rw [show (zeta^2)^4 = zeta^8 by ring,
              show zeta^8 = zeta^5 * zeta^3 by ring, zeta_primitive.pow_eq_one, one_mul],
          show (zeta^2)^3 = zeta by
            rw [show (zeta^2)^3 = zeta^6 by ring,
              show zeta^6 = zeta^5 * zeta by ring, zeta_primitive.pow_eq_one, one_mul],
          show (zeta^2)^2 = zeta^4 by ring]
      ring
    have hD0 : D1q q (zeta^2) ≠ 0 := by
      have hzeta_norm : ‖zeta‖ = 1 := by rw [zeta, Complex.norm_exp]; simp
      have hzeta2_norm : ‖zeta^2‖ = 1 := by rw [norm_pow, hzeta_norm]; norm_num
      have h1 : ‖zeta^2 * q‖ < 1 := by
        rw [norm_mul, hzeta2_norm, one_mul]; exact hq
      have h2 : ‖(zeta^2)^4 * q‖ < 1 := by
        rw [norm_mul, norm_pow, hzeta2_norm, one_pow, one_mul]; exact hq
      have h3 : ‖-((zeta^2)^2 * q^2)‖ < 1 := by
        rw [norm_neg, norm_mul, norm_pow, hzeta2_norm, one_pow, one_mul]; exact hq2'
      have h4 : ‖-((zeta^2)^3 * q^2)‖ < 1 := by
        rw [norm_neg, norm_mul, norm_pow, hzeta2_norm, one_pow, one_mul]; exact hq2'
      unfold D1q
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero
        (qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ h1 hq2')
        (qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ h2 hq2'))
        (qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ h3 hq2'))
        (qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ h4 hq2')
    have htheta1 : thetaPhi q = Phi172 q := by rw [p71_thetaPhi_eq, Phi172]
    have htheta5 : thetaPhi (q ^ 5) = Phi5172 q := by rw [p71_thetaPhi_eq, Phi5172]
    have heuler : eulerF (q ^ 2) = E2q q := by
      rw [eulerF_eq_eulerFunction, E2q, RNotes.eulerFunction]
    rw [htheta1, htheta5, heuler, hD1]
    rw [eq_div_iff hD0]
    simpa using p02_core q hq hq0
