-- Prove2me | solution 1 for ElliottHalberstam.sum_abs_EPsi_sub_ETheta_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:23:10.289197+00:00
-- url     : https://prove2.me/submissions/c782d65c-e7c8-4908-8890-6e49f91b3025

import Mathlib
import Definitions.hex_c3.hex_af.Def_EH_ThetaForm
import Theorems.hex_95.hex_17.Thm_ElliottHalberstam_sum_inv_totient_le
import Theorems.hex_2d.hex_ae.Thm_ElliottHalberstam_sum_psiMod_sub_thetaMod_le
import Theorems.hex_79.hex_d7.Thm_ElliottHalberstam_exists_abs_EPsi_sub_ETheta_le

open Finset Real ArithmeticFunction
open ElliottHalberstam
theorem solution {x : ℝ} (hx : 1 ≤ x) (Q : ℕ) {T : ℝ} (hT : 0 < T) :
    ∑ q ∈ Icc 1 Q, |EPsi x q - ETheta x q| ≤
      2 * (2 + Real.log x) ^ 2 * (Q * (T + 1) + 8 * x * (2 + Real.log x) ^ 2 / T) +
        2 * √x * Real.log x * (((Nat.log 2 Q : ℝ) + 1) * (1 + Real.log Q)) := by
  have hex : ∀ q : ℕ, ∃ a : ZMod q, 1 ≤ q → |EPsi x q - ETheta x q| ≤
      (psiMod x q a - thetaMod x q a) +
        (Chebyshev.psi x - Chebyshev.theta x) / (q.totient : ℝ) := by
    intro q
    by_cases hq : 1 ≤ q
    · obtain ⟨a, ha⟩ := exists_abs_EPsi_sub_ETheta_le x hq
      exact ⟨a, fun _ ↦ ha⟩
    · exact ⟨0, fun h ↦ absurd h hq⟩
  choose a ha using hex
  have hψθ : 0 ≤ Chebyshev.psi x - Chebyshev.theta x := sub_nonneg.2 (Chebyshev.theta_le_psi x)
  calc ∑ q ∈ Icc 1 Q, |EPsi x q - ETheta x q|
      ≤ ∑ q ∈ Icc 1 Q, ((psiMod x q (a q) - thetaMod x q (a q)) +
          (Chebyshev.psi x - Chebyshev.theta x) * ((q.totient : ℝ))⁻¹) :=
        sum_le_sum fun q hq ↦ by
          rw [← div_eq_mul_inv]; exact ha q (mem_Icc.1 hq).1
    _ = ∑ q ∈ Icc 1 Q, (psiMod x q (a q) - thetaMod x q (a q)) +
          (Chebyshev.psi x - Chebyshev.theta x) * ∑ q ∈ Icc 1 Q, ((q.totient : ℝ))⁻¹ := by
        rw [sum_add_distrib, mul_sum]
    _ ≤ _ := by
        refine add_le_add (sum_psiMod_sub_thetaMod_le hx Q a hT) ?_
        exact mul_le_mul (Chebyshev.psi_sub_theta_le hx) (sum_inv_totient_le Q)
          (sum_nonneg fun _ _ ↦ by positivity)
          (by have := Real.log_nonneg hx; positivity)
