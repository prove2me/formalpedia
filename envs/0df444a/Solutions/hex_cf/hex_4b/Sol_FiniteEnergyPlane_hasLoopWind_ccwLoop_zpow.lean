-- Prove2me | solution 1 for FiniteEnergyPlane.hasLoopWind_ccwLoop_zpow
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-29T22:04:51.691487+00:00
-- url     : https://prove2.me/submissions/b9c2d80c-4f86-4b4b-a058-6edd07b7c3e7

import Definitions.hex_10.hex_9f.Def_FiniteEnergyPlane_Winding
import Theorems.hex_89.hex_a9.Thm_FiniteEnergyPlane_hasLoopWind_ccwLoop_pow
import Theorems.hex_ae.hex_2b.Thm_FiniteEnergyPlane_hasLoopWind_conj



namespace FiniteEnergyPlane

open scoped Real

theorem REG_TAN_norm_ccwLoop_one (t : ℝ) : ‖ccwLoop 1 t‖ = 1 := by
  simp only [ccwLoop]
  rw [Complex.ofReal_one, one_mul, Complex.norm_exp_ofReal_mul_I]

theorem hasLoopWind_ccwLoop_zpow_aux (k : ℤ) : HasLoopWind (fun t => ccwLoop 1 t ^ k) k := by
  rcases k with n | n
  · simpa [zpow_natCast] using hasLoopWind_ccwLoop_pow n
  · have h := hasLoopWind_conj (hasLoopWind_ccwLoop_pow (n + 1))
    have hfun : (fun t => starRingEnd ℂ (ccwLoop 1 t ^ (n + 1))) =
        fun t => ccwLoop 1 t ^ (Int.negSucc n) := by
      funext t
      have hn : ‖ccwLoop 1 t ^ (n + 1)‖ = 1 := by rw [norm_pow, REG_TAN_norm_ccwLoop_one, one_pow]
      rw [zpow_negSucc, Complex.inv_def, Complex.normSq_eq_norm_sq, hn]
      simp
    rw [hfun] at h
    simpa [Int.negSucc_eq] using h

end FiniteEnergyPlane

open FiniteEnergyPlane

theorem solution (k : ℤ) : HasLoopWind (fun t => ccwLoop 1 t ^ k) k :=
  hasLoopWind_ccwLoop_zpow_aux k
