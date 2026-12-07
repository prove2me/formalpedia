-- Prove2me | solution 1 for ShortPathDequant.section_3_1_flip_rate_bound
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-07T15:08:59.758488+00:00
-- url     : https://prove2.me/submissions/6208de47-d223-4784-9299-d97772844602

import Mathlib
import Definitions.hex_dc.hex_01.Def_ShortPathDequant_Basic
import Definitions.hex_c5.hex_0b.Def_ShortPathDequant_Framework
import Definitions.hex_f3.hex_24.Def_ShortPathDequant_Homog

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

open ShortPathDequant in
theorem solution (k : ℕ) (hk : 1 ≤ k) (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1) :
    η / (2 * k) ≤ qEta k η := by
  unfold qEta
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hb : η / k ≤ η := div_le_self hη0.le hk1
  have hnn : 0 ≤ 1 - η / k := by linarith
  -- Bernoulli: 1 - η ≤ (1 - η/k)^k
  have hber : 1 - η ≤ (1 - η / k) ^ k := by
    have h := one_add_mul_le_pow (a := -(η / k)) (by linarith) k
    have : (k : ℝ) * -(η / k) = -η := by field_simp
    rw [this] at h
    simpa [sub_eq_add_neg] using h
  have hroot : (1 - η) ^ ((1 : ℝ) / k) ≤ 1 - η / k := by
    calc (1 - η) ^ ((1 : ℝ) / k) ≤ ((1 - η / k) ^ k) ^ ((1 : ℝ) / k) :=
          Real.rpow_le_rpow (by linarith) hber (by positivity)
      _ = 1 - η / k := by
          rw [one_div]; exact Real.pow_rpow_inv_natCast hnn (by omega)
  have : η / (2 * k) = (η / k) / 2 := by field_simp
  rw [this]
  linarith
