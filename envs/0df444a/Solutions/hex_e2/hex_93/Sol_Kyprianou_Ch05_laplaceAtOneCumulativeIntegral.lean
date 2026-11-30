-- Prove2me | solution 1 for Kyprianou.Ch05.laplaceAtOneCumulativeIntegral
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T17:29:27.829685+00:00
-- url     : https://prove2.me/submissions/121128d1-1860-4a20-a904-43955e7dc45b

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Theorems.hex_9c.hex_3c.Thm_Kyprianou_Ch05_cumulativeIicEqSupported
import Theorems.hex_c6.hex_35.Thm_Kyprianou_Ch05_cumulativeLocallyFiniteSigmaFinite
import Theorems.hex_60.hex_27.Thm_AvramDividend_Classical_positiveLaplace_cumulative_measure
open MeasureTheory Filter Set
open scoped ENNReal
open Kyprianou.Ch05
set_option autoImplicit false

/-- Reuse Tonelli at rate one and convert the finite integral to a real value. -/
theorem solution (U : Measure Real) (hs : U (Iio 0) = 0)
    (hf : ∀ x : Real, U (Icc 0 x) < ⊤)
    (hi : IntegrableOn (fun y : Real => Real.exp (-y)*(U (Icc 0 y)).toReal) (Ioi 0)) :
    positiveLaplace U 1 ≠ ⊤ ∧
    (positiveLaplace U 1).toReal = ∫ y in Ioi (0 : Real),
      Real.exp (-y)*(U (Icc 0 y)).toReal := by
  letI : SigmaFinite U := cumulativeLocallyFiniteSigmaFinite U hs hf
  have h := AvramDividend.Classical.positiveLaplace_cumulative_measure U 1 (by norm_num) hs
  simp only [neg_one_mul,one_div,inv_one,ENNReal.ofReal_one,one_mul] at h
  have he : (∫⁻ y : Real in Ioi 0, ENNReal.ofReal (Real.exp (-y)) * U (Iic y)) =
      ∫⁻ y : Real in Ioi 0, ENNReal.ofReal (Real.exp (-y)*(U (Icc 0 y)).toReal) := by
    apply lintegral_congr
    intro y
    rw [cumulativeIicEqSupported U hs,ENNReal.ofReal_mul (Real.exp_nonneg _),
      ENNReal.ofReal_toReal (hf y).ne]
  rw [he] at h
  have hn : ∀ᵐ y : Real ∂volume.restrict (Ioi 0),
      0 ≤ Real.exp (-y)*(U (Icc 0 y)).toReal :=
    ae_of_all _ (fun _ => mul_nonneg (Real.exp_nonneg _) ENNReal.toReal_nonneg)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn] at h
  have hLap : positiveLaplace U 1 =
      ∫⁻ z : Real, ENNReal.ofReal (Real.exp (-z)) ∂U := by
    simp [positiveLaplace]
  rw [← hLap] at h
  rw [← h]
  exact ⟨ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (integral_nonneg_of_ae hn)⟩
