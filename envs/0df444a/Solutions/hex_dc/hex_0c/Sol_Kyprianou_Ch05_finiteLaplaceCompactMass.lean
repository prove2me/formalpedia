-- Prove2me | solution 1 for Kyprianou.Ch05.finiteLaplaceCompactMass
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T15:54:18.84893+00:00
-- url     : https://prove2.me/submissions/761dc130-c28e-4a0b-9dde-c38a241688b5

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
open MeasureTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch05
set_option autoImplicit false
/-- A finite transform controls the mass on each compact interval. -/
theorem solution (U : Measure Real) (s : Real) (hs : 0 < s)
    (hLap : positiveLaplace U s < ⊤) :
    ∀ a : Real, U (Icc 0 a) < ⊤ := by
  intro a
  let k := ENNReal.ofReal (Real.exp (-s * a))
  have hk : k ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _)
  have hb : k * U (Icc 0 a) ≤ positiveLaplace U s := by
    calc
      k * U (Icc 0 a) =
          ∫⁻ z, (Icc 0 a).indicator (fun _ : Real => k) z ∂U := by
            rw [lintegral_indicator measurableSet_Icc, lintegral_const]
            simp
      _ ≤ positiveLaplace U s := by
        apply lintegral_mono
        intro z
        by_cases hz : z ∈ Icc 0 a
        · rw [indicator_of_mem hz]
          apply ENNReal.ofReal_le_ofReal
          apply Real.exp_le_exp.mpr
          nlinarith [hz.2]
        · simp [indicator_of_notMem hz]
  by_contra! h
  have htop : U (Icc 0 a) = ⊤ := top_unique h
  rw [htop, ENNReal.mul_top hk] at hb
  exact (not_lt_of_ge hb) hLap
