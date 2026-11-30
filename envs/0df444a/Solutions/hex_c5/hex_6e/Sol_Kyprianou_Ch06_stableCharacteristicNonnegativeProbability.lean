-- Prove2me | solution 1 for Kyprianou.Ch06.stableCharacteristicNonnegativeProbability
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T00:01:59.976498+00:00
-- url     : https://prove2.me/submissions/0e4f74c4-80e0-4f64-bb47-7f800a6b75fa

import Theorems.hex_89.hex_7f.Thm_Kyprianou_Ch06_closedPositiveProbabilityFromCharFunSignIntegral
import Theorems.hex_0d.hex_c4.Thm_Kyprianou_Ch06_stableCharacteristicSineIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06
theorem solution
    (Q : Measure ℝ) [IsProbabilityMeasure Q] (alpha : ℝ)
    (hAlpha : 1 < alpha ∧ alpha < 2)
    (hChar : ∀ u : ℝ, charFun Q u =
      Complex.exp (((u : ℂ) * Complex.I) ^ (alpha : ℂ))) :
    Q (Set.Ici (0 : ℝ)) = ENNReal.ofReal (1 / alpha) := by
  have hfun := funext hChar
  obtain ⟨hd,hi,hv⟩ := stableCharacteristicSineIntegral alpha hAlpha
  have hdec : Tendsto (charFun Q) atTop (nhds 0) := by rw [hfun]; exact hd
  have hint : IntegrableOn (fun t : ℝ => (charFun Q t).im / t) (Ioi 0) := by rw [hfun]; exact hi
  rw [closedPositiveProbabilityFromCharFunSignIntegral Q hdec hint]
  rw [hfun,hv]
  congr 1
  have ha : alpha ≠ 0 := by linarith [hAlpha.1]
  field_simp [Real.pi_ne_zero,ha]
  <;> ring
