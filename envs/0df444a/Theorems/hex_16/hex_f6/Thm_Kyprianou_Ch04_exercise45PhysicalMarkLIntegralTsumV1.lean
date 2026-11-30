-- Prove2me | Theorems.hex_16.hex_f6.Thm_Kyprianou_Ch04_exercise45PhysicalMarkLIntegralTsumV1
-- name    : Kyprianou.Ch04.exercise45PhysicalMarkLIntegralTsumV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T07:15:48.161529+00:00
-- url     : https://prove2.me/theorems/16f6d976-97ca-4218-9503-aaf2adfc527f
-- title:
--   Physical jump measure nonnegative integrals are marked sums over jump times
-- statement:
--   A nonnegative Borel function integrated over a physical time-mark window equals its sum over the actual positive jump times in that window.
-- source:
--   Kyprianou Exercise 4.5

import Mathlib
import Definitions.hex_32.hex_aa.Def_Kyprianou_Ch04_Exercise4_5CertificationV3
open MeasureTheory Filter Set
open scoped NNReal ENNReal Classical
set_option autoImplicit false

/-- A physical jump-window nonnegative integral is a marked sum over times. -/
theorem Kyprianou.Ch04.exercise45PhysicalMarkLIntegralTsumV1 {Ω : Type} (X L : NNReal → Ω → ℝ) (w : Ω)
    (hX : Measurable (fun t => X t w)) (hL : Measurable (fun t => L t w))
    (T : NNReal) (B : Set ℝ) (hB : MeasurableSet B) (h0 : 0 ∉ B)
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ z in Icc (0 : ℝ) (T : ℝ) ×ˢ B, g z.2 ∂(Kyprianou.Ch04.pathJumpMeasure X L w)) =
      ∑' s : Ioc (0 : NNReal) T, if X s w - L s w ∈ B then g (X s w - L s w) else 0 := by
  sorry
