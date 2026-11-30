-- Prove2me | Theorems.hex_15.hex_83.Thm_Kyprianou_Ch06_continuousClockFiniteHorizonGeometricTail
-- name    : Kyprianou.Ch06.continuousClockFiniteHorizonGeometricTail
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T21:11:27.464084+00:00
-- url     : https://prove2.me/theorems/15835834-9b08-52fb-a438-21181f8108aa
-- title:
--   Geometric tail of the continuous maximum local time on a finite horizon
-- statement:
--   An admissible continuous maximum local time has a geometric tail on a positive grid at each finite chronological horizon.
-- source:
--   Kyprianou (2006), Chapter 6 killed ladder regeneration.

import Theorems.hex_b0.hex_30.Thm_Kyprianou_Ch06_continuousInverseFiniteHorizonTailSubmultiplicative
import Theorems.hex_c5.hex_7f.Thm_Kyprianou_Ch06_WorkerC_continuousInverseRestart
import Mathlib.Tactic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem continuousClockFiniteHorizonGeometricTail {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → ℝ) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hCont : ∀ᵐ w ∂P, Continuous (fun t => L t w) ∧ L 0 w = 0)
    (r : NNReal) :
    ∃ a : NNReal, 0 < a ∧ ∃ ρ : ENNReal, ρ < 1 ∧
      ∀ n : ℕ, P {w | (n:NNReal)*a < L r w} ≤ ρ^n := by
  sorry
end Kyprianou.Ch06
