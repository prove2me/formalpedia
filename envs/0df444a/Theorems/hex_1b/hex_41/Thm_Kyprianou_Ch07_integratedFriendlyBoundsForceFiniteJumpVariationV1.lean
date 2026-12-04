-- Prove2me | Theorems.hex_1b.hex_41.Thm_Kyprianou_Ch07_integratedFriendlyBoundsForceFiniteJumpVariationV1
-- name    : Kyprianou.Ch07.integratedFriendlyBoundsForceFiniteJumpVariationV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T08:04:21.644482+00:00
-- url     : https://prove2.me/theorems/1b414f03-a253-5d77-a14d-7668cbf8640b
-- title:
--   Kyprianou.Ch07.integratedFriendlyBoundsForceFiniteJumpVariationV1
-- statement:
--   Automatically extracted helper theorem Kyprianou.Ch07.integratedFriendlyBoundsForceFiniteJumpVariationV1 from oversized parent candidate 306fef6f3189d4c3f59a306f8f221d8f0e7864f321576127cd174d2b3d3e6116.
-- source:
--   candidate-decomposition:3c79284c-68a3-58c0-9ccc-039e7b10432f:306fef6f3189d4c3f59a306f8f221d8f0e7864f321576127cd174d2b3d3e6116

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch07.integratedFriendlyBoundsForceFiniteJumpVariationV1
    (Pi muUp muDown : Measure ℝ) (K : NNReal)
    (hPositive : (∫⁻ t : ℝ in Ioc 0 1, ENNReal.ofReal t ∂Pi) < ⊤)
    (hBounds : ∀ x : ℝ, 0 < x →
        (∫⁻ u : ℝ in Ioi 0, muUp (Ioi (x+u)) * muDown (Ioi u) ∂volume)
          ≤ (∫⁻ t : ℝ in Ioc 0 1, ENNReal.ofReal t ∂Pi) + (K : ENNReal) ∧
        (∫⁻ z : ℝ in Ioo (-1) 0, ENNReal.ofReal (-z-x) ∂Pi)
          ≤ (∫⁻ u : ℝ in Ioi 0, muUp (Ioi u) * muDown (Ioi (x+u)) ∂volume)) :
    (∫⁻ x : ℝ in {x | |x| < 1}, ENNReal.ofReal |x| ∂Pi) < ⊤ := by sorry
