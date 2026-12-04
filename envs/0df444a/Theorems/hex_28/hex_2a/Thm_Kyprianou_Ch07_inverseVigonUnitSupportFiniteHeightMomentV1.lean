-- Prove2me | Theorems.hex_28.hex_2a.Thm_Kyprianou_Ch07_inverseVigonUnitSupportFiniteHeightMomentV1
-- name    : Kyprianou.Ch07.inverseVigonUnitSupportFiniteHeightMomentV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T16:22:11.307774+00:00
-- url     : https://prove2.me/theorems/282adc6a-7235-530f-82d8-a02337f8011b
-- title:
--   Inverse Vigon unit support implies finite ladder first moment
-- statement:
--   If the positive Lévy jump tail vanishes above one, the inverse Vigon identity implies the ascending height jump tail vanishes above one and its positive first moment is finite.

import Mathlib
import Theorems.hex_9f.hex_14.Thm_actualNormalizedComplexLaddersYieldVigonTailAndPositiveRenewalBandV1
open MeasureTheory Set Filter Kyprianou.Ch05
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.inverseVigonUnitSupportFiniteHeightMomentV1
    (Pi ν W : Measure ℝ) (η d : ℝ) (φ : ℝ → ℝ)
    (hT : IsKilledLaplaceTriplet η d ν φ)
    (hSupport : Pi (Ioi (1:ℝ)) = 0)
    (hV : ∀ y : ℝ, 0 < y → ν (Ioi y) =
      ∫⁻ z : ℝ in Ici 0, Pi (Ioi (y+z)) ∂W) :
    ν (Ioi 1) = 0 ∧ (∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal x ∂ν) < ⊤ := by sorry
