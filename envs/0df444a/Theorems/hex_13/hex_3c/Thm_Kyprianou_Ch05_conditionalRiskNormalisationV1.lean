-- Prove2me | Theorems.hex_13.hex_3c.Thm_Kyprianou_Ch05_conditionalRiskNormalisationV1
-- name    : Kyprianou.Ch05.conditionalRiskNormalisationV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:01:21.835817+00:00
-- url     : https://prove2.me/theorems/133cd429-4634-464d-a3ba-a282e67f5d0c
-- title:
--   Conditional risk law from unnormalised event masses
-- statement:
--   Conditional risk law from unnormalised event masses. Unfold the existing conditional-law definition and substitute the two unnormalised masses.
-- source:
--   Kyprianou (2006), Chapter 5, Exercises 5.2 and 5.4, supporting lemmas.

import Mathlib
import Definitions.hex_42.hex_f5.Def_Kyprianou_Ch05_RiskConditionalPassage
open MeasureTheory Set Kyprianou.Ch05
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.conditionalRiskNormalisationV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (Y : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal) (x : Real) (A B : Set Real)
    (K Ktotal : ENNReal)
    (hNumerator : P {omega : Omega |
      PassageFinite Y death x omega ∧
      passageOvershoot Y death x omega ∈ A ∧
      x - runningSupremumBefore Y
        (passageFiniteTime Y death x omega) omega ∈ B} = K)
    (hDenominator : P {omega : Omega |
      PassageFinite Y death x omega} = Ktotal) :
    conditionalRunningSupremumPair P Y death x A B =
      K.toReal / Ktotal.toReal := by sorry
