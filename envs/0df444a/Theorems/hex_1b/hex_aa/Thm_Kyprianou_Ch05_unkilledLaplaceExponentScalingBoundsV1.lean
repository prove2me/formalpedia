-- Prove2me | Theorems.hex_1b.hex_aa.Thm_Kyprianou_Ch05_unkilledLaplaceExponentScalingBoundsV1
-- name    : Kyprianou.Ch05.unkilledLaplaceExponentScalingBoundsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T19:03:03.895241+00:00
-- url     : https://prove2.me/theorems/1baa0456-b040-4a25-84e5-338cf375879d
-- title:
--   The unkilled Laplace exponent is monotone and has at most linear scale ratios
-- statement:
--   The unkilled Laplace exponent is monotone and has at most linear scale ratios
-- source:
--   Kyprianou (2006), Exercise 5.7

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.unkilledLaplaceExponentScalingBoundsV1 (d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (h : IsKilledLaplaceTriplet 0 d Pi Phi) :
    MonotoneOn Phi (Ioi 0) ∧
      ∀ a x, 1 ≤ a → 0 < x → Phi (a*x) ≤ a*Phi x := by sorry
