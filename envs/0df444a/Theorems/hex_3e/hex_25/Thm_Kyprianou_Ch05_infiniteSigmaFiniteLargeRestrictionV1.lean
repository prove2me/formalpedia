-- Prove2me | Theorems.hex_3e.hex_25.Thm_Kyprianou_Ch05_infiniteSigmaFiniteLargeRestrictionV1
-- name    : Kyprianou.Ch05.infiniteSigmaFiniteLargeRestrictionV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T19:04:35.636261+00:00
-- url     : https://prove2.me/theorems/3e255b7b-cf0c-4b96-80b0-a3ab4f80b0ad
-- title:
--   Infinite sigma-finite measure admits arbitrarily large finite restrictions
-- statement:
--   Use the increasing measurable finite-mass spanning sets and continuity from below.
-- source:
--   Kyprianou (2006), Exercise 5.9; characteristic-function Wiener argument.

import Mathlib
import Definitions.hex_80.hex_55.Def_LeanLevy_Levy_LevyKhintchine
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
open MeasureTheory ProbabilityTheory Filter Set Function Topology
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch05.infiniteSigmaFiniteLargeRestrictionV1
    (ν : Measure ℝ) [SigmaFinite ν]
    (hν : ν univ = ⊤) (M : ℝ≥0∞) (hM : M < ⊤) :
    ∃ s : Set ℝ, MeasurableSet s ∧ M < ν s ∧ ν s < ⊤ := by sorry
