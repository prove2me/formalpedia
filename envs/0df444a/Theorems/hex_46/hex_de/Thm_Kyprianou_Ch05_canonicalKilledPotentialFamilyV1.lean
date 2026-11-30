-- Prove2me | Theorems.hex_46.hex_de.Thm_Kyprianou_Ch05_canonicalKilledPotentialFamilyV1
-- name    : Kyprianou.Ch05.canonicalKilledPotentialFamilyV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:00:37.404183+00:00
-- url     : https://prove2.me/theorems/46dec1ab-d7b9-4d7b-a148-c51831d16616
-- title:
--   canonicalKilledPotentialFamilyV1
-- statement:
--   Construct the potential as a pushforward of weighted time times probability restricted to survival. The common measurable version agrees with the original process for all times outside one null set.
-- source:
--   Kyprianou (2006), Chapter 5

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Set Filter ProbabilityTheory Topology Kyprianou.Ch05
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.canonicalKilledPotentialFamilyV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal)
    (eta : ℝ) (hKilled : IsKilledSubordinator P Y death eta) :
    ∃ U : ℝ → Measure ℝ, IsKilledPotentialFamily P Y death U := by sorry
