-- Prove2me | Theorems.hex_0e.hex_f3.Thm_Kyprianou_Ch05_unkilledPotentialLocalFiniteV1
-- name    : Kyprianou.Ch05.unkilledPotentialLocalFiniteV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:33:48.756304+00:00
-- url     : https://prove2.me/theorems/0ef3aa61-4f73-4721-9674-24e89019e7cc
-- title:
--   Local finiteness of finite-mean subordinator potential
-- statement:
--   Local finiteness of finite-mean subordinator potential
-- source:
--   Kyprianou (2006), Theorem 5.7

import Mathlib
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch05
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.unkilledPotentialLocalFiniteV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (hKilled : IsKilledSubordinator P Y death 0)
    (U : Real → Measure Real) (hPotential : IsKilledPotentialFamily P Y death U)
    (hFiniteMean : Integrable (Y (1 : NNReal)) P)
    (hPositiveMean : 0 < ∫ w, Y 1 w ∂P) :
    ∀ x : Real, U 0 (Icc 0 x) ≠ ⊤ := by sorry
