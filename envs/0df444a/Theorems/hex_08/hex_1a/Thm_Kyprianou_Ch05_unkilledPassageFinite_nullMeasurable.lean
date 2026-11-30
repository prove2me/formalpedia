-- Prove2me | Theorems.hex_08.hex_1a.Thm_Kyprianou_Ch05_unkilledPassageFinite_nullMeasurable
-- name    : Kyprianou.Ch05.unkilledPassageFinite_nullMeasurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-26T16:18:32.345688+00:00
-- url     : https://prove2.me/theorems/081a0a60-e3d6-5ac9-b083-579c464f1ac6
-- title:
--   Finite passage is null measurable under the original measure
-- statement:
--   Finite passage agrees almost everywhere with a countable union of integer-time crossing events, which are null measurable.
-- source:
--   Kyprianou (2006), Exercise 5.5(i); occupation shift and zero prefactor.

import Definitions.hex_19.hex_f7.Def_Kyprianou_Ch05_ExponentialPassageMoments
import Mathlib
import Definitions.hex_dc.hex_ff.Def_Kyprianou_Ch05_CompleteStrictPassageMarkovLaw
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05
open Classical

theorem Kyprianou.Ch05.unkilledPassageFinite_nullMeasurable
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (hKilled : IsKilledSubordinator P Y death 0) (x : Real) :
    NullMeasurableSet {w : Omega | PassageFinite Y death x w} P := by
  sorry
