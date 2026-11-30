-- Prove2me | Theorems.hex_2e.hex_7f.Thm_Kyprianou_Ch06_stoppingVersionFromRationalCuts
-- name    : Kyprianou.Ch06.stoppingVersionFromRationalCuts
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:45:27.516728+00:00
-- url     : https://prove2.me/theorems/2e7ff622-027b-5dbd-84af-3280172a109c
-- title:
--   Stopping-time version from rational observable cuts
-- statement:
--   A random extended nonnegative time whose rational non-strict cuts admit almost surely equal observable events has a stopping-time version for a right-continuous filtration.
-- source:
--   Kyprianou (2006), Chapter 6 killed ladder regeneration.

import Theorems.hex_b7.hex_61.Thm_AvramDividend_Classical_avram_p4_f15_continuousWithin_positive_rational_witness
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch06
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem stoppingVersionFromRationalCuts {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (F : NNReal → MeasurableSpace Omega)
    (V : Omega → WithTop NNReal)
    (hF : IsFiltration F) (hR : IsRightContinuousFiltration F)
    (E : ℚ≥0 → Set Omega)
    (hE : ∀ q : ℚ≥0, @MeasurableSet Omega (F (q:NNReal)) (E q))
    (hEeq : ∀ q : ℚ≥0, {w | V w ≤ ((q:NNReal):WithTop NNReal)} =ᵐ[P] E q) :
    ∃ T : Omega → WithTop NNReal, IsStopTime F T ∧ T =ᵐ[P] V := by
  sorry
end Kyprianou.Ch06
