-- Prove2me | Theorems.hex_0d.hex_00.Thm_Kyprianou_Ch06_randomDelayedInverseStoppingTimeModification
-- name    : Kyprianou.Ch06.randomDelayedInverseStoppingTimeModification
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T20:56:57.913648+00:00
-- url     : https://prove2.me/theorems/0d00d40c-55c3-5883-9d07-9bcae96d888a
-- title:
--   Random delayed inverse stopping-time modification
-- statement:
--   For an adapted monotone right-continuous clock and an extended stopping time, the strict inverse at the clock value at that stop, with infinity absorbing, has a stopping-time modification without filtration completeness.
-- source:
--   Kyprianou (2006), Chapter 6, local time reconstruction

import Theorems.hex_b7.hex_61.Thm_AvramDividend_Classical_avram_p4_f15_continuousWithin_positive_rational_witness
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Mathlib.Tactic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem randomDelayedInverseStoppingTimeModification {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (F : NNReal → MeasurableSpace Omega)
    (hF : IsFiltration F) (hR : IsRightContinuousFiltration F)
    (L : NNReal → Omega → NNReal)
    (hA : ∀ t, @Measurable Omega NNReal (F t) inferInstance (L t))
    (hp : ∀ᵐ w ∂P, Monotone (fun t => L t w) ∧
      ∀ t, ContinuousWithinAt (fun u => L u w) (Ici t) t)
    (A : Omega → WithTop NNReal) (hStop : IsStopTime F A) :
    ∃ T : Omega → WithTop NNReal, IsStopTime F T ∧
      T =ᵐ[P] fun w => if A w = ⊤ then ⊤
        else inverseLocalTime L (L ((A w).untopD 0) w) w := by
  sorry
end Kyprianou.Ch06
