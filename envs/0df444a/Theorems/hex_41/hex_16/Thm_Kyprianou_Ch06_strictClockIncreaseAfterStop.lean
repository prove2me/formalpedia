-- Prove2me | Theorems.hex_41.hex_16.Thm_Kyprianou_Ch06_strictClockIncreaseAfterStop
-- name    : Kyprianou.Ch06.strictClockIncreaseAfterStop
-- status  : Open
-- author  : @WillR
-- created : 2026-11-29T20:59:41.649226+00:00
-- url     : https://prove2.me/theorems/4116c935-b3ab-5062-a2ea-bc2ccdf7af64
-- title:
--   Rational clock observation constructs exact delayed inverse stopping time
-- statement:
--   In a right-continuous filtration an adapted clock determines an exact stopping time from pairs of strictly later rational observations with increasing clock values. On continuous monotone paths it agrees with the strict inverse at the observed clock value, without requiring completeness.
-- source:
--   Kyprianou (2006), Chapter 6 killed ladder regeneration.

import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Theorems.hex_b7.hex_61.Thm_AvramDividend_Classical_avram_p4_f15_continuousWithin_positive_rational_witness
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Mathlib.Tactic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem strictClockIncreaseAfterStop {Omega : Type} [MeasurableSpace Omega]
    (F : NNReal → MeasurableSpace Omega)
    (hF : IsFiltration F) (hR : IsRightContinuousFiltration F)
    (L : NNReal → Omega → NNReal)
    (hL : ∀ t, @Measurable Omega NNReal (F t) inferInstance (L t))
    (A : Omega → WithTop NNReal) (hA : IsStopTime F A) :
    let T : Omega → WithTop NNReal := fun w =>
      sInf {x : WithTop NNReal | ∃ q : ℚ≥0, x = ((q:NNReal):WithTop NNReal) ∧
        ∃ p : ℚ≥0, A w < ((p:NNReal):WithTop NNReal) ∧
          (p:NNReal) < (q:NNReal) ∧ L (p:NNReal) w < L (q:NNReal) w}
    IsStopTime F T ∧ ∀ (w : Omega) (a : NNReal), A w = (a:WithTop NNReal) →
      Monotone (fun t => L t w) → Continuous (fun t => L t w) →
      T w = inverseLocalTime L (L a w) w := by
  sorry
end Kyprianou.Ch06
