-- Prove2me | Theorems.hex_1a.hex_65.Thm_Kyprianou_Ch06_randomStrictDelayedContactStoppingTime
-- name    : Kyprianou.Ch06.randomStrictDelayedContactStoppingTime
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T20:43:49.82007+00:00
-- url     : https://prove2.me/theorems/1a65cda5-7d84-55e5-be7a-5a0add2d693a
-- title:
--   Strict contact after a random stopping time is a stopping time
-- statement:
--   If first weakly delayed contact times at deterministic levels are stopping times, then the first contact strictly after any stopping time is a stopping time in a right-continuous filtration.
-- source:
--   Kyprianou (2006), Chapter 6 killed ladder regeneration.

import Theorems.hex_b7.hex_61.Thm_AvramDividend_Classical_avram_p4_f15_continuousWithin_positive_rational_witness
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Mathlib.Tactic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem randomStrictDelayedContactStoppingTime {Omega : Type} [MeasurableSpace Omega]
    (F : NNReal → MeasurableSpace Omega)
    (hF : IsFiltration F) (hR : IsRightContinuousFiltration F)
    (C : Omega → Set NNReal)
    (hC : ∀ q : NNReal, IsStopTime F (fun w =>
      sInf ((fun r : NNReal => (r : WithTop NNReal)) '' {r | q ≤ r ∧ r ∈ C w})))
    (A : Omega → WithTop NNReal) (hA : IsStopTime F A) :
    IsStopTime F (fun w => sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
      {r | A w < (r : WithTop NNReal) ∧ r ∈ C w})) := by
  sorry
end Kyprianou.Ch06
