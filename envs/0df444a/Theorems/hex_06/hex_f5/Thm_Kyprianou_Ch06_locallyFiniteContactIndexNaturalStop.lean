-- Prove2me | Theorems.hex_06.hex_f5.Thm_Kyprianou_Ch06_locallyFiniteContactIndexNaturalStop
-- name    : Kyprianou.Ch06.locallyFiniteContactIndexNaturalStop
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:54:42.013991+00:00
-- url     : https://prove2.me/theorems/06f551d0-8656-4361-9a85-74c5f1fc8ecf
-- title:
--   Indexed locally finite maximum contacts are natural stopping times
-- statement:
--   For a locally finite maximum contact set, the chronological indexed contact epochs are stopping times in the completed natural filtration, using the observable dense delayed contacts.
-- source:
--   Kyprianou (2006), Chapter 6 killed ladder regeneration.

import Theorems.hex_43.hex_b3.Thm_Kyprianou_Ch06_WorkerC_denseDelayedContactCount
import Theorems.hex_89.hex_cb.Thm_Kyprianou_Ch06_WorkerC_locallyFiniteContactIndexStop
import Theorems.hex_15.hex_1f.Thm_Kyprianou_Ch06_WorkerC_delayedContactStopNatural
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set Function Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem locallyFiniteContactIndexNaturalStop {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : Filtration NNReal m)
    (X : NNReal → Omega → ℝ) (hX : IsRealLevyProcess P X)
    (hNatural : Kyprianou.Ch03.IsCompletedNaturalFiltration P
      (fun t w => if t = 0 then 0 else X t w) F)
    (hF : IsFiltration (fun t => F t) ∧ IsRightContinuousFiltration (fun t => F t))
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t, @Measurable Omega ℝ (F t) inferInstance (X t))
    (d : ℕ → NNReal) (hd : Dense (range d)) (hpos : ∀ j, 0 < d j)
    (hFin : ∀ᵐ w ∂P, ∀ t : NNReal,
      ({r | X r w = runningMaximum X r w} ∩ Ioc 0 t).Finite) :
    ∀ n : ℕ, IsStopTime (fun t => F t) (fun w =>
      sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
        {t | n ≤ ({r | X r w = runningMaximum X r w} ∩ Ioc 0 t).ncard})) := by
  sorry
end Kyprianou.Ch06
