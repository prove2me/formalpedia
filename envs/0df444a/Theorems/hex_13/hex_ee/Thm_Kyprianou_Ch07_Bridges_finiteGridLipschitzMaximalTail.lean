-- Prove2me | Theorems.hex_13.hex_ee.Thm_Kyprianou_Ch07_Bridges_finiteGridLipschitzMaximalTail
-- name    : Kyprianou.Ch07.Bridges.finiteGridLipschitzMaximalTail
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T20:41:23.550411+00:00
-- url     : https://prove2.me/theorems/13eeb5d1-6966-59e6-9be5-eb85ce4cc098
-- title:
--   First-crossing maximal tail bound for a one-Lipschitz transform of a Lévy process
-- statement:
--   Partition the finite set of sampling times by the earliest strict crossing of twice the threshold. Each first-crossing event is measurable in the natural filtration at that time; the remaining increment to time one is independent. Intersect with the event that this increment has absolute value at most the threshold. The one-Lipschitz inequality implies a terminal crossing, and disjointness of the earliest-crossing events permits summation. The result applies to absolute value, identity and negation.
-- source:
--   Kyprianou (2006), Exercise 7.2; finite-grid first-crossing maximal inequality.

import Theorems.hex_5e.hex_44.Thm_AvramDividend_Classical_avram_e0_natural_filtration_from_leanlevy_increment
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.finiteGridLipschitzMaximalTail {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : IsLevyProcess X P)
    (hm : ∀ t, Measurable (X t))
    (g : Real → Real) (hg : Measurable g)
    (hLip : ∀ x y : Real, g x ≤ g y + |y-x|)
    (a : Real) (T : Finset NNReal) (hT : ∀ t ∈ T, t ≤ 1)
    (hGood : ∀ t : NNReal, t ≤ 1 →
      (1/2 : ENNReal) ≤ P {w | |X 1 w - X t w| ≤ a}) :
    P {w | ∃ t ∈ T, 2*a < g (X t w)} * (1/2 : ENNReal) ≤
      P {w | a < g (X 1 w)} := by
  sorry
