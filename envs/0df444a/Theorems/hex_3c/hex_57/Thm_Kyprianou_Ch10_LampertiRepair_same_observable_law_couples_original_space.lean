-- Prove2me | Theorems.hex_3c.hex_57.Thm_Kyprianou_Ch10_LampertiRepair_same_observable_law_couples_original_space
-- name    : Kyprianou.Ch10.LampertiRepair.same_observable_law_couples_original_space
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T01:37:01.429574+00:00
-- url     : https://prove2.me/theorems/3c578188-8c2e-55f2-a31f-178951fc29c9
-- title:
--   Equal observation laws couple an original space to a standard Borel driver
-- statement:
--   Disintegrate the driver over its observation, then attach that kernel to the arbitrary original space. Both marginal laws are unchanged and observations agree.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.same_observable_law_couples_original_space
    {Ω D S : Type*} [MeasurableSpace Ω] [MeasurableSpace D] [StandardBorelSpace D]
    [Nonempty D] [MeasurableSpace S] [MeasurableEq S]
    (P : Measure Ω) (R : Measure D) [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    (f : Ω → S) (g : D → S) (hf : Measurable f) (hg : Measurable g)
    (hMarg : P.map f = R.map g) :
    ∃ Q : Measure (Ω × D), IsProbabilityMeasure Q ∧ Q.map Prod.fst = P ∧
      Q.map Prod.snd = R ∧ ∀ᵐ w ∂Q, f w.1 = g w.2 := by sorry
