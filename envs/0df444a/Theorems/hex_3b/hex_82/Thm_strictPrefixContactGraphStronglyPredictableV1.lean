-- Prove2me | Theorems.hex_3b.hex_82.Thm_strictPrefixContactGraphStronglyPredictableV1
-- name    : strictPrefixContactGraphStronglyPredictableV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T13:51:31.196951+00:00
-- url     : https://prove2.me/theorems/3b82fe37-c49e-5b5d-a4cc-102aeb420fd8
-- title:
--   Predictability of the strict-prefix last contact of a progressive graph
-- statement:
--   For a finite measure and a filtration whose time marginals are complete, the strict-prefix last contact of a progressively measurable graph containing time zero is predictable.
-- source:
--   Kyprianou (2006), Theorem 7.7 proof

import Theorems.hex_de.hex_48.Thm_MeasurableSet_measurableSet_debut_lt
import Theorems.hex_15.hex_ca.Thm_MeasureTheory_debut_lt_iff
import Mathlib.Topology.Instances.NNReal.Lemmas
import Theorems.hex_cb.hex_31.Thm_MeasureTheory_StronglyAdapted_isStronglyPredictable_of_leftContinuous
import Theorems.hex_fd.hex_db.Thm_strictPrefixSupLeftContinuousV1
import Theorems.hex_45.hex_0c.Thm_measurableStrictPrefixLastContactByDebutV1

open Set MeasureTheory Filter
open scoped NNReal Topology
set_option autoImplicit false
set_option linter.style.haveILetI false

theorem strictPrefixContactGraphStronglyPredictableV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
    (hComplete : ∀ t, (P.trim (F.le t)).IsComplete)
    (E : Set (NNReal × Ω))
    (hGraph : ∀ t, @MeasurableSet (NNReal × Ω) (.prod inferInstance (F t))
      (E ∩ (Iic t ×ˢ univ)))
    (hZero : ∀ w, (0,w) ∈ E) :
    IsStronglyPredictable F (fun (t : NNReal) (w : Ω) => sSup {s : NNReal | s < t ∧ (s,w) ∈ E}) := by sorry
