-- Prove2me | Theorems.hex_45.hex_0c.Thm_measurableStrictPrefixLastContactByDebutV1
-- name    : measurableStrictPrefixLastContactByDebutV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T13:44:36.141297+00:00
-- url     : https://prove2.me/theorems/450c9de3-ca4a-51c9-a108-42a31adff72c
-- title:
--   Measurability of strict-prefix last contact via debut
-- statement:
--   The supremum of points strictly before a fixed time in the section of a jointly measurable random contact set is measurable on a complete measure space.
-- source:
--   Kyprianou (2006), Theorem 7.7 proof

import Theorems.hex_de.hex_48.Thm_MeasurableSet_measurableSet_debut_lt
import Theorems.hex_15.hex_ca.Thm_MeasureTheory_debut_lt_iff
import Mathlib.Topology.Instances.NNReal.Lemmas

open Set MeasureTheory
open scoped NNReal
set_option autoImplicit false

theorem measurableStrictPrefixLastContactByDebutV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P] [P.IsComplete]
    (E : Set (NNReal × Ω)) (hE : MeasurableSet E) (t : NNReal) :
    Measurable (fun w : Ω => sSup {s : NNReal | s < t ∧ (s,w) ∈ E}) := by sorry
