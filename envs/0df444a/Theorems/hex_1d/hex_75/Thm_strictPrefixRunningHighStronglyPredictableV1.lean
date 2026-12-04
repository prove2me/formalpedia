-- Prove2me | Theorems.hex_1d.hex_75.Thm_strictPrefixRunningHighStronglyPredictableV1
-- name    : strictPrefixRunningHighStronglyPredictableV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T13:54:26.567085+00:00
-- url     : https://prove2.me/theorems/1d7544c8-7f04-5e58-9386-c3f3aef14504
-- title:
--   Predictability of the strict-prefix running high
-- statement:
--   The running high over times strictly earlier than the present is predictable for a progressively measurable process with bounded prefixes in a complete finite filtration.
-- source:
--   Kyprianou (2006), Theorem 7.7 proof

import Theorems.hex_de.hex_48.Thm_MeasurableSet_measurableSet_debut_lt
import Theorems.hex_15.hex_ca.Thm_MeasureTheory_debut_lt_iff
import Theorems.hex_cb.hex_31.Thm_MeasureTheory_StronglyAdapted_isStronglyPredictable_of_leftContinuous
import Theorems.hex_fc.hex_dc.Thm_MeasureTheory_StronglyAdapted_isStronglyProgressive_of_rightContinuous
import Theorems.hex_fd.hex_db.Thm_strictPrefixSupLeftContinuousV1
import Mathlib.Topology.Instances.NNReal.Lemmas
open Set Filter MeasureTheory
open scoped NNReal Topology
set_option autoImplicit false
set_option linter.style.haveILetI false

theorem strictPrefixRunningHighStronglyPredictableV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
    (hComplete : ∀ t, (P.trim (F.le t)).IsComplete)
    (X : NNReal → Ω → ℝ) (hX : IsStronglyProgressive F X)
    (hb : ∀ (t : NNReal) (w : Ω), BddAbove {x : ℝ | ∃ s : NNReal, s < t ∧ X s w = x}) :
    IsStronglyPredictable F (fun t w => sSup {x : ℝ | ∃ s : NNReal, s < t ∧ X s w = x}) := by sorry
