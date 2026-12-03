-- Prove2me | Theorems.hex_06.hex_52.Thm_markedClockCanonicalTriple
-- name    : markedClockCanonicalTriple
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T21:49:48.428029+00:00
-- url     : https://prove2.me/theorems/06526582-8a0f-5dd1-b7d2-ecd51b3e349f
-- title:
--   markedClockCanonicalTriple
-- statement:
--   Automatically extracted helper theorem markedClockCanonicalTriple from oversized parent candidate 6a8108d1136ebf15cb74bab6ed81f3bdd7577e33b42514db20ff4b9355c57eb1.
-- source:
--   candidate-decomposition:7062075b-9f31-59c7-9516-bd2e1c491854:6a8108d1136ebf15cb74bab6ed81f3bdd7577e33b42514db20ff4b9355c57eb1

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.Analysis.Complex.Exponential
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.NNReal.Basic
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1200000

theorem markedClockCanonicalTriple
    (ν : Measure (Sum NNReal Nat → ℝ)) [IsFiniteMeasure ν] :
    ∃ O : (Sum NNReal Nat → ℝ) → (NNReal → ℝ × ℝ × NNReal), Measurable O ∧
      ∀ᵐ p ∂ν,
        let x : NNReal → ℝ := fun t => p (.inl t)
        let S : NNReal → Set NNReal := fun t => {u | 0 < u ∧ u ≤ t ∧ x u = sSup (x '' Set.Icc 0 u)}
        (∀ t, ContinuousWithinAt x (Set.Ici t) t) →
        (∀ t, BddAbove (x '' Set.Icc 0 t)) →
        (∀ t, (S t).Finite) →
        (∀ t, ∀ᶠ u in nhdsWithin t (Set.Ici t), (S u).ncard = (S t).ncard) →
        ∀ t, O p t = (x t, sSup (x '' Set.Icc 0 t) - x t,
          ∑ i ∈ Finset.range (S t).ncard, (p (.inr i)).toNNReal) := by sorry
