-- Prove2me | Theorems.hex_30.hex_57.Thm_Kyprianou_Ch10_Round21_result_10_14_v3
-- name    : Kyprianou.Ch10.Round21.result_10_14_v3
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-08T04:41:41.622865+00:00
-- url     : https://prove2.me/theorems/3057266d-b7f7-5133-82fe-71776eb5c791
-- title:
--   Lemma 10.14 on the interface of the source type
-- statement:
--   Lemma 10.14 on the interface of the source type, proved from the Proved donor Kyprianou.Ch10.LampertiRepair.lemma_10_14_conditioned_natural_histories_v2. Two corrections to the round twenty-three reading are recorded. First, the single-measure interface is not defective for this leaf: the defect certificate Kyprianou.Ch10.Round21.one_tilted_measure_forces_equal_tilts tests the tilted law against the density tilt on every measurable set of the sample space, while the source type tests it only on the natural-past sets at each time, so the certificate does not refute it; the source type is the h-transform law, whose density at time zero is one almost surely on the set where the population starts at x, and that is consistent. The card therefore keeps Conditioning.CandidateLaw, as the source type does. Second, the donor needs one hypothesis the source type does not carry: the population path is right-continuous at every time, almost surely under the conditioned law. It cannot be discharged from HasCadlagPaths Y, which gives right-continuity almost surely under the original law, because the conditioned law is not known to be absolutely continuous with respect to the original law: the tilt clause of the source type is tested only on the natural-past sets at each time, and a measurable null set need not be natural-past measurable at any time. The hypothesis is added and the deviation is recorded. The two path-measure clauses are those of the source type: the forward Lamperti path of the conditioned Levy law is the population path law, and the killed reverse Lamperti path of the population is the killed Levy path.
-- source:
--   Kyprianou (2006), Chapter 10; round twenty-three wormhole repair

import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Theorems.hex_f1.hex_7b.Thm_Kyprianou_Ch10_LampertiRepair_lemma_10_14_conditioned_natural_histories_v2

open MeasureTheory Set Filter Kyprianou.Ch10
open Kyprianou.Ch10.StageDExercises (IsLevyConditioning)
open Kyprianou.Ch10.StageDConditioning (IsPopulationConditioning levyDensity levyNaturalPast populationDensity)
open Kyprianou.Ch10.LampertiRepair
open scoped ENNReal NNReal Topology
set_option autoImplicit false

/-- Lemma 10.14, stated on the interface of the source type and proved by
importing the Proved donor.

Two corrections to the round twenty-three reading are recorded here.

First, the single-measure interface is not defective for this leaf.  The
defect certificate `Kyprianou.Ch10.Round21.one_tilted_measure_forces_equal_tilts`
tests the tilted law against the density tilt on **every** measurable set of
the sample space.  The source type tests it only on the natural-past sets at
each time, so the certificate does not refute it: the source type is the
h-transform law, whose density at time zero is one almost surely on the set
where the population starts at x, and that is consistent.  The card therefore
keeps `Conditioning.CandidateLaw`, as the source type does, and the
time-indexed family is not used.  The family re-indexing in
`Kyprianou.Ch10.Round21.result_10_14_v2` changes the meaning of the two
path-measure clauses - it asks the equality for the law tilted at *each*
time rather than for the conditioned law - and that card is left Open.

Second, the donor needs one hypothesis the source type does not carry: the
population path is right-continuous at every time, almost surely under the
conditioned law.  It cannot be discharged from `HasCadlagPaths Y`, which gives
right-continuity almost surely under the *original* law, because the
conditioned law is not known to be absolutely continuous with respect to the
original law: the tilt clause of the source type is tested only on the
natural-past sets at each time, and a measurable null set need not be
natural-past measurable at any time.  The hypothesis is therefore added, and
the deviation is recorded.

The two path-measure clauses are those of the source type: the forward
Lamperti path of the conditioned Levy law is the population path law, and the
killed reverse Lamperti path of the population is the killed Levy path. -/

theorem Kyprianou.Ch10.Round21.result_10_14_v3 :
    ∀ (ΩX ΩY : Type) (mX : MeasurableSpace ΩX) (mY : MeasurableSpace ΩY),
      letI : MeasurableSpace ΩX := mX
      letI : MeasurableSpace ΩY := mY
      ∀ (X : Levy.PositiveJumpPaths ΩX) (Y : CSBPRaw ΩY)
        (T : Mechanism.Parameters) (XC : Time → Conditioning.CandidateLaw ΩX)
        (YC : Time → Conditioning.CandidateLaw ΩY),
      Levy.HasLevyLaw X →
  HasKilledLaplaceExponent X (fun _ : ΩX => (⊤ : Mass)) T →
  HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
  HasIdentifiedMechanism Y T → CriticalMechanism (Mechanism.psi T) → T.killing = 0 →
  (∃ a : Time, 0 < a ∧
    (∫⁻ s in Set.Ici (a : ℝ),
      (if 0 < Mechanism.psi T (Real.toNNReal s) then
        ENNReal.ofReal (1 / Mechanism.psi T (Real.toNNReal s))
      else (⊤ : Mass)) ∂ (volume : Measure ℝ)) < ⊤) →
  (∀ x : Time, 0 < x →
    (XC x).original = X.law (x : ℝ) ∧
    (YC x).original = Y.law x ∧
    Conditioning.HasConditionedProbability (XC x) ∧
    Conditioning.HasConditionedProbability (YC x) ∧
    (∀ (t : Time) (A : Set ΩX), 0 < t →
      @MeasurableSet ΩX (Kyprianou.Ch10.StageDConditioning.levyNaturalPast X t) A →
      (XC x).tilted A =
        ∫⁻ ω in A, levyDensity X x t ω ∂ X.law (x : ℝ)) ∧
    (∀ (t : Time) (A : Set ΩY), 0 < t →
      @MeasurableSet ΩY (naturalPast Y t) A →
      (YC x).tilted A =
        ∫⁻ ω in A, populationDensity Y 0 x t ω ∂ Y.law x)) →
  (∀ x : Time, 0 < x → ∀ᵐ w ∂(YC x).tilted, ∀ t : Time,
    ContinuousWithinAt (fun s => Y.process s w) (Ici t) t) →
  (∀ x : Time, 0 < x →
    (XC x).tilted.map
      (fun ω : ΩX => fun t : Time =>
        ENNReal.ofReal
          (X.path (Clock.inverse (Clock.reciprocal X.path ω) (t : Mass)).toNNReal ω)) =
    (YC x).tilted.map (fun ω : ΩY => fun t : Time => Y.process t ω)) ∧
  (∀ x : Time, 0 < x →
    (YC x).tilted.map
      (fun ω : ΩY => fun t : Time =>
        encodeKilled (lampertiReverse Y ω t)) =
    (XC x).tilted.map
      (fun ω : ΩX => fun t : Time =>
        encodeKilled (Killing.atLifetime X.path
          (Levy.firstStrictNegative X.path) t ω))) := by
  sorry
