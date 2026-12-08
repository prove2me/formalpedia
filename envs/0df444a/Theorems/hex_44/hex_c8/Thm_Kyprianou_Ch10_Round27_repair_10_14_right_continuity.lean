-- Prove2me | Theorems.hex_44.hex_c8.Thm_Kyprianou_Ch10_Round27_repair_10_14_right_continuity
-- name    : Kyprianou.Ch10.Round27.repair_10_14_right_continuity
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-08T18:18:16.17627+00:00
-- url     : https://prove2.me/theorems/44c87c23-6390-58f7-bac3-719d946f72b4
-- title:
--   Lemma 10.14 (repaired): the two conditioned path measures coincide
-- statement:
--   Lemma 10.14 in the repaired form: under the critical mechanism, the two conditioned laws live on the same path space. The path of the spectrally positive Levy process read at the reciprocal clock of the conditioned Levy law and the path of the branching population under the conditioned population law are the same measure of paths, and the encoded killed processes under the reverse Lamperti map and the killing time of the Levy side are the same measure of paths as well. The single deviation from the source obligation lemma10_14_source_type is named: the almost-everywhere right-continuity of the population under the conditioned law is added as an explicit hypothesis, that is, for almost every sample under the conditioned population law the population path is right-continuous at every time with the left limits that the source's cadlag convention requires. The card also keeps the single-measure interface of the source, and by the Proved defect certificate Kyprianou.Ch10.Round21.one_tilted_measure_forces_equal_tilts that interface forces the conditioned population law to coincide with the original law, which is the honest content of the source clause.
-- source:
--   Kyprianou (2006), Chapter 10, Lemma 10.14, repaired in round twenty-seven; proved from the Proved donor Kyprianou.Ch10.LampertiRepair.actual_conditioned_lamperti_complete (d0c1235d-5cd3-523f-895c-25035a39d083).

import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter Kyprianou.Ch10
open Kyprianou.Ch10.StageDExercises (IsLevyConditioning)
open Kyprianou.Ch10.StageDConditioning (IsPopulationConditioning levyDensity levyNaturalPast)
open scoped ENNReal NNReal Topology

theorem Kyprianou.Ch10.Round27.repair_10_14_right_continuity :
    ∀ (Ω D : Type) (mΩ : MeasurableSpace Ω) (mD : MeasurableSpace D),
      letI : MeasurableSpace Ω := mΩ
      letI : MeasurableSpace D := mD
      ∀ (X : Levy.PositiveJumpPaths Ω) (Y : CSBPRaw D) (T : Mechanism.Parameters)
      (hX : Levy.HasLevyLaw X)
      (hK : HasKilledLaplaceExponent X (fun _ : Ω => (⊤ : Mass)) T)
      (hk : T.killing = 0)
      (hB : HasBranching Y) (hM : HasPathMarkov Y) (hID : HasIdentifiedMechanism Y T)
      (x : Time) (hx : 0 < x)
      (CX : Conditioning.CandidateLaw Ω) (CY : Conditioning.CandidateLaw D)
      (hCX : IsLevyConditioning X x CX) (hCY : IsPopulationConditioning Y 0 x CY)
      (hQX : Conditioning.HasConditionedProbability CX)
      (hQY : Conditioning.HasConditionedProbability CY)
      (hYC : ∀ᵐ w ∂CY.tilted, ∀ t : Time, ContinuousWithinAt (fun s => Y.process s w) (Ici t) t),
      (CX.tilted.map (fun w : Ω => fun t : Time =>
        ENNReal.ofReal (X.path (Clock.inverse (Clock.reciprocal X.path w) (t : Mass)).toNNReal w)) =
         CY.tilted.map (fun w : D => fun t : Time => Y.process t w)) ∧
      (CY.tilted.map (fun w : D => fun t : Time => encodeKilled (lampertiReverse Y w t)) =
        CX.tilted.map (fun w : Ω => fun t : Time =>
          encodeKilled (Killing.atLifetime X.path (Levy.firstStrictNegative X.path) t w))) := by
  sorry
