-- Prove2me | Theorems.hex_24.hex_b9.Thm_Kyprianou_Ch10_ProgenyClock_original_population_exit_formulas_from_whole_stopped_law_clean2
-- name    : Kyprianou.Ch10.ProgenyClock.original_population_exit_formulas_from_whole_stopped_law_clean2
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-11T18:20:03.570546+00:00
-- url     : https://prove2.me/theorems/24b9389b-fbaa-53b0-b1bc-0071ea098ee9
-- title:
--   Kyprianou.Ch10.ProgenyClock.original_population_exit_formulas_from_whole_stopped_law_clean (clean re-publication, second generation)
-- statement:
--   Transport both observable progeny rewards through equality of stopped path laws, and apply the reflected Chapter 8 scale identities. No pathwise coupling is needed for either formula.
-- source:
--   Kyprianou (2006), Chapter 10. -- clean re-publication of Kyprianou.Ch10.ProgenyClock.original_population_exit_formulas_from_whole_stopped_law (original proof by WillR, submission 5773baae-9eea-464b-a9bf-b3c36a7e07a4); the historical rows that carried the four false-as-typed children are not reproduced. -- second-generation clean re-publication of Kyprianou.Ch10.ProgenyClock.original_population_exit_formulas_from_whole_stopped_law_clean (original proof by WillR, submission 5773baae-9eea-464b-a9bf-b3c36a7e07a4); the historical rows that carried the false-as-typed children are not reproduced.

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Process.Filtration
import Mathlib.Probability.Process.Stopping
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Order.Monotone

open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch10
open Kyprianou.Ch10.StageD (upcross extinction IsScaleFunction MechanismGrows scaleZ extendedProgenyLaplace)
open Kyprianou.Ch10.StageDExercises (firstAbove firstBelow)
open Kyprianou.Ch10.Bridges (stoppedProgenyV3 LowerProgenyExitV3 discountedProgenyV3)
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 600000

theorem Kyprianou.Ch10.ProgenyClock.original_population_exit_formulas_from_whole_stopped_law_clean2 {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (T : Mechanism.Parameters)
    (hRev : HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y → HasIdentifiedMechanism Y T →
      ∃ (D : Type) (mD : MeasurableSpace D),
        letI : MeasurableSpace D := mD
        ∃ (X : Levy.PositiveJumpPaths D) (ζ : D → Mass), Measurable ζ ∧ Levy.HasLevyLaw X ∧
          HasKilledLaplaceExponent X ζ T ∧ ∀ x : Time, 0 < x →
            (Y.law x).map (fun w t => encodeKilled (lampertiReverse Y w t)) =
            (X.law (x : ℝ)).map (fun w t => encodeKilled
              (Killing.atLifetime X.path (Killing.firstLifetime (Levy.firstStrictNegative X.path) ζ) t w))) :
    Kyprianou.Ch10.Bridges.progenyExitIdentitiesV3 Y T := by
  sorry
