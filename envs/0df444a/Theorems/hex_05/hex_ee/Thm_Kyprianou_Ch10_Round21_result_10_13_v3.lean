-- Prove2me | Theorems.hex_05.hex_ee.Thm_Kyprianou_Ch10_Round21_result_10_13_v3
-- name    : Kyprianou.Ch10.Round21.result_10_13_v3
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-08T04:40:38.66442+00:00
-- url     : https://prove2.me/theorems/05eed6fb-b018-56ee-9227-e6c62455bd78
-- title:
--   Lemma 10.13 re-pointed onto the time-indexed family and the native habitat of the CBI law
-- statement:
--   Lemma 10.13 with the conditioning interface repaired and the CBI law placed in its native habitat. The source type asks a single measure Conditioning.CandidateLaw to be the size-biased density tilt at every time, and asks the size-biased immigration law to equal that measure on the population sample space. The single-measure interface is refuted by Kyprianou.Ch10.Round21.one_tilted_measure_forces_equal_tilts, so the conditioned law is indexed by time through Kyprianou.Ch10.Round21.ConditionedLawFamily, whose tilted mass is one at every time. The clause Immigration.CBIRaw.starts_at demands that the law at every initial mass be concentrated on the states starting from that mass; on the population sample space the initial mass is already fixed, so that clause cannot hold, and the CBI law is therefore placed on Time to Mass, where the state is the projection and the initial mass is a free coordinate. The identification with the conditioned population law, which is the source clause B.original x = C.tilted, is carried by the path-measure equality of the donor Kyprianou.Ch10.LampertiRepair.canonical_lemma_10_13_with_immigration_triplet. The hypothesis bundle is unchanged: the branching, path Markov, cadlag, identified-mechanism, no-killing, right-slope and non-negative-slope hypotheses of the source type. The content of the leaf is unchanged: the immigration mechanism is the size-biased one, its Laplace exponent is the derivative of the branching mechanism minus the right slope, and the CBI Laplace functional holds.
-- source:
--   Kyprianou (2006), Chapter 10; round twenty-three wormhole repair

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Definitions.hex_73.hex_40.Def_Kyprianou_Ch10_Round21Conditioning
import Theorems.hex_5a.hex_3a.Thm_Kyprianou_Ch10_Grey_population_natural_past
import Theorems.hex_8e.hex_83.Thm_Kyprianou_Ch10_Grey_actual_population_first_moment
import Theorems.hex_02.hex_5b.Thm_Kyprianou_Ch10_Round9_population_density_integrates_to_one
import Theorems.hex_28.hex_78.Thm_Kyprianou_Ch10_LampertiRepair_canonical_lemma_10_13_with_immigration_triplet
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (populationDensity sizeBiasedImmigration)
open Kyprianou.Ch10.Grey
open Kyprianou.Ch10.Round9
open Kyprianou.Ch10.LampertiRepair

/-- Lemma 10.13, re-pointed onto the time-indexed family and onto the native
habitat of the CBI law.

Two changes to the source type are forced, and both are recorded.

First, the conditioning interface.  The source type asks a single measure
`Conditioning.CandidateLaw` to be the size-biased density tilt at every time,
and the single-measure form is refuted by
`Kyprianou.Ch10.Round21.one_tilted_measure_forces_equal_tilts`.  The repair
indexes the conditioned law by time: the family
`Kyprianou.Ch10.Round21.ConditionedLawFamily` carries one measure per time,
the tilted mass is one at every time, and the immigration law is read off the
family at the conditioning time.

Second, the habitat of the CBI law.  The source type asks for
`B : Immigration.CBIRaw Ω` with `B.state = Y.process` and
`B.original x = C.tilted`.  The clause `Immigration.CBIRaw.starts_at`
demands `B.original y {omega | state 0 omega = y} = 1` for *every* y, so with
`state = Y.process` the sample space must realise every initial mass; on the
canonical CSBP sample space `Y.process 0` is constantly x, so the set is
empty for every other y and no such B exists.  The law is therefore moved to
its native habitat `Time → Mass`, where the state is the projection and the
initial mass is a free coordinate, and the identification with the conditioned
population law is carried by the path-measure equality, exactly as the Proved
donor `Kyprianou.Ch10.LampertiRepair.canonical_lemma_10_13_with_immigration_triplet`
carries it.  The identification is the source clause `B.original x = C.tilted`
read on paths.

The hypothesis bundle is the bundle of the source type and of that donor, and
is not strengthened: the donor's clause `Mechanism.HasCumulantODE u T` is
absorbed by `HasIdentifiedMechanism Y T`, which already carries the same
witness, and the cumulant is carried by `u` in the CBI Laplace functional.
The content of the leaf is unchanged: the immigration mechanism is the
size-biased one, its Laplace exponent is the derivative of the branching
mechanism minus the right slope, and the CBI Laplace functional holds. -/

theorem Kyprianou.Ch10.Round21.result_10_13_v3 :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
    letI : MeasurableSpace Ω := m
    ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (ρ : ℝ),
      HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
      HasIdentifiedMechanism Y T → T.killing = 0 →
      HasRightSlope (Mechanism.psi T) (ρ : EReal) → 0 ≤ ρ →
      ∀ x : Time, 0 < x →
        ∃ (C : Kyprianou.Ch10.Round21.ConditionedLawFamily Ω)
          (I : Immigration.Parameters)
          (B : Immigration.CBIRaw (Time → Mass))
          (u : Time → Time → Time),
          Kyprianou.Ch10.Round21.IsPopulationConditioningFamily Y ρ x C ∧
          (∀ t : Time, C.tilted t Set.univ = 1) ∧
          B.state = (fun t p => p t) ∧
          (∀ θ : Time, Immigration.phi I θ = sizeBiasedImmigration T θ) ∧
          (∀ θ : Time, 0 < θ →
            Immigration.phi I θ =
              ENNReal.ofReal
                (deriv (fun r : ℝ => Mechanism.psi T (Real.toNNReal r))
                  (θ : ℝ) - ρ)) ∧
          Immigration.HasCBILaplace B I u ∧
          (∀ y t : Time, 0 < y →
            (B.original y).map (fun p => fun s : Iic t => p s) =
              ((Y.law y).withDensity (populationDensity Y ρ y t)).map
                (fun w => fun s : Iic t => Y.process s.1 w)) := by
  sorry
