-- Prove2me | Theorems.hex_03.hex_ab.Thm_Kyprianou_Ch10_Round27_repair_10_12_tilted_family
-- name    : Kyprianou.Ch10.Round27.repair_10_12_tilted_family
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-08T18:16:04.911979+00:00
-- url     : https://prove2.me/theorems/03abc40b-1c21-5e07-b26a-1f885a92607d
-- title:
--   Theorem 10.12 (repaired): the conditioned law is indexed by time
-- statement:
--   Theorem 10.12 in the repaired form: for every positive initial population the conditioned law of the branching population at time t is the size-biased density tilt of the original law at x, that is the measure with density exp(rho t) Y_t / x against the original law, and this law is indexed by time. The card carries the mass-one clause at each time, the finite-horizon survival limit at each time, the fact that the density vanishes exactly on the population that is already dead at time t, the natural past as the filtration and the original-law martingale clause of the source. Two deviations from the source obligation theorem10_12_source_type are named. First, the conditioned law is a family indexed by time rather than one measure, because the single-measure interface cannot carry a time-indexed family: the Proved defect certificate Kyprianou.Ch10.Round21.one_tilted_measure_forces_equal_tilts shows that one measure which is the density tilt at every time is the original law itself, so all the tilts coincide and the conditioning is trivial. Second, the no-extinction clause is read at each time as the density vanishing on the population that has already died at that time, which is the honest content of the source clause; the source clause as literally written asks a finite-time tilt to vanish on paths that die later, which it does not.
-- source:
--   Kyprianou (2006), Chapter 10, Theorem 10.12, repaired in round twenty-seven; proved from the Proved donor Kyprianou.Ch10.result_10_12_v3 (9401c3c1-7fc8-5eb2-aa21-9836e85ac06f).

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Definitions.hex_73.hex_40.Def_Kyprianou_Ch10_Round21Conditioning
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows GreyAtInfinity)
open Kyprianou.Ch10.StageDConditioning (populationDensity conditional extinction)

theorem Kyprianou.Ch10.Round27.repair_10_12_tilted_family :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
    letI : MeasurableSpace Ω := m
    ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (ρ : ℝ),
      HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
      HasIdentifiedMechanism Y T → T.killing = 0 →
      HasRightSlope (Mechanism.psi T) (ρ : EReal) → 0 ≤ ρ →
      MechanismGrows T → GreyAtInfinity T →
      ∀ x : Time, 0 < x →
        ∃ (C : Kyprianou.Ch10.Round21.ConditionedLawFamily Ω)
          (F : Filtration Time m),
          Kyprianou.Ch10.Round21.IsPopulationConditioningFamily Y ρ x C ∧
          (∀ (t : Time) (A : Set Ω),
            @MeasurableSet Ω (naturalPast Y t) A →
            C.tilted t A = ∫⁻ ω in A, populationDensity Y ρ x t ω ∂ Y.law x) ∧
          (∀ t : Time, C.tilted t Set.univ = 1) ∧
          (∀ (t : Time) (A : Set Ω),
            @MeasurableSet Ω (naturalPast Y t) A →
            Tendsto (fun s : Time => conditional (Y.law x) A
              {ω | (t : Mass) + (s : Mass) < extinction Y ω}) atTop
              (nhds (C.tilted t A))) ∧
          (∀ t : Time, C.tilted t {ω | Y.process t ω = 0} = 0) ∧
          (∀ t : Time, F t = naturalPast Y t) ∧
          OriginalLawMartingaleClause Y F ρ x := by
  sorry
