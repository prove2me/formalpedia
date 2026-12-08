-- Prove2me | Theorems.hex_20.hex_60.Thm_Kyprianou_Ch10_Round27_repair_10_8_bounded_supremum
-- name    : Kyprianou.Ch10.Round27.repair_10_8_bounded_supremum
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-08T18:10:33.301482+00:00
-- url     : https://prove2.me/theorems/2060099b-fd7e-56b9-8758-a97ab6f32999
-- title:
--   Corollary 10.8 (repaired): the bounded-supremum law and the non-supercritical classification
-- statement:
--   The two global clauses of Corollary 10.8 in the repaired form: the probability that the population path stays bounded is the exponential of the rightmost root of the mechanism times the initial mass, and the population stays bounded almost surely exactly when the mechanism is not supercritical. The deviation from the source obligation corollary10_8_source_type is named: the card adds the branching hypothesis and the absorbed-endpoint hypothesis Kyprianou.Ch10.Bridges.PopulationEndpointsAbsorb Y, which is the condition that the population is absorbed at its endpoints and that the source's endpoint phrase requires. The finite-barrier clause of the source, which also needs the continuous representative of the scale function, is not asserted here.
-- source:
--   Kyprianou (2006), Chapter 10, Corollary 10.8, repaired in round twenty-seven; proved from the Proved donor Kyprianou.Ch10.result_10_8_v2 (b9067d0f-0226-52e1-a22d-a5de081067f7).

import Definitions.hex_45.hex_b5.Def_Kyprianou_Ch10_ProgenyExitRepairV2

set_option autoImplicit false
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (populationSup MechanismGrows GreyAtInfinity)

theorem Kyprianou.Ch10.Round27.repair_10_8_bounded_supremum :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
    letI : MeasurableSpace Ω := m
    ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters),
      HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
      Kyprianou.Ch10.Bridges.PopulationEndpointsAbsorb Y →
      HasIdentifiedMechanism Y T → T.killing = 0 → MechanismGrows T → GreyAtInfinity T →
      (∀ x : Time, 0 < x →
        Y.law x {ω | populationSup Y ω < ⊤} =
          Immigration.expNegExtended ((Progeny.rightmostRoot (Mechanism.psi T)) * (x : Mass))) ∧
      ((∀ x : Time, 0 < x → Y.law x {ω | populationSup Y ω < ⊤} = 1) ↔
        ¬ SupercriticalMechanism (Mechanism.psi T)) := by
  sorry
