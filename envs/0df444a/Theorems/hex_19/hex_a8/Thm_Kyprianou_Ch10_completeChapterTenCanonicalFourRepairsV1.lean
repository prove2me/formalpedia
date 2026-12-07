-- Prove2me | Theorems.hex_19.hex_a8.Thm_Kyprianou_Ch10_completeChapterTenCanonicalFourRepairsV1
-- name    : Kyprianou.Ch10.completeChapterTenCanonicalFourRepairsV1
-- status  : Open
-- author  : @WillR
-- created : 2026-12-07T13:20:26.309486+00:00
-- url     : https://prove2.me/theorems/19a8ab14-7a07-5c1e-937e-8a7c70a2ed1c
-- title:
--   Kyprianou Chapter 10: all sixteen results with four verified repairs
-- statement:
--   This conjunction preserves all sixteen milestone slots, retains the canonical Theorem 10.12, and uses the independently proved source-faithful corrections to Corollaries 10.6 and 10.9, Theorem 10.10, and Lemma 10.11.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Mathlib.MeasureTheory.Measure.WithDensity
import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Definitions.hex_45.hex_b5.Def_Kyprianou_Ch10_ProgenyExitRepairV2
import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows GreyAtInfinity)
open Kyprianou.Ch10.StageDConditioning (populationDensity conditional extinction)
open MeasureTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch10.StageD (extinctionProbability MechanismGrows GreyAtInfinity)
open MeasureTheory
open scoped ENNReal NNReal
open Kyprianou.Ch10.StageD (MechanismGrows extendedProgenyLaplace)

theorem Kyprianou.Ch10.completeChapterTenCanonicalFourRepairsV1 :
    (Kyprianou.Ch10.StageD1Certificates.certTheorem10_1) ∧
    (Kyprianou.Ch10.StageD1Certificates.certTheorem10_2) ∧
    (Kyprianou.Ch10.StageD1Certificates.certTheorem10_3) ∧
    (Kyprianou.Ch10.StageD1Certificates.certTheorem10_5) ∧
    (∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters),
      HasPathMarkov Y → HasCadlagPaths Y → HasIdentifiedMechanism Y T →
      T.killing = 0 → MechanismGrows T → GreyAtInfinity T →
      ((∃ x : Time, 0 < x ∧ extinctionProbability Y x < 1) ↔
        SupercriticalMechanism (Mechanism.psi T)) ∧
      (SupercriticalMechanism (Mechanism.psi T) →
        ∀ x : Time, 0 < x → extinctionProbability Y x < 1)) ∧
    (Kyprianou.Ch10.StageD1Certificates.certTheorem10_7) ∧
    (Kyprianou.Ch10.StageD1Certificates.certCorollary10_8) ∧
    (∀ (Ω : Type) (m : MeasurableSpace Ω), letI : MeasurableSpace Ω := m
    ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters),
      HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
      Kyprianou.Ch10.Bridges.PopulationEndpointsAbsorb Y →
      HasIdentifiedMechanism Y T → T.killing = 0 → MechanismGrows T →
      ∀ (x q : Time), 0 < x →
        (∫⁻ w, extendedProgenyLaplace q (Progeny.total Y.process w) ∂Y.law x) =
          Immigration.expNegExtended ((Progeny.rightInverse (Mechanism.psi T) q) * (x : Mass))) ∧
    (∀ (Ω : Type) (m : MeasurableSpace Ω), letI : MeasurableSpace Ω := m
    ∀ (X : Kyprianou.Ch10.Levy.PositiveJumpPaths Ω)
      (T : Kyprianou.Ch10.Mechanism.Parameters),
      Kyprianou.Ch10.StageDConditioning.theorem10_10_source_typeV2 X T) ∧
    (∀ (Ω : Type) (m : MeasurableSpace Ω), letI : MeasurableSpace Ω := m
    ∀ (X : Kyprianou.Ch10.Levy.PositiveJumpPaths Ω)
      (T : Kyprianou.Ch10.Mechanism.Parameters),
      Kyprianou.Ch10.StageDConditioning.lemma10_11_source_typeV2 X T) ∧
    (∀ (Ω : Type) (m : MeasurableSpace Ω), letI : MeasurableSpace Ω := m
    ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (ρ : ℝ),
      HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
      HasIdentifiedMechanism Y T → T.killing = 0 →
      HasRightSlope (Mechanism.psi T) (ρ : EReal) → 0 ≤ ρ →
      MechanismGrows T → GreyAtInfinity T →
      ∀ x : Time, 0 < x →
        ∃ (ν : Measure (Time → Mass)) (U : (Time → Mass) → Time → Mass)
          (F : Filtration Time m),
          IsProbabilityMeasure ν ∧ (∀ t : Time, Measurable (fun p => U p t)) ∧
          (∀ t : Time, ν.map (fun p => fun s : Iic t => U p s) =
            ((Y.law x).withDensity (populationDensity Y ρ x t)).map
              (fun w => fun s : Iic t => Y.process s.1 w)) ∧
          (∀ (t : Time) (A : Set Ω), MeasurableSet[naturalPast Y t] A →
            Tendsto (fun s : Time => conditional (Y.law x) A
              {w | (t : Mass)+(s : Mass) < extinction Y w}) atTop
              (nhds (((Y.law x).withDensity (populationDensity Y ρ x t)) A))) ∧
          (∀ᵐ p ∂ν, ∀ t : Time, U p t ≠ 0) ∧
          (∀ t : Time, F t = naturalPast Y t) ∧ OriginalLawMartingaleClause Y F ρ x) ∧
    (Kyprianou.Ch10.StageD1Certificates.certLemma10_13) ∧
    (Kyprianou.Ch10.StageD1Certificates.certLemma10_14) ∧
    (Kyprianou.Ch10.StageD1Certificates.certExercise10_1) ∧
    (Kyprianou.Ch10.StageD1Certificates.certExercise10_2) ∧
    (Kyprianou.Ch10.StageD1Certificates.certExercise10_3) := by
  sorry
