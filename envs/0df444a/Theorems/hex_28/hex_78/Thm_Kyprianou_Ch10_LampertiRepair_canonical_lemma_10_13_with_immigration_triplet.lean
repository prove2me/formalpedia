-- Prove2me | Theorems.hex_28.hex_78.Thm_Kyprianou_Ch10_LampertiRepair_canonical_lemma_10_13_with_immigration_triplet
-- name    : Kyprianou.Ch10.LampertiRepair.canonical_lemma_10_13_with_immigration_triplet
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T10:02:25.108234+00:00
-- url     : https://prove2.me/theorems/2878bef4-9d84-5860-bdbb-158c6dbc28b4
-- title:
--   Lemma 10.13 on canonical paths with the explicit immigration drift and jump measure
-- statement:
--   Retain the original branching, Markov and path hypotheses, prove the CBI formula at every starting mass, and preserve the original finite-history tilted laws at positive starts.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.Calculus.Deriv.Basic
import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (populationDensity sizeBiasedImmigration)

theorem Kyprianou.Ch10.LampertiRepair.canonical_lemma_10_13_with_immigration_triplet :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (ρ : ℝ),
        HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
        HasIdentifiedMechanism Y T → T.killing = 0 →
        HasRightSlope (Mechanism.psi T) (ρ : EReal) → 0 ≤ ρ →
        ∃ (I : Immigration.Parameters) (B : Immigration.CBIRaw (Time → Mass))
          (u : ℝ → Time → ℝ),
          Mechanism.HasCumulantODE u T ∧ B.state = (fun t p => p t) ∧
          I.drift = T.gaussianVariance ∧ I.jumps = T.jumps.withDensity (fun z : Time => (z : Mass)) ∧
          (∀ θ : Time, Immigration.phi I θ = sizeBiasedImmigration T θ) ∧
          (∀ θ : Time, 0 < θ → Immigration.phi I θ =
            ENNReal.ofReal (deriv (fun r => Mechanism.psi T (Real.toNNReal r)) (θ : ℝ) - ρ)) ∧
          Immigration.HasCBILaplace B I (fun t θ => Real.toNNReal (u t θ)) ∧
          ∀ x t : Time, 0 < x →
            (B.original x).map (fun p => fun s : Iic t => p s) =
              ((Y.law x).withDensity (populationDensity Y ρ x t)).map
                (fun w => fun s : Iic t => Y.process s.1 w) := by sorry
