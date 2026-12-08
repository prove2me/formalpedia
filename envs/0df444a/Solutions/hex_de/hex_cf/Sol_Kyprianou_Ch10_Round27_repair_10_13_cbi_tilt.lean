-- Prove2me | solution 1 for Kyprianou.Ch10.Round27.repair_10_13_cbi_tilt
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-08T18:16:49.863036+00:00
-- url     : https://prove2.me/submissions/0aa38a28-5743-448e-ae38-61173e937b7c

import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.Calculus.Deriv.Basic
import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Theorems.hex_28.hex_78.Thm_Kyprianou_Ch10_LampertiRepair_canonical_lemma_10_13_with_immigration_triplet

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (populationDensity sizeBiasedImmigration)
-- CARD-PREAMBLE-END

theorem solution :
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
                (fun w => fun s : Iic t => Y.process s.1 w) := by
  exact Kyprianou.Ch10.LampertiRepair.canonical_lemma_10_13_with_immigration_triplet
