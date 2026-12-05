-- Prove2me | solution 1 for GlobalTheory.RootSumWeights.RegularPairCommutatorLemmas.commComm_conj
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:47:51.038952+00:00
-- url     : https://prove2.me/submissions/8e22ea8e-6fec-430b-beb6-1d4440b261ee

import Mathlib
import Definitions.hex_3a.hex_49.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_FinitelyManyMarkedClassesTermDegreeOne
import Definitions.hex_64.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteMarkedPairClassesDegreeOneTermNeZeroStatement
import Definitions.hex_49.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatDegreeMinpolyLeBaseChange
import Definitions.hex_f7.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitelyManyMarkedClassesTermDegreeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.RootSumWeights GlobalTheory.RootSumWeights.RegularPairCommutatorLemmas
theorem solution {S : Type} [Ring S] (u : S) (v : Sˣ)
    (h : ∀ a b : S, Commute a u → Commute b u → Commute a b) :
    ∀ a b : S, Commute a (v * u * v⁻¹) → Commute b (v * u * v⁻¹) → Commute a b := by
  intro a b ha hb
  have key : ∀ c : S, Commute c (v * u * v⁻¹) → Commute (((v⁻¹ : Sˣ) : S) * c * v) u := by
    intro c hc
    unfold Commute SemiconjBy at hc ⊢
    calc (((v⁻¹ : Sˣ) : S) * c * v) * u = ((v⁻¹ : Sˣ) : S) * (c * (v * u * ((v⁻¹ : Sˣ) : S))) * v := by
          simp [mul_assoc]
      _ = ((v⁻¹ : Sˣ) : S) * ((v * u * ((v⁻¹ : Sˣ) : S)) * c) * v := by rw [hc]
      _ = u * (((v⁻¹ : Sˣ) : S) * c * v) := by simp [mul_assoc]
  have h' := h _ _ (key a ha) (key b hb)
  unfold Commute SemiconjBy at h' ⊢
  have := congrArg (fun z => (v : S) * z * ((v⁻¹ : Sˣ) : S)) h'
  simpa [mul_assoc] using this
