-- Prove2me | Theorems.hex_13.hex_fc.Thm_GlobalTheory_LthPowRed_core
-- name    : GlobalTheory.LthPowRed.core
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:39:08.038812+00:00
-- url     : https://prove2.me/theorems/13fc1558-fc18-4129-9061-b412a06e4a4e
-- title:
--   Lth Pow Red: core
-- statement:
--   The Lth Pow Red construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NonLthPowerReductionAlmostAllPrimes.lean#L135-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NonLthPowerReductionAlmostAllPrimes.lean#L135-L227

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_58.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaussValuationExtensionUniqueBertiniNoetherStatement
import Definitions.hex_05.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonLthPowerReductionAlmostAllPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
noncomputable section
open GlobalTheory GlobalTheory.LthPowRed
open Polynomial

theorem GlobalTheory.LthPowRed.core {F K L : Type} [Field F] [IsAlgClosed F] [Field K] [Field L] [Algebra F K] [Algebra K L]
    [Algebra F L] [IsScalarTower F K L] (t : K) {l : ℕ} (hl : l.Prime) {ζ₀ : F}
    (hζ₀ : IsPrimitiveRoot ζ₀ l) (s : K) (θ : L) (hθ : θ ^ l = algebraMap K L s) (τ : L →ₐ[K] L)
    (hτ : τ θ = algebraMap F L ζ₀ * θ) (V : ValuationSubring F) {q : ℕ} (hq : q.Prime) (hql : q ≠ l)
    (hqV : (q : F) ∈ V.nonunits)
    (huniq : ∀ W₁ W₂ : ValuationSubring L, GaussOver V (algebraMap K L t) W₁ →
      GaussOver V (algebraMap K L t) W₂ → W₁ = W₂)
    (W : ValuationSubring K) (hW : GaussOver V t W) (h : K) (c : F) (hc0 : c ≠ 0) (hcV : c ∈ V)
    (hciV : c⁻¹ ∈ V) : ¬ W.valuation (s * h ^ l - algebraMap F K c) < 1 := by sorry
