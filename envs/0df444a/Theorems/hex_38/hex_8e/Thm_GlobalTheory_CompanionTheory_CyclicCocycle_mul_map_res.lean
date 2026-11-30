-- Prove2me | Theorems.hex_38.hex_8e.Thm_GlobalTheory_CompanionTheory_CyclicCocycle_mul_map_res
-- name    : GlobalTheory.CompanionTheory.CyclicCocycle.mul_map_res
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:17:30.554517+00:00
-- url     : https://prove2.me/theorems/388e6e64-df29-4155-9ec0-5c08e033deb5
-- title:
--   Cyclic Cocycle: mul map res
-- statement:
--   The Cyclic Cocycle construction uses the mul map res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormCentralizerIdentification.lean#L142-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormCentralizerIdentification.lean#L142-L162

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_05.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormCentralizerIdentification
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CyclicCocycle
variable {k E : Type*} [Field k] [Field E] [Algebra k E] {n : ℕ}

theorem GlobalTheory.CompanionTheory.CyclicCocycle.mul_map_res (σ : E ≃ₐ[k] E) {ℓ : ℕ} (hℓ : σ ^ ℓ = 1) (u : GL (Fin n) E)
    (hN : twNorm (sigmaGL σ) ℓ u = 1) (s : E) :
    (u : Matrix (Fin n) (Fin n) E) * (res σ ℓ u s).map σ = res σ ℓ u s := by sorry
