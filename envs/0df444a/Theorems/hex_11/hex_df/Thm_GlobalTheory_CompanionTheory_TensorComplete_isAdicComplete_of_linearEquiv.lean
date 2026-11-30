-- Prove2me | Theorems.hex_11.hex_df.Thm_GlobalTheory_CompanionTheory_TensorComplete_isAdicComplete_of_linearEquiv
-- name    : GlobalTheory.CompanionTheory.TensorComplete.isAdicComplete_of_linearEquiv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:17:02.856375+00:00
-- url     : https://prove2.me/theorems/11df3709-13f1-4276-ad81-1e582d094964
-- title:
--   Tensor Complete: is Adic Complete of linear Equiv
-- statement:
--   The Tensor Complete construction uses the is Adic Complete of linear Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsAdicCompleteOfPowSmulEqZero.lean#L54-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsAdicCompleteOfPowSmulEqZero.lean#L54-L68

import Mathlib
import Definitions.hex_00.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsAdicCompleteOfPowSmulEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TensorComplete
variable {A : Type} [CommRing A] (π : A)
variable {π}

theorem GlobalTheory.CompanionTheory.TensorComplete.isAdicComplete_of_linearEquiv {M M' : Type} [AddCommGroup M] [Module A M]
    [AddCommGroup M'] [Module A M'] (e : M ≃ₗ[A] M')
    (h : IsAdicComplete (Ideal.span {π}) M) : IsAdicComplete (Ideal.span {π}) M' := by sorry
