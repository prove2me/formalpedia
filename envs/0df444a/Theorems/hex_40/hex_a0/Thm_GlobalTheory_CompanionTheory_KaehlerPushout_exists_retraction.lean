-- Prove2me | Theorems.hex_40.hex_a0.Thm_GlobalTheory_CompanionTheory_KaehlerPushout_exists_retraction
-- name    : GlobalTheory.CompanionTheory.KaehlerPushout.exists_retraction
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:17:11.356882+00:00
-- url     : https://prove2.me/theorems/40a0e36b-c0d8-47cc-93f5-8dc037c83472
-- title:
--   Kaehler Pushout: exists retraction
-- statement:
--   The Kaehler Pushout construction uses the exists retraction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KaehlerPushoutSplit.lean#L8-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KaehlerPushoutSplit.lean#L8-L49

import Mathlib
import Definitions.hex_07.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KaehlerPushoutSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KaehlerPushout
open KaehlerDifferential

theorem GlobalTheory.CompanionTheory.KaehlerPushout.exists_retraction (K A B R : Type) [CommRing K] [CommRing A] [CommRing B] [CommRing R]
    [Algebra K A] [Algebra K B] [Algebra K R] [Algebra A R] [Algebra B R]
    [IsScalarTower K A R] [IsScalarTower K B R] [Algebra.IsPushout K B A R] :
    ∃ r : Ω[R⁄K] →ₗ[R] R ⊗[A] Ω[A⁄K],
      (∀ x, r (KaehlerDifferential.mapBaseChange K A R x) = x) ∧
      (∀ y, r (KaehlerDifferential.mapBaseChange K B R y) = 0) := by sorry
