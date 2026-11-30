-- Prove2me | Theorems.hex_45.hex_5e.Thm_GlobalTheory_CompanionTheory_KaehlerPushout_range_sup_range
-- name    : GlobalTheory.CompanionTheory.KaehlerPushout.range_sup_range
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:16:58.147649+00:00
-- url     : https://prove2.me/theorems/455e6c93-0aad-5486-8847-f6234e06454f
-- title:
--   Kaehler Pushout: range sup range
-- statement:
--   The Kaehler Pushout construction uses the range sup range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KaehlerPushoutSplit.lean#L51-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KaehlerPushoutSplit.lean#L51-L75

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

theorem GlobalTheory.CompanionTheory.KaehlerPushout.range_sup_range (K A B R : Type) [CommRing K] [CommRing A] [CommRing B] [CommRing R]
    [Algebra K A] [Algebra K B] [Algebra K R] [Algebra A R] [Algebra B R]
    [IsScalarTower K A R] [IsScalarTower K B R] [h : Algebra.IsPushout K A B R] :
    LinearMap.range (KaehlerDifferential.mapBaseChange K A R) ⊔
      LinearMap.range (KaehlerDifferential.mapBaseChange K B R) = ⊤ := by sorry
