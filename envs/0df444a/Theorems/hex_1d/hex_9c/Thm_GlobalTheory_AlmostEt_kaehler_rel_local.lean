-- Prove2me | Theorems.hex_1d.hex_9c.Thm_GlobalTheory_AlmostEt_kaehler_rel_local
-- name    : GlobalTheory.AlmostEt.kaehler_rel_local
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:15:43.801014+00:00
-- url     : https://prove2.me/theorems/1d9ce901-56b9-4200-a43e-3bca2afa6d6f
-- title:
--   Almost Et: kaehler rel local
-- statement:
--   The Almost Et construction uses the kaehler rel local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KaehlerRelationOfDerivationOnLargeSubalgebra.lean#L31-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KaehlerRelationOfDerivationOnLargeSubalgebra.lean#L31-L59

import Mathlib
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne
import Definitions.hex_30.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KaehlerRelationOfDerivationOnLargeSubalgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AlmostEt
open Finsupp

theorem GlobalTheory.AlmostEt.kaehler_rel_local : ∀ (A S : Type) [CommRing A] [CommRing S] [Algebra A S] (n : ℕ)
    (x y : Fin n → S), ∑ i, x i • KaehlerDifferential.D A S (y i) = 0 →
    ∃ T : Finset S, ∀ C : Subalgebra A S, (↑T : Set S) ⊆ C → (∀ i, y i ∈ C) →
      ∀ (M : Type) [AddCommGroup M] [Module S M] (D : S → M), IsDerOn C D →
        ∑ i, x i • D (y i) = 0 := by sorry
