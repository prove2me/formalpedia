-- Prove2me | Theorems.hex_2e.hex_49.Thm_GlobalTheory_EtaleNormalLoc_etale_integrallyClosed_localization
-- name    : GlobalTheory.EtaleNormalLoc.etale_integrallyClosed_localization
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:13:53.619613+00:00
-- url     : https://prove2.me/theorems/2e4916d6-5403-5a10-8b9f-1fe469e712a8
-- title:
--   Etale Normal Loc: etale integrally Closed localization
-- statement:
--   The Etale Normal Loc construction uses the etale integrally Closed localization property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleIntegrallyClosedInLocalization.lean#L27-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleIntegrallyClosedInLocalization.lean#L27-L77

import Mathlib
import Definitions.hex_34.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapMaximalIdealEqOrigin
import Definitions.hex_51.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleIntegrallyClosedInLocalization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
open GlobalTheory.LocAcyc GlobalTheory.KeyOriginNoeth GlobalTheory.KeyOriginBC
open GlobalTheory GlobalTheory.EtaleNormalLoc

theorem GlobalTheory.EtaleNormalLoc.etale_integrallyClosed_localization : ∀ (S E : Type) [CommRing S] [IsDomain S] [IsIntegrallyClosed S]
    [CommRing E] [Algebra S E] [Algebra.Etale S E] (M : Submonoid S), M ≤ nonZeroDivisors S →
    Function.Injective (algebraMap E (Localization (Algebra.algebraMapSubmonoid E M))) ∧
    ∀ x : Localization (Algebra.algebraMapSubmonoid E M), IsIntegral S x →
      x ∈ (algebraMap E (Localization (Algebra.algebraMapSubmonoid E M))).range := by sorry
