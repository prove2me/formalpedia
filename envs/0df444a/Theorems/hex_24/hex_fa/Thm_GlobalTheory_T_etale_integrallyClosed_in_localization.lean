-- Prove2me | Theorems.hex_24.hex_fa.Thm_GlobalTheory_T_etale_integrallyClosed_in_localization
-- name    : GlobalTheory.T.etale_integrallyClosed_in_localization
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:34:17.555578+00:00
-- url     : https://prove2.me/theorems/24fa4ae9-a2ca-5111-912b-f7bff66f3530
-- title:
--   T: etale integrally Closed in localization
-- statement:
--   The T construction uses the etale integrally Closed in localization property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleIntegrallyClosedInLocalizationStatement.lean#L9-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleIntegrallyClosedInLocalizationStatement.lean#L9-L14

import Mathlib
import Definitions.hex_51.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleIntegrallyClosedInLocalization
import Mathlib
import Definitions.hex_34.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapMaximalIdealEqOrigin
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleIntegrallyClosedInLocalizationStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.etale_integrallyClosed_in_localization : ∀ (S E : Type) [CommRing S] [IsDomain S] [IsIntegrallyClosed S]
    [CommRing E] [Algebra S E] [Algebra.Etale S E] (M : Submonoid S), M ≤ nonZeroDivisors S →
    Function.Injective (algebraMap E (Localization (Algebra.algebraMapSubmonoid E M))) ∧
    ∀ x : Localization (Algebra.algebraMapSubmonoid E M), IsIntegral S x →
      x ∈ (algebraMap E (Localization (Algebra.algebraMapSubmonoid E M))).range := by sorry
