-- Prove2me | Theorems.hex_32.hex_6c.Thm_GlobalTheory_EtaleNormalLoc_isIntegrallyClosedIn_localization
-- name    : GlobalTheory.EtaleNormalLoc.isIntegrallyClosedIn_localization
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:11:45.050615+00:00
-- url     : https://prove2.me/theorems/326c640e-6b5e-5b9e-8927-b7d9cc9b0af3
-- title:
--   Etale Normal Loc: is Integrally Closed In localization
-- statement:
--   The Etale Normal Loc construction uses the is Integrally Closed In localization property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleIntegrallyClosedInLocalization.lean#L9-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleIntegrallyClosedInLocalization.lean#L9-L25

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

theorem GlobalTheory.EtaleNormalLoc.isIntegrallyClosedIn_localization (S : Type) [CommRing S] [IsDomain S]
    [IsIntegrallyClosed S] (M : Submonoid S) (hM : M ≤ nonZeroDivisors S) :
    IsIntegrallyClosedIn S (Localization M) := by sorry
