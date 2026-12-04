-- Prove2me | Theorems.hex_43.hex_80.Thm_GlobalTheory_isDomain_isIntegrallyClosed_of_adicCompletion
-- name    : GlobalTheory.isDomain_isIntegrallyClosed_of_adicCompletion
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:51:02.987854+00:00
-- url     : https://prove2.me/theorems/43804963-f113-5a6d-8c62-2418ac4295e9
-- title:
--   Global Theory: is Domain is Integrally Closed of adic Completion
-- statement:
--   The Global Theory construction uses the is Domain is Integrally Closed of adic Completion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DomainIntegrallyClosedOfCompletion.lean#L7-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DomainIntegrallyClosedOfCompletion.lean#L7-L45

import Mathlib
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_ae.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DomainIntegrallyClosedOfCompletion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Toroidal TensorProduct
open GlobalTheory

theorem GlobalTheory.isDomain_isIntegrallyClosed_of_adicCompletion :
    ∀ (T : Type) [CommRing T] [IsLocalRing T] [IsNoetherianRing T],
      IsDomain (AdicCompletion (maximalIdeal T) T) → IsIntegrallyClosed (AdicCompletion (maximalIdeal T) T) →
        IsDomain T ∧ IsIntegrallyClosed T := by sorry
