-- Prove2me | Theorems.hex_20.hex_e2.Thm_GlobalTheory_atPrime_tensor_isDomain_isIntegrallyClosed_faithfulSMul
-- name    : GlobalTheory.atPrime_tensor_isDomain_isIntegrallyClosed_faithfulSMul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:44:16.359362+00:00
-- url     : https://prove2.me/theorems/20e2df4d-cf74-4221-b918-9597da608013
-- title:
--   Global Theory: at Prime tensor is Domain is Integrally Closed faithful SMul
-- statement:
--   The Global Theory construction uses the at Prime tensor is Domain is Integrally Closed faithful SMul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AtPrimeTensorIsDomainIsIntegrallyClosedFaithfulS.lean#L6-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AtPrimeTensorIsDomainIsIntegrallyClosedFaithfulS.lean#L6-L38

import Mathlib
import Definitions.hex_4a.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AtPrimeTensorIsDomainIsIntegrallyClosedFaithfulS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory

theorem GlobalTheory.atPrime_tensor_isDomain_isIntegrallyClosed_faithfulSMul : ∀ (R A : Type) [CommRing R] [IsDomain R] [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Algebra R A] [FaithfulSMul R A] (p : Ideal R) [p.IsPrime], IsDomain (TensorProduct R (Localization.AtPrime p) A) ∧ IsIntegrallyClosed (TensorProduct R (Localization.AtPrime p) A) ∧ FaithfulSMul (Localization.AtPrime p) (TensorProduct R (Localization.AtPrime p) A) := by sorry
