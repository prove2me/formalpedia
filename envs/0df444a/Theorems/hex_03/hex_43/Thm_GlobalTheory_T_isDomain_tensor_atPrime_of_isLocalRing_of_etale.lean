-- Prove2me | Theorems.hex_03.hex_43.Thm_GlobalTheory_T_isDomain_tensor_atPrime_of_isLocalRing_of_etale
-- name    : GlobalTheory.T.isDomain_tensor_atPrime_of_isLocalRing_of_etale
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:47:47.173316+00:00
-- url     : https://prove2.me/theorems/03437a13-e819-50ff-bfed-01710dbc53ca
-- title:
--   T: is Domain tensor at Prime of is Local Ring of etale
-- statement:
--   The T construction uses the is Domain tensor at Prime of is Local Ring of etale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorLocalizationAtPrimeIsDomainOfIsLocalRingEtStatement.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorLocalizationAtPrimeIsDomainOfIsLocalRingEtStatement.lean#L8-L10

import Mathlib
import Definitions.hex_fb.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorLocalizationAtPrimeIsDomainOfIsLocalRingEt
import Mathlib
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_18.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorLocalizationAtPrimeIsDomainOfIsLocalRingEtStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isDomain_tensor_atPrime_of_isLocalRing_of_etale : ∀ (P R E : Type) [CommRing P] [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Algebra P R] [CommRing E] [Algebra P E] [Algebra.Etale P E] (Q : Ideal E) [Q.IsPrime],
    IsLocalRing (TensorProduct P R (Localization.AtPrime Q)) → IsDomain (TensorProduct P R (Localization.AtPrime Q)) := by sorry
