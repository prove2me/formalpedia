-- Prove2me | Theorems.hex_05.hex_56.Thm_UpperTheory_exists_idempotent_submonoid_isLocalization_atPrime
-- name    : UpperTheory.exists_idempotent_submonoid_isLocalization_atPrime
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:59:05.714973+00:00
-- url     : https://prove2.me/theorems/0556521e-64df-5ec1-b57e-837a7bd35c91
-- title:
--   Upper Theory: exists idempotent submonoid is Localization at Prime
-- statement:
--   The Upper Theory construction uses the exists idempotent submonoid is Localization at Prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsIdempotentSubmonoidIsLocalizationAtPrime.lean#L6-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsIdempotentSubmonoidIsLocalizationAtPrime.lean#L6-L42

import Mathlib
import Definitions.hex_58.hex_f0.Def_Development_EtaleCohomology_EtaleSheaves_BuildCut
import Definitions.hex_8b.hex_04.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsIdempotentSubmonoidIsLocalizationAtPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace LateralTheory.E.BuildCut

theorem UpperTheory.exists_idempotent_submonoid_isLocalization_atPrime :
    ∀ {W : Type} [CommRing W], ProdACF W → ∀ (q : PrimeSpectrum W),
        ∃ T : Submonoid W, (∀ s ∈ T, IsIdempotentElem s ∧ s ∉ q.asIdeal) ∧ IsLocalization T (Localization.AtPrime q.asIdeal) := by sorry
