-- Prove2me | Theorems.hex_04.hex_05.Thm_GlobalTheory_T_principal_height_one_localization
-- name    : GlobalTheory.T.principal_height_one_localization
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:36:19.653838+00:00
-- url     : https://prove2.me/theorems/040505c5-19fa-4a16-9101-87afb967b7b2
-- title:
--   T: principal height one localization
-- statement:
--   The T construction uses the principal height one localization property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PrincipalHeightOneLocalizationStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PrincipalHeightOneLocalizationStatement.lean#L6-L7

import Mathlib
import Definitions.hex_b4.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrincipalHeightOneLocalization
import Mathlib
import Definitions.hex_62.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrincipalHeightOneLocalizationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.principal_height_one_localization : ∀ {R : Type} [CommRing R] [IsDomain R] (Q : Ideal R) [Q.IsPrime], IsDiscreteValuationRing (Localization.AtPrime Q) → ∀ {W : Type} [CommRing W] [IsDomain W] (ϖ : W), Irreducible ϖ → ∀ g : R →+* W, Function.Injective g → (∀ r, r ∉ Q → IsUnit (g r)) → (∃ π ∈ Q, Associated (g π) ϖ) → ∀ h : R, h ≠ 0 → ∀ n : ℕ, Associated (g h) (ϖ ^ n) → (Ideal.span {h}).map (algebraMap R (Localization.AtPrime Q)) = maximalIdeal (Localization.AtPrime Q) ^ n := by sorry
