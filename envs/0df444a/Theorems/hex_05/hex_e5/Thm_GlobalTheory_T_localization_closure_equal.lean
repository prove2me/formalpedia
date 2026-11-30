-- Prove2me | Theorems.hex_05.hex_e5.Thm_GlobalTheory_T_localization_closure_equal
-- name    : GlobalTheory.T.localization_closure_equal
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:29:39.497834+00:00
-- url     : https://prove2.me/theorems/05e55525-eb48-44cf-923d-26691e6f2e4e
-- title:
--   T: localization closure equal
-- statement:
--   The T construction uses the localization closure equal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LocalizationClosureEqualStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LocalizationClosureEqualStatement.lean#L7-L8

import Mathlib
import Definitions.hex_9c.hex_75.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalizationClosureEqual
import Mathlib
import Definitions.hex_f0.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUnitOfSumEqOne
import Definitions.hex_d6.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalizationClosureEqualStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Sm GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.localization_closure_equal : ∀ {K : Type} [Field K] {Q : Type} [Fintype Q] (A B : Subring K) (t : Q → K), (∀ q, t q ≠ 0) → (∀ q, t q ∈ A) → (∀ q, (t q)⁻¹ ∈ B) → A ≤ Subring.closure ((B : Set K) ∪ Set.range t) → B ≤ Subring.closure ((A : Set K) ∪ Set.range fun q => (t q)⁻¹) → locSub A (∏ q, t q) = locSub B (∏ q, t q)⁻¹ := by sorry
