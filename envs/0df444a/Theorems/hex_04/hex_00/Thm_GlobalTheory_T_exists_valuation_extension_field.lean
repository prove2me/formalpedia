-- Prove2me | Theorems.hex_04.hex_00.Thm_GlobalTheory_T_exists_valuation_extension_field
-- name    : GlobalTheory.T.exists_valuation_extension_field
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:48:02.871486+00:00
-- url     : https://prove2.me/theorems/040070e0-355c-5d22-94f7-c3c2e41c4230
-- title:
--   T: exists valuation extension field
-- statement:
--   The T construction uses the exists valuation extension field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsValuationExtensionFieldStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsValuationExtensionFieldStatement.lean#L8-L9

import Mathlib
import Definitions.hex_f1.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsValuationExtensionField
import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_10.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsValuationExtensionFieldStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.CompHt GlobalTheory.AllWt
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_valuation_extension_field : ∀ (F F' : IntermediateField ℚ ℂ) (hle : F ≤ F'), FiniteDimensional ℚ F' → ∀ (W : ValuationSubring ℂ) (K : Type) [Field K] [IsAlgClosed K] (O : ValuationSubring K) (g : F →+* K), (∀ x : F, (x : ℂ) ∈ W ↔ g x ∈ O) → ∃ g' : F' →+* K, (∀ x : F, g' (IntermediateField.inclusion hle x) = g x) ∧ ∀ x : F', (x : ℂ) ∈ W → g' x ∈ O := by sorry
