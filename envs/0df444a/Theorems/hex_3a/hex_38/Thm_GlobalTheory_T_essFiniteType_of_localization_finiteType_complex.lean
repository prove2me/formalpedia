-- Prove2me | Theorems.hex_3a.hex_38.Thm_GlobalTheory_T_essFiniteType_of_localization_finiteType_complex
-- name    : GlobalTheory.T.essFiniteType_of_localization_finiteType_complex
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T17:07:50.667059+00:00
-- url     : https://prove2.me/theorems/3a38dd65-8d98-5fac-a7b1-fb132fbb74b1
-- title:
--   T: ess Finite Type of localization finite Type complex
-- statement:
--   The T construction uses the ess Finite Type of localization finite Type complex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EssFiniteTypeOfLocalizationFiniteTypeComplexStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EssFiniteTypeOfLocalizationFiniteTypeComplexStatement.lean#L12-L13

import Mathlib
import Definitions.hex_7a.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EssFiniteTypeOfLocalizationFiniteTypeComplex
import Mathlib
import Definitions.hex_ee.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldMapCompConstFn
import Definitions.hex_fd.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NadelVanishingCanonicalAddBoundary
import Definitions.hex_3a.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EssFiniteTypeOfLocalizationFiniteTypeComplexStatement
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy
open Polynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.essFiniteType_of_localization_finiteType_complex : ∀ (K : Type) [Field K] (c : ℂ →+* K) (R : Subring K) (hcR : ∀ a, c a ∈ R) (E : ValuationSubring K) (hcE : ∀ a, c a ∈ E), R ≤ E.toSubring → (c.codRestrict R hcR).FiniteType → (∀ e ∈ E, ∃ a ∈ R, ∃ s ∈ R, s⁻¹ ∈ E ∧ e = a / s) → (c.codRestrict E hcE).EssFiniteType := by sorry
