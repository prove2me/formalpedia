-- Prove2me | Theorems.hex_43.hex_bc.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnfoldingOperatorConditions_condO_of_addChar
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.UnfoldingOperatorConditions.condO_of_addChar
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T05:50:12.014855+00:00
-- url     : https://prove2.me/theorems/43bc3206-08e8-5be7-9bbf-b0b9d9d1d16e
-- title:
--   Unfolding Operator Conditions: cond O of add Char
-- statement:
--   The Unfolding Operator Conditions construction uses the cond O of add Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/UnfoldingOperatorConditions.lean#L69-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/UnfoldingOperatorConditions.lean#L69-L71

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f0.hex_06.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_UnfoldingOperatorConditions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.UnfoldingOperatorConditions
open Formalism.L2.Col Formalism.L2.Col.Loc
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.IndefiniteRowSideFullHecke.UnfoldingOperatorConditions.condO_of_addChar {K : Type} [Field K] (P : HeightOneSpectrum (𝓞 E)) (ψ : AddChar E K)
    (h1 : ∀ x, IntAt P x → ψ x = 1) (h2 : ψ ((qOf P : E)⁻¹) ≠ 1) (D : ℕ) : CondO P ψ D := by sorry
