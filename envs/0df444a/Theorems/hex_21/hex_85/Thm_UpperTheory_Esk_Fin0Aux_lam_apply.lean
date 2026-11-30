-- Prove2me | Theorems.hex_21.hex_85.Thm_UpperTheory_Esk_Fin0Aux_lam_apply
-- name    : UpperTheory.Esk.Fin0Aux.lam_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:09:04.293848+00:00
-- url     : https://prove2.me/theorems/21855892-cb90-4f7c-869b-ca748abb2224
-- title:
--   Fin0 Aux: lam apply
-- statement:
--   The Fin0 Aux construction uses the lam apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/FiniteSystemProof.lean#L63-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/FiniteSystemProof.lean#L63-L65

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_1b.hex_5a.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_FiniteSystemProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped NNReal
open UpperTheory UpperTheory.Esk UpperTheory.Esk.Fin0Aux

theorem UpperTheory.Esk.Fin0Aux.lam_apply {J : Type} (S : Finset (J → ℂ)) (a : (J → ℂ) → ℂ) (g : (J → ℂ) → ℂ) :
    lam S a g = ∑ s ∈ S, a s * g s := by sorry
