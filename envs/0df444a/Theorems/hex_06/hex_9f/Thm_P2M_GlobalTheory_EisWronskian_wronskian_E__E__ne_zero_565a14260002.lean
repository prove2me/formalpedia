-- Prove2me | Theorems.hex_06.hex_9f.Thm_P2M_GlobalTheory_EisWronskian_wronskian_E__E__ne_zero_565a14260002
-- name    : P2M_GlobalTheory_EisWronskian_wronskian_E__E__ne_zero_565a14260002
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:05:31.080501+00:00
-- url     : https://prove2.me/theorems/069fab81-01fb-4ce9-8c26-3fd94abc0ffc
-- title:
--   P2 M Global Theory Eis Wronskian wronskian E  E  ne zero 565a14260002: P2 M Global Theory Eis Wronskian wronskian E  E  ne zero 565a14260002
-- statement:
--   The P2 M Global Theory Eis Wronskian wronskian E  E  ne zero 565a14260002 construction uses the P2 M Global Theory Eis Wronskian wronskian E  E  ne zero 565a14260002 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EisensteinWronskianNeZero.lean#L162-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EisensteinWronskianNeZero.lean#L162-L168

import Mathlib
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe
import Definitions.hex_ed.hex_34.Def_ReciprocityTheory_DualLattices_HasSumNormalizedDeriv
import Definitions.hex_21.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EisensteinWronskianNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane hiding I
open Complex ModularForm ModularFormClass MatrixGroups Function Filter EisensteinSeries
open scoped Real Manifold Topology ModularForm
open GlobalTheory GlobalTheory.EisWronskian
local notation "𝕢" => Periodic.qParam
local notation "D" => Derivative.normalizedDerivOfComplex

theorem P2M_GlobalTheory_EisWronskian_wronskian_E__E__ne_zero_565a14260002 : ∀ τ : ℍ,
    2 * E₄ τ * deriv (⇑E₆ ∘ ofComplex) τ - 3 * E₆ τ * deriv (⇑E₄ ∘ ofComplex) τ ≠ 0 := by sorry

alias «GlobalTheory».«EisWronskian».«wronskian_E₄_E₆_ne_zero» := P2M_GlobalTheory_EisWronskian_wronskian_E__E__ne_zero_565a14260002
