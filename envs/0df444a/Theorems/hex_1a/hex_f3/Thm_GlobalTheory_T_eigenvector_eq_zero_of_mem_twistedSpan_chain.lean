-- Prove2me | Theorems.hex_1a.hex_f3.Thm_GlobalTheory_T_eigenvector_eq_zero_of_mem_twistedSpan_chain
-- name    : GlobalTheory.T.eigenvector_eq_zero_of_mem_twistedSpan_chain
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:18:56.475553+00:00
-- url     : https://prove2.me/theorems/1af3e22a-54fa-461a-b2b7-a6d26b33364c
-- title:
--   T: eigenvector eq zero of mem twisted Span chain
-- statement:
--   The T construction uses the eigenvector eq zero of mem twisted Span chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EigenvectorEqZeroOfMemTwistedSpanChainStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EigenvectorEqZeroOfMemTwistedSpanChainStatement.lean#L6-L7

import Mathlib
import Definitions.hex_ca.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EigenvectorEqZeroOfMemTwistedSpanChain
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_6f.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EigenvectorEqZeroOfMemTwistedSpanChainStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PsType
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.eigenvector_eq_zero_of_mem_twistedSpan_chain : ∀ (G V : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V), IsSmooth π → ∀ (J : Set G) (N : ℕ → Set G) (θ : G → ℂ) (z : G), Datum J θ → (∀ m, Datum (N m) (fun _ => 1)) → Monotone N → (∀ y ∈ N 0, y ∈ J ∧ θ y = 1) → (∀ m y, y ∈ N (m + 1) ↔ z * y * z⁻¹ ∈ N m) → (∀ y ∈ N 1, (y ∈ J ∧ θ y = 1) ∨ ∃ j ∈ J, y * j * y⁻¹ ∈ J ∧ θ j ≠ θ (y * j * y⁻¹)) → (∀ j ∈ J, ∃ y ∈ N 0, z⁻¹ * (y⁻¹ * j) * z ∈ J ∧ θ (z⁻¹ * (y⁻¹ * j) * z) = θ j) → ∀ (m : ℕ) (u : V), u ∈ aug π (N m) (fun _ => 1) → IsEig π J θ u → u = 0 := by sorry
