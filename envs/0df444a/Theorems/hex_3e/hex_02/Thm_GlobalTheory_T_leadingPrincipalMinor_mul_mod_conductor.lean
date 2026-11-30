-- Prove2me | Theorems.hex_3e.hex_02.Thm_GlobalTheory_T_leadingPrincipalMinor_mul_mod_conductor
-- name    : GlobalTheory.T.leadingPrincipalMinor_mul_mod_conductor
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:31:53.187284+00:00
-- url     : https://prove2.me/theorems/3e02b6c4-8475-40eb-9347-c5ea7eb46a80
-- title:
--   T: leading Principal Minor mul mod conductor
-- statement:
--   The T construction uses the leading Principal Minor mul mod conductor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LeadingPrincipalMinorMulModConductorStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LeadingPrincipalMinorMulModConductorStatement.lean#L6-L7

import Mathlib
import Definitions.hex_b5.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LeadingPrincipalMinorMulModConductor
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_de.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LeadingPrincipalMinorMulModConductorStatement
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

theorem GlobalTheory.T.leadingPrincipalMinor_mul_mod_conductor : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (ψ : Fin n → kˣ →* ℂˣ), Ordered ψ → ∀ m : Fin n, ¬ Triv (ψ m / nxt ψ m) 1 → (∀ a ∈ grp ψ, valuation k (minor a m) = 1) ∧ ∀ a ∈ grp ψ, ∀ b ∈ grp ψ, Triv (ψ m / nxt ψ m) (minor (a * b) m - minor a m * minor b m) := by sorry
