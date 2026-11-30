-- Prove2me | Theorems.hex_48.hex_86.Thm_GlobalTheory_T_exists_rankOne_corner_principalSeriesCongruence
-- name    : GlobalTheory.T.exists_rankOne_corner_principalSeriesCongruence
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:04:29.720552+00:00
-- url     : https://prove2.me/theorems/48866e99-6ad8-4ce2-9db3-c670854b1e85
-- title:
--   T: exists rank One corner principal Series Congruence
-- statement:
--   The T construction uses the exists rank One corner principal Series Congruence property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsRankOneCornerPrincipalSeriesCongruenceStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsRankOneCornerPrincipalSeriesCongruenceStatement.lean#L6-L7

import Mathlib
import Definitions.hex_02.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRankOneCornerPrincipalSeriesCongruence
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_80.hex_42.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRankOneCornerPrincipalSeriesCongruenceStatement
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

theorem GlobalTheory.T.exists_rankOne_corner_principalSeriesCongruence : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (ψ : Fin n → kˣ →* ℂˣ), Ordered ψ → ∀ x ∈ KO k (Fin n), ∀ a b : Fin n, a < b → ¬ Triv (ψ a / ψ b) (x.val a b) → (∀ j, b < j → Triv (ψ a / ψ j) (x.val a j)) → ∃ j ∈ grp ψ, ∃ (u : kˣ) (s : k), valuation k (u : k) = 1 ∧ valuation k s ≤ 1 ∧ s * x.val a b = (u : k) - 1 ∧ ψ a u ≠ ψ b u ∧ theta ψ j = (ψ b u : ℂ) ∧ x * j * x⁻¹ ∈ KO k (Fin n) ∧ (x * j * x⁻¹).val = 1 + Matrix.vecMulVec (fun i => s * x.val i b) (Pi.single a 1) := by sorry
