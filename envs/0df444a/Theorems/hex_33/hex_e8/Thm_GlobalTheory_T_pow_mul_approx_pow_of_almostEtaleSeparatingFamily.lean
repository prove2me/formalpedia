-- Prove2me | Theorems.hex_33.hex_e8.Thm_GlobalTheory_T_pow_mul_approx_pow_of_almostEtaleSeparatingFamily
-- name    : GlobalTheory.T.pow_mul_approx_pow_of_almostEtaleSeparatingFamily
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:42:46.984715+00:00
-- url     : https://prove2.me/theorems/33e84a13-f9ff-5b4f-add5-c3d9bc9cfb51
-- title:
--   T: pow mul approx pow of almost Etale Separating Family
-- statement:
--   The T construction uses the pow mul approx pow of almost Etale Separating Family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PowMulApproxPowOfAlmostEtaleSeparatingFamilyStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PowMulApproxPowOfAlmostEtaleSeparatingFamilyStatement.lean#L7-L8

import Mathlib
import Definitions.hex_e8.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowMulApproxPowOfAlmostEtaleSeparatingFamily
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_5f.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowMulApproxPowOfAlmostEtaleSeparatingFamilyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt
open scoped NNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.pow_mul_approx_pow_of_almostEtaleSeparatingFamily : ∀ (L : Type) [Field L] (v : Valuation L ℝ≥0) (p : ℕ), p.Prime → ∀ (G : Type) [Group G] [MulSemiringAction G L], (∀ (g : G) (x : L), v (g • x) = v x) → ∀ (N : Subgroup G) [Fintype (G ⧸ N)] (θ : ℝ≥0), θ ≤ 1 → (∀ u ∈ Fix L (⊤ : Subgroup G), ∃ w ∈ Fix L (⊤ : Subgroup G), v (u - w ^ p) ≤ θ * v u) → ∀ (n : ℕ) (a b : Fin n → L) (c : L), IsSep v N a b c → ∀ x ∈ Fix L N, v x ≤ 1 → ∃ w ∈ Fix L N, v (c ^ p * x - w ^ p) ≤ max θ (v (p : L)) := by sorry
