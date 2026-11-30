-- Prove2me | Theorems.hex_40.hex_ae.Thm_GlobalTheory_T_exists_lagrange_resolvent_of_pGroup_faithful
-- name    : GlobalTheory.T.exists_lagrange_resolvent_of_pGroup_faithful
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:39:15.78266+00:00
-- url     : https://prove2.me/theorems/40ae2380-2b72-4708-b86d-e111a11f05cd
-- title:
--   T: exists lagrange resolvent of p Group faithful
-- statement:
--   The T construction uses the exists lagrange resolvent of p Group faithful property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsLagrangeResolventOfPGroupFaithfulStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsLagrangeResolventOfPGroupFaithfulStatement.lean#L7-L8

import Mathlib
import Definitions.hex_9f.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLagrangeResolventOfPGroupFaithful
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_eb.hex_37.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLagrangeResolventOfPGroupFaithfulStatement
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

theorem GlobalTheory.T.exists_lagrange_resolvent_of_pGroup_faithful : ∀ (L : Type) [Field L] (p : ℕ), p.Prime → ∀ (G : Type) [Group G] [MulSemiringAction G L] [Finite G] [Nontrivial G] [FaithfulSMul G L], IsPGroup p G → ∀ ζ : L, IsPrimitiveRoot ζ p → (∀ g : G, g • ζ = ζ) → ∃ (σ : G) (α : L), α ≠ 0 ∧ σ • α = ζ * α ∧ ∀ g : G, g • α ^ p = α ^ p := by sorry
