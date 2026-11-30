-- Prove2me | Theorems.hex_31.hex_bb.Thm_GlobalTheory_T_exists_le_of_essEtaleLocal_directed
-- name    : GlobalTheory.T.exists_le_of_essEtaleLocal_directed
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:21:21.106805+00:00
-- url     : https://prove2.me/theorems/31bb124b-ad95-4474-bcff-6d1eaa9ab5df
-- title:
--   T: exists le of ess Etale Local directed
-- statement:
--   The T construction uses the exists le of ess Etale Local directed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EssEtaleLocalLeOfDirectedStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EssEtaleLocalLeOfDirectedStatement.lean#L5-L6

import Mathlib
import Definitions.hex_0a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EssEtaleLocalLeOfDirected
import Definitions.hex_d3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EssEtaleLocalLeOfDirectedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_le_of_essEtaleLocal_directed : ∀ (R T : Type) [CommRing R] [CommRing T] [Algebra R T] (U : Subalgebra R T) (μ : Type) [Preorder μ] [IsDirected μ (· ≤ ·)] [Nonempty μ] (V : μ → Subalgebra R T), Monotone V → (∀ x ∈ U, ∃ m, x ∈ V m) → (∀ m, ∀ x ∈ V m, ∀ y ∈ U, x * y = 1 → ∃ z ∈ V m, x * z = 1) → ∀ (W : Subalgebra R T), W ≤ U → (∃ (A : Type) (_ : CommRing A) (_ : Algebra R A) (_ : Algebra.Etale R A) (q : Ideal A) (_ : q.IsPrime), Nonempty (Localization.AtPrime q ≃ₐ[R] W)) → ∃ m, W ≤ V m := by sorry
