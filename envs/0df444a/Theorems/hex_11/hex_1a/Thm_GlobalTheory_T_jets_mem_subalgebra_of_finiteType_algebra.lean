-- Prove2me | Theorems.hex_11.hex_1a.Thm_GlobalTheory_T_jets_mem_subalgebra_of_finiteType_algebra
-- name    : GlobalTheory.T.jets_mem_subalgebra_of_finiteType_algebra
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:04:02.103146+00:00
-- url     : https://prove2.me/theorems/111aaa8f-dc52-4628-8873-38fdfefa182c
-- title:
--   T: jets mem subalgebra of finite Type algebra
-- statement:
--   The T construction uses the jets mem subalgebra of finite Type algebra property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/JetsMemSubalgebraOfFiniteTypeAlgebraStatement.lean#L5-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/JetsMemSubalgebraOfFiniteTypeAlgebraStatement.lean#L5-L7

import Mathlib
import Definitions.hex_7c.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JetsMemSubalgebraOfFiniteTypeAlgebra
import Definitions.hex_f6.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JetsMemSubalgebraOfFiniteTypeAlgebraStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.jets_mem_subalgebra_of_finiteType_algebra : ∀ (k A R : Type) [Field k] [CommRing A] [Algebra k A] [Algebra.FiniteType k A] [CommRing R] [Algebra k R] (N : ℕ) (Δ : ℕ → A →ₗ[k] R), Δ 0 1 = 1 → (∀ l, ∀ u w : A, Δ l (u * w) = ∑ p ∈ Finset.range (l + 1), l.choose p • (Δ p u * Δ (l - p) w)) →
 ∃ T : Finset R, ∀ S : Subalgebra k R, (∀ t ∈ T, t ∈ S) → ∀ l < N, ∀ u, Δ l u ∈ S := by sorry
