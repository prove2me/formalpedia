-- Prove2me | Theorems.hex_1f.hex_b2.Thm_GlobalTheory_T_harishChandraInductionGL_trivial_orthogonal_hyperplaneFixer
-- name    : GlobalTheory.T.harishChandraInductionGL_trivial_orthogonal_hyperplaneFixer
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:32:06.679422+00:00
-- url     : https://prove2.me/theorems/1fb2b0b1-81ef-5641-ac93-e3712968798e
-- title:
--   T: harish Chandra Induction GL trivial orthogonal hyperplane Fixer
-- statement:
--   The T construction uses the harish Chandra Induction GL trivial orthogonal hyperplane Fixer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraInductionGLTrivialOrthogonalHyperplStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraInductionGLTrivialOrthogonalHyperplStatement.lean#L7-L8

import Mathlib
import Definitions.hex_42.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInductionGLTrivialOrthogonalHyperpl
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInductionGLTrivialOrthogonalHyperplStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.harishChandraInductionGL_trivial_orthogonal_hyperplaneFixer : ∀ (F : Type) [Field F] [Finite F], ∀ (a b n : ℕ), n = a + b → 0 < b → ∀ (α : GL (Fin a) F → ℂ) (Y : GL (Fin n) F → ℂ), IsChar ℂ ℂ Y → HFree Y → ∑ᶠ x, hc a b α (fun _ => 1) n x * star (Y x) = 0 := by sorry
