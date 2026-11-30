-- Prove2me | Theorems.hex_1b.hex_8c.Thm_P2M_GlobalTheory_T_finite_quadratic_characters_in_adjoint__8f39c10363ee
-- name    : P2M_GlobalTheory_T_finite_quadratic_characters_in_adjoint__8f39c10363ee
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T04:16:55.389084+00:00
-- url     : https://prove2.me/theorems/1b8c5164-b0f9-44e6-bc6e-7ca73eebb723
-- title:
--   P2 M Global Theory T finite quadratic characters in adjoint  8f39c10363ee: P2 M Global Theory T finite quadratic characters in adjoint  8f39c10363ee
-- statement:
--   The P2 M Global Theory T finite quadratic characters in adjoint  8f39c10363ee construction uses the P2 M Global Theory T finite quadratic characters in adjoint  8f39c10363ee property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/FiniteQuadraticCharactersInAdjointStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/FiniteQuadraticCharactersInAdjointStatement.lean#L6-L7

import Mathlib
import Definitions.hex_49.hex_70.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FiniteQuadraticCharactersInAdjoint
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_d7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FiniteQuadraticCharactersInAdjointStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.N
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_finite_quadratic_characters_in_adjoint__8f39c10363ee : ∀ (Γ k : Type) [Group Γ] [Field k] [CharZero k] (n : ℕ) (r : Γ →* GL (Fin n) k), Set.Finite {χ : Γ →* ℤˣ | ∃ X : Matrix (Fin n) (Fin n) k, X ≠ 0 ∧ ∀ g, ((r g : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) * X = ((χ g : ℤ) : k) • (X * ((r g : GL (Fin n) k) : Matrix (Fin n) (Fin n) k))} := by sorry

alias «GlobalTheory».«T».«finite_quadratic_characters_in_adjoint'» := P2M_GlobalTheory_T_finite_quadratic_characters_in_adjoint__8f39c10363ee
