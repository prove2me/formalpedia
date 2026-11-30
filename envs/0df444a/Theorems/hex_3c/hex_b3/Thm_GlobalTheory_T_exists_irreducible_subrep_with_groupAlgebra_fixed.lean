-- Prove2me | Theorems.hex_3c.hex_b3.Thm_GlobalTheory_T_exists_irreducible_subrep_with_groupAlgebra_fixed
-- name    : GlobalTheory.T.exists_irreducible_subrep_with_groupAlgebra_fixed
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T07:05:18.866593+00:00
-- url     : https://prove2.me/theorems/3cb39201-5af8-560c-8406-90faec0ea6cc
-- title:
--   T: exists irreducible subrep with group Algebra fixed
-- statement:
--   The T construction uses the exists irreducible subrep with group Algebra fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsIrreducibleSubrepWithGroupAlgebraFixedStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsIrreducibleSubrepWithGroupAlgebraFixedStatement.lean#L5-L6

import Mathlib
import Definitions.hex_ab.hex_25.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIrreducibleSubrepWithGroupAlgebraFixed
import Definitions.hex_27.hex_19.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIrreducibleSubrepWithGroupAlgebraFixedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_irreducible_subrep_with_groupAlgebra_fixed : ∀ (G G' W : Type) [Group G] [Finite G] [Fintype G'] [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ G W) (i : G' → G) (c : G' → ℂ) (x : W), x ≠ 0 → ∑ g, c g • ρ (i g) x = x → ∃ U : Subrepresentation ρ, FiniteDimensional ℂ U.toSubmodule ∧ U.toRepresentation.IsIrreducible ∧ ∃ y : U.toSubmodule, y ≠ 0 ∧ ∑ g, c g • U.toRepresentation (i g) y = y := by sorry
