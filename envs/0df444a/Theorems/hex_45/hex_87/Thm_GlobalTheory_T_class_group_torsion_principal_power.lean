-- Prove2me | Theorems.hex_45.hex_87.Thm_GlobalTheory_T_class_group_torsion_principal_power
-- name    : GlobalTheory.T.class_group_torsion_principal_power
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:15:34.180842+00:00
-- url     : https://prove2.me/theorems/458799a3-a4f1-4fda-8829-6ddabcaf3502
-- title:
--   T: class group torsion principal power
-- statement:
--   The T construction uses the class group torsion principal power property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClassGroupTorsionPrincipalPowerStatement.lean#L6-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClassGroupTorsionPrincipalPowerStatement.lean#L6-L11

import Mathlib
import Definitions.hex_19.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassGroupTorsionPrincipalPower
import Mathlib
import Definitions.hex_75.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassGroupTorsionPrincipalPowerStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.class_group_torsion_principal_power : ∀ (A K : Type) [CommRing A] [IsDomain A] [Module.Finite ℤ A]
    [Field K] [Algebra A K] [IsFractionRing A K] (M : ℤ), M ≠ 0 →
    (∀ I J : Submodule A K, I * J = 1 →
      ∃ x : K, x ≠ 0 ∧ Submodule.span A {x} * I ≤ 1 ∧ (M : K) ∈ Submodule.span A {x} * I) →
    ∀ I J : Submodule A K, I * J = 1 → ∃ e : ℕ, 0 < e ∧ ∃ x : K, I ^ e = Submodule.span A {x} := by sorry
