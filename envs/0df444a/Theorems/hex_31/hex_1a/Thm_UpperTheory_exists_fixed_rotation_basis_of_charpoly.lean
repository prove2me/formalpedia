-- Prove2me | Theorems.hex_31.hex_1a.Thm_UpperTheory_exists_fixed_rotation_basis_of_charpoly
-- name    : UpperTheory.exists_fixed_rotation_basis_of_charpoly
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:31:20.633543+00:00
-- url     : https://prove2.me/theorems/311a3f7b-cd4c-45c6-8635-fa288e35c30d
-- title:
--   Upper Theory: exists fixed rotation basis of charpoly
-- statement:
--   The Upper Theory construction uses the exists fixed rotation basis of charpoly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/ExistsFixedRotationBasisOfCharpoly.lean#L34-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/ExistsFixedRotationBasisOfCharpoly.lean#L34-L182

import Mathlib
import Definitions.hex_39.hex_49.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsFixedRotationBasisOfCharpoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix

theorem UpperTheory.exists_fixed_rotation_basis_of_charpoly :
    ∀ (K : Type) [Field K] [CharZero K] (τ : K), τ ^ 2 - 4 ≠ 0 → ∀ M : Matrix (Fin 3) (Fin 3) K,
        M.charpoly = (Polynomial.X - 1) * (Polynomial.X ^ 2 - Polynomial.C τ * Polynomial.X + 1) →
        ∃ e v : Fin 3 → K, M *ᵥ e = e ∧ M *ᵥ (M *ᵥ v) = τ • (M *ᵥ v) - v ∧ (Matrix.of ![e, v, M *ᵥ v]).det ≠ 0 := by sorry
