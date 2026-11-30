-- Prove2me | Theorems.hex_08.hex_9f.Thm_GlobalTheory_T_saturated_lattice_quotient_count
-- name    : GlobalTheory.T.saturated_lattice_quotient_count
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:39:00.728298+00:00
-- url     : https://prove2.me/theorems/089fd13c-626d-4b8f-89d9-4bb136f071c0
-- title:
--   T: saturated lattice quotient count
-- statement:
--   The T construction uses the saturated lattice quotient count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/SaturatedLatticeQuotientCountStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/SaturatedLatticeQuotientCountStatement.lean#L5-L6

import Mathlib
import Definitions.hex_e1.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SaturatedLatticeQuotientCount
import Mathlib
import Definitions.hex_06.hex_97.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SaturatedLatticeQuotientCountStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.saturated_lattice_quotient_count : ∀ (Λ : Type) [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (B : LinearMap.BilinForm ℤ Λ), Function.Bijective B → (∀ x, B x x = 0) → ∀ W : Submodule ℤ Λ, (∀ (k : ℤ) x, k ≠ 0 → k • x ∈ W → x ∈ W) → (∀ N : ℕ, 0 < N → ∃ T : Set (W ⧸ LinearMap.range ((N : ℤ) • (LinearMap.id : W →ₗ[ℤ] W))), Nat.card (W ⧸ LinearMap.range ((N : ℤ) • (LinearMap.id : W →ₗ[ℤ] W))) * Nat.card T = N ^ Module.finrank ℤ Λ ∧ ∀ x y : W, Submodule.Quotient.mk x ∈ T → (N : ℤ) ∣ B x y) → ∀ x, (∀ y ∈ W, B x y = 0) → x ∈ W := by sorry
