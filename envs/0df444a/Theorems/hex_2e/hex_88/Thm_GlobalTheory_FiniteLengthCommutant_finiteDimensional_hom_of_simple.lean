-- Prove2me | Theorems.hex_2e.hex_88.Thm_GlobalTheory_FiniteLengthCommutant_finiteDimensional_hom_of_simple
-- name    : GlobalTheory.FiniteLengthCommutant.finiteDimensional_hom_of_simple
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:31:49.086127+00:00
-- url     : https://prove2.me/theorems/2e88c83d-b91d-5cf6-b1e4-4013b420b961
-- title:
--   Finite Length Commutant: finite Dimensional hom of simple
-- statement:
--   The Finite Length Commutant construction uses the finite Dimensional hom of simple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalSpanCommutant.lean#L138-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalSpanCommutant.lean#L138-L153

import Mathlib
import Definitions.hex_12.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalSpanCommutant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FiniteLengthCommutant
variable {R : Type} [Ring R] [Algebra ℂ R]

theorem GlobalTheory.FiniteLengthCommutant.finiteDimensional_hom_of_simple (M : Type) [AddCommGroup M] [Module R M] [Module ℂ M] [IsScalarTower ℂ R M]
    [IsSimpleModule R M] (hM : Module.rank ℂ M ≤ Cardinal.aleph0)
    (N : Type) [AddCommGroup N] [Module R N] (hN : IsFiniteLength R N) :
    ∀ [Module ℂ N] [IsScalarTower ℂ R N], FiniteDimensional ℂ (M →ₗ[R] N) := by sorry
