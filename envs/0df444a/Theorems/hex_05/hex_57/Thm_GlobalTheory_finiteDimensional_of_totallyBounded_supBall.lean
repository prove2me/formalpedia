-- Prove2me | Theorems.hex_05.hex_57.Thm_GlobalTheory_finiteDimensional_of_totallyBounded_supBall
-- name    : GlobalTheory.finiteDimensional_of_totallyBounded_supBall
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:36:04.411476+00:00
-- url     : https://prove2.me/theorems/05575510-9615-588f-9ba3-e640ea239179
-- title:
--   Global Theory: finite Dimensional of totally Bounded sup Ball
-- statement:
--   The Global Theory construction uses the finite Dimensional of totally Bounded sup Ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalOfTotallyBoundedSupNormBall.lean#L6-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalOfTotallyBoundedSupNormBall.lean#L6-L78

import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
import Definitions.hex_da.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalOfTotallyBoundedSupNormBall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCF Topology
open GlobalTheory

theorem GlobalTheory.finiteDimensional_of_totallyBounded_supBall :
    ∀ (T : Type) (V : Submodule ℂ (T → ℂ)) (B : Set T), (∀ φ ∈ V, (∀ x ∈ B, φ x = 0) → φ = 0) →
      (∀ φ ∈ V, ∃ M : ℝ, ∀ x ∈ B, ‖φ x‖ ≤ M) →
      (∀ ε : ℝ, 0 < ε → ∃ F : Finset (T → ℂ), ∀ φ ∈ V, (∀ x ∈ B, ‖φ x‖ ≤ 1) →
        ∃ ψ ∈ F, ∀ x ∈ B, ‖φ x - ψ x‖ ≤ ε) → FiniteDimensional ℂ V := by sorry
