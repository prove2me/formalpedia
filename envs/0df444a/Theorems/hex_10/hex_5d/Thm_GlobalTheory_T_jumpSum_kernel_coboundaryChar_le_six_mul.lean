-- Prove2me | Theorems.hex_10.hex_5d.Thm_GlobalTheory_T_jumpSum_kernel_coboundaryChar_le_six_mul
-- name    : GlobalTheory.T.jumpSum_kernel_coboundaryChar_le_six_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:37:44.994627+00:00
-- url     : https://prove2.me/theorems/105d7acc-3f6d-5ea4-9dd1-75e1c0d5cd4d
-- title:
--   T: jump Sum kernel coboundary Char le six mul
-- statement:
--   The T construction uses the jump Sum kernel coboundary Char le six mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/JumpSumKernelCoboundaryCharLeSixMulStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/JumpSumKernelCoboundaryCharLeSixMulStatement.lean#L6-L7

import Mathlib
import Definitions.hex_79.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JumpSumKernelCoboundaryCharLeSixMul
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_a3.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JumpSumKernelCoboundaryCharLeSixMulStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ValuativeRel GroundTheory.LocalField GlobalTheory.PMon.Ram
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.jumpSum_kernel_coboundaryChar_le_six_mul : ∀ (F L : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra F L] [ValuativeExtension F L] [FiniteDimensional F L] [IsGalois F L] (p E r : ℕ) (x : L) (a : (L ≃ₐ[F] L) → ℤ), p.Prime → 0 < E → OrdIs L p E → AxIn F L p → (∀ σ : L ≃ₐ[F] L, ∃ z ∈ 𝒪[L], σ x - x = (a σ : L) + (p : L) ^ r * z) → (∃ σ, ¬ (p : ℤ) ^ r ∣ a σ) → ∃ J : Subgroup (L ≃ₐ[F] L), (∀ σ, σ ∈ J ↔ (p : ℤ) ^ r ∣ a σ) ∧ jumpSum (wild F L) ⊤ J ≤ 6 * E := by sorry
