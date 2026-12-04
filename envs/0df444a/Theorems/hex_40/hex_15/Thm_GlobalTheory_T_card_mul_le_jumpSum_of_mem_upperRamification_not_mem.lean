-- Prove2me | Theorems.hex_40.hex_15.Thm_GlobalTheory_T_card_mul_le_jumpSum_of_mem_upperRamification_not_mem
-- name    : GlobalTheory.T.card_mul_le_jumpSum_of_mem_upperRamification_not_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T02:52:02.242928+00:00
-- url     : https://prove2.me/theorems/40151424-f7cf-5321-8287-8f27deded289
-- title:
--   T: card mul le jump Sum of mem upper Ramification not mem
-- statement:
--   The T construction uses the card mul le jump Sum of mem upper Ramification not mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CardMulLeJumpSumOfMemUpperRamificationNotMemStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CardMulLeJumpSumOfMemUpperRamificationNotMemStatement.lean#L6-L7

import Mathlib
import Definitions.hex_a3.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardMulLeJumpSumOfMemUpperRamificationNotMem
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_1b.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardMulLeJumpSumOfMemUpperRamificationNotMemStatement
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

theorem GlobalTheory.T.card_mul_le_jumpSum_of_mem_upperRamification_not_mem : ∀ (F L : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra F L] [ValuativeExtension F L] [FiniteDimensional F L] [IsGalois F L] (B : Subgroup (L ≃ₐ[F] L)) (v : ℝ), lowerRamificationGroup F L 0 = ⊤ → ∀ σ ∈ upperRamificationGroup F L v, σ ∉ B → (Nat.card (L ≃ₐ[F] L) : ℝ) * v ≤ (jumpSum (wild F L) ⊤ B : ℝ) := by sorry
