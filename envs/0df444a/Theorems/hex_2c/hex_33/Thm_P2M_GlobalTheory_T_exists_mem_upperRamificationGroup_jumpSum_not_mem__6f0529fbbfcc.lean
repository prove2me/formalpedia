-- Prove2me | Theorems.hex_2c.hex_33.Thm_P2M_GlobalTheory_T_exists_mem_upperRamificationGroup_jumpSum_not_mem__6f0529fbbfcc
-- name    : P2M_GlobalTheory_T_exists_mem_upperRamificationGroup_jumpSum_not_mem__6f0529fbbfcc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:51:02.086343+00:00
-- url     : https://prove2.me/theorems/2c3300ac-4eca-586e-a2e3-7d16bf7ccb4b
-- title:
--   P2 M Global Theory T exists mem upper Ramification Group jump Sum not mem  6f0529fbbfcc: P2 M Global Theory T exists mem upper Ramification Group jump Sum not mem  6f0529fbbfcc
-- statement:
--   The P2 M Global Theory T exists mem upper Ramification Group jump Sum not mem  6f0529fbbfcc construction uses the P2 M Global Theory T exists mem upper Ramification Group jump Sum not mem  6f0529fbbfcc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsMemUpperRamificationGroupJumpSumNotMemStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsMemUpperRamificationGroupJumpSumNotMemStatement.lean#L6-L7

import Mathlib
import Definitions.hex_f0.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMemUpperRamificationGroupJumpSumNotMem
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_ea.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMemUpperRamificationGroupJumpSumNotMemStatement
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

theorem P2M_GlobalTheory_T_exists_mem_upperRamificationGroup_jumpSum_not_mem__6f0529fbbfcc : ∀ (F L : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra F L] [ValuativeExtension F L] [FiniteDimensional F L] [IsGalois F L] (B : Subgroup (L ≃ₐ[F] L)), lowerRamificationGroup F L 0 = ⊤ → B ≠ ⊤ → ∃ σ ∈ upperRamificationGroup F L ((jumpSum (wild F L) ⊤ B : ℝ) / (Nat.card (L ≃ₐ[F] L) : ℝ)), σ ∉ B := by sorry

alias «GlobalTheory».«T».«exists_mem_upperRamificationGroup_jumpSum_not_mem'» := P2M_GlobalTheory_T_exists_mem_upperRamificationGroup_jumpSum_not_mem__6f0529fbbfcc
