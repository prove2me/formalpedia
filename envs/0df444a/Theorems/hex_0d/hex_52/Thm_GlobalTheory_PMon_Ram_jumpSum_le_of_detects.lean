-- Prove2me | Theorems.hex_0d.hex_52.Thm_GlobalTheory_PMon_Ram_jumpSum_le_of_detects
-- name    : GlobalTheory.PMon.Ram.jumpSum_le_of_detects
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T04:48:32.625591+00:00
-- url     : https://prove2.me/theorems/0d529c60-64ce-5988-86c1-3fae3fdd78b2
-- title:
--   Ram: jump Sum le of detects
-- statement:
--   The Ram construction uses the jump Sum le of detects property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WildJumpSumLeOfDetectingCoboundaryCharacters.lean#L11-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WildJumpSumLeOfDetectingCoboundaryCharacters.lean#L11-L38

import Mathlib
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_95.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RamificationJumpSumComapInjective
import Definitions.hex_16.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisGroupFixedFieldBaseChangeLocalFieldStatement
import Definitions.hex_36.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WildJumpSumLeOfCoboundaryDetectsStatement
import Definitions.hex_f7.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WildJumpSumLeOfDetectingCoboundaryCharacters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ValuativeRel GroundTheory.LocalField GlobalTheory.PMon.Ram
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.Ram

theorem GlobalTheory.PMon.Ram.jumpSum_le_of_detects : ∀ (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L] [IsGalois K L] (p E r : ℕ) (A B : Subgroup (L ≃ₐ[K] L)), p.Prime → 0 < E → OrdIs L p E → AxIn K L p → Detects p r A B → jumpSum (wild K L) A B ≤ 6 * E := by sorry
