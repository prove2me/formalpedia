-- Prove2me | Theorems.hex_2a.hex_89.Thm_GlobalTheory_T_galoisGroup_fixedField_baseChange_localField
-- name    : GlobalTheory.T.galoisGroup_fixedField_baseChange_localField
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:13:32.137823+00:00
-- url     : https://prove2.me/theorems/2a895306-3c25-5612-8927-7f80a5acab48
-- title:
--   T: galois Group fixed Field base Change local Field
-- statement:
--   The T construction uses the galois Group fixed Field base Change local Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisGroupFixedFieldBaseChangeLocalFieldStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisGroupFixedFieldBaseChangeLocalFieldStatement.lean#L6-L7

import Mathlib
import Definitions.hex_23.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisGroupFixedFieldBaseChangeLocalField
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_16.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisGroupFixedFieldBaseChangeLocalFieldStatement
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

theorem GlobalTheory.T.galoisGroup_fixedField_baseChange_localField : ∀ (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L] [IsGalois K L] (A : Subgroup (L ≃ₐ[K] L)), ∃ j : (L ≃ₐ[↥(IntermediateField.fixedField A)] L) →* (L ≃ₐ[K] L), Function.Injective j ∧ j.range = A ∧ (∀ σ x, j σ x = σ x) ∧ ∀ i : ℤ, lowerRamificationGroup ↥(IntermediateField.fixedField A) L i = (lowerRamificationGroup K L i).comap j := by sorry
