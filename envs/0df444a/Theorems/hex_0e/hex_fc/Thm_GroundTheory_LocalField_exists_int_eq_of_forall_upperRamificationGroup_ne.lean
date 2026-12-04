-- Prove2me | Theorems.hex_0e.hex_fc.Thm_GroundTheory_LocalField_exists_int_eq_of_forall_upperRamificationGroup_ne
-- name    : GroundTheory.LocalField.exists_int_eq_of_forall_upperRamificationGroup_ne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:23:35.247396+00:00
-- url     : https://prove2.me/theorems/0efc59ea-6983-5e38-9f3a-967e8166ff79
-- title:
--   Local Field: exists int eq of forall upper Ramification Group ne
-- statement:
--   The Local Field construction uses the exists int eq of forall upper Ramification Group ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ConductorMatch.lean#L38-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ConductorMatch.lean#L38-L45

import Mathlib
import Definitions.hex_d2.hex_25.Def_GroundTheory_LocalFields_ConductorReciprocity
import Definitions.hex_f3.hex_29.Def_GroundTheory_LocalFields_ConductorMatch
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open GroundTheory GroundTheory.LocalField
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [IsSepClosure K Ω]
variable (L : IntermediateField K Ω) [FiniteDimensional K L] [IsAbelianGalois K L]

theorem GroundTheory.LocalField.exists_int_eq_of_forall_upperRamificationGroup_ne {v : ℝ}
    (h : ∀ w, v < w → upperRamificationGroup K L w ≠ upperRamificationGroup K L v) :
    ∃ m : ℤ, v = m := by sorry
