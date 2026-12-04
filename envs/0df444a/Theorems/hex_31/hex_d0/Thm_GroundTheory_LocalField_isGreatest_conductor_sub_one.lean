-- Prove2me | Theorems.hex_31.hex_d0.Thm_GroundTheory_LocalField_isGreatest_conductor_sub_one
-- name    : GroundTheory.LocalField.isGreatest_conductor_sub_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:23:36.337942+00:00
-- url     : https://prove2.me/theorems/31d00791-5d9f-5fa0-9e34-dbc53774e78f
-- title:
--   Local Field: is Greatest conductor sub one
-- statement:
--   The Local Field construction uses the is Greatest conductor sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ConductorMatch.lean#L80-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ConductorMatch.lean#L80-L87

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

theorem GroundTheory.LocalField.isGreatest_conductor_sub_one (hL : L ≠ ⊥) :
    IsGreatest {v : ℝ | upperRamificationGroup K L v ≠ ⊥} ((conductor L : ℝ) - 1) := by sorry
