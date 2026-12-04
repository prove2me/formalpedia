-- Prove2me | Theorems.hex_26.hex_1d.Thm_GroundTheory_LocalField_upperRamificationGroup_natCast_eq_bot_iff
-- name    : GroundTheory.LocalField.upperRamificationGroup_natCast_eq_bot_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:32:02.227678+00:00
-- url     : https://prove2.me/theorems/261d3d47-eedf-5da5-a071-0cc6f52a84fd
-- title:
--   Local Field: upper Ramification Group nat Cast eq bot iff
-- statement:
--   The Local Field construction uses the upper Ramification Group nat Cast eq bot iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ConductorMatch.lean#L52-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ConductorMatch.lean#L52-L54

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

theorem GroundTheory.LocalField.upperRamificationGroup_natCast_eq_bot_iff (n : ℕ) :
    upperRamificationGroup K L n = ⊥ ↔ conductor L ≤ n := by sorry
