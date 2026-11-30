-- Prove2me | Theorems.hex_0f.hex_ef.Thm_GroundTheory_LocalField_upperRamificationGroup_eq_bot_of_ramificationIndex_eq_one
-- name    : GroundTheory.LocalField.upperRamificationGroup_eq_bot_of_ramificationIndex_eq_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:19:00.060589+00:00
-- url     : https://prove2.me/theorems/0fef49ee-41ed-53e1-a27a-37861f5924a7
-- title:
--   Local Field: upper Ramification Group eq bot of ramification Index eq one
-- statement:
--   The Local Field construction uses the upper Ramification Group eq bot of ramification Index eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ConductorTransport.lean#L101-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ConductorTransport.lean#L101-L110

import Mathlib
import Definitions.hex_f4.hex_82.Def_GroundTheory_LocalFields_UpperNumbering
import Definitions.hex_5a.hex_b4.Def_GroundTheory_LocalFields_LubinTateTowerMaps
import Definitions.hex_3b.hex_87.Def_GroundTheory_LocalFields_SeparableClosure
import Definitions.hex_db.hex_8c.Def_GroundTheory_LocalFields_ConductorTransport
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
open ValuativeRel IsDiscreteValuationRing
open GroundTheory GroundTheory.LocalField
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {L₁ : Type*} [Field L₁] [ValuativeRel L₁] [TopologicalSpace L₁] [IsNonarchimedeanLocalField L₁]
  [Algebra K L₁] [ValuativeExtension K L₁] [FiniteDimensional K L₁]
  {L₂ : Type*} [Field L₂] [ValuativeRel L₂] [TopologicalSpace L₂] [IsNonarchimedeanLocalField L₂]
  [Algebra K L₂] [ValuativeExtension K L₂] [FiniteDimensional K L₂]

theorem GroundTheory.LocalField.upperRamificationGroup_eq_bot_of_ramificationIndex_eq_one [IsGalois K L₁]
    (he : ramificationIndex K L₁ = 1) {v : ℝ} (hv : -1 < v) : upperRamificationGroup K L₁ v = ⊥ := by sorry
