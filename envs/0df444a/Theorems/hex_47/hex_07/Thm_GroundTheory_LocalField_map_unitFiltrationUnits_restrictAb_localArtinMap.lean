-- Prove2me | Theorems.hex_47.hex_07.Thm_GroundTheory_LocalField_map_unitFiltrationUnits_restrictAb_localArtinMap
-- name    : GroundTheory.LocalField.map_unitFiltrationUnits_restrictAb_localArtinMap
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:13:47.700208+00:00
-- url     : https://prove2.me/theorems/4707846d-9a9f-54e8-a6ce-5adc415d5dfa
-- title:
--   Local Field: map unit Filtration Units restrict Ab local Artin Map
-- statement:
--   The Local Field construction uses the map unit Filtration Units restrict Ab local Artin Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ConductorReciprocity.lean#L176-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ConductorReciprocity.lean#L176-L187

import Mathlib
import Definitions.hex_05.hex_7c.Def_GroundTheory_LocalFields_ConductorLubinTate
import Definitions.hex_db.hex_8c.Def_GroundTheory_LocalFields_ConductorTransport
import Definitions.hex_4e.hex_94.Def_GroundTheory_LocalFields_LocalArtinMap
import Definitions.hex_59.hex_3e.Def_GroundTheory_LocalFields_KroneckerWeber
import Definitions.hex_d2.hex_25.Def_GroundTheory_LocalFields_ConductorReciprocity
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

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
open ValuativeRel GroundTheory.LocalField.FormalGroup GroundTheory.LocalField.Abstract
open GroundTheory GroundTheory.LocalField
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [IsSepClosure K Ω]
variable (L : IntermediateField K Ω) [FiniteDimensional K L] [IsAbelianGalois K L]

theorem GroundTheory.LocalField.map_unitFiltrationUnits_restrictAb_localArtinMap (n : ℕ) :
    (unitFiltrationUnits K n).map
        ((restrictAb L (le_maximalAbelianExtension L)).comp (localArtinMap K Ω)) =
      upperRamificationGroup K L n := by sorry
