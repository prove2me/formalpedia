-- Prove2me | Theorems.hex_38.hex_d3.Thm_GroundTheory_Global_unitFiltrationUnits_zero_eq_unitsLevel_zero
-- name    : GroundTheory.Global.unitFiltrationUnits_zero_eq_unitsLevel_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:47:44.245661+00:00
-- url     : https://prove2.me/theorems/38d3b338-7386-59e5-b150-5ea7f8724e62
-- title:
--   Global: unit Filtration Units zero eq units Level zero
-- statement:
--   The Global construction uses the unit Filtration Units zero eq units Level zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ClassFieldConsequences/ConductorLocal.lean#L112-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ClassFieldConsequences/ConductorLocal.lean#L112-L118

import Mathlib
import Definitions.hex_3b.hex_9e.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassField
import Definitions.hex_7a.hex_0d.Def_GroundTheory_GlobalFields_IdeleGroups_LocalConditionIndex
import Definitions.hex_23.hex_d0.Def_GroundTheory_GlobalFields_TateThesis_LocalConductor
import Definitions.hex_58.hex_a9.Def_GroundTheory_GlobalFields_TateThesis_ConductorIdeal
import Definitions.hex_51.hex_6c.Def_GroundTheory_GlobalFields_ClassFieldConsequences_ConductorLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup SemiLocal WithZero Function Topology Filter
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
variable (L : Type*) [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
  [IsMulCommutative (L ≃ₐ[K] L)]

theorem GroundTheory.Global.unitFiltrationUnits_zero_eq_unitsLevel_zero (v : HeightOneSpectrum (𝓞 K)) :
    LocalField.unitFiltrationUnits (v.adicCompletion K) 0 = unitsLevel v 0 := by sorry
