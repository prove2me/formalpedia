-- Prove2me | Theorems.hex_1e.hex_71.Thm_P2M_GroundTheory_Global_Modulus_dvd_refl__171ad38dddbd
-- name    : P2M_GroundTheory_Global_Modulus_dvd_refl__171ad38dddbd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:47:36.310519+00:00
-- url     : https://prove2.me/theorems/1e714c39-f1ca-5089-88ac-120ccb0d3dd4
-- title:
--   P2 M Ground Theory Global Modulus dvd refl  171ad38dddbd: P2 M Ground Theory Global Modulus dvd refl  171ad38dddbd
-- statement:
--   The P2 M Ground Theory Global Modulus dvd refl  171ad38dddbd construction uses the P2 M Ground Theory Global Modulus dvd refl  171ad38dddbd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ClassFieldConsequences/ConductorLocal.lean#L34-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ClassFieldConsequences/ConductorLocal.lean#L34-L35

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
open GroundTheory.Global.Modulus
omit [NumberField K]

theorem P2M_GroundTheory_Global_Modulus_dvd_refl__171ad38dddbd (𝔪 : Modulus K) : 𝔪 ∣ 𝔪 := by sorry

alias «GroundTheory».«Global».«Modulus».«dvd_refl'» := P2M_GroundTheory_Global_Modulus_dvd_refl__171ad38dddbd
