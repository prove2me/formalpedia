-- Prove2me | Theorems.hex_42.hex_2a.Thm_GroundTheory_Global_QuasiCharacter_norm_modulePow_ofReal
-- name    : GroundTheory.Global.QuasiCharacter.norm_modulePow_ofReal
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:20:52.882289+00:00
-- url     : https://prove2.me/theorems/422a7213-10f0-49a5-8804-e2d14032d45f
-- title:
--   Quasi Character: norm module Pow of Real
-- statement:
--   The Quasi Character construction uses the norm module Pow of Real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/WeilGroups/QuasiCharacter.lean#L101-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/WeilGroups/QuasiCharacter.lean#L101-L104

import Mathlib
import Definitions.hex_c3.hex_57.Def_GroundTheory_GlobalFields_TateThesis_HeckeChar
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_75.hex_83.Def_GroundTheory_GlobalFields_IdeleGroups_NormOneCompact
import Definitions.hex_f5.hex_c5.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasureNormOne
import Definitions.hex_fb.hex_06.Def_GroundTheory_GlobalFields_WeilGroups_QuasiCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open Topology NumberField
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Global
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
open GroundTheory.Global.QuasiCharacter
variable {K}

theorem GroundTheory.Global.QuasiCharacter.norm_modulePow_ofReal (σ : ℝ) (c : IdeleClassGroup K) :
    ‖((modulePow (σ : ℂ) c : ℂˣ) : ℂ)‖ = (IdeleClassGroup.ideleModule K c : ℝ) ^ σ := by sorry
