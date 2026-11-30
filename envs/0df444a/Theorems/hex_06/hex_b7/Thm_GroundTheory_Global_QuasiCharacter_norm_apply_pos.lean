-- Prove2me | Theorems.hex_06.hex_b7.Thm_GroundTheory_Global_QuasiCharacter_norm_apply_pos
-- name    : GroundTheory.Global.QuasiCharacter.norm_apply_pos
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:18:02.197623+00:00
-- url     : https://prove2.me/theorems/06b71036-51ca-4b50-bc49-def3e64a2685
-- title:
--   Quasi Character: norm apply pos
-- statement:
--   The Quasi Character construction uses the norm apply pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/WeilGroups/QuasiCharacter.lean#L108-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/WeilGroups/QuasiCharacter.lean#L108-L109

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
variable (ψ : QuasiCharacter K)

theorem GroundTheory.Global.QuasiCharacter.norm_apply_pos (c : IdeleClassGroup K) : 0 < ‖((ψ c : ℂˣ) : ℂ)‖ := by sorry
