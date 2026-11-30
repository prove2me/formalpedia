-- Prove2me | Theorems.hex_43.hex_6f.Thm_GroundTheory_Global_smul_ideleClassMap
-- name    : GroundTheory.Global.smul_ideleClassMap
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:44:13.934279+00:00
-- url     : https://prove2.me/theorems/436f99e0-ff95-5e44-830f-b3869a5cae05
-- title:
--   Global: smul idele Class Map
-- statement:
--   The Global construction uses the smul idele Class Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/GaloisOnAdeles/Action.lean#L252-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/GaloisOnAdeles/Action.lean#L252-L255

import Mathlib
import Definitions.hex_02.hex_1e.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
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
open IsDedekindDomain NumberField Topology AdeleBaseChange
open scoped NumberField.AdeleRing
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem GroundTheory.Global.smul_ideleClassMap (σ : L ≃ₐ[K] L) (c : IdeleClassGroup K) :
    σ • ideleClassMap K L c = ideleClassMap K L c := by sorry
