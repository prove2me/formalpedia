-- Prove2me | Theorems.hex_04.hex_59.Thm_GroundTheory_Global_AdeleBaseChange_adeleRingEquiv_eq_adeleMap
-- name    : GroundTheory.Global.AdeleBaseChange.adeleRingEquiv_eq_adeleMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:58:17.410994+00:00
-- url     : https://prove2.me/theorems/045969f6-dfc6-5543-a5dc-4165cb7f052c
-- title:
--   Adele Base Change: adele Ring Equiv eq adele Map
-- statement:
--   The Adele Base Change construction uses the adele Ring Equiv eq adele Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/GaloisOnAdeles/Places.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/GaloisOnAdeles/Places.lean#L16-L20

import Mathlib
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
import Definitions.hex_94.hex_43.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Galois
import Definitions.hex_c8.hex_1b.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Places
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
open IsDedekindDomain NumberField
open scoped NumberField.AdeleRing NumberField.LiesOver
noncomputable section
open GroundTheory.Global.AdeleBaseChange
variable {L L' : Type*} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']

theorem GroundTheory.Global.AdeleBaseChange.adeleRingEquiv_eq_adeleMap (τ : L ≃+* L') (hτ : ∀ l, τ l = algebraMap L L' l) :
    (adeleRingEquiv τ : 𝔸[L] →+* 𝔸[L']) = adeleMap L L' := by sorry
