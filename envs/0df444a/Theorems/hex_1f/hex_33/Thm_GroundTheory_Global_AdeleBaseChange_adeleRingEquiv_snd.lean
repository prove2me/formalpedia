-- Prove2me | Theorems.hex_1f.hex_33.Thm_GroundTheory_Global_AdeleBaseChange_adeleRingEquiv_snd
-- name    : GroundTheory.Global.AdeleBaseChange.adeleRingEquiv_snd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:45:52.428263+00:00
-- url     : https://prove2.me/theorems/1f337872-7fed-5c91-8098-7a148850a510
-- title:
--   Adele Base Change: adele Ring Equiv snd
-- statement:
--   The Adele Base Change construction uses the adele Ring Equiv snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/GaloisOnAdeles/Places.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/GaloisOnAdeles/Places.lean#L22-L26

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

theorem GroundTheory.Global.AdeleBaseChange.adeleRingEquiv_snd (τ : L ≃+* L') (hτ : ∀ l, τ l = algebraMap L L' l) (x : 𝔸[L])
    (w' : HeightOneSpectrum (𝓞 L')) :
    (adeleRingEquiv τ x).2 w' = SemiLocal.completionMap (below L w') w' (x.2 (below L w')) := by sorry
