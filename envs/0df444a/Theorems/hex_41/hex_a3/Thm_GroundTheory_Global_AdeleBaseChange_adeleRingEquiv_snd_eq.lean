-- Prove2me | Theorems.hex_41.hex_a3.Thm_GroundTheory_Global_AdeleBaseChange_adeleRingEquiv_snd_eq
-- name    : GroundTheory.Global.AdeleBaseChange.adeleRingEquiv_snd_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:45:56.384737+00:00
-- url     : https://prove2.me/theorems/41a3021a-60d7-5ccf-add6-689c1037d9b3
-- title:
--   Adele Base Change: adele Ring Equiv snd eq
-- statement:
--   The Adele Base Change construction uses the adele Ring Equiv snd eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/GaloisOnAdeles/Places.lean#L84-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/GaloisOnAdeles/Places.lean#L84-L87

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
variable {M M' : Type*} [Field M] [NumberField M] [Field M'] [NumberField M']

theorem GroundTheory.Global.AdeleBaseChange.adeleRingEquiv_snd_eq (τ : M ≃+* M') (x : 𝔸[M]) (w' : HeightOneSpectrum (𝓞 M')) :
    (adeleRingEquiv τ x).2 w' = finiteCompletionMap τ w' (x.2 (comapPrime τ w')) := by sorry
