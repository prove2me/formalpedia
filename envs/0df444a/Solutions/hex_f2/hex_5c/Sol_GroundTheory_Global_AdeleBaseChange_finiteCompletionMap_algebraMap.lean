-- Prove2me | solution 1 for GroundTheory.Global.AdeleBaseChange.finiteCompletionMap_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:53:39.575365+00:00
-- url     : https://prove2.me/submissions/88befa1e-d9c3-4fdd-8940-791a4735a3f4

import Mathlib
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
import Definitions.hex_94.hex_43.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Galois
import Definitions.hex_c8.hex_1b.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Places
import Theorems.hex_9a.hex_1d.Thm_GroundTheory_Global_AdeleBaseChange_completionMap_below_algebraMap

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
namespace GroundTheory.Global.AdeleBaseChange
theorem _root_.solution (τ : M ≃+* M') (w' : HeightOneSpectrum (𝓞 M')) (l : M) :
    finiteCompletionMap τ w' (algebraMap M _ l) = algebraMap M' (w'.adicCompletion M') (τ l) :=
  letI : Algebra M M' := (τ : M →+* M').toAlgebra
  completionMap_below_algebraMap τ (fun _ ↦ rfl) w' l
end GroundTheory.Global.AdeleBaseChange
