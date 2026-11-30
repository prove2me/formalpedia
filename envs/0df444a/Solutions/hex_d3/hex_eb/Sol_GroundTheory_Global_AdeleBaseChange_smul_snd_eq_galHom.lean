-- Prove2me | solution 1 for GroundTheory.Global.AdeleBaseChange.smul_snd_eq_galHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:28:21.491681+00:00
-- url     : https://prove2.me/submissions/fba88070-093c-48c7-a0b5-dd8c1ca61871

import Mathlib
import Definitions.hex_f2.hex_11.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Galois
import Definitions.hex_74.hex_af.Def_GroundTheory_GlobalFields_IdeleGroups_StandardOpenEquiv
import Definitions.hex_b5.hex_46.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Places
import Theorems.hex_87.hex_2d.Thm_GroundTheory_Global_AdeleBaseChange_finiteCompletionMap_eq_galHom
import Theorems.hex_93.hex_69.Thm_GroundTheory_Global_AdeleBaseChange_comapPrime_eq_inv_smul
import Theorems.hex_48.hex_0f.Thm_GroundTheory_Global_AdeleBaseChange_smul_snd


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
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum AdeleBaseChange SemiLocal
open scoped NumberField.AdeleRing RestrictedProduct
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
open GroundTheory.Global.AdeleBaseChange
omit [NumberField K]
namespace GroundTheory.Global.AdeleBaseChange
theorem _root_.solution (σ : L ≃ₐ[K] L) (a : 𝔸[L]) (w w' : HeightOneSpectrum (𝓞 L))
    (h : w' = σ • w) : (σ • a).2 w' = galHom σ w w' h (a.2 w) := by
  obtain rfl : w = comapPrime (σ : L ≃+* L) w' := by
    rw [comapPrime_eq_inv_smul, h, inv_smul_smul]
  rw [smul_snd, finiteCompletionMap_eq_galHom σ w' h]
end GroundTheory.Global.AdeleBaseChange
