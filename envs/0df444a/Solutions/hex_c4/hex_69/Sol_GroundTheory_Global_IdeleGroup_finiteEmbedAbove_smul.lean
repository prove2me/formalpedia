-- Prove2me | solution 1 for GroundTheory.Global.IdeleGroup.finiteEmbedAbove_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:59:55.293135+00:00
-- url     : https://prove2.me/submissions/cc5fa951-e6a5-456d-a390-d5f9b7aacab6

import Mathlib
import Definitions.hex_f2.hex_11.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Galois
import Definitions.hex_74.hex_af.Def_GroundTheory_GlobalFields_IdeleGroups_StandardOpenEquiv
import Definitions.hex_b5.hex_46.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Places
import Theorems.hex_f7.hex_f7.Thm_GroundTheory_Global_IdeleGroup_adele_ext
import Theorems.hex_e0.hex_f8.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedAbove_fst
import Theorems.hex_4f.hex_f4.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedAbove_snd_of_not
import Theorems.hex_2b.hex_ae.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsAbove_smul_def
import Theorems.hex_02.hex_97.Thm_GroundTheory_Global_IdeleGroup_liesOver_of_smul_liesOver
import Theorems.hex_93.hex_69.Thm_GroundTheory_Global_AdeleBaseChange_comapPrime_eq_inv_smul
import Theorems.hex_a5.hex_cc.Thm_GroundTheory_Global_AdeleBaseChange_smul_fst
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
open GroundTheory.Global.IdeleGroup
variable (v : HeightOneSpectrum (𝓞 K))
namespace GroundTheory.Global.IdeleGroup
theorem _root_.solution (σ : L ≃ₐ[K] L)
    (y : (w : PlacesOver L v) → (w.1.adicCompletion L)ˣ) :
    finiteEmbedAbove v (σ • y) = σ • finiteEmbedAbove v y := by
  refine Units.ext (adele_ext ?_ fun u ↦ ?_)
  · funext u
    rw [coe_finiteEmbedAbove_fst, coe_smul_idele, smul_fst, coe_finiteEmbedAbove_fst]
    exact (map_one (infiniteCompletionMap _ u)).symm
  · by_cases h : u.asIdeal.LiesOver v.asIdeal
    · rw [coe_finiteEmbedAbove_snd v _ ⟨u, h⟩, finiteUnitsAbove_smul_def,
        coe_finiteProjAbove_apply]
    · rw [coe_finiteEmbedAbove_snd_of_not v _ h, coe_smul_idele, smul_snd,
        coe_finiteEmbedAbove_snd_of_not v _ ?_, map_one]
      rw [comapPrime_eq_inv_smul]
      intro h'
      exact h (liesOver_of_smul_liesOver v σ⁻¹ h')
end GroundTheory.Global.IdeleGroup
