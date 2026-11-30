-- Prove2me | solution 1 for GroundTheory.Global.IdeleGroup.infiniteEmbedAbove_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:59:37.690775+00:00
-- url     : https://prove2.me/submissions/c775afbb-afe6-4ba1-a082-d28c79ac1e3f

import Mathlib
import Definitions.hex_b5.hex_46.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Places
import Definitions.hex_dd.hex_9e.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Infinite
import Definitions.hex_9c.hex_c1.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_InfinitePlaces
import Theorems.hex_ee.hex_62.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedAbove_snd
import Theorems.hex_76.hex_e5.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedAbove_fst_of_not
import Theorems.hex_83.hex_6d.Thm_GroundTheory_Global_IdeleGroup_mem_placesOver_of_smul_mem
import Theorems.hex_03.hex_be.Thm_GroundTheory_Global_IdeleGroup_infiniteUnitsAbove_smul_def
import Theorems.hex_4f.hex_da.Thm_GroundTheory_Global_AdeleBaseChange_comap_eq_inv_smul
import Theorems.hex_a5.hex_cc.Thm_GroundTheory_Global_AdeleBaseChange_smul_fst
import Theorems.hex_48.hex_0f.Thm_GroundTheory_Global_AdeleBaseChange_smul_snd
import Theorems.hex_f7.hex_f7.Thm_GroundTheory_Global_IdeleGroup_adele_ext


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
open scoped NumberField.AdeleRing
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
open GroundTheory.Global.IdeleGroup
variable (v : InfinitePlace K)
namespace GroundTheory.Global.IdeleGroup
theorem _root_.solution (σ : L ≃ₐ[K] L) (y : (w : v.placesOver L) → (w.1.Completion)ˣ) :
    infiniteEmbedAbove v (σ • y) = σ • infiniteEmbedAbove v y := by
  refine Units.ext (adele_ext ?_ fun u ↦ ?_)
  · funext u
    by_cases h : u ∈ v.placesOver L
    · rw [coe_infiniteEmbedAbove_fst v _ ⟨u, h⟩, infiniteUnitsAbove_smul_def,
        coe_infiniteProjAbove_apply]
    · rw [coe_infiniteEmbedAbove_fst_of_not v _ h, coe_smul_idele, smul_fst,
        coe_infiniteEmbedAbove_fst_of_not v _ ?_, map_one]
      rw [comap_eq_inv_smul]
      intro h'
      exact h (mem_placesOver_of_smul_mem v σ⁻¹ h')
  · rw [coe_infiniteEmbedAbove_snd, coe_smul_idele, smul_snd, coe_infiniteEmbedAbove_snd]
    exact (map_one (finiteCompletionMap _ u)).symm
end GroundTheory.Global.IdeleGroup
