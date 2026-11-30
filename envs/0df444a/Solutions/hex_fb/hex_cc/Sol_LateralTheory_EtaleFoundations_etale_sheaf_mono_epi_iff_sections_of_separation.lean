-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.etale_sheaf_mono_epi_iff_sections_of_separation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:38:30.548017+00:00
-- url     : https://prove2.me/submissions/15857d5e-3bfa-437b-a247-e016a12da09c

import Definitions.hex_c4.hex_5d.Def_Development_EtaleCohomology_TateTwists_EtaleSheafMonoEpiSectionCriteria
import Definitions.hex_38.hex_7e.Def_Development_EtaleCohomology_TateTwists_EtaleSheafMonoEpiIffSectionsOfSeparation
import Theorems.hex_d0.hex_b4.Thm_LateralTheory_EtaleFoundations_MonoEpiPf_mono_iff_inj
import Theorems.hex_0f.hex_00.Thm_LateralTheory_EtaleFoundations_MonoEpiPf_inj_iff_loc
import Theorems.hex_45.hex_93.Thm_LateralTheory_EtaleFoundations_MonoEpiPf_epi_iff
import Theorems.hex_84.hex_d5.Thm_LateralTheory_EtaleFoundations_MonoEpiPf_ext_sec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory.EtaleFoundations.MonoEpiPf
namespace LateralTheory.EtaleFoundations
theorem _root_.solution : LateralTheory.EtaleFoundations.EtaleSheafMonoEpiSectionCriteria := by
  intro R _ F G φ
  exact ⟨mono_iff_inj φ, (mono_iff_inj φ).trans (inj_iff_loc φ), epi_iff φ,
    fun ψ h => ext_sec φ ψ h⟩
end LateralTheory.EtaleFoundations
