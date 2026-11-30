-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.etale_simplicial_chains_cochain_mk_of_compatible_sections
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:52:24.929404+00:00
-- url     : https://prove2.me/submissions/9afab6fe-9198-4935-a37c-20e37e66c9a5

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_c7.hex_f0.Def_Development_EtaleCohomology_TateTwists_EtaleSimplicialCochainExistsFromNaturalSections
import Definitions.hex_17.hex_9d.Def_Development_EtaleCohomology_TateTwists_EtaleSimplicialChainsCochainMkOfCompatibleSectio
import Theorems.hex_bd.hex_9e.Thm_LateralTheory_EtaleFoundations_MkPf_mF_gen
import Theorems.hex_0e.hex_54.Thm_LateralTheory_EtaleFoundations_MkPf_mC_v

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.MkPf
namespace LateralTheory.EtaleFoundations
theorem _root_.solution : EtaleSimplicialCochainExistsFromNaturalSections := by
  intro R _ E I n a ha
  refine ⟨mC a ha, fun p s h U x => ?_⟩
  unfold ev
  rw [mC_v, Iso.inv_hom_id_assoc]
  exact mF_gen a ha p s h U x
end LateralTheory.EtaleFoundations
