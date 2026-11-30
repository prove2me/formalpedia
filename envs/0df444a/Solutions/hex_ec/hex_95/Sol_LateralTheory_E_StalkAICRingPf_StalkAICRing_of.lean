-- Prove2me | solution 1 for LateralTheory.E.StalkAICRingPf.StalkAICRing_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:34:41.674022+00:00
-- url     : https://prove2.me/submissions/9621570a-c445-42ce-87e4-f1afbc12de2e

import Definitions.hex_57.hex_9e.Def_Development_EtaleCohomology_EtaleSheaves_FibreEqvPf
import Definitions.hex_b1.hex_59.Def_Development_EtaleCohomology_EtaleSheaves_StalkAICRingPf
import Theorems.hex_e6.hex_0b.Thm_LateralTheory_E_StalkAICRingPf_aic_loc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Polynomial GlobalTheory.EtC LateralTheory.E.t_E2Cut
open LateralTheory LateralTheory.E LateralTheory.E.StalkAICRingPf
namespace LateralTheory.E.StalkAICRingPf
theorem _root_.solution : LateralTheory.E.FibreEqvPf.StalkAICRing := by
  intro S hS x
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
  let _ := TopCat.Presheaf.algebra_section_stalk S.presheaf (⟨x, hxU⟩ : U)
  have := hU.isLocalization_stalk ⟨x, hxU⟩
  exact aic_loc (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl (hS.2 U hU ⟨x, hxU⟩)
end LateralTheory.E.StalkAICRingPf
