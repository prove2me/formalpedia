-- Prove2me | solution 1 for LateralTheory.E.MVPf.StdCover_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:07:38.073323+00:00
-- url     : https://prove2.me/submissions/1375bf3f-84cf-43f5-af52-b721b797c24d

import Definitions.hex_08.hex_1b.Def_Development_EtaleCohomology_EtaleSheaves_PullInjOfIso
import Definitions.hex_6e.hex_cf.Def_Development_EtaleCohomology_EtaleSheaves_StdCoverPf
import Theorems.hex_e4.hex_db.Thm_LateralTheory_E_StdCoverPf_mono_spMap
import Theorems.hex_d9.hex_69.Thm_LateralTheory_E_StdCoverPf_epi_cover

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory.E.StdCoverPf
namespace LateralTheory.E.MVPf
theorem _root_.solution : LateralTheory.E.MVPf.StdCover := by
  intro R _ S _ f g hfg
  exact ⟨mono_spMap _, mono_spMap _, epi_cover R S f g hfg⟩
end LateralTheory.E.MVPf
