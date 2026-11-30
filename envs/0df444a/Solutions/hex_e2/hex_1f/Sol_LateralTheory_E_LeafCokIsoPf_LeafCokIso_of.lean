-- Prove2me | solution 1 for LateralTheory.E.LeafCokIsoPf.LeafCokIso_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T21:37:18.079103+00:00
-- url     : https://prove2.me/submissions/ae5bd792-a7de-4eb4-8b39-a42978b00998

import Definitions.hex_e4.hex_60.Def_Development_EtaleCohomology_EtaleSheaves_ConeExcision_ExcisionOfCokernel
import Definitions.hex_7e.hex_e5.Def_Development_EtaleCohomology_EtaleSheaves_LeafCokIsoPf
import Theorems.hex_d6.hex_1d.Thm_LateralTheory_E_LeafCokIsoPf_isIso_cokernel_map_complex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits
open LateralTheory LateralTheory.E LateralTheory.E.LeafCokIsoPf
open GlobalTheory.EtC
namespace LateralTheory.E.LeafCokIsoPf
theorem _root_.solution : LateralTheory.E.LeafExcPf.LeafCokIso := by
  intro R _ K' L' K L a u v b w hpo
  exact isIso_cokernel_map_complex a u v b w hpo
end LateralTheory.E.LeafCokIsoPf
