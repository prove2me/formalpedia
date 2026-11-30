-- Prove2me | solution 1 for LateralTheory.E.t_E6Cut.LeafRel_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:51:55.158208+00:00
-- url     : https://prove2.me/submissions/b20c62f2-4a8e-4a7a-a2db-774169bca19b

import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
import Definitions.hex_18.hex_69.Def_Development_EtaleCohomology_EtaleSheaves_LeafRelPf
import Theorems.hex_ef.hex_f3.Thm_LateralTheory_E_LeafRelPf_conn_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
namespace LateralTheory.E.t_E6Cut
theorem _root_.solution : LateralTheory.E.t_E6Cut.LeafRel := by
  intro R _ F c K L f
  exact LateralTheory.E.LeafRelPf.conn_iff f (res R F) c
end LateralTheory.E.t_E6Cut
