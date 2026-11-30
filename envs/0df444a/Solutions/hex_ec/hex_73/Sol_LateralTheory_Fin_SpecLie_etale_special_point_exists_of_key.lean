-- Prove2me | solution 1 for LateralTheory.Fin.SpecLie.etale_special_point_exists_of_key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:53:11.298399+00:00
-- url     : https://prove2.me/submissions/b8e0134e-e01f-4a2c-8a2c-65e0c0d0ab88

import Definitions.hex_68.hex_4e.Def_Development_EtaleCohomology_DivisorCycles_SpecPtPf
import Definitions.hex_70.hex_ae.Def_Development_EtaleCohomology_DivisorCycles_SpecLiePf
import Definitions.hex_18.hex_4b.Def_Development_EtaleCohomology_DivisorCycles_FinSpecLie
import Theorems.hex_24.hex_6a.Thm_LateralTheory_DivDb_SpecPtPf_SpecPt_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.SpecLie
namespace LateralTheory.Fin.SpecLie
theorem _root_.solution : LateralTheory.DivDb.SpecPt := by
  apply LateralTheory.DivDb.SpecPtPf.SpecPt_of
end LateralTheory.Fin.SpecLie
