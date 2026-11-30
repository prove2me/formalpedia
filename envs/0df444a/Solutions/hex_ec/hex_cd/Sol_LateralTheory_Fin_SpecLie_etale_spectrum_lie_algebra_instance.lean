-- Prove2me | solution 1 for LateralTheory.Fin.SpecLie.etale_spectrum_lie_algebra_instance
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:55:36.365693+00:00
-- url     : https://prove2.me/submissions/b16d3178-5208-4cc0-a264-6cb594f704ed

import Definitions.hex_68.hex_4e.Def_Development_EtaleCohomology_DivisorCycles_SpecPtPf
import Definitions.hex_70.hex_ae.Def_Development_EtaleCohomology_DivisorCycles_SpecLiePf
import Definitions.hex_18.hex_4b.Def_Development_EtaleCohomology_DivisorCycles_FinSpecLie
import Theorems.hex_ec.hex_73.Thm_LateralTheory_Fin_SpecLie_etale_special_point_exists_of_key
import Theorems.hex_1f.hex_62.Thm_LateralTheory_DivDb_SpecLiePf_SpecLie_of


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
theorem _root_.solution : LateralTheory.DivDb.SpecLie := by
  apply LateralTheory.DivDb.SpecLiePf.SpecLie_of <;> first | exact etale_special_point_exists_of_key
end LateralTheory.Fin.SpecLie
