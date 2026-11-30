-- Prove2me | solution 1 for LateralTheory.Fin.FinPoly.intersectionNumber_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:59:23.375548+00:00
-- url     : https://prove2.me/submissions/303e57b0-782c-4042-b5fe-b01ce344dec2

import Definitions.hex_7e.hex_74.Def_Development_EtaleCohomology_DivisorCycles_FinPolyPf
import Definitions.hex_d7.hex_5c.Def_Development_EtaleCohomology_DivisorCycles_FinFinPoly
import Theorems.hex_21.hex_ac.Thm_LateralTheory_Fin_FinPoly_charpoly_eq_of_annihilating_poly_etale_instance

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.FinPoly
namespace LateralTheory.Fin.FinPoly
theorem _root_.solution : LateralTheory.DivDb.FinPoly := charpoly_eq_of_annihilating_poly_etale_instance
end LateralTheory.Fin.FinPoly
