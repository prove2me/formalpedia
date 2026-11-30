-- Prove2me | solution 1 for LateralTheory.Fin.DegAll.etale_degree_polynomial_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:57:31.342831+00:00
-- url     : https://prove2.me/submissions/409a1173-cca8-4784-b89f-5ebf42dac6f6

import Definitions.hex_20.hex_98.Def_Development_EtaleCohomology_DivisorCycles_DegPoly2
import Definitions.hex_e7.hex_9f.Def_Development_EtaleCohomology_DivisorCycles_EntriesCont
import Definitions.hex_63.hex_52.Def_Development_EtaleCohomology_DivisorCycles_FinDegAll
import Theorems.hex_38.hex_70.Thm_P2M_LateralTheory_DivDb_DegPoly__DegPoly_of_751086ca74aa


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.DegAll
namespace LateralTheory.Fin.DegAll
theorem _root_.solution : LateralTheory.DivDb.DegPoly := by
  apply LateralTheory.DivDb.DegPoly₂.DegPoly_of
end LateralTheory.Fin.DegAll
