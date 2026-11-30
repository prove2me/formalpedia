-- Prove2me | solution 1 for LateralTheory.Fin.DegAll.etale_rep_image_degree_bound_all_holds_assembled
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:59:48.24221+00:00
-- url     : https://prove2.me/submissions/125b7704-4cfe-49e8-9741-9dc7aa85021b

import Definitions.hex_20.hex_98.Def_Development_EtaleCohomology_DivisorCycles_DegPoly2
import Definitions.hex_e7.hex_9f.Def_Development_EtaleCohomology_DivisorCycles_EntriesCont
import Definitions.hex_63.hex_52.Def_Development_EtaleCohomology_DivisorCycles_FinDegAll
import Theorems.hex_cb.hex_1b.Thm_LateralTheory_Fin_DegAll_etale_degree_polynomial_bound
import Theorems.hex_80.hex_19.Thm_LateralTheory_DivDb_DegAll_of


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
theorem _root_.solution : LateralTheory.DivDb.DegAll := by
  apply LateralTheory.DivDb.DegAll_of <;> first | exact etale_degree_polynomial_bound
end LateralTheory.Fin.DegAll
