-- Prove2me | solution 1 for LateralTheory.Fin.DenseAlg.etale_frobenius_charpoly_separable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:54:59.852792+00:00
-- url     : https://prove2.me/submissions/1f97d9dc-5847-4c52-8c2d-982e64b37a94

import Definitions.hex_07.hex_50.Def_Development_EtaleCohomology_DivisorCycles_ChainPf
import Definitions.hex_a5.hex_8d.Def_Development_EtaleCohomology_DivisorCycles_SepPolyProof
import Definitions.hex_ba.hex_6c.Def_Development_EtaleCohomology_DivisorCycles_DenseAlg2
import Definitions.hex_e4.hex_01.Def_Development_EtaleCohomology_DivisorCycles_FinDenseAlg
import Theorems.hex_b0.hex_4b.Thm_LateralTheory_DivDb_SepPoly_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.DenseAlg
namespace LateralTheory.Fin.DenseAlg
theorem _root_.solution : LateralTheory.DivDb.SepPoly := by
  apply LateralTheory.DivDb.SepPoly_of
end LateralTheory.Fin.DenseAlg
