-- Prove2me | solution 1 for LateralTheory.Fin.DenseAlg.intersectionNumber_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:05:11.569396+00:00
-- url     : https://prove2.me/submissions/b844c953-ebf2-414d-86f6-fc6cb8268abf

import Definitions.hex_07.hex_50.Def_Development_EtaleCohomology_DivisorCycles_ChainPf
import Definitions.hex_a5.hex_8d.Def_Development_EtaleCohomology_DivisorCycles_SepPolyProof
import Definitions.hex_ba.hex_6c.Def_Development_EtaleCohomology_DivisorCycles_DenseAlg2
import Definitions.hex_e4.hex_01.Def_Development_EtaleCohomology_DivisorCycles_FinDenseAlg
import Theorems.hex_af.hex_68.Thm_LateralTheory_Fin_DenseAlg_etale_rep_dense_algebraic_hull_holds_assembled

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
theorem _root_.solution : LateralTheory.DivDb.DenseAlg := etale_rep_dense_algebraic_hull_holds_assembled
end LateralTheory.Fin.DenseAlg
