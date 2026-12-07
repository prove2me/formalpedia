-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.pairsIrr_of_arch
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:14:23.888476+00:00
-- url     : https://prove2.me/submissions/a3afa03b-1f44-49cf-8829-be38898419c6

import Definitions.hex_5d.hex_bc.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PairsB
import Definitions.hex_63.hex_76.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PolFin
import Definitions.hex_1a.hex_39.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_TensOfEval
import Definitions.hex_89.hex_aa.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_Locrep
import Definitions.hex_5c.hex_22.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PairsIrrOfArch
import Theorems.hex_0d.hex_26.Thm_GlobalTheory_ThK_Dbl_polFinTri
import Theorems.hex_8e.hex_bf.Thm_GlobalTheory_ThK_Dbl_pairsIrr_of
import Theorems.hex_29.hex_a5.Thm_PositivityTheory_ThKF_pureAct
import Theorems.hex_f7.hex_77.Thm_PositivityTheory_ThKH_Locrep_locRepEx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
namespace GlobalTheory.ThK.Dbl
theorem _root_.solution (hO : PositivityTheory.ThKF.ArchOp) : PairsIrr :=
  pairsIrr_of PositivityTheory.ThKH.Locrep.locRepEx PositivityTheory.ThKF.pureAct hO polFinTri
end GlobalTheory.ThK.Dbl
