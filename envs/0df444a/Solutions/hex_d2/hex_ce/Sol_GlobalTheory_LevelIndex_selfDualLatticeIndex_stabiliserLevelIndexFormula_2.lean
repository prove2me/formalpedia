-- Prove2me | solution 2 for GlobalTheory.LevelIndex.selfDualLatticeIndex_stabiliserLevelIndexFormula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:08:21.578522+00:00
-- url     : https://prove2.me/submissions/7e1fd903-7c57-4097-a4c0-557b07e5cc46

import Mathlib
import Definitions.hex_5e.hex_85.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SelfDualLatticeIndex
import Definitions.hex_c8.hex_98.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SelfDualLatticeLevel
import Definitions.hex_03.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocalLevelRelIndexAtLevelPrimeSelfDual
import Definitions.hex_42.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OverLatticeIffSelfDualOverBase
import Definitions.hex_96.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemLocLatOverLat
import Definitions.hex_61.hex_35.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StabiliserSelfDualLatticeLevelIndexFormula
import Theorems.hex_20.hex_6f.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SelfDualLatticeLevel_indexKU_iff
import Theorems.hex_9a.hex_ee.Thm_GlobalTheory_LevelIndex_indexKU_of_selfDualOverBase
import Theorems.hex_03.hex_35.Thm_GlobalTheory_OverCompare_overLattice_iff_selfDualOverBase
import Theorems.hex_c8.hex_ab.Thm_GlobalTheory_OverLat_overLattice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LevelIndex
namespace GlobalTheory.LevelIndex
theorem _root_.solution : GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeIndex.StabiliserLevelIndexFormula :=
  GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeLevel.indexKU_iff.mp
    (GlobalTheory.LevelIndex.indexKU_of_selfDualOverBase
      (GlobalTheory.OverCompare.overLattice_iff_selfDualOverBase.mp GlobalTheory.OverLat.overLattice))
end GlobalTheory.LevelIndex
