-- Prove2me | solution 1 for TunnellMap.RecordDA.isLagrangeGaussReduced_frameExec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T17:30:23.70182+00:00
-- url     : https://prove2.me/submissions/07144c44-a0dc-4251-a8f4-38b042898a13

import Definitions.hex_b6.hex_0b.Def_TunnellMap_ComputableRoster
import Definitions.hex_ab.hex_42.Def_TunnellMap_InverseByRerun
import Definitions.hex_f8.hex_1a.Def_TunnellMap_LagrangeGauss
import Definitions.hex_be.hex_72.Def_TunnellMap_DeterministicFrame
import Definitions.hex_01.hex_82.Def_TunnellMap_ComputablePipeline
import Theorems.hex_f5.hex_84.Thm_TunnellMap_isLagrangeGaussReduced_reduceFrame


set_option autoImplicit true
open TunnellMap
open TunnellMap.RecordDA
open OrderedGenerator BlockGen
variable {n : ℤ}
namespace TunnellMap.RecordDA
theorem _root_.solution (hsq : Squarefree n) (s : BResidual n) :
    IsLagrangeGaussReduced (frameExec hsq s) :=
  isLagrangeGaussReduced_reduceFrame _
end TunnellMap.RecordDA
