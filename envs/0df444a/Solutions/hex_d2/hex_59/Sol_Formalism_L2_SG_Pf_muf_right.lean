-- Prove2me | solution 1 for Formalism.L2.SG.Pf.muf_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T08:20:17.310412+00:00
-- url     : https://prove2.me/submissions/9bc2f8e3-c6ac-41d3-a5d6-463d16d0f7dc

import Mathlib
import Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_f5.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHLeaf
import Theorems.hex_8f.hex_20.Thm_Formalism_L2_SG_Closed_GfUnimod_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.PoincareInHH.Cut
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
variable {D : D7} (X : HidaSetting D)
open MeasureTheory Formalism.MainNotions.LeviCoordinates
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.Pf
theorem _root_.solution : X.B.μf.IsMulRightInvariant := by
  haveI := X.B.sf
  haveI := X.B.haar
  exact Formalism.L2.SG.Closed.GfUnimod_holds X.B.I X.B.μf
end Formalism.L2.SG.Pf
