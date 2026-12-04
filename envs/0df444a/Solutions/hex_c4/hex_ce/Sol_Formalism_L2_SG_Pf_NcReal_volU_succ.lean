-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcReal.volU_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T20:14:43.82851+00:00
-- url     : https://prove2.me/submissions/8b3963f6-f504-43c2-94e2-0725fc907d7e

import Mathlib
import Definitions.hex_55.hex_0c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcReal
import Definitions.hex_9a.hex_3a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacobianCoordinates
import Definitions.hex_70.hex_95.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselFrame
import Definitions.hex_3c.hex_67.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConst
import Definitions.hex_2b.hex_43.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SGauge
import Definitions.hex_e3.hex_2f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ProductExactness
import Definitions.hex_6a.hex_08.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal
open MeasureTheory Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj
variable {D : D7} (X : HidaSetting D)
open Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates Formalism.MainNotions.S Matrix
namespace Formalism.L2.SG.Pf.NcReal
theorem _root_.solution (k : ℕ) : Formalism.MainNotions.S.UnitaryVolumeMass.volU (k + 1) =
    Formalism.MainNotions.S.UnitaryVolumeMass.volU k * ((2 * Real.pi) ^ (k + 1) / (k.factorial : ℝ)) := by
  unfold Formalism.MainNotions.S.UnitaryVolumeMass.volU
  rw [Finset.prod_range_succ]
end Formalism.L2.SG.Pf.NcReal
