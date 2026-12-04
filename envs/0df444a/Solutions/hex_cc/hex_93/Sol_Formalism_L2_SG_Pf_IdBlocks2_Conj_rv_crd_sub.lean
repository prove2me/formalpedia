-- Prove2me | solution 1 for Formalism.L2.SG.Pf.IdBlocks2.Conj.rv_crd_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:00:10.321199+00:00
-- url     : https://prove2.me/submissions/742d7a2d-ca70-4a5f-b136-1929b42561a0

import Definitions.hex_58.hex_0e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_DistinctWordsDistinctParameters
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_2d.hex_41.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagClassConstancy_FlagOfInSFRight
import Definitions.hex_b9.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SubOneMulVecFix
import Definitions.hex_cb.hex_5e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeviTens
import Definitions.hex_9a.hex_7b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdCellOffCHoldsOfVol
import Theorems.hex_2e.hex_dc.Thm_P2M_Formalism_L2_SG_Pf_Vanish2_crd_sub__f5130096b8ba


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.L2.SG.HidaSetting
open scoped Classical
open MeasureTheory NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.IdBlocks2 Formalism.L2.SG.Pf.IdBlocks2.Conj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (v : InfinitePlace X.B.I.F)
namespace Formalism.L2.SG.Pf.IdBlocks2.Conj
theorem _root_.solution (a b : (VS D).V) :
    rv X.B.I v (X.crd (a - b)) = rv X.B.I v (X.crd a) - rv X.B.I v (X.crd b) := by
  rw [Formalism.L2.SG.Pf.Vanish2.crd_sub' X]
  exact map_sub (Formalism.L2.SG.Pf.Vanish2.rvHom X.B.I v) _ _
end Formalism.L2.SG.Pf.IdBlocks2.Conj
