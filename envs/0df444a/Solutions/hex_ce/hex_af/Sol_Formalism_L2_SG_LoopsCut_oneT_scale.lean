-- Prove2me | solution 1 for Formalism.L2.SG.LoopsCut.oneT_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T16:00:44.819665+00:00
-- url     : https://prove2.me/submissions/8587f642-9d58-4ed0-b9e5-98eab02eefe1

import Mathlib
import Definitions.hex_63.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RowsConc
import Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
import Definitions.hex_5d.hex_70.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_MinkowskiDividesFactorialOfBound
import Definitions.hex_37.hex_d7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_FamilyGenusBoundOfSiegelRatio
import Definitions.hex_52.hex_2c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LoopsCut
import Theorems.hex_3e.hex_3d.Thm_Formalism_L2_SG_LoopsCut_rho_le_cube

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Cnt Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.RowsConc
  Formalism.FourierDecayAlt
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LoopsCut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.LoopsCut
theorem _root_.solution (C : ℝ) (k r f : ℕ) (b g Gc ρ : ℝ) (hρ : 1 ≤ ρ) (h0 : 0 ≤ oneT C k r f b g Gc) :
    oneT C k r f b g (ρ * Gc) ≤ ρ ^ 3 * oneT C k r f b g Gc := by
  have e : oneT C k r f b g (ρ * Gc) = ρ * oneT C k r f b g Gc := by
    unfold oneT
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (rho_le_cube hρ) h0
end Formalism.L2.SG.LoopsCut
