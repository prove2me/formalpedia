-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.unitaryCongruence.fmat_inv_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:31:45.617719+00:00
-- url     : https://prove2.me/submissions/5dbf8c59-d4e0-48da-a648-279ce24dcc96

import Mathlib
import Definitions.hex_0b.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DimFormC
import Definitions.hex_10.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_FlagLevelCharacterEqPsiDivN
import Theorems.hex_0e.hex_a3.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_fmat_mul
import Theorems.hex_40.hex_83.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_fmat_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryDimensionFormula PI.UnitaryDimensionFormula.unitaryCongruence
open MeasureTheory NumberField Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped TensorProduct
variable (I : AutInst)
namespace PI.UnitaryDimensionFormula.unitaryCongruence
theorem _root_.solution (x : I.Gf) : I.fmat x⁻¹ * I.fmat x = 1 := by
  rw [← fmat_mul I, inv_mul_cancel, fmat_one I]
end PI.UnitaryDimensionFormula.unitaryCongruence
