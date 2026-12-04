-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.unitaryCongruence.sigA_inclE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:20:17.803061+00:00
-- url     : https://prove2.me/submissions/87bf0a3f-36b5-4d1b-9299-1b84c32e65fe

import Mathlib
import Definitions.hex_0b.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DimFormC
import Definitions.hex_10.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_FlagLevelCharacterEqPsiDivN
import Theorems.hex_06.hex_08.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_sigA_tmul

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
theorem _root_.solution (a : I.E) : sigA I (Formalism.UG.inclE (F := I.F) (Af I.F) a) =
    Formalism.UG.inclE (F := I.F) (Af I.F) (star a) := by
  show sigA I (a ⊗ₜ[I.F] (1 : Af I.F)) = star a ⊗ₜ[I.F] (1 : Af I.F)
  exact sigA_tmul I a 1
end PI.UnitaryDimensionFormula.unitaryCongruence
