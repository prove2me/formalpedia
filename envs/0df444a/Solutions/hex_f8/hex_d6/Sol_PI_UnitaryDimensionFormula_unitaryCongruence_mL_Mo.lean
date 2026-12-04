-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.unitaryCongruence.mL_Mo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:55:59.074155+00:00
-- url     : https://prove2.me/submissions/be5b19ba-e027-41e0-bece-07c9657e360f

import Mathlib
import Definitions.hex_0b.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DimFormC
import Definitions.hex_10.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_FlagLevelCharacterEqPsiDivN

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
theorem _root_.solution {g : ℕ} {S : Set (VA I)} : mL I g ≤ Mo I g S := by
  unfold Mo
  exact le_sup_right
end PI.UnitaryDimensionFormula.unitaryCongruence
