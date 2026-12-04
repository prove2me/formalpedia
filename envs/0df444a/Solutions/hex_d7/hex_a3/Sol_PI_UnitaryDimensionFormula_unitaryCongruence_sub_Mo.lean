-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.unitaryCongruence.sub_Mo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:56:00.878056+00:00
-- url     : https://prove2.me/submissions/9062a1da-aa8b-489e-a3e6-c05e63f2dbd0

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
theorem _root_.solution {g : ℕ} {S : Set (VA I)} : S ⊆ Mo I g S := by
  intro s hs
  unfold Mo
  exact Submodule.mem_sup_left (Submodule.subset_span hs)
end PI.UnitaryDimensionFormula.unitaryCongruence
