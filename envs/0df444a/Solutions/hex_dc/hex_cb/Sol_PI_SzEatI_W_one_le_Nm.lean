-- Prove2me | solution 1 for PI.SzEatI.W.one_le_Nm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:21:48.877012+00:00
-- url     : https://prove2.me/submissions/e065c5f5-fee1-41ea-bf0c-19d94d460f0c

import Definitions.hex_32.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeAbsorption_BDivXNonneg
import Definitions.hex_02.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeAbsorption_PrimeWeightedRemainderBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.SzEatI PI.SzEatI.W
open Formalism.BasicNotions Formalism.MainNotions.G
variable {D : D7}
namespace PI.SzEatI.W
theorem _root_.solution : (1 : ℝ) ≤ Nm D := by
  unfold Formalism.MainNotions.G.Nm
  have hk := D.R.m_add_three_le_k
  have h : 1 ≤ D.R.N D.R.m := by
    unfold Formalism.BasicNotions.Ranks.N
    exact le_add_right (by omega)
  exact_mod_cast h
end PI.SzEatI.W
