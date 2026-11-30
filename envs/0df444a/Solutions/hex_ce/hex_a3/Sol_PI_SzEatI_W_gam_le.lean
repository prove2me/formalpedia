-- Prove2me | solution 1 for PI.SzEatI.W.gam_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:26:55.676291+00:00
-- url     : https://prove2.me/submissions/c3937759-e405-4ceb-8edf-fd5d88d85a72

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
theorem _root_.solution (p : ℕ) (hp : 2 ≤ p) : gam p ≤ 2 / (p : ℝ) := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  unfold Formalism.MainNotions.G.gam
  have h1 : 0 < (p : ℝ) ^ 2 - 1 := by nlinarith
  have h2 : 0 < (p : ℝ) := by linarith
  rw [div_le_div_iff₀ h1 h2]
  nlinarith
end PI.SzEatI.W
