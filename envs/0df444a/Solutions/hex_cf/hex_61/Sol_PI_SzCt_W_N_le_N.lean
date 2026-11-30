-- Prove2me | solution 1 for PI.SzCt.W.N_le_N
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:21:55.245896+00:00
-- url     : https://prove2.me/submissions/e36d0d3c-a1fa-4173-bdc3-b52c46289833

import Definitions.hex_01.hex_89.Def_Formalism_PeriodIntegrals_SzCt
import Definitions.hex_cc.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeCount_BlockRowLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.G
open scoped BigOperators
open PI PI.SzCt PI.SzCt.W
namespace PI.SzCt.W
theorem _root_.solution (D : D7) (j : ℕ) : D.R.N (j - 1) ≤ D.R.N j := by
  unfold Formalism.BasicNotions.Ranks.N
  have : (j - 1) * (D.R.t + 1) ≤ j * (D.R.t + 1) := Nat.mul_le_mul_right _ (Nat.sub_le j 1)
  omega
end PI.SzCt.W
