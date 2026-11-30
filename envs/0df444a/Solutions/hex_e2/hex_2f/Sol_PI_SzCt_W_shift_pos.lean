-- Prove2me | solution 1 for PI.SzCt.W.shift_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:29:19.602898+00:00
-- url     : https://prove2.me/submissions/0601de7a-6cad-4dfc-abd3-aae5c14e279e

import Definitions.hex_01.hex_89.Def_Formalism_PeriodIntegrals_SzCt
import Definitions.hex_cc.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeCount_BlockRowLe
import Theorems.hex_cf.hex_61.Thm_PI_SzCt_W_N_le_N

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
theorem _root_.solution (D : D7) (j i : ℕ) (hi : i < D.R.N (j - 1)) :
    0 < (((D.R.N (j - 1) : ℝ) + D.R.N j - 1 - 2 * (i : ℝ)) / 2) := by
  have h1 : (D.R.N (j - 1) : ℝ) ≤ D.R.N j := by exact_mod_cast N_le_N D j
  have h2 : (i : ℝ) + 1 ≤ D.R.N (j - 1) := by exact_mod_cast hi
  apply div_pos _ two_pos
  linarith
end PI.SzCt.W
