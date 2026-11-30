-- Prove2me | solution 1 for O3.sqrt_four_condition_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:29:55.729978+00:00
-- url     : https://prove2.me/submissions/9f46107e-9961-4863-84ae-4f59814baaa7

import Definitions.hex_63.hex_fd.Def_O3_Stage11Amortization
import Definitions.hex_1d.hex_1f.Def_O3_Stage4AlgebraRadius
import Definitions.hex_7c.hex_73.Def_O3_Stage3Anchor
import Definitions.hex_72.hex_99.Def_O3_Stage11RConditionBar
import Theorems.hex_c3.hex_41.Thm_O3_condition_le_conditionBar

set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution (P : AdmissibleInstance d p) :
    Real.sqrt (4 * P.condition) ≤ 2 * Real.sqrt P.conditionBar := by
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
  norm_num
  exact Real.sqrt_le_sqrt (condition_le_conditionBar P)
end O3
