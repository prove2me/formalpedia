-- Prove2me | solution 1 for O3.condition_rpow_le_conditionBar_rpow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:50:29.481503+00:00
-- url     : https://prove2.me/submissions/d611e987-a1e0-4e43-9a6d-eca21d273b6d

import Definitions.hex_63.hex_fd.Def_O3_Stage11Amortization
import Definitions.hex_1d.hex_1f.Def_O3_Stage4AlgebraRadius
import Definitions.hex_7c.hex_73.Def_O3_Stage3Anchor
import Definitions.hex_72.hex_99.Def_O3_Stage11RConditionBar
import Theorems.hex_c3.hex_41.Thm_O3_condition_le_conditionBar
import Theorems.hex_10.hex_4e.Thm_O3_condition_nonneg

set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution (P : AdmissibleInstance d p)
    {a : ℝ} (ha : 0 ≤ a) :
    P.condition ^ a ≤ P.conditionBar ^ a :=
  Real.rpow_le_rpow (condition_nonneg P) (condition_le_conditionBar P) ha
end O3
