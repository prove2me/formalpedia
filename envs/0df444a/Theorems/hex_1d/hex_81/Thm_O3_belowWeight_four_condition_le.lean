-- Prove2me | Theorems.hex_1d.hex_81.Thm_O3_belowWeight_four_condition_le
-- name    : O3.belowWeight_four_condition_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:31:09.433501+00:00
-- url     : https://prove2.me/theorems/1d81bc18-b127-455d-a2aa-fb60db126ee3
-- title:
--   O3: below Weight four condition le
-- statement:
--   The O3 construction uses the below Weight four condition le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage11RConditionBar.lean#L61-L96
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage11RConditionBar.lean#L61-L96

import Definitions.hex_63.hex_fd.Def_O3_Stage11Amortization
import Definitions.hex_1d.hex_1f.Def_O3_Stage4AlgebraRadius
import Definitions.hex_7c.hex_73.Def_O3_Stage3Anchor
import Definitions.hex_72.hex_99.Def_O3_Stage11RConditionBar
set_option autoImplicit true
open O3

theorem O3.belowWeight_four_condition_le (P : AdmissibleInstance d p) :
    belowWrapperWeight (4 * P.condition) ≤
      4 * belowWrapperWeight P.conditionBar := by sorry
