-- Prove2me | Theorems.hex_10.hex_4e.Thm_O3_condition_nonneg
-- name    : O3.condition_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:19:00.277569+00:00
-- url     : https://prove2.me/theorems/104e5808-02ee-4aa7-a46e-b420a4a9ed2a
-- title:
--   O3: condition nonneg
-- statement:
--   The O3 construction uses the condition nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage11RConditionBar.lean#L24-L30
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage11RConditionBar.lean#L24-L30

import Definitions.hex_63.hex_fd.Def_O3_Stage11Amortization
import Definitions.hex_1d.hex_1f.Def_O3_Stage4AlgebraRadius
import Definitions.hex_7c.hex_73.Def_O3_Stage3Anchor
import Definitions.hex_72.hex_99.Def_O3_Stage11RConditionBar
set_option autoImplicit true
open O3

theorem O3.condition_nonneg (P : AdmissibleInstance d p) :
    0 ≤ P.condition := by sorry
