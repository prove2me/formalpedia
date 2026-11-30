-- Prove2me | Theorems.hex_48.hex_16.Thm_O3_above_envelope_normalized
-- name    : O3.above_envelope_normalized
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:52:58.824991+00:00
-- url     : https://prove2.me/theorems/4816888e-2c10-5efa-b878-39bc1ee15b10
-- title:
--   O3: above envelope normalized
-- statement:
--   The O3 construction uses the above envelope normalized property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage11RConditionBar.lean#L278-L308
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage11RConditionBar.lean#L278-L308

import Definitions.hex_63.hex_fd.Def_O3_Stage11Amortization
import Definitions.hex_1d.hex_1f.Def_O3_Stage4AlgebraRadius
import Definitions.hex_7c.hex_73.Def_O3_Stage3Anchor
import Definitions.hex_72.hex_99.Def_O3_Stage11RConditionBar
set_option autoImplicit true
open O3

theorem O3.above_envelope_normalized (P : AdmissibleInstance d p)
    {a pre total A : ℝ} (ha : 0 ≤ a) (hA : 0 ≤ A)
    (henvelope : total ≤ pre + A * aboveWrapperWeight a (4 * P.condition))
    (hprefix : pre ≤ anchorPrefixConstant *
      Real.log (Real.exp 1 + P.L / P.M0)) :
    total ≤ (anchorPrefixConstant + 4 ^ a * A) * P.conditionBar ^ a +
      (anchorPrefixConstant + 4 ^ a * A) *
        Real.log (Real.exp 1 + P.L / P.M0) := by sorry
