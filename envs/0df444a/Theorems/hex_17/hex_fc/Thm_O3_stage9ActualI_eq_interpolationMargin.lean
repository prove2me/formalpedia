-- Prove2me | Theorems.hex_17.hex_fc.Thm_O3_stage9ActualI_eq_interpolationMargin
-- name    : O3.stage9ActualI_eq_interpolationMargin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:29:22.040237+00:00
-- url     : https://prove2.me/theorems/17fc0b40-f753-595b-99d6-610601e1b9ad
-- title:
--   O3: stage9 Actual I eq interpolation Margin
-- statement:
--   The algebraic `I_ij` is exactly the observable interpolation margin.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9FiniteDataOGMG.lean#L34-L88
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9FiniteDataOGMG.lean#L34-L88

import Definitions.hex_a5.hex_2e.Def_O3_Stage9Execution
import Definitions.hex_0e.hex_16.Def_O3_Stage9Pairing
import Definitions.hex_38.hex_aa.Def_O3_Stage9Certificate
import Definitions.hex_02.hex_f5.Def_O3_Stage9FiniteDataOGMG
set_option autoImplicit true
open scoped BigOperators
open O3

theorem O3.stage9ActualI_eq_interpolationMargin
    (cfg : OGMGExecutionConfig d) (fstar : ℝ) (hM : cfg.M ≠ 0)
    (i j : ℕ) :
    stage9ActualI cfg fstar i j =
      ogmgFunctionValue cfg i - ogmgFunctionValue cfg j -
        pairing (ogmgGradient cfg j)
          ((ogmgState cfg i).current - (ogmgState cfg j).current) -
        (lpNorm 2 (ogmgGradient cfg i - ogmgGradient cfg j)) ^ (2 : ℕ) /
          (2 * cfg.M) := by sorry
