-- Prove2me | Theorems.hex_2f.hex_34.Thm_O3_stage9InterpolationCheck_iff_actualI_nonneg
-- name    : O3.stage9InterpolationCheck_iff_actualI_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:29:41.291248+00:00
-- url     : https://prove2.me/theorems/2f34a72b-5ed1-5245-bdd7-6c6aa7689d1c
-- title:
--   O3: stage9 Interpolation Check iff actual I nonneg
-- statement:
--   The O3 construction uses the stage9 Interpolation Check iff actual I nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9FiniteDataOGMG.lean#L90-L96
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9FiniteDataOGMG.lean#L90-L96

import Definitions.hex_a5.hex_2e.Def_O3_Stage9Execution
import Definitions.hex_0e.hex_16.Def_O3_Stage9Pairing
import Definitions.hex_38.hex_aa.Def_O3_Stage9Certificate
import Definitions.hex_02.hex_f5.Def_O3_Stage9FiniteDataOGMG
set_option autoImplicit true
open scoped BigOperators
open O3

theorem O3.stage9InterpolationCheck_iff_actualI_nonneg
    (cfg : OGMGExecutionConfig d) (fstar : ℝ) (hM : cfg.M ≠ 0)
    (i j : Fin (cfg.horizon + 1)) :
    (ogmgInterpolationCheck cfg i j).Holds ↔
      0 ≤ stage9ActualI cfg fstar i j := by sorry
