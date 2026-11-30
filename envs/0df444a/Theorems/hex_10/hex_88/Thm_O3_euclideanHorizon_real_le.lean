-- Prove2me | Theorems.hex_10.hex_88.Thm_O3_euclideanHorizon_real_le
-- name    : O3.euclideanHorizon_real_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:24:30.490718+00:00
-- url     : https://prove2.me/theorems/1088156c-d199-5f90-93e0-93874340778f
-- title:
--   O3: euclidean Horizon real le
-- statement:
--   The O3 construction uses the euclidean Horizon real le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Euclidean.lean#L141-L143
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Euclidean.lean#L141-L143

import Definitions.hex_e0.hex_87.Def_O3_Oracle
import Definitions.hex_f9.hex_af.Def_O3_Euclidean
set_option autoImplicit true
open O3

theorem O3.euclideanHorizon_real_le {kappa : ℝ} :
    (euclideanHorizon kappa : ℝ) ≤ 2 * Real.sqrt kappa + 1 := by sorry
