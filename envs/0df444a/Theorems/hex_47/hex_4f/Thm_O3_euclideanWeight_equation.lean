-- Prove2me | Theorems.hex_47.hex_4f.Thm_O3_euclideanWeight_equation
-- name    : O3.euclideanWeight_equation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:23:41.55412+00:00
-- url     : https://prove2.me/theorems/474fa3b3-9866-44fa-a1de-c7f2353d7482
-- title:
--   O3: euclidean Weight equation
-- statement:
--   The O3 construction uses the euclidean Weight equation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Euclidean.lean#L21-L26
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Euclidean.lean#L21-L26

import Definitions.hex_e0.hex_87.Def_O3_Oracle
import Definitions.hex_f9.hex_af.Def_O3_Euclidean
set_option autoImplicit true
open O3

theorem O3.euclideanWeight_equation {A : ℝ} (hA : 0 ≤ A) :
    (euclideanWeight A) ^ 2 = A + euclideanWeight A := by sorry
