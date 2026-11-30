-- Prove2me | Theorems.hex_45.hex_68.Thm_V7_Stage6StrictDeterministic_affineTrace_take
-- name    : V7.Stage6StrictDeterministic.affineTrace_take
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:30:56.466134+00:00
-- url     : https://prove2.me/theorems/4568e9c8-fc95-4987-a0e3-f621d1e7cddf
-- title:
--   Stage6 Strict Deterministic: affine Trace take
-- statement:
--   The Stage6 Strict Deterministic construction uses the affine Trace take property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage6StrictDeterministic/AffineTrace.lean#L48-L63
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage6StrictDeterministic/AffineTrace.lean#L48-L63

import Definitions.hex_a8.hex_62.Def_V7_StrictStatements
import Definitions.hex_08.hex_4c.Def_V7_Proofs_Stage6StrictDeterministic_AffineTrace
set_option autoImplicit true
open V7 V7.Stage6StrictDeterministic

theorem V7.Stage6StrictDeterministic.affineTrace_take (method : StrictLocalMethod) (eps : ℝ)
    {m n : ℕ} (hmn : m ≤ n) :
    (affineTrace method eps n).take m = affineTrace method eps m := by sorry
