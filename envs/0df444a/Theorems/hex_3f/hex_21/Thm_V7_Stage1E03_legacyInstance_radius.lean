-- Prove2me | Theorems.hex_3f.hex_21.Thm_V7_Stage1E03_legacyInstance_radius
-- name    : V7.Stage1E03.legacyInstance_radius
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:35:22.070076+00:00
-- url     : https://prove2.me/theorems/3f21eb2b-f3ef-400a-99c7-06d02af0e693
-- title:
--   Stage1 E03: legacy Instance radius
-- statement:
--   The Stage1 E03 construction uses the legacy Instance radius property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Semantics.lean#L97-L100
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Semantics.lean#L97-L100

import Definitions.hex_1a.hex_70.Def_V7_Proofs_Stage1E03_Correctness
import Definitions.hex_94.hex_91.Def_V7_Proofs_Stage1E03_Semantics
set_option autoImplicit true
open V7
open V7.Stage1E03
attribute [local instance] V7.Stage1E03.semanticsPropDecidable

theorem V7.Stage1E03.legacyInstance_radius (inst : PositiveInstance 2 d x0)
    (eps : ℝ) (heps : 0 < eps)
    (hG : eps < lpNorm 2 (inst.oracle.gradient x0)) :
    (legacyInstance inst eps heps hG).radius = inst.R := by sorry

attribute [defeq] V7.Stage1E03.legacyInstance_radius
