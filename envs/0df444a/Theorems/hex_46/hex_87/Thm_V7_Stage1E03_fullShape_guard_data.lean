-- Prove2me | Theorems.hex_46.hex_87.Thm_V7_Stage1E03_fullShape_guard_data
-- name    : V7.Stage1E03.fullShape_guard_data
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:45:39.697804+00:00
-- url     : https://prove2.me/theorems/4687c192-1abe-4586-9317-4f1bd1fef855
-- title:
--   Stage1 E03: full Shape guard data
-- statement:
--   The Stage1 E03 construction uses the full Shape guard data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Certificate.lean#L38-L53
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Certificate.lean#L38-L53

import Definitions.hex_7c.hex_ef.Def_V7_Proofs_Stage1E03_AnalyticBridge
import Definitions.hex_af.hex_db.Def_V7_Proofs_Stage1E03_Certificate
set_option autoImplicit true
open V7
open V7.Stage1E03
attribute [local instance] V7.Stage1E03.certificatePropDecidable

theorem V7.Stage1E03.fullShape_guard_data (inst : PositiveInstance 2 d x0)
    (eps M : ℝ) (n : ℕ) (cached : CachedPair d)
    (hcached : cached.observation = inst.oracle.observe x0)
    (report : TrialReport d) (hshape : FullReportShape inst eps M n report) :
    GuardDataExact cached inst.oracle report := by sorry
