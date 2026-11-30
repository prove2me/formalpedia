-- Prove2me | Theorems.hex_28.hex_4d.Thm_V7_Stage1E03_source_u_mem_preterminal
-- name    : V7.Stage1E03.source_u_mem_preterminal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:21:33.98879+00:00
-- url     : https://prove2.me/theorems/284d11c5-7098-5772-906e-3d29337c684d
-- title:
--   Stage1 E03: source u mem preterminal
-- statement:
--   The Stage1 E03 construction uses the source u mem preterminal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Correctness.lean#L48-L71
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Correctness.lean#L48-L71

import Definitions.hex_9a.hex_67.Def_V7_Proofs_Stage1E03_Shapes
import Definitions.hex_1a.hex_70.Def_V7_Proofs_Stage1E03_Correctness
set_option autoImplicit true
open V7
open V7.Stage1E03
attribute [local instance] V7.Stage1E03.correctnessPropDecidable

theorem V7.Stage1E03.source_u_mem_preterminal (inst : PositiveInstance 2 d x0)
    (M : ℝ) (n i : ℕ) (hn : 1 ≤ n) (hi : i ≤ n) :
    inst.oracle.observe
      (O3.ogmgState (O3.stage9ExecutionConfig n inst.oracle M
        (sourceU inst M n)) i).current ∈
      phaseATraceFrom inst M 0 n ++ sourceNewTrace inst M n := by sorry
