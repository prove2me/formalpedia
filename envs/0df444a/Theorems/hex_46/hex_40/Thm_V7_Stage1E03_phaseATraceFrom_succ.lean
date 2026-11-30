-- Prove2me | Theorems.hex_46.hex_40.Thm_V7_Stage1E03_phaseATraceFrom_succ
-- name    : V7.Stage1E03.phaseATraceFrom_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:21:36.920876+00:00
-- url     : https://prove2.me/theorems/4640f35b-6971-5d29-a83d-1a5da3fb84de
-- title:
--   Stage1 E03: phase ATrace From succ
-- statement:
--   The Stage1 E03 construction uses the phase ATrace From succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Shapes.lean#L34-L48
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Shapes.lean#L34-L48

import Definitions.hex_44.hex_b1.Def_V7_Proofs_Stage1E03_Refinement
import Definitions.hex_9a.hex_67.Def_V7_Proofs_Stage1E03_Shapes
set_option autoImplicit true
open V7
open V7.Stage1E03
attribute [local instance] V7.Stage1E03.shapesPropDecidable

theorem V7.Stage1E03.phaseATraceFrom_succ (inst : PositiveInstance 2 d x0)
    (M : ℝ) (k fuel : ℕ) :
    phaseATraceFrom inst M k (fuel + 1) =
      [inst.oracle.observe (estimateQuery M x0 k
        (sourceEstimateState inst.oracle M x0 k)),
       inst.oracle.observe
        (sourceEstimateState inst.oracle M x0 (k + 1)).accelerated] ++
      phaseATraceFrom inst M (k + 1) fuel := by sorry
