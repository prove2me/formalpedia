-- Prove2me | Theorems.hex_37.hex_3e.Thm_V7_Stage1E03_phaseAGuardsFrom_succ
-- name    : V7.Stage1E03.phaseAGuardsFrom_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T16:21:50.716376+00:00
-- url     : https://prove2.me/theorems/373ed877-458e-4e28-b289-4072f03a5598
-- title:
--   Stage1 E03: phase AGuards From succ
-- statement:
--   The Stage1 E03 construction uses the phase AGuards From succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Shapes.lean#L50-L70
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage1E03/Shapes.lean#L50-L70

import Definitions.hex_44.hex_b1.Def_V7_Proofs_Stage1E03_Refinement
import Definitions.hex_9a.hex_67.Def_V7_Proofs_Stage1E03_Shapes
set_option autoImplicit true
open V7
open V7.Stage1E03
attribute [local instance] V7.Stage1E03.shapesPropDecidable

theorem V7.Stage1E03.phaseAGuardsFrom_succ (inst : PositiveInstance 2 d x0)
    (M : ℝ) (k fuel : ℕ) :
    phaseAGuardsFrom inst M k (fuel + 1) =
      [upperCheck
        (inst.oracle.observe (estimateQuery M x0 k
          (sourceEstimateState inst.oracle M x0 k)))
        (inst.oracle.observe
          (sourceEstimateState inst.oracle M x0 (k + 1)).accelerated)] ++
      phaseAGuardsFrom inst M (k + 1) fuel := by sorry
