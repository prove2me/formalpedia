-- Prove2me | solution 3 for PI.ScMuExists.UnitaryGroupMassFormula.continuous_uMat_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:43:37.836752+00:00
-- url     : https://prove2.me/submissions/4193e6ed-39ee-4a35-87fd-20fe4969daa3

import Mathlib
import Definitions.hex_49.hex_a4.Def_Formalism_PeriodIntegrals_ScMuExists
import Definitions.hex_ed.hex_31.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MeasureDecomposition_InstDecomp
import Definitions.hex_b4.hex_9f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MeasureDecomposition_ContinuousUMatApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PI PI.ScMuExists PI.ScMuExists.UnitaryGroupMassFormula
variable (I : Formalism.MainNotions.S.AutInst)
theorem solution (v : NumberField.InfinitePlace I.F) :
    Continuous fun s : I.Ginf => Formalism.MainNotions.S.uMat (s v) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold I.Ginf; try unfold Formalism.MainNotions.S.uMat; first | fun_prop | continuity | measurability | simp_all | aesop)
