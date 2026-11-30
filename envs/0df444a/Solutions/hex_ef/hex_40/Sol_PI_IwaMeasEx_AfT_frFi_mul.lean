-- Prove2me | solution 1 for PI.IwaMeasEx.AfT.frFi_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:09:57.210577+00:00
-- url     : https://prove2.me/submissions/6415bdb7-9d5b-4497-b8f6-574be871f8d5

import Definitions.hex_96.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_T2SpaceFiniteAdelesExt
import Definitions.hex_16.hex_32.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_ContinuousProjFInv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.AfT
open NumberField Matrix Topology Filter
open scoped TensorProduct
open Formalism.MainNotions.S Formalism.L2.S.S7.WittLeviSubgroups
variable (I : AutInst)
variable {I} {J : ℕ} (Fr : WittFrame I J)
namespace PI.IwaMeasEx.AfT
theorem _root_.solution : frFi Fr * frF Fr = 1 := by
  rw [frFi, frF, ← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    Matrix.map_one _ (map_zero _) (map_one _)]
end PI.IwaMeasEx.AfT
