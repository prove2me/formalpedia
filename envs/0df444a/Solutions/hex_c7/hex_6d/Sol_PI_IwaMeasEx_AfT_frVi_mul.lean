-- Prove2me | solution 1 for PI.IwaMeasEx.AfT.frVi_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:10:02.164392+00:00
-- url     : https://prove2.me/submissions/a19eb47c-7822-4f11-998e-17da0433d74b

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
theorem _root_.solution (v : InfinitePlace I.F) : frVi Fr v * Fr.frV v = 1 := by
  have hP : IsUnit (I.P v).det := (Matrix.isUnit_iff_isUnit_det _).1 (I.P_unit v)
  rw [frVi, WittFrame.frV, Matrix.mul_assoc, ← Matrix.mul_assoc (I.P v), Matrix.mul_nonsing_inv _ hP,
    Matrix.one_mul, ← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    Matrix.map_one _ (map_zero _) (map_one _)]
end PI.IwaMeasEx.AfT
