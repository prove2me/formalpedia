-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.DetGa.det_Ga
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:41:10.905585+00:00
-- url     : https://prove2.me/submissions/bc801d7a-8a7a-4bc0-9c7b-f0235cefddbe

import Mathlib
import Definitions.hex_4c.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_GzNeOfTotPos
import Definitions.hex_5a.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_GoodRDet
import Theorems.hex_cf.hex_4c.Thm_PI_UnitaryGroupMassFormula_CntFormula_DetGa_det_N
import Theorems.hex_31.hex_2d.Thm_PI_UnitaryGroupMassFormula_CntFormula_DetGa_ga_eq_submatrix
import Theorems.hex_7e.hex_e2.Thm_PI_UnitaryGroupMassFormula_CntFormula_DetGa_leadMinorE_full
import Theorems.hex_e5.hex_30.Thm_PI_UnitaryGroupMassFormula_CntFormula_DetGa_leadMinorE_prev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.DetGa
open Matrix
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.UnitaryGroupMassFormula.CntFormula.DetGa
theorem _root_.solution (D : Formalism.BasicNotions.D7) (T T' : D.host.E) (Z : MatZ D) :
    (Ga T T' Z).det = ((Equiv.Perm.sign (Equiv.sumComm (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1))) : ℤ) : D.host.E) *
      GZ T T' Z := by
  rw [ga_eq_submatrix, Matrix.det_permute', det_N, GZ, leadMinorE_full, leadMinorE_prev,
    Matrix.det_conjTranspose, ← Matrix.conjTranspose_submatrix, Matrix.det_conjTranspose]
  push_cast
  ring
end PI.UnitaryGroupMassFormula.CntFormula.DetGa
