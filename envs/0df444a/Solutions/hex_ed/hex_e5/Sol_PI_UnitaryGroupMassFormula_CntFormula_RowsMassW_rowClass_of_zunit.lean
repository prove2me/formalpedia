-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.rowClass_of_zunit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:22:16.665567+00:00
-- url     : https://prove2.me/submissions/22231998-b8f9-4632-8971-13b1291005ed

import Mathlib
import Definitions.hex_f5.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_HermFormShiftedVectorZero
import Definitions.hex_97.hex_26.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_LTheta
import Definitions.hex_d9.hex_9c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_LisoSmulMem
import Definitions.hex_7c.hex_72.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_LadjFrame
import Definitions.hex_31.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_LretrCancel
import Definitions.hex_bb.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_TraceOneUnramified
import Theorems.hex_e6.hex_f4.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_trace_one_unramified
import Theorems.hex_f1.hex_74.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_row_dual_frame
import Theorems.hex_94.hex_4f.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_rowClass_of_three


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.BasicNotions Formalism.L2.SG.CntLocal
open Classical
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
theorem _root_.solution (h : RowZUnit) : RowClass :=
  rowClass_of_three row_dual_frame h trace_one_unramified
end PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
