-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.lamUnimod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:12:46.389343+00:00
-- url     : https://prove2.me/submissions/5679dd54-d7b1-4eb6-9a9e-ab647a47dac8

import Mathlib
import Definitions.hex_76.hex_e3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_LatticeFlagExists
import Definitions.hex_87.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_CoordLInjective
import Definitions.hex_aa.hex_86.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_LatticeUnimodular
import Theorems.hex_2e.hex_41.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_rs_lam_le_dual
import Theorems.hex_c4.hex_49.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_rs_dual_le_lam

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
theorem _root_.solution : LamUnimod := by
  intro D u F0 f M hf hM
  exact le_antisymm (rs_dual_le_lam hf hM) (rs_lam_le_dual hf hM)
end PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
