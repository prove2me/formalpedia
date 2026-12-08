-- Prove2me | solution 3 for PI.NUnimodLoc.UnitaryGroupMassFormula.TR.continuous_lmulQ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:27:33.186937+00:00
-- url     : https://prove2.me/submissions/bdad92c7-54a3-4587-8c21-c2bc6c37aab0

import Definitions.hex_76.hex_0f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnimodularLattice_Development
import Definitions.hex_89.hex_af.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnimodularLattice_Transf
import Theorems.hex_18.hex_0d.Thm_PI_QuotSetU_UnitaryGroupMassFormula_ModW_continuous_lmulQ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Topology
noncomputable section
open PI PI.NUnimodLoc PI.NUnimodLoc.UnitaryGroupMassFormula PI.NUnimodLoc.UnitaryGroupMassFormula.TR
open PI Formalism.REAL
variable {m : ℕ}
theorem solution (a : Matrix (Fin m) (Fin m) ℂ) : Continuous (lmulQ (m := m) a) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
