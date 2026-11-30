-- Prove2me | solution 1 for PI.StrongApproxE.existsLatticeAutomorphismApprox
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:53:39.862851+00:00
-- url     : https://prove2.me/submissions/3565c2ab-8282-4534-a03d-25f6efa6541e

import Mathlib
import Definitions.hex_e2.hex_2d.Def_Formalism_PeriodIntegrals_StrongApproxE
import Definitions.hex_f5.hex_89.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StrongApproximation_LocSmall
import Definitions.hex_84.hex_12.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StrongApproximation_ExistsLatticeAutomorphismApprox

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField ValuativeRel
open PI PI.StrongApproxE
open Formalism.MainNotions.S.Loc
namespace PI.StrongApproxE
theorem _root_.solution : LocLin := by
  intro F E _ _ _ _ _ sig p L a e
  rw [Algebra.smul_def, map_mul, L.compat, Algebra.smul_def]
end PI.StrongApproxE
