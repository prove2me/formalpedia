-- Prove2me | solution 2 for PI.HenselValuation.continuous_eval
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:51:50.664629+00:00
-- url     : https://prove2.me/submissions/344036b5-f39b-4999-8d0e-208c9c6036fd

import Mathlib
import Definitions.hex_33.hex_63.Def_Formalism_PeriodIntegrals_Hensel
import Definitions.hex_e5.hex_e7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HenselOpenValuation_IsOpenLeVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Polynomial Topology
open PI PI.HenselValuation
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
theorem solution (f : Polynomial 𝒪[F]) :
    Continuous fun y : 𝒪[F] => ((f.eval y : 𝒪[F]) : F) := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
