-- Prove2me | solution 3 for PI.HenselValuation.continuous_eval
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:33:10.125018+00:00
-- url     : https://prove2.me/submissions/56f3cb98-f7e5-4d1f-9712-d5151e95ef6c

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
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
