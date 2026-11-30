-- Prove2me | solution 1 for CMEul.eulerEq_of_fib
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-25T16:21:48.678252+00:00
-- url     : https://prove2.me/submissions/d5472ad9-1969-4047-8a28-4fb0dc4ba473

import Mathlib
import Definitions.hex_2d.hex_c4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CMEulerProducts_EulerEqOf
import Definitions.hex_49.hex_dd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CMEulerProducts_EulerFactorsMultipliable
import Definitions.hex_e4.hex_37.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CMEulerProducts_EulerFactorLocal
import Definitions.hex_bb.hex_3b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CMEulerProducts_Regroup
import Definitions.hex_99.hex_af.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CMEulerProducts_EulerFactorConjugate
import Definitions.hex_9a.hex_fc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CMEulerProducts_Assemble
import Theorems.hex_ca.hex_77.Thm_CMEul_eulerEq_of
import Theorems.hex_59.hex_20.Thm_CMEul_euler_factor_local
import Theorems.hex_03.hex_d7.Thm_CMEul_euler_product_regroup
import Theorems.hex_d8.hex_42.Thm_euler_factors_multipliable


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CMEul
namespace CMEul
theorem _root_.solution (hF : StepFib) : Formalism.L2.SG.MassRatio.EulerEq :=
  eulerEq_of hF _root_.euler_factors_multipliable euler_factor_local euler_product_regroup
end CMEul
