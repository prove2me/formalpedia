-- Prove2me | solution 1 for PI.AprimeInfW.expProdU_of_psi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:34:44.702017+00:00
-- url     : https://prove2.me/submissions/93944b3b-2715-496e-be19-77891c76b77f

import Mathlib
import Definitions.hex_2b.hex_5e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ExpProdSt
import Definitions.hex_57.hex_61.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ChartChg
import Definitions.hex_bd.hex_e0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ExpCut
import Theorems.hex_d1.hex_fe.Thm_PI_AprimeInfW_expProdU_of
import Theorems.hex_ce.hex_4e.Thm_PI_AprimeInfW_cayLiftU_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
open MeasureTheory Topology Metric Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
open scoped Classical
namespace PI.AprimeInfW
theorem _root_.solution (hC : CayProdU) (hP : CayPsiU) : ExpProdU := expProdU_of hC (cayLiftU_of hP)
end PI.AprimeInfW
