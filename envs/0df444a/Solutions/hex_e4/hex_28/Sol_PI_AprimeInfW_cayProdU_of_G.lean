-- Prove2me | solution 1 for PI.AprimeInfW.cayProdU_of_G
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:24:31.08961+00:00
-- url     : https://prove2.me/submissions/7cecd6d3-6002-459c-8820-1001f27e5bef

import Mathlib
import Definitions.hex_bd.hex_e0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ExpCut
import Definitions.hex_8b.hex_4b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_SumLPresHolds
import Theorems.hex_68.hex_78.Thm_PI_AprimeInfW_cayProdU_of
import Theorems.hex_d6.hex_21.Thm_PI_AprimeInfW_sumLPres_holds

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
namespace PI.AprimeInfW
theorem _root_.solution (hC : CayDensG) : CayProdU := cayProdU_of hC sumLPres_holds
end PI.AprimeInfW
