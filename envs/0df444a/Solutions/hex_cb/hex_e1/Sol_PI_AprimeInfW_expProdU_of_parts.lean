-- Prove2me | solution 1 for PI.AprimeInfW.expProdU_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:45:01.335369+00:00
-- url     : https://prove2.me/submissions/9838d774-142b-4490-b6af-e11dcdc17629

import Mathlib
import Definitions.hex_2b.hex_5e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ExpProdSt
import Definitions.hex_57.hex_61.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ChartChg
import Definitions.hex_bd.hex_e0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ExpCut
import Theorems.hex_f7.hex_09.Thm_PI_AprimeInfW_expProdU_of_psi
import Theorems.hex_22.hex_fe.Thm_PI_AprimeInfW_cayPsiU_of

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
theorem _root_.solution (hC : CayProdU) (hS : PsiSmoothU) (hM : PsiMeasU) (hI : PsiInvU) : ExpProdU :=
  expProdU_of_psi hC (cayPsiU_of hS hM hI)
end PI.AprimeInfW
