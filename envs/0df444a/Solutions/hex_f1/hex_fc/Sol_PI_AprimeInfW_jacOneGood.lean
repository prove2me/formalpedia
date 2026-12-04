-- Prove2me | solution 1 for PI.AprimeInfW.jacOneGood
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T13:19:20.797242+00:00
-- url     : https://prove2.me/submissions/cc101e04-1c27-4c78-a956-7bd3976cf65b

import Mathlib
import Definitions.hex_81.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_JacCut
import Definitions.hex_ce.hex_05.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ImgLim
import Definitions.hex_07.hex_f6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_FibInv
import Definitions.hex_90.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_T2SpaceTensorProductFiniteExtension
import Definitions.hex_7a.hex_b0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_JacGlue
import Theorems.hex_32.hex_b2.Thm_PI_AprimeInfW_splitAsym_good
import Theorems.hex_21.hex_47.Thm_PI_AprimeInfW_jacOneFor_of
import Theorems.hex_b0.hex_e0.Thm_PI_AprimeInfW_locRatioFor_of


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
open MeasureTheory Topology Filter Metric Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
  Formalism.L2.SG.Sub Formalism.L2.SG.TypedSets Formalism.L2.SG.Pf.NcReal
open scoped TensorProduct
namespace PI.AprimeInfW
theorem _root_.solution (hK : KPos) : JacOneFor GoodP :=
  jacOneFor_of hK (locRatioFor_of hK splitAsym_good)
end PI.AprimeInfW
