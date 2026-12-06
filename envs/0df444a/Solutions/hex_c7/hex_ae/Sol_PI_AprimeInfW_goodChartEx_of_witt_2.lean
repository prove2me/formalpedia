-- Prove2me | solution 2 for PI.AprimeInfW.goodChartEx_of_witt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:03:17.792975+00:00
-- url     : https://prove2.me/submissions/1c549ad5-2312-4a34-ab01-e098db72ae3d

import Mathlib
import Definitions.hex_b8.hex_82.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_StdConjExOfWitt
import Definitions.hex_c9.hex_ae.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_GoodChartExOfWitt
import Theorems.hex_f5.hex_61.Thm_PI_AprimeInfW_dimNK_holds
import Theorems.hex_bc.hex_22.Thm_PI_AprimeInfW_wittBlock_of
import Theorems.hex_98.hex_de.Thm_PI_AprimeInfW_goodChartEx_of_std
import Theorems.hex_40.hex_f8.Thm_PI_AprimeInfW_stdConjEx_of_witt
import Theorems.hex_8c.hex_4a.Thm_PI_AprimeInfW_stdDataEx_of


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
open MeasureTheory Topology Filter Metric NumberField Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.TypedSets Formalism.L2.SG.Pf.NcReal Formalism.MainNotions.S
open scoped TensorProduct Matrix
namespace PI.AprimeInfW
theorem _root_.solution (h1 : LinIndW) (h2 : PerpPosV) (h3 : WittLin) (hG : GrpStd) (hT : TupStd) :
    GoodChartEx :=
  goodChartEx_of_std (stdDataEx_of (stdConjEx_of_witt (wittBlock_of dimNK_holds h1 h2 h3))) hG hT
end PI.AprimeInfW
