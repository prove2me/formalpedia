-- Prove2me | solution 1 for PI.AprimeInfW.dimNK_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:09:17.29041+00:00
-- url     : https://prove2.me/submissions/42ceb61f-c5fd-4559-b1c3-fe220ec24165

import Mathlib
import Definitions.hex_b8.hex_82.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_StdConjExOfWitt
import Definitions.hex_c9.hex_ae.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_GoodChartExOfWitt
import Theorems.hex_50.hex_ac.Thm_Formalism_BasicNotions_Ranks_rS_two
import Theorems.hex_a1.hex_94.Thm_Formalism_BasicNotions_Ranks_r_eq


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
theorem _root_.solution : DimNK := by
  intro D X
  rw [X.n_eq]
  have h1 := D.R.rS_two
  have h2 := D.R.r_eq
  omega
end PI.AprimeInfW
