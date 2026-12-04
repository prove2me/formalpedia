-- Prove2me | Theorems.hex_0c.hex_b6.Thm_PI_AprimeInfW_toInf_injective
-- name    : PI.AprimeInfW.toInf_injective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:46:52.964285+00:00
-- url     : https://prove2.me/theorems/0cb63262-73c7-51e3-8033-c21d94c135a9
-- title:
--   Aprime Inf W: to Inf injective
-- statement:
--   The Aprime Inf W construction uses the to Inf injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/GrpInj.lean#L74-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/GrpInj.lean#L74-L80

import Mathlib
import Definitions.hex_2d.hex_a3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_GrpParts
import Definitions.hex_d2.hex_6a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_EqOneOfToHAFin
import Definitions.hex_ad.hex_82.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_GrpInj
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
open MeasureTheory Topology Filter Metric Set Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
  Formalism.L2.SG.Sub Formalism.L2.SG.TypedSets Formalism.L2.SG.Pf.NcReal
open scoped TensorProduct Matrix NNReal

theorem PI.AprimeInfW.toInf_injective {D : D7} (X : HidaSetting D) (hb : Formalism.L2.SG.AdBridge.AdBridgeIso X.B.I) :
    Function.Injective (X.toInf hb) := by sorry
