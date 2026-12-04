-- Prove2me | Theorems.hex_18.hex_ab.Thm_PI_AprimeInfW_gramR_smulI
-- name    : PI.AprimeInfW.gramR_smulI
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:50:47.015026+00:00
-- url     : https://prove2.me/theorems/18ab5bd6-bbe1-5a0c-b456-3bcb29292413
-- title:
--   Aprime Inf W: gram R smul I
-- statement:
--   The Aprime Inf W construction uses the gram R smul I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/FibInv.lean#L92-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/FibInv.lean#L92-L94

import Mathlib
import Definitions.hex_7e.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_EqZeroOfSetIntegral
import Definitions.hex_07.hex_f6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_FibInv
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
open scoped TensorProduct
open MeasureTheory NumberField Topology Set Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.TypedSets
  Formalism.L2.SG.Sub Matrix

theorem PI.AprimeInfW.gramR_smulI {D : D7} (X : HidaSetting D) (g : HA (Ainf X.B.I.F) X.B.I.cm.sig X.B.I.J) (y : TupI X) :
    gramR (Ainf X.B.I.F) X.B.I.cm.sig X.B.I.J (g • y) = gramR (Ainf X.B.I.F) X.B.I.cm.sig X.B.I.J y := by sorry
