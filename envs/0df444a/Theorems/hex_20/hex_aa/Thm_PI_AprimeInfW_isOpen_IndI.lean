-- Prove2me | Theorems.hex_20.hex_aa.Thm_PI_AprimeInfW_isOpen_IndI
-- name    : PI.AprimeInfW.isOpen_IndI
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:23:44.255159+00:00
-- url     : https://prove2.me/theorems/20aa12ae-1399-5c5c-b5b6-76f46ece8315
-- title:
--   Aprime Inf W: is Open Ind I
-- statement:
--   The Aprime Inf W construction uses the is Open Ind I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/PushLF.lean#L188-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/PushLF.lean#L188-L190

import Mathlib
import Definitions.hex_de.hex_50.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PushInv
import Definitions.hex_5a.hex_62.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PushLF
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
open MeasureTheory NumberField Topology Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.TypedSets Matrix

theorem PI.AprimeInfW.isOpen_IndI {D : D7} (X : HidaSetting D) : IsOpen (IndI X) := by sorry
