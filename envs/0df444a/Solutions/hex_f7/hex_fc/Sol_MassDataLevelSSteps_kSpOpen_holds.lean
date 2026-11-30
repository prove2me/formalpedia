-- Prove2me | solution 1 for MassDataLevelSSteps.kSpOpen_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:56:29.641611+00:00
-- url     : https://prove2.me/submissions/68830a11-f36f-4969-8f9f-545dd72b74fc

import Mathlib
import Definitions.hex_9d.hex_d4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_TypedNeOf
import Definitions.hex_66.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LatStab
import Definitions.hex_50.hex_87.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_KSpTop
import Theorems.hex_4c.hex_88.Thm_MassDataLevelSSteps_finiteDimensional_of_numberField
import Theorems.hex_26.hex_25.Thm_MassDataLevelSSteps_LatTop_isOpen_Kv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataLevelSSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
namespace MassDataLevelSSteps
theorem _root_.solution : KSpOpen := by
  intro D X w p
  have := finiteDimensional_of_numberField X.B.I.F X.B.I.E
  exact (LatTop.isOpen_Kv p.1 X.B.I.L X.B.I.L_span X.B.I.L_fg X.B.I.cm.sig X.B.I.J).preimage
    continuous_subtype_val
end MassDataLevelSSteps
