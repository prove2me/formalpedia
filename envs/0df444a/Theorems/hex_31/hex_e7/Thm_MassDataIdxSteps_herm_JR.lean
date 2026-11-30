-- Prove2me | Theorems.hex_31.hex_e7.Thm_MassDataIdxSteps_herm_JR
-- name    : MassDataIdxSteps.herm_JR
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:55:07.474446+00:00
-- url     : https://prove2.me/theorems/31e7aa36-5dbc-5d53-845d-608e5ee4313e
-- title:
--   Mass Data Idx Steps: herm JR
-- statement:
--   The Mass Data Idx Steps construction uses the herm JR property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/StRedOfCore.lean#L24-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/StRedOfCore.lean#L24-L33

import Mathlib
import Definitions.hex_7a.hex_f3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_StRedOfParts
import Definitions.hex_5b.hex_cb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SecondSplitSmul
import Definitions.hex_5e.hex_12.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ReindexGl
import Definitions.hex_68.hex_96.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_StRedOfCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
open scoped TensorProduct Matrix
variable {D : D7} (X : HidaSetting D) (p : TypX X)

theorem MassDataIdxSteps.herm_JR : Formalism.UG.cT (sigR (FpX X p) X.B.I.cm.sig) (JR (FpX X p) X.B.I.J) = JR (FpX X p) X.B.I.J := by sorry
