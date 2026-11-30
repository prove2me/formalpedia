-- Prove2me | Theorems.hex_13.hex_7c.Thm_MassDataIdxSteps_imA_gOth_unit
-- name    : MassDataIdxSteps.imA_gOth_unit
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:42:13.96402+00:00
-- url     : https://prove2.me/theorems/137c02d1-2a12-47db-ae37-f68a2a68ad2c
-- title:
--   Mass Data Idx Steps: im A g Oth unit
-- statement:
--   The Mass Data Idx Steps construction uses the im A g Oth unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/ImAGOthNotDvd.lean#L119-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/ImAGOthNotDvd.lean#L119-L133

import Definitions.hex_d4.hex_95.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ImAGNonunit
import Definitions.hex_be.hex_5d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ImAGOthNotDvd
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting
variable {D : D7} (X : HidaSetting D)

theorem MassDataIdxSteps.imA_gOth_unit (p : TypX X) : IsUnit ((gOth X p : ℕ) : p.1.adicCompletionIntegers X.B.I.F) := by sorry
