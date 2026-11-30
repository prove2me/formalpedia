-- Prove2me | Theorems.hex_32.hex_fc.Thm_PIW_MassDataColumns_kfBridgeStep_of_adBridgeK
-- name    : PIW.MassDataColumns.kfBridgeStep_of_adBridgeK
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:06:48.379478+00:00
-- url     : https://prove2.me/theorems/32fcf241-e990-5adb-a81f-effa960ffd5e
-- title:
--   Mass Data Columns: kf Bridge Step of ad Bridge K
-- statement:
--   The Mass Data Columns construction uses the kf Bridge Step of ad Bridge K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/IdxGroup.lean#L89-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/IdxGroup.lean#L89-L101

import Definitions.hex_4c.hex_9a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_UnitaryLevelClosureSubgroup
import Definitions.hex_e8.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_IdxGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW PIW.MassDataColumns
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets Formalism.L2.SG.Measures Formalism.L2.SG.Sub
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes

theorem PIW.MassDataColumns.kfBridgeStep_of_adBridgeK (h : ∀ I : Formalism.MainNotions.S.AutInst, AdBridgeK I) : KfBridgeStep := by sorry
