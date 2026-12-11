-- Prove2me | Theorems.hex_23.hex_12.Thm_GlobalTheory_CoefDuty_OPinModel_labFixed_withLoc
-- name    : GlobalTheory.CoefDuty.OPinModel.labFixed_withLoc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T16:36:05.723825+00:00
-- url     : https://prove2.me/theorems/2312b405-41f7-58e1-b868-99aae7e94e70
-- title:
--   OPin Model: lab Fixed with Loc
-- statement:
--   The OPin Model construction uses the lab Fixed with Loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LabFixedOfTypesTrue.lean#L11-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LabFixedOfTypesTrue.lean#L11-L11

import Mathlib
import Definitions.hex_53.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OExt
import Definitions.hex_0f.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabFixedOfTypesTrue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CoefDuty GlobalTheory.CoefDuty.OPinModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.Host GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.HeightCounting GlobalTheory.Mem.Col2

theorem GlobalTheory.CoefDuty.OPinModel.labFixed_withLoc {D : D7} (L : LocAll (lay0 D)) : LabFixed (withLoc L) ↔ LabFixed D := by sorry
