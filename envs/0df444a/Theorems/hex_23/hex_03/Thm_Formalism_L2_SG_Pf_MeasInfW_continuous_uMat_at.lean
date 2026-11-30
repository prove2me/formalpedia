-- Prove2me | Theorems.hex_23.hex_03.Thm_Formalism_L2_SG_Pf_MeasInfW_continuous_uMat_at
-- name    : Formalism.L2.SG.Pf.MeasInfW.continuous_uMat_at
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:55:00.454812+00:00
-- url     : https://prove2.me/theorems/2303e24f-f7a8-5f71-b323-84d1b55239cd
-- title:
--   Meas Inf W: continuous u Mat at
-- statement:
--   The Meas Inf W construction uses the continuous u Mat at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/InfiniteMeasureTransfer/Closed.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/InfiniteMeasureTransfer/Closed.lean#L10-L15

import Mathlib
import Definitions.hex_51.hex_0a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfiniteMeasureTransfer_MeasInfXferOf
import Definitions.hex_7a.hex_fe.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfiniteMeasureTransfer_Closed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.MeasInfW

theorem Formalism.L2.SG.Pf.MeasInfW.continuous_uMat_at (I : AutInst) (v : InfinitePlace I.F) :
    Continuous fun s : I.Ginf => uMat (s v) := by sorry
