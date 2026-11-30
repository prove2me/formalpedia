-- Prove2me | Theorems.hex_31.hex_93.Thm_MassDataIdxSteps_stRed_of_embP
-- name    : MassDataIdxSteps.stRed_of_embP
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:55:17.448527+00:00
-- url     : https://prove2.me/theorems/31938c36-7581-5942-bebc-b6864582d1a3
-- title:
--   Mass Data Idx Steps: st Red of emb P
-- statement:
--   The Mass Data Idx Steps construction uses the st Red of emb P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/LatBasisAllHolds.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/LatBasisAllHolds.lean#L17-L18

import Mathlib
import Definitions.hex_76.hex_12.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_CharZeroAdicCompletion
import Definitions.hex_6e.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_LatBasisAllHolds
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
open Formalism.L2.SG.TypedSets Formalism.BasicNotions Formalism.L2.SG.HidaSetting

theorem MassDataIdxSteps.stRed_of_embP {D : D7} (X : HidaSetting D) (p : TypX X) (hE : EmbP X p) : StRed X p := by sorry
