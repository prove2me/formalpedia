-- Prove2me | Theorems.hex_3a.hex_d2.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_hT_yc_right
-- name    : PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.hT_yc_right
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:54:57.033122+00:00
-- url     : https://prove2.me/theorems/3ad24280-997d-55ee-8623-afefb8206477
-- title:
--   Rows Mass W: h T yc right
-- statement:
--   The Rows Mass W construction uses the h T yc right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/RowClassOfSplit.lean#L158-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/RowClassOfSplit.lean#L158-L166

import Mathlib
import Definitions.hex_f1.hex_3d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_StabFSymmMemPerp
import Definitions.hex_90.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_RowClassOfSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.BasicNotions Formalism.L2.SG.CntLocal
open Classical
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
variable {F0}
variable {f : Fin D.R.rS → (VS D).V}

theorem PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.hT_yc_right (hf : IsDualF F0 f) (p w : (VS D).V) :
    (VS D).hT p (ycL F0 f w) = (VS D).hT (xcL F0 f p) w := by sorry
