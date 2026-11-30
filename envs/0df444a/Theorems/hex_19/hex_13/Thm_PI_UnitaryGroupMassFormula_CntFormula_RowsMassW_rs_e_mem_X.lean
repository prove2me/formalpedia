-- Prove2me | Theorems.hex_19.hex_13.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_rs_e_mem_X
-- name    : PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.rs_e_mem_X
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:36:19.735483+00:00
-- url     : https://prove2.me/theorems/1913f205-3184-494e-822c-aa3f5131b28d
-- title:
--   Rows Mass W: rs e mem X
-- statement:
--   The Rows Mass W construction uses the rs e mem X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/RsMemPerpIff.lean#L17-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/RsMemPerpIff.lean#L17-L17

import Mathlib
import Definitions.hex_eb.hex_6f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_PartnerVectorExists
import Definitions.hex_c9.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_RsMemPerpIff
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
variable (D : D7) {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)

theorem PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.rs_e_mem_X (a : Fin D.R.rS) : F0.e a ∈ F0.X := by sorry
