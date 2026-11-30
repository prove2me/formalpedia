-- Prove2me | Theorems.hex_1c.hex_38.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_hperpf_span
-- name    : PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.hperpf_span
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:35:30.42715+00:00
-- url     : https://prove2.me/theorems/1c380f8d-7287-5c0e-a57c-ace4e175b65b
-- title:
--   Rows Mass W: hperpf span
-- statement:
--   The Rows Mass W construction uses the hperpf span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/RowClassOfSplit.lean#L134-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/RowClassOfSplit.lean#L134-L144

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

theorem PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.hperpf_span {p : (VS D).V} (hp : ∀ a, (VS D).hT (f a) p = 0) {y : (VS D).V}
    (hy : y ∈ Submodule.span D.host.E (Set.range f)) : (VS D).hT p y = 0 := by sorry
