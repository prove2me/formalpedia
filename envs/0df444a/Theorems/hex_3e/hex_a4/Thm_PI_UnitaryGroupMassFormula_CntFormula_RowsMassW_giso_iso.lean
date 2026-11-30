-- Prove2me | Theorems.hex_3e.hex_a4.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_giso_iso
-- name    : PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.giso_iso
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:54:47.076166+00:00
-- url     : https://prove2.me/theorems/3ea4c271-0548-5a9c-9fba-96d64263f999
-- title:
--   Rows Mass W: giso iso
-- statement:
--   The Rows Mass W construction uses the giso iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/HermFormShiftedVectorZero.lean#L141-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/HermFormShiftedVectorZero.lean#L141-L150

import Mathlib
import Definitions.hex_90.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_RowClassOfSplit
import Definitions.hex_f5.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_HermFormShiftedVectorZero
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
variable {D : D7} {T : D.host.E} {F0 : FlagG (VS D) D.R.rS T}

theorem PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.giso_iso {g : Fin D.R.rS → (VS D).V} (hg : IsDual0 F0 g) {t : D.host.E} (ht : t + star t = 1) :
    ∀ a b, (VS D).hT (giso F0 g t a) (giso F0 g t b) = 0 := by sorry
