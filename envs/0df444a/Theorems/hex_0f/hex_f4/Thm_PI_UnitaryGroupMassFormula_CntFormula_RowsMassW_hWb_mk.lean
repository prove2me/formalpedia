-- Prove2me | Theorems.hex_0f.hex_f4.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_hWb_mk
-- name    : PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.hWb_mk
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:15:18.547471+00:00
-- url     : https://prove2.me/theorems/0ff47340-e240-401c-a7d3-d073d572b754
-- title:
--   Rows Mass W: h Wb mk
-- statement:
--   The Rows Mass W construction uses the h Wb mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/ZMemPerp.lean#L72-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/ZMemPerp.lean#L72-L73

import Mathlib
import Definitions.hex_7b.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_OrthogonalLatticeSameGenus
import Definitions.hex_84.hex_f0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_ZMemPerp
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

theorem PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.hWb_mk (a b : perpS (VS D) F0.X) :
    hWb D F0 (Submodule.Quotient.mk a) (Submodule.Quotient.mk b) = (VS D).hT a.1 b.1 := by sorry
