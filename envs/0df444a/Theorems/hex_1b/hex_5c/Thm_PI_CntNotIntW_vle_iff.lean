-- Prove2me | Theorems.hex_1b.hex_5c.Thm_PI_CntNotIntW_vle_iff
-- name    : PI.CntNotIntW.vle_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:08:14.285174+00:00
-- url     : https://prove2.me/theorems/1b5cf128-bfeb-5e1d-8ec2-f1134f43fb13
-- title:
--   Cnt Not Int W: vle iff
-- statement:
--   The Cnt Not Int W construction uses the vle iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountNonIntegrality/NGDiff.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountNonIntegrality/NGDiff.lean#L18-L22

import Mathlib
import Definitions.hex_2f.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_FrIntGOfDelta
import Definitions.hex_ae.hex_16.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_ValOneOfNotMem
import Definitions.hex_d5.hex_08.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_NGDiff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.CntNotIntW
open NumberField IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel
variable {D : Formalism.BasicNotions.D7}

theorem PI.CntNotIntW.vle_iff (p : PlF D) (x y : D.host.F) :
    valuation (D.s.atP p).Fp ((D.s.atP p).ιF x) ≤ valuation (D.s.atP p).Fp ((D.s.atP p).ιF y) ↔
      p.valuation D.host.F x ≤ p.valuation D.host.F y := by sorry
