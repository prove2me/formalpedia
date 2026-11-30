-- Prove2me | Theorems.hex_43.hex_12.Thm_PI_CntNotIntW_ell_mem
-- name    : PI.CntNotIntW.ell_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:42:07.119938+00:00
-- url     : https://prove2.me/theorems/4312ad9c-47d7-5da2-a5ab-45588493e1d6
-- title:
--   Cnt Not Int W: ell mem
-- statement:
--   The Cnt Not Int W construction uses the ell mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountNonIntegrality/NGDiff.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountNonIntegrality/NGDiff.lean#L13-L16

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

theorem PI.CntNotIntW.ell_mem (p : PlF D) : ((Loc.resChar p : ℕ) : 𝓞 D.host.F) ∈ p.asIdeal := by sorry
