-- Prove2me | Theorems.hex_11.hex_84.Thm_PI_CntNotIntW_one_mem_dd
-- name    : PI.CntNotIntW.one_mem_dd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:23:18.301578+00:00
-- url     : https://prove2.me/theorems/11840d99-41bf-5287-914c-58a52cf865ed
-- title:
--   Cnt Not Int W: one mem dd
-- statement:
--   The Cnt Not Int W construction uses the one mem dd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountNonIntegrality/NGCong.lean#L50-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountNonIntegrality/NGCong.lean#L50-L64

import Mathlib
import Definitions.hex_e2.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_NGDefs
import Definitions.hex_ae.hex_16.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_ValOneOfNotMem
import Definitions.hex_31.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountNonIntegrality_NGCong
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
open NumberField IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.CntNotIntW.one_mem_dd (D : Formalism.BasicNotions.D7) (k : ℕ) :
    (1 : D.host.E) ∈ ((ddS D) ^ (-(k : ℤ)) : FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E) := by sorry
