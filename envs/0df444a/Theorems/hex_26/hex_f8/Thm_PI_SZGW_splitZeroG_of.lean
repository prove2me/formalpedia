-- Prove2me | Theorems.hex_26.hex_f8.Thm_PI_SZGW_splitZeroG_of
-- name    : PI.SZGW.splitZeroG_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:50:15.563619+00:00
-- url     : https://prove2.me/theorems/26f8940f-84a7-40ae-a04a-76e231eca474
-- title:
--   SZGW: split Zero G of
-- statement:
--   The SZGW construction uses the split Zero G of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SplitZeroClosedness/SplitZeroGBd.lean#L305-L313
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SplitZeroClosedness/SplitZeroGBd.lean#L305-L313

import Definitions.hex_4b.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SplitZeroClosedness_ZcFacts
import Definitions.hex_23.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SplitZeroClosedness_SplitZeroGBd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open PI PI.SZGW
open PI.BeDiagZp PI.BeDiagZp.Asm PI.BeDiagZp.ContPf

theorem PI.SZGW.splitZeroG_of (hZS : ZpSimeq) (hZI : ZpInt) (hZC : ZcFacts) : PI.SplitZeroG.SplitZeroG := by sorry
