-- Prove2me | Theorems.hex_0e.hex_dc.Thm_PI_SZGW_phAt_eq
-- name    : PI.SZGW.phAt_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:49:15.590391+00:00
-- url     : https://prove2.me/theorems/0edc7bdc-4c8a-55fa-9950-300f677598a9
-- title:
--   SZGW: ph At eq
-- statement:
--   The SZGW construction uses the ph At eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SplitZeroClosedness/SplitZeroGBd.lean#L284-L284
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SplitZeroClosedness/SplitZeroGBd.lean#L284-L284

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
variable {p : ℕ} [Fact p.Prime] {σ : Type} (l ex ph : PowerSeries ℂ_[p])

theorem PI.SZGW.phAt_eq (a : MvPowerSeries σ ℂ_[p]) : PI.SplitZeroG.phAt ph a = phAt ph a := by sorry
