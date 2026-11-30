-- Prove2me | Theorems.hex_02.hex_aa.Thm_CrystallineSemistableComparison_D_mulQ_exact
-- name    : CrystallineSemistableComparison.D.mulQ_exact
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:26:43.180379+00:00
-- url     : https://prove2.me/theorems/02aacdd4-d606-439f-8701-eed64f4353b9
-- title:
--   D: mul Q exact
-- statement:
--   The D construction uses the mul Q exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/WittExactSequences/MulQExact.lean#L36-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/WittExactSequences/MulQExact.lean#L36-L48

import Mathlib
import Definitions.hex_8e.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_MulQExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.D
variable {U : Type} [CommRing U]

theorem CrystallineSemistableComparison.D.mulQ_exact (a : U) (n : ℕ) :
    Function.Exact (mulQ a n) (Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow a n.le_succ))) := by sorry
