-- Prove2me | Theorems.hex_15.hex_53.Thm_PI_AdCpctDenWork_exists_nat_local
-- name    : PI.AdCpctDenWork.exists_nat_local
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T05:21:55.366642+00:00
-- url     : https://prove2.me/theorems/1553c251-532d-508a-b626-f88955acd2c5
-- title:
--   Ad Cpct Den Work: exists nat local
-- statement:
--   The Ad Cpct Den Work construction uses the exists nat local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/AdicCompactDensity/ExistsNatLocal.lean#L28-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/AdicCompactDensity/ExistsNatLocal.lean#L28-L40

import Mathlib
import Definitions.hex_0c.hex_27.Def_Formalism_PeriodIntegrals_AdCpctDen
import Definitions.hex_9e.hex_b1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdicCompactDensity_ExistsNatLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.AdCpctDenWork
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
variable {F : Type} [Field F] [NumberField F]

theorem PI.AdCpctDenWork.exists_nat_local (v : HeightOneSpectrum (𝓞 F)) (x : v.adicCompletion F) :
    ∃ n : ℕ, 0 < n ∧ (n : v.adicCompletion F) * x ∈ v.adicCompletionIntegers F := by sorry
