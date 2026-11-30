-- Prove2me | Theorems.hex_0b.hex_05.Thm_PI_CubicExponentialFactor_Wk_trunc_mul
-- name    : PI.CubicExponentialFactor.Wk.trunc_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T05:27:17.779897+00:00
-- url     : https://prove2.me/theorems/0b05a42f-2e29-57e3-bed5-17d81d059c21
-- title:
--   Wk: trunc mul
-- statement:
--   The Wk construction uses the trunc mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CubicExponentialFactor/NormAddLeOne.lean#L14-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CubicExponentialFactor/NormAddLeOne.lean#L14-L31

import Definitions.hex_1e.hex_17.Def_Formalism_PeriodIntegrals_CubicExponentialFactor
import Definitions.hex_7c.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CubicExponentialFactor_NormAddLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.CubicExponentialFactor PI.CubicExponentialFactor.Wk
open PI.CubicExponentialFactor
variable {p : ℕ} [Fact p.Prime]

theorem PI.CubicExponentialFactor.Wk.trunc_mul {f g : PowerSeries ℂ_[p]} {k : ℕ} (hf : ∀ j < k, ‖PowerSeries.coeff j f‖ ≤ 1)
    (hg : ∀ j < k, ‖PowerSeries.coeff j g‖ ≤ 1) : ∀ j < k, ‖PowerSeries.coeff j (f * g)‖ ≤ 1 := by sorry
