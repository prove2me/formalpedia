-- Prove2me | Theorems.hex_0a.hex_c6.Thm_PI_JetsPhW_Ch_coeff_pow_eq_zero_of_degree_lt
-- name    : PI.JetsPhW.Ch.coeff_pow_eq_zero_of_degree_lt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T08:10:00.954445+00:00
-- url     : https://prove2.me/theorems/0ac6c087-54b1-5c12-93ee-b1b8967b9d16
-- title:
--   Ch: coeff pow eq zero of degree lt
-- statement:
--   The Ch construction uses the coeff pow eq zero of degree lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/JetIntegrality/CoeffPowEqZeroOfDegreeLt.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/JetIntegrality/CoeffPowEqZeroOfDegreeLt.lean#L27-L30

import Definitions.hex_23.hex_f0.Def_Formalism_PeriodIntegrals_JetsPhW
import Definitions.hex_de.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_JetIntegrality_CoeffPowEqZeroOfDegreeLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI.JetsPhW
open PI PI.JetsPhW PI.JetsPhW.Ch
variable {R : Type*} [CommRing R] {σ : Type*}

theorem PI.JetsPhW.Ch.coeff_pow_eq_zero_of_degree_lt {a : MvPowerSeries σ R} (ha : MvPowerSeries.constantCoeff a = 0)
    {e : σ →₀ ℕ} {d : ℕ} (h : e.degree < d) : MvPowerSeries.coeff e (a ^ d) = 0 := by sorry
