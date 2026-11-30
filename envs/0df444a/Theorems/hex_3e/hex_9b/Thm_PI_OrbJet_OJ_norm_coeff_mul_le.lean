-- Prove2me | Theorems.hex_3e.hex_9b.Thm_PI_OrbJet_OJ_norm_coeff_mul_le
-- name    : PI.OrbJet.OJ.norm_coeff_mul_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:47:42.291984+00:00
-- url     : https://prove2.me/theorems/3e9bc455-45fe-5d1f-8a83-f39f415fa25a
-- title:
--   OJ: norm coeff mul le
-- statement:
--   The OJ construction uses the norm coeff mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitPowerSeriesCoefficients/JetMul.lean#L81-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitPowerSeriesCoefficients/JetMul.lean#L81-L86

import Definitions.hex_da.hex_a6.Def_Formalism_PeriodIntegrals_OrbJetBase
import Definitions.hex_f7.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_JetMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open PI PI.OrbJet PI.OrbJet.OJ
variable {σ K : Type*} [NormedCommRing K] [IsUltrametricDist K]

theorem PI.OrbJet.OJ.norm_coeff_mul_le {A B : MvPolynomial σ K} {a b : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (hA : ∀ m, ‖MvPolynomial.coeff m A‖ ≤ a) (hB : ∀ m, ‖MvPolynomial.coeff m B‖ ≤ b) (m : σ →₀ ℕ) :
    ‖MvPolynomial.coeff m (A * B)‖ ≤ a * b := by sorry
