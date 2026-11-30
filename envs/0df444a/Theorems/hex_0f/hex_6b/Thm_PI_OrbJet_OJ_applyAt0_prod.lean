-- Prove2me | Theorems.hex_0f.hex_6b.Thm_PI_OrbJet_OJ_applyAt0_prod
-- name    : PI.OrbJet.OJ.applyAt0_prod
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:24:36.535556+00:00
-- url     : https://prove2.me/theorems/0f6bb436-c748-5406-9965-f226fda04c0e
-- title:
--   OJ: apply At0 prod
-- statement:
--   The OJ construction uses the apply At0 prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitPowerSeriesCoefficients/JetMul.lean#L216-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitPowerSeriesCoefficients/JetMul.lean#L216-L238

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
variable {Lt : Type} [Fintype Lt] [DecidableEq Lt] {N0 N1 : ℕ} (l : ℕ) [Fact l.Prime]

theorem PI.OrbJet.OJ.applyAt0_prod {Ω : Type*} (s : Finset Ω) (A : Ω → Set Lt) (hA : (s : Set Ω).PairwiseDisjoint A)
    (T : Ω → MvPowerSeries (Lt × Fin N0 × Fin N1) ℂ_[l]) (P : Ω → MvPolynomial (XZ Lt N0 N1) ℤ)
    (hT : ∀ ω ∈ s, SerIn {v | v.1 ∈ A ω} (T ω))
    (hP : ∀ ω ∈ s, P ω ∈ MvPolynomial.supported ℤ (xzLetter ⁻¹' A ω)) :
    applyAt0 N0 N1 l (∏ ω ∈ s, T ω) (∏ ω ∈ s, P ω) = ∏ ω ∈ s, applyAt0 N0 N1 l (T ω) (P ω) := by sorry
