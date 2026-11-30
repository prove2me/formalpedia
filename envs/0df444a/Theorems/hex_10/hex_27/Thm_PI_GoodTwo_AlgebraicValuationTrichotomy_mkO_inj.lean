-- Prove2me | Theorems.hex_10.hex_27.Thm_PI_GoodTwo_AlgebraicValuationTrichotomy_mkO_inj
-- name    : PI.GoodTwo.AlgebraicValuationTrichotomy.mkO_inj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T23:05:08.405515+00:00
-- url     : https://prove2.me/theorems/1027a7a7-4185-4261-9f2c-b6e9fa77e7f2
-- title:
--   Algebraic Valuation Trichotomy: mk O inj
-- statement:
--   The Algebraic Valuation Trichotomy construction uses the mk O inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DyadicStableLattices/AlgebraMapMkO.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DyadicStableLattices/AlgebraMapMkO.lean#L18-L22

import Definitions.hex_59.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_RatIntOfIntegral
import Definitions.hex_14.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_AlgebraMapMkO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.GoodTwo PI.GoodTwo.AlgebraicValuationTrichotomy
open NumberField QuadraticAlgebra
variable (m : ℕ) [Fact (∀ r : ℚ, r ^ 2 ≠ -(m : ℚ) + 1 * r)]

theorem PI.GoodTwo.AlgebraicValuationTrichotomy.mkO_inj {a b c e : ℤ} (h : mkO m a b = mkO m c e) : a = c ∧ b = e := by sorry
