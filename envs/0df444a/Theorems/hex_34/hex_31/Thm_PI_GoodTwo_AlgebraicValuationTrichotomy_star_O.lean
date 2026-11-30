-- Prove2me | Theorems.hex_34.hex_31.Thm_PI_GoodTwo_AlgebraicValuationTrichotomy_star_O
-- name    : PI.GoodTwo.AlgebraicValuationTrichotomy.star_O
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T23:21:50.924923+00:00
-- url     : https://prove2.me/theorems/3431e45a-f9fa-4cad-8db7-c42efc9c6b96
-- title:
--   Algebraic Valuation Trichotomy: star O
-- statement:
--   The Algebraic Valuation Trichotomy construction uses the star O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DyadicStableLattices/AlgebraMapMkO.lean#L56-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DyadicStableLattices/AlgebraMapMkO.lean#L56-L61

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

theorem PI.GoodTwo.AlgebraicValuationTrichotomy.star_O (x y : ℤ) :
    RingOfIntegers.mapRingHom (starRingEnd (Kq m)) (mkO m x y) = mkO m (x + y) (-y) := by sorry
