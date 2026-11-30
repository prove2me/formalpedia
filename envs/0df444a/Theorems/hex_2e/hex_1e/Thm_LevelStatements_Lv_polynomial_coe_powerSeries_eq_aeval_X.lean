-- Prove2me | Theorems.hex_2e.hex_1e.Thm_LevelStatements_Lv_polynomial_coe_powerSeries_eq_aeval_X
-- name    : LevelStatements.Lv.polynomial_coe_powerSeries_eq_aeval_X
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T19:49:23.3009+00:00
-- url     : https://prove2.me/theorems/2e1e3fef-707d-4179-9195-8a7791a1498a
-- title:
--   Lv: polynomial coe power Series eq aeval X
-- statement:
--   The Lv construction uses the polynomial coe power Series eq aeval X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CyclotomicPowerSeries/PolynomialCoePowerSeriesEqAevalX.lean#L9-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CyclotomicPowerSeries/PolynomialCoePowerSeriesEqAevalX.lean#L9-L12

import Definitions.hex_95.hex_23.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_PsCycloStatement
import Definitions.hex_82.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_PolynomialCoePowerSeriesEqAevalX
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LevelStatements LevelStatements.Lv
open PowerSeries

theorem LevelStatements.Lv.polynomial_coe_powerSeries_eq_aeval_X {O : Type*} [CommRing O] (P : Polynomial O) :
    (P : PowerSeries O) = Polynomial.aeval (X : PowerSeries O) P := by sorry
