-- Prove2me | Theorems.hex_38.hex_11.Thm_LevelStatements_Lv_algHom_powerSeries_coe_eq_aeval
-- name    : LevelStatements.Lv.algHom_powerSeries_coe_eq_aeval
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T22:31:16.716928+00:00
-- url     : https://prove2.me/theorems/3811dd4b-f4d3-4b28-b757-ca6167f4043f
-- title:
--   Lv: alg Hom power Series coe eq aeval
-- statement:
--   The Lv construction uses the alg Hom power Series coe eq aeval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CyclotomicPowerSeries/AlgHomPowerSeriesCoeEqAeval.lean#L9-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CyclotomicPowerSeries/AlgHomPowerSeriesCoeEqAeval.lean#L9-L16

import Definitions.hex_ba.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_ConstSectionStatement
import Definitions.hex_d7.hex_a0.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_AlgHomPowerSeriesCoeEqAeval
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
open PowerSeries IsLocalRing

theorem LevelStatements.Lv.algHom_powerSeries_coe_eq_aeval {O S : Type} [CommRing O] [CommRing S] [Algebra O S]
    (ρ : PowerSeries O →ₐ[O] PowerSeries S) (r : Polynomial O) :
    ρ (r : PowerSeries O) = Polynomial.aeval (ρ X) r := by sorry
