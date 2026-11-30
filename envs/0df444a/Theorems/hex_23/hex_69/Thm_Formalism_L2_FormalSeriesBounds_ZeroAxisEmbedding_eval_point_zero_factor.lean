-- Prove2me | Theorems.hex_23.hex_69.Thm_Formalism_L2_FormalSeriesBounds_ZeroAxisEmbedding_eval_point_zero_factor
-- name    : Formalism.L2.FormalSeriesBounds.ZeroAxisEmbedding.eval_point_zero_factor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T17:14:53.559781+00:00
-- url     : https://prove2.me/theorems/2369ea15-5fdd-5021-8c05-38ef5e34c38d
-- title:
--   Zero Axis Embedding: eval point zero factor
-- statement:
--   The Zero Axis Embedding construction uses the eval point zero factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroMultiplicationPair.lean#L152-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroMultiplicationPair.lean#L152-L159

import Definitions.hex_3f.hex_0d.Def_Formalism_LocalToGlobal_CharacterGerms_FirstVanishingCore
import Definitions.hex_e4.hex_e3.Def_Formalism_LocalToGlobal_CharacterGerms_PderivDoubleMultiplicationJacobian
import Definitions.hex_1d.hex_3f.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroMultiplicationPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.ZeroAxisEmbedding
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ PartialDerivEval MaximalIdealCongruence
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}

theorem Formalism.L2.FormalSeriesBounds.ZeroAxisEmbedding.eval_point_zero_factor (M : Pt C 1 dd) (hM : ∀ j, MvPowerSeries.constantCoeff (M j) = 0) (g : PS C 2 dd) :
    ev (n := 1) ![M, 0] g = ev (n := 1) ![M] (ev (n := 1) (![pt C dd 0, 0] : Fin 2 → Pt C 1 dd) g) := by sorry
