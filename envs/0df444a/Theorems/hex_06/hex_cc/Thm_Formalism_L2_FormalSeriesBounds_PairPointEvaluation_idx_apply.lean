-- Prove2me | Theorems.hex_06.hex_cc.Thm_Formalism_L2_FormalSeriesBounds_PairPointEvaluation_idx_apply
-- name    : Formalism.L2.FormalSeriesBounds.PairPointEvaluation.idx_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T18:03:42.340698+00:00
-- url     : https://prove2.me/theorems/06cc2408-aaf6-57ab-972d-d0a21c6b4696
-- title:
--   Pair Point Evaluation: idx apply
-- statement:
--   The Pair Point Evaluation construction uses the idx apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/LinearPartUnitFrobenius.lean#L113-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/LinearPartUnitFrobenius.lean#L113-L125

import Definitions.hex_c3.hex_a8.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffOneSubstCurve
import Definitions.hex_bf.hex_a9.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroCompCoordinate
import Definitions.hex_e4.hex_e3.Def_Formalism_LocalToGlobal_CharacterGerms_PderivDoubleMultiplicationJacobian
import Definitions.hex_c2.hex_a8.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOActSelf
import Definitions.hex_60.hex_81.Def_Formalism_LocalToGlobal_CharacterGerms_LinearPartUnitFrobenius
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
open Formalism.L2.FormalSeriesBounds.PairPointEvaluation
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ PartialDerivEval MaximalIdealCongruence FirstVanishing SelfAdjointCongruence MvPowerSeries
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}

theorem Formalism.L2.FormalSeriesBounds.PairPointEvaluation.idx_apply (μ : Fin 1 × Fin dd →₀ ℕ) (i j : Fin dd) :
    (μ.mapDomain (fun q : Fin 1 × Fin dd => ((0 : Fin 2), q.2)) + Finsupp.single ((1 : Fin 2), j) 1 :
      Fin 2 × Fin dd →₀ ℕ) ((0 : Fin 2), i) = μ ((0 : Fin 1), i) := by sorry
