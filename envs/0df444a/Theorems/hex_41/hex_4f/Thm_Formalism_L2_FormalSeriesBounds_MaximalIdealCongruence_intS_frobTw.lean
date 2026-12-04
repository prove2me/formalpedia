-- Prove2me | Theorems.hex_41.hex_4f.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_intS_frobTw
-- name    : Formalism.L2.FormalSeriesBounds.MaximalIdealCongruence.intS_frobTw
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T05:12:31.730286+00:00
-- url     : https://prove2.me/theorems/414f7085-321a-5153-a8ff-9ad1ae6f0eef
-- title:
--   Maximal Ideal Congruence: int S frob Tw
-- statement:
--   The Maximal Ideal Congruence construction uses the int S frob Tw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/MaximalOfValuationGeOne.lean#L295-L302
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/MaximalOfValuationGeOne.lean#L295-L302

import Definitions.hex_f7.hex_26.Def_Formalism_LocalToGlobal_CharacterGerms_FirstStepSecondHalfCondition
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_b7.hex_ee.Def_Formalism_LocalToGlobal_CharacterGerms_MaximalOfValuationGeOne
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
open Formalism.L2.FormalSeriesBounds.MaximalIdealCongruence
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ PartialDerivEval
variable {C : Type} [Field C] {V : VF C}
variable {σ τ : Type}

theorem Formalism.L2.FormalSeriesBounds.MaximalIdealCongruence.intS_frobTw {c : MvPowerSeries σ C} (hc : IntS V c) : IntS V (frobTw V.l c) := by sorry
