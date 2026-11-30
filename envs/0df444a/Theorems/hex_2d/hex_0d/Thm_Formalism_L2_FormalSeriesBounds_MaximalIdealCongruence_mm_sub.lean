-- Prove2me | Theorems.hex_2d.hex_0d.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_mm_sub
-- name    : Formalism.L2.FormalSeriesBounds.MaximalIdealCongruence.mm_sub
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T09:58:58.610072+00:00
-- url     : https://prove2.me/theorems/2d0d314d-0211-5dd4-8041-ed6568524ac7
-- title:
--   Maximal Ideal Congruence: mm sub
-- statement:
--   The Maximal Ideal Congruence construction uses the mm sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/MaximalOfValuationGeOne.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/MaximalOfValuationGeOne.lean#L24-L26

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

theorem Formalism.L2.FormalSeriesBounds.MaximalIdealCongruence.mm_sub {a b : C} (ha : V.MM a) (hb : V.MM b) : V.MM (a - b) := by sorry
