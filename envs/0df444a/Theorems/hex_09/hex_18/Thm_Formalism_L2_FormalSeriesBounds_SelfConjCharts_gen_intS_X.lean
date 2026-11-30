-- Prove2me | Theorems.hex_09.hex_18.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_gen_intS_X
-- name    : Formalism.L2.FormalSeriesBounds.SelfConjCharts.gen_intS_X
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:42:23.041849+00:00
-- url     : https://prove2.me/theorems/0918adc6-10ad-5177-9861-06c59afc9ee3
-- title:
--   Self Conj Charts: gen int S X
-- statement:
--   The Self Conj Charts construction uses the gen int S X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/GenIntSPsubst.lean#L83-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/GenIntSPsubst.lean#L83-L88

import Definitions.hex_be.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_PowerSeriesFrobeniusCongruence
import Definitions.hex_87.hex_b2.Def_Formalism_LocalToGlobal_CharacterGerms_SubstSubst
import Definitions.hex_54.hex_ce.Def_Formalism_SharpRestriction_GrowthBounds_GenIntSPsubst
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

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
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
open Formalism.L2.FormalSeriesBounds.SelfConjCharts
variable {C : Type} [Field C]
variable {V : VF C}

theorem Formalism.L2.FormalSeriesBounds.SelfConjCharts.gen_intS_X {τ : Type} (x : τ) : IntS V (MvPowerSeries.X x : MvPowerSeries τ C) := by sorry
