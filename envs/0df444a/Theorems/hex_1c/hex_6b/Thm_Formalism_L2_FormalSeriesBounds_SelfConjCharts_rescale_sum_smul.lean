-- Prove2me | Theorems.hex_1c.hex_6b.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_rescale_sum_smul
-- name    : Formalism.L2.FormalSeriesBounds.SelfConjCharts.rescale_sum_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:21:59.08377+00:00
-- url     : https://prove2.me/theorems/1c6bba57-085a-5afc-9990-a80c167a5489
-- title:
--   Self Conj Charts: rescale sum smul
-- statement:
--   The Self Conj Charts construction uses the rescale sum smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoeffOneAlongCvLg.lean#L42-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoeffOneAlongCvLg.lean#L42-L48

import Definitions.hex_5e.hex_38.Def_Formalism_SharpRestriction_GrowthBounds_MixedCoefficientClosed
import Definitions.hex_64.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_CoeffOneAlongCvLg
import Theorems.hex_c5.hex_2d.Thm_Formalism_L2_FormalSeriesBounds_InL_rescale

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

theorem Formalism.L2.FormalSeriesBounds.SelfConjCharts.rescale_sum_smul {ι : Type} [Fintype ι] (a : C) (u : ι → C) (f : ι → PowerSeries C) :
    PowerSeries.rescale a (∑ c, u c • f c) = ∑ c, u c • PowerSeries.rescale a (f c) := by sorry
