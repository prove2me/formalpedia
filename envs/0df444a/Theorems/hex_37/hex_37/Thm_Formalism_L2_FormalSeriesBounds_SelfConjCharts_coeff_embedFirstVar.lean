-- Prove2me | Theorems.hex_37.hex_37.Thm_Formalism_L2_FormalSeriesBounds_SelfConjCharts_coeff_embedFirstVar
-- name    : Formalism.L2.FormalSeriesBounds.SelfConjCharts.coeff_embedFirstVar
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:09:11.63294+00:00
-- url     : https://prove2.me/theorems/3737f855-288f-58e4-957e-5733e147212b
-- title:
--   Self Conj Charts: coeff embed First Var
-- statement:
--   The Self Conj Charts construction uses the coeff embed First Var property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoeffGaugeSquareLowDegree.lean#L109-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoeffGaugeSquareLowDegree.lean#L109-L122

import Definitions.hex_11.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_CoeffIdentitySelfConjOfTwo
import Definitions.hex_9d.hex_67.Def_Formalism_SharpRestriction_GrowthBounds_CoeffGaugeSquareLowDegree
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
open MvPowerSeries
variable {C : Type} [Field C] {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] {κ : Type} [Fintype κ]

theorem Formalism.L2.FormalSeriesBounds.SelfConjCharts.coeff_embedFirstVar (a b : ℕ) (f : PowerSeries C) :
    coeff (ee a b) (inV 0 f) = if b = 0 then PowerSeries.coeff a f else 0 := by sorry
