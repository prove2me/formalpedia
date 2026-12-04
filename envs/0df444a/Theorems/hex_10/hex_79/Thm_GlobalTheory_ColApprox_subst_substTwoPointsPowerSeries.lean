-- Prove2me | Theorems.hex_10.hex_79.Thm_GlobalTheory_ColApprox_subst_substTwoPointsPowerSeries
-- name    : GlobalTheory.ColApprox.subst_substTwoPointsPowerSeries
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T15:34:19.196868+00:00
-- url     : https://prove2.me/theorems/1079372a-01c4-556d-94d8-fbef7c5f810a
-- title:
--   Col Approx: subst subst Two Points Power Series
-- statement:
--   The Col Approx construction uses the subst subst Two Points Power Series property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubstTwoPointsPowerSeriesZeroOfVanishFirstAxis.lean#L51-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubstTwoPointsPowerSeriesZeroOfVanishFirstAxis.lean#L51-L57

import Mathlib
import Definitions.hex_90.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyValExtOfOverLa
import Definitions.hex_a1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetFactorDepthInChartChartIndependent
import Definitions.hex_61.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_RelatedMap
import Definitions.hex_c4.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivAt0SubstLinearLipschitz
import Definitions.hex_a3.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstTwoPointsPowerSeriesZeroOfVanishFirstAxis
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
open GlobalTheory GlobalTheory.ColApprox
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB GlobalTheory.FGDepth GlobalTheory.FactorDepth GlobalTheory.LawLog
variable {C : Type} [Field C] {d : ℕ} {τ τ' : Type}

theorem GlobalTheory.ColApprox.subst_substTwoPointsPowerSeries {φ : τ → MvPowerSeries τ' C} (hφ : HasSubst φ) {a b : Fin d → MvPowerSeries τ C} (ha : NC a)
    (hb : NC b) (f : PS C 2 d) : subst φ (ev2 a b f) = ev2 (fun i => subst φ (a i)) (fun i => subst φ (b i)) f := by sorry
