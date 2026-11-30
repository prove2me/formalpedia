-- Prove2me | Theorems.hex_32.hex_29.Thm_GlobalTheory_GaussGauge_apolar_mul_X
-- name    : GlobalTheory.GaussGauge.apolar_mul_X
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T20:39:59.367944+00:00
-- url     : https://prove2.me/theorems/3229ef60-c862-4333-b8b1-495f9ca77847
-- title:
--   Gauss Gauge: apolar mul X
-- statement:
--   The Gauss Gauge construction uses the apolar mul X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/PolyDerivVanishesOfTranslationInvariance.lean#L55-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/PolyDerivVanishesOfTranslationInvariance.lean#L55-L71

import Mathlib
import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_74.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_MemAnalyticAtZeroOfEventuallyDifferentiableAt
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PolyDerivVanishesOfTranslationInvariance
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open GlobalTheory GlobalTheory.GaussGauge
variable {σ : Type*} [Fintype σ]

theorem GlobalTheory.GaussGauge.apolar_mul_X (i : σ) (P : MvPolynomial σ ℂ) (F : MvPowerSeries σ ℂ) :
    apolar P (MvPowerSeries.X i * F) = apolar (MvPolynomial.pderiv i P) F := by sorry
