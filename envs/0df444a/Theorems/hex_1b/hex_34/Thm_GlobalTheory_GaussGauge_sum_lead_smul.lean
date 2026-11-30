-- Prove2me | Theorems.hex_1b.hex_34.Thm_GlobalTheory_GaussGauge_sum_lead_smul
-- name    : GlobalTheory.GaussGauge.sum_lead_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T19:47:57.788729+00:00
-- url     : https://prove2.me/theorems/1b347a9b-970c-41a4-8e11-8d486bd28519
-- title:
--   Gauss Gauge: sum lead smul
-- statement:
--   The Gauss Gauge construction uses the sum lead smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/PolyDerivVanishesOfTranslationInvariance.lean#L256-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/PolyDerivVanishesOfTranslationInvariance.lean#L256-L263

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
open GlobalTheory.Harm
variable {T κ : Type*} {p q : ℕ} [Fintype T] [Fintype κ]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]

theorem GlobalTheory.GaussGauge.sum_lead_smul {M : Type*} [AddCommMonoid M] [Module ℂ M] {m : ℕ} (i : Fin m)
    {v : Fin m → ℂ} (hv : ∀ a, i < a → v a = 0) (f : Fin m → M) :
    ∑ a : Fin (i.val + 1), v (lead i a) • f (lead i a) = ∑ a, v a • f a := by sorry
