-- Prove2me | Theorems.hex_25.hex_8e.Thm_GlobalTheory_GaussGauge_polyDeriv_exp_balanced_mul_dir
-- name    : GlobalTheory.GaussGauge.polyDeriv_exp_balanced_mul_dir
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T20:39:15.126602+00:00
-- url     : https://prove2.me/theorems/258e216f-c898-5301-8cd8-659e5cfaa878
-- title:
--   Gauss Gauge: poly Deriv exp balanced mul dir
-- statement:
--   The Gauss Gauge construction uses the poly Deriv exp balanced mul dir property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/PolyDerivVanishesOfTranslationInvariance.lean#L219-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/PolyDerivVanishesOfTranslationInvariance.lean#L219-L227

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

theorem GlobalTheory.GaussGauge.polyDeriv_exp_balanced_mul_dir {P : Poly ℂ T p q κ} (hP : IsHarmonic P)
    (γ : T → Fin p → Fin q → ℂ) (u : Var T p q κ → W) {B G : W → ℂ} (hBa : AnalyticAt ℂ B 0)
    (hB : ∀ z : Var T p q κ → ℂ, B (∑ i, z i • u i) =
      ∑ t, ∑ a, ∑ b, ∑ k, γ t a b * z (xVar t a k) * z (yVar t b k))
    (hG : AnalyticAt ℂ G 0) :
    polyDeriv P u (fun w => Complex.exp (B w) * G w) 0 = polyDeriv P u G 0 := by sorry
